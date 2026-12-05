module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.CountingMeasure
public import Papers.arxiv_2609_28503.FullPotentialLimit
public import Papers.arxiv_2609_28503.NumberFluctuations

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Subsequence Potential Convergence and Count/Exterior Stability

This module establishes the subsequence $L^1$ convergence of the periodic relative potential
$\Phi_{N_k}$ to the full-line relative potential $\Phi$, together with the deterministic and
almost-sure inside count stability and exterior vague convergence
for Section 6.1 of Yan Ru Pei, "Uniform displacement bounds and Gibbs limits for periodic
one-dimensional Riesz gases" (`arXiv:2609.28503v1`), under standard Lean axioms.

## Main declarations

- `tendsto_integral_rectSupNorm_fullPotential_subseq`: $L^1$ convergence on $[-R, R]^2$ along
  an arbitrary sequence $N_k \to \infty$.
- `countNat_eventually_eq_of_tendsto`: eventual stabilization of open-interval particle counts
  under vague convergence when the limiting measure assigns zero mass to both endpoints.
- `restrict_Ioo_compl_tendsto_of_tendsto`: vague convergence of restrictions to $(b, c)^c$
  under vague convergence when the limiting measure assigns zero mass to both endpoints.
- `countNat_eventually_eq_and_restrict_tendsto_of_tendsto`, `ae_count_stability`,
  `ae_count_stability_of_matchingMeasure`: combined deterministic and almost-sure stability
  statements.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_28503

open Filter MeasureTheory Set
open scoped CompactlySupported ENNReal NNReal Topology Interval

/-! ### 1. Subsequence $L^1$ Convergence of Full Relative Potentials -/

private lemma measurable_finset_corrLine_pt_sub {Ω : Type*} [MeasurableSpace Ω] {a : ℝ}
    (ha0 : 0 < a) {U : Ω → ℝ} (hU : Measurable U) {q : ℤ → Ω → ℝ}
    (hq : ∀ j, Measurable (q j)) (s : Finset ℤ) (x x' : ℝ) :
    Measurable fun ω ↦ ∑ j ∈ s, corrLine a ((j : ℝ) + U ω) (q j ω) x x' := by
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  simp_rw [corrLine_def, deltaLine_def, lineKernel_def]
  have hm : ∀ (c : ℝ) (g : Ω → ℝ), Measurable g → Measurable fun ω ↦ -|c - g ω| ^ a :=
    fun c g hg ↦ ((continuous_neg.comp ((continuous_abs).rpow_const
      (fun _ ↦ Or.inr ha0.le))).measurable).comp (measurable_const.sub hg)
  exact ((hm x _ ((measurable_const.add hU).add (hq j))).sub
    (hm x' _ ((measurable_const.add hU).add (hq j)))).sub
    ((hm x _ (measurable_const.add hU)).sub (hm x' _ (measurable_const.add hU)))

private lemma aemeasurable_tsum_corrLine_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a K : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hK : 0 ≤ K)
    {U : Ω → ℝ} (hU : Measurable U) (hU_mem : ∀ ω, U ω ∈ Icc 0 1)
    {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) P)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂P ≤ K) (x x' : ℝ) :
    AEMeasurable (fun ω ↦ ∑' j : ℤ, corrLine a ((j : ℝ) + U ω) (q j ω) x x') P := by
  have hae := ae_summable_rectSupNorm_corrLine ha0 ha1 hK hU hU_mem hq hq_sq hq_bd
  refine (aestronglyMeasurable_of_tendsto_ae atTop (fun m : ℕ ↦
    (measurable_finset_corrLine_pt_sub ha0 hU hq (Finset.Icc (-(m : ℤ)) (m : ℤ))
      x x').aestronglyMeasurable) ?_).aemeasurable
  filter_upwards [hae] with ω hω
  set R' := max |x| |x'|
  have hx : x ∈ Icc (-R') R' :=
    ⟨by linarith [neg_abs_le x, le_max_left |x| |x'|],
      by linarith [le_abs_self x, le_max_left |x| |x'|]⟩
  have hx' : x' ∈ Icc (-R') R' :=
    ⟨by linarith [neg_abs_le x', le_max_right |x| |x'|],
      by linarith [le_abs_self x', le_max_right |x| |x'|]⟩
  exact tendsto_sum_Icc_of_summable
    (summable_corrLine_of_rectSupNorm (hω R' (by positivity)) hx hx' ha0)

private lemma rectSupNorm_corrLine_tail_le_tsum_ite_sub {a : ℝ} (ha0 : 0 < a) {R : ℝ}
    (U : ℝ) (q : ℤ → ℝ)
    (hq_sum : Summable fun j : ℤ ↦ rectSupNorm R (corrLine a ((j : ℝ) + U) (q j))) (m : ℕ) :
    rectSupNorm R (fun x x' ↦
      (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), corrLine a ((j : ℝ) + U) (q j) x x') -
        ∑' j : ℤ, corrLine a ((j : ℝ) + U) (q j) x x') ≤
      ∑' j : ℤ,
        if (m : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)) else 0 := by
  let s := Finset.Icc (-(m : ℤ)) (m : ℤ)
  have h1 := tsum_subtype (↑s : Set ℤ)ᶜ (fun j ↦ rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)))
  have htsum_eq : ∑' j : ℤ,
      (if (m : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)) else 0) =
      ∑' j : ↑(↑s : Set ℤ)ᶜ, rectSupNorm R (corrLine a ((j : ℝ) + U) (q j.1)) := by
    rw [h1]; congr 1; ext j
    simp only [Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe, s, Finset.mem_Icc]
    by_cases h : (m : ℤ) < |j|
    · have hnot : ¬ (-(m : ℤ) ≤ j ∧ j ≤ (m : ℤ)) := fun hc ↦ (abs_le.mpr hc).not_gt h
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, ite_eq_left_iff.mpr fun hc ↦ absurd hnot hc]
    · have hle : -(m : ℤ) ≤ j ∧ j ≤ (m : ℤ) := abs_le.mp (le_of_not_gt h)
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
        ite_eq_right_iff.mpr fun hc ↦ absurd hle hc]
  rw [htsum_eq]
  have hsub_bd : Summable fun j : ↑(↑s : Set ℤ)ᶜ ↦
      rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)) := hq_sum.subtype _
  refine rectSupNorm_le (tsum_nonneg fun _ ↦ rectSupNorm_nonneg _ _) fun x hx x' hx' ↦ ?_
  have hxs := summable_corrLine_of_rectSupNorm hq_sum hx hx' ha0
  have hdiff : ∑ j ∈ s, corrLine a ((j : ℝ) + U) (q j) x x' -
      ∑' j : ℤ, corrLine a ((j : ℝ) + U) (q j) x x' =
      -(∑' j : ↑(↑s : Set ℤ)ᶜ, corrLine a ((j : ℝ) + U) (q j) x x') := by
    have hsub := hxs.sum_add_tsum_compl (s := s); linarith
  rw [hdiff, abs_neg, ← Real.norm_eq_abs]
  have hnorm : Summable fun j : ↑(↑s : Set ℤ)ᶜ ↦ ‖corrLine a ((j : ℝ) + U) (q j) x x'‖ :=
    (hxs.norm.subtype _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ le_rfl)
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun j ↦ by
    rw [Real.norm_eq_abs]
    exact abs_le_rectSupNorm (continuous_corrLine ha0 _ _).continuousOn hx hx') hsub_bd)

private lemma tendsto_rectSupNorm_corrPeriodic_sub_corrLine_subseq {a R : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hR : 0 ≤ R) (j : ℤ) {N_seq : ℕ → ℕ} (hN_seq : Tendsto N_seq atTop atTop)
    {U_seq q_seq : ℕ → ℝ} {U q : ℝ} (hU : Tendsto U_seq atTop (𝓝 U))
    (hq : Tendsto q_seq atTop (𝓝 q)) :
    Tendsto (fun k ↦ rectSupNorm R (fun x x' ↦
      corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k) (q_seq k) x x' -
        corrLine a ((j : ℝ) + U) q x x')) atTop (𝓝 0) := by
  set L₀ : ℝ := R + |(j : ℝ)| + |U| + |q| + 3
  have hL₀ : 0 < L₀ := by positivity
  have hU_bd : ∀ᶠ k in atTop, |U_seq k - U| ≤ 1 :=
    (Metric.tendsto_nhds.mp hU 1 one_pos).mono fun k h ↦ (Real.dist_eq _ _ ▸ h).le
  have hq_bd : ∀ᶠ k in atTop, |q_seq k - q| ≤ 1 :=
    (Metric.tendsto_nhds.mp hq 1 one_pos).mono fun k h ↦ (Real.dist_eq _ _ ▸ h).le
  have hN_large : ∀ᶠ k : ℕ in atTop, 4 * L₀ ≤ (N_seq k : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hN_seq).eventually (eventually_ge_atTop (4 * L₀))
  have h_pt : ∀ᶠ k : ℕ in atTop, rectSupNorm R (fun x x' ↦
      corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k) (q_seq k) x x' -
        corrLine a ((j : ℝ) + U) q x x') ≤
      4 * kernelBoundConst a * L₀ ^ 2 * (N_seq k : ℝ) ^ (a - 2) +
        2 * |U_seq k - U + (q_seq k - q)| ^ a + 2 * |U_seq k - U| ^ a := by
    filter_upwards [hU_bd, hq_bd, hN_large] with k hUk hqk hLk
    refine rectSupNorm_le (by have := kernelBoundConst_pos (a := a); positivity)
      fun x hx x' hx' ↦ ?_
    have hdelta_bd : ∀ y₁ y₂ : ℝ, |y₁| ≤ |(j : ℝ)| + |U| + |q| + 3 →
        |deltaPeriodic a (N_seq k) x x' y₁ - deltaLine a x x' y₂| ≤
          2 * kernelBoundConst a * L₀ ^ 2 * (N_seq k : ℝ) ^ (a - 2) + 2 * |y₁ - y₂| ^ a :=
      fun y₁ y₂ hy₁ ↦ by
        have hloc1 := periodicKernel_sub_zero_sub_lineKernel_le ha0 ha1 hL₀ hLk
          ((abs_sub x y₁).trans (add_le_add (abs_le.mpr hx) hy₁ |>.trans_eq (by dsimp [L₀]; ring)))
        have hloc2 := periodicKernel_sub_zero_sub_lineKernel_le ha0 ha1 hL₀ hLk
          ((abs_sub x' y₁).trans
            (add_le_add (abs_le.mpr hx') hy₁ |>.trans_eq (by dsimp [L₀]; ring)))
        have hline1 := lineKernel_sub_le_abs_rpow ha0 ha1 (x - y₁) (x - y₂)
        have hline2 := lineKernel_sub_le_abs_rpow ha0 ha1 (x' - y₁) (x' - y₂)
        rw [show (x - y₁) - (x - y₂) = -(y₁ - y₂) by ring, abs_neg] at hline1
        rw [show (x' - y₁) - (x' - y₂) = -(y₁ - y₂) by ring, abs_neg] at hline2
        rw [deltaPeriodic_def, deltaLine_def]
        calc |(periodicKernel a (N_seq k) (x - y₁) - periodicKernel a (N_seq k) (x' - y₁)) -
                (lineKernel a (x - y₂) - lineKernel a (x' - y₂))|
            = |((periodicKernel a (N_seq k) (x - y₁) - periodicKernel a (N_seq k) 0 -
                  lineKernel a (x - y₁)) -
                  (periodicKernel a (N_seq k) (x' - y₁) - periodicKernel a (N_seq k) 0 -
                    lineKernel a (x' - y₁))) +
                ((lineKernel a (x - y₁) - lineKernel a (x - y₂)) -
                  (lineKernel a (x' - y₁) - lineKernel a (x' - y₂)))| := by congr 1; ring
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
          _ ≤ _ := by linarith
    have hU_bd' : |U_seq k| ≤ |U| + 1 := by
      rw [show U_seq k = U + (U_seq k - U) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have hq_bd' : |q_seq k| ≤ |q| + 1 := by
      rw [show q_seq k = q + (q_seq k - q) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have h1 := abs_add_le ((j : ℝ) + U_seq k) (q_seq k)
    have h2 := abs_add_le (j : ℝ) (U_seq k)
    have hy_bd : |(j : ℝ) + U_seq k + q_seq k| ≤ |(j : ℝ)| + |U| + |q| + 3 := by linarith
    have hl_bd : |(j : ℝ) + U_seq k| ≤ |(j : ℝ)| + |U| + |q| + 3 := by linarith [abs_nonneg q]
    have hb1 := hdelta_bd ((j : ℝ) + U_seq k + q_seq k) ((j : ℝ) + U + q) hy_bd
    have hb2 := hdelta_bd ((j : ℝ) + U_seq k) ((j : ℝ) + U) hl_bd
    rw [show ((j : ℝ) + U_seq k + q_seq k) - ((j : ℝ) + U + q) = U_seq k - U + (q_seq k - q) by
      ring] at hb1
    rw [show ((j : ℝ) + U_seq k) - ((j : ℝ) + U) = U_seq k - U by ring] at hb2
    rw [corrPeriodic_def, corrLine_def]
    calc |(deltaPeriodic a (N_seq k) x x' ((j : ℝ) + U_seq k + q_seq k) -
            deltaPeriodic a (N_seq k) x x' ((j : ℝ) + U_seq k)) -
            (deltaLine a x x' ((j : ℝ) + U + q) - deltaLine a x x' ((j : ℝ) + U))|
        = |(deltaPeriodic a (N_seq k) x x' ((j : ℝ) + U_seq k + q_seq k) -
              deltaLine a x x' ((j : ℝ) + U + q)) -
            (deltaPeriodic a (N_seq k) x x' ((j : ℝ) + U_seq k) -
              deltaLine a x x' ((j : ℝ) + U))| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by linarith
  have h1 : Tendsto (fun k : ℕ ↦ 4 * kernelBoundConst a * L₀ ^ 2 * (N_seq k : ℝ) ^ (a - 2))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ (N_seq k : ℝ) ^ (a - 2)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -(a - 2))).comp
        (tendsto_natCast_atTop_atTop.comp hN_seq)).congr fun k ↦ by
          dsimp [Function.comp_def]; rw [neg_neg]
    simpa using tendsto_const_nhds.mul ht
  have hcont : Continuous fun r : ℝ ↦ 2 * |r| ^ a :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr ha0.le)
  have h0_rpow : (2 : ℝ) * (0 : ℝ) ^ a = 0 := by rw [Real.zero_rpow ha0.ne', mul_zero]
  have h2_arg : Tendsto (fun k : ℕ ↦ U_seq k - U + (q_seq k - q)) atTop (𝓝 0) := by
    simpa [sub_self, add_zero] using
      (hU.sub (tendsto_const_nhds (x := U))).add (hq.sub (tendsto_const_nhds (x := q)))
  have h2 : Tendsto (fun k : ℕ ↦ 2 * |U_seq k - U + (q_seq k - q)| ^ a) atTop (𝓝 0) := by
    simpa [Function.comp_def, h0_rpow] using (hcont.continuousAt.tendsto).comp h2_arg
  have h3_arg : Tendsto (fun k : ℕ ↦ U_seq k - U) atTop (𝓝 0) := by
    simpa [sub_self] using hU.sub (tendsto_const_nhds (x := U))
  have h3 : Tendsto (fun k : ℕ ↦ 2 * |U_seq k - U| ^ a) atTop (𝓝 0) := by
    simpa [Function.comp_def, h0_rpow] using (hcont.continuousAt.tendsto).comp h3_arg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (h1.add h2).add h3) (Eventually.of_forall fun k ↦ rectSupNorm_nonneg R _) h_pt

/-- Subsequence $L^1$ convergence of periodic relative potentials $\Phi_{N_k}$ to $\Phi$
on $[-R, R]^2$. -/
theorem tendsto_integral_rectSupNorm_fullPotential_subseq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a R K : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (hK : 0 ≤ K) {N_seq : ℕ → ℕ} (hN_seq : Tendsto N_seq atTop atTop)
    {U_seq : ℕ → Ω → ℝ} (hU_meas : ∀ k, Measurable (U_seq k))
    (hU_mem : ∀ k ω, U_seq k ω ∈ Icc 0 1) {q_seq : ℕ → ℤ → Ω → ℝ}
    (hq_meas : ∀ k j, Measurable (q_seq k j))
    (hq_sq : ∀ k j, Integrable (fun ω ↦ (q_seq k j ω) ^ 2) P)
    (hq_bd : ∀ k j, ∫ ω, (q_seq k j ω) ^ 2 ∂P ≤ K) {U : Ω → ℝ} (hU : Measurable U)
    (hU_lim_mem : ∀ ω, U ω ∈ Icc 0 1) {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hU_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k ↦ U_seq k ω) atTop (𝓝 (U ω)))
    (hq_tendsto : ∀ j : ℤ, ∀ᵐ ω ∂P, Tendsto (fun k ↦ q_seq k j ω) atTop (𝓝 (q j ω))) :
    Tendsto (fun k ↦ ∫ ω, rectSupNorm R (fun x x' ↦
      fullPeriodicPotential a (N_seq k) (U_seq k ω) (q_seq k · ω) x x' -
        fullLinePotential a (U ω) (q · ω) x x') ∂P) atTop (𝓝 0) := by
  have hq_lim_mom : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) P ∧ ∫ ω, (q j ω) ^ 2 ∂P ≤ K :=
    fun j ↦ integrable_sq_and_bound_of_ae_tendsto hK (fun k ↦ hq_meas k j) (fun k ↦ hq_sq k j)
      (fun k ↦ hq_bd k j) (hq j) (hq_tendsto j)
  have hq_lim_sq := fun j ↦ (hq_lim_mom j).1
  have hq_lim_bd := fun j ↦ (hq_lim_mom j).2
  have hae := ae_summable_rectSupNorm_corrLine ha0 ha1 hK hU hU_lim_mem hq hq_lim_sq hq_lim_bd
  rw [Metric.tendsto_nhds]; intro ε hε
  have ht_tail : Tendsto (fun M : ℕ ↦
      tailBoundConst a R * (Real.sqrt K * (M : ℝ) ^ (a - 1) + K / (M : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (a - 1)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -(a - 1))).comp
        tendsto_natCast_atTop_atTop).congr fun M ↦ by dsimp [Function.comp_def]; rw [neg_neg]
    simpa using tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul h1).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (16 * (R + 2))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht_tail (ε / 4) (by linarith))
  set M := max M₀ M₁
  have hM_far : 16 * (R + 2) ≤ (M : ℝ) := hM₀.trans (Nat.cast_le.mpr (le_max_left _ _))
  have hM_eps : tailBoundConst a R * (Real.sqrt K * (M : ℝ) ^ (a - 1) + K / (M : ℝ)) < ε / 4 := by
    have hd := hM₁ M (le_max_right _ _); rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hd
    · exact hd
    · have := tailBoundConst_pos a R; positivity
  have hae_q_Icc : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      Tendsto (fun k ↦ q_seq k j ω) atTop (𝓝 (q j ω)) :=
    (ae_ball_iff (Finset.Icc (-(M : ℤ)) (M : ℤ)).countable_toSet).mpr fun j _ ↦ hq_tendsto j
  let B₁ : ℕ → Ω → ℝ := fun k ω ↦ 2 * kernelBoundConst a * |U_seq k ω - U ω| ^ a
  have hB₁_bd : ∀ k ω, ‖B₁ k ω‖ ≤ 2 * kernelBoundConst a := fun k ω ↦ by
    have hU_diff : |U_seq k ω - U ω| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hU_mem k ω).1, (hU_lim_mem ω).2],
        by linarith [(hU_mem k ω).2, (hU_lim_mem ω).1]⟩
    have := kernelBoundConst_pos (a := a)
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow := (Real.rpow_le_rpow (abs_nonneg _) hU_diff ha0.le).trans_eq (Real.one_rpow a)
    nlinarith
  have hB₁_int : ∀ k, Integrable (B₁ k) P := fun k ↦
    (integrable_const (2 * kernelBoundConst a)).mono'
      (((continuous_const.mul ((continuous_abs).rpow_const
        (fun _ ↦ Or.inr ha0.le))).measurable).comp ((hU_meas k).sub hU)).aestronglyMeasurable
      (Eventually.of_forall (hB₁_bd k))
  have hB₁_tendsto : Tendsto (fun k ↦ ∫ ω, B₁ k ω ∂P) atTop (𝓝 0) := by
    have hpt_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ B₁ k ω) atTop (𝓝 0) :=
      hU_tendsto.mono fun ω hω ↦ by
        have hcont : Continuous fun r : ℝ ↦ 2 * kernelBoundConst a * |r - U ω| ^ a :=
          continuous_const.mul
            ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
              fun _ ↦ Or.inr ha0.le)
        have h0 : 2 * kernelBoundConst a * (0 : ℝ) ^ a = 0 := by
          rw [Real.zero_rpow ha0.ne', mul_zero]
        simpa [B₁, Function.comp_def, h0] using (hcont.continuousAt.tendsto).comp hω
    have ht := tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * kernelBoundConst a)
      (fun k ↦ (hB₁_int k).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ Eventually.of_forall (hB₁_bd k)) hpt_lim
    simpa using ht
  let B₂ : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    rectSupNorm R (fun x x' ↦ corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω) x x' -
      corrLine a ((j : ℝ) + U ω) (q j ω) x x')
  have hB₂_meas : ∀ k, AEStronglyMeasurable (B₂ k) P := fun k ↦ by
    refine (Finset.measurable_sum _ fun j _ ↦ measurable_rectSupNorm_of_continuous (fun ω ↦
      ((continuous_corrPeriodic ha0 (N_seq k) _ _).sub
        (continuous_corrLine ha0 _ _)).continuousOn)
      fun x x' ↦ ?_).aestronglyMeasurable
    simp_rw [corrPeriodic_def, deltaPeriodic_def, corrLine_def, deltaLine_def, lineKernel_def]
    have hcP := (continuous_periodicKernel ha0 (N_seq k)).measurable
    have hmL : ∀ (c : ℝ) (g : Ω → ℝ), Measurable g → Measurable fun ω ↦ -|c - g ω| ^ a :=
      fun c g hg ↦ ((continuous_neg.comp ((continuous_abs).rpow_const
        (fun _ ↦ Or.inr ha0.le))).measurable).comp (measurable_const.sub hg)
    exact (((hcP.comp (measurable_const.sub ((measurable_const.add (hU_meas k)).add
      (hq_meas k j)))).sub (hcP.comp (measurable_const.sub ((measurable_const.add
      (hU_meas k)).add (hq_meas k j))))).sub ((hcP.comp (measurable_const.sub
      (measurable_const.add (hU_meas k)))).sub (hcP.comp (measurable_const.sub
      (measurable_const.add (hU_meas k)))))).sub
      (((hmL x _ ((measurable_const.add hU).add (hq j))).sub
        (hmL x' _ ((measurable_const.add hU).add (hq j)))).sub
        ((hmL x _ (measurable_const.add hU)).sub (hmL x' _ (measurable_const.add hU))))
  set C_fin : ℝ := ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) *
    (2 * kernelBoundConst a * (2 * R) ^ a + 2 * (2 * R) ^ a)
  have hB₂_bd : ∀ k : ℕ, 1 ≤ N_seq k → ∀ ω, ‖B₂ k ω‖ ≤ C_fin := fun k hNk ω ↦ by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ rectSupNorm_nonneg R _)]
    refine (Finset.sum_le_sum fun j _ ↦ (rectSupNorm_sub_le
      (continuous_corrPeriodic ha0 (N_seq k) _ _).continuousOn
      (continuous_corrLine ha0 _ _).continuousOn).trans
      (add_le_add (rectSupNorm_corrPeriodic_le ha0 ha1 hNk hR _ _)
        (rectSupNorm_corrLine_le ha0 ha1 hR _ _))).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hN_ge_one : ∀ᶠ k in atTop, 1 ≤ N_seq k := hN_seq.eventually (eventually_ge_atTop 1)
  have hB₂_tendsto : Tendsto (fun k ↦ ∫ ω, B₂ k ω ∂P) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ∫ ω, (if 1 ≤ N_seq k then B₂ k ω else 0) ∂P) atTop (𝓝 0) := by
      have ht := tendsto_integral_of_dominated_convergence
        (F := fun k ω ↦ if 1 ≤ N_seq k then B₂ k ω else 0) (fun _ ↦ C_fin)
        (fun k ↦ by split_ifs; exacts [hB₂_meas k, aestronglyMeasurable_const])
        (integrable_const _) (fun k ↦ Eventually.of_forall fun ω ↦ by
          split_ifs with hNk
          · exact hB₂_bd k hNk ω
          · rw [norm_zero]; positivity [kernelBoundConst_pos (a := a)])
        (by filter_upwards [hU_tendsto, hae_q_Icc] with ω hωU hωq
            have hsum_t : Tendsto (fun k ↦ B₂ k ω) atTop (𝓝 0) := by
              rw [show (0 : ℝ) = ∑ _ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (0 : ℝ) by simp]
              exact tendsto_finsetSum _ fun j hj ↦
                tendsto_rectSupNorm_corrPeriodic_sub_corrLine_subseq ha0 ha1 hR j hN_seq
                  hωU (hωq j hj)
            exact hsum_t.congr' (hN_ge_one.mono fun k hNk ↦
              (ite_eq_left_iff.mpr fun h ↦ absurd hNk h).symm))
      simpa using ht
    exact h1.congr' (hN_ge_one.mono fun k hNk ↦ by
      congr 1; ext ω; rw [ite_eq_left_iff.mpr fun h ↦ absurd hNk h])
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hN_seq.eventually (eventually_ge_atTop (2 * M + 2)))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hB₁_tendsto (ε / 4) (by linarith))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hB₂_tendsto (ε / 4) (by linarith))
  rw [eventually_atTop]
  refine ⟨max K₀ (max K₁ K₂), fun k hk ↦ ?_⟩
  have hMN2 : 2 * M + 2 ≤ N_seq k := hK₀ k ((le_max_left _ _).trans hk)
  have hMN : 2 * M ≤ N_seq k := by omega
  have hNk1 : 1 ≤ N_seq k := by omega
  let B₃ : Ω → ℝ := fun ω ↦ ∑ j ∈ centeredBlock (N_seq k) with (M : ℤ) < |j|,
    rectSupNorm R (corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω))
  let B₄ : Ω → ℝ := fun ω ↦ ∑' j : ℤ,
    if (M : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) else 0
  have hB₃_int := integrable_periodicCorrectionTail (ℙ := P) ha0 ha1 hR hM_far hMN
    (hU_meas k) (hq_meas k)
  have hB₃_le := integral_periodicCorrectionTail_le ha0 ha1 hR hK hM_far hMN
    (hU_meas k) (hU_mem k) (hq_meas k) (hq_sq k) (hq_bd k)
  have hB₄_int := integrable_lineCorrectionTail ha0 ha1 hR hK hM_far hU hU_lim_mem hq
    hq_lim_sq hq_lim_bd
  have hB₄_le := integral_lineCorrectionTail_le ha0 ha1 hR hK hM_far hU hU_lim_mem hq
    hq_lim_sq hq_lim_bd
  have hB₂_int : Integrable (B₂ k) P :=
    (integrable_const C_fin).mono' (hB₂_meas k) (Eventually.of_forall (hB₂_bd k hNk1))
  let D : Ω → ℝ → ℝ → ℝ := fun ω x x' ↦
    fullPeriodicPotential a (N_seq k) (U_seq k ω) (q_seq k · ω) x x' -
      fullLinePotential a (U ω) (q · ω) x x'
  have hD_meas : AEStronglyMeasurable (fun ω ↦ rectSupNorm R (D ω)) P := by
    refine aestronglyMeasurable_rectSupNorm_of_ae_continuous
      (hae.mono fun ω hω ↦ ?_) fun x x' ↦ ?_
    · have hper : ContinuousOn
          (fun p : ℝ × ℝ ↦
            fullPeriodicPotential a (N_seq k) (U_seq k ω) (q_seq k · ω) p.1 p.2)
          (Icc (-R) R ×ˢ Icc (-R) R) :=
        ((continuous_finsetSum (centeredBlock (N_seq k)) fun j _ ↦
          continuous_deltaPeriodic ha0 (N_seq k)
            ((j : ℝ) + U_seq k ω + q_seq k j ω)).continuousOn).congr
          fun p _ ↦ fullPeriodicPotential_def a (N_seq k) (U_seq k ω) (q_seq k · ω) p.1 p.2
      exact hper.sub (continuousOn_fullLinePotential_of_summable ha0 _ _ (hω R hR))
    have hm_per : Measurable fun ω ↦
        fullPeriodicPotential a (N_seq k) (U_seq k ω) (q_seq k · ω) x x' := by
      simp_rw [fullPeriodicPotential_def, deltaPeriodic_def]
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      have hc := (continuous_periodicKernel ha0 (N_seq k)).measurable
      exact (hc.comp (measurable_const.sub ((measurable_const.add (hU_meas k)).add
        (hq_meas k j)))).sub (hc.comp (measurable_const.sub ((measurable_const.add
        (hU_meas k)).add (hq_meas k j))))
    have hm_lin : AEMeasurable (fun ω ↦ fullLinePotential a (U ω) (q · ω) x x') P := by
      simp_rw [fullLinePotential_def]
      have hc := (continuous_periodicKernel ha0 1).measurable
      exact ((hc.comp (measurable_const.sub hU)).sub
        (hc.comp (measurable_const.sub hU))).aemeasurable.add
        (aemeasurable_tsum_corrLine_sub ha0 ha1 hK hU hU_lim_mem hq hq_lim_sq hq_lim_bd x x')
    exact hm_per.aemeasurable.sub hm_lin
  have hD_ae_bd : ∀ᵐ ω ∂P, rectSupNorm R (D ω) ≤ B₁ k ω + B₂ k ω + B₃ ω + B₄ ω := by
    filter_upwards [hae] with ω hω
    refine rectSupNorm_le (by
      have := kernelBoundConst_pos (a := a)
      have h1 : 0 ≤ B₁ k ω := by positivity
      have h2 : 0 ≤ B₂ k ω := Finset.sum_nonneg fun _ _ ↦ rectSupNorm_nonneg _ _
      have h3 : 0 ≤ B₃ ω := Finset.sum_nonneg fun _ _ ↦ rectSupNorm_nonneg _ _
      have h4 : 0 ≤ B₄ ω := tsum_nonneg fun j ↦ by
        split_ifs <;> [exact rectSupNorm_nonneg _ _; exact le_rfl]
      linarith) fun x hx x' hx' ↦ ?_
    have hsplit_cen :
        ∑ j ∈ centeredBlock (N_seq k),
          corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω) x x' =
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω) x x' +
        ∑ j ∈ centeredBlock (N_seq k) with (M : ℤ) < |j|,
          corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω) x x' := by
      have hpart := Finset.sum_sdiff (Icc_subset_centeredBlock hMN2) (f := fun j : ℤ ↦
        corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω) x x')
      have hsdiff : centeredBlock (N_seq k) \ Finset.Icc (-(M : ℤ)) (M : ℤ) =
          (centeredBlock (N_seq k)).filter (fun j ↦ (M : ℤ) < |j|) := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_filter, and_congr_right_iff]
        intro _; rw [← abs_le, not_le]
      rw [hsdiff] at hpart; linarith
    have hD_eq : D ω x x' =
        ((periodicKernel a 1 (x - U_seq k ω) - periodicKernel a 1 (x - U ω)) -
          (periodicKernel a 1 (x' - U_seq k ω) - periodicKernel a 1 (x' - U ω))) +
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω) x x' -
            corrLine a ((j : ℝ) + U ω) (q j ω) x x') +
        ∑ j ∈ centeredBlock (N_seq k) with (M : ℤ) < |j|,
          corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω) x x' -
        (∑' j : ℤ, corrLine a ((j : ℝ) + U ω) (q j ω) x x' -
          ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), corrLine a ((j : ℝ) + U ω) (q j ω) x x') := by
      dsimp [D]
      rw [fullPeriodicPotential_eq ha0 hNk1, fullLinePotential_def, hsplit_cen,
        Finset.sum_sub_distrib]
      ring
    have hb_p1 : |(periodicKernel a 1 (x - U_seq k ω) - periodicKernel a 1 (x - U ω)) -
        (periodicKernel a 1 (x' - U_seq k ω) - periodicKernel a 1 (x' - U ω))| ≤ B₁ k ω := by
      have hp1 := periodicKernel_sub_le_abs_rpow ha0 ha1 le_rfl (x - U_seq k ω) (x - U ω)
      have hp2 := periodicKernel_sub_le_abs_rpow ha0 ha1 le_rfl (x' - U_seq k ω) (x' - U ω)
      rw [show (x - U_seq k ω) - (x - U ω) = -(U_seq k ω - U ω) by ring, abs_neg] at hp1
      rw [show (x' - U_seq k ω) - (x' - U ω) = -(U_seq k ω - U ω) by ring, abs_neg] at hp2
      exact (abs_sub _ _).trans (by dsimp [B₁]; linarith)
    have hb_fin : |∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω) x x' -
          corrLine a ((j : ℝ) + U ω) (q j ω) x x')| ≤ B₂ k ω :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
        abs_le_rectSupNorm
          (f := fun y y' ↦ corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω) y y' -
            corrLine a ((j : ℝ) + U ω) (q j ω) y y')
          ((continuous_corrPeriodic ha0 (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω)).sub
            (continuous_corrLine ha0 ((j : ℝ) + U ω) (q j ω))).continuousOn hx hx')
    have hb_per : |∑ j ∈ centeredBlock (N_seq k) with (M : ℤ) < |j|,
        corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω) x x'| ≤ B₃ ω :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
        abs_le_rectSupNorm (continuous_corrPeriodic ha0 (N_seq k) _ _).continuousOn hx hx')
    have hb_lin : |∑' j : ℤ, corrLine a ((j : ℝ) + U ω) (q j ω) x x' -
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), corrLine a ((j : ℝ) + U ω) (q j ω) x x'| ≤ B₄ ω := by
      have hcont_lin : ContinuousOn (fun p : ℝ × ℝ ↦
          (∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), corrLine a ((j : ℝ) + U ω) (q j ω) p.1 p.2) -
            ∑' j : ℤ, corrLine a ((j : ℝ) + U ω) (q j ω) p.1 p.2)
          (Icc (-R) R ×ˢ Icc (-R) R) :=
        ((continuous_finsetSum (Finset.Icc (-(M : ℤ)) (M : ℤ)) fun j _ ↦
          continuous_corrLine ha0 ((j : ℝ) + U ω) (q j ω)).continuousOn).sub
          (continuousOn_tsum_corrLine ha0 (U ω) (q · ω) (hω R hR))
      have h1 := abs_le_rectSupNorm
        (f := fun y y' ↦
          (∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), corrLine a ((j : ℝ) + U ω) (q j ω) y y') -
            ∑' j : ℤ, corrLine a ((j : ℝ) + U ω) (q j ω) y y')
        hcont_lin hx hx'
      rw [abs_sub_comm] at h1
      exact h1.trans (rectSupNorm_corrLine_tail_le_tsum_ite_sub ha0 (U ω) (q · ω) (hω R hR) M)
    rw [hD_eq]
    have ha := abs_sub
      (((periodicKernel a 1 (x - U_seq k ω) - periodicKernel a 1 (x - U ω)) -
        (periodicKernel a 1 (x' - U_seq k ω) - periodicKernel a 1 (x' - U ω))) +
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω) x x' -
            corrLine a ((j : ℝ) + U ω) (q j ω) x x') +
        ∑ j ∈ centeredBlock (N_seq k) with (M : ℤ) < |j|,
          corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω) x x')
      (∑' j : ℤ, corrLine a ((j : ℝ) + U ω) (q j ω) x x' -
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), corrLine a ((j : ℝ) + U ω) (q j ω) x x')
    have hb := abs_add_le
      ((periodicKernel a 1 (x - U_seq k ω) - periodicKernel a 1 (x - U ω)) -
        (periodicKernel a 1 (x' - U_seq k ω) - periodicKernel a 1 (x' - U ω)) +
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω) x x' -
            corrLine a ((j : ℝ) + U ω) (q j ω) x x'))
      (∑ j ∈ centeredBlock (N_seq k) with (M : ℤ) < |j|,
        corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω) x x')
    have hc := abs_add_le
      ((periodicKernel a 1 (x - U_seq k ω) - periodicKernel a 1 (x - U ω)) -
        (periodicKernel a 1 (x' - U_seq k ω) - periodicKernel a 1 (x' - U ω)))
      (∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (corrPeriodic a (N_seq k) ((j : ℝ) + U_seq k ω) (q_seq k j ω) x x' -
          corrLine a ((j : ℝ) + U ω) (q j ω) x x'))
    linarith
  have hB12 : Integrable (fun ω ↦ B₁ k ω + B₂ k ω) P := (hB₁_int k).add hB₂_int
  have hB123 : Integrable (fun ω ↦ B₁ k ω + B₂ k ω + B₃ ω) P := hB12.add hB₃_int
  have hBsum_int : Integrable (fun ω ↦ B₁ k ω + B₂ k ω + B₃ ω + B₄ ω) P := hB123.add hB₄_int
  have hD_int : Integrable (fun ω ↦ rectSupNorm R (D ω)) P :=
    hBsum_int.mono' hD_meas (hD_ae_bd.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (rectSupNorm_nonneg R _)]; exact hω)
  have hint_le : ∫ ω, rectSupNorm R (D ω) ∂P ≤
      ∫ ω, B₁ k ω ∂P + ∫ ω, B₂ k ω ∂P + ∫ ω, B₃ ω ∂P + ∫ ω, B₄ ω ∂P := by
    refine (integral_mono_ae hD_int hBsum_int hD_ae_bd).trans_eq ?_
    rw [integral_add hB123 hB₄_int, integral_add hB12 hB₃_int, integral_add (hB₁_int k) hB₂_int]
  have hd1 := hK₁ k ((le_max_left _ _).trans ((le_max_right _ _).trans hk))
  have hd2 := hK₂ k ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by
    have := kernelBoundConst_pos (a := a); positivity)] at hd1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ rectSupNorm_nonneg R _)] at hd2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ rectSupNorm_nonneg R _)]
  change ∫ ω, rectSupNorm R (D ω) ∂P < ε
  linarith [hint_le, hd1, hd2, hB₃_le, hB₄_le, hM_eps]

/-! ### 2. Count Stability and Exterior Vague Convergence -/

private def unitRamp (u v x : ℝ) : ℝ := max 0 (min 1 ((x - u) / (v - u)))

private lemma unitRamp_continuous (u v : ℝ) : Continuous (unitRamp u v) := by
  change Continuous fun x : ℝ ↦ max 0 (min 1 ((x - u) / (v - u)))
  fun_prop

private lemma unitRamp_nonneg (u v x : ℝ) : 0 ≤ unitRamp u v x := le_max_left _ _

private lemma unitRamp_le_one (u v x : ℝ) : unitRamp u v x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma unitRamp_eq_zero {u v x : ℝ} (huv : u < v) (hx : x ≤ u) : unitRamp u v x = 0 := by
  have hd : (x - u) / (v - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left (min_le_of_right_le hd)

private lemma unitRamp_eq_one {u v x : ℝ} (huv : u < v) (hx : v ≤ x) : unitRamp u v x = 1 := by
  have hd : 1 ≤ (x - u) / (v - u) := (one_le_div (by linarith)).mpr (by linarith)
  change max 0 (min 1 ((x - u) / (v - u))) = 1
  rw [min_eq_left hd, max_eq_right zero_le_one]

private lemma tendsto_measureReal_Icc_nhds_singleton_zero (ξ : CountingMeasure ℝ) {t : ℝ}
    (ht0 : (ξ : Measure ℝ) {t} = 0) :
    Tendsto (fun m : ℕ ↦ (ξ : Measure ℝ).real (Icc (t - 1 / (m + 1 : ℝ)) (t + 1 / (m + 1 : ℝ))))
      atTop (𝓝 0) := by
  let s : ℕ → Set ℝ := fun m ↦ Icc (t - 1 / (m + 1 : ℝ)) (t + 1 / (m + 1 : ℝ))
  have hs_meas : ∀ m : ℕ, NullMeasurableSet (s m) (ξ : Measure ℝ) :=
    fun m ↦ measurableSet_Icc.nullMeasurableSet
  have hs_anti : Antitone s := fun m n hmn ↦ by
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hs_fin : ∃ m : ℕ, (ξ : Measure ℝ) (s m) ≠ ⊤ :=
    ⟨0, isCompact_Icc.measure_lt_top.ne⟩
  have hinter : ⋂ m : ℕ, s m = {t} := by
    ext x; simp only [mem_iInter, mem_singleton_iff, s, mem_Icc]; constructor
    · intro hx
      have habs : ∀ m : ℕ, |x - t| ≤ 1 / (m + 1 : ℝ) := fun m ↦
        abs_le.mpr ⟨by linarith [(hx m).1], by linarith [(hx m).2]⟩
      by_contra hne
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
      exact (habs m).not_gt hm
    · rintro rfl m
      have hpos : (0 : ℝ) ≤ 1 / (m + 1 : ℝ) := by positivity
      exact ⟨by linarith, by linarith⟩
  have ht_meas : Tendsto (fun m ↦ (ξ : Measure ℝ) (s m)) atTop (𝓝 0) := by
    change Tendsto ((ξ : Measure ℝ) ∘ s) atTop (𝓝 0)
    simpa only [hinter, ht0] using tendsto_measure_iInter_atTop hs_meas hs_anti hs_fin
  exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht_meas).congr fun m ↦
    ((Measure.real_def (ξ : Measure ℝ) (s m)).symm).trans (by simp [s])

/-- Under vague convergence `ξ_seq k → ξ` in `CountingMeasure ℝ`, if `b < c` and
`ξ {b} = ξ {c} = 0`, then `(ξ_seq k).countNat (Ioo b c)` eventually equals
`ξ.countNat (Ioo b c)`. -/
theorem countNat_eventually_eq_of_tendsto {ξ_seq : ℕ → CountingMeasure ℝ} {ξ : CountingMeasure ℝ}
    (hlim : Tendsto ξ_seq atTop (𝓝 ξ)) {b c : ℝ} (hbc : b < c)
    (hb0 : (ξ : Measure ℝ) {b} = 0) (hc0 : (ξ : Measure ℝ) {c} = 0) :
    ∀ᶠ k in atTop, (ξ_seq k).countNat (Ioo b c) = ξ.countNat (Ioo b c) := by
  have hfr : (ξ : Measure ℝ) (frontier (Ioo b c)) = 0 := by
    rw [frontier_Ioo hbc, Set.insert_eq]
    exact measure_union_null hb0 hc0
  have hfr_lf : (ξ.toLocallyFiniteMeasure : Measure ℝ) (frontier (Ioo b c)) = 0 := by
    simpa only [CountingMeasure.coe_toLocallyFiniteMeasure] using hfr
  have hlim_lf : Tendsto (fun k ↦ (ξ_seq k).toLocallyFiniteMeasure) atTop
      (𝓝 ξ.toLocallyFiniteMeasure) :=
    CountingMeasure.isInducing_toLocallyFiniteMeasure.tendsto_nhds_iff.mp hlim
  have ht_real : Tendsto (fun k ↦ ((ξ_seq k).countNat (Ioo b c) : ℝ)) atTop
      (𝓝 ((ξ.countNat (Ioo b c) : ℕ) : ℝ)) := by
    simpa only [CountingMeasure.natCast_countNat_eq_measureReal_of_isCompact_closure
      measurableSet_Ioo isCompact_closure_Ioo, CountingMeasure.coe_toLocallyFiniteMeasure] using
      LocallyFiniteMeasure.tendsto_measureReal_of_null_frontier hlim_lf measurableSet_Ioo
        isCompact_closure_Ioo hfr_lf
  filter_upwards [(Metric.tendsto_nhds.mp ht_real) (1 / 2) (by norm_num)] with k hk
  rw [Real.dist_eq, abs_lt] at hk
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : ((ξ_seq k).countNat (Ioo b c) : ℝ) + 1 ≤ (ξ.countNat (Ioo b c) : ℝ) := by
      exact_mod_cast h
    linarith
  · have : (ξ.countNat (Ioo b c) : ℝ) + 1 ≤ ((ξ_seq k).countNat (Ioo b c) : ℝ) := by
      exact_mod_cast h
    linarith

/-- Under vague convergence `ξ_seq k → ξ` in `CountingMeasure ℝ`, if `b < c` and
`ξ {b} = ξ {c} = 0`, then `(ξ_seq k).restrict (Ioo b c)ᶜ` converges vaguely to
`ξ.restrict (Ioo b c)ᶜ`. -/
theorem restrict_Ioo_compl_tendsto_of_tendsto {ξ_seq : ℕ → CountingMeasure ℝ}
    {ξ : CountingMeasure ℝ} (hlim : Tendsto ξ_seq atTop (𝓝 ξ)) {b c : ℝ} (hbc : b < c)
    (hb0 : (ξ : Measure ℝ) {b} = 0) (hc0 : (ξ : Measure ℝ) {c} = 0) :
    Tendsto (fun k ↦ (ξ_seq k).restrict (Ioo b c)ᶜ) atTop (𝓝 (ξ.restrict (Ioo b c)ᶜ)) := by
  rw [CountingMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuousOn f.continuous.continuousOn
  set K : ℝ := max C 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hf_bd : ∀ x : ℝ, |f x| ≤ K := fun x ↦ by
    by_cases hx : x ∈ tsupport f
    · exact (Real.norm_eq_abs (f x) ▸ hC x hx).trans (le_max_left C 1)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact hK_pos.le
  have ht_b := tendsto_measureReal_Icc_nhds_singleton_zero ξ hb0
  have ht_c := tendsto_measureReal_Icc_nhds_singleton_zero ξ hc0
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 / (c - b))
  have hb_ev := (Metric.tendsto_nhds.mp ht_b) (ε / (8 * K)) (by positivity)
  have hc_ev := (Metric.tendsto_nhds.mp ht_c) (ε / (8 * K)) (by positivity)
  obtain ⟨m, hm_ge, hm_b, hm_c⟩ := ((eventually_ge_atTop m₀).and (hb_ev.and hc_ev)).exists
  set δ : ℝ := 1 / (2 * ((m : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  have h2δ : 2 * δ = 1 / ((m : ℝ) + 1) := by dsimp [δ]; field_simp
  have h4δ : 4 * δ < c - b := by
    have hm_gt : 2 / (c - b) < (m : ℝ) + 1 :=
      hm₀.trans_le (by exact_mod_cast hm_ge.trans (Nat.le_succ m))
    have hinv : 1 / ((m : ℝ) + 1) < (c - b) / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      have := (div_lt_iff₀ (sub_pos.mpr hbc)).mp hm_gt
      linarith
    linarith
  let χ : ℝ → ℝ := fun x ↦ unitRamp (b - δ) (b + δ) x * (1 - unitRamp (c - δ) (c + δ) x)
  have hχ_cont : Continuous χ :=
    (unitRamp_continuous _ _).mul (continuous_const.sub (unitRamp_continuous _ _))
  have hχ_Icc : ∀ x, χ x ∈ Icc 0 1 := fun x ↦
    ⟨mul_nonneg (unitRamp_nonneg _ _ _) (by linarith [unitRamp_le_one (c - δ) (c + δ) x]),
      (mul_le_mul (unitRamp_le_one _ _ _) (by linarith [unitRamp_nonneg (c - δ) (c + δ) x])
        (by linarith [unitRamp_le_one (c - δ) (c + δ) x]) zero_le_one).trans_eq (mul_one 1)⟩
  let hb_fn : ℝ → ℝ :=
    fun x ↦ unitRamp (b - 2 * δ) (b - δ) x * (1 - unitRamp (b + δ) (b + 2 * δ) x)
  let hc_fn : ℝ → ℝ :=
    fun x ↦ unitRamp (c - 2 * δ) (c - δ) x * (1 - unitRamp (c + δ) (c + 2 * δ) x)
  have hb_cont : Continuous hb_fn :=
    (unitRamp_continuous _ _).mul (continuous_const.sub (unitRamp_continuous _ _))
  have hc_cont : Continuous hc_fn :=
    (unitRamp_continuous _ _).mul (continuous_const.sub (unitRamp_continuous _ _))
  have hb_Icc : ∀ x, hb_fn x ∈ Icc 0 1 := fun x ↦
    ⟨mul_nonneg (unitRamp_nonneg _ _ _) (by linarith [unitRamp_le_one (b + δ) (b + 2 * δ) x]),
      (mul_le_mul (unitRamp_le_one _ _ _) (by linarith [unitRamp_nonneg (b + δ) (b + 2 * δ) x])
        (by linarith [unitRamp_le_one (b + δ) (b + 2 * δ) x]) zero_le_one).trans_eq (mul_one 1)⟩
  have hc_Icc : ∀ x, hc_fn x ∈ Icc 0 1 := fun x ↦
    ⟨mul_nonneg (unitRamp_nonneg _ _ _) (by linarith [unitRamp_le_one (c + δ) (c + 2 * δ) x]),
      (mul_le_mul (unitRamp_le_one _ _ _) (by linarith [unitRamp_nonneg (c + δ) (c + 2 * δ) x])
        (by linarith [unitRamp_le_one (c + δ) (c + 2 * δ) x]) zero_le_one).trans_eq (mul_one 1)⟩
  have hb_supp : Function.support hb_fn ⊆ Icc (b - 2 * δ) (b + 2 * δ) := fun x hx ↦ by
    by_contra hnot; rw [mem_Icc, not_and_or, not_le, not_le] at hnot; apply hx
    rcases hnot with h1 | h2
    · dsimp [hb_fn]; rw [unitRamp_eq_zero (by linarith : b - 2 * δ < b - δ) h1.le, zero_mul]
    · dsimp [hb_fn]
      rw [unitRamp_eq_one (by linarith : b + δ < b + 2 * δ) h2.le, sub_self, mul_zero]
  have hc_supp : Function.support hc_fn ⊆ Icc (c - 2 * δ) (c + 2 * δ) := fun x hx ↦ by
    by_contra hnot; rw [mem_Icc, not_and_or, not_le, not_le] at hnot; apply hx
    rcases hnot with h1 | h2
    · dsimp [hc_fn]; rw [unitRamp_eq_zero (by linarith : c - 2 * δ < c - δ) h1.le, zero_mul]
    · dsimp [hc_fn]
      rw [unitRamp_eq_one (by linarith : c + δ < c + 2 * δ) h2.le, sub_self, mul_zero]
  let g : C_c(ℝ, ℝ) :=
    ⟨⟨fun x ↦ (1 - χ x) * f x, (continuous_const.sub hχ_cont).mul f.continuous⟩,
      f.hasCompactSupport.mul_left⟩
  let h : C_c(ℝ, ℝ) :=
    ⟨⟨fun x ↦ hb_fn x + hc_fn x, hb_cont.add hc_cont⟩,
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hb_supp).add
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hc_supp)⟩
  have hpt : ∀ x : ℝ, |(Ioo b c)ᶜ.indicator f x - g x| ≤ K * h x := fun x ↦ by
    change |(Ioo b c)ᶜ.indicator f x - (1 - χ x) * f x| ≤ K * (hb_fn x + hc_fn x)
    have hnn_h : 0 ≤ K * (hb_fn x + hc_fn x) :=
      mul_nonneg hK_pos.le (add_nonneg (hb_Icc x).1 (hc_Icc x).1)
    by_cases h1 : x ≤ b - δ
    · have hnot : x ∈ (Ioo b c)ᶜ := fun hx ↦ by linarith [hx.1]
      have hχ0 : χ x = 0 := by
        dsimp [χ]; rw [unitRamp_eq_zero (by linarith : b - δ < b + δ) h1, zero_mul]
      rw [indicator_of_mem hnot, hχ0, sub_zero, one_mul, sub_self, abs_zero]
      exact hnn_h
    · push Not at h1
      by_cases h2 : c + δ ≤ x
      · have hnot : x ∈ (Ioo b c)ᶜ := fun hx ↦ by linarith [hx.2]
        have hχ0 : χ x = 0 := by
          dsimp [χ]; rw [unitRamp_eq_one (by linarith : c - δ < c + δ) h2, sub_self, mul_zero]
        rw [indicator_of_mem hnot, hχ0, sub_zero, one_mul, sub_self, abs_zero]
        exact hnn_h
      · push Not at h2
        by_cases h3 : x < b + δ
        · have hhb : hb_fn x = 1 := by
            dsimp [hb_fn]
            rw [unitRamp_eq_one (by linarith : b - 2 * δ < b - δ) h1.le,
              unitRamp_eq_zero (by linarith : b + δ < b + 2 * δ) h3.le, sub_zero, mul_one]
          have hcoef : |(if x ∈ (Ioo b c)ᶜ then (1 : ℝ) else 0) - (1 - χ x)| ≤ 1 := by
            have h01 : (if x ∈ (Ioo b c)ᶜ then (1 : ℝ) else 0) ∈ Icc 0 1 := by
              split_ifs <;> exact ⟨by norm_num, by norm_num⟩
            exact abs_le.mpr ⟨by linarith [h01.1, (hχ_Icc x).1],
              by linarith [h01.2, (hχ_Icc x).2]⟩
          have hrew : (Ioo b c)ᶜ.indicator f x - (1 - χ x) * f x =
              ((if x ∈ (Ioo b c)ᶜ then (1 : ℝ) else 0) - (1 - χ x)) * f x := by
            by_cases hm : x ∈ (Ioo b c)ᶜ <;> simp [hm, sub_mul]
          rw [hrew, abs_mul]
          exact (mul_le_mul hcoef (hf_bd x) (abs_nonneg _) zero_le_one).trans
            (by nlinarith [(hc_Icc x).1])
        · push Not at h3
          by_cases h4 : x ≤ c - δ
          · have hnot : x ∉ (Ioo b c)ᶜ := fun hc ↦ hc ⟨by linarith, by linarith⟩
            have hχ1 : χ x = 1 := by
              dsimp [χ]
              rw [unitRamp_eq_one (by linarith : b - δ < b + δ) h3,
                unitRamp_eq_zero (by linarith : c - δ < c + δ) h4, sub_zero, mul_one]
            rw [indicator_of_notMem hnot, hχ1, sub_self, zero_mul, sub_zero, abs_zero]
            exact hnn_h
          · push Not at h4
            have hhc : hc_fn x = 1 := by
              dsimp [hc_fn]
              rw [unitRamp_eq_one (by linarith : c - 2 * δ < c - δ) h4.le,
                unitRamp_eq_zero (by linarith : c + δ < c + 2 * δ) h2.le, sub_zero, mul_one]
            have hcoef : |(if x ∈ (Ioo b c)ᶜ then (1 : ℝ) else 0) - (1 - χ x)| ≤ 1 := by
              have h01 : (if x ∈ (Ioo b c)ᶜ then (1 : ℝ) else 0) ∈ Icc 0 1 := by
                split_ifs <;> exact ⟨by norm_num, by norm_num⟩
              exact abs_le.mpr ⟨by linarith [h01.1, (hχ_Icc x).1],
                by linarith [h01.2, (hχ_Icc x).2]⟩
            have hrew : (Ioo b c)ᶜ.indicator f x - (1 - χ x) * f x =
                ((if x ∈ (Ioo b c)ᶜ then (1 : ℝ) else 0) - (1 - χ x)) * f x := by
              by_cases hm : x ∈ (Ioo b c)ᶜ <;> simp [hm, sub_mul]
            rw [hrew, abs_mul]
            exact (mul_le_mul hcoef (hf_bd x) (abs_nonneg _) zero_le_one).trans
              (by nlinarith [(hb_Icc x).1])
  have herr_bd (μ : CountingMeasure ℝ) :
      |∫ x, f x ∂((μ.restrict (Ioo b c)ᶜ : CountingMeasure ℝ) : Measure ℝ) -
          ∫ x, g x ∂(μ : Measure ℝ)| ≤ K * ∫ x, h x ∂(μ : Measure ℝ) := by
    rw [CountingMeasure.toMeasure_restrict, ← integral_indicator measurableSet_Ioo.compl,
      ← integral_sub (f.integrable.indicator measurableSet_Ioo.compl) g.integrable]
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono ((f.integrable.indicator measurableSet_Ioo.compl).sub g.integrable).norm
      (h.integrable.const_mul K) hpt
  have hξ_h_lt : K * ∫ x, h x ∂(ξ : Measure ℝ) < ε / 4 := by
    have hsplit : ∫ x, h x ∂(ξ : Measure ℝ) =
        (∫ x, hb_fn x ∂(ξ : Measure ℝ)) + (∫ x, hc_fn x ∂(ξ : Measure ℝ)) :=
      integral_add
        (hb_cont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hb_supp))
        (hc_cont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hc_supp))
    have hle_ind (fn : ℝ → ℝ) (t : ℝ) (hfn_cont : Continuous fn) (hfn_Icc : ∀ x, fn x ∈ Icc 0 1)
        (hsupp : Function.support fn ⊆ Icc (t - 2 * δ) (t + 2 * δ)) :
        ∫ x, fn x ∂(ξ : Measure ℝ) ≤ (ξ : Measure ℝ).real (Icc (t - 2 * δ) (t + 2 * δ)) := by
      have hint_ind : Integrable ((Icc (t - 2 * δ) (t + 2 * δ)).indicator fun _ ↦ (1 : ℝ))
          (ξ : Measure ℝ) :=
        (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
      have hint_fn : Integrable fn (ξ : Measure ℝ) :=
        hfn_cont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)
      refine (integral_mono hint_fn hint_ind fun x ↦ ?_).trans_eq ?_
      · by_cases hx : x ∈ Icc (t - 2 * δ) (t + 2 * δ)
        · rw [indicator_of_mem hx]; exact (hfn_Icc x).2
        · have h0 : fn x = 0 := by_contra fun hne ↦ hx (hsupp (Function.mem_support.mpr hne))
          rw [indicator_of_notMem hx, h0]
      · rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
    have hb_le := hle_ind hb_fn b hb_cont hb_Icc hb_supp
    have hc_le := hle_ind hc_fn c hc_cont hc_Icc hc_supp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, ← h2δ] at hm_b hm_c
    have hadd : ε / (8 * K) + ε / (8 * K) = ε / (4 * K) := by ring
    have hsum_lt : ∫ x, h x ∂(ξ : Measure ℝ) < ε / (4 * K) := by linarith
    calc K * ∫ x, h x ∂(ξ : Measure ℝ) < K * (ε / (4 * K)) := by gcongr
      _ = ε / 4 := by field_simp [hK_pos.ne']
  have hlim_g := (CountingMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) g
  have hlim_h := (CountingMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) h
  have hg_ev := (Metric.tendsto_nhds.mp hlim_g) (ε / 4) (by linarith)
  have hh_ev := (Metric.tendsto_nhds.mp hlim_h) (ε / (4 * K)) (by positivity)
  filter_upwards [hg_ev, hh_ev] with k hgk hhk
  rw [Real.dist_eq] at hgk hhk ⊢
  have hk_h_lt :
      K * ∫ x, h x ∂(ξ_seq k : Measure ℝ) < K * (∫ x, h x ∂(ξ : Measure ℝ) + ε / (4 * K)) := by
    gcongr; linarith [(abs_lt.mp hhk).2]
  have hK_eps : K * (∫ x, h x ∂(ξ : Measure ℝ) + ε / (4 * K)) =
      K * ∫ x, h x ∂(ξ : Measure ℝ) + ε / 4 := by
    rw [mul_add]; congr 1; field_simp [hK_pos.ne']
  have h1 := herr_bd (ξ_seq k)
  have h2 := herr_bd ξ
  have h3 := (abs_lt.mp hgk).1
  have h4 := (abs_lt.mp hgk).2
  rw [abs_lt]
  constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]

/-- Combined deterministic stability of inside particle count and exterior restriction under
vague convergence when both interval endpoints carry zero limiting mass. -/
theorem countNat_eventually_eq_and_restrict_tendsto_of_tendsto {ξ_seq : ℕ → CountingMeasure ℝ}
    {ξ : CountingMeasure ℝ} (hlim : Tendsto ξ_seq atTop (𝓝 ξ)) {b c : ℝ} (hbc : b < c)
    (hb0 : (ξ : Measure ℝ) {b} = 0) (hc0 : (ξ : Measure ℝ) {c} = 0) :
    (∀ᶠ k in atTop, (ξ_seq k).countNat (Ioo b c) = ξ.countNat (Ioo b c)) ∧
      Tendsto (fun k ↦ (ξ_seq k).restrict (Ioo b c)ᶜ) atTop (𝓝 (ξ.restrict (Ioo b c)ᶜ)) :=
  ⟨countNat_eventually_eq_of_tendsto hlim hbc hb0 hc0,
    restrict_Ioo_compl_tendsto_of_tendsto hlim hbc hb0 hc0⟩

/-- Almost-sure stability of inside particle counts and exterior restrictions along a
vague-convergent coupling. -/
theorem ae_count_stability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ_seq : ℕ → Ω → CountingMeasure ℝ} {ξ : Ω → CountingMeasure ℝ}
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ξ_seq k ω) atTop (𝓝 (ξ ω))) {b c : ℝ} (hbc : b < c)
    (hb0 : ∀ᵐ ω ∂P, (ξ ω : Measure ℝ) {b} = 0) (hc0 : ∀ᵐ ω ∂P, (ξ ω : Measure ℝ) {c} = 0) :
    ∀ᵐ ω ∂P, (∀ᶠ k in atTop, (ξ_seq k ω).countNat (Ioo b c) = (ξ ω).countNat (Ioo b c)) ∧
      Tendsto (fun k ↦ (ξ_seq k ω).restrict (Ioo b c)ᶜ) atTop
        (𝓝 ((ξ ω).restrict (Ioo b c)ᶜ)) := by
  filter_upwards [hlim, hb0, hc0] with ω hω hb hc
  exact countNat_eventually_eq_and_restrict_tendsto_of_tendsto hω hbc hb hc

/-- Specialization of `ae_count_stability` when the limiting point process is given by
`matchingMeasure` of stationary displacements with uniform phase `U`. -/
theorem ae_count_stability_of_matchingMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ_seq : ℕ → Ω → CountingMeasure ℝ} {ξ : Ω → CountingMeasure ℝ}
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ξ_seq k ω) atTop (𝓝 (ξ ω)))
    {U : Ω → ℝ} {q : ℤ → Ω → ℝ} (hU_meas : Measurable U)
    (hU_law : P.map U = volume.restrict (Ico 0 1)) (hq_meas : ∀ j : ℤ, Measurable (q j))
    (hq_law : ∀ j : ℤ, P.map (q j) = P.map (q 0))
    (hq_indep : ∀ j : ℤ, ProbabilityTheory.IndepFun U (q j) P)
    (hq_sq : Integrable (fun ω ↦ (q 0 ω) ^ 2) P)
    (hξ : ∀ᵐ ω ∂P, ξ ω = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω))
    {b c : ℝ} (hbc : b < c) :
    ∀ᵐ ω ∂P, (∀ᶠ k in atTop, (ξ_seq k ω).countNat (Ioo b c) = (ξ ω).countNat (Ioo b c)) ∧
      Tendsto (fun k ↦ (ξ_seq k ω).restrict (Ioo b c)ᶜ) atTop
        (𝓝 ((ξ ω).restrict (Ioo b c)ᶜ)) :=
  ae_count_stability hlim hbc
    (ae_measure_singleton_eq_zero hU_meas hU_law hq_meas hq_law hq_indep hq_sq hξ b)
    (ae_measure_singleton_eq_zero hU_meas hU_law hq_meas hq_law hq_indep hq_sq hξ c)

end Papers.arxiv_2609_28503
