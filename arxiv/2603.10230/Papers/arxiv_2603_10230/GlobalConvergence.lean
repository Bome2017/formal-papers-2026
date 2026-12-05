module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, Jihun Kim, Sen Na, James
   Demmel, Javad Lavaei, "A Trust-Region Interior-Point Stochastic Sequential Quadratic
   Programming Method", arXiv:2603.10230, https://arxiv.org/abs/2603.10230v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2603_10230.Regularity

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Papers.arxiv_2603_10230.MeritParameter
import Papers.arxiv_2603_10230.RadiusConvergence
import Papers.arxiv_2603_10230.StationarityLimit

/-!
# Almost-Sure Global Stationarity Convergence and KKT Cluster Limits

Global almost-sure convergence of the deterministic projected stationarity measure `‖Q_k‖`,
sharp barrier KKT residual convergence under bounded inverse slacks, and KKT cluster-point
theorems for the TR-IP-SSQP method of Fang, Kim, Na, Demmel, and Lavaei (`arXiv:2603.10230v1`,
Section 4.2 and Section 4.3):

1. **Joint oracle success lower bound and martingale strong law**:
   `condExp_indicator_eventA_inter_eventB_ge` proves `ℙ(𝒜_k ∩ ℬ_k ∣ ℱ_{k-1}) ≥ 1 - p_g - p_f`
   almost surely, and a Hall–Heyde / Kronecker martingale strong law argument via
   `MeasureTheory.IsMartingaleDifference.ae_tendsto_inv_succ_smul_martingaleSum_zero` yields
   `∑_{i=0}^{k-1} (2 · 1_{𝒜_i ∩ ℬ_i} - 1) → +∞` almost surely when `p_g + p_f < 1 / 2`.
2. **Unconditional almost-sure `liminf ‖Q_k‖ = 0` (`ae_liminf_norm_Q_eq_zero`)**: combining the
   random-walk divergence with `ae_tendsto_delta_zero` and `isSuccessfulIter_of_delta_le` proves
   `liminf_{k → ∞} ‖Q_k‖ = 0` almost surely, and `ae_liminf_norm_Q_eq_zero_of_hasBoundedGradError`
   replaces `MeritStabilizes` by `HasBoundedGradError` via
   `exists_meritStabilizes_of_hasBoundedGradError`.
3. **Sharp barrier KKT residual and KKT limit theorems**: under pathwise or almost-sure uniform
   bounds `‖S_k⁻¹‖ ≤ κ_S`, `ae_liminf_norm_barrierKKTResidual_eq_zero_of_slackDiagInv_le` and
   `ae_liminf_norm_barrierKKTResidual_eq_zero_of_hasBoundedGradError_of_slackDiagInv_le` deduce
   `liminf_{k → ∞} ‖∇ L_{θ_k}‖ = 0` almost surely; along subsequences `‖Q_{φ(l)}‖ → 0` with
   either bounded inverse slacks or strict inequality feasibility at a cluster point satisfying
   LICQ, the cluster point is a KKT point
   (`isKKTPoint_of_subseq_norm_Q_tendsto_zero_of_slackDiagInv_le` and
   `isKKTPoint_of_subseq_norm_Q_tendsto_zero_of_strict_ineq`).

## Main declarations

- `Papers.arxiv_2603_10230.condExp_indicator_eventA_inter_eventB_ge`
- `Papers.arxiv_2603_10230.ae_liminf_norm_Q_eq_zero`,
  `ae_liminf_norm_Q_eq_zero_of_hasBoundedGradError`,
  `ae_exists_subseq_norm_Q_tendsto_zero`
- `Papers.arxiv_2603_10230.liminf_norm_barrierKKTResidual_eq_zero_of_liminf_norm_Q_eq_zero`,
  `ae_liminf_norm_barrierKKTResidual_eq_zero_of_slackDiagInv_le`,
  `ae_liminf_norm_barrierKKTResidual_eq_zero_of_hasBoundedGradError_of_slackDiagInv_le`
- `Papers.arxiv_2603_10230.isKKTPoint_of_subseq_norm_Q_tendsto_zero_of_slackDiagInv_le`,
  `isKKTPoint_of_subseq_norm_Q_tendsto_zero_of_strict_ineq`

## Source correspondence

Anchored to `arXiv:2603.10230v1` (`sec4_global_convergence.tex`, `sec4_merit_parameter.tex`):

- `sec4_global_convergence.tex:12-25` (`\label{thm:liminf_result}` proof, Part 1):
  `condExp_indicator_eventA_inter_eventB_ge`, `ae_liminf_norm_Q_eq_zero`,
  `ae_exists_subseq_norm_Q_tendsto_zero`.
- `sec4_merit_parameter.tex:13-15` (`\label{lemma: mu_stabilize}` combined with
  `\label{thm:liminf_result}`): `ae_liminf_norm_Q_eq_zero_of_hasBoundedGradError`,
  `ae_liminf_norm_barrierKKTResidual_eq_zero_of_hasBoundedGradError_of_slackDiagInv_le`.
- `sec4_global_convergence.tex:7-9, 27-50` (repaired barrier KKT liminf and KKT cluster point):
  `liminf_norm_barrierKKTResidual_eq_zero_of_liminf_norm_Q_eq_zero`,
  `ae_liminf_norm_barrierKKTResidual_eq_zero_of_slackDiagInv_le`,
  `isKKTPoint_of_subseq_norm_Q_tendsto_zero_of_slackDiagInv_le`,
  `isKKTPoint_of_subseq_norm_Q_tendsto_zero_of_strict_ineq`.

## Formalization notes

The literal claim `liminf_{k → ∞} ‖∇ L_{θ_k}‖ = 0` almost surely in
`sec4_global_convergence.tex:7-9, 46` relies on the unproved
inequality `‖S_k⁻¹‖ ≤ 1 / √κ_{1,A}` from `sec4.tex:14` and is
refuted by `Papers.arxiv_2603_10230.exists_run_barrierKKTResidual_bounded_below` in
`Papers/arxiv_2603_10230/Counterexamples.lean`. Both the unconditional `liminf_{k → ∞} ‖Q_k‖ = 0`
almost-sure conclusion and the subsequence LICQ-to-KKT limit hold without extra hypotheses, while
`liminf_{k → ∞} ‖∇ L_{θ_k}‖ = 0` holds under the additional hypothesis of bounded inverse slacks.
See `Papers/arxiv_2603_10230/README.md`.
-/

public section

namespace Papers.arxiv_2603_10230

open Filter Matrix MeasureTheory Optimization Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ### 1. Conditional Oracle Intersection Lower Bound and Martingale Strong Law -/

/-- Under `BarrierRegularity`, `IsFirstOrderOracle`, and `IsZerothOrderOracle`, the joint
accuracy event `𝒜_k ∩ ℬ_k` satisfies `ℙ(𝒜_k ∩ ℬ_k ∣ ℱ_{k-1}) ≥ 1 - p_g - p_f` almost surely. -/
theorem condExp_indicator_eventA_inter_eventB_ge
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    (hFO : IsFirstOrderOracle run P) (hZO : IsZerothOrderOracle run P) (k : ℕ) :
    (fun _ : Ω ↦ 1 - run.inp.pg - run.inp.pf) ≤ᵐ[P]
      P[(run.eventA k ∩ run.eventB k).indicator (fun _ ↦ (1 : ℝ)) | run.ℱ_prev k] := by
  have hA_meas : MeasurableSet (run.eventA k) :=
    run.ℱ_half.le k _ (reg.measurableSet_eventA k)
  have hB_meas : MeasurableSet (run.eventB k) :=
    run.ℱ_prev.le (k + 1) _ (reg.measurableSet_eventB k)
  have hAB_meas : MeasurableSet (run.eventA k ∩ run.eventB k) := hA_meas.inter hB_meas
  have hA_int : Integrable ((run.eventA k).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hA_meas
  have hB_int : Integrable ((run.eventB k).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hB_meas
  have hAB_int : Integrable ((run.eventA k ∩ run.eventB k).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hAB_meas
  have hpwise :
      ((run.eventA k).indicator (fun _ ↦ (1 : ℝ)) +
          (run.eventB k).indicator (fun _ ↦ (1 : ℝ)) -
          fun _ : Ω ↦ (1 : ℝ)) ≤ᵐ[P]
        (run.eventA k ∩ run.eventB k).indicator (fun _ ↦ (1 : ℝ)) := by
    refine ae_of_all P fun ω ↦ ?_
    simp only [Pi.sub_apply, Pi.add_apply]
    by_cases hA : ω ∈ run.eventA k <;> by_cases hB : ω ∈ run.eventB k <;>
      simp [Set.mem_inter_iff, hA, hB]
  have hmono := condExp_mono (m := run.ℱ_prev k)
    ((hA_int.add hB_int).sub (integrable_const (1 : ℝ))) hAB_int hpwise
  have hsub := condExp_sub (hA_int.add hB_int) (integrable_const (1 : ℝ)) (run.ℱ_prev k)
  have hadd := condExp_add hA_int hB_int (run.ℱ_prev k)
  have hconst1 : P[fun _ : Ω ↦ (1 : ℝ) | run.ℱ_prev k] = fun _ ↦ (1 : ℝ) :=
    condExp_const (run.ℱ_prev.le k) (1 : ℝ)
  rw [isFirstOrderOracle_def] at hFO
  rw [isZerothOrderOracle_def] at hZO
  have hB_half :
      (fun _ : Ω ↦ 1 - run.inp.pf) ≤ᵐ[P]
        P[(run.eventB k).indicator (fun _ ↦ (1 : ℝ)) | run.ℱ_half k] := (hZO k).1
  have hB_prev_raw :=
    condExp_mono (m := run.ℱ_prev k) (integrable_const (1 - run.inp.pf))
      integrable_condExp hB_half
  have htower :
      P[P[(run.eventB k).indicator (fun _ ↦ (1 : ℝ)) | run.ℱ_half k] | run.ℱ_prev k] =ᵐ[P]
        P[(run.eventB k).indicator (fun _ ↦ (1 : ℝ)) | run.ℱ_prev k] :=
    condExp_condExp_of_le (run.h_filt_half k) (run.ℱ_half.le k)
  have hconstB :
      P[fun _ : Ω ↦ 1 - run.inp.pf | run.ℱ_prev k] = fun _ ↦ 1 - run.inp.pf :=
    condExp_const (run.ℱ_prev.le k) (1 - run.inp.pf)
  filter_upwards [hmono, hsub, hadd, hFO k, hB_prev_raw, htower] with
    ω hmon_ω hsub_ω hadd_ω hA_ω hB_ω htow_ω
  rw [hconst1] at hsub_ω
  rw [hconstB] at hB_ω
  simp only [Pi.sub_apply, Pi.add_apply] at hmon_ω hsub_ω hadd_ω
  linarith

private lemma ae_tendsto_oracleWalk_atTop
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    (hFO : IsFirstOrderOracle run P) (hZO : IsZerothOrderOracle run P)
    (hpgpf : run.inp.pg + run.inp.pf < 1 / 2) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦
      ∑ i ∈ Finset.range k,
        (2 * (run.eventA i ∩ run.eventB i).indicator (fun _ ↦ (1 : ℝ)) ω - 1)) atTop atTop := by
  let indAB : ℕ → Ω → ℝ := fun k ↦ (run.eventA k ∩ run.eventB k).indicator (fun _ ↦ (1 : ℝ))
  let condAB : ℕ → Ω → ℝ := fun k ↦ P[indAB k | run.ℱ_prev k]
  let dDiff : ℕ → Ω → ℝ := fun k ω ↦ indAB k ω - condAB k ω
  have hAB_next : ∀ k : ℕ, MeasurableSet[run.ℱ_prev (k + 1)] (run.eventA k ∩ run.eventB k) :=
    fun k ↦ (run.h_filt_next k _ (reg.measurableSet_eventA k)).inter (reg.measurableSet_eventB k)
  have hAB_amb : ∀ k : ℕ, MeasurableSet (run.eventA k ∩ run.eventB k) := fun k ↦
    run.ℱ_prev.le (k + 1) _ (hAB_next k)
  have hind_int : ∀ k : ℕ, Integrable (indAB k) P := fun k ↦
    (integrable_const (1 : ℝ)).indicator (hAB_amb k)
  have hc_int : ∀ k : ℕ, Integrable (condAB k) P := fun _ ↦ integrable_condExp
  have hd_smeas : ∀ k : ℕ, StronglyMeasurable[run.ℱ_prev (k + 1)] (dDiff k) := fun k ↦
    (stronglyMeasurable_const.indicator (hAB_next k)).sub
      (stronglyMeasurable_condExp.mono (run.ℱ_prev.mono (Nat.le_succ k)))
  have hd_int : ∀ k : ℕ, Integrable (dDiff k) P := fun k ↦
    (hind_int k).sub (hc_int k)
  have hd_ce : ∀ k : ℕ, P[dDiff k | run.ℱ_prev k] =ᵐ[P] 0 := fun k ↦ by
    have hsub := condExp_sub (hind_int k) (hc_int k) (run.ℱ_prev k)
    have hce_cond : P[condAB k | run.ℱ_prev k] = condAB k :=
      condExp_of_stronglyMeasurable (run.ℱ_prev.le k) stronglyMeasurable_condExp (hc_int k)
    change P[indAB k - condAB k | run.ℱ_prev k] =ᵐ[P] 0
    filter_upwards [hsub] with ω hω
    rw [hce_cond] at hω
    simp only [Pi.sub_apply, Pi.zero_apply] at hω ⊢
    linarith
  have hd_mart : IsMartingaleDifference dDiff run.ℱ_prev P :=
    (isMartingaleDifference_iff).mpr ⟨hd_smeas, hd_int, hd_ce⟩
  have hd_ae_bound : ∀ k : ℕ, ∀ᵐ ω ∂P, ‖dDiff k ω‖ ≤ 1 := by
    intro k
    have h0 : (0 : Ω → ℝ) ≤ᵐ[P] condAB k :=
      condExp_nonneg (ae_of_all P fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    have h1_raw : condAB k ≤ᵐ[P] P[fun _ : Ω ↦ (1 : ℝ) | run.ℱ_prev k] :=
      condExp_mono (hind_int k) (integrable_const (1 : ℝ))
        (ae_of_all P fun ω ↦ by by_cases h : ω ∈ run.eventA k ∩ run.eventB k <;> simp [indAB, h])
    have hconst : P[fun _ : Ω ↦ (1 : ℝ) | run.ℱ_prev k] = fun _ ↦ (1 : ℝ) :=
      condExp_const (run.ℱ_prev.le k) (1 : ℝ)
    filter_upwards [h0, h1_raw] with ω h0_ω h1_ω
    rw [hconst] at h1_ω
    simp only [Pi.zero_apply] at h0_ω
    have hind_bds : 0 ≤ indAB k ω ∧ indAB k ω ≤ 1 := by
      by_cases h : ω ∈ run.eventA k ∩ run.eventB k <;> simp [indAB, h]
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by dsimp [dDiff]; linarith, by dsimp [dDiff]; linarith⟩
  have hd_L2 : ∀ k : ℕ, MemLp (dDiff k) 2 P := fun k ↦
    MemLp.of_bound ((hd_smeas k).mono (run.ℱ_prev.le (k + 1))).aestronglyMeasurable 1
      (hd_ae_bound k)
  have hd_sq_bdd : ∃ C : ℝ, ∀ k : ℕ, ∫ ω, ‖dDiff k ω‖ ^ 2 ∂P ≤ C := by
    refine ⟨1, fun k ↦ ?_⟩
    have hle : (fun ω ↦ ‖dDiff k ω‖ ^ 2) ≤ᵐ[P] fun _ : Ω ↦ (1 : ℝ) := by
      filter_upwards [hd_ae_bound k] with ω hω
      have hsq := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hω
      simpa using hsq
    have hsq_int : Integrable (fun ω ↦ ‖dDiff k ω‖ ^ 2) P :=
      ((memLp_two_iff_integrable_sq ((hd_smeas k).mono
        (run.ℱ_prev.le (k + 1))).aestronglyMeasurable).mp (hd_L2 k)).congr
        (ae_of_all P fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
    calc ∫ ω, ‖dDiff k ω‖ ^ 2 ∂P
        ≤ ∫ _ : Ω, (1 : ℝ) ∂P := integral_mono_ae hsq_int (integrable_const (1 : ℝ)) hle
      _ = 1 := by simp
  have hslln := hd_mart.ae_tendsto_inv_succ_smul_martingaleSum_zero hd_L2 hd_sq_bdd
  have hcond_all : ∀ᵐ ω ∂P, ∀ i : ℕ, 1 - run.inp.pg - run.inp.pf ≤ condAB i ω :=
    ae_all_iff.mpr fun i ↦ condExp_indicator_eventA_inter_eventB_ge reg hFO hZO i
  filter_upwards [hslln, hcond_all] with ω hmart_ω hcond_ω
  let δ : ℝ := 1 - 2 * (run.inp.pg + run.inp.pf)
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hwalk_ge : ∀ k : ℕ,
      2 * martingaleSum dDiff k ω + (k : ℝ) * δ ≤
        ∑ i ∈ Finset.range k, (2 * indAB i ω - 1) := fun k ↦ by
    have heq :
        (∑ i ∈ Finset.range k, (2 * indAB i ω - 1)) =
          2 * martingaleSum dDiff k ω + ∑ i ∈ Finset.range k, (2 * condAB i ω - 1) := by
      rw [martingaleSum_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [dDiff]; ring
    have hsum_lb : (k : ℝ) * δ ≤ ∑ i ∈ Finset.range k, (2 * condAB i ω - 1) := by
      calc (k : ℝ) * δ
          = ∑ _i ∈ Finset.range k, δ := by simp
        _ ≤ ∑ i ∈ Finset.range k, (2 * condAB i ω - 1) :=
            Finset.sum_le_sum fun i _ ↦ by dsimp [δ]; linarith [hcond_ω i]
    linarith
  have hratio_zero : Tendsto (fun k : ℕ ↦ 2 * (((k : ℝ) + 1)⁻¹ * martingaleSum dDiff k ω))
      atTop (𝓝 0) := by
    simpa [smul_eq_mul] using tendsto_const_nhds.mul hmart_ω
  have hnat_ratio : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    have hev : ∀ᶠ k : ℕ in atTop, (k : ℝ) / ((k : ℝ) + 1) = 1 - ((k : ℝ) + 1)⁻¹ :=
      eventually_atTop.mpr ⟨0, fun k _ ↦ by
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]; ring⟩
    refine Tendsto.congr' (hev.mono fun k hk ↦ hk.symm) ?_
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hinv
  have hfactor : Tendsto
      (fun k : ℕ ↦ 2 * (((k : ℝ) + 1)⁻¹ * martingaleSum dDiff k ω) +
        ((k : ℝ) / ((k : ℝ) + 1)) * δ)
      atTop (𝓝 δ) := by
    have h := hratio_zero.add (hnat_ratio.mul_const δ)
    simpa using h
  have hev_lb : ∀ᶠ k : ℕ in atTop,
      ((k : ℝ) + 1) * (δ / 2) ≤
        ∑ i ∈ Finset.range k, (2 * indAB i ω - 1) := by
    filter_upwards [hfactor.eventually (Ici_mem_nhds (half_lt_self hδ_pos))] with k hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hk hk1_pos.le
    have hrewrite :
        ((k : ℝ) + 1) * (2 * (((k : ℝ) + 1)⁻¹ * martingaleSum dDiff k ω) +
            ((k : ℝ) / ((k : ℝ) + 1)) * δ) =
          2 * martingaleSum dDiff k ω + (k : ℝ) * δ := by
      field_simp [hk1_pos.ne']
    rw [hrewrite] at h1
    exact h1.trans (hwalk_ge k)
  have hlin_top : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * (δ / 2)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const (half_pos hδ_pos)
  exact tendsto_atTop_mono' atTop hev_lb hlin_top

/-! ### 2. Unconditional Almost-Sure Stationarity Convergence -/

private lemma liminf_norm_Q_eq_zero_of_walk_and_delta
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {KBar : Ω → ℕ} {muHat : ℝ} (hStab : MeritStabilizes run KBar muHat) (ω : Ω)
    (hwalk : Tendsto (fun k : ℕ ↦
      ∑ i ∈ Finset.range k,
        (2 * (run.eventA i ∩ run.eventB i).indicator (fun _ ↦ (1 : ℝ)) ω - 1))
      atTop atTop)
    (hδ_zero : Tendsto (fun k : ℕ ↦ run.delta k ω) atTop (𝓝 0)) :
    Filter.liminf (fun k : ℕ ↦ ‖run.Q k ω‖) atTop = 0 := by
  have hbdd := isBoundedUnder_norm_Q reg ω
  have hlim_nn : 0 ≤ Filter.liminf (fun k : ℕ ↦ ‖run.Q k ω‖) atTop :=
    Filter.le_liminf_of_le hbdd.2.2.2 (Eventually.of_forall fun _ ↦ norm_nonneg _)
  by_contra hne
  have hlim_pos : 0 < Filter.liminf (fun k : ℕ ↦ ‖run.Q k ω‖) atTop :=
    lt_of_le_of_ne hlim_nn (Ne.symm hne)
  let ε₁ : ℝ := Filter.liminf (fun k : ℕ ↦ ‖run.Q k ω‖) atTop / 2
  have hε₁_pos : 0 < ε₁ := half_pos hlim_pos
  have hε₁_lt : ε₁ < Filter.liminf (fun k : ℕ ↦ ‖run.Q k ω‖) atTop := half_lt_self hlim_pos
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hε₁_lt hbdd.2.2.1)
  let K₁ : ℕ := max K₀ (KBar ω)
  let φ : ℝ :=
    min ((1 - run.inp.eta) * run.inp.kappaFcd /
        (4 * run.inp.kappaF + 8 * upsilon1 reg muHat +
          run.inp.kappaG * run.inp.kappaFcd * (1 - run.inp.eta)))
      (1 / (run.inp.kappaG + reg.kappaB + run.inp.theta 0))
  have hφ_pos : 0 < φ := by
    have := sub_pos.mpr run.inp.heta.2
    have := run.inp.hkappaFcd.1
    have := run.inp.hkappaF.1
    have := upsilon1_pos reg muHat
    have := run.inp.hkappaG
    have := reg.hkappaB_ge_one
    have := run.inp.htheta_pos 0
    positivity
  let a : ℝ := min (run.inp.deltaMax / run.inp.gamma) (min (φ * ε₁) run.inp.epsS)
  have ha_pos : 0 < a := by
    have := run.inp.hdeltaMax
    have := zero_lt_one.trans run.inp.hgamma
    have := run.inp.hepsS.1
    positivity
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hδ_zero.eventually (Iic_mem_nhds ha_pos))
  let K₁' : ℕ := max K₁ K₂
  let b : ℕ → ℝ := fun k ↦ Real.log (run.delta k ω / a) / Real.log run.inp.gamma
  have hlogγ_pos : 0 < Real.log run.inp.gamma := Real.log_pos run.inp.hgamma
  have hb_nonpos : ∀ k : ℕ, K₁' ≤ k → b k ≤ 0 := fun k hk ↦ by
    have hδ_le_a : run.delta k ω ≤ a := hK₂ k ((le_max_right K₁ K₂).trans hk)
    have hratio_pos : 0 < run.delta k ω / a := div_pos (run.delta_bounds k ω).1 ha_pos
    have hratio_le : run.delta k ω / a ≤ 1 := (div_le_one ha_pos).mpr hδ_le_a
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hratio_pos.le hratio_le) hlogγ_pos.le
  let w : ℕ → ℝ := fun k ↦
    ∑ i ∈ Finset.range k, (2 * (run.eventA i ∩ run.eventB i).indicator (fun _ ↦ (1 : ℝ)) ω - 1)
  have hstep : ∀ k : ℕ, K₁' ≤ k → w (k + 1) - w k ≤ b (k + 1) - b k := by
    intro k hk
    have hk_K₁ : K₁ ≤ k := (le_max_left K₁ K₂).trans hk
    have hk_K₀ : K₀ ≤ k := (le_max_left K₀ (KBar ω)).trans hk_K₁
    have hk_KBar : KBar ω ≤ k := (le_max_right K₀ (KBar ω)).trans hk_K₁
    have hδ_le_a : run.delta k ω ≤ a := hK₂ k ((le_max_right K₁ K₂).trans hk)
    have hQ_ge : ε₁ ≤ ‖run.Q k ω‖ := (hK₀ k hk_K₀).le
    by_cases hAB : ω ∈ run.eventA k ∩ run.eventB k
    · have hδ_succ_bound :
          run.delta k ω ≤
            min ((1 - run.inp.eta) * run.inp.kappaFcd * ‖run.Q k ω‖ /
                (4 * run.inp.kappaF + 8 * upsilon1 reg muHat +
                  run.inp.kappaG * run.inp.kappaFcd * (1 - run.inp.eta)))
              (min (‖run.Q k ω‖ / (run.inp.kappaG + reg.kappaB + run.inp.theta 0))
                run.inp.epsS) := by
        refine hδ_le_a.trans ((min_le_right _ _).trans ?_)
        have h1mη_pos : 0 ≤ 1 - run.inp.eta := (sub_pos.mpr run.inp.heta.2).le
        have hden1_nn : 0 ≤ 4 * run.inp.kappaF + 8 * upsilon1 reg muHat +
            run.inp.kappaG * run.inp.kappaFcd * (1 - run.inp.eta) := by
          have := run.inp.hkappaF.1; have := upsilon1_pos reg muHat
          have := run.inp.hkappaG; have := run.inp.hkappaFcd.1; positivity
        have hden2_nn : 0 ≤ run.inp.kappaG + reg.kappaB + run.inp.theta 0 := by
          have := run.inp.hkappaG; have := reg.hkappaB_ge_one
          have := run.inp.htheta_pos 0; positivity
        have hφ_Q : φ * ε₁ ≤
            min ((1 - run.inp.eta) * run.inp.kappaFcd * ‖run.Q k ω‖ /
                (4 * run.inp.kappaF + 8 * upsilon1 reg muHat +
                  run.inp.kappaG * run.inp.kappaFcd * (1 - run.inp.eta)))
              (‖run.Q k ω‖ / (run.inp.kappaG + reg.kappaB + run.inp.theta 0)) := by
          refine le_min ?_ ?_
          · calc φ * ε₁
                ≤ ((1 - run.inp.eta) * run.inp.kappaFcd /
                    (4 * run.inp.kappaF + 8 * upsilon1 reg muHat +
                      run.inp.kappaG * run.inp.kappaFcd * (1 - run.inp.eta))) * ε₁ :=
                  mul_le_mul_of_nonneg_right (min_le_left _ _) hε₁_pos.le
              _ = (1 - run.inp.eta) * run.inp.kappaFcd * ε₁ /
                    (4 * run.inp.kappaF + 8 * upsilon1 reg muHat +
                      run.inp.kappaG * run.inp.kappaFcd * (1 - run.inp.eta)) := by ring
              _ ≤ (1 - run.inp.eta) * run.inp.kappaFcd * ‖run.Q k ω‖ /
                    (4 * run.inp.kappaF + 8 * upsilon1 reg muHat +
                      run.inp.kappaG * run.inp.kappaFcd * (1 - run.inp.eta)) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hQ_ge (mul_nonneg h1mη_pos run.inp.hkappaFcd.1.le))
                    hden1_nn
          · calc φ * ε₁
                ≤ (1 / (run.inp.kappaG + reg.kappaB + run.inp.theta 0)) * ε₁ :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) hε₁_pos.le
              _ = ε₁ / (run.inp.kappaG + reg.kappaB + run.inp.theta 0) := by ring
              _ ≤ ‖run.Q k ω‖ / (run.inp.kappaG + reg.kappaB + run.inp.theta 0) :=
                  div_le_div_of_nonneg_right hQ_ge hden2_nn
        exact le_min ((min_le_left _ _).trans (hφ_Q.trans (min_le_left _ _)))
          (le_min ((min_le_left _ _).trans (hφ_Q.trans (min_le_right _ _))) (min_le_right _ _))
      have hsucc := isSuccessfulIter_of_delta_le reg hStab hk_KBar hAB.1 hAB.2 hδ_succ_bound
      have hδ_mul : run.inp.gamma * run.delta k ω ≤ run.inp.deltaMax := by
        have h := hδ_le_a.trans (min_le_left _ _)
        exact (le_div_iff₀' (zero_lt_one.trans run.inp.hgamma)).mp h
      have hδ_next : run.delta (k + 1) ω = run.inp.gamma * run.delta k ω := by
        rw [(run.step_of_successful hsucc).2.2.1, min_eq_left hδ_mul]
      have hb_diff : b (k + 1) - b k = 1 := by
        dsimp only [b]
        have heq : run.delta (k + 1) ω / a = run.inp.gamma * (run.delta k ω / a) := by
          rw [hδ_next]; ring
        rw [heq, Real.log_mul (zero_lt_one.trans run.inp.hgamma).ne'
          (div_pos (run.delta_bounds k ω).1 ha_pos).ne']
        field_simp [hlogγ_pos.ne']; ring
      have hw_diff : w (k + 1) - w k = 1 := by
        dsimp only [w]
        rw [Finset.sum_range_succ, add_sub_cancel_left, Set.indicator_of_mem hAB]
        ring
      rw [hb_diff, hw_diff]
    · have hδ_lb : run.delta k ω / run.inp.gamma ≤ run.delta (k + 1) ω := by
        have hγ_pos : 0 < run.inp.gamma := zero_lt_one.trans run.inp.hgamma
        by_cases hsucc : run.IsSuccessfulIter k ω
        · rw [(run.step_of_successful hsucc).2.2.1]
          refine le_min ?_ ?_
          · exact (div_le_self (run.delta_bounds k ω).1.le run.inp.hgamma.le).trans
              (le_mul_of_one_le_left (run.delta_bounds k ω).1.le run.inp.hgamma.le)
          · exact (div_le_div_of_nonneg_right (run.delta_bounds k ω).2 hγ_pos.le).trans
              (div_le_self run.inp.hdeltaMax.le run.inp.hgamma.le)
        · rw [(run.step_of_unsuccessful hsucc).2.2.1]
      have hb_diff : -1 ≤ b (k + 1) - b k := by
        dsimp only [b]
        have hγ_pos : 0 < run.inp.gamma := zero_lt_one.trans run.inp.hgamma
        have hdiv : (run.delta k ω / a) / run.inp.gamma ≤ run.delta (k + 1) ω / a := by
          rw [div_div, mul_comm a run.inp.gamma, ← div_div]
          exact div_le_div_of_nonneg_right hδ_lb ha_pos.le
        have hlog_le := Real.log_le_log
          (div_pos (div_pos (run.delta_bounds k ω).1 ha_pos) hγ_pos) hdiv
        rw [Real.log_div (div_pos (run.delta_bounds k ω).1 ha_pos).ne' hγ_pos.ne'] at hlog_le
        have hdiv_le := div_le_div_of_nonneg_right hlog_le hlogγ_pos.le
        have h1 : (Real.log (run.delta k ω / a) - Real.log run.inp.gamma) /
            Real.log run.inp.gamma =
            Real.log (run.delta k ω / a) / Real.log run.inp.gamma - 1 := by
          field_simp [hlogγ_pos.ne']
        linarith
      have hw_diff : w (k + 1) - w k = -1 := by
        dsimp only [w]
        rw [Finset.sum_range_succ, add_sub_cancel_left, Set.indicator_of_notMem hAB]
        ring
      linarith
  have hcomp : ∀ j : ℕ, w (K₁' + j) - w K₁' ≤ b (K₁' + j) - b K₁' := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
        have hs := hstep (K₁' + j) (Nat.le_add_right K₁' j)
        rw [← add_assoc]
        linarith
  have hw_ub : ∀ j : ℕ, w (K₁' + j) ≤ w K₁' - b K₁' := fun j ↦ by
    have h1 := hcomp j
    have h2 := hb_nonpos (K₁' + j) (Nat.le_add_right K₁' j)
    linarith
  have hshift_top : Tendsto (fun j : ℕ ↦ w (K₁' + j)) atTop atTop :=
    (hwalk.comp (tendsto_add_atTop_nat K₁')).congr
      fun j ↦ by dsimp only [Function.comp_def, w]; rw [Nat.add_comm K₁' j]
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hshift_top.eventually_gt_atTop (w K₁' - b K₁'))
  linarith [hw_ub j, hj j le_rfl]

/-- Unconditional almost-sure stationarity convergence: under `BarrierRegularity`,
`MeritStabilizes`, `IsFirstOrderOracle`, `IsZerothOrderOracle`, an admissible Lyapunov weight `ν`,
`p_f ≤ ((1 - ν)² / (16 ν²)) (1 - 1 / γ)²`, and `p_g + p_f < 1 / 2`, the true projected
stationarity residual satisfies `liminf_{k → ∞} ‖Q_k‖ = 0` almost surely. -/
theorem ae_liminf_norm_Q_eq_zero
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {KBar : Ω → ℕ} {muHat ν : ℝ}
    (hStab : MeritStabilizes run KBar muHat)
    (hFO : IsFirstOrderOracle run P)
    (hZO : IsZerothOrderOracle run P)
    (hν : IsLyapunovWeight run.inp ν)
    (hpf : run.inp.pf ≤ ((1 - ν) ^ 2 / (16 * ν ^ 2)) * (1 - 1 / run.inp.gamma) ^ 2)
    (hpgpf : run.inp.pg + run.inp.pf < 1 / 2) :
    ∀ᵐ ω ∂P, Filter.liminf (fun k : ℕ ↦ ‖run.Q k ω‖) atTop = 0 := by
  filter_upwards [ae_tendsto_oracleWalk_atTop reg hFO hZO hpgpf,
    ae_tendsto_delta_zero reg hStab hZO hν hpf] with ω hwalk hδ
  exact liminf_norm_Q_eq_zero_of_walk_and_delta reg hStab ω hwalk hδ

/-- Almost-sure `liminf_{k → ∞} ‖Q_k‖ = 0` under bounded gradient error: replacing
`MeritStabilizes` by `HasBoundedGradError` via pathwise merit-parameter stabilization yields
`liminf_{k → ∞} ‖Q_k‖ = 0` almost surely. -/
theorem ae_liminf_norm_Q_eq_zero_of_hasBoundedGradError
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {M ν : ℝ}
    (hGrad : HasBoundedGradError run M)
    (hFO : IsFirstOrderOracle run P)
    (hZO : IsZerothOrderOracle run P)
    (hν : IsLyapunovWeight run.inp ν)
    (hpf : run.inp.pf ≤ ((1 - ν) ^ 2 / (16 * ν ^ 2)) * (1 - 1 / run.inp.gamma) ^ 2)
    (hpgpf : run.inp.pg + run.inp.pf < 1 / 2) :
    ∀ᵐ ω ∂P, Filter.liminf (fun k : ℕ ↦ ‖run.Q k ω‖) atTop = 0 := by
  obtain ⟨KBar, hStab⟩ := exists_meritStabilizes_of_hasBoundedGradError reg hGrad
  exact ae_liminf_norm_Q_eq_zero reg hStab hFO hZO hν hpf hpgpf

private lemma exists_subseq_tendsto_zero_of_liminf_eq_zero {q : ℕ → ℝ}
    (hq_nn : ∀ k : ℕ, 0 ≤ q k) (hbdd : IsCoboundedUnder (· ≥ ·) atTop q)
    (hlim : Filter.liminf q atTop = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun l ↦ q (φ l)) atTop (𝓝 0) := by
  classical
  have hfreq : ∀ l : ℕ, ∃ᶠ k : ℕ in atTop, q k < 1 / ((l : ℝ) + 1) := fun l ↦
    frequently_lt_of_liminf_lt hbdd (by rw [hlim]; positivity)
  let step : ℕ → ℕ → ℕ := fun l prev ↦
    Nat.find ((frequently_atTop.mp (hfreq (l + 1))) (prev + 1))
  let φ : ℕ → ℕ := Nat.rec (Nat.find ((frequently_atTop.mp (hfreq 0)) 0)) step
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun l ↦ by
    have hsp := (Nat.find_spec ((frequently_atTop.mp (hfreq (l + 1))) (φ l + 1))).1
    change φ l < step l (φ l)
    exact Nat.lt_of_succ_le hsp
  have hφ_lt : ∀ l : ℕ, q (φ l) < 1 / ((l : ℝ) + 1) := by
    intro l
    cases l with
    | zero =>
        simpa [φ] using (Nat.find_spec ((frequently_atTop.mp (hfreq 0)) 0)).2
    | succ l =>
        simpa [φ, step] using (Nat.find_spec ((frequently_atTop.mp (hfreq (l + 1))) (φ l + 1))).2
  have hinv : Tendsto (fun l : ℕ ↦ 1 / ((l : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr
      fun l ↦ (one_div ((l : ℝ) + 1)).symm
  exact ⟨φ, hφ_mono,
    squeeze_zero (fun l ↦ hq_nn (φ l)) (fun l ↦ (hφ_lt l).le) hinv⟩

/-- Almost-sure existence of a stationarity-vanishing subsequence `φ : ℕ → ℕ` with
`‖Q_{φ(l)}‖ → 0`. -/
theorem ae_exists_subseq_norm_Q_tendsto_zero
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {KBar : Ω → ℕ} {muHat ν : ℝ}
    (hStab : MeritStabilizes run KBar muHat)
    (hFO : IsFirstOrderOracle run P)
    (hZO : IsZerothOrderOracle run P)
    (hν : IsLyapunovWeight run.inp ν)
    (hpf : run.inp.pf ≤ ((1 - ν) ^ 2 / (16 * ν ^ 2)) * (1 - 1 / run.inp.gamma) ^ 2)
    (hpgpf : run.inp.pg + run.inp.pf < 1 / 2) :
    ∀ᵐ ω ∂P, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun l ↦ ‖run.Q (φ l) ω‖) atTop (𝓝 0) := by
  filter_upwards [ae_liminf_norm_Q_eq_zero reg hStab hFO hZO hν hpf hpgpf] with ω hlim
  exact exists_subseq_tendsto_zero_of_liminf_eq_zero
    (fun _ ↦ norm_nonneg _) (isBoundedUnder_norm_Q reg ω).2.2.2 hlim

/-! ### 3. Sharp Barrier KKT Residual Convergence and KKT Cluster Limits -/

/-- Pathwise sharp transfer: whenever `liminf_{k → ∞} ‖Q_k(ω)‖ = 0` and `‖S_k(ω)⁻¹‖ ≤ κ_S`
uniformly in `k`, we have `liminf_{k → ∞} ‖∇ L_{θ_k}‖ = 0`. -/
theorem liminf_norm_barrierKKTResidual_eq_zero_of_liminf_norm_Q_eq_zero
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (ω : Ω)
    (hQ : Filter.liminf (fun k : ℕ ↦ ‖run.Q k ω‖) atTop = 0)
    {κS : ℝ} (hS : ∀ k : ℕ, ‖slackDiagInv (run.s k ω)‖ ≤ κS) :
    Filter.liminf (fun k : ℕ ↦
      ‖barrierKKTResidual run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω)
        (trueLambda run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω))
        (trueTau (run.inp.theta k) (run.s k ω))‖) atTop = 0 := by
  let res : ℕ → ℝ := fun k ↦
    ‖barrierKKTResidual run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω)
      (trueLambda run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω))
      (trueTau (run.inp.theta k) (run.s k ω))‖
  have hbdd_res := isBoundedUnder_norm_barrierKKTResidual_of_slackDiagInv_le reg ω hS
  have hbdd_Q := isBoundedUnder_norm_Q reg ω
  have hlim_ge : 0 ≤ Filter.liminf res atTop :=
    Filter.le_liminf_of_le hbdd_res.2.2.2 (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hlim_le : Filter.liminf res atTop ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hκS_nn : 0 ≤ κS := (norm_nonneg _).trans (hS 0)
    let C : ℝ := 1 + Real.sqrt reg.kappa2A * κS
    have hC_pos : 0 < C := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_lt_of_lt_liminf (half_lt_self hpos) hbdd_res.2.2.1)
    have hfreq := frequently_atTop.mp
      (frequently_lt_of_liminf_lt hbdd_Q.2.2.2 (by rw [hQ]; exact div_pos (half_pos hpos) hC_pos))
    obtain ⟨k, hkN, hQk⟩ := hfreq N
    have hres_le : res k ≤ C * ‖run.Q k ω‖ :=
      norm_barrierKKTResidual_le_of_slackDiagInv_le reg (hS k)
    have hlt : res k < Filter.liminf res atTop / 2 := hres_le.trans_lt
      (by have hmul := mul_lt_mul_of_pos_left hQk hC_pos
          rwa [mul_div_cancel₀ _ hC_pos.ne'] at hmul)
    linarith [hN k hkN]
  exact le_antisymm hlim_le hlim_ge

/-- Almost-sure barrier KKT residual liminf convergence under bounded inverse slacks: under
`BarrierRegularity`, `MeritStabilizes`, probabilistic oracle conditions, admissible `ν`, and an
almost-sure uniform bound `∃ κ_S, ∀ k, ‖S_k⁻¹‖ ≤ κ_S`, we have
`liminf_{k → ∞} ‖∇ L_{θ_k}‖ = 0` almost surely. -/
theorem ae_liminf_norm_barrierKKTResidual_eq_zero_of_slackDiagInv_le
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {KBar : Ω → ℕ} {muHat ν : ℝ}
    (hStab : MeritStabilizes run KBar muHat)
    (hFO : IsFirstOrderOracle run P)
    (hZO : IsZerothOrderOracle run P)
    (hν : IsLyapunovWeight run.inp ν)
    (hpf : run.inp.pf ≤ ((1 - ν) ^ 2 / (16 * ν ^ 2)) * (1 - 1 / run.inp.gamma) ^ 2)
    (hpgpf : run.inp.pg + run.inp.pf < 1 / 2)
    (hS : ∀ᵐ ω ∂P, ∃ κS : ℝ, ∀ k : ℕ, ‖slackDiagInv (run.s k ω)‖ ≤ κS) :
    ∀ᵐ ω ∂P, Filter.liminf (fun k : ℕ ↦
      ‖barrierKKTResidual run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω)
        (trueLambda run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω))
        (trueTau (run.inp.theta k) (run.s k ω))‖) atTop = 0 := by
  filter_upwards [ae_liminf_norm_Q_eq_zero reg hStab hFO hZO hν hpf hpgpf, hS] with
    ω hQ ⟨κS, hS_ω⟩
  exact liminf_norm_barrierKKTResidual_eq_zero_of_liminf_norm_Q_eq_zero reg ω hQ hS_ω

/-- Almost-sure barrier KKT residual liminf convergence under `HasBoundedGradError` and almost-sure
uniform inverse-slack boundedness. -/
theorem ae_liminf_norm_barrierKKTResidual_eq_zero_of_hasBoundedGradError_of_slackDiagInv_le
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {M ν : ℝ}
    (hGrad : HasBoundedGradError run M)
    (hFO : IsFirstOrderOracle run P)
    (hZO : IsZerothOrderOracle run P)
    (hν : IsLyapunovWeight run.inp ν)
    (hpf : run.inp.pf ≤ ((1 - ν) ^ 2 / (16 * ν ^ 2)) * (1 - 1 / run.inp.gamma) ^ 2)
    (hpgpf : run.inp.pg + run.inp.pf < 1 / 2)
    (hS : ∀ᵐ ω ∂P, ∃ κS : ℝ, ∀ k : ℕ, ‖slackDiagInv (run.s k ω)‖ ≤ κS) :
    ∀ᵐ ω ∂P, Filter.liminf (fun k : ℕ ↦
      ‖barrierKKTResidual run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω)
        (trueLambda run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω))
        (trueTau (run.inp.theta k) (run.s k ω))‖) atTop = 0 := by
  obtain ⟨KBar, hStab⟩ := exists_meritStabilizes_of_hasBoundedGradError reg hGrad
  exact ae_liminf_norm_barrierKKTResidual_eq_zero_of_slackDiagInv_le
    reg hStab hFO hZO hν hpf hpgpf hS

private lemma norm_slackDiagInv_le_of_entry_le {n : ℕ} {s : EuclideanSpace ℝ (Fin n)}
    (hs : IsStrictlyPositiveSlack s) {κS : ℝ} (hκS : 0 ≤ κS)
    (hle : ∀ i : Fin n, (s i)⁻¹ ≤ κS) :
    ‖slackDiagInv s‖ ≤ κS := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hκS fun v ↦ ?_
  change ‖(slackDiagInv s).toEuclideanLin v‖ ≤ κS * ‖v‖
  have hsq : ‖(slackDiagInv s).toEuclideanLin v‖ ^ 2 ≤ (κS * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [toEuclideanLin_slackDiagInv_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      mul_pow]
    have hinv_nn : 0 ≤ (s i)⁻¹ := (inv_pos.mpr (hs.pos i)).le
    have hinv_sq : ((s i)⁻¹) ^ 2 ≤ κS ^ 2 := (sq_le_sq₀ hinv_nn hκS).mpr (hle i)
    exact mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hκS (norm_nonneg _))).mp hsq

/-- Subsequence KKT limit theorem from `‖Q_{φ(l)}‖ → 0` under bounded inverse slacks along `φ`:
any cluster point `xStar` of `{x_{φ(l)}}` satisfying LICQ is a KKT point of
`toNonlinearProgram run.f run.c run.h`. -/
theorem isKKTPoint_of_subseq_norm_Q_tendsto_zero_of_slackDiagInv_le
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (ω : Ω)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hQ : Tendsto (fun l ↦ ‖run.Q (φ l) ω‖) atTop (𝓝 0))
    {κS : ℝ} (hS : ∀ l : ℕ, ‖slackDiagInv (run.s (φ l) ω)‖ ≤ κS)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : MapClusterPt xStar atTop (fun l ↦ run.x (φ l) ω))
    (hLICQ : (toNonlinearProgram run.f run.c run.h).HasLICQ xStar) :
    ∃ (lamStar : EuclideanSpace ℝ (Fin m)) (tauStar : EuclideanSpace ℝ (Fin n)),
      IsKKTTriple run.f run.c run.h xStar lamStar tauStar ∧
        (toNonlinearProgram run.f run.c run.h).IsKKTPoint xStar lamStar.ofLp tauStar.ofLp := by
  have hκS_nn : 0 ≤ κS := (norm_nonneg _).trans (hS 0)
  let C : ℝ := 1 + Real.sqrt reg.kappa2A * κS
  have hC_nn : 0 ≤ C := by positivity
  have hRes : Tendsto (fun l ↦
      ‖barrierKKTResidual run.f run.c run.h (run.inp.theta (φ l))
        (run.x (φ l) ω) (run.s (φ l) ω)
        (trueLambda run.f run.c run.h (run.inp.theta (φ l)) (run.x (φ l) ω) (run.s (φ l) ω))
        (trueTau (run.inp.theta (φ l)) (run.s (φ l) ω))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      (by simpa using hQ.const_mul C)
    exact norm_barrierKKTResidual_le_of_slackDiagInv_le reg (hS l)
  exact isKKTPoint_of_subseq_barrierKKTResidual_tendsto_zero reg ω hφ hRes hxStar hLICQ

/-- Subsequence KKT limit theorem from `‖Q_{φ(l)}‖ → 0` at a strictly inequality-feasible cluster
point `xStar`: if `x_{φ(l)} → xStar`, `∀ i, h(xStar) i < 0`, and `xStar` satisfies LICQ, then
`‖S_{φ(l)}⁻¹‖` is automatically bounded along `φ`, `‖∇ L_{θ_{φ(l)}}‖ → 0`, and `xStar` is a KKT
point of `toNonlinearProgram run.f run.c run.h`. -/
theorem isKKTPoint_of_subseq_norm_Q_tendsto_zero_of_strict_ineq
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (ω : Ω)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hQ : Tendsto (fun l ↦ ‖run.Q (φ l) ω‖) atTop (𝓝 0))
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hx_lim : Tendsto (fun l ↦ run.x (φ l) ω) atTop (𝓝 xStar))
    (hh_neg : ∀ i : Fin n, run.h xStar i < 0)
    (hLICQ : (toNonlinearProgram run.f run.c run.h).HasLICQ xStar) :
    ∃ (lamStar : EuclideanSpace ℝ (Fin m)) (tauStar : EuclideanSpace ℝ (Fin n)),
      IsKKTTriple run.f run.c run.h xStar lamStar tauStar ∧
        (toNonlinearProgram run.f run.c run.h).IsKKTPoint xStar lamStar.ofLp tauStar.ofLp := by
  have hhs_zero : Tendsto (fun l ↦ run.h (run.x (φ l) ω) + run.s (φ l) ω) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hQ
    calc ‖run.h (run.x (φ l) ω) + run.s (φ l) ω‖
        = ‖vsnd (run.vartheta (φ l) ω)‖ := by
          rw [TRIPSQPRun.vartheta_def, constraintResidual_def, vsnd_vcat]
      _ ≤ ‖run.vartheta (φ l) ω‖ := norm_vsnd_le _
      _ = ‖vsnd (run.Q (φ l) ω)‖ := by
          rw [TRIPSQPRun.Q_def, trueStationarity_def, TRIPSQPRun.vartheta_def, vsnd_vcat]
      _ ≤ ‖run.Q (φ l) ω‖ := norm_vsnd_le _
  have hs_lim : Tendsto (fun l ↦ run.s (φ l) ω) atTop (𝓝 (-run.h xStar)) := by
    have heq : (fun l ↦ run.s (φ l) ω) =
        fun l ↦ (run.h (run.x (φ l) ω) + run.s (φ l) ω) - run.h (run.x (φ l) ω) := by
      ext l; abel_nf
    rw [heq]
    simpa using hhs_zero.sub ((reg.hh_c1.continuous.tendsto xStar).comp hx_lim)
  have hev_coord : ∀ i : Fin n, ∃ L : ℕ, ∀ l ≥ L, (-run.h xStar i) / 2 ≤ run.s (φ l) ω i := by
    intro i
    have hlim_i : Tendsto (fun l ↦ run.s (φ l) ω i) atTop (𝓝 (-run.h xStar i)) :=
      ((EuclideanSpace.proj i).continuous.tendsto (-run.h xStar)).comp hs_lim
    exact eventually_atTop.mp
      (hlim_i.eventually (Ici_mem_nhds (half_lt_self (neg_pos.mpr (hh_neg i)))))
  choose L_of hL_of using hev_coord
  let L : ℕ := Finset.univ.sup L_of
  let tailBound : ℝ := ∑ i : Fin n, 2 / (-run.h xStar i)
  let headBound : ℝ := ∑ l ∈ Finset.range L, ∑ i : Fin n, (run.s (φ l) ω i)⁻¹
  let κS : ℝ := tailBound + headBound
  have htail_nn : 0 ≤ tailBound :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (by norm_num) (neg_pos.mpr (hh_neg i)).le
  have hhead_nn : 0 ≤ headBound := Finset.sum_nonneg fun l _ ↦
    Finset.sum_nonneg fun i _ ↦
      inv_nonneg.mpr ((run.slack_pos_and_fraction_to_boundary (φ l) ω).1.pos i).le
  have hS_bdd : ∀ l : ℕ, ‖slackDiagInv (run.s (φ l) ω)‖ ≤ κS := fun l ↦ by
    refine norm_slackDiagInv_le_of_entry_le
      (run.slack_pos_and_fraction_to_boundary (φ l) ω).1 (add_nonneg htail_nn hhead_nn) fun i ↦ ?_
    by_cases hl : L ≤ l
    · have hs_ge : (-run.h xStar i) / 2 ≤ run.s (φ l) ω i :=
        hL_of i l ((Finset.le_sup (Finset.mem_univ i)).trans hl)
      have hpos_half : 0 < (-run.h xStar i) / 2 := half_pos (neg_pos.mpr (hh_neg i))
      have hinv : (run.s (φ l) ω i)⁻¹ ≤ 2 / (-run.h xStar i) := by
        simpa [one_div, inv_div] using inv_anti₀ hpos_half hs_ge
      have hterm : 2 / (-run.h xStar i) ≤ tailBound :=
        Finset.single_le_sum (fun j _ ↦ div_nonneg (by norm_num) (neg_pos.mpr (hh_neg j)).le)
          (Finset.mem_univ i)
      exact hinv.trans (hterm.trans (le_add_of_nonneg_right hhead_nn))
    · have hl_lt : l ∈ Finset.range L := Finset.mem_range.mpr (Nat.lt_of_not_le hl)
      have hinner : (run.s (φ l) ω i)⁻¹ ≤ ∑ j : Fin n, (run.s (φ l) ω j)⁻¹ :=
        Finset.single_le_sum
          (fun j _ ↦ inv_nonneg.mpr ((run.slack_pos_and_fraction_to_boundary (φ l) ω).1.pos j).le)
          (Finset.mem_univ i)
      have houter : (∑ j : Fin n, (run.s (φ l) ω j)⁻¹) ≤ headBound :=
        Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun j _ ↦
          inv_nonneg.mpr ((run.slack_pos_and_fraction_to_boundary (φ r) ω).1.pos j).le) hl_lt
      exact (hinner.trans houter).trans (le_add_of_nonneg_left htail_nn)
  exact isKKTPoint_of_subseq_norm_Q_tendsto_zero_of_slackDiagInv_le reg ω hφ hQ hS_bdd
    hx_lim.mapClusterPt hLICQ

end Papers.arxiv_2603_10230
