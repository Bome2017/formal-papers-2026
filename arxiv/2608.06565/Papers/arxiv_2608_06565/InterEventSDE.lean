module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "Smoothness of the
   survival probability in models with a random environment: the annuity and mixed cases",
   arXiv:2608.06565, https://arxiv.org/abs/2608.06565. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2608_06565.Renewal
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

/-!
# Section 2 Inter-Event Affine Itô SDE and Càdlàg Jump Identities

This module proves that between events `capitalProcess` evolves as a continuous Brownian Itô
process solving `dY_t = (a_i Y_t + c_i) dt + σ_i Y_t dW_t` (`isItoProcess_preEvent_diffusion`
and `isItoProcess_stoppedPreEvent`), characterizes `theta`, `capitalProcess`, and
`stochasticAssetFactor` across all inter-event intervals `[τ_n, τ_{n+1})`
(`theta_eq_regimeAtStep_of_mem_Ico`, `capitalProcess_eq_affineDiffusionPath_of_mem_Ico`,
`stochasticAssetFactor_eq_of_mem_Ico`), and establishes the left-hand limit `X^{i,u}_{τ_{n+1}-}`
(`tendsto_capitalProcess_nhdsLT_arrivalTime`) and càdlàg jump identity at arrival times `τ_{n+1}`
(`capitalProcess_at_arrivalTime`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06565

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace RandomEnvModel

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

/-! ### 4. Inter-Event Itô SDE and Càdlàg Jump Identities for `capitalProcess` -/

private lemma stepIdx_eq_some_of_mem_Ico (m : RandomEnvModel E Ω) (i : E) (n : ℕ) {t : ℝ≥0}
    {ω : Ω} (ht_lo : m.arrivalTime i n ω ≤ t) (ht_hi : t < m.arrivalTime i (n + 1) ω) :
    stepIdx m.env i (m.W · ω) (fun k j ↦ m.stepWait k j ω)
      (fun k j ↦ m.stepMark k j ω) t = some n :=
  (stepIdx_eq_some_iff m.env i 0 (m.W · ω) (fun k j ↦ m.stepWait k j ω)
    (fun k j ↦ m.stepMark k j ω) t n).mpr
    ⟨by rwa [← m.arrivalTime_eq_stepRec i 0 n ω],
     by rwa [← m.arrivalTime_eq_stepRec i 0 (n + 1) ω]⟩

/-- Before the first event time `T_i` (where `m.capitalProcess i u t ω = affineDiffusionPath ...`
by `capitalProcess_preEvent`), the regime-`i` diffusion is a continuous Brownian Itô process
solving `dY_t = (a_i Y_t + c_i) dt + σ_i Y_t dW_t`. -/
theorem isItoProcess_preEvent_diffusion (m : RandomEnvModel E Ω) (i : E) (u : ℝ) :
    IsItoProcess m.ℱ m.W m.P
      (fun t ω ↦ affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) u (m.W · ω) t)
      (fun t ω ↦ m.env.a i *
        affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) u (m.W · ω) t + m.env.c i)
      (fun t ω ↦ m.env.sigma i *
        affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) u (m.W · ω) t) :=
  isItoProcess_affineDiffusionPath m.hW m.W_cont m.W_zero (m.env.a i) (m.env.c i) (m.env.sigma i) u

/-- Stopping the pre-event regime-`i` diffusion at any `m.ℱ`-stopping time `τ` (such as a
bounded horizon `min t τ_1` when `τ_1` is a stopping time) yields a continuous Brownian Itô
process with `1_{⟦0, τ⟧}`-cut drift and diffusion, matching `m.capitalProcess i u` on
`{s | (s : ℝ) < m.firstEventTime i ω}`. -/
theorem isItoProcess_stoppedPreEvent (m : RandomEnvModel E Ω) (i : E) (u : ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime m.ℱ τ) :
    IsItoProcess m.ℱ m.W m.P
      (MeasureTheory.stoppedProcess
        (fun t ω ↦ affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) u (m.W · ω) t) τ)
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        m.env.a i *
          affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) u (m.W · ω) t + m.env.c i
        else 0)
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        m.env.sigma i *
          affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) u (m.W · ω) t
        else 0) :=
  (m.isItoProcess_preEvent_diffusion i u).stoppedProcess hτ

/-- On the `n`-th inter-event interval `[τ_n(ω), τ_{n+1}(ω))`, the regime process `θ_t` equals
`regimeAtStep i n ω`. -/
theorem theta_eq_regimeAtStep_of_mem_Ico (m : RandomEnvModel E Ω) (i : E) (n : ℕ) {t : ℝ≥0}
    {ω : Ω} (ht_lo : m.arrivalTime i n ω ≤ t) (ht_hi : t < m.arrivalTime i (n + 1) ω) :
    m.theta i t ω = m.regimeAtStep i n ω := by
  rw [m.theta_def, thetaPath_def, m.stepIdx_eq_some_of_mem_Ico i n ht_lo ht_hi,
    m.regimeAtStep_eq_stepRec i 0 n ω]

/-- On the `n`-th inter-event interval `[τ_n(ω), τ_{n+1}(ω))`, the capital process `X^{i,u}_t`
evolves as the shifted affine diffusion started from `X^{i,u}_{τ_n}` under regime `i_n`. -/
theorem capitalProcess_eq_affineDiffusionPath_of_mem_Ico (m : RandomEnvModel E Ω) (i : E)
    (u : ℝ) (n : ℕ) {t : ℝ≥0} {ω : Ω}
    (ht_lo : m.arrivalTime i n ω ≤ t) (ht_hi : t < m.arrivalTime i (n + 1) ω) :
    m.capitalProcess i u t ω =
      affineDiffusionPath (m.env.a (m.regimeAtStep i n ω)) (m.env.c (m.regimeAtStep i n ω))
        (m.env.sigma (m.regimeAtStep i n ω)) (m.capitalProcess i u (m.arrivalTime i n ω) ω)
        (shiftW (m.arrivalTime i n ω) (m.W · ω)) (t - m.arrivalTime i n ω) := by
  have hk_t := m.stepIdx_eq_some_of_mem_Ico i n ht_lo ht_hi
  have hk_τ := m.stepIdx_eq_some_of_mem_Ico i n le_rfl (ht_lo.trans_lt ht_hi)
  have hshift0 : shiftW (m.arrivalTime i n ω) (m.W · ω) 0 = 0 := by
    simp [shiftW_apply]
  have hcap_τ : m.capitalProcess i u (m.arrivalTime i n ω) ω =
      (stepRec m.env i u (m.W · ω) (fun k j ↦ m.stepWait k j ω)
        (fun k j ↦ m.stepMark k j ω) n).2.2.2 := by
    rw [m.capitalProcess_def, capitalPath_def, hk_τ]
    dsimp only
    rw [← m.arrivalTime_eq_stepRec i u n ω, tsub_self,
      affineDiffusionPath_zero _ _ _ _ hshift0]
  rw [m.capitalProcess_def, capitalPath_def, hk_t, hcap_τ]
  dsimp only
  rw [← m.regimeAtStep_eq_stepRec i u n ω, ← m.arrivalTime_eq_stepRec i u n ω]

/-- On the `n`-th inter-event interval `[τ_n(ω), τ_{n+1}(ω))`, the stochastic asset factor
`E^i_t` factors multiplicatively as `E^i_{τ_n}` times the shifted geometric Brownian exponential
under regime `i_n`. -/
theorem stochasticAssetFactor_eq_of_mem_Ico (m : RandomEnvModel E Ω) (i : E) (n : ℕ) {t : ℝ≥0}
    {ω : Ω} (ht_lo : m.arrivalTime i n ω ≤ t) (ht_hi : t < m.arrivalTime i (n + 1) ω) :
    m.stochasticAssetFactor i t ω =
      m.stochasticAssetFactor i (m.arrivalTime i n ω) ω *
        affineExpFactorPath (m.env.a (m.regimeAtStep i n ω))
          (m.env.sigma (m.regimeAtStep i n ω))
          (shiftW (m.arrivalTime i n ω) (m.W · ω)) (t - m.arrivalTime i n ω) := by
  have hk_t := m.stepIdx_eq_some_of_mem_Ico i n ht_lo ht_hi
  have hk_τ := m.stepIdx_eq_some_of_mem_Ico i n le_rfl (ht_lo.trans_lt ht_hi)
  have hshift0 : shiftW (m.arrivalTime i n ω) (m.W · ω) 0 = 0 := by
    simp [shiftW_apply]
  have hfac_τ : m.stochasticAssetFactor i (m.arrivalTime i n ω) ω =
      (stepRec m.env i 0 (m.W · ω) (fun k j ↦ m.stepWait k j ω)
        (fun k j ↦ m.stepMark k j ω) n).2.2.1 := by
    rw [m.stochasticAssetFactor_def, stochasticAssetFactorPath_def, hk_τ]
    dsimp only
    rw [← m.arrivalTime_eq_stepRec i 0 n ω, tsub_self,
      affineExpFactorPath_zero _ _ hshift0, mul_one]
  rw [m.stochasticAssetFactor_def, stochasticAssetFactorPath_def, hk_t, hfac_τ]
  dsimp only
  rw [← m.regimeAtStep_eq_stepRec i 0 n ω, ← m.arrivalTime_eq_stepRec i 0 n ω]

/-- Left-hand limit `X^{i,u}_{τ_{n+1}-}` of `m.capitalProcess i u t ω` as `t ↑ τ_{n+1}(ω)`. -/
theorem tendsto_capitalProcess_nhdsLT_arrivalTime (m : RandomEnvModel E Ω) (i : E) (u : ℝ)
    (n : ℕ) {ω : Ω} (hwait : 0 < m.stepWait n (m.regimeAtStep i n ω) ω) :
    let st := stepRec m.env i u (m.W · ω) (fun k j ↦ m.stepWait k j ω)
      (fun k j ↦ m.stepMark k j ω) n
    Tendsto (fun t : ℝ≥0 ↦ m.capitalProcess i u t ω)
      (𝓝[<] m.arrivalTime i (n + 1) ω)
      (𝓝 (affineDiffusionPath (m.env.a st.1) (m.env.c st.1) (m.env.sigma st.1)
        st.2.2.2 (shiftW st.2.1 (m.W · ω)) (m.stepWait n st.1 ω).toNNReal)) := by
  dsimp only
  let st := stepRec m.env i u (m.W · ω) (fun k j ↦ m.stepWait k j ω)
    (fun k j ↦ m.stepMark k j ω) n
  have hst_fst : st.1 = m.regimeAtStep i n ω := (m.regimeAtStep_eq_stepRec i u n ω).symm
  have hst_τ : st.2.1 = m.arrivalTime i n ω := (m.arrivalTime_eq_stepRec i u n ω).symm
  have hτ_succ : m.arrivalTime i (n + 1) ω = st.2.1 + (m.stepWait n st.1 ω).toNNReal := by
    rw [m.arrivalTime_def, clockRec_succ, clockNext_def, ← m.regimeAtStep_def,
      ← m.arrivalTime_def, ← hst_fst, ← hst_τ]
  have hδ_pos : 0 < (m.stepWait n st.1 ω).toNNReal :=
    Real.lt_toNNReal_iff_coe_lt.mpr (by simpa [hst_fst] using hwait)
  have hτ_lt : m.arrivalTime i n ω < m.arrivalTime i (n + 1) ω := by
    rw [hτ_succ, ← hst_τ]; exact lt_add_of_pos_right _ hδ_pos
  have hcont_shift : Continuous (shiftW st.2.1 (m.W · ω)) := by
    simp only [shiftW_def]
    exact ((m.W_cont ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hcont_aff : Continuous (fun t : ℝ≥0 ↦
      affineDiffusionPath (m.env.a st.1) (m.env.c st.1) (m.env.sigma st.1)
        st.2.2.2 (shiftW st.2.1 (m.W · ω)) (t - st.2.1)) :=
    (continuous_affineDiffusionPath (m.env.a st.1) (m.env.c st.1) (m.env.sigma st.1)
      st.2.2.2 hcont_shift).comp (continuous_id.sub continuous_const)
  have hsub_eq : m.arrivalTime i (n + 1) ω - st.2.1 = (m.stepWait n st.1 ω).toNNReal := by
    rw [hτ_succ, add_tsub_cancel_left]
  have hlim_aff : Tendsto (fun t : ℝ≥0 ↦
      affineDiffusionPath (m.env.a st.1) (m.env.c st.1) (m.env.sigma st.1)
        st.2.2.2 (shiftW st.2.1 (m.W · ω)) (t - st.2.1))
      (𝓝[<] m.arrivalTime i (n + 1) ω)
      (𝓝 (affineDiffusionPath (m.env.a st.1) (m.env.c st.1) (m.env.sigma st.1)
        st.2.2.2 (shiftW st.2.1 (m.W · ω)) (m.stepWait n st.1 ω).toNNReal)) := by
    rw [← hsub_eq]
    exact (hcont_aff.tendsto (m.arrivalTime i (n + 1) ω)).mono_left nhdsWithin_le_nhds
  refine hlim_aff.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hτ_lt] with t ht
  have hk_idx := m.stepIdx_eq_some_of_mem_Ico i n ht.1 ht.2
  simp [capitalProcess_def, capitalPath_def, hk_idx, st]

/-- Càdlàg jump identity at arrival time `τ_{n+1}(ω)`: `X^{i,u}_{τ_{n+1}} = X^{i,u}_{τ_{n+1}-}`
on a regime switch `Sum.inl j` and `X^{i,u}_{τ_{n+1}} = X^{i,u}_{τ_{n+1}-} + z` on a jump
`Sum.inr z`. -/
theorem capitalProcess_at_arrivalTime (m : RandomEnvModel E Ω) (i : E) (u : ℝ) (n : ℕ) {ω : Ω}
    (hwait_next : 0 < m.stepWait (n + 1) (m.regimeAtStep i (n + 1) ω) ω) :
    let st := stepRec m.env i u (m.W · ω) (fun k j ↦ m.stepWait k j ω)
      (fun k j ↦ m.stepMark k j ω) n
    let y := affineDiffusionPath (m.env.a st.1) (m.env.c st.1) (m.env.sigma st.1)
      st.2.2.2 (shiftW st.2.1 (m.W · ω)) (m.stepWait n st.1 ω).toNNReal
    m.capitalProcess i u (m.arrivalTime i (n + 1) ω) ω =
      match m.stepMark n (m.regimeAtStep i n ω) ω with
      | Sum.inl _ => y
      | Sum.inr z => y + z := by
  dsimp only
  let st := stepRec m.env i u (m.W · ω) (fun k j ↦ m.stepWait k j ω)
    (fun k j ↦ m.stepMark k j ω) n
  have hst_fst : st.1 = m.regimeAtStep i n ω := (m.regimeAtStep_eq_stepRec i u n ω).symm
  have hτ_lt : m.arrivalTime i (n + 1) ω < m.arrivalTime i (n + 2) ω := by
    rw [m.arrivalTime_def, m.arrivalTime_def, clockRec_succ i _ _ (n + 1), clockNext_def,
      ← m.regimeAtStep_def]
    exact lt_add_of_pos_right _ (Real.lt_toNNReal_iff_coe_lt.mpr hwait_next)
  have hk_idx := m.stepIdx_eq_some_of_mem_Ico i (n + 1) le_rfl hτ_lt
  have hshift0 : shiftW (m.arrivalTime i (n + 1) ω) (m.W · ω) 0 = 0 := by
    simp [shiftW_apply]
  rw [capitalProcess_def, capitalPath_def, hk_idx]
  dsimp only
  conv_lhs =>
    rw [← m.arrivalTime_eq_stepRec i u (n + 1) ω, tsub_self]
  rw [affineDiffusionPath_zero _ _ _ _ hshift0, stepRec_succ, stepNext_def]
  dsimp only [st]
  rw [hst_fst]
  cases m.stepMark n (m.regimeAtStep i n ω) ω <;> rfl

end RandomEnvModel

end Papers.arxiv_2608_06565
