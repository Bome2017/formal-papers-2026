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

public import Papers.arxiv_2608_06565.PathwiseProcess

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Process.HittingTime

/-!
# Section 2 Regime-Switching Risk Model, Survival Probability, and Non-Explosion

This module defines `RandomEnvModel`, the arrival times `arrivalTime`, the regime process `theta`,
the capital process `capitalProcess`, the ruin time `ruinTime`, the survival probability
`survivalProb`, and its zero-limit `survZeroLimit`, and establishes monotonicity, measurability,
and almost-sure non-explosion (`ae_tendsto_arrivalTime_atTop`) under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06565

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### `RandomEnvModel`, Non-Explosion, and Basic Survival Properties -/

/-- Canonical Section 2 probability space carrying filtered continuous Brownian motion `W` and
mutually independent i.i.d. exponential inter-event clocks `stepWait` and regime/jump marks
`stepMark`. -/
structure RandomEnvModel (E Ω : Type*) [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [MeasurableSpace Ω] where
  /-- Model parameters `(Λ, a, σ, c, α, F)` indexed by the finite regime space `E`. -/
  env : RegimeEnv E
  /-- Underlying probability measure `P` on `Ω`. -/
  P : Measure Ω
  /-- Proof that `P` is a probability measure. -/
  isProb : IsProbabilityMeasure P
  /-- Filtration `ℱ = (ℱ_t)_{t ≥ 0}` on `(Ω, P)`. -/
  ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›
  /-- Driving standard Brownian motion `W = (W_t)_{t ≥ 0}`. -/
  W : ℝ≥0 → Ω → ℝ
  /-- Filtered pre-Brownian property of `W` with respect to `(ℱ, P)`. -/
  hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P
  /-- Sample-path continuity of `t ↦ W t ω` for every `ω`. -/
  W_cont : ∀ ω, Continuous (W · ω)
  /-- Initial value `W 0 ω = 0` for every `ω`. -/
  W_zero : ∀ ω, W 0 ω = 0
  /-- Sequence of regime-indexed exponential inter-event waiting times `stepWait n i`. -/
  stepWait : ℕ → E → Ω → ℝ
  /-- Sequence of regime-indexed event marks (switches `inl j` or jumps `inr z`). -/
  stepMark : ℕ → E → Ω → Sum E ℝ
  /-- Measurability of each waiting-time coordinate `stepWait n i`. -/
  measurable_stepWait : ∀ n i, Measurable (stepWait n i)
  /-- Measurability of each event-mark coordinate `stepMark n i`. -/
  measurable_stepMark : ∀ n i, Measurable (stepMark n i)
  /-- Law of each `(stepWait n, stepMark n)` block equals `stepLaw env`. -/
  hasLaw_step : ∀ n,
    HasLaw (fun ω ↦ (fun i ↦ stepWait n i ω, fun i ↦ stepMark n i ω)) (stepLaw env) P
  /-- Mutual independence of the i.i.d. `(stepWait n, stepMark n)` event sequence. -/
  iIndepFun_step :
    iIndepFun (fun n ω ↦ (fun i ↦ stepWait n i ω, fun i ↦ stepMark n i ω)) P
  /-- Independence between the driving Brownian motion `W` and the event sequence. -/
  indepFun_W_step :
    IndepFun (fun ω t ↦ W t ω) (fun ω n ↦ (fun i ↦ stepWait n i ω, fun i ↦ stepMark n i ω)) P

namespace RandomEnvModel

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

/-- First inter-event waiting time `T_i` (real-valued) starting in regime `i`. -/
def firstEventTime (m : RandomEnvModel E Ω) (i : E) (ω : Ω) : ℝ := m.stepWait 0 i ω

/-- Definitional equation for `firstEventTime`. -/
theorem firstEventTime_def (m : RandomEnvModel E Ω) (i : E) :
    m.firstEventTime i = m.stepWait 0 i := by rfl

@[simp]
theorem firstEventTime_apply (m : RandomEnvModel E Ω) (i : E) (ω : Ω) :
    m.firstEventTime i ω = m.stepWait 0 i ω := by rfl

/-- First inter-event waiting time `T_i` coerced to `ℝ≥0`. -/
def firstEventTime_nn (m : RandomEnvModel E Ω) (i : E) (ω : Ω) : ℝ≥0 :=
  (m.stepWait 0 i ω).toNNReal

/-- Definitional equation for `firstEventTime_nn`. -/
theorem firstEventTime_nn_def (m : RandomEnvModel E Ω) (i : E) :
    m.firstEventTime_nn i = fun ω ↦ (m.stepWait 0 i ω).toNNReal := by rfl

@[simp]
theorem firstEventTime_nn_apply (m : RandomEnvModel E Ω) (i : E) (ω : Ω) :
    m.firstEventTime_nn i ω = (m.stepWait 0 i ω).toNNReal := by rfl

/-- First event mark `M_i ∈ Sum E ℝ` (either regime switch `inl j` or jump `inr z`). -/
def firstEventMark (m : RandomEnvModel E Ω) (i : E) (ω : Ω) : Sum E ℝ := m.stepMark 0 i ω

/-- Definitional equation for `firstEventMark`. -/
theorem firstEventMark_def (m : RandomEnvModel E Ω) (i : E) :
    m.firstEventMark i = m.stepMark 0 i := by rfl

@[simp]
theorem firstEventMark_apply (m : RandomEnvModel E Ω) (i : E) (ω : Ω) :
    m.firstEventMark i ω = m.stepMark 0 i ω := by rfl

/-- Measurability of `firstEventTime`. -/
theorem measurable_firstEventTime (m : RandomEnvModel E Ω) (i : E) :
    Measurable (m.firstEventTime i) := m.measurable_stepWait 0 i

/-- Measurability of `firstEventTime_nn`. -/
theorem measurable_firstEventTime_nn (m : RandomEnvModel E Ω) (i : E) :
    Measurable (m.firstEventTime_nn i) :=
  continuous_real_toNNReal.measurable.comp (m.measurable_firstEventTime i)

/-- Measurability of `firstEventMark`. -/
theorem measurable_firstEventMark (m : RandomEnvModel E Ω) (i : E) :
    Measurable (m.firstEventMark i) := m.measurable_stepMark 0 i

/-- Exponential law of `stepWait n i` with rate `totalEventRate m.env i`. -/
theorem hasLaw_stepWait (m : RandomEnvModel E Ω) (n : ℕ) (i : E) :
    HasLaw (m.stepWait n i) (ProbabilityTheory.expMeasure (totalEventRate m.env i)) m.P := by
  have : IsProbabilityMeasure m.P := m.isProb
  have : ∀ k, IsProbabilityMeasure (ProbabilityTheory.expMeasure (totalEventRate m.env k)) :=
    fun k ↦ isProbabilityMeasure_expMeasure (totalEventRate_pos m.env k)
  have : ∀ k, IsProbabilityMeasure (markMeasure m.env k) :=
    fun k ↦ isProbabilityMeasure_markMeasure m.env k
  have hs := m.hasLaw_step n
  rw [stepLaw_def] at hs
  exact (measurePreserving_eval _ i).hasLaw.comp ((measurePreserving_fst.hasLaw).comp hs)

/-- Marginal mark law of `stepMark n i` equals `markMeasure m.env i`. -/
theorem hasLaw_stepMark (m : RandomEnvModel E Ω) (n : ℕ) (i : E) :
    HasLaw (m.stepMark n i) (markMeasure m.env i) m.P := by
  have : IsProbabilityMeasure m.P := m.isProb
  have : ∀ k, IsProbabilityMeasure (ProbabilityTheory.expMeasure (totalEventRate m.env k)) :=
    fun k ↦ isProbabilityMeasure_expMeasure (totalEventRate_pos m.env k)
  have : ∀ k, IsProbabilityMeasure (markMeasure m.env k) :=
    fun k ↦ isProbabilityMeasure_markMeasure m.env k
  have hs := m.hasLaw_step n
  rw [stepLaw_def] at hs
  exact (measurePreserving_eval _ i).hasLaw.comp ((measurePreserving_snd.hasLaw).comp hs)

/-- Law of the first waiting time `T_i` is `expMeasure (totalEventRate m.env i)`. -/
theorem hasLaw_firstEventTime (m : RandomEnvModel E Ω) (i : E) :
    HasLaw (m.firstEventTime i) (ProbabilityTheory.expMeasure (totalEventRate m.env i)) m.P :=
  m.hasLaw_stepWait 0 i

/-- Law of the first event mark `M_i` is `markMeasure m.env i`. -/
theorem hasLaw_firstEventMark (m : RandomEnvModel E Ω) (i : E) :
    HasLaw (m.firstEventMark i) (markMeasure m.env i) m.P :=
  m.hasLaw_stepMark 0 i

/-- Almost-sure strict positivity of the first event waiting time `T_i`. -/
theorem ae_pos_firstEventTime (m : RandomEnvModel E Ω) (i : E) :
    ∀ᵐ ω ∂m.P, 0 < m.firstEventTime i ω :=
  TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (m.hasLaw_firstEventTime i)

/-- Independence of the driving Brownian motion `W` and the first waiting time `T_i`. -/
theorem indepFun_W_firstEventTime (m : RandomEnvModel E Ω) (i : E) :
    IndepFun (fun ω t ↦ m.W t ω) (m.firstEventTime i) m.P :=
  m.indepFun_W_step.comp measurable_id
    ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply 0)))

/-- Arrival time `τ_n` of the `n`-th regime-switch or jump event starting from `i`. -/
def arrivalTime (m : RandomEnvModel E Ω) (i : E) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (clockRec i (fun k j ↦ m.stepWait k j ω) (fun k j ↦ m.stepMark k j ω) n).2

/-- Regime state `i_n` active on the `n`-th inter-event interval `[τ_n, τ_{n+1})`. -/
def regimeAtStep (m : RandomEnvModel E Ω) (i : E) (n : ℕ) (ω : Ω) : E :=
  (clockRec i (fun k j ↦ m.stepWait k j ω) (fun k j ↦ m.stepMark k j ω) n).1

/-- Definitional equation for `arrivalTime`. -/
theorem arrivalTime_def (m : RandomEnvModel E Ω) (i : E) (n : ℕ) (ω : Ω) :
    m.arrivalTime i n ω =
      (clockRec i (fun k j ↦ m.stepWait k j ω) (fun k j ↦ m.stepMark k j ω) n).2 := by rfl

/-- Definitional equation for `regimeAtStep`. -/
theorem regimeAtStep_def (m : RandomEnvModel E Ω) (i : E) (n : ℕ) (ω : Ω) :
    m.regimeAtStep i n ω =
      (clockRec i (fun k j ↦ m.stepWait k j ω) (fun k j ↦ m.stepMark k j ω) n).1 := by rfl

/-- Arrival time expressed via `stepRec`. -/
theorem arrivalTime_eq_stepRec (m : RandomEnvModel E Ω) (i : E) (u : ℝ) (n : ℕ) (ω : Ω) :
    m.arrivalTime i n ω =
      (stepRec m.env i u (m.W · ω) (fun k j ↦ m.stepWait k j ω)
        (fun k j ↦ m.stepMark k j ω) n).2.1 := by
  rw [arrivalTime, ← stepRec_fst_snd_eq_clockRec m.env i u (m.W · ω)]

/-- Regime at step `n` expressed via `stepRec`. -/
theorem regimeAtStep_eq_stepRec (m : RandomEnvModel E Ω) (i : E) (u : ℝ) (n : ℕ) (ω : Ω) :
    m.regimeAtStep i n ω =
      (stepRec m.env i u (m.W · ω) (fun k j ↦ m.stepWait k j ω)
        (fun k j ↦ m.stepMark k j ω) n).1 := by
  rw [regimeAtStep_def, ← stepRec_fst_snd_eq_clockRec m.env i u (m.W · ω)]

/-- Regime process `θ_t` started at `i`. -/
def theta (m : RandomEnvModel E Ω) (i : E) (t : ℝ≥0) (ω : Ω) : E :=
  thetaPath m.env i (m.W · ω) (fun k j ↦ m.stepWait k j ω) (fun k j ↦ m.stepMark k j ω) t

/-- Definitional equation for `theta`. -/
theorem theta_def (m : RandomEnvModel E Ω) (i : E) (t : ℝ≥0) (ω : Ω) :
    m.theta i t ω =
      thetaPath m.env i (m.W · ω) (fun k j ↦ m.stepWait k j ω)
        (fun k j ↦ m.stepMark k j ω) t := by rfl

/-- Multiplicative stochastic asset exponential `E^i_t > 0`. -/
def stochasticAssetFactor (m : RandomEnvModel E Ω) (i : E) (t : ℝ≥0) (ω : Ω) : ℝ :=
  stochasticAssetFactorPath m.env i (m.W · ω) (fun k j ↦ m.stepWait k j ω)
    (fun k j ↦ m.stepMark k j ω) t

/-- Definitional equation for `stochasticAssetFactor`. -/
theorem stochasticAssetFactor_def (m : RandomEnvModel E Ω) (i : E) (t : ℝ≥0) (ω : Ω) :
    m.stochasticAssetFactor i t ω =
      stochasticAssetFactorPath m.env i (m.W · ω) (fun k j ↦ m.stepWait k j ω)
        (fun k j ↦ m.stepMark k j ω) t := by rfl

/-- Capital process `X^{i, u}_t` started at `(i, u)`. -/
def capitalProcess (m : RandomEnvModel E Ω) (i : E) (u : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  capitalPath m.env i u (m.W · ω) (fun k j ↦ m.stepWait k j ω)
    (fun k j ↦ m.stepMark k j ω) t

/-- Definitional equation for `capitalProcess`. -/
theorem capitalProcess_def (m : RandomEnvModel E Ω) (i : E) (u : ℝ) (t : ℝ≥0) (ω : Ω) :
    m.capitalProcess i u t ω =
      capitalPath m.env i u (m.W · ω) (fun k j ↦ m.stepWait k j ω)
        (fun k j ↦ m.stepMark k j ω) t := by rfl

/-- Ruin time `τ^{i, u} = inf {t ≥ 0 : X^{i, u}_t ≤ 0}`. -/
def ruinTime (m : RandomEnvModel E Ω) (i : E) (u : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  hittingAfter (m.capitalProcess i u) (Iic 0) 0 ω

/-- Survival probability `Φ_i(u) = P(τ^{i, u} = ∞)`. -/
def survivalProb (m : RandomEnvModel E Ω) (i : E) (u : ℝ) : ℝ :=
  m.P.real {ω | m.ruinTime i u ω = ⊤}

/-- Right-hand limit `Φ_i(0+) = lim_{u ↓ 0} Φ_i(u)`. -/
def survZeroLimit (m : RandomEnvModel E Ω) (i : E) : ℝ := sInf (m.survivalProb i '' Ioi 0)

/-- Definitional equation for `ruinTime`. -/
theorem ruinTime_def (m : RandomEnvModel E Ω) (i : E) (u : ℝ) :
    m.ruinTime i u = hittingAfter (m.capitalProcess i u) (Iic 0) 0 := by rfl

@[simp]
theorem ruinTime_apply (m : RandomEnvModel E Ω) (i : E) (u : ℝ) (ω : Ω) :
    m.ruinTime i u ω = hittingAfter (m.capitalProcess i u) (Iic 0) 0 ω := by rfl

/-- Definitional equation for `survivalProb`. -/
theorem survivalProb_def (m : RandomEnvModel E Ω) (i : E) :
    m.survivalProb i = fun u ↦ m.P.real {ω | m.ruinTime i u ω = ⊤} := by rfl

@[simp]
theorem survivalProb_apply (m : RandomEnvModel E Ω) (i : E) (u : ℝ) :
    m.survivalProb i u = m.P.real {ω | m.ruinTime i u ω = ⊤} := by rfl

/-- Definitional equation for `survZeroLimit`. -/
theorem survZeroLimit_def (m : RandomEnvModel E Ω) (i : E) :
    m.survZeroLimit i = sInf (m.survivalProb i '' Ioi 0) := by rfl

/-- Strict positivity of `stochasticAssetFactor`. -/
theorem stochasticAssetFactor_pos (m : RandomEnvModel E Ω) (i : E) (t : ℝ≥0) (ω : Ω) :
    0 < m.stochasticAssetFactor i t ω := stochasticAssetFactorPath_pos m.env i _ _ _ t

/-- Affine dependence of `capitalProcess` on initial capital `u`. -/
theorem capitalProcess_sub (m : RandomEnvModel E Ω) (i : E) (u' u : ℝ) (t : ℝ≥0) (ω : Ω) :
    m.capitalProcess i u' t ω - m.capitalProcess i u t ω =
      (u' - u) * m.stochasticAssetFactor i t ω := capitalPath_sub m.env i u' u _ _ _ t

/-- Monotonicity of `capitalProcess` in initial capital `u`. -/
theorem capitalProcess_mono (m : RandomEnvModel E Ω) (i : E) {u u' : ℝ} (hu : u ≤ u')
    (t : ℝ≥0) (ω : Ω) :
    m.capitalProcess i u t ω ≤ m.capitalProcess i u' t ω := capitalPath_mono m.env i hu _ _ _ t

/-- Equality of `capitalProcess` and pre-event `affineDiffusionPath` before `firstEventTime`. -/
theorem capitalProcess_preEvent (m : RandomEnvModel E Ω) (i : E) (u : ℝ) {t : ℝ≥0} {ω : Ω}
    (ht : (t : ℝ) < m.firstEventTime i ω) :
    m.capitalProcess i u t ω =
      affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) u (m.W · ω) t :=
  capitalPath_preEvent m.env i u (m.W_zero ω) _ _ (Real.lt_toNNReal_iff_coe_lt.mpr ht)

/-- Infinite ruin time equivalence: `τ^{i, u} = ∞` iff `X^{i, u}_t > 0` for all `t ≥ 0`. -/
theorem ruinTime_eq_top_iff (m : RandomEnvModel E Ω) (i : E) (u : ℝ) (ω : Ω) :
    m.ruinTime i u ω = ⊤ ↔ ∀ t : ℝ≥0, 0 < m.capitalProcess i u t ω := by
  rw [ruinTime_apply, hittingAfter_def]; dsimp only
  split_ifs with h
  · constructor
    · intro htop; exact absurd htop WithTop.coe_ne_top
    · intro hpos; rcases h with ⟨t, -, hle⟩; exact absurd (hpos t) (not_lt_of_ge hle)
  · exact ⟨fun _ t ↦ by by_contra hle; push Not at hle; exact h ⟨t, bot_le, hle⟩, fun _ ↦ rfl⟩

/-- Monotonicity of `ruinTime` in initial capital `u`. -/
theorem ruinTime_mono (m : RandomEnvModel E Ω) (i : E) {u u' : ℝ} (hu : u ≤ u') (ω : Ω) :
    m.ruinTime i u ω ≤ m.ruinTime i u' ω := by
  by_cases htop : m.ruinTime i u' ω = ⊤
  · rw [htop]; exact le_top
  · simp_rw [ruinTime_apply, hittingAfter_def] at htop ⊢
    split_ifs at htop with h'
    · split_ifs with h
      · have hne' : {t : ℝ≥0 | 0 ≤ t ∧ m.capitalProcess i u' t ω ∈ Iic 0}.Nonempty := h'
        exact WithTop.coe_le_coe.mpr (csInf_le_csInf'
          (s := {t : ℝ≥0 | 0 ≤ t ∧ m.capitalProcess i u t ω ∈ Iic 0}) hne'
          fun t ht ↦ ⟨ht.1, (m.capitalProcess_mono i hu t ω).trans ht.2⟩)
      · rcases h' with ⟨t, ht0, htle⟩
        exact absurd ⟨t, ht0, (m.capitalProcess_mono i hu t ω).trans htle⟩ h
    · exact absurd rfl htop

/-- Unit-interval bounds `0 ≤ Φ_i(u) ≤ 1` on survival probability. -/
theorem bounds_survivalProb (m : RandomEnvModel E Ω) (i : E) (u : ℝ) :
    0 ≤ m.survivalProb i u ∧ m.survivalProb i u ≤ 1 := by
  have : IsProbabilityMeasure m.P := m.isProb; exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Monotonicity of `survivalProb i` in the initial capital `u`. -/
theorem monotone_survivalProb (m : RandomEnvModel E Ω) (i : E) : Monotone (m.survivalProb i) := by
  have : IsProbabilityMeasure m.P := m.isProb
  intro u u' hu; exact measureReal_mono fun ω hω ↦ top_le_iff.mp (hω ▸ m.ruinTime_mono i hu ω)

/-- Borel measurability of `survivalProb i`. -/
theorem measurable_survivalProb (m : RandomEnvModel E Ω) (i : E) :
    Measurable (m.survivalProb i) := (m.monotone_survivalProb i).measurable

/-- Convergence `Φ_i(u) → Φ_i(0+)` as `u → 0⁺`. -/
theorem tendsto_survivalProb_zero (m : RandomEnvModel E Ω) (i : E) :
    Tendsto (m.survivalProb i) (𝓝[>] 0) (𝓝 (m.survZeroLimit i)) := by
  rw [survZeroLimit_def]
  exact ((m.monotone_survivalProb i).monotoneOn (Ioi 0)).tendsto_nhdsGT
    ⟨0, fun y hy ↦ by rcases hy with ⟨u, -, rfl⟩; exact (m.bounds_survivalProb i u).1⟩

/-- Membership `Φ_i(0+) ∈ [0, 1]`. -/
theorem survZeroLimit_mem_Icc (m : RandomEnvModel E Ω) (i : E) :
    m.survZeroLimit i ∈ Icc (0 : ℝ) 1 := by
  rw [survZeroLimit_def]
  have hne : (m.survivalProb i '' Ioi 0).Nonempty := ⟨m.survivalProb i 1, 1, zero_lt_one, rfl⟩
  have hbdd : BddBelow (m.survivalProb i '' Ioi 0) :=
    ⟨0, fun y hy ↦ by rcases hy with ⟨u, -, rfl⟩; exact (m.bounds_survivalProb i u).1⟩
  refine ⟨le_csInf hne ?_, (csInf_le hbdd ⟨1, zero_lt_one, rfl⟩).trans
    (m.bounds_survivalProb i 1).2⟩
  rintro y ⟨u, -, rfl⟩; exact (m.bounds_survivalProb i u).1

/-- Immediate ruin `Φ_i(u) = 0` for non-positive initial capital `u ≤ 0`. -/
theorem survivalProb_eq_zero_of_nonpos (m : RandomEnvModel E Ω) (i : E) {u : ℝ} (hu : u ≤ 0) :
    m.survivalProb i u = 0 := by
  have : IsProbabilityMeasure m.P := m.isProb
  have hnull : m.P {ω | m.ruinTime i u ω = ⊤} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (m.ae_pos_firstEventTime i))
    intro hpos
    have h0 := (m.ruinTime_eq_top_iff i u ω).mp hω 0
    rw [m.capitalProcess_preEvent i u (by simpa using hpos),
      affineDiffusionPath_zero _ _ _ _ (m.W_zero ω)] at h0
    exact not_lt_of_ge hu h0
  rw [survivalProb_apply, measureReal_eq_zero_iff (measure_ne_top m.P _)]; exact hnull

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] in
private lemma finset_inf'_measurable {α : Type*} [MeasurableSpace α] (s : Finset E)
    (hs : s.Nonempty) (f : E → α → ℝ≥0) (hf : ∀ j, Measurable (f j)) :
    Measurable (fun a ↦ s.inf' hs (fun j ↦ f j a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert k s hk ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hf k
    · have heq : (fun a ↦ (insert k s).inf' hs (fun j ↦ f j a)) =
          fun a ↦ min (f k a) (s.inf' hne fun j ↦ f j a) := by
        funext a
        refine le_antisymm ?_ ?_
        · refine le_min (Finset.inf'_le _ (Finset.mem_insert_self k s)) ?_
          exact Finset.le_inf' hne _ fun j hj ↦ Finset.inf'_le _ (Finset.mem_insert_of_mem hj)
        · refine Finset.le_inf' hs _ fun j hj ↦ ?_
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (Finset.inf'_le _ hj')
      rw [heq]; exact (hf k).min (ih hne)

/-- Almost-sure non-explosion: `arrivalTime i n → ∞` as `n → ∞`. -/
theorem ae_tendsto_arrivalTime_atTop (m : RandomEnvModel E Ω) (i : E) :
    ∀ᵐ ω ∂m.P, Tendsto (fun n ↦ m.arrivalTime i n ω) atTop atTop := by
  have : IsProbabilityMeasure m.P := m.isProb
  let minWait : ℕ → Ω → ℝ≥0 := fun k ω ↦
    Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun j ↦ (m.stepWait k j ω).toNNReal
  have hmin_meas : ∀ k, Measurable (minWait k) := fun k ↦
    finset_inf'_measurable Finset.univ ⟨i, Finset.mem_univ i⟩ _ fun j ↦
      continuous_real_toNNReal.measurable.comp (m.measurable_stepWait k j)
  have harr_ge : ∀ n ω, ∑ k ∈ Finset.range n, minWait k ω ≤ m.arrivalTime i n ω := fun n ω ↦ by
    induction n with
    | zero => simp [arrivalTime, clockRec_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, arrivalTime, clockRec_succ, clockNext_def]
      exact add_le_add ih (Finset.inf'_le _ (Finset.mem_univ _))
  let φ : (E → ℝ) × (E → Sum E ℝ) → ℝ := fun p ↦
    Real.exp (-((Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun j ↦ (p.1 j).toNNReal : ℝ≥0) : ℝ))
  have hφ_meas : Measurable φ :=
    Real.continuous_exp.measurable.comp (NNReal.continuous_coe.measurable.comp
      (finset_inf'_measurable Finset.univ ⟨i, Finset.mem_univ i⟩ _ fun j ↦
        continuous_real_toNNReal.measurable.comp ((measurable_pi_apply j).comp measurable_fst))).neg
  let X : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (-((minWait k ω : ℝ≥0) : ℝ))
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦
    Real.continuous_exp.measurable.comp (NNReal.continuous_coe.measurable.comp (hmin_meas k)).neg
  have hX_le1 : ∀ k ω, X k ω ≤ 1 := fun k ω ↦ Real.exp_le_one_iff.mpr (by simp)
  have hX_nn : ∀ k ω, 0 ≤ X k ω := fun k ω ↦ (Real.exp_pos _).le
  have hX_indep : iIndepFun X m.P := by
    rw [iIndepFun_iff_iIndep]
    refine iIndep_of_iIndep_of_le m.iIndepFun_step.iIndep fun k ↦ ?_
    have hcomp : X k = φ ∘ fun ω ↦ (fun j ↦ m.stepWait k j ω, fun j ↦ m.stepMark k j ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hφ_meas.comap_le
  have hlaw_X : ∀ k, HasLaw (X k) ((stepLaw m.env).map φ) m.P := fun k ↦
    (⟨hφ_meas.aemeasurable, rfl⟩ : HasLaw φ ((stepLaw m.env).map φ) (stepLaw m.env)).comp
      (m.hasLaw_step k)
  let ρ : ℝ := ∫ ω, X 0 ω ∂m.P
  have hρ_nn : 0 ≤ ρ := integral_nonneg (hX_nn 0)
  have hX0_lt1 : ∀ᵐ ω ∂m.P, X 0 ω < 1 := by
    have hae : ∀ᵐ ω ∂m.P, ∀ j : E, 0 < m.stepWait 0 j ω :=
      ae_all_iff.mpr fun j ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (m.hasLaw_stepWait 0 j)
    refine hae.mono fun ω hω ↦ Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (NNReal.coe_pos.mpr ?_))
    exact (Finset.lt_inf'_iff (H := ⟨i, Finset.mem_univ i⟩)).mpr fun j _ ↦
      Real.lt_toNNReal_iff_coe_lt.mpr (by simpa using hω j)
  have hρ_lt1 : ρ < 1 := by
    have hint : Integrable (fun ω ↦ 1 - X 0 ω) m.P :=
      Integrable.of_bound (measurable_const.sub (hX_meas 0)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hX_le1 0 ω))]; linarith [hX_nn 0 ω])
    have hpos_int : 0 < ∫ ω, 1 - X 0 ω ∂m.P := by
      rw [integral_pos_iff_support_of_nonneg (fun ω ↦ sub_nonneg.mpr (hX_le1 0 ω)) hint]
      have hsupp : {ω | X 0 ω < 1} ⊆ Function.support fun ω ↦ 1 - X 0 ω := fun ω hω ↦ by
        change X 0 ω < 1 at hω
        simp only [Function.mem_support, ne_eq, sub_eq_zero]; linarith
      have hcompl : m.P {ω | X 0 ω < 1}ᶜ = 0 := ae_iff.mp hX0_lt1
      have hprob1 : m.P {ω | X 0 ω < 1} = 1 := by
        rw [← compl_compl {ω | X 0 ω < 1}, measure_compl (measurableSet_lt (hX_meas 0)
          measurable_const).compl (measure_ne_top _ _), hcompl, tsub_zero, measure_univ]
      exact lt_of_lt_of_le zero_lt_one (hprob1 ▸ measure_mono hsupp)
    have hX0_int : Integrable (X 0) m.P := Integrable.of_bound (hX_meas 0).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hX_le1 0 ω)
    have hP_univ : m.P.real univ = 1 := by simp [measureReal_def]
    have hsub_int : ∫ ω, 1 - X 0 ω ∂m.P = 1 - ρ := by
      rw [integral_sub (integrable_const 1) hX0_int, integral_const, smul_eq_mul, hP_univ, mul_one]
    linarith
  have hint_prod : ∀ n, ∫ ω, ∏ k ∈ Finset.range n, X k ω ∂m.P = ρ ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      simp_rw [Finset.prod_range_succ]
      have hρ_eq : ρ = ∫ x, x ∂((stepLaw m.env).map φ) := (hlaw_X 0).integral_eq
      rw [pow_succ, ← ih, hρ_eq, ← (hlaw_X n).integral_eq]
      have hind := hX_indep.indepFun_prod_range_succ hX_meas n
      have hpeq : (∏ k ∈ Finset.range n, X k) = fun ω ↦ ∏ k ∈ Finset.range n, X k ω := by
        ext ω; simp
      have hprod_meas : Measurable (∏ k ∈ Finset.range n, X k) := by
        rw [hpeq]; exact Finset.measurable_prod _ fun k _ ↦ hX_meas k
      simpa using hind.integral_mul_eq_mul_integral hprod_meas.aestronglyMeasurable
        (hX_meas n).aestronglyMeasurable
  have hnull_M : ∀ M : ℕ, m.P {ω | ∀ n, ∑ k ∈ Finset.range n, minWait k ω ≤ (M : ℝ≥0)} = 0 := by
    intro M; let A : Set Ω := {ω | ∀ n, ∑ k ∈ Finset.range n, minWait k ω ≤ (M : ℝ≥0)}
    have hA_meas : MeasurableSet A := by
      change MeasurableSet {ω | ∀ n, ∑ k ∈ Finset.range n, minWait k ω ≤ (M : ℝ≥0)}
      simp_rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun n ↦
        measurableSet_le (Finset.measurable_sum (Finset.range n) fun k _ ↦ hmin_meas k)
          measurable_const
    have hpow : ∀ n, Real.exp (-(M : ℝ)) * m.P.real A ≤ ρ ^ n := fun n ↦ by
      have hprod_int : Integrable (fun ω ↦ ∏ k ∈ Finset.range n, X k ω) m.P :=
        Integrable.of_bound (Finset.measurable_prod _ fun k _ ↦ hX_meas k).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun k _ ↦ hX_nn k ω)]
            exact Finset.prod_le_one₀ (fun k _ ↦ hX_nn k ω) fun k _ ↦ hX_le1 k ω)
      calc Real.exp (-(M : ℝ)) * m.P.real A
          = ∫ _ in A, Real.exp (-(M : ℝ)) ∂m.P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in A, ∏ k ∈ Finset.range n, X k ω ∂m.P := by
            refine setIntegral_mono_on (integrable_const _) hprod_int.integrableOn hA_meas
              fun ω hω ↦ ?_
            have hle := Real.exp_le_exp.mpr (neg_le_neg (NNReal.coe_le_coe.mpr (hω n)))
            simpa [X, NNReal.coe_sum, ← Finset.sum_neg_distrib, Real.exp_sum] using hle
        _ ≤ ∫ ω, ∏ k ∈ Finset.range n, X k ω ∂m.P :=
            setIntegral_le_integral hprod_int
              (Eventually.of_forall fun ω ↦ Finset.prod_nonneg fun k _ ↦ hX_nn k ω)
        _ = ρ ^ n := hint_prod n
    have hz : Real.exp (-(M : ℝ)) * m.P.real A = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1) (Eventually.of_forall hpow))
        (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
    rcases mul_eq_zero.mp hz with hexp | hP
    · exact absurd hexp (Real.exp_pos _).ne'
    · exact (measureReal_eq_zero_iff (measure_ne_top m.P A)).mp hP
  rw [ae_iff]; refine measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null hnull_M)
  simp only [mem_ofPred_eq, tendsto_atTop_atTop, not_forall, not_exists, not_le] at hω
  rcases hω with ⟨B, hB⟩; refine mem_iUnion.mpr ⟨⌈(B : ℝ)⌉₊ + 1, fun n ↦ ?_⟩
  rcases hB n with ⟨k, hk, hk_lt⟩
  have hsum_le := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    fun _ _ _ ↦ bot_le).trans (harr_ge k ω)
  exact NNReal.coe_le_coe.mp (((NNReal.coe_le_coe.mpr hsum_le).trans_lt
    (NNReal.coe_lt_coe.mpr hk_lt)).le.trans (Nat.le_ceil (B : ℝ) |>.trans (by norm_cast; omega)))

end RandomEnvModel

end Papers.arxiv_2608_06565
