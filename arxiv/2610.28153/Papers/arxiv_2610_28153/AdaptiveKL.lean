module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Amirreza Zamani, Tobias J.
   Oechtering, Mikael Skoglund, "Lower bounds for Bayesian CVaR in interactive problems with
   local differential privacy", arXiv:2610.28153 (v1), https://arxiv.org/abs/2610.28153.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28153.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.LocalContraction
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Adaptive Transcript KL Chain Rule and Sequential Local Differential Privacy

This module formalizes the adaptive Kullback–Leibler chain rule for general interactive
statistical decision making (ISDM) and the sequential local differential privacy (LDP) observation
model and transcript divergence contraction from `arXiv:2610.28153v1` (Section 7, Appendix C
Step 3, and Appendix D) under standard Lean axioms:

1. **Adaptive transcript KL chain rule for general ISDM** (`klDiv_measurableEquiv`,
   `klDiv_transcriptKernelAux_two_env_eq_sum`, `klDiv_transcriptLaw_two_env_eq_sum`,
   `klDiv_transcriptLaw_eq_sum`): when two environments `env₁` (at model `m₁`) and `env₂` (at
   model `m₂`) interact with the same procedure `alg`, the action-selection kernels cancel at
   every round and the full `T`-round transcript KL divergence equals the sum over `t : Fin T` of
   the expected conditional observation-kernel KL divergences under `transcriptLaw env₁ alg m₁`.
2. **Sequential local differential privacy in ISDM** (`RawObsEnv`, `RawObsEnv.ofHistoryFree`,
   `RawObsEnv.ofStationaryKernel`, `LDPProcedure`, `channelSlice`, `IsChannelLDP`,
   `IsSequentialLDP`, `exists_isSequentialLDP`, `releasedObsKernel`, `releasedISDMEnv`,
   `releasedISDMProcedure`, `ldpTranscriptLaw`, `ldpBayesianJointLaw`, `ldpBayesianCVaR`,
   `ldpBayesianCVaRReal`, `optimalLDPBayesianCVaR`): Definition 7.1 (`def:sequential-ldp`,
   `eq:ldp-def`), the released observation kernel (`eq:released-kernel`), the ISDM embedding under
   LDP, and the constrained Bayesian CVaR value (`eq:ldp-value`).
3. **Conditional contraction and adaptive transcript KL bound under LDP** (`rawObsTVTwoEnv`,
   `rawObsTV`, `jeffreysDiv_releasedObsKernel_two_env_le`, `klDiv_releasedObsKernel_two_env_le`,
   `klDiv_ldpTranscriptLaw_two_env_le`, `klDiv_ldpTranscriptLaw_le`,
   `toReal_klDiv_ldpTranscriptLaw_le`, `sum_ldpContractionCoeff_le_sixteen_mul_sum_sq`,
   `ldpTranscriptLaw_two_env_eq_of_eps_zero`, `klDiv_ldpTranscriptLaw_eq_zero_of_eps_zero`):
   conditional one-round Duchi–Jordan–Wainwright contraction (`eq:conditional-ldp-contraction`),
   Proposition 7.3 (`prop:ldp-transcript`, `eq:adaptive-ldp-kl`), Remark 7.4 quadratic regime
   bound, and exact zero-privacy transcript collapse.
-/

public section

namespace Papers.arxiv_2610_28153

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Adaptive Transcript KL Chain Rule for General ISDM -/

/-- Invariance of Kullback–Leibler divergence under pushforward by a measurable equivalence. -/
theorem klDiv_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable,
    e.symm_comp_self, Measure.map_id, Measure.map_id] at h

/-- Measurability of the conditional observation-kernel KL divergence `(h, a) ↦ klDiv ...` at
round `t` when the observation space `Y` is countably generated. -/
theorem measurable_klDiv_obsKernel_pair
    {M₁ M₂ A Y : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {T : ℕ} (env₁ : ISDMEnv M₁ A Y T) (env₂ : ISDMEnv M₂ A Y T)
    (m₁ : M₁) (m₂ : M₂) (t : Fin T) :
    Measurable fun p : History A Y t.1 × A ↦
      klDiv ((env₁.obsKernel t) (m₁, p)) ((env₂.obsKernel t) (m₂, p)) := by
  let κ₁ : Kernel (History A Y t.1 × A) Y :=
    (env₁.obsKernel t).comap (fun p ↦ (m₁, p)) (by fun_prop)
  let κ₂ : Kernel (History A Y t.1 × A) Y :=
    (env₂.obsKernel t).comap (fun p ↦ (m₂, p)) (by fun_prop)
  simpa [κ₁, κ₂, Kernel.comap_apply] using ProbabilityTheory.Kernel.measurable_klDiv κ₁ κ₂

private lemma measurable_klDiv_obsKernel_history
    {M₁ M₂ A Y : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {T n : ℕ} (hn : n ≤ T) (env₁ : ISDMEnv M₁ A Y T) (env₂ : ISDMEnv M₂ A Y T)
    (m₁ : M₁) (m₂ : M₂) (i : Fin n) :
    Measurable fun H : History A Y n ↦
      klDiv ((env₁.obsKernel ⟨i.1, i.2.trans_le hn⟩) (m₁, (historyPrefix i.2.le H, (H i).1)))
        ((env₂.obsKernel ⟨i.1, i.2.trans_le hn⟩) (m₂, (historyPrefix i.2.le H, (H i).1))) := by
  have hpair := measurable_klDiv_obsKernel_pair env₁ env₂ m₁ m₂ ⟨i.1, i.2.trans_le hn⟩
  have hproj : Measurable fun H : History A Y n ↦ (historyPrefix i.2.le H, (H i).1) :=
    (measurable_historyPrefix i.2.le).prodMk (measurable_fst.comp (measurable_pi_apply i))
  exact hpair.comp hproj

/-- Measurability of the round-`t` conditional observation-kernel KL divergence as a function of
the full `T`-round transcript when `Y` is countably generated. -/
theorem measurable_klDiv_obsKernel_transcript
    {M₁ M₂ A Y : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {T : ℕ} (env₁ : ISDMEnv M₁ A Y T) (env₂ : ISDMEnv M₂ A Y T)
    (m₁ : M₁) (m₂ : M₂) (t : Fin T) :
    Measurable fun H : Transcript A Y T ↦
      klDiv ((env₁.obsKernel t) (m₁, (historyPrefix t.isLt.le H, (H t).1)))
        ((env₂.obsKernel t) (m₂, (historyPrefix t.isLt.le H, (H t).1))) :=
  measurable_klDiv_obsKernel_history le_rfl env₁ env₂ m₁ m₂ t

/-- Prefix `n`-round adaptive KL chain rule for two ISDM environments interacting with a shared
procedure `alg`. -/
theorem klDiv_transcriptKernelAux_two_env_eq_sum
    {M₁ M₂ A Y : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y]
    {T : ℕ} (env₁ : ISDMEnv M₁ A Y T) (env₂ : ISDMEnv M₂ A Y T)
    (alg : ISDMProcedure A Y T) (m₁ : M₁) (m₂ : M₂) (n : ℕ) (hn : n ≤ T) :
    klDiv (transcriptKernelAux env₁ alg n hn m₁) (transcriptKernelAux env₂ alg n hn m₂) =
      ∑ i : Fin n,
        ∫⁻ H, klDiv
          ((env₁.obsKernel ⟨i.1, i.2.trans_le hn⟩)
            (m₁, (historyPrefix i.2.le H, (H i).1)))
          ((env₂.obsKernel ⟨i.1, i.2.trans_le hn⟩)
            (m₂, (historyPrefix i.2.le H, (H i).1)))
        ∂(transcriptKernelAux env₁ alg n hn m₁) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hn' : n ≤ T := Nat.le_of_succ_le hn
    let _ : @IsMarkovKernel (M₁ × History A Y n) (A × Y) _ _ (stepKernel env₁ alg ⟨n, hn⟩) :=
      isMarkovKernel_stepKernel env₁ alg ⟨n, hn⟩
    let _ : @IsMarkovKernel (M₂ × History A Y n) (A × Y) _ _ (stepKernel env₂ alg ⟨n, hn⟩) :=
      isMarkovKernel_stepKernel env₂ alg ⟨n, hn⟩
    let _ : @IsMarkovKernel (History A Y n) A _ _ (alg.policy ⟨n, hn⟩) :=
      alg.isMarkovKernel_policy ⟨n, hn⟩
    let _ : @IsMarkovKernel (M₁ × (History A Y n × A)) Y _ _ (env₁.obsKernel ⟨n, hn⟩) :=
      env₁.isMarkovKernel_obsKernel ⟨n, hn⟩
    let _ : @IsMarkovKernel (M₂ × (History A Y n × A)) Y _ _ (env₂.obsKernel ⟨n, hn⟩) :=
      env₂.isMarkovKernel_obsKernel ⟨n, hn⟩
    have hLHS :
        klDiv (transcriptKernelAux env₁ alg (n + 1) hn m₁)
            (transcriptKernelAux env₂ alg (n + 1) hn m₂) =
          klDiv (transcriptKernelAux env₁ alg n hn' m₁)
              (transcriptKernelAux env₂ alg n hn' m₂) +
            ∫⁻ h, ∫⁻ a,
              klDiv ((env₁.obsKernel ⟨n, hn⟩) (m₁, (h, a)))
                ((env₂.obsKernel ⟨n, hn⟩) (m₂, (h, a)))
              ∂(alg.policy ⟨n, hn⟩ h) ∂(transcriptKernelAux env₁ alg n hn' m₁) := by
      rw [transcriptKernelAux_succ_apply, transcriptKernelAux_succ_apply,
        klDiv_measurableEquiv (historySnocEquiv A Y n),
        TauCeti.klDiv_compProd_eq_add_lintegral]
      congr 1
      refine lintegral_congr fun h ↦ ?_
      rw [Kernel.sectR_apply, Kernel.sectR_apply, stepKernel_apply, stepKernel_apply,
        TauCeti.klDiv_compProd_right]
      simp [Kernel.comap_apply]
    rw [hLHS, ih hn', Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmeas_j := measurable_klDiv_obsKernel_history hn' env₁ env₂ m₁ m₂ j
      have hpre := transcriptKernelAux_map_historyPrefix_succ env₁ alg n hn m₁
      rw [← hpre, lintegral_map hmeas_j (measurable_historyPrefix (Nat.le_succ n))]
      refine lintegral_congr fun H ↦ ?_
      have hcast : Fin.castLE (Nat.le_succ n) j = Fin.castSucc j := rfl
      have hpref : historyPrefix j.2.le (historyPrefix (Nat.le_succ n) H) =
          historyPrefix (Fin.castSucc j).2.le H := by
        rw [historyPrefix_trans]
      simp only [historyPrefix_apply, hcast]
      rw [hpref]
      rfl
    · have hmeas_last :=
        measurable_klDiv_obsKernel_history hn env₁ env₂ m₁ m₂ (Fin.last n)
      rw [transcriptKernelAux_succ_apply,
        lintegral_map hmeas_last (historySnocEquiv A Y n).measurable]
      have hmeas_prod : Measurable fun p : History A Y n × (A × Y) ↦
          klDiv ((env₁.obsKernel ⟨n, hn⟩) (m₁, (p.1, p.2.1)))
            ((env₂.obsKernel ⟨n, hn⟩) (m₂, (p.1, p.2.1))) :=
        (measurable_klDiv_obsKernel_pair env₁ env₂ m₁ m₂ ⟨n, hn⟩).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have heq_snoc : ∀ p : History A Y n × (A × Y),
          klDiv
            ((env₁.obsKernel ⟨(Fin.last n).1, (Fin.last n).2.trans_le hn⟩)
              (m₁, (historyPrefix (Fin.last n).2.le (historySnocEquiv A Y n p),
                (historySnocEquiv A Y n p (Fin.last n)).1)))
            ((env₂.obsKernel ⟨(Fin.last n).1, (Fin.last n).2.trans_le hn⟩)
              (m₂, (historyPrefix (Fin.last n).2.le (historySnocEquiv A Y n p),
                (historySnocEquiv A Y n p (Fin.last n)).1))) =
          klDiv ((env₁.obsKernel ⟨n, hn⟩) (m₁, (p.1, p.2.1)))
            ((env₂.obsKernel ⟨n, hn⟩) (m₂, (p.1, p.2.1))) := by
        intro p
        change klDiv
            ((env₁.obsKernel ⟨n, hn⟩)
              (m₁, (historyPrefix (Nat.le_succ n) (historySnocEquiv A Y n p),
                (historySnocEquiv A Y n p (Fin.last n)).1)))
            ((env₂.obsKernel ⟨n, hn⟩)
              (m₂, (historyPrefix (Nat.le_succ n) (historySnocEquiv A Y n p),
                (historySnocEquiv A Y n p (Fin.last n)).1))) = _
        rw [historyPrefix_historySnocEquiv, historySnocEquiv_apply_last]
      simp_rw [heq_snoc]
      rw [Measure.lintegral_compProd hmeas_prod]
      refine lintegral_congr fun h ↦ ?_
      have hmeas_ay : Measurable fun ay : A × Y ↦
          klDiv ((env₁.obsKernel ⟨n, hn⟩) (m₁, (h, ay.1)))
            ((env₂.obsKernel ⟨n, hn⟩) (m₂, (h, ay.1))) :=
        (measurable_klDiv_obsKernel_pair env₁ env₂ m₁ m₂ ⟨n, hn⟩).comp
          (measurable_const.prodMk measurable_fst)
      rw [Kernel.sectR_apply, stepKernel_apply, Measure.lintegral_compProd hmeas_ay]
      refine lintegral_congr fun a ↦ ?_
      simp [Kernel.comap_apply]

/-- Adaptive transcript KL chain rule for two ISDM environments `env₁` (at model `m₁`) and `env₂`
(at model `m₂`) interacting with the same procedure `alg`. -/
theorem klDiv_transcriptLaw_two_env_eq_sum
    {M₁ M₂ A Y : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y]
    {T : ℕ} (env₁ : ISDMEnv M₁ A Y T) (env₂ : ISDMEnv M₂ A Y T)
    (alg : ISDMProcedure A Y T) (m₁ : M₁) (m₂ : M₂) :
    klDiv (transcriptLaw env₁ alg m₁) (transcriptLaw env₂ alg m₂) =
      ∑ t : Fin T,
        ∫⁻ H, klDiv
          ((env₁.obsKernel t) (m₁, (historyPrefix t.isLt.le H, (H t).1)))
          ((env₂.obsKernel t) (m₂, (historyPrefix t.isLt.le H, (H t).1)))
        ∂(transcriptLaw env₁ alg m₁) := by
  rw [transcriptLaw_apply, transcriptLaw_apply, transcriptKernel_def, transcriptKernel_def]
  exact klDiv_transcriptKernelAux_two_env_eq_sum env₁ env₂ alg m₁ m₂ T le_rfl

/-- Adaptive transcript KL chain rule for two models `m, m' : M` within a single ISDM environment
`env` under a shared procedure `alg`. -/
theorem klDiv_transcriptLaw_eq_sum
    {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y]
    {T : ℕ} (env : ISDMEnv M A Y T) (alg : ISDMProcedure A Y T) (m m' : M) :
    klDiv (transcriptLaw env alg m) (transcriptLaw env alg m') =
      ∑ t : Fin T,
        ∫⁻ H, klDiv
          ((env.obsKernel t) (m, (historyPrefix t.isLt.le H, (H t).1)))
          ((env.obsKernel t) (m', (historyPrefix t.isLt.le H, (H t).1)))
        ∂(transcriptLaw env alg m) :=
  klDiv_transcriptLaw_two_env_eq_sum env env alg m m'

/-! ### 2. Observation Model and Sequential Local Differential Privacy -/

/-- Raw observation environment over model space `M`, action space `A`, raw observation space `Y`,
released observation space `Z`, and horizon `T`, specifying the conditional raw observation kernel
given `(model, (released_history, action))` at each round `t : Fin T`. -/
@[ext]
structure RawObsEnv (M A Y Z : Type*) [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] (T : ℕ) where
  /-- Round-`t` conditional raw observation kernel given `(model, (released_history, action))`. -/
  rawObsKernel : (t : Fin T) → Kernel (M × (History A Z t.1 × A)) Y
  /-- Each round's raw observation kernel is a Markov probability kernel. -/
  isMarkovKernel_rawObsKernel : ∀ t, IsMarkovKernel (rawObsKernel t) := by infer_instance

attribute [instance] RawObsEnv.isMarkovKernel_rawObsKernel

/-- Lift a family of history-independent Markov observation kernels `(t : Fin T) → Kernel (M × A) Y`
to a `RawObsEnv M A Y Z T` for any released observation space `Z`. -/
noncomputable def RawObsEnv.ofHistoryFree {M A Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (κ : (t : Fin T) → Kernel (M × A) Y) [∀ t, IsMarkovKernel (κ t)] :
    RawObsEnv M A Y Z T where
  rawObsKernel t := (κ t).comap (fun p ↦ (p.1, p.2.2)) (by fun_prop)

/-- Definitional equality for `RawObsEnv.ofHistoryFree`. -/
theorem RawObsEnv.ofHistoryFree_def {M A Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (κ : (t : Fin T) → Kernel (M × A) Y) [∀ t, IsMarkovKernel (κ t)] :
    RawObsEnv.ofHistoryFree (Z := Z) κ =
      ⟨fun t ↦ (κ t).comap (fun p ↦ (p.1, p.2.2)) (by fun_prop),
        fun _ ↦ inferInstance⟩ := by rfl

@[simp, grind =]
theorem RawObsEnv.ofHistoryFree_rawObsKernel_apply {M A Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (κ : (t : Fin T) → Kernel (M × A) Y) [∀ t, IsMarkovKernel (κ t)]
    (t : Fin T) (p : M × (History A Z t.1 × A)) :
    (RawObsEnv.ofHistoryFree (Z := Z) κ).rawObsKernel t p = κ t (p.1, p.2.2) := by
  rw [RawObsEnv.ofHistoryFree_def, Kernel.comap_apply]

/-- Lift a stationary, history-independent Markov observation kernel `Kernel (M × A) Y` to a
`T`-round `RawObsEnv M A Y Z T` for any released observation space `Z`. -/
noncomputable def RawObsEnv.ofStationaryKernel {M A Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] (T : ℕ)
    (κ : Kernel (M × A) Y) [IsMarkovKernel κ] :
    RawObsEnv M A Y Z T :=
  RawObsEnv.ofHistoryFree (fun _ : Fin T ↦ κ)

/-- Definitional equality for `RawObsEnv.ofStationaryKernel`. -/
theorem RawObsEnv.ofStationaryKernel_def {M A Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] (T : ℕ)
    (κ : Kernel (M × A) Y) [IsMarkovKernel κ] :
    RawObsEnv.ofStationaryKernel (Z := Z) T κ =
      RawObsEnv.ofHistoryFree (fun _ : Fin T ↦ κ) := by rfl

@[simp, grind =]
theorem RawObsEnv.ofStationaryKernel_rawObsKernel_apply {M A Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] (T : ℕ)
    (κ : Kernel (M × A) Y) [IsMarkovKernel κ]
    (t : Fin T) (p : M × (History A Z t.1 × A)) :
    (RawObsEnv.ofStationaryKernel (Z := Z) T κ).rawObsKernel t p = κ (p.1, p.2.2) := by
  rw [RawObsEnv.ofStationaryKernel_def, RawObsEnv.ofHistoryFree_rawObsKernel_apply]

/-- Interactive procedure equipped with sequential privatization channels over action space `A`,
raw observation space `Y`, released observation space `Z`, and horizon `T`. -/
@[ext]
structure LDPProcedure (A Y Z : Type*) [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] (T : ℕ) where
  /-- Round-`t` randomized action-selection kernel given past released history. -/
  policy : (t : Fin T) → Kernel (History A Z t.1) A
  /-- Round-`t` privatization channel mapping `((released_history, action), raw_obs)` to `Z`. -/
  channel : (t : Fin T) → Kernel ((History A Z t.1 × A) × Y) Z
  /-- Each round's policy kernel is a Markov probability kernel. -/
  isMarkovKernel_policy : ∀ t, IsMarkovKernel (policy t) := by infer_instance
  /-- Each round's privatization channel is a Markov probability kernel. -/
  isMarkovKernel_channel : ∀ t, IsMarkovKernel (channel t) := by infer_instance

attribute [instance] LDPProcedure.isMarkovKernel_policy LDPProcedure.isMarkovKernel_channel

/-- Slice of a history-and-action-conditioned channel `W : Kernel ((H × A) × Y) Z` at fixed
history `h : H` and action `a : A`, yielding a kernel `Kernel Y Z`. -/
noncomputable def channelSlice {H A Y Z : Type*} [MeasurableSpace H] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z]
    (W : Kernel ((H × A) × Y) Z) (h : H) (a : A) : Kernel Y Z :=
  W.comap (fun y ↦ ((h, a), y)) (by fun_prop)

/-- Definitional equality for `channelSlice`. -/
theorem channelSlice_def {H A Y Z : Type*} [MeasurableSpace H] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z]
    (W : Kernel ((H × A) × Y) Z) (h : H) (a : A) :
    channelSlice W h a = W.comap (fun y ↦ ((h, a), y)) (by fun_prop) := by rfl

/-- `channelSlice W h a` is a Markov kernel whenever `W` is a Markov kernel. -/
instance isMarkovKernel_channelSlice {H A Y Z : Type*} [MeasurableSpace H] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z]
    (W : Kernel ((H × A) × Y) Z) [IsMarkovKernel W] (h : H) (a : A) :
    IsMarkovKernel (channelSlice W h a) := by
  rw [channelSlice_def]; infer_instance

@[simp, grind =]
theorem channelSlice_apply {H A Y Z : Type*} [MeasurableSpace H] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z]
    (W : Kernel ((H × A) × Y) Z) (h : H) (a : A) (y : Y) :
    channelSlice W h a y = W ((h, a), y) := by
  rw [channelSlice_def, Kernel.comap_apply]

/-- A conditional channel `W : Kernel ((H × A) × Y) Z` satisfies `ε`-local differential privacy if
every history-action slice `channelSlice W h a` satisfies `InformationTheory.IsLocalDPKernel ε`. -/
def IsChannelLDP {H A Y Z : Type*} [MeasurableSpace H] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z]
    (ε : ℝ) (W : Kernel ((H × A) × Y) Z) : Prop :=
  ∀ (h : H) (a : A), IsLocalDPKernel ε (channelSlice W h a)

/-- Definitional equality for `IsChannelLDP`. -/
theorem isChannelLDP_def {H A Y Z : Type*} [MeasurableSpace H] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z]
    (ε : ℝ) (W : Kernel ((H × A) × Y) Z) :
    IsChannelLDP ε W = ∀ (h : H) (a : A), IsLocalDPKernel ε (channelSlice W h a) := by rfl

/-- Slice-kernel characterization of `IsChannelLDP`. -/
theorem isChannelLDP_iff_channelSlice {H A Y Z : Type*} [MeasurableSpace H] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {ε : ℝ} {W : Kernel ((H × A) × Y) Z} :
    IsChannelLDP ε W ↔ ∀ (h : H) (a : A), IsLocalDPKernel ε (channelSlice W h a) := Iff.rfl

/-- Explicit eventwise ratio characterization of `IsChannelLDP`: for every history `h`, action `a`,
raw observations `y, y'`, and measurable event `C ⊆ Z`,
`W ((h, a), y) C ≤ ENNReal.ofReal (Real.exp ε) * W ((h, a), y') C`. -/
@[simp, grind =]
theorem isChannelLDP_iff {H A Y Z : Type*} [MeasurableSpace H] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {ε : ℝ} {W : Kernel ((H × A) × Y) Z} :
    IsChannelLDP ε W ↔
      ∀ (h : H) (a : A) (y y' : Y) ⦃C : Set Z⦄, MeasurableSet C →
        W ((h, a), y) C ≤ ENNReal.ofReal (Real.exp ε) * W ((h, a), y') C := by
  simp [isChannelLDP_def, isLocalDPKernel_iff]

/-- Extracting `IsLocalDPKernel ε (channelSlice W h a)` from `IsChannelLDP ε W`. -/
theorem IsChannelLDP.channelSlice {H A Y Z : Type*} [MeasurableSpace H] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {ε : ℝ} {W : Kernel ((H × A) × Y) Z} (hW : IsChannelLDP ε W) (h : H) (a : A) :
    IsLocalDPKernel ε (channelSlice W h a) :=
  hW h a

/-- Monotonicity of `IsChannelLDP` in the privacy budget `ε`. -/
theorem IsChannelLDP.mono {H A Y Z : Type*} [MeasurableSpace H] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {W : Kernel ((H × A) × Y) Z} (hW : IsChannelLDP ε₁ W) :
    IsChannelLDP ε₂ W :=
  fun h a ↦ (hW h a).mono hε

/-- A procedure `alg : LDPProcedure A Y Z T` satisfies sequential local differential privacy with
privacy schedule `ε : Fin T → ℝ` if `alg.channel t` is `(ε t)`-LDP at every round `t : Fin T`. -/
def IsSequentialLDP {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] {T : ℕ}
    (ε : Fin T → ℝ) (alg : LDPProcedure A Y Z T) : Prop :=
  ∀ t : Fin T, IsChannelLDP (ε t) (alg.channel t)

/-- Definitional equality for `IsSequentialLDP`. -/
theorem isSequentialLDP_def {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] {T : ℕ}
    (ε : Fin T → ℝ) (alg : LDPProcedure A Y Z T) :
    IsSequentialLDP ε alg = ∀ t : Fin T, IsChannelLDP (ε t) (alg.channel t) := by rfl

/-- Roundwise `IsChannelLDP` characterization of `IsSequentialLDP`. -/
theorem isSequentialLDP_iff_isChannelLDP {A Y Z : Type*} [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    {ε : Fin T → ℝ} {alg : LDPProcedure A Y Z T} :
    IsSequentialLDP ε alg ↔ ∀ t : Fin T, IsChannelLDP (ε t) (alg.channel t) := Iff.rfl

/-- Explicit roundwise and eventwise characterization of `IsSequentialLDP`. -/
@[simp, grind =]
theorem isSequentialLDP_iff {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] {T : ℕ}
    {ε : Fin T → ℝ} {alg : LDPProcedure A Y Z T} :
    IsSequentialLDP ε alg ↔
      ∀ (t : Fin T) (h : History A Z t.1) (a : A) (y y' : Y) ⦃C : Set Z⦄, MeasurableSet C →
        alg.channel t ((h, a), y) C ≤
          ENNReal.ofReal (Real.exp (ε t)) * alg.channel t ((h, a), y') C := by
  simp [isSequentialLDP_def]

/-- Round-`t` channel privacy extracted from `IsSequentialLDP ε alg`. -/
theorem IsSequentialLDP.channel {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] {T : ℕ}
    {ε : Fin T → ℝ} {alg : LDPProcedure A Y Z T}
    (halg : IsSequentialLDP ε alg) (t : Fin T) :
    IsChannelLDP (ε t) (alg.channel t) :=
  halg t

/-- Monotonicity of `IsSequentialLDP` under coordinatewise relaxation of privacy budgets. -/
theorem IsSequentialLDP.mono {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] {T : ℕ}
    {ε₁ ε₂ : Fin T → ℝ} (hε : ∀ t, ε₁ t ≤ ε₂ t) {alg : LDPProcedure A Y Z T}
    (halg : IsSequentialLDP ε₁ alg) :
    IsSequentialLDP ε₂ alg :=
  fun t ↦ (halg t).mono (hε t)

/-- Constant Dirac LDP procedure always playing `a₀ : A` and releasing `z₀ : Z`. -/
noncomputable def constLDPProcedure {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] (T : ℕ) (a₀ : A) (z₀ : Z) : LDPProcedure A Y Z T where
  policy _ := Kernel.const _ (Measure.dirac a₀)
  channel _ := Kernel.const _ (Measure.dirac z₀)

/-- Definitional equality for `constLDPProcedure`. -/
theorem constLDPProcedure_def {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] (T : ℕ) (a₀ : A) (z₀ : Z) :
    constLDPProcedure (Y := Y) T a₀ z₀ =
      ⟨fun _ ↦ Kernel.const _ (Measure.dirac a₀),
        fun _ ↦ Kernel.const _ (Measure.dirac z₀),
        fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩ := by rfl

@[simp, grind =]
theorem constLDPProcedure_policy {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] (T : ℕ) (a₀ : A) (z₀ : Z) (t : Fin T) :
    (constLDPProcedure (Y := Y) T a₀ z₀).policy t = Kernel.const _ (Measure.dirac a₀) := by rfl

@[simp, grind =]
theorem constLDPProcedure_channel {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] (T : ℕ) (a₀ : A) (z₀ : Z) (t : Fin T) :
    (constLDPProcedure (Y := Y) T a₀ z₀).channel t = Kernel.const _ (Measure.dirac z₀) := by rfl

/-- For any nonnegative privacy schedule `0 ≤ ε t`, `constLDPProcedure T a₀ z₀` satisfies
`IsSequentialLDP ε`. -/
theorem isSequentialLDP_constLDPProcedure {A Y Z : Type*} [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (a₀ : A) (z₀ : Z) {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t) :
    IsSequentialLDP ε (constLDPProcedure (Y := Y) T a₀ z₀) := by
  rw [isSequentialLDP_iff_isChannelLDP]
  intro t h a
  have hconst : channelSlice ((constLDPProcedure (Y := Y) T a₀ z₀).channel t) h a =
      Kernel.const Y (Measure.dirac z₀) := by
    ext y s hs
    simp
  rw [hconst]
  exact isLocalDPKernel_const (hε t) (Measure.dirac z₀)

/-- Nonemptiness of the class of `ε`-sequentially locally differentially private procedures
whenever `A` and `Z` are nonempty and `∀ t, 0 ≤ ε t`. -/
theorem exists_isSequentialLDP {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [Nonempty A] [Nonempty Z] {T : ℕ}
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t) :
    Nonempty {alg : LDPProcedure A Y Z T // IsSequentialLDP ε alg} := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  exact ⟨⟨constLDPProcedure T a₀ z₀, isSequentialLDP_constLDPProcedure a₀ z₀ hε⟩⟩

/-- Released round-`t` observation kernel obtained by marginalizing the raw observation `Y`
through the privatization channel `alg.channel t`. -/
noncomputable def releasedObsKernel {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) (t : Fin T) :
    Kernel (M × (History A Z t.1 × A)) Z :=
  ((rawEnv.rawObsKernel t) ⊗ₖ
    ((alg.channel t).comap
      (fun p : (M × (History A Z t.1 × A)) × Y ↦ (p.1.2, p.2)) (by fun_prop))).snd

/-- Definitional equality for `releasedObsKernel`. -/
theorem releasedObsKernel_def {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) (t : Fin T) :
    releasedObsKernel rawEnv alg t =
      ((rawEnv.rawObsKernel t) ⊗ₖ
        ((alg.channel t).comap
          (fun p : (M × (History A Z t.1 × A)) × Y ↦ (p.1.2, p.2)) (by fun_prop))).snd := by rfl

/-- `releasedObsKernel rawEnv alg t` is a Markov kernel. -/
instance isMarkovKernel_releasedObsKernel {M A Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) (t : Fin T) :
    IsMarkovKernel (releasedObsKernel rawEnv alg t) := by
  rw [releasedObsKernel_def]; infer_instance

/-- Marginal-composition evaluation of `releasedObsKernel` at `p = (m, (h, a))`. -/
@[simp, grind =]
theorem releasedObsKernel_apply {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) (t : Fin T)
    (p : M × (History A Z t.1 × A)) :
    releasedObsKernel rawEnv alg t p =
      (channelSlice (alg.channel t) p.2.1 p.2.2) ∘ₘ (rawEnv.rawObsKernel t p) := by
  rw [releasedObsKernel_def, Kernel.snd_apply, Kernel.compProd_apply_eq_compProd_sectR]
  have hsect : Kernel.sectR
      ((alg.channel t).comap
        (fun q : (M × (History A Z t.1 × A)) × Y ↦ (q.1.2, q.2)) (by fun_prop)) p =
      channelSlice (alg.channel t) p.2.1 p.2.2 := by
    ext y s hs
    simp [Kernel.sectR_apply, Kernel.comap_apply]
  rw [hsect]
  change ((rawEnv.rawObsKernel t p) ⊗ₘ (channelSlice (alg.channel t) p.2.1 p.2.2)).snd = _
  exact Measure.snd_compProd _ _

/-- Eventwise integral formula for the released observation kernel:
`releasedObsKernel rawEnv alg t (m, (h, a)) C = ∫⁻ y, W_t(C | y, a, h) ∂P_t^M(dy | a, h)`. -/
theorem releasedObsKernel_apply_set {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) (t : Fin T)
    (m : M) (h : History A Z t.1) (a : A) {C : Set Z} (hC : MeasurableSet C) :
    releasedObsKernel rawEnv alg t (m, (h, a)) C =
      ∫⁻ y, alg.channel t ((h, a), y) C ∂(rawEnv.rawObsKernel t (m, (h, a))) := by
  rw [releasedObsKernel_apply,
    Measure.bind_apply hC (channelSlice (alg.channel t) h a).aemeasurable]
  simp only [channelSlice_apply]

/-- Induced ISDM environment over released observations `Z` generated by composing `rawEnv` with
the privatization channels of `alg`. -/
noncomputable def releasedISDMEnv {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) : ISDMEnv M A Z T where
  obsKernel t := releasedObsKernel rawEnv alg t

/-- Definitional equality for `releasedISDMEnv`. -/
theorem releasedISDMEnv_def {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) :
    releasedISDMEnv rawEnv alg = ⟨fun t ↦ releasedObsKernel rawEnv alg t, fun _ ↦ inferInstance⟩ :=
  by rfl

@[simp, grind =]
theorem releasedISDMEnv_obsKernel {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) (t : Fin T) :
    (releasedISDMEnv rawEnv alg).obsKernel t = releasedObsKernel rawEnv alg t := by rfl

/-- Underlying `ISDMProcedure A Z T` extracted from the action-selection policies of `alg`. -/
noncomputable def releasedISDMProcedure {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] {T : ℕ} (alg : LDPProcedure A Y Z T) : ISDMProcedure A Z T where
  policy := alg.policy

/-- Definitional equality for `releasedISDMProcedure`. -/
theorem releasedISDMProcedure_def {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] {T : ℕ} (alg : LDPProcedure A Y Z T) :
    releasedISDMProcedure alg = ⟨alg.policy, alg.isMarkovKernel_policy⟩ := by rfl

@[simp, grind =]
theorem releasedISDMProcedure_policy {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] {T : ℕ} (alg : LDPProcedure A Y Z T) (t : Fin T) :
    (releasedISDMProcedure alg).policy t = alg.policy t := by rfl

/-- Induced `T`-round released transcript distribution `ℙ_{LDP}^{m, alg}` on `Transcript A Z T`. -/
noncomputable def ldpTranscriptLaw {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) (m : M) :
    Measure (Transcript A Z T) :=
  transcriptLaw (releasedISDMEnv rawEnv alg) (releasedISDMProcedure alg) m

/-- Unapplied definitional equality for `ldpTranscriptLaw`. -/
theorem ldpTranscriptLaw_def {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) :
    ldpTranscriptLaw rawEnv alg =
      fun m ↦ transcriptLaw (releasedISDMEnv rawEnv alg) (releasedISDMProcedure alg) m := by rfl

@[simp, grind =]
theorem ldpTranscriptLaw_apply {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) (m : M) :
    ldpTranscriptLaw rawEnv alg m =
      transcriptLaw (releasedISDMEnv rawEnv alg) (releasedISDMProcedure alg) m := by rfl

/-- `ldpTranscriptLaw rawEnv alg m` is a probability measure for every model `m : M`. -/
instance isProbabilityMeasure_ldpTranscriptLaw {M A Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) (m : M) :
    IsProbabilityMeasure (ldpTranscriptLaw rawEnv alg m) := by
  rw [ldpTranscriptLaw_apply]; infer_instance

/-- Bayesian joint distribution of `(M, H_T^{LDP})` on `M × Transcript A Z T` under prior `μ`. -/
noncomputable def ldpBayesianJointLaw {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (μ : Measure M) (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) :
    Measure (M × Transcript A Z T) :=
  bayesianJointLaw μ (releasedISDMEnv rawEnv alg) (releasedISDMProcedure alg)

/-- Definitional equality for `ldpBayesianJointLaw`. -/
theorem ldpBayesianJointLaw_def {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (μ : Measure M) (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) :
    ldpBayesianJointLaw μ rawEnv alg =
      bayesianJointLaw μ (releasedISDMEnv rawEnv alg) (releasedISDMProcedure alg) := by rfl

@[simp, grind =]
theorem ldpBayesianJointLaw_apply {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (μ : Measure M) [SFinite μ] (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T)
    {s : Set (M × Transcript A Z T)} (hs : MeasurableSet s) :
    ldpBayesianJointLaw μ rawEnv alg s =
      ∫⁻ m, ldpTranscriptLaw rawEnv alg m (Prod.mk m ⁻¹' s) ∂μ := by
  rw [ldpBayesianJointLaw_def, bayesianJointLaw_apply _ _ _ hs]; rfl

/-- Under a probability prior `μ`, `ldpBayesianJointLaw μ rawEnv alg` is a probability measure. -/
instance isProbabilityMeasure_ldpBayesianJointLaw {M A Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (μ : Measure M) [IsProbabilityMeasure μ]
    (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) :
    IsProbabilityMeasure (ldpBayesianJointLaw μ rawEnv alg) := by
  rw [ldpBayesianJointLaw_def]; infer_instance

/-- First marginal of `ldpBayesianJointLaw μ rawEnv alg` is `μ`. -/
theorem ldpBayesianJointLaw_fst {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (μ : Measure M) [SFinite μ] (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) :
    (ldpBayesianJointLaw μ rawEnv alg).fst = μ := by
  rw [ldpBayesianJointLaw_def]
  exact bayesianJointLaw_fst μ (releasedISDMEnv rawEnv alg) (releasedISDMProcedure alg)

/-- Fixed-prior extended `EReal`-valued Bayesian CVaR of a loss `L : M × Transcript A Z T → ℝ`
under an LDP procedure `alg`. -/
noncomputable def ldpBayesianCVaR {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (μ : Measure M) (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T)
    (α : ℝ) (L : M × Transcript A Z T → ℝ) : EReal :=
  bayesianCVaR μ (releasedISDMEnv rawEnv alg) (releasedISDMProcedure alg) α L

/-- Unapplied definitional equality for `ldpBayesianCVaR`. -/
theorem ldpBayesianCVaR_def {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (μ : Measure M) (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) (α : ℝ) :
    ldpBayesianCVaR μ rawEnv alg α =
      fun L ↦ bayesianCVaR μ (releasedISDMEnv rawEnv alg) (releasedISDMProcedure alg) α L := by rfl

@[simp, grind =]
theorem ldpBayesianCVaR_apply {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (μ : Measure M) (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T)
    (α : ℝ) (L : M × Transcript A Z T → ℝ) :
    ldpBayesianCVaR μ rawEnv alg α L =
      bayesianCVaR μ (releasedISDMEnv rawEnv alg) (releasedISDMProcedure alg) α L := by rfl

/-- Fixed-prior real-valued Bayesian Expected Shortfall under an LDP procedure `alg`. -/
noncomputable def ldpBayesianCVaRReal {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (μ : Measure M) (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T)
    (α : ℝ) (L : M × Transcript A Z T → ℝ) : ℝ :=
  bayesianCVaRReal μ (releasedISDMEnv rawEnv alg) (releasedISDMProcedure alg) α L

/-- Unapplied definitional equality for `ldpBayesianCVaRReal`. -/
theorem ldpBayesianCVaRReal_def {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (μ : Measure M) (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T) (α : ℝ) :
    ldpBayesianCVaRReal μ rawEnv alg α =
      fun L ↦ bayesianCVaRReal μ (releasedISDMEnv rawEnv alg) (releasedISDMProcedure alg) α L := by
  rfl

@[simp, grind =]
theorem ldpBayesianCVaRReal_apply {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (μ : Measure M) (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T)
    (α : ℝ) (L : M × Transcript A Z T → ℝ) :
    ldpBayesianCVaRReal μ rawEnv alg α L =
      bayesianCVaRReal μ (releasedISDMEnv rawEnv alg) (releasedISDMProcedure alg) α L := by rfl

/-- On integrable losses under `ldpBayesianJointLaw μ rawEnv alg`, `ldpBayesianCVaR` coincides
with `(ldpBayesianCVaRReal μ rawEnv alg α L : EReal)`. -/
theorem ldpBayesianCVaR_eq_coe_ldpBayesianCVaRReal {M A Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    {μ : Measure M} [IsProbabilityMeasure μ]
    {rawEnv : RawObsEnv M A Y Z T} {alg : LDPProcedure A Y Z T}
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {L : M × Transcript A Z T → ℝ} (hL : Integrable L (ldpBayesianJointLaw μ rawEnv alg)) :
    ldpBayesianCVaR μ rawEnv alg α L = (ldpBayesianCVaRReal μ rawEnv alg α L : EReal) := by
  rw [ldpBayesianCVaR_apply, ldpBayesianCVaRReal_apply]
  exact bayesianCVaR_eq_coe_bayesianCVaRReal hα (by rwa [← ldpBayesianJointLaw_def])

/-- Optimal fixed-prior Bayesian CVaR value over all `ε`-sequentially locally differentially
private procedures. -/
noncomputable def optimalLDPBayesianCVaR {M A Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (ε : Fin T → ℝ) (μ : Measure M) (rawEnv : RawObsEnv M A Y Z T) (α : ℝ)
    (L : M × Transcript A Z T → ℝ) : EReal :=
  ⨅ alg : {a : LDPProcedure A Y Z T // IsSequentialLDP ε a},
    ldpBayesianCVaR μ rawEnv alg.1 α L

/-- Unapplied definitional equality for `optimalLDPBayesianCVaR`. -/
theorem optimalLDPBayesianCVaR_def {M A Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (ε : Fin T → ℝ) (μ : Measure M) (rawEnv : RawObsEnv M A Y Z T) (α : ℝ) :
    optimalLDPBayesianCVaR ε μ rawEnv α =
      fun L ↦ ⨅ alg : {a : LDPProcedure A Y Z T // IsSequentialLDP ε a},
        ldpBayesianCVaR μ rawEnv alg.1 α L := by rfl

@[simp, grind =]
theorem optimalLDPBayesianCVaR_apply {M A Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (ε : Fin T → ℝ) (μ : Measure M) (rawEnv : RawObsEnv M A Y Z T) (α : ℝ)
    (L : M × Transcript A Z T → ℝ) :
    optimalLDPBayesianCVaR ε μ rawEnv α L =
      ⨅ alg : {a : LDPProcedure A Y Z T // IsSequentialLDP ε a},
        ldpBayesianCVaR μ rawEnv alg.1 α L := by rfl

/-- Monotonicity of `optimalLDPBayesianCVaR` under pointwise loss domination `L₁ ≤ L₂`. -/
theorem optimalLDPBayesianCVaR_mono {M A Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    {ε : Fin T → ℝ} {μ : Measure M} {rawEnv : RawObsEnv M A Y Z T} {α : ℝ}
    {L₁ L₂ : M × Transcript A Z T → ℝ} (h : L₁ ≤ L₂) :
    optimalLDPBayesianCVaR ε μ rawEnv α L₁ ≤ optimalLDPBayesianCVaR ε μ rawEnv α L₂ := by
  rw [optimalLDPBayesianCVaR_apply, optimalLDPBayesianCVaR_apply]
  refine iInf_mono fun alg ↦ ?_
  rw [ldpBayesianCVaR_apply, ldpBayesianCVaR_apply, bayesianCVaR_apply, bayesianCVaR_apply]
  exact cvarEReal_mono h

/-- Lower-bounding `ldpBayesianCVaR μ rawEnv alg α L` uniformly over all `ε`-sequentially LDP
procedures `alg` lower-bounds `optimalLDPBayesianCVaR ε μ rawEnv α L`. -/
theorem le_optimalLDPBayesianCVaR {M A Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    {ε : Fin T → ℝ} {μ : Measure M} {rawEnv : RawObsEnv M A Y Z T} {α : ℝ}
    {L : M × Transcript A Z T → ℝ} {b : EReal}
    (hb : ∀ alg : LDPProcedure A Y Z T, IsSequentialLDP ε alg →
      b ≤ ldpBayesianCVaR μ rawEnv alg α L) :
    b ≤ optimalLDPBayesianCVaR ε μ rawEnv α L := by
  rw [optimalLDPBayesianCVaR_apply]
  exact le_iInf fun alg ↦ hb alg.1 alg.2

/-- Antitonicity of `optimalLDPBayesianCVaR` in the privacy budget schedule: relaxing privacy
(`∀ t, ε₁ t ≤ ε₂ t`) enlarges the feasible class and can only decrease the infimum risk. -/
theorem optimalLDPBayesianCVaR_anti_eps {M A Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    {ε₁ ε₂ : Fin T → ℝ} (hε : ∀ t, ε₁ t ≤ ε₂ t)
    (μ : Measure M) (rawEnv : RawObsEnv M A Y Z T) (α : ℝ)
    (L : M × Transcript A Z T → ℝ) :
    optimalLDPBayesianCVaR ε₂ μ rawEnv α L ≤ optimalLDPBayesianCVaR ε₁ μ rawEnv α L := by
  refine le_optimalLDPBayesianCVaR fun alg halg ↦ ?_
  rw [optimalLDPBayesianCVaR_apply]
  exact iInf_le _ (⟨alg, halg.mono hε⟩ : {a : LDPProcedure A Y Z T // IsSequentialLDP ε₂ a})

/-! ### 3. Conditional Contraction and Adaptive Transcript KL under LDP -/

/-- One-round total-variation distance `(1 / 2) * tvDist` between raw observation distributions of
two environments `rawEnv₁` (at `m₁`) and `rawEnv₂` (at `m₂`) given `(h, a)`. -/
noncomputable def rawObsTVTwoEnv {M₁ M₂ A Y Z : Type*} [MeasurableSpace M₁]
    [MeasurableSpace M₂] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv₁ : RawObsEnv M₁ A Y Z T) (rawEnv₂ : RawObsEnv M₂ A Y Z T)
    (m₁ : M₁) (m₂ : M₂) (t : Fin T) (h : History A Z t.1) (a : A) : ℝ :=
  tvDist (rawEnv₁.rawObsKernel t (m₁, (h, a))) (rawEnv₂.rawObsKernel t (m₂, (h, a))) / 2

/-- Unapplied definitional equality for `rawObsTVTwoEnv`. -/
theorem rawObsTVTwoEnv_def {M₁ M₂ A Y Z : Type*} [MeasurableSpace M₁]
    [MeasurableSpace M₂] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv₁ : RawObsEnv M₁ A Y Z T) (rawEnv₂ : RawObsEnv M₂ A Y Z T)
    (m₁ : M₁) (m₂ : M₂) (t : Fin T) :
    rawObsTVTwoEnv rawEnv₁ rawEnv₂ m₁ m₂ t = fun h a ↦
      tvDist (rawEnv₁.rawObsKernel t (m₁, (h, a))) (rawEnv₂.rawObsKernel t (m₂, (h, a))) / 2 := by
  rfl

@[simp, grind =]
theorem rawObsTVTwoEnv_apply {M₁ M₂ A Y Z : Type*} [MeasurableSpace M₁]
    [MeasurableSpace M₂] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv₁ : RawObsEnv M₁ A Y Z T) (rawEnv₂ : RawObsEnv M₂ A Y Z T)
    (m₁ : M₁) (m₂ : M₂) (t : Fin T) (h : History A Z t.1) (a : A) :
    rawObsTVTwoEnv rawEnv₁ rawEnv₂ m₁ m₂ t h a =
      tvDist (rawEnv₁.rawObsKernel t (m₁, (h, a))) (rawEnv₂.rawObsKernel t (m₂, (h, a))) / 2 := by
  rfl

/-- One-round total-variation distance `d_t(h, a)` between raw observation distributions under two
models `m, m' : M` within a single `RawObsEnv`. -/
noncomputable def rawObsTV {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (m m' : M) (t : Fin T) (h : History A Z t.1) (a : A) : ℝ :=
  rawObsTVTwoEnv rawEnv rawEnv m m' t h a

/-- Unapplied definitional equality for `rawObsTV`. -/
theorem rawObsTV_def {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (m m' : M) (t : Fin T) :
    rawObsTV rawEnv m m' t = rawObsTVTwoEnv rawEnv rawEnv m m' t := by rfl

/-- Compatibility between `rawObsTV` and `rawObsTVTwoEnv` on identical environments. -/
theorem rawObsTV_eq_rawObsTVTwoEnv {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (m m' : M) (t : Fin T) (h : History A Z t.1) (a : A) :
    rawObsTV rawEnv m m' t h a = rawObsTVTwoEnv rawEnv rawEnv m m' t h a := by rfl

@[simp, grind =]
theorem rawObsTV_apply {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (m m' : M) (t : Fin T) (h : History A Z t.1) (a : A) :
    rawObsTV rawEnv m m' t h a =
      tvDist (rawEnv.rawObsKernel t (m, (h, a))) (rawEnv.rawObsKernel t (m', (h, a))) / 2 := by
  rfl

/-- Nonnegativity of `rawObsTVTwoEnv`. -/
theorem rawObsTVTwoEnv_nonneg {M₁ M₂ A Y Z : Type*} [MeasurableSpace M₁]
    [MeasurableSpace M₂] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv₁ : RawObsEnv M₁ A Y Z T) (rawEnv₂ : RawObsEnv M₂ A Y Z T)
    (m₁ : M₁) (m₂ : M₂) (t : Fin T) (h : History A Z t.1) (a : A) :
    0 ≤ rawObsTVTwoEnv rawEnv₁ rawEnv₂ m₁ m₂ t h a := by
  rw [rawObsTVTwoEnv_apply]
  exact div_nonneg tvDist_nonneg (by norm_num)

/-- Upper bound `rawObsTVTwoEnv ≤ 1` between Markov raw observation kernels. -/
theorem rawObsTVTwoEnv_le_one {M₁ M₂ A Y Z : Type*} [MeasurableSpace M₁]
    [MeasurableSpace M₂] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv₁ : RawObsEnv M₁ A Y Z T) (rawEnv₂ : RawObsEnv M₂ A Y Z T)
    (m₁ : M₁) (m₂ : M₂) (t : Fin T) (h : History A Z t.1) (a : A) :
    rawObsTVTwoEnv rawEnv₁ rawEnv₂ m₁ m₂ t h a ≤ 1 := by
  rw [rawObsTVTwoEnv_apply]
  have hle := tvDist_le_add
    (μ := rawEnv₁.rawObsKernel t (m₁, (h, a))) (ν := rawEnv₂.rawObsKernel t (m₂, (h, a)))
  simp only [probReal_univ] at hle
  linarith

/-- Nonnegativity of `rawObsTV`. -/
theorem rawObsTV_nonneg {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (m m' : M) (t : Fin T) (h : History A Z t.1) (a : A) :
    0 ≤ rawObsTV rawEnv m m' t h a :=
  rawObsTVTwoEnv_nonneg rawEnv rawEnv m m' t h a

/-- Upper bound `rawObsTV ≤ 1`. -/
theorem rawObsTV_le_one {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (m m' : M) (t : Fin T) (h : History A Z t.1) (a : A) :
    rawObsTV rawEnv m m' t h a ≤ 1 :=
  rawObsTVTwoEnv_le_one rawEnv rawEnv m m' t h a

/-- Conditional one-round symmetrized KL (Jeffreys) contraction for two raw environments under an
`ε_t`-LDP channel at round `t`. -/
theorem jeffreysDiv_releasedObsKernel_two_env_le
    {M₁ M₂ A Y Z : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv₁ : RawObsEnv M₁ A Y Z T) (rawEnv₂ : RawObsEnv M₂ A Y Z T)
    (alg : LDPProcedure A Y Z T) {t : Fin T} {εt : ℝ} (hεt : 0 ≤ εt)
    (hW : IsChannelLDP εt (alg.channel t))
    (m₁ : M₁) (m₂ : M₂) (h : History A Z t.1) (a : A) :
    jeffreysDiv (releasedObsKernel rawEnv₁ alg t (m₁, (h, a)))
        (releasedObsKernel rawEnv₂ alg t (m₂, (h, a))) ≤
      ENNReal.ofReal (ldpContractionCoeff εt *
        rawObsTVTwoEnv rawEnv₁ rawEnv₂ m₁ m₂ t h a ^ 2) := by
  rw [releasedObsKernel_apply, releasedObsKernel_apply, rawObsTVTwoEnv_apply]
  exact jeffreysDiv_comp_le_ldpContractionCoeff hεt (hW.channelSlice h a)
    (rawEnv₁.rawObsKernel t (m₁, (h, a))) (rawEnv₂.rawObsKernel t (m₂, (h, a)))

/-- Conditional one-round symmetrized KL (Jeffreys) contraction for two models `m, m' : M` within a
single `RawObsEnv` under an `ε_t`-LDP channel at round `t`. -/
theorem jeffreysDiv_releasedObsKernel_le
    {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T)
    {t : Fin T} {εt : ℝ} (hεt : 0 ≤ εt) (hW : IsChannelLDP εt (alg.channel t))
    (m m' : M) (h : History A Z t.1) (a : A) :
    jeffreysDiv (releasedObsKernel rawEnv alg t (m, (h, a)))
        (releasedObsKernel rawEnv alg t (m', (h, a))) ≤
      ENNReal.ofReal (ldpContractionCoeff εt * rawObsTV rawEnv m m' t h a ^ 2) :=
  jeffreysDiv_releasedObsKernel_two_env_le rawEnv rawEnv alg hεt hW m m' h a

/-- Conditional one-round one-directional KL contraction for two raw environments under an
`ε_t`-LDP channel at round `t`. -/
theorem klDiv_releasedObsKernel_two_env_le
    {M₁ M₂ A Y Z : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv₁ : RawObsEnv M₁ A Y Z T) (rawEnv₂ : RawObsEnv M₂ A Y Z T)
    (alg : LDPProcedure A Y Z T) {t : Fin T} {εt : ℝ} (hεt : 0 ≤ εt)
    (hW : IsChannelLDP εt (alg.channel t))
    (m₁ : M₁) (m₂ : M₂) (h : History A Z t.1) (a : A) :
    klDiv (releasedObsKernel rawEnv₁ alg t (m₁, (h, a)))
        (releasedObsKernel rawEnv₂ alg t (m₂, (h, a))) ≤
      ENNReal.ofReal (ldpContractionCoeff εt *
        rawObsTVTwoEnv rawEnv₁ rawEnv₂ m₁ m₂ t h a ^ 2) := by
  rw [releasedObsKernel_apply, releasedObsKernel_apply, rawObsTVTwoEnv_apply]
  exact klDiv_comp_le_ldpContractionCoeff hεt (hW.channelSlice h a)
    (rawEnv₁.rawObsKernel t (m₁, (h, a))) (rawEnv₂.rawObsKernel t (m₂, (h, a)))

/-- Conditional one-round one-directional KL contraction for two models `m, m' : M` within a single
`RawObsEnv` under an `ε_t`-LDP channel at round `t`. -/
theorem klDiv_releasedObsKernel_le
    {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    (rawEnv : RawObsEnv M A Y Z T) (alg : LDPProcedure A Y Z T)
    {t : Fin T} {εt : ℝ} (hεt : 0 ≤ εt) (hW : IsChannelLDP εt (alg.channel t))
    (m m' : M) (h : History A Z t.1) (a : A) :
    klDiv (releasedObsKernel rawEnv alg t (m, (h, a)))
        (releasedObsKernel rawEnv alg t (m', (h, a))) ≤
      ENNReal.ofReal (ldpContractionCoeff εt * rawObsTV rawEnv m m' t h a ^ 2) :=
  klDiv_releasedObsKernel_two_env_le rawEnv rawEnv alg hεt hW m m' h a

/-- Measurability of the round-`t` raw total-variation distance along a released transcript when
`Y` is countably generated. -/
theorem measurable_rawObsTVTwoEnv_transcript
    {M₁ M₂ A Y Z : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Y] {T : ℕ}
    (rawEnv₁ : RawObsEnv M₁ A Y Z T) (rawEnv₂ : RawObsEnv M₂ A Y Z T)
    (m₁ : M₁) (m₂ : M₂) (t : Fin T) :
    Measurable fun H : Transcript A Z T ↦
      rawObsTVTwoEnv rawEnv₁ rawEnv₂ m₁ m₂ t (historyPrefix t.isLt.le H) (H t).1 := by
  let κ₁ : Kernel (Transcript A Z T) Y :=
    (rawEnv₁.rawObsKernel t).comap
      (fun H ↦ (m₁, (historyPrefix t.isLt.le H, (H t).1)))
      (measurable_const.prodMk
        ((measurable_historyPrefix t.isLt.le).prodMk
          (measurable_fst.comp (measurable_pi_apply t))))
  let κ₂ : Kernel (Transcript A Z T) Y :=
    (rawEnv₂.rawObsKernel t).comap
      (fun H ↦ (m₂, (historyPrefix t.isLt.le H, (H t).1)))
      (measurable_const.prodMk
        ((measurable_historyPrefix t.isLt.le).prodMk
          (measurable_fst.comp (measurable_pi_apply t))))
  have htv : Measurable fun H : Transcript A Z T ↦ tvDist (κ₁ H) (κ₂ H) :=
    InformationTheory.measurable_tvDist_kernel κ₁ κ₂
  simpa [rawObsTVTwoEnv_apply, κ₁, κ₂, Kernel.comap_apply] using htv.div_const (2 : ℝ)

/-- Measurability of the cumulative contracted squared total-variation sum along a released
transcript when `Y` is countably generated. -/
theorem measurable_sum_ldpContractionCoeff_mul_rawObsTVTwoEnv_sq
    {M₁ M₂ A Y Z : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Y] {T : ℕ}
    (ε : Fin T → ℝ) (rawEnv₁ : RawObsEnv M₁ A Y Z T) (rawEnv₂ : RawObsEnv M₂ A Y Z T)
    (m₁ : M₁) (m₂ : M₂) :
    Measurable fun H : Transcript A Z T ↦
      ∑ t : Fin T,
        ldpContractionCoeff (ε t) *
          rawObsTVTwoEnv rawEnv₁ rawEnv₂ m₁ m₂ t (historyPrefix t.isLt.le H) (H t).1 ^ 2 := by
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  exact ((measurable_rawObsTVTwoEnv_transcript rawEnv₁ rawEnv₂ m₁ m₂ t).pow_const 2).const_mul _

private lemma integrable_ldpContractionCoeff_mul_rawObsTVTwoEnv_sq_single
    {M₁ M₂ A Y Z : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Y] {T : ℕ}
    (ε : Fin T → ℝ) (rawEnv₁ : RawObsEnv M₁ A Y Z T) (rawEnv₂ : RawObsEnv M₂ A Y Z T)
    (m₁ : M₁) (m₂ : M₂) (P : Measure (Transcript A Z T)) [IsFiniteMeasure P] (t : Fin T) :
    Integrable
      (fun H : Transcript A Z T ↦
        ldpContractionCoeff (ε t) *
          rawObsTVTwoEnv rawEnv₁ rawEnv₂ m₁ m₂ t (historyPrefix t.isLt.le H) (H t).1 ^ 2) P := by
  refine integrable_of_nonneg_of_le (L_max := ldpContractionCoeff (ε t))
    (((measurable_rawObsTVTwoEnv_transcript rawEnv₁ rawEnv₂ m₁ m₂ t).pow_const 2).const_mul
      (ldpContractionCoeff (ε t))).aemeasurable
    (Filter.Eventually.of_forall fun H ↦ ⟨?_, ?_⟩)
  · exact mul_nonneg (ldpContractionCoeff_nonneg (ε t)) (sq_nonneg _)
  · have hd0 := rawObsTVTwoEnv_nonneg rawEnv₁ rawEnv₂ m₁ m₂ t (historyPrefix t.isLt.le H) (H t).1
    have hd1 := rawObsTVTwoEnv_le_one rawEnv₁ rawEnv₂ m₁ m₂ t (historyPrefix t.isLt.le H) (H t).1
    have hsq : rawObsTVTwoEnv rawEnv₁ rawEnv₂ m₁ m₂ t (historyPrefix t.isLt.le H) (H t).1 ^ 2 ≤ 1 :=
      by nlinarith
    simpa using mul_le_mul_of_nonneg_left hsq (ldpContractionCoeff_nonneg (ε t))

private lemma integrable_finset_sum_fun_aux {ι Ω : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun_aux {ι Ω : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun_aux s hs), ih hs, Finset.sum_insert ha]

/-- Bochner integrability of the cumulative contracted squared total-variation sum under any finite
measure on `Transcript A Z T`. -/
theorem integrable_sum_ldpContractionCoeff_mul_rawObsTVTwoEnv_sq
    {M₁ M₂ A Y Z : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Y] {T : ℕ}
    (ε : Fin T → ℝ) (rawEnv₁ : RawObsEnv M₁ A Y Z T) (rawEnv₂ : RawObsEnv M₂ A Y Z T)
    (m₁ : M₁) (m₂ : M₂) (P : Measure (Transcript A Z T)) [IsFiniteMeasure P] :
    Integrable
      (fun H : Transcript A Z T ↦
        ∑ t : Fin T,
          ldpContractionCoeff (ε t) *
            rawObsTVTwoEnv rawEnv₁ rawEnv₂ m₁ m₂ t (historyPrefix t.isLt.le H) (H t).1 ^ 2) P :=
  integrable_finset_sum_fun_aux Finset.univ fun t _ ↦
    integrable_ldpContractionCoeff_mul_rawObsTVTwoEnv_sq_single ε rawEnv₁ rawEnv₂ m₁ m₂ P t

/-- Single-environment measurability of `H ↦ ∑ t, κ(ε_t) d_t(H_{t-1}, A_t)^2`. -/
theorem measurable_sum_ldpContractionCoeff_mul_rawObsTV_sq
    {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Y] {T : ℕ}
    (ε : Fin T → ℝ) (rawEnv : RawObsEnv M A Y Z T) (m m' : M) :
    Measurable fun H : Transcript A Z T ↦
      ∑ t : Fin T,
        ldpContractionCoeff (ε t) *
          rawObsTV rawEnv m m' t (historyPrefix t.isLt.le H) (H t).1 ^ 2 :=
  measurable_sum_ldpContractionCoeff_mul_rawObsTVTwoEnv_sq ε rawEnv rawEnv m m'

/-- Single-environment Bochner integrability of `H ↦ ∑ t, κ(ε_t) d_t(H_{t-1}, A_t)^2` under any
finite measure on `Transcript A Z T`. -/
theorem integrable_sum_ldpContractionCoeff_mul_rawObsTV_sq
    {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Y] {T : ℕ}
    (ε : Fin T → ℝ) (rawEnv : RawObsEnv M A Y Z T) (m m' : M)
    (P : Measure (Transcript A Z T)) [IsFiniteMeasure P] :
    Integrable
      (fun H : Transcript A Z T ↦
        ∑ t : Fin T,
          ldpContractionCoeff (ε t) *
            rawObsTV rawEnv m m' t (historyPrefix t.isLt.le H) (H t).1 ^ 2) P :=
  integrable_sum_ldpContractionCoeff_mul_rawObsTVTwoEnv_sq ε rawEnv rawEnv m m' P

/-- Adaptive released-transcript KL contraction for two raw environments `rawEnv₁` (at `m₁`) and
`rawEnv₂` (at `m₂`) interacting with the same `ε`-sequentially LDP procedure `alg`. -/
theorem klDiv_ldpTranscriptLaw_two_env_le
    {M₁ M₂ A Y Z : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] {T : ℕ}
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t)
    (rawEnv₁ : RawObsEnv M₁ A Y Z T) (rawEnv₂ : RawObsEnv M₂ A Y Z T)
    {alg : LDPProcedure A Y Z T} (halg : IsSequentialLDP ε alg)
    (m₁ : M₁) (m₂ : M₂) :
    klDiv (ldpTranscriptLaw rawEnv₁ alg m₁) (ldpTranscriptLaw rawEnv₂ alg m₂) ≤
      ENNReal.ofReal
        (∫ H, (∑ t : Fin T,
          ldpContractionCoeff (ε t) *
            rawObsTVTwoEnv rawEnv₁ rawEnv₂ m₁ m₂ t (historyPrefix t.isLt.le H) (H t).1 ^ 2)
          ∂(ldpTranscriptLaw rawEnv₁ alg m₁)) := by
  let P := ldpTranscriptLaw rawEnv₁ alg m₁
  let f : Fin T → Transcript A Z T → ℝ := fun t H ↦
    ldpContractionCoeff (ε t) *
      rawObsTVTwoEnv rawEnv₁ rawEnv₂ m₁ m₂ t (historyPrefix t.isLt.le H) (H t).1 ^ 2
  have hf_int : ∀ t : Fin T, Integrable (f t) P := fun t ↦
    integrable_ldpContractionCoeff_mul_rawObsTVTwoEnv_sq_single ε rawEnv₁ rawEnv₂ m₁ m₂ P t
  have hf_nn : ∀ (t : Fin T) (H : Transcript A Z T), 0 ≤ f t H := fun t H ↦
    mul_nonneg (ldpContractionCoeff_nonneg (ε t)) (sq_nonneg _)
  have hchain :
      klDiv (ldpTranscriptLaw rawEnv₁ alg m₁) (ldpTranscriptLaw rawEnv₂ alg m₂) =
        ∑ t : Fin T,
          ∫⁻ H, klDiv
            (releasedObsKernel rawEnv₁ alg t (m₁, (historyPrefix t.isLt.le H, (H t).1)))
            (releasedObsKernel rawEnv₂ alg t (m₂, (historyPrefix t.isLt.le H, (H t).1)))
          ∂P := by
    change klDiv (transcriptLaw (releasedISDMEnv rawEnv₁ alg) (releasedISDMProcedure alg) m₁)
        (transcriptLaw (releasedISDMEnv rawEnv₂ alg) (releasedISDMProcedure alg) m₂) = _
    rw [klDiv_transcriptLaw_two_env_eq_sum]
    rfl
  rw [hchain]
  calc
    (∑ t : Fin T,
        ∫⁻ H, klDiv
          (releasedObsKernel rawEnv₁ alg t (m₁, (historyPrefix t.isLt.le H, (H t).1)))
          (releasedObsKernel rawEnv₂ alg t (m₂, (historyPrefix t.isLt.le H, (H t).1))) ∂P) ≤
        ∑ t : Fin T, ∫⁻ H, ENNReal.ofReal (f t H) ∂P := by
      refine Finset.sum_le_sum fun t _ ↦ lintegral_mono fun H ↦ ?_
      exact klDiv_releasedObsKernel_two_env_le rawEnv₁ rawEnv₂ alg (hε t) (halg.channel t)
        m₁ m₂ (historyPrefix t.isLt.le H) (H t).1
    _ = ∑ t : Fin T, ENNReal.ofReal (∫ H, f t H ∂P) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      exact (ofReal_integral_eq_lintegral_ofReal (hf_int t)
        (Filter.Eventually.of_forall (hf_nn t))).symm
    _ = ENNReal.ofReal (∑ t : Fin T, ∫ H, f t H ∂P) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro t _
      exact integral_nonneg (hf_nn t)
    _ = ENNReal.ofReal (∫ H, (∑ t : Fin T, f t H) ∂P) := by
      rw [← integral_finset_sum_fun_aux Finset.univ fun t _ ↦ hf_int t]

/-- Finiteness of the released-transcript KL divergence across two raw environments under
`IsSequentialLDP`. -/
theorem klDiv_ldpTranscriptLaw_two_env_ne_top
    {M₁ M₂ A Y Z : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] {T : ℕ}
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t)
    (rawEnv₁ : RawObsEnv M₁ A Y Z T) (rawEnv₂ : RawObsEnv M₂ A Y Z T)
    {alg : LDPProcedure A Y Z T} (halg : IsSequentialLDP ε alg)
    (m₁ : M₁) (m₂ : M₂) :
    klDiv (ldpTranscriptLaw rawEnv₁ alg m₁) (ldpTranscriptLaw rawEnv₂ alg m₂) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (klDiv_ldpTranscriptLaw_two_env_le hε rawEnv₁ rawEnv₂ halg m₁ m₂)

/-- Real-valued adaptive released-transcript KL contraction for two raw environments under
`IsSequentialLDP`. -/
theorem toReal_klDiv_ldpTranscriptLaw_two_env_le
    {M₁ M₂ A Y Z : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] {T : ℕ}
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t)
    (rawEnv₁ : RawObsEnv M₁ A Y Z T) (rawEnv₂ : RawObsEnv M₂ A Y Z T)
    {alg : LDPProcedure A Y Z T} (halg : IsSequentialLDP ε alg)
    (m₁ : M₁) (m₂ : M₂) :
    (klDiv (ldpTranscriptLaw rawEnv₁ alg m₁) (ldpTranscriptLaw rawEnv₂ alg m₂)).toReal ≤
      ∫ H, (∑ t : Fin T,
        ldpContractionCoeff (ε t) *
          rawObsTVTwoEnv rawEnv₁ rawEnv₂ m₁ m₂ t (historyPrefix t.isLt.le H) (H t).1 ^ 2)
        ∂(ldpTranscriptLaw rawEnv₁ alg m₁) := by
  have hnn : 0 ≤ ∫ H, (∑ t : Fin T,
      ldpContractionCoeff (ε t) *
        rawObsTVTwoEnv rawEnv₁ rawEnv₂ m₁ m₂ t (historyPrefix t.isLt.le H) (H t).1 ^ 2)
      ∂(ldpTranscriptLaw rawEnv₁ alg m₁) :=
    integral_nonneg fun H ↦ Finset.sum_nonneg fun t _ ↦
      mul_nonneg (ldpContractionCoeff_nonneg (ε t)) (sq_nonneg _)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (klDiv_ldpTranscriptLaw_two_env_le hε rawEnv₁ rawEnv₂ halg m₁ m₂)
  rwa [ENNReal.toReal_ofReal hnn] at h

/-- Adaptive released-transcript KL divergence bound under sequential local differential privacy:
for two models `m, m' : M` and any `ε`-sequentially LDP procedure `alg` (`∀ t, 0 ≤ ε t`),
`klDiv ℙ_{LDP}^{m, alg} ℙ_{LDP}^{m', alg} ≤ ofReal (𝔼[∑_t κ(ε_t) d_t(H_{t-1}, A_t)^2])`. -/
theorem klDiv_ldpTranscriptLaw_le
    {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] {T : ℕ}
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t)
    (rawEnv : RawObsEnv M A Y Z T)
    {alg : LDPProcedure A Y Z T} (halg : IsSequentialLDP ε alg)
    (m m' : M) :
    klDiv (ldpTranscriptLaw rawEnv alg m) (ldpTranscriptLaw rawEnv alg m') ≤
      ENNReal.ofReal
        (∫ H, (∑ t : Fin T,
          ldpContractionCoeff (ε t) *
            rawObsTV rawEnv m m' t (historyPrefix t.isLt.le H) (H t).1 ^ 2)
          ∂(ldpTranscriptLaw rawEnv alg m)) :=
  klDiv_ldpTranscriptLaw_two_env_le hε rawEnv rawEnv halg m m'

/-- Finiteness of the released-transcript KL divergence between any two models `m, m' : M` under
`IsSequentialLDP`. -/
theorem klDiv_ldpTranscriptLaw_ne_top
    {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] {T : ℕ}
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t)
    (rawEnv : RawObsEnv M A Y Z T)
    {alg : LDPProcedure A Y Z T} (halg : IsSequentialLDP ε alg)
    (m m' : M) :
    klDiv (ldpTranscriptLaw rawEnv alg m) (ldpTranscriptLaw rawEnv alg m') ≠ ⊤ :=
  klDiv_ldpTranscriptLaw_two_env_ne_top hε rawEnv rawEnv halg m m'

/-- Real-valued form of the adaptive released-transcript KL divergence bound under sequential local
differential privacy. -/
theorem toReal_klDiv_ldpTranscriptLaw_le
    {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] {T : ℕ}
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t)
    (rawEnv : RawObsEnv M A Y Z T)
    {alg : LDPProcedure A Y Z T} (halg : IsSequentialLDP ε alg)
    (m m' : M) :
    (klDiv (ldpTranscriptLaw rawEnv alg m) (ldpTranscriptLaw rawEnv alg m')).toReal ≤
      ∫ H, (∑ t : Fin T,
        ldpContractionCoeff (ε t) *
          rawObsTV rawEnv m m' t (historyPrefix t.isLt.le H) (H t).1 ^ 2)
        ∂(ldpTranscriptLaw rawEnv alg m) :=
  toReal_klDiv_ldpTranscriptLaw_two_env_le hε rawEnv rawEnv halg m m'

/-- Universal model-independent transcript KL upper bound `∑ t, κ(ε_t)` following from
`rawObsTV ≤ 1`. -/
theorem klDiv_ldpTranscriptLaw_le_sum_ldpContractionCoeff
    {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] {T : ℕ}
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t)
    (rawEnv : RawObsEnv M A Y Z T)
    {alg : LDPProcedure A Y Z T} (halg : IsSequentialLDP ε alg)
    (m m' : M) :
    klDiv (ldpTranscriptLaw rawEnv alg m) (ldpTranscriptLaw rawEnv alg m') ≤
      ENNReal.ofReal (∑ t : Fin T, ldpContractionCoeff (ε t)) := by
  refine (klDiv_ldpTranscriptLaw_le hε rawEnv halg m m').trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    (∫ H, (∑ t : Fin T,
        ldpContractionCoeff (ε t) *
          rawObsTV rawEnv m m' t (historyPrefix t.isLt.le H) (H t).1 ^ 2)
        ∂(ldpTranscriptLaw rawEnv alg m)) ≤
        ∫ _, (∑ t : Fin T, ldpContractionCoeff (ε t)) ∂(ldpTranscriptLaw rawEnv alg m) := by
      refine integral_mono
        (integrable_sum_ldpContractionCoeff_mul_rawObsTV_sq ε rawEnv m m' _)
        (integrable_const _) fun H ↦ Finset.sum_le_sum fun t _ ↦ ?_
      have hd0 := rawObsTV_nonneg rawEnv m m' t (historyPrefix t.isLt.le H) (H t).1
      have hd1 := rawObsTV_le_one rawEnv m m' t (historyPrefix t.isLt.le H) (H t).1
      have hsq : rawObsTV rawEnv m m' t (historyPrefix t.isLt.le H) (H t).1 ^ 2 ≤ 1 := by nlinarith
      simpa using mul_le_mul_of_nonneg_left hsq (ldpContractionCoeff_nonneg (ε t))
    _ = ∑ t : Fin T, ldpContractionCoeff (ε t) := by simp

/-- High-privacy cumulative contraction bound: when `0 ≤ ε t ≤ 1` for every round `t : Fin T`,
`∑ t, ldpContractionCoeff (ε t) ≤ 16 * ∑ t, ε t ^ 2`. -/
theorem sum_ldpContractionCoeff_le_sixteen_mul_sum_sq {T : ℕ} {ε : Fin T → ℝ}
    (hε : ∀ t, 0 ≤ ε t ∧ ε t ≤ 1) :
    ∑ t : Fin T, ldpContractionCoeff (ε t) ≤ 16 * ∑ t : Fin T, ε t ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦ ldpContractionCoeff_le_sixteen_mul_sq (hε t).1 (hε t).2

/-- Exact zero-privacy transcript collapse across two environments: when `ε t = 0` at every round,
every `ε`-sequentially LDP procedure produces the exact same released transcript distribution
regardless of the underlying raw observation environments or models. -/
theorem ldpTranscriptLaw_two_env_eq_of_eps_zero
    {M₁ M₂ A Y Z : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    {ε : Fin T → ℝ} (hε : ∀ t, ε t = 0)
    (rawEnv₁ : RawObsEnv M₁ A Y Z T) (rawEnv₂ : RawObsEnv M₂ A Y Z T)
    {alg : LDPProcedure A Y Z T} (halg : IsSequentialLDP ε alg)
    (m₁ : M₁) (m₂ : M₂) :
    ldpTranscriptLaw rawEnv₁ alg m₁ = ldpTranscriptLaw rawEnv₂ alg m₂ := by
  rw [ldpTranscriptLaw_apply, ldpTranscriptLaw_apply]
  refine transcriptLaw_eq_of_obsKernel_eq _ _ (releasedISDMProcedure alg) m₁ m₂ fun t h a ↦ ?_
  rw [releasedISDMEnv_obsKernel, releasedISDMEnv_obsKernel,
    releasedObsKernel_apply, releasedObsKernel_apply]
  have h0 : IsLocalDPKernel 0 (channelSlice (alg.channel t) h a) :=
    hε t ▸ (halg.channel t).channelSlice h a
  exact h0.comp_eq_of_zero
    (rawEnv₁.rawObsKernel t (m₁, (h, a))) (rawEnv₂.rawObsKernel t (m₂, (h, a)))

/-- Single-environment zero-privacy transcript collapse: when `ε t = 0` at every round,
`ldpTranscriptLaw rawEnv alg m = ldpTranscriptLaw rawEnv alg m'` for all models `m, m' : M`. -/
theorem ldpTranscriptLaw_eq_of_eps_zero
    {M A Y Z : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    {ε : Fin T → ℝ} (hε : ∀ t, ε t = 0)
    (rawEnv : RawObsEnv M A Y Z T)
    {alg : LDPProcedure A Y Z T} (halg : IsSequentialLDP ε alg)
    (m m' : M) :
    ldpTranscriptLaw rawEnv alg m = ldpTranscriptLaw rawEnv alg m' :=
  ldpTranscriptLaw_two_env_eq_of_eps_zero hε rawEnv rawEnv halg m m'

/-- Zero-privacy KL vanishing: when `ε t = 0` at every round and `alg` is `ε`-sequentially LDP,
the released-transcript KL divergence between any two environments and models vanishes. -/
theorem klDiv_ldpTranscriptLaw_eq_zero_of_eps_zero
    {M₁ M₂ A Y Z : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {T : ℕ}
    {ε : Fin T → ℝ} (hε : ∀ t, ε t = 0)
    (rawEnv₁ : RawObsEnv M₁ A Y Z T) (rawEnv₂ : RawObsEnv M₂ A Y Z T)
    {alg : LDPProcedure A Y Z T} (halg : IsSequentialLDP ε alg)
    (m₁ : M₁) (m₂ : M₂) :
    klDiv (ldpTranscriptLaw rawEnv₁ alg m₁) (ldpTranscriptLaw rawEnv₂ alg m₂) = 0 := by
  rw [ldpTranscriptLaw_two_env_eq_of_eps_zero hε rawEnv₁ rawEnv₂ halg m₁ m₂, klDiv_self]

end Papers.arxiv_2610_28153
