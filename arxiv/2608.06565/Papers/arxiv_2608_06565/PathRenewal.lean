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

public import Papers.arxiv_2608_06565.Model

import PaperLib.Probability.BrownianMotion.AzemaYor.StoppingLaw
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Canonical Path-Space Factorization for `RandomEnvModel`

This module constructs the canonical product space `PathSpace E = C(ℝ≥0, ℝ) × SeqSpace E` with
product law `pathSpaceMeasure env = canonicalWienerMeasure × stepSeqMeasure env`, proves the law
identity `m.P.map (jointMap m) = pathSpaceMeasure m.env`, establishes joint Borel measurability of
`stepRec`, and gives the countable rationality characterization `continuous_pos_lt_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06565

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### 1. Canonical Path-Space Law and Joint Factorization -/

/-- Sequence space of inter-event waiting times and marks across all event steps `n : ℕ`. -/
abbrev SeqSpace (E : Type*) := ℕ → (E → ℝ) × (E → Sum E ℝ)

/-- Canonical path space combining a continuous Brownian trajectory with an event sequence. -/
abbrev PathSpace (E : Type*) := C(ℝ≥0, ℝ) × SeqSpace E

/-- Waiting-time projection `ℕ → E → ℝ` from a `SeqSpace E` element. -/
def waitsOf {E : Type*} (s : SeqSpace E) : ℕ → E → ℝ := fun k j ↦ (s k).1 j

/-- Definitional equation for `waitsOf`. -/
theorem waitsOf_def {E : Type*} (s : SeqSpace E) :
    waitsOf s = fun k j ↦ (s k).1 j := by rfl

@[simp]
theorem waitsOf_apply {E : Type*} (s : SeqSpace E) (k : ℕ) (j : E) :
    waitsOf s k j = (s k).1 j := by rfl

/-- Event-mark projection `ℕ → E → Sum E ℝ` from a `SeqSpace E` element. -/
def marksOf {E : Type*} (s : SeqSpace E) : ℕ → E → Sum E ℝ := fun k j ↦ (s k).2 j

/-- Definitional equation for `marksOf`. -/
theorem marksOf_def {E : Type*} (s : SeqSpace E) :
    marksOf s = fun k j ↦ (s k).2 j := by rfl

@[simp]
theorem marksOf_apply {E : Type*} (s : SeqSpace E) (k : ℕ) (j : E) :
    marksOf s k j = (s k).2 j := by rfl

section PathSpaceMeasures

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]

/-- Infinite product law `stepSeqMeasure env` of i.i.d. `(stepWait n, stepMark n)` blocks. -/
def stepSeqMeasure (env : RegimeEnv E) : Measure (SeqSpace E) :=
  Measure.infinitePi fun _ ↦ stepLaw env

/-- Definitional equation for `stepSeqMeasure`. -/
theorem stepSeqMeasure_def (env : RegimeEnv E) :
    stepSeqMeasure env = Measure.infinitePi fun _ ↦ stepLaw env := by rfl

/-- Canonical product law `canonicalWienerMeasure.prod (stepSeqMeasure env)` on `PathSpace E`. -/
def pathSpaceMeasure (env : RegimeEnv E) : Measure (PathSpace E) :=
  canonicalWienerMeasure.prod (stepSeqMeasure env)

/-- Definitional equation for `pathSpaceMeasure`. -/
theorem pathSpaceMeasure_def (env : RegimeEnv E) :
    pathSpaceMeasure env = canonicalWienerMeasure.prod (stepSeqMeasure env) := by rfl

/-- `stepSeqMeasure env` is a probability measure. -/
theorem isProbabilityMeasure_stepSeqMeasure (env : RegimeEnv E) :
    IsProbabilityMeasure (stepSeqMeasure env) := by
  have := isProbabilityMeasure_stepLaw env; rw [stepSeqMeasure_def]; infer_instance

/-- `pathSpaceMeasure env` is a probability measure. -/
theorem isProbabilityMeasure_pathSpaceMeasure (env : RegimeEnv E) :
    IsProbabilityMeasure (pathSpaceMeasure env) := by
  have := isProbabilityMeasure_stepSeqMeasure env; rw [pathSpaceMeasure_def]; infer_instance

section ModelFactorization

variable [MeasurableSingletonClass E] [MeasurableSpace Ω]

/-- Map extracting the sequence `(stepWait k, stepMark k)_{k ∈ ℕ}` from `m : RandomEnvModel E Ω`. -/
def stepSeq (m : RandomEnvModel E Ω) (ω : Ω) : SeqSpace E :=
  fun k ↦ (fun j ↦ m.stepWait k j ω, fun j ↦ m.stepMark k j ω)

/-- Definitional equation for `stepSeq`. -/
theorem stepSeq_def (m : RandomEnvModel E Ω) (ω : Ω) :
    stepSeq m ω = fun k ↦ (fun j ↦ m.stepWait k j ω, fun j ↦ m.stepMark k j ω) := by rfl

/-- Joint map from `Ω` into canonical `PathSpace E` pairing Brownian path and event sequence. -/
def jointMap (m : RandomEnvModel E Ω) (ω : Ω) : PathSpace E :=
  (continuousPath m.W_cont ω, stepSeq m ω)

/-- Definitional equation for `jointMap`. -/
theorem jointMap_def (m : RandomEnvModel E Ω) (ω : Ω) :
    jointMap m ω = (continuousPath m.W_cont ω, stepSeq m ω) := by rfl

/-- Measurability of `stepSeq m`. -/
theorem measurable_stepSeq (m : RandomEnvModel E Ω) : Measurable (stepSeq m) :=
  measurable_pi_iff.mpr fun k ↦ (measurable_pi_iff.mpr fun j ↦ m.measurable_stepWait k j).prodMk
    (measurable_pi_iff.mpr fun j ↦ m.measurable_stepMark k j)

/-- Pushforward of `m.P` under `continuousPath m.W_cont` equals `canonicalWienerMeasure`. -/
theorem map_continuousPath_eq_canonicalWienerMeasure (m : RandomEnvModel E Ω) :
    m.P.map (continuousPath m.W_cont) = canonicalWienerMeasure := by
  have : IsProbabilityMeasure m.P := m.isProb
  have hW_meas : ∀ t, Measurable (m.W t) := fun t ↦ (m.hW.adapted t).mono (m.ℱ.le t) le_rfl
  have hm := measurable_continuousPath hW_meas m.W_cont
  have : IsProbabilityMeasure (m.P.map (continuousPath m.W_cont)) :=
    ⟨by rw [Measure.map_apply hm .univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ ?_
  have heval : ContinuousMap.evalFinset I = fun γ : C(ℝ≥0, ℝ) ↦ I.restrict (γ ·) :=
    funext (ContinuousMap.evalFinset_def I)
  have hcomp : ContinuousMap.evalFinset I ∘ continuousPath m.W_cont =
      fun ω ↦ I.restrict (fun x ↦ m.W x ω) := by
    ext ω t; simp [heval]
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset I) hm, hcomp, heval]
  exact ((m.hW.toIsPreBrownianReal.hasLaw I).map_eq).trans
    (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw I).map_eq.symm

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  [MeasurableSpace Ω] in
private lemma comap_continuousPath_le {W : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (W · ω)) :
    MeasurableSpace.comap (continuousPath hcont) (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) ≤
      MeasurableSpace.comap (fun ω t ↦ W t ω) MeasurableSpace.pi := by
  let mW : MeasurableSpace Ω :=
    (MeasurableSpace.pi : MeasurableSpace (ℝ≥0 → ℝ)).comap (fun ω t ↦ W t ω)
  refine (@measurable_iff_comap_le Ω C(ℝ≥0, ℝ) mW inferInstance (continuousPath hcont)).mp ?_
  exact @measurable_continuousPath Ω mW W
    (fun t ↦ (measurable_pi_apply t).comp
      (@comap_measurable Ω (ℝ≥0 → ℝ) MeasurableSpace.pi (fun ω t ↦ W t ω)))
    hcont

/-- Pushforward of `m.P` under `jointMap m` equals `pathSpaceMeasure m.env`. -/
theorem map_jointMap_eq_pathSpaceMeasure (m : RandomEnvModel E Ω) :
    m.P.map (jointMap m) = pathSpaceMeasure m.env := by
  have : IsProbabilityMeasure m.P := m.isProb
  have hW_meas : ∀ t, Measurable (m.W t) := fun t ↦ (m.hW.adapted t).mono (m.ℱ.le t) le_rfl
  have hind : IndepFun (continuousPath m.W_cont) (stepSeq m) m.P :=
    indep_of_indep_of_le m.indepFun_W_step (comap_continuousPath_le m.W_cont) le_rfl
  have hseq : m.P.map (stepSeq m) = stepSeqMeasure m.env :=
    (m.iIndepFun_step.hasLaw_infinitePi m.hasLaw_step
      (measurable_stepSeq m).aemeasurable).map_eq
  have hjm : jointMap m = fun ω ↦ (continuousPath m.W_cont ω, stepSeq m ω) := by
    ext ω <;> rfl
  rw [hjm, (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_continuousPath hW_meas m.W_cont).aemeasurable
    (measurable_stepSeq m).aemeasurable).mp hind,
    map_continuousPath_eq_canonicalWienerMeasure m, hseq, pathSpaceMeasure_def]

end ModelFactorization

/-! ### 2. Joint Borel Measurability of Pathwise Step Recursion -/

omit [Fintype E] [DecidableEq E] in
private lemma measurable_by_regime {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable E] [MeasurableSingletonClass E]
    (f : E → α → β) (hf : ∀ j, Measurable (f j)) {g : α → E} (hg : Measurable g) :
    Measurable (fun a ↦ f (g a) a) := by
  intro S hS
  have hpre : (fun a ↦ f (g a) a) ⁻¹' S = ⋃ j : E, ({a | g a = j} ∩ (f j ⁻¹' S)) := by
    ext a; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨g a, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
  rw [hpre]; exact MeasurableSet.iUnion fun j ↦ (hg (measurableSet_singleton j)).inter (hf j hS)

private lemma measurable_shiftedDiffusion (a c σ : ℝ) :
    Measurable (fun q : ℝ × ℝ≥0 × C(ℝ≥0, ℝ) × ℝ≥0 ↦
      affineDiffusionPath a c σ q.1 (shiftW q.2.1 q.2.2.1) q.2.2.2) := by
  have hev_cont : Continuous (fun p : (ℝ × ℝ≥0 × C(ℝ≥0, ℝ) × ℝ≥0) × ℝ ↦
      p.1.2.2.1 (p.1.2.1 + p.2.toNNReal) - p.1.2.2.1 p.1.2.1) := by fun_prop
  have hH_meas : Measurable (Function.uncurry fun (q : ℝ × ℝ≥0 × C(ℝ≥0, ℝ) × ℝ≥0) (s : ℝ) ↦
      (affineExpFactorPath a σ (shiftW q.2.1 q.2.2.1) s.toNNReal)⁻¹) := by
    simp only [affineExpFactorPath_apply, shiftW_apply]
    refine Continuous.measurable (Continuous.inv₀ (Real.continuous_exp.comp ?_)
      fun _ ↦ (Real.exp_pos _).ne')
    exact (continuous_const.mul (NNReal.continuous_coe.comp
      (continuous_real_toNNReal.comp continuous_snd))).add (continuous_const.mul hev_cont)
  have hexp : Measurable (fun q : ℝ × ℝ≥0 × C(ℝ≥0, ℝ) × ℝ≥0 ↦
      affineExpFactorPath a σ (shiftW q.2.1 q.2.2.1) q.2.2.2) :=
    Continuous.measurable (by simp only [affineExpFactorPath_apply, shiftW_apply]; fun_prop)
  simp_rw [affineDiffusionPath_apply]
  exact hexp.mul (measurable_fst.add (measurable_const.mul
    (measurable_intervalIntegral_zero (NNReal.continuous_coe.measurable.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      (fun _ ↦ NNReal.coe_nonneg _) hH_meas)))

private def stepAt (env : RegimeEnv E) (j : E)
    (q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) × ℝ × Sum E ℝ) : E × ℝ≥0 × ℝ × ℝ :=
  let τ := q.1.1; let e := q.1.2.1; let u := q.1.2.2
  let w := q.2.1; let δ := q.2.2.1.toNNReal; let mk := q.2.2.2
  let y := affineDiffusionPath (env.a j) (env.c j) (env.sigma j) u (shiftW τ w) δ
  (match mk with | Sum.inl k => k | Sum.inr _ => j, τ + δ,
    e * affineExpFactorPath (env.a j) (env.sigma j) (shiftW τ w) δ,
    match mk with | Sum.inl _ => y | Sum.inr z => y + z)

private lemma measurable_stepAt (env : RegimeEnv E) (j : E) : Measurable (stepAt env j) := by
  have hτ : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) × ℝ × Sum E ℝ ↦ q.1.1) :=
    measurable_fst.comp measurable_fst
  have he : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) × ℝ × Sum E ℝ ↦ q.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hu : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) × ℝ × Sum E ℝ ↦ q.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hw : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) × ℝ × Sum E ℝ ↦ q.2.1) :=
    measurable_fst.comp measurable_snd
  have hδ : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) × ℝ × Sum E ℝ ↦ q.2.2.1.toNNReal) :=
    continuous_real_toNNReal.measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hm : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) × ℝ × Sum E ℝ ↦ q.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hy : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) × ℝ × Sum E ℝ ↦
      affineDiffusionPath (env.a j) (env.c j) (env.sigma j) q.1.2.2 (shiftW q.1.1 q.2.1)
        q.2.2.1.toNNReal) :=
    (measurable_shiftedDiffusion (env.a j) (env.c j) (env.sigma j)).comp
      (hu.prodMk (hτ.prodMk (hw.prodMk hδ)))
  have hexp : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) × ℝ × Sum E ℝ ↦
      q.1.2.1 * affineExpFactorPath (env.a j) (env.sigma j) (shiftW q.1.1 q.2.1)
        q.2.2.1.toNNReal) := by
    simp only [affineExpFactorPath_apply, shiftW_apply]
    exact he.mul (Real.continuous_exp.measurable.comp ((measurable_const.mul
      (NNReal.continuous_coe.measurable.comp hδ)).add (measurable_const.mul
      ((continuous_eval.measurable.comp (hw.prodMk (hτ.add hδ))).sub
        (continuous_eval.measurable.comp (hw.prodMk hτ))))))
  have hi' : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) × ℝ × Sum E ℝ ↦
      Sum.elim id (fun _ ↦ j) q.2.2.2) :=
    (measurable_id.sumElim measurable_const).comp hm
  have hu' : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) × ℝ × Sum E ℝ ↦
      affineDiffusionPath (env.a j) (env.c j) (env.sigma j) q.1.2.2 (shiftW q.1.1 q.2.1)
        q.2.2.1.toNNReal + Sum.elim (fun _ ↦ (0 : ℝ)) id q.2.2.2) :=
    hy.add ((measurable_const.sumElim measurable_id).comp hm)
  have hstep_eq : stepAt env j = fun q ↦
      (Sum.elim id (fun _ ↦ j) q.2.2.2, q.1.1 + q.2.2.1.toNNReal,
        q.1.2.1 * affineExpFactorPath (env.a j) (env.sigma j) (shiftW q.1.1 q.2.1)
          q.2.2.1.toNNReal,
        affineDiffusionPath (env.a j) (env.c j) (env.sigma j) q.1.2.2 (shiftW q.1.1 q.2.1)
          q.2.2.1.toNNReal + Sum.elim (fun _ ↦ (0 : ℝ)) id q.2.2.2) := by
    funext q; cases hmk : q.2.2.2 <;> simp [stepAt, hmk]
  rw [hstep_eq]
  exact hi'.prodMk ((hτ.add hδ).prodMk (hexp.prodMk hu'))

/-- Joint measurability of `p : PathSpace E ↦ stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) n`
under `[MeasurableSingletonClass E]`. -/
theorem measurable_stepRec [MeasurableSingletonClass E] (env : RegimeEnv E) (i : E) (u : ℝ)
    (n : ℕ) :
    Measurable (fun p : PathSpace E ↦ stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) n) := by
  induction n with
  | zero => simp [stepRec_zero]
  | succ n ih =>
    have hg : Measurable (fun p : PathSpace E ↦
        (stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) n).1) := measurable_fst.comp ih
    have hwait : Measurable (fun p : PathSpace E ↦
        waitsOf p.2 n (stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) n).1) :=
      measurable_by_regime (fun j (p : PathSpace E) ↦ waitsOf p.2 n j)
        (fun j ↦ (measurable_pi_apply j).comp
          (measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd))) hg
    have hmark : Measurable (fun p : PathSpace E ↦
        marksOf p.2 n (stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) n).1) :=
      measurable_by_regime (fun j (p : PathSpace E) ↦ marksOf p.2 n j)
        (fun j ↦ (measurable_pi_apply j).comp
          (measurable_snd.comp ((measurable_pi_apply n).comp measurable_snd))) hg
    let q : PathSpace E → (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) × ℝ × Sum E ℝ := fun p ↦
      ((stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) n).2, p.1,
        waitsOf p.2 n (stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) n).1,
        marksOf p.2 n (stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) n).1)
    have hq : Measurable q :=
      (measurable_snd.comp ih).prodMk (measurable_fst.prodMk (hwait.prodMk hmark))
    have heq : (fun p : PathSpace E ↦ stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) (n + 1)) =
        fun p ↦ stepAt env (stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) n).1 (q p) := by
      funext p; rw [stepRec_succ, stepNext_def]; rfl
    rw [heq]
    exact measurable_by_regime (fun j p ↦ stepAt env j (q p))
      (fun j ↦ (measurable_stepAt env j).comp hq) hg

/-- Countable characterization of strict positivity of a continuous path on `[0, δ)`. -/
theorem continuous_pos_lt_iff {f : ℝ≥0 → ℝ} (hf : Continuous f) (δ : ℝ≥0) :
    (∀ t : ℝ≥0, t < δ → 0 < f t) ↔
      (δ = 0 ∨ ∀ m : ℕ, ∃ k : ℕ, ∀ a b : ℕ,
        (a : ℝ≥0) / (b + 1) ≤ δ * m / (m + 1) → (1 : ℝ) / (k + 1) ≤ f ((a : ℝ≥0) / (b + 1))) := by
  constructor
  · intro hpos
    rcases eq_or_lt_of_le (bot_le : 0 ≤ δ) with rfl | hδ
    · exact Or.inl rfl
    · refine Or.inr fun m ↦ ?_
      let r : ℝ≥0 := δ * m / (m + 1)
      have hr : r < δ := (div_lt_iff₀ (by positivity : (0 : ℝ≥0) < m + 1)).mpr
        (mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self m) hδ)
      obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
        (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) r)).exists_isMinOn
          ⟨0, bot_le, bot_le⟩ hf.continuousOn
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hpos t₀ (lt_of_le_of_lt ht₀_mem.2 hr))
      exact ⟨k, fun a b hab ↦ hk.le.trans (ht₀_min ⟨bot_le, hab⟩)⟩
  · rintro (rfl | hrat) t ht
    · exact absurd ht (not_lt_of_ge bot_le)
    · have hδ : 0 < δ := lt_of_le_of_lt bot_le ht
      obtain ⟨m, hm⟩ : ∃ m : ℕ, t ≤ δ * m / (m + 1) := by
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt
          (div_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)) (NNReal.coe_pos.mpr hδ))
        refine ⟨m, NNReal.coe_le_coe.mp ?_⟩
        have hm' : (δ : ℝ) < ((δ : ℝ) - (t : ℝ)) * ((m : ℝ) + 1) := by
          have h1 := (lt_div_iff₀ (NNReal.coe_pos.mpr hδ)).mp hm
          rw [one_div, inv_mul_eq_div, div_lt_iff₀ (by positivity : (0 : ℝ) < m + 1)] at h1
          exact h1
        have hcoe : (t : ℝ) ≤ (δ : ℝ) * (m : ℝ) / (m + 1) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < m + 1)]; nlinarith
        simpa using hcoe
      obtain ⟨k, hk⟩ := hrat m
      let q : ℕ → ℝ≥0 := fun b ↦ (⌊(t : ℝ) * (b + 1)⌋₊ : ℝ≥0) / (b + 1)
      have hq_le : ∀ b, q b ≤ t := fun b ↦ NNReal.coe_le_coe.mp (by
        have hfl := Nat.floor_le (mul_nonneg t.coe_nonneg (by positivity : (0 : ℝ) ≤ b + 1))
        simpa [q] using (div_le_iff₀ (by positivity : (0 : ℝ) < b + 1)).mpr hfl)
      have hq_tend : Tendsto q atTop (𝓝 t) := by
        refine NNReal.tendsto_coe.mp ?_
        have h1 : ∀ b : ℕ, (t : ℝ) - 1 / ((b : ℝ) + 1) ≤ (q b : ℝ) := fun b ↦ by
          have hb : (0 : ℝ) < b + 1 := by positivity
          have hlt := Nat.lt_floor_add_one ((t : ℝ) * (b + 1))
          have hd : (t : ℝ) ≤ ((⌊(t : ℝ) * (b + 1)⌋₊ : ℝ) + 1) / (b + 1) :=
            (le_div_iff₀ hb).mpr (by linarith)
          simp only [q, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one] at hd ⊢
          rw [add_div] at hd; linarith
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds h1
          (fun b ↦ NNReal.coe_le_coe.mpr (hq_le b))
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hle_k : ∀ b : ℕ, (1 : ℝ) / (k + 1) ≤ f (q b) := fun b ↦ hk _ _ ((hq_le b).trans hm)
      exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (k + 1))
        (ge_of_tendsto ((hf.tendsto t).comp hq_tend) (Eventually.of_forall hle_k))

end PathSpaceMeasures

end Papers.arxiv_2608_06565
