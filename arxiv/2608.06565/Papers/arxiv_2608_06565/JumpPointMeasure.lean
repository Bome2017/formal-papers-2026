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


public import Papers.arxiv_2608_06565.MarkovRegime
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.PointProcess.EpigraphExploration

/-!
# Section 2 Jump Point Measure and Predictable Compensator

This module defines the jump point measure `jumpPointMeasure` (`π(dt, dz)`) for `RandomEnvModel`,
establishes Borel measurability, local finiteness on `[0, t] × ℝ`, and finite-sum integral
representations, proves the predictable compensator identity
`𝔼[π(A × B)] = 𝔼[∫_A α_{θ_t} F_{θ_t}(B) dt]` (`lintegral_jumpPointMeasure_prod`), and proves that
`jumpPointMeasure` is a Poisson random measure with intensity `α_i · dt ⊗ F_i(dz)` in the
single-regime (`[Subsingleton E]`) case (`isPoissonRandomMeasure_jumpPointMeasure_of_subsingleton`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06565

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace RandomEnvModel

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

omit [MeasurableSingletonClass E] in
private lemma measurePreserving_stepLaw_eval'' (env : RegimeEnv E) (i : E) :
    MeasurePreserving (fun s₀ : (E → ℝ) × (E → Sum E ℝ) ↦ (s₀.1 i, s₀.2 i)) (stepLaw env)
      ((ProbabilityTheory.expMeasure (totalEventRate env i)).prod (markMeasure env i)) := by
  have : ∀ j, IsProbabilityMeasure (ProbabilityTheory.expMeasure (totalEventRate env j)) :=
    fun j ↦ isProbabilityMeasure_expMeasure (totalEventRate_pos env j)
  have : ∀ j, IsProbabilityMeasure (markMeasure env j) :=
    fun j ↦ isProbabilityMeasure_markMeasure env j
  rw [stepLaw_def]
  exact (measurePreserving_eval _ i).prod (measurePreserving_eval _ i)

/-! ### 3. Jump Point Measure and Predictable Compensator -/

/-- Point measure contributed by step `n` (unit mass at `(τ_{n+1}, z)` on a jump `Sum.inr z`,
and `0` on a regime switch `Sum.inl _`). -/
def stepJumpMeasure (m : RandomEnvModel E Ω) (i : E) (n : ℕ) (ω : Ω) : Measure (ℝ≥0 × ℝ) :=
  match m.stepMark n (m.regimeAtStep i n ω) ω with
  | Sum.inl _ => 0
  | Sum.inr z => Measure.dirac (m.arrivalTime i (n + 1) ω, z)

/-- Definitional equation for `stepJumpMeasure`. -/
theorem stepJumpMeasure_def (m : RandomEnvModel E Ω) (i : E) (n : ℕ) (ω : Ω) :
    m.stepJumpMeasure i n ω =
      match m.stepMark n (m.regimeAtStep i n ω) ω with
      | Sum.inl _ => 0
      | Sum.inr z => Measure.dirac (m.arrivalTime i (n + 1) ω, z) := by rfl

@[simp]
theorem stepJumpMeasure_inl (m : RandomEnvModel E Ω) (i : E) (n : ℕ) (ω : Ω) {j : E}
    (hm : m.stepMark n (m.regimeAtStep i n ω) ω = Sum.inl j) :
    m.stepJumpMeasure i n ω = 0 := by simp [stepJumpMeasure_def, hm]

@[simp]
theorem stepJumpMeasure_inr (m : RandomEnvModel E Ω) (i : E) (n : ℕ) (ω : Ω) {z : ℝ}
    (hm : m.stepMark n (m.regimeAtStep i n ω) ω = Sum.inr z) :
    m.stepJumpMeasure i n ω = Measure.dirac (m.arrivalTime i (n + 1) ω, z) := by
  simp [stepJumpMeasure_def, hm]

/-- Jump point measure `π(dt, dz) = ∑_{n ≥ 0} 1_{M_n = inr z} δ_{(τ_{n+1}, z)}`. -/
def jumpPointMeasure (m : RandomEnvModel E Ω) (i : E) (ω : Ω) : Measure (ℝ≥0 × ℝ) :=
  Measure.sum (fun n ↦ m.stepJumpMeasure i n ω)

/-- Definitional equation for `jumpPointMeasure`. -/
theorem jumpPointMeasure_def (m : RandomEnvModel E Ω) (i : E) (ω : Ω) :
    m.jumpPointMeasure i ω = Measure.sum (fun n ↦ m.stepJumpMeasure i n ω) := by rfl

private def zeroPath : C(ℝ≥0, ℝ) := ⟨fun _ ↦ 0, continuous_const⟩

private lemma arrivalTime_mono (m : RandomEnvModel E Ω) (i : E) (ω : Ω) :
    Monotone (fun n ↦ m.arrivalTime i n ω) := by
  intro a b hab
  dsimp only
  rw [m.arrivalTime_eq_stepRec i 0 a ω, m.arrivalTime_eq_stepRec i 0 b ω]
  exact stepRec_mono_time m.env i 0 (m.W · ω) _ _ hab

private lemma measurable_regimeAtStep (m : RandomEnvModel E Ω) (i : E) (n : ℕ) :
    Measurable (m.regimeAtStep i n) := by
  have heq : m.regimeAtStep i n =
      fun ω ↦ (stepRec m.env i 0 zeroPath (waitsOf (stepSeq m ω)) (marksOf (stepSeq m ω)) n).1 := by
    ext ω; rw [m.regimeAtStep_def,
      ← stepRec_fst_snd_eq_clockRec m.env i 0 zeroPath]
    simp [stepSeq_def, waitsOf_def, marksOf_def]
  rw [heq]
  exact (measurable_fst.comp ((measurable_stepRec m.env i 0 n).comp
    (measurable_const.prodMk measurable_id))).comp (measurable_stepSeq m)

private lemma measurable_arrivalTime (m : RandomEnvModel E Ω) (i : E) (n : ℕ) :
    Measurable (m.arrivalTime i n) := by
  have heq : m.arrivalTime i n =
      fun ω ↦ (stepRec m.env i 0 zeroPath (waitsOf (stepSeq m ω))
        (marksOf (stepSeq m ω)) n).2.1 := by
    ext ω; rw [m.arrivalTime_def,
      ← stepRec_fst_snd_eq_clockRec m.env i 0 zeroPath]
    simp [stepSeq_def, waitsOf_def, marksOf_def]
  rw [heq]
  exact (measurable_fst.comp (measurable_snd.comp ((measurable_stepRec m.env i 0 n).comp
    (measurable_const.prodMk measurable_id)))).comp (measurable_stepSeq m)

private lemma measurable_activeMark (m : RandomEnvModel E Ω) (i : E) (n : ℕ) :
    Measurable (fun ω ↦ m.stepMark n (m.regimeAtStep i n ω) ω) := by
  have : Countable E := Finite.to_countable
  intro S hS
  have hpre : (fun ω ↦ m.stepMark n (m.regimeAtStep i n ω) ω) ⁻¹' S =
      ⋃ j : E, {ω | m.regimeAtStep i n ω = j} ∩ (m.stepMark n j ⁻¹' S) := by
    ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨m.regimeAtStep i n ω, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun j ↦
    ((measurable_regimeAtStep m i n) (measurableSet_singleton j)).inter
      ((m.measurable_stepMark n j) hS)

/-- Measurability of `m.stepJumpMeasure i n`. -/
theorem measurable_stepJumpMeasure (m : RandomEnvModel E Ω) (i : E) (n : ℕ) :
    Measurable (m.stepJumpMeasure i n) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  let f : Sum E ℝ → ℝ≥0 × Ω → ℝ≥0∞ := Sum.elim (fun _ _ ↦ 0)
    (fun z p ↦ Measure.dirac (p.1, z) S)
  have hf_meas : ∀ mk : Sum E ℝ, Measurable (f mk) := fun mk ↦ by
    cases mk with
    | inl _ => exact measurable_const
    | inr z =>
      exact (Measure.measurable_coe hS).comp
        (Measure.measurable_dirac.comp (measurable_fst.prodMk measurable_const))
  have heq : (fun ω ↦ m.stepJumpMeasure i n ω S) =
      fun ω ↦ f (m.stepMark n (m.regimeAtStep i n ω) ω) (m.arrivalTime i (n + 1) ω, ω) := by
    ext ω; simp only [stepJumpMeasure_def, f]
    cases m.stepMark n (m.regimeAtStep i n ω) ω <;> simp
  rw [heq]
  have hmk := measurable_activeMark m i n
  have hpair := (measurable_arrivalTime m i (n + 1)).prodMk measurable_id
  intro U hU
  have hpre : (fun ω ↦ f (m.stepMark n (m.regimeAtStep i n ω) ω)
      (m.arrivalTime i (n + 1) ω, ω)) ⁻¹' U =
      (({ω | ∃ j, m.stepMark n (m.regimeAtStep i n ω) ω = Sum.inl j} ∩
        ((fun p : ℝ≥0 × Ω ↦ f (Sum.inl i) p) ∘
          fun ω ↦ (m.arrivalTime i (n + 1) ω, ω)) ⁻¹' U) ∪
      {ω | (∃ z, m.stepMark n (m.regimeAtStep i n ω) ω = Sum.inr z) ∧
        f (m.stepMark n (m.regimeAtStep i n ω) ω) (m.arrivalTime i (n + 1) ω, ω) ∈ U}) := by
    ext ω; simp only [mem_preimage, Function.comp_apply, mem_union, mem_inter_iff, mem_ofPred_eq]
    cases hm : m.stepMark n (m.regimeAtStep i n ω) ω with
    | inl j => simp [f]
    | inr z => simp [f]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · have hset_inl : {ω | ∃ j, m.stepMark n (m.regimeAtStep i n ω) ω = Sum.inl j} =
        (fun ω ↦ m.stepMark n (m.regimeAtStep i n ω) ω) ⁻¹' (range Sum.inl) := by
      ext ω; simp [eq_comm]
    exact (hset_inl ▸ hmk measurableSet_range_inl).inter
      (((hf_meas (Sum.inl i)).comp hpair) hU)
  · have hjoint : Measurable (fun q : ℝ × (ℝ≥0 × Ω) ↦ Measure.dirac (q.2.1, q.1) S) :=
      (Measure.measurable_coe hS).comp
        (Measure.measurable_dirac.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
    have hset_inr : {ω | (∃ z, m.stepMark n (m.regimeAtStep i n ω) ω = Sum.inr z) ∧
        f (m.stepMark n (m.regimeAtStep i n ω) ω) (m.arrivalTime i (n + 1) ω, ω) ∈ U} =
        ((fun ω ↦ m.stepMark n (m.regimeAtStep i n ω) ω) ⁻¹' (range Sum.inr)) ∩
        ((fun ω ↦ Measure.dirac (m.arrivalTime i (n + 1) ω,
          Sum.elim (fun _ ↦ 0) id (m.stepMark n (m.regimeAtStep i n ω) ω)) S) ⁻¹' U) := by
      ext ω; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_range]
      constructor
      · rintro ⟨⟨z, hz⟩, hmem⟩
        refine ⟨⟨z, hz.symm⟩, ?_⟩
        simpa [f, hz] using hmem
      · rintro ⟨⟨z, hz⟩, hmem⟩
        refine ⟨⟨z, hz.symm⟩, ?_⟩
        simpa [f, ← hz] using hmem
    rw [hset_inr]
    exact (hmk measurableSet_range_inr).inter
      ((hjoint.comp (((measurable_const.sumElim measurable_id).comp hmk).prodMk hpair)) hU)

/-- Measurability of `m.jumpPointMeasure i`. -/
theorem measurable_jumpPointMeasure (m : RandomEnvModel E Ω) (i : E) :
    Measurable (m.jumpPointMeasure i) :=
  Measure.measurable_of_measurable_coe _ fun S hS ↦ by
    simp only [jumpPointMeasure_def, Measure.sum_apply _ hS]
    exact Measurable.tsum fun n ↦
      (Measure.measurable_coe hS).comp (measurable_stepJumpMeasure m i n)

/-- Almost-sure local finiteness of `jumpPointMeasure` on `[0, t] × ℝ`. -/
theorem jumpPointMeasure_Iic_finite_ae (m : RandomEnvModel E Ω) (i : E) (t : ℝ≥0) :
    ∀ᵐ ω ∂m.P, m.jumpPointMeasure i ω (Iic t ×ˢ univ) < ⊤ := by
  filter_upwards [m.ae_tendsto_arrivalTime_atTop i] with ω hω
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hω (t + 1)
  rw [jumpPointMeasure_def, Measure.sum_apply _ (measurableSet_Iic.prod MeasurableSet.univ)]
  have hzero : ∀ n ≥ N, m.stepJumpMeasure i n ω (Iic t ×ˢ univ) = 0 := fun n hn ↦ by
    have hlt : t < m.arrivalTime i (n + 1) ω :=
      (lt_add_one t).trans_le ((hN n hn).trans (m.arrivalTime_mono i ω (Nat.le_succ n)))
    simp only [stepJumpMeasure_def]
    cases m.stepMark n (m.regimeAtStep i n ω) ω with
    | inl _ => simp
    | inr z =>
      rw [Measure.dirac_apply' _ (measurableSet_Iic.prod MeasurableSet.univ)]
      simp [not_le_of_gt hlt]
  have hsum_eq : (∑' n : ℕ, m.stepJumpMeasure i n ω (Iic t ×ˢ univ)) =
      ∑ n ∈ Finset.range N, m.stepJumpMeasure i n ω (Iic t ×ˢ univ) :=
    tsum_eq_sum fun n hn ↦ hzero n (Nat.not_lt.mp (Finset.mem_range.not.mp hn))
  rw [hsum_eq]
  refine ENNReal.sum_lt_top.mpr fun n _ ↦ ?_
  simp only [stepJumpMeasure_def]
  cases m.stepMark n (m.regimeAtStep i n ω) ω with
  | inl _ => simp
  | inr z => exact measure_lt_top (Measure.dirac _) _

/-- Finite-sum representation of integrals against `jumpPointMeasure` on `[0, t] × ℝ` prior to any
step `N` with `t < arrivalTime i N ω`. -/
theorem jumpPointMeasure_integral_eq_finset_sum (m : RandomEnvModel E Ω) (i : E)
    {t : ℝ≥0} {N : ℕ} {ω : Ω} (hN : t < m.arrivalTime i N ω)
    {f : ℝ≥0 × ℝ → ℝ} (hf : StronglyMeasurable f) :
    ∫ p in Iic t ×ˢ univ, f p ∂(m.jumpPointMeasure i ω) =
      ∑ n ∈ Finset.range N, match m.stepMark n (m.regimeAtStep i n ω) ω with
        | Sum.inl _ => 0
        | Sum.inr z => if m.arrivalTime i (n + 1) ω ≤
          t then f (m.arrivalTime i (n + 1) ω, z) else 0 := by
  have hS : MeasurableSet (Iic t ×ˢ (univ : Set ℝ)) := measurableSet_Iic.prod MeasurableSet.univ
  have hzero : ∀ n ≥ N, (m.stepJumpMeasure i n ω).restrict (Iic t ×ˢ univ) = 0 := fun n hn ↦ by
    have hlt : t < m.arrivalTime i (n + 1) ω :=
      hN.trans_le (m.arrivalTime_mono i ω (hn.trans (Nat.le_succ n)))
    ext U hU
    rw [Measure.restrict_apply hU, FunLike.coe_zero, Pi.zero_apply]
    simp only [stepJumpMeasure_def]
    cases m.stepMark n (m.regimeAtStep i n ω) ω with
    | inl _ => simp
    | inr z =>
      rw [Measure.dirac_apply' _ (hU.inter hS)]
      simp [not_le_of_gt hlt]
  have hrest : (m.jumpPointMeasure i ω).restrict (Iic t ×ˢ univ) =
      ∑ n ∈ Finset.range N, (m.stepJumpMeasure i n ω).restrict (Iic t ×ˢ univ) := by
    ext U hU
    rw [Measure.restrict_apply hU, jumpPointMeasure_def, Measure.sum_apply _ (hU.inter hS)]
    have hfin_apply : (∑ n ∈ Finset.range N, (m.stepJumpMeasure i n ω).restrict (Iic t ×ˢ univ)) U =
        ∑ n ∈ Finset.range N, m.stepJumpMeasure i n ω (U ∩ (Iic t ×ˢ univ)) := by
      induction Finset.range N using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, add_apply, ih, Measure.restrict_apply hU]
    rw [hfin_apply]
    exact tsum_eq_sum fun n hn ↦ by
      have h0 := congrArg (fun μ : Measure (ℝ≥0 × ℝ) ↦ μ U)
        (hzero n (Nat.not_lt.mp (Finset.mem_range.not.mp hn)))
      simpa [Measure.restrict_apply hU] using h0
  rw [hrest]
  have hfin_step : ∀ n, IsFiniteMeasure ((m.stepJumpMeasure i n ω).restrict (Iic t ×ˢ univ)) := by
    intro n; refine ⟨?_⟩; rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    simp only [stepJumpMeasure_def]
    cases m.stepMark n (m.regimeAtStep i n ω) ω with
    | inl _ => simp
    | inr z => exact measure_lt_top (Measure.dirac _) _
  have hfin_s : ∀ s : Finset ℕ,
      IsFiniteMeasure (∑ n ∈ s, (m.stepJumpMeasure i n ω).restrict (Iic t ×ˢ univ)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; infer_instance
    | @insert a b ha ihb =>
      rw [Finset.sum_insert ha]; have := hfin_step a; have := ihb; infer_instance
  have hint_step : ∀ n, Integrable f ((m.stepJumpMeasure i n ω).restrict (Iic t ×ˢ univ)) := by
    intro n; refine Integrable.restrict ?_
    simp only [stepJumpMeasure_def]
    cases m.stepMark n (m.regimeAtStep i n ω) ω with
    | inl _ => exact integrable_zero_measure
    | inr z => exact integrable_dirac' hf eNorm_lt_top
  have hint_s : ∀ s : Finset ℕ,
      Integrable f (∑ n ∈ s, (m.stepJumpMeasure i n ω).restrict (Iic t ×ˢ univ)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [integrable_zero_measure]
    | @insert a b ha ihb => rw [Finset.sum_insert ha]; exact (hint_step a).add_measure ihb
  induction Finset.range N using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have := hfin_step k
    have := hfin_s s
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      integral_add_measure (hint_step k) (hint_s s), ih]
    congr 1
    simp only [stepJumpMeasure_def]
    cases m.stepMark k (m.regimeAtStep i k ω) ω with
    | inl _ => simp
    | inr z =>
      dsimp only
      by_cases hle : m.arrivalTime i (k + 1) ω ≤ t
      · have hdir : (Measure.dirac (m.arrivalTime i (k + 1) ω, z)).restrict (Iic t ×ˢ univ) =
            Measure.dirac (m.arrivalTime i (k + 1) ω, z) := by
          ext U hU
          rw [Measure.restrict_apply hU, Measure.dirac_apply' _ (hU.inter hS),
            Measure.dirac_apply' _ hU]
          by_cases hmem : (m.arrivalTime i (k + 1) ω, z) ∈ U <;> simp [hmem, hle]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, hdir, integral_dirac' f _ hf]
      · have hdir : (Measure.dirac (m.arrivalTime i (k + 1) ω, z)).restrict (Iic t ×ˢ univ) =
            0 := by
          ext U hU
          rw [Measure.restrict_apply hU, Measure.dirac_apply' _ (hU.inter hS),
            FunLike.coe_zero, Pi.zero_apply]
          simp [hle]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, hdir, integral_zero_measure]

private lemma lintegral_stepJumpMeasure_prod (m : RandomEnvModel E Ω) (i : E) (n : ℕ)
    {A : Set ℝ≥0} (hA : MeasurableSet A) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ ω, m.stepJumpMeasure i n ω (A ×ˢ B) ∂m.P =
      ∫⁻ t in A, ∫⁻ ω,
        ({ω' | m.arrivalTime i n ω' ≤ t ∧ t < m.arrivalTime i (n + 1) ω'}).indicator
          (fun ω' ↦ ENNReal.ofReal (m.env.alpha (m.regimeAtStep i n ω')) *
            m.env.jumpDist (m.regimeAtStep i n ω') B) ω
        ∂m.P ∂TauCeti.nnvolume := by
  have : IsProbabilityMeasure m.P := m.isProb
  have : ∀ j, IsProbabilityMeasure (ProbabilityTheory.expMeasure (totalEventRate m.env j)) :=
    fun j ↦ isProbabilityMeasure_expMeasure (totalEventRate_pos m.env j)
  have : ∀ j, IsProbabilityMeasure (markMeasure m.env j) :=
    fun j ↦ isProbabilityMeasure_markMeasure m.env j
  have : ∀ j, IsProbabilityMeasure (m.env.jumpDist j) := m.env.isProb_jumpDist
  let I_n : Ω → E := m.regimeAtStep i n
  let τ_n : Ω → ℝ≥0 := m.arrivalTime i n
  let stepN : Ω → (E → ℝ) × (E → Sum E ℝ) := fun ω ↦
    (fun j ↦ m.stepWait n j ω, fun j ↦ m.stepMark n j ω)
  have hI_meas : Measurable I_n := measurable_regimeAtStep m i n
  have hτ_meas : Measurable τ_n := measurable_arrivalTime m i n
  have hstepN_meas : Measurable stepN :=
    (measurable_pi_iff.mpr fun j ↦ m.measurable_stepWait n j).prodMk
      (measurable_pi_iff.mpr fun j ↦ m.measurable_stepMark n j)
  have hind_prefix : IndepFun (fun ω ↦ (I_n ω, τ_n ω)) stepN m.P := by
    let pref : Ω → Fin n → (E → ℝ) × (E → Sum E ℝ) := fun ω k ↦
      (fun j ↦ m.stepWait k.1 j ω, fun j ↦ m.stepMark k.1 j ω)
    have hpref_indep : IndepFun pref stepN m.P := by
      have hind_fin := ProbabilityTheory.iIndepFun.indepFun_finset (Finset.Iio n) {n}
        (by simp) m.iIndepFun_step (fun k ↦
          (measurable_pi_iff.mpr fun j ↦ m.measurable_stepWait k j).prodMk
            (measurable_pi_iff.mpr fun j ↦ m.measurable_stepMark k j))
      let resL : (∀ k : Finset.Iio n, (E → ℝ) × (E → Sum E ℝ)) →
          Fin n → (E → ℝ) × (E → Sum E ℝ) := fun f k ↦ f ⟨k.1, Finset.mem_Iio.mpr k.2⟩
      let resR : (∀ k : ({n} : Finset ℕ), (E → ℝ) × (E → Sum E ℝ)) →
          (E → ℝ) × (E → Sum E ℝ) := fun f ↦ f ⟨n, Finset.mem_singleton_self n⟩
      have hresL : Measurable resL := measurable_pi_iff.mpr fun k ↦
        measurable_pi_apply (⟨k.1, Finset.mem_Iio.mpr k.2⟩ : Finset.Iio n)
      have hresR : Measurable resR :=
        measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ))
      exact hind_fin.comp hresL hresR
    have hclock_n : ∀ k ≤ n, ∃ g : (Fin n → (E → ℝ) × (E → Sum E ℝ)) → E × ℝ≥0,
        Measurable g ∧ ∀ ω, (m.regimeAtStep i k ω, m.arrivalTime i k ω) = g (pref ω) := by
      intro k hk; induction k with
      | zero =>
        refine ⟨fun _ ↦ (i, 0), measurable_const, fun ω ↦ ?_⟩
        rw [m.regimeAtStep_def, m.arrivalTime_def, clockRec_zero]
      | succ k ih =>
        obtain ⟨g, hg_meas, hg_eq⟩ := ih (Nat.le_of_succ_le hk)
        let g' : (Fin n → (E → ℝ) × (E → Sum E ℝ)) → E × ℝ≥0 := fun f ↦
          let st := g f
          (Sum.elim id (fun _ ↦ st.1) ((f ⟨k, hk⟩).2 st.1),
            st.2 + ((f ⟨k, hk⟩).1 st.1).toNNReal)
        have hg'_meas : Measurable g' := by
          have : Countable E := Finite.to_countable
          have h1 : Measurable (fun f ↦ (g f).1) := measurable_fst.comp hg_meas
          have h2 : Measurable (fun f ↦ (g f).2) := measurable_snd.comp hg_meas
          have hw : Measurable (fun f : Fin n → (E → ℝ) × (E → Sum E ℝ) ↦
              ((f ⟨k, hk⟩).1 (g f).1).toNNReal) := by
            refine continuous_real_toNNReal.measurable.comp ?_
            intro U hU
            have hpre : (fun f : Fin n → (E → ℝ) × (E → Sum E ℝ) ↦ (f ⟨k, hk⟩).1 (g f).1) ⁻¹' U =
                ⋃ j : E, {f | (g f).1 = j} ∩
                  ((fun f : Fin n → (E → ℝ) × (E → Sum E ℝ) ↦ (f ⟨k, hk⟩).1 j) ⁻¹' U) := by
              ext f; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
              exact ⟨fun h ↦ ⟨(g f).1, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
            rw [hpre]
            exact MeasurableSet.iUnion fun j ↦ (h1 (measurableSet_singleton j)).inter
              (((measurable_pi_apply j).comp
                (measurable_fst.comp (measurable_pi_apply (⟨k, hk⟩ : Fin n)))) hU)
          have hmk : Measurable (fun f : Fin n → (E → ℝ) × (E → Sum E ℝ) ↦
              (f ⟨k, hk⟩).2 (g f).1) := by
            intro U hU
            have hpre : (fun f : Fin n → (E → ℝ) × (E → Sum E ℝ) ↦ (f ⟨k, hk⟩).2 (g f).1) ⁻¹' U =
                ⋃ j : E, {f | (g f).1 = j} ∩
                  ((fun f : Fin n → (E → ℝ) × (E → Sum E ℝ) ↦ (f ⟨k, hk⟩).2 j) ⁻¹' U) := by
              ext f; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
              exact ⟨fun h ↦ ⟨(g f).1, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
            rw [hpre]
            exact MeasurableSet.iUnion fun j ↦ (h1 (measurableSet_singleton j)).inter
              (((measurable_pi_apply j).comp
                (measurable_snd.comp (measurable_pi_apply (⟨k, hk⟩ : Fin n)))) hU)
          have hi' : Measurable (fun f : Fin n → (E → ℝ) × (E → Sum E ℝ) ↦
              Sum.elim id (fun _ ↦ (g f).1) ((f ⟨k, hk⟩).2 (g f).1)) := by
            intro U hU
            have hSinl : MeasurableSet (Sum.inl '' U : Set (E ⊕ ℝ)) :=
              measurableSet_sum_iff.mpr
                ⟨by rwa [preimage_image_eq _ Sum.inl_injective], by simp⟩
            have hpre : (fun f : Fin n → (E → ℝ) × (E → Sum E ℝ) ↦
                Sum.elim id (fun _ ↦ (g f).1) ((f ⟨k, hk⟩).2 (g f).1)) ⁻¹' U =
                (((fun f ↦ (f ⟨k, hk⟩).2 (g f).1) ⁻¹' (Sum.inl '' U)) ∪
                  (((fun f ↦ (f ⟨k, hk⟩).2 (g f).1) ⁻¹' range Sum.inr) ∩
                    ((fun f ↦ (g f).1) ⁻¹' U))) := by
              ext f; simp only [mem_preimage, mem_union, mem_inter_iff, mem_image, mem_range]
              cases (f ⟨k, hk⟩).2 (g f).1 <;> simp
            rw [hpre]
            exact (hmk hSinl).union ((hmk measurableSet_range_inr).inter (h1 hU))
          exact hi'.prodMk (h2.add hw)
        refine ⟨g', hg'_meas, fun ω ↦ ?_⟩
        have hprev := hg_eq ω
        have h1 := congrArg Prod.fst hprev; have h2 := congrArg Prod.snd hprev
        rw [m.regimeAtStep_def, m.arrivalTime_def, clockRec_succ, clockNext_def]
        rw [m.regimeAtStep_def] at h1; rw [m.arrivalTime_def] at h2
        dsimp only [g', pref] at h1 h2 ⊢
        rw [h1, h2]
        cases m.stepMark k (g (pref ω)).1 ω <;> rfl
    obtain ⟨g, hg_meas, hg_eq⟩ := hclock_n n le_rfl
    have heq_pair : (fun ω ↦ (I_n ω, τ_n ω)) = g ∘ pref := funext fun ω ↦ hg_eq ω
    rw [heq_pair]
    exact hpref_indep.comp hg_meas measurable_id
  let μ_pair : Measure (E × ℝ≥0) := m.P.map (fun ω ↦ (I_n ω, τ_n ω))
  have : IsProbabilityMeasure μ_pair :=
    (Measure.isProbabilityMeasure_map_iff (hI_meas.prodMk hτ_meas).aemeasurable).mpr inferInstance
  let kernelStep : (E × ℝ≥0) × ((E → ℝ) × (E → Sum E ℝ)) → ℝ≥0∞ := fun q ↦
    match q.2.2 q.1.1 with
    | Sum.inl _ => 0
    | Sum.inr z => (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1.2 + (q.2.1 q.1.1).toNNReal, z)
  have hkern_meas : Measurable kernelStep := by
    classical
    have : Countable E := Finite.to_countable
    have hwait_j : Measurable (fun q : (E × ℝ≥0) × ((E → ℝ) × (E → Sum E ℝ)) ↦
        (q.2.1 q.1.1).toNNReal) := by
      refine continuous_real_toNNReal.measurable.comp ?_
      intro U hU
      have hpre : (fun q : (E × ℝ≥0) × ((E → ℝ) × (E → Sum E ℝ)) ↦ q.2.1 q.1.1) ⁻¹' U =
          ⋃ j : E, {q | q.1.1 = j} ∩
            ((fun q : (E × ℝ≥0) × ((E → ℝ) × (E → Sum E ℝ)) ↦ q.2.1 j) ⁻¹' U) := by
        ext q; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨q.1.1, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
      rw [hpre]
      exact MeasurableSet.iUnion fun j ↦
        (((measurable_fst.comp measurable_fst) (measurableSet_singleton j))).inter
          (((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)) hU)
    have hmark_j : Measurable (fun q : (E × ℝ≥0) × ((E → ℝ) × (E → Sum E ℝ)) ↦ q.2.2 q.1.1) := by
      intro U hU
      have hpre : (fun q : (E × ℝ≥0) × ((E → ℝ) × (E → Sum E ℝ)) ↦ q.2.2 q.1.1) ⁻¹' U =
          ⋃ j : E, {q | q.1.1 = j} ∩
            ((fun q : (E × ℝ≥0) × ((E → ℝ) × (E → Sum E ℝ)) ↦ q.2.2 j) ⁻¹' U) := by
        ext q; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨q.1.1, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
      rw [hpre]
      exact MeasurableSet.iUnion fun j ↦
        (((measurable_fst.comp measurable_fst) (measurableSet_singleton j))).inter
          (((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)) hU)
    have hτ' : Measurable (fun q : (E × ℝ≥0) × ((E → ℝ) × (E → Sum E ℝ)) ↦
        q.1.2 + (q.2.1 q.1.1).toNNReal) :=
      (measurable_snd.comp measurable_fst).add hwait_j
    have hind_m : Measurable (fun q : (E × ℝ≥0) × ((E → ℝ) × (E → Sum E ℝ)) ↦
        (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞))
          (q.1.2 + (q.2.1 q.1.1).toNNReal, Sum.elim (fun _ ↦ 0) id (q.2.2 q.1.1))) :=
      (measurable_const.indicator (hA.prod hB)).comp
        (hτ'.prodMk ((measurable_const.sumElim measurable_id).comp hmark_j))
    have heq_k : kernelStep = fun q ↦
        if q.2.2 q.1.1 ∈ range Sum.inr then
          (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (q.1.2 + (q.2.1 q.1.1).toNNReal, Sum.elim (fun _ ↦ 0) id (q.2.2 q.1.1))
        else 0 := by ext q; dsimp only [kernelStep]; cases q.2.2 q.1.1 <;> simp
    rw [heq_k]
    exact Measurable.ite (hmark_j measurableSet_range_inr) hind_m measurable_const
  have hlaw_joint : m.P.map (fun ω ↦ ((I_n ω, τ_n ω), stepN ω)) = μ_pair.prod (stepLaw m.env) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hI_meas.prodMk hτ_meas).aemeasurable
      hstepN_meas.aemeasurable).mp hind_prefix, (m.hasLaw_step n).map_eq]
  have hstep_apply : ∀ ω, m.stepJumpMeasure i n ω (A ×ˢ B) =
      kernelStep ((I_n ω, τ_n ω), stepN ω) := by
    intro ω; dsimp only [stepJumpMeasure, kernelStep, I_n, τ_n, stepN]
    have hτ_succ : m.arrivalTime i (n + 1) ω =
        m.arrivalTime i n ω + (m.stepWait n (m.regimeAtStep i n ω) ω).toNNReal := by
      rw [m.arrivalTime_def, m.arrivalTime_def, m.regimeAtStep_def, clockRec_succ, clockNext_def]
    rw [hτ_succ]
    cases hm : m.stepMark n (m.regimeAtStep i n ω) ω with
    | inl _ => simp
    | inr z => rw [Measure.dirac_apply' _ (hA.prod hB)]; rfl
  have hinner_stepLaw : ∀ (j : E) (τ : ℝ≥0),
      (∫⁻ s₀ : (E → ℝ) × (E → Sum E ℝ), kernelStep ((j, τ), s₀) ∂(stepLaw m.env)) =
        ENNReal.ofReal (m.env.alpha j) * m.env.jumpDist j B *
          ∫⁻ t in A, ({t' : ℝ≥0 | τ ≤ t'}.indicator
            (fun t' ↦ ENNReal.ofReal (Real.exp (-totalEventRate m.env j * ((t' : ℝ) - (τ : ℝ))))) t)
            ∂TauCeti.nnvolume := by
    intro j τ
    have hrate_j := totalEventRate_pos m.env j
    have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (totalEventRate m.env j)) :=
      isProbabilityMeasure_expMeasure hrate_j
    have : IsProbabilityMeasure (markMeasure m.env j) := isProbabilityMeasure_markMeasure m.env j
    have hmp_j := measurePreserving_stepLaw_eval'' m.env j
    let g_j : ℝ × Sum E ℝ → ℝ≥0∞ := fun p ↦
      match p.2 with
      | Sum.inl _ => 0
      | Sum.inr z => (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) (τ + p.1.toNNReal, z)
    have hg_j_meas : Measurable g_j := by
      classical
      have heq : g_j = fun p : ℝ × Sum E ℝ ↦
          if p.2 ∈ range Sum.inr then
            (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞))
              (τ + p.1.toNNReal, Sum.elim (fun _ ↦ 0) id p.2)
          else 0 := by ext ⟨r, mk⟩; dsimp only [g_j]; cases mk <;> simp
      rw [heq]
      exact Measurable.ite (measurable_snd measurableSet_range_inr)
        ((measurable_const.indicator (hA.prod hB)).comp
          ((measurable_const.add (continuous_real_toNNReal.measurable.comp measurable_fst)).prodMk
            ((measurable_const.sumElim measurable_id).comp measurable_snd)))
        measurable_const
    rw [show (fun s₀ : (E → ℝ) × (E → Sum E ℝ) ↦ kernelStep ((j, τ), s₀)) =
        fun s₀ ↦ g_j (s₀.1 j, s₀.2 j) from rfl,
      ← lintegral_map hg_j_meas hmp_j.measurable, hmp_j.map_eq,
      lintegral_prod (μ := ProbabilityTheory.expMeasure (totalEventRate m.env j))
        (ν := markMeasure m.env j) _ hg_j_meas.aemeasurable]
    have hinner_m : ∀ r : ℝ, (∫⁻ mk : Sum E ℝ, g_j (r, mk) ∂(markMeasure m.env j)) =
        ENNReal.ofReal (m.env.alpha j / totalEventRate m.env j) * m.env.jumpDist j B *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (τ + r.toNNReal) := by
      intro r
      let term : E → Measure (Sum E ℝ) := fun k ↦
        ENNReal.ofReal (m.env.qMatrix j k / totalEventRate m.env j) • Measure.dirac (Sum.inl k)
      have hsum_zero : ∀ s : Finset E, (∫⁻ mk, g_j (r, mk) ∂(∑ k ∈ s, term k)) = 0 := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a b ha ih =>
          rw [Finset.sum_insert ha, lintegral_add_measure, ih, add_zero]
          dsimp only [term]
          rw [lintegral_smul_measure,
            lintegral_dirac' (f := fun mk ↦ g_j (r, mk)) _
              (hg_j_meas.comp (measurable_const.prodMk measurable_id))]
          simp [g_j]
      rw [markMeasure_def, lintegral_add_measure,
        hsum_zero, zero_add, lintegral_smul_measure,
        lintegral_map (f := fun mk ↦ g_j (r, mk))
          (hg_j_meas.comp (measurable_const.prodMk measurable_id)) measurable_inr]
      have hinr : (∫⁻ z : ℝ, g_j (r, Sum.inr z) ∂(m.env.jumpDist j)) =
          m.env.jumpDist j B * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (τ + r.toNNReal) := by
        have hcongr_z : (fun z : ℝ ↦ g_j (r, Sum.inr z)) =
            fun z ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (τ + r.toNNReal) *
              B.indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
          ext z; dsimp only [g_j]
          by_cases ht_mem : τ + r.toNNReal ∈ A <;> by_cases hz_mem : z ∈ B <;>
            simp [ht_mem, hz_mem]
        rw [hcongr_z, lintegral_const_mul _ (measurable_const.indicator hB),
          lintegral_indicator_const hB, one_mul, mul_comm]
      rw [hinr, smul_eq_mul, mul_assoc]
    simp_rw [hinner_m]
    have hmeas_indA :
        Measurable (fun x : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (τ + x.toNNReal)) :=
      (measurable_const.indicator hA).comp
        (measurable_const.add continuous_real_toNNReal.measurable)
    rw [lintegral_const_mul _ hmeas_indA]
    have hexp_lint :
        (∫⁻ r : ℝ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (τ + r.toNNReal)
          ∂(ProbabilityTheory.expMeasure (totalEventRate m.env j))) =
        ENNReal.ofReal (totalEventRate m.env j) *
          ∫⁻ t in A, ({t' : ℝ≥0 | τ ≤ t'}.indicator
            (fun t' ↦ ENNReal.ofReal (Real.exp (-totalEventRate m.env j * ((t' : ℝ) - (τ : ℝ))))) t)
            ∂TauCeti.nnvolume := by
      have hae_pos : ∀ᵐ r ∂(ProbabilityTheory.expMeasure (totalEventRate m.env j)), 0 < r :=
        TauCeti.Probability.ae_pos_expMeasure (totalEventRate m.env j)
      have hcongr_pos :
          (fun r : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (τ + r.toNNReal)) =ᵐ[
            ProbabilityTheory.expMeasure (totalEventRate m.env j)]
          fun r ↦ (Ioi (0 : ℝ)).indicator
            (fun x ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (τ + x.toNNReal)) r := by
        filter_upwards [hae_pos] with r hr
        rw [Set.indicator_of_mem (s := Ioi (0 : ℝ)) hr]
      have hmeas_pdf : Measurable (ProbabilityTheory.exponentialPDF (totalEventRate m.env j)) := by
        have heq : ProbabilityTheory.exponentialPDF (totalEventRate m.env j) =
            fun x ↦ ENNReal.ofReal
              (if 0 ≤ x then totalEventRate m.env j *
                Real.exp (-(totalEventRate m.env j * x)) else 0) :=
          funext (ProbabilityTheory.exponentialPDF_eq (totalEventRate m.env j))
        rw [heq]
        exact ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Ici
          (measurable_const.mul (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_id).neg))
          measurable_const)
      rw [lintegral_congr_ae hcongr_pos,
        TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi (totalEventRate m.env j),
        lintegral_withDensity_eq_lintegral_mul _ hmeas_pdf (hmeas_indA.indicator measurableSet_Ioi)]
      have hmap_nn : (volume.restrict (Ioi (0 : ℝ))).map Real.toNNReal = TauCeti.nnvolume := by
        ext U hU
        rw [Measure.map_apply continuous_real_toNNReal.measurable hU,
          Measure.restrict_apply (continuous_real_toNNReal.measurable hU),
          TauCeti.nnvolume_apply]
        have hae : (Real.toNNReal ⁻¹' U ∩ Ioi (0 : ℝ)) =ᵐ[volume] (NNReal.toReal '' U) := by
          rw [ae_eq_set]
          constructor
          · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
            exact absurd ⟨x.toNNReal, hx.1.1, Real.coe_toNNReal x hx.1.2.le⟩ hx.2
          · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (0 : ℝ))
            rcases hx.1 with ⟨r, hrU, rfl⟩
            simp only [mem_singleton_iff, NNReal.coe_eq_zero]
            by_contra hr0
            exact hx.2 ⟨by simpa [Real.toNNReal_coe] using hrU,
              NNReal.coe_pos.mpr (bot_lt_iff_ne_bot.mpr hr0)⟩
        exact measure_congr hae
      have hchange : (∫⁻ r in Ioi (0 : ℝ),
          ProbabilityTheory.exponentialPDF (totalEventRate m.env j) r *
            (Ioi (0 : ℝ)).indicator (fun x ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (τ + x.toNNReal)) r) =
          ∫⁻ s : ℝ≥0, ENNReal.ofReal (totalEventRate m.env j *
            Real.exp (-totalEventRate m.env j * (s : ℝ))) *
              A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (τ + s) ∂TauCeti.nnvolume := by
        let g_nn : ℝ≥0 → ℝ≥0∞ := fun s ↦
          ENNReal.ofReal (totalEventRate m.env j * Real.exp (-totalEventRate m.env j * (s : ℝ))) *
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (τ + s)
        have hg_nn : Measurable g_nn :=
          (ENNReal.measurable_ofReal.comp (measurable_const.mul
            (Real.continuous_exp.measurable.comp
              (measurable_const.mul NNReal.continuous_coe.measurable)))).mul
            ((measurable_const.indicator hA).comp (measurable_const.add measurable_id))
        change _ = ∫⁻ s : ℝ≥0, g_nn s ∂TauCeti.nnvolume
        rw [← hmap_nn, lintegral_map hg_nn continuous_real_toNNReal.measurable]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        dsimp only [g_nn]
        rw [Set.indicator_of_mem (s := Ioi (0 : ℝ)) hr, Real.coe_toNNReal r hr.le]
        simp [ProbabilityTheory.exponentialPDF_eq, hr.le]; ring_nf
      simp only [Pi.mul_apply]
      rw [hchange]
      have hadd_m : Measurable (fun s : ℝ≥0 ↦ τ + s) := measurable_const.add measurable_id
      have hmap_add : TauCeti.nnvolume.map (fun s : ℝ≥0 ↦ τ + s) =
          TauCeti.nnvolume.restrict (Ici τ) := by
        ext U hU
        rw [Measure.map_apply hadd_m hU, Measure.restrict_apply hU,
          TauCeti.nnvolume_apply, TauCeti.nnvolume_apply]
        have himg_eq : NNReal.toReal '' ((fun s : ℝ≥0 ↦ τ + s) ⁻¹' U) =
            ((fun x : ℝ ↦ (τ : ℝ) + x) ⁻¹' (NNReal.toReal '' (U ∩ Ici τ))) := by
          ext x; simp only [mem_image, mem_preimage, mem_inter_iff, mem_Ici]
          constructor
          · rintro ⟨s, hs, rfl⟩; refine ⟨τ + s, ⟨hs, le_self_add⟩, ?_⟩; simp
          · rintro ⟨t', ⟨ht'U, hτt'⟩, hxy⟩
            refine ⟨t' - τ, ?_, ?_⟩
            · simpa [add_tsub_cancel_of_le hτt'] using ht'U
            · rw [NNReal.coe_sub hτt']; linarith
        rw [himg_eq, measure_preimage_add]
      have hmeas_g : Measurable (fun t' : ℝ≥0 ↦
          ENNReal.ofReal (totalEventRate m.env j *
            Real.exp (-totalEventRate m.env j * ((t' : ℝ) - (τ : ℝ)))) *
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) t') :=
        (ENNReal.measurable_ofReal.comp (measurable_const.mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul
            (NNReal.continuous_coe.measurable.sub measurable_const))))).mul
          (measurable_const.indicator hA)
      have hcongr_s : (fun s : ℝ≥0 ↦ ENNReal.ofReal (totalEventRate m.env j *
            Real.exp (-totalEventRate m.env j * (s : ℝ))) *
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (τ + s)) =
          fun s ↦ ENNReal.ofReal (totalEventRate m.env j *
            Real.exp (-totalEventRate m.env j * (((τ + s : ℝ≥0) : ℝ) - (τ : ℝ)))) *
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (τ + s) := by ext s; simp
      have hcongr_A : (fun t' : ℝ≥0 ↦ ENNReal.ofReal (totalEventRate m.env j *
            Real.exp (-totalEventRate m.env j * ((t' : ℝ) - (τ : ℝ)))) *
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) t') =
          A.indicator (fun t' : ℝ≥0 ↦ ENNReal.ofReal (totalEventRate m.env j *
            Real.exp (-totalEventRate m.env j * ((t' : ℝ) - (τ : ℝ))))) := by
        ext t'; by_cases ht' : t' ∈ A <;> simp [ht']
      rw [hcongr_s, ← lintegral_map hmeas_g hadd_m, hmap_add, hcongr_A,
        setLIntegral_indicator hA]
      have hcongr_t : EqOn (fun t' : ℝ≥0 ↦ ENNReal.ofReal (totalEventRate m.env j *
            Real.exp (-totalEventRate m.env j * ((t' : ℝ) - (τ : ℝ)))))
          (fun t' : ℝ≥0 ↦ ENNReal.ofReal (totalEventRate m.env j) *
            ({t'' : ℝ≥0 | τ ≤ t''}.indicator
              (fun t'' ↦ ENNReal.ofReal (Real.exp (-totalEventRate m.env j * ((t'' : ℝ) -
                (τ : ℝ)))))
              t')) (A ∩ Ici τ) := by
        intro t' ht'
        dsimp only
        rw [Set.indicator_of_mem (s := {t'' : ℝ≥0 | τ ≤ t''}) ht'.2,
          ENNReal.ofReal_mul hrate_j.le]
      have hmeas_ind : Measurable ({t'' : ℝ≥0 | τ ≤ t''}.indicator
          (fun t'' ↦ ENNReal.ofReal (Real.exp (-totalEventRate m.env j * ((t'' : ℝ) -
            (τ : ℝ)))))) :=
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul
          (NNReal.continuous_coe.measurable.sub measurable_const)))).indicator measurableSet_Ici
      rw [setLIntegral_congr_fun (hA.inter measurableSet_Ici) hcongr_t,
        lintegral_const_mul _ hmeas_ind]
      congr 1
      rw [setLIntegral_congr_fun (hA.inter measurableSet_Ici) fun t' ht' ↦
        Set.indicator_of_mem (s := {t'' : ℝ≥0 | τ ≤ t''}) ht'.2 _]
      symm
      rw [setLIntegral_indicator (s := {t' : ℝ≥0 | τ ≤ t'}) measurableSet_Ici, inter_comm]
      rfl
    rw [hexp_lint,
      show ENNReal.ofReal (m.env.alpha j / totalEventRate m.env j) * m.env.jumpDist j B *
          (ENNReal.ofReal (totalEventRate m.env j) *
            ∫⁻ t in A, ({t' : ℝ≥0 | τ ≤ t'}.indicator
              (fun t' ↦ ENNReal.ofReal (Real.exp (-totalEventRate m.env j *
                ((t' : ℝ) - (τ : ℝ))))) t)
              ∂TauCeti.nnvolume) =
        (ENNReal.ofReal (m.env.alpha j / totalEventRate m.env j) *
          ENNReal.ofReal (totalEventRate m.env j)) * m.env.jumpDist j B *
            ∫⁻ t in A, ({t' : ℝ≥0 | τ ≤ t'}.indicator
              (fun t' ↦ ENNReal.ofReal (Real.exp (-totalEventRate m.env j *
                ((t' : ℝ) - (τ : ℝ))))) t)
              ∂TauCeti.nnvolume by ring,
      ← ENNReal.ofReal_mul (div_nonneg (m.env.alpha_pos j).le hrate_j.le),
      div_mul_cancel₀ _ hrate_j.ne']
  have : IsProbabilityMeasure (stepLaw m.env) := isProbabilityMeasure_stepLaw m.env
  have hLHS : (∫⁻ ω, m.stepJumpMeasure i n ω (A ×ˢ B) ∂m.P) =
      ∫⁻ q : E × ℝ≥0, ENNReal.ofReal (m.env.alpha q.1) * m.env.jumpDist q.1 B *
        ∫⁻ t in A, ({t' : ℝ≥0 | q.2 ≤ t'}.indicator
          (fun t' ↦ ENNReal.ofReal (Real.exp (-totalEventRate m.env q.1 * ((t' : ℝ) -
            (q.2 : ℝ))))) t)
          ∂TauCeti.nnvolume ∂μ_pair := by
    simp_rw [hstep_apply]
    rw [← lintegral_map hkern_meas ((hI_meas.prodMk hτ_meas).prodMk hstepN_meas), hlaw_joint,
      lintegral_prod _ hkern_meas.aemeasurable]
    exact lintegral_congr fun ⟨j, τ⟩ ↦ hinner_stepLaw j τ
  have hRHS : (∫⁻ t in A, ∫⁻ ω,
        ({ω' | m.arrivalTime i n ω' ≤ t ∧ t < m.arrivalTime i (n + 1) ω'}).indicator
          (fun ω' ↦ ENNReal.ofReal (m.env.alpha (m.regimeAtStep i n ω')) *
            m.env.jumpDist (m.regimeAtStep i n ω') B) ω
        ∂m.P ∂TauCeti.nnvolume) =
      ∫⁻ t in A, ∫⁻ q : E × ℝ≥0, ENNReal.ofReal (m.env.alpha q.1) * m.env.jumpDist q.1 B *
        ({t' : ℝ≥0 | q.2 ≤ t'}.indicator
          (fun t' ↦ ENNReal.ofReal (Real.exp (-totalEventRate m.env q.1 * ((t' : ℝ) -
            (q.2 : ℝ))))) t)
        ∂μ_pair ∂TauCeti.nnvolume := by
    refine setLIntegral_congr_fun hA fun t _ ↦ ?_
    let condInd : (E × ℝ≥0) × ((E → ℝ) × (E → Sum E ℝ)) → ℝ≥0∞ := fun p ↦
      ({p' : (E × ℝ≥0) × ((E → ℝ) × (E → Sum E ℝ)) |
        p'.1.2 ≤ t ∧ t < p'.1.2 + (p'.2.1 p'.1.1).toNNReal}).indicator
        (fun p' ↦ ENNReal.ofReal (m.env.alpha p'.1.1) * m.env.jumpDist p'.1.1 B) p
    have hcond_meas : Measurable condInd := by
      have : Countable E := Finite.to_countable
      have : DiscreteMeasurableSpace E := MeasurableSingletonClass.toDiscreteMeasurableSpace
      have hα_m : Measurable (fun p : (E × ℝ≥0) × ((E → ℝ) × (E → Sum E ℝ)) ↦
          ENNReal.ofReal (m.env.alpha p.1.1) * m.env.jumpDist p.1.1 B) :=
        (ENNReal.measurable_ofReal.comp ((Measurable.of_discrete (f := m.env.alpha)).comp
          (measurable_fst.comp measurable_fst))).mul
          ((Measurable.of_discrete (f := fun j ↦ m.env.jumpDist j B)).comp
            (measurable_fst.comp measurable_fst))
      have hwait_m : Measurable (fun p : (E × ℝ≥0) × ((E → ℝ) × (E → Sum E ℝ)) ↦
          (p.2.1 p.1.1).toNNReal) := by
        refine continuous_real_toNNReal.measurable.comp ?_
        intro U hU
        have hpre : (fun p : (E × ℝ≥0) × ((E → ℝ) × (E → Sum E ℝ)) ↦ p.2.1 p.1.1) ⁻¹' U =
            ⋃ j : E, {p | p.1.1 = j} ∩
              ((fun p : (E × ℝ≥0) × ((E → ℝ) × (E → Sum E ℝ)) ↦ p.2.1 j) ⁻¹' U) := by
          ext p; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
          exact ⟨fun h ↦ ⟨p.1.1, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
        rw [hpre]
        exact MeasurableSet.iUnion fun j ↦
          (((measurable_fst.comp measurable_fst) (measurableSet_singleton j))).inter
            (((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)) hU)
      exact hα_m.indicator
        ((measurableSet_le (measurable_snd.comp measurable_fst) measurable_const).inter
          (measurableSet_lt measurable_const ((measurable_snd.comp measurable_fst).add hwait_m)))
    have hω_eq : ∀ ω, ({ω' | m.arrivalTime i n ω' ≤ t ∧ t < m.arrivalTime i (n + 1) ω'}).indicator
          (fun ω' ↦ ENNReal.ofReal (m.env.alpha (m.regimeAtStep i n ω')) *
            m.env.jumpDist (m.regimeAtStep i n ω') B) ω =
        condInd ((I_n ω, τ_n ω), stepN ω) := by
      intro ω
      have hτ_succ : m.arrivalTime i (n + 1) ω =
          m.arrivalTime i n ω + (m.stepWait n (m.regimeAtStep i n ω) ω).toNNReal := by
        rw [m.arrivalTime_def, m.arrivalTime_def, m.regimeAtStep_def, clockRec_succ, clockNext_def]
      simp only [condInd, I_n, τ_n, stepN, Set.indicator_apply, mem_ofPred_eq, hτ_succ]
    simp_rw [hω_eq]
    rw [← lintegral_map hcond_meas ((hI_meas.prodMk hτ_meas).prodMk hstepN_meas), hlaw_joint,
      lintegral_prod _ hcond_meas.aemeasurable]
    refine lintegral_congr fun ⟨j, τ⟩ ↦ ?_
    have hmp_j := measurePreserving_stepLaw_eval'' m.env j
    have hrate_j := totalEventRate_pos m.env j
    have : IsProbabilityMeasure (markMeasure m.env j) := isProbabilityMeasure_markMeasure m.env j
    have hmp_fst : MeasurePreserving (fun s₀ : (E → ℝ) × (E → Sum E ℝ) ↦ s₀.1 j) (stepLaw m.env)
        (ProbabilityTheory.expMeasure (totalEventRate m.env j)) :=
      measurePreserving_fst.comp hmp_j
    let g_r : ℝ → ℝ≥0∞ := fun r ↦
      ({r' : ℝ | τ ≤ t ∧ t < τ + r'.toNNReal}).indicator
        (fun _ ↦ ENNReal.ofReal (m.env.alpha j) * m.env.jumpDist j B) r
    have hg_r_meas : Measurable g_r :=
      measurable_const.indicator ((measurableSet_le measurable_const measurable_const).inter
        (measurableSet_lt measurable_const
          (measurable_const.add continuous_real_toNNReal.measurable)))
    rw [show (fun s₀ : (E → ℝ) × (E → Sum E ℝ) ↦ condInd ((j, τ), s₀)) =
        fun s₀ ↦ g_r (s₀.1 j) from rfl,
      ← lintegral_map hg_r_meas hmp_fst.measurable, hmp_fst.map_eq]
    by_cases hτt : τ ≤ t
    · rw [Set.indicator_of_mem hτt]
      have hset_eq : {r' : ℝ | τ ≤ t ∧ t < τ + r'.toNNReal} = Ioi ((t : ℝ) - (τ : ℝ)) := by
        ext r'; simp only [mem_ofPred_eq, hτt, true_and, mem_Ioi]
        constructor
        · intro hlt
          have hpos : 0 < r' := Real.lt_toNNReal_iff_coe_lt.mp
            (lt_of_le_of_lt bot_le ((tsub_lt_iff_left hτt).mpr hlt))
          have hcoe := NNReal.coe_lt_coe.mpr hlt
          rw [NNReal.coe_add, Real.coe_toNNReal r' hpos.le] at hcoe; linarith
        · intro hgt
          have hsub_nn : 0 ≤ (t : ℝ) - (τ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hτt)
          have hpos : 0 < r' := lt_of_le_of_lt hsub_nn hgt
          apply NNReal.coe_lt_coe.mp; rw [NNReal.coe_add, Real.coe_toNNReal r' hpos.le]; linarith
      rw [show g_r = (Ioi ((t : ℝ) - (τ : ℝ))).indicator
          (fun _ ↦ ENNReal.ofReal (m.env.alpha j) * m.env.jumpDist j B) from by
        ext r; simp only [g_r, hset_eq], lintegral_indicator_const measurableSet_Ioi,
        TauCeti.Probability.measure_Ioi_expMeasure hrate_j ((t : ℝ) - (τ : ℝ)),
        ite_eq_left_iff.mpr fun h ↦ absurd (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hτt)) h]
      dsimp only
      rw [neg_mul, mul_comm]
    · rw [Set.indicator_of_notMem hτt, mul_zero,
        show g_r = fun _ ↦ 0 from by ext r; simp [g_r, hτt], lintegral_zero]
  rw [hLHS, hRHS]
  have hprod_meas : Measurable (fun p : ℝ≥0 × (E × ℝ≥0) ↦
      ENNReal.ofReal (m.env.alpha p.2.1) * m.env.jumpDist p.2.1 B *
        ({t' : ℝ≥0 | p.2.2 ≤ t'}.indicator
          (fun t' ↦ ENNReal.ofReal (Real.exp (-totalEventRate m.env p.2.1 * ((t' : ℝ) -
            (p.2.2 : ℝ))))) p.1)) := by
    have : Countable E := Finite.to_countable
    have : DiscreteMeasurableSpace E := MeasurableSingletonClass.toDiscreteMeasurableSpace
    have hα_m : Measurable (fun p : ℝ≥0 × (E × ℝ≥0) ↦
        ENNReal.ofReal (m.env.alpha p.2.1) * m.env.jumpDist p.2.1 B) :=
      (ENNReal.measurable_ofReal.comp ((Measurable.of_discrete (f := m.env.alpha)).comp
        (measurable_fst.comp measurable_snd))).mul
        ((Measurable.of_discrete (f := fun j ↦ m.env.jumpDist j B)).comp
          (measurable_fst.comp measurable_snd))
    have hexp_m : Measurable (fun p : ℝ≥0 × (E × ℝ≥0) ↦
        ENNReal.ofReal (Real.exp (-totalEventRate m.env p.2.1 * ((p.1 : ℝ) - (p.2.2 : ℝ))))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (((Measurable.of_discrete (f := fun j ↦ -totalEventRate m.env j)).comp
          (measurable_fst.comp measurable_snd)).mul
          ((NNReal.continuous_coe.measurable.comp measurable_fst).sub
            (NNReal.continuous_coe.measurable.comp (measurable_snd.comp measurable_snd)))))
    exact hα_m.mul
      (hexp_m.indicator (measurableSet_le (measurable_snd.comp measurable_snd) measurable_fst))
  have hLHS_in : (∫⁻ q : E × ℝ≥0, ENNReal.ofReal (m.env.alpha q.1) * m.env.jumpDist q.1 B *
        ∫⁻ t in A, ({t' : ℝ≥0 | q.2 ≤ t'}.indicator
          (fun t' ↦ ENNReal.ofReal (Real.exp (-totalEventRate m.env q.1 * ((t' : ℝ) -
            (q.2 : ℝ))))) t)
          ∂TauCeti.nnvolume ∂μ_pair) =
      ∫⁻ q : E × ℝ≥0, ∫⁻ t in A,
        ENNReal.ofReal (m.env.alpha q.1) * m.env.jumpDist q.1 B *
          ({t' : ℝ≥0 | q.2 ≤ t'}.indicator
            (fun t' ↦ ENNReal.ofReal (Real.exp (-totalEventRate m.env q.1 * ((t' : ℝ) -
              (q.2 : ℝ))))) t)
          ∂TauCeti.nnvolume ∂μ_pair := by
    refine lintegral_congr fun q ↦ ?_
    have hmeas_q : Measurable (fun t : ℝ≥0 ↦ ({t' : ℝ≥0 | q.2 ≤ t'}.indicator
        (fun t' ↦ ENNReal.ofReal (Real.exp (-totalEventRate m.env q.1 * ((t' : ℝ) -
          (q.2 : ℝ))))) t)) :=
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.sub measurable_const)))).indicator measurableSet_Ici
    rw [← lintegral_const_mul _ hmeas_q]
  rw [hLHS_in]
  exact (lintegral_prod_symm (μ := TauCeti.nnvolume.restrict A) (ν := μ_pair)
    _ hprod_meas.aemeasurable).symm.trans
    (lintegral_prod (μ := TauCeti.nnvolume.restrict A) (ν := μ_pair) _ hprod_meas.aemeasurable)

/-- Compensator identity for `jumpPointMeasure`:
`𝔼[π(A × B)] = 𝔼[∫_A α_{θ_t} F_{θ_t}(B) dt]`. -/
theorem lintegral_jumpPointMeasure_prod (m : RandomEnvModel E Ω) (i : E)
    {A : Set ℝ≥0} (hA : MeasurableSet A) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ ω, m.jumpPointMeasure i ω (A ×ˢ B) ∂m.P =
      ∫⁻ ω, ∫⁻ t in A,
        ENNReal.ofReal (m.env.alpha (m.theta i t ω)) * m.env.jumpDist (m.theta i t ω) B
        ∂TauCeti.nnvolume ∂m.P := by
  have : IsProbabilityMeasure m.P := m.isProb
  have : Countable E := Finite.to_countable
  have : DiscreteMeasurableSpace E := MeasurableSingletonClass.toDiscreteMeasurableSpace
  have hsum_ω : ∀ ω, m.jumpPointMeasure i ω (A ×ˢ B) =
      ∑' n : ℕ, m.stepJumpMeasure i n ω (A ×ˢ B) := fun ω ↦ by
    rw [jumpPointMeasure_def, Measure.sum_apply _ (hA.prod hB)]
  simp_rw [hsum_ω]
  rw [lintegral_tsum (f := fun n ω ↦ m.stepJumpMeasure i n ω (A ×ˢ B)) fun n ↦
    ((Measure.measurable_coe (hA.prod hB)).comp (measurable_stepJumpMeasure m i n)).aemeasurable]
  simp_rw [lintegral_stepJumpMeasure_prod m i _ hA hB]
  let term : ℕ → ℝ≥0 × Ω → ℝ≥0∞ := fun n p ↦
    ({ω' | m.arrivalTime i n ω' ≤ p.1 ∧ p.1 < m.arrivalTime i (n + 1) ω'}).indicator
      (fun ω' ↦ ENNReal.ofReal (m.env.alpha (m.regimeAtStep i n ω')) *
        m.env.jumpDist (m.regimeAtStep i n ω') B) p.2
  have hterm_meas : ∀ n, Measurable (term n) := fun n ↦ by
    have hα_m : Measurable (fun p : ℝ≥0 × Ω ↦
        ENNReal.ofReal (m.env.alpha (m.regimeAtStep i n p.2)) *
          m.env.jumpDist (m.regimeAtStep i n p.2) B) :=
      (ENNReal.measurable_ofReal.comp ((Measurable.of_discrete (f := m.env.alpha)).comp
        ((measurable_regimeAtStep m i n).comp measurable_snd))).mul
        ((Measurable.of_discrete (f := fun j ↦ m.env.jumpDist j B)).comp
          ((measurable_regimeAtStep m i n).comp measurable_snd))
    exact hα_m.indicator
      ((measurableSet_le ((measurable_arrivalTime m i n).comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst ((measurable_arrivalTime m i (n +
          1)).comp measurable_snd)))
  have hterm_inner_meas : ∀ n, Measurable (fun t : ℝ≥0 ↦ ∫⁻ ω, term n (t, ω) ∂m.P) := fun n ↦
    (hterm_meas n).lintegral_prod_right'
  rw [← lintegral_tsum (f := fun n t ↦ ∫⁻ ω, term n (t, ω) ∂m.P)
    fun n ↦ (hterm_inner_meas n).aemeasurable]
  have hswap_inner : (fun t : ℝ≥0 ↦ ∑' n : ℕ, ∫⁻ ω, term n (t, ω) ∂m.P) =
      fun t : ℝ≥0 ↦ ∫⁻ ω, ∑' n : ℕ, term n (t, ω) ∂m.P := by
    ext t
    rw [← lintegral_tsum (f := fun n ω ↦ term n (t, ω))
      fun n ↦ ((hterm_meas n).comp (measurable_const.prodMk measurable_id)).aemeasurable]
  rw [hswap_inner]
  have htsum_eq : (fun p : ℝ≥0 × Ω ↦ ∑' n : ℕ, term n p) =ᵐ[(TauCeti.nnvolume.restrict A).prod m.P]
      fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (m.env.alpha (m.theta i p.1 p.2)) *
        m.env.jumpDist (m.theta i p.1 p.2) B := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (m.ae_tendsto_arrivalTime_atTop i)]
      with ⟨t, ω⟩ hnonexp
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hnonexp (t + 1)
    have hex : ∃ n : ℕ, t < (stepRec m.env i 0 (m.W · ω) (fun k j ↦ m.stepWait k j ω)
        (fun k j ↦ m.stepMark k j ω) (n + 1)).2.1 := by
      refine ⟨N, ?_⟩
      rw [← m.arrivalTime_eq_stepRec i 0 (N + 1) ω]
      exact (lt_add_one t).trans_le ((hN N le_rfl).trans (m.arrivalTime_mono i ω (Nat.le_succ N)))
    classical
    let k := Nat.find hex
    have hk_idx : stepIdx m.env i (m.W · ω) (fun r j ↦ m.stepWait r j ω)
        (fun r j ↦ m.stepMark r j ω) t = some k :=
      (stepIdx_eq_some_iff m.env i 0 (m.W · ω)
        (fun r j ↦ m.stepWait r j ω) (fun r j ↦ m.stepMark r j ω) t k).mpr
        ⟨by
          cases h0 : k with
          | zero => simp [stepRec_zero]
          | succ r => exact not_lt.mp (Nat.find_min hex (m := r) (by omega)),
         Nat.find_spec hex⟩
    obtain ⟨hle_k, hlt_k⟩ := (stepIdx_eq_some_iff m.env i 0 (m.W · ω)
      (fun r j ↦ m.stepWait r j ω) (fun r j ↦ m.stepMark r j ω) t k).mp hk_idx
    rw [← m.arrivalTime_eq_stepRec i 0 k ω] at hle_k
    rw [← m.arrivalTime_eq_stepRec i 0 (k + 1) ω] at hlt_k
    have hsingle : ∀ n : ℕ, n ≠ k → term n (t, ω) = 0 := fun n hne ↦ by
      dsimp only [term]
      rw [Set.indicator_of_notMem]
      rintro ⟨hle_n, hlt_n⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_le_of_gt hlt_n ((m.arrivalTime_mono i ω (Nat.succ_le_of_lt hlt)).trans hle_k)
      · exact not_le_of_gt hlt_k ((m.arrivalTime_mono i ω (Nat.succ_le_of_lt hgt)).trans hle_n)
    rw [tsum_eq_single k hsingle]
    dsimp only [term]
    have hmem_k : ω ∈ {ω' | m.arrivalTime i k ω' ≤ t ∧ t < m.arrivalTime i (k + 1) ω'} :=
      ⟨hle_k, hlt_k⟩
    rw [Set.indicator_of_mem hmem_k]
    have hθ_eq : m.theta i t ω = m.regimeAtStep i k ω := by
      rw [m.theta_def, thetaPath_def, hk_idx, m.regimeAtStep_eq_stepRec i 0 k ω]
    rw [hθ_eq]
  rw [← lintegral_prod _ (Measurable.tsum hterm_meas).aemeasurable,
    lintegral_congr_ae htsum_eq,
    lintegral_prod_symm _ ((Measurable.tsum hterm_meas).aemeasurable.congr htsum_eq)]

/-- For a single-regime model (`[Subsingleton E]`), `jumpPointMeasure` is a Poisson random
measure on `ℝ≥0 × ℝ` with intensity `α_i · dt ⊗ F_i(dz)`. -/
theorem isPoissonRandomMeasure_jumpPointMeasure_of_subsingleton [Subsingleton E]
    (m : RandomEnvModel E Ω) (i : E) :
    TauCeti.Probability.IsPoissonRandomMeasure m.P (m.jumpPointMeasure i)
      (ENNReal.ofReal (m.env.alpha i) • (TauCeti.nnvolume.prod (m.env.jumpDist i))) := by
  have : IsProbabilityMeasure m.P := m.isProb
  have : IsProbabilityMeasure (m.env.jumpDist i) := m.env.isProb_jumpDist i
  have hα := m.env.alpha_pos i
  have herase : (Finset.univ.erase i : Finset E) = ∅ := by
    ext j; simp [Subsingleton.elim j i]
  have hrate_eq : totalEventRate m.env i = m.env.alpha i := by
    rw [totalEventRate_eq_sum, herase, Finset.sum_empty, zero_add]
  have hmark_eq : markMeasure m.env i = (m.env.jumpDist i).map Sum.inr := by
    rw [markMeasure_def, herase, Finset.sum_empty, zero_add, hrate_eq, div_self hα.ne',
      ENNReal.ofReal_one, one_smul]
  have : IsProbabilityMeasure (markMeasure m.env i) := isProbabilityMeasure_markMeasure m.env i
  let E_unit : ℕ → Ω → ℝ≥0 := fun n ω ↦ (m.env.alpha i * m.stepWait n i ω).toNNReal
  let U : ℕ → Ω → Sum E ℝ := fun n ω ↦ m.stepMark n i ω
  have hE_meas : ∀ n, Measurable (E_unit n) := fun n ↦
    continuous_real_toNNReal.measurable.comp (measurable_const.mul (m.measurable_stepWait n i))
  have hU_meas : ∀ n, Measurable (U n) := fun n ↦ m.measurable_stepMark n i
  have hE_indep : ProbabilityTheory.iIndepFun E_unit m.P :=
    m.iIndepFun_step.comp (fun _ p ↦ (m.env.alpha i * p.1 i).toNNReal) fun _ ↦
      continuous_real_toNNReal.measurable.comp
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))
  have hU_indep : ProbabilityTheory.iIndepFun U m.P :=
    m.iIndepFun_step.comp (fun _ p ↦ p.2 i) fun _ ↦
      (measurable_pi_apply i).comp measurable_snd
  have hEU_indep : IndepFun (fun ω n ↦ E_unit n ω) (fun ω n ↦ U n ω) m.P := by
    have : ∀ j, IsProbabilityMeasure (ProbabilityTheory.expMeasure (totalEventRate m.env j)) :=
      fun j ↦ isProbabilityMeasure_expMeasure (totalEventRate_pos m.env j)
    have : ∀ j, IsProbabilityMeasure (markMeasure m.env j) :=
      fun j ↦ isProbabilityMeasure_markMeasure m.env j
    let μE := (ProbabilityTheory.expMeasure (totalEventRate m.env i)).map
      (fun x ↦ (m.env.alpha i * x).toNNReal)
    let μU := markMeasure m.env i
    have : IsProbabilityMeasure μE :=
      (Measure.isProbabilityMeasure_map_iff
        (continuous_real_toNNReal.measurable.comp
          (measurable_const.mul measurable_id)).aemeasurable).mpr inferInstance
    have hEU_step_indep : iIndepFun (fun n ω ↦ (E_unit n ω, U n ω)) m.P :=
      m.iIndepFun_step.comp (fun _ p ↦ ((m.env.alpha i * p.1 i).toNNReal, p.2 i)) fun _ ↦
        (continuous_real_toNNReal.measurable.comp
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
    have hEU_step_law : ∀ n, HasLaw (fun ω ↦ (E_unit n ω, U n ω)) (μE.prod μU) m.P := by
      intro n
      have hmp := measurePreserving_stepLaw_eval'' m.env i
      have hlaw_n : m.P.map (fun ω ↦ (m.stepWait n i ω, m.stepMark n i ω)) =
          (ProbabilityTheory.expMeasure (totalEventRate m.env i)).prod μU := by
        rw [← hmp.map_eq, ← (m.hasLaw_step n).map_eq, Measure.map_map hmp.measurable
          ((measurable_pi_iff.mpr fun j ↦ m.measurable_stepWait n j).prodMk
            (measurable_pi_iff.mpr fun j ↦ m.measurable_stepMark n j))]
        rfl
      refine ⟨(hE_meas n).prodMk (hU_meas n) |>.aemeasurable, ?_⟩
      have hφ : Measurable (fun x : ℝ ↦ (m.env.alpha i * x).toNNReal) :=
        continuous_real_toNNReal.measurable.comp (measurable_const.mul measurable_id)
      have hcomp : (fun ω ↦ (E_unit n ω, U n ω)) =
          Prod.map (fun x ↦ (m.env.alpha i * x).toNNReal) id ∘
            fun ω ↦ (m.stepWait n i ω, m.stepMark n i ω) := rfl
      rw [hcomp, ← Measure.map_map (hφ.prodMap measurable_id)
        ((m.measurable_stepWait n i).prodMk (m.measurable_stepMark n i)),
        hlaw_n, ← Measure.map_prod_map _ _ hφ measurable_id, Measure.map_id]
    have hE_law_1 : ∀ n, HasLaw (E_unit n) μE m.P := fun n ↦
      ⟨(hE_meas n).aemeasurable, by
        rw [show E_unit n = Prod.fst ∘ (fun ω ↦ (E_unit n ω, U n ω)) from rfl,
          ← Measure.map_map measurable_fst ((hE_meas n).prodMk (hU_meas n)),
          (hEU_step_law n).map_eq, Measure.map_fst_prod, measure_univ, one_smul]⟩
    have hmap_pair : m.P.map (fun ω ↦ (fun n ↦ E_unit n ω, fun n ↦ U n ω)) =
        (Measure.infinitePi (fun _ : ℕ ↦ μE)).prod (Measure.infinitePi (fun _ : ℕ ↦ μU)) := by
      let zip : (ℕ → ℝ≥0) × (ℕ → Sum E ℝ) → ℕ → ℝ≥0 × Sum E ℝ :=
        fun p n ↦ (p.1 n, p.2 n)
      have hzip_meas : Measurable zip :=
        measurable_pi_iff.mpr fun n ↦ ((measurable_pi_apply n).comp measurable_fst).prodMk
          ((measurable_pi_apply n).comp measurable_snd)
      have hcomp : (fun ω n ↦ (E_unit n ω, U n ω)) =
          zip ∘ fun ω ↦ (fun n ↦ E_unit n ω, fun n ↦ U n ω) := rfl
      have hzip_eq : (m.P.map (fun ω ↦ (fun n ↦ E_unit n ω, fun n ↦ U n ω))).map zip =
          Measure.infinitePi (fun _ : ℕ ↦ μE.prod μU) := by
        rw [Measure.map_map hzip_meas
          ((measurable_pi_iff.mpr hE_meas).prodMk (measurable_pi_iff.mpr hU_meas)),
          ← hcomp]
        exact (hEU_step_indep.hasLaw_infinitePi hEU_step_law
          (measurable_pi_iff.mpr fun n ↦ (hE_meas n).prodMk (hU_meas n)).aemeasurable).map_eq
      let unzip : (ℕ → ℝ≥0 × Sum E ℝ) → (ℕ → ℝ≥0) × (ℕ → Sum E ℝ) :=
        fun f ↦ (fun n ↦ (f n).1, fun n ↦ (f n).2)
      have hunzip_meas : Measurable unzip :=
        (measurable_pi_iff.mpr fun n ↦ measurable_fst.comp (measurable_pi_apply n)).prodMk
          (measurable_pi_iff.mpr fun n ↦ measurable_snd.comp (measurable_pi_apply n))
      have hleft : unzip ∘ zip = id := by ext ⟨f, g⟩ <;> rfl
      rw [← Measure.map_id (μ := m.P.map (fun ω ↦ (fun n ↦ E_unit n ω, fun n ↦ U n ω))),
        ← hleft, ← Measure.map_map hunzip_meas hzip_meas, hzip_eq]
      refine symm ?_
      rw [← Measure.map_id
          (μ := (Measure.infinitePi (fun _ : ℕ ↦ μE)).prod (Measure.infinitePi (fun _ : ℕ ↦ μU))),
        ← hleft, ← Measure.map_map hunzip_meas hzip_meas]
      congr 1
      refine Measure.eq_infinitePi (fun _ ↦ μE.prod μU) fun s t ht ↦ ?_
      rw [Measure.map_apply hzip_meas (MeasurableSet.pi s.countable_toSet fun n _ ↦ ht n)]
      let P_E : Measure (ℕ → ℝ≥0) := Measure.infinitePi (fun _ : ℕ ↦ μE)
      let P_U : Measure (ℕ → Sum E ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μU)
      have hset_eq : zip ⁻¹' Set.pi s t =
          ⋂ n ∈ s, {p : (ℕ → ℝ≥0) × (ℕ → Sum E ℝ) | (p.1 n, p.2 n) ∈ t n} := by
        ext p; simp [zip]
      have hbi : MeasurableSet
          (⋂ n ∈ s, {p : (ℕ → ℝ≥0) × (ℕ → Sum E ℝ) | (p.1 n, p.2 n) ∈ t n}) :=
        MeasurableSet.biInter s.countable_toSet fun n _ ↦
          (ht n).preimage (((measurable_pi_apply n).comp measurable_fst).prodMk
            ((measurable_pi_apply n).comp measurable_snd))
      rw [hset_eq, Measure.prod_apply hbi]
      have hslice : ∀ f : ℕ → ℝ≥0,
          (Measure.infinitePi (fun _ : ℕ ↦ μU))
            (Prod.mk f ⁻¹' ⋂ n ∈ s, {p : (ℕ → ℝ≥0) × (ℕ → Sum E ℝ) | (p.1 n, p.2 n) ∈ t n}) =
            ∏ n ∈ s, μU (Prod.mk (f n) ⁻¹' t n) := by
        intro f
        have hset_f : Prod.mk f ⁻¹'
            ⋂ n ∈ s, {p : (ℕ → ℝ≥0) × (ℕ → Sum E ℝ) | (p.1 n, p.2 n) ∈ t n} =
            Set.pi s fun n ↦ Prod.mk (f n) ⁻¹' t n := by ext g; simp
        have hmt : ∀ n ∈ s, MeasurableSet (Prod.mk (f n) ⁻¹' t n) := fun n _ ↦
          (ht n).preimage (measurable_const.prodMk measurable_id)
        rw [hset_f, Measure.infinitePi_pi _ hmt]
      simp_rw [hslice]
      have hind_E : iIndepFun (fun n (f : ℕ → ℝ≥0) ↦ μU (Prod.mk (f n) ⁻¹' t n)) P_E :=
        (ProbabilityTheory.iIndepFun_infinitePi fun _ : ℕ ↦ measurable_id).comp
          (fun n x ↦ μU (Prod.mk x ⁻¹' t n)) fun n ↦ measurable_measure_prodMk_left (ht n)
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ hind_E
        fun n ↦ (measurable_measure_prodMk_left (ht n)).comp (measurable_pi_apply n)]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      have hlaw_n : P_E.map (fun f : ℕ → ℝ≥0 ↦ f n) = μE := Measure.infinitePi_map_eval _ n
      rw [Measure.prod_apply (ht n), ← hlaw_n,
        lintegral_map (g := fun f : ℕ → ℝ≥0 ↦ f n) (measurable_measure_prodMk_left (ht n))
          (measurable_pi_apply n)]
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_iff.mpr hE_meas).aemeasurable
      (measurable_pi_iff.mpr hU_meas).aemeasurable,
      (hE_indep.hasLaw_infinitePi hE_law_1 (measurable_pi_iff.mpr hE_meas).aemeasurable).map_eq,
      (hU_indep.hasLaw_infinitePi (fun n ↦ m.hasLaw_stepMark n i)
        (measurable_pi_iff.mpr hU_meas).aemeasurable).map_eq]
    exact hmap_pair
  have hE_law : ∀ n, HasLaw (fun ω ↦ (E_unit n ω : ℝ)) (ProbabilityTheory.expMeasure 1) m.P := by
    intro n
    have hae_pos := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (m.hasLaw_stepWait n i)
    have hcongr : (fun ω ↦ (E_unit n ω : ℝ)) =ᵐ[m.P] fun ω ↦ m.env.alpha i * m.stepWait n i ω := by
      filter_upwards [hae_pos] with ω hω
      exact Real.coe_toNNReal _ (mul_nonneg hα.le hω.le)
    have hscale : HasLaw (fun ω ↦ m.env.alpha i * m.stepWait n i ω)
        (ProbabilityTheory.expMeasure 1) m.P := by
      have hg : Measurable (fun x : ℝ ↦ m.env.alpha i * x) := measurable_const.mul measurable_id
      have h1 : HasLaw (fun ω ↦ m.env.alpha i * m.stepWait n i ω)
          ((ProbabilityTheory.expMeasure (totalEventRate m.env i)).map (m.env.alpha i * ·)) m.P :=
        ⟨(measurable_const.mul (m.measurable_stepWait n i)).aemeasurable, by
          rw [show (fun ω ↦ m.env.alpha i * m.stepWait n i ω) =
              (fun x ↦ m.env.alpha i * x) ∘ m.stepWait n i from rfl,
            ← Measure.map_map hg (m.measurable_stepWait n i),
            (m.hasLaw_stepWait n i).map_eq]⟩
      rwa [TauCeti.Probability.expMeasure_map_const_mul hα, hrate_eq, div_self hα.ne'] at h1
    exact hscale.congr hcongr
  have hU_law : ∀ n, HasLaw (U n) (markMeasure m.env i) m.P := fun n ↦ m.hasLaw_stepMark n i
  have hPRM := TauCeti.Probability.isPoissonRandomMeasure_markedRenewalArrival
    hE_meas hE_indep hE_law hU_meas hU_indep hU_law hEU_indep
  let invα : ℝ≥0 := ⟨(m.env.alpha i)⁻¹, inv_nonneg.mpr hα.le⟩
  let ψ : ℝ≥0 × Sum E ℝ → ℝ≥0 × ℝ := fun p ↦ (invα * p.1, Sum.elim (fun _ ↦ 0) id p.2)
  have hψ_meas : Measurable ψ :=
    (measurable_const.mul measurable_fst).prodMk
      ((measurable_const.sumElim measurable_id).comp measurable_snd)
  have hPRM_map := hPRM.map hψ_meas
  have hae_eq :
      (fun ω ↦ ((TauCeti.Probability.markedRenewalArrivalMeasure E_unit U ω).map ψ)) =ᵐ[m.P]
      m.jumpPointMeasure i := by
    have hae_pos : ∀ᵐ ω ∂m.P, ∀ n : ℕ, 0 ≤ m.stepWait n i ω :=
      ae_all_iff.mpr fun n ↦ (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
        (m.hasLaw_stepWait n i)).mono fun _ h ↦ h.le
    have hae_inr : ∀ᵐ ω ∂m.P, ∀ n : ℕ, ∃ z : ℝ, m.stepMark n i ω = Sum.inr z := by
      refine ae_all_iff.mpr fun n ↦ ?_
      have hnull : m.P {ω | ¬ ∃ z : ℝ, m.stepMark n i ω = Sum.inr z} = 0 := by
        have hset : {ω | ¬ ∃ z : ℝ, m.stepMark n i ω = Sum.inr z} =
            (m.stepMark n i) ⁻¹' (range Sum.inl) := by
          ext ω; cases h : m.stepMark n i ω <;> simp [h]
        rw [hset, ← Measure.map_apply (m.measurable_stepMark n i) measurableSet_range_inl,
          (m.hasLaw_stepMark n i).map_eq, hmark_eq,
          Measure.map_apply measurable_inr measurableSet_range_inl]
        have hpre_empty : (Sum.inr : ℝ → Sum E ℝ) ⁻¹' range Sum.inl = ∅ := by ext; simp
        rw [hpre_empty, measure_empty]
      exact ae_iff.mpr hnull
    filter_upwards [hae_pos, hae_inr] with ω hpos hinr
    rw [TauCeti.Probability.markedRenewalArrivalMeasure_def,
      Measure.map_sum hψ_meas.aemeasurable, jumpPointMeasure_def]
    congr 1; ext n
    rw [Measure.map_dirac' hψ_meas]
    obtain ⟨z, hz⟩ := hinr n
    have hreg : m.regimeAtStep i n ω = i := Subsingleton.elim _ _
    rw [m.stepJumpMeasure_inr i n ω (by rwa [hreg])]
    congr 1
    have ht_eq : invα * TauCeti.Probability.arrival E_unit (n + 1) ω =
      m.arrivalTime i (n + 1) ω := by
      have hind : ∀ k : ℕ, invα * TauCeti.Probability.arrival E_unit k ω = m.arrivalTime i k ω := by
        intro k; induction k with
        | zero => simp [TauCeti.Probability.arrival_zero, m.arrivalTime_def, clockRec_zero]
        | succ k ih =>
          rw [TauCeti.Probability.arrival_succ, mul_add, ih, m.arrivalTime_def, m.arrivalTime_def,
            clockRec_succ, clockNext_def]
          have hreg_k : (clockRec i (fun r j ↦ m.stepWait r j ω)
              (fun r j ↦ m.stepMark r j ω) k).1 = i := Subsingleton.elim _ _
          rw [hreg_k]; dsimp only; congr 1
          ext
          rw [NNReal.coe_mul, show (invα : ℝ) = (m.env.alpha i)⁻¹ from rfl,
            Real.coe_toNNReal _ (mul_nonneg hα.le (hpos k)),
            Real.coe_toNNReal _ (hpos k), inv_mul_cancel_left₀ hα.ne']
      exact hind (n + 1)
    simp only [ψ, U, hz, Sum.elim_inr, id_eq, ht_eq]
  have hPRM_congr := hPRM_map.congr (measurable_jumpPointMeasure m i) hae_eq
  have hint_eq : ((TauCeti.nnvolume.prod (markMeasure m.env i)).map ψ) =
      ENNReal.ofReal (m.env.alpha i) • (TauCeti.nnvolume.prod (m.env.jumpDist i)) := by
    have hmap_prod : ((TauCeti.nnvolume.prod (markMeasure m.env i)).map ψ) =
        (TauCeti.nnvolume.map (fun t : ℝ≥0 ↦ invα * t)).prod
          ((markMeasure m.env i).map (Sum.elim (fun _ ↦ 0) id)) :=
      (Measure.map_prod_map TauCeti.nnvolume (markMeasure m.env i)
        (measurable_const.mul measurable_id) (measurable_const.sumElim measurable_id)).symm
    have hmap_nn : TauCeti.nnvolume.map (fun t : ℝ≥0 ↦ invα * t) =
        ENNReal.ofReal (m.env.alpha i) • TauCeti.nnvolume := by
      ext S hS
      rw [Measure.map_apply (f := fun t : ℝ≥0 ↦ invα * t)
          (measurable_const.mul measurable_id) hS,
        smul_apply, smul_eq_mul, TauCeti.nnvolume_apply, TauCeti.nnvolume_apply]
      have himg : NNReal.toReal '' ((fun t : ℝ≥0 ↦ invα * t) ⁻¹' S) =
          (fun x : ℝ ↦ (m.env.alpha i)⁻¹ * x) ⁻¹' (NNReal.toReal '' S) := by
        ext x; simp only [mem_image, mem_preimage]
        constructor
        · rintro ⟨t, ht, rfl⟩; refine ⟨invα * t, ht, ?_⟩; exact NNReal.coe_mul invα t
        · rintro ⟨t, htS, hxy⟩
          have hx_nn : 0 ≤ x :=
            nonneg_of_mul_nonneg_right (hxy ▸ t.coe_nonneg) (inv_pos.mpr hα)
          refine ⟨x.toNNReal, ?_, Real.coe_toNNReal x hx_nn⟩
          have ht_eq : invα * x.toNNReal = t := by
            ext; rw [NNReal.coe_mul, Real.coe_toNNReal x hx_nn]; exact hxy.symm
          rwa [ht_eq]
      rw [himg, Real.volume_preimage_mul_left (inv_ne_zero hα.ne'), inv_inv,
        abs_of_pos hα]
    have hmap_mk : (markMeasure m.env i).map (Sum.elim (fun _ ↦ 0) id) = m.env.jumpDist i := by
      rw [hmark_eq, Measure.map_map (measurable_const.sumElim measurable_id) measurable_inr]
      have hcomp : (Sum.elim (fun _ : E ↦ (0 : ℝ)) id) ∘ (Sum.inr : ℝ → Sum E ℝ) = id := by
        ext z; rfl
      rw [hcomp, Measure.map_id]
    have hsmul_prod : (ENNReal.ofReal (m.env.alpha i) • TauCeti.nnvolume).prod (m.env.jumpDist i) =
        ENNReal.ofReal (m.env.alpha i) • (TauCeti.nnvolume.prod (m.env.jumpDist i)) := by
      ext U hU
      rw [smul_apply, Measure.prod_apply hU, Measure.prod_apply hU,
        lintegral_smul_measure, smul_eq_mul]
    rw [hmap_prod, hmap_nn, hmap_mk, hsmul_prod]
  rwa [hint_eq] at hPRM_congr


end RandomEnvModel

end Papers.arxiv_2608_06565
