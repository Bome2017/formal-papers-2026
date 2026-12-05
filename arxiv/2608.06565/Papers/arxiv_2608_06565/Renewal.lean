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

public import Papers.arxiv_2608_06565.PathRenewal

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Process.HittingTime
import Mathlib.Probability.ProductMeasure

/-!
# First-Event Renewal Identity for the Survival Probability

This module proves monotonicity and Borel measurability of the coupling operator applied to the
survival probability (`monotone_couplingOperator`, `measurable_couplingOperator`) and establishes
the first-event renewal identity (`survivalProb_eq_integral_firstEvent`) together with its
exponentially killed integral representation (`survivalProb_eq_integral_killed_coupling`) under
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06565

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

section CouplingMonotone

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

private lemma integrable_jump_survivalProb (m : RandomEnvModel E Ω) (i : E) (u : ℝ) :
    Integrable
      (fun z ↦ Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ m.survivalProb i (u + z)) z)
      (m.env.jumpDist i) := by
  have : IsProbabilityMeasure (m.env.jumpDist i) := m.env.isProb_jumpDist i
  refine Integrable.of_bound (((m.measurable_survivalProb i).comp
    (measurable_const.add measurable_id)).indicator (measurableSet_lt measurable_const
      (measurable_const.add measurable_id))).aestronglyMeasurable
    1 (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : 0 < u + z
  · rw [Set.indicator_of_mem hz, Real.norm_eq_abs,
      abs_of_nonneg (m.bounds_survivalProb i (u + z)).1]
    exact (m.bounds_survivalProb i (u + z)).2
  · rw [Set.indicator_of_notMem hz, norm_zero]; exact zero_le_one

/-- Monotonicity of `couplingOperator m.env m.survivalProb i` on `ℝ`. -/
theorem monotone_couplingOperator (m : RandomEnvModel E Ω) (i : E) :
    Monotone (couplingOperator m.env m.survivalProb i) := by
  intro u v huv; simp only [couplingOperator_apply]
  refine add_le_add (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
    (m.monotone_survivalProb j huv)
    (m.env.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hj).symm))
    (mul_le_mul_of_nonneg_left ?_ (m.env.alpha_pos i).le)
  simp only [jumpConvolutionTerm_apply]
  refine integral_mono (integrable_jump_survivalProb m i u) (integrable_jump_survivalProb m i v)
    fun z ↦ ?_
  by_cases hzu : 0 < u + z
  · rw [Set.indicator_of_mem hzu, Set.indicator_of_mem (by linarith : 0 < v + z)]
    exact m.monotone_survivalProb i (by linarith)
  · rw [Set.indicator_of_notMem hzu]
    exact Set.indicator_nonneg (fun z' _ ↦ (m.bounds_survivalProb i (v + z')).1) z

/-- Borel measurability of `couplingOperator m.env m.survivalProb i`. -/
theorem measurable_couplingOperator (m : RandomEnvModel E Ω) (i : E) :
    Measurable (couplingOperator m.env m.survivalProb i) :=
  (monotone_couplingOperator m i).measurable

private lemma bounds_couplingOperator_survivalProb (m : RandomEnvModel E Ω) (i : E) (u : ℝ) :
    0 ≤ couplingOperator m.env m.survivalProb i u ∧
      couplingOperator m.env m.survivalProb i u ≤ totalEventRate m.env i := by
  have : IsProbabilityMeasure (m.env.jumpDist i) := m.env.isProb_jumpDist i
  rw [couplingOperator_apply, totalEventRate_eq_sum]
  refine ⟨add_nonneg (Finset.sum_nonneg fun j hj ↦ mul_nonneg
      (m.env.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hj).symm)
      (m.bounds_survivalProb j u).1) (mul_nonneg (m.env.alpha_pos i).le
      (jumpConvolutionTerm_nonneg (fun x _ ↦ (m.bounds_survivalProb i x).1)
        (m.env.jumpDist i) u)),
    add_le_add (Finset.sum_le_sum fun j hj ↦ by
      have hq := m.env.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hj).symm
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (m.bounds_survivalProb j u).2 hq) ?_⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (jumpConvolutionTerm_le_one (fun x _ ↦ (m.bounds_survivalProb i x).2) (m.env.jumpDist i) u)
    (m.env.alpha_pos i).le

end CouplingMonotone

section PathSpaceMeasurability

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

omit [Fintype E] [DecidableEq E] in
private lemma measurable_by_regime' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Finite E] (f : E → α → β) (hf : ∀ j, Measurable (f j)) {g : α → E} (hg : Measurable g) :
    Measurable (fun a ↦ f (g a) a) := by
  have : Countable E := Finite.to_countable
  intro S hS
  have hpre : (fun a ↦ f (g a) a) ⁻¹' S = ⋃ j : E, ({a | g a = j} ∩ (f j ⁻¹' S)) := by
    ext a; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨g a, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
  rw [hpre]; exact MeasurableSet.iUnion fun j ↦ (hg (measurableSet_singleton j)).inter (hf j hS)

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] in
private lemma measurable_affineDiffusionPath_gen {α : Type*} [MeasurableSpace α] (a c σ : ℝ)
    {u : α → ℝ} (hu : Measurable u) {w : α → ℝ≥0 → ℝ}
    (hw_eval : Measurable (Function.uncurry fun (x : α) (r : ℝ) ↦ w x r.toNNReal))
    {t : α → ℝ≥0} (ht : Measurable t) (hw_t : Measurable (fun x ↦ w x (t x))) :
    Measurable (fun x ↦ affineDiffusionPath a c σ (u x) (w x) (t x)) := by
  have hH : Measurable (Function.uncurry fun (x : α) (r : ℝ) ↦
      (affineExpFactorPath a σ (w x) r.toNNReal)⁻¹) := by
    simp only [affineExpFactorPath_apply]
    exact (Real.continuous_exp.measurable.comp ((measurable_const.mul
      (NNReal.continuous_coe.measurable.comp (continuous_real_toNNReal.measurable.comp
        measurable_snd))).add (measurable_const.mul hw_eval))).inv
  have hexp : Measurable (fun x ↦ affineExpFactorPath a σ (w x) (t x)) := by
    simp only [affineExpFactorPath_apply]
    exact Real.continuous_exp.measurable.comp
      ((measurable_const.mul (NNReal.continuous_coe.measurable.comp ht)).add
        (measurable_const.mul hw_t))
  simp_rw [affineDiffusionPath_apply]
  exact hexp.mul (hu.add (measurable_const.mul (measurable_intervalIntegral_zero
    (NNReal.continuous_coe.measurable.comp ht) (fun _ ↦ NNReal.coe_nonneg _) hH)))

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] in
private lemma measurable_shiftedDiffusion_at (a c σ : ℝ) (s : ℝ≥0) :
    Measurable (fun q : ℝ × ℝ≥0 × C(ℝ≥0, ℝ) ↦
      affineDiffusionPath a c σ q.1 (shiftW q.2.1 q.2.2) s) :=
  measurable_affineDiffusionPath_gen (α := ℝ × ℝ≥0 × C(ℝ≥0, ℝ)) a c σ
    (u := Prod.fst) measurable_fst (w := fun q r ↦ shiftW q.2.1 q.2.2 r)
    (Continuous.measurable (by simp only [shiftW_apply]; fun_prop))
    (t := fun _ ↦ s) measurable_const
    (Continuous.measurable (by simp only [shiftW_apply]; fun_prop))

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] in
private lemma measurable_affineDiffusionPath_eval (a c σ u : ℝ) :
    Measurable (fun p : C(ℝ≥0, ℝ) × ℝ ↦
      affineDiffusionPath a c σ u (fun r ↦ p.1 r) p.2.toNNReal) :=
  measurable_affineDiffusionPath_gen (α := C(ℝ≥0, ℝ) × ℝ) a c σ
    (u := fun _ ↦ u) measurable_const (w := fun p r ↦ p.1 r)
    (continuous_eval.comp
      (continuous_fst.fst.prodMk (continuous_real_toNNReal.comp continuous_snd))).measurable
    (t := fun p ↦ p.2.toNNReal) (continuous_real_toNNReal.measurable.comp measurable_snd)
    (continuous_eval.comp (continuous_fst.prodMk
      (continuous_real_toNNReal.comp continuous_snd))).measurable

private def nonExpEvent (env : RegimeEnv E) (i : E) : Set (PathSpace E) :=
  {p | Tendsto (fun n ↦ (stepRec env i 0 p.1 (waitsOf p.2) (marksOf p.2) n).2.1) atTop atTop}

private lemma measurableSet_nonExpEvent (env : RegimeEnv E) (i : E) :
    MeasurableSet (nonExpEvent env i) := by
  have heq : nonExpEvent env i = ⋂ N : ℕ, ⋃ n : ℕ,
      {p : PathSpace E | (N : ℝ≥0) ≤
        (stepRec env i 0 p.1 (waitsOf p.2) (marksOf p.2) n).2.1} := by
    ext p; simp only [nonExpEvent, mem_ofPred_eq, mem_iInter, mem_iUnion, tendsto_atTop_atTop]
    refine ⟨fun hp N ↦ (hp N).imp fun n hn ↦ hn n le_rfl, fun hp b ↦ ?_⟩
    rcases hp ⌈(b : ℝ)⌉₊ with ⟨n, hn⟩
    exact ⟨n, fun k hk ↦ (NNReal.coe_le_coe.mp (Nat.le_ceil (b : ℝ))).trans
      (hn.trans (stepRec_mono_time env i 0 p.1 (waitsOf p.2) (marksOf p.2) hk))⟩
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
    measurableSet_le measurable_const
      (measurable_fst.comp (measurable_snd.comp (measurable_stepRec env i 0 n)))

private def stepPosEvent (env : RegimeEnv E) (i : E) (u : ℝ) (k : ℕ) : Set (PathSpace E) :=
  {p | let st := stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) k
    ∀ s : ℝ≥0, s < (waitsOf p.2 k st.1).toNNReal →
      0 < affineDiffusionPath (env.a st.1) (env.c st.1) (env.sigma st.1)
        st.2.2.2 (shiftW st.2.1 p.1) s}

private lemma continuous_shiftW (τ : ℝ≥0) (w : C(ℝ≥0, ℝ)) : Continuous (shiftW τ w) := by
  simp only [shiftW_def]
  exact (w.continuous.comp (continuous_const.add continuous_id)).sub continuous_const

private lemma measurableSet_stepPosEvent (env : RegimeEnv E) (i : E) (u : ℝ) (k : ℕ) :
    MeasurableSet (stepPosEvent env i u k) := by
  let st : PathSpace E → E × ℝ≥0 × ℝ × ℝ :=
    fun p ↦ stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) k
  have hst : Measurable st := measurable_stepRec env i u k
  have hi : Measurable (fun p ↦ (st p).1) := measurable_fst.comp hst
  let δ : PathSpace E → ℝ≥0 := fun p ↦ (waitsOf p.2 k (st p).1).toNNReal
  have hδ : Measurable δ := continuous_real_toNNReal.measurable.comp
    (measurable_by_regime' (fun j (p : PathSpace E) ↦ waitsOf p.2 k j)
      (fun j ↦ by
        simp_rw [waitsOf_apply]
        exact (measurable_pi_apply j).comp
          (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd))) hi)
  let evalAt : ℝ≥0 → PathSpace E → ℝ := fun s p ↦
    affineDiffusionPath (env.a (st p).1) (env.c (st p).1) (env.sigma (st p).1)
      (st p).2.2.2 (shiftW (st p).2.1 p.1) s
  have heval : ∀ s : ℝ≥0, Measurable (evalAt s) := fun s ↦
    measurable_by_regime' (fun j (p : PathSpace E) ↦
        affineDiffusionPath (env.a j) (env.c j) (env.sigma j)
          (st p).2.2.2 (shiftW (st p).2.1 p.1) s)
      (fun j ↦ (measurable_shiftedDiffusion_at (env.a j) (env.c j) (env.sigma j) s).comp
        ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hst))).prodMk
          ((measurable_fst.comp (measurable_snd.comp hst)).prodMk measurable_fst))) hi
  have heq : stepPosEvent env i u k =
      {p | δ p = 0} ∪ ⋂ m : ℕ, ⋃ M : ℕ, ⋂ a : ℕ, ⋂ b : ℕ,
        ({p | (a : ℝ≥0) / (b + 1) ≤ δ p * m / (m + 1)}ᶜ ∪
          {p | (1 : ℝ) / (M + 1) ≤ evalAt ((a : ℝ≥0) / (b + 1)) p}) := by
    ext p
    have hiff := continuous_pos_lt_iff
      (continuous_affineDiffusionPath (env.a (st p).1) (env.c (st p).1) (env.sigma (st p).1)
        (st p).2.2.2 (continuous_shiftW (st p).2.1 p.1)) (δ p)
    simp only [stepPosEvent, mem_ofPred_eq, mem_union, mem_iInter, mem_iUnion, mem_compl_iff]
      at hiff ⊢
    simpa [δ, evalAt, imp_iff_not_or] using hiff
  rw [heq]
  exact (hδ (measurableSet_singleton 0)).union (MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_le measurable_const
        ((hδ.mul measurable_const).div measurable_const)).compl.union
        (measurableSet_le measurable_const (heval _)))

private def survMeasEvent (env : RegimeEnv E) (i : E) (u : ℝ) : Set (PathSpace E) :=
  nonExpEvent env i ∩ ⋂ k : ℕ, stepPosEvent env i u k

private lemma measurableSet_survMeasEvent (env : RegimeEnv E) (i : E) (u : ℝ) :
    MeasurableSet (survMeasEvent env i u) :=
  (measurableSet_nonExpEvent env i).inter
    (MeasurableSet.iInter (measurableSet_stepPosEvent env i u))

omit [MeasurableSingletonClass E] in
private def survInd (env : RegimeEnv E) (i : E) (u : ℝ) : PathSpace E → ℝ :=
  (survMeasEvent env i u).indicator (fun _ ↦ (1 : ℝ))

private lemma integrable_survInd_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (env : RegimeEnv E) (i : E) (u : ℝ) {f : α → PathSpace E}
    (hf : Measurable f) : Integrable (fun x ↦ survInd env i u (f x)) μ :=
  Integrable.of_bound ((measurable_const.indicator
    (measurableSet_survMeasEvent env i u)).comp hf).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      dsimp only [survInd]
      by_cases hx : f x ∈ survMeasEvent env i u
      · rw [Set.indicator_of_mem hx, norm_one]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact zero_le_one)

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
private lemma mem_survMeasEvent_iff_of_mem_nonExp {env : RegimeEnv E} {i : E} {u : ℝ}
    {p : PathSpace E} (hp : p ∈ nonExpEvent env i) :
    p ∈ survMeasEvent env i u ↔
      ∀ t : ℝ≥0, 0 < capitalPath env i u p.1 (waitsOf p.2) (marksOf p.2) t := by
  constructor
  · intro hmem t
    have hfind : ∃ m : ℕ,
        t < (stepRec env i 0 p.1 (waitsOf p.2) (marksOf p.2) (m + 1)).2.1 := by
      rcases tendsto_atTop_atTop.mp hp (t + 1) with ⟨m, hm⟩
      exact ⟨m, (lt_add_one t).trans_le ((hm m le_rfl).trans
        (stepRec_mono_time env i 0 p.1 (waitsOf p.2) (marksOf p.2) (Nat.le_succ m)))⟩
    classical
    let k := Nat.find hfind
    have hlt_0 := Nat.find_spec hfind
    have hle_0 : (stepRec env i 0 p.1 (waitsOf p.2) (marksOf p.2) k).2.1 ≤ t := by
      cases hk0 : k with
      | zero => simp [stepRec_zero]
      | succ m => exact not_lt.mp (Nat.find_min hfind (show m < Nat.find hfind by
          change m < k; omega))
    have hle : (stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) k).2.1 ≤ t := by
      rwa [(stepRec_sub env i u 0 p.1 (waitsOf p.2) (marksOf p.2) k).2.1]
    have hlt : t < (stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) (k + 1)).2.1 := by
      rwa [(stepRec_sub env i u 0 p.1 (waitsOf p.2) (marksOf p.2) (k + 1)).2.1]
    have hk := (stepIdx_eq_some_iff env i u p.1 (waitsOf p.2) (marksOf p.2) t k).mpr ⟨hle, hlt⟩
    rw [capitalPath_def, hk]
    refine mem_iInter.mp hmem.2 k (t - (stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) k).2.1) ?_
    rw [stepRec_succ, stepNext_def] at hlt; exact (tsub_lt_iff_left hle).mpr hlt
  · intro hpos; refine ⟨hp, mem_iInter.mpr fun k s hs ↦ ?_⟩
    let st := stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) k
    have hlt : st.2.1 + s < (stepRec env i u p.1 (waitsOf p.2) (marksOf p.2) (k + 1)).2.1 := by
      rw [stepRec_succ, stepNext_def]; exact add_lt_add_right hs st.2.1
    have hk := (stepIdx_eq_some_iff env i u p.1 (waitsOf p.2) (marksOf p.2) (st.2.1 + s) k).mpr
      ⟨le_self_add, hlt⟩
    have ht := hpos (st.2.1 + s); rw [capitalPath_def, hk] at ht
    simpa only [st, add_tsub_cancel_left] using ht

private lemma measurable_jointMap [MeasurableSpace Ω] (m : RandomEnvModel E Ω) :
    Measurable (jointMap m) := by
  have hW_meas : ∀ t, Measurable (m.W t) := fun t ↦ (m.hW.adapted t).mono (m.ℱ.le t) le_rfl
  rw [show jointMap m = fun ω ↦ (continuousPath m.W_cont ω, stepSeq m ω) from
    funext (jointMap_def m)]
  exact (measurable_continuousPath hW_meas m.W_cont).prodMk (measurable_stepSeq m)

private lemma survivalProb_eq_integral_survMeasEvent [MeasurableSpace Ω] (m : RandomEnvModel E Ω)
    (i : E) (u : ℝ) :
    m.survivalProb i u = ∫ p, survInd m.env i u p ∂(pathSpaceMeasure m.env) := by
  have : IsProbabilityMeasure m.P := m.isProb
  have : IsProbabilityMeasure (pathSpaceMeasure m.env) :=
    isProbabilityMeasure_pathSpaceMeasure m.env
  have hae : ({ω | m.ruinTime i u ω = ⊤} : Set Ω) =ᵐ[m.P]
      ((jointMap m) ⁻¹' survMeasEvent m.env i u) := by
    filter_upwards [m.ae_tendsto_arrivalTime_atTop i] with ω hω
    have h1 : (⇑(jointMap m ω).1 : ℝ≥0 → ℝ) = (m.W · ω) := by ext t; rw [jointMap_def]; simp
    have h2 : waitsOf (jointMap m ω).2 = fun k j ↦ m.stepWait k j ω := by
      ext k j; rw [jointMap_def]; simp [stepSeq_def]
    have h3 : marksOf (jointMap m ω).2 = fun k j ↦ m.stepMark k j ω := by
      ext k j; rw [jointMap_def]; simp [stepSeq_def]
    have hp : jointMap m ω ∈ nonExpEvent m.env i := by
      simp only [nonExpEvent, mem_ofPred_eq, h1, h2, h3]
      simpa only [← m.arrivalTime_eq_stepRec i 0 _ ω] using hω
    simp only [mem_preimage, m.ruinTime_eq_top_iff, m.capitalProcess_def]
    rw [← h1, ← h2, ← h3]
    exact (mem_survMeasEvent_iff_of_mem_nonExp hp).symm
  rw [m.survivalProb_apply, measureReal_def, measure_congr hae,
    ← Measure.map_apply (measurable_jointMap m) (measurableSet_survMeasEvent m.env i u),
    map_jointMap_eq_pathSpaceMeasure m, ← measureReal_def, survInd,
    integral_indicator_const (1 : ℝ) (measurableSet_survMeasEvent m.env i u),
    smul_eq_mul, mul_one]

end PathSpaceMeasurability

section FactorizationAndGluing

private def seqEquiv (E : Type*) [MeasurableSpace E] :
    ((E → ℝ) × (E → Sum E ℝ)) × SeqSpace E ≃ᵐ SeqSpace E where
  toFun p n := match n with | 0 => p.1 | k + 1 => p.2 k
  invFun s := (s 0, fun k ↦ s (k + 1))
  left_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  right_inv _ := funext fun n ↦ match n with | 0 => rfl | _ + 1 => rfl
  measurable_toFun := measurable_pi_iff.mpr fun n ↦ match n with
    | 0 => measurable_fst | k + 1 => (measurable_pi_apply k).comp measurable_snd
  measurable_invFun :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

omit [MeasurableSingletonClass E] in
private def killingPath (env : RegimeEnv E) (i : E) (u : ℝ) (γ : C(ℝ≥0, ℝ)) : WithTop ℝ≥0 :=
  affineKillingTime (env.a i) (env.c i) (env.sigma i) u (fun r γ' ↦ γ' r) γ

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
private lemma measurable_killingPath (env : RegimeEnv E) (i : E) (u : ℝ) :
    Measurable (killingPath env i u) :=
  measurable_affineKillingTime (env.a i) (env.c i) (env.sigma i) u
    ContinuousMap.measurable_eval fun γ ↦ γ.continuous

omit [MeasurableSingletonClass E] in
private lemma measurePreserving_seqEquiv (env : RegimeEnv E) :
    MeasurePreserving (seqEquiv E) ((stepLaw env).prod (stepSeqMeasure env))
      (stepSeqMeasure env) := by
  have : IsProbabilityMeasure (stepLaw env) := isProbabilityMeasure_stepLaw env
  have : IsProbabilityMeasure (stepSeqMeasure env) := isProbabilityMeasure_stepSeqMeasure env
  refine ⟨(seqEquiv E).measurable, ?_⟩
  rw [stepSeqMeasure_def]
  refine Measure.eq_infinitePi (fun _ ↦ stepLaw env) fun S T hT ↦ ?_
  rw [Measure.map_apply (seqEquiv E).measurable
    (MeasurableSet.pi S.countable_toSet fun n _ ↦ hT n)]
  let S' : Finset ℕ := S.preimage Nat.succ (fun _ _ _ _ h ↦ Nat.succ.inj h)
  have hmem_S' : ∀ k, k ∈ S' ↔ k + 1 ∈ S := fun _ ↦ Finset.mem_preimage
  have hpre : seqEquiv E ⁻¹' Set.pi S T =
      (if (0 : ℕ) ∈ S then T 0 else univ) ×ˢ Set.pi S' (fun k ↦ T (k + 1)) := by
    ext ⟨s₀, sTail⟩; simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, hmem_S']
    refine ⟨fun h ↦ ⟨?_, fun k hk ↦ h (k + 1) hk⟩, fun ⟨h0, htail⟩ n hn ↦ ?_⟩
    · by_cases h0 : (0 : ℕ) ∈ S
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn)]; exact h 0 h0
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h0)]; trivial
    · cases n with
      | zero => rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hn hc)] at h0; exact h0
      | succ k => exact htail k hn
  rw [hpre, Measure.prod_prod, ← stepSeqMeasure_def, stepSeqMeasure_def,
    Measure.infinitePi_pi (fun _ ↦ stepLaw env) (fun k _ ↦ hT (k + 1))]
  have himg : S'.image Nat.succ = S.erase 0 := by
    ext n; simp only [Finset.mem_image, Finset.mem_erase, hmem_S']
    exact ⟨fun ⟨k, hk, heq⟩ ↦ heq ▸ ⟨Nat.succ_ne_zero k, hk⟩, fun ⟨hn0, hn⟩ ↦ by
      cases n with | zero => exact absurd rfl hn0 | succ k => exact ⟨k, hn, rfl⟩⟩
  have hinj : ∀ k ∈ S', ∀ l ∈ S', k + 1 = l + 1 → k = l := fun _ _ _ _ h ↦ Nat.succ.inj h
  have hprod_eq : ∏ k ∈ S', stepLaw env (T (k + 1)) = ∏ n ∈ S.erase 0, stepLaw env (T n) := by
    rw [← himg, Finset.prod_image (f := fun n ↦ stepLaw env (T n)) hinj]
  by_cases h0 : (0 : ℕ) ∈ S
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn), hprod_eq,
      Finset.mul_prod_erase S (fun n ↦ stepLaw env (T n)) h0]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h0), measure_univ, one_mul, hprod_eq,
      Finset.erase_eq_of_notMem h0]

omit [MeasurableSingletonClass E] in
private lemma measurePreserving_stepLaw_eval (env : RegimeEnv E) (i : E) :
    MeasurePreserving (fun s₀ : (E → ℝ) × (E → Sum E ℝ) ↦ (s₀.1 i, s₀.2 i)) (stepLaw env)
      ((ProbabilityTheory.expMeasure (totalEventRate env i)).prod (markMeasure env i)) := by
  have : ∀ j, IsProbabilityMeasure (ProbabilityTheory.expMeasure (totalEventRate env j)) :=
    fun j ↦ isProbabilityMeasure_expMeasure (totalEventRate_pos env j)
  have : ∀ j, IsProbabilityMeasure (markMeasure env j) :=
    fun j ↦ isProbabilityMeasure_markMeasure env j
  rw [stepLaw_def]
  exact (measurePreserving_eval _ i).prod (measurePreserving_eval _ i)

omit [Fintype E] [DecidableEq E] [MeasurableSingletonClass E] in
private def constSeq (t₀ : ℝ) (m₀ : Sum E ℝ) (sTail : SeqSpace E) : SeqSpace E :=
  seqEquiv E ((fun _ ↦ t₀, fun _ ↦ m₀), sTail)

omit [Fintype E] [DecidableEq E] [MeasurableSingletonClass E] in
private lemma measurable_constSeq :
    Measurable (fun p : (ℝ × Sum E ℝ) × SeqSpace E ↦ constSeq p.1.1 p.1.2 p.2) :=
  (seqEquiv E).measurable.comp
    ((((measurable_pi_iff.mpr fun _ ↦ measurable_fst).comp measurable_fst).prodMk
      ((measurable_pi_iff.mpr fun _ ↦ measurable_snd).comp measurable_fst)).prodMk measurable_snd)

omit [MeasurableSingletonClass E] in
private lemma survInd_congr_zero_coord (env : RegimeEnv E) (i : E) (u : ℝ)
    (w : C(ℝ≥0, ℝ)) (s₀ : (E → ℝ) × (E → Sum E ℝ)) (sTail : SeqSpace E) :
    survInd env i u (w, seqEquiv E (s₀, sTail)) =
      survInd env i u (w, constSeq (s₀.1 i) (s₀.2 i) sTail) := by
  let s₁ := seqEquiv E (s₀, sTail)
  let s₂ := constSeq (s₀.1 i) (s₀.2 i) sTail
  have hw0 : waitsOf s₁ 0 i = waitsOf s₂ 0 i := by simp [s₁, s₂, constSeq, seqEquiv]
  have hm0 : marksOf s₁ 0 i = marksOf s₂ 0 i := by simp [s₁, s₂, constSeq, seqEquiv]
  have hw_succ : ∀ k, waitsOf s₁ (k + 1) = waitsOf s₂ (k + 1) :=
    fun k ↦ by ext j; simp [s₁, s₂, constSeq, seqEquiv]
  have hm_succ : ∀ k, marksOf s₁ (k + 1) = marksOf s₂ (k + 1) :=
    fun k ↦ by ext j; simp [s₁, s₂, constSeq, seqEquiv]
  have hstep : ∀ v n, stepRec env i v w (waitsOf s₁) (marksOf s₁) n =
      stepRec env i v w (waitsOf s₂) (marksOf s₂) n :=
    fun v n ↦ stepRec_congr_zero_coord env i v w hw0 hm0 hw_succ hm_succ n
  have hev : (w, s₁) ∈ survMeasEvent env i u ↔ (w, s₂) ∈ survMeasEvent env i u := by
    have hnonexp : (w, s₁) ∈ nonExpEvent env i ↔ (w, s₂) ∈ nonExpEvent env i := by
      simp only [nonExpEvent, mem_ofPred_eq, hstep 0]
    have hpos : ∀ k, (w, s₁) ∈ stepPosEvent env i u k ↔ (w, s₂) ∈ stepPosEvent env i u k := by
      intro k; cases k with
      | zero => simp only [stepPosEvent, mem_ofPred_eq, stepRec_zero, hw0]
      | succ m => simp only [stepPosEvent, mem_ofPred_eq, hstep u (m + 1), hw_succ m]
    simp only [survMeasEvent, mem_inter_iff, mem_iInter]
    exact and_congr hnonexp (forall_congr' hpos)
  dsimp only [survInd]
  by_cases hw : (w, s₁) ∈ survMeasEvent env i u
  · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hev.mp hw)]
  · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (fun h ↦ hw (hev.mpr h))]

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] in
private lemma ae_eval_zero_canonicalWienerMeasure :
    ∀ᵐ γ ∂canonicalWienerMeasure, γ 0 = 0 := by
  have hlaw := isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw_eval 0
  rw [ae_iff, show {γ : C(ℝ≥0, ℝ) | ¬ γ 0 = 0} = (fun γ ↦ γ 0) ⁻¹' ({(0 : ℝ)}ᶜ) from rfl,
    ← Measure.map_apply (ContinuousMap.measurable_eval 0) (measurableSet_singleton (0 : ℝ)).compl,
    hlaw.map_eq, gaussianReal_zero_var]
  simp

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
private lemma ae_ne_killingTime_expMeasure_prod_canonicalWienerMeasure (env : RegimeEnv E)
    (i : E) (u : ℝ) :
    ∀ᵐ p ∂((ProbabilityTheory.expMeasure (totalEventRate env i)).prod canonicalWienerMeasure),
      (p.1.toNNReal : WithTop ℝ≥0) ≠ killingPath env i u p.2 := by
  let μ := ProbabilityTheory.expMeasure (totalEventRate env i)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure (totalEventRate_pos env i)
  have hset : MeasurableSet
      {p : ℝ × C(ℝ≥0, ℝ) | (p.1.toNNReal : WithTop ℝ≥0) = killingPath env i u p.2} := by
    have hL : Measurable (fun p : ℝ × C(ℝ≥0, ℝ) ↦ (p.1.toNNReal : WithTop ℝ≥0)) :=
      WithTop.measurable_coe.comp (continuous_real_toNNReal.measurable.comp measurable_fst)
    have hR : Measurable (fun p : ℝ × C(ℝ≥0, ℝ) ↦ killingPath env i u p.2) :=
      (measurable_killingPath env i u).comp measurable_snd
    rw [show {p : ℝ × C(ℝ≥0, ℝ) | (p.1.toNNReal : WithTop ℝ≥0) = killingPath env i u p.2} =
        {p | (p.1.toNNReal : WithTop ℝ≥0) ≤ killingPath env i u p.2} ∩
          {p | killingPath env i u p.2 ≤ (p.1.toNNReal : WithTop ℝ≥0)} from by
      ext p; simp only [mem_ofPred_eq, mem_inter_iff]; exact le_antisymm_iff]
    exact (measurableSet_le hL hR).inter (measurableSet_le hR hL)
  rw [ae_iff, show {p : ℝ × C(ℝ≥0, ℝ) | ¬ (p.1.toNNReal : WithTop ℝ≥0) ≠
        killingPath env i u p.2} =
      {p : ℝ × C(ℝ≥0, ℝ) | (p.1.toNNReal : WithTop ℝ≥0) = killingPath env i u p.2} from by
        ext p; simp, Measure.prod_apply_symm hset]
  refine (lintegral_congr fun γ ↦ ?_).trans lintegral_zero
  change μ {t₀ : ℝ | (t₀.toNNReal : WithTop ℝ≥0) = killingPath env i u γ} = 0
  cases killingPath env i u γ with
  | top =>
    rw [show {t₀ : ℝ | (t₀.toNNReal : WithTop ℝ≥0) = ⊤} = ∅ from by
      ext t₀; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact WithTop.coe_ne_top,
      measure_empty]
  | coe s =>
    simp only [WithTop.coe_eq_coe]
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ s) with rfl | hs
    · rw [show {t₀ : ℝ | t₀.toNNReal = ⊥} = {t₀ : ℝ | ¬ (0 : ℝ) < t₀} from by
        ext t₀; simp [Real.toNNReal_eq_zero]]
      exact ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure (totalEventRate env i))
    · rw [show {t₀ : ℝ | t₀.toNNReal = s} = {(s : ℝ)} from by
        ext t₀; simp only [mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun h ↦ by
          have hp := Real.lt_toNNReal_iff_coe_lt.mp (h ▸ hs)
          rw [← Real.coe_toNNReal t₀ hp.le, h], fun h ↦ by rw [h, Real.toNNReal_coe]⟩,
        measure_singleton]

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] in
private lemma measurable_gluePath_full :
    Measurable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦ gluePath p.1 p.2.1 p.2.2) :=
  (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun r _ ↦ by
    simp_rw [gluePath_apply]
    exact (continuous_eval.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
      ((continuous_const.min continuous_id).measurable.comp measurable_fst))).add
      ((continuous_eval.measurable.comp ((measurable_snd.comp measurable_snd).prodMk
        ((continuous_const.sub continuous_id).measurable.comp measurable_fst))).sub
        ((ContinuousMap.measurable_eval 0).comp (measurable_snd.comp measurable_snd)))

omit [MeasurableSingletonClass E] in
private lemma gluePath_mem_survMeasEvent_iff (env : RegimeEnv E) (i : E) (u : ℝ)
    (t₀ : ℝ) {w₁ w₂ : C(ℝ≥0, ℝ)} (hw₁ : w₁ 0 = 0) (hw₂ : w₂ 0 = 0)
    (hne : (t₀.toNNReal : WithTop ℝ≥0) ≠ killingPath env i u w₁)
    (m₀ : Sum E ℝ) (sTail : SeqSpace E) :
    let t := t₀.toNNReal
    let y := affineDiffusionPath (env.a i) (env.c i) (env.sigma i) u (fun r ↦ w₁ r) t
    let i₁ := Sum.elim id (fun _ ↦ i) m₀
    let u₁ := Sum.elim (fun _ ↦ y) (fun z ↦ y + z) m₀
    (gluePath t w₁ w₂, constSeq t₀ m₀ sTail) ∈ survMeasEvent env i u ↔
      (t : WithTop ℝ≥0) < killingPath env i u w₁ ∧ (w₂, sTail) ∈ survMeasEvent env i₁ u₁ := by
  intro t y i₁ u₁
  let w := gluePath t w₁ w₂
  let s := constSeq t₀ m₀ sTail
  have hw0 : w 0 = 0 := by simp [w, hw₁]
  have hshift0 : shiftW 0 (⇑w) = (⇑w) := shiftW_zero_left hw0
  have hshift_t : shiftW t (⇑w) = (⇑w₂) := by
    ext r; have hev := DFunLike.congr_fun (pathShift_gluePath_of_eval_zero t w₁ hw₂) r
    simp only [pathShift_apply, ContinuousMap.add_apply, ContinuousMap.coe_const,
      Function.const_apply] at hev
    rw [shiftW_apply, add_comm t r, hev, gluePath_apply_of_le le_rfl w₁ w₂]; ring
  have hw_stop : ∀ {r : ℝ≥0}, r ≤ t →
      affineDiffusionPath (env.a i) (env.c i) (env.sigma i) u (⇑w) r =
        affineDiffusionPath (env.a i) (env.c i) (env.sigma i) u (⇑w₁) r := fun hr ↦ by
    rw [← affineDiffusionPath_pathStop_eq _ _ _ _ w hr, pathStop_gluePath,
      affineDiffusionPath_pathStop_eq _ _ _ _ w₁ hr]
  have hwaits0 : waitsOf s 0 i = t₀ := by simp [s, constSeq, seqEquiv]
  have hmarks0 : marksOf s 0 i = m₀ := by simp [s, constSeq, seqEquiv]
  have hwaits_succ : (fun k ↦ waitsOf s (k + 1)) = waitsOf sTail :=
    funext fun k ↦ funext fun j ↦ by simp [s, constSeq, seqEquiv]
  have hmarks_succ : (fun k ↦ marksOf s (k + 1)) = marksOf sTail :=
    funext fun k ↦ funext fun j ↦ by simp [s, constSeq, seqEquiv]
  have hst1 : ∀ v : ℝ, (stepRec env i v (⇑w) (waitsOf s) (marksOf s) 1).1 = i₁ ∧
      (stepRec env i v (⇑w) (waitsOf s) (marksOf s) 1).2.1 = t := fun v ↦ by
    rw [stepRec_succ, stepRec_zero, stepNext_def]; dsimp only; rw [hwaits0, hmarks0]
    exact ⟨by cases m₀ <;> rfl, zero_add _⟩
  have hst1_u : (stepRec env i u (⇑w) (waitsOf s) (marksOf s) 1).2.2.2 = u₁ := by
    rw [stepRec_succ, stepRec_zero, stepNext_def]; dsimp only
    rw [hwaits0, hmarks0, hshift0, hw_stop le_rfl]; cases m₀ <;> rfl
  have hnonexp : (w, s) ∈ nonExpEvent env i ↔ (w₂, sTail) ∈ nonExpEvent env i₁ := by
    simp only [nonExpEvent, mem_ofPred_eq]; rw [← tendsto_add_atTop_iff_nat 1]
    have hτ_eq : (fun n ↦ (stepRec env i 0 (⇑w) (waitsOf s) (marksOf s) (n + 1)).2.1) =
        fun n ↦ t + (stepRec env i₁ 0 (⇑w₂) (waitsOf sTail) (marksOf sTail) n).2.1 := by
      ext n; have hrec := stepRec_succ_shift env i 0 (⇑w) (waitsOf s) (marksOf s) n
      dsimp only at hrec; rcases hst1 0 with ⟨h1, hτ⟩
      rw [h1, hτ, hshift_t, hwaits_succ, hmarks_succ] at hrec
      rw [hrec.2.1, (stepRec_sub env i₁ _ 0 (⇑w₂) (waitsOf sTail) (marksOf sTail) n).2.1]
    rw [hτ_eq]; simp only [tendsto_atTop_atTop]
    exact ⟨fun h b ↦ (h (t + b)).imp fun N hN n hn ↦ (add_le_add_iff_left t).mp (hN n hn),
      fun h b ↦ (h b).imp fun N hN n hn ↦ (hN n hn).trans le_add_self⟩
  have hpos0 : (w, s) ∈ stepPosEvent env i u 0 ↔ (t : WithTop ℝ≥0) < killingPath env i u w₁ := by
    simp only [stepPosEvent, mem_ofPred_eq, stepRec_zero, hwaits0, hshift0]
    rw [forall₂_congr fun r hr ↦ by rw [hw_stop hr.le]]
    refine ⟨fun hpos ↦ lt_or_gt_of_ne hne |>.resolve_right fun hgt ↦ ?_, fun hlt r hr ↦
      affineDiffusionPath_pos_of_lt_affineKillingTime
        (lt_trans (WithTop.coe_lt_coe.mpr hr) hlt)⟩
    rw [killingPath, affineKillingTime_apply, hittingAfter_def] at hgt; dsimp only at hgt
    split_ifs at hgt with hex
    · have hne_set : Set.Nonempty {r : ℝ≥0 | 0 ≤ r ∧ affineDiffusionPath (env.a i)
          (env.c i) (env.sigma i) u (fun x ↦ w₁ x) r ∈ Iic 0} := hex
      rw [WithTop.coe_lt_coe, csInf_lt_iff ⟨0, fun _ _ ↦ bot_le⟩ hne_set] at hgt
      rcases hgt with ⟨r, hr_mem, hr_lt⟩; exact not_lt_of_ge hr_mem.2 (hpos r hr_lt)
    · exact not_lt_of_ge le_top hgt
  have hpos_succ : ∀ n : ℕ,
      (w, s) ∈ stepPosEvent env i u (n + 1) ↔ (w₂, sTail) ∈ stepPosEvent env i₁ u₁ n := fun n ↦ by
    have hrec := stepRec_succ_shift env i u (⇑w) (waitsOf s) (marksOf s) n
    dsimp only at hrec; rcases hst1 u with ⟨h1, hτ⟩
    rw [h1, hτ, hst1_u, hshift_t, hwaits_succ, hmarks_succ] at hrec
    simp only [stepPosEvent, mem_ofPred_eq]
    rw [hrec.1, hrec.2.1, hrec.2.2.2, ← shiftW_add, hshift_t,
      show waitsOf s (n + 1) = waitsOf sTail n from congrFun hwaits_succ n]
  simp only [survMeasEvent, mem_inter_iff, mem_iInter]
  exact ⟨fun ⟨hn, ha⟩ ↦ ⟨hpos0.mp (ha 0), hnonexp.mp hn, fun n ↦ (hpos_succ n).mp (ha (n + 1))⟩,
    fun ⟨ht, hn, ha⟩ ↦ ⟨hnonexp.mpr hn, fun k ↦ by
      cases k with | zero => exact hpos0.mpr ht | succ n => exact (hpos_succ n).mpr (ha n)⟩⟩

end FactorizationAndGluing

section MainTheorems

private def gluedMap (E : Type*) [MeasurableSpace E] :
    (ℝ × C(ℝ≥0, ℝ)) × (Sum E ℝ × PathSpace E) → PathSpace E :=
  fun p ↦ (gluePath p.1.1.toNNReal p.1.2 p.2.2.1, constSeq p.1.1 p.2.1 p.2.2.2)

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

omit [Fintype E] [DecidableEq E] [MeasurableSingletonClass E] [MeasurableSpace Ω] in
private lemma measurable_gluedMap : Measurable (gluedMap E) :=
  (measurable_gluePath_full.comp
    ((continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk
    (measurable_constSeq.comp (((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  [MeasurableSpace Ω] in
private lemma comap_continuousPath_le' {W : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (W · ω)) :
    MeasurableSpace.comap (continuousPath hcont) (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) ≤
      MeasurableSpace.comap (fun ω t ↦ W t ω) MeasurableSpace.pi := by
  let mW : MeasurableSpace Ω :=
    (MeasurableSpace.pi : MeasurableSpace (ℝ≥0 → ℝ)).comap (fun ω t ↦ W t ω)
  refine (@measurable_iff_comap_le Ω C(ℝ≥0, ℝ) mW inferInstance (continuousPath hcont)).mp ?_
  exact @measurable_continuousPath Ω mW W (fun t ↦ (measurable_pi_apply t).comp
    (@comap_measurable Ω (ℝ≥0 → ℝ) MeasurableSpace.pi (fun ω t ↦ W t ω))) hcont

private lemma measurePreserving_firstEvent_prod_continuousPath (m : RandomEnvModel E Ω) (i : E) :
    MeasurePreserving (fun ω ↦ (m.firstEventTime i ω, continuousPath m.W_cont ω)) m.P
      ((ProbabilityTheory.expMeasure (totalEventRate m.env i)).prod canonicalWienerMeasure) := by
  have : IsProbabilityMeasure m.P := m.isProb
  have hm_W :=
    measurable_continuousPath (fun t ↦ (m.hW.adapted t).mono (m.ℱ.le t) le_rfl) m.W_cont
  have hm_T := m.measurable_firstEventTime i
  have hind : IndepFun (m.firstEventTime i) (continuousPath m.W_cont) m.P :=
    indep_of_indep_of_le (m.indepFun_W_firstEventTime i).symm le_rfl
      (comap_continuousPath_le' m.W_cont)
  refine ⟨hm_T.prodMk hm_W, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hm_T.aemeasurable hm_W.aemeasurable).mp hind,
    (m.hasLaw_firstEventTime i).map_eq, map_continuousPath_eq_canonicalWienerMeasure m]

private lemma couplingOperator_eq_integral_markMeasure (m : RandomEnvModel E Ω) (i : E)
    (y : ℝ) :
    ∫ m₀ : Sum E ℝ,
        Sum.elim (fun j ↦ m.survivalProb j y) (fun z ↦ m.survivalProb i (y + z)) m₀
      ∂(markMeasure m.env i) =
      (totalEventRate m.env i)⁻¹ * couplingOperator m.env m.survivalProb i y := by
  have : Countable E := Finite.to_countable
  have h_inl : Measurable (fun j : E ↦ m.survivalProb j y) := Measurable.of_discrete
  have hg_meas : Measurable
      (Sum.elim (fun j ↦ m.survivalProb j y) (fun z ↦ m.survivalProb i (y + z))) :=
    h_inl.sumElim ((m.measurable_survivalProb i).comp (measurable_const.add measurable_id))
  have hg_bdd : ∀ x : Sum E ℝ,
      |Sum.elim (fun j ↦ m.survivalProb j y) (fun z ↦ m.survivalProb i (y + z)) x| ≤ 1 := by
    rintro (j | z) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · rw [abs_of_nonneg (m.bounds_survivalProb j y).1]; exact (m.bounds_survivalProb j y).2
    · rw [abs_of_nonneg (m.bounds_survivalProb i (y + z)).1]
      exact (m.bounds_survivalProb i (y + z)).2
  rw [integral_markMeasure m.env i hg_meas hg_bdd]; simp only [Sum.elim_inl, Sum.elim_inr]
  have hjump : ∫ z, m.survivalProb i (y + z) ∂(m.env.jumpDist i) =
      jumpConvolutionTerm (m.survivalProb i) (m.env.jumpDist i) y := by
    rw [jumpConvolutionTerm_apply]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : 0 < y + z
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]; exact m.survivalProb_eq_zero_of_nonpos i (not_lt.mp hz)
  have hsum : (∑ j ∈ Finset.univ.erase i,
      (m.env.qMatrix i j / totalEventRate m.env i) * m.survivalProb j y) =
      (totalEventRate m.env i)⁻¹ *
        ∑ j ∈ Finset.univ.erase i, m.env.qMatrix i j * m.survivalProb j y := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hjump, couplingOperator_apply, hsum]; ring

private def firstEventCoupling (m : RandomEnvModel E Ω) (i : E) (u : ℝ) : ℝ × C(ℝ≥0, ℝ) → ℝ :=
  Set.indicator
    {p' : ℝ × C(ℝ≥0, ℝ) | (p'.1.toNNReal : WithTop ℝ≥0) < killingPath m.env i u p'.2}
    (fun p' ↦ couplingOperator m.env m.survivalProb i
      (affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) u
        (fun r ↦ p'.2 r) p'.1.toNNReal))

private lemma measurable_firstEvent_coupling (m : RandomEnvModel E Ω) (i : E) (u : ℝ) :
    Measurable (firstEventCoupling m i u) :=
  ((measurable_couplingOperator m i).comp
    ((measurable_affineDiffusionPath_eval (m.env.a i) (m.env.c i) (m.env.sigma i) u).comp
      (measurable_snd.prodMk measurable_fst))).indicator
    (measurableSet_lt (WithTop.measurable_coe.comp
      (continuous_real_toNNReal.measurable.comp measurable_fst))
      ((measurable_killingPath m.env i u).comp measurable_snd))

omit [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω] in
private lemma affineKillingTime_congr_path {Ω₁ Ω₂ : Type*} (a c σ u : ℝ)
    (W₁ : ℝ≥0 → Ω₁ → ℝ) (W₂ : ℝ≥0 → Ω₂ → ℝ) (ω₁ : Ω₁) (ω₂ : Ω₂)
    (h : (fun r ↦ W₁ r ω₁) = (fun r ↦ W₂ r ω₂)) :
    affineKillingTime a c σ u W₁ ω₁ = affineKillingTime a c σ u W₂ ω₂ := by
  classical
  simp only [affineKillingTime_apply, hittingAfter_def, h]

private lemma integral_firstEvent_eq_prod (m : RandomEnvModel E Ω) (i : E) (u : ℝ) :
    ∫ ω, Set.indicator
        {ω' | ((m.firstEventTime_nn i ω' : WithTop ℝ≥0) <
          affineKillingTime (m.env.a i) (m.env.c i) (m.env.sigma i) u m.W ω')}
        (fun ω' ↦ couplingOperator m.env m.survivalProb i
          (affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) u
            (m.W · ω') (m.firstEventTime_nn i ω')))
        ω ∂m.P =
      ∫ p : ℝ × C(ℝ≥0, ℝ), firstEventCoupling m i u p
        ∂((ProbabilityTheory.expMeasure (totalEventRate m.env i)).prod
          canonicalWienerMeasure) := by
  have hmp := measurePreserving_firstEvent_prod_continuousPath m i
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ (measurable_firstEvent_coupling m i u).aestronglyMeasurable)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have hY_ω : (fun r ↦ (continuousPath m.W_cont ω) r) = (m.W · ω) := by ext r; simp
  have hζ_ω := affineKillingTime_congr_path (m.env.a i) (m.env.c i) (m.env.sigma i) u
    (fun r γ ↦ γ r) m.W (continuousPath m.W_cont ω) ω hY_ω
  simp only [firstEventCoupling, killingPath, Set.indicator_apply, Set.mem_ofPred_eq,
    m.firstEventTime_nn_apply, m.firstEventTime_apply, hζ_ω, hY_ω]

private lemma survivalProb_eq_integral_glued (m : RandomEnvModel E Ω) (i : E) (u : ℝ) :
    m.survivalProb i u =
      ∫ p : ℝ × C(ℝ≥0, ℝ), (∫ m₀ : Sum E ℝ,
        (∫ q : PathSpace E, survInd m.env i u (gluedMap E (p, (m₀, q))) ∂(pathSpaceMeasure m.env))
        ∂(markMeasure m.env i))
      ∂((ProbabilityTheory.expMeasure (totalEventRate m.env i)).prod canonicalWienerMeasure) := by
  let W := canonicalWienerMeasure
  let S := stepSeqMeasure m.env
  let E_meas := ProbabilityTheory.expMeasure (totalEventRate m.env i)
  let M_meas := markMeasure m.env i
  have : IsProbabilityMeasure W := inferInstance
  have : IsProbabilityMeasure S := isProbabilityMeasure_stepSeqMeasure m.env
  have : IsProbabilityMeasure E_meas :=
    isProbabilityMeasure_expMeasure (totalEventRate_pos m.env i)
  have : IsProbabilityMeasure M_meas := isProbabilityMeasure_markMeasure m.env i
  have : IsProbabilityMeasure (stepLaw m.env) := isProbabilityMeasure_stepLaw m.env
  let ind : C(ℝ≥0, ℝ) → ℝ → Sum E ℝ → SeqSpace E → ℝ :=
    fun w t₀ m₀ sTail ↦ survInd m.env i u (w, constSeq t₀ m₀ sTail)
  have hstep2 : m.survivalProb i u =
      ∫ t₀, (∫ m₀, (∫ sTail, (∫ w, ind w t₀ m₀ sTail ∂W) ∂S) ∂M_meas) ∂E_meas := by
    have hint_p : Integrable (survInd m.env i u) (W.prod S) :=
      integrable_survInd_comp m.env i u measurable_id
    rw [survivalProb_eq_integral_survMeasEvent m i u, pathSpaceMeasure_def,
      integral_prod_symm _ hint_p,
      ← (measurePreserving_seqEquiv m.env).integral_comp']
    have hint_seq : Integrable (fun p : ((E → ℝ) × (E → Sum E ℝ)) × SeqSpace E ↦
        ∫ w, survInd m.env i u (w, seqEquiv E p) ∂W) ((stepLaw m.env).prod S) :=
      (integrable_survInd_comp m.env i u
        (measurable_snd.prodMk ((seqEquiv E).measurable.comp measurable_fst))).integral_prod_left
    have hcongr_s₀ : (fun s₀ : (E → ℝ) × (E → Sum E ℝ) ↦
        ∫ sTail, (∫ w, survInd m.env i u (w, seqEquiv E (s₀, sTail)) ∂W) ∂S) =
        fun s₀ ↦ ∫ sTail, (∫ w, ind w (s₀.1 i) (s₀.2 i) sTail ∂W) ∂S := by
      ext s₀; exact integral_congr_ae (Eventually.of_forall fun _ ↦
        integral_congr_ae (Eventually.of_forall fun _ ↦ survInd_congr_zero_coord _ _ _ _ _ _))
    have hmp_s0 := measurePreserving_stepLaw_eval m.env i
    have hm_sub : Measurable (fun p : (ℝ × Sum E ℝ) × (SeqSpace E × C(ℝ≥0, ℝ)) ↦
        (p.2.2, constSeq p.1.1 p.1.2 p.2.1)) :=
      (measurable_snd.comp measurable_snd).prodMk
        (measurable_constSeq.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    let F : ℝ × Sum E ℝ → ℝ := fun q ↦ ∫ sTail, (∫ w, ind w q.1 q.2 sTail ∂W) ∂S
    have hint_eval : Integrable F (E_meas.prod M_meas) :=
      (integrable_survInd_comp (μ := (E_meas.prod M_meas).prod (S.prod W))
        m.env i u hm_sub).integral_prod_left.congr (Eventually.of_forall fun _ ↦
          integral_prod _ (integrable_survInd_comp m.env i u
            (hm_sub.comp (measurable_const.prodMk measurable_id))))
    have hF_eq : (fun s₀ : (E → ℝ) × (E → Sum E ℝ) ↦
        ∫ sTail, (∫ w, ind w (s₀.1 i) (s₀.2 i) sTail ∂W) ∂S) =
        fun s₀ ↦ F (s₀.1 i, s₀.2 i) := rfl
    rw [integral_prod _ hint_seq, hcongr_s₀, hF_eq, ← integral_map hmp_s0.measurable.aemeasurable
      (hmp_s0.map_eq.symm ▸ hint_eval.aestronglyMeasurable), hmp_s0.map_eq]
    exact integral_prod _ hint_eval
  rw [hstep2]
  have hglue_inner : ∀ t₀ : ℝ,
      ∫ m₀ : Sum E ℝ, (∫ sTail, (∫ w, ind w t₀ m₀ sTail ∂W) ∂S) ∂M_meas =
        ∫ w₁ : C(ℝ≥0, ℝ), (∫ m₀ : Sum E ℝ, (∫ q : PathSpace E,
          survInd m.env i u (gluedMap E ((t₀, w₁), (m₀, q))) ∂(W.prod S)) ∂M_meas) ∂W :=
    fun t₀ ↦ by
      have hswap1 : ∀ m₀ : Sum E ℝ, ∫ sTail, (∫ w, ind w t₀ m₀ sTail ∂W) ∂S =
          ∫ w₁, (∫ q : PathSpace E,
            survInd m.env i u (gluedMap E ((t₀, w₁), (m₀, q))) ∂(W.prod S)) ∂W := fun m₀ ↦ by
        have hm_sw : Measurable (fun r : SeqSpace E × C(ℝ≥0, ℝ) ↦ (r.2, constSeq t₀ m₀ r.1)) :=
          measurable_snd.prodMk (measurable_constSeq.comp
            ((measurable_const.prodMk measurable_const).prodMk measurable_fst))
        have hm_ws : Measurable (fun p : C(ℝ≥0, ℝ) × SeqSpace E ↦ (p.1, constSeq t₀ m₀ p.2)) :=
          measurable_fst.prodMk (measurable_constSeq.comp
            ((measurable_const.prodMk measurable_const).prodMk measurable_snd))
        let Gw : C(ℝ≥0, ℝ) → ℝ := fun w ↦ ∫ sTail, ind w t₀ m₀ sTail ∂S
        have hm_Gw : Measurable Gw := ((measurable_const.indicator
          (measurableSet_survMeasEvent m.env i u)).comp hm_ws).stronglyMeasurable
          |>.integral_prod_right'.measurable
        rw [integral_integral_swap (integrable_survInd_comp m.env i u hm_sw),
          integral_canonicalWienerMeasure_gluePath t₀.toNNReal hm_Gw
            ((integrable_survInd_comp m.env i u hm_ws).integral_prod_left)]
        refine integral_congr_ae (Eventually.of_forall fun w₁ ↦ ?_)
        have hm_q : Measurable (fun q : PathSpace E ↦ gluedMap E ((t₀, w₁), (m₀, q))) :=
          measurable_gluedMap.comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        exact (integral_prod _ (integrable_survInd_comp m.env i u hm_q)).symm
      simp_rw [hswap1]
      have hm_mwq : Measurable (fun r : (Sum E ℝ × C(ℝ≥0, ℝ)) × PathSpace E ↦
          gluedMap E ((t₀, r.1.2), (r.1.1, r.2))) :=
        measurable_gluedMap.comp
          ((measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      exact integral_integral_swap (integrable_survInd_comp m.env i u hm_mwq).integral_prod_left
  simp_rw [hglue_inner, pathSpaceMeasure_def]
  have hint_t₀w₁ : Integrable (fun p : ℝ × C(ℝ≥0, ℝ) ↦ ∫ m₀ : Sum E ℝ, (∫ q : PathSpace E,
      survInd m.env i u (gluedMap E (p, (m₀, q))) ∂(W.prod S)) ∂M_meas) (E_meas.prod W) :=
    (integrable_survInd_comp (μ := (E_meas.prod W).prod (M_meas.prod (W.prod S)))
      m.env i u measurable_gluedMap).integral_prod_left.congr (Eventually.of_forall fun _ ↦
        integral_prod _ (integrable_survInd_comp m.env i u
          (measurable_gluedMap.comp (measurable_const.prodMk measurable_id))))
  exact (integral_prod _ hint_t₀w₁).symm

/-- First-event renewal identity for `m.survivalProb i u` (`u > 0`). -/
theorem survivalProb_eq_integral_firstEvent (m : RandomEnvModel E Ω) (i : E) {u : ℝ}
    (_hu : 0 < u) :
    m.survivalProb i u = (totalEventRate m.env i)⁻¹ * ∫ ω,
      Set.indicator
        {ω' | ((m.firstEventTime_nn i ω' : WithTop ℝ≥0) <
          affineKillingTime (m.env.a i) (m.env.c i) (m.env.sigma i) u m.W ω')}
        (fun ω' ↦ couplingOperator m.env m.survivalProb i
          (affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) u
            (m.W · ω') (m.firstEventTime_nn i ω')))
        ω ∂m.P := by
  let W := canonicalWienerMeasure
  let E_meas := ProbabilityTheory.expMeasure (totalEventRate m.env i)
  have : IsProbabilityMeasure W := inferInstance
  have : IsProbabilityMeasure E_meas :=
    isProbabilityMeasure_expMeasure (totalEventRate_pos m.env i)
  have : IsProbabilityMeasure (stepSeqMeasure m.env) := isProbabilityMeasure_stepSeqMeasure m.env
  have : IsProbabilityMeasure (pathSpaceMeasure m.env) :=
    isProbabilityMeasure_pathSpaceMeasure m.env
  have hae_pair : ∀ᵐ p : ℝ × C(ℝ≥0, ℝ) ∂(E_meas.prod W),
      0 < p.1 ∧ p.2 0 = 0 ∧ (p.1.toNNReal : WithTop ℝ≥0) ≠ killingPath m.env i u p.2 :=
    (measurePreserving_fst.quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure (totalEventRate m.env i))).and
      ((measurePreserving_snd.quasiMeasurePreserving.ae ae_eval_zero_canonicalWienerMeasure).and
        (ae_ne_killingTime_expMeasure_prod_canonicalWienerMeasure m.env i u))
  have hcongr_pair : m.survivalProb i u = ∫ p : ℝ × C(ℝ≥0, ℝ),
      (totalEventRate m.env i)⁻¹ * firstEventCoupling m i u p ∂(E_meas.prod W) := by
    rw [survivalProb_eq_integral_glued m i u]
    refine integral_congr_ae (hae_pair.mono fun ⟨t₀, w₁⟩ ⟨_, hw₁, hne⟩ ↦ ?_)
    dsimp only; let t := t₀.toNNReal
    let y := affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) u (fun r ↦ w₁ r) t
    have hae_q : ∀ᵐ q : PathSpace E ∂(pathSpaceMeasure m.env), q.1 0 = 0 := by
      rw [pathSpaceMeasure_def]
      exact measurePreserving_fst.quasiMeasurePreserving.ae ae_eval_zero_canonicalWienerMeasure
    have hinner_m : ∀ m₀ : Sum E ℝ,
        ∫ q : PathSpace E, survInd m.env i u (gluedMap E ((t₀, w₁), (m₀, q)))
          ∂(pathSpaceMeasure m.env) =
          if (t : WithTop ℝ≥0) < killingPath m.env i u w₁ then
            m.survivalProb (Sum.elim id (fun _ ↦ i) m₀) (Sum.elim (fun _ ↦ y) (fun z ↦ y + z) m₀)
          else 0 := fun m₀ ↦ by
      let i₁ := Sum.elim id (fun _ ↦ i) m₀; let u₁ := Sum.elim (fun _ ↦ y) (fun z ↦ y + z) m₀
      have hcongr_q : ∫ q : PathSpace E, survInd m.env i u (gluedMap E ((t₀, w₁), (m₀, q)))
            ∂(pathSpaceMeasure m.env) =
          ∫ q : PathSpace E, (if (t : WithTop ℝ≥0) < killingPath m.env i u w₁ then
            survInd m.env i₁ u₁ q else 0) ∂(pathSpaceMeasure m.env) := by
        refine integral_congr_ae (hae_q.mono fun ⟨w₂, sTail⟩ hw₂ ↦ ?_)
        have hiff := gluePath_mem_survMeasEvent_iff m.env i u t₀ hw₁ hw₂ hne m₀ sTail
        dsimp only at hiff; dsimp only [gluedMap, survInd]; split_ifs with hlt
        · by_cases hmem : (w₂, sTail) ∈ survMeasEvent m.env i₁ u₁
          · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mpr ⟨hlt, hmem⟩)]
          · rw [Set.indicator_of_notMem hmem,
              Set.indicator_of_notMem (fun h ↦ hmem (hiff.mp h).2)]
        · rw [Set.indicator_of_notMem (fun h ↦ hlt (hiff.mp h).1)]
      rw [hcongr_q]; split_ifs with hlt
      · exact (survivalProb_eq_integral_survMeasEvent m i₁ u₁).symm
      · simp
    simp_rw [hinner_m]; dsimp only [firstEventCoupling]
    by_cases hlt : (t : WithTop ℝ≥0) < killingPath m.env i u w₁
    · rw [Set.indicator_of_mem hlt]; simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      have hm_eq : (fun m₀ : Sum E ℝ ↦ m.survivalProb (Sum.elim id (fun _ ↦ i) m₀)
            (Sum.elim (fun _ ↦ y) (fun z ↦ y + z) m₀)) =
          Sum.elim (fun j ↦ m.survivalProb j y) (fun z ↦ m.survivalProb i (y + z)) :=
        funext fun m₀ ↦ by cases m₀ <;> rfl
      rw [hm_eq]; exact couplingOperator_eq_integral_markMeasure m i y
    · rw [Set.indicator_of_notMem hlt]; simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]; simp
  rw [hcongr_pair, integral_const_mul, ← integral_firstEvent_eq_prod m i u]

/-- Exponentially killed integral representation of `m.survivalProb i u` (`u > 0`). -/
theorem survivalProb_eq_integral_killed_coupling (m : RandomEnvModel E Ω) (i : E) {u : ℝ}
    (hu : 0 < u) :
    m.survivalProb i u = ∫ ω, (∫ t in Ioi (0 : ℝ),
      if (t.toNNReal : WithTop ℝ≥0) <
          affineKillingTime (m.env.a i) (m.env.c i) (m.env.sigma i) u m.W ω then
        Real.exp (-(totalEventRate m.env i) * t) *
          couplingOperator m.env m.survivalProb i
            (affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) u
              (m.W · ω) t.toNNReal)
      else 0) ∂m.P := by
  have hrate := totalEventRate_pos m.env i
  have : IsProbabilityMeasure m.P := m.isProb
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (totalEventRate m.env i)) :=
    isProbabilityMeasure_expMeasure hrate
  let val : C(ℝ≥0, ℝ) → ℝ → ℝ := fun γ t ↦
    Real.exp (-(totalEventRate m.env i) * t) * couplingOperator m.env m.survivalProb i
      (affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) u (fun r ↦ γ r) t.toNNReal)
  let killed : C(ℝ≥0, ℝ) → ℝ → ℝ := fun γ t ↦
    if (t.toNNReal : WithTop ℝ≥0) < killingPath m.env i u γ then val γ t else 0
  have hint_f : Integrable (firstEventCoupling m i u)
      ((ProbabilityTheory.expMeasure (totalEventRate m.env i)).prod canonicalWienerMeasure) :=
    Integrable.of_bound (measurable_firstEvent_coupling m i u).aestronglyMeasurable
      (totalEventRate m.env i) (Eventually.of_forall fun p ↦ by
        dsimp only [firstEventCoupling]
        by_cases hp : (p.1.toNNReal : WithTop ℝ≥0) < killingPath m.env i u p.2
        · rw [Set.indicator_of_mem hp, Real.norm_eq_abs,
            abs_of_nonneg (bounds_couplingOperator_survivalProb m i _).1]
          exact (bounds_couplingOperator_survivalProb m i _).2
        · rw [Set.indicator_of_notMem hp, norm_zero]; exact hrate.le)
  rw [survivalProb_eq_integral_firstEvent m i hu, integral_firstEvent_eq_prod m i u,
    integral_prod_symm _ hint_f]
  have hexp_eq : ∀ γ : C(ℝ≥0, ℝ),
      ∫ t, firstEventCoupling m i u (t, γ)
        ∂(ProbabilityTheory.expMeasure (totalEventRate m.env i)) =
        totalEventRate m.env i * ∫ t in Ioi (0 : ℝ), killed γ t := fun γ ↦ by
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hrate, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [firstEventCoupling, killed, val]; split_ifs with ht
    · rw [Set.indicator_of_mem ht, smul_eq_mul]; ring
    · rw [Set.indicator_of_notMem ht, smul_eq_mul, mul_zero, mul_zero]
  simp_rw [hexp_eq, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hrate.ne', one_mul]
  have hm_W :=
    measurable_continuousPath (fun t ↦ (m.hW.adapted t).mono (m.ℱ.le t) le_rfl) m.W_cont
  have hG_meas : Measurable (fun γ : C(ℝ≥0, ℝ) ↦ ∫ t in Ioi (0 : ℝ), killed γ t) := by
    have hval : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ ↦ val p.1 p.2) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul
        ((measurable_couplingOperator m i).comp
          (measurable_affineDiffusionPath_eval (m.env.a i) (m.env.c i) (m.env.sigma i) u))
    have hset : MeasurableSet
        {p : C(ℝ≥0, ℝ) × ℝ | (p.2.toNNReal : WithTop ℝ≥0) < killingPath m.env i u p.1} :=
      measurableSet_lt (WithTop.measurable_coe.comp
        (continuous_real_toNNReal.measurable.comp measurable_snd))
        ((measurable_killingPath m.env i u).comp measurable_fst)
    have hK_eq : (fun p : C(ℝ≥0, ℝ) × ℝ ↦ killed p.1 p.2) =
        {p : C(ℝ≥0, ℝ) × ℝ | (p.2.toNNReal : WithTop ℝ≥0) < killingPath m.env i u p.1}.indicator
          (fun p ↦ val p.1 p.2) := funext fun p ↦ by rw [Set.indicator_apply]; rfl
    exact (hK_eq ▸ hval.indicator hset).stronglyMeasurable.integral_prod_right'.measurable
  rw [← map_continuousPath_eq_canonicalWienerMeasure m, integral_map hm_W.aemeasurable
    ((map_continuousPath_eq_canonicalWienerMeasure m).symm ▸ hG_meas.aestronglyMeasurable)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have hY_ω : (fun r ↦ (continuousPath m.W_cont ω) r) = (m.W · ω) := by ext r; simp
  have hζ_ω := affineKillingTime_congr_path (m.env.a i) (m.env.c i) (m.env.sigma i) u
    (fun r γ ↦ γ r) m.W (continuousPath m.W_cont ω) ω hY_ω
  simp only [killed, val, killingPath, hζ_ω, hY_ω]

end MainTheorems

end Papers.arxiv_2608_06565
