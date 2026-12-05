module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klippel, "Macroscopic loops in the
   random loop model on sparse random graphs", arXiv:2604.20514,
   https://arxiv.org/abs/2604.20514. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20514.LoopModel
public import Papers.arxiv_2604_20514.LoopPointProcess
public import Papers.arxiv_2604_20514.CutIntervals
public import Papers.arxiv_2604_20514.LocalSurgery
public import Papers.arxiv_2604_20514.LoopRescaling
public import Papers.arxiv_2604_20514.LoopMeasure
public import Papers.arxiv_2604_20514.PoissonDiff

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.CompoundPoisson.Basic

/-!
# Exact Differential Identity and Deterministic Drift Bound

Derives the exact differential identity `prop:exact-drift` for `D_{θ,u}(t)` via `PoissonDiff` and
`LocalSurgery`, and proves the deterministic drift bound `prop:deterministic-drift` under small-set
sparsity `(A1)`.

## Main declarations

- `Papers.arxiv_2604_20514.loopDrift`: piecewise drift quantity `D_{θ,u}(t)`.
- `Papers.arxiv_2604_20514.hasDerivWithinAt_partitionFun`,
  `Papers.arxiv_2604_20514.hasDerivAt_partitionFun`,
  `Papers.arxiv_2604_20514.hasDerivWithinAt_log_partitionFun`,
  `Papers.arxiv_2604_20514.hasDerivAt_log_partitionFun`,
  `Papers.arxiv_2604_20514.hasDerivWithinAt_expectedLoopCount`,
  `Papers.arxiv_2604_20514.hasDerivAt_expectedLoopCount`:
  exact time derivatives of `Z_G`, `log Z_G`, and `E^G_{1,t,u}[λ]`.
- `Papers.arxiv_2604_20514.loopDrift_eq`,
  `Papers.arxiv_2604_20514.loopDrift_eq_deriv_of_pos`:
  exact differential identity `D_{θ,u}(t) = E^G_{θ,t,u}[(1+θu)J_+ + (1+θ(1-u))J_- - |E|]`
  (`prop:exact-drift`).
- `Papers.arxiv_2604_20514.loopDrift_le_of_smallSetSparsity`:
  deterministic drift bound under `(A1)` (`prop:deterministic-drift`).

## Source correspondence

- `main.tex`: Section 3 (`816–837`, `993–1191`, `1337–1401`).
-/

open Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_20514

public section

/-- Drift quantity `D_{θ, u}(t)` defined piecewise at `θ = 1` (`d/dt E^G_{1,t,u}[λ(ω)]`)
and `θ ≠ 1` (`(θ / (θ - 1)) d/dt log Z_G(θ, t, u)`), using `derivWithin` on `[0, ∞)` so
that the right derivative at `t = 0` coincides with `deriv` for `t > 0`. -/
noncomputable def loopDrift {V : Type*} [Fintype V] (G : SimpleGraph V) (θ t u : ℝ) : ℝ :=
  if θ = 1 then
    derivWithin (fun s ↦ weightedLoopExp G 1 s u (fun ξ ↦ (measLoopCount G ξ : ℝ)))
      (Set.Ici 0) t
  else
    (θ / (θ - 1)) * derivWithin (fun s ↦ Real.log (partitionFun G θ s u)) (Set.Ici 0) t

lemma loopDrift_def {V : Type*} [Fintype V] (G : SimpleGraph V) (θ t u : ℝ) :
    loopDrift G θ t u =
      if θ = 1 then
        derivWithin (fun s ↦ weightedLoopExp G 1 s u (fun ξ ↦ (measLoopCount G ξ : ℝ)))
          (Set.Ici 0) t
      else
        (θ / (θ - 1)) * derivWithin (fun s ↦ Real.log (partitionFun G θ s u)) (Set.Ici 0) t :=
  (rfl)

private lemma baseIntensity_smul_one {V : Type*} (G : SimpleGraph V) (s u : ℝ) :
    baseIntensity G s u = ENNReal.ofReal s • baseIntensity G 1 u := by
  rw [baseIntensity_def, baseIntensity_def, ENNReal.ofReal_one, one_smul]

private lemma toMeasure_insertMark_of_notMem {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times)
    (mk : LoopMark) :
    (ω.insertMark G e s mk).toMeasure = ω.toMeasure + Measure.dirac (e, s, mk) := by
  classical
  have hfin : (ω.insertMark G e s mk).toFinset = insert (e, s, mk) ω.toFinset := by
    ext z
    rw [Finset.mem_insert, mem_toFinset_iff, mem_toFinset_iff]
    by_cases hzs : z.2.1 = s
    · rw [hzs, TimedConfig.mark_insertMark_self]
      constructor
      · intro h
        left
        rcases z with ⟨ze, zs, zmk⟩
        dsimp only at hzs h
        subst hzs
        have heq := Option.some.inj h
        exact Prod.ext (congrArg Prod.fst heq).symm (Prod.ext rfl (congrArg Prod.snd heq).symm)
      · rintro (rfl | hz)
        · rfl
        · exfalso
          exact hs ((ω.mem_times_iff s).2 (by simp [hz]))
    · rw [TimedConfig.mark_insertMark_of_ne G ω e mk hzs]
      constructor
      · exact fun h ↦ Or.inr h
      · rintro (rfl | h)
        · exact absurd rfl hzs
        · exact h
  have hnot : (e, s, mk) ∉ ω.toFinset := by
    intro h
    rw [mem_toFinset_iff] at h
    exact hs ((ω.mem_times_iff s).2 (by simp [h]))
  rw [TimedConfig.toMeasure_def, hfin, Finset.sum_insert hnot, TimedConfig.toMeasure_def, add_comm]

private lemma ae_notMem_times_baseIntensity {V : Type*} [Finite V] (G : SimpleGraph V)
    (ω : TimedConfig G) (u : ℝ) :
    ∀ᵐ z : MarkPoint G ∂baseIntensity G 1 u, z.2.1 ∉ ω.times := by
  have hfin : Finite (GraphEdge G) :=
    Finite.of_injective (fun e : GraphEdge G ↦ e.val) fun a b h ↦ GraphEdge.ext h
  have hsing : ∀ t : UnitAddCircle, (volume : Measure UnitAddCircle) {t} = 0 := fun t ↦ by
    rw [← Metric.closedBall_zero (x := t), AddCircle.volume_closedBall]
    simp
  have hnull_S1 : (volume : Measure UnitAddCircle) (ω.times : Set UnitAddCircle) = 0 := by
    have hc : (ω.times : Set UnitAddCircle).Countable := ω.times.finite_toSet.countable
    convert (measure_biUnion_null_iff hc).2 fun t _ ↦ hsing t using 2
    ext s
    simp
  have hnull_base : baseIntensity G 1 u {z : MarkPoint G | z.2.1 ∈ ω.times} = 0 := by
    rw [baseIntensity_def, ENNReal.ofReal_one, one_smul]
    have hset : {z : MarkPoint G | z.2.1 ∈ ω.times} =
        Set.univ ×ˢ ((ω.times : Set UnitAddCircle) ×ˢ Set.univ) := by
      ext ⟨e, s, mk⟩
      simp
    rw [hset, Measure.prod_prod, Measure.prod_prod, hnull_S1, zero_mul, mul_zero]
  rw [ae_iff]
  simpa using hnull_base

private lemma integral_baseIntensity_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {g : MarkPoint G → ℝ}
    (hg : Integrable g (baseIntensity G 1 u)) :
    ∫ z : MarkPoint G, g z ∂baseIntensity G 1 u =
      ∑ e : GraphEdge G, ∫ s : UnitAddCircle,
        (u * g (e, s, .cross) + (1 - u) * g (e, s, .bar)) := by
  have hg' : Integrable g
      ((Measure.count : Measure (GraphEdge G)).prod
        ((volume : Measure UnitAddCircle).prod (markTypeMeasure u))) := by
    simpa [baseIntensity_def] using hg
  rw [baseIntensity_def, ENNReal.ofReal_one, one_smul, integral_prod _ hg', integral_count]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hg_e : Integrable (fun p : UnitAddCircle × LoopMark ↦ g (e, p))
      ((volume : Measure UnitAddCircle).prod (markTypeMeasure u)) := by
    by_contra hnot
    have hnull : (Measure.count : Measure (GraphEdge G))
        {e' : GraphEdge G | ¬ Integrable (fun p : UnitAddCircle × LoopMark ↦ g (e', p))
          ((volume : Measure UnitAddCircle).prod (markTypeMeasure u))} = 0 :=
      ae_iff.mp ((integrable_prod_iff hg'.1).1 hg').1
    have h1 : (Measure.count : Measure (GraphEdge G)) {e} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hnot) hnull
    simp at h1
  rw [integral_prod _ hg_e]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  have hmg : ∀ mk : LoopMark, Integrable (fun mk ↦ g (e, s, mk)) (Measure.dirac mk) := fun mk ↦
    integrable_dirac (by simp)
  rw [markTypeMeasure_def]
  dsimp only
  rw [integral_add_measure
    ((hmg .cross).smul_measure ENNReal.ofReal_ne_top)
    ((hmg .bar).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hu0, ENNReal.toReal_ofReal (sub_nonneg.mpr hu1),
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]

private lemma integrable_theta_pow_baseIntensity {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ω : TimedConfig G) {θ : ℝ} (hθ : 0 < θ) (u : ℝ) :
    Integrable (fun z : MarkPoint G ↦
      θ ^ measLoopCount G (ω.toMeasure + Measure.dirac z) - θ ^ loopCount ω)
      (baseIntensity G 1 u) := by
  have hm_fn : Measurable fun z : MarkPoint G ↦
      θ ^ measLoopCount G (ω.toMeasure + Measure.dirac z) - θ ^ loopCount ω :=
    ((Measurable.of_discrete (f := fun k : ℕ ↦ θ ^ k)).comp
      ((measurable_measLoopCount G).comp
        (measurable_const_add ω.toMeasure |>.comp Measure.measurable_dirac))).sub
      measurable_const
  let M : ℝ := max θ θ⁻¹ * θ ^ loopCount ω + θ ^ loopCount ω
  refine Integrable.of_bound hm_fn.aestronglyMeasurable M ?_
  filter_upwards [ae_notMem_times_baseIntensity G ω u] with z hs
  rcases z with ⟨e, s, mk⟩
  dsimp only at hs ⊢
  rw [← toMeasure_insertMark_of_notMem ω e hs mk, measLoopCount_toMeasure]
  have hstep : θ ^ loopCount (ω.insertMark G e s mk) ≤ max θ θ⁻¹ * θ ^ loopCount ω := by
    have htrich := indicator_trichotomy ω e hs
    rcases htrich with hi | hi | hi
    · cases mk
      · rw [loopCount_insertMark_cross_of_indPlus ω e hs hi, pow_succ']
        exact mul_le_mul_of_nonneg_right (le_max_left θ θ⁻¹) (pow_nonneg hθ.le _)
      · rw [loopCount_insertMark_bar_of_indPlus ω e hs hi]
        have h1 : (1 : ℝ) ≤ max θ θ⁻¹ := by
          rcases le_total θ 1 with h | h
          · exact (one_le_inv₀ hθ |>.2 h).trans (le_max_right _ _)
          · exact h.trans (le_max_left _ _)
        calc θ ^ loopCount ω = 1 * θ ^ loopCount ω := (one_mul _).symm
          _ ≤ max θ θ⁻¹ * θ ^ loopCount ω := mul_le_mul_of_nonneg_right h1 (pow_nonneg hθ.le _)
    · cases mk
      · rw [loopCount_insertMark_cross_of_indMinus ω e hs hi]
        have h1 : (1 : ℝ) ≤ max θ θ⁻¹ := by
          rcases le_total θ 1 with h | h
          · exact (one_le_inv₀ hθ |>.2 h).trans (le_max_right _ _)
          · exact h.trans (le_max_left _ _)
        calc θ ^ loopCount ω = 1 * θ ^ loopCount ω := (one_mul _).symm
          _ ≤ max θ θ⁻¹ * θ ^ loopCount ω := mul_le_mul_of_nonneg_right h1 (pow_nonneg hθ.le _)
      · rw [loopCount_insertMark_bar_of_indMinus ω e hs hi, pow_succ']
        exact mul_le_mul_of_nonneg_right (le_max_left θ θ⁻¹) (pow_nonneg hθ.le _)
    · have hc : loopCount (ω.insertMark G e s mk) + 1 = loopCount ω := by
        cases mk
        · exact loopCount_insertMark_cross_of_indNeq ω e hs hi
        · exact loopCount_insertMark_bar_of_indNeq ω e hs hi
      have hinv : θ ^ loopCount (ω.insertMark G e s mk) =
          θ⁻¹ * (θ * θ ^ loopCount (ω.insertMark G e s mk)) := by
        field_simp
      calc θ ^ loopCount (ω.insertMark G e s mk)
          = θ⁻¹ * (θ * θ ^ loopCount (ω.insertMark G e s mk)) := hinv
        _ ≤ max θ θ⁻¹ * (θ * θ ^ loopCount (ω.insertMark G e s mk)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (mul_nonneg hθ.le (pow_nonneg hθ.le _))
        _ = max θ θ⁻¹ * θ ^ loopCount ω := by rw [← pow_succ', hc]
  rw [Real.norm_eq_abs]
  calc |θ ^ loopCount (ω.insertMark G e s mk) - θ ^ loopCount ω|
      ≤ |θ ^ loopCount (ω.insertMark G e s mk)| + |θ ^ loopCount ω| := abs_sub _ _
    _ = θ ^ loopCount (ω.insertMark G e s mk) + θ ^ loopCount ω := by
        rw [abs_of_nonneg (pow_nonneg hθ.le _), abs_of_nonneg (pow_nonneg hθ.le _)]
    _ ≤ max θ θ⁻¹ * θ ^ loopCount ω + θ ^ loopCount ω := add_le_add hstep le_rfl

private lemma integrable_count_diff_baseIntensity {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ω : TimedConfig G) (u : ℝ) :
    Integrable (fun z : MarkPoint G ↦
      (measLoopCount G (ω.toMeasure + Measure.dirac z) : ℝ) - (loopCount ω : ℝ))
      (baseIntensity G 1 u) := by
  have hm_fn : Measurable fun z : MarkPoint G ↦
      (measLoopCount G (ω.toMeasure + Measure.dirac z) : ℝ) - (loopCount ω : ℝ) :=
    ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
      ((measurable_measLoopCount G).comp
        (measurable_const_add ω.toMeasure |>.comp Measure.measurable_dirac))).sub
      measurable_const
  refine Integrable.of_bound hm_fn.aestronglyMeasurable 1 ?_
  filter_upwards [ae_notMem_times_baseIntensity G ω u] with z hs
  rcases z with ⟨e, s, mk⟩
  dsimp only at hs ⊢
  rw [← toMeasure_insertMark_of_notMem ω e hs mk, measLoopCount_toMeasure]
  have hdiff : |(loopCount (ω.insertMark G e s mk) : ℝ) - (loopCount ω : ℝ)| ≤ 1 := by
    cases mk
    · rw [loopCount_insertMark_cross_sub ω e hs]
      have hp0 := indPlus_nonneg ω e s
      have hp1 := indPlus_le_one ω e s
      have hn0 := indNeq_nonneg ω e s
      have hn1 := indNeq_le_one ω e s
      rw [abs_le]
      constructor <;> linarith
    · rw [loopCount_insertMark_bar_sub ω e hs]
      have hm0 := indMinus_nonneg ω e s
      have hm1 := indMinus_le_one ω e s
      have hn0 := indNeq_nonneg ω e s
      have hn1 := indNeq_le_one ω e s
      rw [abs_le]
      constructor <;> linarith
  simpa [Real.norm_eq_abs] using hdiff

private lemma theta_pow_cross_sub {V : Type*} [Finite V] {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times)
    {θ : ℝ} (hθ : 0 < θ) :
    θ ^ loopCount (ω.insertMark G e s .cross) - θ ^ loopCount ω =
      θ ^ loopCount ω * ((θ - 1) * indPlus ω e s + (θ⁻¹ - 1) * indNeq ω e s) := by
  have hmul := indPlus_mul_indMinus_eq_zero ω e s
  have hsum := indPlus_add_indMinus_add_indNeq ω e hs
  rcases indicator_trichotomy ω e hs with h | h | h
  · have hm : indMinus ω e s = 0 := by nlinarith
    have hn : indNeq ω e s = 0 := by linarith
    rw [loopCount_insertMark_cross_of_indPlus ω e hs h, h, hn, pow_succ]
    ring
  · have hp : indPlus ω e s = 0 := by nlinarith
    have hn : indNeq ω e s = 0 := by linarith
    rw [loopCount_insertMark_cross_of_indMinus ω e hs h, hp, hn]
    ring
  · have hp : indPlus ω e s = 0 := by
      have hp0 := indPlus_nonneg ω e s
      have hm0 := indMinus_nonneg ω e s
      linarith
    have hc := loopCount_insertMark_cross_of_indNeq ω e hs h
    rw [← hc, hp, h, pow_succ]
    field_simp
    ring

private lemma theta_pow_bar_sub {V : Type*} [Finite V] {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times)
    {θ : ℝ} (hθ : 0 < θ) :
    θ ^ loopCount (ω.insertMark G e s .bar) - θ ^ loopCount ω =
      θ ^ loopCount ω * ((θ - 1) * indMinus ω e s + (θ⁻¹ - 1) * indNeq ω e s) := by
  have hmul := indPlus_mul_indMinus_eq_zero ω e s
  have hsum := indPlus_add_indMinus_add_indNeq ω e hs
  rcases indicator_trichotomy ω e hs with h | h | h
  · have hm : indMinus ω e s = 0 := by nlinarith
    have hn : indNeq ω e s = 0 := by linarith
    rw [loopCount_insertMark_bar_of_indPlus ω e hs h, hm, hn]
    ring
  · have hp : indPlus ω e s = 0 := by nlinarith
    have hn : indNeq ω e s = 0 := by linarith
    rw [loopCount_insertMark_bar_of_indMinus ω e hs h, h, hn, pow_succ]
    ring
  · have hm : indMinus ω e s = 0 := by
      have hp0 := indPlus_nonneg ω e s
      have hm0 := indMinus_nonneg ω e s
      linarith
    have hc := loopCount_insertMark_bar_of_indNeq ω e hs h
    rw [← hc, hm, h, pow_succ]
    field_simp
    ring

private lemma integrable_prod_loopPointLaw_shift_sub {V : Type*} [Finite V] (G : SimpleGraph V)
    (t u : ℝ) (ht : 0 ≤ t) {F : Measure (MarkPoint G) → ℝ} (hFm : Measurable F)
    (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hF : ∀ ξ : Measure (MarkPoint G), IsFiniteMeasure ξ →
      |F ξ| ≤ C * R ^ Nat.floor (ξ univ).toReal) :
    Integrable
      (fun p : Measure (MarkPoint G) × MarkPoint G ↦ F (p.1 + Measure.dirac p.2) - F p.1)
      ((loopPointLaw G t u).prod (baseIntensity G 1 u)) := by
  by_cases hμ : baseIntensity G t u = 0
  · have hzero : (loopPointLaw G t u).prod (baseIntensity G 1 u) =
        (Measure.dirac 0).prod (baseIntensity G 1 u) := by
      rw [loopPointLaw_def, hμ, Measure.finitePoissonLawOf_zero]
    rw [hzero]
    have hm_p : Measurable fun p : Measure (MarkPoint G) × MarkPoint G ↦
        F (p.1 + Measure.dirac p.2) - F p.1 :=
      (hFm.comp (measurable_add.comp (measurable_fst.prodMk
        (Measure.measurable_dirac.comp measurable_snd)))).sub (hFm.comp measurable_fst)
    refine Integrable.of_bound hm_p.aestronglyMeasurable (C * (R + 1)) ?_
    have hae0 : ∀ᵐ p : Measure (MarkPoint G) × MarkPoint G
        ∂(Measure.dirac 0).prod (baseIntensity G 1 u), p.1 = 0 := by
      rw [ae_iff]
      have hm0 : MeasurableSet {ξ : Measure (MarkPoint G) | ξ univ ≠ 0} :=
        ((measurableSet_singleton (0 : ℝ≥0∞)).preimage
          (Measure.measurable_coe MeasurableSet.univ)).compl
      have hsub : {p : Measure (MarkPoint G) × MarkPoint G | ¬ p.1 = 0} =
          {ξ : Measure (MarkPoint G) | ξ univ ≠ 0} ×ˢ Set.univ := by
        ext p; simp [Measure.measure_univ_eq_zero]
      rw [hsub, Measure.prod_prod, Measure.dirac_apply' _ hm0,
        Set.indicator_of_notMem (by simp), zero_mul]
    filter_upwards [hae0] with ⟨ξ, z⟩ hp
    rw [hp]
    have hfin0 : IsFiniteMeasure ((0 : Measure (MarkPoint G)) + Measure.dirac z) := by
      rw [zero_add]; infer_instance
    have h1 := hF (0 + Measure.dirac z) hfin0
    have h0 := hF 0 inferInstance
    have huniv : ((0 + Measure.dirac z) univ).toReal = 1 := by simp
    rw [huniv, Nat.floor_one, pow_one] at h1
    have huniv0 : ((0 : Measure (MarkPoint G)) univ).toReal = 0 := by simp
    rw [huniv0, Nat.floor_zero, pow_zero, mul_one] at h0
    rw [Real.norm_eq_abs]
    calc |F (0 + Measure.dirac z) - F 0|
        ≤ |F (0 + Measure.dirac z)| + |F 0| := abs_sub _ _
      _ ≤ C * R + C := add_le_add h1 h0
      _ = C * (R + 1) := by ring
  · have hν : baseIntensity G 1 u ≠ 0 := by
      intro h1; apply hμ; rw [baseIntensity_smul_one G t u, h1, smul_zero]
    have hν_univ_ne0 : baseIntensity G 1 u univ ≠ 0 :=
      fun h ↦ hν (Measure.measure_univ_eq_zero.mp h)
    have hν_univ_lt_top : baseIntensity G 1 u univ ≠ ⊤ := measure_ne_top _ _
    let r0 : ℝ≥0 := (baseIntensity G 1 u univ).toNNReal
    let Q : Measure (MarkPoint G) := (baseIntensity G 1 u univ)⁻¹ • baseIntensity G 1 u
    have hQ : IsProbabilityMeasure Q :=
      ⟨by rw [smul_apply, smul_eq_mul,
          ENNReal.inv_mul_cancel hν_univ_ne0 hν_univ_lt_top]⟩
    have hlaw' : loopPointLaw G t u =
        finitePoissonLaw ⟨t * r0, mul_nonneg ht r0.2⟩ Q := by
      rw [loopPointLaw_def, baseIntensity_smul_one G t u]
      exact finitePoissonLawOf_smul_eq (baseIntensity G 1 u) ht
    have hnu_eq : baseIntensity G 1 u = ENNReal.ofReal r0 • Q := by
      dsimp only [Q, r0]
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hν_univ_lt_top, smul_smul,
        ENNReal.mul_inv_cancel hν_univ_ne0 hν_univ_lt_top, one_smul]
    rw [hlaw', hnu_eq, Measure.prod_smul_right]
    exact (integrable_prod_shift_sub_finitePoissonLaw _ Q hFm C R hC hR hF).smul_measure
      ENNReal.ofReal_ne_top

private lemma integral_linear_ind_sub_one {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) (c₁ c₂ : ℝ) :
    ∫ s : UnitAddCircle, (c₁ * indPlus ω e s + c₂ * indMinus ω e s - 1) =
      c₁ * (∫ s : UnitAddCircle, indPlus ω e s) +
        c₂ * (∫ s : UnitAddCircle, indMinus ω e s) - 1 := by
  have hp_int := (indPlus_ae_integrable ω e).const_mul c₁
  have hm_int := (indMinus_ae_integrable ω e).const_mul c₂
  have hsum : Integrable (fun s : UnitAddCircle ↦ c₁ * indPlus ω e s + c₂ * indMinus ω e s) :=
    hp_int.add hm_int
  rw [integral_sub hsum (integrable_const (1 : ℝ)), integral_add hp_int hm_int,
    integral_const_mul, integral_const_mul]
  simp [measureReal_def]

private lemma sum_linear_ind_sub_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ω : TimedConfig G) (c₁ c₂ : ℝ) :
    ∑ e : GraphEdge G,
      (c₁ * (∫ s : UnitAddCircle, indPlus ω e s) +
        c₂ * (∫ s : UnitAddCircle, indMinus ω e s) - 1) =
      c₁ * JPlus ω + c₂ * JMinus ω - (Fintype.card (GraphEdge G) : ℝ) := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, JPlus_def, JMinus_def]

private lemma ae_notMem_times_volume {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) :
    ∀ᵐ s : UnitAddCircle, s ∉ ω.times := by
  rw [ae_iff]
  have hsing : ∀ t : UnitAddCircle, (volume : Measure UnitAddCircle) {t} = 0 := by
    intro t
    rw [← Metric.closedBall_zero (x := t), AddCircle.volume_closedBall]
    simp
  have hc : (ω.times : Set UnitAddCircle).Countable := ω.times.finite_toSet.countable
  convert (measure_biUnion_null_iff hc).2 fun t _ ↦ hsing t using 2
  ext s; simp

/-- Right derivative (on `[0, ∞)`) of the partition function `t ↦ Z_G(θ, t, u)` for `θ > 0`. -/
theorem hasDerivWithinAt_partitionFun {V : Type*} [Fintype V] (G : SimpleGraph V)
    {θ : ℝ} (hθ : 0 < θ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ partitionFun G θ s u)
      (((θ - 1) / θ) * ∫ ξ, θ ^ measLoopCount G ξ *
        ((1 + θ * u) * measJPlus G ξ + (1 + θ * (1 - u)) * measJMinus G ξ -
          (Fintype.card (GraphEdge G) : ℝ)) ∂loopPointLaw G t u)
      (Set.Ici 0) t := by
  let F : Measure (MarkPoint G) → ℝ := fun ξ ↦ θ ^ measLoopCount G ξ
  have hFm : Measurable F :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ θ ^ k)).comp (measurable_measLoopCount G)
  let R : ℝ := max 1 θ
  let C : ℝ := max 1 (θ ^ Fintype.card V)
  have hR : 0 ≤ R := le_trans zero_le_one (le_max_left 1 θ)
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_left 1 _)
  have hF : ∀ ξ : Measure (MarkPoint G), IsFiniteMeasure ξ →
      |F ξ| ≤ C * R ^ Nat.floor (ξ univ).toReal := fun ξ hfin ↦ by
    have hle := measLoopCount_le_card_add_floor G hfin.measure_univ_lt_top.ne
    have hRF : R ^ Fintype.card V ≤ max 1 (θ ^ Fintype.card V) := by
      rcases le_total θ 1 with h1 | h1
      · rw [show R = 1 from max_eq_left h1, one_pow]; exact le_max_left _ _
      · rw [show R = θ from max_eq_right h1]; exact le_max_right _ _
    dsimp only [F]
    rw [abs_of_nonneg (pow_nonneg hθ.le _)]
    calc θ ^ measLoopCount G ξ
        ≤ R ^ measLoopCount G ξ := pow_le_pow_left₀ hθ.le (le_max_right 1 θ) _
      _ ≤ R ^ (Fintype.card V + Nat.floor (ξ univ).toReal) :=
          pow_le_pow_right₀ (le_max_left 1 θ) hle
      _ = R ^ Fintype.card V * R ^ Nat.floor (ξ univ).toReal := pow_add R _ _
      _ ≤ C * R ^ Nat.floor (ξ univ).toReal := mul_le_mul_of_nonneg_right hRF (pow_nonneg hR _)
  have hdw := hasDerivWithinAt_integral_finitePoissonLawOf (baseIntensity G 1 u) hFm hC hR hF ht
  have heq_fn : (fun s : ℝ ↦ partitionFun G θ s u) =
      fun s : ℝ ↦ ∫ ξ, F ξ ∂(ENNReal.ofReal s • baseIntensity G 1 u).finitePoissonLawOf := by
    ext s
    rw [partitionFun_def, loopPointLaw_def, baseIntensity_smul_one G s u]
  rw [← heq_fn] at hdw
  have hlaw : (ENNReal.ofReal t • baseIntensity G 1 u).finitePoissonLawOf = loopPointLaw G t u := by
    rw [loopPointLaw_def, baseIntensity_smul_one G t u]
  rw [hlaw] at hdw
  have hrhs_eq :
      ∫ z : MarkPoint G, ∫ ξ, (F (ξ + Measure.dirac z) - F ξ) ∂loopPointLaw G t u
        ∂baseIntensity G 1 u =
      ((θ - 1) / θ) * ∫ ξ, θ ^ measLoopCount G ξ *
        ((1 + θ * u) * measJPlus G ξ + (1 + θ * (1 - u)) * measJMinus G ξ -
          (Fintype.card (GraphEdge G) : ℝ)) ∂loopPointLaw G t u := by
    have hprod_int := integrable_prod_loopPointLaw_shift_sub G t u ht hFm C R hC hR hF
    rw [← integral_integral_swap hprod_int]
    have hae_ω : ∀ᵐ ξ ∂loopPointLaw G t u,
        (∫ z : MarkPoint G, (F (ξ + Measure.dirac z) - F ξ) ∂baseIntensity G 1 u) =
        ((θ - 1) / θ) * (θ ^ measLoopCount G ξ *
          ((1 + θ * u) * measJPlus G ξ + (1 + θ * (1 - u)) * measJMinus G ξ -
            (Fintype.card (GraphEdge G) : ℝ))) := by
      filter_upwards [ae_exists_toMeasure_loopPointLaw G ht hu0 hu1] with ξ ⟨ω, hω⟩
      rw [hω, measLoopCount_toMeasure, measJPlus_toMeasure, measJMinus_toMeasure]
      dsimp only [F]
      rw [measLoopCount_toMeasure]
      have hae_z :
          (fun z : MarkPoint G ↦
            θ ^ measLoopCount G (ω.toMeasure + Measure.dirac z) - θ ^ loopCount ω)
          =ᵐ[baseIntensity G 1 u]
          fun z : MarkPoint G ↦
            θ ^ loopCount (ω.insertMark G z.1 z.2.1 z.2.2) - θ ^ loopCount ω := by
        filter_upwards [ae_notMem_times_baseIntensity G ω u] with z hs
        rcases z with ⟨e, s, mk⟩
        change s ∉ ω.times at hs
        rw [← toMeasure_insertMark_of_notMem ω e hs mk, measLoopCount_toMeasure]
      have hint_b := integrable_theta_pow_baseIntensity G ω hθ u
      rw [integral_congr_ae hae_z]
      rw [integral_baseIntensity_one G hu0 hu1 (hint_b.congr hae_z)]
      have hEdge : ∀ e : GraphEdge G,
          ∫ s : UnitAddCircle,
            (u * (θ ^ loopCount (ω.insertMark G e s .cross) - θ ^ loopCount ω) +
              (1 - u) * (θ ^ loopCount (ω.insertMark G e s .bar) - θ ^ loopCount ω)) =
            ((θ - 1) / θ) * θ ^ loopCount ω *
              ((1 + θ * u) * (∫ s : UnitAddCircle, indPlus ω e s) +
                (1 + θ * (1 - u)) * (∫ s : UnitAddCircle, indMinus ω e s) - 1) := fun e ↦ by
        have hlin : (fun s : UnitAddCircle ↦
            u * (θ ^ loopCount (ω.insertMark G e s .cross) - θ ^ loopCount ω) +
              (1 - u) * (θ ^ loopCount (ω.insertMark G e s .bar) - θ ^ loopCount ω))
            =ᵐ[volume]
            fun s : UnitAddCircle ↦
              ((θ - 1) / θ) * θ ^ loopCount ω *
                ((1 + θ * u) * indPlus ω e s + (1 + θ * (1 - u)) * indMinus ω e s - 1) := by
          filter_upwards [ae_notMem_times_volume ω] with s hs
          rw [theta_pow_cross_sub ω e hs hθ, theta_pow_bar_sub ω e hs hθ]
          have hsum := indPlus_add_indMinus_add_indNeq ω e hs
          have hneq : indNeq ω e s = 1 - indPlus ω e s - indMinus ω e s := by linarith
          rw [hneq]
          have hθ0 : θ ≠ 0 := hθ.ne'
          field_simp
          ring
        rw [integral_congr_ae hlin, integral_const_mul, integral_linear_ind_sub_one]
      calc ∑ e : GraphEdge G, ∫ s : UnitAddCircle,
              (u * (θ ^ loopCount (ω.insertMark G e s .cross) - θ ^ loopCount ω) +
                (1 - u) * (θ ^ loopCount (ω.insertMark G e s .bar) - θ ^ loopCount ω))
          = ∑ e : GraphEdge G, ((θ - 1) / θ) * θ ^ loopCount ω *
              ((1 + θ * u) * (∫ s : UnitAddCircle, indPlus ω e s) +
                (1 + θ * (1 - u)) * (∫ s : UnitAddCircle, indMinus ω e s) - 1) :=
            Finset.sum_congr rfl fun e _ ↦ hEdge e
        _ = ((θ - 1) / θ) * (θ ^ loopCount ω *
              ((1 + θ * u) * JPlus ω + (1 + θ * (1 - u)) * JMinus ω -
                (Fintype.card (GraphEdge G) : ℝ))) := by
            rw [← Finset.mul_sum, sum_linear_ind_sub_one, mul_assoc]
    rw [integral_congr_ae hae_ω, integral_const_mul]
  exact hdw.congr_deriv hrhs_eq

/-- Two-sided derivative of the partition function `t ↦ Z_G(θ, t, u)` on `(0, ∞)` for `θ > 0`. -/
theorem hasDerivAt_partitionFun {V : Type*} [Fintype V] (G : SimpleGraph V)
    {θ : ℝ} (hθ : 0 < θ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ partitionFun G θ s u)
      (((θ - 1) / θ) * ∫ ξ, θ ^ measLoopCount G ξ *
        ((1 + θ * u) * measJPlus G ξ + (1 + θ * (1 - u)) * measJMinus G ξ -
          (Fintype.card (GraphEdge G) : ℝ)) ∂loopPointLaw G t u) t :=
  (hasDerivWithinAt_partitionFun G hθ hu0 hu1 ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Right derivative (on `[0, ∞)`) of `t ↦ log Z_G(θ, t, u)` for `θ > 0`. -/
theorem hasDerivWithinAt_log_partitionFun {V : Type*} [Fintype V] (G : SimpleGraph V)
    {θ : ℝ} (hθ : 0 < θ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ Real.log (partitionFun G θ s u))
      (((θ - 1) / θ) * weightedLoopExp G θ t u (fun ξ ↦
        (1 + θ * u) * measJPlus G ξ + (1 + θ * (1 - u)) * measJMinus G ξ -
          (Fintype.card (GraphEdge G) : ℝ)))
      (Set.Ici 0) t := by
  have hZ : partitionFun G θ t u ≠ 0 := (partitionFun_pos G hθ t u).ne'
  have hd := (hasDerivWithinAt_partitionFun G hθ hu0 hu1 ht).log hZ
  refine hd.congr_deriv ?_
  rw [weightedLoopExp_eq G hθ t u]
  ring

/-- Two-sided derivative of `t ↦ log Z_G(θ, t, u)` on `(0, ∞)` for `θ > 0`. -/
theorem hasDerivAt_log_partitionFun {V : Type*} [Fintype V] (G : SimpleGraph V)
    {θ : ℝ} (hθ : 0 < θ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ Real.log (partitionFun G θ s u))
      (((θ - 1) / θ) * weightedLoopExp G θ t u (fun ξ ↦
        (1 + θ * u) * measJPlus G ξ + (1 + θ * (1 - u)) * measJMinus G ξ -
          (Fintype.card (GraphEdge G) : ℝ))) t :=
  (hasDerivWithinAt_log_partitionFun G hθ hu0 hu1 ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Right derivative (on `[0, ∞)`) of `t ↦ E^G_{1,t,u}[λ(ω)]` (`θ = 1` case of
`prop:exact-drift`). -/
theorem hasDerivWithinAt_expectedLoopCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ weightedLoopExp G 1 s u (fun ξ ↦ (measLoopCount G ξ : ℝ)))
      (weightedLoopExp G 1 t u (fun ξ ↦
        (1 + 1 * u) * measJPlus G ξ + (1 + 1 * (1 - u)) * measJMinus G ξ -
          (Fintype.card (GraphEdge G) : ℝ)))
      (Set.Ici 0) t := by
  let F : Measure (MarkPoint G) → ℝ := fun ξ ↦ (measLoopCount G ξ : ℝ)
  have hFm : Measurable F :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp (measurable_measLoopCount G)
  let C : ℝ := Fintype.card V + 1
  have hC : 0 ≤ C := by positivity
  have hF : ∀ ξ : Measure (MarkPoint G), IsFiniteMeasure ξ →
      |F ξ| ≤ C * (2 : ℝ) ^ Nat.floor (ξ univ).toReal := fun ξ hfin ↦ by
    have hle := measLoopCount_le_card_add_floor G hfin.measure_univ_lt_top.ne
    have hnat : (measLoopCount G ξ : ℝ) ≤
        (Fintype.card V : ℝ) + (Nat.floor (ξ univ).toReal : ℝ) := by
      exact_mod_cast hle
    have hk2 : (Nat.floor (ξ univ).toReal : ℝ) ≤ (2 : ℝ) ^ Nat.floor (ξ univ).toReal := by
      exact_mod_cast Nat.lt_two_pow_self.le
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.floor (ξ univ).toReal := by
      exact_mod_cast Nat.one_le_pow _ 2 (by norm_num)
    dsimp only [F, C]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith
  have hdw := hasDerivWithinAt_integral_finitePoissonLawOf (baseIntensity G 1 u) hFm hC
    (by norm_num : (0 : ℝ) ≤ 2) hF ht
  have heq_fn : (fun s : ℝ ↦ weightedLoopExp G 1 s u F) =
      fun s : ℝ ↦ ∫ ξ, F ξ ∂(ENNReal.ofReal s • baseIntensity G 1 u).finitePoissonLawOf := by
    ext s
    rw [weightedLoopExp_eq G one_pos s u F, partitionFun_one, div_one, loopPointLaw_def]
    simp_rw [one_pow, one_mul]
    rw [baseIntensity_smul_one G s u]
  rw [← heq_fn] at hdw
  have hlaw : (ENNReal.ofReal t • baseIntensity G 1 u).finitePoissonLawOf = loopPointLaw G t u := by
    rw [loopPointLaw_def, baseIntensity_smul_one G t u]
  rw [hlaw] at hdw
  have hrhs_eq :
      ∫ z : MarkPoint G, ∫ ξ, (F (ξ + Measure.dirac z) - F ξ) ∂loopPointLaw G t u
        ∂baseIntensity G 1 u =
      weightedLoopExp G 1 t u (fun ξ ↦
        (1 + 1 * u) * measJPlus G ξ + (1 + 1 * (1 - u)) * measJMinus G ξ -
          (Fintype.card (GraphEdge G) : ℝ)) := by
    have hprod_int := integrable_prod_loopPointLaw_shift_sub G t u ht hFm C 2 hC (by norm_num) hF
    rw [← integral_integral_swap hprod_int, weightedLoopExp_eq G one_pos t u, partitionFun_one,
      div_one]
    simp_rw [one_pow, one_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_exists_toMeasure_loopPointLaw G ht hu0 hu1] with ξ ⟨ω, hω⟩
    rw [hω, measJPlus_toMeasure, measJMinus_toMeasure]
    dsimp only [F]
    rw [measLoopCount_toMeasure]
    have hae_z :
        (fun z : MarkPoint G ↦
          (measLoopCount G (ω.toMeasure + Measure.dirac z) : ℝ) - (loopCount ω : ℝ))
        =ᵐ[baseIntensity G 1 u]
        fun z : MarkPoint G ↦ (loopCount (ω.insertMark G z.1 z.2.1 z.2.2) : ℝ) -
          (loopCount ω : ℝ) := by
      filter_upwards [ae_notMem_times_baseIntensity G ω u] with z hs
      rcases z with ⟨e, s, mk⟩
      change s ∉ ω.times at hs
      rw [← toMeasure_insertMark_of_notMem ω e hs mk, measLoopCount_toMeasure]
    have hint_b := integrable_count_diff_baseIntensity G ω u
    rw [integral_congr_ae hae_z]
    rw [integral_baseIntensity_one G hu0 hu1 (hint_b.congr hae_z)]
    have hEdge : ∀ e : GraphEdge G,
        ∫ s : UnitAddCircle,
          (u * ((loopCount (ω.insertMark G e s .cross) : ℝ) - (loopCount ω : ℝ)) +
            (1 - u) * ((loopCount (ω.insertMark G e s .bar) : ℝ) - (loopCount ω : ℝ))) =
          (1 + 1 * u) * (∫ s : UnitAddCircle, indPlus ω e s) +
            (1 + 1 * (1 - u)) * (∫ s : UnitAddCircle, indMinus ω e s) - 1 := fun e ↦ by
      have hlin : (fun s : UnitAddCircle ↦
          u * ((loopCount (ω.insertMark G e s .cross) : ℝ) - (loopCount ω : ℝ)) +
            (1 - u) * ((loopCount (ω.insertMark G e s .bar) : ℝ) - (loopCount ω : ℝ)))
          =ᵐ[volume]
          fun s : UnitAddCircle ↦
            (1 + 1 * u) * indPlus ω e s + (1 + 1 * (1 - u)) * indMinus ω e s - 1 := by
        filter_upwards [ae_notMem_times_volume ω] with s hs
        rw [loopCount_insertMark_cross_sub ω e hs, loopCount_insertMark_bar_sub ω e hs]
        have hsum := indPlus_add_indMinus_add_indNeq ω e hs
        have hneq : indNeq ω e s = 1 - indPlus ω e s - indMinus ω e s := by linarith
        rw [hneq]
        ring
      rw [integral_congr_ae hlin, integral_linear_ind_sub_one]
    calc ∑ e : GraphEdge G, ∫ s : UnitAddCircle,
            (u * ((loopCount (ω.insertMark G e s .cross) : ℝ) - (loopCount ω : ℝ)) +
              (1 - u) * ((loopCount (ω.insertMark G e s .bar) : ℝ) - (loopCount ω : ℝ)))
        = ∑ e : GraphEdge G,
            ((1 + 1 * u) * (∫ s : UnitAddCircle, indPlus ω e s) +
              (1 + 1 * (1 - u)) * (∫ s : UnitAddCircle, indMinus ω e s) - 1) :=
          Finset.sum_congr rfl fun e _ ↦ hEdge e
      _ = (1 + u) * JPlus ω + (1 + (1 - u)) * JMinus ω -
            (Fintype.card (GraphEdge G) : ℝ) := by
          rw [sum_linear_ind_sub_one]; simp only [one_mul]
  exact hdw.congr_deriv hrhs_eq

/-- Two-sided derivative of `t ↦ E^G_{1,t,u}[λ(ω)]` on `(0, ∞)`. -/
theorem hasDerivAt_expectedLoopCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ weightedLoopExp G 1 s u (fun ξ ↦ (measLoopCount G ξ : ℝ)))
      (weightedLoopExp G 1 t u (fun ξ ↦
        (1 + 1 * u) * measJPlus G ξ + (1 + 1 * (1 - u)) * measJMinus G ξ -
          (Fintype.card (GraphEdge G) : ℝ))) t :=
  (hasDerivWithinAt_expectedLoopCount G hu0 hu1 ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- **Differential identity** (`prop:exact-drift`, `main.tex:993–1191`): for every finite graph
`G`, `u ∈ [0, 1]`, `θ > 0`, and `t ≥ 0`,
`D_{θ,u}(t) = E^G_{θ,t,u}[(1 + θ u) J_+ + (1 + θ (1 - u)) J_- - |E|]`. -/
theorem loopDrift_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {θ : ℝ} (hθ : 0 < θ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    loopDrift G θ t u =
      weightedLoopExp G θ t u (fun ξ ↦
        (1 + θ * u) * measJPlus G ξ + (1 + θ * (1 - u)) * measJMinus G ξ -
          (Fintype.card (GraphEdge G) : ℝ)) := by
  by_cases h1 : θ = 1
  · subst h1
    rw [loopDrift_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact (hasDerivWithinAt_expectedLoopCount G hu0 hu1 ht).derivWithin
      (uniqueDiffOn_Ici 0 t ht)
  · rw [loopDrift_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      (hasDerivWithinAt_log_partitionFun G hθ hu0 hu1 ht).derivWithin
        (uniqueDiffOn_Ici 0 t ht)]
    have h1' : θ - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hθ' : θ ≠ 0 := hθ.ne'
    field_simp

/-- At strictly positive times `t > 0`, `loopDrift G θ t u` agrees with the two-sided
`deriv` expression. -/
theorem loopDrift_eq_deriv_of_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    {θ : ℝ} (hθ : 0 < θ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : ℝ} (ht : 0 < t) :
    loopDrift G θ t u =
      if θ = 1 then
        deriv (fun s ↦ weightedLoopExp G 1 s u (fun ξ ↦ (measLoopCount G ξ : ℝ))) t
      else
        (θ / (θ - 1)) * deriv (fun s ↦ Real.log (partitionFun G θ s u)) t := by
  rw [loopDrift_eq G hθ hu0 hu1 ht.le]
  by_cases h1 : θ = 1
  · subst h1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact (hasDerivAt_expectedLoopCount G hu0 hu1 ht).deriv.symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      (hasDerivAt_log_partitionFun G hθ hu0 hu1 ht).deriv]
    have h1' : θ - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hθ' : θ ≠ 0 := hθ.ne'
    field_simp

private lemma integrable_pow_mul_bounded {V : Type*} [Fintype V] (G : SimpleGraph V)
    {θ t u : ℝ} (hθ : 0 < θ) {g : Measure (MarkPoint G) → ℝ} (hg_m : Measurable g)
    (B : ℝ) (hg_bd : ∀ ξ : Measure (MarkPoint G), |g ξ| ≤ B) :
    Integrable (fun ξ ↦ θ ^ measLoopCount G ξ * g ξ) (loopPointLaw G t u) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hg_bd 0)
  have hm : Measurable fun ξ ↦ θ ^ measLoopCount G ξ * g ξ :=
    ((Measurable.of_discrete (f := fun k : ℕ ↦ θ ^ k)).comp
      (measurable_measLoopCount G)).mul hg_m
  refine ((integrable_pow_measLoopCount G θ t u hθ.le).const_mul B).mono
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg hθ.le _), abs_of_nonneg (mul_nonneg hB (pow_nonneg hθ.le _))]
  calc θ ^ measLoopCount G ξ * |g ξ|
      ≤ θ ^ measLoopCount G ξ * B := mul_le_mul_of_nonneg_left (hg_bd ξ) (pow_nonneg hθ.le _)
    _ = B * θ ^ measLoopCount G ξ := mul_comm _ _

/-- **Deterministic drift bound under small-set sparsity** (`prop:deterministic-drift`,
`main.tex:816–837, 1337–1401`): assuming `(A1)` at `(η, ε)` (`smallSetSparsity G η ε`), for all
`u ∈ [0, 1]`, `θ > 0`, and `t ≥ 0`,
`D_{θ,u}(t) ≤ (c_{θ,u}(1 + ε)n - |E|) + ((1 + θ)|E| - c_{θ,u}(1 + ε)n) P^G_{θ,t,u}(A_η)`. -/
theorem loopDrift_le_of_smallSetSparsity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {η ε : ℝ} (hsp : smallSetSparsity G η ε)
    {θ : ℝ} (hθ : 0 < θ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    loopDrift G θ t u ≤
      (cCoeff θ u * (1 + ε) * Fintype.card V - Fintype.card (GraphEdge G)) +
      ((1 + θ) * Fintype.card (GraphEdge G) - cCoeff θ u * (1 + ε) * Fintype.card V) *
        weightedLoopProb G θ t u (macroLoopEvent G η) := by
  let E : ℝ := Fintype.card (GraphEdge G)
  let N : ℝ := Fintype.card V
  let c : ℝ := cCoeff θ u
  let g₁ : Measure (MarkPoint G) → ℝ := fun ξ ↦
    (1 + θ * u) * measJPlus G ξ + (1 + θ * (1 - u)) * measJMinus G ξ - E
  let A_const : ℝ := c * (1 + ε) * N - E
  let B_const : ℝ := (1 + θ) * E - c * (1 + ε) * N
  let g₂ : Measure (MarkPoint G) → ℝ := fun ξ ↦ A_const + B_const * measMacroInd G η ξ
  have hg₁_m : Measurable g₁ :=
    (((measurable_measJPlus G).const_mul _).add
      ((measurable_measJMinus G).const_mul _)).sub measurable_const
  have hg₁_bd : ∀ ξ : Measure (MarkPoint G),
      |g₁ ξ| ≤ (|1 + θ * u| + |1 + θ * (1 - u)|) * E + E := fun ξ ↦ by
    have h1 := measJPlus_nonneg G ξ
    have h2 := measJMinus_nonneg G ξ
    have h3 := measJPlus_add_measJMinus_le_card G ξ
    have hJ1 : measJPlus G ξ ≤ E := by dsimp [E]; linarith
    have hJ2 : measJMinus G ξ ≤ E := by dsimp [E]; linarith
    dsimp only [g₁]
    calc |(1 + θ * u) * measJPlus G ξ + (1 + θ * (1 - u)) * measJMinus G ξ - E|
        ≤ |(1 + θ * u) * measJPlus G ξ + (1 + θ * (1 - u)) * measJMinus G ξ| + |E| :=
            abs_sub _ _
      _ ≤ |1 + θ * u| * |measJPlus G ξ| + |1 + θ * (1 - u)| * |measJMinus G ξ| + E := by
            rw [show |E| = E from abs_of_nonneg (Nat.cast_nonneg _)]
            exact add_le_add ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])) le_rfl
      _ ≤ (|1 + θ * u| + |1 + θ * (1 - u)|) * E + E := by
            rw [abs_of_nonneg h1, abs_of_nonneg h2]
            have hm1 := mul_le_mul_of_nonneg_left hJ1 (abs_nonneg (1 + θ * u))
            have hm2 := mul_le_mul_of_nonneg_left hJ2 (abs_nonneg (1 + θ * (1 - u)))
            linarith
  have hg₂_m : Measurable g₂ :=
    measurable_const.add ((measurable_measMacroInd G η).const_mul B_const)
  have hg₂_bd : ∀ ξ : Measure (MarkPoint G), |g₂ ξ| ≤ |A_const| + |B_const| := fun ξ ↦ by
    have hm0 := measMacroInd_nonneg G η ξ
    have hm1 := measMacroInd_le_one G η ξ
    dsimp only [g₂]
    calc |A_const + B_const * measMacroInd G η ξ|
        ≤ |A_const| + |B_const * measMacroInd G η ξ| := abs_add_le _ _
      _ = |A_const| + |B_const| * measMacroInd G η ξ := by
          rw [abs_mul, abs_of_nonneg hm0]
      _ ≤ |A_const| + |B_const| * 1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hm1 (abs_nonneg _))
      _ = |A_const| + |B_const| := by rw [mul_one]
  have hint₁ : Integrable (fun ξ ↦ θ ^ measLoopCount G ξ * g₁ ξ) (loopPointLaw G t u) :=
    integrable_pow_mul_bounded G hθ hg₁_m _ hg₁_bd
  have hint₂ : Integrable (fun ξ ↦ θ ^ measLoopCount G ξ * g₂ ξ) (loopPointLaw G t u) :=
    integrable_pow_mul_bounded G hθ hg₂_m _ hg₂_bd
  have hc_ge1 : 1 + θ * u ≤ c := by
    dsimp only [c]; rw [cCoeff_def]
    linarith [mul_le_mul_of_nonneg_left (le_max_left u (1 - u)) hθ.le]
  have hc_ge2 : 1 + θ * (1 - u) ≤ c := by
    dsimp only [c]; rw [cCoeff_def]
    linarith [mul_le_mul_of_nonneg_left (le_max_right u (1 - u)) hθ.le]
  have hc_nn : 0 ≤ c := zero_le_one.trans (one_lt_cCoeff hθ u).le
  have hcle : c ≤ 1 + θ := cCoeff_le_one_add hθ.le hu0 hu1
  have hE_nn : 0 ≤ E := Nat.cast_nonneg _
  have hae : ∀ᵐ ξ ∂loopPointLaw G t u,
      θ ^ measLoopCount G ξ * g₁ ξ ≤ θ ^ measLoopCount G ξ * g₂ ξ := by
    filter_upwards [ae_exists_toMeasure_loopPointLaw G ht hu0 hu1] with ξ ⟨ω, hω⟩
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hθ.le _)
    have h1 := measJPlus_nonneg G ξ
    have h2 := measJMinus_nonneg G ξ
    have hstep1 : g₁ ξ ≤ c * (measJPlus G ξ + measJMinus G ξ) - E := by
      dsimp only [g₁]
      have hm1 := mul_le_mul_of_nonneg_right hc_ge1 h1
      have hm2 := mul_le_mul_of_nonneg_right hc_ge2 h2
      linarith
    have hstep2 : c * (measJPlus G ξ + measJMinus G ξ) - E ≤ g₂ ξ := by
      classical
      rw [hω]
      dsimp only [g₂, A_const, B_const]
      rw [measMacroInd_toMeasure]
      split_ifs with hmac
      · rw [mul_one]
        have hcard := measJPlus_add_measJMinus_le_card G ω.toMeasure
        have h1' : c * (measJPlus G ω.toMeasure + measJMinus G ω.toMeasure) ≤ c * E :=
          mul_le_mul_of_nonneg_left hcard hc_nn
        have h2' : c * E ≤ (1 + θ) * E := mul_le_mul_of_nonneg_right hcle hE_nn
        dsimp only [E] at h1' h2' ⊢
        linarith
      · rw [mul_zero, add_zero, measJPlus_toMeasure, measJMinus_toMeasure]
        have hslice := JPlus_add_JMinus_le_of_not_isMacroLoop hsp hmac
        have h1' : c * (JPlus ω + JMinus ω) ≤ c * ((1 + ε) * N) :=
          mul_le_mul_of_nonneg_left hslice hc_nn
        dsimp only [N] at h1' ⊢
        linarith
    exact hstep1.trans hstep2
  have hint_mono := integral_mono_ae hint₁ hint₂ hae
  have hintA : Integrable (fun ξ ↦ θ ^ measLoopCount G ξ * A_const) (loopPointLaw G t u) :=
    (integrable_pow_measLoopCount G θ t u hθ.le).mul_const A_const
  have hintB : Integrable (fun ξ ↦ θ ^ measLoopCount G ξ * (B_const * measMacroInd G η ξ))
      (loopPointLaw G t u) :=
    integrable_pow_mul_bounded G hθ ((measurable_measMacroInd G η).const_mul B_const) |B_const|
      fun ξ ↦ by
        rw [abs_mul, abs_of_nonneg (measMacroInd_nonneg G η ξ)]
        calc |B_const| * measMacroInd G η ξ ≤ |B_const| * 1 :=
              mul_le_mul_of_nonneg_left (measMacroInd_le_one G η ξ) (abs_nonneg _)
          _ = |B_const| := mul_one _
  have hrhs_eq :
      ∫ ξ, θ ^ measLoopCount G ξ * g₂ ξ ∂loopPointLaw G t u =
        A_const * partitionFun G θ t u +
          B_const * ∫ ξ, θ ^ measLoopCount G ξ * measMacroInd G η ξ ∂loopPointLaw G t u := by
    have hsplit : (fun ξ ↦ θ ^ measLoopCount G ξ * g₂ ξ) =
        fun ξ ↦ θ ^ measLoopCount G ξ * A_const +
          θ ^ measLoopCount G ξ * (B_const * measMacroInd G η ξ) := by
      ext ξ; dsimp only [g₂]; ring
    rw [hsplit, integral_add hintA hintB, integral_mul_const, ← partitionFun_def,
      mul_comm _ A_const]
    have hmul : (fun ξ ↦ θ ^ measLoopCount G ξ * (B_const * measMacroInd G η ξ)) =
        fun ξ ↦ B_const * (θ ^ measLoopCount G ξ * measMacroInd G η ξ) := by
      ext ξ; ring
    rw [hmul, integral_const_mul]
  have hZ : 0 < partitionFun G θ t u := partitionFun_pos G hθ t u
  rw [loopDrift_eq G hθ hu0 hu1 ht, weightedLoopExp_eq G hθ t u,
    weightedLoopProb_macroLoopEvent G hθ t u η]
  calc (∫ ξ, θ ^ measLoopCount G ξ * g₁ ξ ∂loopPointLaw G t u) / partitionFun G θ t u
      ≤ (∫ ξ, θ ^ measLoopCount G ξ * g₂ ξ ∂loopPointLaw G t u) / partitionFun G θ t u :=
          div_le_div_of_nonneg_right hint_mono hZ.le
    _ = A_const + B_const * ((∫ ξ, θ ^ measLoopCount G ξ * measMacroInd G η ξ
          ∂loopPointLaw G t u) / partitionFun G θ t u) := by
          rw [hrhs_eq, add_div, mul_div_cancel_right₀ _ hZ.ne', mul_div_assoc]

end

end Papers.arxiv_2604_20514
