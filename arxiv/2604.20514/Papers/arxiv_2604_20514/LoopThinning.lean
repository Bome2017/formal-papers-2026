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
public import Papers.arxiv_2604_20514.LoopRescaling
public import Papers.arxiv_2604_20514.LoopMeasure

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.RandomMeasure.Determination
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# Poisson Thinning–Rescaling Coupling and Partition-Function Ratio Bounds

Proves the time-restriction and rescaling pushforward identity
`(loopPointLaw G t u).map (restrictRescaleMeas G p) = loopPointLaw G (p * t) u` via Laplace
functionals, and uses `LoopRescaling.loopCount_restrict_le` together with
`LoopRescaling.loopCount_scale_eq` to establish unconditional ratio and expected-loop bounds
between times `a` and `a + s` across all `θ > 0` and `u ∈ [0, 1]` without the paper's faulty
`λ(ω) ≤ n` step (`main.tex:1804, 1816–1824`).

## Main declarations

- `Papers.arxiv_2604_20514.restrictRescaleMeas`: measurable time-restriction and rescaling map
  on `Measure (MarkPoint G)`.
- `Papers.arxiv_2604_20514.loopPointLaw_map_restrictRescale`: Poisson thinning–rescaling identity
  `(loopPointLaw G t u).map (restrictRescaleMeas G p) = loopPointLaw G (p * t) u`.
- `Papers.arxiv_2604_20514.expectedLoopCount_sub_le`: `E^G_{1,a,u}[λ] - E^G_{1,a+s,u}[λ] ≤ n - 1`.
- `Papers.arxiv_2604_20514.partitionFun_mul_le_of_le_one`,
  `Papers.arxiv_2604_20514.partitionFun_le_mul_of_one_le`: sharp partition-function ratio bounds
  across `[a, a + s]` replacing `main.tex:1816–1824`.
- `Papers.arxiv_2604_20514.log_partitionFun_sub_le_of_le_one`,
  `Papers.arxiv_2604_20514.le_log_partitionFun_sub_of_one_le`: logarithmic increments over
  `[a, a + s]`.

## Source correspondence

- `main.tex`: Section 5.1 (`prop:abstract-averaged`, `1800–1847`).

## Formalization Notes

- Replaces the faulty `λ(ω) ≤ n` bound (`main.tex:1804, 1816–1824`) by the exact Poisson
  thinning–rescaling coupling and `loopCount_restrict_le`.
-/

open Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_20514

public section

/-! ### 1. Measurable restriction–rescaling map on point measures -/

/-- Time-restriction set `{z : MarkPoint G | unitCoord z.2.1 < p}`. -/
noncomputable def restrictRescaleSet {V : Type*} (G : SimpleGraph V) (p : ℝ) :
    Set (MarkPoint G) :=
  {z : MarkPoint G | unitCoord z.2.1 < p}

/-- Coordinate map rescaling `[0, p)` onto `[0, 1)` on `MarkPoint G`. -/
noncomputable def restrictRescaleMap {V : Type*} (G : SimpleGraph V) (p : ℝ) :
    MarkPoint G → MarkPoint G :=
  fun z ↦ (z.1, rescaleCoord p z.2.1, z.2.2)

/-- Measurable restriction to `[0, p)` followed by linear rescaling `[0, p) → [0, 1)` on
point measures over `MarkPoint G`. -/
noncomputable def restrictRescaleMeas {V : Type*} (G : SimpleGraph V) (p : ℝ)
    (ξ : Measure (MarkPoint G)) : Measure (MarkPoint G) :=
  (ξ.restrict (restrictRescaleSet G p)).map (restrictRescaleMap G p)

lemma restrictRescaleMeas_def {V : Type*} (G : SimpleGraph V) (p : ℝ)
    (ξ : Measure (MarkPoint G)) :
    restrictRescaleMeas G p ξ =
      (ξ.restrict (restrictRescaleSet G p)).map (restrictRescaleMap G p) := (rfl)

private lemma measurableSet_restrictRescaleSet {V : Type*} (G : SimpleGraph V) (p : ℝ) :
    MeasurableSet (restrictRescaleSet G p) :=
  (measurableSet_Iio (a := p)).preimage
    (measurable_unitCoord.comp (measurable_fst.comp measurable_snd))

private lemma measurable_rescaleCoord (p : ℝ) : Measurable (rescaleCoord p) := by
  have hmk : Measurable ((↑) : ℝ → UnitAddCircle) := AddCircle.measurable_mk'
  have hdiv : Measurable fun s : UnitAddCircle ↦ ((unitCoord s / p : ℝ) : UnitAddCircle) :=
    hmk.comp (measurable_unitCoord.div_const p)
  have hset : MeasurableSet {s : UnitAddCircle | unitCoord s < p} :=
    measurableSet_Iio.preimage measurable_unitCoord
  rw [funext (rescaleCoord_def p)]
  exact Measurable.ite hset hdiv measurable_const

private lemma measurable_restrictRescaleMap {V : Type*} (G : SimpleGraph V) (p : ℝ) :
    Measurable (restrictRescaleMap G p) :=
  measurable_fst.prodMk
    ((measurable_rescaleCoord p).comp (measurable_fst.comp measurable_snd) |>.prodMk
      (measurable_snd.comp measurable_snd))

lemma measurable_restrictRescaleMeas {V : Type*} (G : SimpleGraph V) (p : ℝ) :
    Measurable (restrictRescaleMeas G p) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have heq : (fun ξ : Measure (MarkPoint G) ↦ restrictRescaleMeas G p ξ S) =
      fun ξ ↦ ξ (restrictRescaleMap G p ⁻¹' S ∩ restrictRescaleSet G p) := by
    ext ξ
    rw [restrictRescaleMeas_def,
      Measure.map_apply (measurable_restrictRescaleMap G p) hS,
      Measure.restrict_apply (hS.preimage (measurable_restrictRescaleMap G p))]
  rw [heq]
  exact Measure.measurable_coe
    ((hS.preimage (measurable_restrictRescaleMap G p)).inter (measurableSet_restrictRescaleSet G p))

/-! ### 2. Poisson thinning–rescaling pushforward identity via Laplace functionals -/

private lemma map_restrict_map_finitePoissonLawOf {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    {φ : X → Y} (hφ : Measurable φ) :
    μ.finitePoissonLawOf.map (fun ξ : Measure X ↦ (ξ.restrict A).map φ) =
      ((μ.restrict A).map φ).finitePoissonLawOf := by
  have _ : IsFiniteMeasure ((μ.restrict A).map φ) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ A)) (measure_lt_top μ univ)
  have hT : Measurable fun ξ : Measure X ↦ (ξ.restrict A).map φ := by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have heq : (fun ξ : Measure X ↦ ((ξ.restrict A).map φ) S) =
        fun ξ ↦ ξ (φ ⁻¹' S ∩ A) := by
      ext ξ
      rw [Measure.map_apply hφ hS, Measure.restrict_apply (hS.preimage hφ)]
    rw [heq]
    exact Measure.measurable_coe ((hS.preimage hφ).inter hA)
  calc μ.finitePoissonLawOf.map (fun ξ ↦ (ξ.restrict A).map φ)
      = ((μ.restrict A).map φ).finitePoissonLawOf.map id := by
        refine Measure.map_eq_of_laplaceFunctional_eq hT.aemeasurable measurable_id.aemeasurable
          fun f hf ↦ ?_
        rw [Measure.laplaceFunctional_map_measure _ _ hφ hf,
          Measure.laplaceFunctional_restrict _ _ hA _]
        change μ.finitePoissonLawOf.laplaceFunctional id (A.indicator (f ∘ φ)) = _
        rw [Measure.laplaceFunctional_finitePoissonLawOf μ (hf.comp hφ |>.indicator hA),
          Measure.laplaceFunctional_finitePoissonLawOf ((μ.restrict A).map φ) hf]
        congr 1
        have hind : (fun x : X ↦ 1 - (ENNReal.expNeg (A.indicator (f ∘ φ) x) : ℝ≥0∞)) =
            A.indicator (fun x ↦ 1 - (ENNReal.expNeg (f (φ x)) : ℝ≥0∞)) := by
          ext x
          by_cases hx : x ∈ A
          · simp [hx]
          · simp [hx, ENNReal.expNeg_zero]
        have hm_sub : Measurable fun y : Y ↦ 1 - (ENNReal.expNeg (f y) : ℝ≥0∞) :=
          measurable_const.sub (measurable_coe_nnreal_ennreal.comp
            (ENNReal.continuous_expNeg.measurable.comp hf))
        rw [hind, lintegral_indicator hA, MeasureTheory.lintegral_map hm_sub hφ]
    _ = ((μ.restrict A).map φ).finitePoissonLawOf := Measure.map_id

private lemma volume_restrict_map_rescaleCoord {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ((volume : Measure UnitAddCircle).restrict {s : UnitAddCircle | unitCoord s < p}).map
        (rescaleCoord p) =
      ENNReal.ofReal p • (volume : Measure UnitAddCircle) := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have hS : MeasurableSet {s : UnitAddCircle | unitCoord s < p} :=
    measurableSet_Iio.preimage measurable_unitCoord
  have hr : Measurable (rescaleCoord p) := measurable_rescaleCoord p
  refine Measure.ext fun U hU ↦ ?_
  rw [Measure.map_apply hr hU, Measure.restrict_apply (hU.preimage hr),
    smul_apply, smul_eq_mul]
  have hL := AddCircle.add_projection_respects_measure (T := (1 : ℝ)) 0
    ((hU.preimage hr).inter hS)
  have hR := AddCircle.add_projection_respects_measure (T := (1 : ℝ)) 0 hU
  rw [zero_add] at hL hR
  rw [hL, hR]
  have hae_Ioc : ∀ (E : Set ℝ),
      (volume : Measure ℝ) (E ∩ Ioc 0 1) = (volume : Measure ℝ) (E ∩ Ioo 0 1) := fun E ↦ by
    have hdiff : (E ∩ Ioc 0 1) \ (E ∩ Ioo 0 1) ⊆ {1} := by
      rintro x ⟨⟨_, h0, h1⟩, hn⟩
      by_contra hx1
      exact hn ⟨‹_›, h0, lt_of_le_of_ne h1 hx1⟩
    have hnull : (volume : Measure ℝ) ((E ∩ Ioc 0 1) \ (E ∩ Ioo 0 1)) = 0 :=
      measure_mono_null hdiff (by simp)
    have hsub : E ∩ Ioo 0 1 ⊆ E ∩ Ioc 0 1 := fun x ⟨hx, h0, h1⟩ ↦ ⟨hx, h0, h1.le⟩
    exact le_antisymm
      (by
        calc volume (E ∩ Ioc 0 1)
            ≤ volume ((E ∩ Ioo 0 1) ∪ ((E ∩ Ioc 0 1) \ (E ∩ Ioo 0 1))) :=
              measure_mono fun x hx ↦ by
                by_cases h : x ∈ E ∩ Ioo 0 1
                · exact Or.inl h
                · exact Or.inr ⟨hx, h⟩
          _ ≤ volume (E ∩ Ioo 0 1) + volume ((E ∩ Ioc 0 1) \ (E ∩ Ioo 0 1)) :=
              measure_union_le _ _
          _ = volume (E ∩ Ioo 0 1) := by rw [hnull, add_zero])
      (measure_mono hsub)
  rw [hae_Ioc, hae_Ioc]
  let E : Set ℝ := (QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' U ∩ Ioo 0 1
  have hEm : MeasurableSet E :=
    (hU.preimage AddCircle.measurable_mk').inter measurableSet_Ioo
  have hpre :
      (QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' (rescaleCoord p ⁻¹' U ∩
          {s : UnitAddCircle | unitCoord s < p}) ∩ Ioo 0 1 =
        (fun x : ℝ ↦ p⁻¹ * x) ⁻¹' E := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, Set.mem_ofPred_eq, E]
    constructor
    · rintro ⟨⟨hxU, hxp⟩, hx0, hx1⟩
      have hico : x ∈ Ico (0 : ℝ) (0 + 1) := ⟨hx0.le, by linarith⟩
      have huc : unitCoord (x : UnitAddCircle) = x := by
        rw [unitCoord_def, AddCircle.equivIco_coe_eq hico]
      have hxp' : x < p := huc ▸ hxp
      have hr_eq : rescaleCoord p (x : UnitAddCircle) = ((x / p : ℝ) : UnitAddCircle) := by
        rw [rescaleCoord_def, ite_eq_left_iff.mpr fun h ↦ absurd hxp h, huc]
      rw [hr_eq] at hxU
      have hdiv_eq : p⁻¹ * x = x / p := by ring
      rw [hdiv_eq]
      exact ⟨hxU, div_pos hx0 hp0, (div_lt_one hp0).mpr hxp'⟩
    · rintro ⟨hxU, hy0, hy1⟩
      have hx0 : 0 < x := by
        have := mul_lt_mul_of_pos_left hy0 hp0
        rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul] at this
        exact this
      have hxp : x < p := by
        have := mul_lt_mul_of_pos_left hy1 hp0
        rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul] at this
        exact this
      have hx1 : x < 1 := hxp.trans hp1
      have hico : x ∈ Ico (0 : ℝ) (0 + 1) := ⟨hx0.le, by linarith⟩
      have huc : unitCoord (x : UnitAddCircle) = x := by
        rw [unitCoord_def, AddCircle.equivIco_coe_eq hico]
      have hlt_uc : unitCoord (x : UnitAddCircle) < p := huc.symm ▸ hxp
      have hr_eq : rescaleCoord p (x : UnitAddCircle) = ((p⁻¹ * x : ℝ) : UnitAddCircle) := by
        rw [rescaleCoord_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt_uc h, huc, div_eq_inv_mul]
      refine ⟨⟨?_, hlt_uc⟩, hx0, hx1⟩
      simpa [hr_eq] using hxU
  rw [hpre]
  have hmap := Real.map_volume_mul_left (inv_ne_zero hp0.ne')
  have hval := congrArg (fun μ : Measure ℝ ↦ μ E) hmap
  rw [Measure.map_apply (measurable_const_mul _) hEm, smul_apply, smul_eq_mul] at hval
  rw [hval, inv_inv, abs_of_pos hp0]

lemma loopPointLaw_map_restrictRescale {V : Type*} [Finite V] (G : SimpleGraph V)
    {t u p : ℝ} (ht : 0 ≤ t) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (loopPointLaw G t u).map (restrictRescaleMeas G p) = loopPointLaw G (p * t) u := by
  have _ : IsFiniteMeasure (baseIntensity G t u) := instIsFiniteMeasureBaseIntensity G t u
  have _ : IsProbabilityMeasure (markTypeMeasure u) := isProbabilityMeasure_markTypeMeasure hu0 hu1
  have hfin_edge : Finite (GraphEdge G) :=
    Finite.of_injective (fun e : GraphEdge G ↦ e.val) fun a b h ↦ GraphEdge.ext h
  have _ : IsFiniteMeasure (Measure.count : Measure (GraphEdge G)) := ⟨by simp⟩
  have hT_eq : restrictRescaleMeas G p =
      fun ξ : Measure (MarkPoint G) ↦
        (ξ.restrict (restrictRescaleSet G p)).map (restrictRescaleMap G p) := rfl
  rw [loopPointLaw_def, hT_eq, map_restrict_map_finitePoissonLawOf (baseIntensity G t u)
    (measurableSet_restrictRescaleSet G p) (measurable_restrictRescaleMap G p),
    loopPointLaw_def]
  congr 1
  let A_S1 : Set UnitAddCircle := {s : UnitAddCircle | unitCoord s < p}
  have hA_eq : restrictRescaleSet G p =
      (Set.univ : Set (GraphEdge G)) ×ˢ (A_S1 ×ˢ (Set.univ : Set LoopMark)) := by
    ext ⟨e, s, mk⟩; simp [restrictRescaleSet, A_S1]
  have hprod_rest :
      (((Measure.count : Measure (GraphEdge G)).prod
          ((volume : Measure UnitAddCircle).prod (markTypeMeasure u))).restrict
          (restrictRescaleSet G p)) =
        (Measure.count : Measure (GraphEdge G)).prod
          (((volume : Measure UnitAddCircle).restrict A_S1).prod (markTypeMeasure u)) := by
    rw [hA_eq, ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_univ]
  have hprod_map :
      (((Measure.count : Measure (GraphEdge G)).prod
          (((volume : Measure UnitAddCircle).restrict A_S1).prod (markTypeMeasure u))).map
          (restrictRescaleMap G p)) =
        (Measure.count : Measure (GraphEdge G)).prod
          ((((volume : Measure UnitAddCircle).restrict A_S1).map (rescaleCoord p)).prod
            (markTypeMeasure u)) := by
    have hmr : Measurable (rescaleCoord p) := measurable_rescaleCoord p
    have hinner :
        (((volume : Measure UnitAddCircle).restrict A_S1).map (rescaleCoord p)).prod
            ((markTypeMeasure u).map id) =
          (((volume : Measure UnitAddCircle).restrict A_S1).prod (markTypeMeasure u)).map
            (Prod.map (rescaleCoord p) id) :=
      Measure.map_prod_map ((volume : Measure UnitAddCircle).restrict A_S1) (markTypeMeasure u)
        hmr measurable_id
    have houter :
        ((Measure.count : Measure (GraphEdge G)).map id).prod
            ((((volume : Measure UnitAddCircle).restrict A_S1).prod (markTypeMeasure u)).map
              (Prod.map (rescaleCoord p) id)) =
          ((Measure.count : Measure (GraphEdge G)).prod
              (((volume : Measure UnitAddCircle).restrict A_S1).prod (markTypeMeasure u))).map
            (Prod.map id (Prod.map (rescaleCoord p) id)) :=
      Measure.map_prod_map (Measure.count : Measure (GraphEdge G))
        (((volume : Measure UnitAddCircle).restrict A_S1).prod (markTypeMeasure u))
        measurable_id (hmr.prodMap measurable_id)
    rw [Measure.map_id] at hinner houter
    have hmap_eq : restrictRescaleMap G p = Prod.map id (Prod.map (rescaleCoord p) id) := rfl
    rw [hmap_eq, ← houter, ← hinner]
  rw [baseIntensity_def, Measure.restrict_smul, Measure.map_smul, hprod_rest, hprod_map,
    volume_restrict_map_rescaleCoord hp, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, ← ENNReal.ofReal_mul ht, mul_comm t p, ← baseIntensity_def]
  exact (measurable_restrictRescaleMap G p).aemeasurable

/-! ### 3. Configuration agreement and ratio bounds across `[a, a + s]` -/

private lemma restrict_dirac_of_mem {α : Type*} [MeasurableSpace α] {A : Set α}
    (hA : MeasurableSet A) {z : α} (hz : z ∈ A) :
    (Measure.dirac z).restrict A = Measure.dirac z := by
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.restrict_apply hS, Measure.dirac_apply' _ (hS.inter hA),
    Measure.dirac_apply' _ hS]
  by_cases hzs : z ∈ S
  · simp [hzs, hz]
  · simp [hzs]

private lemma restrict_dirac_of_notMem {α : Type*} [MeasurableSpace α] {A : Set α}
    (hA : MeasurableSet A) {z : α} (hz : z ∉ A) :
    (Measure.dirac z).restrict A = 0 := by
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.restrict_apply hS, Measure.dirac_apply' _ (hS.inter hA), zero_apply]
  simp [hz]

private lemma restrict_finset_sum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i).restrict A = ∑ i ∈ s, (μ i).restrict A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.restrict_add, ih]

private lemma map_finset_sum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hf, ih]

lemma restrictRescaleMeas_toMeasure {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    restrictRescaleMeas G p ω.toMeasure =
      (mapTimes (restrictConfig ω p) (rescaleCoord p)).toMeasure := by
  classical
  let ωp := restrictConfig ω p
  let ωr := mapTimes ωp (rescaleCoord p)
  have hA : MeasurableSet (restrictRescaleSet G p) := measurableSet_restrictRescaleSet G p
  have hφ : Measurable (restrictRescaleMap G p) := measurable_restrictRescaleMap G p
  have hstep1 : ω.toMeasure.restrict (restrictRescaleSet G p) = ωp.toMeasure := by
    have hfin_p : ωp.toFinset = ω.toFinset.filter (· ∈ restrictRescaleSet G p) := by
      ext z
      rw [mem_toFinset_iff, Finset.mem_filter, mem_toFinset_iff]
      change ωp.mark z.2.1 = some (z.1, z.2.2) ↔
        ω.mark z.2.1 = some (z.1, z.2.2) ∧ unitCoord z.2.1 < p
      constructor
      · intro hm
        have hlt : unitCoord z.2.1 < p := by
          by_contra hge
          dsimp only [ωp] at hm
          rw [restrictConfig_def] at hm
          dsimp only at hm
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge] at hm
          simp at hm
        rw [show ωp.mark z.2.1 = ω.mark z.2.1 from mark_restrictConfig_of_lt ω hlt] at hm
        exact ⟨hm, hlt⟩
      · rintro ⟨hm, hlt⟩
        rwa [show ωp.mark z.2.1 = ω.mark z.2.1 from mark_restrictConfig_of_lt ω hlt]
    rw [TimedConfig.toMeasure_def, TimedConfig.toMeasure_def, restrict_finset_sum_measure, hfin_p,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : z ∈ restrictRescaleSet G p
    · rw [restrict_dirac_of_mem hA hz, ite_eq_left_iff.mpr fun h ↦ absurd hz h]
    · rw [restrict_dirac_of_notMem hA hz, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
  have hlt_times : ∀ s ∈ ωp.times, unitCoord s < p := fun s hs ↦ by
    dsimp only [ωp] at hs
    rw [times_restrictConfig] at hs
    exact (Finset.mem_filter.1 hs).2
  have hinj_cut : Set.InjOn (rescaleCoord p) (cutTimes ωp) := by
    intro a ha b hb hab
    have hlt_cut : ∀ s ∈ cutTimes ωp, unitCoord s < p := fun s hs ↦ by
      rcases (mem_cutTimes_iff ωp s).1 hs with rfl | hs'
      · simpa [unitCoord_zero] using hp.1
      · exact hlt_times s hs'
    have h1 := unitCoord_rescaleCoord hp.1 (hlt_cut a ha)
    have h2 := unitCoord_rescaleCoord hp.1 (hlt_cut b hb)
    have huc : unitCoord a / p = unitCoord b / p :=
      h1.symm.trans ((congrArg unitCoord hab).trans h2)
    exact unitCoord_injective (div_left_inj₀ hp.1.ne' |>.mp huc)
  have hfin_r : ωr.toFinset = ωp.toFinset.image (restrictRescaleMap G p) := by
    ext ⟨e, t, mk⟩
    simp only [Finset.mem_image, mem_toFinset_iff, Prod.ext_iff]
    constructor
    · intro hm
      have ht_mem : t ∈ ωr.times := (ωr.mem_times_iff t).2 (by simp [hm])
      dsimp only [ωr] at ht_mem hm
      rw [times_mapTimes] at ht_mem
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht_mem
      rw [mark_mapTimes_of_injOn ωp hinj_cut (times_subset_cutTimes ωp hs)] at hm
      exact ⟨(e, s, mk), hm, rfl, rfl, rfl⟩
    · rintro ⟨⟨e', s, mk'⟩, hm, he, ht, hmk⟩
      dsimp only [restrictRescaleMap] at he ht hmk
      subst he ht hmk
      have hs : s ∈ ωp.times := (ωp.mem_times_iff s).2 (by simp [hm])
      dsimp only [ωr]
      rwa [mark_mapTimes_of_injOn ωp hinj_cut (times_subset_cutTimes ωp hs)]
  have hinj_fin : Set.InjOn (restrictRescaleMap G p) (ωp.toFinset : Set (MarkPoint G)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, mem_toFinset_iff] at ha hb
    have hts : rescaleCoord p a.2.1 = rescaleCoord p b.2.1 := congrArg (fun q ↦ q.2.1) hab
    have ha_cut : a.2.1 ∈ cutTimes ωp :=
      times_subset_cutTimes ωp ((ωp.mem_times_iff _).2 (by simp [ha]))
    have hb_cut : b.2.1 ∈ cutTimes ωp :=
      times_subset_cutTimes ωp ((ωp.mem_times_iff _).2 (by simp [hb]))
    have hs_eq : a.2.1 = b.2.1 := hinj_cut ha_cut hb_cut hts
    rw [hs_eq] at ha
    have hm_eq := ha.symm.trans hb
    obtain ⟨he, hmk⟩ := Prod.mk.inj (Option.some.inj hm_eq)
    rcases a with ⟨ae, as, amk⟩
    rcases b with ⟨be, bs, bmk⟩
    dsimp only at hs_eq he hmk
    exact Prod.ext he (Prod.ext hs_eq hmk)
  rw [restrictRescaleMeas_def, hstep1, TimedConfig.toMeasure_def, map_finset_sum_measure _ _ hφ,
    TimedConfig.toMeasure_def, hfin_r, Finset.sum_image (fun x hx y hy ↦ hinj_fin hx hy)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  exact Measure.map_dirac' hφ z

private lemma integral_restrictRescale_eq {V : Type*} [Finite V] (G : SimpleGraph V)
    {u a s : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ha : 0 < a) (hs : 0 < s)
    {F : Measure (MarkPoint G) → ℝ} (hFm : StronglyMeasurable F)
    (hFint : Integrable F (loopPointLaw G a u)) :
    (∫ ξ, F ξ ∂loopPointLaw G a u =
        ∫ ξ, F (restrictRescaleMeas G (a / (a + s)) ξ) ∂loopPointLaw G (a + s) u) ∧
      Integrable (fun ξ ↦ F (restrictRescaleMeas G (a / (a + s)) ξ))
        (loopPointLaw G (a + s) u) := by
  have has_pos : 0 < a + s := by linarith
  have hp : a / (a + s) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos ha has_pos, (div_lt_one has_pos).mpr (by linarith)⟩
  have hpt : a / (a + s) * (a + s) = a := div_mul_cancel₀ a has_pos.ne'
  have hmap :
      (loopPointLaw G (a + s) u).map (restrictRescaleMeas G (a / (a + s))) =
        loopPointLaw G a u := by
    rw [loopPointLaw_map_restrictRescale G has_pos.le hu0 hu1 hp, hpt]
  refine ⟨?_, ?_⟩
  · rw [← hmap, integral_map (measurable_restrictRescaleMeas G _).aemeasurable
      hFm.aestronglyMeasurable]
  · change Integrable (F ∘ restrictRescaleMeas G (a / (a + s))) (loopPointLaw G (a + s) u)
    rw [← integrable_map_measure hFm.aestronglyMeasurable
      (measurable_restrictRescaleMeas G _).aemeasurable, hmap]
    exact hFint

private lemma ae_loopCount_restrict_le {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {u a s : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ha : 0 < a) (hs : 0 < s) :
    ∀ᵐ ξ ∂loopPointLaw G (a + s) u,
      measLoopCount G (restrictRescaleMeas G (a / (a + s)) ξ) ≤
        measLoopCount G ξ + (Fintype.card V - 1) := by
  have has_pos : 0 < a + s := by linarith
  have hp : a / (a + s) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos ha has_pos, (div_lt_one has_pos).mpr (by linarith)⟩
  filter_upwards [ae_exists_toMeasure_loopPointLaw G has_pos.le hu0 hu1] with ξ ⟨ω, hω⟩
  rw [hω, restrictRescaleMeas_toMeasure ω hp, measLoopCount_toMeasure, measLoopCount_toMeasure,
    loopCount_scale_eq ω hp]
  have hle := loopCount_restrict_le ω hp
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

lemma expectedLoopCount_sub_le {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {u a s : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ha : 0 ≤ a) (hs : 0 < s) :
    weightedLoopExp G 1 a u (fun ξ ↦ (measLoopCount G ξ : ℝ)) -
        weightedLoopExp G 1 (a + s) u (fun ξ ↦ (measLoopCount G ξ : ℝ)) ≤
      (Fintype.card V : ℝ) - 1 := by
  have h_eq : ∀ t : ℝ,
      weightedLoopExp G 1 t u (fun ξ ↦ (measLoopCount G ξ : ℝ)) =
        ∫ ξ, (measLoopCount G ξ : ℝ) ∂loopPointLaw G t u := fun t ↦ by
    rw [weightedLoopExp_eq G one_pos t u, partitionFun_one, div_one]
    simp_rw [one_pow, one_mul]
  rw [h_eq a, h_eq (a + s)]
  have hm_cnt : StronglyMeasurable fun ξ : Measure (MarkPoint G) ↦ (measLoopCount G ξ : ℝ) :=
    ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
      (measurable_measLoopCount G)).stronglyMeasurable
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [loopPointLaw_zero_time, integral_dirac' _ 0 hm_cnt]
    have h0 : (0 : Measure (MarkPoint G)) = (TimedConfig.empty G).toMeasure := by
      have hem : (TimedConfig.empty G).toFinset = ∅ :=
        Finset.eq_empty_iff_forall_notMem.2 fun z hz ↦ by simp [mem_toFinset_iff] at hz
      rw [TimedConfig.toMeasure_def, hem, Finset.sum_empty]
    rw [h0, measLoopCount_toMeasure, loopCount_empty, Nat.card_eq_fintype_card, zero_add]
    have hge1 : ∀ᵐ ξ ∂loopPointLaw G s u, (1 : ℝ) ≤ (measLoopCount G ξ : ℝ) := by
      filter_upwards [ae_exists_toMeasure_loopPointLaw G hs.le hu0 hu1] with ξ ⟨ω, hω⟩
      rw [hω, measLoopCount_toMeasure]
      exact_mod_cast loopCount_pos ω
    have h1 : (1 : ℝ) ≤ ∫ ξ, (measLoopCount G ξ : ℝ) ∂loopPointLaw G s u := by
      calc (1 : ℝ) = ∫ _ξ, (1 : ℝ) ∂loopPointLaw G s u := by simp
        _ ≤ ∫ ξ, (measLoopCount G ξ : ℝ) ∂loopPointLaw G s u :=
            integral_mono_ae (integrable_const _) (integrable_measLoopCount G s u) hge1
    linarith
  · obtain ⟨hpull, hcomp_int⟩ := integral_restrictRescale_eq G hu0 hu1 ha_pos hs hm_cnt
      (integrable_measLoopCount G a u)
    have hae : ∀ᵐ ξ ∂loopPointLaw G (a + s) u,
        (measLoopCount G (restrictRescaleMeas G (a / (a + s)) ξ) : ℝ) ≤
          (measLoopCount G ξ : ℝ) + ((Fintype.card V : ℝ) - 1) := by
      filter_upwards [ae_loopCount_restrict_le G hu0 hu1 ha_pos hs] with ξ hle
      have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
      have hle' : measLoopCount G (restrictRescaleMeas G (a / (a + s)) ξ) + 1 ≤
          measLoopCount G ξ + Fintype.card V := by omega
      have hleR : (measLoopCount G (restrictRescaleMeas G (a / (a + s)) ξ) : ℝ) + 1 ≤
          (measLoopCount G ξ : ℝ) + (Fintype.card V : ℝ) := by exact_mod_cast hle'
      linarith
    have hint_rhs : Integrable (fun ξ ↦ (measLoopCount G ξ : ℝ) + ((Fintype.card V : ℝ) - 1))
        (loopPointLaw G (a + s) u) :=
      (integrable_measLoopCount G (a + s) u).add (integrable_const _)
    have hbound :
        ∫ ξ, (measLoopCount G (restrictRescaleMeas G (a / (a + s)) ξ) : ℝ)
            ∂loopPointLaw G (a + s) u ≤
          (∫ ξ, (measLoopCount G ξ : ℝ) ∂loopPointLaw G (a + s) u) +
            ((Fintype.card V : ℝ) - 1) := by
      calc ∫ ξ, (measLoopCount G (restrictRescaleMeas G (a / (a + s)) ξ) : ℝ)
              ∂loopPointLaw G (a + s) u
          ≤ ∫ ξ, ((measLoopCount G ξ : ℝ) + ((Fintype.card V : ℝ) - 1))
              ∂loopPointLaw G (a + s) u := integral_mono_ae hcomp_int hint_rhs hae
        _ = (∫ ξ, (measLoopCount G ξ : ℝ) ∂loopPointLaw G (a + s) u) +
              ((Fintype.card V : ℝ) - 1) := by
            rw [integral_add (integrable_measLoopCount G (a + s) u) (integrable_const _),
              integral_const, probReal_univ, one_smul]
    rw [hpull]
    linarith

lemma partitionFun_mul_le_of_le_one {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {θ u a s : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (ha : 0 ≤ a) (hs : 0 < s) :
    θ ^ (Fintype.card V - 1) * partitionFun G θ (a + s) u ≤ partitionFun G θ a u := by
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add, partitionFun_zero_time]
    have hle := partitionFun_le_of_le_one G hθ0 hθ1 hs.le hu0 hu1
    have hpow : θ ^ (Fintype.card V - 1) * θ ≤ θ ^ Fintype.card V := by
      rw [← pow_succ, Nat.sub_add_cancel hn1]
    exact (mul_le_mul_of_nonneg_left hle (pow_nonneg hθ0.le _)).trans hpow
  · have hm_pow : StronglyMeasurable fun ξ : Measure (MarkPoint G) ↦ θ ^ measLoopCount G ξ :=
      ((Measurable.of_discrete (f := fun k : ℕ ↦ θ ^ k)).comp
        (measurable_measLoopCount G)).stronglyMeasurable
    obtain ⟨hpull, hcomp_int⟩ := integral_restrictRescale_eq G hu0 hu1 ha_pos hs hm_pow
      (integrable_pow_measLoopCount G θ a u hθ0.le)
    have hae : ∀ᵐ ξ ∂loopPointLaw G (a + s) u,
        θ ^ (Fintype.card V - 1) * θ ^ measLoopCount G ξ ≤
          θ ^ measLoopCount G (restrictRescaleMeas G (a / (a + s)) ξ) := by
      filter_upwards [ae_loopCount_restrict_le G hu0 hu1 ha_pos hs] with ξ hle
      rw [← pow_add]
      exact pow_le_pow_of_le_one hθ0.le hθ1 (by omega)
    have hint_lhs : Integrable (fun ξ ↦ θ ^ (Fintype.card V - 1) * θ ^ measLoopCount G ξ)
        (loopPointLaw G (a + s) u) :=
      (integrable_pow_measLoopCount G θ (a + s) u hθ0.le).const_mul _
    rw [partitionFun_def, partitionFun_def, hpull, ← integral_const_mul]
    exact integral_mono_ae hint_lhs hcomp_int hae

lemma partitionFun_le_mul_of_one_le {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {θ u a s : ℝ} (hθ : 1 ≤ θ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (ha : 0 ≤ a) (hs : 0 < s) :
    partitionFun G θ a u ≤ θ ^ (Fintype.card V - 1) * partitionFun G θ (a + s) u := by
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add, partitionFun_zero_time]
    have hge := le_partitionFun_of_one_le G hθ hs.le hu0 hu1
    have hpow : θ ^ Fintype.card V ≤ θ ^ (Fintype.card V - 1) * θ := by
      rw [← pow_succ, Nat.sub_add_cancel hn1]
    exact hpow.trans (mul_le_mul_of_nonneg_left hge (pow_nonneg hθ0.le _))
  · have hm_pow : StronglyMeasurable fun ξ : Measure (MarkPoint G) ↦ θ ^ measLoopCount G ξ :=
      ((Measurable.of_discrete (f := fun k : ℕ ↦ θ ^ k)).comp
        (measurable_measLoopCount G)).stronglyMeasurable
    obtain ⟨hpull, hcomp_int⟩ := integral_restrictRescale_eq G hu0 hu1 ha_pos hs hm_pow
      (integrable_pow_measLoopCount G θ a u hθ0.le)
    have hae : ∀ᵐ ξ ∂loopPointLaw G (a + s) u,
        θ ^ measLoopCount G (restrictRescaleMeas G (a / (a + s)) ξ) ≤
          θ ^ (Fintype.card V - 1) * θ ^ measLoopCount G ξ := by
      filter_upwards [ae_loopCount_restrict_le G hu0 hu1 ha_pos hs] with ξ hle
      rw [← pow_add]
      exact pow_le_pow_right₀ hθ (by omega)
    have hint_rhs : Integrable (fun ξ ↦ θ ^ (Fintype.card V - 1) * θ ^ measLoopCount G ξ)
        (loopPointLaw G (a + s) u) :=
      (integrable_pow_measLoopCount G θ (a + s) u hθ0.le).const_mul _
    rw [partitionFun_def, partitionFun_def, hpull, ← integral_const_mul]
    exact integral_mono_ae hcomp_int hint_rhs hae

lemma log_partitionFun_sub_le_of_le_one {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {θ u a s : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (ha : 0 ≤ a) (hs : 0 < s) :
    Real.log (partitionFun G θ (a + s) u) - Real.log (partitionFun G θ a u) ≤
      (Fintype.card V : ℝ) * |Real.log θ| := by
  have hZa : 0 < partitionFun G θ a u := partitionFun_pos G hθ0 a u
  have hZas : 0 < partitionFun G θ (a + s) u := partitionFun_pos G hθ0 (a + s) u
  have hle := partitionFun_mul_le_of_le_one G hθ0 hθ1 hu0 hu1 ha hs
  have hlog : Real.log (θ ^ (Fintype.card V - 1) * partitionFun G θ (a + s) u) ≤
      Real.log (partitionFun G θ a u) :=
    Real.log_le_log (mul_pos (pow_pos hθ0 _) hZas) hle
  rw [Real.log_mul (pow_pos hθ0 _).ne' hZas.ne', Real.log_pow] at hlog
  have hlogθ : Real.log θ ≤ 0 := Real.log_nonpos hθ0.le hθ1
  have habs : |Real.log θ| = -Real.log θ := abs_of_nonpos hlogθ
  have hn_cast : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.sub_le (Fintype.card V) 1
  have hbound : ((Fintype.card V - 1 : ℕ) : ℝ) * (-Real.log θ) ≤
      (Fintype.card V : ℝ) * |Real.log θ| := by
    rw [habs]
    exact mul_le_mul_of_nonneg_right hn_cast (neg_nonneg.mpr hlogθ)
  linarith

lemma le_log_partitionFun_sub_of_one_le {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {θ u a s : ℝ} (hθ : 1 ≤ θ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (ha : 0 ≤ a) (hs : 0 < s) :
    -((Fintype.card V : ℝ) * |Real.log θ|) ≤
      Real.log (partitionFun G θ (a + s) u) - Real.log (partitionFun G θ a u) := by
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  have hZa : 0 < partitionFun G θ a u := partitionFun_pos G hθ0 a u
  have hZas : 0 < partitionFun G θ (a + s) u := partitionFun_pos G hθ0 (a + s) u
  have hle := partitionFun_le_mul_of_one_le G hθ hu0 hu1 ha hs
  have hlog : Real.log (partitionFun G θ a u) ≤
      Real.log (θ ^ (Fintype.card V - 1) * partitionFun G θ (a + s) u) :=
    Real.log_le_log hZa hle
  rw [Real.log_mul (pow_pos hθ0 _).ne' hZas.ne', Real.log_pow] at hlog
  have hlogθ : 0 ≤ Real.log θ := Real.log_nonneg hθ
  have habs : |Real.log θ| = Real.log θ := abs_of_nonneg hlogθ
  have hn_cast : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.sub_le (Fintype.card V) 1
  have hbound : ((Fintype.card V - 1 : ℕ) : ℝ) * Real.log θ ≤
      (Fintype.card V : ℝ) * |Real.log θ| := by
    rw [habs]
    exact mul_le_mul_of_nonneg_right hn_cast hlogθ
  linarith

end

end Papers.arxiv_2604_20514
