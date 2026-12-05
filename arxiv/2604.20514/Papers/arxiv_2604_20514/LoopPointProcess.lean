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
public import TauCeti.Probability.PointProcess.Poisson.Finite
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Poisson point process law for the random loop model

Constructs the marked Poisson point process `ρ^G_{t,u}` on `E × S^1 × {×, |}` via
`MeasureTheory.Measure.finitePoissonLawOf`, proves injectivity of `TimedConfig.toMeasure`,
defines the dyadic bin partition on `UnitAddCircle`, and shows that configurations under
`loopPointLaw` are almost surely simple finite point configurations (`∃ ω, ξ = ω.toMeasure`).

## Main declarations

- `Papers.arxiv_2604_20514.markTypeMeasure`, `Papers.arxiv_2604_20514.baseIntensity`,
  `Papers.arxiv_2604_20514.loopPointLaw`: intensity measure and Poisson point process law.
- `Papers.arxiv_2604_20514.dyadicInterval`, `Papers.arxiv_2604_20514.binAllSet`,
  `Papers.arxiv_2604_20514.binSet`: dyadic bin sets on `MarkPoint G`.
- `Papers.arxiv_2604_20514.toMeasure_injective`,
  `Papers.arxiv_2604_20514.ae_exists_toMeasure_loopPointLaw`: almost-sure representation by
  `TimedConfig G`.

## Source correspondence

- `main.tex`: Section 2.1 (`149–157`), Section 3.2 (`1014–1028`).
-/

open Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_20514

public section

/-! ### 1. Mark distribution, intensity measure, and Poisson point process law -/

/-- Distribution `u δ_× + (1 - u) δ_|` on `LoopMark`. -/
noncomputable def markTypeMeasure (u : ℝ) : Measure LoopMark :=
  ENNReal.ofReal u • Measure.dirac .cross + ENNReal.ofReal (1 - u) • Measure.dirac .bar

lemma markTypeMeasure_def (u : ℝ) :
    markTypeMeasure u =
      ENNReal.ofReal u • Measure.dirac .cross +
        ENNReal.ofReal (1 - u) • Measure.dirac .bar := (rfl)

@[simp]
lemma markTypeMeasure_cross (u : ℝ) :
    markTypeMeasure u {.cross} = ENNReal.ofReal u := by
  rw [markTypeMeasure_def]; simp

@[simp]
lemma markTypeMeasure_bar (u : ℝ) :
    markTypeMeasure u {.bar} = ENNReal.ofReal (1 - u) := by
  rw [markTypeMeasure_def]; simp

instance instIsFiniteMeasureMarkTypeMeasure (u : ℝ) :
    IsFiniteMeasure (markTypeMeasure u) :=
  ⟨by
    rw [markTypeMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    simp [ENNReal.add_lt_top]⟩

lemma markTypeMeasure_univ {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    markTypeMeasure u univ = 1 := by
  rw [markTypeMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add hu0 (sub_nonneg.mpr hu1)]
  simp

lemma isProbabilityMeasure_markTypeMeasure {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IsProbabilityMeasure (markTypeMeasure u) :=
  ⟨markTypeMeasure_univ hu0 hu1⟩

/-- Base intensity measure `t ds ⊗ (u δ_× + (1 - u) δ_|)` summed over edges of `G`. -/
noncomputable def baseIntensity {V : Type*} (G : SimpleGraph V) (t u : ℝ) :
    Measure (MarkPoint G) :=
  ENNReal.ofReal t •
    ((Measure.count : Measure (GraphEdge G)).prod
      ((volume : Measure UnitAddCircle).prod (markTypeMeasure u)))

lemma baseIntensity_def {V : Type*} (G : SimpleGraph V) (t u : ℝ) :
    baseIntensity G t u = ENNReal.ofReal t •
      ((Measure.count : Measure (GraphEdge G)).prod
        ((volume : Measure UnitAddCircle).prod (markTypeMeasure u))) := (rfl)

instance instIsFiniteMeasureBaseIntensity {V : Type*} [Finite V] (G : SimpleGraph V)
    (t u : ℝ) : IsFiniteMeasure (baseIntensity G t u) := by
  rw [baseIntensity_def]
  have hfin : Finite (GraphEdge G) :=
    Finite.of_injective (fun e : GraphEdge G ↦ e.val) fun a b h ↦ GraphEdge.ext h
  have : IsFiniteMeasure (Measure.count : Measure (GraphEdge G)) := ⟨by simp⟩
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

lemma baseIntensity_univ {V : Type*} [Fintype V] (G : SimpleGraph V)
    {t u : ℝ} (ht : 0 ≤ t) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    baseIntensity G t u univ = ENNReal.ofReal (t * Fintype.card (GraphEdge G)) := by
  rw [baseIntensity_def]
  have : IsFiniteMeasure (Measure.count : Measure (GraphEdge G)) :=
    ⟨by simp [Measure.count_apply_finite]⟩
  rw [smul_apply, smul_eq_mul, ← Set.univ_prod_univ, Measure.prod_prod,
    ← Set.univ_prod_univ, Measure.prod_prod, UnitAddCircle.measure_univ,
    markTypeMeasure_univ hu0 hu1, mul_one, mul_one,
    Measure.count_apply_finite _ (Set.toFinite _)]
  simp only [Set.Finite.toFinset_univ, Finset.card_univ]
  rw [ENNReal.ofReal_mul ht, ENNReal.ofReal_natCast]

/-- Poisson point process law `ρ^G_{t,u}` on `Measure (MarkPoint G)`. -/
noncomputable def loopPointLaw {V : Type*} (G : SimpleGraph V) (t u : ℝ) :
    Measure (Measure (MarkPoint G)) :=
  (baseIntensity G t u).finitePoissonLawOf

lemma loopPointLaw_def {V : Type*} (G : SimpleGraph V) (t u : ℝ) :
    loopPointLaw G t u = (baseIntensity G t u).finitePoissonLawOf := (rfl)

instance instIsProbabilityMeasureLoopPointLaw {V : Type*} [Finite V]
    (G : SimpleGraph V) (t u : ℝ) : IsProbabilityMeasure (loopPointLaw G t u) := by
  rw [loopPointLaw_def]; infer_instance

lemma loopPointLaw_zero_time {V : Type*} (G : SimpleGraph V) (u : ℝ) :
    loopPointLaw G 0 u = Measure.dirac 0 := by
  rw [loopPointLaw_def, baseIntensity_def]; simp

lemma isPoissonRandomMeasure_loopPointLaw {V : Type*} [Finite V]
    (G : SimpleGraph V) (t u : ℝ) :
    IsPoissonRandomMeasure (loopPointLaw G t u) id (baseIntensity G t u) := by
  classical
  by_cases hμ : baseIntensity G t u = 0
  · rw [loopPointLaw_def, hμ, Measure.finitePoissonLawOf_zero]
    by_cases hne : Nonempty (MarkPoint G)
    · let z : MarkPoint G := Classical.arbitrary _
      simpa only [TauCeti.Probability.finitePoissonLaw_zero, ENNReal.coe_zero, zero_smul] using
        isPoissonRandomMeasure_finitePoissonLaw 0 (Measure.dirac z)
    · rw [isPoissonRandomMeasure_iff]
      refine ⟨measurable_id, fun n A hA _ ↦ ?_, fun A _ htop ↦ by simp at htop⟩
      have heval : ∀ i (ω : Measure (MarkPoint G)), ω (A i) = 0 := fun i ω ↦ by
        simp [Set.eq_empty_of_forall_notMem fun x _ ↦ hne ⟨x⟩]
      constructor
      · rw [iIndepFun_iff]
        intro I f hf
        have hI : ∀ i ∈ I, MeasurableSet (f i) := fun i hi ↦ by
          rcases hf i hi with ⟨s, hs, hfs⟩
          rw [← hfs]
          exact hs.preimage (Measure.measurable_coe (hA i).1)
        rw [Measure.dirac_apply' _ (Finset.measurableSet_biInter _ hI)]
        have hrhs : ∀ i ∈ I, Measure.dirac (0 : Measure (MarkPoint G)) (f i) =
            (f i).indicator 1 0 :=
          fun i hi ↦ Measure.dirac_apply' _ (hI i hi)
        rw [Finset.prod_congr rfl hrhs]
        by_cases hall : ∀ i ∈ I, (0 : Measure (MarkPoint G)) ∈ f i
        · have hmem : (0 : Measure (MarkPoint G)) ∈ ⋂ i ∈ I, f i := by simpa using hall
          rw [Set.indicator_of_mem hmem]
          refine (Finset.prod_eq_one fun i hi ↦ ?_).symm
          exact Set.indicator_of_mem (hall i hi) _
        · have hnmem : (0 : Measure (MarkPoint G)) ∉ ⋂ i ∈ I, f i := fun h ↦ hall (by simpa using h)
          push Not at hall
          obtain ⟨i₀, hi₀, hni₀⟩ := hall
          rw [Set.indicator_of_notMem hnmem]
          refine (Finset.prod_eq_zero hi₀ ?_).symm
          exact Set.indicator_of_notMem hni₀ _
      · intro i
        simp only [FunLike.coe_zero, Pi.zero_apply, ENNReal.toNNReal_zero,
          TauCeti.Probability.poissonMeasure_zero]
        refine ⟨(Measure.measurable_coe (hA i).1).aemeasurable, ?_⟩
        change Measure.map (fun ω : Measure (MarkPoint G) ↦ ω (A i)) (Measure.dirac 0) = _
        rw [Measure.map_dirac' (Measure.measurable_coe (hA i).1),
          Measure.map_dirac' Measurable.of_discrete, heval i 0, Nat.cast_zero]
  · rw [loopPointLaw_def, Measure.finitePoissonLawOf_def]
    have : NeZero (baseIntensity G t u) := ⟨hμ⟩
    have hprm := isPoissonRandomMeasure_finitePoissonLaw
      (baseIntensity G t u univ).toNNReal ((baseIntensity G t u univ)⁻¹ • baseIntensity G t u)
    have hrate : ((baseIntensity G t u univ).toNNReal : ℝ≥0∞) •
        ((baseIntensity G t u univ)⁻¹ • baseIntensity G t u) = baseIntensity G t u := by
      rw [ENNReal.coe_toNNReal (measure_ne_top _ _), smul_smul,
        ENNReal.mul_inv_cancel (NeZero.ne (baseIntensity G t u univ)) (measure_ne_top _ _),
        one_smul]
    rwa [hrate] at hprm

/-! ### 2. `TimedConfig.toMeasure` injectivity and dyadic simplicity -/

lemma mem_toFinset_iff {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) (z : MarkPoint G) :
    z ∈ ω.toFinset ↔ ω.mark z.2.1 = some (z.1, z.2.2) := by
  classical
  rw [ω.toFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨s, _, hzs⟩
    split at hzs
    · rename_i em hm
      rcases z with ⟨e, t, mk⟩
      have ht : s.1 = t := congrArg (fun p ↦ p.2.1) hzs
      have he : em.1 = e := congrArg Prod.fst hzs
      have hmk : em.2 = mk := congrArg (fun p ↦ p.2.2) hzs
      subst ht; subst he; subst hmk
      exact hm
    · rename_i hm
      have hsome : (ω.mark s.1).isSome := (ω.mem_times_iff s.1).1 s.2
      simp [hm] at hsome
  · intro hz
    have hs : z.2.1 ∈ ω.times := (ω.mem_times_iff z.2.1).2 (by simp [hz])
    refine ⟨⟨z.2.1, hs⟩, Finset.mem_attach _ _, ?_⟩
    rcases z with ⟨e, t, mk⟩
    dsimp only at hz ⊢
    split
    · rename_i em hm
      rw [hz] at hm
      have h := Option.some.inj hm
      subst h
      rfl
    · rename_i hm
      rw [hz] at hm
      exact absurd hm (by simp)

private lemma sum_dirac_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι) (f : ι → α)
    (A : Set α) (hA : MeasurableSet A) :
    (∑ i ∈ s, Measure.dirac (f i)) A =
      ∑ i ∈ s, (by classical exact if f i ∈ A then (1 : ℝ≥0∞) else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_apply, Measure.dirac_apply' _ hA, ih, Finset.sum_insert hi]
    simp [Set.indicator_apply]

private lemma dirac_sum_apply_singleton {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [DecidableEq α] (s : Finset α) (z : α) :
    (∑ w ∈ s, Measure.dirac w) {z} = if z ∈ s then 1 else 0 := by
  rw [sum_dirac_apply s (fun w ↦ w) {z} (measurableSet_singleton z)]
  by_cases hz : z ∈ s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h, Finset.sum_eq_single z]
    · simp
    · intro w _ hne; simp [hne]
    · intro hnz; exact absurd hz hnz
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, Finset.sum_eq_zero]
    intro w hw
    simp [show w ≠ z from fun h ↦ hz (h ▸ hw)]

lemma toMeasure_apply_singleton_of_mem {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G)
    {z : MarkPoint G} (hz : z ∈ ω.toFinset) :
    ω.toMeasure {z} = 1 := by
  classical
  rw [ω.toMeasure_def, dirac_sum_apply_singleton]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hz h

lemma toMeasure_apply_singleton_of_notMem {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G)
    {z : MarkPoint G} (hz : z ∉ ω.toFinset) :
    ω.toMeasure {z} = 0 := by
  classical
  rw [ω.toMeasure_def, dirac_sum_apply_singleton]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hz

lemma toMeasure_injective {V : Type*} {G : SimpleGraph V} :
    Function.Injective (TimedConfig.toMeasure (G := G)) := by
  intro ω₁ ω₂ h
  have hfin : ω₁.toFinset = ω₂.toFinset := by
    ext z
    have h1 := congrArg (fun μ : Measure (MarkPoint G) ↦ μ {z}) h
    by_cases hz₁ : z ∈ ω₁.toFinset <;> by_cases hz₂ : z ∈ ω₂.toFinset
    · exact ⟨fun _ ↦ hz₂, fun _ ↦ hz₁⟩
    · rw [toMeasure_apply_singleton_of_mem ω₁ hz₁,
        toMeasure_apply_singleton_of_notMem ω₂ hz₂] at h1
      exact absurd h1 one_ne_zero
    · rw [toMeasure_apply_singleton_of_notMem ω₁ hz₁,
        toMeasure_apply_singleton_of_mem ω₂ hz₂] at h1
      exact absurd h1 zero_ne_one
    · exact ⟨fun h' ↦ absurd h' hz₁, fun h' ↦ absurd h' hz₂⟩
  refine TimedConfig.ext ?_ (funext fun s ↦ ?_)
  · ext s
    rw [ω₁.mem_times_iff, ω₂.mem_times_iff]
    cases hm₁ : ω₁.mark s with
    | none =>
      cases hm₂ : ω₂.mark s with
      | none => rfl
      | some em =>
        have hmem : (em.1, s, em.2) ∈ ω₂.toFinset := (mem_toFinset_iff ω₂ _).2 hm₂
        rw [← hfin, mem_toFinset_iff] at hmem
        simp [hm₁] at hmem
    | some em =>
      have hmem : (em.1, s, em.2) ∈ ω₁.toFinset := (mem_toFinset_iff ω₁ _).2 hm₁
      rw [hfin, mem_toFinset_iff] at hmem
      simp [hmem]
  · cases hm₁ : ω₁.mark s with
    | none =>
      cases hm₂ : ω₂.mark s with
      | none => rfl
      | some em =>
        have hmem : (em.1, s, em.2) ∈ ω₂.toFinset := (mem_toFinset_iff ω₂ _).2 hm₂
        rw [← hfin, mem_toFinset_iff] at hmem
        simp [hm₁] at hmem
    | some em =>
      have hmem : (em.1, s, em.2) ∈ ω₁.toFinset := (mem_toFinset_iff ω₁ _).2 hm₁
      rw [hfin, mem_toFinset_iff] at hmem
      exact hmem.symm

lemma exists_toMeasure_of_pairwise_ne {V ι : Type*} [Fintype ι] {G : SimpleGraph V}
    (x : ι → MarkPoint G) (huniq : ∀ i j, i ≠ j → (x i).2.1 ≠ (x j).2.1) :
    ∃ ω : TimedConfig G, (∑ i : ι, Measure.dirac (x i)) = ω.toMeasure := by
  classical
  let times : Finset UnitAddCircle := Finset.univ.image fun i ↦ (x i).2.1
  let mark : UnitAddCircle → Option (GraphEdge G × LoopMark) := fun s ↦
    if h : ∃ i : ι, (x i).2.1 = s then
      some ((x h.choose).1, (x h.choose).2.2)
    else none
  let ω : TimedConfig G :=
    { times := times
      mark := mark
      mem_times_iff := fun s ↦ by
        simp only [times, mark, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          split_ifs with h
          · simp
          · exact absurd ⟨i, rfl⟩ h
        · intro hs
          by_cases h : ∃ i : ι, (x i).2.1 = s
          · exact h
          · simp [h] at hs }
  refine ⟨ω, ?_⟩
  have hinj : Function.Injective x := fun i j hij ↦ by
    by_contra hne
    exact huniq i j hne (congrArg (fun z ↦ z.2.1) hij)
  have hfin : ω.toFinset = Finset.univ.image x := by
    ext z
    rw [mem_toFinset_iff, Finset.mem_image]
    constructor
    · intro hz
      dsimp only [ω, mark] at hz
      split_ifs at hz with h
      · have hit := h.choose_spec
        refine ⟨h.choose, Finset.mem_univ _, ?_⟩
        have hpair := Option.some.inj hz
        rcases z with ⟨e, s, mk⟩
        have he : (x h.choose).1 = e := congrArg Prod.fst hpair
        have hmk : (x h.choose).2.2 = mk := congrArg Prod.snd hpair
        exact Prod.ext he (Prod.ext hit hmk)
    · rintro ⟨i, -, rfl⟩
      dsimp only [ω, mark]
      split_ifs with h
      · have hch := h.choose_spec
        have heq : h.choose = i := by
          by_contra hne
          exact huniq h.choose i hne hch
        rw [heq]
      · exact absurd ⟨i, rfl⟩ h
  rw [ω.toMeasure_def, hfin, Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]

/-- Dyadic time interval `[(j : ℝ) / 2^m, ((j : ℝ) + 1) / 2^m)` pulled back to `UnitAddCircle`. -/
noncomputable def dyadicInterval (m : ℕ) (j : Fin (2 ^ m)) : Set UnitAddCircle :=
  unitCoord ⁻¹' Ico ((j.1 : ℝ) / (2 ^ m : ℝ)) (((j.1 : ℝ) + 1) / (2 ^ m : ℝ))

lemma dyadicInterval_def (m : ℕ) (j : Fin (2 ^ m)) :
    dyadicInterval m j =
      unitCoord ⁻¹' Ico ((j.1 : ℝ) / (2 ^ m : ℝ)) (((j.1 : ℝ) + 1) / (2 ^ m : ℝ)) := (rfl)

@[simp]
lemma mem_dyadicInterval_iff (m : ℕ) (j : Fin (2 ^ m)) (s : UnitAddCircle) :
    s ∈ dyadicInterval m j ↔
      (j.1 : ℝ) / (2 ^ m : ℝ) ≤ unitCoord s ∧ unitCoord s < ((j.1 : ℝ) + 1) / (2 ^ m : ℝ) :=
  Iff.rfl

lemma measurableSet_dyadicInterval (m : ℕ) (j : Fin (2 ^ m)) :
    MeasurableSet (dyadicInterval m j) :=
  measurableSet_Ico.preimage measurable_unitCoord

/-- Dyadic bin subset of `MarkPoint G` for all marks in time bin `j`. -/
noncomputable def binAllSet {V : Type*} (G : SimpleGraph V) (m : ℕ) (j : Fin (2 ^ m)) :
    Set (MarkPoint G) :=
  {z : MarkPoint G | z.2.1 ∈ dyadicInterval m j}

lemma binAllSet_def {V : Type*} (G : SimpleGraph V) (m : ℕ) (j : Fin (2 ^ m)) :
    binAllSet G m j = {z : MarkPoint G | z.2.1 ∈ dyadicInterval m j} := (rfl)

@[simp]
lemma mem_binAllSet_iff {V : Type*} (G : SimpleGraph V) (m : ℕ) (j : Fin (2 ^ m))
    (z : MarkPoint G) :
    z ∈ binAllSet G m j ↔ z.2.1 ∈ dyadicInterval m j := Iff.rfl

lemma measurableSet_binAllSet {V : Type*} (G : SimpleGraph V) (m : ℕ) (j : Fin (2 ^ m)) :
    MeasurableSet (binAllSet G m j) :=
  (measurableSet_dyadicInterval m j).preimage (measurable_fst.comp measurable_snd)

/-- Dyadic bin subset of `MarkPoint G` for a single edge `e` and mark type `mk`. -/
noncomputable def binSet {V : Type*} (G : SimpleGraph V) (m : ℕ) (j : Fin (2 ^ m))
    (e : GraphEdge G) (mk : LoopMark) : Set (MarkPoint G) :=
  {z : MarkPoint G | z.1 = e ∧ z.2.1 ∈ dyadicInterval m j ∧ z.2.2 = mk}

lemma binSet_def {V : Type*} (G : SimpleGraph V) (m : ℕ) (j : Fin (2 ^ m))
    (e : GraphEdge G) (mk : LoopMark) :
    binSet G m j e mk = {z : MarkPoint G | z.1 = e ∧ z.2.1 ∈ dyadicInterval m j ∧ z.2.2 = mk} :=
  (rfl)

@[simp]
lemma mem_binSet_iff {V : Type*} (G : SimpleGraph V) (m : ℕ) (j : Fin (2 ^ m))
    (e : GraphEdge G) (mk : LoopMark) (z : MarkPoint G) :
    z ∈ binSet G m j e mk ↔ z.1 = e ∧ z.2.1 ∈ dyadicInterval m j ∧ z.2.2 = mk := Iff.rfl

lemma measurableSet_binSet {V : Type*} (G : SimpleGraph V) (m : ℕ) (j : Fin (2 ^ m))
    (e : GraphEdge G) (mk : LoopMark) :
    MeasurableSet (binSet G m j e mk) := by
  have h1 : MeasurableSet {z : MarkPoint G | z.1 = e} :=
    (measurableSet_singleton e).preimage measurable_fst
  have h3 : MeasurableSet {z : MarkPoint G | z.2.2 = mk} :=
    (measurableSet_singleton mk).preimage (measurable_snd.comp measurable_snd)
  exact h1.inter ((measurableSet_binAllSet G m j).inter h3)

lemma pairwise_disjoint_dyadicInterval (m : ℕ) :
    Pairwise (Disjoint on dyadicInterval m) := by
  intro j₁ j₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro s hs₁ hs₂
  rcases Nat.lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
  · have hstep : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
    have h2 : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have h1 := hs₁.2
    have h2' := hs₂.1
    have hle : (((j₁.1 : ℝ) + 1) / (2 ^ m : ℝ)) ≤ (j₂.1 : ℝ) / (2 ^ m : ℝ) :=
      div_le_div_of_nonneg_right hstep h2.le
    linarith
  · exact hne (Fin.ext heq)
  · have hstep : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
    have h2 : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have h1 := hs₂.2
    have h2' := hs₁.1
    have hle : (((j₂.1 : ℝ) + 1) / (2 ^ m : ℝ)) ≤ (j₁.1 : ℝ) / (2 ^ m : ℝ) :=
      div_le_div_of_nonneg_right hstep h2.le
    linarith

lemma mem_dyadicInterval_floor (m : ℕ) (s : UnitAddCircle) :
    let k : ℕ := Nat.floor (unitCoord s * (2 ^ m : ℝ))
    ∃ hk : k < 2 ^ m, s ∈ dyadicInterval m ⟨k, hk⟩ := by
  intro k
  have hs0 : 0 ≤ unitCoord s := unitCoord_nonneg s
  have hs1 : unitCoord s < 1 := unitCoord_lt_one s
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hmul : unitCoord s * (2 ^ m : ℝ) < (2 ^ m : ℝ) := by nlinarith
  have hk_lt : k < 2 ^ m := by
    rw [← Nat.cast_lt (α := ℝ)]
    have hk_le : (k : ℝ) ≤ unitCoord s * (2 ^ m : ℝ) :=
      Nat.floor_le (mul_nonneg hs0 h2.le)
    push_cast
    linarith
  refine ⟨hk_lt, ?_, ?_⟩
  · change (k : ℝ) / (2 : ℝ) ^ m ≤ unitCoord s
    rw [div_le_iff₀ h2]
    exact Nat.floor_le (mul_nonneg hs0 h2.le)
  · change unitCoord s < ((k : ℝ) + 1) / (2 : ℝ) ^ m
    rw [lt_div_iff₀ h2]
    have := Nat.lt_floor_add_one (unitCoord s * (2 ^ m : ℝ))
    linarith

private lemma volume_dyadicInterval (m : ℕ) (j : Fin (2 ^ m)) :
    (volume : Measure UnitAddCircle) (dyadicInterval m j) = ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
  let a : ℝ := (j.1 : ℝ) / (2 ^ m : ℝ)
  let b : ℝ := ((j.1 : ℝ) + 1) / (2 ^ m : ℝ)
  have h2 : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) h2.le
  have hb1 : b ≤ 1 := (div_le_one h2).2 (by exact_mod_cast j.2)
  rw [AddCircle.add_projection_respects_measure 1 0 (measurableSet_dyadicInterval m j), zero_add]
  have hsub1 : Ioo a b ⊆
      ((QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' dyadicInterval m j) ∩ Ioc (0 : ℝ) 1 := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt ha0 hx.1
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb1
    refine ⟨?_, hx0, hx1.le⟩
    have hico : x ∈ Ico (0 : ℝ) (0 + 1) := ⟨hx0.le, by linarith⟩
    have huc : unitCoord (x : UnitAddCircle) = x := by
      rw [unitCoord_def, AddCircle.equivIco_coe_eq hico]
    simp only [dyadicInterval, Set.mem_preimage, huc, Set.mem_Ico]
    exact ⟨hx.1.le, hx.2⟩
  have hsub2 :
      ((QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' dyadicInterval m j) ∩ Ioc (0 : ℝ) 1 ⊆
        Ioo a b ∪ ({a} ∪ {1}) := by
    intro x ⟨hx, hx0, hx1⟩
    by_cases h1 : x = 1
    · exact Or.inr (Or.inr h1)
    · have hxlt : x < 1 := lt_of_le_of_ne hx1 h1
      have hico : x ∈ Ico (0 : ℝ) (0 + 1) := ⟨hx0.le, by linarith⟩
      have huc : unitCoord (x : UnitAddCircle) = x := by
        rw [unitCoord_def, AddCircle.equivIco_coe_eq hico]
      simp only [Set.mem_preimage, dyadicInterval, huc, Set.mem_Ico] at hx
      rcases lt_or_eq_of_le hx.1 with hlt | rfl
      · exact Or.inl ⟨hlt, hx.2⟩
      · exact Or.inr (Or.inl rfl)
  have hvol1 : (volume : Measure ℝ) (Ioo a b) = ENNReal.ofReal (b - a) := Real.volume_Ioo
  have ha0' : (volume : Measure ℝ) {a} = 0 := by simp
  have h10' : (volume : Measure ℝ) {1} = 0 := by simp
  have hvol2 : (volume : Measure ℝ) (Ioo a b ∪ ({a} ∪ {1})) ≤ ENNReal.ofReal (b - a) := by
    calc (volume : Measure ℝ) (Ioo a b ∪ ({a} ∪ {1}))
        ≤ (volume : Measure ℝ) (Ioo a b) + (volume : Measure ℝ) ({a} ∪ {1}) :=
          measure_union_le _ _
      _ ≤ (volume : Measure ℝ) (Ioo a b) + ((volume : Measure ℝ) {a} + (volume : Measure ℝ) {1}) :=
          add_le_add le_rfl (measure_union_le ({a} : Set ℝ) {1})
      _ = ENNReal.ofReal (b - a) := by rw [hvol1, ha0', h10', add_zero, add_zero]
  have hvol_eq :
      volume (((QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' dyadicInterval m j) ∩
        Ioc (0 : ℝ) 1) = ENNReal.ofReal (b - a) :=
    le_antisymm ((measure_mono hsub2).trans hvol2) (hvol1 ▸ measure_mono hsub1)
  rw [hvol_eq]
  have hdiff : b - a = ((2 ^ m : ℝ))⁻¹ := by
    dsimp [a, b]; field_simp; ring
  rw [hdiff, ENNReal.ofReal_inv_of_pos h2]
  simp [ENNReal.ofReal_pow]

private lemma poissonMeasure_real_ge_two_le (r : ℝ≥0) :
    (poissonMeasure r).real {k : ℕ | 2 ≤ k} ≤ (r : ℝ) ^ 2 / 2 := by
  have hsum := hasSum_descFactorial_poissonMeasure r 2
  have hle : ∫⁻ k, Set.indicator {k : ℕ | 2 ≤ k} (fun _ ↦ (1 : ℝ≥0∞)) k ∂poissonMeasure r ≤
      ∫⁻ k, ENNReal.ofReal ((k.descFactorial 2 : ℝ) / 2) ∂poissonMeasure r := by
    apply lintegral_mono
    intro k
    by_cases hk : 2 ≤ k
    · simp only [Set.indicator_of_mem (show k ∈ {k : ℕ | 2 ≤ k} from hk)]
      have hfac : 2 ≤ k.descFactorial 2 := by
        rcases k with _ | _ | k
        · omega
        · omega
        · simp [Nat.descFactorial_succ]
          nlinarith
      have hfacR : (1 : ℝ) ≤ (k.descFactorial 2 : ℝ) / 2 := by
        have : (2 : ℝ) ≤ (k.descFactorial 2 : ℝ) := by exact_mod_cast hfac
        linarith
      exact ENNReal.one_le_ofReal.2 hfacR
    · simp [Set.indicator_of_notMem (show k ∉ {k : ℕ | 2 ≤ k} from hk)]
  have hsum' :
      HasSum (fun k ↦ Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ) *
          ((k.descFactorial 2 : ℝ) / 2))
        ((r : ℝ) ^ 2 / 2) := by
    simpa [mul_div_assoc] using hsum.div_const 2
  have hlhs : ∫⁻ k, Set.indicator {k : ℕ | 2 ≤ k} (fun _ ↦ (1 : ℝ≥0∞)) k ∂poissonMeasure r =
      poissonMeasure r {k : ℕ | 2 ≤ k} :=
    lintegral_indicator_one (MeasurableSet.of_discrete)
  have hrhs : ∫⁻ k, ENNReal.ofReal ((k.descFactorial 2 : ℝ) / 2) ∂poissonMeasure r =
      ENNReal.ofReal ((r : ℝ) ^ 2 / 2) :=
    lintegral_ofReal_poissonMeasure (fun k ↦ by positivity) r hsum'
  rw [hlhs, hrhs] at hle
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

lemma ae_exists_toMeasure_loopPointLaw {V : Type*} [Finite V]
    (G : SimpleGraph V) {t u : ℝ} (ht : 0 ≤ t) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ᵐ ξ ∂loopPointLaw G t u, ∃ ω : TimedConfig G, ξ = ω.toMeasure := by
  classical
  cases nonempty_fintype V
  let μ := baseIntensity G t u
  have hprm := isPoissonRandomMeasure_loopPointLaw G t u
  let collSet : ℕ → Set (Measure (MarkPoint G)) := fun m ↦
    ⋃ j : Fin (2 ^ m), {ξ : Measure (MarkPoint G) | 2 ≤ ξ (binAllSet G m j)}
  have hrate : ∀ m j, μ (binAllSet G m j) =
      ENNReal.ofReal (t * Fintype.card (GraphEdge G) / (2 ^ m : ℝ)) := fun m j ↦ by
    have hprod : ((Measure.count : Measure (GraphEdge G)).prod
        ((volume : Measure UnitAddCircle).prod (markTypeMeasure u))) (binAllSet G m j) =
        Fintype.card (GraphEdge G) * ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
      have heq : binAllSet G m j =
          (Set.univ : Set (GraphEdge G)) ×ˢ
            (dyadicInterval m j ×ˢ (Set.univ : Set LoopMark)) := by
        ext z; simp [binAllSet]
      have : IsFiniteMeasure (Measure.count : Measure (GraphEdge G)) :=
        ⟨by simp [Measure.count_apply_finite]⟩
      rw [heq, Measure.prod_prod, Measure.prod_prod, markTypeMeasure_univ hu0 hu1, mul_one,
        volume_dyadicInterval m j, Measure.count_apply_finite _ (Set.toFinite _)]
      simp only [Set.Finite.toFinset_univ, Finset.card_univ]
    dsimp only [μ]
    rw [baseIntensity_def, smul_apply, smul_eq_mul, hprod, div_eq_mul_inv,
      ENNReal.ofReal_mul (mul_nonneg ht (Nat.cast_nonneg _)), ENNReal.ofReal_mul ht,
      ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos (by positivity)]
    simp [ENNReal.ofReal_pow, mul_assoc]
  have hbound : ∀ m, (loopPointLaw G t u) (collSet m) ≤
      ENNReal.ofReal ((t * Fintype.card (GraphEdge G)) ^ 2 / (2 ^ m : ℝ)) := by
    intro m
    calc (loopPointLaw G t u) (collSet m)
        ≤ ∑ j : Fin (2 ^ m), (loopPointLaw G t u) {ξ | 2 ≤ ξ (binAllSet G m j)} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ j : Fin (2 ^ m),
            ENNReal.ofReal ((t * Fintype.card (GraphEdge G) / (2 ^ m : ℝ)) ^ 2 / 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hlaw := hprm.hasLaw (measurableSet_binAllSet G m j) (measure_lt_top μ _)
          have hpre : {ξ : Measure (MarkPoint G) | 2 ≤ ξ (binAllSet G m j)} =
              (fun ξ : Measure (MarkPoint G) ↦ ξ (binAllSet G m j)) ⁻¹' {x | 2 ≤ x} := rfl
          have hmset : MeasurableSet ({x : ℝ≥0∞ | 2 ≤ x}) :=
            measurableSet_le measurable_const measurable_id
          have hmap : (loopPointLaw G t u).map (fun ξ : Measure (MarkPoint G) ↦
              ξ (binAllSet G m j)) =
              (poissonMeasure (μ (binAllSet G m j)).toNNReal).map Nat.cast := hlaw.map_eq
          rw [hpre, ← Measure.map_apply (Measure.measurable_coe (measurableSet_binAllSet G m j))
            hmset, hmap]
          have hcast : Measure.map (Nat.cast : ℕ → ℝ≥0∞)
              (poissonMeasure (μ (binAllSet G m j)).toNNReal) {x | 2 ≤ x} =
              poissonMeasure (μ (binAllSet G m j)).toNNReal {k : ℕ | 2 ≤ k} := by
            rw [Measure.map_apply Measurable.of_discrete hmset]
            congr 1; ext k; simp
          rw [hcast]
          have hr_eq : ((μ (binAllSet G m j)).toNNReal : ℝ) =
              t * Fintype.card (GraphEdge G) / (2 ^ m : ℝ) := by
            change (μ (binAllSet G m j)).toReal = _
            rw [hrate m j, ENNReal.toReal_ofReal (by positivity)]
          have hp := poissonMeasure_real_ge_two_le (μ (binAllSet G m j)).toNNReal
          rw [hr_eq, measureReal_def] at hp
          have hne : poissonMeasure (μ (binAllSet G m j)).toNNReal {k : ℕ | 2 ≤ k} ≠ ⊤ :=
            measure_ne_top _ _
          simpa [ENNReal.ofReal_toReal hne] using ENNReal.ofReal_le_ofReal hp
      _ = (2 ^ m : ℝ≥0∞) *
            ENNReal.ofReal ((t * Fintype.card (GraphEdge G) / (2 ^ m : ℝ)) ^ 2 / 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((t * Fintype.card (GraphEdge G)) ^ 2 / (2 ^ m : ℝ)) := by
          have h2m : (2 : ℝ≥0∞) ^ m = ENNReal.ofReal ((2 : ℝ) ^ m) := by simp [ENNReal.ofReal_pow]
          rw [h2m, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h2pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
          have hnum : 0 ≤ (t * Fintype.card (GraphEdge G)) ^ 2 := sq_nonneg _
          calc (2 : ℝ) ^ m * ((t * Fintype.card (GraphEdge G) / (2 : ℝ) ^ m) ^ 2 / 2)
              = ((t * Fintype.card (GraphEdge G)) ^ 2 / (2 : ℝ) ^ m) / 2 := by field_simp
            _ ≤ (t * Fintype.card (GraphEdge G)) ^ 2 / (2 : ℝ) ^ m := by
                linarith [div_nonneg hnum h2pos.le]
  let interColl := ⋂ m : ℕ, collSet m
  have hinterNull : (loopPointLaw G t u) interColl = 0 := by
    apply le_antisymm _ bot_le
    have ht0 :
        Filter.Tendsto (fun m : ℕ ↦ (t * Fintype.card (GraphEdge G)) ^ 2 / (2 ^ m : ℝ))
          Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    refine ge_of_tendsto
      (by simpa using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht0)) ?_
    exact Filter.Eventually.of_forall fun m ↦
      (measure_mono (Set.iInter_subset collSet m)).trans (hbound m)
  have h1 : ∀ᵐ ξ ∂loopPointLaw G t u, ∃ N : ℕ, ξ univ = (N : ℝ≥0∞) :=
    hprm.ae_exists_eq_natCast MeasurableSet.univ (measure_lt_top μ _)
  have h2 : ∀ᵐ ξ ∂loopPointLaw G t u, ξ ∈ interCollᶜ := by
    rw [ae_iff]
    simp only [Set.mem_compl_iff, not_not]
    exact hinterNull
  have h3 : ∀ᵐ ξ ∂loopPointLaw G t u,
      ∀ (m : ℕ) (j : Fin (2 ^ m)) (e : GraphEdge G) (mk : LoopMark),
        ∃ c : ℕ, ξ (binSet G m j e mk) = (c : ℝ≥0∞) := by
    rw [ae_all_iff]; intro m
    rw [ae_all_iff]; intro j
    rw [ae_all_iff]; intro e
    rw [ae_all_iff]; intro mk
    exact hprm.ae_exists_eq_natCast (measurableSet_binSet G m j e mk) (measure_lt_top μ _)
  filter_upwards [h1, h2, h3] with ξ ⟨N, hN⟩ hinter hnat
  change ξ univ = (N : ℝ≥0∞) at hN
  simp only [Set.mem_compl_iff, interColl, Set.mem_iInter, not_forall, collSet, Set.mem_iUnion,
    Set.mem_ofPred_eq, not_exists, not_le] at hinter
  obtain ⟨m₀, hm₀⟩ := hinter
  have hfin_ξ : IsFiniteMeasure ξ := ⟨by rw [hN]; exact ENNReal.natCast_lt_top N⟩
  have hbin_union : ∀ m j, binAllSet G m j =
      ⋃ p : GraphEdge G × LoopMark, binSet G m j p.1 p.2 := fun m j ↦ by
    ext z; simp [binAllSet, binSet]
  have hbin_disj : ∀ m j, Pairwise (Disjoint on fun p : GraphEdge G × LoopMark ↦
      binSet G m j p.1 p.2) := fun m j p₁ p₂ hne ↦ by
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    exact Prod.ext (hz₁.1.symm.trans hz₂.1) (hz₁.2.2.symm.trans hz₂.2.2)
  have hbin_nat : ∀ m j, ∃ c : ℕ, ξ (binAllSet G m j) = c := fun m j ↦ by
    rw [hbin_union m j, measure_iUnion (hbin_disj m j) fun p ↦ measurableSet_binSet G m j p.1 p.2,
      tsum_fintype]
    choose c hc using fun p : GraphEdge G × LoopMark ↦ hnat m j p.1 p.2
    refine ⟨∑ p : GraphEdge G × LoopMark, c p, ?_⟩
    simp [hc]
  have hbin_sub : ∀ m j, (⋃ k : Fin 2, binAllSet G (m + 1)
      ⟨2 * j.1 + k.1, by omega⟩) = binAllSet G m j := fun m j ↦ by
    ext z
    simp only [Set.mem_iUnion, binAllSet, Set.mem_ofPred_eq, dyadicInterval, Set.mem_preimage,
      Set.mem_Ico]
    have h2 : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hpow : (2 ^ (m + 1) : ℝ) = (2 ^ m : ℝ) * 2 := by rw [pow_succ]
    constructor
    · rintro ⟨k, hk1, hk2⟩
      fin_cases k
      · simp only [add_zero, Nat.cast_mul, Nat.cast_ofNat] at hk1 hk2
        constructor
        · have : (j.1 : ℝ) / (2 ^ m : ℝ) = (2 * (j.1 : ℝ)) / (2 ^ (m + 1) : ℝ) := by
            rw [hpow]; field_simp
          linarith
        · have : (2 * (j.1 : ℝ) + 1) / (2 ^ (m + 1) : ℝ) ≤ ((j.1 : ℝ) + 1) / (2 ^ m : ℝ) := by
            rw [hpow, div_le_div_iff₀ (by positivity) h2]; linarith
          linarith
      · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hk1 hk2
        constructor
        · have : (j.1 : ℝ) / (2 ^ m : ℝ) ≤ (2 * (j.1 : ℝ) + 1) / (2 ^ (m + 1) : ℝ) := by
            rw [hpow, div_le_div_iff₀ h2 (by positivity)]; linarith
          linarith
        · have : (2 * (j.1 : ℝ) + 1 + 1) / (2 ^ (m + 1) : ℝ) =
              ((j.1 : ℝ) + 1) / (2 ^ m : ℝ) := by
            rw [hpow]; field_simp; ring
          linarith
    · rintro ⟨hz1, hz2⟩
      by_cases hmid : unitCoord z.2.1 < ((2 * (j.1 : ℝ) + 1 : ℝ) / (2 ^ (m + 1) : ℝ))
      · refine ⟨0, ?_, ?_⟩
        · simp only [Fin.isValue, Fin.val_zero, add_zero, Nat.cast_mul, Nat.cast_ofNat]
          have : (j.1 : ℝ) / (2 ^ m : ℝ) = 2 * (j.1 : ℝ) / (2 ^ (m + 1) : ℝ) := by
            rw [hpow]; field_simp
          linarith
        · simpa [Fin.val_zero, add_zero, Nat.cast_mul, Nat.cast_ofNat] using hmid
      · refine ⟨1, ?_, ?_⟩
        · simpa [Fin.val_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
            le_of_not_gt hmid
        · simp only [Fin.val_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          have : (2 * (j.1 : ℝ) + 1 + 1) / (2 ^ (m + 1) : ℝ) =
              ((j.1 : ℝ) + 1) / (2 ^ m : ℝ) := by
            rw [hpow]; field_simp; ring
          linarith
  let J₀ : Finset (Fin (2 ^ m₀)) := Finset.univ.filter fun j ↦ ξ (binAllSet G m₀ j) = 1
  have hex_pt : ∀ j₀ ∈ J₀, ∃ z : MarkPoint G,
      z ∈ binAllSet G m₀ j₀ ∧ ξ {z} = 1 := by
    intro j₀ hj₀
    have hj₀1 : ξ (binAllSet G m₀ j₀) = 1 := (Finset.mem_filter.1 hj₀).2
    have hstep : ∀ m j, m₀ ≤ m → ξ (binAllSet G m j) = 1 →
        ∃ k : Fin 2, binAllSet G (m + 1) ⟨2 * j.1 + k.1, by omega⟩ ⊆ binAllSet G m j ∧
          ξ (binAllSet G (m + 1) ⟨2 * j.1 + k.1, by omega⟩) = 1 := by
      intro m j _ hmj
      have hdisj2 : Disjoint (binAllSet G (m + 1) ⟨2 * j.1 + 0, by omega⟩)
          (binAllSet G (m + 1) ⟨2 * j.1 + 1, by omega⟩) :=
        (pairwise_disjoint_dyadicInterval (m + 1)
          (Fin.ne_of_val_ne (by simp))).preimage fun z : MarkPoint G ↦ z.2.1
      have hun2 : binAllSet G (m + 1) ⟨2 * j.1 + 0, by omega⟩ ∪
          binAllSet G (m + 1) ⟨2 * j.1 + 1, by omega⟩ = binAllSet G m j := by
        rw [← hbin_sub m j]
        ext z; simp [Fin.exists_fin_two]
      have hsum2 : ξ (binAllSet G (m + 1) ⟨2 * j.1 + 0, by omega⟩) +
          ξ (binAllSet G (m + 1) ⟨2 * j.1 + 1, by omega⟩) = 1 := by
        rw [← measure_union hdisj2 (measurableSet_binAllSet G _ _), hun2, hmj]
      obtain ⟨c0, hc0⟩ := hbin_nat (m + 1) ⟨2 * j.1 + 0, by omega⟩
      obtain ⟨c1, hc1⟩ := hbin_nat (m + 1) ⟨2 * j.1 + 1, by omega⟩
      rw [hc0, hc1, ← Nat.cast_add] at hsum2
      have hsumN : c0 + c1 = 1 := by exact_mod_cast hsum2
      rcases (show c0 = 1 ∧ c1 = 0 ∨ c0 = 0 ∧ c1 = 1 by omega) with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · refine ⟨0, ?_, by simpa using hc0⟩; rw [← hun2]; exact Set.subset_union_left
      · refine ⟨1, ?_, by simpa using hc1⟩; rw [← hun2]; exact Set.subset_union_right
    let chainStep : ∀ d : ℕ,
        {j : Fin (2 ^ (m₀ + d)) //
          binAllSet G (m₀ + d) j ⊆ binAllSet G m₀ j₀ ∧ ξ (binAllSet G (m₀ + d) j) = 1} →
        {j : Fin (2 ^ (m₀ + (d + 1))) //
          binAllSet G (m₀ + (d + 1)) j ⊆ binAllSet G m₀ j₀ ∧
            ξ (binAllSet G (m₀ + (d + 1)) j) = 1} := fun d prev ↦
      let hex := hstep (m₀ + d) prev.1 (Nat.le_add_right m₀ d) prev.2.2
      let k := hex.choose
      ⟨⟨2 * prev.1.1 + k.1, by
        rw [← Nat.add_assoc, pow_succ]
        have := prev.1.2
        have := k.isLt
        omega⟩,
       (hex.choose_spec.1.trans prev.2.1), hex.choose_spec.2⟩
    let chain : ∀ d : ℕ, {j : Fin (2 ^ (m₀ + d)) //
        binAllSet G (m₀ + d) j ⊆ binAllSet G m₀ j₀ ∧ ξ (binAllSet G (m₀ + d) j) = 1} :=
      Nat.rec ⟨j₀, Set.Subset.rfl, hj₀1⟩ chainStep
    have hanti : Antitone (fun d ↦ binAllSet G (m₀ + d) (chain d).1) := by
      refine antitone_nat_of_succ_le fun d ↦ ?_
      exact (hstep (m₀ + d) (chain d).1 (Nat.le_add_right m₀ d) (chain d).2.2).choose_spec.1
    have hinter_meas : ξ (⋂ d : ℕ, binAllSet G (m₀ + d) (chain d).1) = 1 := by
      have ht := MeasureTheory.tendsto_measure_iInter_atTop
        (fun d ↦ (measurableSet_binAllSet G (m₀ + d) (chain d).1).nullMeasurableSet)
        hanti ⟨0, measure_ne_top ξ _⟩
      change Filter.Tendsto (fun d ↦ ξ (binAllSet G (m₀ + d) (chain d).1)) Filter.atTop _ at ht
      have hc : (fun d ↦ ξ (binAllSet G (m₀ + d) (chain d).1)) = fun _ ↦ 1 :=
        funext fun d ↦ (chain d).2.2
      rw [hc] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have hne : (⋂ d : ℕ, binAllSet G (m₀ + d) (chain d).1).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty.1 hem, measure_empty] at hinter_meas
      exact zero_ne_one hinter_meas
    obtain ⟨z0, hz0⟩ := hne
    have hz_time : ⋂ d : ℕ, dyadicInterval (m₀ + d) (chain d).1 = {z0.2.1} := by
      ext s
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · apply unitCoord_injective
        apply eq_of_abs_sub_nonpos
        by_contra hpos
        push Not at hpos
        obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
        have hs' := Set.mem_iInter.1 hs d
        have hz0' : z0.2.1 ∈ dyadicInterval (m₀ + d) (chain d).1 := Set.mem_iInter.1 hz0 d
        have hlen : |unitCoord s - unitCoord z0.2.1| < (1 / 2 : ℝ) ^ d := by
          have h1 : (chain d).1.1 / (2 ^ (m₀ + d) : ℝ) ≤ unitCoord s := hs'.1
          have h2 : unitCoord s < ((chain d).1.1 + 1) / (2 ^ (m₀ + d) : ℝ) := hs'.2
          have h3 : (chain d).1.1 / (2 ^ (m₀ + d) : ℝ) ≤ unitCoord z0.2.1 := hz0'.1
          have h4 : unitCoord z0.2.1 < ((chain d).1.1 + 1) / (2 ^ (m₀ + d) : ℝ) := hz0'.2
          have hpow : (1 / (2 ^ (m₀ + d) : ℝ)) ≤ (1 / 2 : ℝ) ^ d := by
            rw [one_div_pow, one_div, one_div, inv_le_inv₀ (by positivity) (by positivity)]
            exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left d m₀)
          rw [abs_sub_lt_iff]
          constructor <;> linarith [show ((chain d).1.1 + 1) / (2 ^ (m₀ + d) : ℝ) -
            (chain d).1.1 / (2 ^ (m₀ + d) : ℝ) = 1 / (2 ^ (m₀ + d) : ℝ) by field_simp; ring]
        linarith
      · rw [Set.mem_singleton_iff] at hs
        subst hs
        exact Set.mem_iInter.2 fun d ↦ Set.mem_iInter.1 hz0 d
    have hsum_em : ∑ p : GraphEdge G × LoopMark, ξ (binSet G m₀ j₀ p.1 p.2) = 1 := by
      symm
      calc (1 : ℝ≥0∞) = ξ (binAllSet G m₀ j₀) := hj₀1.symm
        _ = ξ (⋃ p : GraphEdge G × LoopMark, binSet G m₀ j₀ p.1 p.2) := by
            rw [hbin_union m₀ j₀]
        _ = ∑' p : GraphEdge G × LoopMark, ξ (binSet G m₀ j₀ p.1 p.2) :=
            measure_iUnion (hbin_disj m₀ j₀) fun p ↦ measurableSet_binSet G m₀ j₀ p.1 p.2
        _ = ∑ p : GraphEdge G × LoopMark, ξ (binSet G m₀ j₀ p.1 p.2) := tsum_fintype _
    have hnat_em : ∀ p : GraphEdge G × LoopMark, ∃ c : ℕ, ξ (binSet G m₀ j₀ p.1 p.2) = c :=
      fun p ↦ hnat m₀ j₀ p.1 p.2
    choose cem hcem using hnat_em
    simp_rw [hcem, ← Nat.cast_sum] at hsum_em
    have hsumN : ∑ p : GraphEdge G × LoopMark, cem p = 1 := by exact_mod_cast hsum_em
    obtain ⟨p0, _, hp0⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (hsumN ▸ one_ne_zero)
    have hp0_le : cem p0 ≤ 1 := by
      rw [← hsumN]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p0)
    have hp01 : cem p0 = 1 := le_antisymm hp0_le (Nat.pos_of_ne_zero hp0)
    have hrest : ∀ p, p ≠ p0 → ξ (binSet G m₀ j₀ p.1 p.2) = 0 := fun p hpne ↦ by
      have hle : cem p0 + cem p ≤ 1 := by
        rw [← hsumN]
        exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p0)
          (Finset.mem_univ p) hpne.symm
      rw [hcem p, show cem p = 0 by omega, Nat.cast_zero]
    have hinter_sub : (⋂ d : ℕ, binAllSet G (m₀ + d) (chain d).1) ∩
        binSet G m₀ j₀ p0.1 p0.2 = {(p0.1, z0.2.1, p0.2)} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_iInter, binAllSet, Set.mem_ofPred_eq, binSet,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hw, hw1, _, hw2⟩
        have hwt : w.2.1 ∈ ⋂ d : ℕ, dyadicInterval (m₀ + d) (chain d).1 := Set.mem_iInter.2 hw
        rw [hz_time, Set.mem_singleton_iff] at hwt
        rcases w with ⟨we, wt, wmk⟩
        dsimp only at hw1 hw2 hwt
        subst hw1; subst hw2; subst hwt; rfl
      · rintro rfl
        refine ⟨fun d ↦ Set.mem_iInter.1 hz0 d, rfl, ?_, rfl⟩
        exact Set.mem_iInter.1 hz0 0
    have hz_eq1 : ξ {(p0.1, z0.2.1, p0.2)} = 1 := by
      have hdiff0 : ξ ((⋂ d : ℕ, binAllSet G (m₀ + d) (chain d).1) \
          binSet G m₀ j₀ p0.1 p0.2) = 0 := by
        have hsub :
            (⋂ d : ℕ, binAllSet G (m₀ + d) (chain d).1) \ binSet G m₀ j₀ p0.1 p0.2 ⊆
              ⋃ p ∈ ({p : GraphEdge G × LoopMark | p ≠ p0}), binSet G m₀ j₀ p.1 p.2 := by
          intro w ⟨hw, hnp⟩
          have hw0 : w ∈ binAllSet G m₀ j₀ := Set.mem_iInter.1 hw 0
          rw [hbin_union m₀ j₀, Set.mem_iUnion] at hw0
          obtain ⟨p, hp⟩ := hw0
          exact Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨fun h ↦ hnp (by subst h; exact hp), hp⟩⟩
        apply measure_mono_null hsub
        apply measure_biUnion_null_iff (Set.to_countable _) |>.2
        intro p hp
        exact hrest p hp
      rw [← hinter_sub]
      have hinter_eq : ξ ((⋂ d : ℕ, binAllSet G (m₀ + d) (chain d).1) ∩
          binSet G m₀ j₀ p0.1 p0.2) +
          ξ ((⋂ d : ℕ, binAllSet G (m₀ + d) (chain d).1) \ binSet G m₀ j₀ p0.1 p0.2) =
          ξ (⋂ d : ℕ, binAllSet G (m₀ + d) (chain d).1) :=
        measure_inter_add_sdiff _ (measurableSet_binSet G m₀ j₀ p0.1 p0.2)
      rw [hdiff0, add_zero, hinter_meas] at hinter_eq
      exact hinter_eq
    exact ⟨(p0.1, z0.2.1, p0.2), Set.mem_iInter.1 hz0 0, hz_eq1⟩
  choose zfn hzfn_mem hzfn_one using hex_pt
  have htimes_uniq : ∀ j₁ (hj₁ : j₁ ∈ J₀) j₂ (hj₂ : j₂ ∈ J₀),
      j₁ ≠ j₂ → (zfn j₁ hj₁).2.1 ≠ (zfn j₂ hj₂).2.1 := by
    intro j₁ hj₁ j₂ hj₂ hne heq
    have hm1 := hzfn_mem j₁ hj₁
    have hm2 := hzfn_mem j₂ hj₂
    rw [binAllSet, Set.mem_ofPred_eq, heq] at hm1
    exact Set.disjoint_left.1 (pairwise_disjoint_dyadicInterval m₀ hne) hm1 hm2
  have hsub_uniq : ∀ j₁ j₂ : ↥J₀, j₁ ≠ j₂ →
      (zfn j₁.1 j₁.2).2.1 ≠ (zfn j₂.1 j₂.2).2.1 := by
    rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hne
    exact htimes_uniq j₁ hj₁ j₂ hj₂ fun h ↦ hne (Subtype.ext h)
  obtain ⟨ω, hω⟩ :=
    exists_toMeasure_of_pairwise_ne (fun j : ↥J₀ ↦ zfn j.1 j.2) hsub_uniq
  refine ⟨ω, ?_⟩
  rw [← hω]
  let σ₀ : Measure (MarkPoint G) := ∑ j : ↥J₀, Measure.dirac (zfn j.1 j.2)
  have hpts_inj : Function.Injective (fun j : ↥J₀ ↦ zfn j.1 j.2) := by
    intro j₁ j₂ heq
    by_contra hne
    exact hsub_uniq j₁ j₂ hne (congrArg (fun z ↦ z.2.1) heq)
  have hσ_le : ∀ S : Set (MarkPoint G), MeasurableSet S → σ₀ S ≤ ξ S := by
    intro S hS
    let K : Finset ↥J₀ := Finset.univ.filter fun j ↦ zfn j.1 j.2 ∈ S
    have hσS : σ₀ S = ∑ j ∈ K, ξ {zfn j.1 j.2} := by
      dsimp only [σ₀]
      rw [sum_dirac_apply Finset.univ (fun j : ↥J₀ ↦ zfn j.1 j.2) S hS]
      dsimp only [K]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (hzfn_one j.1 j.2).symm
    have hdisjK :
        Pairwise (Disjoint on fun j : ↥J₀ ↦ ({zfn j.1 j.2} : Set (MarkPoint G))) :=
      fun j₁ j₂ hne ↦ Set.disjoint_singleton.2 fun h ↦ hne (hpts_inj h)
    have hunK : ξ (⋃ j ∈ K, ({zfn j.1 j.2} : Set (MarkPoint G))) =
        ∑ j ∈ K, ξ {zfn j.1 j.2} :=
      measure_biUnion_finset (fun j₁ _ j₂ _ hne ↦ hdisjK hne)
        (fun j _ ↦ measurableSet_singleton _)
    have hsubS : (⋃ j ∈ K, ({zfn j.1 j.2} : Set (MarkPoint G))) ⊆ S := by
      intro z hz
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, K] at hz
      rcases hz with ⟨j, hj, rfl⟩
      exact hj
    rw [hσS, ← hunK]
    exact measure_mono hsubS
  have hσ_univ : σ₀ univ = ξ univ := by
    have hun_bin : (⋃ j : Fin (2 ^ m₀), binAllSet G m₀ j) = Set.univ := by
      ext z
      obtain ⟨hk, hz⟩ := mem_dyadicInterval_floor m₀ z.2.1
      exact ⟨fun _ ↦ Set.mem_univ z, fun _ ↦ Set.mem_iUnion.2 ⟨⟨_, hk⟩, hz⟩⟩
    have hdisj_bin : Pairwise (Disjoint on binAllSet G m₀) := fun j₁ j₂ hne ↦ by
      dsimp only [Function.onFun]
      exact (pairwise_disjoint_dyadicInterval m₀ hne).preimage (fun z : MarkPoint G ↦ z.2.1)
    have hξ_univ : ξ univ = J₀.card := by
      rw [← hun_bin, measure_iUnion hdisj_bin (fun j ↦ measurableSet_binAllSet G m₀ j),
        tsum_fintype]
      have hterm : ∀ j : Fin (2 ^ m₀), ξ (binAllSet G m₀ j) = if j ∈ J₀ then 1 else 0 := by
        intro j
        obtain ⟨c, hc⟩ := hbin_nat m₀ j
        have hlt := hm₀ j
        rw [hc] at hlt
        have hc_lt : c < 2 := by exact_mod_cast hlt
        rcases (show c = 1 ∨ c = 0 by omega) with rfl | rfl
        · have hj : j ∈ J₀ := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hc]⟩
          simp [hj, hc]
        · have hj : j ∉ J₀ := by simp [J₀, hc]
          simp [hj, hc]
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hξ_univ]
    dsimp only [σ₀]
    simp [Finset.card_attach]
  ext S hS
  have hle1 : σ₀ S ≤ ξ S := hσ_le S hS
  have hle2 : σ₀ Sᶜ ≤ ξ Sᶜ := hσ_le Sᶜ hS.compl
  have hsum1 : σ₀ S + σ₀ Sᶜ = σ₀ univ := measure_add_measure_compl hS
  have hsum2 : ξ S + ξ Sᶜ = ξ univ := measure_add_measure_compl hS
  have hfin_u : ξ univ ≠ ⊤ := measure_ne_top ξ univ
  rw [hσ_univ] at hsum1
  have hfin1 : ξ S ≠ ⊤ := ne_top_of_le_ne_top hfin_u (measure_mono (Set.subset_univ _))
  have hfin2 : ξ Sᶜ ≠ ⊤ := ne_top_of_le_ne_top hfin_u (measure_mono (Set.subset_univ _))
  have hfin01 : σ₀ S ≠ ⊤ := ne_top_of_le_ne_top hfin1 hle1
  have hfin02 : σ₀ Sᶜ ≠ ⊤ := ne_top_of_le_ne_top hfin2 hle2
  have hadd : σ₀ S + σ₀ Sᶜ = ξ S + ξ Sᶜ := hsum1.trans hsum2.symm
  have hle_both : σ₀ S = ξ S := by
    by_contra hne
    have hlt : σ₀ S < ξ S := lt_of_le_of_ne hle1 hne
    have hlt_sum : σ₀ S + σ₀ Sᶜ < ξ S + ξ Sᶜ :=
      ENNReal.add_lt_add_of_lt_of_le hfin02 hlt hle2
    exact hlt_sum.ne hadd
  exact hle_both.symm

end

end Papers.arxiv_2604_20514
