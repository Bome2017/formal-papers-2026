module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.MeasureTheory.MeasurableSpace.List
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import PaperLib.Dynamics.OrbitEquivalence.EssentiallyFree

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanlin Qu, Peter Glynn, "A Harris recurrent
   continuous-time Markov process without wide-sense regenerative structure", arXiv:2608.15344,
   https://arxiv.org/abs/2608.15344. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Conditional Collision and Independence Lemmas

This module formalizes the measurability and probabilistic independence ingredients used to rule
out wide-sense regeneration in Yanlin Qu and Peter Glynn, *A Harris recurrent continuous-time
Markov process without wide-sense regenerative structure* (`arXiv:2608.15344`).

Specifically, we represent a random finite sequence of vertices `U = (U_1, ..., U_N)` (`N < ∞` a.s.)
as a `List V`-valued random variable, with its padded coordinates `U_j = (U ω)[j]? : Option V`
using `none` as the isolated cemetery point `∂`. All proofs use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_15344.measurable_list_getElem?`: measurability of the padded coordinate
  map `l ↦ l[j]?` for the canonical length-indexed measurable structure on `List V`.
* `Papers.arxiv_2608_15344.measurable_kernel_singleton`: joint measurability of
  `(y, v) ↦ K y {some v}` for a Markov kernel `K : Kernel S (Option V)` into a pseudometric
  Borel space with an isolated cemetery point `none`.
* `Papers.arxiv_2608_15344.conditional_collision`: if no fixed vertex `v : V` has positive
  probability of occurring in `U`, and `Z'` is independent of `Y'`, then `Z'` has probability zero
  of occurring in both of two conditionally independent copies `U₁, U₂` of `U` given `Y'`.
* `Papers.arxiv_2608_15344.ae_eq_const_of_indep_of_eq_on`: if a real-valued random variable `W`
  is independent of `Y` and agrees almost surely with `h ∘ Y` on an event `{Y ∈ B}` of positive
  probability, then `W` is almost surely constant.

## Source correspondence

* `measurable_kernel_singleton`: Section 6.2 (`Measurability in Lemma \ref{lem_collision}`).
* `conditional_collision`: Section 4, Lemma 2, together with Section 6.2.
* `ae_eq_const_of_indep_of_eq_on`: Section 4, Lemma 3.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2608_15344

/-! ### Standard Borel Structure and Coordinate Measurability for `List` -/

private lemma standardBorelSpace_of_equiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (e : α ≃ β) (hm : ‹MeasurableSpace α› = MeasurableSpace.comap e ‹MeasurableSpace β›) :
    StandardBorelSpace α := by
  let := upgradeStandardBorel β
  let : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  let hhomeo : Homeomorph α β :=
    { toEquiv := e
      continuous_toFun := continuous_induced_dom
      continuous_invFun := by
        rw [continuous_induced_rng]
        convert continuous_id
        ext x
        exact e.apply_symm_apply x }
  have hpolish : PolishSpace α := hhomeo.isClosedEmbedding.polishSpace
  have hborel : BorelSpace α := by
    refine ⟨MeasurableSpace.ext fun s ↦ ?_⟩
    have hmap : MeasurableSpace.map (⇑hhomeo) (borel α) = borel β :=
      hhomeo.continuous.map_borel_eq hhomeo.surjective
    have h1 : MeasurableSet[borel α] s ↔ MeasurableSet[borel β] (e '' s) := by
      have hcoe : (⇑hhomeo : α → β) = e := (Homeomorph.coe_toEquiv hhomeo).symm
      rw [← hcoe, ← hmap]
      change MeasurableSet[borel α] s ↔ MeasurableSet[borel α] (hhomeo ⁻¹' (hhomeo '' s))
      rw [hhomeo.preimage_image]
    have h2 : MeasurableSet s ↔ MeasurableSet (e '' s) := by
      rw [hm]
      change (∃ t, MeasurableSet t ∧ e ⁻¹' t = s) ↔ MeasurableSet (e '' s)
      refine ⟨?_, fun hs ↦ ⟨e '' s, hs, e.preimage_image s⟩⟩
      rintro ⟨t, ht, rfl⟩
      rwa [e.image_preimage]
    rw [h1, h2]
    let hβ : UpgradedStandardBorel β := upgradeStandardBorel β
    exact iff_of_eq (congrArg (fun m : MeasurableSpace β ↦ @MeasurableSet β m (e '' s))
      hβ.toBorelSpace.measurable_eq)
  exact ⟨⟨inferInstance, hborel, hpolish⟩⟩

/-- `Option V` has measurable equality whenever `V` does, with `none` an isolated point. -/
scoped instance instMeasurableEqOption {V : Type*} [MeasurableSpace V] [MeasurableEq V] :
    MeasurableEq (Option V) := by
  refine ⟨?_⟩
  have hdiag : Set.diagonal (Option V) =
      ({none} ×ˢ {none}) ∪ Prod.map some some '' Set.diagonal V := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> simp
  rw [hdiag]
  exact (Option.measurableSet_none.prod Option.measurableSet_none).union
    ((Option.measurableEmbedding_some.prodMap
      Option.measurableEmbedding_some).measurableSet_image.mpr measurableSet_diagonal)

/-- If `V` is a standard Borel space, then the space `List V` of finite sequences in `V` is a
standard Borel space. -/
scoped instance instStandardBorelSpaceList {V : Type*}
    [MeasurableSpace V] [StandardBorelSpace V] : StandardBorelSpace (List V) := by
  have : StandardBorelSpace (Sigma (fun n : ℕ ↦ Fin n → V)) :=
    MeasureTheory.standardBorelSpace_sigma (fun n : ℕ ↦ Fin n → V)
  exact standardBorelSpace_of_equiv List.equivSigmaTuple rfl

/-- Extracting the `j`-th element of a list as an `Option V` is measurable. -/
theorem measurable_list_getElem? {V : Type*} [MeasurableSpace V] (j : ℕ) :
    Measurable (fun l : List V ↦ l[j]?) := by
  refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
  by_cases h : j < n
  · have hfn : (fun g : Fin n → V ↦ (List.ofFn g)[j]?) = some ∘ fun g ↦ g ⟨j, h⟩ := by
      ext g
      simp [h]
    rw [hfn]
    exact Option.measurable_some.comp (measurable_pi_apply (⟨j, h⟩ : Fin n))
  · have hfn : (fun g : Fin n → V ↦ (List.ofFn g)[j]?) = fun _ ↦ none := by
      ext g
      simp [h]
    rw [hfn]
    exact measurable_const

/-! ### Section 6.2: Measurability of Kernel Singleton Masses -/

private lemma measurableSet_liftSome {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    {U : Set (X × V)} (hU : MeasurableSet U) :
    MeasurableSet {p : X × Option V | ∃ v : V, p.2 = some v ∧ (p.1, v) ∈ U} := by
  have heq : {p : X × Option V | ∃ v : V, p.2 = some v ∧ (p.1, v) ∈ U} =
      Prod.map id some '' U := by
    ext ⟨x, w⟩
    cases w <;> simp
  rw [heq]
  exact (MeasurableEmbedding.id.prodMap
    Option.measurableEmbedding_some).measurableSet_image.mpr hU

private lemma measure_singleton_some_eq_iInf_ball {V : Type*}
    [PseudoMetricSpace V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure (Option V)) [IsFiniteMeasure μ] (v : V) :
    μ {some v} =
      ⨅ m : ℕ, μ {w : Option V | ∃ x : V, w = some x ∧ dist x v < 1 / (m + 1 : ℝ)} := by
  let E : Set V := {x : V | dist x v = 0}
  let B : ℕ → Set (Option V) :=
    fun m ↦ {w : Option V | ∃ x : V, w = some x ∧ dist x v < 1 / (m + 1 : ℝ)}
  have hE_eq : E = ⋂ m : ℕ, Metric.ball v (1 / (m + 1 : ℝ)) := by
    ext x
    simp only [E, mem_ofPred_eq, mem_iInter, Metric.mem_ball]
    refine ⟨fun h m ↦ by rw [h]; positivity, fun h ↦ le_antisymm ?_ dist_nonneg⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hlt := h m
    linarith
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact MeasurableSet.iInter fun m ↦ Metric.isOpen_ball.measurableSet
  have hsomeE_eq : some '' E = ⋂ m : ℕ, B m := by
    ext w
    cases w with
    | none => simp [B]
    | some x => simp [E, B, hE_eq]
  have hB_meas : ∀ m : ℕ, MeasurableSet (B m) := by
    intro m
    have heq : B m = some '' Metric.ball v (1 / (m + 1 : ℝ)) := by
      ext w
      cases w <;> simp [B, Metric.mem_ball]
    rw [heq]
    exact Option.measurableEmbedding_some.measurableSet_image.mpr Metric.isOpen_ball.measurableSet
  have hB_anti : Antitone B := by
    intro m n hmn w hw
    rcases hw with ⟨x, rfl, hx⟩
    refine ⟨x, rfl, lt_of_lt_of_le hx ?_⟩
    have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hle : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
    exact one_div_le_one_div_of_le hpos hle
  have hsomeE_meas : MeasurableSet (some '' E) := by
    rw [hsomeE_eq]
    exact MeasurableSet.iInter hB_meas
  have h_outer : μ {some v} = μ (some '' E) := by
    rw [measure_eq_iInf]
    refine le_antisymm ?_ ?_
    · refine iInf₂_le_of_le (some '' E) ?_ (iInf_le _ hsomeE_meas)
      exact singleton_subset_iff.mpr ⟨v, by simp [E], rfl⟩
    · refine le_iInf₂ fun A hvA ↦ le_iInf fun hA ↦ measure_mono ?_
      have hv_pre : v ∈ some ⁻¹' A := by
        simpa using hvA
      have hpre_meas : MeasurableSet (some ⁻¹' A) := Option.measurable_some hA
      have hsub : E ⊆ some ⁻¹' A := by
        have hgen : ∀ S : Set V, MeasurableSet[borel V] S →
            ∀ x : V, dist x v = 0 → (v ∈ S ↔ x ∈ S) := by
          intro S hS
          refine MeasurableSpace.generateFrom_induction _
            (fun S _ ↦ ∀ x : V, dist x v = 0 → (v ∈ S ↔ x ∈ S))
            ?_ ?_ ?_ ?_ S hS
          · rintro U hU _ x hx
            refine ⟨fun hvU ↦ ?_, fun hxU ↦ ?_⟩
            · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU v hvU
              apply hball
              rw [Metric.mem_ball]
              linarith
            · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
              apply hball
              rw [Metric.mem_ball, dist_comm]
              linarith
          · intro _ _; exact Iff.rfl
          · rintro U _ ih x hx
            exact not_congr (ih x hx)
          · rintro f _ ih x hx
            simp only [mem_iUnion]
            exact exists_congr fun k ↦ ih k x hx
        have hborel : ‹MeasurableSpace V› = borel V := BorelSpace.measurable_eq
        rw [hborel] at hpre_meas
        intro x hx
        exact (hgen (some ⁻¹' A) hpre_meas x hx).mp hv_pre
      rintro _ ⟨x, hx, rfl⟩
      exact hsub hx
  have htendsto : Tendsto (fun m ↦ μ (B m)) atTop (𝓝 (μ (⋂ m, B m))) :=
    tendsto_measure_iInter_atTop (fun m ↦ (hB_meas m).nullMeasurableSet) hB_anti
      ⟨0, measure_ne_top μ _⟩
  have htendsto_inf : Tendsto (fun m ↦ μ (B m)) atTop (𝓝 (⨅ m, μ (B m))) :=
    tendsto_atTop_iInf fun m n hmn ↦ measure_mono (hB_anti hmn)
  rw [h_outer, hsomeE_eq, tendsto_nhds_unique htendsto htendsto_inf]

/-- For a Markov kernel `K : Kernel S (Option V)` into a second-countable pseudometric Borel
space with an isolated cemetery point `none`, the singleton mass map `(y, v) ↦ K y {some v}` is
jointly measurable. -/
theorem measurable_kernel_singleton {S V : Type*} [MeasurableSpace S]
    [PseudoMetricSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    (K : ProbabilityTheory.Kernel S (Option V)) [ProbabilityTheory.IsMarkovKernel K] :
    Measurable (fun p : S × V ↦ K p.1 {some p.2}) := by
  have heq : (fun p : S × V ↦ K p.1 {some p.2}) =
      fun p : S × V ↦ ⨅ m : ℕ,
        ∫⁻ w, {u : Option V | ∃ x : V, u = some x ∧ dist x p.2 < 1 / (m + 1 : ℝ)}.indicator 1 w
          ∂K p.1 := by
    ext ⟨y, v⟩
    rw [measure_singleton_some_eq_iInf_ball (K y) v]
    refine iInf_congr fun m ↦ ?_
    have hBm : MeasurableSet
        {u : Option V | ∃ x : V, u = some x ∧ dist x v < 1 / (m + 1 : ℝ)} := by
      have heqB : {u : Option V | ∃ x : V, u = some x ∧ dist x v < 1 / (m + 1 : ℝ)} =
          some '' Metric.ball v (1 / (m + 1 : ℝ)) := by
        ext w
        cases w <;> simp [Metric.mem_ball]
      rw [heqB]
      exact Option.measurableEmbedding_some.measurableSet_image.mpr
        Metric.isOpen_ball.measurableSet
    rw [lintegral_indicator_one hBm]
  rw [heq]
  refine Measurable.iInf fun m ↦ ?_
  let K' : Kernel (S × V) (Option V) := K.comap Prod.fst measurable_fst
  let U : Set ((S × V) × V) := {q : (S × V) × V | dist q.2 q.1.2 < 1 / (m + 1 : ℝ)}
  have hdist_meas : Measurable (fun q : (S × V) × V ↦ dist q.2 q.1.2) :=
    (continuous_snd.dist continuous_fst).measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hU_meas : MeasurableSet U :=
    measurableSet_lt hdist_meas measurable_const
  let T : Set ((S × V) × Option V) :=
    {q : (S × V) × Option V | ∃ x : V, q.2 = some x ∧ (q.1, x) ∈ U}
  have hT_meas : MeasurableSet T := measurableSet_liftSome hU_meas
  have h_ind_meas : Measurable (T.indicator (1 : (S × V) × Option V → ℝ≥0∞)) :=
    measurable_const.indicator hT_meas
  have h_step : (fun p : S × V ↦
      ∫⁻ w, {u : Option V | ∃ x : V, u = some x ∧ dist x p.2 < 1 / (m + 1 : ℝ)}.indicator 1 w
        ∂K p.1) =
      fun p : S × V ↦ ∫⁻ w, T.indicator (1 : (S × V) × Option V → ℝ≥0∞) (p, w) ∂K' p := by
    ext ⟨y, v⟩
    simp only [K', Kernel.comap_apply]
    refine lintegral_congr fun w ↦ ?_
    have hmem : (w ∈ {u : Option V | ∃ x : V, u = some x ∧ dist x v < 1 / (m + 1 : ℝ)}) ↔
        ((y, v), w) ∈ T := by
      cases w <;> simp [T, U]
    by_cases hw : ((y, v), w) ∈ T
    · have hw' : w ∈ {u : Option V | ∃ x : V, u = some x ∧ dist x v < 1 / (m + 1 : ℝ)} :=
        hmem.mpr hw
      simp only [Set.indicator_of_mem hw, Set.indicator_of_mem hw', Pi.one_apply]
    · have hw' : w ∉ {u : Option V | ∃ x : V, u = some x ∧ dist x v < 1 / (m + 1 : ℝ)} :=
        fun h ↦ hw (hmem.mp h)
      simp only [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
  rw [h_step]
  exact h_ind_meas.lintegral_kernel_prod_right'

/-! ### Lemma 2: Conditional Collision -/

/-- Conditional collision lemma: if `U` is a random finite sequence of vertices in `V` such that
no fixed vertex `v : V` occurs in `U` with positive probability, `U₁` and `U₂` are conditionally
independent copies of `U` given `Y'`, and `Z'` is independent of `Y'`, then `Z'` occurs in both
`U₁` and `U₂` with probability zero. -/
theorem conditional_collision {Ω Ω' S V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {P' : MeasureTheory.Measure Ω'} [MeasureTheory.IsProbabilityMeasure P']
    [MeasurableSpace S]
    [PseudoMetricSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    [StandardBorelSpace V]
    {Y : Ω → S} {U : Ω → List V} (hY : Measurable Y) (hU : Measurable U)
    {Y' : Ω' → S} {U₁ U₂ : Ω' → List V} {Z' : Ω' → V}
    (hY' : Measurable Y') (hU₁ : Measurable U₁) (hU₂ : Measurable U₂) (hZ' : Measurable Z')
    (hlaw : P'.map (fun ω' ↦ (Y' ω', (U₁ ω', U₂ ω'))) =
      (P.map Y) ⊗ₘ (ProbabilityTheory.condDistrib U Y P ×ₖ ProbabilityTheory.condDistrib U Y P))
    (hindep : ProbabilityTheory.IndepFun Z' Y' P')
    (hnoatom : ∀ v : V, P {ω | v ∈ U ω} = 0) :
    P' {ω' | Z' ω' ∈ U₁ ω' ∧ Z' ω' ∈ U₂ ω'} = 0 := by
  let κ : Kernel S (List V) := ProbabilityTheory.condDistrib U Y P
  let K : ℕ → Kernel S (Option V) := fun j ↦ κ.map (fun l : List V ↦ l[j]?)
  have hK_markov : ∀ j : ℕ, IsMarkovKernel (K j) := fun j ↦
    Kernel.IsMarkovKernel.map κ (measurable_list_getElem? j)
  have hK_meas : ∀ j : ℕ, Measurable (fun p : S × V ↦ K j p.1 {some p.2}) :=
    fun j ↦ measurable_kernel_singleton (K j)
  let 𝒜 : Set (S × V) := {p : S × V | ∃ j : ℕ, 0 < K j p.1 {some p.2}}
  have h𝒜 : MeasurableSet 𝒜 := by
    have heq : 𝒜 = ⋃ j : ℕ, {p : S × V | 0 < K j p.1 {some p.2}} := by
      ext p
      simp [𝒜]
    rw [heq]
    exact MeasurableSet.iUnion fun j ↦ measurableSet_lt measurable_const (hK_meas j)
  have h𝒜_slice : ∀ v : V, (P.map Y) {y : S | (y, v) ∈ 𝒜} = 0 := by
    intro v
    have h_union : {y : S | (y, v) ∈ 𝒜} = ⋃ j : ℕ, {y : S | 0 < K j y {some v}} := by
      ext y
      simp [𝒜]
    rw [h_union]
    refine measure_iUnion_null fun j ↦ ?_
    have hsomev : MeasurableSet ({some v} : Set (Option V)) := measurableSet_singleton (some v)
    have hcoord_meas : Measurable (fun l : List V ↦ l[j]?) := measurable_list_getElem? j
    have hlint : ∫⁻ y, K j y {some v} ∂(P.map Y) = 0 := by
      have h1 : ∀ y : S, K j y {some v} = κ y ((fun l : List V ↦ l[j]?) ⁻¹' {some v}) :=
        fun y ↦ Kernel.map_apply' κ hcoord_meas y hsomev
      simp_rw [h1]
      rw [← setLIntegral_univ,
        ← Measure.compProd_apply_prod MeasurableSet.univ (hcoord_meas hsomev),
        compProd_map_condDistrib hY.aemeasurable hU.aemeasurable,
        Measure.map_apply (hY.prodMk hU) (MeasurableSet.univ.prod (hcoord_meas hsomev))]
      refine measure_mono_null (fun ω hω ↦ ?_) (hnoatom v)
      simp only [mem_preimage, mem_prod, mem_univ, mem_singleton_iff, true_and] at hω
      exact List.mem_of_getElem? hω
    have hae_zero : ∀ᵐ y ∂(P.map Y), K j y {some v} = 0 :=
      (lintegral_eq_zero_iff (Kernel.measurable_coe (K j) hsomev)).mp hlint
    rw [ae_iff] at hae_zero
    have hset_eq : {y : S | 0 < K j y {some v}} = {y : S | ¬ K j y {some v} = 0} := by
      ext y
      simp [pos_iff_ne_zero]
    rw [hset_eq]
    exact hae_zero
  have hmapY' : P'.map Y' = P.map Y := by
    have hfst := congrArg (Measure.map Prod.fst) hlaw
    rw [Measure.map_map measurable_fst (hY'.prodMk (hU₁.prodMk hU₂))] at hfst
    change P'.map Y' = ((P.map Y) ⊗ₘ (κ ×ₖ κ)).fst at hfst
    rwa [Measure.fst_compProd] at hfst
  have h𝒜_null : P' {ω' | (Y' ω', Z' ω') ∈ 𝒜} = 0 := by
    have hprod : P'.map (fun ω' ↦ (Y' ω', Z' ω')) = (P.map Y).prod (P'.map Z') := by
      rw [hindep.symm.map_prod_eq_prod_map_map hY'.aemeasurable hZ'.aemeasurable, hmapY']
    change P' ((fun ω' ↦ (Y' ω', Z' ω')) ⁻¹' 𝒜) = 0
    rw [← Measure.map_apply (hY'.prodMk hZ') h𝒜, hprod, Measure.prod_apply_symm h𝒜]
    have hrew : ∀ z : V, (P.map Y) ((fun y : S ↦ (y, z)) ⁻¹' 𝒜) = 0 := fun z ↦ h𝒜_slice z
    simp_rw [hrew]
    exact lintegral_zero
  have hnon𝒜_null : P' {ω' | ∃ v : V, v ∈ U₁ ω' ∧ v ∈ U₂ ω' ∧ (Y' ω', v) ∉ 𝒜} = 0 := by
    have hsub : {ω' | ∃ v : V, v ∈ U₁ ω' ∧ v ∈ U₂ ω' ∧ (Y' ω', v) ∉ 𝒜} ⊆
        ⋃ (i : ℕ) (j : ℕ),
          {ω' | ∃ v : V, (U₁ ω')[i]? = some v ∧ (U₂ ω')[j]? = some v ∧ (Y' ω', v) ∉ 𝒜} := by
      rintro ω' ⟨v, hv₁, hv₂, hv𝒜⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv₁
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv₂
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ⟨v, hi, hj, hv𝒜⟩⟩⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_)
    let Eij : Set (S × (List V × List V)) :=
      {q | q.2.1[i]? = q.2.2[j]? ∧ Option.elim' False (fun v ↦ (q.1, v) ∉ 𝒜) q.2.1[i]?}
    have hEij_meas : MeasurableSet Eij := by
      have hm1 : Measurable (fun q : S × (List V × List V) ↦ q.2.1[i]?) :=
        (measurable_list_getElem? i).comp (measurable_fst.comp measurable_snd)
      have hm2 : Measurable (fun q : S × (List V × List V) ↦ q.2.2[j]?) :=
        (measurable_list_getElem? j).comp (measurable_snd.comp measurable_snd)
      have hm_eq : MeasurableSet {q : S × (List V × List V) | q.2.1[i]? = q.2.2[j]?} :=
        measurableSet_eq_fun hm1 hm2
      have hm_not𝒜 : MeasurableSet
          {q : S × (List V × List V) | Option.elim' False (fun v ↦ (q.1, v) ∉ 𝒜) q.2.1[i]?} := by
        have hproj : Measurable (fun r : (S × (List V × List V)) × V ↦ (r.1.1, r.2)) :=
          (measurable_fst.comp measurable_fst).prodMk measurable_snd
        have hlift := measurableSet_liftSome (h𝒜.compl.preimage hproj)
        have hpre : (fun q : S × (List V × List V) ↦ (q, q.2.1[i]?)) ⁻¹'
            {r : (S × (List V × List V)) × Option V | ∃ v : V, r.2 = some v ∧ (r.1.1, v) ∉ 𝒜} =
            {q : S × (List V × List V) |
              Option.elim' False (fun v ↦ (q.1, v) ∉ 𝒜) q.2.1[i]?} := by
          ext q
          cases hq : q.2.1[i]? <;> simp [hq]
        rw [← hpre]
        exact (measurable_id.prodMk hm1) hlift
      exact hm_eq.inter hm_not𝒜
    have hpre_eq : {ω' | ∃ v : V, (U₁ ω')[i]? = some v ∧ (U₂ ω')[j]? = some v ∧ (Y' ω', v) ∉ 𝒜} =
        (fun ω' ↦ (Y' ω', (U₁ ω', U₂ ω'))) ⁻¹' Eij := by
      ext ω'
      simp only [mem_ofPred_eq, mem_preimage, Eij]
      cases h1 : (U₁ ω')[i]? with
      | none => simp
      | some v =>
        simp only [Option.elim'_some]
        refine ⟨?_, ?_⟩
        · rintro ⟨w, hw, h2, h𝒜w⟩
          cases hw
          exact ⟨h2.symm, h𝒜w⟩
        · rintro ⟨h2, h𝒜v⟩
          exact ⟨v, rfl, h2.symm, h𝒜v⟩
    rw [hpre_eq, ← Measure.map_apply (hY'.prodMk (hU₁.prodMk hU₂)) hEij_meas, hlaw,
      Measure.compProd_apply hEij_meas]
    have hker_meas : Measurable (fun y : S ↦ (κ ×ₖ κ) y (Prod.mk y ⁻¹' Eij)) :=
      Kernel.measurable_kernel_prodMk_left hEij_meas
    refine (lintegral_eq_zero_iff hker_meas).mpr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hslice_meas : MeasurableSet (Prod.mk y ⁻¹' Eij) := measurable_prodMk_left hEij_meas
    rw [Kernel.prod_apply' κ κ y hslice_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hslice_meas)).mpr
      (Filter.Eventually.of_forall fun l₁ ↦ ?_)
    dsimp only
    cases hl₁ : l₁[i]? with
    | none =>
      have hemp : Prod.mk l₁ ⁻¹' (Prod.mk y ⁻¹' Eij) = ∅ := by
        ext l₂
        simp [Eij, hl₁]
      simp [hemp]
    | some v =>
      by_cases hy𝒜 : (y, v) ∈ 𝒜
      · have hemp : Prod.mk l₁ ⁻¹' (Prod.mk y ⁻¹' Eij) = ∅ := by
          ext l₂
          simp [Eij, hl₁, hy𝒜]
        simp [hemp]
      · have hset : Prod.mk l₁ ⁻¹' (Prod.mk y ⁻¹' Eij) =
            (fun l₂ : List V ↦ l₂[j]?) ⁻¹' {some v} := by
          ext l₂
          simp [Eij, hl₁, hy𝒜, eq_comm]
        rw [hset, ← Kernel.map_apply' κ (measurable_list_getElem? j) y
          (measurableSet_singleton (some v))]
        have hnotpos : ¬ (0 < K j y {some v}) := fun hpos ↦ hy𝒜 ⟨j, hpos⟩
        exact le_antisymm (not_lt.mp hnotpos) bot_le
  refine measure_mono_null (fun ω' hω' ↦ ?_) (measure_union_null h𝒜_null hnon𝒜_null)
  by_cases hy𝒜 : (Y' ω', Z' ω') ∈ 𝒜
  · exact Or.inl hy𝒜
  · exact Or.inr ⟨Z' ω', hω'.1, hω'.2, hy𝒜⟩

/-! ### Lemma 3: Independence Consequence -/

/-- If a real-valued random variable `W` is independent of `Y` and agrees almost surely with
`h (Y ω)` on an event `{Y ω ∈ B}` of positive probability, then `W` is almost surely constant. -/
theorem ae_eq_const_of_indep_of_eq_on {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {W : Ω → ℝ} {Y : Ω → S} (hW : Measurable W) (hY : Measurable Y)
    (hindep : ProbabilityTheory.IndepFun W Y P)
    {B : Set S} (hB : MeasurableSet B) (hBpos : 0 < P (Y ⁻¹' B))
    {h : S → ℝ} (hh : Measurable h)
    (heq : ∀ᵐ ω ∂P, Y ω ∈ B → W ω = h (Y ω)) :
    ∃ c : ℝ, ∀ᵐ ω ∂P, W ω = c := by
  let E : Set (ℝ × S) := {p : ℝ × S | p.2 ∈ B ∧ p.1 = h p.2}
  have hE : MeasurableSet E :=
    (measurable_snd hB).inter (measurableSet_eq_fun measurable_fst (hh.comp measurable_snd))
  have hPE : P (Y ⁻¹' B) = ((P.map W).prod (P.map Y)) E := by
    have hae_set : (Y ⁻¹' B : Set Ω) =ᵐ[P] (fun ω ↦ (W ω, Y ω)) ⁻¹' E := by
      filter_upwards [heq] with ω hω
      simp only [mem_preimage, mem_ofPred_eq, E]
      exact ⟨fun hyB ↦ ⟨hyB, hω hyB⟩, fun hEω ↦ hEω.1⟩
    rw [measure_congr hae_set, ← Measure.map_apply (hW.prodMk hY) hE,
      hindep.map_prod_eq_prod_map_map hW.aemeasurable hY.aemeasurable]
  have hfub : ((P.map W).prod (P.map Y)) E = ∫⁻ y in B, (P.map W) {h y} ∂(P.map Y) := by
    rw [Measure.prod_apply_symm hE, ← lintegral_indicator hB]
    refine lintegral_congr fun y ↦ ?_
    by_cases hyB : y ∈ B
    · have hpre : (fun w : ℝ ↦ (w, y)) ⁻¹' E = {h y} := by
        ext w
        simp [E, hyB]
      rw [Set.indicator_of_mem hyB, hpre]
    · have hemp : (fun w : ℝ ↦ (w, y)) ⁻¹' E = ∅ := by
        ext w
        simp [E, hyB]
      rw [Set.indicator_of_notMem hyB, hemp, measure_empty]
  have hmeas_sing : Measurable (fun y : S ↦ (P.map W) {h y}) := by
    have hE' : MeasurableSet {p : S × ℝ | p.2 = h p.1} :=
      measurableSet_eq_fun measurable_snd (hh.comp measurable_fst)
    have hk := Kernel.measurable_kernel_prodMk_left (κ := Kernel.const S (P.map W)) hE'
    have hkeq : (fun y : S ↦ (P.map W) {h y}) =
        fun y : S ↦ (Kernel.const S (P.map W)) y (Prod.mk y ⁻¹' {p : S × ℝ | p.2 = h p.1}) := by
      ext y
      simp [Kernel.const_apply, preimage]
    rwa [hkeq]
  have hsum : ∫⁻ y in B, (1 - (P.map W) {h y}) ∂(P.map Y) + P (Y ⁻¹' B) = P (Y ⁻¹' B) := by
    have hadd : ∫⁻ y in B, (1 - (P.map W) {h y}) ∂(P.map Y) +
        ∫⁻ y in B, (P.map W) {h y} ∂(P.map Y) =
        ∫⁻ y in B, (1 - (P.map W) {h y} + (P.map W) {h y}) ∂(P.map Y) :=
      (lintegral_add_left (measurable_const.sub hmeas_sing) _).symm
    conv_lhs =>
      arg 2
      rw [hPE, hfub]
    rw [hadd]
    have h1 : ∀ y : S, 1 - (P.map W) {h y} + (P.map W) {h y} = 1 :=
      fun y ↦ tsub_add_cancel_of_le prob_le_one
    simp_rw [h1]
    rw [setLIntegral_one, Measure.map_apply hY hB]
  have hzero : ∫⁻ y in B, (1 - (P.map W) {h y}) ∂(P.map Y) = 0 :=
    WithTop.add_right_cancel (measure_ne_top P _) (hsum.trans (zero_add _).symm)
  have hae_one : ∀ᵐ y ∂((P.map Y).restrict B), (P.map W) {h y} = 1 := by
    have hae_sub : ∀ᵐ y ∂((P.map Y).restrict B), 1 - (P.map W) {h y} = 0 :=
      (lintegral_eq_zero_iff (measurable_const.sub hmeas_sing)).mp hzero
    filter_upwards [hae_sub] with y hy
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hy)
  have hneBot : (ae ((P.map Y).restrict B)).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Measure.map_apply hY hB]
    exact ne_of_gt hBpos
  obtain ⟨y₀, hy₀⟩ := hae_one.exists
  refine ⟨h y₀, ?_⟩
  rw [ae_iff]
  have hcompl : {ω | W ω ≠ h y₀} = W ⁻¹' ({h y₀}ᶜ) := rfl
  rw [hcompl, ← Measure.map_apply hW (measurableSet_singleton (h y₀)).compl,
    prob_compl_eq_zero_iff (measurableSet_singleton (h y₀))]
  exact hy₀

end Papers.arxiv_2608_15344
