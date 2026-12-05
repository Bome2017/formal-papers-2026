module

public import Papers.arxiv_2608_15344.Dynamics

import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2608_15344.CollisionLemmas
import Papers.arxiv_2608_15344.PathExtraction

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
# Time Rigidity of the Counterexample Process

This module formalizes Proposition 2 (`\label{prop_rigidity}` and `\eqref{eqn_T}` in Section 4)
of Yanlin Qu and Peter Glynn, *A Harris recurrent continuous-time Markov process without
wide-sense regenerative structure* (`arXiv:2608.15344`), under standard Lean axioms.

## Main declarations

- **Time rigidity (Section 4, Proposition 2)**: `time_rigidity`.

## Source correspondence

- Specification file: `aap-template.tex`
  - `\label{prop_rigidity}` and `\eqref{eqn_T}` (Section 4, Proposition 2): `time_rigidity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15344

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal ProbabilityTheory Topology Papers.arxiv_2608_15344

section VertexCollisionHelper

private noncomputable local instance instMetricSpaceVertexSpace : MetricSpace VertexSpace :=
  TopologicalSpace.metrizableSpaceMetric VertexSpace

private lemma conditional_collision_vertexSpace {Ω Ω' S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {P' : MeasureTheory.Measure Ω'} [MeasureTheory.IsProbabilityMeasure P']
    [MeasurableSpace S]
    {Y : Ω → S} {U : Ω → List VertexSpace} (hY : Measurable Y) (hU : Measurable U)
    {Y' : Ω' → S} {U₁ U₂ : Ω' → List VertexSpace} {Z' : Ω' → VertexSpace}
    (hY' : Measurable Y') (hU₁ : Measurable U₁) (hU₂ : Measurable U₂) (hZ' : Measurable Z')
    (hlaw : P'.map (fun ω' ↦ (Y' ω', (U₁ ω', U₂ ω'))) =
      (P.map Y) ⊗ₘ (ProbabilityTheory.condDistrib U Y P ×ₖ ProbabilityTheory.condDistrib U Y P))
    (hindep : ProbabilityTheory.IndepFun Z' Y' P')
    (hnoatom : ∀ v : VertexSpace, P {ω | v ∈ U ω} = 0) :
    P' {ω' | Z' ω' ∈ U₁ ω' ∧ Z' ω' ∈ U₂ ω'} = 0 :=
  conditional_collision hY hU hY' hU₁ hU₂ hZ' hlaw hindep hnoatom

end VertexCollisionHelper

attribute [local instance] instMetricSpaceStateSpace

/-! ### List-Space Measurability Helpers -/

private lemma measurable_list_getLast? :
    Measurable (fun l : List VertexSpace ↦ l.getLast?) := by
  refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
  by_cases h : 0 < n
  · have hfn : (fun g : Fin n → VertexSpace ↦ (List.ofFn g).getLast?) =
        some ∘ fun g ↦ g ⟨n - 1, by omega⟩ := by
      ext g
      have hne : List.ofFn g ≠ [] := List.length_pos_iff.mp (by simp [h])
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      simp [List.length_ofFn, List.getElem_ofFn]
    rw [hfn]
    exact Option.measurable_some.comp (measurable_pi_apply (⟨n - 1, by omega⟩ : Fin n))
  · obtain rfl : n = 0 := by omega
    simp only [List.ofFn_zero, List.getLast?_nil]
    exact measurable_const

private lemma measurable_pathLength : Measurable pathLength := by
  refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
  have hfn : (fun g : Fin n → VertexSpace ↦ pathLength (List.ofFn g)) = fun g ↦
      ∑ i : Fin (n - 1), edgeLen (g ⟨i.1, by omega⟩, g ⟨i.1 + 1, by omega⟩) := by
    ext g
    rw [pathLength_def]
    have hlen : n - 1 = (List.ofFn g).length - 1 := by rw [List.length_ofFn]
    refine (Equiv.sum_comp (finCongr hlen)
      (fun i : Fin ((List.ofFn g).length - 1) ↦
        edgeLen ((List.ofFn g)[i.1]'(by omega), (List.ofFn g)[i.1 + 1]'(by omega)))).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp [finCongr_apply, Fin.val_cast, List.getElem_ofFn]
  rw [hfn]
  exact Finset.measurable_sum Finset.univ fun (i : Fin (n - 1)) _ ↦
    measurable_edgeLen.comp
      ((measurable_pi_apply (⟨i.1, by omega⟩ : Fin n)).prodMk
        (measurable_pi_apply (⟨i.1 + 1, by omega⟩ : Fin n)))

private lemma measurable_list_tail :
    Measurable (List.tail : List VertexSpace → List VertexSpace) := by
  refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
  have hfn : (fun g : Fin n → VertexSpace ↦ (List.ofFn g).tail) =
      List.ofFn ∘ fun g (i : Fin (n - 1)) ↦ g ⟨i.1 + 1, by omega⟩ := by
    ext g : 1
    refine List.ext_getElem (by simp [List.length_tail]) fun i hi1 hi2 ↦ ?_
    simp [List.getElem_tail]
  rw [hfn]
  exact TauCeti.measurable_list_ofFn.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1 + 1, by omega⟩ : Fin n))

private lemma measurableSet_list_nodup : MeasurableSet {l : List VertexSpace | l.Nodup} := by
  have heq : {l : List VertexSpace | l.Nodup} =
      ⋂ (i : ℕ) (j : ℕ) (_ : i < j),
        {l : List VertexSpace | l[i]? = none ∨ l[i]? ≠ l[j]?} := by
    ext l
    simp only [List.nodup_iff_injective_getElem, Function.Injective, mem_ofPred_eq, mem_iInter]
    refine ⟨fun hinj i j hij ↦ ?_, fun h i j heq ↦ ?_⟩
    · by_cases hi : i < l.length
      · by_cases hj : j < l.length
        · simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
            ne_eq, Option.some.injEq]
          exact Or.inr fun h1 ↦ Nat.ne_of_lt hij
            (Fin.val_eq_of_eq (hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h1))
        · simp [List.getElem?_eq_getElem hi, List.getElem?_eq_none (not_lt.mp hj)]
      · exact Or.inl (List.getElem?_eq_none (not_lt.mp hi))
    · rcases lt_trichotomy i.1 j.1 with hij | hij | hji
      · exact absurd (by simp [heq]) ((h i.1 j.1 hij).resolve_left (by simp [i.2]))
      · exact Fin.ext hij
      · exact absurd (by simp [heq]) ((h j.1 i.1 hji).resolve_left (by simp [j.2]))
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_eq_fun (measurable_list_getElem? i) measurable_const).union
      (measurableSet_eq_fun (measurable_list_getElem? i) (measurable_list_getElem? j)).compl

/-! ### Proposition 2 (Time Rigidity) -/

private noncomputable def extractMarks (x : StateSpace) (ω : SkorokhodState) : ℕ → VertexSpace :=
  fun i ↦ (pathStepData x ω i).2

private lemma measurable_extractMarks (x : StateSpace) : Measurable (extractMarks x) :=
  measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pathStepData x i)

private def goodPathSet (x : StateSpace) : Set SkorokhodState :=
  {ω | (∀ q : ℚ≥0, constructPath x (extractMarks x ω) q = ω q) ∧
    Function.Injective (extractMarks x ω) ∧
    (∀ i : ℕ, extractMarks x ω i ≠ x.1.1) ∧
    (∀ i : ℕ, extractMarks x ω i ≠ x.1.2)}

private lemma measurableSet_goodPathSet (x : StateSpace) : MeasurableSet (goodPathSet x) := by
  have : Countable ℚ≥0 := Subtype.countable
  have h1 : MeasurableSet
      {ω : SkorokhodState | ∀ q : ℚ≥0, constructPath x (extractMarks x ω) q = ω q} := by
    rw [show {ω : SkorokhodState | ∀ q : ℚ≥0, constructPath x (extractMarks x ω) q = ω q} =
        ⋂ q : ℚ≥0, {ω : SkorokhodState | constructPath x (extractMarks x ω) q = ω q} by ext; simp]
    exact MeasurableSet.iInter fun q ↦ measurableSet_eq_fun
      ((measurable_skorokhod_eval (S := StateSpace) q).comp
        ((measurable_constructPath.comp measurable_prodMk_left).comp (measurable_extractMarks x)))
      (measurable_skorokhod_eval q)
  have h2 : MeasurableSet {ω : SkorokhodState | Function.Injective (extractMarks x ω)} := by
    rw [show {ω : SkorokhodState | Function.Injective (extractMarks x ω)} =
        ⋂ (i : ℕ) (j : ℕ) (_ : i ≠ j),
          {ω : SkorokhodState | extractMarks x ω i ≠ extractMarks x ω j} by
      ext ω; simp only [Function.Injective, mem_ofPred_eq, mem_iInter]
      exact ⟨fun hinj i j hij h ↦ hij (hinj h),
        fun h i j heq ↦ by_contra fun hij ↦ h i j hij heq⟩]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦
        (measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_extractMarks x))
          ((measurable_pi_apply j).comp (measurable_extractMarks x))).compl
  have hpt (w : VertexSpace) :
      MeasurableSet {ω : SkorokhodState | ∀ i : ℕ, extractMarks x ω i ≠ w} := by
    rw [show {ω : SkorokhodState | ∀ i : ℕ, extractMarks x ω i ≠ w} =
        ⋂ i : ℕ, {ω : SkorokhodState | extractMarks x ω i ≠ w} by ext; simp]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_extractMarks x))
        measurable_const).compl
  exact h1.inter (h2.inter ((hpt x.1.1).inter (hpt x.1.2)))

private lemma constructPath_extractMarks_eq_of_mem {x : StateSpace} {ω : SkorokhodState}
    (hω : ω ∈ goodPathSet x) : constructPath x (extractMarks x ω) = ω := by
  refine DFunLike.ext _ _ fun t ↦ ?_
  have hex : ∀ n : ℕ, ∃ q : ℚ≥0, t < q ∧ ((q : ℝ≥0) : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) :=
    fun n ↦ by
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right (t : ℝ)
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      exact ⟨⟨r, Rat.cast_nonneg.mp (t.2.trans hr1.le)⟩, NNReal.coe_lt_coe.mp hr1, hr2⟩
  choose q hq_gt hq_lt using hex
  have hq_tend : Tendsto (fun n : ℕ ↦ (q n : ℝ≥0)) atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hq_gt n)))]
    linarith [hq_lt n]
  have htend (g : SkorokhodState) : Tendsto (fun n : ℕ ↦ g (q n)) atTop (𝓝 (g t)) :=
    (g.isCadlag.isRightContinuous t).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
        (Eventually.of_forall hq_gt))
  exact tendsto_nhds_unique ((htend _).congr (fun n ↦ hω.1 (q n))) (htend ω)

private lemma markProdMeasure_map_apply (i : ℕ) :
    markProdMeasure.map (fun V : ℕ → VertexSpace ↦ V i) = vertexMeasure :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ vertexMeasure) i

private lemma ae_mem_goodPathSet (x : StateSpace) : ∀ᵐ ω ∂pathLaw x, ω ∈ goodPathSet x := by
  have hconstruct_meas : Measurable (constructPath x) :=
    measurable_constructPath.comp measurable_prodMk_left
  rw [pathLaw_eq_map]
  refine (ae_map_iff hconstruct_meas.aemeasurable (measurableSet_goodPathSet x)).mpr ?_
  have hcoord : iIndepFun (fun (i : ℕ) (V : ℕ → VertexSpace) ↦ V i) markProdMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ vertexMeasure) fun _ ↦ measurable_id
  have hne_pair : ∀ (i j : ℕ), i ≠ j → ∀ᵐ V ∂markProdMeasure, V i ≠ V j := fun i j hij ↦ by
    rw [ae_iff]; simp only [ne_eq, not_not]
    have hprod_map : markProdMeasure.map (fun V : ℕ → VertexSpace ↦ (V i, V j)) =
        vertexMeasure.prod vertexMeasure := by
      rw [(hcoord.indepFun hij).map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable, markProdMeasure_map_apply i,
        markProdMeasure_map_apply j]
    have hdiag : MeasurableSet {p : VertexSpace × VertexSpace | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [show {V : ℕ → VertexSpace | V i = V j} =
        (fun V : ℕ → VertexSpace ↦ (V i, V j)) ⁻¹'
          {p : VertexSpace × VertexSpace | p.1 = p.2} from rfl,
      ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hdiag,
      hprod_map, Measure.prod_apply_symm hdiag]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hdiag)).mpr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    have hpre : (fun u : VertexSpace ↦ (u, v)) ⁻¹'
        {p : VertexSpace × VertexSpace | p.1 = p.2} = {v} := by ext u; simp
    dsimp only; rw [hpre]; exact noAtoms_vertexMeasure.measure_singleton v
  have hne_pt (i : ℕ) (w : VertexSpace) : ∀ᵐ V ∂markProdMeasure, V i ≠ w := by
    rw [ae_iff]; simp only [ne_eq, not_not]
    rw [show {V : ℕ → VertexSpace | V i = w} = (fun V : ℕ → VertexSpace ↦ V i) ⁻¹' {w} from rfl,
      ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton w),
      markProdMeasure_map_apply i]
    exact noAtoms_vertexMeasure.measure_singleton w
  have hae_inj : ∀ᵐ V ∂markProdMeasure, Function.Injective V := by
    change ∀ᵐ V ∂markProdMeasure, ∀ i j, V i = V j → i = j
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · subst hij; exact Filter.Eventually.of_forall fun _ _ ↦ rfl
    · filter_upwards [hne_pair i j hij] with V hV h_eq using absurd h_eq hV
  filter_upwards [hae_inj, ae_all_iff.mpr fun i ↦ hne_pt i x.1.1,
    ae_all_iff.mpr fun i ↦ hne_pt i x.1.2] with V hinj hx1 hx2
  have hex_eq : extractMarks x (constructPath x V) = V := by
    ext i; simp [extractMarks, pathStepData_constructPath]
  exact ⟨fun q ↦ by rw [hex_eq], by rwa [hex_eq], fun i ↦ by rw [hex_eq]; exact hx1 i,
    fun i ↦ by rw [hex_eq]; exact hx2 i⟩

private abbrev CouplingSpace :=
  StateSpace × (ℝ≥0 × List VertexSpace) × (ℝ≥0 × List VertexSpace)

private def goodCompletedTuple (x : StateSpace) : Set (StateSpace × ℝ≥0 × List VertexSpace) :=
  {r | IsSimplePath r.2.2 ∧ r.2.2[0]? = some x.1.2 ∧ r.2.2.getLast? = some r.1.1.1 ∧
    pathLength r.2.2 + remTime x + elapsedTime r.1 = (r.2.1 : ℝ)}

private lemma measurableSet_goodCompletedTuple (x : StateSpace) :
    MeasurableSet (goodCompletedTuple x) := by
  rw [show goodCompletedTuple x = {r : StateSpace × ℝ≥0 × List VertexSpace |
      1 ≤ r.2.2.length ∧ r.2.2.Nodup ∧ r.2.2[0]? = some x.1.2 ∧
      r.2.2.getLast? = some r.1.1.1 ∧
      pathLength r.2.2 + remTime x + elapsedTime r.1 = (r.2.1 : ℝ)} by
    ext r; simp only [goodCompletedTuple, isSimplePath_def, mem_ofPred_eq, ne_eq,
      ← List.length_pos_iff, Nat.pos_iff_ne_zero, Nat.one_le_iff_ne_zero, and_assoc]]
  have hm_l : Measurable (fun r : StateSpace × ℝ≥0 × List VertexSpace ↦ r.2.2) :=
    measurable_snd.comp measurable_snd
  have hm_start : Measurable (fun r : StateSpace × ℝ≥0 × List VertexSpace ↦ r.1.1.1) :=
    (measurable_fst (α := VertexSpace) (β := VertexSpace)).comp
      ((measurable_fst (α := VertexSpace × VertexSpace) (β := CircleSpace)).comp measurable_fst)
  exact (measurableSet_le (measurable_const (a := (1 : ℕ)))
      (TauCeti.measurable_list_length.comp hm_l)).inter
    ((hm_l measurableSet_list_nodup).inter
      ((measurableSet_eq_fun ((measurable_list_getElem? 0).comp hm_l)
          (measurable_const (a := some x.1.2))).inter
        ((measurableSet_eq_fun (measurable_list_getLast?.comp hm_l)
            (Option.measurable_some.comp hm_start)).inter
          (measurableSet_eq_fun
            (((measurable_pathLength.comp hm_l).add (measurable_const (a := remTime x))).add
              (measurable_elapsedTime.comp measurable_fst))
            (NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_snd))))))

private lemma ae_eq_const_of_prod_diag_zero {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]
    (hdiag : (μ.prod μ) {p : ℝ≥0 × ℝ≥0 | p.1 ≠ p.2} = 0) : ∃ c : ℝ≥0, μ ({c}ᶜ) = 0 := by
  have hdiag_set : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 = p.2}ᶜ :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [show {p : ℝ≥0 × ℝ≥0 | p.1 ≠ p.2} = {p : ℝ≥0 × ℝ≥0 | p.1 = p.2}ᶜ from rfl,
    Measure.prod_apply_symm hdiag_set] at hdiag
  have hae : ∀ᵐ c ∂μ, μ ({c}ᶜ) = 0 := by
    filter_upwards [(lintegral_eq_zero_iff
      (measurable_measure_prodMk_right hdiag_set)).mp hdiag] with c hc
    rwa [show (fun t : ℝ≥0 ↦ (t, c)) ⁻¹' {p : ℝ≥0 × ℝ≥0 | p.1 = p.2}ᶜ = {c}ᶜ by ext; simp] at hc
  exact hae.exists

/-- **Proposition 2 (Time rigidity)**: for every initial state
$x \in \mathcal{S}$, on any probability extension preserving the path law $P_x$, every finite
random time $T \ge 0$ independent of $X(T)$ is almost surely constant. -/
theorem time_rigidity (x : StateSpace) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → SkorokhodState} (hX_meas : Measurable X) (hX_law : Measure.map X P = pathLaw x)
    {T : Ω → ℝ≥0} (hT_meas : Measurable T)
    (h_indep : ProbabilityTheory.IndepFun T (fun ω ↦ X ω (T ω)) P) :
    ∃ c : ℝ≥0, ∀ᵐ ω ∂P, T ω = c := by
  let Y : Ω → StateSpace := fun ω ↦ X ω (T ω)
  have hY_meas : Measurable Y := measurable_skorokhod_eval_prod.comp (hX_meas.prodMk hT_meas)
  have hT_real_meas : Measurable (fun ω : Ω ↦ (T ω : ℝ)) :=
    NNReal.continuous_coe.measurable.comp hT_meas
  have h_indep_real : ProbabilityTheory.IndepFun (fun ω : Ω ↦ (T ω : ℝ)) Y P :=
    h_indep.comp NNReal.continuous_coe.measurable measurable_id
  have hae_good : ∀ᵐ ω ∂P, X ω ∈ goodPathSet x :=
    (ae_map_iff hX_meas.aemeasurable (measurableSet_goodPathSet x)).mp
      (hX_law.symm ▸ ae_mem_goodPathSet x)
  have hY_eval : ∀ {ω}, X ω ∈ goodPathSet x →
      Y ω = pathEval x (extractMarks x (X ω)) (T ω : ℝ) := fun {ω} hω ↦
    (congrArg (fun η : SkorokhodState ↦ η (T ω))
      (constructPath_extractMarks_eq_of_mem hω)).symm.trans (constructPath_apply _ _ _)
  have h_toNNReal : ∀ {c₀ : ℝ}, (∀ᵐ ω ∂P, (T ω : ℝ) = c₀) →
      ∃ c : ℝ≥0, ∀ᵐ ω ∂P, T ω = c := fun {c₀} hc₀ ↦ ⟨Real.toNNReal c₀, by
    filter_upwards [hc₀] with ω hω
    exact NNReal.coe_injective (hω.trans (Real.coe_toNNReal _ (hω ▸ (T ω).2)).symm)⟩
  have h_edge_iff : ∀ᵐ ω ∂P, currentEdge (Y ω) = x.1 ↔ (T ω : ℝ) < remTime x := by
    filter_upwards [hae_good] with ω hω
    rw [hY_eval hω]
    by_cases hlt : (T ω : ℝ) < remTime x
    · simp [pathEval_of_lt_remTime hlt, hlt]
    · simp only [hlt, iff_false]
      let V := extractMarks x (X ω)
      let n := stepIndex x V (T ω : ℝ)
      have hn_pos : 1 ≤ n := by
        by_contra! h0
        exact hlt ((stepIndex_eq_zero_iff (NNReal.coe_nonneg (T ω))).mp (Nat.lt_one_iff.mp h0))
      have hlo : jumpTime x V ((n - 1) + 1) ≤ (T ω : ℝ) :=
        (Nat.sub_add_cancel hn_pos).symm ▸ jumpTime_stepIndex_le (NNReal.coe_nonneg (T ω))
      have hhi : (T ω : ℝ) < jumpTime x V ((n - 1) + 2) := by
        rw [show (n - 1) + 2 = n + 1 by omega]; exact lt_jumpTime_stepIndex_succ x V (T ω : ℝ)
      rw [pathEval_of_jumpTime hlo hhi]; intro heq
      have h2 : vertexAt x V ((n - 1) + 1) = x.1.2 := congrArg Prod.snd heq
      rw [vertexAt_succ] at h2; exact hω.2.2.2 (n - 1) h2
  let E_T : Set ℝ := {t : ℝ | t < remTime x}
  let E_Y : Set StateSpace := {y : StateSpace | currentEdge y = x.1}
  have hET_meas : MeasurableSet E_T := measurableSet_lt measurable_id measurable_const
  have hEY_meas : MeasurableSet E_Y :=
    measurableSet_eq_fun measurable_currentEdge measurable_const
  have hae_set1 : ((fun ω : Ω ↦ (T ω : ℝ)) ⁻¹' E_T : Set Ω) =ᵐ[P] Y ⁻¹' E_Y := by
    filter_upwards [h_edge_iff] with ω hω
    simpa [E_T, E_Y, currentEdge_apply] using hω.symm
  have hp_cases : P ((fun ω : Ω ↦ (T ω : ℝ)) ⁻¹' E_T) = 0 ∨
      P ((fun ω : Ω ↦ (T ω : ℝ)) ⁻¹' E_T) = 1 := by
    have hinter : ((fun ω : Ω ↦ (T ω : ℝ)) ⁻¹' E_T) ∩ (Y ⁻¹' E_Y) =ᵐ[P]
        (fun ω : Ω ↦ (T ω : ℝ)) ⁻¹' E_T := by
      filter_upwards [hae_set1] with ω hω; simp [hω]
    have hmul :=
      (indepFun_iff_measure_inter_preimage_eq_mul.mp h_indep_real) E_T E_Y hET_meas hEY_meas
    rw [measure_congr hinter, ← measure_congr hae_set1] at hmul
    have htr : (P ((fun ω : Ω ↦ (T ω : ℝ)) ⁻¹' E_T)).toReal *
        ((P ((fun ω : Ω ↦ (T ω : ℝ)) ⁻¹' E_T)).toReal - 1) = 0 := by
      have := congrArg ENNReal.toReal hmul; rw [ENNReal.toReal_mul] at this; linarith
    rcases mul_eq_zero.mp htr with h0 | h1
    · exact Or.inl (((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top P _))
    · exact Or.inr ((ENNReal.toReal_eq_one_iff _).mp (sub_eq_zero.mp h1))
  rcases hp_cases with hp0 | hp1
  · have hT_ge_J1 : ∀ᵐ ω ∂P, remTime x ≤ (T ω : ℝ) := by
      rw [ae_iff, show {ω : Ω | ¬ remTime x ≤ (T ω : ℝ)} =
        (fun ω : Ω ↦ (T ω : ℝ)) ⁻¹' E_T by ext; simp [E_T]]
      exact hp0
    have h_start_iff : ∀ᵐ ω ∂P, currentStart (Y ω) = x.1.2 ↔
        (T ω : ℝ) < jumpTime x (extractMarks x (X ω)) 2 := by
      filter_upwards [hae_good, hT_ge_J1] with ω hω hge1
      let V := extractMarks x (X ω)
      rw [hY_eval hω]
      by_cases hlt2 : (T ω : ℝ) < jumpTime x V 2
      · have hlo1 : jumpTime x V 1 ≤ (T ω : ℝ) := by simpa [jumpTime_one] using hge1
        rw [pathEval_of_jumpTime hlo1 hlt2, currentStart_apply, vertexAt_zero]
        exact iff_of_true rfl hlt2
      · simp only [V, hlt2, iff_false]
        let n := stepIndex x V (T ω : ℝ)
        have hn2 : 2 ≤ n := by
          have hlt := (not_lt.mp hlt2).trans_lt (lt_jumpTime_stepIndex_succ x V (T ω : ℝ))
          by_contra! hltN
          have hmon := (jumpTime_strictMono x V).monotone (show n + 1 ≤ 2 by omega); linarith
        have hlo : jumpTime x V ((n - 1) + 1) ≤ (T ω : ℝ) :=
          (show n = (n - 1) + 1 by omega) ▸ jumpTime_stepIndex_le (NNReal.coe_nonneg (T ω))
        have hhi : (T ω : ℝ) < jumpTime x V ((n - 1) + 2) := by
          rw [show (n - 1) + 2 = n + 1 by omega]; exact lt_jumpTime_stepIndex_succ x V (T ω : ℝ)
        rw [pathEval_of_jumpTime hlo hhi, currentStart_apply]; intro h1
        rw [show n - 1 = (n - 2) + 1 by omega, vertexAt_succ] at h1; exact hω.2.2.2 (n - 2) h1
    let B₂ : Set StateSpace := {y : StateSpace | currentStart y = x.1.2}
    have hB₂_meas : MeasurableSet B₂ :=
      measurableSet_eq_fun measurable_currentStart measurable_const
    by_cases hB₂_pos : 0 < P (Y ⁻¹' B₂)
    · have heq_on : ∀ᵐ ω ∂P, Y ω ∈ B₂ → (T ω : ℝ) = remTime x + elapsedTime (Y ω) := by
        filter_upwards [hae_good, hT_ge_J1, h_start_iff] with ω hω hge1 hiff hyB
        let V := extractMarks x (X ω)
        have hlt2 : (T ω : ℝ) < jumpTime x V 2 := hiff.mp hyB
        have hlo1 : jumpTime x V 1 ≤ (T ω : ℝ) := by simpa [jumpTime_one] using hge1
        rw [hY_eval hω, pathEval_of_jumpTime hlo1 hlt2]
        let e := (vertexAt x V 0, vertexAt x V 1)
        let r := ((T ω : ℝ) - jumpTime x V 1) / edgeLen e
        have he_pos : 0 < edgeLen e := zero_lt_one.trans_le (one_le_edgeLen e)
        have hJ2 : jumpTime x V 2 = jumpTime x V 1 + edgeLen e := jumpTime_succ_succ x V 0
        have hr_mem : r ∈ Set.Ico (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hlo1) he_pos.le,
          by rw [div_lt_one he_pos]; linarith⟩
        rw [elapsedTime_def]
        change (T ω : ℝ) = remTime x + circleRep (r : CircleSpace) * edgeLen e
        rw [circleRep_coe_of_mem_Ico hr_mem]; dsimp only [r]
        rw [div_mul_cancel₀ _ he_pos.ne', jumpTime_one]; ring
      obtain ⟨c₀, hc₀⟩ := ae_eq_const_of_indep_of_eq_on hT_real_meas hY_meas h_indep_real
        hB₂_meas hB₂_pos (measurable_const.add measurable_elapsedTime) heq_on
      exact h_toNNReal hc₀
    · have hB₂_zero : P (Y ⁻¹' B₂) = 0 := le_antisymm (not_lt.mp hB₂_pos) bot_le
      have hT_ge_J2 : ∀ᵐ ω ∂P, jumpTime x (extractMarks x (X ω)) 2 ≤ (T ω : ℝ) := by
        have hnot_B₂ : ∀ᵐ ω ∂P, currentStart (Y ω) ≠ x.1.2 := by
          rw [ae_iff]; simp only [ne_eq, not_not]; exact hB₂_zero
        filter_upwards [h_start_iff, hnot_B₂] with ω hiff hne
        exact not_lt.mp (mt hiff.mpr hne)
      let cpath : Ω → List VertexSpace := fun ω ↦ completedVertexPath x (X ω) (T ω)
      have hcpath_meas : Measurable cpath :=
        (measurable_completedVertexPath x).comp (hX_meas.prodMk hT_meas)
      let W : Ω → ℝ≥0 × List VertexSpace := fun ω ↦ (T ω, cpath ω)
      have hW_meas : Measurable W := hT_meas.prodMk hcpath_meas
      let κ := ProbabilityTheory.condDistrib W Y P
      let ν : Measure CouplingSpace := (P.map Y) ⊗ₘ (κ ×ₖ κ)
      have hPY_prob : IsProbabilityMeasure (P.map Y) := inferInstance
      have hν_prob : IsProbabilityMeasure ν := inferInstance
      let T₁ : CouplingSpace → ℝ≥0 := fun q ↦ q.2.1.1
      let cpath₁ : CouplingSpace → List VertexSpace := fun q ↦ q.2.1.2
      let T₂ : CouplingSpace → ℝ≥0 := fun q ↦ q.2.2.1
      let cpath₂ : CouplingSpace → List VertexSpace := fun q ↦ q.2.2.2
      let D : CouplingSpace → ℝ := fun q ↦ (T₁ q : ℝ) - (T₂ q : ℝ)
      have hT₁_meas : Measurable T₁ := measurable_fst.comp (measurable_fst.comp measurable_snd)
      have hcpath₁_meas : Measurable cpath₁ :=
        measurable_snd.comp (measurable_fst.comp measurable_snd)
      have hT₂_meas : Measurable T₂ := measurable_fst.comp (measurable_snd.comp measurable_snd)
      have hcpath₂_meas : Measurable cpath₂ :=
        measurable_snd.comp (measurable_snd.comp measurable_snd)
      have hD_meas : Measurable D :=
        (NNReal.continuous_coe.measurable.comp hT₁_meas).sub
          (NNReal.continuous_coe.measurable.comp hT₂_meas)
      have hκ_fst : κ.map Prod.fst =ᵐ[P.map Y]
          ProbabilityTheory.Kernel.const StateSpace (P.map T) := by
        have hcd_T : ProbabilityTheory.condDistrib T Y P =ᵐ[P.map Y]
            ProbabilityTheory.Kernel.const StateSpace (P.map T) := by
          refine ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
            hY_meas hT_meas ?_
          rw [Measure.compProd_const,
            (h_indep.symm).map_prod_eq_prod_map_map hY_meas.aemeasurable hT_meas.aemeasurable]
        have hcomp : ProbabilityTheory.condDistrib T Y P =ᵐ[P.map Y] κ.map Prod.fst :=
          ProbabilityTheory.condDistrib_comp hY_meas.aemeasurable hW_meas.aemeasurable
            measurable_fst
        filter_upwards [hcd_T, hcomp] with y h1 h2 using h2.symm.trans h1
      have hker_T : (κ ×ₖ κ).map (Prod.map Prod.fst Prod.fst) =ᵐ[P.map Y]
          ProbabilityTheory.Kernel.const StateSpace ((P.map T).prod (P.map T)) := by
        filter_upwards [hκ_fst] with y hy
        rw [ProbabilityTheory.Kernel.map_apply _ (measurable_fst.prodMap measurable_fst),
          ProbabilityTheory.Kernel.prod_apply,
          ← Measure.map_prod_map (κ y) (κ y) measurable_fst measurable_fst,
          ProbabilityTheory.Kernel.const_apply]
        have hy1 : (κ y).map Prod.fst = P.map T := by
          simpa [ProbabilityTheory.Kernel.map_apply _ measurable_fst,
            ProbabilityTheory.Kernel.const_apply] using hy
        rw [hy1]
      let μ_D : Measure ℝ := ((P.map T).prod (P.map T)).map
        (fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ) - (p.2 : ℝ))
      have hsub_meas : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ) - (p.2 : ℝ)) :=
        (NNReal.continuous_coe.measurable.comp measurable_fst).sub
          (NNReal.continuous_coe.measurable.comp measurable_snd)
      have hsub2_meas :
          Measurable (fun p : (ℝ≥0 × List VertexSpace) × (ℝ≥0 × List VertexSpace) ↦
            (p.1.1 : ℝ) - (p.2.1 : ℝ)) :=
        hsub_meas.comp (measurable_fst.prodMap measurable_fst)
      have hD_indep : ProbabilityTheory.IndepFun D Prod.fst ν := by
        refine (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
          hD_meas.aemeasurable measurable_fst.aemeasurable).mpr ?_
        have hker_D :
            (κ ×ₖ κ).map (fun p : (ℝ≥0 × List VertexSpace) × (ℝ≥0 × List VertexSpace) ↦
              (p.1.1 : ℝ) - (p.2.1 : ℝ)) =ᵐ[P.map Y]
            ProbabilityTheory.Kernel.const StateSpace μ_D := by
          filter_upwards [hker_T] with y hy
          rw [ProbabilityTheory.Kernel.map_apply _ hsub2_meas,
            show (fun p : (ℝ≥0 × List VertexSpace) × (ℝ≥0 × List VertexSpace) ↦
              (p.1.1 : ℝ) - (p.2.1 : ℝ)) =
              (fun q : ℝ≥0 × ℝ≥0 ↦ (q.1 : ℝ) - (q.2 : ℝ)) ∘ Prod.map Prod.fst Prod.fst from rfl,
            ← Measure.map_map hsub_meas (measurable_fst.prodMap measurable_fst),
            ← ProbabilityTheory.Kernel.map_apply _ (measurable_fst.prodMap measurable_fst), hy,
            ProbabilityTheory.Kernel.const_apply, ProbabilityTheory.Kernel.const_apply]
        have hmap_pair : ν.map (fun q ↦ (q.1, D q)) = (P.map Y).prod μ_D := by
          have hfn : (fun q : CouplingSpace ↦ (q.1, D q)) =
              Prod.map id (fun p ↦ (p.1.1 : ℝ) - (p.2.1 : ℝ)) := rfl
          rw [hfn, ← Measure.compProd_map hsub2_meas,
            Measure.compProd_congr hker_D, Measure.compProd_const]
        have hmap_fst : ν.map Prod.fst = P.map Y := by
          have h1 := congrArg (Measure.map Prod.fst) hmap_pair
          rwa [Measure.map_map measurable_fst (measurable_fst.prodMk hD_meas),
            Measure.map_fst_prod, measure_univ, one_smul] at h1
        have hmap_D : ν.map D = μ_D := by
          have h1 := congrArg (Measure.map Prod.snd) hmap_pair
          rwa [Measure.map_map measurable_snd (measurable_fst.prodMk hD_meas),
            Measure.map_snd_prod, measure_univ, one_smul] at h1
        have hswap : ν.map (fun q ↦ (D q, q.1)) =
            (ν.map (fun q ↦ (q.1, D q))).map Prod.swap := by
          rw [Measure.map_map measurable_swap (measurable_fst.prodMk hD_meas)]; rfl
        rw [hmap_fst, hmap_D, hswap, hmap_pair, Measure.prod_swap]
      have hcD_indep : ProbabilityTheory.IndepFun (fun q ↦ algebraicDecoder (D q)) Prod.fst ν :=
        hD_indep.comp measurable_algebraicDecoder measurable_id
      let U : Ω → List VertexSpace := fun ω ↦ (cpath ω).tail
      have hU_meas : Measurable U := measurable_list_tail.comp hcpath_meas
      let tailSnd : ℝ≥0 × List VertexSpace → List VertexSpace := List.tail ∘ Prod.snd
      have htailSnd_m : Measurable tailSnd := measurable_list_tail.comp measurable_snd
      have hlaw_tails : ν.map (fun q ↦ (q.1, ((cpath₁ q).tail, (cpath₂ q).tail))) =
          (P.map Y) ⊗ₘ
            (ProbabilityTheory.condDistrib U Y P ×ₖ ProbabilityTheory.condDistrib U Y P) := by
        have hcd_U : ProbabilityTheory.condDistrib U Y P =ᵐ[P.map Y] κ.map tailSnd :=
          ProbabilityTheory.condDistrib_comp hY_meas.aemeasurable hW_meas.aemeasurable htailSnd_m
        have hker_U : (κ ×ₖ κ).map (Prod.map tailSnd tailSnd) =ᵐ[P.map Y]
            (ProbabilityTheory.condDistrib U Y P ×ₖ ProbabilityTheory.condDistrib U Y P) := by
          filter_upwards [hcd_U] with y hy
          rw [ProbabilityTheory.Kernel.map_apply _ (htailSnd_m.prodMap htailSnd_m),
            ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.prod_apply,
            ← Measure.map_prod_map (κ y) (κ y) htailSnd_m htailSnd_m]
          have hy' : (κ y).map tailSnd = ProbabilityTheory.condDistrib U Y P y := by
            simpa [ProbabilityTheory.Kernel.map_apply _ htailSnd_m] using hy.symm
          rw [hy']
        have hfn : (fun q : CouplingSpace ↦ (q.1, ((cpath₁ q).tail, (cpath₂ q).tail))) =
            Prod.map id (Prod.map tailSnd tailSnd) := rfl
        rw [hfn, ← Measure.compProd_map (htailSnd_m.prodMap htailSnd_m),
          Measure.compProd_congr hker_U]
      have hmap_marks : P.map (extractMarks x ∘ X) = markProdMeasure := by
        have hcm : Measurable (constructPath x) :=
          measurable_constructPath.comp measurable_prodMk_left
        rw [← Measure.map_map (measurable_extractMarks x) hX_meas, hX_law, pathLaw_eq_map x,
          Measure.map_map (measurable_extractMarks x) hcm,
          show (extractMarks x ∘ constructPath x) = id by
            ext V i; simp [extractMarks, pathStepData_constructPath], Measure.map_id]
      have hnoatom_U : ∀ v : VertexSpace, P {ω | v ∈ U ω} = 0 := fun v ↦ by
        have hsub : {ω : Ω | v ∈ U ω} ⊆
            {ω : Ω | X ω ∉ goodPathSet x} ∪ {ω : Ω | ∃ k : ℕ, extractMarks x (X ω) k = v} := by
          intro ω hv
          by_cases hω : X ω ∈ goodPathSet x
          · refine Or.inr ?_
            have hv' : v ∈ (completedVertexPath x (constructPath x (extractMarks x (X ω)))
                (T ω)).tail := by
              change v ∈ (completedVertexPath x (X ω) (T ω)).tail at hv
              rwa [constructPath_extractMarks_eq_of_mem hω]
            have hlen : 0 < stepIndex x (extractMarks x (X ω)) (T ω : ℝ) := by
              by_contra! h0
              rw [completedVertexPath_constructPath, Nat.le_zero.mp h0] at hv'
              exact List.not_mem_nil hv'
            rw [completedVertexPath_constructPath] at hv'
            obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero hlen.ne'
            rw [hN', List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map] at hv'
            obtain ⟨k, _, hk⟩ := List.mem_map.mp hv'
            exact ⟨k, (vertexAt_succ _ _ _).symm.trans hk⟩
          · exact Or.inl hω
        refine measure_mono_null hsub (measure_union_null (ae_iff.mp hae_good) ?_)
        rw [show {ω : Ω | ∃ k : ℕ, extractMarks x (X ω) k = v} =
            ⋃ k : ℕ, {ω : Ω | extractMarks x (X ω) k = v} by ext; simp]
        refine measure_iUnion_null fun k ↦ ?_
        have hcomp_m : Measurable (fun ω : Ω ↦ extractMarks x (X ω) k) :=
          (measurable_pi_apply k).comp ((measurable_extractMarks x).comp hX_meas)
        have hmap_k : P.map (fun ω : Ω ↦ extractMarks x (X ω) k) = vertexMeasure := by
          have h2 := congrArg (Measure.map (fun W : ℕ → VertexSpace ↦ W k)) hmap_marks
          rw [Measure.map_map (measurable_pi_apply k)
            ((measurable_extractMarks x).comp hX_meas)] at h2
          exact h2.trans (markProdMeasure_map_apply k)
        rw [show {ω : Ω | extractMarks x (X ω) k = v} =
            (fun ω : Ω ↦ extractMarks x (X ω) k) ⁻¹' {v} from rfl,
          ← Measure.map_apply hcomp_m (measurableSet_singleton v), hmap_k]
        exact noAtoms_vertexMeasure.measure_singleton v
      have hcoll := conditional_collision_vertexSpace hY_meas hU_meas measurable_fst
        (measurable_list_tail.comp hcpath₁_meas) (measurable_list_tail.comp hcpath₂_meas)
        (measurable_algebraicDecoder.comp hD_meas) hlaw_tails hcD_indep hnoatom_U
      have hae_P_good : ∀ᵐ ω ∂P, (Y ω, (T ω, cpath ω)) ∈ goodCompletedTuple x := by
        filter_upwards [hae_good, hT_ge_J2] with ω hω hge2
        have hXω := constructPath_extractMarks_eq_of_mem hω
        have hprops := completedVertexPath_props (t := T ω) hω.2.1 hω.2.2.2 hge2
        change IsSimplePath (cpath ω) ∧ (cpath ω)[0]? = some x.1.2 ∧
          (cpath ω).getLast? = some (Y ω).1.1 ∧
          pathLength (cpath ω) + remTime x + elapsedTime (Y ω) = (T ω : ℝ)
        dsimp only [cpath, Y]; rw [← hXω]
        exact ⟨hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1⟩
      have h_copy : ∀ (proj : (ℝ≥0 × List VertexSpace) × (ℝ≥0 × List VertexSpace) →
            ℝ≥0 × List VertexSpace), Measurable proj →
          ν.map (Prod.map id proj) = P.map (fun ω ↦ (Y ω, W ω)) →
          ∀ᵐ q ∂ν, (q.1, proj q.2) ∈ goodCompletedTuple x := fun proj hm hproj ↦ by
        refine (ae_map_iff (measurable_fst.prodMk (hm.comp measurable_snd)).aemeasurable
          (measurableSet_goodCompletedTuple x)).mp ?_
        change ∀ᵐ r ∂(ν.map (Prod.map id proj)), r ∈ goodCompletedTuple x
        rw [hproj]
        exact (ae_map_iff (hY_meas.prodMk hW_meas).aemeasurable
          (measurableSet_goodCompletedTuple x)).mpr hae_P_good
      have hae_copy1 : ∀ᵐ q ∂ν, (q.1, (T₁ q, cpath₁ q)) ∈ goodCompletedTuple x :=
        h_copy Prod.fst measurable_fst (by
          rw [← Measure.compProd_map measurable_fst, ← ProbabilityTheory.Kernel.fst_eq,
            ProbabilityTheory.Kernel.fst_prod,
            ProbabilityTheory.compProd_map_condDistrib hY_meas.aemeasurable hW_meas.aemeasurable])
      have hae_copy2 : ∀ᵐ q ∂ν, (q.1, (T₂ q, cpath₂ q)) ∈ goodCompletedTuple x :=
        h_copy Prod.snd measurable_snd (by
          rw [← Measure.compProd_map measurable_snd, ← ProbabilityTheory.Kernel.snd_eq,
            ProbabilityTheory.Kernel.snd_prod,
            ProbabilityTheory.compProd_map_condDistrib hY_meas.aemeasurable hW_meas.aemeasurable])
      have hD_zero : ν {q | D q ≠ 0} = 0 := by
        have hsub : {q | D q ≠ 0} ⊆
            {q | (q.1, (T₁ q, cpath₁ q)) ∉ goodCompletedTuple x} ∪
              ({q | (q.1, (T₂ q, cpath₂ q)) ∉ goodCompletedTuple x} ∪
                {q | algebraicDecoder (D q) ∈ (cpath₁ q).tail ∧
                  algebraicDecoder (D q) ∈ (cpath₂ q).tail}) := by
          intro q hDq
          by_cases hg1 : (q.1, (T₁ q, cpath₁ q)) ∈ goodCompletedTuple x
          · by_cases hg2 : (q.1, (T₂ q, cpath₂ q)) ∈ goodCompletedTuple x
            · refine Or.inr (Or.inr ?_)
              have hD_eq : D q = pathLength (cpath₁ q) - pathLength (cpath₂ q) := by
                dsimp [D]; linarith [hg1.2.2.2, hg2.2.2.2]
              have hspec := algebraicDecoder_spec hg1.1 hg2.1
                (hg1.2.1.trans hg2.2.1.symm) (hg1.2.2.1.trans hg2.2.2.1.symm) (hD_eq ▸ hDq)
              change algebraicDecoder (D q) ∈ (cpath₁ q).tail ∧
                algebraicDecoder (D q) ∈ (cpath₂ q).tail
              rw [hD_eq]; exact hspec
            · exact Or.inr (Or.inl hg2)
          · exact Or.inl hg1
        exact measure_mono_null hsub
          (measure_union_null (ae_iff.mp hae_copy1)
            (measure_union_null (ae_iff.mp hae_copy2) hcoll))
      have hT12_eq : ∀ᵐ q ∂ν, T₁ q = T₂ q := by
        filter_upwards [show ∀ᵐ q ∂ν, D q = 0 from ae_iff.mpr hD_zero] with q hq
        exact NNReal.coe_injective (sub_eq_zero.mp hq)
      have hprod_diag : ((P.map T).prod (P.map T)) {p : ℝ≥0 × ℝ≥0 | p.1 ≠ p.2} = 0 := by
        have hmap_T12 : ν.map (fun q ↦ (T₁ q, T₂ q)) = (P.map T).prod (P.map T) := by
          have hfn : (fun q : CouplingSpace ↦ (T₁ q, T₂ q)) =
              (Prod.map Prod.fst Prod.fst) ∘ Prod.snd := rfl
          rw [hfn, ← Measure.map_map (measurable_fst.prodMap measurable_fst) measurable_snd]
          change ((ν.snd).map (Prod.map Prod.fst Prod.fst)) = (P.map T).prod (P.map T)
          rw [Measure.snd_compProd, Measure.map_comp _ _ (measurable_fst.prodMap measurable_fst),
            Measure.comp_congr hker_T, Measure.const_comp, measure_univ, one_smul]
        rw [show {p : ℝ≥0 × ℝ≥0 | p.1 ≠ p.2} = {p : ℝ≥0 × ℝ≥0 | p.1 = p.2}ᶜ from rfl,
          ← hmap_T12, Measure.map_apply (hT₁_meas.prodMk hT₂_meas)
            (measurableSet_eq_fun measurable_fst measurable_snd).compl]
        exact ae_iff.mp hT12_eq
      have hPT_prob : IsProbabilityMeasure (P.map T) := inferInstance
      obtain ⟨c, hc⟩ := ae_eq_const_of_prod_diag_zero hprod_diag
      refine ⟨c, ?_⟩
      rw [ae_iff, show {ω : Ω | T ω ≠ c} = T ⁻¹' ({c}ᶜ) by ext; simp,
        ← Measure.map_apply hT_meas (measurableSet_singleton c).compl]
      exact hc
  · have hT_lt_J1 : ∀ᵐ ω ∂P, (T ω : ℝ) < remTime x := by
      rw [ae_iff, show {ω : Ω | ¬ (T ω : ℝ) < remTime x} =
          ((fun ω : Ω ↦ (T ω : ℝ)) ⁻¹' E_T)ᶜ by ext; simp [E_T],
        prob_compl_eq_zero_iff (hT_real_meas hET_meas)]
      exact hp1
    have heq_on : ∀ᵐ ω ∂P,
        Y ω ∈ Set.univ → (T ω : ℝ) = elapsedTime (Y ω) - elapsedTime x := by
      filter_upwards [hae_good, hT_lt_J1] with ω hω hlt _
      rw [hY_eval hω, pathEval_of_lt_remTime hlt]
      let r := circleRep x.2 + (T ω : ℝ) / edgeLen x.1
      have he_pos : 0 < edgeLen x.1 := zero_lt_one.trans_le (one_le_edgeLen x.1)
      have hr_mem : r ∈ Set.Ico (0 : ℝ) 1 := ⟨add_nonneg (zero_le_circleRep x.2)
        (div_nonneg (NNReal.coe_nonneg (T ω)) he_pos.le), by
        have hdiv : (T ω : ℝ) / edgeLen x.1 < 1 - circleRep x.2 := by
          rw [div_lt_iff₀ he_pos]; simpa [remTime_def] using hlt
        linarith⟩
      rw [elapsedTime_def]
      change (T ω : ℝ) = circleRep (r : CircleSpace) * edgeLen x.1 - elapsedTime x
      rw [circleRep_coe_of_mem_Ico hr_mem, elapsedTime_def]; dsimp only [r]
      rw [add_mul, div_mul_cancel₀ _ he_pos.ne']; ring
    obtain ⟨c₀, hc₀⟩ := ae_eq_const_of_indep_of_eq_on hT_real_meas hY_meas h_indep_real
      MeasurableSet.univ (by simp) (measurable_elapsedTime.sub measurable_const) heq_on
    exact h_toNNReal hc₀

end Papers.arxiv_2608_15344
