module

public import Papers.arxiv_2608_15344.HarrisRecurrence
public import Papers.arxiv_2608_15344.PathExtraction
public import Papers.arxiv_2608_15344.PathStrongMarkov
public import Papers.arxiv_2608_15344.StrongMarkov

import Papers.arxiv_2608_15344.TimeRigidity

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
# Distinct Marginals, Failure of Wide-Sense Regeneration, and Main Theorem

Building on `time_rigidity` (Proposition 2) imported from
`TimeRigidity`, this module formalizes Corollary 1, the initial-state
condition for `pathLaw`, the failure of wide-sense regeneration, and Theorem 1
(`\label{thm_main}`, main theorem) of Yanlin Qu and Peter Glynn, *A Harris recurrent
continuous-time Markov process without wide-sense regenerative structure* (`arXiv:2608.15344`),
under standard Lean axioms.

## Main declarations

- **Distinctness of one-dimensional marginals (Section 4, Corollary 1)**: `marginal_law_ne`.
- **Initial state and failure of wide-sense regeneration (Section 4 & Section 1, Theorem 1)**:
  `ae_eval_zero_pathLaw`, `not_isWideSenseRegenerative`.
- **Main Theorem (Section 1, Theorem 1)**:
  `stateSpace_harrisRecurrent_strongMarkov_not_wideSenseRegenerative`,
  `exists_harrisRecurrent_not_wideSenseRegenerative`.

## Source correspondence

- Specification file: `aap-template.tex`
  - `\label{cor_neq}` (Section 4, Corollary 1): `marginal_law_ne` (via `time_rigidity` from
    `TimeRigidity`).
  - `\label{thm_main}` (Section 1, Theorem 1): `ae_eval_zero_pathLaw`,
    `not_isWideSenseRegenerative`,
    `stateSpace_harrisRecurrent_strongMarkov_not_wideSenseRegenerative`,
    `exists_harrisRecurrent_not_wideSenseRegenerative`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15344

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

attribute [local instance] instMetricSpaceStateSpace

/-! ### Corollary 1, Failure of Wide-Sense Regeneration, and Theorem 1 -/

private lemma eq_of_ae_eq_of_pos_prob {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → β} {c d : β} (hc : ∀ᵐ a ∂μ, f a = c) {E : Set α} (hE_pos : 0 < μ E)
    (hd : ∀ a ∈ E, f a = d) : c = d := by
  have hne : ({a : α | f a = c} ∩ E).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hle : μ E ≤ μ {a : α | f a ≠ c} := measure_mono fun a ha hfac ↦ by
      have hmem : a ∈ {a | f a = c} ∩ E := ⟨hfac, ha⟩
      rw [hempty] at hmem; exact hmem
    have hzero : μ {a : α | f a ≠ c} = 0 := ae_iff.mp hc
    exact (hzero ▸ hle).not_gt hE_pos
  obtain ⟨a, hac, haE⟩ := hne
  exact hac.symm.trans (hd a haE)

/-- **Corollary 1**: for every initial state $x \in \mathcal{S}$ and every
$0 \le s < t$, the marginal distributions $P_x(X(s) \in \cdot)$ and $P_x(X(t) \in \cdot)$ are
distinct. -/
theorem marginal_law_ne (x : StateSpace) {s t : ℝ≥0} (hst : s < t) :
    (pathLaw x).map (fun ω ↦ ω s) ≠ (pathLaw x).map (fun ω ↦ ω t) := by
  intro h_eq
  let μ₀ : Measure StateSpace := (pathLaw x).map (fun ω ↦ ω s)
  let P : Measure (SkorokhodState × Bool) := (pathLaw x).prod fairBoolMeasure
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let X : SkorokhodState × Bool → SkorokhodState := Prod.fst
  let T : SkorokhodState × Bool → ℝ≥0 := fun p ↦ if p.2 then t else s
  have hT_meas : Measurable T :=
    Measurable.ite (measurable_snd (measurableSet_singleton true))
      measurable_const measurable_const
  have hY_meas : Measurable (fun p : SkorokhodState × Bool ↦ X p (T p)) :=
    measurable_skorokhod_eval_prod.comp (measurable_fst.prodMk hT_meas)
  have hjoint : P.map (fun p ↦ (T p, X p (T p))) = (P.map T).prod μ₀ := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply (hT_meas.prodMk hY_meas) hA]
    have hlhs : ((pathLaw x).prod fairBoolMeasure) ((fun p ↦ (T p, X p (T p))) ⁻¹' A) =
        ∫⁻ b : Bool, ∫⁻ ω : SkorokhodState,
          A.indicator 1 (T (ω, b), X (ω, b) (T (ω, b))) ∂pathLaw x ∂fairBoolMeasure := by
      rw [← lintegral_indicator_one ((hT_meas.prodMk hY_meas) hA)]
      exact lintegral_prod_symm _
        ((measurable_const.indicator ((hT_meas.prodMk hY_meas) hA)).aemeasurable)
    have hfair : ∀ f : Bool → ℝ≥0∞, (∫⁻ b : Bool, f b ∂fairBoolMeasure) =
        (1 / 2 : ℝ≥0∞) * f false + (1 / 2 : ℝ≥0∞) * f true :=
      fun f ↦ by simp [fairBoolMeasure_def, lintegral_add_measure, lintegral_smul_measure]
    have hfalse : (∫⁻ ω : SkorokhodState,
        A.indicator (1 : ℝ≥0 × StateSpace → ℝ≥0∞)
          (T (ω, false), X (ω, false) (T (ω, false))) ∂pathLaw x) =
        μ₀ (Prod.mk s ⁻¹' A) := by
      dsimp [μ₀, T, X]
      have hpre : MeasurableSet (Prod.mk s ⁻¹' A) :=
        measurableSet_preimage (measurable_const.prodMk measurable_id) hA
      have hset : (fun ω : SkorokhodState ↦
          A.indicator (1 : ℝ≥0 × StateSpace → ℝ≥0∞) (s, ω s)) =
          ((fun ω : SkorokhodState ↦ ω s) ⁻¹' (Prod.mk s ⁻¹' A)).indicator
            (1 : SkorokhodState → ℝ≥0∞) := rfl
      rw [hset, lintegral_indicator_one (hpre.preimage (measurable_skorokhod_eval s)),
        Measure.map_apply (measurable_skorokhod_eval s) hpre]
    have htrue : (∫⁻ ω : SkorokhodState,
        A.indicator (1 : ℝ≥0 × StateSpace → ℝ≥0∞) (T (ω, true), X (ω, true) (T (ω, true)))
        ∂pathLaw x) = μ₀ (Prod.mk t ⁻¹' A) := by
      have h_eq' : μ₀ = (pathLaw x).map (fun ω ↦ ω t) := h_eq
      rw [h_eq']; dsimp [T, X]
      have hpre : MeasurableSet (Prod.mk t ⁻¹' A) :=
        measurableSet_preimage (measurable_const.prodMk measurable_id) hA
      have hset : (fun ω : SkorokhodState ↦
          A.indicator (1 : ℝ≥0 × StateSpace → ℝ≥0∞) (t, ω t)) =
          ((fun ω : SkorokhodState ↦ ω t) ⁻¹' (Prod.mk t ⁻¹' A)).indicator
            (1 : SkorokhodState → ℝ≥0∞) := rfl
      rw [hset, lintegral_indicator_one (hpre.preimage (measurable_skorokhod_eval t)),
        Measure.map_apply (measurable_skorokhod_eval t) hpre]
    rw [hlhs, hfair, hfalse, htrue, Measure.prod_apply hA]
    have hmapT : P.map T = fairBoolMeasure.map (fun b : Bool ↦ if b then t else s) := by
      have hfn : T = (fun b : Bool ↦ if b then t else s) ∘ Prod.snd := rfl
      rw [hfn, ← Measure.map_map (Measurable.ite (measurableSet_singleton true)
          measurable_const measurable_const) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]
    rw [hmapT, lintegral_map (measurable_measure_prodMk_left hA)
      (Measurable.ite (measurableSet_singleton true) measurable_const measurable_const), hfair]
    simp
  have hY_law : P.map (fun p ↦ X p (T p)) = μ₀ := by
    have h1 := congrArg (Measure.map Prod.snd) hjoint
    rw [Measure.map_map measurable_snd (hT_meas.prodMk hY_meas), Measure.map_snd_prod,
      measure_univ, one_smul] at h1
    exact h1
  have h_indep : ProbabilityTheory.IndepFun T (fun p ↦ X p (T p)) P := by
    refine (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hT_meas.aemeasurable hY_meas.aemeasurable).mpr ?_
    rw [hjoint, hY_law]
  have hX_law : P.map Prod.fst = pathLaw x := by
    dsimp only [P]; rw [Measure.map_fst_prod, measure_univ, one_smul]
  obtain ⟨c, hc⟩ := time_rigidity x P measurable_fst hX_law hT_meas h_indep
  have hc_s : c = s := eq_of_ae_eq_of_pos_prob hc
    (show 0 < P {p : SkorokhodState × Bool | p.2 = false} by
      rw [show {p : SkorokhodState × Bool | p.2 = false} = Set.univ ×ˢ {false} by ext; simp,
        Measure.prod_prod]; simp)
    (fun p hp ↦ by have hpf : p.2 = false := hp; simp [T, hpf])
  have hc_t : c = t := eq_of_ae_eq_of_pos_prob hc
    (show 0 < P {p : SkorokhodState × Bool | p.2 = true} by
      rw [show {p : SkorokhodState × Bool | p.2 = true} = Set.univ ×ˢ {true} by ext; simp,
        Measure.prod_prod]; simp)
    (fun p hp ↦ by have hpt : p.2 = true := hp; simp [T, hpt])
  exact hst.ne (hc_s.symm.trans hc_t)

/-- For every initial state $x \in \mathcal{S}$, the counterexample process under $P_x$ is not
wide-sense regenerative. -/
theorem not_isWideSenseRegenerative (x : StateSpace) :
    ¬ IsWideSenseRegenerative (pathLaw x) := by
  intro hreg
  rw [isWideSenseRegenerative_def] at hreg
  rcases hreg with ⟨Ω, _, P, _, X, hX, R, hX_law, hR_mono, hR_st, hR_indep, hR_ident⟩
  have hR_sh_meas : ∀ n : ℕ, Measurable (fun ω ↦ shiftSkorokhod (R n ω) (X ω)) := fun n ↦
    measurable_shiftSkorokhod.comp ((hR_st n).measurable.prodMk hX)
  have hconst : ∀ n : ℕ, ∃ c : ℝ≥0, ∀ᵐ ω ∂P, R n ω = c := fun n ↦ by
    have h0 : ProbabilityTheory.IndepFun
        ((fun η : SkorokhodState ↦ η 0) ∘ fun ω ↦ shiftSkorokhod (R n ω) (X ω)) (R n) P :=
      (hR_indep n).comp (measurable_skorokhod_eval 0) measurable_id
    have h0' : ProbabilityTheory.IndepFun (fun ω ↦ X ω (R n ω)) (R n) P :=
      h0.congr (Filter.Eventually.of_forall fun ω ↦ by simp)
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact time_rigidity x P hX hX_law (hR_st n).measurable h0'.symm
  choose c hc using hconst
  have hc01 : c 0 < c 1 := by
    have hae : ∀ᵐ ω ∂P, c 0 < c 1 := by
      filter_upwards [hc 0, hc 1] with ω h0 h1
      rw [← h0, ← h1]; exact hR_mono ω zero_lt_one
    have hneBot : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
    exact hae.exists.choose_spec
  have hmap_n : ∀ n : ℕ,
      (Measure.map (fun ω ↦ shiftSkorokhod (R n ω) (X ω)) P).map
          (fun η : SkorokhodState ↦ η 0) =
        (pathLaw x).map (fun η ↦ η (c n)) := by
    intro n
    rw [Measure.map_map (measurable_skorokhod_eval 0) (hR_sh_meas n)]
    have hcomp : ((fun η : SkorokhodState ↦ η 0) ∘ fun ω ↦ shiftSkorokhod (R n ω) (X ω)) =
        fun ω ↦ (shiftSkorokhod (R n ω) (X ω)) 0 := rfl
    have hae_eval : (fun ω ↦ (shiftSkorokhod (R n ω) (X ω)) 0) =ᵐ[P] fun ω ↦ X ω (c n) := by
      filter_upwards [hc n] with ω hn; simp [hn]
    rw [hcomp, Measure.map_congr hae_eval,
      show (fun ω ↦ X ω (c n)) = (fun η : SkorokhodState ↦ η (c n)) ∘ X from rfl,
      ← Measure.map_map (measurable_skorokhod_eval (c n)) hX, hX_law]
  have hsame01 : (pathLaw x).map (fun η ↦ η (c 1)) = (pathLaw x).map (fun η ↦ η (c 0)) := by
    rw [← hmap_n 1, ← hmap_n 0, hR_ident 1]
  exact marginal_law_ne x hc01 hsame01.symm

/-- For every initial state $x \in \mathcal{S}$, sample paths under `pathLaw x` start at $x$
almost surely. -/
theorem ae_eval_zero_pathLaw (x : StateSpace) : ∀ᵐ ω ∂pathLaw x, ω 0 = x := by
  have hmeas : Measurable (constructPath x) :=
    measurable_constructPath.comp measurable_prodMk_left
  rw [pathLaw_eq_map x, ae_map_iff hmeas.aemeasurable
    (measurableSet_eq_fun (measurable_skorokhod_eval 0) measurable_const)]
  exact Filter.Eventually.of_forall fun V ↦ by
    rw [constructPath_apply]
    exact pathEval_zero x V

/-- Concrete realization of **Theorem 1** on `StateSpace` with Markov kernel
`pathKernel` and path laws `pathLaw`: `StateSpace` is a compact separable metric space,
`pathLaw x` starts at `x` almost surely, `pathLaw` is Harris recurrent and satisfies
`IsStrongMarkov` as well as the strong Markov property under `rightContFiltration` and
`augmentedNatFiltration`, and `pathLaw x` fails to be wide-sense regenerative for every `x`. -/
theorem stateSpace_harrisRecurrent_strongMarkov_not_wideSenseRegenerative :
    CompactSpace StateSpace ∧
      SecondCountableTopology StateSpace ∧
      (∀ x : StateSpace, ∀ᵐ ω ∂pathLaw x, ω 0 = x) ∧
      IsHarrisRecurrent pathLaw ∧
      IsStrongMarkov pathLaw ∧
      (∀ (x : StateSpace) (τ : MarkSpace → ℝ≥0),
        (hτ : IsStoppingTime (rightContFiltration x) (fun V ↦ (τ V : WithTop ℝ≥0))) →
        ∀ (F : SkorokhodState → ℝ), Measurable F → (∃ C : ℝ, ∀ ω, |F ω| ≤ C) →
          (markProdMeasure.completion)[
            fun V : NullMeasurableSpace MarkSpace markProdMeasure ↦
              F (constructPath (constructPath x V (τ V))
                (tailVertices (stoppedJumpCount x τ) V)) |
            hτ.measurableSpace] =ᵐ[markProdMeasure]
            fun V ↦ ∫ ω, F ω ∂pathLaw (constructPath x V (τ V))) ∧
      (∀ (x : StateSpace) (τ : MarkSpace → ℝ≥0),
        (hτ : IsStoppingTime (augmentedNatFiltration x) (fun V ↦ (τ V : WithTop ℝ≥0))) →
        ∀ (F : SkorokhodState → ℝ), Measurable F → (∃ C : ℝ, ∀ ω, |F ω| ≤ C) →
          (markProdMeasure.completion)[
            fun V : NullMeasurableSpace MarkSpace markProdMeasure ↦
              F (constructPath (constructPath x V (τ V))
                (tailVertices (stoppedJumpCount x τ) V)) |
            hτ.measurableSpace] =ᵐ[markProdMeasure]
            fun V ↦ ∫ ω, F ω ∂pathLaw (constructPath x V (τ V))) ∧
      (∀ x : StateSpace, ¬ IsWideSenseRegenerative (pathLaw x)) :=
  ⟨inferInstance, inferInstance, ae_eval_zero_pathLaw, harrisRecurrent_counterexample,
    isStrongMarkov_pathLaw,
    fun x _ hτ _ hF hC ↦ strongMarkov_rightContFiltration x hτ hF hC,
    fun x _ hτ _ hF hC ↦ strongMarkov_augmentedNatFiltration x hτ hF hC,
    not_isWideSenseRegenerative⟩

/-- **Theorem 1**: there exist a compact separable metric space
$\mathcal{S}$ and a time-homogeneous strong Markov process on $\mathcal{S}$ with càdlàg
sample paths that is Harris recurrent yet fails to be wide-sense regenerative from every initial
state $x \in \mathcal{S}$. -/
theorem exists_harrisRecurrent_not_wideSenseRegenerative :
    ∃ (S : Type) (_ : MetricSpace S) (_ : CompactSpace S) (_ : SecondCountableTopology S)
      (_ : MeasurableSpace S) (_ : BorelSpace S)
      (P : S → Measure (ProbabilityTheory.SkorokhodSpace S)),
      (∀ x : S, IsProbabilityMeasure (P x)) ∧
      (∀ x : S, ∀ᵐ ω ∂P x, ω 0 = x) ∧
      (∀ A : Set (ProbabilityTheory.SkorokhodSpace S),
        MeasurableSet A → Measurable (fun x : S ↦ P x A)) ∧
      IsStrongMarkov P ∧
      IsHarrisRecurrent P ∧
      (∀ x : S, ¬ IsWideSenseRegenerative (P x)) :=
  ⟨StateSpace, instMetricSpaceStateSpace, inferInstance, inferInstance, inferInstance,
    inferInstance, pathLaw, inferInstance, ae_eval_zero_pathLaw,
    fun _ hA ↦ by simp_rw [pathLaw_def]; exact pathKernel.measurable_coe hA,
    isStrongMarkov_pathLaw, harrisRecurrent_counterexample, not_isWideSenseRegenerative⟩

end Papers.arxiv_2608_15344
