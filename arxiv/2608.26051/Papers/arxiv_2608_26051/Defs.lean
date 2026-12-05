module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bradley Sturt, "The Value of Human
   Expertise", arXiv:2608.26051, https://arxiv.org/abs/2608.26051. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Core Definitions, Topological Semicontinuity, and Compactness Preliminaries

Foundational definitions, order-theoretic bounds, compact finite-intersection lemmas, and
semicontinuity, compactness, and attainment results for the robust optimization framework with
nominal-value constraints (Sturt, *The Value of Human Expertise*, `arXiv:2608.26051`).

## Main declarations

* **Compact finite-intersection properties (Appendix A)**:
  * `Papers.arxiv_2608_26051.compact_iInter_eq_empty_imp_exists_finset`
  * `Papers.arxiv_2608_26051.compact_iInter_subtype_eq_empty_imp_exists_finset`
  * `Papers.arxiv_2608_26051.compact_biInter_subtype_eq_empty_imp_exists_finset`
* **Core optimization values and reduced uncertainty sets (§2.1–§2.5)**:
  * `Papers.arxiv_2608_26051.nominalOpt`, `Papers.arxiv_2608_26051.nominalOpt_def`
  * `Papers.arxiv_2608_26051.reducedUncertaintySet`,
    `Papers.arxiv_2608_26051.reducedUncertaintySet_def`,
    `Papers.arxiv_2608_26051.mem_reducedUncertaintySet_iff`,
    `Papers.arxiv_2608_26051.reducedUncertaintySet_subset`,
    `Papers.arxiv_2608_26051.reducedUncertaintySet_mono`,
    `Papers.arxiv_2608_26051.mem_reducedUncertaintySet_iff_nominalOpt_le`,
    `Papers.arxiv_2608_26051.reducedUncertaintySet_eq_self_of_le`
  * `Papers.arxiv_2608_26051.nominalCurveVal`, `Papers.arxiv_2608_26051.nominalCurveVal_def`
  * `Papers.arxiv_2608_26051.worstCaseVal`, `Papers.arxiv_2608_26051.worstCaseVal_def`
  * `Papers.arxiv_2608_26051.robustVal`, `Papers.arxiv_2608_26051.robustVal_def`
  * `Papers.arxiv_2608_26051.reducedRobustVal`, `Papers.arxiv_2608_26051.reducedRobustVal_def`
  * `Papers.arxiv_2608_26051.minmaxVal`, `Papers.arxiv_2608_26051.minmaxVal_def`
  * `Papers.arxiv_2608_26051.etaLower`, `Papers.arxiv_2608_26051.etaLower_def`
  * `Papers.arxiv_2608_26051.valueOfHumanExpertise`,
    `Papers.arxiv_2608_26051.valueOfHumanExpertise_def`
  * Bound and monotonicity APIs: `Papers.arxiv_2608_26051.le_nominalOpt`,
    `Papers.arxiv_2608_26051.nominalOpt_le_iff`, `Papers.arxiv_2608_26051.worstCaseVal_le`,
    `Papers.arxiv_2608_26051.le_worstCaseVal_iff`, `Papers.arxiv_2608_26051.nominalCurveVal_le`,
    `Papers.arxiv_2608_26051.le_nominalCurveVal_iff`,
    `Papers.arxiv_2608_26051.worstCaseVal_le_nominalCurveVal`,
    `Papers.arxiv_2608_26051.robustVal_le_reducedRobustVal`,
    `Papers.arxiv_2608_26051.nominalCurveVal_antitoneOn`,
    `Papers.arxiv_2608_26051.reducedRobustVal_antitoneOn`
* **Semicontinuity, compactness, attainment, and threshold characterizations**:
  * `Papers.arxiv_2608_26051.lowerSemicontinuousOn_nominalOpt`
  * `Papers.arxiv_2608_26051.isCompact_reducedUncertaintySet`
  * `Papers.arxiv_2608_26051.upperSemicontinuousOn_worstCaseVal`
  * `Papers.arxiv_2608_26051.upperSemicontinuousOn_nominalCurveVal`
  * `Papers.arxiv_2608_26051.exists_isMaxOn_nominalOpt`,
    `Papers.arxiv_2608_26051.exists_isMinOn_worstCaseVal`,
    `Papers.arxiv_2608_26051.exists_isMinOn_nominalCurveVal`,
    `Papers.arxiv_2608_26051.exists_isMaxOn_robustVal`,
    `Papers.arxiv_2608_26051.exists_isMaxOn_reducedRobustVal`,
    `Papers.arxiv_2608_26051.exists_isMinOn_minmaxVal`
  * `Papers.arxiv_2608_26051.reducedUncertaintySet_nonempty_iff`,
    `Papers.arxiv_2608_26051.etaLower_eq_minmaxVal`,
    `Papers.arxiv_2608_26051.valueOfHumanExpertise_eq`

## Source correspondence

* `sections/review_topology.tex`:
  * `\label{prop:compactintersection}`:
    `Papers.arxiv_2608_26051.compact_iInter_eq_empty_imp_exists_finset`,
    `Papers.arxiv_2608_26051.compact_iInter_subtype_eq_empty_imp_exists_finset`,
    `Papers.arxiv_2608_26051.compact_biInter_subtype_eq_empty_imp_exists_finset`.
  * `\label{app:topology_basics}`:
    `Papers.arxiv_2608_26051.lowerSemicontinuousOn_nominalOpt`,
    `Papers.arxiv_2608_26051.isCompact_reducedUncertaintySet`,
    `Papers.arxiv_2608_26051.upperSemicontinuousOn_worstCaseVal`,
    `Papers.arxiv_2608_26051.upperSemicontinuousOn_nominalCurveVal`,
    `Papers.arxiv_2608_26051.exists_isMaxOn_nominalOpt`,
    `Papers.arxiv_2608_26051.exists_isMinOn_worstCaseVal`,
    `Papers.arxiv_2608_26051.exists_isMinOn_nominalCurveVal`,
    `Papers.arxiv_2608_26051.exists_isMaxOn_robustVal`,
    `Papers.arxiv_2608_26051.exists_isMaxOn_reducedRobustVal`,
    `Papers.arxiv_2608_26051.exists_isMinOn_minmaxVal`.
* `sections/managerial_expertise.tex`:
  * `\label{sec:managerialexpertise:setting}`,
    `\label{ass:main}`: `Papers.arxiv_2608_26051.nominalOpt`,
    `Papers.arxiv_2608_26051.reducedUncertaintySet`,
    `Papers.arxiv_2608_26051.nominalCurveVal`, `Papers.arxiv_2608_26051.worstCaseVal`,
    `Papers.arxiv_2608_26051.robustVal`, `Papers.arxiv_2608_26051.reducedRobustVal`,
    `Papers.arxiv_2608_26051.minmaxVal`, `Papers.arxiv_2608_26051.etaLower`,
    `Papers.arxiv_2608_26051.valueOfHumanExpertise`,
    `Papers.arxiv_2608_26051.valueOfHumanExpertise_eq`.
* `sections/main_results.tex`:
  * `\label{prop:eta}`: `Papers.arxiv_2608_26051.reducedUncertaintySet_nonempty_iff`,
    `Papers.arxiv_2608_26051.etaLower_eq_minmaxVal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_26051

/-! ### Compact finite-intersection lemmas -/

section CompactIntersection

/-- Subspace-closed finite intersection property on a compact set `X` in an arbitrary
topological space: if a nonempty family of subsets of `X` are closed in the subspace topology on
`X` and have empty total intersection, then some nonempty finite subfamily already has empty
intersection. -/
theorem compact_iInter_subtype_eq_empty_imp_exists_finset
    {E : Type*} [TopologicalSpace E] {X : Set E} (hX : IsCompact X)
    {ι : Type*} [Nonempty ι] {F : ι → Set E} (hsub : ∀ i, F i ⊆ X)
    (hclosed : ∀ i, IsClosed ((Subtype.val : X → E) ⁻¹' F i))
    (hempty : (⋂ i, F i) = ∅) :
    ∃ s : Finset ι, s.Nonempty ∧ (⋂ i ∈ s, F i) = ∅ := by
  have hsub_empty : Disjoint (Set.univ : Set X) (⋂ i, (Subtype.val : X → E) ⁻¹' F i) := by
    rw [Set.univ_disjoint, Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hmem : (x : E) ∈ ⋂ i, F i := Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mp hx i
    rw [hempty] at hmem
    exact hmem
  obtain ⟨s, hs⟩ := (isCompact_iff_isCompact_univ.mp hX).elim_finite_subfamily_closed
    (fun i ↦ (Subtype.val : X → E) ⁻¹' F i) hclosed hsub_empty
  classical
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨insert i₀ s, Finset.insert_nonempty i₀ s, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hxX : x ∈ X :=
    hsub i₀ (Set.mem_iInter₂.mp hx i₀ (Finset.mem_insert_self i₀ s))
  have hxs : (⟨x, hxX⟩ : X) ∈ ⋂ i ∈ s, (Subtype.val : X → E) ⁻¹' F i :=
    Set.mem_iInter₂.mpr fun i hi ↦ Set.mem_iInter₂.mp hx i (Finset.mem_insert_of_mem hi)
  exact Set.disjoint_left.mp hs (Set.mem_univ _) hxs

/-- Ambient-closed finite intersection property on a compact set `X`: if a nonempty family of
closed subsets of `X` has empty total intersection, then some nonempty finite subfamily already has
empty intersection. -/
theorem compact_iInter_eq_empty_imp_exists_finset
    {E : Type*} [TopologicalSpace E] {X : Set E} (hX : IsCompact X)
    {ι : Type*} [Nonempty ι] {F : ι → Set E} (hsub : ∀ i, F i ⊆ X)
    (hclosed : ∀ i, IsClosed (F i)) (hempty : (⋂ i, F i) = ∅) :
    ∃ s : Finset ι, s.Nonempty ∧ (⋂ i ∈ s, F i) = ∅ :=
  compact_iInter_subtype_eq_empty_imp_exists_finset hX hsub
    (fun i ↦ (hclosed i).preimage continuous_subtype_val) hempty

/-- Bounded-indexed subspace-closed finite intersection property on a compact set `X`: if a family
indexed by a nonempty set `U` consists of subsets of `X` that are closed in the subspace topology
on `X` and has empty intersection over `U`, then some nonempty finite subset `s` of `U` already
has empty intersection. -/
theorem compact_biInter_subtype_eq_empty_imp_exists_finset
    {E Θ : Type*} [TopologicalSpace E] {X : Set E} (hX : IsCompact X)
    {U : Set Θ} (hU : U.Nonempty) {F : Θ → Set E} (hsub : ∀ θ ∈ U, F θ ⊆ X)
    (hclosed : ∀ θ ∈ U, IsClosed ((Subtype.val : X → E) ⁻¹' F θ))
    (hempty : (⋂ θ ∈ U, F θ) = ∅) :
    ∃ s : Finset Θ, s.Nonempty ∧ (∀ θ ∈ s, θ ∈ U) ∧ (⋂ θ ∈ s, F θ) = ∅ := by
  classical
  have : Nonempty U := hU.to_subtype
  have hempty' : (⋂ θ : U, F θ.1) = ∅ := by
    rwa [← Set.biInter_eq_iInter (s := U) (t := fun θ _ ↦ F θ)]
  obtain ⟨u, hu_ne, hu_empty⟩ := compact_iInter_subtype_eq_empty_imp_exists_finset hX
    (fun θ : U ↦ hsub θ.1 θ.2) (fun θ : U ↦ hclosed θ.1 θ.2) hempty'
  refine ⟨u.image Subtype.val, hu_ne.image _, ?_, ?_⟩
  · intro θ hθ
    rcases Finset.mem_image.mp hθ with ⟨θ', _, rfl⟩
    exact θ'.2
  · rw [Set.eq_empty_iff_forall_notMem] at hu_empty ⊢
    intro x hx
    apply hu_empty x
    refine Set.mem_iInter₂.mpr fun θ hθ ↦ ?_
    exact Set.mem_iInter₂.mp hx θ.1 (Finset.mem_image_of_mem _ hθ)

end CompactIntersection

/-! ### Core definitions and order-theoretic APIs -/

section Definitions

variable {E Θ : Type*}

/-- Nominal optimal value at parameter `θ` over feasible set `X`: `sup_{x ∈ X} f(x, θ)`. -/
noncomputable def nominalOpt (X : Set E) (f : E → Θ → ℝ) (θ : Θ) : ℝ :=
  sSup ((fun x ↦ f x θ) '' X)

/-- Reduced uncertainty set at threshold `η`: parameters `θ ∈ U` satisfying `f(x, θ) ≤ η` for
all `x ∈ X`. -/
def reducedUncertaintySet (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) (η : ℝ) : Set Θ :=
  {θ ∈ U | ∀ x ∈ X, f x θ ≤ η}

/-- Nominal curve value of policy `x` at threshold `η`: `inf_{θ ∈ U_η} f(x, θ)`. -/
noncomputable def nominalCurveVal (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) (x : E)
    (η : ℝ) : ℝ :=
  sInf ((fun θ ↦ f x θ) '' reducedUncertaintySet X U f η)

/-- Worst-case value of policy `x` over uncertainty set `U`: `inf_{θ ∈ U} f(x, θ)`. -/
noncomputable def worstCaseVal (U : Set Θ) (f : E → Θ → ℝ) (x : E) : ℝ :=
  sInf ((fun θ ↦ f x θ) '' U)

/-- Traditional robust optimization value: `sup_{x ∈ X} inf_{θ ∈ U} f(x, θ)`. -/
noncomputable def robustVal (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) : ℝ :=
  sSup ((fun x ↦ worstCaseVal U f x) '' X)

/-- Reduced robust optimization value at threshold `η`:
`sup_{x ∈ X} inf_{θ ∈ U_η} f(x, θ)`. -/
noncomputable def reducedRobustVal (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) (η : ℝ) : ℝ :=
  sSup ((fun x ↦ nominalCurveVal X U f x η) '' X)

/-- Min-max value obtained by interchanging the maximum and minimum:
`inf_{θ ∈ U} sup_{x ∈ X} f(x, θ)`. -/
noncomputable def minmaxVal (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) : ℝ :=
  sInf ((fun θ ↦ nominalOpt X f θ) '' U)

/-- Smallest threshold `η` for which the reduced uncertainty set `U_η` is nonempty:
`inf {η : ℝ | U_η.Nonempty}`. -/
noncomputable def etaLower (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) : ℝ :=
  sInf {η : ℝ | (reducedUncertaintySet X U f η).Nonempty}

/-- Value of human expertise `Δ`: the supremum minus the infimum of the pointwise-optimal
nominal curve `η ↦ reducedRobustVal X U f η` over `η ≥ etaLower X U f`. -/
noncomputable def valueOfHumanExpertise (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) : ℝ :=
  sSup (reducedRobustVal X U f '' Set.Ici (etaLower X U f)) -
    sInf (reducedRobustVal X U f '' Set.Ici (etaLower X U f))

theorem nominalOpt_def (X : Set E) (f : E → Θ → ℝ) (θ : Θ) :
    nominalOpt X f θ = sSup ((fun x ↦ f x θ) '' X) := by
  rfl

theorem reducedUncertaintySet_def (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) (η : ℝ) :
    reducedUncertaintySet X U f η = {θ ∈ U | ∀ x ∈ X, f x θ ≤ η} := by
  rfl

theorem nominalCurveVal_def (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) (x : E) (η : ℝ) :
    nominalCurveVal X U f x η = sInf ((fun θ ↦ f x θ) '' reducedUncertaintySet X U f η) := by
  rfl

theorem worstCaseVal_def (U : Set Θ) (f : E → Θ → ℝ) (x : E) :
    worstCaseVal U f x = sInf ((fun θ ↦ f x θ) '' U) := by
  rfl

theorem robustVal_def (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) :
    robustVal X U f = sSup ((fun x ↦ worstCaseVal U f x) '' X) := by
  rfl

theorem reducedRobustVal_def (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) (η : ℝ) :
    reducedRobustVal X U f η = sSup ((fun x ↦ nominalCurveVal X U f x η) '' X) := by
  rfl

theorem minmaxVal_def (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) :
    minmaxVal X U f = sInf ((fun θ ↦ nominalOpt X f θ) '' U) := by
  rfl

theorem etaLower_def (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) :
    etaLower X U f = sInf {η : ℝ | (reducedUncertaintySet X U f η).Nonempty} := by
  rfl

theorem valueOfHumanExpertise_def (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) :
    valueOfHumanExpertise X U f =
      sSup (reducedRobustVal X U f '' Set.Ici (etaLower X U f)) -
        sInf (reducedRobustVal X U f '' Set.Ici (etaLower X U f)) := by
  rfl

@[simp, grind =]
theorem mem_reducedUncertaintySet_iff {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    {η : ℝ} {θ : Θ} :
    θ ∈ reducedUncertaintySet X U f η ↔ θ ∈ U ∧ ∀ x ∈ X, f x θ ≤ η := by
  rfl

theorem reducedUncertaintySet_subset (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) (η : ℝ) :
    reducedUncertaintySet X U f η ⊆ U :=
  fun _ h ↦ h.1

theorem reducedUncertaintySet_mono {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    reducedUncertaintySet X U f η₁ ⊆ reducedUncertaintySet X U f η₂ :=
  fun _ ⟨hθ, hle⟩ ↦ ⟨hθ, fun x hx ↦ (hle x hx).trans hη⟩

theorem le_nominalOpt {X : Set E} {f : E → Θ → ℝ} {θ : Θ} {x : E}
    (hbdd : BddAbove ((fun y ↦ f y θ) '' X)) (hx : x ∈ X) :
    f x θ ≤ nominalOpt X f θ :=
  le_csSup hbdd (Set.mem_image_of_mem _ hx)

theorem nominalOpt_le_iff {X : Set E} {f : E → Θ → ℝ} {θ : Θ} {c : ℝ}
    (hX : X.Nonempty) (hbdd : BddAbove ((fun x ↦ f x θ) '' X)) :
    nominalOpt X f θ ≤ c ↔ ∀ x ∈ X, f x θ ≤ c := by
  rw [nominalOpt_def, csSup_le_iff hbdd (hX.image _)]
  exact Set.forall_mem_image

theorem mem_reducedUncertaintySet_iff_nominalOpt_le
    {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η : ℝ} {θ : Θ}
    (hX : X.Nonempty) (hbdd : BddAbove ((fun x ↦ f x θ) '' X)) :
    θ ∈ reducedUncertaintySet X U f η ↔ θ ∈ U ∧ nominalOpt X f θ ≤ η := by
  rw [mem_reducedUncertaintySet_iff, nominalOpt_le_iff hX hbdd]

theorem reducedUncertaintySet_eq_self_of_le
    {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η : ℝ}
    (h : ∀ θ ∈ U, ∀ x ∈ X, f x θ ≤ η) :
    reducedUncertaintySet X U f η = U := by
  ext θ
  simp only [mem_reducedUncertaintySet_iff, and_iff_left_iff_imp]
  exact fun hθ ↦ h θ hθ

theorem worstCaseVal_le {U : Set Θ} {f : E → Θ → ℝ} {x : E} {θ : Θ}
    (hbdd : BddBelow ((fun θ' ↦ f x θ') '' U)) (hθ : θ ∈ U) :
    worstCaseVal U f x ≤ f x θ :=
  csInf_le hbdd (Set.mem_image_of_mem _ hθ)

theorem le_worstCaseVal_iff {U : Set Θ} {f : E → Θ → ℝ} {x : E} {c : ℝ}
    (hU : U.Nonempty) (hbdd : BddBelow ((fun θ ↦ f x θ) '' U)) :
    c ≤ worstCaseVal U f x ↔ ∀ θ ∈ U, c ≤ f x θ := by
  rw [worstCaseVal_def, le_csInf_iff hbdd (hU.image _)]
  exact Set.forall_mem_image

theorem nominalCurveVal_le {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    {x : E} {η : ℝ} {θ : Θ}
    (hbdd : BddBelow ((fun θ' ↦ f x θ') '' reducedUncertaintySet X U f η))
    (hθ : θ ∈ reducedUncertaintySet X U f η) :
    nominalCurveVal X U f x η ≤ f x θ :=
  csInf_le hbdd (Set.mem_image_of_mem _ hθ)

theorem le_nominalCurveVal_iff {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    {x : E} {η c : ℝ}
    (hUη : (reducedUncertaintySet X U f η).Nonempty)
    (hbdd : BddBelow ((fun θ ↦ f x θ) '' reducedUncertaintySet X U f η)) :
    c ≤ nominalCurveVal X U f x η ↔ ∀ θ ∈ reducedUncertaintySet X U f η, c ≤ f x θ := by
  rw [nominalCurveVal_def, le_csInf_iff hbdd (hUη.image _)]
  exact Set.forall_mem_image

theorem minmaxVal_le {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {θ : Θ}
    (hbdd : BddBelow ((fun θ' ↦ nominalOpt X f θ') '' U)) (hθ : θ ∈ U) :
    minmaxVal X U f ≤ nominalOpt X f θ :=
  csInf_le hbdd (Set.mem_image_of_mem _ hθ)

theorem le_minmaxVal_iff {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {c : ℝ}
    (hU : U.Nonempty) (hbdd : BddBelow ((fun θ ↦ nominalOpt X f θ) '' U)) :
    c ≤ minmaxVal X U f ↔ ∀ θ ∈ U, c ≤ nominalOpt X f θ := by
  rw [minmaxVal_def, le_csInf_iff hbdd (hU.image _)]
  exact Set.forall_mem_image

theorem le_robustVal {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {x : E}
    (hbdd : BddAbove ((fun y ↦ worstCaseVal U f y) '' X)) (hx : x ∈ X) :
    worstCaseVal U f x ≤ robustVal X U f :=
  le_csSup hbdd (Set.mem_image_of_mem _ hx)

theorem robustVal_le_iff {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {c : ℝ}
    (hX : X.Nonempty) (hbdd : BddAbove ((fun x ↦ worstCaseVal U f x) '' X)) :
    robustVal X U f ≤ c ↔ ∀ x ∈ X, worstCaseVal U f x ≤ c := by
  rw [robustVal_def, csSup_le_iff hbdd (hX.image _)]
  exact Set.forall_mem_image

theorem le_reducedRobustVal {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η : ℝ} {x : E}
    (hbdd : BddAbove ((fun y ↦ nominalCurveVal X U f y η) '' X)) (hx : x ∈ X) :
    nominalCurveVal X U f x η ≤ reducedRobustVal X U f η :=
  le_csSup hbdd (Set.mem_image_of_mem _ hx)

theorem reducedRobustVal_le_iff {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η c : ℝ}
    (hX : X.Nonempty) (hbdd : BddAbove ((fun x ↦ nominalCurveVal X U f x η) '' X)) :
    reducedRobustVal X U f η ≤ c ↔ ∀ x ∈ X, nominalCurveVal X U f x η ≤ c := by
  rw [reducedRobustVal_def, csSup_le_iff hbdd (hX.image _)]
  exact Set.forall_mem_image

theorem IsMaxOn.nominalOpt_eq {X : Set E} {f : E → Θ → ℝ} {θ : Θ} {x : E}
    (hx : x ∈ X) (hmax : IsMaxOn (fun x' ↦ f x' θ) X x) :
    nominalOpt X f θ = f x θ :=
  (hmax.isLUB hx).csSup_eq ⟨f x θ, Set.mem_image_of_mem _ hx⟩

theorem IsMinOn.worstCaseVal_eq {U : Set Θ} {f : E → Θ → ℝ} {x : E} {θ : Θ}
    (hθ : θ ∈ U) (hmin : IsMinOn (f x) U θ) :
    worstCaseVal U f x = f x θ :=
  (hmin.isGLB hθ).csInf_eq ⟨f x θ, Set.mem_image_of_mem _ hθ⟩

theorem IsMinOn.nominalCurveVal_eq {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    {x : E} {η : ℝ} {θ : Θ} (hθ : θ ∈ reducedUncertaintySet X U f η)
    (hmin : IsMinOn (f x) (reducedUncertaintySet X U f η) θ) :
    nominalCurveVal X U f x η = f x θ :=
  (hmin.isGLB hθ).csInf_eq ⟨f x θ, Set.mem_image_of_mem _ hθ⟩

theorem IsMaxOn.robustVal_eq {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {x : E}
    (hx : x ∈ X) (hmax : IsMaxOn (worstCaseVal U f) X x) :
    robustVal X U f = worstCaseVal U f x :=
  (hmax.isLUB hx).csSup_eq ⟨worstCaseVal U f x, Set.mem_image_of_mem _ hx⟩

theorem IsMaxOn.reducedRobustVal_eq {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    {η : ℝ} {x : E} (hx : x ∈ X)
    (hmax : IsMaxOn (fun x' ↦ nominalCurveVal X U f x' η) X x) :
    reducedRobustVal X U f η = nominalCurveVal X U f x η :=
  (hmax.isLUB hx).csSup_eq ⟨nominalCurveVal X U f x η, Set.mem_image_of_mem _ hx⟩

theorem IsMinOn.minmaxVal_eq {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {θ : Θ}
    (hθ : θ ∈ U) (hmin : IsMinOn (nominalOpt X f) U θ) :
    minmaxVal X U f = nominalOpt X f θ :=
  (hmin.isGLB hθ).csInf_eq ⟨nominalOpt X f θ, Set.mem_image_of_mem _ hθ⟩

theorem bddBelow_image_of_bddBelow_image2 {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hf : BddBelow (Set.image2 f X U)) {x : E} (hx : x ∈ X) :
    BddBelow ((fun θ ↦ f x θ) '' U) := by
  obtain ⟨m, hm⟩ := hf
  exact ⟨m, Set.forall_mem_image.mpr fun θ hθ ↦ hm (Set.mem_image2_of_mem hx hθ)⟩

theorem bddAbove_image_of_bddAbove_image2 {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hf : BddAbove (Set.image2 f X U)) {θ : Θ} (hθ : θ ∈ U) :
    BddAbove ((fun x ↦ f x θ) '' X) := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, Set.forall_mem_image.mpr fun x hx ↦ hM (Set.mem_image2_of_mem hx hθ)⟩

theorem bddBelow_nominalCurveVal_image {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hf : BddBelow (Set.image2 f X U)) {x : E} (hx : x ∈ X) (η : ℝ) :
    BddBelow ((fun θ ↦ f x θ) '' reducedUncertaintySet X U f η) :=
  (bddBelow_image_of_bddBelow_image2 hf hx).mono
    (Set.image_mono (reducedUncertaintySet_subset X U f η))

theorem bddAbove_nominalCurveVal_image {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η : ℝ}
    (hUη : (reducedUncertaintySet X U f η).Nonempty)
    (hf_bddB : BddBelow (Set.image2 f X U)) (hf_bddA : BddAbove (Set.image2 f X U)) :
    BddAbove ((fun x ↦ nominalCurveVal X U f x η) '' X) := by
  obtain ⟨θ₀, hθ₀⟩ := hUη
  obtain ⟨M, hM⟩ := hf_bddA
  refine ⟨M, Set.forall_mem_image.mpr fun x hx ↦ ?_⟩
  exact (nominalCurveVal_le (bddBelow_nominalCurveVal_image hf_bddB hx η) hθ₀).trans
    (hM (Set.mem_image2_of_mem hx (reducedUncertaintySet_subset X U f η hθ₀)))

theorem bddAbove_worstCaseVal_image {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hU : U.Nonempty) (hf_bddB : BddBelow (Set.image2 f X U))
    (hf_bddA : BddAbove (Set.image2 f X U)) :
    BddAbove ((fun x ↦ worstCaseVal U f x) '' X) := by
  obtain ⟨θ₀, hθ₀⟩ := hU
  obtain ⟨M, hM⟩ := hf_bddA
  refine ⟨M, Set.forall_mem_image.mpr fun x hx ↦ ?_⟩
  exact (worstCaseVal_le (bddBelow_image_of_bddBelow_image2 hf_bddB hx) hθ₀).trans
    (hM (Set.mem_image2_of_mem hx hθ₀))

theorem bddBelow_nominalOpt_image {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX : X.Nonempty) (hf_bddB : BddBelow (Set.image2 f X U))
    (hf_bddA : BddAbove (Set.image2 f X U)) :
    BddBelow ((fun θ ↦ nominalOpt X f θ) '' U) := by
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨m, hm⟩ := hf_bddB
  refine ⟨m, Set.forall_mem_image.mpr fun θ hθ ↦ ?_⟩
  exact (hm (Set.mem_image2_of_mem hx₀ hθ)).trans
    (le_nominalOpt (bddAbove_image_of_bddAbove_image2 hf_bddA hθ) hx₀)

theorem bddAbove_nominalOpt_image {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX : X.Nonempty) (hf_bddA : BddAbove (Set.image2 f X U)) :
    BddAbove ((fun θ ↦ nominalOpt X f θ) '' U) := by
  obtain ⟨M, hM⟩ := hf_bddA
  refine ⟨M, Set.forall_mem_image.mpr fun θ hθ ↦ ?_⟩
  exact (nominalOpt_le_iff hX (bddAbove_image_of_bddAbove_image2 ⟨M, hM⟩ hθ)).mpr
    fun x hx ↦ hM (Set.mem_image2_of_mem hx hθ)

theorem worstCaseVal_le_nominalCurveVal {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    {x : E} {η : ℝ} (hUη : (reducedUncertaintySet X U f η).Nonempty)
    (hbdd : BddBelow ((fun θ ↦ f x θ) '' U)) :
    worstCaseVal U f x ≤ nominalCurveVal X U f x η :=
  csInf_le_csInf hbdd (hUη.image _) (Set.image_mono (reducedUncertaintySet_subset X U f η))

theorem robustVal_le_reducedRobustVal {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η : ℝ}
    (hUη : (reducedUncertaintySet X U f η).Nonempty)
    (hbddB : ∀ x ∈ X, BddBelow ((fun θ ↦ f x θ) '' U))
    (hbddA : BddAbove ((fun x ↦ nominalCurveVal X U f x η) '' X)) :
    robustVal X U f ≤ reducedRobustVal X U f η := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [robustVal_def, reducedRobustVal_def]
  · refine csSup_le (hX.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (worstCaseVal_le_nominalCurveVal hUη (hbddB x hx)).trans
      (le_reducedRobustVal hbddA hx)

theorem robustVal_le_reducedRobustVal_of_bdd {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η : ℝ}
    (hUη : (reducedUncertaintySet X U f η).Nonempty)
    (hbddB : BddBelow (Set.image2 f X U)) (hbddA : BddAbove (Set.image2 f X U)) :
    robustVal X U f ≤ reducedRobustVal X U f η :=
  robustVal_le_reducedRobustVal hUη (fun _ hx ↦ bddBelow_image_of_bddBelow_image2 hbddB hx)
    (bddAbove_nominalCurveVal_image hUη hbddB hbddA)

theorem nominalCurveVal_antitoneOn {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {x : E}
    (hbdd : BddBelow ((fun θ ↦ f x θ) '' U)) :
    AntitoneOn (nominalCurveVal X U f x) {η : ℝ | (reducedUncertaintySet X U f η).Nonempty} := by
  intro η₁ hη₁ η₂ _ hle
  refine csInf_le_csInf ?_ (hη₁.image _) (Set.image_mono (reducedUncertaintySet_mono hle))
  exact hbdd.mono (Set.image_mono (reducedUncertaintySet_subset X U f η₂))

theorem nominalCurveVal_antitoneOn_Ici {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    {x : E} {η₀ : ℝ} (hη₀ : (reducedUncertaintySet X U f η₀).Nonempty)
    (hbdd : BddBelow ((fun θ ↦ f x θ) '' U)) :
    AntitoneOn (nominalCurveVal X U f x) (Set.Ici η₀) := by
  refine (nominalCurveVal_antitoneOn hbdd).mono fun η hη ↦ ?_
  exact hη₀.mono (reducedUncertaintySet_mono hη)

theorem reducedRobustVal_antitoneOn {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hbddB : BddBelow (Set.image2 f X U)) (hbddA : BddAbove (Set.image2 f X U)) :
    AntitoneOn (reducedRobustVal X U f) {η : ℝ | (reducedUncertaintySet X U f η).Nonempty} := by
  intro η₁ hη₁ η₂ hη₂ hle
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [reducedRobustVal_def]
  · refine csSup_le (hX.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle_x : nominalCurveVal X U f x η₂ ≤ nominalCurveVal X U f x η₁ :=
      nominalCurveVal_antitoneOn (bddBelow_image_of_bddBelow_image2 hbddB hx) hη₁ hη₂ hle
    exact hle_x.trans (le_reducedRobustVal (bddAbove_nominalCurveVal_image hη₁ hbddB hbddA) hx)

theorem reducedRobustVal_antitoneOn_Ici {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η₀ : ℝ}
    (hη₀ : (reducedUncertaintySet X U f η₀).Nonempty)
    (hbddB : BddBelow (Set.image2 f X U)) (hbddA : BddAbove (Set.image2 f X U)) :
    AntitoneOn (reducedRobustVal X U f) (Set.Ici η₀) := by
  refine (reducedRobustVal_antitoneOn hbddB hbddA).mono fun η hη ↦ ?_
  exact hη₀.mono (reducedUncertaintySet_mono hη)

end Definitions

/-! ### Semicontinuity, compactness, attainment, and threshold characterizations -/

section SemicontinuityAndAttainment

/-- Lower semicontinuity of the nominal optimal value function `θ ↦ sup_{x ∈ X} f(x, θ)` on `U`
when `f` is bounded above on `X × U` and lower semicontinuous in `θ` on `U` for each `x ∈ X`. -/
theorem lowerSemicontinuousOn_nominalOpt
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U) :
    LowerSemicontinuousOn (nominalOpt X f) U := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · have hfun : nominalOpt ∅ f = fun _ ↦ (0 : ℝ) := by
      ext θ
      simp [nominalOpt_def]
    rw [hfun]
    exact lowerSemicontinuousOn_const
  · intro θ hθ y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := exists_lt_of_lt_csSup (hX.image _) hy
    filter_upwards [hf_lsc x hx θ hθ y hxy, self_mem_nhdsWithin] with θ' hθ'y hθ'U
    exact hθ'y.trans_le (le_nominalOpt (bddAbove_image_of_bddAbove_image2 hf_bddA hθ'U) hx)

/-- Compactness of the reduced uncertainty set `U_η` in an arbitrary (not necessarily Hausdorff)
topological space `Θ` when `U` is compact and `θ ↦ f(x, θ)` is lower semicontinuous on `U` for
each `x ∈ X`. -/
theorem isCompact_reducedUncertaintySet
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hU_comp : IsCompact U)
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U) (η : ℝ) :
    IsCompact (reducedUncertaintySet X U f η) := by
  have hsub : ∀ x : X, ∃ v : Set Θ,
      IsClosed v ∧ U ∩ (fun θ ↦ f x.1 θ) ⁻¹' Set.Iic η = U ∩ v :=
    fun x ↦ lowerSemicontinuousOn_iff_preimage_Iic.mp (hf_lsc x.1 x.2) η
  choose v hv_closed hv_eq using hsub
  have hV_closed : IsClosed (⋂ x : X, v x) := isClosed_iInter hv_closed
  have hset : reducedUncertaintySet X U f η = U ∩ ⋂ x : X, v x := by
    ext θ
    simp only [mem_reducedUncertaintySet_iff, Set.mem_inter_iff, Set.mem_iInter,
      and_congr_right_iff]
    intro hθU
    constructor
    · intro hle x
      have hmem : θ ∈ U ∩ (fun θ' ↦ f x.1 θ') ⁻¹' Set.Iic η := ⟨hθU, hle x.1 x.2⟩
      rw [hv_eq x] at hmem
      exact hmem.2
    · intro hv x hx
      have hmem : θ ∈ U ∩ v ⟨x, hx⟩ := ⟨hθU, hv ⟨x, hx⟩⟩
      rw [← hv_eq ⟨x, hx⟩] at hmem
      exact hmem.2
  rw [hset]
  exact hU_comp.inter_right hV_closed

/-- Upper semicontinuity of the worst-case value function `x ↦ inf_{θ ∈ U} f(x, θ)` on `X` when
`f` is bounded below on `X × U` and upper semicontinuous in `x` on `X` for each `θ ∈ U`. -/
theorem upperSemicontinuousOn_worstCaseVal
    {E Θ : Type*} [TopologicalSpace E] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hf_bddB : BddBelow (Set.image2 f X U))
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X) :
    UpperSemicontinuousOn (worstCaseVal U f) X := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · have hfun : worstCaseVal ∅ f = fun _ ↦ (0 : ℝ) := by
      ext x
      simp [worstCaseVal_def]
    rw [hfun]
    exact upperSemicontinuousOn_const
  · intro x hx y hy
    obtain ⟨_, ⟨θ, hθ, rfl⟩, hxy⟩ := exists_lt_of_csInf_lt (hU.image _) hy
    filter_upwards [hf_usc θ hθ x hx y hxy, self_mem_nhdsWithin] with x' hx'y hx'X
    exact (worstCaseVal_le (bddBelow_image_of_bddBelow_image2 hf_bddB hx'X) hθ).trans_lt hx'y

/-- Upper semicontinuity of the nominal curve evaluation `x ↦ inf_{θ ∈ U_η} f(x, θ)` on `X`
when `f` is bounded below on `X × U` and upper semicontinuous in `x` on `X` for each `θ ∈ U`. -/
theorem upperSemicontinuousOn_nominalCurveVal
    {E Θ : Type*} [TopologicalSpace E] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hf_bddB : BddBelow (Set.image2 f X U))
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X) (η : ℝ) :
    UpperSemicontinuousOn (fun x ↦ nominalCurveVal X U f x η) X := by
  have hsub : reducedUncertaintySet X U f η ⊆ U := reducedUncertaintySet_subset X U f η
  have hbddB' : BddBelow (Set.image2 f X (reducedUncertaintySet X U f η)) :=
    hf_bddB.mono (Set.image2_subset Set.Subset.rfl hsub)
  have hf_usc' : ∀ θ ∈ reducedUncertaintySet X U f η, UpperSemicontinuousOn (fun x ↦ f x θ) X :=
    fun θ hθ ↦ hf_usc θ (hsub hθ)
  have hfun :
      (fun x ↦ nominalCurveVal X U f x η) = worstCaseVal (reducedUncertaintySet X U f η) f :=
    rfl
  rw [hfun]
  exact upperSemicontinuousOn_worstCaseVal hbddB' hf_usc'

/-- Attainment of the nominal supremum `sup_{x ∈ X} f(x, θ)` for `θ ∈ U`. -/
theorem exists_isMaxOn_nominalOpt
    {E Θ : Type*} [TopologicalSpace E] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X)
    {θ : Θ} (hθ : θ ∈ U) :
    ∃ x ∈ X, IsMaxOn (fun x' ↦ f x' θ) X x :=
  (hf_usc θ hθ).exists_isMaxOn hX_ne hX_comp

/-- Value-equality form of nominal supremum attainment for `θ ∈ U`. -/
theorem exists_nominalOpt_eq
    {E Θ : Type*} [TopologicalSpace E] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X)
    {θ : Θ} (hθ : θ ∈ U) :
    ∃ x ∈ X, nominalOpt X f θ = f x θ := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_nominalOpt hX_ne hX_comp hf_usc hθ
  exact ⟨x, hx, IsMaxOn.nominalOpt_eq hx hmax⟩

/-- Attainment of the worst-case infimum `inf_{θ ∈ U} f(x, θ)` for `x ∈ X`. -/
theorem exists_isMinOn_worstCaseVal
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U)
    {x : E} (hx : x ∈ X) :
    ∃ θ ∈ U, IsMinOn (f x) U θ :=
  (hf_lsc x hx).exists_isMinOn hU_ne hU_comp

/-- Value-equality form of worst-case infimum attainment for `x ∈ X`. -/
theorem exists_worstCaseVal_eq
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U)
    {x : E} (hx : x ∈ X) :
    ∃ θ ∈ U, worstCaseVal U f x = f x θ := by
  obtain ⟨θ, hθ, hmin⟩ := exists_isMinOn_worstCaseVal hU_ne hU_comp hf_lsc hx
  exact ⟨θ, hθ, IsMinOn.worstCaseVal_eq hθ hmin⟩

/-- Attainment of the nominal-curve infimum `inf_{θ ∈ U_η} f(x, θ)` for `x ∈ X` whenever
`U_η` is nonempty. -/
theorem exists_isMinOn_nominalCurveVal
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η : ℝ}
    (hU_comp : IsCompact U) (hUη_ne : (reducedUncertaintySet X U f η).Nonempty)
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U)
    {x : E} (hx : x ∈ X) :
    ∃ θ ∈ reducedUncertaintySet X U f η, IsMinOn (f x) (reducedUncertaintySet X U f η) θ :=
  ((hf_lsc x hx).mono (reducedUncertaintySet_subset X U f η)).exists_isMinOn hUη_ne
    (isCompact_reducedUncertaintySet hU_comp hf_lsc η)

/-- Value-equality form of nominal-curve infimum attainment for `x ∈ X`. -/
theorem exists_nominalCurveVal_eq
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η : ℝ}
    (hU_comp : IsCompact U) (hUη_ne : (reducedUncertaintySet X U f η).Nonempty)
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U)
    {x : E} (hx : x ∈ X) :
    ∃ θ ∈ reducedUncertaintySet X U f η, nominalCurveVal X U f x η = f x θ := by
  obtain ⟨θ, hθ, hmin⟩ := exists_isMinOn_nominalCurveVal hU_comp hUη_ne hf_lsc hx
  exact ⟨θ, hθ, IsMinOn.nominalCurveVal_eq hθ hmin⟩

/-- Attainment of the outer maximum in the traditional robust optimization problem
`sup_{x ∈ X} worstCaseVal U f x`. -/
theorem exists_isMaxOn_robustVal
    {E Θ : Type*} [TopologicalSpace E] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_bddB : BddBelow (Set.image2 f X U))
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X) :
    ∃ x ∈ X, IsMaxOn (worstCaseVal U f) X x :=
  (upperSemicontinuousOn_worstCaseVal hf_bddB hf_usc).exists_isMaxOn hX_ne hX_comp

/-- Value-equality form of robust optimization maximum attainment. -/
theorem exists_robustVal_eq
    {E Θ : Type*} [TopologicalSpace E] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_bddB : BddBelow (Set.image2 f X U))
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X) :
    ∃ x ∈ X, robustVal X U f = worstCaseVal U f x := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_robustVal hX_ne hX_comp hf_bddB hf_usc
  exact ⟨x, hx, IsMaxOn.robustVal_eq hx hmax⟩

/-- Attainment of the outer maximum in the reduced robust optimization problem
`sup_{x ∈ X} nominalCurveVal X U f x η`. -/
theorem exists_isMaxOn_reducedRobustVal
    {E Θ : Type*} [TopologicalSpace E] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_bddB : BddBelow (Set.image2 f X U))
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X) (η : ℝ) :
    ∃ x ∈ X, IsMaxOn (fun x' ↦ nominalCurveVal X U f x' η) X x :=
  (upperSemicontinuousOn_nominalCurveVal hf_bddB hf_usc η).exists_isMaxOn hX_ne hX_comp

/-- Value-equality form of reduced robust optimization maximum attainment. -/
theorem exists_reducedRobustVal_eq
    {E Θ : Type*} [TopologicalSpace E] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_bddB : BddBelow (Set.image2 f X U))
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X) (η : ℝ) :
    ∃ x ∈ X, reducedRobustVal X U f η = nominalCurveVal X U f x η := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_reducedRobustVal hX_ne hX_comp hf_bddB hf_usc η
  exact ⟨x, hx, IsMaxOn.reducedRobustVal_eq hx hmax⟩

/-- Attainment of the outer minimum in the min-max problem `inf_{θ ∈ U} nominalOpt X f θ`. -/
theorem exists_isMinOn_minmaxVal
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U) :
    ∃ θ ∈ U, IsMinOn (nominalOpt X f) U θ :=
  (lowerSemicontinuousOn_nominalOpt hf_bddA hf_lsc).exists_isMinOn hU_ne hU_comp

/-- Value-equality form of min-max infimum attainment. -/
theorem exists_minmaxVal_eq
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U) :
    ∃ θ ∈ U, minmaxVal X U f = nominalOpt X f θ := by
  obtain ⟨θ, hθ, hmin⟩ := exists_isMinOn_minmaxVal hU_ne hU_comp hf_bddA hf_lsc
  exact ⟨θ, hθ, IsMinOn.minmaxVal_eq hθ hmin⟩

/-- Characterization of nonemptiness of the reduced uncertainty set:
`U_η` is nonempty if and only if `minmaxVal X U f ≤ η`. -/
theorem reducedUncertaintySet_nonempty_iff
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U) (η : ℝ) :
    (reducedUncertaintySet X U f η).Nonempty ↔ minmaxVal X U f ≤ η := by
  constructor
  · rintro ⟨θ, hθU, hθle⟩
    have hbdd_opt : BddBelow ((fun θ' ↦ nominalOpt X f θ') '' U) :=
      (lowerSemicontinuousOn_nominalOpt hf_bddA hf_lsc).bddBelow_of_isCompact hU_comp
    have hnom : nominalOpt X f θ ≤ η :=
      (nominalOpt_le_iff hX_ne (bddAbove_image_of_bddAbove_image2 hf_bddA hθU)).mpr hθle
    exact (minmaxVal_le hbdd_opt hθU).trans hnom
  · intro hη
    obtain ⟨θ, hθU, hmin⟩ := exists_isMinOn_minmaxVal hU_ne hU_comp hf_bddA hf_lsc
    refine ⟨θ, hθU, fun x hx ↦ ?_⟩
    have hopt_le : nominalOpt X f θ ≤ η := by
      rw [← IsMinOn.minmaxVal_eq hθU hmin]
      exact hη
    exact (le_nominalOpt (bddAbove_image_of_bddAbove_image2 hf_bddA hθU) hx).trans hopt_le

/-- Explicit formula for `etaLower`: `etaLower X U f = minmaxVal X U f`. -/
theorem etaLower_eq_minmaxVal
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U) :
    etaLower X U f = minmaxVal X U f := by
  have hset : {η : ℝ | (reducedUncertaintySet X U f η).Nonempty} = Set.Ici (minmaxVal X U f) := by
    ext η
    exact reducedUncertaintySet_nonempty_iff hX_ne hU_ne hU_comp hf_bddA hf_lsc η
  rw [etaLower_def, hset, csInf_Ici]

/-- Closed-form expression for the value of human expertise:
`Δ = reducedRobustVal X U f (minmaxVal X U f) - robustVal X U f`. -/
theorem valueOfHumanExpertise_eq
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddB : BddBelow (Set.image2 f X U)) (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U) :
    valueOfHumanExpertise X U f =
      reducedRobustVal X U f (minmaxVal X U f) - robustVal X U f := by
  have heta : etaLower X U f = minmaxVal X U f :=
    etaLower_eq_minmaxVal hX_ne hU_ne hU_comp hf_bddA hf_lsc
  have hne_eta : ∀ η ∈ Set.Ici (minmaxVal X U f), (reducedUncertaintySet X U f η).Nonempty :=
    fun η hη ↦ (reducedUncertaintySet_nonempty_iff hX_ne hU_ne hU_comp hf_bddA hf_lsc η).mpr hη
  have hne_min : (reducedUncertaintySet X U f (minmaxVal X U f)).Nonempty :=
    hne_eta _ Set.self_mem_Ici
  have hanti : AntitoneOn (reducedRobustVal X U f) (Set.Ici (minmaxVal X U f)) :=
    reducedRobustVal_antitoneOn_Ici hne_min hf_bddB hf_bddA
  have hsup_eq :
      sSup (reducedRobustVal X U f '' Set.Ici (etaLower X U f)) =
        reducedRobustVal X U f (minmaxVal X U f) := by
    rw [heta]
    refine IsGreatest.csSup_eq ⟨Set.mem_image_of_mem _ Set.self_mem_Ici, ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    exact hanti Set.self_mem_Ici hη hη
  have hinf_eq :
      sInf (reducedRobustVal X U f '' Set.Ici (etaLower X U f)) = robustVal X U f := by
    rw [heta]
    have ⟨M, hM⟩ := hf_bddA
    let η₁ : ℝ := max (minmaxVal X U f) M
    have hη₁_mem : η₁ ∈ Set.Ici (minmaxVal X U f) := le_max_left _ _
    have hU_eq : reducedUncertaintySet X U f η₁ = U :=
      reducedUncertaintySet_eq_self_of_le fun θ hθ x hx ↦
        (hM (Set.mem_image2_of_mem hx hθ)).trans (le_max_right _ _)
    have hval_eq : reducedRobustVal X U f η₁ = robustVal X U f := by
      simp only [reducedRobustVal_def, robustVal_def, nominalCurveVal_def, worstCaseVal_def, hU_eq]
    refine IsLeast.csInf_eq ⟨⟨η₁, hη₁_mem, hval_eq⟩, ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    exact robustVal_le_reducedRobustVal_of_bdd (hne_eta η hη) hf_bddB hf_bddA
  rw [valueOfHumanExpertise_def, hsup_eq, hinf_eq]

end SemicontinuityAndAttainment

end Papers.arxiv_2608_26051
