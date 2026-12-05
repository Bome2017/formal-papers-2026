module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Pasechnyuk-Vilensky,
   "Order-Sensitive Sequential Interventions on Ideal Lattices", arXiv:2604.26472,
   https://arxiv.org/abs/2604.26472. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex
public import Papers.arxiv_2604_26472.CausalIdentification

/-!
# Support Separation and Optimal Policy Identification

Formalizes support separation (`\label{thm:support-separation-main}`,
`\label{eq:identified-reference-score}`, `\label{eq:identified-full-decomposition}`) and optimal
policy identification (`\label{cor:policy-main}`, `\label{eq:identified-optimal-policy}`) from
Section 6 (`\label{sec:causal}`) and Appendix D (`\label{app:causal}`) of Dmitry
Pasechnyuk-Vilensky, *Order-Sensitive Sequential Interventions on Ideal Lattices*
(`arXiv:2604.26472`), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `support_separation_refScore`, `support_separation_localOrderEffect`,
  `support_separation_reachableOrderEffect`, `support_separation_full_decomposition` (and `_ae`
  forms; `\label{thm:support-separation-main}`, `\label{eq:identified-reference-score}`,
  `\label{eq:identified-full-decomposition}`).
- `optimalBoundedPaths_nonempty`, `tauLexLinearOrder`, `optimalPolicy`,
  `optimal_policy_identified_ae`, `optimal_policy_identified` (`\label{cor:policy-main}`,
  `\label{eq:identified-optimal-policy}`).

## Source correspondence

- `nipsreal.tex`, Section `\label{sec:causal}` and Appendix
  `\label{app:causal}`: Theorem `\label{thm:support-separation-main}` and Corollary
  `\label{cor:policy-main}`.

## Formalization notes

- In Theorem `\label{thm:support-separation-main}`(3) and Corollary `\label{cor:policy-main}`, a
  swap diamond `d_m` has `d_m.base ≥ I`; we prove both reachable support (`reachableOrderEffect`)
  and the base-coincident specialization (`localOrderEffect`).
-/

public section

namespace Papers.arxiv_2604_26472

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Theorem 6.8: Support Separation -/

section SupportSeparation

variable {S 𝒳 : Type*} [PartialOrder S] [Fintype S] [MeasurableSpace S]
  [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳] in
/-- Every elementary diamond occurring along a diamond-swap sequence between paths from `I` to `J`
has base ideal `p.1.base` above `I`. -/
lemma DiamondSwapSeq.mem_swaps_base_le {τ : LinearExt S} {I J : LowerSet S}
    {γ₁ γ₂ : AdmissiblePath I J} (s : DiamondSwapSeq τ γ₁ γ₂) :
    ∀ p ∈ s.swaps, I ≤ p.1.base := by
  induction s with
  | nil _ => intro _ hp; cases hp
  | cons d ε h rest ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · rcases h with ⟨_, α, _, _⟩; exact α.le
    · exact ih p hrest

private lemma ae_restrict_of_fin_cover {α : Type*} [MeasurableSpace α] {ι : Type*} [Finite ι]
    {μ : Measure α} {U : Set α} (hU : MeasurableSet U) {S_i : ι → Set α}
    (hS : ∀ i, MeasurableSet (S_i i)) (hcov : U ⊆ ⋃ i, S_i i) {P : α → Prop}
    (hpiece : ∀ i, ∀ᵐ x ∂(μ.restrict (U ∩ S_i i)), P x) :
    ∀ᵐ x ∂(μ.restrict U), P x := by
  rw [ae_iff, Measure.restrict_apply' hU]
  have hsub : {x | ¬ P x} ∩ U ⊆ ⋃ i, {x | ¬ P x} ∩ (U ∩ S_i i) := fun x ⟨hnp, hxU⟩ ↦ by
    rcases Set.mem_iUnion.mp (hcov hxU) with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hnp, hxU, hi⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [← Measure.restrict_apply' (hU.inter (hS i))]
  exact ae_iff.mp (hpiece i)

/-- **Theorem 6.8(1) (`\label{thm:support-separation-main}`,
`\label{eq:identified-reference-score}`, a.e. form):** on any measurable set `U` where
`referencePath τ I J hIJ` is supported in `M₁`, the causal reference-path score equals
`gFormulaValue` and agrees across observationally equivalent models `M₁, M₂`
`(M₁.P.map (M₁.Z 0)).restrict U`-a.e. -/
theorem support_separation_refScore_ae {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hC1₁ : IsConsistent M₁) (hMarkov₁ : IsMarkovReducedState M₁)
    (hC1₂ : IsConsistent M₂) (hMarkov₂ : IsMarkovReducedState M₂)
    (hobs : obsLaw M₁ = obsLaw M₂) (τ : LinearExt S) {I J : LowerSet S} (hIJ : I ≤ J)
    {U : Set (LowerSet S × 𝒳)} (hU : MeasurableSet U)
    (hsupp : ∀ z ∈ U, IsSupportedPath M₁ z (referencePath τ I J hIJ)) :
    ∀ᵐ z ∂((M₁.P.map (M₁.Z 0)).restrict U),
      ∃ hle : z.1 ≤ J,
        causalReferenceScore M₁ τ z J hle = gFormulaValue M₁ (referencePath τ I J hIJ) z ∧
        causalReferenceScore M₁ τ z J hle = causalReferenceScore M₂ τ z J hle := by
  have hg := gFormula_ae M₁ hC1₁ hMarkov₁ (referencePath τ I J hIJ) hU hsupp
  have hid := QValue_identified_ae hC1₁ hMarkov₁ hC1₂ hMarkov₂ hobs
    (referencePath τ I J hIJ) hU hsupp
  filter_upwards [(ae_restrict_iff' hU).mpr (ae_of_all _ hsupp), hg, hid] with z hz hgz hidz
  rcases z with ⟨I', x⟩
  have hI : I' = I := hz.1; subst hI
  refine ⟨hIJ, ?_, ?_⟩
  · rw [causalReferenceScore_def]; exact hgz
  · rw [causalReferenceScore_def, causalReferenceScore_def]; exact hidz

/-- **Theorem 6.8(1) (`\label{thm:support-separation-main}`,
`\label{eq:identified-reference-score}`, pointwise form):** on a positive-mass initial atom `z`
where `referencePath τ z.1 J hIJ` is supported, `causalReferenceScore` equals `gFormulaValue` and
is point-identified from `obsLaw`. -/
theorem support_separation_refScore [MeasurableSingletonClass 𝒳]
    {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hC1₁ : IsConsistent M₁) (hMarkov₁ : IsMarkovReducedState M₁)
    (hC1₂ : IsConsistent M₂) (hMarkov₂ : IsMarkovReducedState M₂)
    (hobs : obsLaw M₁ = obsLaw M₂) (τ : LinearExt S) {z : LowerSet S × 𝒳} {J : LowerSet S}
    (hIJ : z.1 ≤ J) (hz : (M₁.P.map (M₁.Z 0)) {z} ≠ 0)
    (hsupp : IsSupportedPath M₁ z (referencePath τ z.1 J hIJ)) :
    causalReferenceScore M₁ τ z J hIJ = gFormulaValue M₁ (referencePath τ z.1 J hIJ) z ∧
      causalReferenceScore M₁ τ z J hIJ = causalReferenceScore M₂ τ z J hIJ := by
  rw [causalReferenceScore_def, causalReferenceScore_def]
  exact ⟨gFormula_of_pos M₁ hC1₁ hMarkov₁ _ hz hsupp,
    QValue_identified_of_pos hC1₁ hMarkov₁ hC1₂ hMarkov₂ hobs _ hz hsupp⟩

/-- **Theorem 6.8(2) (`\label{thm:support-separation-main}`, a.e. form):** on any measurable set
`U` where diamond `d` is two-sided supported in `M₁`, `localOrderEffect M₁ · d` equals
`gFormulaValue M₁ d.upperPath - gFormulaValue M₁ d.lowerPath` and agrees across observationally
equivalent models `M₁, M₂` `(M₁.P.map (M₁.Z 0)).restrict U`-a.e. -/
theorem support_separation_localOrderEffect_ae {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hC1₁ : IsConsistent M₁) (hMarkov₁ : IsMarkovReducedState M₁)
    (hC1₂ : IsConsistent M₂) (hMarkov₂ : IsMarkovReducedState M₂)
    (hobs : obsLaw M₁ = obsLaw M₂) {τ : LinearExt S} (d : Diamond τ)
    {U : Set (LowerSet S × 𝒳)} (hU : MeasurableSet U)
    (hsupp : ∀ z ∈ U, IsTwoSidedSupportedDiamond M₁ z d) :
    ∀ᵐ z ∂((M₁.P.map (M₁.Z 0)).restrict U),
      localOrderEffect M₁ z d = gFormulaValue M₁ d.upperPath z - gFormulaValue M₁ d.lowerPath z ∧
      localOrderEffect M₁ z d = localOrderEffect M₂ z d := by
  have hup_g := gFormula_ae M₁ hC1₁ hMarkov₁ d.upperPath hU (fun z hz ↦ (hsupp z hz).2.2)
  have hlo_g := gFormula_ae M₁ hC1₁ hMarkov₁ d.lowerPath hU (fun z hz ↦ (hsupp z hz).2.1)
  have hup_id := QValue_identified_ae hC1₁ hMarkov₁ hC1₂ hMarkov₂ hobs
    d.upperPath hU (fun z hz ↦ (hsupp z hz).2.2)
  have hlo_id := QValue_identified_ae hC1₁ hMarkov₁ hC1₂ hMarkov₂ hobs
    d.lowerPath hU (fun z hz ↦ (hsupp z hz).2.1)
  filter_upwards [hup_g, hlo_g, hup_id, hlo_id] with z h1 h2 h3 h4
  rw [localOrderEffect_def, localOrderEffect_def, ← h3, ← h4, h1, h2]
  exact ⟨rfl, rfl⟩

/-- **Theorem 6.8(2) (`\label{thm:support-separation-main}`, pointwise form):** on a positive-mass
initial atom `z` where diamond `d` is two-sided supported, `localOrderEffect` equals the difference
of upper and lower `gFormulaValue`s and is point-identified from `obsLaw`. -/
theorem support_separation_localOrderEffect [MeasurableSingletonClass 𝒳]
    {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hC1₁ : IsConsistent M₁) (hMarkov₁ : IsMarkovReducedState M₁)
    (hC1₂ : IsConsistent M₂) (hMarkov₂ : IsMarkovReducedState M₂)
    (hobs : obsLaw M₁ = obsLaw M₂) {τ : LinearExt S} (d : Diamond τ)
    {z : LowerSet S × 𝒳} (hz : (M₁.P.map (M₁.Z 0)) {z} ≠ 0)
    (hsupp : IsTwoSidedSupportedDiamond M₁ z d) :
    localOrderEffect M₁ z d = gFormulaValue M₁ d.upperPath z - gFormulaValue M₁ d.lowerPath z ∧
      localOrderEffect M₁ z d = localOrderEffect M₂ z d :=
  of_ae_restrict_singleton hz
    (support_separation_localOrderEffect_ae hC1₁ hMarkov₁ hC1₂ hMarkov₂ hobs d
      (measurableSet_singleton_state z) fun _ h ↦ by obtain rfl : _ = z := h; exact hsupp)

/-- **Reachable two-sided diamond identification under **C4** (a.e. form):** on any measurable set
`U` where `d` is reachable two-sided supported in `M₁`, `reachableOrderEffect M₁ τ z d` is
identified from `obsLaw` `(M₁.P.map (M₁.Z 0)).restrict U`-a.e. -/
theorem support_separation_reachableOrderEffect_ae {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hC1₁ : IsConsistent M₁) (hMarkov₁ : IsMarkovReducedState M₁)
    (hC4₁ : HasAdditiveStructuralMean M₁)
    (hC1₂ : IsConsistent M₂) (hMarkov₂ : IsMarkovReducedState M₂)
    (hC4₂ : HasAdditiveStructuralMean M₂)
    (hobs : obsLaw M₁ = obsLaw M₂) {τ : LinearExt S} (d : Diamond τ)
    {U : Set (LowerSet S × 𝒳)} (hU : MeasurableSet U)
    (hsupp : ∀ z ∈ U, IsReachableTwoSidedSupportedDiamond M₁ z d) :
    ∀ᵐ z ∂((M₁.P.map (M₁.Z 0)).restrict U),
      ∃ hle : z.1 ≤ d.base,
        reachableOrderEffect M₁ τ z d hle = reachableOrderEffect M₂ τ z d hle := by
  let ι := Σ I : LowerSet S, AdmissiblePath I d.base
  let S_i : ι → Set (LowerSet S × 𝒳) := fun p ↦
    {z | IsSupportedPath M₁ z (p.2.append d.lowerPath)} ∩
      {z | IsSupportedPath M₁ z (p.2.append d.upperPath)}
  have hS_meas : ∀ p : ι, MeasurableSet (S_i p) := fun _ ↦
    (measurableSet_isSupportedPath M₁ _).inter (measurableSet_isSupportedPath M₁ _)
  have hcov : U ⊆ ⋃ p : ι, S_i p := fun z hz ↦ by
    rcases hsupp z hz with ⟨α, hlo, hup⟩
    exact Set.mem_iUnion.mpr ⟨⟨z.1, α⟩, hlo, hup⟩
  refine ae_restrict_of_fin_cover hU hS_meas hcov fun ⟨I, α⟩ ↦ ?_
  have hpiece : MeasurableSet (U ∩ S_i ⟨I, α⟩) := hU.inter (hS_meas ⟨I, α⟩)
  have hup_id := QValue_identified_ae hC1₁ hMarkov₁ hC1₂ hMarkov₂ hobs
    (α.append d.upperPath) hpiece (fun _ hz ↦ hz.2.2)
  have hlo_id := QValue_identified_ae hC1₁ hMarkov₁ hC1₂ hMarkov₂ hobs
    (α.append d.lowerPath) hpiece (fun _ hz ↦ hz.2.1)
  filter_upwards [(ae_restrict_iff' hpiece).mpr (ae_of_all _ fun _ hz ↦ hz.2.1.1),
    hup_id, hlo_id] with z hzI hup hlo
  rcases z with ⟨I', x⟩; dsimp only at hzI; subst hzI
  refine ⟨α.le, ?_⟩
  rw [← hC4₁.QValue_append_diamond_sub τ (I', x) d α,
    ← hC4₂.QValue_append_diamond_sub τ (I', x) d α, hup, hlo]

/-- **Reachable two-sided diamond identification under **C4** (pointwise form):** on a positive-mass
initial atom `z` where `d` is reachable two-sided supported, `reachableOrderEffect` is
point-identified from `obsLaw`. -/
theorem support_separation_reachableOrderEffect [MeasurableSingletonClass 𝒳]
    {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hC1₁ : IsConsistent M₁) (hMarkov₁ : IsMarkovReducedState M₁)
    (hC4₁ : HasAdditiveStructuralMean M₁)
    (hC1₂ : IsConsistent M₂) (hMarkov₂ : IsMarkovReducedState M₂)
    (hC4₂ : HasAdditiveStructuralMean M₂)
    (hobs : obsLaw M₁ = obsLaw M₂) {τ : LinearExt S} (d : Diamond τ)
    {z : LowerSet S × 𝒳} (hle : z.1 ≤ d.base) (hz : (M₁.P.map (M₁.Z 0)) {z} ≠ 0)
    (hsupp : IsReachableTwoSidedSupportedDiamond M₁ z d) :
    reachableOrderEffect M₁ τ z d hle = reachableOrderEffect M₂ τ z d hle := by
  obtain ⟨_, heq⟩ := of_ae_restrict_singleton hz
    (support_separation_reachableOrderEffect_ae hC1₁ hMarkov₁ hC4₁ hC1₂ hMarkov₂ hC4₂ hobs d
      (measurableSet_singleton_state z) fun _ h ↦ by obtain rfl : _ = z := h; exact hsupp)
  exact heq

private lemma attach_map_val_eq {α β : Type*} (l : List α) (f : α → β) :
    l.attach.map (fun p ↦ f p.1) = l.map f := by
  change l.attach.map (f ∘ Subtype.val) = l.map f
  rw [← List.map_map, List.attach_map_subtype_val]

/-- **Theorem 6.8(3) (`\label{thm:support-separation-main}`,
`\label{eq:identified-full-decomposition}`, a.e. form):** under **C1**--**C4** and
`IsMarkovReducedState`, if `referencePath τ I J γ.le` is supported in `M₁` on measurable `U` and
every diamond in a swap sequence `s` from `referencePath τ I J γ.le` to `γ` is reachable two-sided
supported in `M₁` on `U`, then `M₁.QValue γ` decomposes into `causalReferenceScore` plus signed
`reachableOrderEffect`s and equals `M₂.QValue γ` `(M₁.P.map (M₁.Z 0)).restrict U`-a.e. -/
theorem support_separation_full_decomposition_ae {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hC1₁ : IsConsistent M₁) (hMarkov₁ : IsMarkovReducedState M₁)
    (hC4₁ : HasAdditiveStructuralMean M₁)
    (hC1₂ : IsConsistent M₂) (hMarkov₂ : IsMarkovReducedState M₂)
    (hC4₂ : HasAdditiveStructuralMean M₂)
    (hobs : obsLaw M₁ = obsLaw M₂) {τ : LinearExt S} {I J : LowerSet S}
    (γ : AdmissiblePath I J) (s : DiamondSwapSeq τ (referencePath τ I J γ.le) γ)
    {U : Set (LowerSet S × 𝒳)} (hU : MeasurableSet U)
    (hsupp_ref : ∀ z ∈ U, IsSupportedPath M₁ z (referencePath τ I J γ.le))
    (hsupp_swaps : ∀ p ∈ s.swaps, ∀ z ∈ U, IsReachableTwoSidedSupportedDiamond M₁ z p.1) :
    ∀ᵐ z ∂((M₁.P.map (M₁.Z 0)).restrict U),
      ∃ hz : z.1 = I,
        M₁.QValue γ z = causalReferenceScore M₁ τ z J (hz.le.trans γ.le) +
          (s.swaps.attach.map fun p ↦ (p.1.2 : ℝ) *
            reachableOrderEffect M₁ τ z p.1.1
              (hz.le.trans (s.mem_swaps_base_le p.1 p.2))).sum ∧
        M₁.QValue γ z = M₂.QValue γ z := by
  have href := support_separation_refScore_ae hC1₁ hMarkov₁ hC1₂ hMarkov₂ hobs τ γ.le hU hsupp_ref
  have hswaps : ∀ p : {p // p ∈ s.swaps}, ∀ᵐ z ∂((M₁.P.map (M₁.Z 0)).restrict U),
      ∃ hle : z.1 ≤ p.1.1.base,
        reachableOrderEffect M₁ τ z p.1.1 hle = reachableOrderEffect M₂ τ z p.1.1 hle :=
    fun p ↦ support_separation_reachableOrderEffect_ae hC1₁ hMarkov₁ hC4₁ hC1₂ hMarkov₂ hC4₂
      hobs p.1.1 hU (hsupp_swaps p.1 p.2)
  have hall : ∀ᵐ z ∂((M₁.P.map (M₁.Z 0)).restrict U),
      ∀ p : {p // p ∈ s.swaps}, ∃ hle : z.1 ≤ p.1.1.base,
        reachableOrderEffect M₁ τ z p.1.1 hle = reachableOrderEffect M₂ τ z p.1.1 hle := by
    have : Finite {p // p ∈ s.swaps} := s.swaps.finite_toSet.to_subtype
    exact ae_all_iff.mpr hswaps
  filter_upwards [(ae_restrict_iff' hU).mpr (ae_of_all _ hsupp_ref), href, hall]
    with z hz_supp ⟨_, _, href_eq⟩ hsw
  have hzI : z.1 = I := hz_supp.1
  rcases z with ⟨I', x⟩; dsimp only at hzI; subst hzI
  refine ⟨rfl, ?_, ?_⟩
  · have hdec := reference_decomposition (structuralEdgeField M₁ hC4₁ (I', x)) s
    rw [← structuralEdgeField_spec M₁ hC4₁ (I', x) γ,
      ← hC4₁.causalReferenceScore_eq_referenceScore τ (I', x) J γ.le] at hdec
    rw [hdec]; congr 1; congr 1
    rw [← attach_map_val_eq s.swaps
      (fun p ↦ (p.2 : ℝ) * diamondCurvature (structuralEdgeField M₁ hC4₁ (I', x)) p.1)]
    refine List.map_congr_left fun ⟨p, hp⟩ _ ↦ ?_
    rw [hC4₁.reachableOrderEffect_eq_diamondCurvature τ (I', x) p.1 (s.mem_swaps_base_le p hp)]
  · have hdec₁ := reference_decomposition (structuralEdgeField M₁ hC4₁ (I', x)) s
    have hdec₂ := reference_decomposition (structuralEdgeField M₂ hC4₂ (I', x)) s
    rw [← structuralEdgeField_spec M₁ hC4₁ (I', x) γ,
      ← hC4₁.causalReferenceScore_eq_referenceScore τ (I', x) J γ.le] at hdec₁
    rw [← structuralEdgeField_spec M₂ hC4₂ (I', x) γ,
      ← hC4₂.causalReferenceScore_eq_referenceScore τ (I', x) J γ.le] at hdec₂
    rw [hdec₁, hdec₂, href_eq]; congr 1; congr 1
    refine List.map_congr_left fun p hp ↦ ?_
    obtain ⟨_, hpeq⟩ := hsw ⟨p, hp⟩
    rw [← hC4₁.reachableOrderEffect_eq_diamondCurvature τ (I', x) p.1 (s.mem_swaps_base_le p hp),
      ← hC4₂.reachableOrderEffect_eq_diamondCurvature τ (I', x) p.1 (s.mem_swaps_base_le p hp),
      hpeq]

/-- **Theorem 6.8(3) (`\label{thm:support-separation-main}`,
`\label{eq:identified-full-decomposition}`, pointwise form):** on a positive-mass initial atom `z`,
if the reference path and every diamond in a swap sequence `s` from `referencePath τ z.1 J γ.le` to
`γ` are supported, then `M₁.QValue γ z` admits the exact reference-plus-order-effect decomposition
and is point-identified from `obsLaw`. -/
theorem support_separation_full_decomposition [MeasurableSingletonClass 𝒳]
    {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hC1₁ : IsConsistent M₁) (hMarkov₁ : IsMarkovReducedState M₁)
    (hC4₁ : HasAdditiveStructuralMean M₁)
    (hC1₂ : IsConsistent M₂) (hMarkov₂ : IsMarkovReducedState M₂)
    (hC4₂ : HasAdditiveStructuralMean M₂)
    (hobs : obsLaw M₁ = obsLaw M₂) {τ : LinearExt S} {z : LowerSet S × 𝒳} {J : LowerSet S}
    (γ : AdmissiblePath z.1 J) (s : DiamondSwapSeq τ (referencePath τ z.1 J γ.le) γ)
    (hz : (M₁.P.map (M₁.Z 0)) {z} ≠ 0)
    (hsupp_ref : IsSupportedPath M₁ z (referencePath τ z.1 J γ.le))
    (hsupp_swaps : ∀ p ∈ s.swaps, IsReachableTwoSidedSupportedDiamond M₁ z p.1) :
    M₁.QValue γ z = causalReferenceScore M₁ τ z J γ.le +
      (s.swaps.attach.map fun p ↦ (p.1.2 : ℝ) *
        reachableOrderEffect M₁ τ z p.1.1 (s.mem_swaps_base_le p.1 p.2)).sum ∧
    M₁.QValue γ z = M₂.QValue γ z := by
  obtain ⟨_, hdec, hid⟩ := of_ae_restrict_singleton hz
    (support_separation_full_decomposition_ae hC1₁ hMarkov₁ hC4₁ hC1₂ hMarkov₂ hC4₂ hobs γ s
      (measurableSet_singleton_state z)
      (fun _ h ↦ by obtain rfl : _ = z := h; exact hsupp_ref)
      (fun p hp _ h ↦ by obtain rfl : _ = z := h; exact hsupp_swaps p hp))
  exact ⟨hdec, hid⟩

/-- Base-coincident specialization of Theorem 6.8(3): when every diamond in `s` has base `z.1` and
is two-sided supported at `z`, the decomposition uses `localOrderEffect M₁ z p.1`. -/
theorem support_separation_full_decomposition_of_twoSided [MeasurableSingletonClass 𝒳]
    {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hC1₁ : IsConsistent M₁) (hMarkov₁ : IsMarkovReducedState M₁)
    (hC4₁ : HasAdditiveStructuralMean M₁)
    (hC1₂ : IsConsistent M₂) (hMarkov₂ : IsMarkovReducedState M₂)
    (hC4₂ : HasAdditiveStructuralMean M₂)
    (hobs : obsLaw M₁ = obsLaw M₂) {τ : LinearExt S} {z : LowerSet S × 𝒳} {J : LowerSet S}
    (γ : AdmissiblePath z.1 J) (s : DiamondSwapSeq τ (referencePath τ z.1 J γ.le) γ)
    (hz : (M₁.P.map (M₁.Z 0)) {z} ≠ 0)
    (hsupp_ref : IsSupportedPath M₁ z (referencePath τ z.1 J γ.le))
    (hsupp_swaps : ∀ p ∈ s.swaps, IsTwoSidedSupportedDiamond M₁ z p.1) :
    M₁.QValue γ z = causalReferenceScore M₁ τ z J γ.le +
      (s.swaps.map fun p ↦ (p.2 : ℝ) * localOrderEffect M₁ z p.1).sum ∧
    M₁.QValue γ z = M₂.QValue γ z := by
  obtain ⟨hdec, hid⟩ := support_separation_full_decomposition hC1₁ hMarkov₁ hC4₁
    hC1₂ hMarkov₂ hC4₂ hobs γ s hz hsupp_ref (fun p hp ↦ (hsupp_swaps p hp).to_reachable)
  refine ⟨?_, hid⟩
  rw [hdec]; congr 1; congr 1
  rw [← attach_map_val_eq s.swaps (fun p ↦ (p.2 : ℝ) * localOrderEffect M₁ z p.1)]
  refine List.map_congr_left fun ⟨p, hp⟩ _ ↦ ?_
  rw [reachableOrderEffect_of_base_eq M₁ τ z p.1 (hsupp_swaps p hp).1]

end SupportSeparation

/-! ### Corollary 6.9: Identification of the Optimal Policy on a Supported Class -/

section OptimalPolicyIdentification

variable {S 𝒳 : Type*} [PartialOrder S] [Fintype S] [MeasurableSpace S]
  [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳]

omit [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳] in
/-- Finiteness of the horizon-`H` bounded admissible path class $\Gamma_H(I)$. -/
theorem boundedFrom_finite [Finite S] (H : ℕ) (I : LowerSet S) :
    Finite (AdmissiblePath.BoundedFrom H I) := by
  let _ := Fintype.ofFinite S
  infer_instance

omit [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳] in
/-- The empty admissible path as an element of `AdmissiblePath.BoundedFrom H I`. -/
def AdmissiblePath.BoundedFrom.nil (H : ℕ) (I : LowerSet S) :
    AdmissiblePath.BoundedFrom H I :=
  ⟨I, ⟨AdmissiblePath.nil I, Nat.zero_le H⟩⟩

omit [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳] in
/-- Nonemptiness of `AdmissiblePath.BoundedFrom H I`. -/
theorem boundedFrom_nonempty (H : ℕ) (I : LowerSet S) :
    Nonempty (AdmissiblePath.BoundedFrom H I) :=
  ⟨AdmissiblePath.BoundedFrom.nil H I⟩

/-- Nonemptiness of the finite-horizon argmax set `optimalBoundedPaths M z H`. -/
theorem optimalBoundedPaths_nonempty (M : LongitudinalCausalModel S 𝒳)
    (z : LowerSet S × 𝒳) (H : ℕ) :
    (optimalBoundedPaths M z H).Nonempty := by
  have hne : (Finset.univ : Finset (AdmissiblePath.BoundedFrom H z.1)).Nonempty :=
    ⟨AdmissiblePath.BoundedFrom.nil H z.1, Finset.mem_univ _⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ
    (fun q : AdmissiblePath.BoundedFrom H z.1 ↦ M.QValue q.2.1 z) hne
  exact ⟨p, fun q ↦ hp q (Finset.mem_univ q)⟩

/-- If `M₁` and `M₂` assign identical `QValue` to every candidate path in `Γ_H(z.1)`, then their
argmax sets `optimalBoundedPaths` coincide. -/
lemma optimalBoundedPaths_eq_of_QValue_eq {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    {z : LowerSet S × 𝒳} {H : ℕ}
    (hQ : ∀ p : AdmissiblePath.BoundedFrom H z.1, M₁.QValue p.2.1 z = M₂.QValue p.2.1 z) :
    optimalBoundedPaths M₁ z H = optimalBoundedPaths M₂ z H := by
  ext p; simp only [mem_optimalBoundedPaths_iff]
  exact forall_congr' fun q ↦ by rw [hQ q, hQ p]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳] in
/-- Deterministic `τ`-index action key encoding a bounded path from `I` as a list in
`Fin (Fintype.card S)`. -/
def boundedFromKey (τ : LinearExt S) {H : ℕ} {I : LowerSet S}
    (p : AdmissiblePath.BoundedFrom H I) : List (Fin (Fintype.card S)) :=
  p.2.1.actions.map τ.toEquiv.symm

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳] in
/-- Injectivity of `boundedFromKey`: distinct paths from the same initial ideal `I` have distinct
`τ`-index action lists. -/
lemma boundedFromKey_injective (τ : LinearExt S) {H : ℕ} {I : LowerSet S} :
    Function.Injective (boundedFromKey τ (H := H) (I := I)) := by
  rintro ⟨J₁, ⟨γ₁, _⟩⟩ ⟨J₂, ⟨γ₂, _⟩⟩ hkey
  have hacts : γ₁.actions = γ₂.actions :=
    List.map_injective_iff.mpr τ.toEquiv.symm.injective hkey
  have hJ : J₁ = J₂ := by rw [← γ₁.end_eq, hacts, γ₂.end_eq]
  subst hJ; cases AdmissiblePath.ext hacts; rfl

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳] in
/-- Canonical deterministic `τ`-lexicographic linear order on `AdmissiblePath.BoundedFrom H I`
for tie-breaking among optimal policies. -/
@[instance_reducible]
noncomputable def tauLexLinearOrder (τ : LinearExt S) (H : ℕ) (I : LowerSet S) :
    LinearOrder (AdmissiblePath.BoundedFrom H I) :=
  LinearOrder.lift' (boundedFromKey τ) (boundedFromKey_injective τ)

/-- Deterministic tie-breaking selector picking the least maximizer in `optimalBoundedPaths M z H`
with respect to an arbitrary deterministic `LinearOrder` on `AdmissiblePath.BoundedFrom H z.1`. -/
noncomputable def optimalPolicyOfOrder (M : LongitudinalCausalModel S 𝒳) (H : ℕ)
    (z : LowerSet S × 𝒳) (ord : LinearOrder (AdmissiblePath.BoundedFrom H z.1)) :
    AdmissiblePath.BoundedFrom H z.1 := by
  classical
  let _ : LinearOrder (AdmissiblePath.BoundedFrom H z.1) := ord
  have hfin : (Finset.univ.filter fun p ↦ p ∈ optimalBoundedPaths M z H).Nonempty := by
    obtain ⟨p, hp⟩ := optimalBoundedPaths_nonempty M z H
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  exact (Finset.univ.filter fun p ↦ p ∈ optimalBoundedPaths M z H).min' hfin

/-- `optimalPolicyOfOrder` always belongs to `optimalBoundedPaths M z H`. -/
theorem optimalPolicyOfOrder_mem (M : LongitudinalCausalModel S 𝒳) (H : ℕ)
    (z : LowerSet S × 𝒳) (ord : LinearOrder (AdmissiblePath.BoundedFrom H z.1)) :
    optimalPolicyOfOrder M H z ord ∈ optimalBoundedPaths M z H := by
  classical
  let _ : LinearOrder (AdmissiblePath.BoundedFrom H z.1) := ord
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

/-- `optimalPolicyOfOrder` is the `ord`-minimum among all elements of
`optimalBoundedPaths M z H`. -/
theorem optimalPolicyOfOrder_le (M : LongitudinalCausalModel S 𝒳) (H : ℕ)
    (z : LowerSet S × 𝒳) (ord : LinearOrder (AdmissiblePath.BoundedFrom H z.1))
    {q : AdmissiblePath.BoundedFrom H z.1} (hq : q ∈ optimalBoundedPaths M z H) :
    @LE.le _ ord.toLE (optimalPolicyOfOrder M H z ord) q := by
  classical
  let _ : LinearOrder (AdmissiblePath.BoundedFrom H z.1) := ord
  exact Finset.min'_le _ q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)

/-- Canonical deterministic optimal policy $\pi^\star(z)$ (`\label{eq:identified-optimal-policy}`)
selecting the `τ`-lexicographically smallest maximizer in `optimalBoundedPaths M z H`. -/
noncomputable def optimalPolicy (τ : LinearExt S) (M : LongitudinalCausalModel S 𝒳)
    (H : ℕ) (z : LowerSet S × 𝒳) : AdmissiblePath.BoundedFrom H z.1 :=
  optimalPolicyOfOrder M H z (tauLexLinearOrder τ H z.1)

/-- The canonical deterministic optimal policy belongs to the finite-horizon argmax set. -/
theorem optimalPolicy_mem_optimalBoundedPaths (τ : LinearExt S)
    (M : LongitudinalCausalModel S 𝒳) (H : ℕ) (z : LowerSet S × 𝒳) :
    optimalPolicy τ M H z ∈ optimalBoundedPaths M z H :=
  optimalPolicyOfOrder_mem M H z (tauLexLinearOrder τ H z.1)

/-- Among all optimal bounded paths, `optimalPolicy τ M H z` has the lexicographically smallest
`τ`-index action list. -/
theorem optimalPolicy_key_le (τ : LinearExt S) (M : LongitudinalCausalModel S 𝒳)
    (H : ℕ) (z : LowerSet S × 𝒳) {q : AdmissiblePath.BoundedFrom H z.1}
    (hq : q ∈ optimalBoundedPaths M z H) :
    boundedFromKey τ (optimalPolicy τ M H z) ≤ boundedFromKey τ q :=
  optimalPolicyOfOrder_le M H z (tauLexLinearOrder τ H z.1) hq

private lemma optimalPolicyOfOrder_eq_of_set_eq {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    {H : ℕ} {z : LowerSet S × 𝒳} (ord : LinearOrder (AdmissiblePath.BoundedFrom H z.1))
    (hset : optimalBoundedPaths M₁ z H = optimalBoundedPaths M₂ z H) :
    optimalPolicyOfOrder M₁ H z ord = optimalPolicyOfOrder M₂ H z ord := by
  let _ : LinearOrder (AdmissiblePath.BoundedFrom H z.1) := ord
  exact le_antisymm
    (optimalPolicyOfOrder_le M₁ H z ord (hset.symm ▸ optimalPolicyOfOrder_mem M₂ H z ord))
    (optimalPolicyOfOrder_le M₂ H z ord (hset ▸ optimalPolicyOfOrder_mem M₁ H z ord))

/-- **Corollary 6.9 (`\label{cor:policy-main}`, `\label{eq:identified-optimal-policy}`, a.e.
form):** under **C1**--**C4** and `IsMarkovReducedState`, on any measurable set `U` where every
bounded candidate path from `z.1` has supported reference path and a diamond-swap rewrite using
reachable two-sided supported diamonds in `M₁`, both `optimalBoundedPaths` and `optimalPolicy`
(indeed, every deterministic tie-breaking selector `optimalPolicyOfOrder`) agree between
observationally equivalent models `M₁, M₂` `(M₁.P.map (M₁.Z 0)).restrict U`-a.e. -/
theorem optimal_policy_identified_ae {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hC1₁ : IsConsistent M₁) (hMarkov₁ : IsMarkovReducedState M₁)
    (hC4₁ : HasAdditiveStructuralMean M₁)
    (hC1₂ : IsConsistent M₂) (hMarkov₂ : IsMarkovReducedState M₂)
    (hC4₂ : HasAdditiveStructuralMean M₂)
    (hobs : obsLaw M₁ = obsLaw M₂) (τ : LinearExt S) (H : ℕ)
    {U : Set (LowerSet S × 𝒳)} (hU : MeasurableSet U)
    (hsupp : ∀ z ∈ U, ∀ p : AdmissiblePath.BoundedFrom H z.1,
      IsSupportedPath M₁ z (referencePath τ z.1 p.1 p.2.1.le) ∧
      ∃ s : DiamondSwapSeq τ (referencePath τ z.1 p.1 p.2.1.le) p.2.1,
        ∀ q ∈ s.swaps, IsReachableTwoSidedSupportedDiamond M₁ z q.1) :
    ∀ᵐ z ∂((M₁.P.map (M₁.Z 0)).restrict U),
      optimalBoundedPaths M₁ z H = optimalBoundedPaths M₂ z H ∧
      optimalPolicy τ M₁ H z = optimalPolicy τ M₂ H z ∧
      ∀ ord : LinearOrder (AdmissiblePath.BoundedFrom H z.1),
        optimalPolicyOfOrder M₁ H z ord = optimalPolicyOfOrder M₂ H z ord := by
  classical
  let ι := Σ I : LowerSet S, Finset (Diamond τ)
  let reachSet (I : LowerSet S) (d : Diamond τ) : Set (LowerSet S × 𝒳) :=
    ⋃ α : AdmissiblePath I d.base,
      {z | IsSupportedPath M₁ z (α.append d.lowerPath)} ∩
      {z | IsSupportedPath M₁ z (α.append d.upperPath)}
  have hreach_meas : ∀ I d, MeasurableSet (reachSet I d) := fun _ _ ↦
    MeasurableSet.iUnion fun _ ↦
      (measurableSet_isSupportedPath M₁ _).inter (measurableSet_isSupportedPath M₁ _)
  let S_i : ι → Set (LowerSet S × 𝒳) := fun ⟨I, D⟩ ↦
    (Prod.fst ⁻¹' {I}) ∩
      (⋂ p : AdmissiblePath.BoundedFrom H I,
        {z | IsSupportedPath M₁ z (referencePath τ I p.1 p.2.1.le)}) ∩
      (⋂ d : Diamond τ, if d ∈ D then reachSet I d else (reachSet I d)ᶜ)
  have hS_meas : ∀ idx : ι, MeasurableSet (S_i idx) := fun ⟨I, D⟩ ↦ by
    refine ((measurable_fst .of_discrete).inter (MeasurableSet.iInter fun _ ↦
      measurableSet_isSupportedPath M₁ _)).inter (MeasurableSet.iInter fun d ↦ ?_)
    split_ifs
    · exact hreach_meas I d
    · exact (hreach_meas I d).compl
  have hcov : U ⊆ ⋃ idx : ι, S_i idx := fun z hz ↦ by
    let D : Finset (Diamond τ) :=
      Finset.univ.filter fun d ↦ IsReachableTwoSidedSupportedDiamond M₁ z d
    refine Set.mem_iUnion.mpr ⟨⟨z.1, D⟩, ⟨rfl, ?_⟩, ?_⟩
    · exact Set.mem_iInter.mpr fun p ↦ (hsupp z hz p).1
    · refine Set.mem_iInter.mpr fun d ↦ ?_
      by_cases hd : d ∈ D
      · rw [ite_eq_left hd]
        rcases (Finset.mem_filter.mp hd).2 with ⟨α, hlo, hup⟩
        exact Set.mem_iUnion.mpr ⟨α, hlo, hup⟩
      · rw [ite_eq_right hd]
        rintro hmem
        rcases Set.mem_iUnion.mp hmem with ⟨α, hlo, hup⟩
        exact hd (Finset.mem_filter.mpr ⟨Finset.mem_univ d, α, hlo, hup⟩)
  refine ae_restrict_of_fin_cover hU hS_meas hcov fun ⟨I, D⟩ ↦ ?_
  have hpiece : MeasurableSet (U ∩ S_i ⟨I, D⟩) := hU.inter (hS_meas ⟨I, D⟩)
  have href_all : ∀ p : AdmissiblePath.BoundedFrom H I,
      ∀ᵐ z ∂((M₁.P.map (M₁.Z 0)).restrict (U ∩ S_i ⟨I, D⟩)),
        ∃ hle : z.1 ≤ p.1,
          causalReferenceScore M₁ τ z p.1 hle =
            gFormulaValue M₁ (referencePath τ I p.1 p.2.1.le) z ∧
          causalReferenceScore M₁ τ z p.1 hle =
            causalReferenceScore M₂ τ z p.1 hle := fun p ↦
    support_separation_refScore_ae hC1₁ hMarkov₁ hC1₂ hMarkov₂ hobs τ p.2.1.le hpiece
      fun _ hz ↦ Set.mem_iInter.mp hz.2.1.2 p
  have hd_all : ∀ d : {d : Diamond τ // d ∈ D},
      ∀ᵐ z ∂((M₁.P.map (M₁.Z 0)).restrict (U ∩ S_i ⟨I, D⟩)),
        ∃ hle : z.1 ≤ d.1.base,
          reachableOrderEffect M₁ τ z d.1 hle = reachableOrderEffect M₂ τ z d.1 hle := fun d ↦
    support_separation_reachableOrderEffect_ae hC1₁ hMarkov₁ hC4₁ hC1₂ hMarkov₂ hC4₂ hobs d.1
      hpiece fun z hz ↦ by
        have hI : z.1 = I := hz.2.1.1
        rcases z with ⟨I', x⟩; dsimp only at hI; subst hI
        have hd_mem := Set.mem_iInter.mp hz.2.2 d.1
        rw [ite_eq_left d.2] at hd_mem
        exact Set.mem_iUnion.mp hd_mem
  filter_upwards [(ae_restrict_iff' hpiece).mpr (ae_of_all _ fun z hz ↦ hz),
    ae_all_iff.mpr href_all, ae_all_iff.mpr hd_all] with z ⟨hzU, hzS⟩ href hd
  have hI : z.1 = I := hzS.1.1
  rcases z with ⟨I', x⟩; dsimp only at hI; subst hI
  have hQ : ∀ p : AdmissiblePath.BoundedFrom H (I', x).1,
      M₁.QValue p.2.1 (I', x) = M₂.QValue p.2.1 (I', x) := fun p ↦ by
    obtain ⟨_, s, hs⟩ := hsupp (I', x) hzU p
    have hdec₁ := reference_decomposition (structuralEdgeField M₁ hC4₁ (I', x)) s
    have hdec₂ := reference_decomposition (structuralEdgeField M₂ hC4₂ (I', x)) s
    rw [← structuralEdgeField_spec M₁ hC4₁ (I', x) p.2.1,
      ← hC4₁.causalReferenceScore_eq_referenceScore τ (I', x) p.1 p.2.1.le] at hdec₁
    rw [← structuralEdgeField_spec M₂ hC4₂ (I', x) p.2.1,
      ← hC4₂.causalReferenceScore_eq_referenceScore τ (I', x) p.1 p.2.1.le] at hdec₂
    obtain ⟨_, _, hrefp⟩ := href p
    rw [hdec₁, hdec₂, hrefp]; congr 1; congr 1
    refine List.map_congr_left fun q hq ↦ ?_
    have hqD : q.1 ∈ D := by
      by_contra hnot
      have hnot_mem := Set.mem_iInter.mp hzS.2 q.1
      rw [ite_eq_right hnot] at hnot_mem
      rcases hs q hq with ⟨α, hlo, hup⟩
      exact hnot_mem (Set.mem_iUnion.mpr ⟨α, hlo, hup⟩)
    obtain ⟨_, hdeq⟩ := hd ⟨q.1, hqD⟩
    rw [← hC4₁.reachableOrderEffect_eq_diamondCurvature τ (I', x) q.1 (s.mem_swaps_base_le q hq),
      ← hC4₂.reachableOrderEffect_eq_diamondCurvature τ (I', x) q.1 (s.mem_swaps_base_le q hq),
      hdeq]
  have hset := optimalBoundedPaths_eq_of_QValue_eq (z := (I', x)) hQ
  exact ⟨hset, optimalPolicyOfOrder_eq_of_set_eq _ hset,
    fun ord ↦ optimalPolicyOfOrder_eq_of_set_eq ord hset⟩

/-- **Corollary 6.9 (`\label{cor:policy-main}`, `\label{eq:identified-optimal-policy}`, pointwise
form):** on any positive-mass initial atom `z`, if every candidate path in `Γ_H(z.1)` has supported
reference path and a diamond-swap rewrite using reachable two-sided supported diamonds, then
`optimalBoundedPaths` and the deterministic optimal policy `optimalPolicy τ · H z` are
point-identified from `obsLaw`. -/
theorem optimal_policy_identified [MeasurableSingletonClass 𝒳]
    {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hC1₁ : IsConsistent M₁) (hMarkov₁ : IsMarkovReducedState M₁)
    (hC4₁ : HasAdditiveStructuralMean M₁)
    (hC1₂ : IsConsistent M₂) (hMarkov₂ : IsMarkovReducedState M₂)
    (hC4₂ : HasAdditiveStructuralMean M₂)
    (hobs : obsLaw M₁ = obsLaw M₂) (τ : LinearExt S) (H : ℕ)
    {z : LowerSet S × 𝒳} (hz : (M₁.P.map (M₁.Z 0)) {z} ≠ 0)
    (hsupp : ∀ p : AdmissiblePath.BoundedFrom H z.1,
      IsSupportedPath M₁ z (referencePath τ z.1 p.1 p.2.1.le) ∧
      ∃ s : DiamondSwapSeq τ (referencePath τ z.1 p.1 p.2.1.le) p.2.1,
        ∀ q ∈ s.swaps, IsReachableTwoSidedSupportedDiamond M₁ z q.1) :
    optimalBoundedPaths M₁ z H = optimalBoundedPaths M₂ z H ∧
      optimalPolicy τ M₁ H z = optimalPolicy τ M₂ H z ∧
      ∀ ord : LinearOrder (AdmissiblePath.BoundedFrom H z.1),
        optimalPolicyOfOrder M₁ H z ord = optimalPolicyOfOrder M₂ H z ord :=
  of_ae_restrict_singleton hz
    (optimal_policy_identified_ae hC1₁ hMarkov₁ hC4₁ hC1₂ hMarkov₂ hC4₂ hobs τ H
      (measurableSet_singleton_state z) fun _ h ↦ by obtain rfl : _ = z := h; exact hsupp)

end OptimalPolicyIdentification

end Papers.arxiv_2604_26472
