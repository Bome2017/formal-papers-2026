module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Ji, Xiaoquan Xu, "Compact localization
   and co-sobriety of Smyth power spaces", arXiv:2610.14446, https://arxiv.org/abs/2610.14446v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Hyperspace.Vietoris
public import Papers.arxiv_2610_14446.SmythSobrietyAndSubspaces
public import Mathlib.Topology.Metrizable.Basic

/-!
# Compact Hausdorff Carriers via the Full Vietoris Hyperspace

This module formalizes Section 4 (*Compact Hausdorff carriers*) of Wei Ji and Xiaoquan Xu,
*"Compact localization and co-sobriety of Smyth power spaces"* (`arXiv:2610.14446`), under
standard Lean axioms. It gives the direct full-Vietoris argument for the first Smyth iterate
`SmythPowerSpace` without invoking compact localization or preservation of stable compactness.

## Main declarations

- `Papers.arxiv_2610_14446.smythEquivNonemptyCompacts`,
  `Papers.arxiv_2610_14446.continuous_smythEquivNonemptyCompacts_symm`: canonical bijection
  between `SmythPowerSpace C` and `NonemptyCompacts C` for $T_1$ spaces $C$, with continuity of
  the inverse map from the full Vietoris topology to the coarser upper Vietoris topology.
- `Papers.arxiv_2610_14446.compactSpace_t2Space_nonemptyCompacts` (`lem:vietoris-compact`):
  compactness and Hausdorffness of `NonemptyCompacts C` for compact Hausdorff `C`.
- `Papers.arxiv_2610_14446.isClosed_smythEquivNonemptyCompacts_image`
  (`lem:family-vietoris-closed`): every compact saturated subset of `SmythPowerSpace C` for $T_2$
  `C` has closed image in `NonemptyCompacts C`.
- `Papers.arxiv_2610_14446.kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_compact_t2`,
  `Papers.arxiv_2610_14446.coSoberSpace_smythPowerSpace_of_compact_t2`
  (`thm:compact-Hausdorff`, `eq:union-generator`): for compact Hausdorff `C`, every
  $k$-irreducible family in `SmythPowerSpace C` is the principal saturation of its union, so
  `SmythPowerSpace C` is co-sober.
- In `Papers.arxiv_2610_14446`:
  `kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_forall_isCompactSaturated_t2`,
  `coSoberSpace_smythPowerSpace_of_forall_isCompactSaturated_t2` (`cor:first-general`):
  extension to spaces whose compact saturated subspaces are Hausdorff.
- `Papers.arxiv_2610_14446.kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_isK1HausdorffSpace`,
  `Papers.arxiv_2610_14446.coSoberSpace_smythPowerSpace_of_isK1HausdorffSpace` (`cor:first-k1`):
  first-iterate co-sobriety and union-generator characterization for $k_1$-Hausdorff spaces.
- In `Papers.arxiv_2610_14446`:
  `kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_t2Space_direct`,
  `coSoberSpace_smythPowerSpace_of_t2Space_direct`,
  `kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_metrizableSpace_direct`,
  `coSoberSpace_smythPowerSpace_of_metrizableSpace_direct`
  (`rem:first-direct`): direct first-iterate union-generator and co-sobriety results for
  Hausdorff and metrizable spaces.
-/

public section

namespace Papers.arxiv_2610_14446

open Filter Function Set Topology TopologicalSpace

/-! ### 1. Canonical bijection with the full Vietoris hyperspace -/

section VietorisComparison

/-- For any $T_1$ space `C`, every nonempty compact subset is saturated, yielding a canonical
bijection between `SmythPowerSpace C` and the full Vietoris hyperspace `NonemptyCompacts C`. -/
def smythEquivNonemptyCompacts {C : Type*} [TopologicalSpace C] [T1Space C] :
    SmythPowerSpace C ≃ NonemptyCompacts C where
  toFun K := ⟨⟨K.carrier, K.mem_family.2.isCompact⟩, K.mem_family.1⟩
  invFun K := ⟨(K : Set C),
    mem_nonemptyCompactSaturateds_iff_isCompact.mpr ⟨K.nonempty, K.isCompact⟩⟩
  left_inv _ := UpperVietorisSpace.ext rfl
  right_inv _ := NonemptyCompacts.ext rfl

/-- Coercion formula for `smythEquivNonemptyCompacts`. -/
@[simp]
theorem smythEquivNonemptyCompacts_apply_coe {C : Type*} [TopologicalSpace C] [T1Space C]
    (K : SmythPowerSpace C) :
    ((smythEquivNonemptyCompacts K : NonemptyCompacts C) : Set C) = K.carrier := by
  rfl

/-- Carrier formula for `(smythEquivNonemptyCompacts (C := C)).symm`. -/
@[simp]
theorem smythEquivNonemptyCompacts_symm_apply_carrier {C : Type*} [TopologicalSpace C]
    [T1Space C] (K : NonemptyCompacts C) :
    ((smythEquivNonemptyCompacts (C := C)).symm K).carrier = (K : Set C) := by
  rfl

/-- The full Vietoris topology on `NonemptyCompacts C` is finer than the upper Vietoris topology
on `SmythPowerSpace C`, so `(smythEquivNonemptyCompacts (C := C)).symm` is continuous. -/
theorem continuous_smythEquivNonemptyCompacts_symm {C : Type*} [TopologicalSpace C] [T1Space C] :
    Continuous (smythEquivNonemptyCompacts (C := C)).symm := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨U, hUo, rfl⟩
  have hpre : (smythEquivNonemptyCompacts (C := C)).symm ⁻¹' UpperVietorisSpace.upperBox U =
      NonemptyCompacts.vietorisUpper U := by
    ext K
    rw [mem_preimage, UpperVietorisSpace.mem_upperBox_iff,
      smythEquivNonemptyCompacts_symm_apply_carrier, NonemptyCompacts.mem_vietorisUpper_iff]
  rw [hpre]
  exact NonemptyCompacts.isOpen_vietorisUpper hUo

/-! ### 2. Compactness, Hausdorffness, and closedness of compact saturated families
(`lem:vietoris-compact`, `lem:family-vietoris-closed`) -/

/-- (`lem:vietoris-compact`, Michael): if `C` is compact Hausdorff, then its full Vietoris
hyperspace `NonemptyCompacts C` is compact Hausdorff. -/
theorem compactSpace_t2Space_nonemptyCompacts {C : Type*} [TopologicalSpace C]
    [CompactSpace C] [T2Space C] :
    CompactSpace (NonemptyCompacts C) ∧ T2Space (NonemptyCompacts C) :=
  ⟨inferInstance, inferInstance⟩

/-- (`lem:family-vietoris-closed`): if `C` is Hausdorff (in particular, compact Hausdorff) and
`𝒜` is compact saturated in `SmythPowerSpace C`, then its image in the full Vietoris hyperspace
`NonemptyCompacts C` is closed. -/
theorem isClosed_smythEquivNonemptyCompacts_image {C : Type*} [TopologicalSpace C] [T2Space C]
    {𝒜 : Set (SmythPowerSpace C)} (h𝒜 : IsCompactSaturated 𝒜) :
    IsClosed ((smythEquivNonemptyCompacts (C := C)) '' 𝒜) := by
  classical
  let e := smythEquivNonemptyCompacts (C := C)
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro F hF
  have hFnot : e.symm F ∉ 𝒜 := fun hmem ↦ hF ⟨e.symm F, hmem, e.apply_symm_apply F⟩
  have hsep : ∀ K : 𝒜, ∃ V W : Set C, IsOpen V ∧ IsOpen W ∧ K.1.carrier ⊆ V ∧
      (∃ x ∈ (F : Set C), x ∈ W) ∧ Disjoint V W := by
    intro K
    have hnsub : ¬ ((F : Set C) ⊆ K.1.carrier) := by
      intro hsub
      have hsp : e.symm F ⤳ K.1 :=
        smyth_specializes_iff.mpr (by simpa [e] using hsub)
      exact hFnot (h𝒜.stableUnderGeneralization hsp K.2)
    obtain ⟨x, hxF, hxK⟩ := not_subset.mp hnsub
    have hpt : ∀ y : K.1.carrier, ∃ O N : Set C, IsOpen O ∧ IsOpen N ∧ y.1 ∈ O ∧ x ∈ N ∧
        Disjoint O N := by
      intro y
      have hyx : y.1 ≠ x := fun heq ↦ hxK (heq ▸ y.2)
      exact t2_separation hyx
    choose O N hOo hNo hyO hxN hdisj using hpt
    have hKcov : K.1.carrier ⊆ ⋃ y : K.1.carrier, O y := fun y hy ↦
      mem_iUnion.mpr ⟨⟨y, hy⟩, hyO ⟨y, hy⟩⟩
    obtain ⟨s, hs⟩ := K.1.mem_family.2.isCompact.elim_finite_subcover
      (fun y : K.1.carrier ↦ O y) hOo hKcov
    refine ⟨⋃ y ∈ s, O y, ⋂ y ∈ s, N y, isOpen_biUnion fun y _ ↦ hOo y,
      isOpen_biInter_finset fun y _ ↦ hNo y, hs, ⟨x, hxF, mem_iInter₂.mpr fun y _ ↦ hxN y⟩, ?_⟩
    rw [disjoint_left]
    intro z hzV hzW
    obtain ⟨y, hys, hzO⟩ := mem_iUnion₂.mp hzV
    exact (hdisj y).le_bot ⟨hzO, mem_iInter₂.mp hzW y hys⟩
  choose V W hVo hWo hKV hxW hdisj using hsep
  have h𝒜cov : 𝒜 ⊆ ⋃ K : 𝒜, (UpperVietorisSpace.upperBox (V K) : Set (SmythPowerSpace C)) :=
    fun K hK ↦ mem_iUnion.mpr ⟨⟨K, hK⟩, UpperVietorisSpace.mem_upperBox_iff.mpr (hKV ⟨K, hK⟩)⟩
  obtain ⟨t, ht⟩ := h𝒜.isCompact.elim_finite_subcover
    (fun K : 𝒜 ↦ (UpperVietorisSpace.upperBox (V K) : Set (SmythPowerSpace C)))
    (fun K ↦ UpperVietorisSpace.isOpen_upperBox (hVo K)) h𝒜cov
  refine ⟨⋂ K ∈ t, NonemptyCompacts.vietorisLower (W K), ?_, ?_, ?_⟩
  · intro M hM ⟨L, hL𝒜, hLM⟩
    obtain ⟨K, hKt, hLK⟩ := mem_iUnion₂.mp (ht hL𝒜)
    have hMW : M ∈ NonemptyCompacts.vietorisLower (W K) := mem_iInter₂.mp hM K hKt
    rw [NonemptyCompacts.mem_vietorisLower_iff] at hMW
    obtain ⟨z, hzM, hzW⟩ := hMW
    have hzL : z ∈ L.carrier := by
      simpa [e, ← hLM] using hzM
    exact (hdisj K).le_bot ⟨UpperVietorisSpace.mem_upperBox_iff.mp hLK hzL, hzW⟩
  · exact isOpen_biInter_finset fun K _ ↦ NonemptyCompacts.isOpen_vietorisLower (hWo K)
  · refine mem_iInter₂.mpr fun K _ ↦ NonemptyCompacts.mem_vietorisLower_iff.mpr ?_
    obtain ⟨x, hxF, hxWK⟩ := hxW K
    exact ⟨x, hxF, hxWK⟩

end VietorisComparison

/-! ### 3. Direct Vietoris proof for compact Hausdorff carriers
(`thm:compact-Hausdorff`, `eq:union-generator`) -/

section CompactHausdorffDirect

private lemma eq_or_mem_of_isKIrreducible_biUnion_finset {X ι : Type*} [TopologicalSpace X]
    {G : Set X} (hG : IsKIrreducible G) {s : Finset ι} {F : ι → Set X}
    (hF : ∀ i ∈ s, F i ∈ nonemptyCompactSaturateds X) (heq : G = ⋃ i ∈ s, F i) :
    ∃ i ∈ s, G = F i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at heq
    exact absurd heq hG.nonempty.ne_empty
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert] at heq
    by_cases hs : s.Nonempty
    · have hrest : (⋃ i ∈ s, F i) ∈ nonemptyCompactSaturateds X := by
        obtain ⟨b, hb⟩ := hs
        refine ⟨(hF b (Finset.mem_insert_of_mem hb)).1.mono (subset_biUnion_of_mem hb),
          ⟨s.isCompact_biUnion fun i hi ↦ (hF i (Finset.mem_insert_of_mem hi)).2.isCompact, ?_⟩⟩
        exact stableUnderGeneralization_iUnion _ fun i ↦
          stableUnderGeneralization_iUnion _ fun hi ↦
            (hF i (Finset.mem_insert_of_mem hi)).2.stableUnderGeneralization
      rcases hG.2 (hF a (Finset.mem_insert_self a s)) hrest heq with hGa | hGs
      · exact ⟨a, Finset.mem_insert_self a s, hGa⟩
      · obtain ⟨i, his, hGi⟩ := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) hGs
        exact ⟨i, Finset.mem_insert_of_mem his, hGi⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] at heq
      exact ⟨a, Finset.mem_insert_self a ∅, heq⟩

/-- (`thm:compact-Hausdorff`, `eq:union-generator`): if `C` is compact Hausdorff and `𝒜` is
$k$-irreducible in `SmythPowerSpace C`, then `𝒜` is the principal saturation of its union
`smythUnion C ⟨𝒜, h𝒜.nonempty, h𝒜.isCompactSaturated⟩`. -/
theorem kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_compact_t2
    {C : Type*} [TopologicalSpace C] [CompactSpace C] [T2Space C]
    {𝒜 : Set (SmythPowerSpace C)} (h𝒜 : IsKIrreducible 𝒜) :
    𝒜 = nhdsKer ({smythUnion C ⟨𝒜, h𝒜.nonempty, h𝒜.isCompactSaturated⟩} :
      Set (SmythPowerSpace C)) := by
  classical
  let D : SmythPowerSpace C := smythUnion C ⟨𝒜, h𝒜.nonempty, h𝒜.isCompactSaturated⟩
  have hDcar : D.carrier = ⋃ K ∈ 𝒜, K.carrier := smythUnion_carrier _
  have hDmem : D ∈ 𝒜 := by
    by_contra hDnot
    let φ := smythEquivNonemptyCompacts (C := C)
    have hφ_closed : IsClosed (φ '' 𝒜) :=
      isClosed_smythEquivNonemptyCompacts_image h𝒜.isCompactSaturated
    have hφD_not : φ D ∈ (φ '' 𝒜)ᶜ := fun ⟨K, hK, hKD⟩ ↦ hDnot (φ.injective hKD ▸ hK)
    obtain ⟨B, hB_basis, hD_B, hB_sub⟩ :=
      NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis.exists_subset_of_mem_open
        hφD_not hφ_closed.isOpen_compl
    obtain ⟨r, _, U, hUo, rfl⟩ := (NonemptyCompacts.mem_vietorisBasicBasis_iff).mp hB_basis
    rw [NonemptyCompacts.mem_vietorisBasic_iff] at hD_B
    have hUcov : D.carrier ⊆ ⋃ i, U i := by
      simpa [φ] using hD_B.1
    have hUne : ∀ i : Fin r, (D.carrier ∩ U i).Nonempty := fun i ↦ by
      simpa [φ] using hD_B.2 i
    let 𝒜i : Fin r → Set (SmythPowerSpace C) := fun i ↦ {K ∈ 𝒜 | Disjoint K.carrier (U i)}
    have h𝒜_eq : 𝒜 = ⋃ i : Fin r, 𝒜i i := by
      refine Subset.antisymm (fun K hK ↦ ?_) (iUnion_subset fun i K hKi ↦ hKi.1)
      have hK_not : φ K ∉ NonemptyCompacts.vietorisBasic U := fun hKB ↦
        hB_sub hKB ⟨K, hK, rfl⟩
      rw [NonemptyCompacts.mem_vietorisBasic_iff] at hK_not
      have hKD : K.carrier ⊆ D.carrier := hDcar ▸ subset_biUnion_of_mem hK
      have hsubU : ((φ K : NonemptyCompacts C) : Set C) ⊆ ⋃ i, U i := by
        simpa [φ] using hKD.trans hUcov
      have hnot_all : ¬ ∀ i, (((φ K : NonemptyCompacts C) : Set C) ∩ U i).Nonempty :=
        fun hall ↦ hK_not ⟨hsubU, hall⟩
      push Not at hnot_all
      obtain ⟨i, hi⟩ := hnot_all
      refine mem_iUnion.mpr ⟨i, hK, disjoint_iff_inter_eq_empty.mpr ?_⟩
      simpa [φ] using hi
    have h𝒜i_cs : ∀ i : Fin r, IsCompactSaturated (𝒜i i) := by
      intro i
      have himg : φ '' 𝒜i i = (φ '' 𝒜) ∩ (NonemptyCompacts.vietorisLower (U i))ᶜ := by
        ext M
        simp only [mem_image, mem_inter_iff, mem_compl_iff,
          NonemptyCompacts.mem_vietorisLower_iff, not_nonempty_iff_eq_empty]
        constructor
        · rintro ⟨K, ⟨hK, hdisj⟩, rfl⟩
          exact ⟨⟨K, hK, rfl⟩, by simpa [φ] using hdisj.inter_eq⟩
        · rintro ⟨⟨K, hK, rfl⟩, hemp⟩
          refine ⟨K, ⟨hK, disjoint_iff_inter_eq_empty.mpr ?_⟩, rfl⟩
          simpa [φ] using hemp
      have hφi_closed : IsClosed (φ '' 𝒜i i) :=
        himg ▸ hφ_closed.inter (NonemptyCompacts.isOpen_vietorisLower (hUo i)).isClosed_compl
      have hcomp_NC : CompactSpace (NonemptyCompacts C) :=
        (compactSpace_t2Space_nonemptyCompacts (C := C)).1
      have hφi_comp : IsCompact (φ '' 𝒜i i) := hφi_closed.isCompact
      have h𝒜i_pre : 𝒜i i = φ.symm '' (φ '' 𝒜i i) := (φ.symm_image_image (𝒜i i)).symm
      have h𝒜i_comp : IsCompact (𝒜i i) :=
        h𝒜i_pre ▸ hφi_comp.image continuous_smythEquivNonemptyCompacts_symm
      refine ⟨h𝒜i_comp, fun K₁ K₂ hsp hK₁ ↦ ?_⟩
      have hsub : K₂.carrier ⊆ K₁.carrier := smyth_specializes_iff.mp hsp
      exact ⟨h𝒜.isCompactSaturated.stableUnderGeneralization hsp hK₁.1, hK₁.2.mono_left hsub⟩
    let s : Finset (Fin r) := Finset.univ.filter fun i ↦ (𝒜i i).Nonempty
    have h𝒜_fin : 𝒜 = ⋃ i ∈ s, 𝒜i i := by
      rw [h𝒜_eq]
      refine Subset.antisymm (iUnion_subset fun i K hKi ↦ ?_)
        (iUnion₂_subset fun i _ ↦ subset_iUnion 𝒜i i)
      exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨K, hKi⟩⟩) hKi
    have hs_mem : ∀ i ∈ s, 𝒜i i ∈ nonemptyCompactSaturateds (SmythPowerSpace C) :=
      fun i hi ↦ ⟨(Finset.mem_filter.mp hi).2, h𝒜i_cs i⟩
    obtain ⟨j, -, h𝒜_eq_j⟩ := eq_or_mem_of_isKIrreducible_biUnion_finset h𝒜 hs_mem h𝒜_fin
    obtain ⟨x, hxD, hxUj⟩ := hUne j
    rw [hDcar] at hxD
    obtain ⟨K, hK𝒜, hxK⟩ := mem_iUnion₂.mp hxD
    have hK_disj : Disjoint K.carrier (U j) := (h𝒜_eq_j ▸ hK𝒜).2
    exact hK_disj.le_bot ⟨hxK, hxUj⟩
  refine Subset.antisymm (fun K hK ↦ ?_) (fun K hK ↦ ?_)
  · exact smyth_mem_nhdsKer_singleton_iff.mpr (hDcar ▸ subset_biUnion_of_mem hK)
  · have hsp : K ⤳ D := smyth_specializes_iff.mpr (smyth_mem_nhdsKer_singleton_iff.mp hK)
    exact h𝒜.isCompactSaturated.stableUnderGeneralization hsp hDmem

/-- (`thm:compact-Hausdorff`, co-sobriety): for every compact Hausdorff space `C`,
`SmythPowerSpace C` is co-sober. -/
theorem coSoberSpace_smythPowerSpace_of_compact_t2
    {C : Type*} [TopologicalSpace C] [CompactSpace C] [T2Space C] :
    CoSoberSpace (SmythPowerSpace C) :=
  ⟨fun {𝒜} h𝒜 ↦ ⟨smythUnion C ⟨𝒜, h𝒜.nonempty, h𝒜.isCompactSaturated⟩,
    kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_compact_t2 h𝒜⟩⟩

end CompactHausdorffDirect

/-! ### 4. First-iterate consequences (`cor:first-general`, `cor:first-k1`, `rem:first-direct`) -/

section FirstIterateConsequences

/-- (`cor:first-general`): for any space `X` (in particular, any $T_0$-space) whose compact
saturated subspaces are all Hausdorff, every $k$-irreducible family in `SmythPowerSpace X`
equals the principal saturation of its union. -/
theorem kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_forall_isCompactSaturated_t2
    {X : Type*} [TopologicalSpace X]
    (hK : ∀ ⦃K : Set X⦄, IsCompactSaturated K → T2Space K)
    {𝒜 : Set (SmythPowerSpace X)} (h𝒜 : IsKIrreducible 𝒜) :
    𝒜 = nhdsKer ({smythUnion X ⟨𝒜, h𝒜.nonempty, h𝒜.isCompactSaturated⟩} :
      Set (SmythPowerSpace X)) := by
  let D : SmythPowerSpace X := smythUnion X ⟨𝒜, h𝒜.nonempty, h𝒜.isCompactSaturated⟩
  have hDne : Nonempty D.carrier := D.mem_family.1.to_subtype
  have hDcomp : CompactSpace D.carrier := isCompact_iff_compactSpace.mp D.mem_family.2.isCompact
  have hDt2 : T2Space D.carrier := hK D.mem_family.2
  have hDcar : D.carrier = ⋃ K ∈ 𝒜, K.carrier := smythUnion_carrier _
  let S : Set (SmythPowerSpace X) := nhdsKer ({D} : Set (SmythPowerSpace X))
  have hSsat : StableUnderGeneralization S :=
    (nhdsKer_singleton_mem_nonemptyCompactSaturateds D).2.stableUnderGeneralization
  have h𝒜S : 𝒜 ⊆ S := fun K hK𝒜 ↦
    smyth_mem_nhdsKer_singleton_iff.mpr (hDcar ▸ subset_biUnion_of_mem hK𝒜)
  let e : SmythPowerSpace D.carrier ≃ₜ S := principalSmythHomeomorph D
  let 𝒜D : Set (SmythPowerSpace D.carrier) := e ⁻¹' ((↑) ⁻¹' 𝒜 : Set S)
  have h𝒜D : IsKIrreducible 𝒜D :=
    e.isKIrreducible_preimage.mpr
      (isKIrreducible_preimage_of_stableUnderGeneralization hSsat h𝒜 h𝒜S)
  have h𝒜D_eq := kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_compact_t2 h𝒜D
  let Dtop : SmythPowerSpace D.carrier :=
    ⟨Set.univ, univ_nonempty, isCompactSaturated_iff_isCompact.mpr isCompact_univ⟩
  have hDtop_mem : Dtop ∈ 𝒜D := by
    rw [h𝒜D_eq, smyth_mem_nhdsKer_singleton_iff]
    intro x _
    have hxD : x.1 ∈ ⋃ K ∈ 𝒜, K.carrier := hDcar ▸ x.2
    obtain ⟨K, hK𝒜, hxK⟩ := mem_iUnion₂.mp hxD
    let KD : SmythPowerSpace D.carrier := e.symm ⟨K, h𝒜S hK𝒜⟩
    have hKD_mem : KD ∈ 𝒜D := by
      change (e (e.symm ⟨K, h𝒜S hK𝒜⟩)).1 ∈ 𝒜
      simpa using hK𝒜
    have hxKD : x ∈ KD.carrier := by
      dsimp only [KD, e]
      rw [principalSmythHomeomorph_symm_apply_carrier]
      exact hxK
    exact mem_smythUnion_iff.mpr ⟨KD, hKD_mem, hxKD⟩
  have heDtop : (e Dtop).1 = D := by
    apply UpperVietorisSpace.ext
    rw [principalSmythHomeomorph_apply_carrier]
    exact Subtype.coe_image_univ D.carrier
  have hDmem : D ∈ 𝒜 := heDtop ▸ hDtop_mem
  refine Subset.antisymm h𝒜S fun K hKS ↦ ?_
  have hsp : K ⤳ D := smyth_specializes_iff.mpr (smyth_mem_nhdsKer_singleton_iff.mp hKS)
  exact h𝒜.isCompactSaturated.stableUnderGeneralization hsp hDmem

/-- (`cor:first-general`, co-sobriety): if every compact saturated subspace of `X` is Hausdorff,
then `SmythPowerSpace X` is co-sober. -/
theorem coSoberSpace_smythPowerSpace_of_forall_isCompactSaturated_t2
    {X : Type*} [TopologicalSpace X]
    (hK : ∀ ⦃K : Set X⦄, IsCompactSaturated K → T2Space K) :
    CoSoberSpace (SmythPowerSpace X) :=
  ⟨fun {𝒜} h𝒜 ↦ ⟨smythUnion X ⟨𝒜, h𝒜.nonempty, h𝒜.isCompactSaturated⟩,
    kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_forall_isCompactSaturated_t2 hK h𝒜⟩⟩

/-- (`cor:first-k1`): if `X` is $k_1$-Hausdorff, then every $k$-irreducible family in
`SmythPowerSpace X` is the principal saturation of its union. -/
theorem kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_isK1HausdorffSpace
    {X : Type*} [TopologicalSpace X] [IsK1HausdorffSpace X]
    {𝒜 : Set (SmythPowerSpace X)} (h𝒜 : IsKIrreducible 𝒜) :
    𝒜 = nhdsKer ({smythUnion X ⟨𝒜, h𝒜.nonempty, h𝒜.isCompactSaturated⟩} :
      Set (SmythPowerSpace X)) :=
  kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_forall_isCompactSaturated_t2
    (fun _ hK ↦ IsK1HausdorffSpace.t2Space_of_isCompact hK.isCompact) h𝒜

/-- (`cor:first-k1`, co-sobriety): if `X` is $k_1$-Hausdorff, then `SmythPowerSpace X` is
co-sober. -/
theorem coSoberSpace_smythPowerSpace_of_isK1HausdorffSpace
    {X : Type*} [TopologicalSpace X] [IsK1HausdorffSpace X] :
    CoSoberSpace (SmythPowerSpace X) :=
  ⟨fun {𝒜} h𝒜 ↦ ⟨smythUnion X ⟨𝒜, h𝒜.nonempty, h𝒜.isCompactSaturated⟩,
    kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_isK1HausdorffSpace h𝒜⟩⟩

/-- (`rem:first-direct`, Hausdorff union-generator case): for every Hausdorff space `X`, every
$k$-irreducible family in `SmythPowerSpace X` is the principal saturation of its union directly
from `kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_isK1HausdorffSpace`, independently of
compact localization and stable compactness. -/
theorem kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_t2Space_direct
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {𝒜 : Set (SmythPowerSpace X)} (h𝒜 : IsKIrreducible 𝒜) :
    𝒜 = nhdsKer ({smythUnion X ⟨𝒜, h𝒜.nonempty, h𝒜.isCompactSaturated⟩} :
      Set (SmythPowerSpace X)) :=
  have : IsK1HausdorffSpace X := isK1HausdorffSpace_of_t2Space
  kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_isK1HausdorffSpace h𝒜

/-- (`rem:first-direct`, Hausdorff case): for every Hausdorff space `X`, `SmythPowerSpace X` is
co-sober directly from `coSoberSpace_smythPowerSpace_of_isK1HausdorffSpace`, independently of
compact localization and stable compactness. -/
theorem coSoberSpace_smythPowerSpace_of_t2Space_direct
    {X : Type*} [TopologicalSpace X] [T2Space X] :
    CoSoberSpace (SmythPowerSpace X) :=
  have : IsK1HausdorffSpace X := isK1HausdorffSpace_of_t2Space
  coSoberSpace_smythPowerSpace_of_isK1HausdorffSpace

/-- (`rem:first-direct`, metrizable union-generator case): for every metrizable space `X`,
every $k$-irreducible family in `SmythPowerSpace X` is the principal saturation of its union
directly from `kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_isK1HausdorffSpace`, independently
of compact localization and stable compactness. -/
theorem kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_metrizableSpace_direct
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    {𝒜 : Set (SmythPowerSpace X)} (h𝒜 : IsKIrreducible 𝒜) :
    𝒜 = nhdsKer ({smythUnion X ⟨𝒜, h𝒜.nonempty, h𝒜.isCompactSaturated⟩} :
      Set (SmythPowerSpace X)) :=
  kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_t2Space_direct h𝒜

/-- (`rem:first-direct`, metrizable case): for every metrizable space `X`, `SmythPowerSpace X`
is co-sober directly from `coSoberSpace_smythPowerSpace_of_isK1HausdorffSpace`, independently of
compact localization and stable compactness. -/
theorem coSoberSpace_smythPowerSpace_of_metrizableSpace_direct
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X] :
    CoSoberSpace (SmythPowerSpace X) :=
  coSoberSpace_smythPowerSpace_of_t2Space_direct

end FirstIterateConsequences

end Papers.arxiv_2610_14446
