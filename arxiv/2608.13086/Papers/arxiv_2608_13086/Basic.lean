module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqiang Yang, Nada Wu, "Axioms of
   Continuous Separation", arXiv:2608.13086, https://arxiv.org/abs/2608.13086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13086.Defs
public import Papers.arxiv_2608_13086.OptVietoris

/-!
# Basic Properties of Continuous Separation Axioms

This module formalizes Section 2 of Yang and Wu ("Axioms of Continuous Separation", §2): the
implications $CT_4 \Rightarrow CT_3 \Rightarrow CT_2 \Rightarrow CT_1$ and $CT_i \Rightarrow T_i$,
the equivalence $CT_1 \iff T_1$ (`T_1-is-CT1`), clopen restriction and union continuity
(`cap-cup`), and invariance under clopen subspaces (`clopen-subspace`). Continuous extensions
and topological sum permanence are formalized in `Extensions.lean` and `SumPermanence.lean`.

## Main declarations

- `Papers.arxiv_2608_13086.ct4Space_to_ct3Space`, `ct3Space_to_ct2Space`,
  `ct2Space_to_ct1Space`, `ct1Space_to_t1Space`, `ct2Space_to_t2Space`,
  `ct3Space_to_regularSpace`, `ct4Space_to_normalSpace`, `ct1Space_iff_t1Space`: hierarchy and
  classical separation implications (`T_1-is-CT1`).
- `Papers.arxiv_2608_13086.restrictClopen`, `continuous_restrictClopen`,
  `continuous_vietorisUnion`, `OptVietorisCloseds.iUnion`,
  `OptVietorisCloseds.continuous_iUnion`, `extractCloseds`, `continuous_extractCloseds`: clopen
  restriction and union continuity (`cap-cup`).
- `Papers.arxiv_2608_13086.closedEmbPushOpt`, `continuous_closedEmbPushOpt`,
  `ct1Space_of_isClopen`, `ct2Space_of_isClopen`, `ct3Space_of_isClopen`,
  `ct4Space_of_isClopen`: clopen permanence (`clopen-subspace`).

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - §2 (L207): `ct4Space_to_ct3Space`..`ct4Space_to_normalSpace`.
  - Theorem `T_1-is-CT1` (L211–221): `ct1Space_of_t1Space`, `ct1Space_iff_t1Space`.
  - Lemma `cap-cup` (L226–248): `continuous_restrictClopen`, `continuous_vietorisUnion`.
  - Theorem `clopen-subspace` (L277–283): `ct1Space_of_isClopen`..`ct4Space_of_isClopen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13086

open Filter Function Set TopologicalSpace Topology

/-! ### Hierarchy and Classical Separation Implications -/

section Implications

/-- Every $CT_4$-space is $CT_3$. -/
theorem ct4Space_to_ct3Space (X : Type*) [TopologicalSpace X] [T1Space X] [h : CT4Space X] :
    CT3Space X := by
  simp only [ct4Space_iff, isCT4Map_iff] at h
  simp only [ct3Space_iff, isCT3Map_iff]
  obtain ⟨φ, hcont, hsep⟩ := h
  let incl : T3Pairs X → T4Pairs X := fun p ↦ ⟨p.1, t3Pairs_subset_t4Pairs p.2⟩
  refine ⟨φ ∘ incl, hcont.comp (continuous_subtype_val.subtype_mk _), fun p ↦ hsep (incl p)⟩

/-- Every $CT_3$-space is $CT_2$. -/
theorem ct3Space_to_ct2Space (X : Type*) [TopologicalSpace X] [T1Space X] [h : CT3Space X] :
    CT2Space X := by
  simp only [ct3Space_iff, isCT3Map_iff] at h
  simp only [ct2Space_iff, isCT2Map_iff]
  obtain ⟨φ, hcont, hsep⟩ := h
  let incl : T2Pairs X → T3Pairs X := fun p ↦ ⟨p.1, t2Pairs_subset_t3Pairs p.2⟩
  refine ⟨φ ∘ incl, hcont.comp (continuous_subtype_val.subtype_mk _), fun p ↦ hsep (incl p)⟩

/-- Every $CT_2$-space is $CT_1$. -/
theorem ct2Space_to_ct1Space (X : Type*) [TopologicalSpace X] [T1Space X] [h : CT2Space X] :
    CT1Space X := by
  simp only [ct2Space_iff_offDiag, isCT2MapOffDiag_iff] at h
  simp only [ct1Space_iff, isCT1Map_iff]
  obtain ⟨φ, hcont, hsep⟩ := h
  refine ⟨φ, hcont, fun p ↦ ?_⟩
  obtain ⟨hcov, hp1, hp2⟩ := hsep p
  refine ⟨hp1, hp2, ?_, ?_⟩
  · have hmem : p.1.1 ∈ ((φ p).1 : Set X) ∪ (φ p).2 := hcov ▸ Set.mem_univ _
    exact (Set.mem_union _ _ _).mp hmem |>.resolve_left hp1
  · have hmem : p.1.2 ∈ ((φ p).1 : Set X) ∪ (φ p).2 := hcov ▸ Set.mem_univ _
    exact (Set.mem_union _ _ _).mp hmem |>.resolve_right hp2

/-- Every $CT_1$-space is $T_1$. -/
theorem ct1Space_to_t1Space (X : Type*) [TopologicalSpace X] [h : CT1Space X] : T1Space X := by
  simp only [ct1Space_iff, isCT1Map_iff] at h
  obtain ⟨φ, -, hsep⟩ := h
  refine ⟨fun x ↦ ?_⟩
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  have hne : y ≠ x := by simpa using hy
  let p : offDiag X := ⟨(y, x), mem_offDiag_iff.mpr hne⟩
  obtain ⟨hyn, -, -, hxin⟩ := hsep p
  refine ⟨((φ p).1 : Set X)ᶜ, ?_, (φ p).1.isClosed.isOpen_compl, hyn⟩
  intro z hz hzx
  simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_singleton_iff] at hz hzx
  exact hz (hzx ▸ hxin)

/-- Every $CT_2$-space is $T_2$. -/
theorem ct2Space_to_t2Space (X : Type*) [TopologicalSpace X] [T1Space X] [h : CT2Space X] :
    T2Space X := by
  simp only [ct2Space_iff_offDiag, isCT2MapOffDiag_iff] at h
  obtain ⟨φ, -, hsep⟩ := h
  refine ⟨fun x y hxy ↦ ?_⟩
  let p : offDiag X := ⟨(x, y), mem_offDiag_iff.mpr hxy⟩
  obtain ⟨hcov, hx, hy⟩ := hsep p
  refine ⟨((φ p).1 : Set X)ᶜ, ((φ p).2 : Set X)ᶜ,
    (φ p).1.isClosed.isOpen_compl, (φ p).2.isClosed.isOpen_compl,
    hx, hy, ?_⟩
  rw [Set.disjoint_iff]
  intro z ⟨hz1, hz2⟩
  have hmem : z ∈ ((φ p).1 : Set X) ∪ (φ p).2 := hcov ▸ Set.mem_univ _
  rcases hmem with hz | hz
  · exact hz1 hz
  · exact hz2 hz

/-- Every $CT_3$-space is regular (and hence $T_3$). -/
theorem ct3Space_to_regularSpace (X : Type*) [TopologicalSpace X] [T1Space X] [h : CT3Space X] :
    RegularSpace X := by
  simp only [ct3Space_iff_pointClosed, isCT3MapPoint_iff] at h
  obtain ⟨φ, -, hsep⟩ := h
  refine ⟨fun {B} {x} hB hx ↦ ?_⟩
  by_cases hBne : B.Nonempty
  · let q : pointClosed X :=
      ⟨(x, VietorisCloseds.ofNonemptyCloseds ⟨⟨B, hB⟩, hBne⟩), mem_pointClosed_iff.mpr hx⟩
    obtain ⟨hcov, hx1, hdisj⟩ := hsep q
    rw [Filter.disjoint_iff]
    refine ⟨((φ q).2 : Set X)ᶜ, (φ q).2.isClosed.isOpen_compl.mem_nhdsSet.mpr ?_,
      ((φ q).1 : Set X)ᶜ, (φ q).1.isClosed.isOpen_compl.mem_nhds hx1, ?_⟩
    · intro b hb
      exact Set.disjoint_left.mp hdisj hb
    · refine Set.disjoint_left.mpr fun y hy2 hy1 ↦ ?_
      have hmem : y ∈ ((φ q).1 : Set X) ∪ (φ q).2 := hcov ▸ Set.mem_univ _
      rcases hmem with hy1' | hy2'
      · exact hy1 hy1'
      · exact hy2 hy2'
  · rw [Set.not_nonempty_iff_eq_empty] at hBne
    subst hBne
    simp

/-- Every $CT_4$-space is normal (and hence $T_4$). -/
theorem ct4Space_to_normalSpace (X : Type*) [TopologicalSpace X] [T1Space X] [h : CT4Space X] :
    NormalSpace X := by
  simp only [ct4Space_iff, isCT4Map_iff] at h
  obtain ⟨φ, -, hsep⟩ := h
  refine ⟨fun s t hs ht hdisj ↦ ?_⟩
  by_cases hsne : s.Nonempty
  · by_cases htne : t.Nonempty
    · let p : T4Pairs X :=
        ⟨(VietorisCloseds.ofNonemptyCloseds ⟨⟨s, hs⟩, hsne⟩,
          VietorisCloseds.ofNonemptyCloseds ⟨⟨t, ht⟩, htne⟩), mem_t4Pairs_iff.mpr hdisj⟩
      obtain ⟨hcov, hd1, hd2⟩ := hsep p
      refine ⟨((φ p).1 : Set X)ᶜ, ((φ p).2 : Set X)ᶜ,
        (φ p).1.isClosed.isOpen_compl, (φ p).2.isClosed.isOpen_compl,
        fun x hx ↦ Set.disjoint_left.mp hd1 hx,
        fun x hx ↦ Set.disjoint_left.mp hd2 hx, ?_⟩
      rw [Set.disjoint_iff]
      intro x ⟨hx1, hx2⟩
      have hmem : x ∈ ((φ p).1 : Set X) ∪ (φ p).2 := hcov ▸ Set.mem_univ _
      rcases hmem with hx1' | hx2'
      · exact hx1 hx1'
      · exact hx2 hx2'
    · rw [Set.not_nonempty_iff_eq_empty] at htne
      subst htne
      exact ⟨Set.univ, ∅, isOpen_univ, isOpen_empty, Set.subset_univ _, Set.Subset.refl _,
        Set.disjoint_empty _⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hsne
    subst hsne
    exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, Set.Subset.refl _, Set.subset_univ _,
      Set.empty_disjoint _⟩

/-- Theorem `T_1-is-CT1`: Every $T_1$-space is $CT_1$, via $(x, y) \mapsto (\{y\}, \{x\})$. -/
theorem ct1Space_of_t1Space {X : Type*} [TopologicalSpace X] [T1Space X] : CT1Space X := by
  simp only [ct1Space_iff, isCT1Map_iff]
  refine ⟨fun p ↦ (VietorisCloseds.singleton p.1.2, VietorisCloseds.singleton p.1.1),
    (VietorisCloseds.continuous_singleton.comp
      (continuous_snd.comp continuous_subtype_val)).prodMk
      (VietorisCloseds.continuous_singleton.comp (continuous_fst.comp continuous_subtype_val)),
    fun p ↦ ?_⟩
  have hp : p.1.1 ≠ p.1.2 := mem_offDiag_iff.mp p.2
  simp [VietorisCloseds.mem_singleton, hp, hp.symm]

/-- Theorem `T_1-is-CT1`: A topological space is $CT_1$ if and only if it is $T_1$. -/
theorem ct1Space_iff_t1Space {X : Type*} [TopologicalSpace X] : CT1Space X ↔ T1Space X :=
  ⟨fun h ↦ @ct1Space_to_t1Space X _ h, fun h ↦ @ct1Space_of_t1Space X _ h⟩

end Implications

/-! ### Restriction and Union Continuity (`cap-cup`) -/

section CapCup

/-- Restriction map $A \mapsto A \cap Y$ from $\mathrm{Cld}(X)$ to $\mathrm{Cld}^*(Y)$ for a
clopen subspace $Y \subseteq X$. -/
noncomputable def restrictClopen {X : Type*} [TopologicalSpace X] {Y : Set X}
    (_ : IsClopen Y) (A : VietorisCloseds X) : OptVietorisCloseds Y :=
  OptVietorisCloseds.ofIsClosed (A.isClosed.preimage continuous_subtype_val)

@[simp]
theorem coe_restrictClopen {X : Type*} [TopologicalSpace X] {Y : Set X} (hY : IsClopen Y)
    (A : VietorisCloseds X) :
    (restrictClopen hY A : Set Y) = (Subtype.val : Y → X) ⁻¹' (A : Set X) :=
  OptVietorisCloseds.coe_ofIsClosed _

/-- Lemma `cap-cup` (first part): for any clopen subspace $Y \subseteq X$, the restriction map
$A \mapsto A \cap Y$ from $\mathrm{Cld}(X)$ to $\mathrm{Cld}^*(Y)$ is continuous. -/
theorem continuous_restrictClopen {X : Type*} [TopologicalSpace X] {Y : Set X}
    (hY : IsClopen Y) : Continuous (restrictClopen hY) := by
  rw [OptVietorisCloseds.continuous_iff_upper_lower]
  intro V hV
  have hV_open : IsOpen ((Subtype.val : Y → X) '' V) :=
    hY.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV
  constructor
  · have hpre : restrictClopen hY ⁻¹' OptVietorisCloseds.upperOpen V =
        NonemptyCloseds.VietorisSubspace.upperOpen ((Subtype.val '' V) ∪ Yᶜ) := by
      ext A
      simp only [Set.mem_preimage, OptVietorisCloseds.mem_upperOpen_iff, coe_restrictClopen,
        NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff]
      constructor
      · intro hsub x hxA
        by_cases hxY : x ∈ Y
        · left
          exact ⟨⟨x, hxY⟩, hsub hxA, rfl⟩
        · right
          exact hxY
      · rintro hsub ⟨x, hxY⟩ hxA
        rcases hsub hxA with ⟨⟨y, hyY⟩, hyV, rfl⟩ | hxYn
        · exact hyV
        · exact absurd hxY hxYn
    rw [hpre]
    exact NonemptyCloseds.VietorisSubspace.isOpen_upperOpen
      (hV_open.union hY.isClosed.isOpen_compl)
  · have hpre : restrictClopen hY ⁻¹' OptVietorisCloseds.lowerOpen V =
        NonemptyCloseds.VietorisSubspace.lowerOpen (Subtype.val '' V) := by
      ext A
      simp only [Set.mem_preimage, OptVietorisCloseds.mem_lowerOpen_iff, coe_restrictClopen,
        NonemptyCloseds.VietorisSubspace.mem_lowerOpen_iff]
      constructor
      · rintro ⟨⟨x, hxY⟩, hxA, hxV⟩
        exact ⟨x, hxA, ⟨⟨x, hxY⟩, hxV, rfl⟩⟩
      · rintro ⟨x, hxA, ⟨⟨y, hyY⟩, hyV, rfl⟩⟩
        exact ⟨⟨y, hyY⟩, hxA, hyV⟩
    rw [hpre]
    exact NonemptyCloseds.VietorisSubspace.isOpen_lowerOpen hV_open

/-- Lemma `cap-cup` (second part): the binary union map $\cup : \mathrm{Cld}(X)^2 \to
\mathrm{Cld}(X)$ is continuous. -/
theorem continuous_vietorisUnion {X : Type*} [TopologicalSpace X] :
    Continuous (fun p : VietorisCloseds X × VietorisCloseds X ↦ p.1 ⊔ p.2) :=
  continuous_sup

/-- Finite indexed union on `OptVietorisCloseds X`. -/
noncomputable def OptVietorisCloseds.iUnion {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (f : ι → OptVietorisCloseds X) : OptVietorisCloseds X :=
  OptVietorisCloseds.ofIsClosed (isClosed_iUnion_of_finite fun i ↦ (f i).isClosed)

@[simp]
theorem OptVietorisCloseds.coe_iUnion {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (f : ι → OptVietorisCloseds X) :
    (OptVietorisCloseds.iUnion f : Set X) = ⋃ i, (f i : Set X) :=
  OptVietorisCloseds.coe_ofIsClosed _

/-- Finite indexed union into `OptVietorisCloseds X` preserves continuity. -/
theorem OptVietorisCloseds.continuous_iUnion {ι Z X : Type*} [Finite ι] [TopologicalSpace Z]
    [TopologicalSpace X] {f : ι → Z → OptVietorisCloseds X}
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun z ↦ OptVietorisCloseds.iUnion (fun i ↦ f i z)) := by
  rw [OptVietorisCloseds.continuous_iff_upper_lower]
  intro V hV
  constructor
  · have hpre : (fun z ↦ OptVietorisCloseds.iUnion (fun i ↦ f i z)) ⁻¹'
        OptVietorisCloseds.upperOpen V = ⋂ i, (f i) ⁻¹' OptVietorisCloseds.upperOpen V := by
      ext z
      simp [Set.iUnion_subset_iff]
    rw [hpre]
    exact isOpen_iInter_of_finite fun i ↦ (OptVietorisCloseds.isOpen_upperOpen hV).preimage (hf i)
  · have hpre : (fun z ↦ OptVietorisCloseds.iUnion (fun i ↦ f i z)) ⁻¹'
        OptVietorisCloseds.lowerOpen V = ⋃ i, (f i) ⁻¹' OptVietorisCloseds.lowerOpen V := by
      ext z
      simp [Set.iUnion_inter]
    rw [hpre]
    exact isOpen_iUnion fun i ↦ (OptVietorisCloseds.isOpen_lowerOpen hV).preimage (hf i)

/-- Extract `VietorisCloseds X` from a map into `OptVietorisCloseds X` whose values are
everywhere nonempty. -/
noncomputable def extractCloseds {Z X : Type*} [TopologicalSpace X]
    (g : Z → OptVietorisCloseds X) (hg : ∀ z, (g z : Set X).Nonempty)
    (z : Z) : VietorisCloseds X :=
  VietorisCloseds.ofNonemptyCloseds ⟨⟨g z, (g z).isClosed⟩, hg z⟩

@[simp]
theorem coe_extractCloseds {Z X : Type*} [TopologicalSpace X]
    (g : Z → OptVietorisCloseds X) (hg : ∀ z, (g z : Set X).Nonempty) (z : Z) :
    (extractCloseds g hg z : Set X) = g z :=
  VietorisCloseds.coe_ofNonemptyCloseds _

/-- Pulling back a continuous everywhere-nonempty map through `OptVietorisCloseds.ofCloseds`
yields a continuous map into `VietorisCloseds X`. -/
theorem continuous_extractCloseds {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    {g : Z → OptVietorisCloseds X} (hcont : Continuous g)
    (hg : ∀ z, (g z : Set X).Nonempty) :
    Continuous (extractCloseds g hg) := by
  have hcomp : OptVietorisCloseds.ofCloseds ∘ extractCloseds g hg = g := by
    ext1 z
    exact OptVietorisCloseds.ext (by simp)
  rw [← hcomp] at hcont
  exact OptVietorisCloseds.isOpenEmbedding_ofCloseds.isEmbedding.continuous_iff.mpr hcont

end CapCup

/-! ### Clopen Subspace Permanence (`clopen-subspace`) -/

section ClopenSubspace

private def closedEmbPushCloseds {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {e : Y → X} (he : Topology.IsClosedEmbedding e) (A : VietorisCloseds Y) :
    VietorisCloseds X :=
  VietorisCloseds.ofNonemptyCloseds
    ⟨⟨e '' (A : Set Y), he.isClosed_iff_image_isClosed.mp A.isClosed⟩, A.nonempty.image e⟩

private lemma coe_closedEmbPushCloseds {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {e : Y → X} (he : Topology.IsClosedEmbedding e) (A : VietorisCloseds Y) :
    (closedEmbPushCloseds he A : Set X) = e '' (A : Set Y) :=
  rfl

private lemma continuous_closedEmbPushCloseds {Y X : Type*} [TopologicalSpace Y]
    [TopologicalSpace X] {e : Y → X} (he : Topology.IsClosedEmbedding e) :
    Continuous (closedEmbPushCloseds he) := by
  rw [NonemptyCloseds.VietorisSubspace.isTopologicalBasis_splitOpen.continuous_iff]
  rintro _ ⟨k, U₀, U, hU₀, hU, rfl⟩
  have hpre : closedEmbPushCloseds he ⁻¹'
        NonemptyCloseds.VietorisSubspace.splitOpen U₀ U =
      NonemptyCloseds.VietorisSubspace.splitOpen (e ⁻¹' U₀) (fun i ↦ e ⁻¹' U i) := by
    ext A
    simp only [Set.mem_preimage, NonemptyCloseds.VietorisSubspace.mem_splitOpen_iff,
      coe_closedEmbPushCloseds, Set.image_subset_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
    constructor
    · rintro ⟨x, ⟨y, hyA, rfl⟩, hxU⟩
      exact ⟨y, hyA, hxU⟩
    · rintro ⟨y, hyA, hyU⟩
      exact ⟨e y, ⟨y, hyA, rfl⟩, hyU⟩
  rw [hpre]
  exact NonemptyCloseds.VietorisSubspace.isOpen_splitOpen (hU₀.preimage he.continuous)
    (fun i ↦ (hU i).preimage he.continuous)

/-- Pushforward of `OptVietorisCloseds Y` into `OptVietorisCloseds X` along a closed embedding. -/
noncomputable def closedEmbPushOpt {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {e : Y → X} (he : Topology.IsClosedEmbedding e) (B : OptVietorisCloseds Y) :
    OptVietorisCloseds X :=
  OptVietorisCloseds.ofIsClosed (he.isClosed_iff_image_isClosed.mp B.isClosed)

@[simp]
theorem coe_closedEmbPushOpt {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {e : Y → X} (he : Topology.IsClosedEmbedding e) (B : OptVietorisCloseds Y) :
    (closedEmbPushOpt he B : Set X) = e '' (B : Set Y) :=
  OptVietorisCloseds.coe_ofIsClosed _

/-- Pushforward along a closed embedding is continuous on `OptVietorisCloseds`. -/
theorem continuous_closedEmbPushOpt {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {e : Y → X} (he : Topology.IsClosedEmbedding e) :
    Continuous (closedEmbPushOpt he) := by
  rw [OptVietorisCloseds.continuous_iff_upper_lower]
  intro V hV
  constructor
  · have hpre : closedEmbPushOpt he ⁻¹' OptVietorisCloseds.upperOpen V =
        OptVietorisCloseds.upperOpen (e ⁻¹' V) := by
      ext B
      simp [Set.image_subset_iff]
    rw [hpre]
    exact OptVietorisCloseds.isOpen_upperOpen (hV.preimage he.continuous)
  · have hpre : closedEmbPushOpt he ⁻¹' OptVietorisCloseds.lowerOpen V =
        OptVietorisCloseds.lowerOpen (e ⁻¹' V) := by
      ext B
      simp only [Set.mem_preimage, OptVietorisCloseds.mem_lowerOpen_iff, coe_closedEmbPushOpt]
      constructor
      · rintro ⟨x, ⟨y, hyB, rfl⟩, hxV⟩; exact ⟨y, hyB, hxV⟩
      · rintro ⟨y, hyB, hyV⟩; exact ⟨e y, ⟨y, hyB, rfl⟩, hyV⟩
    rw [hpre]
    exact OptVietorisCloseds.isOpen_lowerOpen (hV.preimage he.continuous)

private lemma restrict_clopen_sep {α X : Type*} [TopologicalSpace α] [TopologicalSpace X]
    {Y : Set X} (hY : IsClopen Y)
    {sep : α → VietorisCloseds X × VietorisCloseds X} (hsep_cont : Continuous sep)
    {p₁ p₂ : α → VietorisCloseds Y}
    (hsep : ∀ a,
      ((sep a).1 : Set X) ∪ (sep a).2 = Set.univ ∧
        Disjoint (Subtype.val '' (p₁ a : Set Y)) (sep a).1 ∧
        Disjoint (Subtype.val '' (p₂ a : Set Y)) (sep a).2) :
    ∃ ψ : α → VietorisCloseds Y × VietorisCloseds Y,
      Continuous ψ ∧
      ∀ a, ((ψ a).1 : Set Y) ∪ (ψ a).2 = Set.univ ∧
        Disjoint (p₁ a : Set Y) (ψ a).1 ∧ Disjoint (p₂ a : Set Y) (ψ a).2 := by
  let comp : α → OptVietorisCloseds Y × OptVietorisCloseds Y := fun a ↦
    (restrictClopen hY (sep a).1, restrictClopen hY (sep a).2)
  have hcomp_cont : Continuous comp :=
    ((continuous_restrictClopen hY).prodMap (continuous_restrictClopen hY)).comp hsep_cont
  have hne1 : ∀ a, ((comp a).1 : Set Y).Nonempty := fun a ↦ by
    obtain ⟨y, hy⟩ := (p₂ a).nonempty
    obtain ⟨hcov, -, hd2⟩ := hsep a
    have hyval : (y : X) ∈ ((sep a).1 : Set X) ∪ (sep a).2 := hcov ▸ Set.mem_univ _
    have hny2 : (y : X) ∉ (sep a).2 := Set.disjoint_left.mp hd2 ⟨y, hy, rfl⟩
    exact ⟨y, by simpa [comp] using (Set.mem_union _ _ _).mp hyval |>.resolve_right hny2⟩
  have hne2 : ∀ a, ((comp a).2 : Set Y).Nonempty := fun a ↦ by
    obtain ⟨y, hy⟩ := (p₁ a).nonempty
    obtain ⟨hcov, hd1, -⟩ := hsep a
    have hyval : (y : X) ∈ ((sep a).1 : Set X) ∪ (sep a).2 := hcov ▸ Set.mem_univ _
    have hny1 : (y : X) ∉ (sep a).1 := Set.disjoint_left.mp hd1 ⟨y, hy, rfl⟩
    exact ⟨y, by simpa [comp] using (Set.mem_union _ _ _).mp hyval |>.resolve_left hny1⟩
  let ψ : α → VietorisCloseds Y × VietorisCloseds Y := fun a ↦
    (extractCloseds (fun q ↦ (comp q).1) hne1 a, extractCloseds (fun q ↦ (comp q).2) hne2 a)
  refine ⟨ψ, (continuous_extractCloseds (continuous_fst.comp hcomp_cont) hne1).prodMk
    (continuous_extractCloseds (continuous_snd.comp hcomp_cont) hne2), fun a ↦ ?_⟩
  obtain ⟨hcov, hd1, hd2⟩ := hsep a
  refine ⟨?_, ?_, ?_⟩
  · ext y
    simp only [ψ, coe_extractCloseds, comp, coe_restrictClopen, Set.mem_union, Set.mem_preimage,
      SetLike.mem_coe, Set.mem_univ, iff_true]
    have hyu : (y : X) ∈ ((sep a).1 : Set X) ∪ (sep a).2 := hcov ▸ Set.mem_univ _
    exact hyu
  · refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
    simp only [ψ, coe_extractCloseds, comp, coe_restrictClopen, Set.mem_preimage,
      SetLike.mem_coe] at hy2
    exact Set.disjoint_left.mp hd1 ⟨y, hy1, rfl⟩ hy2
  · refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
    simp only [ψ, coe_extractCloseds, comp, coe_restrictClopen, Set.mem_preimage,
      SetLike.mem_coe] at hy2
    exact Set.disjoint_left.mp hd2 ⟨y, hy1, rfl⟩ hy2

/-- Theorem `clopen-subspace` ($i = 1$): every clopen subspace of a $CT_1$-space is $CT_1$. -/
theorem ct1Space_of_isClopen (X : Type*) [TopologicalSpace X] [CT1Space X]
    {Y : Set X} (_ : IsClopen Y) : CT1Space Y := by
  have : T1Space X := ct1Space_to_t1Space X
  exact ct1Space_of_t1Space

private lemma continuous_pushClosedsPair {α X Y : Type*} [TopologicalSpace α]
    [TopologicalSpace X] [TopologicalSpace Y] {e : Y → X} (he : Topology.IsClosedEmbedding e)
    (p₁ p₂ : α → VietorisCloseds Y) (hp₁ : Continuous p₁) (hp₂ : Continuous p₂)
    {S : Set (VietorisCloseds X × VietorisCloseds X)}
    (hmem : ∀ a, (closedEmbPushCloseds he (p₁ a), closedEmbPushCloseds he (p₂ a)) ∈ S) :
    Continuous (fun a ↦ (⟨(closedEmbPushCloseds he (p₁ a), closedEmbPushCloseds he (p₂ a)),
      hmem a⟩ : S)) :=
  Continuous.subtype_mk
    (((continuous_closedEmbPushCloseds he).comp hp₁).prodMk
      ((continuous_closedEmbPushCloseds he).comp hp₂)) hmem

/-- Theorem `clopen-subspace` ($i = 4$): every clopen subspace of a $CT_4$-space is $CT_4$. -/
theorem ct4Space_of_isClopen (X : Type*) [TopologicalSpace X] [T1Space X] [h : CT4Space X]
    {Y : Set X} (hY : IsClopen Y) : CT4Space Y := by
  simp only [ct4Space_iff, isCT4Map_iff] at h ⊢
  obtain ⟨φ, hcont, hsep⟩ := h
  have he : Topology.IsClosedEmbedding (Subtype.val : Y → X) :=
    hY.isClosed.isClosedEmbedding_subtypeVal
  have hmem : ∀ p : T4Pairs Y,
      (closedEmbPushCloseds he p.1.1, closedEmbPushCloseds he p.1.2) ∈ T4Pairs X := fun p ↦ by
    rw [mem_t4Pairs_iff, coe_closedEmbPushCloseds, coe_closedEmbPushCloseds]
    exact (mem_t4Pairs_iff.mp p.2).image Subtype.val_injective.injOn
      (Set.subset_univ _) (Set.subset_univ _)
  have hpush := continuous_pushClosedsPair he (fun p : T4Pairs Y ↦ p.1.1) (fun p ↦ p.1.2)
    (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val) hmem
  exact restrict_clopen_sep hY (hcont.comp hpush) fun p ↦ hsep ⟨_, hmem p⟩

/-- Theorem `clopen-subspace` ($i = 3$): every clopen subspace of a $CT_3$-space is $CT_3$. -/
theorem ct3Space_of_isClopen (X : Type*) [TopologicalSpace X] [T1Space X] [h : CT3Space X]
    {Y : Set X} (hY : IsClopen Y) : CT3Space Y := by
  simp only [ct3Space_iff, isCT3Map_iff] at h ⊢
  obtain ⟨φ, hcont, hsep⟩ := h
  have he : Topology.IsClosedEmbedding (Subtype.val : Y → X) :=
    hY.isClosed.isClosedEmbedding_subtypeVal
  have hmem : ∀ p : T3Pairs Y,
      (closedEmbPushCloseds he p.1.1, closedEmbPushCloseds he p.1.2) ∈ T3Pairs X := fun p ↦ by
    obtain ⟨hdisj, y, hy⟩ := mem_t3Pairs_iff.mp p.2
    refine mem_t3Pairs_iff.mpr ⟨?_, y.1, ?_⟩
    · rw [coe_closedEmbPushCloseds, coe_closedEmbPushCloseds]
      exact hdisj.image Subtype.val_injective.injOn (Set.subset_univ _) (Set.subset_univ _)
    · simp [coe_closedEmbPushCloseds, hy]
  have hpush := continuous_pushClosedsPair he (fun p : T3Pairs Y ↦ p.1.1) (fun p ↦ p.1.2)
    (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val) hmem
  exact restrict_clopen_sep hY (hcont.comp hpush) fun p ↦ hsep ⟨_, hmem p⟩

/-- Theorem `clopen-subspace` ($i = 2$): every clopen subspace of a $CT_2$-space is $CT_2$. -/
theorem ct2Space_of_isClopen (X : Type*) [TopologicalSpace X] [T1Space X] [h : CT2Space X]
    {Y : Set X} (hY : IsClopen Y) : CT2Space Y := by
  simp only [ct2Space_iff, isCT2Map_iff] at h ⊢
  obtain ⟨φ, hcont, hsep⟩ := h
  have he : Topology.IsClosedEmbedding (Subtype.val : Y → X) :=
    hY.isClosed.isClosedEmbedding_subtypeVal
  have hmem : ∀ p : T2Pairs Y,
      (closedEmbPushCloseds he p.1.1, closedEmbPushCloseds he p.1.2) ∈ T2Pairs X := fun p ↦ by
    obtain ⟨hdisj, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ := mem_t2Pairs_iff.mp p.2
    refine mem_t2Pairs_iff.mpr ⟨?_, ⟨y₁.1, ?_⟩, ⟨y₂.1, ?_⟩⟩
    · rw [coe_closedEmbPushCloseds, coe_closedEmbPushCloseds]
      exact hdisj.image Subtype.val_injective.injOn (Set.subset_univ _) (Set.subset_univ _)
    · simp [coe_closedEmbPushCloseds, hy₁]
    · simp [coe_closedEmbPushCloseds, hy₂]
  have hpush := continuous_pushClosedsPair he (fun p : T2Pairs Y ↦ p.1.1) (fun p ↦ p.1.2)
    (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val) hmem
  exact restrict_clopen_sep hY (hcont.comp hpush) fun p ↦ hsep ⟨_, hmem p⟩

end ClopenSubspace

end Papers.arxiv_2608_13086
