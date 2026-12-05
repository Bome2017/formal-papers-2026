module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26368.Linearization

/-!
# `M`-Redundancy, Irredundant Loci, Möbius Inversion, and Hom-Space Bases

`M`-redundancy, irredundant loci `X_G(M)`, irredundant operators `L_H`, inclusion–exclusion over
maximal proper subfunctors, and the minimal-presentation criterion:
1. `IsMRedundant`, `IsMIrredundant`, `irredundantLocus` (`X_F(M)`), `subfunctorLocus`, and
   `minSubfunctor`: disjoint locus partition `H(M) = ⨆_{G ≤ H} X_G(M)` (Lemma 3.4).
2. `irredundantVec` (`L_H`), `irredundantHomOp`, and `maximalProperSubfunctors`: triangular
   identities `T_H = ∑_{G ≤ H} L_G` (Corollary 3.5), alternating-sum inclusion–exclusion formulas
   for `L_H` over maximal proper subfunctors (Lemma 3.6), and semisimplicity of quotients by
   intersections of maximal proper subfunctors (Remark 3.6b).
3. Minimal-presentation direct-summand criterion (Proposition 3.8), split-monomorphism locus
   characterization `X_F(M) = {p_M(φ) | IsSplitMono φ}` (Corollary 3.9), single `Aut M`-orbit
   transitivity on `X_F(M)` and `X_H(M)`, and the irredundant basis and spanning theorems
   (Proposition 3.7 and Proposition 2.5).

## Source correspondence
* `arXiv:2603.26368v1`, Proposition 2.5 and Section 3 (Definitions 3.1–3.3, Lemma 3.4,
  Corollary 3.5, Lemma 3.6, Remark 3.6b, Proposition 3.7, Proposition 3.8, and Corollary 3.9).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject MonoidalCategory

universe w u v

section RedundancyAndBasis

variable {R : Type u} [Ring R] {ι : Type w} {M_fam : ι → ModuleCat.{u} R}

/-! ### 1. `M`-redundancy, irredundant loci `X_G(M)`, and disjoint locus partition -/

/-- **Definition 3.1**: `F` is **`M`-redundant** if `F(M) = ⋃_{H ⊊ F} H(M)`. -/
def IsMRedundant (M : AddSpan M_fam) (F : AddFunctorCat M_fam) : Prop :=
  ∀ v : F.1.obj M, ∃ H : AddSubfunctor F, H < ⊤ ∧ v ∈ H.obj M

theorem isMRedundant_def (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    IsMRedundant M F ↔ ∀ v : F.1.obj M, ∃ H : AddSubfunctor F, H < ⊤ ∧ v ∈ H.obj M :=
  Iff.rfl

/-- **Definition 3.1**: `F` is **`M`-irredundant** if it is not `M`-redundant. -/
def IsMIrredundant (M : AddSpan M_fam) (F : AddFunctorCat M_fam) : Prop :=
  ¬ IsMRedundant M F

theorem isMIrredundant_def (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    IsMIrredundant M F ↔ ¬ IsMRedundant M F :=
  Iff.rfl

/-- **Definition 3.2**: the irredundant locus `X_F(M) = F(M) \ ⋃_{H ⊊ F} H(M)`. -/
def irredundantLocus (M : AddSpan M_fam) (F : AddFunctorCat M_fam) : Set (F.1.obj M) :=
  { v | ∀ H : AddSubfunctor F, H < ⊤ → v ∉ H.obj M }

@[simp, grind =] theorem mem_irredundantLocus {M : AddSpan M_fam} {F : AddFunctorCat M_fam}
    {v : F.1.obj M} :
    v ∈ irredundantLocus M F ↔ ∀ H : AddSubfunctor F, H < ⊤ → v ∉ H.obj M :=
  Iff.rfl

theorem isMRedundant_iff_irredundantLocus_eq_empty (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) :
    IsMRedundant M F ↔ irredundantLocus M F = ∅ := by
  rw [isMRedundant_def, Set.eq_empty_iff_forall_notMem]
  simp only [mem_irredundantLocus]
  push Not
  rfl

theorem isMIrredundant_iff_irredundantLocus_nonempty (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) :
    IsMIrredundant M F ↔ (irredundantLocus M F).Nonempty := by
  rw [isMIrredundant_def, isMRedundant_iff_irredundantLocus_eq_empty, Set.nonempty_iff_ne_empty]

theorem IsMRedundant.of_iso {M : AddSpan M_fam} {F G : AddFunctorCat M_fam}
    (h : IsMRedundant M F) (e : F ≅ G) : IsMRedundant M G := fun w ↦ by
  obtain ⟨H, hHlt, hm⟩ := h (e.inv.hom.app M w)
  have hlt' : AddSubfunctor.map e.hom H < ⊤ := by
    rw [← AddSubfunctor.map_iso_top e]
    exact (AddSubfunctor.map_iso_lt_iff e).mpr hHlt
  refine ⟨AddSubfunctor.map e.hom H, hlt',
    AddSubfunctor.mem_map.mpr ⟨e.inv.hom.app M w, hm, ?_⟩⟩
  exact congrArg (fun η : G ⟶ G ↦ η.hom.app M w) e.inv_hom_id

theorem isMRedundant_iff_of_iso {M : AddSpan M_fam} {F G : AddFunctorCat M_fam} (e : F ≅ G) :
    IsMRedundant M F ↔ IsMRedundant M G :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

theorem IsMIrredundant.of_iso {M : AddSpan M_fam} {F G : AddFunctorCat M_fam}
    (h : IsMIrredundant M F) (e : F ≅ G) : IsMIrredundant M G :=
  fun hG ↦ h (hG.of_iso e.symm)

theorem isMIrredundant_iff_of_iso {M : AddSpan M_fam} {F G : AddFunctorCat M_fam} (e : F ≅ G) :
    IsMIrredundant M F ↔ IsMIrredundant M G :=
  not_congr (isMRedundant_iff_of_iso e)

/-- Irredundant locus `X_G(M) ⊆ F(M)` of an embedded subfunctor `G : AddSubfunctor F`. -/
def subfunctorLocus (M : AddSpan M_fam) {F : AddFunctorCat M_fam} (G : AddSubfunctor F) :
    Set (F.1.obj M) :=
  { v | v ∈ G.obj M ∧ ∀ G' : AddSubfunctor F, G' < G → v ∉ G'.obj M }

@[simp, grind =] theorem mem_subfunctorLocus {M : AddSpan M_fam} {F : AddFunctorCat M_fam}
    {G : AddSubfunctor F} {v : F.1.obj M} :
    v ∈ subfunctorLocus M G ↔ v ∈ G.obj M ∧ ∀ G' : AddSubfunctor F, G' < G → v ∉ G'.obj M :=
  Iff.rfl

@[simp] theorem subfunctorLocus_top (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    subfunctorLocus M (⊤ : AddSubfunctor F) = irredundantLocus M F := by
  ext v; simp

theorem subfunctorLocus_eq_image (M : AddSpan M_fam) {F : AddFunctorCat M_fam}
    (G : AddSubfunctor F) :
    subfunctorLocus M G = (G.ι.hom.app M) '' irredundantLocus M G.toFunctor := by
  ext v
  simp only [mem_subfunctorLocus, Set.mem_image, mem_irredundantLocus]
  refine ⟨fun ⟨hvG, hmin⟩ ↦ ⟨⟨v, hvG⟩, fun K hK hmem ↦ ?_, rfl⟩,
    fun ⟨x, hx, hxv⟩ ↦ ⟨hxv ▸ x.2, fun G' hG' hvG' ↦ ?_⟩⟩
  · have hle : AddSubfunctor.map G.ι K ≤ G :=
      ((AddSubfunctor.gc_map_comap G.ι).monotone_l le_top).trans G.range_ι.le
    have hlt : AddSubfunctor.map G.ι K < G := lt_of_le_of_ne hle fun heq ↦ hK.ne <| by
      ext X y
      simp only [AddSubfunctor.top_obj, AddSubgroup.mem_top, iff_true]
      have hy : y.1 ∈ (AddSubfunctor.map G.ι K).obj X := by rw [heq]; exact y.2
      obtain ⟨z, hz, hzy⟩ := AddSubfunctor.mem_map.mp hy
      exact Subtype.ext hzy ▸ hz
    exact hmin _ hlt (AddSubfunctor.mem_map.mpr ⟨⟨v, hvG⟩, hmem, rfl⟩)
  · subst hxv
    let K : AddSubfunctor G.toFunctor := AddSubfunctor.comap G.ι G'
    have hKlt : K < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hG'.not_ge fun X y hy ↦ by
      have hmem : (⟨y, hy⟩ : G.obj X) ∈ K.obj X := by rw [htop]; trivial
      exact AddSubfunctor.mem_comap.mp hmem
    exact hx K hKlt (AddSubfunctor.mem_comap.mpr hvG')

theorem isMRedundant_toFunctor_iff_subfunctorLocus_eq_empty (M : AddSpan M_fam)
    {F : AddFunctorCat M_fam} (G : AddSubfunctor F) :
    IsMRedundant M G.toFunctor ↔ subfunctorLocus M G = ∅ := by
  rw [isMRedundant_iff_irredundantLocus_eq_empty, subfunctorLocus_eq_image, Set.image_eq_empty]

theorem isMIrredundant_toFunctor_iff_subfunctorLocus_nonempty (M : AddSpan M_fam)
    {F : AddFunctorCat M_fam} (G : AddSubfunctor F) :
    IsMIrredundant M G.toFunctor ↔ (subfunctorLocus M G).Nonempty := by
  rw [isMIrredundant_def, isMRedundant_toFunctor_iff_subfunctorLocus_eq_empty,
    Set.nonempty_iff_ne_empty]

theorem subfunctorLocus_map_mem {M : AddSpan M_fam} {F : AddFunctorCat M_fam}
    (G : AddSubfunctor F) (g : Aut M) {v : F.1.obj M} (hv : v ∈ subfunctorLocus M G) :
    F.1.map g.asIso.hom v ∈ subfunctorLocus M G :=
  ⟨G.map_mem g.asIso.hom hv.1, fun G' hG' hm ↦
    hv.2 G' hG' (by simpa [map_asIso_inv_hom] using G'.map_mem g.asIso.inv hm)⟩

/-- **Definition 3.3 (`L_H`)**: `irredundantVec K M H : 𝟙_ (FDRep K (Aut M)) ⟶ linearizeRep K F M`
sending `(1 : K)` to `∑_{v ∈ X_H(M)} u_v`. -/
noncomputable def irredundantVec (K : Type v) [Field K] (M : AddSpan M_fam)
    {F : AddFunctorCat M_fam} (H : AddSubfunctor F) :
    𝟙_ (FDRep K (Aut M)) ⟶ linearizeRep K F M :=
  invariantSetHom K F M (subfunctorLocus M H) (subfunctorLocus_map_mem H)

@[grind =] theorem irredundantVec_one (K : Type v) [Field K] (M : AddSpan M_fam)
    {F : AddFunctorCat M_fam} (H : AddSubfunctor F) :
    fdRepHomLinearMap (irredundantVec K M H) (1 : K) =
      ∑ v ∈ (subfunctorLocus M H).toFinite.toFinset, basisVec K F M v := by
  unfold irredundantVec
  exact invariantSetHom_one _ _ _ _ _

theorem irredundantVec_comp_linearizeMap_iso (K : Type v) [Field K] (M : AddSpan M_fam)
    {F₁ F₂ : AddFunctorCat M_fam} (e : F₁ ≅ F₂) (H : AddSubfunctor F₁) :
    irredundantVec K M H ≫ linearizeMap K M e.hom =
      irredundantVec K M (AddSubfunctor.map e.hom H) := by
  apply fdRep_hom_one_ext
  rw [fdRepHomLinearMap_comp, LinearMap.comp_apply, irredundantVec_one, irredundantVec_one,
    map_sum]
  simp only [linearizeMap_basisVec]
  apply eq_of_basisCoord_eq; intro w
  have he : Function.Bijective (e.hom.hom.app M) :=
    (AddFunctorCat.isIso_iff_bijective_app e.hom).mp inferInstance M
  let w₀ : F₁.1.obj M := e.inv.hom.app M w
  have hw₀ : e.hom.hom.app M w₀ = w :=
    congrArg (fun η : F₂ ⟶ F₂ ↦ η.hom.app M w) e.inv_hom_id
  let S₁ := subfunctorLocus M H
  let S₂ := subfunctorLocus M (AddSubfunctor.map e.hom H)
  have hiff : w ∈ S₂ ↔ w₀ ∈ S₁ := by
    refine ⟨fun ⟨hwH, hmin⟩ ↦ ⟨?_, fun G' hG' hm' ↦ ?_⟩,
      fun ⟨hw₀H, hmin⟩ ↦ ⟨?_, fun G₂ hG₂ hm₂ ↦ ?_⟩⟩
    · obtain ⟨x, hx, hxw⟩ := AddSubfunctor.mem_map.mp hwH
      exact he.1 (hw₀.trans hxw.symm) ▸ hx
    · exact hmin (AddSubfunctor.map e.hom G')
        ((AddSubfunctor.map_iso_lt_iff e).mpr hG')
        (AddSubfunctor.mem_map.mpr ⟨w₀, hm', hw₀⟩)
    · exact AddSubfunctor.mem_map.mpr ⟨w₀, hw₀H, hw₀⟩
    · have hlt' : AddSubfunctor.map e.inv G₂ < H := by
        have h1 : AddSubfunctor.map e.symm.hom G₂ <
            AddSubfunctor.map e.symm.hom (AddSubfunctor.map e.hom H) :=
          (AddSubfunctor.map_iso_lt_iff e.symm).mpr hG₂
        simpa [← AddSubfunctor.map_comp, e.hom_inv_id] using h1
      exact hmin _ hlt' (AddSubfunctor.mem_map.mpr ⟨w, hm₂, rfl⟩)
  by_cases hm : w ∈ S₂
  · rw [basisCoord_sum_basisVec_of_mem K F₂ M (S₂.toFinite.mem_toFinset.mpr hm), map_sum,
      Finset.sum_eq_single w₀]
    · rw [hw₀, basisCoord_basisVec_same]
    · intro v _ hvw₀
      exact basisCoord_basisVec_of_ne K F₂ M (fun h ↦ hvw₀ (he.1 (h.trans hw₀.symm)))
    · intro hnot; exact absurd (S₁.toFinite.mem_toFinset.mpr (hiff.mp hm)) hnot
  · rw [basisCoord_sum_basisVec_of_notMem K F₂ M (fun h ↦ hm (S₂.toFinite.mem_toFinset.mp h)),
      map_sum]
    refine Finset.sum_eq_zero fun v hv ↦ basisCoord_basisVec_of_ne K F₂ M fun h ↦ hm ?_
    have hv₀ : w₀ = v := he.1 (hw₀.trans h.symm)
    exact hiff.mpr (hv₀ ▸ S₁.toFinite.mem_toFinset.mp hv)

/-- Two-argument irredundant operator `irredundantHomOp K M H` corresponding to `irredundantVec`
across `homOneBiprodEquiv`. -/
noncomputable def irredundantHomOp (K : Type v) [Field K] (M : AddSpan M_fam)
    {F G : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ G)) :
    linearizeRep K F M ⟶ linearizeRep K G M :=
  homOneBiprodEquiv K M F G (irredundantVec K M H)

theorem irredundantHomOp_def (K : Type v) [Field K] (M : AddSpan M_fam)
    {F G : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ G)) :
    irredundantHomOp K M H = homOneBiprodEquiv K M F G (irredundantVec K M H) := by rfl

theorem basisCoord_irredundantHomOp_basisVec (K : Type v) [Field K] (M : AddSpan M_fam)
    {F G : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ G)) (v : F.1.obj M) (v' : G.1.obj M)
    [Decidable ((biprodObjAddEquiv F G M).symm (v, v') ∈ subfunctorLocus M H)] :
    basisCoord K G M v' (fdRepHomLinearMap (irredundantHomOp K M H) (basisVec K F M v)) =
      if (biprodObjAddEquiv F G M).symm (v, v') ∈ subfunctorLocus M H then 1 else 0 := by
  rw [irredundantHomOp_def, basisCoord_homOneBiprodEquiv, irredundantVec_one]
  split_ifs with hm
  · exact basisCoord_sum_basisVec_of_mem K (F ⊞ G) M
      ((subfunctorLocus M H).toFinite.mem_toFinset.mpr hm)
  · exact basisCoord_sum_basisVec_of_notMem K (F ⊞ G) M
      (fun h ↦ hm ((subfunctorLocus M H).toFinite.mem_toFinset.mp h))

/-- Unique minimal subfunctor of `F` whose evaluation at `M` contains `v`. -/
@[expose] def minSubfunctor (M : AddSpan M_fam) {F : AddFunctorCat M_fam} (v : F.1.obj M) :
    AddSubfunctor F :=
  sInf {G : AddSubfunctor F | v ∈ G.obj M}

theorem minSubfunctor_def (M : AddSpan M_fam) {F : AddFunctorCat M_fam} (v : F.1.obj M) :
    minSubfunctor M v = sInf {G : AddSubfunctor F | v ∈ G.obj M} :=
  rfl

@[simp] theorem minSubfunctor_le_iff {M : AddSpan M_fam} {F : AddFunctorCat M_fam} {v : F.1.obj M}
    {G : AddSubfunctor F} :
    minSubfunctor M v ≤ G ↔ v ∈ G.obj M := by
  refine ⟨fun h ↦ h M ?_, fun hv ↦ sInf_le hv⟩
  rw [minSubfunctor, AddSubfunctor.sInf_obj, AddSubgroup.mem_iInf]
  intro H; rw [AddSubgroup.mem_iInf]; exact id

theorem mem_subfunctorLocus_minSubfunctor (M : AddSpan M_fam) {F : AddFunctorCat M_fam}
    (v : F.1.obj M) :
    v ∈ subfunctorLocus M (minSubfunctor M v) :=
  ⟨minSubfunctor_le_iff.mp le_rfl, fun _ hG' hm ↦ hG'.not_ge (minSubfunctor_le_iff.mpr hm)⟩

/-- **Lemma 3.4 (disjointness)**: `X_{G₁}(M)` and `X_{G₂}(M)` are disjoint for `G₁ ≠ G₂`. -/
theorem disjoint_subfunctorLocus (M : AddSpan M_fam) {F : AddFunctorCat M_fam}
    {G₁ G₂ : AddSubfunctor F} (hne : G₁ ≠ G₂) :
    Disjoint (subfunctorLocus M G₁) (subfunctorLocus M G₂) :=
  Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    have hvInf : v ∈ (G₁ ⊓ G₂).obj M := ⟨hv₁.1, hv₂.1⟩
    by_cases hle : G₁ ≤ G₂
    · exact hv₂.2 G₁ (lt_of_le_of_ne hle hne) hv₁.1
    · exact hv₁.2 (G₁ ⊓ G₂) (lt_of_le_of_ne inf_le_left fun heq ↦
        hle (heq ▸ inf_le_right)) hvInf

theorem mem_subfunctorLocus_iff_eq_minSubfunctor {M : AddSpan M_fam} {F : AddFunctorCat M_fam}
    {G : AddSubfunctor F} {v : F.1.obj M} :
    v ∈ subfunctorLocus M G ↔ G = minSubfunctor M v := by
  refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ mem_subfunctorLocus_minSubfunctor M v⟩
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_subfunctorLocus M hne) hv
    (mem_subfunctorLocus_minSubfunctor M v)

/-- **Lemma 3.4 (partition)**: `H(M) = ⨆_{G ≤ H} X_G(M)`. -/
theorem subfunctor_obj_eq_biUnion_subfunctorLocus (M : AddSpan M_fam) {F : AddFunctorCat M_fam}
    (H : AddSubfunctor F) :
    (H.obj M : Set (F.1.obj M)) = ⋃ (G : AddSubfunctor F) (_ : G ≤ H), subfunctorLocus M G := by
  ext v
  simp only [SetLike.mem_coe, Set.mem_iUnion]
  exact ⟨fun hv ↦ ⟨minSubfunctor M v, minSubfunctor_le_iff.mpr hv,
      mem_subfunctorLocus_minSubfunctor M v⟩,
    fun ⟨G, hGH, hvG⟩ ↦ hGH M hvG.1⟩

@[simp] theorem AddSubfunctor.mem_finset_inf_obj {α : Type*} {F : AddFunctorCat M_fam}
    (s : Finset α) (f : α → AddSubfunctor F) (N : AddSpan M_fam) (v : F.1.obj N) :
    v ∈ (s.inf f).obj N ↔ ∀ a ∈ s, v ∈ (f a).obj N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, AddSubfunctor.inf_obj, AddSubgroup.mem_inf, ih,
      Finset.forall_mem_insert]

/-! ### 2. Triangular identities and Möbius / inclusion–exclusion inversion -/

section FiniteLocusInversion
variable [Finite ι]

/-- **Corollary 3.5 (`T_H = ∑_{G ≤ H} L_G`)** for `subfunctorVec`. -/
theorem subfunctorVec_eq_sum_irredundantVec (K : Type v) [Field K] (M : AddSpan M_fam)
    {F : AddFunctorCat M_fam} (H : AddSubfunctor F) :
    subfunctorVec K M H =
      ∑ G ∈ {G : AddSubfunctor F | G ≤ H}.toFinite.toFinset, irredundantVec K M G := by
  let SH : Set (F.1.obj M) := H.obj M
  let I : Set (AddSubfunctor F) := {G | G ≤ H}
  apply fdRep_hom_one_ext
  rw [subfunctorVec_one, fdRepHomLinearMap_sum, LinearMap.sum_apply]
  apply eq_of_basisCoord_eq; intro w
  rw [map_sum, map_sum]
  by_cases hw : w ∈ H.obj M
  · have hlhs : basisCoord K F M w (∑ v ∈ SH.toFinite.toFinset, basisVec K F M v) = 1 :=
      basisCoord_sum_basisVec_of_mem K F M (SH.toFinite.mem_toFinset.mpr hw)
    rw [map_sum] at hlhs
    rw [hlhs, Finset.sum_eq_single (minSubfunctor M w)]
    · rw [irredundantVec_one, basisCoord_sum_basisVec_of_mem K F M
        ((subfunctorLocus M _).toFinite.mem_toFinset.mpr (mem_subfunctorLocus_minSubfunctor M w))]
    · intro G _ hGw
      rw [irredundantVec_one, basisCoord_sum_basisVec_of_notMem K F M
        (fun hm ↦ hGw (mem_subfunctorLocus_iff_eq_minSubfunctor.mp
          ((subfunctorLocus M G).toFinite.mem_toFinset.mp hm)))]
    · intro hnot
      exact absurd (I.toFinite.mem_toFinset.mpr (minSubfunctor_le_iff.mpr hw)) hnot
  · have hlhs : basisCoord K F M w (∑ v ∈ SH.toFinite.toFinset, basisVec K F M v) = 0 :=
      basisCoord_sum_basisVec_of_notMem K F M (fun h ↦ hw (SH.toFinite.mem_toFinset.mp h))
    rw [map_sum] at hlhs
    rw [hlhs]
    refine (Finset.sum_eq_zero fun G hG ↦ ?_).symm
    rw [irredundantVec_one]
    refine basisCoord_sum_basisVec_of_notMem K F M fun hm ↦ hw ?_
    exact (I.toFinite.mem_toFinset.mp hG) M
      ((subfunctorLocus M G).toFinite.mem_toFinset.mp hm).1

/-- **Corollary 3.5 (`T_H = ∑_{G ≤ H} L_G`)** for `homSpanOp`. -/
theorem homSpanOp_eq_sum_irredundantHomOp (K : Type v) [Field K] (M : AddSpan M_fam)
    {F G : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ G)) :
    homSpanOp K M H =
      ∑ L ∈ {L : AddSubfunctor (F ⊞ G) | L ≤ H}.toFinite.toFinset,
        irredundantHomOp K M L := by
  rw [← homOneBiprodEquiv_subfunctorVec, subfunctorVec_eq_sum_irredundantVec, map_sum]
  rfl

/-- Maximal proper subfunctors (`G ⋖ H`) of `H : AddSubfunctor F`. -/
noncomputable def maximalProperSubfunctors {F : AddFunctorCat M_fam} (H : AddSubfunctor F) :
    Finset (AddSubfunctor F) :=
  {G : AddSubfunctor F | G ⋖ H}.toFinite.toFinset

@[simp, grind =] theorem mem_maximalProperSubfunctors {F : AddFunctorCat M_fam}
    {H G : AddSubfunctor F} :
    G ∈ maximalProperSubfunctors H ↔ G ⋖ H :=
  Set.Finite.mem_toFinset _

theorem exists_mem_maximalProperSubfunctors_of_lt {F : AddFunctorCat M_fam}
    {G' H : AddSubfunctor F} (h : G' < H) :
    ∃ G ∈ maximalProperSubfunctors H, G' ≤ G := by
  have : WellFoundedGT (AddSubfunctor F) := Finite.to_wellFoundedGT
  obtain ⟨G, ⟨hG'G, hGH⟩, hmax⟩ :=
    wellFounded_gt.has_min {K : AddSubfunctor F | G' ≤ K ∧ K < H} ⟨G', le_rfl, h⟩
  refine ⟨G, mem_maximalProperSubfunctors.mpr ⟨hGH, fun K hGK hKH ↦ ?_⟩, hG'G⟩
  exact hmax K ⟨hG'G.trans hGK.le, hKH⟩ hGK

/-- **Lemma 3.6 (locus complement)**: `X_H(M) = H(M) \ ⋃_{G ∈ maximalProperSubfunctors H} G(M)`. -/
theorem subfunctorLocus_eq_sdiff_biUnion_maximalProperSubfunctors (M : AddSpan M_fam)
    {F : AddFunctorCat M_fam} (H : AddSubfunctor F) :
    subfunctorLocus M H =
      (H.obj M : Set (F.1.obj M)) \
        ⋃ G ∈ maximalProperSubfunctors H, (G.obj M : Set (F.1.obj M)) := by
  ext v
  simp only [mem_subfunctorLocus, Set.mem_sdiff, SetLike.mem_coe, Set.mem_iUnion]
  refine ⟨fun ⟨hvH, hmin⟩ ↦ ⟨hvH, fun ⟨G, hG, hvG⟩ ↦
      hmin G (mem_maximalProperSubfunctors.mp hG).lt hvG⟩,
    fun ⟨hvH, hnot⟩ ↦ ⟨hvH, fun G' hG' hvG' ↦ ?_⟩⟩
  obtain ⟨G, hG, hG'G⟩ := exists_mem_maximalProperSubfunctors_of_lt hG'
  exact hnot ⟨G, hG, hG'G M hvG'⟩

private lemma sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (K : Type v) [Field K]
    (t : Finset α) :
    (∑ s ∈ t.powerset, (-1 : K) ^ s.card) = if t = ∅ then 1 else 0 := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha _ =>
    simp only [Finset.insert_ne_empty, ↓reduceIte]
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have hneg : (∑ x ∈ t.powerset, (-1 : K) ^ (insert a x).card) =
          -(∑ x ∈ t.powerset, (-1 : K) ^ x.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp hs h)), pow_succ']
        ring
      rw [hneg, add_neg_cancel]
    · intro x hx y hy hxy
      have hax : a ∉ x := fun h ↦ ha (Finset.mem_powerset.mp hx h)
      have hay : a ∉ y := fun h ↦ ha (Finset.mem_powerset.mp hy h)
      simpa [Finset.erase_insert hax, Finset.erase_insert hay] using
        congrArg (fun u ↦ u.erase a) hxy
    · rw [Finset.disjoint_left]; intro s hs₁ hs₂
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hs₂
      exact ha (Finset.mem_powerset.mp hs₁ (Finset.mem_insert_self a u))

/-- **Lemma 3.6 (Inclusion–Exclusion / Eq. `eq:LH`)** for `irredundantVec`:
`L_H = ∑_{s ⊆ maximalProperSubfunctors H} (-1)^{|s|} • T_{H ⊓ inf s}`. -/
theorem irredundantVec_eq_alternating_sum (K : Type v) [Field K] (M : AddSpan M_fam)
    {F : AddFunctorCat M_fam} (H : AddSubfunctor F) :
    irredundantVec K M H =
      ∑ s ∈ (maximalProperSubfunctors H).powerset,
        (-1 : K) ^ s.card • subfunctorVec K M (H ⊓ s.inf id) := by
  classical
  let P := maximalProperSubfunctors H
  apply fdRep_hom_one_ext
  rw [irredundantVec_one, fdRepHomLinearMap_sum, LinearMap.sum_apply]
  apply eq_of_basisCoord_eq; intro v
  rw [map_sum, map_sum]
  by_cases hvH : v ∈ H.obj M
  · let Pv := P.filter fun G ↦ v ∈ G.obj M
    have hrhs : (∑ s ∈ P.powerset,
          basisCoord K F M v
            (fdRepHomLinearMap ((-1 : K) ^ s.card • subfunctorVec K M (H ⊓ s.inf id)) (1 : K))) =
        ∑ s ∈ Pv.powerset, (-1 : K) ^ s.card := by
      have hsub : Pv.powerset ⊆ P.powerset :=
        Finset.powerset_mono.mpr (Finset.filter_subset _ P)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hmem : v ∈ (H ⊓ s.inf id).obj M := by
          refine ⟨hvH, (AddSubfunctor.mem_finset_inf_obj s id M v).mpr fun G hGs ↦ ?_⟩
          exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hGs)).2
        let SHs : Set (F.1.obj M) := (H ⊓ s.inf id).obj M
        rw [fdRepHomLinearMap_smul, LinearMap.smul_apply, map_smul, subfunctorVec_one,
          basisCoord_sum_basisVec_of_mem K F M (SHs.toFinite.mem_toFinset.mpr hmem),
          smul_eq_mul, mul_one]
      · intro s hsP hsNotPv
        have hnotMem : v ∉ (H ⊓ s.inf id).obj M := fun ⟨_, hinf⟩ ↦ hsNotPv <|
          Finset.mem_powerset.mpr fun G hGs ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mp hsP hGs,
              (AddSubfunctor.mem_finset_inf_obj s id M v).mp hinf G hGs⟩
        let SHs : Set (F.1.obj M) := (H ⊓ s.inf id).obj M
        rw [fdRepHomLinearMap_smul, LinearMap.smul_apply, map_smul, subfunctorVec_one,
          basisCoord_sum_basisVec_of_notMem K F M
            (fun h ↦ hnotMem (SHs.toFinite.mem_toFinset.mp h)),
          smul_eq_mul, mul_zero]
    rw [hrhs, sum_powerset_neg_one_pow_card]
    have hloc : v ∈ subfunctorLocus M H ↔ Pv = ∅ := by
      rw [subfunctorLocus_eq_sdiff_biUnion_maximalProperSubfunctors, Set.mem_sdiff,
        SetLike.mem_coe, Set.mem_iUnion]
      simp [Pv, P, hvH]
    split_ifs with hPv
    · have hl := basisCoord_sum_basisVec_of_mem K F M
        ((subfunctorLocus M H).toFinite.mem_toFinset.mpr (hloc.mpr hPv))
      rwa [map_sum] at hl
    · have hl := basisCoord_sum_basisVec_of_notMem K F M
        (fun h ↦ hPv (hloc.mp ((subfunctorLocus M H).toFinite.mem_toFinset.mp h)))
      rwa [map_sum] at hl
  · have hvNotLoc : v ∉ subfunctorLocus M H := fun h ↦ hvH h.1
    have hl := basisCoord_sum_basisVec_of_notMem K F M
      (fun h ↦ hvNotLoc ((subfunctorLocus M H).toFinite.mem_toFinset.mp h))
    rw [map_sum] at hl
    rw [hl]
    refine (Finset.sum_eq_zero fun s _ ↦ ?_).symm
    let SHs : Set (F.1.obj M) := (H ⊓ s.inf id).obj M
    rw [fdRepHomLinearMap_smul, LinearMap.smul_apply, map_smul, subfunctorVec_one,
      basisCoord_sum_basisVec_of_notMem K F M (fun h ↦ hvH (SHs.toFinite.mem_toFinset.mp h).1),
      smul_eq_mul, mul_zero]

/-- **Lemma 3.6 (Inclusion–Exclusion)** for `irredundantHomOp`. -/
theorem irredundantHomOp_eq_alternating_sum (K : Type v) [Field K] (M : AddSpan M_fam)
    {F G : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ G)) :
    irredundantHomOp K M H =
      ∑ s ∈ (maximalProperSubfunctors H).powerset,
        (-1 : K) ^ s.card • homSpanOp K M (H ⊓ s.inf id) := by
  rw [irredundantHomOp_def, irredundantVec_eq_alternating_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, homOneBiprodEquiv_subfunctorVec]

/-- **Remark 3.6b (`rem:ssi`)**: for every subset `s ⊆ maximalProperSubfunctors H`, the quotient of
`H.toFunctor` by `H ⊓ s.inf id` (`comap H.ι (H ⊓ s.inf id)`) is semisimple. -/
theorem isSemisimpleFunctor_quotient_inf_maximalProperSubfunctors {F : AddFunctorCat M_fam}
    (H : AddSubfunctor F) {s : Finset (AddSubfunctor F)}
    (hs : s ⊆ maximalProperSubfunctors H) :
    IsSemisimpleFunctor (AddSubfunctor.comap H.ι (H ⊓ s.inf id)).quotient := by
  rw [isSemisimpleFunctor_quotient_iff_sInf_isCoatom]
  refine ⟨(AddSubfunctor.comap H.ι) '' (s : Set (AddSubfunctor F)), ?_, ?_⟩
  · rintro _ ⟨G, hGs, rfl⟩
    have hcov : G ⋖ H := mem_maximalProperSubfunctors.mp (hs hGs)
    refine ⟨fun htop ↦ hcov.lt.not_ge fun X x hx ↦ ?_, fun b hb ↦ ?_⟩
    · have hm : (⟨x, hx⟩ : H.obj X) ∈ (AddSubfunctor.comap H.ι G).obj X := by
        rw [htop]; trivial
      exact AddSubfunctor.mem_comap.mp hm
    · let B : AddSubfunctor F := AddSubfunctor.map H.ι b
      have hBH : B ≤ H :=
        ((AddSubfunctor.gc_map_comap H.ι).monotone_l le_top).trans H.range_ι.le
      have hGB : G < B := lt_of_le_of_ne
        (fun X x hx ↦ AddSubfunctor.mem_map.mpr
          ⟨⟨x, hcov.le X hx⟩, hb.le X (AddSubfunctor.mem_comap.mpr hx), rfl⟩)
        fun heq ↦ hb.not_ge fun X y hy ↦ AddSubfunctor.mem_comap.mpr
          (heq ▸ AddSubfunctor.mem_map.mpr ⟨y, hy, rfl⟩)
      have hBeq : B = H := by
        by_contra hne
        exact hcov.2 hGB (lt_of_le_of_ne hBH hne)
      ext X z
      simp only [AddSubfunctor.top_obj, AddSubgroup.mem_top, iff_true]
      have hz : z.1 ∈ B.obj X := by rw [hBeq]; exact z.2
      obtain ⟨w, hw, hwz⟩ := AddSubfunctor.mem_map.mp hz
      exact Subtype.ext hwz ▸ hw
  · ext X x
    rw [AddSubfunctor.sInf_obj, AddSubgroup.mem_iInf]
    simp only [Set.mem_image, Finset.mem_coe, AddSubfunctor.mem_comap, AddSubfunctor.inf_obj,
      AddSubgroup.mem_inf, AddSubfunctor.mem_finset_inf_obj, id_eq]
    refine ⟨fun h ↦ ⟨x.2, fun G hGs ↦ ?_⟩, fun h K ↦ ?_⟩
    · have hm := AddSubgroup.mem_iInf.mp (h (AddSubfunctor.comap H.ι G)) ⟨G, hGs, rfl⟩
      exact AddSubfunctor.mem_comap.mp hm
    · rw [AddSubgroup.mem_iInf]
      rintro ⟨G, hGs, rfl⟩
      exact AddSubfunctor.mem_comap.mpr (h.2 G hGs)

end FiniteLocusInversion

/-! ### 3. Minimal-presentation criterion for `M`-redundancy and single-orbit transitivity -/

section MinimalPresentationCriterion
variable [Finite ι] [∀ i, Finite (M_fam i)]

private lemma exists_homMap_eq {X Y : AddSpan M_fam}
    (η : homFunctor M_fam Y ⟶ homFunctor M_fam X) :
    ∃ f : X ⟶ Y, homMap M_fam f = η := by
  let f : X ⟶ Y := homFunctorHomEquiv M_fam Y (homFunctor M_fam X) η
  refine ⟨f, ?_⟩
  apply ObjectProperty.hom_ext
  ext N g
  have hsymm := (homFunctorHomEquiv M_fam Y (homFunctor M_fam X)).symm_apply_apply η
  have happ := congrArg (fun θ : homFunctor M_fam Y ⟶ homFunctor M_fam X ↦ θ.hom.app N g) hsymm
  have hf : f = η.hom.app Y (𝟙 Y) := homFunctorHomEquiv_apply M_fam Y (homFunctor M_fam X) η
  have h1 : (homMap M_fam f).hom.app N g = f ≫ g := homMap_app_apply M_fam f g
  have h2 : ((homFunctorHomEquiv M_fam Y (homFunctor M_fam X)).symm f).hom.app N g =
      (homFunctor M_fam X).1.map g f :=
    homFunctorHomEquiv_symm_app_apply M_fam Y N (homFunctor M_fam X) f g
  have h3 : (homFunctor M_fam X).1.map g f = f ≫ g := homFunctor_obj_map_apply M_fam g f
  exact h1.trans (h3.symm.trans (h2.symm.trans happ))

/-- Key characterization underlying **Proposition 3.8 & Corollary 3.9**: for a minimal presentation
`(f : X ⟶ Y, p : homFunctor X ⟶ F)` under indecomposability of `M_fam`, `p_M(φ) ∈ X_F(M)` if and
only if `φ : X ⟶ M` is a split monomorphism (`IsSplitMono φ`). -/
theorem mem_irredundantLocus_iff_isSplitMono (hIndec : ∀ i, Indecomposable (M_fam i))
    {X Y : AddSpan M_fam} {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p)
    (M : AddSpan M_fam) (φ : X ⟶ M) :
    p.hom.app M φ ∈ irredundantLocus M F ↔ IsSplitMono φ := by
  obtain ⟨hPres, hpCov, _⟩ := (isMinimalPresentation_def f p).mp hMin
  obtain ⟨hpEpi, hpKer⟩ := (isPresentation_def f p).mp hPres
  obtain ⟨_, hpMin⟩ := (isProjectiveCover_def p).mp hpCov
  refine ⟨fun hv ↦ ?_, fun hSplit G hGlt hmG ↦ ?_⟩
  · let G := AddSubfunctor.range (homMap M_fam φ ≫ p)
    have hvG : p.hom.app M φ ∈ G.obj M :=
      AddSubfunctor.mem_range.mpr ⟨(𝟙 M : (homFunctor M_fam M).1.obj M), by
        change p.hom.app M ((homMap M_fam φ).hom.app M (𝟙 M)) = p.hom.app M φ
        rw [homMap_app_apply, Category.comp_id]⟩
    have hGtop : G = ⊤ := by
      by_contra hne
      exact hv G (lt_top_iff_ne_top.mpr hne) hvG
    have : Epi (homMap M_fam φ ≫ p) := (AddSubfunctor.range_eq_top_iff _).mp hGtop
    obtain ⟨ψ₀, hψ₀⟩ := exists_homMap_eq (Projective.factorThru p (homMap M_fam φ ≫ p))
    have hη : homMap M_fam ψ₀ ≫ (homMap M_fam φ ≫ p) = p := by
      rw [hψ₀, Projective.factorThru_comp]
    have hIso : IsIso (φ ≫ ψ₀) :=
      hpMin (φ ≫ ψ₀) (by rwa [homMap_comp, Category.assoc])
    exact IsSplitMono.mk' ⟨ψ₀ ≫ inv (φ ≫ ψ₀), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
  · let ν : M ⟶ X := retraction φ
    have hφν : φ ≫ ν = 𝟙 X := IsSplitMono.id φ
    obtain ⟨Z, p', hp'⟩ := exists_isProjectiveCover M_fam hIndec G.toFunctor
    obtain ⟨hp'Epi, _⟩ := (isProjectiveCover_def p').mp hp'
    obtain ⟨g, hg₀⟩ := exists_homMap_eq (Projective.factorThru (p' ≫ G.ι) p)
    have hg : homMap M_fam g ≫ p = p' ≫ G.ι := by
      rw [hg₀, Projective.factorThru_comp]
    obtain ⟨ψ₀, hψ⟩ :=
      (AddFunctorCat.epi_iff_surjective_app p').mp hp'Epi M ⟨p.hom.app M φ, hmG⟩
    let ψ : Z ⟶ M := ψ₀
    have hgp : p.hom.app M (g ≫ ψ) = p.hom.app M φ := by
      calc p.hom.app M (g ≫ ψ) = (homMap M_fam g ≫ p).hom.app M ψ := rfl
        _ = (p' ≫ G.ι).hom.app M ψ := by rw [hg]
        _ = (p'.hom.app M ψ₀).1 := rfl
        _ = p.hom.app M φ := congrArg Subtype.val hψ
    have hker : p.hom.app M (g ≫ ψ - φ) = 0 := by
      have hsub : p.hom.app M (g ≫ ψ - φ) = p.hom.app M (g ≫ ψ) - p.hom.app M φ :=
        (p.hom.app M).hom.map_sub (g ≫ ψ) φ
      rw [hsub, hgp, sub_self]
    obtain ⟨ρ, hρ⟩ := (hpKer M (g ≫ ψ - φ)).mp hker
    have hgψ : g ≫ ψ = φ + f ≫ ρ := eq_add_of_sub_eq' hρ.symm
    have hnu : g ≫ (ψ ≫ ν) = 𝟙 X + f ≫ (ρ ≫ ν) := by
      calc g ≫ (ψ ≫ ν) = (g ≫ ψ) ≫ ν := (Category.assoc g ψ ν).symm
        _ = (φ + f ≫ ρ) ≫ ν := by rw [hgψ]
        _ = φ ≫ ν + (f ≫ ρ) ≫ ν := Preadditive.add_comp _ _ _ _ _ _
        _ = 𝟙 X + f ≫ (ρ ≫ ν) := by rw [hφν, Category.assoc]
    let u : X ⟶ X := 𝟙 X + f ≫ (ρ ≫ ν)
    have : IsIso u := hMin.isIso_id_add_comp (ρ ≫ ν)
    have hsplit : g ≫ ((ψ ≫ ν) ≫ inv u) = 𝟙 X := by
      rw [← Category.assoc g, hnu]; exact IsIso.hom_inv_id u
    have hhomSplit : homMap M_fam ((ψ ≫ ν) ≫ inv u) ≫ homMap M_fam g =
        𝟙 (homFunctor M_fam X) := by
      rw [← homMap_comp, hsplit, homMap_id]
    have : Epi (homMap M_fam g) :=
      @epi_of_epi _ _ _ _ _ (homMap M_fam ((ψ ≫ ν) ≫ inv u)) (homMap M_fam g)
        (hhomSplit.symm ▸ inferInstance)
    have hEpiComp : Epi (p' ≫ G.ι) := hg ▸ epi_comp (homMap M_fam g) p
    have : Epi G.ι := @epi_of_epi _ _ _ _ _ p' G.ι hEpiComp
    exact hGlt.ne ((AddSubfunctor.range_eq_top_iff G.ι).mpr inferInstance ▸ G.range_ι.symm)

/-- **Corollary 3.9**: for a minimal presentation `(f : X ⟶ Y, p : homFunctor X ⟶ F)`,
`X_F(M) = {p_M(φ) | φ : X ⟶ M is a split monomorphism}`. -/
theorem irredundantLocus_eq_setOf_isSplitMono (hIndec : ∀ i, Indecomposable (M_fam i))
    {X Y : AddSpan M_fam} {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p)
    (M : AddSpan M_fam) :
    irredundantLocus M F = { v | ∃ φ : X ⟶ M, IsSplitMono φ ∧ p.hom.app M φ = v } := by
  have hpEpi : Epi p := ((isPresentation_def f p).mp ((isMinimalPresentation_def f p).mp hMin).1).1
  ext v
  refine ⟨fun hv ↦ ?_, fun ⟨φ, hφ, hφv⟩ ↦
    hφv ▸ (mem_irredundantLocus_iff_isSplitMono hIndec hMin M φ).mpr hφ⟩
  obtain ⟨φ, rfl⟩ := (AddFunctorCat.epi_iff_surjective_app p).mp hpEpi M v
  exact ⟨φ, (mem_irredundantLocus_iff_isSplitMono hIndec hMin M φ).mp hv, rfl⟩

/-- **Proposition 3.8 (`prop:redundancycriterion`)**: if `F` has minimal presentation
`(f : X ⟶ Y, p : homFunctor X ⟶ F)`, then `F` is `M`-redundant if and only if `X` is not a direct
summand of `M`. -/
theorem isMRedundant_iff_not_isDirectSummand (hIndec : ∀ i, Indecomposable (M_fam i))
    {X Y : AddSpan M_fam} {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p)
    (M : AddSpan M_fam) :
    IsMRedundant M F ↔ ¬ IsDirectSummand X M := by
  rw [isMRedundant_iff_irredundantLocus_eq_empty,
    irredundantLocus_eq_setOf_isSplitMono hIndec hMin M, Set.eq_empty_iff_forall_notMem,
    isDirectSummand_def]
  exact ⟨fun h ⟨φ, hφ⟩ ↦ h (p.hom.app M φ) ⟨φ, hφ, rfl⟩,
    fun h v ⟨φ, hφ, _⟩ ↦ h ⟨φ, hφ⟩⟩

theorem isMIrredundant_iff_isDirectSummand (hIndec : ∀ i, Indecomposable (M_fam i))
    {X Y : AddSpan M_fam} {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p)
    (M : AddSpan M_fam) :
    IsMIrredundant M F ↔ IsDirectSummand X M := by
  rw [isMIrredundant_def, isMRedundant_iff_not_isDirectSummand hIndec hMin M, not_not]

/-- **Transitivity of `Aut M` on `X_F(M)`**: `irredundantLocus M F` is a single `Aut M`-orbit
(whenever non-empty). -/
theorem irredundantLocus_trans_aut (hIndec : ∀ i, Indecomposable (M_fam i))
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam)
    {v₁ v₂ : F.1.obj M} (hv₁ : v₁ ∈ irredundantLocus M F)
    (hv₂ : v₂ ∈ irredundantLocus M F) :
    ∃ g : Aut M, F.1.map g.asIso.hom v₁ = v₂ := by
  obtain ⟨X, Y, f, p, hMin⟩ := exists_isMinimalPresentation M_fam hIndec F
  rw [irredundantLocus_eq_setOf_isSplitMono hIndec hMin M] at hv₁ hv₂
  obtain ⟨φ₁, hφ₁, rfl⟩ := hv₁
  obtain ⟨φ₂, hφ₂, rfl⟩ := hv₂
  obtain ⟨g, hg⟩ := exists_aut_comp_eq_of_isSplitMono M_fam hIndec φ₁ φ₂
  refine ⟨g, ?_⟩
  have hnat : F.1.map g.asIso.hom (p.hom.app M φ₁) = p.hom.app M (φ₁ ≫ g.asIso.hom) :=
    (congrArg (fun θ ↦ θ φ₁) (p.hom.naturality g.asIso.hom)).symm
  rw [hnat, hg]

/-- **Transitivity of `Aut M` on `subfunctorLocus M H`**: for every `H : AddSubfunctor F`, any two
elements of `subfunctorLocus M H` lie in the same `Aut M`-orbit. -/
theorem subfunctorLocus_trans_aut (hIndec : ∀ i, Indecomposable (M_fam i))
    (M : AddSpan M_fam) {F : AddFunctorCat M_fam} (H : AddSubfunctor F)
    {v₁ v₂ : F.1.obj M} (hv₁ : v₁ ∈ subfunctorLocus M H)
    (hv₂ : v₂ ∈ subfunctorLocus M H) :
    ∃ g : Aut M, F.1.map g.asIso.hom v₁ = v₂ := by
  rw [subfunctorLocus_eq_image] at hv₁ hv₂
  obtain ⟨x₁, hx₁, rfl⟩ := hv₁
  obtain ⟨x₂, hx₂, rfl⟩ := hv₂
  obtain ⟨g, hg⟩ := irredundantLocus_trans_aut hIndec M H.toFunctor hx₁ hx₂
  exact ⟨g, congrArg Subtype.val hg⟩

theorem subfunctorLocus_eq_orbit (hIndec : ∀ i, Indecomposable (M_fam i))
    (M : AddSpan M_fam) {F : AddFunctorCat M_fam} (H : AddSubfunctor F)
    {v₀ : F.1.obj M} (hv₀ : v₀ ∈ subfunctorLocus M H) :
    subfunctorLocus M H = { v | ∃ g : Aut M, F.1.map g.asIso.hom v₀ = v } := by
  ext v
  exact ⟨fun hv ↦ subfunctorLocus_trans_aut hIndec M H hv₀ hv,
    fun ⟨g, hg⟩ ↦ hg ▸ subfunctorLocus_map_mem H g hv₀⟩

end MinimalPresentationCriterion

/-! ### 4. Irredundant hom-space bases and spanning theorems -/

/-- **Proposition 3.7 (part 1)**: if `H.toFunctor` is `M`-redundant, then
`irredundantVec K M H = 0`. -/
theorem irredundantVec_eq_zero_of_isMRedundant (K : Type v) [Field K] (M : AddSpan M_fam)
    {F : AddFunctorCat M_fam} {H : AddSubfunctor F} (hRed : IsMRedundant M H.toFunctor) :
    irredundantVec K M H = 0 := by
  apply fdRep_hom_one_ext
  have hemp : subfunctorLocus M H = ∅ :=
    (isMRedundant_toFunctor_iff_subfunctorLocus_eq_empty M H).mp hRed
  rw [irredundantVec_one]
  simp [hemp]

theorem irredundantVec_eq_zero_iff_isMRedundant (K : Type v) [Field K] (M : AddSpan M_fam)
    {F : AddFunctorCat M_fam} (H : AddSubfunctor F) :
    irredundantVec K M H = 0 ↔ IsMRedundant M H.toFunctor := by
  refine ⟨fun h0 ↦ ?_, irredundantVec_eq_zero_of_isMRedundant K M⟩
  by_contra hNotRed
  obtain ⟨v₀, hv₀⟩ := (isMIrredundant_toFunctor_iff_subfunctorLocus_nonempty M H).mp hNotRed
  have h1 : basisCoord K F M v₀ (fdRepHomLinearMap (irredundantVec K M H) (1 : K)) = 1 := by
    rw [irredundantVec_one]
    exact basisCoord_sum_basisVec_of_mem K F M
      ((subfunctorLocus M H).toFinite.mem_toFinset.mpr hv₀)
  rw [h0, fdRepHomLinearMap_zero, LinearMap.zero_apply, map_zero] at h1
  exact zero_ne_one h1

/-- **Proposition 3.7 (part 1, Hom version)**: if `H.toFunctor` is `M`-redundant, then
`irredundantHomOp K M H = 0`. -/
theorem irredundantHomOp_eq_zero_of_isMRedundant (K : Type v) [Field K] (M : AddSpan M_fam)
    {F G : AddFunctorCat M_fam} {H : AddSubfunctor (F ⊞ G)}
    (hRed : IsMRedundant M H.toFunctor) :
    irredundantHomOp K M H = 0 := by
  rw [irredundantHomOp_def, irredundantVec_eq_zero_of_isMRedundant K M hRed, map_zero]

theorem irredundantHomOp_eq_zero_iff_isMRedundant (K : Type v) [Field K] (M : AddSpan M_fam)
    {F G : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ G)) :
    irredundantHomOp K M H = 0 ↔ IsMRedundant M H.toFunctor := by
  rw [irredundantHomOp_def, LinearEquiv.map_eq_zero_iff,
    irredundantVec_eq_zero_iff_isMRedundant]

/-- Linear independence of `{L_H}` over `M`-irredundant subfunctors `H` (from disjoint non-empty
supports, Lemma 3.4). -/
theorem linearIndependent_irredundantVec (K : Type v) [Field K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) :
    LinearIndependent K
      (fun H : {H : AddSubfunctor F // IsMIrredundant M H.toFunctor} ↦
        irredundantVec K M H.1) := by
  rw [linearIndependent_iff']
  intro s c hsum H₀ hH₀
  obtain ⟨v₀, hv₀⟩ :=
    (isMIrredundant_toFunctor_iff_subfunctorLocus_nonempty M H₀.1).mp H₀.2
  have h0 : basisCoord K F M v₀
      (fdRepHomLinearMap
        (∑ H ∈ s, c H • irredundantVec K M H.1) (1 : K)) = 0 := by
    rw [hsum, fdRepHomLinearMap_zero, LinearMap.zero_apply, map_zero]
  rw [fdRepHomLinearMap_sum, LinearMap.sum_apply, map_sum,
    Finset.sum_eq_single H₀] at h0
  · rw [fdRepHomLinearMap_smul, LinearMap.smul_apply, map_smul, irredundantVec_one,
      basisCoord_sum_basisVec_of_mem K F M
        ((subfunctorLocus M H₀.1).toFinite.mem_toFinset.mpr hv₀),
      smul_eq_mul, mul_one] at h0
    exact h0
  · intro H _ hHH₀
    have hv₀Not : v₀ ∉ subfunctorLocus M H.1 :=
      Set.disjoint_left.mp
        (disjoint_subfunctorLocus M (fun heq ↦ hHH₀ (Subtype.ext heq.symm))) hv₀
    rw [fdRepHomLinearMap_smul, LinearMap.smul_apply, map_smul, irredundantVec_one,
      basisCoord_sum_basisVec_of_notMem K F M
        (fun h ↦ hv₀Not ((subfunctorLocus M H.1).toFinite.mem_toFinset.mp h)),
      smul_eq_mul, mul_zero]
  · intro hnot; exact absurd hH₀ hnot

section BasisAndSpan
variable [Finite ι] [∀ i, Finite (M_fam i)]

/-- **Proposition 3.7 (part 2)**: under indecomposability of `M_fam`, the family `{L_H}` indexed by
`M`-irredundant subfunctors `H : AddSubfunctor F` forms a `K`-basis of
`𝟙_ (FDRep K (Aut M)) ⟶ linearizeRep K F M`. -/
noncomputable def irredundantVecBasis (hIndec : ∀ i, Indecomposable (M_fam i))
    (K : Type v) [Field K] (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    Module.Basis {H : AddSubfunctor F // IsMIrredundant M H.toFunctor} K
      (𝟙_ (FDRep K (Aut M)) ⟶ linearizeRep K F M) := by
  let Irr := {H : AddSubfunctor F // IsMIrredundant M H.toFunctor}
  have : Fintype Irr := Fintype.ofFinite Irr
  refine Module.Basis.mk (linearIndependent_irredundantVec K M F) fun η _ ↦ ?_
  rw [Submodule.mem_span_range_iff_exists_fun]
  let rep (H : Irr) : F.1.obj M :=
    ((isMIrredundant_toFunctor_iff_subfunctorLocus_nonempty M H.1).mp H.2).some
  have hrep : ∀ H : Irr, rep H ∈ subfunctorLocus M H.1 := fun H ↦
    ((isMIrredundant_toFunctor_iff_subfunctorLocus_nonempty M H.1).mp H.2).some_mem
  refine ⟨fun H ↦ basisCoord K F M (rep H) (fdRepHomLinearMap η (1 : K)),
    fdRep_hom_one_ext <| eq_of_basisCoord_eq fun w ↦ ?_⟩
  let Hw : Irr := ⟨minSubfunctor M w,
    (isMIrredundant_toFunctor_iff_subfunctorLocus_nonempty M _).mpr
      ⟨w, mem_subfunctorLocus_minSubfunctor M w⟩⟩
  rw [fdRepHomLinearMap_sum, LinearMap.sum_apply, map_sum,
    Finset.sum_eq_single Hw]
  · rw [fdRepHomLinearMap_smul, LinearMap.smul_apply, map_smul, irredundantVec_one,
      basisCoord_sum_basisVec_of_mem K F M
        ((subfunctorLocus M Hw.1).toFinite.mem_toFinset.mpr
          (mem_subfunctorLocus_minSubfunctor M w)),
      smul_eq_mul, mul_one]
    obtain ⟨g, hg⟩ :=
      subfunctorLocus_trans_aut hIndec M Hw.1 (hrep Hw) (mem_subfunctorLocus_minSubfunctor M w)
    rw [← hg]
    exact (basisCoord_invariant_map η g (rep Hw)).symm
  · intro H _ hHHw
    have hwNot : w ∉ subfunctorLocus M H.1 := fun hm ↦
      hHHw (Subtype.ext (mem_subfunctorLocus_iff_eq_minSubfunctor.mp hm))
    rw [fdRepHomLinearMap_smul, LinearMap.smul_apply, map_smul, irredundantVec_one,
      basisCoord_sum_basisVec_of_notMem K F M
        (fun h ↦ hwNot ((subfunctorLocus M H.1).toFinite.mem_toFinset.mp h)),
      smul_eq_mul, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ Hw) hnot

@[simp] theorem irredundantVecBasis_apply (hIndec : ∀ i, Indecomposable (M_fam i))
    (K : Type v) [Field K] (M : AddSpan M_fam) (F : AddFunctorCat M_fam)
    (H : {H : AddSubfunctor F // IsMIrredundant M H.toFunctor}) :
    irredundantVecBasis hIndec K M F H = irredundantVec K M H.1 := by
  simp [irredundantVecBasis]

/-- **Proposition 3.7 (Hom-space basis version)**: `{irredundantHomOp K M H}` indexed by
`M`-irredundant subfunctors `H : AddSubfunctor (F ⊞ G)` forms a `K`-basis of
`linearizeRep K F M ⟶ linearizeRep K G M`. -/
noncomputable def irredundantHomOpBasis (hIndec : ∀ i, Indecomposable (M_fam i))
    (K : Type v) [Field K] (M : AddSpan M_fam) (F G : AddFunctorCat M_fam) :
    Module.Basis {H : AddSubfunctor (F ⊞ G) // IsMIrredundant M H.toFunctor} K
      (linearizeRep K F M ⟶ linearizeRep K G M) :=
  (irredundantVecBasis hIndec K M (F ⊞ G)).map (homOneBiprodEquiv K M F G)

@[simp] theorem irredundantHomOpBasis_apply (hIndec : ∀ i, Indecomposable (M_fam i))
    (K : Type v) [Field K] (M : AddSpan M_fam) (F G : AddFunctorCat M_fam)
    (H : {H : AddSubfunctor (F ⊞ G) // IsMIrredundant M H.toFunctor}) :
    irredundantHomOpBasis hIndec K M F G H = irredundantHomOp K M H.1 := by
  simp [irredundantHomOpBasis, irredundantHomOp_def]

/-- `{subfunctorVec K M H | H : AddSubfunctor F}` spans `𝟙_ (FDRep K (Aut M)) ⟶ linearizeRep K F M`.
-/
theorem span_subfunctorVec_eq_top (hIndec : ∀ i, Indecomposable (M_fam i))
    (K : Type v) [Field K] (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    Submodule.span K (Set.range (subfunctorVec K M (F := F))) = ⊤ := by
  rw [eq_top_iff, ← (irredundantVecBasis hIndec K M F).span_eq, Submodule.span_le]
  rintro _ ⟨H, rfl⟩
  rw [irredundantVecBasis_apply, irredundantVec_eq_alternating_sum]
  exact sum_mem fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- **Proposition 2.5**: `{homSpanOp K M H | H : AddSubfunctor (F ⊞ G)}` (`{T_H}_{H ⊆ F ⊕ G}`) spans
`linearizeRep K F M ⟶ linearizeRep K G M`. -/
theorem span_homSpanOp_eq_top (hIndec : ∀ i, Indecomposable (M_fam i))
    (K : Type v) [Field K] (M : AddSpan M_fam) (F G : AddFunctorCat M_fam) :
    Submodule.span K (Set.range (homSpanOp K M (F := F) (G := G))) = ⊤ := by
  rw [eq_top_iff, ← (irredundantHomOpBasis hIndec K M F G).span_eq, Submodule.span_le]
  rintro _ ⟨H, rfl⟩
  rw [irredundantHomOpBasis_apply, irredundantHomOp_eq_alternating_sum]
  exact sum_mem fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end BasisAndSpan
end RedundancyAndBasis

end Papers.arxiv_2603_26368
