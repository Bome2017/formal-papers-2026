module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Burrieza, "Definability of
   Functional Properties in the Basic Modal-Temporal Language over Ordered Frames",
   arXiv:2607.01110 (v1), https://arxiv.org/abs/2607.01110. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01110.MinimalFrames

/-!
# Arrow-Style Characterisations and Base Defining Schemas under U-Dom

This module formalizes the first part of Section 4.3.2 of Alfredo Burrieza, *"Definability of
Functional Properties in the Basic Modal-Temporal Language over Ordered Frames"*
(`arXiv:2607.01110v1`), establishing arrow-style aggregate characterisations over Uniform-Domain
(`IsUDom`) functional frames and the U-Dom defining schemas for totality, surjectivity,
non-totality, constancy, and injectivity (continued in `UniformDomainClassification.lean`):

- **Arrow-style aggregate characterisations under U-Dom (Theorem 4.11)**: over U-Dom frames,
  where every active
  accessibility function out of $w$ has domain
  $\mathrm{Dom}_U(\mathcal{F}_w) = \mathrm{Dom}(\mathcal{F}_w)$, injectivity and constancy in
  linear orders ($\mathsf{LO}, \mathsf{sLO}$) together with monotonicity, strict monotonicity,
  antitonicity, and strict antitonicity across all order types recover exact aggregate
  image-inclusion characterisations over $\mathrm{Dom}_U(\mathcal{F}_w)$ (alongside totality and
  surjectivity on all coordinates).
- **U-Dom modal-temporal defining schemas (base properties)**: modal-depth bounds for all U-Dom
  schemas and frame-validity equivalences / `SingleFormulaDefinesPropIn` theorems over
  `udomOrderFrameClass O` for totality, surjectivity, non-totality, constancy, and injectivity
  under both standard ($G, H$) and strict ($G^\ast, H^\ast$) temporal semantics.

## Main declarations

- `Papers.arxiv_2607_01110.FunctionalFrame.satisfiesFuncProp_injectivity_iff_of_isUDom`,
  `Papers.arxiv_2607_01110.FunctionalFrame.satisfiesFuncProp_constancy_iff_of_isUDom`,
  `Papers.arxiv_2607_01110.FunctionalFrame.satisfiesFuncProp_monotonicity_iff_of_isUDom`,
  `Papers.arxiv_2607_01110.FunctionalFrame.satisfiesFuncProp_strictMonotonicity_iff_of_isUDom`,
  `Papers.arxiv_2607_01110.FunctionalFrame.satisfiesFuncProp_antitonicity_iff_of_isUDom`,
  `Papers.arxiv_2607_01110.FunctionalFrame.satisfiesFuncProp_strictAntitonicity_iff_of_isUDom`,
  `Papers.arxiv_2607_01110.FunctionalFrame.udom_linear_arrow_characterizations`,
  `Papers.arxiv_2607_01110.udom_order_arrow_characterizations`
- `Papers.arxiv_2607_01110.validInFrame_formNtot2_iff_nonTotality_of_isUDom`,
  `Papers.arxiv_2607_01110.validInFrame_formUDCon_iff_constancy_of_isUDom`,
  `Papers.arxiv_2607_01110.validInFrame_formUDInj_standard_iff_injectivity_of_isUDom`,
  `Papers.arxiv_2607_01110.validInFrame_formUDInj_strict_iff_injectivity_of_isUDom`

## Source correspondence

- `Functional_definibilidad_ordered_frames.tex`:
  - Section 4.3.2 `\label{thm:UDom-arrow-characterizations}` (Theorem 4.11, lines 1268–1316)
  - Section 4.3.2 U-Dom defining schemas for totality, surjectivity, non-totality, constancy, and
    injectivity (lines 1320–1343)

## Formalization Notes

None in the arrow-style characterisations and base U-Dom defining schemas formalized here
(see `UniformDomainClassification.lean` for the strict-semantics label note on
$(UD\text{-}Inc)_\ast$ and $(UD\text{-}Dec)_\ast$).
-/

public section

namespace Papers.arxiv_2607_01110

open Set

universe u

/-! ### Part 1: Arrow-Style Aggregate Characterisations under U-Dom (Theorem 4.11) -/

section ArrowCharacterisations

private lemma forall_hasFunc_dom_subset_iff_of_isUDom {W : Type u} {F : FunctionalFrame W}
    (hU : F.IsUDom) (srcSeg : ∀ w : W, F.T w → Set (F.T w))
    (tgtOp : ∀ w' : W, Set (F.T w') → Set (F.T w')) (coordOp : Set F.Coord → Set F.Coord)
    (hfib : ∀ (w w' : W) (t : F.T w) (u : F.T w'),
      (⟨w', u⟩ : F.Coord) ∈ coordOp (F.fwImage w {t}) ↔
        u ∈ tgtOp w' ((F.func w w').image {t})) :
    (∀ w w' : W, F.hasFunc w w' →
      ∀ t ∈ (F.func w w').Dom,
        (F.func w w').image (srcSeg w t) ⊆ tgtOp w' ((F.func w w').image {t})) ↔
      ∀ (w : W), ∀ t ∈ F.fwDom w,
        F.fwImage w (srcSeg w t) ⊆ coordOp (F.fwImage w {t}) := by
  constructor
  · rintro hper w t ht ⟨w', u⟩ hu
    rcases F.toCoord_mem_fwImage.mp hu with ⟨s, hs, hus⟩
    have hw' : F.hasFunc w w' := ⟨s, hus.1⟩
    have ht_dom : t ∈ (F.func w w').Dom := (hU.dom_eq_fwDom hw').symm ▸ ht
    exact (hfib w w' t u).mpr (hper w w' hw' t ht_dom ⟨s, hs, hus⟩)
  · intro hagg w w' hw' t ht_dom u hu_img
    have ht_fw : t ∈ F.fwDom w := F.mem_fwDom.mpr ⟨w', ht_dom⟩
    have hu_fw : (⟨w', u⟩ : F.Coord) ∈ F.fwImage w (srcSeg w t) :=
      F.toCoord_mem_fwImage.mpr hu_img
    exact (hfib w w' t u).mp (hagg w t ht_fw hu_fw)

private lemma pfun_image_union_eq {A B : Type*} (f : A →. B) (X Y : Set A) :
    f.image (X ∪ Y) = f.image X ∪ f.image Y := by
  ext b
  simp only [PFun.mem_image, mem_union]
  exact ⟨fun ⟨a, ha, hb⟩ ↦ ha.elim (fun h ↦ Or.inl ⟨a, h, hb⟩) (fun h ↦ Or.inr ⟨a, h, hb⟩),
    fun h ↦ h.elim (fun ⟨a, ha, hb⟩ ↦ ⟨a, Or.inl ha, hb⟩) (fun ⟨a, ha, hb⟩ ↦ ⟨a, Or.inr ha, hb⟩)⟩

private lemma pfun_dom_iff_of_subset {A B : Type*} {f : A →. B}
    (setOp : Set B → Set B) (ptOp : B → Set B) (seg : A → Set A)
    (hop : ∀ a b, b ∈ f a → setOp (f.image {a}) = ptOp b)
    (hsing : ∀ a : A, ∀ b ∈ f a, f.image (seg a) ⊆ ptOp b) :
    ∀ a ∈ f.Dom, f.image (seg a) ⊆ setOp (f.image {a}) := fun a ha ↦ by
  rw [hop a _ (Part.get_mem ha)]; exact hsing a _ (Part.get_mem ha)

private lemma pfun_mem_of_dom_subset {A B : Type*} {f : A →. B}
    (setOp : Set B → Set B) (ptOp : B → Set B) (seg : A → Set A)
    (hop : ∀ a b, b ∈ f a → setOp (f.image {a}) = ptOp b)
    (hdom : ∀ a ∈ f.Dom, f.image (seg a) ⊆ setOp (f.image {a})) :
    ∀ a : A, ∀ b ∈ f a, f.image (seg a) ⊆ ptOp b := fun a b hb ↦ by
  have hsub := hdom a hb.1; rwa [hop a b hb] at hsub

namespace FunctionalFrame

variable {W : Type u} (F : FunctionalFrame W)

/-- Over linearly connected flow relations, a U-Dom functional frame $\Sigma$ satisfies injectivity
iff for every flow $w \in W$ and every $t \in \mathrm{Dom}_U(\mathcal{F}_w)$,
$\mathcal{F}_w(t\!\downarrow^\ast) \cup \mathcal{F}_w(t\!\uparrow^\ast) \subseteq
\mathcal{F}_w(\{t\})\!\downarrow^\ast \cup \mathcal{F}_w(\{t\})\!\uparrow^\ast$. -/
theorem satisfiesFuncProp_injectivity_iff_of_isUDom_conn
    (hconn : ∀ w : W, IsLinearConnectedRel (F.R w)) (hU : F.IsUDom) :
    F.SatisfiesFuncProp .injectivity ↔
      ∀ (w : W), ∀ t ∈ F.fwDom w,
        F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t) ⊆
          setStrictPred F.coordRel (F.fwImage w {t}) ∪
            setStrictSucc F.coordRel (F.fwImage w {t}) := by
  rw [F.satisfiesFuncProp_iff]
  have hper :
      (∀ w w' : W, F.hasFunc w w' →
        FuncProp.injectivity.Holds (F.R w) (F.R w') (F.func w w')) ↔
      ∀ w w' : W, F.hasFunc w w' →
        ∀ t ∈ (F.func w w').Dom,
          (F.func w w').image (strictPred (F.R w) t ∪ strictSucc (F.R w) t) ⊆
            setStrictPred (F.R w') ((F.func w w').image {t}) ∪
              setStrictSucc (F.R w') ((F.func w w').image {t}) := by
    refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
    rw [FuncProp.holds_injectivity, isInjectivePFun_iff_setStrict_subset (hconn w) (hconn w')]
    refine forall₂_congr fun t _ ↦ ?_; rw [pfun_image_union_eq]
  rw [hper, forall_hasFunc_dom_subset_iff_of_isUDom hU
    (fun w t ↦ strictPred (F.R w) t ∪ strictSucc (F.R w) t)
    (fun w' Z ↦ setStrictPred (F.R w') Z ∪ setStrictSucc (F.R w') Z)
    (fun Y ↦ setStrictPred F.coordRel Y ∪ setStrictSucc F.coordRel Y)
    (fun _ _ _ _ ↦ by
      simp only [mem_union, F.toCoord_mem_setStrictPred_fwImage,
        F.toCoord_mem_setStrictSucc_fwImage])]
  refine forall₂_congr fun w t ↦ imp_congr_right fun _ ↦ ?_; rw [F.fwImage_union]

/-- Over linearly ordered or strictly linearly ordered flows ($\mathsf{O} \in
\{\mathsf{LO}, \mathsf{sLO}\}$), a U-Dom functional frame $\Sigma$ satisfies injectivity iff for
every $w \in W$ and $t \in \mathrm{Dom}_U(\mathcal{F}_w)$,
$\mathcal{F}_w(t\!\downarrow^\ast) \cup \mathcal{F}_w(t\!\uparrow^\ast) \subseteq
\mathcal{F}_w(\{t\})\!\downarrow^\ast \cup \mathcal{F}_w(\{t\})\!\uparrow^\ast$. -/
theorem satisfiesFuncProp_injectivity_iff_of_isUDom {O : OrderType}
    (hO : O = .LO ∨ O = .sLO) (hF : F.IsOfOrderType O) (hU : F.IsUDom) :
    F.SatisfiesFuncProp .injectivity ↔
      ∀ (w : W), ∀ t ∈ F.fwDom w,
        F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t) ⊆
          setStrictPred F.coordRel (F.fwImage w {t}) ∪
            setStrictSucc F.coordRel (F.fwImage w {t}) :=
  F.satisfiesFuncProp_injectivity_iff_of_isUDom_conn
    (fun w ↦ (hF w).toIsLinearConnectedRel hO) hU

/-- Over linearly connected flow relations, a U-Dom functional frame $\Sigma$ satisfies constancy
iff for every flow $w \in W$ and every $t \in \mathrm{Dom}_U(\mathcal{F}_w)$,
$\mathcal{F}_w(t\!\downarrow^\ast) \cup \mathcal{F}_w(t\!\uparrow^\ast) \subseteq
\mathcal{F}_w(\{t\})$. -/
theorem satisfiesFuncProp_constancy_iff_of_isUDom_conn
    (hconn : ∀ w : W, IsLinearConnectedRel (F.R w)) (hU : F.IsUDom) :
    F.SatisfiesFuncProp .constancy ↔
      ∀ (w : W), ∀ t ∈ F.fwDom w,
        F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t) ⊆
          F.fwImage w {t} := by
  rw [F.satisfiesFuncProp_iff]
  have hper :
      (∀ w w' : W, F.hasFunc w w' →
        FuncProp.constancy.Holds (F.R w) (F.R w') (F.func w w')) ↔
      ∀ w w' : W, F.hasFunc w w' →
        ∀ t ∈ (F.func w w').Dom,
          (F.func w w').image (strictPred (F.R w) t ∪ strictSucc (F.R w) t) ⊆
            (F.func w w').image {t} := by
    refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
    rw [FuncProp.holds_constancy, isConstantPFun_iff_image_singleton_subset (hconn w)]
    refine forall₂_congr fun t _ ↦ ?_; rw [pfun_image_union_eq]
  rw [hper, forall_hasFunc_dom_subset_iff_of_isUDom hU
    (fun w t ↦ strictPred (F.R w) t ∪ strictSucc (F.R w) t)
    (fun _ Z ↦ Z) id (fun _ _ _ _ ↦ F.toCoord_mem_fwImage)]
  refine forall₂_congr fun w t ↦ imp_congr_right fun _ ↦ ?_; rw [F.fwImage_union]; rfl

/-- Over linearly ordered or strictly linearly ordered flows ($\mathsf{O} \in
\{\mathsf{LO}, \mathsf{sLO}\}$), a U-Dom functional frame $\Sigma$ satisfies constancy iff for
every $w \in W$ and $t \in \mathrm{Dom}_U(\mathcal{F}_w)$,
$\mathcal{F}_w(t\!\downarrow^\ast) \cup \mathcal{F}_w(t\!\uparrow^\ast) \subseteq
\mathcal{F}_w(\{t\})$. -/
theorem satisfiesFuncProp_constancy_iff_of_isUDom {O : OrderType}
    (hO : O = .LO ∨ O = .sLO) (hF : F.IsOfOrderType O) (hU : F.IsUDom) :
    F.SatisfiesFuncProp .constancy ↔
      ∀ (w : W), ∀ t ∈ F.fwDom w,
        F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t) ⊆
          F.fwImage w {t} :=
  F.satisfiesFuncProp_constancy_iff_of_isUDom_conn
    (fun w ↦ (hF w).toIsLinearConnectedRel hO) hU

/-- Arrow-style aggregate characterisations of totality, injectivity, surjectivity, and constancy
over linearly ordered or strictly linearly ordered U-Dom functional frames. -/
theorem udom_linear_arrow_characterizations {O : OrderType}
    (hO : O = .LO ∨ O = .sLO) (hF : F.IsOfOrderType O) (hU : F.IsUDom) :
    (F.SatisfiesFuncProp .totality ↔
      ∀ (w : W) (t : F.T w),
        F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t) ⊆
          setStrictPred F.coordRel (F.fwImage w {t}) ∪
            setWeakSucc F.coordRel (F.fwImage w {t})) ∧
    (F.SatisfiesFuncProp .injectivity ↔
      ∀ (w : W), ∀ t ∈ F.fwDom w,
        F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t) ⊆
          setStrictPred F.coordRel (F.fwImage w {t}) ∪
            setStrictSucc F.coordRel (F.fwImage w {t})) ∧
    (F.SatisfiesFuncProp .surjectivity ↔
      ∀ (w : W) (t : F.T w),
        setStrictPred F.coordRel (F.fwImage w {t}) ∪
          setStrictSucc F.coordRel (F.fwImage w {t}) ⊆
            F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t)) ∧
    (F.SatisfiesFuncProp .constancy ↔
      ∀ (w : W), ∀ t ∈ F.fwDom w,
        F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t) ⊆
          F.fwImage w {t}) :=
  ⟨F.satisfiesFuncProp_totality_iff_of_orderType hO hF,
   F.satisfiesFuncProp_injectivity_iff_of_isUDom hO hF hU,
   F.satisfiesFuncProp_surjectivity_iff_of_orderType hO hF,
   F.satisfiesFuncProp_constancy_iff_of_isUDom hO hF hU⟩

/-- A U-Dom functional frame $\Sigma$ satisfies monotonicity iff for every $w \in W$ and every
$t \in \mathrm{Dom}_U(\mathcal{F}_w)$,
$\mathcal{F}_w(t\!\uparrow^\ast) \subseteq \mathcal{F}_w(\{t\})\!\uparrow$. -/
theorem satisfiesFuncProp_monotonicity_iff_of_isUDom (hU : F.IsUDom) :
    F.SatisfiesFuncProp .monotonicity ↔
      ∀ (w : W), ∀ t ∈ F.fwDom w,
        F.fwImage w (strictSucc (F.R w) t) ⊆
          setWeakSucc F.coordRel (F.fwImage w {t}) := by
  rw [F.satisfiesFuncProp_iff]
  have hper :
      (∀ w w' : W, F.hasFunc w w' →
        FuncProp.monotonicity.Holds (F.R w) (F.R w') (F.func w w')) ↔
      ∀ w w' : W, F.hasFunc w w' →
        ∀ t ∈ (F.func w w').Dom,
          (F.func w w').image (strictSucc (F.R w) t) ⊆
            setWeakSucc (F.R w') ((F.func w w').image {t}) :=
    forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ isIncreasingPFun_iff_setWeakSucc_subset
  exact hper.trans (forall_hasFunc_dom_subset_iff_of_isUDom hU
    (fun w t ↦ strictSucc (F.R w) t)
    (fun w' Z ↦ setWeakSucc (F.R w') Z)
    (fun Y ↦ setWeakSucc F.coordRel Y)
    (fun _ _ _ _ ↦ F.toCoord_mem_setWeakSucc_fwImage))

/-- Past-segment dual characterisation of monotonicity for U-Dom frames: $\Sigma$ satisfies
monotonicity iff for every $w \in W$ and $t \in \mathrm{Dom}_U(\mathcal{F}_w)$,
$\mathcal{F}_w(t\!\downarrow^\ast) \subseteq \mathcal{F}_w(\{t\})\!\downarrow$. -/
theorem satisfiesFuncProp_monotonicity_iff_strictPred_of_isUDom (hU : F.IsUDom) :
    F.SatisfiesFuncProp .monotonicity ↔
      ∀ (w : W), ∀ t ∈ F.fwDom w,
        F.fwImage w (strictPred (F.R w) t) ⊆
          setWeakPred F.coordRel (F.fwImage w {t}) := by
  rw [F.satisfiesFuncProp_iff]
  have hper :
      (∀ w w' : W, F.hasFunc w w' →
        FuncProp.monotonicity.Holds (F.R w) (F.R w') (F.func w w')) ↔
      ∀ w w' : W, F.hasFunc w w' →
        ∀ t ∈ (F.func w w').Dom,
          (F.func w w').image (strictPred (F.R w) t) ⊆
            setWeakPred (F.R w') ((F.func w w').image {t}) := by
    refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
    rw [FuncProp.holds_monotonicity, isIncreasingPFun_iff_strictPred_subset]
    exact ⟨pfun_dom_iff_of_subset _ _ _ (fun _ _ hb ↦ setWeakPred_pfun_image_singleton_of_mem
        (F.R w') _ hb),
      pfun_mem_of_dom_subset _ _ _ (fun _ _ hb ↦ setWeakPred_pfun_image_singleton_of_mem
        (F.R w') _ hb)⟩
  exact hper.trans (forall_hasFunc_dom_subset_iff_of_isUDom hU
    (fun w t ↦ strictPred (F.R w) t)
    (fun w' Z ↦ setWeakPred (F.R w') Z)
    (fun Y ↦ setWeakPred F.coordRel Y)
    (fun _ _ _ _ ↦ F.toCoord_mem_setWeakPred_fwImage))

/-- A U-Dom functional frame $\Sigma$ satisfies strict monotonicity iff for every $w \in W$ and
every $t \in \mathrm{Dom}_U(\mathcal{F}_w)$,
$\mathcal{F}_w(t\!\uparrow^\ast) \subseteq \mathcal{F}_w(\{t\})\!\uparrow^\ast$. -/
theorem satisfiesFuncProp_strictMonotonicity_iff_of_isUDom (hU : F.IsUDom) :
    F.SatisfiesFuncProp .strictMonotonicity ↔
      ∀ (w : W), ∀ t ∈ F.fwDom w,
        F.fwImage w (strictSucc (F.R w) t) ⊆
          setStrictSucc F.coordRel (F.fwImage w {t}) := by
  rw [F.satisfiesFuncProp_iff]
  have hper :
      (∀ w w' : W, F.hasFunc w w' →
        FuncProp.strictMonotonicity.Holds (F.R w) (F.R w') (F.func w w')) ↔
      ∀ w w' : W, F.hasFunc w w' →
        ∀ t ∈ (F.func w w').Dom,
          (F.func w w').image (strictSucc (F.R w) t) ⊆
            setStrictSucc (F.R w') ((F.func w w').image {t}) :=
    forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
      isStrictlyIncreasingPFun_iff_setStrictSucc_subset
  exact hper.trans (forall_hasFunc_dom_subset_iff_of_isUDom hU
    (fun w t ↦ strictSucc (F.R w) t)
    (fun w' Z ↦ setStrictSucc (F.R w') Z)
    (fun Y ↦ setStrictSucc F.coordRel Y)
    (fun _ _ _ _ ↦ F.toCoord_mem_setStrictSucc_fwImage))

/-- Past-segment dual characterisation of strict monotonicity for U-Dom frames: $\Sigma$ satisfies
strict monotonicity iff for every $w \in W$ and $t \in \mathrm{Dom}_U(\mathcal{F}_w)$,
$\mathcal{F}_w(t\!\downarrow^\ast) \subseteq \mathcal{F}_w(\{t\})\!\downarrow^\ast$. -/
theorem satisfiesFuncProp_strictMonotonicity_iff_strictPred_of_isUDom (hU : F.IsUDom) :
    F.SatisfiesFuncProp .strictMonotonicity ↔
      ∀ (w : W), ∀ t ∈ F.fwDom w,
        F.fwImage w (strictPred (F.R w) t) ⊆
          setStrictPred F.coordRel (F.fwImage w {t}) := by
  rw [F.satisfiesFuncProp_iff]
  have hper :
      (∀ w w' : W, F.hasFunc w w' →
        FuncProp.strictMonotonicity.Holds (F.R w) (F.R w') (F.func w w')) ↔
      ∀ w w' : W, F.hasFunc w w' →
        ∀ t ∈ (F.func w w').Dom,
          (F.func w w').image (strictPred (F.R w) t) ⊆
            setStrictPred (F.R w') ((F.func w w').image {t}) := by
    refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
    rw [FuncProp.holds_strictMonotonicity, isStrictlyIncreasingPFun_iff_strictPred_subset]
    exact ⟨pfun_dom_iff_of_subset _ _ _ (fun _ _ hb ↦ setStrictPred_pfun_image_singleton_of_mem
        (F.R w') _ hb),
      pfun_mem_of_dom_subset _ _ _ (fun _ _ hb ↦ setStrictPred_pfun_image_singleton_of_mem
        (F.R w') _ hb)⟩
  exact hper.trans (forall_hasFunc_dom_subset_iff_of_isUDom hU
    (fun w t ↦ strictPred (F.R w) t)
    (fun w' Z ↦ setStrictPred (F.R w') Z)
    (fun Y ↦ setStrictPred F.coordRel Y)
    (fun _ _ _ _ ↦ F.toCoord_mem_setStrictPred_fwImage))

/-- A U-Dom functional frame $\Sigma$ satisfies antitonicity iff for every $w \in W$ and every
$t \in \mathrm{Dom}_U(\mathcal{F}_w)$,
$\mathcal{F}_w(t\!\uparrow^\ast) \subseteq \mathcal{F}_w(\{t\})\!\downarrow$. -/
theorem satisfiesFuncProp_antitonicity_iff_of_isUDom (hU : F.IsUDom) :
    F.SatisfiesFuncProp .antitonicity ↔
      ∀ (w : W), ∀ t ∈ F.fwDom w,
        F.fwImage w (strictSucc (F.R w) t) ⊆
          setWeakPred F.coordRel (F.fwImage w {t}) := by
  rw [F.satisfiesFuncProp_iff]
  have hper :
      (∀ w w' : W, F.hasFunc w w' →
        FuncProp.antitonicity.Holds (F.R w) (F.R w') (F.func w w')) ↔
      ∀ w w' : W, F.hasFunc w w' →
        ∀ t ∈ (F.func w w').Dom,
          (F.func w w').image (strictSucc (F.R w) t) ⊆
            setWeakPred (F.R w') ((F.func w w').image {t}) :=
    forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ isDecreasingPFun_iff_setWeakPred_subset
  exact hper.trans (forall_hasFunc_dom_subset_iff_of_isUDom hU
    (fun w t ↦ strictSucc (F.R w) t)
    (fun w' Z ↦ setWeakPred (F.R w') Z)
    (fun Y ↦ setWeakPred F.coordRel Y)
    (fun _ _ _ _ ↦ F.toCoord_mem_setWeakPred_fwImage))

/-- Past-segment dual characterisation of antitonicity for U-Dom frames: $\Sigma$ satisfies
antitonicity iff for every $w \in W$ and $t \in \mathrm{Dom}_U(\mathcal{F}_w)$,
$\mathcal{F}_w(t\!\downarrow^\ast) \subseteq \mathcal{F}_w(\{t\})\!\uparrow$. -/
theorem satisfiesFuncProp_antitonicity_iff_strictPred_of_isUDom (hU : F.IsUDom) :
    F.SatisfiesFuncProp .antitonicity ↔
      ∀ (w : W), ∀ t ∈ F.fwDom w,
        F.fwImage w (strictPred (F.R w) t) ⊆
          setWeakSucc F.coordRel (F.fwImage w {t}) := by
  rw [F.satisfiesFuncProp_iff]
  have hper :
      (∀ w w' : W, F.hasFunc w w' →
        FuncProp.antitonicity.Holds (F.R w) (F.R w') (F.func w w')) ↔
      ∀ w w' : W, F.hasFunc w w' →
        ∀ t ∈ (F.func w w').Dom,
          (F.func w w').image (strictPred (F.R w) t) ⊆
            setWeakSucc (F.R w') ((F.func w w').image {t}) := by
    refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
    rw [FuncProp.holds_antitonicity, isDecreasingPFun_iff_strictPred_subset]
    exact ⟨pfun_dom_iff_of_subset _ _ _ (fun _ _ hb ↦ setWeakSucc_pfun_image_singleton_of_mem
        (F.R w') _ hb),
      pfun_mem_of_dom_subset _ _ _ (fun _ _ hb ↦ setWeakSucc_pfun_image_singleton_of_mem
        (F.R w') _ hb)⟩
  exact hper.trans (forall_hasFunc_dom_subset_iff_of_isUDom hU
    (fun w t ↦ strictPred (F.R w) t)
    (fun w' Z ↦ setWeakSucc (F.R w') Z)
    (fun Y ↦ setWeakSucc F.coordRel Y)
    (fun _ _ _ _ ↦ F.toCoord_mem_setWeakSucc_fwImage))

/-- A U-Dom functional frame $\Sigma$ satisfies strict antitonicity iff for every $w \in W$ and
every $t \in \mathrm{Dom}_U(\mathcal{F}_w)$,
$\mathcal{F}_w(t\!\uparrow^\ast) \subseteq \mathcal{F}_w(\{t\})\!\downarrow^\ast$. -/
theorem satisfiesFuncProp_strictAntitonicity_iff_of_isUDom (hU : F.IsUDom) :
    F.SatisfiesFuncProp .strictAntitonicity ↔
      ∀ (w : W), ∀ t ∈ F.fwDom w,
        F.fwImage w (strictSucc (F.R w) t) ⊆
          setStrictPred F.coordRel (F.fwImage w {t}) := by
  rw [F.satisfiesFuncProp_iff]
  have hper :
      (∀ w w' : W, F.hasFunc w w' →
        FuncProp.strictAntitonicity.Holds (F.R w) (F.R w') (F.func w w')) ↔
      ∀ w w' : W, F.hasFunc w w' →
        ∀ t ∈ (F.func w w').Dom,
          (F.func w w').image (strictSucc (F.R w) t) ⊆
            setStrictPred (F.R w') ((F.func w w').image {t}) :=
    forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
      isStrictlyDecreasingPFun_iff_setStrictPred_subset
  exact hper.trans (forall_hasFunc_dom_subset_iff_of_isUDom hU
    (fun w t ↦ strictSucc (F.R w) t)
    (fun w' Z ↦ setStrictPred (F.R w') Z)
    (fun Y ↦ setStrictPred F.coordRel Y)
    (fun _ _ _ _ ↦ F.toCoord_mem_setStrictPred_fwImage))

/-- Past-segment dual characterisation of strict antitonicity for U-Dom frames: $\Sigma$ satisfies
strict antitonicity iff for every $w \in W$ and $t \in \mathrm{Dom}_U(\mathcal{F}_w)$,
$\mathcal{F}_w(t\!\downarrow^\ast) \subseteq \mathcal{F}_w(\{t\})\!\uparrow^\ast$. -/
theorem satisfiesFuncProp_strictAntitonicity_iff_strictPred_of_isUDom (hU : F.IsUDom) :
    F.SatisfiesFuncProp .strictAntitonicity ↔
      ∀ (w : W), ∀ t ∈ F.fwDom w,
        F.fwImage w (strictPred (F.R w) t) ⊆
          setStrictSucc F.coordRel (F.fwImage w {t}) := by
  rw [F.satisfiesFuncProp_iff]
  have hper :
      (∀ w w' : W, F.hasFunc w w' →
        FuncProp.strictAntitonicity.Holds (F.R w) (F.R w') (F.func w w')) ↔
      ∀ w w' : W, F.hasFunc w w' →
        ∀ t ∈ (F.func w w').Dom,
          (F.func w w').image (strictPred (F.R w) t) ⊆
            setStrictSucc (F.R w') ((F.func w w').image {t}) := by
    refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
    rw [FuncProp.holds_strictAntitonicity, isStrictlyDecreasingPFun_iff_strictPred_subset]
    exact ⟨pfun_dom_iff_of_subset _ _ _ (fun _ _ hb ↦ setStrictSucc_pfun_image_singleton_of_mem
        (F.R w') _ hb),
      pfun_mem_of_dom_subset _ _ _ (fun _ _ hb ↦ setStrictSucc_pfun_image_singleton_of_mem
        (F.R w') _ hb)⟩
  exact hper.trans (forall_hasFunc_dom_subset_iff_of_isUDom hU
    (fun w t ↦ strictPred (F.R w) t)
    (fun w' Z ↦ setStrictSucc (F.R w') Z)
    (fun Y ↦ setStrictSucc F.coordRel Y)
    (fun _ _ _ _ ↦ F.toCoord_mem_setStrictSucc_fwImage))

end FunctionalFrame

/-- Arrow-style aggregate characterisations of monotonicity, strict monotonicity, antitonicity, and
strict antitonicity for every bundled U-Dom frame in `udomOrderFrameClass O` across all five order
types `O`. -/
theorem udom_order_arrow_characterizations (O : OrderType)
    {S : BundledFrame.{u}} (hS : S ∈ udomOrderFrameClass.{u} O) :
    (S.frame.SatisfiesFuncProp .monotonicity ↔
      ∀ (w : S.W), ∀ t ∈ S.frame.fwDom w,
        S.frame.fwImage w (strictSucc (S.frame.R w) t) ⊆
          setWeakSucc S.frame.coordRel (S.frame.fwImage w {t})) ∧
    (S.frame.SatisfiesFuncProp .strictMonotonicity ↔
      ∀ (w : S.W), ∀ t ∈ S.frame.fwDom w,
        S.frame.fwImage w (strictSucc (S.frame.R w) t) ⊆
          setStrictSucc S.frame.coordRel (S.frame.fwImage w {t})) ∧
    (S.frame.SatisfiesFuncProp .antitonicity ↔
      ∀ (w : S.W), ∀ t ∈ S.frame.fwDom w,
        S.frame.fwImage w (strictSucc (S.frame.R w) t) ⊆
          setWeakPred S.frame.coordRel (S.frame.fwImage w {t})) ∧
    (S.frame.SatisfiesFuncProp .strictAntitonicity ↔
      ∀ (w : S.W), ∀ t ∈ S.frame.fwDom w,
        S.frame.fwImage w (strictSucc (S.frame.R w) t) ⊆
          setStrictPred S.frame.coordRel (S.frame.fwImage w {t})) := by
  have hU : S.frame.IsUDom := (mem_udomOrderFrameClass.mp hS).2
  exact ⟨S.frame.satisfiesFuncProp_monotonicity_iff_of_isUDom hU,
    S.frame.satisfiesFuncProp_strictMonotonicity_iff_of_isUDom hU,
    S.frame.satisfiesFuncProp_antitonicity_iff_of_isUDom hU,
    S.frame.satisfiesFuncProp_strictAntitonicity_iff_of_isUDom hU⟩

end ArrowCharacterisations

/-! ### Part 2: Modal-Depth Bounds and U-Dom Defining Schemas -/

namespace Formula

variable {V : Type*}

@[simp] theorem modalDepth_formUDInj (p : V) : (formUDInj p).modalDepth = 1 := by
  rw [formUDInj_eq]; simp

@[simp] theorem modalDepth_formUDInc (p : V) : (formUDInc p).modalDepth = 1 := by
  rw [formUDInc_eq]; simp

@[simp] theorem modalDepth_formUDStrInc (p : V) : (formUDStrInc p).modalDepth = 1 := by
  rw [formUDStrInc_eq]; simp

@[simp] theorem modalDepth_formUDDec (p : V) : (formUDDec p).modalDepth = 1 := by
  rw [formUDDec_eq]; simp

@[simp] theorem modalDepth_formUDStrDec (p : V) : (formUDStrDec p).modalDepth = 1 := by
  rw [formUDStrDec_eq]; simp

@[simp] theorem modalDepth_formUDCon (p : V) : (formUDCon p).modalDepth = 1 := by
  rw [formUDCon_eq]; simp

end Formula

section UDomSchemas

variable {W : Type u} {V : Type*} {F : FunctionalFrame W}

/-- On irreflexive frames, frame validity under `.standard` and `.strict` coincide. -/
lemma validInFrame_standard_iff_strict_of_irrefl'
    (hirrefl : ∀ (w : W) (t : F.T w), ¬ F.R w t t) (A : Formula V) :
    A.ValidInFrame .standard F ↔ A.ValidInFrame .strict F := by
  rw [Formula.validInFrame_iff, Formula.validInFrame_iff]
  refine forall_congr' fun M ↦ forall_congr' fun c ↦ ?_
  rw [Formula.truthSet_standard_eq_strict_of_irrefl hirrefl M A]

private lemma mem_truthSet_box_bot_iff_notMem_fwDom'
    (sem : TemporalSem) (M : FunctionalModel F V) (w : W) (s : F.T w) :
    (⟨w, s⟩ : F.Coord) ∈ (Formula.box .bot).truthSet sem M ↔ s ∉ F.fwDom w := by
  rw [Formula.mem_truthSet_box, Formula.truthSet_bot, subset_empty_iff,
    F.fwImage_singleton_eq_empty_iff_notMem_fwDom]

/-- Master correspondence lemma for U-Dom formulas of the form
$\square B \to (\square\bot \lor C)$. -/
lemma validInFrame_imp_box_or_box_bot_iff
    {sem : TemporalSem} {p : V} {B C : Formula V}
    (coordOp : Set F.Coord → Set F.Coord) (lhsOp : ∀ w : W, F.T w → Set F.Coord)
    (hB : ∀ (M : FunctionalModel F V) (w : W) (t : F.T w),
      (⟨w, t⟩ : F.Coord) ∈ B.box.truthSet sem M ↔ coordOp (F.fwImage w {t}) ⊆ M.val p)
    (hC : ∀ (M : FunctionalModel F V) (w : W) (t : F.T w),
      (⟨w, t⟩ : F.Coord) ∈ C.truthSet sem M ↔ lhsOp w t ⊆ M.val p) :
    (Formula.imp B.box ((Formula.box .bot).or C)).ValidInFrame sem F ↔
      ∀ (w : W), ∀ t ∈ F.fwDom w, lhsOp w t ⊆ coordOp (F.fwImage w {t}) := by
  rw [Formula.validInFrame_iff]
  constructor
  · intro hval w t ht
    let M : FunctionalModel F V := ⟨fun _ ↦ coordOp (F.fwImage w {t})⟩
    have hAt := hval M ⟨w, t⟩
    rw [Formula.mem_truthSet_imp, Formula.mem_truthSet_or,
      mem_truthSet_box_bot_iff_notMem_fwDom' sem M w t, hB M w t, hC M w t] at hAt
    rcases hAt Subset.rfl with hnot | hsub
    · exact False.elim (hnot ht)
    · exact hsub
  · rintro hsub M ⟨w, t⟩
    rw [Formula.mem_truthSet_imp, Formula.mem_truthSet_or,
      mem_truthSet_box_bot_iff_notMem_fwDom' sem M w t, hB M w t, hC M w t]
    intro hBM
    by_cases ht : t ∈ F.fwDom w
    · exact Or.inr ((hsub w t ht).trans hBM)
    · exact Or.inl ht

private lemma mem_G_box_strict_iff (M : FunctionalModel F V) (p : V) (w : W) (t : F.T w) :
    (⟨w, t⟩ : F.Coord) ∈ (Formula.G (.box (.var p))).truthSet .strict M ↔
      F.fwImage w (strictSucc (F.R w) t) ⊆ M.val p := by
  have hG : (⟨w, t⟩ : F.Coord) ∈ (Formula.G (.box (.var p))).truthSet .strict M ↔
      F.toCoord w '' strictSucc (F.R w) t ⊆ (Formula.var p).box.truthSet .strict M := by
    rw [Formula.mem_truthSet_G_strict, image_subset_iff]; rfl
  rw [hG, F.toCoord_image_subset_truthSet_box_iff, Formula.truthSet_var]

private lemma mem_H_box_strict_iff (M : FunctionalModel F V) (p : V) (w : W) (t : F.T w) :
    (⟨w, t⟩ : F.Coord) ∈ (Formula.H (.box (.var p))).truthSet .strict M ↔
      F.fwImage w (strictPred (F.R w) t) ⊆ M.val p := by
  have hH : (⟨w, t⟩ : F.Coord) ∈ (Formula.H (.box (.var p))).truthSet .strict M ↔
      F.toCoord w '' strictPred (F.R w) t ⊆ (Formula.var p).box.truthSet .strict M := by
    rw [Formula.mem_truthSet_H_strict, image_subset_iff]; rfl
  rw [hH, F.toCoord_image_subset_truthSet_box_iff, Formula.truthSet_var]

private lemma mem_H_and_G_box_strict_iff' (M : FunctionalModel F V) (p : V) (w : W) (t : F.T w) :
    (⟨w, t⟩ : F.Coord) ∈
        ((Formula.H (.box (.var p))).and (.G (.box (.var p)))).truthSet .strict M ↔
      F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t) ⊆ M.val p := by
  rw [Formula.mem_truthSet_and, mem_H_box_strict_iff, mem_G_box_strict_iff, union_subset_iff]

/-- Truth-set characterisation of $G\square p$ on reflexive frames under `.standard`. -/
lemma mem_G_box_standard_refl_iff
    (hrefl : ∀ (w : W) (s : F.T w), F.R w s s)
    (M : FunctionalModel F V) (p : V) (w : W) (t : F.T w) :
    (⟨w, t⟩ : F.Coord) ∈ (Formula.G (.box (.var p))).truthSet .standard M ↔
      F.fwImage w (strictSucc (F.R w) t) ∪ F.fwImage w {t} ⊆ M.val p := by
  have hG : (⟨w, t⟩ : F.Coord) ∈ (Formula.G (.box (.var p))).truthSet .standard M ↔
      F.toCoord w '' weakSucc (F.R w) t ⊆ (Formula.var p).box.truthSet .standard M := by
    rw [Formula.mem_truthSet_G_standard, weakSucc_eq_relImage_of_refl (F.R w) (hrefl w) t,
      image_subset_iff]
    rfl
  rw [hG, F.toCoord_image_subset_truthSet_box_iff, Formula.truthSet_var,
    weakSucc_eq_strictSucc_union_singleton, F.fwImage_union]

/-- Truth-set characterisation of $H\square p$ on reflexive frames under `.standard`. -/
lemma mem_H_box_standard_refl_iff
    (hrefl : ∀ (w : W) (s : F.T w), F.R w s s)
    (M : FunctionalModel F V) (p : V) (w : W) (t : F.T w) :
    (⟨w, t⟩ : F.Coord) ∈ (Formula.H (.box (.var p))).truthSet .standard M ↔
      F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w {t} ⊆ M.val p := by
  have hH : (⟨w, t⟩ : F.Coord) ∈ (Formula.H (.box (.var p))).truthSet .standard M ↔
      F.toCoord w '' weakPred (F.R w) t ⊆ (Formula.var p).box.truthSet .standard M := by
    rw [Formula.mem_truthSet_H_standard, weakPred_eq_relPreimage_of_refl (F.R w) (hrefl w) t,
      image_subset_iff]
    rfl
  rw [hH, F.toCoord_image_subset_truthSet_box_iff, Formula.truthSet_var,
    weakPred_eq_strictPred_union_singleton, F.fwImage_union]

/-- Lifting a frame-validity equivalence on U-Dom frames of order type `O` to
`SingleFormulaDefinesPropIn`. -/
lemma singleFormulaDefinesPropIn_udom_of_iff
    {sem : TemporalSem} {A : Formula V} {P : FuncProp} {O : OrderType}
    (h : ∀ {W : Type u} (F : FunctionalFrame W),
      F.IsOfOrderType O → F.IsUDom → (A.ValidInFrame sem F ↔ F.SatisfiesFuncProp P)) :
    SingleFormulaDefinesPropIn sem A P (udomOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_of_forall fun F hS ↦
    let ⟨hF, hU⟩ := mem_udomOrderFrameClass.mp hS
    (h F hF hU).symm

/-! #### Totality, Surjectivity, and Non-Totality on U-Dom Frames -/

/-- Formula $(\mathit{Tot})$ defines totality in `udomOrderFrameClass O` for
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$ under both standard and strict temporal semantics. -/
theorem singleFormulaDefinesPropIn_totality_udomOrderFrameClass
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (sem : TemporalSem) (p : V) :
    SingleFormulaDefinesPropIn sem (Formula.formTot p) .totality
      (udomOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ hF _ ↦
    validInFrame_formTot_iff_satisfiesFuncProp_totality hO hF sem p

/-- Simplified formula $(\mathit{Tot})^\circ$ defines totality in `udomOrderFrameClass .LO` under
the standard temporal interpretation. -/
theorem singleFormulaDefinesPropIn_totality_LO_udom_formTotCirc (p : V) :
    SingleFormulaDefinesPropIn .standard (Formula.formTotCirc p) .totality
      (udomOrderFrameClass.{u} .LO) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ hF _ ↦
    validInFrame_formTotCirc_standard_iff_satisfiesFuncProp_totality hF p

/-- Formula $(\mathit{Surj})$ defines surjectivity in `udomOrderFrameClass O` for
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$ under both standard and strict temporal semantics. -/
theorem singleFormulaDefinesPropIn_surjectivity_udomOrderFrameClass
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (sem : TemporalSem) (p : V) :
    SingleFormulaDefinesPropIn sem (Formula.formSurj p) .surjectivity
      (udomOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ hF _ ↦
    validInFrame_formSurj_iff_satisfiesFuncProp_surjectivity hO hF sem p

/-- Over linearly ordered or strictly linearly ordered U-Dom frames, the formula
$P\square\bot \lor \square\bot \lor F\square\bot$ is valid in $\Sigma$ under `sem` iff every
active accessibility function in $\Sigma$ is non-total. -/
theorem validInFrame_formNtot2_iff_nonTotality_of_isUDom
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hU : F.IsUDom) (sem : TemporalSem) :
    (Formula.formNtot2 : Formula V).ValidInFrame sem F ↔
      F.SatisfiesFuncProp .nonTotality := by
  rw [Formula.formNtot2_eq, Formula.validInFrame_iff, F.satisfiesFuncProp_iff]
  constructor
  · intro hval w w' hw'
    rw [FuncProp.holds_nonTotality, isNonTotalPFun_iff_exists]
    let M : FunctionalModel F V := ⟨fun _ ↦ ∅⟩
    obtain ⟨t₀⟩ := F.nonempty_T w
    have hmem := hval M ⟨w, t₀⟩
    have hex : ∃ s : F.T w, (⟨w, s⟩ : F.Coord) ∈ (Formula.box .bot).truthSet sem M := by
      cases sem
      · simp only [Formula.mem_truthSet_or, Formula.mem_truthSet_P_standard,
          Formula.mem_truthSet_F_standard] at hmem
        rcases hmem with ⟨s, _, hs⟩ | hs | ⟨s, _, hs⟩ <;> exact ⟨_, hs⟩
      · simp only [Formula.mem_truthSet_or, Formula.mem_truthSet_P_strict,
          Formula.mem_truthSet_F_strict] at hmem
        rcases hmem with ⟨s, _, hs⟩ | hs | ⟨s, _, hs⟩ <;> exact ⟨_, hs⟩
    rcases hex with ⟨s, hs⟩
    rw [mem_truthSet_box_bot_iff_notMem_fwDom'] at hs
    exact ⟨s, fun hdom ↦ hs (F.mem_fwDom.mpr ⟨w', hdom⟩)⟩
  · rintro hntot M ⟨w, t⟩
    by_cases hex : ∃ w' : W, F.hasFunc w w'
    · rcases hex with ⟨w', hw'⟩
      have hdomEq : (F.func w w').Dom = F.fwDom w := hU.dom_eq_fwDom hw'
      rcases (isNonTotalPFun_iff_exists (F.func w w')).mp
          (FuncProp.holds_nonTotality.mp (hntot w w' hw')) with ⟨s, hs⟩
      have hs_box : (⟨w, s⟩ : F.Coord) ∈ (Formula.box .bot).truthSet sem M :=
        (mem_truthSet_box_bot_iff_notMem_fwDom' sem M w s).mpr (hdomEq ▸ hs)
      by_cases hEq : s = t
      · subst hEq; simp only [Formula.mem_truthSet_or]; exact Or.inr (Or.inl hs_box)
      · have hconn := (hF w).toIsLinearConnectedRel hO s t hEq
        cases sem
        · simp only [Formula.mem_truthSet_or, Formula.mem_truthSet_P_standard,
            Formula.mem_truthSet_F_standard]
          exact hconn.elim (fun hst ↦ Or.inl ⟨s, hst, hs_box⟩)
            (fun hts ↦ Or.inr (Or.inr ⟨s, hts, hs_box⟩))
        · simp only [Formula.mem_truthSet_or, Formula.mem_truthSet_P_strict,
            Formula.mem_truthSet_F_strict]
          exact hconn.elim (fun hst ↦ Or.inl ⟨s, ⟨hst, hEq⟩, hs_box⟩)
            (fun hts ↦ Or.inr (Or.inr ⟨s, ⟨hts, hEq⟩, hs_box⟩))
    · push Not at hex
      have ht_box : (⟨w, t⟩ : F.Coord) ∈ (Formula.box .bot).truthSet sem M :=
        (mem_truthSet_box_bot_iff_notMem_fwDom' sem M w t).mpr
          (fun h ↦ let ⟨w', hdom⟩ := F.mem_fwDom.mp h; hex w' ⟨t, hdom⟩)
      simp only [Formula.mem_truthSet_or]; exact Or.inr (Or.inl ht_box)

/-- Over linearly ordered U-Dom frames under the standard temporal interpretation, the simplified
formula $P\square\bot \lor F\square\bot$ is valid in $\Sigma$ iff every active accessibility
function in $\Sigma$ is non-total. -/
theorem validInFrame_formNtot2Circ_standard_iff_nonTotality_of_isUDom
    (hF : F.IsOfOrderType .LO) (hU : F.IsUDom) :
    (Formula.formNtot2Circ : Formula V).ValidInFrame .standard F ↔
      F.SatisfiesFuncProp .nonTotality := by
  rw [Formula.formNtot2Circ_eq, Formula.validInFrame_iff, F.satisfiesFuncProp_iff]
  constructor
  · intro hval w w' hw'
    rw [FuncProp.holds_nonTotality, isNonTotalPFun_iff_exists]
    let M : FunctionalModel F V := ⟨fun _ ↦ ∅⟩
    obtain ⟨t₀⟩ := F.nonempty_T w
    have hmem := hval M ⟨w, t₀⟩
    simp only [Formula.mem_truthSet_or, Formula.mem_truthSet_P_standard,
      Formula.mem_truthSet_F_standard] at hmem
    rcases (show ∃ s : F.T w, (⟨w, s⟩ : F.Coord) ∈ (Formula.box .bot).truthSet .standard M by
      rcases hmem with ⟨s, _, hs⟩ | ⟨s, _, hs⟩ <;> exact ⟨s, hs⟩) with ⟨s, hs⟩
    rw [mem_truthSet_box_bot_iff_notMem_fwDom'] at hs
    exact ⟨s, fun hdom ↦ hs (F.mem_fwDom.mpr ⟨w', hdom⟩)⟩
  · rintro hntot M ⟨w, t⟩
    simp only [Formula.mem_truthSet_or, Formula.mem_truthSet_P_standard,
      Formula.mem_truthSet_F_standard]
    by_cases hex : ∃ w' : W, F.hasFunc w w'
    · rcases hex with ⟨w', hw'⟩
      have hdomEq : (F.func w w').Dom = F.fwDom w := hU.dom_eq_fwDom hw'
      rcases (isNonTotalPFun_iff_exists (F.func w w')).mp
          (FuncProp.holds_nonTotality.mp (hntot w w' hw')) with ⟨s, hs⟩
      have hs_box : (⟨w, s⟩ : F.Coord) ∈ (Formula.box .bot).truthSet .standard M :=
        (mem_truthSet_box_bot_iff_notMem_fwDom' .standard M w s).mpr (hdomEq ▸ hs)
      exact ((hF w).2 s t).elim (fun hst ↦ Or.inl ⟨s, hst, hs_box⟩)
        (fun hts ↦ Or.inr ⟨s, hts, hs_box⟩)
    · push Not at hex
      have ht_box : (⟨w, t⟩ : F.Coord) ∈ (Formula.box .bot).truthSet .standard M :=
        (mem_truthSet_box_bot_iff_notMem_fwDom' .standard M w t).mpr
          (fun h ↦ let ⟨w', hdom⟩ := F.mem_fwDom.mp h; hex w' ⟨t, hdom⟩)
      exact Or.inr ⟨t, (hF w).1.1.1 t, ht_box⟩

/-- Formula `formNtot2` defines non-totality in `udomOrderFrameClass O` for
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$ under both standard and strict temporal semantics. -/
theorem singleFormulaDefinesPropIn_nonTotality_udomOrderFrameClass
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (sem : TemporalSem) :
    SingleFormulaDefinesPropIn sem (Formula.formNtot2 : Formula V) .nonTotality
      (udomOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ hF hU ↦
    validInFrame_formNtot2_iff_nonTotality_of_isUDom hO hF hU sem

/-- Simplified formula `formNtot2Circ` defines non-totality in `udomOrderFrameClass .LO` under the
standard temporal interpretation. -/
theorem singleFormulaDefinesPropIn_nonTotality_LO_udom_formNtot2Circ :
    SingleFormulaDefinesPropIn .standard (Formula.formNtot2Circ : Formula V) .nonTotality
      (udomOrderFrameClass.{u} .LO) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ hF hU ↦
    validInFrame_formNtot2Circ_standard_iff_nonTotality_of_isUDom hF hU

/-! #### Constancy (`formUDCon`) -/

private lemma validInFrame_formUDCon_strict_iff_of_isUDom
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hU : F.IsUDom) (p : V) :
    (Formula.formUDCon p).ValidInFrame .strict F ↔ F.SatisfiesFuncProp .constancy := by
  rw [Formula.formUDCon_eq, F.satisfiesFuncProp_constancy_iff_of_isUDom hO hF hU]
  exact validInFrame_imp_box_or_box_bot_iff id
    (fun w t ↦ F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t))
    (fun _ _ _ ↦ Iff.rfl)
    (fun M w t ↦ mem_H_and_G_box_strict_iff' M p w t)

/-- Over linearly ordered or strictly linearly ordered U-Dom frames, the formula
$(UD\text{-}Con) : \square p \to (\square\bot \lor (H\square p \land G\square p))$ is valid in
$\Sigma$ under `sem` iff $\Sigma$ satisfies constancy. -/
theorem validInFrame_formUDCon_iff_constancy_of_isUDom
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hU : F.IsUDom) (sem : TemporalSem) (p : V) :
    (Formula.formUDCon p).ValidInFrame sem F ↔ F.SatisfiesFuncProp .constancy := by
  cases sem
  · rcases hO with rfl | rfl
    · have hrefl : ∀ (w : W) (s : F.T w), F.R w s s := fun w s ↦ (hF w).1.1.1 s
      rw [Formula.formUDCon_eq, F.satisfiesFuncProp_constancy_iff_of_isUDom (Or.inl rfl) hF hU]
      have hC : ∀ (M : FunctionalModel F V) (w : W) (t : F.T w),
          (⟨w, t⟩ : F.Coord) ∈
            ((Formula.H (.box (.var p))).and (.G (.box (.var p)))).truthSet .standard M ↔
            (F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w {t}) ∪
              (F.fwImage w (strictSucc (F.R w) t) ∪ F.fwImage w {t}) ⊆ M.val p := by
        intro M w t
        rw [Formula.mem_truthSet_and, mem_H_box_standard_refl_iff hrefl,
          mem_G_box_standard_refl_iff hrefl]
        exact union_subset_iff.symm
      rw [validInFrame_imp_box_or_box_bot_iff id
        (fun w t ↦ (F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w {t}) ∪
          (F.fwImage w (strictSucc (F.R w) t) ∪ F.fwImage w {t}))
        (fun _ _ _ ↦ Iff.rfl) hC]
      refine forall₂_congr fun w t ↦ imp_congr_right fun _ ↦ ?_
      simp only [id_eq, union_subset_iff]
      exact ⟨fun ⟨⟨h₁, _⟩, ⟨h₂, _⟩⟩ ↦ ⟨h₁, h₂⟩,
        fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁, Subset.rfl⟩, ⟨h₂, Subset.rfl⟩⟩⟩
    · rw [validInFrame_standard_iff_strict_of_irrefl' (fun w s ↦ (hF w).1.1 s)]
      exact validInFrame_formUDCon_strict_iff_of_isUDom (Or.inr rfl) hF hU p
  · exact validInFrame_formUDCon_strict_iff_of_isUDom hO hF hU p

/-- Formula $(UD\text{-}Con)$ defines constancy in `udomOrderFrameClass O` for
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$ under both standard and strict temporal semantics. -/
theorem singleFormulaDefinesPropIn_constancy_udomOrderFrameClass
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (sem : TemporalSem) (p : V) :
    SingleFormulaDefinesPropIn sem (Formula.formUDCon p) .constancy
      (udomOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ hF hU ↦
    validInFrame_formUDCon_iff_constancy_of_isUDom hO hF hU sem p

/-! #### Injectivity (`formUDInj`) -/

/-- Over linearly ordered or strictly linearly ordered U-Dom frames under the strict temporal
interpretation ($G^\ast, H^\ast$), $(UD\text{-}Inj)_\ast :
\square(H^\ast p \land G^\ast p) \to (\square\bot \lor (H^\ast\square p \land G^\ast\square p))$
is valid in $\Sigma$ iff $\Sigma$ satisfies injectivity. -/
theorem validInFrame_formUDInj_strict_iff_injectivity_of_isUDom
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hU : F.IsUDom) (p : V) :
    (Formula.formUDInj p).ValidInFrame .strict F ↔ F.SatisfiesFuncProp .injectivity := by
  rw [Formula.formUDInj_eq, F.satisfiesFuncProp_injectivity_iff_of_isUDom hO hF hU]
  refine validInFrame_imp_box_or_box_bot_iff
    (fun Y ↦ setStrictPred F.coordRel Y ∪ setStrictSucc F.coordRel Y)
    (fun w t ↦ F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t))
    (fun M w t ↦ ?_) (fun M w t ↦ mem_H_and_G_box_strict_iff' M p w t)
  rw [Formula.mem_truthSet_box, union_subset_iff]
  have hH := F.setStrictPred_fwImage_subset_truthSet_strict_iff (M := M) (A := .var p) w {t}
  have hG := F.setStrictSucc_fwImage_subset_truthSet_strict_iff (M := M) (A := .var p) w {t}
  rw [Formula.truthSet_var] at hH hG
  rw [hH, hG]
  exact ⟨fun h ↦ ⟨fun c hc ↦ (Formula.mem_truthSet_and.mp (h hc)).1,
      fun c hc ↦ (Formula.mem_truthSet_and.mp (h hc)).2⟩,
    fun ⟨h₁, h₂⟩ c hc ↦ Formula.mem_truthSet_and.mpr ⟨h₁ hc, h₂ hc⟩⟩

/-- Over strictly linearly ordered U-Dom frames under the standard temporal interpretation,
$(UD\text{-}Inj) : \square(Hp \land Gp) \to (\square\bot \lor (H\square p \land G\square p))$
is valid in $\Sigma$ iff $\Sigma$ satisfies injectivity. -/
theorem validInFrame_formUDInj_standard_iff_injectivity_of_isUDom
    (hF : F.IsOfOrderType .sLO) (hU : F.IsUDom) (p : V) :
    (Formula.formUDInj p).ValidInFrame .standard F ↔ F.SatisfiesFuncProp .injectivity := by
  rw [validInFrame_standard_iff_strict_of_irrefl' (fun w s ↦ (hF w).1.1 s)]
  exact validInFrame_formUDInj_strict_iff_injectivity_of_isUDom (Or.inr rfl) hF hU p

/-- Formula $(UD\text{-}Inj)$ defines injectivity in `udomOrderFrameClass .sLO` under the standard
temporal interpretation. -/
theorem singleFormulaDefinesPropIn_injectivity_udomOrderFrameClass_standard (p : V) :
    SingleFormulaDefinesPropIn .standard (Formula.formUDInj p) .injectivity
      (udomOrderFrameClass.{u} .sLO) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ hF hU ↦
    validInFrame_formUDInj_standard_iff_injectivity_of_isUDom hF hU p

/-- Formula $(UD\text{-}Inj)_\ast$ defines injectivity in `udomOrderFrameClass O` for
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$ under the strict temporal interpretation. -/
theorem singleFormulaDefinesPropIn_injectivity_udomOrderFrameClass_strict
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (p : V) :
    SingleFormulaDefinesPropIn .strict (Formula.formUDInj p) .injectivity
      (udomOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ hF hU ↦
    validInFrame_formUDInj_strict_iff_injectivity_of_isUDom hO hF hU p

end UDomSchemas

end Papers.arxiv_2607_01110
