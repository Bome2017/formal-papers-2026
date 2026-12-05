module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasileios Aravantinos-Sotiropoulos, Panagis
   Karazeris, Joshua Wrigley, "Locales in presheaf toposes vs. presheaves of locales",
   arXiv:2606.21273 (v1), https://arxiv.org/abs/2606.21273v1. Original paper copyright (c) 2026
   the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.Order.Category.PartOrd
public import Papers.arxiv_2606_21273.LocalCompactness

import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Order.ULift

/-!
# Internal Way-Below, Stable Local Compactness, and Compactness (`Sections 3.1–3.3`)

This module formalizes the remaining results of Section 3.1 (Example 3.5) together with
Sections 3.2 (*Stable local compactness*) and 3.3 (*Compactness*) of *Locales in presheaf toposes
vs. presheaves of locales* (Vasileios Aravantinos-Sotiropoulos, Panagis Karazeris, Joshua Wrigley,
`arXiv:2606.21273v1`) under standard Lean axioms:

1. **The internal way-below relation and Example 3.5**:
   Defines `InternalWayBelow L a u v` and its subpresheaf `internalWayBelowSubPresheaf L` when `L`
   is internally locally compact, proves `wayBelow_of_internalWayBelow`
   (`InternalWayBelow L a u v → Order.WayBelow u v`), proves that `sievesInternalFrm (ULift.{u}
   Bool)` is internally compact (`isInternalCompactFrame_sieves_bool`) and internally locally
   compact (`isInternalLocallyCompactFrame_sieves_bool`), and proves that its middle element
   `sievesBoolMiddle` at `ULift.up true` satisfies
   `Order.WayBelow sievesBoolMiddle sievesBoolMiddle` in the section `Sieve (ULift.up true)` yet
   `¬ InternalWayBelow _ (ULift.up true) sievesBoolMiddle sievesBoolMiddle`
   (`exists_wayBelow_not_internalWayBelow_sieves_bool`).
2. **Internal stable local compactness (`Section 3.2`)**:
   Proves Frobenius reciprocity for sectionwise ideals (`sigma_ideal_inter_map`), defines
   `IsInternalStablyLocallyCompactFrame L` (existence of a sectionwise left adjoint `Λ` to
   `internalIdealSup L` preserving binary meets), and proves that every section of an internally
   stably locally compact frame is stably locally compact (`isStablyLocallyCompactFrame_section`).
3. **Internal compactness and stable compactness (`Section 3.3`)**:
   Defines `IsInternalCompactFrame L` (`((internalIdealSup L).natTrans.app (op a)).hom I = ⊤ → I =
   ⊤`) and characterizes it via the poset-presheaf equalizer fork
   `isInternalCompactFrame_iff_isLimit_equalizerFork`, proves that every section of an internally
   compact frame is compact (`isCompactFrame_section`), defines `IsInternalStablyCompactFrame L`
   and deduces `isStablyCompactFrame_section`, and proves that the converse fails on
   `constFrmInternal (ULift.{u} Bool) F` for every nontrivial frame `F`
   (`not_isInternalCompactFrame_const_bool`,
   `exists_all_sections_compactFrame_not_isInternalCompactFrame`).

## Main declarations

- `InternalWayBelow`, `internalWayBelow_def`, `internalWayBelow_iff`,
  `internalWayBelow_iff_mem_lam`, `InternalWayBelow.map_of_isInternalLocallyCompactFrame`,
  `internalWayBelowSubPresheaf`, `wayBelow_of_internalWayBelow`.
- `sievesBoolBotToTopHom`, `sievesBoolMiddle`, `isInternalCompactFrame_sieves_bool`,
  `isInternalLocallyCompactFrame_sieves_bool`, `exists_wayBelow_not_internalWayBelow_sieves_bool`.
- `sigma_ideal_inter_map`, `IsInternalStablyLocallyCompactFrame`,
  `IsInternalStablyLocallyCompactFrame.isInternalLocallyCompactFrame`,
  `isStablyLocallyCompactFrame_section`.
- `IsInternalCompactFrame`, `terminalPosPresheaf`, `internalIdealTopConst`,
  `internalIdealEqualizerFork`, `isInternalCompactFrame_iff_isLimit_equalizerFork`,
  `isCompactFrame_section`, `IsInternalStablyCompactFrame`, `isStablyCompactFrame_section`,
  `not_isInternalCompactFrame_const_bool`,
  `exists_all_sections_compactFrame_not_isInternalCompactFrame`.

## Source correspondence

- `internal_frames.tex`:
  - Section 3.1, Example 3.5 (`The internal way-below relation`, lines 719–741):
    `InternalWayBelow`, `internalWayBelowSubPresheaf`, `internalWayBelow_iff_mem_lam`,
    `wayBelow_of_internalWayBelow`, `isInternalCompactFrame_sieves_bool`,
    `isInternalLocallyCompactFrame_sieves_bool`, `exists_wayBelow_not_internalWayBelow_sieves_bool`.
  - Section 3.2, Lemma 3.6–3.7 & Proposition 3.8 (lines 742–786):
    `idealSpan_inter_of_isLowerSet` (from `IdealAdjunctions.lean`), `sigma_ideal_inter_map`,
    `IsInternalStablyLocallyCompactFrame`, `isStablyLocallyCompactFrame_section`.
  - Section 3.3, Equalizer diagram, Proposition 3.9, Corollary 3.10, Example 3.11 (lines 789–834):
    `IsInternalCompactFrame`, `internalIdealEqualizerFork`,
    `isInternalCompactFrame_iff_isLimit_equalizerFork`, `isCompactFrame_section`,
    `IsInternalStablyCompactFrame`, `isStablyCompactFrame_section`,
    `not_isInternalCompactFrame_const_bool`,
    `exists_all_sections_compactFrame_not_isInternalCompactFrame`.

## Formalization Notes

- Section 3.2, Lemma 3.6 (`internal_frames.tex`, lines 745–755) is cited here via the repaired
  statement `idealSpan_inter_of_isLowerSet` from `IdealAdjunctions.lean` requiring downward-closed
  subsets (`IsLowerSet`), which holds for unions of ideals in the proof of Proposition 3.8.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Papers.arxiv_2606_21273

/-! ### Part 1: The Internal Way-Below Relation and Example 3.5 (`Ω` over `ULift Bool`) -/

section InternalWayBelow

variable {C : Type u} [SmallCategory C] [HasWeakPullbacks C]

/-- The internal way-below relation `u ≪_L v` at stage `a : C` for an internal frame `L`:
for every internal ideal `I ∈ (internalFrmIdlObj L)(a)`, `v ≤ S_L(I)` implies `ζ_L(u) ≤ I`
(equivalently, `u ∈ I_{𝟙 a}`). -/
def InternalWayBelow (L : InternalFrm C) (a : C) (u v : L.presheaf.obj (op a)) : Prop :=
  ∀ I : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
      forgetFrmToSupLat) a,
    v ≤ ((internalIdealSup L).natTrans.app (op a)).hom I →
      ((internalIdealUnit L).app (op a)).hom u ≤ I

theorem internalWayBelow_def (L : InternalFrm C) (a : C) (u v : L.presheaf.obj (op a)) :
    InternalWayBelow L a u v =
      (∀ I : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
          forgetFrmToSupLat) a,
        v ≤ ((internalIdealSup L).natTrans.app (op a)).hom I →
          ((internalIdealUnit L).app (op a)).hom u ≤ I) := rfl

@[simp, grind =] theorem internalWayBelow_iff (L : InternalFrm C) (a : C)
    (u v : L.presheaf.obj (op a)) :
    InternalWayBelow L a u v ↔
      ∀ I : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
          forgetFrmToSupLat) a,
        v ≤ ((internalIdealSup L).natTrans.app (op a)).hom I →
          Order.Ideal.principal u ≤ (I.val (𝟙 a) : Order.Ideal (L.presheaf.obj (op a))) := by
  refine ⟨fun h I hle ↦ ?_, fun h I hle b f ↦ ?_⟩
  · let Ia : Order.Ideal (L.presheaf.obj (op a)) := I.val (𝟙 a)
    have hunit : Order.Ideal.principal ((L.presheaf.map (𝟙 a).op).hom u) ≤ Ia := by
      have h0 := h I hle (𝟙 a)
      rw [val_internalIdealUnit L a u (𝟙 a)] at h0
      exact h0
    rwa [op_id, L.presheaf.map_id, Frm.hom_id, FrameHom.id_apply] at hunit
  · let Ia : Order.Ideal (L.presheaf.obj (op a)) := I.val (𝟙 a)
    let Ib : Order.Ideal (L.presheaf.obj (op b)) := I.val f
    have hmem : u ∈ Ia := Order.Ideal.principal_le_iff.mp (h I hle)
    have hcomp := I.lax_compat (𝟙 a) f
    rw [Category.comp_id] at hcomp
    have hmap : (L.presheaf.map f.op).hom u ∈ Ib := hcomp ⟨u, hmem, le_rfl⟩
    have hle_b : Order.Ideal.principal ((L.presheaf.map f.op).hom u) ≤ Ib :=
      Order.Ideal.principal_le_iff.mpr hmap
    rw [← val_internalIdealUnit L a u f] at hle_b
    exact hle_b

/-- In the presence of a sectionwise left adjoint `Λ` to `internalIdealSup L`,
`InternalWayBelow L a u v` holds iff `(internalIdealUnit L).app (op a) u ≤ (Λ.app (op a)).hom v`,
equivalently `u ∈ ((Λ.app (op a)).hom v).val (𝟙 a)`. -/
theorem internalWayBelow_iff_mem_lam (L : InternalFrm C)
    {Λ : L.presheaf ⋙ forgetFrmToPartOrd ⟶ (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd}
    (hΛ : ∀ a : C,
      GaloisConnection (Λ.app (op a)).hom ((internalIdealSup L).natTrans.app (op a)).hom)
    (a : C) (u v : L.presheaf.obj (op a)) :
    InternalWayBelow L a u v ↔
      Order.Ideal.principal u ≤
        (((Λ.app (op a)).hom v : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙
          idlFrmFunctor ⋙ forgetFrmToSupLat) a).val (𝟙 a) :
            Order.Ideal (L.presheaf.obj (op a))) := by
  refine ⟨fun h ↦ (internalWayBelow_iff L a u v).mp h ((Λ.app (op a)).hom v) ((hΛ a).le_u_l v),
    fun h I hle ↦ ?_⟩
  let lamV : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
      forgetFrmToSupLat) a := (Λ.app (op a)).hom v
  have hunit : ((internalIdealUnit L).app (op a)).hom u ≤ lamV := by
    intro b f
    let Lva : Order.Ideal (L.presheaf.obj (op a)) := lamV.val (𝟙 a)
    let Lvb : Order.Ideal (L.presheaf.obj (op b)) := lamV.val f
    have hcomp := lamV.lax_compat (𝟙 a) f
    rw [Category.comp_id] at hcomp
    have hu_mem : u ∈ Lva := Order.Ideal.principal_le_iff.mp h
    have hmem : (L.presheaf.map f.op).hom u ∈ Lvb := hcomp ⟨u, hu_mem, le_rfl⟩
    have hle_b : Order.Ideal.principal ((L.presheaf.map f.op).hom u) ≤ Lvb :=
      Order.Ideal.principal_le_iff.mpr hmem
    rw [← val_internalIdealUnit L a u f] at hle_b
    exact hle_b
  exact hunit.trans ((hΛ a v I).mpr hle)

/-- Sectionwise `InternalWayBelow` is preserved under all restriction maps `L(r)` whenever
`IsInternalLocallyCompactFrame L`. -/
theorem InternalWayBelow.map_of_isInternalLocallyCompactFrame (L : InternalFrm C)
    (hL : IsInternalLocallyCompactFrame L) {b a : C} (r : b ⟶ a)
    {u v : L.presheaf.obj (op a)} (h : InternalWayBelow L a u v) :
    InternalWayBelow L b ((L.presheaf.map r.op).hom u) ((L.presheaf.map r.op).hom v) := by
  obtain ⟨Λ, hΛ⟩ := hL
  rw [internalWayBelow_iff_mem_lam L hΛ] at h ⊢
  have hnat := ConcreteCategory.congr_hom (C := PartOrd.{u}) (Λ.naturality r.op) v
  let lamVb : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
      forgetFrmToSupLat) b := (Λ.app (op b)).hom ((L.presheaf.map r.op).hom v)
  let lamVa : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
      forgetFrmToSupLat) a := (Λ.app (op a)).hom v
  have hnat_val : (lamVb.val (𝟙 b) : Order.Ideal (L.presheaf.obj (op b))) =
      (lamVa.val (𝟙 b ≫ r) : Order.Ideal (L.presheaf.obj (op b))) :=
    congrArg (fun z : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
        forgetFrmToSupLat) b ↦ (z.val (𝟙 b) : Order.Ideal (L.presheaf.obj (op b)))) hnat
  rw [hnat_val, Category.id_comp]
  have hlax := lamVa.lax_compat (𝟙 a) r
  rw [Category.comp_id] at hlax
  exact Order.Ideal.principal_le_iff.mpr (hlax ⟨u, Order.Ideal.principal_le_iff.mp h, le_rfl⟩)

/-- The subpresheaf `≪_L ⊆ L × L` defined by `InternalWayBelow L` when
`IsInternalLocallyCompactFrame L`, witnessing that `InternalWayBelow` is stable under
transitions `L(r)`. -/
def internalWayBelowSubPresheaf (L : InternalFrm C) (hL : IsInternalLocallyCompactFrame L) :
    Cᵒᵖ ⥤ Type u where
  obj a := { p : L.presheaf.obj a × L.presheaf.obj a // InternalWayBelow L a.unop p.1 p.2 }
  map r' := TypeCat.ofHom fun p ↦
    ⟨((L.presheaf.map r').hom p.1.1, (L.presheaf.map r').hom p.1.2),
      InternalWayBelow.map_of_isInternalLocallyCompactFrame L hL r'.unop p.2⟩
  map_id a := ConcreteCategory.hom_ext _ _ fun (p : { q : L.presheaf.obj a × L.presheaf.obj a //
      InternalWayBelow L a.unop q.1 q.2 }) ↦ Subtype.ext <| Prod.ext
    (ConcreteCategory.congr_hom (C := Frm.{u}) (L.presheaf.map_id a) p.1.1)
    (ConcreteCategory.congr_hom (C := Frm.{u}) (L.presheaf.map_id a) p.1.2)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun (p : { q : L.presheaf.obj _ ×
      L.presheaf.obj _ // InternalWayBelow L _ q.1 q.2 }) ↦ Subtype.ext <| Prod.ext
    (ConcreteCategory.congr_hom (C := Frm.{u}) (L.presheaf.map_comp f g) p.1.1)
    (ConcreteCategory.congr_hom (C := Frm.{u}) (L.presheaf.map_comp f g) p.1.2)

/-- At every stage `a : C`, the internal way-below relation `InternalWayBelow L a u v` implies the
sectionwise way-below relation `Order.WayBelow u v` in `L(a)`. -/
theorem wayBelow_of_internalWayBelow (L : InternalFrm C) (a : C)
    {u v : L.presheaf.obj (op a)} (h : InternalWayBelow L a u v) :
    Order.WayBelow u v := by
  rw [Order.wayBelow_iff_sSup]
  intro S hne hdir hvS
  let I : Order.Ideal (L.presheaf.obj (op a)) :=
    { carrier := { x : L.presheaf.obj (op a) | ∃ s ∈ S, x ≤ s }
      lower' := fun {x y} hyx ⟨s, hsS, hys⟩ ↦ ⟨s, hsS, hyx.trans hys⟩
      nonempty' := by obtain ⟨s, hs⟩ := hne; exact ⟨s, s, hs, le_rfl⟩
      directed' := by
        rintro x ⟨s₁, hs₁, hxs₁⟩ y ⟨s₂, hs₂, hys₂⟩
        obtain ⟨s, hsS, hs₁s, hs₂s⟩ := hdir s₁ hs₁ s₂ hs₂
        exact ⟨s, ⟨s, hsS, le_rfl⟩, hxs₁.trans hs₁s, hys₂.trans hs₂s⟩ }
  have hSI : sSup S ≤ idealSup I := sSup_le fun s hsS ↦ le_sSup ⟨s, hsS, le_rfl⟩
  have hv_it : v ≤ ((internalIdealSup L).natTrans.app (op a)).hom (idealToInternalIdeal L a I) := by
    rw [internalIdealSup_idealToInternalIdeal]
    exact hvS.trans hSI
  have huI : Order.Ideal.principal u ≤
      ((idealToInternalIdeal L a I :
        ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
          forgetFrmToSupLat) a).val (𝟙 a) : Order.Ideal (L.presheaf.obj (op a))) :=
    (internalWayBelow_iff L a u v).mp h (idealToInternalIdeal L a I) hv_it
  have hid_map : ((L.presheaf.map (𝟙 a).op).hom :
      L.presheaf.obj (op a) →o L.presheaf.obj (op a)) = OrderHom.id := by
    ext x
    change (L.presheaf.map (𝟙 (op a))).hom x = x
    rw [L.presheaf.map_id, Frm.hom_id, FrameHom.id_apply]
  rw [val_idealToInternalIdeal, hid_map, idealMap_id, Order.Ideal.principal_le_iff] at huI
  exact huI

end InternalWayBelow

section SievesBoolExample

/-- Unique non-identity morphism `ULift.up false ⟶ ULift.up true` in `ULift.{u} Bool`. -/
def sievesBoolBotToTopHom : (ULift.up.{u} false : ULift.{u} Bool) ⟶ ULift.up.{u} true :=
  homOfLE (by decide)

/-- The middle sieve `#` of `Sieve (ULift.up.{u} true)` containing `{0 → 1}` but not `id_1`. -/
def sievesBoolMiddle : Sieve (ULift.up.{u} true) where
  arrows b _ := b = ULift.up.{u} false
  downward_closed {b c} {_} hb g := by
    rcases hb with rfl
    cases c with | up cv =>
    cases cv
    · rfl
    · have h : (true : Bool) ≤ false := g.down.down
      exact absurd h (by decide)

@[simp, grind =] theorem sievesBoolMiddle_arrows {b : ULift.{u} Bool}
    (f : b ⟶ ULift.up.{u} true) :
    sievesBoolMiddle.arrows f ↔ b = ULift.up.{u} false := Iff.rfl

private theorem sievesBool_pullback_middle :
    ((sievesInternalFrm (ULift.{u} Bool)).presheaf.map sievesBoolBotToTopHom.op).hom
        sievesBoolMiddle = ⊤ := by
  refine Sieve.ext fun b f ↦ ?_
  cases b with | up bv =>
  cases bv
  · have hf : f = 𝟙 (ULift.up.{u} false) := Subsingleton.elim _ _
    subst hf
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    change sievesBoolMiddle.arrows (𝟙 (ULift.up.{u} false) ≫ sievesBoolBotToTopHom)
    rw [Category.id_comp]
    rfl
  · have h : (true : Bool) ≤ false := f.down.down
    exact absurd h (by decide)

private theorem sievesBool_sigma_top_bot_eq_top :
    (sievesInternalFrm (ULift.{u} Bool)).sigma sievesBoolBotToTopHom
        (⊤ : Sieve (ULift.up.{u} false)) =
      (sievesBoolMiddle : Sieve (ULift.up.{u} true)) := by
  let L := sievesInternalFrm (ULift.{u} Bool)
  let topObj : ULift.{u} Bool := ULift.up true
  let botObj : ULift.{u} Bool := ULift.up false
  refine le_antisymm ?_ ?_
  · exact (L.sigma_le_iff sievesBoolBotToTopHom (u := (⊤ : L.presheaf.obj (op botObj)))
        (v := (sievesBoolMiddle : L.presheaf.obj (op topObj)))).mpr
      fun b f _ ↦ by
        rw [sievesBool_pullback_middle]
        exact trivial
  · intro b f hbf
    change b = botObj at hbf
    subst hbf
    have hf : f = sievesBoolBotToTopHom := Subsingleton.elim _ _
    subst hf
    change (L.sigma sievesBoolBotToTopHom (⊤ : Sieve botObj)).arrows sievesBoolBotToTopHom
    have hle : (⊤ : Sieve botObj) ≤
        ((L.presheaf.map sievesBoolBotToTopHom.op).hom
          (L.sigma sievesBoolBotToTopHom (⊤ : Sieve botObj))) :=
      L.le_map_sigma sievesBoolBotToTopHom (⊤ : Sieve botObj)
    have hmem : (⊤ : Sieve botObj).arrows (𝟙 botObj) := trivial
    have hpb := hle (𝟙 botObj) hmem
    change (L.sigma sievesBoolBotToTopHom (⊤ : Sieve botObj)).arrows
      (𝟙 botObj ≫ sievesBoolBotToTopHom) at hpb
    simpa only [Category.id_comp] using hpb

private theorem sievesBool_true_trichotomy (u : Sieve (ULift.up.{u} true)) :
    u = ⊥ ∨ u = sievesBoolMiddle ∨ u = ⊤ := by
  classical
  by_cases h1 : u.arrows (𝟙 (ULift.up.{u} true))
  · right; right
    ext b f
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    simpa using u.downward_closed h1 f
  · by_cases h0 : u.arrows sievesBoolBotToTopHom
    · right; left
      ext b f
      cases b with | up bv =>
      cases bv
      · have hf : f = sievesBoolBotToTopHom := Subsingleton.elim _ _
        subst hf
        simp [h0]
      · have hf : f = 𝟙 (ULift.up.{u} true) := Subsingleton.elim _ _
        subst hf
        refine ⟨fun hf ↦ absurd hf h1, fun hf ↦ ?_⟩
        change ULift.up.{u} true = ULift.up.{u} false at hf
        exact absurd (congrArg ULift.down hf) (by decide)
    · left
      ext b f
      cases b with | up bv =>
      cases bv
      · have hf : f = sievesBoolBotToTopHom := Subsingleton.elim _ _
        subst hf
        exact ⟨fun hf ↦ absurd hf h0, False.elim⟩
      · have hf : f = 𝟙 (ULift.up.{u} true) := Subsingleton.elim _ _
        subst hf
        exact ⟨fun hf ↦ absurd hf h1, False.elim⟩

private theorem sievesBool_bot_trichotomy (u : Sieve (ULift.up.{u} false)) :
    u = ⊥ ∨ u = ⊤ := by
  classical
  by_cases h0 : u.arrows (𝟙 (ULift.up.{u} false))
  · right
    refine Sieve.ext fun b f ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    simpa using u.downward_closed h0 f
  · left
    refine Sieve.ext fun b f ↦ ?_
    cases b with | up bv =>
    cases bv
    · have hf : f = 𝟙 (ULift.up.{u} false) := Subsingleton.elim _ _
      subst hf
      exact ⟨fun hf ↦ absurd hf h0, False.elim⟩
    · have h : (true : Bool) ≤ false := f.down.down
      exact absurd h (by decide)

private theorem sievesBool_pullback_eq_top_iff (u : Sieve (ULift.up.{u} true)) :
    ((sievesInternalFrm (ULift.{u} Bool)).presheaf.map sievesBoolBotToTopHom.op).hom u = ⊤ ↔
      u = sievesBoolMiddle ∨ u = ⊤ := by
  rcases sievesBool_true_trichotomy u with rfl | rfl | rfl
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmem : (((sievesInternalFrm (ULift.{u} Bool)).presheaf.map sievesBoolBotToTopHom.op).hom
          (⊥ : Sieve (ULift.up.{u} true))).arrows (𝟙 (ULift.up.{u} false)) := by
        rw [h]; trivial
      change (⊥ : Sieve (ULift.up.{u} true)).arrows
        (𝟙 (ULift.up.{u} false) ≫ sievesBoolBotToTopHom) at hmem
      exact False.elim hmem
    · rcases h with h | h <;>
        [exact absurd (congrArg (fun S : Sieve _ ↦ S.arrows sievesBoolBotToTopHom) h)
          (by simp);
         exact absurd (congrArg (fun S : Sieve _ ↦ S.arrows (𝟙 _)) h) (by simp)]
  · simp [sievesBool_pullback_middle]
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ?_⟩
    exact map_top ((sievesInternalFrm (ULift.{u} Bool)).presheaf.map sievesBoolBotToTopHom.op).hom

private theorem sievesBool_obj_cases (x : ULift.{u} Bool) :
    x = ULift.up false ∨ x = ULift.up true := by
  cases x with | up b => cases b <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem sievesBool_top_bot_empty :
    IsEmpty ((ULift.up.{u} true : ULift.{u} Bool) ⟶ ULift.up.{u} false) :=
  ⟨fun f ↦ absurd (f.down.down : (true : Bool) ≤ false) (by decide)⟩

private theorem sievesBool_sigma_le_middle (y : Sieve (ULift.up.{u} false)) :
    ((sievesInternalFrm (ULift.{u} Bool)).sigma sievesBoolBotToTopHom y :
      Sieve (ULift.up.{u} true)) ≤ sievesBoolMiddle := by
  let L := sievesInternalFrm (ULift.{u} Bool)
  rcases sievesBool_bot_trichotomy y with rfl | rfl
  · have hbot : L.sigma sievesBoolBotToTopHom (⊥ : L.presheaf.obj (op (ULift.up.{u} false))) = ⊥ :=
      map_bot (L.sigmaSupHom sievesBoolBotToTopHom)
    exact hbot.le.trans bot_le
  · exact sievesBool_sigma_top_bot_eq_top.le

private def sievesBoolLamVal {a : ULift.{u} Bool}
    (u : (sievesInternalFrm (ULift.{u} Bool)).presheaf.obj (op a))
    (b : ULift.{u} Bool) (f : b ⟶ a) :
    Order.Ideal ((sievesInternalFrm (ULift.{u} Bool)).presheaf.obj (op b)) := by
  classical
  exact if b = ULift.up.{u} true then
    (if (u : Sieve a) = ⊤ then ⊤ else ⊥)
  else
    Order.Ideal.principal (((sievesInternalFrm (ULift.{u} Bool)).presheaf.map f.op).hom u)

private def sievesBoolLamFun (a : ULift.{u} Bool)
    (u : (sievesInternalFrm (ULift.{u} Bool)).presheaf.obj (op a)) :
    ZCarrier ((internalFrmForgetToBddDistLat (ULift.{u} Bool)).obj
      (sievesInternalFrm (ULift.{u} Bool)) ⋙ idlFrmFunctor ⋙ forgetFrmToSupLat) a :=
  let B : Type u := ULift.{u} Bool
  let L := sievesInternalFrm B
  let topObj : B := ULift.up true
  let botObj : B := ULift.up false
  { val := fun b f ↦ sievesBoolLamVal u b f
    lax_compat := by
      intro b c f g
      classical
      dsimp only [sievesBoolLamVal]
      change idealMap (((L.presheaf.map g.op).hom :
          L.presheaf.obj (op b) →o L.presheaf.obj (op c)))
          (if b = topObj then (if (u : Sieve a) = ⊤ then ⊤ else ⊥)
            else Order.Ideal.principal ((L.presheaf.map f.op).hom u)) ≤
        if c = topObj then (if (u : Sieve a) = ⊤ then ⊤ else ⊥)
          else Order.Ideal.principal ((L.presheaf.map (g ≫ f).op).hom u)
      by_cases hb : b = topObj
      · subst hb
        have ha : a = topObj := (sievesBool_obj_cases a).resolve_left fun ha ↦
          sievesBool_top_bot_empty.false (ha ▸ f)
        subst ha
        have hf : f = 𝟙 topObj := Subsingleton.elim _ _
        subst hf
        rw [ite_eq_left rfl]
        by_cases hc : c = topObj
        · subst hc
          have hg : g = 𝟙 topObj := Subsingleton.elim _ _
          subst hg
          rw [ite_eq_left rfl]
          by_cases hu : (u : Sieve topObj) = ⊤
          · rw [ite_eq_left hu]; exact le_top
          · rw [ite_eq_right hu]
            exact le_of_eq (idealMap_bot (L.presheaf.map (𝟙 topObj).op).hom)
        · have hc0 : c = botObj := (sievesBool_obj_cases c).resolve_right hc
          subst hc0
          have hg : g = sievesBoolBotToTopHom := Subsingleton.elim _ _
          subst hg
          rw [ite_eq_right (by decide : botObj ≠ topObj)]
          by_cases hu : (u : Sieve topObj) = ⊤
          · rw [ite_eq_left hu]
            have htop_u : (u : Sieve topObj) = ⊤ := hu
            rw [Category.comp_id, htop_u, map_top, Order.Ideal.principal_top]
            exact le_top
          · rw [ite_eq_right hu]
            have hbot_eq : idealMap ((L.presheaf.map sievesBoolBotToTopHom.op).hom :
                L.presheaf.obj (op topObj) →o L.presheaf.obj (op botObj)) ⊥ = ⊥ :=
              idealMap_bot (L.presheaf.map sievesBoolBotToTopHom.op).hom
            rw [hbot_eq]
            exact bot_le
      · have hb0 : b = botObj := (sievesBool_obj_cases b).resolve_right hb
        subst hb0
        have hc0 : c = botObj := (sievesBool_obj_cases c).resolve_right fun hc ↦
          sievesBool_top_bot_empty.false (hc ▸ g)
        subst hc0
        have hg : g = 𝟙 botObj := Subsingleton.elim _ _
        subst hg
        rw [ite_eq_right (by decide : botObj ≠ topObj), idealMap_principal]
        change Order.Ideal.principal ((L.presheaf.map (𝟙 botObj).op).hom
            ((L.presheaf.map f.op).hom u)) ≤
          Order.Ideal.principal ((L.presheaf.map (𝟙 botObj ≫ f).op).hom u)
        have hcomp_eq : (L.presheaf.map (𝟙 botObj).op).hom ((L.presheaf.map f.op).hom u) =
            (L.presheaf.map (𝟙 botObj ≫ f).op).hom u := by
          rw [op_comp, L.presheaf.map_comp, Frm.hom_comp, FrameHom.comp_apply]
        rw [hcomp_eq] }

private theorem sievesBoolLamFun_val_bot {a : ULift.{u} Bool}
    (u : (sievesInternalFrm (ULift.{u} Bool)).presheaf.obj (op a))
    (f : ULift.up.{u} false ⟶ a) :
    ((sievesBoolLamFun a u).val f : Order.Ideal (Sieve (ULift.up.{u} false))) =
      Order.Ideal.principal (((sievesInternalFrm (ULift.{u} Bool)).presheaf.map f.op).hom u :
        Sieve (ULift.up.{u} false)) := by
  classical
  change sievesBoolLamVal u (ULift.up.{u} false) f = _
  dsimp only [sievesBoolLamVal]
  exact ite_eq_right (by decide)

private theorem sievesBoolLamFun_val_top
    (u : (sievesInternalFrm (ULift.{u} Bool)).presheaf.obj (op (ULift.up.{u} true)))
    (f : ULift.up.{u} true ⟶ ULift.up.{u} true) :
    ((sievesBoolLamFun (ULift.up.{u} true) u).val f :
        Order.Ideal (Sieve (ULift.up.{u} true))) =
      by classical exact
        if (u : Sieve (ULift.up.{u} true)) = ⊤ then (⊤ : Order.Ideal (Sieve (ULift.up.{u} true)))
        else (⊥ : Order.Ideal (Sieve (ULift.up.{u} true))) := by
  classical
  change sievesBoolLamVal u (ULift.up.{u} true) f = _
  dsimp only [sievesBoolLamVal]
  exact ite_eq_left rfl

private theorem sievesBool_top_ideal_eq_bot_of_not_mem {S : Type u} [Order.Frame S]
    (hcases : ∀ x : S, x = ⊥ ∨ x = ⊤) {I : Order.Ideal S} (hmem : (⊤ : S) ∉ I) :
    I = ⊥ := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hcases x with rfl | rfl
    · exact Order.Ideal.mem_principal.mpr le_rfl
    · exact absurd hx hmem
  · have hx0 : x = ⊥ := le_bot_iff.mp (Order.Ideal.mem_principal.mp hx)
    rw [hx0]
    exact Order.Ideal.bot_mem _

private theorem sievesBool_top_not_eq_bot (a : ULift.{u} Bool) :
    (⊤ : Sieve a) ≠ (⊥ : Sieve a) := by
  intro h
  have : (⊤ : Sieve a).arrows (𝟙 a) := trivial
  rw [h] at this
  exact this

private theorem sievesBool_middle_ne_bot :
    sievesBoolMiddle ≠ (⊥ : Sieve (ULift.up.{u} true)) := by
  intro h
  have : sievesBoolMiddle.arrows sievesBoolBotToTopHom := rfl
  rw [h] at this
  exact this

private theorem sievesBool_top_ne_middle :
    (⊤ : Sieve (ULift.up.{u} true)) ≠ sievesBoolMiddle := by
  intro h
  have h0 : sievesBoolMiddle.arrows (𝟙 (ULift.up.{u} true)) := h ▸ trivial
  exact (by decide : (ULift.up.{u} true : ULift.{u} Bool) ≠ ULift.up false) h0

/-- Over `ULift.{u} Bool`, `sievesInternalFrm (ULift.{u} Bool)` (`Ω`) is internally locally compact.
-/
theorem isInternalLocallyCompactFrame_sieves_bool :
    IsInternalLocallyCompactFrame (sievesInternalFrm (ULift.{u} Bool)) := by
  let L := sievesInternalFrm (ULift.{u} Bool)
  let topObj : ULift.{u} Bool := ULift.up true
  let botObj : ULift.{u} Bool := ULift.up false
  let Λ : L.presheaf ⋙ forgetFrmToPartOrd ⟶
      (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd :=
    { app := fun a' ↦ PartOrd.ofHom
        { toFun := sievesBoolLamFun a'.unop
          monotone' := fun u v huv b f ↦ by
            classical
            rcases sievesBool_obj_cases b with rfl | rfl
            · change ((sievesBoolLamFun a'.unop u).val f : Order.Ideal (Sieve botObj)) ≤
                ((sievesBoolLamFun a'.unop v).val f : Order.Ideal (Sieve botObj))
              rw [sievesBoolLamFun_val_bot, sievesBoolLamFun_val_bot]
              exact Order.Ideal.principal_le_iff.mpr
                (Order.Ideal.mem_principal.mpr
                  (OrderHomClass.mono (L.presheaf.map f.op).hom huv))
            · have ha : a'.unop = topObj := (sievesBool_obj_cases a'.unop).resolve_left fun ha ↦
                sievesBool_top_bot_empty.false (ha ▸ f)
              rcases a' with ⟨a⟩
              dsimp at ha
              subst ha
              change ((sievesBoolLamFun topObj u).val f : Order.Ideal (Sieve topObj)) ≤
                ((sievesBoolLamFun topObj v).val f : Order.Ideal (Sieve topObj))
              rw [sievesBoolLamFun_val_top, sievesBoolLamFun_val_top]
              change (if (u : Sieve topObj) = ⊤ then (⊤ : Order.Ideal (Sieve topObj)) else ⊥) ≤
                if (v : Sieve topObj) = ⊤ then (⊤ : Order.Ideal (Sieve topObj)) else ⊥
              by_cases hu : (u : Sieve topObj) = ⊤
              · have hv : (v : Sieve topObj) = ⊤ := top_unique (hu ▸ huv)
                rw [ite_eq_left hu, ite_eq_left hv]
              · rw [ite_eq_right hu]; exact bot_le }
      naturality := fun {a' b'} r' ↦ by
        rcases a' with ⟨a⟩; rcases b' with ⟨b⟩; rcases r' with ⟨r⟩
        refine PartOrd.ext fun (u : L.presheaf.obj (op a)) ↦ ZCarrier.ext fun c g ↦ ?_
        classical
        change ((sievesBoolLamFun b ((L.presheaf.map r.op).hom u)).val g : Order.Ideal (Sieve c)) =
          ((sievesBoolLamFun a u).val (g ≫ r) : Order.Ideal (Sieve c))
        rcases sievesBool_obj_cases c with rfl | rfl
        · rw [sievesBoolLamFun_val_bot, sievesBoolLamFun_val_bot]
          have hcomp : ((L.presheaf.map g.op).hom ((L.presheaf.map r.op).hom u) : Sieve botObj) =
              ((L.presheaf.map (g ≫ r).op).hom u : Sieve botObj) := by
            rw [op_comp, L.presheaf.map_comp, Frm.hom_comp, FrameHom.comp_apply]
          rw [hcomp]
        · have hb : b = topObj := (sievesBool_obj_cases b).resolve_left fun hb ↦
            sievesBool_top_bot_empty.false (hb ▸ g)
          subst hb
          have ha : a = topObj := (sievesBool_obj_cases a).resolve_left fun ha ↦
            sievesBool_top_bot_empty.false (ha ▸ r)
          subst ha
          have hr : r = 𝟙 topObj := Subsingleton.elim _ _
          subst hr
          have hid_u : (L.presheaf.map (𝟙 topObj).op).hom u = u := by
            change (L.presheaf.map (𝟙 (op topObj))).hom u = u
            rw [L.presheaf.map_id, Frm.hom_id, FrameHom.id_apply]
          rw [sievesBoolLamFun_val_top, sievesBoolLamFun_val_top, hid_u] }
  refine ⟨Λ, fun a (u : L.presheaf.obj (op a))
      (I : ZCarrier ((internalFrmForgetToBddDistLat (ULift.{u} Bool)).obj L ⋙ idlFrmFunctor ⋙
        forgetFrmToSupLat) a) ↦ ⟨fun h ↦ ?_, fun h b f ↦ ?_⟩⟩
  · have hsup : ((internalIdealSup L).natTrans.app (op a)).hom I =
        ⨆ (b : ULift.{u} Bool) (f : b ⟶ a), L.sigma f (idealSup (I.val f)) :=
      internalIdealSup_app_apply L a I
    rcases sievesBool_obj_cases a with rfl | rfl
    · let Iid : Order.Ideal (Sieve botObj) := I.val (𝟙 botObj)
      have hid : Order.Ideal.principal ((L.presheaf.map (𝟙 botObj).op).hom u : Sieve botObj) ≤
          Iid := by
        have h0 := h (𝟙 botObj)
        change ((sievesBoolLamFun botObj u).val (𝟙 botObj) : Order.Ideal (Sieve botObj)) ≤ Iid at h0
        rwa [sievesBoolLamFun_val_bot] at h0
      have hid_u : (L.presheaf.map (𝟙 botObj).op).hom u = u := by
        change (L.presheaf.map (𝟙 (op botObj))).hom u = u
        rw [L.presheaf.map_id, Frm.hom_id, FrameHom.id_apply]
      rw [hid_u] at hid
      have huI : (u : Sieve botObj) ∈ Iid := Order.Ideal.principal_le_iff.mp hid
      have h1 : (u : Sieve botObj) ≤ idealSup Iid := le_sSup huI
      have h2 : idealSup Iid ≤ ((internalIdealSup L).natTrans.app (op botObj)).hom I := by
        rw [hsup]
        have hσid : L.sigma (𝟙 botObj) (idealSup Iid : L.presheaf.obj (op botObj)) =
            idealSup Iid := L.sigma_id botObj _
        exact hσid ▸ le_iSup_of_le botObj (le_iSup
          (fun f : botObj ⟶ botObj ↦ L.sigma f (idealSup (I.val f))) (𝟙 botObj))
      exact h1.trans h2
    · rcases sievesBool_true_trichotomy u with rfl | rfl | rfl
      · change (⊥ : Sieve topObj) ≤ _; exact bot_le
      · let Ibot : Order.Ideal (Sieve botObj) := I.val sievesBoolBotToTopHom
        have hbot : Order.Ideal.principal
              ((L.presheaf.map sievesBoolBotToTopHom.op).hom
                (sievesBoolMiddle : L.presheaf.obj (op topObj)) : Sieve botObj) ≤ Ibot := by
          have h0 := h sievesBoolBotToTopHom
          have hval : ((sievesBoolLamFun topObj (sievesBoolMiddle : L.presheaf.obj (op topObj))).val
              sievesBoolBotToTopHom : Order.Ideal (Sieve botObj)) =
            Order.Ideal.principal ((L.presheaf.map sievesBoolBotToTopHom.op).hom
              (sievesBoolMiddle : L.presheaf.obj (op topObj)) : Sieve botObj) :=
            sievesBoolLamFun_val_bot (sievesBoolMiddle : L.presheaf.obj (op topObj))
              sievesBoolBotToTopHom
          exact hval ▸ h0
        rw [sievesBool_pullback_middle] at hbot
        have htop_mem : (⊤ : Sieve botObj) ∈ Ibot := Order.Ideal.principal_le_iff.mp hbot
        have hIeq : Ibot = ⊤ := Order.Ideal.top_mem_iff_eq_top.mp htop_mem
        have hsup_top : idealSup Ibot = (⊤ : Sieve botObj) := by
          rw [hIeq]; exact le_antisymm le_top (le_sSup (Set.mem_univ (⊤ : Sieve botObj)))
        have hle_bot : (sievesBoolMiddle : L.presheaf.obj (op topObj)) ≤
            L.sigma sievesBoolBotToTopHom (idealSup Ibot : Sieve botObj) := by
          rw [hsup_top]
          exact sievesBool_sigma_top_bot_eq_top.ge
        exact hle_bot.trans (hsup ▸ le_iSup_of_le botObj (le_iSup
          (fun f : botObj ⟶ topObj ↦ L.sigma f (idealSup (I.val f))) sievesBoolBotToTopHom))
      · classical
        let Itop : Order.Ideal (Sieve topObj) := I.val (𝟙 topObj)
        have htop_id : ((sievesBoolLamFun topObj (⊤ : L.presheaf.obj (op topObj))).val
              (𝟙 topObj) : Order.Ideal (Sieve topObj)) ≤ Itop := h (𝟙 topObj)
        rw [sievesBoolLamFun_val_top] at htop_id
        change (if (⊤ : Sieve topObj) = ⊤ then (⊤ : Order.Ideal (Sieve topObj)) else ⊥) ≤
          Itop at htop_id
        rw [ite_eq_left rfl] at htop_id
        have hIeq : Itop = ⊤ := top_unique htop_id
        have hsup_top : idealSup Itop = (⊤ : Sieve topObj) := by
          rw [hIeq]; exact le_antisymm le_top (le_sSup (Set.mem_univ (⊤ : Sieve topObj)))
        have hσid : L.sigma (𝟙 topObj) (idealSup Itop : L.presheaf.obj (op topObj)) = ⊤ := by
          have htop' : (idealSup Itop : L.presheaf.obj (op topObj)) = ⊤ := hsup_top
          rw [htop']
          exact L.sigma_id topObj ⊤
        have hle_sup : L.sigma (𝟙 topObj) (idealSup Itop : L.presheaf.obj (op topObj)) ≤
            ((internalIdealSup L).natTrans.app (op topObj)).hom I := by
          rw [hsup]
          exact le_iSup_of_le topObj (le_iSup
            (fun f : topObj ⟶ topObj ↦ L.sigma f (idealSup (I.val f))) (𝟙 topObj))
        exact hσid.ge.trans hle_sup
  · have hsup : (u : Sieve a) ≤
        ⨆ (c : ULift.{u} Bool) (g : c ⟶ a), L.sigma g (idealSup (I.val g)) :=
      h.trans (internalIdealSup_app_apply L a I).le
    rcases sievesBool_obj_cases a with rfl | rfl
    · have hb : b = botObj := (sievesBool_obj_cases b).resolve_right fun hb ↦
        sievesBool_top_bot_empty.false (hb ▸ f)
      subst hb
      have hf : f = 𝟙 botObj := Subsingleton.elim _ _
      subst hf
      let Iid : Order.Ideal (Sieve botObj) := I.val (𝟙 botObj)
      change ((sievesBoolLamFun botObj u).val (𝟙 botObj) : Order.Ideal (Sieve botObj)) ≤ Iid
      rw [sievesBoolLamFun_val_bot]
      have hid_u : (L.presheaf.map (𝟙 botObj).op).hom u = u := by
        change (L.presheaf.map (𝟙 (op botObj))).hom u = u
        rw [L.presheaf.map_id, Frm.hom_id, FrameHom.id_apply]
      rw [hid_u]
      refine Order.Ideal.principal_le_iff.mpr ?_
      rcases sievesBool_bot_trichotomy u with rfl | rfl
      · exact Order.Ideal.bot_mem Iid
      · by_contra hmem
        have hbot_I : Iid = ⊥ :=
          sievesBool_top_ideal_eq_bot_of_not_mem sievesBool_bot_trichotomy hmem
        have hIid : (⨆ (c : ULift.{u} Bool) (g : c ⟶ botObj), L.sigma g (idealSup (I.val g))) =
            (⊥ : Sieve botObj) := by
          refine le_antisymm (iSup_le fun c ↦ iSup_le fun g ↦ ?_) bot_le
          have hc : c = botObj := (sievesBool_obj_cases c).resolve_right fun hc ↦
            sievesBool_top_bot_empty.false (hc ▸ g)
          subst hc
          have hg : g = 𝟙 botObj := Subsingleton.elim _ _
          subst hg
          change L.sigma (𝟙 botObj) (idealSup Iid : L.presheaf.obj (op botObj)) ≤ ⊥
          rw [L.sigma_id, hbot_I]
          exact sSup_le fun x (hx : x ∈ (⊥ : Order.Ideal (Sieve botObj))) ↦
            Order.Ideal.mem_principal.mp hx
        exact sievesBool_top_not_eq_bot botObj (le_bot_iff.mp (hsup.trans hIid.le))
    · let Ibot : Order.Ideal (Sieve botObj) := I.val sievesBoolBotToTopHom
      let Itop : Order.Ideal (Sieve topObj) := I.val (𝟙 topObj)
      have h_bot_of_not_bot : (u : Sieve topObj) ≠ ⊥ → Ibot = ⊤ := by
        intro hu0
        by_contra hne_top
        have hmem : (⊤ : Sieve botObj) ∉ Ibot :=
          fun hm ↦ hne_top (Order.Ideal.top_mem_iff_eq_top.mp hm)
        have hbot_I : Ibot = ⊥ :=
          sievesBool_top_ideal_eq_bot_of_not_mem sievesBool_bot_trichotomy hmem
        have hnot_id : (⊤ : Sieve topObj) ∉ Itop ∧ sievesBoolMiddle ∉ Itop := by
          constructor <;> intro hmem_id
          · have hcomp := I.lax_compat (𝟙 topObj) sievesBoolBotToTopHom
            rw [Category.comp_id] at hcomp
            have hpb : (L.presheaf.map sievesBoolBotToTopHom.op).hom (⊤ : Sieve topObj) ∈ Ibot :=
              hcomp ⟨(⊤ : Sieve topObj), hmem_id, le_rfl⟩
            have htop_map : (L.presheaf.map sievesBoolBotToTopHom.op).hom (⊤ : Sieve topObj) =
                (⊤ : Sieve botObj) := map_top _
            rw [htop_map] at hpb
            exact hmem hpb
          · have hcomp := I.lax_compat (𝟙 topObj) sievesBoolBotToTopHom
            rw [Category.comp_id] at hcomp
            have hpb : (L.presheaf.map sievesBoolBotToTopHom.op).hom sievesBoolMiddle ∈ Ibot :=
              hcomp ⟨sievesBoolMiddle, hmem_id, le_rfl⟩
            rw [sievesBool_pullback_middle] at hpb
            exact hmem hpb
        have hId_bot : Itop = ⊥ := by
          ext x
          refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
          · rcases sievesBool_true_trichotomy x with rfl | rfl | rfl
            · exact Order.Ideal.mem_principal.mpr le_rfl
            · exact absurd hx hnot_id.2
            · exact absurd hx hnot_id.1
          · have hx0 : x = ⊥ := le_bot_iff.mp (Order.Ideal.mem_principal.mp hx)
            rw [hx0]
            exact Order.Ideal.bot_mem _
        have hsup_zero : (⨆ (c : ULift.{u} Bool) (g : c ⟶ topObj), L.sigma g (idealSup (I.val g))) =
            (⊥ : Sieve topObj) := by
          refine le_antisymm (iSup_le fun c ↦ iSup_le fun g ↦ ?_) bot_le
          rcases sievesBool_obj_cases c with rfl | rfl
          · have hg : g = sievesBoolBotToTopHom := Subsingleton.elim _ _
            subst hg
            change L.sigma sievesBoolBotToTopHom (idealSup Ibot : L.presheaf.obj (op botObj)) ≤ ⊥
            have hIbot_bot : (idealSup Ibot : L.presheaf.obj (op botObj)) = ⊥ := by
              rw [hbot_I]
              exact le_antisymm (sSup_le fun x (hx : x ∈ (⊥ : Order.Ideal (Sieve botObj))) ↦
                Order.Ideal.mem_principal.mp hx) bot_le
            rw [hIbot_bot]
            exact le_of_eq (map_bot (L.sigmaSupHom sievesBoolBotToTopHom))
          · have hg : g = 𝟙 topObj := Subsingleton.elim _ _
            subst hg
            change L.sigma (𝟙 topObj) (idealSup Itop : L.presheaf.obj (op topObj)) ≤ ⊥
            have hItop_bot : (idealSup Itop : L.presheaf.obj (op topObj)) = ⊥ := by
              rw [hId_bot]
              exact le_antisymm (sSup_le fun x (hx : x ∈ (⊥ : Order.Ideal (Sieve topObj))) ↦
                Order.Ideal.mem_principal.mp hx) bot_le
            rw [hItop_bot, L.sigma_id]
        exact hu0 (le_bot_iff.mp (hsup.trans hsup_zero.le))
      rcases sievesBool_obj_cases b with rfl | rfl
      · have hf : f = sievesBoolBotToTopHom := Subsingleton.elim _ _
        subst hf
        change ((sievesBoolLamFun topObj u).val sievesBoolBotToTopHom :
          Order.Ideal (Sieve botObj)) ≤ Ibot
        rw [sievesBoolLamFun_val_bot]
        refine Order.Ideal.principal_le_iff.mpr ?_
        rcases sievesBool_true_trichotomy u with rfl | rfl | rfl
        · have hbot_map : (L.presheaf.map sievesBoolBotToTopHom.op).hom (⊥ : Sieve topObj) =
              (⊥ : Sieve botObj) := map_bot _
          rw [hbot_map]
          exact Order.Ideal.bot_mem Ibot
        · rw [sievesBool_pullback_middle]
          have hI : Ibot = ⊤ := h_bot_of_not_bot sievesBool_middle_ne_bot
          rw [hI]; trivial
        · have htop_map : (L.presheaf.map sievesBoolBotToTopHom.op).hom (⊤ : Sieve topObj) =
              (⊤ : Sieve botObj) := map_top _
          rw [htop_map]
          have hI : Ibot = ⊤ := h_bot_of_not_bot (sievesBool_top_not_eq_bot topObj)
          rw [hI]; trivial
      · have hf : f = 𝟙 topObj := Subsingleton.elim _ _
        subst hf
        change ((sievesBoolLamFun topObj u).val (𝟙 topObj) : Order.Ideal (Sieve topObj)) ≤ Itop
        rw [sievesBoolLamFun_val_top]
        by_cases htop_u : (u : Sieve (ULift.up.{u} true)) = ⊤
        · simp only [htop_u, ↓reduceIte]
          have htop_mem : (⊤ : Sieve topObj) ∈ Itop := by
            by_contra hmem
            have hle_mid : idealSup Itop ≤ sievesBoolMiddle := by
              refine sSup_le fun x hx ↦ ?_
              rcases sievesBool_true_trichotomy x with rfl | rfl | rfl
              · exact bot_le
              · exact le_rfl
              · exact absurd hx hmem
            have hsup_mid :
                (⨆ (c : ULift.{u} Bool) (g : c ⟶ topObj), L.sigma g (idealSup (I.val g))) ≤
                sievesBoolMiddle := by
              refine iSup_le fun c ↦ iSup_le fun g ↦ ?_
              rcases sievesBool_obj_cases c with rfl | rfl
              · have hg : g = sievesBoolBotToTopHom := Subsingleton.elim _ _
                subst hg
                exact sievesBool_sigma_le_middle (idealSup Ibot : Sieve botObj)
              · have hg : g = 𝟙 topObj := Subsingleton.elim _ _
                subst hg
                change L.sigma (𝟙 topObj) (idealSup Itop) ≤ sievesBoolMiddle
                rw [L.sigma_id]
                exact hle_mid
            have h1mid : (⊤ : Sieve topObj) ≤ sievesBoolMiddle := (htop_u ▸ hsup).trans hsup_mid
            exact sievesBool_top_ne_middle (top_unique h1mid).symm
          exact top_le_iff.mpr (Order.Ideal.top_mem_iff_eq_top.mp htop_mem)
        · simp only [htop_u, ↓reduceIte]
          exact bot_le

end SievesBoolExample

/-! ### Part 2: Internal Stable Local Compactness (`Section 3.2`) -/

section InternalStableLocalCompactness

variable {C : Type u} [SmallCategory C]

/-- Frobenius reciprocity for sectionwise ideals: for an internal frame
`L : InternalFrm C`, a morphism `f : b ⟶ a`, an ideal `I` of `L(b)`, and an ideal `J` of `L(a)`,
$\Sigma_f[I \cap Lf[J]] = \Sigma_f[I] \cap J$. -/
theorem sigma_ideal_inter_map (L : InternalFrm C) {b a : C} (f : b ⟶ a)
    (I : Order.Ideal (L.presheaf.obj (op b))) (J : Order.Ideal (L.presheaf.obj (op a))) :
    idealMap (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a))
        (I ⊓ idealMap ((L.presheaf.map f.op).hom : L.presheaf.obj (op a) →o L.presheaf.obj (op b))
          J) =
      idealMap (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a)) I ⊓ J := by
  refine le_antisymm ?_ ?_
  · have hleft : I ⊓ idealMap ((L.presheaf.map f.op).hom :
        L.presheaf.obj (op a) →o L.presheaf.obj (op b)) J ≤ I := inf_le_left
    have hright : I ⊓ idealMap ((L.presheaf.map f.op).hom :
        L.presheaf.obj (op a) →o L.presheaf.obj (op b)) J ≤
        idealMap ((L.presheaf.map f.op).hom :
          L.presheaf.obj (op a) →o L.presheaf.obj (op b)) J := inf_le_right
    refine le_inf
      (idealMap_mono (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a)) hleft) ?_
    refine (idealMap_mono (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a))
        hright).trans ?_
    rw [← idealMap_comp]
    intro x ⟨y, hy, hxy⟩
    have hle : (L.sigmaSupHom f) ((L.presheaf.map f.op).hom y) ≤ y :=
      L.sigma_map_le f y
    exact J.lower (hxy.trans hle) hy
  · intro v ⟨hvI, hvJ⟩
    rcases hvI with ⟨u, huI, hvu⟩
    have hv_eq : v = L.sigma f ((L.presheaf.map f.op).hom v ⊓ u) := by
      have hσ : L.sigma f u = (L.sigmaSupHom f) u := rfl
      rw [L.frobenius f v u, inf_eq_left.mpr (hvu.trans_eq hσ.symm)]
    refine ⟨(L.presheaf.map f.op).hom v ⊓ u, ⟨?_, ?_⟩, hv_eq.le⟩
    · exact I.lower inf_le_right huI
    · exact ⟨v, hvJ, inf_le_left⟩

variable [HasWeakPullbacks C]

/-- An internal frame `L : InternalFrm C` is *internally stably locally compact* if it has a
natural transformation `Λ : L ⟶ Idl_{Ĉ} L` sectionwise left adjoint to `internalIdealSup L`
that also preserves binary meets `Λ_a(u ⊓ w) = Λ_a(u) ⊓ Λ_a(w)` at every stage `a : C`. -/
def IsInternalStablyLocallyCompactFrame (L : InternalFrm C) : Prop :=
  ∃ Λ : L.presheaf ⋙ forgetFrmToPartOrd ⟶ (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd,
    (∀ a : C, GaloisConnection (Λ.app (op a)).hom ((internalIdealSup L).natTrans.app (op a)).hom) ∧
    (∀ (a : C) (u w : L.presheaf.obj (op a)),
      let uv : L.presheaf.obj (op a) := u ⊓ w
      let lu : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
          forgetFrmToSupLat) a := (Λ.app (op a)).hom u
      let lw : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
          forgetFrmToSupLat) a := (Λ.app (op a)).hom w
      let luw : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
          forgetFrmToSupLat) a := (Λ.app (op a)).hom uv
      luw = lu ⊓ lw)

theorem isInternalStablyLocallyCompactFrame_def (L : InternalFrm C) :
    IsInternalStablyLocallyCompactFrame L =
      (∃ Λ : L.presheaf ⋙ forgetFrmToPartOrd ⟶
          (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd,
        (∀ a : C,
          GaloisConnection (Λ.app (op a)).hom ((internalIdealSup L).natTrans.app (op a)).hom) ∧
        (∀ (a : C) (u w : L.presheaf.obj (op a)),
          let uv : L.presheaf.obj (op a) := u ⊓ w
          let lu : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
              forgetFrmToSupLat) a := (Λ.app (op a)).hom u
          let lw : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
              forgetFrmToSupLat) a := (Λ.app (op a)).hom w
          let luw : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
              forgetFrmToSupLat) a := (Λ.app (op a)).hom uv
          luw = lu ⊓ lw)) := rfl

theorem IsInternalStablyLocallyCompactFrame.isInternalLocallyCompactFrame {L : InternalFrm C}
    (hL : IsInternalStablyLocallyCompactFrame L) : IsInternalLocallyCompactFrame L :=
  ⟨hL.choose, hL.choose_spec.1⟩

/-- If an internal frame `L : InternalFrm C` is internally stably locally compact,
then every section `L(a)` is a stably locally compact frame
(`IsStablyLocallyCompactFrame (L.presheaf.obj (op a))`). -/
theorem isStablyLocallyCompactFrame_section (L : InternalFrm C)
    (hL : IsInternalStablyLocallyCompactFrame L) (a : C) :
    IsStablyLocallyCompactFrame (L.presheaf.obj (op a)) := by
  obtain ⟨Λ, hΛ, hΛ_inf⟩ := hL
  rw [isStablyLocallyCompactFrame_iff_exists_inf_gc]
  refine ⟨⟨sectionWayBelowIdeal L Λ a, ?_⟩, gc_sectionWayBelowIdeal_idealSup L hΛ a, fun u w ↦ ?_⟩
  · intro u₁ u₂ hu
    rw [sectionWayBelowIdeal_eq_wayBelowIdeal L hΛ a u₁,
      sectionWayBelowIdeal_eq_wayBelowIdeal L hΛ a u₂]
    exact wayBelowIdeal_mono hu
  · refine le_antisymm ?_ ?_
    · change sectionWayBelowIdeal L Λ a (u ⊓ w) ≤
        sectionWayBelowIdeal L Λ a u ⊓ sectionWayBelowIdeal L Λ a w
      rw [sectionWayBelowIdeal_eq_wayBelowIdeal L hΛ a (u ⊓ w),
        sectionWayBelowIdeal_eq_wayBelowIdeal L hΛ a u,
        sectionWayBelowIdeal_eq_wayBelowIdeal L hΛ a w]
      exact le_inf (wayBelowIdeal_mono inf_le_left) (wayBelowIdeal_mono inf_le_right)
    · let lam : L.presheaf.obj (op a) →
          ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
            forgetFrmToSupLat) a := fun x ↦ (Λ.app (op a)).hom x
      let SU : Set (L.presheaf.obj (op a)) := ⋃ (b : C) (f : b ⟶ a),
        ((idealMap (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a))
          ((lam u).val f) :
            Order.Ideal (L.presheaf.obj (op a))) : Set (L.presheaf.obj (op a)))
      let SW : Set (L.presheaf.obj (op a)) := ⋃ (c : C) (g : c ⟶ a),
        ((idealMap (L.sigmaSupHom g : L.presheaf.obj (op c) →o L.presheaf.obj (op a))
          ((lam w).val g) :
            Order.Ideal (L.presheaf.obj (op a))) : Set (L.presheaf.obj (op a)))
      have hSU_low : IsLowerSet SU := by
        intro x y hyx hx
        rcases Set.mem_iUnion.mp hx with ⟨b, hx'⟩
        rcases Set.mem_iUnion.mp hx' with ⟨f, hxf⟩
        exact Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨f,
          (idealMap (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a))
            ((lam u).val f)).lower hyx hxf⟩⟩
      have hSW_low : IsLowerSet SW := by
        intro x y hyx hx
        rcases Set.mem_iUnion.mp hx with ⟨c, hx'⟩
        rcases Set.mem_iUnion.mp hx' with ⟨g, hxg⟩
        exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨g,
          (idealMap (L.sigmaSupHom g : L.presheaf.obj (op c) →o L.presheaf.obj (op a))
            ((lam w).val g)).lower hyx hxg⟩⟩
      change idealSpan SU ⊓ idealSpan SW ≤ sectionWayBelowIdeal L Λ a (u ⊓ w)
      rw [← idealSpan_inter_of_isLowerSet hSU_low hSW_low, idealSpan_le_iff]
      rintro x ⟨hxU, hxW⟩
      rcases Set.mem_iUnion.mp hxU with ⟨b, hxU'⟩
      rcases Set.mem_iUnion.mp hxU' with ⟨f, hxf⟩
      rcases Set.mem_iUnion.mp hxW with ⟨c, hxW'⟩
      rcases Set.mem_iUnion.mp hxW' with ⟨g, hxg⟩
      have hx_inter : x ∈
          (idealMap (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a))
              ((lam u).val f) ⊓
           idealMap (L.sigmaSupHom g : L.presheaf.obj (op c) →o L.presheaf.obj (op a))
              ((lam w).val g)) :=
        ⟨hxf, hxg⟩
      rw [← sigma_ideal_inter_map L f ((lam u).val f)
        (idealMap (L.sigmaSupHom g : L.presheaf.obj (op c) →o L.presheaf.obj (op a))
          ((lam w).val g))] at hx_inter
      rcases hx_inter with ⟨y, ⟨hyU, hyW⟩, hxy⟩
      let d : C := weakPullback f g
      let p : d ⟶ b := weakPullback.fst f g
      let q : d ⟶ c := weakPullback.snd f g
      have hbc_map : idealMap
          ((L.presheaf.map f.op).hom : L.presheaf.obj (op a) →o L.presheaf.obj (op b))
          (idealMap (L.sigmaSupHom g : L.presheaf.obj (op c) →o L.presheaf.obj (op a))
            ((lam w).val g : Order.Ideal (L.presheaf.obj (op c)))) =
          idealMap (L.sigmaSupHom p : L.presheaf.obj (op d) →o L.presheaf.obj (op b))
            (idealMap
              ((L.presheaf.map q.op).hom : L.presheaf.obj (op c) →o L.presheaf.obj (op d))
              ((lam w).val g : Order.Ideal (L.presheaf.obj (op c)))) := by
        rw [← idealMap_comp
          ((L.presheaf.map f.op).hom : L.presheaf.obj (op a) →o L.presheaf.obj (op b))
          (L.sigmaSupHom g : L.presheaf.obj (op c) →o L.presheaf.obj (op a))
          ((lam w).val g : Order.Ideal (L.presheaf.obj (op c))),
          ← idealMap_comp
          (L.sigmaSupHom p : L.presheaf.obj (op d) →o L.presheaf.obj (op b))
          ((L.presheaf.map q.op).hom : L.presheaf.obj (op c) →o L.presheaf.obj (op d))
          ((lam w).val g : Order.Ideal (L.presheaf.obj (op c)))]
        congr 1
        ext z
        exact L.beckChevalley (isWeakPullbackSq_weakPullback f g).symm z
      rw [hbc_map] at hyW
      let Iuf : Order.Ideal (L.presheaf.obj (op b)) := (lam u).val f
      let Iwg : Order.Ideal (L.presheaf.obj (op d)) := idealMap
        ((L.presheaf.map q.op).hom : L.presheaf.obj (op c) →o L.presheaf.obj (op d))
        ((lam w).val g : Order.Ideal (L.presheaf.obj (op c)))
      have hcomm_inter :
          Iuf ⊓ idealMap (L.sigmaSupHom p : L.presheaf.obj (op d) →o L.presheaf.obj (op b)) Iwg =
          idealMap (L.sigmaSupHom p : L.presheaf.obj (op d) →o L.presheaf.obj (op b))
            (idealMap
                ((L.presheaf.map p.op).hom : L.presheaf.obj (op b) →o L.presheaf.obj (op d)) Iuf ⊓
              Iwg) := by
        rw [inf_comm, ← sigma_ideal_inter_map L p Iwg Iuf, inf_comm]
      have hy_in : y ∈ idealMap
          (L.sigmaSupHom p : L.presheaf.obj (op d) →o L.presheaf.obj (op b))
          (idealMap
              ((L.presheaf.map p.op).hom : L.presheaf.obj (op b) →o L.presheaf.obj (op d)) Iuf ⊓
            Iwg) := by
        rw [← hcomm_inter]
        exact ⟨hyU, hyW⟩
      rcases hy_in with ⟨z, hz, hyz⟩
      have hcond : p ≫ f = q ≫ g := weakPullback.condition
      let Iuw : Order.Ideal (L.presheaf.obj (op d)) := (lam (u ⊓ w)).val (p ≫ f)
      have hz_compat : z ∈ Iuw := by
        have hinf_eq : ((lam (u ⊓ w) : (internalFrmIdlObj L).presheaf.obj (op a))) =
            (lam u : (internalFrmIdlObj L).presheaf.obj (op a)) ⊓
              (lam w : (internalFrmIdlObj L).presheaf.obj (op a)) :=
          hΛ_inf a u w
        let Iu : Order.Ideal (L.presheaf.obj (op d)) := (lam u).val (p ≫ f)
        let Iw : Order.Ideal (L.presheaf.obj (op d)) := (lam w).val (p ≫ f)
        have hinf_val : Iuw = Iu ⊓ Iw := by
          have hval := congrArg (fun ξ : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙
              idlFrmFunctor ⋙ forgetFrmToSupLat) a ↦
            (ξ.val (p ≫ f) : Order.Ideal (L.presheaf.obj (op d)))) hinf_eq
          exact hval
        rw [hinf_val]
        refine ⟨((lam u).lax_compat f p) hz.1, ?_⟩
        let Iw_qg : Order.Ideal (L.presheaf.obj (op d)) := (lam w).val (q ≫ g)
        have hz_qg : z ∈ Iw_qg := ((lam w).lax_compat g q) hz.2
        have hIw_eq : Iw_qg = Iw :=
          congrArg (fun k : d ⟶ a ↦ ((lam w).val k : Order.Ideal (L.presheaf.obj (op d))))
            hcond.symm
        exact hIw_eq ▸ hz_qg
      have hx_le : x ≤ L.sigma (p ≫ f) z := by
        calc x ≤ L.sigma f y := hxy
          _ ≤ L.sigma f (L.sigma p z) := L.sigma_mono f hyz
          _ = L.sigma (p ≫ f) z := (L.sigma_comp p f z).symm
      exact subset_idealSpan _
        (Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨p ≫ f, ⟨z, hz_compat, hx_le⟩⟩⟩)

end InternalStableLocalCompactness

/-! ### Part 3: Internal Compactness, Stable Compactness, and Example 3.11 (`Section 3.3`) -/

section InternalCompactness

variable {C : Type u} [SmallCategory C] [HasWeakPullbacks C]

/-- An internal frame `L : InternalFrm C` is *internally compact* if the top ideal family
`(L(θ₀ f))_{f : b ⟶ a}` (i.e. `⊤ : (internalFrmIdlObj L)(a)`) is the unique internal ideal
`I` satisfying `internalIdealSup L I = ⊤` at every stage `a : C`. -/
def IsInternalCompactFrame (L : InternalFrm C) : Prop :=
  ∀ (a : C) (I : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
      forgetFrmToSupLat) a),
    ((internalIdealSup L).natTrans.app (op a)).hom I = ⊤ → I = ⊤

theorem isInternalCompactFrame_def (L : InternalFrm C) :
    IsInternalCompactFrame L =
      (∀ (a : C) (I : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
          forgetFrmToSupLat) a),
        ((internalIdealSup L).natTrans.app (op a)).hom I = ⊤ → I = ⊤) := rfl

/-- Terminal presheaf `1` in `Cᵒᵖ ⥤ PartOrd.{u}`. -/
def terminalPosPresheaf : Cᵒᵖ ⥤ PartOrd.{u} :=
  (Functor.const Cᵒᵖ).obj (PartOrd.of PUnit.{u + 1})

/-- Constant `⊤` natural transformation `(internalFrmIdlObj L) ⟶ L` in `Cᵒᵖ ⥤ PartOrd.{u}`. -/
def internalIdealTopConst (L : InternalFrm C) :
    (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd ⟶ L.presheaf ⋙ forgetFrmToPartOrd where
  app a := PartOrd.ofHom
    { toFun := fun _ ↦ (⊤ : L.presheaf.obj a)
      monotone' := fun _ _ _ ↦ le_rfl }
  naturality {x y} r := PartOrd.ext fun _ ↦ by
    change (⊤ : L.presheaf.obj y) = (L.presheaf.map r).hom (⊤ : L.presheaf.obj x)
    exact (map_top (L.presheaf.map r).hom).symm

/-- Equalizer fork on `internalIdealSup L` and `internalIdealTopConst L` in `Cᵒᵖ ⥤ PartOrd.{u}`
with cone point `terminalPosPresheaf C` mapping `PUnit.unit ↦ ⊤`. -/
def internalIdealEqualizerFork (L : InternalFrm C) :
    Fork (Functor.whiskerRight (internalIdealSup L).natTrans forgetFrmToPartOrd)
      (internalIdealTopConst L) :=
  Fork.ofι
    ({ app := fun a ↦ PartOrd.ofHom
          { toFun := fun _ ↦ (⊤ : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙
              idlFrmFunctor ⋙ forgetFrmToSupLat) a.unop)
            monotone' := fun _ _ _ ↦ le_rfl }
       naturality := fun {x y} r ↦ PartOrd.ext fun _ ↦ by
         change (⊤ : (internalFrmIdlObj L).presheaf.obj y) =
           ((internalFrmIdlObj L).presheaf.map r).hom
             (⊤ : (internalFrmIdlObj L).presheaf.obj x)
         exact (map_top ((internalFrmIdlObj L).presheaf.map r).hom).symm } :
      terminalPosPresheaf ⟶ (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd)
    (NatTrans.ext (funext fun a ↦ PartOrd.ext fun _ ↦ by
      change ((internalIdealSup L).natTrans.app a).hom (⊤ : (internalFrmIdlObj L).presheaf.obj a) =
        (⊤ : L.presheaf.obj a)
      exact map_top ((internalIdealSup L).natTrans.app a).hom))

/-- Equalizer characterization of internal compactness: `IsInternalCompactFrame L` holds if and
only if `internalIdealEqualizerFork L` is a limit cone in `Cᵒᵖ ⥤ PartOrd.{u}`. -/
theorem isInternalCompactFrame_iff_isLimit_equalizerFork (L : InternalFrm C) :
    IsInternalCompactFrame L ↔ Nonempty (IsLimit (internalIdealEqualizerFork L)) := by
  refine ⟨fun hL ↦ ?_, fun ⟨hlim⟩ a I hI ↦ ?_⟩
  · refine ⟨Fork.IsLimit.mk (internalIdealEqualizerFork L) ?_ ?_ ?_⟩
    · intro s
      exact
        { app := fun _ ↦ PartOrd.ofHom
            { toFun := fun _ ↦ PUnit.unit
              monotone' := fun _ _ _ ↦ le_rfl }
          naturality := fun _ _ _ ↦ PartOrd.ext fun _ ↦ rfl }
    · intro s
      exact NatTrans.ext (funext fun a ↦ PartOrd.ext fun x ↦ by
        have hw := ConcreteCategory.congr_hom (C := PartOrd.{u})
          (congrArg (fun η ↦ η.app a) s.condition) x
        exact (hL a.unop (s.ι.app a x) hw).symm)
    · intro _ _ _
      exact NatTrans.ext (funext fun _ ↦ PartOrd.ext fun _ ↦ rfl)
  let constPt : Cᵒᵖ ⥤ PartOrd.{u} :=
    { obj := fun b ↦ PartOrd.of { J : (internalFrmIdlObj L).presheaf.obj b //
        ((internalIdealSup L).natTrans.app b).hom J = ⊤ }
      map := fun {b c} r ↦ PartOrd.ofHom
        { toFun := fun J ↦ ⟨((internalFrmIdlObj L).presheaf.map r).hom J.1, by
            have hnat := ConcreteCategory.congr_hom (C := Frm.{u})
              ((internalIdealSup L).natTrans.naturality r) J.1
            change ((internalIdealSup L).natTrans.app c).hom
                (((internalFrmIdlObj L).presheaf.map r).hom J.1) = ⊤
            change ((internalIdealSup L).natTrans.app c).hom
                (((internalFrmIdlObj L).presheaf.map r).hom J.1) =
              (L.presheaf.map r).hom (((internalIdealSup L).natTrans.app b).hom J.1) at hnat
            rw [hnat, J.2]
            exact map_top _⟩
          monotone' := fun _ _ h ↦ OrderHomClass.mono ((internalFrmIdlObj L).presheaf.map r).hom h }
      map_id b := PartOrd.ext fun J ↦ Subtype.ext
        (ConcreteCategory.congr_hom (C := Frm.{u}) ((internalFrmIdlObj L).presheaf.map_id b) J.1)
      map_comp f g := PartOrd.ext fun J ↦ Subtype.ext
        (ConcreteCategory.congr_hom (C := Frm.{u})
          ((internalFrmIdlObj L).presheaf.map_comp f g) J.1) }
  let s : Fork (Functor.whiskerRight (internalIdealSup L).natTrans forgetFrmToPartOrd)
      (internalIdealTopConst L) :=
    Fork.ofι
      ({ app := fun b ↦ PartOrd.ofHom ⟨Subtype.val, fun _ _ h ↦ h⟩
         naturality := fun _ _ _ ↦ PartOrd.ext fun _ ↦ rfl } :
        constPt ⟶ (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd)
      (NatTrans.ext (funext fun _ ↦ PartOrd.ext fun J ↦ J.2))
  have hfac := ConcreteCategory.congr_hom (C := PartOrd.{u})
    (congrArg (fun η ↦ η.app (op a)) (hlim.fac s WalkingParallelPair.zero)) ⟨I, hI⟩
  exact hfac.symm

/-- If an internal frame `L : InternalFrm C` is internally compact, then every
section `L(a)` is a compact frame (`IsCompactFrame (L.presheaf.obj (op a))`). -/
theorem isCompactFrame_section (L : InternalFrm C)
    (hL : IsInternalCompactFrame L) (a : C) :
    IsCompactFrame (L.presheaf.obj (op a)) := by
  rw [isCompactFrame_iff_forall_idealSup_eq_top]
  intro I hI
  have hsup : ((internalIdealSup L).natTrans.app (op a)).hom (idealToInternalIdeal L a I) = ⊤ := by
    rw [internalIdealSup_idealToInternalIdeal]
    exact hI
  have htop := hL a (idealToInternalIdeal L a I) hsup
  have h1 := congrArg (fun z : ZCarrier _ a ↦ z.val (𝟙 a)) htop
  have hid_map : ((L.presheaf.map (𝟙 a).op).hom :
      L.presheaf.obj (op a) →o L.presheaf.obj (op a)) = OrderHom.id := by
    ext x
    change (L.presheaf.map (𝟙 (op a))).hom x = x
    rw [L.presheaf.map_id, Frm.hom_id, FrameHom.id_apply]
  rw [val_idealToInternalIdeal, hid_map, idealMap_id, ZCarrier.val_top] at h1
  exact h1

/-- An internal frame `L : InternalFrm C` is *internally stably compact* if it is both internally
stably locally compact and internally compact. -/
def IsInternalStablyCompactFrame (L : InternalFrm C) : Prop :=
  IsInternalStablyLocallyCompactFrame L ∧ IsInternalCompactFrame L

theorem isInternalStablyCompactFrame_def (L : InternalFrm C) :
    IsInternalStablyCompactFrame L =
      (IsInternalStablyLocallyCompactFrame L ∧ IsInternalCompactFrame L) := rfl

/-- Every section of an internally stably compact frame is stably compact. -/
theorem isStablyCompactFrame_section (L : InternalFrm C)
    (hL : IsInternalStablyCompactFrame L) (a : C) :
    IsStablyCompactFrame (L.presheaf.obj (op a)) :=
  ⟨isStablyLocallyCompactFrame_section L hL.1 a, isCompactFrame_section L hL.2 a⟩

end InternalCompactness

section SievesBoolCompactExample

/-- Over `ULift.{u} Bool`, `sievesInternalFrm (ULift.{u} Bool)` (`Ω`) is internally compact. -/
theorem isInternalCompactFrame_sieves_bool :
    IsInternalCompactFrame (sievesInternalFrm (ULift.{u} Bool)) := by
  let L := sievesInternalFrm (ULift.{u} Bool)
  let topObj : ULift.{u} Bool := ULift.up true
  let botObj : ULift.{u} Bool := ULift.up false
  intro a I hI
  have hsup := (internalIdealSup_app_apply L a I).symm.trans hI
  have hbot_mem : ∀ (c : ULift.{u} Bool) (g : c ⟶ a),
      (I.val g : Order.Ideal (Sieve c)) = ⊤ := by
    rcases sievesBool_obj_cases a with rfl | rfl
    · intro c g
      have hc : c = botObj := (sievesBool_obj_cases c).resolve_right fun hc ↦
        sievesBool_top_bot_empty.false (hc ▸ g)
      subst hc
      have hg : g = 𝟙 botObj := Subsingleton.elim _ _
      subst hg
      by_contra hne
      let Ibot : Order.Ideal (Sieve botObj) := I.val (𝟙 botObj)
      have hmem' : (⊤ : Sieve botObj) ∉ Ibot :=
        fun hm ↦ hne (Order.Ideal.top_mem_iff_eq_top.mp hm)
      have hbot_I : Ibot = ⊥ :=
        sievesBool_top_ideal_eq_bot_of_not_mem sievesBool_bot_trichotomy hmem'
      have hzero : (⨆ (d : ULift.{u} Bool) (k : d ⟶ botObj), L.sigma k (idealSup (I.val k))) =
          (⊥ : Sieve botObj) := by
        refine le_antisymm (iSup_le fun d ↦ iSup_le fun k ↦ ?_) bot_le
        have hd : d = botObj := (sievesBool_obj_cases d).resolve_right fun hd ↦
          sievesBool_top_bot_empty.false (hd ▸ k)
        subst hd
        have hk : k = 𝟙 botObj := Subsingleton.elim _ _
        subst hk
        change L.sigma (𝟙 botObj) (idealSup Ibot) ≤ ⊥
        rw [L.sigma_id, hbot_I]
        exact (sSup_le fun x (hx : x ∈ (⊥ : Order.Ideal (Sieve botObj))) ↦
          Order.Ideal.mem_principal.mp hx)
      change (⨆ (d : ULift.{u} Bool) (k : d ⟶ botObj), L.sigma k (idealSup (I.val k))) =
        (⊤ : Sieve botObj) at hsup
      rw [hzero] at hsup
      exact sievesBool_top_not_eq_bot botObj hsup.symm
    · let Itop : Order.Ideal (Sieve topObj) := I.val (𝟙 topObj)
      have htop_id : (⊤ : Sieve topObj) ∈ Itop := by
        by_contra hmem
        have hle_mid : idealSup Itop ≤ sievesBoolMiddle := by
          refine sSup_le fun x hx ↦ ?_
          rcases sievesBool_true_trichotomy x with rfl | rfl | rfl
          · exact bot_le
          · exact le_rfl
          · exact absurd hx hmem
        have hsup_mid :
            (⨆ (d : ULift.{u} Bool) (k : d ⟶ topObj), L.sigma k (idealSup (I.val k))) ≤
            sievesBoolMiddle := by
          refine iSup_le fun d ↦ iSup_le fun k ↦ ?_
          rcases sievesBool_obj_cases d with rfl | rfl
          · have hk : k = sievesBoolBotToTopHom := Subsingleton.elim _ _
            subst hk
            let Ib : Order.Ideal (Sieve botObj) := I.val sievesBoolBotToTopHom
            exact sievesBool_sigma_le_middle (idealSup Ib : Sieve botObj)
          · have hk : k = 𝟙 topObj := Subsingleton.elim _ _
            subst hk
            change L.sigma (𝟙 topObj) (idealSup Itop) ≤ sievesBoolMiddle
            rw [L.sigma_id]
            exact hle_mid
        have htop_eq : (⨆ (d : ULift.{u} Bool) (k : d ⟶ topObj), L.sigma k (idealSup (I.val k))) =
            (⊤ : Sieve topObj) := hsup
        rw [htop_eq] at hsup_mid
        exact sievesBool_top_ne_middle (top_unique hsup_mid).symm
      intro c g
      let Ic : Order.Ideal (Sieve c) := I.val g
      have hcomp := I.lax_compat (𝟙 topObj) g
      rw [Category.comp_id] at hcomp
      have hpb : ((L.presheaf.map g.op).hom (⊤ : L.presheaf.obj (op topObj)) : Sieve c) ∈ Ic :=
        hcomp ⟨(⊤ : Sieve topObj), htop_id, le_rfl⟩
      have htop_map : ((L.presheaf.map g.op).hom (⊤ : L.presheaf.obj (op topObj)) : Sieve c) =
          (⊤ : Sieve c) := map_top (L.presheaf.map g.op).hom
      rw [htop_map] at hpb
      exact Order.Ideal.top_mem_iff_eq_top.mp hpb
  exact ZCarrier.ext fun c g ↦ hbot_mem c g

private def twoStageFalseTopIdeal (L : InternalFrm (ULift.{u} Bool)) :
    ZCarrier ((internalFrmForgetToBddDistLat (ULift.{u} Bool)).obj L ⋙ idlFrmFunctor ⋙
      forgetFrmToSupLat) (ULift.up.{u} true) where
  val b _ := if b = ULift.up.{u} true then ⊥ else ⊤
  lax_compat {b c} f g := by
    classical
    change idealMap ((L.presheaf.map g.op).hom : L.presheaf.obj (op b) →o L.presheaf.obj (op c))
        (if b = ULift.up.{u} true then (⊥ : Order.Ideal (L.presheaf.obj (op b))) else ⊤) ≤
      if c = ULift.up.{u} true then (⊥ : Order.Ideal (L.presheaf.obj (op c))) else ⊤
    by_cases hb : b = ULift.up.{u} true
    · rw [ite_eq_left hb, idealMap_bot]
      exact bot_le
    · have hb0 : b = ULift.up.{u} false := (sievesBool_obj_cases b).resolve_right hb
      have hc : c ≠ ULift.up.{u} true := fun hc ↦
        sievesBool_top_bot_empty.false (hc ▸ hb0 ▸ g)
      rw [ite_eq_right hc]
      exact le_top

/-- In the subobject classifier `sievesInternalFrm (ULift.{u} Bool)` over
`ULift.{u} Bool`, the middle element `sievesBoolMiddle` of `Ω(1) ≃o Fin 3` satisfies
`Order.WayBelow sievesBoolMiddle sievesBoolMiddle` in the section `Ω(1)`, yet
`¬ InternalWayBelow _ (ULift.up true) sievesBoolMiddle sievesBoolMiddle`. -/
theorem exists_wayBelow_not_internalWayBelow_sieves_bool :
    ∃ (u : (sievesInternalFrm (ULift.{u} Bool)).presheaf.obj (op (ULift.up.{u} true))),
      Order.WayBelow u u ∧
        ¬ InternalWayBelow (sievesInternalFrm (ULift.{u} Bool)) (ULift.up.{u} true) u u := by
  let L := sievesInternalFrm (ULift.{u} Bool)
  let topObj : ULift.{u} Bool := ULift.up true
  let botObj : ULift.{u} Bool := ULift.up false
  refine ⟨sievesBoolMiddle, ?_, ?_⟩
  · have hfin : Finite (Sieve topObj) := by
      refine Finite.of_equiv (Fin 3)
        { toFun := fun
            | 0 => ⊥
            | 1 => sievesBoolMiddle
            | 2 => ⊤
          invFun := fun S ↦ by
            classical
            exact if S = ⊥ then 0 else if S = sievesBoolMiddle then 1 else 2
          left_inv := by
            classical
            intro k
            fin_cases k
            · simp
            · change (if sievesBoolMiddle = ⊥ then (0 : Fin 3) else
                  if sievesBoolMiddle = sievesBoolMiddle then 1 else 2) = 1
              rw [ite_eq_right sievesBool_middle_ne_bot, ite_eq_left rfl]
            · change (if (⊤ : Sieve topObj) = ⊥ then (0 : Fin 3) else
                  if (⊤ : Sieve topObj) = sievesBoolMiddle then 1 else 2) = 2
              rw [ite_eq_right (sievesBool_top_not_eq_bot topObj),
                ite_eq_right sievesBool_top_ne_middle]
          right_inv := fun S ↦ by
            classical
            rcases sievesBool_true_trichotomy S with rfl | rfl | rfl
            · simp
            · dsimp only
              rw [ite_eq_right sievesBool_middle_ne_bot, ite_eq_left rfl]
            · dsimp only
              rw [ite_eq_right (sievesBool_top_not_eq_bot topObj),
                ite_eq_right sievesBool_top_ne_middle] }
    let _ : WellFoundedGT (Sieve topObj) := Finite.to_wellFoundedGT
    have hcpt : IsCompactElement sievesBoolMiddle :=
      IsCompactElement.of_wellFoundedGT (a := sievesBoolMiddle)
    change Order.WayBelow (sievesBoolMiddle : Sieve topObj) sievesBoolMiddle
    rw [Order.wayBelow_iff_sSup]
    intro S hne hdir hle
    exact (isCompactElement_iff_le_of_directed_sSup_le sievesBoolMiddle).mp hcpt S hne hdir hle
  · intro h
    let I : ZCarrier ((internalFrmForgetToBddDistLat (ULift.{u} Bool)).obj L ⋙ idlFrmFunctor ⋙
        forgetFrmToSupLat) topObj := twoStageFalseTopIdeal L
    have hsup_eq : sievesBoolMiddle ≤ ((internalIdealSup L).natTrans.app (op topObj)).hom I := by
      rw [internalIdealSup_app_apply]
      let Ib : Order.Ideal (Sieve botObj) := I.val sievesBoolBotToTopHom
      have hIbot : Ib = ⊤ := by
        change (if botObj = topObj then (⊥ : Order.Ideal (Sieve botObj)) else ⊤) = ⊤
        exact ite_eq_right (by decide : botObj ≠ topObj)
      have hsup_top : idealSup Ib = (⊤ : Sieve botObj) := by
        rw [hIbot]
        exact le_antisymm le_top (le_sSup (Set.mem_univ (⊤ : Sieve botObj)))
      have hle_bot : (sievesBoolMiddle : Sieve topObj) ≤
          L.sigma sievesBoolBotToTopHom (idealSup Ib : Sieve botObj) := by
        rw [hsup_top]
        exact sievesBool_sigma_top_bot_eq_top.ge
      exact hle_bot.trans (le_iSup_of_le botObj (le_iSup
        (fun f : botObj ⟶ topObj ↦ L.sigma f (idealSup (I.val f))) sievesBoolBotToTopHom))
    let Itop : Order.Ideal (Sieve topObj) := I.val (𝟙 topObj)
    let m : L.presheaf.obj (op topObj) := sievesBoolMiddle
    have hmem_le : ((internalIdealUnit L).app (op topObj)).hom m ≤ I := h I hsup_eq
    have hmem : (sievesBoolMiddle : Sieve topObj) ∈ Itop := by
      have hval := val_internalIdealUnit L topObj m (𝟙 topObj)
      have h1 : Order.Ideal.principal ((L.presheaf.map (𝟙 topObj).op).hom m) ≤ Itop :=
        hval ▸ hmem_le (𝟙 topObj)
      have hid_u : (L.presheaf.map (𝟙 topObj).op).hom m = m :=
        ConcreteCategory.congr_hom (C := Frm.{u}) (L.presheaf.map_id (op topObj)) m
      rw [hid_u] at h1
      exact Order.Ideal.principal_le_iff.mp h1
    have hbotI : Itop = ⊥ := by
      change (if topObj = topObj then (⊥ : Order.Ideal (Sieve topObj)) else ⊤) = ⊥
      exact ite_eq_left rfl
    rw [hbotI] at hmem
    exact sievesBool_middle_ne_bot (le_bot_iff.mp (Order.Ideal.mem_principal.mp hmem))

end SievesBoolCompactExample

section Example311

/-- Over `ULift.{u} Bool`, for any nontrivial frame `F` (in particular any
nontrivial compact frame), the constant internal frame `constFrmInternal (ULift.{u} Bool) (Frm.of
F)` is not internally compact, even though all its sections are isomorphic to `F`. -/
theorem not_isInternalCompactFrame_const_bool (F : Type u) [Order.Frame F] [Nontrivial F] :
    ¬ IsInternalCompactFrame (constFrmInternal (ULift.{u} Bool) (Frm.of F)) := by
  intro hL
  let L := constFrmInternal (ULift.{u} Bool) (Frm.of F)
  let topObj : ULift.{u} Bool := ULift.up true
  let botObj : ULift.{u} Bool := ULift.up false
  let I : ZCarrier ((internalFrmForgetToBddDistLat (ULift.{u} Bool)).obj L ⋙ idlFrmFunctor ⋙
      forgetFrmToSupLat) topObj := twoStageFalseTopIdeal L
  have hsup : ((internalIdealSup L).natTrans.app (op topObj)).hom I = ⊤ := by
    rw [internalIdealSup_app_apply]
    refine le_antisymm le_top ?_
    let Ib : Order.Ideal F := I.val sievesBoolBotToTopHom
    have hIbot : Ib = ⊤ := by
      change (if botObj = topObj then (⊥ : Order.Ideal F) else ⊤) = ⊤
      exact ite_eq_right (by decide : botObj ≠ topObj)
    have hsup_top : idealSup Ib = (⊤ : F) := by
      rw [hIbot]
      exact le_antisymm le_top (le_sSup (Set.mem_univ (⊤ : F)))
    have hle_bot : (⊤ : F) ≤ L.sigma sievesBoolBotToTopHom (idealSup Ib : F) := by
      rw [hsup_top]
      rfl
    exact hle_bot.trans (le_iSup_of_le botObj (le_iSup
      (fun f : botObj ⟶ topObj ↦ L.sigma f (idealSup (I.val f))) sievesBoolBotToTopHom))
  have htop := hL topObj I hsup
  have h1 := congrArg (fun z : ZCarrier _ topObj ↦ (z.val (𝟙 topObj) : Order.Ideal F)) htop
  have hI1 : (I.val (𝟙 topObj) : Order.Ideal F) = ⊥ := by
    change (if topObj = topObj then (⊥ : Order.Ideal F) else ⊤) = ⊥
    exact ite_eq_left rfl
  rw [hI1, ZCarrier.val_top] at h1
  have h01 : (⊥ : F) = ⊤ := by
    have hmem : (⊤ : F) ∈ (⊥ : Order.Ideal F) := h1.symm ▸ (Set.mem_univ (⊤ : F))
    exact (le_bot_iff.mp (Order.Ideal.mem_principal.mp hmem)).symm
  exact bot_ne_top h01

/-- Over `ULift.{u} Bool`, there exists an internal frame whose
sections are all compact (`constFrmInternal (ULift.{u} Bool) (Frm.of (ULift.{u} Bool))`), yet
which is not internally compact. -/
theorem exists_all_sections_compactFrame_not_isInternalCompactFrame :
    ∃ L : InternalFrm (ULift.{u} Bool),
      (∀ a : ULift.{u} Bool, IsCompactFrame (L.presheaf.obj (op a))) ∧
        ¬ IsInternalCompactFrame L := by
  refine ⟨constFrmInternal (ULift.{u} Bool) (Frm.of (ULift.{u} Bool)), fun _ ↦ ?_,
    not_isInternalCompactFrame_const_bool (ULift.{u} Bool)⟩
  let _ : WellFoundedGT (ULift.{u} Bool) := Finite.to_wellFoundedGT
  exact IsCompactElement.of_wellFoundedGT (a := (⊤ : ULift.{u} Bool))

end Example311

end Papers.arxiv_2606_21273
