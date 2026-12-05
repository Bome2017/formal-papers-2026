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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2607_01110.AlgebraicCharacterizations

/-!
# Structural Refinements, Universe Lifting, U-Dom Frames, and Indexed Languages

This module defines the structural frame refinements and auxiliary modal-temporal syntax studied in
Section 3.1, Section 4, and Appendix A.2 of Alfredo Burrieza, *"Definability of Functional
Properties in the Basic Modal-Temporal Language over Ordered Frames"* (`arXiv:2607.01110v1`):

- **Universe lifting (`FunctionalFrame.ulift`)**: universe-polymorphic lifting of functional frames
  preserving order types, functional properties, frame validity, minimality, and uniform domains,
  allowing finite counterexamples in `Type 0` to witness undefinability in `BundledFrame.{u}` at
  every universe level `u`.
- **Purely temporal frames (`FunctionalFrame.IsPurelyTemporal`)**: functional frames with empty
  accessibility family $\mathcal{F} = \varnothing$ (Section 3.1).
- **Minimal functional frames (`FunctionalFrame.IsMinimal`, `minimalOrderFrameClass`)**: Definition
  4.1 ($|W| \le 2$ and $|\mathcal{F}| \le 1$, class $\mathsf{O}^2$) and Corollary 4.2
  (`\label{cor:singleton-Fw}`, single-function image-modal correspondence).
- **Uniform-domain frames (`FunctionalFrame.IsUDom`, `udomOrderFrameClass`)**: Section 4.3.2
  frames where all functions in $\mathcal{F}_w$ share a common domain $\mathrm{Dom}_U(\mathcal{F}_w)
  = \mathrm{Dom}(\mathcal{F}_w)$, together with the inclusion $\mathsf{O}^2 \subseteq
  \mathbb{K}^{\mathsf{O}}_{\mathrm{U\text{-}Dom}}$.
- **Indexed modal-temporal language $L^{\mathfrak{I}}$ and minimal projections**: Appendix A.2
  syntax (`IndexedFormula`), translation $A \mapsto A(i)$ (`Formula.toIndexed`), modal depth
  (`Formula.modalDepth`), indexed frames and models (`BundledIndexedFrame`, `IndexedModel`), and
  Definition A.2.1 (`BundledIndexedFrame.minimalProj`).

## Main declarations

- `Papers.arxiv_2607_01110.FunctionalFrame.ulift`,
  `Papers.arxiv_2607_01110.Formula.validInFrame_ulift_iff`,
  `Papers.arxiv_2607_01110.not_isDefinableIn_of_witness_zero`
- `Papers.arxiv_2607_01110.FunctionalFrame.IsPurelyTemporal`
- `Papers.arxiv_2607_01110.FunctionalFrame.HasAtMostTwoFlows`,
  `Papers.arxiv_2607_01110.FunctionalFrame.HasAtMostOneFunc`,
  `Papers.arxiv_2607_01110.FunctionalFrame.IsMinimal`,
  `Papers.arxiv_2607_01110.minimalOrderFrameClass`
- `Papers.arxiv_2607_01110.FunctionalFrame.toCoord_image_subset_truthSet_box_iff_of_unique`,
  `Papers.arxiv_2607_01110.FunctionalFrame.setStrictSucc_singleFuncImage_subset_truthSet_iff`,
  `Papers.arxiv_2607_01110.FunctionalFrame.setWeakSucc_singleFuncImage_subset_truthSet_iff`
- `Papers.arxiv_2607_01110.FunctionalFrame.IsUDom`,
  `Papers.arxiv_2607_01110.udomOrderFrameClass`
- `Papers.arxiv_2607_01110.IndexedFormula`,
  `Papers.arxiv_2607_01110.BundledIndexedFrame`,
  `Papers.arxiv_2607_01110.BundledIndexedFrame.minimalProj`

## Source correspondence

- `Functional_definibilidad_ordered_frames.tex`:
  - Section 3.1 (`FunctionalFrame.IsPurelyTemporal`)
  - Section 4.1 Definition 4.1 (`FunctionalFrame.IsMinimal`, `minimalOrderFrameClass`) and
    `\label{cor:singleton-Fw}` (Corollary 4.2)
  - Section 4.3.2 (`FunctionalFrame.IsUDom`, `udomOrderFrameClass`)
  - Appendix A.2 `\label{comparacion}`, Definition A.2.1 (`IndexedFormula`, `BundledIndexedFrame`,
    `BundledIndexedFrame.minimalProj`)

## Formalization Notes

None in the definitions and corollaries formalized in this file.
-/

public section

namespace Papers.arxiv_2607_01110

open Set

universe u

/-! ### Universe Lifting of Functional Frames -/

namespace FunctionalFrame

/-- Universe lift of a `Type 0` functional frame $\Sigma$ over `W : Type` to `ULift.{u} W : Type u`
with fibers `ULift.{u} (F.T w.down)`. -/
@[expose] def ulift {W : Type} (F : FunctionalFrame W) : FunctionalFrame (ULift.{u} W) where
  nonempty_W := F.nonempty_W.map ULift.up
  T w := ULift.{u} (F.T w.down)
  nonempty_T w := (F.nonempty_T w.down).map ULift.up
  R w t₁ t₂ := F.R w.down t₁.down t₂.down
  func w w' t := (F.func w.down w'.down t.down).map ULift.up

section UliftAPI

variable {W : Type} (F : FunctionalFrame W)

/-- Canonical coordinate equivalence between `(FunctionalFrame.ulift.{u} F).Coord` and `F.Coord`. -/
def uliftCoordEquiv : (FunctionalFrame.ulift.{u} F).Coord ≃ F.Coord where
  toFun c := ⟨c.1.down, c.2.down⟩
  invFun c := ⟨ULift.up c.1, ULift.up c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma uliftCoordEquiv_mk {w : W} {t : F.T w} :
    uliftCoordEquiv.{u} F ⟨ULift.up w, ULift.up t⟩ = ⟨w, t⟩ := by rfl

@[simp]
lemma ulift_R_iff {w : W} {t₁ t₂ : F.T w} :
    (FunctionalFrame.ulift.{u} F).R (ULift.up w) (ULift.up t₁) (ULift.up t₂) ↔ F.R w t₁ t₂ :=
  Iff.rfl

@[simp]
lemma mem_ulift_func_iff {w w' : W} {t : F.T w} {b : F.T w'} :
    ULift.up b ∈ (FunctionalFrame.ulift.{u} F).func (ULift.up w) (ULift.up w') (ULift.up t) ↔
      b ∈ F.func w w' t := by
  change ULift.up b ∈ Part.map ULift.up (F.func w w' t) ↔ b ∈ F.func w w' t
  rw [Part.mem_map_iff]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ULift.up.inj h ▸ ha, fun hb ↦ ⟨b, hb, rfl⟩⟩

@[simp]
lemma ulift_hasFunc_iff {w w' : ULift.{u} W} :
    (FunctionalFrame.ulift.{u} F).hasFunc w w' ↔ F.hasFunc w.down w'.down :=
  ⟨fun ⟨⟨t⟩, ht⟩ ↦ ⟨t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨ULift.up t, ht⟩⟩

private lemma isPreorderRel_ulift_iff {w : W} :
    IsPreorderRel ((FunctionalFrame.ulift.{u} F).R (ULift.up w)) ↔ IsPreorderRel (F.R w) :=
  ⟨fun ⟨hr, ht⟩ ↦ ⟨fun x ↦ hr (ULift.up x), fun x y z ↦ ht (ULift.up x) (ULift.up y) (ULift.up z)⟩,
   fun ⟨hr, ht⟩ ↦ ⟨fun ⟨x⟩ ↦ hr x, fun ⟨x⟩ ⟨y⟩ ⟨z⟩ ↦ ht x y z⟩⟩

private lemma isStrictPreorderRel_ulift_iff {w : W} :
    IsStrictPreorderRel ((FunctionalFrame.ulift.{u} F).R (ULift.up w)) ↔
      IsStrictPreorderRel (F.R w) :=
  ⟨fun ⟨hr, ht⟩ ↦ ⟨fun x ↦ hr (ULift.up x), fun x y z ↦ ht (ULift.up x) (ULift.up y) (ULift.up z)⟩,
   fun ⟨hr, ht⟩ ↦ ⟨fun ⟨x⟩ ↦ hr x, fun ⟨x⟩ ⟨y⟩ ⟨z⟩ ↦ ht x y z⟩⟩

@[simp]
lemma ulift_isOfOrderType_iff {O : OrderType} :
    (FunctionalFrame.ulift.{u} F).IsOfOrderType O ↔ F.IsOfOrderType O := by
  rw [isOfOrderType_iff, isOfOrderType_iff, ULift.forall]
  refine forall_congr' fun w ↦ ?_
  cases O
  · exact isPreorderRel_ulift_iff F
  · exact isStrictPreorderRel_ulift_iff F
  · refine and_congr (isPreorderRel_ulift_iff F) ?_
    exact ⟨fun ha x y hxy hyx ↦ ULift.up.inj (ha (ULift.up x) (ULift.up y) hxy hyx),
      fun ha ⟨x⟩ ⟨y⟩ hxy hyx ↦ congrArg ULift.up (ha x y hxy hyx)⟩
  · refine and_congr ?_ ?_
    · refine and_congr (isPreorderRel_ulift_iff F) ?_
      exact ⟨fun ha x y hxy hyx ↦ ULift.up.inj (ha (ULift.up x) (ULift.up y) hxy hyx),
        fun ha ⟨x⟩ ⟨y⟩ hxy hyx ↦ congrArg ULift.up (ha x y hxy hyx)⟩
    · exact ⟨fun ht x y ↦ ht (ULift.up x) (ULift.up y), fun ht ⟨x⟩ ⟨y⟩ ↦ ht x y⟩
  · refine and_congr (isStrictPreorderRel_ulift_iff F) ?_
    constructor
    · intro ht x y
      rcases ht (ULift.up x) (ULift.up y) with hxy | hEq | hyx
      · exact Or.inl hxy
      · exact Or.inr (Or.inl (ULift.up.inj hEq))
      · exact Or.inr (Or.inr hyx)
    · rintro ht ⟨x⟩ ⟨y⟩
      rcases ht x y with hxy | rfl | hyx
      · exact Or.inl hxy
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hyx)

@[simp]
lemma ulift_satisfiesFuncProp_iff {P : FuncProp} :
    (FunctionalFrame.ulift.{u} F).SatisfiesFuncProp P ↔ F.SatisfiesFuncProp P := by
  rw [satisfiesFuncProp_iff, satisfiesFuncProp_iff, ULift.forall]
  refine forall_congr' fun w ↦ ?_
  rw [ULift.forall]
  refine forall_congr' fun w' ↦ ?_
  rw [ulift_hasFunc_iff]
  refine imp_congr_right fun _ ↦ ?_
  cases P
  · rw [FuncProp.holds_totality, FuncProp.holds_totality,
      isTotalPFun_iff_forall, isTotalPFun_iff_forall]
    exact ⟨fun h a ↦ h (ULift.up a), fun h ⟨a⟩ ↦ h a⟩
  · rw [FuncProp.holds_nonTotality, FuncProp.holds_nonTotality,
      isNonTotalPFun_iff_not_isTotalPFun, isNonTotalPFun_iff_not_isTotalPFun,
      isTotalPFun_iff_forall, isTotalPFun_iff_forall]
    exact not_congr ⟨fun h a ↦ h (ULift.up a), fun h ⟨a⟩ ↦ h a⟩
  · rw [FuncProp.holds_injectivity, FuncProp.holds_injectivity,
      isInjectivePFun_iff, isInjectivePFun_iff]
    constructor
    · intro h a₁ a₂ b hb₁ hb₂
      exact ULift.up.inj (h (mem_ulift_func_iff F |>.mpr hb₁) (mem_ulift_func_iff F |>.mpr hb₂))
    · rintro h ⟨a₁⟩ ⟨a₂⟩ ⟨b⟩ hb₁ hb₂
      exact congrArg ULift.up
        (h (mem_ulift_func_iff F |>.mp hb₁) (mem_ulift_func_iff F |>.mp hb₂))
  · rw [FuncProp.holds_surjectivity, FuncProp.holds_surjectivity,
      isSurjectivePFun_iff_forall, isSurjectivePFun_iff_forall]
    constructor
    · intro h b
      rcases h (ULift.up b) with ⟨⟨a⟩, hb⟩
      exact ⟨a, (mem_ulift_func_iff F).mp hb⟩
    · rintro h ⟨b⟩
      rcases h b with ⟨a, hb⟩
      exact ⟨ULift.up a, (mem_ulift_func_iff F).mpr hb⟩
  · rw [FuncProp.holds_monotonicity, FuncProp.holds_monotonicity,
      isIncreasingPFun_iff, isIncreasingPFun_iff]
    constructor
    · intro h a₁ a₂ b₁ b₂ hb₁ hb₂ ha₂
      have hres := h (mem_ulift_func_iff F |>.mpr hb₁) (mem_ulift_func_iff F |>.mpr hb₂)
        ⟨ha₂.1, fun hEq ↦ ha₂.2 (ULift.up.inj hEq)⟩
      rcases (mem_weakSucc _).mp hres with hR | hEq
      · exact (mem_weakSucc _).mpr (Or.inl hR)
      · exact (mem_weakSucc _).mpr (Or.inr (ULift.up.inj hEq))
    · rintro h ⟨a₁⟩ ⟨a₂⟩ ⟨b₁⟩ ⟨b₂⟩ hb₁ hb₂ ha₂
      have hres := h (mem_ulift_func_iff F |>.mp hb₁) (mem_ulift_func_iff F |>.mp hb₂)
        ⟨ha₂.1, fun hEq ↦ ha₂.2 (congrArg ULift.up hEq)⟩
      rcases (mem_weakSucc _).mp hres with hR | hEq
      · exact (mem_weakSucc _).mpr (Or.inl hR)
      · exact (mem_weakSucc _).mpr (Or.inr (congrArg ULift.up hEq))
  · rw [FuncProp.holds_strictMonotonicity, FuncProp.holds_strictMonotonicity,
      isStrictlyIncreasingPFun_iff, isStrictlyIncreasingPFun_iff]
    constructor
    · intro h a₁ a₂ b₁ b₂ hb₁ hb₂ ha₂
      have hres := h (mem_ulift_func_iff F |>.mpr hb₁) (mem_ulift_func_iff F |>.mpr hb₂)
        ⟨ha₂.1, fun hEq ↦ ha₂.2 (ULift.up.inj hEq)⟩
      exact ⟨hres.1, fun hEq ↦ hres.2 (congrArg ULift.up hEq)⟩
    · rintro h ⟨a₁⟩ ⟨a₂⟩ ⟨b₁⟩ ⟨b₂⟩ hb₁ hb₂ ha₂
      have hres := h (mem_ulift_func_iff F |>.mp hb₁) (mem_ulift_func_iff F |>.mp hb₂)
        ⟨ha₂.1, fun hEq ↦ ha₂.2 (congrArg ULift.up hEq)⟩
      exact ⟨hres.1, fun hEq ↦ hres.2 (ULift.up.inj hEq)⟩
  · rw [FuncProp.holds_antitonicity, FuncProp.holds_antitonicity,
      isDecreasingPFun_iff, isDecreasingPFun_iff]
    constructor
    · intro h a₁ a₂ b₁ b₂ hb₁ hb₂ ha₂
      have hres := h (mem_ulift_func_iff F |>.mpr hb₁) (mem_ulift_func_iff F |>.mpr hb₂)
        ⟨ha₂.1, fun hEq ↦ ha₂.2 (ULift.up.inj hEq)⟩
      rcases (mem_weakPred _).mp hres with hR | hEq
      · exact (mem_weakPred _).mpr (Or.inl hR)
      · exact (mem_weakPred _).mpr (Or.inr (ULift.up.inj hEq))
    · rintro h ⟨a₁⟩ ⟨a₂⟩ ⟨b₁⟩ ⟨b₂⟩ hb₁ hb₂ ha₂
      have hres := h (mem_ulift_func_iff F |>.mp hb₁) (mem_ulift_func_iff F |>.mp hb₂)
        ⟨ha₂.1, fun hEq ↦ ha₂.2 (congrArg ULift.up hEq)⟩
      rcases (mem_weakPred _).mp hres with hR | hEq
      · exact (mem_weakPred _).mpr (Or.inl hR)
      · exact (mem_weakPred _).mpr (Or.inr (congrArg ULift.up hEq))
  · rw [FuncProp.holds_strictAntitonicity, FuncProp.holds_strictAntitonicity,
      isStrictlyDecreasingPFun_iff, isStrictlyDecreasingPFun_iff]
    constructor
    · intro h a₁ a₂ b₁ b₂ hb₁ hb₂ ha₂
      have hres := h (mem_ulift_func_iff F |>.mpr hb₁) (mem_ulift_func_iff F |>.mpr hb₂)
        ⟨ha₂.1, fun hEq ↦ ha₂.2 (ULift.up.inj hEq)⟩
      exact ⟨hres.1, fun hEq ↦ hres.2 (congrArg ULift.up hEq)⟩
    · rintro h ⟨a₁⟩ ⟨a₂⟩ ⟨b₁⟩ ⟨b₂⟩ hb₁ hb₂ ha₂
      have hres := h (mem_ulift_func_iff F |>.mp hb₁) (mem_ulift_func_iff F |>.mp hb₂)
        ⟨ha₂.1, fun hEq ↦ ha₂.2 (congrArg ULift.up hEq)⟩
      exact ⟨hres.1, fun hEq ↦ hres.2 (ULift.up.inj hEq)⟩
  · rw [FuncProp.holds_constancy, FuncProp.holds_constancy, isConstantPFun_iff, isConstantPFun_iff]
    constructor
    · intro h a₁ a₂ b₁ b₂ hb₁ hb₂
      exact ULift.up.inj (h (mem_ulift_func_iff F |>.mpr hb₁) (mem_ulift_func_iff F |>.mpr hb₂))
    · rintro h ⟨a₁⟩ ⟨a₂⟩ ⟨b₁⟩ ⟨b₂⟩ hb₁ hb₂
      exact congrArg ULift.up
        (h (mem_ulift_func_iff F |>.mp hb₁) (mem_ulift_func_iff F |>.mp hb₂))

private lemma truthSet_ulift_mem_iff {V : Type*} (sem : TemporalSem)
    (M : FunctionalModel F V) (A : Formula V) (c : (FunctionalFrame.ulift.{u} F).Coord) :
    c ∈ A.truthSet sem ⟨fun p ↦ (uliftCoordEquiv.{u} F) ⁻¹' M.val p⟩ ↔
      uliftCoordEquiv.{u} F c ∈ A.truthSet sem M := by
  induction A generalizing c with
  | bot => simp
  | var p => rfl
  | imp A B ihA ihB =>
      simp only [Formula.mem_truthSet_imp, ihA, ihB]
  | box A ih =>
      rcases c with ⟨w, t⟩
      have hc : uliftCoordEquiv.{u} F ⟨w, t⟩ = ⟨w.down, t.down⟩ := rfl
      rw [hc, Formula.mem_truthSet_box, Formula.mem_truthSet_box]
      constructor
      · intro h ⟨w', u⟩ hu
        have hu' : (⟨ULift.up w', ULift.up u⟩ : (FunctionalFrame.ulift.{u} F).Coord) ∈
            (FunctionalFrame.ulift.{u} F).fwImage w {t} := by
          rcases w with ⟨w⟩; rcases t with ⟨t⟩
          exact (mem_fwImage_singleton _).mpr
            ((mem_ulift_func_iff F).mpr ((mem_fwImage_singleton F).mp hu))
        exact (ih ⟨ULift.up w', ULift.up u⟩).mp (h hu')
      · rintro h ⟨⟨w'⟩, ⟨u⟩⟩ hu
        have hu' : (⟨w', u⟩ : F.Coord) ∈ F.fwImage w.down {t.down} := by
          rcases w with ⟨w⟩; rcases t with ⟨t⟩
          exact (mem_fwImage_singleton F).mpr
            ((mem_ulift_func_iff F).mp ((mem_fwImage_singleton _).mp hu))
        exact (ih ⟨ULift.up w', ULift.up u⟩).mpr (h hu')
  | G A ih =>
      rcases c with ⟨w, t⟩
      have hc : uliftCoordEquiv.{u} F ⟨w, t⟩ = ⟨w.down, t.down⟩ := rfl
      cases sem
      · rw [hc, Formula.mem_truthSet_G_standard, Formula.mem_truthSet_G_standard]
        rcases w with ⟨w⟩; rcases t with ⟨t⟩
        exact ⟨fun h s hR ↦ (ih ⟨ULift.up w, ULift.up s⟩).mp (h (ULift.up s) hR),
          fun h ⟨s⟩ hR ↦ (ih ⟨ULift.up w, ULift.up s⟩).mpr (h s hR)⟩
      · rw [hc, Formula.mem_truthSet_G_strict, Formula.mem_truthSet_G_strict]
        rcases w with ⟨w⟩; rcases t with ⟨t⟩
        constructor
        · intro h s hs
          exact (ih ⟨ULift.up w, ULift.up s⟩).mp
            (h (ULift.up s) ⟨hs.1, fun hEq ↦ hs.2 (ULift.up.inj hEq)⟩)
        · rintro h ⟨s⟩ hs
          exact (ih ⟨ULift.up w, ULift.up s⟩).mpr
            (h s ⟨hs.1, fun hEq ↦ hs.2 (congrArg ULift.up hEq)⟩)
  | H A ih =>
      rcases c with ⟨w, t⟩
      have hc : uliftCoordEquiv.{u} F ⟨w, t⟩ = ⟨w.down, t.down⟩ := rfl
      cases sem
      · rw [hc, Formula.mem_truthSet_H_standard, Formula.mem_truthSet_H_standard]
        rcases w with ⟨w⟩; rcases t with ⟨t⟩
        exact ⟨fun h s hR ↦ (ih ⟨ULift.up w, ULift.up s⟩).mp (h (ULift.up s) hR),
          fun h ⟨s⟩ hR ↦ (ih ⟨ULift.up w, ULift.up s⟩).mpr (h s hR)⟩
      · rw [hc, Formula.mem_truthSet_H_strict, Formula.mem_truthSet_H_strict]
        rcases w with ⟨w⟩; rcases t with ⟨t⟩
        constructor
        · intro h s hs
          exact (ih ⟨ULift.up w, ULift.up s⟩).mp
            (h (ULift.up s) ⟨hs.1, fun hEq ↦ hs.2 (ULift.up.inj hEq)⟩)
        · rintro h ⟨s⟩ hs
          exact (ih ⟨ULift.up w, ULift.up s⟩).mpr
            (h s ⟨hs.1, fun hEq ↦ hs.2 (congrArg ULift.up hEq)⟩)

end UliftAPI

end FunctionalFrame

/-- Frame validity is invariant under universe lifting `FunctionalFrame.ulift`. -/
@[simp]
theorem Formula.validInFrame_ulift_iff {W : Type} {V : Type*} {F : FunctionalFrame W}
    {sem : TemporalSem} {A : Formula V} :
    A.ValidInFrame sem (FunctionalFrame.ulift.{u} F) ↔ A.ValidInFrame sem F := by
  rw [Formula.validInFrame_iff, Formula.validInFrame_iff]
  constructor
  · intro h M c
    exact (FunctionalFrame.truthSet_ulift_mem_iff.{u} F sem M A
      ((FunctionalFrame.uliftCoordEquiv.{u} F).symm c)).mp
      (h ⟨fun p ↦ (FunctionalFrame.uliftCoordEquiv.{u} F) ⁻¹' M.val p⟩
        ((FunctionalFrame.uliftCoordEquiv.{u} F).symm c))
  · intro h M' c
    let M : FunctionalModel F V :=
      ⟨fun p ↦ (FunctionalFrame.uliftCoordEquiv.{u} F).symm ⁻¹' M'.val p⟩
    have hEq : (⟨fun p ↦ (FunctionalFrame.uliftCoordEquiv.{u} F) ⁻¹' M.val p⟩ :
        FunctionalModel (FunctionalFrame.ulift.{u} F) V) = M' := rfl
    rw [← hEq]
    exact (FunctionalFrame.truthSet_ulift_mem_iff.{u} F sem M A c).mpr
      (h M (FunctionalFrame.uliftCoordEquiv.{u} F c))

/-- Universe-polymorphic witness criterion for undefinability: a pair of `Type 0` frames
`F₁, F₂` whose universe lifts belong to `K₂`, where `F₁` satisfies `P`, `F₂` fails `P`, and every
formula valid in `F₁` is valid in `F₂`, witnesses `¬ IsDefinableIn sem V P K₂`. -/
theorem not_isDefinableIn_of_witness_zero {V : Type*} {sem : TemporalSem} {P : FuncProp}
    {K₂ : Set BundledFrame.{u}} {W₁ W₂ : Type}
    (F₁ : FunctionalFrame W₁) (F₂ : FunctionalFrame W₂)
    (hS₁ : (⟨ULift.{u} W₁, FunctionalFrame.ulift.{u} F₁⟩ : BundledFrame.{u}) ∈ K₂)
    (hS₂ : (⟨ULift.{u} W₂, FunctionalFrame.ulift.{u} F₂⟩ : BundledFrame.{u}) ∈ K₂)
    (hP₁ : F₁.SatisfiesFuncProp P) (hP₂ : ¬ F₂.SatisfiesFuncProp P)
    (hval : ∀ A : Formula V, A.ValidInFrame sem F₁ → A.ValidInFrame sem F₂) :
    ¬ IsDefinableIn sem V P K₂ := by
  refine not_isDefinableIn_of_witness
    ⟨ULift.{u} W₁, FunctionalFrame.ulift.{u} F₁⟩
    ⟨ULift.{u} W₂, FunctionalFrame.ulift.{u} F₂⟩
    hS₁ hS₂ ?_ ?_ ?_
  · exact (FunctionalFrame.ulift_satisfiesFuncProp_iff.{u} F₁).mpr hP₁
  · exact mt (FunctionalFrame.ulift_satisfiesFuncProp_iff.{u} F₂).mp hP₂
  · intro A hA
    exact (Formula.validInFrame_ulift_iff.{u}).mpr
      (hval A ((Formula.validInFrame_ulift_iff.{u}).mp hA))

/-! ### Purely Temporal Frames, Minimal Frames, and Corollary 4.2 -/

namespace FunctionalFrame

/-- The set of ordered pairs $(w, w') \in W \times W$ for which $f_{ww'} \in \mathcal{F}$ is
present in $\Sigma$. -/
def activeFuncs {W : Type u} (F : FunctionalFrame W) : Set (W × W) := {p | F.hasFunc p.1 p.2}

@[simp]
lemma mem_activeFuncs {W : Type u} {F : FunctionalFrame W} {p : W × W} :
    p ∈ F.activeFuncs ↔ F.hasFunc p.1 p.2 := Iff.rfl

/-- A functional frame $\Sigma$ is *purely temporal* if $\mathcal{F} = \varnothing$ (no
accessibility functions are present). -/
def IsPurelyTemporal {W : Type u} (F : FunctionalFrame W) : Prop := ∀ w w' : W, ¬ F.hasFunc w w'

lemma isPurelyTemporal_iff {W : Type u} {F : FunctionalFrame W} :
    F.IsPurelyTemporal ↔ ∀ w w' : W, ¬ F.hasFunc w w' := Iff.rfl

lemma fwImage_eq_empty_of_isPurelyTemporal {W : Type u} {F : FunctionalFrame W}
    (h : F.IsPurelyTemporal) (w : W) (X : Set (F.T w)) :
    F.fwImage w X = ∅ := by
  ext ⟨w', u⟩
  simp only [mem_fwImage, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro t _ hu
  exact h w w' ⟨t, hu.1⟩

/-- Condition $|W| \le 2$ on the label set of a functional frame $\Sigma$. -/
def HasAtMostTwoFlows {W : Type u} (_ : FunctionalFrame W) : Prop := (univ : Set W).encard ≤ 2

/-- Condition $|\mathcal{F}| \le 1$ on the accessibility function family of $\Sigma$. -/
def HasAtMostOneFunc {W : Type u} (F : FunctionalFrame W) : Prop := F.activeFuncs.encard ≤ 1

/-- A functional frame $\Sigma = (W, \mathcal{T}, \mathcal{F})$ is *minimal* if $|W| \le 2$ and
$|\mathcal{F}| \le 1$. -/
def IsMinimal {W : Type u} (F : FunctionalFrame W) : Prop :=
  F.HasAtMostTwoFlows ∧ F.HasAtMostOneFunc

section MinimalAndUDomAPI

variable {W : Type u} (F : FunctionalFrame W)

lemma isMinimal_iff : F.IsMinimal ↔ F.HasAtMostTwoFlows ∧ F.HasAtMostOneFunc := Iff.rfl

/-- Pigeonhole characterisation of $|W| \le 2$: among any three flow labels, at least two are
equal. -/
theorem hasAtMostTwoFlows_iff_forall₃ :
    F.HasAtMostTwoFlows ↔ ∀ w₁ w₂ w₃ : W, w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃ := by
  unfold HasAtMostTwoFlows
  constructor
  · intro hle w₁ w₂ w₃
    by_contra! hne
    rcases hne with ⟨h₁₂, h₁₃, h₂₃⟩
    have hcard : ({w₁, w₂, w₃} : Set W).encard = 3 :=
      Set.encard_eq_three.mpr ⟨w₁, w₂, w₃, h₁₂, h₁₃, h₂₃, rfl⟩
    have hsub : ({w₁, w₂, w₃} : Set W).encard ≤ (univ : Set W).encard :=
      Set.encard_le_encard (subset_univ _)
    rw [hcard] at hsub
    exact absurd (hsub.trans hle) (by decide)
  · intro h
    obtain ⟨w₁⟩ := F.nonempty_W
    by_cases hsub : ∀ w : W, w = w₁
    · have huniv : (univ : Set W) = {w₁} := by
        ext w; simp [hsub w]
      rw [huniv, Set.encard_singleton]
      decide
    · push Not at hsub
      rcases hsub with ⟨w₂, hw₂⟩
      have huniv : (univ : Set W) = {w₁, w₂} := by
        ext w
        simp only [mem_univ, mem_insert_iff, mem_singleton_iff, true_iff]
        rcases h w w₁ w₂ with rfl | rfl | hw₁₂
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hw₂ hw₁₂.symm)
      rw [huniv, Set.encard_pair hw₂.symm]

/-- Subsingleton characterisation of $|\mathcal{F}| \le 1$: at most one ordered pair $(w, w')$
carries an active accessibility function. -/
theorem hasAtMostOneFunc_iff :
    F.HasAtMostOneFunc ↔
      ∀ ⦃w₁ w₁' w₂ w₂' : W⦄, F.hasFunc w₁ w₁' → F.hasFunc w₂ w₂' → w₁ = w₂ ∧ w₁' = w₂' := by
  unfold HasAtMostOneFunc
  rw [Set.encard_le_one_iff]
  simp [Prod.forall, Prod.mk.injEq]

@[simp]
lemma reflClosure_hasFunc_iff {w w' : W} :
    F.reflClosure.hasFunc w w' ↔ F.hasFunc w w' := Iff.rfl

@[simp]
lemma reflClosure_isMinimal_iff : F.reflClosure.IsMinimal ↔ F.IsMinimal := Iff.rfl

/-! #### Corollary 4.2: Single-Function Image-Modal Correspondence -/

/-- When $f_{ww'}$ is the only possible accessibility function out of $w$, the aggregate image
$\mathcal{F}_w(X)$ coincides with the single-function image $f_{ww'}(X)$ inside
$\mathrm{Coord}_\Sigma$. -/
theorem fwImage_eq_singleFuncImage_of_unique {w w' : W}
    (huniq : ∀ v : W, v ≠ w' → ¬ F.hasFunc w v) (X : Set (F.T w)) :
    F.fwImage w X = F.singleFuncImage w w' X := by
  rw [F.fwImage_eq_iUnion_singleFuncImage w X]
  apply subset_antisymm
  · refine iUnion_subset fun v ↦ ?_
    by_cases hv : v = w'
    · subst hv; exact Subset.rfl
    · rintro _ ⟨u, ⟨t, _, htu⟩, rfl⟩
      exact False.elim (huniq v hv ⟨t, htu.1⟩)
  · exact subset_iUnion (F.singleFuncImage w · X) w'

/-- Single-function box correspondence: when $\mathcal{F}_w \subseteq \{f_{ww'}\}$,
$X \subseteq h(\square A) \iff f_{ww'}(X) \subseteq h(A)$. -/
theorem toCoord_image_subset_truthSet_box_iff_of_unique {V : Type*}
    {sem : TemporalSem} {M : FunctionalModel F V} {A : Formula V} {w w' : W}
    (huniq : ∀ v : W, v ≠ w' → ¬ F.hasFunc w v) (X : Set (F.T w)) :
    F.toCoord w '' X ⊆ A.box.truthSet sem M ↔
      F.singleFuncImage w w' X ⊆ A.truthSet sem M := by
  rw [F.toCoord_image_subset_truthSet_box_iff w X, F.fwImage_eq_singleFuncImage_of_unique huniq X]

/-- Single-function strict future correspondence:
$f_{ww'}(X)\!\uparrow^\ast \subseteq h(A) \iff f_{ww'}(X) \subseteq h(G^\ast A)$. -/
theorem setStrictSucc_singleFuncImage_subset_truthSet_strict_iff {V : Type*}
    {M : FunctionalModel F V} {A : Formula V} {w w' : W} (X : Set (F.T w)) :
    F.toCoord w' '' setStrictSucc (F.R w') ((F.func w w').image X) ⊆ A.truthSet .strict M ↔
      F.singleFuncImage w w' X ⊆ A.G.truthSet .strict M := by
  rw [F.singleFuncImage_def, image_subset_iff, image_subset_iff]
  constructor
  · intro h u hu
    change (⟨w', u⟩ : F.Coord) ∈ A.G.truthSet .strict M
    rw [Formula.mem_truthSet_G_strict]
    intro s hs
    exact h ((mem_setStrictSucc (F.R w')).mpr ⟨u, hu, hs⟩)
  · intro h s hs
    rcases (mem_setStrictSucc (F.R w')).mp hs with ⟨u, hu, hsu⟩
    have hu' : (⟨w', u⟩ : F.Coord) ∈ A.G.truthSet .strict M := h hu
    exact (Formula.mem_truthSet_G_strict.mp hu') s hsu

/-- Single-function strict past correspondence:
$f_{ww'}(X)\!\downarrow^\ast \subseteq h(A) \iff f_{ww'}(X) \subseteq h(H^\ast A)$. -/
theorem setStrictPred_singleFuncImage_subset_truthSet_strict_iff {V : Type*}
    {M : FunctionalModel F V} {A : Formula V} {w w' : W} (X : Set (F.T w)) :
    F.toCoord w' '' setStrictPred (F.R w') ((F.func w w').image X) ⊆ A.truthSet .strict M ↔
      F.singleFuncImage w w' X ⊆ A.H.truthSet .strict M := by
  rw [F.singleFuncImage_def, image_subset_iff, image_subset_iff]
  constructor
  · intro h u hu
    change (⟨w', u⟩ : F.Coord) ∈ A.H.truthSet .strict M
    rw [Formula.mem_truthSet_H_strict]
    intro s hs
    exact h ((mem_setStrictPred (F.R w')).mpr ⟨u, hu, hs⟩)
  · intro h s hs
    rcases (mem_setStrictPred (F.R w')).mp hs with ⟨u, hu, hsu⟩
    have hu' : (⟨w', u⟩ : F.Coord) ∈ A.H.truthSet .strict M := h hu
    exact (Formula.mem_truthSet_H_strict.mp hu') s hsu

/-- Single-function future correspondence on irreflexive frames ($\mathsf{sPRE}, \mathsf{sLO}$)
for either temporal interpretation `sem`. -/
theorem setStrictSucc_singleFuncImage_subset_truthSet_iff {V : Type*}
    (hirrefl : ∀ (w : W) (t : F.T w), ¬ F.R w t t)
    {sem : TemporalSem} {M : FunctionalModel F V} {A : Formula V} {w w' : W}
    (X : Set (F.T w)) :
    F.toCoord w' '' setStrictSucc (F.R w') ((F.func w w').image X) ⊆ A.truthSet sem M ↔
      F.singleFuncImage w w' X ⊆ A.G.truthSet sem M := by
  cases sem
  · rw [Formula.truthSet_standard_eq_strict_of_irrefl hirrefl M A,
      Formula.truthSet_standard_eq_strict_of_irrefl hirrefl M A.G]
    exact F.setStrictSucc_singleFuncImage_subset_truthSet_strict_iff X
  · exact F.setStrictSucc_singleFuncImage_subset_truthSet_strict_iff X

/-- Single-function past correspondence on irreflexive frames ($\mathsf{sPRE}, \mathsf{sLO}$)
for either temporal interpretation `sem`. -/
theorem setStrictPred_singleFuncImage_subset_truthSet_iff {V : Type*}
    (hirrefl : ∀ (w : W) (t : F.T w), ¬ F.R w t t)
    {sem : TemporalSem} {M : FunctionalModel F V} {A : Formula V} {w w' : W}
    (X : Set (F.T w)) :
    F.toCoord w' '' setStrictPred (F.R w') ((F.func w w').image X) ⊆ A.truthSet sem M ↔
      F.singleFuncImage w w' X ⊆ A.H.truthSet sem M := by
  cases sem
  · rw [Formula.truthSet_standard_eq_strict_of_irrefl hirrefl M A,
      Formula.truthSet_standard_eq_strict_of_irrefl hirrefl M A.H]
    exact F.setStrictPred_singleFuncImage_subset_truthSet_strict_iff X
  · exact F.setStrictPred_singleFuncImage_subset_truthSet_strict_iff X

/-- Single-function future correspondence on reflexive frames ($\mathsf{PRE}, \mathsf{PO},
\mathsf{LO}$) under `.standard` semantics:
$f_{ww'}(X)\!\uparrow \subseteq h(A) \iff f_{ww'}(X) \subseteq h(GA)$. -/
theorem setWeakSucc_singleFuncImage_subset_truthSet_iff {V : Type*} {w w' : W}
    (hrefl : ∀ t : F.T w', F.R w' t t)
    {M : FunctionalModel F V} {A : Formula V} (X : Set (F.T w)) :
    F.toCoord w' '' setWeakSucc (F.R w') ((F.func w w').image X) ⊆ A.truthSet .standard M ↔
      F.singleFuncImage w w' X ⊆ A.G.truthSet .standard M := by
  rw [F.singleFuncImage_def, image_subset_iff, image_subset_iff]
  constructor
  · intro h u hu
    change (⟨w', u⟩ : F.Coord) ∈ A.G.truthSet .standard M
    rw [Formula.mem_truthSet_G_standard]
    intro s hR
    exact h ((mem_setWeakSucc (F.R w')).mpr ⟨u, hu, (mem_weakSucc (F.R w')).mpr (Or.inl hR)⟩)
  · intro h s hs
    rcases (mem_setWeakSucc (F.R w')).mp hs with ⟨u, hu, hmem⟩
    have hu' : (⟨w', u⟩ : F.Coord) ∈ A.G.truthSet .standard M := h hu
    rcases (mem_weakSucc (F.R w')).mp hmem with hR | rfl
    · exact (Formula.mem_truthSet_G_standard.mp hu') s hR
    · exact (Formula.mem_truthSet_G_standard.mp hu') s (hrefl s)

/-- Single-function past correspondence on reflexive frames ($\mathsf{PRE}, \mathsf{PO},
\mathsf{LO}$) under `.standard` semantics:
$f_{ww'}(X)\!\downarrow \subseteq h(A) \iff f_{ww'}(X) \subseteq h(HA)$. -/
theorem setWeakPred_singleFuncImage_subset_truthSet_iff {V : Type*} {w w' : W}
    (hrefl : ∀ t : F.T w', F.R w' t t)
    {M : FunctionalModel F V} {A : Formula V} (X : Set (F.T w)) :
    F.toCoord w' '' setWeakPred (F.R w') ((F.func w w').image X) ⊆ A.truthSet .standard M ↔
      F.singleFuncImage w w' X ⊆ A.H.truthSet .standard M := by
  rw [F.singleFuncImage_def, image_subset_iff, image_subset_iff]
  constructor
  · intro h u hu
    change (⟨w', u⟩ : F.Coord) ∈ A.H.truthSet .standard M
    rw [Formula.mem_truthSet_H_standard]
    intro s hR
    exact h ((mem_setWeakPred (F.R w')).mpr ⟨u, hu, (mem_weakPred (F.R w')).mpr (Or.inl hR)⟩)
  · intro h s hs
    rcases (mem_setWeakPred (F.R w')).mp hs with ⟨u, hu, hmem⟩
    have hu' : (⟨w', u⟩ : F.Coord) ∈ A.H.truthSet .standard M := h hu
    rcases (mem_weakPred (F.R w')).mp hmem with hR | rfl
    · exact (Formula.mem_truthSet_H_standard.mp hu') s hR
    · exact (Formula.mem_truthSet_H_standard.mp hu') s (hrefl s)

/-! ### Uniform-Domain (U-Dom) Frames -/

/-- A functional frame $\Sigma$ satisfies the *Uniform-Domain (U-Dom)* constraint if for every
source flow $w \in W$, all accessibility functions $f_{ww'}, f_{ww''} \in \mathcal{F}_w$ share the
same domain: $\mathrm{Dom}(f_{ww'}) = \mathrm{Dom}(f_{ww''})$. -/
def IsUDom : Prop :=
  ∀ w w' w'' : W, F.hasFunc w w' → F.hasFunc w w'' → (F.func w w').Dom = (F.func w w'').Dom

lemma isUDom_iff :
    F.IsUDom ↔
      ∀ w w' w'' : W, F.hasFunc w w' → F.hasFunc w w'' →
        (F.func w w').Dom = (F.func w w'').Dom := Iff.rfl

/-- In a U-Dom frame, every active accessibility function $f_{ww'} \in \mathcal{F}_w$ has domain
equal to the common domain $\mathrm{Dom}_U(\mathcal{F}_w) = \mathrm{Dom}(\mathcal{F}_w)$. -/
theorem IsUDom.dom_eq_fwDom {F : FunctionalFrame W} (hU : F.IsUDom) {w w' : W}
    (hw' : F.hasFunc w w') :
    (F.func w w').Dom = F.fwDom w := by
  ext t
  simp only [mem_fwDom]
  refine ⟨fun ht ↦ ⟨w', ht⟩, ?_⟩
  rintro ⟨w'', ht⟩
  have hw'' : F.hasFunc w w'' := ⟨t, ht⟩
  rwa [hU w w' w'' hw' hw'']

/-- Every frame with at most one active accessibility function (in particular, every minimal frame)
satisfies the U-Dom constraint. -/
theorem HasAtMostOneFunc.isUDom {F : FunctionalFrame W} (h₁ : F.HasAtMostOneFunc) : F.IsUDom := by
  intro w w' w'' hw' hw''
  have hEq := (F.hasAtMostOneFunc_iff.mp h₁ hw' hw'').2
  rw [hEq]

theorem IsMinimal.isUDom {F : FunctionalFrame W} (hM : F.IsMinimal) : F.IsUDom :=
  hM.2.isUDom

@[simp]
lemma reflClosure_isUDom_iff : F.reflClosure.IsUDom ↔ F.IsUDom := Iff.rfl

end MinimalAndUDomAPI

@[simp]
lemma ulift_isMinimal_iff {W : Type} (F : FunctionalFrame W) :
    (FunctionalFrame.ulift.{u} F).IsMinimal ↔ F.IsMinimal := by
  simp only [isMinimal_iff, hasAtMostTwoFlows_iff_forall₃, hasAtMostOneFunc_iff,
    ULift.forall, ULift.up.injEq, ulift_hasFunc_iff]

@[simp]
lemma ulift_isUDom_iff {W : Type} (F : FunctionalFrame W) :
    (FunctionalFrame.ulift.{u} F).IsUDom ↔ F.IsUDom := by
  rw [isUDom_iff, isUDom_iff]
  constructor
  · intro h w w' w'' hw' hw''
    have hEq := Set.ext_iff.mp (h (ULift.up w) (ULift.up w') (ULift.up w'')
      ((ulift_hasFunc_iff F).mpr hw') ((ulift_hasFunc_iff F).mpr hw''))
    ext t
    exact hEq (ULift.up t)
  · rintro h ⟨w⟩ ⟨w'⟩ ⟨w''⟩ hw' hw''
    have hEq := Set.ext_iff.mp (h w w' w'' ((ulift_hasFunc_iff F).mp hw')
      ((ulift_hasFunc_iff F).mp hw''))
    ext ⟨t⟩
    exact hEq t

end FunctionalFrame

/-- The class $\mathsf{O}^2$ of minimal bundled functional frames of order type $\mathsf{O}$. -/
def minimalOrderFrameClass (O : OrderType) : Set BundledFrame.{u} :=
  {S ∈ orderFrameClass O | S.frame.IsMinimal}

/-- The class of U-Dom bundled functional frames of order type $\mathsf{O}$. -/
def udomOrderFrameClass (O : OrderType) : Set BundledFrame.{u} :=
  {S ∈ orderFrameClass O | S.frame.IsUDom}

@[simp]
lemma mem_minimalOrderFrameClass {O : OrderType} {S : BundledFrame.{u}} :
    S ∈ minimalOrderFrameClass O ↔ S.frame.IsOfOrderType O ∧ S.frame.IsMinimal := Iff.rfl

@[simp]
lemma mem_udomOrderFrameClass {O : OrderType} {S : BundledFrame.{u}} :
    S ∈ udomOrderFrameClass O ↔ S.frame.IsOfOrderType O ∧ S.frame.IsUDom := Iff.rfl

theorem minimalOrderFrameClass_subset_orderFrameClass (O : OrderType) :
    minimalOrderFrameClass.{u} O ⊆ orderFrameClass.{u} O :=
  sep_subset _ _

theorem udomOrderFrameClass_subset_orderFrameClass (O : OrderType) :
    udomOrderFrameClass.{u} O ⊆ orderFrameClass.{u} O :=
  sep_subset _ _

theorem minimalOrderFrameClass_subset_udomOrderFrameClass (O : OrderType) :
    minimalOrderFrameClass.{u} O ⊆ udomOrderFrameClass.{u} O :=
  fun _ ⟨hO, hM⟩ ↦ ⟨hO, hM.isUDom⟩

/-! ### Modal Depth, Dead-End Formulas, and the Indexed Language $L^{\mathfrak{I}}$ -/

namespace Formula

variable {V : Type*}

/-- Modal depth of a formula $A \in L_{T\times W}$, counting the maximum nesting of the functional
box operator $\square$ (temporal operators $G, H$ do not increase functional modal depth). -/
def modalDepth : Formula V → ℕ
  | .bot => 0
  | .var _ => 0
  | .imp A B => max A.modalDepth B.modalDepth
  | .box A => A.modalDepth + 1
  | .G A => A.modalDepth
  | .H A => A.modalDepth

@[simp] lemma modalDepth_bot : (Formula.bot : Formula V).modalDepth = 0 := by rfl
@[simp] lemma modalDepth_var (p : V) : (Formula.var p).modalDepth = 0 := by rfl
@[simp] lemma modalDepth_imp (A B : Formula V) :
    (Formula.imp A B).modalDepth = max A.modalDepth B.modalDepth := by rfl
@[simp] lemma modalDepth_box (A : Formula V) :
    (Formula.box A).modalDepth = A.modalDepth + 1 := by rfl
@[simp] lemma modalDepth_G (A : Formula V) : (Formula.G A).modalDepth = A.modalDepth := by rfl
@[simp] lemma modalDepth_H (A : Formula V) : (Formula.H A).modalDepth = A.modalDepth := by rfl
@[simp] lemma modalDepth_top : (Formula.top : Formula V).modalDepth = 0 := by
  rw [Formula.top_def]; simp
@[simp] lemma modalDepth_neg (A : Formula V) : A.neg.modalDepth = A.modalDepth := by
  rw [Formula.neg_def]; simp
@[simp] lemma modalDepth_or (A B : Formula V) :
    (A.or B).modalDepth = max A.modalDepth B.modalDepth := by
  rw [Formula.or_def]; simp
@[simp] lemma modalDepth_and (A B : Formula V) :
    (A.and B).modalDepth = max A.modalDepth B.modalDepth := by
  rw [Formula.and_def]; simp
@[simp] lemma modalDepth_dia (A : Formula V) : A.dia.modalDepth = A.modalDepth + 1 := by
  rw [Formula.dia_def]; simp
@[simp] lemma modalDepth_F (A : Formula V) : A.F.modalDepth = A.modalDepth := by
  rw [Formula.F_def]; simp
@[simp] lemma modalDepth_P (A : Formula V) : A.P.modalDepth = A.modalDepth := by
  rw [Formula.P_def]; simp

/-- Predicate asserting that formula $A$ holds at every coordinate in a flow $w$ whose outgoing
functional family is empty ($\forall t \in T_w,\ \mathcal{F}_w(\{t\}) = \varnothing$). -/
def HoldsOnInertFlow (sem : TemporalSem) (A : Formula V) (O : OrderType) : Prop :=
  ∀ {W : Type u} (F : FunctionalFrame W), F.IsOfOrderType O →
    ∀ (M : FunctionalModel F V) (w : W), (∀ w' : W, ¬ F.hasFunc w w') →
      ∀ t : F.T w, (⟨w, t⟩ : F.Coord) ∈ A.truthSet sem M

lemma holdsOnInertFlow_iff {sem : TemporalSem} {A : Formula V} {O : OrderType} :
    HoldsOnInertFlow.{u} sem A O ↔
      ∀ {W : Type u} (F : FunctionalFrame W), F.IsOfOrderType O →
        ∀ (M : FunctionalModel F V) (w : W), (∀ w' : W, ¬ F.hasFunc w w') →
          ∀ t : F.T w, (⟨w, t⟩ : F.Coord) ∈ A.truthSet sem M := Iff.rfl

end Formula

/-- Formulas of the indexed modal-temporal language $L^{\mathfrak{I}}$ over flow-index type `I` and
propositional variables `V`, replacing $\square$ by indexed modalities $[i]$ (`box i`). -/
inductive IndexedFormula (I : Type*) (V : Type*) : Type _
  | bot : IndexedFormula I V
  | var : V → IndexedFormula I V
  | imp : IndexedFormula I V → IndexedFormula I V → IndexedFormula I V
  | box : I → IndexedFormula I V → IndexedFormula I V
  | G : IndexedFormula I V → IndexedFormula I V
  | H : IndexedFormula I V → IndexedFormula I V
  deriving DecidableEq, Repr

namespace IndexedFormula

variable {I : Type*} {V : Type*}

/-- Derived truth constant $\top := \bot \to \bot$ in $L^{\mathfrak{I}}$. -/
def top : IndexedFormula I V := .imp .bot .bot

/-- Derived negation $\neg A := A \to \bot$ in $L^{\mathfrak{I}}$. -/
def neg (A : IndexedFormula I V) : IndexedFormula I V := .imp A .bot

/-- Derived indexed diamond modality $\langle i \rangle A := \neg [i] \neg A$ in
$L^{\mathfrak{I}}$. -/
def dia (i : I) (A : IndexedFormula I V) : IndexedFormula I V := (IndexedFormula.box i A.neg).neg

lemma top_def : (IndexedFormula.top : IndexedFormula I V) = .imp .bot .bot := by rfl
lemma neg_def (A : IndexedFormula I V) : A.neg = .imp A .bot := by rfl
lemma dia_def (i : I) (A : IndexedFormula I V) :
    IndexedFormula.dia i A = (IndexedFormula.box i A.neg).neg := by rfl

end IndexedFormula

/-- Syntactic indexing translation $A \mapsto A(i)$ from $L_{T\times W}$ to $L^{\mathfrak{I}}$
obtained by replacing every occurrence of $\square$ with $[i]$ (and hence $\lozenge$ with
$\langle i \rangle$). -/
def Formula.toIndexed {I : Type*} {V : Type*} (i : I) : Formula V → IndexedFormula I V
  | .bot => .bot
  | .var p => .var p
  | .imp A B => .imp (A.toIndexed i) (B.toIndexed i)
  | .box A => .box i (A.toIndexed i)
  | .G A => .G (A.toIndexed i)
  | .H A => .H (A.toIndexed i)

@[simp] lemma Formula.toIndexed_bot {I V : Type*} (i : I) :
    (Formula.bot : Formula V).toIndexed i = .bot := by rfl
@[simp] lemma Formula.toIndexed_var {I V : Type*} (i : I) (p : V) :
    (Formula.var p).toIndexed i = .var p := by rfl
@[simp] lemma Formula.toIndexed_imp {I V : Type*} (i : I) (A B : Formula V) :
    (Formula.imp A B).toIndexed i = .imp (A.toIndexed i) (B.toIndexed i) := by rfl
@[simp] lemma Formula.toIndexed_box {I V : Type*} (i : I) (A : Formula V) :
    (Formula.box A).toIndexed i = .box i (A.toIndexed i) := by rfl
@[simp] lemma Formula.toIndexed_G {I V : Type*} (i : I) (A : Formula V) :
    (Formula.G A).toIndexed i = .G (A.toIndexed i) := by rfl
@[simp] lemma Formula.toIndexed_H {I V : Type*} (i : I) (A : Formula V) :
    (Formula.H A).toIndexed i = .H (A.toIndexed i) := by rfl
@[simp] lemma Formula.toIndexed_top {I V : Type*} (i : I) :
    (Formula.top : Formula V).toIndexed i = .top := by
  rw [Formula.top_def, IndexedFormula.top_def]; simp
@[simp] lemma Formula.toIndexed_neg {I V : Type*} (i : I) (A : Formula V) :
    A.neg.toIndexed i = (A.toIndexed i).neg := by
  rw [Formula.neg_def, IndexedFormula.neg_def]; simp
@[simp] lemma Formula.toIndexed_dia {I V : Type*} (i : I) (A : Formula V) :
    A.dia.toIndexed i = IndexedFormula.dia i (A.toIndexed i) := by
  rw [Formula.dia_def, IndexedFormula.dia_def]
  simp only [Formula.toIndexed_neg, Formula.toIndexed_box]

/-- An *indexed functional frame* $\Sigma^{\mathfrak{I}} = (W, \mathcal{T}, \mathcal{F})$ over
index set $\mathfrak{I}$ (`I : Type u`), consisting of a nonempty set of worlds $W \subseteq
\mathfrak{I}$ and a functional frame over $W$ whose partial functions $f_{wi} : T_w \rightharpoonup
T_i$ are indexed by target flow $i \in \mathfrak{I}$ (when $i \in W$). -/
structure BundledIndexedFrame (I : Type u) : Type (u + 1) where
  /-- Nonempty world set $W \subseteq \mathfrak{I}$. -/
  W : Set I
  /-- Nonemptiness of $W$. -/
  nonempty_W : W.Nonempty
  /-- Underlying functional frame over the world subtype `↥W`. -/
  frame : FunctionalFrame ↥W

/-- Truth set $h(A) \subseteq \mathrm{Coord}_{\Sigma^{\mathfrak{I}}}$ of an indexed formula
$A \in L^{\mathfrak{I}}$ in a model $M$ over an indexed functional frame $S$. -/
def IndexedFormula.truthSet {I : Type u} {V : Type*} (sem : TemporalSem)
    {S : BundledIndexedFrame I} (M : FunctionalModel S.frame V) :
    IndexedFormula I V → Set S.frame.Coord
  | .bot => ∅
  | .var p => M.val p
  | .imp A B => (A.truthSet sem M)ᶜ ∪ B.truthSet sem M
  | .box i A =>
      {c : S.frame.Coord |
        ∀ (hi : i ∈ S.W) (u : S.frame.T ⟨i, hi⟩),
          u ∈ S.frame.func c.1 ⟨i, hi⟩ c.2 → (⟨⟨i, hi⟩, u⟩ : S.frame.Coord) ∈ A.truthSet sem M}
  | .G A =>
      match sem with
      | .standard => {c : S.frame.Coord | relImage S.frame.coordRel c ⊆ A.truthSet .standard M}
      | .strict => {c : S.frame.Coord | strictSucc S.frame.coordRel c ⊆ A.truthSet .strict M}
  | .H A =>
      match sem with
      | .standard => {c : S.frame.Coord | relPreimage S.frame.coordRel c ⊆ A.truthSet .standard M}
      | .strict => {c : S.frame.Coord | strictPred S.frame.coordRel c ⊆ A.truthSet .strict M}

namespace IndexedFormula

variable {I : Type u} {V : Type*} {S : BundledIndexedFrame I}

/-- Validity of an indexed formula $A \in L^{\mathfrak{I}}$ in a model $M$. -/
def ValidInModel (sem : TemporalSem) (M : FunctionalModel S.frame V)
    (A : IndexedFormula I V) : Prop :=
  A.truthSet sem M = univ

/-- Validity of an indexed formula $A \in L^{\mathfrak{I}}$ in an indexed frame $S$. -/
def ValidInFrame (sem : TemporalSem) (S : BundledIndexedFrame I)
    (A : IndexedFormula I V) : Prop :=
  ∀ M : FunctionalModel S.frame V, A.ValidInModel sem M

@[simp] lemma truthSet_bot (sem : TemporalSem) (M : FunctionalModel S.frame V) :
    (IndexedFormula.bot : IndexedFormula I V).truthSet sem M = ∅ := by rfl
@[simp] lemma truthSet_var (sem : TemporalSem) (M : FunctionalModel S.frame V) (p : V) :
    (IndexedFormula.var p).truthSet sem M = M.val p := by rfl
@[simp] lemma mem_truthSet_imp {sem : TemporalSem} {M : FunctionalModel S.frame V}
    {A B : IndexedFormula I V} {c : S.frame.Coord} :
    c ∈ (IndexedFormula.imp A B).truthSet sem M ↔
      c ∈ A.truthSet sem M → c ∈ B.truthSet sem M := by
  simp only [truthSet, mem_union, mem_compl_iff]; tauto
@[simp] lemma mem_truthSet_top {sem : TemporalSem} {M : FunctionalModel S.frame V}
    {c : S.frame.Coord} :
    c ∈ (IndexedFormula.top : IndexedFormula I V).truthSet sem M := by
  simp [IndexedFormula.top]
@[simp] lemma mem_truthSet_neg {sem : TemporalSem} {M : FunctionalModel S.frame V}
    {A : IndexedFormula I V} {c : S.frame.Coord} :
    c ∈ A.neg.truthSet sem M ↔ c ∉ A.truthSet sem M := by
  simp [IndexedFormula.neg]
@[simp] lemma mem_truthSet_box {sem : TemporalSem} {M : FunctionalModel S.frame V}
    {i : I} {A : IndexedFormula I V} {w : ↥S.W} {t : S.frame.T w} :
    (⟨w, t⟩ : S.frame.Coord) ∈ (IndexedFormula.box i A).truthSet sem M ↔
      ∀ (hi : i ∈ S.W) (u : S.frame.T ⟨i, hi⟩),
        u ∈ S.frame.func w ⟨i, hi⟩ t → (⟨⟨i, hi⟩, u⟩ : S.frame.Coord) ∈ A.truthSet sem M :=
  Iff.rfl
@[simp] lemma mem_truthSet_dia {sem : TemporalSem} {M : FunctionalModel S.frame V}
    {i : I} {A : IndexedFormula I V} {w : ↥S.W} {t : S.frame.T w} :
    (⟨w, t⟩ : S.frame.Coord) ∈ (IndexedFormula.dia i A).truthSet sem M ↔
      ∃ (hi : i ∈ S.W) (u : S.frame.T ⟨i, hi⟩),
        u ∈ S.frame.func w ⟨i, hi⟩ t ∧ (⟨⟨i, hi⟩, u⟩ : S.frame.Coord) ∈ A.truthSet sem M := by
  simp only [IndexedFormula.dia, mem_truthSet_neg, mem_truthSet_box]
  push Not; rfl

@[simp]
lemma mem_truthSet_G_standard {M : FunctionalModel S.frame V} {A : IndexedFormula I V}
    {w : ↥S.W} {t : S.frame.T w} :
    (⟨w, t⟩ : S.frame.Coord) ∈ A.G.truthSet .standard M ↔
      ∀ s : S.frame.T w, S.frame.R w t s →
        (⟨w, s⟩ : S.frame.Coord) ∈ A.truthSet .standard M := by
  simp only [truthSet, subset_def, mem_relImage, Sigma.forall, FunctionalFrame.coordRel_iff]
  exact ⟨fun h s hR ↦ h w s ⟨rfl, hR⟩, fun h _ s ⟨hEq, hR⟩ ↦ by cases hEq; exact h s hR⟩

@[simp]
lemma mem_truthSet_H_standard {M : FunctionalModel S.frame V} {A : IndexedFormula I V}
    {w : ↥S.W} {t : S.frame.T w} :
    (⟨w, t⟩ : S.frame.Coord) ∈ A.H.truthSet .standard M ↔
      ∀ s : S.frame.T w, S.frame.R w s t →
        (⟨w, s⟩ : S.frame.Coord) ∈ A.truthSet .standard M := by
  simp only [truthSet, subset_def, mem_relPreimage, Sigma.forall, FunctionalFrame.coordRel_iff]
  exact ⟨fun h s hR ↦ h w s ⟨rfl, hR⟩, fun h _ s ⟨hEq, hR⟩ ↦ by cases hEq; exact h s hR⟩

@[simp]
lemma mem_truthSet_G_strict {M : FunctionalModel S.frame V} {A : IndexedFormula I V}
    {w : ↥S.W} {t : S.frame.T w} :
    (⟨w, t⟩ : S.frame.Coord) ∈ A.G.truthSet .strict M ↔
      ∀ s ∈ strictSucc (S.frame.R w) t,
        (⟨w, s⟩ : S.frame.Coord) ∈ A.truthSet .strict M := by
  simp only [truthSet, subset_def, mem_strictSucc, Sigma.forall, FunctionalFrame.coordRel_iff]
  constructor
  · intro h s hs
    exact h w s ⟨⟨rfl, hs.1⟩, fun hEq ↦ hs.2 (Sigma.mk.inj_iff.mp hEq |>.2 |> eq_of_heq)⟩
  · rintro h w' s ⟨⟨hEq, hR⟩, hne⟩
    cases hEq
    exact h s ⟨hR, fun hEq' ↦ hne (congrArg (Sigma.mk w) hEq')⟩

@[simp]
lemma mem_truthSet_H_strict {M : FunctionalModel S.frame V} {A : IndexedFormula I V}
    {w : ↥S.W} {t : S.frame.T w} :
    (⟨w, t⟩ : S.frame.Coord) ∈ A.H.truthSet .strict M ↔
      ∀ s ∈ strictPred (S.frame.R w) t,
        (⟨w, s⟩ : S.frame.Coord) ∈ A.truthSet .strict M := by
  simp only [truthSet, subset_def, mem_strictPred, Sigma.forall, FunctionalFrame.coordRel_iff]
  constructor
  · intro h s hs
    exact h w s ⟨⟨rfl, hs.1⟩, fun hEq ↦ hs.2 (Sigma.mk.inj_iff.mp hEq |>.2 |> eq_of_heq)⟩
  · rintro h w' s ⟨⟨hEq, hR⟩, hne⟩
    cases hEq
    exact h s ⟨hR, fun hEq' ↦ hne (congrArg (Sigma.mk w) hEq')⟩

lemma validInFrame_iff {sem : TemporalSem} {A : IndexedFormula I V} :
    A.ValidInFrame sem S ↔
      ∀ (M : FunctionalModel S.frame V) (c : S.frame.Coord), c ∈ A.truthSet sem M := by
  simp [ValidInFrame, ValidInModel, eq_univ_iff_forall]

end IndexedFormula

/-- Class of indexed frames over `I` whose flows satisfy order type $\mathsf{O}$. -/
def indexedOrderFrameClass (I : Type u) (O : OrderType) : Set (BundledIndexedFrame I) :=
  {S | S.frame.IsOfOrderType O}

@[simp]
lemma mem_indexedOrderFrameClass {I : Type u} {O : OrderType} {S : BundledIndexedFrame I} :
    S ∈ indexedOrderFrameClass I O ↔ S.frame.IsOfOrderType O := Iff.rfl

/-- A set of indexed formulas $\Gamma \subseteq L^{\mathfrak{I}}$ *defines* subclass $K_1 \subseteq
K_2$ in $K_2$. -/
def DefinesIndexedClass {I : Type u} {V : Type*} (sem : TemporalSem)
    (Γ : Set (IndexedFormula I V)) (K₁ K₂ : Set (BundledIndexedFrame I)) : Prop :=
  K₁ ⊆ K₂ ∧ K₁ = {S ∈ K₂ | ∀ B ∈ Γ, B.ValidInFrame sem S}

/-- A functional property $P$ is *$L^{\mathfrak{I}}$-definable in* an indexed frame class $K_2$ if
there exists $\Gamma \subseteq L^{\mathfrak{I}}$ defining the $P$-satisfying frames in $K_2$. -/
def IsIndexedDefinableIn {I : Type u} (sem : TemporalSem) (V : Type*) (P : FuncProp)
    (K₂ : Set (BundledIndexedFrame I)) : Prop :=
  ∃ Γ : Set (IndexedFormula I V),
    DefinesIndexedClass sem Γ {S ∈ K₂ | S.frame.SatisfiesFuncProp P} K₂

lemma isIndexedDefinableIn_iff {I : Type u} {sem : TemporalSem} {V : Type*} {P : FuncProp}
    {K₂ : Set (BundledIndexedFrame I)} :
    IsIndexedDefinableIn sem V P K₂ ↔
      ∃ Γ : Set (IndexedFormula I V),
        ∀ S ∈ K₂, (S.frame.SatisfiesFuncProp P ↔ ∀ B ∈ Γ, B.ValidInFrame sem S) := by
  simp only [IsIndexedDefinableIn, DefinesIndexedClass, sep_subset, true_and, Set.ext_iff,
    mem_sep_iff]
  refine exists_congr fun Γ ↦ ?_
  exact ⟨fun h S hS ↦ ⟨fun hP ↦ (h S).mp ⟨hS, hP⟩ |>.2, fun hB ↦ (h S).mpr ⟨hS, hB⟩ |>.2⟩,
    fun h S ↦ and_congr_right (h S)⟩

namespace BundledIndexedFrame

variable {I : Type u} (S : BundledIndexedFrame I)

/-- World set of the minimal projection $\Sigma_{wi}$: $\{w, i\}$ when $i \in W$ and $f_{wi}$
exists, and $\{w\}$ otherwise. -/
noncomputable def minimalProjWorlds (w : ↥S.W) (i : I) : Set I := by
  classical
  exact if hi : i ∈ S.W then
    if S.frame.hasFunc w ⟨i, hi⟩ then {w.1, i} else {w.1}
  else {w.1}

lemma fst_mem_minimalProjWorlds (w : ↥S.W) (i : I) : w.1 ∈ S.minimalProjWorlds w i := by
  unfold minimalProjWorlds
  split_ifs <;> simp

lemma snd_mem_minimalProjWorlds (w : ↥S.W) {i : I} (hi : i ∈ S.W)
    (hf : S.frame.hasFunc w ⟨i, hi⟩) : i ∈ S.minimalProjWorlds w i := by
  unfold minimalProjWorlds
  split_ifs; exact Or.inr rfl

lemma minimalProjWorlds_eq_pair (w : ↥S.W) {i : I} (hi : i ∈ S.W)
    (hf : S.frame.hasFunc w ⟨i, hi⟩) : S.minimalProjWorlds w i = {w.1, i} := by
  unfold minimalProjWorlds
  split_ifs; rfl

lemma minimalProjWorlds_eq_singleton_of_not_mem (w : ↥S.W) {i : I} (hi : i ∉ S.W) :
    S.minimalProjWorlds w i = {w.1} := by
  unfold minimalProjWorlds
  split_ifs; rfl

lemma minimalProjWorlds_eq_singleton_of_not_hasFunc (w : ↥S.W) {i : I} (hi : i ∈ S.W)
    (hf : ¬ S.frame.hasFunc w ⟨i, hi⟩) : S.minimalProjWorlds w i = {w.1} := by
  unfold minimalProjWorlds
  split_ifs; rfl

lemma minimalProjWorlds_subset (w : ↥S.W) (i : I) : S.minimalProjWorlds w i ⊆ S.W := by
  intro x hx
  unfold minimalProjWorlds at hx
  split_ifs at hx with hi hfunc
  · rcases hx with rfl | rfl
    · exact w.2
    · exact hi
  · simp only [mem_singleton_iff] at hx; exact hx ▸ w.2
  · simp only [mem_singleton_iff] at hx; exact hx ▸ w.2

/-- The *minimal projection* $\Sigma_{wi}$ of an indexed frame $\Sigma^{\mathfrak{I}}$ at world
$w \in W$ and index $i \in \mathfrak{I}$, keeping $\{w, i\}$ and $\{f_{wi}\}$ if $i \in W$ and
$f_{wi}$ exists, and $(\{w\}, \{(T_w, R_w)\}, \varnothing)$ otherwise. -/
@[expose] noncomputable def minimalProjFrame (w : ↥S.W) (i : I) :
    FunctionalFrame ↥(S.minimalProjWorlds w i) where
  nonempty_W := ⟨⟨w.1, S.fst_mem_minimalProjWorlds w i⟩⟩
  T v := S.frame.T ⟨v.1, S.minimalProjWorlds_subset w i v.2⟩
  nonempty_T v := S.frame.nonempty_T ⟨v.1, S.minimalProjWorlds_subset w i v.2⟩
  R v := S.frame.R ⟨v.1, S.minimalProjWorlds_subset w i v.2⟩
  func v₁ v₂ t := by
    classical
    exact if v₁.1 = w.1 ∧ v₂.1 = i ∧ (∃ hi : i ∈ S.W, S.frame.hasFunc w ⟨i, hi⟩) then
      S.frame.func ⟨v₁.1, S.minimalProjWorlds_subset w i v₁.2⟩
        ⟨v₂.1, S.minimalProjWorlds_subset w i v₂.2⟩ t
    else Part.none

/-- Canonical world embedding from the minimal projection $\Sigma_{wi}$ back into $W$. -/
@[expose] def minimalProjWorldToW (w : ↥S.W) (i : I) (v : ↥(S.minimalProjWorlds w i)) : ↥S.W :=
  ⟨v.1, S.minimalProjWorlds_subset w i v.2⟩

/-- Coordinate embedding from $\mathrm{Coord}_{\Sigma_{wi}}$ into
$\mathrm{Coord}_{\Sigma^{\mathfrak{I}}}$. -/
@[expose] def minimalProjCoordToS (w : ↥S.W) (i : I)
    (c : (S.minimalProjFrame w i).Coord) : S.frame.Coord :=
  ⟨S.minimalProjWorldToW w i c.1, c.2⟩

@[simp]
lemma minimalProjFrame_R_iff (w : ↥S.W) (i : I)
    (v : ↥(S.minimalProjWorlds w i)) (t₁ t₂ : (S.minimalProjFrame w i).T v) :
    (S.minimalProjFrame w i).R v t₁ t₂ ↔ S.frame.R (S.minimalProjWorldToW w i v) t₁ t₂ :=
  Iff.rfl

lemma minimalProjFrame_mem_func_iff (w : ↥S.W) (i : I)
    (v₁ v₂ : ↥(S.minimalProjWorlds w i))
    (t : (S.minimalProjFrame w i).T v₁) (u : (S.minimalProjFrame w i).T v₂) :
    u ∈ (S.minimalProjFrame w i).func v₁ v₂ t ↔
      (v₁.1 = w.1 ∧ v₂.1 = i ∧ ∃ hi : i ∈ S.W, S.frame.hasFunc w ⟨i, hi⟩) ∧
        u ∈ S.frame.func (S.minimalProjWorldToW w i v₁) (S.minimalProjWorldToW w i v₂) t := by
  dsimp only [minimalProjFrame, minimalProjWorldToW]
  split_ifs with h
  · exact ⟨fun hu ↦ ⟨h, hu⟩, fun ⟨_, hu⟩ ↦ hu⟩
  · constructor
    · intro hu; exact False.elim hu.1
    · rintro ⟨h', _⟩; exact False.elim (h h')

/-- Bundled minimal projection $\Sigma_{wi} \in \mathsf{O}^2$ of an indexed frame. -/
@[expose] noncomputable def minimalProj (w : ↥S.W) (i : I) : BundledFrame.{u} :=
  ⟨↥(S.minimalProjWorlds w i), S.minimalProjFrame w i⟩

@[simp]
lemma minimalProj_frame (w : ↥S.W) (i : I) :
    (S.minimalProj w i).frame = S.minimalProjFrame w i := rfl

theorem minimalProjFrame_isMinimal (w : ↥S.W) (i : I) :
    (S.minimalProjFrame w i).IsMinimal := by
  refine ⟨?_, ?_⟩
  · rw [FunctionalFrame.hasAtMostTwoFlows_iff_forall₃]
    intro v₁ v₂ v₃
    have hv₁ := v₁.2; have hv₂ := v₂.2; have hv₃ := v₃.2
    unfold minimalProjWorlds at hv₁ hv₂ hv₃
    split_ifs at hv₁ hv₂ hv₃
    · simp only [mem_insert_iff, mem_singleton_iff] at hv₁ hv₂ hv₃
      rcases hv₁ with h₁ | h₁ <;> rcases hv₂ with h₂ | h₂ <;> rcases hv₃ with h₃ | h₃
      · exact Or.inl (Subtype.ext (h₁.trans h₂.symm))
      · exact Or.inl (Subtype.ext (h₁.trans h₂.symm))
      · exact Or.inr (Or.inl (Subtype.ext (h₁.trans h₃.symm)))
      · exact Or.inr (Or.inr (Subtype.ext (h₂.trans h₃.symm)))
      · exact Or.inr (Or.inr (Subtype.ext (h₂.trans h₃.symm)))
      · exact Or.inr (Or.inl (Subtype.ext (h₁.trans h₃.symm)))
      · exact Or.inl (Subtype.ext (h₁.trans h₂.symm))
      · exact Or.inl (Subtype.ext (h₁.trans h₂.symm))
    · simp only [mem_singleton_iff] at hv₁ hv₂
      exact Or.inl (Subtype.ext (hv₁.trans hv₂.symm))
    · simp only [mem_singleton_iff] at hv₁ hv₂
      exact Or.inl (Subtype.ext (hv₁.trans hv₂.symm))
  · rw [FunctionalFrame.hasAtMostOneFunc_iff]
    rintro v₁ v₁' v₂ v₂' ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    dsimp only [minimalProjFrame] at ht₁ ht₂
    split_ifs at ht₁ with h₁
    · split_ifs at ht₂ with h₂
      · exact ⟨Subtype.ext (h₁.1.trans h₂.1.symm), Subtype.ext (h₁.2.1.trans h₂.2.1.symm)⟩
      · exact False.elim ht₂
    · exact False.elim ht₁

theorem minimalProjFrame_isOfOrderType {O : OrderType} (hO : S.frame.IsOfOrderType O)
    (w : ↥S.W) (i : I) :
    (S.minimalProjFrame w i).IsOfOrderType O :=
  fun v ↦ hO ⟨v.1, S.minimalProjWorlds_subset w i v.2⟩

theorem minimalProj_mem_minimalOrderFrameClass {O : OrderType}
    (hS : S ∈ indexedOrderFrameClass I O) (w : ↥S.W) (i : I) :
    S.minimalProj w i ∈ minimalOrderFrameClass O :=
  ⟨S.minimalProjFrame_isOfOrderType hS w i, S.minimalProjFrame_isMinimal w i⟩

end BundledIndexedFrame

end Papers.arxiv_2607_01110
