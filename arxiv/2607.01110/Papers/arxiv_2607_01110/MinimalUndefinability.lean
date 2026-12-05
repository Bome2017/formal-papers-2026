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

public import Papers.arxiv_2607_01110.Defs

/-!
# Undefinability Counterexamples in Minimal Functional Frames

This module formalizes Claim 1 of Section 4.1, the direct valuation-transfer counterexample for
constancy over minimal non-linear frames in Section 4.1 and Section 4.2, and the surjective
frame p-morphism counterexamples of Appendix A.3 (Figures 6, 7, and 8) of Alfredo Burrieza,
*"Definability of Functional Properties in the Basic Modal-Temporal Language over Ordered Frames"*
(`arXiv:2607.01110v1`):

- **Preservation of Constancy under Surjective p-Morphisms (Section 4.1, Claim 1)**:
  - Partial-function constancy preservation (`isConstantPFun_of_dom_surj_comm`,
    `isConstantPFun_of_surj_pmorphism`) when $h_1|_{\mathrm{Dom}(f)}$ is onto $\mathrm{Dom}(f')$
    and $f'(h_1(t)) = h_2(f(t))$ on $\mathrm{Dom}(f)$.
  - Frame-level consequence
    (`SurjectiveFramePMorphism.satisfiesFuncProp_constancy_of_hasAtMostOneFunc`,
    `SurjectiveFramePMorphism.satisfiesFuncProp_constancy_of_isMinimal`) showing why surjective
    frame p-morphisms cannot separate constancy on minimal frames.
- **Valuation-Transfer Undefinability of Constancy in $\mathsf{PRE}^2$, $\mathsf{sPRE}^2$, and
  $\mathsf{PO}^2$ (Section 4.1 & Section 4.2)**:
  - Minimal $\mathsf{sPRE}$ frames `constancyMinSrc` and `constancyMinTgt`, explicit 3-case
    pointwise valuation transfer (`constancyTransferVal`), frame-validity preservation on both the
    irreflexive frames and their reflexive closures under both temporal readings, and
    `not_isDefinableIn_constancy_minimalOrderFrameClass`.
- **Appendix A.3 Surjective p-Morphism Counterexamples (Figures 6, 7, and 8)**:
  - Figure 6: `figInjSPRE2Src`, `figInjSPRE2Tgt`,
    `figInjSPRE2PMorphism`, and `not_isDefinableIn_injectivity_minimalOrderFrameClass` for
    $\mathsf{PRE}^2$, $\mathsf{sPRE}^2$, and $\mathsf{PO}^2$ under both temporal readings.
  - Figure 7: `figInjReflSrc`, `figInjReflTgt`, `figInjReflPMorphism`,
    `not_isDefinableIn_standard_injectivity_minimalOrderFrameClass_LO`, and
    `not_isDefinableIn_standard_strictMonotonicity_minimalOrderFrameClass` for $\mathsf{PRE}^2$,
    $\mathsf{PO}^2$, and $\mathsf{LO}^2$ under the standard temporal interpretation.
  - Figure 8: `figStrDecReflSrc`,
    `figStrDecReflPMorphism`, and
    `not_isDefinableIn_standard_strictAntitonicity_minimalOrderFrameClass` for $\mathsf{PRE}^2$,
    $\mathsf{PO}^2$, and $\mathsf{LO}^2$ under the standard temporal interpretation.

## Main declarations

- `Papers.arxiv_2607_01110.isConstantPFun_of_dom_surj_comm`,
  `Papers.arxiv_2607_01110.isConstantPFun_of_surj_pmorphism`,
  `SurjectiveFramePMorphism.satisfiesFuncProp_constancy_of_hasAtMostOneFunc`
- `Papers.arxiv_2607_01110.constancyMinSrc`,
  `Papers.arxiv_2607_01110.constancyMinTgt`,
  `Papers.arxiv_2607_01110.validInFrame_constancyMinTgt_of_constancyMinSrc`,
  `Papers.arxiv_2607_01110.validInFrame_reflClosure_constancyMinTgt_of_constancyMinSrc`,
  `Papers.arxiv_2607_01110.not_isDefinableIn_constancy_minimalOrderFrameClass`
- `Papers.arxiv_2607_01110.figInjSPRE2Src`,
  `Papers.arxiv_2607_01110.figInjSPRE2Tgt`,
  `Papers.arxiv_2607_01110.figInjSPRE2PMorphism`,
  `Papers.arxiv_2607_01110.not_isDefinableIn_injectivity_minimalOrderFrameClass`
- `Papers.arxiv_2607_01110.figInjReflSrc`,
  `Papers.arxiv_2607_01110.figInjReflTgt`,
  `Papers.arxiv_2607_01110.figInjReflPMorphism`,
  `Papers.arxiv_2607_01110.not_isDefinableIn_standard_injectivity_minimalOrderFrameClass_LO`,
  `Papers.arxiv_2607_01110.not_isDefinableIn_standard_strictMonotonicity_minimalOrderFrameClass`
- `Papers.arxiv_2607_01110.figStrDecReflSrc`,
  `Papers.arxiv_2607_01110.figStrDecReflPMorphism`,
  `Papers.arxiv_2607_01110.not_isDefinableIn_standard_strictAntitonicity_minimalOrderFrameClass`

## Source correspondence

- `Functional_definibilidad_ordered_frames.tex`:
  - Section 4.1 Claim 1 (`isConstantPFun_of_dom_surj_comm`, `isConstantPFun_of_surj_pmorphism`,
    `SurjectiveFramePMorphism.satisfiesFuncProp_constancy_of_hasAtMostOneFunc`)
  - Section 4.1 & `\label{lem:strict-persistence}` constancy counterexample (`constancyMinSrc`,
    `constancyMinTgt`, `not_isDefinableIn_constancy_minimalOrderFrameClass`)
  - `\label{lem:injectivity}` and Appendix A.3 `\label{fig:inj_SPRE2}` (Figure 6:
    `figInjSPRE2Src`, `figInjSPRE2Tgt`, `figInjSPRE2PMorphism`,
    `not_isDefinableIn_injectivity_minimalOrderFrameClass`)
  - `\label{lem:injectivity}`, and Appendix A.3
    `\label{fig:inj_P-PO-LO}` (Figure 7: `figInjReflSrc`, `figInjReflTgt`, `figInjReflPMorphism`,
    `not_isDefinableIn_standard_injectivity_minimalOrderFrameClass_LO`,
    `not_isDefinableIn_standard_strictMonotonicity_minimalOrderFrameClass`)
  - `\label{lem:strictness}` and Appendix A.3 `\label{fig:strict-antitonicity_P-PO-LO}`
    (Figure 8: `figStrDecReflSrc`, `figStrDecReflPMorphism`,
    `not_isDefinableIn_standard_strictAntitonicity_minimalOrderFrameClass`)

## Formalization Notes

None in the claims and counterexamples formalized in this file.
-/

public section

namespace Papers.arxiv_2607_01110

open Set

universe u

/-! ### Internal Helpers for Finite Minimal Counterexample Frames -/

private lemma isStrictPreorderRel_false {α : Type*} :
    IsStrictPreorderRel (fun (_ _ : α) ↦ False) :=
  ⟨fun _ h ↦ h, fun _ _ _ h _ ↦ h⟩

private lemma isLinearOrderRel_le {α : Type*} [LinearOrder α] :
    IsLinearOrderRel (α := α) (· ≤ ·) :=
  ⟨⟨⟨le_refl, fun _ _ _ ↦ le_trans⟩, fun _ _ ↦ le_antisymm⟩, le_total⟩

private lemma isLinearOrderRel_unit_true :
    IsLinearOrderRel (fun (_ _ : Unit) ↦ True) :=
  ⟨⟨⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩, fun ⟨⟩ ⟨⟩ _ _ ↦ rfl⟩, fun _ _ ↦ Or.inl trivial⟩

private lemma isOfOrderType_of_LO {W : Type u} {F : FunctionalFrame W}
    (hLO : F.IsOfOrderType .LO) {O : OrderType}
    (hO : O = .PRE ∨ O = .PO ∨ O = .LO) :
    F.IsOfOrderType O := by
  rcases hO with rfl | rfl | rfl
  · exact fun w ↦ (hLO w).isPartialOrderRel.isPreorderRel
  · exact fun w ↦ (hLO w).isPartialOrderRel
  · exact hLO

private lemma isMinimal_of_unit (F : FunctionalFrame Unit) : F.IsMinimal := by
  rw [F.isMinimal_iff, F.hasAtMostTwoFlows_iff_forall₃, F.hasAtMostOneFunc_iff]
  exact ⟨fun ⟨⟩ ⟨⟩ ⟨⟩ ↦ Or.inl rfl, fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩

private lemma isMinimal_of_fin2_single (F : FunctionalFrame (Fin 2))
    (hnone : ∀ w w' : Fin 2, ¬ (w = 0 ∧ w' = 1) → ∀ t, F.func w w' t = Part.none) :
    F.IsMinimal := by
  rw [F.isMinimal_iff, F.hasAtMostTwoFlows_iff_forall₃, F.hasAtMostOneFunc_iff]
  refine ⟨by decide, fun w₁ w₁' w₂ w₂' hw₁ hw₂ ↦ ?_⟩
  have h₁ : w₁ = 0 ∧ w₁' = 1 := by
    by_contra h
    rcases hw₁ with ⟨t, ht⟩
    change (F.func w₁ w₁' t).Dom at ht
    rw [hnone w₁ w₁' h t] at ht
    exact ht
  have h₂ : w₂ = 0 ∧ w₂' = 1 := by
    by_contra h
    rcases hw₂ with ⟨t, ht⟩
    change (F.func w₂ w₂' t).Dom at ht
    rw [hnone w₂ w₂' h t] at ht
    exact ht
  exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩

private lemma mem_minimalOrderFrameClass_ulift {W : Type} {F : FunctionalFrame W}
    {O : OrderType} (hO : F.IsOfOrderType O) (hM : F.IsMinimal) :
    (⟨ULift.{u} W, FunctionalFrame.ulift.{u} F⟩ : BundledFrame.{u}) ∈
      minimalOrderFrameClass.{u} O :=
  mem_minimalOrderFrameClass.mpr
    ⟨(FunctionalFrame.ulift_isOfOrderType_iff.{u} F).mpr hO,
     (FunctionalFrame.ulift_isMinimal_iff.{u} F).mpr hM⟩

private lemma not_isDefinableIn_minimalOrderFrameClass_of_sPRE_witness
    {V : Type*} {sem : TemporalSem} {P : FuncProp} {O : OrderType}
    (hO : O = .PRE ∨ O = .sPRE ∨ O = .PO)
    {W₁ W₂ : Type} (F₁ : FunctionalFrame W₁) (F₂ : FunctionalFrame W₂)
    (hO₁ : F₁.IsOfOrderType .sPRE) (hO₂ : F₂.IsOfOrderType .sPRE)
    (hM₁ : F₁.IsMinimal) (hM₂ : F₂.IsMinimal)
    (hP₁ : F₁.SatisfiesFuncProp P) (hP₂ : ¬ F₂.SatisfiesFuncProp P)
    (hval : ∀ A : Formula V, A.ValidInFrame sem F₁ → A.ValidInFrame sem F₂)
    (hvalRC : ∀ A : Formula V,
      A.ValidInFrame sem F₁.reflClosure → A.ValidInFrame sem F₂.reflClosure) :
    ¬ IsDefinableIn sem V P (minimalOrderFrameClass.{u} O) := by
  rcases hO with rfl | rfl | rfl
  · exact not_isDefinableIn_of_witness_zero F₁.reflClosure F₂.reflClosure
      (mem_minimalOrderFrameClass_ulift (F₁.reflClosure_isOfOrderType_PRE hO₁)
        (F₁.reflClosure_isMinimal_iff.mpr hM₁))
      (mem_minimalOrderFrameClass_ulift (F₂.reflClosure_isOfOrderType_PRE hO₂)
        (F₂.reflClosure_isMinimal_iff.mpr hM₂))
      ((F₁.reflClosure_satisfiesFuncProp_iff P).mpr hP₁)
      (mt (F₂.reflClosure_satisfiesFuncProp_iff P).mp hP₂)
      hvalRC
  · exact not_isDefinableIn_of_witness_zero F₁ F₂
      (mem_minimalOrderFrameClass_ulift hO₁ hM₁)
      (mem_minimalOrderFrameClass_ulift hO₂ hM₂)
      hP₁ hP₂ hval
  · exact not_isDefinableIn_of_witness_zero F₁.reflClosure F₂.reflClosure
      (mem_minimalOrderFrameClass_ulift (F₁.reflClosure_isOfOrderType_PO hO₁)
        (F₁.reflClosure_isMinimal_iff.mpr hM₁))
      (mem_minimalOrderFrameClass_ulift (F₂.reflClosure_isOfOrderType_PO hO₂)
        (F₂.reflClosure_isMinimal_iff.mpr hM₂))
      ((F₁.reflClosure_satisfiesFuncProp_iff P).mpr hP₁)
      (mt (F₂.reflClosure_satisfiesFuncProp_iff P).mp hP₂)
      hvalRC

private lemma not_isDefinableIn_standard_minimalOrderFrameClass_of_LO_pmorphism
    {V : Type*} {P : FuncProp} {O : OrderType}
    (hO : O = .PRE ∨ O = .PO ∨ O = .LO)
    {W₁ W₂ : Type} {F₁ : FunctionalFrame W₁} {F₂ : FunctionalFrame W₂}
    (pm : SurjectiveFramePMorphism F₁ F₂)
    (hO₁ : F₁.IsOfOrderType .LO) (hO₂ : F₂.IsOfOrderType .LO)
    (hM₁ : F₁.IsMinimal) (hM₂ : F₂.IsMinimal)
    (hP₁ : F₁.SatisfiesFuncProp P) (hP₂ : ¬ F₂.SatisfiesFuncProp P) :
    ¬ IsDefinableIn .standard V P (minimalOrderFrameClass.{u} O) :=
  not_isDefinableIn_of_witness_zero F₁ F₂
    (mem_minimalOrderFrameClass_ulift (isOfOrderType_of_LO hO₁ hO) hM₁)
    (mem_minimalOrderFrameClass_ulift (isOfOrderType_of_LO hO₂ hO) hM₂)
    hP₁ hP₂ (fun _ ↦ pm.validInFrame_standard)

/-! ### Preservation of Constancy by Surjective p-Morphisms -/

/-- Constancy of partial functions is preserved whenever $h_1$ maps $\mathrm{Dom}(f)$ onto
$\mathrm{Dom}(f')$ and $(h_1, h_2)$ commutes with $(f, f')$ on $\mathrm{Dom}(f)$. -/
theorem isConstantPFun_of_dom_surj_comm {P₁ P₂ P'₁ P'₂ : Type*}
    {f : P₁ →. P₂} {f' : P'₁ →. P'₂} (h₁ : P₁ → P'₁) (h₂ : P₂ → P'₂)
    (hdom : ∀ a' ∈ f'.Dom, ∃ a ∈ f.Dom, h₁ a = a')
    (hcomm : ∀ ⦃a : P₁⦄ ⦃b : P₂⦄, b ∈ f a → h₂ b ∈ f' (h₁ a))
    (hcon : IsConstantPFun f) :
    IsConstantPFun f' := by
  rw [isConstantPFun_iff] at hcon ⊢
  intro a'₁ a'₂ b'₁ b'₂ hb'₁ hb'₂
  rcases hdom a'₁ hb'₁.1 with ⟨a₁, ha₁, rfl⟩
  rcases hdom a'₂ hb'₂.1 with ⟨a₂, ha₂, rfl⟩
  have hb₁ : (f a₁).get ha₁ ∈ f a₁ := Part.get_mem ha₁
  have hb₂ : (f a₂).get ha₂ ∈ f a₂ := Part.get_mem ha₂
  have hEq : (f a₁).get ha₁ = (f a₂).get ha₂ := hcon hb₁ hb₂
  calc
    b'₁ = h₂ ((f a₁).get ha₁) := Part.mem_unique hb'₁ (hcomm hb₁)
    _ = h₂ ((f a₂).get ha₂) := congrArg h₂ hEq
    _ = b'₂ := Part.mem_unique (hcomm hb₂) hb'₂

/-- Constancy of partial functions is preserved under a pair of maps $(h_1, h_2)$ satisfying
$h_1(\mathrm{Dom}(f)) = \mathrm{Dom}(f')$ and $f'(h_1(t)) = h_2(f(t))$ for all
$t \in \mathrm{Dom}(f)$. -/
theorem isConstantPFun_of_surj_pmorphism {P₁ P₂ P'₁ P'₂ : Type*}
    {f : P₁ →. P₂} {f' : P'₁ →. P'₂} (h₁ : P₁ → P'₁) (h₂ : P₂ → P'₂)
    (hdom : h₁ '' f.Dom = f'.Dom)
    (hcomm : ∀ ⦃a : P₁⦄ ⦃b : P₂⦄, b ∈ f a → h₂ b ∈ f' (h₁ a))
    (hcon : IsConstantPFun f) :
    IsConstantPFun f' :=
  isConstantPFun_of_dom_surj_comm h₁ h₂
    (fun a' ha' ↦ by rwa [← hdom] at ha') hcomm hcon

/-- Any surjective frame p-morphism out of a functional frame with at most one active
accessibility function preserves the constancy property `.constancy`. -/
theorem SurjectiveFramePMorphism.satisfiesFuncProp_constancy_of_hasAtMostOneFunc
    {W₁ W₂ : Type u} {F₁ : FunctionalFrame W₁} {F₂ : FunctionalFrame W₂}
    (pm : SurjectiveFramePMorphism F₁ F₂)
    (h₁ : F₁.HasAtMostOneFunc)
    (hcon : F₁.SatisfiesFuncProp .constancy) :
    F₂.SatisfiesFuncProp .constancy := by
  rw [FunctionalFrame.satisfiesFuncProp_iff]
  intro w₂ w₂' _
  rw [FuncProp.holds_constancy, isConstantPFun_iff]
  intro a₂ b₂ u₂ v₂ hu₂ hv₂
  rcases pm.surj ⟨w₂, a₂⟩ with ⟨⟨x₁, t₁⟩, hc₁⟩
  rcases pm.surj ⟨w₂, b₂⟩ with ⟨⟨y₁, s₁⟩, hd₁⟩
  have hu₂' :
      (⟨w₂', u₂⟩ : F₂.Coord) ∈
        F₂.fwImage (pm.toFun ⟨x₁, t₁⟩).1 {(pm.toFun ⟨x₁, t₁⟩).2} := by
    rw [hc₁]
    exact F₂.mem_fwImage_singleton.mpr hu₂
  have hv₂' :
      (⟨w₂', v₂⟩ : F₂.Coord) ∈
        F₂.fwImage (pm.toFun ⟨y₁, s₁⟩).1 {(pm.toFun ⟨y₁, s₁⟩).2} := by
    rw [hd₁]
    exact F₂.mem_fwImage_singleton.mpr hv₂
  rcases pm.back_func hu₂' with ⟨⟨x₁', r₁⟩, hr₁, hpm_r₁⟩
  rcases pm.back_func hv₂' with ⟨⟨y₁', q₁⟩, hq₁, hpm_q₁⟩
  have hr₁_mem : r₁ ∈ F₁.func x₁ x₁' t₁ := F₁.mem_fwImage_singleton.mp hr₁
  have hq₁_mem : q₁ ∈ F₁.func y₁ y₁' s₁ := F₁.mem_fwImage_singleton.mp hq₁
  rcases F₁.hasAtMostOneFunc_iff.mp h₁ ⟨t₁, hr₁_mem.1⟩ ⟨s₁, hq₁_mem.1⟩ with ⟨rfl, rfl⟩
  have hcon_x : IsConstantPFun (F₁.func x₁ x₁') := by
    have h := FunctionalFrame.satisfiesFuncProp_iff.mp hcon x₁ x₁' ⟨t₁, hr₁_mem.1⟩
    rwa [FuncProp.holds_constancy] at h
  have hrq : r₁ = q₁ := isConstantPFun_iff.mp hcon_x hr₁_mem hq₁_mem
  subst hrq
  have hEq : (⟨w₂', u₂⟩ : F₂.Coord) = ⟨w₂', v₂⟩ := hpm_r₁.symm.trans hpm_q₁
  exact eq_of_heq (Sigma.mk.inj_iff.mp hEq).2

/-- Surjective frame p-morphisms preserve constancy out of any minimal functional frame. -/
theorem SurjectiveFramePMorphism.satisfiesFuncProp_constancy_of_isMinimal
    {W₁ W₂ : Type u} {F₁ : FunctionalFrame W₁} {F₂ : FunctionalFrame W₂}
    (pm : SurjectiveFramePMorphism F₁ F₂)
    (hM₁ : F₁.IsMinimal)
    (hcon : F₁.SatisfiesFuncProp .constancy) :
    F₂.SatisfiesFuncProp .constancy :=
  pm.satisfiesFuncProp_constancy_of_hasAtMostOneFunc (F₁.isMinimal_iff.mp hM₁).2 hcon

/-! ### Constancy Valuation-Transfer Counterexample in Minimal Non-Linear Orders -/

/-- Minimal 2-flow $\mathsf{sPRE}$ source frame $\Sigma$ for constancy undefinability:
$T_0 = \mathrm{Fin}\ 2 = \{1_w, 2_w\}$, $T_1 = \mathrm{Unit} = \{3_v\}$, empty temporal relations,
and constant total map $f_{01}(0) = (), f_{01}(1) = ()$. -/
abbrev constancyMinSrc : FunctionalFrame (Fin 2) where
  nonempty_W := ⟨0⟩
  T
    | ⟨0, _⟩ => Fin 2
    | ⟨_ + 1, _⟩ => Unit
  nonempty_T
    | ⟨0, _⟩ => ⟨0⟩
    | ⟨_ + 1, _⟩ => ⟨()⟩
  R _ _ _ := False
  func
    | ⟨0, _⟩, ⟨_ + 1, _⟩ => fun _ ↦ Part.some ()
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ ↦ Part.none
    | ⟨_ + 1, _⟩, _ => fun _ ↦ Part.none

/-- Minimal 2-flow $\mathsf{sPRE}$ target frame $\Sigma'$ for constancy undefinability:
$T'_0 = \mathrm{Fin}\ 2 = \{4_{w'}, 5_{w'}\}$, $T'_1 = \mathrm{Fin}\ 2 = \{6_{v'}, 7_{v'}\}$,
empty temporal relations, and non-constant bijection $f'_{01}(0) = 0, f'_{01}(1) = 1$. -/
abbrev constancyMinTgt : FunctionalFrame (Fin 2) where
  nonempty_W := ⟨0⟩
  T _ := Fin 2
  nonempty_T _ := ⟨0⟩
  R _ _ _ := False
  func
    | ⟨0, _⟩, ⟨_ + 1, _⟩ => fun t ↦ Part.some t
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ ↦ Part.none
    | ⟨_ + 1, _⟩, _ => fun _ ↦ Part.none

/-- `constancyMinSrc` belongs to the strict preorder class $\mathsf{sPRE}$. -/
theorem constancyMinSrc_isOfOrderType_sPRE : constancyMinSrc.IsOfOrderType .sPRE :=
  fun _ ↦ isStrictPreorderRel_false

/-- `constancyMinSrc` is a minimal functional frame ($|W| \le 2$ and $|\mathcal{F}| \le 1$). -/
theorem constancyMinSrc_isMinimal : constancyMinSrc.IsMinimal := by
  refine isMinimal_of_fin2_single constancyMinSrc ?_
  rintro ⟨_ | n, hn⟩ ⟨_ | m, hm⟩ h _
  · rfl
  · obtain rfl : m = 0 := by omega
    exact False.elim (h ⟨rfl, rfl⟩)
  · rfl
  · rfl

/-- `constancyMinSrc` satisfies constancy (`.constancy`). -/
theorem constancyMinSrc_satisfiesFuncProp_constancy :
    constancyMinSrc.SatisfiesFuncProp .constancy := by
  rw [FunctionalFrame.satisfiesFuncProp_iff]
  rintro ⟨_ | n, hn⟩ ⟨_ | m, hm⟩ _ <;>
    rw [FuncProp.holds_constancy, isConstantPFun_iff] <;>
    intro _ _ b₁ b₂ hb₁ _
  · exact False.elim (Part.notMem_none _ hb₁)
  · exact Subsingleton.elim b₁ b₂
  · exact False.elim (Part.notMem_none _ hb₁)
  · exact False.elim (Part.notMem_none _ hb₁)

/-- `constancyMinTgt` belongs to the strict preorder class $\mathsf{sPRE}$. -/
theorem constancyMinTgt_isOfOrderType_sPRE : constancyMinTgt.IsOfOrderType .sPRE :=
  fun _ ↦ isStrictPreorderRel_false

/-- `constancyMinTgt` is a minimal functional frame ($|W| \le 2$ and $|\mathcal{F}| \le 1$). -/
theorem constancyMinTgt_isMinimal : constancyMinTgt.IsMinimal := by
  refine isMinimal_of_fin2_single constancyMinTgt ?_
  rintro ⟨_ | n, hn⟩ ⟨_ | m, hm⟩ h _
  · rfl
  · obtain rfl : m = 0 := by omega
    exact False.elim (h ⟨rfl, rfl⟩)
  · rfl
  · rfl

/-- `constancyMinTgt` does not satisfy constancy (`f'_{01}(0) = 0 ≠ 1 = f'_{01}(1)`). -/
theorem not_constancyMinTgt_satisfiesFuncProp_constancy :
    ¬ constancyMinTgt.SatisfiesFuncProp .constancy := by
  intro h
  have hcon := FunctionalFrame.satisfiesFuncProp_iff.mp h 0 1 ⟨0, trivial⟩
  rw [FuncProp.holds_constancy, isConstantPFun_iff] at hcon
  have hEq : (0 : Fin 2) = 1 :=
    hcon (Part.mem_some_iff.mpr rfl : (0 : Fin 2) ∈ constancyMinTgt.func 0 1 0)
      (Part.mem_some_iff.mpr rfl : (1 : Fin 2) ∈ constancyMinTgt.func 0 1 1)
  exact absurd hEq (by decide)

/-- No surjective frame p-morphism exists from `constancyMinSrc` to `constancyMinTgt`. -/
theorem isEmpty_surjectiveFramePMorphism_constancyMin :
    IsEmpty (SurjectiveFramePMorphism constancyMinSrc constancyMinTgt) :=
  ⟨fun pm ↦ not_constancyMinTgt_satisfiesFuncProp_constancy
    (pm.satisfiesFuncProp_constancy_of_isMinimal constancyMinSrc_isMinimal
      constancyMinSrc_satisfiesFuncProp_constancy)⟩

/-- Three-case pointwise valuation transfer from a valuation `val'` on `constancyMinTgt` at a
falsifying coordinate `x'` to a valuation on `constancyMinSrc`:
- if `x' = ⟨0, 0⟩` ($4_{w'}$): $1_w \in h(p) \iff 4_{w'} \in h'(p)$ and
  $3_v \in h(p) \iff 6_{v'} \in h'(p)$;
- if `x' = ⟨0, 1⟩` ($5_{w'}$): $1_w \in h(p) \iff 5_{w'} \in h'(p)$ and
  $3_v \in h(p) \iff 7_{v'} \in h'(p)$;
- if `x' = ⟨1, b⟩` ($6_{v'}$ or $7_{v'}$): $3_v \in h(p) \iff x' \in h'(p)$. -/
def constancyTransferVal {V : Type*} (val' : V → Set constancyMinTgt.Coord)
    (x' : constancyMinTgt.Coord) (p : V) : Set constancyMinSrc.Coord :=
  match x' with
  | ⟨⟨0, _⟩, ⟨0, _⟩⟩ =>
      {c | (c = ⟨0, (0 : Fin 2)⟩ ∧ (⟨0, (0 : Fin 2)⟩ : constancyMinTgt.Coord) ∈ val' p) ∨
           (c = ⟨1, ()⟩ ∧ (⟨1, (0 : Fin 2)⟩ : constancyMinTgt.Coord) ∈ val' p)}
  | ⟨⟨0, _⟩, ⟨_ + 1, _⟩⟩ =>
      {c | (c = ⟨0, (0 : Fin 2)⟩ ∧ (⟨0, (1 : Fin 2)⟩ : constancyMinTgt.Coord) ∈ val' p) ∨
           (c = ⟨1, ()⟩ ∧ (⟨1, (1 : Fin 2)⟩ : constancyMinTgt.Coord) ∈ val' p)}
  | ⟨⟨_ + 1, _⟩, b⟩ =>
      {c | c = ⟨1, ()⟩ ∧ (⟨1, b⟩ : constancyMinTgt.Coord) ∈ val' p}

private lemma constancyMinSrc_fwImage_zero (t : Fin 2) :
    constancyMinSrc.fwImage 0 {t} = {⟨1, ()⟩} := by
  ext ⟨⟨_ | n, hn⟩, u⟩
  · rw [constancyMinSrc.mem_fwImage_singleton, mem_singleton_iff]
    exact ⟨fun h ↦ False.elim (Part.notMem_none _ h),
      fun hEq ↦ absurd (congrArg (fun c ↦ c.1.val) hEq) Nat.zero_ne_one⟩
  · obtain rfl : n = 0 := by omega
    cases u
    rw [constancyMinSrc.mem_fwImage_singleton, mem_singleton_iff]
    exact ⟨fun _ ↦ rfl, fun _ ↦ Part.mem_some_iff.mpr rfl⟩

private lemma constancyMinSrc_fwImage_one :
    constancyMinSrc.fwImage 1 {()} = ∅ := by
  ext ⟨⟨_ | n, hn⟩, u⟩ <;>
    rw [constancyMinSrc.mem_fwImage_singleton, mem_empty_iff_false] <;>
    exact ⟨Part.notMem_none _, False.elim⟩

private lemma constancyMinTgt_fwImage_zero (a : Fin 2) :
    constancyMinTgt.fwImage 0 {a} = {⟨1, a⟩} := by
  ext ⟨⟨_ | n, hn⟩, u⟩
  · rw [constancyMinTgt.mem_fwImage_singleton, mem_singleton_iff]
    exact ⟨fun h ↦ False.elim (Part.notMem_none _ h),
      fun hEq ↦ absurd (congrArg (fun c ↦ c.1.val) hEq) Nat.zero_ne_one⟩
  · obtain rfl : n = 0 := by omega
    rw [constancyMinTgt.mem_fwImage_singleton, mem_singleton_iff, Sigma.mk.inj_iff, heq_eq_eq]
    exact ⟨fun h ↦ ⟨rfl, Part.mem_some_iff.mp h⟩, fun ⟨_, h⟩ ↦ Part.mem_some_iff.mpr h⟩

private lemma constancyMinTgt_fwImage_one (b : Fin 2) :
    constancyMinTgt.fwImage 1 {b} = ∅ := by
  ext ⟨⟨_ | n, hn⟩, u⟩ <;>
    rw [constancyMinTgt.mem_fwImage_singleton, mem_empty_iff_false] <;>
    exact ⟨Part.notMem_none _, False.elim⟩

private lemma relImage_reflClosure_eq_singleton_of_empty {W : Type*} {F : FunctionalFrame W}
    (hempty : ∀ w t₁ t₂, ¬ F.R w t₁ t₂) (c : F.reflClosure.Coord) :
    relImage F.reflClosure.coordRel c = {c} := by
  ext s
  change F.reflClosure.coordRel c s ↔ s = c
  rw [F.reflClosure_coordRel_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hR⟩ ↦ (hempty _ _ _ hR).elim) id, Or.inr⟩

private lemma relPreimage_reflClosure_eq_singleton_of_empty {W : Type*} {F : FunctionalFrame W}
    (hempty : ∀ w t₁ t₂, ¬ F.R w t₁ t₂) (c : F.reflClosure.Coord) :
    relPreimage F.reflClosure.coordRel c = {c} := by
  ext s
  change F.reflClosure.coordRel s c ↔ s = c
  rw [F.reflClosure_coordRel_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hR⟩ ↦ (hempty _ _ _ hR).elim) Eq.symm, fun h ↦ Or.inr h.symm⟩

private lemma constancyTransfer_truthSet_flow1_standard {V : Type*}
    (val' : V → Set constancyMinTgt.Coord) (x' : constancyMinTgt.Coord) (b : Fin 2)
    (hatom : ∀ p : V,
      (⟨1, ()⟩ : constancyMinSrc.Coord) ∈ constancyTransferVal val' x' p ↔
        (⟨1, b⟩ : constancyMinTgt.Coord) ∈ val' p)
    (A : Formula V) :
    ((⟨1, ()⟩ : constancyMinSrc.Coord) ∈
        A.truthSet .standard
          (⟨constancyTransferVal val' x'⟩ : FunctionalModel constancyMinSrc V) ↔
      (⟨1, b⟩ : constancyMinTgt.Coord) ∈
        A.truthSet .standard (⟨val'⟩ : FunctionalModel constancyMinTgt V)) := by
  induction A with
  | bot => exact Iff.rfl
  | var p => exact hatom p
  | imp B C ihB ihC =>
      change (_ ∉ _ ∨ _ ∈ _) ↔ (_ ∉ _ ∨ _ ∈ _)
      exact or_congr (not_congr ihB) ihC
  | box B _ =>
      change constancyMinSrc.fwImage 1 {()} ⊆ _ ↔ constancyMinTgt.fwImage 1 {b} ⊆ _
      rw [constancyMinSrc_fwImage_one, constancyMinTgt_fwImage_one]
      exact ⟨fun _ ↦ empty_subset _, fun _ ↦ empty_subset _⟩
  | G B _ =>
      rw [Formula.mem_truthSet_G_standard, Formula.mem_truthSet_G_standard]
      exact ⟨fun _ _ hR ↦ False.elim hR, fun _ _ hR ↦ False.elim hR⟩
  | H B _ =>
      rw [Formula.mem_truthSet_H_standard, Formula.mem_truthSet_H_standard]
      exact ⟨fun _ _ hR ↦ False.elim hR, fun _ _ hR ↦ False.elim hR⟩

private lemma constancyTransfer_truthSet_flow0_standard {V : Type*}
    (val' : V → Set constancyMinTgt.Coord) (x' : constancyMinTgt.Coord) (a : Fin 2)
    (hatom₀ : ∀ p : V,
      (⟨0, (0 : Fin 2)⟩ : constancyMinSrc.Coord) ∈ constancyTransferVal val' x' p ↔
        (⟨0, a⟩ : constancyMinTgt.Coord) ∈ val' p)
    (hatom₁ : ∀ p : V,
      (⟨1, ()⟩ : constancyMinSrc.Coord) ∈ constancyTransferVal val' x' p ↔
        (⟨1, a⟩ : constancyMinTgt.Coord) ∈ val' p)
    (A : Formula V) :
    ((⟨0, (0 : Fin 2)⟩ : constancyMinSrc.Coord) ∈
        A.truthSet .standard
          (⟨constancyTransferVal val' x'⟩ : FunctionalModel constancyMinSrc V) ↔
      (⟨0, a⟩ : constancyMinTgt.Coord) ∈
        A.truthSet .standard (⟨val'⟩ : FunctionalModel constancyMinTgt V)) := by
  induction A with
  | bot => exact Iff.rfl
  | var p => exact hatom₀ p
  | imp B C ihB ihC =>
      change (_ ∉ _ ∨ _ ∈ _) ↔ (_ ∉ _ ∨ _ ∈ _)
      exact or_congr (not_congr ihB) ihC
  | box B _ =>
      change constancyMinSrc.fwImage 0 {(0 : Fin 2)} ⊆ _ ↔ constancyMinTgt.fwImage 0 {a} ⊆ _
      rw [constancyMinSrc_fwImage_zero, constancyMinTgt_fwImage_zero,
        singleton_subset_iff, singleton_subset_iff]
      exact constancyTransfer_truthSet_flow1_standard val' x' a hatom₁ B
  | G B _ =>
      rw [Formula.mem_truthSet_G_standard, Formula.mem_truthSet_G_standard]
      exact ⟨fun _ _ hR ↦ False.elim hR, fun _ _ hR ↦ False.elim hR⟩
  | H B _ =>
      rw [Formula.mem_truthSet_H_standard, Formula.mem_truthSet_H_standard]
      exact ⟨fun _ _ hR ↦ False.elim hR, fun _ _ hR ↦ False.elim hR⟩

private lemma constancyTransfer_truthSet_flow1_reflClosure_standard {V : Type*}
    (val' : V → Set constancyMinTgt.Coord) (x' : constancyMinTgt.Coord) (b : Fin 2)
    (hatom : ∀ p : V,
      (⟨1, ()⟩ : constancyMinSrc.Coord) ∈ constancyTransferVal val' x' p ↔
        (⟨1, b⟩ : constancyMinTgt.Coord) ∈ val' p)
    (A : Formula V) :
    ((⟨1, ()⟩ : constancyMinSrc.reflClosure.Coord) ∈
        A.truthSet .standard
          (⟨(constancyTransferVal val' x' : V → Set constancyMinSrc.reflClosure.Coord)⟩ :
            FunctionalModel constancyMinSrc.reflClosure V) ↔
      (⟨1, b⟩ : constancyMinTgt.reflClosure.Coord) ∈
        A.truthSet .standard
          (⟨(val' : V → Set constancyMinTgt.reflClosure.Coord)⟩ :
            FunctionalModel constancyMinTgt.reflClosure V)) := by
  induction A with
  | bot => exact Iff.rfl
  | var p => exact hatom p
  | imp B C ihB ihC =>
      change (_ ∉ _ ∨ _ ∈ _) ↔ (_ ∉ _ ∨ _ ∈ _)
      exact or_congr (not_congr ihB) ihC
  | box B _ =>
      change constancyMinSrc.fwImage 1 {()} ⊆ _ ↔ constancyMinTgt.fwImage 1 {b} ⊆ _
      rw [constancyMinSrc_fwImage_one, constancyMinTgt_fwImage_one]
      exact ⟨fun _ ↦ empty_subset _, fun _ ↦ empty_subset _⟩
  | G B ih =>
      change relImage constancyMinSrc.reflClosure.coordRel ⟨1, ()⟩ ⊆ _ ↔
        relImage constancyMinTgt.reflClosure.coordRel ⟨1, b⟩ ⊆ _
      rw [relImage_reflClosure_eq_singleton_of_empty (fun _ _ _ h ↦ h),
        relImage_reflClosure_eq_singleton_of_empty (fun _ _ _ h ↦ h),
        singleton_subset_iff, singleton_subset_iff]
      exact ih
  | H B ih =>
      change relPreimage constancyMinSrc.reflClosure.coordRel ⟨1, ()⟩ ⊆ _ ↔
        relPreimage constancyMinTgt.reflClosure.coordRel ⟨1, b⟩ ⊆ _
      rw [relPreimage_reflClosure_eq_singleton_of_empty (fun _ _ _ h ↦ h),
        relPreimage_reflClosure_eq_singleton_of_empty (fun _ _ _ h ↦ h),
        singleton_subset_iff, singleton_subset_iff]
      exact ih

private lemma constancyTransfer_truthSet_flow0_reflClosure_standard {V : Type*}
    (val' : V → Set constancyMinTgt.Coord) (x' : constancyMinTgt.Coord) (a : Fin 2)
    (hatom₀ : ∀ p : V,
      (⟨0, (0 : Fin 2)⟩ : constancyMinSrc.Coord) ∈ constancyTransferVal val' x' p ↔
        (⟨0, a⟩ : constancyMinTgt.Coord) ∈ val' p)
    (hatom₁ : ∀ p : V,
      (⟨1, ()⟩ : constancyMinSrc.Coord) ∈ constancyTransferVal val' x' p ↔
        (⟨1, a⟩ : constancyMinTgt.Coord) ∈ val' p)
    (A : Formula V) :
    ((⟨0, (0 : Fin 2)⟩ : constancyMinSrc.reflClosure.Coord) ∈
        A.truthSet .standard
          (⟨(constancyTransferVal val' x' : V → Set constancyMinSrc.reflClosure.Coord)⟩ :
            FunctionalModel constancyMinSrc.reflClosure V) ↔
      (⟨0, a⟩ : constancyMinTgt.reflClosure.Coord) ∈
        A.truthSet .standard
          (⟨(val' : V → Set constancyMinTgt.reflClosure.Coord)⟩ :
            FunctionalModel constancyMinTgt.reflClosure V)) := by
  induction A with
  | bot => exact Iff.rfl
  | var p => exact hatom₀ p
  | imp B C ihB ihC =>
      change (_ ∉ _ ∨ _ ∈ _) ↔ (_ ∉ _ ∨ _ ∈ _)
      exact or_congr (not_congr ihB) ihC
  | box B _ =>
      change constancyMinSrc.fwImage 0 {(0 : Fin 2)} ⊆ _ ↔ constancyMinTgt.fwImage 0 {a} ⊆ _
      rw [constancyMinSrc_fwImage_zero, constancyMinTgt_fwImage_zero]
      exact ⟨fun h _ hc ↦ hc.symm ▸
          (constancyTransfer_truthSet_flow1_reflClosure_standard val' x' a hatom₁ B).mp (h rfl),
        fun h _ hc ↦ hc.symm ▸
          (constancyTransfer_truthSet_flow1_reflClosure_standard val' x' a hatom₁ B).mpr (h rfl)⟩
  | G B ih =>
      change relImage constancyMinSrc.reflClosure.coordRel ⟨0, (0 : Fin 2)⟩ ⊆ _ ↔
        relImage constancyMinTgt.reflClosure.coordRel ⟨0, a⟩ ⊆ _
      rw [relImage_reflClosure_eq_singleton_of_empty (fun _ _ _ h ↦ h),
        relImage_reflClosure_eq_singleton_of_empty (fun _ _ _ h ↦ h),
        singleton_subset_iff, singleton_subset_iff]
      exact ih
  | H B ih =>
      change relPreimage constancyMinSrc.reflClosure.coordRel ⟨0, (0 : Fin 2)⟩ ⊆ _ ↔
        relPreimage constancyMinTgt.reflClosure.coordRel ⟨0, a⟩ ⊆ _
      rw [relPreimage_reflClosure_eq_singleton_of_empty (fun _ _ _ h ↦ h),
        relPreimage_reflClosure_eq_singleton_of_empty (fun _ _ _ h ↦ h),
        singleton_subset_iff, singleton_subset_iff]
      exact ih

private lemma constancyTransfer_atoms_case0 {V : Type*}
    (val' : V → Set constancyMinTgt.Coord) :
    (∀ p : V,
      (⟨0, (0 : Fin 2)⟩ : constancyMinSrc.Coord) ∈
          constancyTransferVal val' ⟨0, (0 : Fin 2)⟩ p ↔
        (⟨0, (0 : Fin 2)⟩ : constancyMinTgt.Coord) ∈ val' p) ∧
    (∀ p : V,
      (⟨1, ()⟩ : constancyMinSrc.Coord) ∈
          constancyTransferVal val' ⟨0, (0 : Fin 2)⟩ p ↔
        (⟨1, (0 : Fin 2)⟩ : constancyMinTgt.Coord) ∈ val' p) := by
  refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · change (_ ∨ _) ↔ _
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨rfl, h⟩⟩
    rcases h with ⟨_, h⟩ | ⟨hEq, _⟩
    · exact h
    · exact absurd (congrArg Sigma.fst hEq) (by decide)
  · change (_ ∨ _) ↔ _
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨rfl, h⟩⟩
    rcases h with ⟨hEq, _⟩ | ⟨_, h⟩
    · exact absurd (congrArg Sigma.fst hEq) (by decide)
    · exact h

private lemma constancyTransfer_atoms_case1 {V : Type*}
    (val' : V → Set constancyMinTgt.Coord) :
    (∀ p : V,
      (⟨0, (0 : Fin 2)⟩ : constancyMinSrc.Coord) ∈
          constancyTransferVal val' ⟨0, (1 : Fin 2)⟩ p ↔
        (⟨0, (1 : Fin 2)⟩ : constancyMinTgt.Coord) ∈ val' p) ∧
    (∀ p : V,
      (⟨1, ()⟩ : constancyMinSrc.Coord) ∈
          constancyTransferVal val' ⟨0, (1 : Fin 2)⟩ p ↔
        (⟨1, (1 : Fin 2)⟩ : constancyMinTgt.Coord) ∈ val' p) := by
  refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · change (_ ∨ _) ↔ _
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨rfl, h⟩⟩
    rcases h with ⟨_, h⟩ | ⟨hEq, _⟩
    · exact h
    · exact absurd (congrArg Sigma.fst hEq) (by decide)
  · change (_ ∨ _) ↔ _
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨rfl, h⟩⟩
    rcases h with ⟨hEq, _⟩ | ⟨_, h⟩
    · exact absurd (congrArg Sigma.fst hEq) (by decide)
    · exact h

private lemma constancyTransfer_atoms_case2 {V : Type*}
    (val' : V → Set constancyMinTgt.Coord) (b : Fin 2) :
    ∀ p : V,
      (⟨1, ()⟩ : constancyMinSrc.Coord) ∈
          constancyTransferVal val' ⟨1, b⟩ p ↔
        (⟨1, b⟩ : constancyMinTgt.Coord) ∈ val' p := by
  intro p
  change (⟨1, ()⟩ : constancyMinSrc.Coord) = ⟨1, ()⟩ ∧ _ ↔ _
  simp

/-- Every formula valid in `constancyMinSrc` is valid in `constancyMinTgt` under both the standard
and strict temporal interpretations. -/
theorem validInFrame_constancyMinTgt_of_constancyMinSrc {V : Type*}
    (sem : TemporalSem) (A : Formula V)
    (hsrc : A.ValidInFrame sem constancyMinSrc) :
    A.ValidInFrame sem constancyMinTgt := by
  have hstd : A.ValidInFrame .standard constancyMinSrc →
      A.ValidInFrame .standard constancyMinTgt := by
    intro h
    rw [Formula.validInFrame_iff] at h ⊢
    rintro ⟨val'⟩ ⟨⟨_ | n, hn⟩, b⟩
    · rcases b with ⟨_ | m, hm⟩
      · rcases constancyTransfer_atoms_case0 val' with ⟨ha₀, ha₁⟩
        exact (constancyTransfer_truthSet_flow0_standard val' ⟨0, 0⟩ 0 ha₀ ha₁ A).mp
          (h ⟨constancyTransferVal val' ⟨0, 0⟩⟩ ⟨0, 0⟩)
      · obtain rfl : m = 0 := by omega
        rcases constancyTransfer_atoms_case1 val' with ⟨ha₀, ha₁⟩
        exact (constancyTransfer_truthSet_flow0_standard val' ⟨0, 1⟩ 1 ha₀ ha₁ A).mp
          (h ⟨constancyTransferVal val' ⟨0, 1⟩⟩ ⟨0, 0⟩)
    · obtain rfl : n = 0 := by omega
      exact (constancyTransfer_truthSet_flow1_standard val' ⟨1, b⟩ b
        (constancyTransfer_atoms_case2 val' b) A).mp
        (h ⟨constancyTransferVal val' ⟨1, b⟩⟩ ⟨1, ()⟩)
  cases sem
  · exact hstd hsrc
  · have hirrSrc : ∀ (w : Fin 2) (t : constancyMinSrc.T w), ¬ constancyMinSrc.R w t t :=
      fun _ _ h ↦ h
    have hirrTgt : ∀ (w : Fin 2) (t : constancyMinTgt.T w), ¬ constancyMinTgt.R w t t :=
      fun _ _ h ↦ h
    have hsrc_std : A.ValidInFrame .standard constancyMinSrc := by
      intro M
      change A.truthSet .standard M = univ
      rw [Formula.truthSet_standard_eq_strict_of_irrefl hirrSrc M A]
      exact hsrc M
    have htgt_std := hstd hsrc_std
    intro M'
    change A.truthSet .strict M' = univ
    rw [← Formula.truthSet_standard_eq_strict_of_irrefl hirrTgt M' A]
    exact htgt_std M'

/-- Every formula valid in `constancyMinSrc.reflClosure` is valid in `constancyMinTgt.reflClosure`
under both the standard and strict temporal interpretations. -/
theorem validInFrame_reflClosure_constancyMinTgt_of_constancyMinSrc {V : Type*}
    (sem : TemporalSem) (A : Formula V)
    (hsrc : A.ValidInFrame sem constancyMinSrc.reflClosure) :
    A.ValidInFrame sem constancyMinTgt.reflClosure := by
  cases sem
  · rw [Formula.validInFrame_iff] at hsrc ⊢
    rintro ⟨val'⟩ ⟨⟨_ | n, hn⟩, b⟩
    · rcases b with ⟨_ | m, hm⟩
      · rcases constancyTransfer_atoms_case0 val' with ⟨ha₀, ha₁⟩
        exact (constancyTransfer_truthSet_flow0_reflClosure_standard val' ⟨0, 0⟩ 0 ha₀ ha₁ A).mp
          (hsrc ⟨constancyTransferVal val' ⟨0, 0⟩⟩ ⟨0, (0 : Fin 2)⟩)
      · obtain rfl : m = 0 := by omega
        rcases constancyTransfer_atoms_case1 val' with ⟨ha₀, ha₁⟩
        exact (constancyTransfer_truthSet_flow0_reflClosure_standard val' ⟨0, 1⟩ 1 ha₀ ha₁ A).mp
          (hsrc ⟨constancyTransferVal val' ⟨0, 1⟩⟩ ⟨0, (0 : Fin 2)⟩)
    · obtain rfl : n = 0 := by omega
      exact (constancyTransfer_truthSet_flow1_reflClosure_standard val' ⟨1, b⟩ b
        (constancyTransfer_atoms_case2 val' b) A).mp
        (hsrc ⟨constancyTransferVal val' ⟨1, b⟩⟩ ⟨1, ()⟩)
  · rw [Formula.validInFrame_strict_reflClosure_iff] at hsrc ⊢
    exact validInFrame_constancyMinTgt_of_constancyMinSrc .strict A hsrc

/-- Constancy (`.constancy`) is undefinable in the minimal frame classes $\mathsf{PRE}^2$,
$\mathsf{sPRE}^2$, and $\mathsf{PO}^2$ under both the standard and strict temporal
interpretations. -/
theorem not_isDefinableIn_constancy_minimalOrderFrameClass {O : OrderType}
    (hO : O = .PRE ∨ O = .sPRE ∨ O = .PO) (sem : TemporalSem) (V : Type*) :
    ¬ IsDefinableIn sem V .constancy (minimalOrderFrameClass.{u} O) :=
  not_isDefinableIn_minimalOrderFrameClass_of_sPRE_witness hO
    constancyMinSrc constancyMinTgt
    constancyMinSrc_isOfOrderType_sPRE constancyMinTgt_isOfOrderType_sPRE
    constancyMinSrc_isMinimal constancyMinTgt_isMinimal
    constancyMinSrc_satisfiesFuncProp_constancy
    not_constancyMinTgt_satisfiesFuncProp_constancy
    (validInFrame_constancyMinTgt_of_constancyMinSrc sem)
    (validInFrame_reflClosure_constancyMinTgt_of_constancyMinSrc sem)

/-! ### Appendix A.3 Figure 6: Undefinability of Injectivity in $\mathsf{PRE}^2$,
$\mathsf{sPRE}^2$, and $\mathsf{PO}^2$ -/

/-- Single-flow minimal $\mathsf{sPRE}$ source frame $\Sigma$ with carrier `Fin 4`, empty temporal
relation, and injective partial function $0 \mapsto 2, 1 \mapsto 3$. -/
abbrev figInjSPRE2Src : FunctionalFrame Unit where
  nonempty_W := ⟨()⟩
  T _ := Fin 4
  nonempty_T _ := ⟨0⟩
  R _ _ _ := False
  func _ _
    | ⟨0, _⟩ => Part.some 2
    | ⟨1, _⟩ => Part.some 3
    | ⟨_ + 2, _⟩ => Part.none

/-- Single-flow minimal $\mathsf{sPRE}$ target frame $\Sigma'$ with carrier `Fin 3`, empty
temporal relation, and non-injective partial function $0 \mapsto 2, 1 \mapsto 2$. -/
abbrev figInjSPRE2Tgt : FunctionalFrame Unit where
  nonempty_W := ⟨()⟩
  T _ := Fin 3
  nonempty_T _ := ⟨0⟩
  R _ _ _ := False
  func _ _
    | ⟨0, _⟩ => Part.some 2
    | ⟨1, _⟩ => Part.some 2
    | ⟨_ + 2, _⟩ => Part.none

/-- Surjective frame p-morphism from `figInjSPRE2Src` to `figInjSPRE2Tgt` mapping
$0 \mapsto 0, 1 \mapsto 1, 2 \mapsto 2, 3 \mapsto 2$. -/
def figInjSPRE2PMorphism : SurjectiveFramePMorphism figInjSPRE2Src figInjSPRE2Tgt where
  toFun
    | ⟨(), ⟨0, _⟩⟩ => ⟨(), 0⟩
    | ⟨(), ⟨1, _⟩⟩ => ⟨(), 1⟩
    | ⟨(), ⟨_ + 2, _⟩⟩ => ⟨(), 2⟩
  surj := by
    rintro ⟨⟨⟩, ⟨_ | _ | n, hn⟩⟩
    · exact ⟨⟨(), 0⟩, rfl⟩
    · exact ⟨⟨(), 1⟩, rfl⟩
    · obtain rfl : n = 0 := by omega
      exact ⟨⟨(), 2⟩, rfl⟩
  map_rel := by rintro _ _ ⟨_, h⟩; exact h.elim
  back_rel := by rintro _ _ ⟨_, h⟩; exact h.elim
  back_rel_inv := by rintro _ _ ⟨_, h⟩; exact h.elim
  map_func := by
    rintro ⟨⟨⟩, ⟨_ | _ | n, hn⟩⟩ ⟨⟨⟩, s₁⟩ hs₁
    · have hs : s₁ = 2 := Part.mem_some_iff.mp (figInjSPRE2Src.mem_fwImage_singleton.mp hs₁)
      subst hs
      exact figInjSPRE2Tgt.mem_fwImage_singleton.mpr (Part.mem_some_iff.mpr rfl)
    · have hs : s₁ = 3 := Part.mem_some_iff.mp (figInjSPRE2Src.mem_fwImage_singleton.mp hs₁)
      subst hs
      exact figInjSPRE2Tgt.mem_fwImage_singleton.mpr (Part.mem_some_iff.mpr rfl)
    · exact False.elim (Part.notMem_none _ (figInjSPRE2Src.mem_fwImage_singleton.mp hs₁))
  back_func := by
    rintro ⟨⟨⟩, ⟨_ | _ | n, hn⟩⟩ ⟨⟨⟩, s₂⟩ hs₂
    · have hs : s₂ = 2 := Part.mem_some_iff.mp (figInjSPRE2Tgt.mem_fwImage_singleton.mp hs₂)
      subst hs
      exact ⟨⟨(), 2⟩, figInjSPRE2Src.mem_fwImage_singleton.mpr (Part.mem_some_iff.mpr rfl), rfl⟩
    · have hs : s₂ = 2 := Part.mem_some_iff.mp (figInjSPRE2Tgt.mem_fwImage_singleton.mp hs₂)
      subst hs
      exact ⟨⟨(), 3⟩, figInjSPRE2Src.mem_fwImage_singleton.mpr (Part.mem_some_iff.mpr rfl), rfl⟩
    · exact False.elim (Part.notMem_none _ (figInjSPRE2Tgt.mem_fwImage_singleton.mp hs₂))

/-- `figInjSPRE2Src` belongs to the strict preorder class $\mathsf{sPRE}$. -/
theorem figInjSPRE2Src_isOfOrderType_sPRE : figInjSPRE2Src.IsOfOrderType .sPRE :=
  fun _ ↦ isStrictPreorderRel_false

/-- `figInjSPRE2Src` is a minimal functional frame. -/
theorem figInjSPRE2Src_isMinimal : figInjSPRE2Src.IsMinimal :=
  isMinimal_of_unit figInjSPRE2Src

/-- `figInjSPRE2Src` satisfies injectivity (`.injectivity`). -/
theorem figInjSPRE2Src_satisfiesFuncProp_injectivity :
    figInjSPRE2Src.SatisfiesFuncProp .injectivity := by
  rw [FunctionalFrame.satisfiesFuncProp_iff]
  rintro ⟨⟩ ⟨⟩ _
  rw [FuncProp.holds_injectivity, isInjectivePFun_iff]
  rintro ⟨_ | _ | n, hn⟩ ⟨_ | _ | m, hm⟩ b hb₁ hb₂
  · rfl
  · have h₁ : b = 2 := Part.mem_some_iff.mp hb₁
    have h₂ : b = 3 := Part.mem_some_iff.mp hb₂
    exact absurd (h₁.symm.trans h₂) (by decide)
  · exact False.elim (Part.notMem_none _ hb₂)
  · have h₁ : b = 3 := Part.mem_some_iff.mp hb₁
    have h₂ : b = 2 := Part.mem_some_iff.mp hb₂
    exact absurd (h₁.symm.trans h₂) (by decide)
  · rfl
  · exact False.elim (Part.notMem_none _ hb₂)
  · exact False.elim (Part.notMem_none _ hb₁)
  · exact False.elim (Part.notMem_none _ hb₁)
  · exact False.elim (Part.notMem_none _ hb₁)

/-- `figInjSPRE2Tgt` belongs to the strict preorder class $\mathsf{sPRE}$. -/
theorem figInjSPRE2Tgt_isOfOrderType_sPRE : figInjSPRE2Tgt.IsOfOrderType .sPRE :=
  fun _ ↦ isStrictPreorderRel_false

/-- `figInjSPRE2Tgt` is a minimal functional frame. -/
theorem figInjSPRE2Tgt_isMinimal : figInjSPRE2Tgt.IsMinimal :=
  isMinimal_of_unit figInjSPRE2Tgt

/-- `figInjSPRE2Tgt` does not satisfy injectivity (`0 ↦ 2` and `1 ↦ 2`). -/
theorem not_figInjSPRE2Tgt_satisfiesFuncProp_injectivity :
    ¬ figInjSPRE2Tgt.SatisfiesFuncProp .injectivity := by
  intro h
  have hinj := FunctionalFrame.satisfiesFuncProp_iff.mp h () () ⟨0, trivial⟩
  rw [FuncProp.holds_injectivity, isInjectivePFun_iff] at hinj
  have hEq : (0 : Fin 3) = 1 :=
    hinj (Part.mem_some_iff.mpr rfl : (2 : Fin 3) ∈ figInjSPRE2Tgt.func () () 0)
      (Part.mem_some_iff.mpr rfl : (2 : Fin 3) ∈ figInjSPRE2Tgt.func () () 1)
  exact absurd hEq (by decide)

/-- Injectivity (`.injectivity`) is undefinable in the minimal frame classes $\mathsf{PRE}^2$,
$\mathsf{sPRE}^2$, and $\mathsf{PO}^2$ under both the standard and strict temporal
interpretations. -/
theorem not_isDefinableIn_injectivity_minimalOrderFrameClass {O : OrderType}
    (hO : O = .PRE ∨ O = .sPRE ∨ O = .PO) (sem : TemporalSem) (V : Type*) :
    ¬ IsDefinableIn sem V .injectivity (minimalOrderFrameClass.{u} O) :=
  not_isDefinableIn_minimalOrderFrameClass_of_sPRE_witness hO
    figInjSPRE2Src figInjSPRE2Tgt
    figInjSPRE2Src_isOfOrderType_sPRE figInjSPRE2Tgt_isOfOrderType_sPRE
    figInjSPRE2Src_isMinimal figInjSPRE2Tgt_isMinimal
    figInjSPRE2Src_satisfiesFuncProp_injectivity
    not_figInjSPRE2Tgt_satisfiesFuncProp_injectivity
    (fun _ ↦ figInjSPRE2PMorphism.validInFrame_of_irrefl (fun _ _ h ↦ h) (fun _ _ h ↦ h) sem)
    (fun _ ↦ figInjSPRE2PMorphism.validInFrame_reflClosure_of_irrefl
      (fun _ _ h ↦ h) (fun _ _ h ↦ h) sem)

/-! ### Appendix A.3 Figure 7: Undefinability of Injectivity and Strict Monotonicity in Reflexive
Minimal Orders under Standard Semantics -/

/-- Two-flow minimal $\mathsf{LO}$ source frame $\Sigma$ with $T_0 = \mathrm{Fin}\ 2$,
$T_1 = \mathrm{Fin}\ 2$ ordered by `· ≤ ·`, and strictly increasing bijection
$f_{01}(0) = 0, f_{01}(1) = 1$. -/
abbrev figInjReflSrc : FunctionalFrame (Fin 2) where
  nonempty_W := ⟨0⟩
  T _ := Fin 2
  nonempty_T _ := ⟨0⟩
  R _ := (· ≤ ·)
  func
    | ⟨0, _⟩, ⟨_ + 1, _⟩ => fun t ↦ Part.some t
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ ↦ Part.none
    | ⟨_ + 1, _⟩, _ => fun _ ↦ Part.none

/-- Two-flow minimal $\mathsf{LO}$ target frame $\Sigma'$ with $T'_0 = \mathrm{Fin}\ 2$ ordered by
`· ≤ ·`, $T'_1 = \mathrm{Unit}$ with reflexive relation, and constant total map
$f'_{01}(0) = (), f'_{01}(1) = ()$. -/
abbrev figInjReflTgt : FunctionalFrame (Fin 2) where
  nonempty_W := ⟨0⟩
  T
    | ⟨0, _⟩ => Fin 2
    | ⟨_ + 1, _⟩ => Unit
  nonempty_T
    | ⟨0, _⟩ => ⟨0⟩
    | ⟨_ + 1, _⟩ => ⟨()⟩
  R
    | ⟨0, _⟩ => (· ≤ ·)
    | ⟨_ + 1, _⟩ => fun _ _ ↦ True
  func
    | ⟨0, _⟩, ⟨_ + 1, _⟩ => fun _ ↦ Part.some ()
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ ↦ Part.none
    | ⟨_ + 1, _⟩, _ => fun _ ↦ Part.none

/-- Surjective frame p-morphism from `figInjReflSrc` to `figInjReflTgt` acting as the identity on
flow `0` and collapsing flow `1` onto `()`. -/
def figInjReflPMorphism : SurjectiveFramePMorphism figInjReflSrc figInjReflTgt where
  toFun
    | ⟨⟨0, _⟩, t⟩ => ⟨0, t⟩
    | ⟨⟨_ + 1, _⟩, _⟩ => ⟨1, ()⟩
  surj := by
    rintro ⟨⟨_ | n, hn⟩, t⟩
    · exact ⟨⟨0, t⟩, rfl⟩
    · obtain rfl : n = 0 := by omega
      cases t
      exact ⟨⟨1, 0⟩, rfl⟩
  map_rel := by
    rintro ⟨⟨_ | n, hn⟩, t₁⟩ ⟨w₂, t₂⟩ ⟨hEq, hR⟩
    · cases hEq
      exact ⟨rfl, hR⟩
    · cases hEq
      exact ⟨rfl, trivial⟩
  back_rel := by
    rintro ⟨⟨_ | n, hn⟩, t₁⟩ ⟨w₂, s₂⟩ ⟨hEq, hR⟩
    · cases hEq
      exact ⟨⟨0, s₂⟩, ⟨rfl, hR⟩, rfl⟩
    · cases hEq
      cases s₂
      exact ⟨⟨⟨n + 1, hn⟩, t₁⟩, ⟨rfl, le_refl t₁⟩, rfl⟩
  back_rel_inv := by
    rintro ⟨⟨_ | n, hn⟩, t₁⟩ ⟨w₂, s₂⟩ ⟨hEq, hR⟩
    · cases hEq
      exact ⟨⟨0, s₂⟩, ⟨rfl, hR⟩, rfl⟩
    · cases hEq
      cases s₂
      exact ⟨⟨⟨n + 1, hn⟩, t₁⟩, ⟨rfl, le_refl t₁⟩, rfl⟩
  map_func := by
    rintro ⟨⟨_ | n, hn⟩, t₁⟩ ⟨⟨_ | m, hm⟩, s₁⟩ hs₁
    · exact False.elim (Part.notMem_none _ (figInjReflSrc.mem_fwImage_singleton.mp hs₁))
    · exact figInjReflTgt.mem_fwImage_singleton.mpr (Part.mem_some_iff.mpr rfl)
    · exact False.elim (Part.notMem_none _ (figInjReflSrc.mem_fwImage_singleton.mp hs₁))
    · exact False.elim (Part.notMem_none _ (figInjReflSrc.mem_fwImage_singleton.mp hs₁))
  back_func := by
    rintro ⟨⟨_ | n, hn⟩, t₁⟩ ⟨⟨_ | m, hm⟩, s₂⟩ hs₂
    · exact False.elim (Part.notMem_none _ (figInjReflTgt.mem_fwImage_singleton.mp hs₂))
    · obtain rfl : m = 0 := by omega
      cases s₂
      exact ⟨⟨1, t₁⟩, figInjReflSrc.mem_fwImage_singleton.mpr (Part.mem_some_iff.mpr rfl), rfl⟩
    · exact False.elim (Part.notMem_none _ (figInjReflTgt.mem_fwImage_singleton.mp hs₂))
    · exact False.elim (Part.notMem_none _ (figInjReflTgt.mem_fwImage_singleton.mp hs₂))

/-- `figInjReflSrc` belongs to the linear order class $\mathsf{LO}$. -/
theorem figInjReflSrc_isOfOrderType_LO : figInjReflSrc.IsOfOrderType .LO := by
  rw [FunctionalFrame.isOfOrderType_iff]
  intro _
  exact isLinearOrderRel_le

/-- `figInjReflSrc` is a minimal functional frame. -/
theorem figInjReflSrc_isMinimal : figInjReflSrc.IsMinimal := by
  refine isMinimal_of_fin2_single figInjReflSrc ?_
  rintro ⟨_ | n, hn⟩ ⟨_ | m, hm⟩ h _
  · rfl
  · obtain rfl : m = 0 := by omega
    exact False.elim (h ⟨rfl, rfl⟩)
  · rfl
  · rfl

/-- `figInjReflSrc` satisfies injectivity (`.injectivity`). -/
theorem figInjReflSrc_satisfiesFuncProp_injectivity :
    figInjReflSrc.SatisfiesFuncProp .injectivity := by
  rw [FunctionalFrame.satisfiesFuncProp_iff]
  rintro ⟨_ | n, hn⟩ ⟨_ | m, hm⟩ _ <;>
    rw [FuncProp.holds_injectivity, isInjectivePFun_iff] <;>
    intro a₁ a₂ b hb₁ hb₂
  · exact False.elim (Part.notMem_none _ hb₁)
  · exact (Part.mem_some_iff.mp hb₁).symm.trans (Part.mem_some_iff.mp hb₂)
  · exact False.elim (Part.notMem_none _ hb₁)
  · exact False.elim (Part.notMem_none _ hb₁)

/-- `figInjReflSrc` satisfies strict monotonicity (`.strictMonotonicity`). -/
theorem figInjReflSrc_satisfiesFuncProp_strictMonotonicity :
    figInjReflSrc.SatisfiesFuncProp .strictMonotonicity := by
  rw [FunctionalFrame.satisfiesFuncProp_iff]
  rintro ⟨_ | n, hn⟩ ⟨_ | m, hm⟩ _ <;>
    rw [FuncProp.holds_strictMonotonicity, isStrictlyIncreasingPFun_iff] <;>
    intro a₁ a₂ b₁ b₂ hb₁ hb₂ ha₂
  · exact False.elim (Part.notMem_none _ hb₁)
  · have h₁ : b₁ = a₁ := Part.mem_some_iff.mp hb₁
    have h₂ : b₂ = a₂ := Part.mem_some_iff.mp hb₂
    subst h₁ h₂
    exact ha₂
  · exact False.elim (Part.notMem_none _ hb₁)
  · exact False.elim (Part.notMem_none _ hb₁)

/-- `figInjReflTgt` belongs to the linear order class $\mathsf{LO}$. -/
theorem figInjReflTgt_isOfOrderType_LO : figInjReflTgt.IsOfOrderType .LO := by
  rw [FunctionalFrame.isOfOrderType_iff]
  rintro ⟨_ | n, hn⟩
  · exact isLinearOrderRel_le
  · exact isLinearOrderRel_unit_true

/-- `figInjReflTgt` is a minimal functional frame. -/
theorem figInjReflTgt_isMinimal : figInjReflTgt.IsMinimal := by
  refine isMinimal_of_fin2_single figInjReflTgt ?_
  rintro ⟨_ | n, hn⟩ ⟨_ | m, hm⟩ h _
  · rfl
  · obtain rfl : m = 0 := by omega
    exact False.elim (h ⟨rfl, rfl⟩)
  · rfl
  · rfl

/-- `figInjReflTgt` does not satisfy injectivity (`0 ↦ ()` and `1 ↦ ()`). -/
theorem not_figInjReflTgt_satisfiesFuncProp_injectivity :
    ¬ figInjReflTgt.SatisfiesFuncProp .injectivity := by
  intro h
  have hinj := FunctionalFrame.satisfiesFuncProp_iff.mp h 0 1 ⟨0, trivial⟩
  rw [FuncProp.holds_injectivity, isInjectivePFun_iff] at hinj
  have hEq : (0 : Fin 2) = 1 :=
    hinj (Part.mem_some_iff.mpr rfl : () ∈ figInjReflTgt.func 0 1 0)
      (Part.mem_some_iff.mpr rfl : () ∈ figInjReflTgt.func 0 1 1)
  exact absurd hEq (by decide)

/-- `figInjReflTgt` does not satisfy strict monotonicity (`0 < 1` maps to `() = ()`). -/
theorem not_figInjReflTgt_satisfiesFuncProp_strictMonotonicity :
    ¬ figInjReflTgt.SatisfiesFuncProp .strictMonotonicity := by
  intro h
  have hinc := FunctionalFrame.satisfiesFuncProp_iff.mp h 0 1 ⟨0, trivial⟩
  rw [FuncProp.holds_strictMonotonicity, isStrictlyIncreasingPFun_iff] at hinc
  have ha : (1 : Fin 2) ∈ strictSucc (figInjReflTgt.R 0) 0 := by
    rw [mem_strictSucc]
    decide
  have hb := hinc (Part.mem_some_iff.mpr rfl : () ∈ figInjReflTgt.func 0 1 0)
    (Part.mem_some_iff.mpr rfl : () ∈ figInjReflTgt.func 0 1 1) ha
  exact hb.2 rfl

/-- Injectivity (`.injectivity`) is undefinable in the minimal linear order class $\mathsf{LO}^2$
under the standard temporal interpretation. -/
theorem not_isDefinableIn_standard_injectivity_minimalOrderFrameClass_LO (V : Type*) :
    ¬ IsDefinableIn .standard V .injectivity (minimalOrderFrameClass.{u} .LO) :=
  not_isDefinableIn_standard_minimalOrderFrameClass_of_LO_pmorphism (Or.inr (Or.inr rfl))
    figInjReflPMorphism
    figInjReflSrc_isOfOrderType_LO figInjReflTgt_isOfOrderType_LO
    figInjReflSrc_isMinimal figInjReflTgt_isMinimal
    figInjReflSrc_satisfiesFuncProp_injectivity
    not_figInjReflTgt_satisfiesFuncProp_injectivity

/-- Strict monotonicity (`.strictMonotonicity`) is undefinable in the minimal reflexive order
classes $\mathsf{PRE}^2$, $\mathsf{PO}^2$, and $\mathsf{LO}^2$ under the standard temporal
interpretation. -/
theorem not_isDefinableIn_standard_strictMonotonicity_minimalOrderFrameClass {O : OrderType}
    (hO : O = .PRE ∨ O = .PO ∨ O = .LO) (V : Type*) :
    ¬ IsDefinableIn .standard V .strictMonotonicity (minimalOrderFrameClass.{u} O) :=
  not_isDefinableIn_standard_minimalOrderFrameClass_of_LO_pmorphism hO
    figInjReflPMorphism
    figInjReflSrc_isOfOrderType_LO figInjReflTgt_isOfOrderType_LO
    figInjReflSrc_isMinimal figInjReflTgt_isMinimal
    figInjReflSrc_satisfiesFuncProp_strictMonotonicity
    not_figInjReflTgt_satisfiesFuncProp_strictMonotonicity

/-! ### Appendix A.3 Figure 8: Undefinability of Strict Antitonicity in Reflexive Minimal Orders
under Standard Semantics -/

/-- Two-flow minimal $\mathsf{LO}$ source frame $\Sigma$ with $T_0 = \mathrm{Fin}\ 2$,
$T_1 = \mathrm{Fin}\ 2$ ordered by `· ≤ ·`, and strictly decreasing bijection
$f_{01}(0) = 1, f_{01}(1) = 0$. -/
abbrev figStrDecReflSrc : FunctionalFrame (Fin 2) where
  nonempty_W := ⟨0⟩
  T _ := Fin 2
  nonempty_T _ := ⟨0⟩
  R _ := (· ≤ ·)
  func
    | ⟨0, _⟩, ⟨_ + 1, _⟩ => fun
        | ⟨0, _⟩ => Part.some 1
        | ⟨_ + 1, _⟩ => Part.some 0
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ ↦ Part.none
    | ⟨_ + 1, _⟩, _ => fun _ ↦ Part.none

/-- Surjective frame p-morphism from `figStrDecReflSrc` to `figInjReflTgt` acting as the identity
on flow `0` and collapsing flow `1` onto `()`. -/
def figStrDecReflPMorphism : SurjectiveFramePMorphism figStrDecReflSrc figInjReflTgt where
  toFun
    | ⟨⟨0, _⟩, t⟩ => ⟨0, t⟩
    | ⟨⟨_ + 1, _⟩, _⟩ => ⟨1, ()⟩
  surj := by
    rintro ⟨⟨_ | n, hn⟩, t⟩
    · exact ⟨⟨0, t⟩, rfl⟩
    · obtain rfl : n = 0 := by omega
      cases t
      exact ⟨⟨1, 0⟩, rfl⟩
  map_rel := by
    rintro ⟨⟨_ | n, hn⟩, t₁⟩ ⟨w₂, t₂⟩ ⟨hEq, hR⟩
    · cases hEq
      exact ⟨rfl, hR⟩
    · cases hEq
      exact ⟨rfl, trivial⟩
  back_rel := by
    rintro ⟨⟨_ | n, hn⟩, t₁⟩ ⟨w₂, s₂⟩ ⟨hEq, hR⟩
    · cases hEq
      exact ⟨⟨0, s₂⟩, ⟨rfl, hR⟩, rfl⟩
    · cases hEq
      cases s₂
      exact ⟨⟨⟨n + 1, hn⟩, t₁⟩, ⟨rfl, le_refl t₁⟩, rfl⟩
  back_rel_inv := by
    rintro ⟨⟨_ | n, hn⟩, t₁⟩ ⟨w₂, s₂⟩ ⟨hEq, hR⟩
    · cases hEq
      exact ⟨⟨0, s₂⟩, ⟨rfl, hR⟩, rfl⟩
    · cases hEq
      cases s₂
      exact ⟨⟨⟨n + 1, hn⟩, t₁⟩, ⟨rfl, le_refl t₁⟩, rfl⟩
  map_func := by
    rintro ⟨⟨_ | n, hn⟩, t₁⟩ ⟨⟨_ | m, hm⟩, s₁⟩ hs₁
    · exact False.elim (Part.notMem_none _ (figStrDecReflSrc.mem_fwImage_singleton.mp hs₁))
    · exact figInjReflTgt.mem_fwImage_singleton.mpr (Part.mem_some_iff.mpr rfl)
    · exact False.elim (Part.notMem_none _ (figStrDecReflSrc.mem_fwImage_singleton.mp hs₁))
    · exact False.elim (Part.notMem_none _ (figStrDecReflSrc.mem_fwImage_singleton.mp hs₁))
  back_func := by
    rintro ⟨⟨_ | n, hn⟩, ⟨_ | k, hk⟩⟩ ⟨⟨_ | m, hm⟩, s₂⟩ hs₂
    · exact False.elim (Part.notMem_none _ (figInjReflTgt.mem_fwImage_singleton.mp hs₂))
    · obtain rfl : m = 0 := by omega
      cases s₂
      exact ⟨⟨1, 1⟩, figStrDecReflSrc.mem_fwImage_singleton.mpr (Part.mem_some_iff.mpr rfl), rfl⟩
    · exact False.elim (Part.notMem_none _ (figInjReflTgt.mem_fwImage_singleton.mp hs₂))
    · obtain rfl : m = 0 := by omega
      cases s₂
      exact ⟨⟨1, 0⟩, figStrDecReflSrc.mem_fwImage_singleton.mpr (Part.mem_some_iff.mpr rfl), rfl⟩
    · exact False.elim (Part.notMem_none _ (figInjReflTgt.mem_fwImage_singleton.mp hs₂))
    · exact False.elim (Part.notMem_none _ (figInjReflTgt.mem_fwImage_singleton.mp hs₂))
    · exact False.elim (Part.notMem_none _ (figInjReflTgt.mem_fwImage_singleton.mp hs₂))
    · exact False.elim (Part.notMem_none _ (figInjReflTgt.mem_fwImage_singleton.mp hs₂))

/-- `figStrDecReflSrc` belongs to the linear order class $\mathsf{LO}$. -/
theorem figStrDecReflSrc_isOfOrderType_LO : figStrDecReflSrc.IsOfOrderType .LO := by
  rw [FunctionalFrame.isOfOrderType_iff]
  intro _
  exact isLinearOrderRel_le

/-- `figStrDecReflSrc` is a minimal functional frame. -/
theorem figStrDecReflSrc_isMinimal : figStrDecReflSrc.IsMinimal := by
  refine isMinimal_of_fin2_single figStrDecReflSrc ?_
  rintro ⟨_ | n, hn⟩ ⟨_ | m, hm⟩ h _
  · rfl
  · obtain rfl : m = 0 := by omega
    exact False.elim (h ⟨rfl, rfl⟩)
  · rfl
  · rfl

/-- `figStrDecReflSrc` satisfies strict antitonicity (`.strictAntitonicity`). -/
theorem figStrDecReflSrc_satisfiesFuncProp_strictAntitonicity :
    figStrDecReflSrc.SatisfiesFuncProp .strictAntitonicity := by
  rw [FunctionalFrame.satisfiesFuncProp_iff]
  rintro ⟨_ | n, hn⟩ ⟨_ | m, hm⟩ _ <;>
    rw [FuncProp.holds_strictAntitonicity, isStrictlyDecreasingPFun_iff] <;>
    intro a₁ a₂ b₁ b₂ hb₁ hb₂ ha₂
  · exact False.elim (Part.notMem_none _ hb₁)
  · obtain rfl : m = 0 := by omega
    rcases a₁ with ⟨_ | k₁, hk₁⟩ <;> rcases a₂ with ⟨_ | k₂, hk₂⟩
    · exact False.elim (ha₂.2 rfl)
    · have hb₁' : b₁ = 1 := Part.mem_some_iff.mp hb₁
      have hb₂' : b₂ = 0 := Part.mem_some_iff.mp hb₂
      subst hb₁' hb₂'
      exact ⟨Nat.zero_le 1, fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)⟩
    · exfalso
      have hle : k₁ + 1 ≤ 0 := ha₂.1
      omega
    · obtain rfl : k₁ = 0 := by omega
      obtain rfl : k₂ = 0 := by omega
      exact False.elim (ha₂.2 rfl)
  · exact False.elim (Part.notMem_none _ hb₁)
  · exact False.elim (Part.notMem_none _ hb₁)

/-- `figInjReflTgt` does not satisfy strict antitonicity (`0 < 1` maps to `() = ()`). -/
theorem not_figInjReflTgt_satisfiesFuncProp_strictAntitonicity :
    ¬ figInjReflTgt.SatisfiesFuncProp .strictAntitonicity := by
  intro h
  have hdec := FunctionalFrame.satisfiesFuncProp_iff.mp h 0 1 ⟨0, trivial⟩
  rw [FuncProp.holds_strictAntitonicity, isStrictlyDecreasingPFun_iff] at hdec
  have ha : (1 : Fin 2) ∈ strictSucc (figInjReflTgt.R 0) 0 := by
    rw [mem_strictSucc]
    decide
  have hb := hdec (Part.mem_some_iff.mpr rfl : () ∈ figInjReflTgt.func 0 1 0)
    (Part.mem_some_iff.mpr rfl : () ∈ figInjReflTgt.func 0 1 1) ha
  exact hb.2 rfl

/-- Strict antitonicity (`.strictAntitonicity`) is undefinable in the minimal reflexive order
classes $\mathsf{PRE}^2$, $\mathsf{PO}^2$, and $\mathsf{LO}^2$ under the standard temporal
interpretation. -/
theorem not_isDefinableIn_standard_strictAntitonicity_minimalOrderFrameClass {O : OrderType}
    (hO : O = .PRE ∨ O = .PO ∨ O = .LO) (V : Type*) :
    ¬ IsDefinableIn .standard V .strictAntitonicity (minimalOrderFrameClass.{u} O) :=
  not_isDefinableIn_standard_minimalOrderFrameClass_of_LO_pmorphism hO
    figStrDecReflPMorphism
    figStrDecReflSrc_isOfOrderType_LO figInjReflTgt_isOfOrderType_LO
    figStrDecReflSrc_isMinimal figInjReflTgt_isMinimal
    figStrDecReflSrc_satisfiesFuncProp_strictAntitonicity
    not_figInjReflTgt_satisfiesFuncProp_strictAntitonicity

end Papers.arxiv_2607_01110
