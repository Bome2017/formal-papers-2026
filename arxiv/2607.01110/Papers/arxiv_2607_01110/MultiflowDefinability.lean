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
# Definability and Undefinability in the Multiflow Setting

This module formalizes the positive, negative, classification, and expressive-divergence results
of Section 3 (including Subsections 3.1 and 3.2) and Figures 1–5 of Appendix A.3 of Alfredo
Burrieza, *"Definability of Functional Properties in the Basic Modal-Temporal Language over Ordered
Frames"* (`arXiv:2607.01110v1`):

- **Positive definability of totality and surjectivity in $\mathsf{LO}$ and $\mathsf{sLO}$**:
  frame-validity equivalences for $(\mathit{Tot})$, $(\mathit{Tot})^\circ$, and $(\mathit{Surj})$
  under standard ($G, H$) and strict ($G^\ast, H^\ast$) temporal semantics, yielding definability
  in $\mathbb{K}^{\mathsf{O}}$ and in $\mathsf{O}^2$ for
  $\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$.
- **Undefinability counterexamples (Appendix A.3, Figures 1–5)**: finite `Type 0` frames and
  surjective frame p-morphisms lifted to universe `u` and transferred via Convention (RC) across
  Figures 1 (`figTotal*`), 2 (`figSurj*`), 3 (`figInj*`), 4 (`figInc*`), and 5 (`figDec*`).
- **Main Multiflow Classification (`isDefinableIn_orderFrameClass_iff`)**: under both standard and
  strict temporal semantics, $P$ is definable in $\mathbb{K}^{\mathsf{O}}$ iff
  $P \in \{\text{totality}, \text{surjectivity}\}$ and
  $\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$.
- **Expressive divergence (Section 3.1)**: neither $Gp$ (standard) nor $G^\ast p$ (strict) is
  expressible in the other semantics over purely temporal frames.

## Main declarations

- `Papers.arxiv_2607_01110.validInFrame_formTot_iff_satisfiesFuncProp_totality`,
  `Papers.arxiv_2607_01110.validInFrame_formTotCirc_standard_iff_satisfiesFuncProp_totality`,
  `Papers.arxiv_2607_01110.validInFrame_formSurj_iff_satisfiesFuncProp_surjectivity`
- `Papers.arxiv_2607_01110.not_isDefinableIn_totality_minimalOrderFrameClass`,
  `Papers.arxiv_2607_01110.not_isDefinableIn_surjectivity_minimalOrderFrameClass`,
  `Papers.arxiv_2607_01110.not_isDefinableIn_nonTotality_minimalOrderFrameClass`
- `Papers.arxiv_2607_01110.isDefinableIn_totality_orderFrameClass_iff`,
  `Papers.arxiv_2607_01110.isDefinableIn_surjectivity_orderFrameClass_iff`,
  `Papers.arxiv_2607_01110.not_isDefinableIn_orderFrameClass_of_ne`,
  `Papers.arxiv_2607_01110.isDefinableIn_orderFrameClass_iff`
- `Papers.arxiv_2607_01110.exists_formula_invariant_standard_strict`,
  `Papers.arxiv_2607_01110.not_exists_strict_equiv_standard_G`,
  `Papers.arxiv_2607_01110.not_exists_standard_equiv_strict_G`

## Source correspondence

- `Functional_definibilidad_ordered_frames.tex`:
  `\label{tot-surj}`, and Appendix A.3
  `\label{fig:total}`,
  `\label{fig:dec}`.

## Formalization Notes

- **Expressive divergence wording (`\label{thm:non-interdef}`, `arXiv:2607.01110v1`)**: The second
  sentence states *"Specifically, there is no formula that remains invariant when switching between
  the standard ($G, H$) and the strict ($G^\ast, H^\ast$) interpretations across all models."*
  Read literally over all formulas of $L_{T\times W}$, any temporal-free formula such as $\bot$ or
  an atom $p$ has identical truth sets under `.standard` and `.strict` in every functional model
  (`exists_formula_invariant_standard_strict`). Parts (i) and (ii) of the proof in
  `arXiv:2607.01110v1` establish the intended mutual non-reducibility of the temporal operators: no
  formula under `.strict` matches the `.standard` truth set of $Gp$ across purely temporal models
  (`not_exists_strict_equiv_standard_G`), and no formula under `.standard` matches the `.strict`
  truth set of $G^\ast p$ across purely temporal linearly ordered models
  (`not_exists_standard_equiv_strict_G`).
-/

public section

namespace Papers.arxiv_2607_01110

open Set

universe u

/-! ### Part 1: Frame-Validity Equivalences and Positive Definability of Totality & Surjectivity -/

section PositiveDefinability

private lemma setWeakPred_union_setWeakSucc_eq {α : Type*} (R : α → α → Prop) (Y : Set α) :
    setWeakPred R Y ∪ setWeakSucc R Y = setStrictPred R Y ∪ setWeakSucc R Y := by
  ext b
  simp only [mem_union, mem_setWeakPred, mem_weakPred, mem_setStrictPred, mem_strictPred,
    mem_setWeakSucc, mem_weakSucc]
  refine ⟨?_, fun h ↦ h.elim (fun ⟨a, ha, hR, _⟩ ↦ Or.inl ⟨a, ha, Or.inl hR⟩) Or.inr⟩
  rintro (⟨a, ha, hR | rfl⟩ | h)
  · by_cases hEq : b = a
    · exact Or.inr ⟨a, ha, Or.inr hEq⟩
    · exact Or.inl ⟨a, ha, hR, hEq⟩
  · exact Or.inr ⟨b, ha, Or.inr rfl⟩
  · exact Or.inr h

private lemma self_subset_setWeakSucc {α : Type*} (R : α → α → Prop) (Y : Set α) :
    Y ⊆ setWeakSucc R Y :=
  fun a ha ↦ (mem_setWeakSucc R).mpr ⟨a, ha, self_mem_weakSucc R a⟩

private lemma setStrictPred_subset_setWeakPred {α : Type*} (R : α → α → Prop) (Y : Set α) :
    setStrictPred R Y ⊆ setWeakPred R Y := fun _ hb ↦ by
  rcases (mem_setStrictPred R).mp hb with ⟨a, ha, hb⟩
  exact (mem_setWeakPred R).mpr ⟨a, ha, (mem_weakPred R).mpr (Or.inl hb.1)⟩

private lemma setStrictSucc_subset_setWeakSucc {α : Type*} (R : α → α → Prop) (Y : Set α) :
    setStrictSucc R Y ⊆ setWeakSucc R Y := fun _ hb ↦ by
  rcases (mem_setStrictSucc R).mp hb with ⟨a, ha, hb⟩
  exact (mem_setWeakSucc R).mpr ⟨a, ha, (mem_weakSucc R).mpr (Or.inl hb.1)⟩

private lemma mem_H_and_G_box_strict_iff {W : Type u} {V : Type*} {F : FunctionalFrame W}
    {M : FunctionalModel F V} {p : V} {w : W} {t : F.T w} :
    (⟨w, t⟩ : F.Coord) ∈
        ((Formula.H (.box (.var p))).and (.G (.box (.var p)))).truthSet .strict M ↔
      F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t) ⊆ M.val p := by
  rw [Formula.mem_truthSet_and, union_subset_iff]
  have hH : (⟨w, t⟩ : F.Coord) ∈ (Formula.H (.box (.var p))).truthSet .strict M ↔
      F.toCoord w '' strictPred (F.R w) t ⊆ (Formula.var p).box.truthSet .strict M := by
    rw [Formula.mem_truthSet_H_strict, image_subset_iff]; rfl
  have hG : (⟨w, t⟩ : F.Coord) ∈ (Formula.G (.box (.var p))).truthSet .strict M ↔
      F.toCoord w '' strictSucc (F.R w) t ⊆ (Formula.var p).box.truthSet .strict M := by
    rw [Formula.mem_truthSet_G_strict, image_subset_iff]; rfl
  rw [hH, hG, F.toCoord_image_subset_truthSet_box_iff, F.toCoord_image_subset_truthSet_box_iff,
    Formula.truthSet_var]

private lemma mem_H_and_G_box_standard_refl_iff {W : Type u} {V : Type*} {F : FunctionalFrame W}
    (hrefl : ∀ (w : W) (t : F.T w), F.R w t t)
    {M : FunctionalModel F V} {p : V} {w : W} {t : F.T w} :
    (⟨w, t⟩ : F.Coord) ∈
        ((Formula.H (.box (.var p))).and (.G (.box (.var p)))).truthSet .standard M ↔
      (F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w {t}) ∪
        F.fwImage w (strictSucc (F.R w) t) ⊆ M.val p := by
  rw [Formula.mem_truthSet_and, Formula.mem_truthSet_H_standard, Formula.mem_truthSet_G_standard,
    union_subset_iff, union_subset_iff]
  constructor
  · rintro ⟨hH, hG⟩
    refine ⟨⟨?_, Formula.mem_truthSet_box.mp (hG t (hrefl w t))⟩, ?_⟩
    · rw [F.fwImage_eq_biUnion_singleton]
      exact iUnion₂_subset fun s hs ↦ Formula.mem_truthSet_box.mp (hH s hs.1)
    · rw [F.fwImage_eq_biUnion_singleton]
      exact iUnion₂_subset fun s hs ↦ Formula.mem_truthSet_box.mp (hG s hs.1)
  · rintro ⟨⟨hPred, hSelf⟩, hSucc⟩
    refine ⟨fun s hR ↦ Formula.mem_truthSet_box.mpr ?_, fun s hR ↦ Formula.mem_truthSet_box.mpr ?_⟩
    · by_cases hEq : s = t
      · exact hEq ▸ hSelf
      · rw [F.fwImage_eq_biUnion_singleton] at hPred
        exact iUnion₂_subset_iff.mp hPred s ⟨hR, hEq⟩
    · by_cases hEq : s = t
      · exact hEq ▸ hSelf
      · rw [F.fwImage_eq_biUnion_singleton] at hSucc
        exact iUnion₂_subset_iff.mp hSucc s ⟨hR, hEq⟩

private lemma validInFrame_formTot_strict_iff {W : Type u} {V : Type*} {F : FunctionalFrame W}
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (hF : F.IsOfOrderType O) (p : V) :
    (Formula.formTot p).ValidInFrame .strict F ↔ F.SatisfiesFuncProp .totality := by
  rw [Formula.validInFrame_iff, F.satisfiesFuncProp_totality_iff_of_orderType hO hF]
  constructor
  · intro hval w t
    let M : FunctionalModel F V :=
      ⟨fun _ ↦ setStrictPred F.coordRel (F.fwImage w {t}) ∪
        setWeakSucc F.coordRel (F.fwImage w {t})⟩
    have hAt := hval M ⟨w, t⟩
    rw [Formula.formTot_eq, Formula.mem_truthSet_imp, mem_H_and_G_box_strict_iff] at hAt
    refine hAt (Formula.mem_truthSet_box.mpr fun c hc ↦ Formula.mem_truthSet_and.mpr ⟨?_, ?_⟩)
    · exact (F.setStrictPred_subset_truthSet_strict_iff (A := .var p) _).mp subset_union_left hc
    · exact (F.setWeakSucc_subset_truthSet_strict_iff (A := .var p) _).mp subset_union_right hc
  · rintro hsub M ⟨w, t⟩
    rw [Formula.formTot_eq, Formula.mem_truthSet_imp, mem_H_and_G_box_strict_iff,
      Formula.mem_truthSet_box]
    intro hbox
    have h₁ := (F.setStrictPred_subset_truthSet_strict_iff (A := .var p) _).mpr
      fun c hc ↦ (Formula.mem_truthSet_and.mp (hbox hc)).1
    have h₂ := (F.setWeakSucc_subset_truthSet_strict_iff (A := .var p) _).mpr
      fun c hc ↦ (Formula.mem_truthSet_and.mp (hbox hc)).2
    exact (hsub w t).trans (union_subset h₁ h₂)

/-- Simplified formula $(\mathit{Tot})^\circ : \square(Hp \land Gp) \to (H\square p \land
G\square p)$ is valid in a linearly ordered frame $\Sigma \in \mathbb{K}^{\mathsf{LO}}$ under the
standard temporal interpretation iff $\Sigma$ satisfies totality. -/
theorem validInFrame_formTotCirc_standard_iff_satisfiesFuncProp_totality
    {W : Type u} {V : Type*} {F : FunctionalFrame W} (hF : F.IsOfOrderType .LO) (p : V) :
    (Formula.formTotCirc p).ValidInFrame .standard F ↔ F.SatisfiesFuncProp .totality := by
  have hrefl : ∀ (w : W) (t : F.T w), F.R w t t :=
    fun w t ↦ (hF w).refl (Or.inr (Or.inr rfl)) t
  rw [Formula.validInFrame_iff, F.satisfiesFuncProp_totality_iff_of_orderType (Or.inl rfl) hF]
  constructor
  · intro hval w t
    let M : FunctionalModel F V :=
      ⟨fun _ ↦ setStrictPred F.coordRel (F.fwImage w {t}) ∪
        setWeakSucc F.coordRel (F.fwImage w {t})⟩
    have hAt := hval M ⟨w, t⟩
    rw [Formula.formTotCirc_eq, Formula.mem_truthSet_imp, Formula.mem_truthSet_box,
      mem_H_and_G_box_standard_refl_iff hrefl] at hAt
    have hY : setWeakPred F.coordRel (F.fwImage w {t}) ∪
        setWeakSucc F.coordRel (F.fwImage w {t}) ⊆ M.val p := by
      rw [setWeakPred_union_setWeakSucc_eq]
    have hH := (F.setWeakPred_subset_truthSet_standard_iff (A := .var p) hrefl _).mp
      (subset_union_left.trans hY)
    have hG := (F.setWeakSucc_subset_truthSet_standard_iff (A := .var p) hrefl _).mp
      (subset_union_right.trans hY)
    have hRes := hAt fun c hc ↦ Formula.mem_truthSet_and.mpr ⟨hH hc, hG hc⟩
    exact union_subset (subset_union_left.trans (subset_union_left.trans hRes))
      (subset_union_right.trans hRes)
  · rintro hsub M ⟨w, t⟩
    rw [Formula.formTotCirc_eq, Formula.mem_truthSet_imp, Formula.mem_truthSet_box,
      mem_H_and_G_box_standard_refl_iff hrefl]
    intro hbox
    have hH := (F.setWeakPred_subset_truthSet_standard_iff (A := .var p) hrefl _).mpr
      fun c hc ↦ (Formula.mem_truthSet_and.mp (hbox hc)).1
    have hG := (F.setWeakSucc_subset_truthSet_standard_iff (A := .var p) hrefl _).mpr
      fun c hc ↦ (Formula.mem_truthSet_and.mp (hbox hc)).2
    have hRhs : setStrictPred F.coordRel (F.fwImage w {t}) ∪
        setWeakSucc F.coordRel (F.fwImage w {t}) ⊆ M.val p := by
      rw [← setWeakPred_union_setWeakSucc_eq]; exact union_subset hH hG
    have hBoth := (hsub w t).trans hRhs
    exact union_subset (union_subset (subset_union_left.trans hBoth)
      ((self_subset_setWeakSucc F.coordRel _).trans hG)) (subset_union_right.trans hBoth)

/-- Formula $(\mathit{Tot}) : \square(Hp \land p \land Gp) \to (H\square p \land G\square p)$ is
valid in any frame $\Sigma \in \mathbb{K}^{\mathsf{O}}$ with
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$ under either standard or strict temporal semantics
iff $\Sigma$ satisfies totality. -/
theorem validInFrame_formTot_iff_satisfiesFuncProp_totality {W : Type u} {V : Type*}
    {F : FunctionalFrame W} {O : OrderType} (hO : O = .LO ∨ O = .sLO)
    (hF : F.IsOfOrderType O) (sem : TemporalSem) (p : V) :
    (Formula.formTot p).ValidInFrame sem F ↔ F.SatisfiesFuncProp .totality := by
  cases sem
  · rcases hO with rfl | rfl
    · have hrefl : ∀ (w : W) (t : F.T w), F.R w t t :=
        fun w t ↦ (hF w).refl (Or.inr (Or.inr rfl)) t
      have hEq : (Formula.formTot p).ValidInFrame .standard F ↔
          (Formula.formTotCirc p).ValidInFrame .standard F := by
        simp only [Formula.validInFrame_iff, Formula.formTot_eq, Formula.formTotCirc_eq,
          Formula.mem_truthSet_imp, Sigma.forall, Formula.mem_truthSet_box]
        refine forall_congr' fun M ↦ forall₂_congr fun w t ↦ imp_congr_left ?_
        have hSet : ((Formula.H (.var p)).and
              ((Formula.var p).and (.G (.var p)))).truthSet .standard M =
            ((Formula.H (.var p)).and (.G (.var p))).truthSet .standard M := by
          ext ⟨w', u⟩
          simp only [Formula.mem_truthSet_and, Formula.mem_truthSet_G_standard,
            Formula.truthSet_var]
          exact ⟨fun ⟨hH, _, hG⟩ ↦ ⟨hH, hG⟩, fun ⟨hH, hG⟩ ↦ ⟨hH, hG u (hrefl w' u), hG⟩⟩
        rw [hSet]
      exact hEq.trans (validInFrame_formTotCirc_standard_iff_satisfiesFuncProp_totality hF p)
    · have hirrefl : ∀ (w : W) (t : F.T w), ¬ F.R w t t :=
        fun w t ↦ (hF w).irrefl (Or.inr rfl) t
      have hEq : (Formula.formTot p).ValidInFrame .standard F ↔
          (Formula.formTot p).ValidInFrame .strict F := by
        simp only [Formula.validInFrame_iff,
          Formula.truthSet_standard_eq_strict_of_irrefl hirrefl]
      exact hEq.trans (validInFrame_formTot_strict_iff (Or.inr rfl) hF p)
  · exact validInFrame_formTot_strict_iff hO hF p

private lemma validInFrame_formSurj_strict_iff {W : Type u} {V : Type*} {F : FunctionalFrame W}
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (hF : F.IsOfOrderType O) (p : V) :
    (Formula.formSurj p).ValidInFrame .strict F ↔ F.SatisfiesFuncProp .surjectivity := by
  rw [Formula.validInFrame_iff, F.satisfiesFuncProp_surjectivity_iff_of_orderType hO hF]
  constructor
  · intro hval w t
    let M : FunctionalModel F V :=
      ⟨fun _ ↦ F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t)⟩
    have hAt := hval M ⟨w, t⟩
    rw [Formula.formSurj_eq, Formula.mem_truthSet_imp, mem_H_and_G_box_strict_iff,
      Formula.mem_truthSet_box] at hAt
    have hbox := hAt Subset.rfl
    have hH := (F.setStrictPred_subset_truthSet_strict_iff (A := .var p) _).mpr
      fun c hc ↦ (Formula.mem_truthSet_and.mp (hbox hc)).1
    have hG := (F.setStrictSucc_subset_truthSet_strict_iff (A := .var p) _).mpr
      fun c hc ↦ (Formula.mem_truthSet_and.mp (hbox hc)).2
    exact union_subset hH hG
  · rintro hsub M ⟨w, t⟩
    rw [Formula.formSurj_eq, Formula.mem_truthSet_imp, mem_H_and_G_box_strict_iff,
      Formula.mem_truthSet_box]
    intro hant
    have hboth := (hsub w t).trans hant
    have hH := (F.setStrictPred_subset_truthSet_strict_iff (A := .var p) _).mp
      (subset_union_left.trans hboth)
    have hG := (F.setStrictSucc_subset_truthSet_strict_iff (A := .var p) _).mp
      (subset_union_right.trans hboth)
    exact fun c hc ↦ Formula.mem_truthSet_and.mpr ⟨hH hc, hG hc⟩

/-- Formula $(\mathit{Surj}) : (H\square p \land G\square p) \to \square(Hp \land Gp)$ is valid in
any frame $\Sigma \in \mathbb{K}^{\mathsf{O}}$ with
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$ under either standard or strict temporal semantics
iff $\Sigma$ satisfies surjectivity. -/
theorem validInFrame_formSurj_iff_satisfiesFuncProp_surjectivity {W : Type u} {V : Type*}
    {F : FunctionalFrame W} {O : OrderType} (hO : O = .LO ∨ O = .sLO)
    (hF : F.IsOfOrderType O) (sem : TemporalSem) (p : V) :
    (Formula.formSurj p).ValidInFrame sem F ↔ F.SatisfiesFuncProp .surjectivity := by
  cases sem
  · rcases hO with rfl | rfl
    · have hrefl : ∀ (w : W) (t : F.T w), F.R w t t :=
        fun w t ↦ (hF w).refl (Or.inr (Or.inr rfl)) t
      rw [Formula.validInFrame_iff,
        F.satisfiesFuncProp_surjectivity_iff_of_orderType (Or.inl rfl) hF]
      constructor
      · intro hval w t ⟨w', u⟩ hu
        let M : FunctionalModel F V :=
          ⟨fun _ ↦ (F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w {t}) ∪
            F.fwImage w (strictSucc (F.R w) t)⟩
        have hAt := hval M ⟨w, t⟩
        rw [Formula.formSurj_eq, Formula.mem_truthSet_imp,
          mem_H_and_G_box_standard_refl_iff hrefl, Formula.mem_truthSet_box] at hAt
        have hbox := hAt Subset.rfl
        have hH := (F.setWeakPred_subset_truthSet_standard_iff (A := .var p) hrefl _).mpr
          fun c hc ↦ (Formula.mem_truthSet_and.mp (hbox hc)).1
        have hG := (F.setWeakSucc_subset_truthSet_standard_iff (A := .var p) hrefl _).mpr
          fun c hc ↦ (Formula.mem_truthSet_and.mp (hbox hc)).2
        have huM : (⟨w', u⟩ : F.Coord) ∈ M.val p :=
          hu.elim (fun hp ↦ hH (setStrictPred_subset_setWeakPred F.coordRel _ hp))
            (fun hs ↦ hG (setStrictSucc_subset_setWeakSucc F.coordRel _ hs))
        rcases huM with (hpred | hself) | hsucc
        · exact Or.inl hpred
        · have hu_func : u ∈ F.func w w' t := F.mem_fwImage_singleton.mp hself
          rcases hu with hpred | hsucc
          · have hp := F.toCoord_mem_setStrictPred_fwImage.mp hpred
            rw [setStrictPred_pfun_image_singleton_of_mem (F.R w') (F.func w w') hu_func] at hp
            exact False.elim (self_notMem_strictPred (F.R w') u hp)
          · have hs := F.toCoord_mem_setStrictSucc_fwImage.mp hsucc
            rw [setStrictSucc_pfun_image_singleton_of_mem (F.R w') (F.func w w') hu_func] at hs
            exact False.elim (self_notMem_strictSucc (F.R w') u hs)
        · exact Or.inr hsucc
      · rintro hsub M ⟨w, t⟩
        rw [Formula.formSurj_eq, Formula.mem_truthSet_imp,
          mem_H_and_G_box_standard_refl_iff hrefl, Formula.mem_truthSet_box]
        intro hant
        have hSelf : F.fwImage w {t} ⊆ M.val p :=
          subset_union_right.trans (subset_union_left.trans hant)
        have hStrict : setStrictPred F.coordRel (F.fwImage w {t}) ∪
            setStrictSucc F.coordRel (F.fwImage w {t}) ⊆ M.val p :=
          (hsub w t).trans (union_subset (subset_union_left.trans (subset_union_left.trans hant))
            (subset_union_right.trans hant))
        have hWeakPred : setWeakPred F.coordRel (F.fwImage w {t}) ⊆ M.val p := fun c hc ↦ by
          rcases (mem_setWeakPred F.coordRel).mp hc with ⟨a, ha, hca⟩
          rcases (mem_weakPred F.coordRel).mp hca with hR | rfl
          · by_cases hEq : c = a
            · exact hEq ▸ hSelf ha
            · exact hStrict (Or.inl ((mem_setStrictPred F.coordRel).mpr ⟨a, ha, hR, hEq⟩))
          · exact hSelf ha
        have hWeakSucc : setWeakSucc F.coordRel (F.fwImage w {t}) ⊆ M.val p := fun c hc ↦ by
          rcases (mem_setWeakSucc F.coordRel).mp hc with ⟨a, ha, hca⟩
          rcases (mem_weakSucc F.coordRel).mp hca with hR | rfl
          · by_cases hEq : c = a
            · exact hEq ▸ hSelf ha
            · exact hStrict (Or.inr ((mem_setStrictSucc F.coordRel).mpr ⟨a, ha, hR, hEq⟩))
          · exact hSelf ha
        have hH := (F.setWeakPred_subset_truthSet_standard_iff (A := .var p) hrefl _).mp hWeakPred
        have hG := (F.setWeakSucc_subset_truthSet_standard_iff (A := .var p) hrefl _).mp hWeakSucc
        exact fun c hc ↦ Formula.mem_truthSet_and.mpr ⟨hH hc, hG hc⟩
    · have hirrefl : ∀ (w : W) (t : F.T w), ¬ F.R w t t :=
        fun w t ↦ (hF w).irrefl (Or.inr rfl) t
      have hEq : (Formula.formSurj p).ValidInFrame .standard F ↔
          (Formula.formSurj p).ValidInFrame .strict F := by
        simp only [Formula.validInFrame_iff,
          Formula.truthSet_standard_eq_strict_of_irrefl hirrefl]
      exact hEq.trans (validInFrame_formSurj_strict_iff (Or.inr rfl) hF p)
  · exact validInFrame_formSurj_strict_iff hO hF p

/-- Formula $(\mathit{Tot})$ defines totality in $\mathbb{K}^{\mathsf{O}}$ for
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$ under either standard or strict semantics. -/
theorem singleFormulaDefinesPropIn_totality_orderFrameClass {V : Type*}
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (sem : TemporalSem) (p : V) :
    SingleFormulaDefinesPropIn sem (Formula.formTot p) .totality (orderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_of_forall fun _ hF ↦
    (validInFrame_formTot_iff_satisfiesFuncProp_totality hO hF sem p).symm

/-- Totality is $L_{T\times W}$-definable in $\mathbb{K}^{\mathsf{O}}$ for
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$ whenever `V` is nonempty. -/
theorem isDefinableIn_totality_orderFrameClass {V : Type*} [Nonempty V]
    {sem : TemporalSem} {O : OrderType} (hO : O = .LO ∨ O = .sLO) :
    IsDefinableIn sem V .totality (orderFrameClass.{u} O) :=
  let ⟨p⟩ := ‹Nonempty V›
  (singleFormulaDefinesPropIn_totality_orderFrameClass hO sem p).isDefinableIn

/-- Simplified formula $(\mathit{Tot})^\circ$ defines totality in $\mathbb{K}^{\mathsf{LO}}$ under
the standard temporal interpretation. -/
theorem singleFormulaDefinesPropIn_totality_LO_formTotCirc {V : Type*} (p : V) :
    SingleFormulaDefinesPropIn .standard (Formula.formTotCirc p) .totality
      (orderFrameClass.{u} .LO) :=
  singleFormulaDefinesPropIn_of_forall fun _ hF ↦
    (validInFrame_formTotCirc_standard_iff_satisfiesFuncProp_totality hF p).symm

/-- Formula $(\mathit{Surj})$ defines surjectivity in $\mathbb{K}^{\mathsf{O}}$ for
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$ under either standard or strict semantics. -/
theorem singleFormulaDefinesPropIn_surjectivity_orderFrameClass {V : Type*}
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (sem : TemporalSem) (p : V) :
    SingleFormulaDefinesPropIn sem (Formula.formSurj p) .surjectivity (orderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_of_forall fun _ hF ↦
    (validInFrame_formSurj_iff_satisfiesFuncProp_surjectivity hO hF sem p).symm

/-- Surjectivity is $L_{T\times W}$-definable in $\mathbb{K}^{\mathsf{O}}$ for
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$ whenever `V` is nonempty. -/
theorem isDefinableIn_surjectivity_orderFrameClass {V : Type*} [Nonempty V]
    {sem : TemporalSem} {O : OrderType} (hO : O = .LO ∨ O = .sLO) :
    IsDefinableIn sem V .surjectivity (orderFrameClass.{u} O) :=
  let ⟨p⟩ := ‹Nonempty V›
  (singleFormulaDefinesPropIn_surjectivity_orderFrameClass hO sem p).isDefinableIn

/-- Formula $(\mathit{Tot})$ defines totality in the minimal class $\mathsf{O}^2$ for
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$ under either standard or strict semantics. -/
theorem singleFormulaDefinesPropIn_totality_minimalOrderFrameClass {V : Type*}
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (sem : TemporalSem) (p : V) :
    SingleFormulaDefinesPropIn sem (Formula.formTot p) .totality
      (minimalOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_iff.mpr fun S hS ↦
    singleFormulaDefinesPropIn_iff.mp
      (singleFormulaDefinesPropIn_totality_orderFrameClass hO sem p) S
      (minimalOrderFrameClass_subset_orderFrameClass O hS)

/-- Formula $(\mathit{Surj})$ defines surjectivity in the minimal class $\mathsf{O}^2$ for
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$ under either standard or strict semantics. -/
theorem singleFormulaDefinesPropIn_surjectivity_minimalOrderFrameClass {V : Type*}
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (sem : TemporalSem) (p : V) :
    SingleFormulaDefinesPropIn sem (Formula.formSurj p) .surjectivity
      (minimalOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_iff.mpr fun S hS ↦
    singleFormulaDefinesPropIn_iff.mp
      (singleFormulaDefinesPropIn_surjectivity_orderFrameClass hO sem p) S
      (minimalOrderFrameClass_subset_orderFrameClass O hS)

/-- Totality is $L_{T\times W}$-definable in the minimal class $\mathsf{O}^2$ for
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$ whenever `V` is nonempty. -/
theorem isDefinableIn_totality_minimalOrderFrameClass {V : Type*} [Nonempty V]
    {sem : TemporalSem} {O : OrderType} (hO : O = .LO ∨ O = .sLO) :
    IsDefinableIn sem V .totality (minimalOrderFrameClass.{u} O) :=
  (isDefinableIn_totality_orderFrameClass hO).mono
    (minimalOrderFrameClass_subset_orderFrameClass O)

/-- Surjectivity is $L_{T\times W}$-definable in the minimal class $\mathsf{O}^2$ for
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$ whenever `V` is nonempty. -/
theorem isDefinableIn_surjectivity_minimalOrderFrameClass {V : Type*} [Nonempty V]
    {sem : TemporalSem} {O : OrderType} (hO : O = .LO ∨ O = .sLO) :
    IsDefinableIn sem V .surjectivity (minimalOrderFrameClass.{u} O) :=
  (isDefinableIn_surjectivity_orderFrameClass hO).mono
    (minimalOrderFrameClass_subset_orderFrameClass O)

end PositiveDefinability

/-! ### Part 2: Undefinability Counterexample Gallery (Appendix A.3, Figures 1–5) -/

section UndefinabilityGallery

private theorem not_isDefinableIn_minimal_of_reflClosure
    {V : Type*} {sem : TemporalSem} {P : FuncProp} {O : OrderType}
    {W₁ W₂ : Type} (F₁ : FunctionalFrame W₁) (F₂ : FunctionalFrame W₂)
    (hirrefl₁ : ∀ (w : W₁) (t : F₁.T w), ¬ F₁.R w t t)
    (hirrefl₂ : ∀ (w : W₂) (t : F₂.T w), ¬ F₂.R w t t)
    (hRC₁ : F₁.reflClosure.IsOfOrderType O) (hRC₂ : F₂.reflClosure.IsOfOrderType O)
    (hM₁ : F₁.IsMinimal) (hM₂ : F₂.IsMinimal)
    (pm : SurjectiveFramePMorphism F₁ F₂)
    (hP₁ : F₁.SatisfiesFuncProp P) (hP₂ : ¬ F₂.SatisfiesFuncProp P) :
    ¬ IsDefinableIn sem V P (minimalOrderFrameClass.{u} O) :=
  not_isDefinableIn_of_witness_zero F₁.reflClosure F₂.reflClosure
    (mem_minimalOrderFrameClass.mpr
      ⟨(FunctionalFrame.ulift_isOfOrderType_iff _).mpr hRC₁,
       (FunctionalFrame.ulift_isMinimal_iff _).mpr ((F₁.reflClosure_isMinimal_iff).mpr hM₁)⟩)
    (mem_minimalOrderFrameClass.mpr
      ⟨(FunctionalFrame.ulift_isOfOrderType_iff _).mpr hRC₂,
       (FunctionalFrame.ulift_isMinimal_iff _).mpr ((F₂.reflClosure_isMinimal_iff).mpr hM₂)⟩)
    ((F₁.reflClosure_satisfiesFuncProp_iff P).mpr hP₁)
    (mt (F₂.reflClosure_satisfiesFuncProp_iff P).mp hP₂)
    (fun _ ↦ pm.validInFrame_reflClosure_of_irrefl hirrefl₁ hirrefl₂ sem)

private theorem not_isDefinableIn_minimalOrderFrameClass_of_sPRE_pmorphism
    {V : Type*} {sem : TemporalSem} {P : FuncProp} {O : OrderType}
    (hO : O = .PRE ∨ O = .sPRE ∨ O = .PO)
    {W₁ W₂ : Type} (F₁ : FunctionalFrame W₁) (F₂ : FunctionalFrame W₂)
    (hO₁ : F₁.IsOfOrderType .sPRE) (hO₂ : F₂.IsOfOrderType .sPRE)
    (hM₁ : F₁.IsMinimal) (hM₂ : F₂.IsMinimal)
    (pm : SurjectiveFramePMorphism F₁ F₂)
    (hP₁ : F₁.SatisfiesFuncProp P) (hP₂ : ¬ F₂.SatisfiesFuncProp P) :
    ¬ IsDefinableIn sem V P (minimalOrderFrameClass.{u} O) := by
  have hirrefl₁ : ∀ (w : W₁) (t : F₁.T w), ¬ F₁.R w t t := fun w t ↦ (hO₁ w).1 t
  have hirrefl₂ : ∀ (w : W₂) (t : F₂.T w), ¬ F₂.R w t t := fun w t ↦ (hO₂ w).1 t
  rcases hO with rfl | rfl | rfl
  · exact not_isDefinableIn_minimal_of_reflClosure F₁ F₂ hirrefl₁ hirrefl₂
      (F₁.reflClosure_isOfOrderType_PRE hO₁) (F₂.reflClosure_isOfOrderType_PRE hO₂)
      hM₁ hM₂ pm hP₁ hP₂
  · exact not_isDefinableIn_of_witness_zero F₁ F₂
      (mem_minimalOrderFrameClass.mpr
        ⟨(FunctionalFrame.ulift_isOfOrderType_iff _).mpr hO₁,
         (FunctionalFrame.ulift_isMinimal_iff _).mpr hM₁⟩)
      (mem_minimalOrderFrameClass.mpr
        ⟨(FunctionalFrame.ulift_isOfOrderType_iff _).mpr hO₂,
         (FunctionalFrame.ulift_isMinimal_iff _).mpr hM₂⟩)
      hP₁ hP₂ (fun _ ↦ pm.validInFrame_of_irrefl hirrefl₁ hirrefl₂ sem)
  · exact not_isDefinableIn_minimal_of_reflClosure F₁ F₂ hirrefl₁ hirrefl₂
      (F₁.reflClosure_isOfOrderType_PO hO₁) (F₂.reflClosure_isOfOrderType_PO hO₂)
      hM₁ hM₂ pm hP₁ hP₂

private theorem not_isDefinableIn_order_of_reflClosure
    {V : Type*} {sem : TemporalSem} {P : FuncProp} {O : OrderType}
    {W₁ W₂ : Type} (F₁ : FunctionalFrame W₁) (F₂ : FunctionalFrame W₂)
    (hirrefl₁ : ∀ (w : W₁) (t : F₁.T w), ¬ F₁.R w t t)
    (hirrefl₂ : ∀ (w : W₂) (t : F₂.T w), ¬ F₂.R w t t)
    (hRC₁ : F₁.reflClosure.IsOfOrderType O) (hRC₂ : F₂.reflClosure.IsOfOrderType O)
    (pm : SurjectiveFramePMorphism F₁ F₂)
    (hP₁ : F₁.SatisfiesFuncProp P) (hP₂ : ¬ F₂.SatisfiesFuncProp P) :
    ¬ IsDefinableIn sem V P (orderFrameClass.{u} O) :=
  not_isDefinableIn_of_witness_zero F₁.reflClosure F₂.reflClosure
    ((FunctionalFrame.ulift_isOfOrderType_iff _).mpr hRC₁)
    ((FunctionalFrame.ulift_isOfOrderType_iff _).mpr hRC₂)
    ((F₁.reflClosure_satisfiesFuncProp_iff P).mpr hP₁)
    (mt (F₂.reflClosure_satisfiesFuncProp_iff P).mp hP₂)
    (fun _ ↦ pm.validInFrame_reflClosure_of_irrefl hirrefl₁ hirrefl₂ sem)

private theorem not_isDefinableIn_orderFrameClass_of_sLO_pmorphism
    {V : Type*} {sem : TemporalSem} {P : FuncProp} {O : OrderType}
    {W₁ W₂ : Type} (F₁ : FunctionalFrame W₁) (F₂ : FunctionalFrame W₂)
    (hO₁ : F₁.IsOfOrderType .sLO) (hO₂ : F₂.IsOfOrderType .sLO)
    (pm : SurjectiveFramePMorphism F₁ F₂)
    (hP₁ : F₁.SatisfiesFuncProp P) (hP₂ : ¬ F₂.SatisfiesFuncProp P) :
    ¬ IsDefinableIn sem V P (orderFrameClass.{u} O) := by
  have hsPRE₁ : F₁.IsOfOrderType .sPRE := fun w ↦ (hO₁ w).isStrictPreorderRel
  have hsPRE₂ : F₂.IsOfOrderType .sPRE := fun w ↦ (hO₂ w).isStrictPreorderRel
  have hirrefl₁ : ∀ (w : W₁) (t : F₁.T w), ¬ F₁.R w t t := fun w t ↦ (hsPRE₁ w).1 t
  have hirrefl₂ : ∀ (w : W₂) (t : F₂.T w), ¬ F₂.R w t t := fun w t ↦ (hsPRE₂ w).1 t
  cases O
  · exact not_isDefinableIn_order_of_reflClosure F₁ F₂ hirrefl₁ hirrefl₂
      (F₁.reflClosure_isOfOrderType_PRE hsPRE₁) (F₂.reflClosure_isOfOrderType_PRE hsPRE₂)
      pm hP₁ hP₂
  · exact not_isDefinableIn_of_witness_zero F₁ F₂
      ((FunctionalFrame.ulift_isOfOrderType_iff _).mpr hsPRE₁)
      ((FunctionalFrame.ulift_isOfOrderType_iff _).mpr hsPRE₂)
      hP₁ hP₂ (fun _ ↦ pm.validInFrame_of_irrefl hirrefl₁ hirrefl₂ sem)
  · exact not_isDefinableIn_order_of_reflClosure F₁ F₂ hirrefl₁ hirrefl₂
      (F₁.reflClosure_isOfOrderType_PO hsPRE₁) (F₂.reflClosure_isOfOrderType_PO hsPRE₂)
      pm hP₁ hP₂
  · exact not_isDefinableIn_order_of_reflClosure F₁ F₂ hirrefl₁ hirrefl₂
      (F₁.reflClosure_isOfOrderType_LO hO₁) (F₂.reflClosure_isOfOrderType_LO hO₂)
      pm hP₁ hP₂
  · exact not_isDefinableIn_of_witness_zero F₁ F₂
      ((FunctionalFrame.ulift_isOfOrderType_iff _).mpr hO₁)
      ((FunctionalFrame.ulift_isOfOrderType_iff _).mpr hO₂)
      hP₁ hP₂ (fun _ ↦ pm.validInFrame_of_irrefl hirrefl₁ hirrefl₂ sem)

private lemma isStrictLinearOrderRel_fin2_lt :
    IsStrictLinearOrderRel (fun (t₁ t₂ : Fin 2) ↦ t₁ < t₂) :=
  ⟨⟨fun x ↦ Nat.lt_irrefl x.val, fun _ _ _ hxy hyz ↦ Nat.lt_trans hxy hyz⟩,
    fun x y ↦ by omega⟩

private lemma isStrictLinearOrderRel_unit_false :
    IsStrictLinearOrderRel (fun (_ _ : Unit) ↦ False) :=
  ⟨⟨fun _ ↦ id, fun _ _ _ h _ ↦ h⟩, fun x y ↦ Or.inr (Or.inl (Subsingleton.elim x y))⟩

/-! #### Figures 1 & 2: Minimal $\mathsf{sPRE}$ Frames -/

/-- Two-flow minimal strict-preorder frame with $T_0 = \mathrm{Unit}$, $T_1 = \mathrm{Fin}\ 2$,
empty temporal relations, and total single-valued function $f_{01}(()) = b_0$. -/
@[expose] def unitToFin2Frame (b₀ : Fin 2) : FunctionalFrame (Fin 2) where
  nonempty_W := ⟨0⟩
  T
    | ⟨0, _⟩ => Unit
    | ⟨_ + 1, _⟩ => Fin 2
  nonempty_T
    | ⟨0, _⟩ => ⟨()⟩
    | ⟨_ + 1, _⟩ => ⟨(0 : Fin 2)⟩
  R _ _ _ := False
  func
    | ⟨0, _⟩, ⟨1, _⟩ => fun _ ↦ Part.some b₀
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ ↦ Part.none
    | ⟨0, _⟩, ⟨_ + 2, _⟩ => fun _ ↦ Part.none
    | ⟨_ + 1, _⟩, _ => fun _ ↦ Part.none

/-- Two-flow minimal strict-preorder frame with $T_0 = \mathrm{Fin}\ 2$, $T_1 = \mathrm{Unit}$,
empty temporal relations, and singleton-domain function $f_{01}(a_0) = ()$. -/
@[expose] def fin2ToUnitFrame (a₀ : Fin 2) : FunctionalFrame (Fin 2) where
  nonempty_W := ⟨0⟩
  T
    | ⟨0, _⟩ => Fin 2
    | ⟨_ + 1, _⟩ => Unit
  nonempty_T
    | ⟨0, _⟩ => ⟨(0 : Fin 2)⟩
    | ⟨_ + 1, _⟩ => ⟨()⟩
  R _ _ _ := False
  func
    | ⟨0, _⟩, ⟨1, _⟩ => fun (t : Fin 2) ↦ ⟨t = a₀, fun _ ↦ ()⟩
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ ↦ Part.none
    | ⟨0, _⟩, ⟨_ + 2, _⟩ => fun _ ↦ Part.none
    | ⟨_ + 1, _⟩, _ => fun _ ↦ Part.none

private lemma unitToFin2Frame_hasFunc_eq {b₀ : Fin 2} {w w' : Fin 2}
    (h : (unitToFin2Frame b₀).hasFunc w w') : w = 0 ∧ w' = 1 := by
  rcases w with ⟨_ | _, hw⟩
  · rcases w' with ⟨_ | _ | _, hw'⟩
    · rcases h with ⟨_, ht⟩; exact False.elim ht
    · exact ⟨rfl, rfl⟩
    · omega
  · rcases h with ⟨_, ht⟩; exact False.elim ht

private lemma fin2ToUnitFrame_hasFunc_eq {a₀ : Fin 2} {w w' : Fin 2}
    (h : (fin2ToUnitFrame a₀).hasFunc w w') : w = 0 ∧ w' = 1 := by
  rcases w with ⟨_ | _, hw⟩
  · rcases w' with ⟨_ | _ | _, hw'⟩
    · rcases h with ⟨_, ht⟩; exact False.elim ht
    · exact ⟨rfl, rfl⟩
    · omega
  · rcases h with ⟨_, ht⟩; exact False.elim ht

private lemma unitToFin2Frame_isMinimal (b₀ : Fin 2) : (unitToFin2Frame b₀).IsMinimal := by
  rw [(unitToFin2Frame b₀).isMinimal_iff]
  refine ⟨((unitToFin2Frame b₀).hasAtMostTwoFlows_iff_forall₃).mpr fun _ _ _ ↦ by omega,
    ((unitToFin2Frame b₀).hasAtMostOneFunc_iff).mpr fun _ _ _ _ h₁ h₂ ↦ ?_⟩
  rcases unitToFin2Frame_hasFunc_eq h₁ with ⟨rfl, rfl⟩
  rcases unitToFin2Frame_hasFunc_eq h₂ with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

private lemma fin2ToUnitFrame_isMinimal (a₀ : Fin 2) : (fin2ToUnitFrame a₀).IsMinimal := by
  rw [(fin2ToUnitFrame a₀).isMinimal_iff]
  refine ⟨((fin2ToUnitFrame a₀).hasAtMostTwoFlows_iff_forall₃).mpr fun _ _ _ ↦ by omega,
    ((fin2ToUnitFrame a₀).hasAtMostOneFunc_iff).mpr fun _ _ _ _ h₁ h₂ ↦ ?_⟩
  rcases fin2ToUnitFrame_hasFunc_eq h₁ with ⟨rfl, rfl⟩
  rcases fin2ToUnitFrame_hasFunc_eq h₂ with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

/-- Left two-flow minimal strict-preorder counterexample frame for totality, with
$T_w = \{1_w\}$, $T_v = \{2_v, 3_v\}$, empty temporal relations, and $f_{wv}(1_w) = 2_v$. -/
@[expose] def figTotalSrc : FunctionalFrame (Fin 2) := unitToFin2Frame 0

/-- Right two-flow minimal strict-preorder counterexample frame for totality, with
$T_{w'} = \{4_{w'}, 5_{w'}\}$, $T_{v'} = \{6_{v'}\}$, empty temporal relations, and
$f_{w'v'}(4_{w'}) = 6_{v'}$ (undefined at $5_{w'}$). -/
@[expose] def figTotalTgt : FunctionalFrame (Fin 2) := fin2ToUnitFrame 0

/-- Surjective frame p-morphism $Z = \{(1_w, 4_{w'}), (2_v, 6_{v'}), (3_v, 5_{w'})\}$ from
`figTotalSrc` onto `figTotalTgt`. -/
def figTotalPMorphism : SurjectiveFramePMorphism figTotalSrc figTotalTgt where
  toFun
    | ⟨⟨0, _⟩, ()⟩ => ⟨0, (0 : Fin 2)⟩
    | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => ⟨1, ()⟩
    | ⟨⟨1, _⟩, ⟨_ + 1, _⟩⟩ => ⟨0, (1 : Fin 2)⟩
    | ⟨⟨_ + 2, h⟩, _⟩ => False.elim (by omega)
  surj := by
    rintro ⟨⟨_ | _ | _, hn⟩, t⟩
    · rcases t with ⟨_ | _ | _, ht⟩
      · exact ⟨⟨0, ()⟩, rfl⟩
      · exact ⟨⟨1, (1 : Fin 2)⟩, rfl⟩
      · omega
    · exact ⟨⟨1, (0 : Fin 2)⟩, rfl⟩
    · omega
  map_rel := fun {_ _} ⟨_, h⟩ ↦ False.elim h
  back_rel := fun {_ _} ⟨_, h⟩ ↦ False.elim h
  back_rel_inv := fun {_ _} ⟨_, h⟩ ↦ False.elim h
  map_func := by
    rintro ⟨⟨_ | _, _⟩, _⟩ s₁ hs
    · rcases s₁ with ⟨⟨_ | _ | _, hm⟩, u⟩
      · exact False.elim (figTotalSrc.mem_fwImage_singleton.mp hs).1
      · rcases u with ⟨_ | _ | _, hu⟩
        · exact figTotalTgt.mem_fwImage_singleton.mpr ⟨rfl, rfl⟩
        · have hEq : (0 : Fin 2) = ⟨_ + 1, hu⟩ := (figTotalSrc.mem_fwImage_singleton.mp hs).2
          exact absurd (congrArg Fin.val hEq) (by simp)
        · omega
      · omega
    · exact False.elim (figTotalSrc.mem_fwImage_singleton.mp hs).1
  back_func := by
    rintro ⟨⟨_ | _ | _, hn⟩, t⟩
    · rintro ⟨⟨_ | _ | _, hm⟩, _⟩ hs
      · exact False.elim (figTotalTgt.mem_fwImage_singleton.mp hs).1
      · exact ⟨⟨1, (0 : Fin 2)⟩,
          figTotalSrc.mem_fwImage_singleton.mpr (Part.mem_some (0 : Fin 2)), rfl⟩
      · omega
    · rcases t with ⟨_ | _ | _, ht⟩
      · intro _ hs; exact False.elim (figTotalTgt.mem_fwImage_singleton.mp hs).1
      · rintro ⟨⟨_ | _ | _, hm⟩, _⟩ hs
        · exact False.elim (figTotalTgt.mem_fwImage_singleton.mp hs).1
        · have h10 : (1 : Fin 2) = 0 := (figTotalTgt.mem_fwImage_singleton.mp hs).1
          exact absurd h10 (by decide)
        · omega
      · omega
    · omega

/-- The totality counterexample source frame `figTotalSrc` is minimal ($|W| \le 2$ and
$|\mathcal{F}| \le 1$). -/
theorem figTotalSrc_isMinimal : figTotalSrc.IsMinimal := unitToFin2Frame_isMinimal 0

/-- The totality counterexample target frame `figTotalTgt` is minimal ($|W| \le 2$ and
$|\mathcal{F}| \le 1$). -/
theorem figTotalTgt_isMinimal : figTotalTgt.IsMinimal := fin2ToUnitFrame_isMinimal 0

/-- Totality is undefinable in the minimal frame class $\mathsf{O}^2$ for every
$\mathsf{O} \in \{\mathsf{PRE}, \mathsf{sPRE}, \mathsf{PO}\}$ and both standard and strict
temporal interpretations. -/
theorem not_isDefinableIn_totality_minimalOrderFrameClass {V : Type*} {sem : TemporalSem}
    {O : OrderType} (hO : O = .PRE ∨ O = .sPRE ∨ O = .PO) :
    ¬ IsDefinableIn sem V .totality (minimalOrderFrameClass.{u} O) := by
  refine not_isDefinableIn_minimalOrderFrameClass_of_sPRE_pmorphism hO
    figTotalSrc figTotalTgt
    (fun _ ↦ ⟨fun _ ↦ id, fun _ _ _ h _ ↦ h⟩)
    (fun _ ↦ ⟨fun _ ↦ id, fun _ _ _ h _ ↦ h⟩)
    figTotalSrc_isMinimal figTotalTgt_isMinimal figTotalPMorphism ?_ ?_
  · intro w w' h
    rcases unitToFin2Frame_hasFunc_eq h with ⟨rfl, rfl⟩
    exact (isTotalPFun_iff_forall _).mpr fun ⟨⟩ ↦ trivial
  · intro htot
    have hdom : figTotalTgt.hasFunc 0 1 := ⟨(0 : Fin 2), (rfl : (0 : Fin 2) = 0)⟩
    have h : (1 : Fin 2) = 0 := (isTotalPFun_iff_forall _).mp (htot 0 1 hdom) (1 : Fin 2)
    exact absurd h (by decide)

/-- Totality is undefinable in $\mathbb{K}^{\mathsf{O}}$ for every
$\mathsf{O} \in \{\mathsf{PRE}, \mathsf{sPRE}, \mathsf{PO}\}$ and both standard and strict
temporal interpretations. -/
theorem not_isDefinableIn_totality_orderFrameClass {V : Type*} {sem : TemporalSem}
    {O : OrderType} (hO : O = .PRE ∨ O = .sPRE ∨ O = .PO) :
    ¬ IsDefinableIn sem V .totality (orderFrameClass.{u} O) :=
  not_isDefinableIn_of_subset (minimalOrderFrameClass_subset_orderFrameClass O)
    (not_isDefinableIn_totality_minimalOrderFrameClass hO)

/-- Left two-flow minimal strict-preorder counterexample frame for surjectivity and non-totality,
with $T_w = \{1_w, 2_w\}$, $T_v = \{3_v\}$, empty temporal relations, and $f_{wv}(2_w) = 3_v$. -/
@[expose] def figSurjSrc : FunctionalFrame (Fin 2) := fin2ToUnitFrame 1

/-- Right two-flow minimal strict-preorder counterexample frame for surjectivity and non-totality,
with $T_{w'} = \{4_{w'}\}$, $T_{v'} = \{5_{v'}, 6_{v'}\}$, empty temporal relations, and
$f_{w'v'}(4_{w'}) = 6_{v'}$. -/
@[expose] def figSurjTgt : FunctionalFrame (Fin 2) := unitToFin2Frame 1

/-- Surjective frame p-morphism $Z = \{(1_w, 5_{v'}), (2_w, 4_{w'}), (3_v, 6_{v'})\}$ from
`figSurjSrc` onto `figSurjTgt`. -/
def figSurjPMorphism : SurjectiveFramePMorphism figSurjSrc figSurjTgt where
  toFun
    | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => ⟨1, (0 : Fin 2)⟩
    | ⟨⟨0, _⟩, ⟨_ + 1, _⟩⟩ => ⟨0, ()⟩
    | ⟨⟨1, _⟩, ()⟩ => ⟨1, (1 : Fin 2)⟩
    | ⟨⟨_ + 2, h⟩, _⟩ => False.elim (by omega)
  surj := by
    rintro ⟨⟨_ | _ | _, hn⟩, t⟩
    · exact ⟨⟨0, (1 : Fin 2)⟩, rfl⟩
    · rcases t with ⟨_ | _ | _, ht⟩
      · exact ⟨⟨0, (0 : Fin 2)⟩, rfl⟩
      · exact ⟨⟨1, ()⟩, rfl⟩
      · omega
    · omega
  map_rel := fun {_ _} ⟨_, h⟩ ↦ False.elim h
  back_rel := fun {_ _} ⟨_, h⟩ ↦ False.elim h
  back_rel_inv := fun {_ _} ⟨_, h⟩ ↦ False.elim h
  map_func := by
    rintro ⟨⟨_ | _, _⟩, t⟩ s₁ hs
    · rcases s₁ with ⟨⟨_ | _ | _, hm⟩, _⟩
      · exact False.elim (figSurjSrc.mem_fwImage_singleton.mp hs).1
      · rcases t with ⟨_ | _ | _, ht⟩
        · have h01 : (0 : Fin 2) = 1 := (figSurjSrc.mem_fwImage_singleton.mp hs).1
          exact absurd h01 (by decide)
        · exact figSurjTgt.mem_fwImage_singleton.mpr (Part.mem_some (1 : Fin 2))
        · omega
      · omega
    · exact False.elim (figSurjSrc.mem_fwImage_singleton.mp hs).1
  back_func := by
    rintro ⟨⟨_ | _ | _, hn⟩, t⟩
    · rcases t with ⟨_ | _ | _, ht⟩
      · intro _ hs; exact False.elim (figSurjTgt.mem_fwImage_singleton.mp hs).1
      · rintro ⟨⟨_ | _ | _, hm⟩, u⟩ hs
        · exact False.elim (figSurjTgt.mem_fwImage_singleton.mp hs).1
        · rcases u with ⟨_ | _ | _, hu⟩
          · have hEq : (1 : Fin 2) = ⟨0, hu⟩ := (figSurjTgt.mem_fwImage_singleton.mp hs).2
            exact absurd (congrArg Fin.val hEq) (by simp)
          · exact ⟨⟨1, ()⟩, figSurjSrc.mem_fwImage_singleton.mpr ⟨rfl, rfl⟩, rfl⟩
          · omega
        · omega
      · omega
    · intro _ hs; exact False.elim (figSurjTgt.mem_fwImage_singleton.mp hs).1
    · omega

/-- The surjectivity counterexample source frame `figSurjSrc` is minimal. -/
theorem figSurjSrc_isMinimal : figSurjSrc.IsMinimal := fin2ToUnitFrame_isMinimal 1

/-- The surjectivity counterexample target frame `figSurjTgt` is minimal. -/
theorem figSurjTgt_isMinimal : figSurjTgt.IsMinimal := unitToFin2Frame_isMinimal 1

/-- Surjectivity is undefinable in the minimal frame class $\mathsf{O}^2$ for every
$\mathsf{O} \in \{\mathsf{PRE}, \mathsf{sPRE}, \mathsf{PO}\}$ and both standard and strict
temporal interpretations. -/
theorem not_isDefinableIn_surjectivity_minimalOrderFrameClass {V : Type*} {sem : TemporalSem}
    {O : OrderType} (hO : O = .PRE ∨ O = .sPRE ∨ O = .PO) :
    ¬ IsDefinableIn sem V .surjectivity (minimalOrderFrameClass.{u} O) := by
  refine not_isDefinableIn_minimalOrderFrameClass_of_sPRE_pmorphism hO
    figSurjSrc figSurjTgt
    (fun _ ↦ ⟨fun _ ↦ id, fun _ _ _ h _ ↦ h⟩)
    (fun _ ↦ ⟨fun _ ↦ id, fun _ _ _ h _ ↦ h⟩)
    figSurjSrc_isMinimal figSurjTgt_isMinimal figSurjPMorphism ?_ ?_
  · intro w w' h
    rcases fin2ToUnitFrame_hasFunc_eq h with ⟨rfl, rfl⟩
    exact (isSurjectivePFun_iff_forall _).mpr fun ⟨⟩ ↦ ⟨(1 : Fin 2), (rfl : (1 : Fin 2) = 1), rfl⟩
  · intro hsurj
    rcases (isSurjectivePFun_iff_forall _).mp (hsurj 0 1 ⟨(), trivial⟩) (0 : Fin 2) with
      ⟨⟨⟩, _, hEq⟩
    have h10 : (1 : Fin 2) = 0 := hEq
    exact absurd h10 (by decide)

/-- Non-totality is undefinable in the minimal frame class $\mathsf{O}^2$ for every
$\mathsf{O} \in \{\mathsf{PRE}, \mathsf{sPRE}, \mathsf{PO}\}$ and both standard and strict
temporal interpretations. -/
theorem not_isDefinableIn_nonTotality_minimalOrderFrameClass {V : Type*} {sem : TemporalSem}
    {O : OrderType} (hO : O = .PRE ∨ O = .sPRE ∨ O = .PO) :
    ¬ IsDefinableIn sem V .nonTotality (minimalOrderFrameClass.{u} O) := by
  refine not_isDefinableIn_minimalOrderFrameClass_of_sPRE_pmorphism hO
    figSurjSrc figSurjTgt
    (fun _ ↦ ⟨fun _ ↦ id, fun _ _ _ h _ ↦ h⟩)
    (fun _ ↦ ⟨fun _ ↦ id, fun _ _ _ h _ ↦ h⟩)
    figSurjSrc_isMinimal figSurjTgt_isMinimal figSurjPMorphism ?_ ?_
  · intro w w' h
    rcases fin2ToUnitFrame_hasFunc_eq h with ⟨rfl, rfl⟩
    refine (isNonTotalPFun_iff_exists _).mpr ⟨(0 : Fin 2), fun h01 ↦ ?_⟩
    have hEq : (0 : Fin 2) = 1 := h01
    exact absurd hEq (by decide)
  · intro hntot
    rcases (isNonTotalPFun_iff_exists _).mp (hntot 0 1 ⟨(), trivial⟩) with ⟨⟨⟩, hnot⟩
    exact hnot trivial

/-- Surjectivity is undefinable in $\mathbb{K}^{\mathsf{O}}$ for every
$\mathsf{O} \in \{\mathsf{PRE}, \mathsf{sPRE}, \mathsf{PO}\}$ and both standard and strict
temporal interpretations. -/
theorem not_isDefinableIn_surjectivity_orderFrameClass {V : Type*} {sem : TemporalSem}
    {O : OrderType} (hO : O = .PRE ∨ O = .sPRE ∨ O = .PO) :
    ¬ IsDefinableIn sem V .surjectivity (orderFrameClass.{u} O) :=
  not_isDefinableIn_of_subset (minimalOrderFrameClass_subset_orderFrameClass O)
    (not_isDefinableIn_surjectivity_minimalOrderFrameClass hO)

/-! #### Figure 3: Non-Totality, Injectivity, Strict Monotonicity -/

/-- Left three-flow strict-linear-order counterexample frame for non-totality, injectivity, and
strict monotonicity, with $1_w < 2_w$, $f_{wv}(2_w) = 3_v$, and $f_{wu}(1_w) = 4_u$. -/
@[expose] def figInjSrc : FunctionalFrame (Fin 3) where
  nonempty_W := ⟨0⟩
  T
    | ⟨0, _⟩ => Fin 2
    | ⟨_ + 1, _⟩ => Unit
  nonempty_T
    | ⟨0, _⟩ => ⟨(0 : Fin 2)⟩
    | ⟨_ + 1, _⟩ => ⟨()⟩
  R
    | ⟨0, _⟩ => fun (t₁ t₂ : Fin 2) ↦ t₁ < t₂
    | ⟨_ + 1, _⟩ => fun _ _ ↦ False
  func
    | ⟨0, _⟩, ⟨1, _⟩ => fun (t : Fin 2) ↦ ⟨t = 1, fun _ ↦ ()⟩
    | ⟨0, _⟩, ⟨2, _⟩ => fun (t : Fin 2) ↦ ⟨t = 0, fun _ ↦ ()⟩
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ ↦ Part.none
    | ⟨0, _⟩, ⟨_ + 3, _⟩ => fun _ ↦ Part.none
    | ⟨_ + 1, _⟩, _ => fun _ ↦ Part.none

/-- Right two-flow strict-linear-order counterexample frame for non-totality, injectivity, and
strict monotonicity, with $5_{w'} < 6_{w'}$ and $f_{w'v'}(5_{w'}) = f_{w'v'}(6_{w'}) = 7_{v'}$. -/
@[expose] def figInjTgt : FunctionalFrame (Fin 2) where
  nonempty_W := ⟨0⟩
  T
    | ⟨0, _⟩ => Fin 2
    | ⟨_ + 1, _⟩ => Unit
  nonempty_T
    | ⟨0, _⟩ => ⟨(0 : Fin 2)⟩
    | ⟨_ + 1, _⟩ => ⟨()⟩
  R
    | ⟨0, _⟩ => fun (t₁ t₂ : Fin 2) ↦ t₁ < t₂
    | ⟨_ + 1, _⟩ => fun _ _ ↦ False
  func
    | ⟨0, _⟩, ⟨1, _⟩ => fun _ ↦ Part.some ()
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ ↦ Part.none
    | ⟨0, _⟩, ⟨_ + 2, _⟩ => fun _ ↦ Part.none
    | ⟨_ + 1, _⟩, _ => fun _ ↦ Part.none

/-- Surjective frame p-morphism
$Z = \{(1_w, 5_{w'}), (2_w, 6_{w'}), (3_v, 7_{v'}), (4_u, 7_{v'})\}$ from `figInjSrc` onto
`figInjTgt`. -/
def figInjPMorphism : SurjectiveFramePMorphism figInjSrc figInjTgt where
  toFun
    | ⟨⟨0, _⟩, t⟩ => ⟨0, t⟩
    | ⟨⟨_ + 1, _⟩, ()⟩ => ⟨1, ()⟩
  surj := by
    rintro ⟨⟨_ | _ | _, hn⟩, t⟩
    · exact ⟨⟨0, t⟩, rfl⟩
    · exact ⟨⟨1, ()⟩, rfl⟩
    · omega
  map_rel := by
    rintro ⟨⟨_ | _, _⟩, _⟩ ⟨⟨_ | _, _⟩, _⟩ ⟨hEq, hR⟩
    · exact ⟨rfl, hR⟩
    · cases hEq
    · cases hEq
    · cases hEq; exact False.elim hR
  back_rel := by
    rintro ⟨⟨_ | _, _⟩, _⟩ ⟨⟨_ | _ | _, hm⟩, s₂⟩ ⟨hEq, hR⟩
    · exact ⟨⟨0, s₂⟩, ⟨rfl, hR⟩, rfl⟩
    · cases hEq
    · omega
    · cases hEq
    · exact False.elim hR
    · omega
  back_rel_inv := by
    rintro ⟨⟨_ | _, _⟩, _⟩ ⟨⟨_ | _ | _, hm⟩, s₂⟩ ⟨hEq, hR⟩
    · exact ⟨⟨0, s₂⟩, ⟨rfl, hR⟩, rfl⟩
    · cases hEq
    · omega
    · cases hEq
    · exact False.elim hR
    · omega
  map_func := by
    rintro ⟨⟨_ | _, _⟩, _⟩ s₁ hs
    · rcases s₁ with ⟨⟨_ | _ | _ | _, hm⟩, _⟩
      · exact False.elim (figInjSrc.mem_fwImage_singleton.mp hs).1
      · exact figInjTgt.mem_fwImage_singleton.mpr (Part.mem_some ())
      · exact figInjTgt.mem_fwImage_singleton.mpr (Part.mem_some ())
      · omega
    · exact False.elim (figInjSrc.mem_fwImage_singleton.mp hs).1
  back_func := by
    rintro ⟨⟨_ | _, _⟩, t⟩ ⟨⟨_ | _ | _, hm⟩, _⟩ hs
    · exact False.elim (figInjTgt.mem_fwImage_singleton.mp hs).1
    · rcases t with ⟨_ | _ | _, ht⟩
      · exact ⟨⟨2, ()⟩, figInjSrc.mem_fwImage_singleton.mpr ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨⟨1, ()⟩, figInjSrc.mem_fwImage_singleton.mpr ⟨rfl, rfl⟩, rfl⟩
      · omega
    · omega
    · exact False.elim (figInjTgt.mem_fwImage_singleton.mp hs).1
    · exact False.elim (figInjTgt.mem_fwImage_singleton.mp hs).1
    · omega

private lemma figInjSrc_isOfOrderType_sLO : figInjSrc.IsOfOrderType .sLO
  | ⟨0, _⟩ => isStrictLinearOrderRel_fin2_lt
  | ⟨_ + 1, _⟩ => isStrictLinearOrderRel_unit_false

private lemma figInjTgt_isOfOrderType_sLO : figInjTgt.IsOfOrderType .sLO
  | ⟨0, _⟩ => isStrictLinearOrderRel_fin2_lt
  | ⟨_ + 1, _⟩ => isStrictLinearOrderRel_unit_false

private lemma figInjSrc_hasFunc_cases {w w' : Fin 3} (h : figInjSrc.hasFunc w w') :
    (w = 0 ∧ w' = 1) ∨ (w = 0 ∧ w' = 2) := by
  rcases w with ⟨_ | _, hw⟩
  · rcases w' with ⟨_ | _ | _ | _, hw'⟩
    · rcases h with ⟨_, ht⟩; exact False.elim ht
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · omega
  · rcases h with ⟨_, ht⟩; exact False.elim ht

/-- Non-totality is undefinable in $\mathbb{K}^{\mathsf{O}}$ across all five order types
$\mathsf{O}$ and both standard and strict temporal interpretations. -/
theorem not_isDefinableIn_nonTotality_orderFrameClass {V : Type*} {sem : TemporalSem}
    {O : OrderType} :
    ¬ IsDefinableIn sem V .nonTotality (orderFrameClass.{u} O) := by
  refine not_isDefinableIn_orderFrameClass_of_sLO_pmorphism
    figInjSrc figInjTgt figInjSrc_isOfOrderType_sLO figInjTgt_isOfOrderType_sLO
    figInjPMorphism ?_ ?_
  · intro w w' h
    rcases figInjSrc_hasFunc_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine (isNonTotalPFun_iff_exists _).mpr ⟨(0 : Fin 2), fun h01 ↦ ?_⟩
      have hEq : (0 : Fin 2) = 1 := h01
      exact absurd hEq (by decide)
    · refine (isNonTotalPFun_iff_exists _).mpr ⟨(1 : Fin 2), fun h10 ↦ ?_⟩
      have hEq : (1 : Fin 2) = 0 := h10
      exact absurd hEq (by decide)
  · intro hntot
    rcases (isNonTotalPFun_iff_exists _).mp (hntot 0 1 ⟨(0 : Fin 2), trivial⟩) with ⟨_, hnot⟩
    exact hnot trivial

/-- Injectivity is undefinable in $\mathbb{K}^{\mathsf{O}}$ across all five order types
$\mathsf{O}$ and both standard and strict temporal interpretations. -/
theorem not_isDefinableIn_injectivity_orderFrameClass {V : Type*} {sem : TemporalSem}
    {O : OrderType} :
    ¬ IsDefinableIn sem V .injectivity (orderFrameClass.{u} O) := by
  refine not_isDefinableIn_orderFrameClass_of_sLO_pmorphism
    figInjSrc figInjTgt figInjSrc_isOfOrderType_sLO figInjTgt_isOfOrderType_sLO
    figInjPMorphism ?_ ?_
  · intro w w' h a₁ a₂ _ hb₁ hb₂
    rcases figInjSrc_hasFunc_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Eq.trans hb₁.1 (Eq.symm hb₂.1)
    · exact Eq.trans hb₁.1 (Eq.symm hb₂.1)
  · intro hinj
    have hEq : (0 : Fin 2) = 1 :=
      hinj 0 1 ⟨(0 : Fin 2), trivial⟩ (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2))
        (Part.mem_some ()) (Part.mem_some ())
    exact absurd hEq (by decide)

/-- Strict monotonicity is undefinable in $\mathbb{K}^{\mathsf{O}}$ across all five order types
$\mathsf{O}$ and both standard and strict temporal interpretations. -/
theorem not_isDefinableIn_strictMonotonicity_orderFrameClass {V : Type*} {sem : TemporalSem}
    {O : OrderType} :
    ¬ IsDefinableIn sem V .strictMonotonicity (orderFrameClass.{u} O) := by
  refine not_isDefinableIn_orderFrameClass_of_sLO_pmorphism
    figInjSrc figInjTgt figInjSrc_isOfOrderType_sLO figInjTgt_isOfOrderType_sLO
    figInjPMorphism ?_ ?_
  · intro w w' h a₁ a₂ _ _ hb₁ hb₂ ha₂
    rcases figInjSrc_hasFunc_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (ha₂.2 (Eq.trans hb₂.1 (Eq.symm hb₁.1)))
    · exact False.elim (ha₂.2 (Eq.trans hb₂.1 (Eq.symm hb₁.1)))
  · intro hmon
    have ha : (1 : Fin 2) ∈ strictSucc (figInjTgt.R 0) (0 : Fin 2) := by
      change (0 : Fin 2) < 1 ∧ (1 : Fin 2) ≠ 0; decide
    exact self_notMem_strictSucc (figInjTgt.R 1) ()
      (hmon 0 1 ⟨(0 : Fin 2), trivial⟩ (Part.mem_some ()) (Part.mem_some ()) ha)

/-! #### Figures 4 & 5: Monotonicity, Constancy,
Antitonicity, Strict Antitonicity -/

/-- Three-flow strict-linear-order frame over 2-element flows ($0 < 1$) with singleton-domain
functions $f_{01}(0) = b_0$ and $f_{02}(1) = b_1$. -/
@[expose] def twoElemSplitSrc (b₀ b₁ : Fin 2) : FunctionalFrame (Fin 3) where
  nonempty_W := ⟨0⟩
  T _ := Fin 2
  nonempty_T _ := ⟨0⟩
  R _ t₁ t₂ := t₁ < t₂
  func
    | ⟨0, _⟩, ⟨1, _⟩ => fun t ↦ ⟨t = 0, fun _ ↦ b₀⟩
    | ⟨0, _⟩, ⟨2, _⟩ => fun t ↦ ⟨t = 1, fun _ ↦ b₁⟩
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ ↦ Part.none
    | ⟨0, _⟩, ⟨_ + 3, _⟩ => fun _ ↦ Part.none
    | ⟨_ + 1, _⟩, _ => fun _ ↦ Part.none

/-- Two-flow strict-linear-order frame over 2-element flows ($0 < 1$) with total function
$f_{01}(0) = b_0$, $f_{01}(1) = b_1$. -/
@[expose] def twoElemSplitTgt (b₀ b₁ : Fin 2) : FunctionalFrame (Fin 2) where
  nonempty_W := ⟨0⟩
  T _ := Fin 2
  nonempty_T _ := ⟨0⟩
  R _ t₁ t₂ := t₁ < t₂
  func
    | ⟨0, _⟩, ⟨1, _⟩ => fun t ↦ Part.some (if t = 0 then b₀ else b₁)
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ ↦ Part.none
    | ⟨0, _⟩, ⟨_ + 2, _⟩ => fun _ ↦ Part.none
    | ⟨_ + 1, _⟩, _ => fun _ ↦ Part.none

private def twoElemSplitPMorphism (b₀ b₁ : Fin 2) :
    SurjectiveFramePMorphism (twoElemSplitSrc b₀ b₁) (twoElemSplitTgt b₀ b₁) where
  toFun c := ⟨if c.1 = 0 then 0 else 1, c.2⟩
  surj := by
    rintro ⟨⟨_ | _ | _, hw⟩, t⟩
    · exact ⟨⟨0, t⟩, rfl⟩
    · exact ⟨⟨1, t⟩, rfl⟩
    · omega
  map_rel := by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨hEq, hR⟩; cases hEq; exact ⟨rfl, hR⟩
  back_rel := by rintro ⟨w, _⟩ ⟨_, s⟩ ⟨hEq, hR⟩; cases hEq; exact ⟨⟨w, s⟩, ⟨rfl, hR⟩, rfl⟩
  back_rel_inv := by rintro ⟨w, _⟩ ⟨_, s⟩ ⟨hEq, hR⟩; cases hEq; exact ⟨⟨w, s⟩, ⟨rfl, hR⟩, rfl⟩
  map_func := by
    rintro ⟨⟨_ | _, _⟩, t⟩ s₁ hs
    · rcases s₁ with ⟨⟨_ | _ | _ | _, hm⟩, u⟩
      · exact False.elim ((twoElemSplitSrc b₀ b₁).mem_fwImage_singleton.mp hs).1
      · rcases (twoElemSplitSrc b₀ b₁).mem_fwImage_singleton.mp hs with ⟨ht, hEq⟩
        cases ht; cases hEq
        exact (twoElemSplitTgt b₀ b₁).mem_fwImage_singleton.mpr (Part.mem_some b₀)
      · rcases (twoElemSplitSrc b₀ b₁).mem_fwImage_singleton.mp hs with ⟨ht, hEq⟩
        cases ht; cases hEq
        exact (twoElemSplitTgt b₀ b₁).mem_fwImage_singleton.mpr (Part.mem_some b₁)
      · omega
    · exact False.elim ((twoElemSplitSrc b₀ b₁).mem_fwImage_singleton.mp hs).1
  back_func := by
    rintro ⟨⟨_ | _, _⟩, t⟩ ⟨⟨_ | _ | _, hm⟩, u⟩ hs
    · exact False.elim ((twoElemSplitTgt b₀ b₁).mem_fwImage_singleton.mp hs).1
    · rcases t with ⟨_ | _ | _, ht⟩
      · rcases (twoElemSplitTgt b₀ b₁).mem_fwImage_singleton.mp hs with ⟨_, hEq⟩
        cases hEq
        exact ⟨⟨1, b₀⟩, (twoElemSplitSrc b₀ b₁).mem_fwImage_singleton.mpr ⟨rfl, rfl⟩, rfl⟩
      · rcases (twoElemSplitTgt b₀ b₁).mem_fwImage_singleton.mp hs with ⟨_, hEq⟩
        cases hEq
        exact ⟨⟨2, b₁⟩, (twoElemSplitSrc b₀ b₁).mem_fwImage_singleton.mpr ⟨rfl, rfl⟩, rfl⟩
      · omega
    · omega
    · exact False.elim ((twoElemSplitTgt b₀ b₁).mem_fwImage_singleton.mp hs).1
    · exact False.elim ((twoElemSplitTgt b₀ b₁).mem_fwImage_singleton.mp hs).1
    · omega

private lemma twoElemSplitSrc_hasFunc_cases {b₀ b₁ : Fin 2} {w w' : Fin 3}
    (h : (twoElemSplitSrc b₀ b₁).hasFunc w w') :
    (w = 0 ∧ w' = 1) ∨ (w = 0 ∧ w' = 2) := by
  rcases w with ⟨_ | _, hw⟩
  · rcases w' with ⟨_ | _ | _ | _, hw'⟩
    · rcases h with ⟨_, ht⟩; exact False.elim ht
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · omega
  · rcases h with ⟨_, ht⟩; exact False.elim ht

/-- Left three-flow strict-linear-order counterexample frame for monotonicity and constancy, with
two-element flows $1_w < 2_w$, $3_v < 4_v$, $5_u < 6_u$ and singleton-domain functions
$f_{wv}(1_w) = 4_v$, $f_{wu}(2_w) = 5_u$. -/
@[expose] def figIncSrc : FunctionalFrame (Fin 3) := twoElemSplitSrc 1 0

/-- Right two-flow strict-linear-order counterexample frame for monotonicity and constancy, with
two-element flows $7_{w'} < 8_{w'}$, $9_{v'} < 10_{v'}$ and order-reversing function
$f_{w'v'}(7_{w'}) = 10_{v'}$, $f_{w'v'}(8_{w'}) = 9_{v'}$. -/
@[expose] def figIncTgt : FunctionalFrame (Fin 2) := twoElemSplitTgt 1 0

/-- Surjective frame p-morphism $Z = \{(1_w, 7_{w'}), (2_w, 8_{w'}), (3_v, 9_{v'}),
(4_v, 10_{v'}), (5_u, 9_{v'}), (6_u, 10_{v'})\}$ from `figIncSrc` onto `figIncTgt`. -/
def figIncPMorphism : SurjectiveFramePMorphism figIncSrc figIncTgt := twoElemSplitPMorphism 1 0

/-- Left three-flow strict-linear-order counterexample frame for antitonicity and strict
antitonicity, with two-element flows $1_w < 2_w$, $3_v < 4_v$, $5_u < 6_u$ and singleton-domain
functions $f_{wv}(1_w) = 3_v$, $f_{wu}(2_w) = 6_u$. -/
@[expose] def figDecSrc : FunctionalFrame (Fin 3) := twoElemSplitSrc 0 1

/-- Right two-flow strict-linear-order counterexample frame for antitonicity and strict
antitonicity, with two-element flows $7_{w'} < 8_{w'}$, $9_{v'} < 10_{v'}$ and order-preserving
function $f_{w'v'}(7_{w'}) = 9_{v'}$, $f_{w'v'}(8_{w'}) = 10_{v'}$. -/
@[expose] def figDecTgt : FunctionalFrame (Fin 2) := twoElemSplitTgt 0 1

/-- Surjective frame p-morphism $Z = \{(1_w, 7_{w'}), (2_w, 8_{w'}), (3_v, 9_{v'}),
(4_v, 10_{v'}), (5_u, 9_{v'}), (6_u, 10_{v'})\}$ from `figDecSrc` onto `figDecTgt`. -/
def figDecPMorphism : SurjectiveFramePMorphism figDecSrc figDecTgt := twoElemSplitPMorphism 0 1

/-- Monotonicity is undefinable in $\mathbb{K}^{\mathsf{O}}$ across all five order types
$\mathsf{O}$ and both standard and strict temporal interpretations. -/
theorem not_isDefinableIn_monotonicity_orderFrameClass {V : Type*} {sem : TemporalSem}
    {O : OrderType} :
    ¬ IsDefinableIn sem V .monotonicity (orderFrameClass.{u} O) := by
  refine not_isDefinableIn_orderFrameClass_of_sLO_pmorphism
    figIncSrc figIncTgt (fun _ ↦ isStrictLinearOrderRel_fin2_lt)
    (fun _ ↦ isStrictLinearOrderRel_fin2_lt) figIncPMorphism ?_ ?_
  · intro w w' h a₁ a₂ _ _ hb₁ hb₂ ha₂
    rcases twoElemSplitSrc_hasFunc_cases (b₀ := 1) (b₁ := 0) h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (ha₂.2 (Eq.trans hb₂.1 (Eq.symm hb₁.1)))
    · exact False.elim (ha₂.2 (Eq.trans hb₂.1 (Eq.symm hb₁.1)))
  · intro hmon
    have ha : (1 : Fin 2) ∈ strictSucc (figIncTgt.R 0) (0 : Fin 2) := by
      change (0 : Fin 2) < 1 ∧ (1 : Fin 2) ≠ 0; decide
    rcases (mem_weakSucc (figIncTgt.R 1)).mp
      (hmon 0 1 ⟨(0 : Fin 2), trivial⟩ (Part.mem_some (1 : Fin 2))
        (Part.mem_some (0 : Fin 2)) ha) with hlt | hEq
    · have h : (1 : Fin 2) < 0 := hlt; exact absurd h (by decide)
    · have h : (0 : Fin 2) = 1 := hEq; exact absurd h (by decide)

/-- Constancy is undefinable in $\mathbb{K}^{\mathsf{O}}$ across all five order types $\mathsf{O}$
and both standard and strict temporal interpretations. -/
theorem not_isDefinableIn_constancy_orderFrameClass {V : Type*} {sem : TemporalSem}
    {O : OrderType} :
    ¬ IsDefinableIn sem V .constancy (orderFrameClass.{u} O) := by
  refine not_isDefinableIn_orderFrameClass_of_sLO_pmorphism
    figIncSrc figIncTgt (fun _ ↦ isStrictLinearOrderRel_fin2_lt)
    (fun _ ↦ isStrictLinearOrderRel_fin2_lt) figIncPMorphism ?_ ?_
  · intro w w' h _ _ b₁ b₂ hb₁ hb₂
    rcases twoElemSplitSrc_hasFunc_cases (b₀ := 1) (b₁ := 0) h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Eq.trans (Eq.symm hb₁.2) hb₂.2
    · exact Eq.trans (Eq.symm hb₁.2) hb₂.2
  · intro hcon
    have hEq : (1 : Fin 2) = 0 :=
      hcon 0 1 ⟨(0 : Fin 2), trivial⟩ (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2))
        (Part.mem_some (1 : Fin 2)) (Part.mem_some (0 : Fin 2))
    exact absurd hEq (by decide)

/-- Antitonicity is undefinable in $\mathbb{K}^{\mathsf{O}}$ across all five order types
$\mathsf{O}$ and both standard and strict temporal interpretations. -/
theorem not_isDefinableIn_antitonicity_orderFrameClass {V : Type*} {sem : TemporalSem}
    {O : OrderType} :
    ¬ IsDefinableIn sem V .antitonicity (orderFrameClass.{u} O) := by
  refine not_isDefinableIn_orderFrameClass_of_sLO_pmorphism
    figDecSrc figDecTgt (fun _ ↦ isStrictLinearOrderRel_fin2_lt)
    (fun _ ↦ isStrictLinearOrderRel_fin2_lt) figDecPMorphism ?_ ?_
  · intro w w' h a₁ a₂ _ _ hb₁ hb₂ ha₂
    rcases twoElemSplitSrc_hasFunc_cases (b₀ := 0) (b₁ := 1) h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (ha₂.2 (Eq.trans hb₂.1 (Eq.symm hb₁.1)))
    · exact False.elim (ha₂.2 (Eq.trans hb₂.1 (Eq.symm hb₁.1)))
  · intro hdec
    have ha : (1 : Fin 2) ∈ strictSucc (figDecTgt.R 0) (0 : Fin 2) := by
      change (0 : Fin 2) < 1 ∧ (1 : Fin 2) ≠ 0; decide
    rcases (mem_weakPred (figDecTgt.R 1)).mp
      (hdec 0 1 ⟨(0 : Fin 2), trivial⟩ (Part.mem_some (0 : Fin 2))
        (Part.mem_some (1 : Fin 2)) ha) with hlt | hEq
    · have h : (1 : Fin 2) < 0 := hlt; exact absurd h (by decide)
    · have h : (1 : Fin 2) = 0 := hEq; exact absurd h (by decide)

/-- Strict antitonicity is undefinable in $\mathbb{K}^{\mathsf{O}}$ across all five order types
$\mathsf{O}$ and both standard and strict temporal interpretations. -/
theorem not_isDefinableIn_strictAntitonicity_orderFrameClass {V : Type*} {sem : TemporalSem}
    {O : OrderType} :
    ¬ IsDefinableIn sem V .strictAntitonicity (orderFrameClass.{u} O) := by
  refine not_isDefinableIn_orderFrameClass_of_sLO_pmorphism
    figDecSrc figDecTgt (fun _ ↦ isStrictLinearOrderRel_fin2_lt)
    (fun _ ↦ isStrictLinearOrderRel_fin2_lt) figDecPMorphism ?_ ?_
  · intro w w' h a₁ a₂ _ _ hb₁ hb₂ ha₂
    rcases twoElemSplitSrc_hasFunc_cases (b₀ := 0) (b₁ := 1) h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (ha₂.2 (Eq.trans hb₂.1 (Eq.symm hb₁.1)))
    · exact False.elim (ha₂.2 (Eq.trans hb₂.1 (Eq.symm hb₁.1)))
  · intro hdec
    have ha : (1 : Fin 2) ∈ strictSucc (figDecTgt.R 0) (0 : Fin 2) := by
      change (0 : Fin 2) < 1 ∧ (1 : Fin 2) ≠ 0; decide
    have h : (1 : Fin 2) < 0 := (hdec 0 1 ⟨(0 : Fin 2), trivial⟩
      (Part.mem_some (0 : Fin 2)) (Part.mem_some (1 : Fin 2)) ha).1
    exact absurd h (by decide)

end UndefinabilityGallery

/-! ### Part 3: Main Multiflow Classification Theorems (Section 3 & Subsection 3.2) -/

section MainClassification

/-- Totality is definable in $\mathbb{K}^{\mathsf{O}}$ (under either standard or strict temporal
semantics) iff $\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$. -/
theorem isDefinableIn_totality_orderFrameClass_iff {V : Type*} [Nonempty V]
    {sem : TemporalSem} {O : OrderType} :
    IsDefinableIn sem V .totality (orderFrameClass.{u} O) ↔ O = .LO ∨ O = .sLO := by
  cases O
  · exact iff_of_false (not_isDefinableIn_totality_orderFrameClass (Or.inl rfl)) (by decide)
  · exact iff_of_false
      (not_isDefinableIn_totality_orderFrameClass (Or.inr (Or.inl rfl))) (by decide)
  · exact iff_of_false
      (not_isDefinableIn_totality_orderFrameClass (Or.inr (Or.inr rfl))) (by decide)
  · exact iff_of_true (isDefinableIn_totality_orderFrameClass (Or.inl rfl)) (Or.inl rfl)
  · exact iff_of_true (isDefinableIn_totality_orderFrameClass (Or.inr rfl)) (Or.inr rfl)

/-- Surjectivity is definable in $\mathbb{K}^{\mathsf{O}}$ (under either standard or strict
temporal semantics) iff $\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$. -/
theorem isDefinableIn_surjectivity_orderFrameClass_iff {V : Type*} [Nonempty V]
    {sem : TemporalSem} {O : OrderType} :
    IsDefinableIn sem V .surjectivity (orderFrameClass.{u} O) ↔ O = .LO ∨ O = .sLO := by
  cases O
  · exact iff_of_false (not_isDefinableIn_surjectivity_orderFrameClass (Or.inl rfl)) (by decide)
  · exact iff_of_false
      (not_isDefinableIn_surjectivity_orderFrameClass (Or.inr (Or.inl rfl))) (by decide)
  · exact iff_of_false
      (not_isDefinableIn_surjectivity_orderFrameClass (Or.inr (Or.inr rfl))) (by decide)
  · exact iff_of_true (isDefinableIn_surjectivity_orderFrameClass (Or.inl rfl)) (Or.inl rfl)
  · exact iff_of_true (isDefinableIn_surjectivity_orderFrameClass (Or.inr rfl)) (Or.inr rfl)

/-- Every functional property other than totality and surjectivity is undefinable in
$\mathbb{K}^{\mathsf{O}}$ across all five order types $\mathsf{O}$ and both standard and strict
temporal interpretations. -/
theorem not_isDefinableIn_orderFrameClass_of_ne {V : Type*} {sem : TemporalSem}
    {P : FuncProp} {O : OrderType} (hTot : P ≠ .totality) (hSurj : P ≠ .surjectivity) :
    ¬ IsDefinableIn sem V P (orderFrameClass.{u} O) := by
  cases P
  · exact False.elim (hTot rfl)
  · exact not_isDefinableIn_nonTotality_orderFrameClass
  · exact not_isDefinableIn_injectivity_orderFrameClass
  · exact False.elim (hSurj rfl)
  · exact not_isDefinableIn_monotonicity_orderFrameClass
  · exact not_isDefinableIn_strictMonotonicity_orderFrameClass
  · exact not_isDefinableIn_antitonicity_orderFrameClass
  · exact not_isDefinableIn_strictAntitonicity_orderFrameClass
  · exact not_isDefinableIn_constancy_orderFrameClass

/-- Main classification of definability in the multiflow language $L_{T\times W}$ (under both the
standard interpretation $G, H$ and the strict interpretation $G^\ast, H^\ast$): a functional
property $P$ is definable in $\mathbb{K}^{\mathsf{O}}$ iff
$P \in \{\text{totality}, \text{surjectivity}\}$ and
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$. -/
theorem isDefinableIn_orderFrameClass_iff {V : Type*} [Nonempty V]
    {sem : TemporalSem} {P : FuncProp} {O : OrderType} :
    IsDefinableIn sem V P (orderFrameClass.{u} O) ↔
      (P = .totality ∨ P = .surjectivity) ∧ (O = .LO ∨ O = .sLO) := by
  cases P
  · simp [isDefinableIn_totality_orderFrameClass_iff]
  · simp [not_isDefinableIn_nonTotality_orderFrameClass]
  · simp [not_isDefinableIn_injectivity_orderFrameClass]
  · simp [isDefinableIn_surjectivity_orderFrameClass_iff]
  · simp [not_isDefinableIn_monotonicity_orderFrameClass]
  · simp [not_isDefinableIn_strictMonotonicity_orderFrameClass]
  · simp [not_isDefinableIn_antitonicity_orderFrameClass]
  · simp [not_isDefinableIn_strictAntitonicity_orderFrameClass]
  · simp [not_isDefinableIn_constancy_orderFrameClass]

/-- Invariance of multiflow definability between the strict ($G^\ast, H^\ast$) and standard
($G, H$) temporal interpretations across all functional properties and order types. -/
theorem isDefinableIn_strict_orderFrameClass_iff_standard {V : Type*} [Nonempty V]
    {P : FuncProp} {O : OrderType} :
    IsDefinableIn .strict V P (orderFrameClass.{u} O) ↔
      IsDefinableIn .standard V P (orderFrameClass.{u} O) := by
  rw [isDefinableIn_orderFrameClass_iff, isDefinableIn_orderFrameClass_iff]

end MainClassification

/-! ### Part 4: Expressive Divergence of Standard vs. Strict Temporal Semantics (Section 3.1) -/

section ExpressiveDivergence

/-- Every propositional variable (as well as $\bot$) has identical truth sets under the standard
and strict temporal interpretations across all functional models. -/
theorem exists_formula_invariant_standard_strict {V : Type*} [Nonempty V] :
    ∃ A : Formula V, ∀ {W : Type u} (F : FunctionalFrame W) (M : FunctionalModel F V),
      A.truthSet .standard M = A.truthSet .strict M :=
  let ⟨p⟩ := ‹Nonempty V›
  ⟨.var p, fun _ _ ↦ rfl⟩

private def reflSinglePointFrame : FunctionalFrame (ULift.{u} Unit) where
  nonempty_W := ⟨ULift.up ()⟩
  T _ := ULift.{u} Unit
  nonempty_T _ := ⟨ULift.up ()⟩
  R _ _ _ := True
  func _ _ _ := Part.none

private def irreflSinglePointFrame : FunctionalFrame (ULift.{u} Unit) where
  nonempty_W := ⟨ULift.up ()⟩
  T _ := ULift.{u} Unit
  nonempty_T _ := ⟨ULift.up ()⟩
  R _ _ _ := False
  func _ _ _ := Part.none

private def twoPointLinearFrame : FunctionalFrame (ULift.{u} Unit) where
  nonempty_W := ⟨ULift.up ()⟩
  T _ := ULift.{u} (Fin 2)
  nonempty_T _ := ⟨ULift.up (0 : Fin 2)⟩
  R _ t₁ t₂ := t₁.down ≤ t₂.down
  func _ _ _ := Part.none

private lemma reflSinglePointFrame_isPurelyTemporal :
    reflSinglePointFrame.{u}.IsPurelyTemporal :=
  reflSinglePointFrame.{u}.isPurelyTemporal_iff.mpr fun _ _ ⟨_, h⟩ ↦ h

private lemma irreflSinglePointFrame_isPurelyTemporal :
    irreflSinglePointFrame.{u}.IsPurelyTemporal :=
  irreflSinglePointFrame.{u}.isPurelyTemporal_iff.mpr fun _ _ ⟨_, h⟩ ↦ h

private lemma twoPointLinearFrame_isPurelyTemporal :
    twoPointLinearFrame.{u}.IsPurelyTemporal :=
  twoPointLinearFrame.{u}.isPurelyTemporal_iff.mpr fun _ _ ⟨_, h⟩ ↦ h

private lemma reflSinglePointFrame_isOfOrderType_LO :
    reflSinglePointFrame.{u}.IsOfOrderType .LO :=
  fun _ ↦ ⟨⟨⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩,
    by rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ _ _; rfl⟩, fun _ _ ↦ Or.inl trivial⟩

private lemma twoPointLinearFrame_isOfOrderType_LO :
    twoPointLinearFrame.{u}.IsOfOrderType .LO :=
  fun _ ↦ ⟨⟨⟨fun x ↦ Nat.le_refl x.down.val, fun _ _ _ h₁ h₂ ↦ Nat.le_trans h₁ h₂⟩,
    fun _ _ h₁ h₂ ↦ ULift.ext (Fin.ext (Nat.le_antisymm h₁ h₂))⟩,
    fun x y ↦ Nat.le_total x.down.val y.down.val⟩

/-- The standard temporal operator $G p$ cannot be expressed by any formula evaluated under the
strict interpretation across purely temporal frames. -/
theorem not_exists_strict_equiv_standard_G {V : Type*} (p : V) :
    ¬ ∃ B : Formula V, ∀ {W : Type u} (F : FunctionalFrame W), F.IsPurelyTemporal →
      ∀ M : FunctionalModel F V,
        (Formula.G (.var p)).truthSet .standard M = B.truthSet .strict M := by
  rintro ⟨B, hB⟩
  let M₁ : FunctionalModel reflSinglePointFrame.{u} V := ⟨fun _ ↦ ∅⟩
  let M₂ : FunctionalModel irreflSinglePointFrame.{u} V := ⟨fun _ ↦ ∅⟩
  let c₁ : reflSinglePointFrame.{u}.Coord := ⟨ULift.up (), ULift.up ()⟩
  let c₂ : irreflSinglePointFrame.{u}.Coord := ⟨ULift.up (), ULift.up ()⟩
  have hbisim : IsFunctionalBisimulation .strict M₁ M₂ (fun _ _ ↦ True) :=
    { nonempty := ⟨c₁, c₂, trivial⟩
      atoms := by intro _ _ _ _; exact Iff.rfl
      forth_rel := by rintro ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩ _ ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩ _ hR; exact False.elim (hR.2 rfl)
      back_rel := by rintro _ ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩ ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩ _ hR; exact False.elim (hR.2 rfl)
      forth_rel_inv := by rintro ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩ _ ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩ _ hR; exact False.elim (hR.2 rfl)
      back_rel_inv := by rintro _ ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩ ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩ _ hR; exact False.elim (hR.2 rfl)
      forth_func := by
        intro _ _ _ _ hs
        exact False.elim (reflSinglePointFrame.{u}.mem_fwImage_singleton.mp hs).1
      back_func := by
        intro _ _ _ _ hs
        exact False.elim (irreflSinglePointFrame.{u}.mem_fwImage_singleton.mp hs).1 }
  have hEqB : c₁ ∈ B.truthSet .strict M₁ ↔ c₂ ∈ B.truthSet .strict M₂ :=
    hbisim.satisfies_iff trivial B
  have h₁ := Set.ext_iff.mp
    (hB reflSinglePointFrame.{u} reflSinglePointFrame_isPurelyTemporal.{u} M₁) c₁
  have h₂ := Set.ext_iff.mp
    (hB irreflSinglePointFrame.{u} irreflSinglePointFrame_isPurelyTemporal.{u} M₂) c₂
  have hFalse : c₁ ∉ (Formula.G (.var p)).truthSet .standard M₁ := by
    intro h
    exact (Formula.mem_truthSet_G_standard.mp h) (ULift.up ()) trivial
  have hTrue : c₂ ∈ (Formula.G (.var p)).truthSet .standard M₂ :=
    Formula.mem_truthSet_G_standard.mpr fun _ hR ↦ False.elim hR
  exact hFalse (h₁.mpr (hEqB.mpr (h₂.mp hTrue)))

/-- The strict temporal operator $G^\ast p$ cannot be expressed by any formula evaluated under the
standard interpretation, even over purely temporal linearly ordered frames ($\mathsf{LO}$). -/
theorem not_exists_standard_equiv_strict_G {V : Type*} (p : V) :
    ¬ ∃ B : Formula V, ∀ {W : Type u} (F : FunctionalFrame W), F.IsPurelyTemporal →
      F.IsOfOrderType .LO → ∀ M : FunctionalModel F V,
        (Formula.G (.var p)).truthSet .strict M = B.truthSet .standard M := by
  rintro ⟨B, hB⟩
  let M₁ : FunctionalModel reflSinglePointFrame.{u} V := ⟨fun _ ↦ ∅⟩
  let M₂ : FunctionalModel twoPointLinearFrame.{u} V := ⟨fun _ ↦ ∅⟩
  let c₁ : reflSinglePointFrame.{u}.Coord := ⟨ULift.up (), ULift.up ()⟩
  let c₂ : twoPointLinearFrame.{u}.Coord := ⟨ULift.up (), ULift.up (0 : Fin 2)⟩
  have hbisim : IsFunctionalBisimulation .standard M₁ M₂ (fun _ _ ↦ True) :=
    { nonempty := ⟨c₁, c₂, trivial⟩
      atoms := by intro _ _ _ _; exact Iff.rfl
      forth_rel := by intro _ d₂ _ _ _; exact ⟨d₂, ⟨rfl, Nat.le_refl d₂.2.down.val⟩, trivial⟩
      back_rel := by intro d₁ _ _ _ _; exact ⟨d₁, ⟨rfl, trivial⟩, trivial⟩
      forth_rel_inv := by intro _ d₂ _ _ _; exact ⟨d₂, ⟨rfl, Nat.le_refl d₂.2.down.val⟩, trivial⟩
      back_rel_inv := by intro d₁ _ _ _ _; exact ⟨d₁, ⟨rfl, trivial⟩, trivial⟩
      forth_func := by
        intro _ _ _ _ hs
        exact False.elim (reflSinglePointFrame.{u}.mem_fwImage_singleton.mp hs).1
      back_func := by
        intro _ _ _ _ hs
        exact False.elim (twoPointLinearFrame.{u}.mem_fwImage_singleton.mp hs).1 }
  have hEqB : c₁ ∈ B.truthSet .standard M₁ ↔ c₂ ∈ B.truthSet .standard M₂ :=
    hbisim.satisfies_iff trivial B
  have h₁ := Set.ext_iff.mp
    (hB reflSinglePointFrame.{u} reflSinglePointFrame_isPurelyTemporal.{u}
      reflSinglePointFrame_isOfOrderType_LO.{u} M₁) c₁
  have h₂ := Set.ext_iff.mp
    (hB twoPointLinearFrame.{u} twoPointLinearFrame_isPurelyTemporal.{u}
      twoPointLinearFrame_isOfOrderType_LO.{u} M₂) c₂
  have hTrue : c₁ ∈ (Formula.G (.var p)).truthSet .strict M₁ :=
    Formula.mem_truthSet_G_strict.mpr (by rintro ⟨⟨⟩⟩ hs; exact False.elim (hs.2 rfl))
  have hFalse : c₂ ∉ (Formula.G (.var p)).truthSet .strict M₂ := by
    intro h
    have hmem : ULift.up (1 : Fin 2) ∈
        strictSucc (twoPointLinearFrame.{u}.R (ULift.up ())) (ULift.up (0 : Fin 2)) := by
      change (0 : Fin 2) ≤ 1 ∧ ULift.up (1 : Fin 2) ≠ ULift.up (0 : Fin 2)
      refine ⟨by decide, fun hEq ↦ absurd (ULift.up.inj hEq) (by decide)⟩
    exact (Formula.mem_truthSet_G_strict.mp h) (ULift.up (1 : Fin 2)) hmem
  exact hFalse (h₂.mpr (hEqB.mp (h₁.mp hTrue)))

end ExpressiveDivergence

end Papers.arxiv_2607_01110
