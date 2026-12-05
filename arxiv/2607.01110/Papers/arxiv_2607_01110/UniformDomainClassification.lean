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

public import Papers.arxiv_2607_01110.UniformDomain

/-!
# U-Dom Order-Preservation Schemas and Coincidence with Minimal Frames

This module completes the formalization of Section 4.3.2 of Alfredo Burrieza, *"Definability of
Functional Properties in the Basic Modal-Temporal Language over Ordered Frames"*
(`arXiv:2607.01110v1`):

- **U-Dom defining schemas for monotonicity, strict monotonicity, antitonicity, and strict
  antitonicity**: frame-validity equivalences and `SingleFormulaDefinesPropIn` theorems over
  `udomOrderFrameClass O` under both the standard ($G, H$) and strict ($G^\ast, H^\ast$) temporal
  interpretations (`validInFrame_formUDInc_standard_iff_monotonicity_of_isUDom`,
  `validInFrame_formUDStrInc_strict_iff_monotonicity_of_isUDom`,
  `validInFrame_formUDInc_strict_iff_strictMonotonicity_of_isUDom`,
  `validInFrame_formUDDec_standard_iff_antitonicity_of_isUDom`,
  `validInFrame_formUDStrDec_strict_iff_antitonicity_of_isUDom`,
  `validInFrame_formUDDec_strict_iff_strictAntitonicity_of_isUDom`).
- **Counterexample for transposed strict-semantics schema labels**: explicit 1-flow U-Dom frame
  `udomStrictLabelCounterexample` (and its order-typed family `udomStrictLabelFrame O` across all
  five order types) witnessing that under $(G^\ast, H^\ast)$, `formUDStrInc` / `formUDStrDec`
  define monotonicity / antitonicity while `formUDInc` / `formUDDec` define strict monotonicity /
  strict antitonicity.
- **Coincidence with minimal frames (Theorem 4.12)**: for every
  order type $\mathsf{O}$ and functional property $P$, definability in `udomOrderFrameClass O`
  coincides with definability in `minimalOrderFrameClass O`
  (`isDefinableIn_udomOrderFrameClass_iff_minimalOrderFrameClass`), together with explicit
  corollaries for non-linear undefinability of the five hard-core properties, definability of the
  four order-preservation/reversal properties, and maximal definability in linear orders.

## Main declarations

- `Papers.arxiv_2607_01110.validInFrame_formUDInc_standard_iff_monotonicity_of_isUDom`,
  `Papers.arxiv_2607_01110.validInFrame_formUDStrInc_strict_iff_monotonicity_of_isUDom`,
  `Papers.arxiv_2607_01110.validInFrame_formUDInc_strict_iff_strictMonotonicity_of_isUDom`,
  `Papers.arxiv_2607_01110.validInFrame_formUDDec_standard_iff_antitonicity_of_isUDom`,
  `Papers.arxiv_2607_01110.validInFrame_formUDStrDec_strict_iff_antitonicity_of_isUDom`,
  `Papers.arxiv_2607_01110.validInFrame_formUDDec_strict_iff_strictAntitonicity_of_isUDom`
- `Papers.arxiv_2607_01110.udomStrictLabelCounterexample`,
  `Papers.arxiv_2607_01110.udomStrictLabelFrame`,
  `Papers.arxiv_2607_01110.udomStrictLabelFrame_counterexample`
- `Papers.arxiv_2607_01110.isDefinableIn_udomOrderFrameClass_iff_minimalOrderFrameClass`,
  `Papers.arxiv_2607_01110.isDefinableIn_udomOrderFrameClass_iff`,
  `Papers.arxiv_2607_01110.exists_singleFormula_modalDepth_le_one_of_isDefinableIn_udom`

## Source correspondence

- `Functional_definibilidad_ordered_frames.tex`:
  - Section 4.3.2 U-Dom defining schemas under $(G, H)$ and $(G^\ast, H^\ast)$ (lines 1320–1343)
  - Section 4.3.2 `\label{thm:udom-coincidence}` (Theorem 4.12, lines 1345–1359)

## Formalization Notes

- **Strict-semantics U-Dom formula labels (Section 4.3.2, lines 1338–1341 of
  `arXiv:2607.01110v1`)**:
  Under the standard interpretation (lines 1326–1329), $(UD\text{-}Inc)$ and $(UD\text{-}Dec)$
  denote the monotonicity and antitonicity formulas for non-strict orders, while
  $(UD\text{-}StrInc) : \square(p \land Gp) \to (\square\bot \lor G\square p)$ and
  $(UD\text{-}StrDec) : \square(p \land Gp) \to (\square\bot \lor H\square p)$ denote the
  monotonicity and antitonicity formulas for strict orders. In lines 1338–1341, carrying those
  same names over to the strict temporal interpretation ($G^\ast, H^\ast$) where the distinction
  between non-strict and strict orders disappears swaps the apparent roles of ordinary vs. strict
  monotonicity/antitonicity: as aligned with Lemma 4.8(1b), Lemma 4.9(2), and Table A.2, under
  $(G^\ast, H^\ast)$ across all five order types it is $(UD\text{-}StrInc)_\ast :
  \square(p \land G^\ast p) \to (\square\bot \lor G^\ast\square p)$ and $(UD\text{-}StrDec)_\ast :
  \square(p \land G^\ast p) \to (\square\bot \lor H^\ast\square p)$ that define monotonicity and
  antitonicity, whereas $(UD\text{-}Inc)_\ast : \square G^\ast p \to (\square\bot \lor
  G^\ast\square p)$ and $(UD\text{-}Dec)_\ast : \square G^\ast p \to (\square\bot \lor
  H^\ast\square p)$ define strict monotonicity and strict antitonicity. This is witnessed across
  all five order types by the 1-flow U-Dom constant frame `udomStrictLabelFrame O`
  (`udomStrictLabelFrame_counterexample`).
-/

public section

namespace Papers.arxiv_2607_01110

open Set

universe u

/-! ### U-Dom Order-Preservation and Order-Reversal Schemas -/

section UDomOrderSchemas

variable {W : Type u} {V : Type*} {F : FunctionalFrame W}

private lemma self_subset_setWeakSucc' {α : Type*} (R : α → α → Prop) (Y : Set α) :
    Y ⊆ setWeakSucc R Y :=
  fun a ha ↦ (mem_setWeakSucc R).mpr ⟨a, ha, self_mem_weakSucc R a⟩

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

/-! #### Monotonicity (`formUDInc` and `formUDStrInc`) -/

/-- Over reflexive ordered U-Dom frames ($\mathsf{O} \in \{\mathsf{PRE}, \mathsf{PO},
\mathsf{LO}\}$) under the standard temporal interpretation,
$(UD\text{-}Inc) : \square Gp \to (\square\bot \lor G\square p)$ is valid in $\Sigma$ iff $\Sigma$
satisfies monotonicity. -/
theorem validInFrame_formUDInc_standard_iff_monotonicity_of_isUDom
    {O : OrderType} (hO : O = .PRE ∨ O = .PO ∨ O = .LO) (hF : F.IsOfOrderType O)
    (hU : F.IsUDom) (p : V) :
    (Formula.formUDInc p).ValidInFrame .standard F ↔ F.SatisfiesFuncProp .monotonicity := by
  have hrefl : ∀ (w : W) (s : F.T w), F.R w s s := fun w s ↦ (hF w).refl hO s
  rw [Formula.formUDInc_eq, F.satisfiesFuncProp_monotonicity_iff_of_isUDom hU,
    validInFrame_imp_box_or_box_bot_iff
      (setWeakSucc F.coordRel)
      (fun w t ↦ F.fwImage w (strictSucc (F.R w) t) ∪ F.fwImage w {t})
      (fun M w t ↦ (F.setWeakSucc_subset_truthSet_standard_iff (A := .var p) hrefl _).symm)
      (fun M w t ↦ mem_G_box_standard_refl_iff hrefl M p w t)]
  refine forall₂_congr fun w t ↦ imp_congr_right fun _ ↦ ?_
  rw [union_subset_iff]
  exact and_iff_left (self_subset_setWeakSucc' F.coordRel _)

/-- Over any U-Dom functional frame under the strict temporal interpretation ($G^\ast, H^\ast$),
$\square(p \land G^\ast p) \to (\square\bot \lor G^\ast\square p)$ (`Formula.formUDStrInc p`) is
valid in $\Sigma$ iff $\Sigma$ satisfies monotonicity. -/
theorem validInFrame_formUDStrInc_strict_iff_monotonicity_of_isUDom
    (hU : F.IsUDom) (p : V) :
    (Formula.formUDStrInc p).ValidInFrame .strict F ↔ F.SatisfiesFuncProp .monotonicity := by
  rw [Formula.formUDStrInc_eq, F.satisfiesFuncProp_monotonicity_iff_of_isUDom hU]
  exact validInFrame_imp_box_or_box_bot_iff
    (setWeakSucc F.coordRel)
    (fun w t ↦ F.fwImage w (strictSucc (F.R w) t))
    (fun M w t ↦ (F.setWeakSucc_subset_truthSet_strict_iff (A := .var p) _).symm)
    (fun M w t ↦ mem_G_box_strict_iff M p w t)

/-- Over strict ordered U-Dom frames ($\mathsf{O} \in \{\mathsf{sPRE}, \mathsf{sLO}\}$) under the
standard temporal interpretation,
$(UD\text{-}StrInc) : \square(p \land Gp) \to (\square\bot \lor G\square p)$ is valid in $\Sigma$
iff $\Sigma$ satisfies monotonicity. -/
theorem validInFrame_formUDStrInc_standard_iff_monotonicity_of_isUDom
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hU : F.IsUDom) (p : V) :
    (Formula.formUDStrInc p).ValidInFrame .standard F ↔ F.SatisfiesFuncProp .monotonicity := by
  rw [validInFrame_standard_iff_strict_of_irrefl' (fun w s ↦ (hF w).irrefl hO s)]
  exact validInFrame_formUDStrInc_strict_iff_monotonicity_of_isUDom hU p

/-- Formula $(UD\text{-}Inc)$ defines monotonicity in `udomOrderFrameClass O` for reflexive order
types $\mathsf{O} \in \{\mathsf{PRE}, \mathsf{PO}, \mathsf{LO}\}$ under `.standard`. -/
theorem singleFormulaDefinesPropIn_monotonicity_udomOrderFrameClass_refl
    {O : OrderType} (hO : O = .PRE ∨ O = .PO ∨ O = .LO) (p : V) :
    SingleFormulaDefinesPropIn .standard (Formula.formUDInc p) .monotonicity
      (udomOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ hF hU ↦
    validInFrame_formUDInc_standard_iff_monotonicity_of_isUDom hO hF hU p

/-- Formula $(UD\text{-}StrInc)$ defines monotonicity in `udomOrderFrameClass O` for strict order
types $\mathsf{O} \in \{\mathsf{sPRE}, \mathsf{sLO}\}$ under `.standard`. -/
theorem singleFormulaDefinesPropIn_monotonicity_udomOrderFrameClass_irrefl
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (p : V) :
    SingleFormulaDefinesPropIn .standard (Formula.formUDStrInc p) .monotonicity
      (udomOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ hF hU ↦
    validInFrame_formUDStrInc_standard_iff_monotonicity_of_isUDom hO hF hU p

/-- Formula `Formula.formUDStrInc p` ($\square(p \land G^\ast p) \to (\square\bot \lor
G^\ast\square p)$) defines monotonicity in `udomOrderFrameClass O` across all five order types
under the strict temporal interpretation. -/
theorem singleFormulaDefinesPropIn_monotonicity_udomOrderFrameClass_strict
    (O : OrderType) (p : V) :
    SingleFormulaDefinesPropIn .strict (Formula.formUDStrInc p) .monotonicity
      (udomOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ _ hU ↦
    validInFrame_formUDStrInc_strict_iff_monotonicity_of_isUDom hU p

/-! #### Strict Monotonicity (`formUDInc`) -/

/-- Over any U-Dom functional frame under the strict temporal interpretation ($G^\ast, H^\ast$),
$\square G^\ast p \to (\square\bot \lor G^\ast\square p)$ (`Formula.formUDInc p`) is valid in
$\Sigma$ iff $\Sigma$ satisfies strict monotonicity. -/
theorem validInFrame_formUDInc_strict_iff_strictMonotonicity_of_isUDom
    (hU : F.IsUDom) (p : V) :
    (Formula.formUDInc p).ValidInFrame .strict F ↔
      F.SatisfiesFuncProp .strictMonotonicity := by
  rw [Formula.formUDInc_eq, F.satisfiesFuncProp_strictMonotonicity_iff_of_isUDom hU]
  exact validInFrame_imp_box_or_box_bot_iff
    (setStrictSucc F.coordRel)
    (fun w t ↦ F.fwImage w (strictSucc (F.R w) t))
    (fun M w t ↦ (F.setStrictSucc_subset_truthSet_strict_iff (A := .var p) _).symm)
    (fun M w t ↦ mem_G_box_strict_iff M p w t)

/-- Over strict ordered U-Dom frames ($\mathsf{O} \in \{\mathsf{sPRE}, \mathsf{sLO}\}$) under the
standard temporal interpretation,
$(UD\text{-}Inc) : \square Gp \to (\square\bot \lor G\square p)$ is valid in $\Sigma$ iff $\Sigma$
satisfies strict monotonicity. -/
theorem validInFrame_formUDInc_standard_iff_strictMonotonicity_of_isUDom
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hU : F.IsUDom) (p : V) :
    (Formula.formUDInc p).ValidInFrame .standard F ↔
      F.SatisfiesFuncProp .strictMonotonicity := by
  rw [validInFrame_standard_iff_strict_of_irrefl' (fun w s ↦ (hF w).irrefl hO s)]
  exact validInFrame_formUDInc_strict_iff_strictMonotonicity_of_isUDom hU p

/-- Formula `Formula.formUDInc p` defines strict monotonicity in `udomOrderFrameClass O` for
$\mathsf{O} \in \{\mathsf{sPRE}, \mathsf{sLO}\}$ under `.standard`. -/
theorem singleFormulaDefinesPropIn_strictMonotonicity_udomOrderFrameClass_standard
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (p : V) :
    SingleFormulaDefinesPropIn .standard (Formula.formUDInc p) .strictMonotonicity
      (udomOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ hF hU ↦
    validInFrame_formUDInc_standard_iff_strictMonotonicity_of_isUDom hO hF hU p

/-- Formula `Formula.formUDInc p` ($\square G^\ast p \to (\square\bot \lor G^\ast\square p)$)
defines strict monotonicity in `udomOrderFrameClass O` across all five order types under the strict
temporal interpretation. -/
theorem singleFormulaDefinesPropIn_strictMonotonicity_udomOrderFrameClass_strict
    (O : OrderType) (p : V) :
    SingleFormulaDefinesPropIn .strict (Formula.formUDInc p) .strictMonotonicity
      (udomOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ _ hU ↦
    validInFrame_formUDInc_strict_iff_strictMonotonicity_of_isUDom hU p

/-! #### Antitonicity (`formUDDec` and `formUDStrDec`) -/

/-- Over reflexive ordered U-Dom frames ($\mathsf{O} \in \{\mathsf{PRE}, \mathsf{PO},
\mathsf{LO}\}$) under the standard temporal interpretation,
$(UD\text{-}Dec) : \square Gp \to (\square\bot \lor H\square p)$ is valid in $\Sigma$ iff $\Sigma$
satisfies antitonicity. -/
theorem validInFrame_formUDDec_standard_iff_antitonicity_of_isUDom
    {O : OrderType} (hO : O = .PRE ∨ O = .PO ∨ O = .LO) (hF : F.IsOfOrderType O)
    (hU : F.IsUDom) (p : V) :
    (Formula.formUDDec p).ValidInFrame .standard F ↔ F.SatisfiesFuncProp .antitonicity := by
  have hrefl : ∀ (w : W) (s : F.T w), F.R w s s := fun w s ↦ (hF w).refl hO s
  rw [Formula.formUDDec_eq, F.satisfiesFuncProp_antitonicity_iff_strictPred_of_isUDom hU,
    validInFrame_imp_box_or_box_bot_iff
      (setWeakSucc F.coordRel)
      (fun w t ↦ F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w {t})
      (fun M w t ↦ (F.setWeakSucc_subset_truthSet_standard_iff (A := .var p) hrefl _).symm)
      (fun M w t ↦ mem_H_box_standard_refl_iff hrefl M p w t)]
  refine forall₂_congr fun w t ↦ imp_congr_right fun _ ↦ ?_
  rw [union_subset_iff]
  exact and_iff_left (self_subset_setWeakSucc' F.coordRel _)

/-- Over any U-Dom functional frame under the strict temporal interpretation ($G^\ast, H^\ast$),
$\square(p \land G^\ast p) \to (\square\bot \lor H^\ast\square p)$ (`Formula.formUDStrDec p`) is
valid in $\Sigma$ iff $\Sigma$ satisfies antitonicity. -/
theorem validInFrame_formUDStrDec_strict_iff_antitonicity_of_isUDom
    (hU : F.IsUDom) (p : V) :
    (Formula.formUDStrDec p).ValidInFrame .strict F ↔ F.SatisfiesFuncProp .antitonicity := by
  rw [Formula.formUDStrDec_eq, F.satisfiesFuncProp_antitonicity_iff_strictPred_of_isUDom hU]
  exact validInFrame_imp_box_or_box_bot_iff
    (setWeakSucc F.coordRel)
    (fun w t ↦ F.fwImage w (strictPred (F.R w) t))
    (fun M w t ↦ (F.setWeakSucc_subset_truthSet_strict_iff (A := .var p) _).symm)
    (fun M w t ↦ mem_H_box_strict_iff M p w t)

/-- Over strict ordered U-Dom frames ($\mathsf{O} \in \{\mathsf{sPRE}, \mathsf{sLO}\}$) under the
standard temporal interpretation,
$(UD\text{-}StrDec) : \square(p \land Gp) \to (\square\bot \lor H\square p)$ is valid in $\Sigma$
iff $\Sigma$ satisfies antitonicity. -/
theorem validInFrame_formUDStrDec_standard_iff_antitonicity_of_isUDom
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hU : F.IsUDom) (p : V) :
    (Formula.formUDStrDec p).ValidInFrame .standard F ↔ F.SatisfiesFuncProp .antitonicity := by
  rw [validInFrame_standard_iff_strict_of_irrefl' (fun w s ↦ (hF w).irrefl hO s)]
  exact validInFrame_formUDStrDec_strict_iff_antitonicity_of_isUDom hU p

/-- Formula $(UD\text{-}Dec)$ defines antitonicity in `udomOrderFrameClass O` for reflexive order
types $\mathsf{O} \in \{\mathsf{PRE}, \mathsf{PO}, \mathsf{LO}\}$ under `.standard`. -/
theorem singleFormulaDefinesPropIn_antitonicity_udomOrderFrameClass_refl
    {O : OrderType} (hO : O = .PRE ∨ O = .PO ∨ O = .LO) (p : V) :
    SingleFormulaDefinesPropIn .standard (Formula.formUDDec p) .antitonicity
      (udomOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ hF hU ↦
    validInFrame_formUDDec_standard_iff_antitonicity_of_isUDom hO hF hU p

/-- Formula $(UD\text{-}StrDec)$ defines antitonicity in `udomOrderFrameClass O` for strict order
types $\mathsf{O} \in \{\mathsf{sPRE}, \mathsf{sLO}\}$ under `.standard`. -/
theorem singleFormulaDefinesPropIn_antitonicity_udomOrderFrameClass_irrefl
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (p : V) :
    SingleFormulaDefinesPropIn .standard (Formula.formUDStrDec p) .antitonicity
      (udomOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ hF hU ↦
    validInFrame_formUDStrDec_standard_iff_antitonicity_of_isUDom hO hF hU p

/-- Formula `Formula.formUDStrDec p` ($\square(p \land G^\ast p) \to (\square\bot \lor
H^\ast\square p)$) defines antitonicity in `udomOrderFrameClass O` across all five order types
under the strict temporal interpretation. -/
theorem singleFormulaDefinesPropIn_antitonicity_udomOrderFrameClass_strict
    (O : OrderType) (p : V) :
    SingleFormulaDefinesPropIn .strict (Formula.formUDStrDec p) .antitonicity
      (udomOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ _ hU ↦
    validInFrame_formUDStrDec_strict_iff_antitonicity_of_isUDom hU p

/-! #### Strict Antitonicity (`formUDDec`) -/

/-- Over any U-Dom functional frame under the strict temporal interpretation ($G^\ast, H^\ast$),
$\square G^\ast p \to (\square\bot \lor H^\ast\square p)$ (`Formula.formUDDec p`) is valid in
$\Sigma$ iff $\Sigma$ satisfies strict antitonicity. -/
theorem validInFrame_formUDDec_strict_iff_strictAntitonicity_of_isUDom
    (hU : F.IsUDom) (p : V) :
    (Formula.formUDDec p).ValidInFrame .strict F ↔
      F.SatisfiesFuncProp .strictAntitonicity := by
  rw [Formula.formUDDec_eq, F.satisfiesFuncProp_strictAntitonicity_iff_strictPred_of_isUDom hU]
  exact validInFrame_imp_box_or_box_bot_iff
    (setStrictSucc F.coordRel)
    (fun w t ↦ F.fwImage w (strictPred (F.R w) t))
    (fun M w t ↦ (F.setStrictSucc_subset_truthSet_strict_iff (A := .var p) _).symm)
    (fun M w t ↦ mem_H_box_strict_iff M p w t)

/-- Over strict ordered U-Dom frames ($\mathsf{O} \in \{\mathsf{sPRE}, \mathsf{sLO}\}$) under the
standard temporal interpretation,
$(UD\text{-}Dec) : \square Gp \to (\square\bot \lor H\square p)$ is valid in $\Sigma$ iff $\Sigma$
satisfies strict antitonicity. -/
theorem validInFrame_formUDDec_standard_iff_strictAntitonicity_of_isUDom
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hU : F.IsUDom) (p : V) :
    (Formula.formUDDec p).ValidInFrame .standard F ↔
      F.SatisfiesFuncProp .strictAntitonicity := by
  rw [validInFrame_standard_iff_strict_of_irrefl' (fun w s ↦ (hF w).irrefl hO s)]
  exact validInFrame_formUDDec_strict_iff_strictAntitonicity_of_isUDom hU p

/-- Formula `Formula.formUDDec p` defines strict antitonicity in `udomOrderFrameClass O` for
$\mathsf{O} \in \{\mathsf{sPRE}, \mathsf{sLO}\}$ under `.standard`. -/
theorem singleFormulaDefinesPropIn_strictAntitonicity_udomOrderFrameClass_standard
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (p : V) :
    SingleFormulaDefinesPropIn .standard (Formula.formUDDec p) .strictAntitonicity
      (udomOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ hF hU ↦
    validInFrame_formUDDec_standard_iff_strictAntitonicity_of_isUDom hO hF hU p

/-- Formula `Formula.formUDDec p` ($\square G^\ast p \to (\square\bot \lor H^\ast\square p)$)
defines strict antitonicity in `udomOrderFrameClass O` across all five order types under the strict
temporal interpretation. -/
theorem singleFormulaDefinesPropIn_strictAntitonicity_udomOrderFrameClass_strict
    (O : OrderType) (p : V) :
    SingleFormulaDefinesPropIn .strict (Formula.formUDDec p) .strictAntitonicity
      (udomOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_udom_of_iff fun _ _ hU ↦
    validInFrame_formUDDec_strict_iff_strictAntitonicity_of_isUDom hU p

end UDomOrderSchemas

/-! ### Counterexample for Transposed Strict-Semantics U-Dom Formula Labels -/

section StrictLabelCounterexample

/-- Single-flow U-Dom strict linear order frame over `Unit` with $T_{()} = \mathrm{Fin}\ 2$
($0 < 1$) and constant total accessibility map $f(0) = 0,\ f(1) = 0$. -/
@[expose] def udomStrictLabelCounterexample : FunctionalFrame Unit where
  nonempty_W := ⟨()⟩
  T _ := Fin 2
  nonempty_T _ := ⟨(0 : Fin 2)⟩
  R _ (t₁ t₂ : Fin 2) := t₁ < t₂
  func _ _ _ := Part.some (0 : Fin 2)

/-- Order-typed U-Dom counterexample frame for each of the five order types `O`: equal to
`udomStrictLabelCounterexample` for strict order types ($\mathsf{sPRE}, \mathsf{sLO}$) and to its
reflexive closure for reflexive order types ($\mathsf{PRE}, \mathsf{PO}, \mathsf{LO}$). -/
@[expose] def udomStrictLabelFrame (O : OrderType) : FunctionalFrame Unit :=
  match O with
  | .sPRE | .sLO => udomStrictLabelCounterexample
  | .PRE | .PO | .LO => udomStrictLabelCounterexample.reflClosure

/-- The 1-flow frame `udomStrictLabelCounterexample` is strictly linearly ordered. -/
theorem udomStrictLabelCounterexample_isOfOrderType_sLO :
    udomStrictLabelCounterexample.IsOfOrderType .sLO := fun _ ↦
  ⟨⟨fun x ↦ Nat.lt_irrefl x.val, fun _ _ _ hxy hyz ↦ Nat.lt_trans hxy hyz⟩,
    fun x y ↦ Nat.lt_trichotomy x.val y.val |> fun h ↦ by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr h)⟩

/-- The 1-flow frame `udomStrictLabelCounterexample` satisfies the Uniform-Domain constraint. -/
theorem udomStrictLabelCounterexample_isUDom : udomStrictLabelCounterexample.IsUDom :=
  (FunctionalFrame.isUDom_iff _).mpr fun _ _ _ _ _ ↦ rfl

/-- For every order type `O`, `udomStrictLabelFrame O` belongs to order class `O`. -/
theorem udomStrictLabelFrame_isOfOrderType (O : OrderType) :
    (udomStrictLabelFrame O).IsOfOrderType O := by
  have hsLO := udomStrictLabelCounterexample_isOfOrderType_sLO
  have hsPRE : udomStrictLabelCounterexample.IsOfOrderType .sPRE :=
    fun w ↦ (hsLO w).isStrictPreorderRel
  cases O
  · exact udomStrictLabelCounterexample.reflClosure_isOfOrderType_PRE hsPRE
  · exact hsPRE
  · exact udomStrictLabelCounterexample.reflClosure_isOfOrderType_PO hsPRE
  · exact udomStrictLabelCounterexample.reflClosure_isOfOrderType_LO hsLO
  · exact hsLO

/-- For every order type `O`, `udomStrictLabelFrame O` satisfies the Uniform-Domain constraint. -/
theorem udomStrictLabelFrame_isUDom (O : OrderType) : (udomStrictLabelFrame O).IsUDom := by
  cases O <;> first
    | exact udomStrictLabelCounterexample_isUDom
    | exact (udomStrictLabelCounterexample.reflClosure_isUDom_iff).mpr
        udomStrictLabelCounterexample_isUDom

/-- Across all five order types `O`, `udomStrictLabelFrame O` satisfies monotonicity. -/
theorem udomStrictLabelFrame_satisfiesFuncProp_monotonicity (O : OrderType) :
    (udomStrictLabelFrame O).SatisfiesFuncProp .monotonicity := by
  have hbase : udomStrictLabelCounterexample.SatisfiesFuncProp .monotonicity := by
    intro _ _ _ _ _ b₁ b₂ hb₁ hb₂ _
    have h₁ : b₁ = (0 : Fin 2) := Part.mem_some_iff.mp hb₁
    have h₂ : b₂ = (0 : Fin 2) := Part.mem_some_iff.mp hb₂
    subst h₁ h₂; exact self_mem_weakSucc _ _
  cases O <;> first | exact hbase |
    exact (udomStrictLabelCounterexample.reflClosure_satisfiesFuncProp_iff _).mpr hbase

/-- Across all five order types `O`, `udomStrictLabelFrame O` satisfies antitonicity. -/
theorem udomStrictLabelFrame_satisfiesFuncProp_antitonicity (O : OrderType) :
    (udomStrictLabelFrame O).SatisfiesFuncProp .antitonicity := by
  have hbase : udomStrictLabelCounterexample.SatisfiesFuncProp .antitonicity := by
    intro _ _ _ _ _ b₁ b₂ hb₁ hb₂ _
    have h₁ : b₁ = (0 : Fin 2) := Part.mem_some_iff.mp hb₁
    have h₂ : b₂ = (0 : Fin 2) := Part.mem_some_iff.mp hb₂
    subst h₁ h₂; exact self_mem_weakPred _ _
  cases O <;> first | exact hbase |
    exact (udomStrictLabelCounterexample.reflClosure_satisfiesFuncProp_iff _).mpr hbase

/-- Across all five order types `O`, `udomStrictLabelFrame O` fails strict monotonicity. -/
theorem udomStrictLabelFrame_not_satisfiesFuncProp_strictMonotonicity (O : OrderType) :
    ¬ (udomStrictLabelFrame O).SatisfiesFuncProp .strictMonotonicity := by
  have hbase : ¬ udomStrictLabelCounterexample.SatisfiesFuncProp .strictMonotonicity := by
    intro hstr
    have hw : udomStrictLabelCounterexample.hasFunc () () := ⟨(0 : Fin 2), trivial⟩
    have hne : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    have ha : (1 : Fin 2) ∈ strictSucc (udomStrictLabelCounterexample.R ()) (0 : Fin 2) :=
      ⟨Nat.zero_lt_one, hne⟩
    have hmem := hstr () () hw (Part.mem_some _) (Part.mem_some _) ha
    exact self_notMem_strictSucc _ (0 : Fin 2) hmem
  cases O <;> first | exact hbase |
    exact mt (udomStrictLabelCounterexample.reflClosure_satisfiesFuncProp_iff _).mp hbase

/-- Across all five order types `O`, `udomStrictLabelFrame O` fails strict antitonicity. -/
theorem udomStrictLabelFrame_not_satisfiesFuncProp_strictAntitonicity (O : OrderType) :
    ¬ (udomStrictLabelFrame O).SatisfiesFuncProp .strictAntitonicity := by
  have hbase : ¬ udomStrictLabelCounterexample.SatisfiesFuncProp .strictAntitonicity := by
    intro hstr
    have hw : udomStrictLabelCounterexample.hasFunc () () := ⟨(0 : Fin 2), trivial⟩
    have hne : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    have ha : (1 : Fin 2) ∈ strictSucc (udomStrictLabelCounterexample.R ()) (0 : Fin 2) :=
      ⟨Nat.zero_lt_one, hne⟩
    have hmem := hstr () () hw (Part.mem_some _) (Part.mem_some _) ha
    exact self_notMem_strictPred _ (0 : Fin 2) hmem
  cases O <;> first | exact hbase |
    exact mt (udomStrictLabelCounterexample.reflClosure_satisfiesFuncProp_iff _).mp hbase

/-- Across all five order types `O`, the U-Dom frame `udomStrictLabelFrame O` satisfies
monotonicity and antitonicity, fails strict monotonicity and strict antitonicity, validates
`formUDStrInc p` and `formUDStrDec p` under `.strict`, and falsifies `formUDInc p` and
`formUDDec p` under `.strict`. -/
theorem udomStrictLabelFrame_counterexample {V : Type*} (O : OrderType) (p : V) :
    (udomStrictLabelFrame O).IsOfOrderType O ∧
    (udomStrictLabelFrame O).IsUDom ∧
    (udomStrictLabelFrame O).SatisfiesFuncProp .monotonicity ∧
    (udomStrictLabelFrame O).SatisfiesFuncProp .antitonicity ∧
    ¬ (udomStrictLabelFrame O).SatisfiesFuncProp .strictMonotonicity ∧
    ¬ (udomStrictLabelFrame O).SatisfiesFuncProp .strictAntitonicity ∧
    (Formula.formUDStrInc p).ValidInFrame .strict (udomStrictLabelFrame O) ∧
    (Formula.formUDStrDec p).ValidInFrame .strict (udomStrictLabelFrame O) ∧
    ¬ (Formula.formUDInc p).ValidInFrame .strict (udomStrictLabelFrame O) ∧
    ¬ (Formula.formUDDec p).ValidInFrame .strict (udomStrictLabelFrame O) := by
  have hU := udomStrictLabelFrame_isUDom O
  have hmon := udomStrictLabelFrame_satisfiesFuncProp_monotonicity O
  have hant := udomStrictLabelFrame_satisfiesFuncProp_antitonicity O
  have hnsmon := udomStrictLabelFrame_not_satisfiesFuncProp_strictMonotonicity O
  have hnsant := udomStrictLabelFrame_not_satisfiesFuncProp_strictAntitonicity O
  exact ⟨udomStrictLabelFrame_isOfOrderType O, hU, hmon, hant, hnsmon, hnsant,
    (validInFrame_formUDStrInc_strict_iff_monotonicity_of_isUDom hU p).mpr hmon,
    (validInFrame_formUDStrDec_strict_iff_antitonicity_of_isUDom hU p).mpr hant,
    mt (validInFrame_formUDInc_strict_iff_strictMonotonicity_of_isUDom hU p).mp hnsmon,
    mt (validInFrame_formUDDec_strict_iff_strictAntitonicity_of_isUDom hU p).mp hnsant⟩

private lemma udomStrictLabelFrame_ulift_mem (O : OrderType) :
    (⟨ULift.{u} Unit, FunctionalFrame.ulift.{u} (udomStrictLabelFrame O)⟩ :
      BundledFrame.{u}) ∈ udomOrderFrameClass.{u} O :=
  mem_udomOrderFrameClass.mpr
    ⟨(FunctionalFrame.ulift_isOfOrderType_iff _).mpr (udomStrictLabelFrame_isOfOrderType O),
     (FunctionalFrame.ulift_isUDom_iff _).mpr (udomStrictLabelFrame_isUDom O)⟩

/-- In every order type `O`, `Formula.formUDInc p` does not define ordinary monotonicity in
`udomOrderFrameClass O` under the strict temporal interpretation. -/
theorem not_singleFormulaDefinesPropIn_strict_formUDInc_monotonicity_udom
    {V : Type*} (O : OrderType) (p : V) :
    ¬ SingleFormulaDefinesPropIn .strict (Formula.formUDInc p) .monotonicity
      (udomOrderFrameClass.{u} O) := by
  intro hdef
  let S : BundledFrame.{u} := ⟨ULift.{u} Unit, FunctionalFrame.ulift.{u} (udomStrictLabelFrame O)⟩
  have hmon : S.frame.SatisfiesFuncProp .monotonicity :=
    (FunctionalFrame.ulift_satisfiesFuncProp_iff _).mpr
      (udomStrictLabelFrame_satisfiesFuncProp_monotonicity O)
  have hval := (Formula.validInFrame_ulift_iff.{u}).mp
    ((singleFormulaDefinesPropIn_iff.mp hdef S (udomStrictLabelFrame_ulift_mem O)).mp hmon)
  exact (udomStrictLabelFrame_counterexample O p).2.2.2.2.2.2.2.2.1 hval

/-- In every order type `O`, `Formula.formUDStrInc p` does not define strict monotonicity in
`udomOrderFrameClass O` under the strict temporal interpretation. -/
theorem not_singleFormulaDefinesPropIn_strict_formUDStrInc_strictMonotonicity_udom
    {V : Type*} (O : OrderType) (p : V) :
    ¬ SingleFormulaDefinesPropIn .strict (Formula.formUDStrInc p) .strictMonotonicity
      (udomOrderFrameClass.{u} O) := by
  intro hdef
  let S : BundledFrame.{u} := ⟨ULift.{u} Unit, FunctionalFrame.ulift.{u} (udomStrictLabelFrame O)⟩
  have hval : (Formula.formUDStrInc p).ValidInFrame .strict S.frame :=
    (Formula.validInFrame_ulift_iff.{u}).mpr
      (udomStrictLabelFrame_counterexample O p).2.2.2.2.2.2.1
  have hsmon := (FunctionalFrame.ulift_satisfiesFuncProp_iff _).mp
    ((singleFormulaDefinesPropIn_iff.mp hdef S (udomStrictLabelFrame_ulift_mem O)).mpr hval)
  exact udomStrictLabelFrame_not_satisfiesFuncProp_strictMonotonicity O hsmon

/-- In every order type `O`, `Formula.formUDDec p` does not define ordinary antitonicity in
`udomOrderFrameClass O` under the strict temporal interpretation. -/
theorem not_singleFormulaDefinesPropIn_strict_formUDDec_antitonicity_udom
    {V : Type*} (O : OrderType) (p : V) :
    ¬ SingleFormulaDefinesPropIn .strict (Formula.formUDDec p) .antitonicity
      (udomOrderFrameClass.{u} O) := by
  intro hdef
  let S : BundledFrame.{u} := ⟨ULift.{u} Unit, FunctionalFrame.ulift.{u} (udomStrictLabelFrame O)⟩
  have hant : S.frame.SatisfiesFuncProp .antitonicity :=
    (FunctionalFrame.ulift_satisfiesFuncProp_iff _).mpr
      (udomStrictLabelFrame_satisfiesFuncProp_antitonicity O)
  have hval := (Formula.validInFrame_ulift_iff.{u}).mp
    ((singleFormulaDefinesPropIn_iff.mp hdef S (udomStrictLabelFrame_ulift_mem O)).mp hant)
  exact (udomStrictLabelFrame_counterexample O p).2.2.2.2.2.2.2.2.2 hval

/-- In every order type `O`, `Formula.formUDStrDec p` does not define strict antitonicity in
`udomOrderFrameClass O` under the strict temporal interpretation. -/
theorem not_singleFormulaDefinesPropIn_strict_formUDStrDec_strictAntitonicity_udom
    {V : Type*} (O : OrderType) (p : V) :
    ¬ SingleFormulaDefinesPropIn .strict (Formula.formUDStrDec p) .strictAntitonicity
      (udomOrderFrameClass.{u} O) := by
  intro hdef
  let S : BundledFrame.{u} := ⟨ULift.{u} Unit, FunctionalFrame.ulift.{u} (udomStrictLabelFrame O)⟩
  have hval : (Formula.formUDStrDec p).ValidInFrame .strict S.frame :=
    (Formula.validInFrame_ulift_iff.{u}).mpr
      (udomStrictLabelFrame_counterexample O p).2.2.2.2.2.2.2.1
  have hsant := (FunctionalFrame.ulift_satisfiesFuncProp_iff _).mp
    ((singleFormulaDefinesPropIn_iff.mp hdef S (udomStrictLabelFrame_ulift_mem O)).mpr hval)
  exact udomStrictLabelFrame_not_satisfiesFuncProp_strictAntitonicity O hsant

end StrictLabelCounterexample

/-! ### Part 3: Coincidence with Minimal Frames (Theorem 4.12) -/

section CoincidenceWithMinimalFrames

/-- Over non-linear order types $\mathsf{O} \in \{\mathsf{PRE}, \mathsf{sPRE}, \mathsf{PO}\}$, the
five hard-core functional properties (totality, non-totality, injectivity, surjectivity, and
constancy) are undefinable in both minimal frames ($\mathsf{O}^2$) and U-Dom frames under either
temporal interpretation. -/
theorem not_isDefinableIn_minimal_and_udom_nonlinear {V : Type*} {sem : TemporalSem}
    {P : FuncProp} {O : OrderType}
    (hP : P = .totality ∨ P = .nonTotality ∨ P = .injectivity ∨ P = .surjectivity ∨ P = .constancy)
    (hO : O = .PRE ∨ O = .sPRE ∨ O = .PO) :
    ¬ IsDefinableIn sem V P (minimalOrderFrameClass.{u} O) ∧
      ¬ IsDefinableIn sem V P (udomOrderFrameClass.{u} O) := by
  have hmin : ¬ IsDefinableIn sem V P (minimalOrderFrameClass.{u} O) := by
    rcases hP with rfl | rfl | rfl | rfl | rfl
    · exact not_isDefinableIn_totality_minimalOrderFrameClass hO
    · exact not_isDefinableIn_nonTotality_minimalOrderFrameClass hO
    · exact not_isDefinableIn_injectivity_minimalOrderFrameClass hO sem V
    · exact not_isDefinableIn_surjectivity_minimalOrderFrameClass hO
    · exact not_isDefinableIn_constancy_minimalOrderFrameClass hO sem V
  exact ⟨hmin, not_isDefinableIn_of_subset (minimalOrderFrameClass_subset_udomOrderFrameClass O)
    hmin⟩

/-- Over non-linear order types $\mathsf{O} \in \{\mathsf{PRE}, \mathsf{sPRE}, \mathsf{PO}\}$,
totality, non-totality, injectivity, surjectivity, and constancy are undefinable in
`udomOrderFrameClass O` under both standard and strict temporal semantics. -/
theorem not_isDefinableIn_udomOrderFrameClass_nonlinear {V : Type*} {sem : TemporalSem}
    {P : FuncProp} {O : OrderType}
    (hP : P = .totality ∨ P = .nonTotality ∨ P = .injectivity ∨ P = .surjectivity ∨ P = .constancy)
    (hO : O = .PRE ∨ O = .sPRE ∨ O = .PO) :
    ¬ IsDefinableIn sem V P (udomOrderFrameClass.{u} O) :=
  (not_isDefinableIn_minimal_and_udom_nonlinear hP hO).2

variable {V : Type*} [Nonempty V]

private lemma exists_singleFormula_udom_of_isMinimalDefinable
    {sem : TemporalSem} {P : FuncProp} {O : OrderType}
    (hpat : P.IsMinimalDefinable sem O) :
    ∃ A : Formula V, A.modalDepth ≤ 1 ∧
      SingleFormulaDefinesPropIn sem A P (udomOrderFrameClass.{u} O) := by
  obtain ⟨p⟩ := ‹Nonempty V›
  cases sem with
  | standard =>
      rw [FuncProp.isMinimalDefinable_standard, FuncProp.isMinimalDefinableStandard_iff] at hpat
      cases P with
      | totality =>
          exact ⟨Formula.formTot p, by simp,
            singleFormulaDefinesPropIn_totality_udomOrderFrameClass hpat .standard p⟩
      | nonTotality =>
          exact ⟨Formula.formNtot2, by simp,
            singleFormulaDefinesPropIn_nonTotality_udomOrderFrameClass hpat .standard⟩
      | injectivity =>
          cases hpat
          exact ⟨Formula.formUDInj p, by simp,
            singleFormulaDefinesPropIn_injectivity_udomOrderFrameClass_standard p⟩
      | surjectivity =>
          exact ⟨Formula.formSurj p, by simp,
            singleFormulaDefinesPropIn_surjectivity_udomOrderFrameClass hpat .standard p⟩
      | monotonicity =>
          cases O with
          | PRE => exact ⟨Formula.formUDInc p, by simp,
              singleFormulaDefinesPropIn_monotonicity_udomOrderFrameClass_refl (Or.inl rfl) p⟩
          | PO => exact ⟨Formula.formUDInc p, by simp,
              singleFormulaDefinesPropIn_monotonicity_udomOrderFrameClass_refl
                (Or.inr (Or.inl rfl)) p⟩
          | LO => exact ⟨Formula.formUDInc p, by simp,
              singleFormulaDefinesPropIn_monotonicity_udomOrderFrameClass_refl
                (Or.inr (Or.inr rfl)) p⟩
          | sPRE => exact ⟨Formula.formUDStrInc p, by simp,
              singleFormulaDefinesPropIn_monotonicity_udomOrderFrameClass_irrefl (Or.inl rfl) p⟩
          | sLO => exact ⟨Formula.formUDStrInc p, by simp,
              singleFormulaDefinesPropIn_monotonicity_udomOrderFrameClass_irrefl (Or.inr rfl) p⟩
      | strictMonotonicity =>
          exact ⟨Formula.formUDInc p, by simp,
            singleFormulaDefinesPropIn_strictMonotonicity_udomOrderFrameClass_standard hpat p⟩
      | antitonicity =>
          cases O with
          | PRE => exact ⟨Formula.formUDDec p, by simp,
              singleFormulaDefinesPropIn_antitonicity_udomOrderFrameClass_refl (Or.inl rfl) p⟩
          | PO => exact ⟨Formula.formUDDec p, by simp,
              singleFormulaDefinesPropIn_antitonicity_udomOrderFrameClass_refl
                (Or.inr (Or.inl rfl)) p⟩
          | LO => exact ⟨Formula.formUDDec p, by simp,
              singleFormulaDefinesPropIn_antitonicity_udomOrderFrameClass_refl
                (Or.inr (Or.inr rfl)) p⟩
          | sPRE => exact ⟨Formula.formUDStrDec p, by simp,
              singleFormulaDefinesPropIn_antitonicity_udomOrderFrameClass_irrefl (Or.inl rfl) p⟩
          | sLO => exact ⟨Formula.formUDStrDec p, by simp,
              singleFormulaDefinesPropIn_antitonicity_udomOrderFrameClass_irrefl (Or.inr rfl) p⟩
      | strictAntitonicity =>
          exact ⟨Formula.formUDDec p, by simp,
            singleFormulaDefinesPropIn_strictAntitonicity_udomOrderFrameClass_standard hpat p⟩
      | constancy =>
          exact ⟨Formula.formUDCon p, by simp,
            singleFormulaDefinesPropIn_constancy_udomOrderFrameClass hpat .standard p⟩
  | strict =>
      rw [FuncProp.isMinimalDefinable_strict, FuncProp.isMinimalDefinableStrict_iff] at hpat
      cases P with
      | totality =>
          exact ⟨Formula.formTot p, by simp,
            singleFormulaDefinesPropIn_totality_udomOrderFrameClass hpat .strict p⟩
      | nonTotality =>
          exact ⟨Formula.formNtot2, by simp,
            singleFormulaDefinesPropIn_nonTotality_udomOrderFrameClass hpat .strict⟩
      | injectivity =>
          exact ⟨Formula.formUDInj p, by simp,
            singleFormulaDefinesPropIn_injectivity_udomOrderFrameClass_strict hpat p⟩
      | surjectivity =>
          exact ⟨Formula.formSurj p, by simp,
            singleFormulaDefinesPropIn_surjectivity_udomOrderFrameClass hpat .strict p⟩
      | monotonicity =>
          exact ⟨Formula.formUDStrInc p, by simp,
            singleFormulaDefinesPropIn_monotonicity_udomOrderFrameClass_strict O p⟩
      | strictMonotonicity =>
          exact ⟨Formula.formUDInc p, by simp,
            singleFormulaDefinesPropIn_strictMonotonicity_udomOrderFrameClass_strict O p⟩
      | antitonicity =>
          exact ⟨Formula.formUDStrDec p, by simp,
            singleFormulaDefinesPropIn_antitonicity_udomOrderFrameClass_strict O p⟩
      | strictAntitonicity =>
          exact ⟨Formula.formUDDec p, by simp,
            singleFormulaDefinesPropIn_strictAntitonicity_udomOrderFrameClass_strict O p⟩
      | constancy =>
          exact ⟨Formula.formUDCon p, by simp,
            singleFormulaDefinesPropIn_constancy_udomOrderFrameClass hpat .strict p⟩

/-- For every order type $\mathsf{O}$, functional property $P$, and temporal interpretation `sem`,
$P$ is $L_{T\times W}$-definable in U-Dom frames of order type $\mathsf{O}$ iff $P$ is
$L_{T\times W}$-definable in minimal frames ($\mathsf{O}^2$). -/
theorem isDefinableIn_udomOrderFrameClass_iff_minimalOrderFrameClass
    {sem : TemporalSem} {P : FuncProp} {O : OrderType} :
    IsDefinableIn sem V P (udomOrderFrameClass.{u} O) ↔
      IsDefinableIn sem V P (minimalOrderFrameClass.{u} O) := by
  constructor
  · exact fun h ↦ h.mono (minimalOrderFrameClass_subset_udomOrderFrameClass O)
  · intro hmin
    rcases exists_singleFormula_udom_of_isMinimalDefinable (V := V)
        (isDefinableIn_minimalOrderFrameClass_iff.mp hmin) with ⟨_, _, hdef⟩
    exact hdef.isDefinableIn

/-- Unified classification of functional property definability over `udomOrderFrameClass O` for
both standard and strict temporal interpretations. -/
theorem isDefinableIn_udomOrderFrameClass_iff
    {sem : TemporalSem} {P : FuncProp} {O : OrderType} :
    IsDefinableIn sem V P (udomOrderFrameClass.{u} O) ↔
      P.IsMinimalDefinable sem O :=
  isDefinableIn_udomOrderFrameClass_iff_minimalOrderFrameClass.trans
    isDefinableIn_minimalOrderFrameClass_iff

/-- Complete classification of functional property definability over `udomOrderFrameClass O` under
the standard temporal interpretation ($G, H$). -/
theorem isDefinableIn_standard_udomOrderFrameClass_iff {P : FuncProp} {O : OrderType} :
    IsDefinableIn .standard V P (udomOrderFrameClass.{u} O) ↔
      P.IsMinimalDefinableStandard O :=
  isDefinableIn_udomOrderFrameClass_iff.trans FuncProp.isMinimalDefinable_standard

/-- Complete classification of functional property definability over `udomOrderFrameClass O` under
the strict temporal interpretation ($G^\ast, H^\ast$). -/
theorem isDefinableIn_strict_udomOrderFrameClass_iff {P : FuncProp} {O : OrderType} :
    IsDefinableIn .strict V P (udomOrderFrameClass.{u} O) ↔
      P.IsMinimalDefinableStrict O :=
  isDefinableIn_udomOrderFrameClass_iff.trans FuncProp.isMinimalDefinable_strict

/-- Whenever a functional property $P$ is definable in `udomOrderFrameClass O`, it is defined by a
single formula $A \in L_{T\times W}$ of functional modal depth at most $1$. -/
theorem exists_singleFormula_modalDepth_le_one_of_isDefinableIn_udom
    {sem : TemporalSem} {P : FuncProp} {O : OrderType}
    (hdef : IsDefinableIn sem V P (udomOrderFrameClass.{u} O)) :
    ∃ A : Formula V, A.modalDepth ≤ 1 ∧
      SingleFormulaDefinesPropIn sem A P (udomOrderFrameClass.{u} O) :=
  exists_singleFormula_udom_of_isMinimalDefinable (isDefinableIn_udomOrderFrameClass_iff.mp hdef)

/-- Monotonicity and antitonicity are definable in `udomOrderFrameClass O` across all five order
types under both standard and strict temporal semantics. -/
theorem isDefinableIn_monotonicity_antitonicity_udomOrderFrameClass
    {sem : TemporalSem} {P : FuncProp} (hP : P = .monotonicity ∨ P = .antitonicity)
    (O : OrderType) :
    IsDefinableIn sem V P (udomOrderFrameClass.{u} O) := by
  rw [isDefinableIn_udomOrderFrameClass_iff]
  rcases hP with rfl | rfl <;> cases sem <;>
    simp [FuncProp.isMinimalDefinableStandard_iff, FuncProp.isMinimalDefinableStrict_iff]

/-- Under the strict temporal interpretation ($G^\ast, H^\ast$), monotonicity, strict monotonicity,
antitonicity, and strict antitonicity are all definable in `udomOrderFrameClass O` across all five
order types `O`. -/
theorem isDefinableIn_strict_orderPreserving_udomOrderFrameClass
    {P : FuncProp}
    (hP : P = .monotonicity ∨ P = .strictMonotonicity ∨ P = .antitonicity ∨
      P = .strictAntitonicity)
    (O : OrderType) :
    IsDefinableIn .strict V P (udomOrderFrameClass.{u} O) := by
  rw [isDefinableIn_strict_udomOrderFrameClass_iff, FuncProp.isMinimalDefinableStrict_iff]
  rcases hP with rfl | rfl | rfl | rfl <;> trivial

/-- Under the strict temporal interpretation ($G^\ast, H^\ast$), all nine functional properties are
definable in `udomOrderFrameClass O` for linear order types
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$. -/
theorem isDefinableIn_strict_udomOrderFrameClass_of_linear
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (P : FuncProp) :
    IsDefinableIn .strict V P (udomOrderFrameClass.{u} O) := by
  rw [isDefinableIn_strict_udomOrderFrameClass_iff, FuncProp.isMinimalDefinableStrict_iff]
  cases P <;> simp [hO]

/-- Over strictly linearly ordered U-Dom frames (`udomOrderFrameClass .sLO`), all nine functional
properties are definable under both standard and strict temporal semantics. -/
theorem isDefinableIn_udomOrderFrameClass_sLO (sem : TemporalSem) (P : FuncProp) :
    IsDefinableIn sem V P (udomOrderFrameClass.{u} .sLO) := by
  rw [isDefinableIn_udomOrderFrameClass_iff]
  cases sem
  · rw [FuncProp.isMinimalDefinable_standard, FuncProp.isMinimalDefinableStandard_iff]
    cases P <;> simp
  · rw [FuncProp.isMinimalDefinable_strict, FuncProp.isMinimalDefinableStrict_iff]
    cases P <;> simp

/-- Maximal definability in linear orders: for every linear order type
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$ and every functional property $P$, there exists a
temporal interpretation `sem` under which $P$ is definable in `udomOrderFrameClass O`. -/
theorem exists_sem_isDefinableIn_udomOrderFrameClass_of_linear
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (P : FuncProp) :
    ∃ sem : TemporalSem, IsDefinableIn sem V P (udomOrderFrameClass.{u} O) :=
  ⟨.strict, isDefinableIn_strict_udomOrderFrameClass_of_linear hO P⟩

end CoincidenceWithMinimalFrames

end Papers.arxiv_2607_01110
