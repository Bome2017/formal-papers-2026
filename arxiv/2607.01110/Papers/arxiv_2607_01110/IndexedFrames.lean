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
# Correspondence Between Minimal Functional Frames and Indexed Modal Languages

This module formalizes Section 4.3.1 and Appendix A.2 of Alfredo Burrieza, *"Definability of
Functional Properties in the Basic Modal-Temporal Language over Ordered Frames"*
(`arXiv:2607.01110v1`), establishing the structural correspondence between the minimal frame
classes $\mathsf{O}^2$ in the basic modal-temporal language $L_{T\times W}$ and the indexed frame
classes of order type $\mathsf{O}$ in the indexed modal-temporal language $L^{\mathfrak{I}}$:

- **Inert-flow satisfaction criteria (`Formula.HoldsOnInertFlow`)**: every boxed formula $\square B$
  holds on inert flows, as does every formula valid on single-flow purely temporal frames of order
  type $\mathsf{O}$ — and hence automatically every formula in any set $\Gamma$ defining a
  functional property $P$ over $\mathsf{O}^2$.
- **Counterexamples to unrestricted minimal-projection validity transfer**: two genuine indexed
  frame counterexamples over `Fin 2` across all five order types
  demonstrating that both functional modal depth $\le 1$ and inert-flow satisfaction are
  individually necessary for full minimal-projection validity transfer.
- **Sharp repaired validity transfer**: modal-depth-$0$ pointwise
  truth agreement across `minimalProjCoordToS`, modal-depth-$\le 1$ source-flow validity transfer,
  and full minimal-projection validity transfer under `A.modalDepth ≤ 1` and
  `Formula.HoldsOnInertFlow sem A O`.
- **Definability equivalence and classification**: for any
  nontrivial index set $\mathfrak{I}$ and nonempty variable supply $\mathcal{V}$, a functional
  property $P$ is $L^{\mathfrak{I}}$-definable in `indexedOrderFrameClass I O` if and only if $P$
  is $L_{T\times W}$-definable in `minimalOrderFrameClass O`, transferring the complete standard
  ($G, H$) and strict ($G^\ast, H^\ast$) definability classifications verbatim to indexed frames.

## Main declarations

- `Papers.arxiv_2607_01110.Formula.holdsOnInertFlow_box`,
  `Papers.arxiv_2607_01110.Formula.holdsOnInertFlow_of_valid_purelyTemporal_punit`,
  `Papers.arxiv_2607_01110.Formula.holdsOnInertFlow_of_definesClass_minimalOrderFrameClass`
- `Papers.arxiv_2607_01110.validityTransferCounterexampleDepthOne`,
  `Papers.arxiv_2607_01110.exists_counterexample_validity_transfer_modalDepth_one`,
  `Papers.arxiv_2607_01110.validityTransferCounterexampleDepthTwo`,
  `Papers.arxiv_2607_01110.exists_counterexample_validity_transfer_modalDepth_two`
- `Papers.arxiv_2607_01110.indexed_schema_valid_iff_minimalProj_source_truth`,
  `Papers.arxiv_2607_01110.toIndexed_validInFrame_iff_minimalProj_valid`,
  `Papers.arxiv_2607_01110.indexed_schema_valid_iff_minimalProj_valid`,
  `Papers.arxiv_2607_01110.BundledIndexedFrame.mem_truthSet_minimalProj_iff_of_modalDepth_eq_zero`
- `Papers.arxiv_2607_01110.BundledIndexedFrame.satisfiesFuncProp_iff_forall_minimalProj`,
  `Papers.arxiv_2607_01110.IndexedFormula.toModalAt`,
  `Papers.arxiv_2607_01110.isDefinableIn_minimalOrderFrameClass_of_isIndexedDefinableIn`,
  `Papers.arxiv_2607_01110.isIndexedDefinableIn_of_definesClass_minimal_modalDepth_le_one`,
  `Papers.arxiv_2607_01110.isIndexedDefinableIn_iff_isDefinableIn_minimalOrderFrameClass`
- `Papers.arxiv_2607_01110.isIndexedDefinableIn_standard_iff`,
  `Papers.arxiv_2607_01110.isIndexedDefinableIn_strict_iff`,
  `Papers.arxiv_2607_01110.isIndexedDefinableIn_iff_isMinimalDefinable`

## Source correspondence

- `Functional_definibilidad_ordered_frames.tex`:
  - Section 4.3.1 (`\label{subsec:relation-frameworks}`, lines 1240–1264)
  - Appendix A.2 (`\label{comparacion}`, Definition A.2.1, Lemma A.2.2
    `\label{lem:validity-transfer}`, Theorem A.2.3 `\label{thm:minimal-indexed}`, and Corollary
    A.2.4, lines 1597–1658)

## Formalization Notes

- **Hypotheses for full minimal-projection validity transfer (Appendix A.2, Lemma A.2.2
  `\label{lem:validity-transfer}`, `arXiv:2607.01110v1`)**: Lemma A.2.2 states without restriction
  on $A \in L_{T\times W}$ that $\Sigma^{\mathfrak{I}} \models \{A(i) \mid i \in \mathfrak{I}\}$
  holds if and only if $\Sigma_{wi} \models A$ holds for every minimal projection $\Sigma_{wi}$.
  Because $\Sigma_{wi}$ retains the target flow $i$ when $f_{wi}$ is active while discarding all
  functions outgoing from $i$ (except when $i = w$), unrestricted validity transfer fails for two
  independent reasons across all five order types $\mathsf{O}$ and both temporal readings:
  1. *Target-flow inertness at modal depth $1$*: for $A = \lozenge \top$ (`A.modalDepth = 1`), on
     the two-flow indexed frame `validityTransferCounterexampleDepthOne O` over `Fin 2` where all
     four functions $f_{00}, f_{01}, f_{10}, f_{11}$ are total, $\Sigma^{\mathfrak{I}} \models
     \{\langle i \rangle \top \mid i \in \mathrm{Fin}\,2\}$ holds, yet $\Sigma_{01} \not\models
     \lozenge \top$ at target flow $1$
     (`exists_counterexample_validity_transfer_modalDepth_one`).
  2. *Nested modalities at modal depth $2$ even with inert-flow satisfaction*: for
     $A = \square \lozenge \top$ (`A.modalDepth = 2`, which satisfies `HoldsOnInertFlow`
     everywhere), on `validityTransferCounterexampleDepthTwo O` over `Fin 2` with active total
     functions $\{f_{01}, f_{11}\}$ and $f_{00} = f_{10} = \varnothing$, $\Sigma^{\mathfrak{I}}
     \models \{[i]\langle i \rangle \top \mid i \in \mathrm{Fin}\,2\}$ holds (via $f_{11}$ at
     $i = 1$), yet $\Sigma_{01} \not\models \square \lozenge \top$ at source flow $0$ because
     $\Sigma_{01}$ drops $f_{11}$ (`exists_counterexample_validity_transfer_modalDepth_two`).
  Source-flow validity transfer holds unconditionally for all $A$ with `A.modalDepth ≤ 1`
  (`indexed_schema_valid_iff_minimalProj_source_truth`), full minimal-projection validity transfer
  holds whenever `A.modalDepth ≤ 1` and `Formula.HoldsOnInertFlow sem A O`
  (`indexed_schema_valid_iff_minimalProj_valid`), and every defining formula of a functional
  property in $\mathsf{O}^2$ automatically satisfies `HoldsOnInertFlow`, so Theorem A.2.3
  (`isIndexedDefinableIn_iff_isDefinableIn_minimalOrderFrameClass`) and Corollary A.2.4 hold in
  full generality under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_01110

open Set

universe u

/-! ### Inert-Flow Satisfaction Criteria -/

section InertFlowCriteria

/-- Every boxed formula $\square B$ holds at all coordinates of any flow with no outgoing
accessibility functions. -/
theorem Formula.holdsOnInertFlow_box {V : Type*} (sem : TemporalSem) (B : Formula V)
    (O : OrderType) :
    Formula.HoldsOnInertFlow.{u} sem B.box O := by
  rw [Formula.holdsOnInertFlow_iff]
  intro W F _ M w hinert t
  rw [Formula.mem_truthSet_box]
  rintro ⟨w', u⟩ hu
  exact False.elim (hinert w' ⟨t, ((F.mem_fwImage_singleton).mp hu).1⟩)

/-- Single-flow purely temporal restriction of a flow $w$ in a functional frame $F$. -/
private def singleFlowPureFrame {W : Type u} (F : FunctionalFrame W) (w : W) :
    FunctionalFrame PUnit.{u + 1} where
  nonempty_W := ⟨PUnit.unit⟩
  T _ := F.T w
  nonempty_T _ := F.nonempty_T w
  R _ := F.R w
  func _ _ _ := Part.none

private lemma singleFlowPureFrame_isPurelyTemporal {W : Type u} (F : FunctionalFrame W) (w : W) :
    (singleFlowPureFrame F w).IsPurelyTemporal := by
  rw [FunctionalFrame.isPurelyTemporal_iff]
  rintro _ _ ⟨_, ht⟩
  exact ht

private lemma singleFlowPureFrame_isOfOrderType {W : Type u} {F : FunctionalFrame W} {O : OrderType}
    (hO : F.IsOfOrderType O) (w : W) :
    (singleFlowPureFrame F w).IsOfOrderType O := by
  rw [FunctionalFrame.isOfOrderType_iff]
  exact fun _ ↦ (FunctionalFrame.isOfOrderType_iff.mp hO) w

private lemma mem_truthSet_singleFlowPureFrame_iff {W : Type u} {V : Type*}
    {F : FunctionalFrame W} {w : W} (hinert : ∀ w' : W, ¬ F.hasFunc w w')
    (sem : TemporalSem) (M : FunctionalModel F V) (A : Formula V)
    (t : (singleFlowPureFrame F w).T PUnit.unit) :
    (⟨PUnit.unit, t⟩ : (singleFlowPureFrame F w).Coord) ∈
        A.truthSet sem ⟨fun p ↦ {c | (⟨w, c.2⟩ : F.Coord) ∈ M.val p}⟩ ↔
      (⟨w, t⟩ : F.Coord) ∈ A.truthSet sem M := by
  induction A generalizing t with
  | bot => simp
  | var p => rfl
  | imp A₁ A₂ ih₁ ih₂ =>
      simp only [Formula.mem_truthSet_imp, ih₁, ih₂]
  | box B _ =>
      let tF : F.T w := t
      have hL : (singleFlowPureFrame F w).fwImage PUnit.unit {t} = ∅ :=
        FunctionalFrame.fwImage_eq_empty_of_isPurelyTemporal
          (singleFlowPureFrame_isPurelyTemporal F w) PUnit.unit {t}
      have hR : F.fwImage w {tF} = ∅ := by
        ext ⟨w', u⟩
        simp only [mem_empty_iff_false, iff_false]
        intro hu
        exact hinert w' ⟨tF, ((F.mem_fwImage_singleton).mp hu).1⟩
      change (⟨PUnit.unit, t⟩ : (singleFlowPureFrame F w).Coord) ∈ B.box.truthSet sem
          ⟨fun p ↦ {c | (⟨w, c.2⟩ : F.Coord) ∈ M.val p}⟩ ↔
        (⟨w, tF⟩ : F.Coord) ∈ B.box.truthSet sem M
      rw [Formula.mem_truthSet_box]
      rw [Formula.mem_truthSet_box (F := F) (w := w) (t := tF)]
      rw [hL, hR]
      simp only [empty_subset]
  | G B ih =>
      let tF : F.T w := t
      cases sem
      · change (⟨PUnit.unit, t⟩ : (singleFlowPureFrame F w).Coord) ∈ B.G.truthSet .standard
            ⟨fun p ↦ {c | (⟨w, c.2⟩ : F.Coord) ∈ M.val p}⟩ ↔
          (⟨w, tF⟩ : F.Coord) ∈ B.G.truthSet .standard M
        rw [Formula.mem_truthSet_G_standard]
        rw [Formula.mem_truthSet_G_standard (F := F) (w := w) (t := tF)]
        exact forall₂_congr fun s _ ↦ ih s
      · change (⟨PUnit.unit, t⟩ : (singleFlowPureFrame F w).Coord) ∈ B.G.truthSet .strict
            ⟨fun p ↦ {c | (⟨w, c.2⟩ : F.Coord) ∈ M.val p}⟩ ↔
          (⟨w, tF⟩ : F.Coord) ∈ B.G.truthSet .strict M
        rw [Formula.mem_truthSet_G_strict]
        rw [Formula.mem_truthSet_G_strict (F := F) (w := w) (t := tF)]
        exact forall₂_congr fun s _ ↦ ih s
  | H B ih =>
      let tF : F.T w := t
      cases sem
      · change (⟨PUnit.unit, t⟩ : (singleFlowPureFrame F w).Coord) ∈ B.H.truthSet .standard
            ⟨fun p ↦ {c | (⟨w, c.2⟩ : F.Coord) ∈ M.val p}⟩ ↔
          (⟨w, tF⟩ : F.Coord) ∈ B.H.truthSet .standard M
        rw [Formula.mem_truthSet_H_standard]
        rw [Formula.mem_truthSet_H_standard (F := F) (w := w) (t := tF)]
        exact forall₂_congr fun s _ ↦ ih s
      · change (⟨PUnit.unit, t⟩ : (singleFlowPureFrame F w).Coord) ∈ B.H.truthSet .strict
            ⟨fun p ↦ {c | (⟨w, c.2⟩ : F.Coord) ∈ M.val p}⟩ ↔
          (⟨w, tF⟩ : F.Coord) ∈ B.H.truthSet .strict M
        rw [Formula.mem_truthSet_H_strict]
        rw [Formula.mem_truthSet_H_strict (F := F) (w := w) (t := tF)]
        exact forall₂_congr fun s _ ↦ ih s

/-- Any formula valid on all single-flow purely temporal frames of order type $\mathsf{O}$
satisfies `Formula.HoldsOnInertFlow`. -/
theorem Formula.holdsOnInertFlow_of_valid_purelyTemporal_punit {V : Type*}
    {sem : TemporalSem} {A : Formula V} {O : OrderType}
    (hval : ∀ F₀ : FunctionalFrame PUnit.{u + 1},
      F₀.IsOfOrderType O → F₀.IsPurelyTemporal → A.ValidInFrame sem F₀) :
    Formula.HoldsOnInertFlow.{u} sem A O := by
  rw [Formula.holdsOnInertFlow_iff]
  intro W F hO M w hinert t
  have hF₀ := hval (singleFlowPureFrame F w)
    (singleFlowPureFrame_isOfOrderType hO w) (singleFlowPureFrame_isPurelyTemporal F w)
  have hmem := Formula.validInFrame_iff.mp hF₀
    ⟨fun p ↦ {c | (⟨w, c.2⟩ : F.Coord) ∈ M.val p}⟩ ⟨PUnit.unit, t⟩
  exact (mem_truthSet_singleFlowPureFrame_iff hinert sem M A t).mp hmem

/-- Every formula in a set $\Gamma$ defining a functional property $P$ over the minimal frame class
$\mathsf{O}^2$ automatically holds on all inert flows of order type $\mathsf{O}$. -/
theorem Formula.holdsOnInertFlow_of_definesClass_minimalOrderFrameClass {V : Type*}
    {sem : TemporalSem} {Γ : Set (Formula V)} {O : OrderType} {P : FuncProp}
    (hΓ : DefinesClass sem Γ
      {S ∈ minimalOrderFrameClass.{u} O | S.frame.SatisfiesFuncProp P}
      (minimalOrderFrameClass.{u} O))
    {A : Formula V} (hA : A ∈ Γ) :
    Formula.HoldsOnInertFlow.{u} sem A O := by
  refine Formula.holdsOnInertFlow_of_valid_purelyTemporal_punit fun F₀ hO hpure ↦ ?_
  have hmin : F₀.IsMinimal := by
    rw [FunctionalFrame.isMinimal_iff, FunctionalFrame.hasAtMostTwoFlows_iff_forall₃,
      FunctionalFrame.hasAtMostOneFunc_iff]
    refine ⟨fun u₁ u₂ _ ↦ Or.inl (Subsingleton.elim u₁ u₂), fun u₁ u₁' _ _ hf _ ↦ ?_⟩
    exact False.elim (FunctionalFrame.isPurelyTemporal_iff.mp hpure u₁ u₁' hf)
  have hS : (⟨PUnit.{u + 1}, F₀⟩ : BundledFrame.{u}) ∈ minimalOrderFrameClass.{u} O :=
    mem_minimalOrderFrameClass.mpr ⟨hO, hmin⟩
  have hP : F₀.SatisfiesFuncProp P := by
    rw [FunctionalFrame.satisfiesFuncProp_iff]
    intro u₁ u₂ hf
    exact False.elim (FunctionalFrame.isPurelyTemporal_iff.mp hpure u₁ u₂ hf)
  exact ((definesClass_iff.mp hΓ).2 ⟨PUnit.{u + 1}, F₀⟩ hS).mp ⟨hS, hP⟩ A hA

/-- Any single formula defining a functional property $P$ over $\mathsf{O}^2$ holds on all inert
flows of order type $\mathsf{O}$. -/
theorem Formula.holdsOnInertFlow_of_singleFormulaDefinesPropIn_minimalOrderFrameClass {V : Type*}
    {sem : TemporalSem} {A : Formula V} {O : OrderType} {P : FuncProp}
    (hA : SingleFormulaDefinesPropIn sem A P (minimalOrderFrameClass.{u} O)) :
    Formula.HoldsOnInertFlow.{u} sem A O := by
  refine Formula.holdsOnInertFlow_of_valid_purelyTemporal_punit fun F₀ hO hpure ↦ ?_
  have hmin : F₀.IsMinimal := by
    rw [FunctionalFrame.isMinimal_iff, FunctionalFrame.hasAtMostTwoFlows_iff_forall₃,
      FunctionalFrame.hasAtMostOneFunc_iff]
    refine ⟨fun u₁ u₂ _ ↦ Or.inl (Subsingleton.elim u₁ u₂), fun u₁ u₁' _ _ hf _ ↦ ?_⟩
    exact False.elim (FunctionalFrame.isPurelyTemporal_iff.mp hpure u₁ u₁' hf)
  have hS : (⟨PUnit.{u + 1}, F₀⟩ : BundledFrame.{u}) ∈ minimalOrderFrameClass.{u} O :=
    mem_minimalOrderFrameClass.mpr ⟨hO, hmin⟩
  have hP : F₀.SatisfiesFuncProp P := by
    rw [FunctionalFrame.satisfiesFuncProp_iff]
    intro u₁ u₂ hf
    exact False.elim (FunctionalFrame.isPurelyTemporal_iff.mp hpure u₁ u₂ hf)
  exact (singleFormulaDefinesPropIn_iff.mp hA ⟨PUnit.{u + 1}, F₀⟩ hS).mp hP

end InertFlowCriteria

/-! ### Counterexamples to Unrestricted Minimal-Projection Validity Transfer -/

section ValidityTransferCounterexamples

private def ceOrderRel (O : OrderType) : Unit → Unit → Prop :=
  match O with
  | .sPRE | .sLO => fun _ _ ↦ False
  | .PRE | .PO | .LO => fun _ _ ↦ True

private lemma ceOrderRel_isOfOrderType (O : OrderType) : O.Satisfies (ceOrderRel O) := by
  cases O
  · exact ⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩
  · exact ⟨fun _ h ↦ h, fun _ _ _ h _ ↦ h⟩
  · exact ⟨⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩, fun ⟨⟩ ⟨⟩ _ _ ↦ rfl⟩
  · exact ⟨⟨⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩, fun ⟨⟩ ⟨⟩ _ _ ↦ rfl⟩,
      fun _ _ ↦ Or.inl trivial⟩
  · exact ⟨⟨fun _ h ↦ h, fun _ _ _ h _ ↦ h⟩,
      fun ⟨⟩ ⟨⟩ ↦ Or.inr (Or.inl rfl)⟩

/-- Indexed frame over `Fin 2` of order type `O` with singleton flows and all four accessibility
functions $f_{00}, f_{01}, f_{10}, f_{11}$ total, witnessing the failure of minimal-projection
validity transfer at modal depth $1$ without `Formula.HoldsOnInertFlow`. -/
def validityTransferCounterexampleDepthOne (O : OrderType) :
    BundledIndexedFrame (Fin 2) where
  W := univ
  nonempty_W := ⟨0, mem_univ 0⟩
  frame :=
    { nonempty_W := ⟨⟨0, mem_univ 0⟩⟩
      T := fun _ ↦ Unit
      nonempty_T := fun _ ↦ ⟨()⟩
      R := fun _ ↦ match O with
        | .sPRE | .sLO => fun _ _ ↦ False
        | .PRE | .PO | .LO => fun _ _ ↦ True
      func := fun _ _ _ ↦ Part.some () }

theorem validityTransferCounterexampleDepthOne_mem_indexedOrderFrameClass (O : OrderType) :
    validityTransferCounterexampleDepthOne O ∈ indexedOrderFrameClass (Fin 2) O := by
  rw [mem_indexedOrderFrameClass, FunctionalFrame.isOfOrderType_iff]
  intro _
  exact ceOrderRel_isOfOrderType O

private lemma validityTransferCounterexampleDepthOne_W_univ (O : OrderType) :
    (validityTransferCounterexampleDepthOne O).W = univ := rfl

private lemma mem_func_counterexampleDepthOne (O : OrderType)
    (w v : ↥(validityTransferCounterexampleDepthOne O).W)
    (t : (validityTransferCounterexampleDepthOne O).frame.T w)
    (u : (validityTransferCounterexampleDepthOne O).frame.T v) :
    u ∈ (validityTransferCounterexampleDepthOne O).frame.func w v t := by
  change u ∈ Part.some ()
  rcases u with ⟨⟩
  exact Part.mem_some_iff.mpr rfl

/-- The formula $\lozenge \top$ has functional modal depth $1$. -/
lemma dia_top_modalDepth {V : Type*} : ((Formula.top : Formula V).dia).modalDepth = 1 := by
  simp

/-- The formula $\lozenge \top$ fails `Formula.HoldsOnInertFlow` for every temporal reading and
order type. -/
theorem not_holdsOnInertFlow_dia_top {V : Type*} (sem : TemporalSem) (O : OrderType) :
    ¬ Formula.HoldsOnInertFlow.{u} sem (Formula.top : Formula V).dia O := by
  intro h
  let R₀ : PUnit.{u + 1} → PUnit.{u + 1} → Prop :=
    match O with
    | .PRE | .PO | .LO => fun _ _ ↦ True
    | .sPRE | .sLO => fun _ _ ↦ False
  let F₀ : FunctionalFrame PUnit.{u + 1} :=
    { nonempty_W := ⟨PUnit.unit⟩
      T := fun _ ↦ PUnit.{u + 1}
      nonempty_T := fun _ ↦ ⟨PUnit.unit⟩
      R := fun _ ↦ R₀
      func := fun _ _ _ ↦ Part.none }
  have hO : F₀.IsOfOrderType O := by
    rw [FunctionalFrame.isOfOrderType_iff]
    intro _
    cases O
    · exact ⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩
    · exact ⟨fun _ hR ↦ hR, fun _ _ _ hR _ ↦ hR.elim⟩
    · exact ⟨⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩, fun x y _ _ ↦ Subsingleton.elim x y⟩
    · exact ⟨⟨⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩, fun x y _ _ ↦ Subsingleton.elim x y⟩,
        fun _ _ ↦ Or.inl trivial⟩
    · exact ⟨⟨fun _ hR ↦ hR, fun _ _ _ hR _ ↦ hR.elim⟩,
        fun x y ↦ Or.inr (Or.inl (Subsingleton.elim x y))⟩
  have hinert : ∀ w' : PUnit.{u + 1}, ¬ F₀.hasFunc PUnit.unit w' := by
    rintro _ ⟨_, ht⟩
    exact ht
  have hmem := Formula.holdsOnInertFlow_iff.mp h F₀ hO ⟨fun _ ↦ ∅⟩ PUnit.unit hinert PUnit.unit
  rw [Formula.mem_truthSet_dia] at hmem
  rcases hmem with ⟨⟨_, _⟩, hc, _⟩
  exact ((F₀.mem_fwImage_singleton).mp hc).1

/-- Every indexed instance $(\lozenge \top)(i) = \langle i \rangle \top$ is valid in
`validityTransferCounterexampleDepthOne O`. -/
theorem validInFrame_dia_top_toIndexed_counterexampleDepthOne {V : Type*}
    (sem : TemporalSem) (O : OrderType) (i : Fin 2) :
    (((Formula.top : Formula V).dia).toIndexed i).ValidInFrame sem
      (validityTransferCounterexampleDepthOne O) := by
  rw [IndexedFormula.validInFrame_iff]
  rintro M ⟨w, t⟩
  rw [Formula.toIndexed_dia, Formula.toIndexed_top, IndexedFormula.mem_truthSet_dia]
  have hi : i ∈ (validityTransferCounterexampleDepthOne O).W := by
    rw [validityTransferCounterexampleDepthOne_W_univ O]
    exact mem_univ i
  obtain ⟨u⟩ := (validityTransferCounterexampleDepthOne O).frame.nonempty_T ⟨i, hi⟩
  exact ⟨hi, u, mem_func_counterexampleDepthOne O w ⟨i, hi⟩ t u, IndexedFormula.mem_truthSet_top⟩

/-- The unindexed formula $\lozenge \top$ is falsified at target flow $1$ of the minimal projection
$\Sigma_{01}$ of `validityTransferCounterexampleDepthOne O`. -/
theorem not_validInFrame_dia_top_minimalProj_counterexampleDepthOne {V : Type*}
    (sem : TemporalSem) (O : OrderType) :
    ¬ ((Formula.top : Formula V).dia).ValidInFrame sem
        ((validityTransferCounterexampleDepthOne O).minimalProj
          ⟨0, by rw [validityTransferCounterexampleDepthOne_W_univ O]; exact mem_univ 0⟩
          1).frame := by
  let S := validityTransferCounterexampleDepthOne O
  let w₀ : ↥S.W := ⟨0, by rw [validityTransferCounterexampleDepthOne_W_univ O]; exact mem_univ 0⟩
  have hi : (1 : Fin 2) ∈ S.W := by
    rw [validityTransferCounterexampleDepthOne_W_univ O]; exact mem_univ 1
  obtain ⟨t₀⟩ := S.frame.nonempty_T w₀
  obtain ⟨u₁⟩ := S.frame.nonempty_T ⟨1, hi⟩
  have hf : S.frame.hasFunc w₀ ⟨1, hi⟩ :=
    ⟨t₀, (mem_func_counterexampleDepthOne O w₀ ⟨1, hi⟩ t₀ u₁).1⟩
  let v₁ : ↥(S.minimalProjWorlds w₀ 1) := ⟨1, S.snd_mem_minimalProjWorlds w₀ hi hf⟩
  let u₁' : (S.minimalProjFrame w₀ 1).T v₁ := u₁
  intro hval
  have hmem := Formula.validInFrame_iff.mp hval ⟨fun _ ↦ ∅⟩ ⟨v₁, u₁'⟩
  change (⟨v₁, u₁'⟩ : (S.minimalProjFrame w₀ 1).Coord) ∈
      (Formula.top : Formula V).dia.truthSet sem ⟨fun _ ↦ ∅⟩ at hmem
  rw [Formula.mem_truthSet_dia] at hmem
  rcases hmem with ⟨⟨v', u⟩, hc, _⟩
  have hfunc := (S.minimalProjFrame_mem_func_iff w₀ 1 v₁ v' u₁' u).mp
    (((S.minimalProjFrame w₀ 1).mem_fwImage_singleton).mp hc)
  have h10 : (1 : Fin 2) = 0 := hfunc.1.1
  exact absurd h10 (by decide)

/-- Counterexample showing that modal depth $\le 1$ alone (without `Formula.HoldsOnInertFlow`) does
not suffice for full minimal-projection validity transfer in any order type $\mathsf{O}$. -/
theorem exists_counterexample_validity_transfer_modalDepth_one {V : Type*}
    (sem : TemporalSem) (O : OrderType) :
    let A : Formula V := (Formula.top : Formula V).dia
    let S := validityTransferCounterexampleDepthOne O
    A.modalDepth = 1 ∧
      S ∈ indexedOrderFrameClass (Fin 2) O ∧
      (∀ i : Fin 2, (A.toIndexed i).ValidInFrame sem S) ∧
      ¬ ∀ (w : ↥S.W) (i : Fin 2), A.ValidInFrame sem (S.minimalProj w i).frame := by
  refine ⟨dia_top_modalDepth,
    validityTransferCounterexampleDepthOne_mem_indexedOrderFrameClass O,
    validInFrame_dia_top_toIndexed_counterexampleDepthOne sem O, ?_⟩
  intro hall
  exact not_validInFrame_dia_top_minimalProj_counterexampleDepthOne sem O
    (hall ⟨0, by rw [validityTransferCounterexampleDepthOne_W_univ O]; exact mem_univ 0⟩ 1)

/-- Indexed frame over `Fin 2` of order type `O` with singleton flows and active total functions
$\{f_{01}, f_{11}\}$ ($f_{00} = f_{10} = \varnothing$), witnessing the failure of
minimal-projection validity transfer at modal depth $2$ even when `Formula.HoldsOnInertFlow`
holds. -/
def validityTransferCounterexampleDepthTwo (O : OrderType) :
    BundledIndexedFrame (Fin 2) where
  W := univ
  nonempty_W := ⟨0, mem_univ 0⟩
  frame :=
    { nonempty_W := ⟨⟨0, mem_univ 0⟩⟩
      T := fun _ ↦ Unit
      nonempty_T := fun _ ↦ ⟨()⟩
      R := fun _ ↦ match O with
        | .sPRE | .sLO => fun _ _ ↦ False
        | .PRE | .PO | .LO => fun _ _ ↦ True
      func := fun _ v _ ↦ if v.1 = 1 then Part.some () else Part.none }

theorem validityTransferCounterexampleDepthTwo_mem_indexedOrderFrameClass (O : OrderType) :
    validityTransferCounterexampleDepthTwo O ∈ indexedOrderFrameClass (Fin 2) O := by
  rw [mem_indexedOrderFrameClass, FunctionalFrame.isOfOrderType_iff]
  intro _
  exact ceOrderRel_isOfOrderType O

private lemma validityTransferCounterexampleDepthTwo_W_univ (O : OrderType) :
    (validityTransferCounterexampleDepthTwo O).W = univ := rfl

private lemma mem_func_counterexampleDepthTwo_iff (O : OrderType)
    (w v : ↥(validityTransferCounterexampleDepthTwo O).W)
    (t : (validityTransferCounterexampleDepthTwo O).frame.T w)
    (u : (validityTransferCounterexampleDepthTwo O).frame.T v) :
    u ∈ (validityTransferCounterexampleDepthTwo O).frame.func w v t ↔ v.1 = 1 := by
  let u' : Unit := u
  change u' ∈ (if v.1 = 1 then Part.some () else Part.none) ↔ v.1 = 1
  rcases u' with ⟨⟩
  by_cases hv : v.1 = 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hv)), Part.mem_some_iff]
    exact ⟨fun _ ↦ hv, fun _ ↦ rfl⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hv h))]
    exact ⟨fun h ↦ False.elim (Part.notMem_none _ h), fun h ↦ False.elim (hv h)⟩

/-- The formula $\square \lozenge \top$ has functional modal depth $2$. -/
lemma box_dia_top_modalDepth {V : Type*} :
    (((Formula.top : Formula V).dia).box).modalDepth = 2 := by
  simp

/-- The formula $\square \lozenge \top$ satisfies `Formula.HoldsOnInertFlow` for every temporal
reading and every order type. -/
theorem holdsOnInertFlow_box_dia_top {V : Type*} (sem : TemporalSem) (O : OrderType) :
    Formula.HoldsOnInertFlow.{u} sem ((Formula.top : Formula V).dia).box O :=
  Formula.holdsOnInertFlow_box sem (Formula.top : Formula V).dia O

/-- Every indexed instance $(\square \lozenge \top)(i) = [i]\langle i \rangle \top$ is valid in
`validityTransferCounterexampleDepthTwo O`. -/
theorem validInFrame_box_dia_top_toIndexed_counterexampleDepthTwo {V : Type*}
    (sem : TemporalSem) (O : OrderType) (i : Fin 2) :
    ((((Formula.top : Formula V).dia).box).toIndexed i).ValidInFrame sem
      (validityTransferCounterexampleDepthTwo O) := by
  rw [IndexedFormula.validInFrame_iff]
  rintro M ⟨w, t⟩
  rw [Formula.toIndexed_box, Formula.toIndexed_dia, Formula.toIndexed_top,
    IndexedFormula.mem_truthSet_box]
  intro hi u hu
  have hi1 : i = 1 := (mem_func_counterexampleDepthTwo_iff O w ⟨i, hi⟩ t u).mp hu
  subst hi1
  rw [IndexedFormula.mem_truthSet_dia]
  obtain ⟨u'⟩ := (validityTransferCounterexampleDepthTwo O).frame.nonempty_T ⟨1, hi⟩
  exact ⟨hi, u', (mem_func_counterexampleDepthTwo_iff O ⟨1, hi⟩ ⟨1, hi⟩ u u').mpr rfl,
    IndexedFormula.mem_truthSet_top⟩

/-- The unindexed formula $\square \lozenge \top$ is falsified at source flow $0$ of the minimal
projection $\Sigma_{01}$ of `validityTransferCounterexampleDepthTwo O` because $\Sigma_{01}$ drops
$f_{11}$. -/
theorem not_validInFrame_box_dia_top_minimalProj_counterexampleDepthTwo {V : Type*}
    (sem : TemporalSem) (O : OrderType) :
    ¬ (((Formula.top : Formula V).dia).box).ValidInFrame sem
        ((validityTransferCounterexampleDepthTwo O).minimalProj
          ⟨0, by rw [validityTransferCounterexampleDepthTwo_W_univ O]; exact mem_univ 0⟩
          1).frame := by
  let S := validityTransferCounterexampleDepthTwo O
  let w₀ : ↥S.W := ⟨0, by rw [validityTransferCounterexampleDepthTwo_W_univ O]; exact mem_univ 0⟩
  have hi : (1 : Fin 2) ∈ S.W := by
    rw [validityTransferCounterexampleDepthTwo_W_univ O]; exact mem_univ 1
  obtain ⟨t₀⟩ := S.frame.nonempty_T w₀
  obtain ⟨u₁⟩ := S.frame.nonempty_T ⟨1, hi⟩
  have h01 : u₁ ∈ S.frame.func w₀ ⟨1, hi⟩ t₀ :=
    (mem_func_counterexampleDepthTwo_iff O w₀ ⟨1, hi⟩ t₀ u₁).mpr rfl
  have hf : S.frame.hasFunc w₀ ⟨1, hi⟩ := ⟨t₀, h01.1⟩
  let v₀ : ↥(S.minimalProjWorlds w₀ 1) := ⟨0, S.fst_mem_minimalProjWorlds w₀ 1⟩
  let v₁ : ↥(S.minimalProjWorlds w₀ 1) := ⟨1, S.snd_mem_minimalProjWorlds w₀ hi hf⟩
  let t₀' : (S.minimalProjFrame w₀ 1).T v₀ := t₀
  let u₁' : (S.minimalProjFrame w₀ 1).T v₁ := u₁
  intro hval
  have hmem := Formula.validInFrame_iff.mp hval ⟨fun _ ↦ ∅⟩ ⟨v₀, t₀'⟩
  change (⟨v₀, t₀'⟩ : (S.minimalProjFrame w₀ 1).Coord) ∈
      ((Formula.top : Formula V).dia).box.truthSet sem ⟨fun _ ↦ ∅⟩ at hmem
  rw [Formula.mem_truthSet_box] at hmem
  have hv₁_img : (⟨v₁, u₁'⟩ : (S.minimalProjFrame w₀ 1).Coord) ∈
      (S.minimalProjFrame w₀ 1).fwImage v₀ {t₀'} := by
    rw [(S.minimalProjFrame w₀ 1).mem_fwImage_singleton, S.minimalProjFrame_mem_func_iff]
    exact ⟨⟨rfl, rfl, hi, hf⟩, h01⟩
  have hdia := hmem hv₁_img
  rw [Formula.mem_truthSet_dia] at hdia
  rcases hdia with ⟨⟨v', u⟩, hc, _⟩
  have hfunc := (S.minimalProjFrame_mem_func_iff w₀ 1 v₁ v' u₁' u).mp
    (((S.minimalProjFrame w₀ 1).mem_fwImage_singleton).mp hc)
  have h10 : (1 : Fin 2) = 0 := hfunc.1.1
  exact absurd h10 (by decide)

/-- Counterexample showing that `Formula.HoldsOnInertFlow` alone (at functional modal depth $2$,
without `A.modalDepth ≤ 1`) does not suffice for minimal-projection validity transfer in any order
type $\mathsf{O}$. -/
theorem exists_counterexample_validity_transfer_modalDepth_two {V : Type*}
    (sem : TemporalSem) (O : OrderType) :
    let A : Formula V := ((Formula.top : Formula V).dia).box
    let S := validityTransferCounterexampleDepthTwo O
    A.modalDepth = 2 ∧
      Formula.HoldsOnInertFlow.{u} sem A O ∧
      S ∈ indexedOrderFrameClass (Fin 2) O ∧
      (∀ i : Fin 2, (A.toIndexed i).ValidInFrame sem S) ∧
      ¬ ∀ (w : ↥S.W) (i : Fin 2), A.ValidInFrame sem (S.minimalProj w i).frame := by
  refine ⟨box_dia_top_modalDepth,
    holdsOnInertFlow_box_dia_top.{u} sem O,
    validityTransferCounterexampleDepthTwo_mem_indexedOrderFrameClass O,
    validInFrame_box_dia_top_toIndexed_counterexampleDepthTwo sem O, ?_⟩
  intro hall
  exact not_validInFrame_box_dia_top_minimalProj_counterexampleDepthTwo sem O
    (hall ⟨0, mem_univ 0⟩ 1)

end ValidityTransferCounterexamples

/-! ### Sharp Repaired Minimal-Projection Validity Transfer -/

section RepairedValidityTransfer

namespace BundledIndexedFrame

variable {I : Type u} (S : BundledIndexedFrame I)

/-- The coordinate embedding from $\mathrm{Coord}_{\Sigma_{wi}}$ into
$\mathrm{Coord}_{\Sigma^{\mathfrak{I}}}$ is injective. -/
theorem minimalProjCoordToS_injective (w : ↥S.W) (i : I) :
    Function.Injective (S.minimalProjCoordToS w i) := by
  rintro ⟨v₁, t₁⟩ ⟨v₂, t₂⟩ hEq
  have hv : v₁ = v₂ := by
    have h₁ : (S.minimalProjCoordToS w i ⟨v₁, t₁⟩).1.1 =
        (S.minimalProjCoordToS w i ⟨v₂, t₂⟩).1.1 :=
      congrArg (fun c : S.frame.Coord ↦ c.1.1) hEq
    exact Subtype.ext h₁
  subst hv
  have ht : t₁ = t₂ := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
  subst ht
  rfl

/-- For any temporal-boolean formula $B \in L_{T\times W}$ (`B.modalDepth = 0`), evaluation at any
coordinate $c$ of $\Sigma_{wi}$ under the restricted valuation agrees with evaluation of $B(i)$ at
the embedded coordinate in $\Sigma^{\mathfrak{I}}$. -/
theorem mem_truthSet_minimalProj_iff_of_modalDepth_eq_zero {V : Type*}
    (sem : TemporalSem) (w : ↥S.W) (i : I) (M : FunctionalModel S.frame V)
    {B : Formula V} (hB : B.modalDepth = 0) (c : (S.minimalProjFrame w i).Coord) :
    c ∈ B.truthSet sem ⟨fun p ↦ (S.minimalProjCoordToS w i) ⁻¹' M.val p⟩ ↔
      S.minimalProjCoordToS w i c ∈ (B.toIndexed i).truthSet sem M := by
  induction B generalizing c with
  | bot => simp
  | var p => simp [Formula.truthSet_var, IndexedFormula.truthSet_var]
  | imp B₁ B₂ ih₁ ih₂ =>
      rw [Formula.modalDepth_imp, Nat.max_eq_zero_iff] at hB
      simp only [Formula.toIndexed_imp, Formula.mem_truthSet_imp, IndexedFormula.mem_truthSet_imp,
        ih₁ hB.1 c, ih₂ hB.2 c]
  | box B₁ _ =>
      rw [Formula.modalDepth_box] at hB
      exact absurd hB (Nat.succ_ne_zero _)
  | G B₁ ih =>
      rw [Formula.modalDepth_G] at hB
      rcases c with ⟨v, t⟩
      cases sem
      · rw [Formula.toIndexed_G, Formula.mem_truthSet_G_standard,
          IndexedFormula.mem_truthSet_G_standard]
        exact forall₂_congr fun s _ ↦ ih hB ⟨v, s⟩
      · rw [Formula.toIndexed_G, Formula.mem_truthSet_G_strict,
          IndexedFormula.mem_truthSet_G_strict]
        exact forall₂_congr fun s _ ↦ ih hB ⟨v, s⟩
  | H B₁ ih =>
      rw [Formula.modalDepth_H] at hB
      rcases c with ⟨v, t⟩
      cases sem
      · rw [Formula.toIndexed_H, Formula.mem_truthSet_H_standard,
          IndexedFormula.mem_truthSet_H_standard]
        exact forall₂_congr fun s _ ↦ ih hB ⟨v, s⟩
      · rw [Formula.toIndexed_H, Formula.mem_truthSet_H_strict,
          IndexedFormula.mem_truthSet_H_strict]
        exact forall₂_congr fun s _ ↦ ih hB ⟨v, s⟩

/-- For any formula $A \in L_{T\times W}$ of functional modal depth at most $1$, evaluation at any
coordinate $(w, t)$ in the source flow of $\Sigma_{wi}$ under the restricted valuation agrees with
evaluation of $A(i)$ at $(w, t)$ in $\Sigma^{\mathfrak{I}}$. -/
theorem mem_truthSet_minimalProj_fst_iff_of_modalDepth_le_one {V : Type*}
    (sem : TemporalSem) (w : ↥S.W) (i : I) (M : FunctionalModel S.frame V)
    {A : Formula V} (hA : A.modalDepth ≤ 1)
    (t : (S.minimalProjFrame w i).T ⟨w.1, S.fst_mem_minimalProjWorlds w i⟩) :
    (⟨⟨w.1, S.fst_mem_minimalProjWorlds w i⟩, t⟩ : (S.minimalProjFrame w i).Coord) ∈
        A.truthSet sem ⟨fun p ↦ (S.minimalProjCoordToS w i) ⁻¹' M.val p⟩ ↔
      (⟨w, t⟩ : S.frame.Coord) ∈ (A.toIndexed i).truthSet sem M := by
  induction A generalizing t with
  | bot => simp
  | var p =>
      let tS : S.frame.T w := t
      change (⟨⟨w.1, S.fst_mem_minimalProjWorlds w i⟩, t⟩ : (S.minimalProjFrame w i).Coord) ∈
            (Formula.var p).truthSet sem ⟨fun q ↦ (S.minimalProjCoordToS w i) ⁻¹' M.val q⟩ ↔
          (⟨w, tS⟩ : S.frame.Coord) ∈ ((Formula.var p).toIndexed i).truthSet sem M
      rw [Formula.truthSet_var, Formula.toIndexed_var, IndexedFormula.truthSet_var]
      rfl
  | imp A₁ A₂ ih₁ ih₂ =>
      rw [Formula.modalDepth_imp, max_le_iff] at hA
      simp only [Formula.toIndexed_imp, Formula.mem_truthSet_imp, IndexedFormula.mem_truthSet_imp,
        ih₁ hA.1 t, ih₂ hA.2 t]
  | box B _ =>
      rw [Formula.modalDepth_box] at hA
      have hB : B.modalDepth = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hA)
      let tS : S.frame.T w := t
      change (⟨⟨w.1, S.fst_mem_minimalProjWorlds w i⟩, t⟩ : (S.minimalProjFrame w i).Coord) ∈
            B.box.truthSet sem ⟨fun p ↦ (S.minimalProjCoordToS w i) ⁻¹' M.val p⟩ ↔
          (⟨w, tS⟩ : S.frame.Coord) ∈ (B.box.toIndexed i).truthSet sem M
      rw [Formula.toIndexed_box, Formula.mem_truthSet_box]
      rw [IndexedFormula.mem_truthSet_box (S := S) (w := w) (t := tS)]
      constructor
      · intro h hi u hu
        have hf : S.frame.hasFunc w ⟨i, hi⟩ := ⟨tS, hu.1⟩
        let v_i : ↥(S.minimalProjWorlds w i) := ⟨i, S.snd_mem_minimalProjWorlds w hi hf⟩
        have himg : (⟨v_i, u⟩ : (S.minimalProjFrame w i).Coord) ∈
            (S.minimalProjFrame w i).fwImage ⟨w.1, S.fst_mem_minimalProjWorlds w i⟩ {t} := by
          rw [(S.minimalProjFrame w i).mem_fwImage_singleton, S.minimalProjFrame_mem_func_iff]
          exact ⟨⟨rfl, rfl, hi, hf⟩, hu⟩
        exact (S.mem_truthSet_minimalProj_iff_of_modalDepth_eq_zero sem w i M hB ⟨v_i, u⟩).mp
          (h himg)
      · rintro h ⟨⟨x, hx⟩, u⟩ himg
        have hfunc := (S.minimalProjFrame_mem_func_iff w i
          ⟨w.1, S.fst_mem_minimalProjWorlds w i⟩ ⟨x, hx⟩ t u).mp
          (((S.minimalProjFrame w i).mem_fwImage_singleton).mp himg)
        have hxi : x = i := hfunc.1.2.1
        subst hxi
        have hi : x ∈ S.W := S.minimalProjWorlds_subset w x hx
        exact (S.mem_truthSet_minimalProj_iff_of_modalDepth_eq_zero sem w x M hB ⟨⟨x, hx⟩, u⟩).mpr
          (h hi u hfunc.2)
  | G B ih =>
      rw [Formula.modalDepth_G] at hA
      let tS : S.frame.T w := t
      cases sem
      · change (⟨⟨w.1, S.fst_mem_minimalProjWorlds w i⟩, t⟩ : (S.minimalProjFrame w i).Coord) ∈
            B.G.truthSet .standard ⟨fun p ↦ (S.minimalProjCoordToS w i) ⁻¹' M.val p⟩ ↔
          (⟨w, tS⟩ : S.frame.Coord) ∈ (B.G.toIndexed i).truthSet .standard M
        rw [Formula.toIndexed_G, Formula.mem_truthSet_G_standard]
        rw [IndexedFormula.mem_truthSet_G_standard (S := S) (w := w) (t := tS)]
        exact forall₂_congr fun s _ ↦ ih hA s
      · change (⟨⟨w.1, S.fst_mem_minimalProjWorlds w i⟩, t⟩ : (S.minimalProjFrame w i).Coord) ∈
            B.G.truthSet .strict ⟨fun p ↦ (S.minimalProjCoordToS w i) ⁻¹' M.val p⟩ ↔
          (⟨w, tS⟩ : S.frame.Coord) ∈ (B.G.toIndexed i).truthSet .strict M
        rw [Formula.toIndexed_G, Formula.mem_truthSet_G_strict]
        rw [IndexedFormula.mem_truthSet_G_strict (S := S) (w := w) (t := tS)]
        exact forall₂_congr fun s _ ↦ ih hA s
  | H B ih =>
      rw [Formula.modalDepth_H] at hA
      let tS : S.frame.T w := t
      cases sem
      · change (⟨⟨w.1, S.fst_mem_minimalProjWorlds w i⟩, t⟩ : (S.minimalProjFrame w i).Coord) ∈
            B.H.truthSet .standard ⟨fun p ↦ (S.minimalProjCoordToS w i) ⁻¹' M.val p⟩ ↔
          (⟨w, tS⟩ : S.frame.Coord) ∈ (B.H.toIndexed i).truthSet .standard M
        rw [Formula.toIndexed_H, Formula.mem_truthSet_H_standard]
        rw [IndexedFormula.mem_truthSet_H_standard (S := S) (w := w) (t := tS)]
        exact forall₂_congr fun s _ ↦ ih hA s
      · change (⟨⟨w.1, S.fst_mem_minimalProjWorlds w i⟩, t⟩ : (S.minimalProjFrame w i).Coord) ∈
            B.H.truthSet .strict ⟨fun p ↦ (S.minimalProjCoordToS w i) ⁻¹' M.val p⟩ ↔
          (⟨w, tS⟩ : S.frame.Coord) ∈ (B.H.toIndexed i).truthSet .strict M
        rw [Formula.toIndexed_H, Formula.mem_truthSet_H_strict]
        rw [IndexedFormula.mem_truthSet_H_strict (S := S) (w := w) (t := tS)]
        exact forall₂_congr fun s _ ↦ ih hA s

end BundledIndexedFrame

/-- Per-index source-flow validity transfer at modal depth $\le 1$: for any indexed frame $S$ and
index $i \in \mathfrak{I}$, $A(i)$ is valid in $S$ if and only if $A$ holds at every coordinate in
the source flow $w$ of every minimal projection $\Sigma_{wi}$. -/
theorem toIndexed_validInFrame_iff_minimalProj_source_truth {I : Type u} {V : Type*}
    {S : BundledIndexedFrame I} {sem : TemporalSem} {A : Formula V} (hdepth : A.modalDepth ≤ 1)
    (i : I) :
    (A.toIndexed i).ValidInFrame sem S ↔
      ∀ (w : ↥S.W) (M : FunctionalModel (S.minimalProjFrame w i) V)
        (t : (S.minimalProjFrame w i).T ⟨w.1, S.fst_mem_minimalProjWorlds w i⟩),
        (⟨⟨w.1, S.fst_mem_minimalProjWorlds w i⟩, t⟩ : (S.minimalProjFrame w i).Coord) ∈
          A.truthSet sem M := by
  rw [IndexedFormula.validInFrame_iff]
  constructor
  · intro hval w M' t
    let M_lift : FunctionalModel S.frame V := ⟨fun p ↦ (S.minimalProjCoordToS w i) '' M'.val p⟩
    have hEq : (⟨fun p ↦ (S.minimalProjCoordToS w i) ⁻¹' M_lift.val p⟩ :
        FunctionalModel (S.minimalProjFrame w i) V) = M' := by
      cases M' with
      | mk val =>
          congr
          funext p
          exact preimage_image_eq (val p) (S.minimalProjCoordToS_injective w i)
    rw [← hEq]
    exact (S.mem_truthSet_minimalProj_fst_iff_of_modalDepth_le_one sem w i M_lift hdepth t).mpr
      (hval M_lift ⟨w, t⟩)
  · intro hproj M ⟨w, t⟩
    exact (S.mem_truthSet_minimalProj_fst_iff_of_modalDepth_le_one sem w i M hdepth t).mp
      (hproj w ⟨fun p ↦ (S.minimalProjCoordToS w i) ⁻¹' M.val p⟩ t)

/-- Schema source-flow validity transfer at modal depth $\le 1$: $\{A(i) \mid i \in \mathfrak{I}\}$
is valid in $S$ if and only if $A$ holds at every coordinate in the source flow $w$ of every
minimal projection $\Sigma_{wi}$. -/
theorem indexed_schema_valid_iff_minimalProj_source_truth {I : Type u} {V : Type*}
    {S : BundledIndexedFrame I} {sem : TemporalSem} {A : Formula V} (hdepth : A.modalDepth ≤ 1) :
    (∀ i : I, (A.toIndexed i).ValidInFrame sem S) ↔
      ∀ (w : ↥S.W) (i : I) (M : FunctionalModel (S.minimalProjFrame w i) V)
        (t : (S.minimalProjFrame w i).T ⟨w.1, S.fst_mem_minimalProjWorlds w i⟩),
        (⟨⟨w.1, S.fst_mem_minimalProjWorlds w i⟩, t⟩ : (S.minimalProjFrame w i).Coord) ∈
          A.truthSet sem M := by
  rw [forall_comm]
  exact forall_congr' fun i ↦ toIndexed_validInFrame_iff_minimalProj_source_truth hdepth i

/-- Per-index minimal-projection validity transfer:
for $S \in \mathrm{indexedOrderFrameClass}\,I\,O$, if `A.modalDepth ≤ 1` and
`Formula.HoldsOnInertFlow sem A O`, then $A(i)$ is valid in $S$ iff $A$ is valid in $\Sigma_{wi}$
for every $w \in W$. -/
theorem toIndexed_validInFrame_iff_minimalProj_valid {I : Type u} {V : Type*}
    {S : BundledIndexedFrame I} {O : OrderType} (hS : S ∈ indexedOrderFrameClass I O)
    {sem : TemporalSem} {A : Formula V} (hdepth : A.modalDepth ≤ 1)
    (hinert : Formula.HoldsOnInertFlow.{u} sem A O) (i : I) :
    (A.toIndexed i).ValidInFrame sem S ↔
      ∀ w : ↥S.W, A.ValidInFrame sem (S.minimalProj w i).frame := by
  rw [toIndexed_validInFrame_iff_minimalProj_source_truth hdepth i]
  refine forall_congr' fun w ↦ ?_
  change (∀ (M : FunctionalModel (S.minimalProjFrame w i) V)
      (t : (S.minimalProjFrame w i).T ⟨w.1, S.fst_mem_minimalProjWorlds w i⟩),
      (⟨⟨w.1, S.fst_mem_minimalProjWorlds w i⟩, t⟩ : (S.minimalProjFrame w i).Coord) ∈
        A.truthSet sem M) ↔
    A.ValidInFrame sem (S.minimalProjFrame w i)
  rw [Formula.validInFrame_iff]
  constructor
  · intro hsrc M ⟨⟨x, hx⟩, t⟩
    by_cases hxw : x = w.1
    · subst hxw
      exact hsrc M t
    · have hno : ∀ v' : ↥(S.minimalProjWorlds w i),
          ¬ (S.minimalProjFrame w i).hasFunc ⟨x, hx⟩ v' := by
        rintro v' ⟨s, hs⟩
        have hfunc := (S.minimalProjFrame_mem_func_iff w i ⟨x, hx⟩ v' s
          (((S.minimalProjFrame w i).func ⟨x, hx⟩ v' s).get hs)).mp (Part.get_mem hs)
        exact hxw hfunc.1.1
      exact Formula.holdsOnInertFlow_iff.mp hinert (S.minimalProjFrame w i)
        (S.minimalProjFrame_isOfOrderType (mem_indexedOrderFrameClass.mp hS) w i) M ⟨x, hx⟩ hno t
  · intro hall M t
    exact hall M ⟨⟨w.1, S.fst_mem_minimalProjWorlds w i⟩, t⟩

/-- Repaired minimal-projection validity transfer: for any indexed frame $S$ of order type
$\mathsf{O}$ and any formula $A \in L_{T\times W}$ with `A.modalDepth ≤ 1` and
`Formula.HoldsOnInertFlow sem A O`, the indexed schema $\{A(i) \mid i \in \mathfrak{I}\}$ is valid
in $S$ if and only if $A$ is valid in every minimal projection $\Sigma_{wi}$. -/
theorem indexed_schema_valid_iff_minimalProj_valid {I : Type u} {V : Type*}
    {S : BundledIndexedFrame I} {O : OrderType} (hS : S ∈ indexedOrderFrameClass I O)
    {sem : TemporalSem} {A : Formula V} (hdepth : A.modalDepth ≤ 1)
    (hinert : Formula.HoldsOnInertFlow.{u} sem A O) :
    (∀ i : I, (A.toIndexed i).ValidInFrame sem S) ↔
      ∀ (w : ↥S.W) (i : I), A.ValidInFrame sem (S.minimalProj w i).frame := by
  rw [forall_comm]
  exact forall_congr' fun i ↦ toIndexed_validInFrame_iff_minimalProj_valid hS hdepth hinert i

end RepairedValidityTransfer

/-! ### Definability Equivalence Between Minimal and Indexed Frames -/

section DefinabilityEquivalence

/-- An indexed frame satisfies functional property $P$ if and only if all of its minimal
projections $\Sigma_{wi}$ satisfy $P$. -/
theorem BundledIndexedFrame.satisfiesFuncProp_iff_forall_minimalProj {I : Type u}
    (S : BundledIndexedFrame I) (P : FuncProp) :
    S.frame.SatisfiesFuncProp P ↔
      ∀ (w : ↥S.W) (i : I), (S.minimalProj w i).frame.SatisfiesFuncProp P := by
  constructor
  · intro hP w i
    change (S.minimalProjFrame w i).SatisfiesFuncProp P
    rw [FunctionalFrame.satisfiesFuncProp_iff]
    rintro v₁ v₂ ⟨t₀, ht₀⟩
    have hu₀ : ((S.minimalProjFrame w i).func v₁ v₂ t₀).get ht₀ ∈
        (S.minimalProjFrame w i).func v₁ v₂ t₀ := Part.get_mem ht₀
    have hmem := (S.minimalProjFrame_mem_func_iff w i v₁ v₂ t₀ _).mp hu₀
    have hfunc_eq : (S.minimalProjFrame w i).func v₁ v₂ =
        S.frame.func (S.minimalProjWorldToW w i v₁) (S.minimalProjWorldToW w i v₂) := by
      funext t
      apply Part.ext
      intro u
      rw [S.minimalProjFrame_mem_func_iff]
      exact and_iff_right hmem.1
    rw [hfunc_eq]
    exact (FunctionalFrame.satisfiesFuncProp_iff.mp hP)
      (S.minimalProjWorldToW w i v₁) (S.minimalProjWorldToW w i v₂) ⟨t₀, hmem.2.1⟩
  · intro hproj
    rw [FunctionalFrame.satisfiesFuncProp_iff]
    intro w w' hf
    have hP_proj : (S.minimalProjFrame w w'.1).SatisfiesFuncProp P := hproj w w'.1
    rw [FunctionalFrame.satisfiesFuncProp_iff] at hP_proj
    let v₁ : ↥(S.minimalProjWorlds w w'.1) := ⟨w.1, S.fst_mem_minimalProjWorlds w w'.1⟩
    let v₂ : ↥(S.minimalProjWorlds w w'.1) := ⟨w'.1, S.snd_mem_minimalProjWorlds w w'.2 hf⟩
    have hcond : v₁.1 = w.1 ∧ v₂.1 = w'.1 ∧ ∃ hi : w'.1 ∈ S.W, S.frame.hasFunc w ⟨w'.1, hi⟩ :=
      ⟨rfl, rfl, w'.2, hf⟩
    have hfunc_eq : (S.minimalProjFrame w w'.1).func v₁ v₂ = S.frame.func w w' := by
      funext t
      apply Part.ext
      intro u
      rw [S.minimalProjFrame_mem_func_iff]
      exact and_iff_right hcond
    have hf_proj : (S.minimalProjFrame w w'.1).hasFunc v₁ v₂ := by
      rw [FunctionalFrame.hasFunc_iff, hfunc_eq]
      exact hf
    have hres := hP_proj v₁ v₂ hf_proj
    rwa [hfunc_eq] at hres

/-- Syntactic projection from $L^{\mathfrak{I}}$ to $L_{T\times W}$ at a distinguished target index
$i_1 \in \mathfrak{I}$, sending $[i_1] B$ to $\square(B\text{.toModalAt } i_1)$ and $[i] B$ for
$i \neq i_1$ to $\top$ (corresponding to empty functions $f_{wi} = \varnothing$). -/
noncomputable def IndexedFormula.toModalAt {I V : Type*} (i₁ : I) :
    IndexedFormula I V → Formula V
  | .bot => .bot
  | .var p => .var p
  | .imp A B => .imp (A.toModalAt i₁) (B.toModalAt i₁)
  | .box i A => by
      classical
      exact if i = i₁ then .box (A.toModalAt i₁) else .top
  | .G A => .G (A.toModalAt i₁)
  | .H A => .H (A.toModalAt i₁)

namespace IndexedFormula

variable {I V : Type*}

@[simp] lemma toModalAt_bot (i₁ : I) :
    (IndexedFormula.bot : IndexedFormula I V).toModalAt i₁ = .bot := by rfl

@[simp] lemma toModalAt_var (i₁ : I) (p : V) :
    (IndexedFormula.var p : IndexedFormula I V).toModalAt i₁ = .var p := by rfl

@[simp] lemma toModalAt_imp (i₁ : I) (A B : IndexedFormula I V) :
    (IndexedFormula.imp A B).toModalAt i₁ = .imp (A.toModalAt i₁) (B.toModalAt i₁) := by rfl

@[simp] lemma toModalAt_box_self (i₁ : I) (A : IndexedFormula I V) :
    (IndexedFormula.box i₁ A).toModalAt i₁ = .box (A.toModalAt i₁) := by
  simp [toModalAt]

lemma toModalAt_box_of_ne {i i₁ : I} (hne : i ≠ i₁) (A : IndexedFormula I V) :
    (IndexedFormula.box i A).toModalAt i₁ = .top := by
  simp [toModalAt, hne]

@[simp] lemma toModalAt_G (i₁ : I) (A : IndexedFormula I V) :
    (IndexedFormula.G A).toModalAt i₁ = .G (A.toModalAt i₁) := by rfl

@[simp] lemma toModalAt_H (i₁ : I) (A : IndexedFormula I V) :
    (IndexedFormula.H A).toModalAt i₁ = .H (A.toModalAt i₁) := by rfl

/-- On any indexed frame whose active functions all target $i_1$, the truth set of
`B.toModalAt i₁` coincides with the indexed truth set of $B$ in every model. -/
theorem mem_truthSet_toModalAt_iff {I : Type u} {S : BundledIndexedFrame I} {i₁ : I}
    (htarget : ∀ w v : ↥S.W, S.frame.hasFunc w v → v.1 = i₁)
    (sem : TemporalSem) (M : FunctionalModel S.frame V) (B : IndexedFormula I V)
    (c : S.frame.Coord) :
    c ∈ (B.toModalAt i₁).truthSet sem M ↔ c ∈ B.truthSet sem M := by
  induction B generalizing c with
  | bot => simp
  | var p => simp
  | imp B₁ B₂ ih₁ ih₂ =>
      simp only [toModalAt_imp, Formula.mem_truthSet_imp, mem_truthSet_imp, ih₁ c, ih₂ c]
  | box i B₁ ih =>
      rcases c with ⟨w, t⟩
      by_cases hi : i = i₁
      · subst hi
        rw [toModalAt_box_self, Formula.mem_truthSet_box, mem_truthSet_box]
        constructor
        · intro h hi_mem u hu
          have himg : (⟨⟨i, hi_mem⟩, u⟩ : S.frame.Coord) ∈ S.frame.fwImage w {t} :=
            (S.frame.mem_fwImage_singleton).mpr hu
          exact (ih ⟨⟨i, hi_mem⟩, u⟩).mp (h himg)
        · rintro h ⟨⟨x, hx⟩, u⟩ himg
          have hu : u ∈ S.frame.func w ⟨x, hx⟩ t := (S.frame.mem_fwImage_singleton).mp himg
          have hxi : x = i := htarget w ⟨x, hx⟩ ⟨t, hu.1⟩
          subst hxi
          exact (ih ⟨⟨x, hx⟩, u⟩).mpr (h hx u hu)
      · rw [toModalAt_box_of_ne hi]
        simp only [Formula.mem_truthSet_top, mem_truthSet_box, true_iff]
        intro hi_mem u hu
        exact False.elim (hi (htarget w ⟨i, hi_mem⟩ ⟨t, hu.1⟩))
  | G B₁ ih =>
      rcases c with ⟨w, t⟩
      cases sem
      · simp only [toModalAt_G, Formula.mem_truthSet_G_standard, mem_truthSet_G_standard]
        exact forall₂_congr fun s _ ↦ ih ⟨w, s⟩
      · simp only [toModalAt_G, Formula.mem_truthSet_G_strict, mem_truthSet_G_strict]
        exact forall₂_congr fun s _ ↦ ih ⟨w, s⟩
  | H B₁ ih =>
      rcases c with ⟨w, t⟩
      cases sem
      · simp only [toModalAt_H, Formula.mem_truthSet_H_standard, mem_truthSet_H_standard]
        exact forall₂_congr fun s _ ↦ ih ⟨w, s⟩
      · simp only [toModalAt_H, Formula.mem_truthSet_H_strict, mem_truthSet_H_strict]
        exact forall₂_congr fun s _ ↦ ih ⟨w, s⟩

/-- On any indexed frame whose active functions all target $i_1$, frame validity of
`B.toModalAt i₁` in `S.frame` is equivalent to indexed validity of $B$ in $S$. -/
theorem validInFrame_toModalAt_iff {I : Type u} {S : BundledIndexedFrame I} {i₁ : I}
    (htarget : ∀ w v : ↥S.W, S.frame.hasFunc w v → v.1 = i₁)
    (sem : TemporalSem) (B : IndexedFormula I V) :
    (B.toModalAt i₁).ValidInFrame sem S.frame ↔ B.ValidInFrame sem S := by
  rw [Formula.validInFrame_iff, validInFrame_iff]
  exact forall₂_congr fun M c ↦ mem_truthSet_toModalAt_iff htarget sem M B c

end IndexedFormula

/-- Reindexing of a functional frame along an equivalence of world-label types `e : W ≃ W'`. -/
private def reindexFrame {W W' : Type u} (e : W ≃ W') (F : FunctionalFrame W) :
    FunctionalFrame W' where
  nonempty_W := F.nonempty_W.map e
  T w' := F.T (e.symm w')
  nonempty_T w' := F.nonempty_T (e.symm w')
  R w' := F.R (e.symm w')
  func w₁' w₂' := F.func (e.symm w₁') (e.symm w₂')

private def reindexCoordToOrig {W W' : Type u} (e : W ≃ W') (F : FunctionalFrame W)
    (c' : (reindexFrame e F).Coord) : F.Coord :=
  ⟨e.symm c'.1, c'.2⟩

private lemma reindexCoordToOrig_injective {W W' : Type u} (e : W ≃ W') (F : FunctionalFrame W) :
    Function.Injective (reindexCoordToOrig e F) := by
  rintro ⟨w₁', t₁⟩ ⟨w₂', t₂⟩ hEq
  have hw : w₁' = w₂' := e.symm.injective (congrArg Sigma.fst hEq)
  subst hw
  have ht : t₁ = t₂ := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
  subst ht
  rfl

private lemma reindexCoordToOrig_surjective {W W' : Type u} (e : W ≃ W') (F : FunctionalFrame W) :
    Function.Surjective (reindexCoordToOrig e F) := by
  rintro ⟨w, t⟩
  let w' : W' := e w
  have hw : e.symm w' = w := e.symm_apply_apply w
  let t' : (reindexFrame e F).T w' := cast (congrArg F.T hw.symm) t
  refine ⟨⟨w', t'⟩, ?_⟩
  change (⟨e.symm w', t'⟩ : F.Coord) = ⟨w, t⟩
  exact Sigma.ext hw (cast_heq _ t)

private lemma reindexFrame_isOfOrderType_iff {W W' : Type u} (e : W ≃ W') (F : FunctionalFrame W)
    {O : OrderType} :
    (reindexFrame e F).IsOfOrderType O ↔ F.IsOfOrderType O := by
  rw [FunctionalFrame.isOfOrderType_iff, FunctionalFrame.isOfOrderType_iff]
  exact ⟨fun h w ↦ e.symm_apply_apply w ▸ h (e w), fun h w' ↦ h (e.symm w')⟩

private lemma reindexFrame_satisfiesFuncProp_iff {W W' : Type u} (e : W ≃ W')
    (F : FunctionalFrame W) {P : FuncProp} :
    (reindexFrame e F).SatisfiesFuncProp P ↔ F.SatisfiesFuncProp P := by
  rw [FunctionalFrame.satisfiesFuncProp_iff, FunctionalFrame.satisfiesFuncProp_iff]
  constructor
  · intro h w₁ w₂ hf
    have hsp := h (e w₁) (e w₂)
    change F.hasFunc (e.symm (e w₁)) (e.symm (e w₂)) →
      P.Holds (F.R (e.symm (e w₁))) (F.R (e.symm (e w₂))) (F.func (e.symm (e w₁)) (e.symm (e w₂)))
      at hsp
    have h₁ : e.symm (e w₁) = w₁ := e.symm_apply_apply w₁
    have h₂ : e.symm (e w₂) = w₂ := e.symm_apply_apply w₂
    rw [h₁, h₂] at hsp
    exact hsp hf
  · exact fun h w₁' w₂' hf ↦ h (e.symm w₁') (e.symm w₂') hf

private lemma mem_truthSet_reindexFrame_iff {W W' : Type u} {V : Type*} (e : W ≃ W')
    (F : FunctionalFrame W) (sem : TemporalSem) (M : FunctionalModel F V)
    (A : Formula V) (c' : (reindexFrame e F).Coord) :
    c' ∈ A.truthSet sem ⟨fun p ↦ (reindexCoordToOrig e F) ⁻¹' M.val p⟩ ↔
      reindexCoordToOrig e F c' ∈ A.truthSet sem M := by
  induction A generalizing c' with
  | bot => simp
  | var p => rfl
  | imp A₁ A₂ ih₁ ih₂ =>
      simp only [Formula.mem_truthSet_imp, ih₁ c', ih₂ c']
  | box B ih =>
      rcases c' with ⟨w', t⟩
      let t₀ : F.T (e.symm w') := t
      change (⟨w', t₀⟩ : (reindexFrame e F).Coord) ∈ B.box.truthSet sem
          ⟨fun p ↦ (reindexCoordToOrig e F) ⁻¹' M.val p⟩ ↔
        (⟨e.symm w', t₀⟩ : F.Coord) ∈ B.box.truthSet sem M
      rw [Formula.mem_truthSet_box]
      rw [Formula.mem_truthSet_box (F := F) (w := e.symm w') (t := t₀)]
      simp only [subset_def, Sigma.forall, FunctionalFrame.mem_fwImage_singleton]
      constructor
      · intro h v u hu
        have hwv : e.symm (e v) = v := e.symm_apply_apply v
        let u' : (reindexFrame e F).T (e v) := cast (congrArg F.T hwv.symm) u
        have hu' : u' ∈ (reindexFrame e F).func w' (e v) t := by
          change u' ∈ F.func (e.symm w') (e.symm (e v)) t
          have hmem : ∀ (x : W) (hx : x = v) (u₀ : F.T x),
              HEq u₀ u → (x = v → u₀ ∈ F.func (e.symm w') x t) := by
            intro x hx u₀ hheq _
            cases hx
            cases eq_of_heq hheq
            exact hu
          exact hmem (e.symm (e v)) hwv u' (cast_heq _ u) hwv
        have hres := (ih ⟨e v, u'⟩).mp (h (e v) u' hu')
        have hcoord : reindexCoordToOrig e F ⟨e v, u'⟩ = ⟨v, u⟩ := by
          change (⟨e.symm (e v), u'⟩ : F.Coord) = ⟨v, u⟩
          exact Sigma.ext hwv (cast_heq _ u)
        rwa [hcoord] at hres
      · intro h v' u hu
        exact (ih ⟨v', u⟩).mpr (h (e.symm v') u hu)
  | G B ih =>
      rcases c' with ⟨w', t⟩
      let t₀ : F.T (e.symm w') := t
      cases sem
      · change (⟨w', t₀⟩ : (reindexFrame e F).Coord) ∈ B.G.truthSet .standard
            ⟨fun p ↦ (reindexCoordToOrig e F) ⁻¹' M.val p⟩ ↔
          (⟨e.symm w', t₀⟩ : F.Coord) ∈ B.G.truthSet .standard M
        rw [Formula.mem_truthSet_G_standard]
        rw [Formula.mem_truthSet_G_standard (F := F) (w := e.symm w') (t := t₀)]
        exact forall₂_congr fun s _ ↦ ih ⟨w', s⟩
      · change (⟨w', t₀⟩ : (reindexFrame e F).Coord) ∈ B.G.truthSet .strict
            ⟨fun p ↦ (reindexCoordToOrig e F) ⁻¹' M.val p⟩ ↔
          (⟨e.symm w', t₀⟩ : F.Coord) ∈ B.G.truthSet .strict M
        rw [Formula.mem_truthSet_G_strict]
        rw [Formula.mem_truthSet_G_strict (F := F) (w := e.symm w') (t := t₀)]
        exact forall₂_congr fun s _ ↦ ih ⟨w', s⟩
  | H B ih =>
      rcases c' with ⟨w', t⟩
      let t₀ : F.T (e.symm w') := t
      cases sem
      · change (⟨w', t₀⟩ : (reindexFrame e F).Coord) ∈ B.H.truthSet .standard
            ⟨fun p ↦ (reindexCoordToOrig e F) ⁻¹' M.val p⟩ ↔
          (⟨e.symm w', t₀⟩ : F.Coord) ∈ B.H.truthSet .standard M
        rw [Formula.mem_truthSet_H_standard]
        rw [Formula.mem_truthSet_H_standard (F := F) (w := e.symm w') (t := t₀)]
        exact forall₂_congr fun s _ ↦ ih ⟨w', s⟩
      · change (⟨w', t₀⟩ : (reindexFrame e F).Coord) ∈ B.H.truthSet .strict
            ⟨fun p ↦ (reindexCoordToOrig e F) ⁻¹' M.val p⟩ ↔
          (⟨e.symm w', t₀⟩ : F.Coord) ∈ B.H.truthSet .strict M
        rw [Formula.mem_truthSet_H_strict]
        rw [Formula.mem_truthSet_H_strict (F := F) (w := e.symm w') (t := t₀)]
        exact forall₂_congr fun s _ ↦ ih ⟨w', s⟩

private lemma validInFrame_reindexFrame_iff {W W' : Type u} {V : Type*} (e : W ≃ W')
    (F : FunctionalFrame W) (sem : TemporalSem) (A : Formula V) :
    A.ValidInFrame sem (reindexFrame e F) ↔ A.ValidInFrame sem F := by
  rw [Formula.validInFrame_iff, Formula.validInFrame_iff]
  constructor
  · intro h M c
    obtain ⟨c', rfl⟩ := reindexCoordToOrig_surjective e F c
    exact (mem_truthSet_reindexFrame_iff e F sem M A c').mp
      (h ⟨fun p ↦ (reindexCoordToOrig e F) ⁻¹' M.val p⟩ c')
  · intro h M' c'
    let M : FunctionalModel F V := ⟨fun p ↦ (reindexCoordToOrig e F) '' M'.val p⟩
    have hEq : (⟨fun p ↦ (reindexCoordToOrig e F) ⁻¹' M.val p⟩ :
        FunctionalModel (reindexFrame e F) V) = M' := by
      cases M' with
      | mk val =>
          congr
          funext p
          exact preimage_image_eq (val p) (reindexCoordToOrig_injective e F)
    rw [← hEq]
    exact (mem_truthSet_reindexFrame_iff e F sem M A c').mpr (h M (reindexCoordToOrig e F c'))

/-- Forward definability reduction: for any nontrivial index type $\mathfrak{I}$, if $P$ is
$L^{\mathfrak{I}}$-definable in `indexedOrderFrameClass I O`, then $P$ is $L_{T\times W}$-definable
in `minimalOrderFrameClass O`. -/
theorem isDefinableIn_minimalOrderFrameClass_of_isIndexedDefinableIn
    {I : Type u} [Nontrivial I] {V : Type*} {sem : TemporalSem} {O : OrderType} {P : FuncProp}
    (hdef : IsIndexedDefinableIn sem V P (indexedOrderFrameClass I O)) :
    IsDefinableIn sem V P (minimalOrderFrameClass.{u} O) := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne I
  rcases isIndexedDefinableIn_iff.mp hdef with ⟨Γ, hΓ⟩
  rw [isDefinableIn_iff]
  refine ⟨IndexedFormula.toModalAt i₁ '' Γ, ?_⟩
  rintro ⟨W, F⟩ hmem
  rw [mem_minimalOrderFrameClass] at hmem
  rcases hmem with ⟨hO, hmin⟩
  rw [FunctionalFrame.isMinimal_iff] at hmin
  have htwo := (F.hasAtMostTwoFlows_iff_forall₃).mp hmin.1
  have hone := (F.hasAtMostOneFunc_iff).mp hmin.2
  have htarget_exists : ∃ w₁ : W, ∀ w v : W, F.hasFunc w v → v = w₁ := by
    by_cases hact : ∃ w v : W, F.hasFunc w v
    · rcases hact with ⟨w₀, v₀, h₀⟩
      exact ⟨v₀, fun w v h ↦ (hone h h₀).2⟩
    · obtain ⟨w₀⟩ := F.nonempty_W
      exact ⟨w₀, fun w v h ↦ False.elim (hact ⟨w, v, h⟩)⟩
  rcases htarget_exists with ⟨w₁, hw₁⟩
  let ι : W → I := fun w ↦ if w = w₁ then i₁ else i₀
  have hι_inj : Function.Injective ι := by
    intro a b hab
    by_cases ha : a = w₁ <;> by_cases hb : b = w₁
    · exact ha.trans hb.symm
    · have hιa : ι a = i₁ := ite_eq_left_iff.mpr fun hna ↦ False.elim (hna ha)
      have hιb : ι b = i₀ := ite_eq_right_iff.mpr fun hnb ↦ False.elim (hb hnb)
      exact False.elim (hne (hιb.symm.trans (hab.symm.trans hιa)))
    · have hιa : ι a = i₀ := ite_eq_right_iff.mpr fun hna ↦ False.elim (ha hna)
      have hιb : ι b = i₁ := ite_eq_left_iff.mpr fun hnb ↦ False.elim (hnb hb)
      exact False.elim (hne (hιa.symm.trans (hab.trans hιb)))
    · rcases htwo a b w₁ with rfl | hEq | hEq
      · rfl
      · exact False.elim (ha hEq)
      · exact False.elim (hb hEq)
  let e : W ≃ ↥(range ι) := Equiv.ofInjective ι hι_inj
  let S : BundledIndexedFrame I :=
    { W := range ι
      nonempty_W := by obtain ⟨w⟩ := F.nonempty_W; exact ⟨ι w, mem_range_self w⟩
      frame := reindexFrame e F }
  have hS_ord : S ∈ indexedOrderFrameClass I O :=
    mem_indexedOrderFrameClass.mpr ((reindexFrame_isOfOrderType_iff e F).mpr hO)
  have hS_target : ∀ w v : ↥S.W, S.frame.hasFunc w v → v.1 = i₁ := by
    intro w v ⟨t, ht⟩
    have hv_orig : F.hasFunc (e.symm w) (e.symm v) := ⟨t, ht⟩
    have hv_eq : e.symm v = w₁ := hw₁ (e.symm w) (e.symm v) hv_orig
    have hv_apply : v = e w₁ := (Equiv.symm_apply_eq e).mp hv_eq
    have hv_val : v.1 = ι w₁ := congrArg Subtype.val hv_apply
    rw [hv_val]
    simp [ι]
  have hP_iff : F.SatisfiesFuncProp P ↔ S.frame.SatisfiesFuncProp P :=
    (reindexFrame_satisfiesFuncProp_iff e F).symm
  rw [hP_iff, hΓ S hS_ord]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun B _ ↦ ?_
  have h₁ : IndexedFormula.ValidInFrame sem S B ↔
      (B.toModalAt i₁).ValidInFrame sem (reindexFrame e F) :=
    (IndexedFormula.validInFrame_toModalAt_iff hS_target sem B).symm
  exact h₁.trans (validInFrame_reindexFrame_iff e F sem (B.toModalAt i₁))

/-- Depth-$\le 1$ lifting theorem: if $\Gamma \subseteq L_{T\times W}$ defines $P$ in
`minimalOrderFrameClass O` and every $A \in \Gamma$ has `A.modalDepth ≤ 1`, then
$\{A(i) \mid A \in \Gamma, i \in \mathfrak{I}\}$ defines $P$ in `indexedOrderFrameClass I O`. -/
theorem isIndexedDefinableIn_of_definesClass_minimal_modalDepth_le_one
    (I : Type u) {V : Type*} {sem : TemporalSem} {O : OrderType} {P : FuncProp}
    {Γ : Set (Formula V)}
    (hΓ : DefinesClass sem Γ
      {S ∈ minimalOrderFrameClass.{u} O | S.frame.SatisfiesFuncProp P}
      (minimalOrderFrameClass.{u} O))
    (hdepth : ∀ A ∈ Γ, A.modalDepth ≤ 1) :
    IsIndexedDefinableIn sem V P (indexedOrderFrameClass I O) := by
  rw [isIndexedDefinableIn_iff]
  refine ⟨{B | ∃ A ∈ Γ, ∃ i : I, B = A.toIndexed i}, ?_⟩
  intro S hS
  rw [S.satisfiesFuncProp_iff_forall_minimalProj P]
  have hmin_def := (definesClass_iff.mp hΓ).2
  constructor
  · rintro hP _ ⟨A, hA, i, rfl⟩
    refine (toIndexed_validInFrame_iff_minimalProj_valid hS (hdepth A hA)
      (Formula.holdsOnInertFlow_of_definesClass_minimalOrderFrameClass hΓ hA) i).mpr fun w ↦ ?_
    have hmem := S.minimalProj_mem_minimalOrderFrameClass hS w i
    exact (hmin_def (S.minimalProj w i) hmem).mp ⟨hmem, hP w i⟩ A hA
  · intro hvalid w i
    have hmem := S.minimalProj_mem_minimalOrderFrameClass hS w i
    refine ((hmin_def (S.minimalProj w i) hmem).mpr fun A hA ↦ ?_).2
    have hidx : ∀ j : I, (A.toIndexed j).ValidInFrame sem S :=
      fun j ↦ hvalid (A.toIndexed j) ⟨A, hA, j, rfl⟩
    exact (toIndexed_validInFrame_iff_minimalProj_valid hS (hdepth A hA)
      (Formula.holdsOnInertFlow_of_definesClass_minimalOrderFrameClass hΓ hA) i).mp (hidx i) w

/-- Single-formula depth-$\le 1$ lifting corollary: if a single formula $A$ with `A.modalDepth ≤ 1`
defines $P$ in `minimalOrderFrameClass O`, then $\{A(i) \mid i \in \mathfrak{I}\}$ defines $P$ in
`indexedOrderFrameClass I O`. -/
theorem isIndexedDefinableIn_of_singleFormulaDefinesPropIn_minimal_modalDepth_le_one
    (I : Type u) {V : Type*} {sem : TemporalSem} {O : OrderType} {P : FuncProp} {A : Formula V}
    (hA : SingleFormulaDefinesPropIn sem A P (minimalOrderFrameClass.{u} O))
    (hdepth : A.modalDepth ≤ 1) :
    IsIndexedDefinableIn sem V P (indexedOrderFrameClass I O) := by
  rw [isIndexedDefinableIn_iff]
  refine ⟨{B | ∃ i : I, B = A.toIndexed i}, fun S hS ↦ ?_⟩
  rw [S.satisfiesFuncProp_iff_forall_minimalProj P]
  have hsingle := singleFormulaDefinesPropIn_iff.mp hA
  have hinert := Formula.holdsOnInertFlow_of_singleFormulaDefinesPropIn_minimalOrderFrameClass hA
  constructor
  · rintro hP _ ⟨i, rfl⟩
    refine (toIndexed_validInFrame_iff_minimalProj_valid hS hdepth hinert i).mpr fun w ↦ ?_
    exact (hsingle (S.minimalProj w i)
      (S.minimalProj_mem_minimalOrderFrameClass hS w i)).mp (hP w i)
  · intro hvalid w i
    refine (hsingle (S.minimalProj w i)
      (S.minimalProj_mem_minimalOrderFrameClass hS w i)).mpr ?_
    exact (toIndexed_validInFrame_iff_minimalProj_valid hS hdepth hinert i).mp
      (hvalid (A.toIndexed i) ⟨i, rfl⟩) w

/-- Definability equivalence between minimal and indexed frames: for any nontrivial index set
$\mathfrak{I}$ and nonempty variable set $\mathcal{V}$, a functional property $P$ is
$L^{\mathfrak{I}}$-definable in the class of indexed frames of order type $\mathsf{O}$ if and only
if $P$ is definable in the class $\mathsf{O}^2$ of minimal frames. -/
theorem isIndexedDefinableIn_iff_isDefinableIn_minimalOrderFrameClass
    {I : Type u} [Nontrivial I] {V : Type*} [Nonempty V]
    (sem : TemporalSem) (O : OrderType) (P : FuncProp) :
    IsIndexedDefinableIn sem V P (indexedOrderFrameClass I O) ↔
      IsDefinableIn sem V P (minimalOrderFrameClass.{u} O) := by
  constructor
  · exact isDefinableIn_minimalOrderFrameClass_of_isIndexedDefinableIn
  · intro hdef
    rcases exists_singleFormula_modalDepth_le_one_of_isDefinableIn_minimal hdef with
      ⟨A, hdepth, hA⟩
    exact isIndexedDefinableIn_of_singleFormulaDefinesPropIn_minimal_modalDepth_le_one
      I hA hdepth

/-! ### Corollary A.2.4: Complete Classification for Indexed Frames -/

/-- Unified classification of $L^{\mathfrak{I}}$-definability over indexed frames of order type
$\mathsf{O}$ under both the standard ($G, H$) and strict ($G^\ast, H^\ast$) temporal
interpretations. -/
theorem isIndexedDefinableIn_iff_isMinimalDefinable
    {I : Type u} [Nontrivial I] {V : Type*} [Nonempty V]
    (sem : TemporalSem) (O : OrderType) (P : FuncProp) :
    IsIndexedDefinableIn sem V P (indexedOrderFrameClass I O) ↔
      P.IsMinimalDefinable sem O :=
  (isIndexedDefinableIn_iff_isDefinableIn_minimalOrderFrameClass sem O P).trans
    isDefinableIn_minimalOrderFrameClass_iff

/-- Complete classification of $L^{\mathfrak{I}}$-definability over indexed frames of order type
$\mathsf{O}$ under the standard temporal interpretation ($G, H$). -/
theorem isIndexedDefinableIn_standard_iff
    {I : Type u} [Nontrivial I] {V : Type*} [Nonempty V]
    (O : OrderType) (P : FuncProp) :
    IsIndexedDefinableIn .standard V P (indexedOrderFrameClass I O) ↔
      P.IsMinimalDefinableStandard O :=
  (isIndexedDefinableIn_iff_isMinimalDefinable (I := I) (V := V) .standard O P).trans
    FuncProp.isMinimalDefinable_standard

/-- Complete classification of $L^{\mathfrak{I}}$-definability over indexed frames of order type
$\mathsf{O}$ under the strict temporal interpretation ($G^\ast, H^\ast$). -/
theorem isIndexedDefinableIn_strict_iff
    {I : Type u} [Nontrivial I] {V : Type*} [Nonempty V]
    (O : OrderType) (P : FuncProp) :
    IsIndexedDefinableIn .strict V P (indexedOrderFrameClass I O) ↔
      P.IsMinimalDefinableStrict O :=
  (isIndexedDefinableIn_iff_isMinimalDefinable (I := I) (V := V) .strict O P).trans
    FuncProp.isMinimalDefinable_strict

end DefinabilityEquivalence

end Papers.arxiv_2607_01110
