module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Incompleteness in Quantified Conditional Logic", arXiv:2602.04073 (v1),
   https://arxiv.org/abs/2602.04073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04073.Correspondence
public import Papers.arxiv_2602_04073.DSDerivations
public import Papers.arxiv_2602_04073.IdentityModelK

/-!
# Literal Source Discrepancy Counterexamples

Constructs genuine-carrier counterexamples (with non-empty `World` and `Domain` satisfying all
standing frame and model axioms) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) for the literal source discrepancies in Kocurek, Walsh, and Weiss
(`arXiv:2602.04073v1`, `main.tex`):

1. `\label{def:ST}` (`main.tex` lines 590 and 593): literal `QSTLiteralProves` is unsound over
   Stalnakerian selection models (and Stalnakerian quasi-selection models) and is not contained
   in `QSTProves`.
2. `\label{Definition:Quasi Selection Frame}` (`main.tex` line 484): the five literal
   Stalnakerian conditions (`IsStalnakerianLiteral`) without free-variable coincidence
   `sel_congr` fail soundness for `QC2Proves`, `QC2EqProves`, `QC2vProves`, `QC2cProves`, and
   `QSTProves` (affecting `\label{thm:QST-comp}`).
3. `\label{def:QC2-v}` (`main.tex` line 694): literal `QC2vLiteralProves` retaining
   `ax:barcan-gc` is unsound over variable-domain Stalnakerian selection frames and models (and
   over `ConditionalLogic.SelectionFrame.IsWeaklyStalnakerian`), and is not contained in
   `QC2vProves` or `QSTProves`.
4. `\label{Proposition:FrameCorrespondence}` (`main.tex` line 743): a weakly Stalnakerian
   selection frame can validate $\mathsf{QC2^c_E}$ and $\mathsf{QC2^c_=}$ (satisfying
   `IsSelLocallyConstant`) without satisfying `IsLocallyConstant`.
5. Section 5.2 (`main.tex` lines 1413–1416): the variable-domain nested conditional
   generalization rule `rule:uintro-v` fails to preserve validity in the ordering model
   $\mathcal{K}$ (`modelK`), even though $\mathcal{K} \Vdash E(x)$.
6. `\label{new-into-dnf}` (`main.tex` lines 1352–1361): omitting negated exact-cardinality
   conjuncts in `IsModelKIdDNFDisjunctLiteral` makes literal Claim 10 false even when $n \ge 1$.

## Main declarations

* `Papers.arxiv_2602_04073.exists_stalnakerian_not_valid_qstLiteral_allElim`,
  `exists_stalnakerian_not_valid_qstLiteral_eqSubst`,
  `not_qstLiteralProves_sound_stalnakerian`, `exists_qstLiteralProves_not_qstProves`.
* `Papers.arxiv_2602_04073.exists_quasiModel_isStalnakerianLiteral_not_valid_qc2`,
  `not_qc2Proves_sound_stalnakerianLiteralQuasi`,
  `not_qc2EqProves_sound_stalnakerianLiteralQuasi`,
  `not_qc2vProves_sound_stalnakerianLiteralQuasi`,
  `not_qc2cProves_sound_stalnakerianLiteralQuasi`,
  `not_qstProves_sound_stalnakerianLiteralQuasi`.
* `Papers.arxiv_2602_04073.exists_stalnakerian_varDom_not_valid_barcan`,
  `not_qc2vLiteralProves_sound_stalnakerian`, `exists_qc2vLiteralProves_not_qc2vProves`,
  `exists_qc2vLiteralProves_not_qstProves`.
* `Papers.arxiv_2602_04073.exists_weaklyStalnakerian_valid_qc2c_not_isLocallyConstant`.
* `Papers.arxiv_2602_04073.not_modelK_valid_allIntro_var`.
* `Papers.arxiv_2602_04073.IsModelKIdDNFDisjunctLiteral`,
  `exists_negCard_counterexample_to_literal_newIntoDNF`,
  `exists_negCard_counterexample_to_idDNF_without_negCards`.
-/

public section

namespace Papers.arxiv_2602_04073

/-! ### 1. Literal `\label{def:ST}` (`QSTLiteralProves`) Unsoundness -/

private theorem qstCounter_exists :
    ∃ M : ConditionalLogic.SelectionStructure.{0, 0}, M.frame.IsStalnakerian ∧
      ¬ SelectionModel.ValidInModel M (.imp (.all 0 (.predF 0))
        (.imp (.ex 0 (.necST (.eqPred 0 0))) ((Formula.predF 0).substSingle 0 0))) ∧
      ¬ SelectionModel.ValidInModel M
        (.imp (.eqPred 0 0) (.imp (.predF 0) (.predF 1))) := by
  let F : ConditionalLogic.SelectionFrame.{0, 0} :=
    { World := Bool
      Domain := Bool
      nonemptyWorld := ⟨false⟩
      nonemptyDomain := ⟨true⟩
      acc _ _ := True
      sel P w := {u | u ∈ P ∧ (w ∈ P → u = w) ∧ (w ∉ P → u = false ∨ ∀ v ∈ P, v = true)}
      localDomain _ := {true}
      sel_subset_acc _ _ _ _ := trivial }
  let M : ConditionalLogic.SelectionStructure.{0, 0} :=
    { frame := F
      interp n i _ := {t | ∃ hn : n = 1, i = 0 ∧ t (hn ▸ 0) = true} }
  have hwc : ∀ (P : Set Bool) (w : Bool), w ∈ P → w ∈ F.sel P w :=
    fun _ _ hw ↦ ⟨hw, fun _ ↦ rfl, fun hnw ↦ absurd hw hnw⟩
  have hsel_not : ∀ (P : Set Bool) (w u : Bool), w ∉ P → u ∈ P → u ∈ F.sel P w := by
    intro P w u hw hu
    refine ⟨hu, fun hw' ↦ absurd hw' hw, fun _ ↦ ?_⟩
    cases u with
    | false => exact Or.inl rfl
    | true =>
      exact Or.inr fun v hv ↦ by
        cases v <;> cases w <;> first | rfl | exact absurd hv hw | exact absurd hu hw
  have hS : F.IsStalnakerian := by
    rw [ConditionalLogic.SelectionFrame.isStalnakerian_iff,
      ConditionalLogic.SelectionFrame.hasSuccess_iff,
      ConditionalLogic.SelectionFrame.hasWeakCentering_iff,
      ConditionalLogic.SelectionFrame.hasLimitAssumption_iff,
      ConditionalLogic.SelectionFrame.hasUniformity_iff,
      ConditionalLogic.SelectionFrame.hasUniqueness_iff]
    refine ⟨fun _ _ _ h ↦ h.1, hwc, ?_, ?_, ?_⟩
    · intro P w hempty
      ext u
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hu _
      by_cases hw : w ∈ P
      · have hmem := hwc P w hw
        rw [hempty] at hmem
        exact hmem
      · have hmem := hsel_not P w u hw hu
        rw [hempty] at hmem
        exact hmem
    · intro P Q w hPQ hQP
      by_cases hwP : w ∈ P
      · have hwQ : w ∈ Q := hPQ (hwc P w hwP)
        ext u
        exact ⟨fun hu ↦ (hu.2.1 hwP) ▸ hwc Q w hwQ, fun hu ↦ (hu.2.1 hwQ) ▸ hwc P w hwP⟩
      · have hwQ : w ∉ Q := fun hq ↦ hwP (hQP (hwc Q w hq))
        ext u
        exact ⟨fun hu ↦ hsel_not Q w u hwQ (hPQ hu), fun hu ↦ hsel_not P w u hwP (hQP hu)⟩
    · have huniq : ∀ (P : Set Bool) (w u₁ u₂ : Bool),
          u₁ ∈ F.sel P w → u₂ ∈ F.sel P w → u₁ = u₂ := by
        intro P w u₁ u₂ hu₁ hu₂
        by_cases hw : w ∈ P
        · exact (hu₁.2.1 hw).trans (hu₂.2.1 hw).symm
        · cases w <;> cases u₁ <;> cases u₂ <;>
            first | rfl | exact absurd hu₁.1 hw | exact absurd hu₂.1 hw
      exact fun P w {_ _} hu₁ hu₂ ↦ huniq P w _ _ hu₁ hu₂
  refine ⟨M, hS, ?_, ?_⟩
  · rw [SelectionModel.validInModel_def]
    intro hval
    let g : VarAssignment Bool := fun _ ↦ false
    have hsat := hval false g
    rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_imp,
      SelectionModel.satisfies_substSingle] at hsat
    have hall :
        SelectionModel.Satisfies M false g (.all 0 (.predF 0) : Formula .withEq) := by
      rw [SelectionModel.satisfies_all]
      intro a ha
      have hat : a = true := by simpa [M, F] using ha
      subst hat
      rw [Formula.predF_def, Formula.unaryPred_def, SelectionModel.satisfies_pred]
      exact ⟨rfl, rfl, by simp⟩
    have hex : SelectionModel.Satisfies M false g (.ex 0 (.necST (.eqPred 0 0))) := by
      rw [SelectionModel.satisfies_ex]
      refine ⟨true, by simp [M, F], ?_⟩
      rw [Formula.necST_def, SelectionModel.satisfies_would]
      intro u _
      rw [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_eqPred]
    have hf := hsat hall hex
    rw [Formula.predF_def, Formula.unaryPred_def, SelectionModel.satisfies_pred] at hf
    rcases hf with ⟨_, _, hft⟩
    simp [M, g] at hft
  · rw [SelectionModel.validInModel_def]
    intro hval
    let g : VarAssignment Bool := fun n ↦ if n = 0 then true else false
    have hsat := hval false g
    rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_imp,
      SelectionModel.satisfies_eqPred] at hsat
    have hf0 : SelectionModel.Satisfies M false g (.predF 0 : Formula .withEq) := by
      rw [Formula.predF_def, Formula.unaryPred_def, SelectionModel.satisfies_pred]
      exact ⟨rfl, rfl, by simp [g]⟩
    have hf1 := hsat rfl hf0
    rw [Formula.predF_def, Formula.unaryPred_def, SelectionModel.satisfies_pred] at hf1
    rcases hf1 with ⟨_, _, hft⟩
    simp [g] at hft

/-- A Stalnakerian selection model falsifies item 8 of literal `\label{def:ST}` (`main.tex` line
590), where `x = t = 0` captures `x` in $\exists x\,\Box_{\mathrm{ST}}(x = t)$. -/
theorem exists_stalnakerian_not_valid_qstLiteral_allElim :
    ∃ M : ConditionalLogic.SelectionStructure.{0, 0}, M.frame.IsStalnakerian ∧
      QSTLiteralProves (.imp (.all 0 (.predF 0))
        (.imp (.ex 0 (.necST (.eqPred 0 0))) ((Formula.predF 0).substSingle 0 0))) ∧
      ¬ SelectionModel.ValidInModel M (.imp (.all 0 (.predF 0))
        (.imp (.ex 0 (.necST (.eqPred 0 0))) ((Formula.predF 0).substSingle 0 0))) := by
  rcases qstCounter_exists with ⟨M, hS, hnot, _⟩
  exact ⟨M, hS, QSTLiteralProves.allElimLiteral 0 0 (.predF 0), hnot⟩

/-- A Stalnakerian selection model falsifies item 11 of literal `\label{def:ST}` (`main.tex` line
593), where replacement by `x = 1` instead of `s = 0` yields `(0 = 0) ⊃ (F(0) ⊃ F(1))`. -/
theorem exists_stalnakerian_not_valid_qstLiteral_eqSubst :
    ∃ M : ConditionalLogic.SelectionStructure.{0, 0}, M.frame.IsStalnakerian ∧
      QSTLiteralProves (.imp (.eqPred 0 0) (.imp (.predF 0) (.predF 1))) ∧
      ¬ SelectionModel.ValidInModel M
        (.imp (.eqPred 0 0) (.imp (.predF 0) (.predF 1))) := by
  rcases qstCounter_exists with ⟨M, hS, _, hnot⟩
  refine ⟨M, hS, ?_, hnot⟩
  have hrep : Formula.IsModalFreeReplacement 1 0 (.predF 0) (.predF 1) := by
    rw [Formula.predF_def, Formula.predF_def, Formula.unaryPred_def, Formula.unaryPred_def]
    exact .pred fun _ ↦ Or.inr ⟨rfl, rfl⟩
  exact QSTLiteralProves.eqSubstLiteral (s := 0) (t := 0) (x := 1) hrep

/-- Literal `QSTLiteralProves` is unsound over Stalnakerian selection models. -/
theorem not_qstLiteralProves_sound_stalnakerian :
    ¬ ∀ φ : Formula .withEq, QSTLiteralProves φ →
      ∀ M : ConditionalLogic.SelectionStructure.{0, 0},
        M.frame.IsStalnakerian → SelectionModel.ValidInModel M φ := by
  intro h
  rcases exists_stalnakerian_not_valid_qstLiteral_eqSubst with ⟨M, hS, hprov, hnot⟩
  exact hnot (h _ hprov M hS)

/-- Literal `QSTLiteralProves` is unsound over Stalnakerian quasi-selection models (`thm:QST-comp`
semantics). -/
theorem not_qstLiteralProves_sound_stalnakerianQuasi :
    ¬ ∀ φ : Formula .withEq, QSTLiteralProves φ →
      ∀ M : QuasiSelectionModel.{0, 0} .withEq, M.IsStalnakerian → M.ValidInModel φ := by
  intro h
  rcases exists_stalnakerian_not_valid_qstLiteral_eqSubst with ⟨M, hS, hprov, hnot⟩
  have hq := h _ hprov (SelectionModel.toQuasiSelectionModel .withEq M)
    (SelectionModel.toQuasiSelectionModel_isStalnakerian M hS)
  rw [QuasiSelectionModel.validInModel_def] at hq
  rw [SelectionModel.validInModel_def] at hnot
  apply hnot
  intro w g
  have hw := hq w g
  rwa [QuasiSelectionModel.satisfies_def, SelectionModel.toQuasiSelectionModel_truthSet,
    ← SelectionModel.satisfies_def] at hw

private theorem validOnFrame_satisfies {s : LangSig}
    {F : ConditionalLogic.SelectionFrame.{0, 0}}
    {φ : Formula s} (h : SelectionFrame.ValidOnFrame F φ)
    (interp : PredicateInterp F.World F.Domain)
    (w : F.World) (g : VarAssignment F.Domain) :
    SelectionModel.Satisfies ⟨F, interp⟩ w g φ :=
  Eq.mp (SelectionModel.validInModel_def ⟨F, interp⟩ φ)
    (Eq.mp (SelectionFrame.validOnFrame_def F φ) h interp) w g

private theorem not_qstProves_of_not_valid_stalnakerian {φ : Formula .withEq}
    {M : ConditionalLogic.SelectionStructure.{0, 0}} (hS : M.frame.IsStalnakerian)
    (hnot : ¬ SelectionModel.ValidInModel M φ) :
    ¬ QSTProves φ := fun hq ↦ by
  have hvf := (SelectionFrame.validOnFrame_qc2v_iff .withEq M.frame).mpr
    (SelectionFrame.isWeaklyStalnakerian_of_isStalnakerian hS) φ hq.toQC2vEq
  exact hnot (Eq.mp (SelectionFrame.validOnFrame_def M.frame φ) hvf M.interp)

/-- Literal `QSTLiteralProves` strictly exceeds `QSTProves`. -/
theorem exists_qstLiteralProves_not_qstProves :
    ∃ φ : Formula .withEq, QSTLiteralProves φ ∧ ¬ QSTProves φ := by
  rcases exists_stalnakerian_not_valid_qstLiteral_eqSubst with ⟨M, hS, hprov, hnot⟩
  exact ⟨_, hprov, not_qstProves_of_not_valid_stalnakerian hS hnot⟩

/-! ### 2. Literal `\label{def:QC2-v}` (`QC2vLiteralProves`) Unsoundness -/

private theorem varDomBarcanCounter_exists :
    ∃ (M : ConditionalLogic.SelectionStructure.{0, 0}) (w : M.frame.World)
      (g : VarAssignment M.frame.Domain),
      M.frame.IsStalnakerian ∧
        ∀ s : LangSig, ¬ SelectionModel.Satisfies M w g
          (.imp (.all 0 (.would (.nullaryPred 0) (.predF 0)))
            (.would (.nullaryPred 0) (.all 0 (.predF 0))) : Formula s) := by
  let F : ConditionalLogic.SelectionFrame.{0, 0} :=
    { World := Bool
      Domain := Bool
      nonemptyWorld := ⟨false⟩
      nonemptyDomain := ⟨false⟩
      acc _ _ := True
      sel P w := {u | (w ∈ P ∧ u = w) ∨ (w ∉ P ∧ (!w) ∈ P ∧ u = !w)}
      localDomain w := if w then Set.univ else {false}
      sel_subset_acc _ _ _ _ := trivial }
  have hS : F.IsStalnakerian := by
    rw [ConditionalLogic.SelectionFrame.isStalnakerian_iff,
      ConditionalLogic.SelectionFrame.hasSuccess_iff,
      ConditionalLogic.SelectionFrame.hasWeakCentering_iff,
      ConditionalLogic.SelectionFrame.hasLimitAssumption_iff,
      ConditionalLogic.SelectionFrame.hasUniformity_iff,
      ConditionalLogic.SelectionFrame.hasUniqueness_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro P w u hu
      dsimp [F] at hu
      rcases hu with ⟨hw, rfl⟩ | ⟨_, hnw, rfl⟩ <;> assumption
    · intro P w hw
      exact Or.inl ⟨hw, rfl⟩
    · intro P w hP
      have hnotw : w ∉ P := fun hw ↦ by
        have hmem : w ∈ F.sel P w := Or.inl ⟨hw, rfl⟩
        rw [hP] at hmem
        exact hmem
      have hnotnw : (!w) ∉ P := fun hnw ↦ by
        have hmem : (!w) ∈ F.sel P w := Or.inr ⟨hnotw, hnw, rfl⟩
        rw [hP] at hmem
        exact hmem
      ext u
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro huP _
      cases w <;> cases u <;> simp_all
    · intro P Q w hPQ hQP
      ext u
      have hmemP : ∀ x, x ∈ F.sel P w → x ∈ Q := fun _ hx ↦ hPQ hx
      have hmemQ : ∀ x, x ∈ F.sel Q w → x ∈ P := fun _ hx ↦ hQP hx
      dsimp [F] at hmemP hmemQ ⊢
      by_cases hwP : w ∈ P <;> by_cases hnwP : (!w) ∈ P <;>
        by_cases hwQ : w ∈ Q <;> by_cases hnwQ : (!w) ∈ Q <;>
        simp_all
    · intro P w u₁ u₂ hu₁ hu₂
      dsimp [F] at hu₁ hu₂
      rcases hu₁ with ⟨hw, rfl⟩ | ⟨hw, _, rfl⟩ <;>
        rcases hu₂ with ⟨hw', rfl⟩ | ⟨hw', _, rfl⟩
      · rfl
      · exact absurd hw hw'
      · exact absurd hw' hw
      · rfl
  let M : ConditionalLogic.SelectionStructure.{0, 0} :=
    { frame := F
      interp n i u :=
        {t | (n = 0 ∧ i = 0 ∧ u = true) ∨ (∃ hn : n = 1, i = 0 ∧ t (hn ▸ 0) = false)} }
  let g : VarAssignment Bool := fun _ ↦ false
  refine ⟨M, false, g, hS, fun s ↦ ?_⟩
  have hts0 : ∀ g' : VarAssignment Bool,
      SelectionModel.truthSet M (.nullaryPred 0 : Formula s) g' = {true} := by
    intro g'
    ext u
    rw [SelectionModel.mem_truthSet_iff, Formula.nullaryPred_def, SelectionModel.satisfies_pred]
    cases u <;> simp [M]
  have hsel : F.sel {true} false = {true} := by
    ext u
    dsimp [F]
    simp
  rw [SelectionModel.satisfies_imp, not_imp]
  constructor
  · rw [SelectionModel.satisfies_all]
    intro a ha
    have haf : a = false := by simpa [M, F] using ha
    subst haf
    rw [SelectionModel.satisfies_would, hts0, hsel]
    intro u hu
    have hut : u = true := by simpa using hu
    subst hut
    rw [SelectionModel.mem_truthSet_iff, Formula.predF_def, Formula.unaryPred_def,
      SelectionModel.satisfies_pred]
    exact Or.inr ⟨rfl, rfl, by simp⟩
  · rw [SelectionModel.satisfies_would, hts0, hsel]
    intro hsub
    have htrue : SelectionModel.Satisfies M true g (.all 0 (.predF 0)) :=
      (SelectionModel.mem_truthSet_iff M).mp (hsub rfl)
    rw [SelectionModel.satisfies_all] at htrue
    have hf := htrue true (by simp [M, F])
    rw [Formula.predF_def, Formula.unaryPred_def, SelectionModel.satisfies_pred] at hf
    rcases hf with ⟨hn, _⟩ | ⟨_, _, hft⟩
    · simp at hn
    · simp [g] at hft

/-- A 2-world variable-domain Stalnakerian selection model falsifies `ax:barcan-gc` at `false` in
every signature `s` (`main.tex` line 694). -/
theorem exists_stalnakerian_varDom_not_valid_barcan (s : LangSig) :
    ∃ (M : ConditionalLogic.SelectionStructure.{0, 0}) (w : M.frame.World)
      (g : VarAssignment M.frame.Domain),
      M.frame.IsStalnakerian ∧
        ¬ SelectionModel.Satisfies M w g
          (.imp (.all 0 (.would (.nullaryPred 0) (.predF 0)))
            (.would (.nullaryPred 0) (.all 0 (.predF 0))) : Formula s) := by
  rcases varDomBarcanCounter_exists with ⟨M, w, g, hS, hnot⟩
  exact ⟨M, w, g, hS, hnot s⟩

private theorem qc2vLiteral_barcan_instance (vs : VarDomSig) :
    QC2vLiteralProves vs
      (.imp (.all 0 (.would (.nullaryPred 0) (.predF 0)))
        (.would (.nullaryPred 0) (.all 0 (.predF 0)))) :=
  QC2vLiteralProves.barcan (by simp)

/-- Literal `QC2vLiteralProves vs` is unsound over variable-domain Stalnakerian selection
models. -/
theorem not_qc2vLiteralProves_sound_stalnakerian (vs : VarDomSig) :
    ¬ ∀ φ : Formula vs.toLangSig, QC2vLiteralProves vs φ →
      ∀ M : ConditionalLogic.SelectionStructure.{0, 0},
        M.frame.IsStalnakerian → SelectionModel.ValidInModel M φ := by
  intro h
  rcases exists_stalnakerian_varDom_not_valid_barcan vs.toLangSig with ⟨M, w, g, hS, hnot⟩
  have hval := h _ (qc2vLiteral_barcan_instance vs) M hS
  rw [SelectionModel.validInModel_def] at hval
  exact hnot (hval w g)

/-- Literal `QC2vLiteralProves vs` is unsound over variable-domain Stalnakerian quasi-selection
models (`thm:QC2v-comp` semantics). -/
theorem not_qc2vLiteralProves_sound_stalnakerianQuasi (vs : VarDomSig) :
    ¬ ∀ φ : Formula vs.toLangSig, QC2vLiteralProves vs φ →
      ∀ M : QuasiSelectionModel.{0, 0} vs.toLangSig, M.IsStalnakerian → M.ValidInModel φ := by
  intro h
  rcases exists_stalnakerian_varDom_not_valid_barcan vs.toLangSig with ⟨M, w, g, hS, hnot⟩
  have hval := h _ (qc2vLiteral_barcan_instance vs)
    (SelectionModel.toQuasiSelectionModel vs.toLangSig M)
    (SelectionModel.toQuasiSelectionModel_isStalnakerian M hS)
  rw [QuasiSelectionModel.validInModel_def] at hval
  have hf := hval w g
  rw [QuasiSelectionModel.satisfies_def, SelectionModel.toQuasiSelectionModel_truthSet,
    ← SelectionModel.satisfies_def] at hf
  exact hnot hf

/-- Literal `qc2vELiteralLogic` and `qc2vEqLiteralLogic` fail on a Stalnakerian (hence weakly
Stalnakerian) variable-domain selection frame, refuting literal `Proposition:FrameCorrespondence`
(`main.tex` line 743) if `ax:barcan-gc` were retained. -/
theorem exists_weaklyStalnakerian_not_validSetOnFrame_qc2vLiteral :
    ∃ F : ConditionalLogic.SelectionFrame.{0, 0}, F.IsStalnakerian ∧ F.IsWeaklyStalnakerian ∧
      ¬ SelectionFrame.ValidSetOnFrame F qc2vELiteralLogic ∧
      ¬ SelectionFrame.ValidSetOnFrame F qc2vEqLiteralLogic := by
  rcases varDomBarcanCounter_exists with ⟨M, w, g, hS, hnot⟩
  refine ⟨M.frame, hS, SelectionFrame.isWeaklyStalnakerian_of_isStalnakerian hS, ?_, ?_⟩
  · intro hval
    rw [SelectionFrame.validSetOnFrame_iff] at hval
    have hvf := hval _ (mem_qc2vELiteralLogic_iff.mpr (qc2vLiteral_barcan_instance .withE))
    exact hnot .withE (validOnFrame_satisfies hvf M.interp w g)
  · intro hval
    rw [SelectionFrame.validSetOnFrame_iff] at hval
    have hvf := hval _ (mem_qc2vEqLiteralLogic_iff.mpr (qc2vLiteral_barcan_instance .withEq))
    exact hnot .withEq (validOnFrame_satisfies hvf M.interp w g)

/-- Literal `QC2vLiteralProves vs` strictly exceeds `QC2vProves vs`. -/
theorem exists_qc2vLiteralProves_not_qc2vProves (vs : VarDomSig) :
    ∃ φ : Formula vs.toLangSig, QC2vLiteralProves vs φ ∧ ¬ QC2vProves vs φ := by
  rcases exists_stalnakerian_varDom_not_valid_barcan vs.toLangSig with ⟨M, w, g, hS, hnot⟩
  refine ⟨_, qc2vLiteral_barcan_instance vs, fun hprov ↦ ?_⟩
  have hvf := ((SelectionFrame.validOnFrame_qc2v_iff vs M.frame).mpr
    (SelectionFrame.isWeaklyStalnakerian_of_isStalnakerian hS)) _ hprov
  exact hnot (validOnFrame_satisfies hvf M.interp w g)

/-- Literal `QC2vLiteralProves .withEq` is not contained in `QSTProves`. -/
theorem exists_qc2vLiteralProves_not_qstProves :
    ∃ φ : Formula .withEq, QC2vLiteralProves .withEq φ ∧ ¬ QSTProves φ := by
  rcases exists_qc2vLiteralProves_not_qc2vProves .withEq with ⟨φ, hlit, hnot⟩
  exact ⟨φ, hlit, fun hq ↦ hnot hq.toQC2vEq⟩

/-! ### 3. `IsSelLocallyConstant` vs. `IsLocallyConstant` (`Proposition:FrameCorrespondence`) -/

/-- There exists a 2-world weakly Stalnakerian selection frame validating $\mathsf{QC2^c_E}$ and
$\mathsf{QC2^c_=}$ (hence satisfying `IsSelLocallyConstant`) that is not `IsLocallyConstant`
(`main.tex` line 743). -/
theorem exists_weaklyStalnakerian_valid_qc2c_not_isLocallyConstant :
    ∃ F : ConditionalLogic.SelectionFrame.{0, 0},
      F.IsWeaklyStalnakerian ∧ SelectionFrame.IsSelLocallyConstant F ∧
        SelectionFrame.ValidSetOnFrame F qc2cELogic ∧
        SelectionFrame.ValidSetOnFrame F qc2cEqLogic ∧
        ¬ SelectionFrame.IsLocallyConstant F := by
  let F : ConditionalLogic.SelectionFrame.{0, 0} :=
    { World := Bool
      Domain := Bool
      nonemptyWorld := ⟨false⟩
      nonemptyDomain := ⟨false⟩
      acc _ _ := True
      sel P w := {u | u = w ∧ w ∈ P}
      localDomain w := {w}
      sel_subset_acc _ _ _ _ := trivial }
  have hWS : F.IsWeaklyStalnakerian := by
    rw [ConditionalLogic.SelectionFrame.isWeaklyStalnakerian_iff,
      ConditionalLogic.SelectionFrame.hasSuccess_iff,
      ConditionalLogic.SelectionFrame.hasWeakCentering_iff,
      ConditionalLogic.SelectionFrame.hasUniformity_iff,
      ConditionalLogic.SelectionFrame.hasUniqueness_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro P w u ⟨rfl, hw⟩; exact hw
    · intro P w hw; exact ⟨rfl, hw⟩
    · intro P Q w hPQ hQP
      ext u
      dsimp [F]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ hPQ ⟨h1, h2⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ hQP ⟨h1, h2⟩⟩⟩
    · intro P w u₁ u₂ hu₁ hu₂
      exact hu₁.1.trans hu₂.1.symm
  have hSLC : SelectionFrame.IsSelLocallyConstant F := by
    rw [SelectionFrame.isSelLocallyConstant_iff_eq]
    intro w v hr
    rw [SelectionFrame.selReach_iff] at hr
    rcases hr with ⟨P, hvw, _⟩
    subst hvw
    rfl
  refine ⟨F, hWS, hSLC,
    (SelectionFrame.validSetOnFrame_qc2cE_iff F).mpr ⟨hWS, hSLC⟩,
    (SelectionFrame.validSetOnFrame_qc2cEq_iff F).mpr ⟨hWS, hSLC⟩, ?_⟩
  intro hLC
  rw [SelectionFrame.isLocallyConstant_iff_eq] at hLC
  have heq := hLC false true trivial
  have hmem : false ∈ F.localDomain true := by
    rw [← heq]
    rfl
  change false ∈ ({true} : Set Bool) at hmem
  simp at hmem

/-! ### 4. Failure of `rule:uintro-v` in $\mathcal{K}$ (Section 5.2) -/

/-- Section 5.2 (`main.tex` lines 1413–1416): the variable-domain nested conditional
generalization rule `rule:uintro-v` fails to preserve `modelK.ValidInModel`, even though
$\mathcal{K} \Vdash E(y)$. Taking $\psi = \forall x_3\,\neg F(x_3)$,
$\vec{\alpha} = [\exists x_1\,F(x_1)]$, $x = 0$, $y = 2$, and $\phi = \neg F(x_0)$ satisfies all
freshness side conditions and validates the premise in $\mathcal{K}$, yet falsifies the conclusion
at $-\infty$. -/
theorem not_modelK_valid_allIntro_var (vs : VarDomSig) :
    (∀ α ∈ ([Formula.ex 1 (.predF 1)] : List (Formula vs.toLangSig)), (2 : ℕ) ∉ α.freeVars) ∧
      (2 : ℕ) ∉ (Formula.all 3 (.neg (.predF 3)) : Formula vs.toLangSig).freeVars ∧
      (2 : ℕ) ∉ (Formula.all 0 (.neg (.predF 0)) : Formula vs.toLangSig).freeVars ∧
      modelK.ValidInModel (.imp (.all 3 (.neg (.predF 3)))
        (Formula.nestedWould [.ex 1 (.predF 1)]
          (.imp (vs.exForm 2)
            ((Formula.neg (.predF 0) : Formula vs.toLangSig).substSingle 0 2)))) ∧
      ¬ modelK.ValidInModel (.imp (.all 3 (.neg (.predF 3)))
        (Formula.nestedWould [.ex 1 (.predF 1)] (.all 0 (.neg (.predF 0))) :
          Formula vs.toLangSig)) := by
  refine ⟨by simp, by simp, by simp, ?_, ?_⟩
  · rw [OrderModel.validInModel_def]
    intro w g
    rw [OrderModel.satisfies_imp, Formula.nestedWould_cons, Formula.nestedWould_nil]
    intro hbot
    rw [modelK_satisfies_all_neg_predF_iff] at hbot
    subst hbot
    rw [modelK_satisfies_would_bot_iff]
    refine Or.inr ⟨(predNeg (g 2) : WithBot NegInt),
      (modelK_satisfies_ex_predF_iff _ _ _).mpr WithBot.coe_ne_bot, fun y hy hyle ↦ ?_⟩
    cases y using WithBot.recBotCoe with
    | bot => exact absurd rfl ((modelK_satisfies_ex_predF_iff _ _ _).mp hy)
    | coe j =>
        rw [OrderModel.satisfies_imp, OrderModel.satisfies_substSingle, OrderModel.satisfies_neg,
          modelK_satisfies_predF_coe, Function.update_self]
        intro _
        rw [WithBot.coe_le_coe] at hyle
        exact not_le.mpr (lt_of_le_of_lt hyle (predNeg_lt (g 2)))
  · rw [OrderModel.validInModel_def]
    intro hval
    let g : VarAssignment NegInt := fun _ ↦ negOne
    have hsat := hval (⊥ : ModelKWorld) g
    rw [OrderModel.satisfies_imp, Formula.nestedWould_cons, Formula.nestedWould_nil,
      modelK_satisfies_would_bot_iff] at hsat
    rcases hsat ((modelK_satisfies_all_neg_predF_iff ⊥ g 3).mpr rfl) with hempty | ⟨x, hx, hle⟩
    · exact hempty (negOne : WithBot NegInt)
        ((modelK_satisfies_ex_predF_iff _ _ _).mpr WithBot.coe_ne_bot)
    · exact ((modelK_satisfies_ex_predF_iff x g 1).mp hx)
        ((modelK_satisfies_all_neg_predF_iff x g 0).mp (hle x hx le_rfl))

/-! ### 5. Literal `\label{new-into-dnf}` Discrepancy -/

/-- Literal disjunct shapes of Claim 10 (`\label{new-into-dnf}`, `main.tex` lines 1352–1361),
allowing arbitrary identity/non-identity conjuncts and only positive exact-cardinality conjuncts
$\exists_{=k} x\,\neg F(x)$ ($k \ge 1$) with no negated exact-cardinality conjuncts. -/
def IsModelKIdDNFDisjunctLiteral (d : Formula .withEq) : Prop :=
  ∃ (eqs neqs : List (ℕ × ℕ)) (core : Formula .withEq),
    ((∃ (xs ys : List ℕ) (k : ℕ), 1 ≤ k ∧
        core = ((Formula.conjList (xs.map Formula.predF)).and
          (Formula.conjList (ys.map fun y ↦ .neg (.predF y)))).and
          (Formula.existsEqCard k 0 (.neg (.predF 0)))) ∨
      (∃ xs : List ℕ,
        core = (Formula.conjList (xs.map Formula.predF)).and (.ex 0 (.neg (.predF 0)))) ∨
      (∃ (xs : List ℕ) (k : ℕ), 1 ≤ k ∧
        core = ((Formula.conjList (xs.map fun x ↦ .neg (.predF x))).and
          (.ex 0 (.predF 0))).and (Formula.existsEqCard k 0 (.neg (.predF 0)))) ∨
      core = (Formula.ex 0 (.predF 0)).and (.ex 0 (.neg (.predF 0))) ∨
      core = Formula.all 0 (.predF 0)) ∧
    d = (Formula.conjList (eqs.map fun p ↦ .eqPred p.1 p.2)).and
      ((Formula.conjList (neqs.map fun p ↦ .neg (.eqPred p.1 p.2))).and core)

/-- Definitional unfolding of `IsModelKIdDNFDisjunctLiteral`. -/
theorem isModelKIdDNFDisjunctLiteral_def (d : Formula .withEq) :
    IsModelKIdDNFDisjunctLiteral d =
      (∃ (eqs neqs : List (ℕ × ℕ)) (core : Formula .withEq),
        ((∃ (xs ys : List ℕ) (k : ℕ), 1 ≤ k ∧
            core = ((Formula.conjList (xs.map Formula.predF)).and
              (Formula.conjList (ys.map fun y ↦ .neg (.predF y)))).and
              (Formula.existsEqCard k 0 (.neg (.predF 0)))) ∨
          (∃ xs : List ℕ,
            core = (Formula.conjList (xs.map Formula.predF)).and (.ex 0 (.neg (.predF 0)))) ∨
          (∃ (xs : List ℕ) (k : ℕ), 1 ≤ k ∧
            core = ((Formula.conjList (xs.map fun x ↦ .neg (.predF x))).and
              (.ex 0 (.predF 0))).and (Formula.existsEqCard k 0 (.neg (.predF 0)))) ∨
          core = (Formula.ex 0 (.predF 0)).and (.ex 0 (.neg (.predF 0))) ∨
          core = Formula.all 0 (.predF 0)) ∧
        d = (Formula.conjList (eqs.map fun p ↦ .eqPred p.1 p.2)).and
          ((Formula.conjList (neqs.map fun p ↦ .neg (.eqPred p.1 p.2))).and core)) := by rfl

private theorem ofNatNeg_ne_of_lt {a b : ℕ} (h : a < b) : ofNatNeg a ≠ ofNatNeg b := by
  intro heq
  have hv := congrArg Subtype.val heq
  simp only [ofNatNeg_val] at hv
  omega

private theorem ofNatNeg_ne_negOne {m : ℕ} (hm : 1 ≤ m) : ofNatNeg m ≠ negOne := by
  intro heq
  have hv := congrArg Subtype.val heq
  simp only [ofNatNeg_val, negOne_val] at hv
  omega

private theorem not_negOne_le_ofNatNeg {m : ℕ} (hm : 1 ≤ m) : ¬ negOne ≤ ofNatNeg m := by
  change ¬ negOne.1 ≤ (ofNatNeg m).1
  simp only [negOne_val, ofNatNeg_val]
  omega

private theorem negCardCounter_sat_iff (w : ModelKWorld) :
    modelK.Satisfies w (fun _ ↦ negOne)
      ((Formula.ex 0 (.predF 0)).and
        ((Formula.ex 0 (.neg (.predF 0))).and
          (.neg (Formula.existsEqCard 1 0 (.neg (.predF 0)))))) ↔
      ∃ m : ℕ, 2 ≤ m ∧ w = (ofNatNeg m : WithBot NegInt) := by
  rw [OrderModel.satisfies_and, OrderModel.satisfies_and, OrderModel.satisfies_neg,
    modelK_satisfies_ex_predF_iff, modelK_satisfies_ex_neg_predF_iff,
    modelK_satisfies_existsEqCard_neg_predF_iff (le_refl 1)]
  cases w using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
      simp only [ne_eq, WithBot.coe_ne_bot, not_false_eq_true, WithBot.coe_inj, true_and]
      constructor
      · rintro ⟨hk0, hk1⟩
        rcases ofNatNeg_surjective k with ⟨m, rfl⟩
        refine ⟨m, ?_, rfl⟩
        by_contra hm
        have hm' : m = 0 ∨ m = 1 := by omega
        rcases hm' with rfl | rfl
        · apply hk0; ext; simp
        · exact hk1 rfl
      · rintro ⟨m, hm, heq⟩
        subst heq
        exact ⟨ofNatNeg_ne_negOne (by omega), (ofNatNeg_ne_of_lt (by omega)).symm⟩

private theorem eventually_implies_one_of_idClauseCore {core : Formula .withEq}
    (hcore :
      (∃ (xs ys : List ℕ) (k : ℕ), 1 ≤ k ∧
        core = ((Formula.conjList (xs.map Formula.predF)).and
          (Formula.conjList (ys.map fun y ↦ .neg (.predF y)))).and
          (Formula.existsEqCard k 0 (.neg (.predF 0)))) ∨
      (∃ xs : List ℕ,
        core = (Formula.conjList (xs.map Formula.predF)).and (.ex 0 (.neg (.predF 0)))) ∨
      (∃ (xs : List ℕ) (k : ℕ), 1 ≤ k ∧
        core = ((Formula.conjList (xs.map fun x ↦ .neg (.predF x))).and
          (.ex 0 (.predF 0))).and (Formula.existsEqCard k 0 (.neg (.predF 0)))) ∨
      core = (Formula.ex 0 (.predF 0)).and (.ex 0 (.neg (.predF 0))) ∨
      core = Formula.all 0 (.predF 0)) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      modelK.Satisfies (ofNatNeg m : WithBot NegInt) (fun _ ↦ negOne) core →
      modelK.Satisfies (ofNatNeg 1 : WithBot NegInt) (fun _ ↦ negOne) core := by
  rcases hcore with ⟨xs, ys, k, hk, rfl⟩ | ⟨xs, rfl⟩ | ⟨xs, k, hk, rfl⟩ | rfl | rfl
  · refine ⟨max 2 (k + 1), fun m hm hsat ↦ ?_⟩
    rw [OrderModel.satisfies_and, modelK_satisfies_existsEqCard_neg_predF_iff hk,
      WithBot.coe_inj] at hsat
    exact absurd hsat.2 (ofNatNeg_ne_of_lt (by omega)).symm
  · refine ⟨2, fun m hm hsat ↦ ?_⟩
    rcases xs with _ | ⟨x, xs'⟩
    · rw [OrderModel.satisfies_and, List.map_nil, Formula.conjList_nil,
        modelK_satisfies_ex_neg_predF_iff]
      exact ⟨OrderModel.satisfies_top _ _ _,
        fun h ↦ ofNatNeg_ne_negOne (le_refl 1) (WithBot.coe_inj.mp h)⟩
    · rw [OrderModel.satisfies_and, List.map_cons, Formula.conjList_cons,
        OrderModel.satisfies_and, modelK_satisfies_predF_coe] at hsat
      exact absurd hsat.1.1 (not_negOne_le_ofNatNeg (by omega))
  · refine ⟨max 2 (k + 1), fun m hm hsat ↦ ?_⟩
    rw [OrderModel.satisfies_and, modelK_satisfies_existsEqCard_neg_predF_iff hk,
      WithBot.coe_inj] at hsat
    exact absurd hsat.2 (ofNatNeg_ne_of_lt (by omega)).symm
  · refine ⟨2, fun _ _ _ ↦ ?_⟩
    rw [OrderModel.satisfies_and, modelK_satisfies_ex_predF_iff,
      modelK_satisfies_ex_neg_predF_iff]
    exact ⟨WithBot.coe_ne_bot, fun h ↦ ofNatNeg_ne_negOne (le_refl 1) (WithBot.coe_inj.mp h)⟩
  · refine ⟨2, fun m hm hsat ↦ ?_⟩
    rw [modelK_satisfies_all_predF_iff, WithBot.coe_inj] at hsat
    exact absurd hsat (ofNatNeg_ne_negOne (by omega))

private theorem eventually_implies_one_of_wrap {eqs neqs : List (ℕ × ℕ)}
    {core : Formula .withEq}
    (hcore : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      modelK.Satisfies (ofNatNeg m : WithBot NegInt) (fun _ ↦ negOne) core →
      modelK.Satisfies (ofNatNeg 1 : WithBot NegInt) (fun _ ↦ negOne) core) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      modelK.Satisfies (ofNatNeg m : WithBot NegInt) (fun _ ↦ negOne)
        ((Formula.conjList (eqs.map fun p ↦ .eqPred p.1 p.2)).and
          ((Formula.conjList (neqs.map fun p ↦ .neg (.eqPred p.1 p.2))).and core)) →
      modelK.Satisfies (ofNatNeg 1 : WithBot NegInt) (fun _ ↦ negOne)
        ((Formula.conjList (eqs.map fun p ↦ .eqPred p.1 p.2)).and
          ((Formula.conjList (neqs.map fun p ↦ .neg (.eqPred p.1 p.2))).and core)) := by
  rcases hcore with ⟨N, hN⟩
  refine ⟨N, fun m hm hsat ↦ ?_⟩
  simp only [OrderModel.satisfies_and, modelK_satisfies_conjList_iff, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, OrderModel.satisfies_eqPred,
    OrderModel.satisfies_neg] at hsat ⊢
  exact ⟨hsat.1, hsat.2.1, hN m hm hsat.2.2⟩

private theorem not_equiv_negCardCounter_of_eventually (ds : List (Formula .withEq))
    (hev : ∀ d ∈ ds, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      modelK.Satisfies (ofNatNeg m : WithBot NegInt) (fun _ ↦ negOne) d →
      modelK.Satisfies (ofNatNeg 1 : WithBot NegInt) (fun _ ↦ negOne) d) :
    modelK.truthSet ((Formula.ex 0 (.predF 0)).and ((Formula.ex 0 (.neg (.predF 0))).and
        (.neg (Formula.existsEqCard 1 0 (.neg (.predF 0)))))) (fun _ ↦ negOne) ≠
      modelK.truthSet (Formula.disjList ds) (fun _ ↦ negOne) := by
  let φ : Formula .withEq := (Formula.ex 0 (.predF 0)).and
    ((Formula.ex 0 (.neg (.predF 0))).and (.neg (Formula.existsEqCard 1 0 (.neg (.predF 0)))))
  let g : VarAssignment NegInt := fun _ ↦ negOne
  have hlist : ∃ N : ℕ, 2 ≤ N ∧ ∀ d ∈ ds, ∀ m : ℕ, N ≤ m →
      modelK.Satisfies (ofNatNeg m : WithBot NegInt) g d →
      modelK.Satisfies (ofNatNeg 1 : WithBot NegInt) g d := by
    induction ds with
    | nil => exact ⟨2, le_rfl, fun _ h ↦ nomatch h⟩
    | cons d ds ih =>
        rcases hev d List.mem_cons_self with ⟨N₁, hN₁⟩
        rcases ih (fun d' hd' ↦ hev d' (List.mem_cons_of_mem _ hd')) with ⟨N₂, hN₂, hds⟩
        refine ⟨max N₁ N₂, le_trans hN₂ (le_max_right _ _), fun d' hd' m hm hs ↦ ?_⟩
        rcases List.mem_cons.mp hd' with rfl | hd''
        · exact hN₁ m (le_trans (le_max_left _ _) hm) hs
        · exact hds d' hd'' m (le_trans (le_max_right _ _) hm) hs
  rcases hlist with ⟨N, hN2, hds⟩
  intro heq
  have hmemN : (ofNatNeg N : WithBot NegInt) ∈ modelK.truthSet φ g := by
    rw [OrderModel.mem_truthSet_iff, negCardCounter_sat_iff]
    exact ⟨N, hN2, rfl⟩
  rw [heq, OrderModel.mem_truthSet_iff, modelK_satisfies_disjList_iff] at hmemN
  rcases hmemN with ⟨d, hd, hsatN⟩
  have hsat1 : modelK.Satisfies (ofNatNeg 1 : WithBot NegInt) g (Formula.disjList ds) :=
    (modelK_satisfies_disjList_iff _ _ _).mpr ⟨d, hd, hds d hd N le_rfl hsatN⟩
  have hmem1 : (ofNatNeg 1 : WithBot NegInt) ∈ modelK.truthSet φ g := by
    rw [heq, OrderModel.mem_truthSet_iff]
    exact hsat1
  rw [OrderModel.mem_truthSet_iff, negCardCounter_sat_iff] at hmem1
  rcases hmem1 with ⟨m, hm, heqm⟩
  exact ofNatNeg_ne_of_lt (by omega) (WithBot.coe_inj.mp heqm)

/-- Literal Claim 10 (`\label{new-into-dnf}`, `main.tex` lines 1352–1361) fails: the formula
$\exists x_0\,F(x_0) \wedge \exists x_0\,\neg F(x_0) \wedge \neg\exists_{=1}x_0\,\neg F(x_0)$ is
false at $-\infty$ under `g _ = -1`, yet is not $\mathcal{K}$-equivalent to any disjunction of
`IsModelKIdDNFDisjunctLiteral` formulas. -/
theorem exists_negCard_counterexample_to_literal_newIntoDNF :
    ∃ (φ : Formula .withEq) (g : VarAssignment NegInt),
      ¬ modelK.Satisfies (⊥ : ModelKWorld) g φ ∧
        ∀ ds : List (Formula .withEq),
          (∀ d ∈ ds, IsModelKIdDNFDisjunctLiteral d) →
            modelK.truthSet φ g ≠ modelK.truthSet (Formula.disjList ds) g := by
  let φ : Formula .withEq := (Formula.ex 0 (.predF 0)).and
    ((Formula.ex 0 (.neg (.predF 0))).and (.neg (Formula.existsEqCard 1 0 (.neg (.predF 0)))))
  let g : VarAssignment NegInt := fun _ ↦ negOne
  refine ⟨φ, g, ?_, fun ds hds ↦ ?_⟩
  · dsimp [φ]
    rw [OrderModel.satisfies_and, modelK_satisfies_ex_predF_iff]
    simp
  · refine not_equiv_negCardCounter_of_eventually ds fun d hd ↦ ?_
    rcases (isModelKIdDNFDisjunctLiteral_def d).mp (hds d hd) with ⟨eqs, neqs, core, hcore, rfl⟩
    exact eventually_implies_one_of_wrap (eventually_implies_one_of_idClauseCore hcore)

private theorem eventually_implies_one_of_baseDNF {core : Formula .base}
    (hcore : IsModelKDNFDisjunct core) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      modelK.Satisfies (ofNatNeg m : WithBot NegInt) (fun _ ↦ negOne)
        (core.embedBase : Formula .withEq) →
      modelK.Satisfies (ofNatNeg 1 : WithBot NegInt) (fun _ ↦ negOne)
        (core.embedBase : Formula .withEq) := by
  rw [isModelKDNFDisjunct_def] at hcore
  simp only [OrderModel.satisfies_embedBase]
  rcases hcore with ⟨xs, ys, hxs, rfl⟩ | ⟨xs, hxs, rfl⟩ | ⟨xs, rfl⟩ | rfl | rfl
  · rcases List.exists_cons_of_ne_nil hxs with ⟨x, xs', rfl⟩
    refine ⟨2, fun m hm hsat ↦ ?_⟩
    rw [OrderModel.satisfies_and, List.map_cons, Formula.conjList_cons,
      OrderModel.satisfies_and, modelK_satisfies_predF_coe] at hsat
    exact absurd hsat.1.1 (not_negOne_le_ofNatNeg (by omega))
  · rcases List.exists_cons_of_ne_nil hxs with ⟨x, xs', rfl⟩
    refine ⟨2, fun m hm hsat ↦ ?_⟩
    rw [OrderModel.satisfies_and, List.map_cons, Formula.conjList_cons,
      OrderModel.satisfies_and, modelK_satisfies_predF_coe] at hsat
    exact absurd hsat.1.1 (not_negOne_le_ofNatNeg (by omega))
  · refine ⟨2, fun m hm _ ↦ ?_⟩
    rw [OrderModel.satisfies_and, modelK_satisfies_ex_predF_iff, modelK_satisfies_conjList_iff]
    refine ⟨fun _ hmem ↦ ?_, WithBot.coe_ne_bot⟩
    rcases List.mem_map.mp hmem with ⟨y, _, rfl⟩
    rw [OrderModel.satisfies_neg, modelK_satisfies_predF_coe]
    exact not_negOne_le_ofNatNeg (le_refl 1)
  · refine ⟨2, fun _ _ _ ↦ ?_⟩
    rw [OrderModel.satisfies_and, modelK_satisfies_ex_predF_iff,
      modelK_satisfies_ex_neg_predF_iff]
    exact ⟨WithBot.coe_ne_bot, fun h ↦ ofNatNeg_ne_negOne (le_refl 1) (WithBot.coe_inj.mp h)⟩
  · refine ⟨2, fun m hm hsat ↦ ?_⟩
    rw [modelK_satisfies_all_predF_iff, WithBot.coe_inj] at hsat
    exact absurd hsat (ofNatNeg_ne_negOne (by omega))

/-- Even when $n \ge 1$ (`xs ≠ []`) is enforced as in `IsModelKDNFDisjunct` and arbitrary lists of
positive exact-cardinality conjuncts are allowed, omitting negated exact-cardinality conjuncts
(`negCards = []`) in `IsModelKIdDNFDisjunct` still fails on the same counterexample. -/
theorem exists_negCard_counterexample_to_idDNF_without_negCards :
    ∃ (φ : Formula .withEq) (g : VarAssignment NegInt),
      ¬ modelK.Satisfies (⊥ : ModelKWorld) g φ ∧
        ∀ ds : List (Formula .withEq),
          (∀ d ∈ ds, ∃ (eqs neqs : List (ℕ × ℕ)) (posCards : List ℕ) (core : Formula .base),
            (∀ m ∈ posCards, 1 ≤ m) ∧ IsModelKDNFDisjunct core ∧
            d = (Formula.conjList (eqs.map fun p ↦ .eqPred p.1 p.2)).and
              ((Formula.conjList (neqs.map fun p ↦ .neg (.eqPred p.1 p.2))).and
                ((Formula.conjList
                    (posCards.map fun m ↦ Formula.existsEqCard m 0 (.neg (.predF 0)))).and
                  ((Formula.conjList ([] : List (Formula .withEq))).and core.embedBase)))) →
            modelK.truthSet φ g ≠ modelK.truthSet (Formula.disjList ds) g := by
  let φ : Formula .withEq := (Formula.ex 0 (.predF 0)).and
    ((Formula.ex 0 (.neg (.predF 0))).and (.neg (Formula.existsEqCard 1 0 (.neg (.predF 0)))))
  let g : VarAssignment NegInt := fun _ ↦ negOne
  refine ⟨φ, g, ?_, fun ds hds ↦ ?_⟩
  · dsimp [φ]
    rw [OrderModel.satisfies_and, modelK_satisfies_ex_predF_iff]
    simp
  · refine not_equiv_negCardCounter_of_eventually ds fun d hd ↦ ?_
    rcases hds d hd with ⟨eqs, neqs, posCards, core, hpos, hcore, rfl⟩
    refine eventually_implies_one_of_wrap ?_
    cases posCards with
    | nil =>
        rcases eventually_implies_one_of_baseDNF hcore with ⟨N, hN⟩
        refine ⟨N, fun m hm hsat ↦ ?_⟩
        simp only [List.map_nil, Formula.conjList_nil, OrderModel.satisfies_and,
          OrderModel.satisfies_top, true_and] at hsat ⊢
        exact hN m hm hsat
    | cons k ks =>
        have hk : 1 ≤ k := hpos k List.mem_cons_self
        refine ⟨max 2 (k + 1), fun m hm hsat ↦ ?_⟩
        rw [OrderModel.satisfies_and, List.map_cons, Formula.conjList_cons,
          OrderModel.satisfies_and, modelK_satisfies_existsEqCard_neg_predF_iff hk,
          WithBot.coe_inj] at hsat
        exact absurd hsat.1.1 (ofNatNeg_ne_of_lt (by omega)).symm

/-! ### 6. Literal Quasi-Selection Semantics Without `sel_congr` -/

private def quasiCounterRank (w : Fin 3) (b : Bool) (u : Fin 3) : ℕ :=
  if u = w then 0
  else if u = 1 then if b then 1 else 2
  else if u = 2 then if b then 2 else 1
  else 3

private theorem quasiCounterRank_self (w : Fin 3) (b : Bool) :
    quasiCounterRank w b w = 0 := by
  simp [quasiCounterRank]

private def minSetByRank (w : Fin 3) (b : Bool) (P : Set (Fin 3)) : Set (Fin 3) :=
  {u | u ∈ P ∧ ∀ v ∈ P, quasiCounterRank w b u ≤ quasiCounterRank w b v}

private theorem exists_minSetByRank (w : Fin 3) (b : Bool) {P : Set (Fin 3)}
    (hP : P.Nonempty) : ∃ u : Fin 3, u ∈ minSetByRank w b P := by
  classical
  rcases hP with ⟨u₀, hu₀⟩
  have hne : (Finset.univ.filter fun u : Fin 3 ↦ u ∈ P).Nonempty :=
    ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩
  rcases Finset.exists_min_image _ (quasiCounterRank w b) hne with ⟨u, hu, hmin⟩
  exact ⟨u, (Finset.mem_filter.mp hu).2, fun v hv ↦
    hmin v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩

private def quasiCounterInterp : PredicateInterp (Fin 3) Bool :=
  fun n i w ↦ Set.ofPred fun (_ : Fin n → Bool) ↦
    (n = 1 ∧ i = 0 ∧ (w = 1 ∨ w = 2)) ∨ (n = 1 ∧ i = 1 ∧ w = 1)

private def quasiCounterTruthSet :
    {s : LangSig} → Formula s → VarAssignment Bool → Set (Fin 3)
  | _, .pred n i _, _ => {w | (n = 1 ∧ i = 0 ∧ (w = 1 ∨ w = 2)) ∨ (n = 1 ∧ i = 1 ∧ w = 1)}
  | _, .extra a, g => match a with
      | .exAtom _ => Set.univ
      | .eqAtom x y => Set.ofPred fun (_ : Fin 3) ↦ g x = g y
  | _, .neg φ, g => (quasiCounterTruthSet φ g)ᶜ
  | _, .imp φ ψ, g => {w | w ∈ quasiCounterTruthSet φ g → w ∈ quasiCounterTruthSet ψ g}
  | _, .would φ ψ, g =>
      {w | minSetByRank w (g 0) (quasiCounterTruthSet φ g) ⊆ quasiCounterTruthSet ψ g}
  | _, .all x φ, g => {w | ∀ a : Bool, w ∈ quasiCounterTruthSet φ (Function.update g x a)}

private abbrev quasiCounterModel (s : LangSig) : QuasiSelectionModel.{0, 0} s where
  frame :=
    { World := Fin 3
      Domain := Bool
      nonempty_world := ⟨0⟩
      nonempty_domain := ⟨true⟩
      rel _ _ := True
      sel := fun φ w g ↦ minSetByRank w (g 0) (quasiCounterTruthSet φ g)
      localDomain _ := Set.univ
      sel_subset_rel := fun _ _ _ _ _ ↦ trivial }
  interp := quasiCounterInterp

private theorem quasiCounterModel_truthSet {s : LangSig} (φ : Formula s)
    (g : VarAssignment Bool) :
    (quasiCounterModel s).truthSet φ g = quasiCounterTruthSet φ g := by
  induction φ generalizing g with
  | pred n i xs =>
      ext w
      rw [QuasiSelectionModel.mem_truthSet_iff, QuasiSelectionModel.satisfies_pred]
      simp [quasiCounterModel, quasiCounterInterp, quasiCounterTruthSet, Set.mem_ofPred_eq]
  | extra a =>
      cases a with
      | exAtom x =>
          ext w
          rw [← Formula.exPred_def, QuasiSelectionModel.mem_truthSet_iff,
            QuasiSelectionModel.satisfies_exPred]
          simp [quasiCounterModel, Formula.exPred_def, quasiCounterTruthSet]
      | eqAtom x y =>
          ext w
          rw [← Formula.eqPred_def, QuasiSelectionModel.mem_truthSet_iff,
            QuasiSelectionModel.satisfies_eqPred]
          simp [Formula.eqPred_def, quasiCounterTruthSet, Set.mem_ofPred_eq]
  | neg φ ih =>
      ext w
      rw [QuasiSelectionModel.mem_truthSet_iff, QuasiSelectionModel.satisfies_neg,
        ← QuasiSelectionModel.mem_truthSet_iff, ih]
      simp [quasiCounterTruthSet]
  | imp φ ψ ih₁ ih₂ =>
      ext w
      rw [QuasiSelectionModel.mem_truthSet_iff, QuasiSelectionModel.satisfies_imp,
        ← QuasiSelectionModel.mem_truthSet_iff, ← QuasiSelectionModel.mem_truthSet_iff,
        ih₁, ih₂]
      simp [quasiCounterTruthSet]
  | would φ ψ _ ih₂ =>
      ext w
      rw [QuasiSelectionModel.mem_truthSet_iff, QuasiSelectionModel.satisfies_would, ih₂]
      simp [quasiCounterTruthSet]
  | all x φ ih =>
      ext w
      rw [QuasiSelectionModel.mem_truthSet_iff, QuasiSelectionModel.satisfies_all]
      simp only [quasiCounterModel, Set.mem_univ, forall_true_left,
        ← QuasiSelectionModel.mem_truthSet_iff, ih]
      simp [quasiCounterTruthSet]

private theorem quasiCounterModel_isStalnakerianLiteral (s : LangSig) :
    (quasiCounterModel s).IsStalnakerianLiteral where
  success φ w g _ hu := (quasiCounterModel_truthSet φ g).symm ▸ hu.1
  weakCentering φ w g hw :=
    ⟨(quasiCounterModel_truthSet φ g) ▸ hw, fun _ _ ↦ by
      rw [quasiCounterRank_self]; exact Nat.zero_le _⟩
  limitAssumption φ w g hempty := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx _
    rw [quasiCounterModel_truthSet] at hx
    rcases exists_minSetByRank w (g 0) ⟨x, hx⟩ with ⟨u, hu⟩
    change u ∈ (quasiCounterModel s).frame.sel φ w g at hu
    rw [hempty] at hu
    exact hu
  uniformity φ ψ w g h12 h21 := by
    rw [quasiCounterModel_truthSet] at h12 h21
    ext u
    change u ∈ minSetByRank w (g 0) (quasiCounterTruthSet φ g) ↔
      u ∈ minSetByRank w (g 0) (quasiCounterTruthSet ψ g)
    constructor
    · intro hu
      have huQ : u ∈ quasiCounterTruthSet ψ g := h12 hu
      refine ⟨huQ, fun v hvQ ↦ ?_⟩
      rcases exists_minSetByRank w (g 0) ⟨v, hvQ⟩ with ⟨q, hq⟩
      exact le_trans (hu.2 q (h21 hq)) (hq.2 v hvQ)
    · intro hu
      have huP : u ∈ quasiCounterTruthSet φ g := h21 hu
      refine ⟨huP, fun v hvP ↦ ?_⟩
      rcases exists_minSetByRank w (g 0) ⟨v, hvP⟩ with ⟨p, hp⟩
      exact le_trans (hu.2 p (h12 hp)) (hp.2 v hvP)
  uniqueness φ w g u₁ hu₁ u₂ hu₂ := by
    have hinj : ∀ (w' : Fin 3) (b : Bool) (a₁ a₂ : Fin 3),
        quasiCounterRank w' b a₁ = quasiCounterRank w' b a₂ → a₁ = a₂ := by decide
    exact hinj w (g 0) u₁ u₂ (le_antisymm (hu₁.2 u₂ hu₂.1) (hu₂.2 u₁ hu₁.1))

private theorem quasiCounterModel_isGloballyConstant (s : LangSig) :
    (quasiCounterModel s).frame.IsGloballyConstant := by
  rw [QuasiSelectionFrame.isGloballyConstant_def]
  intro _; rfl

private theorem quasiCounterModel_not_valid (s : LangSig) :
    ¬ (quasiCounterModel s).ValidInModel
      (.imp (.would (.predF 1) (.predG 1)) (.all 0 (.would (.predF 1) (.predG 1)))) := by
  rw [QuasiSelectionModel.validInModel_def]
  intro hval
  let θ : Formula s := .would (.predF 1) (.predG 1)
  let g : VarAssignment Bool := fun _ ↦ true
  have hsat := (QuasiSelectionModel.satisfies_imp (quasiCounterModel s) 0 g θ (.all 0 θ)).mp
    (hval 0 g)
  have hθ : (quasiCounterModel s).Satisfies 0 g θ := by
    rw [QuasiSelectionModel.satisfies_would, quasiCounterModel_truthSet]
    intro u hu
    rcases hu with ⟨huP, hmin⟩
    have h1P : (1 : Fin 3) ∈ quasiCounterTruthSet (.predF 1 : Formula s) g := by
      simp [Formula.predF_def, Formula.unaryPred_def, quasiCounterTruthSet]
    have hle := hmin 1 h1P
    have hrank1 : quasiCounterRank 0 true 1 = 1 := by decide
    have hpredF : u = 1 ∨ u = 2 := by
      simpa [Formula.predF_def, Formula.unaryPred_def, quasiCounterTruthSet] using huP
    rcases hpredF with rfl | rfl
    · simp [Formula.predG_def, Formula.unaryPred_def, quasiCounterTruthSet]
    · have hrank2 : quasiCounterRank 0 true 2 = 2 := by decide
      rw [hrank1, hrank2] at hle
      omega
  have hall := (QuasiSelectionModel.satisfies_all (quasiCounterModel s) 0 g 0 θ).mp
    (hsat hθ) false trivial
  rw [QuasiSelectionModel.satisfies_would, quasiCounterModel_truthSet] at hall
  have h2min : (2 : Fin 3) ∈ minSetByRank 0 (Function.update g 0 false 0)
      (quasiCounterTruthSet (.predF 1 : Formula s) (Function.update g 0 false)) := by
    refine ⟨?_, fun v hv ↦ ?_⟩
    · simp [Formula.predF_def, Formula.unaryPred_def, quasiCounterTruthSet]
    · have hpredF : v = 1 ∨ v = 2 := by
        simpa [Formula.predF_def, Formula.unaryPred_def, quasiCounterTruthSet] using hv
      rw [Function.update_self]
      rcases hpredF with rfl | rfl <;> decide
  have h2G := hall h2min
  simp [Formula.predG_def, Formula.unaryPred_def, quasiCounterTruthSet] at h2G

private theorem taut_imp_self {s : LangSig} (φ : Formula s) :
    Formula.IsTautologyInstance (.imp φ φ) :=
  (PForm5.imp .v0 .v0).isTautologyInstance φ .top .top .top (by decide)

/-- There exists a 3-world globally constant quasi-selection model satisfying all five literal
Stalnakerian conditions (`IsStalnakerianLiteral`, `main.tex` line 484) that falsifies the provable
$\mathsf{QC2}$ theorem $(F(x_1) > G(x_1)) \supset \forall x_0\,(F(x_1) > G(x_1))$. -/
theorem exists_quasiModel_isStalnakerianLiteral_not_valid_qc2 :
    ∃ M : QuasiSelectionModel.{0, 0} .base,
      M.IsStalnakerianLiteral ∧ M.frame.IsGloballyConstant ∧
        ∃ φ : Formula .base, QC2Proves φ ∧ ¬ M.ValidInModel φ := by
  let θ : Formula .base := .would (.predF 1) (.predG 1)
  refine ⟨quasiCounterModel .base, quasiCounterModel_isStalnakerianLiteral .base,
    quasiCounterModel_isGloballyConstant .base, .imp θ (.all 0 θ), ?_,
    quasiCounterModel_not_valid .base⟩
  exact QC2Proves.allIntro (x := 0) (y := 0) (by simp [θ]) (by simp [θ])
    (by rw [Formula.substSingle_self]; exact .pl (taut_imp_self θ))

/-- Soundness of $\mathsf{QC2}$ fails over globally constant quasi-selection models satisfying only
`IsStalnakerianLiteral` without `sel_congr`. -/
theorem not_qc2Proves_sound_stalnakerianLiteralQuasi :
    ¬ ∀ φ : Formula .base, QC2Proves φ →
      ∀ M : QuasiSelectionModel.{0, 0} .base,
        M.IsStalnakerianLiteral → M.frame.IsGloballyConstant → M.ValidInModel φ := by
  intro h
  rcases exists_quasiModel_isStalnakerianLiteral_not_valid_qc2 with ⟨M, hS, hgc, φ, hprov, hnot⟩
  exact hnot (h φ hprov M hS hgc)

/-- Soundness of $\mathsf{QC2_=}$ fails over globally constant quasi-selection models satisfying
only `IsStalnakerianLiteral` without `sel_congr`. -/
theorem not_qc2EqProves_sound_stalnakerianLiteralQuasi :
    ¬ ∀ φ : Formula .withEq, QC2EqProves φ →
      ∀ M : QuasiSelectionModel.{0, 0} .withEq,
        M.IsStalnakerianLiteral → M.frame.IsGloballyConstant → M.ValidInModel φ := by
  intro h
  let θ : Formula .withEq := .would (.predF 1) (.predG 1)
  have hprov : QC2EqProves (.imp θ (.all 0 θ)) :=
    QC2EqProves.allIntro (x := 0) (y := 0) (by simp [θ]) (by simp [θ])
      (by rw [Formula.substSingle_self]; exact .pl (taut_imp_self θ))
  exact quasiCounterModel_not_valid .withEq
    (h _ hprov (quasiCounterModel .withEq) (quasiCounterModel_isStalnakerianLiteral .withEq)
      (quasiCounterModel_isGloballyConstant .withEq))

private theorem qc2v_taut_all_selCongr (vs : VarDomSig) :
    QC2vProves vs
      (.imp (.would (.predF 1) (.predG 1)) (.all 0 (.would (.predF 1) (.predG 1)))) := by
  let θ : Formula vs.toLangSig := .would (.predF 1) (.predG 1)
  have himp : QC2vProves vs (.imp θ (Formula.nestedWould [] (.imp (vs.exForm 0)
      (θ.substSingle 0 0)))) := by
    rw [Formula.nestedWould_nil, Formula.substSingle_self]
    exact .pl ((PForm5.imp .v0 (.imp .v1 .v0)).isTautologyInstance θ (vs.exForm 0) .top .top
      (by decide))
  have hall := QC2vProves.allIntro (x := 0) (y := 0) (αs := []) (by simp) (by simp [θ])
    (by simp [θ]) himp
  simpa [Formula.nestedWould_nil] using hall

/-- Soundness of $\mathsf{QC2^v_{E/=}}$ fails over quasi-selection models satisfying only
`IsStalnakerianLiteral` without `sel_congr`. -/
theorem not_qc2vProves_sound_stalnakerianLiteralQuasi (vs : VarDomSig) :
    ¬ ∀ φ : Formula vs.toLangSig, QC2vProves vs φ →
      ∀ M : QuasiSelectionModel.{0, 0} vs.toLangSig,
        M.IsStalnakerianLiteral → M.ValidInModel φ := by
  intro h
  exact quasiCounterModel_not_valid vs.toLangSig
    (h _ (qc2v_taut_all_selCongr vs) (quasiCounterModel vs.toLangSig)
      (quasiCounterModel_isStalnakerianLiteral vs.toLangSig))

/-- Soundness of $\mathsf{QC2^c_{E/=}}$ fails over locally constant quasi-selection models
satisfying only `IsStalnakerianLiteral` without `sel_congr`. -/
theorem not_qc2cProves_sound_stalnakerianLiteralQuasi (vs : VarDomSig) :
    ¬ ∀ φ : Formula vs.toLangSig, QC2cProves vs φ →
      ∀ M : QuasiSelectionModel.{0, 0} vs.toLangSig,
        M.IsStalnakerianLiteral → M.frame.IsLocallyConstant → M.ValidInModel φ := by
  intro h
  have hlc : (quasiCounterModel vs.toLangSig).frame.IsLocallyConstant := by
    rw [QuasiSelectionFrame.isLocallyConstant_def]
    intro _ _ _; rfl
  exact quasiCounterModel_not_valid vs.toLangSig
    (h _ (qc2v_taut_all_selCongr vs).toQC2c (quasiCounterModel vs.toLangSig)
      (quasiCounterModel_isStalnakerianLiteral vs.toLangSig) hlc)

/-- Soundness of $\mathsf{QST}$ fails over quasi-selection models satisfying only
`IsStalnakerianLiteral` without `sel_congr`. -/
theorem not_qstProves_sound_stalnakerianLiteralQuasi :
    ¬ ∀ φ : Formula .withEq, QSTProves φ →
      ∀ M : QuasiSelectionModel.{0, 0} .withEq,
        M.IsStalnakerianLiteral → M.ValidInModel φ := by
  intro h
  let θ : Formula .withEq := .would (.predF 1) (.predG 1)
  have hprov : QSTProves (.imp θ (.all 0 θ)) :=
    QSTProves.genImp (by simp [θ]) (.pl (taut_imp_self θ))
  exact quasiCounterModel_not_valid .withEq
    (h _ hprov (quasiCounterModel .withEq) (quasiCounterModel_isStalnakerianLiteral .withEq))

end Papers.arxiv_2602_04073
