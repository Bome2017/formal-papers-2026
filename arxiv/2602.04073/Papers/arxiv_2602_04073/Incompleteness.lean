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

public import Papers.arxiv_2602_04073.QuasiCompleteness
public import Papers.arxiv_2602_04073.ModelKGen
public import Papers.arxiv_2602_04073.IdentityModelK
public import Papers.arxiv_2602_04073.Correspondence

/-!
# Selection-Frame Incompleteness Theorems

Formalizes the main selection-frame incompleteness theorems of Kocurek, Walsh, and Weiss
(`arXiv:2602.04073v1`, Sections 4 and 5) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* Unprovability of $\neg\mathsf{DS}_G$ across $\mathsf{QC2}$, $\mathsf{QC2_=}$,
  $\mathsf{QC2^v_{E/=}}$, $\mathsf{QC2^c_{E/=}}$, and $\mathsf{QST}$ (as well as outer-modal
  Barcan variants $\mathsf{QC2}_{\Box\mathrm{BF}}$ and $\mathsf{QC2}_{=,\Box\mathrm{BF}}$) via the
  globally constant Stalnakerian quasi-selection model `quasiModelKRel`.
* Unprovability of $\neg\mathsf{DS}$ across $\mathsf{QC2^v_{E/=}}$ and $\mathsf{QST}$ via the
  variable-domain Stalnakerian quasi-selection model `quasiModelKVar`.
* Selection-frame incompleteness (`IsSelectionFrameIncomplete.{u, v}` over
  `ConditionalLogic.SelectionFrame.{u, v}`) at all universe levels for
  `qc2Logic`, `qc2EqLogic`,
  `qc2vELogic`, `qc2vEqLogic`, `qc2cELogic`, and `qc2cEqLogic`, and
  `qstLogic`, together with the outer-modal Barcan systems
  `qc2ModalBFLogic` and `qc2EqModalBFLogic` proved directly via $\mathcal{K}$ and
  $\neg\mathsf{DS}$, as well as direct base-language corollaries on
  `ConditionalLogic.CondFormula` and `ConditionalLogic.IsFrameIncomplete`.

## Main declarations

* `Papers.arxiv_2602_04073.not_qc2Proves_neg_dsRelFormula`,
  `not_qc2EqProves_neg_dsRelFormula`, `not_qc2vProves_neg_dsRelFormula`,
  `not_qc2cProves_neg_dsRelFormula`, `not_qstProves_neg_dsRelFormula`: unprovability of
  $\neg\mathsf{DS}_G$.
* `Papers.arxiv_2602_04073.not_qc2vProves_neg_dsFormula`, `not_qstProves_neg_dsFormula`:
  unprovability of $\neg\mathsf{DS}$ in variable-domain systems.
* `Papers.arxiv_2602_04073.qc2Logic_isSelectionFrameIncomplete`,
  `qc2EqLogic_isSelectionFrameIncomplete`, `qc2vELogic_isSelectionFrameIncomplete`,
  `qc2vEqLogic_isSelectionFrameIncomplete`, `qc2cELogic_isSelectionFrameIncomplete`,
  `qc2cEqLogic_isSelectionFrameIncomplete`, `qstLogic_isSelectionFrameIncomplete`: main
  selection-frame incompleteness theorems.
* `Papers.arxiv_2602_04073.qc2ModalBFLogic_isSelectionFrameIncomplete`,
  `qc2EqModalBFLogic_isSelectionFrameIncomplete`: outer-modal Barcan selection-frame
  incompleteness theorems via $\mathcal{K}$.
* `Papers.arxiv_2602_04073.qc2Logic_condFormula_isFrameIncomplete`,
  `qc2ModalBFLogic_condFormula_isFrameIncomplete`: base-language incompleteness corollaries on
  `ConditionalLogic.CondFormula` and `ConditionalLogic.IsFrameIncomplete`.

## Source correspondence

* `arXiv:2602.04073v1`, `main.tex` lines 871–873 and 1262–1272.
* `arXiv:2602.04073v1`, `main.tex` lines 1287–1312.
* `arXiv:2602.04073v1`, `main.tex` lines 1413–1432.
-/

public section

namespace Papers.arxiv_2602_04073

universe u v

/-! ### Unprovability of $\neg\mathsf{DS}_G$ and $\neg\mathsf{DS}$ -/

/-- Countermodel argument via `quasiModelKRel`: $\mathsf{QC2} \nvdash \neg\mathsf{DS}_G$. -/
theorem not_qc2Proves_neg_dsRelFormula : ¬ QC2Proves (.neg dsRelFormula) := fun h ↦
  let hval := (QuasiSelectionModel.validInModel_def (quasiModelKRel .base) _).mp
    (h.valid_of_isStalnakerian (quasiModelKRel_isStalnakerian .base)
      (quasiModelKRel_isGloballyConstant .base))
  ((QuasiSelectionModel.satisfies_neg (quasiModelKRel .base) .bot
      (fun _ ↦ .inl negOne) dsRelFormula).mp (hval .bot (fun _ ↦ .inl negOne)))
    (quasiModelKRel_satisfies_dsRelFormula .base (fun _ ↦ .inl negOne))

/-- Countermodel argument via `quasiModelKRel`: $\mathsf{QC2_=} \nvdash \neg\mathsf{DS}_G$. -/
theorem not_qc2EqProves_neg_dsRelFormula : ¬ QC2EqProves (.neg dsRelFormula) := fun h ↦
  let hval := (QuasiSelectionModel.validInModel_def (quasiModelKRel .withEq) _).mp
    (h.valid_of_isStalnakerian (quasiModelKRel_isStalnakerian .withEq)
      (quasiModelKRel_isGloballyConstant .withEq))
  ((QuasiSelectionModel.satisfies_neg (quasiModelKRel .withEq) .bot
      (fun _ ↦ .inl negOne) dsRelFormula).mp (hval .bot (fun _ ↦ .inl negOne)))
    (quasiModelKRel_satisfies_dsRelFormula .withEq (fun _ ↦ .inl negOne))

/-- $\mathsf{QC2}_{\Box\mathrm{BF}} \nvdash \neg\mathsf{DS}_G$. -/
theorem not_qc2ModalBFProves_neg_dsRelFormula : ¬ QC2ModalBFProves (.neg dsRelFormula) := fun h ↦
  let hval := (QuasiSelectionModel.validInModel_def (quasiModelKRel .base) _).mp
    (h.valid_of_isStalnakerian (quasiModelKRel_isStalnakerian .base)
      (quasiModelKRel_isGloballyConstant .base))
  ((QuasiSelectionModel.satisfies_neg (quasiModelKRel .base) .bot
      (fun _ ↦ .inl negOne) dsRelFormula).mp (hval .bot (fun _ ↦ .inl negOne)))
    (quasiModelKRel_satisfies_dsRelFormula .base (fun _ ↦ .inl negOne))

/-- $\mathsf{QC2}_{=,\Box\mathrm{BF}} \nvdash \neg\mathsf{DS}_G$. -/
theorem not_qc2EqModalBFProves_neg_dsRelFormula :
    ¬ QC2EqModalBFProves (.neg dsRelFormula) := fun h ↦
  let hval := (QuasiSelectionModel.validInModel_def (quasiModelKRel .withEq) _).mp
    (h.valid_of_isStalnakerian (quasiModelKRel_isStalnakerian .withEq)
      (quasiModelKRel_isGloballyConstant .withEq))
  ((QuasiSelectionModel.satisfies_neg (quasiModelKRel .withEq) .bot
      (fun _ ↦ .inl negOne) dsRelFormula).mp (hval .bot (fun _ ↦ .inl negOne)))
    (quasiModelKRel_satisfies_dsRelFormula .withEq (fun _ ↦ .inl negOne))

/-- Locally constant Stalnakerian quasi-selection countermodel `quasiModelKRel`:
$\mathsf{QC2^c_{E/=}} \nvdash \neg\mathsf{DS}_G$. -/
theorem not_qc2cProves_neg_dsRelFormula (vs : VarDomSig) :
    ¬ QC2cProves vs (.neg dsRelFormula) := fun h ↦
  let hval := (QuasiSelectionModel.validInModel_def (quasiModelKRel vs.toLangSig) _).mp
    (h.valid_of_isStalnakerian (quasiModelKRel_isStalnakerian vs.toLangSig)
      (quasiModelKRel_isLocallyConstant vs.toLangSig))
  ((QuasiSelectionModel.satisfies_neg (quasiModelKRel vs.toLangSig) .bot
      (fun _ ↦ .inl negOne) dsRelFormula).mp (hval .bot (fun _ ↦ .inl negOne)))
    (quasiModelKRel_satisfies_dsRelFormula vs.toLangSig (fun _ ↦ .inl negOne))

/-- $\mathsf{QC2^v_{E/=}} \nvdash \neg\mathsf{DS}_G$. -/
theorem not_qc2vProves_neg_dsRelFormula (vs : VarDomSig) :
    ¬ QC2vProves vs (.neg dsRelFormula) := fun h ↦
  not_qc2cProves_neg_dsRelFormula vs h.toQC2c

/-- $\mathsf{QST} \nvdash \neg\mathsf{DS}_G$. -/
theorem not_qstProves_neg_dsRelFormula : ¬ QSTProves (.neg dsRelFormula) := fun h ↦
  not_qc2vProves_neg_dsRelFormula .withEq h.toQC2vEq

/-- Variable-domain Stalnakerian quasi-selection countermodel `quasiModelKVar`:
$\mathsf{QC2^v_{E/=}} \nvdash \neg\mathsf{DS}$. -/
theorem not_qc2vProves_neg_dsFormula (vs : VarDomSig) :
    ¬ QC2vProves vs (.neg dsFormula) := fun h ↦
  let hval := (QuasiSelectionModel.validInModel_def (quasiModelKVar vs.toLangSig) _).mp
    (h.valid_of_isStalnakerian (quasiModelKVar_isStalnakerian vs.toLangSig))
  ((QuasiSelectionModel.satisfies_neg (quasiModelKVar vs.toLangSig) .bot
      (fun _ ↦ .inl negOne) dsFormula).mp (hval .bot (fun _ ↦ .inl negOne)))
    (quasiModelKVar_satisfies_dsFormula vs.toLangSig (fun _ ↦ .inl negOne))

/-- Variable-domain Stalnakerian quasi-selection countermodel `quasiModelKVar`:
$\mathsf{QST} \nvdash \neg\mathsf{DS}$. -/
theorem not_qstProves_neg_dsFormula : ¬ QSTProves (.neg dsFormula) := fun h ↦
  not_qc2vProves_neg_dsFormula .withEq h.toQC2vEq

/-! ### Selection-Frame Incompleteness Theorems -/

private theorem isSelectionFrameIncomplete_of_refutation {s : LangSig}
    {L : Set (Formula s)} {Cond : ConditionalLogic.SelectionFrame.{u, v} → Prop} {ref : Formula s}
    (hcorr : ∀ F : ConditionalLogic.SelectionFrame.{u, v},
      SelectionFrame.ValidSetOnFrame F L → Cond F)
    (hWS : ∀ F : ConditionalLogic.SelectionFrame.{u, v}, Cond F → F.IsWeaklyStalnakerian)
    (hvalid : ∀ F : ConditionalLogic.SelectionFrame.{u, v},
      F.IsWeaklyStalnakerian → SelectionFrame.ValidOnFrame F ref)
    (hunprov : ref ∉ L) :
    IsSelectionFrameIncomplete.{u, v} L := by
  rw [isSelectionFrameIncomplete_def]
  intro C hEq
  by_cases hall : ∀ F ∈ C, Cond F
  · apply hunprov
    rw [hEq, mem_logicOfClass_iff]
    exact fun F hF ↦ hvalid F (hWS F (hall F hF))
  · push Not at hall
    rcases hall with ⟨F, hFC, hnotCond⟩
    have hnotVal : ¬ SelectionFrame.ValidSetOnFrame F L := fun hval ↦ hnotCond (hcorr F hval)
    rw [SelectionFrame.validSetOnFrame_iff] at hnotVal
    push Not at hnotVal
    rcases hnotVal with ⟨φ, hφL, hφnot⟩
    rw [hEq, mem_logicOfClass_iff] at hφL
    exact hφnot (hφL F hFC)

/-- **Theorem (`\label{thm:QC2-incomp}`, `main.tex` line 1263)**:
$\mathsf{QC2}$ is not the logic of any class of selection frames. -/
theorem qc2Logic_isSelectionFrameIncomplete :
    IsSelectionFrameIncomplete.{u, v} qc2Logic :=
  isSelectionFrameIncomplete_of_refutation
    (Cond := fun F : ConditionalLogic.SelectionFrame.{u, v} ↦
      F.IsWeaklyStalnakerian ∧ F.IsConstantDomain)
    (ref := .neg dsRelFormula)
    (fun F h ↦ (SelectionFrame.validSetOnFrame_qc2_iff F).mp h)
    (fun _ h ↦ h.1)
    (fun _ h ↦ SelectionFrame.validOnFrame_neg_dsRelFormula_of_isWeaklyStalnakerian h)
    (fun h ↦ not_qc2Proves_neg_dsRelFormula (mem_qc2Logic_iff.mp h))

/-- Outer-modal Barcan variant of `\label{thm:QC2-incomp}` proved via $\mathcal{K}$ and
$\neg\mathsf{DS}$: $\mathsf{QC2}_{\Box\mathrm{BF}}$ is not the logic of any class of selection
frames. -/
theorem qc2ModalBFLogic_isSelectionFrameIncomplete :
    IsSelectionFrameIncomplete.{u, v} qc2ModalBFLogic :=
  isSelectionFrameIncomplete_of_refutation
    (Cond := fun F : ConditionalLogic.SelectionFrame.{u, v} ↦
      F.IsWeaklyStalnakerian ∧ F.IsConstantDomain)
    (ref := .neg dsFormula)
    (fun F h ↦ (SelectionFrame.validSetOnFrame_qc2ModalBF_iff F).mp h)
    (fun _ h ↦ h.1)
    (fun _ h ↦ SelectionFrame.validOnFrame_neg_dsFormula_of_isWeaklyStalnakerian h)
    (fun h ↦ not_qc2ModalBFProves_neg_dsFormula (mem_qc2ModalBFLogic_iff.mp h))

/-- **Theorem (`\label{thm:QC2=-incomp}`, `main.tex` line 1288)**:
$\mathsf{QC2_=}$ is not the logic of any class of selection frames. -/
theorem qc2EqLogic_isSelectionFrameIncomplete :
    IsSelectionFrameIncomplete.{u, v} qc2EqLogic :=
  isSelectionFrameIncomplete_of_refutation
    (Cond := fun F : ConditionalLogic.SelectionFrame.{u, v} ↦
      F.IsWeaklyStalnakerian ∧ F.IsConstantDomain)
    (ref := .neg dsRelFormula)
    (fun F h ↦ (SelectionFrame.validSetOnFrame_qc2Eq_iff F).mp h)
    (fun _ h ↦ h.1)
    (fun _ h ↦ SelectionFrame.validOnFrame_neg_dsRelFormula_of_isWeaklyStalnakerian h)
    (fun h ↦ not_qc2EqProves_neg_dsRelFormula (mem_qc2EqLogic_iff.mp h))

/-- Outer-modal Barcan variant of `\label{thm:QC2=-incomp}` proved via $\mathcal{K}$ and
$\neg\mathsf{DS}$: $\mathsf{QC2}_{=,\Box\mathrm{BF}}$ is not the logic of any class of selection
frames. -/
theorem qc2EqModalBFLogic_isSelectionFrameIncomplete :
    IsSelectionFrameIncomplete.{u, v} qc2EqModalBFLogic :=
  isSelectionFrameIncomplete_of_refutation
    (Cond := fun F : ConditionalLogic.SelectionFrame.{u, v} ↦
      F.IsWeaklyStalnakerian ∧ F.IsConstantDomain)
    (ref := .neg dsFormula)
    (fun F h ↦ (SelectionFrame.validSetOnFrame_qc2EqModalBF_iff F).mp h)
    (fun _ h ↦ h.1)
    (fun _ h ↦ SelectionFrame.validOnFrame_neg_dsFormula_of_isWeaklyStalnakerian h)
    (fun h ↦ not_qc2EqModalBFProves_neg_dsFormula (mem_qc2EqModalBFLogic_iff.mp h))

/-- **Theorem (`\label{thm:QC2v-incomp}`, `main.tex` line 1420)**:
$\mathsf{QC2^v_E}$ is not the logic of any class of selection frames. -/
theorem qc2vELogic_isSelectionFrameIncomplete :
    IsSelectionFrameIncomplete.{u, v} qc2vELogic :=
  isSelectionFrameIncomplete_of_refutation
    (Cond := fun F : ConditionalLogic.SelectionFrame.{u, v} ↦ F.IsWeaklyStalnakerian)
    (ref := .neg dsFormula)
    (fun F h ↦ (SelectionFrame.validSetOnFrame_qc2vE_iff F).mp h)
    (fun _ h ↦ h)
    (fun _ h ↦ SelectionFrame.validOnFrame_neg_dsFormula_of_isWeaklyStalnakerian h)
    (fun h ↦ not_qc2vProves_neg_dsFormula .withE (mem_qc2vELogic_iff.mp h))

/-- **Theorem (`\label{thm:QC2v-incomp}`, `main.tex` line 1420)**:
$\mathsf{QC2^v_=}$ is not the logic of any class of selection frames. -/
theorem qc2vEqLogic_isSelectionFrameIncomplete :
    IsSelectionFrameIncomplete.{u, v} qc2vEqLogic :=
  isSelectionFrameIncomplete_of_refutation
    (Cond := fun F : ConditionalLogic.SelectionFrame.{u, v} ↦ F.IsWeaklyStalnakerian)
    (ref := .neg dsFormula)
    (fun F h ↦ (SelectionFrame.validSetOnFrame_qc2vEq_iff F).mp h)
    (fun _ h ↦ h)
    (fun _ h ↦ SelectionFrame.validOnFrame_neg_dsFormula_of_isWeaklyStalnakerian h)
    (fun h ↦ not_qc2vProves_neg_dsFormula .withEq (mem_qc2vEqLogic_iff.mp h))

/-- **Theorem (`\label{thm:QC2v-incomp}`, `main.tex` line 1422)**:
$\mathsf{QC2^c_E}$ is not the logic of any class of selection frames. -/
theorem qc2cELogic_isSelectionFrameIncomplete :
    IsSelectionFrameIncomplete.{u, v} qc2cELogic :=
  isSelectionFrameIncomplete_of_refutation
    (Cond := fun F : ConditionalLogic.SelectionFrame.{u, v} ↦
      F.IsWeaklyStalnakerian ∧ SelectionFrame.IsSelLocallyConstant F)
    (ref := .neg dsRelFormula)
    (fun F h ↦ (SelectionFrame.validSetOnFrame_qc2cE_iff F).mp h)
    (fun _ h ↦ h.1)
    (fun _ h ↦ SelectionFrame.validOnFrame_neg_dsRelFormula_of_isWeaklyStalnakerian h)
    (fun h ↦ not_qc2cProves_neg_dsRelFormula .withE (mem_qc2cELogic_iff.mp h))

/-- **Theorem (`\label{thm:QC2v-incomp}`, `main.tex` line 1422)**:
$\mathsf{QC2^c_=}$ is not the logic of any class of selection frames. -/
theorem qc2cEqLogic_isSelectionFrameIncomplete :
    IsSelectionFrameIncomplete.{u, v} qc2cEqLogic :=
  isSelectionFrameIncomplete_of_refutation
    (Cond := fun F : ConditionalLogic.SelectionFrame.{u, v} ↦
      F.IsWeaklyStalnakerian ∧ SelectionFrame.IsSelLocallyConstant F)
    (ref := .neg dsRelFormula)
    (fun F h ↦ (SelectionFrame.validSetOnFrame_qc2cEq_iff F).mp h)
    (fun _ h ↦ h.1)
    (fun _ h ↦ SelectionFrame.validOnFrame_neg_dsRelFormula_of_isWeaklyStalnakerian h)
    (fun h ↦ not_qc2cProves_neg_dsRelFormula .withEq (mem_qc2cEqLogic_iff.mp h))

/-- **Corollary (`\label{Corollary:QST}`, `main.tex` line 1430)**:
$\mathsf{QST}$ is not the logic of any class of selection frames. -/
theorem qstLogic_isSelectionFrameIncomplete :
    IsSelectionFrameIncomplete.{u, v} qstLogic := by
  rw [qstLogic_eq_qc2vEqLogic]
  exact qc2vEqLogic_isSelectionFrameIncomplete.{u, v}

/-- Base-language incompleteness of $\mathsf{QC2}$ stated directly on the canonical
`PaperLib` carriers `ConditionalLogic.CondFormula` and `ConditionalLogic.IsFrameIncomplete`. -/
theorem qc2Logic_condFormula_isFrameIncomplete :
    ConditionalLogic.IsFrameIncomplete.{u, v} (formulaBaseToCondFormula '' qc2Logic) :=
  isSelectionFrameIncomplete_iff_condFormula.mp qc2Logic_isSelectionFrameIncomplete.{u, v}

/-- Outer-modal Barcan variant of `qc2Logic_condFormula_isFrameIncomplete`. -/
theorem qc2ModalBFLogic_condFormula_isFrameIncomplete :
    ConditionalLogic.IsFrameIncomplete.{u, v} (formulaBaseToCondFormula '' qc2ModalBFLogic) :=
  isSelectionFrameIncomplete_iff_condFormula.mp qc2ModalBFLogic_isSelectionFrameIncomplete.{u, v}

end Papers.arxiv_2602_04073
