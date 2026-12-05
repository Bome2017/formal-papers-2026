module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Petrukhin, "Essence and accident
   modalities meet Belnapian truth values", arXiv:2610.08323 (v1),
   https://arxiv.org/abs/2610.08323v1, DOI: https://doi.org/10.1007/s11225-026-10250-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08323.Semantics

/-!
# Semantic Properties, Reductions, and Non-Definability in $\mathscr{L}_{\circ\bullet}^\neg$

This module formalizes the semantic properties and definability results of Section 2
(`Essense.tex`, L263–356) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Modal dualities (Proposition 1)**: All 10 designation equivalences relating the 24 essence
  and accident modalities $\star_I$ ($I \in \{T, F\}$) and $\star_i$ ($i \in \{t, b, n, f\}$) via
  Boolean negation ${\sim}$, De Morgan negation $\neg$, and Fitting conflation $*$.
- **Negation swap laws (Proposition 2)**: All 6 designation equivalences relating $\star_I A$ to
  $\star_{\sim I} \neg A$ and $\star_i A$ to $\star_{\neg i} \neg A$ and $\star_{\sim i} {\sim} A$.
- **Support and value indicator abbreviations (`atSupport`, `atValue`) and their characterization
  (Definition 2.8, Lemma 1)**: Formulas $A^I$ and $A^i$ and all 8 designation/falsification
  equivalences.
- **Reduction to $\star_T$ (Proposition 3)**: Reduction of $\star_i A$ and $\star_I A$ to
  $\star_T A^i$ and $\star_T A^I$.
- **Non-definability of classical/support operators from $\{b, n\}$-modalities (Hypothesis 1,
  proved unconditionally)**: Semantic invariance on two-valued `{.t, .f}` models between 1-world
  and 2-world Kripke frames, proving unconditionally that neither $\star_j$ ($j \in \{t, f\}$) nor
  $\star_I$ ($I \in \{T, F\}$) is definable from $\{\star_b, \star_n\}$ and propositional
  connectives.

## Main declarations

- `Papers.arxiv_2610_08323.EssenceFormula.tfae_isDesignated_modalI_ess`,
  `tfae_isDesignated_modalI_acc`, `tfae_isDesignated_modalI_nonEss`,
  `tfae_isDesignated_modalI_nonAcc`, `tfae_isDesignated_modalFour_ess`,
  `tfae_isDesignated_modalFour_nonEss`, `isDesignated_modalFour_acc_iff_non_ess`,
  `isDesignated_modalFour_nonAcc_iff_non_nonEss`, `isDesignated_modalFour_acc_iff_neg_ess`,
  `isDesignated_modalFour_nonAcc_iff_neg_nonEss`.
- `Papers.arxiv_2610_08323.EssenceFormula.modalI_neg_dual`,
  `Papers.arxiv_2610_08323.EssenceFormula.modalFour_neg_iff`,
  `Papers.arxiv_2610_08323.EssenceFormula.modalFour_non_iff`.
- `Papers.arxiv_2610_08323.EssenceFormula.atSupport`,
  `Papers.arxiv_2610_08323.EssenceFormula.atValue`, and their 8 support characterization lemmas.
- `Papers.arxiv_2610_08323.EssenceFormula.isDesignated_modalFour_eq_modalI_pos`,
  `Papers.arxiv_2610_08323.EssenceFormula.isDesignated_modalI_eq_modalI_pos`.
- `Papers.arxiv_2610_08323.EssenceFormula.UsesOnlyBN`,
  `Papers.arxiv_2610_08323.EssenceFormula.UsesOnlyBNOfKind`,
  `Papers.arxiv_2610_08323.EssenceFormula.not_definable_modalFour_tf_by_bn`,
  `Papers.arxiv_2610_08323.EssenceFormula.not_definable_modalI_by_bn`,
  `Papers.arxiv_2610_08323.EssenceFormula.hypo_one_not_truth_definable`.

## Source correspondence

- `Essense.tex` (Proposition 1, L263–287):
  10 designation-equivalence rows (`isDesignated_modalI_*`, `isDesignated_modalFour_*`, and `tfae_*`
  theorems).
- `Essense.tex` (Proposition 2, L289–306):
  `modalI_neg_dual`, `modalI_pos_iff_neg_neg`, `modalI_neg_iff_pos_neg`, `modalFour_neg_iff`,
  `modalFour_non_iff`, and explicit `.t`, `.f`, `.b`, `.n` corollaries.
- `Essense.tex` (Definition 2.8 `\label{i}`, L308–313):
  `EssenceFormula.atSupport`, `EssenceFormula.atValue`.
- `Essense.tex` (Lemma 1 `\label{X}`, L316–335):
  `isDesignated_atSupport_iff`, `not_isDesignated_atSupport_iff`, `isFalsified_atSupport_iff`,
  `not_isFalsified_atSupport_iff`, `isDesignated_atValue_iff`, `not_isDesignated_atValue_iff`,
  `isFalsified_atValue_iff`, `not_isFalsified_atValue_iff`.
- `Essense.tex` (Proposition 3, L337–350):
  `isDesignated_modalFour_eq_modalI_pos`, `isDesignated_modalI_eq_modalI_pos`.
- `Essense.tex` (Hypothesis 1, L352–355):
  `UsesOnlyBN`, `UsesOnlyBNOfKind`, `usesOnlyBNOfKind_le_usesOnlyBN`,
  `eval_ulift_unit_eq_ulift_bool_of_usesOnlyBN`, `not_definable_modalFour_tf_by_bn`,
  `not_definable_modalI_by_bn`, `hypo_one_not_truth_definable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08323

universe u w

namespace EssenceFormula

section ModalDualities

variable {P : Type u} {W : Type w} (val : P → W → BelnapFour) (x : W)

private lemma holds_eval_non (I : SupportIndex) (A : EssenceFormula P) (y : W) :
    I.holds ((non A).eval val y) ↔ ¬I.holds (A.eval val y) := by
  rw [eval_non, SupportIndex.holds_boolNeg]

/-! ### Dualities Among the 24 Essence and Accident Modalities -/

/-- Essential support $\circ_I A$ is designated iff ${\sim}\bullet_I A$ is designated. -/
theorem isDesignated_modalI_ess_iff_non_acc (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .ess I A).eval val x).IsDesignated ↔
      ((non (modalI .acc I A)).eval val x).IsDesignated := by
  rw [isDesignated_modalI_ess_iff, isDesignated_non_iff, isDesignated_modalI_acc_iff]
  simp only [not_and, not_exists, not_not]

/-- Essential support $\circ_I A$ is designated iff $\widetilde{\circ}_I ({\sim} A)$ is
designated. -/
theorem isDesignated_modalI_ess_iff_nonEss_non (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .ess I A).eval val x).IsDesignated ↔
      ((modalI .nonEss I (non A)).eval val x).IsDesignated := by
  rw [isDesignated_modalI_ess_iff, isDesignated_modalI_nonEss_iff]
  simp only [holds_eval_non, not_not]

/-- Essential support $\circ_I A$ is designated iff ${\sim}\widetilde{\bullet}_I ({\sim} A)$ is
designated. -/
theorem isDesignated_modalI_ess_iff_non_nonAcc_non (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .ess I A).eval val x).IsDesignated ↔
      ((non (modalI .nonAcc I (non A))).eval val x).IsDesignated := by
  rw [isDesignated_modalI_ess_iff, isDesignated_non_iff, isDesignated_modalI_nonAcc_iff]
  simp only [holds_eval_non, not_not, not_and, not_exists]

/-- Four-way designation equivalence for $\circ_I A$. -/
theorem tfae_isDesignated_modalI_ess (I : SupportIndex) (A : EssenceFormula P) :
    [((modalI .ess I A).eval val x).IsDesignated,
      ((non (modalI .acc I A)).eval val x).IsDesignated,
      ((modalI .nonEss I (non A)).eval val x).IsDesignated,
      ((non (modalI .nonAcc I (non A))).eval val x).IsDesignated].TFAE := by
  tfae_have 1 ↔ 2 := isDesignated_modalI_ess_iff_non_acc val x I A
  tfae_have 1 ↔ 3 := isDesignated_modalI_ess_iff_nonEss_non val x I A
  tfae_have 1 ↔ 4 := isDesignated_modalI_ess_iff_non_nonAcc_non val x I A
  tfae_finish

/-- Accidental support $\bullet_I A$ is designated iff ${\sim}\circ_I A$ is designated. -/
theorem isDesignated_modalI_acc_iff_non_ess (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .acc I A).eval val x).IsDesignated ↔
      ((non (modalI .ess I A)).eval val x).IsDesignated := by
  rw [isDesignated_modalI_acc_iff, isDesignated_non_iff, isDesignated_modalI_ess_iff]
  simp only [Classical.not_imp, not_forall]

/-- Accidental support $\bullet_I A$ is designated iff $\widetilde{\bullet}_I ({\sim} A)$ is
designated. -/
theorem isDesignated_modalI_acc_iff_nonAcc_non (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .acc I A).eval val x).IsDesignated ↔
      ((modalI .nonAcc I (non A)).eval val x).IsDesignated := by
  rw [isDesignated_modalI_acc_iff, isDesignated_modalI_nonAcc_iff]
  simp only [holds_eval_non, not_not]

/-- Accidental support $\bullet_I A$ is designated iff ${\sim}\widetilde{\circ}_I ({\sim} A)$ is
designated. -/
theorem isDesignated_modalI_acc_iff_non_nonEss_non (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .acc I A).eval val x).IsDesignated ↔
      ((non (modalI .nonEss I (non A))).eval val x).IsDesignated := by
  rw [isDesignated_modalI_acc_iff, isDesignated_non_iff, isDesignated_modalI_nonEss_iff]
  simp only [holds_eval_non, not_not, Classical.not_imp, not_forall]

/-- Four-way designation equivalence for $\bullet_I A$. -/
theorem tfae_isDesignated_modalI_acc (I : SupportIndex) (A : EssenceFormula P) :
    [((modalI .acc I A).eval val x).IsDesignated,
      ((non (modalI .ess I A)).eval val x).IsDesignated,
      ((modalI .nonAcc I (non A)).eval val x).IsDesignated,
      ((non (modalI .nonEss I (non A))).eval val x).IsDesignated].TFAE := by
  tfae_have 1 ↔ 2 := isDesignated_modalI_acc_iff_non_ess val x I A
  tfae_have 1 ↔ 3 := isDesignated_modalI_acc_iff_nonAcc_non val x I A
  tfae_have 1 ↔ 4 := isDesignated_modalI_acc_iff_non_nonEss_non val x I A
  tfae_finish

/-- Essential non-support $\widetilde{\circ}_I A$ is designated iff ${\sim}\widetilde{\bullet}_I A$
is designated. -/
theorem isDesignated_modalI_nonEss_iff_non_nonAcc (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .nonEss I A).eval val x).IsDesignated ↔
      ((non (modalI .nonAcc I A)).eval val x).IsDesignated := by
  rw [isDesignated_modalI_nonEss_iff, isDesignated_non_iff, isDesignated_modalI_nonAcc_iff]
  simp only [not_and, not_exists]

/-- Essential non-support $\widetilde{\circ}_I A$ is designated iff $\circ_I ({\sim} A)$ is
designated. -/
theorem isDesignated_modalI_nonEss_iff_ess_non (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .nonEss I A).eval val x).IsDesignated ↔
      ((modalI .ess I (non A)).eval val x).IsDesignated := by
  rw [isDesignated_modalI_nonEss_iff, isDesignated_modalI_ess_iff]
  simp only [holds_eval_non]

/-- Essential non-support $\widetilde{\circ}_I A$ is designated iff ${\sim}\bullet_I ({\sim} A)$
is designated. -/
theorem isDesignated_modalI_nonEss_iff_non_acc_non (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .nonEss I A).eval val x).IsDesignated ↔
      ((non (modalI .acc I (non A))).eval val x).IsDesignated := by
  rw [isDesignated_modalI_nonEss_iff, isDesignated_non_iff, isDesignated_modalI_acc_iff]
  simp only [holds_eval_non, not_and, not_exists, not_not]

/-- Four-way designation equivalence for $\widetilde{\circ}_I A$. -/
theorem tfae_isDesignated_modalI_nonEss (I : SupportIndex) (A : EssenceFormula P) :
    [((modalI .nonEss I A).eval val x).IsDesignated,
      ((non (modalI .nonAcc I A)).eval val x).IsDesignated,
      ((modalI .ess I (non A)).eval val x).IsDesignated,
      ((non (modalI .acc I (non A))).eval val x).IsDesignated].TFAE := by
  tfae_have 1 ↔ 2 := isDesignated_modalI_nonEss_iff_non_nonAcc val x I A
  tfae_have 1 ↔ 3 := isDesignated_modalI_nonEss_iff_ess_non val x I A
  tfae_have 1 ↔ 4 := isDesignated_modalI_nonEss_iff_non_acc_non val x I A
  tfae_finish

/-- Accidental non-support $\widetilde{\bullet}_I A$ is designated iff
${\sim}\widetilde{\circ}_I A$ is designated. -/
theorem isDesignated_modalI_nonAcc_iff_non_nonEss (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .nonAcc I A).eval val x).IsDesignated ↔
      ((non (modalI .nonEss I A)).eval val x).IsDesignated := by
  rw [isDesignated_modalI_nonAcc_iff, isDesignated_non_iff, isDesignated_modalI_nonEss_iff]
  simp only [Classical.not_imp, not_forall, not_not]

/-- Accidental non-support $\widetilde{\bullet}_I A$ is designated iff $\bullet_I ({\sim} A)$ is
designated. -/
theorem isDesignated_modalI_nonAcc_iff_acc_non (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .nonAcc I A).eval val x).IsDesignated ↔
      ((modalI .acc I (non A)).eval val x).IsDesignated := by
  rw [isDesignated_modalI_nonAcc_iff, isDesignated_modalI_acc_iff]
  simp only [holds_eval_non, not_not]

/-- Accidental non-support $\widetilde{\bullet}_I A$ is designated iff ${\sim}\circ_I ({\sim} A)$
is designated. -/
theorem isDesignated_modalI_nonAcc_iff_non_ess_non (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .nonAcc I A).eval val x).IsDesignated ↔
      ((non (modalI .ess I (non A))).eval val x).IsDesignated := by
  rw [isDesignated_modalI_nonAcc_iff, isDesignated_non_iff, isDesignated_modalI_ess_iff]
  simp only [holds_eval_non, Classical.not_imp, not_forall, not_not]

/-- Four-way designation equivalence for $\widetilde{\bullet}_I A$. -/
theorem tfae_isDesignated_modalI_nonAcc (I : SupportIndex) (A : EssenceFormula P) :
    [((modalI .nonAcc I A).eval val x).IsDesignated,
      ((non (modalI .nonEss I A)).eval val x).IsDesignated,
      ((modalI .acc I (non A)).eval val x).IsDesignated,
      ((non (modalI .ess I (non A))).eval val x).IsDesignated].TFAE := by
  tfae_have 1 ↔ 2 := isDesignated_modalI_nonAcc_iff_non_nonEss val x I A
  tfae_have 1 ↔ 3 := isDesignated_modalI_nonAcc_iff_acc_non val x I A
  tfae_have 1 ↔ 4 := isDesignated_modalI_nonAcc_iff_non_ess_non val x I A
  tfae_finish

/-- Essential value modality $\circ_i A$ is designated iff ${\sim}\bullet_i A$ is designated. -/
theorem isDesignated_modalFour_ess_iff_non_acc (i : BelnapFour) (A : EssenceFormula P) :
    ((modalFour .ess i A).eval val x).IsDesignated ↔
      ((non (modalFour .acc i A)).eval val x).IsDesignated := by
  rw [isDesignated_modalFour_ess_iff, isDesignated_non_iff, isDesignated_modalFour_acc_iff]
  simp only [not_and, not_exists, not_not]

/-- Essential value modality $\circ_i A$ is designated iff $\neg\bullet_{*i} A$ is
designated. -/
theorem isDesignated_modalFour_ess_iff_neg_acc_confl (i : BelnapFour) (A : EssenceFormula P) :
    ((modalFour .ess i A).eval val x).IsDesignated ↔
      ((neg (modalFour .acc i.confl A)).eval val x).IsDesignated := by
  rw [isDesignated_modalFour_ess_iff, isDesignated_neg_iff, isFalsified_modalFour_acc_iff,
    BelnapFour.confl_confl]

/-- Three-way designation equivalence for $\circ_i A$. -/
theorem tfae_isDesignated_modalFour_ess (i : BelnapFour) (A : EssenceFormula P) :
    [((modalFour .ess i A).eval val x).IsDesignated,
      ((non (modalFour .acc i A)).eval val x).IsDesignated,
      ((neg (modalFour .acc i.confl A)).eval val x).IsDesignated].TFAE := by
  tfae_have 1 ↔ 2 := isDesignated_modalFour_ess_iff_non_acc val x i A
  tfae_have 1 ↔ 3 := isDesignated_modalFour_ess_iff_neg_acc_confl val x i A
  tfae_finish

/-- Essential non-value modality $\widetilde{\circ}_i A$ is designated iff
${\sim}\widetilde{\bullet}_i A$ is designated. -/
theorem isDesignated_modalFour_nonEss_iff_non_nonAcc (i : BelnapFour) (A : EssenceFormula P) :
    ((modalFour .nonEss i A).eval val x).IsDesignated ↔
      ((non (modalFour .nonAcc i A)).eval val x).IsDesignated := by
  rw [isDesignated_modalFour_nonEss_iff, isDesignated_non_iff, isDesignated_modalFour_nonAcc_iff]
  simp only [not_and, not_exists]

/-- Essential non-value modality $\widetilde{\circ}_i A$ is designated iff
$\neg\widetilde{\bullet}_{*i} A$ is designated. -/
theorem isDesignated_modalFour_nonEss_iff_neg_nonAcc_confl (i : BelnapFour)
    (A : EssenceFormula P) :
    ((modalFour .nonEss i A).eval val x).IsDesignated ↔
      ((neg (modalFour .nonAcc i.confl A)).eval val x).IsDesignated := by
  rw [isDesignated_modalFour_nonEss_iff, isDesignated_neg_iff, isFalsified_modalFour_nonAcc_iff,
    BelnapFour.confl_confl]

/-- Three-way designation equivalence for $\widetilde{\circ}_i A$. -/
theorem tfae_isDesignated_modalFour_nonEss (i : BelnapFour) (A : EssenceFormula P) :
    [((modalFour .nonEss i A).eval val x).IsDesignated,
      ((non (modalFour .nonAcc i A)).eval val x).IsDesignated,
      ((neg (modalFour .nonAcc i.confl A)).eval val x).IsDesignated].TFAE := by
  tfae_have 1 ↔ 2 := isDesignated_modalFour_nonEss_iff_non_nonAcc val x i A
  tfae_have 1 ↔ 3 := isDesignated_modalFour_nonEss_iff_neg_nonAcc_confl val x i A
  tfae_finish

/-- Accidental value modality $\bullet_i A$ is designated iff ${\sim}\circ_i A$ is designated. -/
theorem isDesignated_modalFour_acc_iff_non_ess (i : BelnapFour) (A : EssenceFormula P) :
    ((modalFour .acc i A).eval val x).IsDesignated ↔
      ((non (modalFour .ess i A)).eval val x).IsDesignated := by
  rw [isDesignated_modalFour_acc_iff, isDesignated_non_iff, isDesignated_modalFour_ess_iff]
  simp only [Classical.not_imp, not_forall]

/-- Accidental non-value modality $\widetilde{\bullet}_i A$ is designated iff
${\sim}\widetilde{\circ}_i A$ is designated. -/
theorem isDesignated_modalFour_nonAcc_iff_non_nonEss (i : BelnapFour) (A : EssenceFormula P) :
    ((modalFour .nonAcc i A).eval val x).IsDesignated ↔
      ((non (modalFour .nonEss i A)).eval val x).IsDesignated := by
  rw [isDesignated_modalFour_nonAcc_iff, isDesignated_non_iff, isDesignated_modalFour_nonEss_iff]
  simp only [Classical.not_imp, not_forall, not_not]

/-- For classical truth values $j \in \{t, f\}$, $\bullet_j A$ is designated iff $\neg\circ_j A$ is
designated. -/
theorem isDesignated_modalFour_acc_iff_neg_ess {j : BelnapFour} (hj : j = .t ∨ j = .f)
    (A : EssenceFormula P) :
    ((modalFour .acc j A).eval val x).IsDesignated ↔
      ((neg (modalFour .ess j A)).eval val x).IsDesignated := by
  rw [isDesignated_modalFour_acc_iff, isDesignated_neg_iff, isFalsified_modalFour_ess_iff]
  rcases hj with rfl | rfl <;> simp only [BelnapFour.confl_t, BelnapFour.confl_f]

/-- For classical truth values $j \in \{t, f\}$, $\widetilde{\bullet}_j A$ is designated iff
$\neg\widetilde{\circ}_j A$ is designated. -/
theorem isDesignated_modalFour_nonAcc_iff_neg_nonEss {j : BelnapFour} (hj : j = .t ∨ j = .f)
    (A : EssenceFormula P) :
    ((modalFour .nonAcc j A).eval val x).IsDesignated ↔
      ((neg (modalFour .nonEss j A)).eval val x).IsDesignated := by
  rw [isDesignated_modalFour_nonAcc_iff, isDesignated_neg_iff, isFalsified_modalFour_nonEss_iff]
  rcases hj with rfl | rfl <;> simp only [BelnapFour.confl_t, BelnapFour.confl_f]

end ModalDualities

section NegationSwapLaws

variable {P : Type u} {W : Type w} (val : P → W → BelnapFour) (x : W)

private lemma holds_dual_eval_neg (I : SupportIndex) (A : EssenceFormula P) (y : W) :
    I.dual.holds ((neg A).eval val y) ↔ I.holds (A.eval val y) := by
  rw [eval_neg, SupportIndex.holds_neg_b4, SupportIndex.dual_dual]

private lemma eval_neg_eq_neg_iff (i : BelnapFour) (A : EssenceFormula P) (y : W) :
    (neg A).eval val y = i.neg ↔ A.eval val y = i := by
  rw [eval_neg]
  constructor
  · intro h
    have h' := congrArg BelnapFour.neg h
    simpa [BelnapFour.neg_neg] using h'
  · intro h; rw [h]

private lemma eval_non_eq_boolNeg_iff (i : BelnapFour) (A : EssenceFormula P) (y : W) :
    (non A).eval val y = i.boolNeg ↔ A.eval val y = i := by
  rw [eval_non]
  constructor
  · intro h
    have h' := congrArg BelnapFour.boolNeg h
    simpa [BelnapFour.boolNeg_boolNeg] using h'
  · intro h; rw [h]

/-! ### Negation Swap Laws Across Support and Value Indices -/

/-- General De Morgan duality for support modalities: $\star_I A$ is designated iff
$\star_{\sim I} \neg A$ is designated. -/
theorem modalI_neg_dual (k : ModalKind) (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI k I A).eval val x).IsDesignated ↔
      ((modalI k I.dual A.neg).eval val x).IsDesignated := by
  cases k
  · rw [isDesignated_modalI_ess_iff, isDesignated_modalI_ess_iff]
    simp only [holds_dual_eval_neg]
  · rw [isDesignated_modalI_acc_iff, isDesignated_modalI_acc_iff]
    simp only [holds_dual_eval_neg]
  · rw [isDesignated_modalI_nonEss_iff, isDesignated_modalI_nonEss_iff]
    simp only [holds_dual_eval_neg]
  · rw [isDesignated_modalI_nonAcc_iff, isDesignated_modalI_nonAcc_iff]
    simp only [holds_dual_eval_neg]

/-- Positive support modality $\star_T A$ is designated iff $\star_F \neg A$ is designated. -/
theorem modalI_pos_iff_neg_neg (k : ModalKind) (A : EssenceFormula P) :
    ((modalI k .pos A).eval val x).IsDesignated ↔
      ((modalI k .neg A.neg).eval val x).IsDesignated :=
  modalI_neg_dual val x k .pos A

/-- Negative support modality $\star_F A$ is designated iff $\star_T \neg A$ is designated. -/
theorem modalI_neg_iff_pos_neg (k : ModalKind) (A : EssenceFormula P) :
    ((modalI k .neg A).eval val x).IsDesignated ↔
      ((modalI k .pos A.neg).eval val x).IsDesignated :=
  modalI_neg_dual val x k .neg A

/-- General De Morgan negation swap for value modalities: $\star_i A$ is designated iff
$\star_{\neg i} \neg A$ is designated. -/
theorem modalFour_neg_iff (k : ModalKind) (i : BelnapFour) (A : EssenceFormula P) :
    ((modalFour k i A).eval val x).IsDesignated ↔
      ((modalFour k i.neg A.neg).eval val x).IsDesignated := by
  cases k
  · rw [isDesignated_modalFour_ess_iff, isDesignated_modalFour_ess_iff]
    simp only [eval_neg_eq_neg_iff]
  · rw [isDesignated_modalFour_acc_iff, isDesignated_modalFour_acc_iff]
    simp only [ne_eq, eval_neg_eq_neg_iff]
  · rw [isDesignated_modalFour_nonEss_iff, isDesignated_modalFour_nonEss_iff]
    simp only [ne_eq, eval_neg_eq_neg_iff]
  · rw [isDesignated_modalFour_nonAcc_iff, isDesignated_modalFour_nonAcc_iff]
    simp only [ne_eq, eval_neg_eq_neg_iff]

/-- General Boolean negation swap for value modalities: $\star_i A$ is designated iff
$\star_{\sim i} {\sim} A$ is designated. -/
theorem modalFour_non_iff (k : ModalKind) (i : BelnapFour) (A : EssenceFormula P) :
    ((modalFour k i A).eval val x).IsDesignated ↔
      ((modalFour k i.boolNeg A.non).eval val x).IsDesignated := by
  cases k
  · rw [isDesignated_modalFour_ess_iff, isDesignated_modalFour_ess_iff]
    simp only [eval_non_eq_boolNeg_iff]
  · rw [isDesignated_modalFour_acc_iff, isDesignated_modalFour_acc_iff]
    simp only [ne_eq, eval_non_eq_boolNeg_iff]
  · rw [isDesignated_modalFour_nonEss_iff, isDesignated_modalFour_nonEss_iff]
    simp only [ne_eq, eval_non_eq_boolNeg_iff]
  · rw [isDesignated_modalFour_nonAcc_iff, isDesignated_modalFour_nonAcc_iff]
    simp only [ne_eq, eval_non_eq_boolNeg_iff]

/-- $\star_t A$ is designated iff $\star_f \neg A$ is designated. -/
theorem modalFour_t_iff_f_neg (k : ModalKind) (A : EssenceFormula P) :
    ((modalFour k .t A).eval val x).IsDesignated ↔
      ((modalFour k .f A.neg).eval val x).IsDesignated :=
  modalFour_neg_iff val x k .t A

/-- $\star_t A$ is designated iff $\star_f {\sim} A$ is designated. -/
theorem modalFour_t_iff_f_non (k : ModalKind) (A : EssenceFormula P) :
    ((modalFour k .t A).eval val x).IsDesignated ↔
      ((modalFour k .f A.non).eval val x).IsDesignated :=
  modalFour_non_iff val x k .t A

/-- Three-way equivalence for $\star_t A$, $\star_f \neg A$, and $\star_f {\sim} A$. -/
theorem tfae_isDesignated_modalFour_t (k : ModalKind) (A : EssenceFormula P) :
    [((modalFour k .t A).eval val x).IsDesignated,
      ((modalFour k .f A.neg).eval val x).IsDesignated,
      ((modalFour k .f A.non).eval val x).IsDesignated].TFAE := by
  tfae_have 1 ↔ 2 := modalFour_t_iff_f_neg val x k A
  tfae_have 1 ↔ 3 := modalFour_t_iff_f_non val x k A
  tfae_finish

/-- $\star_f A$ is designated iff $\star_t \neg A$ is designated. -/
theorem modalFour_f_iff_t_neg (k : ModalKind) (A : EssenceFormula P) :
    ((modalFour k .f A).eval val x).IsDesignated ↔
      ((modalFour k .t A.neg).eval val x).IsDesignated :=
  modalFour_neg_iff val x k .f A

/-- $\star_f A$ is designated iff $\star_t {\sim} A$ is designated. -/
theorem modalFour_f_iff_t_non (k : ModalKind) (A : EssenceFormula P) :
    ((modalFour k .f A).eval val x).IsDesignated ↔
      ((modalFour k .t A.non).eval val x).IsDesignated :=
  modalFour_non_iff val x k .f A

/-- Three-way equivalence for $\star_f A$, $\star_t \neg A$, and $\star_t {\sim} A$. -/
theorem tfae_isDesignated_modalFour_f (k : ModalKind) (A : EssenceFormula P) :
    [((modalFour k .f A).eval val x).IsDesignated,
      ((modalFour k .t A.neg).eval val x).IsDesignated,
      ((modalFour k .t A.non).eval val x).IsDesignated].TFAE := by
  tfae_have 1 ↔ 2 := modalFour_f_iff_t_neg val x k A
  tfae_have 1 ↔ 3 := modalFour_f_iff_t_non val x k A
  tfae_finish

/-- $\star_b A$ is designated iff $\star_b \neg A$ is designated. -/
theorem modalFour_b_iff_b_neg (k : ModalKind) (A : EssenceFormula P) :
    ((modalFour k .b A).eval val x).IsDesignated ↔
      ((modalFour k .b A.neg).eval val x).IsDesignated :=
  modalFour_neg_iff val x k .b A

/-- $\star_b A$ is designated iff $\star_n {\sim} A$ is designated. -/
theorem modalFour_b_iff_n_non (k : ModalKind) (A : EssenceFormula P) :
    ((modalFour k .b A).eval val x).IsDesignated ↔
      ((modalFour k .n A.non).eval val x).IsDesignated :=
  modalFour_non_iff val x k .b A

/-- Three-way equivalence for $\star_b A$, $\star_b \neg A$, and $\star_n {\sim} A$. -/
theorem tfae_isDesignated_modalFour_b (k : ModalKind) (A : EssenceFormula P) :
    [((modalFour k .b A).eval val x).IsDesignated,
      ((modalFour k .b A.neg).eval val x).IsDesignated,
      ((modalFour k .n A.non).eval val x).IsDesignated].TFAE := by
  tfae_have 1 ↔ 2 := modalFour_b_iff_b_neg val x k A
  tfae_have 1 ↔ 3 := modalFour_b_iff_n_non val x k A
  tfae_finish

/-- $\star_n A$ is designated iff $\star_n \neg A$ is designated. -/
theorem modalFour_n_iff_n_neg (k : ModalKind) (A : EssenceFormula P) :
    ((modalFour k .n A).eval val x).IsDesignated ↔
      ((modalFour k .n A.neg).eval val x).IsDesignated :=
  modalFour_neg_iff val x k .n A

/-- $\star_n A$ is designated iff $\star_b {\sim} A$ is designated. -/
theorem modalFour_n_iff_b_non (k : ModalKind) (A : EssenceFormula P) :
    ((modalFour k .n A).eval val x).IsDesignated ↔
      ((modalFour k .b A.non).eval val x).IsDesignated :=
  modalFour_non_iff val x k .n A

/-- Three-way equivalence for $\star_n A$, $\star_n \neg A$, and $\star_b {\sim} A$. -/
theorem tfae_isDesignated_modalFour_n (k : ModalKind) (A : EssenceFormula P) :
    [((modalFour k .n A).eval val x).IsDesignated,
      ((modalFour k .n A.neg).eval val x).IsDesignated,
      ((modalFour k .b A.non).eval val x).IsDesignated].TFAE := by
  tfae_have 1 ↔ 2 := modalFour_n_iff_n_neg val x k A
  tfae_have 1 ↔ 3 := modalFour_n_iff_b_non val x k A
  tfae_finish

end NegationSwapLaws

/-! ### Support and Value Indicator Abbreviations and Characterization -/

section Indicators

variable {P : Type u}

/-- Support-component formula abbreviation $A^I$ for $I \in \{T, F\}$: $A^T = A$ and
$A^F = \neg A$. -/
def atSupport (I : SupportIndex) (A : EssenceFormula P) : EssenceFormula P :=
  match I with
  | .pos => A
  | .neg => .neg A

/-- Definitional unfolding of `EssenceFormula.atSupport`. -/
theorem atSupport_def (I : SupportIndex) (A : EssenceFormula P) :
    A.atSupport I = match I with | .pos => A | .neg => .neg A := by
  cases I <;> rfl

/-- Evaluating `A.atSupport .pos` returns `A`. -/
@[simp, grind =] theorem atSupport_pos (A : EssenceFormula P) :
    A.atSupport .pos = A := by rfl

/-- Evaluating `A.atSupport .neg` returns `.neg A`. -/
@[simp, grind =] theorem atSupport_neg (A : EssenceFormula P) :
    A.atSupport .neg = .neg A := by rfl

/-- Truth-value indicator formula abbreviation $A^i$ for $i \in \{t, b, n, f\}$ expressing that
$A$ evaluates exactly to $i$. -/
def atValue (i : BelnapFour) (A : EssenceFormula P) : EssenceFormula P :=
  match i with
  | .t => .and A (.non (.neg A))
  | .b => .and A (.neg A)
  | .n => .and (.non A) (.non (.neg A))
  | .f => .and (.non A) (.neg A)

/-- Definitional unfolding of `EssenceFormula.atValue`. -/
theorem atValue_def (i : BelnapFour) (A : EssenceFormula P) :
    A.atValue i = match i with
      | .t => .and A (.non (.neg A))
      | .b => .and A (.neg A)
      | .n => .and (.non A) (.non (.neg A))
      | .f => .and (.non A) (.neg A) := by
  cases i <;> rfl

/-- Simplification of `A.atValue .t` to $A \wedge {\sim}\neg A$. -/
@[simp, grind =] theorem atValue_t (A : EssenceFormula P) :
    A.atValue .t = .and A (.non (.neg A)) := by rfl

/-- Simplification of `A.atValue .b` to $A \wedge \neg A$. -/
@[simp, grind =] theorem atValue_b (A : EssenceFormula P) :
    A.atValue .b = .and A (.neg A) := by rfl

/-- Simplification of `A.atValue .n` to ${\sim} A \wedge {\sim}\neg A$. -/
@[simp, grind =] theorem atValue_n (A : EssenceFormula P) :
    A.atValue .n = .and (.non A) (.non (.neg A)) := by rfl

/-- Simplification of `A.atValue .f` to ${\sim} A \wedge \neg A$. -/
@[simp, grind =] theorem atValue_f (A : EssenceFormula P) :
    A.atValue .f = .and (.non A) (.neg A) := by rfl

section IndicatorEval

variable {W : Type w} (val : P → W → BelnapFour) (x : W)

/-- $A^I$ is designated at `x` iff support component `I` holds of `A` at `x`. -/
@[grind =]
theorem isDesignated_atSupport_iff (I : SupportIndex) (A : EssenceFormula P) :
    ((A.atSupport I).eval val x).IsDesignated ↔ I.holds (A.eval val x) := by
  cases I
  · simp [SupportIndex.holds_pos]
  · simp [SupportIndex.holds_neg]

/-- $A^I$ is not designated at `x` iff support component `I` fails of `A` at `x`. -/
theorem not_isDesignated_atSupport_iff (I : SupportIndex) (A : EssenceFormula P) :
    ¬((A.atSupport I).eval val x).IsDesignated ↔ ¬I.holds (A.eval val x) :=
  not_congr (isDesignated_atSupport_iff val x I A)

/-- $A^I$ is falsified at `x` iff support component `I` holds of $\neg A$ at `x`. -/
@[grind =]
theorem isFalsified_atSupport_iff (I : SupportIndex) (A : EssenceFormula P) :
    ((A.atSupport I).eval val x).IsFalsified ↔ I.holds ((neg A).eval val x) := by
  cases I
  · rw [atSupport_pos, eval_neg, SupportIndex.holds_pos, BelnapFour.isDesignated_neg_iff]
  · rw [atSupport_neg, SupportIndex.holds_neg]

/-- $A^I$ is falsified at `x` iff the dual support component `I.dual` holds of `A` at `x`. -/
theorem isFalsified_atSupport_iff_dual (I : SupportIndex) (A : EssenceFormula P) :
    ((A.atSupport I).eval val x).IsFalsified ↔ I.dual.holds (A.eval val x) := by
  rw [isFalsified_atSupport_iff, eval_neg, SupportIndex.holds_neg_b4]

/-- $A^I$ is not falsified at `x` iff support component `I` fails of $\neg A$ at `x`. -/
theorem not_isFalsified_atSupport_iff (I : SupportIndex) (A : EssenceFormula P) :
    ¬((A.atSupport I).eval val x).IsFalsified ↔ ¬I.holds ((neg A).eval val x) :=
  not_congr (isFalsified_atSupport_iff val x I A)

/-- $A^I$ is not falsified at `x` iff `I.dual` fails of `A` at `x`. -/
theorem not_isFalsified_atSupport_iff_dual (I : SupportIndex) (A : EssenceFormula P) :
    ¬((A.atSupport I).eval val x).IsFalsified ↔ ¬I.dual.holds (A.eval val x) :=
  not_congr (isFalsified_atSupport_iff_dual val x I A)

/-- $A^i$ is designated at `x` iff `A` evaluates to `i` at `x`. -/
@[grind =]
theorem isDesignated_atValue_iff (i : BelnapFour) (A : EssenceFormula P) :
    ((A.atValue i).eval val x).IsDesignated ↔ A.eval val x = i := by
  cases i <;>
    simp only [atValue_f, atValue_n, atValue_b, atValue_t, isDesignated_and_iff,
      isDesignated_non_iff, isDesignated_neg_iff] <;>
    cases h : A.eval val x <;> decide

/-- $A^i$ is not designated at `x` iff `A` does not evaluate to `i` at `x`. -/
theorem not_isDesignated_atValue_iff (i : BelnapFour) (A : EssenceFormula P) :
    ¬((A.atValue i).eval val x).IsDesignated ↔ A.eval val x ≠ i :=
  not_congr (isDesignated_atValue_iff val x i A)

/-- $A^i$ is falsified at `x` iff `A` does not evaluate to the conflation $i^*$ at `x`. -/
@[grind =]
theorem isFalsified_atValue_iff (i : BelnapFour) (A : EssenceFormula P) :
    ((A.atValue i).eval val x).IsFalsified ↔ A.eval val x ≠ i.confl := by
  cases i <;>
    simp only [atValue_f, atValue_n, atValue_b, atValue_t, isFalsified_and_iff,
      isFalsified_non_iff, isFalsified_neg_iff, BelnapFour.confl_f, BelnapFour.confl_n,
      BelnapFour.confl_b, BelnapFour.confl_t] <;>
    cases h : A.eval val x <;> decide

/-- $A^i$ is not falsified at `x` iff `A` evaluates to the conflation $i^*$ at `x`. -/
theorem not_isFalsified_atValue_iff (i : BelnapFour) (A : EssenceFormula P) :
    ¬((A.atValue i).eval val x).IsFalsified ↔ A.eval val x = i.confl := by
  rw [isFalsified_atValue_iff, not_not]

end IndicatorEval

end Indicators

/-! ### Reduction of All 24 Essence/Accident Modalities to $\star_T$ -/

section ReductionToPos

variable {P : Type u} {W : Type w} (val : P → W → BelnapFour) (x : W)

/-- Every value modality $\star_i A$ reduces in designation to $\star_T A^i$. -/
theorem isDesignated_modalFour_eq_modalI_pos (k : ModalKind) (i : BelnapFour)
    (A : EssenceFormula P) :
    ((modalFour k i A).eval val x).IsDesignated ↔
      ((modalI k .pos (A.atValue i)).eval val x).IsDesignated := by
  cases k
  · rw [isDesignated_modalFour_ess_iff, isDesignated_modalI_ess_iff]
    simp only [SupportIndex.holds_pos, isDesignated_atValue_iff]
  · rw [isDesignated_modalFour_acc_iff, isDesignated_modalI_acc_iff]
    simp only [SupportIndex.holds_pos, isDesignated_atValue_iff]
  · rw [isDesignated_modalFour_nonEss_iff, isDesignated_modalI_nonEss_iff]
    simp only [SupportIndex.holds_pos, isDesignated_atValue_iff]
  · rw [isDesignated_modalFour_nonAcc_iff, isDesignated_modalI_nonAcc_iff]
    simp only [SupportIndex.holds_pos, isDesignated_atValue_iff]

/-- Every support modality $\star_I A$ reduces in designation to $\star_T A^I$. -/
theorem isDesignated_modalI_eq_modalI_pos (k : ModalKind) (I : SupportIndex)
    (A : EssenceFormula P) :
    ((modalI k I A).eval val x).IsDesignated ↔
      ((modalI k .pos (A.atSupport I)).eval val x).IsDesignated := by
  cases k
  · rw [isDesignated_modalI_ess_iff, isDesignated_modalI_ess_iff]
    simp only [SupportIndex.holds_pos, isDesignated_atSupport_iff]
  · rw [isDesignated_modalI_acc_iff, isDesignated_modalI_acc_iff]
    simp only [SupportIndex.holds_pos, isDesignated_atSupport_iff]
  · rw [isDesignated_modalI_nonEss_iff, isDesignated_modalI_nonEss_iff]
    simp only [SupportIndex.holds_pos, isDesignated_atSupport_iff]
  · rw [isDesignated_modalI_nonAcc_iff, isDesignated_modalI_nonAcc_iff]
    simp only [SupportIndex.holds_pos, isDesignated_atSupport_iff]

end ReductionToPos

/-! ### Non-Definability of Classical and Support Modalities from $\{b, n\}$-Modalities -/

section NonDefinability

variable {P : Type u}

/-- Syntactic fragment of $\mathscr{L}_{\circ\bullet}^\neg$ generated from propositional connectives
and the `{b, n}` value modalities $\star_b, \star_n$ (for arbitrary $\star$). -/
def UsesOnlyBN : EssenceFormula P → Prop
  | .var _ => True
  | .neg A => A.UsesOnlyBN
  | .non A => A.UsesOnlyBN
  | .and A B => A.UsesOnlyBN ∧ B.UsesOnlyBN
  | .or A B => A.UsesOnlyBN ∧ B.UsesOnlyBN
  | .imp A B => A.UsesOnlyBN ∧ B.UsesOnlyBN
  | .modalI _ _ _ => False
  | .modalFour _ i A => (i = .b ∨ i = .n) ∧ A.UsesOnlyBN

@[simp, grind =] theorem usesOnlyBN_var (p : P) : (var p).UsesOnlyBN ↔ True := Iff.rfl
@[simp, grind =] theorem usesOnlyBN_neg (A : EssenceFormula P) :
    (neg A).UsesOnlyBN ↔ A.UsesOnlyBN := Iff.rfl
@[simp, grind =] theorem usesOnlyBN_non (A : EssenceFormula P) :
    (non A).UsesOnlyBN ↔ A.UsesOnlyBN := Iff.rfl
@[simp, grind =] theorem usesOnlyBN_and (A B : EssenceFormula P) :
    (and A B).UsesOnlyBN ↔ A.UsesOnlyBN ∧ B.UsesOnlyBN := Iff.rfl
@[simp, grind =] theorem usesOnlyBN_or (A B : EssenceFormula P) :
    (or A B).UsesOnlyBN ↔ A.UsesOnlyBN ∧ B.UsesOnlyBN := Iff.rfl
@[simp, grind =] theorem usesOnlyBN_imp (A B : EssenceFormula P) :
    (imp A B).UsesOnlyBN ↔ A.UsesOnlyBN ∧ B.UsesOnlyBN := Iff.rfl
@[simp, grind =] theorem usesOnlyBN_modalI (k : ModalKind) (I : SupportIndex)
    (A : EssenceFormula P) : (modalI k I A).UsesOnlyBN ↔ False := Iff.rfl
@[simp, grind =] theorem usesOnlyBN_modalFour (k : ModalKind) (i : BelnapFour)
    (A : EssenceFormula P) :
    (modalFour k i A).UsesOnlyBN ↔ (i = .b ∨ i = .n) ∧ A.UsesOnlyBN := Iff.rfl

/-- Strict single-kind fragment generated from propositional connectives and $\star_b, \star_n$
for a fixed qualitative mode `k : ModalKind`. -/
def UsesOnlyBNOfKind (k : ModalKind) : EssenceFormula P → Prop
  | .var _ => True
  | .neg A => A.UsesOnlyBNOfKind k
  | .non A => A.UsesOnlyBNOfKind k
  | .and A B => A.UsesOnlyBNOfKind k ∧ B.UsesOnlyBNOfKind k
  | .or A B => A.UsesOnlyBNOfKind k ∧ B.UsesOnlyBNOfKind k
  | .imp A B => A.UsesOnlyBNOfKind k ∧ B.UsesOnlyBNOfKind k
  | .modalI _ _ _ => False
  | .modalFour k' i A => k' = k ∧ (i = .b ∨ i = .n) ∧ A.UsesOnlyBNOfKind k

@[simp, grind =] theorem usesOnlyBNOfKind_var (k : ModalKind) (p : P) :
    (var p).UsesOnlyBNOfKind k ↔ True := Iff.rfl
@[simp, grind =] theorem usesOnlyBNOfKind_neg (k : ModalKind) (A : EssenceFormula P) :
    (neg A).UsesOnlyBNOfKind k ↔ A.UsesOnlyBNOfKind k := Iff.rfl
@[simp, grind =] theorem usesOnlyBNOfKind_non (k : ModalKind) (A : EssenceFormula P) :
    (non A).UsesOnlyBNOfKind k ↔ A.UsesOnlyBNOfKind k := Iff.rfl
@[simp, grind =] theorem usesOnlyBNOfKind_and (k : ModalKind) (A B : EssenceFormula P) :
    (and A B).UsesOnlyBNOfKind k ↔ A.UsesOnlyBNOfKind k ∧ B.UsesOnlyBNOfKind k := Iff.rfl
@[simp, grind =] theorem usesOnlyBNOfKind_or (k : ModalKind) (A B : EssenceFormula P) :
    (or A B).UsesOnlyBNOfKind k ↔ A.UsesOnlyBNOfKind k ∧ B.UsesOnlyBNOfKind k := Iff.rfl
@[simp, grind =] theorem usesOnlyBNOfKind_imp (k : ModalKind) (A B : EssenceFormula P) :
    (imp A B).UsesOnlyBNOfKind k ↔ A.UsesOnlyBNOfKind k ∧ B.UsesOnlyBNOfKind k := Iff.rfl
@[simp, grind =] theorem usesOnlyBNOfKind_modalI (k k' : ModalKind) (I : SupportIndex)
    (A : EssenceFormula P) : (modalI k' I A).UsesOnlyBNOfKind k ↔ False := Iff.rfl
@[simp, grind =] theorem usesOnlyBNOfKind_modalFour (k k' : ModalKind) (i : BelnapFour)
    (A : EssenceFormula P) :
    (modalFour k' i A).UsesOnlyBNOfKind k ↔
      k' = k ∧ (i = .b ∨ i = .n) ∧ A.UsesOnlyBNOfKind k := Iff.rfl

/-- Every formula in the fixed-kind fragment `UsesOnlyBNOfKind k` lies in `UsesOnlyBN`. -/
theorem usesOnlyBNOfKind_le_usesOnlyBN (k : ModalKind) (A : EssenceFormula P) :
    A.UsesOnlyBNOfKind k → A.UsesOnlyBN := by
  induction A with
  | var _ => intro _; trivial
  | neg _ ih => intro h; exact ih h
  | non _ ih => intro h; exact ih h
  | and _ _ ihA ihB =>
    rintro ⟨hA, hB⟩; exact ⟨ihA hA, ihB hB⟩
  | or _ _ ihA ihB =>
    rintro ⟨hA, hB⟩; exact ⟨ihA hA, ihB hB⟩
  | imp _ _ ihA ihB =>
    rintro ⟨hA, hB⟩; exact ⟨ihA hA, ihB hB⟩
  | modalI _ _ _ => simp
  | modalFour _ _ _ ih =>
    rintro ⟨_, hi, hA⟩; exact ⟨hi, ih hA⟩

/-- On any model where `A` stays inside `{.t, .f}` across all worlds, the `{b, n}`-modalities
`modalFour k i A` collapse to classical constants (`t` for `ess`/`nonEss`, `f` for
`acc`/`nonAcc`). -/
theorem eval_modalFour_bn_of_mem_tf {W : Type w} {val : P → W → BelnapFour}
    {A : EssenceFormula P} (hA : ∀ y : W, A.eval val y = .t ∨ A.eval val y = .f)
    (k : ModalKind) {i : BelnapFour} (hi : i = .b ∨ i = .n) (w : W) :
    (modalFour k i A).eval val w =
      match k with | .ess => .t | .nonEss => .t | .acc => .f | .nonAcc => .f := by
  have hne : ∀ y : W, A.eval val y ≠ i := by
    intro y hy
    rcases hA y with h | h <;> rcases hi with rfl | rfl <;> rw [h] at hy <;> cases hy
  have hne_confl : ∀ y : W, A.eval val y ≠ i.confl := by
    intro y hy
    rcases hA y with h | h <;> rcases hi with rfl | rfl <;>
      simp only [BelnapFour.confl_b, BelnapFour.confl_n] at hy <;>
      rw [h] at hy <;> cases hy
  have ht1 : BelnapFour.IsDesignated .t := BelnapFour.isDesignated_t
  have ht2 : ¬BelnapFour.IsFalsified .t := BelnapFour.not_isFalsified_t
  have hf1 : ¬BelnapFour.IsDesignated .f := by decide
  have hf2 : BelnapFour.IsFalsified .f := BelnapFour.isFalsified_f
  rw [BelnapFour.eq_iff_designated_falsified]
  cases k
  · dsimp only
    rw [isDesignated_modalFour_ess_iff, isFalsified_modalFour_ess_iff]
    exact ⟨⟨fun _ ↦ ht1, fun _ h ↦ absurd h (hne w)⟩,
      ⟨fun ⟨h, _⟩ ↦ absurd h (hne w), fun h ↦ absurd h ht2⟩⟩
  · dsimp only
    rw [isDesignated_modalFour_acc_iff, isFalsified_modalFour_acc_iff]
    exact ⟨⟨fun ⟨h, _⟩ ↦ absurd h (hne w), fun h ↦ absurd h hf1⟩,
      ⟨fun _ ↦ hf2, fun _ h ↦ absurd h (hne_confl w)⟩⟩
  · dsimp only
    rw [isDesignated_modalFour_nonEss_iff, isFalsified_modalFour_nonEss_iff]
    exact ⟨⟨fun _ ↦ ht1, fun _ _ ↦ hne⟩,
      ⟨fun ⟨_, y, hy⟩ ↦ absurd hy (hne_confl y), fun h ↦ absurd h ht2⟩⟩
  · dsimp only
    rw [isDesignated_modalFour_nonAcc_iff, isFalsified_modalFour_nonAcc_iff]
    exact ⟨⟨fun ⟨_, y, hy⟩ ↦ absurd hy (hne y), fun h ↦ absurd h hf1⟩,
      ⟨fun _ ↦ hf2, fun _ _ ↦ hne_confl⟩⟩

/-- On any `{.t, .f}`-valued model, every formula in `UsesOnlyBN` evaluates to `.t` or `.f` at
every world. -/
theorem eval_mem_tf_of_usesOnlyBN {W : Type w} {val : P → W → BelnapFour}
    (hval : ∀ p : P, ∀ y : W, val p y = .t ∨ val p y = .f)
    {D : EssenceFormula P} (hD : D.UsesOnlyBN) (w : W) :
    D.eval val w = .t ∨ D.eval val w = .f := by
  induction D generalizing w with
  | var p => rw [eval_var]; exact hval p w
  | neg A ih =>
    rw [eval_neg]
    rcases ih hD w with h | h <;> simp [h]
  | non A ih =>
    rw [eval_non]
    rcases ih hD w with h | h <;> simp [h]
  | and A B ihA ihB =>
    rw [eval_and]
    rcases hD with ⟨hA, hB⟩
    rcases ihA hA w with h1 | h1 <;> rcases ihB hB w with h2 | h2 <;>
      simp [h1, h2]
  | or A B ihA ihB =>
    rw [eval_or]
    rcases hD with ⟨hA, hB⟩
    rcases ihA hA w with h1 | h1 <;> rcases ihB hB w with h2 | h2 <;>
      simp [h1, h2]
  | imp A B ihA ihB =>
    rw [eval_imp]
    rcases hD with ⟨hA, hB⟩
    rcases ihA hA w with h1 | h1 <;> rcases ihB hB w with h2 | h2 <;>
      simp [h1, h2]
  | modalI _ _ _ => simp at hD
  | modalFour k i A ih =>
    rcases hD with ⟨hi, hA⟩
    rw [eval_modalFour_bn_of_mem_tf (fun y ↦ ih hA y) k hi w]
    cases k <;> simp

/-- General invariance of `UsesOnlyBN` formulas between any two `{.t, .f}`-valued models that
agree on atomic valuations at the pointed worlds. -/
theorem eval_eq_of_usesOnlyBN_of_mem_tf {W₁ : Type u} {W₂ : Type w}
    {val₁ : P → W₁ → BelnapFour} {val₂ : P → W₂ → BelnapFour}
    (hval₁ : ∀ p : P, ∀ y : W₁, val₁ p y = .t ∨ val₁ p y = .f)
    (hval₂ : ∀ p : P, ∀ y : W₂, val₂ p y = .t ∨ val₂ p y = .f)
    {w₁ : W₁} {w₂ : W₂} (hagree : ∀ p : P, val₁ p w₁ = val₂ p w₂)
    {D : EssenceFormula P} (hD : D.UsesOnlyBN) :
    D.eval val₁ w₁ = D.eval val₂ w₂ := by
  induction D with
  | var p => rw [eval_var, eval_var]; exact hagree p
  | neg A ih =>
    rw [eval_neg, eval_neg, ih hD]
  | non A ih =>
    rw [eval_non, eval_non, ih hD]
  | and A B ihA ihB =>
    rcases hD with ⟨hA, hB⟩
    rw [eval_and, eval_and, ihA hA, ihB hB]
  | or A B ihA ihB =>
    rcases hD with ⟨hA, hB⟩
    rw [eval_or, eval_or, ihA hA, ihB hB]
  | imp A B ihA ihB =>
    rcases hD with ⟨hA, hB⟩
    rw [eval_imp, eval_imp, ihA hA, ihB hB]
  | modalI _ _ _ => simp at hD
  | modalFour k i A _ =>
    rcases hD with ⟨hi, hA⟩
    rw [eval_modalFour_bn_of_mem_tf (fun y ↦ eval_mem_tf_of_usesOnlyBN hval₁ hA y) k hi w₁,
      eval_modalFour_bn_of_mem_tf (fun y ↦ eval_mem_tf_of_usesOnlyBN hval₂ hA y) k hi w₂]

/-- Semantic invariance between the 1-world `{.t, .f}` model on `ULift.{u} Unit` and the 2-world
`{.t, .f}` model on `ULift.{u} Bool` for every formula in `UsesOnlyBN`. -/
theorem eval_ulift_unit_eq_ulift_bool_of_usesOnlyBN {v₀ v₁ : BelnapFour}
    (hv₀ : v₀ = .t ∨ v₀ = .f) (hv₁ : v₁ = .t ∨ v₁ = .f)
    {D : EssenceFormula P} (hD : D.UsesOnlyBN) :
    let val₁ : P → ULift.{u, 0} Unit → BelnapFour := fun _ _ ↦ v₀
    let val₂ : P → ULift.{u, 0} Bool → BelnapFour := fun _ b ↦ if b.down then v₀ else v₁
    (D.eval val₁ ⟨()⟩ = .t ∨ D.eval val₁ ⟨()⟩ = .f) ∧
      (D.eval val₂ ⟨true⟩ = .t ∨ D.eval val₂ ⟨true⟩ = .f) ∧
      D.eval val₁ ⟨()⟩ = D.eval val₂ ⟨true⟩ := by
  intro val₁ val₂
  have hval₁ : ∀ p : P, ∀ y : ULift.{u, 0} Unit, val₁ p y = .t ∨ val₁ p y = .f :=
    fun _ _ ↦ hv₀
  have hval₂ : ∀ p : P, ∀ y : ULift.{u, 0} Bool, val₂ p y = .t ∨ val₂ p y = .f := by
    intro _ ⟨b⟩
    cases b <;> simp [val₂, hv₀, hv₁]
  refine ⟨eval_mem_tf_of_usesOnlyBN hval₁ hD ⟨()⟩,
    eval_mem_tf_of_usesOnlyBN hval₂ hD ⟨true⟩,
    eval_eq_of_usesOnlyBN_of_mem_tf hval₁ hval₂ (fun _ ↦ rfl) hD⟩

private lemma boolNeg_mem_tf {j : BelnapFour} (hj : j = .t ∨ j = .f) :
    j.boolNeg = .t ∨ j.boolNeg = .f := by
  rcases hj with rfl | rfl <;> simp

private lemma boolNeg_ne_self_of_mem_tf {j : BelnapFour} (hj : j = .t ∨ j = .f) :
    j.boolNeg ≠ j := by
  rcases hj with rfl | rfl <;> decide

/-- No classical-value modality $\star_j$ ($j \in \{t, f\}$) is definable in designation by a
formula in `UsesOnlyBN`. -/
theorem not_definable_modalFour_tf_by_bn (p : P) (k : ModalKind) {j : BelnapFour}
    (hj : j = .t ∨ j = .f) (D : EssenceFormula P) (hD : D.UsesOnlyBN) :
    ¬ ∀ (W : Type u) [Nonempty W] (val : P → W → BelnapFour) (w : W),
      ((modalFour k j (.var p)).eval val w).IsDesignated ↔ (D.eval val w).IsDesignated := by
  intro hdef
  have hj' : j.boolNeg = .t ∨ j.boolNeg = .f := boolNeg_mem_tf hj
  have hne : j.boolNeg ≠ j := boolNeg_ne_self_of_mem_tf hj
  cases k with
  | ess =>
    let val₁ : P → ULift.{u, 0} Unit → BelnapFour := fun _ _ ↦ j
    let val₂ : P → ULift.{u, 0} Bool → BelnapFour := fun _ b ↦ if b.down then j else j.boolNeg
    have hinv := (eval_ulift_unit_eq_ulift_bool_of_usesOnlyBN hj hj' hD).2.2
    have h1 : (D.eval val₁ ⟨()⟩).IsDesignated := (hdef (ULift.{u, 0} Unit) val₁ ⟨()⟩).mp
      ((isDesignated_modalFour_ess_iff val₁ ⟨()⟩ j (.var p)).mpr (fun _ _ ↦ by rw [eval_var]))
    rw [hinv] at h1
    have h2 : ((modalFour .ess j (.var p)).eval val₂ ⟨true⟩).IsDesignated :=
      (hdef (ULift.{u, 0} Bool) val₂ ⟨true⟩).mpr h1
    rw [isDesignated_modalFour_ess_iff] at h2
    have hfalse := h2 (by rw [eval_var]; rfl) ⟨false⟩
    rw [eval_var] at hfalse
    exact hne hfalse
  | acc =>
    let val₁ : P → ULift.{u, 0} Unit → BelnapFour := fun _ _ ↦ j
    let val₂ : P → ULift.{u, 0} Bool → BelnapFour := fun _ b ↦ if b.down then j else j.boolNeg
    have hinv := (eval_ulift_unit_eq_ulift_bool_of_usesOnlyBN hj hj' hD).2.2
    have h2 : ((modalFour .acc j (.var p)).eval val₂ ⟨true⟩).IsDesignated :=
      (isDesignated_modalFour_acc_iff val₂ ⟨true⟩ j (.var p)).mpr
        ⟨by rw [eval_var]; rfl, ⟨false⟩, by rw [eval_var]; exact hne⟩
    have hD2 : (D.eval val₂ ⟨true⟩).IsDesignated := (hdef (ULift.{u, 0} Bool) val₂ ⟨true⟩).mp h2
    rw [← hinv] at hD2
    have h1 : ((modalFour .acc j (.var p)).eval val₁ ⟨()⟩).IsDesignated :=
      (hdef (ULift.{u, 0} Unit) val₁ ⟨()⟩).mpr hD2
    rw [isDesignated_modalFour_acc_iff] at h1
    obtain ⟨_, ⟨_⟩, hy⟩ := h1
    rw [eval_var] at hy
    exact hy rfl
  | nonEss =>
    let val₁ : P → ULift.{u, 0} Unit → BelnapFour := fun _ _ ↦ j.boolNeg
    let val₂ : P → ULift.{u, 0} Bool → BelnapFour := fun _ b ↦ if b.down then j.boolNeg else j
    have hinv := (eval_ulift_unit_eq_ulift_bool_of_usesOnlyBN hj' hj hD).2.2
    have h1 : (D.eval val₁ ⟨()⟩).IsDesignated := (hdef (ULift.{u, 0} Unit) val₁ ⟨()⟩).mp
      ((isDesignated_modalFour_nonEss_iff val₁ ⟨()⟩ j (.var p)).mpr
        (fun _ _ ↦ by rw [eval_var]; exact hne))
    rw [hinv] at h1
    have h2 : ((modalFour .nonEss j (.var p)).eval val₂ ⟨true⟩).IsDesignated :=
      (hdef (ULift.{u, 0} Bool) val₂ ⟨true⟩).mpr h1
    rw [isDesignated_modalFour_nonEss_iff] at h2
    have hfalse := h2 (by rw [eval_var]; exact hne) ⟨false⟩
    rw [eval_var] at hfalse
    exact hfalse rfl
  | nonAcc =>
    let val₁ : P → ULift.{u, 0} Unit → BelnapFour := fun _ _ ↦ j.boolNeg
    let val₂ : P → ULift.{u, 0} Bool → BelnapFour := fun _ b ↦ if b.down then j.boolNeg else j
    have hinv := (eval_ulift_unit_eq_ulift_bool_of_usesOnlyBN hj' hj hD).2.2
    have h2 : ((modalFour .nonAcc j (.var p)).eval val₂ ⟨true⟩).IsDesignated :=
      (isDesignated_modalFour_nonAcc_iff val₂ ⟨true⟩ j (.var p)).mpr
        ⟨by rw [eval_var]; exact hne, ⟨false⟩, by rw [eval_var]; rfl⟩
    have hD2 : (D.eval val₂ ⟨true⟩).IsDesignated := (hdef (ULift.{u, 0} Bool) val₂ ⟨true⟩).mp h2
    rw [← hinv] at hD2
    have h1 : ((modalFour .nonAcc j (.var p)).eval val₁ ⟨()⟩).IsDesignated :=
      (hdef (ULift.{u, 0} Unit) val₁ ⟨()⟩).mpr hD2
    rw [isDesignated_modalFour_nonAcc_iff] at h1
    obtain ⟨_, ⟨_⟩, hy⟩ := h1
    rw [eval_var] at hy
    exact hne hy

private def holdWitness : SupportIndex → BelnapFour
  | .pos => .t
  | .neg => .f

private lemma holdWitness_mem_tf (I : SupportIndex) :
    holdWitness I = .t ∨ holdWitness I = .f := by
  cases I <;> simp [holdWitness]

private lemma holds_holdWitness (I : SupportIndex) : I.holds (holdWitness I) := by
  cases I <;> decide

private lemma not_holds_boolNeg_holdWitness (I : SupportIndex) :
    ¬I.holds (holdWitness I).boolNeg := by
  cases I <;> decide

/-- No support-component modality $\star_I$ ($I \in \{T, F\}$) is definable in designation by a
formula in `UsesOnlyBN`. -/
theorem not_definable_modalI_by_bn (p : P) (k : ModalKind) (I : SupportIndex)
    (D : EssenceFormula P) (hD : D.UsesOnlyBN) :
    ¬ ∀ (W : Type u) [Nonempty W] (val : P → W → BelnapFour) (w : W),
      ((modalI k I (.var p)).eval val w).IsDesignated ↔ (D.eval val w).IsDesignated := by
  intro hdef
  have hv := holdWitness_mem_tf I
  have hv' := boolNeg_mem_tf hv
  have hholds := holds_holdWitness I
  have hnholds := not_holds_boolNeg_holdWitness I
  cases k with
  | ess =>
    let val₁ : P → ULift.{u, 0} Unit → BelnapFour := fun _ _ ↦ holdWitness I
    let val₂ : P → ULift.{u, 0} Bool → BelnapFour :=
      fun _ b ↦ if b.down then holdWitness I else (holdWitness I).boolNeg
    have hinv := (eval_ulift_unit_eq_ulift_bool_of_usesOnlyBN hv hv' hD).2.2
    have h1 : (D.eval val₁ ⟨()⟩).IsDesignated := (hdef (ULift.{u, 0} Unit) val₁ ⟨()⟩).mp
      ((isDesignated_modalI_ess_iff val₁ ⟨()⟩ I (.var p)).mpr
        (fun _ _ ↦ by rw [eval_var]; exact hholds))
    rw [hinv] at h1
    have h2 : ((modalI .ess I (.var p)).eval val₂ ⟨true⟩).IsDesignated :=
      (hdef (ULift.{u, 0} Bool) val₂ ⟨true⟩).mpr h1
    rw [isDesignated_modalI_ess_iff] at h2
    have hfalse := h2 (by rw [eval_var]; exact hholds) ⟨false⟩
    rw [eval_var] at hfalse
    exact hnholds hfalse
  | acc =>
    let val₁ : P → ULift.{u, 0} Unit → BelnapFour := fun _ _ ↦ holdWitness I
    let val₂ : P → ULift.{u, 0} Bool → BelnapFour :=
      fun _ b ↦ if b.down then holdWitness I else (holdWitness I).boolNeg
    have hinv := (eval_ulift_unit_eq_ulift_bool_of_usesOnlyBN hv hv' hD).2.2
    have h2 : ((modalI .acc I (.var p)).eval val₂ ⟨true⟩).IsDesignated :=
      (isDesignated_modalI_acc_iff val₂ ⟨true⟩ I (.var p)).mpr
        ⟨by rw [eval_var]; exact hholds, ⟨false⟩, by rw [eval_var]; exact hnholds⟩
    have hD2 : (D.eval val₂ ⟨true⟩).IsDesignated := (hdef (ULift.{u, 0} Bool) val₂ ⟨true⟩).mp h2
    rw [← hinv] at hD2
    have h1 : ((modalI .acc I (.var p)).eval val₁ ⟨()⟩).IsDesignated :=
      (hdef (ULift.{u, 0} Unit) val₁ ⟨()⟩).mpr hD2
    rw [isDesignated_modalI_acc_iff] at h1
    obtain ⟨_, ⟨_⟩, hy⟩ := h1
    rw [eval_var] at hy
    exact hy hholds
  | nonEss =>
    let val₁ : P → ULift.{u, 0} Unit → BelnapFour := fun _ _ ↦ (holdWitness I).boolNeg
    let val₂ : P → ULift.{u, 0} Bool → BelnapFour :=
      fun _ b ↦ if b.down then (holdWitness I).boolNeg else holdWitness I
    have hinv := (eval_ulift_unit_eq_ulift_bool_of_usesOnlyBN hv' hv hD).2.2
    have h1 : (D.eval val₁ ⟨()⟩).IsDesignated := (hdef (ULift.{u, 0} Unit) val₁ ⟨()⟩).mp
      ((isDesignated_modalI_nonEss_iff val₁ ⟨()⟩ I (.var p)).mpr
        (fun _ _ ↦ by rw [eval_var]; exact hnholds))
    rw [hinv] at h1
    have h2 : ((modalI .nonEss I (.var p)).eval val₂ ⟨true⟩).IsDesignated :=
      (hdef (ULift.{u, 0} Bool) val₂ ⟨true⟩).mpr h1
    rw [isDesignated_modalI_nonEss_iff] at h2
    have hfalse := h2 (by rw [eval_var]; exact hnholds) ⟨false⟩
    rw [eval_var] at hfalse
    exact hfalse hholds
  | nonAcc =>
    let val₁ : P → ULift.{u, 0} Unit → BelnapFour := fun _ _ ↦ (holdWitness I).boolNeg
    let val₂ : P → ULift.{u, 0} Bool → BelnapFour :=
      fun _ b ↦ if b.down then (holdWitness I).boolNeg else holdWitness I
    have hinv := (eval_ulift_unit_eq_ulift_bool_of_usesOnlyBN hv' hv hD).2.2
    have h2 : ((modalI .nonAcc I (.var p)).eval val₂ ⟨true⟩).IsDesignated :=
      (isDesignated_modalI_nonAcc_iff val₂ ⟨true⟩ I (.var p)).mpr
        ⟨by rw [eval_var]; exact hnholds, ⟨false⟩, by rw [eval_var]; exact hholds⟩
    have hD2 : (D.eval val₂ ⟨true⟩).IsDesignated := (hdef (ULift.{u, 0} Bool) val₂ ⟨true⟩).mp h2
    rw [← hinv] at hD2
    have h1 : ((modalI .nonAcc I (.var p)).eval val₁ ⟨()⟩).IsDesignated :=
      (hdef (ULift.{u, 0} Unit) val₁ ⟨()⟩).mpr hD2
    rw [isDesignated_modalI_nonAcc_iff] at h1
    obtain ⟨_, ⟨_⟩, hy⟩ := h1
    rw [eval_var] at hy
    exact hnholds hy

/-- Fixed-kind specialization: no classical-value modality $\star_j$ ($j \in \{t, f\}$) is
definable in designation from $\star_b$ and $\star_n$ of the same mode `k`. -/
theorem not_definable_modalFour_tf_by_bn_ofKind (p : P) (k : ModalKind) {j : BelnapFour}
    (hj : j = .t ∨ j = .f) (D : EssenceFormula P) (hD : D.UsesOnlyBNOfKind k) :
    ¬ ∀ (W : Type u) [Nonempty W] (val : P → W → BelnapFour) (w : W),
      ((modalFour k j (.var p)).eval val w).IsDesignated ↔ (D.eval val w).IsDesignated :=
  not_definable_modalFour_tf_by_bn p k hj D (usesOnlyBNOfKind_le_usesOnlyBN k D hD)

/-- Fixed-kind specialization: no support modality $\star_I$ ($I \in \{T, F\}$) is definable in
designation from $\star_b$ and $\star_n$ of mode `k`. -/
theorem not_definable_modalI_by_bn_ofKind (p : P) (k : ModalKind) (I : SupportIndex)
    (D : EssenceFormula P) (hD : D.UsesOnlyBNOfKind k) :
    ¬ ∀ (W : Type u) [Nonempty W] (val : P → W → BelnapFour) (w : W),
      ((modalI k I (.var p)).eval val w).IsDesignated ↔ (D.eval val w).IsDesignated :=
  not_definable_modalI_by_bn p k I D (usesOnlyBNOfKind_le_usesOnlyBN k D hD)

/-- No classical-value modality $\star_j$ ($j \in \{t, f\}$) agrees pointwise in four-valued
evaluation with any formula in `UsesOnlyBN`. -/
theorem not_eval_eq_modalFour_tf_by_bn (p : P) (k : ModalKind) {j : BelnapFour}
    (hj : j = .t ∨ j = .f) (D : EssenceFormula P) (hD : D.UsesOnlyBN) :
    ¬ ∀ (W : Type u) [Nonempty W] (val : P → W → BelnapFour) (w : W),
      (modalFour k j (.var p)).eval val w = D.eval val w := by
  intro heq
  apply not_definable_modalFour_tf_by_bn p k hj D hD
  intro W _ val w
  rw [heq W val w]

/-- No support modality $\star_I$ ($I \in \{T, F\}$) agrees pointwise in four-valued evaluation
with any formula in `UsesOnlyBN`. -/
theorem not_eval_eq_modalI_by_bn (p : P) (k : ModalKind) (I : SupportIndex)
    (D : EssenceFormula P) (hD : D.UsesOnlyBN) :
    ¬ ∀ (W : Type u) [Nonempty W] (val : P → W → BelnapFour) (w : W),
      (modalI k I (.var p)).eval val w = D.eval val w := by
  intro heq
  apply not_definable_modalI_by_bn p k I D hD
  intro W _ val w
  rw [heq W val w]

/-- Unconditional truth-value non-definability of all classical and support modalities $\star_J$
($J \in \{t, f, T, F\}$) in terms of $\{\star_b, \star_n\}$ and propositional connectives. -/
theorem hypo_one_not_truth_definable (p : P) (k : ModalKind) :
    (∀ {j : BelnapFour}, j = .t ∨ j = .f →
      ∀ D : EssenceFormula P, D.UsesOnlyBN →
        ¬ ∀ (W : Type u) [Nonempty W] (val : P → W → BelnapFour) (w : W),
          (modalFour k j (.var p)).eval val w = D.eval val w) ∧
    (∀ (I : SupportIndex) (D : EssenceFormula P), D.UsesOnlyBN →
      ¬ ∀ (W : Type u) [Nonempty W] (val : P → W → BelnapFour) (w : W),
        (modalI k I (.var p)).eval val w = D.eval val w) :=
  ⟨fun hj D hD ↦ not_eval_eq_modalFour_tf_by_bn p k hj D hD,
   fun I D hD ↦ not_eval_eq_modalI_by_bn p k I D hD⟩

/-- Non-vacuity witness for `UsesOnlyBNOfKind`: $\circ_b p$ lies in `UsesOnlyBNOfKind .ess` and
`UsesOnlyBN`, while $\circ_t p$ does not. -/
theorem usesOnlyBN_witness (p : P) :
    (modalFour .ess .b (.var p)).UsesOnlyBNOfKind .ess ∧
      (modalFour .ess .b (.var p)).UsesOnlyBN ∧
      ¬(modalFour .ess .t (.var p)).UsesOnlyBN := by
  refine ⟨⟨rfl, Or.inl rfl, trivial⟩, ⟨Or.inl rfl, trivial⟩, ?_⟩
  simp

end NonDefinability

end EssenceFormula

end Papers.arxiv_2610_08323
