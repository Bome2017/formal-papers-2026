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

public import Papers.arxiv_2610_08323.EmbeddingBoxDia
public import Papers.arxiv_2610_08323.EssenceCompleteness

/-!
# Syntactic and Semantic Embedding of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$

This module formalizes the syntactic and semantic embeddings of the four-valued essence and
accident logic $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ into
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ from Section 4 of Yaroslav Petrukhin's paper
"Essence and accident modalities meet Belnapian truth values" (`arXiv:2610.08323v1`), together
with cut admissibility, soundness and completeness via embedding, universe invariance, and
computable decidability under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Translation `g` (`fdeAtSupport`, `fdeAtValue`, `gModal`, `g`, `gSeq`, `gHyper`)**:
  Definition 4.2 mapping $\mathscr{L}_{\circ\bullet}^\neg$-formulas into
  $\mathscr{L}_{\Box\Diamond}^\neg$-formulas over the same atom type `P`.
- **Semantic embedding (`eval_g_eq`, `Sem4to4L1`, `Sem4to4L2`, `Sem4to4`)**: Lemmas 6–7 and
  Theorem 7 showing exact truth-value preservation `(g A).eval val x = A.eval val x` and
  equivalence of hypersequent and formula validity.
- **Weak and strong syntactic embeddings (`WSynt4to4`, `Synt4to4`)**: Lemma 5 and Theorem 5
  establishing provability equivalence between $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ and
  $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ (both with and without cut), simulating all 25
  propositional/structural rules, 32 Group-1 rules, and 64 Group-2 rules directly.
- **Cut admissibility via embedding (`CutAdm2`)**: Theorem 6 (`cutAdm2_via_embedding`) deduced
  from `synt4to4` and `FdeBoxDiaProves.cut_admissible`, matching
  `FdeEssenceProves.cut_admissible`.
- **Soundness, completeness, universe invariance, and decidability (`FDES5EASoundCompl`,
  `Decidability`)**: Theorems 8–9, including `fdeEssence_sound_and_complete_via_embedding`,
  `fdeEssence_valid_iff_forall_univ`, `decideFdeEssenceHyper`, `decideFdeEssenceFormula`, and
  `[DecidableEq P]` `Decidable` instances.

## Main declarations

- `Papers.arxiv_2610_08323.fdeAtSupport`, `fdeAtValue`, `gModal`, `g`, `gSeq`, `gHyper`:
  Petrukhin's embedding translation `g`.
- `Papers.arxiv_2610_08323.eval_g_eq`, `sem4to4_l1`, `sem4to4_l2`, `sem4to4_hyper`, `sem4to4`:
  semantic embedding.
- `Papers.arxiv_2610_08323.wsynt4to4_left`, `wsynt4to4_right`, `synt4to4`,
  `synt4to4_withCut`, `synt4to4_cutFree`, `cutAdm2_via_embedding`: syntactic embedding and cut
  admissibility.
- `Papers.arxiv_2610_08323.fdeEssence_proves_iff_valid_via_embedding`,
  `fdeEssence_sound_and_complete_via_embedding`, `fdeEssence_valid_iff_forall_univ`,
  `fdeEssence_formula_valid_iff_forall_univ`, `decideFdeEssenceHyper`,
  `decideFdeEssenceFormula`, and `Decidable` instances.

## Source correspondence

- `Essense.tex` (Def 4.2 `\label{g}`, L897–913):
  `fdeAtSupport`, `fdeAtValue`, `gModal`, `g`, `g_atSupport`, `g_atValue`, `g_modalI_*`,
  `g_modalFour_*`, `gSeq`, `gHyper`.
- `Essense.tex` (Lemma 5 `\label{WSynt4to4}`, L915–1238):
  `wsynt4to4_left`, `wsynt4to4_right`.
- `Essense.tex` (Theorem 5 `\label{Synt4to4}`, L1241–1252):
  `synt4to4`, `synt4to4_withCut`, `synt4to4_cutFree`.
- `Essense.tex` (Theorem 6 `Cut admissibility`, L1253–1258):
  `cutAdm2_via_embedding`.
- `Essense.tex` (Theorem 7 `\label{Sem4to4}`,
  Lemmas 6–7 `\label{Sem4to4L1}`/`\label{Sem4to4L2}`, L1259–1339):
  `eval_g_eq`, `sem4to4_l1`, `sem4to4_l2`, `sem4to4_hyper`, `sem4to4`.
- `Essense.tex` (Theorem 8 `\label{FDES5EASoundCompl}` &
  Theorem 9 `Decidability`, L1340–1351): `fdeEssence_proves_iff_valid_via_embedding`,
  `fdeEssence_sound_and_complete_via_embedding`, `fdeEssence_valid_iff_forall_univ`,
  `fdeEssence_formula_valid_iff_forall_univ`, `decideFdeEssenceHyper`,
  `decideFdeEssenceFormula`, and `Decidable` instances.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08323

universe u w

/-! ### Translation `g` from $\mathscr{L}_{\circ\bullet}^\neg$ into
$\mathscr{L}_{\Box\Diamond}^\neg$ -/

section Translation

variable {P : Type u}

/-- Support-component formula abbreviation in $\mathscr{L}_{\Box\Diamond}^\neg$ corresponding
to `A.atSupport I`. -/
def fdeAtSupport (I : SupportIndex) (X : FdeModalFormula P) : FdeModalFormula P :=
  match I with
  | .pos => X
  | .neg => .neg X

/-- Definitional equation for `fdeAtSupport`. -/
theorem fdeAtSupport_def (I : SupportIndex) (X : FdeModalFormula P) :
    fdeAtSupport I X = match I with | .pos => X | .neg => .neg X := by
  cases I <;> rfl

/-- `fdeAtSupport .pos X` returns `X`. -/
@[simp, grind =] theorem fdeAtSupport_pos (X : FdeModalFormula P) :
    fdeAtSupport .pos X = X := by rfl

/-- `fdeAtSupport .neg X` returns `.neg X`. -/
@[simp, grind =] theorem fdeAtSupport_neg (X : FdeModalFormula P) :
    fdeAtSupport .neg X = .neg X := by rfl

/-- Truth-value indicator formula abbreviation in $\mathscr{L}_{\Box\Diamond}^\neg$
corresponding to `A.atValue i`. -/
def fdeAtValue (i : BelnapFour) (X : FdeModalFormula P) : FdeModalFormula P :=
  match i with
  | .t => .and X (.non (.neg X))
  | .b => .and X (.neg X)
  | .n => .and (.non X) (.non (.neg X))
  | .f => .and (.non X) (.neg X)

/-- Definitional equation for `fdeAtValue`. -/
theorem fdeAtValue_def (i : BelnapFour) (X : FdeModalFormula P) :
    fdeAtValue i X = match i with
      | .t => .and X (.non (.neg X))
      | .b => .and X (.neg X)
      | .n => .and (.non X) (.non (.neg X))
      | .f => .and (.non X) (.neg X) := by
  cases i <;> rfl

/-- `fdeAtValue .t X` yields `X ∧ ~¬X`. -/
@[simp, grind =] theorem fdeAtValue_t (X : FdeModalFormula P) :
    fdeAtValue .t X = .and X (.non (.neg X)) := by rfl

/-- `fdeAtValue .b X` yields `X ∧ ¬X`. -/
@[simp, grind =] theorem fdeAtValue_b (X : FdeModalFormula P) :
    fdeAtValue .b X = .and X (.neg X) := by rfl

/-- `fdeAtValue .n X` yields `~X ∧ ~¬X`. -/
@[simp, grind =] theorem fdeAtValue_n (X : FdeModalFormula P) :
    fdeAtValue .n X = .and (.non X) (.non (.neg X)) := by rfl

/-- `fdeAtValue .f X` yields `~X ∧ ¬X`. -/
@[simp, grind =] theorem fdeAtValue_f (X : FdeModalFormula P) :
    fdeAtValue .f X = .and (.non X) (.neg X) := by rfl

/-- Classical modal schema encoding essence/accident mode `k` over an indicator formula `X` in
$\mathscr{L}_{\Box\Diamond}^\neg$. -/
def gModal (k : ModalKind) (X : FdeModalFormula P) : FdeModalFormula P :=
  match k with
  | .ess => .imp X (.box X)
  | .nonEss => .imp (.non X) (.box (.non X))
  | .acc => .and X (.dia (.non X))
  | .nonAcc => .and (.non X) (.dia X)

/-- Definitional equation for `gModal`. -/
theorem gModal_def (k : ModalKind) (X : FdeModalFormula P) :
    gModal k X = match k with
      | .ess => .imp X (.box X)
      | .nonEss => .imp (.non X) (.box (.non X))
      | .acc => .and X (.dia (.non X))
      | .nonAcc => .and (.non X) (.dia X) := by
  cases k <;> rfl

/-- Essential modality pattern `gModal .ess X = X → □X`. -/
@[simp, grind =] theorem gModal_ess (X : FdeModalFormula P) :
    gModal .ess X = .imp X (.box X) := by rfl

/-- Essential non-modality pattern `gModal .nonEss X = ~X → □~X`. -/
@[simp, grind =] theorem gModal_nonEss (X : FdeModalFormula P) :
    gModal .nonEss X = .imp (.non X) (.box (.non X)) := by rfl

/-- Accidental modality pattern `gModal .acc X = X ∧ ◇~X`. -/
@[simp, grind =] theorem gModal_acc (X : FdeModalFormula P) :
    gModal .acc X = .and X (.dia (.non X)) := by rfl

/-- Accidental non-modality pattern `gModal .nonAcc X = ~X ∧ ◇X`. -/
@[simp, grind =] theorem gModal_nonAcc (X : FdeModalFormula P) :
    gModal .nonAcc X = .and (.non X) (.dia X) := by rfl

/-- Petrukhin's syntactic translation `g : EssenceFormula P → FdeModalFormula P` into the
four-valued $\Box\Diamond$-language. -/
def g : EssenceFormula P → FdeModalFormula P
  | .var p => .var p
  | .neg A => .neg (g A)
  | .non A => .non (g A)
  | .and A B => .and (g A) (g B)
  | .or A B => .or (g A) (g B)
  | .imp A B => .imp (g A) (g B)
  | .modalI k I A => gModal k (fdeAtSupport I (g A))
  | .modalFour k i A => gModal k (fdeAtValue i (g A))

/-- Translation of an atomic variable `g(p) = p`. -/
@[simp, grind =] theorem g_var (p : P) : g (.var p) = .var p := by rfl

/-- Translation of De Morgan negation `g(¬A) = ¬g(A)`. -/
@[simp, grind =] theorem g_neg (A : EssenceFormula P) : g (.neg A) = .neg (g A) := by rfl

/-- Translation of Boolean negation `g(~A) = ~g(A)`. -/
@[simp, grind =] theorem g_non (A : EssenceFormula P) : g (.non A) = .non (g A) := by rfl

/-- Translation of conjunction `g(A ∧ B) = g(A) ∧ g(B)`. -/
@[simp, grind =] theorem g_and (A B : EssenceFormula P) :
    g (.and A B) = .and (g A) (g B) := by rfl

/-- Translation of disjunction `g(A ∨ B) = g(A) ∨ g(B)`. -/
@[simp, grind =] theorem g_or (A B : EssenceFormula P) :
    g (.or A B) = .or (g A) (g B) := by rfl

/-- Translation of implication `g(A → B) = g(A) → g(B)`. -/
@[simp, grind =] theorem g_imp (A B : EssenceFormula P) :
    g (.imp A B) = .imp (g A) (g B) := by rfl

/-- Translation of support modality `g(⋆_I A)` in terms of `gModal` and `fdeAtSupport`. -/
theorem g_modalI (k : ModalKind) (I : SupportIndex) (A : EssenceFormula P) :
    g (.modalI k I A) = gModal k (fdeAtSupport I (g A)) := by rfl

/-- Translation of value modality `g(⋆_i A)` in terms of `gModal` and `fdeAtValue`. -/
theorem g_modalFour (k : ModalKind) (i : BelnapFour) (A : EssenceFormula P) :
    g (.modalFour k i A) = gModal k (fdeAtValue i (g A)) := by rfl

/-- Translation commutes with support-component abbreviation `A.atSupport I`. -/
@[simp, grind =] theorem g_atSupport (I : SupportIndex) (A : EssenceFormula P) :
    g (A.atSupport I) = fdeAtSupport I (g A) := by cases I <;> simp

/-- Translation commutes with truth-value indicator abbreviation `A.atValue i`. -/
@[simp, grind =] theorem g_atValue (i : BelnapFour) (A : EssenceFormula P) :
    g (A.atValue i) = fdeAtValue i (g A) := by cases i <;> simp

/-- Translation of essential support `g(∘_I A) = g(A^I) → □g(A^I)`. -/
@[simp, grind =] theorem g_modalI_ess (I : SupportIndex) (A : EssenceFormula P) :
    g (.modalI .ess I A) = .imp (g (A.atSupport I)) (.box (g (A.atSupport I))) := by
  rw [g_modalI, gModal_ess, g_atSupport]

/-- Translation of essential non-support `g(FE_I A) = ~g(A^I) → □~g(A^I)`. -/
@[simp, grind =] theorem g_modalI_nonEss (I : SupportIndex) (A : EssenceFormula P) :
    g (.modalI .nonEss I A) =
      .imp (.non (g (A.atSupport I))) (.box (.non (g (A.atSupport I)))) := by
  rw [g_modalI, gModal_nonEss, g_atSupport]

/-- Translation of accidental support `g(•_I A) = g(A^I) ∧ ◇~g(A^I)`. -/
@[simp, grind =] theorem g_modalI_acc (I : SupportIndex) (A : EssenceFormula P) :
    g (.modalI .acc I A) = .and (g (A.atSupport I)) (.dia (.non (g (A.atSupport I)))) := by
  rw [g_modalI, gModal_acc, g_atSupport]

/-- Translation of accidental non-support `g(FA_I A) = ~g(A^I) ∧ ◇g(A^I)`. -/
@[simp, grind =] theorem g_modalI_nonAcc (I : SupportIndex) (A : EssenceFormula P) :
    g (.modalI .nonAcc I A) = .and (.non (g (A.atSupport I))) (.dia (g (A.atSupport I))) := by
  rw [g_modalI, gModal_nonAcc, g_atSupport]

/-- Translation of essential value `g(∘_i A) = g(A^i) → □g(A^i)`. -/
@[simp, grind =] theorem g_modalFour_ess (i : BelnapFour) (A : EssenceFormula P) :
    g (.modalFour .ess i A) = .imp (g (A.atValue i)) (.box (g (A.atValue i))) := by
  rw [g_modalFour, gModal_ess, g_atValue]

/-- Translation of essential non-value `g(FE_i A) = ~g(A^i) → □~g(A^i)`. -/
@[simp, grind =] theorem g_modalFour_nonEss (i : BelnapFour) (A : EssenceFormula P) :
    g (.modalFour .nonEss i A) =
      .imp (.non (g (A.atValue i))) (.box (.non (g (A.atValue i)))) := by
  rw [g_modalFour, gModal_nonEss, g_atValue]

/-- Translation of accidental value `g(•_i A) = g(A^i) ∧ ◇~g(A^i)`. -/
@[simp, grind =] theorem g_modalFour_acc (i : BelnapFour) (A : EssenceFormula P) :
    g (.modalFour .acc i A) = .and (g (A.atValue i)) (.dia (.non (g (A.atValue i)))) := by
  rw [g_modalFour, gModal_acc, g_atValue]

/-- Translation of accidental non-value `g(FA_i A) = ~g(A^i) ∧ ◇g(A^i)`. -/
@[simp, grind =] theorem g_modalFour_nonAcc (i : BelnapFour) (A : EssenceFormula P) :
    g (.modalFour .nonAcc i A) = .and (.non (g (A.atValue i))) (.dia (g (A.atValue i))) := by
  rw [g_modalFour, gModal_nonAcc, g_atValue]

/-- Translation of negated essential support `g(¬∘_I A)`. -/
theorem g_neg_modalI_ess (I : SupportIndex) (A : EssenceFormula P) :
    g (.neg (.modalI .ess I A)) =
      .neg (.imp (g (A.atSupport I)) (.box (g (A.atSupport I)))) := by
  rw [g_neg, g_modalI_ess]

/-- Translation of negated essential non-support `g(¬FE_I A)`. -/
theorem g_neg_modalI_nonEss (I : SupportIndex) (A : EssenceFormula P) :
    g (.neg (.modalI .nonEss I A)) =
      .neg (.imp (.non (g (A.atSupport I))) (.box (.non (g (A.atSupport I))))) := by
  rw [g_neg, g_modalI_nonEss]

/-- Translation of negated accidental support `g(¬•_I A)`. -/
theorem g_neg_modalI_acc (I : SupportIndex) (A : EssenceFormula P) :
    g (.neg (.modalI .acc I A)) =
      .neg (.and (g (A.atSupport I)) (.dia (.non (g (A.atSupport I))))) := by
  rw [g_neg, g_modalI_acc]

/-- Translation of negated accidental non-support `g(¬FA_I A)`. -/
theorem g_neg_modalI_nonAcc (I : SupportIndex) (A : EssenceFormula P) :
    g (.neg (.modalI .nonAcc I A)) =
      .neg (.and (.non (g (A.atSupport I))) (.dia (g (A.atSupport I)))) := by
  rw [g_neg, g_modalI_nonAcc]

/-- Translation of negated essential value `g(¬∘_i A)`. -/
theorem g_neg_modalFour_ess (i : BelnapFour) (A : EssenceFormula P) :
    g (.neg (.modalFour .ess i A)) =
      .neg (.imp (g (A.atValue i)) (.box (g (A.atValue i)))) := by
  rw [g_neg, g_modalFour_ess]

/-- Translation of negated essential non-value `g(¬FE_i A)`. -/
theorem g_neg_modalFour_nonEss (i : BelnapFour) (A : EssenceFormula P) :
    g (.neg (.modalFour .nonEss i A)) =
      .neg (.imp (.non (g (A.atValue i))) (.box (.non (g (A.atValue i))))) := by
  rw [g_neg, g_modalFour_nonEss]

/-- Translation of negated accidental value `g(¬•_i A)`. -/
theorem g_neg_modalFour_acc (i : BelnapFour) (A : EssenceFormula P) :
    g (.neg (.modalFour .acc i A)) =
      .neg (.and (g (A.atValue i)) (.dia (.non (g (A.atValue i))))) := by
  rw [g_neg, g_modalFour_acc]

/-- Translation of negated accidental non-value `g(¬FA_i A)`. -/
theorem g_neg_modalFour_nonAcc (i : BelnapFour) (A : EssenceFormula P) :
    g (.neg (.modalFour .nonAcc i A)) =
      .neg (.and (.non (g (A.atValue i))) (.dia (g (A.atValue i)))) := by
  rw [g_neg, g_modalFour_nonAcc]

/-- Pointwise translation of a sequent `Γ ⇒ Δ` to `g(Γ) ⇒ g(Δ)`. -/
def gSeq (S : RestallS5.Sequent (EssenceFormula P)) :
    RestallS5.Sequent (FdeModalFormula P) :=
  ⟨S.ant.map g, S.suc.map g⟩

/-- Definitional equation for `gSeq` as a function. -/
theorem gSeq_def :
    (gSeq : RestallS5.Sequent (EssenceFormula P) →
      RestallS5.Sequent (FdeModalFormula P)) =
      fun S ↦ ⟨S.ant.map g, S.suc.map g⟩ := by rfl

/-- Formula-level characterization of `gSeq`. -/
theorem gSeq_apply (S : RestallS5.Sequent (EssenceFormula P)) :
    gSeq S = ⟨S.ant.map g, S.suc.map g⟩ := by rfl

/-- Evaluation of `gSeq` on an explicit sequent `⟨Γ, Δ⟩`. -/
@[simp, grind =] theorem gSeq_mk (Γ Δ : Multiset (EssenceFormula P)) :
    gSeq ⟨Γ, Δ⟩ = ⟨Γ.map g, Δ.map g⟩ := by rfl

/-- Antecedent of `gSeq S`. -/
@[simp, grind =] theorem gSeq_ant (S : RestallS5.Sequent (EssenceFormula P)) :
    (gSeq S).ant = S.ant.map g := by rfl

/-- Succedent of `gSeq S`. -/
@[simp, grind =] theorem gSeq_suc (S : RestallS5.Sequent (EssenceFormula P)) :
    (gSeq S).suc = S.suc.map g := by rfl

/-- Pointwise translation of a hypersequent `H` to `g(H)`. -/
def gHyper (H : RestallS5.Hypersequent (EssenceFormula P)) :
    RestallS5.Hypersequent (FdeModalFormula P) :=
  H.map gSeq

/-- Definitional equation for `gHyper` as a function. -/
theorem gHyper_def :
    (gHyper : RestallS5.Hypersequent (EssenceFormula P) →
      RestallS5.Hypersequent (FdeModalFormula P)) =
      fun H ↦ H.map gSeq := by rfl

/-- Characterization of `gHyper` as `H.map gSeq`. -/
theorem gHyper_eq_map (H : RestallS5.Hypersequent (EssenceFormula P)) :
    gHyper H = H.map gSeq := by rfl

/-- Translation of the empty hypersequent. -/
@[simp, grind =] theorem gHyper_zero :
    gHyper (0 : RestallS5.Hypersequent (EssenceFormula P)) = 0 := by rfl

/-- Translation of `S ::ₘ H`. -/
@[simp, grind =] theorem gHyper_cons (S : RestallS5.Sequent (EssenceFormula P))
    (H : RestallS5.Hypersequent (EssenceFormula P)) :
    gHyper (S ::ₘ H) = gSeq S ::ₘ gHyper H := Multiset.map_cons gSeq S H

/-- Translation of hypersequent concatenation `H₁ + H₂`. -/
@[simp, grind =] theorem gHyper_add (H₁ H₂ : RestallS5.Hypersequent (EssenceFormula P)) :
    gHyper (H₁ + H₂) = gHyper H₁ + gHyper H₂ := Multiset.map_add gSeq H₁ H₂

/-- Translation of a single-formula hypersequent `{⟨0, {A}⟩}`. -/
@[simp, grind =] theorem gHyper_singleton_formula (A : EssenceFormula P) :
    gHyper ({⟨0, {A}⟩} : RestallS5.Hypersequent (EssenceFormula P)) = {⟨0, {g A}⟩} := by
  simp [gHyper]

end Translation

/-! ### Semantic Embedding (`Sem4to4L1`, `Sem4to4L2`, `Sem4to4`) -/

section SemanticEmbedding

variable {P : Type u}

private lemma isDesignated_fdeAtSupport_iff {W : Type w} (val : P → W → BelnapFour) (x : W)
    (I : SupportIndex) (X : FdeModalFormula P) :
    ((fdeAtSupport I X).eval val x).IsDesignated ↔ I.holds (X.eval val x) := by
  cases I <;> simp [SupportIndex.holds_pos, SupportIndex.holds_neg]

private lemma isFalsified_fdeAtSupport_iff_dual {W : Type w} (val : P → W → BelnapFour) (x : W)
    (I : SupportIndex) (X : FdeModalFormula P) :
    ((fdeAtSupport I X).eval val x).IsFalsified ↔ I.dual.holds (X.eval val x) := by
  cases I
  · exact (SupportIndex.holds_neg (X.eval val x)).symm
  · exact (FdeModalFormula.isFalsified_neg_iff val x X).trans
      (SupportIndex.holds_pos (X.eval val x)).symm

private lemma isDesignated_fdeAtValue_iff {W : Type w} (val : P → W → BelnapFour) (x : W)
    (i : BelnapFour) (X : FdeModalFormula P) :
    ((fdeAtValue i X).eval val x).IsDesignated ↔ X.eval val x = i := by
  cases i <;>
    simp only [fdeAtValue_t, fdeAtValue_b, fdeAtValue_n, fdeAtValue_f,
      FdeModalFormula.isDesignated_and_iff, FdeModalFormula.isDesignated_non_iff,
      FdeModalFormula.isDesignated_neg_iff] <;>
    cases X.eval val x <;> decide

private lemma isFalsified_fdeAtValue_iff {W : Type w} (val : P → W → BelnapFour) (x : W)
    (i : BelnapFour) (X : FdeModalFormula P) :
    ((fdeAtValue i X).eval val x).IsFalsified ↔ X.eval val x ≠ i.confl := by
  cases i <;>
    simp only [fdeAtValue_t, fdeAtValue_b, fdeAtValue_n, fdeAtValue_f,
      FdeModalFormula.isFalsified_and_iff, FdeModalFormula.isFalsified_non_iff,
      FdeModalFormula.isFalsified_neg_iff, BelnapFour.confl_t, BelnapFour.confl_b,
      BelnapFour.confl_n, BelnapFour.confl_f] <;>
    cases X.eval val x <;> decide

/-- Exact four-valued evaluation invariance under Petrukhin's translation `g`: for every
valuation `val : P → W → BelnapFour`, formula `A : EssenceFormula P`, and world `x : W`,
`(g A).eval val x = A.eval val x`. -/
theorem eval_g_eq {W : Type w} (val : P → W → BelnapFour) (A : EssenceFormula P) (x : W) :
    (g A).eval val x = A.eval val x := by
  induction A generalizing x with
  | var p => simp
  | neg A ih => simp [ih x]
  | non A ih => simp [ih x]
  | and A B ihA ihB => simp [ihA x, ihB x]
  | or A B ihA ihB => simp [ihA x, ihB x]
  | imp A B ihA ihB => simp [ihA x, ihB x]
  | modalI k I A ih =>
    rw [BelnapFour.eq_iff_designated_falsified]
    cases k
    · rw [g_modalI_ess, g_atSupport, FdeModalFormula.isDesignated_imp_iff,
        FdeModalFormula.isDesignated_box_iff, EssenceFormula.isDesignated_modalI_ess_iff,
        FdeModalFormula.isFalsified_imp_iff, FdeModalFormula.isFalsified_box_iff,
        EssenceFormula.isFalsified_modalI_ess_iff]
      simp only [isDesignated_fdeAtSupport_iff, isFalsified_fdeAtSupport_iff_dual, ih,
        iff_self, and_self]
    · rw [g_modalI_acc, g_atSupport, FdeModalFormula.isDesignated_and_iff,
        FdeModalFormula.isDesignated_dia_iff, EssenceFormula.isDesignated_modalI_acc_iff,
        FdeModalFormula.isFalsified_and_iff, FdeModalFormula.isFalsified_dia_iff,
        EssenceFormula.isFalsified_modalI_acc_iff]
      simp only [FdeModalFormula.isDesignated_non_iff, FdeModalFormula.isFalsified_non_iff,
        isDesignated_fdeAtSupport_iff, isFalsified_fdeAtSupport_iff_dual, ih,
        or_iff_not_imp_left, iff_self, and_self]
    · rw [g_modalI_nonEss, g_atSupport, FdeModalFormula.isDesignated_imp_iff,
        FdeModalFormula.isDesignated_box_iff, EssenceFormula.isDesignated_modalI_nonEss_iff,
        FdeModalFormula.isFalsified_imp_iff, FdeModalFormula.isFalsified_box_iff,
        EssenceFormula.isFalsified_modalI_nonEss_iff]
      simp only [FdeModalFormula.isDesignated_non_iff, FdeModalFormula.isFalsified_non_iff,
        isDesignated_fdeAtSupport_iff, isFalsified_fdeAtSupport_iff_dual, ih,
        iff_self, and_self]
    · rw [g_modalI_nonAcc, g_atSupport, FdeModalFormula.isDesignated_and_iff,
        FdeModalFormula.isDesignated_dia_iff, EssenceFormula.isDesignated_modalI_nonAcc_iff,
        FdeModalFormula.isFalsified_and_iff, FdeModalFormula.isFalsified_dia_iff,
        EssenceFormula.isFalsified_modalI_nonAcc_iff]
      simp only [FdeModalFormula.isDesignated_non_iff, FdeModalFormula.isFalsified_non_iff,
        isDesignated_fdeAtSupport_iff, isFalsified_fdeAtSupport_iff_dual, ih,
        ← imp_iff_not_or, iff_self, and_self]
  | modalFour k i A ih =>
    rw [BelnapFour.eq_iff_designated_falsified]
    cases k
    · rw [g_modalFour_ess, g_atValue, FdeModalFormula.isDesignated_imp_iff,
        FdeModalFormula.isDesignated_box_iff, EssenceFormula.isDesignated_modalFour_ess_iff,
        FdeModalFormula.isFalsified_imp_iff, FdeModalFormula.isFalsified_box_iff,
        EssenceFormula.isFalsified_modalFour_ess_iff]
      simp only [isDesignated_fdeAtValue_iff, isFalsified_fdeAtValue_iff, ih, iff_self, and_self]
    · rw [g_modalFour_acc, g_atValue, FdeModalFormula.isDesignated_and_iff,
        FdeModalFormula.isDesignated_dia_iff, EssenceFormula.isDesignated_modalFour_acc_iff,
        FdeModalFormula.isFalsified_and_iff, FdeModalFormula.isFalsified_dia_iff,
        EssenceFormula.isFalsified_modalFour_acc_iff]
      simp only [FdeModalFormula.isDesignated_non_iff, FdeModalFormula.isFalsified_non_iff,
        isDesignated_fdeAtValue_iff, isFalsified_fdeAtValue_iff, ih, not_not, ne_eq,
        or_iff_not_imp_left, iff_self, and_self]
    · rw [g_modalFour_nonEss, g_atValue, FdeModalFormula.isDesignated_imp_iff,
        FdeModalFormula.isDesignated_box_iff, EssenceFormula.isDesignated_modalFour_nonEss_iff,
        FdeModalFormula.isFalsified_imp_iff, FdeModalFormula.isFalsified_box_iff,
        EssenceFormula.isFalsified_modalFour_nonEss_iff]
      simp only [FdeModalFormula.isDesignated_non_iff, FdeModalFormula.isFalsified_non_iff,
        isDesignated_fdeAtValue_iff, isFalsified_fdeAtValue_iff, ih, not_not, ne_eq,
        iff_self, and_self]
    · rw [g_modalFour_nonAcc, g_atValue, FdeModalFormula.isDesignated_and_iff,
        FdeModalFormula.isDesignated_dia_iff, EssenceFormula.isDesignated_modalFour_nonAcc_iff,
        FdeModalFormula.isFalsified_and_iff, FdeModalFormula.isFalsified_dia_iff,
        EssenceFormula.isFalsified_modalFour_nonAcc_iff]
      simp only [FdeModalFormula.isDesignated_non_iff, FdeModalFormula.isFalsified_non_iff,
        isDesignated_fdeAtValue_iff, isFalsified_fdeAtValue_iff, ih, ne_eq,
        ← imp_iff_not_or, iff_self, and_self]

/-- Semantic embedding, forward model construction (`Sem4to4L1`). -/
theorem sem4to4_l1 {W : Type w} (val : P → W → BelnapFour) :
    ∃ val' : P → W → BelnapFour, ∀ (A : EssenceFormula P) (x : W),
      ((A.eval val x).IsDesignated ↔ ((g A).eval val' x).IsDesignated) ∧
        (((EssenceFormula.neg A).eval val x).IsDesignated ↔
          ((g (.neg A)).eval val' x).IsDesignated) :=
  ⟨val, fun A x ↦ by simp [eval_g_eq]⟩

/-- Semantic embedding, backward model construction (`Sem4to4L2`). -/
theorem sem4to4_l2 {W : Type w} (val : P → W → BelnapFour) :
    ∃ val' : P → W → BelnapFour, ∀ (A : EssenceFormula P) (x : W),
      (((g A).eval val x).IsDesignated ↔ (A.eval val' x).IsDesignated) ∧
        (((g (.neg A)).eval val x).IsDesignated ↔
          ((EssenceFormula.neg A).eval val' x).IsDesignated) :=
  ⟨val, fun A x ↦ by simp [eval_g_eq]⟩

private lemma essenceSequent_holdsIn_iff_fdeBoxDia {W : Type w} (val : P → W → BelnapFour)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    EssenceFormula.Sequent.HoldsIn val S ↔
      FdeModalFormula.Sequent.HoldsIn val (gSeq S) := by
  simp only [EssenceFormula.Sequent.holdsIn_iff, EssenceFormula.Sequent.holdsAt_iff,
    FdeModalFormula.Sequent.holdsIn_iff, FdeModalFormula.Sequent.holdsAt_iff,
    gSeq_ant, gSeq_suc, Multiset.mem_map]
  constructor
  · intro h w hA
    obtain ⟨B, hB, hb⟩ := h w fun A hAm ↦ by
      rw [← eval_g_eq val A w]
      exact hA (g A) ⟨A, hAm, rfl⟩
    exact ⟨g B, ⟨B, hB, rfl⟩, by rw [eval_g_eq]; exact hb⟩
  · intro h w hA
    obtain ⟨B', ⟨B, hB, rfl⟩, hb⟩ := h w fun A' ⟨A, hAm, hAe⟩ ↦ by
      rw [← hAe, eval_g_eq]
      exact hA A hAm
    exact ⟨B, hB, by rw [← eval_g_eq val B w]; exact hb⟩

private lemma essenceHyper_holdsIn_iff_fdeBoxDia {W : Type w} (val : P → W → BelnapFour)
    (H : RestallS5.Hypersequent (EssenceFormula P)) :
    EssenceFormula.Hyper.HoldsIn val H ↔
      FdeModalFormula.Hyper.HoldsIn val (gHyper H) := by
  simp only [EssenceFormula.Hyper.holdsIn_iff, FdeModalFormula.Hyper.holdsIn_iff,
    gHyper_eq_map, Multiset.mem_map]
  constructor
  · rintro ⟨S, hS, hs⟩
    exact ⟨gSeq S, ⟨S, hS, rfl⟩, (essenceSequent_holdsIn_iff_fdeBoxDia val S).mp hs⟩
  · rintro ⟨S', ⟨S, hS, rfl⟩, hs⟩
    exact ⟨S, hS, (essenceSequent_holdsIn_iff_fdeBoxDia val S).mpr hs⟩

/-- Hypersequent semantic embedding (`Sem4to4`): a hypersequent `H` is
$\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$-valid iff `gHyper H` is
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$-valid. -/
theorem sem4to4_hyper (H : RestallS5.Hypersequent (EssenceFormula P)) :
    EssenceFormula.Hyper.Valid H ↔ FdeModalFormula.Hyper.Valid (gHyper H) := by
  rw [EssenceFormula.Hyper.valid_iff, FdeModalFormula.Hyper.valid_iff]
  refine forall_congr' fun W ↦ forall_congr' fun _ ↦ forall_congr' fun val ↦ ?_
  exact essenceHyper_holdsIn_iff_fdeBoxDia val H

/-- Formula semantic embedding (`Sem4to4`): an $\mathscr{L}_{\circ\bullet}^\neg$-formula `A` is
$\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$-valid iff `g A` is
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$-valid. -/
theorem sem4to4 (A : EssenceFormula P) :
    A.Valid ↔ (g A).Valid := by
  rw [EssenceFormula.valid_iff_hyper_valid, FdeModalFormula.valid_iff_hyper_valid,
    sem4to4_hyper, gHyper_singleton_formula]

end SemanticEmbedding

/-! ### Weak and Strong Syntactical Embeddings (`WSynt4to4`, `Synt4to4`) and Cut Admissibility
(`CutAdm2`) -/

section SyntacticEmbedding

variable {P : Type u}

private lemma proves_swap {w : Bool} {S₁ S₂ : RestallS5.Sequent (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)} :
    FdeBoxDiaProves w (S₁ ::ₘ S₂ ::ₘ H) → FdeBoxDiaProves w (S₂ ::ₘ S₁ ::ₘ H) :=
  FdeBoxDiaProves.cast (Multiset.cons_swap S₁ S₂ H)

private lemma proves_bin_contract {w : Bool} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨Γ₁ + Γ₁ + Γ₂, Δ₁ + Δ₁ + Δ₂⟩ ::ₘ (H + H))) :
    FdeBoxDiaProves w (⟨Γ₁ + Γ₂, Δ₁ + Δ₂⟩ ::ₘ H) := by
  rw [← Multiset.cons_add, Multiset.add_comm _ H] at h
  exact FdeBoxDiaProves.icR_add Δ₁ (FdeBoxDiaProves.icL_add Γ₁
    (FdeBoxDiaProves.ecAdd (fun _ ↦ Multiset.mem_cons_of_mem) h))

private lemma lift1 {w : Bool} {H₁ H₂ : RestallS5.Hypersequent (FdeModalFormula P)}
    (f : FdeBoxDiaDeriv w H₁ → FdeBoxDiaDeriv w H₂) :
    FdeBoxDiaProves w H₁ → FdeBoxDiaProves w H₂ := fun h ↦
  let ⟨d⟩ := fdeBoxDiaProves_iff.mp h
  fdeBoxDiaProves_iff.mpr ⟨f d⟩

private lemma lift2 {w : Bool} {H₁ H₂ H₃ : RestallS5.Hypersequent (FdeModalFormula P)}
    (f : FdeBoxDiaDeriv w H₁ → FdeBoxDiaDeriv w H₂ → FdeBoxDiaDeriv w H₃) :
    FdeBoxDiaProves w H₁ → FdeBoxDiaProves w H₂ → FdeBoxDiaProves w H₃ := fun h₁ h₂ ↦
  let ⟨d₁⟩ := fdeBoxDiaProves_iff.mp h₁
  let ⟨d₂⟩ := fdeBoxDiaProves_iff.mp h₂
  fdeBoxDiaProves_iff.mpr ⟨f d₁ d₂⟩

/-! #### Simulation of the 16 `gModal` Rule Schemas in `FdeBoxDiaProves` -/

private lemma proves_gModal_essL {w : Bool} (X : FdeModalFormula P)
    {Γ Δ Θ Λ : Multiset (FdeModalFormula P)} {H G : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w (⟨X ::ₘ Γ, Δ⟩ ::ₘ H))
    (h₂ : FdeBoxDiaProves w (⟨Θ, X ::ₘ Λ⟩ ::ₘ G)) :
    FdeBoxDiaProves w (⟨gModal .ess X ::ₘ Θ, Λ⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ (H + G)) := by
  have hb := lift1 (·.boxL X) h₁
  have hi := lift2 (·.impL X (.box X)) h₂ hb
  simpa [gModal_ess, Multiset.add_comm G, Multiset.add_cons] using hi

private lemma proves_gModal_essR {w : Bool} (X : FdeModalFormula P)
    {Γ Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨0, {X}⟩ ::ₘ ⟨X ::ₘ Γ, Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨Γ, gModal .ess X ::ₘ Δ⟩ ::ₘ H) := by
  have hm := lift1 (·.merge) (lift1 (·.boxR X) h)
  rw [Multiset.zero_add, Multiset.singleton_add] at hm
  exact lift1 (·.impR X (.box X)) hm

private lemma proves_gModal_neg_essL {w : Bool} (X : FdeModalFormula P)
    {Γ Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨{.neg X}, 0⟩ ::ₘ ⟨X ::ₘ Γ, Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨.neg (gModal .ess X) ::ₘ Γ, Δ⟩ ::ₘ H) := by
  have hm := lift1 (·.merge) (lift1 (·.negBoxL X) h)
  rw [Multiset.singleton_add, Multiset.cons_swap, Multiset.zero_add] at hm
  exact lift1 (·.negImpL X (.box X)) hm

private lemma proves_gModal_neg_essR {w : Bool} (X : FdeModalFormula P)
    {Γ Δ Θ Λ : Multiset (FdeModalFormula P)} {H G : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w (⟨Γ, .neg X ::ₘ Δ⟩ ::ₘ H))
    (h₂ : FdeBoxDiaProves w (⟨Θ, X ::ₘ Λ⟩ ::ₘ G)) :
    FdeBoxDiaProves w (⟨Θ, .neg (gModal .ess X) ::ₘ Λ⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ (H + G)) := by
  have hi := lift2 (·.negImpR X (.box X)) h₂ (lift1 (·.negBoxR X) h₁)
  simpa [gModal_ess, Multiset.add_comm G, Multiset.add_cons] using hi

private lemma proves_gModal_nonEssL {w : Bool} (X : FdeModalFormula P)
    {Γ Δ Θ Λ : Multiset (FdeModalFormula P)} {H G : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w (⟨X ::ₘ Γ, Δ⟩ ::ₘ H))
    (h₂ : FdeBoxDiaProves w (⟨Θ, X ::ₘ Λ⟩ ::ₘ G)) :
    FdeBoxDiaProves w (⟨gModal .nonEss X ::ₘ Γ, Δ⟩ ::ₘ ⟨Θ, Λ⟩ ::ₘ (H + G)) := by
  have hr := proves_gModal_essL (.non X) (lift1 (·.nonL X) h₂) (lift1 (·.nonR X) h₁)
  simpa [gModal_nonEss, gModal_ess, Multiset.add_comm G H] using hr

private lemma proves_gModal_nonEssR {w : Bool} (X : FdeModalFormula P)
    {Γ Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨Γ, X ::ₘ Δ⟩ ::ₘ ⟨{X}, 0⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨Γ, gModal .nonEss X ::ₘ Δ⟩ ::ₘ H) := by
  have h₁ := proves_swap (lift1 (·.nonL X) h)
  exact proves_gModal_essR (.non X) (lift1 (·.nonR X) h₁)

private lemma proves_gModal_neg_nonEssL {w : Bool} (X : FdeModalFormula P)
    {Γ Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨0, {.neg X}⟩ ::ₘ ⟨Γ, X ::ₘ Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨.neg (gModal .nonEss X) ::ₘ Γ, Δ⟩ ::ₘ H) := by
  have h₁ := proves_swap (lift1 (·.negNonL X) h)
  have h₂ := proves_swap (lift1 (·.nonL X) h₁)
  exact proves_gModal_neg_essL (.non X) h₂

private lemma proves_gModal_neg_nonEssR {w : Bool} (X : FdeModalFormula P)
    {Γ Δ Θ Λ : Multiset (FdeModalFormula P)} {H G : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w (⟨X ::ₘ Γ, Δ⟩ ::ₘ H))
    (h₂ : FdeBoxDiaProves w (⟨.neg X ::ₘ Θ, Λ⟩ ::ₘ G)) :
    FdeBoxDiaProves w (⟨Γ, .neg (gModal .nonEss X) ::ₘ Δ⟩ ::ₘ ⟨Θ, Λ⟩ ::ₘ (H + G)) := by
  have hr :=
    proves_gModal_neg_essR (.non X) (lift1 (·.negNonR X) h₂) (lift1 (·.nonR X) h₁)
  simpa [gModal_nonEss, gModal_ess, Multiset.add_comm G H] using hr

private lemma proves_gModal_accL {w : Bool} (X : FdeModalFormula P)
    {Γ Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨0, {X}⟩ ::ₘ ⟨X ::ₘ Γ, Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨gModal .acc X ::ₘ Γ, Δ⟩ ::ₘ H) := by
  have hm := lift1 (·.merge) (lift1 (·.diaL (.non X)) (lift1 (·.nonL X) h))
  rw [Multiset.singleton_add, Multiset.cons_swap, Multiset.zero_add] at hm
  exact lift1 (·.andL X (.dia (.non X))) hm

private lemma proves_gModal_accR {w : Bool} (X : FdeModalFormula P)
    {Γ Δ Θ Λ : Multiset (FdeModalFormula P)} {H G : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w (⟨X ::ₘ Γ, Δ⟩ ::ₘ H))
    (h₂ : FdeBoxDiaProves w (⟨Θ, X ::ₘ Λ⟩ ::ₘ G)) :
    FdeBoxDiaProves w (⟨Θ, gModal .acc X ::ₘ Λ⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ (H + G)) := by
  have ha :=
    lift2 (·.andR X (.dia (.non X))) h₂ (lift1 (·.diaR (.non X)) (lift1 (·.nonR X) h₁))
  simpa [gModal_acc, Multiset.add_comm G, Multiset.add_cons] using ha

private lemma proves_gModal_neg_accL {w : Bool} (X : FdeModalFormula P)
    {Γ Δ Θ Λ : Multiset (FdeModalFormula P)} {H G : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w (⟨.neg X ::ₘ Γ, Δ⟩ ::ₘ H))
    (h₂ : FdeBoxDiaProves w (⟨Θ, .neg X ::ₘ Λ⟩ ::ₘ G)) :
    FdeBoxDiaProves w (⟨.neg (gModal .acc X) ::ₘ Γ, Δ⟩ ::ₘ ⟨Θ, Λ⟩ ::ₘ (H + G)) := by
  have ha :=
    lift2 (·.negAndL X (.dia (.non X))) h₁ (lift1 (·.negDiaL (.non X)) (lift1 (·.negNonL X) h₂))
  simpa [gModal_acc] using ha

private lemma proves_gModal_neg_accR {w : Bool} (X : FdeModalFormula P)
    {Γ Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨{.neg X}, 0⟩ ::ₘ ⟨Γ, .neg X ::ₘ Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨Γ, .neg (gModal .acc X) ::ₘ Δ⟩ ::ₘ H) := by
  have hm := lift1 (·.merge) (lift1 (·.negDiaR (.non X)) (lift1 (·.negNonR X) h))
  rw [Multiset.zero_add, Multiset.singleton_add, Multiset.cons_swap] at hm
  exact lift1 (·.negAndR X (.dia (.non X))) hm

private lemma proves_gModal_nonAccL {w : Bool} (X : FdeModalFormula P)
    {Γ Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨Γ, X ::ₘ Δ⟩ ::ₘ ⟨{X}, 0⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨gModal .nonAcc X ::ₘ Γ, Δ⟩ ::ₘ H) := by
  have h₁ := proves_swap (lift1 (·.nonL X) h)
  have hm := lift1 (·.merge) (lift1 (·.diaL X) h₁)
  rw [Multiset.singleton_add, Multiset.cons_swap, Multiset.zero_add] at hm
  exact lift1 (·.andL (.non X) (.dia X)) hm

private lemma proves_gModal_nonAccR {w : Bool} (X : FdeModalFormula P)
    {Γ Δ Θ Λ : Multiset (FdeModalFormula P)} {H G : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w (⟨X ::ₘ Γ, Δ⟩ ::ₘ H))
    (h₂ : FdeBoxDiaProves w (⟨Θ, X ::ₘ Λ⟩ ::ₘ G)) :
    FdeBoxDiaProves w (⟨Γ, gModal .nonAcc X ::ₘ Δ⟩ ::ₘ ⟨Θ, Λ⟩ ::ₘ (H + G)) := by
  have ha := lift2 (·.andR (.non X) (.dia X)) (lift1 (·.nonR X) h₁) (lift1 (·.diaR X) h₂)
  simpa [gModal_nonAcc, Multiset.add_cons] using ha

private lemma proves_gModal_neg_nonAccL {w : Bool} (X : FdeModalFormula P)
    {Γ Δ Θ Λ : Multiset (FdeModalFormula P)} {H G : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w (⟨.neg X ::ₘ Γ, Δ⟩ ::ₘ H))
    (h₂ : FdeBoxDiaProves w (⟨Θ, .neg X ::ₘ Λ⟩ ::ₘ G)) :
    FdeBoxDiaProves w (⟨.neg (gModal .nonAcc X) ::ₘ Θ, Λ⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ (H + G)) := by
  have ha :=
    lift2 (·.negAndL (.non X) (.dia X)) (lift1 (·.negNonL X) h₂) (lift1 (·.negDiaL X) h₁)
  simpa [gModal_nonAcc, Multiset.add_comm G] using ha

private lemma proves_gModal_neg_nonAccR {w : Bool} (X : FdeModalFormula P)
    {Γ Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨0, {.neg X}⟩ ::ₘ ⟨.neg X ::ₘ Γ, Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨Γ, .neg (gModal .nonAcc X) ::ₘ Δ⟩ ::ₘ H) := by
  have h₁ := proves_swap (lift1 (·.negDiaR X) h)
  have hm := lift1 (·.merge) (lift1 (·.negNonR X) h₁)
  rw [Multiset.add_zero, Multiset.cons_add, Multiset.add_comm Δ, Multiset.singleton_add] at hm
  exact lift1 (·.negAndR (.non X) (.dia X)) hm

/-! #### Group-1 Support Dual Bridges and Group-2 `fdeAtValue` Simulation Lemmas -/

private lemma proves_neg_fdeAtSupportL {w : Bool} (I : SupportIndex) (X : FdeModalFormula P)
    {Γ Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨fdeAtSupport I.dual X ::ₘ Γ, Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨.neg (fdeAtSupport I X) ::ₘ Γ, Δ⟩ ::ₘ H) := by
  cases I with | pos => exact h | neg => exact lift1 (·.negNegL X) h

private lemma proves_neg_fdeAtSupportL_s {w : Bool} (I : SupportIndex) (X : FdeModalFormula P)
    {Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨{fdeAtSupport I.dual X}, Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨{.neg (fdeAtSupport I X)}, Δ⟩ ::ₘ H) :=
  proves_neg_fdeAtSupportL I X (Γ := 0) h

private lemma proves_neg_fdeAtSupportR {w : Bool} (I : SupportIndex) (X : FdeModalFormula P)
    {Γ Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨Γ, fdeAtSupport I.dual X ::ₘ Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨Γ, .neg (fdeAtSupport I X) ::ₘ Δ⟩ ::ₘ H) := by
  cases I with | pos => exact h | neg => exact lift1 (·.negNegR X) h

private lemma proves_neg_fdeAtSupportR_s {w : Bool} (I : SupportIndex) (X : FdeModalFormula P)
    {Γ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨Γ, {fdeAtSupport I.dual X}⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨Γ, {.neg (fdeAtSupport I X)}⟩ ::ₘ H) :=
  proves_neg_fdeAtSupportR I X (Δ := 0) h

private lemma proves_fdeAtValueL {w : Bool} (i : BelnapFour) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (gSeq (EssenceSequent.addVal i A S) ::ₘ H)) :
    FdeBoxDiaProves w (⟨fdeAtValue i (g A) ::ₘ (gSeq S).ant, (gSeq S).suc⟩ ::ₘ H) := by
  rcases S with ⟨Γ, Δ⟩
  cases i
  · simp only [EssenceSequent.addVal_f, gSeq_mk, Multiset.map_cons, fdeAtValue_f] at h ⊢
    exact lift1 (·.andL (.non (g A)) (.neg (g A))) (lift1 (·.nonL (g A)) h)
  · simp only [EssenceSequent.addVal_n, gSeq_mk, Multiset.map_cons, fdeAtValue_n] at h ⊢
    have h₁ := lift1 (·.nonL (g A)) h
    have h₂ :=
      FdeBoxDiaProves.cast (by rw [Multiset.cons_swap]) (lift1 (·.nonL (.neg (g A))) h₁)
    exact lift1 (·.andL (.non (g A)) (.non (.neg (g A)))) h₂
  · simp only [EssenceSequent.addVal_b, gSeq_mk, Multiset.map_cons, fdeAtValue_b] at h ⊢
    exact lift1 (·.andL (g A) (.neg (g A))) h
  · simp only [EssenceSequent.addVal_t, gSeq_mk, Multiset.map_cons, fdeAtValue_t] at h ⊢
    have h₁ :=
      FdeBoxDiaProves.cast (by rw [Multiset.cons_swap]) (lift1 (·.nonL (.neg (g A))) h)
    exact lift1 (·.andL (g A) (.non (.neg (g A)))) h₁

private lemma proves_neg_fdeAtValueR {w : Bool} (i : BelnapFour) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (gSeq (EssenceSequent.addVal i.confl A S) ::ₘ H)) :
    FdeBoxDiaProves w (⟨(gSeq S).ant, .neg (fdeAtValue i (g A)) ::ₘ (gSeq S).suc⟩ ::ₘ H) := by
  rcases S with ⟨Γ, Δ⟩
  cases i
  · simp only [BelnapFour.confl_f, EssenceSequent.addVal_f, gSeq_mk, Multiset.map_cons,
      fdeAtValue_f] at h ⊢
    exact lift1 (·.negAndR (.non (g A)) (.neg (g A)))
      (lift1 (·.negNonR (g A)) (lift1 (·.negNegR (g A)) h))
  · simp only [BelnapFour.confl_n, EssenceSequent.addVal_b, gSeq_mk, Multiset.map_cons,
      fdeAtValue_n] at h ⊢
    have h₁ := lift1 (·.negNegL (g A)) h
    have h₂ := lift1 (·.negNonR (g A)) (lift1 (·.negNonR (.neg (g A))) h₁)
    exact lift1 (·.negAndR (.non (g A)) (.non (.neg (g A)))) h₂
  · simp only [BelnapFour.confl_b, EssenceSequent.addVal_n, gSeq_mk, Multiset.map_cons,
      fdeAtValue_b] at h ⊢
    have h₁ := FdeBoxDiaProves.cast (by rw [Multiset.cons_swap]) (lift1 (·.negNegR (g A)) h)
    exact lift1 (·.negAndR (g A) (.neg (g A))) h₁
  · simp only [BelnapFour.confl_t, EssenceSequent.addVal_t, gSeq_mk, Multiset.map_cons,
      fdeAtValue_t] at h ⊢
    have h₁ := lift1 (·.negNonR (.neg (g A))) (lift1 (·.negNegL (g A)) h)
    have h₂ := FdeBoxDiaProves.cast (by rw [Multiset.cons_swap]) h₁
    exact lift1 (·.negAndR (g A) (.non (.neg (g A)))) h₂

private lemma proves_fdeAtValueR_split {w : Bool} (i : BelnapFour) (A : EssenceFormula P)
    (S₁ S₂ : RestallS5.Sequent (EssenceFormula P))
    {H₁ H₂ : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w (gSeq (EssenceSequent.addSigned (!i.toBoolPair.1) A S₁) ::ₘ H₁))
    (h₂ : FdeBoxDiaProves w
      (gSeq (EssenceSequent.addSigned (!i.toBoolPair.2) (.neg A) S₂) ::ₘ H₂)) :
    FdeBoxDiaProves w (⟨(gSeq S₁).ant + (gSeq S₂).ant,
      fdeAtValue i (g A) ::ₘ ((gSeq S₁).suc + (gSeq S₂).suc)⟩ ::ₘ (H₁ + H₂)) := by
  rcases S₁ with ⟨Γ₁, Δ₁⟩; rcases S₂ with ⟨Γ₂, Δ₂⟩
  cases i
  · simp only [BelnapFour.toBoolPair_f, Bool.not_false, Bool.not_true,
      EssenceSequent.addSigned_true, EssenceSequent.addSigned_false, gSeq_mk,
      Multiset.map_cons, fdeAtValue_f] at h₁ h₂ ⊢
    exact lift2 (·.andR (.non (g A)) (.neg (g A))) (lift1 (·.nonR (g A)) h₁) h₂
  · simp only [BelnapFour.toBoolPair_n, Bool.not_false, EssenceSequent.addSigned_true,
      gSeq_mk, Multiset.map_cons, fdeAtValue_n] at h₁ h₂ ⊢
    exact lift2 (·.andR (.non (g A)) (.non (.neg (g A))))
      (lift1 (·.nonR (g A)) h₁) (lift1 (·.nonR (.neg (g A))) h₂)
  · simp only [BelnapFour.toBoolPair_b, Bool.not_true, EssenceSequent.addSigned_false,
      gSeq_mk, Multiset.map_cons, fdeAtValue_b] at h₁ h₂ ⊢
    exact lift2 (·.andR (g A) (.neg (g A))) h₁ h₂
  · simp only [BelnapFour.toBoolPair_t, Bool.not_true, Bool.not_false,
      EssenceSequent.addSigned_false, EssenceSequent.addSigned_true, gSeq_mk,
      Multiset.map_cons, fdeAtValue_t] at h₁ h₂ ⊢
    exact lift2 (·.andR (g A) (.non (.neg (g A)))) h₁ (lift1 (·.nonR (.neg (g A))) h₂)

private lemma proves_fdeAtValueR_add {w : Bool} (i : BelnapFour) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w (gSeq (EssenceSequent.addSigned (!i.toBoolPair.1) A S) ::ₘ H))
    (h₂ : FdeBoxDiaProves w
      (gSeq (EssenceSequent.addSigned (!i.toBoolPair.2) (.neg A) S) ::ₘ H)) :
    FdeBoxDiaProves w (⟨(gSeq S).ant, fdeAtValue i (g A) ::ₘ (gSeq S).suc⟩ ::ₘ H) := by
  have hsp := proves_fdeAtValueR_split i A S S h₁ h₂
  have hc := proves_bin_contract (Γ₁ := (gSeq S).ant) (Γ₂ := 0) (Δ₁ := (gSeq S).suc)
    (Δ₂ := {fdeAtValue i (g A)})
    (FdeBoxDiaProves.cast (by rw [Multiset.add_zero, Multiset.add_comm _ {fdeAtValue i (g A)},
      Multiset.singleton_add]) hsp)
  exact FdeBoxDiaProves.cast
    (by rw [Multiset.add_zero, Multiset.add_comm _ {fdeAtValue i (g A)}, Multiset.singleton_add])
    hc

private lemma proves_neg_fdeAtValueL_split {w : Bool} (i : BelnapFour) (A : EssenceFormula P)
    (S₁ S₂ : RestallS5.Sequent (EssenceFormula P))
    {H₁ H₂ : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w
      (gSeq (EssenceSequent.addSigned (!i.confl.toBoolPair.1) A S₁) ::ₘ H₁))
    (h₂ : FdeBoxDiaProves w
      (gSeq (EssenceSequent.addSigned (!i.confl.toBoolPair.2) (.neg A) S₂) ::ₘ H₂)) :
    FdeBoxDiaProves w (⟨.neg (fdeAtValue i (g A)) ::ₘ ((gSeq S₁).ant + (gSeq S₂).ant),
      (gSeq S₁).suc + (gSeq S₂).suc⟩ ::ₘ (H₁ + H₂)) := by
  rcases S₁ with ⟨Γ₁, Δ₁⟩; rcases S₂ with ⟨Γ₂, Δ₂⟩
  cases i
  · simp only [BelnapFour.confl_f, BelnapFour.toBoolPair_f, Bool.not_false, Bool.not_true,
      EssenceSequent.addSigned_true, EssenceSequent.addSigned_false, gSeq_mk,
      Multiset.map_cons, fdeAtValue_f] at h₁ h₂ ⊢
    have h' := lift2 (·.negAndL (.non (g A)) (.neg (g A)))
      (lift1 (·.negNonL (g A)) h₂) (lift1 (·.negNegL (g A)) h₁)
    rwa [Multiset.add_comm (Γ₂.map g), Multiset.add_comm (Δ₂.map g), Multiset.add_comm H₂] at h'
  · simp only [BelnapFour.confl_n, BelnapFour.toBoolPair_b, Bool.not_true,
      EssenceSequent.addSigned_false, gSeq_mk, Multiset.map_cons, fdeAtValue_n] at h₁ h₂ ⊢
    have h' := lift2 (·.negAndL (.non (g A)) (.non (.neg (g A))))
      (lift1 (·.negNonL (g A)) h₂) (lift1 (·.negNonL (.neg (g A))) (lift1 (·.negNegR (g A)) h₁))
    rwa [Multiset.add_comm (Γ₂.map g), Multiset.add_comm (Δ₂.map g), Multiset.add_comm H₂] at h'
  · simp only [BelnapFour.confl_b, BelnapFour.toBoolPair_n, Bool.not_false,
      EssenceSequent.addSigned_true, gSeq_mk, Multiset.map_cons, fdeAtValue_b] at h₁ h₂ ⊢
    have h' := lift2 (·.negAndL (g A) (.neg (g A))) h₂ (lift1 (·.negNegL (g A)) h₁)
    rwa [Multiset.add_comm (Γ₂.map g), Multiset.add_comm (Δ₂.map g), Multiset.add_comm H₂] at h'
  · simp only [BelnapFour.confl_t, BelnapFour.toBoolPair_t, Bool.not_true, Bool.not_false,
      EssenceSequent.addSigned_false, EssenceSequent.addSigned_true, gSeq_mk,
      Multiset.map_cons, fdeAtValue_t] at h₁ h₂ ⊢
    have h' := lift2 (·.negAndL (g A) (.non (.neg (g A))))
      h₂ (lift1 (·.negNonL (.neg (g A))) (lift1 (·.negNegR (g A)) h₁))
    rwa [Multiset.add_comm (Γ₂.map g), Multiset.add_comm (Δ₂.map g), Multiset.add_comm H₂] at h'

private lemma proves_neg_fdeAtValueL_add {w : Bool} (i : BelnapFour) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w
      (gSeq (EssenceSequent.addSigned (!i.confl.toBoolPair.1) A S) ::ₘ H))
    (h₂ : FdeBoxDiaProves w
      (gSeq (EssenceSequent.addSigned (!i.confl.toBoolPair.2) (.neg A) S) ::ₘ H)) :
    FdeBoxDiaProves w (⟨.neg (fdeAtValue i (g A)) ::ₘ (gSeq S).ant, (gSeq S).suc⟩ ::ₘ H) := by
  have hsp := proves_neg_fdeAtValueL_split i A S S h₁ h₂
  have hsp' : FdeBoxDiaProves w
      (⟨(gSeq S).ant + (gSeq S).ant + {(fdeAtValue i (g A)).neg},
        (gSeq S).suc + (gSeq S).suc + 0⟩ ::ₘ (H + H)) :=
    FdeBoxDiaProves.cast (by
      rw [Multiset.add_zero, Multiset.add_comm _ {(fdeAtValue i (g A)).neg},
        Multiset.singleton_add]) hsp
  have hc := proves_bin_contract (Γ₁ := (gSeq S).ant) (Γ₂ := {(fdeAtValue i (g A)).neg})
    (Δ₁ := (gSeq S).suc) (Δ₂ := 0) hsp'
  exact FdeBoxDiaProves.cast (by
    rw [Multiset.add_zero, Multiset.add_comm _ {(fdeAtValue i (g A)).neg},
      Multiset.singleton_add]) hc

private lemma proves_contract_two_tail {w : Bool}
    (S₂ S₁ : RestallS5.Sequent (FdeModalFormula P))
    {H G : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (S₂ ::ₘ (S₁ ::ₘ H + S₁ ::ₘ G))) :
    FdeBoxDiaProves w (S₂ ::ₘ S₁ ::ₘ (H + G)) := by
  have h' : FdeBoxDiaProves w (S₁ ::ₘ S₁ ::ₘ (S₂ ::ₘ (H + G))) := by
    simpa [Multiset.cons_swap, Multiset.add_cons, Multiset.cons_add] using h
  exact proves_swap (FdeBoxDiaProves.ec h')

private lemma proves_g2_oneB_ant {w : Bool} (S₁ : RestallS5.Sequent (FdeModalFormula P))
    (F : FdeModalFormula P) {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨F ::ₘ (S₁.ant + S₁.ant), S₁.suc + S₁.suc⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨F ::ₘ S₁.ant, S₁.suc⟩ ::ₘ H) := by
  have h₁ : FdeBoxDiaProves w (⟨S₁.ant + S₁.ant + {F}, S₁.suc + S₁.suc + 0⟩ ::ₘ H) := by
    simpa [Multiset.add_comm (S₁.ant + S₁.ant), Multiset.singleton_add, Multiset.add_zero] using h
  have h₂ := FdeBoxDiaProves.icR_add S₁.suc (FdeBoxDiaProves.icL_add S₁.ant h₁)
  simpa [Multiset.add_comm S₁.ant, Multiset.singleton_add, Multiset.add_zero] using h₂

private lemma proves_g2_oneB_suc {w : Bool} (S₁ : RestallS5.Sequent (FdeModalFormula P))
    (F : FdeModalFormula P) {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨S₁.ant + S₁.ant, F ::ₘ (S₁.suc + S₁.suc)⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨S₁.ant, F ::ₘ S₁.suc⟩ ::ₘ H) := by
  have h₁ : FdeBoxDiaProves w (⟨S₁.ant + S₁.ant + 0, S₁.suc + S₁.suc + {F}⟩ ::ₘ H) := by
    simpa [Multiset.add_zero, Multiset.add_comm (S₁.suc + S₁.suc), Multiset.singleton_add] using h
  have h₂ := FdeBoxDiaProves.icR_add S₁.suc (FdeBoxDiaProves.icL_add S₁.ant h₁)
  simpa [Multiset.add_zero, Multiset.add_comm S₁.suc, Multiset.singleton_add] using h₂

private theorem gHc (Γ Δ : Multiset (EssenceFormula P))
    (H : RestallS5.Hypersequent (EssenceFormula P)) :
    gHyper (⟨Γ, Δ⟩ ::ₘ H) = ⟨Γ.map g, Δ.map g⟩ ::ₘ gHyper H := by
  rw [gHyper_cons, gSeq_mk]

private lemma wsynt4to4_left_deriv {w : Bool} {H : RestallS5.Hypersequent (EssenceFormula P)}
    (d : FdeEssenceDeriv w H) : FdeBoxDiaProves w (gHyper H) := by
  induction d with
  | ax p => simpa [gHyper_eq_map] using fdeBoxDiaProves_iff.mpr ⟨.ax p⟩
  | axNeg p => simpa [gHyper_eq_map] using fdeBoxDiaProves_iff.mpr ⟨.axNeg p⟩
  | ew H₂ _ ih => rw [gHyper_add]; exact lift1 (·.ew (gHyper H₂)) ih
  | icL A _ ih => simp only [gHc, Multiset.map_cons] at ih ⊢; exact lift1 (·.icL (g A)) ih
  | icR A _ ih => simp only [gHc, Multiset.map_cons] at ih ⊢; exact lift1 (·.icR (g A)) ih
  | cut hcut A _ _ ih₁ ih₂ =>
    simp only [gHc, gHyper_add, Multiset.map_cons, Multiset.map_add] at ih₁ ih₂ ⊢
    exact lift2 (·.cut hcut (g A) ·) ih₁ ih₂
  | merge _ ih => simp only [gHc, Multiset.map_add] at ih ⊢; exact lift1 (·.merge) ih
  | nonL A _ ih =>
    simp only [gHc, Multiset.map_cons, g_non] at ih ⊢; exact lift1 (·.nonL (g A)) ih
  | nonR A _ ih =>
    simp only [gHc, Multiset.map_cons, g_non] at ih ⊢; exact lift1 (·.nonR (g A)) ih
  | andL A B _ ih =>
    simp only [gHc, Multiset.map_cons, g_and] at ih ⊢; exact lift1 (·.andL (g A) (g B)) ih
  | andR A B _ _ ih₁ ih₂ =>
    simp only [gHc, gHyper_add, Multiset.map_cons, Multiset.map_add, g_and] at ih₁ ih₂ ⊢
    exact lift2 (·.andR (g A) (g B)) ih₁ ih₂
  | orL A B _ _ ih₁ ih₂ =>
    simp only [gHc, gHyper_add, Multiset.map_cons, Multiset.map_add, g_or] at ih₁ ih₂ ⊢
    exact lift2 (·.orL (g A) (g B)) ih₁ ih₂
  | orR A B _ ih =>
    simp only [gHc, Multiset.map_cons, g_or] at ih ⊢; exact lift1 (·.orR (g A) (g B)) ih
  | impL A B _ _ ih₁ ih₂ =>
    simp only [gHc, gHyper_add, Multiset.map_cons, Multiset.map_add, g_imp] at ih₁ ih₂ ⊢
    exact lift2 (·.impL (g A) (g B)) ih₁ ih₂
  | impR A B _ ih =>
    simp only [gHc, Multiset.map_cons, g_imp] at ih ⊢; exact lift1 (·.impR (g A) (g B)) ih
  | negAndL A B _ _ ih₁ ih₂ =>
    simp only [gHc, gHyper_add, Multiset.map_cons, Multiset.map_add, g_neg, g_and] at ih₁ ih₂ ⊢
    exact lift2 (·.negAndL (g A) (g B)) ih₁ ih₂
  | negAndR A B _ ih =>
    simp only [gHc, Multiset.map_cons, g_neg, g_and] at ih ⊢
    exact lift1 (·.negAndR (g A) (g B)) ih
  | negOrL A B _ ih =>
    simp only [gHc, Multiset.map_cons, g_neg, g_or] at ih ⊢
    exact lift1 (·.negOrL (g A) (g B)) ih
  | negOrR A B _ _ ih₁ ih₂ =>
    simp only [gHc, gHyper_add, Multiset.map_cons, Multiset.map_add, g_neg, g_or] at ih₁ ih₂ ⊢
    exact lift2 (·.negOrR (g A) (g B)) ih₁ ih₂
  | negImpL A B _ ih =>
    simp only [gHc, Multiset.map_cons, g_neg, g_imp] at ih ⊢
    exact lift1 (·.negImpL (g A) (g B)) ih
  | negImpR A B _ _ ih₁ ih₂ =>
    simp only [gHc, gHyper_add, Multiset.map_cons, Multiset.map_add, g_neg, g_imp] at ih₁ ih₂ ⊢
    exact lift2 (·.negImpR (g A) (g B)) ih₁ ih₂
  | negNegL A _ ih =>
    simp only [gHc, Multiset.map_cons, g_neg] at ih ⊢; exact lift1 (·.negNegL (g A)) ih
  | negNegR A _ ih =>
    simp only [gHc, Multiset.map_cons, g_neg] at ih ⊢; exact lift1 (·.negNegR (g A)) ih
  | negNonL A _ ih =>
    simp only [gHc, Multiset.map_cons, g_neg, g_non] at ih ⊢; exact lift1 (·.negNonL (g A)) ih
  | negNonR A _ ih =>
    simp only [gHc, Multiset.map_cons, g_neg, g_non] at ih ⊢; exact lift1 (·.negNonR (g A)) ih
  | essIL I A _ _ ih₁ ih₂ =>
    simp only [gHc, gHyper_add, Multiset.map_cons, g_modalI, g_atSupport] at ih₁ ih₂ ⊢
    exact proves_gModal_essL _ ih₁ ih₂
  | essIR I A _ ih =>
    simp only [gHc, Multiset.map_zero, Multiset.map_singleton, Multiset.map_cons, g_atSupport,
      g_modalI] at ih ⊢
    exact proves_gModal_essR _ ih
  | negEssIL I A _ ih =>
    simp only [gHc, Multiset.map_singleton, Multiset.map_zero, Multiset.map_cons, g_atSupport,
      g_neg, g_modalI] at ih ⊢
    exact proves_gModal_neg_essL _ (proves_neg_fdeAtSupportL_s I (g A) ih)
  | negEssIR I A _ _ ih₁ ih₂ =>
    simp only [gHc, gHyper_add, Multiset.map_cons, g_neg, g_modalI, g_atSupport] at ih₁ ih₂ ⊢
    exact proves_gModal_neg_essR _ (proves_neg_fdeAtSupportR I (g A) ih₁) ih₂
  | nonEssIL I A _ _ ih₁ ih₂ =>
    simp only [gHc, gHyper_add, Multiset.map_cons, g_modalI, g_atSupport] at ih₁ ih₂ ⊢
    exact proves_gModal_nonEssL _ ih₁ ih₂
  | nonEssIR I A _ ih =>
    simp only [gHc, Multiset.map_cons, Multiset.map_singleton, Multiset.map_zero, g_atSupport,
      g_modalI] at ih ⊢
    exact proves_gModal_nonEssR _ ih
  | negNonEssIL I A _ ih =>
    simp only [gHc, Multiset.map_zero, Multiset.map_singleton, Multiset.map_cons, g_atSupport,
      g_neg, g_modalI] at ih ⊢
    exact proves_gModal_neg_nonEssL _ (proves_neg_fdeAtSupportR_s I (g A) ih)
  | negNonEssIR I A _ _ ih₁ ih₂ =>
    simp only [gHc, gHyper_add, Multiset.map_cons, g_neg, g_modalI, g_atSupport] at ih₁ ih₂ ⊢
    exact proves_gModal_neg_nonEssR _ ih₁ (proves_neg_fdeAtSupportL I (g A) ih₂)
  | accIL I A _ ih =>
    simp only [gHc, Multiset.map_zero, Multiset.map_singleton, Multiset.map_cons, g_atSupport,
      g_modalI] at ih ⊢
    exact proves_gModal_accL _ ih
  | accIR I A _ _ ih₁ ih₂ =>
    simp only [gHc, gHyper_add, Multiset.map_cons, g_modalI, g_atSupport] at ih₁ ih₂ ⊢
    exact proves_gModal_accR _ ih₁ ih₂
  | negAccIL I A _ _ ih₁ ih₂ =>
    simp only [gHc, gHyper_add, Multiset.map_cons, g_neg, g_modalI, g_atSupport] at ih₁ ih₂ ⊢
    exact proves_gModal_neg_accL _
      (proves_neg_fdeAtSupportL I (g A) ih₁) (proves_neg_fdeAtSupportR I (g A) ih₂)
  | negAccIR I A _ ih =>
    simp only [gHc, Multiset.map_singleton, Multiset.map_zero, Multiset.map_cons, g_atSupport,
      g_neg, g_modalI] at ih ⊢
    have h₁ := proves_swap (proves_neg_fdeAtSupportL_s I (g A) ih)
    exact proves_gModal_neg_accR _ (proves_swap (proves_neg_fdeAtSupportR I (g A) h₁))
  | nonAccIL I A _ ih =>
    simp only [gHc, Multiset.map_cons, Multiset.map_singleton, Multiset.map_zero, g_atSupport,
      g_modalI] at ih ⊢
    exact proves_gModal_nonAccL _ ih
  | nonAccIR I A _ _ ih₁ ih₂ =>
    simp only [gHc, gHyper_add, Multiset.map_cons, g_modalI, g_atSupport] at ih₁ ih₂ ⊢
    exact proves_gModal_nonAccR _ ih₁ ih₂
  | negNonAccIL I A _ _ ih₁ ih₂ =>
    simp only [gHc, gHyper_add, Multiset.map_cons, g_neg, g_modalI, g_atSupport] at ih₁ ih₂ ⊢
    exact proves_gModal_neg_nonAccL _
      (proves_neg_fdeAtSupportL I (g A) ih₁) (proves_neg_fdeAtSupportR I (g A) ih₂)
  | negNonAccIR I A _ ih =>
    simp only [gHc, Multiset.map_zero, Multiset.map_singleton, Multiset.map_cons, g_atSupport,
      g_neg, g_modalI] at ih ⊢
    have h₁ := proves_swap (proves_neg_fdeAtSupportR_s I (g A) ih)
    exact proves_gModal_neg_nonAccR _ (proves_swap (proves_neg_fdeAtSupportL I (g A) h₁))
  | @essFourL i A S₁ S₂ H G _ _ _ ih₁ ih₂ ih₃ =>
    rw [gHyper_cons] at ih₁ ih₂ ih₃
    simpa [gModal, gSeq_apply] using proves_gModal_essL (fdeAtValue i (g A))
      (proves_fdeAtValueL i A S₁ ih₁) (proves_fdeAtValueR_add i A S₂ ih₂ ih₃)
  | @essFourR i A S₁ H G _ _ ih₁ ih₂ =>
    rw [gHyper_cons, gHyper_cons] at ih₁ ih₂
    have h₁ := proves_swap (proves_fdeAtValueL i A S₁ (proves_swap ih₁))
    have h₂ := proves_swap (proves_fdeAtValueL i A S₁ (proves_swap ih₂))
    have hcon := proves_contract_two_tail ⟨0, {fdeAtValue i (g A)}⟩
      ⟨fdeAtValue i (g A) ::ₘ (gSeq S₁).ant, (gSeq S₁).suc⟩
      (proves_fdeAtValueR_split i A ⟨0, 0⟩ ⟨0, 0⟩ h₁ h₂)
    simpa [gModal] using proves_gModal_essR (fdeAtValue i (g A)) hcon
  | @negEssFourL i A S₁ H G _ _ ih₁ ih₂ =>
    rw [gHyper_cons, gHyper_cons] at ih₁ ih₂
    have h₁ := proves_swap (proves_fdeAtValueL i A S₁ (proves_swap ih₁))
    have h₂ := proves_swap (proves_fdeAtValueL i A S₁ (proves_swap ih₂))
    have hcon := proves_contract_two_tail ⟨{.neg (fdeAtValue i (g A))}, 0⟩
      ⟨fdeAtValue i (g A) ::ₘ (gSeq S₁).ant, (gSeq S₁).suc⟩
      (proves_neg_fdeAtValueL_split i A ⟨0, 0⟩ ⟨0, 0⟩ h₁ h₂)
    simpa [gModal] using proves_gModal_neg_essL (fdeAtValue i (g A)) hcon
  | @negEssFourR i A S₁ S₂ H G _ _ _ ih₁ ih₂ ih₃ =>
    rw [gHyper_cons] at ih₁ ih₂ ih₃
    simpa [gModal, gSeq_apply] using proves_gModal_neg_essR (fdeAtValue i (g A))
      (proves_neg_fdeAtValueR i A S₁ ih₁) (proves_fdeAtValueR_add i A S₂ ih₂ ih₃)
  | @nonEssFourL i A S₁ S₂ H G _ _ _ ih₁ ih₂ ih₃ =>
    rw [gHyper_cons] at ih₁ ih₂ ih₃
    simpa [gModal, gSeq_apply] using proves_gModal_nonEssL (fdeAtValue i (g A))
      (proves_fdeAtValueL i A S₁ ih₁) (proves_fdeAtValueR_add i A S₂ ih₂ ih₃)
  | @nonEssFourR i A S₁ H G _ _ ih₁ ih₂ =>
    rw [gHyper_cons, gHyper_cons] at ih₁ ih₂
    have h₁ := proves_swap (proves_fdeAtValueL i A ⟨0, 0⟩ (proves_swap ih₁))
    have h₂ := proves_swap (proves_fdeAtValueL i A ⟨0, 0⟩ (proves_swap ih₂))
    have hm := proves_gModal_nonEssR (fdeAtValue i (g A))
      (proves_contract_two_tail _ ⟨{fdeAtValue i (g A)}, 0⟩
        (proves_fdeAtValueR_split i A S₁ S₁ h₁ h₂))
    simpa [gModal] using proves_g2_oneB_suc (gSeq S₁) (gModal .nonEss (fdeAtValue i (g A))) hm
  | @negNonEssFourL i A S₁ H G _ _ ih₁ ih₂ =>
    rw [gHyper_cons, gHyper_cons] at ih₁ ih₂
    have h₁ := proves_swap (proves_neg_fdeAtValueR i A ⟨0, 0⟩ (proves_swap ih₁))
    have h₂ := proves_swap (proves_neg_fdeAtValueR i A ⟨0, 0⟩ (proves_swap ih₂))
    have hm := proves_gModal_neg_nonEssL (fdeAtValue i (g A))
      (proves_swap (proves_contract_two_tail _ ⟨0, {.neg (fdeAtValue i (g A))}⟩
        (proves_fdeAtValueR_split i A S₁ S₁ h₁ h₂)))
    simpa [gModal] using
      proves_g2_oneB_ant (gSeq S₁) (.neg (gModal .nonEss (fdeAtValue i (g A)))) hm
  | @negNonEssFourR i A S₁ S₂ H G _ _ _ ih₁ ih₂ ih₃ =>
    rw [gHyper_cons] at ih₁ ih₂ ih₃
    simpa [gModal, gSeq_apply] using proves_gModal_neg_nonEssR (fdeAtValue i (g A))
      (proves_fdeAtValueL i A S₁ ih₁) (proves_neg_fdeAtValueL_add i A S₂ ih₂ ih₃)
  | @accFourL i A S₁ H G _ _ ih₁ ih₂ =>
    rw [gHyper_cons, gHyper_cons] at ih₁ ih₂
    have h₁ := proves_swap (proves_fdeAtValueL i A S₁ (proves_swap ih₁))
    have h₂ := proves_swap (proves_fdeAtValueL i A S₁ (proves_swap ih₂))
    have hcon := proves_contract_two_tail ⟨0, {fdeAtValue i (g A)}⟩
      ⟨fdeAtValue i (g A) ::ₘ (gSeq S₁).ant, (gSeq S₁).suc⟩
      (proves_fdeAtValueR_split i A ⟨0, 0⟩ ⟨0, 0⟩ h₁ h₂)
    simpa [gModal] using proves_gModal_accL (fdeAtValue i (g A)) hcon
  | @accFourR i A S₁ S₂ H G _ _ _ ih₁ ih₂ ih₃ =>
    rw [gHyper_cons] at ih₁ ih₂ ih₃
    simpa [gModal, gSeq_apply] using proves_gModal_accR (fdeAtValue i (g A))
      (proves_fdeAtValueL i A S₁ ih₁) (proves_fdeAtValueR_add i A S₂ ih₂ ih₃)
  | @negAccFourL i A S₁ S₂ H G _ _ _ ih₁ ih₂ ih₃ =>
    rw [gHyper_cons] at ih₁ ih₂ ih₃
    simpa [gModal, gSeq_apply, Multiset.add_comm (gHyper G)] using
      proves_gModal_neg_accL (fdeAtValue i (g A))
        (proves_neg_fdeAtValueL_add i A S₂ ih₂ ih₃) (proves_neg_fdeAtValueR i A S₁ ih₁)
  | @negAccFourR i A S₁ H G _ _ ih₁ ih₂ =>
    rw [gHyper_cons, gHyper_cons] at ih₁ ih₂
    have h₁ := proves_swap (proves_neg_fdeAtValueR i A S₁ (proves_swap ih₁))
    have h₂ := proves_swap (proves_neg_fdeAtValueR i A S₁ (proves_swap ih₂))
    have hcon := proves_contract_two_tail ⟨{.neg (fdeAtValue i (g A))}, 0⟩
      ⟨(gSeq S₁).ant, .neg (fdeAtValue i (g A)) ::ₘ (gSeq S₁).suc⟩
      (proves_neg_fdeAtValueL_split i A ⟨0, 0⟩ ⟨0, 0⟩ h₁ h₂)
    simpa [gModal] using proves_gModal_neg_accR (fdeAtValue i (g A)) hcon
  | @nonAccFourL i A S₁ H G _ _ ih₁ ih₂ =>
    rw [gHyper_cons, gHyper_cons] at ih₁ ih₂
    have h₁ := proves_swap (proves_fdeAtValueL i A ⟨0, 0⟩ (proves_swap ih₁))
    have h₂ := proves_swap (proves_fdeAtValueL i A ⟨0, 0⟩ (proves_swap ih₂))
    have hm := proves_gModal_nonAccL (fdeAtValue i (g A))
      (proves_contract_two_tail _ ⟨{fdeAtValue i (g A)}, 0⟩
        (proves_fdeAtValueR_split i A S₁ S₁ h₁ h₂))
    simpa [gModal] using proves_g2_oneB_ant (gSeq S₁) (gModal .nonAcc (fdeAtValue i (g A))) hm
  | @nonAccFourR i A S₁ S₂ H G _ _ _ ih₁ ih₂ ih₃ =>
    rw [gHyper_cons] at ih₁ ih₂ ih₃
    simpa [gModal, gSeq_apply] using proves_gModal_nonAccR (fdeAtValue i (g A))
      (proves_fdeAtValueL i A S₁ ih₁) (proves_fdeAtValueR_add i A S₂ ih₂ ih₃)
  | @negNonAccFourL i A S₁ S₂ H G _ _ _ ih₁ ih₂ ih₃ =>
    rw [gHyper_cons] at ih₁ ih₂ ih₃
    simpa [gModal, gSeq_apply, Multiset.add_comm (gHyper G)] using
      proves_gModal_neg_nonAccL (fdeAtValue i (g A))
        (proves_neg_fdeAtValueL_add i A S₂ ih₂ ih₃) (proves_neg_fdeAtValueR i A S₁ ih₁)
  | @negNonAccFourR i A S₁ H G _ _ ih₁ ih₂ =>
    rw [gHyper_cons, gHyper_cons] at ih₁ ih₂
    have h₁ := proves_swap (proves_neg_fdeAtValueR i A ⟨0, 0⟩ (proves_swap ih₁))
    have h₂ := proves_swap (proves_neg_fdeAtValueR i A ⟨0, 0⟩ (proves_swap ih₂))
    have hm := proves_gModal_neg_nonAccR (fdeAtValue i (g A))
      (proves_swap (proves_contract_two_tail _ ⟨0, {.neg (fdeAtValue i (g A))}⟩
        (proves_neg_fdeAtValueL_split i A S₁ S₁ h₁ h₂)))
    simpa [gModal] using
      proves_g2_oneB_suc (gSeq S₁) (.neg (gModal .nonAcc (fdeAtValue i (g A)))) hm

/-- Weak syntactical embedding, forward direction (`WSynt4to4`, part 1): every derivation in
$\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ translates constructively into a derivation of
`gHyper H` in $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ across all propositional, structural,
Group-1, and Group-2 rules. -/
theorem wsynt4to4_left {w : Bool} {H : RestallS5.Hypersequent (EssenceFormula P)}
    (h : FdeEssenceProves w H) : FdeBoxDiaProves w (gHyper H) :=
  let ⟨d⟩ := fdeEssenceProves_iff.mp h
  wsynt4to4_left_deriv d

/-- Weak syntactical embedding, backward direction (`WSynt4to4`, part 2): cut-free provability of
`gHyper H` in $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ implies cut-free provability of `H`
in $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$. -/
theorem wsynt4to4_right {H : RestallS5.Hypersequent (EssenceFormula P)}
    (h : FdeBoxDiaProves false (gHyper H)) : FdeEssenceProves false H :=
  ((sem4to4_hyper H).mpr h.sound).cutFreeProves

/-- Strong syntactical embedding (`Synt4to4`): provability in
$\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ (both with cut `w = true` and cut-free `w = false`)
is equivalent to provability of `gHyper H` in $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$. -/
theorem synt4to4 (w : Bool) (H : RestallS5.Hypersequent (EssenceFormula P)) :
    FdeEssenceProves w H ↔ FdeBoxDiaProves w (gHyper H) := by
  refine ⟨wsynt4to4_left, fun h ↦ ?_⟩
  cases w with
  | false => exact wsynt4to4_right h
  | true => exact (wsynt4to4_right h.cut_admissible).weakenCut

/-- Syntactical embedding with cut (`Synt4to4`, with-cut case). -/
theorem synt4to4_withCut (H : RestallS5.Hypersequent (EssenceFormula P)) :
    FdeEssenceProves true H ↔ FdeBoxDiaProves true (gHyper H) :=
  synt4to4 true H

/-- Cut-free syntactical embedding (`Synt4to4`, cut-free case). -/
theorem synt4to4_cutFree (H : RestallS5.Hypersequent (EssenceFormula P)) :
    FdeEssenceProves false H ↔ FdeBoxDiaProves false (gHyper H) :=
  synt4to4 false H

/-- Cut admissibility for $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ via embedding (`CutAdm2`):
every derivation with cut reduces via `synt4to4` and `FdeBoxDiaProves.cut_admissible` to a
cut-free derivation. -/
theorem cutAdm2_via_embedding {H : RestallS5.Hypersequent (EssenceFormula P)}
    (h : FdeEssenceProves true H) : FdeEssenceProves false H :=
  (synt4to4_cutFree H).mpr ((synt4to4_withCut H).mp h).cut_admissible

/-- Equivalence of provability with cut and cut-free provability in
$\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ (`FdeEssenceProves.cut_admissible` /
`cutAdm2_via_embedding`). -/
theorem fdeEssenceProves_withCut_iff_cutFree (H : RestallS5.Hypersequent (EssenceFormula P)) :
    FdeEssenceProves true H ↔ FdeEssenceProves false H :=
  ⟨FdeEssenceProves.cut_admissible, FdeEssenceProves.weakenCut⟩

end SyntacticEmbedding

/-! ### Soundness, Completeness via Embedding (`FDES5EASoundCompl`), Universe Invariance, and
Decidability (`Decidability`) -/

section CompletenessAndDecidability

variable {P : Type u}

/-- Soundness and completeness of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ for hypersequents
via the embedding into $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ (`FDES5EASoundCompl`),
parametrized by `w : Bool`. -/
theorem fdeEssence_proves_iff_valid_via_embedding (w : Bool)
    (H : RestallS5.Hypersequent (EssenceFormula P)) :
    FdeEssenceProves w H ↔ EssenceFormula.Hyper.Valid H :=
  (synt4to4 w H).trans ((fdeBoxDia_proves_iff_valid w (gHyper H)).trans (sem4to4_hyper H).symm)

/-- Cut-free soundness and completeness of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ for
hypersequents via embedding. -/
theorem fdeEssence_cutFree_proves_iff_valid_via_embedding
    (H : RestallS5.Hypersequent (EssenceFormula P)) :
    FdeEssenceProves false H ↔ EssenceFormula.Hyper.Valid H :=
  fdeEssence_proves_iff_valid_via_embedding false H

/-- Soundness and completeness with cut of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ for
hypersequents via embedding. -/
theorem fdeEssence_withCut_proves_iff_valid_via_embedding
    (H : RestallS5.Hypersequent (EssenceFormula P)) :
    FdeEssenceProves true H ↔ EssenceFormula.Hyper.Valid H :=
  fdeEssence_proves_iff_valid_via_embedding true H

/-- Soundness and completeness of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ for single
formulas via the embedding into $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$
(`FDES5EASoundCompl`), parametrized by `w : Bool`. -/
theorem fdeEssence_sound_and_complete_via_embedding (w : Bool) (A : EssenceFormula P) :
    FdeEssenceProves w ({⟨0, {A}⟩} : RestallS5.Hypersequent (EssenceFormula P)) ↔ A.Valid :=
  (fdeEssence_proves_iff_valid_via_embedding w {⟨0, {A}⟩}).trans
    (EssenceFormula.valid_iff_hyper_valid A).symm

/-- Cut-free soundness and completeness of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ for
single formulas via embedding. -/
theorem fdeEssence_cutFree_sound_and_complete_via_embedding (A : EssenceFormula P) :
    FdeEssenceProves false ({⟨0, {A}⟩} : RestallS5.Hypersequent (EssenceFormula P)) ↔ A.Valid :=
  fdeEssence_sound_and_complete_via_embedding false A

/-- Soundness and completeness with cut of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ for
single formulas via embedding. -/
theorem fdeEssence_withCut_sound_and_complete_via_embedding (A : EssenceFormula P) :
    FdeEssenceProves true ({⟨0, {A}⟩} : RestallS5.Hypersequent (EssenceFormula P)) ↔ A.Valid :=
  fdeEssence_sound_and_complete_via_embedding true A

/-- Universe invariance of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ hypersequent validity
across arbitrary world universes `Type w`. -/
theorem fdeEssence_valid_iff_forall_univ (H : RestallS5.Hypersequent (EssenceFormula P)) :
    EssenceFormula.Hyper.Valid H ↔
      ∀ (W : Type w) [Nonempty W] (val : P → W → BelnapFour),
        EssenceFormula.Hyper.HoldsIn val H := by
  constructor
  · intro h W _ val
    have hfde : FdeModalFormula.Hyper.Valid (gHyper H) := (sem4to4_hyper H).mp h
    exact (essenceHyper_holdsIn_iff_fdeBoxDia val H).mpr
      ((fdeBoxDia_valid_iff_forall_univ.{u, w} (gHyper H)).mp hfde W val)
  · intro h
    refine (sem4to4_hyper H).mpr
      ((fdeBoxDia_valid_iff_forall_univ.{u, w} (gHyper H)).mpr fun W _ val ↦ ?_)
    exact (essenceHyper_holdsIn_iff_fdeBoxDia val H).mp (h W val)

/-- Universe invariance of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ single-formula validity
across arbitrary world universes `Type w`. -/
theorem fdeEssence_formula_valid_iff_forall_univ (A : EssenceFormula P) :
    A.Valid ↔
      ∀ (W : Type w) [Nonempty W] (val : P → W → BelnapFour) (x : W),
        (A.eval val x).IsDesignated := by
  rw [EssenceFormula.valid_iff_hyper_valid, fdeEssence_valid_iff_forall_univ.{u, w}]
  simp

section Decidability

variable [DecidableEq P]

/-- Computable decision procedure for $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ hypersequent
validity via Petrukhin's embedding `gHyper` and `decideFdeBoxDiaHyper`. -/
def decideFdeEssenceHyper (H : RestallS5.Hypersequent (EssenceFormula P)) : Bool :=
  decideFdeBoxDiaHyper (gHyper H)

/-- Computable decision procedure for $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ formula
validity via Petrukhin's embedding `g` and `decideFdeBoxDiaFormula`. -/
def decideFdeEssenceFormula (A : EssenceFormula P) : Bool :=
  decideFdeBoxDiaFormula (g A)

/-- Definitional equation for `decideFdeEssenceHyper`. -/
theorem decideFdeEssenceHyper_def (H : RestallS5.Hypersequent (EssenceFormula P)) :
    decideFdeEssenceHyper H = decideFdeBoxDiaHyper (gHyper H) := by rfl

/-- Definitional equation for `decideFdeEssenceFormula`. -/
theorem decideFdeEssenceFormula_def (A : EssenceFormula P) :
    decideFdeEssenceFormula A = decideFdeBoxDiaFormula (g A) := by rfl

/-- Correctness of `decideFdeEssenceHyper` with respect to `EssenceFormula.Hyper.Valid`. -/
theorem decideFdeEssenceHyper_eq_true_iff (H : RestallS5.Hypersequent (EssenceFormula P)) :
    decideFdeEssenceHyper H = true ↔ EssenceFormula.Hyper.Valid H := by
  rw [decideFdeEssenceHyper_def, decideFdeBoxDiaHyper_eq_true_iff, sem4to4_hyper]

/-- Correctness of `decideFdeEssenceFormula` with respect to `EssenceFormula.Valid`. -/
theorem decideFdeEssenceFormula_eq_true_iff (A : EssenceFormula P) :
    decideFdeEssenceFormula A = true ↔ A.Valid := by
  rw [decideFdeEssenceFormula_def, decideFdeBoxDiaFormula_eq_true_iff, sem4to4]

/-- Computable decidability of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ hypersequent
validity. -/
instance instDecidableFdeEssenceHyperValid (H : RestallS5.Hypersequent (EssenceFormula P)) :
    Decidable (EssenceFormula.Hyper.Valid H) :=
  decidable_of_iff (decideFdeEssenceHyper H = true) (decideFdeEssenceHyper_eq_true_iff H)

/-- Computable decidability of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ formula validity. -/
instance instDecidableFdeEssenceFormulaValid (A : EssenceFormula P) : Decidable A.Valid :=
  decidable_of_iff (decideFdeEssenceFormula A = true) (decideFdeEssenceFormula_eq_true_iff A)

/-- Computable decidability of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ hypersequent
provability (with or without cut). -/
instance instDecidableFdeEssenceProves (w : Bool)
    (H : RestallS5.Hypersequent (EssenceFormula P)) : Decidable (FdeEssenceProves w H) :=
  decidable_of_iff (EssenceFormula.Hyper.Valid H)
    (fdeEssence_proves_iff_valid_via_embedding w H).symm

/-- Computable decidability of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ single-formula
provability (with or without cut). -/
instance instDecidableFdeEssenceFormulaProves (w : Bool) (A : EssenceFormula P) :
    Decidable (FdeEssenceProves w ({⟨0, {A}⟩} : RestallS5.Hypersequent (EssenceFormula P))) :=
  decidable_of_iff A.Valid (fdeEssence_sound_and_complete_via_embedding w A).symm

end Decidability

end CompletenessAndDecidability

/-! ### Non-Vacuity Witnesses -/

section Examples

variable {P : Type u}

/-- Non-tautology witness: De Morgan excluded middle `p ∨ ¬p` is not valid in
$\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$. -/
theorem essence_not_valid_lem (p : P) :
    ¬ EssenceFormula.Valid (.or (.var p) (.neg (.var p))) := by
  intro hv
  rw [EssenceFormula.valid_iff] at hv
  have hn := hv (ULift.{u} Unit) (fun _ _ ↦ .n) ⟨()⟩
  rw [EssenceFormula.isDesignated_or_iff, EssenceFormula.isDesignated_neg_iff,
    EssenceFormula.eval_var] at hn
  rcases hn with hd | hf
  · exact absurd hd (by decide)
  · exact absurd hf BelnapFour.not_isFalsified_n

/-- Boolean excluded middle holds for every essence/accident modal formula
`⋆_I A ∨ ~⋆_I A` and `⋆_i A ∨ ~⋆_i A`. -/
theorem essence_valid_modalI_boolean_lem (k : ModalKind) (I : SupportIndex)
    (A : EssenceFormula P) :
    EssenceFormula.Valid (.or (.modalI k I A) (.non (.modalI k I A))) := by
  rw [EssenceFormula.valid_iff]
  intro W _ val w
  rw [EssenceFormula.isDesignated_or_iff, EssenceFormula.isDesignated_non_iff]
  exact Classical.em _

/-- Valid accidental support law: `•_T A → A` is $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$-valid
and cut-free derivable. -/
theorem essence_valid_acc_pos_imp_self (A : EssenceFormula P) :
    EssenceFormula.Valid (.imp (.modalI .acc .pos A) A) := by
  rw [EssenceFormula.valid_iff]
  intro W _ val w
  rw [EssenceFormula.isDesignated_imp_iff, EssenceFormula.isDesignated_modalI_acc_iff,
    SupportIndex.holds_pos]
  exact fun h ↦ h.1

/-- Cut-free derivability of `•_T A → A` in $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$. -/
theorem essence_proves_acc_pos_imp_self (A : EssenceFormula P) :
    FdeEssenceProves false
      ({⟨0, {.imp (.modalI .acc .pos A) A}⟩} : RestallS5.Hypersequent (EssenceFormula P)) :=
  (fdeEssence_cutFree_sound_and_complete_via_embedding _).mpr (essence_valid_acc_pos_imp_self A)

/-- Valid essence-accident incompatibility law: `•_T A → ~∘_T A` is valid. -/
theorem essence_valid_acc_imp_non_ess (A : EssenceFormula P) :
    EssenceFormula.Valid (.imp (.modalI .acc .pos A) (.non (.modalI .ess .pos A))) := by
  rw [EssenceFormula.valid_iff]
  intro W _ val w
  rw [EssenceFormula.isDesignated_imp_iff, EssenceFormula.isDesignated_modalI_acc_iff,
    EssenceFormula.isDesignated_non_iff, EssenceFormula.isDesignated_modalI_ess_iff,
    SupportIndex.holds_pos]
  rintro ⟨hw, y, hy⟩ hess
  exact hy (hess hw y)

/-- Non-validity witness for essential inconsistency: `∘_b p` fails in a two-world model where
`p` takes `.b` at one world and `.t` at another. -/
theorem essence_not_valid_modalFour_ess_b (p : P) :
    ¬ EssenceFormula.Valid (.modalFour .ess .b (.var p)) := by
  intro hv
  rw [EssenceFormula.valid_iff] at hv
  let val : P → ULift.{u} Bool → BelnapFour := fun _ w ↦ if w.down then .b else .t
  have h := hv (ULift.{u} Bool) val ⟨true⟩
  rw [EssenceFormula.isDesignated_modalFour_ess_iff, EssenceFormula.eval_var] at h
  have hf := h rfl ⟨false⟩
  simp [val] at hf

/-- Non-validity witness for essential truth: `∘_t p` fails in a two-world model where `p`
takes `.t` at one world and `.f` at another. -/
theorem essence_not_valid_modalFour_ess_t (p : P) :
    ¬ EssenceFormula.Valid (.modalFour .ess .t (.var p)) := by
  intro hv
  rw [EssenceFormula.valid_iff] at hv
  let val : P → ULift.{u} Bool → BelnapFour := fun _ w ↦ if w.down then .t else .f
  have h := hv (ULift.{u} Bool) val ⟨true⟩
  rw [EssenceFormula.isDesignated_modalFour_ess_iff, EssenceFormula.eval_var] at h
  have hf := h rfl ⟨false⟩
  simp [val] at hf

/-- Decidability sanity witnesses for `decideFdeEssenceFormula`: `•_T p → p` decides to `true`
while `∘_b p` decides to `false`. -/
theorem decideFdeEssenceFormula_witnesses [DecidableEq P] (p : P) :
    decideFdeEssenceFormula (.imp (.modalI .acc .pos (.var p)) (.var p)) = true ∧
      decideFdeEssenceFormula (.modalFour .ess .b (.var p)) = false := by
  refine ⟨(decideFdeEssenceFormula_eq_true_iff _).mpr (essence_valid_acc_pos_imp_self (.var p)),
    Bool.eq_false_iff.mpr ?_⟩
  rw [ne_eq, decideFdeEssenceFormula_eq_true_iff]
  exact essence_not_valid_modalFour_ess_b p

end Examples

end Papers.arxiv_2610_08323
