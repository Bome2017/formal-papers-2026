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

public import Papers.arxiv_2610_08323.BoxDiaCalculus

import Mathlib.Data.Multiset.MapFold

/-!
# Embedding $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ into Classical $\mathbf{S5}$

This module formalizes the syntactic and semantic embeddings of the four-valued modal logic
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ into classical $\mathbf{S5}$ from Section 4 of
Yaroslav Petrukhin's paper "Essence and accident modalities meet Belnapian truth values"
(`arXiv:2610.08323v1`), together with cut admissibility, soundness and completeness, universe
invariance, and computable decidability under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Translation `f` (`fPos`, `fNeg`, `f`, `fSeq`, `fHyper`)**: Definition 4.1 mapping
  $\mathscr{L}_{\Box\Diamond}^\neg$-formulas into $\mathscr{L}_{\Box\Diamond}$ over `P ⊕ P`,
  handling doubled atoms `p ↦ .inl p` and `¬p ↦ .inr p`.
- **Weak and strong syntactic embeddings (`WSynt4to2`, `Synt4to2`)**: Lemma 2 and Theorem 1
  establishing equivalence of provability between $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$
  and Restall's $\mathbf{S5}$ calculus (both with and without cut), using `stripNegNeg` to invert
  `RestallS5.Deriv false (fHyper H)`.
- **Cut admissibility (`CutAdm1`)**: Theorem 2 (`FdeBoxDiaProves.cut_admissible`), transferred
  from Restall's $\mathbf{S5}$ cut admissibility theorem via `synt4to2`.
- **Semantic embedding (`Sem4to2L1`, `Sem4to2L2`, `Sem4to2`)**: Lemmas 3–4 and Theorem 3
  relating $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$-validity and classical
  $\mathbf{S5}$-validity.
- **Soundness, completeness, and decidability (`FDES5SoundCompl`)**: Theorem 4 and the
  $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ part of Theorem 9, including universe invariance
  and computable decision procedures `decideFdeBoxDiaHyper` and `decideFdeBoxDiaFormula`.

## Main declarations

- `Papers.arxiv_2610_08323.fPos`, `fNeg`, `f`, `fSeq`, `fHyper`, `stripNegNeg`:
  Petrukhin's embedding translation `f` and leading double-negation stripping.
- `Papers.arxiv_2610_08323.fdeBoxDiaDeriv_to_restallS5`, `wsynt4to2_left`, `wsynt4to2_right`,
  `synt4to2`, `synt4to2_withCut`, `synt4to2_cutFree`: weak and strong syntactic embeddings.
- `Papers.arxiv_2610_08323.FdeBoxDiaProves.cut_admissible`: cut admissibility for
  $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$.
- `Papers.arxiv_2610_08323.sem4to2Val`, `fdeValOfClassical`, `sem4to2L1_eq`, `sem4to2_l1`,
  `sem4to2L2_eq`, `sem4to2_l2`, `sem4to2_hyper`, `sem4to2`: semantic embedding.
- `Papers.arxiv_2610_08323.fdeBoxDia_proves_iff_valid`, `fdeBoxDia_sound_and_complete`,
  `fdeBoxDia_valid_iff_forall_univ`, `decideFdeBoxDiaHyper`, `decideFdeBoxDiaFormula`, and
  `Decidable` instances.

## Source correspondence

- `Essense.tex` (Def 4.1 `\label{f}`, L756–779):
  `fPos`, `fNeg`, `f`, the 15 `f_*` equations, `fSeq`, `fHyper`.
- `Essense.tex` (Lemma 2 `\label{WSynt4to2}`, L781–816):
  `fdeBoxDiaDeriv_to_restallS5`, `wsynt4to2_left`, `wsynt4to2_right`.
- `Essense.tex` (Theorem 1 `\label{Synt4to2}`, L818–828):
  `synt4to2`, `synt4to2_withCut`, `synt4to2_cutFree`.
- `Essense.tex` (Theorem 2 `\label{CutAdm1}`, L830–835):
  `FdeBoxDiaProves.cut_admissible`.
- `Essense.tex` (Theorem 3 `\label{Sem4to2}`,
  Lemmas 3–4 `\label{Sem4to2L1}`/`\label{Sem4to2L2}`, L836–887):
  `sem4to2Val`, `sem4to2L1_eq`, `sem4to2_l1`, `fdeValOfClassical`, `sem4to2L2_eq`,
  `sem4to2_l2`, `sem4to2_hyper`, `sem4to2`.
- `Essense.tex` (Theorem 4 `\label{FDES5SoundCompl}` & Theorem 9
  partial, L889–894 & L1346–1351): `fdeBoxDia_proves_iff_valid`,
  `fdeBoxDia_sound_and_complete`, `fdeBoxDia_valid_iff_forall_univ`,
  `decideFdeBoxDiaHyper`, `decideFdeBoxDiaFormula`, `decideFdeBoxDiaHyper_eq_true_iff`,
  `decideFdeBoxDiaFormula_eq_true_iff`, and `Decidable` instances.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08323

universe u w

/-! ### Translation `f` from $\mathscr{L}_{\Box\Diamond}^\neg$ into $\mathscr{L}_{\Box\Diamond}$ -/

section Translation

variable {P : Type u}

mutual
  /-- Positive polarity translation `fPos` from $\mathscr{L}_{\Box\Diamond}^\neg$ into classical
  modal formulas over `P ⊕ P`. -/
  def fPos : FdeModalFormula P → RestallS5.Formula (P ⊕ P)
    | .var p => .var (.inl p)
    | .neg A => fNeg A
    | .non A => .non (fPos A)
    | .box A => .box (fPos A)
    | .dia A => .dia (fPos A)
    | .and A B => .and (fPos A) (fPos B)
    | .or A B => .or (fPos A) (fPos B)
    | .imp A B => .imp (fPos A) (fPos B)

  /-- Negative polarity translation `fNeg` corresponding to `f (.neg A)`. -/
  def fNeg : FdeModalFormula P → RestallS5.Formula (P ⊕ P)
    | .var p => .var (.inr p)
    | .neg A => fPos A
    | .non A => .non (fNeg A)
    | .box A => .dia (fNeg A)
    | .dia A => .box (fNeg A)
    | .and A B => .or (fNeg A) (fNeg B)
    | .or A B => .and (fNeg A) (fNeg B)
    | .imp A B => .and (fPos A) (fNeg B)
end

/-- Petrukhin's syntactic translation `f : FdeModalFormula P → RestallS5.Formula (P ⊕ P)`. -/
def f (A : FdeModalFormula P) : RestallS5.Formula (P ⊕ P) := fPos A

/-- Definitional equation for `f` as a function. -/
theorem f_def : (f : FdeModalFormula P → RestallS5.Formula (P ⊕ P)) = fPos := by rfl

/-- Relationship between `fPos` and `f`. -/
theorem fPos_eq_f (A : FdeModalFormula P) : fPos A = f A := by rfl

/-- Relationship between `fNeg` and `f (.neg A)`. -/
theorem fNeg_eq_f_neg (A : FdeModalFormula P) : fNeg A = f (.neg A) := by rfl

/-- Translation of an atomic variable `f(p) = p`. -/
@[simp, grind =] theorem f_var (p : P) :
    f (.var p) = (.var (.inl p) : RestallS5.Formula (P ⊕ P)) := by rfl

/-- Translation of a negated atomic variable `f(¬p) = p'`. -/
@[simp, grind =] theorem f_neg_var (p : P) :
    f (.neg (.var p)) = (.var (.inr p) : RestallS5.Formula (P ⊕ P)) := by rfl

/-- Translation of Boolean negation `f(~A) = ~f(A)`. -/
@[simp, grind =] theorem f_non (A : FdeModalFormula P) :
    f (.non A) = .non (f A) := by rfl

/-- Translation of negated Boolean negation `f(¬~A) = ~f(¬A)`. -/
@[simp, grind =] theorem f_neg_non (A : FdeModalFormula P) :
    f (.neg (.non A)) = .non (f (.neg A)) := by rfl

/-- Translation of double De Morgan negation `f(¬¬A) = f(A)`. -/
@[simp, grind =] theorem f_neg_neg (A : FdeModalFormula P) :
    f (.neg (.neg A)) = f A := by rfl

/-- Translation of necessity `f(□A) = □f(A)`. -/
@[simp, grind =] theorem f_box (A : FdeModalFormula P) :
    f (.box A) = .box (f A) := by rfl

/-- Translation of possibility `f(◇A) = ◇f(A)`. -/
@[simp, grind =] theorem f_dia (A : FdeModalFormula P) :
    f (.dia A) = .dia (f A) := by rfl

/-- Translation of conjunction `f(A ∧ B) = f(A) ∧ f(B)`. -/
@[simp, grind =] theorem f_and (A B : FdeModalFormula P) :
    f (.and A B) = .and (f A) (f B) := by rfl

/-- Translation of disjunction `f(A ∨ B) = f(A) ∨ f(B)`. -/
@[simp, grind =] theorem f_or (A B : FdeModalFormula P) :
    f (.or A B) = .or (f A) (f B) := by rfl

/-- Translation of implication `f(A → B) = f(A) → f(B)`. -/
@[simp, grind =] theorem f_imp (A B : FdeModalFormula P) :
    f (.imp A B) = .imp (f A) (f B) := by rfl

/-- Translation of negated necessity `f(¬□A) = ◇f(¬A)`. -/
@[simp, grind =] theorem f_neg_box (A : FdeModalFormula P) :
    f (.neg (.box A)) = .dia (f (.neg A)) := by rfl

/-- Translation of negated possibility `f(¬◇A) = □f(¬A)`. -/
@[simp, grind =] theorem f_neg_dia (A : FdeModalFormula P) :
    f (.neg (.dia A)) = .box (f (.neg A)) := by rfl

/-- Translation of negated conjunction `f(¬(A ∧ B)) = f(¬A) ∨ f(¬B)`. -/
@[simp, grind =] theorem f_neg_and (A B : FdeModalFormula P) :
    f (.neg (.and A B)) = .or (f (.neg A)) (f (.neg B)) := by rfl

/-- Translation of negated disjunction `f(¬(A ∨ B)) = f(¬A) ∧ f(¬B)`. -/
@[simp, grind =] theorem f_neg_or (A B : FdeModalFormula P) :
    f (.neg (.or A B)) = .and (f (.neg A)) (f (.neg B)) := by rfl

/-- Translation of negated implication `f(¬(A → B)) = f(A) ∧ f(¬B)`. -/
@[simp, grind =] theorem f_neg_imp (A B : FdeModalFormula P) :
    f (.neg (.imp A B)) = .and (f A) (f (.neg B)) := by rfl

/-- Pointwise translation of a sequent `Γ ⇒ Δ` to `f(Γ) ⇒ f(Δ)`. -/
def fSeq (S : RestallS5.Sequent (FdeModalFormula P)) :
    RestallS5.Sequent (RestallS5.Formula (P ⊕ P)) :=
  ⟨S.ant.map f, S.suc.map f⟩

/-- Definitional equation for `fSeq` as a function. -/
theorem fSeq_def :
    (fSeq : RestallS5.Sequent (FdeModalFormula P) →
      RestallS5.Sequent (RestallS5.Formula (P ⊕ P))) =
      fun S ↦ ⟨S.ant.map f, S.suc.map f⟩ := by rfl

/-- Formula-level characterization of `fSeq`. -/
theorem fSeq_apply (S : RestallS5.Sequent (FdeModalFormula P)) :
    fSeq S = ⟨S.ant.map f, S.suc.map f⟩ := by rfl

/-- Evaluation of `fSeq` on an explicit sequent `⟨Γ, Δ⟩`. -/
@[simp, grind =] theorem fSeq_mk (Γ Δ : Multiset (FdeModalFormula P)) :
    fSeq ⟨Γ, Δ⟩ = ⟨Γ.map f, Δ.map f⟩ := by rfl

/-- Antecedent of `fSeq S`. -/
@[simp, grind =] theorem fSeq_ant (S : RestallS5.Sequent (FdeModalFormula P)) :
    (fSeq S).ant = S.ant.map f := by rfl

/-- Succedent of `fSeq S`. -/
@[simp, grind =] theorem fSeq_suc (S : RestallS5.Sequent (FdeModalFormula P)) :
    (fSeq S).suc = S.suc.map f := by rfl

/-- Pointwise translation of a hypersequent `H` to `f(H)`. -/
def fHyper (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    RestallS5.Hypersequent (RestallS5.Formula (P ⊕ P)) :=
  H.map fSeq

/-- Definitional equation for `fHyper` as a function. -/
theorem fHyper_def :
    (fHyper : RestallS5.Hypersequent (FdeModalFormula P) →
      RestallS5.Hypersequent (RestallS5.Formula (P ⊕ P))) =
      fun H ↦ H.map fSeq := by rfl

/-- Characterization of `fHyper` as `H.map fSeq`. -/
theorem fHyper_eq_map (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    fHyper H = H.map fSeq := by rfl

/-- Translation of the empty hypersequent. -/
@[simp, grind =] theorem fHyper_zero :
    fHyper (0 : RestallS5.Hypersequent (FdeModalFormula P)) = 0 := by rfl

/-- Translation of `S ::ₘ H`. -/
@[simp, grind =] theorem fHyper_cons (S : RestallS5.Sequent (FdeModalFormula P))
    (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    fHyper (S ::ₘ H) = fSeq S ::ₘ fHyper H :=
  Multiset.map_cons fSeq S H

/-- Translation of hypersequent concatenation `H₁ + H₂`. -/
@[simp, grind =] theorem fHyper_add (H₁ H₂ : RestallS5.Hypersequent (FdeModalFormula P)) :
    fHyper (H₁ + H₂) = fHyper H₁ + fHyper H₂ :=
  Multiset.map_add fSeq H₁ H₂

/-- Translation of a single-formula hypersequent `{⟨0, {A}⟩}`. -/
@[simp, grind =] theorem fHyper_singleton_formula (A : FdeModalFormula P) :
    fHyper ({⟨0, {A}⟩} : RestallS5.Hypersequent (FdeModalFormula P)) = {⟨0, {f A}⟩} := by
  simp [fHyper]

end Translation

/-! ### Weak and Strong Syntactical Embeddings (`WSynt4to2`, `Synt4to2`) and Cut Admissibility
(`CutAdm1`) -/

section SyntacticEmbedding

variable {P : Type u}

/-- Strip all leading pairs of De Morgan negations `¬¬` from an
$\mathscr{L}_{\Box\Diamond}^\neg$-formula. -/
def stripNegNeg : FdeModalFormula P → FdeModalFormula P
  | .neg (.neg A) => stripNegNeg A
  | A => A

/-- Definitional equation for `stripNegNeg` on `¬¬A`. -/
@[simp, grind =] theorem stripNegNeg_neg_neg (A : FdeModalFormula P) :
    stripNegNeg (.neg (.neg A)) = stripNegNeg A := by rfl

/-- Stripping leading double De Morgan negations preserves the translation `f`. -/
@[simp, grind =] theorem f_stripNegNeg (A : FdeModalFormula P) :
    f (stripNegNeg A) = f A := by
  match A with
  | .neg (.neg B) => simpa [stripNegNeg] using f_stripNegNeg B
  | .var _ | .neg (.var _) | .non _ | .neg (.non _) | .box _ | .neg (.box _)
  | .dia _ | .neg (.dia _) | .and _ _ | .neg (.and _ _) | .or _ _ | .neg (.or _ _)
  | .imp _ _ | .neg (.imp _ _) => rfl

/-- Left transfer of provability from `stripNegNeg A` to `A` via `(¬¬⇒)`. -/
theorem FdeBoxDiaProves.of_stripNegNegL {w : Bool} {A : FdeModalFormula P}
    {Γ Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨stripNegNeg A ::ₘ Γ, Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) := by
  match A with
  | .neg (.neg B) =>
    rw [stripNegNeg_neg_neg] at h
    obtain ⟨d⟩ := fdeBoxDiaProves_iff.mp (FdeBoxDiaProves.of_stripNegNegL h)
    exact fdeBoxDiaProves_iff.mpr ⟨d.negNegL B⟩
  | .var _ | .neg (.var _) | .non _ | .neg (.non _) | .box _ | .neg (.box _)
  | .dia _ | .neg (.dia _) | .and _ _ | .neg (.and _ _) | .or _ _ | .neg (.or _ _)
  | .imp _ _ | .neg (.imp _ _) => exact h

/-- Right transfer of provability from `stripNegNeg A` to `A` via `(⇒¬¬)`. -/
theorem FdeBoxDiaProves.of_stripNegNegR {w : Bool} {A : FdeModalFormula P}
    {Γ Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨Γ, stripNegNeg A ::ₘ Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) := by
  match A with
  | .neg (.neg B) =>
    rw [stripNegNeg_neg_neg] at h
    obtain ⟨d⟩ := fdeBoxDiaProves_iff.mp (FdeBoxDiaProves.of_stripNegNegR h)
    exact fdeBoxDiaProves_iff.mpr ⟨d.negNegR B⟩
  | .var _ | .neg (.var _) | .non _ | .neg (.non _) | .box _ | .neg (.box _)
  | .dia _ | .neg (.dia _) | .and _ _ | .neg (.and _ _) | .or _ _ | .neg (.or _ _)
  | .imp _ _ | .neg (.imp _ _) => exact h

/-- Constructive translation of $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ derivations into
Restall's $\mathbf{S5}$ derivations (`WSynt4to2`, part 1). -/
def fdeBoxDiaDeriv_to_restallS5 {w : Bool} {H : RestallS5.Hypersequent (FdeModalFormula P)} :
    FdeBoxDiaDeriv w H → RestallS5.Deriv w (fHyper H)
  | .ax p => by
    simp only [fHyper_eq_map, Multiset.map_singleton, fSeq_mk, f_var]
    exact .ax (Sum.inl p)
  | .axNeg p => by
    simp only [fHyper_eq_map, Multiset.map_singleton, fSeq_mk, f_neg_var]
    exact .ax (Sum.inr p)
  | .ew H₂ d => by
    simp only [fHyper_add]
    exact (fdeBoxDiaDeriv_to_restallS5 d).ew (fHyper H₂)
  | .icL A d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r ⊢
    exact r.icL (f A)
  | .icR A d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r ⊢
    exact r.icR (f A)
  | .cut hcut A d₁ d₂ => by
    have r₁ := fdeBoxDiaDeriv_to_restallS5 d₁
    have r₂ := fdeBoxDiaDeriv_to_restallS5 d₂
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r₁ r₂
    simp only [fHyper_cons, fHyper_add, fSeq_mk, Multiset.map_add]
    exact r₁.cut hcut (f A) r₂
  | .merge d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_add]
    exact r.merge
  | .nonL A d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons, f_non]
    exact r.nonL (f A)
  | .nonR A d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons, f_non]
    exact r.nonR (f A)
  | .andL A B d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons, f_and]
    exact r.andL (f A) (f B)
  | .andR A B d₁ d₂ => by
    have r₁ := fdeBoxDiaDeriv_to_restallS5 d₁
    have r₂ := fdeBoxDiaDeriv_to_restallS5 d₂
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r₁ r₂
    simp only [fHyper_cons, fHyper_add, fSeq_mk, Multiset.map_cons, Multiset.map_add, f_and]
    exact r₁.andR (f A) (f B) r₂
  | .orL A B d₁ d₂ => by
    have r₁ := fdeBoxDiaDeriv_to_restallS5 d₁
    have r₂ := fdeBoxDiaDeriv_to_restallS5 d₂
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r₁ r₂
    simp only [fHyper_cons, fHyper_add, fSeq_mk, Multiset.map_cons, Multiset.map_add, f_or]
    exact r₁.orL (f A) (f B) r₂
  | .orR A B d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons, f_or]
    exact r.orR (f A) (f B)
  | .impL A B d₁ d₂ => by
    have r₁ := fdeBoxDiaDeriv_to_restallS5 d₁
    have r₂ := fdeBoxDiaDeriv_to_restallS5 d₂
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r₁ r₂
    simp only [fHyper_cons, fHyper_add, fSeq_mk, Multiset.map_cons, Multiset.map_add, f_imp]
    exact r₁.impL (f A) (f B) r₂
  | .impR A B d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons, f_imp]
    exact r.impR (f A) (f B)
  | .boxL A d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_singleton, Multiset.map_zero, f_box]
    exact r.boxL (f A)
  | .boxR A d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_zero, Multiset.map_singleton] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_zero, Multiset.map_singleton, f_box]
    exact r.boxR (f A)
  | .diaL A d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_singleton, Multiset.map_zero] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_singleton, Multiset.map_zero, f_dia]
    exact r.diaL (f A)
  | .diaR A d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_zero, Multiset.map_singleton, f_dia]
    exact r.diaR (f A)
  | .negAndL A B d₁ d₂ => by
    have r₁ := fdeBoxDiaDeriv_to_restallS5 d₁
    have r₂ := fdeBoxDiaDeriv_to_restallS5 d₂
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r₁ r₂
    simp only [fHyper_cons, fHyper_add, fSeq_mk, Multiset.map_cons, Multiset.map_add, f_neg_and]
    exact r₁.orL (f (.neg A)) (f (.neg B)) r₂
  | .negAndR A B d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons, f_neg_and]
    exact r.orR (f (.neg A)) (f (.neg B))
  | .negOrL A B d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons, f_neg_or]
    exact r.andL (f (.neg A)) (f (.neg B))
  | .negOrR A B d₁ d₂ => by
    have r₁ := fdeBoxDiaDeriv_to_restallS5 d₁
    have r₂ := fdeBoxDiaDeriv_to_restallS5 d₂
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r₁ r₂
    simp only [fHyper_cons, fHyper_add, fSeq_mk, Multiset.map_cons, Multiset.map_add, f_neg_or]
    exact r₁.andR (f (.neg A)) (f (.neg B)) r₂
  | .negImpL A B d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons, f_neg_imp]
    exact r.andL (f A) (f (.neg B))
  | .negImpR A B d₁ d₂ => by
    have r₁ := fdeBoxDiaDeriv_to_restallS5 d₁
    have r₂ := fdeBoxDiaDeriv_to_restallS5 d₂
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r₁ r₂
    simp only [fHyper_cons, fHyper_add, fSeq_mk, Multiset.map_cons, Multiset.map_add, f_neg_imp]
    exact r₁.andR (f A) (f (.neg B)) r₂
  | .negNegL _ d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons, f_neg_neg]
    exact r
  | .negNegR _ d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons, f_neg_neg]
    exact r
  | .negNonL A d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons, f_neg_non]
    exact r.nonL (f (.neg A))
  | .negNonR A d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons, f_neg_non]
    exact r.nonR (f (.neg A))
  | .negBoxL A d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_singleton, Multiset.map_zero] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_singleton, Multiset.map_zero, f_neg_box]
    exact r.diaL (f (.neg A))
  | .negBoxR A d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_zero, Multiset.map_singleton, f_neg_box]
    exact r.diaR (f (.neg A))
  | .negDiaL A d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_cons] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_singleton, Multiset.map_zero, f_neg_dia]
    exact r.boxL (f (.neg A))
  | .negDiaR A d => by
    have r := fdeBoxDiaDeriv_to_restallS5 d
    simp only [fHyper_cons, fSeq_mk, Multiset.map_zero, Multiset.map_singleton] at r
    simp only [fHyper_cons, fSeq_mk, Multiset.map_zero, Multiset.map_singleton, f_neg_dia]
    exact r.boxR (f (.neg A))

/-- Weak syntactical embedding, forward direction (`WSynt4to2`, part 1): provability in
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ implies provability of `fHyper H` in Restall's
$\mathbf{S5}$. -/
theorem wsynt4to2_left {w : Bool} {H : RestallS5.Hypersequent (FdeModalFormula P)} :
    FdeBoxDiaProves w H → RestallS5.Proves w (fHyper H) := by
  intro h
  obtain ⟨d⟩ := fdeBoxDiaProves_iff.mp h
  exact RestallS5.proves_iff.mpr ⟨fdeBoxDiaDeriv_to_restallS5 d⟩

private lemma multiset_map_eq_cons {α β : Type*} {φ : α → β} {s : Multiset α} {b : β}
    {t : Multiset β} (h : s.map φ = b ::ₘ t) :
    ∃ a : α, ∃ s' : Multiset α, s = a ::ₘ s' ∧ φ a = b ∧ s'.map φ = t := by
  classical
  have ⟨a, ha, hfa, hmap⟩ := (Multiset.map_eq_cons φ s t b).mpr h
  exact ⟨a, s.erase a, (Multiset.cons_erase ha).symm, hfa, hmap⟩

private lemma multiset_map_eq_add {α β : Type*} {φ : α → β} :
    ∀ {t₁ t₂ : Multiset β} {s : Multiset α},
      s.map φ = t₁ + t₂ →
      ∃ s₁ s₂ : Multiset α, s = s₁ + s₂ ∧ s₁.map φ = t₁ ∧ s₂.map φ = t₂ := by
  intro t₁
  induction t₁ using Multiset.induction_on with
  | empty =>
    intro t₂ s h
    exact ⟨0, s, (Multiset.zero_add s).symm, rfl, by simpa using h⟩
  | cons b t₁ ih =>
    intro t₂ s h
    rw [Multiset.cons_add] at h
    obtain ⟨a, s', rfl, rfl, hs'⟩ := multiset_map_eq_cons h
    obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := ih hs'
    exact ⟨a ::ₘ s₁, s₂, (Multiset.cons_add a s₁ s₂).symm, by simp [h₁], h₂⟩

private lemma fHyper_eq_cons {H : RestallS5.Hypersequent (FdeModalFormula P)}
    {S' : RestallS5.Sequent (RestallS5.Formula (P ⊕ P))}
    {H' : RestallS5.Hypersequent (RestallS5.Formula (P ⊕ P))}
    (h : fHyper H = S' ::ₘ H') :
    ∃ (Γ Δ : Multiset (FdeModalFormula P)) (H₀ : RestallS5.Hypersequent (FdeModalFormula P)),
      H = ⟨Γ, Δ⟩ ::ₘ H₀ ∧ Γ.map f = S'.ant ∧ Δ.map f = S'.suc ∧ fHyper H₀ = H' := by
  obtain ⟨S, H₀, rfl, hS, hH₀⟩ := multiset_map_eq_cons (φ := fSeq) h
  rcases S with ⟨Γ, Δ⟩
  exact ⟨Γ, Δ, H₀, rfl, congrArg RestallS5.Sequent.ant hS,
    congrArg RestallS5.Sequent.suc hS, hH₀⟩

private lemma fHyper_eq_add {H : RestallS5.Hypersequent (FdeModalFormula P)}
    {H₁' H₂' : RestallS5.Hypersequent (RestallS5.Formula (P ⊕ P))}
    (h : fHyper H = H₁' + H₂') :
    ∃ H₁ H₂ : RestallS5.Hypersequent (FdeModalFormula P),
      H = H₁ + H₂ ∧ fHyper H₁ = H₁' ∧ fHyper H₂ = H₂' :=
  multiset_map_eq_add (φ := fSeq) h

private lemma fHyper_eq_singleton {H : RestallS5.Hypersequent (FdeModalFormula P)}
    {S' : RestallS5.Sequent (RestallS5.Formula (P ⊕ P))}
    (h : fHyper H = {S'}) :
    ∃ (Γ Δ : Multiset (FdeModalFormula P)),
      H = {⟨Γ, Δ⟩} ∧ Γ.map f = S'.ant ∧ Δ.map f = S'.suc := by
  obtain ⟨S, rfl, hS⟩ := Multiset.map_eq_singleton.mp h
  rcases S with ⟨Γ, Δ⟩
  exact ⟨Γ, Δ, rfl, congrArg RestallS5.Sequent.ant hS, congrArg RestallS5.Sequent.suc hS⟩

private lemma stripNegNeg_of_f_eq_var (A : FdeModalFormula P) (q : P ⊕ P)
    (h : f A = .var q) :
    (∃ p : P, q = .inl p ∧ stripNegNeg A = .var p) ∨
      (∃ p : P, q = .inr p ∧ stripNegNeg A = .neg (.var p)) := by
  match A with
  | .neg (.neg B) => simpa [stripNegNeg] using stripNegNeg_of_f_eq_var B q h
  | .var p => simp only [f_var, RestallS5.Formula.var.injEq] at h; exact Or.inl ⟨p, h.symm, rfl⟩
  | .neg (.var p) =>
    simp only [f_neg_var, RestallS5.Formula.var.injEq] at h; exact Or.inr ⟨p, h.symm, rfl⟩
  | .non _ | .neg (.non _) | .box _ | .neg (.box _) | .dia _ | .neg (.dia _)
  | .and _ _ | .neg (.and _ _) | .or _ _ | .neg (.or _ _)
  | .imp _ _ | .neg (.imp _ _) => simp at h

private lemma stripNegNeg_of_f_eq_non (A : FdeModalFormula P) (X : RestallS5.Formula (P ⊕ P))
    (h : f A = .non X) :
    (∃ B, stripNegNeg A = .non B ∧ f B = X) ∨
      (∃ B, stripNegNeg A = .neg (.non B) ∧ f (.neg B) = X) := by
  match A with
  | .neg (.neg B) => simpa [stripNegNeg] using stripNegNeg_of_f_eq_non B X h
  | .non B => simp only [f_non, RestallS5.Formula.non.injEq] at h; exact Or.inl ⟨B, rfl, h⟩
  | .neg (.non B) =>
    simp only [f_neg_non, RestallS5.Formula.non.injEq] at h; exact Or.inr ⟨B, rfl, h⟩
  | .var _ | .neg (.var _) | .box _ | .neg (.box _) | .dia _ | .neg (.dia _)
  | .and _ _ | .neg (.and _ _) | .or _ _ | .neg (.or _ _)
  | .imp _ _ | .neg (.imp _ _) => simp at h

private lemma stripNegNeg_of_f_eq_and (A : FdeModalFormula P)
    (X Y : RestallS5.Formula (P ⊕ P)) (h : f A = .and X Y) :
    (∃ B C, stripNegNeg A = .and B C ∧ f B = X ∧ f C = Y) ∨
      (∃ B C, stripNegNeg A = .neg (.or B C) ∧ f (.neg B) = X ∧ f (.neg C) = Y) ∨
      (∃ B C, stripNegNeg A = .neg (.imp B C) ∧ f B = X ∧ f (.neg C) = Y) := by
  match A with
  | .neg (.neg B) => simpa [stripNegNeg] using stripNegNeg_of_f_eq_and B X Y h
  | .and B C =>
    simp only [f_and, RestallS5.Formula.and.injEq] at h; exact Or.inl ⟨B, C, rfl, h⟩
  | .neg (.or B C) =>
    simp only [f_neg_or, RestallS5.Formula.and.injEq] at h; exact Or.inr (Or.inl ⟨B, C, rfl, h⟩)
  | .neg (.imp B C) =>
    simp only [f_neg_imp, RestallS5.Formula.and.injEq] at h; exact Or.inr (Or.inr ⟨B, C, rfl, h⟩)
  | .var _ | .neg (.var _) | .non _ | .neg (.non _) | .box _ | .neg (.box _)
  | .dia _ | .neg (.dia _) | .or _ _ | .neg (.and _ _) | .imp _ _ => simp at h

private lemma stripNegNeg_of_f_eq_or (A : FdeModalFormula P)
    (X Y : RestallS5.Formula (P ⊕ P)) (h : f A = .or X Y) :
    (∃ B C, stripNegNeg A = .or B C ∧ f B = X ∧ f C = Y) ∨
      (∃ B C, stripNegNeg A = .neg (.and B C) ∧ f (.neg B) = X ∧ f (.neg C) = Y) := by
  match A with
  | .neg (.neg B) => simpa [stripNegNeg] using stripNegNeg_of_f_eq_or B X Y h
  | .or B C =>
    simp only [f_or, RestallS5.Formula.or.injEq] at h; exact Or.inl ⟨B, C, rfl, h⟩
  | .neg (.and B C) =>
    simp only [f_neg_and, RestallS5.Formula.or.injEq] at h; exact Or.inr ⟨B, C, rfl, h⟩
  | .var _ | .neg (.var _) | .non _ | .neg (.non _) | .box _ | .neg (.box _)
  | .dia _ | .neg (.dia _) | .and _ _ | .neg (.or _ _) | .imp _ _
  | .neg (.imp _ _) => simp at h

private lemma stripNegNeg_of_f_eq_imp (A : FdeModalFormula P)
    (X Y : RestallS5.Formula (P ⊕ P)) (h : f A = .imp X Y) :
    ∃ B C, stripNegNeg A = .imp B C ∧ f B = X ∧ f C = Y := by
  match A with
  | .neg (.neg B) => simpa [stripNegNeg] using stripNegNeg_of_f_eq_imp B X Y h
  | .imp B C => simp only [f_imp, RestallS5.Formula.imp.injEq] at h; exact ⟨B, C, rfl, h⟩
  | .var _ | .neg (.var _) | .non _ | .neg (.non _) | .box _ | .neg (.box _)
  | .dia _ | .neg (.dia _) | .and _ _ | .neg (.and _ _) | .or _ _ | .neg (.or _ _)
  | .neg (.imp _ _) => simp at h

private lemma stripNegNeg_of_f_eq_box (A : FdeModalFormula P) (X : RestallS5.Formula (P ⊕ P))
    (h : f A = .box X) :
    (∃ B, stripNegNeg A = .box B ∧ f B = X) ∨
      (∃ B, stripNegNeg A = .neg (.dia B) ∧ f (.neg B) = X) := by
  match A with
  | .neg (.neg B) => simpa [stripNegNeg] using stripNegNeg_of_f_eq_box B X h
  | .box B => simp only [f_box, RestallS5.Formula.box.injEq] at h; exact Or.inl ⟨B, rfl, h⟩
  | .neg (.dia B) =>
    simp only [f_neg_dia, RestallS5.Formula.box.injEq] at h; exact Or.inr ⟨B, rfl, h⟩
  | .var _ | .neg (.var _) | .non _ | .neg (.non _) | .dia _ | .neg (.box _)
  | .and _ _ | .neg (.and _ _) | .or _ _ | .neg (.or _ _) | .imp _ _
  | .neg (.imp _ _) => simp at h

private lemma stripNegNeg_of_f_eq_dia (A : FdeModalFormula P) (X : RestallS5.Formula (P ⊕ P))
    (h : f A = .dia X) :
    (∃ B, stripNegNeg A = .dia B ∧ f B = X) ∨
      (∃ B, stripNegNeg A = .neg (.box B) ∧ f (.neg B) = X) := by
  match A with
  | .neg (.neg B) => simpa [stripNegNeg] using stripNegNeg_of_f_eq_dia B X h
  | .dia B => simp only [f_dia, RestallS5.Formula.dia.injEq] at h; exact Or.inl ⟨B, rfl, h⟩
  | .neg (.box B) =>
    simp only [f_neg_box, RestallS5.Formula.dia.injEq] at h; exact Or.inr ⟨B, rfl, h⟩
  | .var _ | .neg (.var _) | .non _ | .neg (.non _) | .box _ | .neg (.dia _)
  | .and _ _ | .neg (.and _ _) | .or _ _ | .neg (.or _ _) | .imp _ _
  | .neg (.imp _ _) => simp at h

private theorem restall_deriv_to_fdeBoxDiaProves :
    ∀ {H' : RestallS5.Hypersequent (RestallS5.Formula (P ⊕ P))},
      RestallS5.Deriv false H' →
      ∀ (H : RestallS5.Hypersequent (FdeModalFormula P)),
        H' = fHyper H → FdeBoxDiaProves false H := by
  intro H' d
  induction d with
  | ax q =>
    intro H hH
    obtain ⟨Γ, Δ, rfl, hΓ, hΔ⟩ := fHyper_eq_singleton hH.symm
    obtain ⟨A, rfl, hA⟩ := Multiset.map_eq_singleton.mp hΓ
    obtain ⟨B, rfl, hB⟩ := Multiset.map_eq_singleton.mp hΔ
    rcases stripNegNeg_of_f_eq_var A q hA with ⟨p, rfl, hAs⟩ | ⟨p, rfl, hAs⟩
    · rcases stripNegNeg_of_f_eq_var B (.inl p) hB with ⟨p', hp', hBs⟩ | ⟨_, hp', _⟩
      · cases hp'
        refine FdeBoxDiaProves.of_stripNegNegL (A := A) (Γ := 0) (Δ := {B}) ?_
        refine FdeBoxDiaProves.of_stripNegNegR (A := B) (Γ := {stripNegNeg A}) (Δ := 0) ?_
        rw [hAs, hBs]
        exact fdeBoxDiaProves_iff.mpr ⟨.ax p⟩
      · cases hp'
    · rcases stripNegNeg_of_f_eq_var B (.inr p) hB with ⟨_, hp', _⟩ | ⟨p', hp', hBs⟩
      · cases hp'
      · cases hp'
        refine FdeBoxDiaProves.of_stripNegNegL (A := A) (Γ := 0) (Δ := {B}) ?_
        refine FdeBoxDiaProves.of_stripNegNegR (A := B) (Γ := {stripNegNeg A}) (Δ := 0) ?_
        rw [hAs, hBs]
        exact fdeBoxDiaProves_iff.mpr ⟨.axNeg p⟩
  | ew H₂ _ ih =>
    intro H hH
    obtain ⟨H₁, H₂', rfl, h₁, _⟩ := fHyper_eq_add hH.symm
    obtain ⟨d₁⟩ := fdeBoxDiaProves_iff.mp (ih H₁ h₁.symm)
    exact fdeBoxDiaProves_iff.mpr ⟨d₁.ew H₂'⟩
  | icL X _ ih =>
    intro H hH
    obtain ⟨Γ', Δ, H₀, rfl, hΓ, hΔ, hH₀⟩ := fHyper_eq_cons hH.symm
    obtain ⟨A, Γ, rfl, rfl, hΓ'⟩ := multiset_map_eq_cons hΓ
    obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp (ih (⟨A ::ₘ A ::ₘ Γ, Δ⟩ ::ₘ H₀) (by simp [hΓ', hΔ, hH₀]))
    exact fdeBoxDiaProves_iff.mpr ⟨d₀.icL A⟩
  | icR X _ ih =>
    intro H hH
    obtain ⟨Γ, Δ', H₀, rfl, hΓ, hΔ, hH₀⟩ := fHyper_eq_cons hH.symm
    obtain ⟨A, Δ, rfl, rfl, hΔ'⟩ := multiset_map_eq_cons hΔ
    obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp (ih (⟨Γ, A ::ₘ A ::ₘ Δ⟩ ::ₘ H₀) (by simp [hΓ, hΔ', hH₀]))
    exact fdeBoxDiaProves_iff.mpr ⟨d₀.icR A⟩
  | cut hcut _ _ _ => exact Bool.noConfusion hcut
  | merge _ ih =>
    intro H hH
    obtain ⟨Γ₀, Δ₀, H₀, rfl, hΓ, hΔ, hH₀⟩ := fHyper_eq_cons hH.symm
    obtain ⟨Γ, Θ, rfl, hΓ', hΘ'⟩ := multiset_map_eq_add hΓ
    obtain ⟨Δ, Λ, rfl, hΔ', hΛ'⟩ := multiset_map_eq_add hΔ
    obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp
      (ih (⟨Γ, Δ⟩ ::ₘ ⟨Θ, Λ⟩ ::ₘ H₀) (by simp [hΓ', hΘ', hΔ', hΛ', hH₀]))
    exact fdeBoxDiaProves_iff.mpr ⟨d₀.merge⟩
  | nonL X _ ih =>
    intro H hH
    obtain ⟨Γ', Δ, H₀, rfl, hΓ, hΔ, hH₀⟩ := fHyper_eq_cons hH.symm
    obtain ⟨A, Γ, rfl, hA, hΓ'⟩ := multiset_map_eq_cons hΓ
    refine FdeBoxDiaProves.of_stripNegNegL ?_
    rcases stripNegNeg_of_f_eq_non A X hA with ⟨B, hBs, hB⟩ | ⟨B, hBs, hB⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp (ih (⟨Γ, B ::ₘ Δ⟩ ::ₘ H₀) (by simp [hΓ', hΔ, hH₀, hB]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.nonL B⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp
        (ih (⟨Γ, .neg B ::ₘ Δ⟩ ::ₘ H₀) (by simp [hΓ', hΔ, hH₀, hB]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.negNonL B⟩
  | nonR X _ ih =>
    intro H hH
    obtain ⟨Γ, Δ', H₀, rfl, hΓ, hΔ, hH₀⟩ := fHyper_eq_cons hH.symm
    obtain ⟨A, Δ, rfl, hA, hΔ'⟩ := multiset_map_eq_cons hΔ
    refine FdeBoxDiaProves.of_stripNegNegR ?_
    rcases stripNegNeg_of_f_eq_non A X hA with ⟨B, hBs, hB⟩ | ⟨B, hBs, hB⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp (ih (⟨B ::ₘ Γ, Δ⟩ ::ₘ H₀) (by simp [hΓ, hΔ', hH₀, hB]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.nonR B⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp
        (ih (⟨.neg B ::ₘ Γ, Δ⟩ ::ₘ H₀) (by simp [hΓ, hΔ', hH₀, hB]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.negNonR B⟩
  | andL X Y _ ih =>
    intro H hH
    obtain ⟨Γ', Δ, H₀, rfl, hΓ, hΔ, hH₀⟩ := fHyper_eq_cons hH.symm
    obtain ⟨A, Γ, rfl, hA, hΓ'⟩ := multiset_map_eq_cons hΓ
    refine FdeBoxDiaProves.of_stripNegNegL ?_
    rcases stripNegNeg_of_f_eq_and A X Y hA with
      ⟨B, C, hBs, hB, hC⟩ | ⟨B, C, hBs, hB, hC⟩ | ⟨B, C, hBs, hB, hC⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp
        (ih (⟨B ::ₘ C ::ₘ Γ, Δ⟩ ::ₘ H₀) (by simp [hΓ', hΔ, hH₀, hB, hC]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.andL B C⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp
        (ih (⟨.neg B ::ₘ .neg C ::ₘ Γ, Δ⟩ ::ₘ H₀) (by simp [hΓ', hΔ, hH₀, hB, hC]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.negOrL B C⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp
        (ih (⟨B ::ₘ .neg C ::ₘ Γ, Δ⟩ ::ₘ H₀) (by simp [hΓ', hΔ, hH₀, hB, hC]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.negImpL B C⟩
  | andR X Y _ _ ih₁ ih₂ =>
    intro H hH
    obtain ⟨Γ₀, Δ₀, H₀, rfl, hΓ, hΔ, hH₀⟩ := fHyper_eq_cons hH.symm
    obtain ⟨Γ, Θ, rfl, hΓ', hΘ'⟩ := multiset_map_eq_add hΓ
    obtain ⟨A, Δ', rfl, hA, hΔ'⟩ := multiset_map_eq_cons hΔ
    obtain ⟨Δ, Λ, rfl, hΔ'', hΛ''⟩ := multiset_map_eq_add hΔ'
    obtain ⟨H₁, H₂, rfl, hH₁, hH₂⟩ := fHyper_eq_add hH₀
    refine FdeBoxDiaProves.of_stripNegNegR ?_
    rcases stripNegNeg_of_f_eq_and A X Y hA with
      ⟨B, C, hBs, hB, hC⟩ | ⟨B, C, hBs, hB, hC⟩ | ⟨B, C, hBs, hB, hC⟩
    · obtain ⟨d₁⟩ := fdeBoxDiaProves_iff.mp
        (ih₁ (⟨Γ, B ::ₘ Δ⟩ ::ₘ H₁) (by simp [hΓ', hΔ'', hH₁, hB]))
      obtain ⟨d₂⟩ := fdeBoxDiaProves_iff.mp
        (ih₂ (⟨Θ, C ::ₘ Λ⟩ ::ₘ H₂) (by simp [hΘ', hΛ'', hH₂, hC]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₁.andR B C d₂⟩
    · obtain ⟨d₁⟩ := fdeBoxDiaProves_iff.mp
        (ih₁ (⟨Γ, .neg B ::ₘ Δ⟩ ::ₘ H₁) (by simp [hΓ', hΔ'', hH₁, hB]))
      obtain ⟨d₂⟩ := fdeBoxDiaProves_iff.mp
        (ih₂ (⟨Θ, .neg C ::ₘ Λ⟩ ::ₘ H₂) (by simp [hΘ', hΛ'', hH₂, hC]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₁.negOrR B C d₂⟩
    · obtain ⟨d₁⟩ := fdeBoxDiaProves_iff.mp
        (ih₁ (⟨Γ, B ::ₘ Δ⟩ ::ₘ H₁) (by simp [hΓ', hΔ'', hH₁, hB]))
      obtain ⟨d₂⟩ := fdeBoxDiaProves_iff.mp
        (ih₂ (⟨Θ, .neg C ::ₘ Λ⟩ ::ₘ H₂) (by simp [hΘ', hΛ'', hH₂, hC]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₁.negImpR B C d₂⟩
  | orL X Y _ _ ih₁ ih₂ =>
    intro H hH
    obtain ⟨Γ₀, Δ₀, H₀, rfl, hΓ, hΔ, hH₀⟩ := fHyper_eq_cons hH.symm
    obtain ⟨A, Γ', rfl, hA, hΓ'⟩ := multiset_map_eq_cons hΓ
    obtain ⟨Γ, Θ, rfl, hΓ'', hΘ''⟩ := multiset_map_eq_add hΓ'
    obtain ⟨Δ, Λ, rfl, hΔ', hΛ'⟩ := multiset_map_eq_add hΔ
    obtain ⟨H₁, H₂, rfl, hH₁, hH₂⟩ := fHyper_eq_add hH₀
    refine FdeBoxDiaProves.of_stripNegNegL ?_
    rcases stripNegNeg_of_f_eq_or A X Y hA with ⟨B, C, hBs, hB, hC⟩ | ⟨B, C, hBs, hB, hC⟩
    · obtain ⟨d₁⟩ := fdeBoxDiaProves_iff.mp
        (ih₁ (⟨B ::ₘ Γ, Δ⟩ ::ₘ H₁) (by simp [hΓ'', hΔ', hH₁, hB]))
      obtain ⟨d₂⟩ := fdeBoxDiaProves_iff.mp
        (ih₂ (⟨C ::ₘ Θ, Λ⟩ ::ₘ H₂) (by simp [hΘ'', hΛ', hH₂, hC]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₁.orL B C d₂⟩
    · obtain ⟨d₁⟩ := fdeBoxDiaProves_iff.mp
        (ih₁ (⟨.neg B ::ₘ Γ, Δ⟩ ::ₘ H₁) (by simp [hΓ'', hΔ', hH₁, hB]))
      obtain ⟨d₂⟩ := fdeBoxDiaProves_iff.mp
        (ih₂ (⟨.neg C ::ₘ Θ, Λ⟩ ::ₘ H₂) (by simp [hΘ'', hΛ', hH₂, hC]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₁.negAndL B C d₂⟩
  | orR X Y _ ih =>
    intro H hH
    obtain ⟨Γ, Δ', H₀, rfl, hΓ, hΔ, hH₀⟩ := fHyper_eq_cons hH.symm
    obtain ⟨A, Δ, rfl, hA, hΔ'⟩ := multiset_map_eq_cons hΔ
    refine FdeBoxDiaProves.of_stripNegNegR ?_
    rcases stripNegNeg_of_f_eq_or A X Y hA with ⟨B, C, hBs, hB, hC⟩ | ⟨B, C, hBs, hB, hC⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp
        (ih (⟨Γ, B ::ₘ C ::ₘ Δ⟩ ::ₘ H₀) (by simp [hΓ, hΔ', hH₀, hB, hC]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.orR B C⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp
        (ih (⟨Γ, .neg B ::ₘ .neg C ::ₘ Δ⟩ ::ₘ H₀) (by simp [hΓ, hΔ', hH₀, hB, hC]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.negAndR B C⟩
  | impL X Y _ _ ih₁ ih₂ =>
    intro H hH
    obtain ⟨Γ₀, Δ₀, H₀, rfl, hΓ, hΔ, hH₀⟩ := fHyper_eq_cons hH.symm
    obtain ⟨A, Γ', rfl, hA, hΓ'⟩ := multiset_map_eq_cons hΓ
    obtain ⟨Γ, Θ, rfl, hΓ'', hΘ''⟩ := multiset_map_eq_add hΓ'
    obtain ⟨Δ, Λ, rfl, hΔ', hΛ'⟩ := multiset_map_eq_add hΔ
    obtain ⟨H₁, H₂, rfl, hH₁, hH₂⟩ := fHyper_eq_add hH₀
    refine FdeBoxDiaProves.of_stripNegNegL ?_
    obtain ⟨B, C, hBs, hB, hC⟩ := stripNegNeg_of_f_eq_imp A X Y hA
    obtain ⟨d₁⟩ := fdeBoxDiaProves_iff.mp (ih₁ (⟨Γ, B ::ₘ Δ⟩ ::ₘ H₁) (by simp [hΓ'', hΔ', hH₁, hB]))
    obtain ⟨d₂⟩ := fdeBoxDiaProves_iff.mp (ih₂ (⟨C ::ₘ Θ, Λ⟩ ::ₘ H₂) (by simp [hΘ'', hΛ', hH₂, hC]))
    rw [hBs]
    exact fdeBoxDiaProves_iff.mpr ⟨d₁.impL B C d₂⟩
  | impR X Y _ ih =>
    intro H hH
    obtain ⟨Γ, Δ', H₀, rfl, hΓ, hΔ, hH₀⟩ := fHyper_eq_cons hH.symm
    obtain ⟨A, Δ, rfl, hA, hΔ'⟩ := multiset_map_eq_cons hΔ
    refine FdeBoxDiaProves.of_stripNegNegR ?_
    obtain ⟨B, C, hBs, hB, hC⟩ := stripNegNeg_of_f_eq_imp A X Y hA
    obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp
      (ih (⟨B ::ₘ Γ, C ::ₘ Δ⟩ ::ₘ H₀) (by simp [hΓ, hΔ', hH₀, hB, hC]))
    rw [hBs]
    exact fdeBoxDiaProves_iff.mpr ⟨d₀.impR B C⟩
  | boxL X _ ih =>
    intro H hH
    obtain ⟨Γ₁, Δ₁, H₁, rfl, hΓ₁, hΔ₁, hH₁⟩ := fHyper_eq_cons hH.symm
    obtain ⟨A, rfl, hA⟩ := Multiset.map_eq_singleton.mp hΓ₁
    obtain rfl : Δ₁ = 0 := Multiset.map_eq_zero.mp hΔ₁
    obtain ⟨Γ, Δ, H₀, rfl, hΓ, hΔ, hH₀⟩ := fHyper_eq_cons hH₁
    refine FdeBoxDiaProves.of_stripNegNegL (A := A) (Γ := 0) (Δ := 0) ?_
    rcases stripNegNeg_of_f_eq_box A X hA with ⟨B, hBs, hB⟩ | ⟨B, hBs, hB⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp (ih (⟨B ::ₘ Γ, Δ⟩ ::ₘ H₀) (by simp [hΓ, hΔ, hH₀, hB]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.boxL B⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp
        (ih (⟨.neg B ::ₘ Γ, Δ⟩ ::ₘ H₀) (by simp [hΓ, hΔ, hH₀, hB]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.negDiaL B⟩
  | boxR X _ ih =>
    intro H hH
    obtain ⟨Γ₁, Δ₁, H₀, rfl, hΓ₁, hΔ₁, hH₀⟩ := fHyper_eq_cons hH.symm
    obtain rfl : Γ₁ = 0 := Multiset.map_eq_zero.mp hΓ₁
    obtain ⟨A, rfl, hA⟩ := Multiset.map_eq_singleton.mp hΔ₁
    refine FdeBoxDiaProves.of_stripNegNegR (A := A) (Γ := 0) (Δ := 0) ?_
    rcases stripNegNeg_of_f_eq_box A X hA with ⟨B, hBs, hB⟩ | ⟨B, hBs, hB⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp (ih (⟨0, {B}⟩ ::ₘ H₀) (by simp [hH₀, hB]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.boxR B⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp (ih (⟨0, {.neg B}⟩ ::ₘ H₀) (by simp [hH₀, hB]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.negDiaR B⟩
  | diaL X _ ih =>
    intro H hH
    obtain ⟨Γ₁, Δ₁, H₀, rfl, hΓ₁, hΔ₁, hH₀⟩ := fHyper_eq_cons hH.symm
    obtain ⟨A, rfl, hA⟩ := Multiset.map_eq_singleton.mp hΓ₁
    obtain rfl : Δ₁ = 0 := Multiset.map_eq_zero.mp hΔ₁
    refine FdeBoxDiaProves.of_stripNegNegL (A := A) (Γ := 0) (Δ := 0) ?_
    rcases stripNegNeg_of_f_eq_dia A X hA with ⟨B, hBs, hB⟩ | ⟨B, hBs, hB⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp (ih (⟨{B}, 0⟩ ::ₘ H₀) (by simp [hH₀, hB]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.diaL B⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp (ih (⟨{.neg B}, 0⟩ ::ₘ H₀) (by simp [hH₀, hB]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.negBoxL B⟩
  | diaR X _ ih =>
    intro H hH
    obtain ⟨Γ₁, Δ₁, H₁, rfl, hΓ₁, hΔ₁, hH₁⟩ := fHyper_eq_cons hH.symm
    obtain rfl : Γ₁ = 0 := Multiset.map_eq_zero.mp hΓ₁
    obtain ⟨A, rfl, hA⟩ := Multiset.map_eq_singleton.mp hΔ₁
    obtain ⟨Γ, Δ, H₀, rfl, hΓ, hΔ, hH₀⟩ := fHyper_eq_cons hH₁
    refine FdeBoxDiaProves.of_stripNegNegR (A := A) (Γ := 0) (Δ := 0) ?_
    rcases stripNegNeg_of_f_eq_dia A X hA with ⟨B, hBs, hB⟩ | ⟨B, hBs, hB⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp (ih (⟨Γ, B ::ₘ Δ⟩ ::ₘ H₀) (by simp [hΓ, hΔ, hH₀, hB]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.diaR B⟩
    · obtain ⟨d₀⟩ := fdeBoxDiaProves_iff.mp
        (ih (⟨Γ, .neg B ::ₘ Δ⟩ ::ₘ H₀) (by simp [hΓ, hΔ, hH₀, hB]))
      rw [hBs]
      exact fdeBoxDiaProves_iff.mpr ⟨d₀.negBoxR B⟩

/-- Weak syntactical embedding, backward direction (`WSynt4to2`, part 2): cut-free provability of
`fHyper H` in Restall's $\mathbf{S5}$ implies cut-free provability of `H` in
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$. -/
theorem wsynt4to2_right {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : RestallS5.Proves false (fHyper H)) : FdeBoxDiaProves false H := by
  obtain ⟨d⟩ := RestallS5.proves_iff.mp h
  exact restall_deriv_to_fdeBoxDiaProves d H rfl

/-- Strong syntactical embedding (`Synt4to2`): provability in
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ (both with cut `w = true` and cut-free `w = false`)
is equivalent to provability of `fHyper H` in Restall's $\mathbf{S5}$. -/
theorem synt4to2 (w : Bool) (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    FdeBoxDiaProves w H ↔ RestallS5.Proves w (fHyper H) := by
  refine ⟨wsynt4to2_left, fun h ↦ ?_⟩
  cases w with
  | false => exact wsynt4to2_right h
  | true => exact (wsynt4to2_right (RestallS5.Proves.cut_admissible h)).weakenCut

/-- Syntactical embedding with cut (`Synt4to2`, forward/backward cut case). -/
theorem synt4to2_withCut (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    FdeBoxDiaProves true H ↔ RestallS5.Proves true (fHyper H) :=
  synt4to2 true H

/-- Cut-free syntactical embedding (`Synt4to2`, cut-free case). -/
theorem synt4to2_cutFree (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    FdeBoxDiaProves false H ↔ RestallS5.Proves false (fHyper H) :=
  synt4to2 false H

/-- Cut admissibility for $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ (`CutAdm1`):
every derivation with cut can be replaced by a cut-free derivation. -/
theorem FdeBoxDiaProves.cut_admissible {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves true H) : FdeBoxDiaProves false H :=
  (synt4to2_cutFree H).mpr (RestallS5.Proves.cut_admissible ((synt4to2_withCut H).mp h))

end SyntacticEmbedding

/-! ### Semantical Embedding (`Sem4to2L1`, `Sem4to2L2`, `Sem4to2`) -/

section SemanticEmbedding

variable {P : Type u}

/-- Classical $\mathbf{S5}$ valuation over `P ⊕ P` induced by an
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$-valuation `val : P → W → BelnapFour`. -/
def sem4to2Val {W : Type w} (val : P → W → BelnapFour) : (P ⊕ P) → W → Bool
  | .inl p, x => (val p x).toBoolPair.1
  | .inr p, x => (val p x).toBoolPair.2

/-- Explicit formula-level correspondence (`Sem4to2L1`) for `sem4to2Val val`. -/
theorem sem4to2L1_eq {W : Type w} (val : P → W → BelnapFour) (A : FdeModalFormula P) (x : W) :
    ((A.eval val x).IsDesignated ↔ (f A).eval (sem4to2Val val) x = true) ∧
      (((FdeModalFormula.neg A).eval val x).IsDesignated ↔
        (f (.neg A)).eval (sem4to2Val val) x = true) := by
  induction A generalizing x with
  | var p =>
    refine ⟨?_, ?_⟩
    · simp only [FdeModalFormula.eval_var, f_var, RestallS5.Formula.eval_var, sem4to2Val]
      exact BelnapFour.isDesignated_iff_toBoolPair_fst (val p x)
    · simp only [FdeModalFormula.isDesignated_neg_iff, FdeModalFormula.eval_var, f_neg_var,
        RestallS5.Formula.eval_var, sem4to2Val]
      exact BelnapFour.isFalsified_iff_toBoolPair_snd (val p x)
  | neg A ih =>
    refine ⟨(ih x).2, ?_⟩
    simp only [FdeModalFormula.isDesignated_neg_iff, FdeModalFormula.isFalsified_neg_iff,
      f_neg_neg]
    exact (ih x).1
  | non A ih =>
    refine ⟨?_, ?_⟩
    · simp only [FdeModalFormula.isDesignated_non_iff, f_non, RestallS5.Formula.eval_non,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      exact not_congr (ih x).1
    · rw [FdeModalFormula.isDesignated_neg_iff, FdeModalFormula.isFalsified_non_iff,
        ← FdeModalFormula.isDesignated_neg_iff]
      simp only [f_neg_non, RestallS5.Formula.eval_non, Bool.not_eq_true', Bool.eq_false_iff,
        ne_eq]
      exact not_congr (ih x).2
  | box A ih =>
    refine ⟨?_, ?_⟩
    · simp only [FdeModalFormula.isDesignated_box_iff, f_box, RestallS5.Formula.eval_box_eq_true]
      exact forall_congr' fun y ↦ (ih y).1
    · rw [FdeModalFormula.isDesignated_neg_iff, FdeModalFormula.isFalsified_box_iff]
      simp only [← FdeModalFormula.isDesignated_neg_iff, f_neg_box,
        RestallS5.Formula.eval_dia_eq_true]
      exact exists_congr fun y ↦ (ih y).2
  | dia A ih =>
    refine ⟨?_, ?_⟩
    · simp only [FdeModalFormula.isDesignated_dia_iff, f_dia, RestallS5.Formula.eval_dia_eq_true]
      exact exists_congr fun y ↦ (ih y).1
    · rw [FdeModalFormula.isDesignated_neg_iff, FdeModalFormula.isFalsified_dia_iff]
      simp only [← FdeModalFormula.isDesignated_neg_iff, f_neg_dia,
        RestallS5.Formula.eval_box_eq_true]
      exact forall_congr' fun y ↦ (ih y).2
  | and A B ihA ihB =>
    refine ⟨?_, ?_⟩
    · simp only [FdeModalFormula.isDesignated_and_iff, f_and, RestallS5.Formula.eval_and,
        Bool.and_eq_true]
      exact and_congr (ihA x).1 (ihB x).1
    · rw [FdeModalFormula.isDesignated_neg_iff, FdeModalFormula.isFalsified_and_iff,
        ← FdeModalFormula.isDesignated_neg_iff, ← FdeModalFormula.isDesignated_neg_iff]
      simp only [f_neg_and, RestallS5.Formula.eval_or, Bool.or_eq_true]
      exact or_congr (ihA x).2 (ihB x).2
  | or A B ihA ihB =>
    refine ⟨?_, ?_⟩
    · simp only [FdeModalFormula.isDesignated_or_iff, f_or, RestallS5.Formula.eval_or,
        Bool.or_eq_true]
      exact or_congr (ihA x).1 (ihB x).1
    · rw [FdeModalFormula.isDesignated_neg_iff, FdeModalFormula.isFalsified_or_iff,
        ← FdeModalFormula.isDesignated_neg_iff, ← FdeModalFormula.isDesignated_neg_iff]
      simp only [f_neg_or, RestallS5.Formula.eval_and, Bool.and_eq_true]
      exact and_congr (ihA x).2 (ihB x).2
  | imp A B ihA ihB =>
    refine ⟨?_, ?_⟩
    · simp only [FdeModalFormula.isDesignated_imp_iff, f_imp, RestallS5.Formula.eval_imp,
        Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, imp_iff_not_or]
      exact or_congr (not_congr (ihA x).1) (ihB x).1
    · rw [FdeModalFormula.isDesignated_neg_iff, FdeModalFormula.isFalsified_imp_iff,
        ← FdeModalFormula.isDesignated_neg_iff]
      simp only [f_neg_imp, RestallS5.Formula.eval_and, Bool.and_eq_true]
      exact and_congr (ihA x).1 (ihB x).2

/-- Existential form of the forward semantic embedding (`Sem4to2L1`): every
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$-model `(W, val)` induces a classical
$\mathbf{S5}$-model `(W, val')` preserving designation via `f`. -/
theorem sem4to2_l1 {W : Type w} (val : P → W → BelnapFour) :
    ∃ val' : (P ⊕ P) → W → Bool, ∀ (A : FdeModalFormula P) (x : W),
      ((A.eval val x).IsDesignated ↔ (f A).eval val' x = true) ∧
        (((FdeModalFormula.neg A).eval val x).IsDesignated ↔
          (f (.neg A)).eval val' x = true) :=
  ⟨sem4to2Val val, sem4to2L1_eq val⟩

/-- Four-valued $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$-valuation induced by a classical
$\mathbf{S5}$-valuation `val : (P ⊕ P) → W → Bool`. -/
def fdeValOfClassical {W : Type w} (val : (P ⊕ P) → W → Bool) : P → W → BelnapFour :=
  fun p x ↦ BelnapFour.ofBool (val (.inl p) x) (val (.inr p) x)

private lemma sem4to2Val_fdeValOfClassical {W : Type w} (val : (P ⊕ P) → W → Bool) :
    sem4to2Val (fdeValOfClassical val) = val := by
  funext q x
  cases q with
  | inl p => simp [sem4to2Val, fdeValOfClassical]
  | inr p => simp [sem4to2Val, fdeValOfClassical]

/-- Explicit formula-level correspondence (`Sem4to2L2`) for `fdeValOfClassical val`. -/
theorem sem4to2L2_eq {W : Type w} (val : (P ⊕ P) → W → Bool) (A : FdeModalFormula P) (x : W) :
    ((f A).eval val x = true ↔ (A.eval (fdeValOfClassical val) x).IsDesignated) ∧
      ((f (.neg A)).eval val x = true ↔
        ((FdeModalFormula.neg A).eval (fdeValOfClassical val) x).IsDesignated) := by
  have h := sem4to2L1_eq (fdeValOfClassical val) A x
  rw [sem4to2Val_fdeValOfClassical] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- Existential form of the backward semantic embedding (`Sem4to2L2`): every classical
$\mathbf{S5}$-model `(W, val)` over `P ⊕ P` induces an
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$-model `(W, val')` preserving truth via `f`. -/
theorem sem4to2_l2 {W : Type w} (val : (P ⊕ P) → W → Bool) :
    ∃ val' : P → W → BelnapFour, ∀ (A : FdeModalFormula P) (x : W),
      ((f A).eval val x = true ↔ (A.eval val' x).IsDesignated) ∧
        ((f (.neg A)).eval val x = true ↔
          ((FdeModalFormula.neg A).eval val' x).IsDesignated) :=
  ⟨fdeValOfClassical val, sem4to2L2_eq val⟩

private lemma fdeSequent_holdsIn_iff_restall {W : Type w} (val : P → W → BelnapFour)
    (S : RestallS5.Sequent (FdeModalFormula P)) :
    FdeModalFormula.Sequent.HoldsIn val S ↔
      RestallS5.Sequent.HoldsIn (sem4to2Val val) (fSeq S) := by
  simp only [FdeModalFormula.Sequent.holdsIn_iff, FdeModalFormula.Sequent.holdsAt_iff,
    RestallS5.Sequent.holdsIn_iff, RestallS5.Sequent.holdsAt_iff, fSeq_ant, fSeq_suc,
    Multiset.mem_map]
  constructor
  · intro h w hA
    obtain ⟨B, hB, hb⟩ := h w fun A hAm ↦
      ((sem4to2L1_eq val A w).1).mpr (hA (f A) ⟨A, hAm, rfl⟩)
    exact ⟨f B, ⟨B, hB, rfl⟩, ((sem4to2L1_eq val B w).1).mp hb⟩
  · intro h w hA
    obtain ⟨B', ⟨B, hB, rfl⟩, hb⟩ := h w fun A' ⟨A, hAm, hAe⟩ ↦
      hAe ▸ ((sem4to2L1_eq val A w).1).mp (hA A hAm)
    exact ⟨B, hB, ((sem4to2L1_eq val B w).1).mpr hb⟩

private lemma fdeHyper_holdsIn_iff_restall {W : Type w} (val : P → W → BelnapFour)
    (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    FdeModalFormula.Hyper.HoldsIn val H ↔
      RestallS5.Hypersequent.HoldsIn (sem4to2Val val) (fHyper H) := by
  simp only [FdeModalFormula.Hyper.holdsIn_iff, RestallS5.Hypersequent.holdsIn_iff,
    fHyper_eq_map, Multiset.mem_map]
  constructor
  · rintro ⟨S, hS, hs⟩
    exact ⟨fSeq S, ⟨S, hS, rfl⟩, (fdeSequent_holdsIn_iff_restall val S).mp hs⟩
  · rintro ⟨S', ⟨S, hS, rfl⟩, hs⟩
    exact ⟨S, hS, (fdeSequent_holdsIn_iff_restall val S).mpr hs⟩

private lemma restallHyper_holdsIn_iff_fde {W : Type w} (val : (P ⊕ P) → W → Bool)
    (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    RestallS5.Hypersequent.HoldsIn val (fHyper H) ↔
      FdeModalFormula.Hyper.HoldsIn (fdeValOfClassical val) H := by
  have h := fdeHyper_holdsIn_iff_restall (fdeValOfClassical val) H
  rw [sem4to2Val_fdeValOfClassical] at h
  exact h.symm

/-- Hypersequent semantic embedding (`Sem4to2`): a hypersequent `H` is
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$-valid iff `fHyper H` is classical
$\mathbf{S5}$-valid. -/
theorem sem4to2_hyper (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    FdeModalFormula.Hyper.Valid H ↔ RestallS5.Hypersequent.Valid (fHyper H) := by
  rw [FdeModalFormula.Hyper.valid_iff, RestallS5.Hypersequent.valid_iff]
  constructor
  · intro hv W _ val
    exact (restallHyper_holdsIn_iff_fde val H).mpr (hv W (fdeValOfClassical val))
  · intro hv W _ val
    exact (fdeHyper_holdsIn_iff_restall val H).mpr (hv W (sem4to2Val val))

/-- Formula semantic embedding (`Sem4to2`): an $\mathscr{L}_{\Box\Diamond}^\neg$-formula `A` is
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$-valid iff `f A` is classical
$\mathbf{S5}$-valid. -/
theorem sem4to2 (A : FdeModalFormula P) :
    A.Valid ↔ RestallS5.Formula.Valid (f A) := by
  rw [FdeModalFormula.valid_iff_hyper_valid, RestallS5.Formula.valid_def, sem4to2_hyper,
    fHyper_singleton_formula]

end SemanticEmbedding

/-! ### Soundness, Completeness (`FDES5SoundCompl`), Universe Invariance, and Decidability -/

section CompletenessAndDecidability

variable {P : Type u}

/-- Soundness and completeness of $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ for hypersequents
(`FDES5SoundCompl`), for both `w = false` (cut-free) and `w = true` (with cut). -/
theorem fdeBoxDia_proves_iff_valid (w : Bool)
    (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    FdeBoxDiaProves w H ↔ FdeModalFormula.Hyper.Valid H :=
  (synt4to2 w H).trans ((RestallS5.proves_iff_valid w (fHyper H)).trans (sem4to2_hyper H).symm)

/-- Cut-free soundness and completeness of $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ for
hypersequents. -/
theorem fdeBoxDia_cutFree_proves_iff_valid (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    FdeBoxDiaProves false H ↔ FdeModalFormula.Hyper.Valid H :=
  fdeBoxDia_proves_iff_valid false H

/-- Soundness and completeness of $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ with cut for
hypersequents. -/
theorem fdeBoxDia_withCut_proves_iff_valid (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    FdeBoxDiaProves true H ↔ FdeModalFormula.Hyper.Valid H :=
  fdeBoxDia_proves_iff_valid true H

/-- Soundness and completeness of $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ for single
formulas (`FDES5SoundCompl`), parametrized by `w : Bool`. -/
theorem fdeBoxDia_sound_and_complete (w : Bool) (A : FdeModalFormula P) :
    FdeBoxDiaProves w ({⟨0, {A}⟩} : RestallS5.Hypersequent (FdeModalFormula P)) ↔ A.Valid :=
  (fdeBoxDia_proves_iff_valid w {⟨0, {A}⟩}).trans (FdeModalFormula.valid_iff_hyper_valid A).symm

/-- Cut-free soundness and completeness of $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ for
single formulas. -/
theorem fdeBoxDia_cutFree_sound_and_complete (A : FdeModalFormula P) :
    FdeBoxDiaProves false ({⟨0, {A}⟩} : RestallS5.Hypersequent (FdeModalFormula P)) ↔ A.Valid :=
  fdeBoxDia_sound_and_complete false A

/-- Soundness and completeness of $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ with cut for
single formulas. -/
theorem fdeBoxDia_withCut_sound_and_complete (A : FdeModalFormula P) :
    FdeBoxDiaProves true ({⟨0, {A}⟩} : RestallS5.Hypersequent (FdeModalFormula P)) ↔ A.Valid :=
  fdeBoxDia_sound_and_complete true A

/-- Universe invariance of $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ hypersequent validity
across arbitrary world universes `Type w`. -/
theorem fdeBoxDia_valid_iff_forall_univ (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    FdeModalFormula.Hyper.Valid H ↔
      ∀ (W : Type w) [Nonempty W] (val : P → W → BelnapFour),
        FdeModalFormula.Hyper.HoldsIn val H := by
  constructor
  · intro h W _ val
    have hrest : RestallS5.Hypersequent.Valid (fHyper H) := (sem4to2_hyper H).mp h
    exact (fdeHyper_holdsIn_iff_restall val H).mpr
      ((RestallS5.Hypersequent.valid_iff_forall_univ.{u, w} (fHyper H)).mp hrest W
        (sem4to2Val val))
  · intro h
    refine (sem4to2_hyper H).mpr
      ((RestallS5.Hypersequent.valid_iff_forall_univ.{u, w} (fHyper H)).mpr fun W _ val ↦ ?_)
    exact (restallHyper_holdsIn_iff_fde val H).mpr (h W (fdeValOfClassical val))

/-- Universe invariance of $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ single-formula validity
across arbitrary world universes `Type w`. -/
theorem fdeBoxDia_formula_valid_iff_forall_univ (A : FdeModalFormula P) :
    A.Valid ↔
      ∀ (W : Type w) [Nonempty W] (val : P → W → BelnapFour) (x : W),
        (A.eval val x).IsDesignated := by
  rw [FdeModalFormula.valid_iff_hyper_valid, fdeBoxDia_valid_iff_forall_univ.{u, w}]
  simp

section Decidability

variable [DecidableEq P]

/-- Computable decision procedure for $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ hypersequent
validity via Petrukhin's embedding `fHyper` and `RestallS5.decideHyper`. -/
def decideFdeBoxDiaHyper (H : RestallS5.Hypersequent (FdeModalFormula P)) : Bool :=
  RestallS5.decideHyper (fHyper H)

/-- Computable decision procedure for $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ formula
validity via Petrukhin's embedding `f` and `RestallS5.decideFormula`. -/
def decideFdeBoxDiaFormula (A : FdeModalFormula P) : Bool :=
  RestallS5.decideFormula (f A)

/-- Definitional equation for `decideFdeBoxDiaHyper`. -/
theorem decideFdeBoxDiaHyper_def (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    decideFdeBoxDiaHyper H = RestallS5.decideHyper (fHyper H) := by rfl

/-- Definitional equation for `decideFdeBoxDiaFormula`. -/
theorem decideFdeBoxDiaFormula_def (A : FdeModalFormula P) :
    decideFdeBoxDiaFormula A = RestallS5.decideFormula (f A) := by rfl

/-- Correctness of `decideFdeBoxDiaHyper` with respect to `FdeModalFormula.Hyper.Valid`. -/
theorem decideFdeBoxDiaHyper_eq_true_iff (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    decideFdeBoxDiaHyper H = true ↔ FdeModalFormula.Hyper.Valid H := by
  rw [decideFdeBoxDiaHyper_def, RestallS5.decideHyper_eq_true_iff, sem4to2_hyper]

/-- Correctness of `decideFdeBoxDiaFormula` with respect to `FdeModalFormula.Valid`. -/
theorem decideFdeBoxDiaFormula_eq_true_iff (A : FdeModalFormula P) :
    decideFdeBoxDiaFormula A = true ↔ A.Valid := by
  rw [decideFdeBoxDiaFormula_def, RestallS5.decideFormula_eq_true_iff, sem4to2]

/-- Computable decidability of $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ hypersequent
validity. -/
instance instDecidableFdeHyperValid (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    Decidable (FdeModalFormula.Hyper.Valid H) :=
  decidable_of_iff (decideFdeBoxDiaHyper H = true) (decideFdeBoxDiaHyper_eq_true_iff H)

/-- Computable decidability of $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ formula validity. -/
instance instDecidableFdeFormulaValid (A : FdeModalFormula P) : Decidable A.Valid :=
  decidable_of_iff (decideFdeBoxDiaFormula A = true) (decideFdeBoxDiaFormula_eq_true_iff A)

/-- Computable decidability of $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ hypersequent
provability (with or without cut). -/
instance instDecidableFdeBoxDiaProves (w : Bool)
    (H : RestallS5.Hypersequent (FdeModalFormula P)) : Decidable (FdeBoxDiaProves w H) :=
  decidable_of_iff (FdeModalFormula.Hyper.Valid H) (fdeBoxDia_proves_iff_valid w H).symm

/-- Computable decidability of $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ single-formula
provability (with or without cut). -/
instance instDecidableFdeBoxDiaFormulaProves (w : Bool) (A : FdeModalFormula P) :
    Decidable (FdeBoxDiaProves w ({⟨0, {A}⟩} : RestallS5.Hypersequent (FdeModalFormula P))) :=
  decidable_of_iff A.Valid (fdeBoxDia_sound_and_complete w A).symm

end Decidability

end CompletenessAndDecidability

/-! ### Non-Vacuity Witnesses -/

section Examples

variable {P : Type u}

/-- Non-tautology witness: De Morgan excluded middle `p ∨ ¬p` is not valid in
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$. -/
theorem fdeBoxDia_not_valid_lem (p : P) :
    ¬ FdeModalFormula.Valid (.or (.var p) (.neg (.var p))) := by
  intro hv
  rw [FdeModalFormula.valid_iff] at hv
  have hn := hv (ULift.{u} Unit) (fun _ _ ↦ .n) ⟨()⟩
  rw [FdeModalFormula.isDesignated_or_iff, FdeModalFormula.isDesignated_neg_iff,
    FdeModalFormula.eval_var] at hn
  rcases hn with hd | hf
  · exact absurd hd (by decide)
  · exact absurd hf BelnapFour.not_isFalsified_n

/-- Boolean excluded middle `p ∨ ~p` is valid in
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$. -/
theorem fdeBoxDia_valid_boolean_lem (p : P) :
    FdeModalFormula.Valid (.or (.var p) (.non (.var p))) := by
  rw [FdeModalFormula.valid_iff]
  intro W _ val w
  rw [FdeModalFormula.isDesignated_or_iff, FdeModalFormula.isDesignated_non_iff]
  exact Classical.em _

/-- Cut-free derivability of the modal $\mathrm{T}$ schema `□A → A` in
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$. -/
theorem fdeBoxDia_proves_axiomT (A : FdeModalFormula P) :
    FdeBoxDiaProves false
      ({⟨0, {.imp (.box A) A}⟩} : RestallS5.Hypersequent (FdeModalFormula P)) := by
  refine (fdeBoxDia_cutFree_sound_and_complete (.imp (.box A) A)).mpr ?_
  rw [FdeModalFormula.valid_iff]
  intro W _ val w
  rw [FdeModalFormula.isDesignated_imp_iff, FdeModalFormula.isDesignated_box_iff]
  exact fun h ↦ h w

end Examples

end Papers.arxiv_2610_08323
