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

public import PaperLib.Logic.ProofTheory.RestallS5
public import PaperLib.Order.Lattice.BelnapExpansions

/-!
# Languages and Kripke Semantics for Belnapian $\mathbf{S5}$ and Essence/Accident Modalities

This module formalizes Section 2 (Definitions 2.1–2.7) of Yaroslav Petrukhin's paper
"Essence and accident modalities meet Belnapian truth values" (`arXiv:2610.08323v1`) on canonical
shared carriers `BelnapFour` (`PaperLib.Order.Lattice.BelnapBilattice` /
`PaperLib.Order.Lattice.BelnapExpansions`) and `RestallS5`
(`PaperLib.Logic.ProofTheory.RestallS5`):

- Classical $\mathbf{S5}$ modal language $\mathscr{L}_{\Box\Diamond}$ (`RestallS5.Formula`) and
  two-valued essence/accident abbreviations (`classicalCirc`, `classicalBullet`,
  `classicalFalsEss`, `classicalFalsAcc`).
- Four-valued modal language $\mathscr{L}_{\Box\Diamond}^\neg$ (`FdeModalFormula`) and
  $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$-models with all 14 support conditions and truth
  tables.
- Four-valued essence/accident language $\mathscr{L}_{\circ\bullet}^\neg$ (`EssenceFormula`) with
  all 24 modal operators $\star_I$ ($I \in \{T, F\}$) and $\star_i$ ($i \in \{t, b, n, f\}$),
  $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$-models, semantic entailment, and hypersequent/formula
  validity.

## Main declarations

- `Papers.arxiv_2610_08323.classicalCirc`, `classicalBullet`, `classicalFalsEss`,
  `classicalFalsAcc`: two-valued essence/accident connectives in $\mathscr{L}_{\Box\Diamond}$.
- `Papers.arxiv_2610_08323.FdeModalFormula`, `FdeModalFormula.eval`,
  `FdeModalFormula.Entails`, `FdeModalFormula.Valid`, `FdeModalFormula.Hyper.HoldsIn`,
  `FdeModalFormula.Hyper.Valid`.
- `Papers.arxiv_2610_08323.ModalKind`, `SupportIndex`, `EssenceFormula`,
  `EssenceFormula.eval`, `EssenceFormula.Entails`, `EssenceFormula.Valid`,
  `EssenceFormula.Hyper.HoldsIn`, `EssenceFormula.Hyper.Valid`.

## Source correspondence

- `Essense.tex` (`\label{Kripkeval}`, L139–158):
  `RestallS5.Formula`, `RestallS5.Formula.Entails`, `RestallS5.Formula.Valid`, `classicalCirc`,
  `classicalBullet`, `classicalFalsEss`, `classicalFalsAcc`, `eval_classicalCirc_eq_true`,
  `eval_classicalBullet_eq_true`, `eval_classicalFalsEss_eq_true`,
  `eval_classicalFalsAcc_eq_true`.
- `Essense.tex` (`\label{TruthVal}`, L160–162): `BelnapFour`,
  `BelnapFour.IsDesignated`, `BelnapFour.IsFalsified`.
- `Essense.tex` (`\label{KripkeNelsonval}`,
  L165–218): `FdeModalFormula`, `FdeModalFormula.eval`, and its 14 support/truth-table lemmas.
- `Essense.tex` (`\label{KripkeBelpanEA}`, L221–261):
  `ModalKind`, `SupportIndex`, `EssenceFormula`, `EssenceFormula.eval`, `EssenceFormula.Entails`,
  `EssenceFormula.Valid`, `EssenceFormula.Hyper.HoldsIn`, `EssenceFormula.Hyper.Valid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08323

universe u w

/-! ### Classical S5 Essence and Accident Modalities -/

section ClassicalEssence

variable {Q : Type u} {W : Type w}

/-- Two-valued "essentially true" modality $\circ A := A \to \Box A$ in
$\mathscr{L}_{\Box\Diamond}$. -/
def classicalCirc (A : RestallS5.Formula Q) : RestallS5.Formula Q := .imp A (.box A)

/-- Two-valued "accidentally true" modality $\bullet A := A \wedge \Diamond {\sim} A$ in
$\mathscr{L}_{\Box\Diamond}$. -/
def classicalBullet (A : RestallS5.Formula Q) : RestallS5.Formula Q := .and A (.dia (.non A))

/-- Two-valued "essentially false" modality
$\widetilde{\circ} A := {\sim} A \to \Box {\sim} A$ in $\mathscr{L}_{\Box\Diamond}$. -/
def classicalFalsEss (A : RestallS5.Formula Q) : RestallS5.Formula Q :=
  .imp (.non A) (.box (.non A))

/-- Two-valued "accidentally false" modality
$\widetilde{\bullet} A := {\sim} A \wedge \Diamond A$ in $\mathscr{L}_{\Box\Diamond}$. -/
def classicalFalsAcc (A : RestallS5.Formula Q) : RestallS5.Formula Q := .and (.non A) (.dia A)

/-- Definitional equation for `classicalCirc`. -/
theorem classicalCirc_def (A : RestallS5.Formula Q) :
    classicalCirc A = .imp A (.box A) := by rfl

/-- Definitional equation for `classicalBullet`. -/
theorem classicalBullet_def (A : RestallS5.Formula Q) :
    classicalBullet A = .and A (.dia (.non A)) := by rfl

/-- Definitional equation for `classicalFalsEss`. -/
theorem classicalFalsEss_def (A : RestallS5.Formula Q) :
    classicalFalsEss A = .imp (.non A) (.box (.non A)) := by rfl

/-- Definitional equation for `classicalFalsAcc`. -/
theorem classicalFalsAcc_def (A : RestallS5.Formula Q) :
    classicalFalsAcc A = .and (.non A) (.dia A) := by rfl

@[simp, grind =]
theorem eval_classicalCirc_eq_true (val : Q → W → Bool) (w : W) (A : RestallS5.Formula Q) :
    (classicalCirc A).eval val w = true ↔
      A.eval val w = false ∨ ∀ y : W, A.eval val y = true := by
  simp [classicalCirc]

@[simp, grind =]
theorem eval_classicalBullet_eq_true (val : Q → W → Bool) (w : W) (A : RestallS5.Formula Q) :
    (classicalBullet A).eval val w = true ↔
      A.eval val w = true ∧ ∃ y : W, A.eval val y = false := by
  simp [classicalBullet]

@[simp, grind =]
theorem eval_classicalFalsEss_eq_true (val : Q → W → Bool) (w : W) (A : RestallS5.Formula Q) :
    (classicalFalsEss A).eval val w = true ↔
      A.eval val w = true ∨ ∀ y : W, A.eval val y = false := by
  simp [classicalFalsEss]

@[simp, grind =]
theorem eval_classicalFalsAcc_eq_true (val : Q → W → Bool) (w : W) (A : RestallS5.Formula Q) :
    (classicalFalsAcc A).eval val w = true ↔
      A.eval val w = false ∧ ∃ y : W, A.eval val y = true := by
  simp [classicalFalsAcc]

end ClassicalEssence

private noncomputable def propBool (p : Prop) : Bool :=
  @decide p (Classical.propDecidable p)

private lemma propBool_eq_true (p : Prop) : propBool p = true ↔ p :=
  iff_of_eq (@decide_eq_true_eq p (Classical.propDecidable p))

/-! ### Four-Valued S5 Modal Language $\mathscr{L}_{\Box\Diamond}^\neg$ -/

/-- Formulas of the four-valued $\mathbf{S5}$ modal language $\mathscr{L}_{\Box\Diamond}^\neg$ over
propositional variables `P`. -/
inductive FdeModalFormula (P : Type u) : Type u
  /-- Atomic proposition `p`. -/
  | var (p : P) : FdeModalFormula P
  /-- De Morgan negation `¬ A`. -/
  | neg (A : FdeModalFormula P) : FdeModalFormula P
  /-- Boolean negation `~ A`. -/
  | non (A : FdeModalFormula P) : FdeModalFormula P
  /-- Necessity `□ A`. -/
  | box (A : FdeModalFormula P) : FdeModalFormula P
  /-- Possibility `◇ A`. -/
  | dia (A : FdeModalFormula P) : FdeModalFormula P
  /-- Conjunction `A ∧ B`. -/
  | and (A B : FdeModalFormula P) : FdeModalFormula P
  /-- Disjunction `A ∨ B`. -/
  | or (A B : FdeModalFormula P) : FdeModalFormula P
  /-- Implication `A → B`. -/
  | imp (A B : FdeModalFormula P) : FdeModalFormula P
  deriving DecidableEq

namespace FdeModalFormula

section Eval

variable {P : Type u} {W : Type w}

/-- Inhabited instance using `default` atom. -/
instance [Inhabited P] : Inhabited (FdeModalFormula P) := ⟨.var default⟩

/-- Nontriviality whenever `P` is nonempty. -/
instance [Nonempty P] : Nontrivial (FdeModalFormula P) :=
  let ⟨p⟩ := ‹Nonempty P›; ⟨⟨.var p, .neg (.var p), by rintro ⟨⟩⟩⟩

/-- Valuation in an $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$-model `(W, val)` returning a
truth value in `BelnapFour`. -/
noncomputable def eval (val : P → W → BelnapFour) (w : W) : FdeModalFormula P → BelnapFour
  | .var p => val p w
  | .neg A => (A.eval val w).neg
  | .non A => (A.eval val w).boolNeg
  | .box A => BelnapFour.ofBool
      (propBool (∀ y : W, (A.eval val y).IsDesignated))
      (propBool (∃ y : W, (A.eval val y).IsFalsified))
  | .dia A => BelnapFour.ofBool
      (propBool (∃ y : W, (A.eval val y).IsDesignated))
      (propBool (∀ y : W, (A.eval val y).IsFalsified))
  | .and A B => A.eval val w ⊓ B.eval val w
  | .or A B => A.eval val w ⊔ B.eval val w
  | .imp A B => (A.eval val w).hbeImp (B.eval val w)

private lemma eval_def (val : P → W → BelnapFour) (w : W) (A : FdeModalFormula P) :
    A.eval val w = match A with
      | .var p => val p w | .neg B => (B.eval val w).neg | .non B => (B.eval val w).boolNeg
      | .box B => BelnapFour.ofBool
          (propBool (∀ y : W, (B.eval val y).IsDesignated))
          (propBool (∃ y : W, (B.eval val y).IsFalsified))
      | .dia B => BelnapFour.ofBool
          (propBool (∃ y : W, (B.eval val y).IsDesignated))
          (propBool (∀ y : W, (B.eval val y).IsFalsified))
      | .and B C => B.eval val w ⊓ C.eval val w | .or B C => B.eval val w ⊔ C.eval val w
      | .imp B C => (B.eval val w).hbeImp (C.eval val w) := by cases A <;> rfl

@[simp, grind =] theorem eval_var (val : P → W → BelnapFour) (w : W) (p : P) :
    (var p).eval val w = val p w := by rfl
@[simp, grind =] theorem eval_neg (val : P → W → BelnapFour) (w : W) (A : FdeModalFormula P) :
    (neg A).eval val w = (A.eval val w).neg := by rfl
@[simp, grind =] theorem eval_non (val : P → W → BelnapFour) (w : W) (A : FdeModalFormula P) :
    (non A).eval val w = (A.eval val w).boolNeg := by rfl
@[simp, grind =] theorem eval_and (val : P → W → BelnapFour) (w : W) (A B : FdeModalFormula P) :
    (and A B).eval val w = A.eval val w ⊓ B.eval val w := by rfl
@[simp, grind =] theorem eval_or (val : P → W → BelnapFour) (w : W) (A B : FdeModalFormula P) :
    (or A B).eval val w = A.eval val w ⊔ B.eval val w := by rfl
@[simp, grind =] theorem eval_imp (val : P → W → BelnapFour) (w : W) (A B : FdeModalFormula P) :
    (imp A B).eval val w = (A.eval val w).hbeImp (B.eval val w) := by rfl

@[grind =] theorem isDesignated_neg_iff (val : P → W → BelnapFour) (w : W)
    (A : FdeModalFormula P) :
    ((neg A).eval val w).IsDesignated ↔ (A.eval val w).IsFalsified := by
  rw [eval_neg, BelnapFour.isDesignated_neg_iff]
@[grind =] theorem isFalsified_neg_iff (val : P → W → BelnapFour) (w : W)
    (A : FdeModalFormula P) :
    ((neg A).eval val w).IsFalsified ↔ (A.eval val w).IsDesignated := by
  rw [eval_neg, BelnapFour.isFalsified_neg_iff]
@[grind =] theorem isDesignated_non_iff (val : P → W → BelnapFour) (w : W)
    (A : FdeModalFormula P) :
    ((non A).eval val w).IsDesignated ↔ ¬(A.eval val w).IsDesignated := by
  rw [eval_non, BelnapFour.isDesignated_boolNeg_iff]
@[grind =] theorem isFalsified_non_iff (val : P → W → BelnapFour) (w : W)
    (A : FdeModalFormula P) :
    ((non A).eval val w).IsFalsified ↔ ¬(A.eval val w).IsFalsified := by
  rw [eval_non, BelnapFour.isFalsified_boolNeg_iff]
@[grind =] theorem isDesignated_box_iff (val : P → W → BelnapFour) (w : W)
    (A : FdeModalFormula P) :
    ((box A).eval val w).IsDesignated ↔ ∀ y : W, (A.eval val y).IsDesignated := by
  rw [eval_def, BelnapFour.isDesignated_iff_toBoolPair_fst, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isFalsified_box_iff (val : P → W → BelnapFour) (w : W)
    (A : FdeModalFormula P) :
    ((box A).eval val w).IsFalsified ↔ ∃ y : W, (A.eval val y).IsFalsified := by
  rw [eval_def, BelnapFour.isFalsified_iff_toBoolPair_snd, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isDesignated_dia_iff (val : P → W → BelnapFour) (w : W)
    (A : FdeModalFormula P) :
    ((dia A).eval val w).IsDesignated ↔ ∃ y : W, (A.eval val y).IsDesignated := by
  rw [eval_def, BelnapFour.isDesignated_iff_toBoolPair_fst, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isFalsified_dia_iff (val : P → W → BelnapFour) (w : W)
    (A : FdeModalFormula P) :
    ((dia A).eval val w).IsFalsified ↔ ∀ y : W, (A.eval val y).IsFalsified := by
  rw [eval_def, BelnapFour.isFalsified_iff_toBoolPair_snd, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isDesignated_and_iff (val : P → W → BelnapFour) (w : W)
    (A B : FdeModalFormula P) :
    ((and A B).eval val w).IsDesignated ↔
      (A.eval val w).IsDesignated ∧ (B.eval val w).IsDesignated := by
  rw [eval_and, BelnapFour.isDesignated_inf_iff]
@[grind =] theorem isFalsified_and_iff (val : P → W → BelnapFour) (w : W)
    (A B : FdeModalFormula P) :
    ((and A B).eval val w).IsFalsified ↔
      (A.eval val w).IsFalsified ∨ (B.eval val w).IsFalsified := by
  rw [eval_and, BelnapFour.isFalsified_inf_iff]
@[grind =] theorem isDesignated_or_iff (val : P → W → BelnapFour) (w : W)
    (A B : FdeModalFormula P) :
    ((or A B).eval val w).IsDesignated ↔
      (A.eval val w).IsDesignated ∨ (B.eval val w).IsDesignated := by
  rw [eval_or, BelnapFour.isDesignated_sup_iff]
@[grind =] theorem isFalsified_or_iff (val : P → W → BelnapFour) (w : W)
    (A B : FdeModalFormula P) :
    ((or A B).eval val w).IsFalsified ↔
      (A.eval val w).IsFalsified ∧ (B.eval val w).IsFalsified := by
  rw [eval_or, BelnapFour.isFalsified_sup_iff]
@[grind =] theorem isDesignated_imp_iff (val : P → W → BelnapFour) (w : W)
    (A B : FdeModalFormula P) :
    ((imp A B).eval val w).IsDesignated ↔
      ((A.eval val w).IsDesignated → (B.eval val w).IsDesignated) := by
  rw [eval_imp, BelnapFour.isDesignated_hbeImp_iff]
@[grind =] theorem isFalsified_imp_iff (val : P → W → BelnapFour) (w : W)
    (A B : FdeModalFormula P) :
    ((imp A B).eval val w).IsFalsified ↔
      (A.eval val w).IsDesignated ∧ (B.eval val w).IsFalsified := by
  rw [eval_imp, BelnapFour.isFalsified_hbeImp_iff]

end Eval

section Validity

variable {P : Type u}

/-- Local satisfaction of a sequent `S` over $\mathscr{L}_{\Box\Diamond}^\neg$ at world `w`. -/
def Sequent.HoldsAt {W : Type w} (val : P → W → BelnapFour) (w : W)
    (S : RestallS5.Sequent (FdeModalFormula P)) : Prop :=
  (∀ A ∈ S.ant, (A.eval val w).IsDesignated) → ∃ B ∈ S.suc, (B.eval val w).IsDesignated

@[simp, grind =]
theorem Sequent.holdsAt_iff {W : Type w} {val : P → W → BelnapFour} {w : W}
    {S : RestallS5.Sequent (FdeModalFormula P)} :
    Sequent.HoldsAt val w S ↔
      ((∀ A ∈ S.ant, (A.eval val w).IsDesignated) →
        ∃ B ∈ S.suc, (B.eval val w).IsDesignated) := Iff.rfl

/-- Global satisfaction of a sequent `S` over $\mathscr{L}_{\Box\Diamond}^\neg$ in `(W, val)`. -/
def Sequent.HoldsIn {W : Type w} (val : P → W → BelnapFour)
    (S : RestallS5.Sequent (FdeModalFormula P)) : Prop :=
  ∀ w : W, Sequent.HoldsAt val w S

@[simp, grind =]
theorem Sequent.holdsIn_iff {W : Type w} {val : P → W → BelnapFour}
    {S : RestallS5.Sequent (FdeModalFormula P)} :
    Sequent.HoldsIn val S ↔ ∀ w : W, Sequent.HoldsAt val w S := Iff.rfl

/-- Disjunctive satisfaction of a hypersequent `H` over $\mathscr{L}_{\Box\Diamond}^\neg$. -/
def Hyper.HoldsIn {W : Type w} (val : P → W → BelnapFour)
    (H : RestallS5.Hypersequent (FdeModalFormula P)) : Prop :=
  ∃ S ∈ H, Sequent.HoldsIn val S

@[simp, grind =]
theorem Hyper.holdsIn_iff {W : Type w} {val : P → W → BelnapFour}
    {H : RestallS5.Hypersequent (FdeModalFormula P)} :
    Hyper.HoldsIn val H ↔ ∃ S ∈ H, Sequent.HoldsIn val S := Iff.rfl

/-- Universal $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$-validity of a hypersequent `H`. -/
def Hyper.Valid (H : RestallS5.Hypersequent (FdeModalFormula P)) : Prop :=
  ∀ (W : Type u) [Nonempty W] (val : P → W → BelnapFour), Hyper.HoldsIn val H

theorem Hyper.valid_iff {H : RestallS5.Hypersequent (FdeModalFormula P)} :
    Hyper.Valid H ↔
      ∀ (W : Type u) [Nonempty W] (val : P → W → BelnapFour), Hyper.HoldsIn val H := Iff.rfl

/-- Entailment $\Gamma \models_{\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}} \Delta$. -/
def Entails (Γ Δ : Multiset (FdeModalFormula P)) : Prop :=
  Hyper.Valid ({⟨Γ, Δ⟩} : RestallS5.Hypersequent (FdeModalFormula P))

theorem entails_iff (Γ Δ : Multiset (FdeModalFormula P)) :
    Entails Γ Δ ↔
      ∀ (W : Type u) [Nonempty W] (val : P → W → BelnapFour) (w : W),
        (∀ A ∈ Γ, (A.eval val w).IsDesignated) →
          ∃ B ∈ Δ, (B.eval val w).IsDesignated := by
  simp [Entails, Hyper.Valid]

theorem entails_iff_hyper_valid (Γ Δ : Multiset (FdeModalFormula P)) :
    Entails Γ Δ ↔ Hyper.Valid ({⟨Γ, Δ⟩} : RestallS5.Hypersequent (FdeModalFormula P)) :=
  Iff.rfl

/-- Validity of a single $\mathscr{L}_{\Box\Diamond}^\neg$-formula `A`. -/
def Valid (A : FdeModalFormula P) : Prop :=
  Hyper.Valid ({⟨0, {A}⟩} : RestallS5.Hypersequent (FdeModalFormula P))

theorem valid_iff (A : FdeModalFormula P) :
    A.Valid ↔ ∀ (W : Type u) [Nonempty W] (val : P → W → BelnapFour) (w : W),
      (A.eval val w).IsDesignated := by
  simp [Valid, Hyper.Valid]

theorem valid_iff_hyper_valid (A : FdeModalFormula P) :
    A.Valid ↔ Hyper.Valid ({⟨0, {A}⟩} : RestallS5.Hypersequent (FdeModalFormula P)) :=
  Iff.rfl

theorem Hyper.ne_zero_of_valid {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : Hyper.Valid H) : H ≠ 0 := by
  intro h0; subst h0
  obtain ⟨S, hS, _⟩ := h (ULift.{u} Unit) (fun _ _ ↦ .f)
  exact Multiset.notMem_zero S hS

end Validity

end FdeModalFormula

/-! ### Four-Valued Essence and Accident Language $\mathscr{L}_{\circ\bullet}^\neg$ -/

/-- The four qualitative modes of essence and accident modalities:
`ess` ($\circ$), `acc` ($\bullet$), `nonEss` ($\widetilde{\circ}$), and `nonAcc`
($\widetilde{\bullet}$). -/
inductive ModalKind : Type
  /-- Essentially taking a truth value/component ($\circ$). -/
  | ess : ModalKind
  /-- Accidentally taking a truth value/component ($\bullet$). -/
  | acc : ModalKind
  /-- Essentially not taking a truth value/component ($\widetilde{\circ}$). -/
  | nonEss : ModalKind
  /-- Accidentally not taking a truth value/component ($\widetilde{\bullet}$). -/
  | nonAcc : ModalKind
  deriving DecidableEq, Repr

/-- Classical truth/falsity support component index $I \in \{T, F\}$. -/
inductive SupportIndex : Type
  /-- Positive support $T$ (designated, $\{t, b\}$). -/
  | pos : SupportIndex
  /-- Negative support $F$ (falsified, $\{f, b\}$). -/
  | neg : SupportIndex
  deriving DecidableEq, Repr

namespace SupportIndex

/-- Boolean dual of a support component index (${\sim} T = F$ and ${\sim} F = T$). -/
@[expose] def dual : SupportIndex → SupportIndex
  | .pos => .neg
  | .neg => .pos

@[simp, grind =]
theorem dual_dual (I : SupportIndex) : I.dual.dual = I := by cases I <;> rfl

/-- Membership of $I \in \{T, F\}$ in a Belnap–Dunn truth value `x : BelnapFour`. -/
@[expose] def holds (I : SupportIndex) (x : BelnapFour) : Prop :=
  match I with | .pos => x.IsDesignated | .neg => x.IsFalsified

@[simp, grind =] theorem holds_pos (x : BelnapFour) : SupportIndex.pos.holds x ↔ x.IsDesignated :=
  Iff.rfl
@[simp, grind =] theorem holds_neg (x : BelnapFour) : SupportIndex.neg.holds x ↔ x.IsFalsified :=
  Iff.rfl

instance instDecidableHolds (I : SupportIndex) (x : BelnapFour) : Decidable (I.holds x) := by
  cases I <;> unfold holds <;> infer_instance

@[simp, grind =] theorem holds_neg_b4 (I : SupportIndex) (x : BelnapFour) :
    I.holds x.neg ↔ I.dual.holds x := by
  cases I
  · exact BelnapFour.isDesignated_neg_iff x
  · exact BelnapFour.isFalsified_neg_iff x

@[simp, grind =] theorem holds_boolNeg (I : SupportIndex) (x : BelnapFour) :
    I.holds x.boolNeg ↔ ¬I.holds x := by
  cases I
  · exact BelnapFour.isDesignated_boolNeg_iff x
  · exact BelnapFour.isFalsified_boolNeg_iff x

end SupportIndex

/-- Formulas of the four-valued essence and accident language $\mathscr{L}_{\circ\bullet}^\neg$
over propositional variables `P`, containing all 24 essence and accident operators. -/
inductive EssenceFormula (P : Type u) : Type u
  /-- Atomic proposition `p`. -/
  | var (p : P) : EssenceFormula P
  /-- De Morgan negation `¬ A`. -/
  | neg (A : EssenceFormula P) : EssenceFormula P
  /-- Boolean negation `~ A`. -/
  | non (A : EssenceFormula P) : EssenceFormula P
  /-- Conjunction `A ∧ B`. -/
  | and (A B : EssenceFormula P) : EssenceFormula P
  /-- Disjunction `A ∨ B`. -/
  | or (A B : EssenceFormula P) : EssenceFormula P
  /-- Implication `A → B`. -/
  | imp (A B : EssenceFormula P) : EssenceFormula P
  /-- First-group essence/accident operator $\star_I A$ for $I \in \{T, F\}$. -/
  | modalI (kind : ModalKind) (I : SupportIndex) (A : EssenceFormula P) : EssenceFormula P
  /-- Second-group essence/accident operator $\star_i A$ for $i \in \{t, b, n, f\}$. -/
  | modalFour (kind : ModalKind) (i : BelnapFour) (A : EssenceFormula P) : EssenceFormula P
  deriving DecidableEq

namespace EssenceFormula

section Eval

variable {P : Type u} {W : Type w}

/-- Inhabited instance using `default` atom. -/
instance [Inhabited P] : Inhabited (EssenceFormula P) := ⟨.var default⟩

/-- Nontriviality whenever `P` is nonempty. -/
instance [Nonempty P] : Nontrivial (EssenceFormula P) :=
  let ⟨p⟩ := ‹Nonempty P›; ⟨⟨.var p, .neg (.var p), by rintro ⟨⟩⟩⟩

/-- Valuation in an $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$-model `(W, val)` returning a truth
value in `BelnapFour`, implementing all 24 essence/accident truth and falsity conditions. -/
noncomputable def eval (val : P → W → BelnapFour) (w : W) : EssenceFormula P → BelnapFour
  | .var p => val p w
  | .neg A => (A.eval val w).neg
  | .non A => (A.eval val w).boolNeg
  | .and A B => A.eval val w ⊓ B.eval val w
  | .or A B => A.eval val w ⊔ B.eval val w
  | .imp A B => (A.eval val w).hbeImp (B.eval val w)
  | .modalI .ess I A => BelnapFour.ofBool
      (propBool (I.holds (A.eval val w) → ∀ y : W, I.holds (A.eval val y)))
      (propBool (I.holds (A.eval val w) ∧ ∃ y : W, I.dual.holds (A.eval val y)))
  | .modalI .nonEss I A => BelnapFour.ofBool
      (propBool (¬I.holds (A.eval val w) → ∀ y : W, ¬I.holds (A.eval val y)))
      (propBool (¬I.holds (A.eval val w) ∧ ∃ y : W, ¬I.dual.holds (A.eval val y)))
  | .modalI .acc I A => BelnapFour.ofBool
      (propBool (I.holds (A.eval val w) ∧ ∃ y : W, ¬I.holds (A.eval val y)))
      (propBool (¬I.dual.holds (A.eval val w) → ∀ y : W, ¬I.dual.holds (A.eval val y)))
  | .modalI .nonAcc I A => BelnapFour.ofBool
      (propBool (¬I.holds (A.eval val w) ∧ ∃ y : W, I.holds (A.eval val y)))
      (propBool (I.dual.holds (A.eval val w) → ∀ y : W, I.dual.holds (A.eval val y)))
  | .modalFour .ess i A => BelnapFour.ofBool
      (propBool (A.eval val w = i → ∀ y : W, A.eval val y = i))
      (propBool (A.eval val w = i ∧ ∃ y : W, A.eval val y ≠ i.confl))
  | .modalFour .nonEss i A => BelnapFour.ofBool
      (propBool (A.eval val w ≠ i → ∀ y : W, A.eval val y ≠ i))
      (propBool (A.eval val w ≠ i ∧ ∃ y : W, A.eval val y = i.confl))
  | .modalFour .acc i A => BelnapFour.ofBool
      (propBool (A.eval val w = i ∧ ∃ y : W, A.eval val y ≠ i))
      (propBool (A.eval val w = i.confl → ∀ y : W, A.eval val y = i.confl))
  | .modalFour .nonAcc i A => BelnapFour.ofBool
      (propBool (A.eval val w ≠ i ∧ ∃ y : W, A.eval val y = i))
      (propBool (A.eval val w ≠ i.confl → ∀ y : W, A.eval val y ≠ i.confl))

@[simp, grind =] theorem eval_var (val : P → W → BelnapFour) (w : W) (p : P) :
    (var p).eval val w = val p w := by rfl
@[simp, grind =] theorem eval_neg (val : P → W → BelnapFour) (w : W) (A : EssenceFormula P) :
    (neg A).eval val w = (A.eval val w).neg := by rfl
@[simp, grind =] theorem eval_non (val : P → W → BelnapFour) (w : W) (A : EssenceFormula P) :
    (non A).eval val w = (A.eval val w).boolNeg := by rfl
@[simp, grind =] theorem eval_and (val : P → W → BelnapFour) (w : W) (A B : EssenceFormula P) :
    (and A B).eval val w = A.eval val w ⊓ B.eval val w := by rfl
@[simp, grind =] theorem eval_or (val : P → W → BelnapFour) (w : W) (A B : EssenceFormula P) :
    (or A B).eval val w = A.eval val w ⊔ B.eval val w := by rfl
@[simp, grind =] theorem eval_imp (val : P → W → BelnapFour) (w : W) (A B : EssenceFormula P) :
    (imp A B).eval val w = (A.eval val w).hbeImp (B.eval val w) := by rfl

@[grind =] theorem isDesignated_neg_iff (val : P → W → BelnapFour) (w : W)
    (A : EssenceFormula P) :
    ((neg A).eval val w).IsDesignated ↔ (A.eval val w).IsFalsified := by
  rw [eval_neg, BelnapFour.isDesignated_neg_iff]
@[grind =] theorem isFalsified_neg_iff (val : P → W → BelnapFour) (w : W)
    (A : EssenceFormula P) :
    ((neg A).eval val w).IsFalsified ↔ (A.eval val w).IsDesignated := by
  rw [eval_neg, BelnapFour.isFalsified_neg_iff]
@[grind =] theorem isDesignated_non_iff (val : P → W → BelnapFour) (w : W)
    (A : EssenceFormula P) :
    ((non A).eval val w).IsDesignated ↔ ¬(A.eval val w).IsDesignated := by
  rw [eval_non, BelnapFour.isDesignated_boolNeg_iff]
@[grind =] theorem isFalsified_non_iff (val : P → W → BelnapFour) (w : W)
    (A : EssenceFormula P) :
    ((non A).eval val w).IsFalsified ↔ ¬(A.eval val w).IsFalsified := by
  rw [eval_non, BelnapFour.isFalsified_boolNeg_iff]
@[grind =] theorem isDesignated_and_iff (val : P → W → BelnapFour) (w : W)
    (A B : EssenceFormula P) :
    ((and A B).eval val w).IsDesignated ↔
      (A.eval val w).IsDesignated ∧ (B.eval val w).IsDesignated := by
  rw [eval_and, BelnapFour.isDesignated_inf_iff]
@[grind =] theorem isFalsified_and_iff (val : P → W → BelnapFour) (w : W)
    (A B : EssenceFormula P) :
    ((and A B).eval val w).IsFalsified ↔
      (A.eval val w).IsFalsified ∨ (B.eval val w).IsFalsified := by
  rw [eval_and, BelnapFour.isFalsified_inf_iff]
@[grind =] theorem isDesignated_or_iff (val : P → W → BelnapFour) (w : W)
    (A B : EssenceFormula P) :
    ((or A B).eval val w).IsDesignated ↔
      (A.eval val w).IsDesignated ∨ (B.eval val w).IsDesignated := by
  rw [eval_or, BelnapFour.isDesignated_sup_iff]
@[grind =] theorem isFalsified_or_iff (val : P → W → BelnapFour) (w : W)
    (A B : EssenceFormula P) :
    ((or A B).eval val w).IsFalsified ↔
      (A.eval val w).IsFalsified ∧ (B.eval val w).IsFalsified := by
  rw [eval_or, BelnapFour.isFalsified_sup_iff]
@[grind =] theorem isDesignated_imp_iff (val : P → W → BelnapFour) (w : W)
    (A B : EssenceFormula P) :
    ((imp A B).eval val w).IsDesignated ↔
      ((A.eval val w).IsDesignated → (B.eval val w).IsDesignated) := by
  rw [eval_imp, BelnapFour.isDesignated_hbeImp_iff]
@[grind =] theorem isFalsified_imp_iff (val : P → W → BelnapFour) (w : W)
    (A B : EssenceFormula P) :
    ((imp A B).eval val w).IsFalsified ↔
      (A.eval val w).IsDesignated ∧ (B.eval val w).IsFalsified := by
  rw [eval_imp, BelnapFour.isFalsified_hbeImp_iff]

private lemma eval_modalI_def (val : P → W → BelnapFour) (w : W) (k : ModalKind) (I : SupportIndex)
    (A : EssenceFormula P) :
    (modalI k I A).eval val w = match k with
      | .ess => BelnapFour.ofBool
          (propBool (I.holds (A.eval val w) → ∀ y : W, I.holds (A.eval val y)))
          (propBool (I.holds (A.eval val w) ∧ ∃ y : W, I.dual.holds (A.eval val y)))
      | .nonEss => BelnapFour.ofBool
          (propBool (¬I.holds (A.eval val w) → ∀ y : W, ¬I.holds (A.eval val y)))
          (propBool (¬I.holds (A.eval val w) ∧ ∃ y : W, ¬I.dual.holds (A.eval val y)))
      | .acc => BelnapFour.ofBool
          (propBool (I.holds (A.eval val w) ∧ ∃ y : W, ¬I.holds (A.eval val y)))
          (propBool (¬I.dual.holds (A.eval val w) → ∀ y : W, ¬I.dual.holds (A.eval val y)))
      | .nonAcc => BelnapFour.ofBool
          (propBool (¬I.holds (A.eval val w) ∧ ∃ y : W, I.holds (A.eval val y)))
          (propBool (I.dual.holds (A.eval val w) → ∀ y : W, I.dual.holds (A.eval val y))) := by
  cases k <;> rfl

private lemma eval_modalFour_def (val : P → W → BelnapFour) (w : W) (k : ModalKind)
    (i : BelnapFour) (A : EssenceFormula P) :
    (modalFour k i A).eval val w = match k with
      | .ess => BelnapFour.ofBool
          (propBool (A.eval val w = i → ∀ y : W, A.eval val y = i))
          (propBool (A.eval val w = i ∧ ∃ y : W, A.eval val y ≠ i.confl))
      | .nonEss => BelnapFour.ofBool
          (propBool (A.eval val w ≠ i → ∀ y : W, A.eval val y ≠ i))
          (propBool (A.eval val w ≠ i ∧ ∃ y : W, A.eval val y = i.confl))
      | .acc => BelnapFour.ofBool
          (propBool (A.eval val w = i ∧ ∃ y : W, A.eval val y ≠ i))
          (propBool (A.eval val w = i.confl → ∀ y : W, A.eval val y = i.confl))
      | .nonAcc => BelnapFour.ofBool
          (propBool (A.eval val w ≠ i ∧ ∃ y : W, A.eval val y = i))
          (propBool (A.eval val w ≠ i.confl → ∀ y : W, A.eval val y ≠ i.confl)) := by
  cases k <;> rfl

@[grind =] theorem isDesignated_modalI_ess_iff (val : P → W → BelnapFour) (w : W)
    (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .ess I A).eval val w).IsDesignated ↔
      (I.holds (A.eval val w) → ∀ y : W, I.holds (A.eval val y)) := by
  rw [eval_modalI_def, BelnapFour.isDesignated_iff_toBoolPair_fst, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isFalsified_modalI_ess_iff (val : P → W → BelnapFour) (w : W)
    (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .ess I A).eval val w).IsFalsified ↔
      I.holds (A.eval val w) ∧ ∃ y : W, I.dual.holds (A.eval val y) := by
  rw [eval_modalI_def, BelnapFour.isFalsified_iff_toBoolPair_snd, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isDesignated_modalI_nonEss_iff (val : P → W → BelnapFour) (w : W)
    (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .nonEss I A).eval val w).IsDesignated ↔
      (¬I.holds (A.eval val w) → ∀ y : W, ¬I.holds (A.eval val y)) := by
  rw [eval_modalI_def, BelnapFour.isDesignated_iff_toBoolPair_fst, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isFalsified_modalI_nonEss_iff (val : P → W → BelnapFour) (w : W)
    (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .nonEss I A).eval val w).IsFalsified ↔
      ¬I.holds (A.eval val w) ∧ ∃ y : W, ¬I.dual.holds (A.eval val y) := by
  rw [eval_modalI_def, BelnapFour.isFalsified_iff_toBoolPair_snd, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isDesignated_modalI_acc_iff (val : P → W → BelnapFour) (w : W)
    (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .acc I A).eval val w).IsDesignated ↔
      I.holds (A.eval val w) ∧ ∃ y : W, ¬I.holds (A.eval val y) := by
  rw [eval_modalI_def, BelnapFour.isDesignated_iff_toBoolPair_fst, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isFalsified_modalI_acc_iff (val : P → W → BelnapFour) (w : W)
    (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .acc I A).eval val w).IsFalsified ↔
      (¬I.dual.holds (A.eval val w) → ∀ y : W, ¬I.dual.holds (A.eval val y)) := by
  rw [eval_modalI_def, BelnapFour.isFalsified_iff_toBoolPair_snd, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isDesignated_modalI_nonAcc_iff (val : P → W → BelnapFour) (w : W)
    (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .nonAcc I A).eval val w).IsDesignated ↔
      ¬I.holds (A.eval val w) ∧ ∃ y : W, I.holds (A.eval val y) := by
  rw [eval_modalI_def, BelnapFour.isDesignated_iff_toBoolPair_fst, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isFalsified_modalI_nonAcc_iff (val : P → W → BelnapFour) (w : W)
    (I : SupportIndex) (A : EssenceFormula P) :
    ((modalI .nonAcc I A).eval val w).IsFalsified ↔
      (I.dual.holds (A.eval val w) → ∀ y : W, I.dual.holds (A.eval val y)) := by
  rw [eval_modalI_def, BelnapFour.isFalsified_iff_toBoolPair_snd, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]

@[grind =] theorem isDesignated_modalFour_ess_iff (val : P → W → BelnapFour) (w : W)
    (i : BelnapFour) (A : EssenceFormula P) :
    ((modalFour .ess i A).eval val w).IsDesignated ↔
      (A.eval val w = i → ∀ y : W, A.eval val y = i) := by
  rw [eval_modalFour_def, BelnapFour.isDesignated_iff_toBoolPair_fst, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isFalsified_modalFour_ess_iff (val : P → W → BelnapFour) (w : W)
    (i : BelnapFour) (A : EssenceFormula P) :
    ((modalFour .ess i A).eval val w).IsFalsified ↔
      A.eval val w = i ∧ ∃ y : W, A.eval val y ≠ i.confl := by
  rw [eval_modalFour_def, BelnapFour.isFalsified_iff_toBoolPair_snd, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isDesignated_modalFour_nonEss_iff (val : P → W → BelnapFour) (w : W)
    (i : BelnapFour) (A : EssenceFormula P) :
    ((modalFour .nonEss i A).eval val w).IsDesignated ↔
      (A.eval val w ≠ i → ∀ y : W, A.eval val y ≠ i) := by
  rw [eval_modalFour_def, BelnapFour.isDesignated_iff_toBoolPair_fst, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isFalsified_modalFour_nonEss_iff (val : P → W → BelnapFour) (w : W)
    (i : BelnapFour) (A : EssenceFormula P) :
    ((modalFour .nonEss i A).eval val w).IsFalsified ↔
      A.eval val w ≠ i ∧ ∃ y : W, A.eval val y = i.confl := by
  rw [eval_modalFour_def, BelnapFour.isFalsified_iff_toBoolPair_snd, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isDesignated_modalFour_acc_iff (val : P → W → BelnapFour) (w : W)
    (i : BelnapFour) (A : EssenceFormula P) :
    ((modalFour .acc i A).eval val w).IsDesignated ↔
      A.eval val w = i ∧ ∃ y : W, A.eval val y ≠ i := by
  rw [eval_modalFour_def, BelnapFour.isDesignated_iff_toBoolPair_fst, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isFalsified_modalFour_acc_iff (val : P → W → BelnapFour) (w : W)
    (i : BelnapFour) (A : EssenceFormula P) :
    ((modalFour .acc i A).eval val w).IsFalsified ↔
      (A.eval val w = i.confl → ∀ y : W, A.eval val y = i.confl) := by
  rw [eval_modalFour_def, BelnapFour.isFalsified_iff_toBoolPair_snd, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isDesignated_modalFour_nonAcc_iff (val : P → W → BelnapFour) (w : W)
    (i : BelnapFour) (A : EssenceFormula P) :
    ((modalFour .nonAcc i A).eval val w).IsDesignated ↔
      A.eval val w ≠ i ∧ ∃ y : W, A.eval val y = i := by
  rw [eval_modalFour_def, BelnapFour.isDesignated_iff_toBoolPair_fst, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]
@[grind =] theorem isFalsified_modalFour_nonAcc_iff (val : P → W → BelnapFour) (w : W)
    (i : BelnapFour) (A : EssenceFormula P) :
    ((modalFour .nonAcc i A).eval val w).IsFalsified ↔
      (A.eval val w ≠ i.confl → ∀ y : W, A.eval val y ≠ i.confl) := by
  rw [eval_modalFour_def, BelnapFour.isFalsified_iff_toBoolPair_snd, BelnapFour.toBoolPair_ofBool,
    propBool_eq_true]

end Eval

section Validity

variable {P : Type u}

/-- Local satisfaction of a sequent `S` over $\mathscr{L}_{\circ\bullet}^\neg$ at world `w`. -/
def Sequent.HoldsAt {W : Type w} (val : P → W → BelnapFour) (w : W)
    (S : RestallS5.Sequent (EssenceFormula P)) : Prop :=
  (∀ A ∈ S.ant, (A.eval val w).IsDesignated) → ∃ B ∈ S.suc, (B.eval val w).IsDesignated

@[simp, grind =] theorem Sequent.holdsAt_iff {W : Type w} {val : P → W → BelnapFour} {w : W}
    {S : RestallS5.Sequent (EssenceFormula P)} :
    Sequent.HoldsAt val w S ↔
      ((∀ A ∈ S.ant, (A.eval val w).IsDesignated) →
        ∃ B ∈ S.suc, (B.eval val w).IsDesignated) := Iff.rfl

/-- Global satisfaction of a sequent `S` over $\mathscr{L}_{\circ\bullet}^\neg$ in `(W, val)`. -/
def Sequent.HoldsIn {W : Type w} (val : P → W → BelnapFour)
    (S : RestallS5.Sequent (EssenceFormula P)) : Prop :=
  ∀ w : W, Sequent.HoldsAt val w S

@[simp, grind =] theorem Sequent.holdsIn_iff {W : Type w} {val : P → W → BelnapFour}
    {S : RestallS5.Sequent (EssenceFormula P)} :
    Sequent.HoldsIn val S ↔ ∀ w : W, Sequent.HoldsAt val w S := Iff.rfl

/-- Disjunctive satisfaction of a hypersequent `H` over $\mathscr{L}_{\circ\bullet}^\neg$. -/
def Hyper.HoldsIn {W : Type w} (val : P → W → BelnapFour)
    (H : RestallS5.Hypersequent (EssenceFormula P)) : Prop :=
  ∃ S ∈ H, Sequent.HoldsIn val S

@[simp, grind =] theorem Hyper.holdsIn_iff {W : Type w} {val : P → W → BelnapFour}
    {H : RestallS5.Hypersequent (EssenceFormula P)} :
    Hyper.HoldsIn val H ↔ ∃ S ∈ H, Sequent.HoldsIn val S := Iff.rfl

/-- Universal $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$-validity of a hypersequent `H`. -/
def Hyper.Valid (H : RestallS5.Hypersequent (EssenceFormula P)) : Prop :=
  ∀ (W : Type u) [Nonempty W] (val : P → W → BelnapFour), Hyper.HoldsIn val H

theorem Hyper.valid_iff {H : RestallS5.Hypersequent (EssenceFormula P)} :
    Hyper.Valid H ↔
      ∀ (W : Type u) [Nonempty W] (val : P → W → BelnapFour), Hyper.HoldsIn val H := Iff.rfl

/-- Entailment $\Gamma \models_{\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}} \Delta$. -/
def Entails (Γ Δ : Multiset (EssenceFormula P)) : Prop :=
  Hyper.Valid ({⟨Γ, Δ⟩} : RestallS5.Hypersequent (EssenceFormula P))

theorem entails_iff (Γ Δ : Multiset (EssenceFormula P)) :
    Entails Γ Δ ↔
      ∀ (W : Type u) [Nonempty W] (val : P → W → BelnapFour) (w : W),
        (∀ A ∈ Γ, (A.eval val w).IsDesignated) →
          ∃ B ∈ Δ, (B.eval val w).IsDesignated := by
  simp [Entails, Hyper.Valid]

theorem entails_iff_hyper_valid (Γ Δ : Multiset (EssenceFormula P)) :
    Entails Γ Δ ↔ Hyper.Valid ({⟨Γ, Δ⟩} : RestallS5.Hypersequent (EssenceFormula P)) :=
  Iff.rfl

/-- Validity of a single $\mathscr{L}_{\circ\bullet}^\neg$-formula `A`. -/
def Valid (A : EssenceFormula P) : Prop :=
  Hyper.Valid ({⟨0, {A}⟩} : RestallS5.Hypersequent (EssenceFormula P))

theorem valid_iff (A : EssenceFormula P) :
    A.Valid ↔ ∀ (W : Type u) [Nonempty W] (val : P → W → BelnapFour) (w : W),
      (A.eval val w).IsDesignated := by
  simp [Valid, Hyper.Valid]

theorem valid_iff_hyper_valid (A : EssenceFormula P) :
    A.Valid ↔ Hyper.Valid ({⟨0, {A}⟩} : RestallS5.Hypersequent (EssenceFormula P)) :=
  Iff.rfl

theorem Hyper.ne_zero_of_valid {H : RestallS5.Hypersequent (EssenceFormula P)}
    (h : Hyper.Valid H) : H ≠ 0 := by
  intro h0; subst h0
  obtain ⟨S, hS, _⟩ := h (ULift.{u} Unit) (fun _ _ ↦ .f)
  exact Multiset.notMem_zero S hS

end Validity

end EssenceFormula

end Papers.arxiv_2610_08323
