module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Balbiani, Çigdem Gencer, "Four
   intuitionistic modal connectives", arXiv:2606.07348 (v1), https://arxiv.org/abs/2606.07348.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Image
import Mathlib.Tactic

/-!
# Propositional Syntax and Relational Semantics of Four Intuitionistic Modal Connectives

This module formalizes the propositional syntax and relational Kripke-style preorder semantics of
intuitionistic modal logics with four modal connectives ($\lozenge$, $\square$, $\blacklozenge$,
$\blacksquare$) and the Heyting-Brouwer implication and co-implication connectives
($\rightharpoonup$ and $\leftharpoondown$), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.07348».Atom`: Countable set of propositional atoms $\mathbf{At}$ indexed by
  $\mathbb{N}$.
* `Papers.«arxiv-2606.07348».Formula`: Inductive syntax of formulas $\mathbf{Fo}$ with
  implication, co-implication, Boolean connectives, and the four modal connectives
  $\lozenge, \square, \blacklozenge, \blacksquare$.
* `Papers.«arxiv-2606.07348».Formula.length`: Symbol-count length $\|A\|$ of a formula $A$.
* `Papers.«arxiv-2606.07348».Formula.rneg`, `Papers.«arxiv-2606.07348».Formula.lneg`,
  `Papers.«arxiv-2606.07348».Formula.curlyOr`, `Papers.«arxiv-2606.07348».Formula.curlyAnd`,
  `Papers.«arxiv-2606.07348».Formula.conjList`, `Papers.«arxiv-2606.07348».Formula.disjList`:
  Syntactic abbreviations ${\rceil}A$, ${\lfloor}A$, $A \curlyvee B$, $A \curlywedge B$, and finite
  conjunctions/disjunctions.
* `Papers.«arxiv-2606.07348».Sign`, `Papers.«arxiv-2606.07348».SignedFormula`: Polarity signs
  $\{+,-\}$ and signed formulas $\mathbf{SFo}$.
* `Papers.«arxiv-2606.07348».Formula.tr`, `Papers.«arxiv-2606.07348».SignedFormula.tr`,
  `Papers.«arxiv-2606.07348».trSet`: Syntactic duality involution $\mathtt{tr}$ exchanging $+$ with
  $-$, $\rightharpoonup$ with $\leftharpoondown$, $\top$ with $\bot$, $\vee$ with $\wedge$,
  $\lozenge$ with $\square$, and $\blacklozenge$ with $\blacksquare$.
* `Papers.«arxiv-2606.07348».InferenceRule`, `Papers.«arxiv-2606.07348».IsClosedUnderRule`:
  Signed Hilbert-style inference rules and closure under uniform substitution instances.
* `Papers.«arxiv-2606.07348».Frame`, `Papers.«arxiv-2606.07348».Valuation`,
  `Papers.«arxiv-2606.07348».Model`: Relational frames $(W, \le, R)$, upward-closed valuations, and
  models $(W, \le, R, V)$ together with their order-dual transposes.
* `Papers.«arxiv-2606.07348».Frame.IsForwardConfluent`,
  `Papers.«arxiv-2606.07348».Frame.IsBackwardConfluent`,
  `Papers.«arxiv-2606.07348».Frame.IsDownwardConfluent`,
  `Papers.«arxiv-2606.07348».Frame.IsUpwardConfluent`: Confluence conditions on frames and the
  corresponding frame classes (`C_f`, `C_b`, `C_d`, `C_u`, `C_fb`, `C_fd`, `C_bdu`, `C_fbu`,
  `C_fbdu`).
* `Papers.«arxiv-2606.07348».Satisfies`, `Papers.«arxiv-2606.07348».SatisfiesSigned`,
  `Papers.«arxiv-2606.07348».ModelValid`, `Papers.«arxiv-2606.07348».FrameValid`,
  `Papers.«arxiv-2606.07348».ClassValid`, `Papers.«arxiv-2606.07348».logicOfClass`: Satisfaction,
  heredity, semantic duality, and validity in models, frames, and classes of frames, as well as
  comparisons with the Božić–Došen, Fischer Servi, and Wijesekera semantics (`FIK`, `IK`, `LIK`,
  `WK`).

## Source correspondence

* Section 2 (`\label{section:syntax}`, lines 496–760): Propositional syntax, formulas, sets of
  formulas, signed formulas, dual translation $\mathtt{tr}$, Propositions 1–4, and inference rules.
* Section 3 (`\label{section:relational:semantics}`, lines 763–1639): Relational frames,
  confluences, valuations, models, satisfaction of formulas and signed formulas, heredity, semantic
  duality, frame/class validity, and Propositions 5–19.
-/

@[expose] public section

namespace Papers.arxiv_2606_07348

/-! ### Section 2.1: Propositional formulas, abbreviations, signs, and substitutions -/

/-- Propositional atoms $\mathbf{At}$, enumerated without repetition by $p_i = i \in \mathbb{N}$. -/
abbrev Atom : Type := ℕ

/-- Propositional modal formulas $\mathbf{Fo}$ built from atoms, the Heyting-Brouwer connectives
$\rightharpoonup$ and $\leftharpoondown$, the Boolean connectives $\top, \bot, \vee, \wedge$, and
the four modal connectives $\lozenge, \square, \blacklozenge, \blacksquare$. -/
inductive Formula : Type where
  /-- Atomic formula $p \in \mathbf{At}$. -/
  | var (p : Atom) : Formula
  /-- Intuitionistic implication $A \rightharpoonup B$. -/
  | imp (A B : Formula) : Formula
  /-- Co-implication (dual implication / exclusion) $A \leftharpoondown B$. -/
  | coimp (A B : Formula) : Formula
  /-- Verum constant $\top$. -/
  | top : Formula
  /-- Falsum constant $\bot$. -/
  | bot : Formula
  /-- Disjunction $A \vee B$. -/
  | or (A B : Formula) : Formula
  /-- Conjunction $A \wedge B$. -/
  | and (A B : Formula) : Formula
  /-- Přenosil existential modal connective $\lozenge A$. -/
  | dia (A : Formula) : Formula
  /-- Fischer Servi universal modal connective $\square A$. -/
  | box (A : Formula) : Formula
  /-- Wijesekera existential modal connective $\blacklozenge A$. -/
  | bdia (A : Formula) : Formula
  /-- Dual Wijesekera universal modal connective $\blacksquare A$. -/
  | bbox (A : Formula) : Formula
  deriving DecidableEq, Repr

instance : Inhabited Formula := ⟨.top⟩

/-- The symbol-count length $\|A\|$ of a formula $A$ in the parenthesized grammar
$A ::= p \mid (A \circ A) \mid c \mid \triangledown A$. -/
@[simp] def Formula.length : Formula → ℕ
  | .var _ | .top | .bot => 1
  | .imp A B | .coimp A B | .or A B | .and A B => A.length + B.length + 3
  | .dia A | .box A | .bdia A | .bbox A => A.length + 1

/-- Every formula has strictly positive symbol length $\|A\| > 0$. -/
theorem Formula.length_pos (A : Formula) : 0 < A.length := by
  cases A <;> simp

/-- Intuitionistic negation abbreviation ${\rceil}A := A \rightharpoonup \bot$. -/
def Formula.rneg (A : Formula) : Formula := A.imp .bot

/-- Dual negation abbreviation ${\lfloor}A := A \leftharpoondown \top$. -/
def Formula.lneg (A : Formula) : Formula := A.coimp .top

/-- Classical-style implication disjunction abbreviation
$A \curlyvee B := (A \rightharpoonup B) \rightharpoonup B$. -/
def Formula.curlyOr (A B : Formula) : Formula := (A.imp B).imp B

/-- Dual co-implication conjunction abbreviation
$A \curlywedge B := (A \leftharpoondown B) \leftharpoondown B$. -/
def Formula.curlyAnd (A B : Formula) : Formula := (A.coimp B).coimp B

/-- Right-associated finite conjunction $(A_1 \wedge \cdots (A_n \wedge \top) \cdots)$. -/
@[simp] def Formula.conjList : List Formula → Formula
  | [] => .top
  | A :: L => A.and (conjList L)

/-- Right-associated finite disjunction $(A_1 \vee \cdots (A_n \vee \bot) \cdots)$. -/
@[simp] def Formula.disjList : List Formula → Formula
  | [] => .bot
  | A :: L => A.or (disjList L)

/-- Polarity sign $\alpha \in \{+, -\}$ for signed formulas. -/
inductive Sign : Type where
  /-- Positive sign $+$. -/
  | pos : Sign
  /-- Negative sign $-$. -/
  | neg : Sign
  deriving DecidableEq, Repr

instance : Inhabited Sign := ⟨.pos⟩

/-- Upper sign projection $A\mid^\alpha$, equal to $A$ for $+$ and ${\rceil}A$ for $-$. -/
def Formula.projUpper (A : Formula) : Sign → Formula
  | .pos => A
  | .neg => A.rneg

@[simp] theorem Formula.projUpper_pos (A : Formula) : A.projUpper .pos = A := rfl
@[simp] theorem Formula.projUpper_neg (A : Formula) : A.projUpper .neg = A.rneg := rfl

/-- Lower sign projection $A\mid_\alpha$, equal to ${\lfloor}A$ for $+$ and $A$ for $-$. -/
def Formula.projLower (A : Formula) : Sign → Formula
  | .pos => A.lneg
  | .neg => A

@[simp] theorem Formula.projLower_pos (A : Formula) : A.projLower .pos = A.lneg := rfl
@[simp] theorem Formula.projLower_neg (A : Formula) : A.projLower .neg = A := rfl

/-- Uniform substitution on formulas determined by $\sigma : \mathbf{At} \to \mathbf{Fo}$. -/
@[simp] def Formula.subst (σ : Atom → Formula) : Formula → Formula
  | .var p => σ p
  | .imp A B => (A.subst σ).imp (B.subst σ)
  | .coimp A B => (A.subst σ).coimp (B.subst σ)
  | .top => .top
  | .bot => .bot
  | .or A B => (A.subst σ).or (B.subst σ)
  | .and A B => (A.subst σ).and (B.subst σ)
  | .dia A => (A.subst σ).dia
  | .box A => (A.subst σ).box
  | .bdia A => (A.subst σ).bdia
  | .bbox A => (A.subst σ).bbox

@[simp] theorem Formula.subst_rneg (σ : Atom → Formula) (A : Formula) :
    A.rneg.subst σ = (A.subst σ).rneg := rfl

@[simp] theorem Formula.subst_lneg (σ : Atom → Formula) (A : Formula) :
    A.lneg.subst σ = (A.subst σ).lneg := rfl

@[simp] theorem Formula.subst_curlyOr (σ : Atom → Formula) (A B : Formula) :
    (A.curlyOr B).subst σ = (A.subst σ).curlyOr (B.subst σ) := rfl

@[simp] theorem Formula.subst_curlyAnd (σ : Atom → Formula) (A B : Formula) :
    (A.curlyAnd B).subst σ = (A.subst σ).curlyAnd (B.subst σ) := rfl

@[simp] theorem Formula.subst_conjList (σ : Atom → Formula) (L : List Formula) :
    (Formula.conjList L).subst σ = Formula.conjList (L.map (Formula.subst σ)) := by
  induction L with
  | nil => rfl
  | cons A L ih => simp [ih]

@[simp] theorem Formula.subst_disjList (σ : Atom → Formula) (L : List Formula) :
    (Formula.disjList L).subst σ = Formula.disjList (L.map (Formula.subst σ)) := by
  induction L with
  | nil => rfl
  | cons A L ih => simp [ih]

@[simp] theorem Formula.subst_projUpper (σ : Atom → Formula) (A : Formula) (α : Sign) :
    (A.projUpper α).subst σ = (A.subst σ).projUpper α := by cases α <;> rfl

@[simp] theorem Formula.subst_projLower (σ : Atom → Formula) (A : Formula) (α : Sign) :
    (A.projLower α).subst σ = (A.subst σ).projLower α := by cases α <;> rfl

@[simp] theorem Formula.subst_id (A : Formula) : A.subst Formula.var = A := by
  induction A <;> simp_all

theorem Formula.subst_subst (σ τ : Atom → Formula) (A : Formula) :
    (A.subst σ).subst τ = A.subst (fun p ↦ (σ p).subst τ) := by
  induction A <;> simp_all

/-- Predicate characterizing functions $f : \mathbf{Fo} \to \mathbf{Fo}$ that preserve all ten
propositional and modal connectives. -/
def IsSubstitution (f : Formula → Formula) : Prop :=
  (∀ A B, f (A.imp B) = (f A).imp (f B)) ∧
  (∀ A B, f (A.coimp B) = (f A).coimp (f B)) ∧
  f .top = .top ∧ f .bot = .bot ∧
  (∀ A B, f (A.or B) = (f A).or (f B)) ∧
  (∀ A B, f (A.and B) = (f A).and (f B)) ∧
  (∀ A, f A.dia = (f A).dia) ∧ (∀ A, f A.box = (f A).box) ∧
  (∀ A, f A.bdia = (f A).bdia) ∧ (∀ A, f A.bbox = (f A).bbox)

theorem isSubstitution_subst (σ : Atom → Formula) : IsSubstitution (Formula.subst σ) := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

/-- A function $f : \mathbf{Fo} \to \mathbf{Fo}$ preserves all connectives if and only if it is
induced by an atomic substitution assignment $\sigma : \mathbf{At} \to \mathbf{Fo}$. -/
theorem isSubstitution_iff_eq_subst {f : Formula → Formula} :
    IsSubstitution f ↔ ∃ σ : Atom → Formula, f = Formula.subst σ := by
  constructor
  · rintro ⟨himp, hcoimp, htop, hbot, hor, hand, hdia, hbox, hbdia, hbbox⟩
    refine ⟨fun p ↦ f (.var p), funext fun A ↦ ?_⟩
    induction A <;> simp_all
  · rintro ⟨σ, rfl⟩
    exact isSubstitution_subst σ

/-- A formula $B$ is a substitution instance of $A$ if $B = \sigma(A)$ for some $\sigma$. -/
def Formula.IsInstance (B A : Formula) : Prop :=
  ∃ σ : Atom → Formula, B = A.subst σ

theorem Formula.isInstance_iff_exists_isSubstitution {A B : Formula} :
    B.IsInstance A ↔ ∃ f : Formula → Formula, IsSubstitution f ∧ B = f A := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨Formula.subst σ, isSubstitution_subst σ, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    rcases isSubstitution_iff_eq_subst.mp hf with ⟨σ, rfl⟩
    exact ⟨σ, rfl⟩

theorem Formula.IsInstance.refl (A : Formula) : A.IsInstance A :=
  ⟨Formula.var, (Formula.subst_id A).symm⟩

theorem Formula.IsInstance.trans {A B C : Formula}
    (hCB : C.IsInstance B) (hBA : B.IsInstance A) : C.IsInstance A := by
  rcases hCB with ⟨τ, rfl⟩
  rcases hBA with ⟨σ, rfl⟩
  exact ⟨fun p ↦ (σ p).subst τ, Formula.subst_subst σ τ A⟩

/-! ### Section 2.2: Sets of formulas -/

/-- For sets of formulas $\Gamma, \Delta$, $\Gamma + \Delta$ consists of all $B$ such that
$A_1 \wedge \cdots \wedge A_n \rightharpoonup B \in \Gamma$ for some list in $\Delta$. -/
def addSet (Γ Δ : Set Formula) : Set Formula :=
  {B | ∃ L : List Formula, (∀ A ∈ L, A ∈ Δ) ∧ (Formula.conjList L).imp B ∈ Γ}

/-- For sets of formulas $\Gamma, \Delta$, $\Gamma - \Delta$ consists of all $B$ such that
$A_1 \vee \cdots \vee A_n \leftharpoondown B \in \Gamma$ for some list in $\Delta$. -/
def subSet (Γ Δ : Set Formula) : Set Formula :=
  {B | ∃ L : List Formula, (∀ A ∈ L, A ∈ Δ) ∧ (Formula.disjList L).coimp B ∈ Γ}

/-- Abbreviation $\Gamma + A := \Gamma + \{A\}$. -/
def addFormula (Γ : Set Formula) (A : Formula) : Set Formula := addSet Γ {A}

/-- Abbreviation $\Gamma - A := \Gamma - \{A\}$. -/
def subFormula (Γ : Set Formula) (A : Formula) : Set Formula := subSet Γ {A}

/-- The necessity preimage $\square \Gamma := \{A \in \mathbf{Fo} : \square A \in \Gamma\}$. -/
def boxPreimage (Γ : Set Formula) : Set Formula := {A | A.box ∈ Γ}

/-- The possibility preimage $\lozenge \Gamma := \{A \in \mathbf{Fo} : \lozenge A \in \Gamma\}$. -/
def diaPreimage (Γ : Set Formula) : Set Formula := {A | A.dia ∈ Γ}

@[simp] theorem mem_addSet_iff {Γ Δ : Set Formula} {B : Formula} :
    B ∈ addSet Γ Δ ↔ ∃ L : List Formula, (∀ A ∈ L, A ∈ Δ) ∧ (Formula.conjList L).imp B ∈ Γ :=
  Iff.rfl

@[simp] theorem mem_subSet_iff {Γ Δ : Set Formula} {B : Formula} :
    B ∈ subSet Γ Δ ↔ ∃ L : List Formula, (∀ A ∈ L, A ∈ Δ) ∧ (Formula.disjList L).coimp B ∈ Γ :=
  Iff.rfl

@[simp] theorem mem_addFormula_iff {Γ : Set Formula} {A B : Formula} :
    B ∈ addFormula Γ A ↔ ∃ L : List Formula, (∀ C ∈ L, C = A) ∧ (Formula.conjList L).imp B ∈ Γ := by
  simp [addFormula]

@[simp] theorem mem_subFormula_iff {Γ : Set Formula} {A B : Formula} :
    B ∈ subFormula Γ A ↔
      ∃ L : List Formula, (∀ C ∈ L, C = A) ∧ (Formula.disjList L).coimp B ∈ Γ := by
  simp [subFormula]

@[simp] theorem mem_boxPreimage_iff {Γ : Set Formula} {A : Formula} :
    A ∈ boxPreimage Γ ↔ A.box ∈ Γ := Iff.rfl

@[simp] theorem mem_diaPreimage_iff {Γ : Set Formula} {A : Formula} :
    A ∈ diaPreimage Γ ↔ A.dia ∈ Γ := Iff.rfl

/-! ### Section 2.3: Signed formulas and syntactic dual translation -/

/-- A signed formula $(\alpha, A) \in \mathbf{SFo}$ pairs $\alpha \in \{+, -\}$ with
$A \in \mathbf{Fo}$. -/
abbrev SignedFormula : Type := Sign × Formula

/-- Symbol-count length $\|(\alpha, A)\| = \|A\| + 4$ of a signed formula $(\alpha, A)$. -/
def SignedFormula.length (φ : SignedFormula) : ℕ := φ.2.length + 4

/-- Sign dual involution exchanging $+$ and $-$. -/
def Sign.tr : Sign → Sign
  | .pos => .neg
  | .neg => .pos

@[simp] theorem Sign.tr_pos : Sign.pos.tr = .neg := rfl
@[simp] theorem Sign.tr_neg : Sign.neg.tr = .pos := rfl
@[simp] theorem Sign.tr_tr (α : Sign) : α.tr.tr = α := by cases α <;> rfl

/-- Syntactic dual translation on formulas exchanging $\rightharpoonup$ with $\leftharpoondown$,
$\top$ with $\bot$, $\vee$ with $\wedge$, $\lozenge$ with $\square$, and $\blacklozenge$ with
$\blacksquare$. -/
@[simp] def Formula.tr : Formula → Formula
  | .var p => .var p
  | .imp A B => A.tr.coimp B.tr
  | .coimp A B => A.tr.imp B.tr
  | .top => .bot
  | .bot => .top
  | .or A B => A.tr.and B.tr
  | .and A B => A.tr.or B.tr
  | .dia A => A.tr.box
  | .box A => A.tr.dia
  | .bdia A => A.tr.bbox
  | .bbox A => A.tr.bdia

@[simp] theorem Formula.tr_rneg (A : Formula) : A.rneg.tr = A.tr.lneg := rfl
@[simp] theorem Formula.tr_lneg (A : Formula) : A.lneg.tr = A.tr.rneg := rfl
@[simp] theorem Formula.tr_curlyOr (A B : Formula) : (A.curlyOr B).tr = A.tr.curlyAnd B.tr := rfl
@[simp] theorem Formula.tr_curlyAnd (A B : Formula) : (A.curlyAnd B).tr = A.tr.curlyOr B.tr := rfl

@[simp] theorem Formula.tr_conjList (L : List Formula) :
    (Formula.conjList L).tr = Formula.disjList (L.map Formula.tr) := by
  induction L with
  | nil => rfl
  | cons A L ih => simp [ih]

@[simp] theorem Formula.tr_disjList (L : List Formula) :
    (Formula.disjList L).tr = Formula.conjList (L.map Formula.tr) := by
  induction L with
  | nil => rfl
  | cons A L ih => simp [ih]

@[simp] theorem Formula.tr_projUpper (A : Formula) (α : Sign) :
    (A.projUpper α).tr = A.tr.projLower α.tr := by cases α <;> rfl

@[simp] theorem Formula.tr_projLower (A : Formula) (α : Sign) :
    (A.projLower α).tr = A.tr.projUpper α.tr := by cases α <;> rfl

/-- Syntactic dual translation $\mathtt{tr} : \mathbf{SFo} \to \mathbf{SFo}$ on signed formulas. -/
def SignedFormula.tr (φ : SignedFormula) : SignedFormula := (φ.1.tr, φ.2.tr)

@[simp] theorem SignedFormula.tr_mk (α : Sign) (A : Formula) :
    SignedFormula.tr (α, A) = (α.tr, A.tr) := rfl

@[simp] theorem SignedFormula.tr_fst (φ : SignedFormula) : φ.tr.1 = φ.1.tr := rfl
@[simp] theorem SignedFormula.tr_snd (φ : SignedFormula) : φ.tr.2 = φ.2.tr := rfl

/-- The dual translation on formulas is an involution: $\mathtt{tr}(\mathtt{tr}(A)) = A$. -/
@[simp] theorem Formula.tr_tr (A : Formula) : A.tr.tr = A := by
  induction A <;> simp_all

/-- The dual translation on signed formulas is an involution:
$\mathtt{tr}(\mathtt{tr}(\alpha, A)) = (\alpha, A)$. -/
@[simp] theorem SignedFormula.tr_tr (φ : SignedFormula) : φ.tr.tr = φ := by
  rcases φ with ⟨α, A⟩
  simp

/-- The dual translation preserves formula length: $\|\mathtt{tr}(A)\| = \|A\|$. -/
@[simp] theorem Formula.length_tr (A : Formula) : A.tr.length = A.length := by
  induction A <;> simp_all

/-- The dual translation preserves signed formula length:
$\|\mathtt{tr}(\alpha, A)\| = \|(\alpha, A)\|$. -/
@[simp] theorem SignedFormula.length_tr (φ : SignedFormula) : φ.tr.length = φ.length := by
  simp [SignedFormula.length]

/-- Commutation of syntactic duality $\mathtt{tr}$ with uniform substitution. -/
theorem Formula.tr_subst (σ : Atom → Formula) (A : Formula) :
    (A.subst σ).tr = A.tr.subst (fun p ↦ (σ p).tr) := by
  induction A <;> simp_all

/-- A signed formula $(\beta, B)$ is a substitution instance of $(\alpha, A)$ if $\beta = \alpha$
and $B$ is a substitution instance of $A$. -/
def SignedFormula.IsInstance (ψ φ : SignedFormula) : Prop :=
  ψ.1 = φ.1 ∧ ψ.2.IsInstance φ.2

theorem Formula.IsInstance.tr {A B : Formula} (h : B.IsInstance A) :
    B.tr.IsInstance A.tr := by
  rcases h with ⟨σ, rfl⟩
  exact ⟨fun p ↦ (σ p).tr, Formula.tr_subst σ A⟩

/-- If $(\beta, B)$ is an instance of $(\alpha, A)$, then $\mathtt{tr}(\beta, B)$ is an instance of
$\mathtt{tr}(\alpha, A)$. -/
theorem SignedFormula.IsInstance.tr {φ ψ : SignedFormula} (h : ψ.IsInstance φ) :
    ψ.tr.IsInstance φ.tr := by
  rcases h with ⟨hsign, hinst⟩
  exact ⟨by simp [hsign], hinst.tr⟩

/-! ### Sections 2.4–2.5: Sets of signed formulas and inference rules -/

/-- Image $\mathtt{tr}(G) := \{\mathtt{tr}(\alpha, A) : (\alpha, A) \in G\}$ of a set of signed
formulas under the dual translation. -/
def trSet (G : Set SignedFormula) : Set SignedFormula := SignedFormula.tr '' G

@[simp] theorem mem_trSet_iff {G : Set SignedFormula} {φ : SignedFormula} :
    φ ∈ trSet G ↔ φ.tr ∈ G := by
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    simpa using hψ
  · intro h
    exact ⟨φ.tr, h, SignedFormula.tr_tr φ⟩

/-- Applying $\mathtt{tr}$ twice to a set of signed formulas returns $G$:
$\mathtt{tr}(\mathtt{tr}(G)) = G$. -/
@[simp] theorem trSet_trSet (G : Set SignedFormula) : trSet (trSet G) = G := by
  ext φ
  simp

/-- A set $G$ of signed formulas is dual if $\mathtt{tr}(G) = G$. -/
def IsDualSet (G : Set SignedFormula) : Prop := trSet G = G

theorem isDualSet_iff {G : Set SignedFormula} :
    IsDualSet G ↔ ∀ φ : SignedFormula, φ ∈ G ↔ φ.tr ∈ G := by
  unfold IsDualSet
  rw [Set.ext_iff]
  exact forall_congr' fun φ ↦ by rw [mem_trSet_iff]; exact iff_comm

/-- A set $G$ of signed formulas is closed under uniform substitution if $(\alpha, \sigma(A)) \in G$
whenever $(\alpha, A) \in G$. -/
def IsSubstClosed (G : Set SignedFormula) : Prop :=
  ∀ φ ∈ G, ∀ σ : Atom → Formula, (φ.1, φ.2.subst σ) ∈ G

/-- Positive projection $G^+ := \{A \in \mathbf{Fo} : (+, A) \in G\}$. -/
def posPart (G : Set SignedFormula) : Set Formula := {A | (.pos, A) ∈ G}

/-- Negative projection $G^- := \{A \in \mathbf{Fo} : (-, A) \in G\}$. -/
def negPart (G : Set SignedFormula) : Set Formula := {A | (.neg, A) ∈ G}

@[simp] theorem mem_posPart_iff {G : Set SignedFormula} {A : Formula} :
    A ∈ posPart G ↔ (.pos, A) ∈ G := Iff.rfl

@[simp] theorem mem_negPart_iff {G : Set SignedFormula} {A : Formula} :
    A ∈ negPart G ↔ (.neg, A) ∈ G := Iff.rfl

@[simp] theorem posPart_trSet (G : Set SignedFormula) :
    posPart (trSet G) = {A | A.tr ∈ negPart G} := by ext A; simp

@[simp] theorem negPart_trSet (G : Set SignedFormula) :
    negPart (trSet G) = {A | A.tr ∈ posPart G} := by ext A; simp

/-- A signed inference rule $\frac{(\alpha_1, A_1) \ \ldots \ (\alpha_m, A_m)}{(\beta, B)}$ with a
finite list of signed premises and a signed conclusion. -/
structure InferenceRule where
  /-- List of signed formula premises $(\alpha_1, A_1), \ldots, (\alpha_m, A_m)$. -/
  premises : List SignedFormula
  /-- Signed formula conclusion $(\beta, B)$. -/
  conclusion : SignedFormula
  deriving DecidableEq, Repr

/-- Uniform substitution applied to an inference rule. -/
def InferenceRule.subst (r : InferenceRule) (σ : Atom → Formula) : InferenceRule where
  premises := r.premises.map (fun φ ↦ (φ.1, φ.2.subst σ))
  conclusion := (r.conclusion.1, r.conclusion.2.subst σ)

/-- Dual translation $\mathtt{tr}$ applied to an inference rule. -/
def InferenceRule.tr (r : InferenceRule) : InferenceRule where
  premises := r.premises.map SignedFormula.tr
  conclusion := r.conclusion.tr

@[simp] theorem InferenceRule.tr_tr (r : InferenceRule) : r.tr.tr = r := by
  cases r
  simp [InferenceRule.tr, List.map_map, Function.comp_def]

/-- A set $G$ of signed formulas is closed under an inference rule $r$ if for every uniform
substitution $\sigma$, membership of all substituted premises in $G$ implies membership of the
substituted conclusion in $G$. -/
def IsClosedUnderRule (G : Set SignedFormula) (r : InferenceRule) : Prop :=
  ∀ σ : Atom → Formula,
    (∀ φ ∈ r.premises, (φ.1, φ.2.subst σ) ∈ G) →
    (r.conclusion.1, r.conclusion.2.subst σ) ∈ G

/-! ### Section 3.1: Relational frames and frame classes -/

/-- Relational composition $(R \circ S)(s, t) \iff \exists u, R(s, u) \wedge S(u, t)$. -/
def RelComp {W : Type*} (R S : W → W → Prop) (s t : W) : Prop :=
  ∃ u : W, R s u ∧ S u t

/-- Converse (inverse) relation $R^{-1}(s, t) \iff R(t, s)$ (so $\ge$ is `RelInv le`). -/
@[reducible] def RelInv {W : Type*} (R : W → W → Prop) (s t : W) : Prop := R t s

/-- Inclusion $R \subseteq S$ between binary relations on $W$. -/
def RelSub {W : Type*} (R S : W → W → Prop) : Prop := ∀ ⦃s t : W⦄, R s t → S s t

/-- A subset $U \subseteq W$ is $\le$-closed (upward closed) if $s \in U$ and $s \le t$ imply
$t \in U$. -/
def IsLeClosed {W : Type*} (le : W → W → Prop) (U : Set W) : Prop :=
  ∀ ⦃s t : W⦄, s ∈ U → le s t → t ∈ U

@[simp] theorem relInv_relInv {W : Type*} (R : W → W → Prop) : RelInv (RelInv R) = R := rfl

/-- A relational frame $(W, \le, R)$ consisting of a nonempty world carrier $W$ equipped with a
preorder $\le$ and a binary accessibility relation $R$. -/
@[ext]
structure Frame where
  /-- Nonempty world carrier $W$. -/
  World : Type
  /-- Nonemptiness witness for $W$. -/
  nonempty : Nonempty World
  /-- Preorder relation $\le$ on $W$. -/
  le : World → World → Prop
  /-- Accessibility relation $R$ on $W$. -/
  rel : World → World → Prop
  /-- Reflexivity of $\le$. -/
  le_refl : ∀ s : World, le s s
  /-- Transitivity of $\le$. -/
  le_trans : ∀ {s t u : World}, le s t → le t u → le s u

instance (F : Frame) : Nonempty F.World := F.nonempty

/-- A frame $(W, \le, R)$ is serial if $\forall s \in W, \exists t \in W, s R t$. -/
def Frame.IsSerial (F : Frame) : Prop := ∀ s : F.World, ∃ t : F.World, F.rel s t

/-- A frame $(W, \le, R)$ is reflexive if $\forall s \in W, s R s$. -/
def Frame.IsReflexive (F : Frame) : Prop := ∀ s : F.World, F.rel s s

/-- A frame $(W, \le, R)$ is symmetric if $\forall s, t \in W, s R t \to t R s$. -/
def Frame.IsSymmetric (F : Frame) : Prop := ∀ ⦃s t : F.World⦄, F.rel s t → F.rel t s

/-- A frame $(W, \le, R)$ is transitive if $\forall s, t, u \in W, s R t \to t R u \to s R u$. -/
def Frame.IsTransitive (F : Frame) : Prop :=
  ∀ ⦃s t u : F.World⦄, F.rel s t → F.rel t u → F.rel s u

/-- A frame $(W, \le, R)$ is Euclidean if $\forall s, t, u \in W, s R t \to s R u \to t R u$. -/
def Frame.IsEuclidean (F : Frame) : Prop :=
  ∀ ⦃s t u : F.World⦄, F.rel s t → F.rel s u → F.rel t u

/-- A frame $(W, \le, R)$ is deterministic if $\forall s, t, u \in W, s R t \to s R u \to t = u$. -/
def Frame.IsDeterministic (F : Frame) : Prop :=
  ∀ ⦃s t u : F.World⦄, F.rel s t → F.rel s u → t = u

/-- Order-dual frame $(W, \le, R)^{\mathtt{tr}} := (W, \ge, R)$. -/
@[reducible] def Frame.tr (F : Frame) : Frame where
  World := F.World
  nonempty := F.nonempty
  le := RelInv F.le
  rel := F.rel
  le_refl := F.le_refl
  le_trans := fun h1 h2 ↦ F.le_trans h2 h1

@[simp] theorem Frame.tr_world (F : Frame) : F.tr.World = F.World := rfl
@[simp] theorem Frame.tr_le (F : Frame) : F.tr.le = RelInv F.le := rfl
@[simp] theorem Frame.tr_rel (F : Frame) : F.tr.rel = F.rel := rfl
@[simp] theorem Frame.tr_tr (F : Frame) : F.tr.tr = F := rfl

/-- Order-dual class of frames
$\mathcal{C}^{\mathtt{tr}} := \{F^{\mathtt{tr}} : F \in \mathcal{C}\}$. -/
def trClass (C : Set Frame) : Set Frame := Frame.tr '' C

@[simp] theorem mem_trClass_iff {C : Set Frame} {F : Frame} :
    F ∈ trClass C ↔ F.tr ∈ C := by
  constructor
  · rintro ⟨G, hG, rfl⟩
    exact hG
  · intro h
    exact ⟨F.tr, h, rfl⟩

@[simp] theorem trClass_trClass (C : Set Frame) : trClass (trClass C) = C := by
  ext F
  simp

/-- A class of frames $\mathcal{C}$ is dual if $\mathcal{C}^{\mathtt{tr}} = \mathcal{C}$. -/
def IsDualClass (C : Set Frame) : Prop := trClass C = C

theorem isDualClass_iff {C : Set Frame} :
    IsDualClass C ↔ ∀ F : Frame, F ∈ C ↔ F.tr ∈ C := by
  unfold IsDualClass
  rw [Set.ext_iff]
  exact forall_congr' fun F ↦ by rw [mem_trClass_iff]; exact iff_comm

/-- The class $\mathcal{C}_{\mathbf{all}}$ of all frames. -/
def C_all : Set Frame := Set.univ

/-- The class $\mathcal{C}_{\mathbf{ser}}$ of all serial frames. -/
def C_ser : Set Frame := {F | F.IsSerial}

/-- The class $\mathcal{C}_{\mathbf{ref}}$ of all reflexive frames. -/
def C_ref : Set Frame := {F | F.IsReflexive}

/-- The class $\mathcal{C}_{\mathbf{sym}}$ of all symmetric frames. -/
def C_sym : Set Frame := {F | F.IsSymmetric}

/-- The class $\mathcal{C}_{\mathbf{tra}}$ of all transitive frames. -/
def C_tra : Set Frame := {F | F.IsTransitive}

/-- The class $\mathcal{C}_{\mathbf{Euc}}$ of all Euclidean frames. -/
def C_Euc : Set Frame := {F | F.IsEuclidean}

/-- The class $\mathcal{C}_{\mathbf{det}}$ of all deterministic frames. -/
def C_det : Set Frame := {F | F.IsDeterministic}

@[simp] theorem isDualClass_C_all : IsDualClass C_all := by
  rw [isDualClass_iff]
  intro F
  simp [C_all]

/-! ### Section 3.2: Confluences -/

/-- A frame $(W, \le, R)$ is forward confluent if ${\ge} \circ R \subseteq R \circ {\ge}$. -/
def Frame.IsForwardConfluent (F : Frame) : Prop :=
  RelSub (RelComp (RelInv F.le) F.rel) (RelComp F.rel (RelInv F.le))

/-- A frame $(W, \le, R)$ is backward confluent if $R \circ {\le} \subseteq {\le} \circ R$. -/
def Frame.IsBackwardConfluent (F : Frame) : Prop :=
  RelSub (RelComp F.rel F.le) (RelComp F.le F.rel)

/-- A frame $(W, \le, R)$ is downward confluent if ${\le} \circ R \subseteq R \circ {\le}$. -/
def Frame.IsDownwardConfluent (F : Frame) : Prop :=
  RelSub (RelComp F.le F.rel) (RelComp F.rel F.le)

/-- A frame $(W, \le, R)$ is upward confluent if $R \circ {\ge} \subseteq {\ge} \circ R$. -/
def Frame.IsUpwardConfluent (F : Frame) : Prop :=
  RelSub (RelComp F.rel (RelInv F.le)) (RelComp (RelInv F.le) F.rel)

/-- The class $\mathcal{C}_{\mathbf{f}}$ of all forward confluent frames. -/
def C_f : Set Frame := {F | F.IsForwardConfluent}

/-- The class $\mathcal{C}_{\mathbf{b}}$ of all backward confluent frames. -/
def C_b : Set Frame := {F | F.IsBackwardConfluent}

/-- The class $\mathcal{C}_{\mathbf{d}}$ of all downward confluent frames. -/
def C_d : Set Frame := {F | F.IsDownwardConfluent}

/-- The class $\mathcal{C}_{\mathbf{u}}$ of all upward confluent frames. -/
def C_u : Set Frame := {F | F.IsUpwardConfluent}

/-- The class $\mathcal{C}_{\mathbf{fb}}$ of all forward and backward confluent frames. -/
def C_fb : Set Frame := C_f ∩ C_b

/-- The class $\mathcal{C}_{\mathbf{fd}}$ of all forward and downward confluent frames. -/
def C_fd : Set Frame := C_f ∩ C_d

/-- The class $\mathcal{C}_{\mathbf{fu}}$ of all forward and upward confluent frames. -/
def C_fu : Set Frame := C_f ∩ C_u

/-- The class $\mathcal{C}_{\mathbf{bd}}$ of all backward and downward confluent frames. -/
def C_bd : Set Frame := C_b ∩ C_d

/-- The class $\mathcal{C}_{\mathbf{bu}}$ of all backward and upward confluent frames. -/
def C_bu : Set Frame := C_b ∩ C_u

/-- The class $\mathcal{C}_{\mathbf{du}}$ of all downward and upward confluent frames. -/
def C_du : Set Frame := C_d ∩ C_u

/-- The class $\mathcal{C}_{\mathbf{fbd}}$ of all forward, backward, and downward confluent
frames. -/
def C_fbd : Set Frame := C_f ∩ C_b ∩ C_d

/-- The class $\mathcal{C}_{\mathbf{fbu}}$ of all forward, backward, and upward confluent frames. -/
def C_fbu : Set Frame := C_f ∩ C_b ∩ C_u

/-- The class $\mathcal{C}_{\mathbf{fdu}}$ of all forward, downward, and upward confluent frames. -/
def C_fdu : Set Frame := C_f ∩ C_d ∩ C_u

/-- The class $\mathcal{C}_{\mathbf{bdu}}$ of all backward, downward, and upward confluent
frames. -/
def C_bdu : Set Frame := C_b ∩ C_d ∩ C_u

/-- The class $\mathcal{C}_{\mathbf{fbdu}}$ of all forward, backward, downward, and upward
confluent frames. -/
def C_fbdu : Set Frame := C_f ∩ C_b ∩ C_d ∩ C_u

/-- A frame $F$ is in $\mathcal{C}_{\mathbf{f}}$ if and only if $F^{\mathtt{tr}}$ is in
$\mathcal{C}_{\mathbf{d}}$. -/
theorem mem_C_f_iff_tr_mem_C_d (F : Frame) : F ∈ C_f ↔ F.tr ∈ C_d := Iff.rfl

/-- A frame $F$ is in $\mathcal{C}_{\mathbf{b}}$ if and only if $F^{\mathtt{tr}}$ is in
$\mathcal{C}_{\mathbf{u}}$. -/
theorem mem_C_b_iff_tr_mem_C_u (F : Frame) : F ∈ C_b ↔ F.tr ∈ C_u := Iff.rfl

/-- A frame $F$ is in $\mathcal{C}_{\mathbf{d}}$ if and only if $F^{\mathtt{tr}}$ is in
$\mathcal{C}_{\mathbf{f}}$. -/
theorem mem_C_d_iff_tr_mem_C_f (F : Frame) : F ∈ C_d ↔ F.tr ∈ C_f := Iff.rfl

/-- A frame $F$ is in $\mathcal{C}_{\mathbf{u}}$ if and only if $F^{\mathtt{tr}}$ is in
$\mathcal{C}_{\mathbf{b}}$. -/
theorem mem_C_u_iff_tr_mem_C_b (F : Frame) : F ∈ C_u ↔ F.tr ∈ C_b := Iff.rfl

@[simp] theorem trClass_C_f : trClass C_f = C_d := by
  ext F; exact mem_trClass_iff.trans (mem_C_f_iff_tr_mem_C_d F.tr)

@[simp] theorem trClass_C_d : trClass C_d = C_f := by
  ext F; exact mem_trClass_iff.trans (mem_C_d_iff_tr_mem_C_f F.tr)

@[simp] theorem trClass_C_b : trClass C_b = C_u := by
  ext F; exact mem_trClass_iff.trans (mem_C_b_iff_tr_mem_C_u F.tr)

@[simp] theorem trClass_C_u : trClass C_u = C_b := by
  ext F; exact mem_trClass_iff.trans (mem_C_u_iff_tr_mem_C_b F.tr)

/-! ### Section 3.3: Valuations and models -/

/-- A subset $U \subseteq W$ is $\le$-closed if and only if its complement $W \setminus U$ is
$\ge$-closed. -/
theorem isLeClosed_iff_compl_isGeClosed {W : Type*} {le : W → W → Prop} {U : Set W} :
    IsLeClosed le U ↔ IsLeClosed (RelInv le) Uᶜ := by
  constructor
  · intro h s t hs hts ht
    exact hs (h ht hts)
  · intro h s t hs hst
    by_contra ht
    exact h ht hst hs

/-- A valuation $V : \mathbf{At} \to \wp(W)$ on a frame $F = (W, \le, R)$ assigning a $\le$-closed
subset of $W$ to each atom. -/
@[ext]
structure Valuation (F : Frame) where
  /-- Assignment of a set of worlds to each atomic proposition. -/
  val : Atom → Set F.World
  /-- Upward closure of the valuation of each atom with respect to $\le$. -/
  isLeClosed : ∀ p : Atom, IsLeClosed F.le (val p)

/-- The complement valuation $V^{\mathtt{tr}}$ on $F^{\mathtt{tr}} = (W, \ge, R)$ defined by
$V^{\mathtt{tr}}(p) = W \setminus V(p)$. -/
@[reducible] def Valuation.tr {F : Frame} (V : Valuation F) : Valuation F.tr where
  val p := (V.val p)ᶜ
  isLeClosed p := isLeClosed_iff_compl_isGeClosed.mp (V.isLeClosed p)

@[simp] theorem Valuation.tr_val {F : Frame} (V : Valuation F) (p : Atom) :
    V.tr.val p = (V.val p)ᶜ := rfl

@[simp] theorem Valuation.tr_tr {F : Frame} (V : Valuation F) : V.tr.tr = V := by
  cases V
  simp [Valuation.tr, compl_compl]

/-- A relational model $(W, \le, R, V)$ consisting of a frame $(W, \le, R)$ and a valuation $V$ on
$(W, \le)$. -/
@[ext]
structure Model where
  /-- Underlying frame $(W, \le, R)$. -/
  toFrame : Frame
  /-- Valuation $V$ on $(W, \le)$. -/
  valuation : Valuation toFrame

/-- Dual model $(W, \le, R, V)^{\mathtt{tr}} := (W, \ge, R, V^{\mathtt{tr}})$. -/
@[reducible] def Model.tr (M : Model) : Model where
  toFrame := M.toFrame.tr
  valuation := M.valuation.tr

@[simp] theorem Model.tr_toFrame (M : Model) : M.tr.toFrame = M.toFrame.tr := rfl
@[simp] theorem Model.tr_valuation (M : Model) : M.tr.valuation = M.valuation.tr := rfl

@[simp] theorem Model.tr_tr (M : Model) : M.tr.tr = M := by
  cases M
  simp [Model.tr]

/-! ### Section 3.4: Satisfiability of formulas and heredity -/

/-- Satisfaction relation $(W, \le, R, V), s \models A$ for a formula $A$ at a world $s$ of a
model $M$. -/
@[simp] def Satisfies (M : Model) (s : M.toFrame.World) : Formula → Prop
  | .var p => s ∈ M.valuation.val p
  | .imp A B => ∀ t, M.toFrame.le s t → ¬ Satisfies M t A ∨ Satisfies M t B
  | .coimp A B => ∃ t, M.toFrame.le t s ∧ ¬ Satisfies M t A ∧ Satisfies M t B
  | .top => True
  | .bot => False
  | .or A B => Satisfies M s A ∨ Satisfies M s B
  | .and A B => Satisfies M s A ∧ Satisfies M s B
  | .dia A => ∃ t, M.toFrame.le t s ∧ ∃ u, M.toFrame.rel t u ∧ Satisfies M u A
  | .box A => ∀ t, M.toFrame.le s t → ∀ u, M.toFrame.rel t u → Satisfies M u A
  | .bdia A => ∀ t, M.toFrame.le s t → ∃ u, M.toFrame.rel t u ∧ Satisfies M u A
  | .bbox A => ∃ t, M.toFrame.le t s ∧ ∀ u, M.toFrame.rel t u → Satisfies M u A

theorem satisfies_imp_iff (M : Model) (s : M.toFrame.World) (A B : Formula) :
    Satisfies M s (A.imp B) ↔ ∀ t, M.toFrame.le s t → Satisfies M t A → Satisfies M t B := by
  simp only [Satisfies, Classical.or_iff_not_imp_left, not_not]

/-- Heredity property of formula satisfaction: if $s \models A$ and $s \le t$, then
$t \models A$. -/
theorem Satisfies.mono {M : Model} {A : Formula} {s t : M.toFrame.World}
    (hs : Satisfies M s A) (hle : M.toFrame.le s t) : Satisfies M t A := by
  induction A generalizing s t with
  | var p => exact M.valuation.isLeClosed p hs hle
  | imp A B _ _ => intro u htu; exact hs u (M.toFrame.le_trans hle htu)
  | coimp A B _ _ =>
    rcases hs with ⟨u, hus, hnA, hB⟩
    exact ⟨u, M.toFrame.le_trans hus hle, hnA, hB⟩
  | top => trivial
  | bot => exact False.elim hs
  | or A B ihA ihB => exact hs.elim (fun hA ↦ Or.inl (ihA hA hle)) (fun hB ↦ Or.inr (ihB hB hle))
  | and A B ihA ihB => exact ⟨ihA hs.1 hle, ihB hs.2 hle⟩
  | dia A _ =>
    rcases hs with ⟨u, hus, v, hruv, hv⟩
    exact ⟨u, M.toFrame.le_trans hus hle, v, hruv, hv⟩
  | box A _ => intro u htu v hruv; exact hs u (M.toFrame.le_trans hle htu) v hruv
  | bdia A _ => intro u htu; exact hs u (M.toFrame.le_trans hle htu)
  | bbox A _ =>
    rcases hs with ⟨u, hus, hu⟩
    exact ⟨u, M.toFrame.le_trans hus hle, hu⟩

/-- Predicate characterizing $\{\leftharpoondown, \blacklozenge, \blacksquare\}$-free formulas
(the standard intuitionistic modal fragment of Fischer Servi and Božić–Došen). -/
@[simp] def Formula.IsHBCFree : Formula → Prop
  | .var _ | .top | .bot => True
  | .imp A B | .or A B | .and A B => A.IsHBCFree ∧ B.IsHBCFree
  | .dia A | .box A => A.IsHBCFree
  | .coimp _ _ | .bdia _ | .bbox _ => False

/-- Predicate characterizing $\{\leftharpoondown, \lozenge, \blacksquare\}$-free formulas
(the intuitionistic modal fragment of Wijesekera). -/
@[simp] def Formula.IsWFree : Formula → Prop
  | .var _ | .top | .bot => True
  | .imp A B | .or A B | .and A B => A.IsWFree ∧ B.IsWFree
  | .box A | .bdia A => A.IsWFree
  | .coimp _ _ | .dia _ | .bbox _ => False

/-- Božić–Došen satisfaction relation $s \models_{\mathtt{BD}} A$, where $\lozenge$ and $\square$
are evaluated directly along $R$ without composing with the intuitionistic preorder $\le$. -/
@[simp] def SatisfiesBD (M : Model) (s : M.toFrame.World) : Formula → Prop
  | .var p => s ∈ M.valuation.val p
  | .imp A B => ∀ t, M.toFrame.le s t → ¬ SatisfiesBD M t A ∨ SatisfiesBD M t B
  | .coimp A B => ∃ t, M.toFrame.le t s ∧ ¬ SatisfiesBD M t A ∧ SatisfiesBD M t B
  | .top => True
  | .bot => False
  | .or A B => SatisfiesBD M s A ∨ SatisfiesBD M s B
  | .and A B => SatisfiesBD M s A ∧ SatisfiesBD M s B
  | .dia A => ∃ t, M.toFrame.rel s t ∧ SatisfiesBD M t A
  | .box A => ∀ t, M.toFrame.rel s t → SatisfiesBD M t A
  | .bdia A => ∀ t, M.toFrame.le s t → ∃ u, M.toFrame.rel t u ∧ SatisfiesBD M u A
  | .bbox A => ∃ t, M.toFrame.le t s ∧ ∀ u, M.toFrame.rel t u → SatisfiesBD M u A

/-- Fischer Servi satisfaction relation $s \models_{\mathtt{FS}} A$, where $\lozenge$ is evaluated
directly along $R$ and $\square$ is evaluated along ${\le} \circ R$. -/
@[simp] def SatisfiesFS (M : Model) (s : M.toFrame.World) : Formula → Prop
  | .var p => s ∈ M.valuation.val p
  | .imp A B => ∀ t, M.toFrame.le s t → ¬ SatisfiesFS M t A ∨ SatisfiesFS M t B
  | .coimp A B => ∃ t, M.toFrame.le t s ∧ ¬ SatisfiesFS M t A ∧ SatisfiesFS M t B
  | .top => True
  | .bot => False
  | .or A B => SatisfiesFS M s A ∨ SatisfiesFS M s B
  | .and A B => SatisfiesFS M s A ∧ SatisfiesFS M s B
  | .dia A => ∃ t, M.toFrame.rel s t ∧ SatisfiesFS M t A
  | .box A => ∀ t, M.toFrame.le s t → ∀ u, M.toFrame.rel t u → SatisfiesFS M u A
  | .bdia A => ∀ t, M.toFrame.le s t → ∃ u, M.toFrame.rel t u ∧ SatisfiesFS M u A
  | .bbox A => ∃ t, M.toFrame.le t s ∧ ∀ u, M.toFrame.rel t u → SatisfiesFS M u A

/-- Wijesekera satisfaction relation $s \models_{\mathtt{W}} A$ on $\{\leftharpoondown, \lozenge,
\blacksquare\}$-free formulas, evaluating possibility $\blacklozenge$ and necessity $\square$
along ${\le} \circ R$. -/
def SatisfiesW (M : Model) (s : M.toFrame.World) : Formula → Prop := Satisfies M s

/-- Over any forward confluent frame ($F \in \mathcal{C}_{\mathbf{f}}$), Fischer Servi satisfaction
$s \models_{\mathtt{FS}} A$ coincides with $s \models A$ for every
$\{\leftharpoondown, \blacklozenge, \blacksquare\}$-free formula $A$. -/
theorem satisfiesFS_iff_satisfies_of_mem_C_f (M : Model) (hF : M.toFrame ∈ C_f)
    {A : Formula} (hA : A.IsHBCFree) (s : M.toFrame.World) :
    SatisfiesFS M s A ↔ Satisfies M s A := by
  induction A generalizing s with
  | var p | top | bot => rfl
  | imp A B ihA ihB =>
    rcases hA with ⟨hA, hB⟩
    simp only [SatisfiesFS, Satisfies]
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦ by rw [ihA hA t, ihB hB t]
  | or A B ihA ihB | and A B ihA ihB =>
    rcases hA with ⟨hA, hB⟩
    simp only [SatisfiesFS, Satisfies, ihA hA s, ihB hB s]
  | dia A ihA =>
    simp only [SatisfiesFS, Satisfies]
    constructor
    · rintro ⟨u, hsu, hu⟩
      exact ⟨s, M.toFrame.le_refl s, u, hsu, (ihA hA u).mp hu⟩
    · rintro ⟨t, hts, u, htu, hu⟩
      rcases hF ⟨t, hts, htu⟩ with ⟨v, hsv, hvu⟩
      exact ⟨v, hsv, (ihA hA v).mpr (hu.mono hvu)⟩
  | box A ihA =>
    simp only [SatisfiesFS, Satisfies]
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦
      forall_congr' fun u ↦ imp_congr_right fun _ ↦ ihA hA u
  | coimp _ _ | bdia _ | bbox _ => exact False.elim hA

/-- Over any forward and downward confluent frame ($F \in \mathcal{C}_{\mathbf{fd}}$), Božić–Došen
satisfaction $s \models_{\mathtt{BD}} A$ coincides with $s \models A$ for every
$\{\leftharpoondown, \blacklozenge, \blacksquare\}$-free formula $A$. -/
theorem satisfiesBD_iff_satisfies_of_mem_C_fd (M : Model) (hF : M.toFrame ∈ C_fd)
    {A : Formula} (hA : A.IsHBCFree) (s : M.toFrame.World) :
    SatisfiesBD M s A ↔ Satisfies M s A := by
  rcases hF with ⟨hFf, hFd⟩
  induction A generalizing s with
  | var p | top | bot => rfl
  | imp A B ihA ihB =>
    rcases hA with ⟨hA, hB⟩
    simp only [SatisfiesBD, Satisfies]
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦ by rw [ihA hA t, ihB hB t]
  | or A B ihA ihB | and A B ihA ihB =>
    rcases hA with ⟨hA, hB⟩
    simp only [SatisfiesBD, Satisfies, ihA hA s, ihB hB s]
  | dia A ihA =>
    simp only [SatisfiesBD, Satisfies]
    constructor
    · rintro ⟨u, hsu, hu⟩
      exact ⟨s, M.toFrame.le_refl s, u, hsu, (ihA hA u).mp hu⟩
    · rintro ⟨t, hts, u, htu, hu⟩
      rcases hFf ⟨t, hts, htu⟩ with ⟨v, hsv, hvu⟩
      exact ⟨v, hsv, (ihA hA v).mpr (hu.mono hvu)⟩
  | box A ihA =>
    simp only [SatisfiesBD, Satisfies]
    constructor
    · intro h t hst u htu
      rcases hFd ⟨t, hst, htu⟩ with ⟨v, hsv, hvu⟩
      exact ((ihA hA v).mp (h v hsv)).mono hvu
    · intro h u hsu
      exact (ihA hA u).mpr (h s (M.toFrame.le_refl s) u hsu)
  | coimp _ _ | bdia _ | bbox _ => exact False.elim hA

/-- Over any forward and downward confluent frame ($F \in \mathcal{C}_{\mathbf{fd}}$), Božić–Došen
satisfaction $s \models_{\mathtt{BD}} A$ and Fischer Servi satisfaction $s \models_{\mathtt{FS}} A$
coincide for every $\{\leftharpoondown, \blacklozenge, \blacksquare\}$-free formula $A$. -/
theorem satisfiesBD_iff_satisfiesFS_of_mem_C_fd (M : Model) (hF : M.toFrame ∈ C_fd)
    {A : Formula} (hA : A.IsHBCFree) (s : M.toFrame.World) :
    SatisfiesBD M s A ↔ SatisfiesFS M s A :=
  (satisfiesBD_iff_satisfies_of_mem_C_fd M hF hA s).trans
    (satisfiesFS_iff_satisfies_of_mem_C_f M hF.1 hA s).symm

/-- Over any frame ($F \in \mathcal{C}_{\mathbf{all}}$), Wijesekera satisfaction
$s \models_{\mathtt{W}} A$ coincides with $s \models A$. -/
theorem satisfiesW_iff_satisfies (M : Model) (A : Formula) (s : M.toFrame.World) :
    SatisfiesW M s A ↔ Satisfies M s A :=
  Iff.rfl

/-- Satisfaction condition for intuitionistic negation ${\rceil}A$:
$s \models {\rceil}A \iff \forall t \ge s, t \not\models A$. -/
@[simp] theorem satisfies_rneg_iff (M : Model) (s : M.toFrame.World) (A : Formula) :
    Satisfies M s A.rneg ↔ ∀ t, M.toFrame.le s t → ¬ Satisfies M t A := by
  simp [Formula.rneg]

/-- Satisfaction condition for dual negation ${\lfloor}A$:
$s \models {\lfloor}A \iff \exists t \le s, t \not\models A$. -/
@[simp] theorem satisfies_lneg_iff (M : Model) (s : M.toFrame.World) (A : Formula) :
    Satisfies M s A.lneg ↔ ∃ t, M.toFrame.le t s ∧ ¬ Satisfies M t A := by
  simp [Formula.lneg]

/-- Satisfaction condition for $A \curlyvee B := (A \rightharpoonup B) \rightharpoonup B$. -/
theorem satisfies_curlyOr_iff (M : Model) (s : M.toFrame.World) (A B : Formula) :
    Satisfies M s (A.curlyOr B) ↔
      ∀ t, M.toFrame.le s t →
        (∃ u, M.toFrame.le t u ∧ Satisfies M u A ∧ ¬ Satisfies M u B) ∨ Satisfies M t B := by
  unfold Formula.curlyOr
  simp only [Satisfies]
  refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ or_congr_left ?_
  push Not
  rfl

/-- Satisfaction condition for $A \curlywedge B := (A \leftharpoondown B) \leftharpoondown B$. -/
theorem satisfies_curlyAnd_iff (M : Model) (s : M.toFrame.World) (A B : Formula) :
    Satisfies M s (A.curlyAnd B) ↔
      ∃ t, M.toFrame.le t s ∧
        (∀ u, M.toFrame.le u t → Satisfies M u A ∨ ¬ Satisfies M u B) ∧ Satisfies M t B := by
  unfold Formula.curlyAnd
  simp only [Satisfies]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  push Not
  exact forall_congr' fun u ↦ imp_congr_right fun _ ↦ Classical.or_iff_not_imp_left.symm

/-! ### Section 3.5: Satisfiability of signed formulas, model truth, and frame/class validity -/

/-- Satisfaction relation $s \models (\alpha, A)$ for a signed formula $(\alpha, A)$ at world $s$
in model $M$: $s \models (+, A) \iff s \models A$ and $s \models (-, A) \iff s \not\models A$. -/
@[simp] def SatisfiesSigned (M : Model) (s : M.toFrame.World) (φ : SignedFormula) : Prop :=
  match φ.1 with
  | .pos => Satisfies M s φ.2
  | .neg => ¬ Satisfies M s φ.2

/-- Formula-level semantic duality: $M, s \models A \iff M^{\mathtt{tr}}, s \not\models
\mathtt{tr}(A)$. -/
theorem satisfies_iff_not_satisfies_tr (M : Model) (s : M.toFrame.World) (A : Formula) :
    Satisfies M s A ↔ ¬ Satisfies M.tr s A.tr := by
  induction A generalizing s with
  | var p => simp [Satisfies, Set.mem_compl_iff]
  | imp A B ihA ihB =>
    simp only [Formula.tr, Satisfies]
    push Not
    refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
    rw [ihA t, ihB t, Classical.or_iff_not_imp_left, not_not]
  | coimp A B ihA ihB =>
    simp only [Formula.tr, Satisfies]
    push Not
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
    rw [ihA t, ihB t, not_not]
  | top | bot => simp
  | or A B ihA ihB | and A B ihA ihB =>
    simp only [Formula.tr, Satisfies, ihA s, ihB s]
    tauto
  | dia A ihA =>
    simp only [Formula.tr, Satisfies]
    push Not
    exact exists_congr fun t ↦ and_congr_right fun _ ↦
      exists_congr fun u ↦ and_congr_right fun _ ↦ ihA u
  | box A ihA =>
    simp only [Formula.tr, Satisfies]
    push Not
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦
      forall_congr' fun u ↦ imp_congr_right fun _ ↦ ihA u
  | bdia A ihA =>
    simp only [Formula.tr, Satisfies]
    push Not
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦
      exists_congr fun u ↦ and_congr_right fun _ ↦ ihA u
  | bbox A ihA =>
    simp only [Formula.tr, Satisfies]
    push Not
    exact exists_congr fun t ↦ and_congr_right fun _ ↦
      forall_congr' fun u ↦ imp_congr_right fun _ ↦ ihA u

/-- Semantic duality for signed formulas:
$(W, \le, R, V), s \models (\alpha, A) \iff
(W, \le, R, V)^{\mathtt{tr}}, s \models \mathtt{tr}(\alpha, A)$. -/
theorem satisfiesSigned_iff_tr (M : Model) (s : M.toFrame.World) (φ : SignedFormula) :
    SatisfiesSigned M s φ ↔ SatisfiesSigned M.tr s φ.tr := by
  rcases φ with ⟨α, A⟩
  cases α with
  | pos => exact satisfies_iff_not_satisfies_tr M s A
  | neg =>
    simp only [SignedFormula.tr, Sign.tr, SatisfiesSigned]
    rw [satisfies_iff_not_satisfies_tr M s A, not_not]

/-- A signed formula $\varphi = (\alpha, A)$ is true in a model $M$
(written $M \models (\alpha, A)$) if $s \models (\alpha, A)$ for all worlds $s \in W$. -/
def ModelValid (M : Model) (φ : SignedFormula) : Prop :=
  ∀ s : M.toFrame.World, SatisfiesSigned M s φ

/-- Model truth of $(\alpha, A)$ is equivalent to model truth of $(+, A\mid^\alpha)$. -/
theorem modelValid_iff_projUpper (M : Model) (φ : SignedFormula) :
    ModelValid M φ ↔ ModelValid M (.pos, φ.2.projUpper φ.1) := by
  rcases φ with ⟨α, A⟩
  cases α with
  | pos => rfl
  | neg =>
    simp only [ModelValid, Formula.projUpper, SatisfiesSigned, satisfies_rneg_iff]
    exact ⟨fun h s t _ ↦ h t, fun h s ↦ h s s (M.toFrame.le_refl s)⟩

/-- Model truth of $(\alpha, A)$ is equivalent to model truth of $(-, A\mid_\alpha)$. -/
theorem modelValid_iff_projLower (M : Model) (φ : SignedFormula) :
    ModelValid M φ ↔ ModelValid M (.neg, φ.2.projLower φ.1) := by
  rcases φ with ⟨α, A⟩
  cases α with
  | pos =>
    simp only [ModelValid, Formula.projLower, SatisfiesSigned, satisfies_lneg_iff]
    push Not
    exact ⟨fun h s t _ ↦ h t, fun h s ↦ h s s (M.toFrame.le_refl s)⟩
  | neg => rfl

/-- For every model $M$ and signed formula $(\alpha, A)$, the following are equivalent:
1) $M \models (\alpha, A)$; 2) $M \models (+, A\mid^\alpha)$; 3) $M \models (-, A\mid_\alpha)$. -/
theorem modelValid_proj_tfae (M : Model) (φ : SignedFormula) :
    [ModelValid M φ,
     ModelValid M (.pos, φ.2.projUpper φ.1),
     ModelValid M (.neg, φ.2.projLower φ.1)].TFAE := by
  tfae_have 1 ↔ 2 := modelValid_iff_projUpper M φ
  tfae_have 1 ↔ 3 := modelValid_iff_projLower M φ
  tfae_finish

/-- Model truth duality: $M \models (\alpha, A) \iff M^{\mathtt{tr}} \models
\mathtt{tr}(\alpha, A)$. -/
theorem modelValid_iff_tr (M : Model) (φ : SignedFormula) :
    ModelValid M φ ↔ ModelValid M.tr φ.tr :=
  forall_congr' fun s ↦ satisfiesSigned_iff_tr M s φ

/-- A signed formula $\varphi = (\alpha, A)$ is valid in a frame $F$ (written
$F \models (\alpha, A)$) if $\langle F, V \rangle \models (\alpha, A)$ for all valuations $V$ on
$F$. -/
def FrameValid (F : Frame) (φ : SignedFormula) : Prop :=
  ∀ V : Valuation F, ModelValid ⟨F, V⟩ φ

/-- No frame validates $(+, \bot)$. -/
@[simp] theorem not_frameValid_pos_bot (F : Frame) : ¬ FrameValid F (.pos, .bot) := fun h ↦
  let ⟨s⟩ := F.nonempty; h ⟨fun _ ↦ ∅, fun _ _ _ hs _ ↦ hs⟩ s

/-- No frame validates $(-, \top)$. -/
@[simp] theorem not_frameValid_neg_top (F : Frame) : ¬ FrameValid F (.neg, .top) := fun h ↦
  let ⟨s⟩ := F.nonempty; h ⟨fun _ ↦ ∅, fun _ _ _ hs _ ↦ hs⟩ s trivial

/-- Every frame validates $(+, \top)$. -/
@[simp] theorem frameValid_pos_top (F : Frame) : FrameValid F (.pos, .top) := fun _ _ ↦ trivial

/-- Frame validity of $(\alpha, A)$ is equivalent to frame validity of $(+, A\mid^\alpha)$. -/
theorem frameValid_iff_projUpper (F : Frame) (φ : SignedFormula) :
    FrameValid F φ ↔ FrameValid F (.pos, φ.2.projUpper φ.1) :=
  forall_congr' fun V ↦ modelValid_iff_projUpper ⟨F, V⟩ φ

/-- Frame validity of $(\alpha, A)$ is equivalent to frame validity of $(-, A\mid_\alpha)$. -/
theorem frameValid_iff_projLower (F : Frame) (φ : SignedFormula) :
    FrameValid F φ ↔ FrameValid F (.neg, φ.2.projLower φ.1) :=
  forall_congr' fun V ↦ modelValid_iff_projLower ⟨F, V⟩ φ

/-- For every frame $F$ and signed formula $(\alpha, A)$, the following are equivalent:
1) $F \models (\alpha, A)$; 2) $F \models (+, A\mid^\alpha)$; 3) $F \models (-, A\mid_\alpha)$. -/
theorem frameValid_proj_tfae (F : Frame) (φ : SignedFormula) :
    [FrameValid F φ,
     FrameValid F (.pos, φ.2.projUpper φ.1),
     FrameValid F (.neg, φ.2.projLower φ.1)].TFAE := by
  tfae_have 1 ↔ 2 := frameValid_iff_projUpper F φ
  tfae_have 1 ↔ 3 := frameValid_iff_projLower F φ
  tfae_finish

/-- Frame validity duality: $F \models (\alpha, A) \iff F^{\mathtt{tr}} \models
\mathtt{tr}(\alpha, A)$. -/
theorem frameValid_iff_tr (F : Frame) (φ : SignedFormula) :
    FrameValid F φ ↔ FrameValid F.tr φ.tr := by
  constructor
  · intro h V
    have hV := (modelValid_iff_tr ⟨F, V.tr⟩ φ).mp (h V.tr)
    simpa [Model.tr] using hV
  · intro h V
    exact (modelValid_iff_tr ⟨F, V⟩ φ).mpr (h V.tr)

/-- A signed formula $\varphi = (\alpha, A)$ is valid on a class of frames $\mathcal{C}$ (written
$\mathcal{C} \models (\alpha, A)$) if $F \models (\alpha, A)$ for all $F \in \mathcal{C}$. -/
def ClassValid (C : Set Frame) (φ : SignedFormula) : Prop :=
  ∀ F ∈ C, FrameValid F φ

/-- Class validity of $(\alpha, A)$ is equivalent to class validity of $(+, A\mid^\alpha)$. -/
theorem classValid_iff_projUpper (C : Set Frame) (φ : SignedFormula) :
    ClassValid C φ ↔ ClassValid C (.pos, φ.2.projUpper φ.1) :=
  forall_congr' fun F ↦ imp_congr_right fun _ ↦ frameValid_iff_projUpper F φ

/-- Class validity of $(\alpha, A)$ is equivalent to class validity of $(-, A\mid_\alpha)$. -/
theorem classValid_iff_projLower (C : Set Frame) (φ : SignedFormula) :
    ClassValid C φ ↔ ClassValid C (.neg, φ.2.projLower φ.1) :=
  forall_congr' fun F ↦ imp_congr_right fun _ ↦ frameValid_iff_projLower F φ

/-- For every class of frames $\mathcal{C}$ and signed formula $(\alpha, A)$, the following are
equivalent: 1) $\mathcal{C} \models (\alpha, A)$; 2) $\mathcal{C} \models (+, A\mid^\alpha)$;
3) $\mathcal{C} \models (-, A\mid_\alpha)$. -/
theorem classValid_proj_tfae (C : Set Frame) (φ : SignedFormula) :
    [ClassValid C φ,
     ClassValid C (.pos, φ.2.projUpper φ.1),
     ClassValid C (.neg, φ.2.projLower φ.1)].TFAE := by
  tfae_have 1 ↔ 2 := classValid_iff_projUpper C φ
  tfae_have 1 ↔ 3 := classValid_iff_projLower C φ
  tfae_finish

/-- Class validity duality: $\mathcal{C} \models (\alpha, A) \iff \mathcal{C}^{\mathtt{tr}} \models
\mathtt{tr}(\alpha, A)$. -/
theorem classValid_iff_tr (C : Set Frame) (φ : SignedFormula) :
    ClassValid C φ ↔ ClassValid (trClass C) φ.tr := by
  constructor
  · intro h F hF
    rw [mem_trClass_iff] at hF
    simpa using (frameValid_iff_tr F.tr φ).mp (h F.tr hF)
  · intro h F hF
    refine (frameValid_iff_tr F φ).mpr (h F.tr ?_)
    simpa using hF

theorem modelValid_pos_imp_iff (M : Model) (A B : Formula) :
    ModelValid M (.pos, A.imp B) ↔ ∀ s : M.toFrame.World, Satisfies M s A → Satisfies M s B := by
  simp only [ModelValid, SatisfiesSigned, satisfies_imp_iff]
  exact ⟨fun h s hs ↦ h s s (M.toFrame.le_refl s) hs, fun h s t _ ht ↦ h t ht⟩

theorem modelValid_neg_coimp_iff (M : Model) (A B : Formula) :
    ModelValid M (.neg, B.coimp A) ↔ ∀ s : M.toFrame.World, Satisfies M s A → Satisfies M s B := by
  simp only [ModelValid, SatisfiesSigned, Satisfies]
  push Not
  constructor
  · intro h s hs
    by_contra hnsB
    exact h s s (M.toFrame.le_refl s) hnsB hs
  · intro h s t _ hntB htA
    exact hntB (h t htA)

theorem modelValid_neg_coimp_iff_pos_imp (M : Model) (A B : Formula) :
    ModelValid M (.neg, B.coimp A) ↔ ModelValid M (.pos, A.imp B) :=
  (modelValid_neg_coimp_iff M A B).trans (modelValid_pos_imp_iff M A B).symm

theorem classValid_neg_coimp_iff_pos_imp (C : Set Frame) (A B : Formula) :
    ClassValid C (.neg, B.coimp A) ↔ ClassValid C (.pos, A.imp B) :=
  forall_congr' fun F ↦ imp_congr_right fun _ ↦
    forall_congr' fun V ↦ modelValid_neg_coimp_iff_pos_imp ⟨F, V⟩ A B

/-- Validity of $(+, \square(p \rightharpoonup q) \rightharpoonup (\lozenge p \rightharpoonup
\blacklozenge q))$ on the class $\mathcal{C}_{\mathbf{f}}$ of forward confluent frames. -/
theorem classValid_C_f_pos_box_imp_dia_imp_bdia (p q : Atom) :
    ClassValid C_f
      (.pos, ((Formula.var p).imp (.var q)).box.imp
        (((Formula.var p).dia).imp ((Formula.var q).bdia))) := by
  intro F hF V
  rw [modelValid_pos_imp_iff]
  intro s hbox
  rw [satisfies_imp_iff]
  intro t hst hdia u htu
  rcases hdia with ⟨w, hwt, v, hrwv, hvp⟩
  rcases hF ⟨w, F.le_trans hwt htu, hrwv⟩ with ⟨z, hruz, hvz⟩
  have hzp : Satisfies ⟨F, V⟩ z (.var p) := hvp.mono hvz
  have hpq := hbox u (F.le_trans hst htu) z hruz
  rw [satisfies_imp_iff] at hpq
  exact ⟨z, hruz, hpq z (F.le_refl z) hzp⟩

/-- Validity of $(-, (\lozenge p \rightharpoonup \blacklozenge q) \leftharpoondown
\square(p \rightharpoonup q))$ on the class $\mathcal{C}_{\mathbf{f}}$ of forward confluent
frames. -/
theorem classValid_C_f_neg_dia_imp_bdia_coimp_box_imp (p q : Atom) :
    ClassValid C_f
      (.neg, (((Formula.var p).dia).imp ((Formula.var q).bdia)).coimp
        (((Formula.var p).imp (.var q)).box)) :=
  (classValid_neg_coimp_iff_pos_imp C_f _ _).mpr
    (classValid_C_f_pos_box_imp_dia_imp_bdia p q)

/-- Validity of $(+, (\square p \leftharpoondown \blacksquare q) \rightharpoonup
\lozenge(p \leftharpoondown q))$ on the class $\mathcal{C}_{\mathbf{d}}$ of downward confluent
frames. -/
theorem classValid_C_d_pos_box_coimp_bbox_imp_dia_coimp (p q : Atom) :
    ClassValid C_d
      (.pos, (((Formula.var p).box).coimp ((Formula.var q).bbox)).imp
        (((Formula.var p).coimp (.var q)).dia)) := by
  rw [← trClass_C_f]
  exact (classValid_iff_tr C_f
    (.neg, (((Formula.var p).dia).imp ((Formula.var q).bdia)).coimp
      (((Formula.var p).imp (.var q)).box))).mp
    (classValid_C_f_neg_dia_imp_bdia_coimp_box_imp p q)

/-- Validity of $(-, \lozenge(p \leftharpoondown q) \leftharpoondown
(\square p \leftharpoondown \blacksquare q))$ on the class $\mathcal{C}_{\mathbf{d}}$ of downward
confluent frames. -/
theorem classValid_C_d_neg_dia_coimp_coimp_box_coimp_bbox (p q : Atom) :
    ClassValid C_d
      (.neg, (((Formula.var p).coimp (.var q)).dia).coimp
        (((Formula.var p).box).coimp ((Formula.var q).bbox))) := by
  rw [← trClass_C_f]
  exact (classValid_iff_tr C_f
    (.pos, ((Formula.var p).imp (.var q)).box.imp
      (((Formula.var p).dia).imp ((Formula.var q).bdia)))).mp
    (classValid_C_f_pos_box_imp_dia_imp_bdia p q)

/-- The logic $\mathtt{Log}(\mathcal{C}) := \{(\alpha, A) \in \mathbf{SFo} :
\mathcal{C} \models (\alpha, A)\}$ determined by a class of frames $\mathcal{C}$. -/
def logicOfClass (C : Set Frame) : Set SignedFormula := {φ | ClassValid C φ}

@[simp] theorem mem_logicOfClass_iff {C : Set Frame} {φ : SignedFormula} :
    φ ∈ logicOfClass C ↔ ClassValid C φ := Iff.rfl

@[simp] theorem trSet_logicOfClass (C : Set Frame) :
    trSet (logicOfClass C) = logicOfClass (trClass C) := by
  ext φ
  rw [mem_trSet_iff, mem_logicOfClass_iff, mem_logicOfClass_iff, classValid_iff_tr,
    SignedFormula.tr_tr]

/-- If a class of frames $\mathcal{C}$ is dual ($\mathcal{C}^{\mathtt{tr}} = \mathcal{C}$), then
its logic $\mathtt{Log}(\mathcal{C})$ is a dual set of signed formulas. -/
theorem isDualSet_logicOfClass {C : Set Frame} (hC : IsDualClass C) :
    IsDualSet (logicOfClass C) := by
  unfold IsDualSet
  rw [trSet_logicOfClass, hC]

/-- The set $\mathbf{FIK}$ of all $\{\leftharpoondown, \blacklozenge, \blacksquare\}$-free formulas
valid in $\mathcal{C}_{\mathbf{f}}$ under the Fischer Servi semantics. -/
def FIK : Set Formula :=
  {A | A.IsHBCFree ∧ ∀ F ∈ C_f, ∀ V : Valuation F, ∀ s : F.World, SatisfiesFS ⟨F, V⟩ s A}

/-- The set $\mathbf{IK}$ of all $\{\leftharpoondown, \blacklozenge, \blacksquare\}$-free formulas
valid in $\mathcal{C}_{\mathbf{fb}}$ under the Fischer Servi semantics. -/
def IK : Set Formula :=
  {A | A.IsHBCFree ∧ ∀ F ∈ C_fb, ∀ V : Valuation F, ∀ s : F.World, SatisfiesFS ⟨F, V⟩ s A}

/-- The set $\mathbf{LIK}$ of all $\{\leftharpoondown, \blacklozenge, \blacksquare\}$-free formulas
valid in $\mathcal{C}_{\mathbf{fd}}$ under the Božić–Došen semantics. -/
def LIK : Set Formula :=
  {A | A.IsHBCFree ∧ ∀ F ∈ C_fd, ∀ V : Valuation F, ∀ s : F.World, SatisfiesBD ⟨F, V⟩ s A}

/-- The set $\mathbf{WK}$ of all $\{\leftharpoondown, \lozenge, \blacksquare\}$-free formulas valid
in $\mathcal{C}_{\mathbf{all}}$ under the Wijesekera semantics. -/
def WK : Set Formula :=
  {A | A.IsWFree ∧ ∀ F ∈ C_all, ∀ V : Valuation F, ∀ s : F.World, SatisfiesW ⟨F, V⟩ s A}

/-- $\mathbf{FIK}$ coincides with the intersection of the
$\{\leftharpoondown, \blacklozenge, \blacksquare\}$-free fragment and the positive part of
$\mathtt{Log}(\mathcal{C}_{\mathbf{f}})$. -/
theorem FIK_eq_inter_logicOfClass :
    FIK = {A | A.IsHBCFree} ∩ posPart (logicOfClass C_f) := by
  ext A
  simp only [FIK, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_posPart_iff, mem_logicOfClass_iff,
    ClassValid, FrameValid, ModelValid, SatisfiesSigned]
  exact and_congr_right fun hA ↦ forall_congr' fun F ↦ imp_congr_right fun hF ↦
    forall_congr' fun V ↦ forall_congr' fun s ↦
      satisfiesFS_iff_satisfies_of_mem_C_f ⟨F, V⟩ hF hA s

/-- $\mathbf{IK}$ coincides with the intersection of the
$\{\leftharpoondown, \blacklozenge, \blacksquare\}$-free fragment and the positive part of
$\mathtt{Log}(\mathcal{C}_{\mathbf{fb}})$. -/
theorem IK_eq_inter_logicOfClass :
    IK = {A | A.IsHBCFree} ∩ posPart (logicOfClass C_fb) := by
  ext A
  simp only [IK, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_posPart_iff, mem_logicOfClass_iff,
    ClassValid, FrameValid, ModelValid, SatisfiesSigned]
  exact and_congr_right fun hA ↦ forall_congr' fun F ↦ imp_congr_right fun hF ↦
    forall_congr' fun V ↦ forall_congr' fun s ↦
      satisfiesFS_iff_satisfies_of_mem_C_f ⟨F, V⟩ hF.1 hA s

/-- $\mathbf{LIK}$ coincides with the intersection of the
$\{\leftharpoondown, \blacklozenge, \blacksquare\}$-free fragment and the positive part of
$\mathtt{Log}(\mathcal{C}_{\mathbf{fd}})$. -/
theorem LIK_eq_inter_logicOfClass :
    LIK = {A | A.IsHBCFree} ∩ posPart (logicOfClass C_fd) := by
  ext A
  simp only [LIK, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_posPart_iff, mem_logicOfClass_iff,
    ClassValid, FrameValid, ModelValid, SatisfiesSigned]
  exact and_congr_right fun hA ↦ forall_congr' fun F ↦ imp_congr_right fun hF ↦
    forall_congr' fun V ↦ forall_congr' fun s ↦
      satisfiesBD_iff_satisfies_of_mem_C_fd ⟨F, V⟩ hF hA s

/-- $\mathbf{WK}$ coincides with the intersection of the
$\{\leftharpoondown, \lozenge, \blacksquare\}$-free fragment and the positive part of
$\mathtt{Log}(\mathcal{C}_{\mathbf{all}})$. -/
theorem WK_eq_inter_logicOfClass :
    WK = {A | A.IsWFree} ∩ posPart (logicOfClass C_all) := by
  ext A
  simp only [WK, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_posPart_iff, mem_logicOfClass_iff,
    ClassValid, FrameValid, ModelValid, SatisfiesSigned, SatisfiesW]

end Papers.arxiv_2606_07348
