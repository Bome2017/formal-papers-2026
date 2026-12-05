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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Syntax of Quantified Conditional Logics

Formalizes the formal languages $\mathcal{L}$, $\mathcal{L}_E$, and $\mathcal{L}_=$, standard
extensional and modal abbreviations, propositional tautology instances, free variables,
modal-free reductions $\phi^-$, exact-cardinality formulas $\exists_{=n} x\,\psi$, and
capture-avoiding simultaneous variable substitution under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_04073.LangSig`, `Papers.arxiv_2602_04073.VarDomSig`: signatures for
  $\mathcal{L}$, $\mathcal{L}_E$, and $\mathcal{L}_=$.
* `Papers.arxiv_2602_04073.Formula`: formulas of quantified conditional logic with countable
  variables $(x_i)_{i<\omega}$ and $n$-ary predicates $(P^n_i)_{i<\omega}$.
* `Papers.arxiv_2602_04073.Formula.top`, `bot`, `and`, `or`, `iff`, `ex`, `nec`, `pos`,
  `necST`, `posST`, `exEqAbbrev`, `nestedWould`, `existsEqCard`: standard logical and modal
  abbreviations.
* `Papers.arxiv_2602_04073.PForm`, `Papers.arxiv_2602_04073.Formula.IsTautologyInstance`:
  propositional schemas and substitution instances of classical tautologies.
* `Papers.arxiv_2602_04073.Formula.freeVars`, `Papers.arxiv_2602_04073.Formula.subst`,
  `Papers.arxiv_2602_04073.Formula.substSingle`: free variables and capture-avoiding
  variable substitution.
* `Papers.arxiv_2602_04073.Formula.IsWouldFree`,
  `Papers.arxiv_2602_04073.Formula.replaceWouldWithImp`: conditional-free formulas and the
  material-implication reduction $\phi^-$.

## Source correspondence

* `arXiv:2602.04073v1`, `main.tex` lines 289–305: languages
  $\mathcal{L}$, $\mathcal{L}_E$, and $\mathcal{L}_=$ and abbreviations.
* `arXiv:2602.04073v1`, `main.tex` lines 560–569 (Abbreviations): capture-avoiding
  substitution $\phi[y_1,\dots,y_n/x_1,\dots,x_n]$ and right-nested conditionals
  $\vec{\alpha} > \phi$.
* `arXiv:2602.04073v1`, `main.tex` line 581 (Footnote 14): Stalnaker–Thomason necessity
  abbreviation $\neg\phi > \phi$.
* `arXiv:2602.04073v1`, `main.tex` lines 823–825: descending-sequence formula $\mathsf{DS}$.
* `arXiv:2602.04073v1`, `main.tex` lines 1012–1016: $\phi^-$.
* `arXiv:2602.04073v1`, `main.tex` lines 1341–1345: exact-counting abbreviation
  $\exists_{=n} x\,\psi(x)$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_04073

/-- Signature selector for the three languages $\mathcal{L}$ (`base`), $\mathcal{L}_E$
(`withE`), and $\mathcal{L}_=$ (`withEq`) of quantified conditional logic. -/
inductive LangSig : Type
  /-- Base language $\mathcal{L}$ without designated existence or identity predicates. -/
  | base
  /-- Extended language $\mathcal{L}_E$ with a primitive unary existence predicate $E$. -/
  | withE
  /-- Extended language $\mathcal{L}_=$ with a primitive binary identity predicate $=$. -/
  | withEq
  deriving DecidableEq, Repr

/-- Instance witnessing inhabitedness of `LangSig`. -/
instance instInhabitedLangSig : Inhabited LangSig := ⟨.base⟩

/-- Selector for the two variable-domain signatures $\mathcal{L}_E$ and $\mathcal{L}_=$ that
possess a primitive or defined existence predicate $E(x)$. -/
inductive VarDomSig : Type
  /-- Language $\mathcal{L}_E$ with primitive existence predicate. -/
  | withE
  /-- Language $\mathcal{L}_=$ with identity-defined existence predicate. -/
  | withEq
  deriving DecidableEq, Repr

/-- Instance witnessing inhabitedness of `VarDomSig`. -/
instance instInhabitedVarDomSig : Inhabited VarDomSig := ⟨.withE⟩

/-- Underlying `LangSig` associated with a `VarDomSig` (exposed for type-level signature
indexing in `Formula v.toLangSig`). -/
@[expose]
def VarDomSig.toLangSig : VarDomSig → LangSig
  | .withE => .withE
  | .withEq => .withEq

@[simp]
theorem VarDomSig.toLangSig_withE : VarDomSig.withE.toLangSig = .withE := by rfl

@[simp]
theorem VarDomSig.toLangSig_withEq : VarDomSig.withEq.toLangSig = .withEq := by rfl

/-- Extra distinguished atomic formulas beyond $(P^n_i)_{i<\omega}$ in each signature:
none in $\mathcal{L}$, $E(x)$ in $\mathcal{L}_E$, and $x = y$ in $\mathcal{L}_=$. -/
inductive ExtraAtom : LangSig → Type
  /-- Primitive existence atom $E(x)$ in $\mathcal{L}_E$. -/
  | exAtom (x : ℕ) : ExtraAtom .withE
  /-- Primitive identity atom $x = y$ in $\mathcal{L}_=$. -/
  | eqAtom (x y : ℕ) : ExtraAtom .withEq
  deriving DecidableEq

/-- Formulas of quantified conditional logic over a countable supply of individual variables
`ℕ` and, for each arity `n : ℕ`, countably many `n`-ary predicates indexed by `i : ℕ`. -/
inductive Formula (s : LangSig) : Type
  /-- Atomic predicate formula $P^n_i(x_1, \dots, x_n)$. -/
  | pred (n : ℕ) (i : ℕ) (xs : Fin n → ℕ) : Formula s
  /-- Signature-specific distinguished atomic formula ($E(x)$ or $x = y$). -/
  | extra (a : ExtraAtom s) : Formula s
  /-- Negation $\neg\phi$. -/
  | neg (φ : Formula s) : Formula s
  /-- Material conditional $(\phi \supset \psi)$. -/
  | imp (φ ψ : Formula s) : Formula s
  /-- Counterfactual/subjunctive conditional $(\phi > \psi)$. -/
  | would (φ ψ : Formula s) : Formula s
  /-- Universal quantification $\forall x\,\phi$. -/
  | all (x : ℕ) (φ : Formula s) : Formula s

/-- Structural decision procedure for syntactic equality on `Formula s`. -/
def Formula.decEq {s : LangSig} : (φ ψ : Formula s) → Decidable (φ = ψ)
  | .pred n₁ i₁ xs₁, .pred n₂ i₂ xs₂ =>
      if hn : n₁ = n₂ then
        if hi : i₁ = i₂ then
          if hxs : ∀ k : Fin n₁, xs₁ k = xs₂ (hn ▸ k) then
            .isTrue (by
              subst hn hi
              apply congrArg (Formula.pred n₁ i₁)
              funext k
              exact hxs k)
          else
            .isFalse (by
              intro h
              subst hn
              injection h with _ _ h'
              exact hxs fun k ↦ congrFun h' k)
        else .isFalse (by intro h; injection h with _ hi' _; exact hi hi')
      else .isFalse (by intro h; injection h with hn' _ _; exact hn hn')
  | .extra a₁, .extra a₂ =>
      if ha : a₁ = a₂ then .isTrue (congrArg Formula.extra ha)
      else .isFalse (by intro h; injection h with ha'; exact ha ha')
  | .neg φ₁, .neg φ₂ =>
      match decEq φ₁ φ₂ with
      | .isTrue h => .isTrue (congrArg Formula.neg h)
      | .isFalse h => .isFalse (by intro h'; injection h' with h''; exact h h'')
  | .imp φ₁ ψ₁, .imp φ₂ ψ₂ =>
      match decEq φ₁ φ₂, decEq ψ₁ ψ₂ with
      | .isTrue h₁, .isTrue h₂ => .isTrue (by rw [h₁, h₂])
      | .isFalse h₁, _ => .isFalse (by intro h; injection h with h' _; exact h₁ h')
      | _, .isFalse h₂ => .isFalse (by intro h; injection h with _ h'; exact h₂ h')
  | .would φ₁ ψ₁, .would φ₂ ψ₂ =>
      match decEq φ₁ φ₂, decEq ψ₁ ψ₂ with
      | .isTrue h₁, .isTrue h₂ => .isTrue (by rw [h₁, h₂])
      | .isFalse h₁, _ => .isFalse (by intro h; injection h with h' _; exact h₁ h')
      | _, .isFalse h₂ => .isFalse (by intro h; injection h with _ h'; exact h₂ h')
  | .all x₁ φ₁, .all x₂ φ₂ =>
      if hx : x₁ = x₂ then
        match decEq φ₁ φ₂ with
        | .isTrue hφ => .isTrue (by rw [hx, hφ])
        | .isFalse hφ => .isFalse (by intro h; injection h with _ h'; exact hφ h')
      else .isFalse (by intro h; injection h with hx' _; exact hx hx')
  | .pred _ _ _, .extra _ | .pred _ _ _, .neg _ | .pred _ _ _, .imp _ _
  | .pred _ _ _, .would _ _ | .pred _ _ _, .all _ _
  | .extra _, .pred _ _ _ | .extra _, .neg _ | .extra _, .imp _ _
  | .extra _, .would _ _ | .extra _, .all _ _
  | .neg _, .pred _ _ _ | .neg _, .extra _ | .neg _, .imp _ _
  | .neg _, .would _ _ | .neg _, .all _ _
  | .imp _ _, .pred _ _ _ | .imp _ _, .extra _ | .imp _ _, .neg _
  | .imp _ _, .would _ _ | .imp _ _, .all _ _
  | .would _ _, .pred _ _ _ | .would _ _, .extra _ | .would _ _, .neg _
  | .would _ _, .imp _ _ | .would _ _, .all _ _
  | .all _ _, .pred _ _ _ | .all _ _, .extra _ | .all _ _, .neg _
  | .all _ _, .imp _ _ | .all _ _, .would _ _ =>
      .isFalse (by intro h; cases h)

/-- Decidable syntactic equality on `Formula s`. -/
instance instDecidableEqFormula {s : LangSig} : DecidableEq (Formula s) := Formula.decEq

/-- Nullary predicate atom $P^0_i()$. -/
def Formula.nullaryPred {s : LangSig} (i : ℕ) : Formula s :=
  .pred 0 i Fin.elim0

theorem Formula.nullaryPred_def {s : LangSig} (i : ℕ) :
    (nullaryPred i : Formula s) = .pred 0 i Fin.elim0 := by rfl

/-- Unary predicate atom $P^1_i(x)$. -/
def Formula.unaryPred {s : LangSig} (i x : ℕ) : Formula s :=
  .pred 1 i (fun _ ↦ x)

theorem Formula.unaryPred_def {s : LangSig} (i x : ℕ) :
    (unaryPred i x : Formula s) = .pred 1 i (fun _ ↦ x) := by rfl

/-- Binary predicate atom $P^2_i(x, y)$. -/
def Formula.binaryPred {s : LangSig} (i x y : ℕ) : Formula s :=
  .pred 2 i (Fin.cases x (fun _ ↦ y))

theorem Formula.binaryPred_def {s : LangSig} (i x y : ℕ) :
    (binaryPred i x y : Formula s) = .pred 2 i (Fin.cases x (fun _ ↦ y)) := by rfl

/-- Ternary predicate atom $P^3_i(x, y, z)$. -/
def Formula.ternaryPred {s : LangSig} (i x y z : ℕ) : Formula s :=
  .pred 3 i (Fin.cases x (Fin.cases y (fun _ ↦ z)))

theorem Formula.ternaryPred_def {s : LangSig} (i x y z : ℕ) :
    (ternaryPred i x y z : Formula s) =
      .pred 3 i (Fin.cases x (Fin.cases y (fun _ ↦ z))) := by rfl

/-- Designated unary predicate $F(x) \coloneqq P^1_0(x)$ used in the descending-sequence
formula $\mathsf{DS}$ and ordering model $\mathcal{K}$. -/
def Formula.predF {s : LangSig} (x : ℕ) : Formula s :=
  unaryPred 0 x

theorem Formula.predF_def {s : LangSig} (x : ℕ) :
    (predF x : Formula s) = unaryPred 0 x := by rfl

/-- Primitive existence predicate formula $E(x)$ in $\mathcal{L}_E$. -/
def Formula.exPred (x : ℕ) : Formula .withE :=
  .extra (.exAtom x)

theorem Formula.exPred_def (x : ℕ) : Formula.exPred x = .extra (.exAtom x) := by rfl

/-- Primitive identity formula $x = y$ in $\mathcal{L}_=$. -/
def Formula.eqPred (x y : ℕ) : Formula .withEq :=
  .extra (.eqAtom x y)

theorem Formula.eqPred_def (x y : ℕ) : Formula.eqPred x y = .extra (.eqAtom x y) := by rfl

/-- Verum abbreviation $\top \coloneqq (P^0_0 \supset P^0_0)$, closed and variable-free. -/
def Formula.top {s : LangSig} : Formula s :=
  .imp (nullaryPred 0) (nullaryPred 0)

theorem Formula.top_def {s : LangSig} :
    (Formula.top : Formula s) = .imp (nullaryPred 0) (nullaryPred 0) := by rfl

/-- Inhabitedness of `Formula s` via `Formula.top`. -/
instance instInhabitedFormula {s : LangSig} : Inhabited (Formula s) := ⟨.top⟩

/-- Falsum abbreviation $\bot \coloneqq \neg\top$. -/
def Formula.bot {s : LangSig} : Formula s :=
  .neg .top

theorem Formula.bot_def {s : LangSig} : (Formula.bot : Formula s) = .neg .top := by rfl

/-- Non-triviality of `Formula s`. -/
instance instNontrivialFormula {s : LangSig} : Nontrivial (Formula s) :=
  ⟨⟨.top, .bot, by rw [Formula.top_def, Formula.bot_def, Formula.top_def]; intro h; cases h⟩⟩

/-- Conjunction abbreviation $(\phi \wedge \psi) \coloneqq \neg(\phi \supset \neg\psi)$. -/
def Formula.and {s : LangSig} (φ ψ : Formula s) : Formula s :=
  .neg (.imp φ (.neg ψ))

theorem Formula.and_def {s : LangSig} (φ ψ : Formula s) :
    φ.and ψ = .neg (.imp φ (.neg ψ)) := by rfl

/-- Disjunction abbreviation $(\phi \vee \psi) \coloneqq (\neg\phi \supset \psi)$. -/
def Formula.or {s : LangSig} (φ ψ : Formula s) : Formula s :=
  .imp (.neg φ) ψ

theorem Formula.or_def {s : LangSig} (φ ψ : Formula s) :
    φ.or ψ = .imp (.neg φ) ψ := by rfl

/-- Biconditional abbreviation $(\phi \equiv \psi) \coloneqq (\phi \supset \psi) \wedge
(\psi \supset \phi)$. -/
def Formula.iff {s : LangSig} (φ ψ : Formula s) : Formula s :=
  (φ.imp ψ).and (ψ.imp φ)

theorem Formula.iff_def {s : LangSig} (φ ψ : Formula s) :
    φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := by rfl

/-- Existential quantifier abbreviation $\exists x\,\phi \coloneqq \neg\forall x\,\neg\phi$. -/
def Formula.ex {s : LangSig} (x : ℕ) (φ : Formula s) : Formula s :=
  .neg (.all x (.neg φ))

theorem Formula.ex_def {s : LangSig} (x : ℕ) (φ : Formula s) :
    Formula.ex x φ = .neg (.all x (.neg φ)) := by rfl

/-- Outer necessity abbreviation $\Box\phi \coloneqq (\neg\phi > \bot)$. -/
def Formula.nec {s : LangSig} (φ : Formula s) : Formula s :=
  .would (.neg φ) .bot

theorem Formula.nec_def {s : LangSig} (φ : Formula s) :
    φ.nec = .would (.neg φ) .bot := by rfl

/-- Outer possibility abbreviation $\Diamond\phi \coloneqq \neg(\phi > \bot)$. -/
def Formula.pos {s : LangSig} (φ : Formula s) : Formula s :=
  .neg (.would φ .bot)

theorem Formula.pos_def {s : LangSig} (φ : Formula s) :
    φ.pos = .neg (.would φ .bot) := by rfl

/-- Stalnaker–Thomason necessity abbreviation $\Box_{\mathrm{ST}}\phi \coloneqq (\neg\phi > \phi)$
used in the original axiomatization of $\mathsf{QST}$. -/
def Formula.necST {s : LangSig} (φ : Formula s) : Formula s :=
  .would (.neg φ) φ

theorem Formula.necST_def {s : LangSig} (φ : Formula s) :
    φ.necST = .would (.neg φ) φ := by rfl

/-- Stalnaker–Thomason possibility abbreviation $\Diamond_{\mathrm{ST}}\phi \coloneqq
\neg\Box_{\mathrm{ST}}\neg\phi$. -/
def Formula.posST {s : LangSig} (φ : Formula s) : Formula s :=
  .neg (necST (.neg φ))

theorem Formula.posST_def {s : LangSig} (φ : Formula s) :
    φ.posST = .neg (necST (.neg φ)) := by rfl

/-- Existence abbreviation $E(x) \coloneqq \exists y\,(x = y)$ in $\mathcal{L}_=$, choosing
the bound variable $y = x + 1 \neq x$. -/
def Formula.exEqAbbrev (x : ℕ) : Formula .withEq :=
  .ex (x + 1) (.eqPred x (x + 1))

theorem Formula.exEqAbbrev_def (x : ℕ) :
    Formula.exEqAbbrev x = .ex (x + 1) (.eqPred x (x + 1)) := by rfl

/-- Unified existence formula $E(x)$ across $\mathcal{L}_E$ (primitive `exPred x`) and
$\mathcal{L}_=$ (abbreviated `exEqAbbrev x`). -/
def VarDomSig.exForm : (v : VarDomSig) → ℕ → Formula v.toLangSig
  | .withE, x => .exPred x
  | .withEq, x => .exEqAbbrev x

@[simp]
theorem VarDomSig.exForm_withE (x : ℕ) : VarDomSig.withE.exForm x = .exPred x := by rfl

@[simp]
theorem VarDomSig.exForm_withEq (x : ℕ) : VarDomSig.withEq.exForm x = .exEqAbbrev x := by rfl

/-- Right-nested conditional $\vec{\alpha} > \phi \coloneqq
(\alpha_1 > (\alpha_2 > (\cdots > (\alpha_n > \phi)\cdots)))$, equal to $\phi$ when empty. -/
def Formula.nestedWould {s : LangSig} : List (Formula s) → Formula s → Formula s
  | [], φ => φ
  | α :: αs, φ => .would α (nestedWould αs φ)

@[simp]
theorem Formula.nestedWould_nil {s : LangSig} (φ : Formula s) :
    nestedWould [] φ = φ := by rfl

@[simp]
theorem Formula.nestedWould_cons {s : LangSig} (α : Formula s) (αs : List (Formula s))
    (φ : Formula s) : nestedWould (α :: αs) φ = .would α (nestedWould αs φ) := by rfl

@[simp]
theorem Formula.nestedWould_append {s : LangSig} (αs βs : List (Formula s)) (φ : Formula s) :
    nestedWould (αs ++ βs) φ = nestedWould αs (nestedWould βs φ) := by
  induction αs with
  | nil => simp
  | cons α αs ih => simp [ih]

/-- Right-associated conjunction of a list of formulas, defaulting to `top` on `[]`. -/
def Formula.conjList {s : LangSig} : List (Formula s) → Formula s
  | [] => .top
  | ψ :: ψs => ψ.and (conjList ψs)

@[simp]
theorem Formula.conjList_nil {s : LangSig} : (conjList [] : Formula s) = .top := by rfl

@[simp]
theorem Formula.conjList_cons {s : LangSig} (ψ : Formula s) (ψs : List (Formula s)) :
    conjList (ψ :: ψs) = ψ.and (conjList ψs) := by rfl

/-- Right-associated disjunction of a list of formulas, defaulting to `bot` on `[]`. -/
def Formula.disjList {s : LangSig} : List (Formula s) → Formula s
  | [] => .bot
  | ψ :: ψs => ψ.or (disjList ψs)

@[simp]
theorem Formula.disjList_nil {s : LangSig} : (disjList [] : Formula s) = .bot := by rfl

@[simp]
theorem Formula.disjList_cons {s : LangSig} (ψ : Formula s) (ψs : List (Formula s)) :
    disjList (ψ :: ψs) = ψ.or (disjList ψs) := by rfl

/-- Syntactic embedding of base $\mathcal{L}$-formulas into any signature `s`. -/
def Formula.embedBase {s : LangSig} : Formula .base → Formula s
  | .pred n i xs => .pred n i xs
  | .extra a => nomatch a
  | .neg φ => .neg (embedBase φ)
  | .imp φ ψ => .imp (embedBase φ) (embedBase ψ)
  | .would φ ψ => .would (embedBase φ) (embedBase ψ)
  | .all x φ => .all x (embedBase φ)

@[simp]
theorem Formula.embedBase_pred {s : LangSig} (n i : ℕ) (xs : Fin n → ℕ) :
    (Formula.pred n i xs).embedBase (s := s) = .pred n i xs := by rfl

@[simp]
theorem Formula.embedBase_neg {s : LangSig} (φ : Formula .base) :
    (Formula.neg φ).embedBase (s := s) = .neg φ.embedBase := by rfl

@[simp]
theorem Formula.embedBase_imp {s : LangSig} (φ ψ : Formula .base) :
    (Formula.imp φ ψ).embedBase (s := s) = .imp φ.embedBase ψ.embedBase := by rfl

@[simp]
theorem Formula.embedBase_would {s : LangSig} (φ ψ : Formula .base) :
    (Formula.would φ ψ).embedBase (s := s) = .would φ.embedBase ψ.embedBase := by rfl

@[simp]
theorem Formula.embedBase_all {s : LangSig} (x : ℕ) (φ : Formula .base) :
    (Formula.all x φ).embedBase (s := s) = .all x φ.embedBase := by rfl

@[simp]
theorem Formula.embedBase_id (φ : Formula .base) :
    φ.embedBase (s := .base) = φ := by
  induction φ with
  | pred _ _ _ => simp
  | extra a => nomatch a
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | would _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ _ ih => simp [ih]

/-- Translation of $\mathcal{L}_E$-formulas into $\mathcal{L}_=$ replacing primitive $E(x)$
with the abbreviation $\exists y\,(x = y)$. -/
def Formula.translateEToEq : Formula .withE → Formula .withEq
  | .pred n i xs => .pred n i xs
  | .extra (.exAtom x) => .exEqAbbrev x
  | .neg φ => .neg (translateEToEq φ)
  | .imp φ ψ => .imp (translateEToEq φ) (translateEToEq ψ)
  | .would φ ψ => .would (translateEToEq φ) (translateEToEq ψ)
  | .all x φ => .all x (translateEToEq φ)

@[simp]
theorem Formula.translateEToEq_pred (n i : ℕ) (xs : Fin n → ℕ) :
    (Formula.pred n i xs : Formula .withE).translateEToEq = .pred n i xs := by rfl

@[simp]
theorem Formula.translateEToEq_exPred (x : ℕ) :
    (Formula.exPred x).translateEToEq = .exEqAbbrev x := by rfl

@[simp]
theorem Formula.translateEToEq_neg (φ : Formula .withE) :
    (Formula.neg φ).translateEToEq = .neg φ.translateEToEq := by rfl

@[simp]
theorem Formula.translateEToEq_imp (φ ψ : Formula .withE) :
    (Formula.imp φ ψ).translateEToEq = .imp φ.translateEToEq ψ.translateEToEq := by rfl

@[simp]
theorem Formula.translateEToEq_would (φ ψ : Formula .withE) :
    (Formula.would φ ψ).translateEToEq = .would φ.translateEToEq ψ.translateEToEq := by rfl

@[simp]
theorem Formula.translateEToEq_all (x : ℕ) (φ : Formula .withE) :
    (Formula.all x φ).translateEToEq = .all x φ.translateEToEq := by rfl

/-! ### Propositional Schemas and Tautology Instances -/

/-- Propositional formula schemas built from propositional variables `ℕ`, negation, and
material implication, matching the extensional propositional fragment of `Formula s`. -/
inductive PForm : Type
  /-- Propositional schema variable. -/
  | var (k : ℕ) : PForm
  /-- Propositional negation schema. -/
  | neg (p : PForm) : PForm
  /-- Propositional material implication schema. -/
  | imp (p q : PForm) : PForm
  deriving DecidableEq, Repr

/-- Instance witnessing inhabitedness of `PForm`. -/
instance instInhabitedPForm : Inhabited PForm := ⟨.var 0⟩

/-- Propositional conjunction schema. -/
def PForm.and (p q : PForm) : PForm := .neg (.imp p (.neg q))

/-- Propositional disjunction schema. -/
def PForm.or (p q : PForm) : PForm := .imp (.neg p) q

/-- Propositional biconditional schema. -/
def PForm.iff (p q : PForm) : PForm := (p.imp q).and (q.imp p)

/-- Boolean truth-table evaluation of a propositional schema `PForm`. -/
def PForm.eval (v : ℕ → Bool) : PForm → Bool
  | .var k => v k
  | .neg p => !p.eval v
  | .imp p q => !p.eval v || q.eval v

@[simp]
theorem PForm.eval_var (v : ℕ → Bool) (k : ℕ) : (PForm.var k).eval v = v k := by rfl

@[simp]
theorem PForm.eval_neg (v : ℕ → Bool) (p : PForm) : (PForm.neg p).eval v = !p.eval v := by rfl

@[simp]
theorem PForm.eval_imp (v : ℕ → Bool) (p q : PForm) :
    (PForm.imp p q).eval v = (!p.eval v || q.eval v) := by rfl

/-- Classical propositional tautology predicate on `PForm`. -/
def PForm.IsTautology (p : PForm) : Prop :=
  ∀ v : ℕ → Bool, p.eval v = true

theorem PForm.isTautology_def (p : PForm) :
    p.IsTautology = ∀ v : ℕ → Bool, p.eval v = true := by rfl

@[simp]
theorem PForm.isTautology_iff {p : PForm} :
    p.IsTautology ↔ ∀ v : ℕ → Bool, p.eval v = true := by rfl

/-- Substitution of object-language formulas `σ : ℕ → Formula s` into a propositional schema. -/
def PForm.substFormula {s : LangSig} (σ : ℕ → Formula s) : PForm → Formula s
  | .var k => σ k
  | .neg p => .neg (p.substFormula σ)
  | .imp p q => .imp (p.substFormula σ) (q.substFormula σ)

@[simp]
theorem PForm.substFormula_var {s : LangSig} (σ : ℕ → Formula s) (k : ℕ) :
    (PForm.var k).substFormula σ = σ k := by rfl

@[simp]
theorem PForm.substFormula_neg {s : LangSig} (σ : ℕ → Formula s) (p : PForm) :
    (PForm.neg p).substFormula σ = .neg (p.substFormula σ) := by rfl

@[simp]
theorem PForm.substFormula_imp {s : LangSig} (σ : ℕ → Formula s) (p q : PForm) :
    (PForm.imp p q).substFormula σ = .imp (p.substFormula σ) (q.substFormula σ) := by rfl

@[simp]
theorem PForm.substFormula_and {s : LangSig} (σ : ℕ → Formula s) (p q : PForm) :
    (p.and q).substFormula σ = (p.substFormula σ).and (q.substFormula σ) := by rfl

@[simp]
theorem PForm.substFormula_or {s : LangSig} (σ : ℕ → Formula s) (p q : PForm) :
    (p.or q).substFormula σ = (p.substFormula σ).or (q.substFormula σ) := by rfl

@[simp]
theorem PForm.substFormula_iff {s : LangSig} (σ : ℕ → Formula s) (p q : PForm) :
    (p.iff q).substFormula σ = (p.substFormula σ).iff (q.substFormula σ) := by rfl

/-- Predicate asserting that `φ : Formula s` is a substitution instance of a classical
propositional tautology. -/
def Formula.IsTautologyInstance {s : LangSig} (φ : Formula s) : Prop :=
  ∃ (p : PForm) (σ : ℕ → Formula s), p.IsTautology ∧ p.substFormula σ = φ

theorem Formula.isTautologyInstance_def {s : LangSig} (φ : Formula s) :
    φ.IsTautologyInstance =
      ∃ (p : PForm) (σ : ℕ → Formula s), p.IsTautology ∧ p.substFormula σ = φ := by rfl

@[simp]
theorem Formula.isTautologyInstance_iff {s : LangSig} {φ : Formula s} :
    φ.IsTautologyInstance ↔
      ∃ (p : PForm) (σ : ℕ → Formula s), p.IsTautology ∧ p.substFormula σ = φ := by rfl

/-! ### Free Variables, Conditional-Free Reduction, and Capture-Avoiding Substitution -/

/-- Free variables of an `ExtraAtom`. -/
def ExtraAtom.freeVars : {s : LangSig} → ExtraAtom s → Finset ℕ
  | .withE, .exAtom x => {x}
  | .withEq, .eqAtom x y => {x, y}

@[simp]
theorem ExtraAtom.freeVars_exAtom (x : ℕ) : (ExtraAtom.exAtom x).freeVars = {x} := by rfl

@[simp]
theorem ExtraAtom.freeVars_eqAtom (x y : ℕ) : (ExtraAtom.eqAtom x y).freeVars = {x, y} := by rfl

/-- Finite set of free individual variables occurring in a formula `φ`. -/
def Formula.freeVars {s : LangSig} : Formula s → Finset ℕ
  | .pred _ _ xs => Finset.univ.image xs
  | .extra a => a.freeVars
  | .neg φ => φ.freeVars
  | .imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | .would φ ψ => φ.freeVars ∪ ψ.freeVars
  | .all x φ => φ.freeVars.erase x

@[simp]
theorem Formula.freeVars_pred {s : LangSig} (n i : ℕ) (xs : Fin n → ℕ) :
    (Formula.pred n i xs : Formula s).freeVars = Finset.univ.image xs := by rfl

@[simp]
theorem Formula.freeVars_extra {s : LangSig} (a : ExtraAtom s) :
    (Formula.extra a).freeVars = a.freeVars := by rfl

@[simp]
theorem Formula.freeVars_neg {s : LangSig} (φ : Formula s) :
    (Formula.neg φ).freeVars = φ.freeVars := by rfl

@[simp]
theorem Formula.freeVars_imp {s : LangSig} (φ ψ : Formula s) :
    (Formula.imp φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

@[simp]
theorem Formula.freeVars_would {s : LangSig} (φ ψ : Formula s) :
    (Formula.would φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

@[simp]
theorem Formula.freeVars_all {s : LangSig} (x : ℕ) (φ : Formula s) :
    (Formula.all x φ).freeVars = φ.freeVars.erase x := by rfl

@[simp]
theorem Formula.freeVars_nullaryPred {s : LangSig} (i : ℕ) :
    (Formula.nullaryPred i : Formula s).freeVars = ∅ := by
  simp [nullaryPred_def]

@[simp]
theorem Formula.freeVars_unaryPred {s : LangSig} (i x : ℕ) :
    (Formula.unaryPred i x : Formula s).freeVars = {x} := by
  ext y
  simp [unaryPred_def, eq_comm]

@[simp]
theorem Formula.freeVars_predF {s : LangSig} (x : ℕ) :
    (Formula.predF x : Formula s).freeVars = {x} := by
  simp [predF_def]

@[simp]
theorem Formula.freeVars_exPred (x : ℕ) : (Formula.exPred x).freeVars = {x} := by
  simp [exPred_def]

@[simp]
theorem Formula.freeVars_eqPred (x y : ℕ) : (Formula.eqPred x y).freeVars = {x, y} := by
  simp [eqPred_def]

@[simp]
theorem Formula.freeVars_top {s : LangSig} : (Formula.top : Formula s).freeVars = ∅ := by
  simp [top_def]

@[simp]
theorem Formula.freeVars_bot {s : LangSig} : (Formula.bot : Formula s).freeVars = ∅ := by
  simp [bot_def]

@[simp]
theorem Formula.freeVars_and {s : LangSig} (φ ψ : Formula s) :
    (φ.and ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  simp [and_def]

@[simp]
theorem Formula.freeVars_or {s : LangSig} (φ ψ : Formula s) :
    (φ.or ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  simp [or_def]

@[simp]
theorem Formula.freeVars_iff {s : LangSig} (φ ψ : Formula s) :
    (φ.iff ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  ext z
  simp [iff_def]

@[simp]
theorem Formula.freeVars_ex {s : LangSig} (x : ℕ) (φ : Formula s) :
    (Formula.ex x φ).freeVars = φ.freeVars.erase x := by
  simp [ex_def]

@[simp]
theorem Formula.freeVars_nec {s : LangSig} (φ : Formula s) :
    φ.nec.freeVars = φ.freeVars := by
  simp [nec_def]

@[simp]
theorem Formula.freeVars_pos {s : LangSig} (φ : Formula s) :
    φ.pos.freeVars = φ.freeVars := by
  simp [pos_def]

@[simp]
theorem Formula.freeVars_exEqAbbrev (x : ℕ) :
    (Formula.exEqAbbrev x).freeVars = {x} := by
  ext z
  simp [exEqAbbrev_def]
  omega

@[simp]
theorem VarDomSig.freeVars_exForm (v : VarDomSig) (x : ℕ) :
    (v.exForm x).freeVars = {x} := by
  cases v <;> dsimp [VarDomSig.toLangSig, VarDomSig.exForm] <;> simp

/-- Predicate asserting that `φ` contains no occurrences of the conditional operator `>`. -/
def Formula.IsWouldFree {s : LangSig} : Formula s → Prop
  | .pred _ _ _ => True
  | .extra _ => True
  | .neg φ => φ.IsWouldFree
  | .imp φ ψ => φ.IsWouldFree ∧ ψ.IsWouldFree
  | .would _ _ => False
  | .all _ φ => φ.IsWouldFree

@[simp]
theorem Formula.isWouldFree_pred {s : LangSig} (n i : ℕ) (xs : Fin n → ℕ) :
    (Formula.pred n i xs : Formula s).IsWouldFree := by trivial

@[simp]
theorem Formula.isWouldFree_extra {s : LangSig} (a : ExtraAtom s) :
    (Formula.extra a).IsWouldFree := by trivial

@[simp]
theorem Formula.isWouldFree_neg {s : LangSig} (φ : Formula s) :
    (Formula.neg φ).IsWouldFree ↔ φ.IsWouldFree := by rfl

@[simp]
theorem Formula.isWouldFree_imp {s : LangSig} (φ ψ : Formula s) :
    (Formula.imp φ ψ).IsWouldFree ↔ φ.IsWouldFree ∧ ψ.IsWouldFree := by rfl

@[simp]
theorem Formula.not_isWouldFree_would {s : LangSig} (φ ψ : Formula s) :
    ¬ (Formula.would φ ψ).IsWouldFree := by exact id

@[simp]
theorem Formula.isWouldFree_all {s : LangSig} (x : ℕ) (φ : Formula s) :
    (Formula.all x φ).IsWouldFree ↔ φ.IsWouldFree := by rfl

@[simp]
theorem Formula.isWouldFree_top {s : LangSig} : (Formula.top : Formula s).IsWouldFree := by
  simp [top_def, nullaryPred_def]

@[simp]
theorem Formula.isWouldFree_bot {s : LangSig} : (Formula.bot : Formula s).IsWouldFree := by
  simp [bot_def]

@[simp]
theorem Formula.isWouldFree_and {s : LangSig} {φ ψ : Formula s} :
    (φ.and ψ).IsWouldFree ↔ φ.IsWouldFree ∧ ψ.IsWouldFree := by
  simp [and_def]

@[simp]
theorem Formula.isWouldFree_or {s : LangSig} {φ ψ : Formula s} :
    (φ.or ψ).IsWouldFree ↔ φ.IsWouldFree ∧ ψ.IsWouldFree := by
  simp [or_def]

@[simp]
theorem Formula.isWouldFree_ex {s : LangSig} {x : ℕ} {φ : Formula s} :
    (Formula.ex x φ).IsWouldFree ↔ φ.IsWouldFree := by
  simp [ex_def]

/-- Material-implication reduction $\phi^-$ replacing every occurrence of `>` in `φ` with
`⊃`. -/
def Formula.replaceWouldWithImp {s : LangSig} : Formula s → Formula s
  | .pred n i xs => .pred n i xs
  | .extra a => .extra a
  | .neg φ => .neg φ.replaceWouldWithImp
  | .imp φ ψ => .imp φ.replaceWouldWithImp ψ.replaceWouldWithImp
  | .would φ ψ => .imp φ.replaceWouldWithImp ψ.replaceWouldWithImp
  | .all x φ => .all x φ.replaceWouldWithImp

@[simp]
theorem Formula.replaceWouldWithImp_pred {s : LangSig} (n i : ℕ) (xs : Fin n → ℕ) :
    (Formula.pred n i xs : Formula s).replaceWouldWithImp = .pred n i xs := by rfl

@[simp]
theorem Formula.replaceWouldWithImp_extra {s : LangSig} (a : ExtraAtom s) :
    (Formula.extra a).replaceWouldWithImp = .extra a := by rfl

@[simp]
theorem Formula.replaceWouldWithImp_neg {s : LangSig} (φ : Formula s) :
    (Formula.neg φ).replaceWouldWithImp = .neg φ.replaceWouldWithImp := by rfl

@[simp]
theorem Formula.replaceWouldWithImp_imp {s : LangSig} (φ ψ : Formula s) :
    (Formula.imp φ ψ).replaceWouldWithImp =
      .imp φ.replaceWouldWithImp ψ.replaceWouldWithImp := by rfl

@[simp]
theorem Formula.replaceWouldWithImp_would {s : LangSig} (φ ψ : Formula s) :
    (Formula.would φ ψ).replaceWouldWithImp =
      .imp φ.replaceWouldWithImp ψ.replaceWouldWithImp := by rfl

@[simp]
theorem Formula.replaceWouldWithImp_all {s : LangSig} (x : ℕ) (φ : Formula s) :
    (Formula.all x φ).replaceWouldWithImp = .all x φ.replaceWouldWithImp := by rfl

/-- For every formula `φ`, `φ.replaceWouldWithImp` is `>`-free. -/
theorem Formula.isWouldFree_replaceWouldWithImp {s : LangSig} (φ : Formula s) :
    φ.replaceWouldWithImp.IsWouldFree := by
  induction φ with
  | pred _ _ _ => simp
  | extra _ => simp
  | neg _ ih => simpa using ih
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | would _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ _ ih => simpa using ih

@[simp]
theorem Formula.freeVars_replaceWouldWithImp {s : LangSig} (φ : Formula s) :
    φ.replaceWouldWithImp.freeVars = φ.freeVars := by
  induction φ with
  | pred _ _ _ => simp
  | extra _ => simp
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | would _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ _ ih => simp [ih]

/-- Variable substitution on `ExtraAtom`. -/
def ExtraAtom.subst (σ : ℕ → ℕ) : {s : LangSig} → ExtraAtom s → ExtraAtom s
  | .withE, .exAtom x => .exAtom (σ x)
  | .withEq, .eqAtom x y => .eqAtom (σ x) (σ y)

@[simp]
theorem ExtraAtom.subst_exAtom (σ : ℕ → ℕ) (x : ℕ) :
    (ExtraAtom.exAtom x).subst σ = .exAtom (σ x) := by rfl

@[simp]
theorem ExtraAtom.subst_eqAtom (σ : ℕ → ℕ) (x y : ℕ) :
    (ExtraAtom.eqAtom x y).subst σ = .eqAtom (σ x) (σ y) := by rfl

/-- Fresh bound variable chosen when substituting `σ` under `∀ x φ`: keeps `x` if `x` is not
in `(φ.freeVars.erase x).image σ`, and otherwise chooses one past the maximum of that finite
set. -/
def Formula.freshBoundVar {s : LangSig} (σ : ℕ → ℕ) (x : ℕ) (φ : Formula s) : ℕ :=
  let avoid := (φ.freeVars.erase x).image σ
  if hx : x ∈ avoid then avoid.max' ⟨x, hx⟩ + 1 else x

theorem Formula.freshBoundVar_def {s : LangSig} (σ : ℕ → ℕ) (x : ℕ) (φ : Formula s) :
    freshBoundVar σ x φ =
      let avoid := (φ.freeVars.erase x).image σ
      if hx : x ∈ avoid then avoid.max' ⟨x, hx⟩ + 1 else x := by rfl

/-- The chosen bound variable `freshBoundVar σ x φ` never collides with `σ u` for any free
variable `u ≠ x` of `φ`. -/
theorem Formula.freshBoundVar_notMem_image {s : LangSig} (σ : ℕ → ℕ) (x : ℕ) (φ : Formula s) :
    freshBoundVar σ x φ ∉ (φ.freeVars.erase x).image σ := by
  dsimp [freshBoundVar]
  split_ifs with hx
  · intro hmem
    have hle := Finset.le_max' _ _ hmem
    omega
  · exact hx

/-- `freshBoundVar` returns the original bound variable `x` when `x` is already fresh. -/
theorem Formula.freshBoundVar_eq_self {s : LangSig} {σ : ℕ → ℕ} {x : ℕ} {φ : Formula s}
    (hx : x ∉ (φ.freeVars.erase x).image σ) :
    freshBoundVar σ x φ = x := by
  simp [freshBoundVar, hx]

/-- Capture-avoiding simultaneous variable substitution `φ.subst σ`, renaming bound variables
as needed to avoid capturing substituted free variables. -/
def Formula.subst {s : LangSig} (σ : ℕ → ℕ) : Formula s → Formula s
  | .pred n i xs => .pred n i (fun k ↦ σ (xs k))
  | .extra a => .extra (a.subst σ)
  | .neg φ => .neg (φ.subst σ)
  | .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)
  | .would φ ψ => .would (φ.subst σ) (ψ.subst σ)
  | .all x φ =>
      let x' := freshBoundVar σ x φ
      .all x' (φ.subst (Function.update σ x x'))

@[simp]
theorem Formula.subst_pred {s : LangSig} (σ : ℕ → ℕ) (n i : ℕ) (xs : Fin n → ℕ) :
    (Formula.pred n i xs : Formula s).subst σ = .pred n i (fun k ↦ σ (xs k)) := by rfl

@[simp]
theorem Formula.subst_extra {s : LangSig} (σ : ℕ → ℕ) (a : ExtraAtom s) :
    (Formula.extra a).subst σ = .extra (a.subst σ) := by rfl

@[simp]
theorem Formula.subst_neg {s : LangSig} (σ : ℕ → ℕ) (φ : Formula s) :
    (Formula.neg φ).subst σ = .neg (φ.subst σ) := by rfl

@[simp]
theorem Formula.subst_imp {s : LangSig} (σ : ℕ → ℕ) (φ ψ : Formula s) :
    (Formula.imp φ ψ).subst σ = .imp (φ.subst σ) (ψ.subst σ) := by rfl

@[simp]
theorem Formula.subst_would {s : LangSig} (σ : ℕ → ℕ) (φ ψ : Formula s) :
    (Formula.would φ ψ).subst σ = .would (φ.subst σ) (ψ.subst σ) := by rfl

theorem Formula.subst_all {s : LangSig} (σ : ℕ → ℕ) (x : ℕ) (φ : Formula s) :
    (Formula.all x φ).subst σ =
      .all (freshBoundVar σ x φ)
        (φ.subst (Function.update σ x (freshBoundVar σ x φ))) := by rfl

@[simp]
theorem Formula.subst_nullaryPred {s : LangSig} (σ : ℕ → ℕ) (i : ℕ) :
    (Formula.nullaryPred i : Formula s).subst σ = .nullaryPred i := by
  rw [nullaryPred_def, subst_pred]
  apply congrArg (Formula.pred 0 i)
  funext k
  exact Fin.elim0 k

@[simp]
theorem Formula.subst_unaryPred {s : LangSig} (σ : ℕ → ℕ) (i x : ℕ) :
    (Formula.unaryPred i x : Formula s).subst σ = .unaryPred i (σ x) := by rfl

@[simp]
theorem Formula.subst_predF {s : LangSig} (σ : ℕ → ℕ) (x : ℕ) :
    (Formula.predF x : Formula s).subst σ = .predF (σ x) := by rfl

@[simp]
theorem Formula.subst_exPred (σ : ℕ → ℕ) (x : ℕ) :
    (Formula.exPred x).subst σ = .exPred (σ x) := by rfl

@[simp]
theorem Formula.subst_eqPred (σ : ℕ → ℕ) (x y : ℕ) :
    (Formula.eqPred x y).subst σ = .eqPred (σ x) (σ y) := by rfl

@[simp]
theorem Formula.subst_top {s : LangSig} (σ : ℕ → ℕ) :
    (Formula.top : Formula s).subst σ = .top := by
  simp [top_def]

@[simp]
theorem Formula.subst_bot {s : LangSig} (σ : ℕ → ℕ) :
    (Formula.bot : Formula s).subst σ = .bot := by
  simp [bot_def]

@[simp]
theorem Formula.subst_and {s : LangSig} (σ : ℕ → ℕ) (φ ψ : Formula s) :
    (φ.and ψ).subst σ = (φ.subst σ).and (ψ.subst σ) := by rfl

@[simp]
theorem Formula.subst_or {s : LangSig} (σ : ℕ → ℕ) (φ ψ : Formula s) :
    (φ.or ψ).subst σ = (φ.subst σ).or (ψ.subst σ) := by rfl

@[simp]
theorem Formula.subst_iff {s : LangSig} (σ : ℕ → ℕ) (φ ψ : Formula s) :
    (φ.iff ψ).subst σ = (φ.subst σ).iff (ψ.subst σ) := by rfl

@[simp]
theorem Formula.subst_nec {s : LangSig} (σ : ℕ → ℕ) (φ : Formula s) :
    φ.nec.subst σ = (φ.subst σ).nec := by
  simp [nec_def]

@[simp]
theorem Formula.subst_pos {s : LangSig} (σ : ℕ → ℕ) (φ : Formula s) :
    φ.pos.subst σ = (φ.subst σ).pos := by
  simp [pos_def]

@[simp]
theorem Formula.subst_necST {s : LangSig} (σ : ℕ → ℕ) (φ : Formula s) :
    φ.necST.subst σ = (φ.subst σ).necST := by rfl

@[simp]
theorem Formula.subst_posST {s : LangSig} (σ : ℕ → ℕ) (φ : Formula s) :
    φ.posST.subst σ = (φ.subst σ).posST := by rfl

/-- Simultaneous substitution depends only on the values of `σ` on `φ.freeVars`. -/
theorem Formula.subst_congr {s : LangSig} {σ₁ σ₂ : ℕ → ℕ} {φ : Formula s}
    (h : ∀ u ∈ φ.freeVars, σ₁ u = σ₂ u) : φ.subst σ₁ = φ.subst σ₂ := by
  induction φ generalizing σ₁ σ₂ with
  | pred n i xs =>
      rw [subst_pred, subst_pred]
      apply congrArg (Formula.pred n i)
      funext k
      exact h (xs k) (Finset.mem_image_of_mem xs (Finset.mem_univ k))
  | extra a =>
      cases a with
      | exAtom x => simp [h x (by simp)]
      | eqAtom x y => simp [h x (by simp), h y (by simp)]
  | neg φ ih =>
      exact congrArg Formula.neg (ih h)
  | imp φ ψ ih₁ ih₂ =>
      exact congrArg₂ Formula.imp
        (ih₁ fun u hu ↦ h u (Finset.mem_union_left _ hu))
        (ih₂ fun u hu ↦ h u (Finset.mem_union_right _ hu))
  | would φ ψ ih₁ ih₂ =>
      exact congrArg₂ Formula.would
        (ih₁ fun u hu ↦ h u (Finset.mem_union_left _ hu))
        (ih₂ fun u hu ↦ h u (Finset.mem_union_right _ hu))
  | all x φ ih =>
      have himg : (φ.freeVars.erase x).image σ₁ = (φ.freeVars.erase x).image σ₂ := by
        apply Finset.image_congr
        intro u hu
        exact h u hu
      have hx' : freshBoundVar σ₁ x φ = freshBoundVar σ₂ x φ := by
        simp only [freshBoundVar_def, himg]
      rw [subst_all, subst_all, hx']
      apply congrArg (Formula.all (freshBoundVar σ₂ x φ))
      apply ih
      intro u hu
      by_cases hux : u = x
      · subst hux; simp
      · simp [Function.update_of_ne hux, h u (Finset.mem_erase.mpr ⟨hux, hu⟩)]

@[simp]
theorem Formula.subst_id {s : LangSig} (φ : Formula s) : φ.subst id = φ := by
  induction φ with
  | pred _ _ _ => simp
  | extra a => cases a <;> simp
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | would _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all x φ ih =>
      have hx : freshBoundVar id x φ = x :=
        freshBoundVar_eq_self (by simp)
      have hupd : Function.update (id : ℕ → ℕ) x x = id := by
        funext u; by_cases hux : u = x <;> simp [hux]
      rw [subst_all, hx, hupd, ih]

@[simp]
theorem Formula.freeVars_subst {s : LangSig} (σ : ℕ → ℕ) (φ : Formula s) :
    (φ.subst σ).freeVars = φ.freeVars.image σ := by
  induction φ generalizing σ with
  | pred n i xs =>
      ext y
      simp [Finset.mem_image]
  | extra a =>
      cases a <;> simp
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂, Finset.image_union]
  | would _ _ ih₁ ih₂ => simp [ih₁, ih₂, Finset.image_union]
  | all x φ ih =>
      rw [subst_all, freeVars_all, freeVars_all, ih]
      set x' := freshBoundVar σ x φ
      have hx' : x' ∉ (φ.freeVars.erase x).image σ := freshBoundVar_notMem_image σ x φ
      ext y
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hy_ne, u, hu, rfl⟩
        have hux : u ≠ x := by
          rintro rfl
          exact hy_ne (by simp)
        exact ⟨u, ⟨hux, hu⟩, by simp [Function.update_of_ne hux]⟩
      · rintro ⟨u, ⟨hux, hu⟩, rfl⟩
        refine ⟨?_, u, hu, by simp [Function.update_of_ne hux]⟩
        intro heq
        exact hx' (heq ▸ Finset.mem_image_of_mem σ (Finset.mem_erase.mpr ⟨hux, hu⟩))

@[simp]
theorem Formula.isWouldFree_subst {s : LangSig} (σ : ℕ → ℕ) (φ : Formula s) :
    (φ.subst σ).IsWouldFree ↔ φ.IsWouldFree := by
  induction φ generalizing σ with
  | pred _ _ _ => simp
  | extra _ => simp
  | neg _ ih => simpa using ih σ
  | imp _ _ ih₁ ih₂ => simp [ih₁ σ, ih₂ σ]
  | would _ _ => simp
  | all x φ ih => rw [subst_all, isWouldFree_all, isWouldFree_all]; exact ih _

/-- Capture-avoiding single-variable substitution $\phi[y/x]$. -/
def Formula.substSingle {s : LangSig} (φ : Formula s) (x y : ℕ) : Formula s :=
  φ.subst (Function.update id x y)

theorem Formula.substSingle_def {s : LangSig} (φ : Formula s) (x y : ℕ) :
    φ.substSingle x y = φ.subst (Function.update id x y) := by rfl

@[simp]
theorem Formula.substSingle_self {s : LangSig} (φ : Formula s) (x : ℕ) :
    φ.substSingle x x = φ := by
  have hupd : Function.update (id : ℕ → ℕ) x x = id := by
    funext u; by_cases hux : u = x <;> simp [hux]
  rw [substSingle_def, hupd, subst_id]

/-- If `x` is not free in `φ`, substituting `y` for `x` leaves `φ` syntactically unchanged. -/
theorem Formula.substSingle_of_notMem_freeVars {s : LangSig} {φ : Formula s} {x y : ℕ}
    (hx : x ∉ φ.freeVars) : φ.substSingle x y = φ := by
  rw [substSingle_def]
  refine (Formula.subst_congr (σ₂ := id) ?_).trans φ.subst_id
  intro u hu
  have hux : u ≠ x := fun h ↦ hx (h ▸ hu)
  simp [Function.update_of_ne hux]

/-! ### Exact-Counting Formula $\exists_{=n} x\,\psi(x)$ and Formula $\mathsf{DS}$ -/

/-- Exact-cardinality formula $\exists_{=n} x\,\psi(x)$ in $\mathcal{L}_=$ for `n : ℕ`
(`n > 0` in the paper): uses `n` fresh variables `baseVar + i` (`i < n`) and a fresh universal
variable `baseVar + n` chosen strictly above all free variables of `ψ` and `x`. -/
def Formula.existsEqCard (n : ℕ) (x : ℕ) (ψ : Formula .withEq) : Formula .withEq :=
  let base := (insert x ψ.freeVars).max' ⟨x, Finset.mem_insert_self x _⟩ + 1
  let vars : List ℕ := (List.range n).map (fun i ↦ base + i)
  let yAll : ℕ := base + n
  let posConj := Formula.conjList (vars.map (fun v ↦ ψ.substSingle x v))
  let coverDisj := Formula.disjList (vars.map (fun v ↦ Formula.eqPred yAll v))
  let coverAll := Formula.all yAll (.imp (ψ.substSingle x yAll) coverDisj)
  let distinctPairs : List (Formula .withEq) :=
    (List.range n).flatMap fun i ↦
      (List.range n).filterMap fun j ↦
        if i = j then none else some (.neg (.eqPred (base + i) (base + j)))
  let body := posConj.and (coverAll.and (Formula.conjList distinctPairs))
  vars.foldr Formula.ex body

theorem Formula.existsEqCard_def (n : ℕ) (x : ℕ) (ψ : Formula .withEq) :
    Formula.existsEqCard n x ψ =
      let base := (insert x ψ.freeVars).max' ⟨x, Finset.mem_insert_self x _⟩ + 1
      let vars : List ℕ := (List.range n).map (fun i ↦ base + i)
      let yAll : ℕ := base + n
      let posConj := Formula.conjList (vars.map (fun v ↦ ψ.substSingle x v))
      let coverDisj := Formula.disjList (vars.map (fun v ↦ Formula.eqPred yAll v))
      let coverAll := Formula.all yAll (.imp (ψ.substSingle x yAll) coverDisj)
      let distinctPairs : List (Formula .withEq) :=
        (List.range n).flatMap fun i ↦
          (List.range n).filterMap fun j ↦
            if i = j then none else some (.neg (.eqPred (base + i) (base + j)))
      let body := posConj.and (coverAll.and (Formula.conjList distinctPairs))
      vars.foldr Formula.ex body := by rfl

/-- The descending-sequence sentence
$\mathsf{DS} \coloneqq \exists x_0\,\top \wedge \forall x_0\,\Diamond F(x_0) \wedge
\forall x_0\,\exists x_1\,((F(x_0) \vee F(x_1)) > \neg F(x_0))$ in signature `s`. -/
def dsFormula {s : LangSig} : Formula s :=
  (Formula.ex 0 .top).and
    ((Formula.all 0 (Formula.predF 0).pos).and
      (Formula.all 0 (Formula.ex 1 (.would ((Formula.predF 0).or (.predF 1)) (.neg (.predF 0))))))

theorem dsFormula_def {s : LangSig} :
    (dsFormula : Formula s) =
      (Formula.ex 0 .top).and
        ((Formula.all 0 (Formula.predF 0).pos).and
          (Formula.all 0
            (Formula.ex 1
              (.would ((Formula.predF 0).or (.predF 1)) (.neg (.predF 0)))))) := by rfl

@[simp]
theorem freeVars_dsFormula {s : LangSig} : (dsFormula : Formula s).freeVars = ∅ := by
  ext z
  simp [dsFormula_def]
  omega

@[simp]
theorem embedBase_dsFormula {s : LangSig} :
    (dsFormula : Formula .base).embedBase (s := s) = dsFormula := by
  simp [dsFormula_def, Formula.ex_def, Formula.and_def, Formula.or_def, Formula.pos_def,
    Formula.bot_def, Formula.top_def, Formula.nullaryPred_def, Formula.predF_def,
    Formula.unaryPred_def]

@[simp]
theorem translateEToEq_dsFormula :
    (dsFormula : Formula .withE).translateEToEq = dsFormula := by
  simp [dsFormula_def, Formula.ex_def, Formula.and_def, Formula.or_def, Formula.pos_def,
    Formula.bot_def, Formula.top_def, Formula.nullaryPred_def, Formula.predF_def,
    Formula.unaryPred_def]

end Papers.arxiv_2602_04073
