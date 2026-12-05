module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Oltean, Bogdan Macovei, Ioana
   Leuştean, "Formalizing a Many-Sorted Hybrid Polyadic Modal Logic in Lean", arXiv:2606.27041,
   https://arxiv.org/abs/2606.27041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Tauto

/-!
# Syntax, Contexts, and Hilbert Proof System of $\mathcal{H}_{\mathbf{\Sigma}}(@, \forall)$

This module formalizes the intrinsically sorted syntax, contexts, context substitution, and
Hilbert-style deduction system of the many-sorted hybrid polyadic modal logic
$\mathcal{H}_{\mathbf{\Sigma}}(@, \forall)$ from Sections 2 and 3 (and Appendix Table 2) of
*Formalizing a Many-Sorted Hybrid Polyadic Modal Logic in Lean* (`arXiv:2606.27041`).

## Main definitions

- `Signature` and `Symbols`: many-sorted signatures with constant nominals and sorted symbol sets.
- `FormL` and `Form`: intrinsically sorted formula lists ("the list trick") and formulas.
- `FormL.NomOccurs`, `FormL.OccursFree`, `FormL.FreeFor`, `FormL.substVar`: syntactic occurrence,
  freeness, substitutability, and capture-checked variable substitution.
- `Context`, `Context.subst`, `Context.Iso`, `Context.AllElseNotFree`: constructive pointers into
  polyadic argument lists and context substitution.
- `AxiomSet`, `Proof`, `LocalDerives`: axiomatic extensions, the complete Hilbert-style proof
  system of Table 2, and local syntactic consequence $\Gamma \vdash^s_\Lambda \varphi$.

## Main results

- `Context.substNotIso`: preservation of non-isomorphic context occurrences under substitution.
- `localDerives_iff_bigAnd`: equivalence of `LocalDerives` with finite conjunction implication.
- Derived propositional, modal (`Proof.boxMono`, `Proof.applMono`, `Proof.applOrDistrib`), and
  hybrid (`Proof.atApplPush`) rules in $\mathcal{H}_{\mathbf{\Sigma}}(@, \forall) + \Lambda$.
-/

public section

namespace Papers.arxiv_2606_27041

universe u

/-- A many-sorted signature with constant nominals $\mathbf{\Sigma} = (S, \Sigma, N)$, where
`S` is the type of sorts, `Op dom range` is the type of polyadic modal operators with argument
sorts `dom` and output sort `range`, and `ctNom s` is the type of constant nominals of sort `s`. -/
structure Signature where
  /-- The type of sorts $S$. -/
  S : Type u
  /-- Polyadic modal operators indexed by argument sort list and result sort. -/
  Op : List S → S → Type u
  /-- Constant nominals $N_s$ indexed by sort. -/
  ctNom : S → Type u

/-- A complete symbol specification extending a `Signature` with $S$-sorted families of
propositional variables $PROP_s$, non-constant nominals $NOM_s$, and state variables $SVAR_s$. -/
structure Symbols where
  /-- The underlying many-sorted signature with constant nominals. -/
  sig : Signature.{u}
  /-- Propositional variables $PROP_s$ of sort $s$. -/
  prop : sig.S → Type u
  /-- Non-constant nominals $NOM_s$ of sort $s$. -/
  nom : sig.S → Type u
  /-- State variables $SVAR_s$ of sort $s$. -/
  svar : sig.S → Type u

/-- A nominal of sort `s`, either a non-constant nominal ($NOM_s$) or a constant nominal
($N_s$). -/
inductive Nominal (symbs : Symbols.{u}) (s : symbs.sig.S) : Type u
  /-- A non-constant nominal in $NOM_s$. -/
  | nom : symbs.nom s → Nominal symbs s
  /-- A constant nominal in $N_s$. -/
  | ctNom : symbs.sig.ctNom s → Nominal symbs s

/-- Computable decidable equality on `Nominal` when non-constant and constant nominals have
decidable equality. -/
instance instDecidableEqNominal (symbs : Symbols.{u}) (s : symbs.sig.S)
    [DecidableEq (symbs.nom s)] [DecidableEq (symbs.sig.ctNom s)] :
    DecidableEq (Nominal symbs s)
  | .nom a, .nom b =>
      if h : a = b then isTrue (congrArg Nominal.nom h)
      else isFalse (fun h' ↦ h (Nominal.nom.inj h'))
  | .nom _, .ctNom _ => isFalse (fun h ↦ nomatch h)
  | .ctNom _, .nom _ => isFalse (fun h ↦ nomatch h)
  | .ctNom a, .ctNom b =>
      if h : a = b then isTrue (congrArg Nominal.ctNom h)
      else isFalse (fun h' ↦ h (Nominal.ctNom.inj h'))

/-- Intrinsically sorted formulas and non-empty formula lists ("the list trick", Section 3.1).
Singleton sort indices `[s]` represent well-formed formulas of sort `s`, while multi-element
indices represent heterogeneous argument tuples for polyadic modal operators. -/
inductive FormL (symbs : Symbols.{u}) : List symbs.sig.S → Type u
  /-- A propositional variable $p \in PROP_s$. -/
  | prop {s : symbs.sig.S} : symbs.prop s → FormL symbs [s]
  /-- A (constant or non-constant) nominal $j \in NOM_s \cup N_s$. -/
  | nom {s : symbs.sig.S} : Nominal symbs s → FormL symbs [s]
  /-- A state variable $y \in SVAR_s$. -/
  | svar {s : symbs.sig.S} : symbs.svar s → FormL symbs [s]
  /-- Boolean negation $\neg \varphi$. -/
  | neg {s : symbs.sig.S} : FormL symbs [s] → FormL symbs [s]
  /-- Boolean disjunction $\varphi \lor \psi$. -/
  | or {s : symbs.sig.S} : FormL symbs [s] → FormL symbs [s] → FormL symbs [s]
  /-- Polyadic modal operator application $\sigma(\varphi_1, \dots, \varphi_n)$. -/
  | appl {dom : List symbs.sig.S} {range : symbs.sig.S} :
      symbs.sig.Op dom range → FormL symbs dom → FormL symbs [range]
  /-- Hybrid satisfaction operator $@_k^s \varphi_t$. -/
  | atNom {s t : symbs.sig.S} : Nominal symbs t → FormL symbs [t] → FormL symbs [s]
  /-- Universal state-variable binder $\forall x \varphi_s$. -/
  | bind {s t : symbs.sig.S} : symbs.svar t → FormL symbs [s] → FormL symbs [s]
  /-- Heterogeneous formula list constructor for non-singleton argument lists. -/
  | cons {s₁ s₂ : symbs.sig.S} {tl : List symbs.sig.S} :
      FormL symbs [s₁] → FormL symbs (s₂ :: tl) → FormL symbs (s₁ :: s₂ :: tl)

/-- Well-formed formulas of sort `s` are singleton-indexed `FormL` terms. -/
abbrev Form (symbs : Symbols.{u}) (s : symbs.sig.S) : Type u :=
  FormL symbs [s]

/-- No formula list is indexed by the empty list of sorts, matching $\Sigma_{w, s}$ with
$w \in S^+$. -/
theorem formL_nil_isEmpty (symbs : Symbols.{u}) : IsEmpty (FormL symbs []) :=
  ⟨fun φ ↦ nomatch φ⟩

/-- Every `FormL` term is indexed by a non-empty list of sorts. -/
theorem FormL.sorts_ne_nil {symbs : Symbols.{u}} {ss : List symbs.sig.S}
    (φ : FormL symbs ss) : ss ≠ [] := by
  cases φ <;> simp

namespace FormL

variable {symbs : Symbols.{u}}

/-- Pointwise negation of every formula in a formula list. -/
@[expose] def negAll : ∀ {ss : List symbs.sig.S}, FormL symbs ss → FormL symbs ss
  | _, .cons φ ψs => .cons (.neg φ) (negAll ψs)
  | [_], φ => .neg φ

/-- On a single formula, `negAll` is simply negation. -/
@[simp] theorem negAll_singleton {s : symbs.sig.S} (φ : Form symbs s) :
    negAll φ = .neg φ := by
  cases φ <;> rfl

/-- On a cons list, `negAll` negates the head and recurses on the tail. -/
@[simp] theorem negAll_cons {s₁ s₂ : symbs.sig.S} {tl : List symbs.sig.S}
    (φ : Form symbs s₁) (ψs : FormL symbs (s₂ :: tl)) :
    negAll (.cons φ ψs) = .cons (.neg φ) (negAll ψs) :=
  rfl

/-- Material implication $\varphi \to \psi := \neg \varphi \lor \psi$. -/
@[expose] def imp {s : symbs.sig.S} (φ ψ : Form symbs s) : Form symbs s :=
  .or (.neg φ) ψ

/-- Conjunction $\varphi \land \psi := \neg(\neg \varphi \lor \neg \psi)$. -/
@[expose] def and {s : symbs.sig.S} (φ ψ : Form symbs s) : Form symbs s :=
  .neg (.or (.neg φ) (.neg ψ))

/-- Biconditional $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
@[expose] def iff {s : symbs.sig.S} (φ ψ : Form symbs s) : Form symbs s :=
  and (imp φ ψ) (imp ψ φ)

/-- Existential state-variable binder $\exists x \varphi := \neg \forall x (\neg \varphi)$. -/
@[expose] def ex {s t : symbs.sig.S} (x : symbs.svar t) (φ : Form symbs s) :
    Form symbs s :=
  .neg (.bind x (.neg φ))

/-- Dual polyadic box operator $\sigma^\Box(\varphi_1, \dots, \varphi_n) :=
\neg \sigma(\neg \varphi_1, \dots, \neg \varphi_n)$. -/
@[expose] def box {dom : List symbs.sig.S} {range : symbs.sig.S}
    (σ : symbs.sig.Op dom range) (arg : FormL symbs dom) : Form symbs range :=
  .neg (.appl σ (negAll arg))

/-- Iterated implication $\psi_1 \to (\psi_2 \to \dots \to (\psi_n \to \varphi)\dots)$. -/
@[expose] def iterImp {s : symbs.sig.S} : List (Form symbs s) → Form symbs s → Form symbs s
  | [], φ => φ
  | ψ :: tl, φ => imp ψ (iterImp tl φ)

/-- Iterated implication on the empty premise list is the conclusion itself. -/
@[simp] theorem iterImp_nil {s : symbs.sig.S} (φ : Form symbs s) :
    iterImp [] φ = φ :=
  rfl

/-- Iterated implication on a nonempty premise list peels off the head implication. -/
@[simp] theorem iterImp_cons {s : symbs.sig.S} (ψ : Form symbs s) (tl : List (Form symbs s))
    (φ : Form symbs s) :
    iterImp (ψ :: tl) φ = imp ψ (iterImp tl φ) :=
  rfl

/-- Right-associated conjunction of a non-empty list of formulas. -/
@[expose] def bigAnd {s : symbs.sig.S} : (l : List (Form symbs s)) → l ≠ [] → Form symbs s
  | [φ], _ => φ
  | φ :: ψ :: tl, _ => and φ (bigAnd (ψ :: tl) (List.cons_ne_nil _ _))

/-- Evaluating the top-level propositional skeleton of a formula under an assignment `v` to
non-Boolean subformulas. -/
@[expose] def propEval {s : symbs.sig.S} (v : Form symbs s → Prop) : Form symbs s → Prop
  | .prop p => v (.prop p)
  | .nom j => v (.nom j)
  | .svar x => v (.svar x)
  | .neg φ => ¬ propEval v φ
  | .or φ ψ => propEval v φ ∨ propEval v ψ
  | .appl σ arg => v (.appl σ arg)
  | .atNom k φ => v (.atNom k φ)
  | .bind x φ => v (.bind x φ)

/-- Evaluation of `propEval` on a propositional variable. -/
@[simp] theorem propEval_prop {s : symbs.sig.S} (v : Form symbs s → Prop) (p : symbs.prop s) :
    propEval v (.prop p) = v (.prop p) := by
  simp [propEval]

/-- Evaluation of `propEval` on a nominal atom. -/
@[simp] theorem propEval_nom {s : symbs.sig.S} (v : Form symbs s → Prop) (j : Nominal symbs s) :
    propEval v (.nom j) = v (.nom j) := by
  simp [propEval]

/-- Evaluation of `propEval` on a state variable. -/
@[simp] theorem propEval_svar {s : symbs.sig.S} (v : Form symbs s → Prop) (x : symbs.svar s) :
    propEval v (.svar x) = v (.svar x) := by
  simp [propEval]

/-- Evaluation of `propEval` on a modal application. -/
@[simp] theorem propEval_appl {dom : List symbs.sig.S} {s : symbs.sig.S}
    (v : Form symbs s → Prop) (σ : symbs.sig.Op dom s) (arg : FormL symbs dom) :
    propEval v (.appl σ arg) = v (.appl σ arg) := by
  simp [propEval]

/-- Evaluation of `propEval` on a satisfaction formula. -/
@[simp] theorem propEval_atNom {s t : symbs.sig.S} (v : Form symbs s → Prop)
    (k : Nominal symbs t) (φ : Form symbs t) :
    propEval v (.atNom (s := s) k φ) = v (.atNom (s := s) k φ) := by
  simp [propEval]

/-- Evaluation of `propEval` on a binder formula. -/
@[simp] theorem propEval_bind {s t : symbs.sig.S} (v : Form symbs s → Prop)
    (x : symbs.svar t) (φ : Form symbs s) :
    propEval v (.bind x φ) = v (.bind x φ) := by
  simp [propEval]

/-- Evaluation of `propEval` on negation. -/
@[simp] theorem propEval_neg {s : symbs.sig.S} (v : Form symbs s → Prop) (φ : Form symbs s) :
    propEval v (.neg φ) = ¬ propEval v φ := by
  simp [propEval]

/-- Evaluation of `propEval` on disjunction. -/
@[simp] theorem propEval_or {s : symbs.sig.S} (v : Form symbs s → Prop)
    (φ ψ : Form symbs s) :
    propEval v (.or φ ψ) = (propEval v φ ∨ propEval v ψ) := by
  simp [propEval]

/-- Evaluation of `propEval` on implication. -/
@[simp] theorem propEval_imp {s : symbs.sig.S} (v : Form symbs s → Prop)
    (φ ψ : Form symbs s) :
    propEval v (imp φ ψ) ↔ (propEval v φ → propEval v ψ) := by
  simp only [imp, propEval_or, propEval_neg]
  tauto

/-- Evaluation of `propEval` on conjunction. -/
@[simp] theorem propEval_and {s : symbs.sig.S} (v : Form symbs s → Prop)
    (φ ψ : Form symbs s) :
    propEval v (and φ ψ) ↔ (propEval v φ ∧ propEval v ψ) := by
  simp only [and, propEval_neg, propEval_or]
  tauto

/-- Evaluation of `propEval` on biconditional. -/
@[simp] theorem propEval_iff {s : symbs.sig.S} (v : Form symbs s → Prop)
    (φ ψ : Form symbs s) :
    propEval v (iff φ ψ) ↔ (propEval v φ ↔ propEval v ψ) := by
  simp only [iff, propEval_and, propEval_imp]
  tauto

/-- Evaluation of `propEval` on iterated implication. -/
theorem propEval_iterImp_iff {s : symbs.sig.S} (v : Form symbs s → Prop)
    (l : List (Form symbs s)) (φ : Form symbs s) :
    propEval v (iterImp l φ) ↔ ((∀ ψ ∈ l, propEval v ψ) → propEval v φ) := by
  induction l with
  | nil => simp [iterImp]
  | cons hd tl ih =>
    simp only [iterImp, propEval_imp, ih, List.mem_cons, forall_eq_or_imp]
    tauto

/-- Evaluation of `propEval` on a non-empty finite conjunction. -/
theorem propEval_bigAnd_iff {s : symbs.sig.S} (v : Form symbs s → Prop)
    (l : List (Form symbs s)) (hl : l ≠ []) :
    propEval v (bigAnd l hl) ↔ ∀ ψ ∈ l, propEval v ψ := by
  match l with
  | [] => exact absurd rfl hl
  | [φ] => simp [bigAnd]
  | φ :: ψ :: tl =>
    have ih := propEval_bigAnd_iff v (ψ :: tl) (List.cons_ne_nil _ _)
    simp only [bigAnd, propEval_and, ih, List.mem_cons, forall_eq_or_imp]

/-- A formula is a classical propositional tautology if its Boolean skeleton evaluates to `True`
under every assignment to its non-Boolean subformulas. -/
@[expose] def IsPropTautology {s : symbs.sig.S} (φ : Form symbs s) : Prop :=
  ∀ v : Form symbs s → Prop, propEval v φ

/-- Whether the non-constant nominal `k : symbs.nom t` occurs anywhere in a formula list. -/
@[expose] def NomOccurs {t : symbs.sig.S} (k : symbs.nom t) :
    ∀ {ss : List symbs.sig.S}, FormL symbs ss → Prop
  | _, .prop _ => False
  | _, .nom (s := s) j => (⟨s, j⟩ : Sigma (Nominal symbs)) = ⟨t, .nom k⟩
  | _, .svar _ => False
  | _, .neg φ => NomOccurs k φ
  | _, .or φ ψ => NomOccurs k φ ∨ NomOccurs k ψ
  | _, .appl _ arg => NomOccurs k arg
  | _, .atNom (t := u) j φ =>
      (⟨u, j⟩ : Sigma (Nominal symbs)) = ⟨t, .nom k⟩ ∨ NomOccurs k φ
  | _, .bind _ φ => NomOccurs k φ
  | _, .cons φ ψs => NomOccurs k φ ∨ NomOccurs k ψs

/-- A non-constant nominal does not occur in a propositional variable. -/
@[simp] theorem nomOccurs_prop {t s : symbs.sig.S} (k : symbs.nom t) (p : symbs.prop s) :
    ¬ NomOccurs k (.prop p) :=
  id

/-- A non-constant nominal does not occur in a state variable. -/
@[simp] theorem nomOccurs_svar {t s : symbs.sig.S} (k : symbs.nom t) (x : symbs.svar s) :
    ¬ NomOccurs k (.svar x) :=
  id

/-- Nominal occurrence in a nominal atom. -/
theorem nomOccurs_nom_iff {t s : symbs.sig.S} (k : symbs.nom t) (j : Nominal symbs s) :
    NomOccurs k (.nom j) ↔ (⟨s, j⟩ : Sigma (Nominal symbs)) = ⟨t, .nom k⟩ :=
  Iff.rfl

/-- Nominal occurrence is preserved under negation. -/
@[simp] theorem nomOccurs_neg_iff {t s : symbs.sig.S} (k : symbs.nom t) (φ : Form symbs s) :
    NomOccurs k (.neg φ) ↔ NomOccurs k φ :=
  Iff.rfl

/-- Nominal occurrence in a disjunction. -/
theorem nomOccurs_or_iff {t s : symbs.sig.S} (k : symbs.nom t) (φ ψ : Form symbs s) :
    NomOccurs k (.or φ ψ) ↔ NomOccurs k φ ∨ NomOccurs k ψ :=
  Iff.rfl

/-- Nominal occurrence in a modal application. -/
@[simp] theorem nomOccurs_appl_iff {t range : symbs.sig.S} {dom : List symbs.sig.S}
    (k : symbs.nom t) (σ : symbs.sig.Op dom range) (arg : FormL symbs dom) :
    NomOccurs k (.appl σ arg) ↔ NomOccurs k arg :=
  Iff.rfl

/-- Nominal occurrence in a satisfaction formula. -/
theorem nomOccurs_atNom_iff {t s u : symbs.sig.S} (k : symbs.nom t)
    (j : Nominal symbs u) (φ : Form symbs u) :
    NomOccurs k (.atNom (s := s) j φ) ↔
      (⟨u, j⟩ : Sigma (Nominal symbs)) = ⟨t, .nom k⟩ ∨ NomOccurs k φ :=
  Iff.rfl

/-- Nominal occurrence is preserved under state-variable binding. -/
@[simp] theorem nomOccurs_bind_iff {t s u : symbs.sig.S} (k : symbs.nom t)
    (x : symbs.svar u) (φ : Form symbs s) :
    NomOccurs k (.bind x φ) ↔ NomOccurs k φ :=
  Iff.rfl

/-- Nominal occurrence in a cons formula list. -/
theorem nomOccurs_cons_iff {t s₁ s₂ : symbs.sig.S} {tl : List symbs.sig.S}
    (k : symbs.nom t) (φ : Form symbs s₁) (ψs : FormL symbs (s₂ :: tl)) :
    NomOccurs k (.cons φ ψs) ↔ NomOccurs k φ ∨ NomOccurs k ψs :=
  Iff.rfl

/-- Computable decidability of `NomOccurs` when sorts and nominals have decidable equality. -/
instance instDecidableNomOccurs (symbs : Symbols.{u}) [DecidableEq symbs.sig.S]
    [∀ s, DecidableEq (symbs.nom s)] [∀ s, DecidableEq (symbs.sig.ctNom s)]
    {t : symbs.sig.S} (k : symbs.nom t) :
    ∀ {ss : List symbs.sig.S} (φ : FormL symbs ss), Decidable (NomOccurs k φ)
  | _, .prop _ => isFalse id
  | _, .nom (s := s) j =>
      inferInstanceAs (Decidable ((⟨s, j⟩ : Sigma (Nominal symbs)) = ⟨t, .nom k⟩))
  | _, .svar _ => isFalse id
  | _, .neg φ => instDecidableNomOccurs symbs k φ
  | _, .or φ ψ =>
      let _ := instDecidableNomOccurs symbs k φ
      let _ := instDecidableNomOccurs symbs k ψ
      inferInstanceAs (Decidable (NomOccurs k φ ∨ NomOccurs k ψ))
  | _, .appl _ arg => instDecidableNomOccurs symbs k arg
  | _, .atNom (t := u) j φ =>
      let _ := instDecidableNomOccurs symbs k φ
      inferInstanceAs
        (Decidable ((⟨u, j⟩ : Sigma (Nominal symbs)) = ⟨t, .nom k⟩ ∨ NomOccurs k φ))
  | _, .bind _ φ => instDecidableNomOccurs symbs k φ
  | _, .cons φ ψs =>
      let _ := instDecidableNomOccurs symbs k φ
      let _ := instDecidableNomOccurs symbs k ψs
      inferInstanceAs (Decidable (NomOccurs k φ ∨ NomOccurs k ψs))

/-- Whether the state variable `x : symbs.svar t` occurs free in a formula list. -/
@[expose] def OccursFree {t : symbs.sig.S} (x : symbs.svar t) :
    ∀ {ss : List symbs.sig.S}, FormL symbs ss → Prop
  | _, .prop _ => False
  | _, .nom _ => False
  | _, .svar (s := s) z => (⟨s, z⟩ : Sigma symbs.svar) = ⟨t, x⟩
  | _, .neg φ => OccursFree x φ
  | _, .or φ ψ => OccursFree x φ ∨ OccursFree x ψ
  | _, .appl _ arg => OccursFree x arg
  | _, .atNom _ φ => OccursFree x φ
  | _, .bind (t := u) z φ => (⟨u, z⟩ : Sigma symbs.svar) ≠ ⟨t, x⟩ ∧ OccursFree x φ
  | _, .cons φ ψs => OccursFree x φ ∨ OccursFree x ψs

/-- A state variable does not occur free in a propositional variable. -/
@[simp] theorem occursFree_prop {t s : symbs.sig.S} (x : symbs.svar t) (p : symbs.prop s) :
    ¬ OccursFree x (.prop p) :=
  id

/-- A state variable does not occur free in a nominal. -/
@[simp] theorem occursFree_nom {t s : symbs.sig.S} (x : symbs.svar t) (j : Nominal symbs s) :
    ¬ OccursFree x (.nom j) :=
  id

/-- Free occurrence in a state-variable atom. -/
theorem occursFree_svar_iff {t s : symbs.sig.S} (x : symbs.svar t) (z : symbs.svar s) :
    OccursFree x (.svar z) ↔ (⟨s, z⟩ : Sigma symbs.svar) = ⟨t, x⟩ :=
  Iff.rfl

/-- Free occurrence is preserved under negation. -/
@[simp] theorem occursFree_neg_iff {t s : symbs.sig.S} (x : symbs.svar t) (φ : Form symbs s) :
    OccursFree x (.neg φ) ↔ OccursFree x φ :=
  Iff.rfl

/-- Free occurrence in a disjunction. -/
theorem occursFree_or_iff {t s : symbs.sig.S} (x : symbs.svar t) (φ ψ : Form symbs s) :
    OccursFree x (.or φ ψ) ↔ OccursFree x φ ∨ OccursFree x ψ :=
  Iff.rfl

/-- Free occurrence in a modal application. -/
@[simp] theorem occursFree_appl_iff {t range : symbs.sig.S} {dom : List symbs.sig.S}
    (x : symbs.svar t) (σ : symbs.sig.Op dom range) (arg : FormL symbs dom) :
    OccursFree x (.appl σ arg) ↔ OccursFree x arg :=
  Iff.rfl

/-- Free occurrence under a satisfaction operator. -/
@[simp] theorem occursFree_atNom_iff {t s u : symbs.sig.S} (x : symbs.svar t)
    (j : Nominal symbs u) (φ : Form symbs u) :
    OccursFree x (.atNom (s := s) j φ) ↔ OccursFree x φ :=
  Iff.rfl

/-- Free occurrence under a universal state-variable binder. -/
theorem occursFree_bind_iff {t s u : symbs.sig.S} (x : symbs.svar t)
    (z : symbs.svar u) (φ : Form symbs s) :
    OccursFree x (.bind z φ) ↔ (⟨u, z⟩ : Sigma symbs.svar) ≠ ⟨t, x⟩ ∧ OccursFree x φ :=
  Iff.rfl

/-- Free occurrence in a cons formula list. -/
theorem occursFree_cons_iff {t s₁ s₂ : symbs.sig.S} {tl : List symbs.sig.S}
    (x : symbs.svar t) (φ : Form symbs s₁) (ψs : FormL symbs (s₂ :: tl)) :
    OccursFree x (.cons φ ψs) ↔ OccursFree x φ ∨ OccursFree x ψs :=
  Iff.rfl

/-- Free occurrence is invariant under `negAll`. -/
@[simp] theorem occursFree_negAll_iff {t : symbs.sig.S} (x : symbs.svar t)
    {ss : List symbs.sig.S} (φ : FormL symbs ss) :
    OccursFree x (negAll φ) ↔ OccursFree x φ := by
  induction φ with
  | cons φ ψs _ ih =>
    simp only [negAll_cons, occursFree_cons_iff, occursFree_neg_iff, ih]
  | _ =>
    simp only [negAll_singleton, occursFree_neg_iff]

/-- Computable decidability of `OccursFree` when sorts and state variables have decidable
equality. -/
instance instDecidableOccursFree (symbs : Symbols.{u}) [DecidableEq symbs.sig.S]
    [∀ s, DecidableEq (symbs.svar s)] {t : symbs.sig.S} (x : symbs.svar t) :
    ∀ {ss : List symbs.sig.S} (φ : FormL symbs ss), Decidable (OccursFree x φ)
  | _, .prop _ => isFalse id
  | _, .nom _ => isFalse id
  | _, .svar (s := s) z =>
      inferInstanceAs (Decidable ((⟨s, z⟩ : Sigma symbs.svar) = ⟨t, x⟩))
  | _, .neg φ => instDecidableOccursFree symbs x φ
  | _, .or φ ψ =>
      let _ := instDecidableOccursFree symbs x φ
      let _ := instDecidableOccursFree symbs x ψ
      inferInstanceAs (Decidable (OccursFree x φ ∨ OccursFree x ψ))
  | _, .appl _ arg => instDecidableOccursFree symbs x arg
  | _, .atNom _ φ => instDecidableOccursFree symbs x φ
  | _, .bind (t := u) z φ =>
      let _ := instDecidableOccursFree symbs x φ
      inferInstanceAs (Decidable ((⟨u, z⟩ : Sigma symbs.svar) ≠ ⟨t, x⟩ ∧ OccursFree x φ))
  | _, .cons φ ψs =>
      let _ := instDecidableOccursFree symbs x φ
      let _ := instDecidableOccursFree symbs x ψs
      inferInstanceAs (Decidable (OccursFree x φ ∨ OccursFree x ψs))

/-- Whether state variable `y` is substitutable (free for) `x` in a formula list, meaning no free
occurrence of `x` lies within the scope of a binder $\forall y$. -/
@[expose] def FreeFor {t : symbs.sig.S} (y x : symbs.svar t) :
    ∀ {ss : List symbs.sig.S}, FormL symbs ss → Prop
  | _, .prop _ => True
  | _, .nom _ => True
  | _, .svar _ => True
  | _, .neg φ => FreeFor y x φ
  | _, .or φ ψ => FreeFor y x φ ∧ FreeFor y x ψ
  | _, .appl _ arg => FreeFor y x arg
  | _, .atNom _ φ => FreeFor y x φ
  | _, .bind (t := u) z φ =>
      ((⟨u, z⟩ : Sigma symbs.svar) ≠ ⟨t, x⟩ → OccursFree x φ →
        (⟨u, z⟩ : Sigma symbs.svar) ≠ ⟨t, y⟩) ∧
      ((⟨u, z⟩ : Sigma symbs.svar) ≠ ⟨t, x⟩ → FreeFor y x φ)
  | _, .cons φ ψs => FreeFor y x φ ∧ FreeFor y x ψs

/-- Substitutability in a propositional variable always holds. -/
@[simp] theorem freeFor_prop {t s : symbs.sig.S} (y x : symbs.svar t) (p : symbs.prop s) :
    FreeFor y x (.prop p) :=
  trivial

/-- Substitutability in a nominal always holds. -/
@[simp] theorem freeFor_nom {t s : symbs.sig.S} (y x : symbs.svar t) (j : Nominal symbs s) :
    FreeFor y x (.nom j) :=
  trivial

/-- Substitutability in a state-variable atom always holds. -/
@[simp] theorem freeFor_svar {t s : symbs.sig.S} (y x : symbs.svar t) (z : symbs.svar s) :
    FreeFor y x (.svar z) :=
  trivial

/-- Substitutability is preserved under negation. -/
@[simp] theorem freeFor_neg_iff {t s : symbs.sig.S} (y x : symbs.svar t) (φ : Form symbs s) :
    FreeFor y x (.neg φ) ↔ FreeFor y x φ :=
  Iff.rfl

/-- Substitutability in a disjunction. -/
theorem freeFor_or_iff {t s : symbs.sig.S} (y x : symbs.svar t) (φ ψ : Form symbs s) :
    FreeFor y x (.or φ ψ) ↔ FreeFor y x φ ∧ FreeFor y x ψ :=
  Iff.rfl

/-- Substitutability in a modal application. -/
@[simp] theorem freeFor_appl_iff {t range : symbs.sig.S} {dom : List symbs.sig.S}
    (y x : symbs.svar t) (σ : symbs.sig.Op dom range) (arg : FormL symbs dom) :
    FreeFor y x (.appl σ arg) ↔ FreeFor y x arg :=
  Iff.rfl

/-- Substitutability under a satisfaction operator. -/
@[simp] theorem freeFor_atNom_iff {t s u : symbs.sig.S} (y x : symbs.svar t)
    (j : Nominal symbs u) (φ : Form symbs u) :
    FreeFor y x (.atNom (s := s) j φ) ↔ FreeFor y x φ :=
  Iff.rfl

/-- Substitutability under a universal binder. -/
theorem freeFor_bind_iff {t s u : symbs.sig.S} (y x : symbs.svar t)
    (z : symbs.svar u) (φ : Form symbs s) :
    FreeFor y x (.bind z φ) ↔
      ((⟨u, z⟩ : Sigma symbs.svar) ≠ ⟨t, x⟩ → OccursFree x φ →
        (⟨u, z⟩ : Sigma symbs.svar) ≠ ⟨t, y⟩) ∧
      ((⟨u, z⟩ : Sigma symbs.svar) ≠ ⟨t, x⟩ → FreeFor y x φ) :=
  Iff.rfl

/-- Substitutability in a cons formula list. -/
theorem freeFor_cons_iff {t s₁ s₂ : symbs.sig.S} {tl : List symbs.sig.S}
    (y x : symbs.svar t) (φ : Form symbs s₁) (ψs : FormL symbs (s₂ :: tl)) :
    FreeFor y x (.cons φ ψs) ↔ FreeFor y x φ ∧ FreeFor y x ψs :=
  Iff.rfl

/-- Computable decidability of `FreeFor` when sorts and state variables have decidable equality,
matching Section 3.1. -/
instance instDecidableFreeFor (symbs : Symbols.{u}) [DecidableEq symbs.sig.S]
    [∀ s, DecidableEq (symbs.svar s)] {t : symbs.sig.S} (y x : symbs.svar t) :
    ∀ {ss : List symbs.sig.S} (φ : FormL symbs ss), Decidable (FreeFor y x φ)
  | _, .prop _ => isTrue trivial
  | _, .nom _ => isTrue trivial
  | _, .svar _ => isTrue trivial
  | _, .neg φ => instDecidableFreeFor symbs y x φ
  | _, .or φ ψ =>
      let _ := instDecidableFreeFor symbs y x φ
      let _ := instDecidableFreeFor symbs y x ψ
      inferInstanceAs (Decidable (FreeFor y x φ ∧ FreeFor y x ψ))
  | _, .appl _ arg => instDecidableFreeFor symbs y x arg
  | _, .atNom _ φ => instDecidableFreeFor symbs y x φ
  | _, .bind (t := u) z φ =>
      let _ := instDecidableOccursFree symbs x φ
      let _ := instDecidableFreeFor symbs y x φ
      inferInstanceAs
        (Decidable
          (((⟨u, z⟩ : Sigma symbs.svar) ≠ ⟨t, x⟩ → OccursFree x φ →
              (⟨u, z⟩ : Sigma symbs.svar) ≠ ⟨t, y⟩) ∧
            ((⟨u, z⟩ : Sigma symbs.svar) ≠ ⟨t, x⟩ → FreeFor y x φ)))
  | _, .cons φ ψs =>
      let _ := instDecidableFreeFor symbs y x φ
      let _ := instDecidableFreeFor symbs y x ψs
      inferInstanceAs (Decidable (FreeFor y x φ ∧ FreeFor y x ψs))

/-- Substitution $\varphi[y / x]$ replacing all free occurrences of state variable `x` by `y` of
the same sort `t`. -/
@[expose] noncomputable def substVar {t : symbs.sig.S} (y x : symbs.svar t) :
    ∀ {ss : List symbs.sig.S}, FormL symbs ss → FormL symbs ss
  | _, .prop p => .prop p
  | _, .nom j => .nom j
  | _, .svar (s := s) z => by
      classical
      exact if h : s = t then
        if h ▸ z = x then .svar (h.symm ▸ y) else .svar z
      else .svar z
  | _, .neg φ => .neg (substVar y x φ)
  | _, .or φ ψ => .or (substVar y x φ) (substVar y x ψ)
  | _, .appl σ arg => .appl σ (substVar y x arg)
  | _, .atNom k φ => .atNom k (substVar y x φ)
  | _, .bind (t := u) z φ => by
      classical
      exact if (⟨u, z⟩ : Sigma symbs.svar) = ⟨t, x⟩ then .bind z φ
      else .bind z (substVar y x φ)
  | _, .cons φ ψs => .cons (substVar y x φ) (substVar y x ψs)

/-- Substituting into a propositional variable leaves it unchanged. -/
@[simp] theorem substVar_prop {t s : symbs.sig.S} (y x : symbs.svar t) (p : symbs.prop s) :
    substVar y x (.prop p) = .prop p :=
  rfl

/-- Substituting into a nominal leaves it unchanged. -/
@[simp] theorem substVar_nom {t s : symbs.sig.S} (y x : symbs.svar t) (j : Nominal symbs s) :
    substVar y x (.nom j) = .nom j :=
  rfl

/-- Substituting `y` for `x` at the variable `x` itself yields `y`. -/
@[simp] theorem substVar_svar_self {t : symbs.sig.S} (y x : symbs.svar t) :
    substVar y x (.svar x) = .svar y := by
  simp [substVar]

/-- Substituting `y` for `x` at a distinct state variable `z` leaves `z` unchanged. -/
theorem substVar_svar_ne {t s : symbs.sig.S} (y x : symbs.svar t) (z : symbs.svar s)
    (hne : (⟨s, z⟩ : Sigma symbs.svar) ≠ ⟨t, x⟩) :
    substVar y x (.svar z) = .svar z := by
  classical
  simp only [substVar]
  split_ifs with h₁ h₂
  · subst h₁
    exact absurd (congrArg (Sigma.mk s) h₂) hne
  · rfl
  · rfl

/-- Substitution distributes over negation. -/
@[simp] theorem substVar_neg {t s : symbs.sig.S} (y x : symbs.svar t) (φ : Form symbs s) :
    substVar y x (.neg φ) = .neg (substVar y x φ) :=
  rfl

/-- Substitution distributes over disjunction. -/
@[simp] theorem substVar_or {t s : symbs.sig.S} (y x : symbs.svar t) (φ ψ : Form symbs s) :
    substVar y x (.or φ ψ) = .or (substVar y x φ) (substVar y x ψ) :=
  rfl

/-- Substitution distributes over modal application. -/
@[simp] theorem substVar_appl {t range : symbs.sig.S} {dom : List symbs.sig.S}
    (y x : symbs.svar t) (σ : symbs.sig.Op dom range) (arg : FormL symbs dom) :
    substVar y x (.appl σ arg) = .appl σ (substVar y x arg) :=
  rfl

/-- Substitution distributes over `@`. -/
@[simp] theorem substVar_atNom {t s u : symbs.sig.S} (y x : symbs.svar t)
    (k : Nominal symbs u) (φ : Form symbs u) :
    substVar y x (.atNom (s := s) k φ) = .atNom k (substVar y x φ) :=
  rfl

/-- Substitution stops at a binder binding the same variable. -/
@[simp] theorem substVar_bind_self {t s : symbs.sig.S} (y x : symbs.svar t) (φ : Form symbs s) :
    substVar y x (.bind x φ) = .bind x φ := by
  simp [substVar]

/-- Substitution enters a binder binding a different variable. -/
theorem substVar_bind_ne {t s u : symbs.sig.S} (y x : symbs.svar t)
    (z : symbs.svar u) (φ : Form symbs s) (hne : (⟨u, z⟩ : Sigma symbs.svar) ≠ ⟨t, x⟩) :
    substVar y x (.bind z φ) = .bind z (substVar y x φ) := by
  classical
  change (if (⟨u, z⟩ : Sigma symbs.svar) = ⟨t, x⟩ then FormL.bind z φ
    else FormL.bind z (substVar y x φ)) = _
  simp [hne]

/-- Substitution distributes over cons. -/
@[simp] theorem substVar_cons {t s₁ s₂ : symbs.sig.S} {tl : List symbs.sig.S}
    (y x : symbs.svar t) (φ : Form symbs s₁) (ψs : FormL symbs (s₂ :: tl)) :
    substVar y x (.cons φ ψs) = .cons (substVar y x φ) (substVar y x ψs) :=
  rfl

/-- Substituting for a state variable that does not occur free leaves a formula list unchanged. -/
theorem substVar_eq_self_of_not_occursFree {t : symbs.sig.S} (y x : symbs.svar t)
    {ss : List symbs.sig.S} (φ : FormL symbs ss) (h : ¬ OccursFree x φ) :
    substVar y x φ = φ := by
  induction φ with
  | prop _ => rfl
  | nom _ => rfl
  | svar z => exact substVar_svar_ne y x z h
  | neg _ ih =>
    rw [substVar_neg, ih h]
  | or _ _ ih₁ ih₂ =>
    rw [occursFree_or_iff, not_or] at h
    rw [substVar_or, ih₁ h.1, ih₂ h.2]
  | appl _ _ ih =>
    rw [substVar_appl, ih h]
  | atNom _ _ ih =>
    rw [substVar_atNom, ih h]
  | bind z ψ ih =>
    classical
    by_cases hzx : (⟨_, z⟩ : Sigma symbs.svar) = ⟨t, x⟩
    · change (if (⟨_, z⟩ : Sigma symbs.svar) = ⟨t, x⟩ then FormL.bind z ψ
        else FormL.bind z (substVar y x ψ)) = _
      simp [hzx]
    · rw [occursFree_bind_iff, not_and] at h
      rw [substVar_bind_ne y x z ψ hzx, ih (h hzx)]
  | cons _ _ ih₁ ih₂ =>
    rw [occursFree_cons_iff, not_or] at h
    rw [substVar_cons, ih₁ h.1, ih₂ h.2]

end FormL

/-- A constructive pointer to a specific occurrence of a single formula `φ` inside a formula list
`ψ` (Section 3.2). -/
inductive Context {symbs : Symbols.{u}} {s : symbs.sig.S} (φ : Form symbs s) :
    ∀ {ss : List symbs.sig.S}, FormL symbs ss → Type u
  /-- The occurrence is the entire singleton formula `φ`. -/
  | refl : Context φ φ
  /-- The occurrence is the head of a cons list `(φ, ψs)`. -/
  | head {s₂ : symbs.sig.S} {tl : List symbs.sig.S} {ψs : FormL symbs (s₂ :: tl)} :
      Context φ (.cons φ ψs)
  /-- The occurrence lies in the tail of a cons list `(χ, ψs)`. -/
  | tail {s₁ s₂ : symbs.sig.S} {tl : List symbs.sig.S} {χ : Form symbs s₁}
      {ψs : FormL symbs (s₂ :: tl)} :
      Context φ ψs → Context φ (.cons χ ψs)

namespace Context

variable {symbs : Symbols.{u}}

/-- Context substitution `C.subst δ` (written $C[\delta]$ in Section 3.2), replacing the
occurrence pointed to by `C` with `δ`. -/
@[expose] def subst {s : symbs.sig.S} {ss : List symbs.sig.S} {φ : Form symbs s}
    {ψ : FormL symbs ss} : Context φ ψ → Form symbs s → FormL symbs ss
  | .refl, δ => δ
  | .head (ψs := ψs), δ => .cons δ ψs
  | .tail (χ := χ) C, δ => .cons χ (C.subst δ)

/-- Context substitution at `refl`. -/
@[simp] theorem subst_refl {s : symbs.sig.S} {φ : Form symbs s} (δ : Form symbs s) :
    (Context.refl (φ := φ)).subst δ = δ :=
  rfl

/-- Context substitution at `head`. -/
@[simp] theorem subst_head {s s₂ : symbs.sig.S} {tl : List symbs.sig.S}
    {φ : Form symbs s} {ψs : FormL symbs (s₂ :: tl)} (δ : Form symbs s) :
    (Context.head (φ := φ) (ψs := ψs)).subst δ = .cons δ ψs :=
  rfl

/-- Context substitution at `tail`. -/
@[simp] theorem subst_tail {s s₁ s₂ : symbs.sig.S} {tl : List symbs.sig.S}
    {φ : Form symbs s} {χ : Form symbs s₁} {ψs : FormL symbs (s₂ :: tl)}
    (C : Context φ ψs) (δ : Form symbs s) :
    (Context.tail (χ := χ) C).subst δ = .cons χ (C.subst δ) :=
  rfl

/-- Substituting back the original formula `φ` into a context `C : Context φ ψ` recovers `ψ`. -/
@[simp] theorem subst_self {s : symbs.sig.S} {ss : List symbs.sig.S}
    {φ : Form symbs s} {ψ : FormL symbs ss} (C : Context φ ψ) :
    C.subst φ = ψ := by
  induction C with
  | refl => rfl
  | head => rfl
  | tail _ ih => simp only [subst_tail, ih]

/-- Substituting into a context produces a new context pointing to the substituted formula `δ` at
the same position. -/
def substContext {s : symbs.sig.S} {ss : List symbs.sig.S} {φ : Form symbs s}
    {ψ : FormL symbs ss} : (C : Context φ ψ) → (δ : Form symbs s) → Context δ (C.subst δ)
  | .refl, _ => .refl
  | .head, _ => .head
  | .tail C, δ => .tail (C.substContext δ)

/-- Substituting twice into the same context overwrites the first substitution. -/
@[simp] theorem subst_substContext {s : symbs.sig.S} {ss : List symbs.sig.S}
    {φ : Form symbs s} {ψ : FormL symbs ss} (C : Context φ ψ) (δ₁ δ₂ : Form symbs s) :
    (C.substContext δ₁).subst δ₂ = C.subst δ₂ := by
  induction C with
  | refl => rfl
  | head => rfl
  | tail _ ih => simp only [substContext, subst_tail, ih]

/-- Side condition for the polyadic Barcan axiom: the state variable `x` does not occur free in
any argument position of `ψ` other than the position pointed to by `C`. -/
@[expose] def AllElseNotFree {s t : symbs.sig.S} {ss : List symbs.sig.S}
    {φ : Form symbs s} {ψ : FormL symbs ss} :
    Context φ ψ → symbs.svar t → Prop
  | .refl, _ => True
  | .head (ψs := ψs), x => ¬ FormL.OccursFree x ψs
  | .tail (χ := χ) C, x => ¬ FormL.OccursFree x χ ∧ C.AllElseNotFree x

/-- Two contexts are isomorphic when they point to the same index in their ambient formula
lists. -/
inductive Iso :
    ∀ {s₁ s₂ : symbs.sig.S} {ss₁ ss₂ : List symbs.sig.S}
      {φ₁ : Form symbs s₁} {φ₂ : Form symbs s₂}
      {τ₁ : FormL symbs ss₁} {τ₂ : FormL symbs ss₂},
      Context φ₁ τ₁ → Context φ₂ τ₂ → Prop
  /-- Two singleton contexts are isomorphic. -/
  | refl {s₁ s₂ : symbs.sig.S} {φ₁ : Form symbs s₁} {φ₂ : Form symbs s₂} :
      Iso (Context.refl (φ := φ₁)) (Context.refl (φ := φ₂))
  /-- Two head contexts are isomorphic. -/
  | head {s₁ s₂ s₁' s₂' : symbs.sig.S} {tl₁ tl₂ : List symbs.sig.S}
      {φ₁ : Form symbs s₁} {φ₂ : Form symbs s₂}
      {ψs₁ : FormL symbs (s₁' :: tl₁)} {ψs₂ : FormL symbs (s₂' :: tl₂)} :
      Iso (Context.head (φ := φ₁) (ψs := ψs₁)) (Context.head (φ := φ₂) (ψs := ψs₂))
  /-- Two tail contexts are isomorphic when their inner contexts are isomorphic. -/
  | tail {s₁ s₂ a₁ a₂ b₁ b₂ : symbs.sig.S} {tl₁ tl₂ : List symbs.sig.S}
      {φ₁ : Form symbs s₁} {φ₂ : Form symbs s₂}
      {χ₁ : Form symbs a₁} {χ₂ : Form symbs a₂}
      {ψs₁ : FormL symbs (b₁ :: tl₁)} {ψs₂ : FormL symbs (b₂ :: tl₂)}
      {C₁ : Context φ₁ ψs₁} {C₂ : Context φ₂ ψs₂} :
      Iso C₁ C₂ → Iso (Context.tail (χ := χ₁) C₁) (Context.tail (χ := χ₂) C₂)

/-- Every context is isomorphic to itself. -/
theorem Iso.rfl {s : symbs.sig.S} {ss : List symbs.sig.S}
    {φ : Form symbs s} {τ : FormL symbs ss} (C : Context φ τ) :
    Iso C C := by
  induction C with
  | refl => exact .refl
  | head => exact .head
  | tail _ ih => exact .tail ih

/-- Context isomorphism is symmetric. -/
theorem Iso.symm {s₁ s₂ : symbs.sig.S} {ss₁ ss₂ : List symbs.sig.S}
    {φ₁ : Form symbs s₁} {φ₂ : Form symbs s₂}
    {τ₁ : FormL symbs ss₁} {τ₂ : FormL symbs ss₂}
    {C₁ : Context φ₁ τ₁} {C₂ : Context φ₂ τ₂} (h : Iso C₁ C₂) :
    Iso C₂ C₁ := by
  induction h with
  | refl => exact .refl
  | head => exact .head
  | tail _ ih => exact .tail ih

/-- If `C₁` and `C₂` point to different occurrences inside the same formula list `τ`, then
substituting `δ` at `C₁` preserves the occurrence `C₂` at an isomorphic position (`subst_not_iso`,
Section 3.3). -/
def substNotIso :
    ∀ {s s' : symbs.sig.S} {ss : List symbs.sig.S} {φ : Form symbs s} {ψ : Form symbs s'}
      {τ : FormL symbs ss} {C₁ : Context φ τ} (C₂ : Context ψ τ), ¬ Iso C₁ C₂ →
      (δ : Form symbs s) → PSigma fun C₃ : Context ψ (C₁.subst δ) ↦ Iso C₂ C₃
  | _, _, _, _, _, _, .refl, .refl, h, _ => absurd Iso.refl h
  | _, _, _, _, _, _, .head, .head, h, _ => absurd Iso.head h
  | _, _, _, _, _, _, .head, .tail C₂', _, _ => ⟨.tail C₂', .tail (Iso.rfl C₂')⟩
  | _, _, _, _, _, _, .tail _, .head, _, _ => ⟨.head, .head⟩
  | _, _, _, _, _, _, .tail C₁', .tail C₂', h, δ =>
      let ⟨C₃', hIso'⟩ := substNotIso (C₁ := C₁') C₂' (fun h' ↦ h (.tail h')) δ
      ⟨.tail C₃', .tail hIso'⟩

/-- The two occurrences of `φ` in `(φ, ψ, φ)` are represented by distinct contexts (Section 3.2). -/
theorem context_occurrences_distinct {s : symbs.sig.S} (φ ψ : Form symbs s) :
    ¬ Iso (Context.head (φ := φ) (ψs := .cons ψ φ))
        (Context.tail (χ := φ) (Context.tail (χ := ψ) (Context.refl (φ := φ)))) := by
  intro h
  cases h

/-- Lifting a context `C : Context φ χ` through `FormL.negAll`. -/
def negAllContext {s : symbs.sig.S} {ss : List symbs.sig.S}
    {φ : Form symbs s} {χ : FormL symbs ss} :
    (C : Context φ χ) → Context (.neg φ) (FormL.negAll χ)
  | .refl => by rw [FormL.negAll_singleton]; exact .refl
  | .head => .head
  | .tail C => .tail C.negAllContext

/-- Substituting a negation into `C.negAllContext` equals `FormL.negAll (C.subst δ)`. -/
theorem negAllContext_subst {s : symbs.sig.S} {ss : List symbs.sig.S}
    {φ : Form symbs s} {χ : FormL symbs ss}
    (C : Context φ χ) (δ : Form symbs s) :
    C.negAllContext.subst (.neg δ) = FormL.negAll (C.subst δ) := by
  induction C with
  | refl =>
    simp only [negAllContext, subst_refl, FormL.negAll_singleton]
    cases φ <;> rfl
  | head => rfl
  | tail _ ih =>
    simp only [negAllContext, subst_tail, FormL.negAll_cons, ih]

end Context

/-- An $S$-sorted set of additional axioms $\Lambda = (\Lambda_s)_{s \in S}$ (Section 3.2). -/
abbrev AxiomSet (symbs : Symbols.{u}) : Type u :=
  ∀ s : symbs.sig.S, Set (Form symbs s)

/-- The Hilbert-style proof system $\mathcal{H}_{\mathbf{\Sigma}}(@, \forall) + \Lambda$ of
Appendix Table 2 and Section 3.2. -/
inductive Proof {symbs : Symbols.{u}} (Λ : AxiomSet symbs) :
    (s : symbs.sig.S) → Form symbs s → Type u
  /-- Extension axiom $\varphi \in \Lambda_s$. -/
  | ax {s : symbs.sig.S} {φ : Form symbs s} : φ ∈ Λ s → Proof Λ s φ
  /-- Classical propositional tautology (`Prop`). -/
  | prop {s : symbs.sig.S} {φ : Form symbs s} : FormL.IsPropTautology φ → Proof Λ s φ
  /-- Polyadic modal distribution axiom (`K`). -/
  | k {dom : List symbs.sig.S} {s t : symbs.sig.S} (σ : symbs.sig.Op dom s)
      (φ ψ : Form symbs t) (χ : FormL symbs dom) (C : Context (φ.imp ψ) χ) :
      Proof Λ s
        ((FormL.box σ χ).imp ((FormL.box σ (C.subst φ)).imp (FormL.box σ (C.subst ψ))))
  /-- Polyadic diamond/box duality axiom (`Dual`). -/
  | dual {dom : List symbs.sig.S} {s : symbs.sig.S} (σ : symbs.sig.Op dom s)
      (χ : FormL symbs dom) :
      Proof Λ s ((FormL.appl σ χ).iff (.neg (FormL.box σ (FormL.negAll χ))))
  /-- Distribution of the satisfaction operator over implication (`K@`). -/
  | kAt {s t : symbs.sig.S} (j : Nominal symbs t) (φ ψ : Form symbs t) :
      Proof Λ s
        ((FormL.atNom (s := s) j (φ.imp ψ)).imp
          ((FormL.atNom (s := s) j φ).imp (FormL.atNom (s := s) j ψ)))
  /-- Self-duality of the satisfaction operator (`SelfDual`). -/
  | selfDual {s t : symbs.sig.S} (j : Nominal symbs t) (φ : Form symbs t) :
      Proof Λ s ((FormL.atNom (s := s) j φ).iff (.neg (FormL.atNom (s := s) j (.neg φ))))
  /-- Agreement of nested satisfaction operators (`Agree`). -/
  | agree {s s' t : symbs.sig.S} (k : Nominal symbs s') (j : Nominal symbs t)
      (φ : Form symbs t) :
      Proof Λ s
        ((FormL.atNom (s := s) k (FormL.atNom (s := s') j φ)).iff (FormL.atNom (s := s) j φ))
  /-- Backward propagation of satisfaction formulas through modal operators (`Back`). -/
  | back {dom : List symbs.sig.S} {s t sᵢ : symbs.sig.S} (σ : symbs.sig.Op dom s)
      (j : Nominal symbs t) (ψ : Form symbs t) (χ : FormL symbs dom)
      (C : Context (FormL.atNom (s := sᵢ) j ψ) χ) :
      Proof Λ s ((FormL.appl σ χ).imp (FormL.atNom (s := s) j ψ))
  /-- Introduction of satisfaction at a named world (`Intro`). -/
  | intro {s : symbs.sig.S} (j : Nominal symbs s) (φ : Form symbs s) :
      Proof Λ s ((FormL.nom j).imp (φ.iff (FormL.atNom (s := s) j φ)))
  /-- Reflexivity of nominals under satisfaction (`Ref`). -/
  | ref {s t : symbs.sig.S} (j : Nominal symbs t) :
      Proof Λ s (FormL.atNom (s := s) j (.nom j))
  /-- Universal quantifier distribution when `x` is not free in `φ` (`Q1`). -/
  | q1 {s t : symbs.sig.S} (x : symbs.svar t) (φ ψ : Form symbs s) :
      ¬ FormL.OccursFree x φ →
      Proof Λ s ((FormL.bind x (φ.imp ψ)).imp (φ.imp (FormL.bind x ψ)))
  /-- Universal instantiation when `y` is substitutable for `x` in `φ` (`Q2`). -/
  | q2 {s t : symbs.sig.S} (x y : symbs.svar t) (φ : Form symbs s) :
      FormL.FreeFor y x φ →
      Proof Λ s ((FormL.bind x φ).imp (FormL.substVar y x φ))
  /-- Polyadic Barcan axiom with the side condition that `x` is not free in other arguments
  (`Barcan`). -/
  | barcan {dom : List symbs.sig.S} {s t sᵢ : symbs.sig.S} (x : symbs.svar t)
      (σ : symbs.sig.Op dom s) (φ : Form symbs sᵢ) (χ : FormL symbs dom)
      (C : Context φ χ) :
      C.AllElseNotFree x →
      Proof Λ s ((FormL.bind x (FormL.box σ χ)).imp (FormL.box σ (C.subst (.bind x φ))))
  /-- Commutation of universal binder and satisfaction operator (`Barcan@`). -/
  | barcanAt {s t u : symbs.sig.S} (x : symbs.svar u) (j : Nominal symbs t)
      (φ : Form symbs t) :
      Proof Λ s
        ((FormL.bind x (FormL.atNom (s := s) j φ)).imp (FormL.atNom (s := s) j (.bind x φ)))
  /-- Nominal equality via a shared state variable (`Nom`). -/
  | nom {s t : symbs.sig.S} (k j : Nominal symbs t) (x : symbs.svar t) :
      Proof Λ s
        (((FormL.atNom (s := s) k (.svar x)).and (FormL.atNom (s := s) j (.svar x))).imp
          (FormL.atNom (s := s) k (.nom j)))
  /-- Every world is named by some state variable (`Name`). -/
  | name {s : symbs.sig.S} (x : symbs.svar s) :
      Proof Λ s (FormL.ex x (.svar x))
  /-- Modus Ponens (`MP`). -/
  | mp {s : symbs.sig.S} {φ ψ : Form symbs s} :
      Proof Λ s (φ.imp ψ) → Proof Λ s φ → Proof Λ s ψ
  /-- Universal modal generalization (`UG`). -/
  | ug {dom : List symbs.sig.S} {s sᵢ : symbs.sig.S} (σ : symbs.sig.Op dom s)
      {φ : Form symbs sᵢ} (χ : FormL symbs dom) (C : Context φ χ) :
      Proof Λ sᵢ φ → Proof Λ s (FormL.box σ χ)
  /-- Sort broadcasting of satisfaction theorems (`BroadcastS`). -/
  | broadcastS {s s' t : symbs.sig.S} {j : Nominal symbs t} {φ : Form symbs t} :
      Proof Λ s (FormL.atNom (s := s) j φ) → Proof Λ s' (FormL.atNom (s := s') j φ)
  /-- Satisfaction generalization (`Gen@`). -/
  | genAt {s s' : symbs.sig.S} (j : Nominal symbs s) {φ : Form symbs s} :
      Proof Λ s φ → Proof Λ s' (FormL.atNom (s := s') j φ)
  /-- Naming rule for fresh non-constant nominals (`Name@`). -/
  | nameAt {s s' : symbs.sig.S} (j : symbs.nom s') {φ : Form symbs s'} :
      ¬ FormL.NomOccurs j φ →
      Proof Λ s (FormL.atNom (s := s) (.nom j) φ) → Proof Λ s' φ
  /-- Polyadic Paste rule for fresh non-constant nominals (`Paste`). -/
  | paste {dom : List symbs.sig.S} {s₁ s₀ s₂ : symbs.sig.S} (σ : symbs.sig.Op dom s₀)
      (j : Nominal symbs s₀) (k : symbs.nom s₂) {φ : Form symbs s₂} {ψ : Form symbs s₁}
      (χ : FormL symbs dom) (C : Context (.nom (.nom k)) χ) :
      (⟨s₂, Nominal.nom k⟩ : Sigma (Nominal symbs)) ≠ ⟨s₀, j⟩ →
      ¬ FormL.NomOccurs k ψ →
      ¬ FormL.NomOccurs k (C.subst φ) →
      Proof Λ s₁
        (((FormL.atNom (s := s₁) j (.appl σ χ)).and (FormL.atNom (s := s₁) (.nom k) φ)).imp ψ) →
      Proof Λ s₁ ((FormL.atNom (s := s₁) j (.appl σ (C.subst φ))).imp ψ)
  /-- Universal generalization (`Gen`). -/
  | gen {s t : symbs.sig.S} (x : symbs.svar t) {φ : Form symbs s} :
      Proof Λ s φ → Proof Λ s (.bind x φ)

/-- Local syntactic consequence $\Gamma \vdash^s_\Lambda \varphi$ (Section 2): there exist finitely
many premises $\varphi_1, \dots, \varphi_n \in \Gamma$ such that
$\vdash^s_\Lambda \varphi_1 \to \dots \to \varphi_n \to \varphi$. -/
@[expose] def LocalDerives {symbs : Symbols.{u}} (Λ : AxiomSet symbs) {s : symbs.sig.S}
    (Γ : Set (Form symbs s)) (φ : Form symbs s) : Prop :=
  ∃ l : List (Form symbs s), (∀ ψ ∈ l, ψ ∈ Γ) ∧ Nonempty (Proof Λ s (FormL.iterImp l φ))

namespace Proof

variable {symbs : Symbols.{u}} {Λ : AxiomSet symbs}

/-- Transitivity of implication. -/
def impTrans {s : symbs.sig.S} {φ ψ χ : Form symbs s}
    (h₁ : Proof Λ s (φ.imp ψ)) (h₂ : Proof Λ s (ψ.imp χ)) : Proof Λ s (φ.imp χ) :=
  .mp (.mp (.prop (by intro v; simp only [FormL.propEval_imp]; tauto)) h₁) h₂

/-- Contraposition of implication. -/
def contra {s : symbs.sig.S} {φ ψ : Form symbs s}
    (h : Proof Λ s (φ.imp ψ)) : Proof Λ s ((FormL.neg ψ).imp (.neg φ)) :=
  .mp (.prop (by intro v; simp only [FormL.propEval_imp, FormL.propEval_neg]; tauto)) h

/-- Biconditional left-to-right elimination. -/
def iffMp {s : symbs.sig.S} {φ ψ : Form symbs s}
    (h : Proof Λ s (φ.iff ψ)) : Proof Λ s (φ.imp ψ) :=
  .mp (.prop (by intro v; simp only [FormL.propEval_iff, FormL.propEval_imp]; tauto)) h

/-- Biconditional right-to-left elimination. -/
def iffMpr {s : symbs.sig.S} {φ ψ : Form symbs s}
    (h : Proof Λ s (φ.iff ψ)) : Proof Λ s (ψ.imp φ) :=
  .mp (.prop (by intro v; simp only [FormL.propEval_iff, FormL.propEval_imp]; tauto)) h

/-- Conjunction introduction under a common antecedent. -/
def impAnd {s : symbs.sig.S} {φ ψ χ : Form symbs s}
    (h₁ : Proof Λ s (φ.imp ψ)) (h₂ : Proof Λ s (φ.imp χ)) : Proof Λ s (φ.imp (ψ.and χ)) :=
  .mp (.mp (.prop (by intro v; simp only [FormL.propEval_imp, FormL.propEval_and]; tauto)) h₁) h₂

/-- Disjunction elimination into a common consequent. -/
def orElim {s : symbs.sig.S} {φ ψ χ : Form symbs s}
    (h₁ : Proof Λ s (φ.imp χ)) (h₂ : Proof Λ s (ψ.imp χ)) : Proof Λ s ((FormL.or φ ψ).imp χ) :=
  .mp (.mp (.prop (by intro v; simp only [FormL.propEval_imp, FormL.propEval_or]; tauto)) h₁) h₂

/-- Currying a conjunction implication. -/
def curry {s : symbs.sig.S} {φ ψ χ : Form symbs s}
    (h : Proof Λ s ((φ.and ψ).imp χ)) : Proof Λ s (φ.imp (ψ.imp χ)) :=
  .mp (.prop (by intro v; simp only [FormL.propEval_imp, FormL.propEval_and]; tauto)) h

/-- Uncurrying a nested implication. -/
def uncurry {s : symbs.sig.S} {φ ψ χ : Form symbs s}
    (h : Proof Λ s (φ.imp (ψ.imp χ))) : Proof Λ s ((φ.and ψ).imp χ) :=
  .mp (.prop (by intro v; simp only [FormL.propEval_imp, FormL.propEval_and]; tauto)) h

/-- Commuting the two arguments of a nested implication. -/
def impSwap {s : symbs.sig.S} {φ ψ χ : Form symbs s}
    (h : Proof Λ s (φ.imp (ψ.imp χ))) : Proof Λ s (ψ.imp (φ.imp χ)) :=
  .mp (.prop (by intro v; simp only [FormL.propEval_imp]; tauto)) h

/-- Monotonicity of the polyadic box operator $\sigma^\Box$ in any argument position `C`. -/
def boxMono {dom : List symbs.sig.S} {s t : symbs.sig.S} (σ : symbs.sig.Op dom s)
    {φ ψ : Form symbs t} {χ : FormL symbs dom} (C : Context φ χ)
    (h : Proof Λ t (φ.imp ψ)) :
    Proof Λ s ((FormL.box σ χ).imp (FormL.box σ (C.subst ψ))) := by
  let Cimp : Context (φ.imp ψ) (C.subst (φ.imp ψ)) := C.substContext (φ.imp ψ)
  have hUG : Proof Λ s (FormL.box σ (C.subst (φ.imp ψ))) := .ug σ (C.subst (φ.imp ψ)) Cimp h
  have hK : Proof Λ s
      ((FormL.box σ (C.subst (φ.imp ψ))).imp
        ((FormL.box σ (Cimp.subst φ)).imp (FormL.box σ (Cimp.subst ψ)))) :=
    .k σ φ ψ (C.subst (φ.imp ψ)) Cimp
  have hStep := Proof.mp hK hUG
  rw [Context.subst_substContext, Context.subst_self, Context.subst_substContext] at hStep
  exact hStep

/-- Monotonicity of the polyadic diamond operator $\sigma$ in any argument position `C`. -/
def applMono {dom : List symbs.sig.S} {s t : symbs.sig.S} (σ : symbs.sig.Op dom s)
    {φ ψ : Form symbs t} {χ : FormL symbs dom} (C : Context φ χ)
    (h : Proof Λ t (φ.imp ψ)) :
    Proof Λ s ((FormL.appl σ χ).imp (.appl σ (C.subst ψ))) := by
  have hNeg : Proof Λ t ((FormL.neg ψ).imp (.neg φ)) := contra h
  let Cψ : Context ψ (C.subst ψ) := C.substContext ψ
  have hBox : Proof Λ s
      ((FormL.box σ (FormL.negAll (C.subst ψ))).imp
        (FormL.box σ (Cψ.negAllContext.subst (.neg φ)))) :=
    boxMono σ Cψ.negAllContext hNeg
  rw [Context.negAllContext_subst, Context.subst_substContext, Context.subst_self] at hBox
  have hContra : Proof Λ s
      ((FormL.neg (FormL.box σ (FormL.negAll χ))).imp
        (.neg (FormL.box σ (FormL.negAll (C.subst ψ))))) :=
    contra hBox
  exact impTrans (iffMp (.dual σ χ)) (impTrans hContra (iffMpr (.dual σ (C.subst ψ))))

private def propApplOrHelper {s : symbs.sig.S} (B₁ B₂ B A A₁ A₂ : Form symbs s)
    (hComb : Proof Λ s (B₁.imp (B₂.imp B)))
    (hDual : Proof Λ s (A.imp (.neg B)))
    (hDual₁ : Proof Λ s ((FormL.neg B₁).imp A₁))
    (hDual₂ : Proof Λ s ((FormL.neg B₂).imp A₂)) :
    Proof Λ s (A.imp (A₁.or A₂)) :=
  .mp (.mp (.mp (.mp (.prop (by
    intro v
    simp only [FormL.propEval_imp, FormL.propEval_neg, FormL.propEval_or]
    tauto)) hComb) hDual) hDual₁) hDual₂

/-- Polyadic diamond distributes over disjunction in any argument position `C`. -/
def applOrDistrib {dom : List symbs.sig.S} {s t : symbs.sig.S} (σ : symbs.sig.Op dom s)
    {φ₁ φ₂ : Form symbs t} {χ : FormL symbs dom} (C : Context (.or φ₁ φ₂) χ) :
    Proof Λ s
      ((FormL.appl σ χ).imp
        (.or (.appl σ (C.subst φ₁)) (.appl σ (C.subst φ₂)))) := by
  have hTaut : Proof Λ t ((FormL.neg φ₁).imp ((FormL.neg φ₂).imp (.neg (.or φ₁ φ₂)))) :=
    .prop (by intro v; simp only [FormL.propEval_imp, FormL.propEval_neg, FormL.propEval_or]; tauto)
  let C₁ : Context φ₁ (C.subst φ₁) := C.substContext φ₁
  have hBox1 : Proof Λ s
      ((FormL.box σ (FormL.negAll (C.subst φ₁))).imp
        (FormL.box σ (C₁.negAllContext.subst ((FormL.neg φ₂).imp (.neg (.or φ₁ φ₂)))))) :=
    boxMono σ C₁.negAllContext hTaut
  let Cimp : Context ((FormL.neg φ₂).imp (.neg (.or φ₁ φ₂)))
      (C₁.negAllContext.subst ((FormL.neg φ₂).imp (.neg (.or φ₁ φ₂)))) :=
    C₁.negAllContext.substContext ((FormL.neg φ₂).imp (.neg (.or φ₁ φ₂)))
  have hK : Proof Λ s
      ((FormL.box σ (C₁.negAllContext.subst ((FormL.neg φ₂).imp (.neg (.or φ₁ φ₂))))).imp
        ((FormL.box σ (Cimp.subst (.neg φ₂))).imp
          (FormL.box σ (Cimp.subst (.neg (.or φ₁ φ₂)))))) :=
    .k σ (.neg φ₂) (.neg (.or φ₁ φ₂)) _ Cimp
  have hComb : Proof Λ s
      ((FormL.box σ (FormL.negAll (C.subst φ₁))).imp
        ((FormL.box σ (Cimp.subst (.neg φ₂))).imp
          (FormL.box σ (Cimp.subst (.neg (.or φ₁ φ₂)))))) :=
    impTrans hBox1 hK
  rw [Context.subst_substContext, Context.subst_substContext,
    Context.negAllContext_subst, Context.negAllContext_subst,
    Context.subst_substContext, Context.subst_substContext, Context.subst_self] at hComb
  exact propApplOrHelper _ _ _ _ _ _ hComb (iffMp (.dual σ χ))
    (iffMpr (.dual σ (C.subst φ₁))) (iffMpr (.dual σ (C.subst φ₂)))

private def propAtApplHelper {s : symbs.sig.S} (P B₁ B₂ A₁ A₂ : Form symbs s)
    (hChain : Proof Λ s (P.imp (B₂.imp B₁)))
    (hDual₁ : Proof Λ s (A₁.imp (.neg B₁)))
    (hDual₂ : Proof Λ s ((FormL.neg B₂).imp A₂)) :
    Proof Λ s ((P.and A₁).imp A₂) :=
  .mp (.mp (.mp (.prop (by
    intro v
    simp only [FormL.propEval_imp, FormL.propEval_neg, FormL.propEval_and]
    tauto)) hChain) hDual₁) hDual₂

/-- Pushing a global satisfaction formula $@_j \psi$ into any argument position of a polyadic
diamond operator $\sigma$. -/
def atApplPush {dom : List symbs.sig.S} {s t sᵢ : symbs.sig.S} (σ : symbs.sig.Op dom s)
    (j : Nominal symbs t) (ψ : Form symbs t) {φ : Form symbs sᵢ} {χ : FormL symbs dom}
    (C : Context φ χ) :
    Proof Λ s
      (((FormL.atNom (s := s) j ψ).and (.appl σ χ)).imp
        (.appl σ (C.subst (φ.and (FormL.atNom (s := sᵢ) j ψ))))) := by
  let Cat : Context (FormL.atNom (s := sᵢ) j (.neg ψ)) (C.subst (.atNom j (.neg ψ))) :=
    C.substContext (.atNom j (.neg ψ))
  have hBack : Proof Λ s
      ((FormL.appl σ (C.subst (.atNom j (.neg ψ)))).imp (FormL.atNom (s := s) j (.neg ψ))) :=
    .back σ j (.neg ψ) (C.subst (.atNom j (.neg ψ))) Cat
  have hSD : Proof Λ s
      ((FormL.atNom (s := s) j ψ).imp (.neg (FormL.atNom (s := s) j (.neg ψ)))) :=
    iffMp (.selfDual j ψ)
  have hNotAppl : Proof Λ s
      ((FormL.atNom (s := s) j ψ).imp (.neg (.appl σ (C.subst (.atNom j (.neg ψ)))))) :=
    impTrans hSD (contra hBack)
  have hDualAt : Proof Λ s
      ((FormL.neg (.appl σ (C.subst (.atNom j (.neg ψ))))).imp
        (FormL.box σ (FormL.negAll (C.subst (.atNom j (.neg ψ)))))) := by
    have hD : Proof Λ s
        ((FormL.neg (FormL.box σ (FormL.negAll (C.subst (.atNom j (.neg ψ)))))).imp
          (.appl σ (C.subst (.atNom j (.neg ψ))))) :=
      iffMpr (.dual σ (C.subst (.atNom j (.neg ψ))))
    exact .mp
      (.prop (by intro v; simp only [FormL.propEval_imp, FormL.propEval_neg]; tauto)) hD
  have hBoxAt : Proof Λ s
      ((FormL.atNom (s := s) j ψ).imp
        (FormL.box σ (FormL.negAll (C.subst (.atNom j (.neg ψ)))))) :=
    impTrans hNotAppl hDualAt
  let θ := φ.and (FormL.atNom (s := sᵢ) j ψ)
  have hNegAt : Proof Λ sᵢ
      ((FormL.neg (.atNom (s := sᵢ) j (.neg ψ))).imp (FormL.atNom (s := sᵢ) j ψ)) :=
    iffMpr (.selfDual j ψ)
  have hImpLocal : Proof Λ sᵢ
      ((FormL.neg (.atNom (s := sᵢ) j (.neg ψ))).imp ((FormL.neg θ).imp (.neg φ))) :=
    impTrans hNegAt
      (.prop (by
        intro v
        simp only [θ, FormL.propEval_imp, FormL.propEval_neg, FormL.propEval_and]
        tauto))
  have hBoxStep : Proof Λ s
      ((FormL.box σ (FormL.negAll (C.subst (.atNom j (.neg ψ))))).imp
        (FormL.box σ (Cat.negAllContext.subst ((FormL.neg θ).imp (.neg φ))))) :=
    boxMono σ Cat.negAllContext hImpLocal
  let Cimp : Context ((FormL.neg θ).imp (.neg φ))
      (Cat.negAllContext.subst ((FormL.neg θ).imp (.neg φ))) :=
    Cat.negAllContext.substContext _
  have hK : Proof Λ s
      ((FormL.box σ (Cat.negAllContext.subst ((FormL.neg θ).imp (.neg φ)))).imp
        ((FormL.box σ (Cimp.subst (.neg θ))).imp (FormL.box σ (Cimp.subst (.neg φ))))) :=
    .k σ (.neg θ) (.neg φ) _ Cimp
  have hChain := impTrans hBoxAt (impTrans hBoxStep hK)
  rw [Context.subst_substContext, Context.subst_substContext,
    Context.negAllContext_subst, Context.negAllContext_subst,
    Context.subst_substContext, Context.subst_substContext, Context.subst_self] at hChain
  exact propAtApplHelper _ _ _ _ _ hChain (iffMp (.dual σ χ)) (iffMpr (.dual σ (C.subst θ)))

end Proof

/-- Equivalence between iterated implication and finite conjunction implication for every
non-empty list of formulas. -/
theorem nonempty_proof_iterImp_iff_bigAnd {symbs : Symbols.{u}} {Λ : AxiomSet symbs}
    {s : symbs.sig.S} (l : List (Form symbs s)) (hl : l ≠ []) (φ : Form symbs s) :
    Nonempty (Proof Λ s (FormL.iterImp l φ)) ↔
      Nonempty (Proof Λ s ((FormL.bigAnd l hl).imp φ)) := by
  constructor
  · rintro ⟨p⟩
    refine ⟨.mp (.prop ?_) p⟩
    intro v
    rw [FormL.propEval_imp, FormL.propEval_iterImp_iff, FormL.propEval_imp,
      FormL.propEval_bigAnd_iff]
    exact id
  · rintro ⟨p⟩
    refine ⟨.mp (.prop ?_) p⟩
    intro v
    rw [FormL.propEval_imp, FormL.propEval_imp, FormL.propEval_bigAnd_iff,
      FormL.propEval_iterImp_iff]
    exact id

/-- Characterization of `LocalDerives` matching the pen-and-paper definition in Section 2:
either $\vdash^s_\Lambda \varphi$ directly, or there exists a non-empty list
$\varphi_1, \dots, \varphi_n \in \Gamma$ with
$\vdash^s_\Lambda (\varphi_1 \land \dots \land \varphi_n) \to \varphi$. -/
theorem localDerives_iff_bigAnd {symbs : Symbols.{u}} {Λ : AxiomSet symbs}
    {s : symbs.sig.S} (Γ : Set (Form symbs s)) (φ : Form symbs s) :
    LocalDerives Λ Γ φ ↔
      Nonempty (Proof Λ s φ) ∨
        ∃ (l : List (Form symbs s)) (hl : l ≠ []),
          (∀ ψ ∈ l, ψ ∈ Γ) ∧ Nonempty (Proof Λ s ((FormL.bigAnd l hl).imp φ)) := by
  constructor
  · rintro ⟨l, hlΓ, hp⟩
    cases l with
    | nil => exact Or.inl hp
    | cons hd tl =>
      refine Or.inr ⟨hd :: tl, List.cons_ne_nil _ _, hlΓ, ?_⟩
      exact (nonempty_proof_iterImp_iff_bigAnd (hd :: tl) (List.cons_ne_nil _ _) φ).mp hp
  · rintro (hp | ⟨l, hl, hlΓ, hp⟩)
    · exact ⟨[], by simp, hp⟩
    · exact ⟨l, hlΓ, (nonempty_proof_iterImp_iff_bigAnd l hl φ).mpr hp⟩

end Papers.arxiv_2606_27041

end
