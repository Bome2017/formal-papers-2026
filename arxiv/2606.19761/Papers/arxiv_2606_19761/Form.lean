module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Warren Ericson, "Finishing Oltean's
   Completeness Proof in Lean 4 for Hybrid Logic $L(\forall)$", arXiv:2606.19761 (v1),
   https://arxiv.org/abs/2606.19761v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Lemmas
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Fin.Basic

/-!
# Syntax, Substitutions, and Odd-Nominal Machinery for Hybrid Logic $L(\forall)$

Defines the object signature (`PROP`, `SVAR`, `NOM N`, `TotalSet`), the inductive formula type
`Form N`, derived propositional and modal/hybrid connectives, finite list conjunctions, fresh
variable/nominal generators (`Form.new_var`, `Form.new_nom`), capture-avoiding state-variable and
nominal substitution, `Form.bulk_subst`, sorted nominal inventories (`Form.list_noms`), the
odd-nominal embedding `Form.odd_noms`, and iterated modal operators (`iterate_nec`, `iterate_pos`),
together with complete definitional and constructor rewrite APIs.

## Main declarations

- `Papers.arxiv_2606_19761.TotalSet`: universal nominal index set `Set.univ` over `ℕ`.
- `Papers.arxiv_2606_19761.PROP`, `SVAR`, `NOM`, `Form`: atomic symbols and $L(\forall)$ formulas.
- `Papers.arxiv_2606_19761.Form.depth`, `Form.new_var`, `Form.new_nom`: structural depth and
  freshness bounds.
- `Papers.arxiv_2606_19761.occurs`, `is_free`, `is_bound`, `subst_svar`, `subst_nom`,
  `is_substable`, `nom_subst_nom`, `nom_subst_svar`, `nom_occurs`, `all_nocc`: occurrence and
  substitution predicates and operations.
- `Papers.arxiv_2606_19761.Form.bulk_subst`, `Form.list_noms`: nominal-list extraction and bulk
  substitution.
- `Papers.arxiv_2606_19761.iterate_nec`, `iterate_pos`: iterated modal prefixes.

## Source correspondence

- `arxiv_with_code.tex` (§2 Background: syntax of $L(\forall)$).
- `lean-listings/Hybrid-Form.lean`: complete module translation.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

section Basics

/-- Universal subset of `ℕ` used for the expanded nominal vocabulary. -/
def TotalSet : Set ℕ := {_n : ℕ | True}

/-- Every natural number belongs to `TotalSet`. -/
@[simp]
theorem mem_totalSet (n : ℕ) : n ∈ TotalSet := trivial

/-- Propositional symbols indexed by natural numbers. -/
structure PROP where
  /-- Natural-number index of a propositional symbol. -/
  letter : Nat
  deriving DecidableEq, Repr

/-- State variables indexed by natural numbers. -/
structure SVAR where
  /-- Natural-number index of a state variable. -/
  letter : Nat
  deriving DecidableEq, Repr

/-- Nominals restricted to a subset `N : Set ℕ` of natural-number indices. -/
structure NOM (N : Set ℕ) where
  /-- Subtype element identifying the nominal inside `N`. -/
  letter : N
  deriving DecidableEq

/-- Maximum of two propositional symbols by letter index. -/
instance instMaxPROP : Max PROP where
  max p q := if p.letter > q.letter then p else q

/-- Maximum of two state variables by letter index. -/
instance svarmax : Max SVAR where
  max x y := if x.letter > y.letter then x else y

/-- Maximum of two nominals by underlying letter index. -/
instance instMaxNOM {S : Set ℕ} : Max (NOM S) where
  max i j := if i.letter > j.letter then i else j

/-- Equality of nominals reduces to equality of their underlying `N` subtypes. -/
theorem NOM_eq {S : Set ℕ} {i j : NOM S} : (i = j) ↔ (i.letter = j.letter) := by
  cases i
  cases j
  simp

/-- Symmetric form of `NOM_eq`. -/
theorem NOM_eq' {S : Set ℕ} {i j : NOM S} : (i = j) ↔ (j.letter = i.letter) := by
  cases i
  cases j
  simp [eq_comm]

/-- Numeric literal coercion into `NOM TotalSet`. -/
instance instOfNatNOMTotalSet {n : Nat} : OfNat (NOM TotalSet) n where
  ofNat := NOM.mk ⟨n, trivial⟩

/-- Coercion from `SVAR` to `Nat`. -/
instance instCoeSVARNat : Coe SVAR Nat := ⟨SVAR.letter⟩

/-- Coercion from `Nat` to `SVAR`. -/
instance instCoeNatSVAR : Coe Nat SVAR := ⟨SVAR.mk⟩

/-- Non-strict ordering on `SVAR` via letter index. -/
instance SVAR.le : LE SVAR where
  le x y := x.letter ≤ y.letter

/-- Strict ordering on `SVAR` via letter index. -/
instance SVAR.lt : LT SVAR where
  lt x y := x.letter < y.letter

/-- Decidable `≤` on `SVAR`. -/
instance instDecidableLESVAR : DecidableLE SVAR :=
  fun x y ↦ Nat.decLe x.letter y.letter

/-- Decidable `<` on `SVAR`. -/
instance instDecidableLTSVAR : DecidableLT SVAR :=
  fun x y ↦ Nat.decLt x.letter y.letter

/-- Non-strict ordering on `NOM S` via underlying natural-number index. -/
instance NOM.le {S : Set ℕ} : LE (NOM S) where
  le x y := x.letter ≤ y.letter

/-- Strict ordering on `NOM S` via underlying natural-number index. -/
instance NOM.lt {S : Set ℕ} : LT (NOM S) where
  lt x y := x.letter < y.letter

/-- Decidable `≤` on `NOM S`. -/
instance instDecidableLENOM {S : Set ℕ} : DecidableLE (NOM S) :=
  fun x y ↦ Nat.decLe x.letter.1 y.letter.1

/-- Decidable `<` on `NOM S`. -/
instance instDecidableLTNOM {S : Set ℕ} : DecidableLT (NOM S) :=
  fun x y ↦ Nat.decLt x.letter.1 y.letter.1

/-- Shifting a state variable index by a natural number. -/
instance SVAR.add : HAdd SVAR Nat SVAR where
  hAdd x n := SVAR.mk (x.letter + n)

/-- Shifting a `TotalSet` nominal index up by a natural number. -/
instance NOM.add : HAdd (NOM TotalSet) Nat (NOM TotalSet) where
  hAdd x n := ⟨(x.letter + n), trivial⟩

/-- Shifting a `TotalSet` nominal index down by a natural number (truncated at `0`). -/
instance instHSubNOMTotalSet : HSub (NOM TotalSet) Nat (NOM TotalSet) where
  hSub x n := ⟨(x.letter - n), trivial⟩

/-- Scaling a `TotalSet` nominal index on the right by a natural number. -/
instance instHMulNOMTotalSetNat : HMul (NOM TotalSet) Nat (NOM TotalSet) where
  hMul x n := ⟨(x.letter * n), trivial⟩

/-- Dividing a `TotalSet` nominal index by a natural number. -/
instance instHDivNOMTotalSet : HDiv (NOM TotalSet) Nat (NOM TotalSet) where
  hDiv x n := ⟨(x.letter / n), trivial⟩

/-- Scaling a `TotalSet` nominal index on the left by a natural number. -/
instance NOM.hmul : HMul Nat (NOM TotalSet) (NOM TotalSet) where
  hMul n x := ⟨(x.letter * n), trivial⟩

/-- Product of a `TotalSet` nominal index with a natural number in `ℕ`. -/
instance instHMulNOMTotalSetToNat : HMul (NOM TotalSet) ℕ ℕ where
  hMul x n := x.letter * n

/-- Transitivity of `>` on `NOM S`. -/
instance instIsTransGTNOM {S : Set ℕ} : IsTrans (NOM S) GT.gt where
  trans _ _ _ h1 h2 := Nat.lt_trans h2 h1

/-- Totality of `≥` on `NOM S`. -/
instance instIsTotalGENOM {S : Set ℕ} : Std.Total (α := NOM S) GE.ge where
  total a b := Nat.le_total b.letter a.letter

/-- Transitivity of `≥` on `NOM S`. -/
instance instIsTransGENOM {S : Set ℕ} : IsTrans (NOM S) GE.ge where
  trans _ _ _ h1 h2 := Nat.le_trans h2 h1

/-- Strict `>` on `NOM S` decomposes as `≥` together with `≠`. -/
theorem NOM.gt_iff_ge_and_ne {S : Set ℕ} {a b : NOM S} : a > b ↔ (a ≥ b ∧ a ≠ b) := by
  change (b.letter : ℕ) < (a.letter : ℕ) ↔ ((b.letter : ℕ) ≤ (a.letter : ℕ) ∧ a ≠ b)
  rw [Nat.lt_iff_le_and_ne, ne_eq, ne_eq, NOM_eq', Subtype.ext_iff]

/-- Formulas of hybrid logic $L(\forall)$ parameterized by nominal set `N : Set ℕ`. -/
inductive Form (N : Set ℕ) where
  /-- Falsum `⊥`. -/
  | bttm : Form N
  /-- Propositional symbol `p`. -/
  | prop : PROP → Form N
  /-- State variable `x`. -/
  | svar : SVAR → Form N
  /-- Nominal `i`. -/
  | nom : NOM N → Form N
  /-- Material implication `φ ⟶ ψ`. -/
  | impl : Form N → Form N → Form N
  /-- Necessity modality `□ φ`. -/
  | box : Form N → Form N
  /-- Satisfaction-style universal binder `∀ x, φ`. -/
  | bind : SVAR → Form N → Form N
  deriving DecidableEq

/-- Structural depth of a formula (with `bind` weighted `+ 2` so `ex x, φ` has greater depth than
`φ`). -/
def Form.depth {N : Set ℕ} : Form N → ℕ
  | .impl φ ψ => 1 + Form.depth φ + Form.depth ψ
  | .box φ => 1 + Form.depth φ
  | .bind _ φ => 2 + Form.depth φ
  | _ => 0

/-- Depth of falsum is `0`. -/
@[simp] theorem Form.depth_bttm {N : Set ℕ} : (Form.bttm : Form N).depth = 0 := rfl
/-- Depth of a propositional atom is `0`. -/
@[simp] theorem Form.depth_prop {N : Set ℕ} (p : PROP) : (Form.prop p : Form N).depth = 0 := rfl
/-- Depth of a state variable atom is `0`. -/
@[simp] theorem Form.depth_svar {N : Set ℕ} (x : SVAR) : (Form.svar x : Form N).depth = 0 := rfl
/-- Depth of a nominal atom is `0`. -/
@[simp] theorem Form.depth_nom {N : Set ℕ} (i : NOM N) : (Form.nom i : Form N).depth = 0 := rfl
/-- Depth of an implication `φ.impl ψ`. -/
@[simp] theorem Form.depth_impl {N : Set ℕ} (φ ψ : Form N) :
    (Form.impl φ ψ).depth = 1 + φ.depth + ψ.depth := rfl
/-- Depth of a box formula `φ.box`. -/
@[simp] theorem Form.depth_box {N : Set ℕ} (φ : Form N) : (Form.box φ).depth = 1 + φ.depth := rfl
/-- Depth of a binder formula `Form.bind x φ`. -/
@[simp] theorem Form.depth_bind {N : Set ℕ} (x : SVAR) (φ : Form N) :
    (Form.bind x φ).depth = 2 + φ.depth := rfl

/-- Left subformula of an implication has strictly smaller depth. -/
theorem sub_depth_impl_l {N : Set ℕ} (φ ψ : Form N) : φ.depth < (Form.impl φ ψ).depth := by
  simp only [Form.depth_impl]; omega

/-- Right subformula of an implication has strictly smaller depth. -/
theorem sub_depth_impl_r {N : Set ℕ} (φ ψ : Form N) : ψ.depth < (Form.impl φ ψ).depth := by
  simp only [Form.depth_impl]; omega

/-- Body of a box formula has strictly smaller depth. -/
theorem sub_depth_box {N : Set ℕ} (φ : Form N) : φ.depth < (Form.box φ).depth := by
  simp only [Form.depth_box]; omega

/-- Body of a universal binder formula has strictly smaller depth. -/
theorem sub_depth_bind {N : Set ℕ} (x : SVAR) (φ : Form N) : φ.depth < (Form.bind x φ).depth := by
  simp only [Form.depth_bind]; omega

/-- `Form N` is inhabited by falsum. -/
instance instNonemptyForm {N : Set ℕ} : Nonempty (Form N) := ⟨Form.bttm⟩

/-- Defined negation `∼φ := φ ⟶ ⊥`. -/
def Form.neg {N : Set ℕ} : Form N → Form N := fun φ ↦ Form.impl φ Form.bttm

/-- Defined conjunction `φ ⋀ ψ := ∼(φ ⟶ ∼ψ)`. -/
def Form.conj {N : Set ℕ} : Form N → Form N → Form N :=
  fun φ ψ ↦ Form.neg (Form.impl φ (Form.neg ψ))

/-- Defined biconditional `φ ⟷ ψ := (φ ⟶ ψ) ⋀ (ψ ⟶ φ)`. -/
def Form.iff {N : Set ℕ} : Form N → Form N → Form N :=
  fun φ ψ ↦ Form.conj (Form.impl φ ψ) (Form.impl ψ φ)

/-- Defined disjunction `φ ⋁ ψ := ∼φ ⟶ ψ`. -/
def Form.disj {N : Set ℕ} : Form N → Form N → Form N := fun φ ψ ↦ Form.impl (Form.neg φ) ψ

/-- Defined possibility modality `◇ φ := ∼□(∼φ)`. -/
def Form.diamond {N : Set ℕ} : Form N → Form N := fun φ ↦ Form.neg (Form.box (Form.neg φ))

/-- Defined existential binder `∃ x, φ := ∼∀ x, ∼φ`. -/
@[match_pattern]
def Form.bind_dual {N : Set ℕ} : SVAR → Form N → Form N :=
  fun x φ ↦ Form.neg (Form.bind x (Form.neg φ))

/-- Definitional expansion of `Form.neg`. -/
lemma Form.neg_def {N : Set ℕ} (φ : Form N) : φ.neg = Form.impl φ Form.bttm := rfl
/-- Definitional expansion of `Form.conj`. -/
lemma Form.conj_def {N : Set ℕ} (φ ψ : Form N) :
    φ.conj ψ = Form.neg (Form.impl φ (Form.neg ψ)) := rfl
/-- Definitional expansion of `Form.iff`. -/
lemma Form.iff_def {N : Set ℕ} (φ ψ : Form N) :
    φ.iff ψ = Form.conj (Form.impl φ ψ) (Form.impl ψ φ) := rfl
/-- Definitional expansion of `Form.disj`. -/
lemma Form.disj_def {N : Set ℕ} (φ ψ : Form N) : φ.disj ψ = Form.impl (Form.neg φ) ψ := rfl
/-- Definitional expansion of `Form.diamond`. -/
lemma Form.diamond_def {N : Set ℕ} (φ : Form N) :
    φ.diamond = Form.neg (Form.box (Form.neg φ)) := rfl
/-- Definitional expansion of `Form.bind_dual`. -/
lemma Form.bind_dual_def {N : Set ℕ} (x : SVAR) (φ : Form N) :
    Form.bind_dual x φ = Form.neg (Form.bind x (Form.neg φ)) := rfl

/-- Coercion from propositional symbols to formulas. -/
instance instCoePROPForm {N : Set ℕ} : Coe PROP (Form N) := ⟨Form.prop⟩

/-- Coercion from state variables to formulas. -/
instance instCoeSVARForm {N : Set ℕ} : Coe SVAR (Form N) := ⟨Form.svar⟩

/-- Coercion from nominals to formulas. -/
instance instCoeNOMForm {N : Set ℕ} : Coe (NOM N) (Form N) := ⟨Form.nom⟩

/-- Implication notation `φ ⟶ ψ`. -/
scoped infixr:60 " ⟶ " => Form.impl
/-- Conjunction notation `φ ⋀ ψ`. -/
scoped infixl:65 " ⋀ " => Form.conj
/-- Disjunction notation `φ ⋁ ψ`. -/
scoped infixl:65 " ⋁ " => Form.disj
/-- Necessity prefix notation `□ φ`. -/
scoped prefix:100 "□" => Form.box
/-- Possibility prefix notation `◇ φ`. -/
scoped prefix:100 "◇ " => Form.diamond
/-- Universal binder notation `all x, φ`. -/
scoped notation:120 "all " x ", " φ => Form.bind x φ
/-- Existential binder notation `ex x, φ`. -/
scoped notation:120 "ex " x ", " φ => Form.bind_dual x φ
/-- Negation prefix notation `∼φ`. -/
scoped prefix:170 "∼" => Form.neg
/-- Biconditional notation `φ ⟷ ψ`. -/
scoped infixr:60 " ⟷ " => Form.iff
/-- Falsum notation `⊥`. -/
scoped notation "⊥" => Form.bttm

/-- Finite conjunction of a list of formulas drawn from a set `Γ : Set (Form N)`. -/
def conjunction {N : Set ℕ} (Γ : Set (Form N)) (L : List Γ) : Form N :=
  match L with
  | [] => ⊥ ⟶ ⊥
  | h :: t => h.val ⋀ conjunction Γ t

/-- Empty-list conjunction is `⊥ ⟶ ⊥`. -/
@[simp] theorem conjunction_nil {N : Set ℕ} (Γ : Set (Form N)) :
    conjunction Γ [] = (⊥ ⟶ ⊥) := rfl
/-- Cons clause for `conjunction`. -/
@[simp] theorem conjunction_cons {N : Set ℕ} (Γ : Set (Form N)) (h : Γ) (t : List Γ) :
    conjunction Γ (h :: t) = (h.val ⋀ conjunction Γ t) := rfl

/-- Strict upper bound for state variable indices occurring in a formula. -/
def Form.new_var {N : Set ℕ} : Form N → SVAR
  | .svar x => x + 1
  | .impl ψ χ => max (ψ.new_var) (χ.new_var)
  | .box ψ => ψ.new_var
  | .bind x ψ => max (x + 1) (ψ.new_var)
  | _ => ⟨0⟩

@[simp] theorem Form.new_var_bttm {N : Set ℕ} : (Form.bttm : Form N).new_var = ⟨0⟩ := rfl
@[simp] theorem Form.new_var_prop {N : Set ℕ} (p : PROP) :
    (Form.prop p : Form N).new_var = ⟨0⟩ := rfl
@[simp] theorem Form.new_var_svar {N : Set ℕ} (x : SVAR) :
    (Form.svar x : Form N).new_var = x + 1 := rfl
@[simp] theorem Form.new_var_nom {N : Set ℕ} (i : NOM N) :
    (Form.nom i : Form N).new_var = ⟨0⟩ := rfl
@[simp] theorem Form.new_var_impl {N : Set ℕ} (ψ χ : Form N) :
    (ψ ⟶ χ).new_var = max ψ.new_var χ.new_var := rfl
@[simp] theorem Form.new_var_box {N : Set ℕ} (ψ : Form N) : (□ ψ).new_var = ψ.new_var := rfl
@[simp] theorem Form.new_var_bind {N : Set ℕ} (x : SVAR) (ψ : Form N) :
    (all x, ψ).new_var = max (x + 1) ψ.new_var := rfl

/-- Strict upper bound for nominal indices occurring in a `TotalSet` formula. -/
def Form.new_nom : Form TotalSet → NOM TotalSet
  | .nom i => i + 1
  | .impl ψ χ => max (ψ.new_nom) (χ.new_nom)
  | .box ψ => ψ.new_nom
  | .bind _ ψ => ψ.new_nom
  | _ => ⟨0, trivial⟩

@[simp] theorem Form.new_nom_bttm : (Form.bttm : Form TotalSet).new_nom = ⟨0, trivial⟩ := rfl
@[simp] theorem Form.new_nom_prop (p : PROP) :
    (Form.prop p : Form TotalSet).new_nom = ⟨0, trivial⟩ := rfl
@[simp] theorem Form.new_nom_svar (x : SVAR) :
    (Form.svar x : Form TotalSet).new_nom = ⟨0, trivial⟩ := rfl
@[simp] theorem Form.new_nom_nom (i : NOM TotalSet) :
    (Form.nom i : Form TotalSet).new_nom = i + 1 := rfl
@[simp] theorem Form.new_nom_impl (ψ χ : Form TotalSet) :
    (ψ ⟶ χ).new_nom = max ψ.new_nom χ.new_nom := rfl
@[simp] theorem Form.new_nom_box (ψ : Form TotalSet) : (□ ψ).new_nom = ψ.new_nom := rfl
@[simp] theorem Form.new_nom_bind (x : SVAR) (ψ : Form TotalSet) :
    (all x, ψ).new_nom = ψ.new_nom := rfl

end Basics

section Substitutions

/-- Boolean predicate checking whether state variable `x` occurs anywhere in `φ`. -/
def occurs {N : Set ℕ} (x : SVAR) (φ : Form N) : Bool :=
  match φ with
  | Form.bttm => false
  | Form.prop _ => false
  | Form.svar y => x == y
  | Form.nom _ => false
  | Form.impl φ ψ => (occurs x φ) || (occurs x ψ)
  | Form.box φ => occurs x φ
  | Form.bind _ φ => occurs x φ

@[simp] theorem occurs_bttm {N : Set ℕ} (x : SVAR) : occurs x (Form.bttm : Form N) = false := rfl
@[simp] theorem occurs_prop {N : Set ℕ} (x : SVAR) (p : PROP) :
    occurs x (Form.prop p : Form N) = false := rfl
@[simp] theorem occurs_svar {N : Set ℕ} (x y : SVAR) :
    occurs x (Form.svar y : Form N) = (x == y) := rfl
@[simp] theorem occurs_nom {N : Set ℕ} (x : SVAR) (i : NOM N) :
    occurs x (Form.nom i : Form N) = false := rfl
@[simp] theorem occurs_impl {N : Set ℕ} (x : SVAR) (φ ψ : Form N) :
    occurs x (φ ⟶ ψ) = (occurs x φ || occurs x ψ) := rfl
@[simp] theorem occurs_box {N : Set ℕ} (x : SVAR) (φ : Form N) :
    occurs x (□ φ) = occurs x φ := rfl
@[simp] theorem occurs_bind {N : Set ℕ} (x y : SVAR) (φ : Form N) :
    occurs x (all y, φ) = occurs x φ := rfl

/-- Boolean predicate checking whether state variable `x` occurs free in `φ`. -/
def is_free {N : Set ℕ} (x : SVAR) (φ : Form N) : Bool :=
  match φ with
  | Form.bttm => false
  | Form.prop _ => false
  | Form.svar y => x == y
  | Form.nom _ => false
  | Form.impl φ ψ => (is_free x φ) || (is_free x ψ)
  | Form.box φ => is_free x φ
  | Form.bind y φ => (y != x) && (is_free x φ)

@[simp] theorem is_free_bttm {N : Set ℕ} (x : SVAR) :
    is_free x (Form.bttm : Form N) = false := rfl
@[simp] theorem is_free_prop {N : Set ℕ} (x : SVAR) (p : PROP) :
    is_free x (Form.prop p : Form N) = false := rfl
@[simp] theorem is_free_svar {N : Set ℕ} (x y : SVAR) :
    is_free x (Form.svar y : Form N) = (x == y) := rfl
@[simp] theorem is_free_nom {N : Set ℕ} (x : SVAR) (i : NOM N) :
    is_free x (Form.nom i : Form N) = false := rfl
@[simp] theorem is_free_impl {N : Set ℕ} (x : SVAR) (φ ψ : Form N) :
    is_free x (φ ⟶ ψ) = (is_free x φ || is_free x ψ) := rfl
@[simp] theorem is_free_box {N : Set ℕ} (x : SVAR) (φ : Form N) :
    is_free x (□ φ) = is_free x φ := rfl
@[simp] theorem is_free_bind {N : Set ℕ} (x y : SVAR) (φ : Form N) :
    is_free x (all y, φ) = ((y != x) && is_free x φ) := rfl

/-- Boolean predicate checking whether `x` occurs only bound in `φ`. -/
def is_bound {N : Set ℕ} (x : SVAR) (φ : Form N) : Bool := (occurs x φ) && !(is_free x φ)

/-- Substitute state variable `s` for every free occurrence of `x` in `φ`. -/
def subst_svar {N : Set ℕ} (φ : Form N) (s : SVAR) (x : SVAR) : Form N :=
  match φ with
  | Form.bttm => φ
  | Form.prop _ => φ
  | Form.svar y => if x = y then s else y
  | Form.nom _ => φ
  | Form.impl φ ψ => (subst_svar φ s x) ⟶ (subst_svar ψ s x)
  | Form.box φ => □ (subst_svar φ s x)
  | Form.bind y φ => if x = y then Form.bind y φ else Form.bind y (subst_svar φ s x)

/-- Substitute nominal `s` for every free occurrence of state variable `x` in `φ`. -/
def subst_nom {N : Set ℕ} (φ : Form N) (s : NOM N) (x : SVAR) : Form N :=
  match φ with
  | Form.bttm => φ
  | Form.prop _ => φ
  | Form.svar y => if x = y then s else y
  | Form.nom _ => φ
  | Form.impl φ ψ => (subst_nom φ s x) ⟶ (subst_nom ψ s x)
  | Form.box φ => □ (subst_nom φ s x)
  | Form.bind y φ => if x = y then Form.bind y φ else Form.bind y (subst_nom φ s x)

/-- Boolean predicate checking that `y` is capture-free for `x` in `φ`. -/
def is_substable {N : Set ℕ} (φ : Form N) (y : SVAR) (x : SVAR) : Bool :=
  match φ with
  | Form.bttm => true
  | Form.prop _ => true
  | Form.svar _ => true
  | Form.nom _ => true
  | Form.impl φ ψ => (is_substable φ y x) && (is_substable ψ y x)
  | Form.box φ => is_substable φ y x
  | Form.bind z φ =>
      if is_free x φ == false then true
      else z != y && is_substable φ y x

/-- Substitution notation `φ[s // x]` for state variables. -/
scoped notation:150 φ "[" s "//" x "]" => subst_svar φ s x
/-- Substitution notation `φ[s // x]` for nominals replacing state variables. -/
scoped notation:150 φ "[" s "//" x "]" => subst_nom φ s x

@[simp] theorem subst_svar_bttm {N : Set ℕ} (s x : SVAR) :
    (Form.bttm : Form N)[s // x] = Form.bttm := rfl
@[simp] theorem subst_svar_prop {N : Set ℕ} (p : PROP) (s x : SVAR) :
    (Form.prop p : Form N)[s // x] = Form.prop p := rfl
@[simp] theorem subst_svar_svar {N : Set ℕ} (y s x : SVAR) :
    (Form.svar y : Form N)[s // x] = if x = y then Form.svar s else Form.svar y := rfl
@[simp] theorem subst_svar_nom {N : Set ℕ} (i : NOM N) (s x : SVAR) :
    (Form.nom i : Form N)[s // x] = Form.nom i := rfl
@[simp] theorem subst_svar_impl {N : Set ℕ} (φ ψ : Form N) (s x : SVAR) :
    (φ ⟶ ψ)[s // x] = (φ[s // x] ⟶ ψ[s // x]) := rfl
@[simp] theorem subst_svar_box {N : Set ℕ} (φ : Form N) (s x : SVAR) :
    (□ φ)[s // x] = □ (φ[s // x]) := rfl
@[simp] theorem subst_svar_bind {N : Set ℕ} (y : SVAR) (φ : Form N) (s x : SVAR) :
    (all y, φ)[s // x] = if x = y then all y, φ else all y, φ[s // x] := rfl

@[simp] theorem subst_nom_bttm {N : Set ℕ} (s : NOM N) (x : SVAR) :
    (Form.bttm : Form N)[s // x] = Form.bttm := rfl
@[simp] theorem subst_nom_prop {N : Set ℕ} (p : PROP) (s : NOM N) (x : SVAR) :
    (Form.prop p : Form N)[s // x] = Form.prop p := rfl
@[simp] theorem subst_nom_svar {N : Set ℕ} (y : SVAR) (s : NOM N) (x : SVAR) :
    (Form.svar y : Form N)[s // x] = if x = y then Form.nom s else Form.svar y := rfl
@[simp] theorem subst_nom_nom {N : Set ℕ} (i s : NOM N) (x : SVAR) :
    (Form.nom i : Form N)[s // x] = Form.nom i := rfl
@[simp] theorem subst_nom_impl {N : Set ℕ} (φ ψ : Form N) (s : NOM N) (x : SVAR) :
    (φ ⟶ ψ)[s // x] = (φ[s // x] ⟶ ψ[s // x]) := rfl
@[simp] theorem subst_nom_box {N : Set ℕ} (φ : Form N) (s : NOM N) (x : SVAR) :
    (□ φ)[s // x] = □ (φ[s // x]) := rfl
@[simp] theorem subst_nom_bind {N : Set ℕ} (y : SVAR) (φ : Form N) (s : NOM N) (x : SVAR) :
    (all y, φ)[s // x] = if x = y then all y, φ else all y, φ[s // x] := rfl

@[simp] theorem is_substable_bttm {N : Set ℕ} (y x : SVAR) :
    is_substable (Form.bttm : Form N) y x = true := rfl
@[simp] theorem is_substable_prop {N : Set ℕ} (p : PROP) (y x : SVAR) :
    is_substable (Form.prop p : Form N) y x = true := rfl
@[simp] theorem is_substable_svar {N : Set ℕ} (z y x : SVAR) :
    is_substable (Form.svar z : Form N) y x = true := rfl
@[simp] theorem is_substable_nom {N : Set ℕ} (i : NOM N) (y x : SVAR) :
    is_substable (Form.nom i : Form N) y x = true := rfl
@[simp] theorem is_substable_impl {N : Set ℕ} (φ ψ : Form N) (y x : SVAR) :
    is_substable (φ ⟶ ψ) y x = (is_substable φ y x && is_substable ψ y x) := rfl
@[simp] theorem is_substable_box {N : Set ℕ} (φ : Form N) (y x : SVAR) :
    is_substable (□ φ) y x = is_substable φ y x := rfl
@[simp] theorem is_substable_bind {N : Set ℕ} (z : SVAR) (φ : Form N) (y x : SVAR) :
    is_substable (all z, φ) y x =
      (if is_free x φ == false then true else z != y && is_substable φ y x) := rfl

end Substitutions

section NominalSubstitution

/-- Globally replace nominal `j` by nominal `i` in `φ`. -/
def nom_subst_nom {N : Set ℕ} : Form N → NOM N → NOM N → Form N
  | .nom a, i, j => if a = j then i else a
  | .impl φ ψ, i, j => nom_subst_nom φ i j ⟶ nom_subst_nom ψ i j
  | .box φ, i, j => □ nom_subst_nom φ i j
  | .bind y φ, i, j => all y, nom_subst_nom φ i j
  | φ, _, _ => φ

/-- Globally replace nominal `j` by state variable `i` in `φ`. -/
def nom_subst_svar {N : Set ℕ} : Form N → SVAR → NOM N → Form N
  | .nom a, i, j => if a = j then i else a
  | .impl φ ψ, i, j => nom_subst_svar φ i j ⟶ nom_subst_svar ψ i j
  | .box φ, i, j => □ nom_subst_svar φ i j
  | .bind y φ, i, j => all y, nom_subst_svar φ i j
  | φ, _, _ => φ

/-- Nominal substitution notation `φ[i // a]` replacing a nominal by a nominal. -/
scoped notation:150 φ "[" i "//" a "]" => nom_subst_nom φ i a
/-- Nominal substitution notation `φ[i // a]` replacing a nominal by a state variable. -/
scoped notation:150 φ "[" i "//" a "]" => nom_subst_svar φ i a

@[simp] theorem nom_subst_nom_bttm {N : Set ℕ} (i j : NOM N) :
    (Form.bttm : Form N)[i // j] = Form.bttm := rfl
@[simp] theorem nom_subst_nom_prop {N : Set ℕ} (p : PROP) (i j : NOM N) :
    (Form.prop p : Form N)[i // j] = Form.prop p := rfl
@[simp] theorem nom_subst_nom_svar {N : Set ℕ} (x : SVAR) (i j : NOM N) :
    (Form.svar x : Form N)[i // j] = Form.svar x := rfl
@[simp] theorem nom_subst_nom_nom {N : Set ℕ} (a i j : NOM N) :
    (Form.nom a : Form N)[i // j] = if a = j then Form.nom i else Form.nom a := rfl
@[simp] theorem nom_subst_nom_impl {N : Set ℕ} (φ ψ : Form N) (i j : NOM N) :
    (φ ⟶ ψ)[i // j] = (φ[i // j] ⟶ ψ[i // j]) := rfl
@[simp] theorem nom_subst_nom_box {N : Set ℕ} (φ : Form N) (i j : NOM N) :
    (□ φ)[i // j] = □ (φ[i // j]) := rfl
@[simp] theorem nom_subst_nom_bind {N : Set ℕ} (y : SVAR) (φ : Form N) (i j : NOM N) :
    (all y, φ)[i // j] = all y, φ[i // j] := rfl

@[simp] theorem nom_subst_svar_bttm {N : Set ℕ} (i : SVAR) (j : NOM N) :
    (Form.bttm : Form N)[i // j] = Form.bttm := rfl
@[simp] theorem nom_subst_svar_prop {N : Set ℕ} (p : PROP) (i : SVAR) (j : NOM N) :
    (Form.prop p : Form N)[i // j] = Form.prop p := rfl
@[simp] theorem nom_subst_svar_svar {N : Set ℕ} (x i : SVAR) (j : NOM N) :
    (Form.svar x : Form N)[i // j] = Form.svar x := rfl
@[simp] theorem nom_subst_svar_nom {N : Set ℕ} (a : NOM N) (i : SVAR) (j : NOM N) :
    (Form.nom a : Form N)[i // j] = if a = j then Form.svar i else Form.nom a := rfl
@[simp] theorem nom_subst_svar_impl {N : Set ℕ} (φ ψ : Form N) (i : SVAR) (j : NOM N) :
    (φ ⟶ ψ)[i // j] = (φ[i // j] ⟶ ψ[i // j]) := rfl
@[simp] theorem nom_subst_svar_box {N : Set ℕ} (φ : Form N) (i : SVAR) (j : NOM N) :
    (□ φ)[i // j] = □ (φ[i // j]) := rfl
@[simp] theorem nom_subst_svar_bind {N : Set ℕ} (y : SVAR) (φ : Form N) (i : SVAR) (j : NOM N) :
    (all y, φ)[i // j] = all y, φ[i // j] := rfl

/-- Boolean predicate checking whether nominal `i` occurs in `φ`. -/
def nom_occurs {N : Set ℕ} : NOM N → Form N → Bool
  | i, .nom j => i == j
  | i, .impl ψ χ => (nom_occurs i ψ) || (nom_occurs i χ)
  | i, .box ψ => nom_occurs i ψ
  | i, .bind _ ψ => nom_occurs i ψ
  | _, _ => false

@[simp] theorem nom_occurs_bttm {N : Set ℕ} (i : NOM N) :
    nom_occurs i (Form.bttm : Form N) = false := rfl
@[simp] theorem nom_occurs_prop {N : Set ℕ} (i : NOM N) (p : PROP) :
    nom_occurs i (Form.prop p : Form N) = false := rfl
@[simp] theorem nom_occurs_svar {N : Set ℕ} (i : NOM N) (x : SVAR) :
    nom_occurs i (Form.svar x : Form N) = false := rfl
@[simp] theorem nom_occurs_nom {N : Set ℕ} (i j : NOM N) :
    nom_occurs i (Form.nom j : Form N) = (i == j) := rfl
@[simp] theorem nom_occurs_impl {N : Set ℕ} (i : NOM N) (ψ χ : Form N) :
    nom_occurs i (ψ ⟶ χ) = (nom_occurs i ψ || nom_occurs i χ) := rfl
@[simp] theorem nom_occurs_box {N : Set ℕ} (i : NOM N) (ψ : Form N) :
    nom_occurs i (□ ψ) = nom_occurs i ψ := rfl
@[simp] theorem nom_occurs_bind {N : Set ℕ} (i : NOM N) (x : SVAR) (ψ : Form N) :
    nom_occurs i (all x, ψ) = nom_occurs i ψ := rfl

/-- Freshness of nominal `i` with respect to every formula in a set `Γ`. -/
def all_nocc {N : Set ℕ} (i : NOM N) (Γ : Set (Form N)) : Prop :=
  ∀ φ : Form N, φ ∈ Γ → nom_occurs i φ = false

/-- Definitional expansion of `all_nocc`. -/
lemma all_nocc_def {N : Set ℕ} (i : NOM N) (Γ : Set (Form N)) :
    all_nocc i Γ = ∀ φ : Form N, φ ∈ Γ → nom_occurs i φ = false := rfl

/-- Unfolding lemma for `all_nocc`. -/
lemma all_nocc_iff {N : Set ℕ} {i : NOM N} {Γ : Set (Form N)} :
    all_nocc i Γ ↔ ∀ φ : Form N, φ ∈ Γ → nom_occurs i φ = false := Iff.rfl

/-- Nominal occurrence distributes over conjunction. -/
theorem nom_occurs_conj {N : Set ℕ} {i : NOM N} {φ ψ : Form N} :
    nom_occurs i (φ ⋀ ψ) = (nom_occurs i φ || nom_occurs i ψ) := by
  rw [Form.conj_def, Form.neg_def, Form.neg_def]
  simp only [nom_occurs_impl, nom_occurs_bttm, Bool.or_false]

/-- A nominal fresh for `Γ` does not occur in any finite conjunction from `Γ`. -/
theorem all_noc_conj {N : Set ℕ} {i : NOM N} {Γ : Set (Form N)} (h : all_nocc i Γ)
    (L : List Γ) : nom_occurs i (conjunction Γ L) = false := by
  induction L with
  | nil => simp [conjunction_nil, nom_occurs_impl, nom_occurs_bttm]
  | cons head tail ih =>
      have hd : nom_occurs i head.val = false := h head head.2
      rw [conjunction_cons, nom_occurs_conj, hd, ih]
      rfl

/-- Simultaneous iterated substitution along parallel lists of new and old nominals. -/
def Form.bulk_subst {N : Set ℕ} : Form N → List (NOM N) → List (NOM N) → Form N
  | φ, h₁ :: t₁, h₂ :: t₂ => bulk_subst (φ[h₁ // h₂]) t₁ t₂
  | φ, _, [] => φ
  | φ, [], _ => φ

@[simp] theorem Form.bulk_subst_nil_left {N : Set ℕ} (φ : Form N) (l : List (NOM N)) :
    φ.bulk_subst [] l = φ := by cases l <;> rfl
@[simp] theorem Form.bulk_subst_nil_right {N : Set ℕ} (φ : Form N) (l : List (NOM N)) :
    φ.bulk_subst l [] = φ := by cases l <;> rfl
@[simp] theorem Form.bulk_subst_cons {N : Set ℕ} (φ : Form N) (h₁ h₂ : NOM N)
    (t₁ t₂ : List (NOM N)) :
    φ.bulk_subst (h₁ :: t₁) (h₂ :: t₂) = (φ[h₁ // h₂]).bulk_subst t₁ t₂ := rfl

/-- Sorted, deduplicated descending list of nominals occurring in `φ`. -/
def Form.list_noms {N : Set ℕ} : Form N → List (NOM N)
  | .nom i => [i]
  | .impl φ ψ => (List.merge φ.list_noms ψ.list_noms (GE.ge · ·)).dedup
  | .box φ => φ.list_noms
  | .bind _ φ => φ.list_noms
  | _ => []

@[simp] theorem Form.list_noms_bttm {N : Set ℕ} : (Form.bttm : Form N).list_noms = [] := rfl
@[simp] theorem Form.list_noms_prop {N : Set ℕ} (p : PROP) :
    (Form.prop p : Form N).list_noms = [] := rfl
@[simp] theorem Form.list_noms_svar {N : Set ℕ} (x : SVAR) :
    (Form.svar x : Form N).list_noms = [] := rfl
@[simp] theorem Form.list_noms_nom {N : Set ℕ} (i : NOM N) :
    (Form.nom i : Form N).list_noms = [i] := rfl
@[simp] theorem Form.list_noms_impl {N : Set ℕ} (φ ψ : Form N) :
    (φ ⟶ ψ).list_noms = (List.merge φ.list_noms ψ.list_noms (GE.ge · ·)).dedup := rfl
@[simp] theorem Form.list_noms_box {N : Set ℕ} (φ : Form N) :
    (□ φ).list_noms = φ.list_noms := rfl
@[simp] theorem Form.list_noms_bind {N : Set ℕ} (x : SVAR) (φ : Form N) :
    (all x, φ).list_noms = φ.list_noms := rfl

end NominalSubstitution

section IteratedModalities

/-- `n`-fold iterated necessity prefix `□^n φ`. -/
def iterate_nec {N : Set ℕ} : Nat → Form N → Form N
  | 0, φ => φ
  | n + 1, φ => □ (iterate_nec n φ)

/-- Zero-fold iterated necessity is the identity. -/
@[simp] theorem iterate_nec_zero {N : Set ℕ} (φ : Form N) : iterate_nec 0 φ = φ := rfl
/-- Successor step of iterated necessity adds an outer `□`. -/
@[simp] theorem iterate_nec_step {N : Set ℕ} (n : Nat) (φ : Form N) :
    iterate_nec (n + 1) φ = □ (iterate_nec n φ) := rfl

/-- Single necessity equals `iterate_nec 1`. -/
theorem iter_nec_one {N : Set ℕ} {φ : Form N} : □ φ = iterate_nec 1 φ := rfl

/-- One necessity commutes with `iterate_nec m`. -/
theorem iter_nec_one_m_comm {N : Set ℕ} {m : Nat} {φ : Form N} :
    iterate_nec 1 (iterate_nec m φ) = iterate_nec m (iterate_nec 1 φ) := by
  induction m with
  | zero => simp
  | succ n ih =>
      simp only [iterate_nec_step] at ih ⊢
      exact congrArg Form.box ih

/-- Composition identity for `iterate_nec (m + 1)`. -/
theorem iter_nec_compose {N : Set ℕ} {m : Nat} {φ : Form N} :
    iterate_nec (m + 1) φ = iterate_nec m (iterate_nec 1 φ) := by
  rw [iterate_nec_step, iter_nec_one, iter_nec_one_m_comm]

/-- Peeling one box from the inside of `iterate_nec (m + 1) φ`. -/
theorem iter_nec_succ {N : Set ℕ} {m : Nat} {φ : Form N} :
    iterate_nec (m + 1) φ = iterate_nec m (□ φ) := by
  rw [iter_nec_one, iter_nec_compose]

/-- `n`-fold iterated possibility prefix `◇^n φ`. -/
def iterate_pos {N : Set ℕ} : Nat → Form N → Form N
  | 0, φ => φ
  | n + 1, φ => ◇ (iterate_pos n φ)

/-- Zero-fold iterated possibility is the identity. -/
@[simp] theorem iterate_pos_zero {N : Set ℕ} (φ : Form N) : iterate_pos 0 φ = φ := rfl
/-- Successor step of iterated possibility adds an outer `◇`. -/
@[simp] theorem iterate_pos_step {N : Set ℕ} (n : Nat) (φ : Form N) :
    iterate_pos (n + 1) φ = ◇ (iterate_pos n φ) := rfl

/-- Single possibility equals `iterate_pos 1`. -/
theorem iter_pos_one {N : Set ℕ} {φ : Form N} : ◇ φ = iterate_pos 1 φ := rfl

/-- One possibility commutes with `iterate_pos m`. -/
theorem iter_pos_one_m_comm {N : Set ℕ} {m : Nat} {φ : Form N} :
    iterate_pos 1 (iterate_pos m φ) = iterate_pos m (iterate_pos 1 φ) := by
  induction m with
  | zero => simp
  | succ n ih =>
      simp only [iterate_pos_step] at ih ⊢
      exact congrArg Form.diamond ih

/-- Composition identity for `iterate_pos (m + 1)`. -/
theorem iter_pos_compose {N : Set ℕ} {m : Nat} {φ : Form N} :
    iterate_pos (m + 1) φ = iterate_pos m (iterate_pos 1 φ) := by
  rw [iterate_pos_step, iter_pos_one, iter_pos_one_m_comm]

/-- Peeling one diamond from the inside of `iterate_pos (m + 1) φ`. -/
theorem iter_pos_succ {N : Set ℕ} {m : Nat} {φ : Form N} :
    iterate_pos (m + 1) φ = iterate_pos m (◇ φ) := by
  rw [iter_pos_one, iter_pos_compose]

end IteratedModalities

/-- Body of an existential binder has strictly smaller depth. -/
theorem ex_depth {N : Set ℕ} {φ : Form N} {x : SVAR} : Form.depth φ < Form.depth (ex x, φ) := by
  rw [Form.bind_dual_def, Form.neg_def, Form.neg_def]
  simp only [Form.depth_impl, Form.depth_bind, Form.depth_bttm]
  omega

end Papers.arxiv_2606_19761
