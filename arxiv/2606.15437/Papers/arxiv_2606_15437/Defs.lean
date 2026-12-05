module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran,
   "GPU-Accelerated Search and Certification of Bounded Indistinguishability in Finite Kripke
   Semantics", arXiv:2606.15437, https://arxiv.org/abs/2606.15437. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Logics.Modal.Denotation
public import Cslib.Logics.Modal.Unimodal.Basic
public import Cslib.Logics.Modal.Unimodal.Cube
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap

/-! # Core Definitions for Bounded Indistinguishability in Finite Kripke Semantics

This module defines the nine-constructor unimodal formula syntax, Kripke frames and models,
the four frame classes `K`, `T`, `S4`, and `S5`, and the exact semantic bridge to
`Cslib.Logic.Modal.Unimodal` (`Cslib.Logics.Modal.Unimodal.Basic` and `Cube`), following
Section 2 (`sec:prelim`, `main.tex:235-270`) of `arXiv:2606.15437`.

## Main definitions

* `Papers.arxiv_2606_15437.ModalFormula`: unimodal formulas with explicit `⊤`, `⊥`, atoms,
  Boolean connectives (`¬`, `∧`, `∨`, `→`), and modalities (`□`, `◇`).
* `Papers.arxiv_2606_15437.ModalFormula.toCslib`: canonical translation into
  `Cslib.Logic.Modal.Unimodal.Proposition`.
* `Papers.arxiv_2606_15437.FrameClass`: the four frame classes `K`, `T`, `S4`, `S5`.
* `Papers.arxiv_2606_15437.FinFrame`, `Papers.arxiv_2606_15437.FinModel`: finite Kripke
  frames and models on `Fin n`, bridged to `Cslib.Frame` and `Cslib.Logic.Modal.Unimodal.Model`.

## Main results

* `Papers.arxiv_2606_15437.satisfies_iff_cslib`: satisfaction agrees identically with
  `Cslib.Logic.Modal.Satisfies` under `toCslib`.
* `Papers.arxiv_2606_15437.frameClass_strict_chain`: strict inclusions
  `S5 ⊂neq S4 ⊂neq T ⊂neq K` and validity monotonicity (`main.tex:252-254`).
-/

public section

namespace Papers.arxiv_2606_15437

universe u v

open Cslib Cslib.Logic.Modal
open scoped Cslib.Logic.Modal.Proposition Cslib.Logic.Modal.Satisfies Cslib.Logic.InferenceSystem

/-! ### Unimodal Formula Syntax -/

/-- Unimodal formulas over propositional atoms `Atom` with the nine explicit constructors of
Section 2 (`main.tex:238-241`): `⊤`, `⊥`, `p_i`, `¬`, `∧`, `∨`, `→`, `□`, `◇`. -/
inductive ModalFormula (Atom : Type u) : Type u where
  /-- Logical truth `⊤`. -/
  | top
  /-- Logical falsehood `⊥`. -/
  | bot
  /-- Atomic proposition `p_i`. -/
  | atom (p : Atom)
  /-- Negation `¬φ`. -/
  | not (φ : ModalFormula Atom)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : ModalFormula Atom)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : ModalFormula Atom)
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : ModalFormula Atom)
  /-- Necessity `□φ`. -/
  | box (φ : ModalFormula Atom)
  /-- Possibility `◇φ`. -/
  | dia (φ : ModalFormula Atom)
  deriving DecidableEq

namespace ModalFormula

variable {Atom Atom' : Type*}

/-- Biconditional abbreviation `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose]
def iff (φ ψ : ModalFormula Atom) : ModalFormula Atom :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Node count `|φ|` of a modal formula (`main.tex:241`). -/
@[expose]
def nodeCount : ModalFormula Atom → ℕ
  | .top => 1
  | .bot => 1
  | .atom _ => 1
  | .not φ => 1 + φ.nodeCount
  | .and φ ψ => 1 + φ.nodeCount + ψ.nodeCount
  | .or φ ψ => 1 + φ.nodeCount + ψ.nodeCount
  | .imp φ ψ => 1 + φ.nodeCount + ψ.nodeCount
  | .box φ => 1 + φ.nodeCount
  | .dia φ => 1 + φ.nodeCount

/-- Number of modal operator nodes (`□` and `◇`) in a formula (`main.tex:318`). -/
@[expose]
def modalCount : ModalFormula Atom → ℕ
  | .top => 0
  | .bot => 0
  | .atom _ => 0
  | .not φ => φ.modalCount
  | .and φ ψ => φ.modalCount + ψ.modalCount
  | .or φ ψ => φ.modalCount + ψ.modalCount
  | .imp φ ψ => φ.modalCount + ψ.modalCount
  | .box φ => 1 + φ.modalCount
  | .dia φ => 1 + φ.modalCount

/-- Whether a formula is constant-free (contains neither `⊤` nor `⊥`, `main.tex:493`). -/
@[expose]
def isConstantFree : ModalFormula Atom → Bool
  | .top => false
  | .bot => false
  | .atom _ => true
  | .not φ => φ.isConstantFree
  | .and φ ψ => φ.isConstantFree && ψ.isConstantFree
  | .or φ ψ => φ.isConstantFree && ψ.isConstantFree
  | .imp φ ψ => φ.isConstantFree && ψ.isConstantFree
  | .box φ => φ.isConstantFree
  | .dia φ => φ.isConstantFree

/-- Rename propositional atoms along a function `f : Atom → Atom'`. -/
@[expose]
def map (f : Atom → Atom') : ModalFormula Atom → ModalFormula Atom'
  | .top => .top
  | .bot => .bot
  | .atom p => .atom (f p)
  | .not φ => .not (φ.map f)
  | .and φ ψ => .and (φ.map f) (ψ.map f)
  | .or φ ψ => .or (φ.map f) (ψ.map f)
  | .imp φ ψ => .imp (φ.map f) (ψ.map f)
  | .box φ => .box (φ.map f)
  | .dia φ => .dia (φ.map f)

/-- Set of subformulas `Sub(φ)` (`main.tex:241`). -/
@[expose]
def subformulas [DecidableEq Atom] : ModalFormula Atom → Finset (ModalFormula Atom)
  | .top => {.top}
  | .bot => {.bot}
  | .atom p => {.atom p}
  | .not φ => insert (.not φ) φ.subformulas
  | .and φ ψ => insert (.and φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .or φ ψ => insert (.or φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .imp φ ψ => insert (.imp φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .box φ => insert (.box φ) φ.subformulas
  | .dia φ => insert (.dia φ) φ.subformulas

@[simp] theorem nodeCount_top : (top : ModalFormula Atom).nodeCount = 1 := rfl
@[simp] theorem nodeCount_bot : (bot : ModalFormula Atom).nodeCount = 1 := rfl
@[simp] theorem nodeCount_atom (p : Atom) : (atom p).nodeCount = 1 := rfl
@[simp] theorem nodeCount_not (φ : ModalFormula Atom) :
    (not φ).nodeCount = 1 + φ.nodeCount := rfl
@[simp] theorem nodeCount_and (φ ψ : ModalFormula Atom) :
    (and φ ψ).nodeCount = 1 + φ.nodeCount + ψ.nodeCount := rfl
@[simp] theorem nodeCount_or (φ ψ : ModalFormula Atom) :
    (or φ ψ).nodeCount = 1 + φ.nodeCount + ψ.nodeCount := rfl
@[simp] theorem nodeCount_imp (φ ψ : ModalFormula Atom) :
    (imp φ ψ).nodeCount = 1 + φ.nodeCount + ψ.nodeCount := rfl
@[simp] theorem nodeCount_box (φ : ModalFormula Atom) :
    (box φ).nodeCount = 1 + φ.nodeCount := rfl
@[simp] theorem nodeCount_dia (φ : ModalFormula Atom) :
    (dia φ).nodeCount = 1 + φ.nodeCount := rfl

@[simp] theorem modalCount_top : (top : ModalFormula Atom).modalCount = 0 := rfl
@[simp] theorem modalCount_bot : (bot : ModalFormula Atom).modalCount = 0 := rfl
@[simp] theorem modalCount_atom (p : Atom) : (atom p).modalCount = 0 := rfl
@[simp] theorem modalCount_not (φ : ModalFormula Atom) :
    (not φ).modalCount = φ.modalCount := rfl
@[simp] theorem modalCount_and (φ ψ : ModalFormula Atom) :
    (and φ ψ).modalCount = φ.modalCount + ψ.modalCount := rfl
@[simp] theorem modalCount_or (φ ψ : ModalFormula Atom) :
    (or φ ψ).modalCount = φ.modalCount + ψ.modalCount := rfl
@[simp] theorem modalCount_imp (φ ψ : ModalFormula Atom) :
    (imp φ ψ).modalCount = φ.modalCount + ψ.modalCount := rfl
@[simp] theorem modalCount_box (φ : ModalFormula Atom) :
    (box φ).modalCount = 1 + φ.modalCount := rfl
@[simp] theorem modalCount_dia (φ : ModalFormula Atom) :
    (dia φ).modalCount = 1 + φ.modalCount := rfl

@[simp] theorem subformulas_top [DecidableEq Atom] :
    (top : ModalFormula Atom).subformulas = {.top} := rfl
@[simp] theorem subformulas_bot [DecidableEq Atom] :
    (bot : ModalFormula Atom).subformulas = {.bot} := rfl
@[simp] theorem subformulas_atom [DecidableEq Atom] (p : Atom) :
    (atom p).subformulas = {.atom p} := rfl
@[simp] theorem subformulas_not [DecidableEq Atom] (φ : ModalFormula Atom) :
    (not φ).subformulas = insert (.not φ) φ.subformulas := rfl
@[simp] theorem subformulas_and [DecidableEq Atom] (φ ψ : ModalFormula Atom) :
    (and φ ψ).subformulas = insert (.and φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl
@[simp] theorem subformulas_or [DecidableEq Atom] (φ ψ : ModalFormula Atom) :
    (or φ ψ).subformulas = insert (.or φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl
@[simp] theorem subformulas_imp [DecidableEq Atom] (φ ψ : ModalFormula Atom) :
    (imp φ ψ).subformulas = insert (.imp φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl
@[simp] theorem subformulas_box [DecidableEq Atom] (φ : ModalFormula Atom) :
    (box φ).subformulas = insert (.box φ) φ.subformulas := rfl
@[simp] theorem subformulas_dia [DecidableEq Atom] (φ : ModalFormula Atom) :
    (dia φ).subformulas = insert (.dia φ) φ.subformulas := rfl

/-- Every formula has at least one node. -/
theorem nodeCount_pos (φ : ModalFormula Atom) : 1 ≤ φ.nodeCount := by
  cases φ <;> simp [nodeCount] <;> omega

/-- Modal node count never exceeds total node count. -/
theorem modalCount_le_nodeCount (φ : ModalFormula Atom) : φ.modalCount ≤ φ.nodeCount := by
  induction φ <;> simp only [modalCount, nodeCount] <;> omega

/-- Every formula belongs to its own subformula set. -/
@[simp]
theorem self_mem_subformulas [DecidableEq Atom] (φ : ModalFormula Atom) :
    φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

/-- Subformula sets are transitive (`ψ ∈ Sub(φ) → Sub(ψ) ⊆ Sub(φ)`). -/
theorem subformulas_subset_of_mem [DecidableEq Atom] {φ ψ : ModalFormula Atom}
    (h : ψ ∈ φ.subformulas) : ψ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | top | bot | atom _ =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.refl _
  | not φ ih | box φ ih | dia φ ih =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact (ih h).trans (Finset.subset_insert _ _)
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- Number of subformulas is bounded by node count (`|Sub(φ)| ≤ |φ|`). -/
theorem card_subformulas_le_nodeCount [DecidableEq Atom] (φ : ModalFormula Atom) :
    φ.subformulas.card ≤ φ.nodeCount := by
  induction φ with
  | top | bot | atom _ => simp [subformulas, nodeCount]
  | not φ ih | box φ ih | dia φ ih =>
    simp only [subformulas, nodeCount]
    calc (insert _ φ.subformulas).card ≤ φ.subformulas.card + 1 := Finset.card_insert_le _ _
      _ ≤ 1 + φ.nodeCount := by omega
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas, nodeCount]
    calc (insert _ (φ₁.subformulas ∪ φ₂.subformulas)).card
        ≤ (φ₁.subformulas ∪ φ₂.subformulas).card + 1 := Finset.card_insert_le _ _
      _ ≤ φ₁.subformulas.card + φ₂.subformulas.card + 1 := by
          have := Finset.card_union_le φ₁.subformulas φ₂.subformulas; omega
      _ ≤ 1 + φ₁.nodeCount + φ₂.nodeCount := by omega

/-- Subformula cardinality is positive. -/
theorem card_subformulas_pos [DecidableEq Atom] (φ : ModalFormula Atom) :
    1 ≤ φ.subformulas.card :=
  Finset.card_pos.mpr ⟨φ, self_mem_subformulas φ⟩

/-- Renaming atoms preserves node count. -/
@[simp]
theorem nodeCount_map (f : Atom → Atom') (φ : ModalFormula Atom) :
    (φ.map f).nodeCount = φ.nodeCount := by
  induction φ <;> simp [map, nodeCount, *]

/-- Renaming atoms preserves modal count. -/
@[simp]
theorem modalCount_map (f : Atom → Atom') (φ : ModalFormula Atom) :
    (φ.map f).modalCount = φ.modalCount := by
  induction φ <;> simp [map, modalCount, *]

/-- Renaming atoms preserves constant-freeness. -/
@[simp]
theorem isConstantFree_map (f : Atom → Atom') (φ : ModalFormula Atom) :
    (φ.map f).isConstantFree = φ.isConstantFree := by
  induction φ <;> simp [map, isConstantFree, *]

/-- Canonical translation from `ModalFormula` to `Cslib.Logic.Modal.Unimodal.Proposition`. -/
@[expose]
def toCslib : ModalFormula Atom → Unimodal.Proposition Atom
  | .top => ⊤
  | .bot => ⊥
  | .atom p => .atom p
  | .not φ => Cslib.Logic.HasNot.not φ.toCslib
  | .and φ ψ => Cslib.Logic.HasAnd.and φ.toCslib ψ.toCslib
  | .or φ ψ => Cslib.Logic.HasOr.or φ.toCslib ψ.toCslib
  | .imp φ ψ => Cslib.Logic.HasImp.imp φ.toCslib ψ.toCslib
  | .box φ => Cslib.Logic.HasBox.box φ.toCslib
  | .dia φ => Cslib.Logic.HasDiamond.diamond φ.toCslib

@[simp]
theorem toCslib_iff (φ ψ : ModalFormula Atom) :
    (φ.iff ψ).toCslib = Cslib.Logic.HasIff.iff φ.toCslib ψ.toCslib := rfl

end ModalFormula

/-! ### Kripke Semantics & Bridge to `Cslib.Logic.Modal.Unimodal` -/

/-- A Kripke frame `F = (W, R)` over an arbitrary world type `W` (`main.tex:242`). -/
@[ext]
structure KripkeFrame (W : Type u) : Type u where
  /-- Accessibility relation `R ⊆ W × W`. -/
  rel : W → W → Prop

/-- A Kripke model `M = (F, V)` over world type `W` and atom type `Atom` (`main.tex:243`). -/
@[ext]
structure KripkeModel (W : Type u) (Atom : Type v) : Type (max u v) extends KripkeFrame W where
  /-- Valuation `V : W → Atom → Prop`. -/
  val : W → Atom → Prop

/-- View a `KripkeFrame W` as a `Cslib.Frame W (τUnimodal Atom)`. -/
@[expose]
def KripkeFrame.toCslib {W : Type u} (Atom : Type v) (F : KripkeFrame W) :
    Cslib.Frame W (τUnimodal Atom) :=
  Cslib.Frame.ofRelation F.rel

/-- View a `KripkeModel W Atom` as a `Cslib.Logic.Modal.Unimodal.Model W Atom`. -/
@[expose]
def KripkeModel.toCslib {W : Type u} {Atom : Type v} (M : KripkeModel W Atom) :
    Unimodal.Model W Atom :=
  ⟨M.toKripkeFrame.toCslib Atom, M.val⟩

@[simp]
theorem KripkeFrame.toCslib_rel {W : Type u} (Atom : Type v) (F : KripkeFrame W) (w v : W) :
    (F.toCslib Atom).rel w v ↔ F.rel w v := Iff.rfl

@[simp]
theorem KripkeModel.toCslib_rel {W : Type u} {Atom : Type v} (M : KripkeModel W Atom) (w v : W) :
    M.toCslib.rel w v ↔ M.rel w v := Iff.rfl

/-- Standard Kripke satisfaction `M, w ⊨ φ` (`main.tex:243-248`). -/
@[expose]
def Satisfies {W : Type u} {Atom : Type v} (M : KripkeModel W Atom) (w : W) :
    ModalFormula Atom → Prop
  | .top => True
  | .bot => False
  | .atom p => M.val w p
  | .not φ => ¬Satisfies M w φ
  | .and φ ψ => Satisfies M w φ ∧ Satisfies M w ψ
  | .or φ ψ => Satisfies M w φ ∨ Satisfies M w ψ
  | .imp φ ψ => Satisfies M w φ → Satisfies M w ψ
  | .box φ => ∀ v, M.rel w v → Satisfies M v φ
  | .dia φ => ∃ v, M.rel w v ∧ Satisfies M v φ

theorem satisfies_top {W : Type u} {Atom : Type v} {M : KripkeModel W Atom} {w : W} :
    Satisfies M w .top ↔ True := Iff.rfl

theorem satisfies_bot {W : Type u} {Atom : Type v} {M : KripkeModel W Atom} {w : W} :
    Satisfies M w .bot ↔ False := Iff.rfl

theorem satisfies_atom {W : Type u} {Atom : Type v} {M : KripkeModel W Atom} {w : W} {p : Atom} :
    Satisfies M w (.atom p) ↔ M.val w p := Iff.rfl

theorem satisfies_not {W : Type u} {Atom : Type v} {M : KripkeModel W Atom} {w : W}
    {φ : ModalFormula Atom} :
    Satisfies M w (.not φ) ↔ ¬Satisfies M w φ := Iff.rfl

theorem satisfies_and {W : Type u} {Atom : Type v} {M : KripkeModel W Atom} {w : W}
    {φ ψ : ModalFormula Atom} :
    Satisfies M w (.and φ ψ) ↔ Satisfies M w φ ∧ Satisfies M w ψ := Iff.rfl

theorem satisfies_or {W : Type u} {Atom : Type v} {M : KripkeModel W Atom} {w : W}
    {φ ψ : ModalFormula Atom} :
    Satisfies M w (.or φ ψ) ↔ Satisfies M w φ ∨ Satisfies M w ψ := Iff.rfl

theorem satisfies_imp {W : Type u} {Atom : Type v} {M : KripkeModel W Atom} {w : W}
    {φ ψ : ModalFormula Atom} :
    Satisfies M w (.imp φ ψ) ↔ (Satisfies M w φ → Satisfies M w ψ) := Iff.rfl

theorem satisfies_box {W : Type u} {Atom : Type v} {M : KripkeModel W Atom} {w : W}
    {φ : ModalFormula Atom} :
    Satisfies M w (.box φ) ↔ ∀ v, M.rel w v → Satisfies M v φ := Iff.rfl

theorem satisfies_dia {W : Type u} {Atom : Type v} {M : KripkeModel W Atom} {w : W}
    {φ : ModalFormula Atom} :
    Satisfies M w (.dia φ) ↔ ∃ v, M.rel w v ∧ Satisfies M v φ := Iff.rfl

@[simp]
theorem satisfies_iff {W : Type u} {Atom : Type v} {M : KripkeModel W Atom} {w : W}
    {φ ψ : ModalFormula Atom} :
    Satisfies M w (φ.iff ψ) ↔ (Satisfies M w φ ↔ Satisfies M w ψ) := by
  simp only [ModalFormula.iff, Satisfies]
  exact iff_iff_implies_and_implies.symm

/-- Satisfaction agrees 1:1 with `Cslib.Logic.Modal.Satisfies` under `ModalFormula.toCslib`. -/
theorem satisfies_iff_cslib {W : Type u} {Atom : Type v} (M : KripkeModel W Atom)
    (w : W) (φ : ModalFormula Atom) :
    Satisfies M w φ ↔ ⇓Modal[M.toCslib, w ⊨ φ.toCslib] := by
  induction φ generalizing w with
  | top => simp [Satisfies, ModalFormula.toCslib]
  | bot => simp [Satisfies, ModalFormula.toCslib]
  | atom p => rfl
  | not φ ih =>
    simpa only [Satisfies, ModalFormula.toCslib, ih] using
      (Cslib.Logic.Modal.Satisfies.not_iff_not (m := M.toCslib) (w := w) (φ := φ.toCslib)).symm
  | and φ ψ ih₁ ih₂ =>
    simpa only [Satisfies, ModalFormula.toCslib, ih₁, ih₂] using
      (Cslib.Logic.Modal.Satisfies.and_iff_and (m := M.toCslib) (w := w)
        (φ₁ := φ.toCslib) (φ₂ := ψ.toCslib)).symm
  | or φ ψ ih₁ ih₂ =>
    simpa only [Satisfies, ModalFormula.toCslib, ih₁, ih₂] using
      (Cslib.Logic.Modal.Satisfies.or_iff_or (m := M.toCslib) (w := w)
        (φ₁ := φ.toCslib) (φ₂ := ψ.toCslib)).symm
  | imp φ ψ ih₁ ih₂ =>
    simpa only [Satisfies, ModalFormula.toCslib, ih₁, ih₂] using
      (Cslib.Logic.Modal.Satisfies.imp_iff_imp (m := M.toCslib) (w := w)
        (φ₁ := φ.toCslib) (φ₂ := ψ.toCslib)).symm
  | box φ ih =>
    simpa only [Satisfies, ModalFormula.toCslib, KripkeModel.toCslib_rel, ih] using
      (Cslib.Logic.Modal.Satisfies.box_iff_forall (m := M.toCslib) (w := w) (φ := φ.toCslib)).symm
  | dia φ ih =>
    simpa only [Satisfies, ModalFormula.toCslib, KripkeModel.toCslib_rel, ih] using
      (Cslib.Logic.Modal.Satisfies.diamond_iff_exists (m := M.toCslib) (w := w)
        (φ := φ.toCslib)).symm

/-- Truth set `⟦φ⟧^M = {w | M, w ⊨ φ}` (`main.tex:249`). -/
@[expose]
def truthSet {W : Type u} {Atom : Type v} (M : KripkeModel W Atom) (φ : ModalFormula Atom) :
    Set W :=
  {w | Satisfies M w φ}

/-- Truth sets agree identically with `Cslib.Logic.Modal.Proposition.denotation`. -/
theorem truthSet_eq_cslib_denotation {W : Type u} {Atom : Type v} (M : KripkeModel W Atom)
    (φ : ModalFormula Atom) :
    truthSet M φ = φ.toCslib.denotation M.toCslib := by
  ext w
  simp only [truthSet, Set.mem_ofPred_eq, satisfies_iff_cslib,
    Cslib.Logic.Modal.satisfies_mem_denotation]

/-- Satisfaction under atom renaming pulls back the valuation. -/
theorem satisfies_map {W : Type u} {Atom Atom' : Type*} (M : KripkeModel W Atom')
    (f : Atom → Atom') (w : W) (φ : ModalFormula Atom) :
    Satisfies M w (φ.map f) ↔ Satisfies ⟨M.toKripkeFrame, fun u p => M.val u (f p)⟩ w φ := by
  induction φ generalizing w with
  | top | bot | atom _ => rfl
  | not φ ih => simp [Satisfies, ModalFormula.map, ih]
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
    simp [Satisfies, ModalFormula.map, ih₁, ih₂]
  | box φ ih | dia φ ih =>
    simp [Satisfies, ModalFormula.map, ih]

/-- Frame validity `F ⊨ φ` (`main.tex:250`): truth set is `W` for all valuations `V`. -/
def FrameValid {W : Type u} {Atom : Type v} (F : KripkeFrame W) (φ : ModalFormula Atom) : Prop :=
  ∀ (V : W → Atom → Prop) (w : W), Satisfies ⟨F, V⟩ w φ

/-- Characterization of `FrameValid` without unfolding the definition. -/
theorem frameValid_iff {W : Type u} {Atom : Type v} {F : KripkeFrame W} {φ : ModalFormula Atom} :
    FrameValid F φ ↔ ∀ (V : W → Atom → Prop) (w : W), Satisfies ⟨F, V⟩ w φ :=
  Iff.rfl

/-- Frame validity agrees with `Cslib.Logic.Modal.Axiom`. -/
theorem frameValid_iff_cslib_axiom {W : Type u} {Atom : Type v} (F : KripkeFrame W)
    (φ : ModalFormula Atom) :
    FrameValid F φ ↔ Axiom (F.toCslib Atom)⇓φ.toCslib := by
  constructor
  · intro h V w
    exact (satisfies_iff_cslib ⟨F, V⟩ w φ).mp (h V w)
  · intro h V w
    exact (satisfies_iff_cslib ⟨F, V⟩ w φ).mpr (h V w)

/-- Transport of satisfaction along a frame isomorphism `e : W₁ ≃ W₂`. -/
theorem satisfies_equiv {W₁ W₂ : Type*} {Atom : Type*}
    {F₁ : KripkeFrame W₁} {F₂ : KripkeFrame W₂}
    (e : W₁ ≃ W₂) (he : ∀ u v, F₁.rel u v ↔ F₂.rel (e u) (e v))
    (V₂ : W₂ → Atom → Prop) (w : W₁) (φ : ModalFormula Atom) :
    Satisfies ⟨F₁, fun u p => V₂ (e u) p⟩ w φ ↔ Satisfies ⟨F₂, V₂⟩ (e w) φ := by
  induction φ generalizing w with
  | top | bot | atom _ => rfl
  | not φ ih => simp only [Satisfies, ih]
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ => simp only [Satisfies, ih₁, ih₂]
  | box φ ih =>
    simp only [Satisfies]
    constructor
    · intro h v hv
      have h' := h (e.symm v) ((he w (e.symm v)).mpr (by simpa using hv))
      simpa using (ih (e.symm v)).mp h'
    · intro h v hv
      exact (ih v).mpr (h (e v) ((he w v).mp hv))
  | dia φ ih =>
    simp only [Satisfies]
    constructor
    · rintro ⟨v, hv, hφ⟩
      exact ⟨e v, (he w v).mp hv, (ih v).mp hφ⟩
    · rintro ⟨v, hv, hφ⟩
      exact ⟨e.symm v, (he w (e.symm v)).mpr (by simpa using hv),
        (ih (e.symm v)).mpr (by simpa using hφ)⟩

/-- Frame validity is invariant under frame isomorphism. -/
theorem frameValid_equiv {W₁ W₂ : Type*} {Atom : Type*}
    {F₁ : KripkeFrame W₁} {F₂ : KripkeFrame W₂}
    (e : W₁ ≃ W₂) (he : ∀ u v, F₁.rel u v ↔ F₂.rel (e u) (e v))
    (φ : ModalFormula Atom) :
    FrameValid F₁ φ ↔ FrameValid F₂ φ := by
  constructor
  · intro h V₂ w₂
    have := h (fun u p => V₂ (e u) p) (e.symm w₂)
    simpa using (satisfies_equiv e he V₂ (e.symm w₂) φ).mp this
  · intro h V₁ w₁
    have := h (fun u p => V₁ (e.symm u) p) (e w₁)
    have hEq : (fun u p => V₁ (e.symm (e u)) p) = V₁ := by funext u p; simp
    have h' := (satisfies_equiv e he (fun u p => V₁ (e.symm u) p) w₁ φ).mpr this
    simpa [hEq] using h'

/-! ### The Four Frame Classes `K`, `T`, `S4`, `S5` and Strict Hierarchy -/

/-- The four canonical modal frame classes of Section 2 (`main.tex:251-254`). -/
inductive FrameClass : Type where
  /-- All Kripke frames. -/
  | K
  /-- Reflexive frames. -/
  | T
  /-- Reflexive and transitive frames (preorders). -/
  | S4
  /-- Equivalence frames (reflexive, symmetric, transitive). -/
  | S5
  deriving DecidableEq

/-- Equivalence between `FrameClass` and `Fin 4`. -/
def FrameClass.equivFin4 : FrameClass ≃ Fin 4 where
  toFun
    | .K => 0
    | .T => 1
    | .S4 => 2
    | .S5 => 3
  invFun
    | ⟨0, _⟩ => .K
    | ⟨1, _⟩ => .T
    | ⟨2, _⟩ => .S4
    | ⟨3, _⟩ => .S5
  left_inv c := by cases c <;> rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl

instance instFintypeFrameClass : Fintype FrameClass :=
  Fintype.ofEquiv (Fin 4) FrameClass.equivFin4.symm

/-- Membership of a frame `F` in a frame class `C` (`main.tex:251-253`). -/
@[expose]
def FrameClass.InClass {W : Type u} (C : FrameClass) (F : KripkeFrame W) : Prop :=
  match C with
  | .K => True
  | .T => Std.Refl F.rel
  | .S4 => Std.Refl F.rel ∧ IsTrans W F.rel
  | .S5 => Std.Refl F.rel ∧ Std.Symm F.rel ∧ IsTrans W F.rel

theorem FrameClass.inClass_K_iff {W : Type u} (F : KripkeFrame W) :
    FrameClass.K.InClass F ↔ True := Iff.rfl

theorem FrameClass.inClass_T_iff {W : Type u} (F : KripkeFrame W) :
    FrameClass.T.InClass F ↔ Std.Refl F.rel := Iff.rfl

theorem FrameClass.inClass_S4_iff {W : Type u} (F : KripkeFrame W) :
    FrameClass.S4.InClass F ↔ Std.Refl F.rel ∧ IsTrans W F.rel := Iff.rfl

theorem FrameClass.inClass_S5_iff {W : Type u} (F : KripkeFrame W) :
    FrameClass.S5.InClass F ↔ Std.Refl F.rel ∧ Std.Symm F.rel ∧ IsTrans W F.rel := Iff.rfl

/-- Equivalence between `S5` (equivalence relation) and `Cslib`'s
`Refl ∧ Trans ∧ RightEuclidean`. -/
theorem FrameClass.inClass_S5_iff_cslib {W : Type u} (F : KripkeFrame W) :
    FrameClass.S5.InClass F ↔
      Std.Refl F.rel ∧ IsTrans W F.rel ∧ Relation.RightEuclidean F.rel := by
  constructor
  · rintro ⟨hRefl, hSymm, hTrans⟩
    refine ⟨hRefl, hTrans, ?_⟩
    exact (Relation.symm_rightEuclidean_iff_trans (r := F.rel)).mpr hTrans
  · rintro ⟨hRefl, hTrans, hEuc⟩
    have : Std.Refl F.rel := hRefl
    have : Relation.RightEuclidean F.rel := hEuc
    exact ⟨hRefl, inferInstance, hTrans⟩

/-- Validity of `φ` on all frames of class `C` over a given world universe `u`. -/
def ValidOnClassIn (C : FrameClass) {Atom : Type v} (φ : ModalFormula Atom) : Prop :=
  ∀ (W : Type u) (F : KripkeFrame W), C.InClass F → FrameValid F φ

/-- Characterization of `ValidOnClassIn` without unfolding the definition. -/
theorem validOnClassIn_iff {C : FrameClass} {Atom : Type v} {φ : ModalFormula Atom} :
    ValidOnClassIn.{u} C φ ↔ ∀ (W : Type u) (F : KripkeFrame W), C.InClass F → FrameValid F φ :=
  Iff.rfl

/-- Validity of `φ` on all frames of class `C` at `Type 0` (equivalent to all universes via
filtration). -/
abbrev ValidOnClass (C : FrameClass) {Atom : Type v} (φ : ModalFormula Atom) : Prop :=
  ValidOnClassIn.{0} C φ

/-- Exact correspondence between `ValidOnClassIn` on a fixed world type `W` and
`Cslib.Logic.Modal.Unimodal.{K, T, S4, S5}` (`Cslib.Logics.Modal.Unimodal.Cube`). -/
theorem frameValid_on_type_iff_cslib {W : Type u} {Atom : Type v} (C : FrameClass)
    (φ : ModalFormula Atom) :
    (∀ F : KripkeFrame W, C.InClass F → FrameValid F φ) ↔
      match C with
      | .K => φ.toCslib ∈ Unimodal.K W Atom
      | .T => φ.toCslib ∈ Unimodal.T W Atom
      | .S4 => φ.toCslib ∈ Unimodal.S4 W Atom
      | .S5 => φ.toCslib ∈ Unimodal.S5 W Atom := by
  cases C with
  | K =>
    constructor
    · intro h m _ w
      exact (satisfies_iff_cslib ⟨⟨m.rel⟩, m.v⟩ w φ).mp (h ⟨m.rel⟩ trivial m.v w)
    · intro h F _ V w
      exact (satisfies_iff_cslib ⟨F, V⟩ w φ).mpr (h (KripkeModel.toCslib ⟨F, V⟩) trivial w)
  | T =>
    constructor
    · intro h m hm w
      exact (satisfies_iff_cslib ⟨⟨m.rel⟩, m.v⟩ w φ).mp (h ⟨m.rel⟩ hm m.v w)
    · intro h F hF V w
      exact (satisfies_iff_cslib ⟨F, V⟩ w φ).mpr (h (KripkeModel.toCslib ⟨F, V⟩) hF w)
  | S4 =>
    constructor
    · intro h m hm w
      exact (satisfies_iff_cslib ⟨⟨m.rel⟩, m.v⟩ w φ).mp (h ⟨m.rel⟩ hm m.v w)
    · intro h F hF V w
      exact (satisfies_iff_cslib ⟨F, V⟩ w φ).mpr (h (KripkeModel.toCslib ⟨F, V⟩) hF w)
  | S5 =>
    constructor
    · intro h m hm w
      have hS5 : FrameClass.S5.InClass ⟨m.rel⟩ :=
        (FrameClass.inClass_S5_iff_cslib ⟨m.rel⟩).mpr hm
      exact (satisfies_iff_cslib ⟨⟨m.rel⟩, m.v⟩ w φ).mp (h ⟨m.rel⟩ hS5 m.v w)
    · intro h F hF V w
      have hm := (FrameClass.inClass_S5_iff_cslib F).mp hF
      exact (satisfies_iff_cslib ⟨F, V⟩ w φ).mpr (h (KripkeModel.toCslib ⟨F, V⟩) hm w)

/-- Frame-class inclusion `S5 ⊆ S4 ⊆ T ⊆ K` (`main.tex:253`). -/
theorem FrameClass.inClass_S4_of_S5 {W : Type u} {F : KripkeFrame W}
    (h : FrameClass.S5.InClass F) : FrameClass.S4.InClass F :=
  ⟨h.1, h.2.2⟩

/-- Every `S4` frame is a `T` frame (`main.tex:253`). -/
theorem FrameClass.inClass_T_of_S4 {W : Type u} {F : KripkeFrame W}
    (h : FrameClass.S4.InClass F) : FrameClass.T.InClass F :=
  h.1

/-- Every `T` frame is a `K` frame (`main.tex:253`). -/
theorem FrameClass.inClass_K_of_T {W : Type u} {F : KripkeFrame W}
    (_ : FrameClass.T.InClass F) : FrameClass.K.InClass F :=
  trivial

/-- Strictness of `S5 ⊂neq S4 ⊂neq T ⊂neq K` (`main.tex:253`): concrete finite separating frames
witness each strict inclusion. -/
theorem frameClass_strict_chain :
    (∃ F : KripkeFrame (Fin 2), FrameClass.S4.InClass F ∧ ¬FrameClass.S5.InClass F) ∧
    (∃ F : KripkeFrame (Fin 3), FrameClass.T.InClass F ∧ ¬FrameClass.S4.InClass F) ∧
    (∃ F : KripkeFrame (Fin 1), FrameClass.K.InClass F ∧ ¬FrameClass.T.InClass F) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Preorder `0 ≤ 1` is S4 (reflexive, transitive) but not symmetric (hence not S5).
    refine ⟨⟨fun u v => u.val ≤ v.val⟩, ⟨⟨fun _ => le_rfl⟩, ⟨fun _ _ _ => le_trans⟩⟩, ?_⟩
    intro h
    have hSymm := h.2.1.symm (0 : Fin 2) (1 : Fin 2) (by decide)
    exact absurd hSymm (by decide)
  · -- Reflexive non-transitive frame `0 → 1 → 2` (plus self-loops) is T but not S4.
    refine ⟨⟨fun u v => u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩, ⟨fun _ => Or.inl rfl⟩, ?_⟩
    intro h
    have h02 := h.2.trans (0 : Fin 3) 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    exact absurd h02 (by decide)
  · -- Empty 1-world frame is K but not reflexive (hence not T).
    refine ⟨⟨fun _ _ => False⟩, trivial, ?_⟩
    intro h
    exact h.refl (0 : Fin 1)

/-- Validity is monotone along the frame-class chain `K → T → S4 → S5` (`main.tex:254`). -/
theorem validOnClass_mono_K_T {Atom : Type v} {φ : ModalFormula Atom}
    (h : ValidOnClassIn.{u} .K φ) : ValidOnClassIn.{u} .T φ :=
  fun W F _ => h W F trivial

/-- Validity is monotone from `T` to `S4` (`main.tex:254`). -/
theorem validOnClass_mono_T_S4 {Atom : Type v} {φ : ModalFormula Atom}
    (h : ValidOnClassIn.{u} .T φ) : ValidOnClassIn.{u} .S4 φ :=
  fun W F hF => h W F (FrameClass.inClass_T_of_S4 hF)

/-- Validity is monotone from `S4` to `S5` (`main.tex:254`). -/
theorem validOnClass_mono_S4_S5 {Atom : Type v} {φ : ModalFormula Atom}
    (h : ValidOnClassIn.{u} .S4 φ) : ValidOnClassIn.{u} .S5 φ :=
  fun W F hF => h W F (FrameClass.inClass_S4_of_S5 hF)

/-! ### Finite Frames, Bounded Validity, and Minimal Countermodel Size -/

/-- A labelled finite Kripke frame on `n` worlds `{0, ..., n - 1}` (`main.tex:274`). -/
abbrev FinFrame (n : ℕ) : Type := KripkeFrame (Fin n)

/-- A valuation on `n` worlds `{0, ..., n - 1}`. -/
abbrev FinVal (n : ℕ) (Atom : Type v) : Type v := Fin n → Atom → Prop

/-- A finite Kripke model on `n` worlds `{0, ..., n - 1}`. -/
abbrev FinModel (n : ℕ) (Atom : Type v) : Type v := KripkeModel (Fin n) Atom

/-- Whether `φ` has a countermodel of exact size `n` in frame class `C`. -/
def HasCountermodelOfSize (C : FrameClass) (n : ℕ) {Atom : Type v}
    (φ : ModalFormula Atom) : Prop :=
  ∃ (F : FinFrame n), C.InClass F ∧ ∃ (V : FinVal n Atom) (w : Fin n),
    ¬Satisfies ⟨F, V⟩ w φ

/-- Characterization of `HasCountermodelOfSize` without unfolding the definition. -/
theorem hasCountermodelOfSize_iff {C : FrameClass} {n : ℕ} {Atom : Type v}
    {φ : ModalFormula Atom} :
    HasCountermodelOfSize C n φ ↔
      ∃ (F : FinFrame n), C.InClass F ∧ ∃ (V : FinVal n Atom) (w : Fin n),
        ¬Satisfies ⟨F, V⟩ w φ :=
  Iff.rfl

/-- Any countermodel on a finite type `W` of cardinality `n` yields a `Fin n` countermodel. -/
theorem hasCountermodelOfSize_of_fintype {W : Type u} [Fintype W] {Atom : Type v}
    {C : FrameClass} {F : KripkeFrame W} (hC : C.InClass F)
    {V : W → Atom → Prop} {w : W} {φ : ModalFormula Atom}
    (hFail : ¬Satisfies ⟨F, V⟩ w φ) :
    HasCountermodelOfSize C (Fintype.card W) φ := by
  classical
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let F' : FinFrame (Fintype.card W) := ⟨fun u v => F.rel (e u) (e v)⟩
  have hC' : C.InClass F' := by
    cases C with
    | K => trivial
    | T => exact ⟨fun u => hC.refl (e u)⟩
    | S4 =>
      exact ⟨⟨fun u => hC.1.refl (e u)⟩, ⟨fun u v z huv hvz => hC.2.trans _ _ _ huv hvz⟩⟩
    | S5 =>
      exact ⟨⟨fun u => hC.1.refl (e u)⟩, ⟨fun u v huv => hC.2.1.symm _ _ huv⟩,
        ⟨fun u v z huv hvz => hC.2.2.trans _ _ _ huv hvz⟩⟩
  refine ⟨F', hC', fun u p => V (e u) p, e.symm w, ?_⟩
  intro hSat
  have := (satisfies_equiv e (fun _ _ => Iff.rfl) V (e.symm w) φ).mp hSat
  simp only [Equiv.apply_symm_apply] at this
  exact hFail this

/-- Validity on all finite frames of size at most `N` in class `C`. -/
def ValidUpTo (C : FrameClass) (N : ℕ) {Atom : Type v} (φ : ModalFormula Atom) : Prop :=
  ∀ (n : ℕ), n ≤ N → ∀ (F : FinFrame n), C.InClass F → FrameValid F φ

/-- Characterization of `ValidUpTo` without unfolding the definition. -/
theorem validUpTo_iff {C : FrameClass} {N : ℕ} {Atom : Type v} {φ : ModalFormula Atom} :
    ValidUpTo C N φ ↔ ∀ (n : ℕ), n ≤ N → ∀ (F : FinFrame n), C.InClass F → FrameValid F φ :=
  Iff.rfl

/-- `ValidUpTo C N φ` is equivalent to validity on all finite types `W` with `|W| ≤ N`. -/
theorem validUpTo_iff_fintype (C : FrameClass) (N : ℕ) {Atom : Type v}
    (φ : ModalFormula Atom) :
    ValidUpTo C N φ ↔
      ∀ (W : Type u) [Fintype W], Fintype.card W ≤ N →
        ∀ (F : KripkeFrame W), C.InClass F → FrameValid F φ := by
  constructor
  · intro h W _ hCard F hC V w
    by_contra hFail
    obtain ⟨F', hC', V', w', hFail'⟩ := hasCountermodelOfSize_of_fintype hC hFail
    exact hFail' (h (Fintype.card W) hCard F' hC' V' w')
  · intro h n hn F hC V w
    have hULift : Fintype.card (ULift.{u} (Fin n)) ≤ N := by
      simpa [Fintype.card_ulift] using hn
    let F' : KripkeFrame (ULift.{u} (Fin n)) := ⟨fun a b => F.rel a.down b.down⟩
    have hC' : C.InClass F' := by
      cases C with
      | K => trivial
      | T => exact ⟨fun a => hC.refl a.down⟩
      | S4 => exact ⟨⟨fun a => hC.1.refl a.down⟩, ⟨fun _ _ _ => hC.2.trans _ _ _⟩⟩
      | S5 =>
        exact ⟨⟨fun a => hC.1.refl a.down⟩, ⟨fun _ _ => hC.2.1.symm _ _⟩,
          ⟨fun _ _ _ => hC.2.2.trans _ _ _⟩⟩
    have hVal := h (ULift.{u} (Fin n)) hULift F' hC' (fun a p => V a.down p) (ULift.up w)
    exact (satisfies_equiv Equiv.ulift (fun _ _ => Iff.rfl) V (ULift.up w) φ).mp hVal

/-- `ValidUpTo C N φ` means no countermodel of size `≤ N` exists in class `C`. -/
theorem validUpTo_iff_no_countermodel (C : FrameClass) (N : ℕ) {Atom : Type v}
    (φ : ModalFormula Atom) :
    ValidUpTo C N φ ↔ ∀ n ≤ N, ¬HasCountermodelOfSize C n φ := by
  constructor
  · intro h n hn ⟨F, hC, V, w, hFail⟩
    exact hFail (h n hn F hC V w)
  · intro h n hn F hC V w
    by_contra hFail
    exact h n hn ⟨F, hC, V, w, hFail⟩

/-- `n` is the minimal countermodel size of `φ` in class `C` (`main.tex:478-479`). -/
def IsMinCountermodelSize (C : FrameClass) (n : ℕ) {Atom : Type v}
    (φ : ModalFormula Atom) : Prop :=
  HasCountermodelOfSize C n φ ∧ ∀ m < n, ¬HasCountermodelOfSize C m φ

/-- Characterization of `IsMinCountermodelSize` without unfolding the definition. -/
theorem isMinCountermodelSize_iff {C : FrameClass} {n : ℕ} {Atom : Type v}
    {φ : ModalFormula Atom} :
    IsMinCountermodelSize C n φ ↔
      HasCountermodelOfSize C n φ ∧ ∀ m < n, ¬HasCountermodelOfSize C m φ :=
  Iff.rfl

/-- A minimal countermodel size is always at least `1`. -/
theorem IsMinCountermodelSize.pos {C : FrameClass} {n : ℕ} {Atom : Type v}
    {φ : ModalFormula Atom} (h : IsMinCountermodelSize C n φ) : 1 ≤ n := by
  obtain ⟨_, _, _, w, _⟩ := h.1
  exact Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 w)

/-- Minimal countermodel size is unique. -/
theorem IsMinCountermodelSize.unique {C : FrameClass} {n₁ n₂ : ℕ} {Atom : Type v}
    {φ : ModalFormula Atom} (h₁ : IsMinCountermodelSize C n₁ φ)
    (h₂ : IsMinCountermodelSize C n₂ φ) : n₁ = n₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₂.2 n₁ hlt h₁.1
  · exact h₁.2 n₂ hgt h₂.1

/-- `n = k + 1` is the minimal countermodel size iff `φ` is valid up to `k` and fails at `k + 1`. -/
theorem isMinCountermodelSize_succ_iff {C : FrameClass} {k : ℕ} {Atom : Type v}
    {φ : ModalFormula Atom} :
    IsMinCountermodelSize C (k + 1) φ ↔
      ValidUpTo C k φ ∧ HasCountermodelOfSize C (k + 1) φ := by
  rw [IsMinCountermodelSize, validUpTo_iff_no_countermodel]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun m hm => h2 m (Nat.lt_succ_of_le hm), h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun m hm => h1 m (Nat.lt_succ_iff.mp hm)⟩

/-- Validity of `φ` on all frames in `K` (and hence any class) holds for Axiom K,
reusing `Cslib.Logic.Modal.Satisfies.unimodal_k`. -/
theorem axiomK_validOnClass {Atom : Type v} (φ₁ φ₂ : ModalFormula Atom) :
    ValidOnClassIn.{u} .K (.imp (.box (.imp φ₁ φ₂)) (.imp (.box φ₁) (.box φ₂))) := by
  intro W F _
  rw [frameValid_iff_cslib_axiom]
  exact Cslib.Logic.Modal.Satisfies.unimodal_k (F.toCslib Atom) φ₁.toCslib φ₂.toCslib

/-- Propositional tautology `p → p` is valid on all Kripke frames. -/
theorem imp_self_validOnClass {Atom : Type v} (φ : ModalFormula Atom) :
    ValidOnClassIn.{u} .K (.imp φ φ) :=
  fun _ _ _ _ _ h => h

end Papers.arxiv_2606_15437
