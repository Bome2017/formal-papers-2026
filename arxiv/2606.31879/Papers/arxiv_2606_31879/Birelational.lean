module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim de Groot, João Marcos, Rodrigo
   Stefanes, "Intuitionistic K is a Bisimulation-Invariant Fragment of Intuitionistic
   First-Order Logic", arXiv:2606.31879 (arXiv:2606.31879v1),
   https://arxiv.org/abs/2606.31879v1, DOI: https://doi.org/10.4204/EPTCS.447.26. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Defs
public import Mathlib.Order.UpperLower.CompleteLattice

import Mathlib.Data.Set.Finite.Range

/-!
# Intuitionistic Modal Syntax, Birelational Models, Consecutions, and Modal Saturation

This module formalizes the intuitionistic unimodal syntax $\mathcal{L}_{\Box\Diamond}$,
Fischer Servi–Plotkin–Stirling–Simpson birelational models, modal persistence, consecution
separability, and modal saturation from Sections 3–4 (`AiML.tex:330-422, 664-678`) of Jim de
Groot, João Marcos, and Rodrigo Stefanes, *"Intuitionistic K is a Bisimulation-Invariant Fragment
of Intuitionistic First-Order Logic"* (`arXiv:2606.31879v1`, EPTCS 447, 2026, pp. 464–483), under
standard Lean axioms, reusing `SetRel.succ` from `PaperLib.Logic.Modal.Defs` and `UpperSet`
from `Mathlib.Order.UpperLower.CompleteLattice`.

## Main declarations

- `Papers.arxiv_2606_31879.IntModalFormula`, `Papers.arxiv_2606_31879.IntModalFormula.top`,
  `Papers.arxiv_2606_31879.IntModalFormula.neg`,
  `Papers.arxiv_2606_31879.IntModalFormula.iff`,
  `Papers.arxiv_2606_31879.IntModalFormula.conjList`,
  `Papers.arxiv_2606_31879.IntModalFormula.disjList`
- `Papers.arxiv_2606_31879.IsBirelationalFrame`,
  `Papers.arxiv_2606_31879.BirelationalStructure`,
  `Papers.arxiv_2606_31879.BirelationalStructure.relSucc`,
  `Papers.arxiv_2606_31879.BirelationalStructure.relUp`,
  `Papers.arxiv_2606_31879.BirelationalStructure.relUpSucc`,
  `Papers.arxiv_2606_31879.BirelationalStructure.isUpperSet_relUpSucc`
- `Papers.arxiv_2606_31879.BirelationalStructure.Forces`,
  `Papers.arxiv_2606_31879.BirelationalStructure.Forces.mono`,
  `Papers.arxiv_2606_31879.BirelationalStructure.forces_box_iff_relUpSucc`,
  `Papers.arxiv_2606_31879.BirelationalStructure.ModalEquiv`
- `Papers.arxiv_2606_31879.BirelationalStructure.Separates`,
  `Papers.arxiv_2606_31879.BirelationalStructure.SeparableIn`,
  `Papers.arxiv_2606_31879.BirelationalStructure.FinitelySeparableIn`,
  `Papers.arxiv_2606_31879.BirelationalStructure.SatisfiesSet`,
  `Papers.arxiv_2606_31879.BirelationalStructure.RefutesSet`,
  `Papers.arxiv_2606_31879.BirelationalStructure.SatisfiableIn`,
  `Papers.arxiv_2606_31879.BirelationalStructure.FinitelySatisfiableIn`,
  `Papers.arxiv_2606_31879.BirelationalStructure.IsPositivelySaturatedSet`,
  `Papers.arxiv_2606_31879.BirelationalStructure.IsSaturatedSet`,
  `Papers.arxiv_2606_31879.BirelationalStructure.IsModallySaturated`,
  `Papers.arxiv_2606_31879.BirelationalStructure.IsModallySaturated.of_finite`

## Source correspondence

- `AiML.tex` (`arXiv:2606.31879v1`):
  - Modal language (`AiML.tex:330-342`): `IntModalFormula`, `IntModalFormula.top`,
    `IntModalFormula.neg`, `IntModalFormula.iff`, `IntModalFormula.conjList`,
    `IntModalFormula.disjList`.
  - Birelational models (`AiML.tex:372-415`): `IsBirelationalFrame`, `BirelationalStructure`,
    `BirelationalStructure.relSucc`, `BirelationalStructure.relUp`,
    `BirelationalStructure.relUpSucc`, `BirelationalStructure.Forces`,
    `BirelationalStructure.ModalEquiv`, `BirelationalStructure.Separates`,
    `BirelationalStructure.SeparableIn`, `BirelationalStructure.FinitelySeparableIn`,
    `BirelationalStructure.SatisfiesSet`, `BirelationalStructure.RefutesSet`,
    `BirelationalStructure.SatisfiableIn`, `BirelationalStructure.FinitelySatisfiableIn`.
  - Lemma 3.4 (`AiML.tex:419-422`): `BirelationalStructure.Forces.mono`.
  - Definition 4.5 (`AiML.tex:660-678`):
    `BirelationalStructure.IsPositivelySaturatedSet`, `BirelationalStructure.IsSaturatedSet`,
    `BirelationalStructure.IsModallySaturated`, `BirelationalStructure.IsSaturatedSet.of_finite`,
    `BirelationalStructure.IsModallySaturated.of_finite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31879

/-! ### Intuitionistic Modal Syntax and Derived Connectives -/

section IntModalSyntax

universe u

/-- Formulas of intuitionistic unimodal logic $\mathcal{L}_{\Box\Diamond}(K)$ over an index type
`K : Type u` of propositional letters (`AiML.tex:330-342`). -/
inductive IntModalFormula (K : Type u) : Type u where
  /-- Atomic propositional letter $P \in K$. -/
  | var (k : K) : IntModalFormula K
  /-- Syntactic falsum $\bot$. -/
  | bot : IntModalFormula K
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : IntModalFormula K) : IntModalFormula K
  /-- Disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : IntModalFormula K) : IntModalFormula K
  /-- Intuitionistic implication $\varphi \to \psi$. -/
  | imp (φ ψ : IntModalFormula K) : IntModalFormula K
  /-- Necessity $\Box \varphi$. -/
  | box (φ : IntModalFormula K) : IntModalFormula K
  /-- Possibility $\Diamond \varphi$. -/
  | dia (φ : IntModalFormula K) : IntModalFormula K
  deriving DecidableEq

namespace IntModalFormula

variable {K : Type u}

/-- Default formula $\bot$ inhabiting `IntModalFormula K`. -/
instance instInhabited : Inhabited (IntModalFormula K) := ⟨.bot⟩

/-- Syntactic verum $\top := \bot \to \bot$. -/
def top : IntModalFormula K := .imp .bot .bot

/-- Definitional expansion of `IntModalFormula.top`. -/
lemma top_def : (top : IntModalFormula K) = .imp .bot .bot := by rfl

/-- Syntactic intuitionistic negation $\neg \varphi := \varphi \to \bot$. -/
def neg (φ : IntModalFormula K) : IntModalFormula K := .imp φ .bot

/-- Definitional expansion of `IntModalFormula.neg`. -/
lemma neg_def (φ : IntModalFormula K) : φ.neg = .imp φ .bot := by rfl

/-- Syntactic intuitionistic bi-implication $\varphi \leftrightarrow \psi := (\varphi \to \psi)
\land (\psi \to \varphi)$. -/
def iff (φ ψ : IntModalFormula K) : IntModalFormula K := .and (.imp φ ψ) (.imp ψ φ)

/-- Definitional expansion of `IntModalFormula.iff`. -/
lemma iff_def (φ ψ : IntModalFormula K) : φ.iff ψ = .and (.imp φ ψ) (.imp ψ φ) := by rfl

/-- Finite list conjunction $\bigwedge_{\varphi \in l} \varphi$, defaulting to $\top$ on `[]`. -/
def conjList : List (IntModalFormula K) → IntModalFormula K
  | [] => .top
  | φ :: φs => .and φ (conjList φs)

/-- Definitional match expansion of `IntModalFormula.conjList`. -/
lemma conjList_def (l : List (IntModalFormula K)) :
    conjList l = match l with | [] => .top | φ :: φs => .and φ (conjList φs) := by
  cases l <;> rfl

@[simp, grind =] theorem conjList_nil : conjList ([] : List (IntModalFormula K)) = .top := by rfl
@[simp, grind =] theorem conjList_cons (φ : IntModalFormula K) (φs : List (IntModalFormula K)) :
    conjList (φ :: φs) = .and φ (conjList φs) := by rfl

/-- Finite list disjunction $\bigvee_{\varphi \in l} \varphi$, defaulting to $\bot$ on `[]`. -/
def disjList : List (IntModalFormula K) → IntModalFormula K
  | [] => .bot
  | φ :: φs => .or φ (disjList φs)

/-- Definitional match expansion of `IntModalFormula.disjList`. -/
lemma disjList_def (l : List (IntModalFormula K)) :
    disjList l = match l with | [] => .bot | φ :: φs => .or φ (disjList φs) := by
  cases l <;> rfl

@[simp, grind =] theorem disjList_nil : disjList ([] : List (IntModalFormula K)) = .bot := by rfl
@[simp, grind =] theorem disjList_cons (φ : IntModalFormula K) (φs : List (IntModalFormula K)) :
    disjList (φ :: φs) = .or φ (disjList φs) := by rfl

end IntModalFormula

end IntModalSyntax

/-! ### Birelational Frames, Models, Forcing, and Modal Saturation -/

section BirelationalSemantics

universe u w w₁ w₂ w₃

/-- A binary relation `R : SetRel W W` on a preorder `(W, ≤)` forms a *birelational frame*
(`AiML.tex:373-382`) if `(≤)` and `R` satisfy forward confluence (`forth_le_rel`) and backward
confluence (`back_rel_le`). -/
class IsBirelationalFrame (W : Type w) [Preorder W] (R : SetRel W W) : Prop where
  /-- Forward confluence: if `w ≤ v` and `(w, u) ∈ R`, there exists `t : W` with `(v, t) ∈ R` and
  `u ≤ t`. -/
  forth_le_rel : ∀ ⦃w v u : W⦄, w ≤ v → (w, u) ∈ R → ∃ t : W, (v, t) ∈ R ∧ u ≤ t
  /-- Backward confluence: if `(w, u) ∈ R` and `u ≤ v`, there exists `t : W` with `w ≤ t` and
  `(t, v) ∈ R`. -/
  back_rel_le : ∀ ⦃w u v : W⦄, (w, u) ∈ R → u ≤ v → ∃ t : W, w ≤ t ∧ (t, v) ∈ R

/-- Unfolding characterization of `IsBirelationalFrame`. -/
theorem isBirelationalFrame_iff {W : Type w} [Preorder W] {R : SetRel W W} :
    IsBirelationalFrame W R ↔
      (∀ ⦃w v u : W⦄, w ≤ v → (w, u) ∈ R → ∃ t : W, (v, t) ∈ R ∧ u ≤ t) ∧
        (∀ ⦃w u v : W⦄, (w, u) ∈ R → u ≤ v → ∃ t : W, w ≤ t ∧ (t, v) ∈ R) :=
  ⟨fun h ↦ ⟨h.forth_le_rel, h.back_rel_le⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A *birelational model* (`BirelationalStructure`, `AiML.tex:372-382`) over a world poset `(W, ≤)`
and propositional letters `K` consists of an accessibility relation `rel : SetRel W W` satisfying
`IsBirelationalFrame W rel` and a persistent upper-set valuation `val : K → UpperSet W`. -/
@[ext]
structure BirelationalStructure (W : Type w) [PartialOrder W] (K : Type u) : Type (max u w) where
  /-- Underlying modal accessibility relation $R \subseteq W \times W$. -/
  rel : SetRel W W
  /-- Forward and backward confluence between `(≤)` and `rel`. -/
  isBirelationalFrame : IsBirelationalFrame W rel
  /-- Persistent atomic valuation assigning an upset $V(P) \in \mathrm{Up}(W)$ to each $P$. -/
  val : K → UpperSet W

attribute [local instance] BirelationalStructure.isBirelationalFrame

namespace BirelationalStructure

section BasicForcing

variable {W : Type w} [PartialOrder W] {K : Type u}

/-- Direct modal successor set $R[w] = \{u \in W \mid (w, u) \in R\}$ of a world `w : W`. -/
def relSucc (B : BirelationalStructure W K) (w : W) : Set W :=
  B.rel.succ w

/-- Definitional expansion of `BirelationalStructure.relSucc`. -/
lemma relSucc_def (B : BirelationalStructure W K) (w : W) : B.relSucc w = B.rel.succ w := by rfl

@[simp, grind =]
theorem mem_relSucc_iff {B : BirelationalStructure W K} {w u : W} :
    u ∈ B.relSucc w ↔ (w, u) ∈ B.rel := Iff.rfl

/-- Upward-composed accessibility relation $({\le} \mathrel{;} R)$ of `B`. -/
def relUp (B : BirelationalStructure W K) : SetRel W W :=
  SetRel.comp {p : W × W | p.1 ≤ p.2} B.rel

/-- Definitional expansion of `BirelationalStructure.relUp`. -/
lemma relUp_def (B : BirelationalStructure W K) :
    B.relUp = SetRel.comp {p : W × W | p.1 ≤ p.2} B.rel := by rfl

@[simp, grind =]
theorem mem_relUp_iff {B : BirelationalStructure W K} {w u : W} :
    (w, u) ∈ B.relUp ↔ ∃ v : W, w ≤ v ∧ (v, u) ∈ B.rel := Iff.rfl

/-- Upward-accessible successor set
$R_\uparrow[w] = \{u \in W \mid w ({\le} \mathrel{;} R) u\}$ (`AiML.tex:676`). -/
def relUpSucc (B : BirelationalStructure W K) (w : W) : Set W :=
  B.relUp.succ w

/-- Definitional expansion of `BirelationalStructure.relUpSucc`. -/
lemma relUpSucc_def (B : BirelationalStructure W K) (w : W) :
    B.relUpSucc w = B.relUp.succ w := by rfl

@[simp, grind =]
theorem mem_relUpSucc_iff {B : BirelationalStructure W K} {w u : W} :
    u ∈ B.relUpSucc w ↔ ∃ v : W, w ≤ v ∧ (v, u) ∈ B.rel := Iff.rfl

/-- Every direct `rel`-successor of `w` belongs to `B.relUpSucc w`. -/
theorem relSucc_subset_relUpSucc (B : BirelationalStructure W K) (w : W) :
    B.relSucc w ⊆ B.relUpSucc w :=
  fun _ hu ↦ ⟨w, le_rfl, hu⟩

/-- The assignment `w ↦ B.relUpSucc w` is antitone with respect to `(≤)`. -/
theorem relUpSucc_antitone (B : BirelationalStructure W K) {w v : W} (hwv : w ≤ v) :
    B.relUpSucc v ⊆ B.relUpSucc w :=
  fun _ ⟨s, hvs, hsu⟩ ↦ ⟨s, hwv.trans hvs, hsu⟩

/-- Backward confluence makes `B.relUpSucc w` an upper set of `(W, ≤)` (`AiML.tex:713-715`). -/
theorem isUpperSet_relUpSucc (B : BirelationalStructure W K) (w : W) :
    IsUpperSet (B.relUpSucc w) := by
  intro u u' huu' ⟨v, hwv, hvu⟩
  obtain ⟨t, hvt, htu'⟩ := IsBirelationalFrame.back_rel_le hvu huu'
  exact ⟨t, hwv.trans hvt, htu'⟩

/-- Intuitionistic modal forcing $\mathfrak{B}, w \Vdash \varphi$ (`B.Forces w φ`,
`AiML.tex:383-409`). -/
def Forces (B : BirelationalStructure W K) : W → IntModalFormula K → Prop
  | w, .var k => w ∈ B.val k
  | _, .bot => False
  | w, .and φ ψ => B.Forces w φ ∧ B.Forces w ψ
  | w, .or φ ψ => B.Forces w φ ∨ B.Forces w ψ
  | w, .imp φ ψ => ∀ ⦃v : W⦄, w ≤ v → B.Forces v φ → B.Forces v ψ
  | w, .box φ => ∀ ⦃v u : W⦄, w ≤ v → (v, u) ∈ B.rel → B.Forces u φ
  | w, .dia φ => ∃ v : W, (w, v) ∈ B.rel ∧ B.Forces v φ

/-- Structural match expansion of `BirelationalStructure.Forces`. -/
lemma forces_def (B : BirelationalStructure W K) (w : W) (φ : IntModalFormula K) :
    B.Forces w φ = match φ with
      | .var k => w ∈ B.val k
      | .bot => False
      | .and ψ χ => B.Forces w ψ ∧ B.Forces w χ
      | .or ψ χ => B.Forces w ψ ∨ B.Forces w χ
      | .imp ψ χ => ∀ ⦃v : W⦄, w ≤ v → B.Forces v ψ → B.Forces v χ
      | .box ψ => ∀ ⦃v u : W⦄, w ≤ v → (v, u) ∈ B.rel → B.Forces u ψ
      | .dia ψ => ∃ v : W, (w, v) ∈ B.rel ∧ B.Forces v ψ := by
  let _ := B.val; cases φ <;> rfl

@[simp, grind =] theorem forces_var {B : BirelationalStructure W K} {w : W} {k : K} :
    B.Forces w (.var k) ↔ w ∈ B.val k := Iff.rfl
@[simp] theorem forces_bot (B : BirelationalStructure W K) (w : W) : ¬ B.Forces w .bot :=
  fun (h : B.Forces w .bot) ↦ h
@[simp] theorem forces_top (B : BirelationalStructure W K) (w : W) : B.Forces w .top :=
  fun _ _ (h : B.Forces _ .bot) ↦ h
@[simp, grind =] theorem forces_and {B : BirelationalStructure W K} {w : W}
    {φ ψ : IntModalFormula K} : B.Forces w (φ.and ψ) ↔ B.Forces w φ ∧ B.Forces w ψ := Iff.rfl
@[simp, grind =] theorem forces_or {B : BirelationalStructure W K} {w : W}
    {φ ψ : IntModalFormula K} : B.Forces w (φ.or ψ) ↔ B.Forces w φ ∨ B.Forces w ψ := Iff.rfl
@[simp, grind =] theorem forces_imp {B : BirelationalStructure W K} {w : W}
    {φ ψ : IntModalFormula K} :
    B.Forces w (φ.imp ψ) ↔ ∀ ⦃v : W⦄, w ≤ v → B.Forces v φ → B.Forces v ψ := Iff.rfl
@[simp, grind =] theorem forces_neg {B : BirelationalStructure W K} {w : W}
    {φ : IntModalFormula K} : B.Forces w φ.neg ↔ ∀ ⦃v : W⦄, w ≤ v → ¬ B.Forces v φ := Iff.rfl
@[simp, grind =] theorem forces_iff {B : BirelationalStructure W K} {w : W}
    {φ ψ : IntModalFormula K} :
    B.Forces w (φ.iff ψ) ↔ ∀ ⦃v : W⦄, w ≤ v → (B.Forces v φ ↔ B.Forces v ψ) :=
  ⟨fun ⟨h₁, h₂⟩ _ hwv ↦ ⟨h₁ hwv, h₂ hwv⟩,
    fun h ↦ ⟨fun _ hwv ↦ (h hwv).mp, fun _ hwv ↦ (h hwv).mpr⟩⟩
@[simp, grind =] theorem forces_box {B : BirelationalStructure W K} {w : W}
    {φ : IntModalFormula K} :
    B.Forces w φ.box ↔ ∀ ⦃v u : W⦄, w ≤ v → (v, u) ∈ B.rel → B.Forces u φ := Iff.rfl
@[simp, grind =] theorem forces_dia {B : BirelationalStructure W K} {w : W}
    {φ : IntModalFormula K} :
    B.Forces w φ.dia ↔ ∃ v : W, (w, v) ∈ B.rel ∧ B.Forces v φ := Iff.rfl
@[simp, grind =] theorem forces_conjList {B : BirelationalStructure W K} {w : W}
    {l : List (IntModalFormula K)} : B.Forces w (.conjList l) ↔ ∀ φ ∈ l, B.Forces w φ := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]
@[simp, grind =] theorem forces_disjList {B : BirelationalStructure W K} {w : W}
    {l : List (IntModalFormula K)} : B.Forces w (.disjList l) ↔ ∃ φ ∈ l, B.Forces w φ := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Characterization of $\Box \varphi$ forcing via `BirelationalStructure.relUpSucc`:
$\mathfrak{B}, w \Vdash \Box \varphi \iff
\forall u \in R_\uparrow[w],\, \mathfrak{B}, u \Vdash \varphi$. -/
theorem forces_box_iff_relUpSucc {B : BirelationalStructure W K} {w : W}
    {φ : IntModalFormula K} :
    B.Forces w φ.box ↔ ∀ u ∈ B.relUpSucc w, B.Forces u φ :=
  ⟨fun h _ ⟨_, hwv, hvu⟩ ↦ h hwv hvu, fun h _ u hwv hvu ↦ h u ⟨_, hwv, hvu⟩⟩

/-- Persistence (Lemma 3.4, `AiML.tex:419-422`): if `w ≤ v` and `B.Forces w φ`,
then `B.Forces v φ`. -/
theorem Forces.mono {B : BirelationalStructure W K} {w v : W} (hwv : w ≤ v)
    {φ : IntModalFormula K} (h : B.Forces w φ) : B.Forces v φ := by
  induction φ generalizing w v with
  | var k => exact (B.val k).upper hwv h
  | bot => exact False.elim h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hwv h.1, ih₂ hwv h.2⟩
  | or _ _ ih₁ ih₂ => exact h.imp (ih₁ hwv) (ih₂ hwv)
  | imp _ _ _ _ => exact fun _ hvs ↦ h (hwv.trans hvs)
  | box _ _ => exact fun _ _ hvs hsu ↦ h (hwv.trans hvs) hsu
  | dia _ ih =>
    obtain ⟨u, hwu, hu⟩ := h
    obtain ⟨t, hvt, hut⟩ := IsBirelationalFrame.forth_le_rel hwv hwu
    exact ⟨t, hvt, ih hut hu⟩

end BasicForcing

/-! ### Modal Equivalence -/

section ModalEquivSection

variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type w₃}
variable [PartialOrder W] [PartialOrder W₁] [PartialOrder W₂] [PartialOrder W₃]

/-- Pointed birelational models `(B₁, w₁)` and `(B₂, w₂)` over `K` are *modally equivalent*
(`BirelationalStructure.ModalEquiv`, $w_1 \equiv w_2$, `AiML.tex:410-411`) if they satisfy the same
formulas of `IntModalFormula K`. -/
def ModalEquiv (B₁ : BirelationalStructure W₁ K) (w₁ : W₁)
    (B₂ : BirelationalStructure W₂ K) (w₂ : W₂) : Prop :=
  ∀ φ : IntModalFormula K, B₁.Forces w₁ φ ↔ B₂.Forces w₂ φ

/-- Definitional expansion of `BirelationalStructure.ModalEquiv`. -/
lemma modalEquiv_def (B₁ : BirelationalStructure W₁ K) (w₁ : W₁)
    (B₂ : BirelationalStructure W₂ K) (w₂ : W₂) :
    ModalEquiv B₁ w₁ B₂ w₂ =
      (∀ φ : IntModalFormula K, B₁.Forces w₁ φ ↔ B₂.Forces w₂ φ) := by
  rfl

@[simp, grind =]
theorem modalEquiv_iff {B₁ : BirelationalStructure W₁ K} {w₁ : W₁}
    {B₂ : BirelationalStructure W₂ K} {w₂ : W₂} :
    ModalEquiv B₁ w₁ B₂ w₂ ↔ ∀ φ : IntModalFormula K, B₁.Forces w₁ φ ↔ B₂.Forces w₂ φ := Iff.rfl

/-- Modal equivalence is reflexive. -/
theorem ModalEquiv.refl (B : BirelationalStructure W K) (w : W) : ModalEquiv B w B w :=
  fun φ ↦ by rw [B.forces_def]

/-- Modal equivalence is symmetric. -/
theorem ModalEquiv.symm {B₁ : BirelationalStructure W₁ K} {w₁ : W₁}
    {B₂ : BirelationalStructure W₂ K} {w₂ : W₂} (h : ModalEquiv B₁ w₁ B₂ w₂) :
    ModalEquiv B₂ w₂ B₁ w₁ :=
  fun φ ↦ (h φ).symm

/-- Modal equivalence is transitive. -/
theorem ModalEquiv.trans {B₁ : BirelationalStructure W₁ K} {w₁ : W₁}
    {B₂ : BirelationalStructure W₂ K} {w₂ : W₂} {B₃ : BirelationalStructure W₃ K} {w₃ : W₃}
    (h₁₂ : ModalEquiv B₁ w₁ B₂ w₂) (h₂₃ : ModalEquiv B₂ w₂ B₃ w₃) :
    ModalEquiv B₁ w₁ B₃ w₃ :=
  fun φ ↦ (h₁₂ φ).trans (h₂₃ φ)

end ModalEquivSection

/-! ### Consecutions, Separability, and Modal Saturation -/

section ConsecutionsAndSaturation

variable {W : Type w} [PartialOrder W] {K : Type u}

/-- A world `w : W` *separates* the consecution $\langle \Gamma : \Delta \rangle$ in `B`
(`AiML.tex:413-414`) if `w` forces all of `Γ` and refutes all of `Δ`. -/
def Separates (B : BirelationalStructure W K) (w : W)
    (Γ Δ : Set (IntModalFormula K)) : Prop :=
  (∀ φ ∈ Γ, B.Forces w φ) ∧ ∀ ψ ∈ Δ, ¬ B.Forces w ψ

/-- Definitional expansion of `BirelationalStructure.Separates`. -/
lemma separates_def (B : BirelationalStructure W K) (w : W) (Γ Δ : Set (IntModalFormula K)) :
    B.Separates w Γ Δ = ((∀ φ ∈ Γ, B.Forces w φ) ∧ ∀ ψ ∈ Δ, ¬ B.Forces w ψ) := by rfl

@[simp, grind =]
theorem separates_iff {B : BirelationalStructure W K} {w : W} {Γ Δ : Set (IntModalFormula K)} :
    B.Separates w Γ Δ ↔ (∀ φ ∈ Γ, B.Forces w φ) ∧ ∀ ψ ∈ Δ, ¬ B.Forces w ψ := Iff.rfl

/-- Separation is antitone in both components of a consecution. -/
theorem Separates.mono_sets {B : BirelationalStructure W K} {w : W}
    {Γ Γ' Δ Δ' : Set (IntModalFormula K)} (hΓ : Γ' ⊆ Γ) (hΔ : Δ' ⊆ Δ)
    (h : B.Separates w Γ Δ) : B.Separates w Γ' Δ' :=
  ⟨fun φ hφ ↦ h.1 φ (hΓ hφ), fun ψ hψ ↦ h.2 ψ (hΔ hψ)⟩

/-- A consecution $\langle \Gamma : \Delta \rangle$ is *separable in `U : Set W`* if some world
`w ∈ U` separates `(Γ, Δ)`. -/
def SeparableIn (B : BirelationalStructure W K) (U : Set W)
    (Γ Δ : Set (IntModalFormula K)) : Prop :=
  ∃ w ∈ U, B.Separates w Γ Δ

/-- Definitional expansion of `BirelationalStructure.SeparableIn`. -/
lemma separableIn_def (B : BirelationalStructure W K) (U : Set W)
    (Γ Δ : Set (IntModalFormula K)) :
    B.SeparableIn U Γ Δ = (∃ w ∈ U, B.Separates w Γ Δ) := by rfl

@[simp, grind =]
theorem separableIn_iff {B : BirelationalStructure W K} {U : Set W}
    {Γ Δ : Set (IntModalFormula K)} :
    B.SeparableIn U Γ Δ ↔ ∃ w ∈ U, B.Separates w Γ Δ := Iff.rfl

/-- A consecution $\langle \Gamma : \Delta \rangle$ is *finitely separable in `U : Set W`* if every
finite subconsecution $\langle \Gamma' : \Delta' \rangle$ (`Γ' Δ' : Finset (IntModalFormula K)`) is
separable in `U`. -/
def FinitelySeparableIn (B : BirelationalStructure W K) (U : Set W)
    (Γ Δ : Set (IntModalFormula K)) : Prop :=
  ∀ (Γ' Δ' : Finset (IntModalFormula K)),
    (Γ' : Set (IntModalFormula K)) ⊆ Γ → (Δ' : Set (IntModalFormula K)) ⊆ Δ →
      B.SeparableIn U (Γ' : Set (IntModalFormula K)) (Δ' : Set (IntModalFormula K))

/-- Definitional expansion of `BirelationalStructure.FinitelySeparableIn`. -/
lemma finitelySeparableIn_def (B : BirelationalStructure W K) (U : Set W)
    (Γ Δ : Set (IntModalFormula K)) :
    B.FinitelySeparableIn U Γ Δ =
      (∀ (Γ' Δ' : Finset (IntModalFormula K)),
        (Γ' : Set (IntModalFormula K)) ⊆ Γ → (Δ' : Set (IntModalFormula K)) ⊆ Δ →
          B.SeparableIn U (Γ' : Set (IntModalFormula K)) (Δ' : Set (IntModalFormula K))) := by rfl

@[simp, grind =]
theorem finitelySeparableIn_iff {B : BirelationalStructure W K} {U : Set W}
    {Γ Δ : Set (IntModalFormula K)} :
    B.FinitelySeparableIn U Γ Δ ↔
      ∀ (Γ' Δ' : Finset (IntModalFormula K)),
        (Γ' : Set (IntModalFormula K)) ⊆ Γ → (Δ' : Set (IntModalFormula K)) ⊆ Δ →
          B.SeparableIn U (Γ' : Set (IntModalFormula K)) (Δ' : Set (IntModalFormula K)) := Iff.rfl

/-- Characterization of `BirelationalStructure.FinitelySeparableIn` via `Set.Finite` subsets. -/
theorem finitelySeparableIn_iff_forall_finite {B : BirelationalStructure W K} {U : Set W}
    {Γ Δ : Set (IntModalFormula K)} :
    B.FinitelySeparableIn U Γ Δ ↔
      ∀ (Γ₀ Δ₀ : Set (IntModalFormula K)),
        Γ₀ ⊆ Γ → Δ₀ ⊆ Δ → Γ₀.Finite → Δ₀.Finite → B.SeparableIn U Γ₀ Δ₀ := by
  refine ⟨fun h Γ₀ Δ₀ hΓ₀ hΔ₀ hfinΓ hfinΔ ↦ ?_,
    fun h Γ' Δ' hΓ' hΔ' ↦ h Γ' Δ' hΓ' hΔ' Γ'.finite_toSet Δ'.finite_toSet⟩
  simpa only [Set.Finite.coe_toFinset] using
    h hfinΓ.toFinset hfinΔ.toFinset (by simpa using hΓ₀) (by simpa using hΔ₀)

/-- Every consecution separable in `U` is finitely separable in `U`. -/
theorem SeparableIn.finitelySeparableIn {B : BirelationalStructure W K} {U : Set W}
    {Γ Δ : Set (IntModalFormula K)} (h : B.SeparableIn U Γ Δ) :
    B.FinitelySeparableIn U Γ Δ := by
  obtain ⟨w, hwU, hsep⟩ := h
  exact fun _ _ hΓ' hΔ' ↦ ⟨w, hwU, hsep.mono_sets hΓ' hΔ'⟩

/-- A world `w : W` *satisfies* a formula set `Ω` in `B` if `B.Separates w Ω ∅`. -/
def SatisfiesSet (B : BirelationalStructure W K) (w : W) (Ω : Set (IntModalFormula K)) : Prop :=
  B.Separates w Ω ∅

/-- Definitional expansion of `BirelationalStructure.SatisfiesSet`. -/
lemma satisfiesSet_def (B : BirelationalStructure W K) (w : W) (Ω : Set (IntModalFormula K)) :
    B.SatisfiesSet w Ω = B.Separates w Ω ∅ := by rfl

@[simp, grind =]
theorem satisfiesSet_iff {B : BirelationalStructure W K} {w : W} {Ω : Set (IntModalFormula K)} :
    B.SatisfiesSet w Ω ↔ ∀ φ ∈ Ω, B.Forces w φ := by
  simp [satisfiesSet_def]

/-- A world `w : W` *refutes* a formula set `Ω` in `B` if `B.Separates w ∅ Ω`. -/
def RefutesSet (B : BirelationalStructure W K) (w : W) (Ω : Set (IntModalFormula K)) : Prop :=
  B.Separates w ∅ Ω

/-- Definitional expansion of `BirelationalStructure.RefutesSet`. -/
lemma refutesSet_def (B : BirelationalStructure W K) (w : W) (Ω : Set (IntModalFormula K)) :
    B.RefutesSet w Ω = B.Separates w ∅ Ω := by rfl

@[simp, grind =]
theorem refutesSet_iff {B : BirelationalStructure W K} {w : W} {Ω : Set (IntModalFormula K)} :
    B.RefutesSet w Ω ↔ ∀ ψ ∈ Ω, ¬ B.Forces w ψ := by
  simp [refutesSet_def]

/-- A formula set `Ω` is *satisfiable in `U : Set W`* if `⟨Ω : ∅⟩` is separable in `U`. -/
def SatisfiableIn (B : BirelationalStructure W K) (U : Set W) (Ω : Set (IntModalFormula K)) :
    Prop :=
  B.SeparableIn U Ω ∅

/-- Definitional expansion of `BirelationalStructure.SatisfiableIn`. -/
lemma satisfiableIn_def (B : BirelationalStructure W K) (U : Set W)
    (Ω : Set (IntModalFormula K)) :
    B.SatisfiableIn U Ω = B.SeparableIn U Ω ∅ := by rfl

@[simp, grind =]
theorem satisfiableIn_iff {B : BirelationalStructure W K} {U : Set W}
    {Ω : Set (IntModalFormula K)} :
    B.SatisfiableIn U Ω ↔ ∃ w ∈ U, ∀ φ ∈ Ω, B.Forces w φ := by
  simp [satisfiableIn_def]

/-- A formula set `Ω` is *finitely satisfiable in `U : Set W`* if `⟨Ω : ∅⟩` is finitely separable
in `U`. -/
def FinitelySatisfiableIn (B : BirelationalStructure W K) (U : Set W)
    (Ω : Set (IntModalFormula K)) : Prop :=
  B.FinitelySeparableIn U Ω ∅

/-- Definitional expansion of `BirelationalStructure.FinitelySatisfiableIn`. -/
lemma finitelySatisfiableIn_def (B : BirelationalStructure W K) (U : Set W)
    (Ω : Set (IntModalFormula K)) :
    B.FinitelySatisfiableIn U Ω = B.FinitelySeparableIn U Ω ∅ := by rfl

@[simp, grind =]
theorem finitelySatisfiableIn_iff {B : BirelationalStructure W K} {U : Set W}
    {Ω : Set (IntModalFormula K)} :
    B.FinitelySatisfiableIn U Ω ↔
      ∀ Ω' : Finset (IntModalFormula K), (Ω' : Set (IntModalFormula K)) ⊆ Ω →
        ∃ w ∈ U, ∀ φ ∈ Ω', B.Forces w φ := by
  rw [finitelySatisfiableIn_def, finitelySeparableIn_iff]
  refine ⟨fun h Ω' hΩ' ↦ ?_, fun h Γ' Δ' hΓ' hΔ' ↦ ?_⟩
  · obtain ⟨w, hwU, hwΓ, -⟩ := h Ω' ∅ hΩ' (by simp)
    exact ⟨w, hwU, fun φ hφ ↦ hwΓ φ hφ⟩
  · have hΔ'_empty : (Δ' : Set (IntModalFormula K)) = ∅ := Set.subset_empty_iff.mp hΔ'
    obtain ⟨w, hwU, hwΓ⟩ := h Γ' hΓ'
    exact ⟨w, hwU, fun φ hφ ↦ hwΓ φ hφ, by simp [hΔ'_empty]⟩

/-- Characterization of `BirelationalStructure.FinitelySatisfiableIn` via `Set.Finite` subsets. -/
theorem finitelySatisfiableIn_iff_forall_finite {B : BirelationalStructure W K} {U : Set W}
    {Ω : Set (IntModalFormula K)} :
    B.FinitelySatisfiableIn U Ω ↔
      ∀ Ω₀ : Set (IntModalFormula K), Ω₀ ⊆ Ω → Ω₀.Finite → B.SatisfiableIn U Ω₀ := by
  simp only [finitelySatisfiableIn_iff, satisfiableIn_iff]
  refine ⟨fun h Ω₀ hsub hfin ↦ ?_, fun h Ω' hΩ' ↦ h Ω' hΩ' Ω'.finite_toSet⟩
  obtain ⟨w, hwU, hw⟩ := h hfin.toFinset (by simpa using hsub)
  exact ⟨w, hwU, fun φ hφ ↦ hw φ (hfin.mem_toFinset.mpr hφ)⟩

/-- Every formula set satisfiable in `U` is finitely satisfiable in `U`. -/
theorem SatisfiableIn.finitelySatisfiableIn {B : BirelationalStructure W K} {U : Set W}
    {Ω : Set (IntModalFormula K)} (h : B.SatisfiableIn U Ω) :
    B.FinitelySatisfiableIn U Ω :=
  SeparableIn.finitelySeparableIn h

/-- A subset `X : Set W` is *positively saturated* in `B` (Definition 4.5,
`AiML.tex:666-668`) if every formula set finitely satisfiable in `X` is satisfiable in `X`. -/
def IsPositivelySaturatedSet (B : BirelationalStructure W K) (X : Set W) : Prop :=
  ∀ Φ : Set (IntModalFormula K), B.FinitelySatisfiableIn X Φ → B.SatisfiableIn X Φ

/-- Definitional expansion of `BirelationalStructure.IsPositivelySaturatedSet`. -/
lemma isPositivelySaturatedSet_def (B : BirelationalStructure W K) (X : Set W) :
    B.IsPositivelySaturatedSet X =
      (∀ Φ : Set (IntModalFormula K), B.FinitelySatisfiableIn X Φ → B.SatisfiableIn X Φ) := by rfl

@[simp, grind =]
theorem isPositivelySaturatedSet_iff {B : BirelationalStructure W K} {X : Set W} :
    B.IsPositivelySaturatedSet X ↔
      ∀ Φ : Set (IntModalFormula K), B.FinitelySatisfiableIn X Φ → B.SatisfiableIn X Φ := Iff.rfl

/-- A subset `X : Set W` is *saturated* in `B` (Definition 4.5, `AiML.tex:669-670`) if
every consecution finitely separable in `X` is separable in `X`. -/
def IsSaturatedSet (B : BirelationalStructure W K) (X : Set W) : Prop :=
  ∀ Φ Ψ : Set (IntModalFormula K), B.FinitelySeparableIn X Φ Ψ → B.SeparableIn X Φ Ψ

/-- Definitional expansion of `BirelationalStructure.IsSaturatedSet`. -/
lemma isSaturatedSet_def (B : BirelationalStructure W K) (X : Set W) :
    B.IsSaturatedSet X =
      (∀ Φ Ψ : Set (IntModalFormula K), B.FinitelySeparableIn X Φ Ψ → B.SeparableIn X Φ Ψ) := by rfl

@[simp, grind =]
theorem isSaturatedSet_iff {B : BirelationalStructure W K} {X : Set W} :
    B.IsSaturatedSet X ↔
      ∀ Φ Ψ : Set (IntModalFormula K), B.FinitelySeparableIn X Φ Ψ → B.SeparableIn X Φ Ψ := Iff.rfl

/-- Every saturated subset `X : Set W` of a birelational model is positively saturated. -/
theorem IsSaturatedSet.isPositivelySaturatedSet {B : BirelationalStructure W K} {X : Set W}
    (hX : B.IsSaturatedSet X) : B.IsPositivelySaturatedSet X :=
  fun Φ hΦ ↦ hX Φ ∅ hΦ

/-- Every finite subset `X : Set W` of worlds in a birelational model is saturated. -/
theorem IsSaturatedSet.of_finite {B : BirelationalStructure W K} {X : Set W} (hX : X.Finite) :
    B.IsSaturatedSet X := by
  classical
  intro Φ Ψ hfin
  by_contra hnot
  let X₁ : Set W := {x ∈ X | ∃ φ ∈ Φ, ¬ B.Forces x φ}
  let X₂ : Set W := {x ∈ X | ∃ ψ ∈ Ψ, B.Forces x ψ}
  have _ : Finite X₁ := hX.subset fun _ hx ↦ hx.1
  have _ : Finite X₂ := hX.subset fun _ hx ↦ hx.1
  let f₁ : X₁ → IntModalFormula K := fun x ↦ x.2.2.choose
  let f₂ : X₂ → IntModalFormula K := fun x ↦ x.2.2.choose
  have hΓ₀ : Set.range f₁ ⊆ Φ := by
    rintro _ ⟨x, rfl⟩
    exact x.2.2.choose_spec.1
  have hΔ₀ : Set.range f₂ ⊆ Ψ := by
    rintro _ ⟨x, rfl⟩
    exact x.2.2.choose_spec.1
  obtain ⟨w, hwX, hwΓ, hwΔ⟩ :=
    (finitelySeparableIn_iff_forall_finite.mp hfin) (Set.range f₁) (Set.range f₂) hΓ₀ hΔ₀
      (Set.finite_range f₁) (Set.finite_range f₂)
  refine hnot ⟨w, hwX, ?_, ?_⟩
  · by_contra hwΦ
    push Not at hwΦ
    let x₁ : X₁ := ⟨w, hwX, hwΦ⟩
    exact x₁.2.2.choose_spec.2 (hwΓ (f₁ x₁) ⟨x₁, rfl⟩)
  · by_contra hwΨ
    push Not at hwΨ
    let x₂ : X₂ := ⟨w, hwX, hwΨ⟩
    exact hwΔ (f₂ x₂) ⟨x₂, rfl⟩ x₂.2.2.choose_spec.2

/-- Every finite subset `X : Set W` of worlds in a birelational model is positively saturated. -/
theorem IsPositivelySaturatedSet.of_finite {B : BirelationalStructure W K} {X : Set W}
    (hX : X.Finite) : B.IsPositivelySaturatedSet X :=
  (IsSaturatedSet.of_finite hX).isPositivelySaturatedSet

/-- A birelational model `B` is *modally saturated* (Definition 4.5, `AiML.tex:672-678`)
if for every world `w : W`, `B.relSucc w` is positively saturated while `Set.Ici w` and
`B.relUpSucc w` are both saturated. -/
def IsModallySaturated (B : BirelationalStructure W K) : Prop :=
  ∀ w : W,
    B.IsPositivelySaturatedSet (B.relSucc w) ∧
      B.IsSaturatedSet (Set.Ici w) ∧
      B.IsSaturatedSet (B.relUpSucc w)

/-- Definitional expansion of `BirelationalStructure.IsModallySaturated`. -/
lemma isModallySaturated_def (B : BirelationalStructure W K) :
    B.IsModallySaturated =
      (∀ w : W,
        B.IsPositivelySaturatedSet (B.relSucc w) ∧
          B.IsSaturatedSet (Set.Ici w) ∧
          B.IsSaturatedSet (B.relUpSucc w)) := by rfl

@[simp, grind =]
theorem isModallySaturated_iff {B : BirelationalStructure W K} :
    B.IsModallySaturated ↔
      ∀ w : W,
        B.IsPositivelySaturatedSet (B.relSucc w) ∧
          B.IsSaturatedSet (Set.Ici w) ∧
          B.IsSaturatedSet (B.relUpSucc w) := Iff.rfl

/-- In a modally saturated birelational model, every direct successor set `B.relSucc w` is
positively saturated. -/
theorem IsModallySaturated.isPositivelySaturatedSet_relSucc {B : BirelationalStructure W K}
    (hB : B.IsModallySaturated) (w : W) : B.IsPositivelySaturatedSet (B.relSucc w) :=
  (hB w).1

/-- In a modally saturated birelational model, every principal upset `Set.Ici w` is saturated. -/
theorem IsModallySaturated.isSaturatedSet_Ici {B : BirelationalStructure W K}
    (hB : B.IsModallySaturated) (w : W) : B.IsSaturatedSet (Set.Ici w) :=
  (hB w).2.1

/-- In a modally saturated birelational model, every upward-accessible successor set
`B.relUpSucc w` is saturated. -/
theorem IsModallySaturated.isSaturatedSet_relUpSucc {B : BirelationalStructure W K}
    (hB : B.IsModallySaturated) (w : W) : B.IsSaturatedSet (B.relUpSucc w) :=
  (hB w).2.2

/-- Whenever `B.relSucc w`, `Set.Ici w`, and `B.relUpSucc w` are finite for every world `w : W`,
the birelational model `B` is modally saturated (`AiML.tex:660-662`). -/
theorem IsModallySaturated.of_finite_sets {B : BirelationalStructure W K}
    (hsucc : ∀ w : W, (B.relSucc w).Finite) (hIci : ∀ w : W, (Set.Ici w).Finite)
    (hup : ∀ w : W, (B.relUpSucc w).Finite) : B.IsModallySaturated :=
  fun w ↦ ⟨.of_finite (hsucc w), .of_finite (hIci w), .of_finite (hup w)⟩

/-- Every birelational model over a finite world poset `W` is modally saturated. -/
theorem IsModallySaturated.of_finite [Finite W] (B : BirelationalStructure W K) :
    B.IsModallySaturated :=
  IsModallySaturated.of_finite_sets (B := B)
    (fun _ ↦ Set.toFinite _) (fun _ ↦ Set.toFinite _) (fun _ ↦ Set.toFinite _)

end ConsecutionsAndSaturation

end BirelationalStructure

end BirelationalSemantics

end Papers.arxiv_2606_31879
