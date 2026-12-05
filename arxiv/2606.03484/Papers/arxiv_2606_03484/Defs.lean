module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Omar Y. A. A. Taher,
   "Optimizing Proof-Search via Linearization for Gödel-Löb Logic with Tree-Hypersequents",
   arXiv:2606.03484, https://arxiv.org/abs/2606.03484, DOI:
   https://doi.org/10.4204/EPTCS.454.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Correspondence
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Prod

/-!
# Gödel–Löb Logic Syntax, Relational Models, and Labeled Tree Sequents

This module formalizes the syntax and relational Kripke semantics of Gödel–Löb provability logic
$\mathsf{GL}$, together with directed relational trees, labeled tree sequents, flat and line
sequents, bottom-up sequent constructors, sequent composition, and semantic interpretation of tree
sequents over $\mathsf{GL}$-models under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03484.Formula`: modal formulas ($p, \bot, \varphi \to \psi, \Box \varphi$),
  with `Formula.neg`, `Formula.symbolLength`, `Formula.subformulas`, and `Formula.toModalFormula`.
- `Papers.arxiv_2606_03484.GLModel`: non-empty transitive conversely well-founded relational
  models, with `GLModel.Satisfies`, `GLModel.Models`, `GLModel.models_lob`, `Formula.IsValid`, and
  `Papers.arxiv_2606_03484.GLSet`.
- `Papers.arxiv_2606_03484.IsRelWalk`, `Papers.arxiv_2606_03484.IsRelTree`: directed walks and
  rooted directed trees of relational atoms, with root uniqueness, depth grading, and acyclicity.
- `Papers.arxiv_2606_03484.TreeSequent`: labeled tree sequents $\mathcal{T}, \Gamma \vdash \Delta$
  with `TreeSequent.labels`, `TreeSequent.root`, `TreeSequent.IsLeaf`, `TreeSequent.IsFlat`,
  `TreeSequent.IsLine`, `TreeSequent.IsInitial`, `TreeSequent.size`, `TreeSequent.scomp`,
  `TreeSequent.SatisfiedBy`, and `TreeSequent.IsValid`.

## Source correspondence

- `sec-logical-prelims.tex`: `Formula`, `GLModel`, `GLModel.Satisfies`,
  `GLModel.Models`, `GLModel.models_lob`, `Formula.IsValid`, `GLSet`.
- `sec-tree-sequents.tex`: `relLabels`, `formLabels`, `slice`,
  `IsRelWalk`, `IsRelTree`, `TreeSequent`, `TreeSequent.IsFlat`, `TreeSequent.IsLine`,
  `TreeSequent.IsInitial`, `TreeSequent.mkOfSharedRootPaths`, `TreeSequent.scomp`, `Assignment`,
  `TreeSequent.SatisfiedBy`, `TreeSequent.IsValid`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_03484

section SyntaxAndSemantics

universe u v w w'

/-- Modal formulas of Gödel–Löb logic ($p$, $\bot$, $\varphi \to \psi$, $\Box \varphi$). -/
inductive Formula (Atm : Type u) : Type u
  /-- Atomic proposition $p \in \mathsf{Atm}$. -/
  | var (p : Atm) : Formula Atm
  /-- Falsum constant $\bot$. -/
  | bot : Formula Atm
  /-- Material implication $\varphi \to \psi$. -/
  | imp (φ ψ : Formula Atm) : Formula Atm
  /-- Provability / necessity modality $\Box \varphi$. -/
  | box (φ : Formula Atm) : Formula Atm
  deriving DecidableEq

namespace Formula

variable {Atm : Type u}

instance instInhabited (Atm : Type u) : Inhabited (Formula Atm) := ⟨.bot⟩

instance instNontrivial (Atm : Type u) : Nontrivial (Formula Atm) :=
  ⟨⟨.bot, .box .bot, by rintro ⟨⟩⟩⟩

/-- Derived negation $\neg \varphi := \varphi \to \bot$. -/
def neg (φ : Formula Atm) : Formula Atm := φ.imp .bot

lemma neg_def (φ : Formula Atm) : φ.neg = φ.imp .bot := rfl

@[simp, grind =] theorem neg_inj {φ ψ : Formula Atm} : φ.neg = ψ.neg ↔ φ = ψ := by simp [neg_def]

/-- Number of syntactic symbols $|\varphi|$ occurring in a formula $\varphi$. -/
@[simp, grind =] def symbolLength : Formula Atm → ℕ
  | .var _ | .bot => 1
  | .imp φ ψ => φ.symbolLength + ψ.symbolLength + 1
  | .box φ => φ.symbolLength + 1

lemma symbolLength_def (φ : Formula Atm) :
    φ.symbolLength = match φ with
      | .var _ | .bot => 1
      | .imp ψ χ => ψ.symbolLength + χ.symbolLength + 1
      | .box ψ => ψ.symbolLength + 1 := by cases φ <;> rfl

@[simp, grind =] theorem symbolLength_neg (φ : Formula Atm) :
    φ.neg.symbolLength = φ.symbolLength + 2 := by simp [neg_def]

theorem symbolLength_pos (φ : Formula Atm) : 0 < φ.symbolLength := by cases φ <;> simp

/-- Finite set $\mathsf{sufo}(\varphi)$ of all subformulas of $\varphi$. -/
noncomputable def subformulas : Formula Atm → Finset (Formula Atm)
  | .var p => {.var p}
  | .bot => {.bot}
  | .imp φ ψ => by classical exact insert (.imp φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .box φ => by classical exact insert (.box φ) φ.subformulas

@[simp, grind =] theorem subformulas_var (p : Atm) : (var p).subformulas = {var p} := rfl
@[simp, grind =] theorem subformulas_bot : (bot : Formula Atm).subformulas = {bot} := rfl
@[grind =] theorem mem_subformulas_var {χ : Formula Atm} {p : Atm} :
    χ ∈ (var p).subformulas ↔ χ = var p := by simp [subformulas]
@[grind =] theorem mem_subformulas_bot {χ : Formula Atm} :
    χ ∈ (bot : Formula Atm).subformulas ↔ χ = bot := by simp [subformulas]

@[simp, grind =] theorem mem_subformulas_imp {χ φ ψ : Formula Atm} :
    χ ∈ (φ.imp ψ).subformulas ↔ χ = φ.imp ψ ∨ χ ∈ φ.subformulas ∨ χ ∈ ψ.subformulas := by
  classical change χ ∈ insert (φ.imp ψ) (φ.subformulas ∪ ψ.subformulas) ↔ _; simp

@[simp, grind =] theorem mem_subformulas_box {χ φ : Formula Atm} :
    χ ∈ φ.box.subformulas ↔ χ = φ.box ∨ χ ∈ φ.subformulas := by
  classical change χ ∈ insert φ.box φ.subformulas ↔ _; simp

lemma subformulas_def [DecidableEq Atm] (φ : Formula Atm) :
    φ.subformulas = match φ with
      | .var p => {.var p} | .bot => {.bot}
      | .imp ψ χ => insert (.imp ψ χ) (ψ.subformulas ∪ χ.subformulas)
      | .box ψ => insert (.box ψ) ψ.subformulas := by ext θ; cases φ <;> simp

theorem mem_subformulas_iff {χ φ : Formula Atm} :
    χ ∈ φ.subformulas ↔ χ = φ ∨ match φ with
      | .var _ | .bot => False
      | .imp ψ₁ ψ₂ => χ ∈ ψ₁.subformulas ∨ χ ∈ ψ₂.subformulas
      | .box ψ => χ ∈ ψ.subformulas := by cases φ <;> simp

@[simp] theorem self_mem_subformulas (φ : Formula Atm) : φ ∈ φ.subformulas := by cases φ <;> simp

theorem subformulas_nonempty (φ : Formula Atm) : φ.subformulas.Nonempty :=
  ⟨φ, φ.self_mem_subformulas⟩

theorem left_mem_subformulas_imp (φ ψ : Formula Atm) : φ ∈ (φ.imp ψ).subformulas := by simp
theorem right_mem_subformulas_imp (φ ψ : Formula Atm) : ψ ∈ (φ.imp ψ).subformulas := by simp
theorem mem_subformulas_box_self (φ : Formula Atm) : φ ∈ φ.box.subformulas := by simp

/-- Subformula sets are upward transitive: $\chi \in \mathsf{sufo}(\varphi) \implies
\mathsf{sufo}(\chi) \subseteq \mathsf{sufo}(\varphi)$. -/
theorem subformulas_subset_of_mem {χ φ : Formula Atm} (h : χ ∈ φ.subformulas) :
    χ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | var _ => rw [mem_subformulas_var] at h; subst h; exact Finset.Subset.refl _
  | bot => rw [mem_subformulas_bot] at h; subst h; exact Finset.Subset.refl _
  | imp _ _ ih₁ ih₂ =>
      rcases mem_subformulas_imp.mp h with rfl | h₁ | h₂
      · exact Finset.Subset.refl _
      · exact fun _ hθ ↦ mem_subformulas_imp.mpr (Or.inr (Or.inl (ih₁ h₁ hθ)))
      · exact fun _ hθ ↦ mem_subformulas_imp.mpr (Or.inr (Or.inr (ih₂ h₂ hθ)))
  | box _ ih =>
      rcases mem_subformulas_box.mp h with rfl | hψ
      · exact Finset.Subset.refl _
      · exact fun _ hθ ↦ mem_subformulas_box.mpr (Or.inr (ih hψ hθ))

theorem mem_subformulas_trans {θ χ φ : Formula Atm} (h₁ : θ ∈ χ.subformulas)
    (h₂ : χ ∈ φ.subformulas) : θ ∈ φ.subformulas := subformulas_subset_of_mem h₂ h₁

theorem symbolLength_le_of_mem_subformulas {χ φ : Formula Atm} (h : χ ∈ φ.subformulas) :
    χ.symbolLength ≤ φ.symbolLength := by
  induction φ with
  | var _ => rw [mem_subformulas_var] at h; subst h; exact le_rfl
  | bot => rw [mem_subformulas_bot] at h; subst h; exact le_rfl
  | imp _ _ ih₁ ih₂ =>
      rcases mem_subformulas_imp.mp h with rfl | h₁ | h₂
      · exact le_rfl
      · have := ih₁ h₁; simp only [symbolLength]; omega
      · have := ih₂ h₂; simp only [symbolLength]; omega
  | box _ ih =>
      rcases mem_subformulas_box.mp h with rfl | hψ
      · exact le_rfl
      · have := ih hψ; simp only [symbolLength]; omega

/-- Bound $|\mathsf{sufo}(\varphi)| \le |\varphi|$ on distinct subformulas. -/
theorem card_subformulas_le_symbolLength (φ : Formula Atm) :
    φ.subformulas.card ≤ φ.symbolLength := by
  classical induction φ with
  | var _ | bot => simp
  | imp ψ₁ ψ₂ _ _ =>
      have hcard : (ψ₁.imp ψ₂).subformulas.card ≤ (ψ₁.subformulas ∪ ψ₂.subformulas).card + 1 :=
        Finset.card_insert_le _ _
      have hunion := Finset.card_union_le ψ₁.subformulas ψ₂.subformulas
      simp only [symbolLength]; omega
  | box ψ _ =>
      have hcard : ψ.box.subformulas.card ≤ ψ.subformulas.card + 1 := Finset.card_insert_le _ _
      simp only [symbolLength]; omega

/-- Canonical syntactic embedding of `Formula Atm` into `ModalFormula Atm`. -/
@[simp, grind =] def toModalFormula : Formula Atm → ModalFormula Atm
  | .var p => .var p | .bot => .bot
  | .imp φ ψ => φ.toModalFormula.imp ψ.toModalFormula
  | .box φ => φ.toModalFormula.box

lemma toModalFormula_def (φ : Formula Atm) :
    φ.toModalFormula = match φ with
      | .var p => .var p | .bot => .bot
      | .imp ψ χ => ψ.toModalFormula.imp χ.toModalFormula
      | .box ψ => ψ.toModalFormula.box := by cases φ <;> rfl

theorem toModalFormula_injective : Function.Injective (toModalFormula (Atm := Atm)) := by
  intro φ ψ h; induction φ generalizing ψ with
  | var _ => cases ψ with
    | var _ => exact congrArg var (ModalFormula.var.inj h)
    | imp _ _ => simp [ModalFormula.imp_def] at h
    | bot | box _ => nomatch h
  | bot => cases ψ with
    | bot => rfl | imp _ _ => simp [ModalFormula.imp_def] at h | var _ | box _ => nomatch h
  | imp _ _ ih₁ ih₂ => cases ψ with
    | imp _ _ =>
        injection h with h₁ h₂; injection h₁ with h₁'; exact congrArg₂ imp (ih₁ h₁') (ih₂ h₂)
    | var _ | bot | box _ => simp [ModalFormula.imp_def] at h
  | box _ ih => cases ψ with
    | box _ => exact congrArg box (ih (ModalFormula.box.inj h))
    | imp _ _ => simp [ModalFormula.imp_def] at h
    | var _ | bot => nomatch h

end Formula

/-- Relational model $\mathbf{M} = (\mathbf{W}, \mathbf{R}, \mathbf{V})$ for Gödel–Löb logic. -/
structure GLModel.{u', w''} (Atm : Type u') : Type (max u' (w'' + 1)) where
  /-- Non-empty carrier of worlds $\mathbf{W}$. -/
  World : Type w''
  /-- Non-emptiness witness for $\mathbf{W}$. -/
  [nonemptyWorld : Nonempty World]
  /-- Accessibility relation $\mathbf{R} \subseteq \mathbf{W} \times \mathbf{W}$. -/
  rel : SetRel World World
  /-- Transitivity of $\mathbf{R}$. -/
  isTrans_rel : rel.IsTrans
  /-- Converse well-foundedness of $\mathbf{R}$. -/
  convWellFounded_rel : WellFounded (fun v u : World ↦ (u, v) ∈ rel)
  /-- Atomic valuation $\mathbf{V} : \mathsf{Atm} \to 2^{\mathbf{W}}$. -/
  val : Atm → Set World

attribute [instance] GLModel.nonemptyWorld GLModel.isTrans_rel

namespace GLModel

variable {Atm : Type u}

theorem rel_trans (M : GLModel.{u, w} Atm) {u v z : M.World}
    (h₁ : (u, v) ∈ M.rel) (h₂ : (v, z) ∈ M.rel) : (u, z) ∈ M.rel := M.rel.trans h₁ h₂
theorem rel_irrefl (M : GLModel.{u, w} Atm) (w : M.World) : (w, w) ∉ M.rel :=
  (WellFounded.irrefl M.convWellFounded_rel).irrefl w
theorem rel_asymm (M : GLModel.{u, w} Atm) {u v : M.World} (h : (u, v) ∈ M.rel) : (v, u) ∉ M.rel :=
  fun hvu ↦ M.rel_irrefl u (M.rel_trans h hvu)

/-- Constructs a `GLModel` on a finite non-empty carrier from an irreflexive transitive relation. -/
def ofFiniteIrreflTrans {W : Type w} [Nonempty W] [Finite W] (R : SetRel W W)
    (hTrans : R.IsTrans) (hIrrefl : ∀ w : W, (w, w) ∉ R) (val : Atm → Set W) :
    GLModel.{u, w} Atm where
  World := W
  rel := R
  isTrans_rel := by exact hTrans
  convWellFounded_rel := by
    have := hTrans
    have : IsTrans W (fun v u : W ↦ (u, v) ∈ R) := ⟨fun _ _ _ h₁ h₂ ↦ R.trans h₂ h₁⟩
    have : Std.Irrefl (fun v u : W ↦ (u, v) ∈ R) := ⟨hIrrefl⟩
    exact Finite.wellFounded_of_trans_of_irrefl (fun v u : W ↦ (u, v) ∈ R)
  val := val

/-- Constructs a `GLModel` on a finite non-empty world type from an acyclic edge relation $E$. -/
def ofTransClosure {W : Type w} [Nonempty W] [Finite W] (E : W → W → Prop)
    (hAcyc : ∀ w : W, ¬ Relation.TransGen E w w) (val : Atm → Set W) : GLModel.{u, w} Atm :=
  ofFiniteIrreflTrans {p : W × W | Relation.TransGen E p.1 p.2}
    (by exact ⟨fun _ _ _ h₁ h₂ ↦ Relation.TransGen.trans h₁ h₂⟩) (by exact hAcyc) val

@[simp] theorem mem_ofTransClosure_rel_iff {W : Type w} [Nonempty W] [Finite W] {E : W → W → Prop}
    {hAcyc : ∀ w : W, ¬ Relation.TransGen E w w} {val : Atm → Set W} {u v : W} :
    (u, v) ∈ (ofTransClosure E hAcyc val).rel ↔ Relation.TransGen E u v := Iff.rfl

/-- Pointwise satisfaction $\mathbf{M}, w \models \varphi$ of a formula at world $w$. -/
def Satisfies (M : GLModel.{u, w} Atm) (w : M.World) : Formula Atm → Prop
  | .var p => w ∈ M.val p | .bot => False
  | .imp φ ψ => M.Satisfies w φ → M.Satisfies w ψ
  | .box φ => ∀ u : M.World, (w, u) ∈ M.rel → M.Satisfies u φ

lemma satisfies_def (M : GLModel.{u, w} Atm) (w : M.World) (φ : Formula Atm) :
    M.Satisfies w φ = match φ with
      | .var p => w ∈ M.val p | .bot => False
      | .imp ψ χ => M.Satisfies w ψ → M.Satisfies w χ
      | .box ψ => ∀ u : M.World, (w, u) ∈ M.rel → M.Satisfies u ψ := by cases φ <;> rfl

@[simp, grind =] theorem satisfies_var {M : GLModel.{u, w} Atm} {w : M.World} {p : Atm} :
    M.Satisfies w (.var p) ↔ w ∈ M.val p := Iff.rfl
@[simp] theorem not_satisfies_bot (M : GLModel.{u, w} Atm) (w : M.World) :
    ¬ M.Satisfies w .bot := id
@[simp, grind =] theorem satisfies_imp {M : GLModel.{u, w} Atm} {w : M.World} {φ ψ : Formula Atm} :
    M.Satisfies w (φ.imp ψ) ↔ (M.Satisfies w φ → M.Satisfies w ψ) := Iff.rfl
theorem satisfies_imp_iff_not_or {M : GLModel.{u, w} Atm} {w : M.World} {φ ψ : Formula Atm} :
    M.Satisfies w (φ.imp ψ) ↔ ¬ M.Satisfies w φ ∨ M.Satisfies w ψ := by
  classical exact imp_iff_not_or
@[simp, grind =] theorem satisfies_box {M : GLModel.{u, w} Atm} {w : M.World} {φ : Formula Atm} :
    M.Satisfies w φ.box ↔ ∀ u : M.World, (w, u) ∈ M.rel → M.Satisfies u φ := Iff.rfl
@[simp, grind =] theorem satisfies_neg {M : GLModel.{u, w} Atm} {w : M.World} {φ : Formula Atm} :
    M.Satisfies w φ.neg ↔ ¬ M.Satisfies w φ := Iff.rfl

theorem satisfies_iff_modalFormula (M : GLModel.{u, w} Atm) (w : M.World) (φ : Formula Atm) :
    M.Satisfies w φ ↔ φ.toModalFormula.Satisfies M.rel M.val w := by
  induction φ generalizing w with
  | var _ | bot => rfl | imp _ _ ihφ ihψ => simp [ihφ, ihψ] | box _ ih => simp [ih]

/-- Model-wide truth $\mathbf{M} \models \varphi$: $\varphi$ holds at all worlds of $\mathbf{M}$. -/
def Models (M : GLModel.{u, w} Atm) (φ : Formula Atm) : Prop := ∀ w : M.World, M.Satisfies w φ
lemma models_def (M : GLModel.{u, w} Atm) (φ : Formula Atm) :
    M.Models φ = ∀ w : M.World, M.Satisfies w φ := rfl
@[simp, grind =] theorem models_iff {M : GLModel.{u, w} Atm} {φ : Formula Atm} :
    M.Models φ ↔ ∀ w : M.World, M.Satisfies w φ := Iff.rfl

theorem models_iff_validInModel (M : GLModel.{u, w} Atm) (φ : Formula Atm) :
    M.Models φ ↔ φ.toModalFormula.ValidInModel M.rel M.val := by simp [satisfies_iff_modalFormula]
theorem models_box_imp_dist (M : GLModel.{u, w} Atm) (φ ψ : Formula Atm) :
    M.Models ((φ.imp ψ).box.imp (φ.box.imp ψ.box)) := fun _ hfg hf u hwu ↦ hfg u hwu (hf u hwu)
theorem models_four (M : GLModel.{u, w} Atm) (φ : Formula Atm) : M.Models (φ.box.imp φ.box.box) :=
  fun _ hbox _ hwu v huv ↦ hbox v (M.rel_trans hwu huv)

/-- Soundness of Löb's axiom $\Box(\Box \varphi \to \varphi) \to \Box \varphi$ on `GLModel`s. -/
theorem models_lob (M : GLModel.{u, w} Atm) (φ : Formula Atm) :
    M.Models ((φ.box.imp φ).box.imp φ.box) := fun w hlob u ↦
  M.convWellFounded_rel.induction (C := fun y ↦ (w, y) ∈ M.rel → M.Satisfies y φ) u
    fun y ih hwy ↦ hlob y hwy fun z hyz ↦ ih z hyz (M.rel_trans hwy hyz)

/-- Reindexes the world carrier of a `GLModel` along a bijection $e : \mathbf{W} \simeq W'$. -/
def reindex (M : GLModel.{u, w} Atm) {W' : Type w'} (e : M.World ≃ W') : GLModel.{u, w'} Atm where
  World := W'
  nonemptyWorld := M.nonemptyWorld.map e
  rel := {p : W' × W' | (e.symm p.1, e.symm p.2) ∈ M.rel}
  isTrans_rel := by exact ⟨fun _ _ _ h₁ h₂ ↦ M.rel_trans h₁ h₂⟩
  convWellFounded_rel := by exact InvImage.wf e.symm M.convWellFounded_rel
  val p := {w' : W' | e.symm w' ∈ M.val p}

@[simp] theorem reindex_satisfies_iff (M : GLModel.{u, w} Atm) {W' : Type w'} (e : M.World ≃ W')
    (w : M.World) (φ : Formula Atm) : (M.reindex e).Satisfies (e w) φ ↔ M.Satisfies w φ := by
  induction φ generalizing w with
  | var p => change e.symm (e w) ∈ M.val p ↔ w ∈ M.val p; rw [e.symm_apply_apply]
  | bot => rfl
  | imp _ _ ihφ ihψ => simp only [Satisfies, ihφ, ihψ]
  | box φ ih =>
      simp only [Satisfies]; refine ⟨fun h u hwu ↦ (ih u).mp (h (e u) ?_), fun h u' hwu' ↦ ?_⟩
      · change (e.symm (e w), e.symm (e u)) ∈ M.rel; rwa [e.symm_apply_apply, e.symm_apply_apply]
      · obtain ⟨u, rfl⟩ := e.surjective u'
        have hwu : (e.symm (e w), e.symm (e u)) ∈ M.rel := hwu'
        rw [e.symm_apply_apply, e.symm_apply_apply] at hwu; exact (ih u).mpr (h u hwu)

@[grind =] theorem reindex_models_iff (M : GLModel.{u, w} Atm) {W' : Type w'}
    (e : M.World ≃ W') (φ : Formula Atm) : (M.reindex e).Models φ ↔ M.Models φ := by
  refine ⟨fun h w ↦ (M.reindex_satisfies_iff e w φ).mp (h (e w)), fun h w' ↦ ?_⟩
  obtain ⟨w, rfl⟩ := e.surjective w'; exact (M.reindex_satisfies_iff e w φ).mpr (h w)

theorem exists_glModel_zero_of_finite (M : GLModel.{u, w} Atm) [Finite M.World] :
    ∃ M₀ : GLModel.{u, 0} Atm, ∀ φ : Formula Atm, M₀.Models φ ↔ M.Models φ := by
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin M.World; exact ⟨M.reindex e, M.reindex_models_iff e⟩

theorem exists_glModel_zero_not_models_of_finite (M : GLModel.{u, w} Atm) [Finite M.World]
    {φ : Formula Atm} (h : ¬ M.Models φ) : ∃ M₀ : GLModel.{u, 0} Atm, ¬ M₀.Models φ := by
  obtain ⟨M₀, hM₀⟩ := M.exists_glModel_zero_of_finite; exact ⟨M₀, fun h₀ ↦ h ((hM₀ φ).mp h₀)⟩

end GLModel

namespace Formula

variable {Atm : Type u}

/-- Validity $\models \varphi$ of a formula across all `GLModel`s in universe $0$. -/
def IsValid (φ : Formula Atm) : Prop := ∀ M : GLModel.{u, 0} Atm, M.Models φ
lemma isValid_def (φ : Formula Atm) : φ.IsValid = ∀ M : GLModel.{u, 0} Atm, M.Models φ := rfl
@[simp, grind =] theorem isValid_iff {φ : Formula Atm} :
    φ.IsValid ↔ ∀ M : GLModel.{u, 0} Atm, M.Models φ := Iff.rfl

/-- Universe-polymorphic validity of $\varphi$ across all `GLModel`s in `Type w`. -/
def IsValidUniv (φ : Formula Atm) : Prop := ∀ M : GLModel.{u, w} Atm, M.Models φ
lemma isValidUniv_def (φ : Formula Atm) :
    IsValidUniv.{u, w} φ = ∀ M : GLModel.{u, w} Atm, M.Models φ := rfl
@[simp, grind =] theorem isValidUniv_iff {φ : Formula Atm} :
    IsValidUniv.{u, w} φ ↔ ∀ M : GLModel.{u, w} Atm, M.Models φ := Iff.rfl

theorem IsValidUniv.isValid {φ : Formula Atm} (h : IsValidUniv.{u, w} φ) : φ.IsValid := fun M ↦
  (M.reindex_models_iff (Equiv.ulift.{w, 0}).symm φ).mp (h (M.reindex (Equiv.ulift.{w, 0}).symm))

theorem isValidUniv_lob (φ : Formula Atm) :
    IsValidUniv.{u, w} ((φ.box.imp φ).box.imp φ.box) := fun M ↦ M.models_lob φ
theorem isValid_lob (φ : Formula Atm) : ((φ.box.imp φ).box.imp φ.box).IsValid :=
  (isValidUniv_lob.{u, 0} φ).isValid

end Formula

/-- Gödel–Löb logic $\mathsf{GL} \subset \mathscr{L}$, defined as the set of all valid formulas. -/
def GLSet (Atm : Type u) : Set (Formula Atm) := {φ | φ.IsValid}
lemma glSet_def (Atm : Type u) : GLSet Atm = {φ | φ.IsValid} := rfl
@[simp, grind =] theorem mem_glSet_iff {Atm : Type u} {φ : Formula Atm} :
    φ ∈ GLSet Atm ↔ φ.IsValid := Iff.rfl

theorem lob_mem_glSet {Atm : Type u} (φ : Formula Atm) :
    (φ.box.imp φ).box.imp φ.box ∈ GLSet Atm := Formula.isValid_lob φ

theorem bot_not_mem_glSet (Atm : Type u) : (.bot : Formula Atm) ∉ GLSet Atm := fun h ↦ by
  let M : GLModel.{u, 0} Atm := GLModel.ofFiniteIrreflTrans (W := PUnit) ∅
    ⟨fun _ _ _ h₁ _ ↦ False.elim h₁⟩ (fun _ h₀ ↦ h₀) (fun _ ↦ ∅)
  exact M.not_satisfies_bot PUnit.unit (h M PUnit.unit)

end SyntaxAndSemantics

section DirectedTrees

universe u v

variable {Atm : Type u} {Lab : Type v}

/-- Set $\mathsf{Lab}(\mathcal{T})$ of all labels occurring in a finite set $\mathcal{T}$ of
relational atoms. -/
noncomputable def relLabels (T : Finset (Lab × Lab)) : Finset Lab := by
  classical exact T.image Prod.fst ∪ T.image Prod.snd

@[simp, grind =] theorem mem_relLabels_iff {T : Finset (Lab × Lab)} {x : Lab} :
    x ∈ relLabels T ↔ ∃ y : Lab, (x, y) ∈ T ∨ (y, x) ∈ T := by
  classical change x ∈ T.image Prod.fst ∪ T.image Prod.snd ↔ _
  simp only [Finset.mem_union, Finset.mem_image, Prod.exists]; grind

lemma relLabels_def [DecidableEq Lab] (T : Finset (Lab × Lab)) :
    relLabels T = T.image Prod.fst ∪ T.image Prod.snd := by
  ext x; simp only [mem_relLabels_iff, Finset.mem_union, Finset.mem_image, Prod.exists]; grind

theorem fst_mem_relLabels {T : Finset (Lab × Lab)} {x y : Lab} (h : (x, y) ∈ T) :
    x ∈ relLabels T := mem_relLabels_iff.mpr ⟨y, Or.inl h⟩
theorem snd_mem_relLabels {T : Finset (Lab × Lab)} {x y : Lab} (h : (x, y) ∈ T) :
    y ∈ relLabels T := mem_relLabels_iff.mpr ⟨x, Or.inr h⟩
@[simp] theorem relLabels_empty : relLabels (∅ : Finset (Lab × Lab)) = ∅ := by ext x; simp

@[simp, grind =] theorem relLabels_nonempty_iff {T : Finset (Lab × Lab)} :
    (relLabels T).Nonempty ↔ T.Nonempty := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨⟨x, _⟩, hxy⟩ ↦ ⟨x, fst_mem_relLabels hxy⟩⟩
  rcases mem_relLabels_iff.mp hx with ⟨y, h | h⟩
  · exact ⟨(x, y), h⟩
  · exact ⟨(y, x), h⟩

theorem relLabels_mono {T₁ T₂ : Finset (Lab × Lab)} (h : T₁ ⊆ T₂) :
    relLabels T₁ ⊆ relLabels T₂ := fun _ hx ↦ by
  rcases mem_relLabels_iff.mp hx with ⟨_, h₁ | h₂⟩
  · exact fst_mem_relLabels (h h₁)
  · exact snd_mem_relLabels (h h₂)

/-- Set $\mathsf{Lab}(\Gamma)$ of labels occurring in a finite set $\Gamma$ of labeled formulas. -/
noncomputable def formLabels (Γ : Finset (Lab × Formula Atm)) : Finset Lab := by
  classical exact Γ.image Prod.fst

@[simp, grind =] theorem mem_formLabels_iff {Γ : Finset (Lab × Formula Atm)} {x : Lab} :
    x ∈ formLabels Γ ↔ ∃ φ : Formula Atm, (x, φ) ∈ Γ := by
  classical change x ∈ Γ.image Prod.fst ↔ _; simp only [Finset.mem_image, Prod.exists]; grind

lemma formLabels_def [DecidableEq Lab] (Γ : Finset (Lab × Formula Atm)) :
    formLabels Γ = Γ.image Prod.fst := by
  ext x; simp only [mem_formLabels_iff, Finset.mem_image, Prod.exists]; grind

@[simp] theorem formLabels_empty : formLabels (∅ : Finset (Lab × Formula Atm)) = ∅ := by ext x; simp
@[simp] theorem formLabels_singleton (x : Lab) (φ : Formula Atm) :
    formLabels ({(x, φ)} : Finset (Lab × Formula Atm)) = {x} := by ext y; simp

/-- Combined formula-label set $\mathsf{Lab}(\Gamma, \Delta)$ of $\Gamma$ and $\Delta$. -/
noncomputable def seqFormLabels (Γ Δ : Finset (Lab × Formula Atm)) : Finset Lab := by
  classical exact formLabels (Γ ∪ Δ)

@[simp, grind =] theorem mem_seqFormLabels_iff {Γ Δ : Finset (Lab × Formula Atm)} {x : Lab} :
    x ∈ seqFormLabels Γ Δ ↔ x ∈ formLabels Γ ∨ x ∈ formLabels Δ := by
  classical change x ∈ formLabels (Γ ∪ Δ) ↔ _
  simp only [mem_formLabels_iff, Finset.mem_union, exists_or]

theorem seqFormLabels_eq_formLabels_union [DecidableEq Lab] [DecidableEq Atm]
    (Γ Δ : Finset (Lab × Formula Atm)) : seqFormLabels Γ Δ = formLabels (Γ ∪ Δ) := by
  ext x; simp only [mem_seqFormLabels_iff, mem_formLabels_iff, Finset.mem_union, exists_or]

/-- Adjoins a labeled formula $(x, \varphi)$ to $\Gamma$ without `[DecidableEq]` constraints. -/
noncomputable def insertForm (x : Lab) (φ : Formula Atm)
    (Γ : Finset (Lab × Formula Atm)) : Finset (Lab × Formula Atm) := by
  classical exact insert (x, φ) Γ

@[simp, grind =] theorem mem_insertForm_iff {x : Lab} {φ : Formula Atm}
    {Γ : Finset (Lab × Formula Atm)} {p : Lab × Formula Atm} :
    p ∈ insertForm x φ Γ ↔ p = (x, φ) ∨ p ∈ Γ := by
  classical change p ∈ insert (x, φ) Γ ↔ _; simp

theorem mem_seqFormLabels_insertForm_left {x y : Lab} {φ : Formula Atm}
    {Γ Δ : Finset (Lab × Formula Atm)} :
    y ∈ seqFormLabels (insertForm x φ Γ) Δ ↔ y = x ∨ y ∈ seqFormLabels Γ Δ := by
  simp [mem_seqFormLabels_iff, mem_formLabels_iff, mem_insertForm_iff, exists_or, or_assoc]

theorem mem_seqFormLabels_insertForm_right {x y : Lab} {φ : Formula Atm}
    {Γ Δ : Finset (Lab × Formula Atm)} :
    y ∈ seqFormLabels Γ (insertForm x φ Δ) ↔ y = x ∨ y ∈ seqFormLabels Γ Δ := by
  simp [mem_seqFormLabels_iff, mem_formLabels_iff, mem_insertForm_iff, exists_or, or_left_comm]

/-- Formula slice $\Gamma(x) := \{\varphi \mid x : \varphi \in \Gamma\}$ at label $x$. -/
noncomputable def slice (Γ : Finset (Lab × Formula Atm)) (x : Lab) : Finset (Formula Atm) := by
  classical exact (Γ.filter fun p ↦ p.1 = x).image Prod.snd

@[simp, grind =] theorem mem_slice_iff {Γ : Finset (Lab × Formula Atm)} {x : Lab}
    {φ : Formula Atm} : φ ∈ slice Γ x ↔ (x, φ) ∈ Γ := by
  classical change φ ∈ ((Γ.filter fun p ↦ p.1 = x).image Prod.snd) ↔ _
  simp only [Finset.mem_image, Finset.mem_filter, Prod.exists]; grind

@[simp] theorem slice_empty (x : Lab) : slice (∅ : Finset (Lab × Formula Atm)) x = ∅ := by
  ext φ; simp

/-- Directed walk of vertex labels from $u$ to $v$ along relational atoms in $\mathcal{T}$. -/
inductive IsRelWalk (T : Finset (Lab × Lab)) : Lab → Lab → List Lab → Prop
  /-- Zero-edge walk `[u]` from $u$ to $u$. -/
  | nil (u : Lab) : IsRelWalk T u u [u]
  /-- Prepending a directed edge $(u, w) \in \mathcal{T}$ to a walk from $w$ to $v$. -/
  | cons {u w v : Lab} {p : List Lab} (he : (u, w) ∈ T) (hp : IsRelWalk T w v p) :
      IsRelWalk T u v (u :: p)

namespace IsRelWalk

theorem ne_nil {T : Finset (Lab × Lab)} {u v : Lab} {p : List Lab} (h : IsRelWalk T u v p) :
    p ≠ [] := by cases h <;> simp
theorem length_pos {T : Finset (Lab × Lab)} {u v : Lab} {p : List Lab} (h : IsRelWalk T u v p) :
    0 < p.length := List.length_pos_iff.mpr h.ne_nil
theorem head_eq {T : Finset (Lab × Lab)} {u v : Lab} {p : List Lab} (h : IsRelWalk T u v p) :
    p.head h.ne_nil = u := by cases h <;> rfl

theorem getLast_eq {T : Finset (Lab × Lab)} {u v : Lab} {p : List Lab} (h : IsRelWalk T u v p) :
    p.getLast h.ne_nil = v := by
  induction h with
  | nil => rfl
  | @cons _ _ _ _ _ hq ih => rw [List.getLast_cons hq.ne_nil]; exact ih

theorem exists_eq_append_singleton {T : Finset (Lab × Lab)} {u v : Lab} {p : List Lab}
    (h : IsRelWalk T u v p) : ∃ pre : List Lab, p = pre ++ [v] := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | cons _ _ ih => obtain ⟨q, rfl⟩ := ih; exact ⟨_ :: q, rfl⟩

theorem nil_iff {T : Finset (Lab × Lab)} {u v x : Lab} :
    IsRelWalk T u v [x] ↔ u = x ∧ v = x := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · cases h with | nil => exact ⟨rfl, rfl⟩ | cons _ hp => exact False.elim (hp.ne_nil rfl)
  · subst h₁ h₂; exact nil _

theorem mono {T₁ T₂ : Finset (Lab × Lab)} (hsub : T₁ ⊆ T₂) {u v : Lab} {p : List Lab}
    (h : IsRelWalk T₁ u v p) : IsRelWalk T₂ u v p := by
  induction h with | nil u => exact nil u | cons he _ ih => exact cons (hsub he) ih

/-- Appending a single edge $(v, z) \in \mathcal{T}$ to the end of a walk from $u$ to $v$. -/
theorem snoc {T : Finset (Lab × Lab)} {u v z : Lab} {p : List Lab}
    (hp : IsRelWalk T u v p) (hvz : (v, z) ∈ T) : IsRelWalk T u z (p ++ [z]) := by
  induction hp with | nil u => exact cons hvz (nil z) | cons he _ ih => exact cons he (ih hvz)

/-- Decomposing the final edge of any walk of length at least $2$. -/
theorem unsnoc_of_length_ge_two {T : Finset (Lab × Lab)} {u v : Lab} {p : List Lab}
    (hp : IsRelWalk T u v p) (hlen : 2 ≤ p.length) :
    ∃ w q, p = q ++ [v] ∧ (w, v) ∈ T ∧ IsRelWalk T u w q := by
  induction hp with
  | nil => simp at hlen
  | @cons a b _ _ hab hr ih =>
      cases hr with
      | nil => exact ⟨a, [a], rfl, hab, nil a⟩
      | @cons _ _ _ s' _ hr' =>
          obtain ⟨w, q, hq, hwv, hwalk⟩ :=
            ih (by simp only [List.length_cons]; have := hr'.length_pos; omega)
          exact ⟨w, a :: q, by simp [hq], hwv, cons hab hwalk⟩

/-- Decomposing the final edge of a walk between distinct vertices $u \ne v$. -/
theorem unsnoc_of_ne {T : Finset (Lab × Lab)} {u v : Lab} {p : List Lab}
    (hp : IsRelWalk T u v p) (hne : v ≠ u) :
    ∃ w q, p = q ++ [v] ∧ (w, v) ∈ T ∧ IsRelWalk T u w q :=
  hp.unsnoc_of_length_ge_two <| by
    cases hp with
    | nil => exact False.elim (hne rfl)
    | cons _ hr => simp only [List.length_cons]; have := hr.length_pos; omega

/-- Concatenating a walk from $u$ to $w$ with a walk from $w$ to $v$. -/
theorem append {T : Finset (Lab × Lab)} {u w v : Lab} {p q : List Lab}
    (hp : IsRelWalk T u w p) (hq : IsRelWalk T w v q) : IsRelWalk T u v (p ++ q.tail) := by
  induction hp with
  | nil => cases hq with | nil => exact nil _ | cons he hs => exact cons he hs
  | cons he _ ih => exact cons he (ih hq)

/-- Extracting a suffix subwalk starting at $y$ from a walk of the form `pre ++ (y :: s)`. -/
theorem of_append_right {T : Finset (Lab × Lab)} {r z y : Lab} {p' pre s : List Lab}
    (hp' : IsRelWalk T r z p') (heq : p' = pre ++ (y :: s)) : IsRelWalk T y z (y :: s) := by
  induction pre generalizing r p' with
  | nil => subst heq; have hyr : y = r := hp'.head_eq; subst hyr; exact hp'
  | cons _ _ ih => cases hp' with
    | nil => simp only [List.cons_append, List.cons.injEq] at heq; exact False.elim (by simp at heq)
    | cons _ hp'' => exact ih hp'' (List.cons.inj heq).2

theorem mem_relLabels_of_mem {T : Finset (Lab × Lab)} {u v x : Lab} {p : List Lab}
    (hp : IsRelWalk T u v p) (hlen : 2 ≤ p.length) (hx : x ∈ p) : x ∈ relLabels T := by
  induction hp with
  | nil => simp at hlen
  | @cons _ b _ _ hab hq ih =>
      rcases List.mem_cons.mp hx with rfl | hxq
      · exact fst_mem_relLabels hab
      · cases hq with
        | nil => simp only [List.mem_singleton] at hxq; exact hxq ▸ snd_mem_relLabels hab
        | @cons _ _ _ s' _ hq' =>
            exact ih (by simp only [List.length_cons]; have := hq'.length_pos; omega) hxq

/-- A non-trivial directed walk (length $\ge 2$) exists iff `Relation.TransGen` holds. -/
theorem exists_ge_two_iff_transGen {T : Finset (Lab × Lab)} {u v : Lab} :
    (∃ p : List Lab, IsRelWalk T u v p ∧ 2 ≤ p.length) ↔
      Relation.TransGen (fun a b ↦ (a, b) ∈ T) u v := by
  refine ⟨fun ⟨p, hp, hlen⟩ ↦ ?_, fun h ↦ ?_⟩
  · clear * - hp hlen; induction hp with
    | nil => simp at hlen
    | @cons _ _ _ _ hab hq ih =>
        cases hq with
        | nil => exact Relation.TransGen.single hab
        | @cons _ _ _ _ _ hq' =>
            exact Relation.TransGen.head hab
              (ih (by simp only [List.length_cons]; have := hq'.length_pos; omega))
  · induction h with
    | single hab => exact ⟨[u, _], cons hab (nil _), by simp⟩
    | tail _ hbc ih =>
        obtain ⟨p, hp, _⟩ := ih
        exact ⟨p ++ [_], hp.snoc hbc,
          by simp only [List.length_append, List.length_singleton]; omega⟩

/-- A directed walk exists iff `Relation.ReflTransGen` holds. -/
theorem exists_iff_reflTransGen {T : Finset (Lab × Lab)} {u v : Lab} :
    (∃ p : List Lab, IsRelWalk T u v p) ↔ Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T) u v := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun h ↦ ?_⟩
  · clear * - hp; induction hp with
    | nil => exact Relation.ReflTransGen.refl | cons hab _ ih => exact .head hab ih
  · induction h with
    | refl => exact ⟨[u], nil u⟩
    | tail _ hbc ih => obtain ⟨p, hp⟩ := ih; exact ⟨p ++ [_], hp.snoc hbc⟩

end IsRelWalk

/-- Consecutive directed edges $\{(x_1, x_2), \dots, (x_{k-1}, x_k)\}$ of a vertex list. -/
noncomputable def lineEdges : List Lab → Finset (Lab × Lab)
  | [] | [_] => ∅
  | x :: y :: rest => by classical exact insert (x, y) (lineEdges (y :: rest))

@[simp] theorem lineEdges_nil : lineEdges ([] : List Lab) = ∅ := rfl
@[simp] theorem lineEdges_singleton (x : Lab) : lineEdges [x] = ∅ := rfl
@[simp, grind =] theorem mem_lineEdges_cons_cons {x y : Lab} {rest : List Lab} {e : Lab × Lab} :
    e ∈ lineEdges (x :: y :: rest) ↔ e = (x, y) ∨ e ∈ lineEdges (y :: rest) := by
  classical change e ∈ insert (x, y) (lineEdges (y :: rest)) ↔ _; simp

theorem fst_mem_of_mem_lineEdges {vs : List Lab} {x y : Lab} (h : (x, y) ∈ lineEdges vs) :
    x ∈ vs := by
  induction vs with
  | nil => simp at h
  | cons _ rest ih =>
      cases rest with
      | nil => simp at h
      | cons _ _ =>
          exact (mem_lineEdges_cons_cons.mp h).elim
            (fun heq ↦ (Prod.mk.inj heq).1 ▸ List.mem_cons_self)
            (fun htl ↦ List.mem_cons_of_mem _ (ih htl))

theorem lineEdges_out_unique {vs : List Lab} (hnd : vs.Nodup) {x y₁ y₂ : Lab}
    (h₁ : (x, y₁) ∈ lineEdges vs) (h₂ : (x, y₂) ∈ lineEdges vs) : y₁ = y₂ := by
  induction vs with
  | nil => simp at h₁
  | cons _ rest ih => cases rest with
    | nil => simp at h₁
    | cons _ _ =>
        obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
        rcases mem_lineEdges_cons_cons.mp h₁ with he₁ | htl₁ <;>
          rcases mem_lineEdges_cons_cons.mp h₂ with he₂ | htl₂
        · exact (Prod.mk.inj he₁).2.trans (Prod.mk.inj he₂).2.symm
        · exact False.elim (ha ((Prod.mk.inj he₁).1 ▸ fst_mem_of_mem_lineEdges htl₂))
        · exact False.elim (ha ((Prod.mk.inj he₂).1 ▸ fst_mem_of_mem_lineEdges htl₁))
        · exact ih hnd' htl₁ htl₂

theorem IsRelWalk.lineEdges_subset {T : Finset (Lab × Lab)} {u v : Lab} {p : List Lab}
    (hp : IsRelWalk T u v p) : lineEdges p ⊆ T := by
  induction hp with
  | nil => simp
  | @cons _ _ _ _ hab hq ih => cases hq with
    | nil => exact fun _ he ↦ (mem_lineEdges_cons_cons.mp he).elim (· ▸ hab) (by simp)
    | cons _ _ => exact fun _ he ↦ (mem_lineEdges_cons_cons.mp he).elim (· ▸ hab) (ih ·)

/-- Rooted directed tree predicate on a finite set $\mathcal{T}$ of relational atoms. -/
def IsRelTree (T : Finset (Lab × Lab)) : Prop :=
  T.Nonempty → ∃ r ∈ relLabels T, ∀ v ∈ relLabels T, ∃! p : List Lab, IsRelWalk T r v p
lemma isRelTree_def (T : Finset (Lab × Lab)) : IsRelTree T =
    (T.Nonempty → ∃ r ∈ relLabels T, ∀ v ∈ relLabels T, ∃! p : List Lab, IsRelWalk T r v p) := rfl
@[simp] theorem isRelTree_empty : IsRelTree (∅ : Finset (Lab × Lab)) :=
  fun h ↦ False.elim (Finset.not_nonempty_empty h)

/-- Adjoins a directed edge $(x, y)$ to $\mathcal{T}$ without requiring `[DecidableEq Lab]`. -/
noncomputable def insertEdge (x y : Lab) (T : Finset (Lab × Lab)) : Finset (Lab × Lab) := by
  classical exact insert (x, y) T
@[simp, grind =] theorem mem_insertEdge_iff {x y : Lab} {T : Finset (Lab × Lab)} {e : Lab × Lab} :
    e ∈ insertEdge x y T ↔ e = (x, y) ∨ e ∈ T := by
  classical change e ∈ insert (x, y) T ↔ _; simp
theorem subset_insertEdge (x y : Lab) (T : Finset (Lab × Lab)) : T ⊆ insertEdge x y T :=
  fun _ h ↦ mem_insertEdge_iff.mpr (Or.inr h)

/-- A single non-self-loop edge $\{(x, y)\}$ with $x \ne y$ forms a directed tree rooted at $x$. -/
theorem isRelTree_singleton {x y : Lab} (hxy : x ≠ y) :
    IsRelTree ({(x, y)} : Finset (Lab × Lab)) := fun _ ↦ by
  refine ⟨x, fst_mem_relLabels (Finset.mem_singleton_self (x, y)), fun v hv ↦ ?_⟩
  have no_y : ∀ {z}, (y, z) ∉ ({(x, y)} : Finset (Lab × Lab)) := fun h ↦
    hxy (Prod.mk.inj (Finset.mem_singleton.mp h)).1.symm
  have hv' : v = x ∨ v = y := by
    rcases mem_relLabels_iff.mp hv with ⟨_, h₁ | h₂⟩
    · exact Or.inl (Prod.mk.inj (Finset.mem_singleton.mp h₁)).1
    · exact Or.inr (Prod.mk.inj (Finset.mem_singleton.mp h₂)).2
  rcases hv' with rfl | rfl
  · refine ⟨[v], .nil v, fun p hp ↦ ?_⟩
    cases hp with
    | nil => rfl
    | cons he hp' =>
        have hyeq := (Prod.mk.inj (Finset.mem_singleton.mp he)).2; subst hyeq
        cases hp' with
        | nil => exact False.elim (hxy rfl) | cons he₂ _ => exact False.elim (no_y he₂)
  · refine ⟨[x, v], .cons (Finset.mem_singleton_self _) (.nil v), fun p hp ↦ ?_⟩
    cases hp with
    | nil => exact False.elim (hxy rfl)
    | cons he hp' =>
        have hyeq := (Prod.mk.inj (Finset.mem_singleton.mp he)).2; subst hyeq
        cases hp' with | nil => rfl | cons he₂ _ => exact False.elim (no_y he₂)

namespace IsRelTree

theorem no_incoming_of_unique_walks {T : Finset (Lab × Lab)} {r : Lab}
    (hr : ∀ v ∈ relLabels T, ∃! p : List Lab, IsRelWalk T r v p) (u : Lab) : (u, r) ∉ T := by
  intro hur
  obtain ⟨p, hp, _⟩ := hr u (fst_mem_relLabels hur)
  obtain ⟨q, _, hq_uniq⟩ := hr r (snd_mem_relLabels hur)
  have hlen := congrArg List.length ((hq_uniq [r] (.nil r)).trans (hq_uniq _ (hp.snoc hur)).symm)
  have := hp.length_pos; simp only [List.length_singleton, List.length_append] at hlen; omega

theorem root_unique {T : Finset (Lab × Lab)} {r₁ r₂ : Lab} (hr₁_mem : r₁ ∈ relLabels T)
    (hr₁ : ∀ v ∈ relLabels T, ∃! p : List Lab, IsRelWalk T r₁ v p)
    (hr₂ : ∀ v ∈ relLabels T, ∃! p : List Lab, IsRelWalk T r₂ v p) : r₁ = r₂ := by
  by_contra hne; obtain ⟨p, hp, _⟩ := hr₂ r₁ hr₁_mem
  obtain ⟨u, _, _, hur₁, _⟩ := hp.unsnoc_of_ne hne
  exact no_incoming_of_unique_walks hr₁ u hur₁

/-- Canonical root label of a non-empty directed tree `T`. -/
noncomputable def root {T : Finset (Lab × Lab)} (hT : IsRelTree T) (hne : T.Nonempty) : Lab :=
  (hT hne).choose
theorem root_mem {T : Finset (Lab × Lab)} (hT : IsRelTree T) (hne : T.Nonempty) :
    hT.root hne ∈ relLabels T := (hT hne).choose_spec.1
theorem existsUnique_walk {T : Finset (Lab × Lab)} (hT : IsRelTree T) (hne : T.Nonempty)
    {v : Lab} (hv : v ∈ relLabels T) :
    ∃! p : List Lab, IsRelWalk T (hT.root hne) v p := (hT hne).choose_spec.2 v hv
theorem not_mem_root {T : Finset (Lab × Lab)} (hT : IsRelTree T) (hne : T.Nonempty) (u : Lab) :
    (u, hT.root hne) ∉ T := no_incoming_of_unique_walks (hT hne).choose_spec.2 u
theorem eq_root_of_unique_walks {T : Finset (Lab × Lab)} (hT : IsRelTree T) (hne : T.Nonempty)
    {r : Lab} (hr_mem : r ∈ relLabels T)
    (hr : ∀ v ∈ relLabels T, ∃! p : List Lab, IsRelWalk T r v p) : r = hT.root hne :=
  root_unique hr_mem hr (hT hne).choose_spec.2

/-- Every non-root label $v \in \mathsf{Lab}(\mathcal{T})$ has a unique parent in $\mathcal{T}$. -/
theorem existsUnique_parent {T : Finset (Lab × Lab)} (hT : IsRelTree T) (hne : T.Nonempty)
    {v : Lab} (hv : v ∈ relLabels T) (hvr : v ≠ hT.root hne) : ∃! u : Lab, (u, v) ∈ T := by
  obtain ⟨p, hp, hp_uniq⟩ := hT.existsUnique_walk hne hv
  obtain ⟨u, q, hpeq, huv, hwalk⟩ := hp.unsnoc_of_ne hvr
  refine ⟨u, huv, fun u' hu'v ↦ ?_⟩
  obtain ⟨q', hq', _⟩ := hT.existsUnique_walk hne (fst_mem_relLabels hu'v)
  have hqq' : q' = q := List.append_inj_left' (hpeq ▸ hp_uniq (q' ++ [v]) (hq'.snoc hu'v)) rfl
  subst hqq'; exact hq'.getLast_eq.symm.trans hwalk.getLast_eq

/-- Depth (number of edges on the unique walk from the root) of $v$ in a directed tree. -/
noncomputable def depth {T : Finset (Lab × Lab)} (hT : IsRelTree T) (v : Lab) : ℕ := by
  classical exact if hne : T.Nonempty then
    if hv : v ∈ relLabels T then (hT.existsUnique_walk hne hv).choose.length - 1 else 0 else 0

theorem depth_root {T : Finset (Lab × Lab)} (hT : IsRelTree T) (hne : T.Nonempty) :
    hT.depth (hT.root hne) = 0 := by
  have hrmem := hT.root_mem hne
  have huniq := (hT.existsUnique_walk hne hrmem).choose_spec.2 [hT.root hne] (.nil _)
  simp [depth, hne, hrmem, ← huniq]

/-- Every directed edge $(a, b) \in \mathcal{T}$ increments tree depth by $1$. -/
theorem depth_eq_add_one_of_mem {T : Finset (Lab × Lab)} (hT : IsRelTree T) {a b : Lab}
    (hab : (a, b) ∈ T) : hT.depth b = hT.depth a + 1 := by
  have hne : T.Nonempty := ⟨(a, b), hab⟩
  have ha := fst_mem_relLabels hab; have hb := snd_mem_relLabels hab
  have hpa := (hT.existsUnique_walk hne ha).choose_spec.1
  have hpb_eq := (hT.existsUnique_walk hne hb).choose_spec.2 _ (hpa.snoc hab)
  simp only [depth, hne, ha, hb, ↓reduceDIte, ← hpb_eq, List.length_append, List.length_singleton]
  have := hpa.length_pos; omega

theorem depth_eq_add_length_sub_one {T : Finset (Lab × Lab)} (hT : IsRelTree T) {u v : Lab}
    {p : List Lab} (hp : IsRelWalk T u v p) : hT.depth v = hT.depth u + (p.length - 1) := by
  induction hp with
  | nil => simp
  | @cons _ _ _ q hab hq ih =>
      rw [ih, hT.depth_eq_add_one_of_mem hab]; simp only [List.length_cons]
      have := hq.length_pos; omega

theorem depth_lt_of_transGen {T : Finset (Lab × Lab)} (hT : IsRelTree T) {a b : Lab}
    (h : Relation.TransGen (fun x y ↦ (x, y) ∈ T) a b) : hT.depth a < hT.depth b := by
  induction h with
  | single hab => rw [hT.depth_eq_add_one_of_mem hab]; omega
  | tail _ hbc _ => rw [hT.depth_eq_add_one_of_mem hbc]; omega

/-- Acyclicity (irreflexivity) and asymmetry of `Relation.TransGen` on a directed tree. -/
theorem transGen_irrefl {T : Finset (Lab × Lab)} (hT : IsRelTree T) (x : Lab) :
    ¬ Relation.TransGen (fun a b ↦ (a, b) ∈ T) x x :=
  fun h ↦ Nat.lt_irrefl _ (hT.depth_lt_of_transGen h)
theorem transGen_asymm {T : Finset (Lab × Lab)} (hT : IsRelTree T) {x y : Lab}
    (h : Relation.TransGen (fun a b ↦ (a, b) ∈ T) x y) :
    ¬ Relation.TransGen (fun a b ↦ (a, b) ∈ T) y x :=
  fun hyx ↦ hT.transGen_irrefl x (Relation.TransGen.trans h hyx)

/-- Forward and converse well-foundedness of `Relation.TransGen` on a directed tree. -/
theorem wellFounded_transGen {T : Finset (Lab × Lab)} (hT : IsRelTree T) :
    WellFounded (fun a b : Lab ↦ Relation.TransGen (fun x y ↦ (x, y) ∈ T) a b) :=
  Subrelation.wf (fun h ↦ hT.depth_lt_of_transGen h) (measure hT.depth).wf

theorem convWellFounded_transGen {T : Finset (Lab × Lab)} (hT : IsRelTree T) :
    WellFounded (fun b a : Lab ↦ Relation.TransGen (fun x y ↦ (x, y) ∈ T) a b) := by
  let M : ℕ := (relLabels T).sup hT.depth + 1
  refine Subrelation.wf (r := InvImage (· < ·) (fun w ↦ M - hT.depth w)) (fun {b a} hab ↦ ?_)
    (measure (fun w ↦ M - hT.depth w)).wf
  have hb_mem : b ∈ relLabels T := by
    cases hab with | single e => exact snd_mem_relLabels e | tail _ e => exact snd_mem_relLabels e
  have := Finset.le_sup (f := hT.depth) hb_mem
  have := hT.depth_lt_of_transGen hab; change M - hT.depth b < M - hT.depth a; omega

/-- Subtree reachability preservation along unique root walks. -/
theorem transGen_sub_of_walk_from_root {T T' : Finset (Lab × Lab)} (hT : IsRelTree T)
    (hne : T.Nonempty) (hsub : T' ⊆ T) {y z : Lab} {p' : List Lab}
    (hp' : IsRelWalk T' (hT.root hne) z p')
    (hyz : Relation.TransGen (fun a b ↦ (a, b) ∈ T) y z) :
    Relation.TransGen (fun a b ↦ (a, b) ∈ T') y z := by
  obtain ⟨q, hq, hqlen⟩ := IsRelWalk.exists_ge_two_iff_transGen.mpr hyz
  have hy_mem := hq.mem_relLabels_of_mem hqlen (hq.head_eq ▸ List.head_mem hq.ne_nil)
  have hz_mem : z ∈ relLabels T := by
    cases hyz with | single e => exact snd_mem_relLabels e | tail _ e => exact snd_mem_relLabels e
  obtain ⟨py, hpy, _⟩ := hT.existsUnique_walk hne hy_mem
  have huniq := (hT.existsUnique_walk hne hz_mem).choose_spec.2
  have hp'_eq := (huniq p' (hp'.mono hsub)).trans (huniq (py ++ q.tail) (hpy.append hq)).symm
  obtain ⟨pre, hpre⟩ := hpy.exists_eq_append_singleton
  cases hq with
  | nil => simp at hqlen
  | @cons _ _ _ s _ _ =>
      have hp'2 : p' = pre ++ (y :: s) := by simpa [hpre, List.append_assoc] using hp'_eq
      exact IsRelWalk.exists_ge_two_iff_transGen.mp ⟨y :: s, hp'.of_append_right hp'2, hqlen⟩

theorem depth_le_of_mem_walk {T : Finset (Lab × Lab)} (hT : IsRelTree T) {u v x : Lab}
    {p : List Lab} (hp : IsRelWalk T u v p) (hx : x ∈ p) : hT.depth u ≤ hT.depth x := by
  induction hp with
  | nil => simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
  | @cons _ _ _ _ hab _ ih =>
      exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ le_rfl)
        (fun hxq ↦ by have := ih hxq; rw [hT.depth_eq_add_one_of_mem hab] at this; omega)

theorem nodup_of_walk {T : Finset (Lab × Lab)} (hT : IsRelTree T) {u v : Lab} {p : List Lab}
    (hp : IsRelWalk T u v p) : p.Nodup := by
  induction hp with
  | nil u => exact List.nodup_singleton u
  | @cons _ _ _ _ hab hq ih =>
      refine List.nodup_cons.mpr ⟨fun ha ↦ ?_, ih⟩
      have := hT.depth_le_of_mem_walk hq ha; have := hT.depth_eq_add_one_of_mem hab; omega

/-- Extending a non-empty directed tree by a fresh leaf attached to $x$ preserves `IsRelTree`. -/
theorem insert_fresh_leaf {T : Finset (Lab × Lab)} (hT : IsRelTree T) (hne : T.Nonempty)
    {x y : Lab} (hx : x ∈ relLabels T) (hy : y ∉ relLabels T) : IsRelTree (insertEdge x y T) := by
  set T' := insertEdge x y T
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  have hsub : T ⊆ T' := subset_insertEdge x y T
  let r := hT.root hne
  have hry : r ≠ y := fun h ↦ hy (h ▸ hT.root_mem hne)
  have no_out_y : ∀ z, (y, z) ∉ T' := fun z hyz ↦
    (mem_insertEdge_iff.mp hyz).elim (fun hp ↦ hxy (Prod.mk.inj hp).1.symm)
      (fun hm ↦ hy (fst_mem_relLabels hm))
  have walk_split : ∀ {u v : Lab} {p : List Lab}, IsRelWalk T' u v p → u ≠ y →
      IsRelWalk T u v p ∨ (v = y ∧ ∃ q, p = q ++ [y] ∧ IsRelWalk T u x q) := by
    intro u v p hp _; induction hp with
    | nil u => exact Or.inl (.nil u)
    | @cons a b _ _ hab hs ih =>
        rcases mem_insertEdge_iff.mp hab with hpair | habT
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          cases hs with
          | nil => exact Or.inr ⟨rfl, [a], rfl, .nil a⟩
          | cons hbz _ => exact False.elim (no_out_y _ hbz)
        · rcases ih (fun h ↦ hy (h ▸ snd_mem_relLabels habT)) with hsT | ⟨rfl, q, rfl, hqT⟩
          · exact Or.inl (.cons habT hsT)
          · exact Or.inr ⟨rfl, a :: q, rfl, .cons habT hqT⟩
  intro _
  refine ⟨r, relLabels_mono hsub (hT.root_mem hne), fun v hv ↦ ?_⟩
  have hv_cases : v ∈ relLabels T ∨ v = y := by
    obtain ⟨_, h₁ | h₂⟩ := mem_relLabels_iff.mp hv
    · exact (mem_insertEdge_iff.mp h₁).elim (fun hp ↦ Or.inl ((Prod.mk.inj hp).1 ▸ hx))
        (Or.inl ∘ fst_mem_relLabels)
    · exact (mem_insertEdge_iff.mp h₂).elim (Or.inr ∘ (Prod.mk.inj · |>.2))
        (Or.inl ∘ snd_mem_relLabels)
  rcases hv_cases with hvT | rfl
  · obtain ⟨p, hp, hp_uniq⟩ := hT.existsUnique_walk hne hvT
    exact ⟨p, hp.mono hsub, fun p' hp' ↦
      (walk_split hp' hry).elim (hp_uniq p') fun ⟨rfl, _⟩ ↦ False.elim (hy hvT)⟩
  · obtain ⟨px, hpx, hpx_uniq⟩ := hT.existsUnique_walk hne hx
    refine ⟨px ++ [v], (hpx.mono hsub).snoc (mem_insertEdge_iff.mpr (Or.inl rfl)), fun p' hp' ↦ ?_⟩
    rcases walk_split hp' hry with hp'T | ⟨_, q, rfl, hqT⟩
    · obtain ⟨_, _, _, huv, _⟩ := hp'T.unsnoc_of_ne hry.symm
      exact False.elim (hy (snd_mem_relLabels huv))
    · rw [hpx_uniq q hqT]

end IsRelTree

private lemma mem_lineEdges_append_cons_cons {Lab : Type v} (pre : List Lab) (a b : Lab)
    (s : List Lab) : (a, b) ∈ lineEdges (pre ++ a :: b :: s) := by
  induction pre with
  | nil => exact mem_lineEdges_cons_cons.mpr (Or.inl rfl)
  | cons _ rest ih => cases rest with
    | nil => exact mem_lineEdges_cons_cons.mpr (Or.inr (mem_lineEdges_cons_cons.mpr (Or.inl rfl)))
    | cons _ _ => exact mem_lineEdges_cons_cons.mpr (Or.inr ih)

end DirectedTrees

section TreeSequents

universe u v w

/-- Labeled tree sequent $\mathcal{T}, \Gamma \vdash \Delta$ over atoms `Atm` and labels `Lab`. -/
@[ext]
structure TreeSequent (Atm : Type u) (Lab : Type v) where
  /-- Finite set $\mathcal{T}$ of relational atoms $xRy$. -/
  rel : Finset (Lab × Lab)
  /-- Finite antecedent $\Gamma$ of labeled formulas $x : \varphi$. -/
  ant : Finset (Lab × Formula Atm)
  /-- Finite consequent $\Delta$ of labeled formulas $x : \varphi$. -/
  con : Finset (Lab × Formula Atm)
  /-- Directed-tree condition on $\mathcal{T}$. -/
  isRelTree_rel : IsRelTree rel
  /-- Formula labels lie in $\mathsf{Lab}(\mathcal{T})$ whenever $\mathcal{T} \ne \emptyset$. -/
  formLabels_subset : rel.Nonempty → seqFormLabels ant con ⊆ relLabels rel
  /-- Single formula-label $|\mathsf{Lab}(\Gamma, \Delta)| = 1$ when $\mathcal{T} = \emptyset$. -/
  card_formLabels_eq_one : rel = ∅ → (seqFormLabels ant con).card = 1

/-- World assignment $\mu : \mathsf{Lab} \to \mathbf{W}$ interpreting labels in a `GLModel`. -/
abbrev Assignment (Lab : Type v) {Atm : Type u} (M : GLModel.{u, w} Atm) : Type (max v w) :=
  Lab → M.World

namespace TreeSequent

variable {Atm : Type u} {Lab : Type v}

/-- Set $\mathsf{Lab}(\mathcal{T}, \Gamma, \Delta)$ of all labels occurring in a tree sequent. -/
noncomputable def labels (S : TreeSequent Atm Lab) : Finset Lab := by
  classical exact relLabels S.rel ∪ seqFormLabels S.ant S.con
@[simp, grind =] theorem mem_labels_iff {S : TreeSequent Atm Lab} {x : Lab} :
    x ∈ S.labels ↔ x ∈ relLabels S.rel ∨ x ∈ seqFormLabels S.ant S.con := by
  classical change x ∈ relLabels S.rel ∪ seqFormLabels S.ant S.con ↔ _; simp
lemma labels_def [DecidableEq Lab] [DecidableEq Atm] (S : TreeSequent Atm Lab) :
    S.labels = relLabels S.rel ∪ formLabels (S.ant ∪ S.con) := by
  ext x; simp [seqFormLabels_eq_formLabels_union]

theorem labels_eq_relLabels_of_nonempty {S : TreeSequent Atm Lab} (hne : S.rel.Nonempty) :
    S.labels = relLabels S.rel := by
  ext x; simp only [mem_labels_iff, or_iff_left_iff_imp]; exact fun h ↦ S.formLabels_subset hne h
theorem labels_eq_seqFormLabels_of_empty {S : TreeSequent Atm Lab} (hemp : S.rel = ∅) :
    S.labels = seqFormLabels S.ant S.con := by ext x; simp [hemp]

theorem existsUnique_mem_labels_of_empty {S : TreeSequent Atm Lab} (hemp : S.rel = ∅) :
    ∃! r : Lab, r ∈ S.labels := by
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (S.card_formLabels_eq_one hemp)
  refine ⟨r, ?_, fun y hy ↦ ?_⟩
  · rw [labels_eq_seqFormLabels_of_empty hemp, hr]; exact Finset.mem_singleton_self r
  · rw [labels_eq_seqFormLabels_of_empty hemp, hr] at hy; exact Finset.mem_singleton.mp hy

/-- Every tree sequent contains at least one label. -/
theorem labels_nonempty (S : TreeSequent Atm Lab) : S.labels.Nonempty := by
  by_cases hne : S.rel.Nonempty
  · rw [labels_eq_relLabels_of_nonempty hne]; exact relLabels_nonempty_iff.mpr hne
  · have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
    obtain ⟨r, hr, _⟩ := S.existsUnique_mem_labels_of_empty hemp; exact ⟨r, hr⟩

/-- Root label of a tree sequent: the tree root of $\mathcal{T}$ when $\mathcal{T} \ne \emptyset$,
and the sole formula label when $\mathcal{T} = \emptyset$. -/
noncomputable def root (S : TreeSequent Atm Lab) : Lab := by
  classical exact if hne : S.rel.Nonempty then S.isRelTree_rel.root hne
    else (S.existsUnique_mem_labels_of_empty (Finset.not_nonempty_iff_eq_empty.mp hne)).choose

theorem root_eq_of_nonempty {S : TreeSequent Atm Lab} (hne : S.rel.Nonempty) :
    S.root = S.isRelTree_rel.root hne := by simp [root, hne]
theorem labels_eq_singleton_root_of_empty {S : TreeSequent Atm Lab} (hemp : S.rel = ∅) :
    S.labels = {S.root} := by
  have hspec := (S.existsUnique_mem_labels_of_empty hemp).choose_spec
  have hroot : S.root = (S.existsUnique_mem_labels_of_empty hemp).choose := by simp [root, hemp]
  ext y; rw [Finset.mem_singleton, hroot]; exact ⟨hspec.2 y, fun hy ↦ hy ▸ hspec.1⟩

theorem root_mem_labels (S : TreeSequent Atm Lab) : S.root ∈ S.labels := by
  by_cases hne : S.rel.Nonempty
  · rw [labels_eq_relLabels_of_nonempty hne, root_eq_of_nonempty hne]
    exact S.isRelTree_rel.root_mem hne
  · rw [labels_eq_singleton_root_of_empty (Finset.not_nonempty_iff_eq_empty.mp hne)]
    exact Finset.mem_singleton_self _

theorem not_mem_rel_root (S : TreeSequent Atm Lab) (u : Lab) : (u, S.root) ∉ S.rel := fun hur ↦ by
  have hne : S.rel.Nonempty := ⟨(u, S.root), hur⟩
  rw [root_eq_of_nonempty hne] at hur; exact S.isRelTree_rel.not_mem_root hne u hur

/-- Unique directed walk from `S.root` to every label $y \in \mathsf{Lab}(S)$. -/
theorem existsUnique_walk_from_root (S : TreeSequent Atm Lab) {y : Lab} (hy : y ∈ S.labels) :
    ∃! p : List Lab, IsRelWalk S.rel S.root y p := by
  by_cases hne : S.rel.Nonempty
  · rw [labels_eq_relLabels_of_nonempty hne] at hy; rw [root_eq_of_nonempty hne]
    exact S.isRelTree_rel.existsUnique_walk hne hy
  · have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [labels_eq_singleton_root_of_empty hemp, Finset.mem_singleton] at hy; subst hy
    refine ⟨[S.root], .nil _, fun p hp ↦ ?_⟩
    cases hp with | nil => rfl | cons he _ => simp [hemp] at he

theorem eq_root_iff_forall_existsUnique_walk (S : TreeSequent Atm Lab) {r : Lab} :
    (r ∈ S.labels ∧ ∀ y ∈ S.labels, ∃! p : List Lab, IsRelWalk S.rel r y p) ↔ r = S.root := by
  refine ⟨fun ⟨hr_mem, hr_walk⟩ ↦ ?_,
    fun h ↦ h ▸ ⟨S.root_mem_labels, fun _ hy ↦ S.existsUnique_walk_from_root hy⟩⟩
  by_cases hne : S.rel.Nonempty
  · rw [labels_eq_relLabels_of_nonempty hne] at hr_mem; rw [root_eq_of_nonempty hne]
    exact S.isRelTree_rel.eq_root_of_unique_walks hne hr_mem fun y hy ↦
      hr_walk y ((labels_eq_relLabels_of_nonempty hne).symm ▸ hy)
  · rw [labels_eq_singleton_root_of_empty (Finset.not_nonempty_iff_eq_empty.mp hne)] at hr_mem
    exact Finset.mem_singleton.mp hr_mem

/-- Depth (edge distance from `S.root`) of a label $x$ in a tree sequent. -/
noncomputable def depth (S : TreeSequent Atm Lab) (x : Lab) : ℕ := S.isRelTree_rel.depth x
@[simp] theorem depth_root (S : TreeSequent Atm Lab) : S.depth S.root = 0 := by
  by_cases hne : S.rel.Nonempty
  · rw [depth, root_eq_of_nonempty hne]; exact S.isRelTree_rel.depth_root hne
  · simp [depth, IsRelTree.depth, Finset.not_nonempty_iff_eq_empty.mp hne]
theorem depth_eq_add_one_of_mem_rel (S : TreeSequent Atm Lab) {a b : Lab} (hab : (a, b) ∈ S.rel) :
    S.depth b = S.depth a + 1 := S.isRelTree_rel.depth_eq_add_one_of_mem hab
theorem depth_eq_walk_length_sub_one (S : TreeSequent Atm Lab) {x : Lab} {p : List Lab}
    (hp : IsRelWalk S.rel S.root x p) : S.depth x = p.length - 1 := by
  rw [depth, S.isRelTree_rel.depth_eq_add_length_sub_one hp, ← depth, S.depth_root, zero_add]

/-- Leaf predicate on a tree sequent: $x \in \mathsf{Lab}(S)$ with no outgoing edge in `S.rel`. -/
def IsLeaf (S : TreeSequent Atm Lab) (x : Lab) : Prop := x ∈ S.labels ∧ ∀ y : Lab, (x, y) ∉ S.rel
lemma isLeaf_def (S : TreeSequent Atm Lab) (x : Lab) :
    S.IsLeaf x = (x ∈ S.labels ∧ ∀ y : Lab, (x, y) ∉ S.rel) := rfl
@[simp, grind =] theorem isLeaf_iff {S : TreeSequent Atm Lab} {x : Lab} :
    S.IsLeaf x ↔ x ∈ S.labels ∧ ∀ y : Lab, (x, y) ∉ S.rel := Iff.rfl

theorem exists_isLeaf (S : TreeSequent Atm Lab) : ∃ x : Lab, S.IsLeaf x := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S.labels S.depth S.labels_nonempty
  refine ⟨x, hx, fun y hxy ↦ ?_⟩
  have := hmax y (mem_labels_iff.mpr (Or.inl (snd_mem_relLabels hxy)))
  have := S.depth_eq_add_one_of_mem_rel hxy; omega

theorem isLeaf_iff_eq_root_of_empty {S : TreeSequent Atm Lab} (hemp : S.rel = ∅) {x : Lab} :
    S.IsLeaf x ↔ x = S.root := by simp [IsLeaf, labels_eq_singleton_root_of_empty hemp, hemp]

/-- Flat sequent predicate: $\mathcal{T} = \emptyset$. -/
def IsFlat (S : TreeSequent Atm Lab) : Prop := S.rel = ∅
lemma isFlat_def (S : TreeSequent Atm Lab) : S.IsFlat = (S.rel = ∅) := rfl
@[simp, grind =] theorem isFlat_iff {S : TreeSequent Atm Lab} : S.IsFlat ↔ S.rel = ∅ := Iff.rfl

/-- Line sequent predicate: $\mathcal{T}$ consists of consecutive edges along a non-empty
duplicate-free list of labels. -/
def IsLine (S : TreeSequent Atm Lab) : Prop :=
  ∃ vs : List Lab, vs ≠ [] ∧ vs.Nodup ∧ S.rel = lineEdges vs
lemma isLine_def (S : TreeSequent Atm Lab) :
    S.IsLine = ∃ vs : List Lab, vs ≠ [] ∧ vs.Nodup ∧ S.rel = lineEdges vs := rfl
theorem IsFlat.isLine {S : TreeSequent Atm Lab} (hF : S.IsFlat) : S.IsLine :=
  ⟨[S.root], List.cons_ne_nil _ _, List.nodup_singleton _, hF⟩

private lemma walk_to_no_out_unique {S : TreeSequent Atm Lab}
    (hout : ∀ x ∈ S.labels, ∀ y₁ y₂ : Lab, (x, y₁) ∈ S.rel → (x, y₂) ∈ S.rel → y₁ = y₂)
    {u l₁ l₂ : Lab} {p₁ p₂ : List Lab} (hp₁ : IsRelWalk S.rel u l₁ p₁)
    (hp₂ : IsRelWalk S.rel u l₂ p₂) (hl₁ : ∀ y, (l₁, y) ∉ S.rel) (hl₂ : ∀ y, (l₂, y) ∉ S.rel) :
    p₁ = p₂ := by
  induction hp₁ generalizing p₂ with
  | nil => cases hp₂ with | nil => rfl | cons he _ => exact False.elim (hl₁ _ he)
  | @cons a b₁ _ _ he₁ _ ih => cases hp₂ with
    | nil => exact False.elim (hl₂ _ he₁)
    | @cons _ b₂ _ _ he₂ hr₂ =>
        have hb := hout a (mem_labels_iff.mpr (Or.inl (fst_mem_relLabels he₁))) b₁ b₂ he₁ he₂
        subst hb; exact congrArg (a :: ·) (ih hr₂ hl₁)

/-- A tree sequent is a line sequent iff every label in `S.labels` has out-degree at most $1$. -/
theorem isLine_iff_outDegree_le_one {S : TreeSequent Atm Lab} :
    S.IsLine ↔ ∀ x ∈ S.labels, ∀ y₁ y₂ : Lab, (x, y₁) ∈ S.rel → (x, y₂) ∈ S.rel → y₁ = y₂ := by
  refine ⟨fun ⟨vs, _, hnd, hrel⟩ _ _ _ _ h₁ h₂ ↦
      lineEdges_out_unique hnd (hrel ▸ h₁) (hrel ▸ h₂), fun hout ↦ ?_⟩
  obtain ⟨l, hl_mem, hl_out⟩ := S.exists_isLeaf
  obtain ⟨vs, hvs_walk, _⟩ := S.existsUnique_walk_from_root hl_mem
  refine ⟨vs, hvs_walk.ne_nil, S.isRelTree_rel.nodup_of_walk hvs_walk,
    Finset.Subset.antisymm ?_ hvs_walk.lineEdges_subset⟩
  intro ⟨a, b⟩ hab
  have ha : a ∈ S.labels := mem_labels_iff.mpr (Or.inl (fst_mem_relLabels hab))
  have hb : b ∈ S.labels := mem_labels_iff.mpr (Or.inl (snd_mem_relLabels hab))
  classical
  let Rb : Finset Lab := S.labels.filter fun z ↦ ∃ q, IsRelWalk S.rel b z q
  obtain ⟨z, hz_Rb, hz_max⟩ := Finset.exists_max_image Rb S.depth
    ⟨b, Finset.mem_filter.mpr ⟨hb, ⟨[b], .nil b⟩⟩⟩
  obtain ⟨_, q, hq⟩ := Finset.mem_filter.mp hz_Rb
  have hz_out : ∀ w, (z, w) ∉ S.rel := fun w hzw ↦ by
    have := hz_max w (Finset.mem_filter.mpr
      ⟨mem_labels_iff.mpr (Or.inl (snd_mem_relLabels hzw)), ⟨q ++ [w], hq.snoc hzw⟩⟩)
    have := S.depth_eq_add_one_of_mem_rel hzw; omega
  obtain ⟨pa, hpa, _⟩ := S.existsUnique_walk_from_root ha
  have hvs_eq := walk_to_no_out_unique hout hvs_walk ((hpa.snoc hab).append hq) hl_out hz_out
  obtain ⟨pre, hpre⟩ := hpa.exists_eq_append_singleton
  have hvs_eq2 : vs = pre ++ a :: b :: q.tail := by simpa [hpre, List.append_assoc] using hvs_eq
  rw [hvs_eq2]; exact mem_lineEdges_append_cons_cons pre a b q.tail

/-- Every line sequent has a unique leaf. -/
theorem IsLine.existsUnique_isLeaf {S : TreeSequent Atm Lab} (hL : S.IsLine) :
    ∃! l : Lab, S.IsLeaf l := by
  have hout := isLine_iff_outDegree_le_one.mp hL
  obtain ⟨l, hl⟩ := S.exists_isLeaf
  refine ⟨l, hl, fun l' hl' ↦ ?_⟩
  obtain ⟨p₁, hp₁, _⟩ := S.existsUnique_walk_from_root hl'.1
  obtain ⟨p₂, hp₂, _⟩ := S.existsUnique_walk_from_root hl.1
  have hpeq := walk_to_no_out_unique hout hp₁ hp₂ hl'.2 hl.2
  have hlast := hp₁.getLast_eq.symm; simp only [hpeq, hp₂.getLast_eq] at hlast; exact hlast

/-- The unique leaf label of a line sequent `S`. -/
noncomputable def uniqueLeaf {S : TreeSequent Atm Lab} (hL : S.IsLine) : Lab :=
  hL.existsUnique_isLeaf.choose
theorem uniqueLeaf_isLeaf {S : TreeSequent Atm Lab} (hL : S.IsLine) :
    S.IsLeaf (S.uniqueLeaf hL) := hL.existsUnique_isLeaf.choose_spec.1
theorem isLeaf_iff_eq_uniqueLeaf {S : TreeSequent Atm Lab} (hL : S.IsLine) {x : Lab} :
    S.IsLeaf x ↔ x = S.uniqueLeaf hL :=
  ⟨hL.existsUnique_isLeaf.choose_spec.2 x, fun h ↦ h ▸ S.uniqueLeaf_isLeaf hL⟩

/-- On a line sequent, `TreeSequent.depth` is injective on `S.labels`. -/
theorem IsLine.depth_injective {S : TreeSequent Atm Lab} (hL : S.IsLine) {x y : Lab}
    (hx : x ∈ S.labels) (hy : y ∈ S.labels) (hd : S.depth x = S.depth y) : x = y := by
  have hout := isLine_iff_outDegree_le_one.mp hL
  obtain ⟨px, hpx, _⟩ := S.existsUnique_walk_from_root hx
  obtain ⟨py, hpy, _⟩ := S.existsUnique_walk_from_root hy
  have hlen : px.length = py.length := by
    have := S.depth_eq_walk_length_sub_one hpx; have := S.depth_eq_walk_length_sub_one hpy
    have := hpx.length_pos; have := hpy.length_pos; omega
  have walk_len_inj : ∀ {u a b : Lab} {q₁ q₂ : List Lab}, IsRelWalk S.rel u a q₁ →
      IsRelWalk S.rel u b q₂ → q₁.length = q₂.length → a = b := by
    intro u a b q₁ q₂ h₁ h₂ hl; induction h₁ generalizing b q₂ with
    | nil => cases h₂ with
      | nil => rfl
      | cons _ hr =>
          simp only [List.length_cons, List.length_nil] at hl; have := hr.length_pos; omega
    | @cons w z₁ _ _ he₁ hr₁ ih => cases h₂ with
      | nil => simp only [List.length_cons, List.length_nil] at hl; have := hr₁.length_pos; omega
      | @cons _ z₂ _ _ he₂ hr₂ =>
          have hz := hout w (mem_labels_iff.mpr (Or.inl (fst_mem_relLabels he₁))) z₁ z₂ he₁ he₂
          subst hz; exact ih hr₂ (by simp only [List.length_cons] at hl; omega)
  exact walk_len_inj hpx hpy hlen

/-- Initial flat sequent $\vdash x : \varphi$ for proof-search input. -/
def initSequent (x : Lab) (φ : Formula Atm) : TreeSequent Atm Lab where
  rel := ∅
  ant := ∅
  con := {(x, φ)}
  isRelTree_rel := isRelTree_empty
  formLabels_subset := fun h ↦ False.elim (Finset.not_nonempty_empty h)
  card_formLabels_eq_one := fun _ ↦ by
    have heq : seqFormLabels (∅ : Finset (Lab × Formula Atm)) {(x, φ)} = {x} := by ext y; simp
    rw [heq, Finset.card_singleton]

theorem isFlat_initSequent (x : Lab) (φ : Formula Atm) : (initSequent x φ).IsFlat := rfl
theorem isLine_initSequent (x : Lab) (φ : Formula Atm) : (initSequent x φ).IsLine :=
  (isFlat_initSequent x φ).isLine
@[simp] theorem labels_initSequent (x : Lab) (φ : Formula Atm) :
    (initSequent x φ).labels = {x} := by ext y; simp [initSequent]
@[simp] theorem root_initSequent (x : Lab) (φ : Formula Atm) : (initSequent x φ).root = x := by
  have := (initSequent x φ).root_mem_labels; rwa [labels_initSequent, Finset.mem_singleton] at this
theorem isLeaf_initSequent_iff (x : Lab) (φ : Formula Atm) {y : Lab} :
    (initSequent x φ).IsLeaf y ↔ y = x := by rw [isLeaf_iff_eq_root_of_empty rfl, root_initSequent]

/-- Bottom-up addition of $x : \varphi$ to the antecedent at $x \in \mathsf{Lab}(S)$. -/
noncomputable def insertAnt (S : TreeSequent Atm Lab) (x : Lab) (hx : x ∈ S.labels)
    (φ : Formula Atm) : TreeSequent Atm Lab where
  rel := S.rel
  ant := insertForm x φ S.ant
  con := S.con
  isRelTree_rel := S.isRelTree_rel
  formLabels_subset := fun hne _ hy ↦ (mem_seqFormLabels_insertForm_left.mp hy).elim
    (fun h ↦ h ▸ (labels_eq_relLabels_of_nonempty hne ▸ hx)) (S.formLabels_subset hne ·)
  card_formLabels_eq_one := fun hemp ↦ by
    have heq : seqFormLabels (insertForm x φ S.ant) S.con = S.labels := by
      ext y; rw [mem_seqFormLabels_insertForm_left, ← labels_eq_seqFormLabels_of_empty hemp]
      exact ⟨fun h ↦ h.elim (· ▸ hx) id, Or.inr⟩
    rw [heq, labels_eq_singleton_root_of_empty hemp, Finset.card_singleton]

@[simp] theorem labels_insertAnt (S : TreeSequent Atm Lab) (x : Lab) (hx : x ∈ S.labels)
    (φ : Formula Atm) : (S.insertAnt x hx φ).labels = S.labels := by
  ext y; rw [mem_labels_iff, insertAnt, mem_seqFormLabels_insertForm_left]
  exact ⟨fun h ↦ h.elim (mem_labels_iff.mpr ∘ Or.inl)
    (fun h' ↦ h'.elim (· ▸ hx) (mem_labels_iff.mpr ∘ Or.inr)),
    fun h ↦ (mem_labels_iff.mp h).elim Or.inl (Or.inr ∘ Or.inr)⟩
@[simp] theorem root_insertAnt (S : TreeSequent Atm Lab) (x : Lab) (hx : x ∈ S.labels)
    (φ : Formula Atm) : (S.insertAnt x hx φ).root = S.root := by
  symm; rw [← eq_root_iff_forall_existsUnique_walk, labels_insertAnt]
  exact ⟨S.root_mem_labels, fun _ hy ↦ S.existsUnique_walk_from_root hy⟩
@[simp] theorem isLine_insertAnt_iff (S : TreeSequent Atm Lab) (x : Lab) (hx : x ∈ S.labels)
    (φ : Formula Atm) : (S.insertAnt x hx φ).IsLine ↔ S.IsLine := Iff.rfl

/-- Bottom-up addition of $x : \varphi$ to the consequent at $x \in \mathsf{Lab}(S)$. -/
noncomputable def insertCon (S : TreeSequent Atm Lab) (x : Lab) (hx : x ∈ S.labels)
    (φ : Formula Atm) : TreeSequent Atm Lab where
  rel := S.rel
  ant := S.ant
  con := insertForm x φ S.con
  isRelTree_rel := S.isRelTree_rel
  formLabels_subset := fun hne _ hy ↦ (mem_seqFormLabels_insertForm_right.mp hy).elim
    (fun h ↦ h ▸ (labels_eq_relLabels_of_nonempty hne ▸ hx)) (S.formLabels_subset hne ·)
  card_formLabels_eq_one := fun hemp ↦ by
    have heq : seqFormLabels S.ant (insertForm x φ S.con) = S.labels := by
      ext y; rw [mem_seqFormLabels_insertForm_right, ← labels_eq_seqFormLabels_of_empty hemp]
      exact ⟨fun h ↦ h.elim (· ▸ hx) id, Or.inr⟩
    rw [heq, labels_eq_singleton_root_of_empty hemp, Finset.card_singleton]

@[simp] theorem labels_insertCon (S : TreeSequent Atm Lab) (x : Lab) (hx : x ∈ S.labels)
    (φ : Formula Atm) : (S.insertCon x hx φ).labels = S.labels := by
  ext y; rw [mem_labels_iff, insertCon, mem_seqFormLabels_insertForm_right]
  exact ⟨fun h ↦ h.elim (mem_labels_iff.mpr ∘ Or.inl)
    (fun h' ↦ h'.elim (· ▸ hx) (mem_labels_iff.mpr ∘ Or.inr)),
    fun h ↦ (mem_labels_iff.mp h).elim Or.inl (Or.inr ∘ Or.inr)⟩
@[simp] theorem root_insertCon (S : TreeSequent Atm Lab) (x : Lab) (hx : x ∈ S.labels)
    (φ : Formula Atm) : (S.insertCon x hx φ).root = S.root := by
  symm; rw [← eq_root_iff_forall_existsUnique_walk, labels_insertCon]
  exact ⟨S.root_mem_labels, fun _ hy ↦ S.existsUnique_walk_from_root hy⟩
@[simp] theorem isLine_insertCon_iff (S : TreeSequent Atm Lab) (x : Lab) (hx : x ∈ S.labels)
    (φ : Formula Atm) : (S.insertCon x hx φ).IsLine ↔ S.IsLine := Iff.rfl

/-- Bottom-up fresh-leaf extension adjoining $xRy$ for $x \in \mathsf{Lab}(S)$ and
$y \notin \mathsf{Lab}(S)$. -/
noncomputable def extendLeaf (S : TreeSequent Atm Lab) (x y : Lab) (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) : TreeSequent Atm Lab where
  rel := insertEdge x y S.rel
  ant := S.ant
  con := S.con
  isRelTree_rel := by
    by_cases hne : S.rel.Nonempty
    · exact S.isRelTree_rel.insert_fresh_leaf hne ((labels_eq_relLabels_of_nonempty hne) ▸ hx)
        (fun hyR ↦ hy (mem_labels_iff.mpr (Or.inl hyR)))
    · have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
      have heq : insertEdge x y S.rel = {(x, y)} := by ext e; simp [hemp]
      rw [heq]; exact isRelTree_singleton (fun hxy ↦ hy (hxy ▸ hx))
  formLabels_subset := fun _ z hz ↦ by
    by_cases hne : S.rel.Nonempty
    · exact relLabels_mono (subset_insertEdge x y S.rel) (S.formLabels_subset hne hz)
    · have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
      have hzS : z ∈ S.labels := mem_labels_iff.mpr (Or.inr hz)
      have hx' := hx; rw [labels_eq_singleton_root_of_empty hemp, Finset.mem_singleton] at hzS hx'
      rw [hzS, ← hx']; exact fst_mem_relLabels (mem_insertEdge_iff.mpr (Or.inl rfl))
  card_formLabels_eq_one := fun hemp ↦
    False.elim (Finset.ne_empty_of_mem (mem_insertEdge_iff.mpr (Or.inl rfl)) hemp)

theorem mem_labels_extendLeaf_iff (S : TreeSequent Atm Lab) (x y : Lab)
    (hx : x ∈ S.labels) (hy : y ∉ S.labels) {z : Lab} :
    z ∈ (S.extendLeaf x y hx hy).labels ↔ z = y ∨ z ∈ S.labels := by
  rw [labels_eq_relLabels_of_nonempty ⟨(x, y), mem_insertEdge_iff.mpr (Or.inl rfl)⟩]
  simp only [extendLeaf, mem_relLabels_iff, mem_insertEdge_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, (heq | hm) | (heq | hm)⟩
    · exact Or.inr ((Prod.mk.inj heq).1 ▸ hx)
    · exact Or.inr (mem_labels_iff.mpr (Or.inl (fst_mem_relLabels hm)))
    · exact Or.inl (Prod.mk.inj heq).2
    · exact Or.inr (mem_labels_iff.mpr (Or.inl (snd_mem_relLabels hm)))
  · rintro (rfl | hzS)
    · exact ⟨x, Or.inr (Or.inl rfl)⟩
    · by_cases hne : S.rel.Nonempty
      · rw [labels_eq_relLabels_of_nonempty hne] at hzS
        exact (mem_relLabels_iff.mp hzS).imp fun _ h ↦ h.imp Or.inr Or.inr
      · have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
        have hx' := hx; rw [labels_eq_singleton_root_of_empty hemp, Finset.mem_singleton] at hzS hx'
        exact ⟨y, Or.inl (Or.inl (by rw [hzS, hx']))⟩

theorem isLeaf_extendLeaf_self (S : TreeSequent Atm Lab) (x y : Lab) (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) : (S.extendLeaf x y hx hy).IsLeaf y := by
  refine ⟨(mem_labels_extendLeaf_iff S x y hx hy).mpr (Or.inl rfl), fun _ hyz ↦ ?_⟩
  exact (mem_insertEdge_iff.mp hyz).elim (fun heq ↦ hy ((Prod.mk.inj heq).1 ▸ hx))
    (fun hm ↦ hy (mem_labels_iff.mpr (Or.inl (fst_mem_relLabels hm))))

theorem IsLine.extendLeaf {S : TreeSequent Atm Lab} (hL : S.IsLine) {x y : Lab}
    (hxLeaf : S.IsLeaf x) (hy : y ∉ S.labels) : (S.extendLeaf x y hxLeaf.1 hy).IsLine := by
  have hout := isLine_iff_outDegree_le_one.mp hL
  refine isLine_iff_outDegree_le_one.mpr fun z _ w₁ w₂ h₁ h₂ ↦ ?_
  rcases mem_insertEdge_iff.mp h₁ with he₁ | hm₁ <;> rcases mem_insertEdge_iff.mp h₂ with he₂ | hm₂
  · exact (Prod.mk.inj he₁).2.trans (Prod.mk.inj he₂).2.symm
  · exact False.elim (hxLeaf.2 w₂ ((Prod.mk.inj he₁).1 ▸ hm₂))
  · exact False.elim (hxLeaf.2 w₁ ((Prod.mk.inj he₂).1 ▸ hm₁))
  · exact hout z (mem_labels_iff.mpr (Or.inl (fst_mem_relLabels hm₁))) w₁ w₂ hm₁ hm₂

/-- Relabels a tree sequent along a bijection $\sigma : \mathsf{Lab} \simeq \mathsf{Lab}'$. -/
def mapLabels {Lab' : Type*} (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab') :
    TreeSequent Atm Lab' :=
  let eRel := (Equiv.prodCongr σ σ).toEmbedding
  let eForm := (Equiv.prodCongr σ (Equiv.refl (Formula Atm))).toEmbedding
  have hmem_rel : ∀ {y : Lab'}, y ∈ relLabels (S.rel.map eRel) ↔ σ.symm y ∈ relLabels S.rel := by
    intro y; simp only [mem_relLabels_iff, eRel, Finset.mem_map_equiv]
    exact ⟨fun ⟨z, h⟩ ↦ ⟨σ.symm z, h⟩, fun ⟨w, h⟩ ↦ ⟨σ w, by simpa using h⟩⟩
  have hmem_seq : ∀ {y : Lab'}, y ∈ seqFormLabels (S.ant.map eForm) (S.con.map eForm) ↔
      σ.symm y ∈ seqFormLabels S.ant S.con := by
    intro y; simp [mem_seqFormLabels_iff, mem_formLabels_iff, eForm, Finset.mem_map_equiv]
  { rel := S.rel.map eRel, ant := S.ant.map eForm, con := S.con.map eForm
    isRelTree_rel := fun hne ↦ by
      obtain ⟨_, he'⟩ := hne; obtain ⟨e, he, _⟩ := Finset.mem_map.mp he'
      have hSne : S.rel.Nonempty := ⟨e, he⟩
      have hwalk_fwd : ∀ {u v : Lab} {p : List Lab},
          IsRelWalk S.rel u v p → IsRelWalk (S.rel.map eRel) (σ u) (σ v) (p.map σ) := by
        intro u v p hp; induction hp with
        | nil u => exact .nil (σ u)
        | cons hab _ ih => exact .cons (Finset.mem_map.mpr ⟨_, hab, rfl⟩) ih
      have hwalk_bwd : ∀ {u' v' : Lab'} {q' : List Lab'}, IsRelWalk (S.rel.map eRel) u' v' q' →
          ∃ p, q' = p.map σ ∧ IsRelWalk S.rel (σ.symm u') (σ.symm v') p := by
        intro u' v' q' hq'; induction hq' with
        | nil u' => exact ⟨[σ.symm u'], by simp, .nil _⟩
        | @cons a' _ _ _ hab' _ ih =>
            obtain ⟨p, rfl, hp⟩ := ih
            exact ⟨σ.symm a' :: p, by simp, .cons (by simpa [eRel] using hab') hp⟩
      refine ⟨σ (S.isRelTree_rel.root hSne),
        hmem_rel.mpr (by simpa using S.isRelTree_rel.root_mem hSne), fun v' hv' ↦ ?_⟩
      obtain ⟨p, hp, hp_uniq⟩ := S.isRelTree_rel.existsUnique_walk hSne (hmem_rel.mp hv')
      refine ⟨p.map σ, by simpa using hwalk_fwd hp, fun q' hq' ↦ ?_⟩
      obtain ⟨q, rfl, hq⟩ := hwalk_bwd hq'; rw [hp_uniq q (by simpa using hq)]
    formLabels_subset := fun hne _ hy ↦ by
      obtain ⟨_, he'⟩ := hne; obtain ⟨e, he, _⟩ := Finset.mem_map.mp he'
      exact hmem_rel.mpr (S.formLabels_subset ⟨e, he⟩ (hmem_seq.mp hy))
    card_formLabels_eq_one := fun hemp ↦ by
      have heq : seqFormLabels (S.ant.map eForm) (S.con.map eForm) =
          (seqFormLabels S.ant S.con).map σ.toEmbedding := by
        ext y; simp [hmem_seq, Finset.mem_map_equiv]
      rw [heq, Finset.card_map, S.card_formLabels_eq_one (Finset.map_eq_empty.mp hemp)] }

/-- Indexed union $\bigcup_{i \in I} f(i)$ of relational atom sets without `[DecidableEq Lab]`. -/
noncomputable def biUnionRel {ι : Type*} (I : Finset ι)
    (f : ι → Finset (Lab × Lab)) : Finset (Lab × Lab) := by classical exact I.biUnion f
@[simp, grind =] theorem mem_biUnionRel_iff {ι : Type*} {I : Finset ι}
    {f : ι → Finset (Lab × Lab)} {e : Lab × Lab} :
    e ∈ biUnionRel I f ↔ ∃ i ∈ I, e ∈ f i := by classical change e ∈ I.biUnion f ↔ _; simp

/-- Indexed union $\bigcup_{i \in I} g(i)$ of labeled formula sets without `[DecidableEq]`. -/
noncomputable def biUnionForm {ι : Type*} (I : Finset ι)
    (g : ι → Finset (Lab × Formula Atm)) : Finset (Lab × Formula Atm) := by
  classical exact I.biUnion g
@[simp, grind =] theorem mem_biUnionForm_iff {ι : Type*} {I : Finset ι}
    {g : ι → Finset (Lab × Formula Atm)} {p : Lab × Formula Atm} :
    p ∈ biUnionForm I g ↔ ∃ i ∈ I, p ∈ g i := by classical change p ∈ I.biUnion g ↔ _; simp

private lemma mem_seqFormLabels_biUnionForm {ι : Type*} {I : Finset ι}
    {g₁ g₂ : ι → Finset (Lab × Formula Atm)} {z : Lab} :
    z ∈ seqFormLabels (biUnionForm I g₁) (biUnionForm I g₂) ↔
      ∃ i ∈ I, z ∈ seqFormLabels (g₁ i) (g₂ i) := by
  simp only [mem_seqFormLabels_iff, mem_formLabels_iff, mem_biUnionForm_iff]; grind

/-- Binary union $\mathcal{T}_1 \cup \mathcal{T}_2$ of relational atom sets. -/
noncomputable def unionRel (T₁ T₂ : Finset (Lab × Lab)) : Finset (Lab × Lab) := by
  classical exact T₁ ∪ T₂
@[simp, grind =] theorem mem_unionRel_iff {T₁ T₂ : Finset (Lab × Lab)} {e : Lab × Lab} :
    e ∈ unionRel T₁ T₂ ↔ e ∈ T₁ ∨ e ∈ T₂ := by classical change e ∈ T₁ ∪ T₂ ↔ _; simp

/-- Composes a non-empty finite family $(S_i)_{i \in I}$ of tree sequents sharing a common root $r$
when the union of their relational atom sets forms a directed tree ($\bigodot_{i \in I} S_i$). -/
noncomputable def mkOfSharedRootPaths {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    (F : ι → TreeSequent Atm Lab) (r : Lab) (hroot : ∀ i ∈ I, (F i).root = r)
    (hTree : IsRelTree (biUnionRel I fun i ↦ (F i).rel)) : TreeSequent Atm Lab where
  rel := biUnionRel I fun i ↦ (F i).rel
  ant := biUnionForm I fun i ↦ (F i).ant
  con := biUnionForm I fun i ↦ (F i).con
  isRelTree_rel := hTree
  formLabels_subset := fun hne z hz ↦ by
    obtain ⟨i, hi, hzi⟩ := mem_seqFormLabels_biUnionForm.mp hz
    by_cases hnei : (F i).rel.Nonempty
    · exact relLabels_mono (fun _ he ↦ mem_biUnionRel_iff.mpr ⟨i, hi, he⟩)
        ((F i).formLabels_subset hnei hzi)
    · have hzl : z ∈ (F i).labels := mem_labels_iff.mpr (Or.inr hzi)
      rw [labels_eq_singleton_root_of_empty (Finset.not_nonempty_iff_eq_empty.mp hnei),
        hroot i hi, Finset.mem_singleton] at hzl; subst hzl
      obtain ⟨e, he⟩ := hne; obtain ⟨j, hj, hej⟩ := mem_biUnionRel_iff.mp he
      have hrj : z ∈ relLabels (F j).rel := by
        rw [← hroot j hj, ← labels_eq_relLabels_of_nonempty ⟨e, hej⟩]; exact (F j).root_mem_labels
      exact relLabels_mono (fun _ h ↦ mem_biUnionRel_iff.mpr ⟨j, hj, h⟩) hrj
  card_formLabels_eq_one := fun hemp ↦ by
    have hall_emp : ∀ i ∈ I, (F i).rel = ∅ := fun i hi ↦
      Finset.subset_empty.mp (hemp ▸ fun _ he ↦ mem_biUnionRel_iff.mpr ⟨i, hi, he⟩)
    have heq : seqFormLabels (biUnionForm I fun i ↦ (F i).ant)
        (biUnionForm I fun i ↦ (F i).con) = {r} := by
      ext z; rw [mem_seqFormLabels_biUnionForm, Finset.mem_singleton]
      refine ⟨fun ⟨i, hi, hzi⟩ ↦ ?_, fun hzr ↦ ?_⟩
      · have hzl : z ∈ (F i).labels := mem_labels_iff.mpr (Or.inr hzi)
        rwa [labels_eq_singleton_root_of_empty (hall_emp i hi), hroot i hi,
          Finset.mem_singleton] at hzl
      · subst hzr; obtain ⟨i₀, hi₀⟩ := hI
        refine ⟨i₀, hi₀, ?_⟩
        rw [← labels_eq_seqFormLabels_of_empty (hall_emp i₀ hi₀), ← hroot i₀ hi₀]
        exact (F i₀).root_mem_labels
    rw [heq, Finset.card_singleton]

/-- Binary sequent composition $S_1 \odot S_2$ of two tree sequents sharing a common root when
$\mathcal{T}_1 \cup \mathcal{T}_2$ is a directed tree. -/
noncomputable def scomp (S₁ S₂ : TreeSequent Atm Lab) (hroot : S₁.root = S₂.root)
    (hTree : IsRelTree (unionRel S₁.rel S₂.rel)) : TreeSequent Atm Lab :=
  mkOfSharedRootPaths ({true, false} : Finset Bool) ⟨true, by simp⟩
    (fun b ↦ cond b S₁ S₂) S₁.root (fun b _ ↦ by cases b <;> simp [hroot])
    (by
      have heq : (biUnionRel ({true, false} : Finset Bool) fun b ↦ (cond b S₁ S₂).rel) =
          unionRel S₁.rel S₂.rel := by ext e; simp [or_comm]
      rwa [heq])

/-- Satisfaction $\mathbf{M}, \mu \models S$ of $\mathcal{T}, \Gamma \vdash \Delta$ in a `GLModel`
$\mathbf{M}$ under world assignment $\mu$. -/
def SatisfiedBy (S : TreeSequent Atm Lab) (M : GLModel.{u, w} Atm) (μ : Assignment Lab M) : Prop :=
  ((∀ x y : Lab, (x, y) ∈ S.rel → (μ x, μ y) ∈ M.rel) ∧
    (∀ (x : Lab) (φ : Formula Atm), (x, φ) ∈ S.ant → M.Satisfies (μ x) φ)) →
    ∃ (y : Lab) (ψ : Formula Atm), (y, ψ) ∈ S.con ∧ M.Satisfies (μ y) ψ
lemma satisfiedBy_def (S : TreeSequent Atm Lab) (M : GLModel.{u, w} Atm) (μ : Assignment Lab M) :
    S.SatisfiedBy M μ = (((∀ x y : Lab, (x, y) ∈ S.rel → (μ x, μ y) ∈ M.rel) ∧
      (∀ (x : Lab) (φ : Formula Atm), (x, φ) ∈ S.ant → M.Satisfies (μ x) φ)) →
      ∃ (y : Lab) (ψ : Formula Atm), (y, ψ) ∈ S.con ∧ M.Satisfies (μ y) ψ) := rfl
@[simp, grind =] theorem satisfiedBy_iff {S : TreeSequent Atm Lab} {M : GLModel.{u, w} Atm}
    {μ : Assignment Lab M} : S.SatisfiedBy M μ ↔
      (((∀ x y : Lab, (x, y) ∈ S.rel → (μ x, μ y) ∈ M.rel) ∧
        (∀ (x : Lab) (φ : Formula Atm), (x, φ) ∈ S.ant → M.Satisfies (μ x) φ)) →
        ∃ (y : Lab) (ψ : Formula Atm), (y, ψ) ∈ S.con ∧ M.Satisfies (μ y) ψ) := Iff.rfl

/-- Validity $\models S$ of a tree sequent across all `GLModel`s in universe $0$ and assignments. -/
def IsValid (S : TreeSequent Atm Lab) : Prop :=
  ∀ (M : GLModel.{u, 0} Atm) (μ : Assignment Lab M), S.SatisfiedBy M μ
lemma isValid_def (S : TreeSequent Atm Lab) :
    S.IsValid = ∀ (M : GLModel.{u, 0} Atm) (μ : Assignment Lab M), S.SatisfiedBy M μ := rfl
@[simp, grind =] theorem isValid_iff {S : TreeSequent Atm Lab} :
    S.IsValid ↔ ∀ (M : GLModel.{u, 0} Atm) (μ : Assignment Lab M), S.SatisfiedBy M μ := Iff.rfl

/-- Universe-polymorphic validity of a tree sequent across all `GLModel`s in `Type w`. -/
def IsValidUniv (S : TreeSequent Atm Lab) : Prop :=
  ∀ (M : GLModel.{u, w} Atm) (μ : Assignment Lab M), S.SatisfiedBy M μ
lemma isValidUniv_def (S : TreeSequent Atm Lab) : IsValidUniv.{u, v, w} S =
    ∀ (M : GLModel.{u, w} Atm) (μ : Assignment Lab M), S.SatisfiedBy M μ := rfl
@[simp, grind =] theorem isValidUniv_iff {S : TreeSequent Atm Lab} : IsValidUniv.{u, v, w} S ↔
    ∀ (M : GLModel.{u, w} Atm) (μ : Assignment Lab M), S.SatisfiedBy M μ := Iff.rfl

/-- Invalidity $\not\models S$ of a tree sequent. -/
def IsInvalid (S : TreeSequent Atm Lab) : Prop := ¬ S.IsValid
lemma isInvalid_def (S : TreeSequent Atm Lab) : S.IsInvalid = ¬ S.IsValid := rfl
@[simp, grind =] theorem isInvalid_iff {S : TreeSequent Atm Lab} :
    S.IsInvalid ↔ ¬ S.IsValid := Iff.rfl

/-- Universe-polymorphic validity of $\vdash x : \varphi$ coincides with validity of $\varphi$. -/
@[grind =] theorem isValidUniv_initSequent_iff (x : Lab) (φ : Formula Atm) :
    IsValidUniv.{u, v, w} (initSequent x φ) ↔ Formula.IsValidUniv.{u, w} φ := by
  refine ⟨fun h M w ↦ ?_, fun h M μ _ ↦ ⟨x, φ, Finset.mem_singleton_self _, h M (μ x)⟩⟩
  obtain ⟨_, ψ, hmem, hsat⟩ := h M (fun _ ↦ w)
    ⟨fun _ _ he ↦ by simp [initSequent] at he, fun _ _ ha ↦ by simp [initSequent] at ha⟩
  exact (Prod.mk.inj (Finset.mem_singleton.mp hmem)).2 ▸ hsat

/-- Validity of $\vdash x : \varphi$ coincides with formula validity $\models \varphi$. -/
@[grind =] theorem isValid_initSequent_iff (x : Lab) (φ : Formula Atm) :
    (initSequent x φ).IsValid ↔ φ.IsValid := isValidUniv_initSequent_iff.{u, v, 0} x φ

/-- Initial sequent predicate ($\mathsf{id}_1$, $\mathsf{id}_2$, or $\bot\mathsf{L}$). -/
def IsInitial (S : TreeSequent Atm Lab) : Prop :=
  (∃ (x : Lab) (p : Atm), (x, .var p) ∈ S.ant ∧ (x, .var p) ∈ S.con) ∨
    (∃ (x : Lab) (φ : Formula Atm), (x, φ.box) ∈ S.ant ∧ (x, φ.box) ∈ S.con) ∨
    (∃ x : Lab, (x, .bot) ∈ S.ant)
lemma isInitial_def (S : TreeSequent Atm Lab) : S.IsInitial =
    ((∃ (x : Lab) (p : Atm), (x, .var p) ∈ S.ant ∧ (x, .var p) ∈ S.con) ∨
      (∃ (x : Lab) (φ : Formula Atm), (x, φ.box) ∈ S.ant ∧ (x, φ.box) ∈ S.con) ∨
      (∃ x : Lab, (x, .bot) ∈ S.ant)) := rfl
@[simp, grind =] theorem isInitial_iff {S : TreeSequent Atm Lab} : S.IsInitial ↔
    (∃ (x : Lab) (p : Atm), (x, .var p) ∈ S.ant ∧ (x, .var p) ∈ S.con) ∨
      (∃ (x : Lab) (φ : Formula Atm), (x, φ.box) ∈ S.ant ∧ (x, φ.box) ∈ S.con) ∨
      (∃ x : Lab, (x, .bot) ∈ S.ant) := Iff.rfl

/-- Syntactic size $\mathsf{s}(S) := |\mathcal{T}| + |\Gamma| + |\Delta|$ of a tree sequent. -/
def size (S : TreeSequent Atm Lab) : ℕ := S.rel.card + S.ant.card + S.con.card
lemma size_def (S : TreeSequent Atm Lab) : S.size = S.rel.card + S.ant.card + S.con.card := rfl

end TreeSequent

end TreeSequents

end Papers.arxiv_2606_03484
