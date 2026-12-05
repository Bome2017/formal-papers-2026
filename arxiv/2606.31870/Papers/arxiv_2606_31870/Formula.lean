module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziano Dalmonte, Jim de Groot,
   "Intuitionistic Monotone Modal Logic: Proof Theory and Semantics", arXiv:2606.31870,
   https://arxiv.org/abs/2606.31870, DOI: https://doi.org/10.4204/EPTCS.447.16. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Union

/-!
# Modal Language $\mathcal{L}$ and Axiom Schemas for Intuitionistic Monotone Modal Logic

This module formalizes the propositional modal language $\mathcal{L}$ over an arbitrary type `P`
of proposition letters, derived connectives, formula complexity, uniform substitution,
modality-free fragments, finite subformula sets, and the modal axiom schemas used to define
constructive, Wijesekera, and intuitionistic monotone modal logics and their extensions.

## Main declarations

- `Papers.arxiv_2606_31870.Formula`: propositional modal formulas over `P`, with derived
  connectives `neg`, `top`, `biimp`, `bigAnd`, `multisetBigAnd`, `complexity`, `subst`,
  `IsBoxFree`, `IsDiamFree`, and finite `subformulas`.
- `Papers.arxiv_2606_31870.axMnc`, `Papers.arxiv_2606_31870.axIDiam`,
  `Papers.arxiv_2606_31870.axN`, `Papers.arxiv_2606_31870.axP`,
  `Papers.arxiv_2606_31870.axD`, `Papers.arxiv_2606_31870.axTBox`,
  `Papers.arxiv_2606_31870.axTDiam`, `Papers.arxiv_2606_31870.axT`,
  `Papers.arxiv_2606_31870.axKBox`, `Papers.arxiv_2606_31870.axKDiam`,
  `Papers.arxiv_2606_31870.axK`, `Papers.arxiv_2606_31870.axCBox`,
  `Papers.arxiv_2606_31870.axW`, `Papers.arxiv_2606_31870.axPBox`: modal axiom schemas.
- `Papers.arxiv_2606_31870.ExtAxiom`, `Papers.arxiv_2606_31870.extAxiomInstances`,
  `Papers.arxiv_2606_31870.extAxiomSet`: extension axiom labels and schematic instance sets.

## Source correspondence

- `calculus_IM_revision.tex`: `Formula`, `Formula.neg`, `Formula.top`, `Formula.biimp`,
  `Formula.bigAnd`, `Formula.multisetBigAnd`, `Formula.complexity`, `Formula.subst`,
  `Formula.IsBoxFree`, `Formula.IsDiamFree`, `Formula.subformulas`, `axMnc`, `axIDiam`, `axN`,
  `axP`, `axD`, `axTBox`, `axTDiam`, `axT`, `axKBox`, `axKDiam`, `axK`, `axCBox`, `axW`,
  `axPBox`, `ExtAxiom`, `extAxiomInstances`, `extAxiomSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31870

universe u v w

/-! ### Language $\mathcal{L}$ -/

/-- Formulas of the intuitionistic modal language $\mathcal{L}$ over proposition letters `P`. -/
inductive Formula (P : Type u) : Type u where
  /-- Propositional variable. -/ | var (p : P)
  /-- Falsum $\bot$. -/ | bot
  /-- Conjunction $\varphi \land \psi$. -/ | and (φ ψ : Formula P)
  /-- Disjunction $\varphi \lor \psi$. -/ | or (φ ψ : Formula P)
  /-- Implication $\varphi \to \psi$. -/ | imp (φ ψ : Formula P)
  /-- Necessity modality $\Box \varphi$. -/ | box (φ : Formula P)
  /-- Possibility modality $\Diamond \varphi$. -/ | diam (φ : Formula P)
  deriving DecidableEq

namespace Formula

section Connectives

variable {P : Type u}

/-- Default formula instance given by $\bot$. -/
instance instInhabited : Inhabited (Formula P) := ⟨.bot⟩

/-- The type of formulas over any variable type `P` is nontrivial. -/
instance instNontrivial : Nontrivial (Formula P) := ⟨⟨.bot, .box .bot, by simp⟩⟩

/-- Negation $\neg \varphi := \varphi \to \bot$. -/
def neg (φ : Formula P) : Formula P := φ.imp .bot
/-- Definitional expansion of `Formula.neg`. -/
theorem neg_def (φ : Formula P) : φ.neg = φ.imp .bot := by rfl

/-- Verum $\top := \neg \bot$. -/
def top : Formula P := (bot : Formula P).neg
/-- Definitional expansion of `Formula.top`. -/
theorem top_def : (top : Formula P) = (bot : Formula P).neg := by rfl

/-- Bi-implication $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
def biimp (φ ψ : Formula P) : Formula P := (φ.imp ψ).and (ψ.imp φ)
/-- Definitional expansion of `Formula.biimp`. -/
theorem biimp_def (φ ψ : Formula P) : φ.biimp ψ = (φ.imp ψ).and (ψ.imp φ) := by rfl

/-- Finite conjunction of a list of formulas, returning $\top$ on the empty list. -/
@[expose] def bigAnd : List (Formula P) → Formula P
  | [] => top
  | φ :: l => φ.and (bigAnd l)
/-- Definitional expansion of `Formula.bigAnd` on `[]`. -/
@[simp, grind =] theorem bigAnd_nil : bigAnd ([] : List (Formula P)) = top := by rfl
/-- Definitional expansion of `Formula.bigAnd` on `φ :: l`. -/
@[simp, grind =] theorem bigAnd_cons (φ : Formula P) (l : List (Formula P)) :
    bigAnd (φ :: l) = φ.and (bigAnd l) := by rfl

/-- Finite conjunction of a multiset of formulas, returning $\top$ on the empty multiset. -/
noncomputable def multisetBigAnd (m : Multiset (Formula P)) : Formula P := bigAnd m.toList
/-- Definitional expansion of `Formula.multisetBigAnd`. -/
theorem multisetBigAnd_def (m : Multiset (Formula P)) :
    multisetBigAnd m = bigAnd m.toList := by rfl
@[simp, grind =] theorem multisetBigAnd_zero :
    multisetBigAnd (0 : Multiset (Formula P)) = top := by
  simp [multisetBigAnd_def]
@[simp, grind =] theorem multisetBigAnd_singleton (φ : Formula P) :
    multisetBigAnd ({φ} : Multiset (Formula P)) = φ.and top := by
  simp [multisetBigAnd_def]

/-- Complexity of a formula, counting binary connectives and unary modalities. -/
def complexity : Formula P → ℕ
  | .var _ | .bot => 0
  | .and φ ψ | .or φ ψ | .imp φ ψ => complexity φ + complexity ψ + 1
  | .box φ | .diam φ => complexity φ + 1

@[simp, grind =] theorem complexity_var (p : P) : complexity (.var p) = 0 := by rfl
@[simp, grind =] theorem complexity_bot : complexity (.bot : Formula P) = 0 := by rfl
@[simp, grind =] theorem complexity_and (φ ψ : Formula P) :
    complexity (φ.and ψ) = complexity φ + complexity ψ + 1 := by rfl
@[simp, grind =] theorem complexity_or (φ ψ : Formula P) :
    complexity (φ.or ψ) = complexity φ + complexity ψ + 1 := by rfl
@[simp, grind =] theorem complexity_imp (φ ψ : Formula P) :
    complexity (φ.imp ψ) = complexity φ + complexity ψ + 1 := by rfl
@[simp, grind =] theorem complexity_box (φ : Formula P) :
    complexity φ.box = complexity φ + 1 := by rfl
@[simp, grind =] theorem complexity_diam (φ : Formula P) :
    complexity φ.diam = complexity φ + 1 := by rfl
@[simp, grind =] theorem complexity_neg (φ : Formula P) :
    complexity φ.neg = complexity φ + 1 := by simp [neg_def]
@[simp, grind =] theorem complexity_top : complexity (.top : Formula P) = 1 := by simp [top_def]
@[simp, grind =] theorem complexity_biimp (φ ψ : Formula P) :
    complexity (φ.biimp ψ) = (complexity φ + complexity ψ + 1) +
      (complexity ψ + complexity φ + 1) + 1 := by simp [biimp_def]

end Connectives

section Substitution

variable {P : Type u} {Q : Type v} {R : Type w}

/-- Uniform substitution of proposition letters along `σ : P → Formula Q`. -/
def subst (σ : P → Formula Q) : Formula P → Formula Q
  | .var p => σ p
  | .bot => .bot
  | .and φ ψ => (φ.subst σ).and (ψ.subst σ)
  | .or φ ψ => (φ.subst σ).or (ψ.subst σ)
  | .imp φ ψ => (φ.subst σ).imp (ψ.subst σ)
  | .box φ => (φ.subst σ).box
  | .diam φ => (φ.subst σ).diam

@[simp, grind =] theorem subst_var (σ : P → Formula Q) (p : P) :
    (Formula.var p).subst σ = σ p := by rfl
@[simp, grind =] theorem subst_bot (σ : P → Formula Q) :
    (Formula.bot : Formula P).subst σ = .bot := by rfl
@[simp, grind =] theorem subst_and (σ : P → Formula Q) (φ ψ : Formula P) :
    (φ.and ψ).subst σ = (φ.subst σ).and (ψ.subst σ) := by rfl
@[simp, grind =] theorem subst_or (σ : P → Formula Q) (φ ψ : Formula P) :
    (φ.or ψ).subst σ = (φ.subst σ).or (ψ.subst σ) := by rfl
@[simp, grind =] theorem subst_imp (σ : P → Formula Q) (φ ψ : Formula P) :
    (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := by rfl
@[simp, grind =] theorem subst_box (σ : P → Formula Q) (φ : Formula P) :
    φ.box.subst σ = (φ.subst σ).box := by rfl
@[simp, grind =] theorem subst_diam (σ : P → Formula Q) (φ : Formula P) :
    φ.diam.subst σ = (φ.subst σ).diam := by rfl
@[simp, grind =] theorem subst_neg (σ : P → Formula Q) (φ : Formula P) :
    φ.neg.subst σ = (φ.subst σ).neg := by simp [neg_def]
@[simp, grind =] theorem subst_top (σ : P → Formula Q) :
    (Formula.top : Formula P).subst σ = .top := by simp [top_def]
@[simp, grind =] theorem subst_biimp (σ : P → Formula Q) (φ ψ : Formula P) :
    (φ.biimp ψ).subst σ = (φ.subst σ).biimp (ψ.subst σ) := by simp [biimp_def]
@[simp, grind =] theorem subst_bigAnd (σ : P → Formula Q) :
    ∀ l : List (Formula P), (bigAnd l).subst σ = bigAnd (l.map (subst σ))
  | [] => by simp
  | φ :: l => by simp [subst_bigAnd σ l]

/-- Substituting each variable by itself leaves a formula unchanged. -/
@[simp, grind =]
theorem subst_id : ∀ φ : Formula P, φ.subst Formula.var = φ
  | .var _ | .bot => by simp
  | .and φ ψ | .or φ ψ | .imp φ ψ => by simp [subst_id φ, subst_id ψ]
  | .box φ | .diam φ => by simp [subst_id φ]

/-- Composition of uniform substitutions. -/
@[simp, grind =]
theorem subst_comp (τ : Q → Formula R) (σ : P → Formula Q) :
    ∀ φ : Formula P, (φ.subst σ).subst τ = φ.subst (fun p ↦ (σ p).subst τ)
  | .var _ | .bot => by simp
  | .and φ ψ | .or φ ψ | .imp φ ψ => by simp [subst_comp τ σ φ, subst_comp τ σ ψ]
  | .box φ | .diam φ => by simp [subst_comp τ σ φ]

end Substitution

section ModalityFree

variable {P : Type u}

/-- Predicate stating that a formula contains no occurrence of $\Box$. -/
def IsBoxFree : Formula P → Prop
  | .var _ | .bot => True
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.IsBoxFree ∧ ψ.IsBoxFree
  | .box _ => False
  | .diam φ => φ.IsBoxFree

@[simp, grind =] theorem isBoxFree_var (p : P) : (Formula.var p).IsBoxFree ↔ True := by rfl
@[simp, grind =] theorem isBoxFree_bot : (Formula.bot : Formula P).IsBoxFree ↔ True := by rfl
@[simp, grind =] theorem isBoxFree_and (φ ψ : Formula P) :
    (φ.and ψ).IsBoxFree ↔ φ.IsBoxFree ∧ ψ.IsBoxFree := by rfl
@[simp, grind =] theorem isBoxFree_or (φ ψ : Formula P) :
    (φ.or ψ).IsBoxFree ↔ φ.IsBoxFree ∧ ψ.IsBoxFree := by rfl
@[simp, grind =] theorem isBoxFree_imp (φ ψ : Formula P) :
    (φ.imp ψ).IsBoxFree ↔ φ.IsBoxFree ∧ ψ.IsBoxFree := by rfl
@[simp, grind =] theorem isBoxFree_box (φ : Formula P) : φ.box.IsBoxFree ↔ False := by rfl
@[simp, grind =] theorem isBoxFree_diam (φ : Formula P) :
    φ.diam.IsBoxFree ↔ φ.IsBoxFree := by rfl
@[simp, grind =] theorem isBoxFree_neg (φ : Formula P) :
    φ.neg.IsBoxFree ↔ φ.IsBoxFree := by simp [neg_def]
@[simp, grind =] theorem isBoxFree_top :
    (Formula.top : Formula P).IsBoxFree ↔ True := by simp [top_def]
@[simp, grind =] theorem isBoxFree_biimp (φ ψ : Formula P) :
    (φ.biimp ψ).IsBoxFree ↔ φ.IsBoxFree ∧ ψ.IsBoxFree := by simp [biimp_def, and_comm]
@[simp, grind =] theorem isBoxFree_bigAnd :
    ∀ l : List (Formula P), (bigAnd l).IsBoxFree ↔ ∀ φ ∈ l, φ.IsBoxFree
  | [] => by simp
  | φ :: l => by simp [isBoxFree_bigAnd l]

/-- Decidability of `Formula.IsBoxFree`. -/
instance instDecidablePredIsBoxFree : DecidablePred (IsBoxFree (P := P))
  | .var _ | .bot => isTrue (by simp)
  | .and φ ψ =>
      let _ := instDecidablePredIsBoxFree φ
      let _ := instDecidablePredIsBoxFree ψ
      decidable_of_iff (φ.IsBoxFree ∧ ψ.IsBoxFree) (isBoxFree_and φ ψ).symm
  | .or φ ψ =>
      let _ := instDecidablePredIsBoxFree φ
      let _ := instDecidablePredIsBoxFree ψ
      decidable_of_iff (φ.IsBoxFree ∧ ψ.IsBoxFree) (isBoxFree_or φ ψ).symm
  | .imp φ ψ =>
      let _ := instDecidablePredIsBoxFree φ
      let _ := instDecidablePredIsBoxFree ψ
      decidable_of_iff (φ.IsBoxFree ∧ ψ.IsBoxFree) (isBoxFree_imp φ ψ).symm
  | .box _ => isFalse (by simp)
  | .diam φ =>
      let _ := instDecidablePredIsBoxFree φ
      decidable_of_iff φ.IsBoxFree (isBoxFree_diam φ).symm

/-- Predicate stating that a formula contains no occurrence of $\Diamond$. -/
def IsDiamFree : Formula P → Prop
  | .var _ | .bot => True
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.IsDiamFree ∧ ψ.IsDiamFree
  | .box φ => φ.IsDiamFree
  | .diam _ => False

@[simp, grind =] theorem isDiamFree_var (p : P) : (Formula.var p).IsDiamFree ↔ True := by rfl
@[simp, grind =] theorem isDiamFree_bot : (Formula.bot : Formula P).IsDiamFree ↔ True := by rfl
@[simp, grind =] theorem isDiamFree_and (φ ψ : Formula P) :
    (φ.and ψ).IsDiamFree ↔ φ.IsDiamFree ∧ ψ.IsDiamFree := by rfl
@[simp, grind =] theorem isDiamFree_or (φ ψ : Formula P) :
    (φ.or ψ).IsDiamFree ↔ φ.IsDiamFree ∧ ψ.IsDiamFree := by rfl
@[simp, grind =] theorem isDiamFree_imp (φ ψ : Formula P) :
    (φ.imp ψ).IsDiamFree ↔ φ.IsDiamFree ∧ ψ.IsDiamFree := by rfl
@[simp, grind =] theorem isDiamFree_box (φ : Formula P) :
    φ.box.IsDiamFree ↔ φ.IsDiamFree := by rfl
@[simp, grind =] theorem isDiamFree_diam (φ : Formula P) :
    φ.diam.IsDiamFree ↔ False := by rfl
@[simp, grind =] theorem isDiamFree_neg (φ : Formula P) :
    φ.neg.IsDiamFree ↔ φ.IsDiamFree := by simp [neg_def]
@[simp, grind =] theorem isDiamFree_top :
    (Formula.top : Formula P).IsDiamFree ↔ True := by simp [top_def]
@[simp, grind =] theorem isDiamFree_biimp (φ ψ : Formula P) :
    (φ.biimp ψ).IsDiamFree ↔ φ.IsDiamFree ∧ ψ.IsDiamFree := by simp [biimp_def, and_comm]
@[simp, grind =] theorem isDiamFree_bigAnd :
    ∀ l : List (Formula P), (bigAnd l).IsDiamFree ↔ ∀ φ ∈ l, φ.IsDiamFree
  | [] => by simp
  | φ :: l => by simp [isDiamFree_bigAnd l]

/-- Decidability of `Formula.IsDiamFree`. -/
instance instDecidablePredIsDiamFree : DecidablePred (IsDiamFree (P := P))
  | .var _ | .bot => isTrue (by simp)
  | .and φ ψ =>
      let _ := instDecidablePredIsDiamFree φ
      let _ := instDecidablePredIsDiamFree ψ
      decidable_of_iff (φ.IsDiamFree ∧ ψ.IsDiamFree) (isDiamFree_and φ ψ).symm
  | .or φ ψ =>
      let _ := instDecidablePredIsDiamFree φ
      let _ := instDecidablePredIsDiamFree ψ
      decidable_of_iff (φ.IsDiamFree ∧ ψ.IsDiamFree) (isDiamFree_or φ ψ).symm
  | .imp φ ψ =>
      let _ := instDecidablePredIsDiamFree φ
      let _ := instDecidablePredIsDiamFree ψ
      decidable_of_iff (φ.IsDiamFree ∧ ψ.IsDiamFree) (isDiamFree_imp φ ψ).symm
  | .box φ =>
      let _ := instDecidablePredIsDiamFree φ
      decidable_of_iff φ.IsDiamFree (isDiamFree_box φ).symm
  | .diam _ => isFalse (by simp)

end ModalityFree

section Subformulas

variable {P : Type u} [DecidableEq P]

/-- Finite set of all subformulas of a formula. -/
def subformulas : Formula P → Finset (Formula P)
  | .var p => {.var p}
  | .bot => {.bot}
  | .and φ ψ => insert (.and φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .or φ ψ => insert (.or φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .imp φ ψ => insert (.imp φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .box φ => insert (.box φ) φ.subformulas
  | .diam φ => insert (.diam φ) φ.subformulas

@[simp, grind =] theorem subformulas_var (p : P) : (Formula.var p).subformulas = {.var p} := by rfl
@[simp, grind =] theorem subformulas_bot : (Formula.bot : Formula P).subformulas = {.bot} := by rfl
@[simp, grind =] theorem subformulas_and (φ ψ : Formula P) :
    (φ.and ψ).subformulas = insert (.and φ ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl
@[simp, grind =] theorem subformulas_or (φ ψ : Formula P) :
    (φ.or ψ).subformulas = insert (.or φ ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl
@[simp, grind =] theorem subformulas_imp (φ ψ : Formula P) :
    (φ.imp ψ).subformulas = insert (.imp φ ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl
@[simp, grind =] theorem subformulas_box (φ : Formula P) :
    φ.box.subformulas = insert φ.box φ.subformulas := by rfl
@[simp, grind =] theorem subformulas_diam (φ : Formula P) :
    φ.diam.subformulas = insert φ.diam φ.subformulas := by rfl

/-- Every formula is a subformula of itself. -/
@[simp] theorem mem_subformulas_self : ∀ φ : Formula P, φ ∈ φ.subformulas
  | .var _ | .bot | .and _ _ | .or _ _ | .imp _ _ | .box _ | .diam _ => by simp

/-- Transitivity of the subformula relation: every subformula of a subformula of `φ` is a
subformula of `φ`. -/
theorem subformulas_subset_of_mem :
    ∀ {φ ψ : Formula P}, ψ ∈ φ.subformulas → ψ.subformulas ⊆ φ.subformulas
  | .var _, _, h => by simp only [subformulas_var, Finset.mem_singleton] at h; subst h; rfl
  | .bot, _, h => by simp only [subformulas_bot, Finset.mem_singleton] at h; subst h; rfl
  | .and _ _, _, h => by
      simp only [subformulas_and, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h | h
      · exact Finset.Subset.rfl
      · exact (subformulas_subset_of_mem h).trans
          (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      · exact (subformulas_subset_of_mem h).trans
          (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | .or _ _, _, h => by
      simp only [subformulas_or, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h | h
      · exact Finset.Subset.rfl
      · exact (subformulas_subset_of_mem h).trans
          (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      · exact (subformulas_subset_of_mem h).trans
          (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | .imp _ _, _, h => by
      simp only [subformulas_imp, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h | h
      · exact Finset.Subset.rfl
      · exact (subformulas_subset_of_mem h).trans
          (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      · exact (subformulas_subset_of_mem h).trans
          (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | .box _, _, h => by
      simp only [subformulas_box, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact Finset.Subset.rfl
      · exact (subformulas_subset_of_mem h).trans (Finset.subset_insert _ _)
  | .diam _, _, h => by
      simp only [subformulas_diam, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact Finset.Subset.rfl
      · exact (subformulas_subset_of_mem h).trans (Finset.subset_insert _ _)

/-- Closure of `subformulas` under the left conjunct of an `and`-subformula. -/
theorem mem_subformulas_and_left {φ ψ χ : Formula P} (h : φ.and ψ ∈ χ.subformulas) :
    φ ∈ χ.subformulas := subformulas_subset_of_mem h (by simp)

/-- Closure of `subformulas` under the right conjunct of an `and`-subformula. -/
theorem mem_subformulas_and_right {φ ψ χ : Formula P} (h : φ.and ψ ∈ χ.subformulas) :
    ψ ∈ χ.subformulas := subformulas_subset_of_mem h (by simp)

/-- Closure of `subformulas` under the left disjunct of an `or`-subformula. -/
theorem mem_subformulas_or_left {φ ψ χ : Formula P} (h : φ.or ψ ∈ χ.subformulas) :
    φ ∈ χ.subformulas := subformulas_subset_of_mem h (by simp)

/-- Closure of `subformulas` under the right disjunct of an `or`-subformula. -/
theorem mem_subformulas_or_right {φ ψ χ : Formula P} (h : φ.or ψ ∈ χ.subformulas) :
    ψ ∈ χ.subformulas := subformulas_subset_of_mem h (by simp)

/-- Closure of `subformulas` under the antecedent of an `imp`-subformula. -/
theorem mem_subformulas_imp_left {φ ψ χ : Formula P} (h : φ.imp ψ ∈ χ.subformulas) :
    φ ∈ χ.subformulas := subformulas_subset_of_mem h (by simp)

/-- Closure of `subformulas` under the consequent of an `imp`-subformula. -/
theorem mem_subformulas_imp_right {φ ψ χ : Formula P} (h : φ.imp ψ ∈ χ.subformulas) :
    ψ ∈ χ.subformulas := subformulas_subset_of_mem h (by simp)

/-- Closure of `subformulas` under the body of a `box`-subformula. -/
theorem mem_subformulas_box {φ χ : Formula P} (h : φ.box ∈ χ.subformulas) :
    φ ∈ χ.subformulas := subformulas_subset_of_mem h (by simp)

/-- Closure of `subformulas` under the body of a `diam`-subformula. -/
theorem mem_subformulas_diam {φ χ : Formula P} (h : φ.diam ∈ χ.subformulas) :
    φ ∈ χ.subformulas := subformulas_subset_of_mem h (by simp)

/-- Any subformula has complexity at most that of the enclosing formula. -/
theorem complexity_le_of_mem_subformulas :
    ∀ {φ ψ : Formula P}, ψ ∈ φ.subformulas → ψ.complexity ≤ φ.complexity
  | .var _, _, h => by simp only [subformulas_var, Finset.mem_singleton] at h; subst h; rfl
  | .bot, _, h => by simp only [subformulas_bot, Finset.mem_singleton] at h; subst h; rfl
  | .and _ _, _, h => by
      simp only [subformulas_and, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h | h
      · exact le_rfl
      · have := complexity_le_of_mem_subformulas h; simp only [complexity_and]; omega
      · have := complexity_le_of_mem_subformulas h; simp only [complexity_and]; omega
  | .or _ _, _, h => by
      simp only [subformulas_or, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h | h
      · exact le_rfl
      · have := complexity_le_of_mem_subformulas h; simp only [complexity_or]; omega
      · have := complexity_le_of_mem_subformulas h; simp only [complexity_or]; omega
  | .imp _ _, _, h => by
      simp only [subformulas_imp, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h | h
      · exact le_rfl
      · have := complexity_le_of_mem_subformulas h; simp only [complexity_imp]; omega
      · have := complexity_le_of_mem_subformulas h; simp only [complexity_imp]; omega
  | .box _, _, h => by
      simp only [subformulas_box, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact le_rfl
      · have := complexity_le_of_mem_subformulas h; simp only [complexity_box]; omega
  | .diam _, _, h => by
      simp only [subformulas_diam, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact le_rfl
      · have := complexity_le_of_mem_subformulas h; simp only [complexity_diam]; omega

end Subformulas

end Formula

/-! ### Modal Axiom Schemas -/

section Axioms

variable {P : Type u} {Q : Type v}

/-- Axiom $\mathsf{mnc}$: $(\Box \varphi \land \Diamond \neg \varphi) \to \bot$. -/
def axMnc (φ : Formula P) : Formula P := (φ.box.and φ.neg.diam).imp .bot
/-- Definitional expansion of `axMnc`. -/
theorem axMnc_def (φ : Formula P) : axMnc φ = (φ.box.and φ.neg.diam).imp .bot := by rfl

/-- Axiom $\mathsf{I}_\Diamond$: $(\Box \top \to \Diamond \varphi) \to \Diamond \varphi$. -/
def axIDiam (φ : Formula P) : Formula P := (Formula.top.box.imp φ.diam).imp φ.diam
/-- Definitional expansion of `axIDiam`. -/
theorem axIDiam_def (φ : Formula P) :
    axIDiam φ = (Formula.top.box.imp φ.diam).imp φ.diam := by rfl

/-- Axiom $\mathsf{N}$: $\Box \top$. -/
def axN : Formula P := Formula.top.box
/-- Definitional expansion of `axN`. -/
theorem axN_def : (axN : Formula P) = Formula.top.box := by rfl

/-- Axiom $\mathsf{P}$: $\Diamond \top$. -/
def axP : Formula P := Formula.top.diam
/-- Definitional expansion of `axP`. -/
theorem axP_def : (axP : Formula P) = Formula.top.diam := by rfl

/-- Axiom $\mathsf{D}$: $\Box \varphi \to \Diamond \varphi$. -/
def axD (φ : Formula P) : Formula P := φ.box.imp φ.diam
/-- Definitional expansion of `axD`. -/
theorem axD_def (φ : Formula P) : axD φ = φ.box.imp φ.diam := by rfl

/-- Axiom $\mathsf{T}_\Box$: $\Box \varphi \to \varphi$. -/
def axTBox (φ : Formula P) : Formula P := φ.box.imp φ
/-- Definitional expansion of `axTBox`. -/
theorem axTBox_def (φ : Formula P) : axTBox φ = φ.box.imp φ := by rfl

/-- Axiom $\mathsf{T}_\Diamond$: $\varphi \to \Diamond \varphi$. -/
def axTDiam (φ : Formula P) : Formula P := φ.imp φ.diam
/-- Definitional expansion of `axTDiam`. -/
theorem axTDiam_def (φ : Formula P) : axTDiam φ = φ.imp φ.diam := by rfl

/-- Axiom $\mathsf{T}$: $(\Box \varphi \to \varphi) \land (\varphi \to \Diamond \varphi)$. -/
def axT (φ : Formula P) : Formula P := (axTBox φ).and (axTDiam φ)
/-- Definitional expansion of `axT`. -/
theorem axT_def (φ : Formula P) : axT φ = (axTBox φ).and (axTDiam φ) := by rfl

/-- Axiom $\mathsf{K}_\Box$: $\Box(\varphi \to \psi) \to (\Box \varphi \to \Box \psi)$. -/
def axKBox (φ ψ : Formula P) : Formula P := (φ.imp ψ).box.imp (φ.box.imp ψ.box)
/-- Definitional expansion of `axKBox`. -/
theorem axKBox_def (φ ψ : Formula P) :
    axKBox φ ψ = (φ.imp ψ).box.imp (φ.box.imp ψ.box) := by rfl

/-- Axiom $\mathsf{K}_\Diamond$: $\Box(\varphi \to \psi) \to (\Diamond \varphi \to \Diamond \psi)$.
-/
def axKDiam (φ ψ : Formula P) : Formula P := (φ.imp ψ).box.imp (φ.diam.imp ψ.diam)
/-- Definitional expansion of `axKDiam`. -/
theorem axKDiam_def (φ ψ : Formula P) :
    axKDiam φ ψ = (φ.imp ψ).box.imp (φ.diam.imp ψ.diam) := by rfl

/-- Axiom $\mathsf{K}$: $\mathsf{K}_\Box \land \mathsf{K}_\Diamond$. -/
def axK (φ ψ : Formula P) : Formula P := (axKBox φ ψ).and (axKDiam φ ψ)
/-- Definitional expansion of `axK`. -/
theorem axK_def (φ ψ : Formula P) : axK φ ψ = (axKBox φ ψ).and (axKDiam φ ψ) := by rfl

/-- Axiom $\mathsf{C}_\Box$: $(\Box \varphi \land \Box \psi) \to \Box(\varphi \land \psi)$. -/
def axCBox (φ ψ : Formula P) : Formula P := (φ.box.and ψ.box).imp (φ.and ψ).box
/-- Definitional expansion of `axCBox`. -/
theorem axCBox_def (φ ψ : Formula P) :
    axCBox φ ψ = (φ.box.and ψ.box).imp (φ.and ψ).box := by rfl

/-- Axiom $\mathsf{W}$: $(\Box \varphi \land \Diamond \psi) \to \Diamond(\varphi \land \psi)$. -/
def axW (φ ψ : Formula P) : Formula P := (φ.box.and ψ.diam).imp (φ.and ψ).diam
/-- Definitional expansion of `axW`. -/
theorem axW_def (φ ψ : Formula P) :
    axW φ ψ = (φ.box.and ψ.diam).imp (φ.and ψ).diam := by rfl

/-- Axiom $\mathsf{P}_\Box$: $\Box \bot \to \bot$. -/
def axPBox : Formula P := (Formula.bot : Formula P).box.imp .bot
/-- Definitional expansion of `axPBox`. -/
theorem axPBox_def : (axPBox : Formula P) = (Formula.bot : Formula P).box.imp .bot := by rfl

@[simp, grind =] theorem subst_axMnc (σ : P → Formula Q) (φ : Formula P) :
    (axMnc φ).subst σ = axMnc (φ.subst σ) := by simp [axMnc_def]
@[simp, grind =] theorem subst_axIDiam (σ : P → Formula Q) (φ : Formula P) :
    (axIDiam φ).subst σ = axIDiam (φ.subst σ) := by simp [axIDiam_def]
@[simp, grind =] theorem subst_axN (σ : P → Formula Q) :
    (axN : Formula P).subst σ = axN := by simp [axN_def]
@[simp, grind =] theorem subst_axP (σ : P → Formula Q) :
    (axP : Formula P).subst σ = axP := by simp [axP_def]
@[simp, grind =] theorem subst_axD (σ : P → Formula Q) (φ : Formula P) :
    (axD φ).subst σ = axD (φ.subst σ) := by simp [axD_def]
@[simp, grind =] theorem subst_axTBox (σ : P → Formula Q) (φ : Formula P) :
    (axTBox φ).subst σ = axTBox (φ.subst σ) := by simp [axTBox_def]
@[simp, grind =] theorem subst_axTDiam (σ : P → Formula Q) (φ : Formula P) :
    (axTDiam φ).subst σ = axTDiam (φ.subst σ) := by simp [axTDiam_def]
@[simp, grind =] theorem subst_axT (σ : P → Formula Q) (φ : Formula P) :
    (axT φ).subst σ = axT (φ.subst σ) := by simp [axT_def]
@[simp, grind =] theorem subst_axKBox (σ : P → Formula Q) (φ ψ : Formula P) :
    (axKBox φ ψ).subst σ = axKBox (φ.subst σ) (ψ.subst σ) := by simp [axKBox_def]
@[simp, grind =] theorem subst_axKDiam (σ : P → Formula Q) (φ ψ : Formula P) :
    (axKDiam φ ψ).subst σ = axKDiam (φ.subst σ) (ψ.subst σ) := by simp [axKDiam_def]
@[simp, grind =] theorem subst_axK (σ : P → Formula Q) (φ ψ : Formula P) :
    (axK φ ψ).subst σ = axK (φ.subst σ) (ψ.subst σ) := by simp [axK_def]
@[simp, grind =] theorem subst_axCBox (σ : P → Formula Q) (φ ψ : Formula P) :
    (axCBox φ ψ).subst σ = axCBox (φ.subst σ) (ψ.subst σ) := by simp [axCBox_def]
@[simp, grind =] theorem subst_axW (σ : P → Formula Q) (φ ψ : Formula P) :
    (axW φ ψ).subst σ = axW (φ.subst σ) (ψ.subst σ) := by simp [axW_def]
@[simp, grind =] theorem subst_axPBox (σ : P → Formula Q) :
    (axPBox : Formula P).subst σ = axPBox := by simp [axPBox_def]

/-- Labels for the five standard extension axioms $\mathsf{N}, \mathsf{P}, \mathsf{D},
\mathsf{T}, \mathsf{K}$. -/
inductive ExtAxiom : Type where
  /-- Necessitation axiom $\mathsf{N} : \Box \top$. -/ | N
  /-- Possibility-of-verum axiom $\mathsf{P} : \Diamond \top$. -/ | P
  /-- Seriality axiom $\mathsf{D} : \Box \varphi \to \Diamond \varphi$. -/ | D
  /-- Reflexivity axiom $\mathsf{T}$. -/ | T
  /-- Normality axiom $\mathsf{K}$. -/ | K
  deriving DecidableEq

/-- The set of all schematic formula instances of a single extension axiom `a : ExtAxiom`. -/
def extAxiomInstances : ExtAxiom → Set (Formula P)
  | .N => {axN} | .P => {axP}
  | .D => {χ | ∃ φ, χ = axD φ} | .T => {χ | ∃ φ, χ = axT φ} | .K => {χ | ∃ φ ψ, χ = axK φ ψ}

@[simp, grind =] theorem extAxiomInstances_N :
    (extAxiomInstances .N : Set (Formula P)) = {axN} := by rfl
@[simp, grind =] theorem extAxiomInstances_P :
    (extAxiomInstances .P : Set (Formula P)) = {axP} := by rfl
@[simp, grind =] theorem extAxiomInstances_D :
    (extAxiomInstances .D : Set (Formula P)) = {χ | ∃ φ, χ = axD φ} := by rfl
@[simp, grind =] theorem extAxiomInstances_T :
    (extAxiomInstances .T : Set (Formula P)) = {χ | ∃ φ, χ = axT φ} := by rfl
@[simp, grind =] theorem extAxiomInstances_K :
    (extAxiomInstances .K : Set (Formula P)) = {χ | ∃ φ ψ, χ = axK φ ψ} := by rfl

/-- The set of all schematic instances of extension axioms belonging to `Ax : Set ExtAxiom`. -/
def extAxiomSet (Ax : Set ExtAxiom) : Set (Formula P) := ⋃ a ∈ Ax, extAxiomInstances a
/-- Definitional expansion of `extAxiomSet`. -/
theorem extAxiomSet_def (Ax : Set ExtAxiom) :
    (extAxiomSet Ax : Set (Formula P)) = ⋃ a ∈ Ax, extAxiomInstances a := by rfl

/-- Membership in `extAxiomSet Ax` holds iff some `a ∈ Ax` contains the formula instance. -/
theorem mem_extAxiomSet_iff {Ax : Set ExtAxiom} {χ : Formula P} :
    χ ∈ extAxiomSet Ax ↔ ∃ a ∈ Ax, χ ∈ extAxiomInstances a := by simp [extAxiomSet_def]
@[simp] theorem extAxiomSet_empty : (extAxiomSet (∅ : Set ExtAxiom) : Set (Formula P)) = ∅ := by
  ext χ; simp [mem_extAxiomSet_iff]

/-- `extAxiomSet` is monotone in the set of extension axioms. -/
theorem extAxiomSet_mono {Ax₁ Ax₂ : Set ExtAxiom} (h : Ax₁ ⊆ Ax₂) :
    (extAxiomSet Ax₁ : Set (Formula P)) ⊆ extAxiomSet Ax₂ := by
  intro χ hχ; rcases mem_extAxiomSet_iff.mp hχ with ⟨a, ha, hm⟩
  exact mem_extAxiomSet_iff.mpr ⟨a, h ha, hm⟩

private theorem axT_ne_axK (φ α β : Formula P) : axT φ ≠ axK α β := by
  intro h
  simp only [axT_def, axTBox_def, axTDiam_def, axK_def, axKBox_def, axKDiam_def,
    Formula.and.injEq, Formula.imp.injEq, Formula.box.injEq] at h
  have h1 : α = α.box := (Formula.imp.inj (h.1.1.symm.trans h.1.2)).1
  have hc := congrArg Formula.complexity h1
  simp only [Formula.complexity_box] at hc; omega

@[simp] theorem axN_mem_extAxiomSet_iff {Ax : Set ExtAxiom} :
    (axN : Formula P) ∈ extAxiomSet Ax ↔ .N ∈ Ax := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_extAxiomSet_iff.mpr ⟨.N, h, rfl⟩⟩
  rcases mem_extAxiomSet_iff.mp h with ⟨a, ha, hm⟩
  cases a with
  | N => exact ha
  | P => simp [axN_def, axP_def, Formula.top_def, Formula.neg_def] at hm
  | D | T =>
      rcases hm with ⟨φ, hφ⟩
      simp [axN_def, axD_def, axT_def, axTBox_def, axTDiam_def] at hφ
  | K =>
      rcases hm with ⟨φ, ψ, hφ⟩
      simp [axN_def, axK_def, axKBox_def, axKDiam_def] at hφ

@[simp] theorem axP_mem_extAxiomSet_iff {Ax : Set ExtAxiom} :
    (axP : Formula P) ∈ extAxiomSet Ax ↔ .P ∈ Ax := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_extAxiomSet_iff.mpr ⟨.P, h, rfl⟩⟩
  rcases mem_extAxiomSet_iff.mp h with ⟨a, ha, hm⟩
  cases a with
  | P => exact ha
  | N => simp [axN_def, axP_def, Formula.top_def, Formula.neg_def] at hm
  | D | T =>
      rcases hm with ⟨φ, hφ⟩
      simp [axP_def, axD_def, axT_def, axTBox_def, axTDiam_def] at hφ
  | K =>
      rcases hm with ⟨φ, ψ, hφ⟩
      simp [axP_def, axK_def, axKBox_def, axKDiam_def] at hφ

@[simp] theorem axD_mem_extAxiomSet_iff {Ax : Set ExtAxiom} (φ : Formula P) :
    axD φ ∈ extAxiomSet Ax ↔ .D ∈ Ax := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_extAxiomSet_iff.mpr ⟨.D, h, ⟨φ, rfl⟩⟩⟩
  rcases mem_extAxiomSet_iff.mp h with ⟨a, ha, hm⟩
  cases a with
  | D => exact ha
  | N | P => simp [axN_def, axP_def, axD_def] at hm
  | T => rcases hm with ⟨ψ, hψ⟩; simp [axD_def, axT_def] at hψ
  | K => rcases hm with ⟨ψ, χ, hψ⟩; simp [axD_def, axK_def] at hψ

@[simp] theorem axT_mem_extAxiomSet_iff {Ax : Set ExtAxiom} (φ : Formula P) :
    axT φ ∈ extAxiomSet Ax ↔ .T ∈ Ax := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_extAxiomSet_iff.mpr ⟨.T, h, ⟨φ, rfl⟩⟩⟩
  rcases mem_extAxiomSet_iff.mp h with ⟨a, ha, hm⟩
  cases a with
  | T => exact ha
  | N | P => simp [axN_def, axP_def, axT_def] at hm
  | D => rcases hm with ⟨ψ, hψ⟩; simp [axT_def, axD_def] at hψ
  | K => rcases hm with ⟨α, β, hαβ⟩; exact False.elim (axT_ne_axK φ α β hαβ)

@[simp] theorem axK_mem_extAxiomSet_iff {Ax : Set ExtAxiom} (φ ψ : Formula P) :
    axK φ ψ ∈ extAxiomSet Ax ↔ .K ∈ Ax := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_extAxiomSet_iff.mpr ⟨.K, h, ⟨φ, ψ, rfl⟩⟩⟩
  rcases mem_extAxiomSet_iff.mp h with ⟨a, ha, hm⟩
  cases a with
  | K => exact ha
  | N | P => simp [axN_def, axP_def, axK_def] at hm
  | D => rcases hm with ⟨χ, hχ⟩; simp [axK_def, axD_def] at hχ
  | T => rcases hm with ⟨χ, hχ⟩; exact False.elim (axT_ne_axK χ φ ψ hχ.symm)

end Axioms

end Papers.arxiv_2606_31870

end
