module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo E. Coniglio, Rafael Ongaratto, "A
   taxonomy for controlling (in)consistency", arXiv:2604.18766,
   https://arxiv.org/abs/2604.18766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Zorn

/-!
# Propositional LFI Syntax and Hilbert Calculi for the $L_n^k$ Hierarchy

This module defines the propositional language $\mathcal{L}_\Sigma$ over signature
$\Sigma = \{\neg, \circ, \land, \lor, \to\}$, general Tarskian and finitary consequence relations,
maximal non-trivial sets (Lindenbaum's lemma), and the Hilbert calculi for $\mathrm{CPL}^+$,
$\mathrm{mbC}$, $\mathrm{mbCciw}$, $\mathrm{mbCci}$, $\mathrm{Cbr}$, $\mathrm{CPL}$, and the
two-dimensional hierarchy $L_n^k$ from Coniglio and Ongaratto (`arXiv:2604.18766`).

## Main definitions

* `Formula`: inductive type of propositional formulas over the LFI signature $\Sigma$.
* `Formula.iff`, `Formula.strongNeg`, `Formula.incons`, `Formula.circIter`: derived connectives
  $\leftrightarrow$, $\sim$, $\bullet$, and iterated consistency $\circ^n$.
* `IsTarskian`, `IsFinitary`, `IsMaximalNonTrivial`: abstract Tarskian logic notions
  (Definition `\label{maximal non trivial}`).
* `HilbertDeriv`: Hilbert-style derivability with Modus Ponens from an axiom set and premises.
* `mbCAx`, `mbCciwAx`, `mbCciAx`, `LnkAx`, `CbrAx`, `L10Ax`, `L11Ax`, `L12Ax`, `L00Ax`, `L01Ax`,
  `L20Ax`, `L21Ax`, `CPLAx`: axiom sets for the systems introduced in the paper.

## Main results

* `exists_maximalNonTrivial`: Lindenbaum's lemma for Tarskian finitary logics.
* `deduction_theorem`: deduction metatheorem for every axiomatic extension of $\mathrm{CPL}^+$.
* `mbCci_circIter`: for $k \ge 2$, $\vdash_{\mathrm{mbCci}} \circ^k \alpha$
  (Theorem `\label{bolinha dupla teorema}`).
* `mbCciw_circ_iff_strongNeg_contradiction`: $\vdash_{\mathrm{mbCciw}} \circ\alpha \leftrightarrow
  {\sim}(\alpha \land \neg\alpha)$.
* `maximalNonTrivial_mem_and_iff`, `maximalNonTrivial_mem_or_iff`,
  `maximalNonTrivial_mem_imp_iff`, `maximalNonTrivial_mem_neg_of_not_mem`,
  `maximalNonTrivial_mem_circ_iff`: truth-functional behavior of maximal non-trivial sets.
-/

public section

namespace Papers.arxiv_2604_18766

universe u v

/-- Propositional formulas over the LFI signature $\Sigma = \{\neg, \circ, \land, \lor, \to\}$
with propositional atoms in `Atom`. -/
inductive Formula (Atom : Type u) : Type u
  /-- Propositional variable / atom. -/
  | atom : Atom → Formula Atom
  /-- Paraconsistent negation $\neg\alpha$. -/
  | neg : Formula Atom → Formula Atom
  /-- Consistency operator $\circ\alpha$. -/
  | circ : Formula Atom → Formula Atom
  /-- Conjunction $\alpha \land \beta$. -/
  | and : Formula Atom → Formula Atom → Formula Atom
  /-- Disjunction $\alpha \lor \beta$. -/
  | or : Formula Atom → Formula Atom → Formula Atom
  /-- Implication $\alpha \to \beta$. -/
  | imp : Formula Atom → Formula Atom → Formula Atom
  deriving DecidableEq

namespace Formula

variable {Atom : Type u} {Atom' : Type v}

/-- Biconditional $\alpha \leftrightarrow \beta := (\alpha \to \beta) \land (\beta \to \alpha)$. -/
@[expose]
def iff (α β : Formula Atom) : Formula Atom :=
  .and (.imp α β) (.imp β α)

/-- Equation lemma expanding `Formula.iff`. -/
theorem iff_eq (α β : Formula Atom) : iff α β = .and (.imp α β) (.imp β α) := rfl

/-- Strong (classical) negation ${\sim}\alpha := \neg\alpha \land \circ\alpha$. -/
@[expose]
def strongNeg (α : Formula Atom) : Formula Atom :=
  .and (.neg α) (.circ α)

/-- Equation lemma expanding `Formula.strongNeg`. -/
theorem strongNeg_eq (α : Formula Atom) : strongNeg α = .and (.neg α) (.circ α) := rfl

/-- Inconsistency operator $\bullet\alpha := \neg\circ\alpha$. -/
@[expose]
def incons (α : Formula Atom) : Formula Atom :=
  .neg (.circ α)

/-- Iterated consistency operator $\circ^n \alpha$. -/
@[expose]
def circIter : ℕ → Formula Atom → Formula Atom
  | 0, α => α
  | n + 1, α => .circ (circIter n α)

@[simp]
theorem circIter_zero (α : Formula Atom) : circIter 0 α = α := rfl

@[simp]
theorem circIter_succ (n : ℕ) (α : Formula Atom) :
    circIter (n + 1) α = .circ (circIter n α) := rfl

/-- Iterating $\circ$ satisfies $\circ^{m+n} \alpha = \circ^m (\circ^n \alpha)$. -/
theorem circIter_add (m n : ℕ) (α : Formula Atom) :
    circIter (m + n) α = circIter m (circIter n α) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, circIter_succ, circIter_succ, ih]

/-- Iterating $\circ$ commutes with a single $\circ$ application. -/
theorem circIter_succ_right (n : ℕ) (α : Formula Atom) :
    circIter (n + 1) α = circIter n (.circ α) := by
  simpa using circIter_add n 1 α

/-- Simultaneous substitution of formulas for propositional atoms. -/
@[expose]
def subst (σ : Atom → Formula Atom') : Formula Atom → Formula Atom'
  | .atom p => σ p
  | .neg α => .neg (subst σ α)
  | .circ α => .circ (subst σ α)
  | .and α β => .and (subst σ α) (subst σ β)
  | .or α β => .or (subst σ α) (subst σ β)
  | .imp α β => .imp (subst σ α) (subst σ β)

@[simp]
theorem subst_atom (σ : Atom → Formula Atom') (p : Atom) :
    subst σ (.atom p) = σ p := rfl

@[simp]
theorem subst_neg (σ : Atom → Formula Atom') (α : Formula Atom) :
    subst σ (.neg α) = .neg (subst σ α) := rfl

@[simp]
theorem subst_circ (σ : Atom → Formula Atom') (α : Formula Atom) :
    subst σ (.circ α) = .circ (subst σ α) := rfl

@[simp]
theorem subst_and (σ : Atom → Formula Atom') (α β : Formula Atom) :
    subst σ (.and α β) = .and (subst σ α) (subst σ β) := rfl

@[simp]
theorem subst_or (σ : Atom → Formula Atom') (α β : Formula Atom) :
    subst σ (.or α β) = .or (subst σ α) (subst σ β) := rfl

@[simp]
theorem subst_imp (σ : Atom → Formula Atom') (α β : Formula Atom) :
    subst σ (.imp α β) = .imp (subst σ α) (subst σ β) := rfl

/-- Substitution commutes with iterated consistency $\circ^n$. -/
theorem subst_circIter (σ : Atom → Formula Atom') (n : ℕ) (α : Formula Atom) :
    subst σ (circIter n α) = circIter n (subst σ α) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Set of propositional variables occurring in a formula. -/
@[expose]
def vars : Formula Atom → Set Atom
  | .atom p => {p}
  | .neg α => vars α
  | .circ α => vars α
  | .and α β => vars α ∪ vars β
  | .or α β => vars α ∪ vars β
  | .imp α β => vars α ∪ vars β

@[simp]
theorem vars_atom (p : Atom) : vars (.atom p) = {p} := rfl

@[simp]
theorem vars_neg (α : Formula Atom) : vars (.neg α) = vars α := rfl

@[simp]
theorem vars_circ (α : Formula Atom) : vars (.circ α) = vars α := rfl

@[simp]
theorem vars_and (α β : Formula Atom) : vars (.and α β) = vars α ∪ vars β := rfl

@[simp]
theorem vars_or (α β : Formula Atom) : vars (.or α β) = vars α ∪ vars β := rfl

@[simp]
theorem vars_imp (α β : Formula Atom) : vars (.imp α β) = vars α ∪ vars β := rfl

/-- Every formula in $\mathcal{L}_\Sigma$ contains at least one propositional variable. -/
theorem vars_nonempty (α : Formula Atom) : (vars α).Nonempty := by
  induction α with
  | atom p => exact ⟨p, rfl⟩
  | neg _ ih => exact ih
  | circ _ ih => exact ih
  | and _ _ ih₁ _ => exact ih₁.mono Set.subset_union_left
  | or _ _ ih₁ _ => exact ih₁.mono Set.subset_union_left
  | imp _ _ ih₁ _ => exact ih₁.mono Set.subset_union_left

/-- Set of propositional variables occurring in a set of formulas $\mathrm{Var}(\Gamma)$. -/
@[expose]
def varsOf (Γ : Set (Formula Atom)) : Set Atom :=
  ⋃ α ∈ Γ, vars α

/-- Membership in `varsOf Γ`. -/
theorem mem_varsOf_iff {Γ : Set (Formula Atom)} {p : Atom} :
    p ∈ varsOf Γ ↔ ∃ α ∈ Γ, p ∈ vars α := by
  simp [varsOf]

end Formula

/-! ### Tarskian Logics and Maximal Non-Trivial Sets -/

section Tarskian

variable {Atom : Type u}

/-- A consequence relation is Tarskian if it satisfies reflexivity, monotonicity, and cut
(transitivity). -/
structure IsTarskian (entails : Set (Formula Atom) → Formula Atom → Prop) : Prop where
  /-- Reflexivity: every premise is entailed by the premise set. -/
  refl : ∀ {Γ α}, α ∈ Γ → entails Γ α
  /-- Monotonicity: enlarging the premise set preserves entailment. -/
  mono : ∀ {Γ Δ α}, Γ ⊆ Δ → entails Γ α → entails Δ α
  /-- Cut (transitivity): if every formula in `Δ` is entailed by `Γ` and `Δ` entails `α`,
  then `Γ` entails `α`. -/
  cut : ∀ {Γ Δ α}, (∀ δ ∈ Δ, entails Γ δ) → entails Δ α → entails Γ α

/-- A consequence relation is finitary (compact) if every entailment relies on a finite subset of
the premises. -/
def IsFinitary (entails : Set (Formula Atom) → Formula Atom → Prop) : Prop :=
  ∀ {Γ α}, entails Γ α → ∃ Γ₀ : Set (Formula Atom), Γ₀.Finite ∧ Γ₀ ⊆ Γ ∧ entails Γ₀ α

/-- Definition `\label{maximal non trivial}`: a set $\Gamma$ is maximal non-trivial with respect
to $\alpha$ if $\Gamma \nvdash \alpha$ and $\Gamma, \beta \vdash \alpha$ for every
$\beta \notin \Gamma$. -/
@[expose]
def IsMaximalNonTrivial (entails : Set (Formula Atom) → Formula Atom → Prop)
    (Γ : Set (Formula Atom)) (α : Formula Atom) : Prop :=
  ¬ entails Γ α ∧ ∀ β, β ∉ Γ → entails (insert β Γ) α

/-- A maximal non-trivial set is deductively closed in any Tarskian logic. -/
theorem IsMaximalNonTrivial.mem_iff_entails
    {entails : Set (Formula Atom) → Formula Atom → Prop}
    (hT : IsTarskian entails) {Δ : Set (Formula Atom)} {α β : Formula Atom}
    (hM : IsMaximalNonTrivial entails Δ α) :
    β ∈ Δ ↔ entails Δ β := by
  constructor
  · exact hT.refl
  · intro hβ
    by_contra hnot
    have hα := hM.2 β hnot
    have hcut : entails Δ α := hT.cut (by
      intro δ hδ
      rcases Set.mem_insert_iff.mp hδ with rfl | hδ'
      · exact hβ
      · exact hT.refl hδ') hα
    exact hM.1 hcut

/-- Helper: a finite subset of the union of a nonempty chain of sets lies in some member of the
chain. -/
private theorem finite_subset_sUnion_chain {ι : Type u} {c : Set (Set ι)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) {F : Set ι} (hF : F.Finite)
    (hsub : F ⊆ ⋃₀ c) : ∃ s ∈ c, F ⊆ s := by
  revert hsub
  refine Set.Finite.induction_on F hF ?_ ?_
  · intro _
    rcases hne with ⟨s, hs⟩
    exact ⟨s, hs, Set.empty_subset _⟩
  · intro a s _ _ ih hsub'
    have ha : a ∈ ⋃₀ c := hsub' (Set.mem_insert a s)
    rcases Set.mem_sUnion.mp ha with ⟨t₁, ht₁, hat₁⟩
    rcases ih (fun x hx => hsub' (Set.mem_insert_of_mem a hx)) with ⟨t₂, ht₂, hst₂⟩
    rcases hc.total ht₁ ht₂ with h12 | h21
    · exact ⟨t₂, ht₂, Set.insert_subset (h12 hat₁) hst₂⟩
    · exact ⟨t₁, ht₁, Set.insert_subset hat₁ (hst₂.trans h21)⟩

/-- Lindenbaum's lemma (Theorem 2.2.6 of Carnielli & Coniglio 2016): in any Tarskian finitary
logic, if $\Gamma \nvdash \alpha$ then $\Gamma$ extends to a set $\Delta$ that is maximal
non-trivial with respect to $\alpha$. -/
theorem exists_maximalNonTrivial
    {entails : Set (Formula Atom) → Formula Atom → Prop}
    (hT : IsTarskian entails) (hF : IsFinitary entails)
    {Γ : Set (Formula Atom)} {α : Formula Atom} (hnd : ¬ entails Γ α) :
    ∃ Δ : Set (Formula Atom), Γ ⊆ Δ ∧ IsMaximalNonTrivial entails Δ α := by
  let S : Set (Set (Formula Atom)) := {Δ | Γ ⊆ Δ ∧ ¬ entails Δ α}
  have hΓ : Γ ∈ S := ⟨Set.Subset.rfl, hnd⟩
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨s, hs⟩
      exact (hcS hs).1.trans (Set.subset_sUnion_of_mem hs)
    · intro hU
      rcases hF hU with ⟨F, hFfin, hFsub, hFent⟩
      rcases finite_subset_sUnion_chain hch hne hFfin hFsub with ⟨s, hsc, hFs⟩
      exact (hcS hsc).2 (hT.mono hFs hFent)
  rcases zorn_subset_nonempty S hchain Γ hΓ with ⟨Δ, hΓΔ, hmax⟩
  refine ⟨Δ, hΓΔ, hmax.prop.2, ?_⟩
  intro β hβ
  by_contra hnot
  have hinsS : insert β Δ ∈ S :=
    ⟨hΓΔ.trans (Set.subset_insert β Δ), hnot⟩
  have hsub : insert β Δ ⊆ Δ := hmax.le_of_ge hinsS (Set.subset_insert β Δ)
  exact hβ (hsub (Set.mem_insert β Δ))

end Tarskian

/-! ### Hilbert-Style Derivability -/

section Hilbert

variable {Atom : Type u}

/-- Hilbert-style derivability $\Gamma \vdash_{\mathrm{Ax}} \alpha$ with Modus Ponens as the sole
inference rule. -/
inductive HilbertDeriv (Ax : Set (Formula Atom)) (Γ : Set (Formula Atom)) :
    Formula Atom → Prop
  /-- Assumption from the premise set $\Gamma$. -/
  | prem {α : Formula Atom} : α ∈ Γ → HilbertDeriv Ax Γ α
  /-- Instance of an axiom in `Ax`. -/
  | ax {α : Formula Atom} : α ∈ Ax → HilbertDeriv Ax Γ α
  /-- Modus Ponens: from $\alpha \to \beta$ and $\alpha$, derive $\beta$. -/
  | mp {α β : Formula Atom} :
      HilbertDeriv Ax Γ (.imp α β) → HilbertDeriv Ax Γ α → HilbertDeriv Ax Γ β

/-- Monotonicity of Hilbert derivability in the premise set. -/
theorem HilbertDeriv.mono {Ax Γ Δ : Set (Formula Atom)} {α : Formula Atom}
    (hsub : Γ ⊆ Δ) (h : HilbertDeriv Ax Γ α) : HilbertDeriv Ax Δ α := by
  induction h with
  | prem hmem => exact .prem (hsub hmem)
  | ax hax => exact .ax hax
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Monotonicity of Hilbert derivability in the axiom set. -/
theorem HilbertDeriv.mono_ax {Ax₁ Ax₂ Γ : Set (Formula Atom)} {α : Formula Atom}
    (hsub : Ax₁ ⊆ Ax₂) (h : HilbertDeriv Ax₁ Γ α) : HilbertDeriv Ax₂ Γ α := by
  induction h with
  | prem hmem => exact .prem hmem
  | ax hax => exact .ax (hsub hax)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Cut (transitivity) for Hilbert derivability. -/
theorem HilbertDeriv.cut {Ax Γ Δ : Set (Formula Atom)} {α : Formula Atom}
    (hΔ : ∀ δ ∈ Δ, HilbertDeriv Ax Γ δ) (h : HilbertDeriv Ax Δ α) : HilbertDeriv Ax Γ α := by
  induction h with
  | prem hmem => exact hΔ _ hmem
  | ax hax => exact .ax hax
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Every Hilbert calculus defines a Tarskian consequence relation. -/
theorem hilbertDeriv_isTarskian (Ax : Set (Formula Atom)) :
    IsTarskian (HilbertDeriv Ax) where
  refl := HilbertDeriv.prem
  mono := HilbertDeriv.mono
  cut := HilbertDeriv.cut

/-- Every Hilbert calculus with Modus Ponens is finitary. -/
theorem hilbertDeriv_isFinitary (Ax : Set (Formula Atom)) :
    IsFinitary (HilbertDeriv Ax) := by
  intro Γ α h
  induction h with
  | @prem φ hφ =>
    exact ⟨{φ}, Set.finite_singleton φ, Set.singleton_subset_iff.mpr hφ,
      .prem (Set.mem_singleton φ)⟩
  | ax hax =>
    exact ⟨∅, Set.finite_empty, Set.empty_subset _, .ax hax⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, hfin₁, hsub₁, hd₁⟩
    rcases ih₂ with ⟨Γ₂, hfin₂, hsub₂, hd₂⟩
    refine ⟨Γ₁ ∪ Γ₂, hfin₁.union hfin₂, Set.union_subset hsub₁ hsub₂, ?_⟩
    exact .mp (hd₁.mono Set.subset_union_left) (hd₂.mono Set.subset_union_right)

/-- Adding an axiom set `S` to a Hilbert calculus is equivalent to adding `S` as premises. -/
theorem hilbertDeriv_union_ax_iff (Ax S Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv (Ax ∪ S) Γ α ↔ HilbertDeriv Ax (Γ ∪ S) α := by
  constructor
  · intro h
    induction h with
    | prem hmem => exact .prem (Or.inl hmem)
    | ax hax =>
      rcases hax with hax | hS
      · exact .ax hax
      · exact .prem (Or.inr hS)
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  · intro h
    induction h with
    | prem hmem =>
      rcases hmem with hΓ | hS
      · exact .prem hΓ
      · exact .ax (Or.inr hS)
    | ax hax => exact .ax (Or.inl hax)
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- If every axiom of `Ax₁` is derivable in `Ax₂`, then `Ax₁`-derivability implies
`Ax₂`-derivability. -/
theorem HilbertDeriv.of_ax_derivable {Ax₁ Ax₂ Γ : Set (Formula Atom)} {α : Formula Atom}
    (hax : ∀ φ ∈ Ax₁, HilbertDeriv Ax₂ ∅ φ) (h : HilbertDeriv Ax₁ Γ α) :
    HilbertDeriv Ax₂ Γ α := by
  induction h with
  | prem hmem => exact .prem hmem
  | ax hφ => exact (hax _ hφ).mono (Set.empty_subset _)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Two axiom sets that mutually derive each other's axioms have the exact same consequence
relation. -/
theorem hilbertDeriv_iff_of_mutually_derivable {Ax₁ Ax₂ : Set (Formula Atom)}
    (h12 : ∀ φ ∈ Ax₁, HilbertDeriv Ax₂ ∅ φ)
    (h21 : ∀ φ ∈ Ax₂, HilbertDeriv Ax₁ ∅ φ)
    (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv Ax₁ Γ α ↔ HilbertDeriv Ax₂ Γ α :=
  ⟨HilbertDeriv.of_ax_derivable h12, HilbertDeriv.of_ax_derivable h21⟩

end Hilbert

/-! ### Axiom Sets for $\mathrm{CPL}^+$, $\mathrm{mbC}$, $\mathrm{mbCciw}$, $\mathrm{mbCci}$,
and $L_n^k$ -/

section Axioms

variable {Atom : Type u}

/-- Standard Hilbert axiom schemas of Classical Positive Logic ($\mathrm{CPL}^+$)
(Carnielli & Coniglio 2016, Chapter 2). -/
inductive CPLPlusAxiom : Formula Atom → Prop
  /-- (Ax1) $\alpha \to (\beta \to \alpha)$. -/
  | k (α β : Formula Atom) : CPLPlusAxiom (.imp α (.imp β α))
  /-- (Ax2) $(\alpha \to (\beta \to \gamma)) \to ((\alpha \to \beta) \to (\alpha \to \gamma))$. -/
  | s (α β γ : Formula Atom) :
      CPLPlusAxiom (.imp (.imp α (.imp β γ)) (.imp (.imp α β) (.imp α γ)))
  /-- (Ax3) $\alpha \to (\beta \to (\alpha \land \beta))$. -/
  | andIntro (α β : Formula Atom) : CPLPlusAxiom (.imp α (.imp β (.and α β)))
  /-- (Ax4) $(\alpha \land \beta) \to \alpha$. -/
  | andLeft (α β : Formula Atom) : CPLPlusAxiom (.imp (.and α β) α)
  /-- (Ax5) $(\alpha \land \beta) \to \beta$. -/
  | andRight (α β : Formula Atom) : CPLPlusAxiom (.imp (.and α β) β)
  /-- (Ax6) $\alpha \to (\alpha \lor \beta)$. -/
  | orLeft (α β : Formula Atom) : CPLPlusAxiom (.imp α (.or α β))
  /-- (Ax7) $\beta \to (\alpha \lor \beta)$. -/
  | orRight (α β : Formula Atom) : CPLPlusAxiom (.imp β (.or α β))
  /-- (Ax8) $(\alpha \to \gamma) \to ((\beta \to \gamma) \to ((\alpha \lor \beta) \to \gamma))$. -/
  | orElim (α β γ : Formula Atom) :
      CPLPlusAxiom (.imp (.imp α γ) (.imp (.imp β γ) (.imp (.or α β) γ)))
  /-- (Ax9) $\alpha \lor (\alpha \to \beta)$. -/
  | clOrImp (α β : Formula Atom) : CPLPlusAxiom (.or α (.imp α β))

/-- The set of $\mathrm{CPL}^+$ axiom instances. -/
@[expose]
def CPLPlusAx : Set (Formula Atom) :=
  {φ | CPLPlusAxiom φ}

/-- Axiom schema (TND): $\alpha \lor \neg\alpha$. -/
@[expose]
def TndAx : Set (Formula Atom) :=
  {φ | ∃ α : Formula Atom, φ = .or α (.neg α)}

/-- Axiom schema (bc1): $\circ\alpha \to (\alpha \to (\neg\alpha \to \beta))$. -/
@[expose]
def Bc1Ax : Set (Formula Atom) :=
  {φ | ∃ α β : Formula Atom, φ = .imp (.circ α) (.imp α (.imp (.neg α) β))}

/-- Axiom schema (ciw): $\circ\alpha \lor (\alpha \land \neg\alpha)$. -/
@[expose]
def CiwAx : Set (Formula Atom) :=
  {φ | ∃ α : Formula Atom, φ = .or (.circ α) (.and α (.neg α))}

/-- Axiom schema ($\mathrm{cc}^n$): $\circ^{n+2}\alpha$. -/
@[expose]
def CcAx (n : ℕ) : Set (Formula Atom) :=
  {φ | ∃ α : Formula Atom, φ = Formula.circIter (n + 2) α}

/-- Axiom schema (cf): $\neg\neg\alpha \to \alpha$. -/
@[expose]
def CfAx : Set (Formula Atom) :=
  {φ | ∃ α : Formula Atom, φ = .imp (.neg (.neg α)) α}

/-- Axiom schema (ce): $\alpha \to \neg\neg\alpha$. -/
@[expose]
def CeAx : Set (Formula Atom) :=
  {φ | ∃ α : Formula Atom, φ = .imp α (.neg (.neg α))}

/-- Axiom schema (dn): $\neg\neg\alpha \leftrightarrow \alpha$. -/
@[expose]
def DnAx : Set (Formula Atom) :=
  {φ | ∃ α : Formula Atom, φ = Formula.iff (.neg (.neg α)) α}

/-- Symmetric double-negation schema $\alpha \leftrightarrow \neg\neg\alpha$ (used in the
presentation of $L_2^1$). -/
@[expose]
def DnSymAx : Set (Formula Atom) :=
  {φ | ∃ α : Formula Atom, φ = Formula.iff α (.neg (.neg α))}

/-- Axiom schema ($\mathrm{ip}^j$): $\neg\circ^j\neg\alpha \leftrightarrow \neg\circ^j\alpha$. -/
@[expose]
def IpAx (j : ℕ) : Set (Formula Atom) :=
  {φ | ∃ α : Formula Atom,
    φ = Formula.iff (.neg (Formula.circIter j (.neg α))) (.neg (Formula.circIter j α))}

/-- Explosion axiom schema (ecq): $\alpha \to (\neg\alpha \to \beta)$. -/
@[expose]
def EcqAx : Set (Formula Atom) :=
  {φ | ∃ α β : Formula Atom, φ = .imp α (.imp (.neg α) β)}

/-- Definition `\label{mbc}`: $\mathrm{mbC} := \mathrm{CPL}^+ + (\mathrm{TND}) + (\mathrm{bc1})$. -/
@[expose]
def mbCAx : Set (Formula Atom) :=
  CPLPlusAx ∪ TndAx ∪ Bc1Ax

/-- Definition `\label{mbcciw}`: $\mathrm{mbCciw} := \mathrm{mbC} + (\mathrm{ciw})$. -/
@[expose]
def mbCciwAx : Set (Formula Atom) :=
  mbCAx ∪ CiwAx

/-- Definition `\label{mbcci}`:
$\mathrm{mbCci} := \mathrm{mbCciw} + (\mathrm{cc})\ \circ\circ\alpha$. -/
@[expose]
def mbCciAx : Set (Formula Atom) :=
  mbCciwAx ∪ CcAx 0

/-- Logic $\mathrm{Cbr} := \mathrm{mbCciw} + (\mathrm{cf}) + (\mathrm{ce})$. -/
@[expose]
def CbrAx : Set (Formula Atom) :=
  mbCciwAx ∪ CfAx ∪ CeAx

/-- Definition `\label{definicao geral}`: the two-dimensional hierarchy $L_n^k$ of Logics of
Controlled Consistency:
- $L_n^0 := \mathrm{mbCciw} + (\mathrm{cc}^n)\ \circ^{n+2}\alpha$,
- $L_n^1 := L_n^0 + (\mathrm{dn})\ \neg\neg\alpha \leftrightarrow \alpha$,
- $L_n^k := L_n^0 + (\mathrm{dn}) + \{(\mathrm{ip}^j) \mid 1 \le j < k\}$. -/
@[expose]
def LnkAx (n : ℕ) : ℕ → Set (Formula Atom)
  | 0 => mbCciwAx ∪ CcAx n
  | k + 1 => (mbCciwAx ∪ CcAx n) ∪ DnAx ∪ ⋃ j ∈ Set.Ico 1 (k + 1), IpAx j

/-- Definition `\label{l_um_zero}`:
$L_1^0 := \mathrm{mbCciw} + (\mathrm{cc}^1)\ \circ\circ\circ\alpha$. -/
@[expose]
def L10Ax : Set (Formula Atom) :=
  mbCciwAx ∪ CcAx 1

/-- Definition of $L_1^1 := L_1^0 + (\mathrm{cf}) + (\mathrm{ce})$. -/
@[expose]
def L11Ax : Set (Formula Atom) :=
  L10Ax ∪ CfAx ∪ CeAx

/-- Definition of $L_1^2 := L_1^1 + (\mathrm{ip}^2)\ \neg\circ\neg\alpha \leftrightarrow
\neg\circ\alpha$. -/
@[expose]
def L12Ax : Set (Formula Atom) :=
  L11Ax ∪ IpAx 1

/-- Definition of $L_0^0 := \mathrm{mbCciw} + (\mathrm{cc})\ \circ\circ\alpha = \mathrm{mbCci}$. -/
@[expose]
def L00Ax : Set (Formula Atom) :=
  mbCciAx

/-- Definition of $L_0^1 := L_0^0 + (\mathrm{dn})\ \neg\neg\alpha \leftrightarrow \alpha$
(also known as $\mathrm{Cie}$). -/
@[expose]
def L01Ax : Set (Formula Atom) :=
  L00Ax ∪ DnAx

/-- Definition of $L_2^0 := \mathrm{mbCciw} + (\mathrm{cc}^2)\ \circ^4\alpha$. -/
@[expose]
def L20Ax : Set (Formula Atom) :=
  mbCciwAx ∪ CcAx 2

/-- Definition of $L_2^1 := L_2^0 + (\mathrm{dn})\ \alpha \leftrightarrow \neg\neg\alpha$. -/
@[expose]
def L21Ax : Set (Formula Atom) :=
  L20Ax ∪ DnSymAx

/-- Classical Propositional Logic over signature $\Sigma$: $\mathrm{CPL} := \mathrm{mbCciw} +
(\mathrm{ecq})$. -/
@[expose]
def CPLAx : Set (Formula Atom) :=
  mbCciwAx ∪ EcqAx

/-- Characterization of `LnkAx n 0` as $\mathrm{mbCciw} + (\mathrm{cc}^n)$. -/
theorem LnkAx_zero_eq (n : ℕ) :
    (LnkAx n 0 : Set (Formula Atom)) = mbCciwAx ∪ CcAx n := rfl

/-- Characterization of `LnkAx n 1` as $L_n^0 + (\mathrm{dn})$. -/
theorem LnkAx_one_eq (n : ℕ) :
    (LnkAx n 1 : Set (Formula Atom)) = (mbCciwAx ∪ CcAx n) ∪ DnAx := by
  simp [LnkAx]

/-- $L_0^0$ equals `LnkAx 0 0`. -/
theorem L00Ax_eq_LnkAx : (L00Ax : Set (Formula Atom)) = LnkAx 0 0 := rfl

/-- $L_0^1$ equals `LnkAx 0 1`. -/
theorem L01Ax_eq_LnkAx : (L01Ax : Set (Formula Atom)) = LnkAx 0 1 := by
  simp [L01Ax, L00Ax, mbCciAx, LnkAx]

/-- $L_1^0$ equals `LnkAx 1 0`. -/
theorem L10Ax_eq_LnkAx : (L10Ax : Set (Formula Atom)) = LnkAx 1 0 := rfl

/-- $L_2^0$ equals `LnkAx 2 0`. -/
theorem L20Ax_eq_LnkAx : (L20Ax : Set (Formula Atom)) = LnkAx 2 0 := rfl

/-- Monotonicity of `LnkAx n k` in the second index $k$. -/
theorem LnkAx_mono_k {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (LnkAx n k₁ : Set (Formula Atom)) ⊆ LnkAx n k₂ := by
  cases k₁ with
  | zero =>
    cases k₂ with
    | zero => exact Set.Subset.rfl
    | succ k₂ =>
      intro φ hφ
      exact Or.inl (Or.inl hφ)
  | succ k₁ =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      intro φ hφ
      rcases hφ with (h1 | h2) | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · refine Or.inr ?_
        rcases Set.mem_iUnion₂.mp h3 with ⟨j, hj, hφj⟩
        exact Set.mem_iUnion₂.mpr ⟨j, ⟨hj.1, lt_of_lt_of_le hj.2 hk⟩, hφj⟩

/-- Subset helper: $\mathrm{CPL}^+ \subseteq \mathrm{mbC}$. -/
theorem CPLPlusAx_subset_mbCAx : (CPLPlusAx : Set (Formula Atom)) ⊆ mbCAx :=
  Set.subset_union_left.trans Set.subset_union_left

/-- Subset helper: $\mathrm{mbC} \subseteq \mathrm{mbCciw}$. -/
theorem mbCAx_subset_mbCciwAx : (mbCAx : Set (Formula Atom)) ⊆ mbCciwAx :=
  Set.subset_union_left

/-- Subset helper: $\mathrm{CPL}^+ \subseteq \mathrm{mbCciw}$. -/
theorem CPLPlusAx_subset_mbCciwAx : (CPLPlusAx : Set (Formula Atom)) ⊆ mbCciwAx :=
  CPLPlusAx_subset_mbCAx.trans mbCAx_subset_mbCciwAx

/-- Subset helper: $\mathrm{mbCciw} \subseteq L_n^k$. -/
theorem mbCciwAx_subset_LnkAx (n k : ℕ) : (mbCciwAx : Set (Formula Atom)) ⊆ LnkAx n k :=
  Set.subset_union_left.trans (LnkAx_mono_k (Nat.zero_le k))

/-- Subset helper: $\mathrm{CPL}^+ \subseteq L_n^k$. -/
theorem CPLPlusAx_subset_LnkAx (n k : ℕ) : (CPLPlusAx : Set (Formula Atom)) ⊆ LnkAx n k :=
  CPLPlusAx_subset_mbCciwAx.trans (mbCciwAx_subset_LnkAx n k)

/-- Subset helper: $\mathrm{cc}^n \subseteq L_n^k$. -/
theorem CcAx_subset_LnkAx (n k : ℕ) : (CcAx n : Set (Formula Atom)) ⊆ LnkAx n k :=
  Set.subset_union_right.trans (LnkAx_mono_k (Nat.zero_le k))

/-- Subset helper: $\mathrm{dn} \subseteq L_n^k$ for $1 \le k$. -/
theorem DnAx_subset_LnkAx {n k : ℕ} (hk : 1 ≤ k) : (DnAx : Set (Formula Atom)) ⊆ LnkAx n k := by
  cases k with
  | zero => omega
  | succ k =>
    intro φ hφ
    exact Or.inl (Or.inr hφ)

/-- Subset helper: $\mathrm{ip}^j \subseteq L_n^k$ for $1 \le j < k$. -/
theorem IpAx_subset_LnkAx {n j k : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) :
    (IpAx j : Set (Formula Atom)) ⊆ LnkAx n k := by
  cases k with
  | zero => omega
  | succ k =>
    intro φ hφ
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, ⟨hj1, hjk⟩, hφ⟩)

end Axioms

/-! ### Deduction Metatheorem and Positive Logic Infrastructure -/

section PositiveLogic

variable {Atom : Type u} {Ax Γ : Set (Formula Atom)}

/-- Helper: derive a $\mathrm{CPL}^+$ axiom inside any extension `Ax`. -/
theorem hilbertDeriv_cplPlus (hAx : CPLPlusAx ⊆ Ax) {φ : Formula Atom}
    (hφ : CPLPlusAxiom φ) : HilbertDeriv Ax Γ φ :=
  .ax (hAx hφ)

/-- Identity theorem $\Gamma \vdash \alpha \to \alpha$ in any extension of $\mathrm{CPL}^+$. -/
theorem hilbertDeriv_imp_self (hAx : CPLPlusAx ⊆ Ax) (α : Formula Atom) :
    HilbertDeriv Ax Γ (.imp α α) := by
  have h1 : HilbertDeriv Ax Γ (.imp α (.imp (.imp α α) α)) :=
    hilbertDeriv_cplPlus hAx (.k α (.imp α α))
  have h2 : HilbertDeriv Ax Γ (.imp (.imp α (.imp (.imp α α) α))
      (.imp (.imp α (.imp α α)) (.imp α α))) :=
    hilbertDeriv_cplPlus hAx (.s α (.imp α α) α)
  have h3 : HilbertDeriv Ax Γ (.imp α (.imp α α)) :=
    hilbertDeriv_cplPlus hAx (.k α α)
  exact .mp (.mp h2 h1) h3

/-- Deduction metatheorem for every axiomatic extension of $\mathrm{CPL}^+$. -/
theorem deduction_theorem (hAx : CPLPlusAx ⊆ Ax) (Γ : Set (Formula Atom))
    (α β : Formula Atom) :
    HilbertDeriv Ax (insert α Γ) β ↔ HilbertDeriv Ax Γ (.imp α β) := by
  constructor
  · intro h
    induction h with
    | @prem φ hφ =>
      rcases Set.mem_insert_iff.mp hφ with rfl | hΓ
      · exact hilbertDeriv_imp_self hAx φ
      · exact .mp (hilbertDeriv_cplPlus hAx (.k φ α)) (.prem hΓ)
    | @ax φ hφ =>
      exact .mp (hilbertDeriv_cplPlus hAx (.k φ α)) (.ax hφ)
    | @mp φ ψ _ _ ih₁ ih₂ =>
      exact .mp (.mp (hilbertDeriv_cplPlus hAx (.s α φ ψ)) ih₁) ih₂
  · intro h
    exact .mp (h.mono (Set.subset_insert α Γ)) (.prem (Set.mem_insert α Γ))

/-- Conjunction introduction in any extension of $\mathrm{CPL}^+$. -/
theorem hilbertDeriv_and_intro (hAx : CPLPlusAx ⊆ Ax) {α β : Formula Atom}
    (hα : HilbertDeriv Ax Γ α) (hβ : HilbertDeriv Ax Γ β) :
    HilbertDeriv Ax Γ (.and α β) :=
  .mp (.mp (hilbertDeriv_cplPlus hAx (.andIntro α β)) hα) hβ

/-- Left conjunction elimination in any extension of $\mathrm{CPL}^+$. -/
theorem hilbertDeriv_and_left (hAx : CPLPlusAx ⊆ Ax) {α β : Formula Atom}
    (h : HilbertDeriv Ax Γ (.and α β)) : HilbertDeriv Ax Γ α :=
  .mp (hilbertDeriv_cplPlus hAx (.andLeft α β)) h

/-- Right conjunction elimination in any extension of $\mathrm{CPL}^+$. -/
theorem hilbertDeriv_and_right (hAx : CPLPlusAx ⊆ Ax) {α β : Formula Atom}
    (h : HilbertDeriv Ax Γ (.and α β)) : HilbertDeriv Ax Γ β :=
  .mp (hilbertDeriv_cplPlus hAx (.andRight α β)) h

/-- Left disjunction introduction in any extension of $\mathrm{CPL}^+$. -/
theorem hilbertDeriv_or_left (hAx : CPLPlusAx ⊆ Ax) {α β : Formula Atom}
    (h : HilbertDeriv Ax Γ α) : HilbertDeriv Ax Γ (.or α β) :=
  .mp (hilbertDeriv_cplPlus hAx (.orLeft α β)) h

/-- Right disjunction introduction in any extension of $\mathrm{CPL}^+$. -/
theorem hilbertDeriv_or_right (hAx : CPLPlusAx ⊆ Ax) {α β : Formula Atom}
    (h : HilbertDeriv Ax Γ β) : HilbertDeriv Ax Γ (.or α β) :=
  .mp (hilbertDeriv_cplPlus hAx (.orRight α β)) h

/-- Disjunction elimination in any extension of $\mathrm{CPL}^+$. -/
theorem hilbertDeriv_or_elim (hAx : CPLPlusAx ⊆ Ax) {α β γ : Formula Atom}
    (hα : HilbertDeriv Ax Γ (.imp α γ)) (hβ : HilbertDeriv Ax Γ (.imp β γ))
    (hor : HilbertDeriv Ax Γ (.or α β)) : HilbertDeriv Ax Γ γ :=
  .mp (.mp (.mp (hilbertDeriv_cplPlus hAx (.orElim α β γ)) hα) hβ) hor

/-- Biconditional introduction in any extension of $\mathrm{CPL}^+$. -/
theorem hilbertDeriv_iff_intro (hAx : CPLPlusAx ⊆ Ax) {α β : Formula Atom}
    (h1 : HilbertDeriv Ax Γ (.imp α β)) (h2 : HilbertDeriv Ax Γ (.imp β α)) :
    HilbertDeriv Ax Γ (Formula.iff α β) :=
  hilbertDeriv_and_intro hAx h1 h2

/-- Forward elimination of a biconditional in any extension of $\mathrm{CPL}^+$. -/
theorem hilbertDeriv_iff_mp (hAx : CPLPlusAx ⊆ Ax) {α β : Formula Atom}
    (h : HilbertDeriv Ax Γ (Formula.iff α β)) : HilbertDeriv Ax Γ (.imp α β) :=
  hilbertDeriv_and_left hAx h

/-- Backward elimination of a biconditional in any extension of $\mathrm{CPL}^+$. -/
theorem hilbertDeriv_iff_mpr (hAx : CPLPlusAx ⊆ Ax) {α β : Formula Atom}
    (h : HilbertDeriv Ax Γ (Formula.iff α β)) : HilbertDeriv Ax Γ (.imp β α) :=
  hilbertDeriv_and_right hAx h

/-- Symmetry of derivable biconditionals in any extension of $\mathrm{CPL}^+$. -/
theorem hilbertDeriv_iff_symm (hAx : CPLPlusAx ⊆ Ax) {α β : Formula Atom}
    (h : HilbertDeriv Ax Γ (Formula.iff α β)) : HilbertDeriv Ax Γ (Formula.iff β α) :=
  hilbertDeriv_iff_intro hAx (hilbertDeriv_iff_mpr hAx h) (hilbertDeriv_iff_mp hAx h)

/-- Transitivity of derivable implications in any extension of $\mathrm{CPL}^+$. -/
theorem hilbertDeriv_imp_trans (hAx : CPLPlusAx ⊆ Ax) {α β γ : Formula Atom}
    (h1 : HilbertDeriv Ax Γ (.imp α β)) (h2 : HilbertDeriv Ax Γ (.imp β γ)) :
    HilbertDeriv Ax Γ (.imp α γ) := by
  rw [← deduction_theorem hAx]
  exact .mp (h2.mono (Set.subset_insert _ _))
    (.mp (h1.mono (Set.subset_insert _ _)) (.prem (Set.mem_insert _ _)))

/-- Transitivity of derivable biconditionals in any extension of $\mathrm{CPL}^+$. -/
theorem hilbertDeriv_iff_trans (hAx : CPLPlusAx ⊆ Ax) {α β γ : Formula Atom}
    (h1 : HilbertDeriv Ax Γ (Formula.iff α β)) (h2 : HilbertDeriv Ax Γ (Formula.iff β γ)) :
    HilbertDeriv Ax Γ (Formula.iff α γ) :=
  hilbertDeriv_iff_intro hAx
    (hilbertDeriv_imp_trans hAx (hilbertDeriv_iff_mp hAx h1) (hilbertDeriv_iff_mp hAx h2))
    (hilbertDeriv_imp_trans hAx (hilbertDeriv_iff_mpr hAx h2) (hilbertDeriv_iff_mpr hAx h1))

/-- Congruence of conjunction for derivable biconditionals in any extension of $\mathrm{CPL}^+$. -/
theorem hilbertDeriv_and_congr (hAx : CPLPlusAx ⊆ Ax) {α₁ β₁ α₂ β₂ : Formula Atom}
    (h1 : HilbertDeriv Ax Γ (Formula.iff α₁ β₁))
    (h2 : HilbertDeriv Ax Γ (Formula.iff α₂ β₂)) :
    HilbertDeriv Ax Γ (Formula.iff (.and α₁ α₂) (.and β₁ β₂)) := by
  apply hilbertDeriv_iff_intro hAx
  · rw [← deduction_theorem hAx]
    have hprem : HilbertDeriv Ax (insert (.and α₁ α₂) Γ) (.and α₁ α₂) :=
      .prem (Set.mem_insert _ _)
    exact hilbertDeriv_and_intro hAx
      (.mp ((hilbertDeriv_iff_mp hAx h1).mono (Set.subset_insert _ _))
        (hilbertDeriv_and_left hAx hprem))
      (.mp ((hilbertDeriv_iff_mp hAx h2).mono (Set.subset_insert _ _))
        (hilbertDeriv_and_right hAx hprem))
  · rw [← deduction_theorem hAx]
    have hprem : HilbertDeriv Ax (insert (.and β₁ β₂) Γ) (.and β₁ β₂) :=
      .prem (Set.mem_insert _ _)
    exact hilbertDeriv_and_intro hAx
      (.mp ((hilbertDeriv_iff_mpr hAx h1).mono (Set.subset_insert _ _))
        (hilbertDeriv_and_left hAx hprem))
      (.mp ((hilbertDeriv_iff_mpr hAx h2).mono (Set.subset_insert _ _))
        (hilbertDeriv_and_right hAx hprem))

/-- Commutativity of conjunction in any extension of $\mathrm{CPL}^+$. -/
theorem hilbertDeriv_and_comm (hAx : CPLPlusAx ⊆ Ax) (α β : Formula Atom) :
    HilbertDeriv Ax Γ (Formula.iff (.and α β) (.and β α)) := by
  apply hilbertDeriv_iff_intro hAx
  · rw [← deduction_theorem hAx]
    have hprem : HilbertDeriv Ax (insert (.and α β) Γ) (.and α β) := .prem (Set.mem_insert _ _)
    exact hilbertDeriv_and_intro hAx (hilbertDeriv_and_right hAx hprem)
      (hilbertDeriv_and_left hAx hprem)
  · rw [← deduction_theorem hAx]
    have hprem : HilbertDeriv Ax (insert (.and β α) Γ) (.and β α) := .prem (Set.mem_insert _ _)
    exact hilbertDeriv_and_intro hAx (hilbertDeriv_and_right hAx hprem)
      (hilbertDeriv_and_left hAx hprem)

/-! ### Classical Negation and Consistency Properties in $\mathrm{mbCciw}$ -/

/-- Explosion for strong negation ${\sim}\alpha = \neg\alpha \land \circ\alpha$ in any extension
of $\mathrm{mbC}$. -/
theorem mbC_strongNeg_explosion (hAx : mbCAx ⊆ Ax) (α β : Formula Atom) :
    HilbertDeriv Ax Γ (.imp α (.imp (Formula.strongNeg α) β)) := by
  have hCPL : CPLPlusAx ⊆ Ax := CPLPlusAx_subset_mbCAx.trans hAx
  rw [← deduction_theorem hCPL, ← deduction_theorem hCPL]
  have hα : HilbertDeriv Ax (insert (Formula.strongNeg α) (insert α Γ)) α :=
    .prem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hs : HilbertDeriv Ax (insert (Formula.strongNeg α) (insert α Γ)) (Formula.strongNeg α) :=
    .prem (Set.mem_insert _ _)
  have hbc : HilbertDeriv Ax (insert (Formula.strongNeg α) (insert α Γ))
      (.imp (.circ α) (.imp α (.imp (.neg α) β))) :=
    .ax (hAx (Or.inr ⟨α, β, rfl⟩))
  exact .mp (.mp (.mp hbc (hilbertDeriv_and_right hCPL hs)) hα)
    (hilbertDeriv_and_left hCPL hs)

/-- Excluded middle for strong negation $\alpha \lor {\sim}\alpha$ in any extension of
$\mathrm{mbCciw}$. -/
theorem mbCciw_strongNeg_tnd (hAx : mbCciwAx ⊆ Ax) (α : Formula Atom) :
    HilbertDeriv Ax Γ (.or α (Formula.strongNeg α)) := by
  have hCPL : CPLPlusAx ⊆ Ax := CPLPlusAx_subset_mbCciwAx.trans hAx
  have htnd : HilbertDeriv Ax Γ (.or α (.neg α)) :=
    .ax (hAx (Or.inl (Or.inl (Or.inr ⟨α, rfl⟩))))
  have h1 : HilbertDeriv Ax Γ (.imp α (.or α (Formula.strongNeg α))) :=
    hilbertDeriv_cplPlus hCPL (.orLeft α (Formula.strongNeg α))
  have h2 : HilbertDeriv Ax Γ (.imp (.neg α) (.or α (Formula.strongNeg α))) := by
    rw [← deduction_theorem hCPL]
    have hciw : HilbertDeriv Ax (insert (.neg α) Γ) (.or (.circ α) (.and α (.neg α))) :=
      .ax (hAx (Or.inr ⟨α, rfl⟩))
    have hc1 : HilbertDeriv Ax (insert (.neg α) Γ)
        (.imp (.circ α) (.or α (Formula.strongNeg α))) := by
      rw [← deduction_theorem hCPL]
      exact hilbertDeriv_or_right hCPL
        (hilbertDeriv_and_intro hCPL
          (.prem (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          (.prem (Set.mem_insert _ _)))
    have hc2 : HilbertDeriv Ax (insert (.neg α) Γ)
        (.imp (.and α (.neg α)) (.or α (Formula.strongNeg α))) := by
      rw [← deduction_theorem hCPL]
      exact hilbertDeriv_or_left hCPL (hilbertDeriv_and_left hCPL (.prem (Set.mem_insert _ _)))
    exact hilbertDeriv_or_elim hCPL hc1 hc2 hciw
  exact hilbertDeriv_or_elim hCPL h1 h2 htnd

/-- Contraposition for strong negation in any extension of $\mathrm{mbCciw}$:
if $\Gamma \vdash \alpha \to \beta$, then $\Gamma \vdash {\sim}\beta \to {\sim}\alpha$. -/
theorem mbCciw_strongNeg_contrapose (hAx : mbCciwAx ⊆ Ax) {α β : Formula Atom}
    (h : HilbertDeriv Ax Γ (.imp α β)) :
    HilbertDeriv Ax Γ (.imp (Formula.strongNeg β) (Formula.strongNeg α)) := by
  have hCPL : CPLPlusAx ⊆ Ax := CPLPlusAx_subset_mbCciwAx.trans hAx
  have hmbC : mbCAx ⊆ Ax := mbCAx_subset_mbCciwAx.trans hAx
  rw [← deduction_theorem hCPL]
  have htnd : HilbertDeriv Ax (insert (Formula.strongNeg β) Γ) (.or α (Formula.strongNeg α)) :=
    mbCciw_strongNeg_tnd hAx α
  have h1 : HilbertDeriv Ax (insert (Formula.strongNeg β) Γ) (.imp α (Formula.strongNeg α)) := by
    rw [← deduction_theorem hCPL]
    have hβ : HilbertDeriv Ax (insert α (insert (Formula.strongNeg β) Γ)) β :=
      .mp (h.mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
        (.prem (Set.mem_insert _ _))
    have hsb : HilbertDeriv Ax (insert α (insert (Formula.strongNeg β) Γ))
        (Formula.strongNeg β) :=
      .prem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    exact .mp (.mp (mbC_strongNeg_explosion hmbC β (Formula.strongNeg α)) hβ) hsb
  exact hilbertDeriv_or_elim hCPL h1 (hilbertDeriv_imp_self hCPL _) htnd

/-- Congruence of strong negation for biconditionals in any extension of $\mathrm{mbCciw}$. -/
theorem mbCciw_strongNeg_congr (hAx : mbCciwAx ⊆ Ax) {α β : Formula Atom}
    (h : HilbertDeriv Ax Γ (Formula.iff α β)) :
    HilbertDeriv Ax Γ (Formula.iff (Formula.strongNeg α) (Formula.strongNeg β)) := by
  have hCPL : CPLPlusAx ⊆ Ax := CPLPlusAx_subset_mbCciwAx.trans hAx
  exact hilbertDeriv_iff_intro hCPL
    (mbCciw_strongNeg_contrapose hAx (hilbertDeriv_iff_mpr hCPL h))
    (mbCciw_strongNeg_contrapose hAx (hilbertDeriv_iff_mp hCPL h))

/-- In any extension of $\mathrm{mbCciw}$, $\circ\alpha$ is equivalent to
${\sim}(\alpha \land \neg\alpha)$. -/
theorem mbCciw_circ_iff_strongNeg_contradiction (hAx : mbCciwAx ⊆ Ax) (α : Formula Atom) :
    HilbertDeriv Ax Γ (Formula.iff (.circ α) (Formula.strongNeg (.and α (.neg α)))) := by
  have hCPL : CPLPlusAx ⊆ Ax := CPLPlusAx_subset_mbCciwAx.trans hAx
  have hmbC : mbCAx ⊆ Ax := mbCAx_subset_mbCciwAx.trans hAx
  apply hilbertDeriv_iff_intro hCPL
  · rw [← deduction_theorem hCPL]
    have htnd := mbCciw_strongNeg_tnd (Γ := insert (.circ α) Γ) hAx (.and α (.neg α))
    have h1 : HilbertDeriv Ax (insert (.circ α) Γ)
        (.imp (.and α (.neg α)) (Formula.strongNeg (.and α (.neg α)))) := by
      rw [← deduction_theorem hCPL]
      have hprem : HilbertDeriv Ax (insert (.and α (.neg α)) (insert (.circ α) Γ))
          (.and α (.neg α)) := .prem (Set.mem_insert _ _)
      have hcirc : HilbertDeriv Ax (insert (.and α (.neg α)) (insert (.circ α) Γ)) (.circ α) :=
        .prem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hbc : HilbertDeriv Ax (insert (.and α (.neg α)) (insert (.circ α) Γ))
          (.imp (.circ α) (.imp α (.imp (.neg α) (Formula.strongNeg (.and α (.neg α)))))) :=
        .ax (hmbC (Or.inr ⟨α, Formula.strongNeg (.and α (.neg α)), rfl⟩))
      exact .mp (.mp (.mp hbc hcirc) (hilbertDeriv_and_left hCPL hprem))
        (hilbertDeriv_and_right hCPL hprem)
    exact hilbertDeriv_or_elim hCPL h1 (hilbertDeriv_imp_self hCPL _) htnd
  · rw [← deduction_theorem hCPL]
    have hciw : HilbertDeriv Ax (insert (Formula.strongNeg (.and α (.neg α))) Γ)
        (.or (.circ α) (.and α (.neg α))) :=
      .ax (hAx (Or.inr ⟨α, rfl⟩))
    have h2 : HilbertDeriv Ax (insert (Formula.strongNeg (.and α (.neg α))) Γ)
        (.imp (.and α (.neg α)) (.circ α)) := by
      rw [← deduction_theorem hCPL]
      exact .mp (.mp (mbC_strongNeg_explosion hmbC (.and α (.neg α)) (.circ α))
        (.prem (Set.mem_insert _ _)))
        (.prem (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    exact hilbertDeriv_or_elim hCPL (hilbertDeriv_imp_self hCPL _) h2 hciw

/-! ### Equivalence of Alternative Presentations of $L_1^1$, $L_1^2$, and $L_2^1$ -/

/-- $L_1^1 := L_1^0 + (\mathrm{cf}) + (\mathrm{ce})$ has the exact same consequence relation as
$L_1^1 = L_1^0 + (\mathrm{dn})$ (Definition `\label{definicao geral}`). -/
theorem hilbertDeriv_L11_iff_Lnk (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv L11Ax Γ α ↔ HilbertDeriv (LnkAx 1 1) Γ α := by
  apply hilbertDeriv_iff_of_mutually_derivable
  · intro φ hφ
    have hCPL : (CPLPlusAx : Set (Formula Atom)) ⊆ LnkAx 1 1 := CPLPlusAx_subset_LnkAx 1 1
    rcases hφ with (h10 | hcf) | hce
    · exact .ax (LnkAx_mono_k (Nat.zero_le 1) h10)
    · rcases hcf with ⟨ψ, rfl⟩
      exact hilbertDeriv_iff_mp hCPL (.ax (DnAx_subset_LnkAx le_rfl ⟨ψ, rfl⟩))
    · rcases hce with ⟨ψ, rfl⟩
      exact hilbertDeriv_iff_mpr hCPL (.ax (DnAx_subset_LnkAx le_rfl ⟨ψ, rfl⟩))
  · intro φ hφ
    have hCPL : (CPLPlusAx : Set (Formula Atom)) ⊆ L11Ax :=
      CPLPlusAx_subset_mbCciwAx.trans
        (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
    rw [LnkAx_one_eq] at hφ
    rcases hφ with h10 | hdn
    · exact .ax (Or.inl (Or.inl h10))
    · rcases hdn with ⟨ψ, rfl⟩
      exact hilbertDeriv_iff_intro hCPL
        (.ax (Or.inl (Or.inr ⟨ψ, rfl⟩)))
        (.ax (Or.inr ⟨ψ, rfl⟩))

/-- $L_1^1 = \mathrm{Cbr} + (\mathrm{cc}^1)\ \circ\circ\circ\alpha$. -/
theorem hilbertDeriv_L11_iff_Cbr_cc1 (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv L11Ax Γ α ↔ HilbertDeriv (CbrAx ∪ CcAx 1) Γ α := by
  have heq : (L11Ax : Set (Formula Atom)) = CbrAx ∪ CcAx 1 := by
    ext φ
    simp only [L11Ax, L10Ax, CbrAx, Set.mem_union]
    tauto
  rw [heq]

/-- $L_1^2 := L_1^1 + (\mathrm{ip}^2)$ has the exact same consequence relation as `LnkAx 1 2`. -/
theorem hilbertDeriv_L12_iff_Lnk (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv L12Ax Γ α ↔ HilbertDeriv (LnkAx 1 2) Γ α := by
  apply hilbertDeriv_iff_of_mutually_derivable
  · intro φ hφ
    rcases hφ with h11 | hip
    · exact ((hilbertDeriv_L11_iff_Lnk ∅ φ).mp (.ax h11)).mono_ax (LnkAx_mono_k (by omega))
    · exact .ax (IpAx_subset_LnkAx le_rfl (by omega) hip)
  · intro φ hφ
    rcases hφ with (h10 | hdn) | hip
    · exact ((hilbertDeriv_L11_iff_Lnk ∅ φ).mpr
        (.ax (LnkAx_mono_k (Nat.zero_le 1) h10))).mono_ax Set.subset_union_left
    · exact ((hilbertDeriv_L11_iff_Lnk ∅ φ).mpr
        (.ax (DnAx_subset_LnkAx le_rfl hdn))).mono_ax Set.subset_union_left
    · rcases Set.mem_iUnion₂.mp hip with ⟨j, hj, hφj⟩
      simp only [Set.mem_Ico] at hj
      have hj1 : j = 1 := by omega
      subst hj1
      exact .ax (Or.inr hφj)

/-- $L_2^1 := L_2^0 + (\alpha \leftrightarrow \neg\neg\alpha)$ has the exact same consequence
relation as `LnkAx 2 1`. -/
theorem hilbertDeriv_L21_iff_Lnk (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv L21Ax Γ α ↔ HilbertDeriv (LnkAx 2 1) Γ α := by
  apply hilbertDeriv_iff_of_mutually_derivable
  · intro φ hφ
    have hCPL : (CPLPlusAx : Set (Formula Atom)) ⊆ LnkAx 2 1 := CPLPlusAx_subset_LnkAx 2 1
    rcases hφ with h20 | hdn
    · exact .ax (LnkAx_mono_k (Nat.zero_le 1) h20)
    · rcases hdn with ⟨ψ, rfl⟩
      exact hilbertDeriv_iff_symm hCPL (.ax (DnAx_subset_LnkAx le_rfl ⟨ψ, rfl⟩))
  · intro φ hφ
    have hCPL : (CPLPlusAx : Set (Formula Atom)) ⊆ L21Ax :=
      CPLPlusAx_subset_mbCciwAx.trans (Set.subset_union_left.trans Set.subset_union_left)
    rw [LnkAx_one_eq] at hφ
    rcases hφ with h20 | hdn
    · exact .ax (Or.inl h20)
    · rcases hdn with ⟨ψ, rfl⟩
      exact hilbertDeriv_iff_symm hCPL (.ax (Or.inr ⟨ψ, rfl⟩))

/-! ### Theorem `\label{bolinha dupla teorema}` -/

/-- Theorem `\label{bolinha dupla teorema}`: Let $k \ge 2$. Then $\vdash_{\mathrm{mbCci}}
\circ^k \alpha$. -/
theorem mbCci_circIter {k : ℕ} (hk : 2 ≤ k) (α : Formula Atom) :
    HilbertDeriv mbCciAx (∅ : Set (Formula Atom)) (Formula.circIter k α) := by
  have hk_eq : k = 2 + (k - 2) := by omega
  rw [hk_eq, Formula.circIter_add]
  exact .ax (Or.inr ⟨Formula.circIter (k - 2) α, rfl⟩)

/-! ### Truth-Functional Clauses for Maximal Non-Trivial Sets -/

section MaximalClauses

variable {Δ : Set (Formula Atom)} {α : Formula Atom}

/-- Every theorem of `Ax` belongs to any maximal non-trivial set `Δ`. -/
theorem maximalNonTrivial_mem_of_deriv {β : Formula Atom}
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α)
    (hβ : HilbertDeriv Ax Δ β) : β ∈ Δ :=
  (hM.mem_iff_entails (hilbertDeriv_isTarskian Ax)).mpr hβ

/-- Clause `(vAnd)` for a maximal non-trivial set in any extension of $\mathrm{CPL}^+$. -/
theorem maximalNonTrivial_mem_and_iff (hAx : CPLPlusAx ⊆ Ax)
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) (β γ : Formula Atom) :
    .and β γ ∈ Δ ↔ β ∈ Δ ∧ γ ∈ Δ := by
  have hT := hilbertDeriv_isTarskian Ax
  constructor
  · intro h
    have hd := (hM.mem_iff_entails hT).mp h
    exact ⟨(hM.mem_iff_entails hT).mpr (hilbertDeriv_and_left hAx hd),
      (hM.mem_iff_entails hT).mpr (hilbertDeriv_and_right hAx hd)⟩
  · rintro ⟨hβ, hγ⟩
    exact (hM.mem_iff_entails hT).mpr
      (hilbertDeriv_and_intro hAx (.prem hβ) (.prem hγ))

/-- Clause `(vOr)` for a maximal non-trivial set in any extension of $\mathrm{CPL}^+$. -/
theorem maximalNonTrivial_mem_or_iff (hAx : CPLPlusAx ⊆ Ax)
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) (β γ : Formula Atom) :
    .or β γ ∈ Δ ↔ β ∈ Δ ∨ γ ∈ Δ := by
  have hT := hilbertDeriv_isTarskian Ax
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hβ : HilbertDeriv Ax Δ (.imp β α) :=
      (deduction_theorem hAx Δ β α).mp (hM.2 β hnot.1)
    have hγ : HilbertDeriv Ax Δ (.imp γ α) :=
      (deduction_theorem hAx Δ γ α).mp (hM.2 γ hnot.2)
    exact hM.1 (hilbertDeriv_or_elim hAx hβ hγ (.prem h))
  · rintro (hβ | hγ)
    · exact (hM.mem_iff_entails hT).mpr (hilbertDeriv_or_left hAx (.prem hβ))
    · exact (hM.mem_iff_entails hT).mpr (hilbertDeriv_or_right hAx (.prem hγ))

/-- Clause `(vImp)` for a maximal non-trivial set in any extension of $\mathrm{CPL}^+$. -/
theorem maximalNonTrivial_mem_imp_iff (hAx : CPLPlusAx ⊆ Ax)
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) (β γ : Formula Atom) :
    .imp β γ ∈ Δ ↔ β ∉ Δ ∨ γ ∈ Δ := by
  have hT := hilbertDeriv_isTarskian Ax
  constructor
  · intro h
    by_cases hβ : β ∈ Δ
    · exact Or.inr ((hM.mem_iff_entails hT).mpr (.mp (.prem h) (.prem hβ)))
    · exact Or.inl hβ
  · rintro (hβ | hγ)
    · have hcl : .or β (.imp β γ) ∈ Δ :=
        (hM.mem_iff_entails hT).mpr (hilbertDeriv_cplPlus hAx (.clOrImp β γ))
      rcases (maximalNonTrivial_mem_or_iff hAx hM β (.imp β γ)).mp hcl with h | h
      · exact (hβ h).elim
      · exact h
    · exact (hM.mem_iff_entails hT).mpr
        (.mp (hilbertDeriv_cplPlus hAx (.k γ β)) (.prem hγ))

/-- Clause `(vNeg)` for a maximal non-trivial set in any extension of $\mathrm{mbC}$. -/
theorem maximalNonTrivial_mem_of_not_mem_neg (hAx : mbCAx ⊆ Ax)
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) {β : Formula Atom}
    (hnot : .neg β ∉ Δ) : β ∈ Δ := by
  have hCPL : CPLPlusAx ⊆ Ax := CPLPlusAx_subset_mbCAx.trans hAx
  have hT := hilbertDeriv_isTarskian Ax
  have htnd : .or β (.neg β) ∈ Δ :=
    (hM.mem_iff_entails hT).mpr (.ax (hAx (Or.inl (Or.inr ⟨β, rfl⟩))))
  rcases (maximalNonTrivial_mem_or_iff hCPL hM β (.neg β)).mp htnd with h | h
  · exact h
  · exact (hnot h).elim

/-- Clause `(vConCiw)` for a maximal non-trivial set in any extension of $\mathrm{mbCciw}$. -/
theorem maximalNonTrivial_mem_circ_iff (hAx : mbCciwAx ⊆ Ax)
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) (β : Formula Atom) :
    .circ β ∈ Δ ↔ β ∉ Δ ∨ .neg β ∉ Δ := by
  have hCPL : CPLPlusAx ⊆ Ax := CPLPlusAx_subset_mbCciwAx.trans hAx
  have hmbC : mbCAx ⊆ Ax := mbCAx_subset_mbCciwAx.trans hAx
  have hT := hilbertDeriv_isTarskian Ax
  constructor
  · intro hcirc
    by_contra hboth
    push Not at hboth
    have hbc : HilbertDeriv Ax Δ (.imp (.circ β) (.imp β (.imp (.neg β) α))) :=
      .ax (hmbC (Or.inr ⟨β, α, rfl⟩))
    exact hM.1 (.mp (.mp (.mp hbc (.prem hcirc)) (.prem hboth.1)) (.prem hboth.2))
  · intro hor
    have hciw : .or (.circ β) (.and β (.neg β)) ∈ Δ :=
      (hM.mem_iff_entails hT).mpr (.ax (hAx (Or.inr ⟨β, rfl⟩)))
    rcases (maximalNonTrivial_mem_or_iff hCPL hM (.circ β) (.and β (.neg β))).mp hciw with h | h
    · exact h
    · have hboth := (maximalNonTrivial_mem_and_iff hCPL hM β (.neg β)).mp h
      rcases hor with hβ | hnβ
      · exact (hβ hboth.1).elim
      · exact (hnβ hboth.2).elim

/-- Biconditional membership equivalence in any maximal non-trivial set over $\mathrm{CPL}^+$. -/
theorem maximalNonTrivial_mem_iff_of_deriv_iff (hAx : CPLPlusAx ⊆ Ax)
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) {β γ : Formula Atom}
    (h : HilbertDeriv Ax Δ (Formula.iff β γ)) : β ∈ Δ ↔ γ ∈ Δ := by
  have hT := hilbertDeriv_isTarskian Ax
  constructor
  · intro hβ
    exact (hM.mem_iff_entails hT).mpr (.mp (hilbertDeriv_iff_mp hAx h) (.prem hβ))
  · intro hγ
    exact (hM.mem_iff_entails hT).mpr (.mp (hilbertDeriv_iff_mpr hAx h) (.prem hγ))

end MaximalClauses

end PositiveLogic

end Papers.arxiv_2604_18766
