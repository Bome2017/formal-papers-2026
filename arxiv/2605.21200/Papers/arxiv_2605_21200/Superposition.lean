module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lydia Kondylidou, Jasmin Blanchette, Marijn
   J. H. Heule, "Tao's Equational Proof Challenge Accepted (Technical Report)",
   arXiv:2605.21200, https://arxiv.org/abs/2605.21200. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.RelatesInSteps
public import Papers.arxiv_2605_21200.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Superposition, Twee Chains, and Conversion to Direct Proofs

This module formalizes Sections 2 and 3 of Lydia Kondylidou, Jasmin Blanchette, and
Marijn J. H. Heule, *Tao's Equational Proof Challenge Accepted (Technical Report)*
(`arXiv:2605.21200`):

- Unit-equality superposition, parallel superposition, and equality resolution (Section 2.1),
  together with linear refutational superposition proofs and their soundness theorems.
- Twee structured equational chain proofs built on `Cslib`'s `Relation.RelatesInSteps`
  (Section 2.2), with cumulative chain-length accounting and soundness.
- Skolem-constant elimination via Mathlib's `L[[γ]]` (`Term.constantsToVars`), contrapositive
  redirection of disequation inferences, and conversion of refutational superposition proofs to
  direct proofs with exact length reduction by 1 (Section 3).
- Concrete verified instantiations of Examples 1–5 (`ex:sup-proof`, `ex:twee`,
  `ex:vampire-direct`) and the Section 3 contrapositive display inference.

## Main definitions

- `SupStep`, `SupProof`: unit-equality superposition inference rules and linear refutations.
- `EqRewriteStep`, `TweeChain`, `TweeProof`: Twee equality-chain proofs and cumulative step count.
- `SkolemNegRealize`, `SkolemPosRealize`: quantifier semantics for Skolemized disequations.
- `DiseqSupStep`, `RefutationSpine`, `DirectProof`, `toDirectProof`: refutation-to-direct
  conversion.

## Main results

- `equalityResolution_sound`, `superposition_sound`, `parallelSuperposition_sound`,
  `SupProof.sound`: soundness of the unit-equality superposition calculus.
- `tweeChain_sound`, `TweeProof.sound`: soundness of Twee structured equational chain proofs.
- `not_skolemNegRealize_iff`, `contrapositive_superposition_sound`, `toDirectProof_sound`,
  `toDirectProof_length`: soundness and exact 1-step length reduction of direct-proof conversion.
- `example1_selfSuperposition`, `example2_parallelSuperposition`, `example3_refutationSpine`,
  `example4_tweeProof`, `sec3_contrapositive_example`, `example5_directProof`: Examples 1–5 and
  the Section 3 contrapositive inference.
-/

namespace Papers.arxiv_2605_21200

open FirstOrder FirstOrder.Language

universe u v w w' z

public section

/-! ### Section 2.1: Soundness of Superposition Rules -/

/-- Soundness of the **equality resolution** inference rule (Section 2.1, `main.tex:222-233`):
from a universally valid disequation `t ≠ u` whose sides are unifiable, derive `False` in any
nonempty `L`-structure `M`. -/
theorem equalityResolution_sound {L : Language.{u, v}} {α : Type w} {β : Type w'}
    {M : Type*} [L.Structure M] [Nonempty M] {t u : L.Term α} {μ : α → L.Term β}
    (hne : (UnitClause.neq t u).Realize M) (hμ : IsUnifier μ t u) : False := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have heq : t.realize (fun a ↦ (μ a).realize (fun _ ↦ m)) =
      u.realize (fun a ↦ (μ a).realize (fun _ ↦ m)) :=
    hμ.realize_eq (fun _ ↦ m)
  exact (UnitClause.realize_neq_iff t u).mp hne (fun a ↦ (μ a).realize (fun _ ↦ m)) heq

/-- Unifiable-premise corollary of `equalityResolution_sound`. -/
theorem equalityResolution_sound_of_unifiable {L : Language.{u, v}} {α : Type w}
    {M : Type*} [L.Structure M] [Nonempty M] {t u : L.Term α}
    (hne : (UnitClause.neq t u).Realize M) (hu : Unifiable t u) : False := by
  rcases (unifiable_iff t u).mp hu with ⟨μ, hμ⟩
  exact equalityResolution_sound hne hμ

/-- Soundness of the **superposition** inference rule (Section 2.1, `main.tex:226-251`):
from `t = t'` (in variables `α₁`) and `s[u] ⋈ s'` (in disjoint variables `α₂`), unified via `μ`
on `t` and `u`, the conclusion `μ(s[t'] ⋈ s')` holds universally in `M`. -/
theorem superposition_sound {L : Language.{u, v}} {α₁ : Type w} {α₂ : Type w'} {β : Type z}
    {M : Type*} [L.Structure M] {e₁ : UnitEq L α₁} {sgn : EqSign}
    {c : TermContext L α₂} {u s' : L.Term α₂} {μ : α₁ ⊕ α₂ → L.Term β}
    (h₁ : e₁.Realize M) (h₂ : (UnitClause.ofSign sgn (c.fill u) s').Realize M)
    (hμ : IsUnifier μ (e₁.lhs.relabel Sum.inl) (u.relabel Sum.inr)) :
    (UnitClause.ofSign sgn
      (((c.relabel Sum.inr).fill (e₁.rhs.relabel Sum.inl)).subst μ)
      ((s'.relabel Sum.inr).subst μ)).Realize M := by
  rw [UnitClause.realize_iff]
  intro v
  let vAll : α₁ ⊕ α₂ → M := fun ab ↦ (μ ab).realize v
  let v₁ : α₁ → M := fun a ↦ vAll (Sum.inl a)
  let v₂ : α₂ → M := fun b ↦ vAll (Sum.inr b)
  have h₁v : e₁.lhs.realize v₁ = e₁.rhs.realize v₁ := (UnitEq.realize_iff e₁).mp h₁ v₁
  have hμ_val : e₁.lhs.realize v₁ = u.realize v₂ := by
    have h := hμ.realize_eq v
    simp only [Term.realize_relabel] at h
    exact h
  have hsub : (e₁.rhs.relabel Sum.inl).realize vAll = (u.relabel Sum.inr).realize vAll := by
    simp only [Term.realize_relabel]
    exact h₁v.symm.trans hμ_val
  have hfill :
      (((c.relabel Sum.inr).fill (e₁.rhs.relabel Sum.inl)).subst μ).realize v =
        (c.fill u).realize v₂ := by
    rw [Term.realize_subst]
    change ((c.relabel Sum.inr).fill (e₁.rhs.relabel Sum.inl)).realize vAll = (c.fill u).realize v₂
    rw [TermContext.realize_fill_congr vAll (c.relabel Sum.inr) hsub]
    rw [← TermContext.relabel_fill Sum.inr c u, Term.realize_relabel]
    rfl
  have hs' : ((s'.relabel Sum.inr).subst μ).realize v = s'.realize v₂ := by
    rw [Term.realize_subst, Term.realize_relabel]
    rfl
  have h₂v := (UnitClause.realize_iff _).mp h₂ v₂
  cases sgn with
  | pos =>
    simp only [UnitClause.ofSign_pos, UnitClause.realizeAt_eq] at h₂v ⊢
    rw [hfill, hs']
    exact h₂v
  | neg =>
    simp only [UnitClause.ofSign_neg, UnitClause.realizeAt_neq] at h₂v ⊢
    rw [hfill, hs']
    exact h₂v

/-- Soundness of **parallel superposition** (Section 2.1, `main.tex:279-294`):
replaces all marked subterms `u` simultaneously across both sides of `cL[u, …, u] ⋈ cR[u, …, u]`
by `t'` under a unifier `μ` of `t` and `u`. -/
theorem parallelSuperposition_sound {L : Language.{u, v}} {α₁ : Type w} {α₂ : Type w'}
    {β : Type z} {M : Type*} [L.Structure M] {e₁ : UnitEq L α₁} {sgn : EqSign}
    {cL cR : ParallelContext L α₂} {u : L.Term α₂} {μ : α₁ ⊕ α₂ → L.Term β}
    (h₁ : e₁.Realize M)
    (h₂ : (UnitClause.ofSign sgn (cL.fillAll u) (cR.fillAll u)).Realize M)
    (hμ : IsUnifier μ (e₁.lhs.relabel Sum.inl) (u.relabel Sum.inr)) :
    (UnitClause.ofSign sgn
      (((cL.relabel Sum.inr).fillAll (e₁.rhs.relabel Sum.inl)).subst μ)
      (((cR.relabel Sum.inr).fillAll (e₁.rhs.relabel Sum.inl)).subst μ)).Realize M := by
  rw [UnitClause.realize_iff]
  intro v
  let vAll : α₁ ⊕ α₂ → M := fun ab ↦ (μ ab).realize v
  let v₁ : α₁ → M := fun a ↦ vAll (Sum.inl a)
  let v₂ : α₂ → M := fun b ↦ vAll (Sum.inr b)
  have h₁v : e₁.lhs.realize v₁ = e₁.rhs.realize v₁ := (UnitEq.realize_iff e₁).mp h₁ v₁
  have hμ_val : e₁.lhs.realize v₁ = u.realize v₂ := by
    have h := hμ.realize_eq v
    simp only [Term.realize_relabel] at h
    exact h
  have hsub : (e₁.rhs.relabel Sum.inl).realize vAll = (u.relabel Sum.inr).realize vAll := by
    simp only [Term.realize_relabel]
    exact h₁v.symm.trans hμ_val
  have hfillL :
      (((cL.relabel Sum.inr).fillAll (e₁.rhs.relabel Sum.inl)).subst μ).realize v =
        (cL.fillAll u).realize v₂ := by
    rw [Term.realize_subst]
    change ((cL.relabel Sum.inr).fillAll (e₁.rhs.relabel Sum.inl)).realize vAll =
      (cL.fillAll u).realize v₂
    rw [ParallelContext.realize_fillAll_congr vAll (cL.relabel Sum.inr) hsub]
    rw [← ParallelContext.relabel_fillAll Sum.inr cL u, Term.realize_relabel]
    rfl
  have hfillR :
      (((cR.relabel Sum.inr).fillAll (e₁.rhs.relabel Sum.inl)).subst μ).realize v =
        (cR.fillAll u).realize v₂ := by
    rw [Term.realize_subst]
    change ((cR.relabel Sum.inr).fillAll (e₁.rhs.relabel Sum.inl)).realize vAll =
      (cR.fillAll u).realize v₂
    rw [ParallelContext.realize_fillAll_congr vAll (cR.relabel Sum.inr) hsub]
    rw [← ParallelContext.relabel_fillAll Sum.inr cR u, Term.realize_relabel]
    rfl
  have h₂v := (UnitClause.realize_iff _).mp h₂ v₂
  cases sgn with
  | pos =>
    simp only [UnitClause.ofSign_pos, UnitClause.realizeAt_eq] at h₂v ⊢
    rw [hfillL, hfillR]
    exact h₂v
  | neg =>
    simp only [UnitClause.ofSign_neg, UnitClause.realizeAt_neq] at h₂v ⊢
    rw [hfillL, hfillR]
    exact h₂v

/-! ### Linear Superposition Proofs -/

/-- A single unit-equality superposition inference step from a set of available clauses `P`,
allowing built-in symmetry of `=`/`≠` and disjoint variable renaming (Section 2.1). -/
inductive SupStep {L : Language.{u, v}} {α : Type w} (P : Set (UnitClause L α)) :
    UnitClause L α → Prop where
  /-- Equality resolution: from `t ≠ u ∈ P` with `t, u` unifiable, derive `⊥`. -/
  | eqRes {t u : L.Term α} (hmem : UnitClause.neq t u ∈ P) (hu : Unifiable t u) :
      SupStep P UnitClause.bot
  /-- Single-hole superposition (with optional orientation swap of either premise). -/
  | sup {t t' u s' : L.Term α} {sgn : EqSign} {c : TermContext L α}
      {μ : α ⊕ α → L.Term α}
      (h₁ : UnitClause.eq t t' ∈ P ∨ UnitClause.eq t' t ∈ P)
      (h₂ : UnitClause.ofSign sgn (c.fill u) s' ∈ P ∨ UnitClause.ofSign sgn s' (c.fill u) ∈ P)
      (hμ : IsUnifier μ (t.relabel Sum.inl) (u.relabel Sum.inr)) :
      SupStep P
        (UnitClause.ofSign sgn
          (((c.relabel Sum.inr).fill (t'.relabel Sum.inl)).subst μ)
          ((s'.relabel Sum.inr).subst μ))
  /-- Parallel superposition across both sides of a clause. -/
  | parSup {t t' u : L.Term α} {sgn : EqSign} {cL cR : ParallelContext L α}
      {μ : α ⊕ α → L.Term α}
      (h₁ : UnitClause.eq t t' ∈ P ∨ UnitClause.eq t' t ∈ P)
      (h₂ : UnitClause.ofSign sgn (cL.fillAll u) (cR.fillAll u) ∈ P)
      (hμ : IsUnifier μ (t.relabel Sum.inl) (u.relabel Sum.inr)) :
      SupStep P
        (UnitClause.ofSign sgn
          (((cL.relabel Sum.inr).fillAll (t'.relabel Sum.inl)).subst μ)
          (((cR.relabel Sum.inr).fillAll (t'.relabel Sum.inl)).subst μ))

/-- Every single `SupStep` preserves universal validity in any nonempty `L`-structure `M`. -/
theorem SupStep.sound {L : Language.{u, v}} {α : Type w} {M : Type*} [L.Structure M] [Nonempty M]
    {P : Set (UnitClause L α)} {c : UnitClause L α}
    (hP : ∀ cl ∈ P, cl.Realize M) (hstep : SupStep P c) : c.Realize M := by
  cases hstep with
  | eqRes hmem hu =>
    exact False.elim (equalityResolution_sound_of_unifiable (hP _ hmem) hu)
  | @sup t t' u s' sgn ctx μ h₁ h₂ hμ =>
    have he₁ : (UnitEq.mk t t').Realize M := by
      rcases h₁ with h | h
      · exact (UnitClause.realize_eq_iff t t').mp (hP _ h)
      · have hsw : (UnitEq.mk t t').swap.Realize M := by
          rw [UnitEq.swap_mk]
          exact (UnitClause.realize_eq_iff t' t).mp (hP _ h)
        exact (UnitEq.realize_swap_iff _).mp hsw
    have hc₂ : (UnitClause.ofSign sgn (ctx.fill u) s').Realize M := by
      rcases h₂ with h | h
      · exact hP _ h
      · have hsw : (UnitClause.ofSign sgn (ctx.fill u) s').swap.Realize M := by
          rw [UnitClause.swap_ofSign]
          exact hP _ h
        exact (UnitClause.realize_swap_iff _).mp hsw
    exact superposition_sound he₁ hc₂ hμ
  | @parSup t t' u sgn cL cR μ h₁ h₂ hμ =>
    have he₁ : (UnitEq.mk t t').Realize M := by
      rcases h₁ with h | h
      · exact (UnitClause.realize_eq_iff t t').mp (hP _ h)
      · have hsw : (UnitEq.mk t t').swap.Realize M := by
          rw [UnitEq.swap_mk]
          exact (UnitClause.realize_eq_iff t' t).mp (hP _ h)
        exact (UnitEq.realize_swap_iff _).mp hsw
    exact parallelSuperposition_sound he₁ (hP _ h₂) hμ

/-- A linear superposition proof `lines` from initial clause set `Ax` (input axioms and negated
conjecture): each clause in `lines` is derived in one `SupStep` from `Ax` and preceding lines
(Section 2.1, Example 3). The proof length is `lines.length`. -/
inductive SupProof {L : Language.{u, v}} {α : Type w} (Ax : Set (UnitClause L α)) :
    List (UnitClause L α) → Prop where
  /-- Empty derivation (0 inference steps). -/
  | nil : SupProof Ax []
  /-- Appending one clause derived by a `SupStep` from `Ax` and previously derived clauses. -/
  | snoc {lines : List (UnitClause L α)} {c : UnitClause L α}
      (hprev : SupProof Ax lines)
      (hstep : SupStep (Ax ∪ {cl | cl ∈ lines}) c) :
      SupProof Ax (lines ++ [c])

/-- Soundness of linear superposition proofs: every derived clause holds in any nonempty model
of `Ax`. -/
theorem SupProof.sound {L : Language.{u, v}} {α : Type w} {M : Type*} [L.Structure M] [Nonempty M]
    {Ax : Set (UnitClause L α)} {lines : List (UnitClause L α)}
    (hAx : ∀ cl ∈ Ax, cl.Realize M) (hpf : SupProof Ax lines) :
    ∀ cl ∈ lines, cl.Realize M := by
  induction hpf with
  | nil =>
    intro cl hcl
    simp at hcl
  | @snoc lines c _ hstep ih =>
    intro cl hcl
    simp only [List.mem_append, List.mem_singleton] at hcl
    rcases hcl with hmem | rfl
    · exact ih cl hmem
    · refine hstep.sound ?_
      intro d hd
      rcases hd with hA | hL
      · exact hAx d hA
      · exact ih d hL

/-- Refutational soundness: if a linear superposition proof from `Ax` derives `⊥`, then `Ax`
has no nonempty model `M`. -/
theorem SupProof.not_satisfiable {L : Language.{u, v}} {α : Type w} {M : Type*} [L.Structure M]
    [Nonempty M] {Ax : Set (UnitClause L α)} {lines : List (UnitClause L α)}
    (hpf : SupProof Ax lines) (hbot : UnitClause.bot ∈ lines) :
    ¬ (∀ cl ∈ Ax, cl.Realize M) := by
  intro hAx
  exact UnitClause.not_realize_bot (hpf.sound hAx UnitClause.bot hbot)

/-! ### Section 2.2: Twee Structured Equational Chain Proofs -/

/-- A single context-rewrite step `s ↦ t` justified by applying an equation in `Ax` (either
left-to-right or right-to-left) under a substitution inside a single-hole context (Section 2.2). -/
def EqRewriteStep {L : Language.{u, v}} {α : Type w}
    (Ax : Set (UnitEq L α)) (t₁ t₂ : L.Term α) : Prop :=
  ∃ (e : UnitEq L α) (c : TermContext L α) (σ : α → L.Term α),
    (e ∈ Ax ∨ e.swap ∈ Ax) ∧ t₁ = c.fill (e.lhs.subst σ) ∧ t₂ = c.fill (e.rhs.subst σ)

/-- Constructs a left-to-right `EqRewriteStep` from an equation `e ∈ Ax`. -/
theorem eqRewriteStep_of_mem {L : Language.{u, v}} {α : Type w}
    {Ax : Set (UnitEq L α)} {e : UnitEq L α} (he : e ∈ Ax)
    (c : TermContext L α) (σ : α → L.Term α) {t₁ t₂ : L.Term α}
    (h₁ : t₁ = c.fill (e.lhs.subst σ)) (h₂ : t₂ = c.fill (e.rhs.subst σ)) :
    EqRewriteStep Ax t₁ t₂ :=
  ⟨e, c, σ, Or.inl he, h₁, h₂⟩

/-- Constructs a right-to-left `EqRewriteStep` from an equation `e ∈ Ax`. -/
theorem eqRewriteStep_of_mem_symm {L : Language.{u, v}} {α : Type w}
    {Ax : Set (UnitEq L α)} {e : UnitEq L α} (he : e ∈ Ax)
    (c : TermContext L α) (σ : α → L.Term α) {t₁ t₂ : L.Term α}
    (h₁ : t₁ = c.fill (e.rhs.subst σ)) (h₂ : t₂ = c.fill (e.lhs.subst σ)) :
    EqRewriteStep Ax t₁ t₂ :=
  ⟨e.swap, c, σ, Or.inr (by rw [UnitEq.swap_swap]; exact he),
    by simpa only [UnitEq.swap_lhs] using h₁, by simpa only [UnitEq.swap_rhs] using h₂⟩

/-- Soundness of a single equational rewrite step. -/
theorem eqRewriteStep_sound {L : Language.{u, v}} {α : Type w} {M : Type*} [L.Structure M]
    {Ax : Set (UnitEq L α)} {t₁ t₂ : L.Term α}
    (hAx : UnitEq.RealizeSet M Ax) (hstep : EqRewriteStep Ax t₁ t₂) :
    (UnitEq.mk t₁ t₂).Realize M := by
  rcases hstep with ⟨e, c, σ, he, rfl, rfl⟩
  have hAx' := (UnitEq.realizeSet_iff Ax).mp hAx
  have heM : e.Realize M := by
    rcases he with h | h
    · exact hAx' e h
    · exact (UnitEq.realize_swap_iff e).mp (hAx' e.swap h)
  rw [UnitEq.realize_iff]
  intro v
  have hsub := (UnitEq.realize_iff _).mp (UnitEq.realize_of_subst (σ := σ) heM) v
  simp only [UnitEq.subst_lhs, UnitEq.subst_rhs] at hsub
  exact TermContext.realize_fill_congr v c hsub

/-- A Twee equality chain of exact length `n` between `t₁` and `t₂` over axioms `Ax`, built
directly on `Cslib`'s `Relation.RelatesInSteps` (Section 2.2). -/
def TweeChain {L : Language.{u, v}} {α : Type w}
    (Ax : Set (UnitEq L α)) (t₁ t₂ : L.Term α) (n : ℕ) : Prop :=
  Relation.RelatesInSteps (EqRewriteStep Ax) t₁ t₂ n

theorem tweeChain_refl {L : Language.{u, v}} {α : Type w}
    (Ax : Set (UnitEq L α)) (t : L.Term α) : TweeChain Ax t t 0 :=
  Relation.RelatesInSteps.refl t

theorem tweeChain_single {L : Language.{u, v}} {α : Type w}
    {Ax : Set (UnitEq L α)} {t₁ t₂ : L.Term α} (h : EqRewriteStep Ax t₁ t₂) :
    TweeChain Ax t₁ t₂ 1 :=
  Relation.RelatesInSteps.single h

theorem tweeChain_trans {L : Language.{u, v}} {α : Type w}
    {Ax : Set (UnitEq L α)} {t₁ t₂ t₃ : L.Term α} {n m : ℕ}
    (h₁ : TweeChain Ax t₁ t₂ n) (h₂ : TweeChain Ax t₂ t₃ m) :
    TweeChain Ax t₁ t₃ (n + m) :=
  Relation.RelatesInSteps.trans h₁ h₂

/-- Monotonicity of Twee equality chains under enlarging the axiom set. -/
theorem tweeChain_mono {L : Language.{u, v}} {α : Type w}
    {Ax₁ Ax₂ : Set (UnitEq L α)} {t₁ t₂ : L.Term α} {n : ℕ}
    (hsub : Ax₁ ⊆ Ax₂) (h : TweeChain Ax₁ t₁ t₂ n) : TweeChain Ax₂ t₁ t₂ n := by
  induction h with
  | refl => exact tweeChain_refl Ax₂ t₁
  | tail _ _ _ _ hstep ih =>
    rcases hstep with ⟨e, c, σ, he, rfl, rfl⟩
    exact Relation.RelatesInSteps.tail _ _ _ _ ih
      ⟨e, c, σ, he.imp (fun h ↦ hsub h) (fun h ↦ hsub h), rfl, rfl⟩

/-- Soundness of a Twee equality chain of any length `n`. -/
theorem tweeChain_sound {L : Language.{u, v}} {α : Type w} {M : Type*} [L.Structure M]
    {Ax : Set (UnitEq L α)} {t₁ t₂ : L.Term α} {n : ℕ}
    (hAx : UnitEq.RealizeSet M Ax) (hchain : TweeChain Ax t₁ t₂ n) :
    (UnitEq.mk t₁ t₂).Realize M := by
  induction hchain with
  | refl => exact UnitEq.realize_refl t₁
  | tail _ _ _ _ hstep ih =>
    rw [UnitEq.realize_iff]
    intro v
    exact ((UnitEq.realize_iff _).mp ih v).trans
      ((UnitEq.realize_iff _).mp (eqRewriteStep_sound hAx hstep) v)

/-- A structured Twee equational proof: a sequence of intermediate lemmas, each equipped with its
chain length, together with the goal equation and its chain length (Section 2.2, Example 4). -/
structure TweeProof (L : Language.{u, v}) (α : Type w) : Type (max u w) where
  /-- Intermediate lemmas paired with their equality-chain step counts. -/
  lemmas : List (UnitEq L α × ℕ)
  /-- Target goal equation. -/
  goal : UnitEq L α
  /-- Number of rewrite steps in the goal's equality chain. -/
  goalSteps : ℕ

namespace TweeProof

variable {L : Language.{u, v}} {α : Type w}

/-- Cumulative number of rewrite steps across all lemma chains and the goal chain
(Section 4, `main.tex:487-490`). -/
def length (p : TweeProof L α) : ℕ :=
  (p.lemmas.map Prod.snd).sum + p.goalSteps

/-- Validity of a sequence of intermediate lemmas in a Twee proof. -/
def ValidLemmas (Ax : Set (UnitEq L α)) : List (UnitEq L α × ℕ) → Prop
  | [] => True
  | (e, n) :: rest =>
      TweeChain Ax e.lhs e.rhs n ∧ ValidLemmas (Ax ∪ {e}) rest

/-- Validity of a Twee structured equational proof from axioms `Ax`. -/
def Valid (Ax : Set (UnitEq L α)) (p : TweeProof L α) : Prop :=
  ValidLemmas Ax p.lemmas ∧
    TweeChain (Ax ∪ {e | ∃ n, (e, n) ∈ p.lemmas}) p.goal.lhs p.goal.rhs p.goalSteps

private theorem validLemmas_sound {M : Type*} [L.Structure M]
    {Ax : Set (UnitEq L α)} {ls : List (UnitEq L α × ℕ)}
    (hAx : UnitEq.RealizeSet M Ax) (hv : ValidLemmas Ax ls) :
    UnitEq.RealizeSet M (Ax ∪ {e | ∃ n, (e, n) ∈ ls}) := by
  induction ls generalizing Ax with
  | nil =>
    rw [UnitEq.realizeSet_iff]
    intro e he
    rcases he with hA | ⟨_, hmem⟩
    · exact (UnitEq.realizeSet_iff Ax).mp hAx e hA
    · simp at hmem
  | cons hd rest ih =>
    rcases hd with ⟨e₀, n₀⟩
    rcases hv with ⟨hchain, hrest⟩
    have he₀ : e₀.Realize M := tweeChain_sound hAx hchain
    have hAx' : UnitEq.RealizeSet M (Ax ∪ {e₀}) := by
      rw [UnitEq.realizeSet_iff]
      intro e he
      rcases he with hA | rfl
      · exact (UnitEq.realizeSet_iff Ax).mp hAx e hA
      · exact he₀
    have hsub := (UnitEq.realizeSet_iff _).mp (ih hAx' hrest)
    rw [UnitEq.realizeSet_iff]
    intro e he
    rcases he with hA | ⟨n, hmem⟩
    · exact (UnitEq.realizeSet_iff Ax).mp hAx e hA
    · simp only [List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _⟩ | htail
      · exact he₀
      · exact hsub e (Or.inr ⟨n, htail⟩)

/-- Soundness of structured Twee equational chain proofs (Section 2.2). -/
theorem sound {M : Type*} [L.Structure M] {Ax : Set (UnitEq L α)} {p : TweeProof L α}
    (hAx : UnitEq.RealizeSet M Ax) (hv : p.Valid Ax) : p.goal.Realize M := by
  have hAll := validLemmas_sound hAx hv.1
  exact tweeChain_sound hAll hv.2

end TweeProof

/-! ### Section 3: Skolem Quantifier Semantics and Conversion to Direct Proofs -/

/-- Negative Skolem-eliminated semantics of a disequation `s ≠ t` in `L[[γ]].Term α`
(Section 3, `main.tex:386-389`): `∃ z : γ → M, ∀ v : α → M, s(z, v) ≠ t(z, v)`. -/
def SkolemNegRealize {L : Language.{u, v}} {γ : Type z} {α : Type w}
    (M : Type*) [L.Structure M] (s t : L[[γ]].Term α) : Prop :=
  ∃ z : γ → M, ∀ v : α → M,
    s.constantsToVars.realize (Sum.elim z v) ≠ t.constantsToVars.realize (Sum.elim z v)

/-- Positive direct semantics obtained by negating a Skolemized disequation `s ≠ t`
(Section 3, `main.tex:389-407`): `∀ z : γ → M, ∃ v : α → M, s(z, v) = t(z, v)`. -/
def SkolemPosRealize {L : Language.{u, v}} {γ : Type z} {α : Type w}
    (M : Type*) [L.Structure M] (s t : L[[γ]].Term α) : Prop :=
  ∀ z : γ → M, ∃ v : α → M,
    s.constantsToVars.realize (Sum.elim z v) = t.constantsToVars.realize (Sum.elim z v)

/-- Negating the Skolem-eliminated disequation flips quantifiers and eliminates double negation
(Section 3, `main.tex:406-407`). -/
theorem not_skolemNegRealize_iff {L : Language.{u, v}} {γ : Type z} {α : Type w}
    (M : Type*) [L.Structure M] (s t : L[[γ]].Term α) :
    ¬ SkolemNegRealize M s t ↔ SkolemPosRealize M s t := by
  unfold SkolemNegRealize SkolemPosRealize
  push Not
  rfl

/-- For a ground Skolemized negated conjecture (empty free-variable type `Empty`),
`SkolemPosRealize` coincides with universal validity of the original conjecture over `γ`. -/
theorem skolemPosRealize_empty_iff {L : Language.{u, v}} {γ : Type z}
    (M : Type*) [L.Structure M] (s t : L[[γ]].Term Empty) :
    SkolemPosRealize M s t ↔
      ∀ z : γ → M,
        s.constantsToVars.realize (Sum.elim z Empty.elim) =
          t.constantsToVars.realize (Sum.elim z Empty.elim) := by
  constructor
  · intro h z
    rcases h z with ⟨v, hv⟩
    have hv_eq : v = Empty.elim := funext (fun x ↦ x.elim)
    simpa only [hv_eq] using hv
  · intro h z
    exact ⟨Empty.elim, h z⟩

/-- Expansion of an `L`-structure `M` to `L[[γ]]` interpreting Skolem constants via `z : γ → M`. -/
@[instance_reducible]
private def withSkolemStruct {L : Language.{u, v}} {γ : Type z} {M : Type*}
    [L.Structure M] (z : γ → M) : L[[γ]].Structure M where
  funMap {n} f v :=
    match n, f with
    | _, Sum.inl f₀ => Structure.funMap f₀ v
    | 0, Sum.inr c => z c
    | _ + 1, Sum.inr c => c.elim
  RelMap {_} r v :=
    match r with
    | Sum.inl r₀ => Structure.RelMap r₀ v
    | Sum.inr r₀ => r₀.elim

private theorem realize_constantsToVars_withSkolem {L : Language.{u, v}} {γ : Type z} {α : Type w}
    {M : Type*} [L.Structure M] (z : γ → M) (v : α → M) (t : L[[γ]].Term α) :
    @Term.realize L[[γ]] M (withSkolemStruct z) α v t =
      t.constantsToVars.realize (Sum.elim z v) := by
  induction t with
  | var a => rfl
  | @func n f ts ih =>
    cases n with
    | zero =>
      cases f with
      | inl f₀ =>
        change Structure.funMap f₀ (fun i ↦ @Term.realize L[[γ]] M (withSkolemStruct z) α v (ts i))
          = Structure.funMap f₀ (fun i ↦ (ts i).constantsToVars.realize (Sum.elim z v))
        congr 1
        funext i
        exact ih i
      | inr c => rfl
    | succ m =>
      cases f with
      | inl f₀ =>
        change Structure.funMap f₀ (fun i ↦ @Term.realize L[[γ]] M (withSkolemStruct z) α v (ts i))
          = Structure.funMap f₀ (fun i ↦ (ts i).constantsToVars.realize (Sum.elim z v))
        congr 1
        funext i
        exact ih i
      | inr c => exact PEmpty.elim c

private theorem realize_onTerm_withSkolem {L : Language.{u, v}} {γ : Type z} {α : Type w}
    {M : Type*} [L.Structure M] (z : γ → M) (v : α → M) (t : L.Term α) :
    @Term.realize L[[γ]] M (withSkolemStruct z) α v ((L.lhomWithConstants γ).onTerm t) =
      t.realize v := by
  induction t with
  | var a => rfl
  | @func n f ts ih =>
    change Structure.funMap f
      (fun i ↦ @Term.realize L[[γ]] M (withSkolemStruct z) α v
        ((L.lhomWithConstants γ).onTerm (ts i))) =
      Structure.funMap f (fun i ↦ (ts i).realize v)
    congr 1
    funext i
    exact ih i

/-- Contrapositive of **superposition** on a disequation premise (Section 3, `main.tex:389-407`):
given a universal equation `e₁` over `L`, a context `c`, subterm `u`, and unifier `μ` of
`e₁.lhs` and `u` in `L[[γ]]`, the positive statement of `μ(c[e₁.rhs] = s')` implies the positive
statement of `c[u] = s'`. -/
theorem contrapositive_superposition_sound {L : Language.{u, v}} {γ : Type z}
    {α₁ : Type w} {α₂ : Type w'} {β : Type*}
    {M : Type*} [L.Structure M] {e₁ : UnitEq L α₁}
    {c : TermContext L[[γ]] α₂} {u s' : L[[γ]].Term α₂} {μ : α₁ ⊕ α₂ → L[[γ]].Term β}
    (h₁ : e₁.Realize M)
    (hμ : IsUnifier μ
      (((L.lhomWithConstants γ).onTerm e₁.lhs).relabel Sum.inl) (u.relabel Sum.inr))
    (hpos : SkolemPosRealize M
      (((c.relabel Sum.inr).fill (((L.lhomWithConstants γ).onTerm e₁.rhs).relabel Sum.inl)).subst μ)
      ((s'.relabel Sum.inr).subst μ)) :
    SkolemPosRealize M (c.fill u) s' := by
  intro z
  rcases hpos z with ⟨v, hv⟩
  let _ : L[[γ]].Structure M := withSkolemStruct z
  have h₁' : (UnitEq.mk ((L.lhomWithConstants γ).onTerm e₁.lhs)
      ((L.lhomWithConstants γ).onTerm e₁.rhs)).Realize M := by
    rw [UnitEq.realize_iff]
    intro w
    change @Term.realize L[[γ]] M (withSkolemStruct z) α₁ w _ =
      @Term.realize L[[γ]] M (withSkolemStruct z) α₁ w _
    rw [realize_onTerm_withSkolem, realize_onTerm_withSkolem]
    exact (UnitEq.realize_iff e₁).mp h₁ w
  by_contra hneg
  push Not at hneg
  have h₂ : (UnitClause.ofSign EqSign.neg (c.fill u) s').Realize M := by
    rw [UnitClause.realize_iff]
    intro w
    simp only [UnitClause.ofSign_neg, UnitClause.realizeAt_neq]
    change @Term.realize L[[γ]] M (withSkolemStruct z) α₂ w (c.fill u) ≠
      @Term.realize L[[γ]] M (withSkolemStruct z) α₂ w s'
    rw [realize_constantsToVars_withSkolem, realize_constantsToVars_withSkolem]
    exact hneg w
  have hconc := (UnitClause.realize_iff _).mp (superposition_sound (M := M) h₁' h₂ hμ) v
  simp only [UnitClause.ofSign_neg, UnitClause.realizeAt_neq] at hconc
  change @Term.realize L[[γ]] M (withSkolemStruct z) β v _ ≠
    @Term.realize L[[γ]] M (withSkolemStruct z) β v _ at hconc
  rw [realize_constantsToVars_withSkolem, realize_constantsToVars_withSkolem] at hconc
  exact hconc hv

/-- Contrapositive of **parallel superposition** on a disequation premise (Section 3). -/
theorem contrapositive_parallelSuperposition_sound {L : Language.{u, v}} {γ : Type z}
    {α₁ : Type w} {α₂ : Type w'} {β : Type*}
    {M : Type*} [L.Structure M] {e₁ : UnitEq L α₁}
    {cL cR : ParallelContext L[[γ]] α₂} {u : L[[γ]].Term α₂} {μ : α₁ ⊕ α₂ → L[[γ]].Term β}
    (h₁ : e₁.Realize M)
    (hμ : IsUnifier μ
      (((L.lhomWithConstants γ).onTerm e₁.lhs).relabel Sum.inl) (u.relabel Sum.inr))
    (hpos : SkolemPosRealize M
      (((cL.relabel Sum.inr).fillAll
        (((L.lhomWithConstants γ).onTerm e₁.rhs).relabel Sum.inl)).subst μ)
      (((cR.relabel Sum.inr).fillAll
        (((L.lhomWithConstants γ).onTerm e₁.rhs).relabel Sum.inl)).subst μ)) :
    SkolemPosRealize M (cL.fillAll u) (cR.fillAll u) := by
  intro z
  rcases hpos z with ⟨v, hv⟩
  let _ : L[[γ]].Structure M := withSkolemStruct z
  have h₁' : (UnitEq.mk ((L.lhomWithConstants γ).onTerm e₁.lhs)
      ((L.lhomWithConstants γ).onTerm e₁.rhs)).Realize M := by
    rw [UnitEq.realize_iff]
    intro w
    change @Term.realize L[[γ]] M (withSkolemStruct z) α₁ w _ =
      @Term.realize L[[γ]] M (withSkolemStruct z) α₁ w _
    rw [realize_onTerm_withSkolem, realize_onTerm_withSkolem]
    exact (UnitEq.realize_iff e₁).mp h₁ w
  by_contra hneg
  push Not at hneg
  have h₂ : (UnitClause.ofSign EqSign.neg (cL.fillAll u) (cR.fillAll u)).Realize M := by
    rw [UnitClause.realize_iff]
    intro w
    simp only [UnitClause.ofSign_neg, UnitClause.realizeAt_neq]
    change @Term.realize L[[γ]] M (withSkolemStruct z) α₂ w (cL.fillAll u) ≠
      @Term.realize L[[γ]] M (withSkolemStruct z) α₂ w (cR.fillAll u)
    rw [realize_constantsToVars_withSkolem, realize_constantsToVars_withSkolem]
    exact hneg w
  have hconc := (UnitClause.realize_iff _).mp (parallelSuperposition_sound (M := M) h₁' h₂ hμ) v
  simp only [UnitClause.ofSign_neg, UnitClause.realizeAt_neq] at hconc
  change @Term.realize L[[γ]] M (withSkolemStruct z) β v _ ≠
    @Term.realize L[[γ]] M (withSkolemStruct z) β v _ at hconc
  rw [realize_constantsToVars_withSkolem, realize_constantsToVars_withSkolem] at hconc
  exact hconc hv

/-- A single disequation-rewriting superposition step (standard or parallel, allowing swap of
the positive equation premise) transforming disequation `(lhs₁, rhs₁)` into `(lhs₂, rhs₂)`
in `L[[γ]]` (Section 3). -/
inductive DiseqSupStep {L : Language.{u, v}} {γ : Type z} {α : Type w}
    (Ax : Set (UnitEq L α)) :
    (L[[γ]].Term α × L[[γ]].Term α) → (L[[γ]].Term α × L[[γ]].Term α) → Prop where
  /-- Standard single-hole superposition into the left side of a disequation. -/
  | supLeft {e : UnitEq L α} {c : TermContext L[[γ]] α} {u s' : L[[γ]].Term α}
      {μ : α ⊕ α → L[[γ]].Term α}
      (he : e ∈ Ax ∨ e.swap ∈ Ax)
      (hμ : IsUnifier μ
        (((L.lhomWithConstants γ).onTerm e.lhs).relabel Sum.inl) (u.relabel Sum.inr)) :
      DiseqSupStep Ax (c.fill u, s')
        ((((c.relabel Sum.inr).fill (((L.lhomWithConstants γ).onTerm e.rhs).relabel Sum.inl)).subst
            μ),
          ((s'.relabel Sum.inr).subst μ))
  /-- Parallel superposition across both sides of a disequation. -/
  | parSup {e : UnitEq L α} {cL cR : ParallelContext L[[γ]] α} {u : L[[γ]].Term α}
      {μ : α ⊕ α → L[[γ]].Term α}
      (he : e ∈ Ax ∨ e.swap ∈ Ax)
      (hμ : IsUnifier μ
        (((L.lhomWithConstants γ).onTerm e.lhs).relabel Sum.inl) (u.relabel Sum.inr)) :
      DiseqSupStep Ax (cL.fillAll u, cR.fillAll u)
        ((((cL.relabel Sum.inr).fillAll
            (((L.lhomWithConstants γ).onTerm e.rhs).relabel Sum.inl)).subst μ),
         (((cR.relabel Sum.inr).fillAll
            (((L.lhomWithConstants γ).onTerm e.rhs).relabel Sum.inl)).subst μ))

/-- Each `DiseqSupStep` admits a sound contrapositive inference on `SkolemPosRealize`. -/
theorem DiseqSupStep.contrapositive {L : Language.{u, v}} {γ : Type z} {α : Type w}
    {M : Type*} [L.Structure M] {Ax : Set (UnitEq L α)}
    {p₁ p₂ : L[[γ]].Term α × L[[γ]].Term α}
    (hAx : UnitEq.RealizeSet M Ax) (hstep : DiseqSupStep Ax p₁ p₂)
    (hpos : SkolemPosRealize M p₂.1 p₂.2) :
    SkolemPosRealize M p₁.1 p₁.2 := by
  have hAx' := (UnitEq.realizeSet_iff Ax).mp hAx
  cases hstep with
  | @supLeft e c u s' μ he hμ =>
    have heM : e.Realize M := by
      rcases he with h | h
      · exact hAx' e h
      · exact (UnitEq.realize_swap_iff e).mp (hAx' e.swap h)
    exact contrapositive_superposition_sound heM hμ hpos
  | @parSup e cL cR u μ he hμ =>
    have heM : e.Realize M := by
      rcases he with h | h
      · exact hAx' e h
      · exact (UnitEq.realize_swap_iff e).mp (hAx' e.swap h)
    exact contrapositive_parallelSuperposition_sound heM hμ hpos

/-- A linear refutational superposition proof spine in `L[[γ]]` (Section 3):
- `posLemmas`: positive equations derived from `Ax` by positive superposition (each 1 step);
- `diseqSteps`: number of `DiseqSupStep`s from `startDiseq` to `endDiseq`;
- final equality resolution on `endDiseq` (`Unifiable endDiseq.1 endDiseq.2`), adding 1 step. -/
structure RefutationSpine (L : Language.{u, v}) (γ : Type z) (α : Type w) :
    Type (max u z w) where
  /-- Positive lemmas derived before or alongside the disequation spine. -/
  posLemmas : List (UnitEq L α)
  /-- Starting negated Skolemized conjecture `s₀ ≠ t₀`. -/
  startDiseq : L[[γ]].Term α × L[[γ]].Term α
  /-- Terminal disequation `s_k ≠ t_k` resolved by equality resolution. -/
  endDiseq : L[[γ]].Term α × L[[γ]].Term α
  /-- Number of disequation superposition steps from `startDiseq` to `endDiseq`. -/
  diseqSteps : ℕ

namespace RefutationSpine

variable {L : Language.{u, v}} {γ : Type z} {α : Type w}

/-- Total number of inference steps in the refutation proof (positive steps + disequation steps
+ 1 final equality-resolution step, Section 3, `main.tex:409-411`). -/
def length (r : RefutationSpine L γ α) : ℕ :=
  r.posLemmas.length + r.diseqSteps + 1

/-- Validity of positive lemma derivations from `Ax` using `SupStep`. -/
def ValidPosLemmas (Ax : Set (UnitEq L α)) : List (UnitEq L α) → Prop
  | [] => True
  | e :: rest =>
      SupStep ((fun eq ↦ UnitClause.eq eq.lhs eq.rhs) '' Ax) (UnitClause.eq e.lhs e.rhs) ∧
        ValidPosLemmas (Ax ∪ {e}) rest

/-- Validity of a `RefutationSpine` from positive axioms `Ax`. -/
def Valid (Ax : Set (UnitEq L α)) (r : RefutationSpine L γ α) : Prop :=
  ValidPosLemmas Ax r.posLemmas ∧
    Relation.RelatesInSteps (DiseqSupStep (Ax ∪ {e | e ∈ r.posLemmas}))
      r.startDiseq r.endDiseq r.diseqSteps ∧
    Unifiable r.endDiseq.1 r.endDiseq.2

private theorem validPosLemmas_sound {M : Type*} [L.Structure M] [Nonempty M]
    {Ax : Set (UnitEq L α)} {ls : List (UnitEq L α)}
    (hAx : UnitEq.RealizeSet M Ax) (hv : ValidPosLemmas Ax ls) :
    UnitEq.RealizeSet M (Ax ∪ {e | e ∈ ls}) := by
  induction ls generalizing Ax with
  | nil =>
    rw [UnitEq.realizeSet_iff]
    intro e he
    rcases he with hA | hmem
    · exact (UnitEq.realizeSet_iff Ax).mp hAx e hA
    · simp at hmem
  | cons e₀ rest ih =>
    rcases hv with ⟨hstep, hrest⟩
    have hP : ∀ cl ∈ (fun eq : UnitEq L α ↦ UnitClause.eq eq.lhs eq.rhs) '' Ax, cl.Realize M := by
      rintro _ ⟨e, he, rfl⟩
      exact (UnitClause.realize_eq_iff e.lhs e.rhs).mpr ((UnitEq.realizeSet_iff Ax).mp hAx e he)
    have he₀ : e₀.Realize M := (UnitClause.realize_eq_iff e₀.lhs e₀.rhs).mp (hstep.sound hP)
    have hAx' : UnitEq.RealizeSet M (Ax ∪ {e₀}) := by
      rw [UnitEq.realizeSet_iff]
      intro e he
      rcases he with hA | rfl
      · exact (UnitEq.realizeSet_iff Ax).mp hAx e hA
      · exact he₀
    have hsub := (UnitEq.realizeSet_iff _).mp (ih hAx' hrest)
    rw [UnitEq.realizeSet_iff]
    intro e he
    rcases he with hA | hmem
    · exact (UnitEq.realizeSet_iff Ax).mp hAx e hA
    · simp only [Set.mem_ofPred_eq, List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact he₀
      · exact hsub e (Or.inr htail)

end RefutationSpine

/-- A direct equational proof obtained by reversing a refutational superposition spine and
omitting the terminal equality-resolution step (Section 3, `main.tex:386-431`). -/
structure DirectProof (L : Language.{u, v}) (γ : Type z) (α : Type w) :
    Type (max u z w) where
  /-- Positive lemmas derived directly from the axioms. -/
  posLemmas : List (UnitEq L α)
  /-- Base tautology endpoint `(s_k, t_k)` (where `s_k` and `t_k` are unifiable). -/
  baseTautology : L[[γ]].Term α × L[[γ]].Term α
  /-- Target positive goal `(s₀, t₀)`. -/
  goal : L[[γ]].Term α × L[[γ]].Term α
  /-- Number of contrapositive positive steps from `baseTautology` to `goal`. -/
  directSteps : ℕ

namespace DirectProof

variable {L : Language.{u, v}} {γ : Type z} {α : Type w}

/-- Length of a direct proof: positive steps plus contrapositive steps, omitting equality
resolution (Section 3, `main.tex:409-411`; Section 4, `main.tex:485-490`). -/
def length (d : DirectProof L γ α) : ℕ :=
  d.posLemmas.length + d.directSteps

/-- Validity of a `DirectProof` from positive axioms `Ax`. -/
def Valid (Ax : Set (UnitEq L α)) (d : DirectProof L γ α) : Prop :=
  RefutationSpine.ValidPosLemmas Ax d.posLemmas ∧
    Unifiable d.baseTautology.1 d.baseTautology.2 ∧
    Relation.RelatesInSteps (fun p₂ p₁ ↦ DiseqSupStep (Ax ∪ {e | e ∈ d.posLemmas}) p₁ p₂)
      d.baseTautology d.goal d.directSteps

private theorem sound_aux {M : Type*} [L.Structure M]
    {Ax : Set (UnitEq L α)} (hAx : UnitEq.RealizeSet M Ax)
    {base target : L[[γ]].Term α × L[[γ]].Term α} {n : ℕ}
    (hbase : SkolemPosRealize M base.1 base.2)
    (hsteps : Relation.RelatesInSteps (fun p₂ p₁ ↦ DiseqSupStep Ax p₁ p₂) base target n) :
    SkolemPosRealize M target.1 target.2 := by
  induction hsteps with
  | refl => exact hbase
  | tail _ _ _ _ hstep ih =>
    exact hstep.contrapositive hAx ih

/-- Soundness of a `DirectProof`: derives `SkolemPosRealize M d.goal.1 d.goal.2` in every
nonempty `L`-structure `M` satisfying `Ax`. -/
theorem sound {M : Type*} [L.Structure M] [Nonempty M]
    {Ax : Set (UnitEq L α)} {d : DirectProof L γ α}
    (hAx : UnitEq.RealizeSet M Ax) (hv : d.Valid Ax) :
    SkolemPosRealize M d.goal.1 d.goal.2 := by
  rcases hv with ⟨hpos, hunif, hsteps⟩
  have hAll : UnitEq.RealizeSet M (Ax ∪ {e | e ∈ d.posLemmas}) :=
    RefutationSpine.validPosLemmas_sound hAx hpos
  have hbase : SkolemPosRealize M d.baseTautology.1 d.baseTautology.2 := by
    rcases (unifiable_iff _ _).mp hunif with ⟨μ, hμ⟩
    intro z
    obtain ⟨m⟩ := ‹Nonempty M›
    refine ⟨fun a ↦ ((μ a).constantsToVars.realize (Sum.elim z (fun _ ↦ m))), ?_⟩
    let _ : L[[γ]].Structure M := withSkolemStruct z
    have hμz := hμ.realize_eq (M := M) (fun _ : α ↦ m)
    rw [← realize_constantsToVars_withSkolem, ← realize_constantsToVars_withSkolem]
    have hfun : (fun a ↦ @Term.realize L[[γ]] M (withSkolemStruct z) α (fun _ ↦ m) (μ a)) =
        (fun a ↦ (μ a).constantsToVars.realize (Sum.elim z (fun _ ↦ m))) := by
      funext a
      exact realize_constantsToVars_withSkolem z (fun _ ↦ m) (μ a)
    simpa only [hfun] using hμz
  exact sound_aux hAll hbase hsteps

end DirectProof

private theorem relatesInSteps_reverse {β : Type*} {r : β → β → Prop} {a b : β} {n : ℕ}
    (h : Relation.RelatesInSteps r a b n) :
    Relation.RelatesInSteps (fun x y ↦ r y x) b a n := by
  induction h with
  | refl => exact Relation.RelatesInSteps.refl a
  | tail _ _ _ _ hstep ih => exact Relation.RelatesInSteps.head _ _ _ _ hstep ih

/-- Converts a refutational superposition proof spine into a direct equational proof by
reversing the disequation chain via contrapositives and dropping equality resolution
(Section 3, `main.tex:386-412`). -/
def toDirectProof {L : Language.{u, v}} {γ : Type z} {α : Type w}
    (r : RefutationSpine L γ α) : DirectProof L γ α where
  posLemmas := r.posLemmas
  baseTautology := r.endDiseq
  goal := r.startDiseq
  directSteps := r.diseqSteps

/-- Conversion preserves validity: every valid refutational spine converts to a valid direct
proof (Section 3). -/
theorem toDirectProof_valid {L : Language.{u, v}} {γ : Type z} {α : Type w}
    {Ax : Set (UnitEq L α)} {r : RefutationSpine L γ α} (hr : r.Valid Ax) :
    (toDirectProof r).Valid Ax :=
  ⟨hr.1, hr.2.2, relatesInSteps_reverse hr.2.1⟩

/-- Soundness of refutation-to-direct conversion (Section 3): any valid refutational spine yields
a direct proof of `SkolemPosRealize M r.startDiseq.1 r.startDiseq.2`. -/
theorem toDirectProof_sound {L : Language.{u, v}} {γ : Type z} {α : Type w}
    {M : Type*} [L.Structure M] [Nonempty M]
    {Ax : Set (UnitEq L α)} {r : RefutationSpine L γ α}
    (hAx : UnitEq.RealizeSet M Ax) (hr : r.Valid Ax) :
    SkolemPosRealize M r.startDiseq.1 r.startDiseq.2 :=
  DirectProof.sound hAx (toDirectProof_valid hr)

/-- Omitting the terminal equality-resolution step reduces proof length by exactly 1
(Section 3, `main.tex:409-411`). -/
theorem toDirectProof_length {L : Language.{u, v}} {γ : Type z} {α : Type w}
    (r : RefutationSpine L γ α) :
    (toDirectProof r).length + 1 = r.length := by
  rfl

/-! ### Private Helpers for Concrete Term Rewriting in Examples -/

private theorem const_relabel {L : Language.{u, v}} {α β : Type*} (c : L.Constants) (g : α → β) :
    c.term.relabel g = c.term := by
  simp only [Constants.term, Term.relabel]
  congr 1
  funext i
  exact Fin.elim0 i

private theorem const_subst {L : Language.{u, v}} {α β : Type*}
    (c : L.Constants) (σ : α → L.Term β) :
    c.term.subst σ = c.term := by
  simp only [Constants.term, Term.subst]
  congr 1
  funext i
  exact Fin.elim0 i

private theorem const_onTerm {L L' : Language.{u, v}} {α : Type*}
    (φ : L →ᴸ L') (c : L.Constants) :
    φ.onTerm (c.term : L.Term α) = Constants.term (φ.onFunction c) := by
  simp only [Constants.term, LHom.onTerm]
  congr 1
  funext i
  exact Fin.elim0 i

private theorem apply₁_relabel {L : Language.{u, v}} {α β : Type*}
    (f : L.Functions 1) (t : L.Term α) (g : α → β) :
    (f.apply₁ t).relabel g = f.apply₁ (t.relabel g) := by
  simp only [Functions.apply₁, Term.relabel]
  congr 1
  funext i
  fin_cases i
  rfl

private theorem apply₁_subst {L : Language.{u, v}} {α β : Type*}
    (f : L.Functions 1) (t : L.Term α) (σ : α → L.Term β) :
    (f.apply₁ t).subst σ = f.apply₁ (t.subst σ) := by
  simp only [Functions.apply₁, Term.subst]
  congr 1
  funext i
  fin_cases i
  rfl

private theorem apply₁_onTerm {L L' : Language.{u, v}} {α : Type*}
    (φ : L →ᴸ L') (f : L.Functions 1) (t : L.Term α) :
    φ.onTerm (f.apply₁ t) = (φ.onFunction f).apply₁ (φ.onTerm t) := by
  simp only [Functions.apply₁, LHom.onTerm]
  congr 1
  funext i
  fin_cases i
  rfl

private theorem apply₂_relabel {L : Language.{u, v}} {α β : Type*}
    (f : L.Functions 2) (t₁ t₂ : L.Term α) (g : α → β) :
    (f.apply₂ t₁ t₂).relabel g = f.apply₂ (t₁.relabel g) (t₂.relabel g) := by
  simp only [Functions.apply₂, Term.relabel]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem apply₂_subst {L : Language.{u, v}} {α β : Type*}
    (f : L.Functions 2) (t₁ t₂ : L.Term α) (σ : α → L.Term β) :
    (f.apply₂ t₁ t₂).subst σ = f.apply₂ (t₁.subst σ) (t₂.subst σ) := by
  simp only [Functions.apply₂, Term.subst]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem apply₂_onTerm {L L' : Language.{u, v}} {α : Type*}
    (φ : L →ᴸ L') (f : L.Functions 2) (t₁ t₂ : L.Term α) :
    φ.onTerm (f.apply₂ t₁ t₂) = (φ.onFunction f).apply₂ (φ.onTerm t₁) (φ.onTerm t₂) := by
  simp only [Functions.apply₂, LHom.onTerm]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem apply₁_inj {L : Language.{u, v}} {α : Type*}
    {f : L.Functions 1} {t₁ t₂ : L.Term α} (h : f.apply₁ t₁ = f.apply₁ t₂) : t₁ = t₂ := by
  injection h with _ _ hts
  exact congrFun hts 0

private theorem relabel_ofTerm_fillAll {L : Language.{u, v}} {α β : Type*}
    (g : α → β) (t : L.Term α) (u : L.Term β) :
    ((ParallelContext.ofTerm t).relabel g).fillAll u = t.relabel g := by
  induction t with
  | var a =>
    simp only [ParallelContext.ofTerm_var, ParallelContext.relabel_var,
      ParallelContext.fillAll_var, Term.relabel]
  | func f ts ih =>
    simp only [ParallelContext.ofTerm_func, ParallelContext.relabel_func,
      ParallelContext.fillAll_func, Term.relabel]
    congr 1
    funext i
    exact ih i

/-! ### Concrete Examples from Sections 2 and 3 -/

/-- Unary function symbols `{f, g}` for Example 1 (`main.tex:253-277`). -/
inductive Ex1Sym : Type where
  /-- Unary symbol `f`. -/
  | f
  /-- Unary symbol `g`. -/
  | g
  deriving DecidableEq

/-- Unary signature with two function symbols `f, g` for Example 1 (`main.tex:253-277`). -/
@[expose]
def ex1Language : Language.{0, 0} where
  Functions
    | 1 => Ex1Sym
    | _ => PEmpty
  Relations _ := PEmpty

/-- Function symbol `f` in `ex1Language`. -/
@[expose]
def ex1F : ex1Language.Functions 1 := Ex1Sym.f

/-- Function symbol `g` in `ex1Language`. -/
@[expose]
def ex1G : ex1Language.Functions 1 := Ex1Sym.g

/-- **Example 1** (`main.tex:253-277`): self-superposition of `f(f(x)) = g(x)` with a renamed copy
`f(f(x')) = g(x')` via the MGU `μ = {x' ↦ f(x)}` derives `f(g(x)) = g(f(x))` in one step. -/
theorem example1_selfSuperposition :
    let e : UnitEq ex1Language Unit :=
      ⟨ex1F.apply₁ (ex1F.apply₁ (Term.var ())), ex1G.apply₁ (Term.var ())⟩
    let μ : Unit ⊕ Unit → ex1Language.Term Unit :=
      Sum.elim (fun _ ↦ Term.var ()) (fun _ ↦ ex1F.apply₁ (Term.var ()))
    IsMGU μ (e.lhs.relabel Sum.inl) ((ex1F.apply₁ (Term.var ())).relabel Sum.inr) ∧
      SupStep {UnitClause.eq e.lhs e.rhs}
        (UnitClause.eq (ex1F.apply₁ (ex1G.apply₁ (Term.var ())))
          (ex1G.apply₁ (ex1F.apply₁ (Term.var ())))) := by
  intro e μ
  have hμ : IsUnifier μ (e.lhs.relabel Sum.inl) ((ex1F.apply₁ (Term.var ())).relabel Sum.inr) := by
    rw [isUnifier_iff]
    simp only [e, apply₁_relabel, apply₁_subst, Term.relabel, Term.subst, μ, Sum.elim_inl,
      Sum.elim_inr]
  constructor
  · rw [isMGU_iff]
    refine ⟨hμ, fun σ hσ ↦ ⟨fun _ ↦ σ (Sum.inl ()), ?_⟩⟩
    intro x
    rcases x with ⟨⟩ | ⟨⟩
    · rfl
    · rw [isUnifier_iff] at hσ
      simp only [e, apply₁_relabel, apply₁_subst, Term.relabel, Term.subst] at hσ
      have harg : ex1F.apply₁ (σ (Sum.inl ())) = σ (Sum.inr ()) := apply₁_inj hσ
      simpa only [μ, Sum.elim_inr, apply₁_subst, Term.subst] using harg.symm
  · let ctx : TermContext ex1Language Unit :=
      TermContext.func ex1F 0 TermContext.hole ![Term.var ()]
    have hstep := SupStep.sup
      (P := {UnitClause.eq e.lhs e.rhs})
      (t := e.lhs) (t' := e.rhs) (u := ex1F.apply₁ (Term.var ()))
      (s' := ex1G.apply₁ (Term.var ())) (sgn := EqSign.pos) (c := ctx) (μ := μ)
      (Or.inl (Set.mem_singleton _))
      (Or.inl (by
        have hfill : ctx.fill (ex1F.apply₁ (Term.var ())) = e.lhs := by
          simp only [ctx, e, TermContext.fill_func, TermContext.fill_hole, Functions.apply₁]
          congr 1
          funext i
          fin_cases i
          rfl
        rw [UnitClause.ofSign_pos, hfill]
        exact Set.mem_singleton _))
      hμ
    have hconc :
        UnitClause.ofSign EqSign.pos
          (((ctx.relabel Sum.inr).fill (e.rhs.relabel Sum.inl)).subst μ)
          ((ex1G.apply₁ (Term.var ())).relabel Sum.inr |>.subst μ) =
        UnitClause.eq (ex1F.apply₁ (ex1G.apply₁ (Term.var ())))
          (ex1G.apply₁ (ex1F.apply₁ (Term.var ()))) := by
      have hlhs :
          (((ctx.relabel Sum.inr).fill (e.rhs.relabel Sum.inl)).subst μ) =
            ex1F.apply₁ (ex1G.apply₁ (Term.var ())) := by
        simp only [ctx, e, TermContext.relabel_func, TermContext.relabel_hole,
          TermContext.fill_func, TermContext.fill_hole, Functions.apply₁, Term.subst]
        congr 1
        funext i
        fin_cases i
        change ((ex1G.apply₁ (Term.var ())).relabel Sum.inl).subst μ = ex1G.apply₁ (Term.var ())
        simp only [apply₁_relabel, apply₁_subst, Term.relabel, Term.subst, μ, Sum.elim_inl]
      have hrhs :
          ((ex1G.apply₁ (Term.var ())).relabel Sum.inr).subst μ =
            ex1G.apply₁ (ex1F.apply₁ (Term.var ())) := by
        simp only [apply₁_relabel, apply₁_subst, Term.relabel, Term.subst, μ, Sum.elim_inr]
      rw [UnitClause.ofSign_pos, hlhs, hrhs]
    rwa [← hconc]

/-- Semantic corollary of Example 1 (`main.tex:253-277`) for arbitrary functions `f, g : α → α`. -/
theorem example1_semantic {α : Type*} (f g : α → α) (h : ∀ x, f (f x) = g x) :
    ∀ x, f (g x) = g (f x) := by
  intro x
  rw [← h x, h (f x)]

/-- Constant symbols `{a, b}` for Examples 2–5. -/
inductive ConstAB : Type where
  /-- Constant symbol `a`. -/
  | a
  /-- Constant symbol `b`. -/
  | b
  deriving DecidableEq

/-- Single function symbol wrapper for arity-specific example signatures. -/
inductive SingleSym : Type where
  /-- The unique function symbol of its arity in the example signature. -/
  | sym
  deriving DecidableEq

/-- Signature for Example 2 (`main.tex:279-294`): constants `a, b` and ternary `h`. -/
@[expose]
def ex2Language : Language.{0, 0} where
  Functions
    | 0 => ConstAB
    | 3 => SingleSym
    | _ => PEmpty
  Relations _ := PEmpty

/-- Constant `a` in `ex2Language`. -/
@[expose]
def ex2A : ex2Language.Constants := ConstAB.a

/-- Constant `b` in `ex2Language`. -/
@[expose]
def ex2B : ex2Language.Constants := ConstAB.b

/-- Ternary function symbol `h` in `ex2Language`. -/
@[expose]
def ex2H : ex2Language.Functions 3 := SingleSym.sym

/-- **Example 2** (`main.tex:279-294`): parallel superposition from `b = a` and
`h(b, a, b) ≠ h(a, b, a)` derives `h(a, a, a) ≠ h(a, a, a)` in a single parallel step. -/
theorem example2_parallelSuperposition :
    let ta : ex2Language.Term Empty := ex2A.term
    let tb : ex2Language.Term Empty := ex2B.term
    let h3 (x y z : ex2Language.Term Empty) : ex2Language.Term Empty :=
      Term.func ex2H ![x, y, z]
    SupStep {UnitClause.eq tb ta, UnitClause.neq (h3 tb ta tb) (h3 ta tb ta)}
      (UnitClause.neq (h3 ta ta ta) (h3 ta ta ta)) := by
  intro ta tb h3
  let cL : ParallelContext ex2Language Empty :=
    ParallelContext.func ex2H ![.hole, ParallelContext.ofTerm ta, .hole]
  let cR : ParallelContext ex2Language Empty :=
    ParallelContext.func ex2H ![ParallelContext.ofTerm ta, .hole, ParallelContext.ofTerm ta]
  let μ : Empty ⊕ Empty → ex2Language.Term Empty := Sum.elim Empty.elim Empty.elim
  have hμ : IsUnifier μ (tb.relabel Sum.inl) (tb.relabel Sum.inr) := by
    rw [isUnifier_iff, const_relabel, const_relabel]
  have hfillL : cL.fillAll tb = h3 tb ta tb := by
    simp only [cL, h3, ParallelContext.fillAll_func]
    congr 1
    funext i
    fin_cases i <;> simp
  have hfillR : cR.fillAll tb = h3 ta tb ta := by
    simp only [cR, h3, ParallelContext.fillAll_func]
    congr 1
    funext i
    fin_cases i <;> simp
  have hstep := SupStep.parSup
    (P := {UnitClause.eq tb ta, UnitClause.neq (h3 tb ta tb) (h3 ta tb ta)})
    (t := tb) (t' := ta) (u := tb) (sgn := EqSign.neg) (cL := cL) (cR := cR) (μ := μ)
    (Or.inl (Set.mem_insert _ _))
    (by
      rw [UnitClause.ofSign_neg, hfillL, hfillR]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    hμ
  have hta :
      ((ParallelContext.ofTerm ta).relabel Sum.inr).fillAll (ta.relabel Sum.inl) =
        ta.relabel Sum.inr :=
    relabel_ofTerm_fillAll Sum.inr ta (ta.relabel Sum.inl)
  have hconcL :
      (((cL.relabel Sum.inr).fillAll (ta.relabel Sum.inl)).subst μ) = h3 ta ta ta := by
    simp only [cL, h3, ParallelContext.relabel_func, ParallelContext.fillAll_func, Term.subst]
    congr 1
    funext i
    fin_cases i
    · change ((ParallelContext.hole.relabel Sum.inr).fillAll (ta.relabel Sum.inl)).subst μ = ta
      rw [ParallelContext.relabel_hole, ParallelContext.fillAll_hole, const_relabel, const_subst]
    · change (((ParallelContext.ofTerm ta).relabel Sum.inr).fillAll
        (ta.relabel Sum.inl)).subst μ = ta
      rw [hta, const_relabel, const_subst]
    · change ((ParallelContext.hole.relabel Sum.inr).fillAll (ta.relabel Sum.inl)).subst μ = ta
      rw [ParallelContext.relabel_hole, ParallelContext.fillAll_hole, const_relabel, const_subst]
  have hconcR :
      (((cR.relabel Sum.inr).fillAll (ta.relabel Sum.inl)).subst μ) = h3 ta ta ta := by
    simp only [cR, h3, ParallelContext.relabel_func, ParallelContext.fillAll_func, Term.subst]
    congr 1
    funext i
    fin_cases i
    · change (((ParallelContext.ofTerm ta).relabel Sum.inr).fillAll
        (ta.relabel Sum.inl)).subst μ = ta
      rw [hta, const_relabel, const_subst]
    · change ((ParallelContext.hole.relabel Sum.inr).fillAll (ta.relabel Sum.inl)).subst μ = ta
      rw [ParallelContext.relabel_hole, ParallelContext.fillAll_hole, const_relabel, const_subst]
    · change (((ParallelContext.ofTerm ta).relabel Sum.inr).fillAll
        (ta.relabel Sum.inl)).subst μ = ta
      rw [hta, const_relabel, const_subst]
  rw [UnitClause.ofSign_neg, hconcL, hconcR] at hstep
  exact hstep

/-- Signature for Examples 3, 4, and 5 (`ex:sup-proof`, `ex:twee`, `ex:vampire-direct`):
constants `a, b`, unary `f`, and binary `h`. -/
@[expose]
def ex3Language : Language.{0, 0} where
  Functions
    | 0 => ConstAB
    | 1 => SingleSym
    | 2 => SingleSym
    | _ => PEmpty
  Relations _ := PEmpty

/-- Constant `a` in `ex3Language`. -/
@[expose]
def ex3A : ex3Language.Constants := ConstAB.a

/-- Constant `b` in `ex3Language`. -/
@[expose]
def ex3B : ex3Language.Constants := ConstAB.b

/-- Unary function symbol `f` in `ex3Language`. -/
@[expose]
def ex3F : ex3Language.Functions 1 := SingleSym.sym

/-- Binary function symbol `h` in `ex3Language`. -/
@[expose]
def ex3H : ex3Language.Functions 2 := SingleSym.sym

/-- Axioms `{a = b, f(x) = x}` of Examples 3–5 (`main.tex:305-308`). -/
def ex3Axioms : Set (UnitEq ex3Language Unit) :=
  {⟨ex3A.term, ex3B.term⟩, ⟨ex3F.apply₁ (Term.var ()), Term.var ()⟩}

/-- Goal `h(f(b), a) = h(a, f(b))` of Examples 3–5 (`main.tex:309, 360, 426`). -/
def ex3Goal : UnitEq ex3Language Unit :=
  ⟨ex3H.apply₂ (ex3F.apply₁ ex3B.term) ex3A.term,
   ex3H.apply₂ ex3A.term (ex3F.apply₁ ex3B.term)⟩

/-- **Example 3** (`ex:sup-proof`, `main.tex:299-320`): 3-step refutational superposition proof
deriving `⊥` from `a = b`, `f(x) = x`, and `h(f(b), a) ≠ h(a, f(b))` using two parallel
superposition steps and one equality resolution step. -/
def example3_refutationSpine : RefutationSpine ex3Language Empty Unit where
  posLemmas := []
  startDiseq :=
    ((ex3Language.lhomWithConstants Empty).onTerm ex3Goal.lhs,
     (ex3Language.lhomWithConstants Empty).onTerm ex3Goal.rhs)
  endDiseq :=
    ((ex3Language.lhomWithConstants Empty).onTerm (ex3H.apply₂ ex3A.term ex3A.term),
     (ex3Language.lhomWithConstants Empty).onTerm (ex3H.apply₂ ex3A.term ex3A.term))
  diseqSteps := 2

theorem example3_refutationSpine_length : example3_refutationSpine.length = 3 := by
  rfl

theorem example3_refutationSpine_valid :
    example3_refutationSpine.Valid ex3Axioms := by
  let L' := ex3Language[[Empty]]
  let φ := ex3Language.lhomWithConstants Empty
  let cA : L'.Constants := φ.onFunction ex3A
  let cB : L'.Constants := φ.onFunction ex3B
  let fF : L'.Functions 1 := φ.onFunction ex3F
  let fH : L'.Functions 2 := φ.onFunction ex3H
  let ta : L'.Term Unit := cA.term
  let tb : L'.Term Unit := cB.term
  refine ⟨trivial, ?_, (unifiable_iff _ _).mpr ⟨Term.var, (isUnifier_iff _ _ _).mpr rfl⟩⟩
  have hstart : example3_refutationSpine.startDiseq =
      (fH.apply₂ (fF.apply₁ tb) ta, fH.apply₂ ta (fF.apply₁ tb)) := by
    simp only [example3_refutationSpine, ex3Goal, apply₂_onTerm, apply₁_onTerm, const_onTerm,
      φ, fH, fF, ta, tb, cA, cB]
  have hend : example3_refutationSpine.endDiseq = (fH.apply₂ ta ta, fH.apply₂ ta ta) := by
    simp only [example3_refutationSpine, apply₂_onTerm, const_onTerm, φ, fH, ta, cA]
  rw [hstart, hend]
  let cL : ParallelContext L' Unit :=
    ParallelContext.func fH ![.hole, ParallelContext.ofTerm ta]
  let cR : ParallelContext L' Unit :=
    ParallelContext.func fH ![ParallelContext.ofTerm ta, .hole]
  have hfillL (u : L'.Term Unit) : cL.fillAll u = fH.apply₂ u ta := by
    simp only [cL, ParallelContext.fillAll_func, Functions.apply₂]
    congr 1
    funext i
    fin_cases i <;> simp
  have hfillR (u : L'.Term Unit) : cR.fillAll u = fH.apply₂ ta u := by
    simp only [cR, ParallelContext.fillAll_func, Functions.apply₂]
    congr 1
    funext i
    fin_cases i <;> simp
  have hdst (t' : L'.Term (Unit ⊕ Unit)) (μ : Unit ⊕ Unit → L'.Term Unit) :
      ((((cL.relabel Sum.inr).fillAll t').subst μ),
       (((cR.relabel Sum.inr).fillAll t').subst μ)) =
      (fH.apply₂ (t'.subst μ) ta, fH.apply₂ ta (t'.subst μ)) := by
    have hta : ((ParallelContext.ofTerm ta).relabel Sum.inr).fillAll t' = ta.relabel Sum.inr :=
      relabel_ofTerm_fillAll Sum.inr ta t'
    congr 1
    · simp only [cL, ParallelContext.relabel_func, ParallelContext.fillAll_func, Functions.apply₂,
        Term.subst]
      congr 1
      funext i
      fin_cases i
      · change ((ParallelContext.hole.relabel Sum.inr).fillAll t').subst μ = t'.subst μ
        rw [ParallelContext.relabel_hole, ParallelContext.fillAll_hole]
      · change (((ParallelContext.ofTerm ta).relabel Sum.inr).fillAll t').subst μ = ta
        rw [hta, const_relabel, const_subst]
    · simp only [cR, ParallelContext.relabel_func, ParallelContext.fillAll_func, Functions.apply₂,
        Term.subst]
      congr 1
      funext i
      fin_cases i
      · change (((ParallelContext.ofTerm ta).relabel Sum.inr).fillAll t').subst μ = ta
        rw [hta, const_relabel, const_subst]
      · change ((ParallelContext.hole.relabel Sum.inr).fillAll t').subst μ = t'.subst μ
        rw [ParallelContext.relabel_hole, ParallelContext.fillAll_hole]
  -- Step 4: parallel superposition from f(x) = x and h(f(b), a) ≠ h(a, f(b))
  have hstep4 : DiseqSupStep (ex3Axioms ∪ {e | e ∈ ([] : List (UnitEq ex3Language Unit))})
      (fH.apply₂ (fF.apply₁ tb) ta, fH.apply₂ ta (fF.apply₁ tb))
      (fH.apply₂ tb ta, fH.apply₂ ta tb) := by
    let μ : Unit ⊕ Unit → L'.Term Unit := Sum.elim (fun _ ↦ tb) (fun _ ↦ Term.var ())
    have hμ : IsUnifier μ
        ((φ.onTerm (ex3F.apply₁ (Term.var ()))).relabel Sum.inl)
        ((fF.apply₁ tb).relabel Sum.inr) := by
      rw [isUnifier_iff, apply₁_onTerm, apply₁_relabel, apply₁_relabel, apply₁_subst,
        apply₁_subst, const_relabel, const_subst]
      rfl
    have hraw := DiseqSupStep.parSup
      (Ax := ex3Axioms ∪ {e | e ∈ ([] : List (UnitEq ex3Language Unit))})
      (e := ⟨ex3F.apply₁ (Term.var ()), Term.var ()⟩)
      (cL := cL) (cR := cR) (u := fF.apply₁ tb) (μ := μ)
      (Or.inl (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      hμ
    rw [hfillL, hfillR, hdst] at hraw
    simpa only [LHom.onTerm, Term.relabel, Term.subst, μ, Sum.elim_inl] using hraw
  -- Step 5: parallel superposition from a = b (swapped) and h(b, a) ≠ h(a, b)
  have hstep5 : DiseqSupStep (ex3Axioms ∪ {e | e ∈ ([] : List (UnitEq ex3Language Unit))})
      (fH.apply₂ tb ta, fH.apply₂ ta tb) (fH.apply₂ ta ta, fH.apply₂ ta ta) := by
    let μ : Unit ⊕ Unit → L'.Term Unit := fun _ ↦ Term.var ()
    have hμ : IsUnifier μ ((φ.onTerm ex3B.term).relabel Sum.inl) (tb.relabel Sum.inr) := by
      rw [isUnifier_iff, const_onTerm, const_relabel, const_relabel]
    have hmem : (UnitEq.mk ex3B.term ex3A.term).swap ∈
        ex3Axioms ∪ {e | e ∈ ([] : List (UnitEq ex3Language Unit))} := by
      rw [UnitEq.swap_mk]
      exact Or.inl (Set.mem_insert _ _)
    have hraw := DiseqSupStep.parSup
      (Ax := ex3Axioms ∪ {e | e ∈ ([] : List (UnitEq ex3Language Unit))})
      (e := ⟨ex3B.term, ex3A.term⟩)
      (cL := cL) (cR := cR) (u := tb) (μ := μ)
      (Or.inr hmem)
      hμ
    rw [hfillL, hfillR, hdst] at hraw
    simpa only [const_onTerm, const_relabel, const_subst, ta, cA] using hraw
  exact Relation.RelatesInSteps.tail _ _ _ 1 (Relation.RelatesInSteps.single hstep4) hstep5

/-- **Example 5** (`ex:vampire-direct`, `main.tex:413-431`): direct proof converted from
Example 3's refutational superposition proof via `toDirectProof`, reducing length from 3 to 2. -/
def example5_directProof : DirectProof ex3Language Empty Unit :=
  toDirectProof example3_refutationSpine

theorem example5_directProof_length : example5_directProof.length = 2 := by
  rfl

theorem example5_directProof_valid : example5_directProof.Valid ex3Axioms :=
  toDirectProof_valid example3_refutationSpine_valid

/-- **Example 4** (`ex:twee`, `main.tex:336-377`): 4-step Twee structured equational chain proof
of `h(f(b), a) = h(a, f(b))` via Lemma 3 `f(b) = a` (2 steps) and Goal 1 (2 steps). -/
def example4_tweeProof : TweeProof ex3Language Unit where
  lemmas := [(⟨ex3F.apply₁ ex3B.term, ex3A.term⟩, 2)]
  goal := ex3Goal
  goalSteps := 2

theorem example4_tweeProof_length : example4_tweeProof.length = 4 := by
  rfl

theorem example4_tweeProof_valid : example4_tweeProof.Valid ex3Axioms := by
  let ta : ex3Language.Term Unit := ex3A.term
  let tb : ex3Language.Term Unit := ex3B.term
  let lem3 : UnitEq ex3Language Unit := ⟨ex3F.apply₁ tb, ta⟩
  have hctxF (u : ex3Language.Term Unit) :
      (TermContext.func ex3F 0 TermContext.hole ![ta]).fill u = ex3F.apply₁ u := by
    simp only [TermContext.fill_func, TermContext.fill_hole, Functions.apply₁]
    congr 1
    funext i
    fin_cases i
    rfl
  have hctxH0 (u : ex3Language.Term Unit) :
      (TermContext.func ex3H 0 TermContext.hole ![ta, ta]).fill u = ex3H.apply₂ u ta := by
    simp only [TermContext.fill_func, TermContext.fill_hole, Functions.apply₂]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hctxH1 (u : ex3Language.Term Unit) :
      (TermContext.func ex3H 1 TermContext.hole ![ta, ta]).fill u = ex3H.apply₂ ta u := by
    simp only [TermContext.fill_func, TermContext.fill_hole, Functions.apply₂]
    congr 1
    funext i
    fin_cases i <;> rfl
  refine ⟨⟨?_, trivial⟩, ?_⟩
  · -- Lemma 3: f(b) = f(a) = a (2 steps)
    have h1 : EqRewriteStep ex3Axioms (ex3F.apply₁ tb) (ex3F.apply₁ ta) := by
      refine ⟨⟨tb, ta⟩, TermContext.func ex3F 0 TermContext.hole ![ta], Term.var,
        Or.inr (by rw [UnitEq.swap_mk]; exact Set.mem_insert _ _), ?_, ?_⟩
      · rw [hctxF, const_subst]
      · rw [hctxF, const_subst]
    have h2 : EqRewriteStep ex3Axioms (ex3F.apply₁ ta) ta := by
      refine ⟨⟨ex3F.apply₁ (Term.var ()), Term.var ()⟩, TermContext.hole, fun _ ↦ ta,
        Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)), ?_, ?_⟩
      · rw [TermContext.fill_hole, apply₁_subst]
        rfl
      · rw [TermContext.fill_hole]
        rfl
    exact tweeChain_trans (tweeChain_single h1) (tweeChain_single h2)
  · -- Goal 1: h(f(b), a) = h(a, a) = h(a, f(b)) (2 steps using Lemma 3)
    let Ax' := ex3Axioms ∪ {e | ∃ n, (e, n) ∈ [(lem3, 2)]}
    have hlem3 : lem3 ∈ Ax' := Or.inr ⟨2, List.mem_cons_self⟩
    have h1 : EqRewriteStep Ax' (ex3H.apply₂ (ex3F.apply₁ tb) ta) (ex3H.apply₂ ta ta) := by
      refine ⟨lem3, TermContext.func ex3H 0 TermContext.hole ![ta, ta], Term.var,
        Or.inl hlem3, ?_, ?_⟩
      · rw [hctxH0, apply₁_subst, const_subst]
      · rw [hctxH0, const_subst]
    have h2 : EqRewriteStep Ax' (ex3H.apply₂ ta ta) (ex3H.apply₂ ta (ex3F.apply₁ tb)) := by
      refine ⟨lem3.swap, TermContext.func ex3H 1 TermContext.hole ![ta, ta], Term.var,
        Or.inr (by rw [UnitEq.swap_swap]; exact hlem3), ?_, ?_⟩
      · rw [hctxH1, UnitEq.swap_lhs, const_subst]
      · rw [hctxH1, UnitEq.swap_rhs, apply₁_subst, const_subst]
    exact tweeChain_trans (tweeChain_single h1) (tweeChain_single h2)

/-- **Section 3 Contrapositive Display Inference** (`main.tex:393-407`):
from `∀ y, h(a, y) = b` and `b = a`, conclude `∀ z, ∃ x, h(x, z) = x`. -/
theorem sec3_contrapositive_example {M : Type*} (a b : M) (h : M → M → M)
    (h₁ : ∀ y : M, h a y = b) (h₂ : b = a) : ∀ z : M, ∃ x : M, h x z = x := by
  intro z
  exact ⟨a, (h₁ z).trans h₂⟩

end

end Papers.arxiv_2605_21200
