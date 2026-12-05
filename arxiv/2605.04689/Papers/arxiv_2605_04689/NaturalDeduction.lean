module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Gu, David Pym, Eike Ritter, Edmund
   Robinson, "Continuations and Completeness in Proof-theoretic Semantics", arXiv:2605.04689,
   https://arxiv.org/abs/2605.04689. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Basic

import Mathlib.Data.Finset.Basic

/-!
# Intuitionistic Natural Deduction (NJ) and Equivalence with Hilbert Provability

This module formalizes Gentzen's intuitionistic propositional natural deduction calculus `NJDeriv`
and provability `NJProves` over `PaperLib.Logic.Intuitionistic.Lindenbaum.IntFormula`, proves
structural weakening, substitution, renaming, and cut admissibility, establishes the exact
equivalence `njProves_iff_intProvable` with `IntProvable`, and provides finite subformula closures
`intSubformulas` for completeness arguments in `main.tex`
(`arXiv:2605.04689`), inside `namespace Papers.«arxiv-2605.04689»`.

## Main declarations

- `NJDeriv`, `NJDeriv.topI`, `NJDeriv.weaken`, `NJDeriv.bind`, `NJDeriv.map`, `NJDeriv.cut`:
  intuitionistic natural deduction derivation trees over `IntFormula P`.
- `NJProves`, `njProves_iff_intProvable`, `njProves_eval_eq_top`: provability in NJ, exact
  equivalence with the Hilbert calculus `IntProvable`, and Heyting algebraic soundness.
- `intSubformulas`, `mem_intSubformulas_iff`, `intVarFinset`, `mem_intVarFinset_iff`:
  finite subformula closure and occurring-variable finsets on `IntFormula P`.

## Source correspondence

- `main.tex` (`\label{sec:PtSbasics}`,
  `\label{sec:Completeness1}`, `\label{sec:ContinuationsAndLogic}`):
  - Natural deduction calculus NJ (`\vdash`): `NJDeriv`, `NJProves`, `njProves_iff_intProvable`.
  - Subformula restriction (`\label{sec:Completeness1}`): `intSubformulas`,
    `mem_intSubformulas_iff`, `intVarFinset`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2605_04689

/-! ### Finite Subformula and Variable Finsets on `IntFormula` -/

section Finsets

variable {P : Type u}

/-- Finite set of all syntactic subformulas of `φ : IntFormula P`. -/
def intSubformulas [DecidableEq P] : IntFormula P → Finset (IntFormula P)
  | .var p => {.var p}
  | .bot => {.bot}
  | .and φ ψ => insert (.and φ ψ) (intSubformulas φ ∪ intSubformulas ψ)
  | .or φ ψ => insert (.or φ ψ) (intSubformulas φ ∪ intSubformulas ψ)
  | .imp φ ψ => insert (.imp φ ψ) (intSubformulas φ ∪ intSubformulas ψ)

/-- Self-membership in `intSubformulas φ`. -/
theorem mem_intSubformulas_self [DecidableEq P] (φ : IntFormula P) :
    φ ∈ intSubformulas φ := by
  cases φ <;> simp [intSubformulas]

/-- Membership in `intSubformulas φ` is equivalent to `IntFormula.IsSubformula`. -/
@[simp, grind =] theorem mem_intSubformulas_iff [DecidableEq P] {χ φ : IntFormula P} :
    χ ∈ intSubformulas φ ↔ IntFormula.IsSubformula χ φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction φ with
    | var p =>
      rw [intSubformulas, Finset.mem_singleton] at h
      exact h ▸ IntFormula.IsSubformula.refl _
    | bot =>
      rw [intSubformulas, Finset.mem_singleton] at h
      exact h ▸ IntFormula.IsSubformula.refl _
    | and φ₁ φ₂ ih₁ ih₂ =>
      rw [intSubformulas, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h₁ | h₂
      · exact IntFormula.IsSubformula.refl _
      · exact (ih₁ h₁).and_left φ₂
      · exact (ih₂ h₂).and_right φ₁
    | or φ₁ φ₂ ih₁ ih₂ =>
      rw [intSubformulas, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h₁ | h₂
      · exact IntFormula.IsSubformula.refl _
      · exact (ih₁ h₁).or_left φ₂
      · exact (ih₂ h₂).or_right φ₁
    | imp φ₁ φ₂ ih₁ ih₂ =>
      rw [intSubformulas, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h₁ | h₂
      · exact IntFormula.IsSubformula.refl _
      · exact (ih₁ h₁).imp_left φ₂
      · exact (ih₂ h₂).imp_right φ₁
  · induction h with
    | refl => exact mem_intSubformulas_self χ
    | @tail ψ θ _ hstep ih =>
      cases θ with
      | var _ | bot => exact hstep.elim
      | and a b | or a b | imp a b =>
        rcases hstep with rfl | rfl <;> simp [intSubformulas, ih]

/-- Finite set of propositional variables occurring in `φ : IntFormula P`. -/
def intVarFinset [DecidableEq P] : IntFormula P → Finset P
  | .var p => {p}
  | .bot => ∅
  | .and φ ψ | .or φ ψ | .imp φ ψ => intVarFinset φ ∪ intVarFinset ψ

/-- Membership in `intVarFinset φ` is equivalent to `p ∈ φ.varSet`. -/
@[simp, grind =] theorem mem_intVarFinset_iff [DecidableEq P] {φ : IntFormula P} {p : P} :
    p ∈ intVarFinset φ ↔ p ∈ φ.varSet := by
  induction φ <;> simp [intVarFinset, *]

end Finsets

/-! ### Intuitionistic Natural Deduction (NJ) -/

/-- Derivation trees in Gentzen's intuitionistic propositional natural deduction calculus `NJ`
over `IntFormula P`. -/
inductive NJDeriv {P : Type u} : List (IntFormula P) → IntFormula P → Type u where
  /-- Assumption rule: any formula `φ ∈ Γ` is derivable from `Γ`. -/
  | hyp {Γ : List (IntFormula P)} {φ : IntFormula P} : φ ∈ Γ → NJDeriv Γ φ
  /-- Conjunction introduction ($\wedge I$). -/
  | andI {Γ : List (IntFormula P)} {φ ψ : IntFormula P} :
      NJDeriv Γ φ → NJDeriv Γ ψ → NJDeriv Γ (φ.and ψ)
  /-- Conjunction left elimination ($\wedge E_1$). -/
  | andEL {Γ : List (IntFormula P)} {φ ψ : IntFormula P} :
      NJDeriv Γ (φ.and ψ) → NJDeriv Γ φ
  /-- Conjunction right elimination ($\wedge E_2$). -/
  | andER {Γ : List (IntFormula P)} {φ ψ : IntFormula P} :
      NJDeriv Γ (φ.and ψ) → NJDeriv Γ ψ
  /-- Disjunction left introduction ($\vee I_1$). -/
  | orIL {Γ : List (IntFormula P)} {φ ψ : IntFormula P} :
      NJDeriv Γ φ → NJDeriv Γ (φ.or ψ)
  /-- Disjunction right introduction ($\vee I_2$). -/
  | orIR {Γ : List (IntFormula P)} {φ ψ : IntFormula P} :
      NJDeriv Γ ψ → NJDeriv Γ (φ.or ψ)
  /-- Disjunction elimination ($\vee E$). -/
  | orE {Γ : List (IntFormula P)} {φ ψ χ : IntFormula P} :
      NJDeriv Γ (φ.or ψ) → NJDeriv (φ :: Γ) χ → NJDeriv (ψ :: Γ) χ → NJDeriv Γ χ
  /-- Implication introduction ($\supset I$). -/
  | impI {Γ : List (IntFormula P)} {φ ψ : IntFormula P} :
      NJDeriv (φ :: Γ) ψ → NJDeriv Γ (φ.imp ψ)
  /-- Implication elimination ($\supset E$ / Modus Ponens). -/
  | impE {Γ : List (IntFormula P)} {φ ψ : IntFormula P} :
      NJDeriv Γ (φ.imp ψ) → NJDeriv Γ φ → NJDeriv Γ ψ
  /-- Ex falso quodlibet ($\bot E$). -/
  | botE {Γ : List (IntFormula P)} {φ : IntFormula P} :
      NJDeriv Γ .bot → NJDeriv Γ φ

namespace NJDeriv

section Structural

variable {P : Type u} {Q : Type v}

/-- Derived verum introduction ($\top I$) for `IntFormula.top = IntFormula.bot.imp .bot`. -/
def topI (Γ : List (IntFormula P)) : NJDeriv Γ .top :=
  .impI (.hyp List.mem_cons_self)

/-- Weakening (context inclusion) for `NJDeriv`. -/
def weaken {Γ Δ : List (IntFormula P)} {φ : IntFormula P}
    (hsub : ∀ θ ∈ Γ, θ ∈ Δ) (d : NJDeriv Γ φ) : NJDeriv Δ φ :=
  match d with
  | .hyp h => .hyp (hsub _ h)
  | .andI d₁ d₂ => .andI (d₁.weaken hsub) (d₂.weaken hsub)
  | .andEL d' => .andEL (d'.weaken hsub)
  | .andER d' => .andER (d'.weaken hsub)
  | .orIL d' => .orIL (d'.weaken hsub)
  | .orIR d' => .orIR (d'.weaken hsub)
  | .orE d₁ d₂ d₃ => .orE (d₁.weaken hsub)
      (d₂.weaken fun _ hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        exacts [List.mem_cons_self, List.mem_cons_of_mem _ (hsub _ hx')])
      (d₃.weaken fun _ hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        exacts [List.mem_cons_self, List.mem_cons_of_mem _ (hsub _ hx')])
  | .impI d' => .impI (d'.weaken fun _ hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hx'
      exacts [List.mem_cons_self, List.mem_cons_of_mem _ (hsub _ hx')])
  | .impE d₁ d₂ => .impE (d₁.weaken hsub) (d₂.weaken hsub)
  | .botE d' => .botE (d'.weaken hsub)

/-- Simultaneous syntactic substitution invariance for `NJDeriv`. -/
def bind (σ : P → IntFormula Q) {Γ : List (IntFormula P)} {φ : IntFormula P}
    (d : NJDeriv Γ φ) : NJDeriv (Γ.map (IntFormula.bind σ)) (φ.bind σ) :=
  match d with
  | .hyp h => .hyp (List.mem_map_of_mem h)
  | .andI d₁ d₂ => .andI (d₁.bind σ) (d₂.bind σ)
  | .andEL d' => .andEL (d'.bind σ)
  | .andER d' => .andER (d'.bind σ)
  | .orIL d' => .orIL (d'.bind σ)
  | .orIR d' => .orIR (d'.bind σ)
  | .orE d₁ d₂ d₃ => .orE (d₁.bind σ) (d₂.bind σ) (d₃.bind σ)
  | .impI d' => .impI (d'.bind σ)
  | .impE d₁ d₂ => .impE (d₁.bind σ) (d₂.bind σ)
  | .botE d' => .botE (d'.bind σ)

/-- Variable renaming invariance for `NJDeriv`. -/
def map (f : P → Q) {Γ : List (IntFormula P)} {φ : IntFormula P}
    (d : NJDeriv Γ φ) : NJDeriv (Γ.map (IntFormula.map f)) (φ.map f) := by
  have hmap : Γ.map (IntFormula.map f) = Γ.map (IntFormula.bind (IntFormula.var ∘ f)) := by
    simp [IntFormula.map_eq_bind]
  rw [hmap, IntFormula.map_eq_bind]
  exact d.bind (IntFormula.var ∘ f)

/-- Admissibility of Cut in `NJDeriv`: from $\Gamma \vdash \varphi$ and
$\varphi, \Gamma \vdash \psi$, construct $\Gamma \vdash \psi$. -/
def cut {Γ : List (IntFormula P)} {φ ψ : IntFormula P}
    (d₁ : NJDeriv Γ φ) (d₂ : NJDeriv (φ :: Γ) ψ) : NJDeriv Γ ψ :=
  .impE (.impI d₂) d₁

end Structural

end NJDeriv

/-- Provability $\Gamma \vdash_{\mathrm{NJ}} \varphi$ in intuitionistic natural deduction. -/
def NJProves {P : Type u} (Γ : List (IntFormula P)) (φ : IntFormula P) : Prop :=
  Nonempty (NJDeriv Γ φ)

/-- Definitional unfolding of `NJProves`. -/
lemma njProves_def {P : Type u} (Γ : List (IntFormula P)) (φ : IntFormula P) :
    NJProves Γ φ = Nonempty (NJDeriv Γ φ) := rfl

/-- Characterization of `NJProves` as nonemptiness of `NJDeriv`. -/
@[simp, grind =] lemma njProves_iff {P : Type u} {Γ : List (IntFormula P)} {φ : IntFormula P} :
    NJProves Γ φ ↔ Nonempty (NJDeriv Γ φ) := Iff.rfl

section NJProvesAPI

variable {P : Type u} {Q : Type v} {Γ Δ : List (IntFormula P)} {φ ψ : IntFormula P}

/-- Weakening for `NJProves`. -/
theorem njProves_weaken (hsub : ∀ θ ∈ Γ, θ ∈ Δ) (h : NJProves Γ φ) : NJProves Δ φ :=
  let ⟨d⟩ := h; ⟨d.weaken hsub⟩

/-- Substitution invariance for `NJProves`. -/
theorem njProves_bind (σ : P → IntFormula Q) (h : NJProves Γ φ) :
    NJProves (Γ.map (IntFormula.bind σ)) (φ.bind σ) :=
  let ⟨d⟩ := h; ⟨d.bind σ⟩

/-- Renaming invariance for `NJProves`. -/
theorem njProves_map (f : P → Q) (h : NJProves Γ φ) :
    NJProves (Γ.map (IntFormula.map f)) (φ.map f) :=
  let ⟨d⟩ := h; ⟨d.map f⟩

/-- Cut admissibility for `NJProves`. -/
theorem njProves_cut (h₁ : NJProves Γ φ) (h₂ : NJProves (φ :: Γ) ψ) : NJProves Γ ψ :=
  let ⟨d₁⟩ := h₁; let ⟨d₂⟩ := h₂; ⟨d₁.cut d₂⟩

private theorem njDeriv_to_intProvable {Γ : List (IntFormula P)} {φ : IntFormula P}
    (d : NJDeriv Γ φ) : IntProvable {θ | θ ∈ Γ} φ := by
  induction d with
  | hyp hmem => exact .hyp hmem
  | andI _ _ ih₁ ih₂ => exact IntProvable.and_intro ih₁ ih₂
  | andEL _ ih => exact IntProvable.and_elim_left ih
  | andER _ ih => exact IntProvable.and_elim_right ih
  | orIL _ ih => exact .mp (.axD1 _ _) ih
  | orIR _ ih => exact .mp (.axD2 _ _) ih
  | @orE Γ' φ' ψ' χ' _ _ _ ih₁ ih₂ ih₃ =>
    have hcons₁ : {θ | θ ∈ φ' :: Γ'} = insert φ' {θ | θ ∈ Γ'} := by
      ext θ; simp [Set.mem_insert_iff]
    have hcons₂ : {θ | θ ∈ ψ' :: Γ'} = insert ψ' {θ | θ ∈ Γ'} := by
      ext θ; simp [Set.mem_insert_iff]
    rw [hcons₁] at ih₂
    rw [hcons₂] at ih₃
    exact IntProvable.or_elim (IntProvable.insert_iff.mp ih₂) (IntProvable.insert_iff.mp ih₃) ih₁
  | @impI Γ' φ' ψ' _ ih =>
    have hcons : {θ | θ ∈ φ' :: Γ'} = insert φ' {θ | θ ∈ Γ'} := by
      ext θ; simp [Set.mem_insert_iff]
    rw [hcons] at ih
    exact IntProvable.insert_iff.mp ih
  | impE _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | botE _ ih => exact .mp (.axEFQ _) ih

private theorem intProvable_to_njProves {Γ : List (IntFormula P)} {φ : IntFormula P}
    (h : IntProvable {θ | θ ∈ Γ} φ) : NJProves Γ φ := by
  induction h with
  | hyp hmem => exact ⟨.hyp hmem⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩
    exact ⟨.impE d₁ d₂⟩
  | axI1 a b =>
    exact ⟨.impI (.impI (.hyp (List.mem_cons_of_mem b List.mem_cons_self)))⟩
  | axI2 a b c =>
    let ctx := a :: a.imp b :: a.imp (b.imp c) :: Γ
    have h1 : NJDeriv ctx (a.imp (b.imp c)) :=
      .hyp (List.mem_cons_of_mem a (List.mem_cons_of_mem (a.imp b) List.mem_cons_self))
    have h2 : NJDeriv ctx (a.imp b) := .hyp (List.mem_cons_of_mem a List.mem_cons_self)
    have ha : NJDeriv ctx a := .hyp List.mem_cons_self
    exact ⟨.impI (.impI (.impI (.impE (.impE h1 ha) (.impE h2 ha))))⟩
  | axC1 a b => exact ⟨.impI (.andEL (.hyp List.mem_cons_self))⟩
  | axC2 a b => exact ⟨.impI (.andER (.hyp List.mem_cons_self))⟩
  | axC3 a b =>
    exact ⟨.impI (.impI (.andI (.hyp (List.mem_cons_of_mem b List.mem_cons_self))
      (.hyp List.mem_cons_self)))⟩
  | axD1 a b => exact ⟨.impI (.orIL (.hyp List.mem_cons_self))⟩
  | axD2 a b => exact ⟨.impI (.orIR (.hyp List.mem_cons_self))⟩
  | axD3 a b c =>
    refine ⟨.impI (.impI (.impI (.orE (.hyp List.mem_cons_self)
      (.impE (.hyp ?_) (.hyp List.mem_cons_self))
      (.impE (.hyp ?_) (.hyp List.mem_cons_self)))))⟩
    · exact List.mem_cons_of_mem a (List.mem_cons_of_mem (a.or b)
        (List.mem_cons_of_mem (b.imp c) List.mem_cons_self))
    · exact List.mem_cons_of_mem b (List.mem_cons_of_mem (a.or b) List.mem_cons_self)
  | axEFQ a => exact ⟨.impI (.botE (.hyp List.mem_cons_self))⟩

/-- Equivalence between intuitionistic natural deduction `NJProves Γ φ` and Hilbert provability
`IntProvable {θ | θ ∈ Γ} φ`. -/
theorem njProves_iff_intProvable (Γ : List (IntFormula P)) (φ : IntFormula P) :
    NJProves Γ φ ↔ IntProvable {θ | θ ∈ Γ} φ :=
  ⟨fun ⟨d⟩ ↦ njDeriv_to_intProvable d, intProvable_to_njProves⟩

/-- Heyting algebraic soundness of `NJProves`. -/
theorem njProves_eval_eq_top {H : Type*} [HeytingAlgebra H] {v : P → H}
    (h : NJProves Γ φ) (hΓ : ∀ θ ∈ Γ, θ.eval v = ⊤) : φ.eval v = ⊤ :=
  ((njProves_iff_intProvable Γ φ).mp h).eval_eq_top hΓ

section Witnesses

/-- Non-vacuity witness: `[var 0 ∧ var 1] ⊢_NJ var 1`. -/
theorem njProves_and_right_nat :
    NJProves [((IntFormula.var (0 : ℕ)).and (.var 1))] (.var 1) :=
  ⟨.andER (.hyp List.mem_cons_self)⟩

/-- Non-tautology witness: excluded middle `var 0 ∨ ¬ var 0` is not provable in `NJ`. -/
theorem not_njProves_em_nat :
    ¬ NJProves ([] : List (IntFormula ℕ)) ((IntFormula.var 0).or (IntFormula.var 0).neg) := by
  rw [njProves_iff_intProvable]
  simpa using IntProvable.not_intProvable_empty_em (0 : ℕ)

/-- Disjunction witness: `var 0 ∨ var 1 ⊬_NJ var 0`. -/
theorem not_njProves_or_left_nat :
    ¬ NJProves [((IntFormula.var (0 : ℕ)).or (.var 1))] (.var 0) := by
  intro h
  have hev := njProves_eval_eq_top (H := Bool) (v := fun n ↦ n ≠ 0) h (fun θ hθ ↦ by
    rcases List.mem_singleton.mp hθ with rfl
    decide)
  simp at hev

end Witnesses

end NJProvesAPI

/-- Variables of any subformula `χ ∈ intSubformulas φ` occur among `intVarFinset φ`. -/
theorem intVarFinset_subset_of_mem_intSubformulas {P : Type u} [DecidableEq P]
    {χ φ : IntFormula P} (h : χ ∈ intSubformulas φ) : intVarFinset χ ⊆ intVarFinset φ := by
  induction φ with
  | var p =>
    rw [intSubformulas, Finset.mem_singleton] at h
    exact h ▸ Finset.Subset.rfl
  | bot =>
    rw [intSubformulas, Finset.mem_singleton] at h
    exact h ▸ Finset.Subset.rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
    rw [intSubformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact Finset.Subset.rfl
    · exact (ih₁ h₁).trans Finset.subset_union_left
    · exact (ih₂ h₂).trans Finset.subset_union_right
  | or φ₁ φ₂ ih₁ ih₂ =>
    rw [intSubformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact Finset.Subset.rfl
    · exact (ih₁ h₁).trans Finset.subset_union_left
    · exact (ih₂ h₂).trans Finset.subset_union_right
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [intSubformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact Finset.Subset.rfl
    · exact (ih₁ h₁).trans Finset.subset_union_left
    · exact (ih₂ h₂).trans Finset.subset_union_right

end Papers.arxiv_2605_04689
