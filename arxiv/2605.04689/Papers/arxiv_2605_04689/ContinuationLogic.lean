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

public import Papers.arxiv_2605_04689.NaturalDeduction

/-!
# Continuation-Style Natural Deduction and Proof-Search Flow of Control

This module formalizes Section 6 (`sec:ContinuationsAndLogic`) of
`main.tex` (`arXiv:2605.04689`) inside
`namespace Papers.«arxiv-2605.04689»`:
1. The symmetric continuation-style formulation of intuitionistic propositional natural deduction
   with direct judgements $\Gamma \vdash \phi$ (`ContDirectDeriv`) and continuation judgements
   $\Gamma \mid \contn{\phi}{\chi}$ (`ContStackDeriv`).
2. Soundness and completeness of the continuation-style calculus with respect to standard natural
   deduction `NJProves`: `contDirectProves_iff_njProves` and `contStackProves_iff_njProves`.
3. The $\vee$-elimination detour reduction to direct continuation substitution, and the
   logic-programming proof-search resolution example $\Gamma = a_1 \supset a, a_2 \supset a, a_2$
   with query $a$.

## Main declarations

- `ContDirectDeriv`, `ContStackDeriv`: mutually inductive continuation-style natural deduction
  calculus from Section 6.
- `ContDirectProves`, `ContStackProves`, `contDirectProves_iff_njProves`,
  `contStackProves_iff_njProves`: equivalence of direct and continuation judgements with `NJProves`.
- `NJDeriv.orE_orIL_reduce`, `NJDeriv.orE_orIR_reduce`: $\vee$-elimination detour reductions.
- `lpProgram`, `not_njProves_lp_branch1`, `njProves_lp_branch2`, `njProves_lp_goal`:
  formalization of the Section 6 proof-search resolution trace.

## Source correspondence

- `main.tex` (`\label{sec:ContinuationsAndLogic}`):
  - $\vee E$ detour reduction (lines 862–880): `NJDeriv.orE_orIL_reduce`,
    `NJDeriv.orE_orIR_reduce`.
  - Symmetric direct and continuation rules (lines 897–938): `ContDirectDeriv`,
    `ContStackDeriv`, `contDirectProves_iff_njProves`, `contStackProves_iff_njProves`.
  - Reductive proof-search example (lines 946–993): `lpProgram`,
    `not_njProves_lp_branch1`, `njProves_lp_branch2`, `njProves_lp_goal`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2605_04689

/-! ### Continuation-Style Intuitionistic Natural Deduction -/

mutual
  /-- Direct proof judgements $\Gamma \vdash \phi$ in the continuation-style presentation of
  intuitionistic natural deduction (Section 6 of `main.tex`). -/
  inductive ContDirectDeriv {P : Type u} : List (IntFormula P) → IntFormula P → Type u where
    /-- Context assumption rule. -/
    | hyp {Γ : List (IntFormula P)} {φ : IntFormula P} : φ ∈ Γ → ContDirectDeriv Γ φ
    /-- Continuation application / focus: from $\Gamma \vdash \varphi$ and
    $\Gamma \mid \contn{\varphi}{\chi}$, derive $\Gamma \vdash \chi$. -/
    | focus {Γ : List (IntFormula P)} {φ χ : IntFormula P} :
        ContDirectDeriv Γ φ → ContStackDeriv Γ φ χ → ContDirectDeriv Γ χ
    /-- Conjunction introduction ($\wedge I$). -/
    | andI {Γ : List (IntFormula P)} {φ ψ : IntFormula P} :
        ContDirectDeriv Γ φ → ContDirectDeriv Γ ψ → ContDirectDeriv Γ (φ.and ψ)
    /-- Disjunction left introduction ($\vee I_1$). -/
    | orIL {Γ : List (IntFormula P)} {φ ψ : IntFormula P} :
        ContDirectDeriv Γ φ → ContDirectDeriv Γ (φ.or ψ)
    /-- Disjunction right introduction ($\vee I_2$). -/
    | orIR {Γ : List (IntFormula P)} {φ ψ : IntFormula P} :
        ContDirectDeriv Γ ψ → ContDirectDeriv Γ (φ.or ψ)
    /-- Verum introduction ($\top I$). -/
    | topI (Γ : List (IntFormula P)) : ContDirectDeriv Γ .top
    /-- Implication introduction ($\supset I$): from $\Gamma \mid \contn{\varphi}{\psi}$,
    derive $\Gamma \vdash \varphi \to \psi$. -/
    | impI {Γ : List (IntFormula P)} {φ ψ : IntFormula P} :
        ContStackDeriv Γ φ ψ → ContDirectDeriv Γ (φ.imp ψ)

  /-- Continuation judgements $\Gamma \mid \contn{\phi}{\chi}$ representing a proof of $\chi$
  consuming an assumption $\phi$ under context $\Gamma$ (Section 6 of `main.tex`). -/
  inductive ContStackDeriv {P : Type u} :
      List (IntFormula P) → IntFormula P → IntFormula P → Type u where
    /-- Discharging the focused assumption $\contn{\varphi}{\varphi}$. -/
    | discharge {Γ : List (IntFormula P)} {φ : IntFormula P} : ContStackDeriv Γ φ φ
    /-- Ignoring the focused assumption when $\chi$ is directly provable from $\Gamma$. -/
    | done {Γ : List (IntFormula P)} {φ χ : IntFormula P} :
        ContDirectDeriv Γ χ → ContStackDeriv Γ φ χ
    /-- Contraction / moving a copy of the focused formula $\varphi$ into $\Gamma$. -/
    | copy {Γ : List (IntFormula P)} {φ χ : IntFormula P} :
        ContStackDeriv (φ :: Γ) φ χ → ContStackDeriv Γ φ χ
    /-- Left conjunction continuation introduction: from $\contn{\varphi}{\chi}$, derive
    $\contn{\varphi \wedge \psi}{\chi}$. -/
    | andCL {Γ : List (IntFormula P)} {φ ψ χ : IntFormula P} :
        ContStackDeriv Γ φ χ → ContStackDeriv Γ (φ.and ψ) χ
    /-- Right conjunction continuation introduction: from $\contn{\psi}{\chi}$, derive
    $\contn{\varphi \wedge \psi}{\chi}$. -/
    | andCR {Γ : List (IntFormula P)} {φ ψ χ : IntFormula P} :
        ContStackDeriv Γ ψ χ → ContStackDeriv Γ (φ.and ψ) χ
    /-- Disjunction continuation introduction: from $\contn{\varphi}{\chi}$ and
    $\contn{\psi}{\chi}$, derive $\contn{\varphi \vee \psi}{\chi}$. -/
    | orC {Γ : List (IntFormula P)} {φ ψ χ : IntFormula P} :
        ContStackDeriv Γ φ χ → ContStackDeriv Γ ψ χ → ContStackDeriv Γ (φ.or ψ) χ
    /-- Falsum continuation introduction: $\contn{\bot}{\chi}$. -/
    | botC {Γ : List (IntFormula P)} {χ : IntFormula P} : ContStackDeriv Γ .bot χ
    /-- Implication continuation introduction: from $\varphi$ and $\contn{\psi}{\chi}$, derive
    $\contn{\varphi \to \psi}{\chi}$. -/
    | impC {Γ : List (IntFormula P)} {φ ψ χ : IntFormula P} :
        ContDirectDeriv Γ φ → ContStackDeriv Γ ψ χ → ContStackDeriv Γ (φ.imp ψ) χ
end

/-- Provability of a direct judgement in the continuation calculus. -/
def ContDirectProves {P : Type u} (Γ : List (IntFormula P)) (φ : IntFormula P) : Prop :=
  Nonempty (ContDirectDeriv Γ φ)

/-- Definitional unfolding of `ContDirectProves`. -/
lemma contDirectProves_def {P : Type u} (Γ : List (IntFormula P)) (φ : IntFormula P) :
    ContDirectProves Γ φ = Nonempty (ContDirectDeriv Γ φ) := rfl

@[simp, grind =] lemma contDirectProves_iff {P : Type u} {Γ : List (IntFormula P)}
    {φ : IntFormula P} : ContDirectProves Γ φ ↔ Nonempty (ContDirectDeriv Γ φ) := Iff.rfl

/-- Provability of a continuation judgement $\Gamma \mid \contn{\varphi}{\chi}$. -/
def ContStackProves {P : Type u} (Γ : List (IntFormula P)) (φ χ : IntFormula P) : Prop :=
  Nonempty (ContStackDeriv Γ φ χ)

/-- Definitional unfolding of `ContStackProves`. -/
lemma contStackProves_def {P : Type u} (Γ : List (IntFormula P)) (φ χ : IntFormula P) :
    ContStackProves Γ φ χ = Nonempty (ContStackDeriv Γ φ χ) := rfl

@[simp, grind =] lemma contStackProves_iff {P : Type u} {Γ : List (IntFormula P)}
    {φ χ : IntFormula P} :
    ContStackProves Γ φ χ ↔ Nonempty (ContStackDeriv Γ φ χ) := Iff.rfl

section EquivalenceWithNJ

variable {P : Type u}

mutual
  /-- Translating a direct continuation-calculus derivation into `NJDeriv`. -/
  def ContDirectDeriv.toNJDeriv {Γ : List (IntFormula P)} {φ : IntFormula P} :
      ContDirectDeriv Γ φ → NJDeriv Γ φ
    | .hyp h => .hyp h
    | .focus dφ dstack => dφ.toNJDeriv.cut dstack.toNJDeriv
    | .andI d₁ d₂ => .andI d₁.toNJDeriv d₂.toNJDeriv
    | .orIL d' => .orIL d'.toNJDeriv
    | .orIR d' => .orIR d'.toNJDeriv
    | .topI _ => .topI _
    | .impI dstack => .impI dstack.toNJDeriv

  /-- Translating a continuation-stack derivation into `NJDeriv`. -/
  def ContStackDeriv.toNJDeriv {Γ : List (IntFormula P)} {φ χ : IntFormula P} :
      ContStackDeriv Γ φ χ → NJDeriv (φ :: Γ) χ
    | .discharge => .hyp List.mem_cons_self
    | .done dχ => dχ.toNJDeriv.weaken fun _ hx ↦ List.mem_cons_of_mem _ hx
    | .copy dstack =>
      dstack.toNJDeriv.weaken fun _ hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact hx'
    | .andCL dstack =>
      (NJDeriv.andEL (NJDeriv.hyp List.mem_cons_self)).cut
        (dstack.toNJDeriv.weaken fun _ hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
    | .andCR dstack =>
      (NJDeriv.andER (NJDeriv.hyp List.mem_cons_self)).cut
        (dstack.toNJDeriv.weaken fun _ hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
    | .orC d₁ d₂ =>
      NJDeriv.orE (NJDeriv.hyp List.mem_cons_self)
        (d₁.toNJDeriv.weaken fun _ hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
        (d₂.toNJDeriv.weaken fun _ hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
    | .botC => NJDeriv.botE (NJDeriv.hyp List.mem_cons_self)
    | .impC dφ dψ =>
      (NJDeriv.impE (NJDeriv.hyp List.mem_cons_self)
        (dφ.toNJDeriv.weaken fun _ hx ↦ List.mem_cons_of_mem _ hx)).cut
        (dψ.toNJDeriv.weaken fun _ hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
end

mutual
  /-- Context weakening on `ContDirectDeriv`. -/
  def ContDirectDeriv.weaken {Γ Δ : List (IntFormula P)} {φ : IntFormula P}
      (hsub : ∀ θ ∈ Γ, θ ∈ Δ) : ContDirectDeriv Γ φ → ContDirectDeriv Δ φ
    | .hyp h => .hyp (hsub _ h)
    | .focus dφ dstack => .focus (dφ.weaken hsub) (dstack.weaken hsub)
    | .andI d₁ d₂ => .andI (d₁.weaken hsub) (d₂.weaken hsub)
    | .orIL d' => .orIL (d'.weaken hsub)
    | .orIR d' => .orIR (d'.weaken hsub)
    | .topI _ => .topI _
    | .impI dstack => .impI (dstack.weaken hsub)

  /-- Context weakening on `ContStackDeriv`. -/
  def ContStackDeriv.weaken {Γ Δ : List (IntFormula P)} {φ χ : IntFormula P}
      (hsub : ∀ θ ∈ Γ, θ ∈ Δ) : ContStackDeriv Γ φ χ → ContStackDeriv Δ φ χ
    | .discharge => .discharge
    | .done dχ => .done (dχ.weaken hsub)
    | .copy dstack => .copy (dstack.weaken fun _ hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        exacts [List.mem_cons_self, List.mem_cons_of_mem _ (hsub _ hx')])
    | .andCL dstack => .andCL (dstack.weaken hsub)
    | .andCR dstack => .andCR (dstack.weaken hsub)
    | .orC d₁ d₂ => .orC (d₁.weaken hsub) (d₂.weaken hsub)
    | .botC => .botC
    | .impC dφ dψ => .impC (dφ.weaken hsub) (dψ.weaken hsub)
end

/-- Translating `NJDeriv` into `ContDirectDeriv`, eliminating via the symmetric
continuation rules. -/
def NJDeriv.toContDirect {Γ : List (IntFormula P)} {φ : IntFormula P} :
    NJDeriv Γ φ → ContDirectDeriv Γ φ
  | .hyp h => .hyp h
  | .andI d₁ d₂ => .andI d₁.toContDirect d₂.toContDirect
  | .andEL d' => .focus d'.toContDirect (.andCL .discharge)
  | .andER d' => .focus d'.toContDirect (.andCR .discharge)
  | .orIL d' => .orIL d'.toContDirect
  | .orIR d' => .orIR d'.toContDirect
  | .orE d₁ d₂ d₃ =>
    .focus d₁.toContDirect
      (.orC (.copy (.done d₂.toContDirect)) (.copy (.done d₃.toContDirect)))
  | .impI d' => .impI (.copy (.done d'.toContDirect))
  | .impE d₁ d₂ => .focus d₁.toContDirect (.impC d₂.toContDirect .discharge)
  | .botE d' => .focus d'.toContDirect .botC

/-- Equivalence of direct continuation-calculus provability and `NJProves`. -/
theorem contDirectProves_iff_njProves (Γ : List (IntFormula P)) (φ : IntFormula P) :
    ContDirectProves Γ φ ↔ NJProves Γ φ :=
  ⟨fun ⟨d⟩ ↦ ⟨d.toNJDeriv⟩, fun ⟨d⟩ ↦ ⟨d.toContDirect⟩⟩

/-- Equivalence of continuation-judgement provability $\Gamma \mid \contn{\varphi}{\chi}$ and
`NJProves (φ :: Γ) χ`. -/
theorem contStackProves_iff_njProves (Γ : List (IntFormula P)) (φ χ : IntFormula P) :
    ContStackProves Γ φ χ ↔ NJProves (φ :: Γ) χ :=
  ⟨fun ⟨d⟩ ↦ ⟨d.toNJDeriv⟩, fun ⟨d⟩ ↦ ⟨.copy (.done d.toContDirect)⟩⟩

/-- Disjunction-elimination left detour reduction (Section 6, lines 862–880 of `main.tex`):
reduces an $\vee E$-elimination of an $\vee I_1$-proof $\Gamma \vdash \varphi$ with continuation
$\varphi, \Gamma \vdash \chi$ directly to `dφ.cut dχ`. -/
def NJDeriv.orE_orIL_reduce {Γ : List (IntFormula P)} {φ χ : IntFormula P}
    (dφ : NJDeriv Γ φ) (dχ : NJDeriv (φ :: Γ) χ) : NJDeriv Γ χ :=
  dφ.cut dχ

/-- Symmetric right $\vee$-elimination detour reduction. -/
def NJDeriv.orE_orIR_reduce {Γ : List (IntFormula P)} {ψ χ : IntFormula P}
    (dψ : NJDeriv Γ ψ) (dχ : NJDeriv (ψ :: Γ) χ) : NJDeriv Γ χ :=
  dψ.cut dχ

end EquivalenceWithNJ

/-! ### Logic Programming Resolution Example (Section 6) -/

section LogicProgrammingExample

/-- Section 6 logic program $\Gamma = \{a_1 \supset a,\; a_2 \supset a,\; a_2\}$ over `ℕ`
(with `a = 0`, `a₁ = 1`, `a₂ = 2`). -/
def lpProgram : List (IntFormula ℕ) :=
  [(IntFormula.var 1).imp (.var 0), (IntFormula.var 2).imp (.var 0), .var 2]

/-- Definitional unfolding of `lpProgram`. -/
lemma lpProgram_def :
    lpProgram =
      [(IntFormula.var 1).imp (.var 0), (IntFormula.var 2).imp (.var 0), .var 2] := rfl

/-- Resolution branch 1 fails: `lpProgram ⊬_NJ var 1`. -/
theorem not_njProves_lp_branch1 : ¬ NJProves lpProgram (.var 1) := by
  intro h
  have hev := njProves_eval_eq_top (H := Bool)
    (v := fun n ↦ match n with | 0 => true | 1 => false | _ => true) h (fun θ hθ ↦ by
      rw [lpProgram_def] at hθ
      rcases List.mem_cons.mp hθ with rfl | hθ'
      · decide
      · rcases List.mem_cons.mp hθ' with rfl | hθ''
        · decide
        · rcases List.mem_singleton.mp hθ'' with rfl
          decide)
  simp at hev

/-- Resolution branch 2 succeeds: `lpProgram ⊢_NJ var 2`. -/
theorem njProves_lp_branch2 : NJProves lpProgram (.var 2) :=
  ⟨.hyp (by simp [lpProgram_def])⟩

/-- The goal query succeeds via branch 2: `lpProgram ⊢_NJ var 0`. -/
theorem njProves_lp_goal : NJProves lpProgram (.var 0) :=
  ⟨.impE (.hyp (φ := (IntFormula.var 2).imp (.var 0)) (by simp [lpProgram_def]))
    (.hyp (by simp [lpProgram_def]))⟩

end LogicProgrammingExample

end Papers.arxiv_2605_04689
