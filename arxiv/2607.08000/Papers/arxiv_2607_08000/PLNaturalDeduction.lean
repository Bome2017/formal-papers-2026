module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen F. Siegel, Yuxin Zhou, "LAP: Simple
   Command-line Tools for Teaching Logic, Algorithms, and Proof in Computer Science",
   arXiv:2607.08000, https://arxiv.org/abs/2607.08000. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Papers.arxiv_2607_08000.Propositional

import Cslib.Logics.Propositional.NaturalDeduction.Lemmas

/-!
# Propositional Natural Deduction `N_PL` in LAP

This module formalizes Definition 3.1 (`\label{def:der}`, `main.tex:413-429`), the inference
rules `RULES_PL` of Figure 2 (`\label{fig:pl:nat}`, `main.tex:431-476`), the linear derivation
format and effective derivation checker (Sections 3.3–3.6), and the worked PL rule-violation
example `badOr1.lap` (Figure 6, `main.tex:713-741`) from Siegel and Zhou (`arXiv:2607.08000`).

## Main definitions

* `Papers.arxiv_2607_08000.PLSequent`: sequent `Γ ⊢ A` with a finite-set context `Γ`.
* `Papers.arxiv_2607_08000.PLRule` and `PLRule.IsInstance`: the 12 rules of `RULES_PL`
  (`Ax`, `RAA`, `I→`, `I¬`, `I∧`, `I∨1`, `I∨2`, `E→`, `E¬`, `E∧1`, `E∧2`, `E∨`).
* `Papers.arxiv_2607_08000.PLDerivationTree`, `PLDerivationTree.IsValid`, `PLDerivable`:
  Definition 3.1's inductive triple `(s, R, (D₁, ..., Dₙ))` and validity predicate.
* `Papers.arxiv_2607_08000.PLLinearStep`, `checkPLLinear`, `plLinearToTree`, `plTreeToLinear`:
  linear derivation view and checker corresponding to `lap check -lang pl` and `-view`.

## Main results

* `Papers.arxiv_2607_08000.PLDerivationTree.check_eq_true_iff`: soundness and completeness of
  computable derivation checking.
* `Papers.arxiv_2607_08000.isValid_plLinearToTree` and `checkPLLinear_plTreeToLinear`: exact
  correspondence between LAP's tuple/tree and linear derivation views.
* `Papers.arxiv_2607_08000.pl_soundness` and `pl_completeness`: soundness and Kalmár
  completeness of `N_PL`.
* `Papers.arxiv_2607_08000.plDerivable_iff_cslib_cpl`: bidirectional equivalence between `N_PL`
  and `Cslib.Logic.PL.NaturalDeduction` over `CPL`.
* `Papers.arxiv_2607_08000.badOr1_step3_violates_orI1` and `fixedOr1_valid`: formal
  verification of Figure 6 (`badOr1.lap`, `main.tex:713-741`) and its repair.
-/

public section

namespace Papers.arxiv_2607_08000

open Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction Cslib.Logic.InferenceSystem

universe u

/-- A propositional sequent `Γ ⊢ A` (`main.tex:420, 435-472`, `Sequent.java`). -/
@[ext] structure PLSequent (Atom : Type u) where
  /-- Context (finite set of assumed formulas `Γ`). -/
  ctx : Finset (PLFormula Atom)
  /-- Conclusion formula `A`. -/
  concl : PLFormula Atom

instance instDecidableEqPLSequent {Atom : Type u} [DecidableEq Atom] :
    DecidableEq (PLSequent Atom) :=
  fun s t ↦ decidable_of_iff (s.ctx = t.ctx ∧ s.concl = t.concl) PLSequent.ext_iff.symm

/-- Semantic validity of a propositional sequent `Γ ⊨ A`: every valuation satisfying all formulas
in `Γ` also satisfies `A`. -/
def PLSequent.SemanticallyValid {Atom : Type u} (s : PLSequent Atom) : Prop :=
  ∀ v : Atom → Bool, (∀ φ ∈ s.ctx, φ.eval v = true) → s.concl.eval v = true

/-- The 12 inference rules `RULES_PL` of `N_PL` (Figure 2,
`main.tex:431-476`). -/
inductive PLRule : Type where
  /-- Assumption rule `(Ax)`: `Γ, A ⊢ A`. -/
  | ax
  /-- Reductio ad absurdum `(RAA)`: from `Γ, ¬A ⊢ ⊥` infer `Γ ⊢ A`. -/
  | raa
  /-- Implication introduction `(I→)`: from `Γ, A ⊢ B` infer `Γ ⊢ A → B`. -/
  | impI
  /-- Negation introduction `(I¬)`: from `Γ, A ⊢ ⊥` infer `Γ ⊢ ¬A`. -/
  | negI
  /-- Conjunction introduction `(I∧)`: from `Γ ⊢ A` and `Γ ⊢ B` infer `Γ ⊢ A ∧ B`. -/
  | andI
  /-- Left disjunction introduction `(I∨,1)`: from `Γ ⊢ A` infer `Γ ⊢ A ∨ B`. -/
  | orI1
  /-- Right disjunction introduction `(I∨,2)`: from `Γ ⊢ B` infer `Γ ⊢ A ∨ B`. -/
  | orI2
  /-- Implication elimination `(E→)`: from `Γ ⊢ A` and `Γ ⊢ A → B` infer `Γ ⊢ B`. -/
  | impE
  /-- Negation elimination `(E¬)`: from `Γ ⊢ A` and `Γ ⊢ ¬A` infer `Γ ⊢ B`. -/
  | negE
  /-- Left conjunction elimination `(E∧,1)`: from `Γ ⊢ A ∧ B` infer `Γ ⊢ A`. -/
  | andE1
  /-- Right conjunction elimination `(E∧,2)`: from `Γ ⊢ A ∧ B` infer `Γ ⊢ B`. -/
  | andE2
  /-- Disjunction elimination `(E∨)`: from `Γ ⊢ A ∨ B`, `Γ, A ⊢ C`, `Γ, B ⊢ C` infer `Γ ⊢ C`. -/
  | orE
  deriving DecidableEq

/-- Number of premises of each rule in `RULES_PL` (Figure 2, `main.tex:421, 431-476`). -/
def PLRule.arity : PLRule → ℕ
  | .ax => 0
  | .raa | .impI | .negI | .orI1 | .orI2 | .andE1 | .andE2 => 1
  | .andI | .impE | .negE => 2
  | .orE => 3

/-- Exact rule-instance relation for `RULES_PL` (Figure 2, `main.tex:431-476`):
`(R) (s₁ ... sₙ) / s` is a valid instance of `r`. -/
def PLRule.IsInstance {Atom : Type u} [DecidableEq Atom]
    (r : PLRule) (prems : List (PLSequent Atom)) (concl : PLSequent Atom) : Prop :=
  match r with
  | .ax => prems = [] ∧ concl.concl ∈ concl.ctx
  | .raa => prems = [⟨insert (.neg concl.concl) concl.ctx, .falsum⟩]
  | .impI => ∃ A B, concl.concl = .imp A B ∧ prems = [⟨insert A concl.ctx, B⟩]
  | .negI => ∃ A, concl.concl = .neg A ∧ prems = [⟨insert A concl.ctx, .falsum⟩]
  | .andI => ∃ A B, concl.concl = .and A B ∧ prems = [⟨concl.ctx, A⟩, ⟨concl.ctx, B⟩]
  | .orI1 => ∃ A B, concl.concl = .or A B ∧ prems = [⟨concl.ctx, A⟩]
  | .orI2 => ∃ A B, concl.concl = .or A B ∧ prems = [⟨concl.ctx, B⟩]
  | .impE => ∃ A, prems = [⟨concl.ctx, A⟩, ⟨concl.ctx, .imp A concl.concl⟩]
  | .negE => ∃ A, prems = [⟨concl.ctx, A⟩, ⟨concl.ctx, .neg A⟩]
  | .andE1 => ∃ B, prems = [⟨concl.ctx, .and concl.concl B⟩]
  | .andE2 => ∃ A, prems = [⟨concl.ctx, .and A concl.concl⟩]
  | .orE =>
      ∃ A B,
        prems = [⟨concl.ctx, .or A B⟩, ⟨insert A concl.ctx, concl.concl⟩,
          ⟨insert B concl.ctx, concl.concl⟩]

/-- Every valid rule instance has premise count equal to `r.arity`. -/
theorem PLRule.IsInstance.length_eq_arity {Atom : Type u} [DecidableEq Atom]
    {r : PLRule} {prems : List (PLSequent Atom)} {concl : PLSequent Atom}
    (h : r.IsInstance prems concl) : prems.length = r.arity := by
  cases r with
  | ax => rcases h with ⟨rfl, _⟩; rfl
  | raa => rw [PLRule.IsInstance] at h; rw [h]; rfl
  | impI | andI | orI1 | orI2 =>
    rcases h with ⟨_, _, _, rfl⟩; rfl
  | negI =>
    rcases h with ⟨_, _, rfl⟩; rfl
  | impE | negE | andE1 | andE2 =>
    rcases h with ⟨_, rfl⟩; rfl
  | orE =>
    rcases h with ⟨_, _, rfl⟩; rfl

/-- Executable rule-instance checker for `RULES_PL` (`lap check -lang pl`). -/
def PLRule.checkInstance {Atom : Type u} [DecidableEq Atom]
    (r : PLRule) (prems : List (PLSequent Atom)) (concl : PLSequent Atom) : Bool :=
  match r, prems, concl with
  | .ax, [], ⟨Γ, A⟩ => decide (A ∈ Γ)
  | .raa, [p], ⟨Γ, A⟩ => decide (p = ⟨insert (.neg A) Γ, .falsum⟩)
  | .impI, [p], ⟨Γ, .imp A B⟩ => decide (p = ⟨insert A Γ, B⟩)
  | .negI, [p], ⟨Γ, .neg A⟩ => decide (p = ⟨insert A Γ, .falsum⟩)
  | .andI, [p₁, p₂], ⟨Γ, .and A B⟩ => decide (p₁ = ⟨Γ, A⟩ ∧ p₂ = ⟨Γ, B⟩)
  | .orI1, [p], ⟨Γ, .or A _⟩ => decide (p = ⟨Γ, A⟩)
  | .orI2, [p], ⟨Γ, .or _ B⟩ => decide (p = ⟨Γ, B⟩)
  | .impE, [p₁, p₂], ⟨Γ, B⟩ => decide (p₁.ctx = Γ ∧ p₂ = ⟨Γ, .imp p₁.concl B⟩)
  | .negE, [p₁, p₂], ⟨Γ, _⟩ => decide (p₁.ctx = Γ ∧ p₂ = ⟨Γ, .neg p₁.concl⟩)
  | .andE1, [⟨Γ', .and A _⟩], ⟨Γ, A'⟩ => decide (Γ' = Γ ∧ A = A')
  | .andE2, [⟨Γ', .and _ B⟩], ⟨Γ, B'⟩ => decide (Γ' = Γ ∧ B = B')
  | .orE, [⟨Γ₁, .or A B⟩, p₂, p₃], ⟨Γ, C⟩ =>
      decide (Γ₁ = Γ ∧ p₂ = ⟨insert A Γ, C⟩ ∧ p₃ = ⟨insert B Γ, C⟩)
  | _, _, _ => false

/-- Soundness and completeness of the computable `RULES_PL` instance checker. -/
theorem PLRule.checkInstance_eq_true_iff {Atom : Type u} [DecidableEq Atom]
    (r : PLRule) (prems : List (PLSequent Atom)) (concl : PLSequent Atom) :
    r.checkInstance prems concl = true ↔ r.IsInstance prems concl := by
  rcases concl with ⟨Γ, C⟩
  cases r with
  | ax =>
    rcases prems with _ | ⟨_, _⟩ <;> simp [checkInstance, IsInstance]
  | raa =>
    rcases prems with _ | ⟨p, _ | ⟨_, _⟩⟩ <;> simp [checkInstance, IsInstance]
  | impI | negI | orI1 | orI2 =>
    rcases prems with _ | ⟨p, _ | ⟨_, _⟩⟩ <;> cases C <;> simp [checkInstance, IsInstance]
  | andI =>
    rcases prems with _ | ⟨p₁, _ | ⟨p₂, _ | ⟨_, _⟩⟩⟩ <;>
      cases C <;> simp [checkInstance, IsInstance]
  | impE | negE =>
    rcases prems with _ | ⟨⟨Γ₁, A₁⟩, _ | ⟨p₂, _ | ⟨_, _⟩⟩⟩ <;> simp [checkInstance, IsInstance]
  | andE1 | andE2 =>
    rcases prems with _ | ⟨⟨Γ', F⟩, _ | ⟨_, _⟩⟩
    all_goals first
      | (simp [checkInstance, IsInstance]; done)
      | (cases F <;> simp [checkInstance, IsInstance])
  | orE =>
    rcases prems with _ | ⟨⟨Γ₁, F⟩, _ | ⟨p₂, _ | ⟨p₃, _ | ⟨_, _⟩⟩⟩⟩
    all_goals first
      | (simp [checkInstance, IsInstance]; done)
      | (cases F <;> simp [checkInstance, IsInstance])

/-! ### Definition 3.1: Candidate Trees, Valid Derivations, and Checker -/

/-- Candidate `N_PL` derivation triple `D = (s, R, (D₁, ..., Dₙ))` (Definition 3.1,
`main.tex:413-429`, `Derivation.java`). -/
inductive PLDerivationTree (Atom : Type u) : Type u where
  /-- A derivation node `(concl, rule, subderivs)`. -/
  | mk (concl : PLSequent Atom) (rule : PLRule) (subderivs : List (PLDerivationTree Atom))

namespace PLDerivationTree

variable {Atom : Type u}

/-- Conclusion sequent `s` of a candidate derivation triple. -/
def concl : PLDerivationTree Atom → PLSequent Atom
  | .mk s _ _ => s

/-- Inference rule `R` applied at the root of a candidate derivation triple. -/
def rule : PLDerivationTree Atom → PLRule
  | .mk _ r _ => r

/-- Immediate subderivations `(D₁, ..., Dₙ)` of a candidate derivation triple. -/
def subderivs : PLDerivationTree Atom → List (PLDerivationTree Atom)
  | .mk _ _ ds => ds

@[simp] theorem concl_mk (s : PLSequent Atom) (r : PLRule) (ds : List (PLDerivationTree Atom)) :
    (PLDerivationTree.mk s r ds).concl = s := by rfl
@[simp] theorem rule_mk (s : PLSequent Atom) (r : PLRule) (ds : List (PLDerivationTree Atom)) :
    (PLDerivationTree.mk s r ds).rule = r := by rfl
@[simp] theorem subderivs_mk (s : PLSequent Atom) (r : PLRule)
    (ds : List (PLDerivationTree Atom)) :
    (PLDerivationTree.mk s r ds).subderivs = ds := by rfl

/-- Number of nodes in a derivation tree (`main.tex:704`). -/
def nodeCount : PLDerivationTree Atom → ℕ
  | .mk _ _ ds => 1 + nodeCountList ds
where
  /-- Sum of node counts across a list of subderivations. -/
  nodeCountList : List (PLDerivationTree Atom) → ℕ
    | [] => 0
    | d :: ds => d.nodeCount + nodeCountList ds

/-- Definition 3.1 (`\label{def:der}`, `main.tex:413-429`): a candidate triple
`(s, R, (D₁, ..., Dₙ))` is a valid `N_PL` derivation iff `(R) (s₁ ... sₙ) / s` is an instance of
`R` (where `sᵢ = Dᵢ.concl`) and every immediate subderivation `Dᵢ` is a valid `N_PL` derivation. -/
inductive IsValid [DecidableEq Atom] : PLDerivationTree Atom → Prop where
  /-- Root validity matching Definition 3.1. -/
  | mk {s : PLSequent Atom} {r : PLRule} {ds : List (PLDerivationTree Atom)}
      (hinst : r.IsInstance (ds.map PLDerivationTree.concl) s)
      (hsub : ∀ d ∈ ds, d.IsValid) :
      IsValid (.mk s r ds)

/-- Recursive computable validity checker for candidate `N_PL` derivation trees (`lap check`). -/
def check [DecidableEq Atom] : PLDerivationTree Atom → Bool
  | .mk s r ds => r.checkInstance (ds.map concl) s && checkList ds
where
  /-- Check every subderivation in a list. -/
  checkList : List (PLDerivationTree Atom) → Bool
    | [] => true
    | d :: ds => d.check && checkList ds

private theorem checkList_eq_true_iff [DecidableEq Atom] (ds : List (PLDerivationTree Atom))
    (ih : ∀ d ∈ ds, d.check = true ↔ d.IsValid) :
    check.checkList ds = true ↔ ∀ d ∈ ds, d.IsValid := by
  induction ds with
  | nil => simp [check.checkList]
  | cons d ds ihds =>
    simp only [check.checkList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    rw [ih d List.mem_cons_self,
      ihds (fun d' hd' ↦ ih d' (List.mem_cons_of_mem d hd'))]

/-- **Soundness and completeness of the `N_PL` tree derivation checker.** -/
theorem check_eq_true_iff [DecidableEq Atom] (d : PLDerivationTree Atom) :
    d.check = true ↔ d.IsValid := by
  cases d with
  | mk s r ds =>
    have ih : ∀ d' ∈ ds, d'.check = true ↔ d'.IsValid := by
      intro d' hd'
      have hsz : sizeOf d' < sizeOf (PLDerivationTree.mk s r ds) := by
        have hmem := List.sizeOf_lt_of_mem hd'
        simp only [mk.sizeOf_spec]
        omega
      exact check_eq_true_iff d'
    simp only [check, Bool.and_eq_true, PLRule.checkInstance_eq_true_iff,
      checkList_eq_true_iff ds ih]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ .mk h₁ h₂, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
termination_by sizeOf d

end PLDerivationTree

/-- Derivability in `N_PL`: there exists a valid Definition 3.1 derivation tree with conclusion
`s`. -/
def PLDerivable {Atom : Type u} [DecidableEq Atom] (s : PLSequent Atom) : Prop :=
  ∃ d : PLDerivationTree Atom, d.concl = s ∧ d.IsValid

/-! ### Linear Derivation Format and View Correspondence (Sections 3.3–3.5) -/

/-- One numbered step in LAP's linear derivation syntax (`main.tex:548-565`):
`<number>. <sequent> (<rule>) <premises>.` using 0-based indices into earlier steps. -/
@[ext] structure PLLinearStep (Atom : Type u) where
  /-- Sequent derived at this line. -/
  concl : PLSequent Atom
  /-- Rule name applied at this line. -/
  rule : PLRule
  /-- Indices of previously derived premise lines (strictly less than the current line index). -/
  premises : List ℕ

/-- Check whether step `i` of a linear PL derivation validly applies its rule to earlier steps. -/
def checkPLLinearStep {Atom : Type u} [DecidableEq Atom]
    (steps : List (PLLinearStep Atom)) (i : ℕ) (step : PLLinearStep Atom) : Bool :=
  if step.premises.all (fun j ↦ decide (j < i)) then
    let premSeqs := step.premises.filterMap (fun j ↦ (steps[j]?).map PLLinearStep.concl)
    step.rule.checkInstance premSeqs step.concl
  else
    false

/-- Check an entire non-empty linear PL derivation (`lap check -lang pl`). -/
def checkPLLinear {Atom : Type u} [DecidableEq Atom] (steps : List (PLLinearStep Atom)) : Bool :=
  !steps.isEmpty &&
    (steps.zipIdx.all fun ⟨step, i⟩ ↦ checkPLLinearStep steps i step)

/-- Reconstruct the Definition 3.1 derivation tree for line `i` of a checked linear derivation
(`main.tex:690-696`). -/
def plLinearStepToTree {Atom : Type u} (steps : List (PLLinearStep Atom)) :
    ℕ → Option (PLDerivationTree Atom)
  | i =>
    match steps[i]? with
    | none => none
    | some step =>
      if h : step.premises.all (fun j ↦ decide (j < i)) then
        let sub := step.premises.attach.filterMap fun ⟨j, hj⟩ ↦
          have : j < i := by
            have hall := List.all_eq_true.1 h j hj
            exact of_decide_eq_true hall
          plLinearStepToTree steps j
        some (.mk step.concl step.rule sub)
      else
        none
termination_by i => i

/-- Build the root Definition 3.1 derivation tree of a non-empty linear PL derivation. -/
def plLinearToTree {Atom : Type u} (steps : List (PLLinearStep Atom)) :
    Option (PLDerivationTree Atom) :=
  if steps.isEmpty then none else plLinearStepToTree steps (steps.length - 1)

private theorem plLinearStepToTree_valid {Atom : Type u} [DecidableEq Atom]
    (steps : List (PLLinearStep Atom))
    (hsteps : ∀ k (step : PLLinearStep Atom),
      steps[k]? = some step → checkPLLinearStep steps k step = true) :
    ∀ (i : ℕ) (step : PLLinearStep Atom), steps[i]? = some step →
      ∃ d : PLDerivationTree Atom,
        plLinearStepToTree steps i = some d ∧ d.concl = step.concl ∧ d.IsValid := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro step hstep
    have hchk := hsteps i step hstep
    unfold checkPLLinearStep at hchk
    split at hchk
    · rename_i hlt
      have hlt' : ∀ j ∈ step.premises, j < i :=
        fun j hj ↦ of_decide_eq_true (List.all_eq_true.1 hlt j hj)
      have hi_lt : i < steps.length := (List.getElem?_eq_some_iff.1 hstep).1
      let sub : List (PLDerivationTree Atom) :=
        step.premises.attach.filterMap fun ⟨j, hj⟩ ↦ plLinearStepToTree steps j
      have hsub_map :
          sub.map PLDerivationTree.concl =
            step.premises.filterMap (fun j ↦ (steps[j]?).map PLLinearStep.concl) := by
        have haux : ∀ (l : List ℕ), (∀ j ∈ l, j < i) →
            (l.attach.filterMap fun ⟨j, _⟩ ↦ plLinearStepToTree steps j).map
              PLDerivationTree.concl =
              l.filterMap (fun j ↦ (steps[j]?).map PLLinearStep.concl) := by
          intro l hl
          induction l with
          | nil => rfl
          | cons j js ihjs =>
            have hj_lt : j < i := hl j List.mem_cons_self
            have hj_len : j < steps.length := Nat.lt_trans hj_lt hi_lt
            have hjs_lt : ∀ k ∈ js, k < i := fun k hk ↦ hl k (List.mem_cons_of_mem j hk)
            obtain ⟨dj, hdj_eq, hdj_concl, _⟩ :=
              ih j hj_lt steps[j] (List.getElem?_eq_getElem hj_len)
            have hstep_j : steps[j]? = some steps[j] := List.getElem?_eq_getElem hj_len
            simp only [List.attach_cons, List.filterMap_cons, hdj_eq, hstep_j, Option.map_some,
              List.map_cons, hdj_concl, List.filterMap_map]
            congr 1
            simpa [Function.comp_def] using ihjs hjs_lt
        exact haux step.premises hlt'
      have hsub_valid : ∀ d ∈ sub, d.IsValid := by
        intro d hd
        simp only [sub, List.mem_filterMap, List.mem_attach, true_and, Subtype.exists] at hd
        obtain ⟨j, hj, hdj⟩ := hd
        have hj_lt : j < i := hlt' j hj
        have hj_len : j < steps.length := Nat.lt_trans hj_lt hi_lt
        obtain ⟨d', hd'_eq, _, hd'_valid⟩ := ih j hj_lt steps[j] (List.getElem?_eq_getElem hj_len)
        rw [hd'_eq] at hdj
        cases hdj
        exact hd'_valid
      have hinst : step.rule.IsInstance (sub.map PLDerivationTree.concl) step.concl := by
        rw [hsub_map]
        exact (PLRule.checkInstance_eq_true_iff _ _ _).1 hchk
      refine ⟨.mk step.concl step.rule sub, ?_, rfl, .mk hinst hsub_valid⟩
      rw [plLinearStepToTree]
      simp [hstep, hlt, sub]
    · simp at hchk

/-- **Soundness of LAP's linear PL derivation checker** (`main.tex:690-696`): every linear
derivation accepted by `checkPLLinear` compiles to a valid Definition 3.1 derivation tree whose
conclusion is the final step's sequent. -/
theorem isValid_plLinearToTree {Atom : Type u} [DecidableEq Atom]
    (steps : List (PLLinearStep Atom)) (h : checkPLLinear steps = true) :
    ∃ (last : PLLinearStep Atom) (d : PLDerivationTree Atom),
      steps.getLast? = some last ∧
      plLinearToTree steps = some d ∧
      d.concl = last.concl ∧
      d.IsValid := by
  simp only [checkPLLinear, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at h
  obtain ⟨hne, hall⟩ := h
  have hsteps : ∀ k step, steps[k]? = some step → checkPLLinearStep steps k step = true := by
    intro k step hk
    have hmem : (step, k) ∈ steps.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simpa using hk
    exact hall (step, k) hmem
  have hlen : 0 < steps.length := List.length_pos_iff.2 hne
  have hlast_idx : steps[steps.length - 1]? = some steps[steps.length - 1] :=
    List.getElem?_eq_getElem (Nat.sub_lt hlen Nat.zero_lt_one)
  obtain ⟨d, hd_eq, hd_concl, hd_valid⟩ :=
    plLinearStepToTree_valid steps hsteps (steps.length - 1) steps[steps.length - 1] hlast_idx
  refine ⟨steps[steps.length - 1], d, ?_, ?_, hd_concl, hd_valid⟩
  · rw [List.getLast?_eq_getElem?]
    exact hlast_idx
  · have hemp : steps.isEmpty = false := List.isEmpty_eq_false_iff.2 hne
    simp [plLinearToTree, hemp, hd_eq]

/-- Flatten a Definition 3.1 derivation tree into LAP's post-order linear view (Section 3.4,
`main.tex:593-617`), returning the appended step list and the root's line index. -/
def plTreeToLinearAux {Atom : Type u} :
    PLDerivationTree Atom → List (PLLinearStep Atom) → List (PLLinearStep Atom) × ℕ
  | .mk s r ds, acc =>
    let res := plTreeListToLinear ds acc
    (res.1 ++ [⟨s, r, res.2⟩], res.1.length)
where
  /-- Flatten a list of immediate subderivations into linear steps and collect their indices. -/
  plTreeListToLinear :
      List (PLDerivationTree Atom) → List (PLLinearStep Atom) →
        List (PLLinearStep Atom) × List ℕ
    | [], acc => (acc, [])
    | d :: ds, acc =>
      let r₁ := plTreeToLinearAux d acc
      let r₂ := plTreeListToLinear ds r₁.1
      (r₂.1, r₁.2 :: r₂.2)

/-- Convert a Definition 3.1 derivation tree to LAP's linear derivation view (`-view linear`). -/
def plTreeToLinear {Atom : Type u} (d : PLDerivationTree Atom) : List (PLLinearStep Atom) :=
  (plTreeToLinearAux d []).1

private theorem checkPLLinearStep_append {Atom : Type u} [DecidableEq Atom]
    (l ext : List (PLLinearStep Atom)) (k : ℕ) (step : PLLinearStep Atom)
    (hk : k < l.length) (hchk : checkPLLinearStep l k step = true) :
    checkPLLinearStep (l ++ ext) k step = true := by
  unfold checkPLLinearStep at hchk ⊢
  split at hchk
  · rename_i hlt
    simp only [hlt, ↓reduceIte]
    have hfm :
        step.premises.filterMap (fun j ↦ ((l ++ ext)[j]?).map PLLinearStep.concl) =
          step.premises.filterMap (fun j ↦ (l[j]?).map PLLinearStep.concl) := by
      apply List.filterMap_congr
      intro j hj
      have hjl : j < l.length :=
        Nat.lt_trans (of_decide_eq_true (List.all_eq_true.1 hlt j hj)) hk
      rw [List.getElem?_append_left hjl]
    rw [hfm]
    exact hchk
  · simp at hchk

private theorem plTreeToLinearAux_props {Atom : Type u} [DecidableEq Atom]
    (d : PLDerivationTree Atom) (acc : List (PLLinearStep Atom))
    (hd : d.IsValid)
    (hacc : ∀ k step, acc[k]? = some step → checkPLLinearStep acc k step = true) :
    (∃ suffix, (plTreeToLinearAux d acc).1 = acc ++ suffix) ∧
      (plTreeToLinearAux d acc).1.length = acc.length + d.nodeCount ∧
      (plTreeToLinearAux d acc).2 = acc.length + d.nodeCount - 1 ∧
      (plTreeToLinearAux d acc).1[(plTreeToLinearAux d acc).2]? =
        some ⟨d.concl, d.rule, (plTreeToLinearAux.plTreeListToLinear d.subderivs acc).2⟩ ∧
      (∀ k step, (plTreeToLinearAux d acc).1[k]? = some step →
        checkPLLinearStep (plTreeToLinearAux d acc).1 k step = true) := by
  cases d with
  | mk s r ds =>
    cases hd with
    | mk hinst hsub =>
      have hlist :
          ∀ (l : List (PLDerivationTree Atom)) (a : List (PLLinearStep Atom)),
            (∀ d' ∈ l, d'.IsValid) →
            (∀ d' ∈ l, sizeOf d' < sizeOf (PLDerivationTree.mk s r ds)) →
            (∀ k step, a[k]? = some step → checkPLLinearStep a k step = true) →
            (∃ suf, (plTreeToLinearAux.plTreeListToLinear l a).1 = a ++ suf) ∧
              (plTreeToLinearAux.plTreeListToLinear l a).1.length =
                a.length + PLDerivationTree.nodeCount.nodeCountList l ∧
              (∀ j ∈ (plTreeToLinearAux.plTreeListToLinear l a).2,
                j < (plTreeToLinearAux.plTreeListToLinear l a).1.length) ∧
              (plTreeToLinearAux.plTreeListToLinear l a).2.filterMap
                (fun j ↦ ((plTreeToLinearAux.plTreeListToLinear l a).1[j]?).map
                  PLLinearStep.concl) =
                l.map PLDerivationTree.concl ∧
              (∀ k step, (plTreeToLinearAux.plTreeListToLinear l a).1[k]? = some step →
                checkPLLinearStep (plTreeToLinearAux.plTreeListToLinear l a).1 k step = true) := by
        intro l
        induction l with
        | nil =>
          intro a _ _ ha
          exact ⟨⟨[], by simp [plTreeToLinearAux.plTreeListToLinear]⟩,
            by simp [plTreeToLinearAux.plTreeListToLinear,
              PLDerivationTree.nodeCount.nodeCountList],
            by simp [plTreeToLinearAux.plTreeListToLinear],
            by simp [plTreeToLinearAux.plTreeListToLinear], ha⟩
        | cons d' ds' ihl =>
          intro a hl_val hl_sz ha
          have hd'_val := hl_val d' List.mem_cons_self
          have hd'_sz := hl_sz d' List.mem_cons_self
          have h1 := plTreeToLinearAux_props d' a hd'_val ha
          obtain ⟨⟨suf₁, hsuf₁⟩, hlen₁, hidx₁, hget₁, hchk₁⟩ := h1
          have h2 := ihl (plTreeToLinearAux d' a).1
            (fun x hx ↦ hl_val x (List.mem_cons_of_mem d' hx))
            (fun x hx ↦ hl_sz x (List.mem_cons_of_mem d' hx))
            hchk₁
          obtain ⟨⟨suf₂, hsuf₂⟩, hlen₂, hlt₂, hmap₂, hchk₂⟩ := h2
          have hd'_pos : 0 < d'.nodeCount := by
            cases d'; simp [PLDerivationTree.nodeCount]
          have hidx₁_lt₁ : (plTreeToLinearAux d' a).2 < (plTreeToLinearAux d' a).1.length := by
            omega
          have hidx₁_lt₂ :
              (plTreeToLinearAux d' a).2 < (plTreeToLinearAux.plTreeListToLinear ds'
                (plTreeToLinearAux d' a).1).1.length := by
            rw [hsuf₂, List.length_append]
            omega
          have hget₁' :
              (plTreeToLinearAux.plTreeListToLinear ds'
                (plTreeToLinearAux d' a).1).1[(plTreeToLinearAux d' a).2]? =
                some ⟨d'.concl, d'.rule,
                  (plTreeToLinearAux.plTreeListToLinear d'.subderivs a).2⟩ := by
            rw [hsuf₂, List.getElem?_append_left hidx₁_lt₁]
            exact hget₁
          refine ⟨⟨suf₁ ++ suf₂, ?_⟩, ?_, ?_, ?_, hchk₂⟩
          · change (plTreeToLinearAux.plTreeListToLinear ds' (plTreeToLinearAux d' a).1).1 =
              a ++ (suf₁ ++ suf₂)
            rw [hsuf₂, hsuf₁, List.append_assoc]
          · simp only [plTreeToLinearAux.plTreeListToLinear,
              PLDerivationTree.nodeCount.nodeCountList, hlen₂, hlen₁, Nat.add_assoc]
          · intro j hj
            simp only [plTreeToLinearAux.plTreeListToLinear, List.mem_cons] at hj
            rcases hj with rfl | hj
            · exact hidx₁_lt₂
            · exact hlt₂ j hj
          · simp only [plTreeToLinearAux.plTreeListToLinear, List.filterMap_cons, hget₁',
              Option.map_some, List.map_cons, hmap₂]
      have hds_sz : ∀ d' ∈ ds, sizeOf d' < sizeOf (PLDerivationTree.mk s r ds) := by
        intro d' hd'
        have hmem := List.sizeOf_lt_of_mem hd'
        simp only [PLDerivationTree.mk.sizeOf_spec]
        omega
      obtain ⟨⟨suf, hsuf⟩, hlen, hlt, hmap, hchk⟩ := hlist ds acc hsub hds_sz hacc
      let out := plTreeToLinearAux.plTreeListToLinear ds acc
      let lastStep : PLLinearStep Atom := ⟨s, r, out.2⟩
      have hlen_res :
          (out.1 ++ [lastStep]).length =
            acc.length + (PLDerivationTree.mk s r ds).nodeCount := by
        simp only [List.length_append, List.length_singleton, PLDerivationTree.nodeCount,
          out, hlen]
        omega
      have hidx_eq : out.1.length = acc.length + (PLDerivationTree.mk s r ds).nodeCount - 1 := by
        simp only [PLDerivationTree.nodeCount, out, hlen]
        omega
      have hget_last : (out.1 ++ [lastStep])[out.1.length]? = some lastStep := by
        simp
      have hchk_all : ∀ k step,
          (out.1 ++ [lastStep])[k]? = some step →
          checkPLLinearStep (out.1 ++ [lastStep]) k step = true := by
        intro k step hk
        by_cases hkl : k < out.1.length
        · rw [List.getElem?_append_left hkl] at hk
          exact checkPLLinearStep_append out.1 [lastStep] k step hkl (hchk k step hk)
        · have hk_eq : k = out.1.length := by
            have hklen := (List.getElem?_eq_some_iff.1 hk).1
            simp only [List.length_append, List.length_singleton] at hklen
            omega
          subst hk_eq
          rw [hget_last] at hk
          cases hk
          unfold checkPLLinearStep
          have hall_lt : out.2.all (fun j ↦ decide (j < out.1.length)) = true :=
            List.all_eq_true.2 fun j hj ↦ decide_eq_true (hlt j hj)
          simp only [lastStep, hall_lt, ↓reduceIte]
          have hfm :
              out.2.filterMap (fun j ↦ ((out.1 ++ [lastStep])[j]?).map PLLinearStep.concl) =
                ds.map PLDerivationTree.concl := by
            rw [← hmap]
            apply List.filterMap_congr
            intro j hj
            rw [List.getElem?_append_left (hlt j hj)]
          rw [hfm]
          exact (PLRule.checkInstance_eq_true_iff r (ds.map PLDerivationTree.concl) s).2 hinst
      exact ⟨⟨suf ++ [lastStep], by simp [plTreeToLinearAux, out, lastStep, hsuf]⟩,
        hlen_res, hidx_eq, hget_last, hchk_all⟩
termination_by sizeOf d

/-- **Completeness of LAP's linear view** (Section 3.4, `main.tex:593-617`): every valid
Definition 3.1 derivation tree flattens into a valid linear derivation of length `d.nodeCount`
whose final step has conclusion `d.concl`. -/
theorem checkPLLinear_plTreeToLinear {Atom : Type u} [DecidableEq Atom]
    (d : PLDerivationTree Atom) (hd : d.IsValid) :
    checkPLLinear (plTreeToLinear d) = true ∧
      (plTreeToLinear d).length = d.nodeCount ∧
      ((plTreeToLinear d).getLast?).map PLLinearStep.concl = some d.concl := by
  have hprops := plTreeToLinearAux_props d [] hd (by simp)
  obtain ⟨_, hlen, hidx, hget, hchk⟩ := hprops
  simp only [List.length_nil, Nat.zero_add] at hlen hidx
  have hpos : 0 < d.nodeCount := by
    cases d; simp [PLDerivationTree.nodeCount]
  have hne : plTreeToLinear d ≠ [] := by
    intro hemp
    have : (plTreeToLinear d).length = 0 := by simp [hemp]
    rw [plTreeToLinear] at this
    omega
  refine ⟨?_, hlen, ?_⟩
  · simp only [checkPLLinear, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true]
    refine ⟨hne, fun ⟨step, k⟩ hmem ↦ ?_⟩
    have hgetk : (plTreeToLinear d)[k]? = some step := by
      have := (List.mem_zipIdx_iff_getElem?.1 hmem)
      simpa using this
    exact hchk k step hgetk
  · rw [List.getLast?_eq_getElem?]
    simp only [plTreeToLinear, hlen]
    rw [← hidx, hget]
    rfl

/-! ### Soundness of `N_PL` -/

/-- Every rule of `RULES_PL` preserves semantic validity. -/
theorem PLRule.sound {Atom : Type u} [DecidableEq Atom]
    {r : PLRule} {prems : List (PLSequent Atom)} {concl : PLSequent Atom}
    (hinst : r.IsInstance prems concl)
    (hprems : ∀ p ∈ prems, p.SemanticallyValid) :
    concl.SemanticallyValid := by
  intro v hv
  cases r with
  | ax =>
    rcases hinst with ⟨_, hmem⟩
    exact hv concl.concl hmem
  | raa =>
    rw [PLRule.IsInstance] at hinst
    have hp := hprems _ (by rw [hinst]; exact List.mem_cons_self)
    cases hval : concl.concl.eval v with
    | true => rfl
    | false =>
      have hbot := hp v (fun φ hφ ↦ by
        rcases Finset.mem_insert.1 hφ with rfl | hφ
        · simp [hval]
        · exact hv φ hφ)
      simp at hbot
  | impI =>
    rcases hinst with ⟨A, B, hconcl, hprems_eq⟩
    have hp := hprems _ (by rw [hprems_eq]; exact List.mem_cons_self)
    rw [hconcl, PLFormula.eval_imp]
    cases hA : A.eval v with
    | false => rfl
    | true =>
      have hB := hp v (fun φ hφ ↦ by
        rcases Finset.mem_insert.1 hφ with rfl | hφ
        · exact hA
        · exact hv φ hφ)
      simp [hB]
  | negI =>
    rcases hinst with ⟨A, hconcl, hprems_eq⟩
    have hp := hprems _ (by rw [hprems_eq]; exact List.mem_cons_self)
    rw [hconcl, PLFormula.eval_neg]
    cases hA : A.eval v with
    | false => rfl
    | true =>
      have hbot := hp v (fun φ hφ ↦ by
        rcases Finset.mem_insert.1 hφ with rfl | hφ
        · exact hA
        · exact hv φ hφ)
      simp at hbot
  | andI =>
    rcases hinst with ⟨A, B, hconcl, hprems_eq⟩
    have hA := hprems ⟨concl.ctx, A⟩ (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    have hB := hprems ⟨concl.ctx, B⟩
      (by rw [hprems_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self) v hv
    rw [hconcl, PLFormula.eval_and, hA, hB]
    rfl
  | orI1 =>
    rcases hinst with ⟨A, B, hconcl, hprems_eq⟩
    have hA := hprems ⟨concl.ctx, A⟩ (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    rw [hconcl, PLFormula.eval_or, hA]
    rfl
  | orI2 =>
    rcases hinst with ⟨A, B, hconcl, hprems_eq⟩
    have hB := hprems ⟨concl.ctx, B⟩ (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    rw [hconcl, PLFormula.eval_or, hB, Bool.or_true]
  | impE =>
    rcases hinst with ⟨A, hprems_eq⟩
    have hA := hprems ⟨concl.ctx, A⟩ (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    have hAB := hprems ⟨concl.ctx, .imp A concl.concl⟩
      (by rw [hprems_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self) v hv
    simp only [PLFormula.eval_imp, hA, Bool.not_true, Bool.false_or] at hAB
    exact hAB
  | negE =>
    rcases hinst with ⟨A, hprems_eq⟩
    have hA := hprems ⟨concl.ctx, A⟩ (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    have hnA := hprems ⟨concl.ctx, .neg A⟩
      (by rw [hprems_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self) v hv
    simp [hA] at hnA
  | andE1 =>
    rcases hinst with ⟨B, hprems_eq⟩
    have hAB := hprems ⟨concl.ctx, .and concl.concl B⟩
      (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    simp only [PLFormula.eval_and, Bool.and_eq_true] at hAB
    exact hAB.1
  | andE2 =>
    rcases hinst with ⟨A, hprems_eq⟩
    have hAB := hprems ⟨concl.ctx, .and A concl.concl⟩
      (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    simp only [PLFormula.eval_and, Bool.and_eq_true] at hAB
    exact hAB.2
  | orE =>
    rcases hinst with ⟨A, B, hprems_eq⟩
    have hAB := hprems ⟨concl.ctx, .or A B⟩ (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    have hAC := hprems ⟨insert A concl.ctx, concl.concl⟩
      (by rw [hprems_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    have hBC := hprems ⟨insert B concl.ctx, concl.concl⟩ (by
      rw [hprems_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [PLFormula.eval_or, Bool.or_eq_true] at hAB
    rcases hAB with hA | hB
    · exact hAC v (fun φ hφ ↦ by
        rcases Finset.mem_insert.1 hφ with rfl | hφ
        · exact hA
        · exact hv φ hφ)
    · exact hBC v (fun φ hφ ↦ by
        rcases Finset.mem_insert.1 hφ with rfl | hφ
        · exact hB
        · exact hv φ hφ)

/-- **Soundness of `N_PL` derivations**: every valid Definition 3.1 derivation tree proves a
semantically valid sequent. -/
theorem PLDerivationTree.sound {Atom : Type u} [DecidableEq Atom]
    {d : PLDerivationTree Atom} (hd : d.IsValid) :
    d.concl.SemanticallyValid := by
  induction hd with
  | mk hinst _ ih =>
    apply PLRule.sound hinst
    intro p hp
    rcases List.mem_map.1 hp with ⟨d', hd', rfl⟩
    exact ih d' hd'

/-- **Soundness of `N_PL` derivability.** -/
theorem pl_soundness {Atom : Type u} [DecidableEq Atom] {s : PLSequent Atom}
    (h : PLDerivable s) : s.SemanticallyValid := by
  rcases h with ⟨d, rfl, hd⟩
  exact PLDerivationTree.sound hd

/-! ### Derived Rules and Completeness of `N_PL` -/

section DerivedRules

variable {Atom : Type u} [DecidableEq Atom]

private theorem map_eq_singleton {α β : Type*} {f : α → β} {l : List α} {b : β}
    (h : l.map f = [b]) : ∃ a, l = [a] ∧ f a = b := by
  cases l with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => exact ⟨a, rfl, by simpa using h⟩
    | cons _ _ => simp at h

private theorem map_eq_pair {α β : Type*} {f : α → β} {l : List α} {b₁ b₂ : β}
    (h : l.map f = [b₁, b₂]) : ∃ a₁ a₂, l = [a₁, a₂] ∧ f a₁ = b₁ ∧ f a₂ = b₂ := by
  cases l with
  | nil => simp at h
  | cons a₁ t =>
    cases t with
    | nil => simp at h
    | cons a₂ t' =>
      cases t' with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
        exact ⟨a₁, a₂, rfl, h.1, h.2⟩
      | cons _ _ => simp at h

private theorem map_eq_triple {α β : Type*} {f : α → β} {l : List α} {b₁ b₂ b₃ : β}
    (h : l.map f = [b₁, b₂, b₃]) :
    ∃ a₁ a₂ a₃, l = [a₁, a₂, a₃] ∧ f a₁ = b₁ ∧ f a₂ = b₂ ∧ f a₃ = b₃ := by
  cases l with
  | nil => simp at h
  | cons a₁ t =>
    cases t with
    | nil => simp at h
    | cons a₂ t' =>
      cases t' with
      | nil => simp at h
      | cons a₃ t'' =>
        cases t'' with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
          exact ⟨a₁, a₂, a₃, rfl, h.1, h.2.1, h.2.2⟩
        | cons _ _ => simp at h

private theorem plDerivable_ax {Γ : Finset (PLFormula Atom)} {A : PLFormula Atom} (hA : A ∈ Γ) :
    PLDerivable ⟨Γ, A⟩ :=
  ⟨.mk ⟨Γ, A⟩ .ax [], rfl, .mk ⟨rfl, hA⟩ (by simp)⟩

private theorem plDerivable_raa {Γ : Finset (PLFormula Atom)} {A : PLFormula Atom}
    (h : PLDerivable ⟨insert (.neg A) Γ, .falsum⟩) : PLDerivable ⟨Γ, A⟩ := by
  rcases h with ⟨d, hc, hd⟩
  refine ⟨.mk ⟨Γ, A⟩ .raa [d], rfl, .mk ?_ (by simp [hd])⟩
  simp [PLRule.IsInstance, hc]

private theorem plDerivable_impI {Γ : Finset (PLFormula Atom)} {A B : PLFormula Atom}
    (h : PLDerivable ⟨insert A Γ, B⟩) : PLDerivable ⟨Γ, .imp A B⟩ := by
  rcases h with ⟨d, hconcl, hd⟩
  refine ⟨.mk ⟨Γ, .imp A B⟩ .impI [d], rfl, .mk ?_ (by simp [hd])⟩
  exact ⟨A, B, rfl, by simp [hconcl]⟩

private theorem plDerivable_negI {Γ : Finset (PLFormula Atom)} {A : PLFormula Atom}
    (h : PLDerivable ⟨insert A Γ, .falsum⟩) : PLDerivable ⟨Γ, .neg A⟩ := by
  rcases h with ⟨d, hconcl, hd⟩
  refine ⟨.mk ⟨Γ, .neg A⟩ .negI [d], rfl, .mk ?_ (by simp [hd])⟩
  exact ⟨A, rfl, by simp [hconcl]⟩

private theorem plDerivable_andI {Γ : Finset (PLFormula Atom)} {A B : PLFormula Atom}
    (hA : PLDerivable ⟨Γ, A⟩) (hB : PLDerivable ⟨Γ, B⟩) : PLDerivable ⟨Γ, .and A B⟩ := by
  rcases hA with ⟨d₁, hc₁, hv₁⟩
  rcases hB with ⟨d₂, hc₂, hv₂⟩
  refine ⟨.mk ⟨Γ, .and A B⟩ .andI [d₁, d₂], rfl, .mk ?_ ?_⟩
  · exact ⟨A, B, rfl, by simp [hc₁, hc₂]⟩
  · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> assumption

private theorem plDerivable_orI1 {Γ : Finset (PLFormula Atom)} {A B : PLFormula Atom}
    (hA : PLDerivable ⟨Γ, A⟩) : PLDerivable ⟨Γ, .or A B⟩ := by
  rcases hA with ⟨d, hc, hv⟩
  refine ⟨.mk ⟨Γ, .or A B⟩ .orI1 [d], rfl, .mk ?_ (by simp [hv])⟩
  exact ⟨A, B, rfl, by simp [hc]⟩

private theorem plDerivable_orI2 {Γ : Finset (PLFormula Atom)} {A B : PLFormula Atom}
    (hB : PLDerivable ⟨Γ, B⟩) : PLDerivable ⟨Γ, .or A B⟩ := by
  rcases hB with ⟨d, hc, hv⟩
  refine ⟨.mk ⟨Γ, .or A B⟩ .orI2 [d], rfl, .mk ?_ (by simp [hv])⟩
  exact ⟨A, B, rfl, by simp [hc]⟩

private theorem plDerivable_impE {Γ : Finset (PLFormula Atom)} {A B : PLFormula Atom}
    (hA : PLDerivable ⟨Γ, A⟩) (hAB : PLDerivable ⟨Γ, .imp A B⟩) : PLDerivable ⟨Γ, B⟩ := by
  rcases hA with ⟨d₁, hc₁, hv₁⟩
  rcases hAB with ⟨d₂, hc₂, hv₂⟩
  refine ⟨.mk ⟨Γ, B⟩ .impE [d₁, d₂], rfl, .mk ?_ ?_⟩
  · exact ⟨A, by simp [hc₁, hc₂]⟩
  · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> assumption

private theorem plDerivable_negE {Γ : Finset (PLFormula Atom)} {A B : PLFormula Atom}
    (hA : PLDerivable ⟨Γ, A⟩) (hnA : PLDerivable ⟨Γ, .neg A⟩) : PLDerivable ⟨Γ, B⟩ := by
  rcases hA with ⟨d₁, hc₁, hv₁⟩
  rcases hnA with ⟨d₂, hc₂, hv₂⟩
  refine ⟨.mk ⟨Γ, B⟩ .negE [d₁, d₂], rfl, .mk ?_ ?_⟩
  · exact ⟨A, by simp [hc₁, hc₂]⟩
  · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> assumption

private theorem plDerivable_andE1 {Γ : Finset (PLFormula Atom)} {A B : PLFormula Atom}
    (hAB : PLDerivable ⟨Γ, .and A B⟩) : PLDerivable ⟨Γ, A⟩ := by
  rcases hAB with ⟨d, hc, hv⟩
  refine ⟨.mk ⟨Γ, A⟩ .andE1 [d], rfl, .mk ?_ (by simp [hv])⟩
  exact ⟨B, by simp [hc]⟩

private theorem plDerivable_andE2 {Γ : Finset (PLFormula Atom)} {A B : PLFormula Atom}
    (hAB : PLDerivable ⟨Γ, .and A B⟩) : PLDerivable ⟨Γ, B⟩ := by
  rcases hAB with ⟨d, hc, hv⟩
  refine ⟨.mk ⟨Γ, B⟩ .andE2 [d], rfl, .mk ?_ (by simp [hv])⟩
  exact ⟨A, by simp [hc]⟩

private theorem plDerivable_orE {Γ : Finset (PLFormula Atom)} {A B C : PLFormula Atom}
    (hAB : PLDerivable ⟨Γ, .or A B⟩)
    (hAC : PLDerivable ⟨insert A Γ, C⟩)
    (hBC : PLDerivable ⟨insert B Γ, C⟩) : PLDerivable ⟨Γ, C⟩ := by
  rcases hAB with ⟨d₁, hc₁, hv₁⟩
  rcases hAC with ⟨d₂, hc₂, hv₂⟩
  rcases hBC with ⟨d₃, hc₃, hv₃⟩
  refine ⟨.mk ⟨Γ, C⟩ .orE [d₁, d₂, d₃], rfl, .mk ?_ ?_⟩
  · exact ⟨A, B, by simp [hc₁, hc₂, hc₃]⟩
  · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> assumption

/-- Weakening of the context in `N_PL`. -/
theorem PLDerivable.weaken {Γ Δ : Finset (PLFormula Atom)} {A : PLFormula Atom}
    (hsub : Γ ⊆ Δ) (h : PLDerivable ⟨Γ, A⟩) : PLDerivable ⟨Δ, A⟩ := by
  rcases h with ⟨d, hconcl, hd⟩
  have hgen : ∀ {d : PLDerivationTree Atom}, d.IsValid →
      ∀ Δ, d.concl.ctx ⊆ Δ → PLDerivable ⟨Δ, d.concl.concl⟩ := by
    intro d hd
    induction hd with
    | @mk s r ds hinst _ ih =>
      intro Δ hsub'
      rcases s with ⟨Γ₀, C⟩
      simp only [PLDerivationTree.concl] at hsub' ⊢
      cases r with
      | ax => exact plDerivable_ax (hsub' hinst.2)
      | raa =>
        obtain ⟨d₁, rfl, h₁⟩ := map_eq_singleton hinst
        have w₁ := ih d₁ List.mem_cons_self (insert (.neg C) Δ)
          (by rw [h₁]; exact Finset.insert_subset_insert _ hsub')
        rw [h₁] at w₁
        exact plDerivable_raa w₁
      | impI =>
        rcases hinst with ⟨A₀, B₀, hC, hds⟩
        obtain ⟨d₁, rfl, h₁⟩ := map_eq_singleton hds
        have w₁ := ih d₁ List.mem_cons_self (insert A₀ Δ)
          (by rw [h₁]; exact Finset.insert_subset_insert _ hsub')
        rw [h₁] at w₁
        dsimp at hC; subst hC
        exact plDerivable_impI w₁
      | negI =>
        rcases hinst with ⟨A₀, hC, hds⟩
        obtain ⟨d₁, rfl, h₁⟩ := map_eq_singleton hds
        have w₁ := ih d₁ List.mem_cons_self (insert A₀ Δ)
          (by rw [h₁]; exact Finset.insert_subset_insert _ hsub')
        rw [h₁] at w₁
        dsimp at hC; subst hC
        exact plDerivable_negI w₁
      | andI =>
        rcases hinst with ⟨A₀, B₀, hC, hds⟩
        obtain ⟨d₁, d₂, rfl, h₁, h₂⟩ := map_eq_pair hds
        have w₁ := ih d₁ List.mem_cons_self Δ (by rw [h₁]; exact hsub')
        have w₂ := ih d₂ (List.mem_cons_of_mem _ List.mem_cons_self) Δ (by rw [h₂]; exact hsub')
        rw [h₁] at w₁; rw [h₂] at w₂
        dsimp at hC; subst hC
        exact plDerivable_andI w₁ w₂
      | orI1 =>
        rcases hinst with ⟨A₀, B₀, hC, hds⟩
        obtain ⟨d₁, rfl, h₁⟩ := map_eq_singleton hds
        have w₁ := ih d₁ List.mem_cons_self Δ (by rw [h₁]; exact hsub')
        rw [h₁] at w₁
        dsimp at hC; subst hC
        exact plDerivable_orI1 w₁
      | orI2 =>
        rcases hinst with ⟨A₀, B₀, hC, hds⟩
        obtain ⟨d₁, rfl, h₁⟩ := map_eq_singleton hds
        have w₁ := ih d₁ List.mem_cons_self Δ (by rw [h₁]; exact hsub')
        rw [h₁] at w₁
        dsimp at hC; subst hC
        exact plDerivable_orI2 w₁
      | impE =>
        rcases hinst with ⟨A₀, hds⟩
        obtain ⟨d₁, d₂, rfl, h₁, h₂⟩ := map_eq_pair hds
        have w₁ := ih d₁ List.mem_cons_self Δ (by rw [h₁]; exact hsub')
        have w₂ := ih d₂ (List.mem_cons_of_mem _ List.mem_cons_self) Δ (by rw [h₂]; exact hsub')
        rw [h₁] at w₁; rw [h₂] at w₂
        exact plDerivable_impE w₁ w₂
      | negE =>
        rcases hinst with ⟨A₀, hds⟩
        obtain ⟨d₁, d₂, rfl, h₁, h₂⟩ := map_eq_pair hds
        have w₁ := ih d₁ List.mem_cons_self Δ (by rw [h₁]; exact hsub')
        have w₂ := ih d₂ (List.mem_cons_of_mem _ List.mem_cons_self) Δ (by rw [h₂]; exact hsub')
        rw [h₁] at w₁; rw [h₂] at w₂
        exact plDerivable_negE w₁ w₂
      | andE1 =>
        rcases hinst with ⟨B₀, hds⟩
        obtain ⟨d₁, rfl, h₁⟩ := map_eq_singleton hds
        have w₁ := ih d₁ List.mem_cons_self Δ (by rw [h₁]; exact hsub')
        rw [h₁] at w₁
        exact plDerivable_andE1 w₁
      | andE2 =>
        rcases hinst with ⟨A₀, hds⟩
        obtain ⟨d₁, rfl, h₁⟩ := map_eq_singleton hds
        have w₁ := ih d₁ List.mem_cons_self Δ (by rw [h₁]; exact hsub')
        rw [h₁] at w₁
        exact plDerivable_andE2 w₁
      | orE =>
        rcases hinst with ⟨A₀, B₀, hds⟩
        obtain ⟨d₁, d₂, d₃, rfl, h₁, h₂, h₃⟩ := map_eq_triple hds
        have w₁ := ih d₁ List.mem_cons_self Δ (by rw [h₁]; exact hsub')
        have w₂ := ih d₂ (List.mem_cons_of_mem _ List.mem_cons_self) (insert A₀ Δ)
          (by rw [h₂]; exact Finset.insert_subset_insert _ hsub')
        have w₃ := ih d₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (insert B₀ Δ) (by rw [h₃]; exact Finset.insert_subset_insert _ hsub')
        rw [h₁] at w₁; rw [h₂] at w₂; rw [h₃] at w₃
        exact plDerivable_orE w₁ w₂ w₃
  have := hgen hd Δ (by rw [hconcl]; exact hsub)
  simpa [hconcl] using this

private theorem plDerivable_lem (Γ : Finset (PLFormula Atom)) (A : PLFormula Atom) :
    PLDerivable ⟨Γ, .or A (.neg A)⟩ := by
  apply plDerivable_raa
  have hnA : PLDerivable ⟨insert (.neg (.or A (.neg A))) Γ, .neg A⟩ := by
    apply plDerivable_negI
    apply plDerivable_negE (A := .or A (.neg A))
    · exact plDerivable_orI1 (plDerivable_ax (Finset.mem_insert_self A _))
    · exact plDerivable_ax (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  exact plDerivable_negE (plDerivable_orI2 hnA) (plDerivable_ax (Finset.mem_insert_self _ _))

private theorem plDerivable_cases {Γ : Finset (PLFormula Atom)} {A C : PLFormula Atom}
    (hpos : PLDerivable ⟨insert A Γ, C⟩) (hneg : PLDerivable ⟨insert (.neg A) Γ, C⟩) :
    PLDerivable ⟨Γ, C⟩ :=
  plDerivable_orE (plDerivable_lem Γ A) hpos hneg

/-- The `N_PL` connective fragment of Figure 2 (`⊥`, `¬`, `∧`, `∨`, `→`, atomic propositions). -/
inductive PLFormula.InNDFragment : PLFormula Atom → Prop where
  /-- Atomic propositions belong to the `N_PL` fragment. -/
  | atom (x : Atom) : InNDFragment (.atom x)
  /-- `⊥` belongs to the `N_PL` fragment. -/
  | falsum : InNDFragment .falsum
  /-- Negation preserves the `N_PL` fragment. -/
  | neg {φ : PLFormula Atom} : InNDFragment φ → InNDFragment (.neg φ)
  /-- Conjunction preserves the `N_PL` fragment. -/
  | and {φ ψ : PLFormula Atom} : InNDFragment φ → InNDFragment ψ → InNDFragment (.and φ ψ)
  /-- Disjunction preserves the `N_PL` fragment. -/
  | or {φ ψ : PLFormula Atom} : InNDFragment φ → InNDFragment ψ → InNDFragment (.or φ ψ)
  /-- Implication preserves the `N_PL` fragment. -/
  | imp {φ ψ : PLFormula Atom} : InNDFragment φ → InNDFragment ψ → InNDFragment (.imp φ ψ)

private def valLiteral (v : Atom → Bool) (x : Atom) : PLFormula Atom :=
  if v x then .atom x else .neg (.atom x)

private def valCtx (v : Atom → Bool) (xs : Finset Atom) : Finset (PLFormula Atom) :=
  xs.image (valLiteral v)

private theorem kalmar_eval (v : Atom → Bool) (xs : Finset Atom)
    {φ : PLFormula Atom} (hfrag : φ.InNDFragment) (hatoms : ∀ x ∈ φ.atoms, x ∈ xs) :
    (φ.eval v = true → PLDerivable ⟨valCtx v xs, φ⟩) ∧
      (φ.eval v = false → PLDerivable ⟨valCtx v xs, .neg φ⟩) := by
  induction hfrag with
  | atom x =>
    have hx : x ∈ xs := hatoms x (by simp)
    have hmem : valLiteral v x ∈ valCtx v xs := Finset.mem_image_of_mem _ hx
    constructor
    · intro hv
      rw [PLFormula.eval_atom] at hv
      have hmem' : PLFormula.atom x ∈ valCtx v xs := by simpa [valLiteral, hv] using hmem
      exact plDerivable_ax hmem'
    · intro hv
      rw [PLFormula.eval_atom] at hv
      have hmem' : PLFormula.neg (.atom x) ∈ valCtx v xs := by simpa [valLiteral, hv] using hmem
      exact plDerivable_ax hmem'
  | falsum =>
    constructor
    · intro h; simp at h
    · intro _
      exact plDerivable_negI (plDerivable_ax (Finset.mem_insert_self _ _))
  | @neg φ _ ih =>
    obtain ⟨ihT, ihF⟩ := ih (fun x hx ↦ hatoms x (by simpa using hx))
    constructor
    · intro hv
      simp only [PLFormula.eval_neg, Bool.not_eq_true'] at hv
      exact ihF hv
    · intro hv
      simp only [PLFormula.eval_neg, Bool.not_eq_false'] at hv
      apply plDerivable_negI
      exact plDerivable_negE ((ihT hv).weaken (Finset.subset_insert _ _))
        (plDerivable_ax (Finset.mem_insert_self _ _))
  | @and φ ψ _ _ ih₁ ih₂ =>
    obtain ⟨ih₁T, ih₁F⟩ := ih₁ (fun x hx ↦ hatoms x (by simp [hx]))
    obtain ⟨ih₂T, ih₂F⟩ := ih₂ (fun x hx ↦ hatoms x (by simp [hx]))
    constructor
    · intro hv
      simp only [PLFormula.eval_and, Bool.and_eq_true] at hv
      exact plDerivable_andI (ih₁T hv.1) (ih₂T hv.2)
    · intro hv
      simp only [PLFormula.eval_and, Bool.and_eq_false_iff] at hv
      rcases hv with h₁ | h₂
      · apply plDerivable_negI
        exact plDerivable_negE (plDerivable_andE1 (plDerivable_ax (Finset.mem_insert_self _ _)))
          ((ih₁F h₁).weaken (Finset.subset_insert _ _))
      · apply plDerivable_negI
        exact plDerivable_negE (plDerivable_andE2 (plDerivable_ax (Finset.mem_insert_self _ _)))
          ((ih₂F h₂).weaken (Finset.subset_insert _ _))
  | @or φ ψ _ _ ih₁ ih₂ =>
    obtain ⟨ih₁T, ih₁F⟩ := ih₁ (fun x hx ↦ hatoms x (by simp [hx]))
    obtain ⟨ih₂T, ih₂F⟩ := ih₂ (fun x hx ↦ hatoms x (by simp [hx]))
    constructor
    · intro hv
      simp only [PLFormula.eval_or, Bool.or_eq_true] at hv
      rcases hv with h₁ | h₂
      · exact plDerivable_orI1 (ih₁T h₁)
      · exact plDerivable_orI2 (ih₂T h₂)
    · intro hv
      simp only [PLFormula.eval_or, Bool.or_eq_false_iff] at hv
      apply plDerivable_negI
      apply plDerivable_orE (plDerivable_ax (Finset.mem_insert_self _ _))
      · exact plDerivable_negE (plDerivable_ax (Finset.mem_insert_self _ _))
          ((ih₁F hv.1).weaken (Finset.Subset.trans (Finset.subset_insert _ _)
            (Finset.subset_insert _ _)))
      · exact plDerivable_negE (plDerivable_ax (Finset.mem_insert_self _ _))
          ((ih₂F hv.2).weaken (Finset.Subset.trans (Finset.subset_insert _ _)
            (Finset.subset_insert _ _)))
  | @imp φ ψ _ _ ih₁ ih₂ =>
    obtain ⟨ih₁T, ih₁F⟩ := ih₁ (fun x hx ↦ hatoms x (by simp [hx]))
    obtain ⟨ih₂T, ih₂F⟩ := ih₂ (fun x hx ↦ hatoms x (by simp [hx]))
    constructor
    · intro hv
      simp only [PLFormula.eval_imp, Bool.or_eq_true, Bool.not_eq_true'] at hv
      apply plDerivable_impI
      rcases hv with h₁ | h₂
      · exact plDerivable_negE (plDerivable_ax (Finset.mem_insert_self _ _))
          ((ih₁F h₁).weaken (Finset.subset_insert _ _))
      · exact (ih₂T h₂).weaken (Finset.subset_insert _ _)
    · intro hv
      simp only [PLFormula.eval_imp, Bool.or_eq_false_iff, Bool.not_eq_false'] at hv
      apply plDerivable_negI
      have hψ : PLDerivable ⟨insert (PLFormula.imp φ ψ) (valCtx v xs), ψ⟩ :=
        plDerivable_impE ((ih₁T hv.1).weaken (Finset.subset_insert _ _))
          (plDerivable_ax (Finset.mem_insert_self (PLFormula.imp φ ψ) _))
      exact plDerivable_negE hψ ((ih₂F hv.2).weaken (Finset.subset_insert _ _))

private theorem eliminate_valCtx (xs : Finset Atom) :
    ∀ (Γ : Finset (PLFormula Atom)) (C : PLFormula Atom),
      (∀ v : Atom → Bool, PLDerivable ⟨Γ ∪ valCtx v xs, C⟩) → PLDerivable ⟨Γ, C⟩ := by
  induction xs using Finset.induction with
  | empty =>
    intro Γ C h
    simpa [valCtx] using h (fun _ ↦ false)
  | @insert a s ha ih =>
    intro Γ C h
    apply ih Γ C
    intro v
    apply plDerivable_cases (A := .atom a)
    · have hT := h (Function.update v a true)
      have heq : valCtx (Function.update v a true) (insert a s) =
          insert (.atom a) (valCtx v s) := by
        simp only [valCtx, Finset.image_insert, valLiteral, Function.update_self, ↓reduceIte]
        congr 1
        apply Finset.image_congr
        intro x hx
        have hne : x ≠ a := fun hxa ↦ ha (hxa ▸ hx)
        simp [valLiteral, Function.update_of_ne hne]
      rw [heq] at hT
      exact hT.weaken (by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
        tauto)
    · have hF := h (Function.update v a false)
      have heq : valCtx (Function.update v a false) (insert a s) =
          insert (.neg (.atom a)) (valCtx v s) := by
        simp only [valCtx, Finset.image_insert, valLiteral, Function.update_self,
          Bool.false_eq_true, ↓reduceIte]
        congr 1
        apply Finset.image_congr
        intro x hx
        have hne : x ≠ a := fun hxa ↦ ha (hxa ▸ hx)
        simp [valLiteral, Function.update_of_ne hne]
      rw [heq] at hF
      exact hF.weaken (by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
        tauto)

/-- **Soundness and completeness of `N_PL`** over the Figure 2 connective fragment: a sequent
`Γ ⊢ A` whose formulas belong to `PLFormula.InNDFragment` is derivable in `N_PL` iff it is
semantically valid. -/
theorem pl_completeness {s : PLSequent Atom}
    (hctx : ∀ φ ∈ s.ctx, φ.InNDFragment) (hconcl : s.concl.InNDFragment) :
    PLDerivable s ↔ s.SemanticallyValid := by
  refine ⟨pl_soundness, fun hsem ↦ ?_⟩
  let xs : Finset Atom := (insert s.concl s.ctx).biUnion fun φ ↦ φ.atoms.toFinset
  have hxs_concl : ∀ x ∈ s.concl.atoms, x ∈ xs := fun x hx ↦
    Finset.mem_biUnion.2 ⟨s.concl, Finset.mem_insert_self _ _, List.mem_toFinset.2 hx⟩
  have hxs_ctx : ∀ φ ∈ s.ctx, ∀ x ∈ φ.atoms, x ∈ xs := fun φ hφ x hx ↦
    Finset.mem_biUnion.2 ⟨φ, Finset.mem_insert_of_mem hφ, List.mem_toFinset.2 hx⟩
  apply eliminate_valCtx xs s.ctx s.concl
  intro v
  by_cases hsat : ∀ φ ∈ s.ctx, φ.eval v = true
  · have hC : s.concl.eval v = true := hsem v hsat
    exact ((kalmar_eval v xs hconcl hxs_concl).1 hC).weaken
      (Finset.subset_union_right (s₁ := s.ctx))
  · push Not at hsat
    obtain ⟨φ, hφ, hfalse⟩ := hsat
    have hfalse' : φ.eval v = false := Bool.eq_false_iff.2 hfalse
    have hnφ : PLDerivable ⟨s.ctx ∪ valCtx v xs, .neg φ⟩ :=
      ((kalmar_eval v xs (hctx φ hφ) (hxs_ctx φ hφ)).2 hfalse').weaken
        (Finset.subset_union_right (s₁ := s.ctx))
    have hφ_ax : PLDerivable ⟨s.ctx ∪ valCtx v xs, φ⟩ :=
      plDerivable_ax (Finset.mem_union_left _ hφ)
    exact plDerivable_negE hφ_ax hnφ

/-! ### Equivalence with `Cslib.Logic.PL.NaturalDeduction` (`ND (CPL Atom)`) -/

/-- Translate any valid `N_PL` derivation into `Cslib.Logic.PL.NaturalDeduction` over classical
propositional logic `CPL`. -/
theorem cslib_cpl_of_plDerivable {s : PLSequent Atom} (h : PLDerivable s) :
    DerivableIn (ND (CPL Atom)) (s.ctx.image PLFormula.toProposition ⊢ s.concl.toProposition) := by
  rcases h with ⟨d, rfl, hd⟩
  induction hd with
  | @mk s₀ r ds hinst _ ih =>
    rcases s₀ with ⟨Γ, C⟩
    simp only [PLDerivationTree.concl]
    cases r with
    | ax =>
      exact ⟨Derivation.ass (Finset.mem_image_of_mem PLFormula.toProposition hinst.2)⟩
    | raa =>
      obtain ⟨d₁, rfl, h₁⟩ := map_eq_singleton hinst
      obtain ⟨D₁⟩ := ih d₁ List.mem_cons_self
      rw [h₁] at D₁
      simp only [Finset.image_insert, PLFormula.toProposition_neg,
        PLFormula.toProposition_falsum] at D₁
      exact ⟨byContra D₁⟩
    | impI =>
      rcases hinst with ⟨A, B, hC, hds⟩
      obtain ⟨d₁, rfl, h₁⟩ := map_eq_singleton hds
      obtain ⟨D₁⟩ := ih d₁ List.mem_cons_self
      rw [h₁] at D₁
      simp only [Finset.image_insert] at D₁
      dsimp at hC; subst hC
      rw [PLFormula.toProposition_imp]
      exact ⟨Derivation.impI _ D₁⟩
    | negI =>
      rcases hinst with ⟨A, hC, hds⟩
      obtain ⟨d₁, rfl, h₁⟩ := map_eq_singleton hds
      obtain ⟨D₁⟩ := ih d₁ List.mem_cons_self
      rw [h₁] at D₁
      simp only [Finset.image_insert, PLFormula.toProposition_falsum] at D₁
      dsimp at hC; subst hC
      rw [PLFormula.toProposition_neg]
      exact ⟨Derivation.impI _ D₁⟩
    | andI =>
      rcases hinst with ⟨A, B, hC, hds⟩
      obtain ⟨d₁, d₂, rfl, h₁, h₂⟩ := map_eq_pair hds
      obtain ⟨D₁⟩ := ih d₁ List.mem_cons_self
      obtain ⟨D₂⟩ := ih d₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [h₁] at D₁; rw [h₂] at D₂
      dsimp at hC; subst hC
      rw [PLFormula.toProposition_and]
      exact ⟨Derivation.andI D₁ D₂⟩
    | orI1 =>
      rcases hinst with ⟨A, B, hC, hds⟩
      obtain ⟨d₁, rfl, h₁⟩ := map_eq_singleton hds
      obtain ⟨D₁⟩ := ih d₁ List.mem_cons_self
      rw [h₁] at D₁
      dsimp at hC; subst hC
      rw [PLFormula.toProposition_or]
      exact ⟨Derivation.orI₁ D₁⟩
    | orI2 =>
      rcases hinst with ⟨A, B, hC, hds⟩
      obtain ⟨d₁, rfl, h₁⟩ := map_eq_singleton hds
      obtain ⟨D₁⟩ := ih d₁ List.mem_cons_self
      rw [h₁] at D₁
      dsimp at hC; subst hC
      rw [PLFormula.toProposition_or]
      exact ⟨Derivation.orI₂ D₁⟩
    | impE =>
      rcases hinst with ⟨A, hds⟩
      obtain ⟨d₁, d₂, rfl, h₁, h₂⟩ := map_eq_pair hds
      obtain ⟨D₁⟩ := ih d₁ List.mem_cons_self
      obtain ⟨D₂⟩ := ih d₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [h₁] at D₁; rw [h₂] at D₂
      simp only [PLFormula.toProposition_imp] at D₂
      exact ⟨Derivation.impE D₂ D₁⟩
    | negE =>
      rcases hinst with ⟨A, hds⟩
      obtain ⟨d₁, d₂, rfl, h₁, h₂⟩ := map_eq_pair hds
      obtain ⟨D₁⟩ := ih d₁ List.mem_cons_self
      obtain ⟨D₂⟩ := ih d₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [h₁] at D₁; rw [h₂] at D₂
      simp only [PLFormula.toProposition_neg] at D₂
      exact ⟨Derivation.efq _ (Derivation.impE D₂ D₁)⟩
    | andE1 =>
      rcases hinst with ⟨B, hds⟩
      obtain ⟨d₁, rfl, h₁⟩ := map_eq_singleton hds
      obtain ⟨D₁⟩ := ih d₁ List.mem_cons_self
      rw [h₁] at D₁
      simp only [PLFormula.toProposition_and] at D₁
      exact ⟨Derivation.andE₁ D₁⟩
    | andE2 =>
      rcases hinst with ⟨A, hds⟩
      obtain ⟨d₁, rfl, h₁⟩ := map_eq_singleton hds
      obtain ⟨D₁⟩ := ih d₁ List.mem_cons_self
      rw [h₁] at D₁
      simp only [PLFormula.toProposition_and] at D₁
      exact ⟨Derivation.andE₂ D₁⟩
    | orE =>
      rcases hinst with ⟨A, B, hds⟩
      obtain ⟨d₁, d₂, d₃, rfl, h₁, h₂, h₃⟩ := map_eq_triple hds
      obtain ⟨D₁⟩ := ih d₁ List.mem_cons_self
      obtain ⟨D₂⟩ := ih d₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨D₃⟩ := ih d₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [h₁] at D₁; rw [h₂] at D₂; rw [h₃] at D₃
      simp only [PLFormula.toProposition_or] at D₁
      simp only [Finset.image_insert] at D₂ D₃
      exact ⟨Derivation.orE D₁ D₂ D₃⟩

/-- Translate any `Cslib.Logic.PL.NaturalDeduction` classical derivation (`CPL`) into `N_PL`. -/
theorem plDerivable_of_cslib_cpl {Γ : Ctx Atom} {A : Proposition Atom}
    (h : DerivableIn (ND (CPL Atom)) (Γ ⊢ A)) :
    PLDerivable ⟨Γ.image PLFormula.ofProposition, PLFormula.ofProposition A⟩ := by
  rcases h with ⟨D⟩
  change Derivation (CPL Atom) Γ A at D
  induction D with
  | @ax Γ₀ A₀ hA =>
    rcases hA with ⟨B, rfl⟩
    change PLDerivable ⟨Γ₀.image PLFormula.ofProposition,
      PLFormula.ofProposition (.imp (.imp (.imp B .falsum) .falsum) B)⟩
    simp only [PLFormula.ofProposition_imp, PLFormula.ofProposition_falsum]
    apply plDerivable_impI
    apply plDerivable_raa
    have hnot : PLDerivable
        ⟨insert (.neg (PLFormula.ofProposition B))
          (insert (.imp (.imp (PLFormula.ofProposition B) .falsum) .falsum)
            (Γ₀.image PLFormula.ofProposition)),
          .imp (PLFormula.ofProposition B) .falsum⟩ := by
      apply plDerivable_impI
      exact plDerivable_negE
        (plDerivable_ax (Finset.mem_insert_self _ _))
        (plDerivable_ax (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    exact plDerivable_impE hnot
      (plDerivable_ax (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  | ass hA =>
    exact plDerivable_ax (Finset.mem_image_of_mem PLFormula.ofProposition hA)
  | efq A₀ _ ih =>
    apply plDerivable_raa
    exact (PLFormula.ofProposition_falsum ▸ ih).weaken (Finset.subset_insert _ _)
  | @andI Γ₀ A₀ B₀ _ _ ih₁ ih₂ =>
    change PLDerivable ⟨Γ₀.image PLFormula.ofProposition,
      PLFormula.ofProposition (.and A₀ B₀)⟩
    rw [PLFormula.ofProposition_and]
    exact plDerivable_andI ih₁ ih₂
  | @andE₁ Γ₀ A₀ B₀ _ ih =>
    change PLDerivable ⟨Γ₀.image PLFormula.ofProposition,
      PLFormula.ofProposition (.and A₀ B₀)⟩ at ih
    rw [PLFormula.ofProposition_and] at ih
    exact plDerivable_andE1 ih
  | @andE₂ Γ₀ A₀ B₀ _ ih =>
    change PLDerivable ⟨Γ₀.image PLFormula.ofProposition,
      PLFormula.ofProposition (.and A₀ B₀)⟩ at ih
    rw [PLFormula.ofProposition_and] at ih
    exact plDerivable_andE2 ih
  | @orI₁ Γ₀ A₀ B₀ _ ih =>
    change PLDerivable ⟨Γ₀.image PLFormula.ofProposition,
      PLFormula.ofProposition (.or A₀ B₀)⟩
    rw [PLFormula.ofProposition_or]
    exact plDerivable_orI1 ih
  | @orI₂ Γ₀ A₀ B₀ _ ih =>
    change PLDerivable ⟨Γ₀.image PLFormula.ofProposition,
      PLFormula.ofProposition (.or A₀ B₀)⟩
    rw [PLFormula.ofProposition_or]
    exact plDerivable_orI2 ih
  | @orE Γ₀ A₀ B₀ C₀ _ _ _ ih₁ ih₂ ih₃ =>
    change PLDerivable ⟨Γ₀.image PLFormula.ofProposition,
      PLFormula.ofProposition (.or A₀ B₀)⟩ at ih₁
    rw [PLFormula.ofProposition_or] at ih₁
    simp only [Finset.image_insert] at ih₂ ih₃
    exact plDerivable_orE ih₁ ih₂ ih₃
  | @impI A₀ B₀ Γ₀ _ ih =>
    change PLDerivable ⟨Γ₀.image PLFormula.ofProposition,
      PLFormula.ofProposition (.imp A₀ B₀)⟩
    rw [PLFormula.ofProposition_imp]
    simp only [Finset.image_insert] at ih
    exact plDerivable_impI ih
  | @impE Γ₀ A₀ B₀ _ _ ih₁ ih₂ =>
    change PLDerivable ⟨Γ₀.image PLFormula.ofProposition,
      PLFormula.ofProposition (.imp A₀ B₀)⟩ at ih₁
    rw [PLFormula.ofProposition_imp] at ih₁
    exact plDerivable_impE ih₂ ih₁

/-- **Equivalence of `N_PL` and `Cslib`'s classical natural deduction `ND (CPL Atom)`**:
a `Cslib.Logic.PL.Proposition` sequent is classically derivable in `Cslib` iff its embedding is
derivable in LAP's `N_PL`. -/
theorem plDerivable_iff_cslib_cpl (Γ : Ctx Atom) (A : Proposition Atom) :
    PLDerivable ⟨Γ.image PLFormula.ofProposition, PLFormula.ofProposition A⟩ ↔
      DerivableIn (ND (CPL Atom)) (Γ ⊢ A) := by
  constructor
  · intro h
    have h' := cslib_cpl_of_plDerivable h
    have himg : (Γ.image PLFormula.ofProposition).image PLFormula.toProposition = Γ := by
      ext X
      simp
    rw [himg, PLFormula.toProposition_ofProposition] at h'
    exact h'
  · exact plDerivable_of_cslib_cpl

end DerivedRules

/-! ### Worked PL Example: `badOr1.lap` (Section 3.6, Figure 6, `main.tex:713-741`) -/

/-- Atomic proposition `p` used in Figure 6 (`badOr1.lap`). -/
def plAtomP : PLFormula String := .atom "p"

/-- Atomic proposition `q` used in Figure 6 (`badOr1.lap`). -/
def plAtomQ : PLFormula String := .atom "q"

/-- The erroneous 6-step derivation `badOr1.lap` (`main.tex:714-719`, Figure 6), where step 3
(0-indexed step 2) mistakenly applies `I∨1` instead of `I∨2`. -/
def badOr1Linear : List (PLLinearStep String) :=
  [ ⟨⟨{.or plAtomP plAtomQ}, .or plAtomP plAtomQ⟩, .ax, []⟩,
    ⟨⟨{.or plAtomP plAtomQ, plAtomP}, plAtomP⟩, .ax, []⟩,
    ⟨⟨{.or plAtomP plAtomQ, plAtomP}, .or plAtomQ plAtomP⟩, .orI1, [1]⟩,
    ⟨⟨{.or plAtomP plAtomQ, plAtomQ}, plAtomQ⟩, .ax, []⟩,
    ⟨⟨{.or plAtomP plAtomQ, plAtomQ}, .or plAtomQ plAtomP⟩, .orI1, [3]⟩,
    ⟨⟨{.or plAtomP plAtomQ}, .or plAtomQ plAtomP⟩, .orE, [0, 2, 4]⟩ ]

/-- Step 3 of `badOr1.lap` violates rule `I∨1`: the premise succedent `p` is not the left
argument `q` of `q ∨ p` (Figure 6, `main.tex:726-731`). -/
theorem badOr1_step3_violates_orI1 :
    ¬ PLRule.orI1.IsInstance
        [⟨{.or plAtomP plAtomQ, plAtomP}, plAtomP⟩]
        ⟨{.or plAtomP plAtomQ, plAtomP}, .or plAtomQ plAtomP⟩ := by
  rintro ⟨A, B, hconcl, hprem⟩
  cases hconcl
  simp only [List.cons.injEq, and_true, PLSequent.mk.injEq] at hprem
  have hne : plAtomP ≠ plAtomQ := by
    intro h
    simp only [plAtomP, plAtomQ, PLFormula.atom.injEq] at h
    exact absurd h (by decide)
  exact hne hprem.2

/-- LAP's linear derivation checker rejects `badOr1.lap` (`main.tex:725`). -/
theorem checkPLLinear_badOr1Linear : checkPLLinear badOr1Linear = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [checkPLLinear, Bool.and_eq_true, List.all_eq_true] at h
  have hstep2 := h.2 (⟨⟨{.or plAtomP plAtomQ, plAtomP}, .or plAtomQ plAtomP⟩, .orI1, [1]⟩, 2)
    (by simp [badOr1Linear, List.zipIdx])
  simp only [checkPLLinearStep, badOr1Linear, List.all_cons, List.all_nil, Bool.and_true,
    List.filterMap_cons, List.filterMap_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some] at hstep2
  have h12 : decide (1 < 2) = true := rfl
  simp only [h12, ↓reduceIte] at hstep2
  exact badOr1_step3_violates_orI1 ((PLRule.checkInstance_eq_true_iff _ _ _).1 hstep2)

/-- The corrected 6-step derivation of `p ∨ q ⊢ q ∨ p` obtained by replacing `I∨1` at step 3 with
`I∨2` (`main.tex:773-774`). -/
def fixedOr1Linear : List (PLLinearStep String) :=
  [ ⟨⟨{.or plAtomP plAtomQ}, .or plAtomP plAtomQ⟩, .ax, []⟩,
    ⟨⟨{.or plAtomP plAtomQ, plAtomP}, plAtomP⟩, .ax, []⟩,
    ⟨⟨{.or plAtomP plAtomQ, plAtomP}, .or plAtomQ plAtomP⟩, .orI2, [1]⟩,
    ⟨⟨{.or plAtomP plAtomQ, plAtomQ}, plAtomQ⟩, .ax, []⟩,
    ⟨⟨{.or plAtomP plAtomQ, plAtomQ}, .or plAtomQ plAtomP⟩, .orI1, [3]⟩,
    ⟨⟨{.or plAtomP plAtomQ}, .or plAtomQ plAtomP⟩, .orE, [0, 2, 4]⟩ ]

/-- The corrected derivation `fixedOr1Linear` passes LAP's checker and yields a valid `N_PL`
derivation of `p ∨ q ⊢ q ∨ p`. -/
theorem fixedOr1_valid :
    checkPLLinear fixedOr1Linear = true ∧
      PLDerivable ⟨{.or plAtomP plAtomQ}, .or plAtomQ plAtomP⟩ := by
  have hchk : checkPLLinear fixedOr1Linear = true := by
    simp only [checkPLLinear, fixedOr1Linear, List.isEmpty_cons, Bool.not_false, Bool.true_and,
      List.zipIdx, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [checkPLLinearStep]
      simp only [List.all_nil, ↓reduceIte, List.filterMap_nil, PLRule.checkInstance_eq_true_iff,
        PLRule.IsInstance, true_and]
      exact Finset.mem_singleton_self _
    · rw [checkPLLinearStep]
      simp only [List.all_nil, ↓reduceIte, List.filterMap_nil, PLRule.checkInstance_eq_true_iff,
        PLRule.IsInstance, true_and]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [checkPLLinearStep]
      simp only [List.all_cons, List.all_nil, Bool.and_true, show decide (1 < 2) = true from rfl,
        ↓reduceIte, List.filterMap_cons, List.filterMap_nil, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, PLRule.checkInstance_eq_true_iff,
        PLRule.IsInstance]
      exact ⟨plAtomQ, plAtomP, rfl, rfl⟩
    · rw [checkPLLinearStep]
      simp only [List.all_nil, ↓reduceIte, List.filterMap_nil, PLRule.checkInstance_eq_true_iff,
        PLRule.IsInstance, true_and]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [checkPLLinearStep]
      simp only [List.all_cons, List.all_nil, Bool.and_true, show decide (3 < 4) = true from rfl,
        ↓reduceIte, List.filterMap_cons, List.filterMap_nil, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, PLRule.checkInstance_eq_true_iff,
        PLRule.IsInstance]
      exact ⟨plAtomQ, plAtomP, rfl, rfl⟩
    · rw [checkPLLinearStep]
      simp only [List.all_cons, List.all_nil, Bool.and_true,
        show decide (0 < 5) = true from rfl, show decide (2 < 5) = true from rfl,
        show decide (4 < 5) = true from rfl, ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        PLRule.checkInstance_eq_true_iff, PLRule.IsInstance]
      refine ⟨plAtomP, plAtomQ, ?_⟩
      simp only [List.cons.injEq, PLSequent.mk.injEq, and_true, true_and]
      constructor
      · ext x; simp [or_comm]
      · ext x; simp [or_comm]
  refine ⟨hchk, ?_⟩
  obtain ⟨last, d, hlast, _, hconcl, hval⟩ := isValid_plLinearToTree fixedOr1Linear hchk
  have hlast_eq : last.concl = ⟨{.or plAtomP plAtomQ}, .or plAtomQ plAtomP⟩ := by
    have hget : fixedOr1Linear.getLast? =
        some ⟨⟨{.or plAtomP plAtomQ}, .or plAtomQ plAtomP⟩, .orE, [0, 2, 4]⟩ := rfl
    rw [hget] at hlast
    cases hlast
    rfl
  exact ⟨d, hconcl.trans hlast_eq, hval⟩

end Papers.arxiv_2607_08000
