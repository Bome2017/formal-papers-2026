module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimin Zhang, Yechuan Xia, Chunxiao Li,
   Jianwen Li, Moshe Y. Vardi, Vijay Ganesh, "Understanding CDCL Solvers via Scalability Studies
   and Proofdoors", arXiv:2605.15506, https://arxiv.org/abs/2605.15506. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.Vars
public import CslibFrontier.Logics.Propositional.Resolution
public import CslibFrontier.Logics.Propositional.Resolution.Interpolation
public import Mathlib.Data.Finset.Basic

import Mathlib.Data.List.Dedup

/-!
# Propositional Interpolation and Davis--Putnam Variable Elimination

This module formalizes Section 3.1--3.2 and the Davis--Putnam strongest interpolant
definition of Appendix C (`main.tex:909-915`) from Shimin Zhang, Yechuan Xia, Chunxiao Li,
Jianwen Li, Moshe Y. Vardi, and Vijay Ganesh, *"Understanding CDCL Solvers via Scalability
Studies and Proofdoors"* (`arXiv:2605.15506`).

Built directly on `Cslib.Logic.PL.{Literal, Clause, CNF}` and `Cslib.Logic.PL.Clause.resolvent`
from `CslibFrontier`, it develops:

## Main definitions

* `Papers.arxiv_2605_15506.CNFEntailsClause`, `Papers.arxiv_2605_15506.CNFEntails`:
  propositional semantic entailment between CNF formulas and clauses.
* `Papers.arxiv_2605_15506.sharedVars`, `Papers.arxiv_2605_15506.localVars`:
  shared variables $V_s = \mathrm{Var}(A) \cap \mathrm{Var}(B)$ and local variables
  $L_A = \mathrm{Var}(A) \setminus V_s$.
* `Papers.arxiv_2605_15506.IsSemInterpolant`, `Papers.arxiv_2605_15506.IsCNFInterpolant`:
  semantic and CNF interpolants for an unsatisfiable pair $(A, B)$ (`main.tex:350-358`).
* `Papers.arxiv_2605_15506.strongestInterpolantSem`,
  `Papers.arxiv_2605_15506.weakestInterpolantSem`: the semantic strongest ($\exists L_A.\, A$)
  and weakest ($\neg \exists L_B.\, B$) interpolants (`main.tex:364-377`).
* `Papers.arxiv_2605_15506.dpElimVar`, `Papers.arxiv_2605_15506.dpElimVars`,
  `Papers.arxiv_2605_15506.dpStrongestInterpolant`: Davis--Putnam variable elimination with
  full Cartesian product of resolvents (`main.tex:909-915`).
* `Papers.arxiv_2605_15506.weakestCNFInterpolant`: canonical CNF representation of
  $\neg \exists L_B.\, B$ over $V_s$.

## Main results

* `Papers.arxiv_2605_15506.strongest_weakest_sem_interpolants` and
  `Papers.arxiv_2605_15506.strongest_weakest_cnf_interpolants`:
  Proposition `prop:strongest-weakest-interpolant` (`main.tex:364-377`).
* `Papers.arxiv_2605_15506.vars_dpStrongestInterpolant_subset`,
  `Papers.arxiv_2605_15506.eval_dpStrongestInterpolant_iff`,
  `Papers.arxiv_2605_15506.isCNFInterpolant_dpStrongestInterpolant`:
  soundness and semantic equivalence $I_s \equiv \exists L_A.\, A$ (`main.tex:909-915`).
* `Papers.arxiv_2605_15506.isInterpolant_of_isCNFInterpolant`:
  bridge to `Cslib.Logic.PL.CNF.IsInterpolant`.
* `Papers.arxiv_2605_15506.interpolation_nonvacuity`:
  non-degenerate joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2605_15506

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Semantic entailment, tautologies, and variable sets -/

/-- A CNF formula `A` semantically entails a clause `C` (`A ⊨ C`) if every assignment
satisfying `A` also satisfies `C`. -/
def CNFEntailsClause (A : CNF V) (C : Clause V) : Prop :=
  ∀ σ : V → Bool, A.eval σ = true → C.eval σ = true

/-- Semantic characterization of `CNFEntailsClause`. -/
theorem cnfEntailsClause_iff {A : CNF V} {C : Clause V} :
    CNFEntailsClause A C ↔ ∀ σ : V → Bool, A.eval σ = true → C.eval σ = true :=
  Iff.rfl

/-- A CNF formula `A` semantically entails a CNF formula `B` (`A ⊨ B`) if every assignment
satisfying `A` also satisfies `B`. -/
def CNFEntails (A B : CNF V) : Prop :=
  ∀ σ : V → Bool, A.eval σ = true → B.eval σ = true

/-- Semantic characterization of `CNFEntails`. -/
theorem cnfEntails_iff {A B : CNF V} :
    CNFEntails A B ↔ ∀ σ : V → Bool, A.eval σ = true → B.eval σ = true :=
  Iff.rfl

/-- Semantic entailment between arbitrary Boolean predicates on assignments (`P ⊨ Q`). -/
def SemEntails (P Q : (V → Bool) → Prop) : Prop :=
  ∀ σ : V → Bool, P σ → Q σ

/-- Semantic characterization of `SemEntails`. -/
theorem semEntails_iff {P Q : (V → Bool) → Prop} :
    SemEntails P Q ↔ ∀ σ : V → Bool, P σ → Q σ :=
  Iff.rfl

/-- A clause is a tautology if it contains some literal together with its negation. -/
def IsTautology (C : Clause V) : Prop :=
  ∃ l ∈ C, l.negate ∈ C

/-- Semantic characterization of `IsTautology`. -/
theorem isTautology_iff {C : Clause V} :
    IsTautology C ↔ ∃ l ∈ C, l.negate ∈ C :=
  Iff.rfl

/-- Every tautological clause evaluates to `true` under every assignment. -/
theorem Clause.eval_eq_true_of_isTautology {C : Clause V} (h : IsTautology C) (σ : V → Bool) :
    C.eval σ = true := by
  obtain ⟨⟨v, b⟩, hmem, hneg⟩ := h
  rw [Clause.eval_eq_true_iff]
  cases hσ : σ v <;> cases b
  · exact ⟨(v, false), hmem, hσ⟩
  · exact ⟨(v, false), hneg, hσ⟩
  · exact ⟨(v, true), hneg, hσ⟩
  · exact ⟨(v, true), hmem, hσ⟩

/-- `A ⊨ B` holds iff `A` entails every clause `C ∈ B`. -/
theorem cnfEntails_iff_forall_clause {A B : CNF V} :
    CNFEntails A B ↔ ∀ C ∈ B, CNFEntailsClause A C := by
  constructor
  · intro h C hC σ hA
    exact (CNF.eval_eq_true_iff σ B).mp (h σ hA) C hC
  · intro h σ hA
    exact (CNF.eval_eq_true_iff σ B).mpr fun C hC ↦ h C hC σ hA

/-- Reflexivity of `CNFEntails`. -/
theorem CNFEntails.refl (A : CNF V) : CNFEntails A A :=
  fun _ h ↦ h

/-- Transitivity of `CNFEntails`. -/
theorem CNFEntails.trans {A B C : CNF V} (hAB : CNFEntails A B) (hBC : CNFEntails B C) :
    CNFEntails A C :=
  fun σ hA ↦ hBC σ (hAB σ hA)

/-- A clause belongs to `A` implies `A` entails that clause. -/
theorem cnfEntailsClause_of_mem {A : CNF V} {C : Clause V} (hC : C ∈ A) :
    CNFEntailsClause A C :=
  fun σ hA ↦ (CNF.eval_eq_true_iff σ A).mp hA C hC

/-- A subclause entailment weakens to any superclause. -/
theorem CNFEntailsClause.of_subset {A : CNF V} {P C : Clause V}
    (hP : CNFEntailsClause A P) (hPC : ∀ l ∈ P, l ∈ C) : CNFEntailsClause A C := by
  intro σ hA
  obtain ⟨l, hl, hσ⟩ := (Clause.eval_eq_true_iff σ P).mp (hP σ hA)
  exact (Clause.eval_eq_true_iff σ C).mpr ⟨l, hPC l hl, hσ⟩

/-- Variables appearing in a single clause. -/
def clauseVars (C : Clause V) : List V :=
  C.map Prod.fst

/-- Membership in `clauseVars`. -/
theorem mem_clauseVars_iff {C : Clause V} {v : V} :
    v ∈ clauseVars C ↔ ∃ b : Bool, (v, b) ∈ C := by
  simp only [clauseVars, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨_, b, hb, rfl⟩
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨v, b, hb, rfl⟩

/-- A clause only depends on assignments to its variables. -/
theorem Clause.eval_congr {σ τ : V → Bool} {C : Clause V}
    (h : ∀ v ∈ clauseVars C, σ v = τ v) : C.eval σ = C.eval τ := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  exact exists_congr fun l ↦ and_congr_right fun hl ↦ by
    rw [h l.1 (mem_clauseVars_iff.mpr ⟨l.2, hl⟩)]

section VariableSets

variable [DecidableEq V]

/-- The set of shared variables $V_s = \mathrm{Var}(A) \cap \mathrm{Var}(B)$. -/
@[expose] def sharedVars (A B : CNF V) : Finset V :=
  A.vars.toFinset ∩ B.vars.toFinset

/-- The set of local variables $L_A = \mathrm{Var}(A) \setminus \mathrm{Var}(B)$ of `A` relative
to `B`. -/
@[expose] def localVars (A B : CNF V) : Finset V :=
  A.vars.toFinset \ B.vars.toFinset

/-- Membership in `sharedVars A B`. -/
theorem mem_sharedVars_iff {A B : CNF V} {v : V} :
    v ∈ sharedVars A B ↔ v ∈ A.vars ∧ v ∈ B.vars := by
  simp [sharedVars]

/-- Membership in `localVars A B`. -/
theorem mem_localVars_iff {A B : CNF V} {v : V} :
    v ∈ localVars A B ↔ v ∈ A.vars ∧ v ∉ B.vars := by
  simp [localVars]

/-- `sharedVars` is symmetric. -/
theorem sharedVars_comm (A B : CNF V) : sharedVars A B = sharedVars B A :=
  Finset.inter_comm _ _

/-- `localVars A B` equals `A.vars.toFinset \ sharedVars A B`. -/
theorem localVars_eq_sdiff_sharedVars (A B : CNF V) :
    localVars A B = A.vars.toFinset \ sharedVars A B := by
  ext v
  simp only [mem_localVars_iff, Finset.mem_sdiff, List.mem_toFinset, mem_sharedVars_iff]
  tauto

/-- Duplicate-free list of local variables $L_A = \mathrm{Var}(A) \setminus \mathrm{Var}(B)$. -/
@[expose] def localVarList (A B : CNF V) : List V :=
  (A.vars.filter fun v ↦ decide (v ∉ B.vars)).dedup

/-- `localVarList A B` has the exact same elements as `localVars A B`. -/
theorem mem_localVarList_iff {A B : CNF V} {v : V} :
    v ∈ localVarList A B ↔ v ∈ localVars A B := by
  simp [localVarList, localVars]

/-- `localVarList A B` converts to `localVars A B` as a `Finset`. -/
theorem toFinset_localVarList (A B : CNF V) :
    (localVarList A B).toFinset = localVars A B := by
  ext v
  simp [mem_localVarList_iff]

/-- `localVarList A B` is duplicate-free. -/
theorem nodup_localVarList (A B : CNF V) : (localVarList A B).Nodup :=
  List.nodup_dedup _

end VariableSets

/-! ### Semantic and CNF interpolants (`main.tex:350-377`) -/

/-- A predicate `P` on assignments depends only on variables in `S`. -/
def DependsOnlyOn (S : Set V) (P : (V → Bool) → Prop) : Prop :=
  ∀ σ τ : V → Bool, (∀ v ∈ S, σ v = τ v) → (P σ ↔ P τ)

/-- A semantic interpolant for `(A, B)` is a Boolean predicate on assignments that:
1. is entailed by `A`,
2. is unsatisfiable together with `B`, and
3. depends only on the shared variables $\mathrm{Var}(A) \cap \mathrm{Var}(B)$. -/
def IsSemInterpolant (A B : CNF V) (P : (V → Bool) → Prop) : Prop :=
  (∀ σ, A.eval σ = true → P σ) ∧
    (∀ σ, P σ → B.eval σ = true → False) ∧
    DependsOnlyOn {v : V | v ∈ A.vars ∧ v ∈ B.vars} P

/-- A CNF interpolant for `(A, B)` (`main.tex:350-358`) is a CNF formula `I` satisfying:
1. $A \Rightarrow I$,
2. $I \wedge B$ is unsatisfiable, and
3. $\mathrm{Var}(I) \subseteq \mathrm{Var}(A) \cap \mathrm{Var}(B)$. -/
def IsCNFInterpolant (A B I : CNF V) : Prop :=
  CNFEntails A I ∧
    ¬ (I ++ B).Satisfiable ∧
    ∀ v ∈ I.vars, v ∈ A.vars ∧ v ∈ B.vars

/-- Unfolding characterization of `IsCNFInterpolant`. -/
theorem isCNFInterpolant_iff {A B I : CNF V} :
    IsCNFInterpolant A B I ↔
      CNFEntails A I ∧ ¬ (I ++ B).Satisfiable ∧ ∀ v ∈ I.vars, v ∈ A.vars ∧ v ∈ B.vars :=
  Iff.rfl

/-- First condition of a CNF interpolant: `A ⊨ I`. -/
theorem IsCNFInterpolant.entails {A B I : CNF V} (h : IsCNFInterpolant A B I) :
    CNFEntails A I := h.1

/-- Second condition of a CNF interpolant: `I ∧ B` is unsatisfiable. -/
theorem IsCNFInterpolant.unsat_right {A B I : CNF V} (h : IsCNFInterpolant A B I) :
    ¬ (I ++ B).Satisfiable := h.2.1

/-- Third condition of a CNF interpolant: every variable of `I` is shared by `A` and `B`. -/
theorem IsCNFInterpolant.vars_subset {A B I : CNF V} (h : IsCNFInterpolant A B I) :
    ∀ v ∈ I.vars, v ∈ A.vars ∧ v ∈ B.vars := h.2.2

/-- Every CNF interpolant induces a semantic interpolant via `CNF.eval`. -/
theorem IsCNFInterpolant.toSemInterpolant {A B I : CNF V} (h : IsCNFInterpolant A B I) :
    IsSemInterpolant A B (fun σ ↦ I.eval σ = true) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro σ hI hB
    exact h.2.1 ⟨σ, by simp [CNF.eval_append, hI, hB]⟩
  · intro σ τ hEq
    dsimp only
    have hcongr := CNF.eval_congr (φ := I) fun v hv ↦ hEq v (h.2.2 v hv)
    rw [hcongr]

/-- Existence of a semantic interpolant forces `A ∧ B` to be unsatisfiable. -/
theorem IsSemInterpolant.not_satisfiable {A B : CNF V} {P : (V → Bool) → Prop}
    (h : IsSemInterpolant A B P) : ¬ (A ++ B).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_append, Bool.and_eq_true] at hσ
  exact h.2.1 σ (h.1 σ hσ.1) hσ.2

/-- Existence of a CNF interpolant forces `A ∧ B` to be unsatisfiable. -/
theorem IsCNFInterpolant.not_satisfiable {A B I : CNF V} (h : IsCNFInterpolant A B I) :
    ¬ (A ++ B).Satisfiable :=
  h.toSemInterpolant.not_satisfiable

/-- Bridge to `Cslib.Logic.PL.CNF.IsInterpolant`: a CNF interpolant `I` of
`A.relabel (Sum.map id Sum.inl)` and `B.relabel (Sum.map id Sum.inr)` defines an upstream
`Cslib.Logic.PL.CNF.IsInterpolant` over the shared variable type `X`. -/
theorem isInterpolant_of_isCNFInterpolant {X Y Z : Type*}
    {A : CNF (X ⊕ Y)} {B : CNF (X ⊕ Z)} {I : CNF (X ⊕ (Y ⊕ Z))}
    (hI : IsCNFInterpolant (A.relabel (Sum.map id Sum.inl))
      (B.relabel (Sum.map id Sum.inr)) I) :
    A.IsInterpolant B (fun a ↦ I.eval (Sum.elim a fun _ ↦ false)) := by
  have hvars : ∀ v ∈ I.vars, ∃ x : X, v = Sum.inl x := by
    intro v hv
    obtain ⟨hvA, hvB⟩ := hI.2.2 v hv
    rw [CNF.vars_relabel, List.mem_map] at hvA hvB
    obtain ⟨u₁, -, hu₁⟩ := hvA
    obtain ⟨u₂, -, hu₂⟩ := hvB
    cases u₁ with
    | inl x => exact ⟨x, hu₁.symm⟩
    | inr y =>
      cases u₂ with
      | inl x => exact ⟨x, hu₂.symm⟩
      | inr z =>
        have hEq : (Sum.inr (Sum.inl y) : X ⊕ (Y ⊕ Z)) = Sum.inr (Sum.inr z) :=
          hu₁.trans hu₂.symm
        cases hEq
  have heval : ∀ (a : X → Bool) (yz : Y ⊕ Z → Bool),
      I.eval (Sum.elim a yz) = I.eval (Sum.elim a fun _ ↦ false) := by
    intro a yz
    refine CNF.eval_congr fun v hv ↦ ?_
    obtain ⟨x, rfl⟩ := hvars v hv
    rfl
  constructor
  · intro a y hA
    have hA' : (A.relabel (Sum.map id (Sum.inl : Y → Y ⊕ Z))).eval
        (Sum.elim a (Sum.elim y fun _ : Z ↦ false)) = true := by
      rw [CNF.eval_relabel]
      have hcomp : Sum.elim a (Sum.elim y fun _ : Z ↦ false) ∘
          Sum.map id (Sum.inl : Y → Y ⊕ Z) = Sum.elim a y :=
        funext fun | .inl _ => rfl | .inr _ => rfl
      rwa [hcomp]
    have hIe := hI.1 _ hA'
    rwa [heval] at hIe
  · intro a z hB
    rw [Bool.eq_false_iff]
    intro htrue
    have hB' : (B.relabel (Sum.map id (Sum.inr : Z → Y ⊕ Z))).eval
        (Sum.elim a (Sum.elim (fun _ : Y ↦ false) z)) = true := by
      rw [CNF.eval_relabel]
      have hcomp : Sum.elim a (Sum.elim (fun _ : Y ↦ false) z) ∘
          Sum.map id (Sum.inr : Z → Y ⊕ Z) = Sum.elim a z :=
        funext fun | .inl _ => rfl | .inr _ => rfl
      rwa [hcomp]
    have hIe : I.eval (Sum.elim a (Sum.elim (fun _ : Y ↦ false) z)) = true := by
      rwa [heval]
    exact hI.2.1 ⟨Sum.elim a (Sum.elim (fun _ : Y ↦ false) z), by
      rw [CNF.eval_append, hIe, hB']; rfl⟩

/-! ### Strongest and weakest interpolants (Proposition 3.1, `main.tex:364-377`) -/

/-- The semantic strongest interpolant $\exists L_A.\, A$ (`main.tex:364-377`): an assignment `σ`
satisfies $\exists L_A.\, A$ iff `σ` agrees outside $L_A = \mathrm{Var}(A) \setminus
\mathrm{Var}(B)$ with some model of `A`. -/
def strongestInterpolantSem (A B : CNF V) (σ : V → Bool) : Prop :=
  ∃ τ : V → Bool, (∀ v, ¬ (v ∈ A.vars ∧ v ∉ B.vars) → τ v = σ v) ∧ A.eval τ = true

/-- Semantic characterization of `strongestInterpolantSem`. -/
theorem strongestInterpolantSem_iff {A B : CNF V} {σ : V → Bool} :
    strongestInterpolantSem A B σ ↔
      ∃ τ : V → Bool, (∀ v, ¬ (v ∈ A.vars ∧ v ∉ B.vars) → τ v = σ v) ∧ A.eval τ = true :=
  Iff.rfl

/-- The semantic weakest interpolant $\neg \exists L_B.\, B$ (`main.tex:364-377`): an assignment
`σ` satisfies $\neg \exists L_B.\, B$ iff no assignment agreeing with `σ` outside
$L_B = \mathrm{Var}(B) \setminus \mathrm{Var}(A)$ satisfies `B`. -/
def weakestInterpolantSem (A B : CNF V) (σ : V → Bool) : Prop :=
  ¬ ∃ τ : V → Bool, (∀ v, ¬ (v ∈ B.vars ∧ v ∉ A.vars) → τ v = σ v) ∧ B.eval τ = true

/-- Semantic characterization of `weakestInterpolantSem`. -/
theorem weakestInterpolantSem_iff {A B : CNF V} {σ : V → Bool} :
    weakestInterpolantSem A B σ ↔
      ¬ ∃ τ : V → Bool, (∀ v, ¬ (v ∈ B.vars ∧ v ∉ A.vars) → τ v = σ v) ∧ B.eval τ = true :=
  Iff.rfl

/-- **Proposition `prop:strongest-weakest-interpolant` (Part 1, `main.tex:364-377`)**:
when `A ∧ B` is unsatisfiable, $\exists L_A.\, A$ is a semantic interpolant of `(A, B)`, and it
entails every semantic interpolant `P` of `(A, B)`. -/
theorem strongestInterpolantSem_spec {A B : CNF V} (hunsat : ¬ (A ++ B).Satisfiable) :
    IsSemInterpolant A B (strongestInterpolantSem A B) ∧
      ∀ P, IsSemInterpolant A B P → SemEntails (strongestInterpolantSem A B) P := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro σ hA
    exact ⟨σ, fun _ _ ↦ rfl, hA⟩
  · rintro σ ⟨τ, hagree, hA⟩ hB
    have hBτ : B.eval τ = true := by
      have hcongr : B.eval τ = B.eval σ :=
        CNF.eval_congr fun v hv ↦ hagree v fun h ↦ h.2 hv
      rwa [hcongr]
    exact hunsat ⟨τ, by simp [CNF.eval_append, hA, hBτ]⟩
  · intro σ₁ σ₂ hEq
    classical
    constructor
    · rintro ⟨τ, hagree, hA⟩
      refine ⟨fun v ↦ if v ∈ A.vars ∧ v ∉ B.vars then τ v else σ₂ v, ?_, ?_⟩
      · intro v hv
        simp [hv]
      · have hcongr : A.eval (fun v ↦ if v ∈ A.vars ∧ v ∉ B.vars then τ v else σ₂ v) =
            A.eval τ := by
          refine CNF.eval_congr fun v hvA ↦ ?_
          by_cases hvB : v ∈ B.vars
          · have hnot : ¬ (v ∈ A.vars ∧ v ∉ B.vars) := fun h ↦ h.2 hvB
            simp only [hnot, ↓reduceIte]
            exact (hEq v ⟨hvA, hvB⟩).symm.trans (hagree v hnot).symm
          · simp [hvA, hvB]
        rwa [hcongr]
    · rintro ⟨τ, hagree, hA⟩
      refine ⟨fun v ↦ if v ∈ A.vars ∧ v ∉ B.vars then τ v else σ₁ v, ?_, ?_⟩
      · intro v hv
        simp [hv]
      · have hcongr : A.eval (fun v ↦ if v ∈ A.vars ∧ v ∉ B.vars then τ v else σ₁ v) =
            A.eval τ := by
          refine CNF.eval_congr fun v hvA ↦ ?_
          by_cases hvB : v ∈ B.vars
          · have hnot : ¬ (v ∈ A.vars ∧ v ∉ B.vars) := fun h ↦ h.2 hvB
            simp only [hnot, ↓reduceIte]
            exact (hEq v ⟨hvA, hvB⟩).trans (hagree v hnot).symm
          · simp [hvA, hvB]
        rwa [hcongr]
  · intro P hP σ ⟨τ, hagree, hA⟩
    have hPτ : P τ := hP.1 τ hA
    exact (hP.2.2 τ σ fun v hv ↦ hagree v fun h ↦ h.2 hv.2).mp hPτ

/-- **Proposition `prop:strongest-weakest-interpolant` (Part 2, `main.tex:364-377`)**:
when `A ∧ B` is unsatisfiable, $\neg \exists L_B.\, B$ is a semantic interpolant of `(A, B)`, and
every semantic interpolant `P` of `(A, B)` entails it. -/
theorem weakestInterpolantSem_spec {A B : CNF V} (hunsat : ¬ (A ++ B).Satisfiable) :
    IsSemInterpolant A B (weakestInterpolantSem A B) ∧
      ∀ P, IsSemInterpolant A B P → SemEntails P (weakestInterpolantSem A B) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro σ hA ⟨τ, hagree, hB⟩
    have hAτ : A.eval τ = true := by
      have hcongr : A.eval τ = A.eval σ :=
        CNF.eval_congr fun v hv ↦ hagree v fun h ↦ h.2 hv
      rwa [hcongr]
    exact hunsat ⟨τ, by simp [CNF.eval_append, hAτ, hB]⟩
  · intro σ hW hB
    exact hW ⟨σ, fun _ _ ↦ rfl, hB⟩
  · intro σ₁ σ₂ hEq
    have hBA : ¬ (B ++ A).Satisfiable := fun ⟨σ, hσ⟩ ↦ hunsat ⟨σ, by
      rw [CNF.eval_append, Bool.and_eq_true] at hσ ⊢
      exact ⟨hσ.2, hσ.1⟩⟩
    have hdep := (strongestInterpolantSem_spec hBA).1.2.2 σ₁ σ₂ fun v hv ↦ hEq v ⟨hv.2, hv.1⟩
    exact not_congr hdep
  · intro P hP σ hPσ ⟨τ, hagree, hB⟩
    have hPτ : P τ := (hP.2.2 σ τ fun v hv ↦ (hagree v fun h ↦ h.2 hv.1).symm).mp hPσ
    exact hP.2.1 τ hPτ hB

/-- **Proposition `prop:strongest-weakest-interpolant` (`main.tex:364-377`, semantic form)**:
for any unsatisfiable pair `(A, B)` of CNF formulas, $\exists L_A.\, A$ is the strongest
interpolant and $\neg \exists L_B.\, B$ is the weakest interpolant under entailment. -/
theorem strongest_weakest_sem_interpolants {A B : CNF V} (hunsat : ¬ (A ++ B).Satisfiable) :
    (IsSemInterpolant A B (strongestInterpolantSem A B) ∧
      ∀ P, IsSemInterpolant A B P → SemEntails (strongestInterpolantSem A B) P) ∧
    (IsSemInterpolant A B (weakestInterpolantSem A B) ∧
      ∀ P, IsSemInterpolant A B P → SemEntails P (weakestInterpolantSem A B)) :=
  ⟨strongestInterpolantSem_spec hunsat, weakestInterpolantSem_spec hunsat⟩

/-! ### Davis--Putnam variable elimination (`main.tex:909-915`) -/

section DavisPutnam

variable [DecidableEq V]

/-- Single-variable Davis--Putnam elimination (`main.tex:909-915`): given `A` and a variable `v`,
retain clauses not mentioning `v` and add the full Cartesian product of resolvents on `v` between
non-tautological positive and negative occurrences of `v`. -/
@[expose] def dpElimVar (A : CNF V) (v : V) : CNF V :=
  let noV := A.filter fun C ↦ decide ((v, true) ∉ C ∧ (v, false) ∉ C)
  let posV := A.filter fun C ↦ decide ((v, true) ∈ C ∧ (v, false) ∉ C)
  let negV := A.filter fun C ↦ decide ((v, false) ∈ C ∧ (v, true) ∉ C)
  let resolvents := posV.flatMap fun C₁ ↦ negV.map fun C₂ ↦ (C₁.resolvent C₂ v).dedup
  noV ++ resolvents

/-- Iterated Davis--Putnam elimination over a list of variables `vs`. -/
@[expose] def dpElimVars (A : CNF V) (vs : List V) : CNF V :=
  vs.foldl dpElimVar A

/-- The DP-style strongest interpolant $I_s$ of `(A, B)` obtained by eliminating every local
variable $v \in L_A = \mathrm{Var}(A) \setminus \mathrm{Var}(B)$ via Davis--Putnam resolution
(`main.tex:909-915`). -/
@[expose] def dpStrongestInterpolant (A B : CNF V) : CNF V :=
  dpElimVars A (localVarList A B)

/-- Membership characterization for `dpElimVar A v`. -/
theorem mem_dpElimVar_iff {A : CNF V} {v : V} {C : Clause V} :
    C ∈ dpElimVar A v ↔
      (C ∈ A ∧ (v, true) ∉ C ∧ (v, false) ∉ C) ∨
      ∃ C₁ ∈ A, ∃ C₂ ∈ A,
        (v, true) ∈ C₁ ∧ (v, false) ∉ C₁ ∧
        (v, false) ∈ C₂ ∧ (v, true) ∉ C₂ ∧
        (C₁.resolvent C₂ v).dedup = C := by
  simp only [dpElimVar, List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_flatMap,
    List.mem_map]
  constructor
  · rintro (⟨hC, h1, h2⟩ | ⟨C₁, ⟨hC₁, hp1, hn1⟩, C₂, ⟨hC₂, hn2, hp2⟩, rfl⟩)
    · exact Or.inl ⟨hC, h1, h2⟩
    · exact Or.inr ⟨C₁, hC₁, C₂, hC₂, hp1, hn1, hn2, hp2, rfl⟩
  · rintro (⟨hC, h1, h2⟩ | ⟨C₁, hC₁, C₂, hC₂, hp1, hn1, hn2, hp2, rfl⟩)
    · exact Or.inl ⟨hC, h1, h2⟩
    · exact Or.inr ⟨C₁, ⟨hC₁, hp1, hn1⟩, C₂, ⟨hC₂, hn2, hp2⟩, rfl⟩

/-- Eliminating `v` removes `v` and introduces no variables outside `A`. -/
theorem mem_vars_dpElimVar_imp {A : CNF V} {v u : V} (hu : u ∈ (dpElimVar A v).vars) :
    u ∈ A.vars ∧ u ≠ v := by
  obtain ⟨C, hC, b, hb⟩ := CNF.mem_vars.mp hu
  rcases mem_dpElimVar_iff.mp hC with ⟨hCA, hnt, hnf⟩ |
      ⟨C₁, hC₁, C₂, hC₂, _, hnf₁, _, hnt₂, rfl⟩
  · refine ⟨CNF.mem_vars.mpr ⟨C, hCA, b, hb⟩, ?_⟩
    rintro rfl
    cases b
    · exact hnf hb
    · exact hnt hb
  · have hres := List.mem_dedup.mp hb
    rcases Clause.mem_resolvent.mp hres with ⟨h1, hne1⟩ | ⟨h2, hne2⟩
    · refine ⟨CNF.mem_vars.mpr ⟨C₁, hC₁, b, h1⟩, ?_⟩
      rintro rfl
      cases b
      · exact hnf₁ h1
      · exact hne1 rfl
    · refine ⟨CNF.mem_vars.mpr ⟨C₂, hC₂, b, h2⟩, ?_⟩
      rintro rfl
      cases b
      · exact hne2 rfl
      · exact hnt₂ h2

/-- Semantic equivalence of single-variable Davis--Putnam elimination:
$\mathrm{DP}_v(A) \equiv \exists v.\, A$. -/
theorem eval_dpElimVar_iff (A : CNF V) (v : V) (σ : V → Bool) :
    (dpElimVar A v).eval σ = true ↔ ∃ b : Bool, A.eval (Function.update σ v b) = true := by
  constructor
  · intro hDP
    by_contra hnone
    push Not at hnone
    have hfalse : ¬ A.eval (Function.update σ v false) = true := hnone false
    have htrue : ¬ A.eval (Function.update σ v true) = true := hnone true
    rw [CNF.eval_eq_true_iff] at hfalse htrue
    push Not at hfalse htrue
    obtain ⟨C₁, hC₁, hC₁f⟩ := hfalse
    obtain ⟨C₂, hC₂, hC₂t⟩ := htrue
    have hnf₁ : (v, false) ∉ C₁ := by
      intro hmem
      exact hC₁f ((Clause.eval_eq_true_iff _ _).mpr ⟨(v, false), hmem, Function.update_self _ _ _⟩)
    have hnt₂ : (v, true) ∉ C₂ := by
      intro hmem
      exact hC₂t ((Clause.eval_eq_true_iff _ _).mpr ⟨(v, true), hmem, Function.update_self _ _ _⟩)
    have hp₁ : (v, true) ∈ C₁ := by
      by_contra hnt₁
      have hmem : C₁ ∈ dpElimVar A v := mem_dpElimVar_iff.mpr (Or.inl ⟨hC₁, hnt₁, hnf₁⟩)
      have hsat : C₁.eval σ = true := (CNF.eval_eq_true_iff σ _).mp hDP C₁ hmem
      have hcongr : C₁.eval (Function.update σ v false) = C₁.eval σ := by
        refine Clause.eval_congr fun u hu ↦ ?_
        obtain ⟨b, hb⟩ := mem_clauseVars_iff.mp hu
        have huv : u ≠ v := by
          rintro rfl
          cases b
          · exact hnf₁ hb
          · exact hnt₁ hb
        exact Function.update_of_ne huv false σ
      exact hC₁f (hcongr.trans hsat)
    have hn₂ : (v, false) ∈ C₂ := by
      by_contra hnf₂
      have hmem : C₂ ∈ dpElimVar A v := mem_dpElimVar_iff.mpr (Or.inl ⟨hC₂, hnt₂, hnf₂⟩)
      have hsat : C₂.eval σ = true := (CNF.eval_eq_true_iff σ _).mp hDP C₂ hmem
      have hcongr : C₂.eval (Function.update σ v true) = C₂.eval σ := by
        refine Clause.eval_congr fun u hu ↦ ?_
        obtain ⟨b, hb⟩ := mem_clauseVars_iff.mp hu
        have huv : u ≠ v := by
          rintro rfl
          cases b
          · exact hnf₂ hb
          · exact hnt₂ hb
        exact Function.update_of_ne huv true σ
      exact hC₂t (hcongr.trans hsat)
    have hresMem : (C₁.resolvent C₂ v).dedup ∈ dpElimVar A v :=
      mem_dpElimVar_iff.mpr (Or.inr ⟨C₁, hC₁, C₂, hC₂, hp₁, hnf₁, hn₂, hnt₂, rfl⟩)
    have hresSat : Clause.eval σ (C₁.resolvent C₂ v).dedup = true :=
      (CNF.eval_eq_true_iff σ _).mp hDP _ hresMem
    obtain ⟨⟨u, p⟩, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ _).mp hresSat
    rcases Clause.mem_resolvent.mp (List.mem_dedup.mp hl) with ⟨hl₁, hne₁⟩ | ⟨hl₂, hne₂⟩
    · have huv : u ≠ v := by
        rintro rfl
        cases p
        · exact hnf₁ hl₁
        · exact hne₁ rfl
      exact hC₁f ((Clause.eval_eq_true_iff _ _).mpr ⟨(u, p), hl₁, by
        simpa [Function.update_of_ne huv] using hlσ⟩)
    · have huv : u ≠ v := by
        rintro rfl
        cases p
        · exact hne₂ rfl
        · exact hnt₂ hl₂
      exact hC₂t ((Clause.eval_eq_true_iff _ _).mpr ⟨(u, p), hl₂, by
        simpa [Function.update_of_ne huv] using hlσ⟩)
  · rintro ⟨b, hA⟩
    rw [CNF.eval_eq_true_iff]
    intro C hC
    have hCupd : C.eval (Function.update σ v b) = true := by
      rcases mem_dpElimVar_iff.mp hC with ⟨hCA, _, _⟩ |
          ⟨C₁, hC₁, C₂, hC₂, _, _, _, _, rfl⟩
      · exact (CNF.eval_eq_true_iff _ A).mp hA C hCA
      · have h1 := (CNF.eval_eq_true_iff _ A).mp hA C₁ hC₁
        have h2 := (CNF.eval_eq_true_iff _ A).mp hA C₂ hC₂
        have hres := Clause.eval_resolvent v h1 h2
        rw [Clause.eval_eq_true_iff] at hres ⊢
        obtain ⟨l, hl, hσ⟩ := hres
        exact ⟨l, List.mem_dedup.mpr hl, hσ⟩
    have hcongr : C.eval σ = C.eval (Function.update σ v b) := by
      refine Clause.eval_congr fun u hu ↦ ?_
      obtain ⟨p, hp⟩ := mem_clauseVars_iff.mp hu
      have huv : u ≠ v := (mem_vars_dpElimVar_imp (CNF.mem_vars.mpr ⟨C, hC, p, hp⟩)).2
      exact (Function.update_of_ne huv b σ).symm
    rwa [hcongr]

/-- Iterated Davis--Putnam elimination removes every variable in `vs` and introduces no new
variables. -/
theorem mem_vars_dpElimVars_imp {A : CNF V} {vs : List V} {u : V}
    (hu : u ∈ (dpElimVars A vs).vars) : u ∈ A.vars ∧ u ∉ vs := by
  induction vs generalizing A with
  | nil => exact ⟨hu, List.not_mem_nil⟩
  | cons v vs ih =>
    simp only [dpElimVars, List.foldl_cons] at hu
    obtain ⟨h1, h2⟩ := ih hu
    obtain ⟨hA, hne⟩ := mem_vars_dpElimVar_imp h1
    exact ⟨hA, by simp [hne, h2]⟩

/-- Semantic equivalence of iterated Davis--Putnam elimination:
$\mathrm{DP}_{vs}(A) \equiv \exists vs.\, A$. -/
theorem eval_dpElimVars_iff (A : CNF V) (vs : List V) (σ : V → Bool) :
    (dpElimVars A vs).eval σ = true ↔
      ∃ τ : V → Bool, (∀ u, u ∉ vs → τ u = σ u) ∧ A.eval τ = true := by
  induction vs generalizing A σ with
  | nil =>
    simp only [dpElimVars, List.foldl_nil, List.not_mem_nil, not_false_eq_true, forall_true_left]
    exact ⟨fun h ↦ ⟨σ, fun _ ↦ rfl, h⟩, fun ⟨τ, hτ, hA⟩ ↦ by
      have : τ = σ := funext hτ
      rwa [← this]⟩
  | cons v vs ih =>
    change (dpElimVars (dpElimVar A v) vs).eval σ = true ↔ _
    rw [ih (dpElimVar A v) σ]
    constructor
    · rintro ⟨τ, hagree, hDP⟩
      obtain ⟨b, hA⟩ := (eval_dpElimVar_iff A v τ).mp hDP
      refine ⟨Function.update τ v b, ?_, hA⟩
      intro u hu
      simp only [List.mem_cons, not_or] at hu
      rw [Function.update_of_ne hu.1, hagree u hu.2]
    · rintro ⟨τ, hagree, hA⟩
      refine ⟨Function.update τ v (σ v), ?_, ?_⟩
      · intro u hu
        by_cases huv : u = v
        · subst huv; simp
        · rw [Function.update_of_ne huv]
          exact hagree u (by simp [huv, hu])
      · rw [eval_dpElimVar_iff]
        refine ⟨τ v, ?_⟩
        have hEq : Function.update (Function.update τ v (σ v)) v (τ v) = τ := by
          funext u
          by_cases huv : u = v
          · subst huv; simp
          · simp [Function.update_of_ne huv]
        rwa [hEq]

/-- Every clause in `dpElimVar A v` is derivable from `A` by resolution up to literal
deduplication; in particular, `A` entails `dpElimVar A v`. -/
theorem cnfEntails_dpElimVar (A : CNF V) (v : V) : CNFEntails A (dpElimVar A v) := by
  intro σ hA
  exact (eval_dpElimVar_iff A v σ).mpr ⟨σ v, by simpa [Function.update_eq_self] using hA⟩

/-- `A` semantically entails `dpElimVars A vs` for any variable list `vs`. -/
theorem cnfEntails_dpElimVars (A : CNF V) (vs : List V) : CNFEntails A (dpElimVars A vs) := by
  intro σ hA
  exact (eval_dpElimVars_iff A vs σ).mpr ⟨σ, fun _ _ ↦ rfl, hA⟩

/-- Variables of `dpStrongestInterpolant A B` lie in the shared variables $V_s$. -/
theorem vars_dpStrongestInterpolant_subset (A B : CNF V) :
    ∀ v ∈ (dpStrongestInterpolant A B).vars, v ∈ A.vars ∧ v ∈ B.vars := by
  intro v hv
  obtain ⟨hvA, hnotL⟩ := mem_vars_dpElimVars_imp hv
  refine ⟨hvA, ?_⟩
  by_contra hvB
  exact hnotL (mem_localVarList_iff.mpr (mem_localVars_iff.mpr ⟨hvA, hvB⟩))

/-- Semantic equivalence $I_s \equiv \exists L_A.\, A$ (`main.tex:909-915`). -/
theorem eval_dpStrongestInterpolant_iff (A B : CNF V) (σ : V → Bool) :
    (dpStrongestInterpolant A B).eval σ = true ↔ strongestInterpolantSem A B σ := by
  rw [dpStrongestInterpolant, eval_dpElimVars_iff]
  refine exists_congr fun τ ↦ and_congr_left fun _ ↦ ?_
  refine forall_congr' fun v ↦ ?_
  rw [mem_localVarList_iff, mem_localVars_iff]

/-- Every DP elimination over any list `vs` covering `localVars A B` yields a CNF interpolant of
`(A, B)` equivalent to $\exists L_A.\, A$. -/
theorem isCNFInterpolant_dpElimVars {A B : CNF V} {vs : List V}
    (hunsat : ¬ (A ++ B).Satisfiable) (hvs : vs.toFinset = localVars A B) :
    IsCNFInterpolant A B (dpElimVars A vs) := by
  have hmem : ∀ v, v ∈ vs ↔ v ∈ A.vars ∧ v ∉ B.vars := by
    intro v
    rw [← List.mem_toFinset, hvs, mem_localVars_iff]
  have heval : ∀ σ, (dpElimVars A vs).eval σ = true ↔ strongestInterpolantSem A B σ := by
    intro σ
    rw [eval_dpElimVars_iff]
    exact exists_congr fun τ ↦ and_congr_left fun _ ↦ forall_congr' fun v ↦ by rw [hmem v]
  have hspec := (strongestInterpolantSem_spec hunsat).1
  refine ⟨fun σ hA ↦ (heval σ).mpr (hspec.1 σ hA), ?_, ?_⟩
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    exact hspec.2.1 σ ((heval σ).mp hσ.1) hσ.2
  · intro v hv
    obtain ⟨hvA, hvnot⟩ := mem_vars_dpElimVars_imp hv
    refine ⟨hvA, ?_⟩
    by_contra hvB
    exact hvnot ((hmem v).mpr ⟨hvA, hvB⟩)

/-- `dpStrongestInterpolant A B` is a CNF interpolant of `(A, B)` when `A ∧ B` is
unsatisfiable. -/
theorem isCNFInterpolant_dpStrongestInterpolant {A B : CNF V} (hunsat : ¬ (A ++ B).Satisfiable) :
    IsCNFInterpolant A B (dpStrongestInterpolant A B) :=
  isCNFInterpolant_dpElimVars hunsat (toFinset_localVarList A B)

/-- `dpStrongestInterpolant A B` semantically entails every CNF interpolant `I` of `(A, B)`. -/
theorem dpStrongestInterpolant_strongest {A B I : CNF V} (hunsat : ¬ (A ++ B).Satisfiable)
    (hI : IsCNFInterpolant A B I) : CNFEntails (dpStrongestInterpolant A B) I := by
  intro σ hIs
  exact (strongestInterpolantSem_spec hunsat).2 _ hI.toSemInterpolant σ
    ((eval_dpStrongestInterpolant_iff A B σ).mp hIs)

end DavisPutnam

/-! ### Canonical CNF weakest interpolant over $V_s$ -/

section CanonicalCNF

/-- The single clause over `S` falsified solely by the assignment sending `v ∈ S` to `true` iff
`v ∈ T`: $\bigvee_{v \in S} (v, \neg \mathbf{1}_{v \in T})$. -/
noncomputable def blockingClause (S T : Finset V) : Clause V := by
  classical
  exact S.toList.map fun v ↦ (v, if v ∈ T then false else true)

/-- `blockingClause S T` holds at `σ` iff `σ` differs from `fun v ↦ if v ∈ T then true else false`
on at least one variable `v ∈ S`. -/
theorem eval_blockingClause_iff (S T : Finset V) (σ : V → Bool) :
    (blockingClause S T).eval σ = true ↔ ∃ v ∈ S, (σ v = true ↔ v ∉ T) := by
  classical
  simp only [blockingClause, Clause.eval_eq_true_iff, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hσ⟩
    refine ⟨v, hv, ?_⟩
    by_cases hvT : v ∈ T <;> simp_all
  · rintro ⟨v, hv, hdiff⟩
    refine ⟨(v, if v ∈ T then false else true), ⟨v, hv, rfl⟩, ?_⟩
    by_cases hvT : v ∈ T <;> simp_all

/-- Canonical CNF formula over a finite variable set `S` representing a predicate `P` that depends
only on `S`: conjoin the blocking clauses of all subsets `T ⊆ S` whose characteristic assignment
falsifies `P`. -/
noncomputable def canonicalCNF (S : Finset V) (P : (V → Bool) → Prop) : CNF V := by
  classical
  exact (S.powerset.filter fun T ↦ ¬ P (fun v ↦ if v ∈ T then true else false)).toList.map
    (blockingClause S)

/-- Every variable appearing in `canonicalCNF S P` belongs to `S`. -/
theorem mem_vars_canonicalCNF_imp {S : Finset V} {P : (V → Bool) → Prop} {v : V}
    (hv : v ∈ (canonicalCNF S P).vars) : v ∈ S := by
  classical
  obtain ⟨C, hC, b, hb⟩ := CNF.mem_vars.mp hv
  simp only [canonicalCNF, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_powerset] at hC
  obtain ⟨T, _, rfl⟩ := hC
  simp only [blockingClause, List.mem_map, Finset.mem_toList] at hb
  obtain ⟨u, hu, hEq⟩ := hb
  have huv : u = v := congrArg Prod.fst hEq
  exact huv ▸ hu

/-- When `P` depends only on `S`, `canonicalCNF S P` is semantically equivalent to `P`. -/
theorem eval_canonicalCNF_iff {S : Finset V} {P : (V → Bool) → Prop}
    (hdep : DependsOnlyOn (S : Set V) P) (σ : V → Bool) :
    (canonicalCNF S P).eval σ = true ↔ P σ := by
  classical
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h
    by_contra hnotP
    let T : Finset V := S.filter fun v ↦ σ v = true
    have hTS : T ⊆ S := Finset.filter_subset _ _
    have hnotPT : ¬ P (fun v ↦ if v ∈ T then true else false) := by
      intro hPT
      refine hnotP ((hdep (fun v ↦ if v ∈ T then true else false) σ fun v hv ↦ ?_).mp hPT)
      have hvS : v ∈ S := Finset.mem_coe.mp hv
      cases hσ : σ v <;> simp [T, hvS, hσ]
    have hmem : blockingClause S T ∈ canonicalCNF S P := by
      simp only [canonicalCNF, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_powerset]
      exact ⟨T, ⟨hTS, hnotPT⟩, rfl⟩
    obtain ⟨v, hvS, hdiff⟩ := (eval_blockingClause_iff S T σ).mp (h _ hmem)
    cases hσ : σ v <;> simp [T, hvS, hσ] at hdiff
  · intro hP C hC
    simp only [canonicalCNF, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_powerset] at hC
    obtain ⟨T, ⟨_, hnotP⟩, rfl⟩ := hC
    rw [eval_blockingClause_iff]
    by_contra hall
    push Not at hall
    have hPT : P (fun v ↦ if v ∈ T then true else false) := by
      refine (hdep σ (fun v ↦ if v ∈ T then true else false) fun v hv ↦ ?_).mp hP
      have hvS : v ∈ S := Finset.mem_coe.mp hv
      have hiff := hall v hvS
      by_cases hvT : v ∈ T <;> cases hσ : σ v <;> simp_all
    exact hnotP hPT

variable [DecidableEq V]

/-- Canonical CNF weakest interpolant $I_w \equiv \neg \exists L_B.\, B$ over the shared
variables $V_s = \mathrm{Var}(A) \cap \mathrm{Var}(B)$. -/
noncomputable def weakestCNFInterpolant (A B : CNF V) : CNF V :=
  canonicalCNF (sharedVars A B) (weakestInterpolantSem A B)

/-- Semantic equivalence $I_w \equiv \neg \exists L_B.\, B$. -/
theorem eval_weakestCNFInterpolant_iff {A B : CNF V} (hunsat : ¬ (A ++ B).Satisfiable)
    (σ : V → Bool) :
    (weakestCNFInterpolant A B).eval σ = true ↔ weakestInterpolantSem A B σ := by
  have hdep : DependsOnlyOn (sharedVars A B : Set V) (weakestInterpolantSem A B) := by
    intro σ₁ σ₂ hEq
    exact (weakestInterpolantSem_spec hunsat).1.2.2 σ₁ σ₂ fun v hv ↦
      hEq v (Finset.mem_coe.mpr (mem_sharedVars_iff.mpr hv))
  exact eval_canonicalCNF_iff hdep σ

/-- `weakestCNFInterpolant A B` is a CNF interpolant of `(A, B)`. -/
theorem isCNFInterpolant_weakestCNFInterpolant {A B : CNF V} (hunsat : ¬ (A ++ B).Satisfiable) :
    IsCNFInterpolant A B (weakestCNFInterpolant A B) := by
  have hspec := (weakestInterpolantSem_spec hunsat).1
  refine ⟨fun σ hA ↦ (eval_weakestCNFInterpolant_iff hunsat σ).mpr (hspec.1 σ hA), ?_, ?_⟩
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    exact hspec.2.1 σ ((eval_weakestCNFInterpolant_iff hunsat σ).mp hσ.1) hσ.2
  · intro v hv
    exact mem_sharedVars_iff.mp (mem_vars_canonicalCNF_imp hv)

/-- Every CNF interpolant `I` of `(A, B)` entails `weakestCNFInterpolant A B`. -/
theorem weakestCNFInterpolant_weakest {A B I : CNF V} (hunsat : ¬ (A ++ B).Satisfiable)
    (hI : IsCNFInterpolant A B I) : CNFEntails I (weakestCNFInterpolant A B) := by
  intro σ hIσ
  exact (eval_weakestCNFInterpolant_iff hunsat σ).mpr
    ((weakestInterpolantSem_spec hunsat).2 _ hI.toSemInterpolant σ hIσ)

/-- **Proposition `prop:strongest-weakest-interpolant` (`main.tex:364-377`, CNF form)**:
the CNF formulas `dpStrongestInterpolant A B` ($\equiv \exists L_A.\, A$) and
`weakestCNFInterpolant A B` ($\equiv \neg \exists L_B.\, B$) are CNF interpolants of `(A, B)`
that bound every CNF interpolant `I` of `(A, B)` under semantic entailment. -/
theorem strongest_weakest_cnf_interpolants {A B : CNF V} (hunsat : ¬ (A ++ B).Satisfiable) :
    (IsCNFInterpolant A B (dpStrongestInterpolant A B) ∧
      (∀ σ, (dpStrongestInterpolant A B).eval σ = true ↔ strongestInterpolantSem A B σ) ∧
      ∀ I, IsCNFInterpolant A B I → CNFEntails (dpStrongestInterpolant A B) I) ∧
    (IsCNFInterpolant A B (weakestCNFInterpolant A B) ∧
      (∀ σ, (weakestCNFInterpolant A B).eval σ = true ↔ weakestInterpolantSem A B σ) ∧
      ∀ I, IsCNFInterpolant A B I → CNFEntails I (weakestCNFInterpolant A B)) :=
  ⟨⟨isCNFInterpolant_dpStrongestInterpolant hunsat,
      eval_dpStrongestInterpolant_iff A B,
      fun _ hI ↦ dpStrongestInterpolant_strongest hunsat hI⟩,
   ⟨isCNFInterpolant_weakestCNFInterpolant hunsat,
      eval_weakestCNFInterpolant_iff hunsat,
      fun _ hI ↦ weakestCNFInterpolant_weakest hunsat hI⟩⟩

end CanonicalCNF

/-! ### Non-degenerate witness -/

/-- Non-degenerate witness showing the hypotheses of `strongest_weakest_cnf_interpolants` are
jointly inhabited by individually satisfiable CNFs `A` and `B` with nonempty shared and local
variable sets. -/
theorem interpolation_nonvacuity :
    ∃ A B : CNF (Fin 3),
      ¬ (A ++ B).Satisfiable ∧
      A.Satisfiable ∧
      B.Satisfiable ∧
      (sharedVars A B).Nonempty ∧
      (localVars A B).Nonempty ∧
      (localVars B A).Nonempty := by
  let A : CNF (Fin 3) := [[(0, true), (1, true)], [(0, true), (1, false)]]
  let B : CNF (Fin 3) := [[(0, false), (2, true)], [(0, false), (2, false)]]
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨σ, hσ⟩
    simp only [A, B, CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
      Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true] at hσ
    cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> simp_all
  · exact ⟨fun _ ↦ true, by decide⟩
  · exact ⟨fun _ ↦ false, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩

end Papers.arxiv_2605_15506
