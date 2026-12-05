module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Shapiro, "GLP: A Grassroots,
   Multiagent, Concurrent, Logic Programming Language for AI", arXiv:2607.21189,
   https://arxiv.org/abs/2607.21189, DOI: https://doi.org/10.4204/EPTCS.450.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21189.MaGLPCounterexampleRun

import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Eager Composition Counterexample for Literal cGLP Simulation of maGLP (Formalization Note)

In Definition 2.11(3a) (`def:cglp-ts`), a literal cGLP `Reduce` step eagerly composes the global
readers substitution (`σ' = σ ∘ σ̂?`), whereas in maGLP (Definition 3.5, `definition:maGLP`) each
agent maintains its own local readers substitution `σ_p`, so a writer binding in agent `q` does not
rewrite pending reader assignments already stored in agent `p`'s local substitution `σ_p`.

Combining `ce_maglp_reaches_p2` (`MaGLPCounterexampleRun`) with the four-phase inductive invariant
`CEInv` proved in this module, we establish `maglp_eager_comp_blocks_literal_cglp_simulation`:
- There is a proper 9-step `MaGLPRun` of `ceProgram` reaching a configuration containing `p2`.
- No proper literal `CGLPRun` (using eager `σ' = σ ∘ σ̂?` and `first_clause`) from the combined
  initial goal `ceFlatInitGoal` can ever reach a resolvent containing `p2`.

This confirms why the lifted simulation of Proposition 3.8 (`maglp_computation_is_deduction`)
uses the asynchronous-union cGLP transition system `AsyncCGLPRun` (`σ' = σ ∪ σ̂?`).
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

section CounterexampleProof

/-- Predicate asserting that a term contains no writer variable occurrences. -/
private def NoWriters (t : CELang.Term (GLPVar CEVar)) : Prop :=
  ∀ x, GLPVar.writer x ∉ termVars t

private theorem noWriters_subst_of_noWriters {σ : GLPVar CEVar → CELang.Term (GLPVar CEVar)}
    (hσ : ∀ y, NoWriters (σ (.reader y))) {t : CELang.Term (GLPVar CEVar)} (ht : NoWriters t) :
    NoWriters (t.subst σ) := by
  induction t with
  | var v =>
    cases v with
    | reader y => exact hσ y
    | writer x => exact False.elim (ht x (by simp))
  | func fn ts ih =>
    intro x hx
    simp only [Term.subst, termVars_func, List.mem_flatMap] at hx
    rcases hx with ⟨i, _, hi⟩
    exact ih i (fun y hy => ht y (by
      simp only [termVars_func, List.mem_flatMap]
      exact ⟨i, List.mem_finRange i, hy⟩)) x hi

private theorem subst_writerSubst_eq_self_of_noWriters {t : CELang.Term (GLPVar CEVar)}
    (ht : NoWriters t) (σ : WriterSubst CELang CEVar) :
    t.subst σ.toFun = t :=
  subst_eq_self_of_not_mem (fun v hv => by
    cases v with
    | reader _ => rfl
    | writer x => exact False.elim (ht x hv))

private theorem noWriters_var_reader (x : CEVar) : NoWriters (Term.var (.reader x)) := by
  intro y hy; simp at hy

private theorem noWriters_ceA : NoWriters ceA := by
  intro y hy; rw [ce_vars_a] at hy; cases hy

private theorem noWriters_ceF {t} (ht : NoWriters t) : NoWriters (ceF t) := by
  intro y hy; rw [ce_vars_f] at hy; exact ht y hy

private theorem noWriters_ceH1 {t} (ht : NoWriters t) : NoWriters (ceH1 t) := by
  intro y hy; rw [ce_vars_h1] at hy; exact ht y hy

private theorem noWriters_ceH {t} (ht : NoWriters t) : NoWriters (ceH t) := by
  intro y hy; rw [ce_vars_h] at hy; exact ht y hy

/-- Structural predicate: every `f(t)` subterm has `t = a`. -/
private def AllFIsA : CELang.Term (GLPVar CEVar) → Prop
  | .var _ => True
  | .func fn ts =>
    match fn with
    | .app CEAppFn.f => ts 0 = ceA
    | _ => ∀ i, AllFIsA (ts i)

private theorem allFIsA_subst {σ : GLPVar CEVar → CELang.Term (GLPVar CEVar)}
    (hσ : ∀ v, AllFIsA (σ v)) (t : CELang.Term (GLPVar CEVar)) (ht : AllFIsA t) :
    AllFIsA (t.subst σ) := by
  induction t with
  | var v => exact hσ v
  | func fn ts ih =>
    cases fn with
    | app fn' =>
      cases fn' with
      | f =>
        simp only [AllFIsA] at ht
        simp only [Term.subst, AllFIsA, ht, ce_subst_a]
      | a | h1 | h =>
        intro i; exact ih i (ht i)
    | nil | cons | ch | msg | agentId _ =>
      intro i; exact ih i (ht i)

/-- Predicate forbidding an outermost `h(...)` constructor. -/
private def NoH : CELang.Term (GLPVar CEVar) → Prop
  | .func (.app CEAppFn.h) _ => False
  | _ => True

private theorem noH_subst_reader {x : CEVar} {u : CELang.Term (GLPVar CEVar)}
    (hnot : isWriterTerm u = false) (hu : NoH u) {t : CELang.Term (GLPVar CEVar)} (ht : NoH t) :
    NoH (t.subst (ReaderSubst.single x u hnot).toFun) := by
  cases t with
  | var v =>
    cases v with
    | writer _ => trivial
    | reader y =>
      by_cases hy : y = x
      · subst hy; simpa [Term.subst, ReaderSubst.toFun_single_reader_self] using hu
      · simp [Term.subst, ReaderSubst.toFun_single_reader_of_ne hy, NoH]
  | func fn ts =>
    cases fn with
    | app fn' =>
      cases fn' with
      | h => exact ht
      | a | f | h1 => trivial
    | nil | cons | ch | msg | agentId _ => trivial

/-- Four-phase inductive invariant satisfied by every proper literal `CGLPRun` of `ceProgram`
from `ceFlatInitGoal`. -/
private def CEInv (r : Resolvent CELang CEVar ℕ) : Prop :=
  -- Phase 0: initial state
  (r.goals = ceFlatInitGoal ∧ r.subst = ReaderSubst.empty) ∨
  -- Phase 1: `k1` reduced, `k2` not yet reduced
  (∃ w : CEVar, w ≠ ceXV ∧ w ≠ ceXU1 ∧ w ≠ ceXU ∧
    (∀ x, r.subst.map x = if x = w then some (ceF (Term.var (.reader ceXV)))
      else if x = ceXU1 then some (ceH1 (Term.var (.reader w))) else none) ∧
    ∃ s, (s = Term.var (.reader ceXU1) ∨ s = ceH1 (Term.var (.reader w)) ∨
          s = ceH1 (ceF (Term.var (.reader ceXV)))) ∧
      r.goals = [⟨1, ceG0 (Term.var (.reader ceXU))⟩,
                 ⟨2, ceK2 (Term.var (.writer ceXV)) s (Term.var (.writer ceXU))⟩]) ∨
  -- Phase 2: `k2` reduced with `ceCl2`, eager composition rewrote `w? := f(a)`
  ((∀ x t, r.subst.map x = some t → AllFIsA t ∧ NoWriters t) ∧
    ∀ g ∈ r.goals, (∃ t, g.atom = ceG0 t ∧ AllFIsA t ∧ NoWriters t) ∨
      (∃ t, g.atom = ceG t ∧ AllFIsA t ∧ NoWriters t) ∨ g.atom = ceP1) ∨
  -- Phase 3: `k2` reduced with `ceCl1`, producing `fail`, no `h(...)` ever created
  ((∀ x t, r.subst.map x = some t → NoH t ∧ NoWriters t) ∧
    ∀ g ∈ r.goals, (∃ t₁ t₂ t₃, g.atom = ceFail t₁ t₂ t₃) ∨
      (∃ t, g.atom = ceG0 t ∧ NoH t ∧ NoWriters t))

private theorem ce_atom_ne_of_rel {k : ℕ} {r₁ r₂ : CELang.Relations k}
    {as₁ as₂ : Fin k → CELang.Term (GLPVar CEVar)} (hne : r₁ ≠ r₂) :
    (⟨k, r₁, as₁⟩ : Atom CELang (GLPVar CEVar)) ≠ ⟨k, r₂, as₂⟩ := by
  intro h; cases h; exact hne rfl

private theorem ce_unifies_ne_rel {a h : Atom CELang (GLPVar CEVar)}
    {σ : WriterSubst CELang CEVar} (hu : a.subst σ.toFun = h.subst σ.toFun)
    {k : ℕ} {r₁ r₂ : CELang.Relations k} {as₁ as₂ : Fin k → CELang.Term (GLPVar CEVar)}
    (ha : a = ⟨k, r₁, as₁⟩) (hh : h = ⟨k, r₂, as₂⟩) (hne : r₁ ≠ r₂) : False := by
  subst ha; subst hh
  simp only [Atom.subst_mk, Atom.mk.injEq, heq_eq_eq, true_and] at hu
  exact hne hu.1

private theorem ceInv_no_p2 {r : Resolvent CELang CEVar ℕ} (h : CEInv r) :
    ∀ g ∈ r.goals, ∀ t, g.atom ≠ ceP2 t := by
  intro g hg t hEq
  rcases h with ⟨hgs, _⟩ | ⟨_, _, _, _, _, _, _, hgs⟩ | ⟨_, hgs⟩ | ⟨_, hgs⟩
  · rw [hgs, ceFlatInitGoal_eq_list] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · have := congrArg Atom.arity hEq; simp at this
    · exact ce_atom_ne_of_rel (by intro h; cases h) hEq
    · have := congrArg Atom.arity hEq; simp at this
  · rw [hgs] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ce_atom_ne_of_rel (by intro h; cases h) hEq
    · have := congrArg Atom.arity hEq; simp at this
  · rcases hgs g hg with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | h1
    · rw [h1] at hEq; exact ce_atom_ne_of_rel (by intro h; cases h) hEq
    · rw [h1] at hEq; exact ce_atom_ne_of_rel (by intro h; cases h) hEq
    · rw [h1] at hEq; have := congrArg Atom.arity hEq; simp at this
  · rcases hgs g hg with ⟨_, _, _, h1⟩ | ⟨_, h1, _⟩
    · rw [h1] at hEq; have := congrArg Atom.arity hEq; simp at this
    · rw [h1] at hEq; exact ce_atom_ne_of_rel (by intro h; cases h) hEq

private theorem mgu_lookup_none_of_not_mem {a h : Atom CELang (GLPVar CEVar)}
    {σ : WriterSubst CELang CEVar} (hmgu : IsWriterMGU a h σ) {x : CEVar}
    (ha : GLPVar.writer x ∉ a.vars) (hh : GLPVar.writer x ∉ h.vars) :
    σ.lookup x = none := by
  apply (σ.lookup_eq_none_iff x).mpr
  intro hdom
  rcases WriterSubst.mem_dom_of_isWriterMGU hmgu hdom with h1 | h2
  · exact ha h1
  · exact hh h2

private theorem mgu_lookup_eq_of_toFun {σ : WriterSubst CELang CEVar} {x : CEVar}
    {t : CELang.Term (GLPVar CEVar)} (hne : t ≠ Term.var (.writer x))
    (h : σ.toFun (.writer x) = t) : σ.lookup x = some t := by
  cases hl : σ.lookup x with
  | none =>
    rw [WriterSubst.toFun_writer_of_not_mem ((σ.lookup_eq_none_iff x).mp hl)] at h
    exact False.elim (hne h.symm)
  | some s =>
    rw [WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff x s).mp hl)] at h
    subst h; rfl

private theorem ce_cglp_inv {r : Resolvent CELang CEVar ℕ}
    (run : CGLPRun ceProgram ceFlatInitGoal r) (hprop : run.IsProper) :
    CEInv r := by
  induction run with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @snoc r r' prev step ih =>
    cases step with
    | comm d =>
      have hprev := ih ((CGLPRun.isProper_snoc_comm_iff prev d).mp hprop)
      rcases hprev with ⟨_, hsub⟩ | ⟨w, hwV, hwU1, hwU, hsub, s, hs, hgs⟩ |
        ⟨hsub, hgs⟩ | ⟨hsub, hgs⟩
      · have hm := d.mem_subst; rw [hsub] at hm; cases hm
      · right; left
        have hdom_d : (d.var = w ∧ d.term = ceF (Term.var (.reader ceXV))) ∨
            (d.var = ceXU1 ∧ d.term = ceH1 (Term.var (.reader w))) := by
          have hm := d.mem_subst; rw [hsub d.var] at hm
          by_cases hdw : d.var = w
          · simp only [hdw, ↓reduceIte, Option.some.injEq] at hm; exact Or.inl ⟨hdw, hm.symm⟩
          · by_cases hdu : d.var = ceXU1
            · simp only [hdu, hwU1.symm, ↓reduceIte, Option.some.injEq] at hm
              exact Or.inr ⟨hdu, hm.symm⟩
            · simp only [hdw, hdu, ↓reduceIte, reduceCtorEq] at hm
        refine ⟨w, hwV, hwU1, hwU, fun x => d.subst_eq ▸ hsub x, ?_⟩
        rcases hdom_d with ⟨hdv, hdt⟩ | ⟨hdv, hdt⟩
        · have hne_u : ceXU ≠ d.var := hdv ▸ hwU.symm
          rcases hs with rfl | rfl | rfl
          · exfalso
            have hmem := d.goal_mem; rw [hgs] at hmem
            have hne_u1 : ceXU1 ≠ d.var := hdv ▸ hwU1.symm
            have hg_in := List.mem_of_getElem? hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_in
            rcases hg_in with h1 | h1
            · have hm := d.mem_goal; rw [h1] at hm
              simp [ce_vars_g0] at hm
              exact hne_u hm.symm
            · have hm := d.mem_goal; rw [h1] at hm
              simp [ce_vars_k2] at hm
              exact hne_u1 hm.symm
          · refine ⟨ceH1 (ceF (Term.var (.reader ceXV))), Or.inr (Or.inr rfl), ?_⟩
            rw [d.goals_eq, hgs]
            simp only [substIdGoal_cons, substIdGoal_nil, ce_subst_g0, ce_subst_k2,
              ce_subst_h1, Term.subst, ReaderSubst.toFun_writer,
              ReaderSubst.toFun_single_reader_of_ne hne_u]
            rw [← hdv, ReaderSubst.toFun_single_reader_self, hdt]
          · exfalso
            have hmem := d.goal_mem; rw [hgs] at hmem
            have hne_v : ceXV ≠ d.var := hdv ▸ hwV.symm
            have hg_in := List.mem_of_getElem? hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_in
            rcases hg_in with h1 | h1
            · have hm := d.mem_goal; rw [h1] at hm
              simp [ce_vars_g0] at hm
              exact hne_u hm.symm
            · have hm := d.mem_goal; rw [h1] at hm
              simp [ce_vars_k2, ce_vars_h1, ce_vars_f] at hm
              exact hne_v hm.symm
        · have hne_u : ceXU ≠ d.var := hdv ▸ (by simp)
          have hne_w : w ≠ d.var := hdv ▸ hwU1
          have hne_v : ceXV ≠ d.var := hdv ▸ (by simp)
          rcases hs with rfl | rfl | rfl
          · refine ⟨ceH1 (Term.var (.reader w)), Or.inr (Or.inl rfl), ?_⟩
            rw [d.goals_eq, hgs]
            simp only [substIdGoal_cons, substIdGoal_nil, ce_subst_g0, ce_subst_k2,
              Term.subst, ReaderSubst.toFun_writer, ReaderSubst.toFun_single_reader_of_ne hne_u]
            rw [← hdv, ReaderSubst.toFun_single_reader_self, hdt]
          · exfalso
            have hmem := d.goal_mem; rw [hgs] at hmem
            have hg_in := List.mem_of_getElem? hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_in
            rcases hg_in with h1 | h1
            · have hm := d.mem_goal; rw [h1] at hm
              simp [ce_vars_g0] at hm
              exact hne_u hm.symm
            · have hm := d.mem_goal; rw [h1] at hm
              simp [ce_vars_k2, ce_vars_h1] at hm
              exact hne_w hm.symm
          · exfalso
            have hmem := d.goal_mem; rw [hgs] at hmem
            have hg_in := List.mem_of_getElem? hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_in
            rcases hg_in with h1 | h1
            · have hm := d.mem_goal; rw [h1] at hm
              simp [ce_vars_g0] at hm
              exact hne_u hm.symm
            · have hm := d.mem_goal; rw [h1] at hm
              simp [ce_vars_k2, ce_vars_h1, ce_vars_f] at hm
              exact hne_v hm.symm
      · right; right; left
        refine ⟨fun x t hm => hsub x t (d.subst_eq ▸ hm), ?_⟩
        have hdt := hsub d.var d.term d.mem_subst
        have hσ_all : ∀ v, AllFIsA ((ReaderSubst.single d.var d.term
            (r.subst.not_writer d.var d.term d.mem_subst)).toFun v) := by
          intro v; cases v with
          | writer _ => trivial
          | reader y =>
            by_cases hy : y = d.var
            · subst hy; rw [ReaderSubst.toFun_single_reader_self]; exact hdt.1
            · rw [ReaderSubst.toFun_single_reader_of_ne hy]; trivial
        have hσ_nw : ∀ y, NoWriters ((ReaderSubst.single d.var d.term
            (r.subst.not_writer d.var d.term d.mem_subst)).toFun (.reader y)) := by
          intro y
          by_cases hy : y = d.var
          · subst hy; rw [ReaderSubst.toFun_single_reader_self]; exact hdt.2
          · rw [ReaderSubst.toFun_single_reader_of_ne hy]; exact noWriters_var_reader y
        intro g hg
        rw [d.goals_eq, substIdGoal_eq_map, List.mem_map] at hg
        rcases hg with ⟨g0, hg0, rfl⟩
        rcases hgs g0 hg0 with ⟨t, ht, hall, hnw⟩ | ⟨t, ht, hall, hnw⟩ | hp1
        · exact Or.inl ⟨t.subst _, by rw [ht, ce_subst_g0], allFIsA_subst hσ_all t hall,
            noWriters_subst_of_noWriters hσ_nw hnw⟩
        · exact Or.inr (Or.inl ⟨t.subst _, by rw [ht, ce_subst_g], allFIsA_subst hσ_all t hall,
            noWriters_subst_of_noWriters hσ_nw hnw⟩)
        · exact Or.inr (Or.inr (by rw [hp1, ce_subst_p1]))
      · right; right; right
        refine ⟨fun x t hm => hsub x t (d.subst_eq ▸ hm), ?_⟩
        have hdt := hsub d.var d.term d.mem_subst
        have hσ_nw : ∀ y, NoWriters ((ReaderSubst.single d.var d.term
            (r.subst.not_writer d.var d.term d.mem_subst)).toFun (.reader y)) := by
          intro y
          by_cases hy : y = d.var
          · subst hy; rw [ReaderSubst.toFun_single_reader_self]; exact hdt.2
          · rw [ReaderSubst.toFun_single_reader_of_ne hy]; exact noWriters_var_reader y
        intro g hg
        rw [d.goals_eq, substIdGoal_eq_map, List.mem_map] at hg
        rcases hg with ⟨g0, hg0, rfl⟩
        rcases hgs g0 hg0 with ⟨t₁, t₂, t₃, hf⟩ | ⟨t, hg0t, hno, hnw⟩
        · exact Or.inl ⟨t₁.subst _, t₂.subst _, t₃.subst _, by rw [hf, ce_subst_fail]⟩
        · exact Or.inr ⟨t.subst _, by rw [hg0t, ce_subst_g0],
            noH_subst_reader _ hdt.1 hno, noWriters_subst_of_noWriters hσ_nw hnw⟩
    | reduce d =>
      have hprop' := (CGLPRun.isProper_snoc_reduce_iff prev d).mp hprop
      have hprev := ih hprop'.1
      have hused_apart : VarsApart (d.clause.relabel d.rename.apply).vars prev.usedVars :=
        hprop'.2.1
      have hcl_cases : (d.clauseIdx = 0 ∧ d.clause = ceCl0) ∨
          (d.clauseIdx = 1 ∧ d.clause = ceCl1) ∨ (d.clauseIdx = 2 ∧ d.clause = ceCl2) ∨
          (d.clauseIdx = 3 ∧ d.clause = ceCl3) ∨ (d.clauseIdx = 4 ∧ d.clause = ceCl4) ∨
          (d.clauseIdx = 5 ∧ d.clause = ceCl5) := by
        have hlt := (List.getElem?_eq_some_iff.mp d.clause_mem).1
        simp only [ceProgram_clauses, List.length_cons, List.length_nil] at hlt
        have hcm := d.clause_mem
        interval_cases hci : d.clauseIdx <;> simp [ceProgram_clauses] at hcm <;> simp [hcm]
      rcases hprev with ⟨hgs, hsub⟩ | ⟨w, hwV, hwU1, hwU, hsub, s, hs, hgs⟩ |
        ⟨hsub, hgs⟩ | ⟨hsub, hgs⟩
      · -- From Phase 0: ONLY `goalIdx = 0` (`k1`) with `clauseIdx = 0` (`ceCl0`) can reduce!
        have hg_lt := (List.getElem?_eq_some_iff.mp d.goal_mem).1
        rw [hgs, ceFlatInitGoal_eq_list] at hg_lt
        simp only [List.length_cons, List.length_nil] at hg_lt
        have hgm := d.goal_mem; rw [hgs, ceFlatInitGoal_eq_list] at hgm
        interval_cases hgi : d.goalIdx
        · -- `k1(f(ceXV?), ceXU1)`
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hgm
          have hga : d.goal.atom =
              ceK1 (ceF (Term.var (.reader ceXV))) (Term.var (.writer ceXU1)) :=
            congrArg IdAtom.atom hgm.symm
          rcases hcl_cases with ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩
          · -- `ceCl0`: transitions to Phase 1 with `w = d.rename.onBase ceV0`.
            right; left
            let w := d.rename.onBase ceV0
            have hw_fresh : ∀ v ∈ ceFlatInitGoal.flatMap (fun g => g.atom.vars), w ≠ v.base := by
              intro v hv hEq
              have hmem_used : v ∈ prev.usedVars := by
                have hinit_sub : ∀ {r₀ : Resolvent CELang CEVar ℕ}
                    (rn : CGLPRun ceProgram ceFlatInitGoal r₀),
                    ∀ u ∈ idGoalVars ceFlatInitGoal, u ∈ rn.usedVars := by
                  intro r₀ rn; induction rn with
                  | nil => exact fun _ hu => hu
                  | snoc _ st ih =>
                    cases st with
                    | reduce _ => exact fun u hu => List.mem_append_left _ (ih u hu)
                    | comm _ => exact ih
                exact hinit_sub prev v
                  (by simpa [idGoalVars_eq_goalVars, idGoalToGoal_eq_map, goalVars_eq_flatMap,
                    List.flatMap_map] using hv)
              have hw_cl : GLPVar.writer w ∈ (d.clause.relabel d.rename.apply).vars := by
                rw [hcl, Clause.vars_relabel]
                exact List.mem_map.mpr ⟨.writer ceV0,
                  by simp [ce_vars_k1],
                  d.rename.apply_writer ceV0⟩
              exact (varsApart_iff _ _).mp hused_apart _ hw_cl v hmem_used hEq
            have hwV : w ≠ ceXV := hw_fresh (.reader ceXV)
              (by simp [ceFlatInitGoal_eq_list, ce_vars_k1, ce_vars_f])
            have hwU1 : w ≠ ceXU1 := hw_fresh (.writer ceXU1)
              (by simp [ceFlatInitGoal_eq_list, ce_vars_k1, ce_vars_f])
            have hwU : w ≠ ceXU := hw_fresh (.reader ceXU)
              (by simp [ceFlatInitGoal_eq_list, ce_vars_g0])
            have hu := d.is_mgu.unifies
            rw [hga, hcl] at hu
            simp only [Clause.relabel_head, ce_relabel_k1, ce_relabel_h1, Term.relabel,
              d.rename.apply_writer, d.rename.apply_reader] at hu
            have ha0 := ce_atom_arg_eq hu rfl rfl (0 : Fin 2)
            have ha1 := ce_atom_arg_eq hu rfl rfl (1 : Fin 2)
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
              ce_subst_f, ce_subst_h1, Term.subst, WriterSubst.toFun_reader] at ha0 ha1
            have hlk_w : d.mgu.lookup w = some (ceF (Term.var (.reader ceXV))) :=
              mgu_lookup_eq_of_toFun (by intro h; cases h) ha0.symm
            have hlk_u1 : d.mgu.lookup ceXU1 = some (ceH1 (Term.var (.reader w))) :=
              mgu_lookup_eq_of_toFun (by intro h; cases h) ha1
            have hlk_other : ∀ x, x ≠ w → x ≠ ceXU1 → d.mgu.lookup x = none := by
              intro x hxw hxu1
              apply mgu_lookup_none_of_not_mem d.is_mgu
              · rw [hga]; simp [ce_vars_k1, ce_vars_f, hxu1]
              · rw [hcl]; simp [ce_relabel_k1, ce_relabel_h1, Term.relabel,
                  ce_vars_k1, ce_vars_h1, d.rename.apply_writer,
                  d.rename.apply_reader, w, hxw]
            refine ⟨w, hwV, hwU1, hwU, ?_, Term.var (.reader ceXU1), Or.inl rfl, ?_⟩
            · intro x
              rw [d.subst_eq, hsub, ReaderSubst.comp_map_of_none rfl, ReaderSubst.ofWriterSubst_map]
              by_cases hxw : x = w
              · subst hxw; simp [hlk_w]
              · by_cases hxu1 : x = ceXU1
                · subst hxu1; simp [hxw, hlk_u1]
                · simp [hxw, hxu1, hlk_other x hxw hxu1]
            · rw [d.goals_eq, hgs, ceFlatInitGoal_eq_list, hgi, hcl]
              have hto_v : d.mgu.toFun (.writer ceXV) = Term.var (.writer ceXV) :=
                WriterSubst.toFun_writer_of_not_mem ((d.mgu.lookup_eq_none_iff ceXV).mp
                  (hlk_other ceXV hwV.symm (by simp)))
              have hto_u : d.mgu.toFun (.writer ceXU) = Term.var (.writer ceXU) :=
                WriterSubst.toFun_writer_of_not_mem ((d.mgu.lookup_eq_none_iff ceXU).mp
                  (hlk_other ceXU hwU.symm (by simp)))
              simp [ce_subst_g0, ce_subst_k2, Term.subst, hto_v, hto_u]
          all_goals
            · exfalso
              have hu := d.is_mgu.unifies; rw [hga, hcl] at hu
              have har := congrArg Atom.arity hu
              simp at har
        · -- `g0(ceXU?)` cannot reduce!
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hgm
          have hga : d.goal.atom = ceG0 (Term.var (.reader ceXU)) := congrArg IdAtom.atom hgm.symm
          exfalso
          rcases hcl_cases with ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [hga, hcl] at this; simp at this
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [hga, hcl] at this; simp at this
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [hga, hcl] at this; simp at this
          · have hu := d.is_mgu.unifies; rw [hga, hcl] at hu
            simp only [Clause.relabel_head, ce_relabel_g0, ce_relabel_h, Term.relabel] at hu
            have ha0 := ce_atom_arg_eq hu rfl rfl (0 : Fin 1)
            simp only [Matrix.cons_val_zero, ce_subst_h, Term.subst,
              WriterSubst.toFun_reader] at ha0
            cases ha0
          · exact ce_unifies_ne_rel d.is_mgu.unifies hga
              (by rw [hcl, Clause.relabel_head, ce_relabel_g]; rfl) (by intro h; cases h)
          · exact ce_unifies_ne_rel d.is_mgu.unifies hga
              (by rw [hcl, Clause.relabel_head, ce_relabel_g]; rfl) (by intro h; cases h)
        · -- `k2(ceXV, ceXU1?, ceXU)` cannot reduce!
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hgm
          have hga : d.goal.atom =
              ceK2 (Term.var (.writer ceXV)) (Term.var (.reader ceXU1))
                (Term.var (.writer ceXU)) := congrArg IdAtom.atom hgm.symm
          exfalso
          rcases hcl_cases with ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [hga, hcl] at this; simp at this
          · have hu := d.is_mgu.unifies; rw [hga, hcl] at hu
            simp only [Clause.relabel_head, ce_relabel_k2, ce_relabel_h1, ce_relabel_f,
              Term.relabel] at hu
            have ha1 := ce_atom_arg_eq hu rfl rfl (1 : Fin 3)
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ce_subst_h1, Term.subst,
              WriterSubst.toFun_reader] at ha1
            cases ha1
          · have hu := d.is_mgu.unifies; rw [hga, hcl] at hu
            simp only [Clause.relabel_head, ce_relabel_k2, ce_relabel_h1, Term.relabel] at hu
            have ha1 := ce_atom_arg_eq hu rfl rfl (1 : Fin 3)
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ce_subst_h1, Term.subst,
              WriterSubst.toFun_reader] at ha1
            cases ha1
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [hga, hcl] at this; simp at this
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [hga, hcl] at this; simp at this
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [hga, hcl] at this; simp at this
      · -- From Phase 1: ONLY `goalIdx = 1` (`k2`) can reduce (`ceCl1` → Ph. 3, `ceCl2` → Ph. 2)!
        have hg_lt := (List.getElem?_eq_some_iff.mp d.goal_mem).1
        rw [hgs] at hg_lt
        simp only [List.length_cons, List.length_nil] at hg_lt
        have hgm := d.goal_mem; rw [hgs] at hgm
        interval_cases hgi : d.goalIdx
        · -- `g0(ceXU?)` cannot reduce!
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hgm
          have hga : d.goal.atom = ceG0 (Term.var (.reader ceXU)) := congrArg IdAtom.atom hgm.symm
          exfalso
          rcases hcl_cases with ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [hga, hcl] at this; simp at this
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [hga, hcl] at this; simp at this
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [hga, hcl] at this; simp at this
          · have hu := d.is_mgu.unifies; rw [hga, hcl] at hu
            simp only [Clause.relabel_head, ce_relabel_g0, ce_relabel_h, Term.relabel] at hu
            have ha0 := ce_atom_arg_eq hu rfl rfl (0 : Fin 1)
            simp only [Matrix.cons_val_zero, ce_subst_h, Term.subst,
              WriterSubst.toFun_reader] at ha0
            cases ha0
          · exact ce_unifies_ne_rel d.is_mgu.unifies hga
              (by rw [hcl, Clause.relabel_head, ce_relabel_g]; rfl) (by intro h; cases h)
          · exact ce_unifies_ne_rel d.is_mgu.unifies hga
              (by rw [hcl, Clause.relabel_head, ce_relabel_g]; rfl) (by intro h; cases h)
        · -- `k2(ceXV, s, ceXU)`!
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hgm
          have hga : d.goal.atom =
              ceK2 (Term.var (.writer ceXV)) s (Term.var (.writer ceXU)) :=
            congrArg IdAtom.atom hgm.symm
          rcases hcl_cases with ⟨_, hcl⟩ | ⟨hci, hcl⟩ | ⟨hci, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩
          · exfalso; have := congrArg Atom.arity d.is_mgu.unifies; rw [hga, hcl] at this
            simp at this
          · -- `ceCl1`: transitions to Phase 3 (`NoH ∧ NoWriters`)!
            right; right; right
            rcases hs with rfl | rfl | rfl
            · exfalso
              have hu := d.is_mgu.unifies; rw [hga, hcl] at hu
              simp only [Clause.relabel_head, ce_relabel_k2, ce_relabel_h1, ce_relabel_f,
                Term.relabel] at hu
              have ha1 := ce_atom_arg_eq hu rfl rfl (1 : Fin 3)
              simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ce_subst_h1, Term.subst,
                WriterSubst.toFun_reader] at ha1
              cases ha1
            · exfalso
              have hu := d.is_mgu.unifies; rw [hga, hcl] at hu
              simp only [Clause.relabel_head, ce_relabel_k2, ce_relabel_h1, ce_relabel_f,
                Term.relabel] at hu
              have ha1 := ce_atom_arg_eq hu rfl rfl (1 : Fin 3)
              simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ce_subst_h1, ce_subst_f,
                Term.subst, WriterSubst.toFun_reader] at ha1
              have hbad := ce_func1_arg_eq ha1
              cases hbad
            · have hu := d.is_mgu.unifies; rw [hga, hcl] at hu
              simp only [Clause.relabel_head, ce_relabel_k2, ce_relabel_h1, ce_relabel_f,
                Term.relabel, d.rename.apply_writer, d.rename.apply_reader] at hu
              have ha0 := ce_atom_arg_eq hu rfl rfl (0 : Fin 3)
              have ha1 := ce_atom_arg_eq hu rfl rfl (1 : Fin 3)
              have ha2 := ce_atom_arg_eq hu rfl rfl (2 : Fin 3)
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons, ce_subst_h1, ce_subst_f, Term.subst,
                WriterSubst.toFun_reader] at ha0 ha1 ha2
              have h1 := ce_func1_arg_eq (ce_func1_arg_eq ha1)
              have hlk_v : d.mgu.lookup ceXV = some (Term.var (.reader (d.rename.onBase ceV0))) :=
                mgu_lookup_eq_of_toFun (by simp) ha0
              have hlk_v1 : d.mgu.lookup (d.rename.onBase ceV1) =
                  some (Term.var (.reader ceXV)) :=
                mgu_lookup_eq_of_toFun (by simp) h1.symm
              have hlk_u : d.mgu.lookup ceXU = some (Term.var (.reader (d.rename.onBase ceV2))) :=
                mgu_lookup_eq_of_toFun (by simp) ha2
              have hlk_other : ∀ x, x ≠ ceXV → x ≠ d.rename.onBase ceV1 → x ≠ ceXU →
                  d.mgu.lookup x = none := by
                intro x h1' h2' h3'
                apply mgu_lookup_none_of_not_mem d.is_mgu
                · rw [hga]; simp [ce_vars_k2, ce_vars_h1, ce_vars_f, h1', h3']
                · rw [hcl]; simp [ce_relabel_k2, ce_relabel_h1, ce_relabel_f,
                    Term.relabel, ce_vars_k2, ce_vars_h1, ce_vars_f,
                    d.rename.apply_writer, d.rename.apply_reader, h2']
              have hof_nw : ∀ y,
                  NoWriters ((ReaderSubst.ofWriterSubst d.mgu).toFun (.reader y)) := by
                intro y
                by_cases hyv : y = ceXV
                · subst hyv
                  rw [ReaderSubst.toFun_reader_of_some
                    (by rw [ReaderSubst.ofWriterSubst_map]; exact hlk_v)]
                  exact noWriters_var_reader _
                · by_cases hyv1 : y = d.rename.onBase ceV1
                  · subst hyv1
                    rw [ReaderSubst.toFun_reader_of_some
                      (by rw [ReaderSubst.ofWriterSubst_map]; exact hlk_v1)]
                    exact noWriters_var_reader _
                  · by_cases hyu : y = ceXU
                    · subst hyu
                      rw [ReaderSubst.toFun_reader_of_some
                        (by rw [ReaderSubst.ofWriterSubst_map]; exact hlk_u)]
                      exact noWriters_var_reader _
                    · rw [ReaderSubst.toFun_reader_of_none
                        (by rw [ReaderSubst.ofWriterSubst_map]; exact hlk_other y hyv hyv1 hyu)]
                      exact noWriters_var_reader y
              refine ⟨?_, ?_⟩
              · intro x t hm
                rw [d.subst_eq] at hm
                cases hold : r.subst.map x with
                | some t₀ =>
                  rw [ReaderSubst.comp_map_of_some hold, Option.some.injEq] at hm
                  subst hm
                  rw [hsub x] at hold
                  by_cases hxw : x = w
                  · simp only [hxw, ↓reduceIte, Option.some.injEq] at hold
                    subst hold
                    exact ⟨by rw [ce_subst_f]; trivial,
                      noWriters_subst_of_noWriters hof_nw (noWriters_ceF (noWriters_var_reader _))⟩
                  · by_cases hxu1 : x = ceXU1
                    · simp only [hxu1, hwU1.symm, ↓reduceIte, Option.some.injEq] at hold
                      subst hold
                      exact ⟨by rw [ce_subst_h1]; trivial,
                        noWriters_subst_of_noWriters hof_nw
                          (noWriters_ceH1 (noWriters_var_reader _))⟩
                    · simp only [hxw, hxu1, ↓reduceIte, reduceCtorEq] at hold
                | none =>
                  rw [ReaderSubst.comp_map_of_none hold, ReaderSubst.ofWriterSubst_map] at hm
                  by_cases hxv : x = ceXV
                  · subst hxv; rw [hlk_v, Option.some.injEq] at hm; subst hm
                    exact ⟨trivial, noWriters_var_reader _⟩
                  · by_cases hxv1 : x = d.rename.onBase ceV1
                    · subst hxv1; rw [hlk_v1, Option.some.injEq] at hm; subst hm
                      exact ⟨trivial, noWriters_var_reader _⟩
                    · by_cases hxu : x = ceXU
                      · subst hxu; rw [hlk_u, Option.some.injEq] at hm; subst hm
                        exact ⟨trivial, noWriters_var_reader _⟩
                      · rw [hlk_other x hxv hxv1 hxu] at hm; cases hm
              · intro g hg
                rw [d.goals_eq, hgs, hgi, hcl] at hg
                have hlen := d.bodyIds_len
                rw [hcl] at hlen
                simp only [Clause.relabel_body, relabelGoal_cons, relabelGoal_nil,
                  List.length_cons, List.length_nil] at hlen
                cases hbi : d.bodyIds with
                | nil => rw [hbi] at hlen; cases hlen
                | cons bid rest =>
                  rw [hbi] at hlen
                  cases rest with
                  | cons _ _ => simp at hlen
                  | nil =>
                    rw [hbi] at hg
                    simp only [listRemoveAt_succ, listRemoveAt_zero, Clause.relabel_body,
                      relabelGoal_cons, relabelGoal_nil, List.zipWith_cons_cons,
                      List.zipWith_nil_left, List.cons_append, List.nil_append,
                      substIdGoal_cons, substIdGoal_nil, List.mem_cons, List.not_mem_nil,
                      or_false] at hg
                    rcases hg with rfl | rfl
                    · exact Or.inr ⟨Term.var (.reader ceXU),
                        by simp [ce_subst_g0, Term.subst], trivial, noWriters_var_reader ceXU⟩
                    · exact Or.inl ⟨_, _, _, by rw [ce_relabel_fail, ce_subst_fail]⟩
          · -- `ceCl2`: eager composition rewrites `w? := f(a)` → transitions to Phase 2!
            right; right; left
            rcases hs with rfl | rfl | rfl
            · exfalso
              have hu := d.is_mgu.unifies; rw [hga, hcl] at hu
              simp only [Clause.relabel_head, ce_relabel_k2, ce_relabel_h1, Term.relabel] at hu
              have ha1 := ce_atom_arg_eq hu rfl rfl (1 : Fin 3)
              simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ce_subst_h1, Term.subst,
                WriterSubst.toFun_reader] at ha1
              cases ha1
            · -- The ONLY valid `ceCl2` case: `s = h1(w?)`!
              have hu := d.is_mgu.unifies; rw [hga, hcl] at hu
              simp only [Clause.relabel_head, ce_relabel_k2, ce_relabel_a, ce_relabel_h1,
                ce_relabel_h, Term.relabel, d.rename.apply_writer, d.rename.apply_reader] at hu
              have ha0 := ce_atom_arg_eq hu rfl rfl (0 : Fin 3)
              have ha1 := ce_atom_arg_eq hu rfl rfl (1 : Fin 3)
              have ha2 := ce_atom_arg_eq hu rfl rfl (2 : Fin 3)
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons, ce_subst_a, ce_subst_h1, ce_subst_h,
                Term.subst, WriterSubst.toFun_reader] at ha0 ha1 ha2
              have h1 := ce_func1_arg_eq ha1
              have hlk_v : d.mgu.lookup ceXV = some ceA :=
                mgu_lookup_eq_of_toFun (by intro h; cases h) ha0
              have hlk_v0 : d.mgu.lookup (d.rename.onBase ceV0) = some (Term.var (.reader w)) :=
                mgu_lookup_eq_of_toFun (by simp) h1.symm
              have hlk_u : d.mgu.lookup ceXU =
                  some (ceH (Term.var (.reader (d.rename.onBase ceV0)))) :=
                mgu_lookup_eq_of_toFun (by intro h; cases h) ha2
              have hlk_other : ∀ x, x ≠ ceXV → x ≠ d.rename.onBase ceV0 → x ≠ ceXU →
                  d.mgu.lookup x = none := by
                intro x h1' h2' h3'
                apply mgu_lookup_none_of_not_mem d.is_mgu
                · rw [hga]; simp [ce_vars_k2, ce_vars_h1, h1', h3']
                · rw [hcl]; simp [ce_relabel_k2, ce_relabel_a, ce_relabel_h1,
                    ce_relabel_h, Term.relabel, ce_vars_k2, ce_vars_a, ce_vars_h1, ce_vars_h,
                    d.rename.apply_writer, d.rename.apply_reader, h2']
              refine ⟨?_, ?_⟩
              · intro x t hm
                rw [d.subst_eq] at hm
                cases hold : r.subst.map x with
                | some t₀ =>
                  rw [ReaderSubst.comp_map_of_some hold, Option.some.injEq] at hm
                  subst hm
                  rw [hsub x] at hold
                  by_cases hxw : x = w
                  · simp only [hxw, ↓reduceIte, Option.some.injEq] at hold
                    subst hold
                    -- **EAGER COMPOSITION REWRITES `f(ceXV?)` TO `f(ceA)`!**
                    have hmap_v : (ReaderSubst.ofWriterSubst d.mgu).map ceXV = some ceA := by
                      rw [ReaderSubst.ofWriterSubst_map]; exact hlk_v
                    rw [ce_subst_f, Term.subst, ReaderSubst.toFun_reader_of_some hmap_v]
                    exact ⟨rfl, noWriters_ceF noWriters_ceA⟩
                  · by_cases hxu1 : x = ceXU1
                    · simp only [hxu1, hwU1.symm, ↓reduceIte, Option.some.injEq] at hold
                      subst hold
                      have hw_not_v0 : w ≠ d.rename.onBase ceV0 := by
                        intro hEq
                        have hmem_cl : GLPVar.writer (d.rename.onBase ceV0) ∈
                            (d.clause.relabel d.rename.apply).vars := by
                          rw [hcl, Clause.vars_relabel]
                          exact List.mem_map.mpr
                            ⟨.writer ceV0,
                              by simp [ce_vars_k2, ce_vars_h1],
                              d.rename.apply_writer ceV0⟩
                        have hmem_g : GLPVar.reader w ∈ d.goal.atom.vars := by
                          rw [hga]; simp [ce_vars_k2, ce_vars_h1]
                        exact (varsApart_iff _ _).mp d.apart_goal _ hmem_cl _ hmem_g hEq.symm
                      have hmap_w : (ReaderSubst.ofWriterSubst d.mgu).map w = none := by
                        rw [ReaderSubst.ofWriterSubst_map]; exact hlk_other w hwV hw_not_v0 hwU
                      rw [ce_subst_h1, Term.subst, ReaderSubst.toFun_reader_of_none hmap_w]
                      exact ⟨fun i => by fin_cases i; trivial,
                        noWriters_ceH1 (noWriters_var_reader w)⟩
                    · simp only [hxw, hxu1, ↓reduceIte, reduceCtorEq] at hold
                | none =>
                  rw [ReaderSubst.comp_map_of_none hold, ReaderSubst.ofWriterSubst_map] at hm
                  by_cases hxv : x = ceXV
                  · subst hxv; rw [hlk_v, Option.some.injEq] at hm; subst hm
                    exact ⟨fun i => Fin.elim0 i, noWriters_ceA⟩
                  · by_cases hxv0 : x = d.rename.onBase ceV0
                    · subst hxv0; rw [hlk_v0, Option.some.injEq] at hm; subst hm
                      exact ⟨trivial, noWriters_var_reader w⟩
                    · by_cases hxu : x = ceXU
                      · subst hxu; rw [hlk_u, Option.some.injEq] at hm; subst hm
                        exact ⟨fun i => by fin_cases i; trivial,
                          noWriters_ceH (noWriters_var_reader _)⟩
                      · rw [hlk_other x hxv hxv0 hxu] at hm; cases hm
              · intro g hg
                rw [d.goals_eq, hgs, hgi, hcl] at hg
                simp only [listRemoveAt_succ, listRemoveAt_zero, Clause.relabel_body,
                  relabelGoal_nil, List.zipWith_nil_right, List.append_nil, substIdGoal_cons,
                  substIdGoal_nil, List.mem_singleton] at hg
                subst hg
                exact Or.inl ⟨Term.var (.reader ceXU), by simp [ce_subst_g0, Term.subst],
                  trivial, noWriters_var_reader ceXU⟩
            · -- `s = h1(f(ceXV?))`: blocked by `first_clause` using `ceCl1`!
              exfalso
              exact d.first_clause 1 (by omega) ceCl1 rfl
                (by rw [hga]; exact ce_canReduceWith_k2_cl1)
          all_goals
            · exfalso; have := congrArg Atom.arity d.is_mgu.unifies; rw [hga, hcl] at this
              simp at this
      · -- From Phase 2: `AllFIsA ∧ NoWriters` is preserved and `ceCl5` is blocked by `ceCl4`!
        right; right; left
        have hg_in := hgs d.goal (List.mem_of_getElem? d.goal_mem)
        rcases hg_in with ⟨t, ht, hall, hnw⟩ | ⟨t, ht, hall, hnw⟩ | hp1
        · -- `g0(t)`: ONLY `ceCl3` can reduce!
          rcases hcl_cases with ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩
          · exfalso; have := congrArg Atom.arity d.is_mgu.unifies; rw [ht, hcl] at this
            simp at this
          · exfalso; have := congrArg Atom.arity d.is_mgu.unifies; rw [ht, hcl] at this
            simp at this
          · exfalso; have := congrArg Atom.arity d.is_mgu.unifies; rw [ht, hcl] at this
            simp at this
          · -- `ceCl3`: `g0(h(Y)) :- g(Y?)`. Since `NoWriters t`, `t = ceH u` and `d.mgu = [Y ↦ u]`.
            have hu := d.is_mgu.unifies; rw [ht, hcl] at hu
            simp only [Clause.relabel_head, ce_relabel_g0, ce_relabel_h, Term.relabel,
              d.rename.apply_writer] at hu
            have ha0 := ce_atom_arg_eq hu rfl rfl (0 : Fin 1)
            simp only [Matrix.cons_val_zero, ce_subst_h, Term.subst,
              subst_writerSubst_eq_self_of_noWriters hnw d.mgu] at ha0
            let u := d.mgu.toFun (.writer (d.rename.onBase ceV0))
            have hall_u : AllFIsA u := by rw [ha0] at hall; exact hall 0
            have hnw_u : NoWriters u := by
              intro y hy
              exact hnw y (by rw [ha0, ce_vars_h]; exact hy)
            have hlk_v0 : d.mgu.lookup (d.rename.onBase ceV0) = some u :=
              mgu_lookup_eq_of_toFun
                (fun hEq => hnw_u (d.rename.onBase ceV0) (by rw [hEq]; simp)) rfl
            have hlk_other : ∀ x, x ≠ d.rename.onBase ceV0 → d.mgu.lookup x = none := by
              intro x hxv0
              apply mgu_lookup_none_of_not_mem d.is_mgu
              · rw [ht, ce_vars_g0]; exact hnw x
              · rw [hcl]; simp [ce_relabel_g0, ce_relabel_h, Term.relabel,
                  ce_vars_g0, ce_vars_h, d.rename.apply_writer, hxv0]
            have hmgu_inv : ∀ x s, d.mgu.lookup x = some s → AllFIsA s ∧ NoWriters s := by
              intro x s hls
              by_cases hxv0 : x = d.rename.onBase ceV0
              · subst hxv0; rw [hlk_v0, Option.some.injEq] at hls; subst hls; exact ⟨hall_u, hnw_u⟩
              · rw [hlk_other x hxv0] at hls; cases hls
            have hof_all : ∀ v, AllFIsA ((ReaderSubst.ofWriterSubst d.mgu).toFun v) := by
              intro v; cases v with
              | writer _ => trivial
              | reader y =>
                cases hl : d.mgu.lookup y with
                | none =>
                  rw [ReaderSubst.toFun_reader_of_none
                    (by rw [ReaderSubst.ofWriterSubst_map]; exact hl)]
                  trivial
                | some s =>
                  rw [ReaderSubst.toFun_reader_of_some
                    (by rw [ReaderSubst.ofWriterSubst_map]; exact hl)]
                  exact (hmgu_inv y s hl).1
            have hof_nw : ∀ y, NoWriters ((ReaderSubst.ofWriterSubst d.mgu).toFun (.reader y)) := by
              intro y
              cases hl : d.mgu.lookup y with
              | none =>
                rw [ReaderSubst.toFun_reader_of_none
                  (by rw [ReaderSubst.ofWriterSubst_map]; exact hl)]
                exact noWriters_var_reader y
              | some s =>
                rw [ReaderSubst.toFun_reader_of_some
                  (by rw [ReaderSubst.ofWriterSubst_map]; exact hl)]
                exact (hmgu_inv y s hl).2
            refine ⟨?_, ?_⟩
            · intro x t' hm
              rw [d.subst_eq] at hm
              cases hold : r.subst.map x with
              | some t₀ =>
                rw [ReaderSubst.comp_map_of_some hold, Option.some.injEq] at hm
                subst hm
                exact ⟨allFIsA_subst hof_all t₀ (hsub x t₀ hold).1,
                  noWriters_subst_of_noWriters hof_nw (hsub x t₀ hold).2⟩
              | none =>
                rw [ReaderSubst.comp_map_of_none hold, ReaderSubst.ofWriterSubst_map] at hm
                exact hmgu_inv x t' hm
            · intro g hg
              rw [d.goals_eq, substIdGoal_eq_map, List.mem_map] at hg
              rcases hg with ⟨g₀, hg₀, rfl⟩
              rw [List.mem_append] at hg₀
              rcases hg₀ with hrem | hbody
              · have hmem_r : g₀ ∈ r.goals :=
                  (listRemoveAt_perm d.goal_mem).subset (List.mem_cons_of_mem _ hrem)
                rcases hgs g₀ hmem_r with ⟨s', hs', hsall, hsnw⟩ | ⟨s', hs', hsall, hsnw⟩ | hp1'
                · exact Or.inl ⟨s', by
                    rw [hs', ce_subst_g0, subst_writerSubst_eq_self_of_noWriters hsnw], hsall, hsnw⟩
                · exact Or.inr (Or.inl ⟨s', by
                    rw [hs', ce_subst_g, subst_writerSubst_eq_self_of_noWriters hsnw], hsall, hsnw⟩)
                · exact Or.inr (Or.inr (by rw [hp1', ce_subst_p1]))
              · have hlen := d.bodyIds_len; rw [hcl] at hlen
                simp only [Clause.relabel_body, relabelGoal_cons, relabelGoal_nil,
                  List.length_cons, List.length_nil] at hlen
                cases hbi : d.bodyIds with
                | nil => rw [hbi] at hlen; cases hlen
                | cons bid rest =>
                  rw [hbi] at hlen
                  cases rest with
                  | cons _ _ => simp at hlen
                  | nil =>
                    rw [hbi, hcl] at hbody
                    simp only [Clause.relabel_body, relabelGoal_cons, relabelGoal_nil,
                      List.zipWith_cons_cons, List.zipWith_nil_left, List.mem_singleton] at hbody
                    subst hbody
                    exact Or.inr (Or.inl ⟨Term.var (.reader (d.rename.onBase ceV0)),
                      by simp [ce_relabel_g, Term.relabel, d.rename.apply_reader, ce_subst_g,
                        Term.subst], trivial, noWriters_var_reader _⟩)
          · exfalso; exact ce_unifies_ne_rel d.is_mgu.unifies ht
              (by rw [hcl, Clause.relabel_head, ce_relabel_g]; rfl) (by intro h; cases h)
          · exfalso; exact ce_unifies_ne_rel d.is_mgu.unifies ht
              (by rw [hcl, Clause.relabel_head, ce_relabel_g]; rfl) (by intro h; cases h)
        · -- `g(t)`: ONLY `ceCl4` can reduce (`ceCl5` is permanently blocked by `ceCl4`!)
          rcases hcl_cases with ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩
          · exfalso; have := congrArg Atom.arity d.is_mgu.unifies; rw [ht, hcl] at this
            simp at this
          · exfalso; have := congrArg Atom.arity d.is_mgu.unifies; rw [ht, hcl] at this
            simp at this
          · exfalso; have := congrArg Atom.arity d.is_mgu.unifies; rw [ht, hcl] at this
            simp at this
          · exfalso; exact ce_unifies_ne_rel d.is_mgu.unifies ht
              (by rw [hcl, Clause.relabel_head, ce_relabel_g0]; rfl) (by intro h; cases h)
          · -- `ceCl4`: `g(f(a)) :- p1`. Neither `g(t)` nor `g(f(a))` has writers, so `d.mgu = ∅`!
            have hlk_none : ∀ x, d.mgu.lookup x = none := by
              intro x
              apply mgu_lookup_none_of_not_mem d.is_mgu
              · rw [ht, ce_vars_g]; exact hnw x
              · rw [hcl]; simp [ce_relabel_g, ce_relabel_f, ce_relabel_a,
                  ce_vars_g, ce_vars_f, ce_vars_a]
            have hof_id : ∀ t₀ : CELang.Term (GLPVar CEVar),
                t₀.subst (ReaderSubst.ofWriterSubst d.mgu).toFun = t₀ := fun t₀ =>
              subst_eq_self_of_not_mem (fun v _ => by
                cases v with
                | writer _ => rfl
                | reader y =>
                  exact ReaderSubst.toFun_reader_of_none
                    (by rw [ReaderSubst.ofWriterSubst_map]; exact hlk_none y))
            refine ⟨?_, ?_⟩
            · intro x t' hm
              rw [d.subst_eq] at hm
              cases hold : r.subst.map x with
              | some t₀ =>
                rw [ReaderSubst.comp_map_of_some hold, hof_id, Option.some.injEq] at hm
                subst hm; exact hsub x t₀ hold
              | none =>
                rw [ReaderSubst.comp_map_of_none hold, ReaderSubst.ofWriterSubst_map,
                  hlk_none] at hm
                cases hm
            · intro g hg
              rw [d.goals_eq, substIdGoal_eq_map, List.mem_map] at hg
              rcases hg with ⟨g₀, hg₀, rfl⟩
              rw [List.mem_append] at hg₀
              rcases hg₀ with hrem | hbody
              · have hmem_r : g₀ ∈ r.goals :=
                  (listRemoveAt_perm d.goal_mem).subset (List.mem_cons_of_mem _ hrem)
                rcases hgs g₀ hmem_r with ⟨s', hs', hsall, hsnw⟩ | ⟨s', hs', hsall, hsnw⟩ | hp1'
                · exact Or.inl ⟨s', by
                    rw [hs', ce_subst_g0, subst_writerSubst_eq_self_of_noWriters hsnw], hsall, hsnw⟩
                · exact Or.inr (Or.inl ⟨s', by
                    rw [hs', ce_subst_g, subst_writerSubst_eq_self_of_noWriters hsnw], hsall, hsnw⟩)
                · exact Or.inr (Or.inr (by rw [hp1', ce_subst_p1]))
              · have hlen := d.bodyIds_len; rw [hcl] at hlen
                simp only [Clause.relabel_body, relabelGoal_cons, relabelGoal_nil,
                  List.length_cons, List.length_nil] at hlen
                cases hbi : d.bodyIds with
                | nil => rw [hbi] at hlen; cases hlen
                | cons bid rest =>
                  rw [hbi] at hlen
                  cases rest with
                  | cons _ _ => simp at hlen
                  | nil =>
                    rw [hbi, hcl] at hbody
                    simp only [Clause.relabel_body, relabelGoal_cons, relabelGoal_nil,
                      List.zipWith_cons_cons, List.zipWith_nil_left, List.mem_singleton] at hbody
                    subst hbody
                    exact Or.inr (Or.inr (by simp [ce_relabel_p1, ce_subst_p1]))
          · -- `ceCl5`: IMPOSSIBLE! `NoWriters t` gives `t = ceF u`, `AllFIsA t` gives `u = ceA`,
            -- so `ceCl4` already matches `g(f(a))`, contradicting `d.first_clause`!
            exfalso
            have hu := d.is_mgu.unifies; rw [ht, hcl] at hu
            simp only [Clause.relabel_head, ce_relabel_g, ce_relabel_f, Term.relabel,
              d.rename.apply_writer] at hu
            have ha0 := ce_atom_arg_eq hu rfl rfl (0 : Fin 1)
            simp only [Matrix.cons_val_zero, ce_subst_f, Term.subst,
              subst_writerSubst_eq_self_of_noWriters hnw d.mgu] at ha0
            have hu_eq : d.mgu.toFun (.writer (d.rename.onBase ceV0)) = ceA := by
              rw [ha0] at hall; exact hall
            have ht_eq : t = ceF ceA := ha0.trans (congrArg ceF hu_eq)
            exact d.first_clause 4 (by omega) ceCl4 rfl
              (by rw [ht, ht_eq]; exact ce_canReduceWith_g_cl4)
        · -- `ceP1`: no clause has arity 0!
          exfalso
          rcases hcl_cases with ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ <;>
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [hp1, hcl] at this; simp at this
      · -- From Phase 3: NO clause can reduce any goal!
        exfalso
        have hg_in := hgs d.goal (List.mem_of_getElem? d.goal_mem)
        rcases hg_in with ⟨t₁, t₂, t₃, hf⟩ | ⟨t, ht, hno, hnw⟩
        · rcases hcl_cases with ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [hf, hcl] at this; simp at this
          · exact ce_unifies_ne_rel d.is_mgu.unifies hf
              (by rw [hcl, Clause.relabel_head, ce_relabel_k2]; rfl) (by intro h; cases h)
          · exact ce_unifies_ne_rel d.is_mgu.unifies hf
              (by rw [hcl, Clause.relabel_head, ce_relabel_k2]; rfl) (by intro h; cases h)
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [hf, hcl] at this; simp at this
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [hf, hcl] at this; simp at this
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [hf, hcl] at this; simp at this
        · rcases hcl_cases with ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [ht, hcl] at this; simp at this
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [ht, hcl] at this; simp at this
          · have := congrArg Atom.arity d.is_mgu.unifies; rw [ht, hcl] at this; simp at this
          · have hu := d.is_mgu.unifies; rw [ht, hcl] at hu
            simp only [Clause.relabel_head, ce_relabel_g0, ce_relabel_h, Term.relabel,
              d.rename.apply_writer] at hu
            have ha0 := ce_atom_arg_eq hu rfl rfl (0 : Fin 1)
            simp only [Matrix.cons_val_zero, ce_subst_h, Term.subst,
              subst_writerSubst_eq_self_of_noWriters hnw d.mgu] at ha0
            rw [ha0] at hno; exact hno
          · exact ce_unifies_ne_rel d.is_mgu.unifies ht
              (by rw [hcl, Clause.relabel_head, ce_relabel_g]; rfl) (by intro h; cases h)
          · exact ce_unifies_ne_rel d.is_mgu.unifies ht
              (by rw [hcl, Clause.relabel_head, ce_relabel_g]; rfl) (by intro h; cases h)

/-- **Formalization Note witness (Proposition 3.8 & Definition 2.11(3a))**:
There exists an SRSW GLP program `ceProgram` and a joint-SO 2-agent initial configuration
`ceInitConfig` (with combined flat initial goal `ceFlatInitGoal`) such that:
1. A proper maGLP run of `ceProgram` reaches a configuration containing `p2`.
2. No proper literal `CGLPRun` (with eager `σ' = σ ∘ σ̂?` and `first_clause`) of `ceProgram` from
   `ceFlatInitGoal` can ever reach a resolvent containing `p2`. -/
theorem maglp_eager_comp_blocks_literal_cglp_simulation :
    GoalSatisfiesSO (idGoalToGoal ceFlatInitGoal) ∧
    (∃ (c : Config (Finset.univ : Finset (Fin 2)) (MaGLPLocalState (Fin 2) CEAppFn CEAppRel ℕ ℕ))
       (run : MaGLPRun ceProgram Finset.univ ceInitConfig c),
       run.IsProper ∧
       ∃ g ∈ (c ⟨0, Finset.mem_univ _⟩).res.goals, ∃ t, g.atom = ceP2 t) ∧
    (∀ (r : Resolvent CELang CEVar ℕ) (run : CGLPRun ceProgram ceFlatInitGoal r),
       run.IsProper → ∀ g ∈ r.goals, ∀ t, g.atom ≠ ceP2 t) :=
  ⟨ceFlatInitGoal_so, ce_maglp_reaches_p2, fun _ run hprop => ceInv_no_p2 (ce_cglp_inv run hprop)⟩

end CounterexampleProof

end Papers.arxiv_2607_21189
