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

public import Papers.arxiv_2607_21189.CGLPDeduction
public import Papers.arxiv_2607_21189.CGLPMonotonicity

import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases

/-!
# cGLP Examples, Non-Vacuity Witnesses, and Formalization Notes

This module formalizes Example 2.4 (`ex:merge`, Fair Merge, `main.tex:232-245`) with a complete
3-step proper cGLP execution witnessing non-vacuity of Propositions 2.13, 2.14, and 2.15, and
provides compiling witnesses for the three cGLP formalization notes documented in `README.md`:

## Main definitions and results

- `fairMergeLang`, `fairMergeProgram`, `fairMergeInitGoal`: Example 2.4 (`ex:merge`).
- `cglp_fair_merge_nonvacuity`: 3-step proper cGLP run of `merge([a], [b], Z)` (Reduce,
  Communicate, Reduce) reaching the empty goal with outcome `merge([a], [b], [a, b])`.
- `pairCompletion_may_not_exist`: proper 1-step cGLP run whose accumulated substitution
  `{X? := f(Y?), Y? := X?}` admits no finite-term pair completion `σ₁⋆`.
- `literal_proper_not_so_preserving`: 2-step cGLP run satisfying verbatim goal-only
  `CGLPRun.IsLiteralProper` (Definition 2.12) that violates SO preservation.
- `first_clause_priority_can_shift`: concrete SRSW program showing that Communicate can enable an
  earlier clause under Definition 2.11(3a) first-clause priority.
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

private theorem atom_eq_arg {L : Language} {α : Type*} {n : ℕ} {r : L.Relations n}
    {as bs : Fin n → L.Term α}
    (h : (⟨n, r, as⟩ : Atom L α) = ⟨n, r, bs⟩) (i : Fin n) :
    as i = bs i := by
  simp only [Atom.mk.injEq, heq_eq_eq, true_and] at h
  exact congrFun h i

private theorem atom_ext_args {L : Language} {α : Type*} {n : ℕ} {r : L.Relations n}
    {as bs : Fin n → L.Term α} (h : ∀ i, as i = bs i) :
    (⟨n, r, as⟩ : Atom L α) = ⟨n, r, bs⟩ := by
  congr 1; exact funext h

private theorem func_eq_arg {L : Language} {α : Type*} {n : ℕ} {f : L.Functions n}
    {as bs : Fin n → L.Term α}
    (h : Term.func f as = Term.func f bs) (i : Fin n) :
    as i = bs i := by
  simp only [Term.func.injEq, heq_eq_eq, true_and] at h
  exact congrFun h i

private theorem func_ext_args {L : Language} {α : Type*} {n : ℕ} {f : L.Functions n}
    {as bs : Fin n → L.Term α} (h : ∀ i, as i = bs i) :
    Term.func f as = Term.func f bs := by
  congr 1; exact funext h

private theorem moreGeneral_of_agree {L : Language} {V : Type*} [DecidableEq V]
    {σ τ : WriterSubst L V}
    (hagree : ∀ x ∈ σ.dom, (σ.toFun (.writer x)).subst (τ.filterDom
      (fun y => decide (y ∉ σ.dom))).toFun = τ.toFun (.writer x)) :
    MoreGeneralWriterSubst σ τ := by
  let γ : WriterSubst L V := τ.filterDom (fun y => decide (y ∉ σ.dom))
  refine (moreGeneralWriterSubst_iff σ τ).mpr ⟨γ, fun v => ?_⟩
  cases v with
  | reader _ => rfl
  | writer x =>
    by_cases hx : x ∈ σ.dom
    · exact hagree x hx
    · rw [WriterSubst.toFun_writer_of_not_mem hx, Term.subst]
      cases hl : τ.lookup x with
      | none =>
        rw [WriterSubst.toFun_writer_of_not_mem ((τ.lookup_eq_none_iff x).mp hl)]
        apply WriterSubst.toFun_writer_of_not_mem
        intro hm
        rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hm
        rcases hm with ⟨⟨z, u⟩, hzu, rfl⟩
        exact ((τ.lookup_eq_none_iff z).mp hl)
          (List.mem_map.mpr ⟨(z, u), ((τ.filterDom_bindings _ z u).mp hzu).1, rfl⟩)
      | some u =>
        have hxu := (τ.lookup_eq_some_iff x u).mp hl
        have hxu' : (x, u) ∈ γ.bindings :=
          (τ.filterDom_bindings _ x u).mpr ⟨hxu, by simp [hx]⟩
        rw [WriterSubst.toFun_writer_of_mem hxu, WriterSubst.toFun_writer_of_mem hxu']

/-! ### Example 2.4: Fair Merge (`ex:merge`, `main.tex:232-245`) -/

section FairMerge

/-- Function symbols for Example 2.4 (Fair Merge): constants `nil`, `a`, `b`, and binary `cons`. -/
inductive FairMergeFn : ℕ → Type
  | nil : FairMergeFn 0
  | elemA : FairMergeFn 0
  | elemB : FairMergeFn 0
  | cons : FairMergeFn 2
  deriving DecidableEq

/-- Relation symbols for Example 2.4: ternary `merge`. -/
inductive FairMergeRel : ℕ → Type
  | merge : FairMergeRel 3
  deriving DecidableEq

/-- First-order language of Example 2.4 (`ex:merge`). -/
@[expose] def fairMergeLang : Language.{0, 0} where
  Functions := FairMergeFn
  Relations := FairMergeRel

/-- Empty list constant `[]` in `fairMergeLang`. -/
@[expose] def fmNil : fairMergeLang.Term (GLPVar ℕ) :=
  Term.func FairMergeFn.nil Fin.elim0

/-- Constant `a` in `fairMergeLang`. -/
@[expose] def fmA : fairMergeLang.Term (GLPVar ℕ) :=
  Term.func FairMergeFn.elemA Fin.elim0

/-- Constant `b` in `fairMergeLang`. -/
@[expose] def fmB : fairMergeLang.Term (GLPVar ℕ) :=
  Term.func FairMergeFn.elemB Fin.elim0

/-- List cons `[h|t]` in `fairMergeLang`. -/
@[expose] def fmCons (h t : fairMergeLang.Term (GLPVar ℕ)) :
    fairMergeLang.Term (GLPVar ℕ) :=
  Term.func FairMergeFn.cons ![h, t]

/-- `merge(x, y, z)` atom in `fairMergeLang`. -/
@[expose] def fmMerge (x y z : fairMergeLang.Term (GLPVar ℕ)) :
    Atom fairMergeLang (GLPVar ℕ) :=
  ⟨3, FairMergeRel.merge, ![x, y, z]⟩

private theorem termVars_fmNil : termVars fmNil = [] := rfl
private theorem termVars_fmA : termVars fmA = [] := rfl
private theorem termVars_fmB : termVars fmB = [] := rfl

private theorem termVars_fmCons (h t : fairMergeLang.Term (GLPVar ℕ)) :
    termVars (fmCons h t) = termVars h ++ termVars t := by
  change termVars h ++ (termVars t ++ []) = termVars h ++ termVars t
  simp

private theorem atomVars_fmMerge (x y z : fairMergeLang.Term (GLPVar ℕ)) :
    (fmMerge x y z).vars = termVars x ++ termVars y ++ termVars z := by
  change (List.finRange 3).flatMap (fun i => termVars (![x, y, z] i)) = _
  simp [List.finRange_succ, List.finRange_zero, List.append_assoc]

private theorem fmMerge_inj {x₁ y₁ z₁ x₂ y₂ z₂ : fairMergeLang.Term (GLPVar ℕ)}
    (h : fmMerge x₁ y₁ z₁ = fmMerge x₂ y₂ z₂) : x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨atom_eq_arg h 0, atom_eq_arg h 1, atom_eq_arg h 2⟩

private theorem fmCons_inj {h₁ t₁ h₂ t₂ : fairMergeLang.Term (GLPVar ℕ)}
    (h : fmCons h₁ t₁ = fmCons h₂ t₂) : h₁ = h₂ ∧ t₁ = t₂ :=
  ⟨func_eq_arg h 0, func_eq_arg h 1⟩

private theorem relabel_fmNil (f : GLPVar ℕ → GLPVar ℕ) : fmNil.relabel f = fmNil := by
  unfold fmNil; apply func_ext_args; intro i; exact Fin.elim0 i

private theorem relabel_fmA (f : GLPVar ℕ → GLPVar ℕ) : fmA.relabel f = fmA := by
  unfold fmA; apply func_ext_args; intro i; exact Fin.elim0 i

private theorem relabel_fmB (f : GLPVar ℕ → GLPVar ℕ) : fmB.relabel f = fmB := by
  unfold fmB; apply func_ext_args; intro i; exact Fin.elim0 i

private theorem relabel_fmCons (f : GLPVar ℕ → GLPVar ℕ) (h t : fairMergeLang.Term (GLPVar ℕ)) :
    (fmCons h t).relabel f = fmCons (h.relabel f) (t.relabel f) := by
  unfold fmCons; apply func_ext_args; intro i; fin_cases i <;> rfl

private theorem subst_fmNil (f : GLPVar ℕ → fairMergeLang.Term (GLPVar ℕ)) :
    fmNil.subst f = fmNil := by
  unfold fmNil; apply func_ext_args; intro i; exact Fin.elim0 i

private theorem subst_fmA (f : GLPVar ℕ → fairMergeLang.Term (GLPVar ℕ)) :
    fmA.subst f = fmA := by
  unfold fmA; apply func_ext_args; intro i; exact Fin.elim0 i

private theorem subst_fmB (f : GLPVar ℕ → fairMergeLang.Term (GLPVar ℕ)) :
    fmB.subst f = fmB := by
  unfold fmB; apply func_ext_args; intro i; exact Fin.elim0 i

private theorem subst_fmCons (f : GLPVar ℕ → fairMergeLang.Term (GLPVar ℕ))
    (h t : fairMergeLang.Term (GLPVar ℕ)) :
    (fmCons h t).subst f = fmCons (h.subst f) (t.subst f) := by
  unfold fmCons; apply func_ext_args; intro i; fin_cases i <;> rfl

private theorem relabel_fmMerge (f : GLPVar ℕ → GLPVar ℕ) (x y z : fairMergeLang.Term (GLPVar ℕ)) :
    (fmMerge x y z).relabel f = fmMerge (x.relabel f) (y.relabel f) (z.relabel f) := by
  unfold fmMerge; apply atom_ext_args; intro i; fin_cases i <;> rfl

private theorem subst_fmMerge (f : GLPVar ℕ → fairMergeLang.Term (GLPVar ℕ))
    (x y z : fairMergeLang.Term (GLPVar ℕ)) :
    (fmMerge x y z).subst f = fmMerge (x.subst f) (y.subst f) (z.subst f) := by
  unfold fmMerge; apply atom_ext_args; intro i; fin_cases i <;> rfl

/-- Clause 1 of Fair Merge: `merge([X|Xs], Ys, [X?|Zs?]) :- merge(Ys?, Xs?, Zs).` -/
@[expose] def fairMergeClause1 : Clause fairMergeLang (GLPVar ℕ) where
  head := fmMerge (fmCons (Term.var (.writer 0)) (Term.var (.writer 1)))
    (Term.var (.writer 2))
    (fmCons (Term.var (.reader 0)) (Term.var (.reader 3)))
  body := [fmMerge (Term.var (.reader 2)) (Term.var (.reader 1)) (Term.var (.writer 3))]

/-- Clause 2 of Fair Merge: `merge(Xs, [Y|Ys], [Y?|Zs?]) :- merge(Xs?, Ys?, Zs).` -/
@[expose] def fairMergeClause2 : Clause fairMergeLang (GLPVar ℕ) where
  head := fmMerge (Term.var (.writer 0))
    (fmCons (Term.var (.writer 1)) (Term.var (.writer 2)))
    (fmCons (Term.var (.reader 1)) (Term.var (.reader 3)))
  body := [fmMerge (Term.var (.reader 0)) (Term.var (.reader 2)) (Term.var (.writer 3))]

/-- Clause 3 of Fair Merge: `merge([], Ys, Ys?).` -/
@[expose] def fairMergeClause3 : Clause fairMergeLang (GLPVar ℕ) where
  head := fmMerge fmNil (Term.var (.writer 0)) (Term.var (.reader 0))
  body := []

/-- Clause 4 of Fair Merge: `merge(Xs, [], Xs?).` -/
@[expose] def fairMergeClause4 : Clause fairMergeLang (GLPVar ℕ) where
  head := fmMerge (Term.var (.writer 0)) fmNil (Term.var (.reader 0))
  body := []

private theorem fairMergeClause1_vars :
    fairMergeClause1.vars =
      [.writer 0, .writer 1, .writer 2, .reader 0, .reader 3,
       .reader 2, .reader 1, .writer 3] := by
  simp [fairMergeClause1, atomVars_fmMerge, termVars_fmCons, termVars_var]

private theorem fairMergeClause2_vars :
    fairMergeClause2.vars =
      [.writer 0, .writer 1, .writer 2, .reader 1, .reader 3,
       .reader 0, .reader 2, .writer 3] := by
  simp [fairMergeClause2, atomVars_fmMerge, termVars_fmCons, termVars_var]

private theorem fairMergeClause3_vars :
    fairMergeClause3.vars = [.writer 0, .reader 0] := by
  simp [fairMergeClause3, atomVars_fmMerge, termVars_fmNil, termVars_var]

private theorem fairMergeClause4_vars :
    fairMergeClause4.vars = [.writer 0, .reader 0] := by
  simp [fairMergeClause4, atomVars_fmMerge, termVars_fmNil, termVars_var]

private theorem fairMergeClause1_srsw : fairMergeClause1.SatisfiesSRSW := by
  rw [Clause.satisfiesSRSW_iff, Clause.satisfiesSO_iff, fairMergeClause1_vars]
  refine ⟨by simp, fun x => ?_⟩
  cases x <;> simp <;> tauto

private theorem fairMergeClause2_srsw : fairMergeClause2.SatisfiesSRSW := by
  rw [Clause.satisfiesSRSW_iff, Clause.satisfiesSO_iff, fairMergeClause2_vars]
  refine ⟨by simp, fun x => ?_⟩
  cases x <;> simp <;> tauto

private theorem fairMergeClause3_srsw : fairMergeClause3.SatisfiesSRSW := by
  rw [Clause.satisfiesSRSW_iff, Clause.satisfiesSO_iff, fairMergeClause3_vars]
  refine ⟨by simp, fun x => ?_⟩
  cases x <;> simp

private theorem fairMergeClause4_srsw : fairMergeClause4.SatisfiesSRSW := by
  rw [Clause.satisfiesSRSW_iff, Clause.satisfiesSO_iff, fairMergeClause4_vars]
  refine ⟨by simp, fun x => ?_⟩
  cases x <;> simp

/-- The Fair Merge GLP program (Example 2.4, `ex:merge`, `main.tex:232-245`). -/
def fairMergeProgram : GLPProgram fairMergeLang ℕ where
  clauses := [fairMergeClause1, fairMergeClause2, fairMergeClause3, fairMergeClause4]
  srsw := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact fairMergeClause1_srsw
    · exact fairMergeClause2_srsw
    · exact fairMergeClause3_srsw
    · exact fairMergeClause4_srsw

/-- Initial identified goal `merge([a], [b], Z)` for Fair Merge. -/
@[expose] def fairMergeInitGoal : IdGoal fairMergeLang ℕ ℕ :=
  [⟨0, fmMerge (fmCons fmA fmNil) (fmCons fmB fmNil) (Term.var (.writer 0))⟩]

theorem fairMergeInitGoal_so : GoalSatisfiesSO (idGoalToGoal fairMergeInitGoal) := by
  rw [goalSatisfiesSO_iff]
  simp [fairMergeInitGoal, atomVars_fmMerge, termVars_fmCons,
    termVars_fmA, termVars_fmB, termVars_fmNil, termVars_var]

private def fmRen1 : GLPRenaming ℕ := ⟨(· + 10), fun a b h => by dsimp at h; omega⟩
private def fmRen2 : GLPRenaming ℕ := ⟨(· + 20), fun a b h => by dsimp at h; omega⟩

private def fmSigma1 : WriterSubst fairMergeLang ℕ where
  bindings :=
    [(10, fmA), (11, fmNil), (12, fmCons fmB fmNil),
     (0, fmCons (Term.var (.reader 10)) (Term.var (.reader 13)))]
  not_writer := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  joint_so := by
    simp [termVars_fmA, termVars_fmNil, termVars_fmCons, termVars_fmB, termVars_var]

private def fmSigma2 : WriterSubst fairMergeLang ℕ where
  bindings := [(20, Term.var (.reader 12)), (13, Term.var (.reader 20))]
  not_writer := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  joint_so := by simp [termVars_var]

private theorem fmClause1_rel_head :
    (fairMergeClause1.relabel fmRen1.apply).head =
      fmMerge (fmCons (Term.var (.writer 10)) (Term.var (.writer 11)))
        (Term.var (.writer 12))
        (fmCons (Term.var (.reader 10)) (Term.var (.reader 13))) := by
  simp [fairMergeClause1, relabel_fmMerge, relabel_fmCons, fmRen1, Term.relabel]

private theorem fmClause4_rel_head :
    (fairMergeClause4.relabel fmRen2.apply).head =
      fmMerge (Term.var (.writer 20)) fmNil (Term.var (.reader 20)) := by
  simp [fairMergeClause4, relabel_fmMerge, relabel_fmNil, fmRen2, Term.relabel]

private theorem fm_mgu_step1 :
    IsWriterMGU (fmMerge (fmCons fmA fmNil) (fmCons fmB fmNil) (Term.var (.writer 0)))
      (fairMergeClause1.relabel fmRen1.apply).head fmSigma1 := by
  rw [fmClause1_rel_head, isWriterMGU_iff]
  have hs10 : fmSigma1.toFun (.writer 10) = fmA :=
    WriterSubst.toFun_writer_of_mem (σ := fmSigma1) (by simp [fmSigma1])
  have hs11 : fmSigma1.toFun (.writer 11) = fmNil :=
    WriterSubst.toFun_writer_of_mem (σ := fmSigma1) (by simp [fmSigma1])
  have hs12 : fmSigma1.toFun (.writer 12) = fmCons fmB fmNil :=
    WriterSubst.toFun_writer_of_mem (σ := fmSigma1) (by simp [fmSigma1])
  have hs0 : fmSigma1.toFun (.writer 0) =
      fmCons (Term.var (.reader 10)) (Term.var (.reader 13)) :=
    WriterSubst.toFun_writer_of_mem (σ := fmSigma1) (by simp [fmSigma1])
  refine ⟨?_, ?_⟩
  · simp [subst_fmMerge, subst_fmCons, subst_fmA, subst_fmB, subst_fmNil, Term.subst,
      WriterSubst.toFun_reader, hs10, hs11, hs12, hs0]
  · intro τ hτ
    rw [subst_fmMerge, subst_fmMerge] at hτ
    obtain ⟨ha0, ha1, ha2⟩ := fmMerge_inj hτ
    simp only [subst_fmCons, subst_fmA, subst_fmB, subst_fmNil, Term.subst,
      WriterSubst.toFun_reader] at ha0 ha1 ha2
    obtain ⟨h10', h11'⟩ := fmCons_inj ha0
    have h10 : τ.toFun (.writer 10) = fmA := h10'.symm
    have h11 : τ.toFun (.writer 11) = fmNil := h11'.symm
    have h12 : τ.toFun (.writer 12) = fmCons fmB fmNil := ha1.symm
    have h0 : τ.toFun (.writer 0) = fmCons (Term.var (.reader 10)) (Term.var (.reader 13)) := ha2
    apply moreGeneral_of_agree
    intro x hx
    simp only [fmSigma1, WriterSubst.dom_mk, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hs10, h10, subst_fmA]
    · rw [hs11, h11, subst_fmNil]
    · rw [hs12, h12, subst_fmCons, subst_fmB, subst_fmNil]
    · rw [hs0, h0, subst_fmCons]; rfl

private theorem fm_mgu_step3 :
    IsWriterMGU (fmMerge (Term.var (.reader 12)) fmNil (Term.var (.writer 13)))
      (fairMergeClause4.relabel fmRen2.apply).head fmSigma2 := by
  rw [fmClause4_rel_head, isWriterMGU_iff]
  have hs20 : fmSigma2.toFun (.writer 20) = Term.var (.reader 12) :=
    WriterSubst.toFun_writer_of_mem (σ := fmSigma2) (by simp [fmSigma2])
  have hs13 : fmSigma2.toFun (.writer 13) = Term.var (.reader 20) :=
    WriterSubst.toFun_writer_of_mem (σ := fmSigma2) (by simp [fmSigma2])
  refine ⟨?_, ?_⟩
  · simp [subst_fmMerge, subst_fmNil, Term.subst, WriterSubst.toFun_reader, hs20, hs13]
  · intro τ hτ
    rw [subst_fmMerge, subst_fmMerge] at hτ
    obtain ⟨ha0, _, ha2⟩ := fmMerge_inj hτ
    have h20 : τ.toFun (.writer 20) = Term.var (.reader 12) := by
      simpa [Term.subst, WriterSubst.toFun_reader] using ha0.symm
    have h13 : τ.toFun (.writer 13) = Term.var (.reader 20) := by
      simpa [Term.subst, WriterSubst.toFun_reader] using ha2
    apply moreGeneral_of_agree
    intro x hx
    simp only [fmSigma2, WriterSubst.dom_mk, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [hs20, h20]; rfl
    · rw [hs13, h13]; rfl

/-- Joint non-vacuity witness for Propositions 2.13, 2.14, and 2.15 on Example 2.4 (`ex:merge`):
a 3-step proper successful cGLP run (Reduce → Communicate → Reduce) of `merge([a], [b], Z)`
terminating at `∅` with pair-completed outcome `merge([a], [b], [a, b]) :- ∅`, which is a
first-order logical consequence of `fairMergeProgram/?`. -/
theorem cglp_fair_merge_nonvacuity :
    ∃ (r : Resolvent fairMergeLang ℕ ℕ)
      (run : CGLPRun fairMergeProgram fairMergeInitGoal r)
      (θ : GLPVar ℕ → fairMergeLang.Term (GLPVar ℕ)),
      run.length = 3 ∧
      run.IsProper ∧
      run.IsSuccessful ∧
      r.subst.HasPairCompletion θ ∧
      θ (.writer 0) = fmCons fmA (fmCons fmB fmNil) ∧
      LogicalConsequence fairMergeProgram
        [(fmMerge (fmCons fmA fmNil) (fmCons fmB fmNil)
          (fmCons fmA (fmCons fmB fmNil))).eraseReaders]
        [] := by
  let r₀ : Resolvent fairMergeLang ℕ ℕ := ⟨fairMergeInitGoal, ReaderSubst.empty⟩
  let g₁ : IdGoal fairMergeLang ℕ ℕ :=
    [⟨1, fmMerge (Term.var (.reader 12)) (Term.var (.reader 11)) (Term.var (.writer 13))⟩]
  let r₁ : Resolvent fairMergeLang ℕ ℕ :=
    ⟨g₁, ReaderSubst.empty.comp (ReaderSubst.ofWriterSubst fmSigma1)⟩
  have h13_not_s1 : (13 : ℕ) ∉ fmSigma1.dom := by simp [fmSigma1]
  have h13_fix : fmSigma1.toFun (.writer 13) = Term.var (.writer 13) :=
    WriterSubst.toFun_writer_of_not_mem h13_not_s1
  let d₁ : CGLPReduceData fairMergeProgram r₀ r₁ :=
    { goalIdx := 0
      goal := ⟨0, fmMerge (fmCons fmA fmNil) (fmCons fmB fmNil) (Term.var (.writer 0))⟩
      goal_mem := rfl
      clauseIdx := 0
      clause := fairMergeClause1
      clause_mem := rfl
      first_clause := fun j hj => by omega
      rename := fmRen1
      apart_goal := by
        rw [varsApart_iff, Clause.vars_relabel, fairMergeClause1_vars, atomVars_fmMerge,
          termVars_fmCons, termVars_fmCons, termVars_fmA, termVars_fmB, termVars_fmNil,
          termVars_var]
        simp [fmRen1]
      mgu := fmSigma1
      is_mgu := fm_mgu_step1
      bodyIds := [1]
      bodyIds_len := rfl
      bodyIds_nodup := List.nodup_singleton 1
      bodyIds_fresh := by simp [r₀, fairMergeInitGoal]
      goals_eq := by
        simp [r₁, g₁, r₀, fairMergeInitGoal, fairMergeClause1, relabel_fmMerge, subst_fmMerge,
          fmRen1, Term.relabel, Term.subst, WriterSubst.toFun_reader, h13_fix]
      subst_eq := rfl }
  -- Step 2: Communicate `11? := []` into `merge(12?, 11?, 13)`.
  let g₂ : IdGoal fairMergeLang ℕ ℕ :=
    [⟨1, fmMerge (Term.var (.reader 12)) fmNil (Term.var (.writer 13))⟩]
  let r₂ : Resolvent fairMergeLang ℕ ℕ := ⟨g₂, r₁.subst⟩
  have hr1_map : ∀ x, r₁.subst.map x = fmSigma1.lookup x := by
    intro x
    change (ReaderSubst.empty.comp (ReaderSubst.ofWriterSubst fmSigma1)).map x = _
    rw [ReaderSubst.comp_map_of_none rfl, ReaderSubst.ofWriterSubst_map]
  have h11_map : r₁.subst.map 11 = some fmNil := by
    rw [hr1_map, fmSigma1.lookup_eq_some_iff]; simp [fmSigma1]
  let d₂ : CGLPCommData r₁ r₂ :=
    { goalIdx := 0
      goal := ⟨1, fmMerge (Term.var (.reader 12)) (Term.var (.reader 11)) (Term.var (.writer 13))⟩
      goal_mem := rfl
      var := 11
      term := fmNil
      mem_subst := h11_map
      mem_goal := by simp [atomVars_fmMerge, termVars_var]
      goals_eq := by
        simp [r₂, g₂, r₁, g₁, subst_fmMerge, Term.subst,
          ReaderSubst.toFun_single_reader_self,
          ReaderSubst.toFun_single_reader_of_ne (by decide : (12 : ℕ) ≠ 11)]
      subst_eq := rfl
      goals_ne := by
        intro hEq
        have hatom : fmMerge (Term.var (.reader 12)) fmNil (Term.var (.writer 13)) =
            fmMerge (Term.var (.reader 12)) (Term.var (.reader 11)) (Term.var (.writer 13)) := by
          simpa [r₂, r₁, g₂, g₁] using hEq
        have h1 := (fmMerge_inj hatom).2.1
        simp [fmNil] at h1 }
  -- Step 3: Reduce `merge(12?, [], 13)` with Clause 4 (`clauseIdx = 3`).
  let r₃ : Resolvent fairMergeLang ℕ ℕ :=
    ⟨[], r₂.subst.comp (ReaderSubst.ofWriterSubst fmSigma2)⟩
  have hno_earlier : ∀ j < 3, ∀ c', fairMergeProgram.clauses[j]? = some c' →
      ¬ CanReduceWith (fmMerge (Term.var (.reader 12)) fmNil (Term.var (.writer 13))) c' := by
    intro j hj c' hc' hcan
    rcases (canReduceWith_iff _ _).mp hcan with ⟨b, σ, hred⟩
    rcases (glpReduction_iff _ _ _ _).mp hred with ⟨ρ, _, _, hmgu⟩
    have hunif := hmgu.unifies
    have hidx : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hidx with rfl | rfl | rfl
    · have hcEq : fairMergeClause1 = c' := by simpa [fairMergeProgram] using hc'
      subst hcEq
      simp only [fairMergeClause1, Clause.relabel_head, relabel_fmMerge, relabel_fmCons,
        subst_fmMerge, subst_fmCons, subst_fmNil] at hunif
      have harg0 := (fmMerge_inj hunif).1
      simp [Term.subst, WriterSubst.toFun_reader, fmCons] at harg0
    · have hcEq : fairMergeClause2 = c' := by simpa [fairMergeProgram] using hc'
      subst hcEq
      simp only [fairMergeClause2, Clause.relabel_head, relabel_fmMerge, relabel_fmCons,
        subst_fmMerge, subst_fmCons, subst_fmNil] at hunif
      have harg1 := (fmMerge_inj hunif).2.1
      unfold fmNil fmCons at harg1
      cases harg1
    · have hcEq : fairMergeClause3 = c' := by simpa [fairMergeProgram] using hc'
      subst hcEq
      simp only [fairMergeClause3, Clause.relabel_head, relabel_fmMerge, relabel_fmNil,
        subst_fmMerge, subst_fmNil] at hunif
      have harg0 := (fmMerge_inj hunif).1
      simp [Term.subst, WriterSubst.toFun_reader, fmNil] at harg0
  let d₃ : CGLPReduceData fairMergeProgram r₂ r₃ :=
    { goalIdx := 0
      goal := ⟨1, fmMerge (Term.var (.reader 12)) fmNil (Term.var (.writer 13))⟩
      goal_mem := rfl
      clauseIdx := 3
      clause := fairMergeClause4
      clause_mem := rfl
      first_clause := hno_earlier
      rename := fmRen2
      apart_goal := by
        rw [varsApart_iff, Clause.vars_relabel, fairMergeClause4_vars, atomVars_fmMerge,
          termVars_fmNil, termVars_var]
        simp [fmRen2]
      mgu := fmSigma2
      is_mgu := fm_mgu_step3
      bodyIds := []
      bodyIds_len := rfl
      bodyIds_nodup := List.nodup_nil
      bodyIds_fresh := by simp
      goals_eq := rfl
      subst_eq := rfl }
  let run : CGLPRun fairMergeProgram fairMergeInitGoal r₃ :=
    CGLPRun.snoc (CGLPRun.snoc (CGLPRun.snoc CGLPRun.nil (.reduce d₁)) (.comm d₂)) (.reduce d₃)
  have hprop : run.IsProper := by
    rw [CGLPRun.isProper_snoc_reduce_iff]
    refine ⟨?_, ?_, by simp [d₃]⟩
    · rw [CGLPRun.isProper_snoc_comm_iff, CGLPRun.isProper_snoc_reduce_iff]
      refine ⟨(CGLPRun.isProper_nil_iff).mpr (by simp [fairMergeInitGoal]), ?_,
        by simp [d₁, fairMergeInitGoal]⟩
      rw [varsApart_iff, Clause.vars_relabel]
      simp [d₁, fairMergeClause1_vars, fairMergeInitGoal, atomVars_fmMerge, termVars_fmCons,
        termVars_fmA, termVars_fmB, termVars_fmNil, termVars_var, fmRen1]
    · rw [varsApart_iff, Clause.vars_relabel, CGLPRun.usedVars_snoc_comm,
        CGLPRun.usedVars_snoc_reduce, CGLPRun.usedVars_nil]
      simp [d₁, d₃, fairMergeClause1_vars, fairMergeClause4_vars, fairMergeInitGoal,
        atomVars_fmMerge, termVars_fmCons, termVars_fmA, termVars_fmB, termVars_fmNil,
        termVars_var, Clause.vars_relabel, fmRen1, fmRen2]
  let θ : GLPVar ℕ → fairMergeLang.Term (GLPVar ℕ) := fun v =>
    match v.base with
    | 0 => fmCons fmA (fmCons fmB fmNil)
    | 10 => fmA
    | 11 => fmNil
    | 12 => fmCons fmB fmNil
    | 13 => fmCons fmB fmNil
    | 20 => fmCons fmB fmNil
    | _ => Term.var v
  have hθ_map : ∀ x t, r₃.subst.map x = some t → θ (.reader x) = t.subst θ ∧
      θ (.writer x) = t.subst θ := by
    intro x t hx
    have hcases : x = 0 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 20 := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨h0, h10, h11, h12, h13, h20⟩
      have h1 : r₁.subst.map x = none := by
        rw [hr1_map, fmSigma1.lookup_eq_none_iff]
        simp [fmSigma1, h0, h10, h11, h12]
      have h2 : (ReaderSubst.ofWriterSubst fmSigma2).map x = none := by
        rw [ReaderSubst.ofWriterSubst_map, fmSigma2.lookup_eq_none_iff]
        simp [fmSigma2, h13, h20]
      change (r₁.subst.comp (ReaderSubst.ofWriterSubst fmSigma2)).map x = some t at hx
      rw [ReaderSubst.comp_map_of_none h1, h2] at hx
      cases hx
    change (r₁.subst.comp (ReaderSubst.ofWriterSubst fmSigma2)).map x = some t at hx
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 : r₁.subst.map 0 = some (fmCons (Term.var (.reader 10)) (Term.var (.reader 13))) := by
        rw [hr1_map, fmSigma1.lookup_eq_some_iff]; simp [fmSigma1]
      rw [ReaderSubst.comp_map_of_some h0, Option.some.injEq] at hx
      subst hx
      have h10_none : (ReaderSubst.ofWriterSubst fmSigma2).map 10 = none := by
        rw [ReaderSubst.ofWriterSubst_map, fmSigma2.lookup_eq_none_iff]
        simp [fmSigma2]
      have h13_some :
          (ReaderSubst.ofWriterSubst fmSigma2).map 13 = some (Term.var (.reader 20)) := by
        rw [ReaderSubst.ofWriterSubst_map, fmSigma2.lookup_eq_some_iff]; simp [fmSigma2]
      rw [subst_fmCons, Term.subst, Term.subst, ReaderSubst.toFun_reader_of_none h10_none,
        ReaderSubst.toFun_reader_of_some h13_some, subst_fmCons]
      exact ⟨rfl, rfl⟩
    · have h10 : r₁.subst.map 10 = some fmA := by
        rw [hr1_map, fmSigma1.lookup_eq_some_iff]; simp [fmSigma1]
      rw [ReaderSubst.comp_map_of_some h10, Option.some.injEq] at hx
      subst hx; rw [subst_fmA, subst_fmA]; exact ⟨rfl, rfl⟩
    · rw [ReaderSubst.comp_map_of_some h11_map, Option.some.injEq] at hx
      subst hx; rw [subst_fmNil, subst_fmNil]; exact ⟨rfl, rfl⟩
    · have h12 : r₁.subst.map 12 = some (fmCons fmB fmNil) := by
        rw [hr1_map, fmSigma1.lookup_eq_some_iff]; simp [fmSigma1]
      rw [ReaderSubst.comp_map_of_some h12, Option.some.injEq] at hx
      subst hx
      rw [subst_fmCons, subst_fmB, subst_fmNil, subst_fmCons, subst_fmB, subst_fmNil]
      exact ⟨rfl, rfl⟩
    · have h13_none : r₁.subst.map 13 = none := by
        rw [hr1_map, fmSigma1.lookup_eq_none_iff]; simp [fmSigma1]
      have h13_some :
          (ReaderSubst.ofWriterSubst fmSigma2).map 13 = some (Term.var (.reader 20)) := by
        rw [ReaderSubst.ofWriterSubst_map, fmSigma2.lookup_eq_some_iff]; simp [fmSigma2]
      rw [ReaderSubst.comp_map_of_none h13_none, h13_some, Option.some.injEq] at hx
      subst hx; exact ⟨rfl, rfl⟩
    · have h20_none : r₁.subst.map 20 = none := by
        rw [hr1_map, fmSigma1.lookup_eq_none_iff]; simp [fmSigma1]
      have h20_some :
          (ReaderSubst.ofWriterSubst fmSigma2).map 20 = some (Term.var (.reader 12)) := by
        rw [ReaderSubst.ofWriterSubst_map, fmSigma2.lookup_eq_some_iff]; simp [fmSigma2]
      rw [ReaderSubst.comp_map_of_none h20_none, h20_some, Option.some.injEq] at hx
      subst hx; exact ⟨rfl, rfl⟩
  have hθ_unbound : ∀ x, r₃.subst.map x = none →
      x ≠ 0 ∧ x ≠ 10 ∧ x ≠ 11 ∧ x ≠ 12 ∧ x ≠ 13 ∧ x ≠ 20 := by
    intro x hx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; subst h
      have h0 : r₁.subst.map 0 = some (fmCons (Term.var (.reader 10)) (Term.var (.reader 13))) := by
        rw [hr1_map, fmSigma1.lookup_eq_some_iff]; simp [fmSigma1]
      change (r₁.subst.comp (ReaderSubst.ofWriterSubst fmSigma2)).map 0 = none at hx
      rw [ReaderSubst.comp_map_of_some h0] at hx; cases hx
    · intro h; subst h
      have h10 : r₁.subst.map 10 = some fmA := by
        rw [hr1_map, fmSigma1.lookup_eq_some_iff]; simp [fmSigma1]
      change (r₁.subst.comp (ReaderSubst.ofWriterSubst fmSigma2)).map 10 = none at hx
      rw [ReaderSubst.comp_map_of_some h10] at hx; cases hx
    · intro h; subst h
      change (r₁.subst.comp (ReaderSubst.ofWriterSubst fmSigma2)).map 11 = none at hx
      rw [ReaderSubst.comp_map_of_some h11_map] at hx; cases hx
    · intro h; subst h
      have h12 : r₁.subst.map 12 = some (fmCons fmB fmNil) := by
        rw [hr1_map, fmSigma1.lookup_eq_some_iff]; simp [fmSigma1]
      change (r₁.subst.comp (ReaderSubst.ofWriterSubst fmSigma2)).map 12 = none at hx
      rw [ReaderSubst.comp_map_of_some h12] at hx; cases hx
    · intro h; subst h
      have h13_none : r₁.subst.map 13 = none := by
        rw [hr1_map, fmSigma1.lookup_eq_none_iff]; simp [fmSigma1]
      have h13_some :
          (ReaderSubst.ofWriterSubst fmSigma2).map 13 = some (Term.var (.reader 20)) := by
        rw [ReaderSubst.ofWriterSubst_map, fmSigma2.lookup_eq_some_iff]; simp [fmSigma2]
      change (r₁.subst.comp (ReaderSubst.ofWriterSubst fmSigma2)).map 13 = none at hx
      rw [ReaderSubst.comp_map_of_none h13_none, h13_some] at hx; cases hx
    · intro h; subst h
      have h20_none : r₁.subst.map 20 = none := by
        rw [hr1_map, fmSigma1.lookup_eq_none_iff]; simp [fmSigma1]
      have h20_some :
          (ReaderSubst.ofWriterSubst fmSigma2).map 20 = some (Term.var (.reader 12)) := by
        rw [ReaderSubst.ofWriterSubst_map, fmSigma2.lookup_eq_some_iff]; simp [fmSigma2]
      change (r₁.subst.comp (ReaderSubst.ofWriterSubst fmSigma2)).map 20 = none at hx
      rw [ReaderSubst.comp_map_of_none h20_none, h20_some] at hx; cases hx
  have hcomp : r₃.subst.HasPairCompletion θ :=
    { reader_eq := fun x t hx => (hθ_map x t hx).1
      writer_eq := fun x t hx => (hθ_map x t hx).2
      unbound_reader := fun x hx => by
        obtain ⟨h0, h10, h11, h12, h13, h20⟩ := hθ_unbound x hx
        dsimp only [θ]; rw [GLPVar.base_reader]
        split <;> first | rfl | omega
      unbound_writer := fun x hx => by
        obtain ⟨h0, h10, h11, h12, h13, h20⟩ := hθ_unbound x hx
        dsimp only [θ]; rw [GLPVar.base_writer]
        split <;> first | rfl | omega }
  have hded := logicalConsequence_of_univ
    (cglp_computation_is_deduction fairMergeInitGoal_so run hprop hcomp)
  refine ⟨r₃, run, θ, rfl, hprop, rfl, hcomp, rfl, ?_⟩
  have heq_goal :
      eraseReadersGoal (substGoal (idGoalToGoal fairMergeInitGoal) θ) =
      [(fmMerge (fmCons fmA fmNil) (fmCons fmB fmNil)
          (fmCons fmA (fmCons fmB fmNil))).eraseReaders] := by
    simp [fairMergeInitGoal, subst_fmMerge, subst_fmCons, subst_fmA, subst_fmB, subst_fmNil,
      Term.subst, θ]
  rwa [heq_goal] at hded

end FairMerge

/-! ### Compiling Witnesses for cGLP Formalization Notes -/

section FormalizationNoteWitnesses

/-- Unary function + constant language for cGLP formalization-note counterexamples. -/
inductive NoteFn : ℕ → Type
  | c : NoteFn 0
  | f : NoteFn 1
  deriving DecidableEq

/-- Relations for cGLP formalization-note counterexamples. -/
inductive NoteRel : ℕ → Type
  | p1 : NoteRel 1
  | q1 : NoteRel 1
  | r1 : NoteRel 1
  | p2 : NoteRel 2
  deriving DecidableEq

/-- First-order language for the cGLP formalization-note counterexamples. -/
@[expose] def noteLang : Language.{0, 0} where
  Functions := NoteFn
  Relations := NoteRel

/-- Constant `c` in `noteLang`. -/
@[expose] def nC : noteLang.Term (GLPVar ℕ) := Term.func NoteFn.c Fin.elim0

/-- Unary term `f(t)` in `noteLang`. -/
@[expose] def nF (t : noteLang.Term (GLPVar ℕ)) : noteLang.Term (GLPVar ℕ) :=
  Term.func NoteFn.f ![t]

private theorem termVars_nC : termVars nC = [] := rfl

private theorem termVars_nF (t : noteLang.Term (GLPVar ℕ)) : termVars (nF t) = termVars t := by
  exact List.append_nil (termVars t)

private theorem relabel_nC (f : GLPVar ℕ → GLPVar ℕ) : nC.relabel f = nC := by
  unfold nC; apply func_ext_args; intro i; exact Fin.elim0 i

private theorem relabel_nF (f : GLPVar ℕ → GLPVar ℕ) (t : noteLang.Term (GLPVar ℕ)) :
    (nF t).relabel f = nF (t.relabel f) := by
  unfold nF; apply func_ext_args; intro i; fin_cases i; rfl

private theorem subst_nC (f : GLPVar ℕ → noteLang.Term (GLPVar ℕ)) : nC.subst f = nC := by
  unfold nC; apply func_ext_args; intro i; exact Fin.elim0 i

private theorem subst_nF (f : GLPVar ℕ → noteLang.Term (GLPVar ℕ)) (t : noteLang.Term (GLPVar ℕ)) :
    (nF t).subst f = nF (t.subst f) := by
  unfold nF; apply func_ext_args; intro i; fin_cases i; rfl

private theorem atomVars_note1 (r : NoteRel 1) (x : noteLang.Term (GLPVar ℕ)) :
    (⟨1, r, ![x]⟩ : Atom noteLang (GLPVar ℕ)).vars = termVars x := by
  change (List.finRange 1).flatMap (fun i => termVars (![x] i)) = _
  simp [List.finRange_succ, List.finRange_zero]

private theorem atomVars_note2 (r : NoteRel 2) (x y : noteLang.Term (GLPVar ℕ)) :
    (⟨2, r, ![x, y]⟩ : Atom noteLang (GLPVar ℕ)).vars = termVars x ++ termVars y := by
  change (List.finRange 2).flatMap (fun i => termVars (![x, y] i)) = _
  simp [List.finRange_succ, List.finRange_zero]

private theorem relabel_note1 (r : NoteRel 1) (f : GLPVar ℕ → GLPVar ℕ)
    (x : noteLang.Term (GLPVar ℕ)) :
    (⟨1, r, ![x]⟩ : Atom noteLang (GLPVar ℕ)).relabel f = ⟨1, r, ![x.relabel f]⟩ := by
  apply atom_ext_args; intro i; fin_cases i; rfl

private theorem relabel_note2 (r : NoteRel 2) (f : GLPVar ℕ → GLPVar ℕ)
    (x y : noteLang.Term (GLPVar ℕ)) :
    (⟨2, r, ![x, y]⟩ : Atom noteLang (GLPVar ℕ)).relabel f =
      ⟨2, r, ![x.relabel f, y.relabel f]⟩ := by
  apply atom_ext_args; intro i; fin_cases i <;> rfl

private theorem subst_note1 (r : NoteRel 1) (f : GLPVar ℕ → noteLang.Term (GLPVar ℕ))
    (x : noteLang.Term (GLPVar ℕ)) :
    (⟨1, r, ![x]⟩ : Atom noteLang (GLPVar ℕ)).subst f = ⟨1, r, ![x.subst f]⟩ := by
  apply atom_ext_args; intro i; fin_cases i; rfl

private theorem subst_note2 (r : NoteRel 2) (f : GLPVar ℕ → noteLang.Term (GLPVar ℕ))
    (x y : noteLang.Term (GLPVar ℕ)) :
    (⟨2, r, ![x, y]⟩ : Atom noteLang (GLPVar ℕ)).subst f = ⟨2, r, ![x.subst f, y.subst f]⟩ := by
  apply atom_ext_args; intro i; fin_cases i <;> rfl

/-- Term depth helper on `noteLang` used to refute cyclic finite-term equations `t = f(t)`. -/
private def noteTermDepth : noteLang.Term (GLPVar ℕ) → ℕ
  | .var _ => 0
  | .func NoteFn.c _ => 1
  | .func NoteFn.f ts => noteTermDepth (ts 0) + 1

private theorem noteTermDepth_nF (t : noteLang.Term (GLPVar ℕ)) :
    noteTermDepth (nF t) = noteTermDepth t + 1 := rfl

private theorem note_mgu_empty (a : Atom noteLang (GLPVar ℕ)) :
    IsWriterMGU a a WriterSubst.empty := by
  rw [isWriterMGU_iff]
  refine ⟨rfl, fun τ _ => (moreGeneralWriterSubst_iff _ _).mpr ⟨τ, fun v => ?_⟩⟩
  cases v with
  | reader _ => rfl
  | writer x =>
    rw [WriterSubst.toFun_writer_of_not_mem (by simp)]
    rfl

/-- **Formalization Note 1 (Pair completion under cycles, Def 2.6 + Prop 2.13)**:
Starting from the SO initial goal `p2(X, X?)` with SRSW unit clause `p2(f(Y?), Y).`, a single
proper cGLP Reduce step reaches the empty goal `∅` with readers substitution
`σ₁ = {X? := f(Y?), Y? := X?}`, whose equations force `θ(X?) = f(θ(X?))` and therefore admit no
finite-term pair completion `σ₁⋆`. -/
theorem pairCompletion_may_not_exist :
    let cl : Clause noteLang (GLPVar ℕ) :=
      ⟨⟨2, NoteRel.p2, ![nF (Term.var (.reader 0)), Term.var (.writer 0)]⟩, []⟩
    let P : GLPProgram noteLang ℕ :=
      ⟨[cl], fun c hc => by
        rw [List.mem_singleton] at hc; subst hc
        rw [Clause.satisfiesSRSW_iff, Clause.satisfiesSO_iff]
        refine ⟨by simp [cl, atomVars_note2, termVars_nF, termVars_var], fun x => ?_⟩
        cases x <;> simp [cl, atomVars_note2, termVars_nF, termVars_var]⟩
    let g₀ : IdGoal noteLang ℕ ℕ :=
      [⟨0, ⟨2, NoteRel.p2, ![Term.var (.writer 0), Term.var (.reader 0)]⟩⟩]
    ∃ (r : Resolvent noteLang ℕ ℕ) (run : CGLPRun P g₀ r),
      GoalSatisfiesSO (idGoalToGoal g₀) ∧
      run.IsProper ∧
      run.IsSuccessful ∧
      ¬ ∃ θ, r.subst.HasPairCompletion θ := by
  intro cl P g₀
  let ren : GLPRenaming ℕ := ⟨(· + 1), fun a b h => by dsimp at h; omega⟩
  let σ₁ : WriterSubst noteLang ℕ :=
    ⟨[(0, nF (Term.var (.reader 1))), (1, Term.var (.reader 0))],
     by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> rfl,
     by simp [termVars_nF, termVars_var]⟩
  have hs0 : σ₁.toFun (.writer 0) = nF (Term.var (.reader 1)) :=
    WriterSubst.toFun_writer_of_mem (σ := σ₁) (by simp [σ₁])
  have hs1 : σ₁.toFun (.writer 1) = Term.var (.reader 0) :=
    WriterSubst.toFun_writer_of_mem (σ := σ₁) (by simp [σ₁])
  have hcl_head : (cl.relabel ren.apply).head =
      ⟨2, NoteRel.p2, ![nF (Term.var (.reader 1)), Term.var (.writer 1)]⟩ := by
    simp [cl, relabel_note2, relabel_nF, ren, Term.relabel]
  have hmgu : IsWriterMGU
      ⟨2, NoteRel.p2, ![Term.var (.writer 0), Term.var (.reader 0)]⟩
      (cl.relabel ren.apply).head σ₁ := by
    rw [hcl_head, isWriterMGU_iff]
    refine ⟨?_, ?_⟩
    · simp [subst_note2, subst_nF, Term.subst, WriterSubst.toFun_reader, hs0, hs1]
    · intro τ hτ
      rw [subst_note2, subst_note2] at hτ
      have h0 : τ.toFun (.writer 0) = nF (Term.var (.reader 1)) := by
        simpa [subst_nF, Term.subst, WriterSubst.toFun_reader] using atom_eq_arg hτ 0
      have h1 : τ.toFun (.writer 1) = Term.var (.reader 0) := by
        simpa [Term.subst, WriterSubst.toFun_reader] using (atom_eq_arg hτ 1).symm
      apply moreGeneral_of_agree
      intro x hx
      simp only [σ₁, WriterSubst.dom_mk, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [hs0, h0, subst_nF]; rfl
      · rw [hs1, h1]; rfl
  let r₀ : Resolvent noteLang ℕ ℕ := ⟨g₀, ReaderSubst.empty⟩
  let r₁ : Resolvent noteLang ℕ ℕ :=
    ⟨[], ReaderSubst.empty.comp (ReaderSubst.ofWriterSubst σ₁)⟩
  let d₁ : CGLPReduceData P r₀ r₁ :=
    { goalIdx := 0
      goal := ⟨0, ⟨2, NoteRel.p2, ![Term.var (.writer 0), Term.var (.reader 0)]⟩⟩
      goal_mem := rfl
      clauseIdx := 0
      clause := cl
      clause_mem := rfl
      first_clause := fun j hj => by omega
      rename := ren
      apart_goal := by
        rw [varsApart_iff, Clause.vars_relabel]
        simp [cl, atomVars_note2, termVars_nF, termVars_var, ren]
      mgu := σ₁
      is_mgu := hmgu
      bodyIds := []
      bodyIds_len := rfl
      bodyIds_nodup := List.nodup_nil
      bodyIds_fresh := by simp
      goals_eq := rfl
      subst_eq := rfl }
  let run : CGLPRun P g₀ r₁ := CGLPRun.snoc CGLPRun.nil (.reduce d₁)
  refine ⟨r₁, run, ?_, ?_, rfl, ?_⟩
  · rw [goalSatisfiesSO_iff]
    simp [g₀, atomVars_note2, termVars_var]
  · rw [CGLPRun.isProper_snoc_reduce_iff]
    refine ⟨(CGLPRun.isProper_nil_iff).mpr (by simp [g₀]), ?_, by simp [d₁]⟩
    rw [varsApart_iff, Clause.vars_relabel]
    simp [d₁, cl, g₀, atomVars_note2, termVars_nF, termVars_var, ren]
  · rintro ⟨θ, hcomp⟩
    have hm0 : r₁.subst.map 0 = some (nF (Term.var (.reader 1))) := by
      change (ReaderSubst.empty.comp (ReaderSubst.ofWriterSubst σ₁)).map 0 = _
      rw [ReaderSubst.comp_map_of_none rfl, ReaderSubst.ofWriterSubst_map,
        σ₁.lookup_eq_some_iff]
      simp [σ₁]
    have hm1 : r₁.subst.map 1 = some (Term.var (.reader 0)) := by
      change (ReaderSubst.empty.comp (ReaderSubst.ofWriterSubst σ₁)).map 1 = _
      rw [ReaderSubst.comp_map_of_none rfl, ReaderSubst.ofWriterSubst_map,
        σ₁.lookup_eq_some_iff]
      simp [σ₁]
    have heq0 := hcomp.reader_eq 0 _ hm0
    have heq1 := hcomp.reader_eq 1 _ hm1
    have hcyc : θ (.reader 0) = nF (θ (.reader 0)) :=
      calc
        θ (.reader 0) = (nF (Term.var (.reader 1))).subst θ := heq0
        _ = nF (θ (.reader 1)) := by rw [subst_nF]; rfl
        _ = nF (θ (.reader 0)) := by rw [heq1]; rfl
    have hdep := congrArg noteTermDepth hcyc
    rw [noteTermDepth_nF] at hdep
    omega

/-- **Formalization Note 2 (Literal Definition 2.12 vs SO Preservation, Prop 2.14)**:
Under literal goal-only freshness (`CGLPRun.IsLiteralProper`), reducing `G₀ = [p1(c), r1(c)]`
with `p1(c) :- p2(Y, Y?).` and `r1(c) :- p2(Y, Y?).` reusing base variable `Y = 0` in both steps
satisfies `IsLiteralProper` (since `G₂ \ G₁ = ∅`), yet `G₂ = [p2(Y, Y?), p2(Y, Y?)]` violates SO. -/
theorem literal_proper_not_so_preserving :
    let c1 : Clause noteLang (GLPVar ℕ) :=
      ⟨⟨1, NoteRel.p1, ![nC]⟩, [⟨2, NoteRel.p2, ![Term.var (.writer 0), Term.var (.reader 0)]⟩]⟩
    let c2 : Clause noteLang (GLPVar ℕ) :=
      ⟨⟨1, NoteRel.r1, ![nC]⟩, [⟨2, NoteRel.p2, ![Term.var (.writer 0), Term.var (.reader 0)]⟩]⟩
    let P : GLPProgram noteLang ℕ :=
      ⟨[c1, c2], fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;>
          (rw [Clause.satisfiesSRSW_iff, Clause.satisfiesSO_iff]
           refine ⟨by simp [c1, c2, atomVars_note1, atomVars_note2,
             termVars_nC, termVars_var], fun x => ?_⟩
           cases x <;> simp [c1, c2, atomVars_note1, atomVars_note2,
             termVars_nC, termVars_var])⟩
    let g₀ : IdGoal noteLang ℕ ℕ :=
      [⟨0, ⟨1, NoteRel.p1, ![nC]⟩⟩, ⟨1, ⟨1, NoteRel.r1, ![nC]⟩⟩]
    ∃ (r : Resolvent noteLang ℕ ℕ) (run : CGLPRun P g₀ r),
      GoalSatisfiesSO (idGoalToGoal g₀) ∧
      run.IsLiteralProper ∧
      ¬ GoalSatisfiesSO (idGoalToGoal r.goals) := by
  intro c1 c2 P g₀
  let idRen : GLPRenaming ℕ := ⟨id, fun _ _ h => h⟩
  have hid_apply : idRen.apply = id := by funext v; cases v <;> rfl
  let r₀ : Resolvent noteLang ℕ ℕ := ⟨g₀, ReaderSubst.empty⟩
  let g₁ : IdGoal noteLang ℕ ℕ :=
    [⟨1, ⟨1, NoteRel.r1, ![nC]⟩⟩,
     ⟨2, ⟨2, NoteRel.p2, ![Term.var (.writer 0), Term.var (.reader 0)]⟩⟩]
  let r₁ : Resolvent noteLang ℕ ℕ :=
    ⟨g₁, ReaderSubst.empty.comp (ReaderSubst.ofWriterSubst WriterSubst.empty)⟩
  have hemp_fun : (WriterSubst.empty (L := noteLang) (V := ℕ)).toFun = Term.var := by
    funext v; cases v with
    | reader _ => rfl
    | writer x =>
      exact WriterSubst.toFun_writer_of_not_mem (by simp)
  let d₁ : CGLPReduceData P r₀ r₁ :=
    { goalIdx := 0
      goal := ⟨0, ⟨1, NoteRel.p1, ![nC]⟩⟩
      goal_mem := rfl
      clauseIdx := 0
      clause := c1
      clause_mem := rfl
      first_clause := fun j hj => by omega
      rename := idRen
      apart_goal := by
        rw [varsApart_iff]
        simp [atomVars_note1, termVars_nC]
      mgu := WriterSubst.empty
      is_mgu := by
        have hh : (c1.relabel idRen.apply).head = ⟨1, NoteRel.p1, ![nC]⟩ := by
          simp [c1, relabel_note1, relabel_nC]
        rw [hh]
        exact note_mgu_empty _
      bodyIds := [2]
      bodyIds_len := rfl
      bodyIds_nodup := List.nodup_singleton 2
      bodyIds_fresh := by simp [r₀, g₀]
      goals_eq := by
        simp only [r₁, g₁, r₀, g₀, listRemoveAt_zero, substIdGoal_cons, substIdGoal_nil,
          List.cons_append, List.nil_append, List.zipWith, Clause.relabel_body, c1,
          relabelGoal_cons, relabelGoal_nil, hid_apply, hemp_fun, Atom.relabel_id, Atom.subst_id]
      subst_eq := rfl }
  let g₂ : IdGoal noteLang ℕ ℕ :=
    [⟨2, ⟨2, NoteRel.p2, ![Term.var (.writer 0), Term.var (.reader 0)]⟩⟩,
     ⟨3, ⟨2, NoteRel.p2, ![Term.var (.writer 0), Term.var (.reader 0)]⟩⟩]
  let r₂ : Resolvent noteLang ℕ ℕ :=
    ⟨g₂, r₁.subst.comp (ReaderSubst.ofWriterSubst WriterSubst.empty)⟩
  let d₂ : CGLPReduceData P r₁ r₂ :=
    { goalIdx := 0
      goal := ⟨1, ⟨1, NoteRel.r1, ![nC]⟩⟩
      goal_mem := rfl
      clauseIdx := 1
      clause := c2
      clause_mem := rfl
      first_clause := by
        intro j hj c' hc' hcan
        have hj0 : j = 0 := by omega
        subst hj0
        have hcEq : c1 = c' := by simpa [P] using hc'
        subst hcEq
        rcases (canReduceWith_iff _ _).mp hcan with ⟨_, _, hred⟩
        rcases (glpReduction_iff _ _ _ _).mp hred with ⟨_, _, _, hmgu⟩
        have hrel := hmgu.unifies
        simp only [c1, Clause.relabel_head] at hrel
        cases hrel
      rename := idRen
      apart_goal := by
        rw [varsApart_iff]
        simp [atomVars_note1, termVars_nC]
      mgu := WriterSubst.empty
      is_mgu := by
        have hh : (c2.relabel idRen.apply).head = ⟨1, NoteRel.r1, ![nC]⟩ := by
          simp [c2, relabel_note1, relabel_nC]
        rw [hh]
        exact note_mgu_empty _
      bodyIds := [3]
      bodyIds_len := rfl
      bodyIds_nodup := List.nodup_singleton 3
      bodyIds_fresh := by simp [r₁, g₁]
      goals_eq := by
        simp only [r₂, g₂, r₁, g₁, listRemoveAt_zero, substIdGoal_cons, substIdGoal_nil,
          List.cons_append, List.nil_append, List.zipWith, Clause.relabel_body, c2,
          relabelGoal_cons, relabelGoal_nil, hid_apply, hemp_fun, Atom.relabel_id, Atom.subst_id]
      subst_eq := rfl }
  let run : CGLPRun P g₀ r₂ := CGLPRun.snoc (CGLPRun.snoc CGLPRun.nil (.reduce d₁)) (.reduce d₂)
  refine ⟨r₂, run, ?_, ?_, ?_⟩
  · rw [goalSatisfiesSO_iff]
    simp [g₀, atomVars_note1, termVars_nC]
  · intro i hi1 v hv_next hv_curr j hj
    have hlen1 : (CGLPRun.snoc CGLPRun.nil (.reduce d₁)).length = 1 := rfl
    have hlen2 : run.length = 2 := rfl
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · omega
    · have hres2 : run.resolventAt 2 hi1 = r₂ :=
        CGLPRun.resolventAt_snoc_of_gt _ _ (by omega) hi1
      have hres1 : run.resolventAt 1 (Nat.le_of_succ_le hi1) = r₁ := by
        rw [CGLPRun.resolventAt_snoc_of_le _ _ (by omega) (Nat.le_of_succ_le hi1)]
        exact CGLPRun.resolventAt_snoc_of_gt _ _ (by simp) _
      rw [hres2] at hv_next
      rw [hres1] at hv_curr
      exfalso
      have hsub : ∀ u ∈ idGoalVars r₂.goals, u ∈ idGoalVars r₁.goals := by
        intro u hu
        simp only [r₂, g₂, r₁, g₁, idGoalVars_cons, idGoalVars_nil, atomVars_note1,
          atomVars_note2, termVars_nC, termVars_var, List.append_nil, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
        tauto
      exact hv_curr (hsub v hv_next)
  · rw [goalSatisfiesSO_iff]
    simp [r₂, g₂, atomVars_note2, termVars_var]

/-- **Formalization Note 3 (First-clause priority under Communicate, Def 2.11(3a) vs Prop 2.15)**:
For SRSW clauses `c₀ = p1(c).` and `c₁ = p1(Y) :- q1(Y?).`, unit goal `a = p1(X?)` cannot reduce
with `c₀` and reduces with `c₁`, whereas after applying `{X? := c}`, the instance `p1(c)` can
reduce with `c₀` (preempting `c₁` under first-clause selection in Definition 2.11(3a)). -/
theorem first_clause_priority_can_shift :
    let c₀ : Clause noteLang (GLPVar ℕ) := ⟨⟨1, NoteRel.p1, ![nC]⟩, []⟩
    let c₁ : Clause noteLang (GLPVar ℕ) :=
      ⟨⟨1, NoteRel.p1, ![Term.var (.writer 0)]⟩, [⟨1, NoteRel.q1, ![Term.var (.reader 0)]⟩]⟩
    let a : Atom noteLang (GLPVar ℕ) := ⟨1, NoteRel.p1, ![Term.var (.reader 0)]⟩
    let θ : ReaderSubst noteLang ℕ := ReaderSubst.single 0 nC rfl
    c₀.SatisfiesSRSW ∧ c₁.SatisfiesSRSW ∧
      ¬ CanReduceWith a c₀ ∧ CanReduceWith a c₁ ∧ CanReduceWith (a.subst θ.toFun) c₀ := by
  intro c₀ c₁ a θ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Clause.satisfiesSRSW_iff, Clause.satisfiesSO_iff]
    refine ⟨by simp [c₀, atomVars_note1, termVars_nC], fun x => ?_⟩
    simp [c₀, atomVars_note1, termVars_nC]
  · rw [Clause.satisfiesSRSW_iff, Clause.satisfiesSO_iff]
    refine ⟨by simp [c₁, atomVars_note1, termVars_var], fun x => ?_⟩
    cases x <;> simp [c₁, atomVars_note1, termVars_var]
  · intro hcan
    rcases (canReduceWith_iff _ _).mp hcan with ⟨_, _, hred⟩
    rcases (glpReduction_iff _ _ _ _).mp hred with ⟨_, _, _, hmgu⟩
    have hu := hmgu.unifies
    simp only [a, c₀, Clause.relabel_head, relabel_note1, relabel_nC, subst_note1, subst_nC] at hu
    have harg := atom_eq_arg hu 0
    simp [Term.subst, WriterSubst.toFun_reader, nC] at harg
  · let ren : GLPRenaming ℕ := ⟨(· + 1), fun a b h => by dsimp at h; omega⟩
    let σ : WriterSubst noteLang ℕ :=
      ⟨[(1, Term.var (.reader 0))],
       by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl,
       by simp [termVars_var]⟩
    have hs1 : σ.toFun (.writer 1) = Term.var (.reader 0) :=
      WriterSubst.toFun_writer_of_mem (σ := σ) (by simp [σ])
    refine (canReduceWith_iff _ _).mpr ⟨(c₁.relabel ren.apply).body, σ,
      (glpReduction_iff _ _ _ _).mpr ⟨ren, ?_, rfl, ?_⟩⟩
    · rw [varsApart_iff, Clause.vars_relabel]
      simp [c₁, a, atomVars_note1, termVars_var, ren]
    · rw [show (c₁.relabel ren.apply).head = ⟨1, NoteRel.p1, ![Term.var (.writer 1)]⟩ by
        simp [c₁, relabel_note1, ren, Term.relabel],
        isWriterMGU_iff]
      refine ⟨?_, ?_⟩
      · simp [a, subst_note1, Term.subst, WriterSubst.toFun_reader, hs1]
      · intro τ hτ
        rw [subst_note1, subst_note1] at hτ
        have h1 : τ.toFun (.writer 1) = Term.var (.reader 0) := by
          simpa [Term.subst, WriterSubst.toFun_reader] using (atom_eq_arg hτ 0).symm
        apply moreGeneral_of_agree
        intro x hx
        simp only [σ, WriterSubst.dom_mk, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        subst hx
        rw [hs1, h1]; rfl
  · let idRen : GLPRenaming ℕ := ⟨id, fun _ _ h => h⟩
    refine (canReduceWith_iff _ _).mpr ⟨[], WriterSubst.empty,
      (glpReduction_iff _ _ _ _).mpr ⟨idRen, ?_, rfl, ?_⟩⟩
    · rw [varsApart_iff, Clause.vars_relabel]
      simp [c₀, atomVars_note1, termVars_nC]
    · have ha' : a.subst θ.toFun = ⟨1, NoteRel.p1, ![nC]⟩ := by
        rw [show a = ⟨1, NoteRel.p1, ![Term.var (.reader 0)]⟩ from rfl, subst_note1]
        apply atom_ext_args; intro i; fin_cases i
        exact ReaderSubst.toFun_single_reader_self 0 nC rfl
      have hh' : (c₀.relabel idRen.apply).head = ⟨1, NoteRel.p1, ![nC]⟩ := by
        simp [c₀, relabel_note1, relabel_nC]
      rw [ha', hh']
      exact note_mgu_empty _

end FormalizationNoteWitnesses

end Papers.arxiv_2607_21189
