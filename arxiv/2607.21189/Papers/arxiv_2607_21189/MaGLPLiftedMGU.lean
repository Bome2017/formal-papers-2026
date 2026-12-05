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

public import Papers.arxiv_2607_21189.MaGLPLifted

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Basic

/-!
# Network Clause Writer MGU Constructions for the Lifted System `L`

This module supplies the exact writer-MGU constructions for the `network/2n` cold-call clauses
used to simulate Cold-call transitions in the lifted system `L`:

- `isWriterMGU_self_factor`: every unifier `τ` factors directly through any writer MGU `σ`.
- `coldcallValClause_isWriterMGU`: exact writer MGU for `coldcallValClause enum i j` on any
  non-writer Cold-call payload.
- `coldcallWriterClause_isWriterMGU`: exact writer MGU for `coldcallWriterClause enum i j` on any
  bare-writer Cold-call payload.
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v w z

section NetworkMGUs

variable {Ag : Type u} {AppFn : ℕ → Type u} {AppRel : ℕ → Type v} {V : Type w}
variable {n : ℕ} {P : Finset Ag}

/-- For any `IsWriterMGU a h σ` and any unifier `τ` of `a` and `h`, `τ` itself witnesses
`MoreGeneralWriterSubst σ τ` (i.e. `(σ.toFun v).subst τ.toFun = τ.toFun v` for all `v`). -/
theorem isWriterMGU_self_factor [DecidableEq V] {L : Language.{u, v}}
    {a h : Atom L (GLPVar V)} {σ τ : WriterSubst L V}
    (hmgu : IsWriterMGU a h σ) (hτ : a.subst τ.toFun = h.subst τ.toFun)
    (v : GLPVar V) : (σ.toFun v).subst τ.toFun = τ.toFun v := by
  obtain ⟨δ, hδ⟩ := (moreGeneralWriterSubst_iff σ τ).mp (hmgu.most_general hτ)
  cases v with
  | reader y => rfl
  | writer x =>
    cases hl : σ.lookup x with
    | none =>
      rw [WriterSubst.toFun_writer_of_not_mem ((σ.lookup_eq_none_iff x).mp hl)]; rfl
    | some t =>
      have hmem := (σ.lookup_eq_some_iff x t).mp hl
      rw [WriterSubst.toFun_writer_of_mem hmem]
      rw [← hδ (.writer x), WriterSubst.toFun_writer_of_mem hmem]
      apply subst_congr_term
      intro w hw
      cases w with
      | reader z => rfl
      | writer z =>
        -- By `σ.joint_so`, no writer `z` occurring in `termVars t` can lie in `σ.dom`!
        have hz_not_dom : z ∉ σ.dom := by
          intro hz_dom
          rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hz_dom
          rcases hz_dom with ⟨⟨z', s⟩, hzs, rfl⟩
          have hjoint := σ.joint_so
          obtain ⟨b₁, b₂, hsplit⟩ := List.append_of_mem hmem
          by_cases hEq : (z', s) = (x, t)
          · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            rw [hsplit, List.flatMap_append, List.flatMap_cons] at hjoint
            have hnd := (List.nodup_append.mp (List.nodup_append.mp hjoint).2.1).1
            exact (List.nodup_cons.mp hnd).1 hw
          · have hzs' : (z', s) ∈ b₁ ++ b₂ := by
              rw [hsplit, List.mem_append, List.mem_cons] at hzs
              rcases hzs with h1 | h2 | h3
              · exact List.mem_append_left _ h1
              · exact False.elim (hEq h2)
              · exact List.mem_append_right _ h3
            have hp : ((x, t) :: (b₁ ++ b₂)).Perm σ.bindings := by
              rw [hsplit]; exact List.perm_middle.symm
            have hperm_fm : ∀ {l₁ l₂ : List (V × L.Term (GLPVar V))}, l₁.Perm l₂ →
                (l₁.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).Perm
                (l₂.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)) := by
              intro l₁ l₂ h'
              induction h' with
              | nil => exact List.Perm.nil
              | cons a _ ih => simpa only [List.flatMap_cons] using ih.append_left _
              | swap a b l =>
                simp only [List.flatMap_cons, ← List.append_assoc]
                exact List.Perm.append_right _ List.perm_append_comm
              | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
            have hnd := (hperm_fm hp).nodup_iff.mpr hjoint
            rw [List.flatMap_cons, List.cons_append, List.nodup_cons] at hnd
            exact (List.nodup_append.mp hnd.2).2.2 _ hw _
              (List.mem_flatMap.mpr ⟨(z', s), hzs', List.mem_cons_self ..⟩) rfl
        have hδz := hδ (.writer z)
        rw [WriterSubst.toFun_writer_of_not_mem hz_not_dom] at hδz
        exact hδz.symm

private theorem flatMap_singleton_apply {α β : Type*} (l : List α) (f : α → β) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, ih]

/-- Exact MGU construction for `coldcallValClause enum i j` on a `network` goal with non-writer
payload `payload` (`isWriterTerm payload = false`). -/
theorem coldcallValClause_isWriterMGU [DecidableEq Ag] [DecidableEq V]
    (enum : Fin n ≃ P) (i j : Fin n)
    (outVar inVar : Fin n → LiftedVar Ag V)
    (payload : (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V)))
    (hnotW : isWriterTerm payload = false)
    (nextOut : LiftedVar Ag V)
    (ρ : GLPRenaming (LiftedVar Ag V))
    (goal : Atom (LiftedLang Ag AppFn AppRel n) (GLPVar (LiftedVar Ag V)))
    (hgoal : goal = networkAtom
      (fun k => if k = i then lfCons (lfMsg (lfAgentId (enum j).1) payload)
        (Term.var (.reader nextOut)) else Term.var (.reader (outVar k)))
      (fun k => Term.var (.writer (inVar k))))
    (hso_goal : goal.vars.Nodup)
    (hapart : VarsApart ((coldcallValClause (AppFn := AppFn) (AppRel := AppRel) enum i j).relabel
      ρ.apply).vars goal.vars) :
    ∃ (σ : WriterSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)),
      IsWriterMGU goal ((coldcallValClause (AppFn := AppFn) (AppRel := AppRel) enum i j).relabel
        ρ.apply).head σ ∧
      (∀ k : Fin n, σ.lookup (ρ.onBase (netOutTpl k)) =
        some (if k = i then Term.var (.reader nextOut) else Term.var (.reader (outVar k)))) ∧
      (∀ k : Fin n, σ.lookup (inVar k) =
        some (if k = j then
          lfCons (lfMsg (lfAgentId (enum j).1) (Term.var (.reader (ρ.onBase (netPayTpl n)))))
            (Term.var (.reader (ρ.onBase (netInTpl k))))
        else Term.var (.reader (ρ.onBase (netInTpl k))))) ∧
      σ.lookup (ρ.onBase (netPayTpl n)) = some payload ∧
      (∀ x, x ∈ σ.dom →
        x = ρ.onBase (netPayTpl n) ∨
        (∃ k : Fin n, x = ρ.onBase (netOutTpl k)) ∨
        (∃ k : Fin n, x = inVar k)) := by
  subst hgoal
  let q := (enum j).1
  let outBinds :
      List (LiftedVar Ag V × (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V))) :=
    (List.finRange n).map (fun k =>
      (ρ.onBase (netOutTpl k),
        if k = i then Term.var (.reader nextOut) else Term.var (.reader (outVar k))))
  let inBinds :
      List (LiftedVar Ag V × (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V))) :=
    (List.finRange n).map (fun k =>
      (inVar k,
        if k = j then
          lfCons (lfMsg (lfAgentId q) (Term.var (.reader (ρ.onBase (netPayTpl n)))))
            (Term.var (.reader (ρ.onBase (netInTpl k))))
        else Term.var (.reader (ρ.onBase (netInTpl k)))))
  let payBind :
      LiftedVar Ag V × (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V)) :=
    (ρ.onBase (netPayTpl n), payload)
  let bs := payBind :: (outBinds ++ inBinds)
  have hhead'_nd :
      (((coldcallValClause (AppFn := AppFn) (AppRel := AppRel) enum i j).relabel
        ρ.apply).head.vars).Nodup := by
    have hsrsw := ρ.clause_srsw
      (coldcallValClause_srsw (AppFn := AppFn) (AppRel := AppRel) (V := V) enum i j)
    exact (List.nodup_append.mp ((Clause.satisfiesSO_iff _).mp hsrsw.so)).1
  have hdisj_clause_goal := (varsApart_iff _ _).mp hapart
  have hjoint_so : (bs.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).Nodup := by
    let outGoalVars := (List.finRange n).map (fun k =>
      if k = i then GLPVar.reader nextOut else GLPVar.reader (outVar k))
    let inGoalVars := (List.finRange n).map (fun k => GLPVar.writer (inVar k))
    let outHeadVars := (List.finRange n).map (fun k => GLPVar.writer (ρ.onBase (netOutTpl k)))
    let inHeadVars := (List.finRange n).flatMap (fun k =>
      if k = j then [GLPVar.reader (ρ.onBase (netPayTpl n)), GLPVar.reader (ρ.onBase (netInTpl k))]
      else [GLPVar.reader (ρ.onBase (netInTpl k))])
    have hgoal_in_flat : ∀ (k : Fin n),
        termVars (L := LiftedLang Ag AppFn AppRel n)
          (if k = i then Term.var (.reader nextOut) else Term.var (.reader (outVar k))) =
          [if k = i then GLPVar.reader nextOut else GLPVar.reader (outVar k)] := by
      intro k; by_cases hki : k = i <;> simp [hki, termVars_var]
    have hin_rhs_flat : ∀ (k : Fin n),
        termVars (L := LiftedLang Ag AppFn AppRel n) (if k = j then
          lfCons (lfMsg (lfAgentId q) (Term.var (.reader (ρ.onBase (netPayTpl n)))))
            (Term.var (.reader (ρ.onBase (netInTpl k))))
        else Term.var (.reader (ρ.onBase (netInTpl k)))) =
          if k = j then
            [GLPVar.reader (ρ.onBase (netPayTpl n)), GLPVar.reader (ρ.onBase (netInTpl k))]
          else [GLPVar.reader (ρ.onBase (netInTpl k))] := by
      intro k; by_cases hkj : k = j <;>
        simp [hkj, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]
    have hbs_perm :
        (bs.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).Perm
          ((termVars payload ++ outGoalVars ++ inGoalVars) ++
           (GLPVar.writer (ρ.onBase (netPayTpl n)) :: (outHeadVars ++ inHeadVars))) := by
      have hout_flat : outBinds.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2) =
          (List.finRange n).flatMap (fun k =>
            [GLPVar.writer (ρ.onBase (netOutTpl k))] ++
            [if k = i then GLPVar.reader nextOut else GLPVar.reader (outVar k)]) := by
        simp only [outBinds, List.flatMap_map]
        exact congrArg (fun g => (List.finRange n).flatMap g)
          (funext fun k => by simp [hgoal_in_flat])
      have hin_flat : inBinds.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2) =
          (List.finRange n).flatMap (fun k =>
            [GLPVar.writer (inVar k)] ++
            (if k = j then
              [GLPVar.reader (ρ.onBase (netPayTpl n)), GLPVar.reader (ρ.onBase (netInTpl k))]
            else [GLPVar.reader (ρ.onBase (netInTpl k))])) := by
        simp only [inBinds, List.flatMap_map]
        exact congrArg (fun g => (List.finRange n).flatMap g)
          (funext fun k => by simp [hin_rhs_flat])
      have hout_p : (outBinds.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).Perm
          (outHeadVars ++ outGoalVars) := by
        rw [hout_flat]
        simpa [outHeadVars, outGoalVars, flatMap_singleton_apply] using
          perm_flatMap_append_pair (List.finRange n)
            (fun k => [GLPVar.writer (ρ.onBase (netOutTpl k))])
            (fun k => [if k = i then GLPVar.reader nextOut else GLPVar.reader (outVar k)])
      have hin_p : (inBinds.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).Perm
          (inGoalVars ++ inHeadVars) := by
        rw [hin_flat]
        simpa [inGoalVars, inHeadVars, flatMap_singleton_apply] using
          perm_flatMap_append_pair (List.finRange n)
            (fun k => [GLPVar.writer (inVar k)])
            (fun k => if k = j then
              [GLPVar.reader (ρ.onBase (netPayTpl n)), GLPVar.reader (ρ.onBase (netInTpl k))]
            else [GLPVar.reader (ρ.onBase (netInTpl k))])
      have h1 : (bs.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).Perm
          (GLPVar.writer (ρ.onBase (netPayTpl n)) ::
            (termVars payload ++
              ((outHeadVars ++ outGoalVars) ++ (inGoalVars ++ inHeadVars)))) := by
        simp only [bs, payBind, List.flatMap_cons, List.flatMap_append, List.cons_append]
        exact List.Perm.cons _ (List.Perm.append_left _ (hout_p.append hin_p))
      refine h1.trans ?_
      have h2 : (GLPVar.writer (ρ.onBase (netPayTpl n)) ::
          (termVars payload ++ ((outHeadVars ++ outGoalVars) ++ (inGoalVars ++ inHeadVars)))).Perm
          ((termVars payload ++ ((outHeadVars ++ outGoalVars) ++ (inGoalVars ++ inHeadVars))) ++
            [GLPVar.writer (ρ.onBase (netPayTpl n))]) :=
        (List.perm_append_singleton (GLPVar.writer (ρ.onBase (netPayTpl n))) _).symm
      have h3 : ((termVars payload ++
            ((outHeadVars ++ outGoalVars) ++ (inGoalVars ++ inHeadVars))) ++
            [GLPVar.writer (ρ.onBase (netPayTpl n))]).Perm
          ((termVars payload ++ outGoalVars ++ inGoalVars) ++
            (GLPVar.writer (ρ.onBase (netPayTpl n)) :: (outHeadVars ++ inHeadVars))) := by
        have ha : ((outHeadVars ++ outGoalVars) ++ (inGoalVars ++ inHeadVars)).Perm
            ((outGoalVars ++ inGoalVars) ++ (outHeadVars ++ inHeadVars)) := by
          have := (List.perm_append_comm (l₁ := outHeadVars) (l₂ := outGoalVars)).append_right
            (inGoalVars ++ inHeadVars)
          refine this.trans ?_
          simp only [List.append_assoc]
          apply List.Perm.append_left
          exact List.perm_append_comm_assoc _ _ _
        have hb := (List.Perm.append_left (termVars payload) ha).append_right
          [GLPVar.writer (ρ.onBase (netPayTpl n))]
        refine hb.trans ?_
        simp only [List.append_assoc]
        apply List.Perm.append_left
        apply List.Perm.append_left
        apply List.Perm.append_left
        rw [← List.append_assoc]
        exact List.perm_append_singleton (GLPVar.writer (ρ.onBase (netPayTpl n)))
          (outHeadVars ++ inHeadVars)
      exact h2.trans h3
    have hgoal_perm :
        (networkAtom
          (fun k => if k = i then lfCons (lfMsg (lfAgentId (enum j).1) payload)
            (Term.var (.reader nextOut)) else Term.var (.reader (outVar k)))
          (fun k => Term.var (.writer (inVar k)))).vars.Perm
          (termVars payload ++ outGoalVars ++ inGoalVars) := by
      let f : Fin (2 * n) → List (GLPVar (LiftedVar Ag V)) := fun idx =>
        termVars ((networkAtom
          (fun k => if k = i then lfCons (lfMsg (lfAgentId (enum j).1) payload)
            (Term.var (.reader nextOut)) else Term.var (.reader (outVar k)))
          (fun k => Term.var (.writer (inVar k)))).args idx)
      have hp := perm_fin2n_split f
      have heven : (List.finRange n).flatMap (fun k => f ⟨2 * k.1, by omega⟩) =
          (List.finRange n).flatMap (fun k =>
            (if k = i then termVars payload else []) ++
            [if k = i then GLPVar.reader nextOut else GLPVar.reader (outVar k)]) := by
        refine congrArg (fun g => (List.finRange n).flatMap g) (funext fun k => ?_)
        simp only [f, networkAtom_args, networkArgs_even]
        by_cases hki : k = i <;>
          simp [hki, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]
      have hodd :
          (List.finRange n).flatMap (fun k => f ⟨2 * k.1 + 1, by omega⟩) =
          inGoalVars := by
        simp [f, networkAtom_args, networkArgs_odd, termVars_var, inGoalVars,
          flatMap_singleton_apply]
      refine hp.trans ?_
      rw [heven, hodd]
      have hz := perm_flatMap_append_pair (List.finRange n)
        (fun k => if k = i then termVars payload else [])
        (fun k => [if k = i then GLPVar.reader nextOut else GLPVar.reader (outVar k)])
      rw [flatMap_finRange_ite i (termVars payload)] at hz
      have hz' : ((List.finRange n).flatMap (fun k =>
          (if k = i then termVars payload else []) ++
          [if k = i then GLPVar.reader nextOut else GLPVar.reader (outVar k)])).Perm
          (termVars payload ++ outGoalVars) := by
        simpa [outGoalVars, flatMap_singleton_apply] using hz
      exact hz'.append_right inGoalVars
    have hhead_perm :
        (((coldcallValClause (AppFn := AppFn) (AppRel := AppRel) enum i j).relabel
          ρ.apply).head.vars).Perm
        (GLPVar.writer (ρ.onBase (netPayTpl n)) :: (outHeadVars ++ inHeadVars)) := by
      rw [Clause.relabel_head, coldcallValClause_head, relabel_networkAtom]
      let outF : Fin n → (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V)) :=
        fun k => (if k = i then lfCons (lfMsg (lfAgentId (enum j).1)
          (Term.var (.writer (netPayTpl n)))) (Term.var (.writer (netOutTpl k)))
          else Term.var (.writer (netOutTpl k))).relabel ρ.apply
      let inF : Fin n → (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V)) :=
        fun k => (if k = j then lfCons (lfMsg (lfAgentId (enum j).1)
          (Term.var (.reader (netPayTpl n)))) (Term.var (.reader (netInTpl k)))
          else Term.var (.reader (netInTpl k))).relabel ρ.apply
      let f : Fin (2 * n) → List (GLPVar (LiftedVar Ag V)) := fun idx =>
        termVars ((networkAtom outF inF).args idx)
      have hp := perm_fin2n_split f
      have heven : (List.finRange n).flatMap (fun k => f ⟨2 * k.1, by omega⟩) =
          (List.finRange n).flatMap (fun k =>
            (if k = i then [GLPVar.writer (ρ.onBase (netPayTpl n))] else []) ++
            [GLPVar.writer (ρ.onBase (netOutTpl k))]) := by
        refine congrArg (fun g => (List.finRange n).flatMap g) (funext fun k => ?_)
        simp only [f, networkAtom_args, networkArgs_even, outF]
        by_cases hki : k = i
        · simp [hki, relabel_lfCons, relabel_lfMsg, relabel_lfAgentId, Term.relabel,
            termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var, ρ.apply_writer]
        · simp [hki, Term.relabel, termVars_var, ρ.apply_writer]
      have hodd : (List.finRange n).flatMap (fun k => f ⟨2 * k.1 + 1, by omega⟩) = inHeadVars := by
        simp only [inHeadVars]
        refine congrArg (fun g => (List.finRange n).flatMap g) (funext fun k => ?_)
        simp only [f, networkAtom_args, networkArgs_odd, inF]
        by_cases hkj : k = j
        · simp [hkj, relabel_lfCons, relabel_lfMsg, relabel_lfAgentId, Term.relabel,
            termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var, ρ.apply_reader]
        · simp [hkj, Term.relabel, termVars_var, ρ.apply_reader]
      refine hp.trans ?_
      rw [heven, hodd]
      have hz := perm_flatMap_append_pair (List.finRange n)
        (fun k => if k = i then [GLPVar.writer (ρ.onBase (netPayTpl n))] else [])
        (fun k => [GLPVar.writer (ρ.onBase (netOutTpl k))])
      rw [flatMap_finRange_ite i ([GLPVar.writer (ρ.onBase (netPayTpl n))])] at hz
      have hz' : ((List.finRange n).flatMap (fun k =>
          (if k = i then [GLPVar.writer (ρ.onBase (netPayTpl n))] else []) ++
          [GLPVar.writer (ρ.onBase (netOutTpl k))])).Perm
          (GLPVar.writer (ρ.onBase (netPayTpl n)) :: outHeadVars) := by
        simpa [outHeadVars, flatMap_singleton_apply] using hz
      exact hz'.append_right inHeadVars
    have hnd_both :
        ((networkAtom
          (fun k => if k = i then lfCons (lfMsg (lfAgentId (enum j).1) payload)
            (Term.var (.reader nextOut)) else Term.var (.reader (outVar k)))
          (fun k => Term.var (.writer (inVar k)))).vars ++
          ((coldcallValClause (AppFn := AppFn) (AppRel := AppRel) enum i j).relabel
            ρ.apply).head.vars).Nodup := by
      rw [List.nodup_append]
      exact ⟨hso_goal, hhead'_nd, fun w hw u hu hEq =>
        hdisj_clause_goal u (List.mem_append_left _ hu) w hw (congrArg GLPVar.base hEq.symm)⟩
    exact (hbs_perm.trans (hgoal_perm.symm.append hhead_perm.symm)).nodup_iff.mpr hnd_both
  let σ : WriterSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) :=
    { bindings := bs
      not_writer := by
        intro p hp
        simp only [bs, payBind, outBinds, inBinds, List.mem_cons, List.mem_append,
          List.mem_map] at hp
        rcases hp with rfl | ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
        · exact hnotW
        · by_cases hki : k = i <;> simp [hki]
        · by_cases hkj : k = j <;> simp [hkj]
      joint_so := hjoint_so }
  have hlk_pay : σ.lookup (ρ.onBase (netPayTpl n)) = some payload :=
    (σ.lookup_eq_some_iff _ _).mpr (List.mem_cons_self ..)
  have hlk_out : ∀ k : Fin n, σ.lookup (ρ.onBase (netOutTpl k)) =
      some (if k = i then Term.var (.reader nextOut) else Term.var (.reader (outVar k))) := by
    intro k
    apply (σ.lookup_eq_some_iff _ _).mpr
    exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
  have hlk_in : ∀ k : Fin n, σ.lookup (inVar k) =
      some (if k = j then
        lfCons (lfMsg (lfAgentId q) (Term.var (.reader (ρ.onBase (netPayTpl n)))))
          (Term.var (.reader (ρ.onBase (netInTpl k))))
      else Term.var (.reader (ρ.onBase (netInTpl k)))) := by
    intro k
    apply (σ.lookup_eq_some_iff _ _).mpr
    exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
  have hdom_mem : ∀ x, x ∈ σ.dom →
      x = ρ.onBase (netPayTpl n) ∨ (∃ k : Fin n, x = ρ.onBase (netOutTpl k)) ∨
      (∃ k : Fin n, x = inVar k) := by
    intro x hx
    rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hx
    rcases hx with ⟨⟨x, t⟩, hmem, rfl⟩
    simp only [σ, bs, payBind, outBinds, inBinds, List.mem_cons, List.mem_append,
      List.mem_map] at hmem
    rcases hmem with h1 | ⟨k, _, h2⟩ | ⟨k, _, h3⟩
    · exact Or.inl (Prod.mk.inj h1).1
    · exact Or.inr (Or.inl ⟨k, (Prod.mk.inj h2).1.symm⟩)
    · exact Or.inr (Or.inr ⟨k, (Prod.mk.inj h3).1.symm⟩)
  have hpay_subst_id : payload.subst σ.toFun = payload := by
    conv_rhs => rw [← subst_id_term payload]
    apply subst_congr_term
    intro v hv
    cases v with
    | reader _ => rfl
    | writer y =>
      apply WriterSubst.toFun_writer_of_not_mem
      intro hy
      have hsub_pay := hjoint_so
      rw [List.flatMap_cons, List.cons_append, List.nodup_cons] at hsub_pay
      rcases hdom_mem y hy with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact hsub_pay.1 (List.mem_append_left _ hv)
      · exact (List.nodup_append.mp hsub_pay.2).2.2 _ hv _
          (List.mem_flatMap.mpr ⟨(ρ.onBase (netOutTpl k), _),
            List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩),
            List.mem_cons_self ..⟩) rfl
      · exact (List.nodup_append.mp hsub_pay.2).2.2 _ hv _
          (List.mem_flatMap.mpr ⟨(inVar k, _),
            List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩),
            List.mem_cons_self ..⟩) rfl
  refine ⟨σ, (isWriterMGU_iff _ _ _).mpr ⟨?_, ?_⟩, hlk_out, hlk_in, hlk_pay, hdom_mem⟩
  · simp only [coldcallValClause_head, Clause.relabel_head, relabel_networkAtom, subst_networkAtom]
    congr 1
    · funext k
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte, relabel_lfCons, relabel_lfMsg, relabel_lfAgentId,
          subst_lfCons, subst_lfMsg, subst_lfAgentId, Term.relabel, Term.subst,
          ρ.apply_writer, WriterSubst.toFun_reader, hpay_subst_id]
        rw [WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff _ _).mp hlk_pay),
          WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff _ _).mp (hlk_out k))]
        simp
      · simp only [hki, ↓reduceIte, Term.relabel, Term.subst, ρ.apply_writer,
          WriterSubst.toFun_reader]
        rw [WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff _ _).mp (hlk_out k))]
        simp [hki]
    · funext k
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, relabel_lfCons, relabel_lfMsg, relabel_lfAgentId,
          subst_lfCons, subst_lfMsg, subst_lfAgentId, Term.relabel, Term.subst,
          ρ.apply_reader, WriterSubst.toFun_reader]
        rw [WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff _ _).mp (hlk_in k))]
        simp [q]
      · simp only [hkj, ↓reduceIte, Term.relabel, Term.subst, ρ.apply_reader,
          WriterSubst.toFun_reader]
        rw [WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff _ _).mp (hlk_in k))]
        simp [hkj]
  · intro τ hτ
    rw [moreGeneralWriterSubst_iff]
    refine ⟨τ, fun v => ?_⟩
    simp only [coldcallValClause_head, Clause.relabel_head, relabel_networkAtom,
      subst_networkAtom] at hτ
    have harg := networkAtom_inj hτ
    cases v with
    | reader _ => rfl
    | writer x =>
      by_cases hx : x ∈ σ.dom
      · rcases hdom_mem x hx with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff _ _).mp hlk_pay)]
          have h2i := (harg i).1
          simp only [↓reduceIte, relabel_lfCons, relabel_lfMsg,
            relabel_lfAgentId, subst_lfCons, subst_lfMsg, subst_lfAgentId, Term.relabel,
            Term.subst, ρ.apply_writer] at h2i
          exact (lfMsg_inj (lfCons_inj h2i).1).2
        · rw [WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff _ _).mp (hlk_out k))]
          have h2k := (harg k).1
          by_cases hki : k = i
          · subst hki
            simp only [↓reduceIte, relabel_lfCons, relabel_lfMsg,
              relabel_lfAgentId, subst_lfCons, subst_lfMsg, subst_lfAgentId, Term.relabel,
              Term.subst, ρ.apply_writer, WriterSubst.toFun_reader] at h2k ⊢
            exact (lfCons_inj h2k).2
          · simp only [hki, ↓reduceIte, Term.relabel, Term.subst,
              ρ.apply_writer, WriterSubst.toFun_reader] at h2k ⊢
            exact h2k
        · rw [WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff _ _).mp (hlk_in k))]
          have h2k1 := (harg k).2
          by_cases hkj : k = j
          · subst hkj
            simp only [↓reduceIte, relabel_lfCons, relabel_lfMsg,
              relabel_lfAgentId, subst_lfCons, subst_lfMsg, subst_lfAgentId, Term.relabel,
              Term.subst, ρ.apply_reader, WriterSubst.toFun_reader] at h2k1 ⊢
            exact h2k1.symm
          · simp only [hkj, ↓reduceIte, Term.relabel, Term.subst,
              ρ.apply_reader, WriterSubst.toFun_reader] at h2k1 ⊢
            exact h2k1.symm
      · rw [WriterSubst.toFun_writer_of_not_mem hx]; rfl

/-- Exact MGU construction for `coldcallWriterClause enum i j` on a `network` goal with a
**bare-writer** payload `Term.var (.writer w)`. -/
theorem coldcallWriterClause_isWriterMGU [DecidableEq Ag] [DecidableEq V]
    (enum : Fin n ≃ P) (i j : Fin n)
    (outVar inVar : Fin n → LiftedVar Ag V)
    (w nextOut : LiftedVar Ag V)
    (ρ : GLPRenaming (LiftedVar Ag V))
    (goal : Atom (LiftedLang Ag AppFn AppRel n) (GLPVar (LiftedVar Ag V)))
    (hgoal : goal = networkAtom
      (fun k => if k = i then lfCons (lfMsg (lfAgentId (enum j).1) (Term.var (.writer w)))
        (Term.var (.reader nextOut)) else Term.var (.reader (outVar k)))
      (fun k => Term.var (.writer (inVar k))))
    (hso_goal : goal.vars.Nodup)
    (hapart : VarsApart ((coldcallWriterClause (AppFn := AppFn) (AppRel := AppRel) enum i j).relabel
      ρ.apply).vars goal.vars) :
    ∃ (σ : WriterSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)),
      IsWriterMGU goal ((coldcallWriterClause (AppFn := AppFn) (AppRel := AppRel) enum i j).relabel
        ρ.apply).head σ ∧
      (∀ k : Fin n, σ.lookup (ρ.onBase (netOutTpl k)) =
        some (if k = i then Term.var (.reader nextOut) else Term.var (.reader (outVar k)))) ∧
      (∀ k : Fin n, σ.lookup (inVar k) =
        some (if k = j then
          lfCons (lfMsg (lfAgentId (enum j).1) (Term.var (.writer (ρ.onBase (netPayTpl n)))))
            (Term.var (.reader (ρ.onBase (netInTpl k))))
        else Term.var (.reader (ρ.onBase (netInTpl k))))) ∧
      σ.lookup w = some (Term.var (.reader (ρ.onBase (netPayTpl n)))) ∧
      (∀ x, x ∈ σ.dom →
        x = w ∨
        (∃ k : Fin n, x = ρ.onBase (netOutTpl k)) ∨
        (∃ k : Fin n, x = inVar k)) := by
  subst hgoal
  let q := (enum j).1
  let outBinds :
      List (LiftedVar Ag V × (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V))) :=
    (List.finRange n).map (fun k =>
      (ρ.onBase (netOutTpl k),
        if k = i then Term.var (.reader nextOut) else Term.var (.reader (outVar k))))
  let inBinds :
      List (LiftedVar Ag V × (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V))) :=
    (List.finRange n).map (fun k =>
      (inVar k,
        if k = j then
          lfCons (lfMsg (lfAgentId q) (Term.var (.writer (ρ.onBase (netPayTpl n)))))
            (Term.var (.reader (ρ.onBase (netInTpl k))))
        else Term.var (.reader (ρ.onBase (netInTpl k)))))
  let payBind :
      LiftedVar Ag V × (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V)) :=
    (w, Term.var (.reader (ρ.onBase (netPayTpl n))))
  let bs := payBind :: (outBinds ++ inBinds)
  have hhead'_nd :
      (((coldcallWriterClause (AppFn := AppFn) (AppRel := AppRel) enum i j).relabel
        ρ.apply).head.vars).Nodup := by
    have hsrsw := ρ.clause_srsw
      (coldcallWriterClause_srsw (AppFn := AppFn) (AppRel := AppRel) (V := V) enum i j)
    exact (List.nodup_append.mp ((Clause.satisfiesSO_iff _).mp hsrsw.so)).1
  have hdisj_clause_goal := (varsApart_iff _ _).mp hapart
  have hjoint_so : (bs.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).Nodup := by
    let outGoalVars := (List.finRange n).map (fun k =>
      if k = i then GLPVar.reader nextOut else GLPVar.reader (outVar k))
    let inGoalVars := (List.finRange n).map (fun k => GLPVar.writer (inVar k))
    let outHeadVars := (List.finRange n).map (fun k => GLPVar.writer (ρ.onBase (netOutTpl k)))
    let inHeadVars := (List.finRange n).flatMap (fun k =>
      if k = j then [GLPVar.writer (ρ.onBase (netPayTpl n)), GLPVar.reader (ρ.onBase (netInTpl k))]
      else [GLPVar.reader (ρ.onBase (netInTpl k))])
    have hgoal_in_flat : ∀ (k : Fin n),
        termVars (L := LiftedLang Ag AppFn AppRel n)
          (if k = i then Term.var (.reader nextOut) else Term.var (.reader (outVar k))) =
          [if k = i then GLPVar.reader nextOut else GLPVar.reader (outVar k)] := by
      intro k; by_cases hki : k = i <;> simp [hki, termVars_var]
    have hin_rhs_flat : ∀ (k : Fin n),
        termVars (L := LiftedLang Ag AppFn AppRel n) (if k = j then
          lfCons (lfMsg (lfAgentId q) (Term.var (.writer (ρ.onBase (netPayTpl n)))))
            (Term.var (.reader (ρ.onBase (netInTpl k))))
        else Term.var (.reader (ρ.onBase (netInTpl k)))) =
          if k = j then
            [GLPVar.writer (ρ.onBase (netPayTpl n)), GLPVar.reader (ρ.onBase (netInTpl k))]
          else [GLPVar.reader (ρ.onBase (netInTpl k))] := by
      intro k; by_cases hkj : k = j <;>
        simp [hkj, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]
    have hbs_perm :
        (bs.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).Perm
          ((GLPVar.writer w :: (outGoalVars ++ inGoalVars)) ++
           (GLPVar.reader (ρ.onBase (netPayTpl n)) :: (outHeadVars ++ inHeadVars))) := by
      have hout_flat : outBinds.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2) =
          (List.finRange n).flatMap (fun k =>
            [GLPVar.writer (ρ.onBase (netOutTpl k))] ++
            [if k = i then GLPVar.reader nextOut else GLPVar.reader (outVar k)]) := by
        simp only [outBinds, List.flatMap_map]
        exact congrArg (fun g => (List.finRange n).flatMap g)
          (funext fun k => by simp [hgoal_in_flat])
      have hin_flat : inBinds.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2) =
          (List.finRange n).flatMap (fun k =>
            [GLPVar.writer (inVar k)] ++
            (if k = j then
              [GLPVar.writer (ρ.onBase (netPayTpl n)), GLPVar.reader (ρ.onBase (netInTpl k))]
            else [GLPVar.reader (ρ.onBase (netInTpl k))])) := by
        simp only [inBinds, List.flatMap_map]
        exact congrArg (fun g => (List.finRange n).flatMap g)
          (funext fun k => by simp [hin_rhs_flat])
      have hout_p : (outBinds.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).Perm
          (outHeadVars ++ outGoalVars) := by
        rw [hout_flat]
        simpa [outHeadVars, outGoalVars, flatMap_singleton_apply] using
          perm_flatMap_append_pair (List.finRange n)
            (fun k => [GLPVar.writer (ρ.onBase (netOutTpl k))])
            (fun k => [if k = i then GLPVar.reader nextOut else GLPVar.reader (outVar k)])
      have hin_p : (inBinds.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).Perm
          (inGoalVars ++ inHeadVars) := by
        rw [hin_flat]
        simpa [inGoalVars, inHeadVars, flatMap_singleton_apply] using
          perm_flatMap_append_pair (List.finRange n)
            (fun k => [GLPVar.writer (inVar k)])
            (fun k => if k = j then
              [GLPVar.writer (ρ.onBase (netPayTpl n)), GLPVar.reader (ρ.onBase (netInTpl k))]
            else [GLPVar.reader (ρ.onBase (netInTpl k))])
      have h1 : (bs.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).Perm
          (GLPVar.writer w :: GLPVar.reader (ρ.onBase (netPayTpl n)) ::
            ((outHeadVars ++ outGoalVars) ++ (inGoalVars ++ inHeadVars))) := by
        simp only [bs, payBind, List.flatMap_cons, List.flatMap_append, termVars_var,
          List.cons_append, List.nil_append]
        exact List.Perm.cons _ (List.Perm.cons _ (hout_p.append hin_p))
      refine h1.trans ?_
      simp only [List.cons_append]
      apply List.Perm.cons
      have ha : ((outHeadVars ++ outGoalVars) ++ (inGoalVars ++ inHeadVars)).Perm
          ((outGoalVars ++ inGoalVars) ++ (outHeadVars ++ inHeadVars)) := by
        have := (List.perm_append_comm (l₁ := outHeadVars) (l₂ := outGoalVars)).append_right
          (inGoalVars ++ inHeadVars)
        refine this.trans ?_
        simp only [List.append_assoc]
        apply List.Perm.append_left
        exact List.perm_append_comm_assoc _ _ _
      exact (List.Perm.cons _ ha).trans List.perm_middle.symm
    have hgoal_perm :
        (networkAtom (AppFn := AppFn) (AppRel := AppRel)
          (fun k => if k = i then lfCons (lfMsg (lfAgentId (enum j).1) (Term.var (.writer w)))
            (Term.var (.reader nextOut)) else Term.var (.reader (outVar k)))
          (fun k => Term.var (.writer (inVar k)))).vars.Perm
          (GLPVar.writer w :: (outGoalVars ++ inGoalVars)) := by
      let f : Fin (2 * n) → List (GLPVar (LiftedVar Ag V)) := fun idx =>
        termVars ((networkAtom (AppFn := AppFn) (AppRel := AppRel)
          (fun k => if k = i then lfCons (lfMsg (lfAgentId (enum j).1) (Term.var (GLPVar.writer w)))
            (Term.var (GLPVar.reader nextOut)) else Term.var (GLPVar.reader (outVar k)))
          (fun k => Term.var (GLPVar.writer (inVar k)))).args idx)
      have hp := perm_fin2n_split f
      have heven : (List.finRange n).flatMap (fun k => f ⟨2 * k.1, by omega⟩) =
          (List.finRange n).flatMap (fun k =>
            (if k = i then [GLPVar.writer w] else []) ++
            [if k = i then GLPVar.reader nextOut else GLPVar.reader (outVar k)]) := by
        refine congrArg (fun g => (List.finRange n).flatMap g) (funext fun k => ?_)
        simp only [f, networkAtom_args, networkArgs_even]
        by_cases hki : k = i <;>
          simp [hki, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]
      have hodd :
          (List.finRange n).flatMap (fun k => f ⟨2 * k.1 + 1, by omega⟩) =
          inGoalVars := by
        simp [f, networkAtom_args, networkArgs_odd, termVars_var, inGoalVars,
          flatMap_singleton_apply]
      refine hp.trans ?_
      rw [heven, hodd]
      have hz := perm_flatMap_append_pair (List.finRange n)
        (fun k => if k = i then [GLPVar.writer w] else [])
        (fun k => [if k = i then GLPVar.reader nextOut else GLPVar.reader (outVar k)])
      rw [flatMap_finRange_ite i ([GLPVar.writer w])] at hz
      have hz' : ((List.finRange n).flatMap (fun k =>
          (if k = i then [GLPVar.writer w] else []) ++
          [if k = i then GLPVar.reader nextOut else GLPVar.reader (outVar k)])).Perm
          (GLPVar.writer w :: outGoalVars) := by
        simpa [outGoalVars, flatMap_singleton_apply] using hz
      exact hz'.append_right inGoalVars
    have hhead_perm :
        (((coldcallWriterClause (AppFn := AppFn) (AppRel := AppRel) enum i j).relabel
          ρ.apply).head.vars).Perm
        (GLPVar.reader (ρ.onBase (netPayTpl n)) :: (outHeadVars ++ inHeadVars)) := by
      rw [Clause.relabel_head, coldcallWriterClause_head, relabel_networkAtom]
      let outF : Fin n → (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V)) :=
        fun k => (if k = i then lfCons (lfMsg (lfAgentId (enum j).1)
          (Term.var (.reader (netPayTpl n)))) (Term.var (.writer (netOutTpl k)))
          else Term.var (.writer (netOutTpl k))).relabel ρ.apply
      let inF : Fin n → (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V)) :=
        fun k => (if k = j then lfCons (lfMsg (lfAgentId (enum j).1)
          (Term.var (.writer (netPayTpl n)))) (Term.var (.reader (netInTpl k)))
          else Term.var (.reader (netInTpl k))).relabel ρ.apply
      let f : Fin (2 * n) → List (GLPVar (LiftedVar Ag V)) := fun idx =>
        termVars ((networkAtom outF inF).args idx)
      have hp := perm_fin2n_split f
      have heven : (List.finRange n).flatMap (fun k => f ⟨2 * k.1, by omega⟩) =
          (List.finRange n).flatMap (fun k =>
            (if k = i then [GLPVar.reader (ρ.onBase (netPayTpl n))] else []) ++
            [GLPVar.writer (ρ.onBase (netOutTpl k))]) := by
        refine congrArg (fun g => (List.finRange n).flatMap g) (funext fun k => ?_)
        simp only [f, networkAtom_args, networkArgs_even, outF]
        by_cases hki : k = i
        · simp [hki, relabel_lfCons, relabel_lfMsg, relabel_lfAgentId, Term.relabel,
            termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var,
            ρ.apply_writer, ρ.apply_reader]
        · simp [hki, Term.relabel, termVars_var, ρ.apply_writer]
      have hodd : (List.finRange n).flatMap (fun k => f ⟨2 * k.1 + 1, by omega⟩) = inHeadVars := by
        simp only [inHeadVars]
        refine congrArg (fun g => (List.finRange n).flatMap g) (funext fun k => ?_)
        simp only [f, networkAtom_args, networkArgs_odd, inF]
        by_cases hkj : k = j
        · simp [hkj, relabel_lfCons, relabel_lfMsg, relabel_lfAgentId, Term.relabel,
            termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var,
            ρ.apply_writer, ρ.apply_reader]
        · simp [hkj, Term.relabel, termVars_var, ρ.apply_reader]
      refine hp.trans ?_
      rw [heven, hodd]
      have hz := perm_flatMap_append_pair (List.finRange n)
        (fun k => if k = i then [GLPVar.reader (ρ.onBase (netPayTpl n))] else [])
        (fun k => [GLPVar.writer (ρ.onBase (netOutTpl k))])
      rw [flatMap_finRange_ite i ([GLPVar.reader (ρ.onBase (netPayTpl n))])] at hz
      have hz' : ((List.finRange n).flatMap (fun k =>
          (if k = i then [GLPVar.reader (ρ.onBase (netPayTpl n))] else []) ++
          [GLPVar.writer (ρ.onBase (netOutTpl k))])).Perm
          (GLPVar.reader (ρ.onBase (netPayTpl n)) :: outHeadVars) := by
        simpa [outHeadVars, flatMap_singleton_apply] using hz
      exact hz'.append_right inHeadVars
    have hnd_both :
        ((networkAtom (AppFn := AppFn) (AppRel := AppRel)
          (fun k => if k = i then lfCons (lfMsg (lfAgentId (enum j).1) (Term.var (GLPVar.writer w)))
            (Term.var (GLPVar.reader nextOut)) else Term.var (GLPVar.reader (outVar k)))
          (fun k => Term.var (GLPVar.writer (inVar k)))).vars ++
          ((coldcallWriterClause (AppFn := AppFn) (AppRel := AppRel) enum i j).relabel
            ρ.apply).head.vars).Nodup := by
      rw [List.nodup_append]
      exact ⟨hso_goal, hhead'_nd, fun wv hw u hu hEq =>
        hdisj_clause_goal u (List.mem_append_left _ hu) wv hw (congrArg GLPVar.base hEq.symm)⟩
    exact (hbs_perm.trans (hgoal_perm.symm.append hhead_perm.symm)).nodup_iff.mpr hnd_both
  let σ : WriterSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) :=
    { bindings := bs
      not_writer := by
        intro p hp
        simp only [bs, payBind, outBinds, inBinds, List.mem_cons, List.mem_append,
          List.mem_map] at hp
        rcases hp with rfl | ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
        · rfl
        · by_cases hki : k = i <;> simp [hki]
        · by_cases hkj : k = j <;> simp [hkj]
      joint_so := hjoint_so }
  have hlk_w : σ.lookup w = some (Term.var (.reader (ρ.onBase (netPayTpl n)))) :=
    (σ.lookup_eq_some_iff _ _).mpr (List.mem_cons_self ..)
  have hlk_out : ∀ k : Fin n, σ.lookup (ρ.onBase (netOutTpl k)) =
      some (if k = i then Term.var (.reader nextOut) else Term.var (.reader (outVar k))) := by
    intro k
    apply (σ.lookup_eq_some_iff _ _).mpr
    exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
  have hlk_in : ∀ k : Fin n, σ.lookup (inVar k) =
      some (if k = j then
        lfCons (lfMsg (lfAgentId q) (Term.var (.writer (ρ.onBase (netPayTpl n)))))
          (Term.var (.reader (ρ.onBase (netInTpl k))))
      else Term.var (.reader (ρ.onBase (netInTpl k)))) := by
    intro k
    apply (σ.lookup_eq_some_iff _ _).mpr
    exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
  have hdom_mem : ∀ x, x ∈ σ.dom →
      x = w ∨ (∃ k : Fin n, x = ρ.onBase (netOutTpl k)) ∨
      (∃ k : Fin n, x = inVar k) := by
    intro x hx
    rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hx
    rcases hx with ⟨⟨x, t⟩, hmem, rfl⟩
    simp only [σ, bs, payBind, outBinds, inBinds, List.mem_cons, List.mem_append,
      List.mem_map] at hmem
    rcases hmem with h1 | ⟨k, _, h2⟩ | ⟨k, _, h3⟩
    · exact Or.inl (Prod.mk.inj h1).1
    · exact Or.inr (Or.inl ⟨k, (Prod.mk.inj h2).1.symm⟩)
    · exact Or.inr (Or.inr ⟨k, (Prod.mk.inj h3).1.symm⟩)
  have hpay_not_dom : ρ.onBase (netPayTpl n) ∉ σ.dom := by
    intro hmem
    have hp_in_rhs : GLPVar.writer (ρ.onBase (netPayTpl n)) ∈
        inBinds.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2) := by
      refine List.mem_flatMap.mpr ⟨(inVar j, _), List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩,
        List.mem_cons_of_mem _ ?_⟩
      simp [termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]
    have hsub := hjoint_so
    rw [List.flatMap_cons, List.flatMap_append, List.cons_append, List.nodup_cons] at hsub
    rcases hdom_mem _ hmem with h1 | ⟨k, h2⟩ | ⟨k, h3⟩
    · apply hsub.1
      refine List.mem_append_right _ (List.mem_append_right _ ?_)
      change GLPVar.writer w ∈ _
      rwa [← h1]
    · have := ρ.injective h2
      simp only [netPayTpl_eq_inr, netOutTpl_eq_inr, Sum.inr.injEq] at this; omega
    · have hin_in : GLPVar.writer (inVar k) ∈ (networkAtom (AppFn := AppFn) (AppRel := AppRel)
          (fun k => if k = i then lfCons (lfMsg (lfAgentId (enum j).1) (Term.var (.writer w)))
            (Term.var (.reader nextOut)) else Term.var (.reader (outVar k)))
          (fun k => Term.var (.writer (inVar k)))).vars :=
        (mem_networkAtom_vars_iff _ _ _).mpr (Or.inr ⟨k, by simp [termVars_var]⟩)
      have hp_in : GLPVar.writer (ρ.onBase (netPayTpl n)) ∈
          ((coldcallWriterClause (AppFn := AppFn) (AppRel := AppRel) (V := V) enum i j).relabel
            ρ.apply).vars := by
        rw [Clause.vars_relabel, List.mem_map]
        refine ⟨.writer (netPayTpl n), List.mem_append_left _ ?_, ρ.apply_writer _⟩
        rw [coldcallWriterClause_head]
        exact (mem_networkAtom_vars_iff _ _ _).mpr
          (Or.inr ⟨j, by simp [termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]⟩)
      exact hdisj_clause_goal _ hp_in _ hin_in h3
  refine ⟨σ, (isWriterMGU_iff _ _ _).mpr ⟨?_, ?_⟩, hlk_out, hlk_in, hlk_w, hdom_mem⟩
  · simp only [coldcallWriterClause_head, Clause.relabel_head, relabel_networkAtom,
      subst_networkAtom]
    congr 1
    · funext k
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte, relabel_lfCons, relabel_lfMsg, relabel_lfAgentId,
          subst_lfCons, subst_lfMsg, subst_lfAgentId, Term.relabel, Term.subst,
          ρ.apply_writer, ρ.apply_reader, WriterSubst.toFun_reader]
        rw [WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff _ _).mp hlk_w),
          WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff _ _).mp (hlk_out k))]
        simp
      · simp only [hki, ↓reduceIte, Term.relabel, Term.subst, ρ.apply_writer,
          WriterSubst.toFun_reader]
        rw [WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff _ _).mp (hlk_out k))]
        simp [hki]
    · funext k
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, relabel_lfCons, relabel_lfMsg, relabel_lfAgentId,
          subst_lfCons, subst_lfMsg, subst_lfAgentId, Term.relabel, Term.subst,
          ρ.apply_writer, ρ.apply_reader, WriterSubst.toFun_reader]
        rw [WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff _ _).mp (hlk_in k)),
          WriterSubst.toFun_writer_of_not_mem hpay_not_dom]
        simp [q]
      · simp only [hkj, ↓reduceIte, Term.relabel, Term.subst, ρ.apply_reader,
          WriterSubst.toFun_reader]
        rw [WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff _ _).mp (hlk_in k))]
        simp [hkj]
  · intro τ hτ
    rw [moreGeneralWriterSubst_iff]
    refine ⟨τ, fun v => ?_⟩
    simp only [coldcallWriterClause_head, Clause.relabel_head, relabel_networkAtom,
      subst_networkAtom] at hτ
    have harg := networkAtom_inj hτ
    cases v with
    | reader _ => rfl
    | writer x =>
      by_cases hx : x ∈ σ.dom
      · rcases hdom_mem x hx with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff _ _).mp hlk_w)]
          have h2i := (harg i).1
          simp only [↓reduceIte, relabel_lfCons, relabel_lfMsg,
            relabel_lfAgentId, subst_lfCons, subst_lfMsg, subst_lfAgentId, Term.relabel,
            Term.subst, ρ.apply_reader, WriterSubst.toFun_reader] at h2i ⊢
          exact (lfMsg_inj (lfCons_inj h2i).1).2.symm
        · rw [WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff _ _).mp (hlk_out k))]
          have h2k := (harg k).1
          by_cases hki : k = i
          · subst hki
            simp only [↓reduceIte, relabel_lfCons, relabel_lfMsg,
              relabel_lfAgentId, subst_lfCons, subst_lfMsg, subst_lfAgentId, Term.relabel,
              Term.subst, ρ.apply_writer, WriterSubst.toFun_reader] at h2k ⊢
            exact (lfCons_inj h2k).2
          · simp only [hki, ↓reduceIte, Term.relabel, Term.subst,
              ρ.apply_writer, WriterSubst.toFun_reader] at h2k ⊢
            exact h2k
        · rw [WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff _ _).mp (hlk_in k))]
          have h2k1 := (harg k).2
          by_cases hkj : k = j
          · subst hkj
            simp only [↓reduceIte, relabel_lfCons, relabel_lfMsg,
              relabel_lfAgentId, subst_lfCons, subst_lfMsg, subst_lfAgentId, Term.relabel,
              Term.subst, ρ.apply_writer, ρ.apply_reader, WriterSubst.toFun_reader] at h2k1 ⊢
            exact h2k1.symm
          · simp only [hkj, ↓reduceIte, Term.relabel, Term.subst,
              ρ.apply_reader, WriterSubst.toFun_reader] at h2k1 ⊢
            exact h2k1.symm
      · rw [WriterSubst.toFun_writer_of_not_mem hx]; rfl

end NetworkMGUs

end Papers.arxiv_2607_21189
