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

import Mathlib.Tactic.Basic

/-!
# Asynchronous-Union cGLP and Term-Resolution Replay

This module defines `AsyncCGLPRun`, the asynchronous-union variant of cGLP in which Reduce
accumulates bindings via disjoint union `σ' = σ ∪ σ̂?` (rather than eagerly rewriting previously
stored bindings via `σ ∘ σ̂?`), while preserving identical goal updates, writer MGUs, first-clause
priority, Communicate steps, and properness.

We establish:
- `asyncCGLP_resource_inv` and `asyncCGLP_so_preservation`: exact SO preservation and global
  resource-linearity invariant for proper `AsyncCGLPRun`s.
- `asyncCGLP_computation_is_deduction`: logical-consequence deduction (`LogicalConsequenceUniv`)
  across all model universes.
- `ResolvesTo` and `AsyncCGLPRun.replayResolvesTo`: finite single-reader resolution chains and
  their replay as exact sequences of `AsyncCGLP` Communicate steps (used in `MaGLPDeduction.lean`
  to simulate arbitrary proper maGLP runs including local `σ_p ∘ σ̂?` and `network` Cold-calls).
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v w z

section AsyncCGLPDef

variable {L : Language.{u, v}} {V : Type w} {Id : Type z}

/-- Left-biased union of two reader substitutions (`σ ∪ τ`): preserves all existing bindings of
`σ` and adds bindings of `τ` on variables outside `dom(σ)`. -/
def ReaderSubst.union (σ τ : ReaderSubst L V) : ReaderSubst L V where
  map := fun x =>
    match σ.map x with
    | some t => some t
    | none => τ.map x
  not_writer := by
    intro x s h
    cases hm : σ.map x with
    | some t =>
      simp only [hm, Option.some.injEq] at h
      subst h
      exact σ.not_writer x t hm
    | none =>
      simp only [hm] at h
      exact τ.not_writer x s h

theorem ReaderSubst.union_map_of_some {σ τ : ReaderSubst L V} {x : V}
    {t : L.Term (GLPVar V)} (h : σ.map x = some t) :
    (σ.union τ).map x = some t := by
  simp [ReaderSubst.union, h]

theorem ReaderSubst.union_map_of_none {σ τ : ReaderSubst L V} {x : V}
    (h : σ.map x = none) :
    (σ.union τ).map x = τ.map x := by
  simp [ReaderSubst.union, h]

/-- Pointwise extension preorder on reader substitutions (`σ ⊆ τ`). -/
@[expose] def ReaderSubst.SubMap (σ τ : ReaderSubst L V) : Prop :=
  ∀ x t, σ.map x = some t → τ.map x = some t

theorem ReaderSubst.subMap_refl (σ : ReaderSubst L V) : σ.SubMap σ :=
  fun _ _ h => h

theorem ReaderSubst.subMap_trans {σ₁ σ₂ σ₃ : ReaderSubst L V}
    (h₁ : σ₁.SubMap σ₂) (h₂ : σ₂.SubMap σ₃) : σ₁.SubMap σ₃ :=
  fun x t hx => h₂ x t (h₁ x t hx)

theorem ReaderSubst.subMap_union_left (σ τ : ReaderSubst L V) : σ.SubMap (σ.union τ) :=
  fun _ _ h => ReaderSubst.union_map_of_some h

/-- A single asynchronous-union cGLP Reduce step `(G, σ) → (G', σ ∪ σ̂?)` preserving exact writer
MGU, first-clause priority, and goal-identity tracking. -/
structure AsyncCGLPReduceData [DecidableEq V]
    (P : GLPProgram L V) (r r' : Resolvent L V Id) : Type (max u v w z) where
  /-- Index of the reduced unit goal in `r.goals`. -/
  goalIdx : ℕ
  /-- The reduced unit goal. -/
  goal : IdAtom L V Id
  /-- `goal` sits at `goalIdx` in `r.goals`. -/
  goal_mem : r.goals[goalIdx]? = some goal
  /-- Index of the selected clause in `P.clauses`. -/
  clauseIdx : ℕ
  /-- The selected clause. -/
  clause : Clause L (GLPVar V)
  /-- `clause` sits at `clauseIdx` in `P.clauses`. -/
  clause_mem : P.clauses[clauseIdx]? = some clause
  /-- Fresh variable renaming applied to `clause`. -/
  rename : GLPRenaming V
  /-- Renamed clause is standardized apart from `goal.atom`. -/
  apart_goal : VarsApart (clause.relabel rename.apply).vars goal.atom.vars
  /-- Writer MGU of `goal.atom` and the renamed clause head. -/
  mgu : WriterSubst L V
  /-- `mgu` is a writer MGU of `goal.atom` and `(clause.relabel rename.apply).head`. -/
  is_mgu : IsWriterMGU goal.atom (clause.relabel rename.apply).head mgu
  /-- First-clause priority (Definition 2.11(3a)): no earlier clause in `P` can reduce `goal`. -/
  first_clause : ∀ j < clauseIdx, ∀ c', P.clauses[j]? = some c' → ¬ CanReduceWith goal.atom c'
  /-- Fresh identifiers assigned to the spawned body goals. -/
  bodyIds : List Id
  /-- Number of fresh identifiers matches the body length. -/
  bodyIds_len : bodyIds.length = (clause.relabel rename.apply).body.length
  /-- Spawned identifiers are distinct. -/
  bodyIds_nodup : bodyIds.Nodup
  /-- Spawned identifiers are disjoint from existing goal identifiers. -/
  bodyIds_fresh : bodyIds.Disjoint (idGoalIds r.goals)
  /-- Resulting goals `G' = (G \ {A} ∪ B) σ̂`. -/
  goals_eq : r'.goals =
    substIdGoal
      (listRemoveAt r.goals goalIdx ++
        (bodyIds.zipWith IdAtom.mk (clause.relabel rename.apply).body))
      mgu.toFun
  /-- Resulting readers substitution `σ' = σ ∪ σ̂?`. -/
  subst_eq : r'.subst = r.subst.union (ReaderSubst.ofWriterSubst mgu)

/-- A witnessed asynchronous-union cGLP step (either Reduce or Communicate). -/
inductive AsyncCGLPStepData [DecidableEq V]
    (P : GLPProgram L V) (r r' : Resolvent L V Id) : Type (max u v w z)
  | reduce (d : AsyncCGLPReduceData P r r')
  | comm (d : CGLPCommData r r')

/-- A finite asynchronous-union cGLP run `(G₀, ∅) → ⋯ → (Gₙ, σₙ)`. -/
inductive AsyncCGLPRun [DecidableEq V]
    (P : GLPProgram L V) (g₀ : IdGoal L V Id) :
    Resolvent L V Id → Type (max u v w z)
  | nil : AsyncCGLPRun P g₀ ⟨g₀, ReaderSubst.empty⟩
  | snoc {r r' : Resolvent L V Id} :
      AsyncCGLPRun P g₀ r → AsyncCGLPStepData P r r' → AsyncCGLPRun P g₀ r'

namespace AsyncCGLPRun

variable [DecidableEq V] {P : GLPProgram L V} {g₀ : IdGoal L V Id}

/-- Number of steps in a finite `AsyncCGLPRun`. -/
@[expose] def length : {r : Resolvent L V Id} → AsyncCGLPRun P g₀ r → ℕ
  | _, nil => 0
  | _, snoc prev _ => prev.length + 1

/-- The `i`-th resolvent along a finite `AsyncCGLPRun` (`0 ≤ i ≤ length`). -/
@[expose] def resolventAt : {r : Resolvent L V Id} → (run : AsyncCGLPRun P g₀ r) →
    (i : ℕ) → i ≤ run.length → Resolvent L V Id
  | _, nil, _, _ => ⟨g₀, ReaderSubst.empty⟩
  | r', snoc prev _, i, _hi =>
    if h : i ≤ prev.length then prev.resolventAt i h else r'

theorem resolventAt_last {r : Resolvent L V Id} (run : AsyncCGLPRun P g₀ r) :
    run.resolventAt run.length (le_refl _) = r := by
  cases run with
  | nil => rfl
  | snoc prev _ =>
    simp only [length, resolventAt, Nat.not_succ_le_self, ↓reduceDIte]

/-- All variable occurrences introduced in `g₀` or any clause renamed along `run`. -/
@[expose] def usedVars : {r : Resolvent L V Id} → AsyncCGLPRun P g₀ r → List (GLPVar V)
  | _, nil => idGoalVars g₀
  | _, snoc prev (.reduce d) => prev.usedVars ++ (d.clause.relabel d.rename.apply).vars
  | _, snoc prev (.comm _) => prev.usedVars

/-- Properness of an `AsyncCGLPRun`: every Reduce step standardizes its clause apart from all
previously used variables and from all existing goal variables. -/
def IsProper : {r : Resolvent L V Id} → AsyncCGLPRun P g₀ r → Prop
  | _, nil => True
  | _, @snoc _ _ _ _ _ _ r _ prev (.reduce d) =>
      prev.IsProper ∧
      VarsApart (d.clause.relabel d.rename.apply).vars prev.usedVars ∧
      VarsApart (d.clause.relabel d.rename.apply).vars (idGoalVars r.goals)
  | _, snoc prev (.comm _) => prev.IsProper

theorem isProper_nil : (AsyncCGLPRun.nil (P := P) (g₀ := g₀)).IsProper := trivial

theorem isProper_snoc_comm_iff {r r' : Resolvent L V Id}
    (prev : AsyncCGLPRun P g₀ r) (d : CGLPCommData r r') :
    (AsyncCGLPRun.snoc prev (.comm d)).IsProper ↔ prev.IsProper := Iff.rfl

theorem isProper_snoc_reduce_iff {r r' : Resolvent L V Id}
    (prev : AsyncCGLPRun P g₀ r) (d : AsyncCGLPReduceData P r r') :
    (AsyncCGLPRun.snoc prev (.reduce d)).IsProper ↔
      prev.IsProper ∧
      VarsApart (d.clause.relabel d.rename.apply).vars prev.usedVars ∧
      VarsApart (d.clause.relabel d.rename.apply).vars (idGoalVars r.goals) := Iff.rfl

end AsyncCGLPRun

end AsyncCGLPDef

section AsyncResourceInv

variable {L : Language.{u, v}} {V : Type w} {Id : Type z}

private theorem perm_flatMap {α β : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) (f : α → List β) :
    (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => simpa only [List.flatMap_cons] using ih.append_left (f x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem list_nodup_flatMap_subst_single [DecidableEq V]
    {x : V} {t : L.Term (GLPVar V)} (hnot : isWriterTerm t = false)
    {vs : List (GLPVar V)} (hocc : GLPVar.reader x ∈ vs)
    (hnd : (vs ++ termVars t).Nodup) :
    (vs.flatMap (fun v => termVars ((ReaderSubst.single x t hnot).toFun v))).Nodup := by
  have hnd_vs : vs.Nodup := (List.nodup_append.mp hnd).1
  have hnd_t : (termVars t).Nodup := (List.nodup_append.mp hnd).2.1
  have hdisj : ∀ a ∈ vs, ∀ b ∈ termVars t, a ≠ b := (List.nodup_append.mp hnd).2.2
  induction vs with
  | nil => cases hocc
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd_vs
    rw [List.flatMap_cons]
    by_cases hhd : hd = GLPVar.reader x
    · subst hhd
      rw [ReaderSubst.toFun_single_reader_self]
      have htl_id :
          tl.flatMap (fun v => termVars ((ReaderSubst.single x t hnot).toFun v)) = tl := by
        have hnotmem : GLPVar.reader x ∉ tl := hnd_vs.1
        clear ih hocc hnd hnd_t hdisj hnd_vs
        induction tl with
        | nil => rfl
        | cons u us ihu =>
          rw [List.mem_cons, not_or] at hnotmem
          rw [List.flatMap_cons, ihu hnotmem.2]
          cases u with
          | writer y => rfl
          | reader y =>
            have hne : y ≠ x := fun h => hnotmem.1 (by rw [h])
            rw [ReaderSubst.toFun_single_reader_of_ne hne]; rfl
      rw [htl_id, List.nodup_append]
      exact ⟨hnd_t, hnd_vs.2, fun a ha b hb hEq =>
        hdisj b (List.mem_cons_of_mem _ hb) a ha hEq.symm⟩
    · have hocc_tl : GLPVar.reader x ∈ tl := (List.mem_cons.mp hocc).resolve_left (Ne.symm hhd)
      have hhd_eq : termVars ((ReaderSubst.single x t hnot).toFun hd) = [hd] := by
        cases hd with
        | writer y => rfl
        | reader y =>
          have hne : y ≠ x := fun h => hhd (by rw [h])
          rw [ReaderSubst.toFun_single_reader_of_ne hne]; rfl
      rw [hhd_eq, List.singleton_append, List.nodup_cons]
      have hnd_sub : (tl ++ termVars t).Nodup :=
        hnd.sublist (List.Sublist.append (List.sublist_cons_self hd tl) (List.Sublist.refl _))
      refine ⟨?_, ih hocc_tl hnd_sub hnd_vs.2 (fun a ha => hdisj a (List.mem_cons_of_mem _ ha))⟩
      intro hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨u, hu, hhu⟩
      by_cases hux : u = GLPVar.reader x
      · subst hux
        rw [ReaderSubst.toFun_single_reader_self] at hhu
        exact hdisj hd (List.mem_cons_self ..) hd hhu rfl
      · have hu_eq : termVars ((ReaderSubst.single x t hnot).toFun u) = [u] := by
          cases u with
          | writer y => rfl
          | reader y =>
            have hne : y ≠ x := fun h => hux (by rw [h])
            rw [ReaderSubst.toFun_single_reader_of_ne hne]; rfl
        rw [hu_eq, List.mem_singleton] at hhu
        exact hnd_vs.1 (hhu ▸ hu)

private theorem subst_id_of_disj_dom [DecidableEq V]
    {g : IdGoal L V Id} {mgu : WriterSubst L V}
    (hdisj : ∀ x ∈ mgu.dom, GLPVar.writer x ∉ idGoalVars g) :
    substIdGoal g mgu.toFun = g := by
  induction g with
  | nil => rfl
  | cons a tl ih =>
    simp only [substIdGoal_cons, List.cons.injEq]
    constructor
    · cases a with
      | mk id at_ =>
        simp only [IdAtom.mk.injEq, true_and]
        conv_rhs => rw [← Atom.subst_id at_]
        apply Atom.subst_congr
        intro v hv
        cases v with
        | reader y => rfl
        | writer y =>
          apply WriterSubst.toFun_writer_of_not_mem
          intro hy
          exact hdisj y hy (List.mem_append_left _ hv)
    · apply ih
      intro x hx hmem
      exact hdisj x hx (List.mem_append_right _ hmem)

/-- Resource-linearity invariant for `AsyncCGLPRun`: tracks the list `live` of uncommunicated
bindings in `r.subst`, proving joint `Nodup` of `idGoalVars r.goals ++ live` RHSs, no bound
writer occurring anywhere live, every already-communicated reader absent from live variables,
and all live/bound variables accounted for in `run.usedVars`. -/
theorem asyncCGLP_resource_inv [DecidableEq V] {P : GLPProgram L V}
    {g₀ : IdGoal L V Id} {r : Resolvent L V Id}
    (hso : GoalSatisfiesSO (idGoalToGoal g₀))
    (run : AsyncCGLPRun P g₀ r) (hprop : run.IsProper) :
    ∃ live : List (V × L.Term (GLPVar V)),
      (live.map Prod.fst).Nodup ∧
      (∀ x t, (x, t) ∈ live → r.subst.map x = some t) ∧
      (idGoalVars r.goals ++ live.flatMap (fun p => termVars p.2)).Nodup ∧
      (∀ x t, r.subst.map x = some t →
        GLPVar.writer x ∉ idGoalVars r.goals ++ live.flatMap (fun p => termVars p.2)) ∧
      (∀ x t, r.subst.map x = some t → x ∉ live.map Prod.fst →
        GLPVar.reader x ∉ idGoalVars r.goals ++ live.flatMap (fun p => termVars p.2)) ∧
      (∀ v ∈ idGoalVars r.goals ++ live.flatMap (fun p => termVars p.2),
        ∃ u ∈ run.usedVars, u.base = v.base) ∧
      (∀ x t, r.subst.map x = some t → ∃ u ∈ run.usedVars, u.base = x) := by
  induction run with
  | nil =>
    refine ⟨[], List.nodup_nil, (fun _ _ h => nomatch h), ?_, ?_, ?_, ?_, ?_⟩
    · simpa [idGoalVars_eq_goalVars, goalSatisfiesSO_iff] using hso
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro v hv; simp only [List.flatMap_nil, List.append_nil] at hv
      exact ⟨v, hv, rfl⟩
    · intro _ _ h; cases h
  | @snoc r r' prev step ih =>
    cases step with
    | comm d =>
      have hprop_prev : prev.IsProper := (AsyncCGLPRun.isProper_snoc_comm_iff prev d).mp hprop
      obtain ⟨live, hlive_nd, hlive_mem, hjoint_nd, hno_writer, hno_comm_reader,
        hvars_used, hsubst_used⟩ := ih hprop_prev
      have hvar_in_goals : GLPVar.reader d.var ∈ idGoalVars r.goals :=
        List.mem_flatMap.mpr ⟨d.goal.atom,
          List.mem_map.mpr ⟨d.goal, List.mem_of_getElem? d.goal_mem, rfl⟩, d.mem_goal⟩
      have hvar_in_live_keys : d.var ∈ live.map Prod.fst := by
        by_contra hnot
        exact hno_comm_reader d.var d.term d.mem_subst hnot (List.mem_append_left _ hvar_in_goals)
      rw [List.mem_map] at hvar_in_live_keys
      rcases hvar_in_live_keys with ⟨⟨x₀, t₀⟩, hmem_live, hx₀⟩
      dsimp only at hx₀
      subst hx₀
      have ht₀ : t₀ = d.term := by
        have h1 := hlive_mem d.var t₀ hmem_live
        rw [d.mem_subst] at h1
        exact (Option.some.inj h1).symm
      subst ht₀
      obtain ⟨l₁, l₂, hlive_split⟩ := List.append_of_mem hmem_live
      let live' := l₁ ++ l₂
      have hperm_live : ((d.var, d.term) :: live').Perm live := by
        rw [hlive_split]
        exact List.perm_middle.symm
      have hlive'_nd : (live'.map Prod.fst).Nodup := by
        have h1 := (hperm_live.map Prod.fst).symm.nodup_iff.mp hlive_nd
        exact (List.nodup_cons.mp h1).2
      have hperm_flat :
          (idGoalVars r.goals ++ (termVars d.term ++ live'.flatMap (fun p => termVars p.2))).Perm
          (idGoalVars r.goals ++ live.flatMap (fun p => termVars p.2)) := by
        apply List.Perm.append_left
        have h1 : (((d.var, d.term) :: live').flatMap (fun p => termVars p.2)).Perm
            (live.flatMap (fun p => termVars p.2)) :=
          perm_flatMap hperm_live (fun p => termVars p.2)
        simpa [List.flatMap_cons] using h1
      have hnd_split : ((idGoalVars r.goals ++ live'.flatMap (fun p => termVars p.2)) ++
          termVars d.term).Nodup := by
        have hp : ((idGoalVars r.goals ++ live'.flatMap (fun p => termVars p.2)) ++
            termVars d.term).Perm
            (idGoalVars r.goals ++ (termVars d.term ++ live'.flatMap (fun p => termVars p.2))) := by
          rw [List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
        exact (hp.trans hperm_flat).nodup_iff.mpr hjoint_nd
      let sng := ReaderSubst.single d.var d.term (r.subst.not_writer d.var d.term d.mem_subst)
      have hgoals'_vars : idGoalVars r'.goals =
          (idGoalVars r.goals).flatMap (fun v => termVars (sng.toFun v)) := by
        rw [d.goals_eq, idGoalVars_subst]
      have hlive'_unchanged :
          (live'.flatMap (fun p => termVars p.2)).flatMap (fun v => termVars (sng.toFun v)) =
          live'.flatMap (fun p => termVars p.2) := by
        have hnot_in : GLPVar.reader d.var ∉ live'.flatMap (fun p => termVars p.2) := by
          have h1 := (List.nodup_append.mp (List.nodup_append.mp hnd_split).1).2.2
          exact fun hm => h1 _ hvar_in_goals _ hm rfl
        generalize live'.flatMap (fun p => termVars p.2) = xs at hnot_in ⊢
        induction xs with
        | nil => rfl
        | cons u us ihu =>
          rw [List.mem_cons, not_or] at hnot_in
          rw [List.flatMap_cons, ihu hnot_in.2]
          cases u with
          | writer y => rfl
          | reader y =>
            have hne : y ≠ d.var := fun h => hnot_in.1 (by rw [h])
            rw [ReaderSubst.toFun_single_reader_of_ne hne]; rfl
      have hjoint'_eq : idGoalVars r'.goals ++ live'.flatMap (fun p => termVars p.2) =
          (idGoalVars r.goals ++ live'.flatMap (fun p => termVars p.2)).flatMap
            (fun v => termVars (sng.toFun v)) := by
        rw [List.flatMap_append (xs := idGoalVars r.goals), hgoals'_vars, hlive'_unchanged]
      have hjoint'_nd : (idGoalVars r'.goals ++ live'.flatMap (fun p => termVars p.2)).Nodup := by
        rw [hjoint'_eq]
        exact list_nodup_flatMap_subst_single (r.subst.not_writer d.var d.term d.mem_subst)
          (List.mem_append_left _ hvar_in_goals) hnd_split
      have hjoint'_sub : ∀ v ∈ idGoalVars r'.goals ++ live'.flatMap (fun p => termVars p.2),
          v ∈ idGoalVars r.goals ++ live.flatMap (fun p => termVars p.2) := by
        intro v hv
        rw [hjoint'_eq, List.mem_flatMap] at hv
        rcases hv with ⟨u, hu, hvu⟩
        by_cases hux : u = GLPVar.reader d.var
        · subst hux
          rw [ReaderSubst.toFun_single_reader_self] at hvu
          exact hperm_flat.subset (List.mem_append_right _ (List.mem_append_left _ hvu))
        · have hu_eq : termVars (sng.toFun u) = [u] := by
            cases u with
            | writer y => rfl
            | reader y =>
              have hne : y ≠ d.var := fun h => hux (by rw [h])
              rw [ReaderSubst.toFun_single_reader_of_ne hne]; rfl
          rw [hu_eq, List.mem_singleton] at hvu
          subst hvu
          rcases List.mem_append.mp hu with h1 | h2
          · exact List.mem_append_left _ h1
          · exact hperm_flat.subset (List.mem_append_right _ (List.mem_append_right _ h2))
      have hvar_gone : GLPVar.reader d.var ∉
          idGoalVars r'.goals ++ live'.flatMap (fun p => termVars p.2) := by
        rw [hjoint'_eq, List.mem_flatMap]
        rintro ⟨u, hu, hvu⟩
        by_cases hux : u = GLPVar.reader d.var
        · subst hux
          rw [ReaderSubst.toFun_single_reader_self] at hvu
          exact (List.nodup_append.mp hnd_split).2.2 _ (List.mem_append_left _ hvar_in_goals)
            _ hvu rfl
        · have hu_eq : termVars (sng.toFun u) = [u] := by
            cases u with
            | writer y => rfl
            | reader y =>
              have hne : y ≠ d.var := fun h => hux (by rw [h])
              rw [ReaderSubst.toFun_single_reader_of_ne hne]; rfl
          rw [hu_eq, List.mem_singleton] at hvu
          exact hux hvu.symm
      refine ⟨live', hlive'_nd, ?_, hjoint'_nd, ?_, ?_, ?_, ?_⟩
      · intro x t hx
        rw [d.subst_eq]
        exact hlive_mem x t (hperm_live.subset (List.mem_cons_of_mem _ hx))
      · intro x t hx hmem
        rw [d.subst_eq] at hx
        exact hno_writer x t hx (hjoint'_sub _ hmem)
      · intro x t hx hnot' hmem
        rw [d.subst_eq] at hx
        by_cases hxd : x = d.var
        · subst hxd; exact hvar_gone hmem
        · have hnot : x ∉ live.map Prod.fst := by
            intro hm
            have hm' := (hperm_live.map Prod.fst).symm.subset hm
            exact hnot' ((List.mem_cons.mp hm').resolve_left hxd)
          exact hno_comm_reader x t hx hnot (hjoint'_sub _ hmem)
      · intro v hv
        exact hvars_used v (hjoint'_sub v hv)
      · intro x t hx
        rw [d.subst_eq] at hx
        exact hsubst_used x t hx
    | reduce d =>
      rcases (AsyncCGLPRun.isProper_snoc_reduce_iff prev d).mp hprop with
        ⟨hprop_prev, hapart_used, _⟩
      obtain ⟨live, hlive_nd, hlive_mem, hjoint_nd, hno_writer, hno_comm_reader,
        hvars_used, hsubst_used⟩ := ih hprop_prev
      let c' := d.clause.relabel d.rename.apply
      have hc'_srsw : c'.SatisfiesSRSW :=
        d.rename.clause_srsw (P.srsw d.clause (List.mem_of_getElem? d.clause_mem))
      have hc'_nd : c'.vars.Nodup := (Clause.satisfiesSO_iff c').mp hc'_srsw.so
      have hc'_disj_all : ∀ w ∈ idGoalVars r.goals ++ live.flatMap (fun p => termVars p.2),
          ∀ u ∈ c'.vars, u.base ≠ w.base := by
        intro w hw u hu
        obtain ⟨u', hu', hub⟩ := hvars_used w hw
        rw [← hub]
        exact (varsApart_iff c'.vars prev.usedVars).mp hapart_used u hu u' hu'
      have hperm_goal := idGoalVars_removeAt_perm d.goal_mem
      have hdom_mgu : ∀ x ∈ d.mgu.dom,
          GLPVar.writer x ∈ d.goal.atom.vars ∨ GLPVar.writer x ∈ c'.head.vars :=
        fun x hx => WriterSubst.mem_dom_of_isWriterMGU d.is_mgu hx
      have hdom_disj_subst : ∀ x ∈ d.mgu.dom, r.subst.map x = none := by
        intro x hx
        cases hm : r.subst.map x with
        | none => rfl
        | some t =>
          rcases hdom_mgu x hx with hxA | hxH
          · exact False.elim (hno_writer x t hm
              (List.mem_append_left _ (hperm_goal.subset (List.mem_append_left _ hxA))))
          · obtain ⟨u, hu, hub⟩ := hsubst_used x t hm
            exact False.elim ((varsApart_iff c'.vars prev.usedVars).mp hapart_used
              (.writer x) (List.mem_append_left _ hxH) u hu hub.symm)
      have hnd_big : ((d.goal.atom.vars ++ c'.head.vars) ++
          (idGoalVars (listRemoveAt r.goals d.goalIdx) ++ goalVars c'.body ++
            live.flatMap (fun p => termVars p.2))).Nodup := by
        have hp1 : (d.goal.atom.vars ++ idGoalVars (listRemoveAt r.goals d.goalIdx) ++
            live.flatMap (fun p => termVars p.2)).Nodup := by
          have hp := List.Perm.append_right (live.flatMap (fun p => termVars p.2)) hperm_goal
          exact hp.nodup_iff.mpr hjoint_nd
        have hdisj_c' : ∀ u ∈ c'.vars,
            ∀ w ∈ d.goal.atom.vars ++ idGoalVars (listRemoveAt r.goals d.goalIdx) ++
              live.flatMap (fun p => termVars p.2), u ≠ w := by
          intro u hu w hw hEq
          have hw' : w ∈ idGoalVars r.goals ++ live.flatMap (fun p => termVars p.2) := by
            have hp := List.Perm.append_right (live.flatMap (fun p => termVars p.2)) hperm_goal
            exact hp.subset hw
          exact hc'_disj_all w hw' u hu (congrArg GLPVar.base hEq)
        have hnd_all : ((d.goal.atom.vars ++ idGoalVars (listRemoveAt r.goals d.goalIdx) ++
            live.flatMap (fun p => termVars p.2)) ++ (c'.head.vars ++ goalVars c'.body)).Nodup := by
          rw [List.nodup_append]
          exact ⟨hp1, hc'_nd, fun w hw u hu hEq => hdisj_c' u hu w hw hEq.symm⟩
        have hperm_rearr :
            ((d.goal.atom.vars ++ c'.head.vars) ++
              (idGoalVars (listRemoveAt r.goals d.goalIdx) ++ goalVars c'.body ++
                live.flatMap (fun p => termVars p.2))).Perm
            ((d.goal.atom.vars ++ idGoalVars (listRemoveAt r.goals d.goalIdx) ++
              live.flatMap (fun p => termVars p.2)) ++ (c'.head.vars ++ goalVars c'.body)) := by
          simp only [List.append_assoc]
          apply List.Perm.append_left
          have hp_a : (c'.head.vars ++ (idGoalVars (listRemoveAt r.goals d.goalIdx) ++
              (goalVars c'.body ++ live.flatMap (fun p => termVars p.2)))).Perm
              (idGoalVars (listRemoveAt r.goals d.goalIdx) ++
              (c'.head.vars ++ (goalVars c'.body ++ live.flatMap (fun p => termVars p.2)))) :=
            List.perm_append_comm_assoc _ _ _
          have hp_b : (c'.head.vars ++ (goalVars c'.body ++
              live.flatMap (fun p => termVars p.2))).Perm
              (live.flatMap (fun p => termVars p.2) ++ (c'.head.vars ++ goalVars c'.body)) := by
            rw [← List.append_assoc]
            exact List.perm_append_comm
          exact hp_a.trans (List.Perm.append_left _ hp_b)
        exact hperm_rearr.nodup_iff.mpr hnd_all
      have hdisj_big := (List.nodup_append.mp hnd_big).2.2
      have hnd_rest : (idGoalVars (listRemoveAt r.goals d.goalIdx) ++ goalVars c'.body ++
          live.flatMap (fun p => termVars p.2)).Nodup := (List.nodup_append.mp hnd_big).2.1
      have hgoals'_vars : idGoalVars r'.goals =
          idGoalVars (listRemoveAt r.goals d.goalIdx) ++ goalVars c'.body := by
        have hraw : idGoalVars (listRemoveAt r.goals d.goalIdx ++
            d.bodyIds.zipWith IdAtom.mk c'.body) =
            idGoalVars (listRemoveAt r.goals d.goalIdx) ++ goalVars c'.body := by
          simp only [idGoalVars_append]
          congr 1
          exact idGoalVars_zipWith d.bodyIds_len
        have hsubst_eq : substIdGoal (listRemoveAt r.goals d.goalIdx ++
            d.bodyIds.zipWith IdAtom.mk c'.body) d.mgu.toFun =
            listRemoveAt r.goals d.goalIdx ++ d.bodyIds.zipWith IdAtom.mk c'.body := by
          apply subst_id_of_disj_dom
          intro x hx hmem
          rw [hraw] at hmem
          have hxAH : GLPVar.writer x ∈ d.goal.atom.vars ++ c'.head.vars :=
            List.mem_append.mpr (hdom_mgu x hx)
          exact hdisj_big _ hxAH _ (List.mem_append_left _ hmem) rfl
        rw [d.goals_eq, hsubst_eq, hraw]
      have hapart_ah : VarsApart d.goal.atom.vars c'.head.vars := by
        rw [varsApart_iff]
        intro v₁ hv₁ v₂ hv₂ hEq
        exact (varsApart_iff c'.vars d.goal.atom.vars).mp d.apart_goal
          v₂ (List.mem_append_left _ hv₂) v₁ hv₁ hEq.symm
      have hmgu_rhs_in_ah : ∀ v ∈ d.mgu.bindings.flatMap (fun p => termVars p.2),
          v ∈ d.goal.atom.vars ++ c'.head.vars := by
        intro v hv
        rw [List.mem_flatMap] at hv
        rcases hv with ⟨⟨x, s⟩, hxs, hvs⟩
        have hx_dom : x ∈ d.mgu.dom := List.mem_map.mpr ⟨(x, s), hxs, rfl⟩
        exact List.mem_append.mpr
          (WriterSubst.mem_vars_of_unifier_rhs d.is_mgu.unifies hapart_ah hxs
            (hdom_mgu x hx_dom) hvs)
      have hmgu_rhs_nd : (d.mgu.bindings.flatMap (fun p => termVars p.2)).Nodup := by
        have hsub : (d.mgu.bindings.flatMap (fun p => termVars p.2)).Sublist
            (d.mgu.bindings.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)) := by
          generalize d.mgu.bindings = bs
          induction bs with
          | nil => exact List.Sublist.slnil
          | cons hd tl iht =>
            simp only [List.flatMap_cons]
            exact List.Sublist.append (List.sublist_cons_self _ _) iht
        exact d.mgu.joint_so.sublist hsub
      let live' := live ++ d.mgu.bindings
      have hlive'_nd : (live'.map Prod.fst).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hlive_nd, d.mgu.dom_nodup, ?_⟩
        intro x hx y hy hEq
        subst hEq
        rw [List.mem_map] at hx
        rcases hx with ⟨⟨x, t⟩, hxt, rfl⟩
        have h1 := hlive_mem x t hxt
        rw [hdom_disj_subst x hy] at h1
        cases h1
      have hlive'_mem : ∀ x t, (x, t) ∈ live' → r'.subst.map x = some t := by
        intro x t hx
        rw [d.subst_eq]
        rcases List.mem_append.mp hx with h1 | h2
        · exact ReaderSubst.union_map_of_some (hlive_mem x t h1)
        · have hx_dom : x ∈ d.mgu.dom := List.mem_map.mpr ⟨(x, t), h2, rfl⟩
          rw [ReaderSubst.union_map_of_none (hdom_disj_subst x hx_dom),
            ReaderSubst.ofWriterSubst_map]
          exact (d.mgu.lookup_eq_some_iff x t).mpr h2
      have hjoint'_nd : (idGoalVars r'.goals ++ live'.flatMap (fun p => termVars p.2)).Nodup := by
        rw [hgoals'_vars, List.flatMap_append, ← List.append_assoc, List.nodup_append]
        refine ⟨hnd_rest, hmgu_rhs_nd, ?_⟩
        intro a ha b hb hEq
        subst hEq
        exact hdisj_big _ (hmgu_rhs_in_ah _ hb) _ ha rfl
      have hno_writer' : ∀ x t, r'.subst.map x = some t →
          GLPVar.writer x ∉ idGoalVars r'.goals ++ live'.flatMap (fun p => termVars p.2) := by
        intro x t hx hmem
        rw [d.subst_eq] at hx
        rw [hgoals'_vars, List.flatMap_append, ← List.append_assoc, List.mem_append] at hmem
        cases hprev : r.subst.map x with
        | some t₀ =>
          rcases hmem with hrest | hmgu
          · rcases List.mem_append.mp hrest with hgb | hlv
            · rcases List.mem_append.mp hgb with hrem | hbody
              · exact hno_writer x t₀ hprev
                  (List.mem_append_left _ (hperm_goal.subset (List.mem_append_right _ hrem)))
              · obtain ⟨u, hu, hub⟩ := hsubst_used x t₀ hprev
                exact (varsApart_iff c'.vars prev.usedVars).mp hapart_used
                  (.writer x) (List.mem_append_right _ hbody) u hu hub.symm
            · exact hno_writer x t₀ hprev (List.mem_append_right _ hlv)
          · rcases List.mem_append.mp (hmgu_rhs_in_ah _ hmgu) with hxA | hxH
            · exact hno_writer x t₀ hprev
                (List.mem_append_left _ (hperm_goal.subset (List.mem_append_left _ hxA)))
            · obtain ⟨u, hu, hub⟩ := hsubst_used x t₀ hprev
              exact (varsApart_iff c'.vars prev.usedVars).mp hapart_used
                (.writer x) (List.mem_append_left _ hxH) u hu hub.symm
        | none =>
          rw [ReaderSubst.union_map_of_none hprev, ReaderSubst.ofWriterSubst_map] at hx
          have hmem_mgu := (d.mgu.lookup_eq_some_iff x t).mp hx
          have hx_dom : x ∈ d.mgu.dom := List.mem_map.mpr ⟨(x, t), hmem_mgu, rfl⟩
          rcases hmem with hrest | hmgu
          · exact hdisj_big _ (List.mem_append.mpr (hdom_mgu x hx_dom)) _ hrest rfl
          · rw [List.mem_flatMap] at hmgu
            rcases hmgu with ⟨⟨y, s⟩, hys, hxs⟩
            have hjoint_mgu := d.mgu.joint_so
            obtain ⟨b₁, b₂, hb_split⟩ := List.append_of_mem hmem_mgu
            by_cases hxy : (y, s) = (x, t)
            · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
              rw [hb_split, List.flatMap_append, List.flatMap_cons] at hjoint_mgu
              have hnd_pair := (List.nodup_append.mp (List.nodup_append.mp hjoint_mgu).2.1).1
              exact (List.nodup_cons.mp hnd_pair).1 hxs
            · have hy_mem : (y, s) ∈ b₁ ++ b₂ := by
                rw [hb_split, List.mem_append, List.mem_cons] at hys
                rcases hys with h1 | h2 | h3
                · exact List.mem_append_left _ h1
                · exact False.elim (hxy h2)
                · exact List.mem_append_right _ h3
              have hp_mgu : ((x, t) :: (b₁ ++ b₂)).Perm d.mgu.bindings := by
                rw [hb_split]; exact List.perm_middle.symm
              have hnd_p := (perm_flatMap hp_mgu
                (fun p => GLPVar.writer p.1 :: termVars p.2)).nodup_iff.mpr hjoint_mgu
              rw [List.flatMap_cons, List.cons_append, List.nodup_cons] at hnd_p
              exact hnd_p.1 (List.mem_append_right _ (List.mem_flatMap.mpr
                ⟨(y, s), hy_mem, List.mem_cons_of_mem _ hxs⟩))
      have hno_comm_reader' : ∀ x t, r'.subst.map x = some t → x ∉ live'.map Prod.fst →
          GLPVar.reader x ∉ idGoalVars r'.goals ++ live'.flatMap (fun p => termVars p.2) := by
        intro x t hx hnot hmem
        rw [List.map_append, List.mem_append, not_or] at hnot
        rw [d.subst_eq] at hx
        cases hprev : r.subst.map x with
        | none =>
          rw [ReaderSubst.union_map_of_none hprev, ReaderSubst.ofWriterSubst_map] at hx
          have hmem_mgu := (d.mgu.lookup_eq_some_iff x t).mp hx
          exact hnot.2 (List.mem_map.mpr ⟨(x, t), hmem_mgu, rfl⟩)
        | some t₀ =>
          rw [hgoals'_vars, List.flatMap_append, ← List.append_assoc, List.mem_append] at hmem
          rcases hmem with hrest | hmgu
          · rcases List.mem_append.mp hrest with hgb | hlv
            · rcases List.mem_append.mp hgb with hrem | hbody
              · exact hno_comm_reader x t₀ hprev hnot.1
                  (List.mem_append_left _ (hperm_goal.subset (List.mem_append_right _ hrem)))
              · obtain ⟨u, hu, hub⟩ := hsubst_used x t₀ hprev
                exact (varsApart_iff c'.vars prev.usedVars).mp hapart_used
                  (.reader x) (List.mem_append_right _ hbody) u hu hub.symm
            · exact hno_comm_reader x t₀ hprev hnot.1 (List.mem_append_right _ hlv)
          · rcases List.mem_append.mp (hmgu_rhs_in_ah _ hmgu) with hxA | hxH
            · exact hno_comm_reader x t₀ hprev hnot.1
                (List.mem_append_left _ (hperm_goal.subset (List.mem_append_left _ hxA)))
            · obtain ⟨u, hu, hub⟩ := hsubst_used x t₀ hprev
              exact (varsApart_iff c'.vars prev.usedVars).mp hapart_used
                (.reader x) (List.mem_append_left _ hxH) u hu hub.symm
      have hvars_used' : ∀ v ∈ idGoalVars r'.goals ++ live'.flatMap (fun p => termVars p.2),
          ∃ u ∈ (AsyncCGLPRun.snoc prev (.reduce d)).usedVars, u.base = v.base := by
        intro v hv
        rw [hgoals'_vars, List.flatMap_append, ← List.append_assoc, List.mem_append] at hv
        rcases hv with hrest | hmgu
        · rcases List.mem_append.mp hrest with hgb | hlv
          · rcases List.mem_append.mp hgb with hrem | hbody
            · obtain ⟨u, hu, hub⟩ := hvars_used v
                (List.mem_append_left _ (hperm_goal.subset (List.mem_append_right _ hrem)))
              exact ⟨u, List.mem_append_left _ hu, hub⟩
            · exact ⟨v, List.mem_append_right _ (List.mem_append_right _ hbody), rfl⟩
          · obtain ⟨u, hu, hub⟩ := hvars_used v (List.mem_append_right _ hlv)
            exact ⟨u, List.mem_append_left _ hu, hub⟩
        · rcases List.mem_append.mp (hmgu_rhs_in_ah _ hmgu) with hvA | hvH
          · obtain ⟨u, hu, hub⟩ := hvars_used v
              (List.mem_append_left _ (hperm_goal.subset (List.mem_append_left _ hvA)))
            exact ⟨u, List.mem_append_left _ hu, hub⟩
          · exact ⟨v, List.mem_append_right _ (List.mem_append_left _ hvH), rfl⟩
      have hsubst_used' : ∀ x t, r'.subst.map x = some t →
          ∃ u ∈ (AsyncCGLPRun.snoc prev (.reduce d)).usedVars, u.base = x := by
        intro x t hx
        rw [d.subst_eq] at hx
        cases hprev : r.subst.map x with
        | some t₀ =>
          obtain ⟨u, hu, hub⟩ := hsubst_used x t₀ hprev
          exact ⟨u, List.mem_append_left _ hu, hub⟩
        | none =>
          rw [ReaderSubst.union_map_of_none hprev, ReaderSubst.ofWriterSubst_map] at hx
          have hmem_mgu := (d.mgu.lookup_eq_some_iff x t).mp hx
          have hx_dom : x ∈ d.mgu.dom := List.mem_map.mpr ⟨(x, t), hmem_mgu, rfl⟩
          rcases hdom_mgu x hx_dom with hxA | hxH
          · obtain ⟨u, hu, hub⟩ := hvars_used (.writer x)
              (List.mem_append_left _ (hperm_goal.subset (List.mem_append_left _ hxA)))
            exact ⟨u, List.mem_append_left _ hu, hub⟩
          · exact ⟨.writer x, List.mem_append_right _ (List.mem_append_left _ hxH), rfl⟩
      exact ⟨live', hlive'_nd, hlive'_mem, hjoint'_nd, hno_writer', hno_comm_reader',
        hvars_used', hsubst_used'⟩

/-- SO preservation for every proper `AsyncCGLPRun` starting from an SO initial goal. -/
theorem asyncCGLP_so_preservation [DecidableEq V] {P : GLPProgram L V}
    {g₀ : IdGoal L V Id} {r : Resolvent L V Id}
    (hso : GoalSatisfiesSO (idGoalToGoal g₀))
    (run : AsyncCGLPRun P g₀ r) (hprop : run.IsProper)
    (i : ℕ) (hi : i ≤ run.length) :
    GoalSatisfiesSO (idGoalToGoal (run.resolventAt i hi).goals) := by
  induction run with
  | nil => exact hso
  | @snoc r r' prev step ih =>
    by_cases hle : i ≤ prev.length
    · have hprop_prev : prev.IsProper := by
        cases step with
        | reduce _ => exact hprop.1
        | comm _ => exact hprop
      simpa [AsyncCGLPRun.resolventAt, hle] using ih hprop_prev hle
    · simp only [AsyncCGLPRun.resolventAt, hle, ↓reduceDIte]
      obtain ⟨_, _, _, hjoint_nd, _, _, _, _⟩ :=
        asyncCGLP_resource_inv hso (.snoc prev step) hprop
      exact (goalSatisfiesSO_iff _).mpr (List.nodup_append.mp hjoint_nd).1

end AsyncResourceInv

section AsyncDeduction

variable {L : Language.{u, v}} {V : Type w} {Id : Type z}

private theorem eraseReaders_subst_of_pairEqs' {σ : ReaderSubst L V}
    {θ : GLPVar V → L.Term (GLPVar V)} (h : SatisfiesPairEqs σ θ) (t : L.Term (GLPVar V)) :
    eraseReadersTerm (t.subst θ) =
      (eraseReadersTerm t).subst (fun x => eraseReadersTerm (θ (.writer x))) := by
  induction t with
  | var v =>
    cases v with
    | writer x => rfl
    | reader x => simpa [eraseReadersTerm_eq_relabel] using h.2 x
  | func f ts ih =>
    simp only [Term.subst, eraseReadersTerm_func]
    congr 1; funext i; exact ih i

private theorem eraseReaders_atom_subst_of_pairEqs' {σ : ReaderSubst L V}
    {θ : GLPVar V → L.Term (GLPVar V)} (h : SatisfiesPairEqs σ θ) (a : Atom L (GLPVar V)) :
    (a.subst θ).eraseReaders =
      a.eraseReaders.subst (fun x => eraseReadersTerm (θ (.writer x))) := by
  cases a with
  | mk n r args =>
    simp only [Atom.subst_mk, Atom.eraseReaders_mk, Atom.mk.injEq, heq_eq_eq, true_and]
    funext i; exact eraseReaders_subst_of_pairEqs' h (args i)

private theorem asyncCGLP_deduction_aux [DecidableEq V] {P : GLPProgram L V}
    {g₀ : IdGoal L V Id} {r : Resolvent L V Id}
    (hso : GoalSatisfiesSO (idGoalToGoal g₀))
    (run : AsyncCGLPRun P g₀ r) (hprop : run.IsProper)
    {θ : GLPVar V → L.Term (GLPVar V)} (hθ : SatisfiesPairEqs r.subst θ)
    {M : Type*} [L.Structure M] (hM : ModelsProgram M P) (ρ : V → M)
    (hgn : ∀ a ∈ idGoalToGoal r.goals, (a.subst θ).eraseReaders.Realize ρ) :
    ∀ a ∈ idGoalToGoal g₀, (a.subst θ).eraseReaders.Realize ρ := by
  induction run with
  | nil => exact hgn
  | @snoc r r' prev step ih =>
    cases step with
    | comm d =>
      have hprop_prev : prev.IsProper := (AsyncCGLPRun.isProper_snoc_comm_iff prev d).mp hprop
      have hθ_prev : SatisfiesPairEqs r.subst θ := d.subst_eq ▸ hθ
      apply ih hprop_prev hθ_prev
      intro a ha
      rw [mem_idGoalToGoal_iff] at ha
      rcases ha with ⟨ga, hga, rfl⟩
      let sng := ReaderSubst.single d.var d.term (r.subst.not_writer d.var d.term d.mem_subst)
      have ha' : ga.atom.subst sng.toFun ∈ idGoalToGoal r'.goals := by
        rw [d.goals_eq, idGoalToGoal_subst, mem_substGoal_iff]
        exact ⟨ga.atom, List.mem_map.mpr ⟨ga, hga, rfl⟩, rfl⟩
      have hreal := hgn _ ha'
      have heq : (ga.atom.subst sng.toFun).subst θ = ga.atom.subst θ := by
        rw [Atom.subst_subst]
        apply Atom.subst_congr
        intro v _
        cases v with
        | writer y => rfl
        | reader y =>
          by_cases hy : y = d.var
          · subst hy
            rw [ReaderSubst.toFun_single_reader_self]
            exact (hθ_prev.1 d.var d.term d.mem_subst).1.symm
          · rw [ReaderSubst.toFun_single_reader_of_ne hy]; rfl
      rwa [heq] at hreal
    | reduce d =>
      rcases (AsyncCGLPRun.isProper_snoc_reduce_iff prev d).mp hprop with
        ⟨hprop_prev, hapart_used, _⟩
      obtain ⟨_, _, _, _, hno_writer, _, _, hsubst_used⟩ :=
        asyncCGLP_resource_inv hso prev hprop_prev
      let c' := d.clause.relabel d.rename.apply
      have hperm_goal := idGoalVars_removeAt_perm d.goal_mem
      have hdom_mgu : ∀ x ∈ d.mgu.dom,
          GLPVar.writer x ∈ d.goal.atom.vars ∨ GLPVar.writer x ∈ c'.head.vars :=
        fun x hx => WriterSubst.mem_dom_of_isWriterMGU d.is_mgu hx
      have hdom_disj : ∀ x ∈ d.mgu.dom, r.subst.map x = none := by
        intro x hx
        cases hm : r.subst.map x with
        | none => rfl
        | some t =>
          rcases hdom_mgu x hx with hxA | hxH
          · exact False.elim (hno_writer x t hm
              (List.mem_append_left _ (hperm_goal.subset (List.mem_append_left _ hxA))))
          · obtain ⟨u, hu, hub⟩ := hsubst_used x t hm
            exact False.elim ((varsApart_iff c'.vars prev.usedVars).mp hapart_used
              (.writer x) (List.mem_append_left _ hxH) u hu hub.symm)
      have hθ_mgu : ∀ v : GLPVar V, (d.mgu.toFun v).subst θ = θ v := by
        intro v
        cases v with
        | reader y => rfl
        | writer y =>
          cases hl : d.mgu.lookup y with
          | none =>
            rw [WriterSubst.toFun_writer_of_not_mem ((d.mgu.lookup_eq_none_iff y).mp hl)]
            rfl
          | some t =>
            have hmem := (d.mgu.lookup_eq_some_iff y t).mp hl
            rw [WriterSubst.toFun_writer_of_mem hmem]
            have hy_dom : y ∈ d.mgu.dom := List.mem_map.mpr ⟨(y, t), hmem, rfl⟩
            have hmap' : r'.subst.map y = some t := by
              rw [d.subst_eq, ReaderSubst.union_map_of_none (hdom_disj y hy_dom),
                ReaderSubst.ofWriterSubst_map, hl]
            exact (hθ.1 y t hmap').2.symm
      have hθ_prev : SatisfiesPairEqs r.subst θ :=
        ⟨fun x s hs => hθ.1 x s (d.subst_eq ▸ ReaderSubst.union_map_of_some hs), hθ.2⟩
      have hatom_mgu : ∀ e : Atom L (GLPVar V), (e.subst d.mgu.toFun).subst θ = e.subst θ := by
        intro e
        rw [Atom.subst_subst]
        exact Atom.subst_congr (fun v _ => hθ_mgu v)
      apply ih hprop_prev hθ_prev
      intro a ha
      have hperm : (d.goal :: listRemoveAt r.goals d.goalIdx).Perm r.goals :=
        listRemoveAt_perm d.goal_mem
      have ha_split : a = d.goal.atom ∨ a ∈ idGoalToGoal (listRemoveAt r.goals d.goalIdx) := by
        have hm := (hperm.map IdAtom.atom).symm.subset ha
        simpa [idGoalToGoal_eq_map] using hm
      rcases ha_split with rfl | ha_rem
      · have hbody_real : ∀ b ∈ c'.body, (b.subst θ).eraseReaders.Realize ρ := by
          intro b hb
          have hzip_mem : b ∈ idGoalToGoal (d.bodyIds.zipWith IdAtom.mk c'.body) := by
            have aux : ∀ (ids : List Id) (bs : Goal L (GLPVar V)),
                ids.length = bs.length → idGoalToGoal (ids.zipWith IdAtom.mk bs) = bs := by
              intro ids
              induction ids with
              | nil => intro bs hl; cases bs <;> simp_all
              | cons _ rest ihr =>
                intro bs hl
                cases bs with
                | nil => simp at hl
                | cons b0 brest =>
                  simp only [List.length_cons, Nat.succ.injEq] at hl
                  change b0 :: idGoalToGoal (rest.zipWith IdAtom.mk brest) = b0 :: brest
                  rw [ihr brest hl]
            rw [aux d.bodyIds c'.body d.bodyIds_len]
            exact hb
          have hb_in_r' : b.subst d.mgu.toFun ∈ idGoalToGoal r'.goals := by
            rw [d.goals_eq, idGoalToGoal_subst, mem_substGoal_iff]
            refine ⟨b, ?_, rfl⟩
            simp only [idGoalToGoal_append, List.mem_append]
            exact Or.inr hzip_mem
          have hreal := hgn _ hb_in_r'
          rwa [hatom_mgu b] at hreal
        let val : V → M :=
          fun x => (eraseReadersTerm (θ (.writer (d.rename.onBase x)))).realize ρ
        have hc_form :=
          (modelsProgram_iff M P).mp hM d.clause (List.mem_of_getElem? d.clause_mem) val
        rw [Clause.realize_toFormula] at hc_form
        have hhead_c : d.clause.eraseReaders.head.Realize val := by
          apply hc_form
          intro b0 hb0
          rw [Clause.eraseReaders_body, mem_eraseReadersGoal_iff] at hb0
          rcases hb0 with ⟨b, hb, rfl⟩
          have hb' : b.relabel d.rename.apply ∈ c'.body :=
            by rw [Clause.relabel_body, mem_relabelGoal_iff]; exact ⟨b, hb, rfl⟩
          have hbr := hbody_real _ hb'
          rw [eraseReaders_atom_subst_of_pairEqs' hθ, Atom.realize_subst] at hbr
          have hrel_eq : (b.relabel d.rename.apply).eraseReaders =
              b.eraseReaders.relabel d.rename.onBase := by
            rw [Atom.eraseReaders_relabel, Atom.eraseReaders_eq_relabel, Atom.relabel_relabel]
            congr 1; funext v; exact d.rename.base_apply v
          rw [hrel_eq, Atom.realize_relabel] at hbr
          exact hbr
        have hhead_c' : (c'.head.subst θ).eraseReaders.Realize ρ := by
          rw [eraseReaders_atom_subst_of_pairEqs' hθ, Atom.realize_subst]
          have hrel_eq : c'.head.eraseReaders =
              d.clause.eraseReaders.head.relabel d.rename.onBase := by
            simp only [c', Clause.relabel_head, Clause.eraseReaders_head]
            rw [Atom.eraseReaders_relabel, Atom.eraseReaders_eq_relabel, Atom.relabel_relabel]
            congr 1; funext v; exact d.rename.base_apply v
          rw [hrel_eq, Atom.realize_relabel]
          exact hhead_c
        have hgoal_eq_head : d.goal.atom.subst θ = c'.head.subst θ := by
          rw [← hatom_mgu d.goal.atom, ← hatom_mgu c'.head, d.is_mgu.unifies]
        rw [hgoal_eq_head]
        exact hhead_c'
      · have ha_in_r' : a.subst d.mgu.toFun ∈ idGoalToGoal r'.goals := by
          rw [d.goals_eq, idGoalToGoal_subst, mem_substGoal_iff]
          refine ⟨a, ?_, rfl⟩
          simp only [idGoalToGoal_append, List.mem_append]
          exact Or.inl ha_rem
        have hreal := hgn _ ha_in_r'
        rwa [hatom_mgu a] at hreal

/-- Logical-consequence deduction for every proper `AsyncCGLPRun` admitting a pair completion
(across all model universes). -/
theorem asyncCGLP_computation_is_deduction.{m} [DecidableEq V] {P : GLPProgram L V}
    {g₀ : IdGoal L V Id} {r : Resolvent L V Id}
    (hso : GoalSatisfiesSO (idGoalToGoal g₀))
    (run : AsyncCGLPRun P g₀ r) (hprop : run.IsProper)
    {θ : GLPVar V → L.Term (GLPVar V)} (hcomp : r.subst.HasPairCompletion θ) :
    LogicalConsequenceUniv.{m} P
      (eraseReadersGoal (substGoal (idGoalToGoal g₀) θ))
      (eraseReadersGoal (substGoal (idGoalToGoal r.goals) θ)) := by
  rw [logicalConsequenceUniv_iff]
  intro M _ hM ρ
  rw [realize_goalClauseFormula]
  intro hgn a ha
  rw [mem_eraseReadersGoal_iff] at ha
  rcases ha with ⟨_, hmem, rfl⟩
  rw [mem_substGoal_iff] at hmem
  rcases hmem with ⟨a₀, ha₀, rfl⟩
  apply asyncCGLP_deduction_aux hso run hprop (HasPairCompletion.satisfiesPairEqs hcomp) hM ρ
  · intro b hb
    apply hgn
    exact mem_eraseReadersGoal_iff.mpr ⟨b.subst θ, mem_substGoal_iff.mpr ⟨b, hb, rfl⟩, rfl⟩
  · exact ha₀

end AsyncDeduction

section TermResolution

variable {L : Language.{u, v}} {V : Type w} {Id : Type z}

/-- `ResolvesTo σ s t` holds when term `s` reaches `t` by finitely many non-trivial single-reader
substitutions `{x? := u}` drawn from `σ`. -/
inductive ResolvesTo [DecidableEq V] (σ : ReaderSubst L V) :
    L.Term (GLPVar V) → L.Term (GLPVar V) → Prop
  | refl (t : L.Term (GLPVar V)) : ResolvesTo σ t t
  | step {s₁ s₂ s₃ : L.Term (GLPVar V)} {x : V} {u : L.Term (GLPVar V)}
      (hmem : σ.map x = some u)
      (hne : u ≠ Term.var (.reader x))
      (hocc : GLPVar.reader x ∈ termVars s₁)
      (hsub : s₂ = s₁.subst (ReaderSubst.single x u (σ.not_writer x u hmem)).toFun)
      (hrest : ResolvesTo σ s₂ s₃) : ResolvesTo σ s₁ s₃

theorem ResolvesTo.mono [DecidableEq V] {σ σ' : ReaderSubst L V} (hsub : σ.SubMap σ')
    {s t : L.Term (GLPVar V)} (h : ResolvesTo σ s t) : ResolvesTo σ' s t := by
  induction h with
  | refl t => exact .refl t
  | step hmem hne hocc heq _ ih =>
    exact .step (hsub _ _ hmem) hne hocc heq ih

theorem ResolvesTo.trans [DecidableEq V] {σ : ReaderSubst L V}
    {s₁ s₂ s₃ : L.Term (GLPVar V)} (h₁ : ResolvesTo σ s₁ s₂) (h₂ : ResolvesTo σ s₂ s₃) :
    ResolvesTo σ s₁ s₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hmem hne hocc heq _ ih =>
    exact .step hmem hne hocc heq (ih h₂)

theorem ResolvesTo.single [DecidableEq V] {σ : ReaderSubst L V} {x : V}
    {u : L.Term (GLPVar V)} (hmem : σ.map x = some u) :
    ResolvesTo σ (Term.var (.reader x)) u := by
  by_cases hne : u = Term.var (.reader x)
  · rw [hne]; exact .refl _
  · refine .step hmem hne (by simp [termVars_var]) ?_ (.refl u)
    rw [Term.subst, ReaderSubst.toFun_single_reader_self]

theorem ResolvesTo.subst_of_pairEqs [DecidableEq V] {σ : ReaderSubst L V}
    {θ : GLPVar V → L.Term (GLPVar V)} (hθ : SatisfiesPairEqs σ θ)
    {s t : L.Term (GLPVar V)} (h : ResolvesTo σ s t) :
    s.subst θ = t.subst θ := by
  induction h with
  | refl _ => rfl
  | @step s₁ s₂ s₃ x u hmem _ _ heq _ ih =>
    rw [← ih, heq, subst_subst_term]
    apply subst_congr_term
    intro v _
    cases v with
    | writer y => rfl
    | reader y =>
      by_cases hy : y = x
      · subst hy
        rw [ReaderSubst.toFun_single_reader_self]
        exact (hθ.1 y u hmem).1
      · rw [ReaderSubst.toFun_single_reader_of_ne hy]; rfl

private theorem term_subst_single_ne_of_occ [DecidableEq V]
    {x : V} {u : L.Term (GLPVar V)} (hnot : isWriterTerm u = false)
    (hne : u ≠ Term.var (.reader x)) :
    ∀ (t : L.Term (GLPVar V)), GLPVar.reader x ∈ termVars t →
      t.subst (ReaderSubst.single x u hnot).toFun ≠ t := by
  intro t
  induction t with
  | var v =>
    intro hocc
    simp only [termVars_var, List.mem_singleton] at hocc
    subst hocc
    simpa [Term.subst, ReaderSubst.toFun_single_reader_self] using hne
  | func f ts ih =>
    intro hocc hEq
    simp only [termVars_func, List.mem_flatMap] at hocc
    rcases hocc with ⟨i, _, hi⟩
    have hfun : (fun j => (ts j).subst (ReaderSubst.single x u hnot).toFun) = ts := by
      simpa [Term.subst] using hEq
    exact ih i hi (congrFun hfun i)

theorem atom_subst_single_ne_of_occ [DecidableEq V]
    {x : V} {u : L.Term (GLPVar V)} (hnot : isWriterTerm u = false)
    (hne : u ≠ Term.var (.reader x))
    {a : Atom L (GLPVar V)} (hocc : GLPVar.reader x ∈ a.vars) :
    a.subst (ReaderSubst.single x u hnot).toFun ≠ a := by
  cases a with
  | mk n r args =>
    intro hEq
    simp only [Atom.vars_mk, List.mem_flatMap] at hocc
    rcases hocc with ⟨i, _, hi⟩
    have hfun : (fun j => (args j).subst (ReaderSubst.single x u hnot).toFun) = args := by
      simpa [Atom.subst_mk] using hEq
    exact term_subst_single_ne_of_occ hnot hne (args i) hi (congrFun hfun i)

/-- Closure of `ResolvesTo` under `ReaderSubst.ofWriterSubst mgu`: if `σ` contains all bindings
of `mgu` and `t` has `Nodup` variable occurrences, then `t` resolves in `σ` to
`t.subst (ofWriterSubst mgu).toFun`. -/
theorem ResolvesTo.of_readerSubst_sub [DecidableEq V] {σ : ReaderSubst L V}
    {mgu : WriterSubst L V}
    (hmgu : ∀ x u, mgu.lookup x = some u → σ.map x = some u)
    {t : L.Term (GLPVar V)}
    (hdisj : ∀ x ∈ mgu.dom, ∀ y u, mgu.lookup y = some u → GLPVar.reader x ∉ termVars u) :
    ResolvesTo σ t (t.subst (ReaderSubst.ofWriterSubst mgu).toFun) := by
  have aux : ∀ (bs : List (V × L.Term (GLPVar V))),
      (bs.map Prod.fst).Nodup →
      (∀ p ∈ bs, isWriterTerm p.2 = false) →
      (∀ x u, (x, u) ∈ bs → σ.map x = some u) →
      (∀ x u, (x, u) ∈ bs → ∀ y v, (y, v) ∈ bs → GLPVar.reader x ∉ termVars v) →
      ∀ (s : L.Term (GLPVar V)),
        ResolvesTo σ s (s.subst (fun v =>
          match v with
          | .writer y => Term.var (.writer y)
          | .reader y =>
            match bs.find? (fun p => decide (p.1 = y)) with
            | some (_, u) => u
            | none => Term.var (.reader y))) := by
    intro bs
    induction bs with
    | nil =>
      intro _ _ _ _ s
      have heq : s.subst (fun v => match v with
          | .writer y => Term.var (.writer y)
          | .reader y => Term.var (.reader y)) = s := by
        conv_rhs => rw [← subst_id_term s]
        apply subst_congr_term; intro v _; cases v <;> rfl
      simpa [heq] using ResolvesTo.refl (σ := σ) s
    | cons hd tl ih =>
      rcases hd with ⟨x, u⟩
      intro hnd hnw hsub hdisj' s
      rw [List.map_cons, List.nodup_cons] at hnd
      have hmemx : σ.map x = some u := hsub x u (List.mem_cons_self ..)
      have h1 : ResolvesTo σ s
          (s.subst (ReaderSubst.single x u (hnw (x, u) (List.mem_cons_self ..))).toFun) := by
        by_cases hocc : GLPVar.reader x ∈ termVars s
        · by_cases hne : u = Term.var (.reader x)
          · have hid : s.subst (ReaderSubst.single x u
                (hnw (x, u) (List.mem_cons_self ..))).toFun = s := by
              conv_rhs => rw [← subst_id_term s]
              apply subst_congr_term
              intro v _
              cases v with
              | writer y => rfl
              | reader y =>
                by_cases hy : y = x
                · subst hy; rw [ReaderSubst.toFun_single_reader_self, hne]
                · rw [ReaderSubst.toFun_single_reader_of_ne hy]
            rw [hid]; exact .refl s
          · exact .step hmemx hne hocc rfl (.refl _)
        · have hid : s.subst (ReaderSubst.single x u
              (hnw (x, u) (List.mem_cons_self ..))).toFun = s := by
            conv_rhs => rw [← subst_id_term s]
            apply subst_congr_term
            intro v hv
            cases v with
            | writer y => rfl
            | reader y =>
              have hy : y ≠ x := fun h => hocc (h ▸ hv)
              rw [ReaderSubst.toFun_single_reader_of_ne hy]
          rw [hid]; exact .refl s
      have h2 := ih hnd.2 (fun p hp => hnw p (List.mem_cons_of_mem _ hp))
        (fun y v hy => hsub y v (List.mem_cons_of_mem _ hy))
        (fun y v hy z w hz =>
          hdisj' y v (List.mem_cons_of_mem _ hy) z w (List.mem_cons_of_mem _ hz))
        (s.subst (ReaderSubst.single x u (hnw (x, u) (List.mem_cons_self ..))).toFun)
      have hcomp_eq :
          (s.subst (ReaderSubst.single x u (hnw (x, u) (List.mem_cons_self ..))).toFun).subst
            (fun v => match v with
              | .writer y => Term.var (.writer y)
              | .reader y =>
                match tl.find? (fun p => decide (p.1 = y)) with
                | some (_, w) => w
                | none => Term.var (.reader y)) =
          s.subst (fun v => match v with
            | .writer y => Term.var (.writer y)
            | .reader y =>
              match ((x, u) :: tl).find? (fun p => decide (p.1 = y)) with
              | some (_, w) => w
              | none => Term.var (.reader y)) := by
        rw [subst_subst_term]
        apply subst_congr_term
        intro v _
        cases v with
        | writer y => rfl
        | reader y =>
          by_cases hy : y = x
          · subst hy
            rw [ReaderSubst.toFun_single_reader_self]
            simp only [List.find?_cons, decide_true]
            conv_rhs => rw [← subst_id_term u]
            apply subst_congr_term
            intro w hw
            cases w with
            | writer z => rfl
            | reader z =>
              cases hf : tl.find? (fun p => decide (p.1 = z)) with
              | none => simp [hf]
              | some pw =>
                have hpmem := List.mem_of_find?_eq_some hf
                have hpeq : pw.1 = z := by
                  have hpred := List.find?_some (p := fun p : V × L.Term (GLPVar V) =>
                    decide (p.1 = z)) hf
                  exact of_decide_eq_true hpred
                exact False.elim (hdisj' pw.1 pw.2 (List.mem_cons_of_mem _ hpmem) y u
                  (List.mem_cons_self ..) (hpeq ▸ hw))
          · rw [ReaderSubst.toFun_single_reader_of_ne hy]
            simp [Ne.symm hy]
      rw [hcomp_eq] at h2
      exact h1.trans h2
  have hres := aux mgu.bindings mgu.dom_nodup mgu.not_writer
    (fun x u hmem => hmgu x u ((mgu.lookup_eq_some_iff x u).mpr hmem))
    (fun x u hxu y v hyv =>
      hdisj x (List.mem_map.mpr ⟨(x, u), hxu, rfl⟩) y v ((mgu.lookup_eq_some_iff y v).mpr hyv))
    t
  have hfun_eq :
      (fun v : GLPVar V => match v with
        | .writer y => Term.var (.writer y)
        | .reader y =>
          match mgu.bindings.find? (fun p => decide (p.1 = y)) with
          | some (_, u) => u
          | none => Term.var (.reader y)) =
      (ReaderSubst.ofWriterSubst mgu).toFun := by
    funext v
    cases v with
    | writer y => rfl
    | reader y =>
      cases hf : mgu.lookup y with
      | none =>
        rw [ReaderSubst.toFun_reader_of_none (by rw [ReaderSubst.ofWriterSubst_map]; exact hf)]
        have hnone : mgu.bindings.find? (fun p => decide (p.1 = y)) = none := by
          cases hfind : mgu.bindings.find? (fun p => decide (p.1 = y)) with
          | none => rfl
          | some pw =>
            have hpmem := List.mem_of_find?_eq_some hfind
            have hpeq : pw.1 = y := by
              have hpred := List.find?_some (p := fun p : V × L.Term (GLPVar V) =>
                decide (p.1 = y)) hfind
              exact of_decide_eq_true hpred
            have h1 := (mgu.lookup_eq_some_iff y pw.2).mpr (hpeq ▸ hpmem)
            rw [hf] at h1; cases h1
        simp [hnone]
      | some u =>
        rw [ReaderSubst.toFun_reader_of_some (by rw [ReaderSubst.ofWriterSubst_map]; exact hf)]
        have hmem := (mgu.lookup_eq_some_iff y u).mp hf
        cases hfind : mgu.bindings.find? (fun p => decide (p.1 = y)) with
        | none =>
          have hnot := List.find?_eq_none.mp hfind (y, u) hmem
          simp at hnot
        | some pw =>
          have hpmem := List.mem_of_find?_eq_some hfind
          have hpeq : pw.1 = y := by
            have hpred := List.find?_some (p := fun p : V × L.Term (GLPVar V) =>
              decide (p.1 = y)) hfind
            exact of_decide_eq_true hpred
          have h1 := (mgu.lookup_eq_some_iff y pw.2).mpr (hpeq ▸ hpmem)
          rw [hf] at h1
          simp [hfind, (Option.some.inj h1).symm]
  rwa [hfun_eq] at hres

/-- Replay a `ResolvesTo` chain on a reader `x?` occurring in a unique goal `ga` at index `idx`
of a proper `AsyncCGLPRun`: executes finitely many `AsyncCGLP` `Communicate` steps replacing
`x?` with `T` in `ga` while leaving EVERY other goal in `r.goals` literally unchanged! -/
theorem AsyncCGLPRun.replay_resolvesTo [DecidableEq V] {P : GLPProgram L V}
    {g₀ : IdGoal L V Id} {r : Resolvent L V Id}
    (hso : GoalSatisfiesSO (idGoalToGoal g₀))
    (run : AsyncCGLPRun P g₀ r) (hprop : run.IsProper)
    {idx : ℕ} {ga : IdAtom L V Id} (hidx : r.goals[idx]? = some ga)
    {x : V} {T : L.Term (GLPVar V)}
    (hx_occ : GLPVar.reader x ∈ ga.atom.vars)
    (hT_not : isWriterTerm T = false)
    (hres : ResolvesTo r.subst (Term.var (.reader x)) T) :
    ∃ (r' : Resolvent L V Id) (run' : AsyncCGLPRun P g₀ r'),
      run'.IsProper ∧
      run'.usedVars = run.usedVars ∧
      r'.subst = r.subst ∧
      r'.goals = r.goals.set idx ⟨ga.id, ga.atom.subst (ReaderSubst.single x T hT_not).toFun⟩ := by
  -- Generalized over an arbitrary term `s` sitting inside `ga.atom = ctx[s]` via substitution
  -- of a fresh placeholder, or directly by induction on `hres` with a context atom `ctx`
  -- containing a single target variable `z`.
  have replay_ctx : ∀ {s t : L.Term (GLPVar V)} (h : ResolvesTo r.subst s t)
      {r₁ : Resolvent L V Id} (run₁ : AsyncCGLPRun P g₀ r₁)
      (_hprop₁ : run₁.IsProper) (_hsubst₁ : r₁.subst = r.subst)
      {ga₁ : IdAtom L V Id} (_hidx₁ : r₁.goals[idx]? = some ga₁)
      (ctx : Atom L (Option (GLPVar V)))
      (_hctx_eq : ga₁.atom = ctx.subst (fun o => match o with
        | some v => Term.var v
        | none => s))
      (_hctx_occ : ∃ i, none ∈ termVars (ctx.args i)),
      ∃ (r₂ : Resolvent L V Id) (run₂ : AsyncCGLPRun P g₀ r₂),
        run₂.IsProper ∧
        run₂.usedVars = run₁.usedVars ∧
        r₂.subst = r.subst ∧
        r₂.goals = r₁.goals.set idx
          ⟨ga₁.id, ctx.subst (fun o => match o with
            | some v => Term.var v
            | none => t)⟩ := by
    intro s t h
    induction h with
    | refl s =>
      intro r₁ run₁ hprop₁ hsubst₁ ga₁ hidx₁ ctx hctx_eq _
      refine ⟨r₁, run₁, hprop₁, rfl, hsubst₁, ?_⟩
      rw [← hctx_eq]
      symm
      apply List.ext_getElem?
      intro k
      by_cases hk : k = idx
      · subst hk
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hidx₁).1, hidx₁]
      · rw [List.getElem?_set_ne (Ne.symm hk)]
    | @step s₁ s₂ s₃ y u hmem hne hocc hsub _ ih =>
      intro r₁ run₁ hprop₁ hsubst₁ ga₁ hidx₁ ctx hctx_eq hctx_occ
      have hmem₁ : r₁.subst.map y = some u := hsubst₁ ▸ hmem
      let sng := ReaderSubst.single y u (r₁.subst.not_writer y u hmem₁)
      have hy_in_ga₁ : GLPVar.reader y ∈ ga₁.atom.vars := by
        rw [hctx_eq]
        rcases hctx_occ with ⟨i, hi⟩
        cases ctx with
        | mk n rel args =>
          simp only [Atom.subst_mk, Atom.vars_mk, List.mem_flatMap]
          refine ⟨i, List.mem_finRange i, ?_⟩
          rw [termVars_subst, List.mem_flatMap]
          exact ⟨none, hi, hocc⟩
      have hso₁ := asyncCGLP_so_preservation hso run₁ hprop₁ run₁.length (le_refl _)
      rw [AsyncCGLPRun.resolventAt_last] at hso₁
      have hnd₁ : (idGoalVars r₁.goals).Nodup := (goalSatisfiesSO_iff _).mp hso₁
      let r_mid : Resolvent L V Id := ⟨substIdGoal r₁.goals sng.toFun, r₁.subst⟩
      have hgoals_mid_eq :
          substIdGoal r₁.goals sng.toFun =
          r₁.goals.set idx ⟨ga₁.id, ga₁.atom.subst sng.toFun⟩ := by
        apply List.ext_getElem?
        intro k
        by_cases hk : k = idx
        · subst hk
          have hlt : k < r₁.goals.length := by
            cases hlen : r₁.goals[k]? with
            | none => rw [hlen] at hidx₁; cases hidx₁
            | some _ => exact (List.getElem?_eq_some_iff.mp hidx₁).1
          rw [List.getElem?_set_self hlt, substIdGoal_getElem?, hidx₁]
          rfl
        · rw [List.getElem?_set_ne (Ne.symm hk), substIdGoal_getElem?]
          cases hgk : r₁.goals[k]? with
          | none => rfl
          | some gb =>
            simp only [Option.map_some, Option.some.injEq]
            cases gb with
            | mk idb atb =>
              simp only [IdAtom.mk.injEq, true_and]
              have hy_not_gb : GLPVar.reader y ∉ atb.vars := by
                intro hmem_b
                have hlt_idx := (List.getElem?_eq_some_iff.mp hidx₁).1
                have hlt_k := (List.getElem?_eq_some_iff.mp hgk).1
                have hget_idx : r₁.goals[idx]'hlt_idx = ga₁ :=
                  (List.getElem?_eq_some_iff.mp hidx₁).2
                have hget_k : r₁.goals[k]'hlt_k = ⟨idb, atb⟩ :=
                  (List.getElem?_eq_some_iff.mp hgk).2
                -- Distinct indices in `r₁.goals` both contain `reader y`, contradicting `hnd₁`.
                have hsub_two : [ga₁.atom, atb].Sublist (idGoalToGoal r₁.goals) ∨
                    [atb, ga₁.atom].Sublist (idGoalToGoal r₁.goals) := by
                  have aux_sub : ∀ (l : List (IdAtom L V Id)) {i j : ℕ}
                      (hi : i < l.length) (hj : j < l.length), i < j →
                      [l[i]'hi, l[j]'hj].Sublist l := by
                    intro l
                    induction l with
                    | nil => intro _ _ hi; exact False.elim (Nat.not_lt_zero _ hi)
                    | cons a tl iht =>
                      intro i j hi hj hij
                      cases i with
                      | zero =>
                        cases j with
                        | zero => omega
                        | succ j' =>
                          exact List.Sublist.cons_cons a
                            (List.singleton_sublist.mpr (List.getElem_mem _))
                      | succ i' =>
                        cases j with
                        | zero => omega
                        | succ j' =>
                          exact List.Sublist.cons a
                            (iht (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                              (Nat.lt_of_succ_lt_succ hij))
                  rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
                  · right
                    have hs := (aux_sub r₁.goals hlt_k hlt_idx hlt).map IdAtom.atom
                    simpa [idGoalToGoal_eq_map, hget_k, hget_idx] using hs
                  · left
                    have hs := (aux_sub r₁.goals hlt_idx hlt_k hgt).map IdAtom.atom
                    simpa [idGoalToGoal_eq_map, hget_k, hget_idx] using hs
                rcases hsub_two with hs | hs
                · have hnd_two : (ga₁.atom.vars ++ atb.vars).Nodup := by
                    have h := hnd₁.sublist (hs.flatMap Atom.vars)
                    simpa using h
                  exact (List.nodup_append.mp hnd_two).2.2 _ hy_in_ga₁ _ hmem_b rfl
                · have hnd_two : (atb.vars ++ ga₁.atom.vars).Nodup := by
                    have h := hnd₁.sublist (hs.flatMap Atom.vars)
                    simpa using h
                  exact (List.nodup_append.mp hnd_two).2.2 _ hmem_b _ hy_in_ga₁ rfl
              conv_rhs => rw [← Atom.subst_id atb]
              apply Atom.subst_congr
              intro v hv
              cases v with
              | writer z => rfl
              | reader z =>
                have hz : z ≠ y := fun h => hy_not_gb (h ▸ hv)
                rw [ReaderSubst.toFun_single_reader_of_ne hz]
      have hne_goals : r_mid.goals ≠ r₁.goals := by
        intro hEq
        have hget := congrArg (fun l => l[idx]?) hEq
        change (substIdGoal r₁.goals sng.toFun)[idx]? = r₁.goals[idx]? at hget
        rw [hgoals_mid_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hidx₁).1,
          hidx₁, Option.some.injEq] at hget
        exact atom_subst_single_ne_of_occ (r₁.subst.not_writer y u hmem₁) hne hy_in_ga₁
          (congrArg IdAtom.atom hget)
      let step₁ : CGLPCommData r₁ r_mid :=
        { goalIdx := idx
          goal := ga₁
          goal_mem := hidx₁
          var := y
          term := u
          mem_subst := hmem₁
          mem_goal := hy_in_ga₁
          goals_eq := rfl
          subst_eq := rfl
          goals_ne := hne_goals }
      let run_mid : AsyncCGLPRun P g₀ r_mid := .snoc run₁ (.comm step₁)
      have hprop_mid : run_mid.IsProper := hprop₁
      have hidx_mid : r_mid.goals[idx]? = some ⟨ga₁.id, ga₁.atom.subst sng.toFun⟩ := by
        change (substIdGoal r₁.goals sng.toFun)[idx]? = _
        rw [hgoals_mid_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hidx₁).1]
      have hctx_mid : ga₁.atom.subst sng.toFun =
          ctx.subst (fun o => match o with | some v => Term.var v | none => s₂) := by
        rw [hctx_eq, Atom.subst_subst]
        apply Atom.subst_congr
        intro o ho
        cases o with
        | none => exact hsub.symm
        | some v =>
          -- `some v` occurs in `ctx`, and `s₁` already contains `GLPVar.reader y`; by `Nodup` of
          -- `ga₁.atom.vars`, `v ≠ GLPVar.reader y`!
          have hv_ne : v ≠ GLPVar.reader y := by
            intro hvEq
            subst hvEq
            -- `ga₁.atom.vars` is `Nodup` since `ga₁ ∈ r₁.goals` and `r₁.goals` is SO!
            have hnd_ga : ga₁.atom.vars.Nodup := by
              have hsub : [ga₁.atom].Sublist (idGoalToGoal r₁.goals) :=
                List.singleton_sublist.mpr
                  (List.mem_map.mpr ⟨ga₁, List.mem_of_getElem? hidx₁, rfl⟩)
              simpa using hnd₁.sublist (hsub.flatMap Atom.vars)
            rw [hctx_eq] at hnd_ga
            rcases hctx_occ with ⟨i₀, hi₀⟩
            cases ctx with
            | mk n rel args =>
              have hflat_nd : ((List.finRange n).flatMap
                  (fun i => (termVars (args i)).flatMap (fun o => termVars
                    (match o with | some w => Term.var w | none => s₁)))).Nodup := by
                simpa [Atom.subst_mk, Atom.vars_mk, termVars_subst] using hnd_ga
              have hctx_vars_in_some : some (GLPVar.reader y) ∈
                  (List.finRange n).flatMap (fun i => termVars (args i)) := by
                simpa [Atom.vars_mk] using ho
              have hctx_vars_in_none : (none : Option (GLPVar V)) ∈
                  (List.finRange n).flatMap (fun i => termVars (args i)) :=
                List.mem_flatMap.mpr ⟨i₀, List.mem_finRange i₀, hi₀⟩
              have hflat_eq : ((List.finRange n).flatMap (fun i => termVars (args i))).flatMap
                  (fun o => termVars (match o with | some w => Term.var w | none => s₁)) =
                  (List.finRange n).flatMap
                    (fun i => (termVars (args i)).flatMap (fun o => termVars
                      (match o with | some w => Term.var w | none => s₁))) := by
                exact List.flatMap_assoc ..
              rw [← hflat_eq] at hflat_nd
              obtain ⟨p₁, p₂, hp_split⟩ := List.append_of_mem hctx_vars_in_some
              have hnone_in_rest : none ∈ p₁ ++ p₂ := by
                rw [hp_split, List.mem_append, List.mem_cons] at hctx_vars_in_none
                rcases hctx_vars_in_none with h1 | h2 | h3
                · exact List.mem_append_left _ h1
                · cases h2
                · exact List.mem_append_right _ h3
              have hperm_opt : (some (GLPVar.reader y) :: (p₁ ++ p₂)).Perm
                  ((List.finRange n).flatMap (fun i => termVars (args i))) := by
                rw [hp_split]; exact List.perm_middle.symm
              have hnd_opt := (perm_flatMap hperm_opt
                (fun o => termVars (match o with
                  | some w => Term.var w
                  | none => s₁))).nodup_iff.mpr hflat_nd
              rw [List.flatMap_cons, termVars_var, List.singleton_append,
                List.nodup_cons] at hnd_opt
              exact hnd_opt.1 (List.mem_flatMap.mpr ⟨none, hnone_in_rest, hocc⟩)
          cases v with
          | writer z => rfl
          | reader z =>
            have hz : z ≠ y := fun h => hv_ne (by rw [h])
            simp [Term.subst, sng, ReaderSubst.toFun_single_reader_of_ne hz]
      obtain ⟨r₂, run₂, hprop₂, hused₂, hsubst₂, hgoals₂⟩ :=
        ih run_mid hprop_mid hsubst₁ hidx_mid ctx hctx_mid hctx_occ
      refine ⟨r₂, run₂, hprop₂, hused₂, hsubst₂, ?_⟩
      rw [hgoals₂]
      change (substIdGoal r₁.goals sng.toFun).set idx _ = _
      rw [hgoals_mid_eq, List.set_set]
  let ctx : Atom L (Option (GLPVar V)) :=
    ga.atom.relabel (fun v => if v = GLPVar.reader x then none else some v)
  have hatom_subst_rel : ∀ (f : Option (GLPVar V) → L.Term (GLPVar V)),
      ctx.subst f = ga.atom.subst (fun v => f (if v = GLPVar.reader x then none else some v)) := by
    intro f
    cases ga with
    | mk id at_ =>
      cases at_ with
      | mk n rel args =>
        simp only [ctx, Atom.relabel_mk, Atom.subst_mk, Atom.mk.injEq, heq_eq_eq, true_and]
        funext i
        induction args i with
        | var v => rfl
        | func g ts ih =>
          simp only [Term.relabel, Term.subst]
          congr 1; funext j; exact ih j
  have hctx_eq : ga.atom = ctx.subst (fun o => match o with
      | some v => Term.var v
      | none => Term.var (.reader x)) := by
    rw [hatom_subst_rel]
    conv_lhs => rw [← Atom.subst_id ga.atom]
    apply Atom.subst_congr
    intro v _
    by_cases hv : v = GLPVar.reader x
    · subst hv; simp
    · simp [hv]
  have hctx_occ : ∃ i, none ∈ termVars (ctx.args i) := by
    cases ga with
    | mk id at_ =>
      cases at_ with
      | mk n rel args =>
        simp only [Atom.vars_mk, List.mem_flatMap] at hx_occ
        rcases hx_occ with ⟨i, _, hi⟩
        refine ⟨i, ?_⟩
        change none ∈ termVars ((args i).relabel
          (fun v => if v = GLPVar.reader x then none else some v))
        rw [termVars_relabel, List.mem_map]
        exact ⟨GLPVar.reader x, hi, by simp⟩
  obtain ⟨r', run', hprop', hused', hsubst', hgoals'⟩ :=
    replay_ctx hres run hprop rfl hidx ctx hctx_eq hctx_occ
  refine ⟨r', run', hprop', hused', hsubst', ?_⟩
  rw [hgoals']
  congr 2
  rw [hatom_subst_rel]
  apply Atom.subst_congr
  intro v _
  by_cases hv : v = GLPVar.reader x
  · subst hv
    simp [ReaderSubst.toFun_single_reader_self]
  · simp only [hv, ↓reduceIte]
    cases v with
    | writer y => rfl
    | reader y =>
      have hy : y ≠ x := fun h => hv (by rw [h])
      rw [ReaderSubst.toFun_single_reader_of_ne hy]

end TermResolution

end Papers.arxiv_2607_21189
