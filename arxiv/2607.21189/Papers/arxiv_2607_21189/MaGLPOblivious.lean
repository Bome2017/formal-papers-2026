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

public import Papers.arxiv_2607_21189.MaGLP

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Basic

/-!
# maGLP Namespace Isolation and Obliviousness

This module proves variable-owner isolation (`maGLP_reachable_localOwnersIn`), agent-ID scoping
(`maGLP_reachable_localAgentIdsIn`), and full safe + live obliviousness (`maGLP_isOblivious`)
for every agent-agnostic maGLP program (Section 5 of `arXiv:2607.21189`).

## Main results

- `LocalOwnersIn`, `maGLP_reachable_localOwnersIn`: every reachable configuration of `P` only
  contains variables owned by agents in `P` (or unmaterialized `anon` slots).
- `LocalAgentIdsIn`, `maGLP_reachable_localAgentIdsIn`: for agent-agnostic `M`, every reachable
  configuration of `P` only contains `agentId` constants in `P`.
- `maGLP_isOblivious`: every agent-agnostic maGLP program yields an oblivious protocol.
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v w z

/-! ### Namespace Isolation, Agent-ID Scoping, and Full Obliviousness -/

section Obliviousness

variable {Ag : Type u} {AppFn : ℕ → Type u} {AppRel : ℕ → Type v} {V : Type w} {Id : Type z}

/-- Local state variable-owner scoping invariant for agent group `P`:
- every variable in `s.res.goals` has owner `none` (only when `s.materialized = false`) or
  `some q` with `q ∈ P`;
- every key and every RHS variable in `s.res.subst` has owner `some q` with `q ∈ P` (never `anon`);
- `netOutVar`, `netInVar`, `userInVar` have owner `some q` with `q ∈ P` whenever materialized (and
  otherwise `none` or `some q` with `q ∈ P`). -/
structure LocalOwnersIn (P : Finset Ag)
    (s : MaGLPLocalState Ag AppFn AppRel V Id) : Prop where
  goals_in : ∀ v ∈ idGoalVars s.res.goals, ∀ q, v.base.owner = some q → q ∈ P
  mat_goals_owned : s.materialized = true →
    ∀ v ∈ idGoalVars s.res.goals, ∃ q ∈ P, v.base.owner = some q
  subst_key_owned : ∀ x t, s.res.subst.map x = some t → ∃ q ∈ P, x.owner = some q
  subst_rhs_owned : ∀ x t, s.res.subst.map x = some t →
    ∀ v ∈ termVars t, ∃ q ∈ P, v.base.owner = some q
  netOut_in : ∀ q, s.netOutVar.owner = some q → q ∈ P
  netIn_in : ∀ q, s.netInVar.owner = some q → q ∈ P
  userIn_in : ∀ q, s.userInVar.owner = some q → q ∈ P
  mat_netOut_owned : s.materialized = true → ∃ q ∈ P, s.netOutVar.owner = some q
  mat_netIn_owned : s.materialized = true → ∃ q ∈ P, s.netInVar.owner = some q
  mat_userIn_owned : s.materialized = true → ∃ q ∈ P, s.userInVar.owner = some q

/-- Local state `agentId`-scoping invariant for agent group `P`: every `agentId` constant in
`s.res.goals` or any RHS of `s.res.subst` lies in `P`. -/
structure LocalAgentIdsIn (P : Finset Ag)
    (s : MaGLPLocalState Ag AppFn AppRel V Id) : Prop where
  goals_in : ∀ g ∈ s.res.goals, ∀ a ∈ atomAgentIds g.atom, a ∈ P
  subst_in : ∀ x t, s.res.subst.map x = some t → ∀ a ∈ termAgentIds t, a ∈ P

private theorem localOwnersIn_init (P : Finset Ag) (initId : Id) :
    LocalOwnersIn P (maGLPInitLocal (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel)
      (V := V) initId) where
  goals_in := by
    intro v hv q hq
    simp only [maGLPInitLocal_res, idGoalVars_cons, idGoalVars_nil, List.append_nil,
      atomVars_maGLPInitAtom, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp at hq
  mat_goals_owned := by intro h; cases h
  subst_key_owned := by intro x t hx; cases hx
  subst_rhs_owned := by intro x t hx; cases hx
  netOut_in := by intro q hq; cases hq
  netIn_in := by intro q hq; cases hq
  userIn_in := by intro q hq; cases hq
  mat_netOut_owned := by intro h; cases h
  mat_netIn_owned := by intro h; cases h
  mat_userIn_owned := by intro h; cases h

private theorem localAgentIdsIn_init (P : Finset Ag) (initId : Id) :
    LocalAgentIdsIn P (maGLPInitLocal (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel)
      (V := V) initId) where
  goals_in := by
    intro g hg a ha
    simp only [maGLPInitLocal_res, List.mem_singleton] at hg
    subst hg
    simp [atomAgentIds_maGLPInitAtom] at ha
  subst_in := by intro x t hx; cases hx

private theorem localOwnersIn_materialize {P : Finset Ag} {p : Ag} (hp : p ∈ P)
    {s : MaGLPLocalState Ag AppFn AppRel V Id} (hs : LocalOwnersIn P s) :
    LocalOwnersIn P (materializeLocal p s) ∧ (materializeLocal p s).materialized = true := by
  cases hmat : s.materialized with
  | true => rw [materializeLocal_of_true hmat]; exact ⟨hs, hmat⟩
  | false =>
    have hgoals_owned : ∀ v ∈ idGoalVars (materializeLocal p s).res.goals,
        ∃ q ∈ P, v.base.owner = some q := by
      intro v hv
      rw [materializeLocal_goals_of_false p hmat, mem_idGoalVars_iff] at hv
      rcases hv with ⟨g', hg', hgv⟩
      rw [List.mem_map] at hg'
      rcases hg' with ⟨g, hg, rfl⟩
      rw [Atom.vars_relabel, List.mem_map] at hgv
      rcases hgv with ⟨u, hu, rfl⟩
      rw [materializeGLPVar_base, materializeBase_owner]
      cases hou : u.base.owner with
      | none => exact ⟨p, hp, rfl⟩
      | some r =>
        exact ⟨r, hs.goals_in u (mem_idGoalVars_iff.mpr ⟨g, hg, hu⟩) r hou, rfl⟩
    have hbase_owned : ∀ x : AgentVar Ag V, (∀ q, x.owner = some q → q ∈ P) →
        ∃ q ∈ P, (materializeBase p x).owner = some q := by
      intro x hx
      rw [materializeBase_owner]
      cases ho : x.owner with
      | none => exact ⟨p, hp, rfl⟩
      | some r => exact ⟨r, hx r ho, rfl⟩
    refine ⟨{
      goals_in := fun v hv q hq => by
        obtain ⟨r, hr, hEq⟩ := hgoals_owned v hv
        rw [hq] at hEq; exact (Option.some.inj hEq) ▸ hr
      mat_goals_owned := fun _ => hgoals_owned
      subst_key_owned := fun x t hx => by
        rw [materializeLocal_subst_map_of_false p hmat] at hx
        cases hm : s.res.subst.map x with
        | none => simp [hm] at hx
        | some t₀ => exact hs.subst_key_owned x t₀ hm
      subst_rhs_owned := fun x t hx v hv => by
        rw [materializeLocal_subst_map_of_false p hmat] at hx
        cases hm : s.res.subst.map x with
        | none => simp [hm] at hx
        | some t₀ =>
          simp only [hm, Option.map_some, Option.some.injEq] at hx
          subst hx
          rw [termVars_relabel, List.mem_map] at hv
          rcases hv with ⟨u, hu, rfl⟩
          obtain ⟨r, hr, hru⟩ := hs.subst_rhs_owned x t₀ hm u hu
          rw [materializeGLPVar_base, materializeBase_owner, hru]
          exact ⟨r, hr, rfl⟩
      netOut_in := fun q hq => by
        rw [materializeLocal_netOutVar_of_false p hmat] at hq
        obtain ⟨r, hr, hEq⟩ := hbase_owned s.netOutVar hs.netOut_in
        rw [hq] at hEq; exact (Option.some.inj hEq) ▸ hr
      netIn_in := fun q hq => by
        rw [materializeLocal_netInVar_of_false p hmat] at hq
        obtain ⟨r, hr, hEq⟩ := hbase_owned s.netInVar hs.netIn_in
        rw [hq] at hEq; exact (Option.some.inj hEq) ▸ hr
      userIn_in := fun q hq => by
        rw [materializeLocal_userInVar_of_false p hmat] at hq
        obtain ⟨r, hr, hEq⟩ := hbase_owned s.userInVar hs.userIn_in
        rw [hq] at hEq; exact (Option.some.inj hEq) ▸ hr
      mat_netOut_owned := fun _ => by
        rw [materializeLocal_netOutVar_of_false p hmat]; exact hbase_owned s.netOutVar hs.netOut_in
      mat_netIn_owned := fun _ => by
        rw [materializeLocal_netInVar_of_false p hmat]; exact hbase_owned s.netInVar hs.netIn_in
      mat_userIn_owned := fun _ => by
        rw [materializeLocal_userInVar_of_false p hmat]
        exact hbase_owned s.userInVar hs.userIn_in },
      materializeLocal_materialized p s⟩

private theorem localAgentIdsIn_materialize {P : Finset Ag} (p : Ag)
    {s : MaGLPLocalState Ag AppFn AppRel V Id} (hs : LocalAgentIdsIn P s) :
    LocalAgentIdsIn P (materializeLocal p s) := by
  cases hmat : s.materialized with
  | true => rw [materializeLocal_of_true hmat]; exact hs
  | false =>
    refine ⟨?_, ?_⟩
    · intro g hg a ha
      rw [materializeLocal_goals_of_false p hmat, List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      rw [atomAgentIds_relabel] at ha
      exact hs.goals_in g₀ hg₀ a ha
    · intro x t hx a ha
      rw [materializeLocal_subst_map_of_false p hmat] at hx
      cases hm : s.res.subst.map x with
      | none => simp [hm] at hx
      | some t₀ =>
        simp only [hm, Option.map_some, Option.some.injEq] at hx
        subst hx
        rw [termAgentIds_relabel] at ha
        exact hs.subst_in x t₀ hm a ha

private theorem localOwnersIn_step [DecidableEq Ag] [DecidableEq V]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)} {initId : Id}
    {P : Finset Ag} {c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (hinv : ∀ p : P, LocalOwnersIn P (c p))
    (hstep : (maGLPMTS M initId P).ts.step c c') :
    ∀ p : P, LocalOwnersIn P (c' p) := by
  rcases hstep with ⟨t, htR, hsub, hcl⟩
  have hkeep : ∀ p : P, p.1 ∉ t.participants → LocalOwnersIn P (c' p) := by
    intro p hnot; rw [← hcl.2 p hnot]; exact hinv p
  rcases htR with ⟨p, hp_part, ⟨d⟩⟩ | ⟨p, q, hpq_part, ⟨d⟩⟩ |
    ⟨p, q, hpq_part, ⟨d⟩⟩ | ⟨p, hp_part, ⟨d⟩⟩
  · -- Case 1: Reduce `p`
    have hpP : p ∈ P := hsub (hp_part ▸ Finset.mem_singleton_self p)
    have hsrc := (hcl.1 p (hp_part ▸ Finset.mem_singleton_self p)).1
    have hdst := (hcl.1 p (hp_part ▸ Finset.mem_singleton_self p)).2
    let d' : MaGLPReduceStep M p (c ⟨p, hpP⟩) (c' ⟨p, hpP⟩) := hsrc ▸ hdst ▸ d
    let sm := materializeLocal p (c ⟨p, hpP⟩)
    obtain ⟨hsm_own, hsm_mat⟩ := localOwnersIn_materialize hpP (hinv ⟨p, hpP⟩)
    let c₁ := d'.step.clause.relabel d'.step.rename.apply
    have hc₁_own : ∀ v ∈ c₁.vars, v.base.owner = some p := by
      intro v hv
      rw [Clause.vars_relabel, List.mem_map] at hv
      rcases hv with ⟨u, hu, rfl⟩
      rw [d'.step.rename.base_apply u]
      exact d'.rename_owned u hu
    have hgoal_mem_sm : d'.step.goal ∈ sm.res.goals := List.mem_of_getElem? d'.step.goal_mem
    have hdom_own : ∀ x ∈ d'.step.mgu.dom, ∃ r ∈ P, x.owner = some r := by
      intro x hx
      rcases WriterSubst.mem_dom_of_isWriterMGU d'.step.is_mgu hx with hxA | hxH
      · have hv_sm : GLPVar.writer x ∈ idGoalVars sm.res.goals :=
          List.mem_flatMap.mpr ⟨d'.step.goal.atom,
            List.mem_map.mpr ⟨d'.step.goal, hgoal_mem_sm, rfl⟩, hxA⟩
        exact hsm_own.mat_goals_owned hsm_mat (.writer x) hv_sm
      · exact ⟨p, hpP, hc₁_own (.writer x) (List.mem_append_left _ hxH)⟩
    have hmgu_rhs_own : ∀ x s, (x, s) ∈ d'.step.mgu.bindings →
        ∀ v ∈ termVars s, ∃ r ∈ P, v.base.owner = some r := by
      intro x s hxs v hv
      have hx_dom : x ∈ d'.step.mgu.dom := List.mem_map.mpr ⟨(x, s), hxs, rfl⟩
      have hxAH := WriterSubst.mem_dom_of_isWriterMGU d'.step.is_mgu hx_dom
      have hapart_ah : VarsApart d'.step.goal.atom.vars c₁.head.vars := by
        rw [varsApart_iff]
        intro v₁ hv₁ v₂ hv₂ hEq
        exact (varsApart_iff c₁.vars d'.step.goal.atom.vars).mp d'.step.apart_goal
          v₂ (List.mem_append_left _ hv₂) v₁ hv₁ hEq.symm
      rcases WriterSubst.mem_vars_of_unifier_rhs d'.step.is_mgu.unifies hapart_ah hxs hxAH hv with
          hvA | hvH
      · have hv_sm : v ∈ idGoalVars sm.res.goals :=
          List.mem_flatMap.mpr ⟨d'.step.goal.atom,
            List.mem_map.mpr ⟨d'.step.goal, hgoal_mem_sm, rfl⟩, hvA⟩
        exact hsm_own.mat_goals_owned hsm_mat v hv_sm
      · exact ⟨p, hpP, hc₁_own v (List.mem_append_left _ hvH)⟩
    have hgoals_owned : ∀ v ∈ idGoalVars (c' ⟨p, hpP⟩).res.goals,
        ∃ r ∈ P, v.base.owner = some r := by
      intro v hv
      rw [d'.step.goals_eq, idGoalVars_subst, List.mem_flatMap] at hv
      rcases hv with ⟨w, hw, hvw⟩
      have hw_owned : ∃ r ∈ P, w.base.owner = some r := by
        rw [idGoalVars_append, idGoalVars_zipWith d'.step.bodyIds_len, List.mem_append] at hw
        rcases hw with hrem | hbody
        · rw [mem_idGoalVars_iff] at hrem
          rcases hrem with ⟨g, hg, hwg⟩
          have hw_sm : w ∈ idGoalVars sm.res.goals :=
            mem_idGoalVars_iff.mpr ⟨g, (listRemoveAt_sublist sm.res.goals _).subset hg, hwg⟩
          exact hsm_own.mat_goals_owned hsm_mat w hw_sm
        · exact ⟨p, hpP, hc₁_own w (List.mem_append_right _ hbody)⟩
      cases w with
      | reader _ =>
        simp only [WriterSubst.toFun_reader, termVars_var, List.mem_singleton] at hvw
        subst hvw; exact hw_owned
      | writer y =>
        cases hl : d'.step.mgu.lookup y with
        | none =>
          rw [WriterSubst.toFun_writer_of_not_mem ((d'.step.mgu.lookup_eq_none_iff y).mp hl),
            termVars_var, List.mem_singleton] at hvw
          subst hvw; exact hw_owned
        | some s =>
          have hys := (d'.step.mgu.lookup_eq_some_iff y s).mp hl
          rw [WriterSubst.toFun_writer_of_mem hys] at hvw
          exact hmgu_rhs_own y s hys v hvw
    have hsp'_own : LocalOwnersIn P (c' ⟨p, hpP⟩) :=
      { goals_in := fun v hv r hr => by
          obtain ⟨r', hr', hEq⟩ := hgoals_owned v hv
          rw [hr] at hEq; exact (Option.some.inj hEq) ▸ hr'
        mat_goals_owned := fun _ => hgoals_owned
        subst_key_owned := fun x s hxs => by
          rw [d'.step.subst_eq] at hxs
          cases hm : sm.res.subst.map x with
          | some s₀ => exact hsm_own.subst_key_owned x s₀ hm
          | none =>
            rw [ReaderSubst.comp_map_of_none hm, ReaderSubst.ofWriterSubst_map] at hxs
            have hmem := (d'.step.mgu.lookup_eq_some_iff x s).mp hxs
            exact hdom_own x (List.mem_map.mpr ⟨(x, s), hmem, rfl⟩)
        subst_rhs_owned := fun x s hxs v hv => by
          rw [d'.step.subst_eq] at hxs
          cases hm : sm.res.subst.map x with
          | none =>
            rw [ReaderSubst.comp_map_of_none hm, ReaderSubst.ofWriterSubst_map] at hxs
            exact hmgu_rhs_own x s ((d'.step.mgu.lookup_eq_some_iff x s).mp hxs) v hv
          | some s₀ =>
            rw [ReaderSubst.comp_map_of_some hm, Option.some.injEq] at hxs
            subst hxs
            rw [termVars_subst, List.mem_flatMap] at hv
            rcases hv with ⟨w, hw, hvw⟩
            cases w with
            | writer y =>
              simp only [ReaderSubst.toFun_writer, termVars_var, List.mem_singleton] at hvw
              subst hvw; exact hsm_own.subst_rhs_owned x s₀ hm (.writer y) hw
            | reader y =>
              cases hl : d'.step.mgu.lookup y with
              | none =>
                have hnone : (ReaderSubst.ofWriterSubst d'.step.mgu).map y = none := by
                  rw [ReaderSubst.ofWriterSubst_map]; exact hl
                rw [ReaderSubst.toFun_reader_of_none hnone, termVars_var, List.mem_singleton] at hvw
                subst hvw; exact hsm_own.subst_rhs_owned x s₀ hm (.reader y) hw
              | some u =>
                have hsome : (ReaderSubst.ofWriterSubst d'.step.mgu).map y = some u := by
                  rw [ReaderSubst.ofWriterSubst_map]; exact hl
                rw [ReaderSubst.toFun_reader_of_some hsome] at hvw
                exact hmgu_rhs_own y u ((d'.step.mgu.lookup_eq_some_iff y u).mp hl) v hvw
        netOut_in := d'.netOut_eq ▸ hsm_own.netOut_in
        netIn_in := d'.netIn_eq ▸ hsm_own.netIn_in
        userIn_in := d'.userIn_eq ▸ hsm_own.userIn_in
        mat_netOut_owned := fun _ => d'.netOut_eq ▸ hsm_own.mat_netOut_owned hsm_mat
        mat_netIn_owned := fun _ => d'.netIn_eq ▸ hsm_own.mat_netIn_owned hsm_mat
        mat_userIn_owned := fun _ => d'.userIn_eq ▸ hsm_own.mat_userIn_owned hsm_mat }
    intro x
    by_cases hxp : x.1 = p
    · exact (Subtype.ext hxp : x = ⟨p, hpP⟩) ▸ hsp'_own
    · exact hkeep x (by rw [hp_part]; simp [hxp])
  · -- Case 2: Communicate `p` to `q`
    have hpP : p ∈ P := hsub (hpq_part ▸ Finset.mem_insert_self p {q})
    have hqP : q ∈ P := hsub (hpq_part ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have hsrcp := (hcl.1 p (hpq_part ▸ Finset.mem_insert_self p {q})).1
    have hdstp := (hcl.1 p (hpq_part ▸ Finset.mem_insert_self p {q})).2
    have hsrcq := (hcl.1 q (hpq_part ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
    have hdstq := (hcl.1 q (hpq_part ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
    let d' : MaGLPCommStep p q (c ⟨p, hpP⟩) (c ⟨q, hqP⟩) (c' ⟨p, hpP⟩) (c' ⟨q, hqP⟩) :=
      hsrcp ▸ hsrcq ▸ hdstp ▸ hdstq ▸ d
    let smp := materializeLocal p (c ⟨p, hpP⟩)
    let smq := materializeLocal q (c ⟨q, hqP⟩)
    obtain ⟨hsmp_own, hsmp_mat⟩ := localOwnersIn_materialize hpP (hinv ⟨p, hpP⟩)
    obtain ⟨hsmq_own, hsmq_mat⟩ := localOwnersIn_materialize hqP (hinv ⟨q, hqP⟩)
    have hq_goals_owned : ∀ v ∈ idGoalVars (c' ⟨q, hqP⟩).res.goals,
        ∃ r ∈ P, v.base.owner = some r := by
      intro v hv
      rw [d'.goals_q_eq, idGoalVars_subst, List.mem_flatMap] at hv
      rcases hv with ⟨w, hw, hvw⟩
      cases w with
      | writer y =>
        simp only [ReaderSubst.toFun_writer, termVars_var, List.mem_singleton] at hvw
        subst hvw; exact hsmq_own.mat_goals_owned hsmq_mat (.writer y) hw
      | reader y =>
        by_cases hy : y = d'.var
        · subst hy
          rw [ReaderSubst.toFun_single_reader_self] at hvw
          exact hsmp_own.subst_rhs_owned d'.var d'.term d'.mem_subst v hvw
        · rw [ReaderSubst.toFun_single_reader_of_ne hy, termVars_var, List.mem_singleton] at hvw
          subst hvw; exact hsmq_own.mat_goals_owned hsmq_mat (.reader y) hw
    have hp_subst_key : ∀ x s, (c' ⟨p, hpP⟩).res.subst.map x = some s →
        ∃ r ∈ P, x.owner = some r := by
      intro x s hxs
      rw [d'.subst_p_eq] at hxs
      by_cases hx : x = d'.var
      · subst hx; rw [ReaderSubst.erase_map_self] at hxs; cases hxs
      · rw [ReaderSubst.erase_map_of_ne _ hx] at hxs
        exact hsmp_own.subst_key_owned x s hxs
    have hp_subst_rhs : ∀ x s, (c' ⟨p, hpP⟩).res.subst.map x = some s →
        ∀ v ∈ termVars s, ∃ r ∈ P, v.base.owner = some r := by
      intro x s hxs v hv
      rw [d'.subst_p_eq] at hxs
      by_cases hx : x = d'.var
      · subst hx; rw [ReaderSubst.erase_map_self] at hxs; cases hxs
      · rw [ReaderSubst.erase_map_of_ne _ hx] at hxs
        exact hsmp_own.subst_rhs_owned x s hxs v hv
    have hsp'_own : LocalOwnersIn P (c' ⟨p, hpP⟩) :=
      { goals_in := fun v hv r hr => by
          by_cases hpq : p = q
          · have hvq : v ∈ idGoalVars (c' ⟨q, hqP⟩).res.goals := by
              simpa [hpq] using hv
            obtain ⟨r', hr', hEq⟩ := hq_goals_owned v hvq
            rw [hr] at hEq; exact (Option.some.inj hEq) ▸ hr'
          · simp only [d'.goals_p_eq, hpq, ↓reduceIte] at hv
            exact hsmp_own.goals_in v hv r hr
        mat_goals_owned := fun _ v hv => by
          by_cases hpq : p = q
          · have hvq : v ∈ idGoalVars (c' ⟨q, hqP⟩).res.goals := by
              simpa [hpq] using hv
            exact hq_goals_owned v hvq
          · simp only [d'.goals_p_eq, hpq, ↓reduceIte] at hv
            exact hsmp_own.mat_goals_owned hsmp_mat v hv
        subst_key_owned := hp_subst_key
        subst_rhs_owned := hp_subst_rhs
        netOut_in := d'.netOut_p_eq ▸ hsmp_own.netOut_in
        netIn_in := d'.netIn_p_eq ▸ hsmp_own.netIn_in
        userIn_in := d'.userIn_p_eq ▸ hsmp_own.userIn_in
        mat_netOut_owned := fun _ => d'.netOut_p_eq ▸ hsmp_own.mat_netOut_owned hsmp_mat
        mat_netIn_owned := fun _ => d'.netIn_p_eq ▸ hsmp_own.mat_netIn_owned hsmp_mat
        mat_userIn_owned := fun _ => d'.userIn_p_eq ▸ hsmp_own.mat_userIn_owned hsmp_mat }
    have hsq'_own : LocalOwnersIn P (c' ⟨q, hqP⟩) :=
      { goals_in := fun v hv r hr => by
          obtain ⟨r', hr', hEq⟩ := hq_goals_owned v hv
          rw [hr] at hEq; exact (Option.some.inj hEq) ▸ hr'
        mat_goals_owned := fun _ => hq_goals_owned
        subst_key_owned := fun x s hxs => by
          rw [d'.subst_q_eq] at hxs
          split at hxs
          · exact hp_subst_key x s (d'.subst_p_eq ▸ hxs)
          · exact hsmq_own.subst_key_owned x s hxs
        subst_rhs_owned := fun x s hxs v hv => by
          rw [d'.subst_q_eq] at hxs
          split at hxs
          · exact hp_subst_rhs x s (d'.subst_p_eq ▸ hxs) v hv
          · exact hsmq_own.subst_rhs_owned x s hxs v hv
        netOut_in := d'.netOut_q_eq ▸ hsmq_own.netOut_in
        netIn_in := d'.netIn_q_eq ▸ hsmq_own.netIn_in
        userIn_in := d'.userIn_q_eq ▸ hsmq_own.userIn_in
        mat_netOut_owned := fun _ => d'.netOut_q_eq ▸ hsmq_own.mat_netOut_owned hsmq_mat
        mat_netIn_owned := fun _ => d'.netIn_q_eq ▸ hsmq_own.mat_netIn_owned hsmq_mat
        mat_userIn_owned := fun _ => d'.userIn_q_eq ▸ hsmq_own.mat_userIn_owned hsmq_mat }
    intro x
    by_cases hxp : x.1 = p
    · exact (Subtype.ext hxp : x = ⟨p, hpP⟩) ▸ hsp'_own
    · by_cases hxq : x.1 = q
      · exact (Subtype.ext hxq : x = ⟨q, hqP⟩) ▸ hsq'_own
      · exact hkeep x (by rw [hpq_part]; simp [hxp, hxq])
  · -- Case 3: Cold-call `p` to `q`
    have hpP : p ∈ P := hsub (hpq_part ▸ Finset.mem_insert_self p {q})
    have hqP : q ∈ P := hsub (hpq_part ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have hsrcp := (hcl.1 p (hpq_part ▸ Finset.mem_insert_self p {q})).1
    have hdstp := (hcl.1 p (hpq_part ▸ Finset.mem_insert_self p {q})).2
    have hsrcq := (hcl.1 q (hpq_part ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
    have hdstq := (hcl.1 q (hpq_part ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
    let d' : MaGLPColdCallStep p q (c ⟨p, hpP⟩) (c ⟨q, hqP⟩) (c' ⟨p, hpP⟩) (c' ⟨q, hqP⟩) :=
      hsrcp ▸ hsrcq ▸ hdstp ▸ hdstq ▸ d
    let smp := materializeLocal p (c ⟨p, hpP⟩)
    let smq := materializeLocal q (c ⟨q, hqP⟩)
    obtain ⟨hsmp_own, hsmp_mat⟩ := localOwnersIn_materialize hpP (hinv ⟨p, hpP⟩)
    obtain ⟨hsmq_own, hsmq_mat⟩ := localOwnersIn_materialize hqP (hinv ⟨q, hqP⟩)
    have hres_var_owned : ∀ v ∈ termVars
        (mgCons (mgMsg (mgAgentId q) d'.payload) (Term.var (.reader d'.nextOut))),
        ∃ r ∈ P, v.base.owner = some r := by
      intro v hv
      rcases d'.resolve.vars_subset v hv with hraw | ⟨x, u, hxu, hvu⟩
      · exact hsmp_own.subst_rhs_owned smp.netOutVar d'.rawOut d'.mem_netOut v hraw
      · by_cases hx : x = smp.netOutVar
        · subst hx; rw [ReaderSubst.erase_map_self] at hxu; cases hxu
        · rw [ReaderSubst.erase_map_of_ne _ hx] at hxu
          exact hsmp_own.subst_rhs_owned x u hxu v hvu
    have hnextOut_owned : ∃ r ∈ P, d'.nextOut.owner = some r :=
      hres_var_owned (.reader d'.nextOut) (by simp [termVars_mgCons, termVars_var])
    have hpayload_owned : ∀ v ∈ termVars d'.payload, ∃ r ∈ P, v.base.owner = some r := by
      intro v hv
      exact hres_var_owned v (by simp [termVars_mgCons, termVars_mgMsg, hv])
    have hsp'_own : LocalOwnersIn P (c' ⟨p, hpP⟩) :=
      { goals_in := d'.goals_p_eq ▸ hsmp_own.goals_in
        mat_goals_owned := fun _ => d'.goals_p_eq ▸ hsmp_own.mat_goals_owned hsmp_mat
        subst_key_owned := fun x s hxs => by
          rw [d'.subst_p_eq] at hxs
          have hxs1 := d'.resolve.subst_subset x s hxs
          by_cases hx : x = smp.netOutVar
          · subst hx; rw [ReaderSubst.erase_map_self] at hxs1; cases hxs1
          · rw [ReaderSubst.erase_map_of_ne _ hx] at hxs1
            exact hsmp_own.subst_key_owned x s hxs1
        subst_rhs_owned := fun x s hxs v hv => by
          rw [d'.subst_p_eq] at hxs
          have hxs1 := d'.resolve.subst_subset x s hxs
          by_cases hx : x = smp.netOutVar
          · subst hx; rw [ReaderSubst.erase_map_self] at hxs1; cases hxs1
          · rw [ReaderSubst.erase_map_of_ne _ hx] at hxs1
            exact hsmp_own.subst_rhs_owned x s hxs1 v hv
        netOut_in := fun r hr => by
          rw [d'.netOut_p_eq] at hr
          obtain ⟨r', hr', hEq⟩ := hnextOut_owned
          rw [hr] at hEq; exact (Option.some.inj hEq) ▸ hr'
        netIn_in := d'.netIn_p_eq ▸ hsmp_own.netIn_in
        userIn_in := d'.userIn_p_eq ▸ hsmp_own.userIn_in
        mat_netOut_owned := fun _ => d'.netOut_p_eq ▸ hnextOut_owned
        mat_netIn_owned := fun _ => d'.netIn_p_eq ▸ hsmp_own.mat_netIn_owned hsmp_mat
        mat_userIn_owned := fun _ => d'.userIn_p_eq ▸ hsmp_own.mat_userIn_owned hsmp_mat }
    have hsq'_own : LocalOwnersIn P (c' ⟨q, hqP⟩) :=
      { goals_in := d'.goals_q_eq ▸ hsmq_own.goals_in
        mat_goals_owned := fun _ => d'.goals_q_eq ▸ hsmq_own.mat_goals_owned hsmq_mat
        subst_key_owned := fun x s hxs => by
          rw [d'.subst_q_eq] at hxs
          by_cases hx : x = smq.netInVar
          · subst hx; exact hsmq_own.mat_netIn_owned hsmq_mat
          · rw [ReaderSubst.insert_map_of_ne _ hx] at hxs
            exact hsmq_own.subst_key_owned x s hxs
        subst_rhs_owned := fun x s hxs v hv => by
          rw [d'.subst_q_eq] at hxs
          by_cases hx : x = smq.netInVar
          · subst hx
            rw [ReaderSubst.insert_map_self, Option.some.injEq] at hxs
            subst hxs
            simp only [termVars_mgCons, termVars_mgMsg, termVars_mgAgentId, termVars_var,
              List.nil_append, List.mem_append, List.mem_singleton] at hv
            rcases hv with hpay | rfl
            · exact hpayload_owned v hpay
            · exact ⟨q, hqP, d'.nextIn_owned⟩
          · rw [ReaderSubst.insert_map_of_ne _ hx] at hxs
            exact hsmq_own.subst_rhs_owned x s hxs v hv
        netOut_in := d'.netOut_q_eq ▸ hsmq_own.netOut_in
        netIn_in := fun r hr => by
          rw [d'.netIn_q_eq, d'.nextIn_owned] at hr
          exact (Option.some.inj hr) ▸ hqP
        userIn_in := d'.userIn_q_eq ▸ hsmq_own.userIn_in
        mat_netOut_owned := fun _ => d'.netOut_q_eq ▸ hsmq_own.mat_netOut_owned hsmq_mat
        mat_netIn_owned := fun _ => d'.netIn_q_eq ▸ ⟨q, hqP, d'.nextIn_owned⟩
        mat_userIn_owned := fun _ => d'.userIn_q_eq ▸ hsmq_own.mat_userIn_owned hsmq_mat }
    intro x
    by_cases hxp : x.1 = p
    · exact (Subtype.ext hxp : x = ⟨p, hpP⟩) ▸ hsp'_own
    · by_cases hxq : x.1 = q
      · exact (Subtype.ext hxq : x = ⟨q, hqP⟩) ▸ hsq'_own
      · exact hkeep x (by rw [hpq_part]; simp [hxp, hxq])
  · -- Case 4: UserSend `p`
    have hpP : p ∈ P := hsub (hp_part ▸ Finset.mem_singleton_self p)
    have hsrc := (hcl.1 p (hp_part ▸ Finset.mem_singleton_self p)).1
    have hdst := (hcl.1 p (hp_part ▸ Finset.mem_singleton_self p)).2
    let d' : MaGLPUserSendStep P p (c ⟨p, hpP⟩) (c' ⟨p, hpP⟩) := hsrc ▸ hdst ▸ d
    let sm := materializeLocal p (c ⟨p, hpP⟩)
    obtain ⟨hsm_own, hsm_mat⟩ := localOwnersIn_materialize hpP (hinv ⟨p, hpP⟩)
    have hsp'_own : LocalOwnersIn P (c' ⟨p, hpP⟩) :=
      { goals_in := d'.goals_eq ▸ hsm_own.goals_in
        mat_goals_owned := fun _ => d'.goals_eq ▸ hsm_own.mat_goals_owned hsm_mat
        subst_key_owned := fun x s hxs => by
          rw [d'.subst_eq] at hxs
          by_cases hx : x = sm.userInVar
          · subst hx; exact hsm_own.mat_userIn_owned hsm_mat
          · rw [ReaderSubst.insert_map_of_ne _ hx] at hxs
            exact hsm_own.subst_key_owned x s hxs
        subst_rhs_owned := fun x s hxs v hv => by
          rw [d'.subst_eq] at hxs
          by_cases hx : x = sm.userInVar
          · subst hx
            rw [ReaderSubst.insert_map_self, Option.some.injEq] at hxs
            subst hxs
            simp only [termVars_mgCons, termVars_var, List.mem_append, List.mem_singleton] at hv
            rcases hv with hmsg | rfl
            · exact ⟨p, hpP, d'.msg_vars_owned v hmsg⟩
            · exact ⟨p, hpP, d'.nextUserIn_owned⟩
          · rw [ReaderSubst.insert_map_of_ne _ hx] at hxs
            exact hsm_own.subst_rhs_owned x s hxs v hv
        netOut_in := d'.netOut_eq ▸ hsm_own.netOut_in
        netIn_in := d'.netIn_eq ▸ hsm_own.netIn_in
        userIn_in := fun r hr => by
          rw [d'.userIn_eq, d'.nextUserIn_owned] at hr
          exact (Option.some.inj hr) ▸ hpP
        mat_netOut_owned := fun _ => d'.netOut_eq ▸ hsm_own.mat_netOut_owned hsm_mat
        mat_netIn_owned := fun _ => d'.netIn_eq ▸ hsm_own.mat_netIn_owned hsm_mat
        mat_userIn_owned := fun _ => d'.userIn_eq ▸ ⟨p, hpP, d'.nextUserIn_owned⟩ }
    intro x
    by_cases hxp : x.1 = p
    · exact (Subtype.ext hxp : x = ⟨p, hpP⟩) ▸ hsp'_own
    · exact hkeep x (by rw [hp_part]; simp [hxp])

private theorem localAgentIdsIn_step [DecidableEq Ag] [DecidableEq V]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)} {initId : Id}
    (hagn : AgentAgnosticProgram M)
    {P : Finset Ag} {c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (hinv : ∀ p : P, LocalAgentIdsIn P (c p))
    (hstep : (maGLPMTS M initId P).ts.step c c') :
    ∀ p : P, LocalAgentIdsIn P (c' p) := by
  rcases hstep with ⟨t, htR, hsub, hcl⟩
  have hkeep : ∀ p : P, p.1 ∉ t.participants → LocalAgentIdsIn P (c' p) := by
    intro p hnot; rw [← hcl.2 p hnot]; exact hinv p
  rcases htR with ⟨p, hp_part, ⟨d⟩⟩ | ⟨p, q, hpq_part, ⟨d⟩⟩ |
    ⟨p, q, hpq_part, ⟨d⟩⟩ | ⟨p, hp_part, ⟨d⟩⟩
  · -- Case 1: Reduce `p`
    have hpP : p ∈ P := hsub (hp_part ▸ Finset.mem_singleton_self p)
    have hsrc := (hcl.1 p (hp_part ▸ Finset.mem_singleton_self p)).1
    have hdst := (hcl.1 p (hp_part ▸ Finset.mem_singleton_self p)).2
    let d' : MaGLPReduceStep M p (c ⟨p, hpP⟩) (c' ⟨p, hpP⟩) := hsrc ▸ hdst ▸ d
    let sm := materializeLocal p (c ⟨p, hpP⟩)
    have hsm_ag := localAgentIdsIn_materialize p (hinv ⟨p, hpP⟩)
    let c₁ := d'.step.clause.relabel d'.step.rename.apply
    have hc₁_ag : clauseAgentIds c₁ = [] := by
      rw [clauseAgentIds_relabel]
      exact (agentAgnosticProgram_iff M).mp hagn d'.step.clause
        (List.mem_of_getElem? d'.step.clause_mem)
    have hc₁_head_ag : atomAgentIds c₁.head = [] := (List.append_eq_nil_iff.mp hc₁_ag).1
    have hc₁_body_ag : ∀ b ∈ c₁.body, atomAgentIds b = [] := by
      intro b hb
      have hnil := (List.append_eq_nil_iff.mp hc₁_ag).2
      rw [List.flatMap_eq_nil_iff] at hnil
      exact hnil b hb
    have hgoal_mem_sm : d'.step.goal ∈ sm.res.goals := List.mem_of_getElem? d'.step.goal_mem
    have hmgu_ag : ∀ x s, (x, s) ∈ d'.step.mgu.bindings → ∀ a ∈ termAgentIds s, a ∈ P := by
      intro x s hxs a ha
      rcases mem_atomAgentIds_of_isWriterMGU_rhs d'.step.is_mgu hxs ha with haA | haH
      · exact hsm_ag.goals_in d'.step.goal hgoal_mem_sm a haA
      · rw [hc₁_head_ag] at haH; cases haH
    have hmgu_toFun_ag : ∀ v, ∀ a ∈ termAgentIds (d'.step.mgu.toFun v), a ∈ P := by
      intro v a ha
      cases v with
      | reader _ => cases ha
      | writer y =>
        cases hl : d'.step.mgu.lookup y with
        | none =>
          rw [WriterSubst.toFun_writer_of_not_mem ((d'.step.mgu.lookup_eq_none_iff y).mp hl)] at ha
          cases ha
        | some s =>
          have hmem := (d'.step.mgu.lookup_eq_some_iff y s).mp hl
          rw [WriterSubst.toFun_writer_of_mem hmem] at ha
          exact hmgu_ag y s hmem a ha
    have hsp'_ag : LocalAgentIdsIn P (c' ⟨p, hpP⟩) :=
      { goals_in := fun g hg a ha => by
          rw [d'.step.goals_eq, mem_substIdGoal_iff] at hg
          rcases hg with ⟨g₀, hg₀, rfl⟩
          rcases mem_atomAgentIds_subst d'.step.mgu.toFun g₀.atom ha with h1 | ⟨v, _, hav⟩
          · rcases List.mem_append.mp hg₀ with hrem | hbody
            · exact hsm_ag.goals_in g₀ ((listRemoveAt_sublist sm.res.goals _).subset hrem) a h1
            · have hb : g₀.atom ∈ c₁.body := by
                have aux : ∀ (ids : List Id) (bs : Goal (MaGLPLang Ag AppFn AppRel)
                    (GLPVar (AgentVar Ag V))), ids.length = bs.length →
                    g₀ ∈ ids.zipWith IdAtom.mk bs → g₀.atom ∈ bs := by
                  intro ids
                  induction ids with
                  | nil => intro bs hlen hm; cases bs <;> simp at hlen hm
                  | cons hd tl ih =>
                    intro bs hlen hm
                    cases bs with
                    | nil => simp at hlen
                    | cons b0 brest =>
                      simp only [List.length_cons, Nat.succ.injEq] at hlen
                      rcases List.mem_cons.mp hm with rfl | htl
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem b0 (ih brest hlen htl)
                exact aux d'.step.bodyIds c₁.body d'.step.bodyIds_len hbody
              rw [hc₁_body_ag g₀.atom hb] at h1; cases h1
          · exact hmgu_toFun_ag v a hav
        subst_in := fun x s hxs a ha => by
          rw [d'.step.subst_eq] at hxs
          cases hm : sm.res.subst.map x with
          | none =>
            rw [ReaderSubst.comp_map_of_none hm, ReaderSubst.ofWriterSubst_map] at hxs
            exact hmgu_ag x s ((d'.step.mgu.lookup_eq_some_iff x s).mp hxs) a ha
          | some s₀ =>
            rw [ReaderSubst.comp_map_of_some hm, Option.some.injEq] at hxs
            subst hxs
            rcases mem_termAgentIds_subst _ s₀ ha with h1 | ⟨v, _, hav⟩
            · exact hsm_ag.subst_in x s₀ hm a h1
            · cases v with
              | writer _ => cases hav
              | reader y =>
                cases hl : d'.step.mgu.lookup y with
                | none =>
                  have hnone : (ReaderSubst.ofWriterSubst d'.step.mgu).map y = none := by
                    rw [ReaderSubst.ofWriterSubst_map]; exact hl
                  rw [ReaderSubst.toFun_reader_of_none hnone] at hav; cases hav
                | some u =>
                  have hsome : (ReaderSubst.ofWriterSubst d'.step.mgu).map y = some u := by
                    rw [ReaderSubst.ofWriterSubst_map]; exact hl
                  rw [ReaderSubst.toFun_reader_of_some hsome] at hav
                  exact hmgu_ag y u ((d'.step.mgu.lookup_eq_some_iff y u).mp hl) a hav }
    intro x
    by_cases hxp : x.1 = p
    · exact (Subtype.ext hxp : x = ⟨p, hpP⟩) ▸ hsp'_ag
    · exact hkeep x (by rw [hp_part]; simp [hxp])
  · -- Case 2: Communicate `p` to `q`
    have hpP : p ∈ P := hsub (hpq_part ▸ Finset.mem_insert_self p {q})
    have hqP : q ∈ P := hsub (hpq_part ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have hsrcp := (hcl.1 p (hpq_part ▸ Finset.mem_insert_self p {q})).1
    have hdstp := (hcl.1 p (hpq_part ▸ Finset.mem_insert_self p {q})).2
    have hsrcq := (hcl.1 q (hpq_part ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
    have hdstq := (hcl.1 q (hpq_part ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
    let d' : MaGLPCommStep p q (c ⟨p, hpP⟩) (c ⟨q, hqP⟩) (c' ⟨p, hpP⟩) (c' ⟨q, hqP⟩) :=
      hsrcp ▸ hsrcq ▸ hdstp ▸ hdstq ▸ d
    have hsmp_ag := localAgentIdsIn_materialize p (hinv ⟨p, hpP⟩)
    have hsmq_ag := localAgentIdsIn_materialize q (hinv ⟨q, hqP⟩)
    have hq_goals : ∀ g ∈ (c' ⟨q, hqP⟩).res.goals, ∀ a ∈ atomAgentIds g.atom, a ∈ P := by
      intro g hg a ha
      rw [d'.goals_q_eq, mem_substIdGoal_iff] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      rcases mem_atomAgentIds_subst _ g₀.atom ha with h1 | ⟨v, _, hav⟩
      · exact hsmq_ag.goals_in g₀ hg₀ a h1
      · cases v with
        | writer _ => cases hav
        | reader y =>
          by_cases hy : y = d'.var
          · subst hy
            rw [ReaderSubst.toFun_single_reader_self] at hav
            exact hsmp_ag.subst_in d'.var d'.term d'.mem_subst a hav
          · rw [ReaderSubst.toFun_single_reader_of_ne hy] at hav; cases hav
    have hp_subst : ∀ x s, (c' ⟨p, hpP⟩).res.subst.map x = some s →
        ∀ a ∈ termAgentIds s, a ∈ P := by
      intro x s hxs a ha
      rw [d'.subst_p_eq] at hxs
      by_cases hx : x = d'.var
      · subst hx; rw [ReaderSubst.erase_map_self] at hxs; cases hxs
      · rw [ReaderSubst.erase_map_of_ne _ hx] at hxs
        exact hsmp_ag.subst_in x s hxs a ha
    have hsp'_ag : LocalAgentIdsIn P (c' ⟨p, hpP⟩) :=
      { goals_in := fun g hg a ha => by
          by_cases hpq : p = q
          · have hgq : g ∈ (c' ⟨q, hqP⟩).res.goals := by simpa [hpq] using hg
            exact hq_goals g hgq a ha
          · simp only [d'.goals_p_eq, hpq, ↓reduceIte] at hg
            exact hsmp_ag.goals_in g hg a ha
        subst_in := hp_subst }
    have hsq'_ag : LocalAgentIdsIn P (c' ⟨q, hqP⟩) :=
      { goals_in := hq_goals
        subst_in := fun x s hxs a ha => by
          rw [d'.subst_q_eq] at hxs
          split at hxs
          · exact hp_subst x s (d'.subst_p_eq ▸ hxs) a ha
          · exact hsmq_ag.subst_in x s hxs a ha }
    intro x
    by_cases hxp : x.1 = p
    · exact (Subtype.ext hxp : x = ⟨p, hpP⟩) ▸ hsp'_ag
    · by_cases hxq : x.1 = q
      · exact (Subtype.ext hxq : x = ⟨q, hqP⟩) ▸ hsq'_ag
      · exact hkeep x (by rw [hpq_part]; simp [hxp, hxq])
  · -- Case 3: Cold-call `p` to `q`
    have hpP : p ∈ P := hsub (hpq_part ▸ Finset.mem_insert_self p {q})
    have hqP : q ∈ P := hsub (hpq_part ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have hsrcp := (hcl.1 p (hpq_part ▸ Finset.mem_insert_self p {q})).1
    have hdstp := (hcl.1 p (hpq_part ▸ Finset.mem_insert_self p {q})).2
    have hsrcq := (hcl.1 q (hpq_part ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
    have hdstq := (hcl.1 q (hpq_part ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
    let d' : MaGLPColdCallStep p q (c ⟨p, hpP⟩) (c ⟨q, hqP⟩) (c' ⟨p, hpP⟩) (c' ⟨q, hqP⟩) :=
      hsrcp ▸ hsrcq ▸ hdstp ▸ hdstq ▸ d
    let smp := materializeLocal p (c ⟨p, hpP⟩)
    let smq := materializeLocal q (c ⟨q, hqP⟩)
    have hsmp_ag := localAgentIdsIn_materialize p (hinv ⟨p, hpP⟩)
    have hsmq_ag := localAgentIdsIn_materialize q (hinv ⟨q, hqP⟩)
    have hsp'_ag : LocalAgentIdsIn P (c' ⟨p, hpP⟩) :=
      { goals_in := d'.goals_p_eq ▸ hsmp_ag.goals_in
        subst_in := fun x s hxs a ha => by
          rw [d'.subst_p_eq] at hxs
          have hxs1 := d'.resolve.subst_subset x s hxs
          by_cases hx : x = smp.netOutVar
          · subst hx; rw [ReaderSubst.erase_map_self] at hxs1; cases hxs1
          · rw [ReaderSubst.erase_map_of_ne _ hx] at hxs1
            exact hsmp_ag.subst_in x s hxs1 a ha }
    have hsq'_ag : LocalAgentIdsIn P (c' ⟨q, hqP⟩) :=
      { goals_in := d'.goals_q_eq ▸ hsmq_ag.goals_in
        subst_in := fun x s hxs a ha => by
          rw [d'.subst_q_eq] at hxs
          by_cases hx : x = smq.netInVar
          · subst hx
            rw [ReaderSubst.insert_map_self, Option.some.injEq] at hxs
            subst hxs
            simp only [termAgentIds_mgCons, termAgentIds_mgMsg, termAgentIds_mgAgentId,
              termAgentIds_var, List.append_nil, List.cons_append, List.nil_append,
              List.mem_cons] at ha
            rcases ha with rfl | hpay
            · exact hqP
            · rcases d'.resolve.agentIds_subset a
                  (by simp [termAgentIds_mgCons, termAgentIds_mgMsg, hpay]) with
                hraw | ⟨y, u, hyu, hau⟩
              · exact hsmp_ag.subst_in smp.netOutVar d'.rawOut d'.mem_netOut a hraw
              · by_cases hy : y = smp.netOutVar
                · subst hy; rw [ReaderSubst.erase_map_self] at hyu; cases hyu
                · rw [ReaderSubst.erase_map_of_ne _ hy] at hyu
                  exact hsmp_ag.subst_in y u hyu a hau
          · rw [ReaderSubst.insert_map_of_ne _ hx] at hxs
            exact hsmq_ag.subst_in x s hxs a ha }
    intro x
    by_cases hxp : x.1 = p
    · exact (Subtype.ext hxp : x = ⟨p, hpP⟩) ▸ hsp'_ag
    · by_cases hxq : x.1 = q
      · exact (Subtype.ext hxq : x = ⟨q, hqP⟩) ▸ hsq'_ag
      · exact hkeep x (by rw [hpq_part]; simp [hxp, hxq])
  · -- Case 4: UserSend `p`
    have hpP : p ∈ P := hsub (hp_part ▸ Finset.mem_singleton_self p)
    have hsrc := (hcl.1 p (hp_part ▸ Finset.mem_singleton_self p)).1
    have hdst := (hcl.1 p (hp_part ▸ Finset.mem_singleton_self p)).2
    let d' : MaGLPUserSendStep P p (c ⟨p, hpP⟩) (c' ⟨p, hpP⟩) := hsrc ▸ hdst ▸ d
    let sm := materializeLocal p (c ⟨p, hpP⟩)
    have hsm_ag := localAgentIdsIn_materialize p (hinv ⟨p, hpP⟩)
    have hsp'_ag : LocalAgentIdsIn P (c' ⟨p, hpP⟩) :=
      { goals_in := d'.goals_eq ▸ hsm_ag.goals_in
        subst_in := fun x s hxs a ha => by
          rw [d'.subst_eq] at hxs
          by_cases hx : x = sm.userInVar
          · subst hx
            rw [ReaderSubst.insert_map_self, Option.some.injEq] at hxs
            subst hxs
            simp only [termAgentIds_mgCons, termAgentIds_var, List.append_nil] at ha
            exact d'.msg_agents_in a ha
          · rw [ReaderSubst.insert_map_of_ne _ hx] at hxs
            exact hsm_ag.subst_in x s hxs a ha }
    intro x
    by_cases hxp : x.1 = p
    · exact (Subtype.ext hxp : x = ⟨p, hpP⟩) ▸ hsp'_ag
    · exact hkeep x (by rw [hp_part]; simp [hxp])

/-- Every reachable configuration of `maGLPMTS M initId P` satisfies `LocalOwnersIn P` at every
agent `p ∈ P`. -/
theorem maGLP_reachable_localOwnersIn [DecidableEq Ag] [DecidableEq V]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)} {initId : Id}
    {P : Finset Ag} {c : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (hreach : (maGLPMTS M initId P).ts.Reachable c) :
    ∀ p : P, LocalOwnersIn P (c p) :=
  (maGLPMTS M initId P).ts.reachable_ind
    (fun _ => localOwnersIn_init P initId)
    (fun _ hstep ih => localOwnersIn_step ih hstep)
    hreach

/-- Every reachable configuration of `maGLPMTS M initId P` for an agent-agnostic program `M`
satisfies `LocalAgentIdsIn P` at every agent `p ∈ P`. -/
theorem maGLP_reachable_localAgentIdsIn [DecidableEq Ag] [DecidableEq V]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)} {initId : Id}
    (hagn : AgentAgnosticProgram M)
    {P : Finset Ag} {c : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (hreach : (maGLPMTS M initId P).ts.Reachable c) :
    ∀ p : P, LocalAgentIdsIn P (c p) :=
  (maGLPMTS M initId P).ts.reachable_ind
    (fun _ => localAgentIdsIn_init P initId)
    (fun _ hstep ih => localAgentIdsIn_step hagn ih hstep)
    hreach

/-- **Full Obliviousness of maGLP (`IsOblivious`)**:
For every agent-agnostic GLP program `M`, the maGLP protocol `maGLPProtocol M initId` is
oblivious (both safe and live): every fair interleaving of a correct run of `P₁` and a correct
run of `P₂` (disjoint nonempty finite groups) is a correct run of `P₁ ∪ P₂`. -/
theorem maGLP_isOblivious [DecidableEq Ag] [DecidableEq V]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    (hagn : AgentAgnosticProgram M) (initId : Id) :
    IsOblivious (maGLPProtocol M initId) := by
  intro P₁ P₂ h₁ h₂ hdisj r₁ r₂ r hc₁ hc₂ hint
  apply tbmts_interleaving_isCorrect (maGLPInitLocal initId) (maGLPTransactions M)
    maGLPEquiv maGLPEquiv_isEquivalence (maGLP_disjoint_closures M)
    maGLPMandatoryTx maGLPMandatoryTx_respects
    (fun hsub => maGLPTransactions_mono hsub)
    (fun h => maGLPEquiv_participants h)
    P₁ P₂ hdisj r₁ r₂ r hc₁ hc₂ hint
  intro i hi t htR hsub c' hmand hcl
  obtain ⟨hrun₁, hsafe₁, _⟩ := (Computation.isCorrect_iff).mp hc₁
  obtain ⟨hrun₂, hsafe₂, _⟩ := (Computation.isCorrect_iff).mp hc₂
  have hr₁_reach : (maGLPMTS M initId P₁).ts.Reachable
      (r₁.get (hint.idx₁ i) (hint.valid₁ i hi)) :=
    Computation.get_reachable hrun₁ hsafe₁ _ _
  have hr₂_reach : (maGLPMTS M initId P₂).ts.Reachable
      (r₂.get (hint.idx₂ i) (hint.valid₂ i hi)) :=
    Computation.get_reachable hrun₂ hsafe₂ _ _
  have hown₁ := maGLP_reachable_localOwnersIn hr₁_reach
  have hown₂ := maGLP_reachable_localOwnersIn hr₂_reach
  have hag₁ := maGLP_reachable_localAgentIdsIn hagn hr₁_reach
  have hag₂ := maGLP_reachable_localAgentIdsIn hagn hr₂_reach
  rcases htR with ⟨p, hp_part, ⟨d⟩⟩ | ⟨p, q, hpq_part, ⟨d⟩⟩ |
    ⟨p, q, hpq_part, ⟨d⟩⟩ | ⟨p, hp_part, ⟨d⟩⟩
  · -- Reduce `p`: unary, stays in whichever group contains `p`.
    have hpU : p ∈ P₁ ∪ P₂ := hsub (hp_part ▸ Finset.mem_singleton_self p)
    rcases Finset.mem_union.mp hpU with hp₁ | hp₂
    · exact Or.inl ⟨Or.inl ⟨p, hp_part, ⟨d⟩⟩,
        by rw [hp_part]; exact Finset.singleton_subset_iff.mpr hp₁⟩
    · exact Or.inr ⟨Or.inl ⟨p, hp_part, ⟨d⟩⟩,
        by rw [hp_part]; exact Finset.singleton_subset_iff.mpr hp₂⟩
  · -- Communicate `p` to `q`: `d.var` is owned by `p`'s group and occurs in `q`'s materialized
    -- goals, forcing `p` and `q` into the SAME group!
    have hp_t : p ∈ t.participants := hpq_part ▸ Finset.mem_insert_self p {q}
    have hq_t : q ∈ t.participants :=
      hpq_part ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have hpU : p ∈ P₁ ∪ P₂ := hsub hp_t
    have hqU : q ∈ P₁ ∪ P₂ := hsub hq_t
    have hsrcp : t.tx.src ⟨p, hp_t⟩ = r.get i hi ⟨p, hpU⟩ := (hcl.1 p hp_t).1.symm
    have hsrcq : t.tx.src ⟨q, hq_t⟩ = r.get i hi ⟨q, hqU⟩ := (hcl.1 q hq_t).1.symm
    rw [hint.cfg_eq i hi] at hsrcp hsrcq
    have hgoal_in_q : GLPVar.reader d.var ∈
        idGoalVars (materializeLocal q (t.tx.src ⟨q, hq_t⟩)).res.goals :=
      List.mem_flatMap.mpr ⟨d.goal.atom,
        List.mem_map.mpr ⟨d.goal, List.mem_of_getElem? d.goal_mem, rfl⟩, d.mem_goal⟩
    rcases Finset.mem_union.mp hpU with hp₁ | hp₂
    · have hsrcp₁ : t.tx.src ⟨p, hp_t⟩ = r₁.get (hint.idx₁ i) (hint.valid₁ i hi) ⟨p, hp₁⟩ := by
        simpa [mergeConfig_of_mem_left _ _ hp₁ hpU] using hsrcp
      obtain ⟨hsmp_own, _⟩ := localOwnersIn_materialize hp₁ (hown₁ ⟨p, hp₁⟩)
      have hmem_p :
          (materializeLocal p (r₁.get (hint.idx₁ i) (hint.valid₁ i hi) ⟨p, hp₁⟩)).res.subst.map
            d.var = some d.term := by
        rw [← hsrcp₁]; exact d.mem_subst
      obtain ⟨r_own, hr_own₁, hvar_own⟩ := hsmp_own.subst_key_owned d.var d.term hmem_p
      by_cases hq₁ : q ∈ P₁
      · refine Or.inl ⟨Or.inr (Or.inl ⟨p, q, hpq_part, ⟨d⟩⟩), ?_⟩
        rw [hpq_part]; exact Finset.insert_subset hp₁ (Finset.singleton_subset_iff.mpr hq₁)
      · have hq₂ : q ∈ P₂ := (Finset.mem_union.mp hqU).resolve_left hq₁
        have hsrcq₂ : t.tx.src ⟨q, hq_t⟩ = r₂.get (hint.idx₂ i) (hint.valid₂ i hi) ⟨q, hq₂⟩ := by
          simpa [mergeConfig_of_not_mem_left _ _ hq₁ hq₂ hqU] using hsrcq
        obtain ⟨hsmq_own, _⟩ := localOwnersIn_materialize hq₂ (hown₂ ⟨q, hq₂⟩)
        have hgoal_q₂ : GLPVar.reader d.var ∈
            idGoalVars (materializeLocal q
              (r₂.get (hint.idx₂ i) (hint.valid₂ i hi) ⟨q, hq₂⟩)).res.goals := by
          rw [← hsrcq₂]; exact hgoal_in_q
        have hr_own₂ : r_own ∈ P₂ := hsmq_own.goals_in (.reader d.var) hgoal_q₂ r_own hvar_own
        exact False.elim (Finset.disjoint_left.mp hdisj hr_own₁ hr_own₂)
    · have hp₁ : p ∉ P₁ := Finset.disjoint_right.mp hdisj hp₂
      have hsrcp₂ : t.tx.src ⟨p, hp_t⟩ = r₂.get (hint.idx₂ i) (hint.valid₂ i hi) ⟨p, hp₂⟩ := by
        simpa [mergeConfig_of_not_mem_left _ _ hp₁ hp₂ hpU] using hsrcp
      obtain ⟨hsmp_own, _⟩ := localOwnersIn_materialize hp₂ (hown₂ ⟨p, hp₂⟩)
      have hmem_p :
          (materializeLocal p (r₂.get (hint.idx₂ i) (hint.valid₂ i hi) ⟨p, hp₂⟩)).res.subst.map
            d.var = some d.term := by
        rw [← hsrcp₂]; exact d.mem_subst
      obtain ⟨r_own, hr_own₂, hvar_own⟩ := hsmp_own.subst_key_owned d.var d.term hmem_p
      by_cases hq₂ : q ∈ P₂
      · refine Or.inr ⟨Or.inr (Or.inl ⟨p, q, hpq_part, ⟨d⟩⟩), ?_⟩
        rw [hpq_part]; exact Finset.insert_subset hp₂ (Finset.singleton_subset_iff.mpr hq₂)
      · have hq₁ : q ∈ P₁ := (Finset.mem_union.mp hqU).resolve_right hq₂
        have hsrcq₁ : t.tx.src ⟨q, hq_t⟩ = r₁.get (hint.idx₁ i) (hint.valid₁ i hi) ⟨q, hq₁⟩ := by
          simpa [mergeConfig_of_mem_left _ _ hq₁ hqU] using hsrcq
        obtain ⟨hsmq_own, _⟩ := localOwnersIn_materialize hq₁ (hown₁ ⟨q, hq₁⟩)
        have hgoal_q₁ : GLPVar.reader d.var ∈
            idGoalVars (materializeLocal q
              (r₁.get (hint.idx₁ i) (hint.valid₁ i hi) ⟨q, hq₁⟩)).res.goals := by
          rw [← hsrcq₁]; exact hgoal_in_q
        have hr_own₁ : r_own ∈ P₁ := hsmq_own.goals_in (.reader d.var) hgoal_q₁ r_own hvar_own
        exact False.elim (Finset.disjoint_left.mp hdisj hr_own₁ hr_own₂)
  · -- Cold-call `p` to `q`: `agentId q` appears in `p`'s materialized `subst`, forcing `q`
    -- into `p`'s group by `LocalAgentIdsIn`!
    have hp_t : p ∈ t.participants := hpq_part ▸ Finset.mem_insert_self p {q}
    have hpU : p ∈ P₁ ∪ P₂ := hsub hp_t
    have hsrcp : t.tx.src ⟨p, hp_t⟩ = r.get i hi ⟨p, hpU⟩ := (hcl.1 p hp_t).1.symm
    rw [hint.cfg_eq i hi] at hsrcp
    rcases Finset.mem_union.mp hpU with hp₁ | hp₂
    · have hsrcp₁ : t.tx.src ⟨p, hp_t⟩ = r₁.get (hint.idx₁ i) (hint.valid₁ i hi) ⟨p, hp₁⟩ := by
        simpa [mergeConfig_of_mem_left _ _ hp₁ hpU] using hsrcp
      have hsmp_ag : LocalAgentIdsIn P₁ (materializeLocal p (t.tx.src ⟨p, hp_t⟩)) :=
        hsrcp₁.symm ▸ localAgentIdsIn_materialize p (hag₁ ⟨p, hp₁⟩)
      have hq₁ : q ∈ P₁ := by
        rcases d.resolve.agentIds_subset q
            (by simp [termAgentIds_mgCons, termAgentIds_mgMsg, termAgentIds_mgAgentId]) with
          hraw | ⟨y, u, hyu, hqu⟩
        · exact hsmp_ag.subst_in _ d.rawOut d.mem_netOut q hraw
        · by_cases hy : y = (materializeLocal p (t.tx.src ⟨p, hp_t⟩)).netOutVar
          · subst hy; rw [ReaderSubst.erase_map_self] at hyu; cases hyu
          · rw [ReaderSubst.erase_map_of_ne _ hy] at hyu
            exact hsmp_ag.subst_in y u hyu q hqu
      refine Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨p, q, hpq_part, ⟨d⟩⟩)), ?_⟩
      rw [hpq_part]; exact Finset.insert_subset hp₁ (Finset.singleton_subset_iff.mpr hq₁)
    · have hp₁ : p ∉ P₁ := Finset.disjoint_right.mp hdisj hp₂
      have hsrcp₂ : t.tx.src ⟨p, hp_t⟩ = r₂.get (hint.idx₂ i) (hint.valid₂ i hi) ⟨p, hp₂⟩ := by
        simpa [mergeConfig_of_not_mem_left _ _ hp₁ hp₂ hpU] using hsrcp
      have hsmp_ag : LocalAgentIdsIn P₂ (materializeLocal p (t.tx.src ⟨p, hp_t⟩)) :=
        hsrcp₂.symm ▸ localAgentIdsIn_materialize p (hag₂ ⟨p, hp₂⟩)
      have hq₂ : q ∈ P₂ := by
        rcases d.resolve.agentIds_subset q
            (by simp [termAgentIds_mgCons, termAgentIds_mgMsg, termAgentIds_mgAgentId]) with
          hraw | ⟨y, u, hyu, hqu⟩
        · exact hsmp_ag.subst_in _ d.rawOut d.mem_netOut q hraw
        · by_cases hy : y = (materializeLocal p (t.tx.src ⟨p, hp_t⟩)).netOutVar
          · subst hy; rw [ReaderSubst.erase_map_self] at hyu; cases hyu
          · rw [ReaderSubst.erase_map_of_ne _ hy] at hyu
            exact hsmp_ag.subst_in y u hyu q hqu
      refine Or.inr ⟨Or.inr (Or.inr (Or.inl ⟨p, q, hpq_part, ⟨d⟩⟩)), ?_⟩
      rw [hpq_part]; exact Finset.insert_subset hp₂ (Finset.singleton_subset_iff.mpr hq₂)
  · -- UserSend `p`: volitional (`¬ maGLPMandatoryTx t`), contradicts `hmand`!
    exfalso
    exact hmand ⟨p, hp_part ▸ Finset.mem_singleton_self p⟩ p d.msg d.action_eq

end Obliviousness

end Papers.arxiv_2607_21189

