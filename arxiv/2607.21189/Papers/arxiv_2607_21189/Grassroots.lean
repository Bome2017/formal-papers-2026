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

public import Papers.arxiv_2607_21189.MaGLPOblivious
public import Papers.arxiv_2607_21189.SocialGraphRun

import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Multiagent GLP is Grassroots (Section 5)

This module formalizes Section 5 (`sec:grassroots`, `main.tex:584-612`) of Ehud Shapiro,
*GLP: A Grassroots, Multiagent, Concurrent, Logic Programming Language for AI* (`arXiv:2607.21189`),
combining the full safe + live obliviousness theorem (`maGLP_isOblivious`) with Cold-call
interactivity to prove that maGLP, any GLP application that uses cold-calls, and the Section 4
grassroots social graph are grassroots protocols.

## Main definitions

- `LocalNetInReady`: reachability invariant guaranteeing every agent's network input cursor is
  unbound, distinct from `userInVar`, and backed by a finitely supported substitution, so any
  agent can accept an incoming Cold-call.
- `GLPApplication`, `GLPApplication.UsesColdCalls`: **Definition 5.2** (`main.tex:600-602`).
- `socialGraphApp`: the Section 4 grassroots social graph packaged as a `GLPApplication`.

## Main results

- `maGLP_reachable_netInReady`: every reachable configuration of `maGLPMTS` satisfies
  `LocalNetInReady` at every agent.
- `glp_application_is_grassroots`: **Proposition 5.3 (`prop:app-grassroots`, `main.tex:604-607`)**:
  any GLP application that uses cold-calls is grassroots.
- `maglp_is_grassroots`, `maglp_grassroots_exists`: **Theorem 5.1 (`theorem:maGLP-grassroots`,
  `main.tex:593-596`)**: the maGLP protocol is grassroots.
- `social_graph_is_grassroots`: **Corollary 5.4 (`corollary:social-graph-grassroots`,
  `main.tex:609-612`)**: the Section 4 GLP social graph is grassroots.
- `out_of_group_coldcall_breaks_unrestricted_live_obliviousness`: formalization-note witness
  showing that dropping `AgentAgnosticProgram` breaks live obliviousness on a concrete 1-clause
  SRSW program over `Fin 2`.
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v w z

/-! ### Network Input Readiness Invariant -/

section NetInReadiness

variable {Ag : Type u} {AppFn : ℕ → Type u} {AppRel : ℕ → Type v} {V : Type w} {Id : Type z}

/-- Local state invariant ensuring agent `p` can always accept an incoming Cold-call: its
materialized `netInVar` is unbound, distinct from `userInVar`, and its substitution has finite
support. -/
def LocalNetInReady (p : Ag) (s : MaGLPLocalState Ag AppFn AppRel V Id) : Prop :=
  let sm := materializeLocal p s
  sm.res.subst.map sm.netInVar = none ∧
  sm.userInVar ≠ sm.netInVar ∧
  {x : AgentVar Ag V | sm.res.subst.map x ≠ none}.Finite

theorem localNetInReady_iff (p : Ag) (s : MaGLPLocalState Ag AppFn AppRel V Id) :
    LocalNetInReady p s ↔
      (materializeLocal p s).res.subst.map (materializeLocal p s).netInVar = none ∧
      (materializeLocal p s).userInVar ≠ (materializeLocal p s).netInVar ∧
      {x : AgentVar Ag V | (materializeLocal p s).res.subst.map x ≠ none}.Finite :=
  Iff.rfl

private theorem localNetInReady_init (p : Ag) (initId : Id) :
    LocalNetInReady p (maGLPInitLocal (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel)
      (V := V) initId) := by
  rw [localNetInReady_iff, materializeLocal_init]
  refine ⟨rfl, by simp, ?_⟩
  have hempty : {x : AgentVar Ag V |
      (ReaderSubst.empty (L := MaGLPLang Ag AppFn AppRel) (V := AgentVar Ag V)).map x ≠ none} =
      ∅ := by
    ext x; simp
  rw [hempty]; exact Set.finite_empty

private theorem materializeLocal_of_true_local (p : Ag)
    {s : MaGLPLocalState Ag AppFn AppRel V Id} (h : s.materialized = true) :
    materializeLocal p s = s := by
  exact materializeLocal_of_true h

private theorem localNetInReady_step [DecidableEq Ag] [DecidableEq V]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)} {initId : Id}
    {P : Finset Ag} {c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (hinv : ∀ p : P, LocalNetInReady p.1 (c p))
    (hstep : (maGLPMTS M initId P).ts.step c c') :
    ∀ p : P, LocalNetInReady p.1 (c' p) := by
  rcases hstep with ⟨t, htR, hsub, hcl⟩
  have hkeep : ∀ p : P, p.1 ∉ t.participants → LocalNetInReady p.1 (c' p) := by
    intro p hnot; rw [← hcl.2 p hnot]; exact hinv p
  rcases htR with ⟨p, hp_part, ⟨d⟩⟩ | ⟨p, q, hpq_part, ⟨d⟩⟩ |
    ⟨p, q, hpq_part, ⟨d⟩⟩ | ⟨p, hp_part, ⟨d⟩⟩
  · -- Case 1: Reduce `p`
    have hpP : p ∈ P := hsub (hp_part ▸ Finset.mem_singleton_self p)
    have hsrc := (hcl.1 p (hp_part ▸ Finset.mem_singleton_self p)).1
    have hdst := (hcl.1 p (hp_part ▸ Finset.mem_singleton_self p)).2
    let d' : MaGLPReduceStep M p (c ⟨p, hpP⟩) (c' ⟨p, hpP⟩) := hsrc ▸ hdst ▸ d
    obtain ⟨hnone, hne, hfin⟩ := (localNetInReady_iff p (c ⟨p, hpP⟩)).mp (hinv ⟨p, hpP⟩)
    have hsp' : LocalNetInReady p (c' ⟨p, hpP⟩) := by
      rw [localNetInReady_iff, materializeLocal_of_true_local p d'.mat_eq, d'.netIn_eq,
        d'.userIn_eq, d'.step.subst_eq]
      refine ⟨?_, hne, ?_⟩
      · rw [ReaderSubst.comp_map_of_none hnone, ReaderSubst.ofWriterSubst_map]
        exact (d'.step.mgu.lookup_eq_none_iff _).mpr d'.netIn_not_bound
      · apply (hfin.union (List.finite_toSet d'.step.mgu.dom)).subset
        intro x hx
        by_cases hm : (materializeLocal p (c ⟨p, hpP⟩)).res.subst.map x = none
        · right
          rw [Set.mem_ofPred_eq, ReaderSubst.comp_map_of_none hm,
            ReaderSubst.ofWriterSubst_map] at hx
          cases hl : d'.step.mgu.lookup x with
          | none => exact False.elim (hx hl)
          | some u =>
            exact List.mem_map.mpr ⟨(x, u), (d'.step.mgu.lookup_eq_some_iff x u).mp hl, rfl⟩
        · exact Or.inl hm
    intro x
    by_cases hxp : x.1 = p
    · exact (Subtype.ext hxp : x = ⟨p, hpP⟩) ▸ hsp'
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
    obtain ⟨hnonep, hnep, hfinp⟩ := (localNetInReady_iff p (c ⟨p, hpP⟩)).mp (hinv ⟨p, hpP⟩)
    obtain ⟨hnoneq, hneq, hfinq⟩ := (localNetInReady_iff q (c ⟨q, hqP⟩)).mp (hinv ⟨q, hqP⟩)
    have hsp' : LocalNetInReady p (c' ⟨p, hpP⟩) := by
      rw [localNetInReady_iff, materializeLocal_of_true_local p d'.mat_p_eq, d'.netIn_p_eq,
        d'.userIn_p_eq, d'.subst_p_eq]
      refine ⟨?_, hnep, ?_⟩
      · by_cases hx : (materializeLocal p (c ⟨p, hpP⟩)).netInVar = d'.var
        · rw [hx]; exact ReaderSubst.erase_map_self _ _
        · rw [ReaderSubst.erase_map_of_ne _ hx]; exact hnonep
      · apply hfinp.subset
        intro x hx
        by_cases hxv : x = d'.var
        · subst hxv; simp [ReaderSubst.erase_map_self] at hx
        · simpa [ReaderSubst.erase_map_of_ne _ hxv] using hx
    have hsq' : LocalNetInReady q (c' ⟨q, hqP⟩) := by
      by_cases hpq : p = q
      · subst hpq; exact hsp'
      · rw [localNetInReady_iff, materializeLocal_of_true_local q d'.mat_q_eq, d'.netIn_q_eq,
          d'.userIn_q_eq, d'.subst_q_eq]
        simp only [hpq, ↓reduceIte]
        exact ⟨hnoneq, hneq, hfinq⟩
    intro x
    by_cases hxp : x.1 = p
    · exact (Subtype.ext hxp : x = ⟨p, hpP⟩) ▸ hsp'
    · by_cases hxq : x.1 = q
      · exact (Subtype.ext hxq : x = ⟨q, hqP⟩) ▸ hsq'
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
    obtain ⟨hnonep, hnep, hfinp⟩ := (localNetInReady_iff p (c ⟨p, hpP⟩)).mp (hinv ⟨p, hpP⟩)
    obtain ⟨_, _, hfinq⟩ := (localNetInReady_iff q (c ⟨q, hqP⟩)).mp (hinv ⟨q, hqP⟩)
    have hsp' : LocalNetInReady p (c' ⟨p, hpP⟩) := by
      rw [localNetInReady_iff, materializeLocal_of_true_local p d'.mat_p_eq, d'.netIn_p_eq,
        d'.userIn_p_eq, d'.subst_p_eq]
      refine ⟨?_, hnep, ?_⟩
      · apply d'.resolve.map_none_preserved
        by_cases hx : (materializeLocal p (c ⟨p, hpP⟩)).netInVar =
            (materializeLocal p (c ⟨p, hpP⟩)).netOutVar
        · rw [hx]; exact ReaderSubst.erase_map_self _ _
        · rw [ReaderSubst.erase_map_of_ne _ hx]; exact hnonep
      · apply hfinp.subset
        intro x hx
        cases hm : d'.resolvedSubst.map x with
        | none => exact False.elim (hx hm)
        | some s =>
          have h1 := d'.resolve.subst_subset x s hm
          by_cases hxo : x = (materializeLocal p (c ⟨p, hpP⟩)).netOutVar
          · subst hxo; rw [ReaderSubst.erase_map_self] at h1; cases h1
          · rw [ReaderSubst.erase_map_of_ne _ hxo] at h1
            simp [h1]
    have hsq' : LocalNetInReady q (c' ⟨q, hqP⟩) := by
      rw [localNetInReady_iff, materializeLocal_of_true_local q d'.mat_q_eq, d'.netIn_q_eq,
        d'.userIn_q_eq, d'.subst_q_eq]
      refine ⟨?_, d'.nextIn_ne_userIn.symm, ?_⟩
      · rw [ReaderSubst.insert_map_of_ne _ d'.nextIn_ne]
        exact d'.nextIn_unbound
      · apply (hfinq.insert (materializeLocal q (c ⟨q, hqP⟩)).netInVar).subset
        intro x hx
        by_cases hxi : x = (materializeLocal q (c ⟨q, hqP⟩)).netInVar
        · exact Or.inl hxi
        · right; simpa [ReaderSubst.insert_map_of_ne _ hxi] using hx
    intro x
    by_cases hxp : x.1 = p
    · exact (Subtype.ext hxp : x = ⟨p, hpP⟩) ▸ hsp'
    · by_cases hxq : x.1 = q
      · exact (Subtype.ext hxq : x = ⟨q, hqP⟩) ▸ hsq'
      · exact hkeep x (by rw [hpq_part]; simp [hxp, hxq])
  · -- Case 4: UserSend `p`
    have hpP : p ∈ P := hsub (hp_part ▸ Finset.mem_singleton_self p)
    have hsrc := (hcl.1 p (hp_part ▸ Finset.mem_singleton_self p)).1
    have hdst := (hcl.1 p (hp_part ▸ Finset.mem_singleton_self p)).2
    let d' : MaGLPUserSendStep P p (c ⟨p, hpP⟩) (c' ⟨p, hpP⟩) := hsrc ▸ hdst ▸ d
    obtain ⟨hnonep, hnep, hfinp⟩ := (localNetInReady_iff p (c ⟨p, hpP⟩)).mp (hinv ⟨p, hpP⟩)
    have hsp' : LocalNetInReady p (c' ⟨p, hpP⟩) := by
      rw [localNetInReady_iff, materializeLocal_of_true_local p d'.mat_eq, d'.netIn_eq,
        d'.userIn_eq, d'.subst_eq]
      refine ⟨?_, d'.nextUserIn_ne_netIn, ?_⟩
      · rw [ReaderSubst.insert_map_of_ne _ hnep.symm]; exact hnonep
      · apply (hfinp.insert (materializeLocal p (c ⟨p, hpP⟩)).userInVar).subset
        intro x hx
        by_cases hxu : x = (materializeLocal p (c ⟨p, hpP⟩)).userInVar
        · exact Or.inl hxu
        · right; simpa [ReaderSubst.insert_map_of_ne _ hxu] using hx
    intro x
    by_cases hxp : x.1 = p
    · exact (Subtype.ext hxp : x = ⟨p, hpP⟩) ▸ hsp'
    · exact hkeep x (by rw [hp_part]; simp [hxp])

/-- Every reachable configuration of `maGLPMTS M initId P` satisfies `LocalNetInReady` at every
agent `p ∈ P`. -/
theorem maGLP_reachable_netInReady [DecidableEq Ag] [DecidableEq V]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)} {initId : Id}
    {P : Finset Ag} {c : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (hreach : (maGLPMTS M initId P).ts.Reachable c) :
    ∀ p : P, LocalNetInReady p.1 (c p) :=
  (maGLPMTS M initId P).ts.reachable_ind
    (P := fun cfg => ∀ p : P, LocalNetInReady p.1 (cfg p))
    (fun p => localNetInReady_init p.1 initId)
    (fun _ hstep ih => localNetInReady_step ih hstep)
    hreach

/-- Whenever `V` is infinite and `LocalNetInReady p s` holds, there exists a fresh `p`-owned
variable `nextIn` distinct from `netInVar` and `userInVar` and unbound in `s`'s substitution. -/
theorem exists_fresh_nextIn [Infinite V]
    {p : Ag} {s : MaGLPLocalState Ag AppFn AppRel V Id}
    (hready : LocalNetInReady p s) :
    ∃ nextIn : AgentVar Ag V,
      nextIn.owner = some p ∧
      nextIn ≠ (materializeLocal p s).netInVar ∧
      nextIn ≠ (materializeLocal p s).userInVar ∧
      (materializeLocal p s).res.subst.map nextIn = none := by
  obtain ⟨_, _, hfin⟩ := (localNetInReady_iff p s).mp hready
  let bad : Set (AgentVar Ag V) :=
    insert (materializeLocal p s).netInVar
      (insert (materializeLocal p s).userInVar
        {x : AgentVar Ag V | (materializeLocal p s).res.subst.map x ≠ none})
  have hbad_fin : bad.Finite := (hfin.insert _).insert _
  have hinj : Function.Injective (AgentVar.fresh p : V → AgentVar Ag V) := by
    intro a b h; cases h; rfl
  have hinf : (Set.range (AgentVar.fresh p : V → AgentVar Ag V)).Infinite :=
    Set.infinite_range_of_injective hinj
  obtain ⟨x, ⟨v, rfl⟩, hx_not⟩ := hinf.exists_notMem_finite hbad_fin
  simp only [bad, Set.mem_insert_iff, Set.mem_ofPred_eq, not_or, not_not] at hx_not
  exact ⟨.fresh p v, rfl, hx_not.1, hx_not.2.1, hx_not.2.2⟩

end NetInReadiness

/-! ### Definition 5.2, Proposition 5.3, Theorem 5.1, and Corollary 5.4 -/

section GrassrootsTheorems

variable {Ag : Type u} {AppFn : ℕ → Type u} {AppRel : ℕ → Type v} {V : Type w} {Id : Type z}

/-- **Definition 5.2 (`GLP Application`, `main.tex:600-602`)**:
A GLP application is an agent-agnostic GLP program `M` together with the maGLP infrastructure. -/
structure GLPApplication (Ag : Type u) (AppFn : ℕ → Type u) (AppRel : ℕ → Type v)
    (V : Type w) (Id : Type z) : Type (max u v w z) where
  /-- The underlying GLP program `M`. -/
  program : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)
  /-- `M` is agent-agnostic (contains zero hardcoded `agentId` constants). -/
  agentAgnostic : AgentAgnosticProgram program
  /-- Universal initial goal identifier `initId`. -/
  initId : Id

/-- The maGLP protocol induced by a `GLPApplication`. -/
@[expose] def GLPApplication.protocol [DecidableEq Ag] [DecidableEq V]
    (app : GLPApplication Ag AppFn AppRel V Id) :
    Protocol Ag (MaGLPLocalState Ag AppFn AppRel V Id) :=
  maGLPProtocol app.program app.initId

/-- **Definition 5.2 (`Uses cold-calls`, `main.tex:601-602`)**:
A GLP application `app` uses cold-calls if for any two disjoint nonempty finite agent groups
`P₁, P₂` and any `P₁`-configuration `c₁`, there exist agents `p ∈ P₁` and `q ∈ P₂` such that
starting from `mergeConfig c₁ s₀` the combined system `P₁ ∪ P₂` can reach a configuration keeping
`p` at `c₁ p` in which `q`'s network output cursor resolves via `NetOutResolve` to
`[msg(p, payload) | nextOut?]` carrying a cross-group payload (containing either an `agentId`
outside `P₁` or a variable owned outside `P₁`). -/
def GLPApplication.UsesColdCalls [DecidableEq Ag] [DecidableEq V]
    (app : GLPApplication Ag AppFn AppRel V Id) : Prop :=
  ∀ (P₁ P₂ : Finset Ag) (_h₁ : P₁.Nonempty) (_h₂ : P₂.Nonempty) (_hdisj : Disjoint P₁ P₂)
    (c₁ : Config P₁ (MaGLPLocalState Ag AppFn AppRel V Id)),
    ∃ (p q : Ag) (hp : p ∈ P₁) (hq : q ∈ P₂)
      (c_mid : Config (P₁ ∪ P₂) (MaGLPLocalState Ag AppFn AppRel V Id))
      (rawOut payload : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)))
      (resolvedSubst : ReaderSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V))
      (nextOut : AgentVar Ag V),
      (maGLPMTS app.program app.initId (P₁ ∪ P₂)).ts.ReachableFrom
        (mergeConfig c₁ (fun _ => maGLPInitLocal app.initId)) c_mid ∧
      c_mid ⟨p, Finset.mem_union_left P₂ hp⟩ = c₁ ⟨p, hp⟩ ∧
      (materializeLocal q (c_mid ⟨q, Finset.mem_union_right P₁ hq⟩)).res.subst.map
        (materializeLocal q (c_mid ⟨q, Finset.mem_union_right P₁ hq⟩)).netOutVar =
          some rawOut ∧
      Nonempty (NetOutResolve
        ((materializeLocal q (c_mid ⟨q, Finset.mem_union_right P₁ hq⟩)).res.subst.erase
          (materializeLocal q (c_mid ⟨q, Finset.mem_union_right P₁ hq⟩)).netOutVar)
        rawOut resolvedSubst
        (mgCons (mgMsg (mgAgentId p) payload) (Term.var (.reader nextOut)))) ∧
      ((∃ a ∈ termAgentIds payload, a ∉ P₁) ∨
       (∃ v ∈ termVars payload, ∃ r, v.base.owner = some r ∧ r ∉ P₁))

theorem GLPApplication.usesColdCalls_iff [DecidableEq Ag] [DecidableEq V]
    (app : GLPApplication Ag AppFn AppRel V Id) :
    app.UsesColdCalls ↔
      ∀ (P₁ P₂ : Finset Ag) (_h₁ : P₁.Nonempty) (_h₂ : P₂.Nonempty) (_hdisj : Disjoint P₁ P₂)
        (c₁ : Config P₁ (MaGLPLocalState Ag AppFn AppRel V Id)),
        ∃ (p q : Ag) (hp : p ∈ P₁) (hq : q ∈ P₂)
          (c_mid : Config (P₁ ∪ P₂) (MaGLPLocalState Ag AppFn AppRel V Id))
          (rawOut payload : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)))
          (resolvedSubst : ReaderSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V))
          (nextOut : AgentVar Ag V),
          (maGLPMTS app.program app.initId (P₁ ∪ P₂)).ts.ReachableFrom
            (mergeConfig c₁ (fun _ => maGLPInitLocal app.initId)) c_mid ∧
          c_mid ⟨p, Finset.mem_union_left P₂ hp⟩ = c₁ ⟨p, hp⟩ ∧
          (materializeLocal q (c_mid ⟨q, Finset.mem_union_right P₁ hq⟩)).res.subst.map
            (materializeLocal q (c_mid ⟨q, Finset.mem_union_right P₁ hq⟩)).netOutVar =
              some rawOut ∧
          Nonempty (NetOutResolve
            ((materializeLocal q (c_mid ⟨q, Finset.mem_union_right P₁ hq⟩)).res.subst.erase
              (materializeLocal q (c_mid ⟨q, Finset.mem_union_right P₁ hq⟩)).netOutVar)
            rawOut resolvedSubst
            (mgCons (mgMsg (mgAgentId p) payload) (Term.var (.reader nextOut)))) ∧
          ((∃ a ∈ termAgentIds payload, a ∉ P₁) ∨
           (∃ v ∈ termVars payload, ∃ r, v.base.owner = some r ∧ r ∉ P₁)) :=
  Iff.rfl

/-- **Proposition 5.3 (`prop:app-grassroots`, `main.tex:604-607`)**:
Any GLP application that uses cold-calls is grassroots (both oblivious and interactive). -/
theorem glp_application_is_grassroots [DecidableEq Ag] [DecidableEq V] [Infinite V]
    (app : GLPApplication Ag AppFn AppRel V Id)
    (hcold : app.UsesColdCalls) :
    IsGrassroots app.protocol := by
  refine ⟨maGLP_isOblivious app.agentAgnostic app.initId, ?_⟩
  intro P₁ P₂ h₁ h₂ hdisj c₁ hc₁_reach
  obtain ⟨p, q, hp, hq, c_mid, rawOut, payload, resolvedSubst, nextOut,
    hreach_mid, hmid_p, hmem_netOut, ⟨hres⟩, hforeign⟩ :=
    (app.usesColdCalls_iff).mp hcold P₁ P₂ h₁ h₂ hdisj c₁
  have hqp : q ≠ p := fun h => Finset.disjoint_right.mp hdisj hq (h ▸ hp)
  let pU : ↥(P₁ ∪ P₂) := ⟨p, Finset.mem_union_left P₂ hp⟩
  let qU : ↥(P₁ ∪ P₂) := ⟨q, Finset.mem_union_right P₁ hq⟩
  have hqpU : qU ≠ pU := fun h => hqp (congrArg Subtype.val h)
  have hp_ready : LocalNetInReady p (c₁ ⟨p, hp⟩) := maGLP_reachable_netInReady hc₁_reach ⟨p, hp⟩
  obtain ⟨hnetIn_none, _, _⟩ := (localNetInReady_iff p (c₁ ⟨p, hp⟩)).mp hp_ready
  obtain ⟨nextIn, hnextIn_own, hnextIn_ne, hnextIn_ne_uIn, hnextIn_none⟩ :=
    exists_fresh_nextIn hp_ready
  let smq := materializeLocal q (c_mid qU)
  let smp := materializeLocal p (c_mid pU)
  have hsmp_eq : materializeLocal p (c_mid pU) = materializeLocal p (c₁ ⟨p, hp⟩) :=
    congrArg (materializeLocal p) hmid_p
  let sq' : MaGLPLocalState Ag AppFn AppRel V Id :=
    { res := ⟨smq.res.goals, resolvedSubst⟩
      netOutVar := nextOut
      netInVar := smq.netInVar
      userInVar := smq.userInVar
      materialized := true
      lastAction := some (.coldcall q p payload) }
  let sp' : MaGLPLocalState Ag AppFn AppRel V Id :=
    { res := ⟨smp.res.goals,
        smp.res.subst.insert smp.netInVar
          (mgCons (mgMsg (mgAgentId p) payload) (Term.var (.reader nextIn)))
          (isWriterTerm_mgCons _ _)⟩
      netOutVar := smp.netOutVar
      netInVar := nextIn
      userInVar := smp.userInVar
      materialized := true
      lastAction := some (.coldcall q p payload) }
  let d : MaGLPColdCallStep q p (c_mid qU) (c_mid pU) sq' sp' :=
    { ne := hqp
      payload := payload
      nextOut := nextOut
      nextIn := nextIn
      nextIn_owned := hnextIn_own
      nextIn_ne := hsmp_eq ▸ hnextIn_ne
      nextIn_ne_userIn := hsmp_eq ▸ hnextIn_ne_uIn
      nextIn_unbound := hsmp_eq ▸ hnextIn_none
      rawOut := rawOut
      mem_netOut := hmem_netOut
      resolvedSubst := resolvedSubst
      resolve := hres
      netIn_unbound := hsmp_eq ▸ hnetIn_none
      goals_p_eq := rfl
      subst_p_eq := rfl
      netOut_p_eq := rfl
      netIn_p_eq := rfl
      userIn_p_eq := rfl
      mat_p_eq := rfl
      action_p_eq := rfl
      goals_q_eq := rfl
      subst_q_eq := rfl
      netOut_q_eq := rfl
      netIn_q_eq := rfl
      userIn_q_eq := rfl
      mat_q_eq := rfl
      action_q_eq := rfl }
  let c' : Config (P₁ ∪ P₂) (MaGLPLocalState Ag AppFn AppRel V Id) :=
    Function.update (Function.update c_mid qU sq') pU sp'
  have hstep_cc : (maGLPMTS app.program app.initId (P₁ ∪ P₂)).ts.step c_mid c' := by
    have hne_p : c_mid pU ≠ sp' := by
      intro hEq
      have hmat : materializeLocal p sp' = sp' := materializeLocal_of_true rfl
      have h1 : nextIn ≠ (materializeLocal p (c_mid pU)).netInVar := hsmp_eq ▸ hnextIn_ne
      rw [hEq, hmat] at h1
      exact h1 rfl
    let tx : TaggedTransaction Ag (MaGLPLocalState Ag AppFn AppRel V Id) :=
      ⟨{q, p}, ⟨q, Finset.mem_insert_self q {p}⟩,
        ⟨fun x => if x.1 = q then c_mid qU else c_mid pU,
         fun x => if x.1 = q then sq' else sp',
         fun h => hne_p (by
           have hp := congrFun h ⟨p, Finset.mem_insert_of_mem (Finset.mem_singleton_self p)⟩
           simpa [hqp.symm] using hp)⟩⟩
    have hsrc_q : tx.tx.src ⟨q, Finset.mem_insert_self q {p}⟩ = c_mid qU := by simp [tx]
    have hsrc_p : tx.tx.src ⟨p, Finset.mem_insert_of_mem (Finset.mem_singleton_self p)⟩ =
        c_mid pU := by simp [tx, hqp.symm]
    have hdst_q : tx.tx.dst ⟨q, Finset.mem_insert_self q {p}⟩ = sq' := by simp [tx]
    have hdst_p : tx.tx.dst ⟨p, Finset.mem_insert_of_mem (Finset.mem_singleton_self p)⟩ = sp' := by
      simp [tx, hqp.symm]
    have htR : tx ∈ maGLPTransactions app.program (P₁ ∪ P₂) :=
      Or.inr (Or.inr (Or.inl ⟨q, p, rfl,
        ⟨hsrc_q.symm ▸ hsrc_p.symm ▸ hdst_q.symm ▸ hdst_p.symm ▸ d⟩⟩))
    have hsub : tx.participants ⊆ P₁ ∪ P₂ := by
      intro x hx
      simp only [tx, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_union_right P₁ hq
      · exact Finset.mem_union_left P₂ hp
    refine ⟨tx, htR, hsub, ?_, ?_⟩
    · intro x hx
      simp only [tx, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [tx, c', qU, pU, Function.update_of_ne hqpU, Function.update_self]
      · simp [tx, c', pU, hqp.symm, Function.update_self]
    · intro x hnot
      have hxq : x ≠ qU := fun h => hnot (by
        have hx1 : x.1 = q := congrArg Subtype.val h
        rw [hx1]; exact Finset.mem_insert_self q {p})
      have hxp : x ≠ pU := fun h => hnot (by
        have hx1 : x.1 = p := congrArg Subtype.val h
        rw [hx1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self p))
      simp [isStationary_iff, c', Function.update_of_ne hxp, Function.update_of_ne hxq]
  refine ⟨c', (maGLPMTS app.program app.initId (P₁ ∪ P₂)).ts.reachableFrom_step hreach_mid hstep_cc,
    ?_⟩
  intro hreach₁
  have hc'_p : restrictConfig Finset.subset_union_left c' ⟨p, hp⟩ = sp' := by
    simp [c', pU, Function.update_self]
  have hmem_sp' : sp'.res.subst.map smp.netInVar =
      some (mgCons (mgMsg (mgAgentId p) payload) (Term.var (.reader nextIn))) :=
    ReaderSubst.insert_map_self _ _ _ (isWriterTerm_mgCons _ _)
  rcases hforeign with ⟨a, ha_pay, ha_not⟩ | ⟨v, hv_pay, r, hv_own, hr_not⟩
  · have hag := maGLP_reachable_localAgentIdsIn app.agentAgnostic hreach₁ ⟨p, hp⟩
    rw [hc'_p] at hag
    exact ha_not (hag.subst_in smp.netInVar _ hmem_sp' a
      (by simp [termAgentIds_mgCons, termAgentIds_mgMsg, ha_pay]))
  · have hown := maGLP_reachable_localOwnersIn hreach₁ ⟨p, hp⟩
    rw [hc'_p] at hown
    obtain ⟨r', hr'₁, hEq⟩ := hown.subst_rhs_owned smp.netInVar _ hmem_sp' v
      (by simp [termVars_mgCons, termVars_mgMsg, hv_pay])
    rw [hv_own] at hEq
    exact hr_not ((Option.some.inj hEq) ▸ hr'₁)

/-- **Theorem 5.1 (`theorem:maGLP-grassroots`, `main.tex:593-596`)**:
For any infinite variable supply `V` and any agent-agnostic GLP program `M` that uses cold-calls,
the maGLP protocol `maGLPProtocol M initId` is grassroots. -/
theorem maglp_is_grassroots [DecidableEq Ag] [DecidableEq V] [Infinite V]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    (hagn : AgentAgnosticProgram M) (initId : Id)
    (hcold : (GLPApplication.mk M hagn initId).UsesColdCalls) :
    IsGrassroots (maGLPProtocol M initId) :=
  glp_application_is_grassroots ⟨M, hagn, initId⟩ hcold

/-- The Section 4 grassroots social graph packaged as a `GLPApplication`. -/
noncomputable def socialGraphApp [Nonempty Ag] :
    GLPApplication Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ where
  program := socialGraphProgram
  agentAgnostic := socialGraphProgram_agentAgnostic
  initId := 0

/-- The Section 4 grassroots social graph uses cold-calls (proved via the 7-step execution trace
`socialGraph_coldcall_ready`). -/
theorem socialGraphApp_usesColdCalls [DecidableEq Ag] [Nonempty Ag] :
    (socialGraphApp (Ag := Ag) :
      GLPApplication Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ).UsesColdCalls := by
  rw [GLPApplication.usesColdCalls_iff]
  intro P₁ P₂ h₁ h₂ hdisj c₁
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  have hqp : q ≠ p := fun h => Finset.disjoint_right.mp hdisj hq (h ▸ hp)
  have hq_not₁ : q ∉ P₁ := Finset.disjoint_right.mp hdisj hq
  let c₀ := mergeConfig c₁ (fun _ : P₂ =>
    maGLPInitLocal (Ag := Ag) (AppFn := SocialGraphFn.{u}) (AppRel := SocialGraphRel.{v})
      (V := ℕ) (0 : ℕ))
  have hq0 : c₀ ⟨q, Finset.mem_union_right P₁ hq⟩ = maGLPInitLocal 0 := by
    exact mergeConfig_of_not_mem_left _ _ hq_not₁ hq _
  obtain ⟨sq, rawOut, resolvedSubst, respVar, nextOut, hreach, hmem, ⟨hres⟩, hresp_own⟩ :=
    socialGraph_coldcall_ready (Finset.mem_union_right P₁ hq) (Finset.mem_union_left P₂ hp) c₀ hq0
  refine ⟨p, q, hp, hq, Function.update c₀ ⟨q, Finset.mem_union_right P₁ hq⟩ sq,
    rawOut, sgIntro (mgAgentId q) (Term.var (.writer respVar)), resolvedSubst, nextOut,
    hreach, ?_, ?_, ?_, ?_⟩
  · have hne : (⟨p, Finset.mem_union_left P₂ hp⟩ : ↥(P₁ ∪ P₂)) ≠
        ⟨q, Finset.mem_union_right P₁ hq⟩ := fun h => hqp (congrArg Subtype.val h).symm
    rw [Function.update_of_ne hne]; exact mergeConfig_of_mem_left _ _ hp _
  · simpa [Function.update_self] using hmem
  · exact ⟨by simpa [Function.update_self] using hres⟩
  · right
    exact ⟨.writer respVar, by simp [termVars_sgIntro, termVars_var], q, hresp_own, hq_not₁⟩

/-- **Corollary 5.4 (`corollary:social-graph-grassroots`, `main.tex:609-612`)**:
The GLP implementation of the grassroots social graph (Section 4) is grassroots. -/
theorem social_graph_is_grassroots [DecidableEq Ag] [Nonempty Ag] :
    IsGrassroots (socialGraphApp (Ag := Ag) :
      GLPApplication Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ).protocol :=
  glp_application_is_grassroots socialGraphApp socialGraphApp_usesColdCalls

/-- Non-vacuous existential form of **Theorem 5.1 (`theorem:maGLP-grassroots`)**: on every
nonempty agent universe `Ag`, there exists an explicit agent-agnostic GLP program
(`socialGraphProgram`) whose maGLP protocol is grassroots. -/
theorem maglp_grassroots_exists [DecidableEq Ag] [Nonempty Ag] :
    ∃ (M : GLPProgram (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ)),
      AgentAgnosticProgram M ∧ IsGrassroots (maGLPProtocol M (0 : ℕ)) :=
  ⟨socialGraphProgram, socialGraphProgram_agentAgnostic, social_graph_is_grassroots⟩

end GrassrootsTheorems

/-! ### Formalization Note Witness: Why `AgentAgnosticProgram` is Required for Live Obliviousness -/

section NonAgentAgnosticCounterexample

private abbrev HCLang := MaGLPLang (Fin 2) (fun _ => PEmpty.{1}) (fun _ => PEmpty.{1})
private abbrev HCState := MaGLPLocalState (Fin 2) (fun _ => PEmpty.{1}) (fun _ => PEmpty.{1}) ℕ ℕ

/-- A 1-clause SRSW program that hardcodes `agentId 1` inside its clause head (violating
`AgentAgnosticProgram`): any agent reduces its initial goal in one step by writing
`msg(1, [])` to its network output stream and terminating with an empty goal multiset. -/
private def hcClause : Clause HCLang (GLPVar (AgentVar (Fin 2) ℕ)) where
  head := mgAgent
    (mgCh (Term.var (.writer (.fresh 0 0))) (Term.var (.reader (.fresh 0 0))))
    (mgCh (Term.var (.writer (.fresh 0 1)))
      (mgCons (mgMsg (mgAgentId 1) mgNil) (Term.var (.reader (.fresh 0 1)))))
  body := []

private def hcProgram : GLPProgram HCLang (AgentVar (Fin 2) ℕ) where
  clauses := [hcClause]
  srsw := by
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    rw [Clause.satisfiesSRSW_iff]
    have hvars : hcClause.vars =
        [.writer (.fresh 0 0), .reader (.fresh 0 0),
         .writer (.fresh 0 1), .reader (.fresh 0 1)] := by
      simp [hcClause, atomVars_mgAgent, termVars_mgCh, termVars_mgCons,
        termVars_mgMsg, termVars_mgAgentId, termVars_mgNil, termVars_var]
    refine ⟨?_, ?_⟩
    · rw [Clause.satisfiesSO_iff, hvars]
      simp
    · intro v
      rw [hvars]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      cases v with
      | writer x =>
        simp only [GLPVar.pair_writer, GLPVar.writer.injEq, GLPVar.reader.injEq,
          reduceCtorEq, or_false, false_or]
      | reader x =>
        simp only [GLPVar.pair_reader, GLPVar.writer.injEq, GLPVar.reader.injEq,
          reduceCtorEq, or_false, false_or]

private def hcSwap (p : Fin 2) : AgentVar (Fin 2) ℕ → AgentVar (Fin 2) ℕ
  | .anon s => .anon s
  | .owned a s => .owned a s
  | .fresh a k =>
    if a = 0 ∧ k < 2 then .fresh p (10 + k)
    else if a = p ∧ 10 ≤ k ∧ k < 12 then .fresh 0 (k - 10)
    else .fresh a k

private theorem hcSwap_involutive (p : Fin 2) : Function.Involutive (hcSwap p) := by
  intro x
  cases x with
  | anon _ => rfl
  | owned _ _ => rfl
  | fresh a k =>
    by_cases h1 : a = 0 ∧ k < 2
    · rcases h1 with ⟨ha, hk⟩
      subst ha
      have hstep1 : hcSwap p (.fresh 0 k) = .fresh p (10 + k) := by
        rw [hcSwap, ite_eq_left ⟨rfl, hk⟩]
      rw [hstep1]
      have hnot1 : ¬(p = 0 ∧ 10 + k < 2) := by omega
      have h2 : p = p ∧ 10 ≤ 10 + k ∧ 10 + k < 12 := ⟨rfl, by omega, by omega⟩
      rw [hcSwap, ite_eq_right hnot1, ite_eq_left h2]
      congr 1; omega
    · by_cases h2 : a = p ∧ 10 ≤ k ∧ k < 12
      · rcases h2 with ⟨ha, hk1, hk2⟩
        subst ha
        have hstep1 : hcSwap a (.fresh a k) = .fresh 0 (k - 10) := by
          rw [hcSwap, ite_eq_right h1, ite_eq_left ⟨rfl, hk1, hk2⟩]
        rw [hstep1]
        rw [hcSwap, ite_eq_left ⟨rfl, by omega⟩]
        congr 1; omega
      · have hstep1 : hcSwap p (.fresh a k) = .fresh a k := by
          rw [hcSwap, ite_eq_right h1, ite_eq_right h2]
        rw [hstep1, hstep1]

private theorem hc_atom_arg_eq {n : ℕ} {r : HCLang.Relations n}
    {ts₁ ts₂ : Fin n → HCLang.Term (GLPVar (AgentVar (Fin 2) ℕ))}
    (h : (⟨n, r, ts₁⟩ : Atom HCLang (GLPVar (AgentVar (Fin 2) ℕ))) = ⟨n, r, ts₂⟩) (i : Fin n) :
    ts₁ i = ts₂ i := by
  cases h; rfl

private theorem hc_func_arg_eq {n : ℕ} {f : HCLang.Functions n}
    {ts₁ ts₂ : Fin n → HCLang.Term (GLPVar (AgentVar (Fin 2) ℕ))}
    (h : Term.func f ts₁ = Term.func f ts₂) (i : Fin n) :
    ts₁ i = ts₂ i := by
  cases h; rfl

private def hcMgu (p : Fin 2) : WriterSubst HCLang (AgentVar (Fin 2) ℕ) :=
  ⟨[(.fresh p 10, Term.var (.reader (.owned p .userIn))),
    (.owned p .userOut, Term.var (.reader (.fresh p 10))),
    (.fresh p 11, Term.var (.reader (.owned p .netIn))),
    (.owned p .netOut, mgCons (mgMsg (mgAgentId 1) mgNil) (Term.var (.reader (.fresh p 11))))],
   by simp,
   by simp [termVars_var, termVars_mgCons, termVars_mgMsg, termVars_mgAgentId, termVars_mgNil]⟩

private def hcDone (p : Fin 2) : HCState where
  res := ⟨[], ReaderSubst.empty.comp (ReaderSubst.ofWriterSubst (hcMgu p))⟩
  netOutVar := .owned p .netOut
  netInVar := .owned p .netIn
  userInVar := .owned p .userIn
  materialized := true
  lastAction := some (.reduce p 0 0)

private theorem hc_reduce_step (p : Fin 2) :
    Nonempty (MaGLPReduceStep hcProgram p (maGLPInitLocal 0) (hcDone p)) := by
  let ρ : GLPRenaming (AgentVar (Fin 2) ℕ) := ⟨hcSwap p, (hcSwap_involutive p).injective⟩
  have hρ0 : ρ.onBase (.fresh 0 0) = .fresh p 10 := by simp [ρ, hcSwap]
  have hρ1 : ρ.onBase (.fresh 0 1) = .fresh p 11 := by simp [ρ, hcSwap]
  have hm0 : (hcMgu p).toFun (.writer (.fresh p 10)) = Term.var (.reader (.owned p .userIn)) :=
    WriterSubst.toFun_writer_of_mem (by simp [hcMgu])
  have hm1 : (hcMgu p).toFun (.writer (.owned p .userOut)) = Term.var (.reader (.fresh p 10)) :=
    WriterSubst.toFun_writer_of_mem (by simp [hcMgu])
  have hm2 : (hcMgu p).toFun (.writer (.fresh p 11)) = Term.var (.reader (.owned p .netIn)) :=
    WriterSubst.toFun_writer_of_mem (by simp [hcMgu])
  have hm3 : (hcMgu p).toFun (.writer (.owned p .netOut)) =
      mgCons (mgMsg (mgAgentId 1) mgNil) (Term.var (.reader (.fresh p 11))) :=
    WriterSubst.toFun_writer_of_mem (by simp [hcMgu])
  have hmgu : IsWriterMGU
      (mgAgent
        (mgCh (Term.var (.reader (.owned p .userIn))) (Term.var (.writer (.owned p .userOut))))
        (mgCh (Term.var (.reader (.owned p .netIn))) (Term.var (.writer (.owned p .netOut)))))
      (hcClause.relabel ρ.apply).head (hcMgu p) := by
    have hrel_nil : ∀ f : GLPVar (AgentVar (Fin 2) ℕ) → GLPVar (AgentVar (Fin 2) ℕ),
        (mgNil (Ag := Fin 2) (AppFn := fun _ => PEmpty.{1})
          (AppRel := fun _ => PEmpty.{1})).relabel f = mgNil := fun f => relabel_mgNil f
    have hsub_nil : ∀ f : GLPVar (AgentVar (Fin 2) ℕ) → HCLang.Term (GLPVar (AgentVar (Fin 2) ℕ)),
        (mgNil (Ag := Fin 2) (AppFn := fun _ => PEmpty.{1})
          (AppRel := fun _ => PEmpty.{1})).subst f = mgNil := fun f => subst_mgNil f
    rw [isWriterMGU_iff]
    refine ⟨?_, fun τ hτ => ?_⟩
    · simp only [hcClause, Clause.relabel_head, relabel_mgAgent, relabel_mgCh, relabel_mgCons,
        relabel_mgMsg, relabel_mgAgentId, hrel_nil, Term.relabel, ρ.apply_writer, ρ.apply_reader,
        hρ0, hρ1, subst_mgAgent, subst_mgCh, subst_mgCons, subst_mgMsg, subst_mgAgentId, hsub_nil,
        Term.subst, WriterSubst.toFun_reader, hm0, hm1, hm2, hm3]
    · rw [moreGeneralWriterSubst_iff]
      refine ⟨τ, fun w => ?_⟩
      simp only [hcClause, Clause.relabel_head, relabel_mgAgent, relabel_mgCh, relabel_mgCons,
        relabel_mgMsg, relabel_mgAgentId, hrel_nil, Term.relabel, ρ.apply_writer, ρ.apply_reader,
        hρ0, hρ1, subst_mgAgent, subst_mgCh] at hτ
      have ha0 := hc_atom_arg_eq hτ (0 : Fin 2)
      have ha1 := hc_atom_arg_eq hτ (1 : Fin 2)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha0 ha1
      have h00 : Term.var (.reader (.owned p .userIn)) = τ.toFun (.writer (.fresh p 10)) := by
        simpa [Matrix.cons_val_zero, Term.subst, WriterSubst.toFun_reader] using
          hc_func_arg_eq ha0 (0 : Fin 2)
      have h01 : τ.toFun (.writer (.owned p .userOut)) = Term.var (.reader (.fresh p 10)) := by
        simpa [Matrix.cons_val_one, Term.subst, WriterSubst.toFun_reader] using
          hc_func_arg_eq ha0 (1 : Fin 2)
      have h10 : Term.var (.reader (.owned p .netIn)) = τ.toFun (.writer (.fresh p 11)) := by
        simpa [Matrix.cons_val_zero, Term.subst, WriterSubst.toFun_reader] using
          hc_func_arg_eq ha1 (0 : Fin 2)
      have h11 : τ.toFun (.writer (.owned p .netOut)) =
          mgCons (mgMsg (mgAgentId 1) mgNil) (Term.var (.reader (.fresh p 11))) := by
        simpa [Matrix.cons_val_one, subst_mgCons, subst_mgMsg, subst_mgAgentId, hsub_nil,
          Term.subst, WriterSubst.toFun_reader] using hc_func_arg_eq ha1 (1 : Fin 2)
      cases w with
      | reader _ => rfl
      | writer x =>
        by_cases hx : x ∈ (hcMgu p).dom
        · simp only [hcMgu, WriterSubst.dom_mk, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · rw [hm0, ← h00]; rfl
          · rw [hm1, h01]; rfl
          · rw [hm2, ← h10]; rfl
          · rw [hm3, h11]
            simp [subst_mgCons, subst_mgMsg, subst_mgAgentId, hsub_nil, Term.subst,
              WriterSubst.toFun_reader]
        · rw [WriterSubst.toFun_writer_of_not_mem hx]; rfl
  exact ⟨{
    step :=
      { goalIdx := 0
        goal := ⟨0, mgAgent
          (mgCh (Term.var (.reader (.owned p .userIn))) (Term.var (.writer (.owned p .userOut))))
          (mgCh (Term.var (.reader (.owned p .netIn))) (Term.var (.writer (.owned p .netOut))))⟩
        goal_mem := by rw [materializeLocal_init]; rfl
        clauseIdx := 0
        clause := hcClause
        clause_mem := rfl
        first_clause := fun j hj => by omega
        rename := ρ
        apart_goal := by
          rw [varsApart_iff]
          intro u hu w hw
          rw [Clause.vars_relabel, List.mem_map] at hu
          simp only [hcClause, Clause.vars_mk, goalVars_nil,
            atomVars_mgAgent, termVars_mgCh, termVars_mgCons, termVars_mgMsg, termVars_mgAgentId,
            termVars_mgNil, termVars_var, List.append_nil, List.nil_append, List.cons_append,
            List.mem_cons, List.not_mem_nil, or_false] at hu
          simp only [atomVars_mgAgent, termVars_mgCh, termVars_var, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hu with ⟨u₀, hu₀, rfl⟩
          rcases hu₀ with rfl | rfl | rfl | rfl <;>
            rcases hw with rfl | rfl | rfl | rfl <;>
            simp [ρ.apply_writer, ρ.apply_reader, hρ0, hρ1]
        mgu := hcMgu p
        is_mgu := hmgu
        bodyIds := []
        bodyIds_len := rfl
        bodyIds_nodup := List.nodup_nil
        bodyIds_fresh := List.disjoint_nil_left _
        goals_eq := by rw [materializeLocal_init]; simp [hcDone]
        subst_eq := by rw [materializeLocal_init]; rfl }
    rename_owned := by
      intro v hv
      simp only [hcClause, Clause.vars_mk, goalVars_nil,
        atomVars_mgAgent, termVars_mgCh, termVars_mgCons, termVars_mgMsg, termVars_mgAgentId,
        termVars_mgNil, termVars_var, List.append_nil, List.nil_append, List.cons_append,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        simp [hρ0, hρ1]
    netIn_not_bound := by
      change (materializeLocal p (maGLPInitLocal 0)).netInVar ∉ (hcMgu p).dom
      rw [materializeLocal_init]
      simp [hcMgu]
    res_ne := fun h => by
      rw [materializeLocal_init] at h
      have h' := congrArg (fun r => r.goals.length) h
      simp [hcDone] at h'
    netOut_eq := by rw [materializeLocal_init]; rfl
    netIn_eq := by rw [materializeLocal_init]; rfl
    userIn_eq := by rw [materializeLocal_init]; rfl
    mat_eq := rfl
    action_eq := rfl }⟩

private theorem hc_singleton_run_correct (p : Fin 2) :
    (Computation.finite
      [(fun _ : ({p} : Finset (Fin 2)) => maGLPInitLocal 0), (fun _ => hcDone p)]
      (by simp)).IsCorrect (maGLPMTS hcProgram 0 {p}).ts := by
  let c0 : Config ({p} : Finset (Fin 2)) HCState := fun _ => maGLPInitLocal 0
  let c1 : Config ({p} : Finset (Fin 2)) HCState := fun _ => hcDone p
  rw [Computation.isCorrect_iff, Computation.isRun_iff, Computation.isSafe_iff,
    Computation.isLive_finite_iff]
  refine ⟨rfl, ?_, ?_⟩
  · intro i _ h2
    have hi : i = 0 := by
      change i + 1 < 2 at h2; omega
    subst hi
    obtain ⟨d⟩ := hc_reduce_step p
    let tx : TaggedTransaction (Fin 2) HCState :=
      ⟨{p}, Finset.singleton_nonempty p,
        ⟨fun _ => maGLPInitLocal 0, fun _ => hcDone p, fun h => by
          have h0 := congrArg (fun s => s.materialized)
            (congrFun h ⟨p, Finset.mem_singleton_self p⟩)
          simp [hcDone] at h0⟩⟩
    refine ⟨tx, Or.inl ⟨p, rfl, ⟨d⟩⟩, subset_rfl, ?_, ?_⟩
    · intro x hx
      have hxp : x = p := Finset.mem_singleton.mp hx
      subst hxp; simp only [tx]; exact ⟨rfl, rfl⟩
    · intro ⟨x, hx⟩ hnot
      exact False.elim (hnot hx)
  · intro tr hmand hen
    rw [TransitionSystem.classEnabled_iff] at hen
    rcases hen with ⟨c', _, heq⟩
    rcases heq with ⟨tk, ttr, htkR, httrR, hsubk, _, hrel, hclk, hcltr⟩
    rcases hmand with ⟨u, huR, _, hclu, hmu⟩
    have hut : u = ttr := maGLP_disjoint_closures hcProgram {p} huR httrR hclu hcltr
    subst hut
    have hmk : maGLPMandatoryTx tk := (maGLPMandatoryTx_respects hrel).mpr hmu
    rcases htkR with ⟨a, ha_part, ⟨d⟩⟩ | ⟨a, b, hab_part, ⟨d⟩⟩ |
      ⟨a, b, hab_part, ⟨d⟩⟩ | ⟨a, ha_part, ⟨d⟩⟩
    · have hap : a = p := Finset.mem_singleton.mp (hsubk (ha_part ▸ Finset.mem_singleton_self a))
      subst hap
      have hsrc := (hclk.1 a (ha_part ▸ Finset.mem_singleton_self a)).1
      have hgm := d.step.goal_mem
      generalize d.step.goalIdx = idx at hgm
      generalize d.step.goal = g at hgm
      rw [← hsrc] at hgm
      simp [hcDone] at hgm
    · have hbp : b = p := Finset.mem_singleton.mp
        (hsubk (hab_part ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      subst hbp
      have hsrc := (hclk.1 b (hab_part ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
      have hgm := d.goal_mem
      generalize d.goalIdx = idx at hgm
      generalize d.goal = g at hgm
      rw [← hsrc] at hgm
      simp [hcDone] at hgm
    · have hap : a = p := Finset.mem_singleton.mp (hsubk (hab_part ▸ Finset.mem_insert_self a {b}))
      have hbp : b = p := Finset.mem_singleton.mp
        (hsubk (hab_part ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      exact d.ne (hap.trans hbp.symm)
    · exact False.elim (hmk ⟨a, ha_part ▸ Finset.mem_singleton_self a⟩ a d.msg d.action_eq)

/-- **Formalization Note witness (Section 5)**:
Dropping `AgentAgnosticProgram` breaks live obliviousness (`IsOblivious`): the 1-clause SRSW
program `hcProgram` hardcodes `agentId 1` in its head, so disjoint groups `{0}` and `{1}` have
terminating correct runs whose fair interleaving enables a cross-group mandatory Cold-call `0 → 1`
at its final configuration, violating liveness in `{0} ∪ {1}`. -/
theorem out_of_group_coldcall_breaks_unrestricted_live_obliviousness :
    ∃ (M : GLPProgram (MaGLPLang (Fin 2) (fun _ => PEmpty.{1}) (fun _ => PEmpty.{1}))
        (AgentVar (Fin 2) ℕ)),
      ¬ IsOblivious (maGLPProtocol M (0 : ℕ)) := by
  refine ⟨hcProgram, fun hobl => ?_⟩
  let P₁ : Finset (Fin 2) := {0}
  let P₂ : Finset (Fin 2) := {1}
  have h₁ : P₁.Nonempty := Finset.singleton_nonempty 0
  have h₂ : P₂.Nonempty := Finset.singleton_nonempty 1
  have hdisj : Disjoint P₁ P₂ := by decide
  let c1_0 : Config P₁ HCState := fun _ => maGLPInitLocal 0
  let c1_1 : Config P₁ HCState := fun _ => hcDone 0
  let c2_0 : Config P₂ HCState := fun _ => maGLPInitLocal 0
  let c2_1 : Config P₂ HCState := fun _ => hcDone 1
  let r₁ : Computation (Config P₁ HCState) := Computation.finite [c1_0, c1_1] (by simp)
  let r₂ : Computation (Config P₂ HCState) := Computation.finite [c2_0, c2_1] (by simp)
  let c_end : Config (P₁ ∪ P₂) HCState := mergeConfig c1_1 c2_1
  let r : Computation (Config (P₁ ∪ P₂) HCState) :=
    Computation.finite [mergeConfig c1_0 c2_0, mergeConfig c1_1 c2_0, c_end] (by simp)
  have hc₁ : r₁.IsCorrect (maGLPMTS hcProgram 0 P₁).ts := hc_singleton_run_correct 0
  have hc₂ : r₂.IsCorrect (maGLPMTS hcProgram 0 P₂).ts := hc_singleton_run_correct 1
  let hint : FairInterleaving r₁ r₂ r :=
    { idx₁ := fun i => if i = 0 then 0 else 1
      idx₂ := fun i => if i ≤ 1 then 0 else 1
      zero₁ := rfl
      zero₂ := rfl
      valid₁ := fun i _ => by
        change (if i = 0 then 0 else 1) < 2; split <;> omega
      valid₂ := fun i _ => by
        change (if i ≤ 1 then 0 else 1) < 2; split <;> omega
      cfg_eq := fun i hi => by
        change i < 3 at hi
        interval_cases i <;> rfl
      step_adv := fun i hi => by
        change i + 1 < 3 at hi
        have hi2 : i < 2 := by omega
        interval_cases i <;> simp
      cover₁ := fun u hu => by
        change u < 2 at hu
        interval_cases u
        · exact ⟨0, by change 0 < 3; omega, rfl⟩
        · exact ⟨1, by change 1 < 3; omega, rfl⟩
      cover₂ := fun v hv => by
        change v < 2 at hv
        interval_cases v
        · exact ⟨0, by change 0 < 3; omega, rfl⟩
        · exact ⟨2, by change 2 < 3; omega, rfl⟩ }
  have hcr : r.IsCorrect (maGLPMTS hcProgram 0 (P₁ ∪ P₂)).ts :=
    hobl P₁ P₂ h₁ h₂ hdisj r₁ r₂ r hc₁ hc₂ hint
  -- Build the enabled mandatory Cold-call `0 → 1` at the final state `r.get 2 = c_end`.
  have h0U : (0 : Fin 2) ∈ P₁ ∪ P₂ := Finset.mem_union_left P₂ (Finset.mem_singleton_self 0)
  have h1U : (1 : Fin 2) ∈ P₁ ∪ P₂ := Finset.mem_union_right P₁ (Finset.mem_singleton_self 1)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hc_end_0 : c_end ⟨0, h0U⟩ = hcDone 0 := by
    exact mergeConfig_of_mem_left c1_1 c2_1 (Finset.mem_singleton_self 0) h0U
  have hc_end_1 : c_end ⟨1, h1U⟩ = hcDone 1 := by
    have hnot : (1 : Fin 2) ∉ P₁ := by simp [P₁]
    exact mergeConfig_of_not_mem_left c1_1 c2_1 hnot (Finset.mem_singleton_self 1) h1U
  have hmem_netOut : (materializeLocal (0 : Fin 2) (hcDone 0)).res.subst.map
      (materializeLocal (0 : Fin 2) (hcDone 0)).netOutVar =
      some (mgCons (mgMsg (mgAgentId 1) mgNil) (Term.var (.reader (.fresh 0 11)))) := by
    simp only [hcDone, materializeLocal_mk_true]
    rw [ReaderSubst.comp_map_of_none rfl, ReaderSubst.ofWriterSubst_map]
    exact ((hcMgu 0).lookup_eq_some_iff _ _).mpr (by simp [hcMgu])
  have hnetIn_1 : (materializeLocal (1 : Fin 2) (hcDone 1)).res.subst.map
      (materializeLocal (1 : Fin 2) (hcDone 1)).netInVar = none := by
    simp only [hcDone, materializeLocal_mk_true]
    rw [ReaderSubst.comp_map_of_none rfl, ReaderSubst.ofWriterSubst_map]
    exact ((hcMgu 1).lookup_eq_none_iff _).mpr (by simp [hcMgu])
  have hnextIn_1 : (materializeLocal (1 : Fin 2) (hcDone 1)).res.subst.map
      (.fresh 1 99) = none := by
    simp only [hcDone, materializeLocal_mk_true]
    rw [ReaderSubst.comp_map_of_none rfl, ReaderSubst.ofWriterSubst_map]
    exact ((hcMgu 1).lookup_eq_none_iff _).mpr (by simp [hcMgu])
  let s0' : HCState :=
    { res := ⟨[], (hcDone 0).res.subst.erase (.owned 0 .netOut)⟩
      netOutVar := .fresh 0 11
      netInVar := .owned 0 .netIn
      userInVar := .owned 0 .userIn
      materialized := true
      lastAction := some (.coldcall 0 1 mgNil) }
  let s1' : HCState :=
    { res := ⟨[], (hcDone 1).res.subst.insert (.owned 1 .netIn)
        (mgCons (mgMsg (mgAgentId 1) mgNil) (Term.var (.reader (.fresh 1 99))))
        (isWriterTerm_mgCons _ _)⟩
      netOutVar := .owned 1 .netOut
      netInVar := .fresh 1 99
      userInVar := .owned 1 .userIn
      materialized := true
      lastAction := some (.coldcall 0 1 mgNil) }
  let d_cc : MaGLPColdCallStep (0 : Fin 2) 1 (hcDone 0) (hcDone 1) s0' s1' :=
    { ne := h01
      payload := mgNil
      nextOut := .fresh 0 11
      nextIn := .fresh 1 99
      nextIn_owned := rfl
      nextIn_ne := by simp [hcDone]
      nextIn_ne_userIn := by simp [hcDone]
      nextIn_unbound := hnextIn_1
      rawOut := mgCons (mgMsg (mgAgentId 1) mgNil) (Term.var (.reader (.fresh 0 11)))
      mem_netOut := hmem_netOut
      resolvedSubst := (hcDone 0).res.subst.erase (.owned 0 .netOut)
      resolve := by
        simpa [hcDone] using
          NetOutResolve.refl ((hcDone 0).res.subst.erase (.owned 0 .netOut))
            (mgCons (mgMsg (mgAgentId 1) mgNil) (Term.var (.reader (.fresh 0 11))))
      netIn_unbound := hnetIn_1
      goals_p_eq := by simp [s0', hcDone]
      subst_p_eq := by simp [s0', hcDone]
      netOut_p_eq := rfl
      netIn_p_eq := by simp [s0', hcDone]
      userIn_p_eq := by simp [s0', hcDone]
      mat_p_eq := rfl
      action_p_eq := rfl
      goals_q_eq := by simp [s1', hcDone]
      subst_q_eq := by simp [s1', hcDone]
      netOut_q_eq := by simp [s1', hcDone]
      netIn_q_eq := rfl
      userIn_q_eq := by simp [s1', hcDone]
      mat_q_eq := rfl
      action_q_eq := rfl }
  let c_after : Config (P₁ ∪ P₂) HCState :=
    Function.update (Function.update c_end ⟨0, h0U⟩ s0') ⟨1, h1U⟩ s1'
  let tx : TaggedTransaction (Fin 2) HCState :=
    ⟨{0, 1}, ⟨0, Finset.mem_insert_self 0 {1}⟩,
      ⟨fun x => if x.1 = 0 then hcDone 0 else hcDone 1,
       fun x => if x.1 = 0 then s0' else s1',
       fun h => by
         have h1 := congrArg (fun s => s.netInVar)
           (congrFun h ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)⟩)
         simp [hcDone, s1', h01.symm] at h1⟩⟩
  have htx_R : tx ∈ maGLPTransactions hcProgram (P₁ ∪ P₂) :=
    Or.inr (Or.inr (Or.inl ⟨0, 1, rfl, ⟨by simpa [tx] using d_cc⟩⟩))
  have htx_sub : tx.participants ⊆ P₁ ∪ P₂ := by
    intro x hx
    simp only [tx, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h0U
    · exact h1U
  have htx_cl : InClosure tx htx_sub c_end c_after := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [tx, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [tx, c_after, hc_end_0, Function.update_self]
      · simp [tx, c_after, hc_end_1, h01.symm, Function.update_self]
    · intro x hnot
      fin_cases x <;> simp [tx] at hnot
  have hstep_end : (maGLPMTS hcProgram 0 (P₁ ∪ P₂)).ts.step c_end c_after :=
    ⟨tx, htx_R, htx_sub, htx_cl⟩
  let tr : Transition (maGLPMTS hcProgram 0 (P₁ ∪ P₂)).ts.step := ⟨c_end, c_after, hstep_end⟩
  have hmand_tr : (maGLPMTS hcProgram 0 (P₁ ∪ P₂)).ts.mandatory tr := by
    refine ⟨tx, htx_R, htx_sub, htx_cl, ?_⟩
    intro x p m
    by_cases hx : x.1 = 0 <;> simp [tx, hx, s0', s1']
  have hlive_r := ((Computation.isCorrect_iff).mp hcr).2.2
  rw [Computation.isLive_finite_iff] at hlive_r
  exact hlive_r tr hmand_tr ((TransitionSystem.classEnabled_iff _ _ _).mpr ⟨c_after, hstep_end,
    ⟨tx, tx, htx_R, htx_R, htx_sub, htx_sub, maGLPEquiv_isEquivalence.refl tx, htx_cl, htx_cl⟩⟩)

end NonAgentAgnosticCounterexample

end Papers.arxiv_2607_21189
