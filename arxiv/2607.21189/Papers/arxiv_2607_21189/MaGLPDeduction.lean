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

public import Papers.arxiv_2607_21189.MaGLPSim

import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Basic

/-!
# maGLP SO Preservation and Deductive Soundness via the Lifted System `L` (Propositions 3.6 & 3.8)

This module completes the lockstep simulation of every proper maGLP run by a proper lifted run of
the asynchronous-union cGLP system `L = liftedProgram M enum`, handling `Communicate` and
`Cold-call` steps, and derives both safety propositions of Section 3.2:

- `maglp_simulated_by_lifted_cglp`: full lockstep simulation of every proper `MaGLPRun` by a
  proper `AsyncCGLPRun` of `L`.
- `maglp_so_preservation` (**Proposition 3.6**, `prop:maglp-so-preservation`): if the initial
  goals of all agents satisfy SO (`MaGLPInitSO`), then every goal in every agent's resolvent
  throughout a proper maGLP run satisfies SO.
- `maglp_computation_is_deduction` (**Proposition 3.8**, `prop:maglp-deduction`): every proper
  maGLP run over `P` and `M` is simulated by a proper lifted cGLP run of `L` whose outcome — and
  hence the tuple of per-agent outcomes — is a logical consequence of `(liftedProgram M enum)/?`.
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v w z

section MaGLPDeduction

variable {Ag : Type u} {AppFn : ℕ → Type u} {AppRel : ℕ → Type v} {V : Type w} {Id : Type z}

/-- Shared template-variable classification for `coldcallWriterClause` and `coldcallValClause`. -/
private theorem coldcallClause_tpl_vars {n : ℕ} {P : Finset Ag} (enum : Fin n ≃ P) (i j : Fin n)
    (isVal : Bool) :
    ∀ u ∈ (if isVal then
        coldcallValClause (AppFn := AppFn) (AppRel := AppRel) (V := V) enum i j
      else coldcallWriterClause (AppFn := AppFn) (AppRel := AppRel) (V := V) enum i j).vars,
      (∃ k : Fin n, u.base = netOutTpl k) ∨ (∃ k : Fin n, u.base = netInTpl k) ∨
      u.base = netPayTpl n := by
  intro u hu
  cases isVal <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu
  · rcases List.mem_append.mp hu with hh | hb
    · rw [coldcallWriterClause_head, mem_networkAtom_vars_iff] at hh
      rcases hh with ⟨k, hk⟩ | ⟨k, hk⟩
      · by_cases hki : k = i
        · simp only [hki, ↓reduceIte, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId,
            termVars_var, List.nil_append, List.cons_append, List.mem_cons,
            List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl ⟨i, rfl⟩
        · simp only [hki, ↓reduceIte, termVars_var, List.mem_singleton] at hk
          subst hk; exact Or.inl ⟨k, rfl⟩
      · by_cases hkj : k = j
        · simp only [hkj, ↓reduceIte, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId,
            termVars_var, List.nil_append, List.cons_append, List.mem_cons,
            List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl ⟨j, rfl⟩)
        · simp only [hkj, ↓reduceIte, termVars_var, List.mem_singleton] at hk
          subst hk; exact Or.inr (Or.inl ⟨k, rfl⟩)
    · rw [coldcallWriterClause_body, goalVars_cons, goalVars_nil, List.append_nil,
        networkBodyAtom_eq_networkAtom, mem_networkAtom_vars_iff] at hb
      rcases hb with ⟨k, hk⟩ | ⟨k, hk⟩
      · simp only [termVars_var, List.mem_singleton] at hk; subst hk; exact Or.inl ⟨k, rfl⟩
      · simp only [termVars_var, List.mem_singleton] at hk; subst hk; exact Or.inr (Or.inl ⟨k, rfl⟩)
  · rcases List.mem_append.mp hu with hh | hb
    · rw [coldcallValClause_head, mem_networkAtom_vars_iff] at hh
      rcases hh with ⟨k, hk⟩ | ⟨k, hk⟩
      · by_cases hki : k = i
        · simp only [hki, ↓reduceIte, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId,
            termVars_var, List.nil_append, List.cons_append, List.mem_cons,
            List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl ⟨i, rfl⟩
        · simp only [hki, ↓reduceIte, termVars_var, List.mem_singleton] at hk
          subst hk; exact Or.inl ⟨k, rfl⟩
      · by_cases hkj : k = j
        · simp only [hkj, ↓reduceIte, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId,
            termVars_var, List.nil_append, List.cons_append, List.mem_cons,
            List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl ⟨j, rfl⟩)
        · simp only [hkj, ↓reduceIte, termVars_var, List.mem_singleton] at hk
          subst hk; exact Or.inr (Or.inl ⟨k, rfl⟩)
    · rw [coldcallValClause_body, goalVars_cons, goalVars_nil, List.append_nil,
        networkBodyAtom_eq_networkAtom, mem_networkAtom_vars_iff] at hb
      rcases hb with ⟨k, hk⟩ | ⟨k, hk⟩
      · simp only [termVars_var, List.mem_singleton] at hk; subst hk; exact Or.inl ⟨k, rfl⟩
      · simp only [termVars_var, List.mem_singleton] at hk; subst hk; exact Or.inr (Or.inl ⟨k, rfl⟩)

/-- Shared body-rewriting lemma for both Cold-call network clauses. -/
private theorem coldcall_body_eq [DecidableEq Ag] [DecidableEq V] {n : ℕ}
    (ρ_net : GLPRenaming (LiftedVar Ag V))
    (σ : WriterSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V))
    (netId : ℕ)
    (hfix : ∀ k : Fin n, ρ_net.onBase (netInTpl k) ∉ σ.dom) :
    substIdGoal
      ([(Sum.inr (netId + 1) : LiftedId Ag Id)].zipWith IdAtom.mk
        (relabelGoal ρ_net.apply
          [networkBodyAtom (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V) (n := n)]))
      σ.toFun =
    [⟨Sum.inr (netId + 1), networkAtom
        (fun k => Term.var (.reader (ρ_net.onBase (netOutTpl k))))
        (fun k => Term.var (.writer (ρ_net.onBase (netInTpl k))))⟩] := by
  simp only [relabelGoal_cons, relabelGoal_nil, List.zipWith_cons_cons,
    List.zipWith_nil_left, substIdGoal_cons, substIdGoal_nil, List.cons.injEq, IdAtom.mk.injEq,
    true_and, and_true]
  simp only [networkBodyAtom_eq_networkAtom, relabel_networkAtom, subst_networkAtom]
  refine congrArg₂ networkAtom ?_ ?_
  · funext k
    simp [Term.relabel, ρ_net.apply_reader, Term.subst, WriterSubst.toFun_reader]
  · funext k
    simp only [Term.relabel, ρ_net.apply_writer, Term.subst]
    exact WriterSubst.toFun_writer_of_not_mem (hfix k)

/-- Shared old-substitution extraction for non-receiver agents across a `Cold-call p to q` step. -/
private theorem coldcall_subst_of_ne_q [DecidableEq Ag] [DecidableEq V]
    {P : Finset Ag} {c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    {p q : P} {sp' sq' : MaGLPLocalState Ag AppFn AppRel V Id}
    (d : MaGLPColdCallStep p.1 q.1 (c p) (c q) sp' sq')
    (hc' : c' = Function.update (Function.update c p sp') q sq')
    {r : P} (hrq : r ≠ q) {x : AgentVar Ag V}
    {t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))}
    (hmap : (materializeLocal r.1 (c' r)).res.subst.map x = some t) :
    (materializeLocal r.1 (c r)).res.subst.map x = some t := by
  have hpq : p ≠ q := fun h => d.ne (congrArg Subtype.val h)
  by_cases hrp : r = p
  · subst hrp
    rw [hc', Function.update_of_ne hpq, Function.update_self,
      materializeLocal_of_true d.mat_p_eq, d.subst_p_eq] at hmap
    have hmap1 := d.resolve.subst_subset x t hmap
    by_cases hxo : x = (materializeLocal r.1 (c r)).netOutVar
    · subst hxo; rw [ReaderSubst.erase_map_self] at hmap1; cases hmap1
    · rwa [ReaderSubst.erase_map_of_ne _ hxo] at hmap1
  · rwa [hc', Function.update_of_ne hrq, Function.update_of_ne hrp] at hmap

/-- Lifting commutes with single-reader substitution under any `WriterLift`. -/
private theorem liftTermMap_subst_single [DecidableEq Ag] [DecidableEq V] {n : ℕ}
    (wl : WriterLift Ag V) (x : AgentVar Ag V)
    (u t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)))
    (hnotW : isWriterTerm u = false) :
    liftTermMap (n := n) wl.apply (t.subst (ReaderSubst.single x u hnotW).toFun) =
      (liftTermMap (n := n) wl.apply t).subst
        (ReaderSubst.single (Sum.inl x) (liftTermMap (n := n) wl.apply u)
          (by rwa [WriterLift.liftTermMap_apply_isWriter])).toFun := by
  induction t with
  | var v =>
    cases v with
    | writer z => rfl
    | reader z =>
      by_cases hzx : z = x
      · subst hzx
        simp [Term.subst, ReaderSubst.toFun_single_reader_self]
      · have hne : (Sum.inl z : LiftedVar Ag V) ≠ Sum.inl x := fun h => hzx (Sum.inl.inj h)
        simp [Term.subst, ReaderSubst.toFun_single_reader_of_ne hzx,
          ReaderSubst.toFun_single_reader_of_ne hne]
  | func fn ts ih =>
    change Term.func (L := LiftedLang Ag AppFn AppRel n) fn
        (fun i => liftTermMap wl.apply ((ts i).subst _)) =
      Term.func (L := LiftedLang Ag AppFn AppRel n) fn
        (fun i => (liftTermMap wl.apply (ts i)).subst _)
    congr 1; funext i; exact ih i

/-- Backwards preservation of `ReaderLive` across replacing one goal atom via a `ResolvesTo`
substitution on a reader occurring in that goal. -/
private theorem readerLive_back_of_set_subst [DecidableEq V] {L : Language.{u, v}}
    {r : Resolvent L V Id} {idx : ℕ} {ga : IdAtom L V Id}
    (hidx : r.goals[idx]? = some ga) {x : V} {T : L.Term (GLPVar V)}
    (hocc : GLPVar.reader x ∈ ga.atom.vars) (hnotW : isWriterTerm T = false)
    (hres : ResolvesTo r.subst (Term.var (.reader x)) T)
    {z : V}
    (hlive : ReaderLive r.subst
      (r.goals.set idx ⟨ga.id, ga.atom.subst (ReaderSubst.single x T hnotW).toFun⟩) z) :
    ReaderLive r.subst r.goals z := by
  rcases (readerLive_iff ..).mp hlive with ⟨g', hg', u, hu, hreach⟩
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hg'
  by_cases hki : k = idx
  · subst hki
    rw [List.getElem_set_self] at hk_eq
    rw [← hk_eq, Atom.vars_subst, List.mem_flatMap] at hu
    rcases hu with ⟨w, hw, huw⟩
    cases w with
    | writer _ => simp [ReaderSubst.toFun_writer, termVars_var] at huw
    | reader y =>
      by_cases hyx : y = x
      · subst hyx
        rw [ReaderSubst.toFun_single_reader_self] at huw
        obtain ⟨x', hx', hrx⟩ := ReaderReach.of_resolvesTo hres huw
        simp only [termVars_var, List.mem_singleton, GLPVar.reader.injEq] at hx'
        subst hx'
        exact (readerLive_iff ..).mpr ⟨ga, List.mem_of_getElem? hidx, x', hocc, hrx.trans hreach⟩
      · rw [ReaderSubst.toFun_single_reader_of_ne hyx, termVars_var, List.mem_singleton,
          GLPVar.reader.injEq] at huw
        subst huw
        exact (readerLive_iff ..).mpr ⟨ga, List.mem_of_getElem? hidx, u, hw, hreach⟩
  · rw [List.getElem_set_ne (Ne.symm hki)] at hk_eq
    rw [List.length_set] at hk_lt
    exact (readerLive_iff ..).mpr ⟨g', hk_eq ▸ List.getElem_mem hk_lt, u, hu, hreach⟩

/-- Simulation of a `Cold-call p to q` maGLP step in the lifted system `L` via
`AsyncCGLPRun.replay_resolvesTo` followed by `coldcallWriterClause` (for bare-writer payloads)
or `coldcallValClause` (for non-writer payloads). -/
private theorem simState_step_coldcall [DecidableEq Ag] [DecidableEq V]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    {n : ℕ} {P : Finset Ag} (enum : Fin n ≃ P)
    {init c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (hinit : MaGLPInitSO init)
    (prev : MaGLPRun M P init c) (S : SimState enum prev)
    (p q : P) (sp' sq' : MaGLPLocalState Ag AppFn AppRel V Id)
    (d : MaGLPColdCallStep p.1 q.1 (c p) (c q) sp' sq')
    (hc' : c' = Function.update (Function.update c p sp') q sq')
    (hprop' : (MaGLPRun.snoc prev (.coldcall p q sp' sq' d hc')).IsProper) :
    Nonempty (SimState enum (MaGLPRun.snoc prev (.coldcall p q sp' sq' d hc'))) := by
  have hfresh_q : ∀ v ∈ prev.agentUsedVars q, d.nextIn ≠ v.base :=
    ((MaGLPRun.isProper_snoc_coldcall_iff prev p q sp' sq' d hc').mp hprop').2
  have hso0 := liftedInitGoal_so hinit enum
  have hpq : p ≠ q := fun h => d.ne (congrArg Subtype.val h)
  let i := enum.symm p
  let j := enum.symm q
  have hip : enum i = p := enum.apply_symm_apply p
  have hjq : enum j = q := enum.apply_symm_apply q
  have hij : i ≠ j := fun h => hpq (hip.symm.trans ((congrArg enum h).trans hjq))
  let netGoal : IdAtom (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
    ⟨Sum.inr S.netId, networkAtom (fun k => Term.var (.reader (S.netOutL k)))
      (fun k => Term.var (.writer (S.netInL k)))⟩
  let agBlock : Fin n →
      IdGoal (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
    fun k => (materializeLocal (enum k).1 (c (enum k))).res.goals.map (fun g =>
      ⟨Sum.inl ((enum k).1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩)
  have hnet_mem : netGoal ∈ S.rL.goals := S.goals_perm.symm.subset (List.mem_cons_self ..)
  obtain ⟨netIdx, hnetIdx_lt, hnetIdx_eq⟩ := List.mem_iff_getElem.mp hnet_mem
  have hnetIdx_some : S.rL.goals[netIdx]? = some netGoal :=
    List.getElem?_eq_some_iff.mpr ⟨hnetIdx_lt, hnetIdx_eq⟩
  have hocc_i : GLPVar.reader (S.netOutL i) ∈ netGoal.atom.vars :=
    (mem_networkAtom_vars_iff _ _ _).mpr (Or.inl ⟨i, by simp [termVars_var]⟩)
  have hlive_netOut_i : ReaderLive S.rL.subst S.rL.goals (S.netOutL i) :=
    readerLive_of_mem_goals hnet_mem hocc_i
  have hlive_netOut_p : ReaderLive S.rL.subst S.rL.goals
      (Sum.inl (materializeLocal p.1 (c p)).netOutVar) :=
    readerLive_of_resolvesTo hlive_netOut_i (hip ▸ S.netOut_res i) (by simp [termVars_var])
  let payloadL := liftTermMap (n := n) S.wl.apply d.payload
  let msgTermL : (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V)) :=
    lfCons (lfMsg (lfAgentId q.1) payloadL) (Term.var (.reader (Sum.inl d.nextOut)))
  have hmsg_eq : liftTermMap (n := n) S.wl.apply
      (mgCons (mgMsg (mgAgentId q.1) d.payload) (Term.var (.reader d.nextOut))) = msgTermL := by
    rw [liftTermMap_mgCons, liftTermMap_mgMsg, liftTermMap_mgAgentId]; rfl
  have hso_rL := asyncCGLP_so_preservation hso0 S.runL S.propL S.runL.length (le_refl _)
  rw [AsyncCGLPRun.resolventAt_last] at hso_rL
  have hnd_net : netGoal.atom.vars.Nodup := by
    have hnd := (goalSatisfiesSO_iff _).mp hso_rL
    have hsub : [netGoal.atom].Sublist (idGoalToGoal S.rL.goals) :=
      List.singleton_sublist.mpr (List.mem_map.mpr ⟨netGoal, hnet_mem, rfl⟩)
    simpa using hnd.sublist (hsub.flatMap Atom.vars)
  have hnetOutL_inj : ∀ k₁ k₂ : Fin n, S.netOutL k₁ = S.netOutL k₂ → k₁ = k₂ := by
    intro k₁ k₂ hEq
    by_contra hne
    have hnd_fm : ((List.finRange (2 * n)).flatMap
        (fun idx => termVars (networkArgs
          (fun k => Term.var (L := LiftedLang Ag AppFn AppRel n) (GLPVar.reader (S.netOutL k)))
          (fun k => Term.var (L := LiftedLang Ag AppFn AppRel n) (GLPVar.writer (S.netInL k)))
          idx))).Nodup := hnd_net
    rw [List.nodup_flatMap] at hnd_fm
    have hpair := hnd_fm.2
    have hdisj := List.pairwise_iff_getElem.mp hpair
    have hlt1 : 2 * k₁.1 < (List.finRange (2 * n)).length := by simp
    have hlt2 : 2 * k₂.1 < (List.finRange (2 * n)).length := by simp
    have hne_val : 2 * k₁.1 ≠ 2 * k₂.1 := fun h => hne (Fin.ext (by omega))
    rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
    · exact hdisj (2 * k₁.1) (2 * k₂.1) hlt1 hlt2 hlt (a := GLPVar.reader (S.netOutL k₁))
        (by simp [networkArgs_even, termVars_var])
        (by simp [networkArgs_even, termVars_var, hEq])
    · exact hdisj (2 * k₂.1) (2 * k₁.1) hlt2 hlt1 hgt (a := GLPVar.reader (S.netOutL k₁))
        (by simp [networkArgs_even, termVars_var, hEq])
        (by simp [networkArgs_even, termVars_var])
  let mkNetAtom : (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V)) →
      Atom (LiftedLang Ag AppFn AppRel n) (GLPVar (LiftedVar Ag V)) := fun T =>
    networkAtom
      (fun k => if k = i then T else Term.var (.reader (S.netOutL k)))
      (fun k => Term.var (.writer (S.netInL k)))
  have hres_raw : ResolvesTo S.rL.subst (Term.var (.reader (S.netOutL i)))
      (liftTermMap (n := n) S.wl.apply d.rawOut) :=
    (hip ▸ S.netOut_res i).trans (S.subst_live p _ _ d.mem_netOut hlive_netOut_p)
  have hnotW_raw : isWriterTerm (liftTermMap (n := n) S.wl.apply d.rawOut) = false := by
    rw [WriterLift.liftTermMap_apply_isWriter]
    exact (materializeLocal p.1 (c p)).res.subst.not_writer _ _ d.mem_netOut
  obtain ⟨r0, run0, hprop0, hused0, hsubst0, hgoals0⟩ :=
    S.runL.replay_resolvesTo hso0 S.propL hnetIdx_some hocc_i hnotW_raw hres_raw
  have hnet0_eq :
      netGoal.atom.subst
        (ReaderSubst.single (S.netOutL i) (liftTermMap (n := n) S.wl.apply d.rawOut)
          hnotW_raw).toFun =
      mkNetAtom (liftTermMap (n := n) S.wl.apply d.rawOut) := by
    simp only [netGoal, mkNetAtom, subst_networkAtom]
    congr 1
    funext k
    by_cases hki : k = i
    · rw [hki]; simp [ReaderSubst.toFun_single_reader_self]
    · have hne : S.netOutL k ≠ S.netOutL i := fun h => hki (hnetOutL_inj k i h)
      simp [hki, ReaderSubst.toFun_single_reader_of_ne hne]
  have hr0_goals_eq : r0.goals =
      S.rL.goals.set netIdx
        ⟨Sum.inr S.netId, mkNetAtom (liftTermMap (n := n) S.wl.apply d.rawOut)⟩ := by
    rw [hgoals0, hnet0_eq]
  have hlive0 : ∀ z, ReaderLive S.rL.subst r0.goals z → ReaderLive S.rL.subst S.rL.goals z :=
    fun z hz => readerLive_back_of_set_subst hnetIdx_some hocc_i hnotW_raw hres_raw (hgoals0 ▸ hz)
  have replay_resolve :
      ∀ {σ σ' : ReaderSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
        {t t' : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))}
        (_hres : NetOutResolve σ t σ' t')
        (_hsub : ∀ x u, σ.map x = some u →
          (materializeLocal p.1 (c p)).res.subst.map x = some u)
        {rm : Resolvent (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id)}
        (runm : AsyncCGLPRun (liftedProgram M enum) (liftedInitGoal init enum) rm)
        (_hpropm : runm.IsProper) (_husedm : runm.usedVars = S.runL.usedVars)
        (_hsubstm : rm.subst = S.rL.subst)
        (_hgoalsm : rm.goals =
          S.rL.goals.set netIdx ⟨Sum.inr S.netId, mkNetAtom (liftTermMap (n := n) S.wl.apply t)⟩)
        (_hlivem : ∀ z, ReaderLive S.rL.subst rm.goals z → ReaderLive S.rL.subst S.rL.goals z),
        ∃ (rf : Resolvent (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id))
          (runf : AsyncCGLPRun (liftedProgram M enum) (liftedInitGoal init enum) rf),
          runf.IsProper ∧ runf.usedVars = S.runL.usedVars ∧ rf.subst = S.rL.subst ∧
          rf.goals = S.rL.goals.set netIdx
            ⟨Sum.inr S.netId, mkNetAtom (liftTermMap (n := n) S.wl.apply t')⟩ ∧
          (∀ z, ReaderLive S.rL.subst rf.goals z → ReaderLive S.rL.subst S.rL.goals z) := by
    intro σ σ' t t' hres
    induction hres with
    | refl _ _ =>
      intro _ rm runm hpropm husedm hsubstm hgoalsm hlivem
      exact ⟨rm, runm, hpropm, husedm, hsubstm, hgoalsm, hlivem⟩
    | @step σ₁ _ t₁ _ x u hmem hin _ _ ih =>
      intro hsub rm runm hpropm husedm hsubstm hgoalsm hlivem
      let ga_m : IdAtom (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
        ⟨Sum.inr S.netId, mkNetAtom (liftTermMap (n := n) S.wl.apply t₁)⟩
      have hget_m : rm.goals[netIdx]? = some ga_m := by
        rw [hgoalsm, List.getElem?_set_self hnetIdx_lt]
      have hx_in_tL :
          GLPVar.reader (Sum.inl x) ∈ termVars (liftTermMap (n := n) S.wl.apply t₁) := by
        rw [liftTermMap_vars]
        exact List.mem_map.mpr ⟨.reader x, hin, rfl⟩
      have hocc_x : GLPVar.reader (Sum.inl x) ∈ ga_m.atom.vars :=
        (mem_networkAtom_vars_iff _ _ _).mpr (Or.inl ⟨i, by simp [hx_in_tL]⟩)
      have hlive_x_m : ReaderLive S.rL.subst rm.goals (Sum.inl x) :=
        readerLive_of_mem_goals (List.mem_of_getElem? hget_m) hocc_x
      have hlive_x : ReaderLive S.rL.subst S.rL.goals (Sum.inl x) := hlivem _ hlive_x_m
      have hmem_p := hsub x u hmem
      have hres_x : ResolvesTo S.rL.subst (Term.var (.reader (Sum.inl x)))
          (liftTermMap (n := n) S.wl.apply u) :=
        S.subst_live p x u hmem_p hlive_x
      have hnotW_u : isWriterTerm u = false := σ₁.not_writer x u hmem
      have hnotW_uL : isWriterTerm (liftTermMap (n := n) S.wl.apply u) = false := by
        rwa [WriterLift.liftTermMap_apply_isWriter]
      obtain ⟨r_nxt, run_nxt, hprop_nxt, hused_nxt, hsubst_nxt, hgoals_nxt⟩ :=
        runm.replay_resolvesTo hso0 hpropm hget_m hocc_x hnotW_uL (hsubstm ▸ hres_x)
      have hso_rm := asyncCGLP_so_preservation hso0 runm hpropm runm.length (le_refl _)
      rw [AsyncCGLPRun.resolventAt_last] at hso_rm
      have hnd_ga : ga_m.atom.vars.Nodup := by
        have hnd := (goalSatisfiesSO_iff _).mp hso_rm
        have hsub_l : [ga_m.atom].Sublist (idGoalToGoal rm.goals) :=
          List.singleton_sublist.mpr
            (List.mem_map.mpr ⟨ga_m, List.mem_of_getElem? hget_m, rfl⟩)
        simpa using hnd.sublist (hsub_l.flatMap Atom.vars)
      have hne_out : ∀ k : Fin n, k ≠ i → S.netOutL k ≠ Sum.inl x := by
        intro k hki hEq
        have hnd_fm : ((List.finRange (2 * n)).flatMap
            (fun idx => termVars (networkArgs
              (fun m => if m = i then liftTermMap (n := n) S.wl.apply t₁
                else Term.var (.reader (S.netOutL m)))
              (fun m => Term.var (.writer (S.netInL m))) idx))).Nodup := hnd_ga
        rw [List.nodup_flatMap] at hnd_fm
        have hdisj := List.pairwise_iff_getElem.mp hnd_fm.2
        have hlt1 : 2 * k.1 < (List.finRange (2 * n)).length := by simp
        have hlt2 : 2 * i.1 < (List.finRange (2 * n)).length := by simp
        have hne_val : 2 * k.1 ≠ 2 * i.1 := fun h => hki (Fin.ext (by omega))
        rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
        · exact hdisj (2 * k.1) (2 * i.1) hlt1 hlt2 hlt (a := GLPVar.reader (Sum.inl x))
            (by simp [networkArgs_even, hki, hEq, termVars_var])
            (by simp [networkArgs_even, hx_in_tL])
        · exact hdisj (2 * i.1) (2 * k.1) hlt2 hlt1 hgt (a := GLPVar.reader (Sum.inl x))
            (by simp [networkArgs_even, hx_in_tL])
            (by simp [networkArgs_even, hki, hEq, termVars_var])
      have hga_subst :
          ga_m.atom.subst
            (ReaderSubst.single (Sum.inl x) (liftTermMap (n := n) S.wl.apply u) hnotW_uL).toFun =
          mkNetAtom (liftTermMap (n := n) S.wl.apply
            (t₁.subst (ReaderSubst.single x u hnotW_u).toFun)) := by
        simp only [ga_m, mkNetAtom, subst_networkAtom]
        congr 1
        funext k
        by_cases hki : k = i
        · rw [hki]; simp only [↓reduceIte]
          exact (liftTermMap_subst_single S.wl x u t₁ hnotW_u).symm
        · simp only [hki, ↓reduceIte, Term.subst]
          exact ReaderSubst.toFun_single_reader_of_ne (hne_out k hki) _ _
      have hr_nxt_goals : r_nxt.goals = S.rL.goals.set netIdx
          ⟨Sum.inr S.netId, mkNetAtom (liftTermMap (n := n) S.wl.apply
            (t₁.subst (ReaderSubst.single x u hnotW_u).toFun))⟩ := by
        rw [hgoals_nxt, hga_subst, hgoalsm, List.set_set]
      have hsub_erase : ∀ y v, (σ₁.erase x).map y = some v →
          (materializeLocal p.1 (c p)).res.subst.map y = some v := by
        intro y v hyv
        by_cases hyx : y = x
        · subst hyx; rw [ReaderSubst.erase_map_self] at hyv; cases hyv
        · rw [ReaderSubst.erase_map_of_ne _ hyx] at hyv
          exact hsub y v hyv
      have hlive_nxt : ∀ z, ReaderLive S.rL.subst r_nxt.goals z →
          ReaderLive S.rL.subst S.rL.goals z := by
        intro z hz
        apply hlivem z
        have hz' : ReaderLive rm.subst
            (rm.goals.set netIdx ⟨ga_m.id, ga_m.atom.subst
              (ReaderSubst.single (Sum.inl x) (liftTermMap (n := n) S.wl.apply u)
                hnotW_uL).toFun⟩) z := by
          rw [hsubstm, ← hgoals_nxt]; exact hz
        have hback := readerLive_back_of_set_subst hget_m hocc_x hnotW_uL (hsubstm ▸ hres_x) hz'
        rwa [← hsubstm]
      exact ih hsub_erase run_nxt hprop_nxt (hused_nxt.trans husedm)
        (hsubst_nxt.trans hsubstm) hr_nxt_goals hlive_nxt
  have hsub_init : ∀ x u,
      ((materializeLocal p.1 (c p)).res.subst.erase (materializeLocal p.1 (c p)).netOutVar).map x =
        some u →
      (materializeLocal p.1 (c p)).res.subst.map x = some u := by
    intro x u hxu
    by_cases hxo : x = (materializeLocal p.1 (c p)).netOutVar
    · subst hxo; rw [ReaderSubst.erase_map_self] at hxu; cases hxu
    · rwa [ReaderSubst.erase_map_of_ne _ hxo] at hxu
  obtain ⟨r1, run1, hprop1, hused1, hsubst1, hgoals1, hlive1⟩ :=
    replay_resolve d.resolve hsub_init run0 hprop0 hused0 hsubst0 hr0_goals_eq hlive0
  let netAtom1 : Atom (LiftedLang Ag AppFn AppRel n) (GLPVar (LiftedVar Ag V)) :=
    networkAtom
      (fun k => if k = i then lfCons (lfMsg (lfAgentId (enum j).1) payloadL)
        (Term.var (.reader (Sum.inl d.nextOut))) else Term.var (.reader (S.netOutL k)))
      (fun k => Term.var (.writer (S.netInL k)))
  have hnet1_mk : mkNetAtom msgTermL = netAtom1 := by
    simp only [mkNetAtom, netAtom1, msgTermL, hjq]
  let netGoal1 : IdAtom (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
    ⟨Sum.inr S.netId, netAtom1⟩
  have hr1_goals_eq : r1.goals = S.rL.goals.set netIdx netGoal1 := by
    rw [hgoals1, hmsg_eq, hnet1_mk]
  have hr1_get : r1.goals[netIdx]? = some netGoal1 := by
    rw [hr1_goals_eq, List.getElem?_set_self hnetIdx_lt]
  have hr1_perm : r1.goals.Perm (netGoal1 :: (List.finRange n).flatMap agBlock) := by
    rw [hr1_goals_eq]
    exact perm_set_of_getElem? (b := netGoal1) (j := 0) S.goals_perm hnetIdx_some rfl
  have hr1_rem_perm : (listRemoveAt r1.goals netIdx).Perm ((List.finRange n).flatMap agBlock) :=
    ((listRemoveAt_perm hr1_get).trans hr1_perm).cons_inv
  have hso_r1 := asyncCGLP_so_preservation hso0 run1 hprop1 run1.length (le_refl _)
  rw [AsyncCGLPRun.resolventAt_last] at hso_r1
  have hnd_r1 : (idGoalVars r1.goals).Nodup := (goalSatisfiesSO_iff _).mp hso_r1
  have hnd_netAtom1 : netAtom1.vars.Nodup := by
    have hsub : [netAtom1].Sublist (idGoalToGoal r1.goals) :=
      List.singleton_sublist.mpr (List.mem_map.mpr ⟨netGoal1, List.mem_of_getElem? hr1_get, rfl⟩)
    simpa using hnd_r1.sublist (hsub.flatMap Atom.vars)
  let shift : LiftedVar Ag V → LiftedVar Ag V
    | .inl x => .inl x
    | .inr m => .inr (S.freshIdx + m)
  have hshift_inj : Function.Injective shift := by
    intro a b h
    cases a <;> cases b <;> simp only [shift, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact congrArg Sum.inl h
    · exact congrArg Sum.inr (Nat.add_left_cancel h)
  let sw : Equiv.Perm (LiftedVar Ag V) :=
    Equiv.swap (Sum.inl d.nextIn) (Sum.inr (S.freshIdx + (2 * j.1 + 1)))
  let ρ_net : GLPRenaming (LiftedVar Ag V) := ⟨sw ∘ shift, sw.injective.comp hshift_inj⟩
  have hρ_out : ∀ k : Fin n, ρ_net.onBase (netOutTpl k) = Sum.inr (S.freshIdx + 2 * k.1) := by
    intro k
    have hne1 : Sum.inr (S.freshIdx + 2 * k.1) ≠ (Sum.inl d.nextIn : LiftedVar Ag V) := by
      intro h; cases h
    have hne2 : Sum.inr (S.freshIdx + 2 * k.1) ≠
        (Sum.inr (S.freshIdx + (2 * j.1 + 1)) : LiftedVar Ag V) := by
      intro h; injection h with h; omega
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hρ_in_j : ρ_net.onBase (netInTpl j) = Sum.inl d.nextIn := Equiv.swap_apply_right _ _
  have hρ_in_ne : ∀ k : Fin n, k ≠ j →
      ρ_net.onBase (netInTpl k) = Sum.inr (S.freshIdx + (2 * k.1 + 1)) := by
    intro k hk
    have hne1 : Sum.inr (S.freshIdx + (2 * k.1 + 1)) ≠ (Sum.inl d.nextIn : LiftedVar Ag V) := by
      intro h; cases h
    have hne2 : Sum.inr (S.freshIdx + (2 * k.1 + 1)) ≠
        (Sum.inr (S.freshIdx + (2 * j.1 + 1)) : LiftedVar Ag V) := by
      intro h; injection h with h; exact hk (Fin.ext (by omega))
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hρ_pay : ρ_net.onBase (netPayTpl n) = Sum.inr (S.freshIdx + 2 * n) := by
    have hne1 : Sum.inr (S.freshIdx + 2 * n) ≠ (Sum.inl d.nextIn : LiftedVar Ag V) := by
      intro h; cases h
    have hne2 : Sum.inr (S.freshIdx + 2 * n) ≠
        (Sum.inr (S.freshIdx + (2 * j.1 + 1)) : LiftedVar Ag V) := by
      intro h; injection h with h; have := j.isLt; omega
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have htpl_fresh : ∀ u : LiftedVar Ag V,
      ((∃ k : Fin n, u = netOutTpl k) ∨ (∃ k : Fin n, u = netInTpl k) ∨ u = netPayTpl n) →
      ∀ w ∈ run1.usedVars, ρ_net.onBase u ≠ w.base := by
    intro u hu w hw hEq
    rw [hused1] at hw
    have hval : (ρ_net.onBase u = Sum.inl d.nextIn) ∨
        (∃ m, ρ_net.onBase u = Sum.inr m ∧ S.freshIdx ≤ m ∧ m < S.freshIdx + 2 * n + 1) := by
      rcases hu with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
      · right; exact ⟨S.freshIdx + 2 * k.1, hρ_out k, by omega, by have := k.isLt; omega⟩
      · by_cases hkj : k = j
        · subst hkj; exact Or.inl hρ_in_j
        · right; exact ⟨S.freshIdx + (2 * k.1 + 1), hρ_in_ne k hkj, by omega,
            by have := k.isLt; omega⟩
      · right; exact ⟨S.freshIdx + 2 * n, hρ_pay, by omega, by omega⟩
    rcases S.used_bound w hw with ⟨x, hwx, r, wr, hwr, hrx⟩ | ⟨m₀, hwm, hm₀⟩
    · rcases hval with hinl | ⟨m, hinr, _, _⟩
      · rw [hinl, hwx, Sum.inl.injEq] at hEq
        have hown_r : x.owner = some r.1 := hrx ▸ prev.agentUsedVars_owned hinit r wr hwr
        have hown_q : x.owner = some q.1 := hEq ▸ d.nextIn_owned
        have hqr : q = r := Subtype.ext (Option.some.inj (hown_q.symm.trans hown_r))
        subst hqr
        exact hfresh_q wr hwr (hEq.trans hrx.symm)
      · rw [hinr, hwx] at hEq; cases hEq
    · rcases hval with hinl | ⟨m, hinr, hge, _⟩
      · rw [hinl, hwm] at hEq; cases hEq
      · rw [hinr, hwm, Sum.inr.injEq] at hEq; omega
  obtain ⟨_, _, hlive1_sub, hjoint1_nd, hno_wr1, hcov1, hvars1_used, hsubst1_used⟩ :=
    asyncCGLP_resource_inv hso0 run1 hprop1
  obtain ⟨idxW, hidxW_get, hidxV_get, hbefore_idxW⟩ := networkClause_getElem?_and_first M enum hij
  have hbodyIds_fresh :
      [(Sum.inr (S.netId + 1) : LiftedId Ag Id)].Disjoint (idGoalIds r1.goals) := by
    intro lid hlid hmem
    simp only [List.mem_singleton] at hlid; subst hlid
    have hm' := (hr1_perm.map IdAtom.id).subset hmem
    simp only [agBlock, List.map_cons, List.mem_cons, List.map_flatMap, List.mem_flatMap,
      List.map_map, Function.comp_def, List.mem_map] at hm'
    rcases hm' with h1 | ⟨k, _, ga, _, h2⟩
    · simp only [netGoal1, Sum.inr.injEq] at h1; omega
    · cases h2
  have hlive1_to_S : ∀ y : LiftedVar Ag V, ReaderLive r1.subst r1.goals y →
      ReaderLive S.rL.subst S.rL.goals y :=
    fun y hy => hlive1 y (hsubst1 ▸ hy)
  have hnetIn_used_S : ∃ v ∈ S.runL.usedVars,
      v.base = Sum.inl (materializeLocal q.1 (c q)).netInVar := by
    have hres_ni := hjq ▸ S.netIn_res j
    have hni_goal : GLPVar.writer (S.netInL j) ∈ idGoalVars S.rL.goals :=
      List.mem_flatMap.mpr ⟨netGoal.atom, List.mem_map.mpr ⟨netGoal, hnet_mem, rfl⟩,
        (mem_networkAtom_vars_iff _ _ _).mpr (Or.inr ⟨j, by simp [termVars_var]⟩)⟩
    generalize hsrc : Term.var (L := LiftedLang Ag AppFn AppRel n)
      (GLPVar.reader (Sum.inl (materializeLocal q.1 (c q)).netInVar)) = t₁ at hres_ni
    generalize hdst : Term.var (L := LiftedLang Ag AppFn AppRel n)
      (GLPVar.reader (S.netInL j)) = t₂ at hres_ni
    cases hres_ni with
    | refl _ =>
      have hEq : Sum.inl (materializeLocal q.1 (c q)).netInVar = S.netInL j := by
        have h := hsrc.trans hdst.symm
        injection h with h1; injection h1
      obtain ⟨_, _, _, _, _, _, hvu, _⟩ := asyncCGLP_resource_inv hso0 S.runL S.propL
      rw [hEq]; exact hvu _ (List.mem_append_left _ hni_goal)
    | @step _ _ _ x u hmem_ni _ hocc _ _ =>
      rw [← hsrc, termVars_var, List.mem_singleton, GLPVar.reader.injEq] at hocc
      subst hocc
      obtain ⟨_, _, _, _, _, _, _, hsu⟩ := asyncCGLP_resource_inv hso0 S.runL S.propL
      exact hsu _ _ hmem_ni
  -- Shared closure helper for `used_bound` & `subst_dom_used` given any network clause `cl`
  -- whose variables are template vars and whose renamed vars form `cl'.vars`.
  let netOutL' : Fin n → LiftedVar Ag V := fun k => ρ_net.onBase (netOutTpl k)
  let netInL' : Fin n → LiftedVar Ag V := fun k => ρ_net.onBase (netInTpl k)
  have hmk_used_bound : ∀ (cl : Clause (LiftedLang Ag AppFn AppRel n) (GLPVar (LiftedVar Ag V))),
      (∀ u ∈ cl.vars, (∃ k : Fin n, u.base = netOutTpl k) ∨
        (∃ k : Fin n, u.base = netInTpl k) ∨ u.base = netPayTpl n) →
      ∀ v ∈ run1.usedVars ++ (cl.relabel ρ_net.apply).vars,
        (∃ (x : AgentVar Ag V), v.base = Sum.inl x ∧
          ∃ r : P, ∃ w ∈ (MaGLPRun.snoc prev (.coldcall p q sp' sq' d hc')).agentUsedVars r,
            w.base = x) ∨
        (∃ m : ℕ, v.base = Sum.inr m ∧ m < S.freshIdx + 2 * n + 1) := by
    intro cl hcl_tpl v hv
    rw [List.mem_append, hused1] at hv
    rcases hv with h1 | h2
    · rcases S.used_bound v h1 with ⟨x, hvx, r, wr, hwr, hrx⟩ | ⟨m, hvm, hm⟩
      · left; refine ⟨x, hvx, r, wr, ?_, hrx⟩
        by_cases hrq : r = q
        · subst hrq; simp only [MaGLPRun.agentUsedVars_snoc_coldcall, ↓reduceIte, List.mem_append]
          exact Or.inl hwr
        · simp only [MaGLPRun.agentUsedVars_snoc_coldcall, hrq, ↓reduceIte]; exact hwr
      · exact Or.inr ⟨m, hvm, by omega⟩
    · rw [Clause.vars_relabel, List.mem_map] at h2
      rcases h2 with ⟨u₀, hu₀, rfl⟩
      have hb : (ρ_net.apply u₀).base = ρ_net.onBase u₀.base := by cases u₀ <;> rfl
      rcases hcl_tpl u₀ hu₀ with ⟨k, hk⟩ | ⟨k, hk⟩ | hpay_u
      · right; exact ⟨S.freshIdx + 2 * k.1, by rw [hb, hk, hρ_out k], by have := k.isLt; omega⟩
      · by_cases hkj : k = j
        · subst hkj; left
          refine ⟨d.nextIn, by rw [hb, hk, hρ_in_j], q, .writer d.nextIn, ?_, rfl⟩
          simp
        · right; exact ⟨S.freshIdx + (2 * k.1 + 1), by rw [hb, hk, hρ_in_ne k hkj],
            by have := k.isLt; omega⟩
      · right; exact ⟨S.freshIdx + 2 * n, by rw [hb, hpay_u, hρ_pay], by omega⟩
  have hmk_subst_dom : ∀ (vs : List (GLPVar (LiftedVar Ag V))) (r : P) (x : AgentVar Ag V)
      (t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))),
      (materializeLocal r.1 (c' r)).res.subst.map x = some t →
      ∃ v ∈ run1.usedVars ++ vs, v.base = Sum.inl x := by
    intro vs r x t hm
    rw [hused1]
    by_cases hrq : r = q
    · subst hrq
      rw [hc', Function.update_self, materializeLocal_of_true d.mat_q_eq, d.subst_q_eq] at hm
      by_cases hx : x = (materializeLocal r.1 (c r)).netInVar
      · subst hx
        obtain ⟨v, hv, hvb⟩ := hnetIn_used_S
        exact ⟨v, List.mem_append_left _ hv, hvb⟩
      · rw [ReaderSubst.insert_map_of_ne _ hx] at hm
        obtain ⟨v, hv, hvb⟩ := S.subst_dom_used r x t hm
        exact ⟨v, List.mem_append_left _ hv, hvb⟩
    · obtain ⟨v, hv, hvb⟩ := S.subst_dom_used r x t (coldcall_subst_of_ne_q d hc' hrq hm)
      exact ⟨v, List.mem_append_left _ hv, hvb⟩
  have hmk_netOut : ∀ (r2 : Resolvent (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)
        (LiftedId Ag Id))
      (σ : WriterSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)),
      S.rL.subst.SubMap r2.subst →
      (∀ z u, σ.lookup z = some u → r2.subst.map z = some u) →
      (∀ k : Fin n, σ.lookup (ρ_net.onBase (netOutTpl k)) =
        some (if k = i then Term.var (.reader (Sum.inl d.nextOut))
          else Term.var (.reader (S.netOutL k)))) →
      ∀ k : Fin n, ResolvesTo r2.subst (Term.var (.reader (netOutL' k)))
        (Term.var (.reader (Sum.inl (materializeLocal (enum k).1 (c' (enum k))).netOutVar))) := by
    intro r2 σ hsub12 hsub_σ hlk_out k
    have hstep_k := ResolvesTo.single (hsub_σ _ _ (hlk_out k))
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte] at hstep_k
      rw [hip, hc', Function.update_of_ne hpq, Function.update_self,
        materializeLocal_of_true d.mat_p_eq, d.netOut_p_eq]
      exact hstep_k
    · simp only [hki, ↓reduceIte] at hstep_k
      have hne_p : enum k ≠ p := fun h => hki (enum.injective (h.trans hip.symm))
      have hno : (materializeLocal (enum k).1 (c' (enum k))).netOutVar =
          (materializeLocal (enum k).1 (c (enum k))).netOutVar := by
        by_cases hkq : enum k = q
        · rw [hkq, hc', Function.update_self, materializeLocal_of_true d.mat_q_eq, d.netOut_q_eq]
        · simp [hc', Function.update_of_ne hkq, Function.update_of_ne hne_p]
      rw [hno]; exact hstep_k.trans ((S.netOut_res k).mono hsub12)
  have hmk_netIn : ∀ (r2 : Resolvent (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)
        (LiftedId Ag Id))
      (σ : WriterSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)),
      S.rL.subst.SubMap r2.subst →
      (∀ z u, σ.lookup z = some u → r2.subst.map z = some u) →
      (∀ k : Fin n, k ≠ j → σ.lookup (S.netInL k) = some (Term.var (.reader (netInL' k)))) →
      ∀ k : Fin n, ResolvesTo r2.subst
        (Term.var (.reader (Sum.inl (materializeLocal (enum k).1 (c' (enum k))).netInVar)))
        (Term.var (.reader (netInL' k))) := by
    intro r2 σ hsub12 hsub_σ hlk_in k
    by_cases hkj : k = j
    · subst hkj
      rw [hjq, hc', Function.update_self, materializeLocal_of_true d.mat_q_eq, d.netIn_q_eq]
      simp only [netInL', hρ_in_j]; exact .refl _
    · have hne_q : enum k ≠ q := fun h => hkj (enum.injective (h.trans hjq.symm))
      have hni : (materializeLocal (enum k).1 (c' (enum k))).netInVar =
          (materializeLocal (enum k).1 (c (enum k))).netInVar := by
        by_cases hkp : enum k = p
        · rw [hkp, hc', Function.update_of_ne hpq, Function.update_self,
            materializeLocal_of_true d.mat_p_eq, d.netIn_p_eq]
        · simp [hc', Function.update_of_ne hne_q, Function.update_of_ne hkp]
      rw [hni]
      exact ((S.netIn_res k).mono hsub12).trans (ResolvesTo.single (hsub_σ _ _ (hlk_in k hkj)))
  -- Split cleanly on whether `d.payload` is a bare writer or not!
  by_cases hnotW_d : isWriterTerm d.payload = false
  · -- **Case B**: Non-writer payload (bare reader OR compound term) → `coldcallValClause`.
    have hnotW_pay : isWriterTerm payloadL = false := by
      rw [S.wl.liftTermMap_apply_isWriter]; exact hnotW_d
    let clV := coldcallValClause (AppFn := AppFn) (AppRel := AppRel) (V := V) enum i j
    let clV' := clV.relabel ρ_net.apply
    have hclV_tpl := coldcallClause_tpl_vars (AppFn := AppFn) (AppRel := AppRel) (V := V)
      enum i j true
    simp only [↓reduceIte] at hclV_tpl
    have hapart_usedV : VarsApart clV'.vars run1.usedVars := by
      rw [varsApart_iff]
      intro u hu ww hww hEq
      rw [Clause.vars_relabel, List.mem_map] at hu
      rcases hu with ⟨u₀, hu₀, rfl⟩
      have hb : (ρ_net.apply u₀).base = ρ_net.onBase u₀.base := by cases u₀ <;> rfl
      rw [hb] at hEq
      exact htpl_fresh u₀.base (hclV_tpl u₀ hu₀) ww hww hEq
    have hapart_goalsV : VarsApart clV'.vars (idGoalVars r1.goals) := by
      rw [varsApart_iff]
      intro u hu ww hww hEq
      obtain ⟨w', hw', hwb⟩ := hvars1_used ww (List.mem_append_left _ hww)
      exact (varsApart_iff _ _).mp hapart_usedV u hu w' hw' (hEq.trans hwb.symm)
    have hapart_netV : VarsApart clV'.vars netAtom1.vars := by
      rw [varsApart_iff]
      intro u hu ww hww hEq
      exact (varsApart_iff _ _).mp hapart_goalsV u hu ww
        (List.mem_flatMap.mpr ⟨netAtom1, List.mem_map.mpr
          ⟨netGoal1, List.mem_of_getElem? hr1_get, rfl⟩, hww⟩) hEq
    obtain ⟨σV, hmguV, hlkV_out, hlkV_in, hlkV_pay, hdomV⟩ :=
      coldcallValClause_isWriterMGU enum i j S.netOutL S.netInL payloadL hnotW_pay
        (Sum.inl d.nextOut) ρ_net netAtom1 rfl hnd_netAtom1 hapart_netV
    have hfirstV : ∀ k < idxW + 1, ∀ c',
        (liftedProgram M enum).clauses[k]? = some c' → ¬ CanReduceWith netAtom1 c' := by
      intro k hk c' hc'
      by_cases hkeq : k = idxW
      · subst hkeq
        rw [hidxW_get, Option.some.injEq] at hc'; subst hc'
        exact not_canReduceWith_writerClause_of_nonWriter enum i j hnotW_pay
      · have hlt : k < idxW := by omega
        rcases hbefore_idxW k hlt c' hc' with ⟨c₀, rfl⟩ | ⟨i', j', hne, hcc⟩
        · exact not_canReduceWith_network_of_lift
        · rcases hcc with rfl | rfl
          · exact (not_canReduceWith_network_ne_pair enum hne).1
          · exact (not_canReduceWith_network_ne_pair enum hne).2
    let r2 : Resolvent (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
      ⟨substIdGoal (listRemoveAt r1.goals netIdx ++
          ([(Sum.inr (S.netId + 1) : LiftedId Ag Id)].zipWith IdAtom.mk clV'.body)) σV.toFun,
       r1.subst.union (ReaderSubst.ofWriterSubst σV)⟩
    let stepV : AsyncCGLPReduceData (liftedProgram M enum) r1 r2 :=
      { goalIdx := netIdx
        goal := netGoal1
        goal_mem := hr1_get
        clauseIdx := idxW + 1
        clause := clV
        clause_mem := hidxV_get
        first_clause := hfirstV
        rename := ρ_net
        apart_goal := hapart_netV
        mgu := σV
        is_mgu := hmguV
        bodyIds := [Sum.inr (S.netId + 1)]
        bodyIds_len := rfl
        bodyIds_nodup := List.nodup_singleton _
        bodyIds_fresh := hbodyIds_fresh
        goals_eq := rfl
        subst_eq := rfl }
    let run2 : AsyncCGLPRun (liftedProgram M enum) (liftedInitGoal init enum) r2 :=
      .snoc run1 (.reduce stepV)
    have hprop2 : run2.IsProper :=
      (AsyncCGLPRun.isProper_snoc_reduce_iff run1 stepV).mpr ⟨hprop1, hapart_usedV, hapart_goalsV⟩
    have hσV_disj : ∀ z ∈ σV.dom, r1.subst.map z = none := by
      intro z hz
      cases hm : r1.subst.map z with
      | none => rfl
      | some s =>
        rcases WriterSubst.mem_dom_of_isWriterMGU hmguV hz with hzA | hzH
        · exact False.elim (hno_wr1 z s hm (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨netAtom1, List.mem_map.mpr
              ⟨netGoal1, List.mem_of_getElem? hr1_get, rfl⟩, hzA⟩)))
        · obtain ⟨u, hu, hub⟩ := hsubst1_used z s hm
          exact False.elim ((varsApart_iff clV'.vars run1.usedVars).mp hapart_usedV
            (.writer z) (List.mem_append_left _ hzH) u hu hub.symm)
    have hsub12 : S.rL.subst.SubMap r2.subst := by
      rw [← hsubst1]; exact ReaderSubst.subMap_union_left _ _
    have hsub_σV : ∀ z u, σV.lookup z = some u → r2.subst.map z = some u := by
      intro z u hlu
      have hz : z ∈ σV.dom :=
        List.mem_map.mpr ⟨(z, u), (σV.lookup_eq_some_iff z u).mp hlu, rfl⟩
      change (r1.subst.union (ReaderSubst.ofWriterSubst σV)).map z = some u
      rw [ReaderSubst.union_map_of_none (hσV_disj z hz), ReaderSubst.ofWriterSubst_map, hlu]
    have hσV_fix_rem : ∀ z ∈ σV.dom,
        GLPVar.writer z ∉ idGoalVars (listRemoveAt r1.goals netIdx) := by
      intro z hz hm
      rcases WriterSubst.mem_dom_of_isWriterMGU hmguV hz with hzA | hzH
      · have hnd_rem := (idGoalVars_removeAt_perm hr1_get).nodup_iff.mpr hnd_r1
        exact (List.nodup_append.mp hnd_rem).2.2 _ hzA _ hm rfl
      · have hm1 : GLPVar.writer z ∈ idGoalVars r1.goals :=
          (idGoalVars_removeAt_perm hr1_get).subset (List.mem_append_right _ hm)
        exact (varsApart_iff clV'.vars (idGoalVars r1.goals)).mp hapart_goalsV
          (.writer z) (List.mem_append_left _ hzH) (.writer z) hm1 rfl
    have hσV_fix_body : ∀ k : Fin n, ρ_net.onBase (netInTpl k) ∉ σV.dom := by
      intro k hm
      rcases hdomV _ hm with h1 | ⟨k', h2⟩ | ⟨k', h3⟩
      · have := ρ_net.injective h1
        simp only [netInTpl_eq_inr, netPayTpl_eq_inr, Sum.inr.injEq] at this
        have := k.isLt; omega
      · have := ρ_net.injective h2
        simp only [netInTpl_eq_inr, netOutTpl_eq_inr, Sum.inr.injEq] at this; omega
      · exact (varsApart_iff _ _).mp hapart_netV (.writer (ρ_net.onBase (netInTpl k)))
          (List.mem_append_right _ (by
            simp only [clV', clV, coldcallValClause_body, Clause.relabel_body, relabelGoal_cons,
              relabelGoal_nil, goalVars_cons, goalVars_nil, List.append_nil,
              Atom.vars_relabel, List.mem_map]
            exact ⟨.writer (netInTpl k), by
              rw [networkBodyAtom_eq_networkAtom]
              exact (mem_networkAtom_vars_iff _ _ _).mpr (Or.inr ⟨k, by simp [termVars_var]⟩),
              ρ_net.apply_writer _⟩))
          (.writer (S.netInL k'))
          ((mem_networkAtom_vars_iff _ _ _).mpr (Or.inr ⟨k', by simp [termVars_var]⟩)) h3
    have hgoals_perm2 : r2.goals.Perm (⟨Sum.inr (S.netId + 1),
        networkAtom (fun k => Term.var (.reader (netOutL' k)))
          (fun k => Term.var (.writer (netInL' k)))⟩ ::
        (List.finRange n).flatMap (fun k =>
          (materializeLocal (enum k).1 (c' (enum k))).res.goals.map (fun g =>
            ⟨Sum.inl ((enum k).1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩))) := by
      have hag_eq : (List.finRange n).flatMap (fun k =>
          (materializeLocal (enum k).1 (c' (enum k))).res.goals.map (fun g =>
            ⟨Sum.inl ((enum k).1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩)) =
          (List.finRange n).flatMap agBlock := by
        refine congrArg (fun g => (List.finRange n).flatMap g) (funext fun k => ?_)
        by_cases hkp : enum k = p
        · simp [agBlock, hkp, hc', Function.update_of_ne hpq, Function.update_self,
            materializeLocal_of_true d.mat_p_eq, d.goals_p_eq]
        · by_cases hkq : enum k = q
          · simp [agBlock, hkq, hc', Function.update_self,
              materializeLocal_of_true d.mat_q_eq, d.goals_q_eq]
          · simp [agBlock, hc', Function.update_of_ne hkq, Function.update_of_ne hkp]
      rw [hag_eq]
      change (substIdGoal (listRemoveAt r1.goals netIdx ++ _) σV.toFun).Perm _
      rw [show substIdGoal (listRemoveAt r1.goals netIdx ++
            ([(Sum.inr (S.netId + 1) : LiftedId Ag Id)].zipWith IdAtom.mk clV'.body)) σV.toFun =
          substIdGoal (listRemoveAt r1.goals netIdx) σV.toFun ++
            substIdGoal ([(Sum.inr (S.netId + 1) : LiftedId Ag Id)].zipWith IdAtom.mk clV'.body)
              σV.toFun
          from List.map_append ..,
        substIdGoal_eq_self_of_disj hσV_fix_rem,
        show clV'.body = relabelGoal ρ_net.apply
          [networkBodyAtom (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V) (n := n)]
          from rfl,
        coldcall_body_eq (Id := Id) ρ_net σV S.netId hσV_fix_body]
      exact (List.perm_append_singleton _ _).trans (List.Perm.cons _ hr1_rem_perm)
    refine ⟨
      { rL := r2
        runL := run2
        propL := hprop2
        wl := S.wl
        netOutL := netOutL'
        netInL := netInL'
        netId := S.netId + 1
        freshIdx := S.freshIdx + 2 * n + 1
        goals_perm := hgoals_perm2
        subst_live := ?_
        netOut_res := hmk_netOut r2 σV hsub12 hsub_σV hlkV_out
        netIn_res := hmk_netIn r2 σV hsub12 hsub_σV (fun k hk => by
          have h := hlkV_in k; simp only [hk, ↓reduceIte] at h; exact h)
        wl_chain := fun x => (S.wl_chain x).mono hsub12
        used_bound := hmk_used_bound clV hclV_tpl
        subst_dom_used := hmk_subst_dom clV'.vars
        wl_used := fun x hx =>
          ⟨let ⟨v, hv, hvb⟩ := (S.wl_used x hx).1;
            ⟨v, List.mem_append_left _ (hused1.symm ▸ hv), hvb⟩,
           let ⟨m, hm, hmlt⟩ := (S.wl_used x hx).2; ⟨m, hm, by omega⟩⟩ }⟩
    intro r x t hmap hlive2
    by_cases hrq : r = q
    · subst hrq
      rw [hc', Function.update_self, materializeLocal_of_true d.mat_q_eq, d.subst_q_eq] at hmap
      by_cases hx_in : x = (materializeLocal r.1 (c r)).netInVar
      · subst hx_in
        rw [ReaderSubst.insert_map_self, Option.some.injEq] at hmap
        subst hmap
        have h1 := (hjq ▸ S.netIn_res j).mono hsub12
        have hlk := hlkV_in j
        simp only [↓reduceIte] at hlk
        have h2 := ResolvesTo.single (hsub_σV _ _ hlk)
        have hpay_map := hsub_σV _ _ hlkV_pay
        have h3 : ResolvesTo r2.subst
            (lfCons (lfMsg (lfAgentId (enum j).1)
              (Term.var (.reader (ρ_net.onBase (netPayTpl n)))))
              (Term.var (.reader (ρ_net.onBase (netInTpl j)))))
            (lfCons (lfMsg (lfAgentId (enum j).1) payloadL)
              (Term.var (.reader (Sum.inl d.nextIn)))) := by
          rw [hρ_in_j]
          have hne_pay : payloadL ≠ Term.var (.reader (ρ_net.onBase (netPayTpl n))) := by
            intro hEq
            have hm_in : GLPVar.reader (ρ_net.onBase (netPayTpl n)) ∈ netAtom1.vars :=
              (mem_networkAtom_vars_iff _ _ _).mpr (Or.inl ⟨i, by
                simp [termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, hEq, termVars_var]⟩)
            have hm_cl : GLPVar.writer (ρ_net.onBase (netPayTpl n)) ∈ clV'.vars := by
              rw [Clause.vars_relabel, List.mem_map]
              refine ⟨.writer (netPayTpl n), List.mem_append_left _ ?_, ρ_net.apply_writer _⟩
              rw [coldcallValClause_head]
              exact (mem_networkAtom_vars_iff _ _ _).mpr (Or.inl ⟨i, by
                simp [termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]⟩)
            exact (varsApart_iff _ _).mp hapart_netV _ hm_cl _ hm_in rfl
          have hne_in : Sum.inl d.nextIn ≠ ρ_net.onBase (netPayTpl n) := by
            rw [hρ_pay]; intro h; cases h
          exact .step hpay_map hne_pay
            (by simp [termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var])
            (by simp [subst_lfCons, subst_lfMsg, subst_lfAgentId, Term.subst,
              ReaderSubst.toFun_single_reader_self,
              ReaderSubst.toFun_single_reader_of_ne hne_in])
            (.refl _)
        have hlft_eq : liftTermMap (n := n) S.wl.apply
            (mgCons (mgMsg (mgAgentId r.1) d.payload) (Term.var (.reader d.nextIn))) =
            lfCons (lfMsg (lfAgentId (enum j).1) payloadL)
              (Term.var (.reader (Sum.inl d.nextIn))) := by
          rw [liftTermMap_mgCons, liftTermMap_mgMsg, liftTermMap_mgAgentId, hjq]; rfl
        rw [hlft_eq]; exact (h1.trans h2).trans h3
      · rw [ReaderSubst.insert_map_of_ne _ hx_in] at hmap
        obtain ⟨u_x, hu_x, hub_x⟩ := S.subst_dom_used r x t hmap
        have hx_not_clV : ∀ v ∈ clV'.vars, v.base ≠ Sum.inl x := fun v hv hEq =>
          (varsApart_iff clV'.vars run1.usedVars).mp hapart_usedV v hv u_x (hused1.symm ▸ hu_x)
            (hEq.trans hub_x.symm)
        have hlive1 := readerLive_back_of_reduce hso0 run1 stepV hprop2 hlive2 hx_not_clV
        exact (S.subst_live r x t hmap (hlive1_to_S _ hlive1)).mono hsub12
    · have hmap_old := coldcall_subst_of_ne_q d hc' hrq hmap
      obtain ⟨u_x, hu_x, hub_x⟩ := S.subst_dom_used r x t hmap_old
      have hx_not_clV : ∀ v ∈ clV'.vars, v.base ≠ Sum.inl x := fun v hv hEq =>
        (varsApart_iff clV'.vars run1.usedVars).mp hapart_usedV v hv u_x (hused1.symm ▸ hu_x)
          (hEq.trans hub_x.symm)
      have hlive1 := readerLive_back_of_reduce hso0 run1 stepV hprop2 hlive2 hx_not_clV
      exact (S.subst_live r x t hmap_old (hlive1_to_S _ hlive1)).mono hsub12
  · -- **Case A**: Bare-writer payload `d.payload = Term.var (.writer w)` → `coldcallWriterClause`.
    have hw_ex : ∃ w : AgentVar Ag V, d.payload = Term.var (.writer w) := by
      cases hpay : d.payload with
      | var v =>
        cases v with
        | writer w => exact ⟨w, rfl⟩
        | reader _ => exact False.elim (hnotW_d (by rw [hpay]; exact isWriterTerm_reader _))
      | func _ _ => exact False.elim (hnotW_d (by rw [hpay]; exact isWriterTerm_func _ _))
    rcases hw_ex with ⟨w, hpay⟩
    let clW := coldcallWriterClause (AppFn := AppFn) (AppRel := AppRel) (V := V) enum i j
    let clW' := clW.relabel ρ_net.apply
    have hclW_tpl := coldcallClause_tpl_vars (AppFn := AppFn) (AppRel := AppRel) (V := V)
      enum i j false
    simp only [Bool.false_eq_true, ↓reduceIte] at hclW_tpl
    have hapart_usedW : VarsApart clW'.vars run1.usedVars := by
      rw [varsApart_iff]
      intro u hu ww hww hEq
      rw [Clause.vars_relabel, List.mem_map] at hu
      rcases hu with ⟨u₀, hu₀, rfl⟩
      have hb : (ρ_net.apply u₀).base = ρ_net.onBase u₀.base := by cases u₀ <;> rfl
      rw [hb] at hEq
      exact htpl_fresh u₀.base (hclW_tpl u₀ hu₀) ww hww hEq
    have hapart_goalsW : VarsApart clW'.vars (idGoalVars r1.goals) := by
      rw [varsApart_iff]
      intro u hu ww hww hEq
      obtain ⟨w', hw', hwb⟩ := hvars1_used ww (List.mem_append_left _ hww)
      exact (varsApart_iff _ _).mp hapart_usedW u hu w' hw' (hEq.trans hwb.symm)
    have hapart_netW : VarsApart clW'.vars netAtom1.vars := by
      rw [varsApart_iff]
      intro u hu ww hww hEq
      exact (varsApart_iff _ _).mp hapart_goalsW u hu ww
        (List.mem_flatMap.mpr ⟨netAtom1, List.mem_map.mpr
          ⟨netGoal1, List.mem_of_getElem? hr1_get, rfl⟩, hww⟩) hEq
    have hnet1_w : netAtom1 = networkAtom
        (fun k => if k = i then lfCons (lfMsg (lfAgentId (enum j).1)
          (Term.var (.writer (S.wl.fw w)))) (Term.var (.reader (Sum.inl d.nextOut)))
          else Term.var (.reader (S.netOutL k)))
        (fun k => Term.var (.writer (S.netInL k))) := by
      simp [netAtom1, payloadL, hpay]
    obtain ⟨σW, hmguW, hlkW_out, hlkW_in, hlkW_w, hdomW⟩ :=
      coldcallWriterClause_isWriterMGU enum i j S.netOutL S.netInL (S.wl.fw w) (Sum.inl d.nextOut)
        ρ_net netAtom1 hnet1_w hnd_netAtom1 hapart_netW
    have hfirstW : ∀ k < idxW, ∀ c',
        (liftedProgram M enum).clauses[k]? = some c' → ¬ CanReduceWith netAtom1 c' := by
      intro k hk c' hc'
      rcases hbefore_idxW k hk c' hc' with ⟨c₀, rfl⟩ | ⟨i', j', hne, hcc⟩
      · exact not_canReduceWith_network_of_lift
      · rcases hcc with rfl | rfl
        · exact (not_canReduceWith_network_ne_pair enum hne).1
        · exact (not_canReduceWith_network_ne_pair enum hne).2
    let r2 : Resolvent (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
      ⟨substIdGoal (listRemoveAt r1.goals netIdx ++
          ([(Sum.inr (S.netId + 1) : LiftedId Ag Id)].zipWith IdAtom.mk clW'.body)) σW.toFun,
       r1.subst.union (ReaderSubst.ofWriterSubst σW)⟩
    let stepW : AsyncCGLPReduceData (liftedProgram M enum) r1 r2 :=
      { goalIdx := netIdx
        goal := netGoal1
        goal_mem := hr1_get
        clauseIdx := idxW
        clause := clW
        clause_mem := hidxW_get
        first_clause := hfirstW
        rename := ρ_net
        apart_goal := hapart_netW
        mgu := σW
        is_mgu := hmguW
        bodyIds := [Sum.inr (S.netId + 1)]
        bodyIds_len := rfl
        bodyIds_nodup := List.nodup_singleton _
        bodyIds_fresh := hbodyIds_fresh
        goals_eq := rfl
        subst_eq := rfl }
    let run2 : AsyncCGLPRun (liftedProgram M enum) (liftedInitGoal init enum) r2 :=
      .snoc run1 (.reduce stepW)
    have hprop2 : run2.IsProper :=
      (AsyncCGLPRun.isProper_snoc_reduce_iff run1 stepW).mpr ⟨hprop1, hapart_usedW, hapart_goalsW⟩
    have hσW_disj : ∀ z ∈ σW.dom, r1.subst.map z = none := by
      intro z hz
      cases hm : r1.subst.map z with
      | none => rfl
      | some s =>
        rcases WriterSubst.mem_dom_of_isWriterMGU hmguW hz with hzA | hzH
        · exact False.elim (hno_wr1 z s hm (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨netAtom1, List.mem_map.mpr
              ⟨netGoal1, List.mem_of_getElem? hr1_get, rfl⟩, hzA⟩)))
        · obtain ⟨u, hu, hub⟩ := hsubst1_used z s hm
          exact False.elim ((varsApart_iff clW'.vars run1.usedVars).mp hapart_usedW
            (.writer z) (List.mem_append_left _ hzH) u hu hub.symm)
    have hsub12 : S.rL.subst.SubMap r2.subst := by
      rw [← hsubst1]; exact ReaderSubst.subMap_union_left _ _
    have hsub_σW : ∀ z u, σW.lookup z = some u → r2.subst.map z = some u := by
      intro z u hlu
      have hz : z ∈ σW.dom :=
        List.mem_map.mpr ⟨(z, u), (σW.lookup_eq_some_iff z u).mp hlu, rfl⟩
      change (r1.subst.union (ReaderSubst.ofWriterSubst σW)).map z = some u
      rw [ReaderSubst.union_map_of_none (hσW_disj z hz), ReaderSubst.ofWriterSubst_map, hlu]
    have hfresh_pay : ∀ y, S.wl.fw y ≠ Sum.inr (S.freshIdx + 2 * n) := by
      intro y hEq
      have hne_inl : S.wl.fw y ≠ Sum.inl y := by rw [hEq]; intro h; cases h
      obtain ⟨_, m, hm, hmlt⟩ := S.wl_used y hne_inl
      rw [hm, Sum.inr.injEq] at hEq; omega
    let wl' := S.wl.update w (S.freshIdx + 2 * n) hfresh_pay
    have hw_in_net1 : GLPVar.writer (S.wl.fw w) ∈ netAtom1.vars := by
      rw [hnet1_w]
      exact (mem_networkAtom_vars_iff _ _ _).mpr (Or.inl ⟨i, by
        simp [termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]⟩)
    have hw_not_ag : GLPVar.writer (S.wl.fw w) ∉
        idGoalVars ((List.finRange n).flatMap agBlock) := by
      have hnd_p : (netAtom1.vars ++ idGoalVars ((List.finRange n).flatMap agBlock)).Nodup := by
        simpa [idGoalVars_eq_goalVars, idGoalToGoal_eq_map, goalVars_eq_flatMap] using
          (goalVars_perm_of_perm (hr1_perm.map IdAtom.atom)).nodup_iff.mp hnd_r1
      exact fun hm => (List.nodup_append.mp hnd_p).2.2 _ hw_in_net1 _ hm rfl
    have hwl'_eq_on_term : ∀ t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)),
        GLPVar.writer w ∉ termVars t →
        liftTermMap (n := n) wl'.apply t = liftTermMap (n := n) S.wl.apply t := by
      intro t ht
      induction t with
      | var v =>
        cases v with
        | reader _ => rfl
        | writer y =>
          have hyw : y ≠ w := fun h => ht (by rw [h]; simp [termVars_var])
          simp [wl', S.wl.fw_update_of_ne hyw]
      | func g ts ih =>
        simp only [liftTermMap_func]; congr 1; funext idx
        exact ih idx (fun hm => ht (by
          rw [termVars_func, List.mem_flatMap]; exact ⟨idx, List.mem_finRange idx, hm⟩))
    have hwl'_agBlock : ∀ k : Fin n,
        (materializeLocal (enum k).1 (c' (enum k))).res.goals.map
          (fun g => ⟨Sum.inl ((enum k).1, g.id), liftAtomMap (n := n) wl'.apply g.atom⟩) =
        agBlock k := by
      intro k
      have hgk : (materializeLocal (enum k).1 (c' (enum k))).res.goals =
          (materializeLocal (enum k).1 (c (enum k))).res.goals := by
        by_cases hkp : enum k = p
        · rw [hkp, hc', Function.update_of_ne hpq, Function.update_self,
            materializeLocal_of_true d.mat_p_eq, d.goals_p_eq]
        · by_cases hkq : enum k = q
          · rw [hkq, hc', Function.update_self, materializeLocal_of_true d.mat_q_eq, d.goals_q_eq]
          · simp [hc', Function.update_of_ne hkq, Function.update_of_ne hkp]
      rw [hgk]
      refine List.map_congr_left (fun ga hga => ?_)
      simp only [IdAtom.mk.injEq, true_and]
      cases ha : ga.atom with
      | mk ar rel args =>
        simp only [liftAtomMap_mk]; congr 1; funext idx
        apply hwl'_eq_on_term
        intro hw_in
        apply hw_not_ag
        refine List.mem_flatMap.mpr ⟨liftAtomMap (n := n) S.wl.apply ga.atom,
          List.mem_map.mpr ⟨⟨Sum.inl ((enum k).1, ga.id),
            liftAtomMap (n := n) S.wl.apply ga.atom⟩,
            List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
              List.mem_map.mpr ⟨ga, hga, rfl⟩⟩, rfl⟩, ?_⟩
        rw [liftAtomMap_vars]
        exact List.mem_map.mpr ⟨.writer w, ha ▸ Atom.mem_vars.mpr ⟨idx, hw_in⟩, rfl⟩
    have hσW_fix_rem : ∀ z ∈ σW.dom,
        GLPVar.writer z ∉ idGoalVars (listRemoveAt r1.goals netIdx) := by
      intro z hz hm
      rcases WriterSubst.mem_dom_of_isWriterMGU hmguW hz with hzA | hzH
      · have hnd_rem := (idGoalVars_removeAt_perm hr1_get).nodup_iff.mpr hnd_r1
        exact (List.nodup_append.mp hnd_rem).2.2 _ hzA _ hm rfl
      · have hm1 : GLPVar.writer z ∈ idGoalVars r1.goals :=
          (idGoalVars_removeAt_perm hr1_get).subset (List.mem_append_right _ hm)
        exact (varsApart_iff clW'.vars (idGoalVars r1.goals)).mp hapart_goalsW
          (.writer z) (List.mem_append_left _ hzH) (.writer z) hm1 rfl
    have hσW_fix_body : ∀ k : Fin n, ρ_net.onBase (netInTpl k) ∉ σW.dom := by
      intro k hm
      rcases hdomW _ hm with h1 | ⟨k', h2⟩ | ⟨k', h3⟩
      · exact (varsApart_iff _ _).mp hapart_netW (.writer (ρ_net.onBase (netInTpl k)))
          (List.mem_append_right _ (by
            simp only [clW', clW, coldcallWriterClause_body, Clause.relabel_body, relabelGoal_cons,
              relabelGoal_nil, goalVars_cons, goalVars_nil, List.append_nil,
              Atom.vars_relabel, List.mem_map]
            exact ⟨.writer (netInTpl k), by
              rw [networkBodyAtom_eq_networkAtom]
              exact (mem_networkAtom_vars_iff _ _ _).mpr (Or.inr ⟨k, by simp [termVars_var]⟩),
              ρ_net.apply_writer _⟩))
          (.writer (S.wl.fw w)) hw_in_net1 h1
      · have := ρ_net.injective h2
        simp only [netInTpl_eq_inr, netOutTpl_eq_inr, Sum.inr.injEq] at this; omega
      · exact (varsApart_iff _ _).mp hapart_netW (.writer (ρ_net.onBase (netInTpl k)))
          (List.mem_append_right _ (by
            simp only [clW', clW, coldcallWriterClause_body, Clause.relabel_body, relabelGoal_cons,
              relabelGoal_nil, goalVars_cons, goalVars_nil, List.append_nil,
              Atom.vars_relabel, List.mem_map]
            exact ⟨.writer (netInTpl k), by
              rw [networkBodyAtom_eq_networkAtom]
              exact (mem_networkAtom_vars_iff _ _ _).mpr (Or.inr ⟨k, by simp [termVars_var]⟩),
              ρ_net.apply_writer _⟩))
          (.writer (S.netInL k'))
          ((mem_networkAtom_vars_iff _ _ _).mpr (Or.inr ⟨k', by simp [termVars_var]⟩)) h3
    have hgoals_perm2 : r2.goals.Perm (⟨Sum.inr (S.netId + 1),
        networkAtom (fun k => Term.var (.reader (netOutL' k)))
          (fun k => Term.var (.writer (netInL' k)))⟩ ::
        (List.finRange n).flatMap (fun k =>
          (materializeLocal (enum k).1 (c' (enum k))).res.goals.map (fun g =>
            ⟨Sum.inl ((enum k).1, g.id), liftAtomMap (n := n) wl'.apply g.atom⟩))) := by
      have hag_eq : (List.finRange n).flatMap (fun k =>
          (materializeLocal (enum k).1 (c' (enum k))).res.goals.map (fun g =>
            ⟨Sum.inl ((enum k).1, g.id), liftAtomMap (n := n) wl'.apply g.atom⟩)) =
          (List.finRange n).flatMap agBlock :=
        congrArg (fun g => (List.finRange n).flatMap g) (funext hwl'_agBlock)
      rw [hag_eq]
      change (substIdGoal (listRemoveAt r1.goals netIdx ++ _) σW.toFun).Perm _
      rw [show substIdGoal (listRemoveAt r1.goals netIdx ++
            ([(Sum.inr (S.netId + 1) : LiftedId Ag Id)].zipWith IdAtom.mk clW'.body)) σW.toFun =
          substIdGoal (listRemoveAt r1.goals netIdx) σW.toFun ++
            substIdGoal ([(Sum.inr (S.netId + 1) : LiftedId Ag Id)].zipWith IdAtom.mk clW'.body)
              σW.toFun
          from List.map_append ..,
        substIdGoal_eq_self_of_disj hσW_fix_rem,
        show clW'.body = relabelGoal ρ_net.apply
          [networkBodyAtom (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V) (n := n)]
          from rfl,
        coldcall_body_eq (Id := Id) ρ_net σW S.netId hσW_fix_body]
      exact (List.perm_append_singleton _ _).trans (List.Perm.cons _ hr1_rem_perm)
    have hwr_preserve : ∀ (r : P) (x : AgentVar Ag V)
        (t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))),
        (materializeLocal r.1 (c r)).res.subst.map x = some t →
        ReaderLive r2.subst r2.goals (Sum.inl x) →
        ResolvesTo r2.subst (Term.var (.reader (Sum.inl x)))
          (liftTermMap (n := n) wl'.apply t) := by
      intro r x t hmap_old hlive2
      obtain ⟨u_x, hu_x, hub_x⟩ := S.subst_dom_used r x t hmap_old
      have hx_not_clW : ∀ v ∈ clW'.vars, v.base ≠ Sum.inl x := fun v hv hEq =>
        (varsApart_iff clW'.vars run1.usedVars).mp hapart_usedW v hv u_x (hused1.symm ▸ hu_x)
          (hEq.trans hub_x.symm)
      have hlive1 := readerLive_back_of_reduce hso0 run1 stepW hprop2 hlive2 hx_not_clW
      have hliveS := hlive1_to_S _ hlive1
      have hres_old := S.subst_live r x t hmap_old hliveS
      have hwr_not : GLPVar.writer w ∉ termVars t := by
        intro hwt
        have hxr := readerLive_in_live hlive1_sub hcov1 hlive1
        have hwr := (resolvesTo_vars_in_live hlive1_sub hcov1 (hsubst1.symm ▸ hres_old)
          (fun v hv => by
            simp only [termVars_var, List.mem_singleton] at hv; subst hv; exact hxr)
          (fun _ hw => by simp [termVars_var] at hw)).2 (S.wl.fw w) (by
            rw [liftTermMap_vars]; exact List.mem_map.mpr ⟨.writer w, hwt, rfl⟩)
        exact (List.nodup_append.mp hjoint1_nd).2.2 _
          (List.mem_flatMap.mpr ⟨netAtom1, List.mem_map.mpr
            ⟨netGoal1, List.mem_of_getElem? hr1_get, rfl⟩, hw_in_net1⟩) _ hwr rfl
      rw [hwl'_eq_on_term t hwr_not]
      exact hres_old.mono hsub12
    refine ⟨
      { rL := r2
        runL := run2
        propL := hprop2
        wl := wl'
        netOutL := netOutL'
        netInL := netInL'
        netId := S.netId + 1
        freshIdx := S.freshIdx + 2 * n + 1
        goals_perm := hgoals_perm2
        subst_live := ?_
        netOut_res := hmk_netOut r2 σW hsub12 hsub_σW hlkW_out
        netIn_res := hmk_netIn r2 σW hsub12 hsub_σW (fun k hk => by
          have h := hlkW_in k; simp only [hk, ↓reduceIte] at h; exact h)
        wl_chain := ?_
        used_bound := hmk_used_bound clW hclW_tpl
        subst_dom_used := hmk_subst_dom clW'.vars
        wl_used := ?_ }⟩
    · intro r x t hmap hlive2
      by_cases hrq : r = q
      · subst hrq
        rw [hc', Function.update_self, materializeLocal_of_true d.mat_q_eq, d.subst_q_eq] at hmap
        by_cases hx_in : x = (materializeLocal r.1 (c r)).netInVar
        · subst hx_in
          rw [ReaderSubst.insert_map_self, Option.some.injEq] at hmap
          subst hmap
          have h1 := (hjq ▸ S.netIn_res j).mono hsub12
          have hlk := hlkW_in j
          simp only [↓reduceIte] at hlk
          have h2 : ResolvesTo r2.subst (Term.var (.reader (S.netInL j)))
              (lfCons (lfMsg (lfAgentId (enum j).1)
                (Term.var (.writer (ρ_net.onBase (netPayTpl n)))))
                (Term.var (.reader (ρ_net.onBase (netInTpl j))))) :=
            ResolvesTo.single (hsub_σW _ _ hlk)
          refine h1.trans ?_
          rw [hρ_pay, hρ_in_j, hjq] at h2
          rw [liftTermMap_mgCons, liftTermMap_mgMsg, liftTermMap_mgAgentId, hpay]
          simpa [wl'] using h2
        · rw [ReaderSubst.insert_map_of_ne _ hx_in] at hmap
          exact hwr_preserve r x t hmap hlive2
      · exact hwr_preserve r x t (coldcall_subst_of_ne_q d hc' hrq hmap) hlive2
    · intro x
      by_cases hxw : x = w
      · subst hxw
        simp only [wl', WriterLift.fw_update_self]
        have hmap_w := hsub_σW _ _ hlkW_w
        rw [hρ_pay] at hmap_w
        refine ((S.wl_chain x).mono hsub12).snoc hmap_w ?_
        intro k hk
        have hne_inl : S.wl.fw x ≠ Sum.inl x := by rw [hk]; intro h; cases h
        obtain ⟨_, m, hm, hmlt⟩ := S.wl_used x hne_inl
        rw [hm, Sum.inr.injEq] at hk; omega
      · simp only [wl', S.wl.fw_update_of_ne hxw]
        exact (S.wl_chain x).mono hsub12
    · intro x hx
      by_cases hxw : x = w
      · subst hxw
        refine ⟨?_, ⟨S.freshIdx + 2 * n, by simp [wl'], by omega⟩⟩
        by_cases hwlw : S.wl.fw x = Sum.inl x
        · have hmem_used : ∃ v ∈ run1.usedVars, v.base = Sum.inl x := by
            have h1 : GLPVar.writer (Sum.inl x) ∈ idGoalVars r1.goals :=
              List.mem_flatMap.mpr ⟨netAtom1, List.mem_map.mpr
                ⟨netGoal1, List.mem_of_getElem? hr1_get, rfl⟩, hwlw ▸ hw_in_net1⟩
            exact hvars1_used _ (List.mem_append_left _ h1)
          obtain ⟨v, hv, hvb⟩ := hmem_used
          exact ⟨v, List.mem_append_left _ hv, hvb⟩
        · obtain ⟨⟨v, hv, hvb⟩, _⟩ := S.wl_used x hwlw
          exact ⟨v, List.mem_append_left _ (hused1.symm ▸ hv), hvb⟩
      · simp only [wl', S.wl.fw_update_of_ne hxw] at hx ⊢
        obtain ⟨⟨v, hv, hvb⟩, m, hm, hmlt⟩ := S.wl_used x hx
        exact ⟨⟨v, List.mem_append_left _ (hused1.symm ▸ hv), hvb⟩, m, hm, by omega⟩

/-- Lockstep simulation theorem: every proper maGLP run over `P` and `M` is simulated by a proper
lifted `AsyncCGLPRun` of `L = liftedProgram M enum`. -/
theorem maglp_simulated_by_lifted_cglp [DecidableEq Ag] [DecidableEq V]
    [Infinite (AgentVar Ag V)]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    {n : ℕ} {P : Finset Ag} (enum : Fin n ≃ P)
    {init c : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (hinit : MaGLPInitSO init)
    (run : MaGLPRun M P init c) (hprop : run.IsProper) :
    Nonempty (SimState enum run) := by
  induction run with
  | nil => exact simState_init enum hinit
  | snoc prev step ih =>
    cases step with
    | reduce p s' d hc' =>
      obtain ⟨S⟩ := ih ((MaGLPRun.isProper_snoc_reduce_iff prev p s' d hc').mp hprop).1
      exact simState_step_reduce enum hinit prev S p s' d hc' hprop
    | comm p q sp' sq' d hself hc' =>
      obtain ⟨S⟩ := ih ((MaGLPRun.isProper_snoc_comm_iff prev p q sp' sq' d hself hc').mp hprop)
      exact simState_step_comm enum hinit prev S p q sp' sq' d hself hc'
    | coldcall p q sp' sq' d hc' =>
      obtain ⟨S⟩ := ih ((MaGLPRun.isProper_snoc_coldcall_iff prev p q sp' sq' d hc').mp hprop).1
      exact simState_step_coldcall enum hinit prev S p q sp' sq' d hc' hprop

/-- **Proposition 3.6 (`prop:maglp-so-preservation`, `main.tex:477-480`)**:
If the initial goals of all agents satisfy SO (`MaGLPInitSO`), then every goal in every agent's
resolvent throughout any proper maGLP run satisfies SO. -/
theorem maglp_so_preservation [DecidableEq Ag] [DecidableEq V]
    [Infinite (AgentVar Ag V)]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    {P : Finset Ag} {init c : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (hinit : MaGLPInitSO init)
    (run : MaGLPRun M P init c) (hprop : run.IsProper)
    (i : ℕ) (hi : i ≤ run.length) (p : P) :
    GoalSatisfiesSO
      (idGoalToGoal (materializeLocal p.1 (run.configAt i hi p)).res.goals) := by
  induction run with
  | nil => exact hinit.goal_so p
  | @snoc c₀ c₁ prev step ih =>
    by_cases hle : i ≤ prev.length
    · have hprop_prev : prev.IsProper := by
        cases step with
        | reduce q s' d hc' =>
          exact ((MaGLPRun.isProper_snoc_reduce_iff prev q s' d hc').mp hprop).1
        | comm p' q' sp' sq' d hself hc' =>
          exact (MaGLPRun.isProper_snoc_comm_iff prev p' q' sp' sq' d hself hc').mp hprop
        | coldcall p' q' sp' sq' d hc' =>
          exact ((MaGLPRun.isProper_snoc_coldcall_iff prev p' q' sp' sq' d hc').mp hprop).1
      rw [MaGLPRun.configAt_snoc_of_le prev step hle hi]
      exact ih hprop_prev hle
    · rw [MaGLPRun.configAt_snoc_of_gt prev step hle hi]
      have : Fintype P := Finset.fintypeCoeSort P
      let enum : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
      obtain ⟨S⟩ := maglp_simulated_by_lifted_cglp enum hinit (.snoc prev step) hprop
      have hso0 := liftedInitGoal_so hinit enum
      have hsoL := asyncCGLP_so_preservation hso0 S.runL S.propL S.runL.length (le_refl _)
      rw [AsyncCGLPRun.resolventAt_last, goalSatisfiesSO_iff] at hsoL
      let k := enum.symm p
      have hkp : enum k = p := enum.apply_symm_apply p
      let agBlock : Fin (Fintype.card P) →
          IdGoal (LiftedLang Ag AppFn AppRel (Fintype.card P))
            (LiftedVar Ag V) (LiftedId Ag Id) :=
        fun j => (materializeLocal (enum j).1 (c₁ (enum j))).res.goals.map (fun g =>
          ⟨Sum.inl ((enum j).1, g.id), liftAtomMap S.wl.apply g.atom⟩)
      have hsplit := perm_flatMap_finRange_split k agBlock
      have hnd_blk : (idGoalVars (agBlock k)).Nodup := by
        have hperm := goalVars_perm_of_perm
          ((S.goals_perm.trans (List.Perm.cons _ hsplit)).map IdAtom.atom)
        have hnd' := hperm.nodup_iff.mp hsoL
        simp only [List.map_cons, List.flatMap_cons, List.map_append, List.flatMap_append] at hnd'
        exact (List.nodup_append.mp (List.nodup_append.mp hnd').2.1).1
      have hmap : idGoalVars (agBlock k) =
          (idGoalVars (materializeLocal p.1 (c₁ p)).res.goals).map S.wl.apply := by
        simp only [agBlock, hkp, idGoalVars_eq_goalVars, idGoalToGoal_eq_map, goalVars_eq_flatMap,
          List.map_map, Function.comp_def, List.flatMap_map, List.map_flatMap]
        exact congrArg (fun g => (materializeLocal p.1 (c₁ p)).res.goals.flatMap g)
          (funext fun ga => liftAtomMap_vars S.wl.apply ga.atom)
      rw [hmap] at hnd_blk
      exact (goalSatisfiesSO_iff _).mpr (List.Nodup.of_map S.wl.apply hnd_blk)

/-- **Proposition 3.8 (`prop:maglp-deduction`, `main.tex:489-492`)**:
Every proper maGLP run over `P` and `M` is simulated by a proper lifted cGLP run of
`L = liftedProgram M enum` whose outcome (under any pair completion `θL` of the lifted final
substitution) is a logical consequence of `(liftedProgram M enum)/?` across all model universes,
and whose initial/final erased goals contain the lifted per-agent outcomes of every `p ∈ P`. -/
theorem maglp_computation_is_deduction.{m} [DecidableEq Ag] [DecidableEq V]
    [Infinite (AgentVar Ag V)]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    {n : ℕ} {P : Finset Ag} (enum : Fin n ≃ P)
    {init c : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (hinit : MaGLPInitSO init)
    (run : MaGLPRun M P init c) (hprop : run.IsProper) :
    ∃ (rL : Resolvent (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id))
      (runL : AsyncCGLPRun (liftedProgram M enum) (liftedInitGoal init enum) rL),
      runL.IsProper ∧
      ∀ (θL : GLPVar (LiftedVar Ag V) →
          (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V))),
        rL.subst.HasPairCompletion θL →
        LogicalConsequenceUniv.{m} (liftedProgram M enum)
          (eraseReadersGoal (substGoal (idGoalToGoal (liftedInitGoal init enum)) θL))
          (eraseReadersGoal (substGoal (idGoalToGoal rL.goals) θL)) ∧
        ∀ p : P,
          (∀ a ∈ idGoalToGoal (materializeLocal p.1 (init p)).res.goals,
            ((liftAtomMap (n := n) (GLPVar.map Sum.inl) a).subst θL).eraseReaders ∈
              eraseReadersGoal (substGoal (idGoalToGoal (liftedInitGoal init enum)) θL)) ∧
          (∀ a ∈ idGoalToGoal (materializeLocal p.1 (c p)).res.goals,
            ((liftAtomMap (n := n) (GLPVar.map Sum.inl) a).subst θL).eraseReaders ∈
              eraseReadersGoal (substGoal (idGoalToGoal rL.goals) θL)) := by
  obtain ⟨S⟩ := maglp_simulated_by_lifted_cglp enum hinit run hprop
  have hso0 := liftedInitGoal_so hinit enum
  refine ⟨S.rL, S.runL, S.propL, fun θL hcomp => ?_⟩
  refine ⟨asyncCGLP_computation_is_deduction hso0 S.runL S.propL hcomp, fun p => ⟨?_, ?_⟩⟩
  · intro a ha
    rw [idGoalToGoal_eq_map, List.mem_map] at ha
    rcases ha with ⟨ga, hga, rfl⟩
    have hmem : liftAtomMap (n := n) (GLPVar.map Sum.inl) ga.atom ∈
        idGoalToGoal (liftedInitGoal init enum) := by
      rw [liftedInitGoal_eq_cons, idGoalToGoal_cons]
      refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨Sum.inl (p.1, ga.id),
        liftAtomMap (n := n) (GLPVar.map Sum.inl) ga.atom⟩, ?_, rfl⟩)
      exact List.mem_flatMap.mpr ⟨enum.symm p, List.mem_finRange _, by
        rw [enum.apply_symm_apply p]; exact List.mem_map.mpr ⟨ga, hga, rfl⟩⟩
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hmem, rfl⟩, rfl⟩
  · intro a ha
    rw [idGoalToGoal_eq_map, List.mem_map] at ha
    rcases ha with ⟨ga, hga, rfl⟩
    have hmem : liftAtomMap (n := n) S.wl.apply ga.atom ∈ idGoalToGoal S.rL.goals := by
      have hm_id :
          ⟨Sum.inl (p.1, ga.id), liftAtomMap (n := n) S.wl.apply ga.atom⟩ ∈ S.rL.goals :=
        S.goals_perm.symm.subset (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨enum.symm p, List.mem_finRange _, by
            rw [enum.apply_symm_apply p]; exact List.mem_map.mpr ⟨ga, hga, rfl⟩⟩))
      exact List.mem_map.mpr ⟨_, hm_id, rfl⟩
    have hwl_erase_eq :
        ((liftAtomMap (n := n) (GLPVar.map Sum.inl) ga.atom).subst θL).eraseReaders =
        ((liftAtomMap (n := n) S.wl.apply ga.atom).subst θL).eraseReaders := by
      have hterm : ∀ t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)),
          eraseReadersTerm ((liftTermMap (n := n) (GLPVar.map Sum.inl) t).subst θL) =
          eraseReadersTerm ((liftTermMap (n := n) S.wl.apply t).subst θL) := by
        intro t
        induction t with
        | var v =>
          cases v with
          | reader _ => rfl
          | writer x =>
            simp only [liftTermMap_var, GLPVar.map_writer, WriterLift.apply_writer, Term.subst]
            have hres_eq := ResolvesTo.subst_of_pairEqs
              (HasPairCompletion.satisfiesPairEqs hcomp) (S.wl_chain x).toResolvesTo
            simp only [Term.subst] at hres_eq
            rw [← hcomp.eraseReaders_eq (Sum.inl x), ← hcomp.eraseReaders_eq (S.wl.fw x), hres_eq]
        | func g ts ih =>
          change Term.func (L := LiftedLang Ag AppFn AppRel n) g (fun i =>
              eraseReadersTerm ((liftTermMap (GLPVar.map Sum.inl) (ts i)).subst θL)) =
            Term.func (L := LiftedLang Ag AppFn AppRel n) g (fun i =>
              eraseReadersTerm ((liftTermMap S.wl.apply (ts i)).subst θL))
          congr 1; funext idx; exact ih idx
      cases ga.atom with
      | mk ar rel args =>
        change Atom.mk ar (LiftedRel.base rel) (fun i =>
            eraseReadersTerm ((liftTermMap (GLPVar.map Sum.inl) (args i)).subst θL)) =
          Atom.mk ar (LiftedRel.base rel) (fun i =>
            eraseReadersTerm ((liftTermMap S.wl.apply (args i)).subst θL))
        congr 1; funext idx; exact hterm (args idx)
    rw [hwl_erase_eq]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hmem, rfl⟩, rfl⟩

end MaGLPDeduction

end Papers.arxiv_2607_21189
