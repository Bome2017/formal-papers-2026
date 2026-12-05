module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kiyoshi Hashimoto, Alexanna Little
   Berg, Priyaa Varshinee Srinivasan, "Categorical Message Passing Language (CaMPL) for
   programmers", arXiv:2605.09491, https://arxiv.org/abs/2605.09491. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09491.SubjectReductionAux

/-!
# Subject Reduction for Channel Identification (`|=|`) and Process Composition (`plug`)

This module proves `WellTypedNet` preservation — including communication-graph acyclicity
(`SimpleGraph.IsAcyclic`) via `isAcyclic_suppressDegTwo` and `isAcyclic_plugEdge` — for:
- `subject_reduction_identFuse` (`Step.identFuse`, Table 1 L644);
- `subject_reduction_plugSpawn` (`Step.plugSpawn`, §2, Table 1 L658).

All declarations live inside `namespace Papers.arxiv_2605_09491` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_09491

/-- Subject reduction for `Step.identFuse` (channel identification `|=|`, suppressing a degree-2
forwarding process while preserving acyclicity via `isAcyclic_suppressDegTwo`). -/
theorem subject_reduction_identFuse {prog : Program} {net : Network}
    (hw : WellTypedNet prog net)
    {u xNode yNode : ProcNode} {restProcs : List ProcNode}
    {e₁ e₂ : ChanEdge} {restChans : List ChanEdge}
    {chIn chOut : String} {t : ChanType}
    (hpermP : net.procs.Perm (u :: xNode :: yNode :: restProcs))
    (hpermC : net.chans.Perm (e₁ :: e₂ :: restChans))
    (hinU : u.inBind = [(chIn, e₁.cid)])
    (houtU : u.outBind = [(chOut, e₂.cid)])
    (ht1 : e₁.ty = t) (ht2 : e₂.ty = t)
    (he1out : e₁.outPid = xNode.pid) (he1in : e₁.inPid = u.pid)
    (he2out : e₂.outPid = u.pid) (he2in : e₂.inPid = yNode.pid) :
    WellTypedNet prog
      { procs :=
          { xNode with outBind := rebindCid xNode.outBind e₁.cid net.nextCid } ::
          { yNode with inBind := rebindCid yNode.inBind e₂.cid net.nextCid } :: restProcs
        chans := ⟨net.nextCid, t, xNode.pid, yNode.pid⟩ :: restChans
        nextPid := net.nextPid
        nextCid := net.nextCid + 1 } := by
  have hu : u ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_self ..)
  have hx : xNode ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hy : yNode ∈ net.procs := hpermP.mem_iff.2
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have he₁ : e₁ ∈ net.chans := hpermC.mem_iff.2 (List.mem_cons_self ..)
  have he₂ : e₂ ∈ net.chans := hpermC.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hpidsN : (u.pid :: xNode.pid :: yNode.pid :: restProcs.map ProcNode.pid).Nodup := by
    simpa [List.map_cons] using (hpermP.map ProcNode.pid).nodup_iff.1 hw.pidsNodup
  have hcidsN : (e₁.cid :: e₂.cid :: restChans.map ChanEdge.cid).Nodup := by
    simpa [List.map_cons] using (hpermC.map ChanEdge.cid).nodup_iff.1 hw.cidsNodup
  have hxy : xNode.pid ≠ yNode.pid := fun heq ↦
    (List.nodup_cons.1 (List.nodup_cons.1 hpidsN).2).1 (heq ▸ List.mem_cons_self ..)
  have hux_ne : u.pid ≠ xNode.pid := fun heq ↦
    (List.nodup_cons.1 hpidsN).1 (heq ▸ List.mem_cons_self ..)
  have huy_ne : u.pid ≠ yNode.pid := fun heq ↦
    (List.nodup_cons.1 hpidsN).1 (List.mem_cons_of_mem _ (heq ▸ List.mem_cons_self ..))
  have hux : net.commGraph.Adj u.pid xNode.pid := by
    rw [Network.commGraph_adj_iff]
    exact ⟨hux_ne, e₁, he₁, Or.inr ⟨he1out, he1in⟩⟩
  have huy : net.commGraph.Adj u.pid yNode.pid := by
    rw [Network.commGraph_adj_iff]
    exact ⟨huy_ne, e₂, he₂, Or.inl ⟨he2out, he2in⟩⟩
  have hrest_no_u : ∀ e' ∈ restChans, e'.outPid ≠ u.pid ∧ e'.inPid ≠ u.pid := by
    intro e' he'
    have hne1 : e'.cid ≠ e₁.cid := fun h ↦
      (List.nodup_cons.1 hcidsN).1 (List.mem_cons_of_mem _ (List.mem_map.2 ⟨e', he', h⟩))
    have hne2 : e'.cid ≠ e₂.cid := fun h ↦
      (List.nodup_cons.1 (List.nodup_cons.1 hcidsN).2).1 (List.mem_map.2 ⟨e', he', h⟩)
    constructor
    · intro h
      obtain ⟨p, hp, hpid, name, hbind⟩ :=
        hw.outEndpoint e' (hpermC.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he')))
      have hpu : p = u := proc_eq_of_pid_eq_nodup hw.pidsNodup hp hu (hpid.trans h)
      subst hpu
      rw [houtU] at hbind
      simp only [List.mem_singleton, Prod.mk.injEq] at hbind
      exact hne2 hbind.2
    · intro h
      obtain ⟨p, hp, hpid, name, hbind⟩ :=
        hw.inEndpoint e' (hpermC.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he')))
      have hpu : p = u := proc_eq_of_pid_eq_nodup hw.pidsNodup hp hu (hpid.trans h)
      subst hpu
      rw [hinU] at hbind
      simp only [List.mem_singleton, Prod.mk.injEq] at hbind
      exact hne1 hbind.2
  let eNew : ChanEdge := ⟨net.nextCid, t, xNode.pid, yNode.pid⟩
  have hHle : chansGraph restChans ≤ net.commGraph := by
    intro a b ⟨hne, e', he', hd⟩
    exact (Network.commGraph_adj_iff ..).2
      ⟨hne, e', hpermC.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he')), hd⟩
  have hH_no_u : ∀ a b, (chansGraph restChans).Adj a b → a ≠ u.pid ∧ b ≠ u.pid := by
    intro a b ⟨_, e', he', hd⟩
    rcases hrest_no_u e' he' with ⟨ho, hi⟩
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ ho, h2 ▸ hi⟩
    · exact ⟨h2 ▸ hi, h1 ▸ ho⟩
  have hacyc_sup : (chansGraph restChans ⊔ SimpleGraph.edge xNode.pid yNode.pid).IsAcyclic :=
    isAcyclic_suppressDegTwo hw.acyclic hux huy hxy hHle hH_no_u
  let net' : Network :=
    { procs :=
        { xNode with outBind := rebindCid xNode.outBind e₁.cid net.nextCid } ::
        { yNode with inBind := rebindCid yNode.inBind e₂.cid net.nextCid } :: restProcs
      chans := eNew :: restChans
      nextPid := net.nextPid
      nextCid := net.nextCid + 1 }
  have hgraph_eq : net'.commGraph =
      chansGraph restChans ⊔ SimpleGraph.edge xNode.pid yNode.pid := by
    ext a b
    simp only [Network.commGraph_adj_iff, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      chansGraph_adj_iff, net']
    constructor
    · rintro ⟨hne, x, hx', hd⟩
      rcases List.mem_cons.1 hx' with rfl | hr
      · refine Or.inr ⟨?_, hne⟩
        rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
      · exact Or.inl ⟨hne, x, hr, hd⟩
    · rintro (⟨hne, x, hr, hd⟩ | ⟨hd, hne⟩)
      · exact ⟨hne, x, List.mem_cons_of_mem _ hr, hd⟩
      · refine ⟨hne, eNew, List.mem_cons_self .., ?_⟩
        rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
  have hno_par_new : ∀ e' ∈ restChans,
      ¬ ((e'.outPid = xNode.pid ∧ e'.inPid = yNode.pid) ∨
         (e'.outPid = yNode.pid ∧ e'.inPid = xNode.pid)) := by
    intro e' he' hd
    have hadj : (chansGraph restChans).Adj xNode.pid yNode.pid :=
      ⟨hxy, e', he', hd⟩
    have hclosed : (SimpleGraph.Walk.cons hux (SimpleGraph.Walk.cons (hHle hadj)
        (SimpleGraph.Walk.cons huy.symm .nil))).IsTrail := by
      refine ⟨?_⟩
      simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro heq
        rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hux_ne h1
        · exact huy_ne h1
      · intro heq
        rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact huy_ne h1
        · exact hxy h2
      · refine ⟨?_, not_false⟩
        intro heq
        rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxy h1
        · exact hux_ne h1.symm
    have hnil := closed_trail_nil_of_isAcyclic hw.acyclic hclosed
    cases hnil
  have hfreshRest : ∀ e' ∈ restChans, e'.cid ≠ net.nextCid := fun e' he' ↦
    Nat.ne_of_lt (hw.cidsLt e' (hpermC.mem_iff.2
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'))))
  have hfreshBind : ∀ p ∈ net.procs, net.nextCid ∉ p.inBind.map Prod.snd ∧
      net.nextCid ∉ p.outBind.map Prod.snd := by
    intro p hp
    constructor
    · intro hm; rcases List.mem_map.1 hm with ⟨⟨n, cid⟩, hb, hcidEq⟩
      dsimp only at hcidEq; subst hcidEq
      obtain ⟨x', hx', hcid', _⟩ := hw.inBindSound p hp n net.nextCid hb
      exact Nat.ne_of_lt (hw.cidsLt x' hx') hcid'
    · intro hm; rcases List.mem_map.1 hm with ⟨⟨n, cid⟩, hb, hcidEq⟩
      dsimp only at hcidEq; subst hcidEq
      obtain ⟨x', hx', hcid', _⟩ := hw.outBindSound p hp n net.nextCid hb
      exact Nat.ne_of_lt (hw.cidsLt x' hx') hcid'
  have hresRebindX : resolveCtx (eNew :: restChans) (rebindCid xNode.outBind e₁.cid net.nextCid) =
      resolveCtx net.chans xNode.outBind := by
    have h : ∀ l : List (String × ℕ),
        (∀ p ∈ l, p.2 = e₁.cid ∨ (p.2 ≠ e₁.cid ∧ p.2 ≠ e₂.cid ∧ p.2 ≠ net.nextCid)) →
        resolveCtx (eNew :: restChans) (rebindCid l e₁.cid net.nextCid) =
          resolveCtx net.chans l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨n, cid⟩
        simp only [rebindCid_cons, resolveCtx_cons, List.cons.injEq]
        refine ⟨?_, ih (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp))⟩
        rcases hl (n, cid) (List.mem_cons_self ..) with rfl | ⟨hne1, hne2, hneN⟩
        · simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
          rw [lookupChanTy_cons_eq eNew restChans, lookupChanTy_eq_of_mem_nodup hw.cidsNodup he₁,
            ht1]
        · simp only [beq_false_of_ne hne1, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
          rw [lookupChanTy_cons_ne (e := eNew) _ (Ne.symm hneN),
            lookupChanTy_perm hpermC hw.cidsNodup,
            lookupChanTy_cons_ne _ (Ne.symm hne1), lookupChanTy_cons_ne _ (Ne.symm hne2)]
    apply h
    rintro ⟨n, cid⟩ hm
    obtain ⟨e', he', hcid', hout'⟩ := hw.outBindSound xNode hx n cid hm
    by_cases h1 : cid = e₁.cid
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_, Nat.ne_of_lt (hcid' ▸ hw.cidsLt e' he')⟩
      intro h2
      have heq := edge_eq_of_cid_eq_nodup hw.cidsNodup he' he₂ (hcid'.trans h2)
      subst e'
      exact hux_ne (he2out.symm.trans hout')
  have hresRebindY : resolveCtx (eNew :: restChans) (rebindCid yNode.inBind e₂.cid net.nextCid) =
      resolveCtx net.chans yNode.inBind := by
    have h : ∀ l : List (String × ℕ),
        (∀ p ∈ l, p.2 = e₂.cid ∨ (p.2 ≠ e₁.cid ∧ p.2 ≠ e₂.cid ∧ p.2 ≠ net.nextCid)) →
        resolveCtx (eNew :: restChans) (rebindCid l e₂.cid net.nextCid) =
          resolveCtx net.chans l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨n, cid⟩
        simp only [rebindCid_cons, resolveCtx_cons, List.cons.injEq]
        refine ⟨?_, ih (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp))⟩
        rcases hl (n, cid) (List.mem_cons_self ..) with rfl | ⟨hne1, hne2, hneN⟩
        · simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
          rw [lookupChanTy_cons_eq eNew restChans, lookupChanTy_eq_of_mem_nodup hw.cidsNodup he₂,
            ht2]
        · simp only [beq_false_of_ne hne2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
          rw [lookupChanTy_cons_ne (e := eNew) _ (Ne.symm hneN),
            lookupChanTy_perm hpermC hw.cidsNodup,
            lookupChanTy_cons_ne _ (Ne.symm hne1), lookupChanTy_cons_ne _ (Ne.symm hne2)]
    apply h
    rintro ⟨n, cid⟩ hm
    obtain ⟨e', he', hcid', hin'⟩ := hw.inBindSound yNode hy n cid hm
    by_cases h2 : cid = e₂.cid
    · exact Or.inl h2
    · refine Or.inr ⟨?_, h2, Nat.ne_of_lt (hcid' ▸ hw.cidsLt e' he')⟩
      intro h1
      have heq := edge_eq_of_cid_eq_nodup hw.cidsNodup he' he₁ (hcid'.trans h1)
      subst e'
      exact huy_ne (he1in.symm.trans hin')
  have hresPlain : ∀ b : List (String × ℕ),
      (∀ p ∈ b, p.2 ≠ e₁.cid ∧ p.2 ≠ e₂.cid ∧ p.2 ≠ net.nextCid) →
      resolveCtx (eNew :: restChans) b = resolveCtx net.chans b := by
    intro b hb
    apply resolveCtx_congr
    intro p hp
    rcases hb p hp with ⟨h1, h2, h3⟩
    rw [lookupChanTy_cons_ne (e := eNew) _ (Ne.symm h3), lookupChanTy_perm hpermC hw.cidsNodup,
      lookupChanTy_cons_ne _ (Ne.symm h1), lookupChanTy_cons_ne _ (Ne.symm h2)]
  refine
    { progTyped := hw.progTyped
      pidsNodup := (List.nodup_cons.1 hpidsN).2
      cidsNodup := List.nodup_cons.2 ⟨fun hm ↦ by
          rcases List.mem_map.1 hm with ⟨e', he', heq⟩
          exact hfreshRest e' he' heq,
        (List.nodup_cons.1 (List.nodup_cons.1 hcidsN).2).2⟩
      pidsLt := ?_
      cidsLt := ?_
      noSelfLoop := ?_
      noParallel := ?_
      acyclic := hgraph_eq ▸ hacyc_sup
      outEndpoint := ?_
      inEndpoint := ?_
      inNamesNodup := ?_
      inCidsNodup := ?_
      outNamesNodup := ?_
      outCidsNodup := ?_
      inOutNamesDisjoint := ?_
      inBindSound := ?_
      outBindSound := ?_
      nodeTyped := ?_ }
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · exact hw.pidsLt xNode hx
    · exact hw.pidsLt yNode hy
    · exact hw.pidsLt p (hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
  · intro e' he'; rcases List.mem_cons.1 he' with rfl | hr
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hw.cidsLt e' (hpermC.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
  · intro e' he'; rcases List.mem_cons.1 he' with rfl | hr
    · exact hxy
    · exact hw.noSelfLoop e' (hpermC.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro a ha b hb hdir
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact False.elim (hno_par_new b hb' (by
        rcases hdir with ⟨c, d⟩ | ⟨c, d⟩
        · exact Or.inl ⟨c.symm, d.symm⟩
        · exact Or.inr ⟨d.symm, c.symm⟩))
    · exact False.elim (hno_par_new a ha' hdir)
    · exact hw.noParallel a (hpermC.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha')))
        b (hpermC.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb'))) hdir
  · intro e' he'; rcases List.mem_cons.1 he' with rfl | hr
    · obtain ⟨p, hp, hpid, name, hbind⟩ := hw.outEndpoint e₁ he₁
      have hpx : p = xNode := proc_eq_of_pid_eq_nodup hw.pidsNodup hp hx (hpid.trans he1out)
      subst p
      exact ⟨_, List.mem_cons_self .., rfl, name,
        mem_rebindCid_iff.2 ⟨e₁.cid, hbind, by simp⟩⟩
    · obtain ⟨p, hp, hpid, name, hbind⟩ := hw.outEndpoint e'
        (hpermC.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
      rcases List.mem_cons.1 (hpermP.mem_iff.1 hp) with hpu' | hp'
      · exact False.elim ((hrest_no_u e' hr).1 (hpid.symm.trans (congrArg ProcNode.pid hpu')))
      · rcases List.mem_cons.1 hp' with hpx' | hp''
        · subst hpx'
          have hne1 : e'.cid ≠ e₁.cid := fun h ↦
            (List.nodup_cons.1 hcidsN).1 (List.mem_cons_of_mem _ (List.mem_map.2 ⟨e', hr, h⟩))
          exact ⟨_, List.mem_cons_self .., hpid, name,
            mem_rebindCid_iff.2 ⟨e'.cid, hbind, by simp [beq_false_of_ne hne1]⟩⟩
        · rcases List.mem_cons.1 hp'' with hpy' | hrp
          · subst hpy'
            exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hpid, name, hbind⟩
          · exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrp), hpid, name, hbind⟩
  · intro e' he'; rcases List.mem_cons.1 he' with rfl | hr
    · obtain ⟨p, hp, hpid, name, hbind⟩ := hw.inEndpoint e₂ he₂
      have hpy : p = yNode := proc_eq_of_pid_eq_nodup hw.pidsNodup hp hy (hpid.trans he2in)
      subst p
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, name,
        mem_rebindCid_iff.2 ⟨e₂.cid, hbind, by simp⟩⟩
    · obtain ⟨p, hp, hpid, name, hbind⟩ := hw.inEndpoint e'
        (hpermC.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
      rcases List.mem_cons.1 (hpermP.mem_iff.1 hp) with hpu' | hp'
      · exact False.elim ((hrest_no_u e' hr).2 (hpid.symm.trans (congrArg ProcNode.pid hpu')))
      · rcases List.mem_cons.1 hp' with hpx' | hp''
        · subst hpx'
          exact ⟨_, List.mem_cons_self .., hpid, name, hbind⟩
        · rcases List.mem_cons.1 hp'' with hpy' | hrp
          · subst hpy'
            have hne2 : e'.cid ≠ e₂.cid := fun h ↦
              (List.nodup_cons.1 (List.nodup_cons.1 hcidsN).2).1 (List.mem_map.2 ⟨e', hr, h⟩)
            exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hpid, name,
              mem_rebindCid_iff.2 ⟨e'.cid, hbind, by simp [beq_false_of_ne hne2]⟩⟩
          · exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrp), hpid, name, hbind⟩
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · exact hw.inNamesNodup xNode hx
    · simpa [rebindCid_map_fst] using hw.inNamesNodup yNode hy
    · exact hw.inNamesNodup p (hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · exact hw.inCidsNodup xNode hx
    · exact rebindCid_nodup_snd (hw.inCidsNodup yNode hy) (hfreshBind yNode hy).1
    · exact hw.inCidsNodup p (hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · simpa [rebindCid_map_fst] using hw.outNamesNodup xNode hx
    · exact hw.outNamesNodup yNode hy
    · exact hw.outNamesNodup p (hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · exact rebindCid_nodup_snd (hw.outCidsNodup xNode hx) (hfreshBind xNode hx).2
    · exact hw.outCidsNodup yNode hy
    · exact hw.outCidsNodup p (hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · simpa [rebindCid_map_fst] using hw.inOutNamesDisjoint xNode hx
    · simpa [rebindCid_map_fst] using hw.inOutNamesDisjoint yNode hy
    · exact hw.inOutNamesDisjoint p (hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
  · intro p hp name cid hbind; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · obtain ⟨e', he', hcid', hin'⟩ := hw.inBindSound xNode hx name cid hbind
      rcases List.mem_cons.1 (hpermC.mem_iff.1 he') with h1 | he''
      · exact False.elim (hux_ne (he1in.symm.trans (h1 ▸ hin')))
      · rcases List.mem_cons.1 he'' with h2 | hre
        · exact False.elim (hxy ((h2 ▸ hin').symm.trans he2in))
        · exact ⟨e', List.mem_cons_of_mem _ hre, hcid', hin'⟩
    · rcases mem_rebindCid_iff.1 hbind with ⟨cid₀, hm₀, rfl⟩
      obtain ⟨e', he', hcid', hin'⟩ := hw.inBindSound yNode hy name cid₀ hm₀
      by_cases h2 : cid₀ = e₂.cid
      · simp only [beq_iff_eq.2 h2, ↓reduceIte]
        exact ⟨eNew, List.mem_cons_self .., rfl, rfl⟩
      · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.1 (hpermC.mem_iff.1 he') with h1 | he''
        · exact False.elim (huy_ne (he1in.symm.trans (h1 ▸ hin')))
        · rcases List.mem_cons.1 he'' with h2' | hre
          · exact False.elim (h2 (hcid'.symm.trans (congrArg ChanEdge.cid h2')))
          · exact ⟨e', List.mem_cons_of_mem _ hre, hcid', hin'⟩
    · have hp_orig := hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
      obtain ⟨e', he', hcid', hin'⟩ := hw.inBindSound p hp_orig name cid hbind
      rcases List.mem_cons.1 (hpermC.mem_iff.1 he') with h1 | he''
      · exact False.elim ((List.nodup_cons.1 hpidsN).1
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map.2 ⟨p, hr, (h1 ▸ hin').symm.trans he1in⟩))))
      · rcases List.mem_cons.1 he'' with h2 | hre
        · exact False.elim ((List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1 hpidsN).2).2).1
            (List.mem_map.2 ⟨p, hr, (h2 ▸ hin').symm.trans he2in⟩))
        · exact ⟨e', List.mem_cons_of_mem _ hre, hcid', hin'⟩
  · intro p hp name cid hbind; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · rcases mem_rebindCid_iff.1 hbind with ⟨cid₀, hm₀, rfl⟩
      obtain ⟨e', he', hcid', hout'⟩ := hw.outBindSound xNode hx name cid₀ hm₀
      by_cases h1 : cid₀ = e₁.cid
      · simp only [beq_iff_eq.2 h1, ↓reduceIte]
        exact ⟨eNew, List.mem_cons_self .., rfl, rfl⟩
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.1 (hpermC.mem_iff.1 he') with h1' | he''
        · exact False.elim (h1 (hcid'.symm.trans (congrArg ChanEdge.cid h1')))
        · rcases List.mem_cons.1 he'' with h2 | hre
          · exact False.elim (hux_ne (he2out.symm.trans (h2 ▸ hout')))
          · exact ⟨e', List.mem_cons_of_mem _ hre, hcid', hout'⟩
    · obtain ⟨e', he', hcid', hout'⟩ := hw.outBindSound yNode hy name cid hbind
      rcases List.mem_cons.1 (hpermC.mem_iff.1 he') with h1 | he''
      · exact False.elim (hxy (he1out.symm.trans (h1 ▸ hout')))
      · rcases List.mem_cons.1 he'' with h2 | hre
        · exact False.elim (huy_ne (he2out.symm.trans (h2 ▸ hout')))
        · exact ⟨e', List.mem_cons_of_mem _ hre, hcid', hout'⟩
    · have hp_orig := hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
      obtain ⟨e', he', hcid', hout'⟩ := hw.outBindSound p hp_orig name cid hbind
      rcases List.mem_cons.1 (hpermC.mem_iff.1 he') with h1 | he''
      · exact False.elim ((List.nodup_cons.1 (List.nodup_cons.1 hpidsN).2).1
          (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hr, (h1 ▸ hout').symm.trans he1out⟩)))
      · rcases List.mem_cons.1 he'' with h2 | hre
        · exact False.elim ((List.nodup_cons.1 hpidsN).1
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_map.2 ⟨p, hr, (h2 ▸ hout').symm.trans he2out⟩))))
        · exact ⟨e', List.mem_cons_of_mem _ hre, hcid', hout'⟩
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · obtain ⟨Γ, henv, hty⟩ := hw.nodeTyped xNode hx
      have hXIn : resolveCtx (eNew :: restChans) xNode.inBind =
          resolveCtx net.chans xNode.inBind := by
        apply hresPlain
        rintro ⟨n, cid⟩ hm
        obtain ⟨e', he', hcid', hin'⟩ := hw.inBindSound xNode hx n cid hm
        refine ⟨?_, ?_, Nat.ne_of_lt (hcid' ▸ hw.cidsLt e' he')⟩
        · intro h1; have heq := edge_eq_of_cid_eq_nodup hw.cidsNodup he' he₁ (hcid'.trans h1)
          subst e'; exact hux_ne (he1in.symm.trans hin')
        · intro h2; have heq := edge_eq_of_cid_eq_nodup hw.cidsNodup he' he₂ (hcid'.trans h2)
          subst e'; exact hxy (hin'.symm.trans he2in)
      exact ⟨Γ, henv, by rw [hXIn, hresRebindX]; exact hty⟩
    · obtain ⟨Γ, henv, hty⟩ := hw.nodeTyped yNode hy
      have hYOut : resolveCtx (eNew :: restChans) yNode.outBind =
          resolveCtx net.chans yNode.outBind := by
        apply hresPlain
        rintro ⟨n, cid⟩ hm
        obtain ⟨e', he', hcid', hout'⟩ := hw.outBindSound yNode hy n cid hm
        refine ⟨?_, ?_, Nat.ne_of_lt (hcid' ▸ hw.cidsLt e' he')⟩
        · intro h1; have heq := edge_eq_of_cid_eq_nodup hw.cidsNodup he' he₁ (hcid'.trans h1)
          subst e'; exact hxy (he1out.symm.trans hout')
        · intro h2; have heq := edge_eq_of_cid_eq_nodup hw.cidsNodup he' he₂ (hcid'.trans h2)
          subst e'; exact huy_ne (he2out.symm.trans hout')
      exact ⟨Γ, henv, by rw [hresRebindY, hYOut]; exact hty⟩
    · have hp_orig := hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
      obtain ⟨Γ, henv, hty⟩ := hw.nodeTyped p hp_orig
      have hPIn : resolveCtx (eNew :: restChans) p.inBind = resolveCtx net.chans p.inBind := by
        apply hresPlain
        rintro ⟨n, cid⟩ hm
        obtain ⟨e', he', hcid', hin'⟩ := hw.inBindSound p hp_orig n cid hm
        refine ⟨?_, ?_, Nat.ne_of_lt (hcid' ▸ hw.cidsLt e' he')⟩
        · intro h1; have heq := edge_eq_of_cid_eq_nodup hw.cidsNodup he' he₁ (hcid'.trans h1)
          subst e'; exact (List.nodup_cons.1 hpidsN).1 (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hr, hin'.symm.trans he1in⟩)))
        · intro h2; have heq := edge_eq_of_cid_eq_nodup hw.cidsNodup he' he₂ (hcid'.trans h2)
          subst e'; exact (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1 hpidsN).2).2).1
            (List.mem_map.2 ⟨p, hr, hin'.symm.trans he2in⟩)
      have hPOut : resolveCtx (eNew :: restChans) p.outBind = resolveCtx net.chans p.outBind := by
        apply hresPlain
        rintro ⟨n, cid⟩ hm
        obtain ⟨e', he', hcid', hout'⟩ := hw.outBindSound p hp_orig n cid hm
        refine ⟨?_, ?_, Nat.ne_of_lt (hcid' ▸ hw.cidsLt e' he')⟩
        · intro h1; have heq := edge_eq_of_cid_eq_nodup hw.cidsNodup he' he₁ (hcid'.trans h1)
          subst e'; exact (List.nodup_cons.1 (List.nodup_cons.1 hpidsN).2).1
            (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hr, hout'.symm.trans he1out⟩))
        · intro h2; have heq := edge_eq_of_cid_eq_nodup hw.cidsNodup he' he₂ (hcid'.trans h2)
          subst e'; exact (List.nodup_cons.1 hpidsN).1 (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hr, hout'.symm.trans he2out⟩)))
      exact ⟨Γ, henv, by rw [hPIn, hPOut]; exact hty⟩

/-- Subject reduction for `Step.plugSpawn` (`plug`, splitting a vertex disjointly and adding one
bridge channel while preserving acyclicity via `isAcyclic_plugEdge`). -/
theorem subject_reduction_plugSpawn {prog : Program} {net : Network}
    (hw : WellTypedNet prog net)
    {u : ProcNode} {restProcs : List ProcNode}
    {inB₁ inB₂ outB₁ outB₂ : List (String × ℕ)} {ch : String} {ty : ChanType}
    {in₁ out₁ in₂ out₂ : List String} {p₁ p₂ : Proc}
    (hpermP : net.procs.Perm (u :: restProcs))
    (hpin : u.inBind.Perm (inB₁ ++ inB₂))
    (hpout : u.outBind.Perm (outB₁ ++ outB₂))
    (hfi₁ : inB₁.map Prod.fst = in₁) (hfi₂ : inB₂.map Prod.fst = in₂)
    (hfo₁ : outB₁.map Prod.fst = out₁) (hfo₂ : outB₂.map Prod.fst = out₂)
    (hbu : u.body = .plug ch ty in₁ out₁ p₁ in₂ out₂ p₂) :
    WellTypedNet prog
      { procs :=
          { pid := u.pid, env := u.env, inBind := inB₁,
            outBind := (ch, net.nextCid) :: outB₁, body := p₁ } ::
          { pid := net.nextPid, env := u.env, inBind := (ch, net.nextCid) :: inB₂,
            outBind := outB₂, body := p₂ } :: restProcs
        chans :=
          ⟨net.nextCid, ty, u.pid, net.nextPid⟩ ::
          redirectEdges net.chans u.pid net.nextPid
            (inB₂.map Prod.snd) (outB₂.map Prod.snd)
        nextPid := net.nextPid + 1
        nextCid := net.nextCid + 1 } := by
  have hu : u ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_self ..)
  have hu_lt : u.pid < net.nextPid := hw.pidsLt u hu
  have hu_ne : u.pid ≠ net.nextPid := Nat.ne_of_lt hu_lt
  have hpidsN : (u.pid :: restProcs.map ProcNode.pid).Nodup := by
    simpa [List.map_cons] using (hpermP.map ProcNode.pid).nodup_iff.1 hw.pidsNodup
  obtain ⟨Γ, henv, hty⟩ := hw.nodeTyped u hu
  rw [hbu] at hty
  cases hty with
  | plug hpinΔ hpoutΔ hi₁ hi₂ ho₁ ho₂ hch1 hch2 hch3 hch4 hp₁ hp₂ =>
    rename_i Δin₁ Δin₂ Δout₁ Δout₂
    let eNew : ChanEdge := ⟨net.nextCid, ty, u.pid, net.nextPid⟩
    let rChans := redirectEdges net.chans u.pid net.nextPid
      (inB₂.map Prod.snd) (outB₂.map Prod.snd)
    have hresIn1 : resolveCtx net.chans inB₁ = Δin₁ := by
      apply list_eq_of_fst_eq_and_mem_nodup
        (all := resolveCtx net.chans u.inBind)
        (by simpa [resolveCtx_map_fst_eq] using hw.inNamesNodup u hu)
        (by rw [resolveCtx_map_fst_eq, hfi₁, hi₁])
      · intro x hx
        exact (resolveCtx_perm_binds hpin).mem_iff.2
          (by rw [resolveCtx_append]; exact List.mem_append_left _ hx)
      · intro x hx
        exact hpinΔ.mem_iff.2 (List.mem_append_left _ hx)
    have hresIn2 : resolveCtx net.chans inB₂ = Δin₂ := by
      apply list_eq_of_fst_eq_and_mem_nodup
        (all := resolveCtx net.chans u.inBind)
        (by simpa [resolveCtx_map_fst_eq] using hw.inNamesNodup u hu)
        (by rw [resolveCtx_map_fst_eq, hfi₂, hi₂])
      · intro x hx
        exact (resolveCtx_perm_binds hpin).mem_iff.2
          (by rw [resolveCtx_append]; exact List.mem_append_right _ hx)
      · intro x hx
        exact hpinΔ.mem_iff.2 (List.mem_append_right _ hx)
    have hresOut1 : resolveCtx net.chans outB₁ = Δout₁ := by
      apply list_eq_of_fst_eq_and_mem_nodup
        (all := resolveCtx net.chans u.outBind)
        (by simpa [resolveCtx_map_fst_eq] using hw.outNamesNodup u hu)
        (by rw [resolveCtx_map_fst_eq, hfo₁, ho₁])
      · intro x hx
        exact (resolveCtx_perm_binds hpout).mem_iff.2
          (by rw [resolveCtx_append]; exact List.mem_append_left _ hx)
      · intro x hx
        exact hpoutΔ.mem_iff.2 (List.mem_append_left _ hx)
    have hresOut2 : resolveCtx net.chans outB₂ = Δout₂ := by
      apply list_eq_of_fst_eq_and_mem_nodup
        (all := resolveCtx net.chans u.outBind)
        (by simpa [resolveCtx_map_fst_eq] using hw.outNamesNodup u hu)
        (by rw [resolveCtx_map_fst_eq, hfo₂, ho₂])
      · intro x hx
        exact (resolveCtx_perm_binds hpout).mem_iff.2
          (by rw [resolveCtx_append]; exact List.mem_append_right _ hx)
      · intro x hx
        exact hpoutΔ.mem_iff.2 (List.mem_append_right _ hx)
    have hresNew : ∀ b : List (String × ℕ), net.nextCid ∉ b.map Prod.snd →
        resolveCtx (eNew :: rChans) b = resolveCtx net.chans b := by
      intro b hb
      apply resolveCtx_congr
      rintro ⟨n, cid⟩ hm
      dsimp only
      have hne : eNew.cid ≠ cid := by
        intro h
        change net.nextCid = cid at h
        rw [h] at hb
        exact hb (mem_snd_of_mem_pair hm)
      rw [lookupChanTy_cons_ne (e := eNew) _ hne, lookupChanTy_redirectEdges]
    have hfreshCid : ∀ p ∈ net.procs, net.nextCid ∉ p.inBind.map Prod.snd ∧
        net.nextCid ∉ p.outBind.map Prod.snd := by
      intro p hp
      constructor
      · intro hm; rcases List.mem_map.1 hm with ⟨⟨n, cid⟩, hb, hcidEq⟩
        dsimp only at hcidEq; subst hcidEq
        obtain ⟨e', he', hcid', _⟩ := hw.inBindSound p hp n net.nextCid hb
        exact Nat.ne_of_lt (hw.cidsLt e' he') hcid'
      · intro hm; rcases List.mem_map.1 hm with ⟨⟨n, cid⟩, hb, hcidEq⟩
        dsimp only at hcidEq; subst hcidEq
        obtain ⟨e', he', hcid', _⟩ := hw.outBindSound p hp n net.nextCid hb
        exact Nat.ne_of_lt (hw.cidsLt e' he') hcid'
    have hinNodupFst : (inB₁.map Prod.fst ++ inB₂.map Prod.fst).Nodup := by
      simpa [List.map_append] using (hpin.map Prod.fst).nodup_iff.1 (hw.inNamesNodup u hu)
    have hinNodupSnd : (inB₁.map Prod.snd ++ inB₂.map Prod.snd).Nodup := by
      simpa [List.map_append] using (hpin.map Prod.snd).nodup_iff.1 (hw.inCidsNodup u hu)
    have houtNodupFst : (outB₁.map Prod.fst ++ outB₂.map Prod.fst).Nodup := by
      simpa [List.map_append] using (hpout.map Prod.fst).nodup_iff.1 (hw.outNamesNodup u hu)
    have houtNodupSnd : (outB₁.map Prod.snd ++ outB₂.map Prod.snd).Nodup := by
      simpa [List.map_append] using (hpout.map Prod.snd).nodup_iff.1 (hw.outCidsNodup u hu)
    have hedLt : ∀ e' ∈ net.chans, e'.outPid ≠ net.nextPid ∧ e'.inPid ≠ net.nextPid :=
      fun e' he' ↦ ⟨Nat.ne_of_lt (edge_endpoints_lt hw he').1,
        Nat.ne_of_lt (edge_endpoints_lt hw he').2⟩
    have hchGraphEq : chansGraph net.chans = net.commGraph := chansGraph_eq_commGraph net
    have hsplit : IsVertexSplit net.commGraph (chansGraph rChans) u.pid net.nextPid :=
      hchGraphEq ▸ isVertexSplit_redirectEdges hu_ne hw.noSelfLoop hw.noParallel hedLt
    have hacyc_sup : (chansGraph rChans ⊔ SimpleGraph.edge u.pid net.nextPid).IsAcyclic :=
      isAcyclic_plugEdge hw.acyclic hsplit
    let net' : Network :=
      { procs :=
          { pid := u.pid, env := u.env, inBind := inB₁,
            outBind := (ch, net.nextCid) :: outB₁, body := p₁ } ::
          { pid := net.nextPid, env := u.env, inBind := (ch, net.nextCid) :: inB₂,
            outBind := outB₂, body := p₂ } :: restProcs
        chans := eNew :: rChans
        nextPid := net.nextPid + 1
        nextCid := net.nextCid + 1 }
    have hgraph_eq : net'.commGraph =
        chansGraph rChans ⊔ SimpleGraph.edge u.pid net.nextPid := by
      ext a b
      simp only [Network.commGraph_adj_iff, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
        chansGraph_adj_iff, net']
      constructor
      · rintro ⟨hne, x, hx, hd⟩
        rcases List.mem_cons.1 hx with rfl | hr
        · refine Or.inr ⟨?_, hne⟩
          rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨h2.symm, h1.symm⟩
        · exact Or.inl ⟨hne, x, hr, hd⟩
      · rintro (⟨hne, x, hr, hd⟩ | ⟨hd, hne⟩)
        · exact ⟨hne, x, List.mem_cons_of_mem _ hr, hd⟩
        · refine ⟨hne, eNew, List.mem_cons_self .., ?_⟩
          rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨h2.symm, h1.symm⟩
    refine
      { progTyped := hw.progTyped
        pidsNodup := ?_
        cidsNodup := ?_
        pidsLt := ?_
        cidsLt := ?_
        noSelfLoop := ?_
        noParallel := ?_
        acyclic := hgraph_eq ▸ hacyc_sup
        outEndpoint := ?_
        inEndpoint := ?_
        inNamesNodup := ?_
        inCidsNodup := ?_
        outNamesNodup := ?_
        outCidsNodup := ?_
        inOutNamesDisjoint := ?_
        inBindSound := ?_
        outBindSound := ?_
        nodeTyped := ?_ }
    · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨hu_ne, (List.nodup_cons.1 hpidsN).1⟩, ?_, (List.nodup_cons.1 hpidsN).2⟩
      intro hm; rcases List.mem_map.1 hm with ⟨p, hp, heq⟩
      exact Nat.ne_of_lt (hw.pidsLt p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hp))) heq
    · simp only [List.map_cons, List.nodup_cons, redirectEdges_map_cid]
      refine ⟨fun hm ↦ ?_, hw.cidsNodup⟩
      rcases List.mem_map.1 hm with ⟨e', he', heq⟩
      exact Nat.ne_of_lt (hw.cidsLt e' he') heq
    · intro p hp; simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hr
      · exact Nat.lt_succ_of_lt hu_lt
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hw.pidsLt p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr)))
    · intro e' he'; rcases List.mem_cons.1 he' with rfl | hr
      · exact Nat.lt_succ_self _
      · rw [redirectEdges_eq_map] at hr
        rcases List.mem_map.1 hr with ⟨e₀, he₀, rfl⟩
        exact Nat.lt_succ_of_lt (hw.cidsLt e₀ he₀)
    · intro e' he'; rcases List.mem_cons.1 he' with rfl | hr
      · exact hu_ne
      · exact noSelfLoop_redirectEdges hw.noSelfLoop hedLt e' hr
    · intro a ha b hb hdir
      rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      · exact False.elim (hsplit.noBridge ⟨hu_ne, b, hb',
          by rcases hdir with ⟨c, d⟩ | ⟨c, d⟩
             · exact Or.inl ⟨c.symm, d.symm⟩
             · exact Or.inr ⟨d.symm, c.symm⟩⟩)
      · exact False.elim (hsplit.noBridge ⟨hu_ne, a, ha', hdir⟩)
      · exact noParallel_redirectEdges hw.noParallel hedLt a ha' b hb' hdir
    · intro e' he'; rcases List.mem_cons.1 he' with rfl | hr
      · exact ⟨_, List.mem_cons_self .., rfl, ch, List.mem_cons_self ..⟩
      · rw [redirectEdges_eq_map] at hr
        rcases List.mem_map.1 hr with ⟨e₀, he₀, rfl⟩
        obtain ⟨p, hp, hpid, name, hbind⟩ := hw.outEndpoint e₀ he₀
        rcases List.mem_cons.1 (hpermP.mem_iff.1 hp) with hpu' | hrp
        · subst hpu'
          rw [redirectOneEdge_cid, redirectOneEdge_outPid_of_eq hpid.symm]
          by_cases hc : (outB₂.map Prod.snd).contains e₀.cid
          · simp only [hc, ↓reduceIte]
            rcases List.mem_map.1 (List.contains_iff_mem.1 hc) with ⟨⟨n', c'⟩, hm, hcidEq⟩
            dsimp only at hcidEq; subst hcidEq
            exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, n', hm⟩
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have hm : (name, e₀.cid) ∈ outB₁ := by
              rcases List.mem_append.1 (hpout.mem_iff.1 hbind) with h1 | h2
              · exact h1
              · exact False.elim (hc (List.contains_iff_mem.2 (mem_snd_of_mem_pair h2)))
            exact ⟨_, List.mem_cons_self .., rfl, name, List.mem_cons_of_mem _ hm⟩
        · have hne : e₀.outPid ≠ u.pid := fun h ↦
            (List.nodup_cons.1 hpidsN).1 (List.mem_map.2 ⟨p, hrp, hpid.trans h⟩)
          rw [redirectOneEdge_cid, redirectOneEdge_outPid_of_ne hne]
          exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrp), hpid, name, hbind⟩
    · intro e' he'; rcases List.mem_cons.1 he' with rfl | hr
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, ch, List.mem_cons_self ..⟩
      · rw [redirectEdges_eq_map] at hr
        rcases List.mem_map.1 hr with ⟨e₀, he₀, rfl⟩
        obtain ⟨p, hp, hpid, name, hbind⟩ := hw.inEndpoint e₀ he₀
        rcases List.mem_cons.1 (hpermP.mem_iff.1 hp) with hpu' | hrp
        · subst hpu'
          rw [redirectOneEdge_cid, redirectOneEdge_inPid_of_eq hpid.symm]
          by_cases hc : (inB₂.map Prod.snd).contains e₀.cid
          · simp only [hc, ↓reduceIte]
            rcases List.mem_map.1 (List.contains_iff_mem.1 hc) with ⟨⟨n', c'⟩, hm, hcidEq⟩
            dsimp only at hcidEq; subst hcidEq
            exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, n',
              List.mem_cons_of_mem _ hm⟩
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have hm : (name, e₀.cid) ∈ inB₁ := by
              rcases List.mem_append.1 (hpin.mem_iff.1 hbind) with h1 | h2
              · exact h1
              · exact False.elim (hc (List.contains_iff_mem.2 (mem_snd_of_mem_pair h2)))
            exact ⟨_, List.mem_cons_self .., rfl, name, hm⟩
        · have hne : e₀.inPid ≠ u.pid := fun h ↦
            (List.nodup_cons.1 hpidsN).1 (List.mem_map.2 ⟨p, hrp, hpid.trans h⟩)
          rw [redirectOneEdge_cid, redirectOneEdge_inPid_of_ne hne]
          exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrp), hpid, name, hbind⟩
    · intro p hp; simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hr
      · exact (List.nodup_append.1 hinNodupFst).1
      · exact List.nodup_cons.2 ⟨hfi₂.symm ▸ hch3, (List.nodup_append.1 hinNodupFst).2.1⟩
      · exact hw.inNamesNodup p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr))
    · intro p hp; simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hr
      · exact (List.nodup_append.1 hinNodupSnd).1
      · refine List.nodup_cons.2 ⟨?_, (List.nodup_append.1 hinNodupSnd).2.1⟩
        intro hm
        exact (hfreshCid u hu).1 ((hpin.map Prod.snd).mem_iff.2
          (by rw [List.map_append]; exact List.mem_append_right _ hm))
      · exact hw.inCidsNodup p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr))
    · intro p hp; simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hr
      · exact List.nodup_cons.2 ⟨hfo₁.symm ▸ hch2, (List.nodup_append.1 houtNodupFst).1⟩
      · exact (List.nodup_append.1 houtNodupFst).2.1
      · exact hw.outNamesNodup p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr))
    · intro p hp; simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hr
      · refine List.nodup_cons.2 ⟨?_, (List.nodup_append.1 houtNodupSnd).1⟩
        intro hm
        exact (hfreshCid u hu).2 ((hpout.map Prod.snd).mem_iff.2
          (by rw [List.map_append]; exact List.mem_append_left _ hm))
      · exact (List.nodup_append.1 houtNodupSnd).2.1
      · exact hw.outCidsNodup p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr))
    · intro p hp; simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hr
      · intro a ha hb
        rcases List.mem_cons.1 hb with rfl | hb'
        · exact hch1 (hfi₁ ▸ ha)
        · exact hw.inOutNamesDisjoint u hu
            ((hpin.map Prod.fst).mem_iff.2
              (by rw [List.map_append]; exact List.mem_append_left _ ha))
            ((hpout.map Prod.fst).mem_iff.2
              (by rw [List.map_append]; exact List.mem_append_left _ hb'))
      · intro a ha hb
        rcases List.mem_cons.1 ha with rfl | ha'
        · exact hch4 (hfo₂ ▸ hb)
        · exact hw.inOutNamesDisjoint u hu
            ((hpin.map Prod.fst).mem_iff.2
              (by rw [List.map_append]; exact List.mem_append_right _ ha'))
            ((hpout.map Prod.fst).mem_iff.2
              (by rw [List.map_append]; exact List.mem_append_right _ hb))
      · exact hw.inOutNamesDisjoint p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr))
    · intro p hp name cid hbind; simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hr
      · obtain ⟨e₀, he₀, hcid, hin₀⟩ :=
          hw.inBindSound u hu name cid (hpin.mem_iff.2 (List.mem_append_left _ hbind))
        have hnot : e₀.cid ∉ inB₂.map Prod.snd := fun hm ↦
          (List.nodup_append.1 hinNodupSnd).2.2 e₀.cid (hcid ▸ mem_snd_of_mem_pair hbind) e₀.cid
            hm rfl
        refine ⟨redirectOneEdge e₀ u.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd),
          List.mem_cons_of_mem _
            (by rw [redirectEdges_eq_map]; exact List.mem_map.2 ⟨e₀, he₀, rfl⟩),
          hcid, (redirectOneEdge_inPid_of_not_mem hnot).trans hin₀⟩
      · rcases List.mem_cons.1 hbind with heq | hm
        · rcases Prod.mk.inj heq with ⟨_, rfl⟩
          exact ⟨eNew, List.mem_cons_self .., rfl, rfl⟩
        · obtain ⟨e₀, he₀, hcid, hin₀⟩ :=
            hw.inBindSound u hu name cid (hpin.mem_iff.2 (List.mem_append_right _ hm))
          have hmem2 : e₀.cid ∈ inB₂.map Prod.snd := hcid ▸ mem_snd_of_mem_pair hm
          refine ⟨redirectOneEdge e₀ u.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd),
            List.mem_cons_of_mem _
              (by rw [redirectEdges_eq_map]; exact List.mem_map.2 ⟨e₀, he₀, rfl⟩),
            hcid, redirectOneEdge_inPid_of_eq_mem hin₀ hmem2⟩
      · have hp_orig := hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr)
        obtain ⟨e₀, he₀, hcid, hin₀⟩ := hw.inBindSound p hp_orig name cid hbind
        have hne : e₀.inPid ≠ u.pid := fun h ↦
          (List.nodup_cons.1 hpidsN).1 (List.mem_map.2 ⟨p, hr, hin₀.symm.trans h⟩)
        refine ⟨redirectOneEdge e₀ u.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd),
          List.mem_cons_of_mem _
            (by rw [redirectEdges_eq_map]; exact List.mem_map.2 ⟨e₀, he₀, rfl⟩),
          hcid, (redirectOneEdge_inPid_of_ne hne).trans hin₀⟩
    · intro p hp name cid hbind; simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hr
      · rcases List.mem_cons.1 hbind with heq | hm
        · rcases Prod.mk.inj heq with ⟨_, rfl⟩
          exact ⟨eNew, List.mem_cons_self .., rfl, rfl⟩
        · obtain ⟨e₀, he₀, hcid, hout₀⟩ :=
            hw.outBindSound u hu name cid (hpout.mem_iff.2 (List.mem_append_left _ hm))
          have hnot : e₀.cid ∉ outB₂.map Prod.snd := fun hm' ↦
            (List.nodup_append.1 houtNodupSnd).2.2 e₀.cid (hcid ▸ mem_snd_of_mem_pair hm) e₀.cid
              hm' rfl
          refine ⟨redirectOneEdge e₀ u.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd),
            List.mem_cons_of_mem _
              (by rw [redirectEdges_eq_map]; exact List.mem_map.2 ⟨e₀, he₀, rfl⟩),
            hcid, (redirectOneEdge_outPid_of_not_mem hnot).trans hout₀⟩
      · obtain ⟨e₀, he₀, hcid, hout₀⟩ :=
          hw.outBindSound u hu name cid (hpout.mem_iff.2 (List.mem_append_right _ hbind))
        have hmem2 : e₀.cid ∈ outB₂.map Prod.snd := hcid ▸ mem_snd_of_mem_pair hbind
        refine ⟨redirectOneEdge e₀ u.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd),
          List.mem_cons_of_mem _
            (by rw [redirectEdges_eq_map]; exact List.mem_map.2 ⟨e₀, he₀, rfl⟩),
          hcid, redirectOneEdge_outPid_of_eq_mem hout₀ hmem2⟩
      · have hp_orig := hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr)
        obtain ⟨e₀, he₀, hcid, hout₀⟩ := hw.outBindSound p hp_orig name cid hbind
        have hne : e₀.outPid ≠ u.pid := fun h ↦
          (List.nodup_cons.1 hpidsN).1 (List.mem_map.2 ⟨p, hr, hout₀.symm.trans h⟩)
        refine ⟨redirectOneEdge e₀ u.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd),
          List.mem_cons_of_mem _
            (by rw [redirectEdges_eq_map]; exact List.mem_map.2 ⟨e₀, he₀, rfl⟩),
          hcid, (redirectOneEdge_outPid_of_ne hne).trans hout₀⟩
    · intro p hp; simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hr
      · refine ⟨Γ, henv, ?_⟩
        have hf1 : net.nextCid ∉ inB₁.map Prod.snd := fun hm ↦
          (hfreshCid u hu).1 ((hpin.map Prod.snd).mem_iff.2
            (by rw [List.map_append]; exact List.mem_append_left _ hm))
        have hf2 : net.nextCid ∉ outB₁.map Prod.snd := fun hm ↦
          (hfreshCid u hu).2 ((hpout.map Prod.snd).mem_iff.2
            (by rw [List.map_append]; exact List.mem_append_left _ hm))
        have hhd : lookupChanTy (eNew :: rChans) net.nextCid = ty :=
          lookupChanTy_cons_eq eNew rChans
        have hcons : resolveCtx (eNew :: rChans) ((ch, net.nextCid) :: outB₁) =
            (ch, ty) :: Δout₁ := by
          rw [resolveCtx_cons, hhd]
          exact congrArg ((ch, ty) :: ·) ((hresNew outB₁ hf2).trans hresOut1)
        rw [hresNew inB₁ hf1, hresIn1, hcons]
        exact hp₁
      · refine ⟨Γ, henv, ?_⟩
        have hf1 : net.nextCid ∉ inB₂.map Prod.snd := fun hm ↦
          (hfreshCid u hu).1 ((hpin.map Prod.snd).mem_iff.2
            (by rw [List.map_append]; exact List.mem_append_right _ hm))
        have hf2 : net.nextCid ∉ outB₂.map Prod.snd := fun hm ↦
          (hfreshCid u hu).2 ((hpout.map Prod.snd).mem_iff.2
            (by rw [List.map_append]; exact List.mem_append_right _ hm))
        have hhd : lookupChanTy (eNew :: rChans) net.nextCid = ty :=
          lookupChanTy_cons_eq eNew rChans
        have hcons : resolveCtx (eNew :: rChans) ((ch, net.nextCid) :: inB₂) =
            (ch, ty) :: Δin₂ := by
          rw [resolveCtx_cons, hhd]
          exact congrArg ((ch, ty) :: ·) ((hresNew inB₂ hf1).trans hresIn2)
        rw [hcons, hresNew outB₂ hf2, hresOut2]
        exact hp₂
      · have hp_orig := hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr)
        obtain ⟨Γ', henv', hty'⟩ := hw.nodeTyped p hp_orig
        exact ⟨Γ', henv', by
          rw [hresNew p.inBind (hfreshCid p hp_orig).1, hresNew p.outBind (hfreshCid p hp_orig).2]
          exact hty'⟩

end Papers.arxiv_2605_09491
