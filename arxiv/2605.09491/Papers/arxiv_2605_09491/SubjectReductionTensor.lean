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
# Subject Reduction for Concurrent `fork`/`split` on Tensor `(*)`

This module proves `WellTypedNet` preservation — including communication-graph acyclicity
(`SimpleGraph.IsAcyclic`) via `isAcyclic_forkSplitEdge` — for tensor `(*)` unbundling
(`arXiv:2605.09491` §4.2.2, Appendix D Figure 1): `subject_reduction_forkSplitTensor`.

All declarations live inside `namespace Papers.arxiv_2605_09491` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_09491

/-- Subject reduction for `Step.forkSplitTensor` (Figure 1, Appendix D: concurrent `fork`/`split`
on a `(*)` tensor channel, preserving acyclicity via `isAcyclic_forkSplitEdge`). -/
theorem subject_reduction_forkSplitTensor {prog : Program} {net : Network}
    (hw : WellTypedNet prog net)
    {u vNode : ProcNode} {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU chV : String} {restOutU restInV inB₁ inB₂ outB₁ outB₂ : List (String × ℕ)}
    {c₁ c₂ d₁ d₂ : String} {in₁ out₁ in₂ out₂ : List String}
    {p₁ p₂ q : Proc} {t₁ t₂ : ChanType}
    (hpermP : net.procs.Perm (u :: vNode :: restProcs))
    (hpermC : net.chans.Perm (e :: restChans))
    (hety : e.ty = .tensor t₁ t₂) (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hpu : u.outBind.Perm ((chU, e.cid) :: restOutU))
    (hpin : u.inBind.Perm (inB₁ ++ inB₂)) (hpout : restOutU.Perm (outB₁ ++ outB₂))
    (hfi₁ : inB₁.map Prod.fst = in₁) (hfi₂ : inB₂.map Prod.fst = in₂)
    (hfo₁ : outB₁.map Prod.fst = out₁) (hfo₂ : outB₂.map Prod.fst = out₂)
    (hpv : vNode.inBind.Perm ((chV, e.cid) :: restInV))
    (hbu : u.body = .fork chU c₁ in₁ out₁ p₁ c₂ in₂ out₂ p₂)
    (hbv : vNode.body = .split chV d₁ d₂ q) :
    WellTypedNet prog
      { procs :=
          { pid := u.pid, env := u.env, inBind := inB₁,
            outBind := (c₁, net.nextCid) :: outB₁, body := p₁ } ::
          { pid := net.nextPid, env := u.env, inBind := inB₂,
            outBind := (c₂, net.nextCid + 1) :: outB₂, body := p₂ } ::
          { vNode with
            inBind := (d₁, net.nextCid) :: (d₂, net.nextCid + 1) :: restInV,
            body := q } :: restProcs
        chans :=
          ⟨net.nextCid, t₁, u.pid, vNode.pid⟩ ::
          ⟨net.nextCid + 1, t₂, net.nextPid, vNode.pid⟩ ::
          redirectEdges restChans u.pid net.nextPid
            (inB₂.map Prod.snd) (outB₂.map Prod.snd)
        nextPid := net.nextPid + 1
        nextCid := net.nextCid + 2 } := by
  have hu : u ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_self ..)
  have hv : vNode ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have he : e ∈ net.chans := hpermC.mem_iff.2 (List.mem_cons_self ..)
  have hu_lt : u.pid < net.nextPid := hw.pidsLt u hu
  have hv_lt : vNode.pid < net.nextPid := hw.pidsLt vNode hv
  have hu_ne : u.pid ≠ net.nextPid := Nat.ne_of_lt hu_lt
  have hv_ne : vNode.pid ≠ net.nextPid := Nat.ne_of_lt hv_lt
  have huv : u.pid ≠ vNode.pid := fun h ↦ hw.noSelfLoop e he (hout.trans (h.trans hin.symm))
  have hpidsN : (u.pid :: vNode.pid :: restProcs.map ProcNode.pid).Nodup := by
    simpa [List.map_cons] using (hpermP.map ProcNode.pid).nodup_iff.1 hw.pidsNodup
  have hcidsN : (e.cid :: restChans.map ChanEdge.cid).Nodup := by
    simpa [List.map_cons] using (hpermC.map ChanEdge.cid).nodup_iff.1 hw.cidsNodup
  have hnotCidRest : ∀ x ∈ restChans, x.cid ≠ e.cid := fun x hx heq ↦
    (List.nodup_cons.1 hcidsN).1 (heq ▸ List.mem_map.2 ⟨x, hx, rfl⟩)
  let e₁ : ChanEdge := ⟨net.nextCid, t₁, u.pid, vNode.pid⟩
  let e₂ : ChanEdge := ⟨net.nextCid + 1, t₂, net.nextPid, vNode.pid⟩
  let rChans := redirectEdges restChans u.pid net.nextPid
    (inB₂.map Prod.snd) (outB₂.map Prod.snd)
  have hrest_no_par_e : ∀ x ∈ restChans,
      ¬ ((x.outPid = u.pid ∧ x.inPid = vNode.pid) ∨
         (x.outPid = vNode.pid ∧ x.inPid = u.pid)) := by
    intro x hx hd
    have h := hw.noParallel x (hpermC.mem_iff.2 (List.mem_cons_of_mem _ hx)) e he
      (by rcases hd with ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inl ⟨a.trans hout.symm, b.trans hin.symm⟩
          · exact Or.inr ⟨a.trans hin.symm, b.trans hout.symm⟩)
    subst x; exact hnotCidRest e hx rfl
  have hdelEq : chansGraph restChans = net.commGraph.deleteEdges {s(u.pid, vNode.pid)} := by
    ext a b
    simp only [chansGraph_adj_iff, SimpleGraph.deleteEdges_adj, Network.commGraph_adj_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hne, x, hx, hd⟩
      refine ⟨⟨hne, x, hpermC.mem_iff.2 (List.mem_cons_of_mem _ hx), hd⟩, ?_⟩
      intro heq
      rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hrest_no_par_e x hx hd
      · exact hrest_no_par_e x hx hd.symm
    · rintro ⟨⟨hne, x, hx, hd⟩, hneEdge⟩
      rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hr
      · rw [hxe] at hd
        exact False.elim (hneEdge (by
          rcases hd with ⟨a, b⟩ | ⟨a, b⟩
          · rw [← a, ← b, hout, hin]
          · rw [← a, ← b, hout, hin]; exact Sym2.eq_swap))
      · exact ⟨hne, x, hr, hd⟩
  have hedLtRest : ∀ x ∈ restChans, x.outPid ≠ net.nextPid ∧ x.inPid ≠ net.nextPid := fun x hx ↦
    ⟨Nat.ne_of_lt (edge_endpoints_lt hw (hpermC.mem_iff.2 (List.mem_cons_of_mem _ hx))).1,
     Nat.ne_of_lt (edge_endpoints_lt hw (hpermC.mem_iff.2 (List.mem_cons_of_mem _ hx))).2⟩
  have hnoLoopRest : ∀ x ∈ restChans, x.outPid ≠ x.inPid :=
    fun x hx ↦ hw.noSelfLoop x (hpermC.mem_iff.2 (List.mem_cons_of_mem _ hx))
  have hnoParRest : ∀ x₁ ∈ restChans, ∀ x₂ ∈ restChans,
      (x₁.outPid = x₂.outPid ∧ x₁.inPid = x₂.inPid) ∨
      (x₁.outPid = x₂.inPid ∧ x₁.inPid = x₂.outPid) → x₁ = x₂ :=
    fun x₁ h₁ x₂ h₂ ↦ hw.noParallel x₁ (hpermC.mem_iff.2 (List.mem_cons_of_mem _ h₁))
      x₂ (hpermC.mem_iff.2 (List.mem_cons_of_mem _ h₂))
  have hsplit : IsVertexSplit (net.commGraph.deleteEdges {s(u.pid, vNode.pid)})
      (chansGraph rChans) u.pid net.nextPid :=
    hdelEq ▸ isVertexSplit_redirectEdges hu_ne hnoLoopRest hnoParRest hedLtRest
  have hadj_uv : net.commGraph.Adj u.pid vNode.pid :=
    (Network.commGraph_adj_iff ..).2 ⟨huv, e, he, Or.inl ⟨hout, hin⟩⟩
  have hacyc_sup :
      ((chansGraph rChans ⊔ SimpleGraph.edge u.pid vNode.pid) ⊔
        SimpleGraph.edge net.nextPid vNode.pid).IsAcyclic :=
    isAcyclic_forkSplitEdge hw.acyclic hadj_uv hv_ne hsplit
  let net' : Network :=
    { procs :=
        { pid := u.pid, env := u.env, inBind := inB₁,
          outBind := (c₁, net.nextCid) :: outB₁, body := p₁ } ::
        { pid := net.nextPid, env := u.env, inBind := inB₂,
          outBind := (c₂, net.nextCid + 1) :: outB₂, body := p₂ } ::
        { vNode with
          inBind := (d₁, net.nextCid) :: (d₂, net.nextCid + 1) :: restInV,
          body := q } :: restProcs
      chans := e₁ :: e₂ :: rChans
      nextPid := net.nextPid + 1
      nextCid := net.nextCid + 2 }
  have hgraph_eq : net'.commGraph =
      (chansGraph rChans ⊔ SimpleGraph.edge u.pid vNode.pid) ⊔
        SimpleGraph.edge net.nextPid vNode.pid := by
    ext a b
    simp only [Network.commGraph_adj_iff, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      chansGraph_adj_iff, net']
    constructor
    · rintro ⟨hne, x, hx, hd⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · refine Or.inl (Or.inr ⟨?_, hne⟩)
        rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
      · rcases List.mem_cons.1 hx' with rfl | hr
        · refine Or.inr ⟨?_, hne⟩
          rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨h2.symm, h1.symm⟩
        · exact Or.inl (Or.inl ⟨hne, x, hr, hd⟩)
    · rintro ((⟨hne, x, hr, hd⟩ | ⟨hd, hne⟩) | ⟨hd, hne⟩)
      · exact ⟨hne, x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hd⟩
      · refine ⟨hne, e₁, List.mem_cons_self .., ?_⟩
        rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
      · refine ⟨hne, e₂, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
        rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
  have houtU_nodup : (((chU, e.cid) :: restOutU).map Prod.fst).Nodup := by
    simpa [List.map_cons] using (hpu.map Prod.fst).nodup_iff.1 (hw.outNamesNodup u hu)
  have houtU_cids : (((chU, e.cid) :: restOutU).map Prod.snd).Nodup := by
    simpa [List.map_cons] using (hpu.map Prod.snd).nodup_iff.1 (hw.outCidsNodup u hu)
  have hinV_nodup : (((chV, e.cid) :: restInV).map Prod.fst).Nodup := by
    simpa [List.map_cons] using (hpv.map Prod.fst).nodup_iff.1 (hw.inNamesNodup vNode hv)
  have hinV_cids : (((chV, e.cid) :: restInV).map Prod.snd).Nodup := by
    simpa [List.map_cons] using (hpv.map Prod.snd).nodup_iff.1 (hw.inCidsNodup vNode hv)
  have hinNodupFst : (inB₁.map Prod.fst ++ inB₂.map Prod.fst).Nodup := by
    simpa [List.map_append] using (hpin.map Prod.fst).nodup_iff.1 (hw.inNamesNodup u hu)
  have hinNodupSnd : (inB₁.map Prod.snd ++ inB₂.map Prod.snd).Nodup := by
    simpa [List.map_append] using (hpin.map Prod.snd).nodup_iff.1 (hw.inCidsNodup u hu)
  have houtNodupFst : (outB₁.map Prod.fst ++ outB₂.map Prod.fst).Nodup := by
    simpa [List.map_append] using (hpout.map Prod.fst).nodup_iff.1 (List.nodup_cons.1 houtU_nodup).2
  have houtNodupSnd : (outB₁.map Prod.snd ++ outB₂.map Prod.snd).Nodup := by
    simpa [List.map_append] using (hpout.map Prod.snd).nodup_iff.1 (List.nodup_cons.1 houtU_cids).2
  have hnotCidInU : e.cid ∉ u.inBind.map Prod.snd := by
    intro hm; rcases List.mem_map.1 hm with ⟨⟨n, cid⟩, hb, hcidEq⟩
    dsimp only at hcidEq; subst hcidEq
    obtain ⟨x', hx', hcid', hin'⟩ := hw.inBindSound u hu n e.cid hb
    have hxe := edge_eq_of_cid_eq_nodup hw.cidsNodup hx' he hcid'
    subst x'; exact hw.noSelfLoop e he (hout.trans hin'.symm)
  have hnotCidOutV : e.cid ∉ vNode.outBind.map Prod.snd := by
    intro hm; rcases List.mem_map.1 hm with ⟨⟨n, cid⟩, hb, hcidEq⟩
    dsimp only at hcidEq; subst hcidEq
    obtain ⟨x', hx', hcid', hout'⟩ := hw.outBindSound vNode hv n e.cid hb
    have hxe := edge_eq_of_cid_eq_nodup hw.cidsNodup hx' he hcid'
    subst x'; exact hw.noSelfLoop e he (hout'.trans hin.symm)
  have hfreshBind : ∀ p ∈ net.procs,
      (∀ cid ∈ p.inBind.map Prod.snd, cid < net.nextCid) ∧
      (∀ cid ∈ p.outBind.map Prod.snd, cid < net.nextCid) := by
    intro p hp
    constructor
    · intro cid hm; rcases List.mem_map.1 hm with ⟨⟨n, c⟩, hb, hcidEq⟩
      dsimp only at hcidEq; subst hcidEq
      obtain ⟨x', hx', hcid', _⟩ := hw.inBindSound p hp n c hb
      exact hcid' ▸ hw.cidsLt x' hx'
    · intro cid hm; rcases List.mem_map.1 hm with ⟨⟨n, c⟩, hb, hcidEq⟩
      dsimp only at hcidEq; subst hcidEq
      obtain ⟨x', hx', hcid', _⟩ := hw.outBindSound p hp n c hb
      exact hcid' ▸ hw.cidsLt x' hx'
  have hresNew : ∀ b : List (String × ℕ),
      (∀ cid ∈ b.map Prod.snd, cid < net.nextCid ∧ cid ≠ e.cid) →
      resolveCtx (e₁ :: e₂ :: rChans) b = resolveCtx net.chans b := by
    intro b hb
    apply resolveCtx_congr
    rintro ⟨n, cid⟩ hm
    dsimp only
    rcases hb cid (mem_snd_of_mem_pair hm) with ⟨hlt, hne⟩
    rw [lookupChanTy_cons_ne (e := e₁) _ (Nat.ne_of_gt hlt),
      lookupChanTy_cons_ne (e := e₂) _ (by dsimp [e₂]; omega), lookupChanTy_redirectEdges,
      lookupChanTy_perm hpermC hw.cidsNodup, lookupChanTy_cons_ne _ hne.symm]
  obtain ⟨ΓU, henvU, htyU⟩ := hw.nodeTyped u hu
  obtain ⟨ΓV, henvV, htyV⟩ := hw.nodeTyped vNode hv
  rw [hbu] at htyU; rw [hbv] at htyV
  have hnotInU : chU ∉ (resolveCtx net.chans u.inBind).map Prod.fst := by
    rw [resolveCtx_map_fst_eq]
    exact fun h ↦ hw.inOutNamesDisjoint u hu h
      (mem_fst_of_mem_pair (hpu.mem_iff.2 (List.mem_cons_self ..)))
  have hnotOutV : chV ∉ (resolveCtx net.chans vNode.outBind).map Prod.fst := by
    rw [resolveCtx_map_fst_eq]
    exact fun h ↦ hw.inOutNamesDisjoint vNode hv
      (mem_fst_of_mem_pair (hpv.mem_iff.2 (List.mem_cons_self ..))) h
  have hU' : c₁ ∉ in₁ ∧ c₁ ∉ out₁ ∧ c₂ ∉ in₂ ∧ c₂ ∉ out₂ ∧
      HasType prog ΓU (resolveCtx (e₁ :: e₂ :: rChans) inB₁)
        (resolveCtx (e₁ :: e₂ :: rChans) ((c₁, net.nextCid) :: outB₁)) p₁ ∧
      HasType prog ΓU (resolveCtx (e₁ :: e₂ :: rChans) inB₂)
        (resolveCtx (e₁ :: e₂ :: rChans) ((c₂, net.nextCid + 1) :: outB₂)) p₂ := by
    cases htyU with
    | forkPar hp _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact False.elim (hnotInU (mem_fst_of_mem_pair (hp.mem_iff.2 (List.mem_cons_self ..))))
    | forkTensor hp hpinΔ hpoutΔ hi₁ hi₂ ho₁ ho₂ h1 h2 h3 h4 hp₁ hp₂ =>
      rename_i restOutΔ Δin₁ Δin₂ Δout₁ Δout₂ t₁' t₂'
      have hnodupU : ((resolveCtx net.chans u.outBind).map Prod.fst).Nodup := by
        simpa [resolveCtx_map_fst_eq] using hw.outNamesNodup u hu
      have hru1 : (resolveCtx net.chans u.outBind).Perm
          ((chU, .tensor t₁ t₂) :: resolveCtx net.chans restOutU) := by
        have h := resolveCtx_perm_binds (chans := net.chans) hpu
        simpa [resolveCtx_cons, lookupChanTy_eq_of_mem_nodup hw.cidsNodup he, hety] using h
      rcases perm_tail_of_nodup_fst hnodupU hru1 hp with ⟨htyEq, htail⟩
      cases htyEq
      have hresIn1 : resolveCtx net.chans inB₁ = Δin₁ :=
        list_eq_of_fst_eq_and_mem_nodup (all := resolveCtx net.chans u.inBind)
          (by simpa [resolveCtx_map_fst_eq] using hw.inNamesNodup u hu)
          (by rw [resolveCtx_map_fst_eq, hfi₁, hi₁])
          (fun x hx ↦ (resolveCtx_perm_binds hpin).mem_iff.2
            (by rw [resolveCtx_append]; exact List.mem_append_left _ hx))
          (fun x hx ↦ hpinΔ.mem_iff.2 (List.mem_append_left _ hx))
      have hresIn2 : resolveCtx net.chans inB₂ = Δin₂ :=
        list_eq_of_fst_eq_and_mem_nodup (all := resolveCtx net.chans u.inBind)
          (by simpa [resolveCtx_map_fst_eq] using hw.inNamesNodup u hu)
          (by rw [resolveCtx_map_fst_eq, hfi₂, hi₂])
          (fun x hx ↦ (resolveCtx_perm_binds hpin).mem_iff.2
            (by rw [resolveCtx_append]; exact List.mem_append_right _ hx))
          (fun x hx ↦ hpinΔ.mem_iff.2 (List.mem_append_right _ hx))
      have hresOut1 : resolveCtx net.chans outB₁ = Δout₁ :=
        list_eq_of_fst_eq_and_mem_nodup (all := resolveCtx net.chans restOutU)
          (by simpa [resolveCtx_map_fst_eq] using (List.nodup_cons.1 houtU_nodup).2)
          (by rw [resolveCtx_map_fst_eq, hfo₁, ho₁])
          (fun x hx ↦ (resolveCtx_perm_binds hpout).mem_iff.2
            (by rw [resolveCtx_append]; exact List.mem_append_left _ hx))
          (fun x hx ↦ (htail.trans hpoutΔ).mem_iff.2 (List.mem_append_left _ hx))
      have hresOut2 : resolveCtx net.chans outB₂ = Δout₂ :=
        list_eq_of_fst_eq_and_mem_nodup (all := resolveCtx net.chans restOutU)
          (by simpa [resolveCtx_map_fst_eq] using (List.nodup_cons.1 houtU_nodup).2)
          (by rw [resolveCtx_map_fst_eq, hfo₂, ho₂])
          (fun x hx ↦ (resolveCtx_perm_binds hpout).mem_iff.2
            (by rw [resolveCtx_append]; exact List.mem_append_right _ hx))
          (fun x hx ↦ (htail.trans hpoutΔ).mem_iff.2 (List.mem_append_right _ hx))
      have hhd1 : lookupChanTy (e₁ :: e₂ :: rChans) net.nextCid = t₁ :=
        lookupChanTy_cons_eq e₁ (e₂ :: rChans)
      have hhd2 : lookupChanTy (e₁ :: e₂ :: rChans) (net.nextCid + 1) = t₂ := by
        rw [lookupChanTy_cons_ne (e := e₁) (e₂ :: rChans) (by dsimp [e₁]; omega)]
        exact lookupChanTy_cons_eq e₂ rChans
      have hB1in : resolveCtx (e₁ :: e₂ :: rChans) inB₁ = Δin₁ :=
        (hresNew inB₁ (fun cid hc ↦ ⟨(hfreshBind u hu).1 cid
          ((hpin.map Prod.snd).mem_iff.2
            (by rw [List.map_append]; exact List.mem_append_left _ hc)),
          fun h ↦ hnotCidInU (h ▸ (hpin.map Prod.snd).mem_iff.2
            (by rw [List.map_append]; exact List.mem_append_left _ hc))⟩)).trans hresIn1
      have hB2in : resolveCtx (e₁ :: e₂ :: rChans) inB₂ = Δin₂ :=
        (hresNew inB₂ (fun cid hc ↦ ⟨(hfreshBind u hu).1 cid
          ((hpin.map Prod.snd).mem_iff.2
            (by rw [List.map_append]; exact List.mem_append_right _ hc)),
          fun h ↦ hnotCidInU (h ▸ (hpin.map Prod.snd).mem_iff.2
            (by rw [List.map_append]; exact List.mem_append_right _ hc))⟩)).trans hresIn2
      have hB1out : resolveCtx (e₁ :: e₂ :: rChans) outB₁ = Δout₁ :=
        (hresNew outB₁ (fun cid hc ↦ ⟨(hfreshBind u hu).2 cid
          ((hpu.map Prod.snd).mem_iff.2 (List.mem_cons_of_mem _
            ((hpout.map Prod.snd).mem_iff.2
              (by rw [List.map_append]; exact List.mem_append_left _ hc)))),
          fun h ↦ (List.nodup_cons.1 houtU_cids).1
            (h ▸ (hpout.map Prod.snd).mem_iff.2
              (by rw [List.map_append]; exact List.mem_append_left _ hc))⟩)).trans hresOut1
      have hB2out : resolveCtx (e₁ :: e₂ :: rChans) outB₂ = Δout₂ :=
        (hresNew outB₂ (fun cid hc ↦ ⟨(hfreshBind u hu).2 cid
          ((hpu.map Prod.snd).mem_iff.2 (List.mem_cons_of_mem _
            ((hpout.map Prod.snd).mem_iff.2
              (by rw [List.map_append]; exact List.mem_append_right _ hc)))),
          fun h ↦ (List.nodup_cons.1 houtU_cids).1
            (h ▸ (hpout.map Prod.snd).mem_iff.2
              (by rw [List.map_append]; exact List.mem_append_right _ hc))⟩)).trans hresOut2
      refine ⟨h1, h2, h3, h4, ?_, ?_⟩
      · have hcons1 : resolveCtx (e₁ :: e₂ :: rChans) ((c₁, net.nextCid) :: outB₁) =
            (c₁, t₁) :: Δout₁ := by
          rw [resolveCtx_cons, hhd1]
          exact congrArg ((c₁, t₁) :: ·) hB1out
        rw [hB1in, hcons1]; exact hp₁
      · have hcons2 : resolveCtx (e₁ :: e₂ :: rChans) ((c₂, net.nextCid + 1) :: outB₂) =
            (c₂, t₂) :: Δout₂ := by
          rw [resolveCtx_cons, hhd2]
          exact congrArg ((c₂, t₂) :: ·) hB2out
        rw [hB2in, hcons2]; exact hp₂
  have hV' : d₁ ≠ d₂ ∧ d₁ ∉ restInV.map Prod.fst ∧ d₂ ∉ restInV.map Prod.fst ∧
      d₁ ∉ vNode.outBind.map Prod.fst ∧ d₂ ∉ vNode.outBind.map Prod.fst ∧
      HasType prog ΓV
        (resolveCtx (e₁ :: e₂ :: rChans) ((d₁, net.nextCid) :: (d₂, net.nextCid + 1) :: restInV))
        (resolveCtx (e₁ :: e₂ :: rChans) vNode.outBind) q := by
    cases htyV with
    | splitPar hp _ _ _ _ _ _ =>
      exact False.elim (hnotOutV (mem_fst_of_mem_pair (hp.mem_iff.2 (List.mem_cons_self ..))))
    | splitTensor hp hne h1 h2 h3 h4 hk =>
      have hnodupV : ((resolveCtx net.chans vNode.inBind).map Prod.fst).Nodup := by
        simpa [resolveCtx_map_fst_eq] using hw.inNamesNodup vNode hv
      have hrv1 : (resolveCtx net.chans vNode.inBind).Perm
          ((chV, .tensor t₁ t₂) :: resolveCtx net.chans restInV) := by
        have h := resolveCtx_perm_binds (chans := net.chans) hpv
        simpa [resolveCtx_cons, lookupChanTy_eq_of_mem_nodup hw.cidsNodup he, hety] using h
      rcases perm_tail_of_nodup_fst hnodupV hrv1 hp with ⟨htyEq, htail⟩
      cases htyEq
      have h1' : d₁ ∉ restInV.map Prod.fst := fun hm ↦
        h1 ((htail.map Prod.fst).mem_iff.1 (by simpa [resolveCtx_map_fst_eq] using hm))
      have h2' : d₂ ∉ restInV.map Prod.fst := fun hm ↦
        h2 ((htail.map Prod.fst).mem_iff.1 (by simpa [resolveCtx_map_fst_eq] using hm))
      have h3' : d₁ ∉ vNode.outBind.map Prod.fst := by simpa [resolveCtx_map_fst_eq] using h3
      have h4' : d₂ ∉ vNode.outBind.map Prod.fst := by simpa [resolveCtx_map_fst_eq] using h4
      have hhd1 : lookupChanTy (e₁ :: e₂ :: rChans) net.nextCid = t₁ :=
        lookupChanTy_cons_eq e₁ (e₂ :: rChans)
      have hhd2 : lookupChanTy (e₁ :: e₂ :: rChans) (net.nextCid + 1) = t₂ := by
        rw [lookupChanTy_cons_ne (e := e₁) (e₂ :: rChans) (by dsimp [e₁]; omega)]
        exact lookupChanTy_cons_eq e₂ rChans
      have hrestInEq : resolveCtx (e₁ :: e₂ :: rChans) restInV = resolveCtx net.chans restInV :=
        hresNew restInV (fun cid hc ↦ ⟨(hfreshBind vNode hv).1 cid
          ((hpv.map Prod.snd).mem_iff.2 (List.mem_cons_of_mem _ hc)),
          fun h ↦ (List.nodup_cons.1 hinV_cids).1 (h ▸ hc)⟩)
      have houtVEq : resolveCtx (e₁ :: e₂ :: rChans) vNode.outBind =
          resolveCtx net.chans vNode.outBind :=
        hresNew vNode.outBind (fun cid hc ↦ ⟨(hfreshBind vNode hv).2 cid hc,
          fun h ↦ hnotCidOutV (h ▸ hc)⟩)
      refine ⟨hne, h1', h2', h3', h4', ?_⟩
      have hconsV : resolveCtx (e₁ :: e₂ :: rChans)
          ((d₁, net.nextCid) :: (d₂, net.nextCid + 1) :: restInV) =
          (d₁, t₁) :: (d₂, t₂) :: resolveCtx net.chans restInV := by
        rw [resolveCtx_cons, resolveCtx_cons, hhd1, hhd2]
        exact congrArg (fun l ↦ (d₁, t₁) :: (d₂, t₂) :: l) hrestInEq
      rw [hconsV, houtVEq]
      exact hk.perm (List.Perm.cons _ (List.Perm.cons _ htail.symm)) (List.Perm.refl _)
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
    refine ⟨⟨hu_ne, huv, fun hm ↦ (List.nodup_cons.1 hpidsN).1 (List.mem_cons_of_mem _ hm)⟩,
      ⟨hv_ne.symm, ?_⟩, (List.nodup_cons.1 (List.nodup_cons.1 hpidsN).2).1,
      (List.nodup_cons.1 (List.nodup_cons.1 hpidsN).2).2⟩
    intro hm; rcases List.mem_map.1 hm with ⟨p, hp, heq⟩
    exact Nat.ne_of_lt (hw.pidsLt p (hpermP.mem_iff.2
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))) heq
  · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or, redirectEdges_map_cid]
    refine ⟨⟨by omega, fun hm ↦ ?_⟩, fun hm ↦ ?_, (List.nodup_cons.1 hcidsN).2⟩
    · rcases List.mem_map.1 hm with ⟨x, hx, heq⟩
      exact Nat.ne_of_lt (hw.cidsLt x (hpermC.mem_iff.2 (List.mem_cons_of_mem _ hx))) heq
    · rcases List.mem_map.1 hm with ⟨x, hx, heq⟩
      have hlt := hw.cidsLt x (hpermC.mem_iff.2 (List.mem_cons_of_mem _ hx))
      omega
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hr
    · exact Nat.lt_succ_of_lt hu_lt
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt hv_lt
    · exact Nat.lt_succ_of_lt (hw.pidsLt p (hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
  · intro x hx; rcases List.mem_cons.1 hx with rfl | hx'
    · dsimp [e₁]; omega
    · rcases List.mem_cons.1 hx' with rfl | hr
      · dsimp [e₂]; omega
      · rw [redirectEdges_eq_map] at hr
        rcases List.mem_map.1 hr with ⟨e₀, he₀, rfl⟩
        have hlt := hw.cidsLt e₀ (hpermC.mem_iff.2 (List.mem_cons_of_mem _ he₀))
        dsimp only; rw [redirectOneEdge_cid]; omega
  · intro x hx; rcases List.mem_cons.1 hx with rfl | hx'
    · exact huv
    · rcases List.mem_cons.1 hx' with rfl | hr
      · exact hv_ne.symm
      · exact noSelfLoop_redirectEdges hnoLoopRest hedLtRest x hr
  · intro a ha b hb hdir
    have hproj_no_uv : ∀ r ∈ rChans,
        ¬ ((r.outPid = u.pid ∧ r.inPid = vNode.pid) ∨ (r.outPid = vNode.pid ∧ r.inPid = u.pid)) ∧
        ¬ ((r.outPid = net.nextPid ∧ r.inPid = vNode.pid) ∨
           (r.outPid = vNode.pid ∧ r.inPid = net.nextPid)) := by
      intro r hr
      dsimp only [rChans] at hr
      rw [redirectEdges_eq_map] at hr
      rcases List.mem_map.1 hr with ⟨e₀, he₀, rfl⟩
      have hp := redirectOneEdge_proj u.pid (inB₂.map Prod.snd) (outB₂.map Prod.snd)
        (hedLtRest e₀ he₀).1 (hedLtRest e₀ he₀).2
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rw [h1, h2] at hp; simp only [hu_ne, hv_ne, ↓reduceIte] at hp
          exact hrest_no_par_e e₀ he₀ (Or.inl ⟨hp.1.symm, hp.2.symm⟩)
        · rw [h1, h2] at hp; simp only [hu_ne, hv_ne, ↓reduceIte] at hp
          exact hrest_no_par_e e₀ he₀ (Or.inr ⟨hp.1.symm, hp.2.symm⟩)
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rw [h1, h2] at hp; simp only [hv_ne, ↓reduceIte] at hp
          exact hrest_no_par_e e₀ he₀ (Or.inl ⟨hp.1.symm, hp.2.symm⟩)
        · rw [h1, h2] at hp; simp only [hv_ne, ↓reduceIte] at hp
          exact hrest_no_par_e e₀ he₀ (Or.inr ⟨hp.1.symm, hp.2.symm⟩)
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · rcases List.mem_cons.1 hb' with rfl | hb''
      · rcases hdir with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact False.elim (hu_ne h1)
        · exact False.elim (huv h1)
      · exact False.elim ((hproj_no_uv b hb'').1 (by
          rcases hdir with ⟨x, y⟩ | ⟨x, y⟩
          · exact Or.inl ⟨x.symm, y.symm⟩
          · exact Or.inr ⟨y.symm, x.symm⟩))
    · rcases List.mem_cons.1 ha' with rfl | ha''
      · rcases hdir with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact False.elim (hu_ne h1.symm)
        · exact False.elim (hv_ne h1.symm)
      · exact False.elim ((hproj_no_uv a ha'').1 hdir)
    · rcases List.mem_cons.1 ha' with rfl | ha'' <;> rcases List.mem_cons.1 hb' with rfl | hb''
      · rfl
      · exact False.elim ((hproj_no_uv b hb'').2 (by
          rcases hdir with ⟨x, y⟩ | ⟨x, y⟩
          · exact Or.inl ⟨x.symm, y.symm⟩
          · exact Or.inr ⟨y.symm, x.symm⟩))
      · exact False.elim ((hproj_no_uv a ha'').2 hdir)
      · exact noParallel_redirectEdges hnoParRest hedLtRest a ha'' b hb'' hdir
  · intro x hx; rcases List.mem_cons.1 hx with rfl | hx'
    · exact ⟨_, List.mem_cons_self .., rfl, c₁, List.mem_cons_self ..⟩
    · rcases List.mem_cons.1 hx' with rfl | hr
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, c₂, List.mem_cons_self ..⟩
      · rw [redirectEdges_eq_map] at hr
        rcases List.mem_map.1 hr with ⟨e₀, he₀, rfl⟩
        obtain ⟨p, hp, hpid, name, hbind⟩ :=
          hw.outEndpoint e₀ (hpermC.mem_iff.2 (List.mem_cons_of_mem _ he₀))
        rcases List.mem_cons.1 (hpermP.mem_iff.1 hp) with hpu' | hp'
        · subst hpu'
          have hrestM : (name, e₀.cid) ∈ restOutU := by
            rcases List.mem_cons.1 (hpu.mem_iff.1 hbind) with heq | hm
            · exact False.elim (hnotCidRest e₀ he₀ (Prod.mk.inj heq).2)
            · exact hm
          rw [redirectOneEdge_cid, redirectOneEdge_outPid_of_eq hpid.symm]
          by_cases hc : (outB₂.map Prod.snd).contains e₀.cid
          · simp only [hc, ↓reduceIte]
            rcases List.mem_map.1 (List.contains_iff_mem.1 hc) with ⟨⟨n', c'⟩, hm, hcidEq⟩
            dsimp only at hcidEq; subst hcidEq
            exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, n',
              List.mem_cons_of_mem _ hm⟩
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have hm : (name, e₀.cid) ∈ outB₁ := by
              rcases List.mem_append.1 (hpout.mem_iff.1 hrestM) with h1 | h2
              · exact h1
              · exact False.elim (hc (List.contains_iff_mem.2 (mem_snd_of_mem_pair h2)))
            exact ⟨_, List.mem_cons_self .., rfl, name, List.mem_cons_of_mem _ hm⟩
        · rcases List.mem_cons.1 hp' with hpv' | hrp
          · subst hpv'
            have hne : e₀.outPid ≠ u.pid := fun h ↦ huv (h.symm.trans hpid.symm)
            rw [redirectOneEdge_cid, redirectOneEdge_outPid_of_ne hne]
            exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
              hpid, name, hbind⟩
          · have hne : e₀.outPid ≠ u.pid := fun h ↦
              (List.nodup_cons.1 hpidsN).1
                (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hrp, hpid.trans h⟩))
            rw [redirectOneEdge_cid, redirectOneEdge_outPid_of_ne hne]
            exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrp)),
              hpid, name, hbind⟩
  · intro x hx; rcases List.mem_cons.1 hx with rfl | hx'
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        rfl, d₁, List.mem_cons_self ..⟩
    · rcases List.mem_cons.1 hx' with rfl | hr
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          rfl, d₂, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
      · rw [redirectEdges_eq_map] at hr
        rcases List.mem_map.1 hr with ⟨e₀, he₀, rfl⟩
        obtain ⟨p, hp, hpid, name, hbind⟩ :=
          hw.inEndpoint e₀ (hpermC.mem_iff.2 (List.mem_cons_of_mem _ he₀))
        rcases List.mem_cons.1 (hpermP.mem_iff.1 hp) with hpu' | hp'
        · subst hpu'
          rw [redirectOneEdge_cid, redirectOneEdge_inPid_of_eq hpid.symm]
          by_cases hc : (inB₂.map Prod.snd).contains e₀.cid
          · simp only [hc, ↓reduceIte]
            rcases List.mem_map.1 (List.contains_iff_mem.1 hc) with ⟨⟨n', c'⟩, hm, hcidEq⟩
            dsimp only at hcidEq; subst hcidEq
            exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, n', hm⟩
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have hm : (name, e₀.cid) ∈ inB₁ := by
              rcases List.mem_append.1 (hpin.mem_iff.1 hbind) with h1 | h2
              · exact h1
              · exact False.elim (hc (List.contains_iff_mem.2 (mem_snd_of_mem_pair h2)))
            exact ⟨_, List.mem_cons_self .., rfl, name, hm⟩
        · rcases List.mem_cons.1 hp' with hpv' | hrp
          · subst hpv'
            have hne : e₀.inPid ≠ u.pid := fun h ↦ huv (h.symm.trans hpid.symm)
            rw [redirectOneEdge_cid, redirectOneEdge_inPid_of_ne hne]
            have hm : (name, e₀.cid) ∈ restInV := by
              rcases List.mem_cons.1 (hpv.mem_iff.1 hbind) with heq | hm
              · exact False.elim (hnotCidRest e₀ he₀ (Prod.mk.inj heq).2)
              · exact hm
            exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
              hpid, name, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)⟩
          · have hne : e₀.inPid ≠ u.pid := fun h ↦
              (List.nodup_cons.1 hpidsN).1
                (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hrp, hpid.trans h⟩))
            rw [redirectOneEdge_cid, redirectOneEdge_inPid_of_ne hne]
            exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrp)),
              hpid, name, hbind⟩
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hr
    · exact (List.nodup_append.1 hinNodupFst).1
    · exact (List.nodup_append.1 hinNodupFst).2.1
    · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hV'.1, hV'.2.1⟩, hV'.2.2.1, (List.nodup_cons.1 hinV_nodup).2⟩
    · exact hw.inNamesNodup p (hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hr
    · exact (List.nodup_append.1 hinNodupSnd).1
    · exact (List.nodup_append.1 hinNodupSnd).2.1
    · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨by omega, fun hm ↦ ?_⟩, fun hm ↦ ?_, (List.nodup_cons.1 hinV_cids).2⟩
      · have hlt := (hfreshBind vNode hv).1 net.nextCid
          ((hpv.map Prod.snd).mem_iff.2 (List.mem_cons_of_mem _ hm))
        omega
      · have hlt := (hfreshBind vNode hv).1 (net.nextCid + 1)
          ((hpv.map Prod.snd).mem_iff.2 (List.mem_cons_of_mem _ hm))
        omega
    · exact hw.inCidsNodup p (hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hr
    · exact List.nodup_cons.2 ⟨hfo₁.symm ▸ hU'.2.1, (List.nodup_append.1 houtNodupFst).1⟩
    · exact List.nodup_cons.2 ⟨hfo₂.symm ▸ hU'.2.2.2.1, (List.nodup_append.1 houtNodupFst).2.1⟩
    · exact hw.outNamesNodup vNode hv
    · exact hw.outNamesNodup p (hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hr
    · refine List.nodup_cons.2 ⟨fun hm ↦ ?_, (List.nodup_append.1 houtNodupSnd).1⟩
      have hlt := (hfreshBind u hu).2 net.nextCid
        ((hpu.map Prod.snd).mem_iff.2 (List.mem_cons_of_mem _
          ((hpout.map Prod.snd).mem_iff.2
            (by rw [List.map_append]; exact List.mem_append_left _ hm))))
      omega
    · refine List.nodup_cons.2 ⟨fun hm ↦ ?_, (List.nodup_append.1 houtNodupSnd).2.1⟩
      have hlt := (hfreshBind u hu).2 (net.nextCid + 1)
        ((hpu.map Prod.snd).mem_iff.2 (List.mem_cons_of_mem _
          ((hpout.map Prod.snd).mem_iff.2
            (by rw [List.map_append]; exact List.mem_append_right _ hm))))
      omega
    · exact hw.outCidsNodup vNode hv
    · exact hw.outCidsNodup p (hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hr
    · intro a ha hb
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact hU'.1 (hfi₁ ▸ ha)
      · exact hw.inOutNamesDisjoint u hu
          ((hpin.map Prod.fst).mem_iff.2
            (by rw [List.map_append]; exact List.mem_append_left _ ha))
          ((hpu.map Prod.fst).mem_iff.2 (List.mem_cons_of_mem _
            ((hpout.map Prod.fst).mem_iff.2
              (by rw [List.map_append]; exact List.mem_append_left _ hb'))))
    · intro a ha hb
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact hU'.2.2.1 (hfi₂ ▸ ha)
      · exact hw.inOutNamesDisjoint u hu
          ((hpin.map Prod.fst).mem_iff.2
            (by rw [List.map_append]; exact List.mem_append_right _ ha))
          ((hpu.map Prod.fst).mem_iff.2 (List.mem_cons_of_mem _
            ((hpout.map Prod.fst).mem_iff.2
              (by rw [List.map_append]; exact List.mem_append_right _ hb'))))
    · intro a ha hb
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact hV'.2.2.2.1 hb
      · rcases List.mem_cons.1 ha' with rfl | ha''
        · exact hV'.2.2.2.2.1 hb
        · exact hw.inOutNamesDisjoint vNode hv
            ((hpv.map Prod.fst).mem_iff.2 (List.mem_cons_of_mem _ ha'')) hb
    · exact hw.inOutNamesDisjoint p (hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp name cid hbind; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hr
    · obtain ⟨e₀, he₀, hcid, hin₀⟩ :=
        hw.inBindSound u hu name cid (hpin.mem_iff.2 (List.mem_append_left _ hbind))
      rcases List.mem_cons.1 (hpermC.mem_iff.1 he₀) with hxe | hre
      · exact False.elim (hnotCidInU ((hxe ▸ hcid) ▸ (hpin.map Prod.snd).mem_iff.2
          (by rw [List.map_append]; exact List.mem_append_left _ (mem_snd_of_mem_pair hbind))))
      · have hnot : e₀.cid ∉ inB₂.map Prod.snd := fun hm ↦
          (List.nodup_append.1 hinNodupSnd).2.2 e₀.cid (hcid ▸ mem_snd_of_mem_pair hbind) e₀.cid
            hm rfl
        exact ⟨redirectOneEdge e₀ u.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (by rw [redirectEdges_eq_map]; exact List.mem_map.2 ⟨e₀, hre, rfl⟩)), hcid,
          (redirectOneEdge_inPid_of_not_mem hnot).trans hin₀⟩
    · obtain ⟨e₀, he₀, hcid, hin₀⟩ :=
        hw.inBindSound u hu name cid (hpin.mem_iff.2 (List.mem_append_right _ hbind))
      rcases List.mem_cons.1 (hpermC.mem_iff.1 he₀) with hxe | hre
      · exact False.elim (hnotCidInU ((hxe ▸ hcid) ▸ (hpin.map Prod.snd).mem_iff.2
          (by rw [List.map_append]; exact List.mem_append_right _ (mem_snd_of_mem_pair hbind))))
      · have hmem2 : e₀.cid ∈ inB₂.map Prod.snd := hcid ▸ mem_snd_of_mem_pair hbind
        exact ⟨redirectOneEdge e₀ u.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (by rw [redirectEdges_eq_map]; exact List.mem_map.2 ⟨e₀, hre, rfl⟩)), hcid,
          redirectOneEdge_inPid_of_eq_mem hin₀ hmem2⟩
    · rcases List.mem_cons.1 hbind with heq | hbind'
      · rcases Prod.mk.inj heq with ⟨_, rfl⟩
        exact ⟨e₁, List.mem_cons_self .., rfl, rfl⟩
      · rcases List.mem_cons.1 hbind' with heq | hm
        · rcases Prod.mk.inj heq with ⟨_, rfl⟩
          exact ⟨e₂, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, rfl⟩
        · obtain ⟨e₀, he₀, hcid, hin₀⟩ :=
            hw.inBindSound vNode hv name cid (hpv.mem_iff.2 (List.mem_cons_of_mem _ hm))
          rcases List.mem_cons.1 (hpermC.mem_iff.1 he₀) with hxe | hre
          · exact False.elim ((List.nodup_cons.1 hinV_cids).1
              ((hxe ▸ hcid) ▸ mem_snd_of_mem_pair hm))
          · have hne : e₀.inPid ≠ u.pid := fun h ↦ huv (h.symm.trans hin₀)
            exact ⟨redirectOneEdge e₀ u.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd),
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (by rw [redirectEdges_eq_map]; exact List.mem_map.2 ⟨e₀, hre, rfl⟩)), hcid,
              (redirectOneEdge_inPid_of_ne hne).trans hin₀⟩
    · have hp_orig := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      obtain ⟨e₀, he₀, hcid, hin₀⟩ := hw.inBindSound p hp_orig name cid hbind
      rcases List.mem_cons.1 (hpermC.mem_iff.1 he₀) with hxe | hre
      · exact False.elim ((List.nodup_cons.1 (List.nodup_cons.1 hpidsN).2).1
          (List.mem_map.2 ⟨p, hr, (hxe ▸ hin₀).symm.trans hin⟩))
      · have hne : e₀.inPid ≠ u.pid := fun h ↦
          (List.nodup_cons.1 hpidsN).1
            (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hr, hin₀.symm.trans h⟩))
        exact ⟨redirectOneEdge e₀ u.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (by rw [redirectEdges_eq_map]; exact List.mem_map.2 ⟨e₀, hre, rfl⟩)), hcid,
          (redirectOneEdge_inPid_of_ne hne).trans hin₀⟩
  · intro p hp name cid hbind; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hr
    · rcases List.mem_cons.1 hbind with heq | hm
      · rcases Prod.mk.inj heq with ⟨_, rfl⟩
        exact ⟨e₁, List.mem_cons_self .., rfl, rfl⟩
      · obtain ⟨e₀, he₀, hcid, hout₀⟩ := hw.outBindSound u hu name cid
          (hpu.mem_iff.2 (List.mem_cons_of_mem _ (hpout.mem_iff.2 (List.mem_append_left _ hm))))
        rcases List.mem_cons.1 (hpermC.mem_iff.1 he₀) with hxe | hre
        · exact False.elim ((List.nodup_cons.1 houtU_cids).1
            ((hxe ▸ hcid) ▸ (hpout.map Prod.snd).mem_iff.2
              (by rw [List.map_append]; exact List.mem_append_left _ (mem_snd_of_mem_pair hm))))
        · have hnot : e₀.cid ∉ outB₂.map Prod.snd := fun hm' ↦
            (List.nodup_append.1 houtNodupSnd).2.2 e₀.cid (hcid ▸ mem_snd_of_mem_pair hm) e₀.cid
              hm' rfl
          exact ⟨redirectOneEdge e₀ u.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd),
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (by rw [redirectEdges_eq_map]; exact List.mem_map.2 ⟨e₀, hre, rfl⟩)), hcid,
            (redirectOneEdge_outPid_of_not_mem hnot).trans hout₀⟩
    · rcases List.mem_cons.1 hbind with heq | hm
      · rcases Prod.mk.inj heq with ⟨_, rfl⟩
        exact ⟨e₂, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, rfl⟩
      · obtain ⟨e₀, he₀, hcid, hout₀⟩ := hw.outBindSound u hu name cid
          (hpu.mem_iff.2 (List.mem_cons_of_mem _ (hpout.mem_iff.2 (List.mem_append_right _ hm))))
        rcases List.mem_cons.1 (hpermC.mem_iff.1 he₀) with hxe | hre
        · exact False.elim ((List.nodup_cons.1 houtU_cids).1
            ((hxe ▸ hcid) ▸ (hpout.map Prod.snd).mem_iff.2
              (by rw [List.map_append]; exact List.mem_append_right _ (mem_snd_of_mem_pair hm))))
        · have hmem2 : e₀.cid ∈ outB₂.map Prod.snd := hcid ▸ mem_snd_of_mem_pair hm
          exact ⟨redirectOneEdge e₀ u.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd),
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (by rw [redirectEdges_eq_map]; exact List.mem_map.2 ⟨e₀, hre, rfl⟩)), hcid,
            redirectOneEdge_outPid_of_eq_mem hout₀ hmem2⟩
    · obtain ⟨e₀, he₀, hcid, hout₀⟩ := hw.outBindSound vNode hv name cid hbind
      rcases List.mem_cons.1 (hpermC.mem_iff.1 he₀) with hxe | hre
      · exact False.elim (hnotCidOutV ((hxe ▸ hcid) ▸ mem_snd_of_mem_pair hbind))
      · have hne : e₀.outPid ≠ u.pid := fun h ↦ huv (h.symm.trans hout₀)
        exact ⟨redirectOneEdge e₀ u.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (by rw [redirectEdges_eq_map]; exact List.mem_map.2 ⟨e₀, hre, rfl⟩)), hcid,
          (redirectOneEdge_outPid_of_ne hne).trans hout₀⟩
    · have hp_orig := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      obtain ⟨e₀, he₀, hcid, hout₀⟩ := hw.outBindSound p hp_orig name cid hbind
      rcases List.mem_cons.1 (hpermC.mem_iff.1 he₀) with hxe | hre
      · exact False.elim ((List.nodup_cons.1 hpidsN).1
          (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hr, (hxe ▸ hout₀).symm.trans hout⟩)))
      · have hne : e₀.outPid ≠ u.pid := fun h ↦
          (List.nodup_cons.1 hpidsN).1
            (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hr, hout₀.symm.trans h⟩))
        exact ⟨redirectOneEdge e₀ u.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (by rw [redirectEdges_eq_map]; exact List.mem_map.2 ⟨e₀, hre, rfl⟩)), hcid,
          (redirectOneEdge_outPid_of_ne hne).trans hout₀⟩
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hr
    · exact ⟨ΓU, henvU, hU'.2.2.2.2.1⟩
    · exact ⟨ΓU, henvU, hU'.2.2.2.2.2⟩
    · exact ⟨ΓV, henvV, hV'.2.2.2.2.2⟩
    · have hp_orig := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      obtain ⟨Γ, henv, hty⟩ := hw.nodeTyped p hp_orig
      have hPIn : resolveCtx (e₁ :: e₂ :: rChans) p.inBind = resolveCtx net.chans p.inBind := by
        apply hresNew
        intro cid hc
        refine ⟨(hfreshBind p hp_orig).1 cid hc, ?_⟩
        intro heq
        rcases List.mem_map.1 hc with ⟨⟨n, c⟩, hb, hcidEq⟩
        dsimp only at hcidEq; subst hcidEq
        obtain ⟨x, hx, hcid, hinX⟩ := hw.inBindSound p hp_orig n c hb
        have hxe := edge_eq_of_cid_eq_nodup hw.cidsNodup hx he (hcid.trans heq)
        subst x
        exact (List.nodup_cons.1 (List.nodup_cons.1 hpidsN).2).1
          (List.mem_map.2 ⟨p, hr, hinX.symm.trans hin⟩)
      have hPOut : resolveCtx (e₁ :: e₂ :: rChans) p.outBind =
          resolveCtx net.chans p.outBind := by
        apply hresNew
        intro cid hc
        refine ⟨(hfreshBind p hp_orig).2 cid hc, ?_⟩
        intro heq
        rcases List.mem_map.1 hc with ⟨⟨n, c⟩, hb, hcidEq⟩
        dsimp only at hcidEq; subst hcidEq
        obtain ⟨x, hx, hcid, houtX⟩ := hw.outBindSound p hp_orig n c hb
        have hxe := edge_eq_of_cid_eq_nodup hw.cidsNodup hx he (hcid.trans heq)
        subst x
        exact (List.nodup_cons.1 hpidsN).1
          (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hr, houtX.symm.trans hout⟩))
      exact ⟨Γ, henv, by rw [hPIn, hPOut]; exact hty⟩

end Papers.arxiv_2605_09491
