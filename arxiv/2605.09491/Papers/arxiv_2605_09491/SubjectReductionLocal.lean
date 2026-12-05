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
# Subject Reduction for Local, Communication, Call, Close, and Dualization Steps

This module proves `WellTypedNet` preservation for the ten non-splitting CaMPL transitions:
`commPut`, `commGet`, `handleProto`, `handleCoproto`, `racePut`, `raceGet`, `procCall`,
`useStored`, `closeTopBot`, and `negFlip`.

All declarations live inside `namespace Papers.arxiv_2605_09491` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_09491

private lemma not_mem_inBind_snd_of_outPid {prog : Program} {net : Network}
    (hw : WellTypedNet prog net) {u : ProcNode} {e : ChanEdge}
    (hu : u ∈ net.procs) (he : e ∈ net.chans) (hout : e.outPid = u.pid) :
    e.cid ∉ u.inBind.map Prod.snd := by
  intro hm; rcases List.mem_map.1 hm with ⟨⟨n, cid⟩, hb, hcidEq⟩
  dsimp only at hcidEq; subst hcidEq
  obtain ⟨x', hx', hcid', hin'⟩ := hw.inBindSound u hu n e.cid hb
  have hxe := edge_eq_of_cid_eq_nodup hw.cidsNodup hx' he hcid'
  subst x'; exact hw.noSelfLoop e he (hout.trans hin'.symm)

private lemma not_mem_outBind_snd_of_inPid {prog : Program} {net : Network}
    (hw : WellTypedNet prog net) {vNode : ProcNode} {e : ChanEdge}
    (hv : vNode ∈ net.procs) (he : e ∈ net.chans) (hin : e.inPid = vNode.pid) :
    e.cid ∉ vNode.outBind.map Prod.snd := by
  intro hm; rcases List.mem_map.1 hm with ⟨⟨n, cid⟩, hb, hcidEq⟩
  dsimp only at hcidEq; subst hcidEq
  obtain ⟨x', hx', hcid', hout'⟩ := hw.outBindSound vNode hv n e.cid hb
  have hxe := edge_eq_of_cid_eq_nodup hw.cidsNodup hx' he hcid'
  subst x'; exact hw.noSelfLoop e he (hout'.trans hin.symm)

private lemma comm_pair_setup {prog : Program} {net : Network}
    (hw : WellTypedNet prog net) {u vNode : ProcNode} {restProcs : List ProcNode}
    {e : ChanEdge} {restChans : List ChanEdge} {chU chV : String} {ty' : ChanType}
    (hpermP : net.procs.Perm (u :: vNode :: restProcs))
    (hpermC : net.chans.Perm (e :: restChans))
    (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hbu : (chU, e.cid) ∈ u.outBind) (hbv : (chV, e.cid) ∈ vNode.inBind) :
    ∃ ΓU ΓV restU restV,
      u ∈ net.procs ∧ vNode ∈ net.procs ∧
      EnvWellTyped prog u.env ΓU ∧
      HasType prog ΓU (resolveCtx net.chans u.inBind) (resolveCtx net.chans u.outBind) u.body ∧
      EnvWellTyped prog vNode.env ΓV ∧
      HasType prog ΓV (resolveCtx net.chans vNode.inBind)
        (resolveCtx net.chans vNode.outBind) vNode.body ∧
      chU ∉ (resolveCtx net.chans u.inBind).map Prod.fst ∧
      chV ∉ (resolveCtx net.chans vNode.outBind).map Prod.fst ∧
      e.cid ∉ u.inBind.map Prod.snd ∧
      e.cid ∉ vNode.outBind.map Prod.snd ∧
      (resolveCtx net.chans u.outBind).Perm ((chU, e.ty) :: restU) ∧
      (resolveCtx ({ e with ty := ty' } :: restChans) u.outBind).Perm ((chU, ty') :: restU) ∧
      (resolveCtx net.chans vNode.inBind).Perm ((chV, e.ty) :: restV) ∧
      (resolveCtx ({ e with ty := ty' } :: restChans) vNode.inBind).Perm ((chV, ty') :: restV) := by
  have hu : u ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_self ..)
  have hv : vNode ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have he : e ∈ net.chans := hpermC.mem_iff.2 (List.mem_cons_self ..)
  obtain ⟨ΓU, henvU, htyU⟩ := hw.nodeTyped u hu
  obtain ⟨ΓV, henvV, htyV⟩ := hw.nodeTyped vNode hv
  have hnotInU : chU ∉ (resolveCtx net.chans u.inBind).map Prod.fst := by
    rw [resolveCtx_map_fst_eq]
    exact fun h ↦ hw.inOutNamesDisjoint u hu h (mem_fst_of_mem_pair hbu)
  have hnotOutV : chV ∉ (resolveCtx net.chans vNode.outBind).map Prod.fst := by
    rw [resolveCtx_map_fst_eq]
    exact fun h ↦ hw.inOutNamesDisjoint vNode hv (mem_fst_of_mem_pair hbv) h
  obtain ⟨restU, hru1, hru2⟩ :=
    resolveCtx_update_one hpermC hw.cidsNodup (hw.outCidsNodup u hu) hbu (ty' := ty')
  obtain ⟨restV, hrv1, hrv2⟩ :=
    resolveCtx_update_one hpermC hw.cidsNodup (hw.inCidsNodup vNode hv) hbv (ty' := ty')
  exact ⟨ΓU, ΓV, restU, restV, hu, hv, henvU, htyU, henvV, htyV, hnotInU, hnotOutV,
    not_mem_inBind_snd_of_outPid hw hu he hout, not_mem_outBind_snd_of_inPid hw hv he hin,
    hru1, hru2, hrv1, hrv2⟩

private lemma not_perm_cons_of_not_mem_fst {l rest : ChanCtx} {ch : String} {t : ChanType}
    (hnot : ch ∉ l.map Prod.fst) (hp : l.Perm ((ch, t) :: rest)) : False :=
  hnot (mem_fst_of_mem_pair (hp.mem_iff.2 (List.mem_cons_self ..)))

private lemma outBind_perm_tail {prog : Program} {net : Network} (hw : WellTypedNet prog net)
    {u : ProcNode} (hu : u ∈ net.procs) {ch : String} {t₁ t₂ : ChanType}
    {rest₁ rest₂ : ChanCtx}
    (h₁ : (resolveCtx net.chans u.outBind).Perm ((ch, t₁) :: rest₁))
    (h₂ : (resolveCtx net.chans u.outBind).Perm ((ch, t₂) :: rest₂)) :
    t₁ = t₂ ∧ rest₁.Perm rest₂ :=
  perm_tail_of_nodup_fst
    (by simpa [resolveCtx_map_fst_eq] using hw.outNamesNodup u hu) h₁ h₂

private lemma inBind_perm_tail {prog : Program} {net : Network} (hw : WellTypedNet prog net)
    {vNode : ProcNode} (hv : vNode ∈ net.procs) {ch : String} {t₁ t₂ : ChanType}
    {rest₁ rest₂ : ChanCtx}
    (h₁ : (resolveCtx net.chans vNode.inBind).Perm ((ch, t₁) :: rest₁))
    (h₂ : (resolveCtx net.chans vNode.inBind).Perm ((ch, t₂) :: rest₂)) :
    t₁ = t₂ ∧ rest₁.Perm rest₂ :=
  perm_tail_of_nodup_fst
    (by simpa [resolveCtx_map_fst_eq] using hw.inNamesNodup vNode hv) h₁ h₂

/-- Subject reduction for `Step.commPut` (message passing along `Put(A | C)`). -/
theorem subject_reduction_commPut {prog : Program} {net : Network}
    (hw : WellTypedNet prog net)
    {u vNode : ProcNode} {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU chV : String} {expr : Expr} {kU : Proc} {x : String} {kV : Proc}
    {a : SeqType} {c : ChanType} {val : Val}
    (hpermP : net.procs.Perm (u :: vNode :: restProcs))
    (hpermC : net.chans.Perm (e :: restChans))
    (hety : e.ty = .put a c) (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hbu : (chU, e.cid) ∈ u.outBind) (hbv : (chV, e.cid) ∈ vNode.inBind)
    (hbuBody : u.body = .put chU expr kU) (hbvBody : vNode.body = .get chV x kV)
    (heval : evalExpr prog u.env expr = some val) :
    WellTypedNet prog
      { procs := { u with body := kU } ::
          { vNode with env := (x, val) :: vNode.env, body := kV } :: restProcs
        chans := { e with ty := c } :: restChans
        nextPid := net.nextPid
        nextCid := net.nextCid } := by
  obtain ⟨ΓU, ΓV, restU, restV, hu, hv, henvU, htyU, henvV, htyV, hnotInU, hnotOutV,
    hnotCidInU, hnotCidOutV, hru1, hru2, hrv1, hrv2⟩ :=
    comm_pair_setup hw hpermP hpermC hout hin hbu hbv (ty' := c)
  rw [hety] at hru1 hrv1
  rw [hbuBody] at htyU
  have hU' : ExprHasType prog ΓU expr a ∧
      HasType prog ΓU (resolveCtx ({ e with ty := c } :: restChans) u.inBind)
        (resolveCtx ({ e with ty := c } :: restChans) u.outBind) kU := by
    cases htyU with
    | putIn hp _ _ => exact False.elim (not_perm_cons_of_not_mem_fst hnotInU hp)
    | putOut hp hexpr hk =>
      rcases outBind_perm_tail hw hu hru1 hp with ⟨htyEq, htail⟩
      cases htyEq
      refine ⟨hexpr, ?_⟩
      rw [resolveCtx_unchanged_of_not_mem hpermC hw.cidsNodup hnotCidInU]
      exact hk.perm (List.Perm.refl _) ((List.Perm.cons _ htail.symm).trans hru2.symm)
  obtain ⟨val', heval', hvt⟩ := evalExpr_sound hw.progTyped henvU hU'.1
  rw [heval] at heval'; cases heval'
  rw [hbvBody] at htyV
  have hV' : HasType prog ((x, a) :: ΓV)
      (resolveCtx ({ e with ty := c } :: restChans) vNode.inBind)
      (resolveCtx ({ e with ty := c } :: restChans) vNode.outBind) kV := by
    cases htyV with
    | getOut hp _ => exact False.elim (not_perm_cons_of_not_mem_fst hnotOutV hp)
    | getIn hp hk =>
      rcases inBind_perm_tail hw hv hrv1 hp with ⟨htyEq, htail⟩
      cases htyEq
      rw [resolveCtx_unchanged_of_not_mem hpermC hw.cidsNodup hnotCidOutV]
      exact hk.perm ((List.Perm.cons _ htail.symm).trans hrv2.symm) (List.Perm.refl _)
  exact wellTypedNet_updateEdgeTy hw hpermP hpermC hout hin
    ⟨ΓU, henvU, hU'.2⟩ ⟨(x, a) :: ΓV, envWellTyped_cons_val henvV hvt, hV'⟩

/-- Subject reduction for `Step.commGet` (message passing along `Get(A | C)`). -/
theorem subject_reduction_commGet {prog : Program} {net : Network}
    (hw : WellTypedNet prog net)
    {u vNode : ProcNode} {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU chV : String} {expr : Expr} {kV : Proc} {x : String} {kU : Proc}
    {a : SeqType} {c : ChanType} {val : Val}
    (hpermP : net.procs.Perm (u :: vNode :: restProcs))
    (hpermC : net.chans.Perm (e :: restChans))
    (hety : e.ty = .get a c) (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hbu : (chU, e.cid) ∈ u.outBind) (hbv : (chV, e.cid) ∈ vNode.inBind)
    (hbvBody : vNode.body = .put chV expr kV) (hbuBody : u.body = .get chU x kU)
    (heval : evalExpr prog vNode.env expr = some val) :
    WellTypedNet prog
      { procs := { u with env := (x, val) :: u.env, body := kU } ::
          { vNode with body := kV } :: restProcs
        chans := { e with ty := c } :: restChans
        nextPid := net.nextPid
        nextCid := net.nextCid } := by
  obtain ⟨ΓU, ΓV, restU, restV, hu, hv, henvU, htyU, henvV, htyV, hnotInU, hnotOutV,
    hnotCidInU, hnotCidOutV, hru1, hru2, hrv1, hrv2⟩ :=
    comm_pair_setup hw hpermP hpermC hout hin hbu hbv (ty' := c)
  rw [hety] at hru1 hrv1
  rw [hbvBody] at htyV
  have hV' : ExprHasType prog ΓV expr a ∧
      HasType prog ΓV (resolveCtx ({ e with ty := c } :: restChans) vNode.inBind)
        (resolveCtx ({ e with ty := c } :: restChans) vNode.outBind) kV := by
    cases htyV with
    | putOut hp _ _ => exact False.elim (not_perm_cons_of_not_mem_fst hnotOutV hp)
    | putIn hp hexpr hk =>
      rcases inBind_perm_tail hw hv hrv1 hp with ⟨htyEq, htail⟩
      cases htyEq
      refine ⟨hexpr, ?_⟩
      rw [resolveCtx_unchanged_of_not_mem hpermC hw.cidsNodup hnotCidOutV]
      exact hk.perm ((List.Perm.cons _ htail.symm).trans hrv2.symm) (List.Perm.refl _)
  obtain ⟨val', heval', hvt⟩ := evalExpr_sound hw.progTyped henvV hV'.1
  rw [heval] at heval'; cases heval'
  rw [hbuBody] at htyU
  have hU' : HasType prog ((x, a) :: ΓU)
      (resolveCtx ({ e with ty := c } :: restChans) u.inBind)
      (resolveCtx ({ e with ty := c } :: restChans) u.outBind) kU := by
    cases htyU with
    | getIn hp _ => exact False.elim (not_perm_cons_of_not_mem_fst hnotInU hp)
    | getOut hp hk =>
      rcases outBind_perm_tail hw hu hru1 hp with ⟨htyEq, htail⟩
      cases htyEq
      rw [resolveCtx_unchanged_of_not_mem hpermC hw.cidsNodup hnotCidInU]
      exact hk.perm (List.Perm.refl _) ((List.Perm.cons _ htail.symm).trans hru2.symm)
  exact wellTypedNet_updateEdgeTy hw hpermP hpermC hout hin
    ⟨(x, a) :: ΓU, envWellTyped_cons_val henvU hvt, hU'⟩ ⟨ΓV, henvV, hV'.2⟩

/-- Subject reduction for `Step.handleProto` (protocol handle passing `+ → -`). -/
theorem subject_reduction_handleProto {prog : Program} {net : Network}
    (hw : WellTypedNet prog net)
    {u vNode : ProcNode} {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU chV h : String} {kU kV : Proc} {branches : List (String × Proc)}
    {name : String} {a : SeqType} {nextTy : ChanType}
    (hpermP : net.procs.Perm (u :: vNode :: restProcs))
    (hpermC : net.chans.Perm (e :: restChans))
    (hety : e.ty = .protocol name a) (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hbu : (chU, e.cid) ∈ u.outBind) (hbv : (chV, e.cid) ∈ vNode.inBind)
    (hbuBody : u.body = .hput chU h kU) (hbvBody : vNode.body = .hcase chV branches)
    (hlook : prog.protos.lookupHandle .protocol name a h = some nextTy)
    (hbrLook : assocLookup branches h = some kV) :
    WellTypedNet prog
      { procs := { u with body := kU } :: { vNode with body := kV } :: restProcs
        chans := { e with ty := nextTy } :: restChans
        nextPid := net.nextPid
        nextCid := net.nextCid } := by
  obtain ⟨ΓU, ΓV, restU, restV, hu, hv, henvU, htyU, henvV, htyV, hnotInU, hnotOutV,
    hnotCidInU, hnotCidOutV, hru1, hru2, hrv1, hrv2⟩ :=
    comm_pair_setup hw hpermP hpermC hout hin hbu hbv (ty' := nextTy)
  rw [hety] at hru1 hrv1
  rw [hbuBody] at htyU
  have hU' : HasType prog ΓU (resolveCtx ({ e with ty := nextTy } :: restChans) u.inBind)
      (resolveCtx ({ e with ty := nextTy } :: restChans) u.outBind) kU := by
    cases htyU with
    | hputCoproto hp _ _ => exact False.elim (not_perm_cons_of_not_mem_fst hnotInU hp)
    | hputProto hp hlook' hk =>
      rcases outBind_perm_tail hw hu hru1 hp with ⟨htyEq, htail⟩
      cases htyEq
      rw [hlook] at hlook'; cases hlook'
      rw [resolveCtx_unchanged_of_not_mem hpermC hw.cidsNodup hnotCidInU]
      exact hk.perm (List.Perm.refl _) ((List.Perm.cons _ htail.symm).trans hru2.symm)
  rw [hbvBody] at htyV
  have hV' : HasType prog ΓV (resolveCtx ({ e with ty := nextTy } :: restChans) vNode.inBind)
      (resolveCtx ({ e with ty := nextTy } :: restChans) vNode.outBind) kV := by
    cases htyV with
    | hcaseCoproto hp _ _ _ =>
      exact False.elim (hnotOutV (mem_fst_of_mem_pair (hp.mem_iff.2 (List.mem_cons_self ..))))
    | hcaseProto hp hbr _hsome hbodies =>
      rename_i pbs
      have hnodupV : ((resolveCtx net.chans vNode.inBind).map Prod.fst).Nodup := by
        simpa [resolveCtx_map_fst_eq] using hw.inNamesNodup vNode hv
      rcases perm_tail_of_nodup_fst hnodupV hrv1 hp with ⟨htyEq, htail⟩
      cases htyEq
      rw [ProtoEnv.lookupHandle_of_lookupBranches hbr] at hlook
      have hmemPbs : (h, nextTy) ∈ pbs := by
        simp only [Option.map_eq_some_iff] at hlook
        rcases hlook with ⟨⟨k', v'⟩, hf, rfl⟩
        have hpred := List.find?_some hf
        have hk' : k' = h := beq_iff_eq.1 hpred
        exact hk' ▸ List.mem_of_find?_eq_some hf
      rw [resolveCtx_unchanged_of_not_mem hpermC hw.cidsNodup hnotCidOutV]
      exact (hbodies h nextTy kV hmemPbs hbrLook).perm
        ((List.Perm.cons _ htail.symm).trans hrv2.symm) (List.Perm.refl _)
  exact wellTypedNet_updateEdgeTy hw hpermP hpermC hout hin ⟨ΓU, henvU, hU'⟩ ⟨ΓV, henvV, hV'⟩

/-- Subject reduction for `Step.handleCoproto` (coprotocol handle passing `- → +`). -/
theorem subject_reduction_handleCoproto {prog : Program} {net : Network}
    (hw : WellTypedNet prog net)
    {u vNode : ProcNode} {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU chV h : String} {kU kV : Proc} {branches : List (String × Proc)}
    {name : String} {a : SeqType} {nextTy : ChanType}
    (hpermP : net.procs.Perm (u :: vNode :: restProcs))
    (hpermC : net.chans.Perm (e :: restChans))
    (hety : e.ty = .coprotocol name a) (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hbu : (chU, e.cid) ∈ u.outBind) (hbv : (chV, e.cid) ∈ vNode.inBind)
    (hbvBody : vNode.body = .hput chV h kV) (hbuBody : u.body = .hcase chU branches)
    (hlook : prog.protos.lookupHandle .coprotocol name a h = some nextTy)
    (hbrLook : assocLookup branches h = some kU) :
    WellTypedNet prog
      { procs := { u with body := kU } :: { vNode with body := kV } :: restProcs
        chans := { e with ty := nextTy } :: restChans
        nextPid := net.nextPid
        nextCid := net.nextCid } := by
  obtain ⟨ΓU, ΓV, restU, restV, hu, hv, henvU, htyU, henvV, htyV, hnotInU, hnotOutV,
    hnotCidInU, hnotCidOutV, hru1, hru2, hrv1, hrv2⟩ :=
    comm_pair_setup hw hpermP hpermC hout hin hbu hbv (ty' := nextTy)
  rw [hety] at hru1 hrv1
  rw [hbvBody] at htyV
  have hV' : HasType prog ΓV (resolveCtx ({ e with ty := nextTy } :: restChans) vNode.inBind)
      (resolveCtx ({ e with ty := nextTy } :: restChans) vNode.outBind) kV := by
    cases htyV with
    | hputProto hp _ _ =>
      exact False.elim (hnotOutV (mem_fst_of_mem_pair (hp.mem_iff.2 (List.mem_cons_self ..))))
    | hputCoproto hp hlook' hk =>
      have hnodupV : ((resolveCtx net.chans vNode.inBind).map Prod.fst).Nodup := by
        simpa [resolveCtx_map_fst_eq] using hw.inNamesNodup vNode hv
      rcases perm_tail_of_nodup_fst hnodupV hrv1 hp with ⟨htyEq, htail⟩
      cases htyEq
      rw [hlook] at hlook'; cases hlook'
      rw [resolveCtx_unchanged_of_not_mem hpermC hw.cidsNodup hnotCidOutV]
      exact hk.perm ((List.Perm.cons _ htail.symm).trans hrv2.symm) (List.Perm.refl _)
  rw [hbuBody] at htyU
  have hU' : HasType prog ΓU (resolveCtx ({ e with ty := nextTy } :: restChans) u.inBind)
      (resolveCtx ({ e with ty := nextTy } :: restChans) u.outBind) kU := by
    cases htyU with
    | hcaseProto hp _ _ _ =>
      exact False.elim (hnotInU (mem_fst_of_mem_pair (hp.mem_iff.2 (List.mem_cons_self ..))))
    | hcaseCoproto hp hbr _hsome hbodies =>
      rename_i pbs
      have hnodupU : ((resolveCtx net.chans u.outBind).map Prod.fst).Nodup := by
        simpa [resolveCtx_map_fst_eq] using hw.outNamesNodup u hu
      rcases perm_tail_of_nodup_fst hnodupU hru1 hp with ⟨htyEq, htail⟩
      cases htyEq
      rw [ProtoEnv.lookupHandle_of_lookupBranches hbr] at hlook
      have hmemPbs : (h, nextTy) ∈ pbs := by
        simp only [Option.map_eq_some_iff] at hlook
        rcases hlook with ⟨⟨k', v'⟩, hf, rfl⟩
        have hpred := List.find?_some hf
        have hk' : k' = h := beq_iff_eq.1 hpred
        exact hk' ▸ List.mem_of_find?_eq_some hf
      rw [resolveCtx_unchanged_of_not_mem hpermC hw.cidsNodup hnotCidInU]
      exact (hbodies h nextTy kU hmemPbs hbrLook).perm (List.Perm.refl _)
        ((List.Perm.cons _ htail.symm).trans hru2.symm)
  exact wellTypedNet_updateEdgeTy hw hpermP hpermC hout hin ⟨ΓU, henvU, hU'⟩ ⟨ΓV, henvV, hV'⟩

/-- Subject reduction for `Step.racePut` (input-side `race` selection on `Put`). -/
theorem subject_reduction_racePut {prog : Program} {net : Network}
    (hw : WellTypedNet prog net)
    {u vNode : ProcNode} {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chV : String} {branches : List (String × Proc)} {chosen : Proc}
    (hpermP : net.procs.Perm (u :: vNode :: restProcs))
    (hpermC : net.chans.Perm (e :: restChans))
    (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hbvBody : vNode.body = .race branches) (hmem : (chV, chosen) ∈ branches) :
    WellTypedNet prog
      { procs := u :: { vNode with body := chosen } :: restProcs
        chans := e :: restChans
        nextPid := net.nextPid
        nextCid := net.nextCid } := by
  have hu : u ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_self ..)
  have hv : vNode ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨ΓU, henvU, htyU⟩ := hw.nodeTyped u hu
  obtain ⟨ΓV, henvV, htyV⟩ := hw.nodeTyped vNode hv
  have hchansEq : ∀ b, resolveCtx (e :: restChans) b = resolveCtx net.chans b := fun b ↦
    resolveCtx_congr (fun p _ ↦ (lookupChanTy_perm hpermC hw.cidsNodup p.2).symm)
  rw [hbvBody] at htyV
  have hchosen : HasType prog ΓV (resolveCtx net.chans vNode.inBind)
      (resolveCtx net.chans vNode.outBind) chosen := by
    cases htyV with
    | race _ _ hbodies => exact hbodies chV chosen hmem
  exact wellTypedNet_updateEdgeTy hw hpermP hpermC hout hin (ty' := e.ty)
    (envU' := u.env) (envV' := vNode.env) (bodyU' := u.body) (bodyV' := chosen)
    ⟨ΓU, henvU, by simpa [hchansEq] using htyU⟩
    ⟨ΓV, henvV, by simpa [hchansEq] using hchosen⟩

/-- Subject reduction for `Step.raceGet` (output-side `race` selection on `Get`). -/
theorem subject_reduction_raceGet {prog : Program} {net : Network}
    (hw : WellTypedNet prog net)
    {u vNode : ProcNode} {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU : String} {branches : List (String × Proc)} {chosen : Proc}
    (hpermP : net.procs.Perm (u :: vNode :: restProcs))
    (hpermC : net.chans.Perm (e :: restChans))
    (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hbuBody : u.body = .race branches) (hmem : (chU, chosen) ∈ branches) :
    WellTypedNet prog
      { procs := { u with body := chosen } :: vNode :: restProcs
        chans := e :: restChans
        nextPid := net.nextPid
        nextCid := net.nextCid } := by
  have hu : u ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_self ..)
  have hv : vNode ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨ΓU, henvU, htyU⟩ := hw.nodeTyped u hu
  obtain ⟨ΓV, henvV, htyV⟩ := hw.nodeTyped vNode hv
  have hchansEq : ∀ b, resolveCtx (e :: restChans) b = resolveCtx net.chans b := fun b ↦
    resolveCtx_congr (fun p _ ↦ (lookupChanTy_perm hpermC hw.cidsNodup p.2).symm)
  rw [hbuBody] at htyU
  have hchosen : HasType prog ΓU (resolveCtx net.chans u.inBind)
      (resolveCtx net.chans u.outBind) chosen := by
    cases htyU with
    | race _ _ hbodies => exact hbodies chU chosen hmem
  exact wellTypedNet_updateEdgeTy hw hpermP hpermC hout hin (ty' := e.ty)
    (envU' := u.env) (envV' := vNode.env) (bodyU' := chosen) (bodyV' := vNode.body)
    ⟨ΓU, henvU, by simpa [hchansEq] using hchosen⟩
    ⟨ΓV, henvV, by simpa [hchansEq] using htyV⟩

/-- Subject reduction for `Step.procCall` (named process invocation). -/
theorem subject_reduction_procCall {prog : Program} {net : Network}
    (hw : WellTypedNet prog net)
    {u : ProcNode} {restProcs : List ProcNode} {fname : String} {d : ProcDef}
    {args : List Expr} {ins outs : List String} {vs : List Val}
    {newInBinds newOutBinds : List (String × ℕ)}
    (hpermP : net.procs.Perm (u :: restProcs))
    (hbu : u.body = .call fname args ins outs)
    (hlook : prog.lookupProc fname = some d)
    (heval : evalExprs prog u.env args = some vs)
    (hlenVs : vs.length = d.sig.vars.length)
    (hrebIn : RebindChannels u.inBind ins (d.sig.ins.map Prod.fst) newInBinds)
    (hrebOut : RebindChannels u.outBind outs (d.sig.outs.map Prod.fst) newOutBinds) :
    WellTypedNet prog
      { procs :=
          { pid := u.pid
            env := (d.sig.vars.map Prod.fst).zip vs
            inBind := newInBinds
            outBind := newOutBinds
            body := d.body } :: restProcs
        chans := net.chans
        nextPid := net.nextPid
        nextCid := net.nextCid } := by
  have hu : u ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_self ..)
  obtain ⟨Γ, henv, hty⟩ := hw.nodeTyped u hu
  rw [hbu] at hty
  cases hty with
  | call hlook' hargs hli hlo hpi hpo =>
    rw [hlook] at hlook'; cases hlook'
    have hd := hw.progTyped d (Program.mem_of_lookupProc hlook)
    exact wellTypedNet_callOrUse hw hpermP henv hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2
      hargs heval hlenVs hli hlo hpi hpo hrebIn hrebOut

/-- Subject reduction for `Step.useStored` (higher-order `use` invocation). -/
theorem subject_reduction_useStored {prog : Program} {net : Network}
    (hw : WellTypedNet prog net)
    {u : ProcNode} {restProcs : List ProcNode} {procExpr : Expr} {sig : ProcSig} {body : Proc}
    {args : List Expr} {ins outs : List String} {vs : List Val}
    {newInBinds newOutBinds : List (String × ℕ)}
    (hpermP : net.procs.Perm (u :: restProcs))
    (hbu : u.body = .use procExpr args ins outs)
    (hevalP : evalExpr prog u.env procExpr = some (.vProc sig body))
    (hevalA : evalExprs prog u.env args = some vs)
    (hlenVs : vs.length = sig.vars.length)
    (hrebIn : RebindChannels u.inBind ins (sig.ins.map Prod.fst) newInBinds)
    (hrebOut : RebindChannels u.outBind outs (sig.outs.map Prod.fst) newOutBinds) :
    WellTypedNet prog
      { procs :=
          { pid := u.pid
            env := (sig.vars.map Prod.fst).zip vs
            inBind := newInBinds
            outBind := newOutBinds
            body := body } :: restProcs
        chans := net.chans
        nextPid := net.nextPid
        nextCid := net.nextCid } := by
  have hu : u ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_self ..)
  obtain ⟨Γ, henv, hty⟩ := hw.nodeTyped u hu
  rw [hbu] at hty
  cases hty with
  | use hexpr hargs hli hlo hpi hpo =>
    obtain ⟨v, hv, hvt⟩ := evalExpr_sound hw.progTyped henv hexpr
    rw [hevalP] at hv; cases hv
    cases hvt with
    | vProc h1 h2 h3 h4 h5 =>
      exact wellTypedNet_callOrUse hw hpermP henv h1 h2 h3 h4 h5
        hargs hevalA hlenVs (by simpa using hli) (by simpa using hlo) hpi hpo hrebIn hrebOut

/-- Subject reduction for `Step.closeTopBot` (`close`/`halt` on `TopBot`). -/
theorem subject_reduction_closeTopBot {prog : Program} {net : Network}
    (hw : WellTypedNet prog net)
    {u vNode : ProcNode} {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU chV : String} {restOutU restInV : List (String × ℕ)} {optKU optKV : Option Proc}
    (hpermP : net.procs.Perm (u :: vNode :: restProcs))
    (hpermC : net.chans.Perm (e :: restChans))
    (hety : e.ty = .topBot) (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hpu : u.outBind.Perm ((chU, e.cid) :: restOutU))
    (hpv : vNode.inBind.Perm ((chV, e.cid) :: restInV))
    (hactU : closeAction u.body chU = some optKU)
    (hactV : closeAction vNode.body chV = some optKV)
    (hnilU : optKU = none → u.inBind = [] ∧ restOutU = [])
    (hnilV : optKV = none → restInV = [] ∧ vNode.outBind = []) :
    WellTypedNet prog
      { procs :=
          (match optKU with
            | some kU => [{ u with outBind := restOutU, body := kU }]
            | none => []) ++
          (match optKV with
            | some kV => [{ vNode with inBind := restInV, body := kV }]
            | none => []) ++ restProcs
        chans := restChans
        nextPid := net.nextPid
        nextCid := net.nextCid } := by
  have hu : u ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_self ..)
  have hv : vNode ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have he : e ∈ net.chans := hpermC.mem_iff.2 (List.mem_cons_self ..)
  have hpidsN : (u.pid :: vNode.pid :: restProcs.map ProcNode.pid).Nodup := by
    simpa [List.map_cons] using (hpermP.map ProcNode.pid).nodup_iff.1 hw.pidsNodup
  have hcidsN : (e.cid :: restChans.map ChanEdge.cid).Nodup := by
    simpa [List.map_cons] using (hpermC.map ChanEdge.cid).nodup_iff.1 hw.cidsNodup
  have hnotCidRest : ∀ x ∈ restChans, x.cid ≠ e.cid := fun x hx heq ↦
    (List.nodup_cons.1 hcidsN).1 (heq ▸ List.mem_map.2 ⟨x, hx, rfl⟩)
  have hresRest : ∀ b : List (String × ℕ), e.cid ∉ b.map Prod.snd →
      resolveCtx restChans b = resolveCtx net.chans b := by
    intro b hb
    apply resolveCtx_congr
    rintro ⟨n, cid⟩ hm
    dsimp only
    have hne : e.cid ≠ cid := fun heq ↦ hb (heq ▸ mem_snd_of_mem_pair hm)
    rw [lookupChanTy_perm hpermC hw.cidsNodup, lookupChanTy_cons_ne _ hne]
  let listU : List ProcNode := match optKU with
    | some kU => [{ u with outBind := restOutU, body := kU }]
    | none => []
  let listV : List ProcNode := match optKV with
    | some kV => [{ vNode with inBind := restInV, body := kV }]
    | none => []
  have hpidsNodup' : (((listU ++ listV) ++ restProcs).map ProcNode.pid).Nodup := by
    cases optKU <;> cases optKV
    · exact (List.nodup_cons.1 (List.nodup_cons.1 hpidsN).2).2
    · exact (List.nodup_cons.1 hpidsN).2
    · simp only [listU, listV, List.append_nil, List.singleton_append, List.map_cons,
        List.nodup_cons]
      exact ⟨fun hm ↦ (List.nodup_cons.1 hpidsN).1 (List.mem_cons_of_mem _ hm),
        (List.nodup_cons.1 (List.nodup_cons.1 hpidsN).2).2⟩
    · simpa [listU, listV] using hpidsN
  let net' : Network :=
    { procs := (listU ++ listV) ++ restProcs
      chans := restChans
      nextPid := net.nextPid
      nextCid := net.nextCid }
  have hle : net'.commGraph ≤ net.commGraph := by
    intro a b hadj
    rw [Network.commGraph_adj_iff] at hadj ⊢
    rcases hadj with ⟨hne, x, hx, hdir⟩
    exact ⟨hne, x, hpermC.mem_iff.2 (List.mem_cons_of_mem _ hx), hdir⟩
  have houtU_nodup : (((chU, e.cid) :: restOutU).map Prod.fst).Nodup := by
    simpa [List.map_cons] using (hpu.map Prod.fst).nodup_iff.1 (hw.outNamesNodup u hu)
  have houtU_cids : (((chU, e.cid) :: restOutU).map Prod.snd).Nodup := by
    simpa [List.map_cons] using (hpu.map Prod.snd).nodup_iff.1 (hw.outCidsNodup u hu)
  have hinV_nodup : (((chV, e.cid) :: restInV).map Prod.fst).Nodup := by
    simpa [List.map_cons] using (hpv.map Prod.fst).nodup_iff.1 (hw.inNamesNodup vNode hv)
  have hinV_cids : (((chV, e.cid) :: restInV).map Prod.snd).Nodup := by
    simpa [List.map_cons] using (hpv.map Prod.snd).nodup_iff.1 (hw.inCidsNodup vNode hv)
  have hnotCidInU : e.cid ∉ u.inBind.map Prod.snd := not_mem_inBind_snd_of_outPid hw hu he hout
  have hnotCidOutV : e.cid ∉ vNode.outBind.map Prod.snd := not_mem_outBind_snd_of_inPid hw hv he hin
  refine
    { progTyped := hw.progTyped
      pidsNodup := hpidsNodup'
      cidsNodup := (List.nodup_cons.1 hcidsN).2
      pidsLt := ?_
      cidsLt := fun x hx ↦ hw.cidsLt x (hpermC.mem_iff.2 (List.mem_cons_of_mem _ hx))
      noSelfLoop := fun x hx ↦ hw.noSelfLoop x (hpermC.mem_iff.2 (List.mem_cons_of_mem _ hx))
      noParallel := fun e₁ h₁ e₂ h₂ ↦
        hw.noParallel e₁ (hpermC.mem_iff.2 (List.mem_cons_of_mem _ h₁))
          e₂ (hpermC.mem_iff.2 (List.mem_cons_of_mem _ h₂))
      acyclic := isAcyclic_of_le hle hw.acyclic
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
  · intro p hp
    simp only [List.mem_append] at hp
    rcases hp with (h1 | h2) | hr
    · cases optKU with
      | none => simp at h1
      | some kU => simp only [List.mem_singleton] at h1; subst h1; exact hw.pidsLt u hu
    · cases optKV with
      | none => simp at h2
      | some kV => simp only [List.mem_singleton] at h2; subst h2; exact hw.pidsLt vNode hv
    · exact hw.pidsLt p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro x hx
    obtain ⟨p, hp, hpid, name, hbind⟩ :=
      hw.outEndpoint x (hpermC.mem_iff.2 (List.mem_cons_of_mem _ hx))
    rcases List.mem_cons.1 (hpermP.mem_iff.1 hp) with hpu' | hp'
    · subst hpu'
      cases optKU with
      | none =>
        rcases hnilU rfl with ⟨_, hrestNil⟩
        have hm := hpu.mem_iff.1 hbind
        rw [hrestNil] at hm
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        exact False.elim (hnotCidRest x hx hm.2)
      | some kU =>
        have hm : (name, x.cid) ∈ restOutU := by
          rcases List.mem_cons.1 (hpu.mem_iff.1 hbind) with heq | hr
          · exact False.elim (hnotCidRest x hx (Prod.mk.inj heq).2)
          · exact hr
        exact ⟨{ p with outBind := restOutU, body := kU }, by simp, hpid, name, hm⟩
    · rcases List.mem_cons.1 hp' with hpv' | hr
      · subst hpv'
        cases optKV with
        | none =>
          rcases hnilV rfl with ⟨_, houtNil⟩
          rw [houtNil] at hbind; cases hbind
        | some kV =>
          exact ⟨{ p with inBind := restInV, body := kV }, by simp, hpid, name, hbind⟩
      · exact ⟨p, List.mem_append_right _ hr, hpid, name, hbind⟩
  · intro x hx
    obtain ⟨p, hp, hpid, name, hbind⟩ :=
      hw.inEndpoint x (hpermC.mem_iff.2 (List.mem_cons_of_mem _ hx))
    rcases List.mem_cons.1 (hpermP.mem_iff.1 hp) with hpu' | hp'
    · subst hpu'
      cases optKU with
      | none =>
        rcases hnilU rfl with ⟨hinNil, _⟩
        rw [hinNil] at hbind; cases hbind
      | some kU =>
        exact ⟨{ p with outBind := restOutU, body := kU }, by simp, hpid, name, hbind⟩
    · rcases List.mem_cons.1 hp' with hpv' | hr
      · subst hpv'
        cases optKV with
        | none =>
          rcases hnilV rfl with ⟨hrestNil, _⟩
          have hm := hpv.mem_iff.1 hbind
          rw [hrestNil] at hm
          simp only [List.mem_singleton, Prod.mk.injEq] at hm
          exact False.elim (hnotCidRest x hx hm.2)
        | some kV =>
          have hm : (name, x.cid) ∈ restInV := by
            rcases List.mem_cons.1 (hpv.mem_iff.1 hbind) with heq | hr
            · exact False.elim (hnotCidRest x hx (Prod.mk.inj heq).2)
            · exact hr
          exact ⟨{ p with inBind := restInV, body := kV }, by simp, hpid, name, hm⟩
      · exact ⟨p, List.mem_append_right _ hr, hpid, name, hbind⟩
  · intro p hp
    simp only [List.mem_append] at hp
    rcases hp with (h1 | h2) | hr
    · cases optKU with
      | none => simp at h1
      | some kU =>
        simp only [List.mem_singleton] at h1; subst h1
        exact hw.inNamesNodup u hu
    · cases optKV with
      | none => simp at h2
      | some kV =>
        simp only [List.mem_singleton] at h2; subst h2
        exact (List.nodup_cons.1 hinV_nodup).2
    · exact hw.inNamesNodup p
        (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp
    simp only [List.mem_append] at hp
    rcases hp with (h1 | h2) | hr
    · cases optKU with
      | none => simp at h1
      | some kU =>
        simp only [List.mem_singleton] at h1; subst h1
        exact hw.inCidsNodup u hu
    · cases optKV with
      | none => simp at h2
      | some kV =>
        simp only [List.mem_singleton] at h2; subst h2
        exact (List.nodup_cons.1 hinV_cids).2
    · exact hw.inCidsNodup p
        (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp
    simp only [List.mem_append] at hp
    rcases hp with (h1 | h2) | hr
    · cases optKU with
      | none => simp at h1
      | some kU =>
        simp only [List.mem_singleton] at h1; subst h1
        exact (List.nodup_cons.1 houtU_nodup).2
    · cases optKV with
      | none => simp at h2
      | some kV =>
        simp only [List.mem_singleton] at h2; subst h2
        exact hw.outNamesNodup vNode hv
    · exact hw.outNamesNodup p
        (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp
    simp only [List.mem_append] at hp
    rcases hp with (h1 | h2) | hr
    · cases optKU with
      | none => simp at h1
      | some kU =>
        simp only [List.mem_singleton] at h1; subst h1
        exact (List.nodup_cons.1 houtU_cids).2
    · cases optKV with
      | none => simp at h2
      | some kV =>
        simp only [List.mem_singleton] at h2; subst h2
        exact hw.outCidsNodup vNode hv
    · exact hw.outCidsNodup p
        (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp
    simp only [List.mem_append] at hp
    rcases hp with (h1 | h2) | hr
    · cases optKU with
      | none => simp at h1
      | some kU =>
        simp only [List.mem_singleton] at h1; subst h1
        intro a ha hb
        exact hw.inOutNamesDisjoint u hu ha
          ((hpu.map Prod.fst).mem_iff.2 (List.mem_cons_of_mem _ hb))
    · cases optKV with
      | none => simp at h2
      | some kV =>
        simp only [List.mem_singleton] at h2; subst h2
        intro a ha hb
        exact hw.inOutNamesDisjoint vNode hv
          ((hpv.map Prod.fst).mem_iff.2 (List.mem_cons_of_mem _ ha)) hb
    · exact hw.inOutNamesDisjoint p
        (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp name cid hbind
    simp only [List.mem_append] at hp
    rcases hp with (h1 | h2) | hr
    · cases optKU with
      | none => simp at h1
      | some kU =>
        simp only [List.mem_singleton] at h1; subst h1
        obtain ⟨x, hx, hcid, hinX⟩ := hw.inBindSound u hu name cid hbind
        rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hrx
        · exact False.elim (hnotCidInU ((hxe ▸ hcid) ▸ mem_snd_of_mem_pair hbind))
        · exact ⟨x, hrx, hcid, hinX⟩
    · cases optKV with
      | none => simp at h2
      | some kV =>
        simp only [List.mem_singleton] at h2; subst h2
        obtain ⟨x, hx, hcid, hinX⟩ := hw.inBindSound vNode hv name cid
          (hpv.mem_iff.2 (List.mem_cons_of_mem _ hbind))
        rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hrx
        · exact False.elim ((List.nodup_cons.1 hinV_cids).1
            ((hxe ▸ hcid) ▸ mem_snd_of_mem_pair hbind))
        · exact ⟨x, hrx, hcid, hinX⟩
    · have hp_orig := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      obtain ⟨x, hx, hcid, hinX⟩ := hw.inBindSound p hp_orig name cid hbind
      rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hrx
      · exact False.elim ((List.nodup_cons.1 (List.nodup_cons.1 hpidsN).2).1
          (List.mem_map.2 ⟨p, hr, (hxe ▸ hinX).symm.trans hin⟩))
      · exact ⟨x, hrx, hcid, hinX⟩
  · intro p hp name cid hbind
    simp only [List.mem_append] at hp
    rcases hp with (h1 | h2) | hr
    · cases optKU with
      | none => simp at h1
      | some kU =>
        simp only [List.mem_singleton] at h1; subst h1
        obtain ⟨x, hx, hcid, houtX⟩ := hw.outBindSound u hu name cid
          (hpu.mem_iff.2 (List.mem_cons_of_mem _ hbind))
        rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hrx
        · exact False.elim ((List.nodup_cons.1 houtU_cids).1
            ((hxe ▸ hcid) ▸ mem_snd_of_mem_pair hbind))
        · exact ⟨x, hrx, hcid, houtX⟩
    · cases optKV with
      | none => simp at h2
      | some kV =>
        simp only [List.mem_singleton] at h2; subst h2
        obtain ⟨x, hx, hcid, houtX⟩ := hw.outBindSound vNode hv name cid hbind
        rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hrx
        · exact False.elim (hnotCidOutV ((hxe ▸ hcid) ▸ mem_snd_of_mem_pair hbind))
        · exact ⟨x, hrx, hcid, houtX⟩
    · have hp_orig := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      obtain ⟨x, hx, hcid, houtX⟩ := hw.outBindSound p hp_orig name cid hbind
      rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hrx
      · exact False.elim ((List.nodup_cons.1 hpidsN).1
          (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hr, (hxe ▸ houtX).symm.trans hout⟩)))
      · exact ⟨x, hrx, hcid, houtX⟩
  · intro p hp
    simp only [List.mem_append] at hp
    rcases hp with (h1 | h2) | hr
    · cases optKU with
      | none => simp at h1
      | some kU =>
        simp only [List.mem_singleton] at h1; subst h1
        have hbu := closeAction_some_eq_close hactU
        obtain ⟨Γ, henv, hty⟩ := hw.nodeTyped u hu
        rw [hbu] at hty
        have hnotInU : chU ∉ (resolveCtx net.chans u.inBind).map Prod.fst := by
          rw [resolveCtx_map_fst_eq]
          exact fun h ↦ hw.inOutNamesDisjoint u hu h
            (mem_fst_of_mem_pair (hpu.mem_iff.2 (List.mem_cons_self ..)))
        cases hty with
        | closeIn hp' _ =>
          exact False.elim (hnotInU (mem_fst_of_mem_pair (hp'.mem_iff.2 (List.mem_cons_self ..))))
        | closeOut hp' hk =>
          have hnodupU : ((resolveCtx net.chans u.outBind).map Prod.fst).Nodup := by
            simpa [resolveCtx_map_fst_eq] using hw.outNamesNodup u hu
          have hru1 : (resolveCtx net.chans u.outBind).Perm
              ((chU, .topBot) :: resolveCtx net.chans restOutU) := by
            have h := resolveCtx_perm_binds (chans := net.chans) hpu
            simpa [resolveCtx_cons, lookupChanTy_eq_of_mem_nodup hw.cidsNodup he, hety] using h
          rcases perm_tail_of_nodup_fst hnodupU hru1 hp' with ⟨_, htail⟩
          refine ⟨Γ, henv, ?_⟩
          rw [hresRest u.inBind hnotCidInU, hresRest restOutU (List.nodup_cons.1 houtU_cids).1]
          exact hk.perm (List.Perm.refl _) htail.symm
    · cases optKV with
      | none => simp at h2
      | some kV =>
        simp only [List.mem_singleton] at h2; subst h2
        have hbv := closeAction_some_eq_close hactV
        obtain ⟨Γ, henv, hty⟩ := hw.nodeTyped vNode hv
        rw [hbv] at hty
        have hnotOutV : chV ∉ (resolveCtx net.chans vNode.outBind).map Prod.fst := by
          rw [resolveCtx_map_fst_eq]
          exact fun h ↦ hw.inOutNamesDisjoint vNode hv
            (mem_fst_of_mem_pair (hpv.mem_iff.2 (List.mem_cons_self ..))) h
        cases hty with
        | closeOut hp' _ =>
          exact False.elim (hnotOutV (mem_fst_of_mem_pair (hp'.mem_iff.2 (List.mem_cons_self ..))))
        | closeIn hp' hk =>
          have hnodupV : ((resolveCtx net.chans vNode.inBind).map Prod.fst).Nodup := by
            simpa [resolveCtx_map_fst_eq] using hw.inNamesNodup vNode hv
          have hrv1 : (resolveCtx net.chans vNode.inBind).Perm
              ((chV, .topBot) :: resolveCtx net.chans restInV) := by
            have h := resolveCtx_perm_binds (chans := net.chans) hpv
            simpa [resolveCtx_cons, lookupChanTy_eq_of_mem_nodup hw.cidsNodup he, hety] using h
          rcases perm_tail_of_nodup_fst hnodupV hrv1 hp' with ⟨_, htail⟩
          refine ⟨Γ, henv, ?_⟩
          rw [hresRest restInV (List.nodup_cons.1 hinV_cids).1,
            hresRest vNode.outBind hnotCidOutV]
          exact hk.perm htail.symm (List.Perm.refl _)
    · have hp_orig := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      obtain ⟨Γ, henv, hty⟩ := hw.nodeTyped p hp_orig
      have hnotIn : e.cid ∉ p.inBind.map Prod.snd := by
        intro hm; rcases List.mem_map.1 hm with ⟨⟨n, cid⟩, hb, hcidEq⟩
        dsimp only at hcidEq; subst hcidEq
        obtain ⟨x, hx, hcid, hinX⟩ := hw.inBindSound p hp_orig n e.cid hb
        have hxe := edge_eq_of_cid_eq_nodup hw.cidsNodup hx he hcid
        subst x
        exact (List.nodup_cons.1 (List.nodup_cons.1 hpidsN).2).1
          (List.mem_map.2 ⟨p, hr, hinX.symm.trans hin⟩)
      have hnotOut : e.cid ∉ p.outBind.map Prod.snd := by
        intro hm; rcases List.mem_map.1 hm with ⟨⟨n, cid⟩, hb, hcidEq⟩
        dsimp only at hcidEq; subst hcidEq
        obtain ⟨x, hx, hcid, houtX⟩ := hw.outBindSound p hp_orig n e.cid hb
        have hxe := edge_eq_of_cid_eq_nodup hw.cidsNodup hx he hcid
        subst x
        exact (List.nodup_cons.1 hpidsN).1
          (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hr, houtX.symm.trans hout⟩))
      exact ⟨Γ, henv, by rw [hresRest p.inBind hnotIn, hresRest p.outBind hnotOut]; exact hty⟩

/-- Subject reduction for `Step.negFlip` (polarity dualization on `Neg(T)`). -/
theorem subject_reduction_negFlip {prog : Program} {net : Network}
    (hw : WellTypedNet prog net)
    {u vNode : ProcNode} {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU chV : String} {restOutU restInV : List (String × ℕ)} {newU newV : String}
    {kU kV : Proc} {t : ChanType}
    (hpermP : net.procs.Perm (u :: vNode :: restProcs))
    (hpermC : net.chans.Perm (e :: restChans))
    (hety : e.ty = .neg t) (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hpu : u.outBind.Perm ((chU, e.cid) :: restOutU))
    (hpv : vNode.inBind.Perm ((chV, e.cid) :: restInV))
    (hbu : u.body = .neg chU newU kU) (hbv : vNode.body = .neg chV newV kV) :
    WellTypedNet prog
      { procs :=
          { pid := u.pid, env := u.env, inBind := (newU, e.cid) :: u.inBind,
            outBind := restOutU, body := kU } ::
          { pid := vNode.pid, env := vNode.env, inBind := restInV,
            outBind := (newV, e.cid) :: vNode.outBind, body := kV } :: restProcs
        chans := ⟨e.cid, t, vNode.pid, u.pid⟩ :: restChans
        nextPid := net.nextPid
        nextCid := net.nextCid } := by
  have hu : u ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_self ..)
  have hv : vNode ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have he : e ∈ net.chans := hpermC.mem_iff.2 (List.mem_cons_self ..)
  have hpidsN : (u.pid :: vNode.pid :: restProcs.map ProcNode.pid).Nodup := by
    simpa [List.map_cons] using (hpermP.map ProcNode.pid).nodup_iff.1 hw.pidsNodup
  have hcidsN : (e.cid :: restChans.map ChanEdge.cid).Nodup := by
    simpa [List.map_cons] using (hpermC.map ChanEdge.cid).nodup_iff.1 hw.cidsNodup
  have hnotCidRest : ∀ x ∈ restChans, x.cid ≠ e.cid := fun x hx heq ↦
    (List.nodup_cons.1 hcidsN).1 (heq ▸ List.mem_map.2 ⟨x, hx, rfl⟩)
  let e' : ChanEdge := ⟨e.cid, t, vNode.pid, u.pid⟩
  have hnotCidInU : e.cid ∉ u.inBind.map Prod.snd := not_mem_inBind_snd_of_outPid hw hu he hout
  have hnotCidOutV : e.cid ∉ vNode.outBind.map Prod.snd := not_mem_outBind_snd_of_inPid hw hv he hin
  have houtU_nodup : (((chU, e.cid) :: restOutU).map Prod.fst).Nodup := by
    simpa [List.map_cons] using (hpu.map Prod.fst).nodup_iff.1 (hw.outNamesNodup u hu)
  have houtU_cids : (((chU, e.cid) :: restOutU).map Prod.snd).Nodup := by
    simpa [List.map_cons] using (hpu.map Prod.snd).nodup_iff.1 (hw.outCidsNodup u hu)
  have hinV_nodup : (((chV, e.cid) :: restInV).map Prod.fst).Nodup := by
    simpa [List.map_cons] using (hpv.map Prod.fst).nodup_iff.1 (hw.inNamesNodup vNode hv)
  have hinV_cids : (((chV, e.cid) :: restInV).map Prod.snd).Nodup := by
    simpa [List.map_cons] using (hpv.map Prod.snd).nodup_iff.1 (hw.inCidsNodup vNode hv)
  have hresNoE : ∀ b : List (String × ℕ), e.cid ∉ b.map Prod.snd →
      resolveCtx (e' :: restChans) b = resolveCtx net.chans b := by
    intro b hb
    apply resolveCtx_congr
    rintro ⟨n, cid⟩ hm
    dsimp only
    have hne : e.cid ≠ cid := fun heq ↦ hb (heq ▸ mem_snd_of_mem_pair hm)
    rw [lookupChanTy_cons_ne (e := e') _ hne, lookupChanTy_perm hpermC hw.cidsNodup,
      lookupChanTy_cons_ne _ hne]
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
  have hU' : newU ∉ u.inBind.map Prod.fst ∧ newU ∉ restOutU.map Prod.fst ∧
      HasType prog ΓU (resolveCtx (e' :: restChans) ((newU, e.cid) :: u.inBind))
        (resolveCtx (e' :: restChans) restOutU) kU := by
    cases htyU with
    | negIn hp _ _ _ =>
      exact False.elim (hnotInU (mem_fst_of_mem_pair (hp.mem_iff.2 (List.mem_cons_self ..))))
    | negOut hp h1 h2 hk =>
      have hnodupU : ((resolveCtx net.chans u.outBind).map Prod.fst).Nodup := by
        simpa [resolveCtx_map_fst_eq] using hw.outNamesNodup u hu
      have hru1 : (resolveCtx net.chans u.outBind).Perm
          ((chU, .neg t) :: resolveCtx net.chans restOutU) := by
        have h := resolveCtx_perm_binds (chans := net.chans) hpu
        simpa [resolveCtx_cons, lookupChanTy_eq_of_mem_nodup hw.cidsNodup he, hety] using h
      rcases perm_tail_of_nodup_fst hnodupU hru1 hp with ⟨htyEq, htail⟩
      cases htyEq
      have h1' : newU ∉ u.inBind.map Prod.fst := by simpa [resolveCtx_map_fst_eq] using h1
      have h2' : newU ∉ restOutU.map Prod.fst := fun hm ↦
        h2 ((htail.map Prod.fst).mem_iff.1 (by simpa [resolveCtx_map_fst_eq] using hm))
      refine ⟨h1', h2', ?_⟩
      have hhd : lookupChanTy (e' :: restChans) e.cid = t := lookupChanTy_cons_eq e' restChans
      have hcons : resolveCtx (e' :: restChans) ((newU, e.cid) :: u.inBind) =
          (newU, t) :: resolveCtx net.chans u.inBind := by
        rw [resolveCtx_cons, hhd]
        exact congrArg ((newU, t) :: ·) (hresNoE u.inBind hnotCidInU)
      rw [hcons, hresNoE restOutU (List.nodup_cons.1 houtU_cids).1]
      exact hk.perm (List.Perm.refl _) htail.symm
  have hV' : newV ∉ vNode.outBind.map Prod.fst ∧ newV ∉ restInV.map Prod.fst ∧
      HasType prog ΓV (resolveCtx (e' :: restChans) restInV)
        (resolveCtx (e' :: restChans) ((newV, e.cid) :: vNode.outBind)) kV := by
    cases htyV with
    | negOut hp _ _ _ =>
      exact False.elim (hnotOutV (mem_fst_of_mem_pair (hp.mem_iff.2 (List.mem_cons_self ..))))
    | negIn hp h2 h1 hk =>
      have hnodupV : ((resolveCtx net.chans vNode.inBind).map Prod.fst).Nodup := by
        simpa [resolveCtx_map_fst_eq] using hw.inNamesNodup vNode hv
      have hrv1 : (resolveCtx net.chans vNode.inBind).Perm
          ((chV, .neg t) :: resolveCtx net.chans restInV) := by
        have h := resolveCtx_perm_binds (chans := net.chans) hpv
        simpa [resolveCtx_cons, lookupChanTy_eq_of_mem_nodup hw.cidsNodup he, hety] using h
      rcases perm_tail_of_nodup_fst hnodupV hrv1 hp with ⟨htyEq, htail⟩
      cases htyEq
      have h1' : newV ∉ vNode.outBind.map Prod.fst := by simpa [resolveCtx_map_fst_eq] using h1
      have h2' : newV ∉ restInV.map Prod.fst := fun hm ↦
        h2 ((htail.map Prod.fst).mem_iff.1 (by simpa [resolveCtx_map_fst_eq] using hm))
      refine ⟨h1', h2', ?_⟩
      have hhd : lookupChanTy (e' :: restChans) e.cid = t := lookupChanTy_cons_eq e' restChans
      have hcons : resolveCtx (e' :: restChans) ((newV, e.cid) :: vNode.outBind) =
          (newV, t) :: resolveCtx net.chans vNode.outBind := by
        rw [resolveCtx_cons, hhd]
        exact congrArg ((newV, t) :: ·) (hresNoE vNode.outBind hnotCidOutV)
      rw [hcons, hresNoE restInV (List.nodup_cons.1 hinV_cids).1]
      exact hk.perm htail.symm (List.Perm.refl _)
  let net' : Network :=
    { procs :=
        { pid := u.pid, env := u.env, inBind := (newU, e.cid) :: u.inBind,
          outBind := restOutU, body := kU } ::
        { pid := vNode.pid, env := vNode.env, inBind := restInV,
          outBind := (newV, e.cid) :: vNode.outBind, body := kV } :: restProcs
      chans := e' :: restChans
      nextPid := net.nextPid
      nextCid := net.nextCid }
  have hgraph : net'.commGraph = net.commGraph := by
    ext a b
    simp only [Network.commGraph_adj_iff, net']
    constructor
    · rintro ⟨hne, x, hx, hdir⟩
      refine ⟨hne, ?_⟩
      rcases List.mem_cons.1 hx with hxe | hr
      · rw [hxe] at hdir
        refine ⟨e, he, ?_⟩
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨hout.trans h2, hin.trans h1⟩
        · exact Or.inl ⟨hout.trans h2, hin.trans h1⟩
      · exact ⟨x, hpermC.mem_iff.2 (List.mem_cons_of_mem _ hr), hdir⟩
    · rintro ⟨hne, x, hx, hdir⟩
      refine ⟨hne, ?_⟩
      rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hr
      · rw [hxe] at hdir
        refine ⟨e', List.mem_cons_self .., ?_⟩
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨hin.symm.trans h2, hout.symm.trans h1⟩
        · exact Or.inl ⟨hin.symm.trans h2, hout.symm.trans h1⟩
      · exact ⟨x, List.mem_cons_of_mem _ hr, hdir⟩
  refine
    { progTyped := hw.progTyped
      pidsNodup := hpidsN
      cidsNodup := hcidsN
      pidsLt := ?_
      cidsLt := ?_
      noSelfLoop := ?_
      noParallel := ?_
      acyclic := hgraph ▸ hw.acyclic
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
    · exact hw.pidsLt u hu
    · exact hw.pidsLt vNode hv
    · exact hw.pidsLt p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact hw.cidsLt e he
    · exact hw.cidsLt x (hpermC.mem_iff.2 (List.mem_cons_of_mem _ hr))
  · intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact fun heq ↦ hw.noSelfLoop e he (hout.trans (heq.symm.trans hin.symm))
    · exact hw.noSelfLoop x (hpermC.mem_iff.2 (List.mem_cons_of_mem _ hr))
  · intro e₁ h₁ e₂ h₂ hdir
    simp only [List.mem_cons] at h₁ h₂
    rcases h₁ with rfl | h₁' <;> rcases h₂ with rfl | h₂'
    · rfl
    · have h := hw.noParallel e he e₂ (hpermC.mem_iff.2 (List.mem_cons_of_mem _ h₂'))
        (by rcases hdir with ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inr ⟨hout.trans b, hin.trans a⟩
            · exact Or.inl ⟨hout.trans b, hin.trans a⟩)
      subst e₂; exact False.elim (hnotCidRest e h₂' rfl)
    · have h := hw.noParallel e₁ (hpermC.mem_iff.2 (List.mem_cons_of_mem _ h₁')) e he
        (by rcases hdir with ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inr ⟨a.trans hin.symm, b.trans hout.symm⟩
            · exact Or.inl ⟨a.trans hout.symm, b.trans hin.symm⟩)
      subst e₁; exact False.elim (hnotCidRest e h₁' rfl)
    · exact hw.noParallel e₁ (hpermC.mem_iff.2 (List.mem_cons_of_mem _ h₁'))
        e₂ (hpermC.mem_iff.2 (List.mem_cons_of_mem _ h₂')) hdir
  · intro x hx; rcases List.mem_cons.1 hx with rfl | hr
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, newV, List.mem_cons_self ..⟩
    · obtain ⟨p, hp, hpid, name, hbind⟩ :=
        hw.outEndpoint x (hpermC.mem_iff.2 (List.mem_cons_of_mem _ hr))
      rcases List.mem_cons.1 (hpermP.mem_iff.1 hp) with hpu' | hp'
      · subst hpu'
        rcases List.mem_cons.1 (hpu.mem_iff.1 hbind) with heq | hm
        · exact False.elim (hnotCidRest x hr (Prod.mk.inj heq).2)
        · exact ⟨_, List.mem_cons_self .., hpid, name, hm⟩
      · rcases List.mem_cons.1 hp' with hpv' | hrp
        · subst hpv'
          exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hpid, name,
            List.mem_cons_of_mem _ hbind⟩
        · exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrp), hpid, name, hbind⟩
  · intro x hx; rcases List.mem_cons.1 hx with rfl | hr
    · exact ⟨_, List.mem_cons_self .., rfl, newU, List.mem_cons_self ..⟩
    · obtain ⟨p, hp, hpid, name, hbind⟩ :=
        hw.inEndpoint x (hpermC.mem_iff.2 (List.mem_cons_of_mem _ hr))
      rcases List.mem_cons.1 (hpermP.mem_iff.1 hp) with hpu' | hp'
      · subst hpu'
        exact ⟨_, List.mem_cons_self .., hpid, name, List.mem_cons_of_mem _ hbind⟩
      · rcases List.mem_cons.1 hp' with hpv' | hrp
        · subst hpv'
          rcases List.mem_cons.1 (hpv.mem_iff.1 hbind) with heq | hm
          · exact False.elim (hnotCidRest x hr (Prod.mk.inj heq).2)
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hpid, name, hm⟩
        · exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrp), hpid, name, hbind⟩
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · exact List.nodup_cons.2 ⟨hU'.1, hw.inNamesNodup u hu⟩
    · exact (List.nodup_cons.1 hinV_nodup).2
    · exact hw.inNamesNodup p
        (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · exact List.nodup_cons.2 ⟨hnotCidInU, hw.inCidsNodup u hu⟩
    · exact (List.nodup_cons.1 hinV_cids).2
    · exact hw.inCidsNodup p
        (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · exact (List.nodup_cons.1 houtU_nodup).2
    · exact List.nodup_cons.2 ⟨hV'.1, hw.outNamesNodup vNode hv⟩
    · exact hw.outNamesNodup p
        (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · exact (List.nodup_cons.1 houtU_cids).2
    · exact List.nodup_cons.2 ⟨hnotCidOutV, hw.outCidsNodup vNode hv⟩
    · exact hw.outCidsNodup p
        (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · intro a ha hb
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact hU'.2.1 hb
      · exact hw.inOutNamesDisjoint u hu ha'
          ((hpu.map Prod.fst).mem_iff.2 (List.mem_cons_of_mem _ hb))
    · intro a ha hb
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact hV'.2.1 ha
      · exact hw.inOutNamesDisjoint vNode hv
          ((hpv.map Prod.fst).mem_iff.2 (List.mem_cons_of_mem _ ha)) hb'
    · exact hw.inOutNamesDisjoint p
        (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp name cid hbind; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · rcases List.mem_cons.1 hbind with heq | hm
      · rcases Prod.mk.inj heq with ⟨_, rfl⟩
        exact ⟨e', List.mem_cons_self .., rfl, rfl⟩
      · obtain ⟨x, hx, hcid, hinX⟩ := hw.inBindSound u hu name cid hm
        rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hrx
        · exact False.elim (hnotCidInU ((hxe ▸ hcid) ▸ mem_snd_of_mem_pair hm))
        · exact ⟨x, List.mem_cons_of_mem _ hrx, hcid, hinX⟩
    · obtain ⟨x, hx, hcid, hinX⟩ := hw.inBindSound vNode hv name cid
        (hpv.mem_iff.2 (List.mem_cons_of_mem _ hbind))
      rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hrx
      · exact False.elim ((List.nodup_cons.1 hinV_cids).1
          ((hxe ▸ hcid) ▸ mem_snd_of_mem_pair hbind))
      · exact ⟨x, List.mem_cons_of_mem _ hrx, hcid, hinX⟩
    · have hp_orig := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      obtain ⟨x, hx, hcid, hinX⟩ := hw.inBindSound p hp_orig name cid hbind
      rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hrx
      · exact False.elim ((List.nodup_cons.1 (List.nodup_cons.1 hpidsN).2).1
          (List.mem_map.2 ⟨p, hr, (hxe ▸ hinX).symm.trans hin⟩))
      · exact ⟨x, List.mem_cons_of_mem _ hrx, hcid, hinX⟩
  · intro p hp name cid hbind; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · obtain ⟨x, hx, hcid, houtX⟩ := hw.outBindSound u hu name cid
        (hpu.mem_iff.2 (List.mem_cons_of_mem _ hbind))
      rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hrx
      · exact False.elim ((List.nodup_cons.1 houtU_cids).1
          ((hxe ▸ hcid) ▸ mem_snd_of_mem_pair hbind))
      · exact ⟨x, List.mem_cons_of_mem _ hrx, hcid, houtX⟩
    · rcases List.mem_cons.1 hbind with heq | hm
      · rcases Prod.mk.inj heq with ⟨_, rfl⟩
        exact ⟨e', List.mem_cons_self .., rfl, rfl⟩
      · obtain ⟨x, hx, hcid, houtX⟩ := hw.outBindSound vNode hv name cid hm
        rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hrx
        · exact False.elim (hnotCidOutV ((hxe ▸ hcid) ▸ mem_snd_of_mem_pair hm))
        · exact ⟨x, List.mem_cons_of_mem _ hrx, hcid, houtX⟩
    · have hp_orig := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      obtain ⟨x, hx, hcid, houtX⟩ := hw.outBindSound p hp_orig name cid hbind
      rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hrx
      · exact False.elim ((List.nodup_cons.1 hpidsN).1
          (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hr, (hxe ▸ houtX).symm.trans hout⟩)))
      · exact ⟨x, List.mem_cons_of_mem _ hrx, hcid, houtX⟩
  · intro p hp; simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · exact ⟨ΓU, henvU, hU'.2.2⟩
    · exact ⟨ΓV, henvV, hV'.2.2⟩
    · have hp_orig := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      obtain ⟨Γ, henv, hty⟩ := hw.nodeTyped p hp_orig
      have hnotIn : e.cid ∉ p.inBind.map Prod.snd := by
        intro hm; rcases List.mem_map.1 hm with ⟨⟨n, cid⟩, hb, hcidEq⟩
        dsimp only at hcidEq; subst hcidEq
        obtain ⟨x, hx, hcid, hinX⟩ := hw.inBindSound p hp_orig n e.cid hb
        have hxe := edge_eq_of_cid_eq_nodup hw.cidsNodup hx he hcid
        subst x
        exact (List.nodup_cons.1 (List.nodup_cons.1 hpidsN).2).1
          (List.mem_map.2 ⟨p, hr, hinX.symm.trans hin⟩)
      have hnotOut : e.cid ∉ p.outBind.map Prod.snd := by
        intro hm; rcases List.mem_map.1 hm with ⟨⟨n, cid⟩, hb, hcidEq⟩
        dsimp only at hcidEq; subst hcidEq
        obtain ⟨x, hx, hcid, houtX⟩ := hw.outBindSound p hp_orig n e.cid hb
        have hxe := edge_eq_of_cid_eq_nodup hw.cidsNodup hx he hcid
        subst x
        exact (List.nodup_cons.1 hpidsN).1
          (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hr, houtX.symm.trans hout⟩))
      exact ⟨Γ, henv, by rw [hresNoE p.inBind hnotIn, hresNoE p.outBind hnotOut]; exact hty⟩

end Papers.arxiv_2605_09491
