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

public import Papers.arxiv_2605_09491.DeadlockFreedom

/-!
# Subject-Reduction Infrastructure and Reusable Network-Update Lemmas

This module provides channel-context exchange (`HasType.perm`), pair-projection helpers
(`mem_fst_of_mem_pair`, `mem_snd_of_mem_pair`), channel-resolution and binding preservation
lemmas, vertex-splitting preservation under `redirectEdges` (`redirectOneEdge`, `chansGraph`),
and reusable `WellTypedNet`-preservation builders for in-place edge updates
(`wellTypedNet_updateEdgeTy`) and process calls (`wellTypedNet_callOrUse`).

All declarations live inside `namespace Papers.arxiv_2605_09491` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_09491

/-!
## Channel-Context Exchange (`HasType.perm`)
-/

/-- CaMPL typing is invariant under permutations of the input and output channel contexts. -/
theorem HasType.perm {prog : Program} {Γ : VarCtx} {Δin Δin' Δout Δout' : ChanCtx} {p : Proc} :
    HasType prog Γ Δin Δout p → Δin.Perm Δin' → Δout.Perm Δout' →
      HasType prog Γ Δin' Δout' p
  | .haltIn hIn hOut, hin, hout => by
    subst hIn; subst hOut
    exact .haltIn (List.Perm.eq_singleton hin.symm) (List.Perm.nil_eq hout).symm
  | .haltOut hIn hOut, hin, hout => by
    subst hIn; subst hOut
    exact .haltOut (List.Perm.nil_eq hin).symm (List.Perm.eq_singleton hout.symm)
  | .closeIn hp hk, hin, hout =>
    .closeIn (hin.symm.trans hp) (hk.perm (List.Perm.refl _) hout)
  | .closeOut hp hk, hin, hout =>
    .closeOut (hout.symm.trans hp) (hk.perm hin (List.Perm.refl _))
  | .negIn hp hnotRest hnotOut hk, hin, hout =>
    .negIn (hin.symm.trans hp) hnotRest
      (fun h ↦ hnotOut ((hout.map Prod.fst).mem_iff.2 h))
      (hk.perm (List.Perm.refl _) (List.Perm.cons _ hout))
  | .negOut hp hnotIn hnotRest hk, hin, hout =>
    .negOut (hout.symm.trans hp)
      (fun h ↦ hnotIn ((hin.map Prod.fst).mem_iff.2 h))
      hnotRest
      (hk.perm (List.Perm.cons _ hin) (List.Perm.refl _))
  | .ident hIn hOut, hin, hout => by
    subst hIn; subst hOut
    exact .ident (List.Perm.eq_singleton hin.symm) (List.Perm.eq_singleton hout.symm)
  | .putOut hp hexpr hk, hin, hout =>
    .putOut (hout.symm.trans hp) hexpr (hk.perm hin (List.Perm.refl _))
  | .putIn hp hexpr hk, hin, hout =>
    .putIn (hin.symm.trans hp) hexpr (hk.perm (List.Perm.refl _) hout)
  | .getIn hp hk, hin, hout =>
    .getIn (hin.symm.trans hp) (hk.perm (List.Perm.refl _) hout)
  | .getOut hp hk, hin, hout =>
    .getOut (hout.symm.trans hp) (hk.perm hin (List.Perm.refl _))
  | .forkTensor hp hpin hpout hi₁ hi₂ ho₁ ho₂ h1 h2 h3 h4 hp₁ hp₂, hin, hout =>
    .forkTensor (hout.symm.trans hp) (hin.symm.trans hpin) hpout
      hi₁ hi₂ ho₁ ho₂ h1 h2 h3 h4 hp₁ hp₂
  | .splitTensor hp hne h1 h2 h3 h4 hk, hin, hout =>
    .splitTensor (hin.symm.trans hp) hne h1 h2
      (fun h ↦ h3 ((hout.map Prod.fst).mem_iff.2 h))
      (fun h ↦ h4 ((hout.map Prod.fst).mem_iff.2 h))
      (hk.perm (List.Perm.refl _) hout)
  | .splitPar hp hne h1 h2 h3 h4 hk, hin, hout =>
    .splitPar (hout.symm.trans hp) hne h1 h2
      (fun h ↦ h3 ((hin.map Prod.fst).mem_iff.2 h))
      (fun h ↦ h4 ((hin.map Prod.fst).mem_iff.2 h))
      (hk.perm hin (List.Perm.refl _))
  | .forkPar hp hpin hpout hi₁ hi₂ ho₁ ho₂ h1 h2 h3 h4 hp₁ hp₂, hin, hout =>
    .forkPar (hin.symm.trans hp) hpin (hout.symm.trans hpout)
      hi₁ hi₂ ho₁ ho₂ h1 h2 h3 h4 hp₁ hp₂
  | .hputProto hp hlook hk, hin, hout =>
    .hputProto (hout.symm.trans hp) hlook (hk.perm hin (List.Perm.refl _))
  | .hcaseProto hp hbr hsome hbodies, hin, hout =>
    .hcaseProto (hin.symm.trans hp) hbr hsome
      (fun h nt body hm hl ↦ (hbodies h nt body hm hl).perm (List.Perm.refl _) hout)
  | .hputCoproto hp hlook hk, hin, hout =>
    .hputCoproto (hin.symm.trans hp) hlook (hk.perm (List.Perm.refl _) hout)
  | .hcaseCoproto hp hbr hsome hbodies, hin, hout =>
    .hcaseCoproto (hout.symm.trans hp) hbr hsome
      (fun h nt body hm hl ↦ (hbodies h nt body hm hl).perm hin (List.Perm.refl _))
  | .plug hpin hpout hi₁ hi₂ ho₁ ho₂ h1 h2 h3 h4 hp₁ hp₂, hin, hout =>
    .plug (hin.symm.trans hpin) (hout.symm.trans hpout) hi₁ hi₂ ho₁ ho₂ h1 h2 h3 h4 hp₁ hp₂
  | .race hne hch hbodies, hin, hout =>
    .race hne
      (fun ch b hm ↦
        (hch ch b hm).imp
          (fun ⟨a, c, h⟩ ↦ ⟨a, c, hin.mem_iff.1 h⟩)
          (fun ⟨a, c, h⟩ ↦ ⟨a, c, hout.mem_iff.1 h⟩))
      (fun ch b hm ↦ (hbodies ch b hm).perm hin hout)
  | .call hlook hargs hli hlo hpi hpo, hin, hout =>
    .call hlook hargs hli hlo (hpi.trans hin) (hpo.trans hout)
  | .use hexpr hargs hli hlo hpi hpo, hin, hout =>
    .use hexpr hargs hli hlo (hpi.trans hin) (hpo.trans hout)

/-!
## List, Channel-Lookup, Binding, and Redirect Helpers
-/

/-- Project pair membership onto first components. -/
theorem mem_fst_of_mem_pair {α β : Type} {a : α} {b : β} {l : List (α × β)}
    (h : (a, b) ∈ l) : a ∈ l.map Prod.fst :=
  List.mem_map.2 ⟨(a, b), h, rfl⟩

/-- Project pair membership onto second components. -/
theorem mem_snd_of_mem_pair {α β : Type} {a : α} {b : β} {l : List (α × β)}
    (h : (a, b) ∈ l) : b ∈ l.map Prod.snd :=
  List.mem_map.2 ⟨(a, b), h, rfl⟩

/-- Unique second component for a key in a pair list with distinct first components. -/
theorem eq_of_mem_nodup_fst {α β : Type} {l : List (α × β)} {a : α} {b₁ b₂ : β}
    (hn : (l.map Prod.fst).Nodup) (h₁ : (a, b₁) ∈ l) (h₂ : (a, b₂) ∈ l) : b₁ = b₂ := by
  induction l with
  | nil => cases h₁
  | cons hd tl ih =>
    rcases hd with ⟨x, y⟩
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons] at h₁ h₂
    rcases h₁ with h1 | h1 <;> rcases h₂ with h2 | h2
    · exact (Prod.mk.inj (h1.trans h2.symm)).2
    · rcases Prod.mk.inj h1 with ⟨rfl, _⟩
      exact False.elim (hn.1 (mem_fst_of_mem_pair h2))
    · rcases Prod.mk.inj h2 with ⟨rfl, _⟩
      exact False.elim (hn.1 (mem_fst_of_mem_pair h1))
    · exact ih hn.2 h1 h2

/-- Process uniqueness by `pid` when process IDs are distinct. -/
theorem proc_eq_of_pid_eq_nodup {procs : List ProcNode}
    (hn : (procs.map ProcNode.pid).Nodup) {u v : ProcNode}
    (hu : u ∈ procs) (hv : v ∈ procs) (hpid : u.pid = v.pid) : u = v := by
  induction procs with
  | nil => cases hu
  | cons p tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons] at hu hv
    rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
    · rfl
    · exact False.elim (hn.1 (List.mem_map.2 ⟨v, hv', hpid.symm⟩))
    · exact False.elim (hn.1 (List.mem_map.2 ⟨u, hu', hpid⟩))
    · exact ih hn.2 hu' hv'

/-- Edge uniqueness by `cid` when channel IDs are distinct. -/
theorem edge_eq_of_cid_eq_nodup {chans : List ChanEdge}
    (hn : (chans.map ChanEdge.cid).Nodup) {e₁ e₂ : ChanEdge}
    (h₁ : e₁ ∈ chans) (h₂ : e₂ ∈ chans) (hcid : e₁.cid = e₂.cid) : e₁ = e₂ := by
  induction chans with
  | nil => cases h₁
  | cons e tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons] at h₁ h₂
    rcases h₁ with rfl | h₁' <;> rcases h₂ with rfl | h₂'
    · rfl
    · exact False.elim (hn.1 (List.mem_map.2 ⟨e₂, h₂', hcid.symm⟩))
    · exact False.elim (hn.1 (List.mem_map.2 ⟨e₁, h₁', hcid⟩))
    · exact ih hn.2 h₁' h₂'

/-- `lookupChanTy` returns `e.ty` when `e ∈ chans` and channel IDs are distinct. -/
theorem lookupChanTy_eq_of_mem_nodup {chans : List ChanEdge}
    (hn : (chans.map ChanEdge.cid).Nodup) {e : ChanEdge} (he : e ∈ chans) :
    lookupChanTy chans e.cid = e.ty :=
  lookupChanTy_eq_ty_of_mem_nodup hn he

/-- `lookupChanTy` is invariant under permutations of a channel list with distinct IDs. -/
theorem lookupChanTy_perm {c₁ c₂ : List ChanEdge}
    (hp : c₁.Perm c₂) (hn : (c₁.map ChanEdge.cid).Nodup) (cid : ℕ) :
    lookupChanTy c₁ cid = lookupChanTy c₂ cid := by
  by_cases h : ∃ e ∈ c₁, e.cid = cid
  · rcases h with ⟨e, he, rfl⟩
    rw [lookupChanTy_eq_of_mem_nodup hn he,
      lookupChanTy_eq_of_mem_nodup ((hp.map _).nodup_iff.1 hn) (hp.mem_iff.1 he)]
  · push Not at h
    rw [lookupChanTy_eq_topBot_of_not_mem h,
      lookupChanTy_eq_topBot_of_not_mem (fun e he ↦ h e (hp.mem_iff.2 he))]

/-- Looking up the head channel ID in `e :: cs` yields `e.ty`. -/
theorem lookupChanTy_cons_eq (e : ChanEdge) (cs : List ChanEdge) :
    lookupChanTy (e :: cs) e.cid = e.ty :=
  lookupChanTy_cons_self e cs

/-- Permutations of bindings induce permutations of resolved channel contexts. -/
theorem resolveCtx_perm_binds {chans : List ChanEdge} {b₁ b₂ : List (String × ℕ)}
    (hp : b₁.Perm b₂) : (resolveCtx chans b₁).Perm (resolveCtx chans b₂) :=
  resolveCtx_perm_of_perm hp

/-- `resolveCtx` preserves local channel names. -/
theorem resolveCtx_map_fst_eq (chans : List ChanEdge) (binds : List (String × ℕ)) :
    (resolveCtx chans binds).map Prod.fst = binds.map Prod.fst :=
  resolveCtx_map_fst chans binds

/-- Congruence for `resolveCtx` when channel-type lookup agrees on every referenced `cid`. -/
theorem resolveCtx_congr {c₁ c₂ : List ChanEdge} {binds : List (String × ℕ)}
    (h : ∀ p ∈ binds, lookupChanTy c₁ p.2 = lookupChanTy c₂ p.2) :
    resolveCtx c₁ binds = resolveCtx c₂ binds := by
  induction binds with
  | nil => rfl
  | cons hd tl ih =>
    simp only [resolveCtx_cons, List.cons.injEq, Prod.mk.injEq, true_and]
    exact ⟨h hd (List.mem_cons_self ..),
      ih (fun p hp ↦ h p (List.mem_cons_of_mem _ hp))⟩

/-- Single-edge endpoint redirection helper matching `redirectEdges`. -/
@[expose]
def redirectOneEdge (e : ChanEdge) (oldPid newPid : ℕ)
    (movedInCids movedOutCids : List ℕ) : ChanEdge :=
  { e with
    inPid := if e.inPid == oldPid && movedInCids.contains e.cid then newPid else e.inPid
    outPid := if e.outPid == oldPid && movedOutCids.contains e.cid then newPid else e.outPid }

/-- `redirectOneEdge` preserves the channel ID. -/
@[simp]
theorem redirectOneEdge_cid (e : ChanEdge) (oldPid newPid : ℕ)
    (movedInCids movedOutCids : List ℕ) :
    (redirectOneEdge e oldPid newPid movedInCids movedOutCids).cid = e.cid :=
  rfl

/-- `redirectOneEdge` preserves the channel session type. -/
@[simp]
theorem redirectOneEdge_ty (e : ChanEdge) (oldPid newPid : ℕ)
    (movedInCids movedOutCids : List ℕ) :
    (redirectOneEdge e oldPid newPid movedInCids movedOutCids).ty = e.ty :=
  rfl

/-- `redirectOneEdge` redirects `inPid` to `newPid` when `e.inPid = oldPid` and `e.cid` is moved. -/
theorem redirectOneEdge_inPid_of_eq_mem {e : ChanEdge} {oldPid newPid : ℕ}
    {inCids outCids : List ℕ} (hin : e.inPid = oldPid) (hmem : e.cid ∈ inCids) :
    (redirectOneEdge e oldPid newPid inCids outCids).inPid = newPid := by
  simp only [redirectOneEdge, hin, beq_self_eq_true, Bool.true_and,
    List.contains_iff_mem.2 hmem, ↓reduceIte]

/-- `redirectOneEdge` preserves `inPid` when `e.inPid ≠ oldPid`. -/
theorem redirectOneEdge_inPid_of_ne {e : ChanEdge} {oldPid newPid : ℕ}
    {inCids outCids : List ℕ} (hne : e.inPid ≠ oldPid) :
    (redirectOneEdge e oldPid newPid inCids outCids).inPid = e.inPid := by
  simp only [redirectOneEdge, beq_false_of_ne hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `redirectOneEdge` preserves `inPid` when `e.cid ∉ inCids`. -/
theorem redirectOneEdge_inPid_of_not_mem {e : ChanEdge} {oldPid newPid : ℕ}
    {inCids outCids : List ℕ} (hnot : e.cid ∉ inCids) :
    (redirectOneEdge e oldPid newPid inCids outCids).inPid = e.inPid := by
  have hc : inCids.contains e.cid = false := by
    rw [Bool.eq_false_iff]
    intro hm
    exact hnot (List.contains_iff_mem.1 hm)
  simp only [redirectOneEdge, hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- `redirectOneEdge` redirects `outPid` to `newPid` when `e.outPid = oldPid` and `e.cid` is
moved. -/
theorem redirectOneEdge_outPid_of_eq_mem {e : ChanEdge} {oldPid newPid : ℕ}
    {inCids outCids : List ℕ} (hout : e.outPid = oldPid) (hmem : e.cid ∈ outCids) :
    (redirectOneEdge e oldPid newPid inCids outCids).outPid = newPid := by
  simp only [redirectOneEdge, hout, beq_self_eq_true, Bool.true_and,
    List.contains_iff_mem.2 hmem, ↓reduceIte]

/-- `redirectOneEdge` preserves `outPid` when `e.outPid ≠ oldPid`. -/
theorem redirectOneEdge_outPid_of_ne {e : ChanEdge} {oldPid newPid : ℕ}
    {inCids outCids : List ℕ} (hne : e.outPid ≠ oldPid) :
    (redirectOneEdge e oldPid newPid inCids outCids).outPid = e.outPid := by
  simp only [redirectOneEdge, beq_false_of_ne hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `redirectOneEdge` preserves `outPid` when `e.cid ∉ outCids`. -/
theorem redirectOneEdge_outPid_of_not_mem {e : ChanEdge} {oldPid newPid : ℕ}
    {inCids outCids : List ℕ} (hnot : e.cid ∉ outCids) :
    (redirectOneEdge e oldPid newPid inCids outCids).outPid = e.outPid := by
  have hc : outCids.contains e.cid = false := by
    rw [Bool.eq_false_iff]
    intro hm
    exact hnot (List.contains_iff_mem.1 hm)
  simp only [redirectOneEdge, hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- `redirectOneEdge` `outPid` formula when `e.outPid = oldPid`. -/
theorem redirectOneEdge_outPid_of_eq {e : ChanEdge} {oldPid newPid : ℕ}
    {inCids outCids : List ℕ} (hout : e.outPid = oldPid) :
    (redirectOneEdge e oldPid newPid inCids outCids).outPid =
      if outCids.contains e.cid then newPid else oldPid := by
  simp only [redirectOneEdge, hout, beq_self_eq_true, Bool.true_and]

/-- `redirectOneEdge` `inPid` formula when `e.inPid = oldPid`. -/
theorem redirectOneEdge_inPid_of_eq {e : ChanEdge} {oldPid newPid : ℕ}
    {inCids outCids : List ℕ} (hin : e.inPid = oldPid) :
    (redirectOneEdge e oldPid newPid inCids outCids).inPid =
      if inCids.contains e.cid then newPid else oldPid := by
  simp only [redirectOneEdge, hin, beq_self_eq_true, Bool.true_and]

/-- `redirectEdges` is pointwise `List.map` of `redirectOneEdge`. -/
theorem redirectEdges_eq_map (chans : List ChanEdge) (oldPid newPid : ℕ)
    (movedInCids movedOutCids : List ℕ) :
    redirectEdges chans oldPid newPid movedInCids movedOutCids =
      chans.map (fun e ↦ redirectOneEdge e oldPid newPid movedInCids movedOutCids) :=
  rfl

/-- Two sublists of a key-unique pair list with identical key sequences are equal. -/
theorem list_eq_of_fst_eq_and_mem_nodup {α β : Type} {all : List (α × β)}
    (hn : (all.map Prod.fst).Nodup) {l₁ l₂ : List (α × β)}
    (hfst : l₁.map Prod.fst = l₂.map Prod.fst)
    (h₁ : ∀ p ∈ l₁, p ∈ all) (h₂ : ∀ p ∈ l₂, p ∈ all) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hfst
  | cons hd₁ tl₁ ih =>
    cases l₂ with
    | nil => simp at hfst
    | cons hd₂ tl₂ =>
      rcases hd₁ with ⟨a₁, b₁⟩
      rcases hd₂ with ⟨a₂, b₂⟩
      simp only [List.map_cons, List.cons.injEq] at hfst
      rcases hfst with ⟨rfl, htl⟩
      have hb : b₁ = b₂ := eq_of_mem_nodup_fst hn (h₁ _ (List.mem_cons_self ..))
        (h₂ _ (List.mem_cons_self ..))
      subst hb
      congr 1
      exact ih htl (fun p hp ↦ h₁ p (List.mem_cons_of_mem _ hp))
        (fun p hp ↦ h₂ p (List.mem_cons_of_mem _ hp))

/-- Extending a well-typed runtime environment with a well-typed `(x, v)` preserves
`EnvWellTyped`. -/
theorem envWellTyped_cons_val {prog : Program} {env : ValEnv} {Γ : VarCtx}
    {x : String} {v : Val} {a : SeqType}
    (henv : EnvWellTyped prog env Γ) (hv : ValHasType prog v a) :
    EnvWellTyped prog ((x, v) :: env) ((x, a) :: Γ) :=
  envWellTyped_cons henv hv

private lemma assocLookup_zip_of_nodup {α : Type} {xs : List String} {vs : List α}
    (hn : xs.Nodup) (hlen : xs.length = vs.length) {i : ℕ} (hi : i < xs.length) :
    assocLookup (xs.zip vs) xs[i] = some (vs[i]'(hlen ▸ hi)) :=
  assocLookup_zip_getElem hn hlen i hi

private lemma assocLookup_mem_index {α : Type} {l : List (String × α)} {x : String} {a : α}
    (hn : (l.map Prod.fst).Nodup) (h : assocLookup l x = some a) :
    ∃ (i : ℕ) (hi : i < l.length), l[i].1 = x ∧ l[i].2 = a := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases hkx : k = x
    · subst hkx
      rw [assocLookup_cons_self] at h
      exact ⟨0, by simp, rfl, Option.some.inj h⟩
    · rw [assocLookup_cons_ne hkx] at h
      obtain ⟨j, hj, h1, h2⟩ := ih hn.2 h
      exact ⟨j + 1, Nat.succ_lt_succ hj, h1, h2⟩

/-- Zipping distinct parameter names with well-typed argument values produces a well-typed runtime
environment. -/
theorem envWellTyped_of_zip {prog : Program} {vars : VarCtx} {vs : List Val}
    (hn : (vars.map Prod.fst).Nodup) (hlen : vs.length = vars.length)
    (hvt : ∀ (i : ℕ) (h1 : i < vs.length) (h2 : i < (vars.map Prod.snd).length),
      ValHasType prog vs[i] (vars.map Prod.snd)[i]) :
    EnvWellTyped prog ((vars.map Prod.fst).zip vs) vars := by
  intro x a hlook
  obtain ⟨i, hi, hx, ha⟩ := assocLookup_mem_index hn hlook
  have hi' : i < (vars.map Prod.fst).length := by simpa using hi
  have h1 : i < vs.length := by omega
  have h2 : i < (vars.map Prod.snd).length := by simpa using hi
  have hl := assocLookup_zip_of_nodup hn (by simpa using hlen.symm) hi'
  have hget : (vars.map Prod.fst)[i]'hi' = x := by simpa using hx
  rw [hget] at hl
  refine ⟨vs[i]'h1, hl, ?_⟩
  have hty : (vars.map Prod.snd)[i]'h2 = a := by simpa using ha
  exact hty ▸ hvt i h1 h2

private lemma zip_snd_eq_of_perm {α : Type} {ks : List String} {l₁ l₂ : List α}
    (hn : ks.Nodup) (h1 : ks.length = l₁.length) (h2 : ks.length = l₂.length)
    (hp : (ks.zip l₁).Perm (ks.zip l₂)) : l₁ = l₂ := by
  apply List.ext_getElem (by omega)
  intro i hi₁ hi₂
  have hik : i < ks.length := by omega
  have hmem₁ : (ks[i], l₁[i]) ∈ ks.zip l₁ := by
    have : (ks.zip l₁)[i]'(by simp [List.length_zip]; omega) = (ks[i], l₁[i]) := by simp
    rw [← this]
    exact List.getElem_mem _
  have hmem₂ : (ks[i], l₁[i]) ∈ ks.zip l₂ := hp.mem_iff.1 hmem₁
  have hnodup₂ : ((ks.zip l₂).map Prod.fst).Nodup := by
    rw [List.map_fst_zip (by omega)]
    exact hn
  have hmem₂' : (ks[i], l₂[i]) ∈ ks.zip l₂ := by
    have : (ks.zip l₂)[i]'(by simp [List.length_zip]; omega) = (ks[i], l₂[i]) := by simp
    rw [← this]
    exact List.getElem_mem _
  exact eq_of_mem_nodup_fst hnodup₂ hmem₂ hmem₂'

private lemma resolveCtx_zip_eq {chans : List ChanEdge} {names : List String} {cids : List ℕ} :
    resolveCtx chans (names.zip cids) = names.zip (cids.map (lookupChanTy chans)) := by
  induction names generalizing cids with
  | nil => rfl
  | cons n ns ih =>
    cases cids with
    | nil => rfl
    | cons cid cs =>
      simp only [List.zip_cons_cons, resolveCtx_cons, List.map_cons, List.cons.injEq, true_and]
      exact ih

private lemma zip_fst_snd_eq {α β : Type} (l : List (α × β)) :
    (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp [ih]

/-- Membership characterization for `rebindCid`. -/
theorem mem_rebindCid_iff {b : List (String × ℕ)} {oldCid newCid : ℕ}
    {name : String} {cid : ℕ} :
    (name, cid) ∈ rebindCid b oldCid newCid ↔
      ∃ cid₀, (name, cid₀) ∈ b ∧ cid = if cid₀ == oldCid then newCid else cid₀ := by
  rw [mem_rebindCid]
  constructor
  · rintro ⟨⟨n, c⟩, hm, heq⟩
    by_cases h : c == oldCid
    · simp only [h, ↓reduceIte, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨c, hm, by simp [h]⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨c, hm, by simp [h]⟩
  · rintro ⟨cid₀, hm, rfl⟩
    refine ⟨(name, cid₀), hm, ?_⟩
    by_cases h : cid₀ == oldCid
    · simp [h]
    · simp [h]

/-- `rebindCid` preserves distinctness of channel IDs when `newCid` is fresh. -/
theorem rebindCid_nodup_snd {b : List (String × ℕ)} {oldCid newCid : ℕ}
    (hn : (b.map Prod.snd).Nodup) (hf : newCid ∉ b.map Prod.snd) :
    ((rebindCid b oldCid newCid).map Prod.snd).Nodup := by
  induction b with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨n, c⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn hf
    simp only [rebindCid_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hn.2 hf.2⟩
    intro hmem
    rcases List.mem_map.1 hmem with ⟨⟨n', c'⟩, hm, heq⟩
    rcases mem_rebindCid_iff.1 hm with ⟨cid₀, hm₀, rfl⟩
    by_cases h1 : c = oldCid <;> by_cases h2 : cid₀ = oldCid
    · subst h1; subst h2; exact hn.1 (mem_snd_of_mem_pair hm₀)
    · simp only [beq_iff_eq.2 h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at heq
      exact hf.2 (heq ▸ mem_snd_of_mem_pair hm₀)
    · simp only [beq_false_of_ne h1, beq_iff_eq.2 h2, Bool.false_eq_true, ↓reduceIte] at heq
      exact hf.1 heq
    · simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at heq
      exact hn.1 (heq.symm ▸ mem_snd_of_mem_pair hm₀)

/-- Helper relating `closeAction u.body ch = some (some k)` to `u.body = .close ch k`. -/
theorem closeAction_some_eq_close {p k : Proc} {ch : String}
    (h : closeAction p ch = some (some k)) : p = .close ch k := by
  rcases closeAction_eq_some_iff.1 h with ⟨_, hnone⟩ | ⟨k', hp, hsome⟩
  · cases hnone
  · cases hsome; exact hp

/-- Every endpoint of an active channel in a `WellTypedNet` is strictly below `nextPid`. -/
theorem edge_endpoints_lt {prog : Program} {net : Network}
    (hw : WellTypedNet prog net) {e : ChanEdge} (he : e ∈ net.chans) :
    e.outPid < net.nextPid ∧ e.inPid < net.nextPid := by
  obtain ⟨p₁, hp₁, hpid₁, _⟩ := hw.outEndpoint e he
  obtain ⟨p₂, hp₂, hpid₂, _⟩ := hw.inEndpoint e he
  exact ⟨hpid₁ ▸ hw.pidsLt p₁ hp₁, hpid₂ ▸ hw.pidsLt p₂ hp₂⟩

/-- Resolve-context update helper when a single edge `e` changes type from `e.ty` to `ty'`,
on an endpoint binding list containing `(ch, e.cid)` once. -/
theorem resolveCtx_update_one {chans restChans : List ChanEdge} {e : ChanEdge}
    {binds : List (String × ℕ)} {ch : String} {ty' : ChanType}
    (hpermC : chans.Perm (e :: restChans)) (hcids : (chans.map ChanEdge.cid).Nodup)
    (hbindCids : (binds.map Prod.snd).Nodup) (hmem : (ch, e.cid) ∈ binds) :
    ∃ restCtx,
      (resolveCtx chans binds).Perm ((ch, e.ty) :: restCtx) ∧
      (resolveCtx ({ e with ty := ty' } :: restChans) binds).Perm ((ch, ty') :: restCtx) := by
  classical
  have hpermB : binds.Perm ((ch, e.cid) :: binds.erase (ch, e.cid)) := List.perm_cons_erase hmem
  have hnodupB : (e.cid :: (binds.erase (ch, e.cid)).map Prod.snd).Nodup := by
    simpa [List.map_cons] using (hpermB.map Prod.snd).nodup_iff.1 hbindCids
  have hrestEq : resolveCtx ({ e with ty := ty' } :: restChans) (binds.erase (ch, e.cid)) =
      resolveCtx chans (binds.erase (ch, e.cid)) := by
    apply resolveCtx_congr
    rintro ⟨n, cid⟩ hm
    dsimp only
    have hne : e.cid ≠ cid := by
      intro heq
      have hm' := mem_snd_of_mem_pair hm
      rw [← heq] at hm'
      exact (List.nodup_cons.1 hnodupB).1 hm'
    rw [lookupChanTy_cons_ne (e := { e with ty := ty' }) _ hne,
      lookupChanTy_perm hpermC hcids, lookupChanTy_cons_ne _ hne]
  refine ⟨resolveCtx chans (binds.erase (ch, e.cid)), ?_, ?_⟩
  · have h1 := resolveCtx_perm_binds (chans := chans) hpermB
    simpa [resolveCtx_cons,
      lookupChanTy_eq_of_mem_nodup hcids (hpermC.mem_iff.2 (List.mem_cons_self ..))] using h1
  · have h2 := resolveCtx_perm_binds (chans := { e with ty := ty' } :: restChans) hpermB
    have hhd : lookupChanTy ({ e with ty := ty' } :: restChans) e.cid = ty' :=
      lookupChanTy_cons_self { e with ty := ty' } restChans
    have h2' : (resolveCtx ({ e with ty := ty' } :: restChans) binds).Perm
        ((ch, ty') ::
          resolveCtx ({ e with ty := ty' } :: restChans) (binds.erase (ch, e.cid))) := by
      simpa [resolveCtx_cons, hhd] using h2
    rwa [hrestEq] at h2'

/-- Resolve-context frame lemma: changing edge `e`'s type does not affect any binding list that
does not reference `e.cid`. -/
theorem resolveCtx_unchanged_of_not_mem {chans restChans : List ChanEdge} {e : ChanEdge}
    {binds : List (String × ℕ)} {ty' : ChanType}
    (hpermC : chans.Perm (e :: restChans)) (hcids : (chans.map ChanEdge.cid).Nodup)
    (hnot : e.cid ∉ binds.map Prod.snd) :
    resolveCtx ({ e with ty := ty' } :: restChans) binds = resolveCtx chans binds := by
  apply resolveCtx_congr
  rintro ⟨n, cid⟩ hm
  dsimp only
  have hne : e.cid ≠ cid := fun heq ↦ hnot (heq ▸ mem_snd_of_mem_pair hm)
  rw [lookupChanTy_cons_ne (e := { e with ty := ty' }) _ hne,
    lookupChanTy_perm hpermC hcids, lookupChanTy_cons_ne _ hne]

/-- Permuting a resolved context whose head `(ch, t₁)` matches `(ch, t₂)` forces `t₁ = t₂` and
yields a permutation of the tails. -/
theorem perm_tail_of_nodup_fst {α : Type} {l rest₁ rest₂ : List (String × α)}
    {ch : String} {t₁ t₂ : α}
    (hn : (l.map Prod.fst).Nodup)
    (h₁ : l.Perm ((ch, t₁) :: rest₁)) (h₂ : l.Perm ((ch, t₂) :: rest₂)) :
    t₁ = t₂ ∧ rest₁.Perm rest₂ := by
  have heq : t₁ = t₂ :=
    eq_of_mem_nodup_fst hn (h₁.mem_iff.2 (List.mem_cons_self ..))
      (h₂.mem_iff.2 (List.mem_cons_self ..))
  subst heq
  exact ⟨rfl, (List.perm_cons (ch, t₁)).1 (h₁.symm.trans h₂)⟩

/-!
## Reusable Network-Update Preservation Builders
-/

/-- Preservation of `WellTypedNet` when an in-place edge-type update happens on `e` between
`u` and `vNode` (`commPut`, `commGet`, `handleProto`, `handleCoproto`, `racePut`, `raceGet`). -/
theorem wellTypedNet_updateEdgeTy {prog : Program} {net : Network}
    (hw : WellTypedNet prog net) {u vNode : ProcNode} {restProcs : List ProcNode}
    {e : ChanEdge} {restChans : List ChanEdge}
    (hpermP : net.procs.Perm (u :: vNode :: restProcs))
    (hpermC : net.chans.Perm (e :: restChans))
    (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    {ty' : ChanType} {envU' envV' : ValEnv} {bodyU' bodyV' : Proc}
    (htU : ∃ Γ, EnvWellTyped prog envU' Γ ∧
      HasType prog Γ (resolveCtx ({ e with ty := ty' } :: restChans) u.inBind)
        (resolveCtx ({ e with ty := ty' } :: restChans) u.outBind) bodyU')
    (htV : ∃ Γ, EnvWellTyped prog envV' Γ ∧
      HasType prog Γ (resolveCtx ({ e with ty := ty' } :: restChans) vNode.inBind)
        (resolveCtx ({ e with ty := ty' } :: restChans) vNode.outBind) bodyV') :
    WellTypedNet prog
      { procs := { u with env := envU', body := bodyU' } ::
          { vNode with env := envV', body := bodyV' } :: restProcs
        chans := { e with ty := ty' } :: restChans
        nextPid := net.nextPid
        nextCid := net.nextCid } := by
  let net' : Network :=
    { procs := { u with env := envU', body := bodyU' } ::
        { vNode with env := envV', body := bodyV' } :: restProcs
      chans := { e with ty := ty' } :: restChans
      nextPid := net.nextPid
      nextCid := net.nextCid }
  have hu : u ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_self ..)
  have hv : vNode ∈ net.procs := hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have he : e ∈ net.chans := hpermC.mem_iff.2 (List.mem_cons_self ..)
  have hpidsN : (u.pid :: vNode.pid :: restProcs.map ProcNode.pid).Nodup := by
    simpa [List.map_cons] using (hpermP.map ProcNode.pid).nodup_iff.1 hw.pidsNodup
  have hcidsN : (e.cid :: restChans.map ChanEdge.cid).Nodup := by
    simpa [List.map_cons] using (hpermC.map ChanEdge.cid).nodup_iff.1 hw.cidsNodup
  have hgraph : net'.commGraph = net.commGraph := by
    ext a b
    simp only [Network.commGraph_adj_iff, net']
    constructor
    · rintro ⟨hne, x, hx, hdir⟩
      refine ⟨hne, ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨e, he, hdir⟩
      · exact ⟨x, hpermC.mem_iff.2 (List.mem_cons_of_mem _ hx), hdir⟩
    · rintro ⟨hne, x, hx, hdir⟩
      refine ⟨hne, ?_⟩
      rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hx'
      · exact ⟨{ e with ty := ty' }, List.mem_cons_self .., hxe ▸ hdir⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx', hdir⟩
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
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · exact hw.pidsLt u hu
    · exact hw.pidsLt vNode hv
    · exact hw.pidsLt p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact hw.cidsLt e he
    · exact hw.cidsLt x (hpermC.mem_iff.2 (List.mem_cons_of_mem _ hr))
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact hw.noSelfLoop e he
    · exact hw.noSelfLoop x (hpermC.mem_iff.2 (List.mem_cons_of_mem _ hr))
  · intro e₁ h₁ e₂ h₂ hdir
    simp only [List.mem_cons] at h₁ h₂
    rcases h₁ with rfl | h₁' <;> rcases h₂ with rfl | h₂'
    · rfl
    · have h := hw.noParallel e he e₂ (hpermC.mem_iff.2 (List.mem_cons_of_mem _ h₂')) hdir
      subst e₂
      exact False.elim ((List.nodup_cons.1 hcidsN).1 (List.mem_map.2 ⟨e, h₂', rfl⟩))
    · have h := hw.noParallel e₁ (hpermC.mem_iff.2 (List.mem_cons_of_mem _ h₁')) e he hdir
      subst e₁
      exact False.elim ((List.nodup_cons.1 hcidsN).1 (List.mem_map.2 ⟨e, h₁', rfl⟩))
    · exact hw.noParallel e₁ (hpermC.mem_iff.2 (List.mem_cons_of_mem _ h₁'))
        e₂ (hpermC.mem_iff.2 (List.mem_cons_of_mem _ h₂')) hdir
  · intro x hx
    have hsrc : ∃ e₀ ∈ net.chans, e₀.cid = x.cid ∧ e₀.outPid = x.outPid := by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · exact ⟨e, he, rfl, rfl⟩
      · exact ⟨x, hpermC.mem_iff.2 (List.mem_cons_of_mem _ hr), rfl, rfl⟩
    rcases hsrc with ⟨e₀, he₀, hcid, hout0⟩
    obtain ⟨p, hp, hpid, name, hbind⟩ := hw.outEndpoint e₀ he₀
    rcases List.mem_cons.1 (hpermP.mem_iff.1 hp) with rfl | hp'
    · exact ⟨_, List.mem_cons_self .., hpid.trans hout0, name, hcid ▸ hbind⟩
    · rcases List.mem_cons.1 hp' with rfl | hr
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hpid.trans hout0,
          name, hcid ▸ hbind⟩
      · exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hpid.trans hout0,
          name, hcid ▸ hbind⟩
  · intro x hx
    have hsrc : ∃ e₀ ∈ net.chans, e₀.cid = x.cid ∧ e₀.inPid = x.inPid := by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · exact ⟨e, he, rfl, rfl⟩
      · exact ⟨x, hpermC.mem_iff.2 (List.mem_cons_of_mem _ hr), rfl, rfl⟩
    rcases hsrc with ⟨e₀, he₀, hcid, hin0⟩
    obtain ⟨p, hp, hpid, name, hbind⟩ := hw.inEndpoint e₀ he₀
    rcases List.mem_cons.1 (hpermP.mem_iff.1 hp) with rfl | hp'
    · exact ⟨_, List.mem_cons_self .., hpid.trans hin0, name, hcid ▸ hbind⟩
    · rcases List.mem_cons.1 hp' with rfl | hr
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hpid.trans hin0,
          name, hcid ▸ hbind⟩
      · exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hpid.trans hin0,
          name, hcid ▸ hbind⟩
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · exact hw.inNamesNodup u hu
    · exact hw.inNamesNodup vNode hv
    · exact hw.inNamesNodup p
        (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · exact hw.inCidsNodup u hu
    · exact hw.inCidsNodup vNode hv
    · exact hw.inCidsNodup p
        (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · exact hw.outNamesNodup u hu
    · exact hw.outNamesNodup vNode hv
    · exact hw.outNamesNodup p
        (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · exact hw.outCidsNodup u hu
    · exact hw.outCidsNodup vNode hv
    · exact hw.outCidsNodup p
        (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · exact hw.inOutNamesDisjoint u hu
    · exact hw.inOutNamesDisjoint vNode hv
    · exact hw.inOutNamesDisjoint p
        (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · intro p hp name cid hbind
    have horig : ∃ x ∈ net.chans, x.cid = cid ∧ x.inPid = p.pid := by
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hr
      · exact hw.inBindSound u hu name cid hbind
      · exact hw.inBindSound vNode hv name cid hbind
      · exact hw.inBindSound p
          (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) name cid hbind
    rcases horig with ⟨x, hx, hcid, hin0⟩
    rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hr
    · exact ⟨{ e with ty := ty' }, List.mem_cons_self .., hxe ▸ hcid, hxe ▸ hin0⟩
    · exact ⟨x, List.mem_cons_of_mem _ hr, hcid, hin0⟩
  · intro p hp name cid hbind
    have horig : ∃ x ∈ net.chans, x.cid = cid ∧ x.outPid = p.pid := by
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hr
      · exact hw.outBindSound u hu name cid hbind
      · exact hw.outBindSound vNode hv name cid hbind
      · exact hw.outBindSound p
          (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) name cid hbind
    rcases horig with ⟨x, hx, hcid, hout0⟩
    rcases List.mem_cons.1 (hpermC.mem_iff.1 hx) with hxe | hr
    · exact ⟨{ e with ty := ty' }, List.mem_cons_self .., hxe ▸ hcid, hxe ▸ hout0⟩
    · exact ⟨x, List.mem_cons_of_mem _ hr, hcid, hout0⟩
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hr
    · exact htU
    · exact htV
    · have hp_orig : p ∈ net.procs :=
        hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      obtain ⟨Γ, henv, hty⟩ := hw.nodeTyped p hp_orig
      have hp_ne_u : p.pid ≠ u.pid := by
        intro heq
        exact (List.nodup_cons.1 hpidsN).1 (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hr, heq⟩))
      have hp_ne_v : p.pid ≠ vNode.pid := by
        intro heq
        exact (List.nodup_cons.1 (List.nodup_cons.1 hpidsN).2).1 (List.mem_map.2 ⟨p, hr, heq⟩)
      have hresIn : resolveCtx ({ e with ty := ty' } :: restChans) p.inBind =
          resolveCtx net.chans p.inBind := by
        apply resolveCtx_congr
        rintro ⟨name, cid⟩ hmem
        dsimp only
        obtain ⟨x, hx, hcid, hinX⟩ := hw.inBindSound p hp_orig name cid hmem
        have hne : e.cid ≠ cid := by
          intro heq
          have hxe : x = e := edge_eq_of_cid_eq_nodup hw.cidsNodup hx he (hcid.trans heq.symm)
          subst x
          exact hp_ne_v (hinX.symm.trans hin)
        rw [lookupChanTy_cons_ne (e := { e with ty := ty' }) _ hne,
          lookupChanTy_perm hpermC hw.cidsNodup, lookupChanTy_cons_ne _ hne]
      have hresOut : resolveCtx ({ e with ty := ty' } :: restChans) p.outBind =
          resolveCtx net.chans p.outBind := by
        apply resolveCtx_congr
        rintro ⟨name, cid⟩ hmem
        dsimp only
        obtain ⟨x, hx, hcid, houtX⟩ := hw.outBindSound p hp_orig name cid hmem
        have hne : e.cid ≠ cid := by
          intro heq
          have hxe : x = e := edge_eq_of_cid_eq_nodup hw.cidsNodup hx he (hcid.trans heq.symm)
          subst x
          exact hp_ne_u (houtX.symm.trans hout)
        rw [lookupChanTy_cons_ne (e := { e with ty := ty' }) _ hne,
          lookupChanTy_perm hpermC hw.cidsNodup, lookupChanTy_cons_ne _ hne]
      exact ⟨Γ, henv, hresIn.symm ▸ hresOut.symm ▸ hty⟩

/-- Preservation of `WellTypedNet` for `procCall` and `useStored`. -/
theorem wellTypedNet_callOrUse {prog : Program} {net : Network}
    (hw : WellTypedNet prog net) {u : ProcNode} {restProcs : List ProcNode}
    (hpermP : net.procs.Perm (u :: restProcs))
    {sig : ProcSig} {body : Proc} {args : List Expr} {ins outs : List String}
    {vs : List Val} {newInBinds newOutBinds : List (String × ℕ)} {Γ : VarCtx}
    (henv : EnvWellTyped prog u.env Γ)
    (hvarsN : (sig.vars.map Prod.fst).Nodup)
    (hinsN : (sig.ins.map Prod.fst).Nodup)
    (houtsN : (sig.outs.map Prod.fst).Nodup)
    (hdisj : List.Disjoint (sig.ins.map Prod.fst) (sig.outs.map Prod.fst))
    (hbody : HasType prog sig.vars sig.ins sig.outs body)
    (hargs : ExprsHaveTypes prog Γ args (sig.vars.map Prod.snd))
    (heval : evalExprs prog u.env args = some vs)
    (hlenVs : vs.length = sig.vars.length)
    (hli : ins.length = sig.ins.length)
    (hlo : outs.length = sig.outs.length)
    (hpi : (ins.zip (sig.ins.map Prod.snd)).Perm (resolveCtx net.chans u.inBind))
    (hpo : (outs.zip (sig.outs.map Prod.snd)).Perm (resolveCtx net.chans u.outBind))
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
  rcases hrebIn with ⟨_, cidsIn, hcidsInLen, hcidsInPerm, hnewIn⟩
  rcases hrebOut with ⟨_, cidsOut, hcidsOutLen, hcidsOutPerm, hnewOut⟩
  have hnewInFst : newInBinds.map Prod.fst = sig.ins.map Prod.fst := by
    rw [hnewIn, List.map_fst_zip (by simp [hcidsInLen, hli])]
  have hnewOutFst : newOutBinds.map Prod.fst = sig.outs.map Prod.fst := by
    rw [hnewOut, List.map_fst_zip (by simp [hcidsOutLen, hlo])]
  have hnewInSnd : newInBinds.map Prod.snd = cidsIn := by
    rw [hnewIn, List.map_snd_zip (by simp [hcidsInLen, hli])]
  have hnewOutSnd : newOutBinds.map Prod.snd = cidsOut := by
    rw [hnewOut, List.map_snd_zip (by simp [hcidsOutLen, hlo])]
  have hcidsInPermSnd : cidsIn.Perm (u.inBind.map Prod.snd) := by
    have h := hcidsInPerm.map Prod.snd
    rwa [List.map_snd_zip (by omega)] at h
  have hcidsOutPermSnd : cidsOut.Perm (u.outBind.map Prod.snd) := by
    have h := hcidsOutPerm.map Prod.snd
    rwa [List.map_snd_zip (by omega)] at h
  have hinsNodup : ins.Nodup := by
    have h := (hcidsInPerm.map Prod.fst).nodup_iff.2 (hw.inNamesNodup u hu)
    rwa [List.map_fst_zip (by omega)] at h
  have houtsNodup : outs.Nodup := by
    have h := (hcidsOutPerm.map Prod.fst).nodup_iff.2 (hw.outNamesNodup u hu)
    rwa [List.map_fst_zip (by omega)] at h
  have hcidsInTys : cidsIn.map (lookupChanTy net.chans) = sig.ins.map Prod.snd := by
    have h1 : (ins.zip (cidsIn.map (lookupChanTy net.chans))).Perm
        (resolveCtx net.chans u.inBind) := by
      rw [← resolveCtx_zip_eq]
      exact resolveCtx_perm_binds hcidsInPerm
    exact zip_snd_eq_of_perm hinsNodup (by simp [hcidsInLen]) (by simp [hli]) (h1.trans hpi.symm)
  have hcidsOutTys : cidsOut.map (lookupChanTy net.chans) = sig.outs.map Prod.snd := by
    have h1 : (outs.zip (cidsOut.map (lookupChanTy net.chans))).Perm
        (resolveCtx net.chans u.outBind) := by
      rw [← resolveCtx_zip_eq]
      exact resolveCtx_perm_binds hcidsOutPerm
    exact zip_snd_eq_of_perm houtsNodup (by simp [hcidsOutLen]) (by simp [hlo])
      (h1.trans hpo.symm)
  have hresIn : resolveCtx net.chans newInBinds = sig.ins := by
    rw [hnewIn, resolveCtx_zip_eq, hcidsInTys, zip_fst_snd_eq]
  have hresOut : resolveCtx net.chans newOutBinds = sig.outs := by
    rw [hnewOut, resolveCtx_zip_eq, hcidsOutTys, zip_fst_snd_eq]
  obtain ⟨vs', heval', _, hvt'⟩ := evalExprs_sound hw.progTyped henv hargs
  rw [heval] at heval'
  cases heval'
  have henv' : EnvWellTyped prog ((sig.vars.map Prod.fst).zip vs) sig.vars :=
    envWellTyped_of_zip hvarsN hlenVs (fun i h1 h2 ↦ (List.forall₂_iff_get.1 hvt').2 i h1 h2)
  let net' : Network :=
    { procs :=
        { pid := u.pid
          env := (sig.vars.map Prod.fst).zip vs
          inBind := newInBinds
          outBind := newOutBinds
          body := body } :: restProcs
      chans := net.chans
      nextPid := net.nextPid
      nextCid := net.nextCid }
  have hgraph : net'.commGraph = net.commGraph := by
    ext a b
    simp [Network.commGraph_adj_iff, net']
  refine
    { progTyped := hw.progTyped
      pidsNodup := by simpa [List.map_cons] using (hpermP.map ProcNode.pid).nodup_iff.1 hw.pidsNodup
      cidsNodup := hw.cidsNodup
      pidsLt := ?_
      cidsLt := hw.cidsLt
      noSelfLoop := hw.noSelfLoop
      noParallel := hw.noParallel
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
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hr
    · exact hw.pidsLt u hu
    · exact hw.pidsLt p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr))
  · intro e he
    obtain ⟨p, hp, hpid, name, hbind⟩ := hw.outEndpoint e he
    rcases List.mem_cons.1 (hpermP.mem_iff.1 hp) with rfl | hr
    · have hcid : e.cid ∈ newOutBinds.map Prod.snd := by
        rw [hnewOutSnd]
        exact hcidsOutPermSnd.mem_iff.2 (mem_snd_of_mem_pair hbind)
      rcases List.mem_map.1 hcid with ⟨⟨n', c'⟩, hm, rfl⟩
      exact ⟨_, List.mem_cons_self .., hpid, n', hm⟩
    · exact ⟨p, List.mem_cons_of_mem _ hr, hpid, name, hbind⟩
  · intro e he
    obtain ⟨p, hp, hpid, name, hbind⟩ := hw.inEndpoint e he
    rcases List.mem_cons.1 (hpermP.mem_iff.1 hp) with rfl | hr
    · have hcid : e.cid ∈ newInBinds.map Prod.snd := by
        rw [hnewInSnd]
        exact hcidsInPermSnd.mem_iff.2 (mem_snd_of_mem_pair hbind)
      rcases List.mem_map.1 hcid with ⟨⟨n', c'⟩, hm, rfl⟩
      exact ⟨_, List.mem_cons_self .., hpid, n', hm⟩
    · exact ⟨p, List.mem_cons_of_mem _ hr, hpid, name, hbind⟩
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hr
    · simpa [hnewInFst] using hinsN
    · exact hw.inNamesNodup p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr))
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hr
    · simpa [hnewInSnd] using hcidsInPermSnd.nodup_iff.2 (hw.inCidsNodup u hu)
    · exact hw.inCidsNodup p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr))
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hr
    · simpa [hnewOutFst] using houtsN
    · exact hw.outNamesNodup p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr))
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hr
    · simpa [hnewOutSnd] using hcidsOutPermSnd.nodup_iff.2 (hw.outCidsNodup u hu)
    · exact hw.outCidsNodup p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr))
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hr
    · simpa [hnewInFst, hnewOutFst] using hdisj
    · exact hw.inOutNamesDisjoint p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr))
  · intro p hp name cid hbind
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hr
    · have hcid : cid ∈ u.inBind.map Prod.snd :=
        hcidsInPermSnd.mem_iff.1 (hnewInSnd ▸ mem_snd_of_mem_pair hbind)
      rcases List.mem_map.1 hcid with ⟨⟨n', c'⟩, hm, rfl⟩
      exact hw.inBindSound u hu n' c' hm
    · exact hw.inBindSound p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr)) name cid hbind
  · intro p hp name cid hbind
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hr
    · have hcid : cid ∈ u.outBind.map Prod.snd :=
        hcidsOutPermSnd.mem_iff.1 (hnewOutSnd ▸ mem_snd_of_mem_pair hbind)
      rcases List.mem_map.1 hcid with ⟨⟨n', c'⟩, hm, rfl⟩
      exact hw.outBindSound u hu n' c' hm
    · exact hw.outBindSound p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr)) name cid hbind
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hr
    · exact ⟨sig.vars, henv', hresIn.symm ▸ hresOut.symm ▸ hbody⟩
    · exact hw.nodeTyped p (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr))

/-!
## Graph-Splitting Helpers for `redirectEdges`
-/

/-- Endpoints of `redirectOneEdge e oldPid newPid inCids outCids` project back to `e`'s
endpoints under `newPid ↦ oldPid` when `e`'s original endpoints are distinct from `newPid`. -/
theorem redirectOneEdge_proj {e : ChanEdge} (oldPid : ℕ) {newPid : ℕ} (inCids outCids : List ℕ)
    (hout : e.outPid ≠ newPid) (hin : e.inPid ≠ newPid) :
    (if (redirectOneEdge e oldPid newPid inCids outCids).outPid = newPid then oldPid
      else (redirectOneEdge e oldPid newPid inCids outCids).outPid) = e.outPid ∧
    (if (redirectOneEdge e oldPid newPid inCids outCids).inPid = newPid then oldPid
      else (redirectOneEdge e oldPid newPid inCids outCids).inPid) = e.inPid := by
  constructor
  · simp only [redirectOneEdge]
    by_cases h1 : (e.outPid == oldPid && outCids.contains e.cid) = true
    · simp only [h1, ↓reduceIte]
      rw [Bool.and_eq_true] at h1
      exact (beq_iff_eq.1 h1.1).symm
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, hout]
  · simp only [redirectOneEdge]
    by_cases h1 : (e.inPid == oldPid && inCids.contains e.cid) = true
    · simp only [h1, ↓reduceIte]
      rw [Bool.and_eq_true] at h1
      exact (beq_iff_eq.1 h1.1).symm
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, hin]

/-- Undirected communication graph of a raw channel list. -/
@[expose]
def chansGraph (cs : List ChanEdge) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ ∃ e ∈ cs,
    (e.outPid = u ∧ e.inPid = v) ∨ (e.outPid = v ∧ e.inPid = u)
  symm := ⟨fun _ _ ⟨hne, e, he, h⟩ ↦ ⟨hne.symm, e, he, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `chansGraph`. -/
theorem chansGraph_adj_iff (cs : List ChanEdge) (u v : ℕ) :
    (chansGraph cs).Adj u v ↔
      u ≠ v ∧ ∃ e ∈ cs, (e.outPid = u ∧ e.inPid = v) ∨ (e.outPid = v ∧ e.inPid = u) :=
  Iff.rfl

/-- `chansGraph net.chans` coincides with `net.commGraph`. -/
theorem chansGraph_eq_commGraph (net : Network) : chansGraph net.chans = net.commGraph := by
  ext a b
  exact (chansGraph_adj_iff net.chans a b).trans Network.commGraph_adj_iff.symm

/-- `redirectEdges` induces a valid `IsVertexSplit` from `chansGraph cs`. -/
theorem isVertexSplit_redirectEdges {cs : List ChanEdge} {oldPid newPid : ℕ}
    {inCids outCids : List ℕ}
    (hne : oldPid ≠ newPid)
    (hnoLoop : ∀ e ∈ cs, e.outPid ≠ e.inPid)
    (hnoPar : ∀ e₁ ∈ cs, ∀ e₂ ∈ cs,
      (e₁.outPid = e₂.outPid ∧ e₁.inPid = e₂.inPid) ∨
      (e₁.outPid = e₂.inPid ∧ e₁.inPid = e₂.outPid) → e₁ = e₂)
    (hlt : ∀ e ∈ cs, e.outPid ≠ newPid ∧ e.inPid ≠ newPid) :
    IsVertexSplit (chansGraph cs)
      (chansGraph (redirectEdges cs oldPid newPid inCids outCids)) oldPid newPid where
  hne := hne.symm
  fresh := by
    rintro z ⟨_, e, he, hd⟩
    rcases hd with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact (hlt e he).1 h1
    · exact (hlt e he).2 h2
  noBridge := by
    rintro ⟨_, e', he', hdir⟩
    rw [redirectEdges_eq_map] at he'
    rcases List.mem_map.1 he' with ⟨e, he, rfl⟩
    have hproj := redirectOneEdge_proj oldPid inCids outCids (hlt e he).1 (hlt e he).2
    rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hproj
      simp only [hne, ↓reduceIte] at hproj
      exact hnoLoop e he (hproj.1.symm.trans hproj.2)
    · rw [h1, h2] at hproj
      simp only [hne, ↓reduceIte] at hproj
      exact hnoLoop e he (hproj.1.symm.trans hproj.2)
  proj := by
    intro a b ⟨_, e', he', hdir⟩
    rw [redirectEdges_eq_map] at he'
    rcases List.mem_map.1 he' with ⟨e, he, rfl⟩
    have hproj := redirectOneEdge_proj oldPid inCids outCids (hlt e he).1 (hlt e he).2
    rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hproj
      refine ⟨?_, e, he, Or.inl ⟨hproj.1.symm, hproj.2.symm⟩⟩
      rw [hproj.1, hproj.2]
      exact hnoLoop e he
    · rw [h1, h2] at hproj
      refine ⟨?_, e, he, Or.inr ⟨hproj.1.symm, hproj.2.symm⟩⟩
      rw [hproj.1, hproj.2]
      exact (hnoLoop e he).symm
  disjoint := by
    intro z ⟨⟨_, r₁, hr₁, hd₁⟩, ⟨_, r₂, hr₂, hd₂⟩⟩
    rw [redirectEdges_eq_map] at hr₁ hr₂
    rcases List.mem_map.1 hr₁ with ⟨e₁, he₁, rfl⟩
    rcases List.mem_map.1 hr₂ with ⟨e₂, he₂, rfl⟩
    have hp₁ := redirectOneEdge_proj oldPid inCids outCids (hlt e₁ he₁).1 (hlt e₁ he₁).2
    have hp₂ := redirectOneEdge_proj oldPid inCids outCids (hlt e₂ he₂).1 (hlt e₂ he₂).2
    have hz : z ≠ newPid := by
      intro hz'; subst hz'
      rcases hd₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hp₁; simp only [hne, ↓reduceIte] at hp₁
        exact hnoLoop e₁ he₁ (hp₁.1.symm.trans hp₁.2)
      · rw [h1, h2] at hp₁; simp only [hne, ↓reduceIte] at hp₁
        exact hnoLoop e₁ he₁ (hp₁.1.symm.trans hp₁.2)
    have hend₁ : (e₁.outPid = oldPid ∧ e₁.inPid = z) ∨ (e₁.outPid = z ∧ e₁.inPid = oldPid) := by
      rcases hd₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hp₁; simp only [hne, hz, ↓reduceIte] at hp₁
        exact Or.inl ⟨hp₁.1.symm, hp₁.2.symm⟩
      · rw [h1, h2] at hp₁; simp only [hne, hz, ↓reduceIte] at hp₁
        exact Or.inr ⟨hp₁.1.symm, hp₁.2.symm⟩
    have hend₂ : (e₂.outPid = oldPid ∧ e₂.inPid = z) ∨ (e₂.outPid = z ∧ e₂.inPid = oldPid) := by
      rcases hd₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hp₂; simp only [hz, ↓reduceIte] at hp₂
        exact Or.inl ⟨hp₂.1.symm, hp₂.2.symm⟩
      · rw [h1, h2] at hp₂; simp only [hz, ↓reduceIte] at hp₂
        exact Or.inr ⟨hp₂.1.symm, hp₂.2.symm⟩
    have heq : e₁ = e₂ := by
      apply hnoPar e₁ he₁ e₂ he₂
      rcases hend₁ with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hend₂ with ⟨c, d⟩ | ⟨c, d⟩
      · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
      · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
      · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
      · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
    subst heq
    rcases hd₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hd₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hne (h1.symm.trans h3)
    · exact hz (h2.symm.trans h4)
    · exact hz (h1.symm.trans h3)
    · exact hne (h2.symm.trans h4)

/-- `noParallel` is preserved across `redirectEdges`. -/
theorem noParallel_redirectEdges {cs : List ChanEdge} {oldPid newPid : ℕ}
    {inCids outCids : List ℕ}
    (hnoPar : ∀ e₁ ∈ cs, ∀ e₂ ∈ cs,
      (e₁.outPid = e₂.outPid ∧ e₁.inPid = e₂.inPid) ∨
      (e₁.outPid = e₂.inPid ∧ e₁.inPid = e₂.outPid) → e₁ = e₂)
    (hlt : ∀ e ∈ cs, e.outPid ≠ newPid ∧ e.inPid ≠ newPid) :
    ∀ r₁ ∈ redirectEdges cs oldPid newPid inCids outCids,
    ∀ r₂ ∈ redirectEdges cs oldPid newPid inCids outCids,
      (r₁.outPid = r₂.outPid ∧ r₁.inPid = r₂.inPid) ∨
      (r₁.outPid = r₂.inPid ∧ r₁.inPid = r₂.outPid) → r₁ = r₂ := by
  intro r₁ hr₁ r₂ hr₂ hdir
  rw [redirectEdges_eq_map] at hr₁ hr₂
  rcases List.mem_map.1 hr₁ with ⟨e₁, he₁, rfl⟩
  rcases List.mem_map.1 hr₂ with ⟨e₂, he₂, rfl⟩
  have hp₁ := redirectOneEdge_proj oldPid inCids outCids (hlt e₁ he₁).1 (hlt e₁ he₁).2
  have hp₂ := redirectOneEdge_proj oldPid inCids outCids (hlt e₂ he₂).1 (hlt e₂ he₂).2
  have heq : e₁ = e₂ := by
    apply hnoPar e₁ he₁ e₂ he₂
    rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hp₁
      exact Or.inl ⟨hp₁.1.symm.trans hp₂.1, hp₁.2.symm.trans hp₂.2⟩
    · rw [h1, h2] at hp₁
      exact Or.inr ⟨hp₁.1.symm.trans hp₂.2, hp₁.2.symm.trans hp₂.1⟩
  subst heq
  rfl

/-- `noSelfLoop` is preserved across `redirectEdges`. -/
theorem noSelfLoop_redirectEdges {cs : List ChanEdge} {oldPid newPid : ℕ}
    {inCids outCids : List ℕ}
    (hnoLoop : ∀ e ∈ cs, e.outPid ≠ e.inPid)
    (hlt : ∀ e ∈ cs, e.outPid ≠ newPid ∧ e.inPid ≠ newPid) :
    ∀ r ∈ redirectEdges cs oldPid newPid inCids outCids, r.outPid ≠ r.inPid := by
  intro r hr heq
  rw [redirectEdges_eq_map] at hr
  rcases List.mem_map.1 hr with ⟨e, he, rfl⟩
  have hp := redirectOneEdge_proj oldPid inCids outCids (hlt e he).1 (hlt e he).2
  rw [heq] at hp
  exact hnoLoop e he (hp.1.symm.trans hp.2)

end Papers.arxiv_2605_09491
