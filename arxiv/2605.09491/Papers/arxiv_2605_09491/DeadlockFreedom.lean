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

public import Papers.arxiv_2605_09491.Semantics
public import Papers.arxiv_2605_09491.GraphTopology

/-!
# Deadlock Freedom and Polarity Safety for CaMPL

This module proves the progress and polarity-safety metatheorems for CaMPL (`arXiv:2605.09491`
§1, lines 192–197; §4.1, lines 346–349; §5, line 522):

- `evalExpr_sound` and `evalExprs_sound`: well-typed sequential expressions always evaluate
  to well-typed runtime values.
- `polarized_no_both_get_on_edge`: in any well-typed polarized CaMPL network, two processes
  connected by a channel cannot both execute `get` on that channel (contrasting directly with
  the polarity-free deadlock of Appendix B, `unpolarized_both_get_deadlocked`).
- `deadlock_freedom`: every well-typed closed CaMPL network (`WellTypedNet prog net`) is either
  halted (`net.IsHalted`) or admits a transition in `camplLTS prog` — including networks with
  `race`, higher-order `Store`/`use`, and recursive protocols.

All declarations live inside `namespace Papers.arxiv_2605_09491` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_09491

/-!
## List, Context, and Evaluation Helpers
-/

/-- Lifting a permutation across `List.map`: any permutation of `l.map f` arises from a
permutation of `l`. -/
theorem exists_perm_of_map_perm {α β : Type*} (f : α → β) {l : List α} {m : List β}
    (h : (l.map f).Perm m) : ∃ l' : List α, l.Perm l' ∧ l'.map f = m := by
  generalize hm : l.map f = l0 at h
  induction h generalizing l with
  | nil =>
    cases l with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons _ _ => simp at hm
  | @cons x l₁ l₂ _ ih =>
    cases l with
    | nil => simp at hm
    | cons a as =>
      simp only [List.map_cons, List.cons.injEq] at hm
      rcases hm with ⟨hfx, hmap⟩
      obtain ⟨as', hperm, hmap'⟩ := ih hmap
      exact ⟨a :: as', hperm.cons a, by simp [hfx, hmap']⟩
  | @swap x y l₁ =>
    cases l with
    | nil => simp at hm
    | cons a l' =>
      cases l' with
      | nil => simp at hm
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at hm
        rcases hm with ⟨hfa, hfb, hmap⟩
        exact ⟨b :: a :: bs, List.Perm.swap b a bs, by simp [hfa, hfb, hmap]⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨l₁, hp₁, hm₁⟩ := ih₁ hm
    obtain ⟨l₂, hp₂, hm₂⟩ := ih₂ hm₁
    exact ⟨l₂, hp₁.trans hp₂, hm₂⟩

/-- If `e ∈ chans` and channel IDs are unique, `lookupChanTy chans e.cid = e.ty`. -/
theorem lookupChanTy_of_mem {chans : List ChanEdge}
    (hnodup : (chans.map ChanEdge.cid).Nodup) {e : ChanEdge} (he : e ∈ chans) :
    lookupChanTy chans e.cid = e.ty :=
  lookupChanTy_eq_ty_of_mem_nodup hnodup he

/-- `resolveCtx` commutes with list permutations. -/
theorem resolveCtx_perm (chans : List ChanEdge) {b₁ b₂ : List (String × ℕ)}
    (h : b₁.Perm b₂) : (resolveCtx chans b₁).Perm (resolveCtx chans b₂) :=
  resolveCtx_perm_of_perm h

/-- If `(name, cid) ∈ binds` and `e ∈ chans` with `e.cid = cid`, then `(name, e.ty)` appears in
`resolveCtx chans binds`. -/
theorem mem_resolveCtx_of_mem {chans : List ChanEdge}
    (hnodup : (chans.map ChanEdge.cid).Nodup) {binds : List (String × ℕ)}
    {name : String} {cid : ℕ} {e : ChanEdge}
    (hb : (name, cid) ∈ binds) (he : e ∈ chans) (hcid : e.cid = cid) :
    (name, e.ty) ∈ resolveCtx chans binds := by
  have hmem : (name, lookupChanTy chans cid) ∈ resolveCtx chans binds :=
    List.mem_map.2 ⟨(name, cid), hb, rfl⟩
  rw [← hcid, lookupChanTy_of_mem hnodup he] at hmem
  exact hmem

/-- If `(name, ty) ∈ resolveCtx chans binds`, there is a `cid` with `(name, cid) ∈ binds` and
`lookupChanTy chans cid = ty`. -/
theorem exists_bind_of_mem_resolveCtx {chans : List ChanEdge} {binds : List (String × ℕ)}
    {name : String} {ty : ChanType} (h : (name, ty) ∈ resolveCtx chans binds) :
    ∃ cid, (name, cid) ∈ binds ∧ lookupChanTy chans cid = ty := by
  rcases List.mem_map.1 h with ⟨⟨n, cid⟩, hmem, heq⟩
  simp only [Prod.mk.injEq] at heq
  exact ⟨cid, heq.1 ▸ hmem, heq.2⟩

/-- Uniqueness of values in an association list with distinct keys. -/
theorem eq_of_mem_of_nodup_fst {α : Type*} {l : List (String × α)}
    (hnodup : (l.map Prod.fst).Nodup) {k : String} {v₁ v₂ : α}
    (h₁ : (k, v₁) ∈ l) (h₂ : (k, v₂) ∈ l) : v₁ = v₂ := by
  induction l with
  | nil => cases h₁
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.1 h₁ with rfl | h₁' <;> rcases List.mem_cons.1 h₂ with h2eq | h₂'
    · exact (Prod.mk.inj h2eq).2.symm
    · exfalso
      exact hnodup.1 (List.mem_map.2 ⟨(k, v₂), h₂', rfl⟩)
    · exfalso
      have hk : hd.1 = k := (Prod.mk.inj h2eq).1.symm
      exact hnodup.1 (hk ▸ List.mem_map.2 ⟨(k, v₁), h₁', rfl⟩)
    · exact ih hnodup.2 h₁' h₂'

/-- Uniqueness of keys in a binding list with distinct channel IDs. -/
theorem eq_of_mem_of_nodup_snd {α : Type*} {l : List (α × ℕ)}
    (hnodup : (l.map Prod.snd).Nodup) {v₁ v₂ : α} {cid : ℕ}
    (h₁ : (v₁, cid) ∈ l) (h₂ : (v₂, cid) ∈ l) : v₁ = v₂ := by
  induction l with
  | nil => cases h₁
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.1 h₁ with rfl | h₁' <;> rcases List.mem_cons.1 h₂ with h2eq | h₂'
    · exact (Prod.mk.inj h2eq).1.symm
    · exfalso
      exact hnodup.1 (List.mem_map.2 ⟨(v₂, cid), h₂', rfl⟩)
    · exfalso
      have hc : hd.2 = cid := (Prod.mk.inj h2eq).2.symm
      exact hnodup.1 (hc ▸ List.mem_map.2 ⟨(v₁, cid), h₁', rfl⟩)
    · exact ih hnodup.2 h₁' h₂'

/-- Extending a well-typed runtime environment with a matching `(x, v)` preserves `EnvWellTyped`. -/
theorem envWellTyped_cons {prog : Program} {env : ValEnv} {Γ : VarCtx}
    {x : String} {v : Val} {a : SeqType}
    (henv : EnvWellTyped prog env Γ) (hv : ValHasType prog v a) :
    EnvWellTyped prog ((x, v) :: env) ((x, a) :: Γ) := by
  intro y b hy
  by_cases hxy : x = y
  · subst hxy
    rw [assocLookup_cons_self] at hy ⊢
    exact ⟨v, rfl, Option.some.inj hy ▸ hv⟩
  · rw [assocLookup_cons_ne hxy] at hy ⊢
    exact henv y b hy

/-- If `prog.lookupProc name = some d`, then `d ∈ prog.procs`. -/
theorem mem_procs_of_lookupProc {prog : Program} {name : String} {d : ProcDef}
    (h : prog.lookupProc name = some d) : d ∈ prog.procs :=
  Program.mem_of_lookupProc h

/-- If `lookupHandle k name a h = some nextTy`, then `lookupBranches` returns a list containing
`(h, nextTy)`. -/
theorem mem_lookupBranches_of_lookupHandle {penv : ProtoEnv} {k : ProtoKind} {name h : String}
    {a : SeqType} {nextTy : ChanType}
    (hlook : penv.lookupHandle k name a h = some nextTy) :
    ∃ pbs, penv.lookupBranches k name a = some pbs ∧ (h, nextTy) ∈ pbs :=
  ProtoEnv.exists_lookupBranches_of_lookupHandle hlook

mutual
  private theorem evalExpr_sound_go {prog : Program} {env : ValEnv} {Γ : VarCtx}
      (hprog : ProgWellTyped prog) (henv : EnvWellTyped prog env Γ) :
      (e : Expr) → {a : SeqType} → ExprHasType prog Γ e a →
        ∃ v, evalExpr prog env e = some v ∧ ValHasType prog v a
    | .eVar x, _, .eVar h => by simpa [evalExpr_eVar] using henv x _ h
    | .eInt n, _, .eInt _ => ⟨.vInt n, evalExpr_eInt .., .vInt n⟩
    | .eChar c, _, .eChar _ => ⟨.vChar c, evalExpr_eChar .., .vChar c⟩
    | .eUnit, _, .eUnit => ⟨.vUnit, evalExpr_eUnit .., .vUnit⟩
    | .eStore sig body, _, .eStore h1 h2 h3 h4 h5 =>
      ⟨.vProc sig body, evalExpr_eStore .., .vProc h1 h2 h3 h4 h5⟩
    | .eStoreNamed _, _, .eStoreNamed hlook => by
      have hd := hprog _ (mem_procs_of_lookupProc hlook)
      exact ⟨.vProc _ _, by simp [evalExpr_eStoreNamed, hlook],
        .vProc hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2⟩
    | .eList es, _, .eList hlist => by
      obtain ⟨vs, heval, hvt⟩ := evalExprList_sound_go hprog henv es hlist
      exact ⟨.vList vs, by simp [evalExpr_eList, heval], .vList hvt⟩

  private theorem evalExprList_sound_go {prog : Program} {env : ValEnv} {Γ : VarCtx}
      (hprog : ProgWellTyped prog) (henv : EnvWellTyped prog env Γ) :
      (es : List Expr) → {a : SeqType} → ExprListSameType prog Γ es a →
        ∃ vs, es.mapM (evalExpr prog env) = some vs ∧ ValListHasType prog vs a
    | [], _, .nil a => ⟨[], rfl, .nil a⟩
    | e :: es, _, .cons he hes => by
      obtain ⟨v, hv, hvt⟩ := evalExpr_sound_go hprog henv e he
      obtain ⟨vs, hvs, hvts⟩ := evalExprList_sound_go hprog henv es hes
      refine ⟨v :: vs, ?_, .cons hvt hvts⟩
      simp only [List.mapM_cons, hv, hvs]
      rfl
end

/-- Soundness of expression evaluation against `ExprHasType`. -/
theorem evalExpr_sound {prog : Program} {env : ValEnv} {Γ : VarCtx}
    (hprog : ProgWellTyped prog) (henv : EnvWellTyped prog env Γ)
    {e : Expr} {a : SeqType} (he : ExprHasType prog Γ e a) :
    ∃ v, evalExpr prog env e = some v ∧ ValHasType prog v a :=
  evalExpr_sound_go hprog henv e he

/-- Soundness of evaluating an argument list against `ExprsHaveTypes`. -/
theorem evalExprs_sound {prog : Program} {env : ValEnv} {Γ : VarCtx}
    (hprog : ProgWellTyped prog) (henv : EnvWellTyped prog env Γ) :
    ∀ {es : List Expr} {as : List SeqType}, ExprsHaveTypes prog Γ es as →
      ∃ vs, evalExprs prog env es = some vs ∧ vs.length = as.length ∧
        List.Forall₂ (ValHasType prog) vs as := by
  intro es as h
  induction es generalizing as with
  | nil =>
    cases h
    exact ⟨[], rfl, rfl, .nil⟩
  | cons e es ih =>
    cases h with
    | cons he hes =>
      obtain ⟨v, hv, hvt⟩ := evalExpr_sound hprog henv he
      obtain ⟨vs, hvs, hlen, hall⟩ := ih hes
      refine ⟨v :: vs, ?_, by simp [hlen], .cons hvt hall⟩
      simp only [evalExprs_cons, hv, hvs]
      rfl

private lemma list_zip_map_fst_snd {α β : Type*} (l : List (α × β)) :
    (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp [ih]

/-- Lifting a `resolveCtx` permutation to `RebindChannels`. -/
theorem exists_rebindChannels {chans : List ChanEdge} {binds : List (String × ℕ)}
    {actualNames paramNames : List String} {tys : List ChanType}
    (hlen₁ : actualNames.length = paramNames.length)
    (hlen₂ : actualNames.length = tys.length)
    (hperm : (actualNames.zip tys).Perm (resolveCtx chans binds)) :
    ∃ newBinds, RebindChannels binds actualNames paramNames newBinds := by
  obtain ⟨binds', hbperm, hres⟩ := exists_perm_of_map_perm
    (fun p : String × ℕ ↦ (p.1, lookupChanTy chans p.2)) hperm.symm
  have hfst : binds'.map Prod.fst = actualNames := by
    have h1 := congrArg (List.map Prod.fst) hres
    simp only [List.map_map, Function.comp_def] at h1
    change binds'.map Prod.fst = (actualNames.zip tys).map Prod.fst at h1
    rw [List.map_fst_zip (by omega)] at h1
    exact h1
  let cids := binds'.map Prod.snd
  have hcids_len : cids.length = actualNames.length := by
    simp [cids, ← hfst]
  have hzip : actualNames.zip cids = binds' := by
    rw [← hfst]
    exact list_zip_map_fst_snd binds'
  exact ⟨paramNames.zip cids, hlen₁, cids, hcids_len, hzip ▸ hbperm.symm, rfl⟩

/-- Lifting a context split `resolveCtx chans binds ~ ctx₁ ++ ctx₂` back to `binds`. -/
theorem exists_bind_split {chans : List ChanEdge} {binds : List (String × ℕ)}
    {ctx₁ ctx₂ : ChanCtx} (hperm : (resolveCtx chans binds).Perm (ctx₁ ++ ctx₂)) :
    ∃ b₁ b₂ : List (String × ℕ),
      binds.Perm (b₁ ++ b₂) ∧
      b₁.map Prod.fst = ctx₁.map Prod.fst ∧
      b₂.map Prod.fst = ctx₂.map Prod.fst ∧
      resolveCtx chans b₁ = ctx₁ ∧
      resolveCtx chans b₂ = ctx₂ := by
  obtain ⟨binds', hbperm, hres⟩ := exists_perm_of_map_perm
    (fun p : String × ℕ ↦ (p.1, lookupChanTy chans p.2)) hperm
  let b₁ := binds'.take ctx₁.length
  let b₂ := binds'.drop ctx₁.length
  have hcat : b₁ ++ b₂ = binds' := List.take_append_drop ctx₁.length binds'
  have hres₁ : resolveCtx chans b₁ = ctx₁ := by
    have htake := congrArg (List.take ctx₁.length) hres
    simp only [← List.map_take, List.take_left'] at htake
    exact htake
  have hres₂ : resolveCtx chans b₂ = ctx₂ := by
    have hdrop := congrArg (List.drop ctx₁.length) hres
    simp only [← List.map_drop, List.drop_left'] at hdrop
    exact hdrop
  refine ⟨b₁, b₂, hcat ▸ hbperm, ?_, ?_, hres₁, hres₂⟩
  · simpa [resolveCtx_map_fst] using congrArg (List.map Prod.fst) hres₁
  · simpa [resolveCtx_map_fst] using congrArg (List.map Prod.fst) hres₂

/-- Extract a single `(ch, cid)` binding matching a permutation of `resolveCtx`. -/
theorem exists_bind_cons {chans : List ChanEdge} {binds : List (String × ℕ)}
    {ch : String} {ty : ChanType} {rest : ChanCtx}
    (hperm : (resolveCtx chans binds).Perm ((ch, ty) :: rest)) :
    ∃ cid restB, binds.Perm ((ch, cid) :: restB) ∧
      lookupChanTy chans cid = ty ∧ resolveCtx chans restB = rest := by
  obtain ⟨binds', hbperm, hres⟩ := exists_perm_of_map_perm
    (fun p : String × ℕ ↦ (p.1, lookupChanTy chans p.2)) hperm
  cases binds' with
  | nil => simp at hres
  | cons hd tl =>
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hres
    rcases hd with ⟨n, cid⟩
    rcases hres with ⟨⟨rfl, hty⟩, htl⟩
    exact ⟨cid, tl, hbperm, hty, htl⟩

/-- Helper to permute two distinct elements to the front of a list. -/
theorem perm_two_of_mem_ne {α : Type*} {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    ∃ rest, l.Perm (a :: b :: rest) := by
  classical
  have hp₁ : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
  have hb' : b ∈ l.erase a := (List.mem_erase_of_ne hne.symm).2 hb
  have hp₂ : (l.erase a).Perm (b :: (l.erase a).erase b) := List.perm_cons_erase hb'
  exact ⟨(l.erase a).erase b, hp₁.trans (hp₂.cons a)⟩

/-- Helper to permute three pairwise distinct elements to the front of a list. -/
theorem perm_three_of_mem_ne {α : Type*} {l : List α} {a b c : α}
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ rest, l.Perm (a :: b :: c :: rest) := by
  classical
  obtain ⟨r₁, hp₁⟩ := perm_two_of_mem_ne ha hb hab
  have hc' : c ∈ r₁ := by
    have hc1 : c ∈ a :: b :: r₁ := hp₁.mem_iff.1 hc
    simp only [List.mem_cons] at hc1
    rcases hc1 with rfl | rfl | hmem
    · exact False.elim (hac rfl)
    · exact False.elim (hbc rfl)
    · exact hmem
  have hp₂ : r₁.Perm (c :: r₁.erase c) := List.perm_cons_erase hc'
  exact ⟨r₁.erase c, hp₁.trans ((hp₂.cons b).cons a)⟩

/-!
## Polarity Safety & Deadlock Freedom (`deadlock_freedom`)
-/

private lemma mem_fst_of_mem {α : Type*} {l : List (String × α)} {k : String} {v : α}
    (h : (k, v) ∈ l) : k ∈ l.map Prod.fst :=
  List.mem_map.2 ⟨(k, v), h, rfl⟩

/-- Polarity safety theorem (contrasting with Appendix B `unpolarized_both_get_deadlocked`):
in any well-typed CaMPL network, two processes connected by a channel `e` cannot both have
head command `get` on `e`. -/
theorem polarized_no_both_get_on_edge {prog : Program} {net : Network}
    (hw : WellTypedNet prog net) {e : ChanEdge} (he : e ∈ net.chans)
    {u vNode : ProcNode} (hu : u ∈ net.procs) (hv : vNode ∈ net.procs)
    {chU chV xU xV : String} {kU kV : Proc}
    (hbu : (chU, e.cid) ∈ u.outBind) (hbv : (chV, e.cid) ∈ vNode.inBind) :
    ¬ (u.body = .get chU xU kU ∧ vNode.body = .get chV xV kV) := by
  rintro ⟨hbodyU, hbodyV⟩
  obtain ⟨ΓU, _, htyU⟩ := hw.nodeTyped u hu
  obtain ⟨ΓV, _, htyV⟩ := hw.nodeTyped vNode hv
  rw [hbodyU] at htyU
  rw [hbodyV] at htyV
  have hmemU : (chU, e.ty) ∈ resolveCtx net.chans u.outBind :=
    mem_resolveCtx_of_mem hw.cidsNodup hbu he rfl
  have hmemV : (chV, e.ty) ∈ resolveCtx net.chans vNode.inBind :=
    mem_resolveCtx_of_mem hw.cidsNodup hbv he rfl
  have hdisjU := hw.inOutNamesDisjoint u hu
  have hdisjV := hw.inOutNamesDisjoint vNode hv
  have hnodupU : ((resolveCtx net.chans u.outBind).map Prod.fst).Nodup := by
    simpa [resolveCtx_map_fst] using hw.outNamesNodup u hu
  have hnodupV : ((resolveCtx net.chans vNode.inBind).map Prod.fst).Nodup := by
    simpa [resolveCtx_map_fst] using hw.inNamesNodup vNode hv
  cases htyU with
  | getIn hpermU _ =>
    have hchIn : chU ∈ u.inBind.map Prod.fst := by
      have hm := hpermU.mem_iff.2 (List.mem_cons_self ..)
      simpa [resolveCtx_map_fst] using mem_fst_of_mem hm
    exact hdisjU hchIn (mem_fst_of_mem hbu)
  | getOut hpermU _ =>
    have hmU : (chU, ChanType.get _ _) ∈ resolveCtx net.chans u.outBind :=
      hpermU.mem_iff.2 (List.mem_cons_self ..)
    have hety_get : e.ty = .get _ _ := eq_of_mem_of_nodup_fst hnodupU hmemU hmU
    cases htyV with
    | getIn hpermV _ =>
      have hmV : (chV, ChanType.put _ _) ∈ resolveCtx net.chans vNode.inBind :=
        hpermV.mem_iff.2 (List.mem_cons_self ..)
      have hety_put : e.ty = .put _ _ := eq_of_mem_of_nodup_fst hnodupV hmemV hmV
      rw [hety_get] at hety_put
      cases hety_put
    | getOut hpermV _ =>
      have hchOut : chV ∈ vNode.outBind.map Prod.fst := by
        have hm := hpermV.mem_iff.2 (List.mem_cons_self ..)
        simpa [resolveCtx_map_fst] using mem_fst_of_mem hm
      exact hdisjV (mem_fst_of_mem hbv) hchOut

private def primaryChanName : Proc → Option String
  | .halt ch => some ch
  | .close ch _ => some ch
  | .neg ch _ _ => some ch
  | .put ch _ _ => some ch
  | .get ch _ _ => some ch
  | .fork ch _ _ _ _ _ _ _ _ => some ch
  | .split ch _ _ _ => some ch
  | .hput ch _ _ => some ch
  | .hcase ch _ => some ch
  | .race ((ch, _) :: _) => some ch
  | _ => none

private lemma proc_eq_of_pid_eq {procs : List ProcNode}
    (hnodup : (procs.map ProcNode.pid).Nodup) {u v : ProcNode}
    (hu : u ∈ procs) (hv : v ∈ procs) (heq : u.pid = v.pid) : u = v := by
  induction procs with
  | nil => cases hu
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.1 hu with rfl | hu' <;> rcases List.mem_cons.1 hv with rfl | hv'
    · rfl
    · exact False.elim (hnodup.1 (heq ▸ List.mem_map_of_mem hv'))
    · exact False.elim (hnodup.1 (heq.symm ▸ List.mem_map_of_mem hu'))
    · exact ih hnodup.2 hu' hv'

private lemma primaryChan_has_edge {prog : Program} {net : Network}
    (hw : WellTypedNet prog net) {u : ProcNode} (hu : u ∈ net.procs)
    (hno_plug : ∀ ch ty i₁ o₁ p₁ i₂ o₂ p₂, u.body ≠ .plug ch ty i₁ o₁ p₁ i₂ o₂ p₂)
    (hno_call : ∀ fn a i o, u.body ≠ .call fn a i o)
    (hno_use : ∀ e a i o, u.body ≠ .use e a i o)
    (hno_ident : ∀ c₁ c₂, u.body ≠ .ident c₁ c₂) :
    ∃ ch e, primaryChanName u.body = some ch ∧ e ∈ net.chans ∧
      ((e.outPid = u.pid ∧ (ch, e.cid) ∈ u.outBind) ∨
       (e.inPid = u.pid ∧ (ch, e.cid) ∈ u.inBind)) := by
  obtain ⟨Γ, _, hty⟩ := hw.nodeTyped u hu
  have fromIn : ∀ {b : Proc} {ch : String} {ty : ChanType},
      (ch, ty) ∈ resolveCtx net.chans u.inBind →
      primaryChanName b = some ch →
      ∃ ch' e, primaryChanName b = some ch' ∧ e ∈ net.chans ∧
        ((e.outPid = u.pid ∧ (ch', e.cid) ∈ u.outBind) ∨
         (e.inPid = u.pid ∧ (ch', e.cid) ∈ u.inBind)) := by
    intro b ch ty hmem hprim
    obtain ⟨cid, hbind, _⟩ := exists_bind_of_mem_resolveCtx hmem
    obtain ⟨e, he, hcid, hin⟩ := hw.inBindSound u hu ch cid hbind
    exact ⟨ch, e, hprim, he, Or.inr ⟨hin, hcid ▸ hbind⟩⟩
  have fromOut : ∀ {b : Proc} {ch : String} {ty : ChanType},
      (ch, ty) ∈ resolveCtx net.chans u.outBind →
      primaryChanName b = some ch →
      ∃ ch' e, primaryChanName b = some ch' ∧ e ∈ net.chans ∧
        ((e.outPid = u.pid ∧ (ch', e.cid) ∈ u.outBind) ∨
         (e.inPid = u.pid ∧ (ch', e.cid) ∈ u.inBind)) := by
    intro b ch ty hmem hprim
    obtain ⟨cid, hbind, _⟩ := exists_bind_of_mem_resolveCtx hmem
    obtain ⟨e, he, hcid, hout⟩ := hw.outBindSound u hu ch cid hbind
    exact ⟨ch, e, hprim, he, Or.inl ⟨hout, hcid ▸ hbind⟩⟩
  cases hb : u.body with
  | plug ch ty i₁ o₁ p₁ i₂ o₂ p₂ => exact False.elim (hno_plug ch ty i₁ o₁ p₁ i₂ o₂ p₂ hb)
  | call fn a i o => exact False.elim (hno_call fn a i o hb)
  | use e a i o => exact False.elim (hno_use e a i o hb)
  | ident c₁ c₂ => exact False.elim (hno_ident c₁ c₂ hb)
  | halt ch =>
    rw [hb] at hty
    cases hty with
    | haltIn h1 _ => exact fromIn (h1 ▸ List.mem_singleton.2 rfl) rfl
    | haltOut _ h2 => exact fromOut (h2 ▸ List.mem_singleton.2 rfl) rfl
  | close ch k =>
    rw [hb] at hty
    cases hty with
    | closeIn hp _ => exact fromIn (hp.mem_iff.2 (List.mem_cons_self ..)) rfl
    | closeOut hp _ => exact fromOut (hp.mem_iff.2 (List.mem_cons_self ..)) rfl
  | neg ch n k =>
    rw [hb] at hty
    cases hty with
    | negIn hp _ _ _ => exact fromIn (hp.mem_iff.2 (List.mem_cons_self ..)) rfl
    | negOut hp _ _ _ => exact fromOut (hp.mem_iff.2 (List.mem_cons_self ..)) rfl
  | put ch e k =>
    rw [hb] at hty
    cases hty with
    | putOut hp _ _ => exact fromOut (hp.mem_iff.2 (List.mem_cons_self ..)) rfl
    | putIn hp _ _ => exact fromIn (hp.mem_iff.2 (List.mem_cons_self ..)) rfl
  | get ch x k =>
    rw [hb] at hty
    cases hty with
    | getIn hp _ => exact fromIn (hp.mem_iff.2 (List.mem_cons_self ..)) rfl
    | getOut hp _ => exact fromOut (hp.mem_iff.2 (List.mem_cons_self ..)) rfl
  | fork ch c₁ i₁ o₁ p₁ c₂ i₂ o₂ p₂ =>
    rw [hb] at hty
    cases hty with
    | forkTensor hp _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact fromOut (hp.mem_iff.2 (List.mem_cons_self ..)) rfl
    | forkPar hp _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact fromIn (hp.mem_iff.2 (List.mem_cons_self ..)) rfl
  | split ch c₁ c₂ k =>
    rw [hb] at hty
    cases hty with
    | splitTensor hp _ _ _ _ _ _ =>
      exact fromIn (hp.mem_iff.2 (List.mem_cons_self ..)) rfl
    | splitPar hp _ _ _ _ _ _ =>
      exact fromOut (hp.mem_iff.2 (List.mem_cons_self ..)) rfl
  | hput ch h k =>
    rw [hb] at hty
    cases hty with
    | hputProto hp _ _ => exact fromOut (hp.mem_iff.2 (List.mem_cons_self ..)) rfl
    | hputCoproto hp _ _ => exact fromIn (hp.mem_iff.2 (List.mem_cons_self ..)) rfl
  | hcase ch branches =>
    rw [hb] at hty
    cases hty with
    | hcaseProto hp _ _ _ => exact fromIn (hp.mem_iff.2 (List.mem_cons_self ..)) rfl
    | hcaseCoproto hp _ _ _ => exact fromOut (hp.mem_iff.2 (List.mem_cons_self ..)) rfl
  | race branches =>
    rw [hb] at hty
    cases hty with
    | race hne hch _ =>
      cases branches with
      | nil => exact False.elim (hne rfl)
      | cons hd tl =>
        rcases hd with ⟨ch, body⟩
        rcases hch ch body (List.mem_cons_self ..) with ⟨_, _, hm⟩ | ⟨_, _, hm⟩
        · exact fromIn hm rfl
        · exact fromOut hm rfl

private lemma bind_eq_singleton_of_resolveCtx {chans : List ChanEdge} {binds : List (String × ℕ)}
    {ch : String} {cid : ℕ} {ty : ChanType}
    (hmem : (ch, cid) ∈ binds) (hres : resolveCtx chans binds = [(ch, ty)]) :
    binds = [(ch, cid)] := by
  cases binds with
  | nil => cases hmem
  | cons hd tl =>
    simp only [resolveCtx_cons, List.cons.injEq, resolveCtx_eq_nil_iff] at hres
    rcases hres with ⟨_, rfl⟩
    simp only [List.mem_singleton] at hmem
    rw [hmem]

/-- Exact shape of a well-typed node waiting on an output-polarity channel `e`. -/
private lemma out_primary_shape {prog : Program} {net : Network}
    (hw : WellTypedNet prog net) {e : ChanEdge} (he : e ∈ net.chans)
    {u : ProcNode} (hu : u ∈ net.procs) {chU : String}
    (hbu : (chU, e.cid) ∈ u.outBind) (hprimU : primaryChanName u.body = some chU) :
    match e.ty with
    | .topBot =>
        ∃ optKU restOutU, u.outBind.Perm ((chU, e.cid) :: restOutU) ∧
          closeAction u.body chU = some optKU ∧
          (optKU = none → u.inBind = [] ∧ restOutU = [])
    | .neg _ =>
        ∃ newU kU restOutU, u.outBind.Perm ((chU, e.cid) :: restOutU) ∧
          u.body = .neg chU newU kU
    | .put _ _ =>
        ∃ expr kU val, u.body = .put chU expr kU ∧ evalExpr prog u.env expr = some val
    | .get _ _ =>
        (∃ x kU, u.body = .get chU x kU) ∨
        (∃ bs chosen, u.body = .race bs ∧ (chU, chosen) ∈ bs)
    | .tensor _ _ =>
        ∃ c₁ i₁ o₁ p₁ c₂ i₂ o₂ p₂ restOutU inB₁ inB₂ outB₁ outB₂,
          u.outBind.Perm ((chU, e.cid) :: restOutU) ∧
          u.inBind.Perm (inB₁ ++ inB₂) ∧
          restOutU.Perm (outB₁ ++ outB₂) ∧
          inB₁.map Prod.fst = i₁ ∧ inB₂.map Prod.fst = i₂ ∧
          outB₁.map Prod.fst = o₁ ∧ outB₂.map Prod.fst = o₂ ∧
          u.body = .fork chU c₁ i₁ o₁ p₁ c₂ i₂ o₂ p₂
    | .par _ _ =>
        ∃ d₁ d₂ p restOutU, u.outBind.Perm ((chU, e.cid) :: restOutU) ∧
          u.body = .split chU d₁ d₂ p
    | .protocol name a =>
        ∃ h kU nextTy, u.body = .hput chU h kU ∧
          prog.protos.lookupHandle .protocol name a h = some nextTy
    | .coprotocol name a =>
        ∃ bs pbs, u.body = .hcase chU bs ∧
          prog.protos.lookupBranches .coprotocol name a = some pbs ∧
          (∀ h nt, (h, nt) ∈ pbs → (assocLookup bs h).isSome) := by
  classical
  obtain ⟨Γ, henv, hty⟩ := hw.nodeTyped u hu
  have hmemU : (chU, e.ty) ∈ resolveCtx net.chans u.outBind :=
    mem_resolveCtx_of_mem hw.cidsNodup hbu he rfl
  have hnodupU : ((resolveCtx net.chans u.outBind).map Prod.fst).Nodup := by
    simpa [resolveCtx_map_fst] using hw.outNamesNodup u hu
  have hnotIn : chU ∉ (resolveCtx net.chans u.inBind).map Prod.fst := by
    rw [resolveCtx_map_fst]
    intro hm
    exact hw.inOutNamesDisjoint u hu hm (mem_fst_of_mem hbu)
  have htyEq : ∀ {t}, (chU, t) ∈ resolveCtx net.chans u.outBind → e.ty = t :=
    fun hm ↦ eq_of_mem_of_nodup_fst hnodupU hmemU hm
  generalize hbu_eq : u.body = bU at hty hprimU ⊢
  cases hty with
  | haltIn hIn _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    exact False.elim (hnotIn (by rw [hIn]; simp))
  | haltOut hIn hOut =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    have heq : e.ty = .topBot := htyEq (by rw [hOut]; exact List.mem_singleton.2 rfl)
    rw [heq]
    have hsing := bind_eq_singleton_of_resolveCtx hbu hOut
    exact ⟨none, [], by rw [hsing], closeAction_halt_self _,
      fun _ ↦ ⟨resolveCtx_eq_nil_iff.1 hIn, rfl⟩⟩
  | closeIn hp _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    exact False.elim (hnotIn (mem_fst_of_mem (hp.mem_iff.2 (List.mem_cons_self ..))))
  | closeOut hp _hk =>
    rename_i _ _ k
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    have heq : e.ty = .topBot := htyEq (hp.mem_iff.2 (List.mem_cons_self ..))
    rw [heq]
    exact ⟨some k, u.outBind.erase (_, e.cid), List.perm_cons_erase hbu,
      closeAction_close_self _ _, by intro h; cases h⟩
  | negIn hp _ _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    exact False.elim (hnotIn (mem_fst_of_mem (hp.mem_iff.2 (List.mem_cons_self ..))))
  | negOut hp _ _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    have heq : e.ty = .neg _ := htyEq (hp.mem_iff.2 (List.mem_cons_self ..))
    rw [heq]
    exact ⟨_, _, u.outBind.erase (_, e.cid), List.perm_cons_erase hbu, rfl⟩
  | ident _ _ | plug _ _ _ _ _ _ _ _ _ _ _ _ | call _ _ _ _ _ _ | use _ _ _ _ _ _ =>
    simp [primaryChanName] at hprimU
  | putIn hp _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    exact False.elim (hnotIn (mem_fst_of_mem (hp.mem_iff.2 (List.mem_cons_self ..))))
  | putOut hp hexpr _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    have heq : e.ty = .put _ _ := htyEq (hp.mem_iff.2 (List.mem_cons_self ..))
    rw [heq]
    obtain ⟨val, heval, _⟩ := evalExpr_sound hw.progTyped henv hexpr
    exact ⟨_, _, val, rfl, heval⟩
  | getIn hp _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    exact False.elim (hnotIn (mem_fst_of_mem (hp.mem_iff.2 (List.mem_cons_self ..))))
  | getOut hp _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    have heq : e.ty = .get _ _ := htyEq (hp.mem_iff.2 (List.mem_cons_self ..))
    rw [heq]
    exact Or.inl ⟨_, _, rfl⟩
  | forkPar hp _ _ _ _ _ _ _ _ _ _ _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    exact False.elim (hnotIn (mem_fst_of_mem (hp.mem_iff.2 (List.mem_cons_self ..))))
  | forkTensor hp hpin hpout hi₁ hi₂ ho₁ ho₂ _ _ _ _ _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    have heq : e.ty = .tensor _ _ := htyEq (hp.mem_iff.2 (List.mem_cons_self ..))
    rw [heq]
    obtain ⟨cidU, restOutB, hpermOutU, _, hresRestOut⟩ := exists_bind_cons hp
    have hcidU : cidU = e.cid := eq_of_mem_of_nodup_fst (hw.outNamesNodup u hu)
      (hpermOutU.mem_iff.2 (List.mem_cons_self ..)) hbu
    subst hcidU
    obtain ⟨inB₁, inB₂, hpermInB, hfi₁, hfi₂, _, _⟩ := exists_bind_split hpin
    obtain ⟨outB₁, outB₂, hpermOutB, hfo₁, hfo₂, _, _⟩ :=
      exists_bind_split (hresRestOut.symm ▸ hpout)
    exact ⟨_, _, _, _, _, _, _, _, restOutB, inB₁, inB₂, outB₁, outB₂,
      hpermOutU, hpermInB, hpermOutB,
      hfi₁.trans hi₁.symm, hfi₂.trans hi₂.symm, hfo₁.trans ho₁.symm, hfo₂.trans ho₂.symm, rfl⟩
  | splitTensor hp _ _ _ _ _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    exact False.elim (hnotIn (mem_fst_of_mem (hp.mem_iff.2 (List.mem_cons_self ..))))
  | splitPar hp _ _ _ _ _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    have heq : e.ty = .par _ _ := htyEq (hp.mem_iff.2 (List.mem_cons_self ..))
    rw [heq]
    exact ⟨_, _, _, u.outBind.erase (_, e.cid), List.perm_cons_erase hbu, rfl⟩
  | hputCoproto hp _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    exact False.elim (hnotIn (mem_fst_of_mem (hp.mem_iff.2 (List.mem_cons_self ..))))
  | hputProto hp hlook _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    have heq : e.ty = .protocol _ _ := htyEq (hp.mem_iff.2 (List.mem_cons_self ..))
    rw [heq]
    exact ⟨_, _, _, rfl, hlook⟩
  | hcaseProto hp _ _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    exact False.elim (hnotIn (mem_fst_of_mem (hp.mem_iff.2 (List.mem_cons_self ..))))
  | hcaseCoproto hp hbr hsome _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
    have heq : e.ty = .coprotocol _ _ := htyEq (hp.mem_iff.2 (List.mem_cons_self ..))
    rw [heq]
    exact ⟨_, _, rfl, hbr, hsome⟩
  | @race _ _ _ branches hne hch _ =>
    cases branches with
    | nil => exact False.elim (hne rfl)
    | cons hd tl =>
      rcases hd with ⟨ch, chosen⟩
      simp only [primaryChanName, Option.some.injEq] at hprimU; subst hprimU
      rcases hch ch chosen (List.mem_cons_self ..) with ⟨_, _, hm⟩ | ⟨_, _, hm⟩
      · exact False.elim (hnotIn (mem_fst_of_mem hm))
      · have heq : e.ty = .get _ _ := htyEq hm
        rw [heq]
        exact Or.inr ⟨(ch, chosen) :: tl, chosen, rfl, List.mem_cons_self ..⟩

/-- Exact shape of a well-typed node waiting on an input-polarity channel `e`. -/
private lemma in_primary_shape {prog : Program} {net : Network}
    (hw : WellTypedNet prog net) {e : ChanEdge} (he : e ∈ net.chans)
    {vNode : ProcNode} (hv : vNode ∈ net.procs) {chV : String}
    (hbv : (chV, e.cid) ∈ vNode.inBind) (hprimV : primaryChanName vNode.body = some chV) :
    match e.ty with
    | .topBot =>
        ∃ optKV restInV, vNode.inBind.Perm ((chV, e.cid) :: restInV) ∧
          closeAction vNode.body chV = some optKV ∧
          (optKV = none → restInV = [] ∧ vNode.outBind = [])
    | .neg _ =>
        ∃ newV kV restInV, vNode.inBind.Perm ((chV, e.cid) :: restInV) ∧
          vNode.body = .neg chV newV kV
    | .put _ _ =>
        (∃ x kV, vNode.body = .get chV x kV) ∨
        (∃ bs chosen, vNode.body = .race bs ∧ (chV, chosen) ∈ bs)
    | .get _ _ =>
        ∃ expr kV val, vNode.body = .put chV expr kV ∧ evalExpr prog vNode.env expr = some val
    | .tensor _ _ =>
        ∃ d₁ d₂ q restInV, vNode.inBind.Perm ((chV, e.cid) :: restInV) ∧
          vNode.body = .split chV d₁ d₂ q
    | .par _ _ =>
        ∃ c₁ i₁ o₁ q₁ c₂ i₂ o₂ q₂ restInV inB₁ inB₂ outB₁ outB₂,
          vNode.inBind.Perm ((chV, e.cid) :: restInV) ∧
          restInV.Perm (inB₁ ++ inB₂) ∧
          vNode.outBind.Perm (outB₁ ++ outB₂) ∧
          inB₁.map Prod.fst = i₁ ∧ inB₂.map Prod.fst = i₂ ∧
          outB₁.map Prod.fst = o₁ ∧ outB₂.map Prod.fst = o₂ ∧
          vNode.body = .fork chV c₁ i₁ o₁ q₁ c₂ i₂ o₂ q₂
    | .protocol name a =>
        ∃ bs pbs, vNode.body = .hcase chV bs ∧
          prog.protos.lookupBranches .protocol name a = some pbs ∧
          (∀ h nt, (h, nt) ∈ pbs → (assocLookup bs h).isSome)
    | .coprotocol name a =>
        ∃ h kV nextTy, vNode.body = .hput chV h kV ∧
          prog.protos.lookupHandle .coprotocol name a h = some nextTy := by
  classical
  obtain ⟨Γ, henv, hty⟩ := hw.nodeTyped vNode hv
  have hmemV : (chV, e.ty) ∈ resolveCtx net.chans vNode.inBind :=
    mem_resolveCtx_of_mem hw.cidsNodup hbv he rfl
  have hnodupV : ((resolveCtx net.chans vNode.inBind).map Prod.fst).Nodup := by
    simpa [resolveCtx_map_fst] using hw.inNamesNodup vNode hv
  have hnotOut : chV ∉ (resolveCtx net.chans vNode.outBind).map Prod.fst := by
    rw [resolveCtx_map_fst]
    exact hw.inOutNamesDisjoint vNode hv (mem_fst_of_mem hbv)
  have htyEq : ∀ {t}, (chV, t) ∈ resolveCtx net.chans vNode.inBind → e.ty = t :=
    fun hm ↦ eq_of_mem_of_nodup_fst hnodupV hmemV hm
  generalize hbv_eq : vNode.body = bV at hty hprimV ⊢
  cases hty with
  | haltOut _ hOut =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    exact False.elim (hnotOut (by rw [hOut]; simp))
  | haltIn hIn hOut =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    have heq : e.ty = .topBot := htyEq (by rw [hIn]; exact List.mem_singleton.2 rfl)
    rw [heq]
    have hsing := bind_eq_singleton_of_resolveCtx hbv hIn
    exact ⟨none, [], by rw [hsing], closeAction_halt_self _,
      fun _ ↦ ⟨rfl, resolveCtx_eq_nil_iff.1 hOut⟩⟩
  | closeOut hp _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    exact False.elim (hnotOut (mem_fst_of_mem (hp.mem_iff.2 (List.mem_cons_self ..))))
  | closeIn hp _hk =>
    rename_i _ _ k
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    have heq : e.ty = .topBot := htyEq (hp.mem_iff.2 (List.mem_cons_self ..))
    rw [heq]
    exact ⟨some k, vNode.inBind.erase (_, e.cid), List.perm_cons_erase hbv,
      closeAction_close_self _ _, by intro h; cases h⟩
  | negOut hp _ _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    exact False.elim (hnotOut (mem_fst_of_mem (hp.mem_iff.2 (List.mem_cons_self ..))))
  | negIn hp _ _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    have heq : e.ty = .neg _ := htyEq (hp.mem_iff.2 (List.mem_cons_self ..))
    rw [heq]
    exact ⟨_, _, vNode.inBind.erase (_, e.cid), List.perm_cons_erase hbv, rfl⟩
  | ident _ _ | plug _ _ _ _ _ _ _ _ _ _ _ _ | call _ _ _ _ _ _ | use _ _ _ _ _ _ =>
    simp [primaryChanName] at hprimV
  | putOut hp _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    exact False.elim (hnotOut (mem_fst_of_mem (hp.mem_iff.2 (List.mem_cons_self ..))))
  | putIn hp hexpr _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    have heq : e.ty = .get _ _ := htyEq (hp.mem_iff.2 (List.mem_cons_self ..))
    rw [heq]
    obtain ⟨val, heval, _⟩ := evalExpr_sound hw.progTyped henv hexpr
    exact ⟨_, _, val, rfl, heval⟩
  | getOut hp _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    exact False.elim (hnotOut (mem_fst_of_mem (hp.mem_iff.2 (List.mem_cons_self ..))))
  | getIn hp _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    have heq : e.ty = .put _ _ := htyEq (hp.mem_iff.2 (List.mem_cons_self ..))
    rw [heq]
    exact Or.inl ⟨_, _, rfl⟩
  | forkTensor hp _ _ _ _ _ _ _ _ _ _ _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    exact False.elim (hnotOut (mem_fst_of_mem (hp.mem_iff.2 (List.mem_cons_self ..))))
  | forkPar hp hpin hpout hi₁ hi₂ ho₁ ho₂ _ _ _ _ _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    have heq : e.ty = .par _ _ := htyEq (hp.mem_iff.2 (List.mem_cons_self ..))
    rw [heq]
    obtain ⟨cidV, restInB, hpermInV, _, hresRestIn⟩ := exists_bind_cons hp
    have hcidV : cidV = e.cid := eq_of_mem_of_nodup_fst (hw.inNamesNodup vNode hv)
      (hpermInV.mem_iff.2 (List.mem_cons_self ..)) hbv
    subst hcidV
    obtain ⟨inB₁, inB₂, hpermInB, hfi₁, hfi₂, _, _⟩ :=
      exists_bind_split (hresRestIn.symm ▸ hpin)
    obtain ⟨outB₁, outB₂, hpermOutB, hfo₁, hfo₂, _, _⟩ := exists_bind_split hpout
    exact ⟨_, _, _, _, _, _, _, _, restInB, inB₁, inB₂, outB₁, outB₂,
      hpermInV, hpermInB, hpermOutB,
      hfi₁.trans hi₁.symm, hfi₂.trans hi₂.symm, hfo₁.trans ho₁.symm, hfo₂.trans ho₂.symm, rfl⟩
  | splitPar hp _ _ _ _ _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    exact False.elim (hnotOut (mem_fst_of_mem (hp.mem_iff.2 (List.mem_cons_self ..))))
  | splitTensor hp _ _ _ _ _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    have heq : e.ty = .tensor _ _ := htyEq (hp.mem_iff.2 (List.mem_cons_self ..))
    rw [heq]
    exact ⟨_, _, _, vNode.inBind.erase (_, e.cid), List.perm_cons_erase hbv, rfl⟩
  | hputProto hp _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    exact False.elim (hnotOut (mem_fst_of_mem (hp.mem_iff.2 (List.mem_cons_self ..))))
  | hputCoproto hp hlook _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    have heq : e.ty = .coprotocol _ _ := htyEq (hp.mem_iff.2 (List.mem_cons_self ..))
    rw [heq]
    exact ⟨_, _, _, rfl, hlook⟩
  | hcaseCoproto hp _ _ _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    exact False.elim (hnotOut (mem_fst_of_mem (hp.mem_iff.2 (List.mem_cons_self ..))))
  | hcaseProto hp hbr hsome _ =>
    simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
    have heq : e.ty = .protocol _ _ := htyEq (hp.mem_iff.2 (List.mem_cons_self ..))
    rw [heq]
    exact ⟨_, _, rfl, hbr, hsome⟩
  | @race _ _ _ branches hne hch _ =>
    cases branches with
    | nil => exact False.elim (hne rfl)
    | cons hd tl =>
      rcases hd with ⟨ch, chosen⟩
      simp only [primaryChanName, Option.some.injEq] at hprimV; subst hprimV
      rcases hch ch chosen (List.mem_cons_self ..) with ⟨_, _, hm⟩ | ⟨_, _, hm⟩
      · have heq : e.ty = .put _ _ := htyEq hm
        rw [heq]
        exact Or.inr ⟨(ch, chosen) :: tl, chosen, rfl, List.mem_cons_self ..⟩
      · exact False.elim (hnotOut (mem_fst_of_mem hm))

/-- When two active processes mutually wait on the same channel `e`, their polarized linear types
guarantee complementary commands so a synchronous step fires. -/
private lemma step_of_mutual_channel {prog : Program} {net : Network}
    (hw : WellTypedNet prog net) {e : ChanEdge} (he : e ∈ net.chans)
    {u vNode : ProcNode} (hu : u ∈ net.procs) (hv : vNode ∈ net.procs)
    (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    {chU chV : String}
    (hprimU : primaryChanName u.body = some chU)
    (hprimV : primaryChanName vNode.body = some chV)
    (hbu : (chU, e.cid) ∈ u.outBind) (hbv : (chV, e.cid) ∈ vNode.inBind) :
    ∃ μ net', Step prog net μ net' := by
  classical
  have hne_uv : u ≠ vNode := by
    intro heq; subst heq; exact hw.noSelfLoop e he (hout.trans hin.symm)
  obtain ⟨restProcs, hpermP⟩ := perm_two_of_mem_ne hu hv hne_uv
  have hpermC : net.chans.Perm (e :: net.chans.erase e) := List.perm_cons_erase he
  have hU := out_primary_shape hw he hu hbu hprimU
  have hV := in_primary_shape hw he hv hbv hprimV
  cases hety : e.ty with
  | topBot =>
    rw [hety] at hU hV
    rcases hU with ⟨optKU, restOutU, hpU, haU, hnilU⟩
    rcases hV with ⟨optKV, restInV, hpV, haV, hnilV⟩
    exact ⟨_, _, Step.closeTopBot hpermP hpermC hety hout hin hpU hpV haU haV hnilU hnilV⟩
  | neg t =>
    rw [hety] at hU hV
    rcases hU with ⟨newU, kU, restOutU, hpU, hbU⟩
    rcases hV with ⟨newV, kV, restInV, hpV, hbV⟩
    exact ⟨_, _, Step.negFlip hpermP hpermC hety hout hin hpU hpV hbU hbV⟩
  | put a c =>
    rw [hety] at hU hV
    rcases hU with ⟨expr, kU, val, hbU, heval⟩
    rcases hV with ⟨x, kV, hbV⟩ | ⟨bs, chosen, hbV, hmem⟩
    · exact ⟨_, _, Step.commPut hpermP hpermC hety hout hin hbu hbv hbU hbV heval⟩
    · exact ⟨_, _, Step.racePut hpermP hpermC hety hout hin hbu hbv hbU hbV hmem⟩
  | get a c =>
    rw [hety] at hU hV
    rcases hV with ⟨expr, kV, val, hbV, heval⟩
    rcases hU with ⟨x, kU, hbU⟩ | ⟨bs, chosen, hbU, hmem⟩
    · exact ⟨_, _, Step.commGet hpermP hpermC hety hout hin hbu hbv hbV hbU heval⟩
    · exact ⟨_, _, Step.raceGet hpermP hpermC hety hout hin hbu hbv hbV hbU hmem⟩
  | tensor t₁ t₂ =>
    rw [hety] at hU hV
    rcases hU with ⟨c₁, i₁, o₁, p₁, c₂, i₂, o₂, p₂, restOutU, inB₁, inB₂, outB₁, outB₂,
      hpU, hpin, hpout, hfi₁, hfi₂, hfo₁, hfo₂, hbU⟩
    rcases hV with ⟨d₁, d₂, q, restInV, hpV, hbV⟩
    exact ⟨_, _, Step.forkSplitTensor hpermP hpermC hety hout hin hpU hpin hpout
      hfi₁ hfi₂ hfo₁ hfo₂ hpV hbU hbV⟩
  | par t₁ t₂ =>
    rw [hety] at hU hV
    rcases hU with ⟨d₁, d₂, p, restOutU, hpU, hbU⟩
    rcases hV with ⟨c₁, i₁, o₁, q₁, c₂, i₂, o₂, q₂, restInV, inB₁, inB₂, outB₁, outB₂,
      hpV, hpin, hpout, hfi₁, hfi₂, hfo₁, hfo₂, hbV⟩
    exact ⟨_, _, Step.splitForkPar hpermP hpermC hety hout hin hpU hpV hpin hpout
      hfi₁ hfi₂ hfo₁ hfo₂ hbU hbV⟩
  | protocol name a =>
    rw [hety] at hU hV
    rcases hU with ⟨h, kU, nextTy, hbU, hlook⟩
    rcases hV with ⟨bs, pbs', hbV, hbr', hsome⟩
    obtain ⟨pbs, hbr, hmem⟩ := mem_lookupBranches_of_lookupHandle hlook
    rw [hbr] at hbr'
    cases hbr'
    rcases Option.isSome_iff_exists.1 (hsome h nextTy hmem) with ⟨kV, hkV⟩
    exact ⟨_, _, Step.handleProto hpermP hpermC hety hout hin hbu hbv hbU hbV hlook hkV⟩
  | coprotocol name a =>
    rw [hety] at hU hV
    rcases hV with ⟨h, kV, nextTy, hbV, hlook⟩
    rcases hU with ⟨bs, pbs', hbU, hbr', hsome⟩
    obtain ⟨pbs, hbr, hmem⟩ := mem_lookupBranches_of_lookupHandle hlook
    rw [hbr] at hbr'
    cases hbr'
    rcases Option.isSome_iff_exists.1 (hsome h nextTy hmem) with ⟨kU, hkU⟩
    exact ⟨_, _, Step.handleCoproto hpermP hpermC hety hout hin hbu hbv hbV hbU hlook hkU⟩

/-- **Deadlock Freedom Theorem (`arXiv:2605.09491` §1, lines 192–197)**:
every well-typed closed CaMPL network is either completely halted (`procs = [] ∧ chans = []`) or
can take an operational step in `camplLTS prog`. This holds even in the presence of controlled
non-determinism (`race`), higher-order processes (`Store`/`use`), and recursive protocols. -/
theorem deadlock_freedom {prog : Program} {net : Network} (hw : WellTypedNet prog net) :
    net.IsHalted ∨ ∃ μ net', (camplLTS prog).Tr net μ net' := by
  classical
  by_cases hprocs : net.procs = []
  · left
    refine ⟨hprocs, ?_⟩
    cases hch : net.chans with
    | nil => rfl
    | cons e _ =>
      obtain ⟨p, hp, _⟩ := hw.outEndpoint e (by simp [hch])
      rw [hprocs] at hp
      cases hp
  · right
    by_cases hlocal : ∃ u ∈ net.procs,
        (∃ ch ty i₁ o₁ p₁ i₂ o₂ p₂, u.body = .plug ch ty i₁ o₁ p₁ i₂ o₂ p₂) ∨
        (∃ fn a i o, u.body = .call fn a i o) ∨
        (∃ e a i o, u.body = .use e a i o) ∨
        (∃ c₁ c₂, u.body = .ident c₁ c₂)
    · rcases hlocal with ⟨u, hu, hkind⟩
      have hpermU : net.procs.Perm (u :: net.procs.erase u) := List.perm_cons_erase hu
      obtain ⟨Γ, henv, hty⟩ := hw.nodeTyped u hu
      rcases hkind with ⟨ch, ty, i₁, o₁, p₁, i₂, o₂, p₂, hb⟩ | ⟨fn, a, i, o, hb⟩ |
          ⟨ex, a, i, o, hb⟩ | ⟨c₁, c₂, hb⟩
      · rw [hb] at hty
        cases hty with
        | plug hpin hpout hi₁ hi₂ ho₁ ho₂ _ _ _ _ _ _ =>
          obtain ⟨inB₁, inB₂, hpermInB, hfi₁, hfi₂, _, _⟩ := exists_bind_split hpin
          obtain ⟨outB₁, outB₂, hpermOutB, hfo₁, hfo₂, _, _⟩ := exists_bind_split hpout
          exact ⟨_, _, Step.plugSpawn hpermU hpermInB hpermOutB
            (hfi₁.trans hi₁.symm) (hfi₂.trans hi₂.symm)
            (hfo₁.trans ho₁.symm) (hfo₂.trans ho₂.symm) hb⟩
      · rw [hb] at hty
        cases hty with
        | call hlook hargs hli hlo hpi hpo =>
          rename_i d
          obtain ⟨vs, heval, hlen, _⟩ := evalExprs_sound hw.progTyped henv hargs
          obtain ⟨newIn, hrebIn⟩ := exists_rebindChannels (paramNames := d.sig.ins.map Prod.fst)
            (by simpa using hli) (by simpa using hli) hpi
          obtain ⟨newOut, hrebOut⟩ := exists_rebindChannels (paramNames := d.sig.outs.map Prod.fst)
            (by simpa using hlo) (by simpa using hlo) hpo
          exact ⟨_, _, Step.procCall hpermU hb hlook heval (by simpa using hlen) hrebIn hrebOut⟩
      · rw [hb] at hty
        cases hty with
        | use hexpr hargs hli hlo hpi hpo =>
          obtain ⟨v, hv, hvt⟩ := evalExpr_sound hw.progTyped henv hexpr
          cases hvt with
          | vProc _h1 _h2 _h3 _h4 _h5 =>
            rename_i sig body
            obtain ⟨vs, heval, hlen, _⟩ := evalExprs_sound hw.progTyped henv hargs
            obtain ⟨newIn, hrebIn⟩ := exists_rebindChannels (paramNames := sig.ins.map Prod.fst)
              (by simpa using hli) (by simpa using hli) hpi
            obtain ⟨newOut, hrebOut⟩ := exists_rebindChannels (paramNames := sig.outs.map Prod.fst)
              (by simpa using hlo) (by simpa using hlo) hpo
            exact ⟨_, _, Step.useStored hpermU hb hv heval (by simpa using hlen) hrebIn hrebOut⟩
      · rw [hb] at hty
        cases hty with
        | ident hIn hOut =>
          rename_i t
          have hInSing : ∃ cid₁, u.inBind = [(c₁, cid₁)] ∧ lookupChanTy net.chans cid₁ = t := by
            cases hib : u.inBind with
            | nil => simp [hib] at hIn
            | cons hd tl =>
              rcases hd with ⟨n, cid⟩
              simp only [hib, resolveCtx_cons, List.cons.injEq, Prod.mk.injEq,
                resolveCtx_eq_nil_iff] at hIn
              rcases hIn with ⟨⟨rfl, hty1⟩, rfl⟩
              exact ⟨cid, rfl, hty1⟩
          have hOutSing : ∃ cid₂, u.outBind = [(c₂, cid₂)] ∧ lookupChanTy net.chans cid₂ = t := by
            cases hob : u.outBind with
            | nil => simp [hob] at hOut
            | cons hd tl =>
              rcases hd with ⟨n, cid⟩
              simp only [hob, resolveCtx_cons, List.cons.injEq, Prod.mk.injEq,
                resolveCtx_eq_nil_iff] at hOut
              rcases hOut with ⟨⟨rfl, hty2⟩, rfl⟩
              exact ⟨cid, rfl, hty2⟩
          obtain ⟨cid₁, huIn, hty₁⟩ := hInSing
          obtain ⟨cid₂, huOut, hty₂⟩ := hOutSing
          obtain ⟨e₁, he₁, hcid₁, he₁_in⟩ :=
            hw.inBindSound u hu c₁ cid₁ (by rw [huIn]; exact List.mem_cons_self ..)
          obtain ⟨e₂, he₂, hcid₂, he₂_out⟩ :=
            hw.outBindSound u hu c₂ cid₂ (by rw [huOut]; exact List.mem_cons_self ..)
          have he₁_ty : e₁.ty = t := by
            rw [← lookupChanTy_of_mem hw.cidsNodup he₁, hcid₁, hty₁]
          have he₂_ty : e₂.ty = t := by
            rw [← lookupChanTy_of_mem hw.cidsNodup he₂, hcid₂, hty₂]
          have he_ne : e₁ ≠ e₂ := by
            intro heq; subst heq; exact hw.noSelfLoop e₁ he₁ (he₂_out.trans he₁_in.symm)
          obtain ⟨xNode, hx, hxPid, _⟩ := hw.outEndpoint e₁ he₁
          obtain ⟨yNode, hy, hyPid, _⟩ := hw.inEndpoint e₂ he₂
          have hux : u ≠ xNode := by
            intro heq; subst heq; exact hw.noSelfLoop e₁ he₁ (hxPid.symm.trans he₁_in.symm)
          have huy : u ≠ yNode := by
            intro heq; subst heq; exact hw.noSelfLoop e₂ he₂ (he₂_out.trans hyPid)
          have hxy : xNode ≠ yNode := by
            intro heq; subst heq
            exact he_ne (hw.noParallel e₁ he₁ e₂ he₂
              (Or.inr ⟨hxPid.symm.trans hyPid, he₁_in.trans he₂_out.symm⟩))
          obtain ⟨restP, hpermP⟩ := perm_three_of_mem_ne hu hx hy hux huy hxy
          obtain ⟨restC, hpermC⟩ := perm_two_of_mem_ne he₁ he₂ he_ne
          exact ⟨_, _, Step.identFuse hpermP hpermC hb (hcid₁ ▸ huIn) (hcid₂ ▸ huOut)
            he₁_ty he₂_ty hxPid.symm he₁_in he₂_out hyPid.symm⟩
    · push Not at hlocal
      have hall_edge : ∀ u ∈ net.procs, ∃ ch e, primaryChanName u.body = some ch ∧
          e ∈ net.chans ∧
          ((e.outPid = u.pid ∧ (ch, e.cid) ∈ u.outBind) ∨
           (e.inPid = u.pid ∧ (ch, e.cid) ∈ u.inBind)) := by
        intro u hu
        rcases hlocal u hu with ⟨h1, h2, h3, h4⟩
        exact primaryChan_has_edge hw hu h1 h2 h3 h4
      choose chOf eOf hprimOf heOf hdirOf using hall_edge
      let S : Finset ℕ := (net.procs.map ProcNode.pid).toFinset
      have hS_ne : S.Nonempty := by
        cases hp : net.procs with
        | nil => exact False.elim (hprocs hp)
        | cons u _ => exact ⟨u.pid, by simp [S, hp]⟩
      let f : ℕ → ℕ := fun pid ↦
        if h : ∃ u ∈ net.procs, u.pid = pid then
          let u := h.choose
          let hu := h.choose_spec.1
          let e := eOf u hu
          if e.outPid = u.pid then e.inPid else e.outPid
        else pid
      have hf_spec : ∀ u (hu : u ∈ net.procs),
          f u.pid = if (eOf u hu).outPid = u.pid then (eOf u hu).inPid else (eOf u hu).outPid := by
        intro u hu
        have hex : ∃ w ∈ net.procs, w.pid = u.pid := ⟨u, hu, rfl⟩
        dsimp only [f]
        rw [dite_eq_left hex]
        have heq : hex.choose = u :=
          proc_eq_of_pid_eq hw.pidsNodup hex.choose_spec.1 hu hex.choose_spec.2
        have hstep_eq : ∀ (w : ProcNode) (hw' : w ∈ net.procs), w = u →
            (if (eOf w hw').outPid = w.pid then (eOf w hw').inPid else (eOf w hw').outPid) =
            (if (eOf u hu).outPid = u.pid then (eOf u hu).inPid else (eOf u hu).outPid) := by
          intro w hw' hwu
          subst hwu
          rfl
        exact hstep_eq hex.choose hex.choose_spec.1 heq
      have hf : ∀ pid ∈ S, f pid ∈ S ∧ net.commGraph.Adj pid (f pid) := by
        intro pid hpid
        rcases List.mem_map.1 (List.mem_toFinset.1 hpid) with ⟨u, hu, rfl⟩
        rw [hf_spec u hu]
        set e := eOf u hu
        have he : e ∈ net.chans := heOf u hu
        rcases hdirOf u hu with ⟨hout, _⟩ | ⟨hin, _⟩
        · change e.outPid = u.pid at hout
          simp only [hout, ↓reduceIte]
          obtain ⟨v, hv, hvPid, _⟩ := hw.inEndpoint e he
          refine ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨v, hv, hvPid⟩), ?_⟩
          rw [Network.commGraph_adj_iff]
          exact ⟨hout ▸ hw.noSelfLoop e he, e, he, Or.inl ⟨hout, rfl⟩⟩
        · change e.inPid = u.pid at hin
          have hne : e.outPid ≠ u.pid := fun h ↦ hw.noSelfLoop e he (h.trans hin.symm)
          simp only [hne, ↓reduceIte]
          obtain ⟨v, hv, hvPid, _⟩ := hw.outEndpoint e he
          refine ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨v, hv, hvPid⟩), ?_⟩
          rw [Network.commGraph_adj_iff]
          exact ⟨(hin ▸ hw.noSelfLoop e he).symm, e, he, Or.inr ⟨rfl, hin⟩⟩
      obtain ⟨pid₁, hpid₁, pid₂, hpid₂, hf12, hf21, _⟩ :=
        exists_mutual_wait_of_isAcyclic hw.acyclic hS_ne f hf
      rcases List.mem_map.1 (List.mem_toFinset.1 hpid₁) with ⟨u₁, hu₁, rfl⟩
      rcases List.mem_map.1 (List.mem_toFinset.1 hpid₂) with ⟨u₂, hu₂, rfl⟩
      rw [hf_spec u₁ hu₁] at hf12
      rw [hf_spec u₂ hu₂] at hf21
      set e₁ := eOf u₁ hu₁
      set e₂ := eOf u₂ hu₂
      have he₁ : e₁ ∈ net.chans := heOf u₁ hu₁
      have he₂ : e₂ ∈ net.chans := heOf u₂ hu₂
      rcases hdirOf u₁ hu₁ with ⟨h1out, h1b⟩ | ⟨h1in, h1b⟩
      · change e₁.outPid = u₁.pid at h1out
        simp only [h1out, ↓reduceIte] at hf12
        rcases hdirOf u₂ hu₂ with ⟨h2out, h2b⟩ | ⟨h2in, h2b⟩
        · change e₂.outPid = u₂.pid at h2out
          simp only [h2out, ↓reduceIte] at hf21
          have heq : e₁ = e₂ := hw.noParallel e₁ he₁ e₂ he₂
            (Or.inr ⟨h1out.trans hf21.symm, hf12.trans h2out.symm⟩)
          exfalso
          have hcontra : e₁.outPid = e₁.inPid := by
            rw [h1out, hf12, ← h2out, ← heq, h1out]
          exact hw.noSelfLoop e₁ he₁ hcontra
        · change e₂.inPid = u₂.pid at h2in
          have h2ne : e₂.outPid ≠ u₂.pid := fun h ↦ hw.noSelfLoop e₂ he₂ (h.trans h2in.symm)
          simp only [h2ne, ↓reduceIte] at hf21
          have heq : e₁ = e₂ := hw.noParallel e₁ he₁ e₂ he₂
            (Or.inl ⟨h1out.trans hf21.symm, hf12.trans h2in.symm⟩)
          exact step_of_mutual_channel hw he₁ hu₁ hu₂ h1out hf12
            (hprimOf u₁ hu₁) (hprimOf u₂ hu₂) h1b (heq ▸ h2b)
      · change e₁.inPid = u₁.pid at h1in
        have h1ne : e₁.outPid ≠ u₁.pid := fun h ↦ hw.noSelfLoop e₁ he₁ (h.trans h1in.symm)
        simp only [h1ne, ↓reduceIte] at hf12
        rcases hdirOf u₂ hu₂ with ⟨h2out, h2b⟩ | ⟨h2in, h2b⟩
        · change e₂.outPid = u₂.pid at h2out
          simp only [h2out, ↓reduceIte] at hf21
          have heq : e₂ = e₁ := hw.noParallel e₂ he₂ e₁ he₁
            (Or.inl ⟨h2out.trans hf12.symm, hf21.trans h1in.symm⟩)
          exact step_of_mutual_channel hw he₂ hu₂ hu₁ h2out hf21
            (hprimOf u₂ hu₂) (hprimOf u₁ hu₁) h2b (heq ▸ h1b)
        · change e₂.inPid = u₂.pid at h2in
          have h2ne : e₂.outPid ≠ u₂.pid := fun h ↦ hw.noSelfLoop e₂ he₂ (h.trans h2in.symm)
          simp only [h2ne, ↓reduceIte] at hf21
          have heq : e₁ = e₂ := hw.noParallel e₁ he₁ e₂ he₂
            (Or.inr ⟨hf12.trans h2in.symm, h1in.trans hf21.symm⟩)
          exfalso
          have hcontra : e₁.outPid = e₁.inPid := by
            rw [hf12, h1in, ← h2in, ← heq, h1in]
          exact hw.noSelfLoop e₁ he₁ hcontra

end Papers.arxiv_2605_09491
