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

public import Papers.arxiv_2605_09491.SubjectReduction

/-!
# Worked CaMPL Examples (Examples 1–6, Appendices C–D) and Non-Vacuity Witnesses

This module formalizes, statically typechecks (`ProgWellTyped` / `HasType`), and executes
(`Cslib.LTS.MTr`) Examples 1–6 and Appendices C–D of `arXiv:2605.09491`:

- **Example 1** (`ex:helloworld`, `main.tex:226–238`): `helloworld` printing `"Hello World!"` on
  the built-in `Console` coprotocol plugged with a typed console service.
- **Example 2** (`ex:serverecho`, `main.tex:246–278`): `client` and `server` echoing
  `"Hello Server!"` via `plug`, plus a recursion-free inline variant witnessing
  `reachable_terminates_of_recursionFree`.
- **Example 3** (`ex:broadcastmsg`, `main.tex:301–311`): `broadcast` distributing a message from
  `source` to `dest1` and `dest2` and returning `confirmation_msg` to `source`.
- **Example 4** (`ex:serverid-run`, `main.tex:366–373`, App. C `main.tex:712–729`): `server`
  holding sequential variable `server_id = 5` and returning it to `client`.
- **Example 5** (`ex:clientfork`, `main.tex:396–420`, App. D Fig. 1–2): `two_clients` forking a
  tensor `(*)` channel into two clients and `server` splitting it, plus the Appendix D Figure 2
  dual `(+)` par split/fork network.
- **Example 6** (`ex:forward`, `main.tex:430–437`): single-message forwarder `forward`.
- **Core command & categorical witnesses**: concrete well-typed execution of `neg` and `|=|`
  (`ident`), and a concrete `MLLDeriv` mapped into `Cslib.Logic.CLL.MLL.Proof` and `BoolAlgObj`.

All declarations live inside `namespace Papers.arxiv_2605_09491` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_09491

/-!
## Reusable Typing, Evaluation, Trace, and Rebinding Helpers
-/

/-- Any Lean `String` encoded via `Expr.ofString` has sequential CaMPL type `[Char]`. -/
theorem exprHasType_ofString (prog : Program) (Γ : VarCtx) (s : String) :
    ExprHasType prog Γ (Expr.ofString s) .string := by
  have hgo : ∀ cs : List Char, ExprListSameType prog Γ (cs.map .eChar) .char := by
    intro cs
    induction cs with
    | nil => exact .nil .char
    | cons c tl ih => exact .cons (.eChar c) ih
  exact .eList (hgo s.toList)

/-- Evaluating `Expr.ofString s` yields `Val.ofString s` in any program and environment. -/
theorem evalExpr_ofString (prog : Program) (env : ValEnv) (s : String) :
    evalExpr prog env (Expr.ofString s) = some (Val.ofString s) := by
  have hgo : ∀ cs : List Char,
      (cs.map Expr.eChar).mapM (evalExpr prog env) = some (cs.map Val.vChar) := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c tl ih =>
      simp only [List.map_cons, List.mapM_cons, evalExpr_eChar, ih]
      rfl
  change evalExpr prog env (.eList (s.toList.map .eChar)) = some (.vList (s.toList.map .vChar))
  simp only [evalExpr_eList, hgo, Option.map_some]

/-- Trivial channel rebinding for empty binding lists. -/
theorem rebind_nil : RebindChannels [] [] [] [] :=
  ⟨rfl, [], rfl, .refl _, rfl⟩

/-- Channel rebinding for a single channel `(actual, cid) ↦ (formal, cid)`. -/
theorem rebind_singleton (a f : String) (cid : ℕ) :
    RebindChannels [(a, cid)] [a] [f] [(f, cid)] :=
  ⟨rfl, [cid], rfl, .refl _, rfl⟩

/-- Channel rebinding for two channels in order. -/
theorem rebind_pair (a₁ a₂ f₁ f₂ : String) (c₁ c₂ : ℕ) :
    RebindChannels [(a₁, c₁), (a₂, c₂)] [a₁, a₂] [f₁, f₂] [(f₁, c₁), (f₂, c₂)] :=
  ⟨rfl, [c₁, c₂], rfl, .refl _, rfl⟩

/-- Channel rebinding for two channels in swapped order. -/
theorem rebind_pair_swap (a₁ a₂ f₁ f₂ : String) (c₁ c₂ : ℕ) :
    RebindChannels [(a₁, c₁), (a₂, c₂)] [a₂, a₁] [f₁, f₂] [(f₁, c₂), (f₂, c₁)] :=
  ⟨rfl, [c₂, c₁], rfl, List.Perm.swap (a₁, c₁) (a₂, c₂) [], rfl⟩

/-- Chain a `plugSpawn` transition into a `Cslib.LTS.MTr` trace. -/
theorem mtr_plugSpawn {prog : Program} {net n₃ : Network} {u : ProcNode}
    {restProcs : List ProcNode} {inB₁ inB₂ outB₁ outB₂ : List (String × ℕ)}
    {ch : String} {ty : ChanType} {in₁ out₁ in₂ out₂ : List String} {p₁ p₂ : Proc}
    {cid : ℕ} {μs : List StepLabel}
    (hp : net.procs.Perm (u :: restProcs))
    (hpin : u.inBind.Perm (inB₁ ++ inB₂)) (hpout : u.outBind.Perm (outB₁ ++ outB₂))
    (hfi₁ : inB₁.map Prod.fst = in₁) (hfi₂ : inB₂.map Prod.fst = in₂)
    (hfo₁ : outB₁.map Prod.fst = out₁) (hfo₂ : outB₂.map Prod.fst = out₂)
    (hb : u.body = .plug ch ty in₁ out₁ p₁ in₂ out₂ p₂)
    (hcid : net.nextCid = cid)
    (hnext : (camplLTS prog).MTr
      { procs :=
          { pid := u.pid, env := u.env, inBind := inB₁,
            outBind := (ch, net.nextCid) :: outB₁, body := p₁ } ::
          { pid := net.nextPid, env := u.env, inBind := (ch, net.nextCid) :: inB₂,
            outBind := outB₂, body := p₂ } :: restProcs
        chans := ⟨net.nextCid, ty, u.pid, net.nextPid⟩ ::
          redirectEdges net.chans u.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd)
        nextPid := net.nextPid + 1, nextCid := net.nextCid + 1 } μs n₃) :
    (camplLTS prog).MTr net (.plugSpawn cid :: μs) n₃ := by
  subst hcid
  exact .stepL (.plugSpawn hp hpin hpout hfi₁ hfi₂ hfo₁ hfo₂ hb) hnext

/-- Begin a `Cslib.LTS.MTr` trace from `initNetwork (.plug ch ty [] [] p₁ [] [] p₂)` by executing
the initial `.plugSpawn 0` transition into processes `0` (`p₁`) and `1` (`p₂`). -/
theorem mtr_init_plugSpawn {prog : Program} {n₃ : Network} {ch : String} {ty : ChanType}
    {p₁ p₂ : Proc} {μs : List StepLabel}
    (hnext : (camplLTS prog).MTr
      { procs :=
          [{ pid := 0, env := [], inBind := [], outBind := [(ch, 0)], body := p₁ },
           { pid := 1, env := [], inBind := [(ch, 0)], outBind := [], body := p₂ }]
        chans := [⟨0, ty, 0, 1⟩]
        nextPid := 2
        nextCid := 1 } μs n₃) :
    (camplLTS prog).MTr (initNetwork (.plug ch ty [] [] p₁ [] [] p₂))
      (.plugSpawn 0 :: μs) n₃ := by
  refine mtr_plugSpawn (inB₁ := []) (inB₂ := []) (outB₁ := []) (outB₂ := [])
    (.refl _) (.refl _) (.refl _) rfl rfl rfl rfl rfl rfl ?_
  simpa only [initNetwork_procs, initNetwork_chans, initNetwork_nextPid, initNetwork_nextCid,
    redirectEdges_nil, List.map] using hnext

/-- Chain a `procCall` transition into a `Cslib.LTS.MTr` trace. -/
theorem mtr_procCall {prog : Program} {net n₃ : Network} {u : ProcNode}
    {restProcs : List ProcNode} {fname : String} {d : ProcDef} {args : List Expr}
    {ins outs : List String} {vs : List Val} {newInBinds newOutBinds : List (String × ℕ)}
    {pid : ℕ} {μs : List StepLabel}
    (hp : net.procs.Perm (u :: restProcs)) (hpid : u.pid = pid)
    (hb : u.body = .call fname args ins outs)
    (hd : prog.lookupProc fname = some d)
    (he : evalExprs prog u.env args = some vs)
    (hl : vs.length = d.sig.vars.length)
    (hri : RebindChannels u.inBind ins (d.sig.ins.map Prod.fst) newInBinds)
    (hro : RebindChannels u.outBind outs (d.sig.outs.map Prod.fst) newOutBinds)
    (hnext : (camplLTS prog).MTr
      { procs :=
          { pid := u.pid, env := (d.sig.vars.map Prod.fst).zip vs,
            inBind := newInBinds, outBind := newOutBinds, body := d.body } :: restProcs
        chans := net.chans, nextPid := net.nextPid, nextCid := net.nextCid } μs n₃) :
    (camplLTS prog).MTr net (.procCall pid fname :: μs) n₃ := by
  subst hpid
  exact .stepL (.procCall hp hb hd he hl hri hro) hnext

/-- Chain a `useStored` transition into a `Cslib.LTS.MTr` trace. -/
theorem mtr_useStored {prog : Program} {net n₃ : Network} {u : ProcNode}
    {restProcs : List ProcNode} {procExpr : Expr} {sig : ProcSig} {body : Proc}
    {args : List Expr} {ins outs : List String} {vs : List Val}
    {newInBinds newOutBinds : List (String × ℕ)} {pid : ℕ} {μs : List StepLabel}
    (hp : net.procs.Perm (u :: restProcs)) (hpid : u.pid = pid)
    (hb : u.body = .use procExpr args ins outs)
    (hev : evalExpr prog u.env procExpr = some (.vProc sig body))
    (hea : evalExprs prog u.env args = some vs)
    (hl : vs.length = sig.vars.length)
    (hri : RebindChannels u.inBind ins (sig.ins.map Prod.fst) newInBinds)
    (hro : RebindChannels u.outBind outs (sig.outs.map Prod.fst) newOutBinds)
    (hnext : (camplLTS prog).MTr
      { procs :=
          { pid := u.pid, env := (sig.vars.map Prod.fst).zip vs,
            inBind := newInBinds, outBind := newOutBinds, body := body } :: restProcs
        chans := net.chans, nextPid := net.nextPid, nextCid := net.nextCid } μs n₃) :
    (camplLTS prog).MTr net (.useStored pid :: μs) n₃ := by
  subst hpid
  exact .stepL (.useStored hp hb hev hea hl hri hro) hnext

/-- Chain a `commPut` transition into a `Cslib.LTS.MTr` trace. -/
theorem mtr_commPut {prog : Program} {net n₃ : Network} {u vNode : ProcNode}
    {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU chV : String} {expr : Expr} {kU : Proc} {x : String} {kV : Proc}
    {a : SeqType} {c : ChanType} {val : Val} {cid : ℕ} {μs : List StepLabel}
    (hp : net.procs.Perm (u :: vNode :: restProcs))
    (hc : net.chans.Perm (e :: restChans)) (hcid : e.cid = cid)
    (hety : e.ty = .put a c) (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hbu : (chU, e.cid) ∈ u.outBind) (hbv : (chV, e.cid) ∈ vNode.inBind)
    (hbuB : u.body = .put chU expr kU) (hbvB : vNode.body = .get chV x kV)
    (hev : evalExpr prog u.env expr = some val)
    (hnext : (camplLTS prog).MTr
      { procs := { u with body := kU } ::
          { vNode with env := (x, val) :: vNode.env, body := kV } :: restProcs
        chans := { e with ty := c } :: restChans
        nextPid := net.nextPid, nextCid := net.nextCid } μs n₃) :
    (camplLTS prog).MTr net (.comm cid val :: μs) n₃ := by
  subst hcid
  exact .stepL (.commPut hp hc hety hout hin hbu hbv hbuB hbvB hev) hnext

/-- Chain a `commGet` transition into a `Cslib.LTS.MTr` trace. -/
theorem mtr_commGet {prog : Program} {net n₃ : Network} {u vNode : ProcNode}
    {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU chV : String} {expr : Expr} {kV : Proc} {x : String} {kU : Proc}
    {a : SeqType} {c : ChanType} {val : Val} {cid : ℕ} {μs : List StepLabel}
    (hp : net.procs.Perm (u :: vNode :: restProcs))
    (hc : net.chans.Perm (e :: restChans)) (hcid : e.cid = cid)
    (hety : e.ty = .get a c) (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hbu : (chU, e.cid) ∈ u.outBind) (hbv : (chV, e.cid) ∈ vNode.inBind)
    (hbvB : vNode.body = .put chV expr kV) (hbuB : u.body = .get chU x kU)
    (hev : evalExpr prog vNode.env expr = some val)
    (hnext : (camplLTS prog).MTr
      { procs := { u with env := (x, val) :: u.env, body := kU } ::
          { vNode with body := kV } :: restProcs
        chans := { e with ty := c } :: restChans
        nextPid := net.nextPid, nextCid := net.nextCid } μs n₃) :
    (camplLTS prog).MTr net (.comm cid val :: μs) n₃ := by
  subst hcid
  exact .stepL (.commGet hp hc hety hout hin hbu hbv hbvB hbuB hev) hnext

/-- Chain a `handleProto` transition into a `Cslib.LTS.MTr` trace. -/
theorem mtr_handleProto {prog : Program} {net n₃ : Network} {u vNode : ProcNode}
    {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU chV h : String} {kU kV : Proc} {branches : List (String × Proc)}
    {name : String} {a : SeqType} {nextTy : ChanType} {cid : ℕ} {μs : List StepLabel}
    (hp : net.procs.Perm (u :: vNode :: restProcs))
    (hc : net.chans.Perm (e :: restChans)) (hcid : e.cid = cid)
    (hety : e.ty = .protocol name a) (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hbu : (chU, e.cid) ∈ u.outBind) (hbv : (chV, e.cid) ∈ vNode.inBind)
    (hbuB : u.body = .hput chU h kU) (hbvB : vNode.body = .hcase chV branches)
    (hlook : prog.protos.lookupHandle .protocol name a h = some nextTy)
    (hbr : assocLookup branches h = some kV)
    (hnext : (camplLTS prog).MTr
      { procs := { u with body := kU } :: { vNode with body := kV } :: restProcs
        chans := { e with ty := nextTy } :: restChans
        nextPid := net.nextPid, nextCid := net.nextCid } μs n₃) :
    (camplLTS prog).MTr net (.handle cid h :: μs) n₃ := by
  subst hcid
  exact .stepL (.handleProto hp hc hety hout hin hbu hbv hbuB hbvB hlook hbr) hnext

/-- Chain a `handleCoproto` transition into a `Cslib.LTS.MTr` trace. -/
theorem mtr_handleCoproto {prog : Program} {net n₃ : Network} {u vNode : ProcNode}
    {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU chV h : String} {kU kV : Proc} {branches : List (String × Proc)}
    {name : String} {a : SeqType} {nextTy : ChanType} {cid : ℕ} {μs : List StepLabel}
    (hp : net.procs.Perm (u :: vNode :: restProcs))
    (hc : net.chans.Perm (e :: restChans)) (hcid : e.cid = cid)
    (hety : e.ty = .coprotocol name a) (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hbu : (chU, e.cid) ∈ u.outBind) (hbv : (chV, e.cid) ∈ vNode.inBind)
    (hbvB : vNode.body = .hput chV h kV) (hbuB : u.body = .hcase chU branches)
    (hlook : prog.protos.lookupHandle .coprotocol name a h = some nextTy)
    (hbr : assocLookup branches h = some kU)
    (hnext : (camplLTS prog).MTr
      { procs := { u with body := kU } :: { vNode with body := kV } :: restProcs
        chans := { e with ty := nextTy } :: restChans
        nextPid := net.nextPid, nextCid := net.nextCid } μs n₃) :
    (camplLTS prog).MTr net (.handle cid h :: μs) n₃ := by
  subst hcid
  exact .stepL (.handleCoproto hp hc hety hout hin hbu hbv hbvB hbuB hlook hbr) hnext

/-- Chain a `closeTopBot` transition into a `Cslib.LTS.MTr` trace. -/
theorem mtr_closeTopBot {prog : Program} {net n₃ : Network} {u vNode : ProcNode}
    {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU chV : String} {restOutU restInV : List (String × ℕ)} {optKU optKV : Option Proc}
    {cid : ℕ} {μs : List StepLabel}
    (hp : net.procs.Perm (u :: vNode :: restProcs))
    (hc : net.chans.Perm (e :: restChans)) (hcid : e.cid = cid)
    (hety : e.ty = .topBot) (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hpu : u.outBind.Perm ((chU, e.cid) :: restOutU))
    (hpv : vNode.inBind.Perm ((chV, e.cid) :: restInV))
    (haU : closeAction u.body chU = some optKU)
    (haV : closeAction vNode.body chV = some optKV)
    (hnU : optKU = none → u.inBind = [] ∧ restOutU = [])
    (hnV : optKV = none → restInV = [] ∧ vNode.outBind = [])
    (hnext : (camplLTS prog).MTr
      { procs :=
          (match optKU with | some kU => [{ u with outBind := restOutU, body := kU }] | none => [])
          ++ (match optKV with
            | some kV => [{ vNode with inBind := restInV, body := kV }] | none => [])
          ++ restProcs
        chans := restChans, nextPid := net.nextPid, nextCid := net.nextCid } μs n₃) :
    (camplLTS prog).MTr net (.closeChan cid :: μs) n₃ := by
  subst hcid
  cases optKU <;> cases optKV <;>
    exact .stepL (.closeTopBot hp hc hety hout hin hpu hpv haU haV hnU hnV) hnext

/-- Chain a `forkSplitTensor` transition into a `Cslib.LTS.MTr` trace. -/
theorem mtr_forkSplitTensor {prog : Program} {net n₃ : Network} {u vNode : ProcNode}
    {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU chV : String} {restOutU restInV inB₁ inB₂ outB₁ outB₂ : List (String × ℕ)}
    {c₁ c₂ d₁ d₂ : String} {in₁ out₁ in₂ out₂ : List String} {p₁ p₂ q : Proc}
    {t₁ t₂ : ChanType} {cid cid₁ cid₂ : ℕ} {μs : List StepLabel}
    (hp : net.procs.Perm (u :: vNode :: restProcs))
    (hc : net.chans.Perm (e :: restChans))
    (hcid : e.cid = cid) (hcid₁ : net.nextCid = cid₁) (hcid₂ : net.nextCid + 1 = cid₂)
    (hety : e.ty = .tensor t₁ t₂) (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hpu : u.outBind.Perm ((chU, e.cid) :: restOutU))
    (hpin : u.inBind.Perm (inB₁ ++ inB₂)) (hpout : restOutU.Perm (outB₁ ++ outB₂))
    (hfi₁ : inB₁.map Prod.fst = in₁) (hfi₂ : inB₂.map Prod.fst = in₂)
    (hfo₁ : outB₁.map Prod.fst = out₁) (hfo₂ : outB₂.map Prod.fst = out₂)
    (hpv : vNode.inBind.Perm ((chV, e.cid) :: restInV))
    (hbu : u.body = .fork chU c₁ in₁ out₁ p₁ c₂ in₂ out₂ p₂)
    (hbv : vNode.body = .split chV d₁ d₂ q)
    (hnext : (camplLTS prog).MTr
      { procs :=
          { pid := u.pid, env := u.env, inBind := inB₁,
            outBind := (c₁, net.nextCid) :: outB₁, body := p₁ } ::
          { pid := net.nextPid, env := u.env, inBind := inB₂,
            outBind := (c₂, net.nextCid + 1) :: outB₂, body := p₂ } ::
          { vNode with
            inBind := (d₁, net.nextCid) :: (d₂, net.nextCid + 1) :: restInV,
            body := q } :: restProcs
        chans := ⟨net.nextCid, t₁, u.pid, vNode.pid⟩ ::
          ⟨net.nextCid + 1, t₂, net.nextPid, vNode.pid⟩ ::
          redirectEdges restChans u.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd)
        nextPid := net.nextPid + 1, nextCid := net.nextCid + 2 } μs n₃) :
    (camplLTS prog).MTr net (.forkSplit cid cid₁ cid₂ :: μs) n₃ := by
  subst hcid; subst hcid₁; subst hcid₂
  exact .stepL
    (.forkSplitTensor hp hc hety hout hin hpu hpin hpout hfi₁ hfi₂ hfo₁ hfo₂ hpv hbu hbv) hnext

/-- Chain a `splitForkPar` transition into a `Cslib.LTS.MTr` trace. -/
theorem mtr_splitForkPar {prog : Program} {net n₃ : Network} {u vNode : ProcNode}
    {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU chV : String} {restOutU restInV inB₁ inB₂ outB₁ outB₂ : List (String × ℕ)}
    {c₁ c₂ d₁ d₂ : String} {in₁ out₁ in₂ out₂ : List String} {p q₁ q₂ : Proc}
    {t₁ t₂ : ChanType} {cid cid₁ cid₂ : ℕ} {μs : List StepLabel}
    (hp : net.procs.Perm (u :: vNode :: restProcs))
    (hc : net.chans.Perm (e :: restChans))
    (hcid : e.cid = cid) (hcid₁ : net.nextCid = cid₁) (hcid₂ : net.nextCid + 1 = cid₂)
    (hety : e.ty = .par t₁ t₂) (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hpu : u.outBind.Perm ((chU, e.cid) :: restOutU))
    (hpv : vNode.inBind.Perm ((chV, e.cid) :: restInV))
    (hpin : restInV.Perm (inB₁ ++ inB₂)) (hpout : vNode.outBind.Perm (outB₁ ++ outB₂))
    (hfi₁ : inB₁.map Prod.fst = in₁) (hfi₂ : inB₂.map Prod.fst = in₂)
    (hfo₁ : outB₁.map Prod.fst = out₁) (hfo₂ : outB₂.map Prod.fst = out₂)
    (hbu : u.body = .split chU d₁ d₂ p)
    (hbv : vNode.body = .fork chV c₁ in₁ out₁ q₁ c₂ in₂ out₂ q₂)
    (hnext : (camplLTS prog).MTr
      { procs :=
          { u with
            outBind := (d₁, net.nextCid) :: (d₂, net.nextCid + 1) :: restOutU, body := p } ::
          { pid := vNode.pid, env := vNode.env,
            inBind := (c₁, net.nextCid) :: inB₁, outBind := outB₁, body := q₁ } ::
          { pid := net.nextPid, env := vNode.env,
            inBind := (c₂, net.nextCid + 1) :: inB₂, outBind := outB₂, body := q₂ } :: restProcs
        chans := ⟨net.nextCid, t₁, u.pid, vNode.pid⟩ ::
          ⟨net.nextCid + 1, t₂, u.pid, net.nextPid⟩ ::
          redirectEdges restChans vNode.pid net.nextPid (inB₂.map Prod.snd) (outB₂.map Prod.snd)
        nextPid := net.nextPid + 1, nextCid := net.nextCid + 2 } μs n₃) :
    (camplLTS prog).MTr net (.forkSplit cid cid₁ cid₂ :: μs) n₃ := by
  subst hcid; subst hcid₁; subst hcid₂
  exact .stepL
    (.splitForkPar hp hc hety hout hin hpu hpv hpin hpout hfi₁ hfi₂ hfo₁ hfo₂ hbu hbv) hnext

/-- Chain a `negFlip` transition into a `Cslib.LTS.MTr` trace. -/
theorem mtr_negFlip {prog : Program} {net n₃ : Network} {u vNode : ProcNode}
    {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU chV : String} {restOutU restInV : List (String × ℕ)} {newU newV : String}
    {kU kV : Proc} {t : ChanType} {cid : ℕ} {μs : List StepLabel}
    (hp : net.procs.Perm (u :: vNode :: restProcs))
    (hc : net.chans.Perm (e :: restChans)) (hcid : e.cid = cid)
    (hety : e.ty = .neg t) (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hpu : u.outBind.Perm ((chU, e.cid) :: restOutU))
    (hpv : vNode.inBind.Perm ((chV, e.cid) :: restInV))
    (hbu : u.body = .neg chU newU kU) (hbv : vNode.body = .neg chV newV kV)
    (hnext : (camplLTS prog).MTr
      { procs :=
          { pid := u.pid, env := u.env, inBind := (newU, e.cid) :: u.inBind,
            outBind := restOutU, body := kU } ::
          { pid := vNode.pid, env := vNode.env, inBind := restInV,
            outBind := (newV, e.cid) :: vNode.outBind, body := kV } :: restProcs
        chans := ⟨e.cid, t, vNode.pid, u.pid⟩ :: restChans
        nextPid := net.nextPid, nextCid := net.nextCid } μs n₃) :
    (camplLTS prog).MTr net (.negFlip cid :: μs) n₃ := by
  subst hcid
  exact .stepL (.negFlip hp hc hety hout hin hpu hpv hbu hbv) hnext

/-- Chain an `identFuse` transition into a `Cslib.LTS.MTr` trace. -/
theorem mtr_identFuse {prog : Program} {net n₃ : Network} {u xNode yNode : ProcNode}
    {restProcs : List ProcNode} {e₁ e₂ : ChanEdge} {restChans : List ChanEdge}
    {chIn chOut : String} {t : ChanType} {cid₁ cid₂ : ℕ} {μs : List StepLabel}
    (hp : net.procs.Perm (u :: xNode :: yNode :: restProcs))
    (hc : net.chans.Perm (e₁ :: e₂ :: restChans))
    (hcid₁ : e₁.cid = cid₁) (hcid₂ : e₂.cid = cid₂)
    (hbu : u.body = .ident chIn chOut)
    (hinU : u.inBind = [(chIn, e₁.cid)]) (houtU : u.outBind = [(chOut, e₂.cid)])
    (ht1 : e₁.ty = t) (ht2 : e₂.ty = t)
    (he1out : e₁.outPid = xNode.pid) (he1in : e₁.inPid = u.pid)
    (he2out : e₂.outPid = u.pid) (he2in : e₂.inPid = yNode.pid)
    (hnext : (camplLTS prog).MTr
      { procs :=
          { xNode with outBind := rebindCid xNode.outBind e₁.cid net.nextCid } ::
          { yNode with inBind := rebindCid yNode.inBind e₂.cid net.nextCid } :: restProcs
        chans := ⟨net.nextCid, t, xNode.pid, yNode.pid⟩ :: restChans
        nextPid := net.nextPid, nextCid := net.nextCid + 1 } μs n₃) :
    (camplLTS prog).MTr net (.identFuse cid₁ cid₂ :: μs) n₃ := by
  subst hcid₁; subst hcid₂
  exact .stepL (.identFuse hp hc hbu hinU houtU ht1 ht2 he1out he1in he2out he2in) hnext

/-- Chain a `racePut` transition into a `Cslib.LTS.MTr` trace. -/
theorem mtr_racePut {prog : Program} {net n₃ : Network} {u vNode : ProcNode}
    {restProcs : List ProcNode} {e : ChanEdge} {restChans : List ChanEdge}
    {chU chV : String} {expr : Expr} {kU chosen : Proc} {branches : List (String × Proc)}
    {a : SeqType} {c : ChanType} {pid : ℕ} {μs : List StepLabel}
    (hp : net.procs.Perm (u :: vNode :: restProcs))
    (hc : net.chans.Perm (e :: restChans)) (hpid : vNode.pid = pid)
    (hety : e.ty = .put a c) (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hbu : (chU, e.cid) ∈ u.outBind) (hbv : (chV, e.cid) ∈ vNode.inBind)
    (hbuB : u.body = .put chU expr kU) (hbvB : vNode.body = .race branches)
    (hmem : (chV, chosen) ∈ branches)
    (hnext : (camplLTS prog).MTr
      { procs := u :: { vNode with body := chosen } :: restProcs
        chans := e :: restChans, nextPid := net.nextPid, nextCid := net.nextCid } μs n₃) :
    (camplLTS prog).MTr net (.raceSelect pid chV :: μs) n₃ := by
  subst hpid
  exact .stepL (.racePut hp hc hety hout hin hbu hbv hbuB hbvB hmem) hnext

/-!
## Reusable Built-In Console Service (`main.tex:225`)
-/

/-- Process definition for the built-in terminal service on output channel `Console`
(`main.tex:225`): handles `ConsolePut` (receiving a string and looping) and `ConsoleClose`
(halting). -/
@[expose]
def consoleServiceDef : ProcDef :=
  { name := "consoleService"
    sig := { vars := [], ins := [], outs := [("console", .console)] }
    body := .hcase "console"
      [ ("ConsolePut", .get "console" "out_msg" (.call "consoleService" [] [] ["console"]))
      , ("ConsoleClose", .halt "console") ] }

/-- Typing proof for `consoleServiceDef` inside any program whose protocol environment is
`standardProtoEnv` and whose process lookup resolves `"consoleService"` to `consoleServiceDef`. -/
theorem consoleService_hasType {prog : Program}
    (hprotos : prog.protos = standardProtoEnv)
    (hlook : prog.lookupProc "consoleService" = some consoleServiceDef) :
    HasType prog [] [] [("console", .console)] consoleServiceDef.body := by
  refine .hcaseCoproto (rest := []) (name := "Console") (a := .unit)
    (pbs := [("ConsolePut", .get .string .console), ("ConsoleClose", .topBot)])
    (.refl _) (by rw [hprotos]; rfl) ?_ ?_
  · intro h nextTy hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h2
    · cases h1; rfl
    · cases h2; rfl
  · intro h nextTy body hmem hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h2
    · cases h1
      have hb : body = .get "console" "out_msg" (.call "consoleService" [] [] ["console"]) :=
        Option.some.inj hbr.symm
      subst hb
      refine .getOut (rest := []) (.refl _) ?_
      exact .call hlook .nil rfl rfl (.refl _) (.refl _)
    · cases h2
      have hb : body = .halt "console" := Option.some.inj hbr.symm
      subst hb
      exact .haltOut rfl rfl

/-- `consoleServiceDef` satisfies all `ProgWellTyped` obligations in any program with
`standardProtoEnv` and `"consoleService"` bound to `consoleServiceDef`. -/
theorem consoleServiceDef_wellTyped {prog : Program}
    (hprotos : prog.protos = standardProtoEnv)
    (hlook : prog.lookupProc "consoleService" = some consoleServiceDef) :
    (consoleServiceDef.sig.vars.map Prod.fst).Nodup ∧
    (consoleServiceDef.sig.ins.map Prod.fst).Nodup ∧
    (consoleServiceDef.sig.outs.map Prod.fst).Nodup ∧
    List.Disjoint (consoleServiceDef.sig.ins.map Prod.fst)
      (consoleServiceDef.sig.outs.map Prod.fst) ∧
    HasType prog consoleServiceDef.sig.vars consoleServiceDef.sig.ins
      consoleServiceDef.sig.outs consoleServiceDef.body :=
  ⟨by decide, by decide, by decide, by simp [consoleServiceDef, List.Disjoint],
    consoleService_hasType hprotos hlook⟩

/-- `consoleServiceDef` has no sequential parameters. -/
theorem consoleServiceDef_sig_vars : consoleServiceDef.sig.vars = [] :=
  rfl

/-- Body of `consoleServiceDef`. -/
theorem consoleServiceDef_body :
    consoleServiceDef.body =
      .hcase "console"
        [ ("ConsolePut", .get "console" "out_msg" (.call "consoleService" [] [] ["console"]))
        , ("ConsoleClose", .halt "console") ] :=
  rfl

/-!
## Example 1: Hello World (`ex:helloworld`, `main.tex:226–238`)
-/

/-- `helloworld :: | Console =>` (`main.tex:227–232`). -/
@[expose]
def ex1HelloWorldDef : ProcDef :=
  { name := "helloworld"
    sig := { vars := [], ins := [("console", .console)], outs := [] }
    body :=
      .hput "console" "ConsolePut"
        (.put "console" (Expr.ofString "Hello World!")
          (.hput "console" "ConsoleClose"
            (.halt "console"))) }

/-- Complete program for Example 1 (`ex:helloworld`, `main.tex:226–238`). -/
@[expose]
def ex1Prog : Program :=
  { protos := standardProtoEnv
    procs := [ex1HelloWorldDef, consoleServiceDef] }

/-- Closed `run` network body plugging `consoleService` with `helloworld` (`main.tex:236–238`). -/
@[expose]
def ex1RunBody : Proc :=
  .plug "console" .console [] [] (.call "consoleService" [] [] ["console"])
    [] [] (.call "helloworld" [] ["console"] [])

/-- `helloworld` is well-typed in any program with `standardProtoEnv`. -/
theorem ex1HelloWorld_hasType {prog : Program} (hprotos : prog.protos = standardProtoEnv) :
    HasType prog [] [("console", .console)] [] ex1HelloWorldDef.body := by
  refine .hputCoproto (rest := []) (name := "Console") (a := .unit) (h := "ConsolePut")
    (nextTy := .get .string .console) (.refl _) (by rw [hprotos]; rfl) ?_
  refine .putIn (rest := []) (.refl _) (exprHasType_ofString prog [] "Hello World!") ?_
  refine .hputCoproto (rest := []) (name := "Console") (a := .unit) (h := "ConsoleClose")
    (nextTy := .topBot) (.refl _) (by rw [hprotos]; rfl) ?_
  exact .haltIn rfl rfl

/-- `ex1HelloWorldDef` satisfies all `ProgWellTyped` obligations in any program with
`standardProtoEnv`. -/
theorem ex1HelloWorldDef_wellTyped {prog : Program} (hprotos : prog.protos = standardProtoEnv) :
    (ex1HelloWorldDef.sig.vars.map Prod.fst).Nodup ∧
    (ex1HelloWorldDef.sig.ins.map Prod.fst).Nodup ∧
    (ex1HelloWorldDef.sig.outs.map Prod.fst).Nodup ∧
    List.Disjoint (ex1HelloWorldDef.sig.ins.map Prod.fst)
      (ex1HelloWorldDef.sig.outs.map Prod.fst) ∧
    HasType prog ex1HelloWorldDef.sig.vars ex1HelloWorldDef.sig.ins
      ex1HelloWorldDef.sig.outs ex1HelloWorldDef.body :=
  ⟨by decide, by decide, by decide, by simp [ex1HelloWorldDef, List.Disjoint],
    ex1HelloWorld_hasType hprotos⟩

/-- `ex1HelloWorldDef` has no sequential parameters. -/
theorem ex1HelloWorldDef_sig_vars : ex1HelloWorldDef.sig.vars = [] :=
  rfl

/-- Body of `ex1HelloWorldDef`. -/
theorem ex1HelloWorldDef_body :
    ex1HelloWorldDef.body =
      .hput "console" "ConsolePut"
        (.put "console" (Expr.ofString "Hello World!")
          (.hput "console" "ConsoleClose"
            (.halt "console"))) :=
  rfl

/-- Example 1 program is well-typed (`ProgWellTyped ex1Prog`). -/
theorem ex1_progWellTyped : ProgWellTyped ex1Prog := by
  intro d hd
  simp only [ex1Prog, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact ex1HelloWorldDef_wellTyped rfl
  · exact consoleServiceDef_wellTyped rfl rfl

/-- Example 1 `run` body is well-typed (`HasType ex1Prog [] [] [] ex1RunBody`). -/
theorem ex1_run_hasType : HasType ex1Prog [] [] [] ex1RunBody := by
  refine .plug (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.call (fname := "consoleService") (d := consoleServiceDef) rfl .nil rfl rfl (.refl _)
      (.refl _))
    (.call (fname := "helloworld") (d := ex1HelloWorldDef) rfl .nil rfl rfl (.refl _) (.refl _))

/-- Example 1 executes from `initNetwork ex1RunBody`, sends `ConsolePut`, prints
`"Hello World!"`, sends `ConsoleClose`, closes channel `0`, and halts cleanly. -/
theorem ex1_terminating_trace :
    ∃ net',
      (camplLTS ex1Prog).MTr (initNetwork ex1RunBody)
        [ .plugSpawn 0
        , .procCall 0 "consoleService"
        , .procCall 1 "helloworld"
        , .handle 0 "ConsolePut"
        , .comm 0 (Val.ofString "Hello World!")
        , .procCall 0 "consoleService"
        , .handle 0 "ConsoleClose"
        , .closeChan 0 ] net' ∧
      net'.IsHalted := by
  refine ⟨{ procs := [], chans := [], nextPid := 2, nextCid := 1 }, ?_, ⟨rfl, rfl⟩⟩
  refine mtr_init_plugSpawn ?_
  refine mtr_procCall (.refl _) rfl rfl rfl rfl rfl rebind_nil (rebind_singleton _ _ _) ?_
  dsimp only [consoleServiceDef, List.map, List.zip]
  refine mtr_procCall (List.Perm.swap _ _ _) rfl rfl rfl rfl rfl
    (rebind_singleton _ _ _) rebind_nil ?_
  dsimp only [ex1HelloWorldDef, List.map, List.zip]
  refine mtr_handleCoproto (List.Perm.swap _ _ _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl rfl rfl ?_
  refine mtr_commGet (.refl _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (evalExpr_ofString ex1Prog [] "Hello World!") ?_
  refine mtr_procCall (.refl _) rfl rfl rfl rfl rfl rebind_nil (rebind_singleton _ _ _) ?_
  dsimp only [consoleServiceDef, List.map, List.zip]
  refine mtr_handleCoproto (.refl _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl rfl rfl ?_
  refine mtr_closeTopBot (restOutU := []) (restInV := []) (optKU := none) (optKV := none)
    (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
    (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) ?_
  exact .refl

/-!
## Example 2: Server Echoes Client (`ex:serverecho`, `main.tex:246–278`)
-/

/-- Channel type of Example 2: `Put([Char] | Get([Char] | TopBot))`. -/
@[expose]
def ex2ChanTy : ChanType :=
  .put .string (.get .string .topBot)

/-- `client :: | => Put([Char] | Get([Char] | TopBot))` (`main.tex:260–266`). -/
@[expose]
def ex2ClientDef : ProcDef :=
  { name := "client"
    sig := { vars := [], ins := [], outs := [("ch", ex2ChanTy)] }
    body :=
      .put "ch" (Expr.ofString "Hello Server!")
        (.get "ch" "echo" (.halt "ch")) }

/-- `server :: | Put([Char] | Get([Char] | TopBot)) =>` (`main.tex:272–278`). -/
@[expose]
def ex2ServerDef : ProcDef :=
  { name := "server"
    sig := { vars := [], ins := [("ch", ex2ChanTy)], outs := [] }
    body :=
      .get "ch" "msg"
        (.put "ch" (.eVar "msg") (.halt "ch")) }

/-- Complete program for Example 2 (`ex:serverecho`, `main.tex:246–278`). -/
@[expose]
def ex2Prog : Program :=
  { protos := standardProtoEnv
    procs := [ex2ClientDef, ex2ServerDef] }

/-- `run` body for Example 2 (`main.tex:247–250`). -/
@[expose]
def ex2RunBody : Proc :=
  .plug "ch" ex2ChanTy [] [] (.call "client" [] [] ["ch"]) [] [] (.call "server" [] ["ch"] [])

/-- Example 2 program is well-typed. -/
theorem ex2_progWellTyped : ProgWellTyped ex2Prog := by
  intro d hd
  simp only [ex2Prog, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · refine ⟨by decide, by decide, by decide, by simp [ex2ClientDef, List.Disjoint], ?_⟩
    exact .putOut (.refl _) (exprHasType_ofString ex2Prog [] "Hello Server!")
      (.getOut (.refl _) (.haltOut rfl rfl))
  · refine ⟨by decide, by decide, by decide, by simp [ex2ServerDef, List.Disjoint], ?_⟩
    exact .getIn (.refl _) (.putIn (.refl _) (.eVar rfl) (.haltIn rfl rfl))

/-- Example 2 `run` body is well-typed. -/
theorem ex2_run_hasType : HasType ex2Prog [] [] [] ex2RunBody :=
  .plug (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.call (fname := "client") (d := ex2ClientDef) rfl .nil rfl rfl (.refl _) (.refl _))
    (.call (fname := "server") (d := ex2ServerDef) rfl .nil rfl rfl (.refl _) (.refl _))

/-- Example 2 executes cleanly: `client` sends `"Hello Server!"`, `server` echoes
`"Hello Server!"` back, and both processes close the channel and halt. -/
theorem ex2_terminating_trace :
    ∃ net',
      (camplLTS ex2Prog).MTr (initNetwork ex2RunBody)
        [ .plugSpawn 0
        , .procCall 0 "client"
        , .procCall 1 "server"
        , .comm 0 (Val.ofString "Hello Server!")
        , .comm 0 (Val.ofString "Hello Server!")
        , .closeChan 0 ] net' ∧
      net'.IsHalted := by
  refine ⟨{ procs := [], chans := [], nextPid := 2, nextCid := 1 }, ?_, ⟨rfl, rfl⟩⟩
  refine mtr_init_plugSpawn ?_
  refine mtr_procCall (.refl _) rfl rfl rfl rfl rfl rebind_nil (rebind_singleton _ _ _) ?_
  dsimp only [ex2ClientDef, List.map, List.zip]
  refine mtr_procCall (List.Perm.swap _ _ _) rfl rfl rfl rfl rfl
    (rebind_singleton _ _ _) rebind_nil ?_
  dsimp only [ex2ServerDef, List.map, List.zip]
  refine mtr_commPut (List.Perm.swap _ _ _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (evalExpr_ofString ex2Prog [] "Hello Server!") ?_
  refine mtr_commGet (.refl _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (by simp only [evalExpr_eVar, assocLookup_cons_self]) ?_
  refine mtr_closeTopBot (restOutU := []) (restInV := []) (optKU := none) (optKV := none)
    (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
    (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) ?_
  exact .refl

/-- Inlined recursion-free variant of Example 2 directly witnessing
`reachable_terminates_of_recursionFree` (no `call` or `use` commands). -/
@[expose]
def ex2InlineBody : Proc :=
  .plug "ch" ex2ChanTy [] [] ex2ClientDef.body [] [] ex2ServerDef.body

/-- Non-vacuity witness for `reachable_terminates_of_recursionFree`: `ex2InlineBody` is
well-typed, recursion-free, has no infinite execution, and terminates within `procSize` steps. -/
theorem ex2Inline_strong_normalization :
    (¬ ∃ ss μs, (camplLTS ex2Prog).OmegaExecution ss μs ∧ ss 0 = initNetwork ex2InlineBody) ∧
    (∃ μs net', (camplLTS ex2Prog).MTr (initNetwork ex2InlineBody) μs net' ∧
      net'.IsHalted ∧ μs.length ≤ procSize ex2InlineBody) := by
  have hty : HasType ex2Prog [] [] [] ex2InlineBody :=
    .plug (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (.putOut (.refl _) (exprHasType_ofString ex2Prog [] "Hello Server!")
        (.getOut (.refl _) (.haltOut rfl rfl)))
      (.getIn (.refl _) (.putIn (.refl _) (.eVar rfl) (.haltIn rfl rfl)))
  have hrf : ex2InlineBody.IsRecursionFree := by
    simp [ex2InlineBody, ex2ClientDef, ex2ServerDef, Proc.IsRecursionFree]
  exact reachable_terminates_of_recursionFree ex2_progWellTyped hty hrf

/-!
## Example 3: Broadcast (`ex:broadcastmsg`, `main.tex:301–311`)
-/

/-- `broadcast(confirmation_msg | source, dest1 => dest2)` (`main.tex:302–311`). -/
@[expose]
def ex3BroadcastDef : ProcDef :=
  { name := "broadcast"
    sig :=
      { vars := [("confirmation_msg", .string)]
        ins :=
          [ ("source", .put .string (.get .string .topBot))
          , ("dest1", .get .string .topBot) ]
        outs := [("dest2", .put .string .topBot)] }
    body :=
      .get "source" "msg"
        (.put "dest1" (.eVar "msg")
          (.put "dest2" (.eVar "msg")
            (.put "source" (.eVar "confirmation_msg")
              (.close "source"
                (.close "dest1"
                  (.halt "dest2")))))) }

/-- Complete program for Example 3 (`ex:broadcastmsg`, `main.tex:301–311`). -/
@[expose]
def ex3Prog : Program :=
  { protos := standardProtoEnv
    procs := [ex3BroadcastDef] }

/-- Closed test harness plugging a source, `dest1` receiver, `dest2` receiver, and `broadcast`. -/
@[expose]
def ex3RunBody : Proc :=
  .plug "source" (.put .string (.get .string .topBot)) [] []
    (.put "source" (Expr.ofString "alert") (.get "source" "ack" (.halt "source")))
    [] []
    (.plug "dest1" (.get .string .topBot) [] []
      (.get "dest1" "d1" (.halt "dest1"))
      ["source"] []
      (.plug "dest2" (.put .string .topBot) ["source", "dest1"] []
        (.call "broadcast" [Expr.ofString "ok"] ["source", "dest1"] ["dest2"])
        [] []
        (.get "dest2" "d2" (.halt "dest2"))))

/-- Example 3 program is well-typed (`ProgWellTyped ex3Prog`). -/
theorem ex3_progWellTyped : ProgWellTyped ex3Prog := by
  intro d hd
  simp only [ex3Prog, List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro x hx hy
    simp only [ex3BroadcastDef, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> exact absurd hy (by decide)
  · refine .getIn (.refl _) ?_
    refine .putIn (List.Perm.swap _ _ _) (.eVar rfl) ?_
    refine .putOut (.refl _) (.eVar rfl) ?_
    refine .putIn (List.Perm.swap _ _ _) (.eVar rfl) ?_
    refine .closeIn (.refl _) ?_
    refine .closeIn (.refl _) ?_
    exact .haltOut rfl rfl

/-- Example 3 harness is well-typed (`HasType ex3Prog [] [] [] ex3RunBody`). -/
theorem ex3_run_hasType : HasType ex3Prog [] [] [] ex3RunBody := by
  refine .plug (Δin₁ := []) (Δin₂ := []) (Δout₁ := []) (Δout₂ := [])
    (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.putOut (.refl _) (exprHasType_ofString ex3Prog [] "alert")
      (.getOut (.refl _) (.haltOut rfl rfl))) ?_
  refine .plug (Δin₁ := []) (Δin₂ := [("source", .put .string (.get .string .topBot))])
    (Δout₁ := []) (Δout₂ := [])
    (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.getOut (.refl _) (.haltOut rfl rfl)) ?_
  refine .plug (Δin₁ := [("source", .put .string (.get .string .topBot)),
      ("dest1", .get .string .topBot)]) (Δin₂ := []) (Δout₁ := []) (Δout₂ := [])
    (List.Perm.swap _ _ _) (.refl _) rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) ?_
    (.getIn (.refl _) (.haltIn rfl rfl))
  exact .call (fname := "broadcast") (d := ex3BroadcastDef) rfl
    (.cons (exprHasType_ofString ex3Prog [] "ok") .nil) rfl rfl (.refl _) (.refl _)

/-- Example 3 executes cleanly: `"alert"` is forwarded to both `dest1` and `dest2`, `"ok"` is
returned to `source`, and all three channels close cleanly. -/
theorem ex3_terminating_trace :
    ∃ net',
      (camplLTS ex3Prog).MTr (initNetwork ex3RunBody)
        [ .plugSpawn 0
        , .plugSpawn 1
        , .plugSpawn 2
        , .procCall 2 "broadcast"
        , .comm 0 (Val.ofString "alert")
        , .comm 1 (Val.ofString "alert")
        , .comm 2 (Val.ofString "alert")
        , .comm 0 (Val.ofString "ok")
        , .closeChan 0
        , .closeChan 1
        , .closeChan 2 ] net' ∧
      net'.IsHalted := by
  refine ⟨{ procs := [], chans := [], nextPid := 4, nextCid := 3 }, ?_, ⟨rfl, rfl⟩⟩
  refine mtr_init_plugSpawn ?_
  refine mtr_plugSpawn (inB₁ := []) (inB₂ := [("source", 0)]) (outB₁ := []) (outB₂ := [])
    (List.Perm.swap _ _ _) (.refl _) (.refl _) rfl rfl rfl rfl rfl rfl ?_
  simp only [redirectEdges_cons, redirectEdges_nil, List.map, List.contains, List.elem,
    beq_self_eq_true, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine mtr_plugSpawn (inB₁ := [("source", 0), ("dest1", 1)]) (inB₂ := [])
    (outB₁ := []) (outB₂ := []) (List.Perm.swap _ _ _) (List.Perm.swap _ _ _) (.refl _)
    rfl rfl rfl rfl rfl rfl ?_
  simp only [List.map, redirectEdges_empty_moves]
  refine mtr_procCall (.refl _) rfl rfl rfl
    (by simp only [evalExprs_cons, evalExprs_nil, evalExpr_ofString]; rfl) rfl
    (rebind_pair _ _ _ _ _ _) (rebind_singleton _ _ _) ?_
  dsimp only [ex3BroadcastDef, List.map, List.zip]
  refine mtr_commPut
    (List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))
      (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _)))
    (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _))
    rfl rfl rfl rfl (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (evalExpr_ofString ex3Prog [] "alert") ?_
  refine mtr_commGet
    (List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))
      (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _))
        (List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _)))))
    (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _))
    rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl rfl
    (by simp only [evalExpr_eVar, assocLookup_cons_self]) ?_
  refine mtr_commPut
    (List.Perm.trans (List.Perm.swap _ _ _)
      (List.Perm.cons _ (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _))
        (List.Perm.swap _ _ _))))
    (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _))
    rfl rfl rfl rfl (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (by simp only [evalExpr_eVar, assocLookup_cons_self]) ?_
  refine mtr_commGet
    (List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))
      (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _)))
    (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _))
    rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (by simp only [evalExpr_eVar, assocLookup_cons_ne (by decide : "msg" ≠ "confirmation_msg"),
      List.zipWith_cons_cons, assocLookup_cons_self]) ?_
  refine mtr_closeTopBot (restOutU := []) (restInV := [("dest1", 1)])
    (optKU := none) (optKV := some (.close "dest1" (.halt "dest2")))
    (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
    (fun _ ↦ ⟨rfl, rfl⟩) (by decide) ?_
  dsimp only [List.append]
  refine mtr_closeTopBot (restOutU := []) (restInV := [])
    (optKU := none) (optKV := some (.halt "dest2"))
    (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _))
    (List.Perm.swap _ _ _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
    (fun _ ↦ ⟨rfl, rfl⟩) (by decide) ?_
  dsimp only [List.append]
  refine mtr_closeTopBot (restOutU := []) (restInV := [])
    (optKU := none) (optKV := none)
    (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
    (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) ?_
  exact .refl

/-!
## Example 4: Server ID (`ex:serverid-run`, `main.tex:366–373`, Appendix C `main.tex:712–729`)
-/

/-- Channel type of Example 4: `Put([Char] | Get(Int | TopBot))`. -/
@[expose]
def ex4ChanTy : ChanType :=
  .put .string (.get .int .topBot)

/-- `server :: Int | Put([Char] | Get(Int | TopBot)) =>` (`main.tex:367–372`, `713–718`). -/
@[expose]
def ex4ServerDef : ProcDef :=
  { name := "server"
    sig := { vars := [("server_id", .int)], ins := [("ch", ex4ChanTy)], outs := [] }
    body := .get "ch" "msg" (.put "ch" (.eVar "server_id") (.halt "ch")) }

/-- `client :: | => Put([Char] | Get(Int | TopBot))` (`main.tex:719–724`). -/
@[expose]
def ex4ClientDef : ProcDef :=
  { name := "client"
    sig := { vars := [], ins := [], outs := [("ch", ex4ChanTy)] }
    body := .put "ch" (Expr.ofString "Hello Server!") (.get "ch" "int" (.halt "ch")) }

/-- Complete program for Example 4 / Appendix C. -/
@[expose]
def ex4Prog : Program :=
  { protos := standardProtoEnv
    procs := [ex4ServerDef, ex4ClientDef] }

/-- `run` body plugging `client( | => ch )` with `server( 5 | ch => )` (`main.tex:725–728`). -/
@[expose]
def ex4RunBody : Proc :=
  .plug "ch" ex4ChanTy [] [] (.call "client" [] [] ["ch"])
    [] [] (.call "server" [.eInt 5] ["ch"] [])

/-- Example 4 program is well-typed. -/
theorem ex4_progWellTyped : ProgWellTyped ex4Prog := by
  intro d hd
  simp only [ex4Prog, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · refine ⟨by decide, by decide, by decide, by simp [ex4ServerDef, List.Disjoint], ?_⟩
    exact .getIn (.refl _) (.putIn (.refl _) (.eVar rfl) (.haltIn rfl rfl))
  · refine ⟨by decide, by decide, by decide, by simp [ex4ClientDef, List.Disjoint], ?_⟩
    exact .putOut (.refl _) (exprHasType_ofString ex4Prog [] "Hello Server!")
      (.getOut (.refl _) (.haltOut rfl rfl))

/-- Example 4 `run` body is well-typed. -/
theorem ex4_run_hasType : HasType ex4Prog [] [] [] ex4RunBody :=
  .plug (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.call (fname := "client") (d := ex4ClientDef) rfl .nil rfl rfl (.refl _) (.refl _))
    (.call (fname := "server") (d := ex4ServerDef) rfl (.cons (.eInt 5) .nil) rfl rfl
      (.refl _) (.refl _))

/-- Example 4 executes cleanly: `client` sends `"Hello Server!"`, `server` replies `5`, and both
halt. -/
theorem ex4_terminating_trace :
    ∃ net',
      (camplLTS ex4Prog).MTr (initNetwork ex4RunBody)
        [ .plugSpawn 0
        , .procCall 0 "client"
        , .procCall 1 "server"
        , .comm 0 (Val.ofString "Hello Server!")
        , .comm 0 (.vInt 5)
        , .closeChan 0 ] net' ∧
      net'.IsHalted := by
  refine ⟨{ procs := [], chans := [], nextPid := 2, nextCid := 1 }, ?_, ⟨rfl, rfl⟩⟩
  refine mtr_init_plugSpawn ?_
  refine mtr_procCall (.refl _) rfl rfl rfl rfl rfl rebind_nil (rebind_singleton _ _ _) ?_
  dsimp only [ex4ClientDef, List.map, List.zip]
  refine mtr_procCall (List.Perm.swap _ _ _) rfl rfl rfl
    (by simp only [evalExprs_cons, evalExprs_nil, evalExpr_eInt]; rfl) rfl
    (rebind_singleton _ _ _) rebind_nil ?_
  dsimp only [ex4ServerDef, List.map, List.zip]
  refine mtr_commPut (List.Perm.swap _ _ _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (evalExpr_ofString ex4Prog [] "Hello Server!") ?_
  refine mtr_commGet (.refl _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (by simp only [evalExpr_eVar, assocLookup_cons_ne (by decide : "msg" ≠ "server_id"),
      List.zipWith_cons_cons, assocLookup_cons_self]) ?_
  refine mtr_closeTopBot (restOutU := []) (restInV := []) (optKU := none) (optKV := none)
    (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
    (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) ?_
  exact .refl

/-!
## Example 5: Tensor `(*)` Fork/Split (`ex:clientfork`, `main.tex:396–420`) and Par `(+)` Dual
(Appendix D Figures 1–2)
-/

/-- Single-message channel type `Put([Char] | TopBot)`. -/
@[expose]
def putStrChanTy : ChanType :=
  .put .string .topBot

/-- `client :: | => Put([Char] | TopBot)` (`main.tex:397–401`). -/
@[expose]
def ex5ClientDef : ProcDef :=
  { name := "client"
    sig := { vars := [], ins := [], outs := [("ch", putStrChanTy)] }
    body := .put "ch" (Expr.ofString "Hello Server!") (.halt "ch") }

/-- `two_clients :: | => Put([Char]|TopBot) (*) Put([Char]|TopBot)` (`main.tex:402–406`). -/
@[expose]
def ex5TwoClientsDef : ProcDef :=
  { name := "two_clients"
    sig := { vars := [], ins := [], outs := [("two_ch", .tensor putStrChanTy putStrChanTy)] }
    body :=
      .fork "two_ch"
        "ch1" [] [] (.call "client" [] [] ["ch1"])
        "ch2" [] [] (.call "client" [] [] ["ch2"]) }

/-- `server :: | Put([Char]|TopBot) (*) Put([Char]|TopBot) =>` (`main.tex:407–415`). -/
@[expose]
def ex5ServerDef : ProcDef :=
  { name := "server"
    sig := { vars := [], ins := [("two_ch", .tensor putStrChanTy putStrChanTy)], outs := [] }
    body :=
      .split "two_ch" "ch1" "ch2"
        (.get "ch1" "msg"
          (.close "ch1"
            (.get "ch2" "msg"
              (.halt "ch2")))) }

/-- Complete program for Example 5 (`ex:clientfork`, `main.tex:396–420`). -/
@[expose]
def ex5Prog : Program :=
  { protos := standardProtoEnv
    procs := [ex5ClientDef, ex5TwoClientsDef, ex5ServerDef] }

/-- `run` body for Example 5 (`main.tex:416–419`). -/
@[expose]
def ex5RunBody : Proc :=
  .plug "two_ch" (.tensor putStrChanTy putStrChanTy) [] []
    (.call "two_clients" [] [] ["two_ch"])
    [] [] (.call "server" [] ["two_ch"] [])

/-- Example 5 program is well-typed. -/
theorem ex5_progWellTyped : ProgWellTyped ex5Prog := by
  intro d hd
  simp only [ex5Prog, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · refine ⟨by decide, by decide, by decide, by simp [ex5ClientDef, List.Disjoint], ?_⟩
    exact .putOut (.refl _) (exprHasType_ofString ex5Prog [] "Hello Server!") (.haltOut rfl rfl)
  · refine ⟨by decide, by decide, by decide, by simp [ex5TwoClientsDef, List.Disjoint], ?_⟩
    exact .forkTensor (.refl _) (.refl _) (.refl _) rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide)
      (.call (fname := "client") (d := ex5ClientDef) rfl .nil rfl rfl (.refl _) (.refl _))
      (.call (fname := "client") (d := ex5ClientDef) rfl .nil rfl rfl (.refl _) (.refl _))
  · refine ⟨by decide, by decide, by decide, by simp [ex5ServerDef, List.Disjoint], ?_⟩
    exact .splitTensor (.refl _) (by decide) (by decide) (by decide) (by decide) (by decide)
      (.getIn (.refl _) (.closeIn (.refl _) (.getIn (.refl _) (.haltIn rfl rfl))))

/-- Example 5 `run` body is well-typed. -/
theorem ex5_run_hasType : HasType ex5Prog [] [] [] ex5RunBody :=
  .plug (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.call (fname := "two_clients") (d := ex5TwoClientsDef) rfl .nil rfl rfl (.refl _) (.refl _))
    (.call (fname := "server") (d := ex5ServerDef) rfl .nil rfl rfl (.refl _) (.refl _))

/-- Example 5 executes cleanly: `two_clients` forks into two `client` processes connected to
`server` along channels `1` and `2`, both deliver `"Hello Server!"`, and all processes halt. -/
theorem ex5_terminating_trace :
    ∃ net',
      (camplLTS ex5Prog).MTr (initNetwork ex5RunBody)
        [ .plugSpawn 0
        , .procCall 0 "two_clients"
        , .procCall 1 "server"
        , .forkSplit 0 1 2
        , .procCall 0 "client"
        , .procCall 2 "client"
        , .comm 1 (Val.ofString "Hello Server!")
        , .closeChan 1
        , .comm 2 (Val.ofString "Hello Server!")
        , .closeChan 2 ] net' ∧
      net'.IsHalted := by
  refine ⟨{ procs := [], chans := [], nextPid := 3, nextCid := 3 }, ?_, ⟨rfl, rfl⟩⟩
  refine mtr_init_plugSpawn ?_
  refine mtr_procCall (.refl _) rfl rfl rfl rfl rfl rebind_nil (rebind_singleton _ _ _) ?_
  dsimp only [ex5TwoClientsDef, List.map, List.zip]
  refine mtr_procCall (List.Perm.swap _ _ _) rfl rfl rfl rfl rfl
    (rebind_singleton _ _ _) rebind_nil ?_
  dsimp only [ex5ServerDef, List.map, List.zip]
  refine mtr_forkSplitTensor (restOutU := []) (restInV := [])
    (inB₁ := []) (inB₂ := []) (outB₁ := []) (outB₂ := [])
    (List.Perm.swap _ _ _) (.refl _) rfl rfl rfl rfl rfl rfl
    (.refl _) (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) rfl rfl ?_
  simp only [redirectEdges_nil, List.map]
  refine mtr_procCall (.refl _) rfl rfl rfl rfl rfl rebind_nil (rebind_singleton _ _ _) ?_
  dsimp only [ex5ClientDef, List.map, List.zip]
  refine mtr_procCall (List.Perm.swap _ _ _) rfl rfl rfl rfl rfl
    rebind_nil (rebind_singleton _ _ _) ?_
  dsimp only [ex5ClientDef, List.map, List.zip]
  refine mtr_commPut
    (List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _)))
    (.refl _) rfl rfl rfl rfl (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (evalExpr_ofString ex5Prog [] "Hello Server!") ?_
  refine mtr_closeTopBot (restOutU := []) (restInV := [("ch2", 2)])
    (optKU := none) (optKV := some (.get "ch2" "msg" (.halt "ch2")))
    (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
    (fun _ ↦ ⟨rfl, rfl⟩) (by decide) ?_
  dsimp only [List.append]
  refine mtr_commPut (List.Perm.swap _ _ _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (evalExpr_ofString ex5Prog [] "Hello Server!") ?_
  refine mtr_closeTopBot (restOutU := []) (restInV := [])
    (optKU := none) (optKV := none)
    (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
    (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) ?_
  exact .refl

/-- Appendix D Figure 2 dual `(+)` par network: left process splits an output `(+)` channel into
`ch1, ch2` while right process forks into two independent consumers. -/
@[expose]
def parDualRunBody : Proc :=
  .plug "two_ch" (.par putStrChanTy putStrChanTy) [] []
    (.split "two_ch" "ch1" "ch2"
      (.put "ch1" (Expr.ofString "left")
        (.close "ch1"
          (.put "ch2" (Expr.ofString "right")
            (.halt "ch2")))))
    [] []
    (.fork "two_ch"
      "c1" [] [] (.get "c1" "m1" (.halt "c1"))
      "c2" [] [] (.get "c2" "m2" (.halt "c2")))

/-- Appendix D Figure 2 `(+)` network is well-typed and recursion-free. -/
theorem parDual_hasType : HasType ex5Prog [] [] [] parDualRunBody := by
  refine .plug (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.splitPar (.refl _) (by decide) (by decide) (by decide) (by decide) (by decide)
      (.putOut (.refl _) (exprHasType_ofString ex5Prog [] "left")
        (.closeOut (.refl _)
          (.putOut (.refl _) (exprHasType_ofString ex5Prog [] "right")
            (.haltOut rfl rfl)))))
    (.forkPar (.refl _) (.refl _) (.refl _) rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide)
      (.getIn (.refl _) (.haltIn rfl rfl))
      (.getIn (.refl _) (.haltIn rfl rfl)))

/-- Appendix D Figure 2 `(+)` network executes `splitForkPar` and delivers `"left"` and `"right"`
to the two forked right-hand processes before halting. -/
theorem parDual_terminating_trace :
    ∃ net',
      (camplLTS ex5Prog).MTr (initNetwork parDualRunBody)
        [ .plugSpawn 0
        , .forkSplit 0 1 2
        , .comm 1 (Val.ofString "left")
        , .closeChan 1
        , .comm 2 (Val.ofString "right")
        , .closeChan 2 ] net' ∧
      net'.IsHalted := by
  refine ⟨{ procs := [], chans := [], nextPid := 3, nextCid := 3 }, ?_, ⟨rfl, rfl⟩⟩
  refine mtr_init_plugSpawn ?_
  refine mtr_splitForkPar (restOutU := []) (restInV := [])
    (inB₁ := []) (inB₂ := []) (outB₁ := []) (outB₂ := [])
    (.refl _) (.refl _) rfl rfl rfl rfl rfl rfl (.refl _) (.refl _) (.refl _) (.refl _)
    rfl rfl rfl rfl rfl rfl ?_
  simp only [redirectEdges_nil, List.map]
  refine mtr_commPut (.refl _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (evalExpr_ofString ex5Prog [] "left") ?_
  refine mtr_closeTopBot (restOutU := [("ch2", 2)]) (restInV := [])
    (optKU := some (.put "ch2" (Expr.ofString "right") (.halt "ch2"))) (optKV := none)
    (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
    (by decide) (fun _ ↦ ⟨rfl, rfl⟩) ?_
  dsimp only [List.append]
  refine mtr_commPut (.refl _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (evalExpr_ofString ex5Prog [] "right") ?_
  refine mtr_closeTopBot (restOutU := []) (restInV := [])
    (optKU := none) (optKV := none)
    (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
    (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) ?_
  exact .refl

/-!
## Example 6: Single-Message Forwarder (`ex:forward`, `main.tex:430–437`)
-/

/-- `forward :: | Put([Char] | TopBot) => Put([Char] | TopBot)` (`main.tex:431–436`). -/
@[expose]
def ex6ForwardDef : ProcDef :=
  { name := "forward"
    sig := { vars := [], ins := [("source", putStrChanTy)], outs := [("dest", putStrChanTy)] }
    body :=
      .get "source" "msg"
        (.put "dest" (.eVar "msg")
          (.close "source"
            (.halt "dest"))) }

/-- Complete program for Example 6 (`ex:forward`, `main.tex:430–437`). -/
@[expose]
def ex6Prog : Program :=
  { protos := standardProtoEnv
    procs := [ex6ForwardDef] }

/-- Closed harness plugging a sender, `forward`, and a receiver. -/
@[expose]
def ex6RunBody : Proc :=
  .plug "source" putStrChanTy [] []
    (.put "source" (Expr.ofString "Hello!") (.halt "source"))
    [] []
    (.plug "dest" putStrChanTy ["source"] []
      (.call "forward" [] ["source"] ["dest"])
      [] []
      (.get "dest" "out" (.halt "dest")))

/-- Example 6 program is well-typed. -/
theorem ex6_progWellTyped : ProgWellTyped ex6Prog := by
  intro d hd
  simp only [ex6Prog, List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro x hx hy
    simp only [ex6ForwardDef, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx hy
    subst hx
    exact absurd hy (by decide)
  · exact .getIn (.refl _) (.putOut (.refl _) (.eVar rfl) (.closeIn (.refl _) (.haltOut rfl rfl)))

/-- Example 6 harness is well-typed. -/
theorem ex6_run_hasType : HasType ex6Prog [] [] [] ex6RunBody := by
  refine .plug (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.putOut (.refl _) (exprHasType_ofString ex6Prog [] "Hello!") (.haltOut rfl rfl)) ?_
  refine .plug (Δin₁ := [("source", putStrChanTy)]) (Δin₂ := []) (Δout₁ := []) (Δout₂ := [])
    (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.call (fname := "forward") (d := ex6ForwardDef) rfl .nil rfl rfl (.refl _) (.refl _))
    (.getIn (.refl _) (.haltIn rfl rfl))

/-- Example 6 forwards `"Hello!"` from `source` to `dest` and halts cleanly. -/
theorem ex6_terminating_trace :
    ∃ net',
      (camplLTS ex6Prog).MTr (initNetwork ex6RunBody)
        [ .plugSpawn 0
        , .plugSpawn 1
        , .procCall 1 "forward"
        , .comm 0 (Val.ofString "Hello!")
        , .comm 1 (Val.ofString "Hello!")
        , .closeChan 0
        , .closeChan 1 ] net' ∧
      net'.IsHalted := by
  refine ⟨{ procs := [], chans := [], nextPid := 3, nextCid := 2 }, ?_, ⟨rfl, rfl⟩⟩
  refine mtr_init_plugSpawn ?_
  refine mtr_plugSpawn (inB₁ := [("source", 0)]) (inB₂ := []) (outB₁ := []) (outB₂ := [])
    (List.Perm.swap _ _ _) (.refl _) (.refl _) rfl rfl rfl rfl rfl rfl ?_
  simp only [List.map, redirectEdges_empty_moves]
  refine mtr_procCall (.refl _) rfl rfl rfl rfl rfl
    (rebind_singleton _ _ _) (rebind_singleton _ _ _) ?_
  dsimp only [ex6ForwardDef, List.map, List.zip]
  refine mtr_commPut
    (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _))
    (List.Perm.swap _ _ _) rfl rfl rfl rfl (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (evalExpr_ofString ex6Prog [] "Hello!") ?_
  refine mtr_commPut
    (List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _)))
    (List.Perm.swap _ _ _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (by simp only [evalExpr_eVar, assocLookup_cons_self]) ?_
  refine mtr_closeTopBot (restOutU := []) (restInV := [])
    (optKU := none) (optKV := some (.halt "dest"))
    (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _))
    (List.Perm.swap _ _ _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
    (fun _ ↦ ⟨rfl, rfl⟩) (by decide) ?_
  dsimp only [List.append]
  refine mtr_closeTopBot (restOutU := []) (restInV := [])
    (optKU := none) (optKV := none)
    (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
    (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) ?_
  exact .refl

/-!
## Non-Vacuity Witnesses for `neg`, `|=|` (`ident`), and `MLLDeriv` Soundness
-/

/-- Recursion-free process network exercising both channel identification (`|=|`, Table 1 L659)
and negation polarity reversal (`neg`, Table 1 L655) on `Neg(Put(Int | TopBot))`. -/
@[expose]
def negIdentRunBody : Proc :=
  .plug "a" (.neg (.put .int .topBot)) [] []
    (.neg "a" "a_in" (.get "a_in" "v" (.halt "a_in")))
    [] []
    (.plug "b" (.neg (.put .int .topBot)) ["a"] []
      (.ident "a" "b")
      [] []
      (.neg "b" "b_out" (.put "b_out" (.eInt 42) (.halt "b_out"))))

/-- The `neg`/`ident` network is well-typed and recursion-free. -/
theorem negIdent_hasType : HasType ex6Prog [] [] [] negIdentRunBody := by
  refine .plug (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.negOut (.refl _) (by decide) (by decide) (.getIn (.refl _) (.haltIn rfl rfl))) ?_
  refine .plug (Δin₁ := [("a", .neg (.put .int .topBot))]) (Δin₂ := [])
    (Δout₁ := []) (Δout₂ := [])
    (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.ident rfl rfl)
    (.negIn (.refl _) (by decide) (by decide) (.putOut (.refl _) (.eInt 42) (.haltOut rfl rfl)))

/-- The `neg`/`ident` network executes `identFuse`, flips polarity via `negFlip`, communicates
`42` in the reversed direction, and halts cleanly. -/
theorem negIdent_terminating_trace :
    ∃ net',
      (camplLTS ex6Prog).MTr (initNetwork negIdentRunBody)
        [ .plugSpawn 0
        , .plugSpawn 1
        , .identFuse 0 1
        , .negFlip 2
        , .comm 2 (.vInt 42)
        , .closeChan 2 ] net' ∧
      net'.IsHalted := by
  refine ⟨{ procs := [], chans := [], nextPid := 3, nextCid := 3 }, ?_, ⟨rfl, rfl⟩⟩
  refine mtr_init_plugSpawn ?_
  refine mtr_plugSpawn (inB₁ := [("a", 0)]) (inB₂ := []) (outB₁ := []) (outB₂ := [])
    (List.Perm.swap _ _ _) (.refl _) (.refl _) rfl rfl rfl rfl rfl rfl ?_
  simp only [List.map, redirectEdges_empty_moves]
  refine mtr_identFuse (t := .neg (.put .int .topBot))
    (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  simp only [rebindCid_cons, rebindCid_nil, beq_self_eq_true, ↓reduceIte]
  refine mtr_negFlip (restOutU := []) (restInV := [])
    (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl ?_
  refine mtr_commPut (List.Perm.swap _ _ _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl (evalExpr_eInt _ _ 42) ?_
  refine mtr_closeTopBot (restOutU := []) (restInV := [])
    (optKU := none) (optKV := none)
    (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
    (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) ?_
  exact .refl

/-- Non-trivial multiplicative CaMPL sequent derivation witnessing `plug`, `splitTensor`,
`close`, `negL`, `negR`, and `ident` simultaneously. -/
def mllDerivWitness : MLLDeriv [.tensor .topBot (.neg (.neg .topBot))] [.topBot] :=
  .plug
    (.splitTensor (.close (.negL (.negR (.ident .topBot trivial)))))
    (.ident .topBot trivial)

/-- Non-vacuity witness: `mllDerivWitness` compiles to a valid `Cslib.Logic.CLL.MLL.Proof` and
a valid morphism in the non-degenerate linear actegory `BoolAlgObj (Finset (Fin 2))`. -/
theorem mllDerivWitness_sound :
    Nonempty (Cslib.Logic.CLL.MLL.Proof
      (toCLLSequent [.tensor .topBot (.neg (.neg .topBot))] [.topBot])) ∧
    Nonempty
      (interpInCtx (B := Finset (Fin 2)) (fun _ ↦ ⟨{0}⟩) (fun _ ↦ ⟨{1}⟩)
          [.tensor .topBot (.neg (.neg .topBot))] ⟶
        interpOutCtx (B := Finset (Fin 2)) (fun _ ↦ ⟨{0}⟩) (fun _ ↦ ⟨{1}⟩) [.topBot]) :=
  ⟨⟨mllDerivWitness.toCslibMLL⟩,
   ⟨mllDerivWitness.toBoolAlgHom (B := Finset (Fin 2)) (fun _ ↦ ⟨{0}⟩) (fun _ ↦ ⟨{1}⟩)⟩⟩

end Papers.arxiv_2605_09491
