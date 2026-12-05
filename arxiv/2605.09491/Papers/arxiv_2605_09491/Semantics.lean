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

public import Papers.arxiv_2605_09491.Syntax
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.List.Perm.Basic

/-!
# CaMPL Linear Type System, Runtime Process Networks, and Operational Semantics (`Cslib.LTS`)

This module defines:
- Sequential expression and value typing (`ValHasType`, `ExprHasType`, `EnvWellTyped`) and
  evaluation (`evalExpr`).
- Linear polarized process typing (`HasType`), covering every construct in Table 1 of
  `arXiv:2605.09491` (`TopBot`/`close`/`halt`, `Neg`/`neg`/`|=|`, `Put`/`Get`/`put`/`get`,
  `(*)`/`(+)`/`fork`/`split`, `protocol`/`coprotocol`/`hput`/`hcase`, `plug`, `race`, `call`,
  and higher-order `Store`/`store`/`use`).
- Runtime process networks (`ProcNode`, `ChanEdge`, `Network`) and their underlying undirected
  communication graph `Network.commGraph : SimpleGraph ℕ` (`main.tex:192–194`).
- The rendezvous labeled transition system `camplLTS : Cslib.LTS Network StepLabel` and
  well-typed network invariant `WellTypedNet`.
- An unpolarized two-process transition relation (`UnpolarizedNet`, `UnpolarizedStep`) modeling
  the polarity-free deadlock scenario of Appendix B (`ex:ambiguityce`, `main.tex:673–706`).

All declarations live inside `namespace Papers.arxiv_2605_09491` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_09491

/-- Sequential variable typing context. -/
abbrev VarCtx := List (String × SeqType)

/-- Linear concurrent channel typing context. -/
abbrev ChanCtx := List (String × ChanType)

/-- Runtime sequential variable environment. -/
abbrev ValEnv := List (String × Val)

/-- Look up the first binding for `k` in an association list. -/
@[expose]
def assocLookup {α : Type} (l : List (String × α)) (k : String) : Option α :=
  (l.find? (fun p ↦ p.1 == k)).map Prod.snd

/-- Looking up any key in the empty association list returns `none`. -/
@[simp]
theorem assocLookup_nil {α : Type} (k : String) :
    assocLookup ([] : List (String × α)) k = none :=
  rfl

/-- Looking up a matching head key in an association list returns its value. -/
@[simp]
theorem assocLookup_cons_self {α : Type} (k : String) (v : α) (rest : List (String × α)) :
    assocLookup ((k, v) :: rest) k = some v := by
  simp [assocLookup]

/-- Looking up a key distinct from the head skips to the tail of the association list. -/
theorem assocLookup_cons_ne {α : Type} {k' k : String} (hne : k' ≠ k) (v : α)
    (rest : List (String × α)) :
    assocLookup ((k', v) :: rest) k = assocLookup rest k := by
  simp only [assocLookup, List.find?, beq_false_of_ne hne]

/-- Expanding `assocLookup` on a cons cell splits on head equality. -/
theorem assocLookup_cons {α : Type} (p : String × α) (rest : List (String × α)) (k : String) :
    assocLookup (p :: rest) k = if p.1 == k then some p.2 else assocLookup rest k := by
  cases h : (p.1 == k) <;> simp [assocLookup, h]

/-- If `assocLookup l k = some v`, then `(k, v) ∈ l`. -/
theorem mem_of_assocLookup_eq_some {α : Type} {l : List (String × α)} {k : String} {v : α}
    (h : assocLookup l k = some v) : (k, v) ∈ l := by
  simp only [assocLookup, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨k', v'⟩, hfind, hv⟩
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  have hk : k' = k := beq_iff_eq.1 hpred
  dsimp only at hv
  subst hk; subst hv
  exact hmem

/-- Looking up `k` in `(xs.zip vs)` returns `some vs[i]` whenever `xs` is nodup and `xs[i] = k`. -/
theorem assocLookup_zip_getElem {α : Type} {xs : List String} {vs : List α}
    (hnodup : xs.Nodup) (hlen : xs.length = vs.length) (i : ℕ) (hi : i < xs.length) :
    assocLookup (xs.zip vs) xs[i] = some (vs[i]'(hlen ▸ hi)) := by
  induction xs generalizing vs i with
  | nil => simp at hi
  | cons x tl ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vtl =>
      cases i with
      | zero => simp [assocLookup]
      | succ j =>
        have hnd := List.nodup_cons.1 hnodup
        have hlen' : tl.length = vtl.length := by simpa using hlen
        have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
        have hne : x ≠ tl[j] := fun heq ↦ hnd.1 (heq ▸ List.getElem_mem hj)
        rw [List.zip_cons_cons, List.getElem_cons_succ, assocLookup_cons_ne hne]
        exact ih hnd.2 hlen' j hj

/-- If `assocLookup l k = some v` then `k` is in `l.map Prod.fst`. -/
theorem mem_map_fst_of_assocLookup_eq_some {α : Type} {l : List (String × α)} {k : String} {v : α}
    (h : assocLookup l k = some v) : k ∈ l.map Prod.fst :=
  List.mem_map.2 ⟨(k, v), mem_of_assocLookup_eq_some h, rfl⟩

/-- Looking up a key in an association list with matching keys in a zipped list yields the
corresponding index. -/
theorem assocLookup_some_of_mem_fst {α : Type} {l : List (String × α)} {k : String}
    (h : k ∈ l.map Prod.fst) : (assocLookup l k).isSome := by
  induction l with
  | nil => simp at h
  | cons p tl ih =>
    rw [assocLookup_cons]
    cases heq : (p.1 == k)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with rfl | htl
      · simp at heq
      · exact ih htl
    · simp

/-- If two association lists agree on `assocLookup` at all keys via a head key check, or if a key
is looked up after `List.find?` on a `List (String × α)` with `k ∈ l.map Prod.fst`. -/
theorem assocLookup_cons_of_beq_true {α : Type} {p : String × α} {rest : List (String × α)}
    {k : String} (h : (p.1 == k) = true) :
    assocLookup (p :: rest) k = some p.2 := by
  rw [assocLookup_cons, h]; rfl

/-- Runtime process node in a CaMPL network (`arXiv:2605.09491` §1, line 193). -/
@[ext]
structure ProcNode : Type where
  /-- Unique process identifier (vertex in the communication graph). -/
  pid : ℕ
  /-- Local sequential variable environment. -/
  env : ValEnv
  /-- Local input-polarity channel names bound to global channel IDs. -/
  inBind : List (String × ℕ)
  /-- Local output-polarity channel names bound to global channel IDs. -/
  outBind : List (String × ℕ)
  /-- Active process body. -/
  body : Proc

/-- Runtime communication channel connecting an output-polarity node (`+`) to an input-polarity
node (`-`) (`arXiv:2605.09491` §4.1, line 328). -/
@[ext]
structure ChanEdge : Type where
  /-- Unique global channel identifier. -/
  cid : ℕ
  /-- Current channel session type. -/
  ty : ChanType
  /-- Process ID holding the output (`+`) polarity end. -/
  outPid : ℕ
  /-- Process ID holding the input (`-`) polarity end. -/
  inPid : ℕ

/-- Runtime CaMPL process network: active processes, typed channels, and fresh ID allocators. -/
@[ext]
structure Network : Type where
  /-- Active processes in the network. -/
  procs : List ProcNode
  /-- Active typed channels connecting processes. -/
  chans : List ChanEdge
  /-- Next fresh process ID. -/
  nextPid : ℕ
  /-- Next fresh channel ID. -/
  nextCid : ℕ

/-- Look up the `ChanType` of channel `cid` in an edge list (defaulting to `TopBot` if absent). -/
@[expose]
def lookupChanTy (chans : List ChanEdge) (cid : ℕ) : ChanType :=
  match chans.find? (fun e ↦ e.cid == cid) with
  | some e => e.ty
  | none => .topBot

/-- Looking up any channel ID in the empty channel list defaults to `TopBot`. -/
@[simp]
theorem lookupChanTy_nil (cid : ℕ) : lookupChanTy [] cid = .topBot :=
  rfl

/-- Looking up the head channel edge's own ID returns its type. -/
@[simp]
theorem lookupChanTy_cons_self (e : ChanEdge) (es : List ChanEdge) :
    lookupChanTy (e :: es) e.cid = e.ty := by
  simp [lookupChanTy]

/-- Looking up a channel ID distinct from the head edge skips to the tail. -/
theorem lookupChanTy_cons_ne {e : ChanEdge} {cid : ℕ} (es : List ChanEdge) (hne : e.cid ≠ cid) :
    lookupChanTy (e :: es) cid = lookupChanTy es cid := by
  simp only [lookupChanTy, List.find?, beq_false_of_ne hne]

/-- If `e ∈ chans` and channel IDs in `chans` are duplicate-free, then `lookupChanTy chans e.cid`
equals `e.ty`. -/
theorem lookupChanTy_eq_ty_of_mem_nodup {chans : List ChanEdge} {e : ChanEdge}
    (hnodup : (chans.map ChanEdge.cid).Nodup) (he : e ∈ chans) :
    lookupChanTy chans e.cid = e.ty := by
  induction chans with
  | nil => simp at he
  | cons hd tl ih =>
    have hnd := List.nodup_cons.1 hnodup
    rcases List.mem_cons.1 he with rfl | htl
    · exact lookupChanTy_cons_self ..
    · have hne : hd.cid ≠ e.cid := fun h ↦ hnd.1 (h ▸ List.mem_map.2 ⟨e, htl, rfl⟩)
      rw [lookupChanTy_cons_ne tl hne]
      exact ih hnd.2 htl

/-- If no edge in `chans` has ID `cid`, `lookupChanTy chans cid` returns `TopBot`. -/
theorem lookupChanTy_eq_topBot_of_not_mem {chans : List ChanEdge} {cid : ℕ}
    (h : ∀ e ∈ chans, e.cid ≠ cid) :
    lookupChanTy chans cid = .topBot := by
  induction chans with
  | nil => rfl
  | cons hd tl ih =>
    rw [lookupChanTy_cons_ne tl (h hd (List.mem_cons_self ..))]
    exact ih (fun e he ↦ h e (List.mem_cons_of_mem _ he))

/-- Resolve a process node's local `(name, cid)` bindings against global channel edges to obtain
its typed `ChanCtx`. -/
@[expose]
def resolveCtx (chans : List ChanEdge) (binds : List (String × ℕ)) : ChanCtx :=
  binds.map (fun p ↦ (p.1, lookupChanTy chans p.2))

/-- Resolving the empty binding list yields the empty channel context. -/
@[simp]
theorem resolveCtx_nil (chans : List ChanEdge) : resolveCtx chans [] = [] :=
  rfl

/-- Resolving a cons binding resolves the head pair and recurses on the tail. -/
@[simp]
theorem resolveCtx_cons (chans : List ChanEdge) (p : String × ℕ) (bs : List (String × ℕ)) :
    resolveCtx chans (p :: bs) = (p.1, lookupChanTy chans p.2) :: resolveCtx chans bs :=
  rfl

/-- Resolving appended binding lists distributes over `++`. -/
@[simp]
theorem resolveCtx_append (chans : List ChanEdge) (bs₁ bs₂ : List (String × ℕ)) :
    resolveCtx chans (bs₁ ++ bs₂) = resolveCtx chans bs₁ ++ resolveCtx chans bs₂ :=
  List.map_append ..

/-- The length of a resolved context equals the length of the binding list. -/
@[simp]
theorem resolveCtx_length (chans : List ChanEdge) (binds : List (String × ℕ)) :
    (resolveCtx chans binds).length = binds.length :=
  List.length_map ..

/-- Resolving channel bindings preserves the list of local channel names. -/
@[simp]
theorem resolveCtx_map_fst (chans : List ChanEdge) (binds : List (String × ℕ)) :
    (resolveCtx chans binds).map Prod.fst = binds.map Prod.fst := by
  simp [resolveCtx, Function.comp_def]

/-- Resolving preserves membership characterization. -/
theorem mem_resolveCtx {chans : List ChanEdge} {binds : List (String × ℕ)} {p : String × ChanType} :
    p ∈ resolveCtx chans binds ↔ ∃ b ∈ binds, (b.1, lookupChanTy chans b.2) = p :=
  List.mem_map

/-- Resolving an empty result forces the binding list to be empty. -/
theorem resolveCtx_eq_nil_iff {chans : List ChanEdge} {binds : List (String × ℕ)} :
    resolveCtx chans binds = [] ↔ binds = [] :=
  List.map_eq_nil_iff

/-- Permuting channel bindings permutes the resolved context. -/
theorem resolveCtx_perm_of_perm {chans : List ChanEdge} {b₁ b₂ : List (String × ℕ)}
    (hp : b₁.Perm b₂) : (resolveCtx chans b₁).Perm (resolveCtx chans b₂) :=
  hp.map _

/-- Replace `oldCid` with `newCid` in a local channel binding list. -/
@[expose]
def rebindCid (binds : List (String × ℕ)) (oldCid newCid : ℕ) : List (String × ℕ) :=
  binds.map (fun p ↦ if p.2 == oldCid then (p.1, newCid) else p)

/-- Rebinding an empty binding list yields `[]`. -/
@[simp]
theorem rebindCid_nil (oldCid newCid : ℕ) : rebindCid [] oldCid newCid = [] :=
  rfl

/-- Rebinding a cons cell updates its channel ID iff it matches `oldCid`. -/
@[simp]
theorem rebindCid_cons (p : String × ℕ) (bs : List (String × ℕ)) (oldCid newCid : ℕ) :
    rebindCid (p :: bs) oldCid newCid =
      (if p.2 == oldCid then (p.1, newCid) else p) :: rebindCid bs oldCid newCid :=
  rfl

/-- Rebinding a channel ID preserves local channel names. -/
@[simp]
theorem rebindCid_map_fst (binds : List (String × ℕ)) (oldCid newCid : ℕ) :
    (rebindCid binds oldCid newCid).map Prod.fst = binds.map Prod.fst := by
  simp only [rebindCid, List.map_map]
  refine List.map_congr_left fun p _ ↦ ?_
  dsimp only [Function.comp_def]
  split <;> rfl

/-- Membership characterization for `rebindCid`. -/
theorem mem_rebindCid {binds : List (String × ℕ)} {oldCid newCid : ℕ} {q : String × ℕ} :
    q ∈ rebindCid binds oldCid newCid ↔
      ∃ p ∈ binds, (if p.2 == oldCid then (p.1, newCid) else p) = q :=
  List.mem_map

/-- Redirect endpoints of edges belonging to a split-off process from `oldPid` to `newPid`,
depending on whether each edge's `cid` is in `movedInCids` or `movedOutCids`. -/
@[expose]
def redirectEdges (chans : List ChanEdge) (oldPid newPid : ℕ)
    (movedInCids movedOutCids : List ℕ) : List ChanEdge :=
  chans.map fun e ↦
    { e with
      inPid := if e.inPid == oldPid && movedInCids.contains e.cid then newPid else e.inPid
      outPid := if e.outPid == oldPid && movedOutCids.contains e.cid then newPid else e.outPid }

/-- Redirecting an empty edge list yields `[]`. -/
@[simp]
theorem redirectEdges_nil (oldPid newPid : ℕ) (movedInCids movedOutCids : List ℕ) :
    redirectEdges [] oldPid newPid movedInCids movedOutCids = [] :=
  rfl

/-- Redirecting a cons edge list redirects the head edge and recurses on the tail. -/
theorem redirectEdges_cons (e : ChanEdge) (es : List ChanEdge) (oldPid newPid : ℕ)
    (movedInCids movedOutCids : List ℕ) :
    redirectEdges (e :: es) oldPid newPid movedInCids movedOutCids =
      { e with
        inPid := if e.inPid == oldPid && movedInCids.contains e.cid then newPid else e.inPid
        outPid :=
          if e.outPid == oldPid && movedOutCids.contains e.cid then newPid else e.outPid } ::
      redirectEdges es oldPid newPid movedInCids movedOutCids :=
  rfl

/-- Redirecting edges with empty moved-ID lists leaves all edges unchanged. -/
@[simp]
theorem redirectEdges_empty_moves (chans : List ChanEdge) (oldPid newPid : ℕ) :
    redirectEdges chans oldPid newPid [] [] = chans := by
  induction chans with
  | nil => rfl
  | cons e es ih =>
    simp only [redirectEdges_cons, List.contains_nil, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, ih]

/-- Redirecting edges preserves channel IDs. -/
@[simp]
theorem redirectEdges_map_cid (chans : List ChanEdge) (oldPid newPid : ℕ)
    (inCids outCids : List ℕ) :
    (redirectEdges chans oldPid newPid inCids outCids).map ChanEdge.cid =
      chans.map ChanEdge.cid := by
  simp [redirectEdges]

/-- Redirecting edge endpoints preserves `lookupChanTy` for every channel ID. -/
@[simp]
theorem lookupChanTy_redirectEdges (chans : List ChanEdge) (oldPid newPid : ℕ)
    (inCids outCids : List ℕ) (cid : ℕ) :
    lookupChanTy (redirectEdges chans oldPid newPid inCids outCids) cid =
      lookupChanTy chans cid := by
  induction chans with
  | nil => rfl
  | cons e es ih =>
    rw [redirectEdges_cons]
    by_cases h : e.cid = cid
    · subst h
      rw [lookupChanTy_cons_self, lookupChanTy_cons_self]
    · rw [lookupChanTy_cons_ne _ (by exact h), lookupChanTy_cons_ne _ h, ih]

/-- Underlying undirected communication graph of a runtime CaMPL network (`arXiv:2605.09491` §1,
lines 192–194): processes are vertices and channels are edges. -/
def Network.commGraph (net : Network) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ ∃ e ∈ net.chans,
    (e.outPid = u ∧ e.inPid = v) ∨ (e.outPid = v ∧ e.inPid = u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨e, he, hd⟩ := h.2; ⟨e, he, hd.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Characterization of adjacency in `net.commGraph`. -/
theorem Network.commGraph_adj_iff {net : Network} {u v : ℕ} :
    net.commGraph.Adj u v ↔
      u ≠ v ∧ ∃ e ∈ net.chans, (e.outPid = u ∧ e.inPid = v) ∨ (e.outPid = v ∧ e.inPid = u) :=
  Iff.rfl

/-- Evaluate a sequential CaMPL expression in a runtime environment (`store` resolves named or
inline processes). -/
@[expose]
def evalExpr (prog : Program) (env : ValEnv) : Expr → Option Val
  | .eVar x => assocLookup env x
  | .eInt n => some (.vInt n)
  | .eChar c => some (.vChar c)
  | .eList es => (es.mapM (evalExpr prog env)).map .vList
  | .eUnit => some .vUnit
  | .eStore sig body => some (.vProc sig body)
  | .eStoreNamed name => (prog.lookupProc name).map (fun d ↦ .vProc d.sig d.body)

/-- Evaluating a variable expression performs an environment lookup. -/
@[simp]
theorem evalExpr_eVar (prog : Program) (env : ValEnv) (x : String) :
    evalExpr prog env (.eVar x) = assocLookup env x := by
  simp [evalExpr]

/-- Evaluating an integer literal returns `some (.vInt n)`. -/
@[simp]
theorem evalExpr_eInt (prog : Program) (env : ValEnv) (n : Int) :
    evalExpr prog env (.eInt n) = some (.vInt n) := by
  simp [evalExpr]

/-- Evaluating a character literal returns `some (.vChar c)`. -/
@[simp]
theorem evalExpr_eChar (prog : Program) (env : ValEnv) (c : Char) :
    evalExpr prog env (.eChar c) = some (.vChar c) := by
  simp [evalExpr]

/-- Evaluating a list expression evaluates its elements left-to-right. -/
@[simp]
theorem evalExpr_eList (prog : Program) (env : ValEnv) (es : List Expr) :
    evalExpr prog env (.eList es) = (es.mapM (evalExpr prog env)).map .vList := by
  simp [evalExpr]

/-- Evaluating the unit literal returns `some .vUnit`. -/
@[simp]
theorem evalExpr_eUnit (prog : Program) (env : ValEnv) :
    evalExpr prog env .eUnit = some .vUnit := by
  simp [evalExpr]

/-- Evaluating an inline `store` expression returns `some (.vProc sig body)`. -/
@[simp]
theorem evalExpr_eStore (prog : Program) (env : ValEnv) (sig : ProcSig) (body : Proc) :
    evalExpr prog env (.eStore sig body) = some (.vProc sig body) := by
  simp [evalExpr]

/-- Evaluating a named `store(procName)` expression looks up `procName` in `prog`. -/
@[simp]
theorem evalExpr_eStoreNamed (prog : Program) (env : ValEnv) (name : String) :
    evalExpr prog env (.eStoreNamed name) =
      (prog.lookupProc name).map (fun d ↦ .vProc d.sig d.body) := by
  simp [evalExpr]

/-- Evaluate a list of sequential expressions left-to-right. -/
@[expose]
def evalExprs (prog : Program) (env : ValEnv) (es : List Expr) : Option (List Val) :=
  es.mapM (evalExpr prog env)

/-- Evaluating the empty expression list returns `some []`. -/
@[simp]
theorem evalExprs_nil (prog : Program) (env : ValEnv) :
    evalExprs prog env [] = some [] :=
  rfl

/-- Evaluating a non-empty expression list evaluates the head then the tail. -/
@[simp]
theorem evalExprs_cons (prog : Program) (env : ValEnv) (e : Expr) (es : List Expr) :
    evalExprs prog env (e :: es) =
      (do let v ← evalExpr prog env e; let vs ← evalExprs prog env es; pure (v :: vs)) := by
  simp [evalExprs]

/-!
## Linear Polarized Type System (`HasType`)
-/

mutual
  /-- Typing judgment for runtime sequential values. -/
  inductive ValHasType (prog : Program) : Val → SeqType → Prop
    | vInt (n : Int) : ValHasType prog (.vInt n) .int
    | vChar (c : Char) : ValHasType prog (.vChar c) .char
    | vList {xs a} : ValListHasType prog xs a → ValHasType prog (.vList xs) (.list a)
    | vUnit : ValHasType prog .vUnit .unit
    | vProc {sig body} :
        (sig.vars.map Prod.fst).Nodup →
        (sig.ins.map Prod.fst).Nodup →
        (sig.outs.map Prod.fst).Nodup →
        List.Disjoint (sig.ins.map Prod.fst) (sig.outs.map Prod.fst) →
        HasType prog sig.vars sig.ins sig.outs body →
        ValHasType prog (.vProc sig body)
          (.store (sig.vars.map Prod.snd) (sig.ins.map Prod.snd) (sig.outs.map Prod.snd))

  /-- Elementwise value typing for CaMPL lists. -/
  inductive ValListHasType (prog : Program) : List Val → SeqType → Prop
    | nil (a : SeqType) : ValListHasType prog [] a
    | cons {v vs a} :
        ValHasType prog v a → ValListHasType prog vs a → ValListHasType prog (v :: vs) a

  /-- Typing judgment for sequential CaMPL expressions. -/
  inductive ExprHasType (prog : Program) : VarCtx → Expr → SeqType → Prop
    | eVar {Γ x a} : assocLookup Γ x = some a → ExprHasType prog Γ (.eVar x) a
    | eInt {Γ} (n : Int) : ExprHasType prog Γ (.eInt n) .int
    | eChar {Γ} (c : Char) : ExprHasType prog Γ (.eChar c) .char
    | eList {Γ es a} :
        ExprListSameType prog Γ es a → ExprHasType prog Γ (.eList es) (.list a)
    | eUnit {Γ} : ExprHasType prog Γ .eUnit .unit
    | eStore {Γ sig body} :
        (sig.vars.map Prod.fst).Nodup →
        (sig.ins.map Prod.fst).Nodup →
        (sig.outs.map Prod.fst).Nodup →
        List.Disjoint (sig.ins.map Prod.fst) (sig.outs.map Prod.fst) →
        HasType prog sig.vars sig.ins sig.outs body →
        ExprHasType prog Γ (.eStore sig body)
          (.store (sig.vars.map Prod.snd) (sig.ins.map Prod.snd) (sig.outs.map Prod.snd))
    | eStoreNamed {Γ name d} :
        prog.lookupProc name = some d →
        ExprHasType prog Γ (.eStoreNamed name)
          (.store (d.sig.vars.map Prod.snd) (d.sig.ins.map Prod.snd) (d.sig.outs.map Prod.snd))

  /-- Elementwise expression typing for CaMPL list literals. -/
  inductive ExprListSameType (prog : Program) : VarCtx → List Expr → SeqType → Prop
    | nil {Γ} (a : SeqType) : ExprListSameType prog Γ [] a
    | cons {Γ e es a} :
        ExprHasType prog Γ e a → ExprListSameType prog Γ es a →
        ExprListSameType prog Γ (e :: es) a

  /-- Argument-list typing matching a list of formal parameter types. -/
  inductive ExprsHaveTypes (prog : Program) : VarCtx → List Expr → List SeqType → Prop
    | nil {Γ} : ExprsHaveTypes prog Γ [] []
    | cons {Γ e es a as} :
        ExprHasType prog Γ e a → ExprsHaveTypes prog Γ es as →
        ExprsHaveTypes prog Γ (e :: es) (a :: as)

  /-- Linear polarized typing judgment `Γ | Δin => Δout ⊢ P` for CaMPL processes, matching
  Table 1 (`arXiv:2605.09491` Appendix A, `main.tex:635–670`) and §§2–6. -/
  inductive HasType (prog : Program) : VarCtx → ChanCtx → ChanCtx → Proc → Prop
    | haltIn {Γ Δin Δout ch} :
        Δin = [(ch, .topBot)] →
        Δout = [] →
        HasType prog Γ Δin Δout (.halt ch)
    | haltOut {Γ Δin Δout ch} :
        Δin = [] →
        Δout = [(ch, .topBot)] →
        HasType prog Γ Δin Δout (.halt ch)
    | closeIn {Γ Δin Δout rest ch k} :
        Δin.Perm ((ch, .topBot) :: rest) →
        HasType prog Γ rest Δout k →
        HasType prog Γ Δin Δout (.close ch k)
    | closeOut {Γ Δin Δout rest ch k} :
        Δout.Perm ((ch, .topBot) :: rest) →
        HasType prog Γ Δin rest k →
        HasType prog Γ Δin Δout (.close ch k)
    | negIn {Γ Δin Δout rest ch newName t k} :
        Δin.Perm ((ch, .neg t) :: rest) →
        newName ∉ rest.map Prod.fst →
        newName ∉ Δout.map Prod.fst →
        HasType prog Γ rest ((newName, t) :: Δout) k →
        HasType prog Γ Δin Δout (.neg ch newName k)
    | negOut {Γ Δin Δout rest ch newName t k} :
        Δout.Perm ((ch, .neg t) :: rest) →
        newName ∉ Δin.map Prod.fst →
        newName ∉ rest.map Prod.fst →
        HasType prog Γ ((newName, t) :: Δin) rest k →
        HasType prog Γ Δin Δout (.neg ch newName k)
    | ident {Γ Δin Δout chIn chOut t} :
        Δin = [(chIn, t)] →
        Δout = [(chOut, t)] →
        HasType prog Γ Δin Δout (.ident chIn chOut)
    | putOut {Γ Δin Δout rest ch a c e k} :
        Δout.Perm ((ch, .put a c) :: rest) →
        ExprHasType prog Γ e a →
        HasType prog Γ Δin ((ch, c) :: rest) k →
        HasType prog Γ Δin Δout (.put ch e k)
    | putIn {Γ Δin Δout rest ch a c e k} :
        Δin.Perm ((ch, .get a c) :: rest) →
        ExprHasType prog Γ e a →
        HasType prog Γ ((ch, c) :: rest) Δout k →
        HasType prog Γ Δin Δout (.put ch e k)
    | getIn {Γ Δin Δout rest ch a c x k} :
        Δin.Perm ((ch, .put a c) :: rest) →
        HasType prog ((x, a) :: Γ) ((ch, c) :: rest) Δout k →
        HasType prog Γ Δin Δout (.get ch x k)
    | getOut {Γ Δin Δout rest ch a c x k} :
        Δout.Perm ((ch, .get a c) :: rest) →
        HasType prog ((x, a) :: Γ) Δin ((ch, c) :: rest) k →
        HasType prog Γ Δin Δout (.get ch x k)
    | forkTensor {Γ Δin Δout restOut Δin₁ Δin₂ Δout₁ Δout₂ ch t₁ t₂ c₁ c₂ in₁ out₁ in₂ out₂ p₁ p₂} :
        Δout.Perm ((ch, .tensor t₁ t₂) :: restOut) →
        Δin.Perm (Δin₁ ++ Δin₂) →
        restOut.Perm (Δout₁ ++ Δout₂) →
        in₁ = Δin₁.map Prod.fst →
        in₂ = Δin₂.map Prod.fst →
        out₁ = Δout₁.map Prod.fst →
        out₂ = Δout₂.map Prod.fst →
        c₁ ∉ in₁ →
        c₁ ∉ out₁ →
        c₂ ∉ in₂ →
        c₂ ∉ out₂ →
        HasType prog Γ Δin₁ ((c₁, t₁) :: Δout₁) p₁ →
        HasType prog Γ Δin₂ ((c₂, t₂) :: Δout₂) p₂ →
        HasType prog Γ Δin Δout (.fork ch c₁ in₁ out₁ p₁ c₂ in₂ out₂ p₂)
    | splitTensor {Γ Δin Δout restIn ch t₁ t₂ c₁ c₂ k} :
        Δin.Perm ((ch, .tensor t₁ t₂) :: restIn) →
        c₁ ≠ c₂ →
        c₁ ∉ restIn.map Prod.fst →
        c₂ ∉ restIn.map Prod.fst →
        c₁ ∉ Δout.map Prod.fst →
        c₂ ∉ Δout.map Prod.fst →
        HasType prog Γ ((c₁, t₁) :: (c₂, t₂) :: restIn) Δout k →
        HasType prog Γ Δin Δout (.split ch c₁ c₂ k)
    | splitPar {Γ Δin Δout restOut ch t₁ t₂ c₁ c₂ k} :
        Δout.Perm ((ch, .par t₁ t₂) :: restOut) →
        c₁ ≠ c₂ →
        c₁ ∉ restOut.map Prod.fst →
        c₂ ∉ restOut.map Prod.fst →
        c₁ ∉ Δin.map Prod.fst →
        c₂ ∉ Δin.map Prod.fst →
        HasType prog Γ Δin ((c₁, t₁) :: (c₂, t₂) :: restOut) k →
        HasType prog Γ Δin Δout (.split ch c₁ c₂ k)
    | forkPar {Γ Δin Δout restIn Δin₁ Δin₂ Δout₁ Δout₂ ch t₁ t₂ c₁ c₂ in₁ out₁ in₂ out₂ p₁ p₂} :
        Δin.Perm ((ch, .par t₁ t₂) :: restIn) →
        restIn.Perm (Δin₁ ++ Δin₂) →
        Δout.Perm (Δout₁ ++ Δout₂) →
        in₁ = Δin₁.map Prod.fst →
        in₂ = Δin₂.map Prod.fst →
        out₁ = Δout₁.map Prod.fst →
        out₂ = Δout₂.map Prod.fst →
        c₁ ∉ in₁ →
        c₁ ∉ out₁ →
        c₂ ∉ in₂ →
        c₂ ∉ out₂ →
        HasType prog Γ ((c₁, t₁) :: Δin₁) Δout₁ p₁ →
        HasType prog Γ ((c₂, t₂) :: Δin₂) Δout₂ p₂ →
        HasType prog Γ Δin Δout (.fork ch c₁ in₁ out₁ p₁ c₂ in₂ out₂ p₂)
    | hputProto {Γ Δin Δout rest ch name a h nextTy k} :
        Δout.Perm ((ch, .protocol name a) :: rest) →
        prog.protos.lookupHandle .protocol name a h = some nextTy →
        HasType prog Γ Δin ((ch, nextTy) :: rest) k →
        HasType prog Γ Δin Δout (.hput ch h k)
    | hcaseProto {Γ Δin Δout rest ch name a pbs branches} :
        Δin.Perm ((ch, .protocol name a) :: rest) →
        prog.protos.lookupBranches .protocol name a = some pbs →
        (∀ h nextTy, (h, nextTy) ∈ pbs → (assocLookup branches h).isSome) →
        (∀ h nextTy body, (h, nextTy) ∈ pbs → assocLookup branches h = some body →
          HasType prog Γ ((ch, nextTy) :: rest) Δout body) →
        HasType prog Γ Δin Δout (.hcase ch branches)
    | hputCoproto {Γ Δin Δout rest ch name a h nextTy k} :
        Δin.Perm ((ch, .coprotocol name a) :: rest) →
        prog.protos.lookupHandle .coprotocol name a h = some nextTy →
        HasType prog Γ ((ch, nextTy) :: rest) Δout k →
        HasType prog Γ Δin Δout (.hput ch h k)
    | hcaseCoproto {Γ Δin Δout rest ch name a pbs branches} :
        Δout.Perm ((ch, .coprotocol name a) :: rest) →
        prog.protos.lookupBranches .coprotocol name a = some pbs →
        (∀ h nextTy, (h, nextTy) ∈ pbs → (assocLookup branches h).isSome) →
        (∀ h nextTy body, (h, nextTy) ∈ pbs → assocLookup branches h = some body →
          HasType prog Γ Δin ((ch, nextTy) :: rest) body) →
        HasType prog Γ Δin Δout (.hcase ch branches)
    | plug {Γ Δin Δout Δin₁ Δin₂ Δout₁ Δout₂ ch ty in₁ out₁ in₂ out₂ p₁ p₂} :
        Δin.Perm (Δin₁ ++ Δin₂) →
        Δout.Perm (Δout₁ ++ Δout₂) →
        in₁ = Δin₁.map Prod.fst →
        in₂ = Δin₂.map Prod.fst →
        out₁ = Δout₁.map Prod.fst →
        out₂ = Δout₂.map Prod.fst →
        ch ∉ in₁ →
        ch ∉ out₁ →
        ch ∉ in₂ →
        ch ∉ out₂ →
        HasType prog Γ Δin₁ ((ch, ty) :: Δout₁) p₁ →
        HasType prog Γ ((ch, ty) :: Δin₂) Δout₂ p₂ →
        HasType prog Γ Δin Δout (.plug ch ty in₁ out₁ p₁ in₂ out₂ p₂)
    | race {Γ Δin Δout branches} :
        branches ≠ [] →
        (∀ ch body, (ch, body) ∈ branches →
          (∃ a c, (ch, .put a c) ∈ Δin) ∨ (∃ a c, (ch, .get a c) ∈ Δout)) →
        (∀ ch body, (ch, body) ∈ branches → HasType prog Γ Δin Δout body) →
        HasType prog Γ Δin Δout (.race branches)
    | call {Γ Δin Δout fname d args ins outs} :
        prog.lookupProc fname = some d →
        ExprsHaveTypes prog Γ args (d.sig.vars.map Prod.snd) →
        ins.length = d.sig.ins.length →
        outs.length = d.sig.outs.length →
        (ins.zip (d.sig.ins.map Prod.snd)).Perm Δin →
        (outs.zip (d.sig.outs.map Prod.snd)).Perm Δout →
        HasType prog Γ Δin Δout (.call fname args ins outs)
    | use {Γ Δin Δout procExpr args ins outs varTys inTys outTys} :
        ExprHasType prog Γ procExpr (.store varTys inTys outTys) →
        ExprsHaveTypes prog Γ args varTys →
        ins.length = inTys.length →
        outs.length = outTys.length →
        (ins.zip inTys).Perm Δin →
        (outs.zip outTys).Perm Δout →
        HasType prog Γ Δin Δout (.use procExpr args ins outs)
end

/-- Runtime environment `env` matches sequential typing context `Γ`. -/
@[expose]
def EnvWellTyped (prog : Program) (env : ValEnv) (Γ : VarCtx) : Prop :=
  ∀ x a, assocLookup Γ x = some a → ∃ v, assocLookup env x = some v ∧ ValHasType prog v a

/-- A CaMPL program is well-typed when every named process definition in `prog.procs` has
distinct parameter names, disjoint input/output channel names, and a well-typed body. -/
@[expose]
def ProgWellTyped (prog : Program) : Prop :=
  ∀ d ∈ prog.procs,
    (d.sig.vars.map Prod.fst).Nodup ∧
    (d.sig.ins.map Prod.fst).Nodup ∧
    (d.sig.outs.map Prod.fst).Nodup ∧
    List.Disjoint (d.sig.ins.map Prod.fst) (d.sig.outs.map Prod.fst) ∧
    HasType prog d.sig.vars d.sig.ins d.sig.outs d.body

/-!
## Operational Semantics as a `Cslib.LTS`
-/

/-- Transition labels for the CaMPL labeled transition system (`Cslib.LTS`). -/
inductive StepLabel : Type
  | comm (cid : ℕ) (val : Val)
  | handle (cid : ℕ) (h : String)
  | forkSplit (cid cid₁ cid₂ : ℕ)
  | closeChan (cid : ℕ)
  | negFlip (cid : ℕ)
  | identFuse (cid₁ cid₂ : ℕ)
  | plugSpawn (cid : ℕ)
  | raceSelect (pid : ℕ) (ch : String)
  | procCall (pid : ℕ) (name : String)
  | useStored (pid : ℕ)

/-- Extract the continuation (or termination `none`) of a `halt` or `close` command on `ch`. -/
@[expose]
def closeAction (p : Proc) (ch : String) : Option (Option Proc) :=
  match p with
  | .halt ch' => if ch' == ch then some none else none
  | .close ch' k => if ch' == ch then some (some k) else none
  | _ => none

/-- `closeAction` on `halt ch` for channel `ch` signals process termination (`some none`). -/
@[simp]
theorem closeAction_halt_self (ch : String) : closeAction (.halt ch) ch = some none := by
  simp [closeAction]

/-- `closeAction` on `close ch k` for channel `ch` returns continuation `some (some k)`. -/
@[simp]
theorem closeAction_close_self (ch : String) (k : Proc) :
    closeAction (.close ch k) ch = some (some k) := by
  simp [closeAction]

/-- Characterization of `closeAction p ch = some opt`: either `p = .halt ch` with `opt = none`,
or `p = .close ch k` with `opt = some k`. -/
theorem closeAction_eq_some_iff {p : Proc} {ch : String} {opt : Option Proc} :
    closeAction p ch = some opt ↔
      (p = .halt ch ∧ opt = none) ∨ ∃ k, p = .close ch k ∧ opt = some k := by
  cases p with
  | halt ch' =>
    by_cases h : ch' = ch
    · subst h; simp [closeAction, eq_comm]
    · simp [closeAction, beq_false_of_ne h, h]
  | close ch' k =>
    by_cases h : ch' = ch
    · subst h; simp [closeAction, eq_comm]
    · simp [closeAction, beq_false_of_ne h, h]
  | _ => simp [closeAction]

/-- Rebind formal channel names `paramNames` to the global channel IDs looked up from `actualNames`
in `oldBinds`, verifying a 1-to-1 permutation of `oldBinds`. -/
@[expose]
def RebindChannels (oldBinds : List (String × ℕ)) (actualNames paramNames : List String)
    (newBinds : List (String × ℕ)) : Prop :=
  actualNames.length = paramNames.length ∧
  ∃ cids : List ℕ,
    cids.length = actualNames.length ∧
    (actualNames.zip cids).Perm oldBinds ∧
    newBinds = paramNames.zip cids

/-- Small-step rendezvous operational semantics for CaMPL process networks (`Step prog n μ n'`). -/
inductive Step (prog : Program) : Network → StepLabel → Network → Prop
  /-- Message passing along `Put(A | C)`: output `put` synchronizes with input `get`. -/
  | commPut {net u vNode restProcs e restChans chU chV expr kU x kV a c val} :
      net.procs.Perm (u :: vNode :: restProcs) →
      net.chans.Perm (e :: restChans) →
      e.ty = .put a c →
      e.outPid = u.pid →
      e.inPid = vNode.pid →
      (chU, e.cid) ∈ u.outBind →
      (chV, e.cid) ∈ vNode.inBind →
      u.body = .put chU expr kU →
      vNode.body = .get chV x kV →
      evalExpr prog u.env expr = some val →
      Step prog net (.comm e.cid val)
        { procs := { u with body := kU } ::
            { vNode with env := (x, val) :: vNode.env, body := kV } :: restProcs
          chans := { e with ty := c } :: restChans
          nextPid := net.nextPid
          nextCid := net.nextCid }
  /-- Message passing along `Get(A | C)`: input `put` synchronizes with output `get`. -/
  | commGet {net u vNode restProcs e restChans chU chV expr kV x kU a c val} :
      net.procs.Perm (u :: vNode :: restProcs) →
      net.chans.Perm (e :: restChans) →
      e.ty = .get a c →
      e.outPid = u.pid →
      e.inPid = vNode.pid →
      (chU, e.cid) ∈ u.outBind →
      (chV, e.cid) ∈ vNode.inBind →
      vNode.body = .put chV expr kV →
      u.body = .get chU x kU →
      evalExpr prog vNode.env expr = some val →
      Step prog net (.comm e.cid val)
        { procs := { u with env := (x, val) :: u.env, body := kU } ::
            { vNode with body := kV } :: restProcs
          chans := { e with ty := c } :: restChans
          nextPid := net.nextPid
          nextCid := net.nextCid }
  /-- Protocol handle passing (`+ → -`): output `hput` synchronizes with input `hcase`. -/
  | handleProto {net u vNode restProcs e restChans chU chV h kU kV branches name a nextTy} :
      net.procs.Perm (u :: vNode :: restProcs) →
      net.chans.Perm (e :: restChans) →
      e.ty = .protocol name a →
      e.outPid = u.pid →
      e.inPid = vNode.pid →
      (chU, e.cid) ∈ u.outBind →
      (chV, e.cid) ∈ vNode.inBind →
      u.body = .hput chU h kU →
      vNode.body = .hcase chV branches →
      prog.protos.lookupHandle .protocol name a h = some nextTy →
      assocLookup branches h = some kV →
      Step prog net (.handle e.cid h)
        { procs := { u with body := kU } :: { vNode with body := kV } :: restProcs
          chans := { e with ty := nextTy } :: restChans
          nextPid := net.nextPid
          nextCid := net.nextCid }
  /-- Coprotocol handle passing (`- → +`): input `hput` synchronizes with output `hcase`. -/
  | handleCoproto {net u vNode restProcs e restChans chU chV h kU kV branches name a nextTy} :
      net.procs.Perm (u :: vNode :: restProcs) →
      net.chans.Perm (e :: restChans) →
      e.ty = .coprotocol name a →
      e.outPid = u.pid →
      e.inPid = vNode.pid →
      (chU, e.cid) ∈ u.outBind →
      (chV, e.cid) ∈ vNode.inBind →
      vNode.body = .hput chV h kV →
      u.body = .hcase chU branches →
      prog.protos.lookupHandle .coprotocol name a h = some nextTy →
      assocLookup branches h = some kU →
      Step prog net (.handle e.cid h)
        { procs := { u with body := kU } :: { vNode with body := kV } :: restProcs
          chans := { e with ty := nextTy } :: restChans
          nextPid := net.nextPid
          nextCid := net.nextCid }
  /-- Closing a `TopBot` channel (`close`/`halt` on either end). -/
  | closeTopBot {net u vNode restProcs e restChans chU chV restOutU restInV optKU optKV} :
      net.procs.Perm (u :: vNode :: restProcs) →
      net.chans.Perm (e :: restChans) →
      e.ty = .topBot →
      e.outPid = u.pid →
      e.inPid = vNode.pid →
      u.outBind.Perm ((chU, e.cid) :: restOutU) →
      vNode.inBind.Perm ((chV, e.cid) :: restInV) →
      closeAction u.body chU = some optKU →
      closeAction vNode.body chV = some optKV →
      (optKU = none → u.inBind = [] ∧ restOutU = []) →
      (optKV = none → restInV = [] ∧ vNode.outBind = []) →
      Step prog net (.closeChan e.cid)
        { procs :=
            (match optKU with
              | some kU => [{ u with outBind := restOutU, body := kU }]
              | none => []) ++
            (match optKV with
              | some kV => [{ vNode with inBind := restInV, body := kV }]
              | none => []) ++ restProcs
          chans := restChans
          nextPid := net.nextPid
          nextCid := net.nextCid }
  /-- Tensor `(*)` unbundling (Figure 1, Appendix D): output `fork` splits left process into two
  processes while input `split` unbundles into two channels. -/
  | forkSplitTensor {net u vNode restProcs e restChans chU chV restOutU restInV
      inB₁ inB₂ outB₁ outB₂ c₁ c₂ d₁ d₂ in₁ out₁ in₂ out₂ p₁ p₂ q t₁ t₂} :
      net.procs.Perm (u :: vNode :: restProcs) →
      net.chans.Perm (e :: restChans) →
      e.ty = .tensor t₁ t₂ →
      e.outPid = u.pid →
      e.inPid = vNode.pid →
      u.outBind.Perm ((chU, e.cid) :: restOutU) →
      u.inBind.Perm (inB₁ ++ inB₂) →
      restOutU.Perm (outB₁ ++ outB₂) →
      inB₁.map Prod.fst = in₁ →
      inB₂.map Prod.fst = in₂ →
      outB₁.map Prod.fst = out₁ →
      outB₂.map Prod.fst = out₂ →
      vNode.inBind.Perm ((chV, e.cid) :: restInV) →
      u.body = .fork chU c₁ in₁ out₁ p₁ c₂ in₂ out₂ p₂ →
      vNode.body = .split chV d₁ d₂ q →
      Step prog net (.forkSplit e.cid net.nextCid (net.nextCid + 1))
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
          nextCid := net.nextCid + 2 }
  /-- Par `(+)` unbundling (Figure 2, Appendix D): input `fork` splits right process into two
  processes while output `split` unbundles into two channels. -/
  | splitForkPar {net u vNode restProcs e restChans chU chV restOutU restInV
      inB₁ inB₂ outB₁ outB₂ c₁ c₂ d₁ d₂ in₁ out₁ in₂ out₂ p q₁ q₂ t₁ t₂} :
      net.procs.Perm (u :: vNode :: restProcs) →
      net.chans.Perm (e :: restChans) →
      e.ty = .par t₁ t₂ →
      e.outPid = u.pid →
      e.inPid = vNode.pid →
      u.outBind.Perm ((chU, e.cid) :: restOutU) →
      vNode.inBind.Perm ((chV, e.cid) :: restInV) →
      restInV.Perm (inB₁ ++ inB₂) →
      vNode.outBind.Perm (outB₁ ++ outB₂) →
      inB₁.map Prod.fst = in₁ →
      inB₂.map Prod.fst = in₂ →
      outB₁.map Prod.fst = out₁ →
      outB₂.map Prod.fst = out₂ →
      u.body = .split chU d₁ d₂ p →
      vNode.body = .fork chV c₁ in₁ out₁ q₁ c₂ in₂ out₂ q₂ →
      Step prog net (.forkSplit e.cid net.nextCid (net.nextCid + 1))
        { procs :=
            { u with
              outBind := (d₁, net.nextCid) :: (d₂, net.nextCid + 1) :: restOutU,
              body := p } ::
            { pid := vNode.pid, env := vNode.env,
              inBind := (c₁, net.nextCid) :: inB₁, outBind := outB₁, body := q₁ } ::
            { pid := net.nextPid, env := vNode.env,
              inBind := (c₂, net.nextCid + 1) :: inB₂, outBind := outB₂, body := q₂ } ::
            restProcs
          chans :=
            ⟨net.nextCid, t₁, u.pid, vNode.pid⟩ ::
            ⟨net.nextCid + 1, t₂, u.pid, net.nextPid⟩ ::
            redirectEdges restChans vNode.pid net.nextPid
              (inB₂.map Prod.snd) (outB₂.map Prod.snd)
          nextPid := net.nextPid + 1
          nextCid := net.nextCid + 2 }
  /-- Dualization step on `Neg(T)`: both ends flip polarity and unwrap `Neg`. -/
  | negFlip {net u vNode restProcs e restChans chU chV restOutU restInV newU newV kU kV t} :
      net.procs.Perm (u :: vNode :: restProcs) →
      net.chans.Perm (e :: restChans) →
      e.ty = .neg t →
      e.outPid = u.pid →
      e.inPid = vNode.pid →
      u.outBind.Perm ((chU, e.cid) :: restOutU) →
      vNode.inBind.Perm ((chV, e.cid) :: restInV) →
      u.body = .neg chU newU kU →
      vNode.body = .neg chV newV kV →
      Step prog net (.negFlip e.cid)
        { procs :=
            { pid := u.pid, env := u.env, inBind := (newU, e.cid) :: u.inBind,
              outBind := restOutU, body := kU } ::
            { pid := vNode.pid, env := vNode.env, inBind := restInV,
              outBind := (newV, e.cid) :: vNode.outBind, body := kV } :: restProcs
          chans := ⟨e.cid, t, vNode.pid, u.pid⟩ :: restChans
          nextPid := net.nextPid
          nextCid := net.nextCid }
  /-- Channel identification (`|=|`): eliminates a forwarding process between two edges of type
  `t`, fusing them into one fresh edge. -/
  | identFuse {net u xNode yNode restProcs e₁ e₂ restChans chIn chOut t} :
      net.procs.Perm (u :: xNode :: yNode :: restProcs) →
      net.chans.Perm (e₁ :: e₂ :: restChans) →
      u.body = .ident chIn chOut →
      u.inBind = [(chIn, e₁.cid)] →
      u.outBind = [(chOut, e₂.cid)] →
      e₁.ty = t →
      e₂.ty = t →
      e₁.outPid = xNode.pid →
      e₁.inPid = u.pid →
      e₂.outPid = u.pid →
      e₂.inPid = yNode.pid →
      Step prog net (.identFuse e₁.cid e₂.cid)
        { procs :=
            { xNode with outBind := rebindCid xNode.outBind e₁.cid net.nextCid } ::
            { yNode with inBind := rebindCid yNode.inBind e₂.cid net.nextCid } :: restProcs
          chans := ⟨net.nextCid, t, xNode.pid, yNode.pid⟩ :: restChans
          nextPid := net.nextPid
          nextCid := net.nextCid + 1 }
  /-- Spawning two processes connected by a fresh channel (`plug`, §2, Table 1 L658). -/
  | plugSpawn {net u restProcs inB₁ inB₂ outB₁ outB₂ ch ty in₁ out₁ in₂ out₂ p₁ p₂} :
      net.procs.Perm (u :: restProcs) →
      u.inBind.Perm (inB₁ ++ inB₂) →
      u.outBind.Perm (outB₁ ++ outB₂) →
      inB₁.map Prod.fst = in₁ →
      inB₂.map Prod.fst = in₂ →
      outB₁.map Prod.fst = out₁ →
      outB₂.map Prod.fst = out₂ →
      u.body = .plug ch ty in₁ out₁ p₁ in₂ out₂ p₂ →
      Step prog net (.plugSpawn net.nextCid)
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
          nextCid := net.nextCid + 1 }
  /-- Controlled non-determinism (`race` on `Put` input channel, §5): selects any branch whose
  partner across the channel is ready to `put`. -/
  | racePut {net u vNode restProcs e restChans chU chV expr kU branches chosen a c} :
      net.procs.Perm (u :: vNode :: restProcs) →
      net.chans.Perm (e :: restChans) →
      e.ty = .put a c →
      e.outPid = u.pid →
      e.inPid = vNode.pid →
      (chU, e.cid) ∈ u.outBind →
      (chV, e.cid) ∈ vNode.inBind →
      u.body = .put chU expr kU →
      vNode.body = .race branches →
      (chV, chosen) ∈ branches →
      Step prog net (.raceSelect vNode.pid chV)
        { procs := u :: { vNode with body := chosen } :: restProcs
          chans := e :: restChans
          nextPid := net.nextPid
          nextCid := net.nextCid }
  /-- Controlled non-determinism (`race` on `Get` output channel, §5): selects any branch whose
  partner across the channel is ready to `put`. -/
  | raceGet {net u vNode restProcs e restChans chU chV expr kV branches chosen a c} :
      net.procs.Perm (u :: vNode :: restProcs) →
      net.chans.Perm (e :: restChans) →
      e.ty = .get a c →
      e.outPid = u.pid →
      e.inPid = vNode.pid →
      (chU, e.cid) ∈ u.outBind →
      (chV, e.cid) ∈ vNode.inBind →
      vNode.body = .put chV expr kV →
      u.body = .race branches →
      (chU, chosen) ∈ branches →
      Step prog net (.raceSelect u.pid chU)
        { procs := { u with body := chosen } :: vNode :: restProcs
          chans := e :: restChans
          nextPid := net.nextPid
          nextCid := net.nextCid }
  /-- Named process invocation (`call`). -/
  | procCall {net u restProcs fname d args ins outs vs newInBinds newOutBinds} :
      net.procs.Perm (u :: restProcs) →
      u.body = .call fname args ins outs →
      prog.lookupProc fname = some d →
      evalExprs prog u.env args = some vs →
      vs.length = d.sig.vars.length →
      RebindChannels u.inBind ins (d.sig.ins.map Prod.fst) newInBinds →
      RebindChannels u.outBind outs (d.sig.outs.map Prod.fst) newOutBinds →
      Step prog net (.procCall u.pid fname)
        { procs :=
            { pid := u.pid
              env := (d.sig.vars.map Prod.fst).zip vs
              inBind := newInBinds
              outBind := newOutBinds
              body := d.body } :: restProcs
          chans := net.chans
          nextPid := net.nextPid
          nextCid := net.nextCid }
  /-- Higher-order process decoding and invocation (`use`, §6, Table 1 L664). -/
  | useStored {net u restProcs procExpr sig body args ins outs vs newInBinds newOutBinds} :
      net.procs.Perm (u :: restProcs) →
      u.body = .use procExpr args ins outs →
      evalExpr prog u.env procExpr = some (.vProc sig body) →
      evalExprs prog u.env args = some vs →
      vs.length = sig.vars.length →
      RebindChannels u.inBind ins (sig.ins.map Prod.fst) newInBinds →
      RebindChannels u.outBind outs (sig.outs.map Prod.fst) newOutBinds →
      Step prog net (.useStored u.pid)
        { procs :=
            { pid := u.pid
              env := (sig.vars.map Prod.fst).zip vs
              inBind := newInBinds
              outBind := newOutBinds
              body := body } :: restProcs
          chans := net.chans
          nextPid := net.nextPid
          nextCid := net.nextCid }

/-- CaMPL operational semantics packaged as an upstream `Cslib.LTS`. -/
@[expose]
def camplLTS (prog : Program) : Cslib.LTS Network StepLabel :=
  ⟨Step prog⟩

/-- A runtime network is terminated when all processes have halted and all channels are closed. -/
@[expose]
def Network.IsHalted (net : Network) : Prop :=
  net.procs = [] ∧ net.chans = []

/-- Well-formedness and linear-typing invariant for a closed runtime CaMPL network. -/
structure WellTypedNet (prog : Program) (net : Network) : Prop where
  /-- All process definitions in `prog` are well-typed. -/
  progTyped : ProgWellTyped prog
  /-- All active process IDs are distinct. -/
  pidsNodup : (net.procs.map ProcNode.pid).Nodup
  /-- All active channel IDs are distinct. -/
  cidsNodup : (net.chans.map ChanEdge.cid).Nodup
  /-- Every active process ID is below `nextPid`. -/
  pidsLt : ∀ p ∈ net.procs, p.pid < net.nextPid
  /-- Every active channel ID is below `nextCid`. -/
  cidsLt : ∀ e ∈ net.chans, e.cid < net.nextCid
  /-- No channel connects a process to itself. -/
  noSelfLoop : ∀ e ∈ net.chans, e.outPid ≠ e.inPid
  /-- At most one channel connects any pair of processes (`main.tex:328`). -/
  noParallel : ∀ e₁ ∈ net.chans, ∀ e₂ ∈ net.chans,
    (e₁.outPid = e₂.outPid ∧ e₁.inPid = e₂.inPid) ∨
    (e₁.outPid = e₂.inPid ∧ e₁.inPid = e₂.outPid) → e₁ = e₂
  /-- The runtime communication graph is acyclic (`main.tex:192–194`). -/
  acyclic : net.commGraph.IsAcyclic
  /-- Every channel's output endpoint is owned by an active process. -/
  outEndpoint : ∀ e ∈ net.chans,
    ∃ p ∈ net.procs, p.pid = e.outPid ∧ ∃ name, (name, e.cid) ∈ p.outBind
  /-- Every channel's input endpoint is owned by an active process. -/
  inEndpoint : ∀ e ∈ net.chans,
    ∃ p ∈ net.procs, p.pid = e.inPid ∧ ∃ name, (name, e.cid) ∈ p.inBind
  /-- Local input channel names of each process are distinct. -/
  inNamesNodup : ∀ p ∈ net.procs, (p.inBind.map Prod.fst).Nodup
  /-- Local input channel IDs of each process are distinct. -/
  inCidsNodup : ∀ p ∈ net.procs, (p.inBind.map Prod.snd).Nodup
  /-- Local output channel names of each process are distinct. -/
  outNamesNodup : ∀ p ∈ net.procs, (p.outBind.map Prod.fst).Nodup
  /-- Local output channel IDs of each process are distinct. -/
  outCidsNodup : ∀ p ∈ net.procs, (p.outBind.map Prod.snd).Nodup
  /-- Local input and output channel names of each process are disjoint. -/
  inOutNamesDisjoint : ∀ p ∈ net.procs,
    List.Disjoint (p.inBind.map Prod.fst) (p.outBind.map Prod.fst)
  /-- Every input channel binding refers to an active channel whose `inPid` is `p.pid`. -/
  inBindSound : ∀ p ∈ net.procs, ∀ name cid, (name, cid) ∈ p.inBind →
    ∃ e ∈ net.chans, e.cid = cid ∧ e.inPid = p.pid
  /-- Every output channel binding refers to an active channel whose `outPid` is `p.pid`. -/
  outBindSound : ∀ p ∈ net.procs, ∀ name cid, (name, cid) ∈ p.outBind →
    ∃ e ∈ net.chans, e.cid = cid ∧ e.outPid = p.pid
  /-- Every active process has a well-typed sequential environment and process body. -/
  nodeTyped : ∀ p ∈ net.procs,
    ∃ Γ, EnvWellTyped prog p.env Γ ∧
      HasType prog Γ (resolveCtx net.chans p.inBind) (resolveCtx net.chans p.outBind) p.body

/-- Initialize a closed single-node runtime network for a top-level `run :: | =>` process. -/
@[expose]
def initNetwork (body : Proc) : Network :=
  { procs := [{ pid := 0, env := [], inBind := [], outBind := [], body := body }]
    chans := []
    nextPid := 1
    nextCid := 0 }

/-- Processes of `initNetwork body`. -/
@[simp]
theorem initNetwork_procs (body : Proc) :
    (initNetwork body).procs =
      [{ pid := 0, env := [], inBind := [], outBind := [], body := body }] :=
  rfl

/-- Channels of `initNetwork body`. -/
@[simp]
theorem initNetwork_chans (body : Proc) : (initNetwork body).chans = [] :=
  rfl

/-- Next process ID of `initNetwork body`. -/
@[simp]
theorem initNetwork_nextPid (body : Proc) : (initNetwork body).nextPid = 1 :=
  rfl

/-- Next channel ID of `initNetwork body`. -/
@[simp]
theorem initNetwork_nextCid (body : Proc) : (initNetwork body).nextCid = 0 :=
  rfl

/-- Any well-typed closed top-level `run :: | =>` process produces a `WellTypedNet`. -/
theorem wellTypedNet_initNetwork {prog : Program} {body : Proc}
    (hprog : ProgWellTyped prog) (hbody : HasType prog [] [] [] body) :
    WellTypedNet prog (initNetwork body) where
  progTyped := hprog
  pidsNodup := by simp [initNetwork]
  cidsNodup := by simp [initNetwork]
  pidsLt := by
    intro p hp
    simp only [initNetwork, List.mem_singleton] at hp
    subst hp
    dsimp [initNetwork]
    omega
  cidsLt := by intro e he; simp [initNetwork] at he
  noSelfLoop := by intro e he; simp [initNetwork] at he
  noParallel := by intro e₁ he₁; simp [initNetwork] at he₁
  acyclic := by
    intro v p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | cons hadj _ =>
      rcases hadj with ⟨_, e, he, _⟩
      simp [initNetwork] at he
  outEndpoint := by intro e he; simp [initNetwork] at he
  inEndpoint := by intro e he; simp [initNetwork] at he
  inNamesNodup := by
    intro p hp
    simp only [initNetwork, List.mem_singleton] at hp
    subst hp
    simp
  inCidsNodup := by
    intro p hp
    simp only [initNetwork, List.mem_singleton] at hp
    subst hp
    simp
  outNamesNodup := by
    intro p hp
    simp only [initNetwork, List.mem_singleton] at hp
    subst hp
    simp
  outCidsNodup := by
    intro p hp
    simp only [initNetwork, List.mem_singleton] at hp
    subst hp
    simp
  inOutNamesDisjoint := by
    intro p hp
    simp only [initNetwork, List.mem_singleton] at hp
    subst hp
    intro x hx
    simp at hx
  inBindSound := by
    intro p hp
    simp only [initNetwork, List.mem_singleton] at hp
    subst hp
    intro _ _ h
    simp at h
  outBindSound := by
    intro p hp
    simp only [initNetwork, List.mem_singleton] at hp
    subst hp
    intro _ _ h
    simp at h
  nodeTyped := by
    intro p hp
    simp only [initNetwork, List.mem_singleton] at hp
    subst hp
    refine ⟨[], ?_, ?_⟩
    · intro x a ha; simp [assocLookup] at ha
    · simpa [resolveCtx] using hbody

/-!
## Polarity-Free Two-Process Model (Appendix B Deadlock Example)

To faithfully formalize Appendix B (`ex:ambiguityce`, `main.tex:673–706`), we define a minimal
unpolarized two-process configuration sharing a single channel `ch`, where either side may
perform `put` or `get` without polarity restrictions. Communication succeeds only when one side
executes `put` and the other executes `get`, or when both execute `halt`.
-/

/-- A two-process unpolarized configuration sharing one channel `ch` (Appendix B). -/
@[ext]
structure UnpolarizedNet : Type where
  /-- Left process (`client`). -/
  leftBody : Proc
  /-- Right process (`server`). -/
  rightBody : Proc
  /-- Whether both processes have halted. -/
  halted : Bool := false

/-- Single communication step in the polarity-free model of Appendix B: requires complementary
`put`/`get` or matching `halt` on `"ch"`. -/
inductive UnpolarizedStep : UnpolarizedNet → UnpolarizedNet → Prop
  | leftPutRightGet {e kL x kR} :
      UnpolarizedStep ⟨.put "ch" e kL, .get "ch" x kR, false⟩ ⟨kL, kR, false⟩
  | rightPutLeftGet {e kR x kL} :
      UnpolarizedStep ⟨.get "ch" x kL, .put "ch" e kR, false⟩ ⟨kL, kR, false⟩
  | bothHalt :
      UnpolarizedStep ⟨.halt "ch", .halt "ch", false⟩ ⟨.halt "ch", .halt "ch", true⟩

/-- Appendix B deadlock predicate: an unpolarized network is deadlocked when it has not halted
yet admits no communication transition. -/
@[expose]
def UnpolarizedNet.IsDeadlocked (u : UnpolarizedNet) : Prop :=
  u.halted = false ∧ ¬ ∃ u', UnpolarizedStep u u'

/-- Appendix B counterexample (`ex:ambiguityce`, `main.tex:679–705`): without channel polarities,
when both `client` and `server` start with `get msg on ch`, the network is deadlocked. -/
theorem unpolarized_both_get_deadlocked :
    UnpolarizedNet.IsDeadlocked
      ⟨.get "ch" "msg" (.put "ch" (.ofString "Hello Server!") (.halt "ch")),
       .get "ch" "msg" (.put "ch" (.ofString "Hello Client!") (.halt "ch")),
       false⟩ := by
  refine ⟨rfl, ?_⟩
  rintro ⟨u', hstep⟩
  cases hstep

end Papers.arxiv_2605_09491
