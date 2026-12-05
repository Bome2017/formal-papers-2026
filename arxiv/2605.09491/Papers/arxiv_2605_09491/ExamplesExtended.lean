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

public import Papers.arxiv_2605_09491.Examples

/-!
# Worked CaMPL Examples (Examples 7–9, Appendix E), Polarity-Typo Witness, and Livelock Witness

This module formalizes, statically typechecks (`ProgWellTyped` / `HasType`), and executes
(`Cslib.LTS.MTr` / `Cslib.LTS.OmegaExecution`) Examples 7–9 and Appendix E of `arXiv:2605.09491`:

- **Example 7** (`ex:forwardmsgs`, `main.tex:447–472`):
  - `ex7_literal_l466_illTyped`: formal proof that the literal recursive call
    `forward( | source, dest => )` at `main.tex:466` fails static polarity typing against
    `forward :: | PassMessages([Char] | ) => PassMessages([Char] | )`.
  - `ex7_repaired_wellTyped` & `ex7_terminating_trace`: repaired `forward( | source => dest )`
    typechecks and forwards messages over `PassMessages` before closing.
  - `ex7Livelock_omegaExecution`: well-typed recursive `PassMessages` producer/consumer exhibiting
    an infinite `Cslib.LTS.OmegaExecution` whose states remain `WellTypedNet` forever, witnessing
    the paper's distinction between deadlock freedom and livelock under recursion (§1 L195–196).
- **Example 8** (`ex:nondetserver`, `main.tex:503–520`): controlled non-determinism via `race`
  with both `ch1`-wins and `ch2`-wins terminating `Cslib.LTS.MTr` executions from the same
  reachable network state (`ex8_race_both_winners`).
- **Example 9** (`ex:hoprocs`, `main.tex:580–596`): higher-order message passing sending
  `store(helloworld)` and executing it via `use(stored_process)` (`ex9_terminating_trace`).
- **Appendix E** (`ex:coforward` `main.tex:942–948`, `ex:coforwardmsgs` `main.tex:963–977`):
  single-message and recursive coprotocol forwarding over `CoPassMessages`.

All declarations live inside `namespace Papers.arxiv_2605_09491` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_09491

/-!
## Example 7: Recursive `PassMessages` Protocol (`ex:forwardmsgs`, `main.tex:447–472`)
-/

/-- Protocol channel type `PassMessages([Char] | )` (`main.tex:447–449`). -/
@[expose]
def passStrTy : ChanType :=
  .protocol "PassMessages" .string

/-- Literal process body of Example 7 as printed at `main.tex:459–471`, including the
`forward( | source, dest => )` recursive call on line 466 that places `dest` on input polarity. -/
@[expose]
def ex7ForwardBodyLiteralL466 : Proc :=
  .hcase "source"
    [ ("SendMsg",
        .get "source" "msg"
          (.hput "dest" "SendMsg"
            (.put "dest" (.eVar "msg")
              (.call "forward" [] ["source", "dest"] []))))
    , ("CloseCh",
        .close "source"
          (.hput "dest" "CloseCh"
            (.halt "dest"))) ]

/-- Repaired recursive `forward :: | PassMessages([Char] | ) => PassMessages([Char] | )`
(`main.tex:458–471`) placing `dest` on output polarity (`forward( | source => dest )`). -/
@[expose]
def ex7ForwardDef : ProcDef :=
  { name := "forward"
    sig := { vars := [], ins := [("source", passStrTy)], outs := [("dest", passStrTy)] }
    body :=
      .hcase "source"
        [ ("SendMsg",
            .get "source" "msg"
              (.hput "dest" "SendMsg"
                (.put "dest" (.eVar "msg")
                  (.call "forward" [] ["source"] ["dest"]))))
        , ("CloseCh",
            .close "source"
              (.hput "dest" "CloseCh"
                (.halt "dest"))) ] }

/-- Complete program for repaired Example 7 (`ex:forwardmsgs`). -/
@[expose]
def ex7Prog : Program :=
  { protos := standardProtoEnv
    procs := [ex7ForwardDef] }

/-- **Source-Note Witness (`main.tex:466`, `arXiv:2605.09491`)**:
the literal printed recursive call `forward( | source, dest => )` on line 466 fails `HasType`
against the declared signature `forward :: | PassMessages([Char] | ) => PassMessages([Char] | )`
because it passes two input channels and zero output channels instead of one of each. -/
theorem ex7_literal_l466_illTyped :
    ¬ HasType ex7Prog [] [("source", passStrTy)] [("dest", passStrTy)]
        ex7ForwardBodyLiteralL466 := by
  intro hty
  cases hty with
  | hcaseCoproto hp _ _ _ =>
    have hmem := hp.mem_iff.2 (List.mem_cons_self ..)
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    exact absurd hmem.1 (by decide)
  | hcaseProto hp hlook hsome hbr =>
    rename_i rest name a pbs
    have hmem := hp.mem_iff.2 (List.mem_cons_self ..)
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, htyEq⟩
    cases htyEq
    have hrest : rest = [] := by
      have hlen := hp.length_eq
      simp only [List.length_cons, List.length_nil] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hrest
    have hpbs : pbs = [("SendMsg", .put .string passStrTy), ("CloseCh", .topBot)] :=
      Option.some.inj hlook.symm
    subst hpbs
    have hSend := hbr "SendMsg" (.put .string passStrTy) _ (List.mem_cons_self ..) rfl
    cases hSend with
    | getOut hp1 _ =>
      have hm := hp1.mem_iff.2 (List.mem_cons_self ..)
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      exact absurd hm.1 (by decide)
    | getIn hp1 h1 =>
      rename_i rest1 a1 c1
      have hm := hp1.mem_iff.2 (List.mem_cons_self ..)
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨_, hty1⟩
      cases hty1
      have hr1 : rest1 = [] := List.eq_nil_of_length_eq_zero (by
        have hlen := hp1.length_eq; simp only [List.length_cons, List.length_nil] at hlen; omega)
      subst hr1
      cases h1 with
      | hputCoproto hp2 _ _ =>
        have hm2 := hp2.mem_iff.2 (List.mem_cons_self ..)
        simp only [List.mem_singleton, Prod.mk.injEq] at hm2
        exact absurd hm2.1 (by decide)
      | hputProto hp2 hlook2 h2 =>
        rename_i rest2 name2 a2 nextTy2
        have hm2 := hp2.mem_iff.2 (List.mem_cons_self ..)
        simp only [List.mem_singleton, Prod.mk.injEq] at hm2
        rcases hm2 with ⟨_, hty2⟩
        cases hty2
        have hr2 : rest2 = [] := List.eq_nil_of_length_eq_zero (by
          have hlen := hp2.length_eq; simp only [List.length_cons, List.length_nil] at hlen; omega)
        subst hr2
        have hnt : nextTy2 = .put .string passStrTy := Option.some.inj hlook2.symm
        subst hnt
        cases h2 with
        | putIn hp3 _ _ =>
          have hm3 := hp3.mem_iff.2 (List.mem_cons_self ..)
          simp only [List.mem_singleton, Prod.mk.injEq] at hm3
          exact absurd hm3.1 (by decide)
        | putOut hp3 he3 h3 =>
          cases h3 with
          | call hlookF hargs hlenIn hlenOut hpi hpo =>
            rename_i dF
            have hd : dF = ex7ForwardDef := Option.some.inj hlookF.symm
            subst hd
            simp [ex7ForwardDef] at hlenIn

private lemma hasType_hcase_passMessages {prog : Program} {Γ : VarCtx} {ch : String}
    {rest Δout : ChanCtx} {kSend kClose : Proc}
    (hprotos : prog.protos = standardProtoEnv)
    (hsend : HasType prog Γ ((ch, .put .string passStrTy) :: rest) Δout kSend)
    (hclose : HasType prog Γ ((ch, .topBot) :: rest) Δout kClose) :
    HasType prog Γ ((ch, passStrTy) :: rest) Δout
      (.hcase ch [("SendMsg", kSend), ("CloseCh", kClose)]) := by
  refine .hcaseProto (rest := rest) (name := "PassMessages") (a := .string)
    (pbs := [("SendMsg", .put .string passStrTy), ("CloseCh", .topBot)])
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
      have hb : body = kSend := Option.some.inj hbr.symm
      subst hb; exact hsend
    · cases h2
      have hb : body = kClose := Option.some.inj hbr.symm
      subst hb; exact hclose

private lemma mtr_closeTopBot_final {prog : Program} {net : Network} {u vNode : ProcNode}
    {e : ChanEdge} {chU chV : String} {cid : ℕ}
    (hp : net.procs.Perm [u, vNode]) (hc : net.chans.Perm [e])
    (hcid : e.cid = cid) (hety : e.ty = .topBot)
    (hout : e.outPid = u.pid) (hin : e.inPid = vNode.pid)
    (hpu : u.outBind.Perm [(chU, e.cid)]) (hpv : vNode.inBind.Perm [(chV, e.cid)])
    (hcaU : closeAction u.body chU = some none) (hcaV : closeAction vNode.body chV = some none)
    (hhu : u.inBind = []) (hhv : vNode.outBind = []) :
    (camplLTS prog).MTr net [.closeChan cid]
      { procs := [], chans := [], nextPid := net.nextPid, nextCid := net.nextCid } :=
  mtr_closeTopBot (restOutU := []) (restInV := []) (optKU := none) (optKV := none)
    hp hc hcid hety hout hin hpu hpv hcaU hcaV (fun _ ↦ ⟨hhu, rfl⟩) (fun _ ↦ ⟨rfl, hhv⟩) .refl

/-- The repaired Example 7 program is well-typed (`ProgWellTyped ex7Prog`). -/
theorem ex7_repaired_wellTyped : ProgWellTyped ex7Prog := by
  intro d hd
  simp only [ex7Prog, List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro x hx hy
    simp only [ex7ForwardDef, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx hy
    subst hx
    exact absurd hy (by decide)
  · refine hasType_hcase_passMessages rfl ?_ ?_
    · refine .getIn (.refl _) ?_
      refine .hputProto (rest := []) (name := "PassMessages") (a := .string) (h := "SendMsg")
        (nextTy := .put .string passStrTy) (.refl _) rfl ?_
      refine .putOut (.refl _) (.eVar rfl) ?_
      exact .call (fname := "forward") (d := ex7ForwardDef) rfl .nil rfl rfl (.refl _) (.refl _)
    · refine .closeIn (.refl _) ?_
      refine .hputProto (rest := []) (name := "PassMessages") (a := .string) (h := "CloseCh")
        (nextTy := .topBot) (.refl _) rfl (.haltOut rfl rfl)

/-- Well-typed closed harness using a dedicated recursive `PassMessages` consumer. -/
@[expose]
def ex7ConsumerDef : ProcDef :=
  { name := "consumer"
    sig := { vars := [], ins := [("dest", passStrTy)], outs := [] }
    body :=
      .hcase "dest"
        [ ("SendMsg", .get "dest" "x" (.call "consumer" [] ["dest"] []))
        , ("CloseCh", .halt "dest") ] }

/-- Program combining repaired `forward` with a recursive `PassMessages` consumer. -/
@[expose]
def ex7FullProg : Program :=
  { protos := standardProtoEnv
    procs := [ex7ForwardDef, ex7ConsumerDef] }

/-- Closed harness plugging a 1-message sender, repaired `forward`, and `consumer`. -/
@[expose]
def ex7FullRunBody : Proc :=
  .plug "source" passStrTy [] []
    (.hput "source" "SendMsg"
      (.put "source" (Expr.ofString "hello")
        (.hput "source" "CloseCh" (.halt "source"))))
    [] []
    (.plug "dest" passStrTy ["source"] []
      (.call "forward" [] ["source"] ["dest"])
      [] []
      (.call "consumer" [] ["dest"] []))

/-- The full Example 7 program (`forward` + `consumer`) is well-typed. -/
theorem ex7Full_progWellTyped : ProgWellTyped ex7FullProg := by
  intro d hd
  simp only [ex7FullProg, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro x hx hy
      simp only [ex7ForwardDef, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx hy
      subst hx; exact absurd hy (by decide)
    · exact hasType_hcase_passMessages rfl
        (.getIn (.refl _) (.hputProto (rest := []) (.refl _) rfl
          (.putOut (.refl _) (.eVar rfl)
            (.call (fname := "forward") (d := ex7ForwardDef) rfl .nil rfl rfl
              (.refl _) (.refl _)))))
        (.closeIn (.refl _) (.hputProto (rest := []) (.refl _) rfl (.haltOut rfl rfl)))
  · refine ⟨by decide, by decide, by decide, by simp [ex7ConsumerDef, List.Disjoint], ?_⟩
    exact hasType_hcase_passMessages rfl
      (.getIn (.refl _)
        (.call (fname := "consumer") (d := ex7ConsumerDef) rfl .nil rfl rfl (.refl _) (.refl _)))
      (.haltIn rfl rfl)

/-- Example 7 full harness is well-typed. -/
theorem ex7Full_run_hasType : HasType ex7FullProg [] [] [] ex7FullRunBody := by
  refine .plug (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.hputProto (rest := []) (.refl _) rfl
      (.putOut (.refl _) (exprHasType_ofString ex7FullProg [] "hello")
        (.hputProto (rest := []) (.refl _) rfl (.haltOut rfl rfl)))) ?_
  refine .plug (Δin₁ := [("source", passStrTy)]) (Δin₂ := []) (Δout₁ := []) (Δout₂ := [])
    (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.call (fname := "forward") (d := ex7ForwardDef) rfl .nil rfl rfl (.refl _) (.refl _))
    (.call (fname := "consumer") (d := ex7ConsumerDef) rfl .nil rfl rfl (.refl _) (.refl _))

/-- Repaired Example 7 forwards `"hello"` across `PassMessages` and closes both channels cleanly.
-/
theorem ex7_terminating_trace :
    ∃ net',
      (camplLTS ex7FullProg).MTr (initNetwork ex7FullRunBody)
        [ .plugSpawn 0
        , .plugSpawn 1
        , .procCall 1 "forward"
        , .procCall 2 "consumer"
        , .handle 0 "SendMsg"
        , .comm 0 (Val.ofString "hello")
        , .handle 1 "SendMsg"
        , .comm 1 (Val.ofString "hello")
        , .procCall 1 "forward"
        , .procCall 2 "consumer"
        , .handle 0 "CloseCh"
        , .closeChan 0
        , .handle 1 "CloseCh"
        , .closeChan 1 ] net' ∧
      net'.IsHalted := by
  refine ⟨{ procs := [], chans := [], nextPid := 3, nextCid := 2 }, ?_, ⟨rfl, rfl⟩⟩
  refine mtr_init_plugSpawn ?_
  refine mtr_plugSpawn (inB₁ := [("source", 0)]) (inB₂ := []) (outB₁ := []) (outB₂ := [])
    (List.Perm.swap _ _ _) (.refl _) (.refl _) rfl rfl rfl rfl rfl rfl ?_
  simp only [List.map, redirectEdges_empty_moves]
  refine mtr_procCall (.refl _) rfl rfl rfl rfl rfl
    (rebind_singleton _ _ _) (rebind_singleton _ _ _) ?_
  dsimp only [ex7ForwardDef, List.map, List.zip]
  refine mtr_procCall (List.Perm.swap _ _ _) rfl rfl rfl rfl rfl
    (rebind_singleton _ _ _) rebind_nil ?_
  dsimp only [ex7ConsumerDef, List.map, List.zip]
  refine mtr_handleProto
    (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _))
      (List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _))))
    (List.Perm.swap _ _ _) rfl rfl rfl rfl (List.mem_cons_self ..) (List.mem_cons_self ..)
    rfl rfl rfl rfl ?_
  refine mtr_commPut (.refl _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (evalExpr_ofString ex7FullProg [] "hello") ?_
  refine mtr_handleProto
    (List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _)))
    (List.Perm.swap _ _ _) rfl rfl rfl rfl (List.mem_cons_self ..) (List.mem_cons_self ..)
    rfl rfl rfl rfl ?_
  refine mtr_commPut (.refl _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (by simp only [evalExpr_eVar, assocLookup_cons_self]) ?_
  refine mtr_procCall (.refl _) rfl rfl rfl rfl rfl
    (rebind_singleton _ _ _) (rebind_singleton _ _ _) ?_
  dsimp only [ex7ForwardDef, List.map, List.zip]
  refine mtr_procCall (List.Perm.swap _ _ _) rfl rfl rfl rfl rfl
    (rebind_singleton _ _ _) rebind_nil ?_
  dsimp only [ex7ConsumerDef, List.map, List.zip]
  refine mtr_handleProto
    (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _))
      (List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _))))
    (List.Perm.swap _ _ _) rfl rfl rfl rfl (List.mem_cons_self ..) (List.mem_cons_self ..)
    rfl rfl rfl rfl ?_
  refine mtr_closeTopBot (restOutU := []) (restInV := [])
    (optKU := none) (optKV := some (.hput "dest" "CloseCh" (.halt "dest")))
    (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
    (fun _ ↦ ⟨rfl, rfl⟩) (by decide) ?_
  dsimp only [List.append]
  refine mtr_handleProto (.refl _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl rfl rfl ?_
  exact mtr_closeTopBot_final (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _)
    rfl rfl rfl rfl

/-!
## Recursive Livelock Witness (`arXiv:2605.09491` §1 L195–196)

In contrast to `formal_livelock_freedom` / `reachable_terminates_of_recursionFree`, allowing
general recursion on `PassMessages` admits well-typed, deadlock-free networks with infinite
executions (`Cslib.LTS.OmegaExecution`).
-/

/-- Infinite `PassMessages` producer that repeatedly sends `SendMsg` and `"ping"`. -/
@[expose]
def ex7LoopProdDef : ProcDef :=
  { name := "prod"
    sig := { vars := [], ins := [], outs := [("ch", passStrTy)] }
    body :=
      .hput "ch" "SendMsg"
        (.put "ch" (Expr.ofString "ping")
          (.call "prod" [] [] ["ch"])) }

/-- Program pairing `ex7LoopProdDef` with `ex7ConsumerDef` on `PassMessages`. -/
@[expose]
def ex7LivelockProg : Program :=
  { protos := standardProtoEnv
    procs := [ex7LoopProdDef, ex7ConsumerDef] }

/-- Closed `run` body plugging the infinite `PassMessages` producer with `consumer`. -/
@[expose]
def ex7LivelockRunBody : Proc :=
  .plug "ch" passStrTy [] [] (.call "prod" [] [] ["ch"]) [] [] (.call "consumer" [] ["ch"] [])

/-- The recursive livelock program is well-typed (`ProgWellTyped ex7LivelockProg`). -/
theorem ex7Livelock_progWellTyped : ProgWellTyped ex7LivelockProg := by
  intro d hd
  simp only [ex7LivelockProg, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · refine ⟨by decide, by decide, by decide, by simp [ex7LoopProdDef, List.Disjoint], ?_⟩
    exact .hputProto (rest := []) (.refl _) rfl
      (.putOut (.refl _) (exprHasType_ofString ex7LivelockProg [] "ping")
        (.call (fname := "prod") (d := ex7LoopProdDef) rfl .nil rfl rfl (.refl _) (.refl _)))
  · refine ⟨by decide, by decide, by decide, by simp [ex7ConsumerDef, List.Disjoint], ?_⟩
    exact hasType_hcase_passMessages rfl
      (.getIn (.refl _)
        (.call (fname := "consumer") (d := ex7ConsumerDef) rfl .nil rfl rfl (.refl _) (.refl _)))
      (.haltIn rfl rfl)

/-- The recursive livelock `run` body is well-typed. -/
theorem ex7Livelock_run_hasType : HasType ex7LivelockProg [] [] [] ex7LivelockRunBody :=
  .plug (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.call (fname := "prod") (d := ex7LoopProdDef) rfl .nil rfl rfl (.refl _) (.refl _))
    (.call (fname := "consumer") (d := ex7ConsumerDef) rfl .nil rfl rfl (.refl _) (.refl _))

/-- **Recursive Livelock Witness (`arXiv:2605.09491` §1 L195–196)**: `ex7LivelockRunBody` is
well-typed, yet admits an infinite `Cslib.LTS.OmegaExecution` whose every state remains
`WellTypedNet` (and hence deadlock-free and acyclic). -/
theorem ex7Livelock_omegaExecution :
    ∃ ss μs,
      (camplLTS ex7LivelockProg).OmegaExecution ss μs ∧
      ss 0 = initNetwork ex7LivelockRunBody ∧
      ∀ k, WellTypedNet ex7LivelockProg (ss k) := by
  let s0 : Network :=
    { procs :=
        [ { pid := 0, env := [], inBind := [], outBind := [("ch", 0)],
            body := ex7LoopProdDef.body }
        , { pid := 1, env := [], inBind := [("dest", 0)], outBind := [],
            body := ex7ConsumerDef.body } ]
      chans := [⟨0, passStrTy, 0, 1⟩]
      nextPid := 2
      nextCid := 1 }
  let s1 : Network :=
    { procs :=
        [ { pid := 0, env := [], inBind := [], outBind := [("ch", 0)],
            body := .put "ch" (Expr.ofString "ping") (.call "prod" [] [] ["ch"]) }
        , { pid := 1, env := [], inBind := [("dest", 0)], outBind := [],
            body := .get "dest" "x" (.call "consumer" [] ["dest"] []) } ]
      chans := [⟨0, .put .string passStrTy, 0, 1⟩]
      nextPid := 2
      nextCid := 1 }
  let s2 : Network :=
    { procs :=
        [ { pid := 0, env := [], inBind := [], outBind := [("ch", 0)],
            body := .call "prod" [] [] ["ch"] }
        , { pid := 1, env := [("x", Val.ofString "ping")], inBind := [("dest", 0)], outBind := [],
            body := .call "consumer" [] ["dest"] [] } ]
      chans := [⟨0, passStrTy, 0, 1⟩]
      nextPid := 2
      nextCid := 1 }
  let s3 : Network :=
    { procs :=
        [ { pid := 1, env := [], inBind := [("dest", 0)], outBind := [],
            body := ex7ConsumerDef.body }
        , { pid := 0, env := [], inBind := [], outBind := [("ch", 0)],
            body := .call "prod" [] [] ["ch"] } ]
      chans := [⟨0, passStrTy, 0, 1⟩]
      nextPid := 2
      nextCid := 1 }
  have h01 : Step ex7LivelockProg s0 (.handle 0 "SendMsg") s1 := by
    dsimp only [s0, s1]
    exact .handleProto
      (u := ⟨0, [], [], [("ch", 0)], ex7LoopProdDef.body⟩)
      (vNode := ⟨1, [], [("dest", 0)], [], ex7ConsumerDef.body⟩)
      (e := ⟨0, passStrTy, 0, 1⟩)
      (.refl _) (.refl _) rfl rfl rfl
      (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl rfl rfl
  have h12 : Step ex7LivelockProg s1 (.comm 0 (Val.ofString "ping")) s2 := by
    dsimp only [s1, s2]
    exact .commPut
      (u := ⟨0, [], [], [("ch", 0)],
        .put "ch" (Expr.ofString "ping") (.call "prod" [] [] ["ch"])⟩)
      (vNode := ⟨1, [], [("dest", 0)], [],
        .get "dest" "x" (.call "consumer" [] ["dest"] [])⟩)
      (e := ⟨0, .put .string passStrTy, 0, 1⟩)
      (.refl _) (.refl _) rfl rfl rfl
      (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
      (evalExpr_ofString ex7LivelockProg [] "ping")
  have h23 : Step ex7LivelockProg s2 (.procCall 1 "consumer") s3 := by
    dsimp only [s2, s3]
    exact .procCall
      (u := ⟨1, [("x", Val.ofString "ping")], [("dest", 0)], [],
        .call "consumer" [] ["dest"] []⟩)
      (d := ex7ConsumerDef) (List.Perm.swap _ _ _) rfl rfl rfl rfl
      (rebind_singleton _ _ _) rebind_nil
  have h30 : Step ex7LivelockProg s3 (.procCall 0 "prod") s0 := by
    dsimp only [s3, s0]
    exact .procCall
      (u := ⟨0, [], [], [("ch", 0)], .call "prod" [] [] ["ch"]⟩)
      (d := ex7LoopProdDef) (List.Perm.swap _ _ _) rfl rfl rfl rfl
      rebind_nil (rebind_singleton _ _ _)
  let cycS : Cslib.ωSequence Network := fun n ↦
    match n % 4 with
    | 0 => s0
    | 1 => s1
    | 2 => s2
    | _ => s3
  let cycμ : Cslib.ωSequence StepLabel := fun n ↦
    match n % 4 with
    | 0 => StepLabel.handle 0 "SendMsg"
    | 1 => StepLabel.comm 0 (Val.ofString "ping")
    | 2 => StepLabel.procCall 1 "consumer"
    | _ => StepLabel.procCall 0 "prod"
  have hω : (camplLTS ex7LivelockProg).OmegaExecution cycS cycμ := by
    intro n
    change Step ex7LivelockProg
      (match n % 4 with | 0 => s0 | 1 => s1 | 2 => s2 | _ => s3)
      (match n % 4 with
        | 0 => StepLabel.handle 0 "SendMsg"
        | 1 => StepLabel.comm 0 (Val.ofString "ping")
        | 2 => StepLabel.procCall 1 "consumer"
        | _ => StepLabel.procCall 0 "prod")
      (match (n + 1) % 4 with | 0 => s0 | 1 => s1 | 2 => s2 | _ => s3)
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have h' : (n + 1) % 4 = 1 := by omega
      rw [h, h']; exact h01
    · have h' : (n + 1) % 4 = 2 := by omega
      rw [h, h']; exact h12
    · have h' : (n + 1) % 4 = 3 := by omega
      rw [h, h']; exact h23
    · have h' : (n + 1) % 4 = 0 := by omega
      rw [h, h']; exact h30
  have hpre : (camplLTS ex7LivelockProg).MTr (initNetwork ex7LivelockRunBody)
      [.plugSpawn 0, .procCall 1 "consumer", .procCall 0 "prod"] s0 := by
    refine mtr_init_plugSpawn ?_
    refine mtr_procCall (List.Perm.swap _ _ _) rfl rfl rfl rfl rfl
      (rebind_singleton _ _ _) rebind_nil ?_
    dsimp only [ex7ConsumerDef, List.map, List.zip]
    refine mtr_procCall (List.Perm.swap _ _ _) rfl rfl rfl rfl rfl
      rebind_nil (rebind_singleton _ _ _) ?_
    dsimp only [ex7LoopProdDef, List.map, List.zip]
    exact .refl
  obtain ⟨ss, hω', hss0, _, _⟩ := Cslib.LTS.OmegaExecution.append hpre hω rfl
  refine ⟨ss, [.plugSpawn 0, .procCall 1 "consumer", .procCall 0 "prod"] ++ω cycμ, hω', hss0, ?_⟩
  intro k
  have hmtr := hω'.extract_mTr (Nat.zero_le k)
  rw [hss0] at hmtr
  exact wellTypedNet_mtrInv ex7LivelockProg _ _ _ hmtr
    (wellTypedNet_initNetwork ex7Livelock_progWellTyped ex7Livelock_run_hasType)

/-!
## Example 8: Controlled Non-Determinism via `race` (`ex:nondetserver`, `main.tex:503–520`)
-/

/-- Echo channel type `Put([Char] | Get([Char] | TopBot))` used by Example 8 (`main.tex:521`). -/
@[expose]
def ex8EchoTy : ChanType :=
  .put .string (.get .string .topBot)

/-- `server_deterministic | winner, loser =>` (`main.tex:504–513`). -/
@[expose]
def ex8ServerDetDef : ProcDef :=
  { name := "server_deterministic"
    sig := { vars := [], ins := [("winner", ex8EchoTy), ("loser", ex8EchoTy)], outs := [] }
    body :=
      .get "winner" "msg"
        (.put "winner" (.eVar "msg")
          (.close "winner"
            (.get "loser" "msg"
              (.put "loser" (.eVar "msg")
                (.halt "loser"))))) }

/-- Non-deterministic `server | two_ch =>` using `race` (`main.tex:514–519`). -/
@[expose]
def ex8ServerDef : ProcDef :=
  { name := "server"
    sig := { vars := [], ins := [("two_ch", .tensor ex8EchoTy ex8EchoTy)], outs := [] }
    body :=
      .split "two_ch" "ch1" "ch2"
        (.race
          [ ("ch1", .call "server_deterministic" [] ["ch1", "ch2"] [])
          , ("ch2", .call "server_deterministic" [] ["ch2", "ch1"] []) ]) }

/-- First client sending `"m1"` and receiving its echo. -/
@[expose]
def ex8Client1Def : ProcDef :=
  { name := "client1"
    sig := { vars := [], ins := [], outs := [("ch", ex8EchoTy)] }
    body := .put "ch" (Expr.ofString "m1") (.get "ch" "e1" (.halt "ch")) }

/-- Second client sending `"m2"` and receiving its echo. -/
@[expose]
def ex8Client2Def : ProcDef :=
  { name := "client2"
    sig := { vars := [], ins := [], outs := [("ch", ex8EchoTy)] }
    body := .put "ch" (Expr.ofString "m2") (.get "ch" "e2" (.halt "ch")) }

/-- `two_clients` forking `two_ch` into `client1` and `client2`. -/
@[expose]
def ex8TwoClientsDef : ProcDef :=
  { name := "two_clients"
    sig := { vars := [], ins := [], outs := [("two_ch", .tensor ex8EchoTy ex8EchoTy)] }
    body :=
      .fork "two_ch"
        "ch1" [] [] (.call "client1" [] [] ["ch1"])
        "ch2" [] [] (.call "client2" [] [] ["ch2"]) }

/-- Complete program for Example 8 (`ex:nondetserver`, `main.tex:503–520`). -/
@[expose]
def ex8Prog : Program :=
  { protos := standardProtoEnv
    procs := [ex8ServerDetDef, ex8ServerDef, ex8Client1Def, ex8Client2Def, ex8TwoClientsDef] }

/-- Closed `run` body for Example 8. -/
@[expose]
def ex8RunBody : Proc :=
  .plug "two_ch" (.tensor ex8EchoTy ex8EchoTy) [] []
    (.call "two_clients" [] [] ["two_ch"])
    [] [] (.call "server" [] ["two_ch"] [])

/-- Example 8 program is well-typed (`ProgWellTyped ex8Prog`). -/
theorem ex8_progWellTyped : ProgWellTyped ex8Prog := by
  intro d hd
  simp only [ex8Prog, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, by decide, by simp [ex8ServerDetDef, List.Disjoint], ?_⟩
    exact .getIn (.refl _) (.putIn (.refl _) (.eVar rfl)
      (.closeIn (.refl _) (.getIn (.refl _) (.putIn (.refl _) (.eVar rfl) (.haltIn rfl rfl)))))
  · refine ⟨by decide, by decide, by decide, by simp [ex8ServerDef, List.Disjoint], ?_⟩
    refine .splitTensor (.refl _) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    refine .race (by decide) ?_ ?_
    · intro ch body hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl ⟨.string, .get .string .topBot, List.mem_cons_self ..⟩
      · exact Or.inl ⟨.string, .get .string .topBot, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    · intro ch body hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .call (fname := "server_deterministic") (d := ex8ServerDetDef)
          rfl .nil rfl rfl (.refl _) (.refl _)
      · exact .call (fname := "server_deterministic") (d := ex8ServerDetDef)
          rfl .nil rfl rfl (List.Perm.swap _ _ _) (.refl _)
  · refine ⟨by decide, by decide, by decide, by simp [ex8Client1Def, List.Disjoint], ?_⟩
    exact .putOut (.refl _) (exprHasType_ofString ex8Prog [] "m1")
      (.getOut (.refl _) (.haltOut rfl rfl))
  · refine ⟨by decide, by decide, by decide, by simp [ex8Client2Def, List.Disjoint], ?_⟩
    exact .putOut (.refl _) (exprHasType_ofString ex8Prog [] "m2")
      (.getOut (.refl _) (.haltOut rfl rfl))
  · refine ⟨by decide, by decide, by decide, by simp [ex8TwoClientsDef, List.Disjoint], ?_⟩
    exact .forkTensor (.refl _) (.refl _) (.refl _) rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide)
      (.call (fname := "client1") (d := ex8Client1Def) rfl .nil rfl rfl (.refl _) (.refl _))
      (.call (fname := "client2") (d := ex8Client2Def) rfl .nil rfl rfl (.refl _) (.refl _))

/-- Example 8 `run` body is well-typed. -/
theorem ex8_run_hasType : HasType ex8Prog [] [] [] ex8RunBody :=
  .plug (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.call (fname := "two_clients") (d := ex8TwoClientsDef) rfl .nil rfl rfl (.refl _) (.refl _))
    (.call (fname := "server") (d := ex8ServerDef) rfl .nil rfl rfl (.refl _) (.refl _))

/-- Reachable network state of Example 8 right at the `race` point where both `client1` (on `ch1`,
channel `1`) and `client2` (on `ch2`, channel `2`) are simultaneously ready to `put`. -/
@[expose]
def ex8RaceState : Network :=
  { procs :=
      [ { pid := 2, env := [], inBind := [], outBind := [("ch", 2)],
          body := ex8Client2Def.body }
      , { pid := 0, env := [], inBind := [], outBind := [("ch", 1)],
          body := ex8Client1Def.body }
      , { pid := 1, env := [], inBind := [("ch1", 1), ("ch2", 2)], outBind := [],
          body := .race
            [ ("ch1", .call "server_deterministic" [] ["ch1", "ch2"] [])
            , ("ch2", .call "server_deterministic" [] ["ch2", "ch1"] []) ] } ]
    chans := [⟨1, ex8EchoTy, 0, 1⟩, ⟨2, ex8EchoTy, 2, 1⟩]
    nextPid := 3
    nextCid := 3 }

/-- `ex8RaceState` is reachable (`Cslib.LTS.CanReach`) from `initNetwork ex8RunBody`. -/
theorem ex8_reach_raceState :
    (camplLTS ex8Prog).CanReach (initNetwork ex8RunBody) ex8RaceState := by
  refine ⟨[.plugSpawn 0, .procCall 0 "two_clients", .procCall 1 "server", .forkSplit 0 1 2,
    .procCall 0 "client1", .procCall 2 "client2"], ?_⟩
  refine mtr_init_plugSpawn ?_
  refine mtr_procCall (.refl _) rfl rfl rfl rfl rfl rebind_nil (rebind_singleton _ _ _) ?_
  dsimp only [ex8TwoClientsDef, List.map, List.zip]
  refine mtr_procCall (List.Perm.swap _ _ _) rfl rfl rfl rfl rfl
    (rebind_singleton _ _ _) rebind_nil ?_
  dsimp only [ex8ServerDef, List.map, List.zip]
  refine mtr_forkSplitTensor (restOutU := []) (restInV := [])
    (inB₁ := []) (inB₂ := []) (outB₁ := []) (outB₂ := [])
    (List.Perm.swap _ _ _) (.refl _) rfl rfl rfl rfl rfl rfl
    (.refl _) (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) rfl rfl ?_
  simp only [redirectEdges_nil, List.map]
  refine mtr_procCall (.refl _) rfl rfl rfl rfl rfl rebind_nil (rebind_singleton _ _ _) ?_
  dsimp only [ex8Client1Def, List.map, List.zip]
  refine mtr_procCall (List.Perm.swap _ _ _) rfl rfl rfl rfl rfl
    rebind_nil (rebind_singleton _ _ _) ?_
  dsimp only [ex8Client2Def, List.map, List.zip]
  exact .refl

/-- **Controlled Non-Determinism Witness (`arXiv:2605.09491` §5, `ex:nondetserver`,
`main.tex:503–520`)**: from the exact same reachable state `ex8RaceState`, BOTH `ch1` winning
(echoing `"m1"` before `"m2"`) and `ch2` winning (echoing `"m2"` before `"m1"`) are valid
terminating `Cslib.LTS.MTr` executions with distinct traces. -/
theorem ex8_race_both_winners :
    ∃ net₁ net₂,
      (camplLTS ex8Prog).MTr ex8RaceState
        [ .raceSelect 1 "ch1"
        , .procCall 1 "server_deterministic"
        , .comm 1 (Val.ofString "m1")
        , .comm 1 (Val.ofString "m1")
        , .closeChan 1
        , .comm 2 (Val.ofString "m2")
        , .comm 2 (Val.ofString "m2")
        , .closeChan 2 ] net₁ ∧
      net₁.IsHalted ∧
      (camplLTS ex8Prog).MTr ex8RaceState
        [ .raceSelect 1 "ch2"
        , .procCall 1 "server_deterministic"
        , .comm 2 (Val.ofString "m2")
        , .comm 2 (Val.ofString "m2")
        , .closeChan 2
        , .comm 1 (Val.ofString "m1")
        , .comm 1 (Val.ofString "m1")
        , .closeChan 1 ] net₂ ∧
      net₂.IsHalted := by
  refine ⟨{ procs := [], chans := [], nextPid := 3, nextCid := 3 },
    { procs := [], chans := [], nextPid := 3, nextCid := 3 }, ?_, ⟨rfl, rfl⟩, ?_, ⟨rfl, rfl⟩⟩
  · -- Branch 1: `ch1` wins the race
    refine mtr_racePut
      (List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _)))
      (.refl _) rfl rfl rfl rfl (List.mem_cons_self ..) (List.mem_cons_self ..)
      rfl rfl (List.mem_cons_self ..) ?_
    refine mtr_procCall (List.Perm.swap _ _ _) rfl rfl rfl rfl rfl
      (rebind_pair _ _ _ _ _ _) rebind_nil ?_
    dsimp only [ex8ServerDetDef, List.map, List.zip]
    refine mtr_commPut (List.Perm.swap _ _ _) (.refl _) rfl rfl rfl rfl
      (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
      (evalExpr_ofString ex8Prog [] "m1") ?_
    refine mtr_commGet (.refl _) (.refl _) rfl rfl rfl rfl
      (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
      (by simp only [evalExpr_eVar, assocLookup_cons_self]) ?_
    refine mtr_closeTopBot (restOutU := []) (restInV := [("loser", 2)])
      (optKU := none) (optKV := some (.get "loser" "msg"
        (.put "loser" (.eVar "msg") (.halt "loser"))))
      (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
      (fun _ ↦ ⟨rfl, rfl⟩) (by decide) ?_
    dsimp only [List.append]
    refine mtr_commPut (List.Perm.swap _ _ _) (.refl _) rfl rfl rfl rfl
      (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
      (evalExpr_ofString ex8Prog [] "m2") ?_
    refine mtr_commGet (.refl _) (.refl _) rfl rfl rfl rfl
      (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
      (by simp only [evalExpr_eVar, assocLookup_cons_self]) ?_
    refine mtr_closeTopBot (restOutU := []) (restInV := [])
      (optKU := none) (optKV := none)
      (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
      (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) ?_
    exact .refl
  · -- Branch 2: `ch2` wins the race
    refine mtr_racePut
      (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _)
      rfl rfl rfl rfl (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rfl rfl (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_
    refine mtr_procCall (List.Perm.swap _ _ _) rfl rfl rfl rfl rfl
      (rebind_pair_swap _ _ _ _ _ _) rebind_nil ?_
    dsimp only [ex8ServerDetDef, List.map, List.zip]
    refine mtr_commPut (List.Perm.swap _ _ _) (.refl _) rfl rfl rfl rfl
      (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
      (evalExpr_ofString ex8Prog [] "m2") ?_
    refine mtr_commGet (.refl _) (.refl _) rfl rfl rfl rfl
      (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
      (by simp only [evalExpr_eVar, assocLookup_cons_self]) ?_
    refine mtr_closeTopBot (restOutU := []) (restInV := [("loser", 1)])
      (optKU := none) (optKV := some (.get "loser" "msg"
        (.put "loser" (.eVar "msg") (.halt "loser"))))
      (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
      (fun _ ↦ ⟨rfl, rfl⟩) (by decide) ?_
    dsimp only [List.append]
    refine mtr_commPut (List.Perm.swap _ _ _) (.refl _) rfl rfl rfl rfl
      (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
      (evalExpr_ofString ex8Prog [] "m1") ?_
    refine mtr_commGet (.refl _) (.refl _) rfl rfl rfl rfl
      (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
      (by simp only [evalExpr_eVar, assocLookup_cons_self]) ?_
    refine mtr_closeTopBot (restOutU := []) (restInV := [])
      (optKU := none) (optKV := none)
      (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
      (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) ?_
    exact .refl

/-!
## Example 9: Higher-Order Message Passing (`ex:hoprocs`, `main.tex:580–596`)
-/

/-- Sequential higher-order type `Store(| Console =>)` (`main.tex:581`). -/
@[expose]
def storeHelloTy : SeqType :=
  .store [] [.console] []

/-- Channel type `Put(Store(| Console =>) | TopBot)` (`main.tex:581`). -/
@[expose]
def ex9HoChanTy : ChanType :=
  .put storeHelloTy .topBot

/-- `ho_sender :: | => Put(Store(| Console =>) | TopBot)` (`main.tex:581–585`). -/
@[expose]
def ex9HoSenderDef : ProcDef :=
  { name := "ho_sender"
    sig := { vars := [], ins := [], outs := [("ch", ex9HoChanTy)] }
    body := .put "ch" (.eStoreNamed "helloworld") (.halt "ch") }

/-- `ho_receiver :: | Put(Store(| Console =>) | TopBot), Console =>` (`main.tex:587–595`). -/
@[expose]
def ex9HoReceiverDef : ProcDef :=
  { name := "ho_receiver"
    sig := { vars := [], ins := [("ch", ex9HoChanTy), ("console", .console)], outs := [] }
    body :=
      .get "ch" "stored_process"
        (.close "ch"
          (.hput "console" "ConsolePut"
            (.put "console" (Expr.ofString "Server says: Running the stored process")
              (.use (.eVar "stored_process") [] ["console"] [])))) }

/-- Complete program for Example 9 (`ex:hoprocs`, `main.tex:580–596`). -/
@[expose]
def ex9Prog : Program :=
  { protos := standardProtoEnv
    procs := [ex1HelloWorldDef, ex9HoSenderDef, ex9HoReceiverDef, consoleServiceDef] }

/-- Closed `run` body plugging `consoleService`, `ho_sender`, and `ho_receiver`. -/
@[expose]
def ex9RunBody : Proc :=
  .plug "console" .console [] [] (.call "consoleService" [] [] ["console"])
    [] []
    (.plug "ch" ex9HoChanTy [] [] (.call "ho_sender" [] [] ["ch"])
      ["console"] [] (.call "ho_receiver" [] ["ch", "console"] []))

/-- Example 9 program is well-typed (`ProgWellTyped ex9Prog`). -/
theorem ex9_progWellTyped : ProgWellTyped ex9Prog := by
  intro d hd
  simp only [ex9Prog, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact ex1HelloWorldDef_wellTyped rfl
  · refine ⟨by decide, by decide, by decide, by simp [ex9HoSenderDef, List.Disjoint], ?_⟩
    exact .putOut (.refl _) (.eStoreNamed (d := ex1HelloWorldDef) rfl) (.haltOut rfl rfl)
  · refine ⟨by decide, by decide, by decide, by simp [ex9HoReceiverDef, List.Disjoint], ?_⟩
    refine .getIn (.refl _) (.closeIn (.refl _) ?_)
    refine .hputCoproto (rest := []) (name := "Console") (a := .unit) (h := "ConsolePut")
      (nextTy := .get .string .console) (.refl _) rfl ?_
    refine .putIn (.refl _)
      (exprHasType_ofString ex9Prog [("stored_process", storeHelloTy)]
        "Server says: Running the stored process") ?_
    exact .use (.eVar rfl) .nil rfl rfl (.refl _) (.refl _)
  · exact consoleServiceDef_wellTyped rfl rfl

/-- Example 9 `run` body is well-typed. -/
theorem ex9_run_hasType : HasType ex9Prog [] [] [] ex9RunBody := by
  refine .plug (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.call (fname := "consoleService") (d := consoleServiceDef) rfl .nil rfl rfl (.refl _)
      (.refl _)) ?_
  refine .plug (Δin₁ := []) (Δin₂ := [("console", .console)]) (Δout₁ := []) (Δout₂ := [])
    (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.call (fname := "ho_sender") (d := ex9HoSenderDef) rfl .nil rfl rfl (.refl _) (.refl _))
    (.call (fname := "ho_receiver") (d := ex9HoReceiverDef) rfl .nil rfl rfl (.refl _) (.refl _))

/-- Example 9 executes end-to-end: `ho_sender` sends `vProc` (`helloworld`), `ho_receiver` prints
`"Server says: Running the stored process"`, invokes `use(stored_process)`, prints
`"Hello World!"`, closes the console, and halts cleanly. -/
theorem ex9_terminating_trace :
    ∃ net',
      (camplLTS ex9Prog).MTr (initNetwork ex9RunBody)
        [ .plugSpawn 0
        , .plugSpawn 1
        , .procCall 0 "consoleService"
        , .procCall 1 "ho_sender"
        , .procCall 2 "ho_receiver"
        , .comm 1 (.vProc ex1HelloWorldDef.sig ex1HelloWorldDef.body)
        , .closeChan 1
        , .handle 0 "ConsolePut"
        , .comm 0 (Val.ofString "Server says: Running the stored process")
        , .procCall 0 "consoleService"
        , .useStored 2
        , .handle 0 "ConsolePut"
        , .comm 0 (Val.ofString "Hello World!")
        , .procCall 0 "consoleService"
        , .handle 0 "ConsoleClose"
        , .closeChan 0 ] net' ∧
      net'.IsHalted := by
  refine ⟨{ procs := [], chans := [], nextPid := 3, nextCid := 2 }, ?_, ⟨rfl, rfl⟩⟩
  refine mtr_init_plugSpawn ?_
  refine mtr_plugSpawn (inB₁ := []) (inB₂ := [("console", 0)]) (outB₁ := []) (outB₂ := [])
    (List.Perm.swap _ _ _) (.refl _) (.refl _) rfl rfl rfl rfl rfl rfl ?_
  simp only [redirectEdges_cons, redirectEdges_nil, List.map, List.contains, List.elem,
    beq_self_eq_true, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine mtr_procCall
    (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _))
    rfl rfl rfl rfl rfl rebind_nil (rebind_singleton _ _ _) ?_
  rw [consoleServiceDef_sig_vars, consoleServiceDef_body]; dsimp only [List.map, List.zip]
  refine mtr_procCall (List.Perm.swap _ _ _) rfl rfl rfl rfl rfl
    rebind_nil (rebind_singleton _ _ _) ?_
  dsimp only [ex9HoSenderDef, List.map, List.zip]
  refine mtr_procCall
    (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _))
    rfl rfl rfl rfl rfl (rebind_pair _ _ _ _ _ _) rebind_nil ?_
  dsimp only [ex9HoReceiverDef, List.map, List.zip]
  refine mtr_commPut (List.Perm.swap _ _ _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (by simp only [evalExpr_eStoreNamed, Option.map_eq_some_iff]
        exact ⟨ex1HelloWorldDef, rfl, rfl⟩) ?_
  refine mtr_closeTopBot (restOutU := []) (restInV := [("console", 0)])
    (optKU := none) (optKV := some (.hput "console" "ConsolePut"
      (.put "console" (Expr.ofString "Server says: Running the stored process")
        (.use (.eVar "stored_process") [] ["console"] []))))
    (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
    (fun _ ↦ ⟨rfl, rfl⟩) (by decide) ?_
  dsimp only [List.append]
  refine mtr_handleCoproto (List.Perm.swap _ _ _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl rfl rfl ?_
  refine mtr_commGet (.refl _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (evalExpr_ofString ex9Prog _ "Server says: Running the stored process") ?_
  refine mtr_procCall (.refl _) rfl rfl rfl rfl rfl rebind_nil (rebind_singleton _ _ _) ?_
  rw [consoleServiceDef_sig_vars, consoleServiceDef_body]; dsimp only [List.map, List.zip]
  refine mtr_useStored (sig := ex1HelloWorldDef.sig) (body := ex1HelloWorldDef.body)
    (List.Perm.swap _ _ _) rfl rfl
    (by simp only [evalExpr_eVar, assocLookup_cons_self]) rfl rfl
    (rebind_singleton _ _ _) rebind_nil ?_
  rw [ex1HelloWorldDef_sig_vars, ex1HelloWorldDef_body]; dsimp only [List.map, List.zip]
  refine mtr_handleCoproto (List.Perm.swap _ _ _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl rfl rfl ?_
  refine mtr_commGet (.refl _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (evalExpr_ofString ex9Prog [] "Hello World!") ?_
  refine mtr_procCall (.refl _) rfl rfl rfl rfl rfl rebind_nil (rebind_singleton _ _ _) ?_
  rw [consoleServiceDef_sig_vars, consoleServiceDef_body]; dsimp only [List.map, List.zip]
  refine mtr_handleCoproto (.refl _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl rfl rfl ?_
  exact mtr_closeTopBot_final (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _)
    rfl rfl rfl rfl

/-!
## Appendix E: `CoPassMessages` Coprotocol (`ex:coforward`, `ex:coforwardmsgs`, `main.tex:941–977`)
-/

/-- Coprotocol channel type `CoPassMessages([Char] | )` (`main.tex:954–956`). -/
@[expose]
def coPassStrTy : ChanType :=
  .coprotocol "CoPassMessages" .string

/-- Single-message coprotocol-style forwarder (`ex:coforward`, `main.tex:942–947`):
both `source` (`Put([Char] | TopBot)`) and `dest` (`Get([Char] | TopBot)`) are input channels. -/
@[expose]
def appECoforwardSingleDef : ProcDef :=
  { name := "coforward_single"
    sig := { vars := [], ins := [("source", putStrChanTy), ("dest", .get .string .topBot)],
             outs := [] }
    body :=
      .get "source" "msg"
        (.put "dest" (.eVar "msg")
          (.close "source"
            (.halt "dest"))) }

/-- Recursive coprotocol forwarder (`ex:coforwardmsgs`, `main.tex:963–976`):
`forward :: | PassMessages([Char] | ), CoPassMessages([Char] | ) =>`. Here both `source` and
`dest` have input polarity, so `forward( | source, dest => )` on line 971 is well-typed. -/
@[expose]
def appECoforwardMsgsDef : ProcDef :=
  { name := "coforward"
    sig := { vars := [], ins := [("source", passStrTy), ("dest", coPassStrTy)], outs := [] }
    body :=
      .hcase "source"
        [ ("SendMsg",
            .get "source" "msg"
              (.hput "dest" "CoSendMsg"
                (.put "dest" (.eVar "msg")
                  (.call "coforward" [] ["source", "dest"] []))))
        , ("CloseCh",
            .close "source"
              (.hput "dest" "CoCloseCh"
                (.halt "dest"))) ] }

/-- Recursive coprotocol receiver serving output channel `CoPassMessages([Char] | )`. -/
@[expose]
def appECoReceiverDef : ProcDef :=
  { name := "coreceiver"
    sig := { vars := [], ins := [], outs := [("dest", coPassStrTy)] }
    body :=
      .hcase "dest"
        [ ("CoSendMsg", .get "dest" "msg" (.call "coreceiver" [] [] ["dest"]))
        , ("CoCloseCh", .halt "dest") ] }

/-- Complete program for Appendix E (`ex:coforward` and `ex:coforwardmsgs`). -/
@[expose]
def appEProg : Program :=
  { protos := standardProtoEnv
    procs := [appECoforwardSingleDef, appECoforwardMsgsDef, appECoReceiverDef] }

/-- Closed `run` harness plugging a `PassMessages` sender, `coreceiver`, and `coforward`. -/
@[expose]
def appERunBody : Proc :=
  .plug "source" passStrTy [] []
    (.hput "source" "SendMsg"
      (.put "source" (Expr.ofString "co-msg")
        (.hput "source" "CloseCh" (.halt "source"))))
    [] []
    (.plug "dest" coPassStrTy [] [] (.call "coreceiver" [] [] ["dest"])
      ["source"] [] (.call "coforward" [] ["source", "dest"] []))

/-- Appendix E program (`coforward_single`, `coforward`, `coreceiver`) is well-typed. -/
theorem appE_progWellTyped : ProgWellTyped appEProg := by
  intro d hd
  simp only [appEProg, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · refine ⟨by decide, by decide, by decide, by simp [appECoforwardSingleDef, List.Disjoint], ?_⟩
    exact .getIn (.refl _) (.putIn (List.Perm.swap _ _ _) (.eVar rfl)
      (.closeIn (List.Perm.swap _ _ _) (.haltIn rfl rfl)))
  · refine ⟨by decide, by decide, by decide, by simp [appECoforwardMsgsDef, List.Disjoint], ?_⟩
    exact hasType_hcase_passMessages rfl
      (.getIn (.refl _) (.hputCoproto (rest := [("source", passStrTy)]) (List.Perm.swap _ _ _) rfl
        (.putIn (.refl _) (.eVar rfl)
          (.call (fname := "coforward") (d := appECoforwardMsgsDef) rfl .nil rfl rfl
            (List.Perm.swap _ _ _) (.refl _)))))
      (.closeIn (.refl _) (.hputCoproto (rest := []) (.refl _) rfl (.haltIn rfl rfl)))
  · refine ⟨by decide, by decide, by decide, by simp [appECoReceiverDef, List.Disjoint], ?_⟩
    refine .hcaseCoproto (rest := []) (name := "CoPassMessages") (a := .string)
      (pbs := [("CoSendMsg", .get .string coPassStrTy), ("CoCloseCh", .topBot)])
      (.refl _) rfl ?_ ?_
    · intro h nextTy hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2
      · cases h1; rfl
      · cases h2; rfl
    · intro h nextTy body hmem hbr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2
      · cases h1
        have hb : body = _ := Option.some.inj hbr.symm; subst hb
        exact .getOut (.refl _)
          (.call (fname := "coreceiver") (d := appECoReceiverDef) rfl .nil rfl rfl
            (.refl _) (.refl _))
      · cases h2
        have hb : body = _ := Option.some.inj hbr.symm; subst hb
        exact .haltOut rfl rfl

/-- Appendix E harness is well-typed. -/
theorem appE_run_hasType : HasType appEProg [] [] [] appERunBody := by
  refine .plug (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.hputProto (rest := []) (.refl _) rfl
      (.putOut (.refl _) (exprHasType_ofString appEProg [] "co-msg")
        (.hputProto (rest := []) (.refl _) rfl (.haltOut rfl rfl)))) ?_
  refine .plug (Δin₁ := []) (Δin₂ := [("source", passStrTy)]) (Δout₁ := []) (Δout₂ := [])
    (.refl _) (.refl _) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (.call (fname := "coreceiver") (d := appECoReceiverDef) rfl .nil rfl rfl (.refl _) (.refl _))
    (.call (fname := "coforward") (d := appECoforwardMsgsDef) rfl .nil rfl rfl
      (List.Perm.swap _ _ _) (.refl _))

/-- Appendix E executes cleanly: `coforward` receives `SendMsg` + `"co-msg"` on `PassMessages`,
forwards `CoSendMsg` + `"co-msg"` on `CoPassMessages`, propagates `CloseCh` → `CoCloseCh`, and
halts cleanly. -/
theorem appE_terminating_trace :
    ∃ net',
      (camplLTS appEProg).MTr (initNetwork appERunBody)
        [ .plugSpawn 0
        , .plugSpawn 1
        , .procCall 1 "coreceiver"
        , .procCall 2 "coforward"
        , .handle 0 "SendMsg"
        , .comm 0 (Val.ofString "co-msg")
        , .handle 1 "CoSendMsg"
        , .comm 1 (Val.ofString "co-msg")
        , .procCall 1 "coreceiver"
        , .procCall 2 "coforward"
        , .handle 0 "CloseCh"
        , .closeChan 0
        , .handle 1 "CoCloseCh"
        , .closeChan 1 ] net' ∧
      net'.IsHalted := by
  refine ⟨{ procs := [], chans := [], nextPid := 3, nextCid := 2 }, ?_, ⟨rfl, rfl⟩⟩
  refine mtr_init_plugSpawn ?_
  refine mtr_plugSpawn (inB₁ := []) (inB₂ := [("source", 0)]) (outB₁ := []) (outB₂ := [])
    (List.Perm.swap _ _ _) (.refl _) (.refl _) rfl rfl rfl rfl rfl rfl ?_
  simp only [redirectEdges_cons, redirectEdges_nil, List.map, List.contains, List.elem,
    beq_self_eq_true, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine mtr_procCall (.refl _) rfl rfl rfl rfl rfl rebind_nil (rebind_singleton _ _ _) ?_
  dsimp only [appECoReceiverDef, List.map, List.zip]
  refine mtr_procCall (List.Perm.swap _ _ _) rfl rfl rfl rfl rfl
    (rebind_pair_swap _ _ _ _ _ _) rebind_nil ?_
  dsimp only [appECoforwardMsgsDef, List.map, List.zip]
  refine mtr_handleProto
    (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _))
    (List.Perm.swap _ _ _) rfl rfl rfl rfl (List.mem_cons_self ..) (List.mem_cons_self ..)
    rfl rfl rfl rfl ?_
  refine mtr_commPut (.refl _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl
    (evalExpr_ofString appEProg [] "co-msg") ?_
  refine mtr_handleCoproto
    (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _))
      (List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _))))
    (List.Perm.swap _ _ _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rfl rfl rfl rfl ?_
  refine mtr_commGet (.refl _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl rfl
    (by simp only [evalExpr_eVar, assocLookup_cons_self]) ?_
  refine mtr_procCall (.refl _) rfl rfl rfl rfl rfl rebind_nil (rebind_singleton _ _ _) ?_
  dsimp only [appECoReceiverDef, List.map, List.zip]
  refine mtr_procCall (List.Perm.swap _ _ _) rfl rfl rfl rfl rfl
    (rebind_pair _ _ _ _ _ _) rebind_nil ?_
  dsimp only [appECoforwardMsgsDef, List.map, List.zip]
  refine mtr_handleProto
    (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _))
    (List.Perm.swap _ _ _) rfl rfl rfl rfl (List.mem_cons_self ..) (List.mem_cons_self ..)
    rfl rfl rfl rfl ?_
  refine mtr_closeTopBot (restOutU := []) (restInV := [("dest", 1)])
    (optKU := none) (optKV := some (.hput "dest" "CoCloseCh" (.halt "dest")))
    (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _) rfl rfl
    (fun _ ↦ ⟨rfl, rfl⟩) (by decide) ?_
  dsimp only [List.append]
  refine mtr_handleCoproto (List.Perm.swap _ _ _) (.refl _) rfl rfl rfl rfl
    (List.mem_cons_self ..) (List.mem_cons_self ..) rfl rfl rfl rfl ?_
  exact mtr_closeTopBot_final (.refl _) (.refl _) rfl rfl rfl rfl (.refl _) (.refl _)
    rfl rfl rfl rfl

end Papers.arxiv_2605_09491
