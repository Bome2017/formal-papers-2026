module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Böhler, Simon Daniel, David Richter,
   Pascal Weisenburger, Mira Mezini, "Mechanizing Choreographic Programs and Hoare Logic with
   State Transformers", arXiv:2608.16346, https://arxiv.org/abs/2608.16346. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16346.Defs
import Papers.arxiv_2608_16346.Confluence
import Papers.arxiv_2608_16346.Hoare
import Papers.arxiv_2608_16346.Interpreter
import Papers.arxiv_2608_16346.Projection

/-!
# Paper Examples and Non-Degenerate Domain Witnesses

Concrete multi-role protocols and verification examples from *Mechanizing Choreographic
Programs and Hoare Logic with State Transformers* (`arXiv:2608.16346`), serving both as
faithful formalizations of the paper's examples (including Figure 8, `fig:hoare-ex`) and as
non-degenerate joint-hypothesis witnesses for the main theorems.

## Main definitions

- `Papers.arxiv_2608_16346.AddRole`, `Papers.arxiv_2608_16346.addSig`,
  `Papers.arxiv_2608_16346.addChor`: The three-role addition protocol of Figure 8
  (`fig:hoare-ex`, Section 3.8).
- `Papers.arxiv_2608_16346.TwoRole`, `Papers.arxiv_2608_16346.protocolSig`,
  `Papers.arxiv_2608_16346.bcastGuessChor`: Two-role signature with heterogeneous local
  states, role-dependent methods, broadcasting, and recursive procedures (Sections 2.1–2.3).

## Main results

- `Papers.arxiv_2608_16346.addChor_hoare`: Hoare-logic verification of the Figure 8
  addition protocol (`fig:hoare-ex`).
- `Papers.arxiv_2608_16346.bcastGuessChor_interp_true`: Interpreter evaluation and
  operational-semantics reachability for the broadcast guess-the-secret protocol.
- `Papers.arxiv_2608_16346.concurrent_diamond_witness`: Non-degenerate witness of the
  diamond property and deadlock freedom with heterogeneous role-dependent methods.
-/

public section

namespace Papers.arxiv_2608_16346

/-! ### Figure 8 (`fig:hoare-ex`): Addition protocol verified in Hoare logic -/

/-- Three distinct roles `p`, `q`, `r` for the Figure 8 addition protocol (`fig:hoare-ex`). -/
inductive AddRole : Type
  /-- First sender role `p`. -/
  | p
  /-- Second sender role `q`. -/
  | q
  /-- Accumulator role `r`. -/
  | r
  deriving DecidableEq, Inhabited

/-- Signature for the Figure 8 addition protocol: each of the three roles stores a natural
number, with no local methods or procedures. -/
abbrev addSig : Sig.{0} where
  Role := AddRole
  inhRole := inferInstance
  decRole := inferInstance
  LState := fun _ ↦ ℕ
  Method := fun _ ↦ PEmpty
  Func := PEmpty
  I := fun _ e ↦ PEmpty.elim e

/-- Empty procedure environment for `addSig`. -/
@[expose]
def addProcEnv : ProcEnv addSig :=
  fun f ↦ PEmpty.elim f

/-- The Figure 8 addition choreography: `p` sends its state to `r` (which adds it), then `q`
sends its state to `r` (which adds it) (`fig:hoare-ex`, Section 3.8). -/
@[expose]
def addChor : Chor addSig :=
  .com .p .r (by decide) (fun n ↦ n) (fun s n ↦ s + n) <|
  .com .q .r (by decide) (fun n ↦ n) (fun s n ↦ s + n) <|
  .done

/-- Verification of the Figure 8 addition protocol in Hoare logic (`fig:hoare-ex`):
if `r`'s initial state is `0`, then upon termination `r`'s state equals the sum of `p`'s and
`q`'s states. -/
theorem addChor_hoare :
    HoareTriple addProcEnv (fun g ↦ g .r = 0) addChor (fun g ↦ g .r = g .p + g .q) := by
  have hdone :
      HoareTriple addProcEnv (fun g ↦ g .r = g .p + g .q) (.done : Chor addSig)
        (fun g ↦ g .r = g .p + g .q) :=
    hoare_done _
  have hstep2 :
      HoareTriple addProcEnv (fun g ↦ g .r = g .p)
        (.com .q .r (by decide) (fun n ↦ n) (fun s n ↦ s + n) .done)
        (fun g ↦ g .r = g .p + g .q) := by
    refine hoare_conseq
      (hoare_com AddRole.q AddRole.r (by decide) (fun n ↦ n) (fun s n ↦ s + n) hdone) ?_
      (fun _ h ↦ h)
    intro g hgr
    have hpr : AddRole.p ≠ .r := by decide
    have hqr : AddRole.q ≠ .r := by decide
    simp [hpr, hqr, hgr]
  refine hoare_conseq
    (hoare_com AddRole.p AddRole.r (by decide) (fun n ↦ n) (fun s n ↦ s + n) hstep2) ?_
    (fun _ h ↦ h)
  intro g hgr
  have hpr : AddRole.p ≠ .r := by decide
  simp [hpr, hgr]

/-! ### Sections 2.1–2.3: Heterogeneous roles, role-dependent methods, broadcast & calls -/

/-- Two distinct participants `alice` and `bob` (Sections 2.1–2.3). -/
inductive TwoRole : Type
  /-- Participant Alice. -/
  | alice
  /-- Participant Bob. -/
  | bob
  deriving DecidableEq, Inhabited

/-- Role-specific methods available only to Bob. -/
inductive BobMethod : Type
  /-- Add `k` to Bob's counter. -/
  | add (k : ℕ)

/-- Role-specific methods available only to Alice. -/
inductive AliceMethod : Type
  /-- Set Alice's boolean flag. -/
  | setFlag (b : Bool)

/-- Procedure identifier for the two-role example signature. -/
inductive ExampleFunc : Type
  /-- One-step synchronization procedure. -/
  | sync

/-- Local state family for `protocolSig` (`Bool` at Alice, `ℕ` at Bob). -/
abbrev protocolLState : TwoRole → Type
  | .alice => Bool
  | .bob => ℕ

/-- Local method family for `protocolSig`. -/
abbrev protocolMethod : TwoRole → Type
  | .alice => AliceMethod
  | .bob => BobMethod

/-- Method interpretation for `protocolSig`. -/
@[expose]
def protocolInterp : (p : TwoRole) → protocolMethod p → protocolLState p → protocolLState p
  | .alice, .setFlag b, _ => b
  | .bob, .add k, n => n + k

/-- A two-role signature with genuinely heterogeneous local states (`Bool` at Alice, `ℕ` at
Bob) and distinct role-dependent method types at each role. -/
abbrev protocolSig : Sig.{0} where
  Role := TwoRole
  inhRole := inferInstance
  decRole := inferInstance
  LState := protocolLState
  Method := protocolMethod
  Func := ExampleFunc
  I := protocolInterp

/-- Procedure environment for `protocolSig` where `sync` has Bob send `n == secret` to
Alice. -/
@[expose]
def protocolEnv (secret : ℕ) : ProcEnv protocolSig
  | .sync =>
    .com .bob .alice (by decide) (fun n ↦ decide (n = secret)) (fun _ b ↦ b) .done

/-- Broadcast guess-the-secret choreography (Section 2.2): Alice sends `guess` to Bob, Bob
broadcasts whether `guess = secret`, and on `true` calls `sync` (updating Alice's state to
`true`). -/
@[expose]
def bcastGuessChor (guess secret : ℕ) : Chor protocolSig :=
  .com .alice .bob (by decide) (fun _ ↦ guess) (fun _ g ↦ g) <|
  .bcast .bob (fun n ↦ decide (n = secret)) fun
    | true => .call .sync .done
    | false => .done

/-- Initial global state for `protocolSig`. -/
@[expose]
def protocolInitState : GState protocolSig
  | .alice => false
  | .bob => 0

/-- Final global state when Alice guesses Bob's secret `s`. -/
@[expose]
def protocolWinState (s : ℕ) : GState protocolSig
  | .alice => true
  | .bob => s

/-- Evaluating `bcastGuessChor 7 7` with fuel `5` yields `protocolWinState 7`, which is
reachable in the choreography operational semantics via `interp_sound`. -/
theorem bcastGuessChor_interp_true :
    ∃ g', (bcastGuessChor 7 7).interp (protocolEnv 7) protocolInitState 5 = some g' ∧
      g' .alice = true ∧ g' .bob = 7 ∧
      ChorStepStar (protocolEnv 7) (bcastGuessChor 7 7) protocolInitState .done g' := by
  have heq :
      ((protocolInitState.update .bob 7).update .alice true) = protocolWinState 7 := by
    funext r
    cases r <;> rfl
  have hval :
      (bcastGuessChor 7 7).interp (protocolEnv 7) protocolInitState 5 =
        some (protocolWinState 7) := by
    rw [bcastGuessChor, Chor.interp_com_succ, Chor.interp_bcast_succ]
    simp only [GState.update_self, decide_true, Chor.interp_call_succ]
    rw [protocolEnv, Chor.interp_com_succ, Chor.interp_done_succ]
    simp only [GState.update_self, decide_true]
    change Chor.interp (protocolEnv 7)
      ((protocolInitState.update .bob 7).update .alice true) .done 2 =
      some (protocolWinState 7)
    rw [Chor.interp_done_succ, heq]
  exact ⟨protocolWinState 7, hval, rfl, rfl, interp_sound hval⟩

/-- Concurrent choreography with disjoint local methods at Alice and Bob: witnesses the
diamond property, completeness, soundness, and deadlock freedom simultaneously. -/
@[expose]
def concurrentMethodsChor : Chor protocolSig :=
  .run .alice (.setFlag true) <|
  .run .bob (.add 5) <|
  .done

/-- Joint non-vacuity witness exercising `chorStep_diamond`, `completeness`, `soundness`,
and `deadlock_freedom` on `concurrentMethodsChor` with two distinct execution orders. -/
theorem concurrent_diamond_witness :
    (∃ c₁ g₁ c₂ g₂ c₃ g₃,
      ChorStep (protocolEnv 5) concurrentMethodsChor protocolInitState (.run .alice) c₁ g₁ ∧
      ChorStep (protocolEnv 5) concurrentMethodsChor protocolInitState (.run .bob) c₂ g₂ ∧
      ChorStep (protocolEnv 5) c₁ g₁ (.run .bob) c₃ g₃ ∧
      ChorStep (protocolEnv 5) c₂ g₂ (.run .alice) c₃ g₃ ∧
      g₃ .alice = true ∧ g₃ .bob = 5) ∧
    (∃ n g', NetStepStar (protocolEnv 5) concurrentMethodsChor.proj protocolInitState n g' ∧
      ((∀ p, n p = .done) ∨
        ∃ (c' : Chor protocolSig) (l : Label protocolSig) (g'' : GState protocolSig),
          NetStep (protocolEnv 5) n g' l c'.proj g'')) := by
  have h₁ : ChorStep (protocolEnv 5) concurrentMethodsChor protocolInitState (.run .alice)
      (.run .bob (.add 5) .done) (protocolInitState.update .alice true) :=
    ChorStep.crun rfl
  have hdisj : (Label.run (sig := protocolSig) .alice).disjoint (.run .bob) := by
    rw [Label.disjoint_run_run]
    decide
  have h₂ : ChorStep (protocolEnv 5) concurrentMethodsChor protocolInitState (.run .bob)
      (.run .alice (.setFlag true) .done) (protocolInitState.update .bob 5) :=
    ChorStep.cdelayRun hdisj (ChorStep.crun rfl)
  have hne : (Label.run (sig := protocolSig) .alice) ≠ .run .bob := by
    intro h
    cases h
  rcases chorStep_diamond h₁ h₂ hne with ⟨c₃, g₃, h₁₃, h₂₃⟩
  have hg₃ : c₃ = .done ∧ g₃ = (protocolInitState.update .alice true).update .bob 5 := by
    cases h₁₃ with
    | crun hg => exact ⟨rfl, hg⟩
    | cdelayRun _ hstep => exact False.elim hstep.not_done
  rcases hg₃ with ⟨rfl, rfl⟩
  have hnet₁ : NetStep (protocolEnv 5) concurrentMethodsChor.proj protocolInitState (.run .alice)
      (Chor.run (sig := protocolSig) TwoRole.bob (.add 5) .done).proj
      (protocolInitState.update .alice true) :=
    completeness h₁
  have hstar : NetStepStar (protocolEnv 5) concurrentMethodsChor.proj protocolInitState
      (Chor.run (sig := protocolSig) TwoRole.bob (.add 5) .done).proj
      (protocolInitState.update .alice true) :=
    Relation.ReflTransGen.single ⟨.run .alice, hnet₁⟩
  refine ⟨⟨_, _, _, _, .done, _, h₁, h₂, h₁₃, h₂₃, ?_, ?_⟩,
    ⟨_, _, hstar, deadlock_freedom hstar⟩⟩
  · have hab : TwoRole.alice ≠ .bob := by decide
    simp [hab]
  · simp

end Papers.arxiv_2608_16346
