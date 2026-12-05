module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Li, Andi Han, Dai Shi, Jiaojiao
   Jiang, Junbin Gao, "On Computational Hardness of Mistake-Bounded Language Generation: A
   Random-Oracle Query Separation", arXiv:2608.05029, https://arxiv.org/abs/2608.05029. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import Papers.arxiv_2608_05029.Separation

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import Mathlib.Data.Fintype.Card
import Mathlib.Probability.BorelCantelli

/-!
# Exponent Necessity (`arXiv:2608.05029`, Section C / `app:exponent-necessity`)

This module formalizes `prop:no-universal-exponent` from `arXiv:2608.05029`:

- Query-counting replay bridge (`replayRawQueries`, `stepOne_iterate_descOfMachine_rawQueries`,
  `run_interpret_runConfigFromCoins_tagged_count`, and
  `runHalting_descOfMachine_of_detOracleTime_query`) relating `IsOraclePPTOn` compilation to
  `UniformOracleGenerator` raw-query counts.
- Full-measure signature-uniqueness event `sigUniqueEvent` where
  `β ↦ (H(β, 1), H(β, 2), H(β, 3))` is pairwise distinct on `{0, 1}^λ` for all large `λ`
  (`oracleMeasure_sigUniqueEventually_eq_one`).
- Explicit polynomial-query deterministic uniform generator witness `expNecGenerator d` recovering
  the unique seed at round `τ_λ = min { t ≥ 3 : 3 * 2^λ + 1 ≤ (t + 1)^d }` and proving
  `no_universal_exponent` (`prop:no-universal-exponent`).
-/

public section

namespace Papers.arxiv_2608_05029

open MeasureTheory ProbabilityTheory Cslib Cslib.Probability
open Turing Turing.MultiTapeTM Turing.MultiTapePTM Turing.MultiTapePTM.Universal
open scoped ENNReal

/-! ### Query-counting replay bridge for compiled `MultiTapePTM`s -/

/-- Exact number of raw oracle `.query` instructions executed during deterministic replay of a
`MultiTapePTM` against `taggedBoolOracle H` and saved coins `cs`. -/
@[expose] def replayRawQueries {k states ops : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin ops)) (H : Oracle)
    {x : List Bool} : List Bool →
    MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x → ℕ
  | [], _ => 0
  | bit :: cs, cfg =>
    match cfg.tapes.state with
    | none => replayRawQueries machine H cs cfg
    | some q =>
      match machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | .step a sym mv => replayRawQueries machine H cs (cfg.step a sym mv)
      | .query ch next =>
        1 + replayRawQueries machine H cs
          (cfg.receive ch next (taggedBoolOracle H (cfg.channels ch).queryBuffer))

/-- Stateful word-oracle handler responding via `taggedBoolOracle H` while counting queries. -/
@[expose] noncomputable def oracleCountHandler (H : Oracle) {ops : ℕ} :
    Fin ops × List Bool → StateT ℕ PMF (List Bool) :=
  fun p c => PMF.pure (taggedBoolOracle H p.2, c + 1)

/-- Iterating `stepOne` on `descOfMachine machine` tracks `rawQueries` via `replayRawQueries`. -/
theorem stepOne_iterate_descOfMachine_rawQueries {k states ops : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin ops)) (H : Oracle)
    (coins : CoinTape) {x : List Bool} (n offset0 : ℕ)
    (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x)
    (qs : List OracleQuery) (rq : ℕ) :
    ((stepOne (descOfMachine machine) H coins)^[n]
        (ExecState.mk (d := descOfMachine machine) (x := x.map Bool.toNat)
          (simCfg cfg) offset0 qs rq)).rawQueries =
      rq + replayRawQueries machine H (List.ofFn fun i : Fin n => coins (offset0 + i.val)) cfg := by
  induction n generalizing offset0 cfg qs rq with
  | zero =>
    simp [replayRawQueries]
  | succ n ih =>
    rw [Function.iterate_succ_apply, List.ofFn_succ]
    have htail : (List.ofFn fun i : Fin n => coins (offset0 + i.succ.val)) =
        List.ofFn (fun i : Fin n => coins (offset0 + 1 + i.val)) := by
      congr 1; funext i; exact congrArg coins (by simp [Fin.val_succ]; omega)
    rw [htail]
    simp only [Fin.val_zero, add_zero]
    let st : ExecState (descOfMachine machine) (x.map Bool.toNat) :=
      ExecState.mk (d := descOfMachine machine) (x := x.map Bool.toNat)
        (simCfg cfg) offset0 qs rq
    cases hq : cfg.tapes.state with
    | none =>
      have hstNone : st.cfg.tapes.state = none := by simp [st, hq]
      change ((stepOne (descOfMachine machine) H coins)^[n]
        (stepOne (descOfMachine machine) H coins st)).rawQueries = _
      rw [stepOne_of_halted hstNone]
      simp only [replayRawQueries, hq]
      exact stepOne_iterate_descOfMachine_rawQueries_none_aux machine H coins n offset0 cfg qs rq
        hq
    | some q =>
      have hstSome : st.cfg.tapes.state = some (some q) := by simp [st, hq]
      have htrSim := descOfMachine_tr_some machine q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols (coins offset0)
      rw [← simCfg_inputSymbol cfg, ← simCfg_workTapeSymbols cfg,
        ← simCfg_answerSymbols cfg] at htrSim
      cases htr : machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols (coins offset0) with
      | step a sym mv =>
        rw [htr] at htrSim
        change ((stepOne (descOfMachine machine) H coins)^[n]
          (stepOne (descOfMachine machine) H coins st)).rawQueries = _
        rw [stepOne_some_step (descOfMachine machine) H coins st hstSome htrSim]
        rw [simCfg_step]
        simpa [st, replayRawQueries, hq, htr] using
          ih (offset0 + 1) (cfg.step a sym mv) qs rq
      | query ch next =>
        rw [htr] at htrSim
        have hbuf : ((simCfg cfg).channels ch).queryBuffer =
            (cfg.channels ch).queryBuffer.map Bool.toNat := rfl
        cases hdec : decodeOracleQueryBits? (cfg.channels ch).queryBuffer with
        | some oq =>
          have hdec' : decodeOracleQuery? (st.cfg.channels ch).queryBuffer = some oq := by
            change decodeOracleQuery? ((simCfg cfg).channels ch).queryBuffer = some oq
            rw [hbuf, decodeOracleQuery?_map_toNat, hdec]
          change ((stepOne (descOfMachine machine) H coins)^[n]
            (stepOne (descOfMachine machine) H coins st)).rawQueries = _
          rw [stepOne_some_query_some (descOfMachine machine) H coins st hstSome htrSim hdec']
          have hrep : encodeOracleReply (H oq) =
              (taggedBoolOracle H (cfg.channels ch).queryBuffer).map Bool.toNat := by
            rw [encodeOracleReply_eq, taggedBoolOracle_of_some H hdec]
          rw [hrep, simCfg_receive]
          have hrec := ih (offset0 + 1)
            (cfg.receive ch next (taggedBoolOracle H (cfg.channels ch).queryBuffer))
            (qs ++ [oq]) (rq + 1)
          simp only [replayRawQueries, hq, htr]
          change ((stepOne (descOfMachine machine) H coins)^[n] _).rawQueries = _
          dsimp only [st]
          omega
        | none =>
          have hdec' : decodeOracleQuery? (st.cfg.channels ch).queryBuffer = none := by
            change decodeOracleQuery? ((simCfg cfg).channels ch).queryBuffer = none
            rw [hbuf, decodeOracleQuery?_map_toNat, hdec]
          change ((stepOne (descOfMachine machine) H coins)^[n]
            (stepOne (descOfMachine machine) H coins st)).rawQueries = _
          rw [stepOne_some_query_none (descOfMachine machine) H coins st hstSome htrSim hdec']
          have hrep : ([] : List ℕ) =
              (taggedBoolOracle H (cfg.channels ch).queryBuffer).map Bool.toNat := by
            rw [taggedBoolOracle_of_none H hdec, List.map_nil]
          rw [hrep, simCfg_receive]
          have hrec := ih (offset0 + 1)
            (cfg.receive ch next (taggedBoolOracle H (cfg.channels ch).queryBuffer))
            qs (rq + 1)
          simp only [replayRawQueries, hq, htr]
          change ((stepOne (descOfMachine machine) H coins)^[n] _).rawQueries = _
          dsimp only [st]
          omega
where
  stepOne_iterate_descOfMachine_rawQueries_none_aux {k states ops : ℕ}
      (machine : MultiTapePTM k Bool (Fin states) (Fin ops)) (H : Oracle)
      (coins : CoinTape) {x : List Bool} (n offset0 : ℕ)
      (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x)
      (qs : List OracleQuery) (rq : ℕ) (hq : cfg.tapes.state = none) :
      ((stepOne (descOfMachine machine) H coins)^[n]
          (ExecState.mk (d := descOfMachine machine) (x := x.map Bool.toNat)
            (simCfg cfg) offset0 qs rq)).rawQueries =
        rq + replayRawQueries machine H
          (List.ofFn fun i : Fin n => coins (offset0 + 1 + i.val)) cfg := by
    have hnone1 : (ExecState.mk (d := descOfMachine machine) (x := x.map Bool.toNat)
        (simCfg cfg) offset0 qs rq).cfg.tapes.state = none := by
      simp [hq]
    rw [stepOne_iterate_of_halted hnone1 n]
    clear hnone1
    suffices hrep : ∀ cs : List Bool, replayRawQueries machine H cs cfg = 0 by
      simp [hrep]
    intro cs
    induction cs with
    | nil => rfl
    | cons _ _ ihcs => simp [replayRawQueries, hq, ihcs]

/-- Connecting `replayWithOracle` and `replayRawQueries` to `runConfigFromCoins` interpreted
against `oracleCountHandler H`. -/
theorem run_interpret_runConfigFromCoins_tagged_count {k states ops : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin ops)) (H : Oracle)
    {x : List Bool} (cs : List Bool)
    (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x) (c0 : ℕ) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (oracleCountHandler H (ops := ops)))
      (machine.runConfigFromCoins
        (fun op word => ProbOracleComp.query (spec := fun _ : Fin ops × List Bool => List Bool)
          (op, word))
        cs cfg)).run c0 =
      PMF.pure (replayWithOracle machine H cs cfg, c0 + replayRawQueries machine H cs cfg) := by
  let oracle := oracleCountHandler H (ops := ops)
  induction cs generalizing cfg c0 with
  | nil =>
    simp [MultiTapePTM.runConfigFromCoins_nil, replayRawQueries, OracleComp.interpret_pure,
      StateT.run_pure]
  | cons bit cs ih =>
    rw [MultiTapePTM.runConfigFromCoins_cons, OracleComp.interpret_bind, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind]
    have hstep : (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle)
        (machine.runConfigFrom (pure bit)
          (fun op word => ProbOracleComp.query (spec := fun _ : Fin ops × List Bool => List Bool)
            (op, word)) 1 cfg)).run c0 =
        PMF.pure (
          match cfg.tapes.state with
          | none => (cfg, c0)
          | some q =>
            match machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
                cfg.answerSymbols bit with
            | .step a sym mv => (cfg.step a sym mv, c0)
            | .query ch next =>
              (cfg.receive ch next (taggedBoolOracle H (cfg.channels ch).queryBuffer),
                c0 + 1)) := by
      cases hs : cfg.tapes.state with
      | none =>
        simp [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hs]
      | some q =>
        simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hs, bind_map_left,
          pure_bind]
        cases htr : machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols bit with
        | step a sym mv =>
          simp [OracleComp.interpret_pure, StateT.run_pure]
        | query ch next =>
          change (ProbOracleComp.runWith oracle
            (ProbOracleComp.query (spec := fun _ : Fin ops × List Bool => List Bool)
              (ch, (cfg.channels ch).queryBuffer) >>=
                fun answer => pure (cfg.receive ch next answer)) c0) = _
          simp [ProbOracleComp.runWith_query, oracle, oracleCountHandler]
    rw [hstep, PMF.pure_bind]
    cases hs : cfg.tapes.state with
    | none =>
      simpa [replayRawQueries, hs] using ih cfg c0
    | some q =>
      dsimp only
      cases htr : machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step a sym mv =>
        rw [replayWithOracle_cons_step _ _ _ _ _ hs htr]
        simpa [replayRawQueries, hs, htr] using ih (cfg.step a sym mv) c0
      | query ch next =>
        rw [replayWithOracle_cons_query _ _ _ _ _ hs htr]
        have hrec := ih (cfg.receive ch next (taggedBoolOracle H (cfg.channels ch).queryBuffer))
          (c0 + 1)
        simpa [replayRawQueries, hs, htr, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hrec

private theorem runHalting_descOfMachine_of_detOracleTime_query {k states : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin 1)) (H : Oracle)
    (x outWord : List Bool) (time qCount : ℕ)
    (prog : WordOracleComp (Fin 1) (List Bool))
    (hlaw : ∀ (State : Type) (oracle : Fin 1 × List Bool → StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle prog s =
      ProbOracleComp.runWith oracle (machine.runOracle time x) s)
    (hhalt : ∀ (State : Type) (oracle : Fin 1 × List Bool → StateT State PMF (List Bool)) s,
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machine.runOracleConfigFrom time (machine.initialConfig x)) s).support,
        final.1.tapes.state = none)
    (hprog : ProbOracleComp.runWith (oracleCountHandler H (ops := 1)) prog 0 =
      PMF.pure (outWord, qCount))
    (coins : CoinTape) (offset0 : ℕ) :
    HaltsOn (descOfMachine machine) H coins (x.map Bool.toNat) offset0 ∧
      ((runHalting (descOfMachine machine) H coins (x.map Bool.toNat)
        offset0).cfg.tapes.output.map (· != 0)) = outWord ∧
      (runHalting (descOfMachine machine) H coins (x.map Bool.toNat)
        offset0).rawQueries = qCount := by
  let oracle := oracleCountHandler H (ops := 1)
  let cs : List Bool := List.ofFn fun i : Fin time => coins (offset0 + i.val)
  have hmemUnif : cs ∈ (Cslib.BitString.uniformList time).support :=
    Cslib.BitString.mem_support_uniformList_iff.mpr List.length_ofFn
  let oracleSum := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle
  have hcoin : ∀ s : ℕ,
      (OracleComp.interpret oracleSum (ProbOracleComp.sample (ProbComp.uniform Bool))).run s =
        (Cslib.Probability.PMF.uniformOfFintype Bool).map (fun bit => (bit, s)) := fun s => by
    have h := MultiTapePTM.run_interpret_sample_uniform_bool oracle s
    rwa [ProbOracleComp.runWith_eq_run_interpret] at h
  have heqCoins := MultiTapePTM.run_interpret_runConfigFrom_eq_coins machine
    (ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word => ProbOracleComp.query (spec := fun _ : Fin 1 × List Bool => List Bool)
      (op, word))
    oracleSum hcoin time (machine.initialConfig x) 0
  have hrunEq : ProbOracleComp.runWith oracle (machine.runOracleConfigFrom time
      (machine.initialConfig x)) 0 =
      (Cslib.BitString.uniformList time).bind
        (fun l => PMF.pure (replayWithOracle machine H l (machine.initialConfig x),
          replayRawQueries machine H l (machine.initialConfig x))) := by
    rw [ProbOracleComp.runWith_eq_run_interpret]
    change (OracleComp.interpret oracleSum
      (machine.runConfigFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op word => ProbOracleComp.query (spec := fun _ : Fin 1 × List Bool => List Bool)
          (op, word))
        time (machine.initialConfig x))).run 0 = _
    rw [heqCoins]
    congr 1; funext l
    simpa using run_interpret_runConfigFromCoins_tagged_count machine H l
      (machine.initialConfig x) 0
  let finalCfg := replayWithOracle machine H cs (machine.initialConfig x)
  let rawQ := replayRawQueries machine H cs (machine.initialConfig x)
  have hmemRun : (finalCfg, rawQ) ∈
      (ProbOracleComp.runWith oracle (machine.runOracleConfigFrom time
        (machine.initialConfig x)) 0).support := by
    rw [hrunEq, PMF.mem_support_bind_iff]
    exact ⟨cs, hmemUnif, by simp [finalCfg, rawQ]⟩
  have hhaltFinal : finalCfg.tapes.state = none := hhalt ℕ oracle 0 (finalCfg, rawQ) hmemRun
  have hmemOut : (finalCfg.tapes.output, rawQ) ∈
      (ProbOracleComp.runWith oracle (machine.runOracle time x) 0).support := by
    rw [runOracle_eq_map, ProbOracleComp.runWith_map, PMF.mem_support_map_iff]
    exact ⟨(finalCfg, rawQ), hmemRun, rfl⟩
  rw [← hlaw ℕ oracle 0, hprog, PMF.support_pure, Set.mem_singleton_iff] at hmemOut
  have houtEq : finalCfg.tapes.output = outWord := (Prod.mk.inj hmemOut).1
  have hqEq : rawQ = qCount := (Prod.mk.inj hmemOut).2
  have hstepSt :
      (stepN (descOfMachine machine) H coins (x.map Bool.toNat) offset0 time).cfg =
        simCfg finalCfg ∧
      (stepN (descOfMachine machine) H coins (x.map Bool.toNat) offset0 time).rawQueries =
        rawQ := by
    rw [stepN_eq_iterate, initExecState_eq, simCfg_initialConfig]
    refine ⟨stepOne_iterate_descOfMachine machine H coins time offset0 (machine.initialConfig x)
        [] 0, ?_⟩
    simpa [rawQ, cs] using (stepOne_iterate_descOfMachine_rawQueries machine H coins time
      offset0 (machine.initialConfig x) [] 0)
  have hhaltState :
      (stepN (descOfMachine machine) H coins (x.map Bool.toNat) offset0 time).cfg.tapes.state =
        none := by
    rw [hstepSt.1]; simp [hhaltFinal]
  refine ⟨⟨time, hhaltState⟩, ?_, ?_⟩
  · rw [runHalting_eq_stepN_of_halted hhaltState, hstepSt.1]
    simp only [simCfg_output, houtEq, List.map_map]
    conv_rhs => rw [← List.map_id outWord]
    exact List.map_congr_left fun bb _ => by cases bb <;> rfl
  · rw [runHalting_eq_stepN_of_halted hhaltState, hstepSt.2, hqEq]

/-! ### Full-measure signature-uniqueness event `U_λ` -/

/-- Three-coordinate oracle signature `(H(b, 1), H(b, 2), H(b, 3))` for `b ∈ {0, 1}^λ`. -/
@[expose] def sigOf (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) :
    Cslib.BitString len × Cslib.BitString len × Cslib.BitString len :=
  (H ⟨len, b, 1⟩, H ⟨len, b, 2⟩, H ⟨len, b, 3⟩)

/-- Event `U_λ` that `b ↦ (H(b, 1), H(b, 2), H(b, 3))` is injective on `{0, 1}^λ`
(`prop:no-universal-exponent`). -/
@[expose] def sigUniqueEvent (len : ℕ+) : Set Oracle :=
  { H : Oracle | Function.Injective (sigOf H len) }

private theorem sigUniqueEvent_compl_eq (len : ℕ+) :
    (sigUniqueEvent len)ᶜ =
      ⋃ b₁ : Cslib.BitString len, ⋃ b₂ : Cslib.BitString len,
        if b₁ ≠ b₂ then { H : Oracle | sigOf H len b₁ = sigOf H len b₂ } else ∅ := by
  ext H
  simp only [Set.mem_compl_iff, sigUniqueEvent, Set.mem_ofPred_eq, Set.mem_iUnion,
    Function.Injective]
  push Not
  constructor
  · rintro ⟨b₁, b₂, heq, hne⟩; exact ⟨b₁, b₂, by simp [hne, heq]⟩
  · rintro ⟨b₁, b₂, hb⟩
    split_ifs at hb with hne
    · exact ⟨b₁, b₂, hb, hne⟩
    · exact absurd hb (Set.notMem_empty H)

private theorem oracleMeasure_sigCollision_le (len : ℕ+)
    {b₁ b₂ : Cslib.BitString len} (hne : b₁ ≠ b₂) :
    oracleMeasure { H : Oracle | sigOf H len b₁ = sigOf H len b₂ } ≤
      (2 : ENNReal)⁻¹ ^ (3 * len.val) := by
  let q11 : OracleQuery := ⟨len, b₁, 1⟩
  let q12 : OracleQuery := ⟨len, b₁, 2⟩
  let q13 : OracleQuery := ⟨len, b₁, 3⟩
  let q21 : OracleQuery := ⟨len, b₂, 1⟩
  let q22 : OracleQuery := ⟨len, b₂, 2⟩
  let q23 : OracleQuery := ⟨len, b₂, 3⟩
  let Q : Finset OracleQuery := {q11, q12, q13, q21, q22, q23}
  have hQcard : Q.card = 6 := by
    have h1 : q11 ∉ ({q12, q13, q21, q22, q23} : Finset OracleQuery) := by
      simp [q11, q12, q13, q21, q22, q23, hne]
    have h2 : q12 ∉ ({q13, q21, q22, q23} : Finset OracleQuery) := by
      simp [q12, q13, q21, q22, q23, hne]
    have h3 : q13 ∉ ({q21, q22, q23} : Finset OracleQuery) := by
      simp [q13, q21, q22, q23, hne]
    have h4 : q21 ∉ ({q22, q23} : Finset OracleQuery) := by simp [q21, q22, q23]
    have h5 : q22 ∉ ({q23} : Finset OracleQuery) := by simp [q22, q23]
    simp [Q, Finset.card_insert_of_notMem, h1, h2, h3, h4, h5]
  let yFn : (Cslib.BitString len × Cslib.BitString len × Cslib.BitString len) →
      (q : OracleQuery) → Cslib.BitString q.len := fun y q =>
    if h : q.len = len then
      cast (congrArg (fun n : ℕ+ => Cslib.BitString n.val) h.symm)
        (if q.idx = 1 then y.1 else if q.idx = 2 then y.2.1 else y.2.2)
    else fun _ => false
  have hy11 : ∀ y, yFn y q11 = y.1 := fun y => by simp [yFn, q11]
  have hy21 : ∀ y, yFn y q21 = y.1 := fun y => by simp [yFn, q21]
  have hy12 : ∀ y, yFn y q12 = y.2.1 := fun y => by simp [yFn, q12, show (2 : ℕ+) ≠ 1 by decide]
  have hy22 : ∀ y, yFn y q22 = y.2.1 := fun y => by simp [yFn, q22, show (2 : ℕ+) ≠ 1 by decide]
  have hy13 : ∀ y, yFn y q13 = y.2.2 := fun y => by
    simp [yFn, q13, show (3 : ℕ+) ≠ 1 by decide, show (3 : ℕ+) ≠ 2 by decide]
  have hy23 : ∀ y, yFn y q23 = y.2.2 := fun y => by
    simp [yFn, q23, show (3 : ℕ+) ≠ 1 by decide, show (3 : ℕ+) ≠ 2 by decide]
  have hUnion : { H : Oracle | sigOf H len b₁ = sigOf H len b₂ } =
      ⋃ y : Cslib.BitString len × Cslib.BitString len × Cslib.BitString len,
        { H : Oracle | ∀ q ∈ Q, H q = yFn y q } := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, sigOf, Prod.mk.injEq, Q, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(H q21, H q22, H q23), ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hy11]; exact h1
      · rw [hy12]; exact h2
      · rw [hy13]; exact h3
      · rw [hy21]
      · rw [hy22]
      · rw [hy23]
    · rintro ⟨y, h11, h12, h13, h21, h22, h23⟩
      rw [hy11] at h11; rw [hy21] at h21
      rw [hy12] at h12; rw [hy22] at h22
      rw [hy13] at h13; rw [hy23] at h23
      exact ⟨h11.trans h21.symm, h12.trans h22.symm, h13.trans h23.symm⟩
  rw [hUnion]
  refine (measure_iUnion_le _).trans ?_
  have hterm : ∀ y : Cslib.BitString len × Cslib.BitString len × Cslib.BitString len,
      oracleMeasure { H : Oracle | ∀ q ∈ Q, H q = yFn y q } =
        (2 : ENNReal)⁻¹ ^ (6 * len.val) := fun y => by
    rw [oracleMeasure_eval_finset Q (yFn y)]
    have hprod : ∏ q ∈ Q, (2 : ENNReal)⁻¹ ^ (q.len : ℕ) =
        ∏ _q ∈ Q, (2 : ENNReal)⁻¹ ^ len.val := by
      refine Finset.prod_congr rfl fun q hq => ?_
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hprod, Finset.prod_const, hQcard, ← pow_mul, mul_comm len.val 6]
  simp_rw [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card (Cslib.BitString len × Cslib.BitString len × Cslib.BitString len) =
      2 ^ (3 * len.val) := by
    rw [Fintype.card_prod, Fintype.card_prod, card_bitString, ← pow_add, ← pow_add,
      show len.val + (len.val + len.val) = 3 * len.val by omega]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2 : ENNReal)⁻¹ ^ (6 * len.val) =
      (2 : ENNReal)⁻¹ ^ (3 * len.val) * (2 : ENNReal)⁻¹ ^ (3 * len.val) by
    rw [← pow_add]; ring_nf]
  rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow,
    one_mul]

/-- Complement bound `P_H[U_λ^c] ≤ 2^{-λ}` (`prop:no-universal-exponent`). -/
theorem oracleMeasure_sigUniqueEvent_compl_le (len : ℕ+) :
    oracleMeasure (sigUniqueEvent len)ᶜ ≤ (2 : ENNReal)⁻¹ ^ len.val := by
  rw [sigUniqueEvent_compl_eq len]
  refine (measure_iUnion_le _).trans ?_
  have hb₁ : ∀ b₁ : Cslib.BitString len,
      oracleMeasure (⋃ b₂ : Cslib.BitString len,
        if b₁ ≠ b₂ then { H : Oracle | sigOf H len b₁ = sigOf H len b₂ } else ∅) ≤
        (2 : ENNReal) ^ len.val * (2 : ENNReal)⁻¹ ^ (3 * len.val) := fun b₁ => by
    refine (measure_iUnion_le _).trans ?_
    have hb₂ : ∀ b₂ : Cslib.BitString len,
        oracleMeasure (if b₁ ≠ b₂ then { H : Oracle | sigOf H len b₁ = sigOf H len b₂ } else ∅) ≤
          (2 : ENNReal)⁻¹ ^ (3 * len.val) := fun b₂ => by
      split_ifs with hne
      · exact oracleMeasure_sigCollision_le len hne
      · simp
    refine (tsum_le_tsum hb₂).trans_eq ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_bitString, Nat.cast_pow, Nat.cast_ofNat]
  refine (tsum_le_tsum hb₁).trans_eq ?_
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [card_bitString, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ← pow_add, show len.val + len.val = 2 * len.val by omega,
    show 3 * len.val = 2 * len.val + len.val by omega, pow_add, ← mul_assoc,
    ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]

/-- Almost surely over `H`, `sigUniqueEvent len` holds for all sufficiently large `len`
(`prop:no-universal-exponent`). -/
theorem oracleMeasure_sigUniqueEventually_eq_one :
    oracleMeasure { H : Oracle | ∀ᶠ n : ℕ in Filter.atTop,
      H ∈ sigUniqueEvent ⟨n + 1, Nat.succ_pos n⟩ } = 1 := by
  let B (n : ℕ) : Set Oracle := (sigUniqueEvent ⟨n + 1, Nat.succ_pos n⟩)ᶜ
  have hBsum : (∑' n : ℕ, oracleMeasure (B n)) ≠ ∞ := by
    have hle : ∀ n : ℕ, oracleMeasure (B n) ≤ (2 : ENNReal)⁻¹ ^ (n + 1) :=
      fun n => oracleMeasure_sigUniqueEvent_compl_le ⟨n + 1, Nat.succ_pos n⟩
    have hts : (∑' n : ℕ, oracleMeasure (B n)) ≤ ∑' n : ℕ, (2 : ENNReal)⁻¹ ^ n :=
      (tsum_le_tsum hle).trans
        (tsum_le_tsum fun n => pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n))
    refine ne_top_of_le_ne_top ?_ hts
    rw [ENNReal.tsum_geometric]
    norm_num
  have hae : ∀ᵐ H ∂oracleMeasure, ∀ᶠ n : ℕ in Filter.atTop, H ∉ B n :=
    ae_eventually_notMem hBsum
  have hMeas : MeasurableSet { H : Oracle | ∀ᶠ n : ℕ in Filter.atTop,
      H ∈ sigUniqueEvent ⟨n + 1, Nat.succ_pos n⟩ } := by
    have hBmeas : ∀ n : ℕ, MeasurableSet (B n) := fun n => by
      let len : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      change MeasurableSet (sigUniqueEvent len)ᶜ
      rw [sigUniqueEvent_compl_eq len]
      refine MeasurableSet.iUnion fun b₁ => MeasurableSet.iUnion fun b₂ => ?_
      split_ifs
      · have hsig : { H : Oracle | sigOf H len b₁ = sigOf H len b₂ } =
            ({ H : Oracle | H ⟨len, b₁, 1⟩ = H ⟨len, b₂, 1⟩ } ∩
              { H : Oracle | H ⟨len, b₁, 2⟩ = H ⟨len, b₂, 2⟩ }) ∩
              { H : Oracle | H ⟨len, b₁, 3⟩ = H ⟨len, b₂, 3⟩ } := by
          ext H; simp [sigOf, and_assoc]
        rw [hsig]
        have heqM : ∀ j : ℕ+, MeasurableSet { H : Oracle | H ⟨len, b₁, j⟩ = H ⟨len, b₂, j⟩ } :=
          fun j => measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
        exact ((heqM 1).inter (heqM 2)).inter (heqM 3)
      · exact MeasurableSet.empty
    have heq : { H : Oracle | ∀ᶠ n : ℕ in Filter.atTop,
          H ∈ sigUniqueEvent ⟨n + 1, Nat.succ_pos n⟩ } =
        ⋃ m : ℕ, ⋂ n : ℕ, ⋂ (_ : m ≤ n), (B n)ᶜ := by
      ext H; simp [B, Filter.eventually_atTop]
    rw [heq]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => (hBmeas n).compl
  rw [← prob_compl_eq_zero_iff hMeas]
  rw [ae_iff] at hae
  convert hae using 2
  ext H
  simp [B]

/-! ### Burn-in threshold `τ_λ` and explicit `IsOraclePPTOn` generator witness -/

theorem tauThreshold_exists {d : ℕ} (hd : 1 ≤ d) (len : ℕ+) :
    ∃ t : ℕ, 3 ≤ t ∧ 3 * 2 ^ len.val + 1 ≤ (t + 1) ^ d := by
  refine ⟨max 3 (3 * 2 ^ len.val + 1), le_max_left _ _, ?_⟩
  have h1 : 3 * 2 ^ len.val + 1 ≤ max 3 (3 * 2 ^ len.val + 1) + 1 := by omega
  exact h1.trans (Nat.le_self_pow (by omega : d ≠ 0) _)

/-- Threshold `τ_λ = min { t ≥ 3 : 3 * 2^λ + 1 ≤ (t + 1)^d }` (`prop:no-universal-exponent`). -/
@[expose] noncomputable def tauThreshold (d : ℕ) (hd : 1 ≤ d) (len : ℕ+) : ℕ :=
  by
    classical
    exact Nat.find (tauThreshold_exists hd len)

theorem tauThreshold_le_iff {d : ℕ} (hd : 1 ≤ d) (len : ℕ+) (t : ℕ) :
    tauThreshold d hd len ≤ t ↔ 3 ≤ t ∧ 3 * 2 ^ len.val + 1 ≤ (t + 1) ^ d := by
  classical
  unfold tauThreshold
  constructor
  · intro hle
    have hspec := Nat.find_spec (tauThreshold_exists hd len)
    exact ⟨hspec.1.trans hle, hspec.2.trans (Nat.pow_le_pow_left (by omega) d)⟩
  · intro ht
    exact Nat.find_min' (tauThreshold_exists hd len) ht

theorem tauThreshold_eventually_lt_two_pow {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ (d : ℕ) (hd : 1 ≤ d) (Λ₀ : ℕ), ∀ len : ℕ+, Λ₀ ≤ len.val →
      (tauThreshold d hd len : ℝ) < (2 : ℝ) ^ (c₀ * (len : ℝ)) := by
  let d : ℕ := Nat.floor (1 / c₀) + 1
  have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  have hd_gt : (1 : ℝ) / c₀ < (d : ℝ) := by
    dsimp only [d]; push_cast; exact Nat.lt_floor_add_one (1 / c₀)
  have hinv_lt : (1 : ℝ) / (d : ℝ) < c₀ := by
    rw [div_lt_comm₀ (by exact_mod_cast (by omega : 0 < d)) hc₀]
    exact hd_gt
  have hbase : 1 < (2 : ℝ) ^ (c₀ - 1 / (d : ℝ)) :=
    Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨Λ₀, hΛ₀⟩ := Filter.eventually_atTop.mp
    (tendsto_pow_atTop_atTop_of_one_lt hbase (Filter.eventually_gt_atTop (8 : ℝ)))
  refine ⟨d, hd, max Λ₀ 1, fun len hlen => ?_⟩
  let m : ℕ := Nat.ceil ((4 : ℝ) * (2 : ℝ) ^ ((len.val : ℝ) / (d : ℝ)))
  have hm_ge : (4 : ℝ) * (2 : ℝ) ^ ((len.val : ℝ) / (d : ℝ)) ≤ (m : ℝ) := Nat.le_ceil _
  have hpow_ge : (3 * 2 ^ len.val + 1 : ℕ) ≤ (max 3 m + 1) ^ d := by
    have hr : ((3 * 2 ^ len.val + 1 : ℕ) : ℝ) ≤ ((max 3 m + 1 : ℕ) ^ d : ℝ) := by
      have h4 : ((3 * 2 ^ len.val + 1 : ℕ) : ℝ) ≤ (4 : ℝ) * (2 : ℝ) ^ len.val := by
        push_cast
        have hp : (1 : ℝ) ≤ (2 : ℝ) ^ len.val := by exact_mod_cast Nat.one_le_two_pow
        linarith
      have hpow_d : ((4 : ℝ) ^ d) * (2 : ℝ) ^ len.val ≤ ((m : ℝ)) ^ d := by
        have hmul : ((4 : ℝ) * (2 : ℝ) ^ ((len.val : ℝ) / (d : ℝ))) ^ d ≤ (m : ℝ) ^ d :=
          pow_le_pow_left₀ (by positivity) hm_ge d
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((len.val : ℝ) / (d : ℝ))) d,
          ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ (by exact_mod_cast (by omega : d ≠ 0)),
          Real.rpow_natCast] at hmul
        exact hmul
      have h4d : (4 : ℝ) ≤ (4 : ℝ) ^ d := by exact_mod_cast Nat.le_self_pow (by omega : d ≠ 0) 4
      have hmle : (m : ℝ) ≤ (max 3 m + 1 : ℕ) := by
        exact_mod_cast Nat.le_succ_of_le (le_max_right 3 m)
      have hmd : (m : ℝ) ^ d ≤ ((max 3 m + 1 : ℕ) : ℝ) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) hmle d
      exact h4.trans ((mul_le_mul_of_nonneg_right h4d (by positivity)).trans (hpow_d.trans hmd))
    exact_mod_cast hr
  have htau_le : tauThreshold d hd len ≤ max 3 m :=
    (tauThreshold_le_iff hd len (max 3 m)).mpr ⟨le_max_left _ _, hpow_ge⟩
  have hm_lt : (m : ℝ) < (4 : ℝ) * (2 : ℝ) ^ ((len.val : ℝ) / (d : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((len.val : ℝ) / (d : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hbound_8 : (tauThreshold d hd len : ℝ) ≤ 8 * (2 : ℝ) ^ ((len.val : ℝ) / (d : ℝ)) := by
    have htauR : (tauThreshold d hd len : ℝ) ≤ max (3 : ℝ) (m : ℝ) := by exact_mod_cast htau_le
    refine htauR.trans (max_le (by linarith) (by linarith))
  have h8 : (8 : ℝ) < ((2 : ℝ) ^ (c₀ - 1 / (d : ℝ))) ^ len.val :=
    hΛ₀ len.val (le_trans (le_max_left _ _) hlen)
  calc (tauThreshold d hd len : ℝ)
      ≤ 8 * (2 : ℝ) ^ ((len.val : ℝ) / (d : ℝ)) := hbound_8
    _ < ((2 : ℝ) ^ (c₀ - 1 / (d : ℝ))) ^ len.val * (2 : ℝ) ^ ((len.val : ℝ) / (d : ℝ)) :=
        mul_lt_mul_of_pos_right h8 (by positivity)
    _ = (2 : ℝ) ^ (c₀ * (len : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (c₀ - 1 / (d : ℝ))) len.val,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1
        ring

/-- Input type for `UniformOracleGenerator` world programs: `(λ, history, roundState)`. -/
abbrev GenIn : Type := ℕ × List (List Bool) × List Bool

/-- Self-delimiting input encoding matching `encodeGenInput`. -/
@[expose] def genInputEnc : GenIn ↪ List Bool :=
  encPair encUnary (encPair (encList encBits) encBits)

/-- Self-delimiting output encoding matching `decodeGenOutput`. -/
@[expose] def genOutputEnc : (List Bool × List Bool) ↪ List Bool :=
  encPair encBits encBits

/-- Polynomial unary cap `(t + 1) ^ d` for the burn-in check. -/
@[expose] def capPow (d : ℕ) (p : GenIn) : ℕ :=
  (p.2.1.length + 1) ^ d

/-- Capped doubling loop computing `min cap (2 ^ len)` in unary using `O(log? -> len)` steps
with every intermediate accumulator bounded by `cap`. -/
@[expose] def cappedPow2 (len cap : ℕ) : ℕ :=
  (fun v => min cap (2 * v))^[len] (min cap 1)

theorem cappedPow2_eq (len cap : ℕ) : cappedPow2 len cap = min cap (2 ^ len) := by
  induction len with
  | zero => simp [cappedPow2]
  | succ len ih =>
    rw [cappedPow2, Function.iterate_succ_apply', ← cappedPow2, ih, pow_succ']
    omega

/-- Boolean burn-in guard deciding `3 ≤ hist.length ∧ 3 * 2^len + 1 ≤ (hist.length + 1)^d`. -/
@[expose] def expNecPass (d : ℕ) (p : GenIn) : Bool :=
  decide (3 ≤ p.2.1.length) && decide (3 * cappedPow2 p.1 (capPow d p) + 1 ≤ capPow d p)

theorem expNecPass_eq_true_iff (d : ℕ) (hd : 1 ≤ d) (len : ℕ+) (hist : List (List Bool))
    (rs : List Bool) :
    expNecPass d (len.val, hist, rs) = true ↔ tauThreshold d hd len ≤ hist.length := by
  unfold expNecPass
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, cappedPow2_eq, capPow,
    tauThreshold_le_iff hd len]
  dsimp only
  refine and_congr_right fun _ => ?_
  by_cases hle : 2 ^ len.val ≤ (hist.length + 1) ^ d
  · rw [Nat.min_eq_right hle]
  · have hlt : (hist.length + 1) ^ d < 2 ^ len.val := Nat.lt_of_not_ge hle
    rw [Nat.min_eq_left hlt.le]
    constructor <;> intro h <;> omega

/-- Safe truncated seed width (`len` when `expNecPass` holds, else `0`), ensuring `2 ^ seedLen`
is always polynomially bounded in the input length. -/
@[expose] def passSeedLen (d : ℕ) (p : GenIn) : ℕ :=
  if expNecPass d p then p.1 else 0

theorem two_pow_passSeedLen_le_capPow (d : ℕ) (p : GenIn) :
    2 ^ passSeedLen d p ≤ capPow d p := by
  unfold passSeedLen
  split_ifs with h
  · unfold expNecPass at h
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, cappedPow2_eq] at h
    by_cases hle : 2 ^ p.1 ≤ capPow d p
    · exact hle
    · have hlt : capPow d p < 2 ^ p.1 := Nat.lt_of_not_ge hle
      rw [Nat.min_eq_left hlt.le] at h
      omega
  · unfold capPow
    exact Nat.one_le_pow d _ (Nat.succ_pos _)

/-- Three signature targets extracted from `[x₁, x₂, x₃, ...]` in history. -/
private def tripleTarget (p : GenIn) : List Bool × List Bool × List Bool :=
  let h0 := p.2.1.headD []
  let h1 := p.2.1.tail.headD []
  let h2 := p.2.1.tail.tail.headD []
  ((pointFieldsDecoder.decode h0).2.2,
   (pointFieldsDecoder.decode h1).2.2,
   (pointFieldsDecoder.decode h2).2.2)

private def probeQ1 (q : GenIn × List Bool) : WordOracleComp (Fin 1) (List Bool) :=
  List.take q.1.1 <$>
    ProbOracleComp.query (spec := fun _ : Fin 1 × List Bool => List Bool)
      (0, encPointFields (q.1.1, 1, q.2))

private def probeQ2 (q : (GenIn × List Bool) × List Bool) :
    WordOracleComp (Fin 1) (List Bool × List Bool) :=
  (fun r2 => (q.2, r2)) <$>
    (List.take q.1.1.1 <$>
      ProbOracleComp.query (spec := fun _ : Fin 1 × List Bool => List Bool)
        (0, encPointFields (q.1.1.1, 2, q.1.2)))

private def probeQ3 (q : ((GenIn × List Bool) × List Bool) × (List Bool × List Bool)) :
    WordOracleComp (Fin 1) Bool :=
  (fun r3 =>
    let tgt := tripleTarget q.1.1.1
    (q.2.1 == tgt.1) && (q.2.2 == tgt.2.1) && (r3 == tgt.2.2)) <$>
    (List.take q.1.1.1.1 <$>
      ProbOracleComp.query (spec := fun _ : Fin 1 × List Bool => List Bool)
        (0, encPointFields (q.1.1.1.1, 3, q.1.1.2)))

private def probeSeedProg (p : GenIn) (beta : List Bool) : WordOracleComp (Fin 1) Bool := do
  let r1 ← probeQ1 (p, beta)
  let r12 ← probeQ2 ((p, beta), r1)
  probeQ3 (((p, beta), r1), r12)

private def expNecSeedScan (d : ℕ) (p : GenIn) :
    WordOracleComp (Fin 1) (Option (List Bool × Bool)) :=
  (fun flags =>
    ((Cslib.BitString.enumList (passSeedLen d p)).zip flags).find? Prod.snd) <$>
      (Cslib.BitString.enumList (passSeedLen d p)).mapM (probeSeedProg p)

private def expNecFinal (p : GenIn) (opt : Option (List Bool × Bool)) :
    WordOracleComp (Fin 1) (List Bool) :=
  if opt.isSome then
    let bHat := (opt.getD ([], false)).1
    let idx := p.2.1.length + 1
    (fun reply => encPointFields (p.1, idx, reply)) <$>
      (List.take p.1 <$>
        ProbOracleComp.query (spec := fun _ : Fin 1 × List Bool => List Bool)
          (0, encPointFields (p.1, idx, bHat)))
  else
    pure []

private def expNecCore (d : ℕ) (p : GenIn) : WordOracleComp (Fin 1) (List Bool) :=
  if expNecPass d p then do
    let opt ← expNecSeedScan d p
    expNecFinal p opt
  else
    pure []

private def expNecProg (d : ℕ) (p : GenIn) : WordOracleComp (Fin 1) (List Bool × List Bool) :=
  (fun out => (out, [])) <$> expNecCore d p

/-! ### `ComputableInPolyTime` and `IsOraclePPTOn` certificates for `expNecProg` -/

private theorem cp_encPointFields :
    ComputableInPolyTime (fun t : ℕ × ℕ × List Bool => encPointFields t)
      (encPair encNat (encPair encNat encBits)) encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem cp_lenUnary :
    ComputableInPolyTime (fun p : GenIn => p.1) genInputEnc encUnary :=
  ComputableInPolyTime.fst encUnary _

private theorem cp_hist :
    ComputableInPolyTime (fun p : GenIn => p.2.1) genInputEnc (encList encBits) :=
  (ComputableInPolyTime.fst (encList encBits) encBits).comp (ComputableInPolyTime.snd encUnary _)

private theorem cp_histLen :
    ComputableInPolyTime (fun p : GenIn => p.2.1.length) genInputEnc encUnary :=
  (ComputableInPolyTime.length_list encBits).comp cp_hist

private theorem cp_capPow (d : ℕ) :
    ComputableInPolyTime (capPow d) genInputEnc encUnary := by
  unfold capPow
  exact (ComputableInPolyTime.unary_pow d).comp
    (ComputableInPolyTime.unary_add' cp_histLen (ComputableInPolyTime.const 1))

private theorem cp_cappedPow2 (d : ℕ) :
    ComputableInPolyTime (fun p : GenIn => cappedPow2 p.1 (capPow d p)) genInputEnc encUnary := by
  unfold cappedPow2
  refine ComputableInPolyTime.iterateWith (par := capPow d) (count := fun p : GenIn => p.1)
    (init := fun p : GenIn => min (capPow d p) 1) (step := fun cap v => min cap (2 * v))
    (cp_capPow d) cp_lenUnary ?_ ?_ (cp_capPow d).polyBounded ?_
  · exact ComputableInPolyTime.unary_min.comp
      ((cp_capPow d).prod (ComputableInPolyTime.const 1))
  · exact ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.fst encUnary encUnary).prod
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          (ComputableInPolyTime.snd encUnary encUnary)))
  · intro p i _
    have hle : (fun v => min (capPow d p) (2 * v))^[i] (min (capPow d p) 1) ≤ capPow d p := by
      cases i with
      | zero => exact min_le_left _ _
      | succ k => rw [Function.iterate_succ_apply']; exact min_le_left _ _
    simpa [encUnary_apply, List.length_replicate] using hle

private theorem cp_expNecPass (d : ℕ) :
    ComputableInPolyTime (expNecPass d) genInputEnc encBool := by
  unfold expNecPass
  have h1 : ComputableInPolyTime (fun p : GenIn => decide (3 ≤ p.2.1.length))
      genInputEnc encBool :=
    ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 3) cp_histLen
  have hlhs : ComputableInPolyTime (fun p : GenIn => 3 * cappedPow2 p.1 (capPow d p) + 1)
      genInputEnc encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) (cp_cappedPow2 d))
      (ComputableInPolyTime.const 1)
  have h2 : ComputableInPolyTime
      (fun p : GenIn => decide (3 * cappedPow2 p.1 (capPow d p) + 1 ≤ capPow d p))
      genInputEnc encBool :=
    ComputableInPolyTime.unary_le' hlhs (cp_capPow d)
  exact ComputableInPolyTime.bool_and' h1 h2

private theorem cp_passSeedLen (d : ℕ) :
    ComputableInPolyTime (passSeedLen d) genInputEnc encUnary := by
  unfold passSeedLen
  exact (cp_expNecPass d).ite' cp_lenUnary (ComputableInPolyTime.const 0)

private theorem cp_seedEnumList (d : ℕ) :
    ComputableInPolyTime (fun p : GenIn => Cslib.BitString.enumList (passSeedLen d p))
      genInputEnc (encList encBits) := by
  refine ComputableInPolyTime.bitsEnumList_of_polyBounded (cp_passSeedLen d) ?_
  exact (cp_capPow d).polyBounded.mono fun p => two_pow_passSeedLen_le_capPow d p

private theorem cp_tripleTarget :
    ComputableInPolyTime tripleTarget genInputEnc (encPair encBits (encPair encBits encBits)) := by
  unfold tripleTarget
  have hh0 : ComputableInPolyTime (fun p : GenIn => p.2.1.headD []) genInputEnc encBits :=
    ComputableInPolyTime.listHeadDWithInput cp_hist (ComputableInPolyTime.const [])
  have htail1 : ComputableInPolyTime (fun p : GenIn => p.2.1.tail)
      genInputEnc (encList encBits) :=
    (ComputableInPolyTime.listTail encBits).comp cp_hist
  have hh1 : ComputableInPolyTime (fun p : GenIn => p.2.1.tail.headD []) genInputEnc encBits :=
    ComputableInPolyTime.listHeadDWithInput htail1 (ComputableInPolyTime.const [])
  have htail2 : ComputableInPolyTime (fun p : GenIn => p.2.1.tail.tail)
      genInputEnc (encList encBits) :=
    (ComputableInPolyTime.listTail encBits).comp htail1
  have hh2 : ComputableInPolyTime (fun p : GenIn => p.2.1.tail.tail.headD [])
      genInputEnc encBits :=
    ComputableInPolyTime.listHeadDWithInput htail2 (ComputableInPolyTime.const [])
  have hd : ∀ f : GenIn → List Bool, ComputableInPolyTime f genInputEnc encBits →
      ComputableInPolyTime (fun p => (pointFieldsDecoder.decode (f p)).2.2)
        genInputEnc encBits := fun f hf =>
    (ComputableInPolyTime.snd encNat encBits).comp
      ((ComputableInPolyTime.snd encNat (encPair encNat encBits)).comp
        (pointFieldsDecoder.computableInPolyTime.comp hf))
  exact (hd _ hh0).prod ((hd _ hh1).prod (hd _ hh2))

private theorem isOraclePPTOn_probeSeedProg :
    IsOraclePPTOn (encPair genInputEnc encBits) encBool (Function.uncurry probeSeedProg) := by
  let in0 := encPair genInputEnc encBits
  have hp : ComputableInPolyTime (fun q : GenIn × List Bool => q.1) in0 genInputEnc :=
    ComputableInPolyTime.fst genInputEnc encBits
  have hbeta : ComputableInPolyTime (fun q : GenIn × List Bool => q.2) in0 encBits :=
    ComputableInPolyTime.snd genInputEnc encBits
  have hlenU : ComputableInPolyTime (fun q : GenIn × List Bool => q.1.1) in0 encUnary :=
    cp_lenUnary.comp hp
  have hlenN : ComputableInPolyTime (fun q : GenIn × List Bool => q.1.1) in0 encNat :=
    ComputableInPolyTime.unary_to_binary.comp hlenU
  have hq1 : IsOraclePPTOn in0 encBits probeQ1 :=
    IsOraclePPTOn.query_take (0 : Fin 1)
      (cp_encPointFields.comp (hlenN.prod ((ComputableInPolyTime.const 1).prod hbeta))) hlenU
  let in1 := encPair in0 encBits
  have hq1_0 : ComputableInPolyTime (fun x : (GenIn × List Bool) × List Bool => x.1) in1 in0 :=
    ComputableInPolyTime.fst in0 encBits
  have hq1_r : ComputableInPolyTime (fun x : (GenIn × List Bool) × List Bool => x.2) in1 encBits :=
    ComputableInPolyTime.snd in0 encBits
  have hq2Base : IsOraclePPTOn in1 encBits (fun x => List.take x.1.1.1 <$>
      ProbOracleComp.query (spec := fun _ : Fin 1 × List Bool => List Bool)
        (0, encPointFields (x.1.1.1, 2, x.1.2))) :=
    IsOraclePPTOn.query_take (0 : Fin 1)
      (cp_encPointFields.comp ((hlenN.comp hq1_0).prod
        ((ComputableInPolyTime.const 2).prod (hbeta.comp hq1_0))))
      (hlenU.comp hq1_0)
  have hq2 : IsOraclePPTOn in1 (encPair encBits encBits) probeQ2 := by
    refine hq2Base.map_with ?_
    exact (hq1_r.comp (ComputableInPolyTime.fst in1 encBits)).prod
      (ComputableInPolyTime.snd in1 encBits)
  let in2 := encPair in1 (encPair encBits encBits)
  have hq2_1 : ComputableInPolyTime
      (fun x : ((GenIn × List Bool) × List Bool) × (List Bool × List Bool) => x.1) in2 in1 :=
    ComputableInPolyTime.fst in1 (encPair encBits encBits)
  have hq2_0 : ComputableInPolyTime
      (fun x : ((GenIn × List Bool) × List Bool) × (List Bool × List Bool) => x.1.1) in2 in0 :=
    hq1_0.comp hq2_1
  have hq2_r : ComputableInPolyTime
      (fun x : ((GenIn × List Bool) × List Bool) × (List Bool × List Bool) => x.2) in2
        (encPair encBits encBits) :=
    ComputableInPolyTime.snd in1 (encPair encBits encBits)
  have hq3Base : IsOraclePPTOn in2 encBits (fun x => List.take x.1.1.1.1 <$>
      ProbOracleComp.query (spec := fun _ : Fin 1 × List Bool => List Bool)
        (0, encPointFields (x.1.1.1.1, 3, x.1.1.2))) :=
    IsOraclePPTOn.query_take (0 : Fin 1)
      (cp_encPointFields.comp ((hlenN.comp hq2_0).prod
        ((ComputableInPolyTime.const 3).prod (hbeta.comp hq2_0))))
      (hlenU.comp hq2_0)
  have hq3 : IsOraclePPTOn in2 encBool probeQ3 := by
    refine hq3Base.map_with ?_
    let in3 := encPair in2 encBits
    have ha : ComputableInPolyTime
        (fun y : (((GenIn × List Bool) × List Bool) × (List Bool × List Bool)) × List Bool =>
          y.1) in3 in2 :=
      ComputableInPolyTime.fst in2 encBits
    have hr3 : ComputableInPolyTime
        (fun y : (((GenIn × List Bool) × List Bool) × (List Bool × List Bool)) × List Bool =>
          y.2) in3 encBits :=
      ComputableInPolyTime.snd in2 encBits
    have hp3 : ComputableInPolyTime
        (fun y : (((GenIn × List Bool) × List Bool) × (List Bool × List Bool)) × List Bool =>
          y.1.1.1.1) in3 genInputEnc :=
      hp.comp (hq2_0.comp ha)
    have hr1 : ComputableInPolyTime
        (fun y : (((GenIn × List Bool) × List Bool) × (List Bool × List Bool)) × List Bool =>
          y.1.2.1) in3 encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp (hq2_r.comp ha)
    have hr2 : ComputableInPolyTime
        (fun y : (((GenIn × List Bool) × List Bool) × (List Bool × List Bool)) × List Bool =>
          y.1.2.2) in3 encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp (hq2_r.comp ha)
    have htgt := cp_tripleTarget.comp hp3
    have ht1 := (ComputableInPolyTime.fst encBits (encPair encBits encBits)).comp htgt
    have ht23 := (ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp htgt
    have ht2 := (ComputableInPolyTime.fst encBits encBits).comp ht23
    have ht3 := (ComputableInPolyTime.snd encBits encBits).comp ht23
    have hb1 := ComputableInPolyTime.beq hr1 ht1
    have hb2 := ComputableInPolyTime.beq hr2 ht2
    have hb3 := ComputableInPolyTime.beq hr3 ht3
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hb1 hb2) hb3
  exact hq1.bind_with (hq2.bind_with hq3)

private theorem isOraclePPTOn_expNecSeedScan (d : ℕ) :
    IsOraclePPTOn genInputEnc (encOption (encPair encBits encBool)) (expNecSeedScan d) := by
  have hmapM : IsOraclePPTOn genInputEnc (encList encBool)
      (fun p => (Cslib.BitString.enumList (passSeedLen d p)).mapM (probeSeedProg p)) :=
    IsOraclePPTOn.mapM_with_of_bounded_output ([] : List Bool) (cp_seedEnumList d)
      isOraclePPTOn_probeSeedProg (ComputableInPolyTime.const 1) fun _ _ r _ => by
        cases r <;> simp
  unfold expNecSeedScan
  refine hmapM.map_with ?_
  let in1 := encPair genInputEnc (encList encBool)
  have hseeds : ComputableInPolyTime (fun x : GenIn × List Bool =>
      Cslib.BitString.enumList (passSeedLen d x.1)) in1 (encList encBits) :=
    (cp_seedEnumList d).comp (ComputableInPolyTime.fst genInputEnc (encList encBool))
  have hflags : ComputableInPolyTime (fun x : GenIn × List Bool => x.2) in1 (encList encBool) :=
    ComputableInPolyTime.snd genInputEnc (encList encBool)
  have hzip : ComputableInPolyTime (fun x : GenIn × List Bool =>
      (Cslib.BitString.enumList (passSeedLen d x.1)).zip x.2) in1
        (encList (encPair encBits encBool)) :=
    (ComputableInPolyTime.zip encBits encBool).comp (hseeds.prod hflags)
  exact ComputableInPolyTime.findWithInput hzip
    ((ComputableInPolyTime.snd encBits encBool).comp
      (ComputableInPolyTime.snd in1 (encPair encBits encBool)))

private theorem isOraclePPTOn_expNecProg (d : ℕ) :
    IsOraclePPTOn genInputEnc genOutputEnc (expNecProg d) := by
  let inOpt := encPair genInputEnc (encOption (encPair encBits encBool))
  have hp : ComputableInPolyTime (fun x : GenIn × Option (List Bool × Bool) => x.1)
      inOpt genInputEnc := ComputableInPolyTime.fst genInputEnc _
  have hopt : ComputableInPolyTime (fun x : GenIn × Option (List Bool × Bool) => x.2)
      inOpt (encOption (encPair encBits encBool)) := ComputableInPolyTime.snd genInputEnc _
  have hcond : ComputableInPolyTime (fun x : GenIn × Option (List Bool × Bool) => x.2.isSome)
      inOpt encBool := ComputableInPolyTime.optionIsSome hopt
  have hbHat : ComputableInPolyTime
      (fun x : GenIn × Option (List Bool × Bool) => (x.2.getD ([], false)).1) inOpt encBits :=
    (ComputableInPolyTime.fst encBits encBool).comp
      (ComputableInPolyTime.optionGetDWithInput hopt (ComputableInPolyTime.const ([], false)))
  have hlenU : ComputableInPolyTime
      (fun x : GenIn × Option (List Bool × Bool) => x.1.1) inOpt encUnary :=
    cp_lenUnary.comp hp
  have hlenN : ComputableInPolyTime
      (fun x : GenIn × Option (List Bool × Bool) => x.1.1) inOpt encNat :=
    ComputableInPolyTime.unary_to_binary.comp hlenU
  have hidx : ComputableInPolyTime
      (fun x : GenIn × Option (List Bool × Bool) => x.1.2.1.length + 1) inOpt encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (cp_histLen.comp hp) (ComputableInPolyTime.const 1))
  have hq : IsOraclePPTOn inOpt encBits (fun x => List.take x.1.1 <$>
      ProbOracleComp.query (spec := fun _ : Fin 1 × List Bool => List Bool)
        (0, encPointFields (x.1.1, x.1.2.1.length + 1, (x.2.getD ([], false)).1))) :=
    IsOraclePPTOn.query_take (0 : Fin 1)
      (cp_encPointFields.comp (hlenN.prod (hidx.prod hbHat))) hlenU
  have hyesFinal : IsOraclePPTOn inOpt encBits (fun x =>
      (fun reply => encPointFields (x.1.1, x.1.2.1.length + 1, reply)) <$>
        (List.take x.1.1 <$>
          ProbOracleComp.query (spec := fun _ : Fin 1 × List Bool => List Bool)
            (0, encPointFields (x.1.1, x.1.2.1.length + 1, (x.2.getD ([], false)).1)))) := by
    refine hq.map_with ?_
    let inR := encPair inOpt encBits
    have ha := ComputableInPolyTime.fst inOpt encBits
    have hr := ComputableInPolyTime.snd inOpt encBits
    exact cp_encPointFields.comp ((hlenN.comp ha).prod ((hidx.comp ha).prod hr))
  have hfinal : IsOraclePPTOn inOpt encBits (fun pair => expNecFinal pair.1 pair.2) :=
    IsOraclePPTOn.cond hcond hyesFinal
      ((ComputableInPolyTime.const (encIn := inOpt) ([] : List Bool)).isOraclePPTOn)
  have hcore : IsOraclePPTOn genInputEnc encBits (expNecCore d) :=
    IsOraclePPTOn.cond (cp_expNecPass d) ((isOraclePPTOn_expNecSeedScan d).bind_with hfinal)
      ((ComputableInPolyTime.const (encIn := genInputEnc) ([] : List Bool)).isOraclePPTOn)
  exact hcore.map (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const []))

/-! ### Exact `oracleCountHandler` query count and seed recovery semantics -/

private theorem runWith_mapM_count {Operation α β : Type}
    (oracle : Operation × List Bool → StateT ℕ PMF (List Bool))
    {xs : List α} {prog : α → ProbOracleComp (fun _ : Operation × List Bool => List Bool) β}
    {res : α → β} {cost : α → ℕ}
    (hprog : ∀ x ∈ xs, ∀ s, ProbOracleComp.runWith oracle (prog x) s = PMF.pure (res x, s + cost x))
    (s : ℕ) :
    ProbOracleComp.runWith oracle (xs.mapM prog) s =
      PMF.pure (xs.map res, s + (xs.map cost).sum) := by
  induction xs generalizing s with
  | nil => simp [ProbOracleComp.runWith_pure]
  | cons x xs ih =>
    rw [List.mapM_cons, ProbOracleComp.runWith_bind, hprog x (by simp), PMF.pure_bind,
      ProbOracleComp.runWith_bind, ih (fun y hy => hprog y (List.mem_cons_of_mem x hy)),
      PMF.pure_bind, ProbOracleComp.runWith_pure]
    simp [Nat.add_assoc]

/-- Word-level signature of `beta : List Bool` at `(p, beta)`. -/
private def probeMatchWord (H : Oracle) (p : GenIn) (beta : List Bool) : Bool :=
  let r1 := (taggedBoolOracle H (encPointFields (p.1, 1, beta))).take p.1
  let r2 := (taggedBoolOracle H (encPointFields (p.1, 2, beta))).take p.1
  let r3 := (taggedBoolOracle H (encPointFields (p.1, 3, beta))).take p.1
  let tgt := tripleTarget p
  (r1 == tgt.1) && (r2 == tgt.2.1) && (r3 == tgt.2.2)

private theorem runWith_probeSeedProg (H : Oracle) (p : GenIn) (beta : List Bool) (s : ℕ) :
    ProbOracleComp.runWith (oracleCountHandler H (ops := 1)) (probeSeedProg p beta) s =
      PMF.pure (probeMatchWord H p beta, s + 3) := by
  unfold probeSeedProg probeQ1 probeQ2 probeQ3 probeMatchWord
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    oracleCountHandler, Prod.map_apply, id_eq, PMF.pure_bind, PMF.pure_map, Nat.add_assoc]

private theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) :=
  PMF.pure_bind _ _

private theorem expNecProg_runWith_oracleCount (d : ℕ) (H : Oracle) (p : GenIn) :
    ∃ outWord : List Bool, ∃ qCount : ℕ,
      ProbOracleComp.runWith (oracleCountHandler H (ops := 1))
          (genOutputEnc <$> expNecProg d p) 0 =
        PMF.pure (genOutputEnc (outWord, []), qCount) ∧
      qCount ≤ (p.2.1.length + 1) ^ d ∧
      (expNecPass d p = false → outWord = []) := by
  rw [ProbOracleComp.runWith_map]
  unfold expNecProg expNecCore
  by_cases hp : expNecPass d p = true
  · simp only [hp, ↓reduceIte, ProbOracleComp.runWith_map]
    rw [ProbOracleComp.runWith_bind]
    unfold expNecSeedScan
    rw [ProbOracleComp.runWith_map, runWith_mapM_count (oracleCountHandler H (ops := 1))
      (res := probeMatchWord H p) (cost := fun _ => 3)
      (fun beta _ s => runWith_probeSeedProg H p beta s) 0, PMF.pure_map, PMF.pure_bind,
      Prod.map_apply, id_eq]
    let opt := ((Cslib.BitString.enumList (passSeedLen d p)).zip
      ((Cslib.BitString.enumList (passSeedLen d p)).map (probeMatchWord H p))).find? Prod.snd
    let qScan := 0 + ((Cslib.BitString.enumList (passSeedLen d p)).map (fun _ => 3)).sum
    have hqScan : qScan = 3 * 2 ^ passSeedLen d p := by
      simp [qScan, Cslib.BitString.length_enumList, Nat.mul_comm]
    have hminLe : 3 * 2 ^ passSeedLen d p + 1 ≤ (p.2.1.length + 1) ^ d := by
      have hpass := hp
      unfold expNecPass at hpass
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, cappedPow2_eq] at hpass
      have hmin : min (capPow d p) (2 ^ p.1) = 2 ^ passSeedLen d p := by
        unfold passSeedLen; simp only [hp, ↓reduceIte]
        by_cases hle : 2 ^ p.1 ≤ capPow d p
        · exact min_eq_right hle
        · have hlt : capPow d p < 2 ^ p.1 := Nat.lt_of_not_ge hle
          rw [min_eq_left hlt.le] at hpass; omega
      rw [← hmin]; exact hpass.2
    change ∃ outWord qCount, PMF.map (Prod.map (⇑genOutputEnc) id)
        (PMF.map (Prod.map (fun out => (out, [])) id)
          (ProbOracleComp.runWith (oracleCountHandler H (ops := 1))
            (expNecFinal p opt) qScan)) =
        PMF.pure (genOutputEnc (outWord, []), qCount) ∧
      qCount ≤ (p.2.1.length + 1) ^ d ∧ (true = false → outWord = [])
    unfold expNecFinal
    split_ifs with hsome
    · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, oracleCountHandler,
        pmf_map_pure, Prod.map_apply, id_eq]
      let outW := encPointFields (p.1, p.2.1.length + 1,
        (taggedBoolOracle H (encPointFields (p.1, p.2.1.length + 1,
          (opt.getD ([], false)).1))).take p.1)
      exact ⟨outW, qScan + 1, rfl, hqScan ▸ hminLe, fun hf => absurd hf (by decide)⟩
    · simp only [ProbOracleComp.runWith_pure, pmf_map_pure, Prod.map_apply, id_eq]
      exact ⟨[], qScan, rfl, hqScan ▸ Nat.le_trans (Nat.le_succ _) hminLe,
        fun hf => absurd hf (by decide)⟩
  · have hp' : expNecPass d p = false := Bool.eq_false_iff.mpr hp
    simp only [hp', Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_pure, pmf_map_pure, Prod.map_apply, id_eq]
    exact ⟨[], 0, rfl, Nat.zero_le _, fun _ => rfl⟩

private theorem expNecProg_correct_on_sigUnique {d : ℕ} (hd : 1 ≤ d) {H : Oracle} {len : ℕ+}
    (hU : H ∈ sigUniqueEvent len) (b : Cslib.BitString len) {t : ℕ}
    (ht : tauThreshold d hd len ≤ t) (rs : List Bool) :
    let p : GenIn := (len.val, history (canonicalEnum H len b) t, rs)
    ProbOracleComp.runWith (oracleCountHandler H (ops := 1))
        (genOutputEnc <$> expNecProg d p) 0 =
      PMF.pure (genOutputEnc (pointOf H len b ⟨t + 1, Nat.succ_pos t⟩, []),
        3 * 2 ^ len.val + 1) := by
  intro p
  have hp : expNecPass d p = true :=
    (expNecPass_eq_true_iff d hd len (history (canonicalEnum H len b) t) rs).mpr (by simpa [p])
  have hp3 : 3 ≤ t := (tauThreshold_le_iff hd len t).mp ht |>.1
  have htgt : tripleTarget p =
      (List.ofFn (H ⟨len, b, 1⟩), List.ofFn (H ⟨len, b, 2⟩), List.ofFn (H ⟨len, b, 3⟩)) := by
    have hhist : p.2.1.length = t := length_history _ t
    have hget : ∀ (k : ℕ) (hk : k < t),
        p.2.1[k]'(hhist ▸ hk) = pointOf H len b ⟨k + 1, Nat.succ_pos k⟩ := fun k hk => by
      dsimp only [p]
      rw [getElem_history _ _ _ hk]
      rfl
    rcases hxs : p.2.1 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, l3⟩⟩⟩
    · have hlen : p.2.1.length = 0 := by rw [hxs]; simp
      omega
    · have hlen : p.2.1.length = 1 := by rw [hxs]; simp
      omega
    · have hlen : p.2.1.length = 2 := by rw [hxs]; simp
      omega
    · have ha0 : a0 = pointOf H len b 1 := by
        simpa [hxs] using hget 0 (by omega)
      have ha1 : a1 = pointOf H len b 2 := by
        simpa [hxs] using hget 1 (by omega)
      have ha2 : a2 = pointOf H len b 3 := by
        simpa [hxs] using hget 2 (by omega)
      simp only [tripleTarget, hxs, List.headD_cons, List.tail_cons, ha0, ha1, ha2,
        pointOf_eq_encPointFields, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · exact congrArg (fun q : ℕ × ℕ × List Bool => q.2.2) (pointFieldsDecoder.decode_enc _)
      · exact congrArg (fun q : ℕ × ℕ × List Bool => q.2.2) (pointFieldsDecoder.decode_enc _)
      · exact congrArg (fun q : ℕ × ℕ × List Bool => q.2.2) (pointFieldsDecoder.decode_enc _)
  have hseedLen : passSeedLen d p = len.val := by simp [passSeedLen, hp, p]
  have hprobe_true : ∀ beta ∈ Cslib.BitString.enumList len.val,
      probeMatchWord H p beta = true ↔ beta = List.ofFn b := fun beta hmem => by
    have hblen : beta.length = len.val := Cslib.BitString.length_of_mem_enumList hmem
    let β : Cslib.BitString len := fun k => beta[k.val]'(by rw [hblen]; exact k.isLt)
    have hβ : List.ofFn β = beta := List.ext_getElem (by simp [hblen]) (fun _ _ _ => by simp [β])
    have htag : ∀ k : ℕ+,
        (taggedBoolOracle H (encPointFields (p.1, k.val, beta))).take p.1 =
          List.ofFn (H ⟨len, β, k⟩) := fun k => by
      have hq : encPointFields (p.1, k.val, beta) = encodeOracleQueryBits ⟨len, β, k⟩ := by
        dsimp only [p]
        rw [encodeOracleQueryBits_eq_encPointFields, hβ]
      rw [hq, taggedBoolOracle_encodeOracleQueryBits]
      exact List.take_of_length_le (by simp [p])
    have htag1 := htag 1; simp only [PNat.val_ofNat] at htag1
    have htag2 := htag 2; simp only [PNat.val_ofNat] at htag2
    have htag3 := htag 3; simp only [PNat.val_ofNat] at htag3
    unfold probeMatchWord
    rw [htag1, htag2, htag3, htgt]
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hsig : sigOf H len β = sigOf H len b := by
        simp only [sigOf, Prod.mk.injEq]
        exact ⟨List.ofFn_inj.mp h1, List.ofFn_inj.mp h2, List.ofFn_inj.mp h3⟩
      have hβb : β = b := hU hsig
      rw [← hβ, hβb]
    · intro hEq
      have hβb : β = b := List.ofFn_inj.mp (hβ.trans hEq)
      subst hβb
      simp
  let seeds := Cslib.BitString.enumList (passSeedLen d p)
  let flags := seeds.map (probeMatchWord H p)
  let opt := (seeds.zip flags).find? Prod.snd
  have hsome : opt.isSome = true ∧ (opt.getD ([], false)).1 = List.ofFn b := by
    have hmemB : List.ofFn b ∈ seeds := by
      dsimp only [seeds]; rw [hseedLen]; exact Cslib.BitString.mem_enumList.mpr List.length_ofFn
    cases hfind : (seeds.zip flags).find? Prod.snd with
    | none =>
      exfalso
      obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hmemB
      have hilen : i < (seeds.zip flags).length := by simp [flags, hi]
      have hpair : (seeds.zip flags)[i] = (List.ofFn b, true) := by
        simp only [List.getElem_zip, List.getElem_map, hiEq, flags]
        have hmemLen : List.ofFn b ∈ Cslib.BitString.enumList len.val := by
          dsimp only [seeds] at hmemB; rwa [hseedLen] at hmemB
        exact Prod.ext rfl ((hprobe_true (List.ofFn b) hmemLen).mpr rfl)
      have hnone := List.find?_eq_none.mp hfind _ (List.getElem_mem hilen)
      rw [hpair] at hnone
      simp at hnone
    | some pair =>
      have hmemP := List.mem_of_find?_eq_some hfind
      have hpred : pair.2 = true := by simpa using List.find?_some hfind
      obtain ⟨i, hi, hpEq⟩ := List.mem_iff_getElem.mp hmemP
      have hi1 : i < seeds.length := (Nat.lt_min.mp (by simpa [List.length_zip] using hi)).1
      have hbeta : pair.1 = seeds[i] := by
        have := (congrArg Prod.fst hpEq).symm
        simpa [List.getElem_zip] using this
      have hflag : pair.2 = probeMatchWord H p seeds[i] := by
        have := (congrArg Prod.snd hpEq).symm
        simpa [List.getElem_zip, List.getElem_map, flags] using this
      have hmatch : probeMatchWord H p pair.1 = true := by rw [hbeta, ← hflag, hpred]
      have hpair1Mem : pair.1 ∈ Cslib.BitString.enumList len.val := by
        dsimp only [seeds] at hi1 ⊢
        rw [hbeta, ← hseedLen]; exact List.getElem_mem hi1
      simp only [opt, hfind, Option.isSome_some, Option.getD_some, true_and]
      exact (hprobe_true pair.1 hpair1Mem).mp hmatch
  rw [ProbOracleComp.runWith_map]
  unfold expNecProg expNecCore
  simp only [hp, ↓reduceIte, ProbOracleComp.runWith_map]
  rw [ProbOracleComp.runWith_bind]
  unfold expNecSeedScan
  rw [ProbOracleComp.runWith_map, runWith_mapM_count (oracleCountHandler H (ops := 1))
    (res := probeMatchWord H p) (cost := fun _ => 3)
    (fun beta _ s => runWith_probeSeedProg H p beta s) 0, PMF.pure_map, PMF.pure_bind]
  change PMF.map _ (PMF.map _ (ProbOracleComp.runWith (oracleCountHandler H (ops := 1))
      (expNecFinal p opt) (0 + (seeds.map fun _ => 3).sum))) = _
  have hsum : 0 + (seeds.map fun _ => 3).sum = 3 * 2 ^ len.val := by
    simp [seeds, hseedLen, Nat.mul_comm]
  rw [hsum]
  unfold expNecFinal
  split_ifs with h
  swap
  · exact absurd hsome.1 h
  simp only [hsome.2, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    oracleCountHandler, pmf_map_pure, Prod.map_apply, id_eq]
  have hnextQ : encPointFields (p.1, p.2.1.length + 1, List.ofFn b) =
      encodeOracleQueryBits ⟨len, b, ⟨t + 1, Nat.succ_pos t⟩⟩ := by
    dsimp only [p]
    rw [encodeOracleQueryBits_eq_encPointFields, length_history]
    rfl
  rw [hnextQ, taggedBoolOracle_encodeOracleQueryBits]
  have htake : (List.ofFn (H ⟨len, b, ⟨t + 1, Nat.succ_pos t⟩⟩)).take p.1 =
      List.ofFn (H ⟨len, b, ⟨t + 1, Nat.succ_pos t⟩⟩) :=
    List.take_of_length_le (by simp [p])
  rw [htake]
  dsimp only [p]
  rw [length_history]
  rfl

/-! ### Compiled `UniformOracleGenerator` witness & `no_universal_exponent` -/

/-- Explicit deterministic polynomial-query `UniformOracleGenerator` of degree `d` matching
`expNecProg d` on all valid histories (`prop:no-universal-exponent`). -/
noncomputable def expNecGenerator (d : ℕ) :
    { G : UniformOracleGenerator //
      ∀ (H : Oracle) (coins : CoinTape) (len : ℕ+) (hist : List (List Bool)) (rs : List Bool)
        (offset0 : ℕ),
        let st := runHalting G.desc H coins (encodeGenInput len hist rs) offset0
        (decodeGenOutput st.cfg.tapes.output).2 = [] ∧
        st.rawQueries ≤ (hist.length + 1) ^ d ∧
        (expNecPass d (len.val, hist, rs) = false →
          (decodeGenOutput st.cfg.tapes.output).1 = []) ∧
        (H ∈ sigUniqueEvent len → ∀ b : Cslib.BitString len, ∀ hd : 1 ≤ d,
          tauThreshold d hd len ≤ hist.length →
            hist = history (canonicalEnum H len b) hist.length →
              (decodeGenOutput st.cfg.tapes.output).1 =
                pointOf H len b ⟨hist.length + 1, Nat.succ_pos hist.length⟩) ∧
        (∀ coins₂ offset₂,
          decodeGenOutput st.cfg.tapes.output =
          decodeGenOutput (runHalting G.desc H coins₂ (encodeGenInput len hist rs)
            offset₂).cfg.tapes.output) } := by
  classical
  have hEx :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp (isOraclePPTOn_expNecProg d)
  let time := Classical.choose hEx
  have hcomp : ComputesOracleInTimeOn (Operation := Fin 1) genInputEnc genOutputEnc time
      (expNecProg d) := (Classical.choose_spec hEx).2
  let k := Classical.choose hcomp.2
  let hControlEx := Classical.choose_spec hcomp.2
  let Control := Classical.choose hControlEx
  have : Finite Control := Classical.choose (Classical.choose_spec hControlEx)
  have : Fintype Control := Fintype.ofFinite Control
  let machine := Classical.choose (Classical.choose_spec (Classical.choose_spec hControlEx))
  let hmachine := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hControlEx))
  let m' := reindexFinPTM machine
  let e := Fintype.equivFin Control
  have hmMap : ∀ x (t : ℕ), m'.runOracleConfigFrom t (m'.initialConfig x) =
      MultiTapeMachine.Config.mapState e <$>
        machine.runOracleConfigFrom t (machine.initialConfig x) := by
    intro x t
    have hinit : m'.initialConfig x =
        MultiTapeMachine.Config.mapState e (machine.initialConfig x) := by
      refine MultiTapeMachine.Config.ext ?_ rfl
      exact Cfg.ext rfl rfl rfl rfl rfl
    rw [hinit]
    exact MultiTapeMachine.runConfigFrom_mapState (Choose := ReaderT Bool Id)
      (spec := probOracleSpec (fun _ : Fin 1 × List Bool => List Bool)) machine m'
      (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
      (fun g choices => by simp only [Functor.map_map]; rfl)
      (fun op word => ProbOracleComp.query (op, word)) e
      (fun q inp work ans => by
        funext coin
        change (machine.tr (e.symm (e q)) inp work ans coin).mapState e =
          MultiTapeMachine.Action.mapState e (machine.tr q inp work ans coin)
        rw [Equiv.symm_apply_apply])
      t (machine.initialConfig x)
  have hlaw : ∀ (p : GenIn) (State : Type)
      (oracle : Fin 1 × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle (genOutputEnc <$> expNecProg d p) s =
        ProbOracleComp.runWith oracle (m'.runOracle (time p) (genInputEnc p)) s := by
    intro p State oracle s
    have hm1 := (hmachine p State oracle s).1
    rw [runOracle_eq_map, hmMap, Functor.map_map]
    exact hm1
  have hhalt : ∀ (p : GenIn) (State : Type)
      (oracle : Fin 1 × List Bool → StateT State PMF (List Bool)) (s : State) final,
      final ∈ (ProbOracleComp.runWith oracle
        (m'.runOracleConfigFrom (time p) (m'.initialConfig (genInputEnc p))) s).support →
        final.1.tapes.state = none := by
    intro p State oracle s final hf
    rw [hmMap, ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hf
    rcases hf with ⟨⟨f0, s'⟩, hf0, heq⟩
    have hnone := (hmachine p State oracle s).2 (f0, s') hf0
    have hf1 : final.1 = MultiTapeMachine.Config.mapState e f0 := (Prod.mk.inj heq).1.symm
    rw [hf1]
    simp only [MultiTapeMachine.Config.mapState, Cfg.mapState]
    have hnone' : f0.tapes.state = none := hnone
    rw [hnone']
    rfl
  have hhalts_all : ∀ H coins len hist rs offset0,
      HaltsOn (descOfMachine m') H coins (encodeGenInput len hist rs) offset0 := by
    intro H coins len hist rs offset0
    let p : GenIn := (len.val, hist, rs)
    obtain ⟨outWord, qCount, hprog, _, _⟩ := expNecProg_runWith_oracleCount d H p
    exact (runHalting_descOfMachine_of_detOracleTime_query m' H (genInputEnc p)
      (genOutputEnc (outWord, [])) (time p) qCount (genOutputEnc <$> expNecProg d p)
      (hlaw p) (hhalt p) hprog coins offset0).1
  have hhaltsInt : ∀ (H : Oracle) (coins : CoinTape) (len : ℕ+)
      (revHist : List (List Bool)), HaltsInteractive (descOfMachine m') H coins len revHist := by
    intro H coins len revHist
    induction revHist with
    | nil => exact hhalts_all H coins len [] [] 0
    | cons x rest ih => exact ⟨ih, hhalts_all H coins len _ _ _⟩
  let G : UniformOracleGenerator :=
    { desc := descOfMachine m'
      halts := fun H coins len hist _ => hhaltsInt H coins len hist.reverse }
  refine ⟨G, fun H coins len hist rs offset0 => ?_⟩
  let p : GenIn := (len.val, hist, rs)
  obtain ⟨outWord, qCount, hprog, hqLe, hfail⟩ := expNecProg_runWith_oracleCount d H p
  have hdecAt : ∀ coins' offset', decodeGenOutput
      (runHalting G.desc H coins' (encodeGenInput len hist rs) offset').cfg.tapes.output =
      (outWord, []) := fun coins' offset' => by
    have hrun' := runHalting_descOfMachine_of_detOracleTime_query m' H (genInputEnc p)
      (genOutputEnc (outWord, [])) (time p) qCount (genOutputEnc <$> expNecProg d p)
      (hlaw p) (hhalt p) hprog coins' offset'
    rw [decodeGenOutput_eq]
    change genOutputDecoder.decode ((runHalting (descOfMachine m') H coins'
      ((genInputEnc p).map Bool.toNat) offset').cfg.tapes.output.map (· != 0)) = (outWord, [])
    rw [hrun'.2.1]
    exact (Decoder.pair Decoder.bits Decoder.bits).decode_enc (outWord, [])
  have hrun := runHalting_descOfMachine_of_detOracleTime_query m' H (genInputEnc p)
    (genOutputEnc (outWord, [])) (time p) qCount (genOutputEnc <$> expNecProg d p)
    (hlaw p) (hhalt p) hprog coins offset0
  have hdec := hdecAt coins offset0
  refine ⟨by rw [hdec], ?_, fun hf => by rw [hdec, hfail hf], fun hU b hd htau hhist => ?_,
      fun coins₂ offset₂ => (hdecAt coins offset0).trans (hdecAt coins₂ offset₂).symm⟩
  · have hq : (runHalting G.desc H coins (encodeGenInput len hist rs) offset0).rawQueries =
        qCount := hrun.2.2
    exact hq.trans_le hqLe
  · have hcorr := expNecProg_correct_on_sigUnique hd hU b htau rs
    have hhistRev : p = (len.val, history (canonicalEnum H len b) hist.length, rs) := by
      simp [p, ← hhist]
    rw [← hhistRev] at hcorr
    have heqPMF := hprog.symm.trans hcorr
    have hpairEq : (genOutputEnc (outWord, []), qCount) =
        (genOutputEnc (pointOf H len b ⟨hist.length + 1, Nat.succ_pos hist.length⟩, []),
          3 * 2 ^ len.val + 1) := by
      have hm : (genOutputEnc (outWord, []), qCount) ∈
          (PMF.pure (genOutputEnc (pointOf H len b ⟨hist.length + 1, Nat.succ_pos hist.length⟩, []),
            3 * 2 ^ len.val + 1)).support := by
        rw [← heqPMF, PMF.support_pure, Set.mem_singleton_iff]
      simpa using hm
    have houtEq : outWord = pointOf H len b ⟨hist.length + 1, Nat.succ_pos hist.length⟩ :=
      (Prod.mk.inj (genOutputEnc.injective (Prod.mk.inj hpairEq).1)).1
    rw [hdec, houtEq]

theorem expNecGenerator_isPolyQuery (d : ℕ) :
    IsPolyQueryGenerator (expNecGenerator d).1 := by
  refine ⟨d, fun _ => 1, polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ => le_rfl⟩,
    fun H coins len hist _ => ?_⟩
  rcases hrev : hist.reverse with _ | ⟨x, rest⟩
  · have hnil : hist = [] := by simpa using congrArg List.reverse hrev
    subst hnil
    have hq := ((expNecGenerator d).2 H coins len [] [] 0).2.1
    rw [interactiveRoundRawQueries_eq, List.reverse_nil, interactiveRunRev_nil]
    dsimp only
    simpa using hq
  · let prev := interactiveRunRev (expNecGenerator d).1.desc H coins len rest
    have hq := ((expNecGenerator d).2 H coins len (x :: rest).reverse
      prev.nextState prev.nextOffset).2.1
    have hlenRev : (x :: rest).reverse.length = hist.length := by rw [← hrev]; simp
    rw [hlenRev] at hq
    rw [interactiveRoundRawQueries_eq, hrev, interactiveRunRev_cons]
    dsimp only
    simpa using hq

private theorem nil_notMem_langOf (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) :
    ([] : List Bool) ∉ langOf H len b := by
  rintro ⟨i, hi⟩
  exact pointOf_ne_nil H len b i hi

/-- **No generator-independent exponent (`prop:no-universal-exponent`)**:
for every `c₀ > 0`, there exists a deterministic uniform polynomial-query oracle generator `G` such
that, almost surely over `H`, for all sufficiently large `λ` and every `b ∈ {0, 1}^λ` (and every
coin tape `coins`), `mist(G, L_b, σ_b) < 2^{c₀ λ}`. -/
theorem no_universal_exponent {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ G : UniformOracleGenerator,
      IsPolyQueryGenerator G ∧
      (∀ (H : Oracle) (coins₁ coins₂ : CoinTape) (len : ℕ+) (hist : List (List Bool))
        (rs : List Bool) (offset₁ offset₂ : ℕ),
        decodeGenOutput (runHalting G.desc H coins₁ (encodeGenInput len hist rs)
          offset₁).cfg.tapes.output =
        decodeGenOutput (runHalting G.desc H coins₂ (encodeGenInput len hist rs)
          offset₂).cfg.tapes.output) ∧
      oracleMeasure { H : Oracle | ∃ Λ : ℕ, ∀ len : ℕ+, Λ ≤ len.val →
        ∀ (b : Cslib.BitString len) (coins : CoinTape),
          ∃ K : ℕ,
            mistakesTotal (langOf H len b) (canonicalEnum H len b)
              (generatorOutputs G H coins len (canonicalEnum H len b)) = K ∧
            (K : ℝ) < (2 : ℝ) ^ (c₀ * (len : ℝ)) } = 1 := by
  obtain ⟨d, hd, Λ₀, hΛ₀⟩ := tauThreshold_eventually_lt_two_pow hc₀
  let G := (expNecGenerator d).1
  have hGprop := (expNecGenerator d).2
  refine ⟨G, expNecGenerator_isPolyQuery d,
    fun H coins₁ coins₂ len hist rs o₁ o₂ => (hGprop H coins₁ len hist rs o₁).2.2.2.2 coins₂ o₂,
    ?_⟩
  · let E₀ : Set Oracle := { H : Oracle | ∀ᶠ n : ℕ in Filter.atTop,
      H ∈ sigUniqueEvent ⟨n + 1, Nat.succ_pos n⟩ }
    have hsub : E₀ ⊆ { H : Oracle | ∃ Λ : ℕ, ∀ len : ℕ+, Λ ≤ len.val →
        ∀ (b : Cslib.BitString len) (coins : CoinTape),
          ∃ K : ℕ,
            mistakesTotal (langOf H len b) (canonicalEnum H len b)
              (generatorOutputs G H coins len (canonicalEnum H len b)) = K ∧
            (K : ℝ) < (2 : ℝ) ^ (c₀ * (len : ℝ)) } := by
      intro H hHE₀
      rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at hHE₀
      obtain ⟨N₁, hN₁⟩ := hHE₀
      refine ⟨max (N₁ + 1) Λ₀, fun len hlen b coins => ?_⟩
      have hU : H ∈ sigUniqueEvent len := by
        have h1 : N₁ ≤ len.val - 1 := by have := le_trans (le_max_left _ _) hlen; omega
        have hmk : (⟨len.val - 1 + 1, Nat.succ_pos (len.val - 1)⟩ : ℕ+) = len :=
          PNat.eq (Nat.sub_add_cancel len.pos)
        exact hmk ▸ hN₁ (len.val - 1) h1
      let K := tauThreshold d hd len
      refine ⟨K, ?_, hΛ₀ len (le_trans (le_max_right _ _) hlen)⟩
      refine finite_burn_in_mistakesTotal fun t => ?_
      have hround : generatorOutputs G H coins len (canonicalEnum H len b) t =
          if t < K then [] else pointOf H len b ⟨t + 1, Nat.succ_pos t⟩ := by
        rw [generatorOutputs_eq, interactiveOutput_eq]
        have hlenHist : (history (canonicalEnum H len b) t).length = t := length_history _ t
        by_cases hlt : t < K
        · have hpassFalse : ∀ rs : List Bool,
              expNecPass d (len.val, history (canonicalEnum H len b) t, rs) = false := by
            intro rs
            by_contra hnt
            have htr : expNecPass d (len.val, history (canonicalEnum H len b) t, rs) = true := by
              cases hb : expNecPass d (len.val, history (canonicalEnum H len b) t, rs)
              · exact absurd hb hnt
              · rfl
            have hle : K ≤ t := by
              rw [← hlenHist]
              exact (expNecPass_eq_true_iff d hd len _ _).mp htr
            omega
          simp only [hlt, ↓reduceIte]
          rcases hrev : (history (canonicalEnum H len b) t).reverse with _ | ⟨x, rest⟩
          · have hnil : history (canonicalEnum H len b) t = [] := by
              simpa using congrArg List.reverse hrev
            have h0 : t = 0 := by rw [← hlenHist, hnil, List.length_nil]
            subst h0
            rw [interactiveRunRev_nil]
            dsimp only
            exact (hGprop H coins len [] [] 0).2.2.1 (by simpa using hpassFalse [])
          · have hback : (x :: rest).reverse = history (canonicalEnum H len b) t := by
              rw [← hrev, List.reverse_reverse]
            let prev := interactiveRunRev G.desc H coins len rest
            rw [interactiveRunRev_cons]
            dsimp only
            exact (hGprop H coins len (x :: rest).reverse prev.nextState prev.nextOffset).2.2.1
              (hback ▸ hpassFalse prev.nextState)
        · have hge : K ≤ t := Nat.le_of_not_lt hlt
          simp only [hlt, ↓reduceIte]
          rcases hrev : (history (canonicalEnum H len b) t).reverse with _ | ⟨x, rest⟩
          · have hnil : history (canonicalEnum H len b) t = [] := by
              simpa using congrArg List.reverse hrev
            have h0 : t = 0 := by rw [← hlenHist, hnil, List.length_nil]
            have h3 : 3 ≤ K := (tauThreshold_le_iff hd len K).mp le_rfl |>.1
            omega
          · have hback : (x :: rest).reverse = history (canonicalEnum H len b) t := by
              rw [← hrev, List.reverse_reverse]
            let prev := interactiveRunRev G.desc H coins len rest
            rw [interactiveRunRev_cons]
            dsimp only
            have hsucc : (⟨(x :: rest).reverse.length + 1,
                Nat.succ_pos _⟩ : ℕ+) = ⟨t + 1, Nat.succ_pos t⟩ :=
              PNat.eq (by rw [hback, hlenHist])
            rw [← hsucc]
            exact (hGprop H coins len (x :: rest).reverse
                prev.nextState prev.nextOffset).2.2.2.1
              hU b hd (by rw [hback, hlenHist]; exact hge) (by rw [hback, hlenHist])
      rw [hround]
      split_ifs with hlt
      · exact mistakeIndicator_of_notMem (fun h => nil_notMem_langOf H len b h.1)
      · have hinL : pointOf H len b ⟨t + 1, Nat.succ_pos t⟩ ∈ langOf H len b :=
          ⟨⟨t + 1, Nat.succ_pos t⟩, rfl⟩
        have hnotRev : pointOf H len b ⟨t + 1, Nat.succ_pos t⟩ ∉
            revealedSet (canonicalEnum H len b) t := by
          rintro ⟨k, hkle, hkEq⟩
          have hk : k = ⟨t + 1, Nat.succ_pos t⟩ := pointOf_injective H len b hkEq
          have hkv : k.val = t + 1 := congrArg PNat.val hk
          omega
        exact mistakeIndicator_of_mem ⟨hinL, hnotRev⟩
    exact le_antisymm prob_le_one (oracleMeasure_sigUniqueEventually_eq_one ▸ measure_mono hsub)

end Papers.arxiv_2608_05029
