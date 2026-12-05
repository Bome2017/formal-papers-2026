module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.FiniteConfiguration
public import Papers.arxiv_2608_19158.ComplexityClasses

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.GetD

/-!
# Coin- and Answer-Indexed Deterministic Replay of Clocked Oracle PTMs

This module expresses the acceptance probability of any canonical clocked oracle PTM
`code : OraclePTMCode` on oracle `O` and input `x` as the uniform average over `T(|x|)`-bit coin
strings of a deterministic finite-configuration replay (`coinOracleRunFrom`), and proves
polynomial-time computability of the step-query extractor `ptmStepQueryFn` and final acceptance
predicate `ptmFinalAcceptFn` used in `OracleBPPSubsetBQP.lean` to prove
`PromiseBPP^O ⊆ PromiseBQP^O`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.coinPendingQuery`, `coinPendingRequest`, `coinReplyStep`,
  `coinReplayFrom`, `coinOracleRunFrom`, `coinOracleAnsFrom`: coin- and reply-indexed replay.
* `Papers.arxiv_2608_19158.coinLazyStep`, `coinLazyRunFrom`, `ptmLazyAccept`: deterministic
  lazy-random-oracle simulation over explicit coin and fresh-reply tapes.
* `Papers.arxiv_2608_19158.ptmSimClock`, `ptmSimBaseWidth`, `ptmStepQueryFn`,
  `ptmFinalAcceptFn`: polynomial-time step-query and final-acceptance functions on raw bitstrings.

## Main results

* `Papers.arxiv_2608_19158.oraclePTMCode_acceptProb_eq_avg_replay`: exact average-over-coins
  identity for `OraclePTMCode.acceptProb`.
* `Papers.arxiv_2608_19158.computableInPolyTime_ptmStepQueryFn`,
  `Papers.arxiv_2608_19158.computableInPolyTime_ptmFinalAcceptFn`,
  `Papers.arxiv_2608_19158.computableInPolyTime_ptmLazyAccept`: polynomial-time certificates.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Probability Cslib.BitString
open Turing Turing.MultiTapeTM Turing.MultiTapeMachine

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Coin- and Answer-Indexed Deterministic Replay -/

section CoinReplay

variable {k : ℕ} {Control Operation : Type} [DecidableEq Operation]
  (machine : MultiTapePTM k Bool Control Operation)

/-- Next query channel and state of `machine` on finite configuration `cfg` with coin `coin`. -/
def coinPendingQuery (cfg : FiniteConfig k Bool Control Operation) (coin : Bool) :
    Option (Operation × Control) :=
  match cfg.tapes.state.map fun control ↦
    machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols coin with
  | some (.query op next) => some (op, next)
  | _ => none

/-- Request word of the pending query of `machine` on `(cfg, coin)`, or `[]`. -/
def coinPendingRequest (cfg : FiniteConfig k Bool Control Operation) (coin : Bool) : List Bool :=
  match coinPendingQuery machine cfg coin with
  | some (op, _) => (cfg.channels op).1
  | none => []

/-- Next configuration if the instruction on `(cfg, coin)` is local; unchanged otherwise. -/
def coinLocalStep (cfg : FiniteConfig k Bool Control Operation) (coin : Bool) :
    FiniteConfig k Bool Control Operation :=
  match cfg.tapes.state.map fun control ↦
    machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols coin with
  | some (.step action symbol move) => cfg.step action symbol move
  | _ => cfg

/-- Install a one-bit oracle reply `ans` if the instruction on `(cfg, coin)` is a query. -/
def coinReceiveBit (cfg : FiniteConfig k Bool Control Operation) (coin ans : Bool) :
    FiniteConfig k Bool Control Operation :=
  match coinPendingQuery machine cfg coin with
  | some (op, next) => cfg.receive op next [ans]
  | none => cfg

/-- Execute one instruction of `machine` using explicit coin `p.1` and reply bit `p.2`. -/
def coinReplyStep (cfg : FiniteConfig k Bool Control Operation) (p : Bool × Bool) :
    FiniteConfig k Bool Control Operation :=
  if (coinPendingQuery machine cfg p.1).isSome then coinReceiveBit machine cfg p.1 p.2
  else coinLocalStep machine cfg p.1

/-- Replay a trace of `(coin, reply)` pairs from `cfg`. -/
def coinReplayFrom (cfg : FiniteConfig k Bool Control Operation) (trace : List (Bool × Bool)) :
    FiniteConfig k Bool Control Operation :=
  trace.foldl (coinReplyStep machine) cfg

/-- One instruction against oracle `O` using explicit coin `coin`. -/
def coinOracleStep (O : Oracle) (cfg : FiniteConfig k Bool Control Operation) (coin : Bool) :
    FiniteConfig k Bool Control Operation :=
  coinReplyStep machine cfg (coin,
    if (coinPendingQuery machine cfg coin).isSome then O (coinPendingRequest machine cfg coin)
    else false)

lemma coinOracleStep_eq (O : Oracle) (cfg : FiniteConfig k Bool Control Operation) (coin : Bool) :
    coinOracleStep machine O cfg coin =
      coinReplyStep machine cfg (coin,
        if (coinPendingQuery machine cfg coin).isSome then O (coinPendingRequest machine cfg coin)
        else false) := by rfl

/-- Run `machine` deterministically on finite storage against oracle `O` along coin list `coins`. -/
def coinOracleRunFrom (O : Oracle) (cfg : FiniteConfig k Bool Control Operation)
    (coins : List Bool) : FiniteConfig k Bool Control Operation :=
  coins.foldl (coinOracleStep machine O) cfg

lemma coinOracleRunFrom_nil (O : Oracle) (cfg : FiniteConfig k Bool Control Operation) :
    coinOracleRunFrom machine O cfg [] = cfg := by rfl

lemma coinOracleRunFrom_cons (O : Oracle) (cfg : FiniteConfig k Bool Control Operation)
    (coin : Bool) (rest : List Bool) :
    coinOracleRunFrom machine O cfg (coin :: rest) =
      coinOracleRunFrom machine O (coinOracleStep machine O cfg coin) rest := by rfl

/-- Canonical list of instruction-indexed oracle reply bits along coin list `coins`. -/
def coinOracleAnsFrom (O : Oracle) :
    FiniteConfig k Bool Control Operation → List Bool → List Bool
  | _, [] => []
  | cfg, coin :: rest =>
    let ans :=
      if (coinPendingQuery machine cfg coin).isSome then O (coinPendingRequest machine cfg coin)
      else false
    ans :: coinOracleAnsFrom O (coinReplyStep machine cfg (coin, ans)) rest

lemma length_coinOracleAnsFrom (O : Oracle) (cfg : FiniteConfig k Bool Control Operation)
    (coins : List Bool) :
    (coinOracleAnsFrom machine O cfg coins).length = coins.length := by
  induction coins generalizing cfg with
  | nil => rfl
  | cons coin rest ih => simp [coinOracleAnsFrom, ih]

lemma coinOracleRunFrom_of_halted (O : Oracle) {cfg : FiniteConfig k Bool Control Operation}
    (h : cfg.tapes.state = none) (coins : List Bool) :
    coinOracleRunFrom machine O cfg coins = cfg := by
  induction coins with
  | nil => rfl
  | cons coin rest ih =>
    have hstep : coinOracleStep machine O cfg coin = cfg := by
      simp [coinOracleStep, coinReplyStep, coinPendingQuery, coinLocalStep, h]
    simpa [coinOracleRunFrom, List.foldl_cons, hstep] using ih

lemma spaceBound_coinReplyStep {inputSize steps : ℕ}
    {cfg : FiniteConfig k Bool Control Operation}
    (h : FiniteConfig.SpaceBound inputSize steps 1 cfg) (p : Bool × Bool) :
    FiniteConfig.SpaceBound inputSize (steps + 1) 1 (coinReplyStep machine cfg p) := by
  cases hs : cfg.tapes.state with
  | none =>
    have hst : coinReplyStep machine cfg p = cfg := by
      simp [coinReplyStep, coinPendingQuery, coinLocalStep, hs]
    rw [hst]
    exact h.mono le_rfl (Nat.le_succ steps) le_rfl
  | some control =>
    cases htr : machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols p.1 with
    | step action symbol move =>
      have hst : coinReplyStep machine cfg p = cfg.step action symbol move := by
        simp [coinReplyStep, coinPendingQuery, coinLocalStep, hs, htr]
      rw [hst]
      exact h.step action symbol move
    | query op next =>
      have hst : coinReplyStep machine cfg p = cfg.receive op next [p.2] := by
        simp [coinReplyStep, coinPendingQuery, coinReceiveBit, hs, htr]
      rw [hst]
      exact h.receive op next [p.2] le_rfl

lemma spaceBound_coinReplayFrom {inputSize steps : ℕ}
    {cfg : FiniteConfig k Bool Control Operation}
    (h : FiniteConfig.SpaceBound inputSize steps 1 cfg) (trace : List (Bool × Bool)) :
    FiniteConfig.SpaceBound inputSize (steps + trace.length) 1
      (coinReplayFrom machine cfg trace) := by
  induction trace generalizing steps cfg with
  | nil => simpa [coinReplayFrom] using h
  | cons p rest ih =>
    simpa only [coinReplayFrom, List.foldl_cons, List.length_cons, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using ih (spaceBound_coinReplyStep machine h p)

omit [DecidableEq Operation] in
lemma length_coinPendingRequest_le {inputSize steps answerSize : ℕ}
    {cfg : FiniteConfig k Bool Control Operation}
    (h : FiniteConfig.SpaceBound inputSize steps answerSize cfg) (coin : Bool) :
    (coinPendingRequest machine cfg coin).length ≤ steps := by
  unfold coinPendingRequest
  cases coinPendingQuery machine cfg coin with
  | none => simp
  | some p => exact h.query p.1

/-- Extract `steps` pairs `(coins.getD i false, ans.getD i false)` for `i < steps`. -/
def pairSlice (coins ans : List Bool) (steps : ℕ) : List (Bool × Bool) :=
  (List.range steps).map fun i ↦ (coins.getD i false, ans.getD i false)

lemma pairSlice_eq (coins ans : List Bool) (steps : ℕ) :
    pairSlice coins ans steps =
      (List.range steps).map fun i ↦ (coins.getD i false, ans.getD i false) := by rfl

lemma length_pairSlice (coins ans : List Bool) (steps : ℕ) :
    (pairSlice coins ans steps).length = steps := by
  simp [pairSlice]

lemma coinReplayFrom_pairSlice_oracleAns (O : Oracle)
    (cfg : FiniteConfig k Bool Control Operation) (coins : List Bool) (t : ℕ)
    (ht : t ≤ coins.length) :
    coinReplayFrom machine cfg (pairSlice coins (coinOracleAnsFrom machine O cfg coins) t) =
      coinOracleRunFrom machine O cfg (coins.take t) := by
  induction t generalizing cfg coins with
  | zero => simp [pairSlice, coinReplayFrom, coinOracleRunFrom]
  | succ t ih =>
    cases coins with
    | nil => simp at ht
    | cons coin rest =>
      have htake : (coin :: rest).take (t + 1) = coin :: rest.take t := rfl
      set ans0 : Bool :=
        if (coinPendingQuery machine cfg coin).isSome then O (coinPendingRequest machine cfg coin)
        else false
      have hnext_cfg : coinReplyStep machine cfg (coin, ans0) = coinOracleStep machine O cfg coin :=
        rfl
      have hans_cons : coinOracleAnsFrom machine O cfg (coin :: rest) =
          ans0 :: coinOracleAnsFrom machine O (coinOracleStep machine O cfg coin) rest := by
        simp [coinOracleAnsFrom, ans0, coinOracleStep]
      have hps : pairSlice (coin :: rest) (coinOracleAnsFrom machine O cfg (coin :: rest)) (t + 1) =
          (coin, ans0) ::
          pairSlice rest
            (coinOracleAnsFrom machine O (coinOracleStep machine O cfg coin) rest) t := by
        rw [hans_cons]
        unfold pairSlice
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
      rw [htake, hps, coinReplayFrom, List.foldl_cons, hnext_cfg, coinOracleRunFrom,
        List.foldl_cons]
      exact ih (coinOracleStep machine O cfg coin) rest (by simpa using ht)

lemma getD_coinOracleAnsFrom (O : Oracle) (cfg : FiniteConfig k Bool Control Operation)
    (coins : List Bool) {t : ℕ} (ht : t < coins.length) :
    (coinOracleAnsFrom machine O cfg coins).getD t false =
      let cfg_t := coinOracleRunFrom machine O cfg (coins.take t)
      let c_t := coins.getD t false
      if (coinPendingQuery machine cfg_t c_t).isSome then
        O (coinPendingRequest machine cfg_t c_t)
      else false := by
  induction t generalizing cfg coins with
  | zero =>
    cases coins with
    | nil => simp at ht
    | cons coin rest =>
      simp [coinOracleAnsFrom, coinOracleRunFrom]
  | succ t ih =>
    cases coins with
    | nil => simp at ht
    | cons coin rest =>
      simpa [coinOracleAnsFrom, coinOracleRunFrom, coinOracleStep] using
        ih (coinOracleStep machine O cfg coin) rest (by simpa using ht)

end CoinReplay

/-- Exact PMF equality between `MultiTapeMachine.runFrom` against `oracleHandler O` and uniform
averaging of `coinOracleRunFrom` over all `fuel`-bit coin strings. -/
private lemma runFrom_oracleHandler_pmf {k q : ℕ} (machine : MultiTapePTM k Bool (Fin q) Unit)
    (O : Oracle) (fuel : ℕ) {cfg_f : FiniteConfig k Bool (Fin q) Unit}
    {cfg_n : Config k Bool (Fin q) Unit cfg_f.tapes.input}
    (hrep : cfg_f.Represents cfg_n) (out : List Bool) :
    (((ProbOracleComp.runWith (oracleHandler O)
      (MultiTapeMachine.runFrom machine
        (fun choices ↦ choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op w ↦ ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) (op, w))
        fuel cfg_n) ()).map Prod.fst) out).toReal =
      ((Finset.univ.filter fun r : Fin fuel → Bool ↦
        (coinOracleRunFrom machine O cfg_f (List.ofFn r)).tapes.output = out).card : ℝ) /
      (2 : ℝ) ^ fuel := by
  induction fuel generalizing cfg_f with
  | zero =>
    have hrun : MultiTapeMachine.runFrom machine
        (fun choices ↦ choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op w ↦ ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) (op, w))
        0 cfg_n = pure cfg_n.tapes.output := by
      simp [MultiTapeMachine.runFrom, MultiTapeMachine.runConfigFrom]
    rw [hrun, ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [PMF.pure_apply, pow_zero, div_one, coinOracleRunFrom, List.ofFn_zero, List.foldl_nil]
    rw [hrep.tapes.output]
    by_cases hout : out = cfg_n.tapes.output
    · subst hout; simp
    · have hne : cfg_n.tapes.output ≠ out := Ne.symm hout
      simp [hout, hne]
  | succ fuel ih =>
    cases hs : cfg_n.tapes.state with
    | none =>
      have hsf : cfg_f.tapes.state = none := hrep.tapes.state.trans hs
      have hrun : MultiTapeMachine.runFrom machine
          (fun choices ↦ choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
          (fun op w ↦ ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) (op, w))
          (fuel + 1) cfg_n = pure cfg_n.tapes.output := by
        simp [MultiTapeMachine.runFrom, MultiTapeMachine.runConfigFrom, hs]
      rw [hrun, ProbOracleComp.runWith_pure, PMF.pure_map]
      simp only [PMF.pure_apply, coinOracleRunFrom_of_halted machine O hsf, hrep.tapes.output]
      by_cases hout : out = cfg_n.tapes.output
      · subst hout
        simp only [↓reduceIte, ENNReal.toReal_one, Finset.filter_true, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
        exact (div_self (by positivity)).symm
      · have hne : cfg_n.tapes.output ≠ out := Ne.symm hout
        simp [hout, hne]
    | some state =>
      have hsf : cfg_f.tapes.state = some state := hrep.tapes.state.trans hs
      let branch (b : Bool) : WordOracleComp Unit (List Bool) :=
        match machine.tr state cfg_n.tapes.inputSymbol cfg_n.tapes.workTapeSymbols
            cfg_n.answerSymbols b with
        | .step action symbol move =>
          MultiTapeMachine.runFrom machine
            (fun choices ↦ choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
            (fun op w ↦ ProbOracleComp.query
              (spec := fun _ : Unit × List Bool ↦ List Bool) (op, w))
            fuel (cfg_n.step action symbol move)
        | .query op next =>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool)
            (op, (cfg_n.channels op).queryBuffer) >>= fun ans ↦
            MultiTapeMachine.runFrom machine
              (fun choices ↦ choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
              (fun op w ↦ ProbOracleComp.query
                (spec := fun _ : Unit × List Bool ↦ List Bool) (op, w))
              fuel (cfg_n.receive op next ans)
      have hstep_run : MultiTapeMachine.runFrom machine
          (fun choices ↦ choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
          (fun op w ↦ ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) (op, w))
          (fuel + 1) cfg_n =
          ProbOracleComp.sample (ProbComp.uniform Bool) >>= branch := by
        simp only [MultiTapeMachine.runFrom, MultiTapeMachine.runConfigFrom, hs, bind_map_left,
          map_bind]
        congr 1 with b
        dsimp only [branch]
        cases machine.tr state cfg_n.tapes.inputSymbol cfg_n.tapes.workTapeSymbols
            cfg_n.answerSymbols b with
        | step action symbol move => rfl
        | query op next => simp only [map_bind]; rfl
      have hbranch (b : Bool) :
          (((ProbOracleComp.runWith (oracleHandler O) (branch b) ()).map Prod.fst) out).toReal =
            ((Finset.univ.filter fun r : Fin fuel → Bool ↦
              (coinOracleRunFrom machine O (coinOracleStep machine O cfg_f b)
                (List.ofFn r)).tapes.output = out).card : ℝ) / (2 : ℝ) ^ fuel := by
        dsimp only [branch]
        have hobs :
            machine.tr state cfg_f.tapes.inputSymbol cfg_f.tapes.workTapeSymbols
              cfg_f.answerSymbols b =
            machine.tr state cfg_n.tapes.inputSymbol cfg_n.tapes.workTapeSymbols
              cfg_n.answerSymbols b := by
          rw [hrep.tapes.inputSymbol, hrep.tapes.workTapeSymbols, hrep.answerSymbols]
        cases htr : machine.tr state cfg_n.tapes.inputSymbol cfg_n.tapes.workTapeSymbols
            cfg_n.answerSymbols b with
        | step action symbol move =>
          have hstep : coinOracleStep machine O cfg_f b = cfg_f.step action symbol move := by
            simp [coinOracleStep, coinReplyStep, coinPendingQuery, coinLocalStep, hsf, hobs, htr]
          rw [hstep]
          exact ih (hrep.step action symbol move)
        | query op next =>
          have hstep : coinOracleStep machine O cfg_f b =
              cfg_f.receive op next [O (cfg_n.channels op).queryBuffer] := by
            simp [coinOracleStep, coinReplyStep, coinPendingQuery, coinPendingRequest,
              coinReceiveBit, hsf, hobs, htr, hrep.queries op]
          rw [hstep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            oracleHandler_apply, PMF.pure_bind]
          exact ih (hrep.receive op next [O (cfg_n.channels op).queryBuffer])
      have hpmf_avg :
          (((ProbOracleComp.runWith (oracleHandler O)
            (ProbOracleComp.sample (ProbComp.uniform Bool) >>= branch) ()).map Prod.fst)
              out).toReal =
          (((((ProbOracleComp.runWith (oracleHandler O) (branch false) ()).map Prod.fst)
              out).toReal) +
            ((((ProbOracleComp.runWith (oracleHandler O) (branch true) ()).map Prod.fst)
              out).toReal)) / 2 := by
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
          PMF.bind_map, PMF.map_bind]
        simp only [PMF.bind_apply, Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
          Nat.cast_ofNat, tsum_fintype, Fintype.sum_bool, Function.comp_apply]
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
          (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul]
        norm_num
        ring
      rw [hstep_run, hpmf_avg, hbranch false, hbranch true]
      have hcard :
          (Finset.univ.filter fun r : Fin (fuel + 1) → Bool ↦
            (coinOracleRunFrom machine O cfg_f (List.ofFn r)).tapes.output = out).card =
          (Finset.univ.filter fun r : Fin fuel → Bool ↦
            (coinOracleRunFrom machine O (coinOracleStep machine O cfg_f false)
              (List.ofFn r)).tapes.output = out).card +
          (Finset.univ.filter fun r : Fin fuel → Bool ↦
            (coinOracleRunFrom machine O (coinOracleStep machine O cfg_f true)
              (List.ofFn r)).tapes.output = out).card := by
        let e : (Bool × (Fin fuel → Bool)) ≃ (Fin (fuel + 1) → Bool) :=
          Fin.consEquiv (fun _ ↦ Bool)
        have hstep_cons (b : Bool) (r : Fin fuel → Bool) :
            coinOracleRunFrom machine O cfg_f (List.ofFn (e (b, r))) =
              coinOracleRunFrom machine O (coinOracleStep machine O cfg_f b) (List.ofFn r) := by
          have hof : List.ofFn (e (b, r)) = b :: List.ofFn r := by
            simp [e, List.ofFn_succ]
          rw [hof, coinOracleRunFrom, List.foldl_cons, coinOracleRunFrom]
        have hbij : (Finset.univ.filter fun r : Fin (fuel + 1) → Bool ↦
              (coinOracleRunFrom machine O cfg_f (List.ofFn r)).tapes.output = out).card =
            (Finset.univ.filter fun p : Bool × (Fin fuel → Bool) ↦
              (coinOracleRunFrom machine O (coinOracleStep machine O cfg_f p.1)
                (List.ofFn p.2)).tapes.output = out).card := by
          refine Finset.card_bij' (fun r _ ↦ e.symm r) (fun p _ ↦ e p) ?_ ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            rw [← hstep_cons]
            simpa using hr
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            rw [hstep_cons]; exact hp
          · intro r _; exact e.apply_symm_apply r
          · intro p _; exact e.symm_apply_apply p
        rw [hbij, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool,
          ← Finset.card_filter, ← Finset.card_filter, add_comm]
      rw [hcard, Nat.cast_add, pow_succ]
      ring

/-- Exact average-over-coins formula for `OraclePTMCode.acceptProb`. -/
theorem oraclePTMCode_acceptProb_eq_avg_replay (code : OraclePTMCode) (O : Oracle)
    (x : List Bool) :
    code.acceptProb O x =
      ((Finset.univ.filter fun r : Fin (code.c * (x.length + 1) ^ code.d) → Bool ↦
        (coinOracleRunFrom code.machine O (FiniteConfig.init code.machine.initial x)
          (List.ofFn r)).tapes.output = encBool true).card : ℝ) /
      (2 : ℝ) ^ (code.c * (x.length + 1) ^ code.d) := by
  rw [OraclePTMCode.acceptProb_eq]
  exact runFrom_oracleHandler_pmf code.machine O (code.c * (x.length + 1) ^ code.d)
    (FiniteConfig.represents_init code.machine.initial x) (encBool true)

/-! ### Part 2: Polynomial-Time Certificates for Coin-Indexed Replay -/

section PolyTime

variable {k : ℕ} {Control Operation : Type} [DecidableEq Operation]
  [Finite Control] [Fintype Operation] (machine : MultiTapePTM k Bool Control Operation)

private def coinObserve (cfg : FiniteConfig k Bool Control Operation) (coin : Bool) :
    Option Control × Option Bool × (Fin k → Option Bool) × (Operation → Option Bool) × Bool :=
  (cfg.tapes.state, cfg.tapes.inputSymbol, cfg.tapes.workTapeSymbols, cfg.answerSymbols, coin)

omit [DecidableEq Operation] in
private lemma coinObserve_pt :
    ComputableInPolyTime
      (fun p : FiniteConfig k Bool Control Operation × Bool ↦ coinObserve p.1 p.2)
      (encPair encFiniteConfig encBool)
      (encPair (encFinite (Option Control))
        (encPair (encFinEnum (Option Bool))
          (encPair (encFinEnum (Fin k → Option Bool))
            (encPair (encFinite (Operation → Option Bool)) encBool)))) := by
  unfold coinObserve
  fun_prop

omit [DecidableEq Operation] in
private lemma coinInstruction_pt :
    ComputableInPolyTime
      (fun p : FiniteConfig k Bool Control Operation × Bool ↦
        (p.1.tapes.state.map fun control ↦
          machine.tr control p.1.tapes.inputSymbol p.1.tapes.workTapeSymbols
            p.1.answerSymbols p.2 :
          Option (MultiTapeMachine.Action k Bool Control Operation)))
      (encPair encFiniteConfig encBool)
      (encFinite (Option (MultiTapeMachine.Action k Bool Control Operation))) := by
  refine ((ComputableInPolyTime.of_finite
    (fun obs : Option Control × Option Bool × (Fin k → Option Bool) ×
        (Operation → Option Bool) × Bool ↦
      (obs.1.map fun control ↦
        machine.tr control obs.2.1 obs.2.2.1 obs.2.2.2.1 obs.2.2.2.2 :
        Option (MultiTapeMachine.Action k Bool Control Operation)))).comp
    (coinObserve_pt (k := k) (Control := Control) (Operation := Operation))).of_enc_eq fun _ ↦ rfl

omit [DecidableEq Operation] in
private lemma coinPendingQuery_pt :
    ComputableInPolyTime
      (fun p : FiniteConfig k Bool Control Operation × Bool ↦ coinPendingQuery machine p.1 p.2)
      (encPair encFiniteConfig encBool)
      (encFinite (Option (Operation × Control))) := by
  refine ((ComputableInPolyTime.of_finite
    (fun i : Option (MultiTapeMachine.Action k Bool Control Operation) ↦
      match i with
      | some (.query op next) => some (op, next)
      | _ => none)).comp (coinInstruction_pt machine)).of_enc_eq fun _ ↦ rfl

omit [DecidableEq Operation] in
private lemma coinLocalStep_pt :
    ComputableInPolyTime
      (fun p : FiniteConfig k Bool Control Operation × Bool ↦ coinLocalStep machine p.1 p.2)
      (encPair encFiniteConfig encBool) encFiniteConfig := by
  refine ComputableInPolyTime.finite_cases
    (tag := fun p : FiniteConfig k Bool Control Operation × Bool ↦
      (p.1.tapes.state.map fun control ↦
        machine.tr control p.1.tapes.inputSymbol p.1.tapes.workTapeSymbols p.1.answerSymbols p.2 :
        Option (MultiTapeMachine.Action k Bool Control Operation)))
    (branch := fun i (p : FiniteConfig k Bool Control Operation × Bool) ↦
      match i with
      | some (.step action symbol move) => p.1.step action symbol move
      | _ => p.1)
    (coinInstruction_pt machine) ?_
  rintro (_ | ⟨action, symbol, move⟩ | _)
  · exact ComputableInPolyTime.fst _ _
  · fun_prop
  · exact ComputableInPolyTime.fst _ _

omit [DecidableEq Operation] in
private lemma coinPendingRequest_pt :
    ComputableInPolyTime
      (fun p : FiniteConfig k Bool Control Operation × Bool ↦ coinPendingRequest machine p.1 p.2)
      (encPair encFiniteConfig encBool) encBits := by
  refine ComputableInPolyTime.finite_cases
    (tag := fun p : FiniteConfig k Bool Control Operation × Bool ↦ coinPendingQuery machine p.1 p.2)
    (branch := fun pq (p : FiniteConfig k Bool Control Operation × Bool) ↦
      match pq with
      | some (op, _) => (p.1.channels op).1
      | none => [])
    (coinPendingQuery_pt machine) ?_
  rintro (_ | ⟨op, _⟩)
  · exact ComputableInPolyTime.const _
  · fun_prop

private lemma coinReceiveBit_pt :
    ComputableInPolyTime
      (fun p : FiniteConfig k Bool Control Operation × (Bool × Bool) ↦
        coinReceiveBit machine p.1 p.2.1 p.2.2)
      (encPair encFiniteConfig (encPair encBool encBool)) encFiniteConfig := by
  have h1 : ComputableInPolyTime
      (fun p : FiniteConfig k Bool Control Operation × (Bool × Bool) ↦ p.1)
      (encPair encFiniteConfig (encPair encBool encBool)) encFiniteConfig :=
    ComputableInPolyTime.fst encFiniteConfig (encPair encBool encBool)
  have h21 : ComputableInPolyTime
      (fun p : FiniteConfig k Bool Control Operation × (Bool × Bool) ↦ p.2.1)
      (encPair encFiniteConfig (encPair encBool encBool)) encBool :=
    (ComputableInPolyTime.fst encBool encBool).comp
      (ComputableInPolyTime.snd encFiniteConfig (encPair encBool encBool))
  have h22 : ComputableInPolyTime
      (fun p : FiniteConfig k Bool Control Operation × (Bool × Bool) ↦ p.2.2)
      (encPair encFiniteConfig (encPair encBool encBool)) encBool :=
    (ComputableInPolyTime.snd encBool encBool).comp
      (ComputableInPolyTime.snd encFiniteConfig (encPair encBool encBool))
  refine ComputableInPolyTime.finite_cases
    (tag := fun p : FiniteConfig k Bool Control Operation × (Bool × Bool) ↦
      coinPendingQuery machine p.1 p.2.1)
    (branch := fun pq (p : FiniteConfig k Bool Control Operation × (Bool × Bool)) ↦
      match pq with
      | some (op, next) => p.1.receive op next [p.2.2]
      | none => p.1)
    ((coinPendingQuery_pt machine).comp (h1.prod h21)) ?_
  rintro (_ | ⟨op, next⟩)
  · exact h1
  · have hbit : ComputableInPolyTime
        (fun p : FiniteConfig k Bool Control Operation × (Bool × Bool) ↦ [p.2.2])
        (encPair encFiniteConfig (encPair encBool encBool)) encBits :=
      h22.of_enc_eq fun p ↦ (encBool_apply p.2.2).symm
    exact ComputableInPolyTime.finiteConfig_receive h1 hbit op next

private lemma coinReplyStep_pt :
    ComputableInPolyTime
      (fun p : FiniteConfig k Bool Control Operation × (Bool × Bool) ↦
        coinReplyStep machine p.1 p.2)
      (encPair encFiniteConfig (encPair encBool encBool)) encFiniteConfig := by
  have hpair : ComputableInPolyTime
      (fun p : FiniteConfig k Bool Control Operation × (Bool × Bool) ↦ (p.1, p.2.1))
      (encPair encFiniteConfig (encPair encBool encBool)) (encPair encFiniteConfig encBool) :=
    (ComputableInPolyTime.fst encFiniteConfig (encPair encBool encBool)).prod
      ((ComputableInPolyTime.fst encBool encBool).comp
        (ComputableInPolyTime.snd encFiniteConfig (encPair encBool encBool)))
  have hcond : ComputableInPolyTime
      (fun p : FiniteConfig k Bool Control Operation × (Bool × Bool) ↦
        (coinPendingQuery machine p.1 p.2.1).isSome)
      (encPair encFiniteConfig (encPair encBool encBool)) encBool :=
    ((ComputableInPolyTime.of_finite
      (encIn := encFinite (Option (Operation × Control))) (encOut := encBool) Option.isSome).comp
      ((coinPendingQuery_pt machine).comp hpair)).of_enc_eq fun _ ↦ rfl
  have hloc : ComputableInPolyTime
      (fun p : FiniteConfig k Bool Control Operation × (Bool × Bool) ↦
        coinLocalStep machine p.1 p.2.1)
      (encPair encFiniteConfig (encPair encBool encBool)) encFiniteConfig :=
    ((coinLocalStep_pt machine).comp hpair).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.ite hcond (coinReceiveBit_pt machine) hloc).of_enc_eq fun p ↦
    congrArg encFiniteConfig (by
      unfold coinReplyStep
      cases (coinPendingQuery machine p.1 p.2.1).isSome <;> rfl)

private lemma coinReplayInit_pt :
    ComputableInPolyTime
      (fun p : List Bool × List (Bool × Bool) ↦
        coinReplayFrom machine (FiniteConfig.init machine.initial p.1) p.2)
      (encPair encBits (encList (encPair encBool encBool))) encFiniteConfig := by
  obtain ⟨c, hc⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Operation)
  refine ComputableInPolyTime.foldl'
    (encA := encPair encBool encBool) (encL := encList (encPair encBool encBool))
    (ComputableInPolyTime.snd encBits (encList (encPair encBool encBool)))
    (by fun_prop) (coinReplyStep_pt machine)
    (B := fun p ↦ c * (p.1.length + p.2.length + 1 + 1)) (by growth_poly) ?_
  intro p i _
  have hsb : FiniteConfig.SpaceBound p.1.length (p.2.take i).length 1
      (coinReplayFrom machine (FiniteConfig.init machine.initial p.1) (p.2.take i)) := by
    simpa only [Nat.zero_add] using spaceBound_coinReplayFrom machine
      (FiniteConfig.spaceBound_init (k := k) (Oracle := Operation) machine.initial p.1 1)
      (p.2.take i)
  have hlen := hc p.1.length (p.2.take i).length 1 _ hsb
  exact hlen.trans (Nat.mul_le_mul_left c (by simp only [List.length_take]; omega))

private lemma computableInPolyTime_pairSlice {γ : Type} {enc : γ ↪ List Bool}
    {coins ans : γ → List Bool} {steps : γ → ℕ}
    (hcoins : ComputableInPolyTime coins enc encBits)
    (hans : ComputableInPolyTime ans enc encBits)
    (hsteps : ComputableInPolyTime steps enc encUnary) :
    ComputableInPolyTime (fun g ↦ pairSlice (coins g) (ans g) (steps g))
      enc (encList (encPair encBool encBool)) := by
  unfold pairSlice
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hsteps) ?_
  have h1 : ComputableInPolyTime (fun q : γ × ℕ ↦ (coins q.1).getD q.2 false)
      (encPair enc encUnary) encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun q : γ × ℕ ↦ (ans q.1).getD q.2 false)
      (encPair enc encUnary) encBool := by fun_prop
  exact h1.prod h2

private lemma replayInit_pt (c d : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦
        coinReplayFrom machine (FiniteConfig.init machine.initial (p.2.take p.1.1))
          (pairSlice ((p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d))
            ((p.2.drop (max p.1.1 1 + c * (p.1.1 + 1) ^ d)).take (c * (p.1.1 + 1) ^ d)) p.1.2))
      (encPair (encPair encUnary encUnary) encBits) encFiniteConfig := by
  let enc := encPair (encPair encUnary encUnary) encBits
  have hx : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool ↦ p.2.take p.1.1) enc encBits := by
    fun_prop
  have hcoins : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦ (p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d))
      enc encBits := by fun_prop
  have hans : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦
        (p.2.drop (max p.1.1 1 + c * (p.1.1 + 1) ^ d)).take (c * (p.1.1 + 1) ^ d))
      enc encBits := by fun_prop
  have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool ↦ p.1.2) enc encUnary := by fun_prop
  exact ((coinReplayInit_pt machine).comp
    (hx.prod (computableInPolyTime_pairSlice hcoins hans ht))).of_enc_eq fun p ↦
    congrArg encFiniteConfig (by dsimp only [Function.comp_apply])

end PolyTime

section PolyTimeOut

variable {k : ℕ} {Control Operation : Type} [DecidableEq Operation]
  [Finite Control] [Finite Operation] (machine : MultiTapePTM k Bool Control Operation)

private lemma stepQueryFnGen_pt (c d : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦
        let n := p.1.1
        let t := p.1.2
        let bits := p.2
        let T := c * (n + 1) ^ d
        let x := bits.take n
        let coins := (bits.drop (max n 1)).take T
        let ans := (bits.drop (max n 1 + T)).take T
        let cfg := coinReplayFrom machine (FiniteConfig.init machine.initial x)
          (pairSlice coins ans t)
        let c_t := coins.getD t false
        if (coinPendingQuery machine cfg c_t).isSome then
          let w := (coinPendingRequest machine cfg c_t).take T
          w ++ [true] ++ List.replicate (T - w.length) false
        else
          List.replicate (T + 1) false)
      (encPair (encPair encUnary encUnary) encBits) encBits := by
  let _ := Fintype.ofFinite Operation
  let enc := encPair (encPair encUnary encUnary) encBits
  have hT : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool ↦ c * (p.1.1 + 1) ^ d)
      enc encUnary := by fun_prop
  have hcfg := replayInit_pt machine c d
  have hct : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦
        ((p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d)).getD p.1.2 false) enc encBool := by
    fun_prop
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦
        (coinPendingQuery machine
          (coinReplayFrom machine (FiniteConfig.init machine.initial (p.2.take p.1.1))
            (pairSlice ((p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d))
              ((p.2.drop (max p.1.1 1 + c * (p.1.1 + 1) ^ d)).take (c * (p.1.1 + 1) ^ d)) p.1.2))
          (((p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d)).getD p.1.2 false)).isSome)
      enc encBool :=
    (ComputableInPolyTime.of_finite
      (encIn := encFinite (Option (Operation × Control))) (encOut := encBool) Option.isSome).comp
      ((coinPendingQuery_pt machine).comp (hcfg.prod hct))
  have hreq : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦
        coinPendingRequest machine
          (coinReplayFrom machine (FiniteConfig.init machine.initial (p.2.take p.1.1))
            (pairSlice ((p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d))
              ((p.2.drop (max p.1.1 1 + c * (p.1.1 + 1) ^ d)).take (c * (p.1.1 + 1) ^ d)) p.1.2))
          (((p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d)).getD p.1.2 false)) enc encBits :=
    (coinPendingRequest_pt machine).comp (hcfg.prod hct)
  have hw : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦
        (coinPendingRequest machine
          (coinReplayFrom machine (FiniteConfig.init machine.initial (p.2.take p.1.1))
            (pairSlice ((p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d))
              ((p.2.drop (max p.1.1 1 + c * (p.1.1 + 1) ^ d)).take (c * (p.1.1 + 1) ^ d)) p.1.2))
          (((p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d)).getD p.1.2 false)).take
          (c * (p.1.1 + 1) ^ d)) enc encBits := by fun_prop
  have hwlen : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦
        ((coinPendingRequest machine
          (coinReplayFrom machine (FiniteConfig.init machine.initial (p.2.take p.1.1))
            (pairSlice ((p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d))
              ((p.2.drop (max p.1.1 1 + c * (p.1.1 + 1) ^ d)).take (c * (p.1.1 + 1) ^ d)) p.1.2))
          (((p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d)).getD p.1.2 false)).take
          (c * (p.1.1 + 1) ^ d)).length) enc encUnary := by fun_prop
  have hpad : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦
        List.replicate (c * (p.1.1 + 1) ^ d -
          ((coinPendingRequest machine
            (coinReplayFrom machine (FiniteConfig.init machine.initial (p.2.take p.1.1))
              (pairSlice ((p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d))
                ((p.2.drop (max p.1.1 1 + c * (p.1.1 + 1) ^ d)).take (c * (p.1.1 + 1) ^ d)) p.1.2))
            (((p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d)).getD p.1.2 false)).take
            (c * (p.1.1 + 1) ^ d)).length) false) enc encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.unary_sub' hT hwlen)
  have hthen : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦
        ((coinPendingRequest machine
          (coinReplayFrom machine (FiniteConfig.init machine.initial (p.2.take p.1.1))
            (pairSlice ((p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d))
              ((p.2.drop (max p.1.1 1 + c * (p.1.1 + 1) ^ d)).take (c * (p.1.1 + 1) ^ d)) p.1.2))
          (((p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d)).getD p.1.2 false)).take
          (c * (p.1.1 + 1) ^ d)) ++ [true] ++
        List.replicate (c * (p.1.1 + 1) ^ d -
          ((coinPendingRequest machine
            (coinReplayFrom machine (FiniteConfig.init machine.initial (p.2.take p.1.1))
              (pairSlice ((p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d))
                ((p.2.drop (max p.1.1 1 + c * (p.1.1 + 1) ^ d)).take (c * (p.1.1 + 1) ^ d)) p.1.2))
            (((p.2.drop (max p.1.1 1)).take (c * (p.1.1 + 1) ^ d)).getD p.1.2 false)).take
            (c * (p.1.1 + 1) ^ d)).length) false) enc encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hw
      (ComputableInPolyTime.const [true])) hpad
  have helse : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦ List.replicate (c * (p.1.1 + 1) ^ d + 1) false)
      enc encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp
      (ComputableInPolyTime.unary_add' hT (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.ite hcond hthen helse

private lemma finalAcceptFnGen_pt (c d : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool ↦
        let n := p.1
        let bits := p.2
        let T := c * (n + 1) ^ d
        let x := bits.take n
        let coins := (bits.drop (max n 1)).take T
        let ans := (bits.drop (max n 1 + T)).take T
        let cfg := coinReplayFrom machine (FiniteConfig.init machine.initial x)
          (pairSlice coins ans T)
        [decide (cfg.tapes.output = encBool true)])
      (encPair encUnary encBits) encBits := by
  let _ := Fintype.ofFinite Operation
  let enc := encPair encUnary encBits
  have hT : ComputableInPolyTime (fun p : ℕ × List Bool ↦ c * (p.1 + 1) ^ d) enc encUnary := by
    fun_prop
  have harg : ComputableInPolyTime (fun p : ℕ × List Bool ↦ ((p.1, c * (p.1 + 1) ^ d), p.2))
      enc (encPair (encPair encUnary encUnary) encBits) :=
    ((ComputableInPolyTime.fst encUnary encBits).prod hT).prod
      (ComputableInPolyTime.snd encUnary encBits)
  have hcfg := (replayInit_pt machine c d).comp harg
  have hout : ComputableInPolyTime
      (fun p : ℕ × List Bool ↦
        (coinReplayFrom machine (FiniteConfig.init machine.initial (p.2.take p.1))
          (pairSlice ((p.2.drop (max p.1 1)).take (c * (p.1 + 1) ^ d))
            ((p.2.drop (max p.1 1 + c * (p.1 + 1) ^ d)).take (c * (p.1 + 1) ^ d))
            (c * (p.1 + 1) ^ d))).tapes.output)
      enc encBits :=
    (show ComputableInPolyTime
      (fun cfg : FiniteConfig k Bool Control Operation ↦ cfg.tapes.output)
      encFiniteConfig encBits by fun_prop).comp hcfg
  have heq : ComputableInPolyTime
      (fun p : ℕ × List Bool ↦
        (coinReplayFrom machine (FiniteConfig.init machine.initial (p.2.take p.1))
          (pairSlice ((p.2.drop (max p.1 1)).take (c * (p.1 + 1) ^ d))
            ((p.2.drop (max p.1 1 + c * (p.1 + 1) ^ d)).take (c * (p.1 + 1) ^ d))
            (c * (p.1 + 1) ^ d))).tapes.output == encBool true)
      enc encBool :=
    ComputableInPolyTime.beq hout (ComputableInPolyTime.const (encBool true))
  exact heq.of_enc_eq fun p ↦ by
    rw [encBool_apply]
    exact congrArg encBits (by
      dsimp only
      congr 1
      cases h : ((coinReplayFrom machine (FiniteConfig.init machine.initial (p.2.take p.1))
        (pairSlice ((p.2.drop (max p.1 1)).take (c * (p.1 + 1) ^ d))
          ((p.2.drop (max p.1 1 + c * (p.1 + 1) ^ d)).take (c * (p.1 + 1) ^ d))
          (c * (p.1 + 1) ^ d))).tapes.output == encBool true)
      · have hne : (coinReplayFrom machine (FiniteConfig.init machine.initial (p.2.take p.1))
            (pairSlice ((p.2.drop (max p.1 1)).take (c * (p.1 + 1) ^ d))
              ((p.2.drop (max p.1 1 + c * (p.1 + 1) ^ d)).take (c * (p.1 + 1) ^ d))
              (c * (p.1 + 1) ^ d))).tapes.output ≠ encBool true := by
          intro heq'; simp [heq'] at h
        simp only [encBool_apply] at hne
        simp [hne]
      · simp [beq_iff_eq.mp h])

end PolyTimeOut

/-! ### Part 3: Step-Query and Final-Acceptance Functions on Bitstrings -/

section SimFunctions

variable (code : OraclePTMCode)

/-- Polynomial clock `T n = code.c * (n + 1) ^ code.d`. -/
def ptmSimClock (n : ℕ) : ℕ :=
  code.c * (n + 1) ^ code.d

lemma ptmSimClock_eq (n : ℕ) : ptmSimClock code n = code.c * (n + 1) ^ code.d := by rfl

/-- Number of base state qubits `(x padded to max n 1, T n coins, T n oracle replies)`. -/
def ptmSimBaseWidth (n : ℕ) : ℕ :=
  max n 1 + 2 * ptmSimClock code n

lemma ptmSimBaseWidth_eq (n : ℕ) :
    ptmSimBaseWidth code n = max n 1 + 2 * ptmSimClock code n := by rfl

lemma computableInPolyTime_ptmSimClock :
    ComputableInPolyTime (ptmSimClock code) encUnary encUnary := by
  unfold ptmSimClock
  fun_prop

lemma computableInPolyTime_ptmSimBaseWidth :
    ComputableInPolyTime (ptmSimBaseWidth code) encUnary encUnary := by
  have h2 := computableInPolyTime_ptmSimClock code
  unfold ptmSimBaseWidth
  fun_prop

/-- At step `t` on input length `n` and base state `bits`, output the `(T n + 1)`-bit LSB encoding
of the pending query (or all-`false` if step `t` is not a query). -/
def ptmStepQueryFn (p : (ℕ × ℕ) × List Bool) : List Bool :=
  let n := p.1.1
  let t := p.1.2
  let bits := p.2
  let T := ptmSimClock code n
  let x := bits.take n
  let coins := (bits.drop (max n 1)).take T
  let ans := (bits.drop (max n 1 + T)).take T
  let cfg := coinReplayFrom code.machine (FiniteConfig.init code.machine.initial x)
    (pairSlice coins ans t)
  let c_t := coins.getD t false
  if (coinPendingQuery code.machine cfg c_t).isSome then
    let w := (coinPendingRequest code.machine cfg c_t).take T
    w ++ [true] ++ List.replicate (T - w.length) false
  else
    List.replicate (T + 1) false

/-- After `T n` steps on input length `n` and base state `bits`, output `[true]` iff the machine's
output tape equals `encBool true`. -/
def ptmFinalAcceptFn (p : ℕ × List Bool) : List Bool :=
  let n := p.1
  let bits := p.2
  let T := ptmSimClock code n
  let x := bits.take n
  let coins := (bits.drop (max n 1)).take T
  let ans := (bits.drop (max n 1 + T)).take T
  let cfg := coinReplayFrom code.machine (FiniteConfig.init code.machine.initial x)
    (pairSlice coins ans T)
  [decide (cfg.tapes.output = encBool true)]

lemma ptmStepQueryFn_eq (p : (ℕ × ℕ) × List Bool) :
    ptmStepQueryFn code p =
      let n := p.1.1
      let t := p.1.2
      let bits := p.2
      let T := ptmSimClock code n
      let x := bits.take n
      let coins := (bits.drop (max n 1)).take T
      let ans := (bits.drop (max n 1 + T)).take T
      let cfg := coinReplayFrom code.machine (FiniteConfig.init code.machine.initial x)
        (pairSlice coins ans t)
      let c_t := coins.getD t false
      if (coinPendingQuery code.machine cfg c_t).isSome then
        let w := (coinPendingRequest code.machine cfg c_t).take T
        w ++ [true] ++ List.replicate (T - w.length) false
      else
        List.replicate (T + 1) false := by rfl

lemma ptmFinalAcceptFn_eq (p : ℕ × List Bool) :
    ptmFinalAcceptFn code p =
      let n := p.1
      let bits := p.2
      let T := ptmSimClock code n
      let x := bits.take n
      let coins := (bits.drop (max n 1)).take T
      let ans := (bits.drop (max n 1 + T)).take T
      let cfg := coinReplayFrom code.machine (FiniteConfig.init code.machine.initial x)
        (pairSlice coins ans T)
      [decide (cfg.tapes.output = encBool true)] := by rfl

lemma length_ptmStepQueryFn (p : (ℕ × ℕ) × List Bool) :
    (ptmStepQueryFn code p).length = ptmSimClock code p.1.1 + 1 := by
  unfold ptmStepQueryFn
  dsimp only
  split_ifs
  · simp only [List.length_append, List.length_singleton, List.length_replicate, List.length_take]
    omega
  · simp

/-- `ptmStepQueryFn` is computable in polynomial time. -/
theorem computableInPolyTime_ptmStepQueryFn :
    ComputableInPolyTime (ptmStepQueryFn code)
      (encPair (encPair encUnary encUnary) encBits) encBits :=
  stepQueryFnGen_pt code.machine code.c code.d

/-- `ptmFinalAcceptFn` is computable in polynomial time. -/
theorem computableInPolyTime_ptmFinalAcceptFn :
    ComputableInPolyTime (ptmFinalAcceptFn code) (encPair encUnary encBits) encBits :=
  finalAcceptFnGen_pt code.machine code.c code.d

end SimFunctions

/-! ### Part 4: Lazy-Random-Oracle Replay for Bennett–Gill -/

section LazyReplay

variable {k : ℕ} {Control Operation : Type} [DecidableEq Operation]
  (machine : MultiTapePTM k Bool Control Operation)

/-- Execute one instruction of `machine` against a memoized association-list oracle cache `st.2`,
consuming coin bit `cf.1` and (on a cache miss) fresh oracle bit `cf.2`. -/
def coinLazyStep (st : FiniteConfig k Bool Control Operation × List (List Bool × Bool))
    (cf : Bool × Bool) :
    FiniteConfig k Bool Control Operation × List (List Bool × Bool) :=
  if (coinPendingQuery machine st.1 cf.1).isSome then
    let w := coinPendingRequest machine st.1 cf.1
    match st.2.find? (fun e ↦ e.1 == w) with
    | some (_, b) => (coinReplyStep machine st.1 (cf.1, b), st.2)
    | none => (coinReplyStep machine st.1 (cf.1, cf.2), (w, cf.2) :: st.2)
  else
    (coinReplyStep machine st.1 (cf.1, false), st.2)

lemma coinLazyStep_eq (st : FiniteConfig k Bool Control Operation × List (List Bool × Bool))
    (cf : Bool × Bool) :
    coinLazyStep machine st cf =
      if (coinPendingQuery machine st.1 cf.1).isSome then
        let w := coinPendingRequest machine st.1 cf.1
        match st.2.find? (fun e ↦ e.1 == w) with
        | some (_, b) => (coinReplyStep machine st.1 (cf.1, b), st.2)
        | none => (coinReplyStep machine st.1 (cf.1, cf.2), (w, cf.2) :: st.2)
      else
        (coinReplyStep machine st.1 (cf.1, false), st.2) := by rfl

/-- Run `coinLazyStep` across a trace of `(coin, fresh)` pairs. -/
def coinLazyRunFrom (st : FiniteConfig k Bool Control Operation × List (List Bool × Bool))
    (trace : List (Bool × Bool)) :
    FiniteConfig k Bool Control Operation × List (List Bool × Bool) :=
  trace.foldl (coinLazyStep machine) st

lemma coinLazyRunFrom_nil (st : FiniteConfig k Bool Control Operation × List (List Bool × Bool)) :
    coinLazyRunFrom machine st [] = st := by rfl

lemma coinLazyRunFrom_cons (st : FiniteConfig k Bool Control Operation × List (List Bool × Bool))
    (cf : Bool × Bool) (rest : List (Bool × Bool)) :
    coinLazyRunFrom machine st (cf :: rest) =
      coinLazyRunFrom machine (coinLazyStep machine st cf) rest := by rfl

lemma lazyStateBound_coinLazyStep {inputSize steps maxKey : ℕ}
    {st : FiniteConfig k Bool Control Operation × List (List Bool × Bool)}
    (hsb : FiniteConfig.SpaceBound inputSize steps 1 st.1)
    (hkeys : ∀ e ∈ st.2, e.1.length ≤ maxKey) (cf : Bool × Bool) :
    FiniteConfig.SpaceBound inputSize (steps + 1) 1 (coinLazyStep machine st cf).1 ∧
    (coinLazyStep machine st cf).2.length ≤ st.2.length + 1 ∧
    (∀ e ∈ (coinLazyStep machine st cf).2, e.1.length ≤ max maxKey steps) := by
  unfold coinLazyStep
  dsimp only
  split_ifs with hq
  · cases hfind : st.2.find? (fun e ↦ e.1 == coinPendingRequest machine st.1 cf.1) with
    | none =>
      refine ⟨spaceBound_coinReplyStep machine hsb (cf.1, cf.2), by simp, ?_⟩
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact (length_coinPendingRequest_le machine hsb cf.1).trans (le_max_right _ _)
      · exact (hkeys e he).trans (le_max_left _ _)
    | some p =>
      exact ⟨spaceBound_coinReplyStep machine hsb (cf.1, p.2), Nat.le_succ _,
        fun e he ↦ (hkeys e he).trans (le_max_left _ _)⟩
  · exact ⟨spaceBound_coinReplyStep machine hsb (cf.1, false), Nat.le_succ _,
      fun e he ↦ (hkeys e he).trans (le_max_left _ _)⟩

lemma lazyStateBound_coinLazyRunFrom {inputSize steps maxKey : ℕ}
    {st : FiniteConfig k Bool Control Operation × List (List Bool × Bool)}
    (hsb : FiniteConfig.SpaceBound inputSize steps 1 st.1)
    (hkeys : ∀ e ∈ st.2, e.1.length ≤ maxKey) (trace : List (Bool × Bool)) :
    FiniteConfig.SpaceBound inputSize (steps + trace.length) 1
      (coinLazyRunFrom machine st trace).1 ∧
    (coinLazyRunFrom machine st trace).2.length ≤ st.2.length + trace.length ∧
    (∀ e ∈ (coinLazyRunFrom machine st trace).2,
      e.1.length ≤ max maxKey (steps + trace.length)) := by
  induction trace generalizing steps maxKey st with
  | nil =>
    exact ⟨by simpa [coinLazyRunFrom] using hsb, by simp [coinLazyRunFrom],
      fun e he ↦ (hkeys e he).trans (le_max_left _ _)⟩
  | cons cf rest ih =>
    obtain ⟨hsb', hlen', hkeys'⟩ := lazyStateBound_coinLazyStep machine hsb hkeys cf
    obtain ⟨hsb2, hlen2, hkeys2⟩ := ih hsb' hkeys'
    refine ⟨?_, ?_, ?_⟩
    · simpa only [coinLazyRunFrom_cons, List.length_cons, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm] using hsb2
    · rw [coinLazyRunFrom_cons, List.length_cons]; omega
    · intro e he
      rw [coinLazyRunFrom_cons] at he
      have h1 := hkeys2 e he
      rw [List.length_cons]
      have : max (max maxKey steps) (steps + 1 + rest.length) ≤
          max maxKey (steps + (rest.length + 1)) := by omega
      exact h1.trans this

private lemma coinLazyStep_pt [Finite Control] [Fintype Operation] :
    ComputableInPolyTime
      (fun p : (FiniteConfig k Bool Control Operation × List (List Bool × Bool)) × (Bool × Bool) ↦
        coinLazyStep machine p.1 p.2)
      (encPair (encPair encFiniteConfig (encList (encPair encBits encBool)))
        (encPair encBool encBool))
      (encPair encFiniteConfig (encList (encPair encBits encBool))) := by
  let encCache := encList (encPair encBits encBool)
  let encSt : (FiniteConfig k Bool Control Operation × List (List Bool × Bool)) ↪ List Bool :=
    encPair encFiniteConfig encCache
  let encP := encPair encSt (encPair encBool encBool)
  have hcfg : ComputableInPolyTime
      (fun p : (FiniteConfig k Bool Control Operation × List (List Bool × Bool)) × (Bool × Bool) ↦
        p.1.1) encP encFiniteConfig :=
    (ComputableInPolyTime.fst encFiniteConfig encCache).comp (ComputableInPolyTime.fst encSt _)
  have hcache : ComputableInPolyTime
      (fun p : (FiniteConfig k Bool Control Operation × List (List Bool × Bool)) × (Bool × Bool) ↦
        p.1.2) encP encCache :=
    (ComputableInPolyTime.snd encFiniteConfig encCache).comp (ComputableInPolyTime.fst encSt _)
  have hcoin : ComputableInPolyTime
      (fun p : (FiniteConfig k Bool Control Operation × List (List Bool × Bool)) × (Bool × Bool) ↦
        p.2.1) encP encBool :=
    (ComputableInPolyTime.fst encBool encBool).comp (ComputableInPolyTime.snd encSt _)
  have hfresh : ComputableInPolyTime
      (fun p : (FiniteConfig k Bool Control Operation × List (List Bool × Bool)) × (Bool × Bool) ↦
        p.2.2) encP encBool :=
    (ComputableInPolyTime.snd encBool encBool).comp (ComputableInPolyTime.snd encSt _)
  have hcond := (ComputableInPolyTime.of_finite
    (encIn := encFinite (Option (Operation × Control))) (encOut := encBool) Option.isSome).comp
    ((coinPendingQuery_pt machine).comp (hcfg.prod hcoin))
  have hw := (coinPendingRequest_pt machine).comp (hcfg.prod hcoin)
  have hfound := ComputableInPolyTime.findWithInput
    (test := fun p e ↦ e.1 == coinPendingRequest machine p.1.1 p.2.1) hcache
    ((ComputableInPolyTime.beq
      ((ComputableInPolyTime.fst encBits encBool).comp (ComputableInPolyTime.snd encP _))
      (hw.comp (ComputableInPolyTime.fst encP _))).of_enc_eq fun _ ↦ rfl)
  have hhit := ComputableInPolyTime.optionIsSome hfound
  have hdef := hw.prod hfresh
  have hhitBit := (ComputableInPolyTime.snd encBits encBool).comp
    (ComputableInPolyTime.optionGetDWithInput hfound hdef)
  have hans := ComputableInPolyTime.ite hcond
    (ComputableInPolyTime.ite hhit hhitBit hfresh) (ComputableInPolyTime.const false)
  have hnextCfg := (coinReplyStep_pt machine).comp (hcfg.prod (hcoin.prod hans))
  have hnextCache := ComputableInPolyTime.ite hcond
    (ComputableInPolyTime.ite hhit hcache (ComputableInPolyTime.cons' hdef hcache)) hcache
  exact (hnextCfg.prod hnextCache).of_enc_eq fun p ↦ congrArg encSt (by
    unfold coinLazyStep
    dsimp only [Function.comp_apply]
    by_cases hq : (coinPendingQuery machine p.1.1 p.2.1).isSome = true
    · simp only [hq, ↓reduceIte]
      cases h : p.1.2.find? (fun e ↦ e.1 == coinPendingRequest machine p.1.1 p.2.1) with
      | none => simp
      | some e => rcases e with ⟨w', b'⟩; simp
    · simp [hq])

private lemma length_encCache_le (cache : List (List Bool × Bool)) {maxKey : ℕ}
    (hkeys : ∀ e ∈ cache, e.1.length ≤ maxKey) :
    (encList (encPair encBits encBool) cache).length ≤ cache.length * (4 * maxKey + 5) := by
  rw [length_encList]
  induction cache with
  | nil => simp
  | cons e rest ih =>
    have he : e.1.length ≤ maxKey := hkeys e (List.mem_cons_self ..)
    have hrest := ih (fun e' he' ↦ hkeys e' (List.mem_cons_of_mem _ he'))
    have helen : (encPair encBits encBool e).length = 2 * e.1.length + 2 := by simp
    simp only [List.map_cons, List.sum_cons, List.length_cons, helen]
    nlinarith

private lemma coinLazyRunInit_pt [Finite Control] [Fintype Operation]
    (initCache : List (List Bool × Bool)) :
    ComputableInPolyTime
      (fun p : List Bool × List (Bool × Bool) ↦
        coinLazyRunFrom machine (FiniteConfig.init machine.initial p.1, initCache) p.2)
      (encPair encBits (encList (encPair encBool encBool)))
      (encPair encFiniteConfig (encList (encPair encBits encBool))) := by
  obtain ⟨c, hc⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Operation)
  let K : ℕ := initCache.foldl (fun m e ↦ max m e.1.length) 0
  have hK : ∀ e ∈ initCache, e.1.length ≤ K := by
    have hgen : ∀ (l : List (List Bool × Bool)) (acc : ℕ),
        (acc ≤ l.foldl (fun m e ↦ max m e.1.length) acc) ∧
        ∀ e ∈ l, e.1.length ≤ l.foldl (fun m e ↦ max m e.1.length) acc := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ nomatch h⟩
      | cons e rest ih =>
        intro acc
        obtain ⟨h1, h2⟩ := ih (max acc e.1.length)
        refine ⟨(le_max_left _ _).trans h1, fun e' he' ↦ ?_⟩
        simp only [List.mem_cons] at he'
        rcases he' with rfl | he'
        · exact (le_max_right _ _).trans h1
        · exact h2 e' he'
    exact (hgen initCache 0).2
  let M₀ : ℕ := initCache.length + K + 2
  refine ComputableInPolyTime.foldl'
    (encA := encPair encBool encBool) (encL := encList (encPair encBool encBool))
    (ComputableInPolyTime.snd encBits (encList (encPair encBool encBool)))
    ((show ComputableInPolyTime (fun p : List Bool × List (Bool × Bool) ↦
        FiniteConfig.init machine.initial p.1)
      (encPair encBits (encList (encPair encBool encBool))) encFiniteConfig by fun_prop).prod
      (ComputableInPolyTime.const initCache))
    (coinLazyStep_pt machine)
    (B := fun p ↦ (2 * c + 10) * (p.1.length + p.2.length + M₀) ^ 2) (by growth_poly) ?_
  intro p i _
  have hsb0 := FiniteConfig.spaceBound_init (k := k) (Oracle := Operation) machine.initial p.1 1
  obtain ⟨hsb, hlen, hkeys⟩ := lazyStateBound_coinLazyRunFrom machine
    (st := (FiniteConfig.init machine.initial p.1, initCache)) hsb0 hK (p.2.take i)
  have htake : (p.2.take i).length ≤ p.2.length := by simp only [List.length_take]; omega
  dsimp only at hlen
  have hcfg_le : (encFiniteConfig
      (coinLazyRunFrom machine (FiniteConfig.init machine.initial p.1, initCache)
        (p.2.take i)).1).length ≤ c * (p.1.length + p.2.length + 2) := by
    have h1 := hc p.1.length (0 + (p.2.take i).length) 1 _ hsb
    exact h1.trans (Nat.mul_le_mul_left c (by omega))
  have hcache_le : (encList (encPair encBits encBool)
      (coinLazyRunFrom machine (FiniteConfig.init machine.initial p.1, initCache)
        (p.2.take i)).2).length ≤
      (initCache.length + p.2.length) * (4 * (K + p.2.length) + 5) := by
    have h1 := length_encCache_le _ hkeys
    have h2 : max K (0 + (p.2.take i).length) ≤ K + p.2.length := by omega
    have h3 : (coinLazyRunFrom machine (FiniteConfig.init machine.initial p.1, initCache)
        (p.2.take i)).2.length ≤ initCache.length + p.2.length := by omega
    exact h1.trans (Nat.mul_le_mul h3 (by omega))
  change (encPair encFiniteConfig (encList (encPair encBits encBool))
      (coinLazyRunFrom machine (FiniteConfig.init machine.initial p.1, initCache)
        (p.2.take i))).length ≤ _
  rw [length_encPair]
  set N := p.1.length + p.2.length + M₀
  have hN1 : c * (p.1.length + p.2.length + 2) ≤ c * N :=
    Nat.mul_le_mul_left c (by dsimp only [N, M₀]; omega)
  have hN2 : (initCache.length + p.2.length) * (4 * (K + p.2.length) + 5) ≤ N * (4 * N + 5) :=
    Nat.mul_le_mul (by dsimp only [N, M₀]; omega) (by dsimp only [N, M₀]; omega)
  have hNge : 2 ≤ N := by dsimp only [N, M₀]; omega
  nlinarith

/-- Deterministic lazy-random-oracle acceptance bit for `code` seeded by `initCache` on input `x`
and random tape `bits` (first `T` bits for coins, next `T` bits for fresh oracle replies). -/
def ptmLazyAccept (code : OraclePTMCode) (initCache : List (List Bool × Bool))
    (p : List Bool × List Bool) : Bool :=
  let T := ptmSimClock code p.1.length
  let coins := p.2.take T
  let fresh := (p.2.drop T).take T
  let res := coinLazyRunFrom code.machine (FiniteConfig.init code.machine.initial p.1, initCache)
    (pairSlice coins fresh T)
  decide (res.1.tapes.output = encBool true)

lemma ptmLazyAccept_eq (code : OraclePTMCode) (initCache : List (List Bool × Bool))
    (p : List Bool × List Bool) :
    ptmLazyAccept code initCache p =
      let T := ptmSimClock code p.1.length
      let coins := p.2.take T
      let fresh := (p.2.drop T).take T
      let res := coinLazyRunFrom code.machine
        (FiniteConfig.init code.machine.initial p.1, initCache) (pairSlice coins fresh T)
      decide (res.1.tapes.output = encBool true) := by rfl

/-- `ptmLazyAccept` is computable in polynomial time. -/
theorem computableInPolyTime_ptmLazyAccept (code : OraclePTMCode)
    (initCache : List (List Bool × Bool)) :
    ComputableInPolyTime (ptmLazyAccept code initCache) (encPair encBits encBits) encBool := by
  let enc := encPair encBits encBits
  have hx : ComputableInPolyTime (fun p : List Bool × List Bool ↦ p.1) enc encBits :=
    ComputableInPolyTime.fst encBits encBits
  have hr : ComputableInPolyTime (fun p : List Bool × List Bool ↦ p.2) enc encBits :=
    ComputableInPolyTime.snd encBits encBits
  have hT : ComputableInPolyTime (fun p : List Bool × List Bool ↦ ptmSimClock code p.1.length)
      enc encUnary :=
    (computableInPolyTime_ptmSimClock code).comp (by fun_prop)
  have hcoins : ComputableInPolyTime
      (fun p : List Bool × List Bool ↦ p.2.take (ptmSimClock code p.1.length)) enc encBits := by
    fun_prop
  have hfresh : ComputableInPolyTime
      (fun p : List Bool × List Bool ↦
        (p.2.drop (ptmSimClock code p.1.length)).take (ptmSimClock code p.1.length))
      enc encBits := by
    fun_prop
  have htrace := computableInPolyTime_pairSlice hcoins hfresh hT
  have hrun := (coinLazyRunInit_pt code.machine initCache).comp (hx.prod htrace)
  have hout0 : ComputableInPolyTime
      (fun st : FiniteConfig code.k Bool (Fin code.q) Unit × List (List Bool × Bool) ↦
        st.1.tapes.output)
      (encPair encFiniteConfig (encList (encPair encBits encBool))) encBits :=
    (show ComputableInPolyTime
      (fun cfg : FiniteConfig code.k Bool (Fin code.q) Unit ↦ cfg.tapes.output)
      encFiniteConfig encBits by fun_prop).comp
      (ComputableInPolyTime.fst encFiniteConfig (encList (encPair encBits encBool)))
  have hout : ComputableInPolyTime
      (fun p : List Bool × List Bool ↦
        (coinLazyRunFrom code.machine (FiniteConfig.init code.machine.initial p.1, initCache)
          (pairSlice (p.2.take (ptmSimClock code p.1.length))
            ((p.2.drop (ptmSimClock code p.1.length)).take (ptmSimClock code p.1.length))
            (ptmSimClock code p.1.length))).1.tapes.output)
      enc encBits :=
    (hout0.comp hrun).of_enc_eq fun _ ↦ rfl
  have hbeq := ComputableInPolyTime.beq hout (ComputableInPolyTime.const (encBool true))
  exact hbeq.of_enc_eq fun p ↦ congrArg encBool (by
    unfold ptmLazyAccept
    dsimp only
    cases h : ((coinLazyRunFrom code.machine (FiniteConfig.init code.machine.initial p.1, initCache)
      (pairSlice (p.2.take (ptmSimClock code p.1.length))
        ((p.2.drop (ptmSimClock code p.1.length)).take (ptmSimClock code p.1.length))
        (ptmSimClock code p.1.length))).1.tapes.output == encBool true)
    · have hne : (coinLazyRunFrom code.machine
          (FiniteConfig.init code.machine.initial p.1, initCache)
          (pairSlice (p.2.take (ptmSimClock code p.1.length))
            ((p.2.drop (ptmSimClock code p.1.length)).take (ptmSimClock code p.1.length))
            (ptmSimClock code p.1.length))).1.tapes.output ≠ encBool true := by
        intro heq; simp [heq] at h
      simp only [encBool_apply] at hne
      simp [hne]
    · simp [beq_iff_eq.mp h])

end LazyReplay

end Papers.arxiv_2608_19158
