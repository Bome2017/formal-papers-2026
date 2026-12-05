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

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Universal.Description
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import Papers.arxiv_2608_05029.Basic

import CslibFrontier.Probability.BitString
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-!
# Oracle Turing Machines, Coin Tapes, and Query Complexity (`arXiv:2608.05029`)

This module formalizes the computational model of `arXiv:2608.05029`:

- Fair-coin infinite random tapes `CoinTape` and product measure `coinMeasure`
  (`app:oracle-space`).
- Typed random-oracle specification `TaggedOracleSpec` (`OracleQuery → BitString q.len`),
  evaluation `evalOracleComp`, query traces `queryTrace`, and causality (`lem:s3-formal`).
- Step-by-step deterministic execution of finite-description probabilistic oracle machines
  `Turing.MultiTapePTM.Universal.Desc` (`def:eff`), interactive multi-round execution
  (`def:model`), polynomial-query access `IsPolyQueryGenerator` (`def:query-cost`), and
  deterministic uniform generators (`prop:no-universal-exponent`).
- Finite execution trees `ExecTree`, measurability, compactness-based halting, conversion to
  `OracleComp`, word/bit query decoding (`decodeOracleQuery?_eq`), and compilation `descOfMachine`
  from `MultiTapePTM` to `Universal.Desc`.
-/

public section

namespace Papers.arxiv_2608_05029

open MeasureTheory ProbabilityTheory Cslib Cslib.Probability
open Turing Turing.MultiTapeTM Turing.MultiTapePTM Turing.MultiTapePTM.Universal

/-! ### Private fair-coin tape space (`app:oracle-space`) -/

/-- An infinite binary random tape `Ω_G = {0, 1}^ℕ` (`app:oracle-space`). -/
abbrev CoinTape : Type := ℕ → Bool

/-- Fair-coin product measure on `CoinTape`. -/
@[expose] noncomputable def coinMeasure : Measure CoinTape :=
  Measure.infinitePi (fun _ : ℕ => (Cslib.Probability.PMF.uniformOfFintype Bool).toMeasure)

/-- `coinMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCoinMeasure : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure
  infer_instance

/-- Any finite set of coin coordinates `S` takes a prescribed assignment `bits` with probability
`2^{-|S|}`. -/
theorem coinMeasure_eval_finset (S : Finset ℕ) (bits : ℕ → Bool) :
    coinMeasure { c : CoinTape | ∀ k ∈ S, c k = bits k } = (2 : ENNReal)⁻¹ ^ S.card := by
  have hpi : { c : CoinTape | ∀ k ∈ S, c k = bits k } =
      Set.pi (S : Set ℕ) (fun k => {bits k}) := by
    ext c
    simp
  rw [hpi, coinMeasure, Measure.infinitePi_pi]
  · simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      Finset.prod_const]
  · intro k _
    exact measurableSet_singleton (bits k)

/-! ### Adaptive oracle computation and causality (`lem:s3-formal`) -/

/-- Typed oracle specification mapping `q : OracleQuery` to uniform `q.len`-bit replies. -/
abbrev TaggedOracleSpec : Cslib.OracleSpec OracleQuery :=
  fun q => Cslib.BitString q.len

/-- Deterministic evaluation of a typed `OracleComp TaggedOracleSpec α` against `H : Oracle`. -/
@[expose] def evalOracleComp {α : Type} (H : Oracle) :
    Cslib.OracleComp TaggedOracleSpec α → α
  | .pure a => a
  | .liftBind q cont => evalOracleComp H (cont (H q))

@[simp]
theorem evalOracleComp_pure {α : Type} (H : Oracle) (a : α) :
    evalOracleComp H (pure a) = a := rfl

theorem evalOracleComp_liftBind {α : Type} (H : Oracle) (q : OracleQuery)
    (cont : Cslib.BitString q.len → Cslib.OracleComp TaggedOracleSpec α) :
    evalOracleComp H (.liftBind q cont) = evalOracleComp H (cont (H q)) := rfl

/-- Ordered list of oracle queries issued during execution of `p` against `H`. -/
@[expose] def queryTrace {α : Type} (H : Oracle) :
    Cslib.OracleComp TaggedOracleSpec α → List OracleQuery
  | .pure _ => []
  | .liftBind q cont => q :: queryTrace H (cont (H q))

@[simp]
theorem queryTrace_pure {α : Type} (H : Oracle) (a : α) :
    queryTrace H (pure a) = [] := rfl

theorem queryTrace_liftBind {α : Type} (H : Oracle) (q : OracleQuery)
    (cont : Cslib.BitString q.len → Cslib.OracleComp TaggedOracleSpec α) :
    queryTrace H (.liftBind q cont) = q :: queryTrace H (cont (H q)) := rfl

/-- Causality of adaptive oracle programs: if two oracles agree on every coordinate in the
trace under `H₁`, they produce identical outputs and identical query traces. -/
theorem evalOracleComp_congr_of_trace {α : Type} {H₁ H₂ : Oracle}
    (p : Cslib.OracleComp TaggedOracleSpec α)
    (hagree : ∀ q ∈ queryTrace H₁ p, H₁ q = H₂ q) :
    evalOracleComp H₁ p = evalOracleComp H₂ p ∧ queryTrace H₁ p = queryTrace H₂ p := by
  induction p with
  | pure a => simp [evalOracleComp, queryTrace]
  | liftBind q cont ih =>
    have hq : H₁ q = H₂ q := hagree q (by simp [queryTrace])
    have htail := ih (H₁ q) (fun q' hq' => hagree q' (by simp [queryTrace, hq']))
    refine ⟨?_, ?_⟩
    · simp only [evalOracleComp, ← hq]
      exact htail.1
    · simp only [queryTrace, ← hq]
      exact congrArg (q :: ·) htail.2

/-- Any query-bounded `OracleComp` makes at most `T` queries along every execution trace. -/
theorem length_queryTrace_le {α : Type} (H : Oracle)
    {p : Cslib.OracleComp TaggedOracleSpec α} {T : ℕ}
    (hb : Cslib.OracleComp.IsQueryBounded p T) :
    (queryTrace H p).length ≤ T := by
  induction hb with
  | pure a n => exact Nat.zero_le _
  | liftBind q cont n hcont ih =>
    change (q :: queryTrace H (cont (H q))).length ≤ n + 1
    simpa [List.length_cons] using Nat.succ_le_succ (ih (H q))

/-- The set of length-`λ` seeds queried by a trace `qs`. -/
@[expose] def seedsOfTrace (len : ℕ+) (qs : List OracleQuery) : Finset (Cslib.BitString len) :=
  (qs.filterMap fun q =>
    if h : q.len = len then
      some (cast (congrArg (fun n : ℕ+ => Cslib.BitString n.val) h) q.seed)
    else none).toFinset

@[simp]
theorem seedsOfTrace_nil (len : ℕ+) : seedsOfTrace len [] = ∅ := rfl

/-- Every seed in `seedsOfTrace len qs` arises from some query of length `len` in `qs`. -/
theorem mem_seedsOfTrace_iff {len : ℕ+} {qs : List OracleQuery} {b : Cslib.BitString len} :
    b ∈ seedsOfTrace len qs ↔ ∃ i : ℕ+, ⟨len, b, i⟩ ∈ qs := by
  unfold seedsOfTrace
  simp only [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨q, hq, hres⟩
    split_ifs at hres with hlen
    · cases hres
      rcases q with ⟨l, s, i⟩
      dsimp only at hlen
      subst hlen
      exact ⟨i, hq⟩
  · rintro ⟨i, hi⟩
    exact ⟨⟨len, b, i⟩, hi, by simp⟩

/-- Cardinality of `seedsOfTrace len qs` is at most `qs.length`. -/
theorem card_seedsOfTrace_le (len : ℕ+) (qs : List OracleQuery) :
    (seedsOfTrace len qs).card ≤ qs.length := by
  unfold seedsOfTrace
  exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ qs)

/-! ### Bit-level query/reply/input/output encodings for `Universal.Desc` -/

/-- Self-delimiting bit-string encoding of an `OracleQuery`, matching `encodeTaggedPoint`. -/
@[expose] def encodeOracleQueryBits (q : OracleQuery) : List Bool :=
  encPointFields (q.len.val, q.idx.val, List.ofFn q.seed)

/-- Equality between `encodeOracleQueryBits q` and `encodeTaggedPoint`. -/
theorem encodeOracleQueryBits_eq_encodeTaggedPoint (q : OracleQuery) :
    encodeOracleQueryBits q = encodeTaggedPoint ⟨q.len, q.idx, q.seed⟩ := rfl

/-- Field-level expansion of `encodeOracleQueryBits`. -/
theorem encodeOracleQueryBits_eq_encPointFields (q : OracleQuery) :
    encodeOracleQueryBits q = encPointFields (q.len.val, q.idx.val, List.ofFn q.seed) := rfl

/-- Total computable bit-string parser for `OracleQuery`. -/
@[expose] def decodeOracleQueryBits? (w : List Bool) : Option OracleQuery :=
  match decodeTaggedPoint? w with
  | some p => some ⟨p.len, p.val, p.idx⟩
  | none => none

/-- Decoding bits inverts `encodeOracleQueryBits`. -/
@[simp]
theorem decodeOracleQueryBits?_encode (q : OracleQuery) :
    decodeOracleQueryBits? (encodeOracleQueryBits q) = some q := by
  unfold decodeOracleQueryBits?
  rw [encodeOracleQueryBits_eq_encodeTaggedPoint, decodeTaggedPoint?_encode]

/-- Word-level encoding of an `OracleQuery` onto a channel `queryBuffer : List ℕ`. -/
@[expose] def encodeOracleQuery (q : OracleQuery) : List ℕ :=
  (encodeOracleQueryBits q).map Bool.toNat

/-- Total decoder for a channel `queryBuffer : List ℕ` into an `Option OracleQuery`. -/
@[expose] def decodeOracleQuery? (w : List ℕ) : Option OracleQuery :=
  decodeOracleQueryBits? (w.map (· != 0))

/-- Expansion of `decodeOracleQuery?` in terms of `decodeOracleQueryBits?`. -/
theorem decodeOracleQuery?_eq (w : List ℕ) :
    decodeOracleQuery? w = decodeOracleQueryBits? (w.map (· != 0)) := rfl

/-- Word decoding inverts `encodeOracleQuery`. -/
@[simp]
theorem decodeOracleQuery?_encode (q : OracleQuery) :
    decodeOracleQuery? (encodeOracleQuery q) = some q := by
  unfold decodeOracleQuery? encodeOracleQuery
  have hmap : ((encodeOracleQueryBits q).map Bool.toNat).map (· != 0) =
      encodeOracleQueryBits q := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (encodeOracleQueryBits q)]
    refine List.map_congr_left ?_
    intro b _
    cases b <;> rfl
  rw [hmap, decodeOracleQueryBits?_encode]

/-- Encode an oracle reply `BitString len` as a `List ℕ` word of `0/1` symbols. -/
@[expose] def encodeOracleReply {len : ℕ+} (r : Cslib.BitString len) : List ℕ :=
  (List.ofFn r).map Bool.toNat

/-- Expansion of `encodeOracleReply`. -/
theorem encodeOracleReply_eq {len : ℕ+} (r : Cslib.BitString len) :
    encodeOracleReply r = (List.ofFn r).map Bool.toNat := rfl

/-- Encode round inputs `(1^λ, history, roundState)` into `List ℕ` for a `Universal.Desc`
generator. -/
@[expose] def encodeGenInput (len : ℕ+) (hist : List (List Bool))
    (roundState : List Bool) : List ℕ :=
  (encPair encUnary (encPair (encList encBits) encBits)
    (len.val, (hist, roundState))).map Bool.toNat

/-- Total decoder for round outputs `(outputString, nextState)` emitted by a `Universal.Desc`. -/
@[expose] def genOutputDecoder : Decoder (encPair encBits encBits) :=
  Decoder.pair Decoder.bits Decoder.bits

/-- Decode raw `List ℕ` output of a `Universal.Desc` generator into `(output, nextState)`. -/
@[expose] def decodeGenOutput (out : List ℕ) : List Bool × List Bool :=
  genOutputDecoder.decode (out.map (· != 0))

/-- Expansion of `decodeGenOutput`. -/
theorem decodeGenOutput_eq (out : List ℕ) :
    decodeGenOutput out = genOutputDecoder.decode (out.map (· != 0)) := rfl

/-- Decoding `(encPair encBits encBits (a, st)).map Bool.toNat` recovers `(a, st)` exactly. -/
theorem decodeGenOutput_encode (a st : List Bool) :
    decodeGenOutput ((encPair encBits encBits (a, st)).map Bool.toNat) = (a, st) := by
  unfold decodeGenOutput genOutputDecoder
  have hmap : ((encPair encBits encBits (a, st)).map Bool.toNat).map (· != 0) =
      encPair encBits encBits (a, st) := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (encPair encBits encBits (a, st))]
    refine List.map_congr_left ?_
    intro b _
    cases b <;> rfl
  rw [hmap]
  exact (Decoder.pair Decoder.bits Decoder.bits).decode_enc (a, st)

/-! ### Step-by-step execution of `Turing.MultiTapePTM.Universal.Desc` (`def:eff`, `def:query-cost`)
-/

/-- State of one round execution of `d : Universal.Desc` on input `x : List ℕ`. -/
structure ExecState (d : Desc) (x : List ℕ) where
  /-- Current multi-tape machine configuration. -/
  cfg : MultiTapeMachine.Config d.tapes ℕ (Option (Fin d.states)) (Fin d.operations) x
  /-- Current position along the infinite private coin tape. -/
  offset : ℕ
  /-- Valid oracle queries issued so far in order. -/
  queries : List OracleQuery
  /-- Total number of query instructions executed (including malformed queries). -/
  rawQueries : ℕ

/-- Initial execution state at coin offset `offset0`. -/
@[expose] def initExecState (d : Desc) (x : List ℕ) (offset0 : ℕ) : ExecState d x where
  cfg := d.toMachine.initialConfig x
  offset := offset0
  queries := []
  rawQueries := 0

theorem initExecState_eq (d : Desc) (x : List ℕ) (offset0 : ℕ) :
    initExecState d x offset0 =
      { cfg := d.toMachine.initialConfig x
        offset := offset0
        queries := []
        rawQueries := 0 } := rfl

@[simp]
theorem initExecState_cfg (d : Desc) (x : List ℕ) (offset0 : ℕ) :
    (initExecState d x offset0).cfg = d.toMachine.initialConfig x := rfl

@[simp]
theorem initExecState_offset (d : Desc) (x : List ℕ) (offset0 : ℕ) :
    (initExecState d x offset0).offset = offset0 := rfl

@[simp]
theorem initExecState_queries (d : Desc) (x : List ℕ) (offset0 : ℕ) :
    (initExecState d x offset0).queries = [] := rfl

@[simp]
theorem initExecState_rawQueries (d : Desc) (x : List ℕ) (offset0 : ℕ) :
    (initExecState d x offset0).rawQueries = 0 := rfl

/-- One deterministic step of `d` given realized oracle `H` and coin tape `coins`. Halted
configurations remain fixed. -/
@[expose] def stepOne (d : Desc) (H : Oracle) (coins : CoinTape) {x : List ℕ}
    (st : ExecState d x) : ExecState d x :=
  match st.cfg.tapes.state with
  | none => st
  | some q =>
    let bit := coins st.offset
    match d.toMachine.tr q st.cfg.tapes.inputSymbol st.cfg.tapes.workTapeSymbols
        st.cfg.answerSymbols bit with
    | .step action symbol move =>
      { cfg := st.cfg.step action symbol move
        offset := st.offset + 1
        queries := st.queries
        rawQueries := st.rawQueries }
    | .query ch next =>
      match decodeOracleQuery? (st.cfg.channels ch).queryBuffer with
      | some oq =>
        { cfg := st.cfg.receive ch next (encodeOracleReply (H oq))
          offset := st.offset + 1
          queries := st.queries ++ [oq]
          rawQueries := st.rawQueries + 1 }
      | none =>
        { cfg := st.cfg.receive ch next []
          offset := st.offset + 1
          queries := st.queries
          rawQueries := st.rawQueries + 1 }

/-- State of `d` after `n` steps from initial coin offset `offset0`. -/
@[expose] def stepN (d : Desc) (H : Oracle) (coins : CoinTape) (x : List ℕ) (offset0 n : ℕ) :
    ExecState d x :=
  (stepOne d H coins)^[n] (initExecState d x offset0)

/-- Expansion of `stepN` in terms of `stepOne` iteration from `initExecState`. -/
theorem stepN_eq_iterate (d : Desc) (H : Oracle) (coins : CoinTape) (x : List ℕ)
    (offset0 n : ℕ) :
    stepN d H coins x offset0 n = (stepOne d H coins)^[n] (initExecState d x offset0) := rfl

/-- Halting states are fixed by `stepOne`. -/
theorem stepOne_of_halted {d : Desc} {H : Oracle} {coins : CoinTape} {x : List ℕ}
    {st : ExecState d x} (h : st.cfg.tapes.state = none) :
    stepOne d H coins st = st := by
  simp [stepOne, h]

/-- Iterating `stepOne` from a halted state leaves it unchanged. -/
theorem stepOne_iterate_of_halted {d : Desc} {H : Oracle} {coins : CoinTape} {x : List ℕ}
    {st : ExecState d x} (h : st.cfg.tapes.state = none) (n : ℕ) :
    (stepOne d H coins)^[n] st = st := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, stepOne_of_halted h]

/-- Step equation for an ordinary tape/channel transition. -/
theorem stepOne_some_step (d : Desc) (H : Oracle) (coins : CoinTape) {x : List ℕ}
    (st : ExecState d x) {q : Option (Fin d.states)} (hq : st.cfg.tapes.state = some q)
    {action : Turing.Action d.tapes ℕ (Option (Fin d.states))}
    {sym : Fin d.operations → Option ℕ} {move : Fin d.operations → SignType}
    (htr : d.toMachine.tr q st.cfg.tapes.inputSymbol st.cfg.tapes.workTapeSymbols
      st.cfg.answerSymbols (coins st.offset) = .step action sym move) :
    stepOne d H coins st =
      { cfg := st.cfg.step action sym move
        offset := st.offset + 1
        queries := st.queries
        rawQueries := st.rawQueries } := by
  unfold stepOne
  rw [hq]
  dsimp only
  rw [htr]

/-- Step equation for a valid oracle query transition. -/
theorem stepOne_some_query_some (d : Desc) (H : Oracle) (coins : CoinTape) {x : List ℕ}
    (st : ExecState d x) {q : Option (Fin d.states)} (hq : st.cfg.tapes.state = some q)
    {ch : Fin d.operations} {next : Option (Fin d.states)}
    (htr : d.toMachine.tr q st.cfg.tapes.inputSymbol st.cfg.tapes.workTapeSymbols
      st.cfg.answerSymbols (coins st.offset) = .query ch next)
    {oq : OracleQuery} (hdec : decodeOracleQuery? (st.cfg.channels ch).queryBuffer = some oq) :
    stepOne d H coins st =
      { cfg := st.cfg.receive ch next (encodeOracleReply (H oq))
        offset := st.offset + 1
        queries := st.queries ++ [oq]
        rawQueries := st.rawQueries + 1 } := by
  unfold stepOne
  rw [hq]
  dsimp only
  rw [htr]
  dsimp only
  rw [hdec]

/-- Step equation for a malformed oracle query transition. -/
theorem stepOne_some_query_none (d : Desc) (H : Oracle) (coins : CoinTape) {x : List ℕ}
    (st : ExecState d x) {q : Option (Fin d.states)} (hq : st.cfg.tapes.state = some q)
    {ch : Fin d.operations} {next : Option (Fin d.states)}
    (htr : d.toMachine.tr q st.cfg.tapes.inputSymbol st.cfg.tapes.workTapeSymbols
      st.cfg.answerSymbols (coins st.offset) = .query ch next)
    (hdec : decodeOracleQuery? (st.cfg.channels ch).queryBuffer = none) :
    stepOne d H coins st =
      { cfg := st.cfg.receive ch next []
        offset := st.offset + 1
        queries := st.queries
        rawQueries := st.rawQueries + 1 } := by
  unfold stepOne
  rw [hq]
  dsimp only
  rw [htr]
  dsimp only
  rw [hdec]

/-- Once `stepN` halts at step `n`, every `m ≥ n` gives the identical state. -/
theorem stepN_eq_of_le_halted {d : Desc} {H : Oracle} {coins : CoinTape} {x : List ℕ}
    {offset0 n m : ℕ} (hle : n ≤ m)
    (h : (stepN d H coins x offset0 n).cfg.tapes.state = none) :
    stepN d H coins x offset0 m = stepN d H coins x offset0 n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  unfold stepN
  rw [add_comm, Function.iterate_add_apply]
  exact stepOne_iterate_of_halted h k

/-- Halting predicate for a single round execution of `d` on `(H, coins, x, offset0)`. -/
@[expose] def HaltsOn (d : Desc) (H : Oracle) (coins : CoinTape) (x : List ℕ)
    (offset0 : ℕ) : Prop :=
  ∃ n : ℕ, (stepN d H coins x offset0 n).cfg.tapes.state = none

/-- Witness characterization of `HaltsOn`. -/
theorem haltsOn_iff_exists (d : Desc) (H : Oracle) (coins : CoinTape) (x : List ℕ)
    (offset0 : ℕ) :
    HaltsOn d H coins x offset0 ↔ ∃ n : ℕ, (stepN d H coins x offset0 n).cfg.tapes.state = none :=
  Iff.rfl

/-- Halting execution result: extracts the halted `ExecState` when `HaltsOn`, and returns
`initExecState` otherwise. -/
@[expose] noncomputable def runHalting (d : Desc) (H : Oracle) (coins : CoinTape)
    (x : List ℕ) (offset0 : ℕ) : ExecState d x :=
  by
    classical
    exact if h : HaltsOn d H coins x offset0 then
      stepN d H coins x offset0 (Nat.find h)
    else
      initExecState d x offset0

/-- Evaluation of `runHalting` under an explicit halting witness. -/
theorem runHalting_of_haltsOn {d : Desc} {H : Oracle} {coins : CoinTape} {x : List ℕ}
    {offset0 : ℕ} (h : HaltsOn d H coins x offset0) :
    runHalting d H coins x offset0 = stepN d H coins x offset0 (@Nat.find _ _ h) := by
  classical
  simp [runHalting, h]

/-- Evaluation of `runHalting` when a machine does not halt. -/
theorem runHalting_of_not_haltsOn {d : Desc} {H : Oracle} {coins : CoinTape} {x : List ℕ}
    {offset0 : ℕ} (h : ¬ HaltsOn d H coins x offset0) :
    runHalting d H coins x offset0 = initExecState d x offset0 := by
  classical
  simp [runHalting, h]

/-- When all oracles halt within step bound `N`, `runHalting` equals `stepN ... N`. -/
theorem runHalting_eq_stepN_of_halted {d : Desc} {H : Oracle} {coins : CoinTape}
    {x : List ℕ} {offset0 N : ℕ}
    (hN : (stepN d H coins x offset0 N).cfg.tapes.state = none) :
    runHalting d H coins x offset0 = stepN d H coins x offset0 N := by
  classical
  have hhalts : HaltsOn d H coins x offset0 := ⟨N, hN⟩
  unfold runHalting
  simp only [hhalts, ↓reduceDIte]
  have hmin : Nat.find hhalts ≤ N := Nat.find_min' hhalts hN
  exact (stepN_eq_of_le_halted hmin (Nat.find_spec hhalts)).symm

/-- `queries` list is monotone under `stepOne`. -/
theorem queries_subset_iterate_stepOne (d : Desc) (H : Oracle) (coins : CoinTape)
    {x : List ℕ} (n : ℕ) (st : ExecState d x) :
    st.queries ⊆ ((stepOne d H coins)^[n] st).queries := by
  induction n generalizing st with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply]
    refine ih _ ?_
    cases hst : st.cfg.tapes.state with
    | none =>
      rw [stepOne_of_halted hst]
      exact hq
    | some qst =>
      cases htr : d.toMachine.tr qst st.cfg.tapes.inputSymbol st.cfg.tapes.workTapeSymbols
          st.cfg.answerSymbols (coins st.offset) with
      | step action sym mv =>
        rw [stepOne_some_step d H coins st hst htr]
        exact hq
      | query ch next =>
        cases hdec : decodeOracleQuery? (st.cfg.channels ch).queryBuffer with
        | none =>
          rw [stepOne_some_query_none d H coins st hst htr hdec]
          exact hq
        | some oq =>
          rw [stepOne_some_query_some d H coins st hst htr hdec]
          exact List.mem_append_left [oq] hq

/-- `rawQueries` is monotone under `stepOne`. -/
theorem rawQueries_le_iterate_stepOne (d : Desc) (H : Oracle) (coins : CoinTape)
    {x : List ℕ} (n : ℕ) (st : ExecState d x) :
    st.rawQueries ≤ ((stepOne d H coins)^[n] st).rawQueries := by
  induction n generalizing st with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih _)
    cases hst : st.cfg.tapes.state with
    | none =>
      rw [stepOne_of_halted hst]
    | some qst =>
      cases htr : d.toMachine.tr qst st.cfg.tapes.inputSymbol st.cfg.tapes.workTapeSymbols
          st.cfg.answerSymbols (coins st.offset) with
      | step action sym mv =>
        rw [stepOne_some_step d H coins st hst htr]
      | query ch next =>
        cases hdec : decodeOracleQuery? (st.cfg.channels ch).queryBuffer with
        | none =>
          rw [stepOne_some_query_none d H coins st hst htr hdec]
          exact Nat.le_succ _
        | some oq =>
          rw [stepOne_some_query_some d H coins st hst htr hdec]
          exact Nat.le_succ _

/-! ### Finite execution trees, measurability, compactness, and `OracleComp` conversion -/

/-- Finite adaptive decision tree querying `CoinTape` coordinates and `OracleQuery`s. -/
inductive ExecTree (α : Type*) where
  | leaf (val : α)
  | readCoin (idx : ℕ) (cont : Bool → ExecTree α)
  | readOracle (q : OracleQuery) (cont : Cslib.BitString q.len → ExecTree α)

/-- Evaluate an `ExecTree` on realized `(H, coins)`. -/
@[expose] def ExecTree.eval {α : Type*} (t : ExecTree α) (H : Oracle) (coins : CoinTape) : α :=
  match t with
  | .leaf v => v
  | .readCoin idx cont => (cont (coins idx)).eval H coins
  | .readOracle q cont => (cont (H q)).eval H coins

@[simp]
theorem ExecTree.eval_leaf {α : Type*} (v : α) (H : Oracle) (coins : CoinTape) :
    (ExecTree.leaf v).eval H coins = v := rfl

@[simp]
theorem ExecTree.eval_readCoin {α : Type*} (idx : ℕ) (cont : Bool → ExecTree α)
    (H : Oracle) (coins : CoinTape) :
    (ExecTree.readCoin idx cont).eval H coins = (cont (coins idx)).eval H coins := rfl

@[simp]
theorem ExecTree.eval_readOracle {α : Type*} (q : OracleQuery)
    (cont : Cslib.BitString q.len → ExecTree α) (H : Oracle) (coins : CoinTape) :
    (ExecTree.readOracle q cont).eval H coins = (cont (H q)).eval H coins := rfl

/-- Sequence two `ExecTree`s. -/
@[expose] def ExecTree.bind {α β : Type*} (t : ExecTree α) (f : α → ExecTree β) :
    ExecTree β :=
  match t with
  | .leaf v => f v
  | .readCoin idx cont => .readCoin idx (fun b => (cont b).bind f)
  | .readOracle q cont => .readOracle q (fun y => (cont y).bind f)

/-- `ExecTree.eval` distributes over `ExecTree.bind`. -/
@[simp]
theorem ExecTree.eval_bind {α β : Type*} (t : ExecTree α) (f : α → ExecTree β)
    (H : Oracle) (coins : CoinTape) :
    (t.bind f).eval H coins = (f (t.eval H coins)).eval H coins := by
  induction t with
  | leaf v => rfl
  | readCoin idx cont ih => exact ih (coins idx)
  | readOracle q cont ih => exact ih (H q)

/-- All leaf values of an `ExecTree`. -/
@[expose] noncomputable def ExecTree.leaves {α : Type*} : ExecTree α → List α
  | .leaf v => [v]
  | .readCoin _ cont => (cont false).leaves ++ (cont true).leaves
  | .readOracle _ cont => (Finset.univ : Finset (Cslib.BitString _)).toList.flatMap
      (fun y => (cont y).leaves)

/-- Every evaluation lies in `t.leaves`. -/
theorem ExecTree.eval_mem_leaves {α : Type*} (t : ExecTree α) (H : Oracle) (coins : CoinTape) :
    t.eval H coins ∈ t.leaves := by
  induction t with
  | leaf v => simp [ExecTree.eval, ExecTree.leaves]
  | readCoin idx cont ih =>
    cases h : coins idx <;> simp [ExecTree.eval, ExecTree.leaves, h, ih]
  | readOracle q cont ih =>
    simp only [ExecTree.eval, ExecTree.leaves, List.mem_flatMap, Finset.mem_toList,
      Finset.mem_univ, true_and]
    exact ⟨H q, ih (H q)⟩

/-- Query set issued along an `ExecTree` execution on `(H, coins)`. -/
@[expose] def ExecTree.queriesFinset {α : Type*} (t : ExecTree α) (H : Oracle) (coins : CoinTape) :
    Finset OracleQuery :=
  match t with
  | .leaf _ => ∅
  | .readCoin idx cont => (cont (coins idx)).queriesFinset H coins
  | .readOracle q cont => insert q ((cont (H q)).queriesFinset H coins)

@[simp]
theorem ExecTree.queriesFinset_leaf {α : Type*} (v : α) (H : Oracle) (coins : CoinTape) :
    (ExecTree.leaf v).queriesFinset H coins = ∅ := rfl

@[simp]
theorem ExecTree.queriesFinset_readCoin {α : Type*} (idx : ℕ) (cont : Bool → ExecTree α)
    (H : Oracle) (coins : CoinTape) :
    (ExecTree.readCoin idx cont).queriesFinset H coins =
      (cont (coins idx)).queriesFinset H coins := rfl

@[simp]
theorem ExecTree.queriesFinset_readOracle {α : Type*} (q : OracleQuery)
    (cont : Cslib.BitString q.len → ExecTree α) (H : Oracle) (coins : CoinTape) :
    (ExecTree.readOracle q cont).queriesFinset H coins =
      insert q ((cont (H q)).queriesFinset H coins) := rfl

/-- `ExecTree.queriesFinset` distributes over `ExecTree.bind` as a union. -/
theorem ExecTree.queriesFinset_bind {α β : Type*} (t : ExecTree α) (f : α → ExecTree β)
    (H : Oracle) (coins : CoinTape) :
    (t.bind f).queriesFinset H coins =
      t.queriesFinset H coins ∪ (f (t.eval H coins)).queriesFinset H coins := by
  induction t with
  | leaf v => simp [ExecTree.bind, ExecTree.queriesFinset, ExecTree.eval]
  | readCoin idx cont ih => exact ih (coins idx)
  | readOracle q cont ih =>
    simp only [ExecTree.bind, ExecTree.queriesFinset, ExecTree.eval]
    rw [ih (H q), Finset.insert_union]

/-- For any function `f : α → β` into any measurable space `β`, `(H, coins) ↦ f (t.eval H coins)`
is measurable on `Oracle × CoinTape`. -/
theorem measurable_execTree_eval {α β : Type*} [MeasurableSpace β]
    (t : ExecTree α) (f : α → β) :
    Measurable (fun p : Oracle × CoinTape => f (t.eval p.1 p.2)) := by
  induction t with
  | leaf v =>
    dsimp only [ExecTree.eval]
    exact measurable_const
  | readCoin idx cont ih =>
    have hbool : MeasurableSet { p : Oracle × CoinTape | p.2 idx = true } :=
      (measurableSet_singleton true).preimage ((measurable_pi_apply idx).comp measurable_snd)
    have heq : (fun p : Oracle × CoinTape => f ((ExecTree.readCoin idx cont).eval p.1 p.2)) =
        fun p => if p.2 idx = true then f ((cont true).eval p.1 p.2)
          else f ((cont false).eval p.1 p.2) := by
      ext p
      cases hc : p.2 idx <;> simp [ExecTree.eval, hc]
    rw [heq]
    exact Measurable.ite hbool (ih true) (ih false)
  | readOracle q cont ih =>
    intro s hs
    have hpre : (fun p : Oracle × CoinTape =>
        f ((ExecTree.readOracle q cont).eval p.1 p.2)) ⁻¹' s =
        ⋃ y : Cslib.BitString q.len,
          ({ p : Oracle × CoinTape | p.1 q = y } ∩
            ((fun p : Oracle × CoinTape => f ((cont y).eval p.1 p.2)) ⁻¹' s)) := by
      ext p
      simp only [Set.mem_preimage, ExecTree.eval, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      constructor
      · intro hp
        exact ⟨p.1 q, rfl, hp⟩
      · rintro ⟨y, hy, hp⟩
        rw [hy]
        exact hp
    rw [hpre]
    refine MeasurableSet.iUnion ?_
    intro y
    refine MeasurableSet.inter ?_ (ih y hs)
    exact (measurableSet_singleton y).preimage ((measurable_pi_apply q).comp measurable_fst)

/-- For fixed `coins`, any predicate on `t.eval H coins` defines an open subset of `Oracle`. -/
theorem isOpen_execTree_eval {α : Type*} (t : ExecTree α) (coins : CoinTape) (P : α → Prop) :
    IsOpen { H : Oracle | P (t.eval H coins) } := by
  induction t with
  | leaf v =>
    by_cases hv : P v
    · have hEq : { H : Oracle | P ((ExecTree.leaf v).eval H coins) } = Set.univ :=
        Set.eq_univ_of_forall fun _ => hv
      rw [hEq]
      exact isOpen_univ
    · have hEq : { H : Oracle | P ((ExecTree.leaf v).eval H coins) } = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ => hv
      rw [hEq]
      exact isOpen_empty
  | readCoin idx cont ih =>
    exact ih (coins idx)
  | readOracle q cont ih =>
    have heq : { H : Oracle | P ((ExecTree.readOracle q cont).eval H coins) } =
        ⋃ y : Cslib.BitString q.len,
          ({ H : Oracle | H q = y } ∩ { H : Oracle | P ((cont y).eval H coins) }) := by
      ext H
      simp only [Set.mem_ofPred_eq, ExecTree.eval, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hH
        exact ⟨H q, rfl, hH⟩
      · rintro ⟨y, hy, hH⟩
        rw [hy]
        exact hH
    rw [heq]
    refine isOpen_iUnion ?_
    intro y
    have hc : Continuous (fun H : Oracle => H q) := continuous_apply q
    exact IsOpen.inter (hc.isOpen_preimage {y} (isOpen_discrete _)) (ih y)

/-- Build the exact `ExecTree` unrolling `n` steps of `stepOne` from state `st`. -/
@[expose] def execTreeSteps (d : Desc) {x : List ℕ} (n : ℕ) (st : ExecState d x) :
    ExecTree (ExecState d x) :=
  match n with
  | 0 => .leaf st
  | n + 1 =>
    match st.cfg.tapes.state with
    | none => .leaf st
    | some q =>
      .readCoin st.offset fun bit =>
        match d.toMachine.tr q st.cfg.tapes.inputSymbol st.cfg.tapes.workTapeSymbols
            st.cfg.answerSymbols bit with
        | .step action symbol move =>
          execTreeSteps d n
            { cfg := st.cfg.step action symbol move
              offset := st.offset + 1
              queries := st.queries
              rawQueries := st.rawQueries }
        | .query ch next =>
          match decodeOracleQuery? (st.cfg.channels ch).queryBuffer with
          | some oq =>
            .readOracle oq fun ans =>
              execTreeSteps d n
                { cfg := st.cfg.receive ch next (encodeOracleReply ans)
                  offset := st.offset + 1
                  queries := st.queries ++ [oq]
                  rawQueries := st.rawQueries + 1 }
          | none =>
            execTreeSteps d n
              { cfg := st.cfg.receive ch next []
                offset := st.offset + 1
                queries := st.queries
                rawQueries := st.rawQueries + 1 }

/-- `execTreeSteps` evaluates to `n` iterations of `stepOne`. -/
theorem execTreeSteps_eval (d : Desc) (H : Oracle) (coins : CoinTape) {x : List ℕ}
    (n : ℕ) (st : ExecState d x) :
    (execTreeSteps d n st).eval H coins = (stepOne d H coins)^[n] st := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    unfold execTreeSteps
    cases hs : st.cfg.tapes.state with
    | none =>
      simp only [ExecTree.eval]
      exact (stepOne_iterate_of_halted hs (n + 1)).symm
    | some q =>
      dsimp only [ExecTree.eval]
      cases htr : d.toMachine.tr q st.cfg.tapes.inputSymbol st.cfg.tapes.workTapeSymbols
          st.cfg.answerSymbols (coins st.offset) with
      | step action symbol move =>
        dsimp only
        rw [stepOne_some_step d H coins st hs htr]
        exact ih _
      | query ch next =>
        dsimp only
        cases hdec : decodeOracleQuery? (st.cfg.channels ch).queryBuffer with
        | some oq =>
          dsimp only [ExecTree.eval]
          rw [stepOne_some_query_some d H coins st hs htr hdec]
          exact ih _
        | none =>
          dsimp only
          rw [stepOne_some_query_none d H coins st hs htr hdec]
          exact ih _

/-- Every query in `(execTreeSteps d n st).queriesFinset` lies in the final `queries` list. -/
theorem execTreeSteps_queriesFinset_subset (d : Desc) (H : Oracle) (coins : CoinTape)
    {x : List ℕ} (n : ℕ) (st : ExecState d x) :
    ∀ q ∈ (execTreeSteps d n st).queriesFinset H coins,
      q ∈ ((stepOne d H coins)^[n] st).queries := by
  induction n generalizing st with
  | zero => simp [execTreeSteps]
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply]
    unfold execTreeSteps at hq
    cases hs : st.cfg.tapes.state with
    | none =>
      simp only [hs, ExecTree.queriesFinset, Finset.notMem_empty] at hq
    | some qst =>
      simp only [hs, ExecTree.queriesFinset] at hq
      cases htr : d.toMachine.tr qst st.cfg.tapes.inputSymbol st.cfg.tapes.workTapeSymbols
          st.cfg.answerSymbols (coins st.offset) with
      | step action symbol move =>
        simp only [htr] at hq
        rw [stepOne_some_step d H coins st hs htr]
        exact ih _ q hq
      | query ch next =>
        simp only [htr] at hq
        cases hdec : decodeOracleQuery? (st.cfg.channels ch).queryBuffer with
        | none =>
          simp only [hdec] at hq
          rw [stepOne_some_query_none d H coins st hs htr hdec]
          exact ih _ q hq
        | some oq =>
          simp only [hdec, ExecTree.queriesFinset, Finset.mem_insert] at hq
          rw [stepOne_some_query_some d H coins st hs htr hdec]
          rcases hq with rfl | hq
          · exact queries_subset_iterate_stepOne d H coins n _ (by simp)
          · exact ih _ q hq

/-- Cardinality of `(execTreeSteps d n st).queriesFinset` is bounded by added `rawQueries`. -/
theorem card_execTreeSteps_queriesFinset_le (d : Desc) (H : Oracle) (coins : CoinTape)
    {x : List ℕ} (n : ℕ) (st : ExecState d x) :
    ((execTreeSteps d n st).queriesFinset H coins).card ≤
      ((stepOne d H coins)^[n] st).rawQueries - st.rawQueries := by
  induction n generalizing st with
  | zero => simp [execTreeSteps]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    unfold execTreeSteps
    cases hs : st.cfg.tapes.state with
    | none => simp [ExecTree.queriesFinset]
    | some qst =>
      dsimp only [ExecTree.queriesFinset]
      cases htr : d.toMachine.tr qst st.cfg.tapes.inputSymbol st.cfg.tapes.workTapeSymbols
          st.cfg.answerSymbols (coins st.offset) with
      | step action symbol move =>
        dsimp only
        rw [stepOne_some_step d H coins st hs htr]
        exact ih _
      | query ch next =>
        dsimp only
        cases hdec : decodeOracleQuery? (st.cfg.channels ch).queryBuffer with
        | none =>
          dsimp only
          let st' : ExecState d x :=
            { cfg := st.cfg.receive ch next [], offset := st.offset + 1,
              queries := st.queries, rawQueries := st.rawQueries + 1 }
          rw [stepOne_some_query_none d H coins st hs htr hdec]
          have hle := ih st'
          dsimp only [st'] at hle ⊢
          omega
        | some oq =>
          dsimp only [ExecTree.queriesFinset]
          let st' : ExecState d x :=
            { cfg := st.cfg.receive ch next (encodeOracleReply (H oq)),
              offset := st.offset + 1, queries := st.queries ++ [oq],
              rawQueries := st.rawQueries + 1 }
          rw [stepOne_some_query_some d H coins st hs htr hdec]
          have hmono := rawQueries_le_iterate_stepOne d H coins n st'
          have hle := ih st'
          have hcard := Finset.card_insert_le oq ((execTreeSteps d n st').queriesFinset H coins)
          dsimp only [st'] at hmono hle hcard ⊢
          omega

/-- By compactness of `Oracle`, if `d` halts on `(H, coins, x, offset0)` for every `H : Oracle`,
there is a uniform finite step bound `N` valid for all `H : Oracle`. -/
theorem exists_uniform_haltTime {d : Desc} {coins : CoinTape} {x : List ℕ} {offset0 : ℕ}
    (h : ∀ H : Oracle, HaltsOn d H coins x offset0) :
    ∃ N : ℕ, ∀ H : Oracle, (stepN d H coins x offset0 N).cfg.tapes.state = none := by
  let U : ℕ → Set Oracle := fun n =>
    { H : Oracle | (stepN d H coins x offset0 n).cfg.tapes.state = none }
  have hopen : ∀ n : ℕ, IsOpen (U n) := by
    intro n
    have heq : U n = { H : Oracle |
        ((execTreeSteps d n (initExecState d x offset0)).eval H coins).cfg.tapes.state =
          none } := by
      ext H
      simp only [U, Set.mem_ofPred_eq, stepN, execTreeSteps_eval]
    rw [heq]
    exact isOpen_execTree_eval (execTreeSteps d n (initExecState d x offset0)) coins
      (fun st : ExecState d x => st.cfg.tapes.state = none)
  have hcov : Set.univ ⊆ ⋃ n : ℕ, U n := by
    intro H _
    obtain ⟨n, hn⟩ := h H
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hopen hcov
  refine ⟨s.sup id, fun H => ?_⟩
  have hmem := hs (Set.mem_univ H)
  simp only [Set.mem_iUnion] at hmem
  rcases hmem with ⟨n, hns, hnH⟩
  have hle : n ≤ s.sup id := Finset.le_sup (f := id) hns
  rw [stepN_eq_of_le_halted hle hnH]
  exact hnH

/-! ### Converting `ExecTree` into cache-consistent `OracleComp` -/

/-- Functional partial oracle cache. -/
abbrev OracleCache : Type := (q : OracleQuery) → Option (Cslib.BitString q.len)

/-- `H` agrees with `cache` on every cached query. -/
@[expose] def CacheConsistent (H : Oracle) (cache : OracleCache) : Prop :=
  ∀ q r, cache q = some r → H q = r

/-- Extend `cache` to a total `Oracle` using `fallback` on uncached queries. -/
@[expose] def extendCache (cache : OracleCache) (fallback : Oracle) : Oracle := fun q =>
  (cache q).getD (fallback q)

theorem cacheConsistent_extendCache (cache : OracleCache) (fallback : Oracle) :
    CacheConsistent (extendCache cache fallback) cache := by
  intro q r hr
  simp [extendCache, hr]

/-- Insert `(q, r)` into `cache`. -/
@[expose] def updateCache (cache : OracleCache) (q : OracleQuery) (r : Cslib.BitString q.len) :
    OracleCache := fun q' =>
  if h : q' = q then
    some (cast (congrArg (fun q0 : OracleQuery => Cslib.BitString q0.len) h.symm) r)
  else cache q'

theorem cacheConsistent_update {H : Oracle} {cache : OracleCache} {q : OracleQuery}
    {r : Cslib.BitString q.len} (hc : CacheConsistent H cache) (hr : H q = r) :
    CacheConsistent H (updateCache cache q r) := by
  intro q' r' hq'
  unfold updateCache at hq'
  split_ifs at hq' with heq
  · cases hq'
    subst heq
    exact hr
  · exact hc q' r' hq'

@[simp]
theorem updateCache_self (cache : OracleCache) (q : OracleQuery) (r : Cslib.BitString q.len) :
    updateCache cache q r q = some r := by
  simp [updateCache]

theorem updateCache_of_ne (cache : OracleCache) {q q' : OracleQuery}
    (r : Cslib.BitString q.len) (hne : q' ≠ q) :
    updateCache cache q r q' = cache q' := by
  simp [updateCache, hne]

/-- Convert an `ExecTree α` at fixed `coins` into a query-bounded `OracleComp TaggedOracleSpec α`
using a functional cache to handle repeated queries consistently. -/
@[expose] def execTreeToOracleComp {α : Type} (t : ExecTree α) (coins : CoinTape)
    (cache : OracleCache) (rem : ℕ) : Cslib.OracleComp TaggedOracleSpec α :=
  match t with
  | .leaf v => pure v
  | .readCoin idx cont => execTreeToOracleComp (cont (coins idx)) coins cache rem
  | .readOracle q cont =>
    match cache q with
    | some r => execTreeToOracleComp (cont r) coins cache rem
    | none =>
      match rem with
      | 0 => pure (t.eval (extendCache cache (fun _ _ => false)) coins)
      | rem' + 1 =>
        PFunctor.FreeM.liftBind q fun r =>
          execTreeToOracleComp (cont r) coins (updateCache cache q r) rem'

/-- `execTreeToOracleComp` always respects the query budget `rem`. -/
theorem isQueryBounded_execTreeToOracleComp {α : Type} (t : ExecTree α) (coins : CoinTape)
    (cache : OracleCache) (rem : ℕ) :
    Cslib.OracleComp.IsQueryBounded (execTreeToOracleComp t coins cache rem) rem := by
  induction t generalizing cache rem with
  | leaf v =>
    exact Cslib.OracleComp.IsCostBounded.pure v rem
  | readCoin idx cont ih =>
    exact ih (coins idx) cache rem
  | readOracle q cont ih =>
    unfold execTreeToOracleComp
    cases hcache : cache q with
    | some r =>
      exact ih r cache rem
    | none =>
      cases rem with
      | zero => exact Cslib.OracleComp.IsCostBounded.pure _ 0
      | succ rem' =>
        refine Cslib.OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by omega, fun r => ?_⟩
        simpa using ih r (updateCache cache q r) rem'

/-- Correctness and trace containment of `execTreeToOracleComp` whenever all cache-consistent
oracles issue at most `rem` uncached queries. -/
theorem evalOracleComp_execTreeToOracleComp {α : Type} (t : ExecTree α) (coins : CoinTape)
    (cache : OracleCache) (seen : Finset OracleQuery) (rem : ℕ)
    (hseen : ∀ q, (cache q).isSome ↔ q ∈ seen)
    (hbudget : ∀ H' : Oracle, CacheConsistent H' cache →
      (t.queriesFinset H' coins \ seen).card ≤ rem)
    {H : Oracle} (hH : CacheConsistent H cache) :
    evalOracleComp H (execTreeToOracleComp t coins cache rem) = t.eval H coins ∧
      (queryTrace H (execTreeToOracleComp t coins cache rem)).toFinset ⊆
        t.queriesFinset H coins := by
  induction t generalizing cache seen rem with
  | leaf v =>
    simp [execTreeToOracleComp, ExecTree.eval]
  | readCoin idx cont ih =>
    exact ih (coins idx) cache seen rem hseen hbudget hH
  | readOracle q cont ih =>
    unfold execTreeToOracleComp
    cases hcache : cache q with
    | some r =>
      have hHq : H q = r := hH q r hcache
      have hrec := ih r cache seen rem hseen (fun H' hH' => by
        have hHq' : H' q = r := hH' q r hcache
        have hb := hbudget H' hH'
        have hsub : (cont r).queriesFinset H' coins \ seen ⊆
            (ExecTree.readOracle q cont).queriesFinset H' coins \ seen := by
          intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨?_, hx.2⟩
          simp only [ExecTree.queriesFinset, hHq', Finset.mem_insert]
          exact Or.inr hx.1
        exact (Finset.card_le_card hsub).trans hb) hH
      refine ⟨?_, ?_⟩
      · simpa only [ExecTree.eval, hHq] using hrec.1
      · intro x hx
        simp only [ExecTree.queriesFinset, hHq, Finset.mem_insert]
        exact Or.inr (hrec.2 hx)
    | none =>
      have hqNotSeen : q ∉ seen := by
        rw [← hseen q, hcache]
        simp
      have hpos : 1 ≤ rem := by
        let H0 : Oracle := extendCache cache (fun _ _ => false)
        have hH0 : CacheConsistent H0 cache := cacheConsistent_extendCache cache _
        have hqMem : q ∈ (ExecTree.readOracle q cont).queriesFinset H0 coins \ seen := by
          rw [Finset.mem_sdiff]
          exact ⟨Finset.mem_insert_self q _, hqNotSeen⟩
        have h1 : 1 ≤ ((ExecTree.readOracle q cont).queriesFinset H0 coins \ seen).card :=
          Finset.card_pos.mpr ⟨q, hqMem⟩
        exact h1.trans (hbudget H0 hH0)
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨rem', rfl⟩
      have hrec := ih (H q) (updateCache cache q (H q)) (insert q seen) rem'
        (fun q' => by
          unfold updateCache
          split_ifs with heq
          · subst heq; simp
          · simp [hseen q', heq])
        (fun H' hH' => by
          have hcons : CacheConsistent H' cache := fun q' r' hq' => by
            apply hH' q' r'
            unfold updateCache
            have hne : q' ≠ q := by
              rintro rfl
              rw [hcache] at hq'
              cases hq'
            simp [hne, hq']
          have hHq' : H' q = H q := by
            apply hH' q (H q)
            simp [updateCache]
          have hb := hbudget H' hcons
          have hmemInsert : q ∈ (ExecTree.readOracle q cont).queriesFinset H' coins \ seen := by
            rw [Finset.mem_sdiff]
            exact ⟨Finset.mem_insert_self q _, hqNotSeen⟩
          have hsub : (cont (H q)).queriesFinset H' coins \ insert q seen ⊆
              Finset.erase ((ExecTree.readOracle q cont).queriesFinset H' coins \ seen) q := by
            intro x hx
            rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hx
            rw [Finset.mem_erase, Finset.mem_sdiff]
            refine ⟨hx.2.1, ?_, hx.2.2⟩
            simp only [ExecTree.queriesFinset, hHq', Finset.mem_insert]
            exact Or.inr hx.1
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hmemInsert] at hcard
          omega)
        (cacheConsistent_update hH rfl)
      simp only [evalOracleComp, queryTrace, List.toFinset_cons]
      refine ⟨hrec.1, Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self q _, ?_⟩⟩
      intro x hx
      simp only [ExecTree.queriesFinset, Finset.mem_insert]
      exact Or.inr (hrec.2 hx)

/-! ### Interactive multi-round generator execution (`def:model`, `def:eff`, `def:query-cost`) -/

/-- Output of running rounds sequentially through a history. -/
structure InteractiveResult where
  /-- Current round output string `a_t`. -/
  output : List Bool
  /-- Next round state carried forward. -/
  nextState : List Bool
  /-- Updated coin tape offset. -/
  nextOffset : ℕ
  /-- Valid queries made during this round. -/
  queries : List OracleQuery
  /-- Total query instructions made during this round. -/
  rawQueries : ℕ

/-- Run `d` interactively along a reversed history `[x_t, ..., x_1]`, passing `nextState` and
`nextOffset` from round to round (`[]` gives round `0` from `state = []`, `offset = 0`). -/
@[expose] noncomputable def interactiveRunRev (d : Desc) (H : Oracle) (coins : CoinTape)
    (len : ℕ+) : List (List Bool) → InteractiveResult
  | [] =>
    let st := runHalting d H coins (encodeGenInput len [] []) 0
    let (out, nextSt) := decodeGenOutput st.cfg.tapes.output
    { output := out
      nextState := nextSt
      nextOffset := st.offset
      queries := st.queries
      rawQueries := st.rawQueries }
  | x :: rest =>
    let prev := interactiveRunRev d H coins len rest
    let hist := (x :: rest).reverse
    let st := runHalting d H coins (encodeGenInput len hist prev.nextState) prev.nextOffset
    let (out, nextSt) := decodeGenOutput st.cfg.tapes.output
    { output := out
      nextState := nextSt
      nextOffset := st.offset
      queries := st.queries
      rawQueries := st.rawQueries }

theorem interactiveRunRev_nil (d : Desc) (H : Oracle) (coins : CoinTape) (len : ℕ+) :
    interactiveRunRev d H coins len [] =
      (let st := runHalting d H coins (encodeGenInput len [] []) 0
       let (out, nextSt) := decodeGenOutput st.cfg.tapes.output
       { output := out, nextState := nextSt, nextOffset := st.offset,
         queries := st.queries, rawQueries := st.rawQueries }) := rfl

theorem interactiveRunRev_cons (d : Desc) (H : Oracle) (coins : CoinTape) (len : ℕ+)
    (x : List Bool) (rest : List (List Bool)) :
    interactiveRunRev d H coins len (x :: rest) =
      (let prev := interactiveRunRev d H coins len rest
       let hist := (x :: rest).reverse
       let st := runHalting d H coins (encodeGenInput len hist prev.nextState) prev.nextOffset
       let (out, nextSt) := decodeGenOutput st.cfg.tapes.output
       { output := out, nextState := nextSt, nextOffset := st.offset,
         queries := st.queries, rawQueries := st.rawQueries }) := rfl

/-- Output `a_t` produced by interactive generator `d` at history `hist` (`def:model`). -/
@[expose] noncomputable def interactiveOutput (d : Desc) (H : Oracle) (coins : CoinTape)
    (len : ℕ+) (hist : List (List Bool)) : List Bool :=
  (interactiveRunRev d H coins len hist.reverse).output

/-- Expansion of `interactiveOutput`. -/
theorem interactiveOutput_eq (d : Desc) (H : Oracle) (coins : CoinTape) (len : ℕ+)
    (hist : List (List Bool)) :
    interactiveOutput d H coins len hist =
      (interactiveRunRev d H coins len hist.reverse).output := rfl

/-- Raw query count of the final round in `hist`. -/
@[expose] noncomputable def interactiveRoundRawQueries (d : Desc) (H : Oracle) (coins : CoinTape)
    (len : ℕ+) (hist : List (List Bool)) : ℕ :=
  (interactiveRunRev d H coins len hist.reverse).rawQueries

/-- Expansion of `interactiveRoundRawQueries`. -/
theorem interactiveRoundRawQueries_eq (d : Desc) (H : Oracle) (coins : CoinTape) (len : ℕ+)
    (hist : List (List Bool)) :
    interactiveRoundRawQueries d H coins len hist =
      (interactiveRunRev d H coins len hist.reverse).rawQueries := rfl

/-- Halting predicate along all rounds of `hist` for interactive execution of `d` on
`(H, coins, len)`. -/
@[expose] def HaltsInteractive (d : Desc) (H : Oracle) (coins : CoinTape) (len : ℕ+) :
    List (List Bool) → Prop
  | [] => HaltsOn d H coins (encodeGenInput len [] []) 0
  | x :: rest =>
    HaltsInteractive d H coins len rest ∧
      let prev := interactiveRunRev d H coins len rest
      HaltsOn d H coins (encodeGenInput len (x :: rest).reverse prev.nextState) prev.nextOffset

/-- Uniform oracle generator (`def:eff`): a single finite description `Universal.Desc` halting on
every valid game history, for every oracle realization and every random tape. -/
structure UniformOracleGenerator where
  /-- Finite probabilistic oracle Turing machine description. -/
  desc : Desc
  /-- Halts at every round along every valid history, for every `(H, coins)`. -/
  halts : ∀ (H : Oracle) (coins : CoinTape) (len : ℕ+) (hist : List (List Bool)),
    IsValidHistory len hist → HaltsInteractive desc H coins len hist.reverse

/-- `UniformOracleGenerator` descriptions form a countable family via `Universal.eDesc`. -/
instance instCountableDesc : Countable Desc :=
  eDesc.injective.countable

/-- Uniform polynomial-query access (`def:query-cost`): there exist a polynomial `r_G` and
degree `d ≥ 0` bounding per-output queries by `r_G(λ) * (i + 1)^d` uniformly over all
valid histories, oracles, and coin tapes. -/
@[expose] def IsPolyQueryGenerator (G : UniformOracleGenerator) : Prop :=
  ∃ (d : ℕ) (r : ℕ → ℕ), Cslib.PolynomiallyBounded r ∧
    ∀ (H : Oracle) (coins : CoinTape) (len : ℕ+) (hist : List (List Bool)),
      IsValidHistory len hist →
        interactiveRoundRawQueries G.desc H coins len hist ≤ r len.val * (hist.length + 1) ^ d

/-- Sequence of outputs `a_0, a_1, ...` produced by generator `G` against `(H, coins, len)` on
enumeration `σ`. -/
@[expose] noncomputable def generatorOutputs (G : UniformOracleGenerator) (H : Oracle)
    (coins : CoinTape) (len : ℕ+) (σ : ℕ+ → List Bool) (t : ℕ) : List Bool :=
  interactiveOutput G.desc H coins len (history σ t)

/-- Expansion of `generatorOutputs`. -/
theorem generatorOutputs_eq (G : UniformOracleGenerator) (H : Oracle) (coins : CoinTape)
    (len : ℕ+) (σ : ℕ+ → List Bool) (t : ℕ) :
    generatorOutputs G H coins len σ t = interactiveOutput G.desc H coins len (history σ t) := rfl

/-- Expected finite-horizon mistake count `E_G[mist_{<W}(G, L, σ)]` over `coinMeasure`. -/
@[expose] noncomputable def expectedMistakesLT (G : UniformOracleGenerator) (H : Oracle)
    (len : ℕ+) (L : Set (List Bool)) (σ : ℕ+ → List Bool) (W : ℕ) : ℝ :=
  ∫ coins : CoinTape, (mistakesLT L σ (generatorOutputs G H coins len σ) W : ℝ) ∂coinMeasure

/-- Integral expansion of `expectedMistakesLT`. -/
theorem expectedMistakesLT_eq (G : UniformOracleGenerator) (H : Oracle) (len : ℕ+)
    (L : Set (List Bool)) (σ : ℕ+ → List Bool) (W : ℕ) :
    expectedMistakesLT G H len L σ W =
      ∫ coins : CoinTape, (mistakesLT L σ (generatorOutputs G H coins len σ) W : ℝ)
        ∂coinMeasure := rfl

/-- Extensionality for `InteractiveResult`. -/
theorem InteractiveResult.ext_iff' {r₁ r₂ : InteractiveResult} :
    r₁ = r₂ ↔ r₁.output = r₂.output ∧ r₁.nextState = r₂.nextState ∧
      r₁.nextOffset = r₂.nextOffset ∧ r₁.queries = r₂.queries ∧
      r₁.rawQueries = r₂.rawQueries := by
  cases r₁; cases r₂; simp

/-- `InteractiveResult` is countable. -/
instance instCountableInteractiveResult : Countable InteractiveResult := by
  refine Function.Injective.countable
    (β := List Bool × List Bool × ℕ × List OracleQuery × ℕ)
    (f := fun r => (r.output, r.nextState, r.nextOffset, r.queries, r.rawQueries)) ?_
  intro r₁ r₂ h
  exact InteractiveResult.ext_iff'.mpr
    ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).1,
      (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1,
      (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).1,
      (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).2⟩

/-- Summary result extracted from a machine execution state. -/
@[expose] def InteractiveResult.ofExecState {d : Desc} {x : List ℕ}
    (st : ExecState d x) : InteractiveResult :=
  let (out, nextSt) := decodeGenOutput st.cfg.tapes.output
  { output := out
    nextState := nextSt
    nextOffset := st.offset
    queries := st.queries
    rawQueries := st.rawQueries }

/-- Pointwise cache extension preorder `c₁ ⊑ c₂`. -/
@[expose] def CacheLe (c₁ c₂ : OracleCache) : Prop :=
  ∀ q r, c₁ q = some r → c₂ q = some r

theorem cacheLe_refl (c : OracleCache) : CacheLe c c :=
  fun _ _ h => h

theorem cacheLe_trans {c₁ c₂ c₃ : OracleCache} (h₁ : CacheLe c₁ c₂) (h₂ : CacheLe c₂ c₃) :
    CacheLe c₁ c₃ :=
  fun q r hq => h₂ q r (h₁ q r hq)

theorem cacheConsistent_of_cacheLe {H : Oracle} {c₁ c₂ : OracleCache}
    (hle : CacheLe c₁ c₂) (hc : CacheConsistent H c₂) : CacheConsistent H c₁ :=
  fun q r hq => hc q r (hle q r hq)

theorem cacheLe_update {cache : OracleCache} {oq : OracleQuery}
    {ans : Cslib.BitString oq.len} (hnone : cache oq = none) :
    CacheLe cache (updateCache cache oq ans) := by
  intro q r hq
  unfold updateCache
  split_ifs with heq
  · subst heq
    rw [hnone] at hq
    cases hq
  · exact hq

/-- Every cache-consistent subset of `Oracle` is closed in the product topology. -/
theorem isClosed_cacheConsistent (cache : OracleCache) :
    IsClosed { H : Oracle | CacheConsistent H cache } := by
  have heq : { H : Oracle | CacheConsistent H cache } =
      ⋂ q : OracleQuery, ⋂ r : Cslib.BitString q.len, ⋂ (_ : cache q = some r),
        { H : Oracle | H q = r } := by
    ext H
    simp [CacheConsistent]
  rw [heq]
  refine isClosed_iInter fun q => isClosed_iInter fun r => isClosed_iInter fun _ => ?_
  have hc : Continuous (fun H : Oracle => H q) := continuous_apply q
  change IsClosed ((fun H : Oracle => H q) ⁻¹' ({r} : Set (Cslib.BitString q.len)))
  exact (isClosed_discrete _).preimage hc

/-- Compactness of `{ H | CacheConsistent H cache }` yields a uniform halting step bound on any
subset of `Oracle` defined by a partial cache. -/
theorem exists_uniform_haltTime_on_cache {d : Desc} {coins : CoinTape} {x : List ℕ}
    {offset0 : ℕ} (cache : OracleCache)
    (h : ∀ H : Oracle, CacheConsistent H cache → HaltsOn d H coins x offset0) :
    ∃ N : ℕ, ∀ H : Oracle, CacheConsistent H cache →
      (stepN d H coins x offset0 N).cfg.tapes.state = none := by
  let U : ℕ → Set Oracle := fun n =>
    { H : Oracle | (stepN d H coins x offset0 n).cfg.tapes.state = none }
  have hopen : ∀ n : ℕ, IsOpen (U n) := by
    intro n
    have heq : U n = { H : Oracle |
        ((execTreeSteps d n (initExecState d x offset0)).eval H coins).cfg.tapes.state =
          none } := by
      ext H
      simp only [U, Set.mem_ofPred_eq, stepN, execTreeSteps_eval]
    rw [heq]
    exact isOpen_execTree_eval (execTreeSteps d n (initExecState d x offset0)) coins
      (fun st : ExecState d x => st.cfg.tapes.state = none)
  have hcov : { H : Oracle | CacheConsistent H cache } ⊆ ⋃ n : ℕ, U n := by
    intro H hH
    obtain ⟨n, hn⟩ := h H hH
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨s, hs⟩ := (isClosed_cacheConsistent cache).isCompact.elim_finite_subcover U hopen hcov
  refine ⟨s.sup id, fun H hH => ?_⟩
  have hmem := hs hH
  simp only [Set.mem_iUnion] at hmem
  rcases hmem with ⟨n, hns, hnH⟩
  have hle : n ≤ s.sup id := Finset.le_sup (f := id) hns
  rw [stepN_eq_of_le_halted hle hnH]
  exact hnH

end Papers.arxiv_2608_05029
