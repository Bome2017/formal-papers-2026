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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Simulation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords
public import Papers.arxiv_2608_05029.Machines

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Interactive Execution Trees, Measurability, and Universal Compilation (`arXiv:2608.05029`)

This module extends `Machines.lean` with:

- Conversion of multi-round interactive executions of `UniformOracleGenerator` into query-bounded
  `Cslib.OracleComp TaggedOracleSpec` programs (`interactiveExecTree`,
  `interactiveToOracleComp`, `isQueryBounded_interactiveToOracleComp`,
  `evalOracleComp_interactiveToOracleComp`).
- Joint measurability of multi-round outputs and mistake counts on product spaces over `Oracle`
  and `CoinTape`.
- Compilation `descOfMachine` / `reindexFinPTM` from `MultiTapePTM` into `Universal.Desc`, with
  exact step-by-step correspondence to `stepOne`, `HaltsOn`, and `runHalting`.
-/

public section

namespace Papers.arxiv_2608_05029

open MeasureTheory ProbabilityTheory Cslib Cslib.Probability
open Turing Turing.MultiTapeTM Turing.MultiTapePTM Turing.MultiTapePTM.Universal

/-! ### Auxiliary lemmas for `OracleComp` and `ExecTree` -/

/-- Query bounds are preserved under functorial `Functor.map`. -/
theorem isQueryBounded_map {α β : Type} (f : α → β)
    {p : Cslib.OracleComp TaggedOracleSpec α} {T : ℕ}
    (hb : Cslib.OracleComp.IsQueryBounded p T) :
    Cslib.OracleComp.IsQueryBounded (f <$> p) T := by
  induction hb with
  | pure a n => exact Cslib.OracleComp.IsCostBounded.pure (f a) n
  | liftBind q cont n _hcont ih =>
    exact Cslib.OracleComp.IsCostBounded.liftBind q (fun y => f <$> cont y) n ih

/-- `evalOracleComp` commutes with `Functor.map`. -/
@[simp]
theorem evalOracleComp_map {α β : Type} (H : Oracle) (f : α → β)
    (p : Cslib.OracleComp TaggedOracleSpec α) :
    evalOracleComp H (f <$> p) = f (evalOracleComp H p) := by
  induction p with
  | pure a => rfl
  | liftBind q cont ih => exact ih (H q)

/-- `queryTrace` is invariant under `Functor.map`. -/
@[simp]
theorem queryTrace_map {α β : Type} (H : Oracle) (f : α → β)
    (p : Cslib.OracleComp TaggedOracleSpec α) :
    queryTrace H (f <$> p) = queryTrace H p := by
  induction p with
  | pure a => rfl
  | liftBind q cont ih => exact congrArg (q :: ·) (ih (H q))

/-- Functorial map over an `ExecTree`. -/
@[expose] def ExecTree.map {α β : Type*} (f : α → β) : ExecTree α → ExecTree β
  | .leaf v => .leaf (f v)
  | .readCoin idx cont => .readCoin idx (fun b => (cont b).map f)
  | .readOracle q cont => .readOracle q (fun y => (cont y).map f)

@[simp]
theorem ExecTree.eval_map {α β : Type*} (f : α → β) (t : ExecTree α)
    (H : Oracle) (coins : CoinTape) :
    (t.map f).eval H coins = f (t.eval H coins) := by
  induction t with
  | leaf v => rfl
  | readCoin idx cont ih => exact ih (coins idx)
  | readOracle q cont ih => exact ih (H q)

@[simp]
theorem ExecTree.queriesFinset_map {α β : Type*} (f : α → β) (t : ExecTree α)
    (H : Oracle) (coins : CoinTape) :
    (t.map f).queriesFinset H coins = t.queriesFinset H coins := by
  induction t with
  | leaf v => rfl
  | readCoin idx cont ih => exact ih (coins idx)
  | readOracle q cont ih => exact congrArg (insert q) (ih (H q))

/-- Default dummy `InteractiveResult` used only in unreachable branches. -/
instance instInhabitedInteractiveResult : Inhabited InteractiveResult :=
  ⟨⟨[], [], 0, [], 0⟩⟩

/-- Cache-aware sequencing of two `ExecTree` computations: as the tree walks oracle branches on
`(H, coins)`, it extends the functional `OracleCache` without duplicating already-cached queries. -/
@[expose] def ExecTree.bindWithCache {α β : Type*} (t : ExecTree α) (cache : OracleCache)
    (f : α → OracleCache → ExecTree β) : ExecTree β :=
  match t with
  | .leaf v => f v cache
  | .readCoin idx cont => .readCoin idx (fun b => (cont b).bindWithCache cache f)
  | .readOracle q cont =>
    match cache q with
    | some r => (cont r).bindWithCache cache f
    | none => .readOracle q (fun r => (cont r).bindWithCache (updateCache cache q r) f)

/-- Joint specification for `ExecTree.bindWithCache` along any cache-consistent oracle `H`:
evaluation, cache consistency, prefix-equivalence on `cache'`, and query-set inclusion. -/
theorem ExecTree.bindWithCache_spec {α β : Type*} (t : ExecTree α) (cache : OracleCache)
    (f : α → OracleCache → ExecTree β) (H : Oracle) (coins : CoinTape)
    (hH : CacheConsistent H cache) :
    ∃ cache',
      CacheLe cache cache' ∧
      CacheConsistent H cache' ∧
      (∀ H' : Oracle, CacheConsistent H' cache' → t.eval H' coins = t.eval H coins) ∧
      (t.bindWithCache cache f).eval H coins = (f (t.eval H coins) cache').eval H coins ∧
      (t.bindWithCache cache f).queriesFinset H coins ⊆
        t.queriesFinset H coins ∪ (f (t.eval H coins) cache').queriesFinset H coins := by
  induction t generalizing cache with
  | leaf v =>
    refine ⟨cache, cacheLe_refl cache, hH, fun _ _ => rfl, rfl, ?_⟩
    simp [ExecTree.bindWithCache]
  | readCoin idx cont ih =>
    obtain ⟨cache', hle, hH', heq, heval, hsub⟩ := ih (coins idx) cache hH
    exact ⟨cache', hle, hH', fun H' hH'' => heq H' hH'', heval, hsub⟩
  | readOracle q cont ih =>
    unfold ExecTree.bindWithCache
    cases hcache : cache q with
    | some r =>
      have hHr : H q = r := hH q r hcache
      obtain ⟨cache', hle, hH', heq, heval, hsub⟩ := ih r cache hH
      refine ⟨cache', hle, hH', fun H' hH'' => ?_, ?_, ?_⟩
      · have hH'r : H' q = r := hH'' q r (hle q r hcache)
        simp only [ExecTree.eval_readOracle, hHr, hH'r]
        exact heq H' hH''
      · simpa only [ExecTree.eval_readOracle, hHr] using heval
      · simp only [ExecTree.queriesFinset_readOracle, ExecTree.eval_readOracle, hHr]
        intro x hx
        rcases Finset.mem_union.mp (hsub hx) with hleft | hright
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hleft)
        · exact Finset.mem_union_right _ hright
    | none =>
      have hupd : CacheConsistent H (updateCache cache q (H q)) := cacheConsistent_update hH rfl
      obtain ⟨cache', hle, hH', heq, heval, hsub⟩ := ih (H q) (updateCache cache q (H q)) hupd
      refine ⟨cache', cacheLe_trans (cacheLe_update hcache) hle, hH', fun H' hH'' => ?_, heval, ?_⟩
      · have hupdEq : updateCache cache q (H q) q = some (H q) := updateCache_self cache q (H q)
        have hH'q : H' q = H q := hH'' q (H q) (hle q (H q) hupdEq)
        simp only [ExecTree.eval_readOracle, hH'q]
        exact heq H' hH''
      · simp only [ExecTree.queriesFinset_readOracle, ExecTree.eval_readOracle]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · rcases Finset.mem_union.mp (hsub hx') with hleft | hright
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hleft)
          · exact Finset.mem_union_right _ hright

/-! ### Interactive execution tree and `OracleComp` conversion (`def:query-cost`, `lem:hard`) -/

/-- Cumulative number of raw oracle queries issued across all rounds of a reversed history. -/
@[expose] noncomputable def interactiveCumulRawQueries (d : Desc) (H : Oracle) (coins : CoinTape)
    (len : ℕ+) : List (List Bool) → ℕ
  | [] => (interactiveRunRev d H coins len []).rawQueries
  | x :: rest =>
    interactiveCumulRawQueries d H coins len rest +
      (interactiveRunRev d H coins len (x :: rest)).rawQueries

/-- Dropping the head of a reversed history preserves `IsValidHistory`. -/
theorem isValidHistory_of_reverse_cons {len : ℕ+} {x : List Bool} {rest : List (List Bool)}
    (h : IsValidHistory len (x :: rest).reverse) :
    IsValidHistory len rest.reverse := by
  rcases h with ⟨hnodup, hmem⟩
  rw [List.reverse_cons] at hnodup hmem
  refine ⟨(List.nodup_append.mp hnodup).1, fun y hy => hmem y (List.mem_append_left [x] hy)⟩

/-- Uniform polynomial per-output query cap implies cumulative query count at horizon
`t = hist.length` is bounded by `r len.val * (t + 1) ^ (d + 1)`. -/
theorem interactiveCumulRawQueries_le_of_polyQuery {G : UniformOracleGenerator}
    {d : ℕ} {r : ℕ → ℕ}
    (hcap : ∀ (H : Oracle) (coins : CoinTape) (len : ℕ+) (hist : List (List Bool)),
      IsValidHistory len hist →
        interactiveRoundRawQueries G.desc H coins len hist ≤ r len.val * (hist.length + 1) ^ d)
    (H : Oracle) (coins : CoinTape) (len : ℕ+) (revHist : List (List Bool))
    (hvalid : IsValidHistory len revHist.reverse) :
    interactiveCumulRawQueries G.desc H coins len revHist ≤
      r len.val * (revHist.length + 1) ^ (d + 1) := by
  suffices hsum : interactiveCumulRawQueries G.desc H coins len revHist ≤
      ∑ i ∈ Finset.range (revHist.length + 1), r len.val * (i + 1) ^ d by
    calc interactiveCumulRawQueries G.desc H coins len revHist
        ≤ ∑ i ∈ Finset.range (revHist.length + 1), r len.val * (i + 1) ^ d := hsum
      _ ≤ ∑ _i ∈ Finset.range (revHist.length + 1), r len.val * (revHist.length + 1) ^ d := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi d)
      _ = r len.val * (revHist.length + 1) ^ (d + 1) := by
          simp [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ]
          ring
  induction revHist with
  | nil =>
    have hcur := hcap H coins len [] hvalid
    rw [interactiveRoundRawQueries_eq] at hcur
    simpa [interactiveCumulRawQueries, List.length_nil] using hcur
  | cons x rest ih =>
    have hprev := ih (isValidHistory_of_reverse_cons hvalid)
    have hcur := hcap H coins len (x :: rest).reverse hvalid
    rw [interactiveRoundRawQueries_eq] at hcur
    simp only [List.reverse_reverse, List.length_reverse, List.length_cons] at hcur
    calc interactiveCumulRawQueries G.desc H coins len (x :: rest)
        = interactiveCumulRawQueries G.desc H coins len rest +
            (interactiveRunRev G.desc H coins len (x :: rest)).rawQueries := rfl
      _ ≤ (∑ i ∈ Finset.range (rest.length + 1), r len.val * (i + 1) ^ d) +
            r len.val * (rest.length + 1 + 1) ^ d := Nat.add_le_add hprev hcur
      _ = ∑ i ∈ Finset.range (rest.length + 1 + 1), r len.val * (i + 1) ^ d := by
          rw [Finset.sum_range_succ (fun i => r len.val * (i + 1) ^ d) (rest.length + 1)]

/-- Auxiliary `ExecTree` builder along a reversed history with current cache `cache`. -/
@[expose] noncomputable def interactiveExecTreeAux (d : Desc) (coins : CoinTape) (len : ℕ+) :
    List (List Bool) → OracleCache → ExecTree InteractiveResult
  | [], cache => by
    classical
    exact if hc : ∀ H : Oracle, CacheConsistent H cache →
        HaltsOn d H coins (encodeGenInput len [] []) 0 then
      let N := Classical.choose (exists_uniform_haltTime_on_cache cache hc)
      (execTreeSteps d N (initExecState d (encodeGenInput len [] []) 0)).map
        InteractiveResult.ofExecState
    else
      .leaf default
  | x :: rest, cache =>
    (interactiveExecTreeAux d coins len rest cache).bindWithCache cache fun prev cache' => by
      classical
      exact if hc : ∀ H : Oracle, CacheConsistent H cache' →
          HaltsOn d H coins (encodeGenInput len (x :: rest).reverse prev.nextState)
            prev.nextOffset then
        let N := Classical.choose (exists_uniform_haltTime_on_cache cache' hc)
        (execTreeSteps d N
          (initExecState d (encodeGenInput len (x :: rest).reverse prev.nextState)
            prev.nextOffset)).map
          InteractiveResult.ofExecState
      else
        .leaf default

/-- Correctness and query-cardinality bound for `interactiveExecTreeAux` on any cache where
the machine halts interactively. -/
theorem interactiveExecTreeAux_spec (d : Desc) (coins : CoinTape) (len : ℕ+)
    (revHist : List (List Bool)) (cache : OracleCache)
    (hh : ∀ H : Oracle, CacheConsistent H cache → HaltsInteractive d H coins len revHist) :
    ∀ H : Oracle, CacheConsistent H cache →
      (interactiveExecTreeAux d coins len revHist cache).eval H coins =
        interactiveRunRev d H coins len revHist ∧
      ((interactiveExecTreeAux d coins len revHist cache).queriesFinset H coins).card ≤
        interactiveCumulRawQueries d H coins len revHist := by
  induction revHist generalizing cache with
  | nil =>
    intro H hH
    classical
    have hc : ∀ H' : Oracle, CacheConsistent H' cache →
        HaltsOn d H' coins (encodeGenInput len [] []) 0 := fun H' hH' => hh H' hH'
    unfold interactiveExecTreeAux
    split_ifs
    set N := Classical.choose (exists_uniform_haltTime_on_cache cache hc)
    have hN : ∀ H' : Oracle, CacheConsistent H' cache →
        (stepN d H' coins (encodeGenInput len [] []) 0 N).cfg.tapes.state = none :=
      Classical.choose_spec (exists_uniform_haltTime_on_cache cache hc)
    have hhalt : runHalting d H coins (encodeGenInput len [] []) 0 =
        stepN d H coins (encodeGenInput len [] []) 0 N :=
      runHalting_eq_stepN_of_halted (hN H hH)
    refine ⟨?_, ?_⟩
    · simp only [ExecTree.eval_map, execTreeSteps_eval]
      change InteractiveResult.ofExecState (stepN d H coins (encodeGenInput len [] []) 0 N) =
        interactiveRunRev d H coins len []
      rw [← hhalt]
      rfl
    · simp only [ExecTree.queriesFinset_map]
      have hcard := card_execTreeSteps_queriesFinset_le d H coins N
        (initExecState d (encodeGenInput len [] []) 0)
      change ((execTreeSteps d N (initExecState d (encodeGenInput len [] []) 0)).queriesFinset H
          coins).card ≤ (runHalting d H coins (encodeGenInput len [] []) 0).rawQueries
      rw [hhalt, stepN_eq_iterate]
      simpa using hcard
  | cons x rest ih =>
    intro H hH
    have hhRest : ∀ H' : Oracle, CacheConsistent H' cache →
        HaltsInteractive d H' coins len rest := fun H' hH' => (hh H' hH').1
    obtain ⟨cache', hle, hH', heq, heval, hsub⟩ :=
      (interactiveExecTreeAux d coins len rest cache).bindWithCache_spec cache
        (fun prev c' => by
          classical
          exact if hc : ∀ H' : Oracle, CacheConsistent H' c' →
              HaltsOn d H' coins (encodeGenInput len (x :: rest).reverse prev.nextState)
                prev.nextOffset then
            let N := Classical.choose (exists_uniform_haltTime_on_cache c' hc)
            (execTreeSteps d N
              (initExecState d (encodeGenInput len (x :: rest).reverse prev.nextState)
                prev.nextOffset)).map
              InteractiveResult.ofExecState
          else
            .leaf default)
        H coins hH
    have hRestH := ih cache hhRest H hH
    set prev := interactiveRunRev d H coins len rest
    have hEvalPrev : (interactiveExecTreeAux d coins len rest cache).eval H coins = prev :=
      hRestH.1
    have hc' : ∀ H' : Oracle, CacheConsistent H' cache' →
        HaltsOn d H' coins (encodeGenInput len (x :: rest).reverse prev.nextState)
          prev.nextOffset := by
      intro H' hH''
      have hH''0 : CacheConsistent H' cache := cacheConsistent_of_cacheLe hle hH''
      have hEvalH' := heq H' hH''
      have hPrevH' := (ih cache hhRest H' hH''0).1
      have hEqPrev : interactiveRunRev d H' coins len rest = prev := by
        rw [← hPrevH', hEvalH', hEvalPrev]
      have hRound := (hh H' hH''0).2
      simpa only [hEqPrev] using hRound
    classical
    unfold interactiveExecTreeAux
    rw [heval, hEvalPrev]
    dsimp only
    split_ifs
    set N := Classical.choose (exists_uniform_haltTime_on_cache cache' hc')
    have hN : ∀ H' : Oracle, CacheConsistent H' cache' →
        (stepN d H' coins (encodeGenInput len (x :: rest).reverse prev.nextState)
          prev.nextOffset N).cfg.tapes.state = none :=
      Classical.choose_spec (exists_uniform_haltTime_on_cache cache' hc')
    have hhalt : runHalting d H coins (encodeGenInput len (x :: rest).reverse prev.nextState)
        prev.nextOffset =
        stepN d H coins (encodeGenInput len (x :: rest).reverse prev.nextState)
          prev.nextOffset N :=
      runHalting_eq_stepN_of_halted (hN H hH')
    refine ⟨?_, ?_⟩
    · simp only [ExecTree.eval_map, execTreeSteps_eval]
      change InteractiveResult.ofExecState
          (stepN d H coins (encodeGenInput len (x :: rest).reverse prev.nextState)
            prev.nextOffset N) =
        interactiveRunRev d H coins len (x :: rest)
      rw [← hhalt]
      rfl
    · have hcardUnion : ((interactiveExecTreeAux d coins len (x :: rest) cache).queriesFinset H
          coins).card ≤
          ((interactiveExecTreeAux d coins len rest cache).queriesFinset H coins).card +
            ((execTreeSteps d N (initExecState d
              (encodeGenInput len (x :: rest).reverse prev.nextState)
                prev.nextOffset)).queriesFinset H coins).card := by
        have hs' : (interactiveExecTreeAux d coins len (x :: rest) cache).queriesFinset H coins ⊆
            (interactiveExecTreeAux d coins len rest cache).queriesFinset H coins ∪
              (execTreeSteps d N (initExecState d
                (encodeGenInput len (x :: rest).reverse prev.nextState)
                  prev.nextOffset)).queriesFinset H coins := by
          intro q hq
          have hq' := hsub hq
          rw [hEvalPrev] at hq'
          dsimp only at hq'
          split_ifs at hq'
          simpa only [ExecTree.queriesFinset_map] using hq'
        exact (Finset.card_le_card hs').trans (Finset.card_union_le _ _)
      have hcardStep := card_execTreeSteps_queriesFinset_le d H coins N
        (initExecState d (encodeGenInput len (x :: rest).reverse prev.nextState) prev.nextOffset)
      have hcardCur : ((execTreeSteps d N (initExecState d
          (encodeGenInput len (x :: rest).reverse prev.nextState) prev.nextOffset)).queriesFinset H
            coins).card ≤ (interactiveRunRev d H coins len (x :: rest)).rawQueries := by
        change _ ≤ (runHalting d H coins (encodeGenInput len (x :: rest).reverse prev.nextState)
          prev.nextOffset).rawQueries
        rw [hhalt, stepN_eq_iterate]
        simpa using hcardStep
      exact hcardUnion.trans (Nat.add_le_add hRestH.2 hcardCur)

/-- Adaptive finite `ExecTree` capturing interactive execution of `G` across `hist`. -/
@[expose] noncomputable def interactiveExecTree (G : UniformOracleGenerator) (coins : CoinTape)
    (len : ℕ+) (hist : List (List Bool)) : ExecTree InteractiveResult :=
  interactiveExecTreeAux G.desc coins len hist.reverse (fun _ => none)

/-- Compile an interactive execution of `G` across `hist` with fixed coins `coins` into a
query-bounded `Cslib.OracleComp TaggedOracleSpec (List Bool)`. -/
@[expose] noncomputable def interactiveToOracleComp (G : UniformOracleGenerator) (coins : CoinTape)
    (len : ℕ+) (hist : List (List Bool)) (T : ℕ) :
    Cslib.OracleComp TaggedOracleSpec (List Bool) :=
  (fun r : InteractiveResult => r.output) <$>
    execTreeToOracleComp (interactiveExecTree G coins len hist) coins (fun _ => none) T

/-- `interactiveToOracleComp` always respects its explicit query budget `T`. -/
theorem isQueryBounded_interactiveToOracleComp (G : UniformOracleGenerator) (coins : CoinTape)
    (len : ℕ+) (hist : List (List Bool)) (T : ℕ) :
    Cslib.OracleComp.IsQueryBounded (interactiveToOracleComp G coins len hist T) T := by
  unfold interactiveToOracleComp
  exact isQueryBounded_map (fun r => r.output)
    (isQueryBounded_execTreeToOracleComp (interactiveExecTree G coins len hist) coins
      (fun _ => none) T)

/-- If the cumulative query bound `T` exceeds the queries made by `G` on `hist` for every oracle,
then `interactiveToOracleComp` evaluates exactly to `interactiveOutput`. -/
theorem evalOracleComp_interactiveToOracleComp {G : UniformOracleGenerator}
    (coins : CoinTape) {len : ℕ+} {hist : List (List Bool)}
    (hvalid : IsValidHistory len hist) {T : ℕ}
    (hbound : ∀ H' : Oracle,
      interactiveCumulRawQueries G.desc H' coins len hist.reverse ≤ T)
    (H : Oracle) :
    evalOracleComp H (interactiveToOracleComp G coins len hist T) =
      interactiveOutput G.desc H coins len hist := by
  have hh : ∀ H' : Oracle, CacheConsistent H' (fun _ => none) →
      HaltsInteractive G.desc H' coins len hist.reverse := fun H' _ =>
    G.halts H' coins len hist hvalid
  have hspec := fun H' => interactiveExecTreeAux_spec G.desc coins len hist.reverse (fun _ => none)
    hh H' (fun _ _ h => by cases h)
  unfold interactiveToOracleComp interactiveExecTree
  rw [interactiveOutput_eq, evalOracleComp_map]
  have heval := (evalOracleComp_execTreeToOracleComp
    (interactiveExecTreeAux G.desc coins len hist.reverse (fun _ => none))
    coins (fun _ => none) ∅ T
    (fun q => by simp)
    (fun H' _ => by
      simp only [Finset.sdiff_empty]
      exact (hspec H').2.trans (hbound H'))
    (H := H)
    (fun _ _ h => by cases h)).1
  rw [heval, (hspec H).1]

/-! ### Measurability of interactive runs and mistake counts -/

/-- Each finite step state equality `{ (H, coins) | stepN d H coins x offset0 n = st }` is
measurable on `Oracle × CoinTape`. -/
theorem measurableSet_stepN_eq (d : Desc) (x : List ℕ) (offset0 n : ℕ) (st : ExecState d x) :
    MeasurableSet { p : Oracle × CoinTape | stepN d p.1 p.2 x offset0 n = st } := by
  classical
  let f : ExecState d x → Bool := fun s => decide (s = st)
  have hm : Measurable (fun p : Oracle × CoinTape =>
      f ((execTreeSteps d n (initExecState d x offset0)).eval p.1 p.2)) :=
    measurable_execTree_eval (execTreeSteps d n (initExecState d x offset0)) f
  have hpre : { p : Oracle × CoinTape | stepN d p.1 p.2 x offset0 n = st } =
      (fun p : Oracle × CoinTape =>
        f ((execTreeSteps d n (initExecState d x offset0)).eval p.1 p.2)) ⁻¹' {true} := by
    ext p
    simp [f, stepN_eq_iterate, execTreeSteps_eval]
  rw [hpre]
  exact hm (measurableSet_singleton true)

/-- Halting at step `n` is measurable on `Oracle × CoinTape`. -/
theorem measurableSet_stepN_state_none (d : Desc) (x : List ℕ) (offset0 n : ℕ) :
    MeasurableSet
      { p : Oracle × CoinTape | (stepN d p.1 p.2 x offset0 n).cfg.tapes.state = none } := by
  classical
  let f : ExecState d x → Bool := fun s => decide (s.cfg.tapes.state = none)
  have hm : Measurable (fun p : Oracle × CoinTape =>
      f ((execTreeSteps d n (initExecState d x offset0)).eval p.1 p.2)) :=
    measurable_execTree_eval (execTreeSteps d n (initExecState d x offset0)) f
  have hpre : { p : Oracle × CoinTape | (stepN d p.1 p.2 x offset0 n).cfg.tapes.state = none } =
      (fun p : Oracle × CoinTape =>
        f ((execTreeSteps d n (initExecState d x offset0)).eval p.1 p.2)) ⁻¹' {true} := by
    ext p
    simp [f, stepN_eq_iterate, execTreeSteps_eval]
  rw [hpre]
  exact hm (measurableSet_singleton true)

/-- Equality of `InteractiveResult.ofExecState (stepN ...)` to `r` is measurable. -/
theorem measurableSet_stepN_ofExecState_eq (d : Desc) (x : List ℕ) (offset0 n : ℕ)
    (r : InteractiveResult) :
    MeasurableSet { p : Oracle × CoinTape |
      InteractiveResult.ofExecState (stepN d p.1 p.2 x offset0 n) = r } := by
  classical
  let f : ExecState d x → Bool := fun s => decide (InteractiveResult.ofExecState s = r)
  have hm : Measurable (fun p : Oracle × CoinTape =>
      f ((execTreeSteps d n (initExecState d x offset0)).eval p.1 p.2)) :=
    measurable_execTree_eval (execTreeSteps d n (initExecState d x offset0)) f
  have hpre : { p : Oracle × CoinTape |
      InteractiveResult.ofExecState (stepN d p.1 p.2 x offset0 n) = r } =
      (fun p : Oracle × CoinTape =>
        f ((execTreeSteps d n (initExecState d x offset0)).eval p.1 p.2)) ⁻¹' {true} := by
    ext p
    simp [f, stepN_eq_iterate, execTreeSteps_eval]
  rw [hpre]
  exact hm (measurableSet_singleton true)

/-- The halting set `{ (H, coins) | HaltsOn d H coins x offset0 }` is measurable. -/
theorem measurableSet_haltsOn (d : Desc) (x : List ℕ) (offset0 : ℕ) :
    MeasurableSet { p : Oracle × CoinTape | HaltsOn d p.1 p.2 x offset0 } := by
  have heq : { p : Oracle × CoinTape | HaltsOn d p.1 p.2 x offset0 } =
      ⋃ n : ℕ, { p : Oracle × CoinTape |
        (stepN d p.1 p.2 x offset0 n).cfg.tapes.state = none } := by
    ext p
    simp [haltsOn_iff_exists]
  rw [heq]
  exact MeasurableSet.iUnion (fun n => measurableSet_stepN_state_none d x offset0 n)

/-- Fiber `{ (H, coins) | InteractiveResult.ofExecState (runHalting ...) = r }` is measurable. -/
theorem measurableSet_runHalting_ofExecState_eq (d : Desc) (x : List ℕ) (offset0 : ℕ)
    (r : InteractiveResult) :
    MeasurableSet { p : Oracle × CoinTape |
      InteractiveResult.ofExecState (runHalting d p.1 p.2 x offset0) = r } := by
  classical
  let atStep (n : ℕ) : Set (Oracle × CoinTape) :=
    { p | (stepN d p.1 p.2 x offset0 n).cfg.tapes.state = none } ∩
      (⋂ k < n, { p | (stepN d p.1 p.2 x offset0 k).cfg.tapes.state ≠ none }) ∩
      { p | InteractiveResult.ofExecState (stepN d p.1 p.2 x offset0 n) = r }
  let nonHalt : Set (Oracle × CoinTape) :=
    if InteractiveResult.ofExecState (initExecState d x offset0) = r then
      ({ p : Oracle × CoinTape | HaltsOn d p.1 p.2 x offset0 })ᶜ
    else ∅
  have heq : { p : Oracle × CoinTape |
      InteractiveResult.ofExecState (runHalting d p.1 p.2 x offset0) = r } =
      (⋃ n : ℕ, atStep n) ∪ nonHalt := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
    by_cases hh : HaltsOn d p.1 p.2 x offset0
    · have hnon : p ∉ nonHalt := by
        dsimp only [nonHalt]
        split_ifs
        · simp [hh]
        · exact Set.notMem_empty p
      rw [runHalting_of_haltsOn hh]
      simp only [hnon, or_false]
      constructor
      · intro hr
        refine ⟨Nat.find hh, ?_⟩
        simp only [atStep, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        exact ⟨⟨Nat.find_spec hh, fun k hk => Nat.find_min hh hk⟩, hr⟩
      · rintro ⟨n, hnAt⟩
        simp only [atStep, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hnAt
        rcases hnAt with ⟨⟨hn, hlt⟩, hr⟩
        have hfind : Nat.find hh = n := le_antisymm (Nat.find_min' hh hn) (by
          by_contra hlt'
          exact hlt (Nat.find hh) (Nat.lt_of_not_ge hlt') (Nat.find_spec hh))
        rwa [hfind]
    · rw [runHalting_of_not_haltsOn hh]
      have hnoAt : ∀ n, p ∉ atStep n := by
        intro n hnAt
        simp only [atStep, Set.mem_inter_iff, Set.mem_ofPred_eq] at hnAt
        exact hh ⟨n, hnAt.1.1⟩
      simp only [hnoAt, exists_false, false_or]
      dsimp only [nonHalt]
      split_ifs with heq0
      · simp [hh, heq0]
      · simp [heq0]
  rw [heq]
  refine MeasurableSet.union (MeasurableSet.iUnion fun n => ?_) ?_
  · refine MeasurableSet.inter (MeasurableSet.inter (measurableSet_stepN_state_none d x offset0 n)
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        (measurableSet_stepN_state_none d x offset0 k).compl))
      (measurableSet_stepN_ofExecState_eq d x offset0 n r)
  · dsimp only [nonHalt]
    split_ifs
    · exact (measurableSet_haltsOn d x offset0).compl
    · exact MeasurableSet.empty

/-- Fiber `{ (H, coins) | interactiveRunRev d H coins len revHist = r }` is measurable. -/
theorem measurableSet_interactiveRunRev_eq (d : Desc) (len : ℕ+) (revHist : List (List Bool))
    (r : InteractiveResult) :
    MeasurableSet { p : Oracle × CoinTape | interactiveRunRev d p.1 p.2 len revHist = r } := by
  induction revHist generalizing r with
  | nil =>
    exact measurableSet_runHalting_ofExecState_eq d (encodeGenInput len [] []) 0 r
  | cons x rest ih =>
    have heq : { p : Oracle × CoinTape | interactiveRunRev d p.1 p.2 len (x :: rest) = r } =
        ⋃ prev : InteractiveResult,
          { p : Oracle × CoinTape | interactiveRunRev d p.1 p.2 len rest = prev } ∩
          { p : Oracle × CoinTape |
            InteractiveResult.ofExecState (runHalting d p.1 p.2
              (encodeGenInput len (x :: rest).reverse prev.nextState) prev.nextOffset) = r } := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hp
        refine ⟨interactiveRunRev d p.1 p.2 len rest, rfl, ?_⟩
        exact hp
      · rintro ⟨prev, hprev, hp⟩
        change InteractiveResult.ofExecState (runHalting d p.1 p.2
          (encodeGenInput len (x :: rest).reverse (interactiveRunRev d p.1 p.2 len rest).nextState)
          (interactiveRunRev d p.1 p.2 len rest).nextOffset) = r
        rw [hprev]
        exact hp
    rw [heq]
    refine MeasurableSet.iUnion fun prev => ?_
    exact (ih prev).inter (measurableSet_runHalting_ofExecState_eq d _ _ r)

/-- Fiber `{ (H, coins) | interactiveOutput d H coins len hist = w }` is measurable. -/
theorem measurableSet_interactiveOutput_eq (d : Desc) (len : ℕ+) (hist : List (List Bool))
    (w : List Bool) :
    MeasurableSet { p : Oracle × CoinTape | interactiveOutput d p.1 p.2 len hist = w } := by
  have heq : { p : Oracle × CoinTape | interactiveOutput d p.1 p.2 len hist = w } =
      ⋃ r : InteractiveResult,
        if r.output = w then
          { p : Oracle × CoinTape | interactiveRunRev d p.1 p.2 len hist.reverse = r }
        else ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, interactiveOutput_eq]
    constructor
    · intro hp
      exact ⟨interactiveRunRev d p.1 p.2 len hist.reverse, by simp [hp]⟩
    · rintro ⟨r, hr⟩
      split_ifs at hr with hrout
      · rw [Set.mem_ofPred_eq] at hr
        rw [hr, hrout]
      · exact absurd hr (Set.notMem_empty p)
  rw [heq]
  refine MeasurableSet.iUnion fun r => ?_
  split_ifs
  · exact measurableSet_interactiveRunRev_eq d len hist.reverse r
  · exact MeasurableSet.empty

/-- Joint measurability of `interactiveOutput` along any measurable triple `(hFun, cFun, histFun)`
into `Oracle`, `CoinTape`, and `List (List Bool)` (the latter with fiberwise measurability). -/
theorem measurableSet_interactiveOutput_comp_eq {α : Type*} [MeasurableSpace α]
    (d : Desc) (len : ℕ+) (hFun : α → Oracle) (cFun : α → CoinTape)
    (histFun : α → List (List Bool))
    (hh : Measurable hFun) (hc : Measurable cFun)
    (hhist : ∀ hist : List (List Bool), MeasurableSet { a : α | histFun a = hist })
    (w : List Bool) :
    MeasurableSet { a : α | interactiveOutput d (hFun a) (cFun a) len (histFun a) = w } := by
  have heq : { a : α | interactiveOutput d (hFun a) (cFun a) len (histFun a) = w } =
      ⋃ hist : List (List Bool),
        { a : α | histFun a = hist } ∩
        ((fun a => (hFun a, cFun a)) ⁻¹'
          { p : Oracle × CoinTape | interactiveOutput d p.1 p.2 len hist = w }) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro ha
      exact ⟨histFun a, rfl, ha⟩
    · rintro ⟨hist, hha, ha⟩
      simpa only [hha] using ha
  rw [heq]
  refine MeasurableSet.iUnion fun hist => (hhist hist).inter ?_
  exact (measurableSet_interactiveOutput_eq d len hist w).preimage (hh.prodMk hc)

/-- Joint measurability of `mistakesLT` on any measurable space `α` whenever the history map,
target-membership diff predicate, and oracle/coin projections are measurable. -/
theorem measurable_mistakesLT_comp {α : Type*} [MeasurableSpace α]
    (d : Desc) (len : ℕ+) (hFun : α → Oracle) (cFun : α → CoinTape)
    (L : α → Set (List Bool)) (σ : α → ℕ+ → List Bool)
    (hh : Measurable hFun) (hc : Measurable cFun)
    (hhist : ∀ t : ℕ, ∀ hist : List (List Bool),
      MeasurableSet { a : α | history (σ a) t = hist })
    (hdiff : ∀ t : ℕ, ∀ w : List Bool,
      MeasurableSet { a : α | w ∈ L a \ revealedSet (σ a) t })
    (W : ℕ) :
    Measurable (fun a : α =>
      (mistakesLT (L a) (σ a) (fun t => interactiveOutput d (hFun a) (cFun a) len (history (σ a) t))
        W : ℝ)) := by
  classical
  simp_rw [mistakesLT_eq_sum]
  push_cast
  refine Finset.measurable_sum (Finset.range W) fun t _ => ?_
  let S : Set α :=
    { a : α | interactiveOutput d (hFun a) (cFun a) len (history (σ a) t) ∈
      L a \ revealedSet (σ a) t }
  have hS : MeasurableSet S := by
    have heq : S = ⋃ w : List Bool,
        { a : α | interactiveOutput d (hFun a) (cFun a) len (history (σ a) t) = w } ∩
        { a : α | w ∈ L a \ revealedSet (σ a) t } := by
      ext a
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro ha
        exact ⟨_, rfl, ha⟩
      · rintro ⟨w, hwa, haw⟩
        simpa only [hwa] using haw
    rw [heq]
    refine MeasurableSet.iUnion fun w => ?_
    exact (measurableSet_interactiveOutput_comp_eq d len hFun cFun (fun a => history (σ a) t)
      hh hc (hhist t) w).inter (hdiff t w)
  have hind : (fun a : α => (mistakeIndicator (L a) (σ a) t
      (interactiveOutput d (hFun a) (cFun a) len (history (σ a) t)) : ℝ)) =
      fun a => if a ∈ S then (0 : ℝ) else 1 := by
    ext a
    by_cases ha : a ∈ S
    · have ha' : interactiveOutput d (hFun a) (cFun a) len (history (σ a) t) ∈
          L a \ revealedSet (σ a) t := ha
      simp [ha, mistakeIndicator_of_mem ha']
    · have ha' : interactiveOutput d (hFun a) (cFun a) len (history (σ a) t) ∉
          L a \ revealedSet (σ a) t := ha
      simp [ha, mistakeIndicator_of_notMem ha']
  rw [hind]
  exact Measurable.ite hS measurable_const measurable_const

/-! ### Compiling `MultiTapePTM` into `Universal.Desc` (`prop:no-universal-exponent`) -/

/-- Lift `Option Bool` to `Option ℕ` via `Bool.toNat`. -/
@[expose] def optBoolToNat : Option Bool → Option ℕ := Option.map Bool.toNat

/-- `optBoolToNat` is injective. -/
theorem optBoolToNat_injective : Function.Injective optBoolToNat := by
  intro a b h
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · cases h
  · cases h
  · cases a <;> cases b <;> simp_all [optBoolToNat]

/-- Convert a local `Bool`-tape action on `Fin states` into a `MultiTapeTM.Universal.Act`. -/
@[expose] def actionToUnivAct {k states : ℕ} (a : Turing.Action k Bool (Fin states)) :
    Turing.MultiTapeTM.Universal.Act where
  inputTape := a.inputTape
  workTapes := List.ofFn fun i => ((a.workTapes i).1.map optBoolToNat, (a.workTapes i).2)
  output := a.output.map Bool.toNat
  state := a.state.map Fin.val

/-- Convert a `MultiTapeMachine.Action` on `Fin states` and `Fin ops` into a
`Turing.MultiTapePTM.Universal.Act`. -/
@[expose] def ptmActionToUnivAct {k states ops : ℕ} :
    Turing.MultiTapeMachine.Action k Bool (Fin states) (Fin ops) →
      Turing.MultiTapePTM.Universal.Act
  | .step action sym mv =>
    .step (actionToUnivAct action) (List.ofFn fun op => (sym op).map Bool.toNat) (List.ofFn mv)
  | .query op next => .query op.val next.val

/-- Convert finite head/state symbols into a `Turing.MultiTapePTM.Universal.Key`. -/
@[expose] def ptmKeyToUnivKey {k states ops : ℕ} (q : Fin states) (inp : Option Bool)
    (work : Fin k → Option Bool) (answers : Fin ops → Option Bool) :
    Turing.MultiTapePTM.Universal.Key where
  state := q.val
  input := optBoolToNat inp
  work := List.ofFn fun i => optBoolToNat (work i)
  answers := List.ofFn fun op => optBoolToNat (answers op)

theorem ptmKeyToUnivKey_eq_iff {k states ops : ℕ}
    {q₁ q₂ : Fin states} {inp₁ inp₂ : Option Bool}
    {work₁ work₂ : Fin k → Option Bool} {ans₁ ans₂ : Fin ops → Option Bool} :
    ptmKeyToUnivKey q₁ inp₁ work₁ ans₁ = ptmKeyToUnivKey q₂ inp₂ work₂ ans₂ ↔
      q₁ = q₂ ∧ inp₁ = inp₂ ∧ work₁ = work₂ ∧ ans₁ = ans₂ := by
  constructor
  · intro h
    refine ⟨Fin.ext (congrArg (fun x => x.state) h),
      optBoolToNat_injective (congrArg (fun x => x.input) h), ?_, ?_⟩
    · funext i
      apply optBoolToNat_injective
      have hw := congrArg (fun x => x.work[i.val]?) h
      simpa [ptmKeyToUnivKey, List.getElem?_ofFn, i.isLt] using hw
    · funext op
      apply optBoolToNat_injective
      have ha := congrArg (fun x => x.answers[op.val]?) h
      simpa [ptmKeyToUnivKey, List.getElem?_ofFn, op.isLt] using ha
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Relabel the finite control type of a `MultiTapePTM` to `Fin (Fintype.card Control)`. -/
@[expose] noncomputable def reindexFinPTM {k : ℕ} {Control Operation : Type} [Fintype Control]
    (machine : MultiTapePTM k Bool Control Operation) :
    MultiTapePTM k Bool (Fin (Fintype.card Control)) Operation :=
  let e := Fintype.equivFin Control
  { initial := e machine.initial
    tr := fun q inp work ans coin =>
      (machine.tr (e.symm q) inp work ans coin).mapState e }

/-- Reindexing finite control preserves `ComputesTidily`. -/
theorem computesTidily_reindexFinPTM {k : ℕ} {Control Operation : Type}
    [Fintype Control] [DecidableEq Operation]
    (machine : MultiTapePTM k Bool Control Operation)
    {x : List Bool} {time : ℕ}
    {prog : ProbOracleComp (fun _ : Operation × List Bool => List Bool) (List Bool)}
    (h : machine.ComputesTidily x time prog) :
    (reindexFinPTM machine).ComputesTidily x time prog := by
  intro out₀ OracleState oracle s cfg htapes hbuf
  let e := Fintype.equivFin Control
  let cfg₀ : MultiTapeMachine.Config k Bool Control Operation x :=
    { tapes := wordsCfg x (some machine.initial) (fun _ => []) out₀
      channels := cfg.channels }
  have hcfg : cfg = MultiTapeMachine.Config.mapState e cfg₀ := by
    refine MultiTapeMachine.Config.ext ?_ rfl
    rw [htapes]
    simp [MultiTapeMachine.Config.mapState, Cfg.mapState, wordsCfg, reindexFinPTM, e, cfg₀]
  have hmap : (reindexFinPTM machine).runOracleConfigFrom time
        (MultiTapeMachine.Config.mapState e cfg₀) =
      MultiTapeMachine.Config.mapState e <$> machine.runOracleConfigFrom time cfg₀ := by
    apply MultiTapeMachine.runConfigFrom_mapState
      (Choose := ReaderT Bool Id)
      (spec := probOracleSpec (fun _ : Operation × List Bool => List Bool))
      machine (reindexFinPTM machine)
      (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
      (fun g choices => by simp only [Functor.map_map]; rfl)
      (fun op word => ProbOracleComp.query (op, word)) e
      (fun q inp work ans => by
        funext coin
        change (machine.tr (e.symm (e q)) inp work ans coin).mapState e =
          MultiTapeMachine.Action.mapState e (machine.tr q inp work ans coin)
        rw [Equiv.symm_apply_apply])
      time cfg₀
  obtain ⟨hlaw, hclean⟩ := h out₀ OracleState oracle s cfg₀ rfl hbuf
  dsimp only
  rw [hcfg, hmap, ProbOracleComp.runWith_map]
  constructor
  · have hcomp :
        PMF.map (fun (final : MultiTapeMachine.Config k Bool (Fin (Fintype.card Control))
            Operation x × OracleState) => (final.1.tapes, final.2))
          (PMF.map (Prod.map (MultiTapeMachine.Config.mapState e) id)
            (ProbOracleComp.runWith oracle (machine.runOracleConfigFrom time cfg₀) s)) =
        PMF.map (fun (tapes, s') => (tapes.mapState (Option.map e), s'))
          (PMF.map (fun (final, s') => (final.tapes, s'))
            (ProbOracleComp.runWith oracle (machine.runOracleConfigFrom time cfg₀) s)) := by
      simp only [PMF.map_comp, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
        MultiTapeMachine.Config.mapState]
    rw [hcomp, hlaw, PMF.map_comp]
    congr 1
  · intro final hfinal op
    obtain ⟨⟨final₀, s'⟩, hfinal₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hfinal
    exact hclean (final₀, s') hfinal₀ op

/-- All optional Booleans in canonical list order. -/
@[expose] def allOptBools : List (Option Bool) := [none, some false, some true]

/-- Computable finite list of all `Fin m → Option Bool` tuples. -/
@[expose] def allOptBoolVecs : (m : ℕ) → List (Fin m → Option Bool)
  | 0 => [Fin.elim0]
  | m + 1 => allOptBools.flatMap fun a => (allOptBoolVecs m).map (Fin.cons a)

theorem mem_allOptBoolVecs {m : ℕ} (f : Fin m → Option Bool) : f ∈ allOptBoolVecs m := by
  induction m with
  | zero => simp [allOptBoolVecs, Subsingleton.elim f Fin.elim0]
  | succ m ih =>
    simp only [allOptBoolVecs, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, ?_, Fin.tail f, ih _, Fin.cons_self_tail f⟩
    cases h0 : f 0 with
    | none => simp [allOptBools]
    | some b => cases b <;> simp [allOptBools]

/-- Computable transition table for `descOfMachine`. -/
@[expose] def descOfMachineTable {k states ops : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin ops)) :
    List (Turing.MultiTapePTM.Universal.Key × Branches) :=
  (List.finRange states).flatMap fun q =>
    allOptBools.flatMap fun inp =>
      (allOptBoolVecs k).flatMap fun work =>
        (allOptBoolVecs ops).map fun ans =>
          (ptmKeyToUnivKey q inp work ans,
            { falseBranch := ptmActionToUnivAct (machine.tr q inp work ans false)
              trueBranch := ptmActionToUnivAct (machine.tr q inp work ans true) })

/-- Compile any `MultiTapePTM k Bool (Fin states) (Fin ops)` into a finite `Universal.Desc`. -/
@[reducible, expose] def descOfMachine {k states ops : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin ops)) : Desc where
  tapes := k
  states := states
  operations := ops
  q₀ := machine.initial.val
  table := descOfMachineTable machine

/-- Lift a `MultiTapeMachine.Config` from `Bool`/`Fin states` to `ℕ`/`Option (Fin states)`. -/
@[expose] def simCfg {k states ops : ℕ} {x : List Bool}
    (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x) :
    MultiTapeMachine.Config k ℕ (Option (Fin states)) (Fin ops) (x.map Bool.toNat) where
  tapes :=
    { state := cfg.tapes.state.map some
      inputPos := cfg.tapes.inputPos.cast (congrArg (· + 2) (List.length_map Bool.toNat).symm)
      workTapes := fun i n => optBoolToNat (cfg.tapes.workTapes i n)
      workTapePos := cfg.tapes.workTapePos
      output := cfg.tapes.output.map Bool.toNat }
  channels op :=
    { queryBuffer := (cfg.channels op).queryBuffer.map Bool.toNat
      answer := (cfg.channels op).answer.map Bool.toNat
      answerPos := (cfg.channels op).answerPos }

@[simp]
theorem simCfg_inputSymbol {k states ops : ℕ} {x : List Bool}
    (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x) :
    (simCfg cfg).tapes.inputSymbol = optBoolToNat cfg.tapes.inputSymbol := by
  by_cases h0 : cfg.tapes.inputPos = 0
  · simp [Cfg.inputSymbol, simCfg, optBoolToNat, h0]
  · have h0' : cfg.tapes.inputPos.cast
        (congrArg (· + 2) (List.length_map Bool.toNat).symm) ≠ 0 := by
      intro h
      exact h0 (Fin.ext (by simpa using congrArg Fin.val h))
    by_cases h1 : cfg.tapes.inputPos.val = x.length + 1
    · simp [Cfg.inputSymbol, simCfg, optBoolToNat, h0, h0', h1]
    · simp [Cfg.inputSymbol, simCfg, optBoolToNat, h0, h0', h1]

@[simp]
theorem simCfg_workTapeSymbols {k states ops : ℕ} {x : List Bool}
    (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x) :
    (simCfg cfg).tapes.workTapeSymbols = fun i => optBoolToNat (cfg.tapes.workTapeSymbols i) :=
  rfl

@[simp]
theorem simCfg_answerSymbols {k states ops : ℕ} {x : List Bool}
    (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x) :
    (simCfg cfg).answerSymbols = fun op => optBoolToNat (cfg.answerSymbols op) := by
  funext op
  by_cases hpos : 0 ≤ (cfg.channels op).answerPos <;>
    simp [MultiTapeMachine.Config.answerSymbols, MultiTapeMachine.Channel.answerSymbol,
      simCfg, hpos, optBoolToNat]

@[simp]
theorem simCfg_state {k states ops : ℕ} {x : List Bool}
    (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x) :
    (simCfg cfg).tapes.state = cfg.tapes.state.map some :=
  rfl

@[simp]
theorem simCfg_output {k states ops : ℕ} {x : List Bool}
    (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x) :
    (simCfg cfg).tapes.output = cfg.tapes.output.map Bool.toNat :=
  rfl

@[simp]
theorem simCfg_queryBuffer {k states ops : ℕ} {x : List Bool}
    (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x) (op : Fin ops) :
    ((simCfg cfg).channels op).queryBuffer = (cfg.channels op).queryBuffer.map Bool.toNat :=
  rfl

theorem simCfg_initialConfig {k states ops : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin ops)) (x : List Bool) :
    (descOfMachine machine).toMachine.initialConfig (x.map Bool.toNat) =
      simCfg (machine.initialConfig x) := by
  refine MultiTapeMachine.Config.ext ?_ ?_
  · refine Cfg.ext ?_ ?_ ?_ rfl rfl
    · simp [MultiTapeMachine.initialConfig, Desc.toMachine, descOfMachine, simCfg]
    · exact Fin.ext (by simp [MultiTapeMachine.initialConfig, simCfg])
    · funext i n
      simp [MultiTapeMachine.initialConfig, simCfg, optBoolToNat]
  · funext op
    simp [MultiTapeMachine.initialConfig, simCfg]

theorem simCfg_step {k states ops : ℕ} {x : List Bool}
    (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x)
    (a : Turing.Action k Bool (Fin states)) (sym : Fin ops → Option Bool)
    (mv : Fin ops → SignType) :
    (simCfg cfg).step
      { inputTape := a.inputTape
        workTapes := fun i => ((a.workTapes i).1.map optBoolToNat, (a.workTapes i).2)
        output := optBoolToNat a.output
        state := a.state.map some }
      (fun op => optBoolToNat (sym op)) mv =
      simCfg (cfg.step a sym mv) := by
  refine MultiTapeMachine.Config.ext ?_ ?_
  · refine Cfg.ext rfl ?_ ?_ rfl ?_
    · refine Fin.ext ?_
      simp only [MultiTapeMachine.Config.step, Turing.Action.apply, simCfg, moveInputPos,
        Fin.val_cast, List.length_map]
      by_cases hp : ((cfg.tapes.inputPos.val : ℤ) + a.inputTape).toNat < x.length + 2 <;> simp [hp]
    · funext i j
      simp only [MultiTapeMachine.Config.step, Turing.Action.apply, simCfg]
      cases hwi : (a.workTapes i).1 with
      | none => rfl
      | some s =>
        by_cases hj : j = cfg.tapes.workTapePos i <;> simp [hj, optBoolToNat]
    · simp only [MultiTapeMachine.Config.step, Turing.Action.apply, simCfg]
      cases a.output <;> simp [optBoolToNat]
  · funext op
    simp only [MultiTapeMachine.Config.step, simCfg]
    cases sym op <;> simp [optBoolToNat]

theorem simCfg_receive {k states ops : ℕ} {x : List Bool}
    (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x)
    (ch : Fin ops) (next : Fin states) (ans : List Bool) :
    (simCfg cfg).receive ch (some next) (ans.map Bool.toNat) =
      simCfg (cfg.receive ch next ans) := by
  refine MultiTapeMachine.Config.ext ?_ ?_
  · exact Cfg.ext rfl rfl rfl rfl rfl
  · funext op
    by_cases hop : op = ch <;> simp [MultiTapeMachine.Config.receive, simCfg, hop]

/-- `descOfMachine`'s transition table agrees identically with `machine.tr` on `simCfg`. -/
theorem descOfMachine_tr_some {k states ops : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin ops))
    (q : Fin states) (inp : Option Bool) (work : Fin k → Option Bool)
    (ans : Fin ops → Option Bool) (bit : Bool) :
    (descOfMachine machine).toMachine.tr (some q) (optBoolToNat inp)
        (fun i => optBoolToNat (work i)) (fun op => optBoolToNat (ans op)) bit =
      match machine.tr q inp work ans bit with
      | .step a sym mv =>
        .step
          { inputTape := a.inputTape
            workTapes := fun i => ((a.workTapes i).1.map optBoolToNat, (a.workTapes i).2)
            output := optBoolToNat a.output
            state := a.state.map some }
          (fun op => optBoolToNat (sym op)) mv
      | .query ch next => .query ch (some next) := by
  rw [Desc.toMachine_tr]
  unfold Desc.action
  dsimp only [descOfMachine]
  have hkeyEq : key q.val (optBoolToNat inp) (fun i => optBoolToNat (work i))
      (fun op => optBoolToNat (ans op)) = ptmKeyToUnivKey q inp work ans := rfl
  rw [hkeyEq]
  have hmem : (ptmKeyToUnivKey q inp work ans,
      { falseBranch := ptmActionToUnivAct (machine.tr q inp work ans false)
        trueBranch := ptmActionToUnivAct (machine.tr q inp work ans true) }) ∈
      descOfMachineTable machine := by
    unfold descOfMachineTable
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange]
    refine ⟨q, trivial, inp, ?_, work, mem_allOptBoolVecs work, ans, mem_allOptBoolVecs ans, rfl⟩
    cases inp with
    | none => simp [allOptBools]
    | some b => cases b <;> simp [allOptBools]
  cases hfind : (descOfMachineTable machine).find?
      (fun e => decide (e.1 = ptmKeyToUnivKey q inp work ans)) with
  | none =>
    have hf := List.find?_eq_none.mp hfind _ hmem
    simp at hf
  | some entry =>
    have hs := List.find?_some hfind
    have hm := List.mem_of_find?_eq_some hfind
    unfold descOfMachineTable at hm
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange] at hm
    rcases hm with ⟨q', _, inp', _, work', _, ans', _, rfl⟩
    simp only [decide_eq_true_eq] at hs
    rcases ptmKeyToUnivKey_eq_iff.mp hs with ⟨hq', hinp', hwork', hans'⟩
    subst q'; subst inp'; subst work'; subst ans'
    dsimp only
    have hbr : ({ falseBranch := ptmActionToUnivAct (machine.tr q inp work ans false)
                  trueBranch := ptmActionToUnivAct (machine.tr q inp work ans true) } :
        Branches).get bit = ptmActionToUnivAct (machine.tr q inp work ans bit) := by
      cases bit <;> rfl
    rw [hbr]
    cases machine.tr q inp work ans bit with
    | step a sym mv =>
      simp only [ptmActionToUnivAct, Act.toAction_step]
      congr 1
      · simp only [localAction, actionToUnivAct, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          Fin.isLt, ↓reduceDIte, Option.getD_some]
        cases hst : a.state with
        | none => rfl
        | some s =>
          simp [Option.map_some, nextControl_some_of_lt _ _ s.isLt]
          rfl
      · funext op
        simp [List.getD_eq_getElem?_getD, op.isLt, optBoolToNat]
      · funext op
        simp [List.getD_eq_getElem?_getD, op.isLt]
    | query ch next =>
      simp only [ptmActionToUnivAct, Act.toAction_query_of_lt _ _ _ _ _ ch.isLt next.isLt]

/-- Word-level `Bool` oracle semantics matching `stepOne` on `decodeOracleQuery?`. -/
@[expose] def taggedBoolOracle (H : Oracle) (w : List Bool) : List Bool :=
  match decodeOracleQueryBits? w with
  | some oq => List.ofFn (H oq)
  | none => []

theorem taggedBoolOracle_of_some (H : Oracle) {w : List Bool} {oq : OracleQuery}
    (h : decodeOracleQueryBits? w = some oq) :
    taggedBoolOracle H w = List.ofFn (H oq) := by
  simp [taggedBoolOracle, h]

theorem taggedBoolOracle_of_none (H : Oracle) {w : List Bool}
    (h : decodeOracleQueryBits? w = none) :
    taggedBoolOracle H w = [] := by
  simp [taggedBoolOracle, h]

@[simp]
theorem taggedBoolOracle_encodeOracleQueryBits (H : Oracle) (oq : OracleQuery) :
    taggedBoolOracle H (encodeOracleQueryBits oq) = List.ofFn (H oq) := by
  simp [taggedBoolOracle]

@[simp]
theorem decodeOracleQuery?_map_toNat (w : List Bool) :
    decodeOracleQuery? (w.map Bool.toNat) = decodeOracleQueryBits? w := by
  rw [decodeOracleQuery?_eq]
  have hmap : (w.map Bool.toNat).map (· != 0) = w := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id w]
    refine List.map_congr_left fun b _ => by cases b <;> rfl
  rw [hmap]

/-- Deterministic replay of a `MultiTapePTM` against `taggedBoolOracle H` and saved coins `cs`. -/
@[expose] def replayWithOracle {k states ops : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin ops)) (H : Oracle)
    {x : List Bool} : List Bool →
    MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x →
    MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x
  | [], cfg => cfg
  | bit :: cs, cfg =>
    match cfg.tapes.state with
    | none => replayWithOracle machine H cs cfg
    | some q =>
      match machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | .step a sym mv => replayWithOracle machine H cs (cfg.step a sym mv)
      | .query ch next =>
        replayWithOracle machine H cs
          (cfg.receive ch next (taggedBoolOracle H (cfg.channels ch).queryBuffer))

@[simp]
theorem replayWithOracle_nil {k states ops : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin ops)) (H : Oracle)
    {x : List Bool} (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x) :
    replayWithOracle machine H [] cfg = cfg :=
  rfl

@[simp]
theorem replayWithOracle_cons_none {k states ops : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin ops)) (H : Oracle)
    {x : List Bool} (bit : Bool) (cs : List Bool)
    (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x)
    (hnone : cfg.tapes.state = none) :
    replayWithOracle machine H (bit :: cs) cfg = replayWithOracle machine H cs cfg := by
  simp [replayWithOracle, hnone]

theorem replayWithOracle_cons_step {k states ops : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin ops)) (H : Oracle)
    {x : List Bool} (bit : Bool) (cs : List Bool)
    (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x)
    {q : Fin states} (hq : cfg.tapes.state = some q)
    {a : Turing.Action k Bool (Fin states)} {sym : Fin ops → Option Bool}
    {mv : Fin ops → SignType}
    (htr : machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit =
      .step a sym mv) :
    replayWithOracle machine H (bit :: cs) cfg =
      replayWithOracle machine H cs (cfg.step a sym mv) := by
  simp [replayWithOracle, hq, htr]

theorem replayWithOracle_cons_query {k states ops : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin ops)) (H : Oracle)
    {x : List Bool} (bit : Bool) (cs : List Bool)
    (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x)
    {q : Fin states} (hq : cfg.tapes.state = some q)
    {ch : Fin ops} {next : Fin states}
    (htr : machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit =
      .query ch next) :
    replayWithOracle machine H (bit :: cs) cfg =
      replayWithOracle machine H cs
        (cfg.receive ch next (taggedBoolOracle H (cfg.channels ch).queryBuffer)) := by
  simp [replayWithOracle, hq, htr]

/-- Iterating `stepOne` on `descOfMachine machine` simulates `replayWithOracle`. -/
theorem stepOne_iterate_descOfMachine {k states ops : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin ops)) (H : Oracle)
    (coins : CoinTape) {x : List Bool} (n offset0 : ℕ)
    (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x)
    (qs : List OracleQuery) (rq : ℕ) :
    ((stepOne (descOfMachine machine) H coins)^[n]
        (ExecState.mk (d := descOfMachine machine) (x := x.map Bool.toNat)
          (simCfg cfg) offset0 qs rq)).cfg =
      simCfg (replayWithOracle machine H (List.ofFn fun i : Fin n => coins (offset0 + i.val))
        cfg) := by
  induction n generalizing offset0 cfg qs rq with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, List.ofFn_succ]
    have htail : (List.ofFn fun i : Fin n => coins (offset0 + i.succ.val)) =
        List.ofFn (fun i : Fin n => coins (offset0 + 1 + i.val)) := by
      congr 1
      funext i
      exact congrArg coins (by simp [Fin.val_succ]; omega)
    rw [htail]
    let st : ExecState (descOfMachine machine) (x.map Bool.toNat) :=
      ExecState.mk (d := descOfMachine machine) (x := x.map Bool.toNat)
        (simCfg cfg) offset0 qs rq
    cases hq : cfg.tapes.state with
    | none =>
      have hstNone : st.cfg.tapes.state = none := by
        simp [st, simCfg, hq]
      change ((stepOne (descOfMachine machine) H coins)^[n]
        (stepOne (descOfMachine machine) H coins st)).cfg = _
      rw [stepOne_of_halted hstNone]
      have hsub := stepOne_iterate_descOfMachine_none_aux machine H coins n offset0 cfg qs rq hq
      simpa [st, replayWithOracle, hq] using hsub
    | some q =>
      have hstSome : st.cfg.tapes.state = some (some q) := by
        simp [st, simCfg, hq]
      have htrEq := descOfMachine_tr_some machine q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols (coins offset0)
      have htrSim : (descOfMachine machine).toMachine.tr (some q)
          (simCfg cfg).tapes.inputSymbol (simCfg cfg).tapes.workTapeSymbols
          (simCfg cfg).answerSymbols (coins offset0) =
          match machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
              cfg.answerSymbols (coins offset0) with
          | .step a sym mv =>
            .step
              { inputTape := a.inputTape
                workTapes := fun i => ((a.workTapes i).1.map optBoolToNat, (a.workTapes i).2)
                output := optBoolToNat a.output
                state := a.state.map some }
              (fun op => optBoolToNat (sym op)) mv
          | .query ch next => .query ch (some next) := by
        simpa [simCfg_inputSymbol, simCfg_workTapeSymbols, simCfg_answerSymbols] using htrEq
      cases htr : machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols (coins offset0) with
      | step a sym mv =>
        rw [htr] at htrSim
        change ((stepOne (descOfMachine machine) H coins)^[n]
          (stepOne (descOfMachine machine) H coins st)).cfg = _
        rw [stepOne_some_step (descOfMachine machine) H coins st hstSome htrSim]
        simp only [st, Fin.val_zero, add_zero]
        rw [simCfg_step]
        simpa [replayWithOracle, hq, htr] using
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
            (stepOne (descOfMachine machine) H coins st)).cfg = _
          rw [stepOne_some_query_some (descOfMachine machine) H coins st hstSome htrSim hdec']
          have hrep : encodeOracleReply (H oq) =
              (taggedBoolOracle H (cfg.channels ch).queryBuffer).map Bool.toNat := by
            rw [encodeOracleReply_eq, taggedBoolOracle_of_some H hdec]
          simp only [st, Fin.val_zero, add_zero]
          rw [hrep, simCfg_receive]
          simpa [replayWithOracle, hq, htr] using
            ih (offset0 + 1)
              (cfg.receive ch next (taggedBoolOracle H (cfg.channels ch).queryBuffer))
              (qs ++ [oq]) (rq + 1)
        | none =>
          have hdec' : decodeOracleQuery? (st.cfg.channels ch).queryBuffer = none := by
            change decodeOracleQuery? ((simCfg cfg).channels ch).queryBuffer = none
            rw [hbuf, decodeOracleQuery?_map_toNat, hdec]
          change ((stepOne (descOfMachine machine) H coins)^[n]
            (stepOne (descOfMachine machine) H coins st)).cfg = _
          rw [stepOne_some_query_none (descOfMachine machine) H coins st hstSome htrSim hdec']
          have hrep : ([] : List ℕ) =
              (taggedBoolOracle H (cfg.channels ch).queryBuffer).map Bool.toNat := by
            simp [taggedBoolOracle, hdec]
          simp only [st, Fin.val_zero, add_zero]
          rw [hrep, simCfg_receive]
          simpa [replayWithOracle, hq, htr] using
            ih (offset0 + 1)
              (cfg.receive ch next (taggedBoolOracle H (cfg.channels ch).queryBuffer))
              qs (rq + 1)
where
  stepOne_iterate_descOfMachine_none_aux {k states ops : ℕ}
      (machine : MultiTapePTM k Bool (Fin states) (Fin ops)) (H : Oracle)
      (coins : CoinTape) {x : List Bool} (n offset0 : ℕ)
      (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x)
      (qs : List OracleQuery) (rq : ℕ) (hq : cfg.tapes.state = none) :
      ((stepOne (descOfMachine machine) H coins)^[n]
          (ExecState.mk (d := descOfMachine machine) (x := x.map Bool.toNat)
            (simCfg cfg) offset0 qs rq)).cfg =
        simCfg (replayWithOracle machine H
          (List.ofFn fun i : Fin n => coins (offset0 + 1 + i.val)) cfg) := by
    have hnone1 : (ExecState.mk (d := descOfMachine machine) (x := x.map Bool.toNat)
        (simCfg cfg) offset0 qs rq).cfg.tapes.state = none := by
      simp [simCfg, hq]
    rw [stepOne_iterate_of_halted hnone1 n]
    clear hnone1
    suffices hrep : ∀ cs : List Bool, replayWithOracle machine H cs cfg = cfg by
      rw [hrep]
    intro cs
    induction cs with
    | nil => rfl
    | cons _ _ ihcs => simp [replayWithOracle, hq, ihcs]

/-- Connecting `replayWithOracle` to `runConfigFromCoins` interpreted against `taggedBoolOracle`. -/
theorem run_interpret_runConfigFromCoins_tagged {k states ops : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin ops)) (H : Oracle)
    {x : List Bool} (cs : List Bool)
    (cfg : MultiTapeMachine.Config k Bool (Fin states) (Fin ops) x) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (fun (p : Fin ops × List Bool) (s : Unit) => PMF.pure (taggedBoolOracle H p.2, s)))
      (machine.runConfigFromCoins
        (fun op word => ProbOracleComp.query (spec := fun _ : Fin ops × List Bool => List Bool)
          (op, word))
        cs cfg)).run () =
      PMF.pure (replayWithOracle machine H cs cfg, ()) := by
  let oracle : Fin ops × List Bool → StateT Unit PMF (List Bool) :=
    fun p s => PMF.pure (taggedBoolOracle H p.2, s)
  induction cs generalizing cfg with
  | nil =>
    simp [MultiTapePTM.runConfigFromCoins_nil, replayWithOracle, OracleComp.interpret_pure,
      StateT.run_pure]
  | cons bit cs ih =>
    rw [MultiTapePTM.runConfigFromCoins_cons, OracleComp.interpret_bind, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind]
    have hstep : (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle)
        (machine.runConfigFrom (pure bit)
          (fun op word => ProbOracleComp.query (spec := fun _ : Fin ops × List Bool => List Bool)
            (op, word)) 1 cfg)).run () =
        PMF.pure (match cfg.tapes.state with
          | none => cfg
          | some q =>
            match machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
                cfg.answerSymbols bit with
            | .step a sym mv => cfg.step a sym mv
            | .query ch next =>
              cfg.receive ch next (taggedBoolOracle H (cfg.channels ch).queryBuffer), ()) := by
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
                fun answer => pure (cfg.receive ch next answer)) ()) = _
          simp [ProbOracleComp.runWith_query, oracle]
    rw [hstep, PMF.pure_bind]
    cases hs : cfg.tapes.state with
    | none =>
      simpa [replayWithOracle, hs] using ih cfg
    | some q =>
      dsimp only
      cases htr : machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step a sym mv =>
        simpa [replayWithOracle, hs, htr] using ih (cfg.step a sym mv)
      | query ch next =>
        simpa [replayWithOracle, hs, htr] using
          ih (cfg.receive ch next (taggedBoolOracle H (cfg.channels ch).queryBuffer))

/-- If `machine` computes a deterministic `WordOracleComp` program `prog` tidily in `time` steps
against `taggedBoolOracle H`, then `descOfMachine machine` halts within `time` steps on every
`CoinTape` and `offset0`, producing `prog`'s output on `tapes.output`. -/
theorem runHalting_descOfMachine_of_computesTidily {k states ops : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin ops)) (H : Oracle)
    (x : List Bool) (time : ℕ)
    (prog : ProbOracleComp (fun _ : Fin ops × List Bool => List Bool) (List Bool))
    (htidy : machine.ComputesTidily x time prog)
    {outWord : List Bool}
    (hprog : ProbOracleComp.runWith
      (fun (p : Fin ops × List Bool) (s : Unit) => PMF.pure (taggedBoolOracle H p.2, s)) prog () =
      PMF.pure (outWord, ()))
    (coins : CoinTape) (offset0 : ℕ) :
    HaltsOn (descOfMachine machine) H coins (x.map Bool.toNat) offset0 ∧
      ((runHalting (descOfMachine machine) H coins (x.map Bool.toNat)
        offset0).cfg.tapes.output.map (· != 0)) = outWord := by
  let oracle : Fin ops × List Bool → StateT Unit PMF (List Bool) :=
    fun p s => PMF.pure (taggedBoolOracle H p.2, s)
  let cs : List Bool := List.ofFn fun i : Fin time => coins (offset0 + i.val)
  have hcsLen : cs.length = time := List.length_ofFn
  have hmemUnif : cs ∈ (Cslib.BitString.uniformList time).support :=
    Cslib.BitString.mem_support_uniformList_iff.mpr hcsLen
  let oracleSum := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle
  have hcoin : ∀ s : Unit,
      (OracleComp.interpret oracleSum (ProbOracleComp.sample (ProbComp.uniform Bool))).run s =
        (Cslib.Probability.PMF.uniformOfFintype Bool).map (fun bit => (bit, s)) := fun s => by
    have h := MultiTapePTM.run_interpret_sample_uniform_bool oracle s
    rwa [ProbOracleComp.runWith_eq_run_interpret] at h
  have heqCoins := MultiTapePTM.run_interpret_runConfigFrom_eq_coins machine
    (ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word => ProbOracleComp.query (spec := fun _ : Fin ops × List Bool => List Bool)
      (op, word))
    oracleSum hcoin time (machine.initialConfig x) ()
  have hrunEq : ProbOracleComp.runWith oracle (machine.runOracleConfigFrom time
      (machine.initialConfig x)) () =
      (Cslib.BitString.uniformList time).bind
        (fun l => PMF.pure (replayWithOracle machine H l (machine.initialConfig x), ())) := by
    rw [ProbOracleComp.runWith_eq_run_interpret]
    change (OracleComp.interpret oracleSum
      (machine.runConfigFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op word => ProbOracleComp.query (spec := fun _ : Fin ops × List Bool => List Bool)
          (op, word))
        time (machine.initialConfig x))).run () = _
    rw [heqCoins]
    congr 1
    funext l
    exact run_interpret_runConfigFromCoins_tagged machine H l (machine.initialConfig x)
  let finalCfg := replayWithOracle machine H cs (machine.initialConfig x)
  have hmemRun : (finalCfg, ()) ∈
      (ProbOracleComp.runWith oracle (machine.runOracleConfigFrom time
        (machine.initialConfig x)) ()).support := by
    rw [hrunEq, PMF.mem_support_bind_iff]
    exact ⟨cs, hmemUnif, by simp [finalCfg]⟩
  have hmemSpec := (htidy []).mem_support oracle () (machine.initialConfig x)
    (Cfg.init_eq_wordsCfg machine.initial x) (fun _ => rfl) hmemRun
  rcases hmemSpec.1 with ⟨a, ha, hfinalTapes⟩
  rw [hprog, PMF.support_pure, Set.mem_singleton_iff] at ha
  have haEq : a = outWord := (Prod.mk.inj ha).1
  subst haEq
  have hstepCfg : (stepN (descOfMachine machine) H coins (x.map Bool.toNat) offset0 time).cfg =
      simCfg finalCfg := by
    rw [stepN_eq_iterate, initExecState_eq, simCfg_initialConfig]
    exact stepOne_iterate_descOfMachine machine H coins time offset0 (machine.initialConfig x)
      [] 0
  have hhaltState :
      (stepN (descOfMachine machine) H coins (x.map Bool.toNat) offset0 time).cfg.tapes.state =
        none := by
    rw [hstepCfg]
    simp [simCfg, hfinalTapes]
  refine ⟨⟨time, hhaltState⟩, ?_⟩
  rw [runHalting_eq_stepN_of_halted hhaltState, hstepCfg]
  have houtFinal : finalCfg.tapes.output = a := by
    rw [hfinalTapes]
    simp
  simp only [simCfg, houtFinal, List.map_map]
  conv_rhs => rw [← List.map_id a]
  exact List.map_congr_left fun b _ => by cases b <;> rfl

end Papers.arxiv_2608_05029
