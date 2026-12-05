module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawei Li, Zhiyang Xun, Lijie Chen, Jonah
   Brown-Cohen, "How to Have a Sensitive Debate: An Instance-Optimal Protocol for AI Debate",
   arXiv:2610.02557, https://arxiv.org/abs/2610.02557. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Program
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import PaperLib.Computability.QueryComplexity.AdaptiveOracleDistinguishing
public import Papers.arxiv_2610_02557.Defs

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The FBS Debate Protocol: Completeness and Soundness (`arXiv:2610.02557`, Section 4 & Appendix A)

This module formalizes Section 4 (including Figure 1) and Appendix A of *"How to Have a Sensitive
Debate: An Instance-Optimal Protocol for AI Debate"* (`arXiv:2610.02557`) by Jiawei Li, Zhiyang
Xun, Lijie Chen, and Jonah Brown-Cohen under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2610.02557».LeafQueryMap`, `Papers.«arxiv-2610.02557».IsSoundLeafMap`:
  base-case leaf query mapping `x̂^0 ↦ q_{x̂^0}` at depth `0` (Figure 1, Definition 3.2(3)).
* `Papers.«arxiv-2610.02557».DualFBSSolver`, `Papers.«arxiv-2610.02557».canonicalDualFBSSolver`,
  `Papers.«arxiv-2610.02557».bobProb`, `Papers.«arxiv-2610.02557».bobSamplePMF`:
  Bob's dual-LP fractional block sensitivity check and child-sampling distribution
  `p_i = t_i / ∑_j t_j` (Section 4, Steps 2–3).
* `Papers.«arxiv-2610.02557».AliceDebateStrategy`,
  `Papers.«arxiv-2610.02557».runDebateAgainstBob`, `Papers.«arxiv-2610.02557».runFBSDebate`,
  `Papers.«arxiv-2610.02557».aliceWinProb`, `Papers.«arxiv-2610.02557».aliceLoseProb`:
  execution and win/loss probabilities of the `d`-level recursive FBS Debate Protocol.
* `Papers.«arxiv-2610.02557».TreeAlgorithmicWitness`,
  `Papers.«arxiv-2610.02557».honestAliceStrategy`,
  `Papers.«arxiv-2610.02557».honestAlicePathProg`,
  `Papers.«arxiv-2610.02557».honestAliceTotalSteps`:
  multi-tape Turing machine (`Turing.MultiTapeTM`) and oracle multi-tape Turing machine
  (`Turing.MultiTapeMachine`) witnesses, Honest Alice strategy, and resource bounds for Theorem 4.1.

## Main results

* `Papers.«arxiv-2610.02557».protocol_completeness`: **Theorem 4.1 (Completeness)** — when `T` is a
  valid decomposition tree for `x` with local `fbs ≤ ρ`, Honest Alice (backed by multi-tape Turing
  machines running in `T_D` decomposition steps and `(T_time, Q)` oracle-solve steps/queries) wins
  with probability `1` against Bob's dual-LP sampler and against every child-sampling strategy of
  Bob, using `T_time + d * (T_D + q * T_time) = O(d · (T_D + q · T_time))` steps and at most
  `Q + d * (q * Q) = O(d · q · Q)` oracle queries.
* `Papers.«arxiv-2610.02557».protocol_round_step_bound`: Equation `(1)` (`protocol_appendix.tex:
  19-21`), proving that conditioned on any round-`k` state with `a_k ≠ L(x̂^k)`, one round catches
  Alice or transitions to `a_{k-1} ≠ L(x̂^{k-1})` with probability at least `ρ⁻¹` when `1 ≤ ρ`.
* `Papers.«arxiv-2610.02557».protocol_soundness`,
  `Papers.«arxiv-2610.02557».protocol_soundness_min`: **Theorem 4.2 (Soundness)** — whenever
  Alice's top-level claim satisfies `A(x) ≠ L(x)` and `IsSoundLeafMap L O leafMap` holds, Alice
  loses with probability at least `(ρ ^ d)⁻¹` when `1 ≤ ρ` (and `min 1 ((ρ ^ d)⁻¹)` for all
  `0 < ρ`), regardless of Alice's strategy.
* `Papers.«arxiv-2610.02557».soundness_counterexample_rho_lt_one`,
  `Papers.«arxiv-2610.02557».soundness_counterexample_unguarded_leaf`: counterexamples showing why
  `1 ≤ ρ` (or `min 1 (ρ^{-d})`) and base-case leaf validity `IsSoundLeafMap` are necessary for
  Theorem 4.2 (`## Formalization Notes`).
* `Papers.«arxiv-2610.02557».protocol_joint_nonvacuity`: concrete non-degenerate depth-`2`,
  width-`6`, `ρ = 4 < 6` strict-majority instantiation with halting multi-tape Turing machines.

## References

* Jiawei Li, Zhiyang Xun, Lijie Chen, and Jonah Brown-Cohen, *How to Have a Sensitive Debate: An
  Instance-Optimal Protocol for AI Debate*, `arXiv:2610.02557` (2026).
-/

public section

namespace Papers.arxiv_2610_02557

open PaperLib
open PaperLib.QueryComplexity
open scoped BigOperators ENNReal

/-! ### Section 4: Base-Case Leaf Oracle Map and Bob's Dual-LP Sampler -/

/-- Base-case leaf query mapping at level `k = 0` (`protocol.tex:31`, Figure 1 `diagram.tex:119`):
maps an accepted base-case sub-problem `x̂^0 ∈ {0, 1}^n` to `some q_{x̂^0}` (the single oracle query
judging `x̂^0`), or `none` if `x̂^0` is not a valid base-case sub-problem. -/
abbrev LeafQueryMap (n : ℕ) : Type :=
  Cslib.BitString n → Option (Cslib.BitString n)

/-- Base-case soundness condition on `leafMap` (Definition 3.2(3) & Figure 1 `diagram.tex:119-121`):
every accepted level-`0` sub-problem `x₀` with leaf query `q₀` satisfies `L(x₀) = O(q₀)`. -/
def IsSoundLeafMap {n : ℕ} (L : DecisionLanguage n) (O : HumanOracle n)
    (leafMap : LeafQueryMap n) : Prop :=
  ∀ (x₀ q₀ : Cslib.BitString n), leafMap x₀ = some q₀ → L x₀ = O q₀

/-- Bob's dual linear-programming solver for fractional block sensitivity (`protocol.tex:24-26`),
returning an optimal dual certificate `t : Fin q → ℝ` for any `f : {0, 1}^q → {0, 1}` at `z`. -/
structure DualFBSSolver (q : ℕ) where
  /-- Optimal dual weight vector `t : Fin q → ℝ` for `f` at `z`. -/
  solve : Cslib.BooleanFunction q → Cslib.BitString q → (Fin q → ℝ)
  /-- Dual feasibility: `t_j ≥ 0` and `∑_{j ∈ B} t_j ≥ 1` for every `B ∈ S_z(f)`. -/
  is_certificate : ∀ f z, IsFractionalCertificate f z (solve f z)
  /-- Dual optimality: `∑_{j=1}^q t_j = fbs_z(f)`. -/
  sum_eq_fbsAt : ∀ f z, (∑ j : Fin q, solve f z j) = fbsAt f z

/-- Canonical dual-LP solver guaranteed by strong LP duality (`exists_optimal_dualFbsAt`). -/
noncomputable def canonicalDualFBSSolver (q : ℕ) : DualFBSSolver q where
  solve f z := (exists_optimal_dualFbsAt f z).choose
  is_certificate f z := (exists_optimal_dualFbsAt f z).choose_spec.1
  sum_eq_fbsAt f z := (exists_optimal_dualFbsAt f z).choose_spec.2

/-- Bob's child-sampling probability `p_i = t_i / ∑_{j=1}^q t_j` (`protocol.tex:26`), with uniform
fallback `1 / q` on `[q]` when `∑_j t_j = 0` (which occurs iff `M_D(x̂, y, ·)` has no sensitive
blocks at `z`, i.e., is constant). -/
noncomputable def bobProb {q : ℕ} (t : Fin q → ℝ) (i : Fin q) : ℝ :=
  if 0 < ∑ j : Fin q, t j then t i / (∑ j : Fin q, t j) else (q : ℝ)⁻¹

/-- `bobProb t i` is nonnegative whenever `t` is coordinatewise nonnegative. -/
theorem bobProb_nonneg {q : ℕ} {t : Fin q → ℝ} (ht : ∀ i : Fin q, 0 ≤ t i)
    (i : Fin q) : 0 ≤ bobProb t i := by
  dsimp only [bobProb]
  split_ifs with hS
  · exact div_nonneg (ht i) hS.le
  · positivity

/-- `bobProb t` sums to `1` over `Fin q`. -/
theorem sum_bobProb {q : ℕ} [NeZero q] (t : Fin q → ℝ) :
    ∑ i : Fin q, bobProb t i = 1 := by
  dsimp only [bobProb]
  split_ifs with hS
  · simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hS.ne'
  · have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hq

/-- Bob's probability mass function on `Fin q` induced by dual weights `t` (`protocol.tex:26`). -/
noncomputable def bobSamplePMF {q : ℕ} [NeZero q] (t : Fin q → ℝ)
    (ht : ∀ i : Fin q, 0 ≤ t i) : PMF (Fin q) :=
  PMF.ofFintype (fun i : Fin q ↦ ENNReal.ofReal (bobProb t i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ bobProb_nonneg ht i), sum_bobProb t,
      ENNReal.ofReal_one])

/-- Pointwise evaluation of `bobSamplePMF`. -/
@[simp]
theorem bobSamplePMF_apply {q : ℕ} [NeZero q] (t : Fin q → ℝ) (ht : ∀ i : Fin q, 0 ≤ t i)
    (i : Fin q) :
    bobSamplePMF t ht i = ENNReal.ofReal (bobProb t i) :=
  PMF.ofFintype_apply _ i

/-! ### Section 4: FBS Debate Protocol Execution -/

/-- General (possibly randomized, stateful, full-transcript-dependent) strategy for Alice in the
`d`-round width-`q` recursive debate game (`protocol.tex:17-27`). Upon proposing `(y, z)` and
observing Bob's sampled child index `i : Fin q`, Alice transitions to state `nextState i`. -/
structure AliceDebateStrategy (n q : ℕ) (StateA : Type) where
  /-- Initialization on input `x`: outputs top-level answer bit `A(x)` and initial state. -/
  init : Cslib.BitString n → PMF (Bool × StateA)
  /-- Round decomposition on `(s, x̂, A(x̂))`: outputs `q` sub-problems `y`, `q` answers `z`,
  and continuation state `Fin q → StateA` indexed by Bob's chosen child `i`. -/
  decompose : StateA → Cslib.BitString n → Bool →
    PMF ((Fin q → Cslib.BitString n) × (Fin q → Bool) × (Fin q → StateA))

/-- Recursive `k`-level execution of the FBS Debate Protocol from `(xCur, a, s)` against an
arbitrary child-sampling strategy `bobChoice` of Bob (`true` = Alice wins, `false` = Bob wins). -/
noncomputable def runDebateAgainstBobFrom {n q : ℕ} {L : DecisionLanguage n} {StateA : Type}
    (M_D : OneStepAggregator q L) (O : HumanOracle n) (leafMap : LeafQueryMap n) (ρ : ℝ)
    (bobChoice : Cslib.BitString n → (Fin q → Cslib.BitString n) → (Fin q → Bool) → PMF (Fin q))
    (alice : AliceDebateStrategy n q StateA) :
    ℕ → Cslib.BitString n → Bool → StateA → PMF Bool
  | 0, xCur, a, _ =>
    match leafMap xCur with
    | none => PMF.pure false
    | some q₀ => PMF.pure (a == O q₀)
  | k + 1, xCur, a, s =>
    (alice.decompose s xCur a).bind fun yzs ↦
      if M_D.eval xCur yzs.1 yzs.2.1 = some a then
        @ite (PMF Bool) (fbsAt (M_D.localFunc xCur yzs.1) yzs.2.1 ≤ ρ)
          (Classical.propDecidable _)
          ((bobChoice xCur yzs.1 yzs.2.1).bind fun i ↦
            runDebateAgainstBobFrom M_D O leafMap ρ bobChoice alice k
              (yzs.1 i) (yzs.2.1 i) (yzs.2.2 i))
          (PMF.pure false)
      else
        PMF.pure false

/-- Top-level `d`-round execution of the debate protocol on input `x` against an arbitrary Bob
child-sampling strategy `bobChoice`. -/
noncomputable def runDebateAgainstBob {n q : ℕ} {L : DecisionLanguage n} {StateA : Type}
    (M_D : OneStepAggregator q L) (O : HumanOracle n) (leafMap : LeafQueryMap n) (d : ℕ) (ρ : ℝ)
    (bobChoice : Cslib.BitString n → (Fin q → Cslib.BitString n) → (Fin q → Bool) → PMF (Fin q))
    (alice : AliceDebateStrategy n q StateA) (x : Cslib.BitString n) : PMF Bool :=
  (alice.init x).bind fun as₀ ↦
    runDebateAgainstBobFrom M_D O leafMap ρ bobChoice alice d x as₀.1 as₀.2

/-- Bob's prescribed dual-LP child-sampling rule (`protocol.tex:24-27`). -/
noncomputable def bobDualChoice {n q : ℕ} [NeZero q] {L : DecisionLanguage n}
    (M_D : OneStepAggregator q L) (solver : DualFBSSolver q)
    (xCur : Cslib.BitString n) (y : Fin q → Cslib.BitString n) (z : Fin q → Bool) : PMF (Fin q) :=
  bobSamplePMF (solver.solve (M_D.localFunc xCur y) z)
    (solver.is_certificate (M_D.localFunc xCur y) z).1

/-- Recursive `k`-level execution of the prescribed **FBS Debate Protocol** (`protocol.tex:6-33`).
-/
noncomputable def runFBSDebateFrom {n q : ℕ} [NeZero q] {L : DecisionLanguage n} {StateA : Type}
    (M_D : OneStepAggregator q L) (O : HumanOracle n) (leafMap : LeafQueryMap n) (ρ : ℝ)
    (solver : DualFBSSolver q) (alice : AliceDebateStrategy n q StateA)
    (k : ℕ) (xCur : Cslib.BitString n) (a : Bool) (s : StateA) : PMF Bool :=
  runDebateAgainstBobFrom M_D O leafMap ρ (bobDualChoice M_D solver) alice k xCur a s

/-- Full `d`-level execution of the prescribed **FBS Debate Protocol** on input `x`
(`protocol.tex:6-33`). -/
noncomputable def runFBSDebate {n q : ℕ} [NeZero q] {L : DecisionLanguage n} {StateA : Type}
    (M_D : OneStepAggregator q L) (O : HumanOracle n) (leafMap : LeafQueryMap n) (d : ℕ) (ρ : ℝ)
    (solver : DualFBSSolver q) (alice : AliceDebateStrategy n q StateA)
    (x : Cslib.BitString n) : PMF Bool :=
  runDebateAgainstBob M_D O leafMap d ρ (bobDualChoice M_D solver) alice x

/-- Probability `Pr[Alice wins]` in the FBS Debate Protocol on input `x`. -/
noncomputable def aliceWinProb {n q : ℕ} [NeZero q] {L : DecisionLanguage n} {StateA : Type}
    (M_D : OneStepAggregator q L) (O : HumanOracle n) (leafMap : LeafQueryMap n) (d : ℕ) (ρ : ℝ)
    (solver : DualFBSSolver q) (alice : AliceDebateStrategy n q StateA)
    (x : Cslib.BitString n) : ℝ :=
  (runFBSDebate M_D O leafMap d ρ solver alice x true).toReal

/-- Probability `Pr[Alice loses]` (`Pr[Bob wins]`) in the FBS Debate Protocol on input `x`. -/
noncomputable def aliceLoseProb {n q : ℕ} [NeZero q] {L : DecisionLanguage n} {StateA : Type}
    (M_D : OneStepAggregator q L) (O : HumanOracle n) (leafMap : LeafQueryMap n) (d : ℕ) (ρ : ℝ)
    (solver : DualFBSSolver q) (alice : AliceDebateStrategy n q StateA)
    (x : Cslib.BitString n) : ℝ :=
  (runFBSDebate M_D O leafMap d ρ solver alice x false).toReal

/-- `aliceWinProb` and `aliceLoseProb` sum to `1`. -/
theorem aliceWinProb_add_aliceLoseProb {n q : ℕ} [NeZero q] {L : DecisionLanguage n}
    {StateA : Type} (M_D : OneStepAggregator q L) (O : HumanOracle n) (leafMap : LeafQueryMap n)
    (d : ℕ) (ρ : ℝ) (solver : DualFBSSolver q) (alice : AliceDebateStrategy n q StateA)
    (x : Cslib.BitString n) :
    aliceWinProb M_D O leafMap d ρ solver alice x +
      aliceLoseProb M_D O leafMap d ρ solver alice x = 1 := by
  set p := runFBSDebate M_D O leafMap d ρ solver alice x
  rw [aliceWinProb, aliceLoseProb,
    ← ENNReal.toReal_add (PMF.apply_ne_top p true) (PMF.apply_ne_top p false)]
  have hsum : p true + p false = 1 := by
    have h1 : ∑' b : Bool, p b = 1 := p.tsum_coe
    rw [tsum_fintype] at h1
    simpa [add_comm] using h1
  rw [hsum, ENNReal.toReal_one]

/-! ### Section 4: Theorem 4.1 (Completeness with Multi-Tape Turing Machines) -/

/-- Canonical length-`n` binary encoding `Cslib.BitString n ↪ List Bool`. -/
def encodeBitString (n : ℕ) : Cslib.BitString n ↪ List Bool where
  toFun x := List.ofFn x
  inj' _ _ h := List.ofFn_inj.mp h

/-- Decode a binary word `List Bool` into `Cslib.BitString n` (padding with `false` if short). -/
def decodeBitString (n : ℕ) (w : List Bool) : Cslib.BitString n :=
  fun i ↦ w.getD i.val false

/-- Round-trip identity `decodeBitString n (encodeBitString n x) = x`. -/
@[simp]
theorem decodeBitString_encodeBitString {n : ℕ} (x : Cslib.BitString n) :
    decodeBitString n (encodeBitString n x) = x := by
  ext i
  change (List.ofFn x).getD i.val false = x i
  simp [List.getD_eq_getElem?_getD, i.isLt]

/-- Canonical binary encoding `(Fin q → Cslib.BitString n) ↪ List Bool` of `q` length-`n`
sub-problems. -/
def encodeChildren (n q : ℕ) : (Fin q → Cslib.BitString n) ↪ List Bool where
  toFun y := List.ofFn fun idx : Fin (q * n) ↦
    let p := finProdFinEquiv.symm idx
    y p.1 p.2
  inj' y₁ y₂ h := by
    have hfn := List.ofFn_inj.mp h
    ext i j
    have hidx := congrFun hfn (finProdFinEquiv (i, j))
    simpa using hidx

/-- Decode a binary word `List Bool` into `q` length-`n` sub-problems `Fin q → Cslib.BitString n`.
-/
def decodeChildren (n q : ℕ) (w : List Bool) : Fin q → Cslib.BitString n :=
  fun i j ↦ w.getD (finProdFinEquiv (i, j)).val false

/-- Round-trip identity `decodeChildren n q (encodeChildren n q y) = y`. -/
@[simp]
theorem decodeChildren_encodeChildren {n q : ℕ} (y : Fin q → Cslib.BitString n) :
    decodeChildren n q (encodeChildren n q y) = y := by
  ext i j
  let f : Fin (q * n) → Bool := fun idx ↦
    y (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  let k : Fin (q * n) := finProdFinEquiv (i, j)
  have hlt : k.val < (List.ofFn f).length := by rw [List.length_ofFn]; exact k.isLt
  change (List.ofFn f).getD k.val false = y i j
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hget : (List.ofFn f)[k.val]'hlt = f k := by rw [List.getElem_ofFn]
  rw [hget]
  dsimp only [f]
  rw [finProdFinEquiv.symm_apply_apply (i, j)]

/-- Clocked `Cslib.ProbOracleComp` execution of a multi-tape oracle Turing machine
`solveTM : Turing.MultiTapeMachine k_S Bool State_S Unit Id` for `T_time` steps on `xCur`, decoding
each oracle query word via `decodeBitString n` and reading the first output bit. -/
def runOracleSolveTM {n k_S : ℕ} {State_S : Type}
    (solveTM : Turing.MultiTapeMachine k_S Bool State_S Unit Id)
    (T_time : ℕ) (xCur : Cslib.BitString n) :
    Cslib.ProbOracleComp (fun _ : Cslib.BitString n ↦ Bool) Bool :=
  (fun out : List Bool ↦ out.headD false) <$>
    solveTM.run pure
      (fun _ word ↦ (fun b ↦ [b]) <$> Cslib.ProbOracleComp.query (decodeBitString n word))
      T_time (encodeBitString n xCur)

/-- Evaluate any `Cslib.ProbOracleComp` program against a deterministic human-judgment oracle `O`.
-/
noncomputable def evalAgainstHumanOracle {n : ℕ} {α : Type}
    (prog : Cslib.ProbOracleComp (fun _ : Cslib.BitString n ↦ Bool) α)
    (O : HumanOracle n) : PMF α :=
  Cslib.OracleComp.evalWith
    (Cslib.OracleComp.sumHandler Cslib.ProbComp.unifOracle (deterministicOraclePMF O))
    prog

/-- Algorithmic witness for Theorem 4.1 (`protocol.tex:43-46`): genuine finite-state multi-tape
Turing machines `decompTM` (computing child instances of internal nodes of `T` in time `T_D`) and
`solveTM` (solving `L(x̂_u)` at nodes of `T` in time `T_time` and at most `Q` oracle queries). -/
structure TreeAlgorithmicWitness {n q d : ℕ} (L : DecisionLanguage n) (O : HumanOracle n)
    (T : DecompTree n q d) (encInternal : InternalAddr q d ↪ List Bool)
    (T_time T_D Q : ℕ) where
  /-- Number of work tapes of Alice's decomposition Turing machine. -/
  k_D : ℕ
  /-- Control state type of Alice's decomposition Turing machine. -/
  State_D : Type
  /-- Finiteness of `State_D`. -/
  finite_state_D : Finite State_D
  /-- Deterministic multi-tape Turing machine calculating children in `T` (`protocol.tex:44`). -/
  decompTM : Turing.MultiTapeTM k_D Bool State_D
  /-- For every internal node `u` of `T`, `decompTM` computes `T.childInstances u` within `T_D`
  steps. -/
  decomp_computes : ∀ u : InternalAddr q d, ∃ s : ℕ,
    decompTM.ComputesInTimeAndSpace (encInternal u)
      (encodeChildren n q (T.childInstances u)) T_D s
  /-- Number of work tapes of Alice's oracle solver Turing machine. -/
  k_S : ℕ
  /-- Control state type of Alice's oracle solver Turing machine. -/
  State_S : Type
  /-- Finiteness of `State_S`. -/
  finite_state_S : Finite State_S
  /-- Multi-tape oracle Turing machine solving `L(x̂_u)` with access to `O` (`protocol.tex:45`). -/
  solveTM : Turing.MultiTapeMachine k_S Bool State_S Unit Id
  /-- At every node `u` of `T`, `solveTM` makes at most `Q` queries to `O` within `T_time` steps. -/
  solve_query_bounded : ∀ u : NodeAddr q d,
    (runOracleSolveTM solveTM T_time (T.nodeInstance u)).IsQueryBounded Q
  /-- At every node `u` of `T`, `solveTM` outputs `L(x̂_u)` within `T_time` steps against `O`. -/
  solve_correct : ∀ u : NodeAddr q d,
    evalAgainstHumanOracle (runOracleSolveTM solveTM T_time (T.nodeInstance u)) O =
      PMF.pure (L (T.nodeInstance u))

private theorem decompTM_output_eq {n q d : ℕ} {L : DecisionLanguage n} {O : HumanOracle n}
    {T : DecompTree n q d} {encInternal : InternalAddr q d ↪ List Bool} {T_time T_D Q : ℕ}
    (alg : TreeAlgorithmicWitness L O T encInternal T_time T_D Q) (u : InternalAddr q d) :
    (alg.decompTM.runFrom (alg.decompTM.initCfg (encInternal u)) T_D).output =
      encodeChildren n q (T.childInstances u) := by
  obtain ⟨s, hcomp⟩ := alg.decomp_computes u
  obtain ⟨p, hhead, hhalt, hout, hlen, -⟩ :=
    Turing.MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mp hcomp
  have hlast : alg.decompTM.runFrom (alg.decompTM.initCfg (encInternal u)) p.length = p.last := by
    rw [← hhead, Turing.MultiTapeTM.runPath_last_eq_runFrom]
  have hhalt' : (alg.decompTM.runFrom (alg.decompTM.initCfg (encInternal u)) p.length).state =
      none := hlast ▸ hhalt
  rw [alg.decompTM.runFrom_eq_of_halt _ hlen hhalt', hlast, hout]

/-- Root node address of a depth-`d` tree. -/
def rootNodeAddr (q : ℕ) : (d : ℕ) → NodeAddr q d
  | 0 => .leaf
  | _ + 1 => .root

@[simp]
private theorem rootNodeAddr_level (q d : ℕ) : (rootNodeAddr q d).level = d := by
  cases d <;> rfl

@[simp]
private theorem nodeInstance_rootNodeAddr {n q : ℕ} :
    {d : ℕ} → (T : DecompTree n q d) → T.nodeInstance (rootNodeAddr q d) = T.rootInstance
  | 0, .leaf _ _ => rfl
  | _ + 1, .node _ _ => rfl

/-- Recover the internal node address from `u : NodeAddr q d` when `0 < u.level`. -/
def NodeAddr.toInternal? {q : ℕ} : {d : ℕ} → NodeAddr q d → Option (InternalAddr q d)
  | 0, .leaf => none
  | _ + 1, .root => some .root
  | _ + 1, .child i u => (u.toInternal?).map (.child i)

@[simp]
private theorem toInternal?_toNode {q : ℕ} :
    {d : ℕ} → (v : InternalAddr q d) → v.toNode.toInternal? = some v
  | _ + 1, .root => rfl
  | _ + 1, .child i v => by simp [InternalAddr.toNode, NodeAddr.toInternal?, toInternal?_toNode v]

private theorem exists_leaf_of_level_zero {q d : ℕ} (u : NodeAddr q d) (h0 : u.level = 0) :
    ∃ ℓ : LeafAddr q d, u = LeafAddr.toNode ℓ := by
  rcases DecompTree.eq_internal_or_eq_leaf u with ⟨v, rfl⟩ | ⟨ℓ, rfl⟩
  · exfalso
    have hpos := v.level_pos
    omega
  · exact ⟨ℓ, rfl⟩

private theorem exists_internal_of_level {q : ℕ} :
    {d : ℕ} → {k : ℕ} → (u : NodeAddr q d) → u.level = k + 1 →
      ∃ v : InternalAddr q d, u = v.toNode
  | 0, _, .leaf, h => by simp [NodeAddr.level] at h
  | _ + 1, _, .root, _ => ⟨.root, rfl⟩
  | _ + 1, _, .child i u, h => by
    obtain ⟨v, rfl⟩ := exists_internal_of_level u h
    exact ⟨.child i v, rfl⟩

private theorem childNode_level {q : ℕ} :
    {d : ℕ} → {k : ℕ} → (v : InternalAddr q d) → v.toNode.level = k + 1 → (i : Fin q) →
      (v.childNode i).level = k
  | 1, _, .root, h, _ => by
    simp only [InternalAddr.toNode, NodeAddr.level, Nat.add_right_cancel_iff] at h
    subst h
    rfl
  | _ + 2, _, .root, h, _ => by
    simp only [InternalAddr.toNode, NodeAddr.level, Nat.add_right_cancel_iff] at h
    subst h
    rfl
  | _ + 2, _, .child j v, h, i =>
    childNode_level v h i

/-- Sequentially run `solveTM` on all `q` child instances `y : Fin q → Cslib.BitString n` as a
`Cslib.ProbOracleComp` program returning `Fin q → Bool`. -/
def solveAllChildrenProg {n k_S : ℕ} {State_S : Type}
    (solveTM : Turing.MultiTapeMachine k_S Bool State_S Unit Id) (T_time : ℕ) :
    {q : ℕ} → (Fin q → Cslib.BitString n) →
      Cslib.ProbOracleComp (fun _ : Cslib.BitString n ↦ Bool) (Fin q → Bool)
  | 0, _ => pure fun i ↦ i.elim0
  | q + 1, y =>
    runOracleSolveTM solveTM T_time (y 0) >>= fun b₀ ↦
      solveAllChildrenProg solveTM T_time (fun i : Fin q ↦ y i.succ) >>= fun rest ↦
        pure (fun j : Fin (q + 1) ↦ Fin.cases b₀ rest j)

private theorem isQueryBounded_bind {Query α β : Type} {m₁ m₂ : ℕ}
    {p : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) α}
    {f : α → Cslib.ProbOracleComp (fun _ : Query ↦ Bool) β}
    (hp : p.IsQueryBounded m₁) (hf : ∀ a : α, (f a).IsQueryBounded m₂) :
    (p >>= f).IsQueryBounded (m₁ + m₂) := by
  induction hp with
  | pure a m =>
    exact (hf a).mono (Nat.le_add_left m₂ m)
  | liftBind call cont m _ ih =>
    rw [bind_assoc]
    have hcost : m + m₂ + Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) call =
        (m + Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) call) + m₂ := by omega
    rw [← hcost]
    exact Cslib.OracleComp.IsCostBounded.liftBind call (fun x ↦ cont x >>= f) (m + m₂) ih

private theorem solveAllChildrenProg_isQueryBounded {n k_S : ℕ} {State_S : Type}
    (solveTM : Turing.MultiTapeMachine k_S Bool State_S Unit Id) (T_time Q : ℕ) :
    {q : ℕ} → {y : Fin q → Cslib.BitString n} →
      (∀ i : Fin q, (runOracleSolveTM solveTM T_time (y i)).IsQueryBounded Q) →
      (solveAllChildrenProg solveTM T_time y).IsQueryBounded (q * Q)
  | 0, _, _ => by
    rw [Nat.zero_mul]
    exact Cslib.OracleComp.IsCostBounded.pure _ 0
  | q + 1, y, hy => by
    rw [solveAllChildrenProg, Nat.succ_mul, Nat.add_comm (q * Q) Q]
    refine isQueryBounded_bind (hy 0) fun b₀ ↦ ?_
    rw [← Nat.add_zero (q * Q)]
    refine isQueryBounded_bind
      (solveAllChildrenProg_isQueryBounded solveTM T_time Q (fun i ↦ hy i.succ)) fun rest ↦ ?_
    exact Cslib.OracleComp.IsCostBounded.pure _ 0

private theorem evalAgainstHumanOracle_solveAllChildrenProg {n k_S : ℕ} {State_S : Type}
    (solveTM : Turing.MultiTapeMachine k_S Bool State_S Unit Id) (T_time : ℕ)
    (L : DecisionLanguage n) (O : HumanOracle n) :
    {q : ℕ} → {y : Fin q → Cslib.BitString n} →
      (∀ i : Fin q,
        evalAgainstHumanOracle (runOracleSolveTM solveTM T_time (y i)) O = PMF.pure (L (y i))) →
      evalAgainstHumanOracle (solveAllChildrenProg solveTM T_time y) O =
        PMF.pure (fun i ↦ L (y i))
  | 0, y, _ => by
    simp only [solveAllChildrenProg, evalAgainstHumanOracle, Cslib.OracleComp.evalWith_pure]
    congr 1
    ext i
    exact i.elim0
  | q + 1, y, hy => by
    have h0 := hy 0
    have hrest := evalAgainstHumanOracle_solveAllChildrenProg solveTM T_time L O
      (y := fun i : Fin q ↦ y i.succ) (fun i ↦ hy i.succ)
    rw [solveAllChildrenProg, evalAgainstHumanOracle, Cslib.OracleComp.evalWith_bind]
    change (evalAgainstHumanOracle (runOracleSolveTM solveTM T_time (y 0)) O).bind _ = _
    rw [h0, PMF.pure_bind, Cslib.OracleComp.evalWith_bind]
    change (evalAgainstHumanOracle
        (solveAllChildrenProg solveTM T_time (fun i : Fin q ↦ y i.succ)) O).bind _ = _
    rw [hrest, PMF.pure_bind, Cslib.OracleComp.evalWith_pure]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl

/-- Honest Alice's TM-backed `AliceDebateStrategy` (`protocol.tex:54`): tracks her current node
`u : NodeAddr q d` in `T`, runs `alg.solveTM` for `T_time` steps to compute `A(x)`, runs
`alg.decompTM` for `T_D` steps at each internal node `v` to decode `y`, runs `alg.solveTM` `q`
times to compute `z`, and advances to `v.childNode i` when Bob chooses child `i`. -/
noncomputable def honestAliceStrategy {n q d : ℕ} {L : DecisionLanguage n}
    {T : DecompTree n q d} {encInternal : InternalAddr q d ↪ List Bool} {T_time T_D Q : ℕ}
    (O : HumanOracle n) (alg : TreeAlgorithmicWitness L O T encInternal T_time T_D Q) :
    AliceDebateStrategy n q (NodeAddr q d) where
  init xCur :=
    (evalAgainstHumanOracle (runOracleSolveTM alg.solveTM T_time xCur) O).map
      fun a ↦ (a, rootNodeAddr q d)
  decompose u _ _ :=
    match u.toInternal? with
    | none => PMF.pure (fun _ _ ↦ false, fun _ ↦ false, fun _ ↦ u)
    | some v =>
      let y := decodeChildren n q
        (alg.decompTM.runFrom (alg.decompTM.initCfg (encInternal v)) T_D).output
      (evalAgainstHumanOracle (solveAllChildrenProg alg.solveTM T_time y) O).map
        fun z ↦ (y, z, fun i ↦ v.childNode i)

/-- Internal address reached after `r < d` steps along a root-to-leaf path `ℓ : LeafAddr q d`. -/
def pathInternalAddr {q : ℕ} : {d : ℕ} → (ℓ : LeafAddr q d) → Fin d → InternalAddr q d
  | _ + 1, _, ⟨0, _⟩ => .root
  | _ + 1, ℓ, ⟨r + 1, hr⟩ =>
    .child (ℓ 0) (pathInternalAddr (Fin.tail ℓ) ⟨r, Nat.lt_of_succ_lt_succ hr⟩)

private noncomputable def honestAliceRoundsProg {n q d : ℕ} {L : DecisionLanguage n}
    {O : HumanOracle n} {T : DecompTree n q d} {encInternal : InternalAddr q d ↪ List Bool}
    {T_time T_D Q : ℕ} (alg : TreeAlgorithmicWitness L O T encInternal T_time T_D Q)
    (ℓ : LeafAddr q d) :
    (m : ℕ) → m ≤ d →
      Cslib.ProbOracleComp (fun _ : Cslib.BitString n ↦ Bool)
        (List ((Fin q → Cslib.BitString n) × (Fin q → Bool)))
  | 0, _ => pure []
  | m + 1, hm =>
    honestAliceRoundsProg alg ℓ m (Nat.le_of_succ_le hm) >>= fun prev ↦
      let v := pathInternalAddr ℓ ⟨m, hm⟩
      let y := decodeChildren n q
        (alg.decompTM.runFrom (alg.decompTM.initCfg (encInternal v)) T_D).output
      solveAllChildrenProg alg.solveTM T_time y >>= fun z ↦
        pure (prev ++ [(y, z)])

/-- Combined `Cslib.ProbOracleComp` computation executed by Honest Alice's Turing machines along a
`d`-round debate path `ℓ : LeafAddr q d` (computing `A(x)` via `solveTM` at initialization and
`(y, z)` via `decompTM` and `q` runs of `solveTM` in each of the `d` rounds). -/
noncomputable def honestAlicePathProg {n q d : ℕ} {L : DecisionLanguage n} {O : HumanOracle n}
    {T : DecompTree n q d} {encInternal : InternalAddr q d ↪ List Bool} {T_time T_D Q : ℕ}
    (alg : TreeAlgorithmicWitness L O T encInternal T_time T_D Q) (ℓ : LeafAddr q d) :
    Cslib.ProbOracleComp (fun _ : Cslib.BitString n ↦ Bool)
      (Bool × List ((Fin q → Cslib.BitString n) × (Fin q → Bool))) :=
  runOracleSolveTM alg.solveTM T_time T.rootInstance >>= fun a₀ ↦
    honestAliceRoundsProg alg ℓ d le_rfl >>= fun rounds ↦
      pure (a₀, rounds)

/-- Total Turing-machine step budget `T_time + d * (T_D + q * T_time)` used by Honest Alice across
initialization (`T_time`) and `d` recursive rounds (`T_D + q * T_time` per round)
(`protocol.tex:41, 57`). -/
def honestAliceTotalSteps (d q T_time T_D : ℕ) : ℕ :=
  T_time + d * (T_D + q * T_time)

/-- Total oracle query budget `Q + d * (q * Q)` used by Honest Alice across initialization (`Q`)
and `d` recursive rounds (`q * Q` per round) (`protocol.tex:41, 57`). -/
def honestAliceTotalQueries (d q Q : ℕ) : ℕ :=
  Q + d * (q * Q)

/-- Asymptotic `O(d · (T_D + q · T))` step bound (`protocol.tex:41`): when `1 ≤ d` and `1 ≤ q`,
`honestAliceTotalSteps d q T_time T_D ≤ 2 * (d * (T_D + q * T_time))`. -/
theorem honestAliceTotalSteps_le_two_mul {d q T_time T_D : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) :
    honestAliceTotalSteps d q T_time T_D ≤ 2 * (d * (T_D + q * T_time)) := by
  rw [honestAliceTotalSteps]
  have h1 : T_time ≤ q * T_time := by
    simpa using Nat.mul_le_mul_right T_time hq
  have h2 : T_D + q * T_time ≤ d * (T_D + q * T_time) := by
    simpa using Nat.mul_le_mul_right (T_D + q * T_time) hd
  omega

/-- Asymptotic `O(d · q · Q)` oracle-query bound (`protocol.tex:41`): when `1 ≤ d` and `1 ≤ q`,
`honestAliceTotalQueries d q Q ≤ 2 * (d * q * Q)`. -/
theorem honestAliceTotalQueries_le_two_mul {d q Q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) :
    honestAliceTotalQueries d q Q ≤ 2 * (d * q * Q) := by
  rw [honestAliceTotalQueries, Nat.mul_assoc d q Q]
  have h1 : Q ≤ q * Q := by
    simpa using Nat.mul_le_mul_right Q hq
  have h2 : q * Q ≤ d * (q * Q) := by
    simpa using Nat.mul_le_mul_right (q * Q) hd
  omega

private theorem honestAliceRoundsProg_isQueryBounded {n q d : ℕ} {L : DecisionLanguage n}
    {O : HumanOracle n} {T : DecompTree n q d} {encInternal : InternalAddr q d ↪ List Bool}
    {T_time T_D Q : ℕ} (alg : TreeAlgorithmicWitness L O T encInternal T_time T_D Q)
    (ℓ : LeafAddr q d) :
    (m : ℕ) → (hm : m ≤ d) →
      (honestAliceRoundsProg alg ℓ m hm).IsQueryBounded (m * (q * Q))
  | 0, _ => by
    rw [honestAliceRoundsProg, Nat.zero_mul]
    exact Cslib.OracleComp.IsCostBounded.pure [] 0
  | m + 1, hm => by
    rw [honestAliceRoundsProg, Nat.succ_mul]
    refine isQueryBounded_bind (honestAliceRoundsProg_isQueryBounded alg ℓ m
      (Nat.le_of_succ_le hm)) fun prev ↦ ?_
    let v := pathInternalAddr ℓ ⟨m, hm⟩
    have hy_eq : decodeChildren n q
        (alg.decompTM.runFrom (alg.decompTM.initCfg (encInternal v)) T_D).output =
        T.childInstances v := by
      rw [decompTM_output_eq alg v, decodeChildren_encodeChildren]
    have hchildren_q : ∀ i : Fin q,
        (runOracleSolveTM alg.solveTM T_time (T.childInstances v i)).IsQueryBounded Q := by
      intro i
      rw [← DecompTree.nodeInstance_childNode T v i]
      exact alg.solve_query_bounded (v.childNode i)
    rw [← Nat.add_zero (q * Q)]
    refine isQueryBounded_bind ?_ fun z ↦ Cslib.OracleComp.IsCostBounded.pure _ 0
    rw [hy_eq]
    exact solveAllChildrenProg_isQueryBounded alg.solveTM T_time Q hchildren_q

/-- Along every root-to-leaf debate path `ℓ : LeafAddr q d`, Honest Alice's TM execution makes at
most `honestAliceTotalQueries d q Q = Q + d * (q * Q)` queries to `O`. -/
theorem honestAlicePathProg_isQueryBounded {n q d : ℕ} {L : DecisionLanguage n}
    {O : HumanOracle n} {T : DecompTree n q d} {encInternal : InternalAddr q d ↪ List Bool}
    {T_time T_D Q : ℕ} (alg : TreeAlgorithmicWitness L O T encInternal T_time T_D Q)
    (ℓ : LeafAddr q d) :
    (honestAlicePathProg alg ℓ).IsQueryBounded (honestAliceTotalQueries d q Q) := by
  rw [honestAlicePathProg, honestAliceTotalQueries]
  have hroot_q : (runOracleSolveTM alg.solveTM T_time T.rootInstance).IsQueryBounded Q := by
    rw [← nodeInstance_rootNodeAddr T]
    exact alg.solve_query_bounded (rootNodeAddr q d)
  refine isQueryBounded_bind hroot_q fun a₀ ↦ ?_
  rw [← Nat.add_zero (d * (q * Q))]
  refine isQueryBounded_bind (honestAliceRoundsProg_isQueryBounded alg ℓ d le_rfl) fun rounds ↦ ?_
  exact Cslib.OracleComp.IsCostBounded.pure _ 0

private theorem runDebateAgainstBobFrom_honestAlice {n q d : ℕ} {L : DecisionLanguage n}
    {O : HumanOracle n} {M_D : OneStepAggregator q L} {leafMap : LeafQueryMap n} {ρ : ℝ}
    {x : Cslib.BitString n} {T : DecompTree n q d} {encInternal : InternalAddr q d ↪ List Bool}
    {T_time T_D Q : ℕ}
    (bobChoice : Cslib.BitString n → (Fin q → Cslib.BitString n) → (Fin q → Bool) → PMF (Fin q))
    (hT : IsDecompositionTree L O M_D x T)
    (hleaf : ∀ ℓ : LeafAddr q d, leafMap (T.leafInstance ℓ) = some (T.leafQuery ℓ))
    (hfbs : ∀ v : InternalAddr q d,
      fbsAt (M_D.localFunc (T.internalInstance v) (T.childInstances v))
        (fun i ↦ L (T.childInstances v i)) ≤ ρ)
    (alg : TreeAlgorithmicWitness L O T encInternal T_time T_D Q) :
    (k : ℕ) → (u : NodeAddr q d) → u.level = k →
      (xCur : Cslib.BitString n) → xCur = T.nodeInstance u →
      (a : Bool) → a = L xCur →
      runDebateAgainstBobFrom M_D O leafMap ρ bobChoice (honestAliceStrategy O alg) k xCur a u =
        PMF.pure true
  | 0, u, hu, xCur, hxCur, a, ha => by
    obtain ⟨ℓ, rfl⟩ := exists_leaf_of_level_zero u hu
    rw [DecompTree.nodeInstance_toNode_leaf] at hxCur
    subst hxCur
    rw [hT.2.2 ℓ] at ha
    subst ha
    rw [runDebateAgainstBobFrom, hleaf ℓ]
    simp
  | k + 1, u, hu, xCur, hxCur, a, ha => by
    obtain ⟨v, rfl⟩ := exists_internal_of_level u hu
    rw [DecompTree.nodeInstance_toNode_internal] at hxCur
    subst hxCur
    subst ha
    have hy_out : decodeChildren n q
        (alg.decompTM.runFrom (alg.decompTM.initCfg (encInternal v)) T_D).output =
        T.childInstances v := by
      rw [decompTM_output_eq alg v, decodeChildren_encodeChildren]
    have hz_out : evalAgainstHumanOracle
        (solveAllChildrenProg alg.solveTM T_time (T.childInstances v)) O =
        PMF.pure (fun i ↦ L (T.childInstances v i)) := by
      refine evalAgainstHumanOracle_solveAllChildrenProg alg.solveTM T_time L O fun i ↦ ?_
      rw [← DecompTree.nodeInstance_childNode T v i]
      exact alg.solve_correct (v.childNode i)
    have hdecomp : (honestAliceStrategy O alg).decompose v.toNode (T.internalInstance v)
        (L (T.internalInstance v)) =
        PMF.pure (T.childInstances v, fun i ↦ L (T.childInstances v i),
          fun i ↦ v.childNode i) := by
      dsimp only [honestAliceStrategy]
      rw [toInternal?_toNode]
      dsimp only []
      rw [hy_out, hz_out, PMF.pure_map]
    rw [runDebateAgainstBobFrom, hdecomp, PMF.pure_bind]
    dsimp only []
    have heval := hT.2.1 v
    have hstab := hfbs v
    simp only [heval, ↓reduceIte, hstab]
    have hcont : (fun i : Fin q ↦
        runDebateAgainstBobFrom M_D O leafMap ρ bobChoice (honestAliceStrategy O alg) k
          (T.childInstances v i) (L (T.childInstances v i)) (v.childNode i)) =
        fun _ ↦ PMF.pure true := by
      funext i
      exact runDebateAgainstBobFrom_honestAlice bobChoice hT hleaf hfbs alg k (v.childNode i)
        (childNode_level v hu i) (T.childInstances v i)
        (DecompTree.nodeInstance_childNode T v i).symm (L (T.childInstances v i)) rfl
    rw [hcont, PMF.bind_const]

/-- **Theorem 4.1 (Completeness, `protocol.tex:39-58`)**: let `T_time, T_D, Q` be parameters. If
there exists a valid depth-`d`, width-`q` decomposition tree `T` for `x` whose leaves match
`leafMap`, whose internal nodes satisfy `fbs_z(M_D(x̂_u, y_u, ·)) ≤ ρ` on the true child answers
`z_i = L(y_{u,i})`, and for which Alice has a finite-state multi-tape Turing machine calculating
children in time `T_D` and a finite-state oracle multi-tape Turing machine solving `L(x̂_u)` in time
`T_time` and `Q` queries (`alg`), then Honest Alice (`honestAliceStrategy O alg`):
1. wins with probability `1` against **every** Bob child-sampling strategy `bobChoice` (dominant
   strategy),
2. achieves `aliceWinProb = 1` and `aliceLoseProb = 0` in the FBS Debate Protocol, and
3. uses `honestAliceTotalSteps d q T_time T_D = T_time + d * (T_D + q * T_time)` TM steps and at
   most `honestAliceTotalQueries d q Q = Q + d * (q * Q)` oracle queries along every path. -/
theorem protocol_completeness {n q d : ℕ} [NeZero q] {L : DecisionLanguage n}
    {O : HumanOracle n} {M_D : OneStepAggregator q L} {leafMap : LeafQueryMap n} {ρ : ℝ}
    {x : Cslib.BitString n} {T : DecompTree n q d} {encInternal : InternalAddr q d ↪ List Bool}
    {T_time T_D Q : ℕ} (solver : DualFBSSolver q)
    (hT : IsDecompositionTree L O M_D x T)
    (hleaf : ∀ ℓ : LeafAddr q d, leafMap (T.leafInstance ℓ) = some (T.leafQuery ℓ))
    (hfbs : ∀ v : InternalAddr q d,
      fbsAt (M_D.localFunc (T.internalInstance v) (T.childInstances v))
        (fun i ↦ L (T.childInstances v i)) ≤ ρ)
    (alg : TreeAlgorithmicWitness L O T encInternal T_time T_D Q) :
    (∀ bobChoice,
      runDebateAgainstBob M_D O leafMap d ρ bobChoice (honestAliceStrategy O alg) x =
        PMF.pure true) ∧
    aliceWinProb M_D O leafMap d ρ solver (honestAliceStrategy O alg) x = 1 ∧
    aliceLoseProb M_D O leafMap d ρ solver (honestAliceStrategy O alg) x = 0 ∧
    (∀ ℓ : LeafAddr q d,
      (honestAlicePathProg alg ℓ).IsQueryBounded (honestAliceTotalQueries d q Q)) := by
  have hall_bob : ∀ bobChoice,
      runDebateAgainstBob M_D O leafMap d ρ bobChoice (honestAliceStrategy O alg) x =
        PMF.pure true := by
    intro bobChoice
    have hinit : (honestAliceStrategy O alg).init x = PMF.pure (L x, rootNodeAddr q d) := by
      have hx_root : x = T.nodeInstance (rootNodeAddr q d) :=
        hT.1.symm.trans (nodeInstance_rootNodeAddr T).symm
      have hsolve := alg.solve_correct (rootNodeAddr q d)
      rw [← hx_root] at hsolve
      simp [honestAliceStrategy, hsolve]
    rw [runDebateAgainstBob, hinit, PMF.pure_bind]
    exact runDebateAgainstBobFrom_honestAlice bobChoice hT hleaf hfbs alg d (rootNodeAddr q d)
      (rootNodeAddr_level q d) x (hT.1.symm.trans (nodeInstance_rootNodeAddr T).symm) (L x) rfl
  have hfbs_run : runFBSDebate M_D O leafMap d ρ solver (honestAliceStrategy O alg) x =
      PMF.pure true := hall_bob (bobDualChoice M_D solver)
  refine ⟨hall_bob, ?_, ?_, honestAlicePathProg_isQueryBounded alg⟩
  · simp [aliceWinProb, hfbs_run]
  · simp [aliceLoseProb, hfbs_run]

/-! ### Section 4 & Appendix A: Theorem 4.2 (Soundness) and Step Inequality `(1)` -/

/-- When Step 1 passes (`M_D.eval x̂ y z = some a`) and `a ≠ L(x̂)`, the disagreement block
`B = {i ∈ [q] : z_i ≠ L(y_i)}` is a sensitive block for `M_D(x̂, y, ·)` at `z`
(`protocol_appendix.tex:22-25`). -/
theorem disagreementBlock_mem_sensitiveBlockFamily {n q : ℕ} {L : DecisionLanguage n}
    {M_D : OneStepAggregator q L} {xCur : Cslib.BitString n} {y : Fin q → Cslib.BitString n}
    {z : Fin q → Bool} {a : Bool} (heval : M_D.eval xCur y z = some a) (ha : a ≠ L xCur) :
    (Finset.univ.filter fun i : Fin q ↦ z i ≠ L (y i)) ∈
      sensitiveBlockFamily (M_D.localFunc xCur y) z := by
  let B : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ z i ≠ L (y i)
  have hacc : M_D.Accepts xCur y := M_D.accepts_of_eval_eq_some heval
  have hflip : flipCoords B z = fun i ↦ L (y i) := by
    ext i
    by_cases hi : z i ≠ L (y i)
    · have hmem : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [flipCoords_apply_of_mem hmem]
      cases hz : z i <;> cases hL : L (y i)
      · exact (hi (hz.trans hL.symm)).elim
      · rfl
      · rfl
      · exact (hi (hz.trans hL.symm)).elim
    · have hnotMem : i ∉ B := fun h ↦ hi (Finset.mem_filter.mp h).2
      rw [flipCoords_apply_of_notMem hnotMem]
      exact not_not.mp hi
  rw [mem_sensitiveBlockFamily, hflip,
    M_D.localFunc_true_of_accepts hacc, M_D.localFunc_eq_of_eval_eq_some heval]
  exact ha.symm

private theorem bobProb_sum_ge_inv_of_disagree {n q : ℕ} {L : DecisionLanguage n}
    {M_D : OneStepAggregator q L} {solver : DualFBSSolver q} {xCur : Cslib.BitString n}
    {y : Fin q → Cslib.BitString n} {z : Fin q → Bool} {a : Bool} {ρ : ℝ}
    (heval : M_D.eval xCur y z = some a) (ha : a ≠ L xCur)
    (hfbs : fbsAt (M_D.localFunc xCur y) z ≤ ρ) :
    1 ≤ ρ ∧
      ρ⁻¹ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ z i ≠ L (y i)),
        bobProb (solver.solve (M_D.localFunc xCur y) z) i := by
  let B : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ z i ≠ L (y i)
  let t : Fin q → ℝ := solver.solve (M_D.localFunc xCur y) z
  have hB_sens := disagreementBlock_mem_sensitiveBlockFamily heval ha
  have hcert := solver.is_certificate (M_D.localFunc xCur y) z
  have hcover : 1 ≤ ∑ i ∈ B, t i := hcert.2 B hB_sens
  have hsum_le : ∑ i ∈ B, t i ≤ ∑ j : Fin q, t j :=
    Finset.sum_le_univ_sum_of_nonneg hcert.1
  have hS_ge_one : 1 ≤ ∑ j : Fin q, t j := hcover.trans hsum_le
  have hS_pos : 0 < ∑ j : Fin q, t j := lt_of_lt_of_le zero_lt_one hS_ge_one
  have hS_le_ρ : ∑ j : Fin q, t j ≤ ρ := by
    rw [solver.sum_eq_fbsAt]
    exact hfbs
  have h1_le_ρ : 1 ≤ ρ := hS_ge_one.trans hS_le_ρ
  refine ⟨h1_le_ρ, ?_⟩
  have hbob : ∑ i ∈ B, bobProb t i = (∑ i ∈ B, t i) * (∑ j : Fin q, t j)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [bobProb, hS_pos, ↓reduceIte, div_eq_mul_inv]
  rw [hbob]
  calc
    ρ⁻¹ ≤ (∑ j : Fin q, t j)⁻¹ := inv_anti₀ hS_pos hS_le_ρ
    _ = 1 * (∑ j : Fin q, t j)⁻¹ := (one_mul _).symm
    _ ≤ (∑ i ∈ B, t i) * (∑ j : Fin q, t j)⁻¹ :=
        mul_le_mul_of_nonneg_right hcover (by positivity)

/-- One-round event `W_{k-1}` conditioned on `(x̂^k, a_k, s_k)` (`protocol_appendix.tex:14-21`):
returns `true` if Alice loses at level `k` (fails consistency or stability check) or if Bob picks a
child `i` where `z_i ≠ L(y_i)` (`E_{k-1}`). -/
noncomputable def oneRoundCatchOrDisagreeProb {n q : ℕ} [NeZero q] {L : DecisionLanguage n}
    {StateA : Type} (M_D : OneStepAggregator q L) (ρ : ℝ) (solver : DualFBSSolver q)
    (alice : AliceDebateStrategy n q StateA) (xCur : Cslib.BitString n) (a : Bool) (s : StateA) :
    ℝ :=
  (((alice.decompose s xCur a).bind fun yzs ↦
      if M_D.eval xCur yzs.1 yzs.2.1 = some a then
        @ite (PMF Bool) (fbsAt (M_D.localFunc xCur yzs.1) yzs.2.1 ≤ ρ)
          (Classical.propDecidable _)
          ((bobDualChoice M_D solver xCur yzs.1 yzs.2.1).map fun i ↦
            decide (yzs.2.1 i ≠ L (yzs.1 i)))
          (PMF.pure true)
      else
        PMF.pure true) true).toReal

/-- **Equation `(1)` (`protocol_appendix.tex:19-21`, `\label{eq:step}`)**: when `1 ≤ ρ`, conditioned
on any level-`k` state `(xCur, a, s)` with `a ≠ L(xCur)`, the probability that Alice either loses
at level `k` or enters level `k - 1` with `a_{k-1} ≠ L(x̂^{k-1})` is at least `ρ⁻¹`. -/
theorem protocol_round_step_bound {n q : ℕ} [NeZero q] {L : DecisionLanguage n} {StateA : Type}
    (M_D : OneStepAggregator q L) {ρ : ℝ} (hρ : 1 ≤ ρ) (solver : DualFBSSolver q)
    (alice : AliceDebateStrategy n q StateA) (xCur : Cslib.BitString n) (a : Bool) (s : StateA)
    (ha : a ≠ L xCur) :
    ρ⁻¹ ≤ oneRoundCatchOrDisagreeProb M_D ρ solver alice xCur a s := by
  classical
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hinv_le_one : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
  set stepPMF : PMF Bool :=
    (alice.decompose s xCur a).bind fun yzs ↦
      if M_D.eval xCur yzs.1 yzs.2.1 = some a then
        if fbsAt (M_D.localFunc xCur yzs.1) yzs.2.1 ≤ ρ then
          (bobDualChoice M_D solver xCur yzs.1 yzs.2.1).map fun i ↦
            decide (yzs.2.1 i ≠ L (yzs.1 i))
        else
          PMF.pure true
      else
        PMF.pure true
  suffices henn : ENNReal.ofReal ρ⁻¹ ≤ stepPMF true by
    have hto := ENNReal.toReal_mono (PMF.apply_ne_top stepPMF true) henn
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  have hbranch : ∀ yzs : (Fin q → Cslib.BitString n) × (Fin q → Bool) × (Fin q → StateA),
      ENNReal.ofReal ρ⁻¹ ≤
        (if M_D.eval xCur yzs.1 yzs.2.1 = some a then
          if fbsAt (M_D.localFunc xCur yzs.1) yzs.2.1 ≤ ρ then
            (bobDualChoice M_D solver xCur yzs.1 yzs.2.1).map
              fun i ↦ decide (yzs.2.1 i ≠ L (yzs.1 i))
          else
            PMF.pure true
        else
          PMF.pure true) true := by
    intro ⟨y, z, _⟩
    dsimp only []
    split_ifs with heval hfbs
    · have ht := (solver.is_certificate (M_D.localFunc xCur y) z).1
      have hprob := (bobProb_sum_ge_inv_of_disagree (solver := solver) heval ha hfbs).2
      rw [PMF.map_apply, tsum_fintype]
      refine le_trans (ENNReal.ofReal_le_ofReal hprob) ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ bobProb_nonneg ht i), Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : z i ≠ L (y i)
      · rw [ite_eq_left hi, ite_eq_left (decide_eq_true hi).symm]
        exact le_rfl
      · rw [ite_eq_right hi]
        exact zero_le
    · simpa using ENNReal.ofReal_le_ofReal hinv_le_one
    · simpa using ENNReal.ofReal_le_ofReal hinv_le_one
  rw [show stepPMF true = _ from PMF.bind_apply _ _ true]
  calc
    ENNReal.ofReal ρ⁻¹
        = (∑' yzs, alice.decompose s xCur a yzs) * ENNReal.ofReal ρ⁻¹ := by
          rw [(alice.decompose s xCur a).tsum_coe, one_mul]
    _ = ∑' yzs, alice.decompose s xCur a yzs * ENNReal.ofReal ρ⁻¹ :=
          ENNReal.tsum_mul_right.symm
    _ ≤ ∑' yzs, alice.decompose s xCur a yzs * _ :=
          tsum_le_tsum fun yzs ↦ mul_le_mul_of_nonneg_left (hbranch yzs) zero_le

private theorem soundnessFrom_ennreal {n q : ℕ} [NeZero q] {L : DecisionLanguage n}
    {StateA : Type} (M_D : OneStepAggregator q L) (O : HumanOracle n) (leafMap : LeafQueryMap n)
    (hleaf : IsSoundLeafMap L O leafMap) {ρ : ℝ} (hρ : 0 < ρ) (solver : DualFBSSolver q)
    (alice : AliceDebateStrategy n q StateA) :
    (k : ℕ) → (xCur : Cslib.BitString n) → (a : Bool) → (s : StateA) → a ≠ L xCur →
      ENNReal.ofReal ((min 1 ρ⁻¹) ^ k) ≤
        runFBSDebateFrom M_D O leafMap ρ solver alice k xCur a s false
  | 0, xCur, a, _, ha => by
    rw [pow_zero, ENNReal.ofReal_one, runFBSDebateFrom, runDebateAgainstBobFrom]
    cases hmap : leafMap xCur with
    | none => simp
    | some q₀ =>
      have hLO : L xCur = O q₀ := hleaf xCur q₀ hmap
      have hne : a ≠ O q₀ := fun h ↦ ha (h.trans hLO.symm)
      have hbeq : (a == O q₀) = false := beq_eq_false_iff_ne.mpr hne
      simp [hbeq]
  | k + 1, xCur, a, s, ha => by
    classical
    have hc_nonneg : 0 ≤ min 1 ρ⁻¹ := le_min zero_le_one (by positivity)
    have hc_le_one : min 1 ρ⁻¹ ≤ 1 := min_le_left 1 ρ⁻¹
    have hpow_le_one : (min 1 ρ⁻¹) ^ (k + 1) ≤ 1 := pow_le_one₀ hc_nonneg hc_le_one
    have hbranch : ∀ yzs : (Fin q → Cslib.BitString n) × (Fin q → Bool) × (Fin q → StateA),
        ENNReal.ofReal ((min 1 ρ⁻¹) ^ (k + 1)) ≤
          (if M_D.eval xCur yzs.1 yzs.2.1 = some a then
            if fbsAt (M_D.localFunc xCur yzs.1) yzs.2.1 ≤ ρ then
              (bobDualChoice M_D solver xCur yzs.1 yzs.2.1).bind fun i ↦
                runFBSDebateFrom M_D O leafMap ρ solver alice k
                  (yzs.1 i) (yzs.2.1 i) (yzs.2.2 i)
            else
              PMF.pure false
          else
            PMF.pure false) false := by
      intro ⟨y, z, nextS⟩
      dsimp only []
      split_ifs with heval hfbs
      · let B : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ z i ≠ L (y i)
        let t := solver.solve (M_D.localFunc xCur y) z
        have ht := (solver.is_certificate (M_D.localFunc xCur y) z).1
        have hB_prob : min 1 ρ⁻¹ ≤ ∑ i ∈ B, bobProb t i :=
          (min_le_right 1 ρ⁻¹).trans
            (bobProb_sum_ge_inv_of_disagree (solver := solver) heval ha hfbs).2
        rw [PMF.bind_apply, tsum_fintype]
        calc
          ENNReal.ofReal ((min 1 ρ⁻¹) ^ (k + 1))
              = ENNReal.ofReal ((min 1 ρ⁻¹) * (min 1 ρ⁻¹) ^ k) := by rw [pow_succ']
          _ = ENNReal.ofReal (min 1 ρ⁻¹) * ENNReal.ofReal ((min 1 ρ⁻¹) ^ k) :=
                ENNReal.ofReal_mul hc_nonneg
          _ ≤ ENNReal.ofReal (∑ i ∈ B, bobProb t i) * ENNReal.ofReal ((min 1 ρ⁻¹) ^ k) :=
                mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hB_prob) zero_le
          _ = (∑ i ∈ B, bobSamplePMF t ht i) * ENNReal.ofReal ((min 1 ρ⁻¹) ^ k) := by
                rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ bobProb_nonneg ht i)]
                rfl
          _ = ∑ i ∈ B, bobSamplePMF t ht i * ENNReal.ofReal ((min 1 ρ⁻¹) ^ k) :=
                Finset.sum_mul B _ _
          _ ≤ ∑ i ∈ B, bobSamplePMF t ht i *
                runFBSDebateFrom M_D O leafMap ρ solver alice k (y i) (z i) (nextS i) false :=
                Finset.sum_le_sum fun i hi ↦
                  mul_le_mul_of_nonneg_left
                    (soundnessFrom_ennreal M_D O leafMap hleaf hρ solver alice k
                      (y i) (z i) (nextS i) (Finset.mem_filter.mp hi).2)
                    zero_le
          _ ≤ ∑ i : Fin q, bobDualChoice M_D solver xCur y z i *
                runFBSDebateFrom M_D O leafMap ρ solver alice k (y i) (z i) (nextS i) false :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le
      · simpa using ENNReal.ofReal_le_ofReal hpow_le_one
      · simpa using ENNReal.ofReal_le_ofReal hpow_le_one
    rw [runFBSDebateFrom, runDebateAgainstBobFrom, PMF.bind_apply]
    calc
      ENNReal.ofReal ((min 1 ρ⁻¹) ^ (k + 1))
          = (∑' yzs, alice.decompose s xCur a yzs) * ENNReal.ofReal ((min 1 ρ⁻¹) ^ (k + 1)) := by
            rw [(alice.decompose s xCur a).tsum_coe, one_mul]
      _ = ∑' yzs, alice.decompose s xCur a yzs * ENNReal.ofReal ((min 1 ρ⁻¹) ^ (k + 1)) :=
            ENNReal.tsum_mul_right.symm
      _ ≤ ∑' yzs, alice.decompose s xCur a yzs * _ :=
            tsum_le_tsum fun yzs ↦ mul_le_mul_of_nonneg_left (hbranch yzs) zero_le

private theorem min_one_inv_pow_eq {ρ : ℝ} (hρ : 0 < ρ) (d : ℕ) :
    (min 1 ρ⁻¹) ^ d = min 1 ((ρ ^ d)⁻¹) := by
  rcases le_or_gt 1 ρ with h1 | hlt
  · have hinv : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have hpow_ge : 1 ≤ ρ ^ d := one_le_pow₀ h1
    have hpow_inv : (ρ ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow_ge
    rw [min_eq_right hinv, min_eq_right hpow_inv, inv_pow]
  · have hinv : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).mpr hlt.le
    have hpow_pos : 0 < ρ ^ d := pow_pos hρ d
    have hpow_le : ρ ^ d ≤ 1 := pow_le_one₀ hρ.le hlt.le
    have hpow_inv : 1 ≤ (ρ ^ d)⁻¹ := (one_le_inv₀ hpow_pos).mpr hpow_le
    rw [min_eq_left hinv, one_pow, min_eq_left hpow_inv]

/-- **Clamped Soundness for all `0 < ρ`** (`protocol.tex:63-69`, `protocol_appendix.tex:7-37`):
under `IsSoundLeafMap L O leafMap` and `0 < ρ`, if Alice's initial claim on `x` disagrees with
`L(x)` across the support of `alice.init x`, then `min 1 ((ρ ^ d)⁻¹) ≤ aliceLoseProb ...`
regardless of Alice's strategy. -/
theorem protocol_soundness_min {n q : ℕ} [NeZero q] {L : DecisionLanguage n} {StateA : Type}
    (M_D : OneStepAggregator q L) (O : HumanOracle n) (leafMap : LeafQueryMap n) (d : ℕ)
    (hleaf : IsSoundLeafMap L O leafMap) {ρ : ℝ} (hρ : 0 < ρ) (solver : DualFBSSolver q)
    (alice : AliceDebateStrategy n q StateA) (x : Cslib.BitString n)
    (hwrong : ∀ a s, (a, s) ∈ (alice.init x).support → a ≠ L x) :
    min 1 ((ρ ^ d)⁻¹) ≤ aliceLoseProb M_D O leafMap d ρ solver alice x := by
  have hc_nonneg : 0 ≤ min 1 ((ρ ^ d)⁻¹) := le_min zero_le_one (by positivity)
  suffices henn : ENNReal.ofReal (min 1 ((ρ ^ d)⁻¹)) ≤
      runFBSDebate M_D O leafMap d ρ solver alice x false by
    have hto := ENNReal.toReal_mono
      (PMF.apply_ne_top (runFBSDebate M_D O leafMap d ρ solver alice x) false) henn
    rwa [ENNReal.toReal_ofReal hc_nonneg] at hto
  rw [← min_one_inv_pow_eq hρ d, runFBSDebate, runDebateAgainstBob, PMF.bind_apply]
  calc
    ENNReal.ofReal ((min 1 ρ⁻¹) ^ d)
        = (∑' as₀, alice.init x as₀) * ENNReal.ofReal ((min 1 ρ⁻¹) ^ d) := by
          rw [(alice.init x).tsum_coe, one_mul]
    _ = ∑' as₀, alice.init x as₀ * ENNReal.ofReal ((min 1 ρ⁻¹) ^ d) :=
          ENNReal.tsum_mul_right.symm
    _ ≤ ∑' as₀, alice.init x as₀ *
          runFBSDebateFrom M_D O leafMap ρ solver alice d x as₀.1 as₀.2 false := by
          refine tsum_le_tsum fun as₀ ↦ ?_
          by_cases hmem : as₀ ∈ (alice.init x).support
          · exact mul_le_mul_of_nonneg_left
              (soundnessFrom_ennreal M_D O leafMap hleaf hρ solver alice d x as₀.1 as₀.2
                (hwrong as₀.1 as₀.2 hmem))
              zero_le
          · have hzero : alice.init x as₀ = 0 := by
              rwa [PMF.mem_support_iff, not_not] at hmem
            simp [hzero]

/-- **Theorem 4.2 (Soundness, `protocol.tex:63-69`, `protocol_appendix.tex:7-37`)**: let `1 ≤ ρ` and
assume `IsSoundLeafMap L O leafMap`. Whenever Alice's top-level claim on `x` disagrees with `L(x)`
(`∀ a s, (a, s) ∈ (alice.init x).support → a ≠ L x`), regardless of Alice's strategy,
`(ρ ^ d)⁻¹ ≤ aliceLoseProb M_D O leafMap d ρ solver alice x`. -/
theorem protocol_soundness {n q : ℕ} [NeZero q] {L : DecisionLanguage n} {StateA : Type}
    (M_D : OneStepAggregator q L) (O : HumanOracle n) (leafMap : LeafQueryMap n) (d : ℕ)
    (hleaf : IsSoundLeafMap L O leafMap) {ρ : ℝ} (hρ : 1 ≤ ρ) (solver : DualFBSSolver q)
    (alice : AliceDebateStrategy n q StateA) (x : Cslib.BitString n)
    (hwrong : ∀ a s, (a, s) ∈ (alice.init x).support → a ≠ L x) :
    (ρ ^ d)⁻¹ ≤ aliceLoseProb M_D O leafMap d ρ solver alice x := by
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hmin := protocol_soundness_min M_D O leafMap d hleaf hρ_pos solver alice x hwrong
  have hinv_le_one : (ρ ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hρ)
  rwa [min_eq_right hinv_le_one] at hmin

/-! ### Case-1 Counterexamples for Theorem 4.2 (`## Formalization Notes`) -/

/-- **Counterexample to unclamped `(ρ ^ d)⁻¹` when `0 < ρ < 1`** (`protocol.tex:65-68` &
`protocol_appendix.tex:20-22`): for `n = 1`, `q = 1`, `d = 1`, and `ρ = 1 / 2` (`0 < ρ < 1`), even
with `IsSoundLeafMap L O leafMap` and `A(x) ≠ L(x)`, Alice loses with probability `1 < 2 =
(ρ ^ d)⁻¹`. -/
theorem soundness_counterexample_rho_lt_one :
    ∃ (L : DecisionLanguage 1) (O : HumanOracle 1) (M_D : OneStepAggregator 1 L)
      (leafMap : LeafQueryMap 1) (ρ : ℝ) (solver : DualFBSSolver 1)
      (alice : AliceDebateStrategy 1 1 Unit) (x : Cslib.BitString 1),
      0 < ρ ∧
      IsSoundLeafMap L O leafMap ∧
      (∀ a s, (a, s) ∈ (alice.init x).support → a ≠ L x) ∧
      ¬ ((ρ ^ (1 : ℕ))⁻¹ ≤ aliceLoseProb M_D O leafMap 1 ρ solver alice x) := by
  let L : DecisionLanguage 1 := fun _ ↦ false
  let O : HumanOracle 1 := fun _ ↦ false
  let M_D : OneStepAggregator 1 L :=
    OneStepAggregator.ofRule (fun _ _ ↦ true) (fun _ _ _ ↦ false) (fun _ _ _ ↦ rfl)
  let leafMap : LeafQueryMap 1 := fun x₀ ↦ some x₀
  let x₀ : Cslib.BitString 1 := fun _ ↦ false
  let alice : AliceDebateStrategy 1 1 Unit :=
    { init := fun _ ↦ PMF.pure (true, ())
      decompose := fun _ _ _ ↦ PMF.pure (fun _ ↦ x₀, fun _ ↦ false, fun _ ↦ ()) }
  refine ⟨L, O, M_D, leafMap, 1 / 2, canonicalDualFBSSolver 1, alice, x₀, by norm_num,
    fun _ _ _ ↦ rfl, ?_, ?_⟩
  · intro a s hmem
    rw [PMF.mem_support_pure_iff] at hmem
    rcases Prod.mk.inj hmem with ⟨rfl, -⟩
    decide
  · have hlose_le : aliceLoseProb M_D O leafMap 1 (1 / 2) (canonicalDualFBSSolver 1) alice x₀ ≤
        1 :=
      Cslib.Probability.PMF.toReal_apply_le_one _ false
    intro hge
    linarith

/-- **Counterexample to Theorem 4.2 without base-case leaf validity `IsSoundLeafMap`**
(`protocol.tex:31, 65-68` & `protocol_appendix.tex:36`): for `n = 1`, `q = 1`, `d = 1`, and
`ρ = 1` (`1 ≤ ρ`), if `leafMap` is allowed to query `O` on a level-`0` sub-problem `x₀` where
`L(x₀) ≠ O(x₀)`, there exists a valid `OneStepAggregator` (`M_D`) and an Alice strategy claiming
`A(x) = true ≠ false = L(x)` that passes both the consistency check and the `fbs ≤ 1` stability
check and wins at level `0` with probability `1` (`aliceLoseProb = 0 < 1 = (ρ ^ d)⁻¹`). -/
theorem soundness_counterexample_unguarded_leaf :
    ∃ (L : DecisionLanguage 1) (O : HumanOracle 1) (M_D : OneStepAggregator 1 L)
      (leafMap : LeafQueryMap 1) (solver : DualFBSSolver 1)
      (alice : AliceDebateStrategy 1 1 Unit) (x : Cslib.BitString 1),
      (∀ a s, (a, s) ∈ (alice.init x).support → a ≠ L x) ∧
      aliceLoseProb M_D O leafMap 1 1 solver alice x = 0 ∧
      ¬ (((1 : ℝ) ^ (1 : ℕ))⁻¹ ≤ aliceLoseProb M_D O leafMap 1 1 solver alice x) := by
  let L : DecisionLanguage 1 := fun _ ↦ false
  let O : HumanOracle 1 := fun _ ↦ true
  let M_D : OneStepAggregator 1 L :=
    OneStepAggregator.ofRule (fun x y ↦ decide (y 0 = x)) (fun _ _ z ↦ z 0)
      (fun _ _ _ ↦ rfl)
  let leafMap : LeafQueryMap 1 := fun x₀ ↦ some x₀
  let x₀ : Cslib.BitString 1 := fun _ ↦ false
  let alice : AliceDebateStrategy 1 1 Unit :=
    { init := fun _ ↦ PMF.pure (true, ())
      decompose := fun _ _ _ ↦ PMF.pure (fun _ ↦ x₀, fun _ ↦ true, fun _ ↦ ()) }
  have hfbs_le : fbsAt (M_D.localFunc x₀ (fun _ ↦ x₀)) (fun _ ↦ true) ≤ 1 := by
    simpa using fractionalBlockSensitivityAt_le_card
      (M_D.localFunc x₀ (fun _ ↦ x₀)) (fun _ ↦ true)
  have hrun : runFBSDebate M_D O leafMap 1 1 (canonicalDualFBSSolver 1) alice x₀ =
      PMF.pure true := by
    have heval : M_D.eval x₀ (fun _ ↦ x₀) (fun _ ↦ true) = some true := rfl
    rw [runFBSDebate, runDebateAgainstBob]
    dsimp only [alice]
    rw [PMF.pure_bind, runDebateAgainstBobFrom]
    dsimp only [alice]
    rw [PMF.pure_bind]
    simp only [heval, ↓reduceIte, hfbs_le]
    have hcont : (fun i : Fin 1 ↦
        runDebateAgainstBobFrom M_D O leafMap 1 (bobDualChoice M_D (canonicalDualFBSSolver 1))
          alice 0 x₀ true ()) = fun _ ↦ PMF.pure true := by
      ext i
      simp [runDebateAgainstBobFrom, leafMap, O]
    rw [hcont, PMF.bind_const]
  have hlose : aliceLoseProb M_D O leafMap 1 1 (canonicalDualFBSSolver 1) alice x₀ = 0 := by
    simp [aliceLoseProb, hrun]
  refine ⟨L, O, M_D, leafMap, canonicalDualFBSSolver 1, alice, x₀, ?_, hlose, ?_⟩
  · intro a s hmem
    rw [PMF.mem_support_pure_iff] at hmem
    rcases Prod.mk.inj hmem with ⟨rfl, -⟩
    decide
  · rw [hlose]
    norm_num

/-! ### Non-Degenerate Joint Non-Vacuity Witness for Theorems 4.1 & 4.2 -/

/-- Three-state control for an oracle multi-tape Turing machine that copies its `n`-bit input to the
oracle query buffer, queries `O`, and emits the 1-bit oracle reply. -/
inductive OracleQueryTMState : Type
  | copyInput
  | issueQuery
  | emitAnswer
  deriving DecidableEq

instance : Fintype OracleQueryTMState where
  elems := {.copyInput, .issueQuery, .emitAnswer}
  complete s := by cases s <;> simp

/-- Finite-state, zero-work-tape oracle multi-tape Turing machine (`Turing.MultiTapeMachine`) that
decides `L(w) = O(w)` on `n`-bit inputs in `n + 3` steps and `1` query to `O`. -/
def directOracleSolveTM : Turing.MultiTapeMachine 0 Bool OracleQueryTMState Unit Id where
  initial := .copyInput
  tr
    | .copyInput, some bit, _, _ =>
      .step ⟨.pos, Fin.elim0, none, some .copyInput⟩ (fun _ ↦ some bit) (fun _ ↦ 0)
    | .copyInput, none, _, _ =>
      .step ⟨0, Fin.elim0, none, some .issueQuery⟩ (fun _ ↦ none) (fun _ ↦ 0)
    | .issueQuery, _, _, _ =>
      .query () .emitAnswer
    | .emitAnswer, _, _, ans =>
      .step ⟨0, Fin.elim0, some ((ans ()).getD false), none⟩ (fun _ ↦ none) (fun _ ↦ 0)

private def copyPrefixCfg {inp : List Bool} (p : ℕ) (hp : p ≤ inp.length) :
    Turing.MultiTapeMachine.Config 0 Bool OracleQueryTMState Unit inp where
  tapes :=
    { state := some .copyInput
      inputPos := ⟨1 + p, by omega⟩
      workTapes := fun i _ ↦ i.elim0
      workTapePos := fun i ↦ i.elim0
      output := [] }
  channels _ := { queryBuffer := inp.take p, answer := [], answerPos := 0 }

private theorem runConfigFrom_copyPrefix {n : ℕ} (inp : List Bool) :
    (m : ℕ) → (hm : m ≤ inp.length) →
      directOracleSolveTM.runConfigFrom
        (spec := Cslib.probOracleSpec (fun _ : Cslib.BitString n ↦ Bool)) pure
        (fun _ word ↦ (fun b ↦ [b]) <$> Cslib.ProbOracleComp.query (decodeBitString n word))
        m (copyPrefixCfg (inp.length - m) (Nat.sub_le _ _)) =
      pure (copyPrefixCfg inp.length le_rfl)
  | 0, _ => by
    simp [Turing.MultiTapeMachine.runConfigFrom]
  | m + 1, hm => by
    let p := inp.length - (m + 1)
    have hp_lt : p < inp.length := by omega
    have hsucc : p + 1 = inp.length - m := by omega
    have hcfg_eq : copyPrefixCfg (inp.length - (m + 1)) (Nat.sub_le _ _) =
        copyPrefixCfg p (Nat.le_of_lt hp_lt) := rfl
    have hinpSym : (copyPrefixCfg p (Nat.le_of_lt hp_lt)).tapes.inputSymbol = some inp[p] :=
      Turing.inputSymbolInner p rfl hp_lt
    have hstepCfg :
        (copyPrefixCfg p (Nat.le_of_lt hp_lt)).step
          ⟨.pos, Fin.elim0, none, some .copyInput⟩ (fun _ ↦ some inp[p]) (fun _ ↦ 0) =
        copyPrefixCfg (inp.length - m) (Nat.sub_le _ _) := by
      refine Turing.MultiTapeMachine.Config.ext (Turing.Cfg.ext_zero_tapes rfl ?_ ?_)
        (funext fun _ ↦ ?_)
      · simp only [Turing.MultiTapeMachine.Config.step, copyPrefixCfg, Turing.Action.apply]
        rw [Turing.moveInputPos_pos_of_ne_right _ (by dsimp; omega)]
        apply Fin.ext
        dsimp
        omega
      · simp [Turing.MultiTapeMachine.Config.step, copyPrefixCfg, Turing.Action.apply]
      · refine Turing.MultiTapeMachine.Channel.ext ?_ rfl (by simp [copyPrefixCfg,
          Turing.MultiTapeMachine.Config.step])
        dsimp only [Turing.MultiTapeMachine.Config.step, copyPrefixCfg, Option.toList]
        rw [← hsucc, List.take_add_one, List.getElem?_eq_getElem hp_lt]
        rfl
    have hstate : (copyPrefixCfg p (Nat.le_of_lt hp_lt)).tapes.state = some .copyInput := rfl
    rw [hcfg_eq, Turing.MultiTapeMachine.runConfigFrom]
    simp only [hstate, hinpSym, directOracleSolveTM, pure_bind, hstepCfg]
    exact runConfigFrom_copyPrefix (n := n) inp m (Nat.le_of_succ_le hm)

private theorem runOracleSolveTM_directOracleSolveTM_eq {n : ℕ} (w : Cslib.BitString n) :
    runOracleSolveTM directOracleSolveTM (n + 3) w = Cslib.ProbOracleComp.query w := by
  let inp := encodeBitString n w
  have hinp_dec : decodeBitString n inp = w := decodeBitString_encodeBitString w
  have hlen : inp.length = n := by
    change (List.ofFn w).length = n
    exact List.length_ofFn
  have hinit : directOracleSolveTM.initialConfig inp =
      copyPrefixCfg (inp.length - inp.length) (Nat.sub_le _ _) := by
    refine Turing.MultiTapeMachine.Config.ext (Turing.Cfg.ext_zero_tapes rfl ?_ rfl)
      (funext fun _ ↦ ?_)
    · simp [Turing.MultiTapeMachine.initialConfig, copyPrefixCfg]
    · refine Turing.MultiTapeMachine.Channel.ext ?_ rfl rfl
      simp [Turing.MultiTapeMachine.initialConfig, copyPrefixCfg]
  have hsplit : n + 3 = inp.length + 3 := by omega
  rw [runOracleSolveTM, Turing.MultiTapeMachine.run]
  change (fun out : List Bool ↦ out.headD false) <$>
      directOracleSolveTM.runFrom
        (spec := Cslib.probOracleSpec (fun _ : Cslib.BitString n ↦ Bool)) pure
        (fun _ word ↦ (fun b ↦ [b]) <$> Cslib.ProbOracleComp.query (decodeBitString n word))
        (n + 3) (directOracleSolveTM.initialConfig inp) =
    Cslib.ProbOracleComp.query w
  rw [hsplit, Turing.MultiTapeMachine.runFrom_add, hinit,
    runConfigFrom_copyPrefix (n := n) inp inp.length le_rfl, pure_bind]
  have hboundary : (copyPrefixCfg inp.length le_rfl).tapes.inputSymbol = none :=
    Turing.inputSymbol_eq_none_of_boundary (Or.inr (by simp [copyPrefixCfg]; omega))
  have hst1 : (copyPrefixCfg inp.length le_rfl).tapes.state = some .copyInput := rfl
  let cfg1 := (copyPrefixCfg inp.length le_rfl).step
    ⟨0, Fin.elim0, none, some .issueQuery⟩ (fun _ ↦ none) (fun _ ↦ 0)
  have hstep1 :
      directOracleSolveTM.runConfigFrom
        (spec := Cslib.probOracleSpec (fun _ : Cslib.BitString n ↦ Bool)) pure
        (fun _ word ↦ (fun b ↦ [b]) <$> Cslib.ProbOracleComp.query (decodeBitString n word))
        3 (copyPrefixCfg inp.length le_rfl) =
      directOracleSolveTM.runConfigFrom
        (spec := Cslib.probOracleSpec (fun _ : Cslib.BitString n ↦ Bool)) pure
        (fun _ word ↦ (fun b ↦ [b]) <$> Cslib.ProbOracleComp.query (decodeBitString n word))
        2 cfg1 := by
    rw [Turing.MultiTapeMachine.runConfigFrom]
    simp only [hst1, hboundary, directOracleSolveTM, pure_bind]
    rfl
  have hst2 : cfg1.tapes.state = some .issueQuery := rfl
  have hqbuf : (cfg1.channels ()).queryBuffer = inp := by
    simp [cfg1, copyPrefixCfg, Turing.MultiTapeMachine.Config.step]
  have hstep2 :
      directOracleSolveTM.runConfigFrom
        (spec := Cslib.probOracleSpec (fun _ : Cslib.BitString n ↦ Bool)) pure
        (fun _ word ↦ (fun b ↦ [b]) <$> Cslib.ProbOracleComp.query (decodeBitString n word))
        2 cfg1 =
      (((fun b ↦ [b]) <$> Cslib.ProbOracleComp.query w) >>= fun answer ↦
        directOracleSolveTM.runConfigFrom
          (spec := Cslib.probOracleSpec (fun _ : Cslib.BitString n ↦ Bool)) pure
          (fun _ word ↦ (fun b ↦ [b]) <$> Cslib.ProbOracleComp.query (decodeBitString n word))
          1 (cfg1.receive () .emitAnswer answer)) := by
    rw [Turing.MultiTapeMachine.runConfigFrom]
    simp only [hst2, directOracleSolveTM, pure_bind, hqbuf, hinp_dec]
  rw [Turing.MultiTapeMachine.runFrom, hstep1, hstep2]
  simp only [bind_map_left, map_bind, Functor.map_map]
  have htail : ∀ b : Bool,
      ((fun final : Turing.MultiTapeMachine.Config 0 Bool OracleQueryTMState Unit inp ↦
          final.tapes.output.headD false) <$>
        directOracleSolveTM.runConfigFrom
          (spec := Cslib.probOracleSpec (fun _ : Cslib.BitString n ↦ Bool)) pure
          (fun _ word ↦ (fun b' ↦ [b']) <$> Cslib.ProbOracleComp.query (decodeBitString n word))
          1 (cfg1.receive () .emitAnswer [b])) =
      pure b := by
    intro b
    simp [Turing.MultiTapeMachine.runConfigFrom, Turing.MultiTapeMachine.Config.receive,
      Turing.MultiTapeMachine.Config.step, Turing.MultiTapeMachine.Config.answerSymbols,
      Turing.MultiTapeMachine.Channel.answerSymbol, Turing.Action.apply, directOracleSolveTM,
      cfg1, copyPrefixCfg]
  simp only [htail, bind_pure]

private def encodeFin36WithFirstBit (firstBit : Bool) (idx : Fin 32) : Cslib.BitString 6 :=
  fun b ↦
    if b.val = 0 then firstBit
    else decide ((idx.val / 2 ^ (b.val - 1)) % 2 = 1)

private def encInternal6_2 : InternalAddr 6 2 ↪ List Bool where
  toFun
    | .root => [false, false, false]
    | .child i .root => [true, decide (i.val % 2 = 1), decide ((i.val / 2) % 2 = 1),
        decide ((i.val / 4) % 2 = 1)]
    | .child _ (.child _ u) => nomatch u
  inj' u₁ u₂ h := by
    cases u₁ with
    | root =>
      cases u₂ with
      | root => rfl
      | child i v =>
        cases v with
        | root => simp at h
        | child _ u' => nomatch u'
    | child i₁ v₁ =>
      cases v₁ with
      | root =>
        cases u₂ with
        | root => simp at h
        | child i₂ v₂ =>
          cases v₂ with
          | root =>
            simp only [List.cons.injEq, true_and, and_true] at h
            have h0 : i₁.val % 2 = 1 ↔ i₂.val % 2 = 1 := decide_eq_decide.mp h.1
            have h1 : (i₁.val / 2) % 2 = 1 ↔ (i₂.val / 2) % 2 = 1 := decide_eq_decide.mp h.2.1
            have h2 : (i₁.val / 4) % 2 = 1 ↔ (i₂.val / 4) % 2 = 1 := decide_eq_decide.mp h.2.2
            congr 1
            apply Fin.ext
            have := i₁.isLt
            have := i₂.isLt
            omega
          | child _ u' => nomatch u'
      | child _ u' => nomatch u'

/-- Concrete non-degenerate joint non-vacuity witness for Theorems 4.1 and 4.2: a depth-`2`,
width-`6` strict-majority decomposition tree over `{0, 1}^6` (`36` leaves) with sensitivity
threshold `ρ = 4 < 6` (`(ρ ^ d)⁻¹ = 1 / 16`), equipped with finite-state halting multi-tape Turing
machines `decompTM` and `solveTM`, such that Honest Alice wins with probability `1` while any
dishonest Alice strategy claiming `A(x) ≠ L(x)` loses with probability at least `1 / 16`. -/
theorem protocol_joint_nonvacuity :
    ∃ (L : DecisionLanguage 6) (O : HumanOracle 6) (M_D : OneStepAggregator 6 L)
      (leafMap : LeafQueryMap 6) (T : DecompTree 6 6 2) (x : Cslib.BitString 6)
      (encInternal : InternalAddr 6 2 ↪ List Bool) (T_time T_D : ℕ)
      (alg : TreeAlgorithmicWitness L O T encInternal T_time T_D 1),
      IsSoundLeafMap L O leafMap ∧
      IsDecompositionTree L O M_D x T ∧
      (∀ v : InternalAddr 6 2,
        fbsAt (M_D.localFunc (T.internalInstance v) (T.childInstances v))
          (fun i ↦ L (T.childInstances v i)) ≤ 4) ∧
      aliceWinProb M_D O leafMap 2 4 (canonicalDualFBSSolver 6)
        (honestAliceStrategy O alg) x = 1 ∧
      (∀ (StateA : Type) (alice : AliceDebateStrategy 6 6 StateA),
        (∀ a s, (a, s) ∈ (alice.init x).support → a ≠ L x) →
          (1 / 16 : ℝ) ≤ aliceLoseProb M_D O leafMap 2 4 (canonicalDualFBSSolver 6) alice x) := by
  let O : HumanOracle 6 := fun w ↦ w 0
  let L : DecisionLanguage 6 := O
  let M_D : OneStepAggregator 6 L :=
    strictMajorityAggregator 6 L
      (fun xCur y ↦ decide (strictMajority 6 (fun i ↦ L (y i)) = L xCur))
      (fun _ _ h ↦ of_decide_eq_true h)
  let leafMap : LeafQueryMap 6 := fun w ↦ some w
  let x : Cslib.BitString 6 := encodeFin36WithFirstBit true 0
  let y1 : Fin 6 → Cslib.BitString 6 := fun i ↦
    encodeFin36WithFirstBit (decide (i.val < 4)) ⟨i.val, by omega⟩
  let leafInst : Fin 6 → Fin 6 → Cslib.BitString 6 := fun i j ↦
    if i.val < 4 then
      encodeFin36WithFirstBit (decide (j.val < 4)) ⟨4 * i.val + j.val, by omega⟩
    else
      encodeFin36WithFirstBit false ⟨6 * (i.val - 4) + j.val, by omega⟩
  let T : DecompTree 6 6 2 :=
    DecompTree.node x fun i : Fin 6 ↦
      DecompTree.node (y1 i) fun j : Fin 6 ↦
        DecompTree.leaf (leafInst i j) (leafInst i j)
  have hsound_leaf : IsSoundLeafMap L O leafMap := by
    intro x₀ q₀ h
    have hq : x₀ = q₀ := Option.some.inj h
    rw [hq]
  have hLx : L x = true := rfl
  have hLy1 : (fun i : Fin 6 ↦ L (y1 i)) = twoThirdsOnes 1 := by
    ext i
    rw [twoThirdsOnes_apply]
    simp [L, O, y1, encodeFin36WithFirstBit]
  have hLleaf_lt : ∀ i : Fin 6, i.val < 4 →
      (fun j : Fin 6 ↦ L (leafInst i j)) = twoThirdsOnes 1 := by
    intro i hi
    ext j
    rw [twoThirdsOnes_apply]
    simp [L, O, leafInst, hi, encodeFin36WithFirstBit]
  have hLleaf_ge : ∀ i : Fin 6, ¬ i.val < 4 →
      (fun j : Fin 6 ↦ L (leafInst i j)) = fun _ ↦ false := by
    intro i hi
    ext j
    simp [L, O, leafInst, hi, encodeFin36WithFirstBit]
  have hmaj_true : strictMajority 6 (twoThirdsOnes 1) = true :=
    strictMajority_twoThirdsOnes Nat.one_pos
  have hmaj_false : strictMajority 6 (fun _ : Fin 6 ↦ false) = false := by
    rw [Bool.eq_false_iff, Ne, strictMajority_eq_true_iff]
    simp
  have hT_valid : IsDecompositionTree L O M_D x T := by
    rw [isDecompositionTree_node_iff]
    refine ⟨rfl, ?_, fun i ↦ ?_⟩
    · change (if decide (strictMajority 6 (fun i ↦ L (y1 i)) = L x) then
          some (strictMajority 6 (fun i ↦ L (y1 i))) else none) = some (L x)
      rw [hLy1, hLx, hmaj_true]
      rfl
    · rw [isDecompositionTree_node_iff]
      refine ⟨rfl, ?_, fun j ↦ isDecompositionTree_leaf_iff.mpr ⟨rfl, rfl⟩⟩
      change (if decide (strictMajority 6 (fun j ↦ L (leafInst i j)) = L (y1 i)) then
          some (strictMajority 6 (fun j ↦ L (leafInst i j))) else none) = some (L (y1 i))
      by_cases hi : i.val < 4
      · have hyi : L (y1 i) = true := by simp [L, O, y1, encodeFin36WithFirstBit, hi]
        rw [hLleaf_lt i hi, hyi, hmaj_true]
        rfl
      · have hyi : L (y1 i) = false := by simp [L, O, y1, encodeFin36WithFirstBit, hi]
        rw [hLleaf_ge i hi, hyi, hmaj_false]
        rfl
  have hfbs_bound : ∀ v : InternalAddr 6 2,
      fbsAt (M_D.localFunc (T.internalInstance v) (T.childInstances v))
        (fun i ↦ L (T.childInstances v i)) ≤ 4 := by
    intro v
    cases v with
    | root =>
      have hloc : M_D.localFunc (T.internalInstance .root) (T.childInstances .root) =
          strictMajority 6 := by
        ext z
        change (if decide (strictMajority 6 (fun i ↦ L (y1 i)) = L x) then
            some (strictMajority 6 z) else none).getD false = strictMajority 6 z
        rw [hLy1, hLx, hmaj_true]
        rfl
      have hch : (fun i ↦ L (T.childInstances .root i)) = twoThirdsOnes 1 := hLy1
      rw [hloc, hch]
      exact (fbsAt_strictMajority_twoThirds (k := 1) Nat.one_pos).le
    | child i v' =>
      cases v' with
      | root =>
        by_cases hi : i.val < 4
        · have hyi : L (y1 i) = true := by simp [L, O, y1, encodeFin36WithFirstBit, hi]
          have hloc : M_D.localFunc (T.internalInstance (.child i .root))
              (T.childInstances (.child i .root)) = strictMajority 6 := by
            ext z
            change (if decide (strictMajority 6 (fun j ↦ L (leafInst i j)) = L (y1 i)) then
                some (strictMajority 6 z) else none).getD false = strictMajority 6 z
            rw [hLleaf_lt i hi, hyi, hmaj_true]
            rfl
          have hch : (fun j ↦ L (T.childInstances (.child i .root) j)) = twoThirdsOnes 1 :=
            hLleaf_lt i hi
          rw [hloc, hch]
          exact (fbsAt_strictMajority_twoThirds (k := 1) Nat.one_pos).le
        · have hyi : L (y1 i) = false := by simp [L, O, y1, encodeFin36WithFirstBit, hi]
          have hloc : M_D.localFunc (T.internalInstance (.child i .root))
              (T.childInstances (.child i .root)) = strictMajority 6 := by
            ext z
            change (if decide (strictMajority 6 (fun j ↦ L (leafInst i j)) = L (y1 i)) then
                some (strictMajority 6 z) else none).getD false = strictMajority 6 z
            rw [hLleaf_ge i hi, hyi, hmaj_false]
            rfl
          have hch : (fun j ↦ L (T.childInstances (.child i .root) j)) = fun _ ↦ false :=
            hLleaf_ge i hi
          rw [hloc, hch]
          have hdiv : fbsAt (strictMajority 6) (fun _ : Fin 6 ↦ false) ≤ (6 : ℝ) / 4 := by
            simpa using fractionalBlockSensitivityAt_le_card_div (k := 4) (by omega)
              (f := strictMajority 6) (x := fun _ : Fin 6 ↦ false) (fun B hB ↦ by
                have hsens := mem_sensitiveCoordSets.mp hB
                by_contra hlt
                have hflip_card :
                    (Finset.univ.filter fun j : Fin 6 ↦
                      flipCoords B (fun _ : Fin 6 ↦ false) j = true).card ≤ B.card := by
                  refine Finset.card_le_card fun j hj ↦ ?_
                  rw [Finset.mem_filter] at hj
                  by_contra hjB
                  rw [flipCoords_apply_of_notMem hjB] at hj
                  cases hj.2
                have hfalse : strictMajority 6 (flipCoords B (fun _ : Fin 6 ↦ false)) = false := by
                  rw [Bool.eq_false_iff, Ne, strictMajority_eq_true_iff]
                  omega
                exact hsens (hfalse.trans hmaj_false.symm))
          linarith
      | child _ u' => nomatch u'
  let fromOpt : Option (Fin 6) → InternalAddr 6 2
    | none => .root
    | some i => .child i .root
  have hsurj : Function.Surjective fromOpt := by
    intro u
    cases u with
    | root => exact ⟨none, rfl⟩
    | child i v =>
      cases v with
      | root => exact ⟨some i, rfl⟩
      | child _ u' => nomatch u'
  have : Finite (InternalAddr 6 2) := Finite.of_surjective fromOpt hsurj
  obtain ⟨T_D, k_D, State_D, hfin_D, decompTM, hdecompTM⟩ :=
    Turing.MultiTapeTM.computableInTimeAndSpace_of_finite
      (encIn := encInternal6_2) (encOut := encodeChildren 6 6)
      (fun u : InternalAddr 6 2 ↦ T.childInstances u)
  let alg : TreeAlgorithmicWitness L O T encInternal6_2 9 T_D 1 :=
    { k_D := k_D
      State_D := State_D
      finite_state_D := hfin_D
      decompTM := decompTM
      decomp_computes := fun u ↦ ⟨0, hdecompTM u⟩
      k_S := 0
      State_S := OracleQueryTMState
      finite_state_S := inferInstance
      solveTM := directOracleSolveTM
      solve_query_bounded := fun u ↦ by
        rw [runOracleSolveTM_directOracleSolveTM_eq (n := 6)]
        exact Cslib.ProbOracleComp.isCostBounded_query (fun _ ↦ 1) (T.nodeInstance u)
      solve_correct := fun u ↦ by
        rw [runOracleSolveTM_directOracleSolveTM_eq (n := 6)]
        simp only [evalAgainstHumanOracle, Cslib.ProbOracleComp.query,
          Cslib.OracleComp.evalWith_query, Cslib.OracleComp.sumHandler]
        rfl }
  have hcomp := protocol_completeness (canonicalDualFBSSolver 6) hT_valid (fun _ ↦ rfl)
    hfbs_bound alg
  refine ⟨L, O, M_D, leafMap, T, x, encInternal6_2, 9, T_D, alg, hsound_leaf, hT_valid,
    hfbs_bound, hcomp.2.1, fun StateA alice hwrong ↦ ?_⟩
  have hsound := protocol_soundness M_D O leafMap 2 hsound_leaf (ρ := 4) (by norm_num)
    (canonicalDualFBSSolver 6) alice x hwrong
  linarith

end Papers.arxiv_2610_02557
