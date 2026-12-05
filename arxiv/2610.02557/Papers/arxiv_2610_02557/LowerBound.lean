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

public import PaperLib.Computability.QueryComplexity.AdaptiveOracleDistinguishing
public import Papers.arxiv_2610_02557.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Instance-Wise Adaptive Query Lower Bound (`arXiv:2610.02557`, Section 5 & Appendix B)

This module formalizes Section 5 and Appendix B of *"How to Have a Sensitive Debate: An
Instance-Optimal Protocol for AI Debate"* (`arXiv:2610.02557`) by Jiawei Li, Zhiyang Xun, Lijie
Chen, and Jonah Brown-Cohen under standard Lean axioms.

Given a fixed depth-`d`, width-`q` visible decomposition tree `T` with pairwise-distinct leaf
queries (`Function.Injective T.leafQuery`), a reference human-judgment oracle `O_Y`, and an
`m`-query randomized adaptive checker `V` that receives the full visible tree `T`, makes at most
`m` adaptive black-box queries to the oracle, and communicates arbitrarily with a fixed (possibly
stateful and randomized) Alice strategy, we prove that if every internal aggregator has fractional
block sensitivity at least `ρ ≥ 1` at the child values induced by `O_Y`, then there exists an
alternative oracle `O_N` flipping the bottom-up root value of `T` such that `V`'s distinguishing
advantage is at most `min 1 (m * (ρ ^ d)⁻¹)`.

## Main definitions

* `Papers.«arxiv-2610.02557».localAggregator`, `Papers.«arxiv-2610.02557».treeRootVal`,
  `Papers.«arxiv-2610.02557».treeNodeVal`, `Papers.«arxiv-2610.02557».inducedChildValues`:
  local node aggregator `φ_u(z) = M_D(x̂_u, y_u, z)` and bottom-up evaluation `val_O(u)`
  (Section 5).
* `Papers.«arxiv-2610.02557».leafQuerySet`, `Papers.«arxiv-2610.02557».collapsedFunction`,
  `Papers.«arxiv-2610.02557».referenceAssignment`, `Papers.«arxiv-2610.02557».treeFBS`:
  leaf query set `Q(T)`, collapsed Boolean function `F_T : {0, 1}^{Q(T)} → {0, 1}`, reference
  assignment `α`, and global fractional block sensitivity `ρ_T = fbs_α(F_T)` (Appendix B).
* `Papers.«arxiv-2610.02557».CheckerInteraction`,
  `Papers.«arxiv-2610.02557».AliceCheckerStrategy`,
  `Papers.«arxiv-2610.02557».AdaptiveChecker`,
  `Papers.«arxiv-2610.02557».checkerAcceptProb`: interactive `m`-query randomized adaptive checker
  communicating arbitrarily with a fixed Alice strategy.

## Main results

* `Papers.«arxiv-2610.02557».exists_light_sensitive_block`: Lemma B.1 (a light sensitive block
  under any coordinate distribution).
* `Papers.«arxiv-2610.02557».collapsed_query_lower_bound`: Theorem B.2 (collapsed-function
  distinguishing lower bound `min 1 (m / ρ_T)`).
* `Papers.«arxiv-2610.02557».independent_leaf_composition`: Lemma B.3 (independent-leaf tree
  composition `ρ_T ≥ ρ ^ d`).
* `Papers.«arxiv-2610.02557».adaptive_query_lower_bound`: Theorem 5.1 (instance-wise `m`-query
  adaptive checker lower bound `min 1 (m * (ρ ^ d)⁻¹)`).
* `Papers.«arxiv-2610.02557».adaptive_query_count_lower_bound`: Section 5 / Appendix B corollary
  (`(1 - 2 * ε) * ρ ^ d ≤ m` for `(1 - ε)`-accurate checkers with `ε < 1 / 2`).
* `Papers.«arxiv-2610.02557».lower_bound_joint_nonvacuity`: concrete non-degenerate depth-`2`,
  width-`3`, `9`-leaf instantiation witnessing joint satisfiability of Theorem 5.1.

## References

* Jiawei Li, Zhiyang Xun, Lijie Chen, and Jonah Brown-Cohen, *How to Have a Sensitive Debate: An
  Instance-Optimal Protocol for AI Debate*, `arXiv:2610.02557` (2026).
-/

public section

namespace Papers.arxiv_2610_02557

open PaperLib
open PaperLib.QueryComplexity
open scoped BigOperators

/-! ### Section 5: Bottom-Up Tree Evaluation and Local Aggregators -/

/-- Local Boolean aggregator `φ_u(z) = M_D(x̂_u, y_u, z)` at an internal node `u` of `T`
(`lower_bound.tex:10`). -/
def localAggregator {n q d : ℕ} {L : DecisionLanguage n} (M_D : OneStepAggregator q L)
    (T : DecompTree n q d) (u : InternalAddr q d) (z : Fin q → Bool) : Bool :=
  M_D.localFunc (T.internalInstance u) (T.childInstances u) z

/-- When `M_D` accepts `(x̂_u, y_u)`, `M_D.eval` at `u` equals `some (localAggregator M_D T u z)`.
-/
theorem eval_eq_some_localAggregator_of_accepts {n q d : ℕ} {L : DecisionLanguage n}
    {M_D : OneStepAggregator q L} {T : DecompTree n q d} {u : InternalAddr q d}
    (hacc : M_D.Accepts (T.internalInstance u) (T.childInstances u)) (z : Fin q → Bool) :
    M_D.eval (T.internalInstance u) (T.childInstances u) z = some (localAggregator M_D T u z) :=
  M_D.eval_eq_some_localFunc_of_accepts hacc z

/-- Bottom-up root value `val_O(root)` of a visible decomposition tree `T` under oracle `O`
(`lower_bound.tex:13-20`). -/
def treeRootVal {n q : ℕ} {L : DecisionLanguage n} (M_D : OneStepAggregator q L)
    (O : HumanOracle n) : {d : ℕ} → DecompTree n q d → Bool
  | 0, .leaf _ q_u => O q_u
  | _ + 1, .node inst children =>
    M_D.localFunc inst (fun i ↦ (children i).rootInstance)
      (fun i ↦ treeRootVal M_D O (children i))

/-- Bottom-up node value `val_O(u)` at an arbitrary node `u : NodeAddr q d` of `T` under oracle `O`
(`lower_bound.tex:13-19`). -/
def treeNodeVal {n q : ℕ} {L : DecisionLanguage n} (M_D : OneStepAggregator q L)
    (O : HumanOracle n) : {d : ℕ} → DecompTree n q d → NodeAddr q d → Bool
  | 0, .leaf _ q_u, .leaf => O q_u
  | _ + 1, T, .root => treeRootVal M_D O T
  | _ + 1, .node _ children, .child i u => treeNodeVal M_D O (children i) u

/-- At any leaf `ℓ : LeafAddr q d`, `val_O(ℓ) = O(q_ℓ)` (`lower_bound.tex:16`). -/
@[simp]
theorem treeNodeVal_leaf {n q : ℕ} {L : DecisionLanguage n} (M_D : OneStepAggregator q L)
    (O : HumanOracle n) : {d : ℕ} → (T : DecompTree n q d) → (ℓ : LeafAddr q d) →
    treeNodeVal M_D O T (LeafAddr.toNode ℓ) = O (T.leafQuery ℓ)
  | 0, .leaf _ _, _ => rfl
  | _ + 1, .node _ children, ℓ => treeNodeVal_leaf M_D O (children (ℓ 0)) (Fin.tail ℓ)

/-- Vector `z^u ∈ {0, 1}^q` of child values induced by `O` at internal node `u`
(`lower_bound.tex:38`). -/
def inducedChildValues {n q d : ℕ} {L : DecisionLanguage n} (M_D : OneStepAggregator q L)
    (O : HumanOracle n) (T : DecompTree n q d) (u : InternalAddr q d) : Fin q → Bool :=
  fun i ↦ treeNodeVal M_D O T (u.childNode i)

/-- At the root of `DecompTree.node inst children`, `inducedChildValues` gives the vector of child
subtree root values `treeRootVal M_D O (children i)`. -/
@[simp]
theorem inducedChildValues_root {n q d : ℕ} {L : DecisionLanguage n}
    (M_D : OneStepAggregator q L) (O : HumanOracle n) (inst : Cslib.BitString n)
    (children : Fin q → DecompTree n q d) (i : Fin q) :
    inducedChildValues M_D O (DecompTree.node inst children) .root i =
      treeRootVal M_D O (children i) := by
  cases d with
  | zero =>
    rcases h : children i with ⟨inst', q'⟩
    simp [inducedChildValues, InternalAddr.childNode_root_one, treeNodeVal, treeRootVal, h]
  | succ d' =>
    rcases h : children i with ⟨inst', ch'⟩
    simp [inducedChildValues, InternalAddr.childNode_root_succ, treeNodeVal, treeRootVal, h]

/-- At any internal node `u : InternalAddr q d`, `val_O(u) = φ_u(val_O(u_1), ..., val_O(u_q))`
(`lower_bound.tex:17`). -/
theorem treeNodeVal_internal {n q : ℕ} {L : DecisionLanguage n} (M_D : OneStepAggregator q L)
    (O : HumanOracle n) : {d : ℕ} → (T : DecompTree n q d) → (u : InternalAddr q d) →
    treeNodeVal M_D O T u.toNode = localAggregator M_D T u (inducedChildValues M_D O T u)
  | _ + 1, .node inst children, .root => by
    change M_D.localFunc inst (fun i ↦ (children i).rootInstance)
        (fun i ↦ treeRootVal M_D O (children i)) =
      M_D.localFunc inst (fun i ↦ (children i).rootInstance)
        (inducedChildValues M_D O (DecompTree.node inst children) .root)
    apply congrArg (M_D.localFunc inst (fun i ↦ (children i).rootInstance))
    funext i
    exact (inducedChildValues_root M_D O inst children i).symm
  | _ + 2, .node inst children, .child j u => by
    have ih := treeNodeVal_internal M_D O (children j) u
    have hind : inducedChildValues M_D O (DecompTree.node inst children) (.child j u) =
        inducedChildValues M_D O (children j) u := by
      cases u <;> rfl
    rw [hind]
    exact ih

/-- If `T` is a valid decomposition tree for `x` with respect to `L`, `O`, and `M_D` (Definition
3.2), then bottom-up evaluation `treeRootVal M_D O T` equals `L x`. -/
theorem treeRootVal_eq_of_isDecompositionTree {n q : ℕ} {L : DecisionLanguage n}
    {O : HumanOracle n} {M_D : OneStepAggregator q L} :
    {d : ℕ} → {x : Cslib.BitString n} → {T : DecompTree n q d} →
      IsDecompositionTree L O M_D x T → treeRootVal M_D O T = L x
  | 0, _, .leaf inst q₀, hT => by
    obtain ⟨rfl, hleaf⟩ := isDecompositionTree_leaf_iff.mp hT
    exact hleaf.symm
  | _ + 1, _, .node inst children, hT => by
    obtain ⟨rfl, hroot, hchildren⟩ := isDecompositionTree_node_iff.mp hT
    simp only [treeRootVal]
    have hchild_eq : (fun i ↦ treeRootVal M_D O (children i)) =
        fun i ↦ L ((children i).rootInstance) := by
      ext i
      exact treeRootVal_eq_of_isDecompositionTree (hchildren i)
    rw [hchild_eq]
    exact M_D.localFunc_eq_of_eval_eq_some hroot

/-! ### Appendix B: Collapsed Tree Function `F_T` and Global Sensitivity `ρ_T` -/

/-- Set `Q(T) = {q_ℓ : ℓ ∈ LeafAddr q d}` of leaf-query strings of `T`
(`lower_bound_appendix.tex:13-16`). -/
def leafQuerySet {n q d : ℕ} (T : DecompTree n q d) : Finset (Cslib.BitString n) :=
  Finset.univ.image T.leafQuery

/-- Membership in `leafQuerySet T` iff the string is `T.leafQuery ℓ` for some leaf `ℓ`. -/
@[simp]
theorem mem_leafQuerySet {n q d : ℕ} {T : DecompTree n q d} {s : Cslib.BitString n} :
    s ∈ leafQuerySet T ↔ ∃ ℓ : LeafAddr q d, T.leafQuery ℓ = s := by
  simp [leafQuerySet]

private def evalOnQuerySuperset {n q : ℕ} {L : DecisionLanguage n} (M_D : OneStepAggregator q L)
    {S : Finset (Cslib.BitString n)} :
    {d : ℕ} → (T : DecompTree n q d) → (∀ ℓ : LeafAddr q d, T.leafQuery ℓ ∈ S) →
      (S → Bool) → Bool
  | 0, .leaf _ q₀, hmem, α => α ⟨q₀, hmem (fun i ↦ Fin.elim0 i)⟩
  | _ + 1, .node inst children, hmem, α =>
    M_D.localFunc inst (fun i ↦ (children i).rootInstance) fun i ↦
      evalOnQuerySuperset M_D (children i) (fun ℓ ↦ hmem (Fin.cons i ℓ)) α

/-- Collapsed Boolean function `F_T : {0, 1}^{Q(T)} → {0, 1}` induced by assigning each leaf `ℓ`
the Boolean variable indexed by `q_ℓ ∈ Q(T)` and evaluating `T` bottom-up
(`lower_bound_appendix.tex:17-22`). -/
def collapsedFunction {n q d : ℕ} {L : DecisionLanguage n} (M_D : OneStepAggregator q L)
    (T : DecompTree n q d) (α : leafQuerySet T → Bool) : Bool :=
  evalOnQuerySuperset M_D T
    (fun ℓ ↦ Finset.mem_image_of_mem T.leafQuery (Finset.mem_univ ℓ)) α

/-- Reference assignment `α ∈ {0, 1}^{Q(T)}` induced by a reference oracle `O_Y`, defined by
`α_{q_ℓ} = O_Y(q_ℓ)` (`lower_bound_appendix.tex:24`). -/
def referenceAssignment {n q d : ℕ} (T : DecompTree n q d) (O_Y : HumanOracle n)
    (s : leafQuerySet T) : Bool :=
  O_Y s.1

private theorem evalOnQuerySuperset_oracle {n q : ℕ} {L : DecisionLanguage n}
    (M_D : OneStepAggregator q L) {S : Finset (Cslib.BitString n)} (O : HumanOracle n) :
    {d : ℕ} → (T : DecompTree n q d) → (hmem : ∀ ℓ : LeafAddr q d, T.leafQuery ℓ ∈ S) →
      evalOnQuerySuperset M_D T hmem (fun s : S ↦ O s.1) = treeRootVal M_D O T
  | 0, .leaf _ _, _ => rfl
  | _ + 1, .node inst children, hmem => by
    apply congrArg (M_D.localFunc inst (fun i ↦ (children i).rootInstance))
    funext i
    exact evalOnQuerySuperset_oracle M_D O (children i) (fun ℓ ↦ hmem (Fin.cons i ℓ))

/-- Evaluating `collapsedFunction M_D T` on the restriction of any oracle `O` to `leafQuerySet T`
recovers the bottom-up root value `treeRootVal M_D O T`. -/
@[simp]
theorem collapsedFunction_oracle {n q d : ℕ} {L : DecisionLanguage n}
    (M_D : OneStepAggregator q L) (T : DecompTree n q d) (O : HumanOracle n) :
    collapsedFunction M_D T (referenceAssignment T O) = treeRootVal M_D O T :=
  evalOnQuerySuperset_oracle M_D O T _

/-- Global fractional block sensitivity `ρ_T = fbs_α(F_T)` of the decomposition tree `T` at the
reference assignment `α` induced by `O_Y` (`lower_bound_appendix.tex:25`). -/
noncomputable def treeFBS {n q d : ℕ} {L : DecisionLanguage n} (M_D : OneStepAggregator q L)
    (T : DecompTree n q d) (O_Y : HumanOracle n) : ℝ :=
  fractionalBlockSensitivityAt (collapsedFunction M_D T) (referenceAssignment T O_Y)

/-! ### Section 5: Interactive `m`-Query Adaptive Checker Model -/

/-- Interactive randomized oracle computation of an adaptive checker communicating with Alice over
message type `Msg` and reply type `Reply`, drawing uniform finite coins, and querying the human
oracle `O : {0, 1}^n → {0, 1}` (`lower_bound.tex:28-30`). -/
inductive CheckerInteraction (n : ℕ) (Msg Reply : Type) : Type
  | pure (accept : Bool) : CheckerInteraction n Msg Reply
  | sampleCoin (k : ℕ) (cont : Fin (k + 1) → CheckerInteraction n Msg Reply) :
      CheckerInteraction n Msg Reply
  | queryOracle (q : Cslib.BitString n) (cont : Bool → CheckerInteraction n Msg Reply) :
      CheckerInteraction n Msg Reply
  | messageAlice (msg : Msg) (cont : Reply → CheckerInteraction n Msg Reply) :
      CheckerInteraction n Msg Reply

/-- Worst-case bound `m` on the number of live human-oracle queries (`queryOracle`) along every
execution branch of a `CheckerInteraction` (private coin draws and arbitrary multi-round
communication with Alice consume `0` oracle queries). -/
inductive CheckerInteraction.IsOracleQueryBounded {n : ℕ} {Msg Reply : Type} :
    ℕ → CheckerInteraction n Msg Reply → Prop
  | pure (m : ℕ) (accept : Bool) : IsOracleQueryBounded m (.pure accept)
  | sampleCoin {m k : ℕ} {cont : Fin (k + 1) → CheckerInteraction n Msg Reply}
      (h : ∀ i : Fin (k + 1), IsOracleQueryBounded m (cont i)) :
      IsOracleQueryBounded m (.sampleCoin k cont)
  | messageAlice {m : ℕ} (msg : Msg) {cont : Reply → CheckerInteraction n Msg Reply}
      (h : ∀ r : Reply, IsOracleQueryBounded m (cont r)) :
      IsOracleQueryBounded m (.messageAlice msg cont)
  | queryOracle {m : ℕ} (q : Cslib.BitString n) {cont : Bool → CheckerInteraction n Msg Reply}
      (h : ∀ b : Bool, IsOracleQueryBounded m (cont b)) :
      IsOracleQueryBounded (m + 1) (.queryOracle q cont)

/-- Fixed (possibly stateful and randomized) strategy used by Alice when communicating with an
adaptive checker (`lower_bound.tex:31`). Alice uses the same fixed strategy across both `O_Y` and
`O_N` executions without direct live-oracle access. -/
structure AliceCheckerStrategy (StateA Msg Reply : Type) where
  /-- Alice's initial private state at the start of the checker execution. -/
  initState : StateA
  /-- Randomized state-transition and reply distribution on receiving `msg : Msg`. -/
  respond : StateA → Msg → Cslib.ProbComp (Reply × StateA)

/-- An **`m`-query adaptive checker** `V` for depth-`d`, width-`q` visible trees (`lower_bound.tex:
29-30`): receives the full visible tree `T`, makes at most `m` adaptive queries to `O`, may
communicate arbitrarily with Alice, and outputs a Boolean decision. -/
structure AdaptiveChecker (n q d : ℕ) (Msg Reply : Type) (m : ℕ) where
  /-- Interactive randomized oracle program executed on visible tree `T`. -/
  program : DecompTree n q d → CheckerInteraction n Msg Reply
  /-- Every execution path makes at most `m` queries to the human-judgment oracle `O`. -/
  query_bounded : ∀ T : DecompTree n q d, (program T).IsOracleQueryBounded m

/-- Compose an interactive checker computation with a fixed Alice strategy from private state `s`,
producing a `Cslib.ProbOracleComp` over the human-judgment oracle. -/
def compileCheckerWithAlice {n : ℕ} {StateA Msg Reply : Type}
    (alice : AliceCheckerStrategy StateA Msg Reply) :
    CheckerInteraction n Msg Reply → StateA →
      Cslib.ProbOracleComp (fun _ : Cslib.BitString n ↦ Bool) Bool
  | .pure accept, _ => pure accept
  | .sampleCoin k cont, s =>
    Cslib.ProbOracleComp.sample (Cslib.ProbComp.unifFin k) >>= fun i ↦
      compileCheckerWithAlice alice (cont i) s
  | .queryOracle q cont, s =>
    Cslib.ProbOracleComp.query q >>= fun b ↦
      compileCheckerWithAlice alice (cont b) s
  | .messageAlice msg cont, s =>
    Cslib.ProbOracleComp.sample (alice.respond s msg) >>= fun rs ↦
      compileCheckerWithAlice alice (cont rs.1) rs.2

private theorem isQueryBounded_sample_bind {Query α β : Type} {m : ℕ}
    (p : Cslib.ProbComp α)
    {f : α → Cslib.ProbOracleComp (fun _ : Query ↦ Bool) β}
    (hf : ∀ a : α, (f a).IsQueryBounded m) :
    (Cslib.ProbOracleComp.sample p >>= f).IsQueryBounded m := by
  induction p using Cslib.OracleComp.induction with
  | pure a =>
    simpa [Cslib.ProbOracleComp.sample] using hf a
  | query_bind k g ih =>
    change (Cslib.ProbOracleComp.sample (Cslib.OracleComp.query k >>= g) >>= f).IsQueryBounded m
    have hstep :
        (Cslib.ProbOracleComp.sample (Cslib.OracleComp.query k >>= g) >>= f) =
          (Cslib.OracleComp.query (Sum.inl k) >>= fun i ↦
            Cslib.ProbOracleComp.sample (g i) >>= f) := by
      simp [Cslib.ProbOracleComp.sample, Cslib.OracleComp.substitute_eq_interpret, bind_assoc]
    rw [hstep]
    simpa only [Sum.elim_inl, Nat.add_zero] using
      Cslib.OracleComp.IsCostBounded.liftBind (Sum.inl k)
        (fun i ↦ Cslib.ProbOracleComp.sample (g i) >>= f) m
        (fun i ↦ ih i)

/-- Composing any `m`-query-bounded `CheckerInteraction` with any fixed `AliceCheckerStrategy`
yields a `Cslib.ProbOracleComp` satisfying `IsQueryBounded m`. -/
theorem compileCheckerWithAlice_isQueryBounded {n m : ℕ} {StateA Msg Reply : Type}
    (alice : AliceCheckerStrategy StateA Msg Reply)
    {c : CheckerInteraction n Msg Reply} (hc : c.IsOracleQueryBounded m) (s : StateA) :
    (compileCheckerWithAlice alice c s).IsQueryBounded m := by
  induction hc generalizing s with
  | pure m accept =>
    exact Cslib.OracleComp.IsCostBounded.pure accept m
  | sampleCoin _ ih =>
    exact isQueryBounded_sample_bind _ fun i ↦ ih i s
  | messageAlice msg _ ih =>
    exact isQueryBounded_sample_bind (alice.respond s msg) fun rs ↦ ih rs.1 rs.2
  | @queryOracle m' q cont _ ih =>
    have hstep :
        (Cslib.ProbOracleComp.query q >>= fun b ↦ compileCheckerWithAlice alice (cont b) s) =
          (Cslib.OracleComp.query (Sum.inr q) >>= fun b ↦
            compileCheckerWithAlice alice (cont b) s) := rfl
    rw [compileCheckerWithAlice, hstep]
    simpa only [Sum.elim_inr] using
      Cslib.OracleComp.IsCostBounded.liftBind (Sum.inr q)
        (fun b ↦ compileCheckerWithAlice alice (cont b) s) m' (fun b ↦ ih b s)

/-- Acceptance probability `Pr[Acc_O]` (in `ℝ`) of adaptive checker `V` interacting with fixed
Alice strategy `alice` on visible tree `T` under human-judgment oracle `O` (`lower_bound.tex:31`).
-/
noncomputable def checkerAcceptProb {n q d m : ℕ} {StateA Msg Reply : Type}
    (V : AdaptiveChecker n q d Msg Reply m) (alice : AliceCheckerStrategy StateA Msg Reply)
    (T : DecompTree n q d) (O : HumanOracle n) : ℝ :=
  deterministicAcceptProb (compileCheckerWithAlice alice (V.program T) alice.initState) O

/-- `checkerAcceptProb` lies in `[0, 1]`. -/
theorem checkerAcceptProb_nonneg {n q d m : ℕ} {StateA Msg Reply : Type}
    (V : AdaptiveChecker n q d Msg Reply m) (alice : AliceCheckerStrategy StateA Msg Reply)
    (T : DecompTree n q d) (O : HumanOracle n) :
    0 ≤ checkerAcceptProb V alice T O :=
  deterministicAcceptProb_nonneg _ O

/-- `checkerAcceptProb` is at most `1`. -/
theorem checkerAcceptProb_le_one {n q d m : ℕ} {StateA Msg Reply : Type}
    (V : AdaptiveChecker n q d Msg Reply m) (alice : AliceCheckerStrategy StateA Msg Reply)
    (T : DecompTree n q d) (O : HumanOracle n) :
    checkerAcceptProb V alice T O ≤ 1 :=
  deterministicAcceptProb_le_one _ O

/-! ### Appendix B & Section 5: Lemmas B.1, B.3 and Theorems B.2, 5.1 -/

/-- **Lemma B.1 (A light sensitive block, `lower_bound_appendix.tex:36-41`)**: for any Boolean
function `f : (I → Bool) → Bool` on a finite coordinate set `I`, input `x : I → Bool` with
`0 < fractionalBlockSensitivityAt f x`, and probability distribution `p : I → ℝ`, there exists a
sensitive block `H ∈ sensitiveCoordSets f x` with `∑ i ∈ H, p i ≤ (fbs_x(f))⁻¹`. -/
theorem exists_light_sensitive_block {I : Type*} [Fintype I]
    {f : (I → Bool) → Bool} {x : I → Bool} (hR : 0 < fractionalBlockSensitivityAt f x)
    {p : I → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : I, p i = 1) :
    ∃ H ∈ sensitiveCoordSets f x, ∑ i ∈ H, p i ≤ (fractionalBlockSensitivityAt f x)⁻¹ :=
  PaperLib.QueryComplexity.exists_sensitiveCoordSet_sum_le_inv hR hp_nonneg hp_sum

/-- **Theorem B.2 (Collapsed-function lower bound, `lower_bound_appendix.tex:56-66`)**: if
`0 < treeFBS M_D T O_Y`, then for every `m`-query adaptive checker `V` and fixed Alice strategy
`alice`, there exists an alternative oracle `O_N` agreeing with `O_Y` outside `leafQuerySet T` such
that `treeRootVal M_D O_N T ≠ treeRootVal M_D O_Y T` and
`|checkerAcceptProb V alice T O_Y - checkerAcceptProb V alice T O_N| ≤
  min 1 (m / treeFBS M_D T O_Y)`. -/
theorem collapsed_query_lower_bound {n q d m : ℕ} {L : DecisionLanguage n}
    {StateA Msg Reply : Type} (M_D : OneStepAggregator q L) (T : DecompTree n q d)
    (O_Y : HumanOracle n) (hρT : 0 < treeFBS M_D T O_Y)
    (V : AdaptiveChecker n q d Msg Reply m) (alice : AliceCheckerStrategy StateA Msg Reply) :
    ∃ O_N : HumanOracle n,
      (∀ s, s ∉ leafQuerySet T → O_N s = O_Y s) ∧
      treeRootVal M_D O_N T ≠ treeRootVal M_D O_Y T ∧
      |checkerAcceptProb V alice T O_Y - checkerAcceptProb V alice T O_N| ≤
        min 1 ((m : ℝ) / treeFBS M_D T O_Y) := by
  have hm := compileCheckerWithAlice_isQueryBounded alice (V.query_bounded T) alice.initState
  obtain ⟨O_N, hagree, hflip, hbound⟩ :=
    PaperLib.QueryComplexity.exists_flippedOracle_abs_acceptProb_sub_le hm (leafQuerySet T)
      (collapsedFunction M_D T) O_Y hρT
  refine ⟨O_N, hagree, ?_, hbound⟩
  change collapsedFunction M_D T (referenceAssignment T O_N) ≠
    collapsedFunction M_D T (referenceAssignment T O_Y) at hflip
  rwa [collapsedFunction_oracle, collapsedFunction_oracle] at hflip

private theorem fractionalBlockSensitivityAt_reindex_le {I J : Type*} [Finite I] [Finite J]
    (e : I ≃ J) (f : (J → Bool) → Bool) (x : J → Bool) :
    fractionalBlockSensitivityAt (fun y : I → Bool ↦ f (fun j ↦ y (e.symm j)))
      (fun i ↦ x (e i)) ≤
    fractionalBlockSensitivityAt f x := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  obtain ⟨t, ht, ht_sum⟩ := exists_optimal_fractionalCertificate f x
  let t' : I → ℝ := fun i ↦ t (e i)
  have ht' : IsFractionalCertificate
      (fun y : I → Bool ↦ f (fun j ↦ y (e.symm j))) (fun i ↦ x (e i)) t' := by
    refine ⟨fun i ↦ ht.1 (e i), fun C hC ↦ ?_⟩
    have hC_sens := mem_sensitiveCoordSets.mp hC
    let C_J : Finset J := C.map e.toEmbedding
    have hflip_eq :
        (fun j : J ↦ flipCoords C (fun i ↦ x (e i)) (e.symm j)) = flipCoords C_J x := by
      ext j
      by_cases hj : e.symm j ∈ C
      · have hj' : j ∈ C_J := by
          simp only [C_J, Finset.mem_map, Equiv.toEmbedding_apply]
          exact ⟨e.symm j, hj, e.apply_symm_apply j⟩
        rw [flipCoords_apply_of_mem hj, flipCoords_apply_of_mem hj', e.apply_symm_apply]
      · have hj' : j ∉ C_J := by
          simp only [C_J, Finset.mem_map, Equiv.toEmbedding_apply]
          rintro ⟨i, hi, rfl⟩
          exact hj (by simpa using hi)
        rw [flipCoords_apply_of_notMem hj, flipCoords_apply_of_notMem hj', e.apply_symm_apply]
    have hCJ_sens : C_J ∈ sensitiveCoordSets f x := by
      rw [mem_sensitiveCoordSets]
      change f (flipCoords C_J x) ≠ f x
      rw [← hflip_eq]
      have hC_unfold : f (fun j ↦ flipCoords C (fun i ↦ x (e i)) (e.symm j)) ≠
          f (fun j ↦ x (e (e.symm j))) := hC_sens
      simpa only [e.apply_symm_apply] using hC_unfold
    have hsum_eq : ∑ i ∈ C, t' i = ∑ j ∈ C_J, t j := by
      simp [C_J, t']
    rw [hsum_eq]
    exact ht.2 C_J hCJ_sens
  refine (fractionalBlockSensitivityAt_le_sum ht').trans_eq ?_
  simpa only [t', Equiv.sum_comp e t] using ht_sum

private theorem fractionalBlockSensitivityAt_reindex {I J : Type*} [Finite I] [Finite J]
    (e : I ≃ J) (f : (J → Bool) → Bool) (x : J → Bool) :
    fractionalBlockSensitivityAt (fun y : I → Bool ↦ f (fun j ↦ y (e.symm j)))
        (fun i ↦ x (e i)) =
      fractionalBlockSensitivityAt f x := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  apply le_antisymm (fractionalBlockSensitivityAt_reindex_le e f x)
  have hback := fractionalBlockSensitivityAt_reindex_le e.symm
    (fun y : I → Bool ↦ f (fun j ↦ y (e.symm j))) (fun i ↦ x (e i))
  have hfun :
      (fun y : J → Bool ↦ f (fun j ↦ y (e.symm.symm (e.symm j)))) = f := by
    ext y
    congr 1
    ext j
    simp
  have hpt : (fun j : J ↦ x (e (e.symm j))) = x := by
    ext j
    simp
  simpa only [hfun, hpt] using hback

private def evalLeafAssignment {n q : ℕ} {L : DecisionLanguage n} (M_D : OneStepAggregator q L) :
    {d : ℕ} → DecompTree n q d → (LeafAddr q d → Bool) → Bool
  | 0, .leaf _ _, β => β (fun i ↦ Fin.elim0 i)
  | _ + 1, .node inst children, β =>
    M_D.localFunc inst (fun i ↦ (children i).rootInstance) fun i ↦
      evalLeafAssignment M_D (children i) (fun ℓ ↦ β (Fin.cons i ℓ))

private theorem evalOnQuerySuperset_eq_evalLeafAssignment {n q : ℕ} {L : DecisionLanguage n}
    (M_D : OneStepAggregator q L) {S : Finset (Cslib.BitString n)} :
    {d : ℕ} → (T : DecompTree n q d) → (hmem : ∀ ℓ : LeafAddr q d, T.leafQuery ℓ ∈ S) →
      (α : S → Bool) →
      evalOnQuerySuperset M_D T hmem α =
        evalLeafAssignment M_D T (fun ℓ ↦ α ⟨T.leafQuery ℓ, hmem ℓ⟩)
  | 0, .leaf _ _, _, _ => rfl
  | _ + 1, .node inst children, hmem, α => by
    apply congrArg (M_D.localFunc inst (fun i ↦ (children i).rootInstance))
    funext i
    exact evalOnQuerySuperset_eq_evalLeafAssignment M_D (children i)
      (fun ℓ ↦ hmem (Fin.cons i ℓ)) α

private theorem collapsedFunction_eq_evalLeafAssignment {n q d : ℕ} {L : DecisionLanguage n}
    (M_D : OneStepAggregator q L) (T : DecompTree n q d) (α : leafQuerySet T → Bool) :
    collapsedFunction M_D T α =
      evalLeafAssignment M_D T
        (fun ℓ ↦ α ⟨T.leafQuery ℓ, Finset.mem_image_of_mem T.leafQuery (Finset.mem_univ ℓ)⟩) :=
  evalOnQuerySuperset_eq_evalLeafAssignment M_D T
    (fun ℓ ↦ Finset.mem_image_of_mem T.leafQuery (Finset.mem_univ ℓ)) α

private theorem evalLeafAssignment_oracle {n q : ℕ} {L : DecisionLanguage n}
    (M_D : OneStepAggregator q L) (O : HumanOracle n) :
    {d : ℕ} → (T : DecompTree n q d) →
      evalLeafAssignment M_D T (fun ℓ ↦ O (T.leafQuery ℓ)) = treeRootVal M_D O T
  | 0, .leaf _ _ => rfl
  | _ + 1, .node inst children => by
    apply congrArg (M_D.localFunc inst (fun i ↦ (children i).rootInstance))
    funext i
    exact evalLeafAssignment_oracle M_D O (children i)

private theorem fbs_evalLeafAssignment_ge {n q : ℕ} {L : DecisionLanguage n}
    (M_D : OneStepAggregator q L) (O_Y : HumanOracle n) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    {d : ℕ} → (T : DecompTree n q d) →
      (∀ u : InternalAddr q d,
        ρ ≤ fbsAt (localAggregator M_D T u) (inducedChildValues M_D O_Y T u)) →
      ρ ^ d ≤ fractionalBlockSensitivityAt (evalLeafAssignment M_D T)
        (fun ℓ ↦ O_Y (T.leafQuery ℓ))
  | 0, .leaf inst q₀, _ => by
    rw [pow_zero]
    let ℓ₀ : LeafAddr q 0 := fun i ↦ Fin.elim0 i
    have hsens : IsSensitiveCoordSet (evalLeafAssignment M_D (DecompTree.leaf inst q₀))
        (fun ℓ ↦ O_Y ((DecompTree.leaf inst q₀).leafQuery ℓ)) {ℓ₀} := by
      change evalLeafAssignment M_D (DecompTree.leaf inst q₀)
          (flipCoords {ℓ₀} (fun ℓ ↦ O_Y ((DecompTree.leaf inst q₀).leafQuery ℓ))) ≠
        evalLeafAssignment M_D (DecompTree.leaf inst q₀)
          (fun ℓ ↦ O_Y ((DecompTree.leaf inst q₀).leafQuery ℓ))
      dsimp only [evalLeafAssignment]
      have hℓ₀ : (fun i ↦ Fin.elim0 i) = ℓ₀ := rfl
      rw [hℓ₀, flipCoords_apply_of_mem (Finset.mem_singleton_self ℓ₀),
        DecompTree.leafQuery_leaf]
      cases O_Y q₀ <;> decide
    exact one_le_fractionalBlockSensitivityAt_of_isSensitiveCoordSet hsens
  | d + 1, .node inst children, hlocal => by
    have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
    have hpow_pos : 0 < ρ ^ d := pow_pos hρ_pos d
    have hchild_fbs : ∀ i : Fin q,
        ρ ^ d ≤ fractionalBlockSensitivityAt (evalLeafAssignment M_D (children i))
          (fun ℓ ↦ O_Y ((children i).leafQuery ℓ)) :=
      fun i ↦ fbs_evalLeafAssignment_ge M_D O_Y hρ (children i) (fun u ↦ by
        have hu := hlocal (.child i u)
        have hind : inducedChildValues M_D O_Y (DecompTree.node inst children) (.child i u) =
            inducedChildValues M_D O_Y (children i) u := by
          cases u <;> rfl
        rwa [hind] at hu)
    have hchild_val : ∀ i : Fin q,
        evalLeafAssignment M_D (children i) (fun ℓ ↦ O_Y ((children i).leafQuery ℓ)) =
          inducedChildValues M_D O_Y (DecompTree.node inst children) .root i := by
      intro i
      rw [evalLeafAssignment_oracle, inducedChildValues_root]
    have hroot :
        ρ ≤ fractionalBlockSensitivityAt
          (localAggregator M_D (DecompTree.node inst children) .root)
          (fun i ↦ evalLeafAssignment M_D (children i) (fun ℓ ↦ O_Y ((children i).leafQuery ℓ))) :=
      by
        have hEq :
            (fun i ↦ evalLeafAssignment M_D (children i)
              (fun ℓ ↦ O_Y ((children i).leafQuery ℓ))) =
            inducedChildValues M_D O_Y (DecompTree.node inst children) .root :=
          funext hchild_val
        rw [hEq]
        exact hlocal .root
    have hcomp :=
      fractionalBlockSensitivityAt_blockCompose_ge
        (localAggregator M_D (DecompTree.node inst children) .root)
        (fun i : Fin q ↦ evalLeafAssignment M_D (children i))
        (fun i ℓ ↦ O_Y ((children i).leafQuery ℓ))
        hρ_pos hpow_pos hroot hchild_fbs
    let e : (Σ _ : Fin q, LeafAddr q d) ≃ LeafAddr q (d + 1) :=
      (Equiv.sigmaEquivProd (Fin q) (LeafAddr q d)).trans (leafAddrSuccEquiv q d)
    have hreindex := fractionalBlockSensitivityAt_reindex e.symm
      (fun y : (Σ _ : Fin q, LeafAddr q d) → Bool ↦
        localAggregator M_D (DecompTree.node inst children) .root
          (fun i ↦ evalLeafAssignment M_D (children i) (fun ℓ ↦ y ⟨i, ℓ⟩)))
      (fun u ↦ O_Y ((children u.1).leafQuery u.2))
    have hfun_eq :
        (fun y : LeafAddr q (d + 1) → Bool ↦
          localAggregator M_D (DecompTree.node inst children) .root
            (fun i ↦ evalLeafAssignment M_D (children i) (fun ℓ ↦ y (e.symm.symm ⟨i, ℓ⟩)))) =
        evalLeafAssignment M_D (DecompTree.node inst children) := by
      ext y
      rfl
    have hpt_eq :
        (fun ℓ : LeafAddr q (d + 1) ↦ O_Y ((children (e.symm ℓ).1).leafQuery (e.symm ℓ).2)) =
        (fun ℓ : LeafAddr q (d + 1) ↦ O_Y ((DecompTree.node inst children).leafQuery ℓ)) := by
      ext ℓ
      rfl
    rw [hfun_eq, hpt_eq] at hreindex
    rw [pow_succ', hreindex]
    exact hcomp

/-- **Lemma B.3 (Independent-leaf composition lower bound, `lower_bound_appendix.tex:99-119`)**: if
`1 ≤ ρ`, the leaf queries of `T` are pairwise distinct (`Function.Injective T.leafQuery`), and
every internal node `u` satisfies `ρ ≤ fbs_{z^u}(φ_u)` at the child values `z^u` induced by `O_Y`,
then `ρ ^ d ≤ treeFBS M_D T O_Y`. -/
theorem independent_leaf_composition {n q d : ℕ} {L : DecisionLanguage n}
    (M_D : OneStepAggregator q L) (T : DecompTree n q d) (O_Y : HumanOracle n)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hinj : Function.Injective T.leafQuery)
    (hlocal : ∀ u : InternalAddr q d,
      ρ ≤ fbsAt (localAggregator M_D T u) (inducedChildValues M_D O_Y T u)) :
    ρ ^ d ≤ treeFBS M_D T O_Y := by
  let toQuerySet : LeafAddr q d → leafQuerySet T :=
    fun ℓ ↦ ⟨T.leafQuery ℓ, Finset.mem_image_of_mem T.leafQuery (Finset.mem_univ ℓ)⟩
  have hbij : Function.Bijective toQuerySet := by
    refine ⟨fun ℓ₁ ℓ₂ h ↦ hinj (congrArg Subtype.val h), ?_⟩
    rintro ⟨s, hs⟩
    obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨ℓ, rfl⟩
  let e : LeafAddr q d ≃ leafQuerySet T := Equiv.ofBijective toQuerySet hbij
  have hreindex := fractionalBlockSensitivityAt_reindex e
    (collapsedFunction M_D T) (referenceAssignment T O_Y)
  have hfun_eq :
      (fun y : LeafAddr q d → Bool ↦ collapsedFunction M_D T (fun s ↦ y (e.symm s))) =
      evalLeafAssignment M_D T := by
    ext y
    rw [collapsedFunction_eq_evalLeafAssignment]
    congr 1
    ext ℓ
    have he : e ℓ = ⟨T.leafQuery ℓ, Finset.mem_image_of_mem T.leafQuery (Finset.mem_univ ℓ)⟩ := rfl
    rw [← he, e.symm_apply_apply]
  have hpt_eq :
      (fun ℓ : LeafAddr q d ↦ referenceAssignment T O_Y (e ℓ)) =
      (fun ℓ : LeafAddr q d ↦ O_Y (T.leafQuery ℓ)) := rfl
  rw [hfun_eq, hpt_eq] at hreindex
  rw [treeFBS, ← hreindex]
  exact fbs_evalLeafAssignment_ge M_D O_Y hρ T hlocal

/-- **Theorem 5.1 (Instance-wise adaptive query lower bound, `lower_bound.tex:33-48` &
`lower_bound_appendix.tex:125-133`)**: let `1 ≤ ρ`, suppose `T` has pairwise-distinct leaf queries
(`Function.Injective T.leafQuery`), and suppose every internal node `u` satisfies
`ρ ≤ fbs_{z^u}(φ_u)` at the child values `z^u` induced by `O_Y`. Then for every `m`-query adaptive
checker `V` and fixed Alice strategy `alice`, there exists an oracle `O_N` (agreeing with `O_Y`
outside `leafQuerySet T`) such that `treeRootVal M_D O_N T ≠ treeRootVal M_D O_Y T` and
`|checkerAcceptProb V alice T O_Y - checkerAcceptProb V alice T O_N| ≤ min 1 (m * (ρ ^ d)⁻¹)`. -/
theorem adaptive_query_lower_bound {n q d m : ℕ} {L : DecisionLanguage n}
    {StateA Msg Reply : Type} (M_D : OneStepAggregator q L) (T : DecompTree n q d)
    (O_Y : HumanOracle n) {ρ : ℝ} (hρ : 1 ≤ ρ) (hinj : Function.Injective T.leafQuery)
    (hlocal : ∀ u : InternalAddr q d,
      ρ ≤ fbsAt (localAggregator M_D T u) (inducedChildValues M_D O_Y T u))
    (V : AdaptiveChecker n q d Msg Reply m) (alice : AliceCheckerStrategy StateA Msg Reply) :
    ∃ O_N : HumanOracle n,
      (∀ s, s ∉ leafQuerySet T → O_N s = O_Y s) ∧
      treeRootVal M_D O_N T ≠ treeRootVal M_D O_Y T ∧
      |checkerAcceptProb V alice T O_Y - checkerAcceptProb V alice T O_N| ≤
        min 1 ((m : ℝ) * (ρ ^ d)⁻¹) := by
  have hρT : ρ ^ d ≤ treeFBS M_D T O_Y :=
    independent_leaf_composition M_D T O_Y hρ hinj hlocal
  have hpow_ge_one : 1 ≤ ρ ^ d := one_le_pow₀ hρ
  have hρT_pos : 0 < treeFBS M_D T O_Y := lt_of_lt_of_le zero_lt_one (hpow_ge_one.trans hρT)
  obtain ⟨O_N, hagree, hflip, hbound⟩ :=
    collapsed_query_lower_bound M_D T O_Y hρT_pos V alice
  refine ⟨O_N, hagree, hflip, hbound.trans (min_le_min_left 1 ?_)⟩
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (lt_of_lt_of_le zero_lt_one hpow_ge_one) hρT) (Nat.cast_nonneg m)

/-- **Query-count lower bound corollary (`lower_bound_appendix.tex:135`)**: under the hypotheses of
Theorem 5.1, if an `m`-query adaptive checker `V` outputs the correct root value `treeRootVal M_D O
T` with probability at least `1 - ε` under every oracle `O` (`ε < 1 / 2`), then
`1 - 2 * ε ≤ m * (ρ ^ d)⁻¹` and `(1 - 2 * ε) * ρ ^ d ≤ m`. -/
theorem adaptive_query_count_lower_bound {n q d m : ℕ} {L : DecisionLanguage n}
    {StateA Msg Reply : Type} (M_D : OneStepAggregator q L) (T : DecompTree n q d)
    (O_Y : HumanOracle n) {ρ : ℝ} (hρ : 1 ≤ ρ) (hinj : Function.Injective T.leafQuery)
    (hlocal : ∀ u : InternalAddr q d,
      ρ ≤ fbsAt (localAggregator M_D T u) (inducedChildValues M_D O_Y T u))
    (V : AdaptiveChecker n q d Msg Reply m) (alice : AliceCheckerStrategy StateA Msg Reply)
    {ε : ℝ} (_hε : ε < 1 / 2)
    (hcorrect : ∀ O : HumanOracle n,
      if treeRootVal M_D O T then 1 - ε ≤ checkerAcceptProb V alice T O
      else 1 - ε ≤ 1 - checkerAcceptProb V alice T O) :
    1 - 2 * ε ≤ (m : ℝ) * (ρ ^ d)⁻¹ ∧ (1 - 2 * ε) * ρ ^ d ≤ (m : ℝ) := by
  obtain ⟨O_N, _, hflip, hbound⟩ :=
    adaptive_query_lower_bound M_D T O_Y hρ hinj hlocal V alice
  have hY := hcorrect O_Y
  have hN := hcorrect O_N
  have hgap : 1 - 2 * ε ≤ |checkerAcceptProb V alice T O_Y - checkerAcceptProb V alice T O_N| := by
    cases hvalY : treeRootVal M_D O_Y T <;> cases hvalN : treeRootVal M_D O_N T
    · exact (hflip (by rw [hvalN, hvalY])).elim
    · simp only [hvalY, Bool.false_eq_true, ↓reduceIte] at hY
      simp only [hvalN, ↓reduceIte] at hN
      have hsub : 1 - 2 * ε ≤ checkerAcceptProb V alice T O_N - checkerAcceptProb V alice T O_Y :=
        by linarith
      exact hsub.trans (le_trans (le_abs_self _) (abs_sub_comm _ _).le)
    · simp only [hvalY, ↓reduceIte] at hY
      simp only [hvalN, Bool.false_eq_true, ↓reduceIte] at hN
      have hsub : 1 - 2 * ε ≤ checkerAcceptProb V alice T O_Y - checkerAcceptProb V alice T O_N :=
        by linarith
      exact hsub.trans (le_abs_self _)
    · exact (hflip (by rw [hvalN, hvalY])).elim
  have h1 : 1 - 2 * ε ≤ (m : ℝ) * (ρ ^ d)⁻¹ :=
    (hgap.trans hbound).trans (min_le_right 1 _)
  have hpow_pos : 0 < ρ ^ d := pow_pos (lt_of_lt_of_le zero_lt_one hρ) d
  refine ⟨h1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right h1 hpow_pos.le
  rwa [mul_assoc, inv_mul_cancel₀ hpow_pos.ne', mul_one] at hmul

/-! ### Non-Degenerate Joint Non-Vacuity Witness for Theorem 5.1 -/

private def encodeFin9Bits (idx : Fin 9) : Cslib.BitString 4 :=
  fun b ↦ decide ((idx.val / 2 ^ b.val) % 2 = 1)

private theorem encodeFin9Bits_injective : Function.Injective encodeFin9Bits := by
  intro idx₁ idx₂ hEq
  have h0 : (idx₁.val / 1) % 2 = 1 ↔ (idx₂.val / 1) % 2 = 1 := by
    simpa [encodeFin9Bits] using congrArg (· = true) (congrFun hEq 0)
  have h1 : (idx₁.val / 2) % 2 = 1 ↔ (idx₂.val / 2) % 2 = 1 := by
    simpa [encodeFin9Bits] using congrArg (· = true) (congrFun hEq 1)
  have h2 : (idx₁.val / 4) % 2 = 1 ↔ (idx₂.val / 4) % 2 = 1 := by
    simpa [encodeFin9Bits] using congrArg (· = true) (congrFun hEq 2)
  have h3 : (idx₁.val / 8) % 2 = 1 ↔ (idx₂.val / 8) % 2 = 1 := by
    simpa [encodeFin9Bits] using congrArg (· = true) (congrFun hEq 3)
  apply Fin.ext
  have := idx₁.isLt
  have := idx₂.isLt
  omega

/-- Concrete non-degenerate joint non-vacuity witness for Lemma B.3 and Theorem 5.1: a depth-`2`,
width-`3` tree over `n = 4` (`9` pairwise-distinct leaf queries in `{0, 1}^4`) with `3`-ary `AND`
aggregators and local fractional block sensitivity `ρ = 3 > 1`, achieving `9 ≤ treeFBS` and
admitting a root-flipping oracle with `3`-query distinguishing advantage at most `1 / 3`. -/
theorem lower_bound_joint_nonvacuity :
    ∃ (L : DecisionLanguage 4) (M_D : OneStepAggregator 3 L) (T : DecompTree 4 3 2)
      (O_Y : HumanOracle 4),
      Function.Injective T.leafQuery ∧
      (∀ u : InternalAddr 3 2,
        (3 : ℝ) ≤ fbsAt (localAggregator M_D T u) (inducedChildValues M_D O_Y T u)) ∧
      (9 : ℝ) ≤ treeFBS M_D T O_Y ∧
      ∀ (V : AdaptiveChecker 4 3 2 Bool Bool 3) (alice : AliceCheckerStrategy Bool Bool Bool),
        ∃ O_N : HumanOracle 4,
          treeRootVal M_D O_N T ≠ treeRootVal M_D O_Y T ∧
          |checkerAcceptProb V alice T O_Y - checkerAcceptProb V alice T O_N| ≤ 1 / 3 := by
  let L : DecisionLanguage 4 := fun _ ↦ true
  let M_D : OneStepAggregator 3 L :=
    OneStepAggregator.ofRule (fun _ _ ↦ true) (fun _ _ z ↦ boolAnd 3 z)
      (fun _ _ _ ↦ boolAnd_eq_true_iff.mpr fun _ ↦ rfl)
  let O_Y : HumanOracle 4 := fun _ ↦ true
  let x₀ : Cslib.BitString 4 := fun _ ↦ true
  let T : DecompTree 4 3 2 :=
    DecompTree.node x₀ fun i : Fin 3 ↦
      DecompTree.node x₀ fun j : Fin 3 ↦
        DecompTree.leaf x₀ (encodeFin9Bits ⟨3 * i.val + j.val, by omega⟩)
  have hinj : Function.Injective T.leafQuery := by
    intro ℓ₁ ℓ₂ hEq
    have hidx : (⟨3 * (ℓ₁ 0).val + (ℓ₁ 1).val, by omega⟩ : Fin 9) =
        ⟨3 * (ℓ₂ 0).val + (ℓ₂ 1).val, by omega⟩ :=
      encodeFin9Bits_injective hEq
    have hval : 3 * (ℓ₁ 0).val + (ℓ₁ 1).val = 3 * (ℓ₂ 0).val + (ℓ₂ 1).val :=
      congrArg Fin.val hidx
    ext t
    match t with
    | ⟨0, _⟩ =>
      change (ℓ₁ 0).val = (ℓ₂ 0).val
      have := (ℓ₁ 1).isLt
      have := (ℓ₂ 1).isLt
      omega
    | ⟨1, _⟩ =>
      change (ℓ₁ 1).val = (ℓ₂ 1).val
      have := (ℓ₁ 1).isLt
      have := (ℓ₂ 1).isLt
      omega
    | ⟨_ + 2, ht⟩ => omega
  have hlocal : ∀ u : InternalAddr 3 2,
      (3 : ℝ) ≤ fbsAt (localAggregator M_D T u) (inducedChildValues M_D O_Y T u) := by
    intro u
    have hagg : localAggregator M_D T u = boolAnd 3 := by
      cases u with
      | root => rfl
      | child i v =>
        cases v with
        | root => rfl
        | child _ u' => nomatch u'
    have hchild : inducedChildValues M_D O_Y T u = allTrueBits 3 := by
      ext j
      cases u with
      | root =>
        change boolAnd 3 (fun _ ↦ true) = true
        exact boolAnd_eq_true_iff.mpr fun _ ↦ rfl
      | child i v =>
        cases v with
        | root => rfl
        | child _ u' => nomatch u'
    rw [hagg, hchild, fbsAt_boolAnd_allTrue 3]
    norm_num
  have htree : (9 : ℝ) ≤ treeFBS M_D T O_Y := by
    have htree' := independent_leaf_composition M_D T O_Y (ρ := 3) (by norm_num) hinj hlocal
    linarith
  refine ⟨L, M_D, T, O_Y, hinj, hlocal, htree, fun V alice ↦ ?_⟩
  obtain ⟨O_N, _, hflip, hbound⟩ :=
    adaptive_query_lower_bound M_D T O_Y (ρ := 3) (by norm_num) hinj hlocal V alice
  refine ⟨O_N, hflip, hbound.trans ?_⟩
  norm_num

end Papers.arxiv_2610_02557
