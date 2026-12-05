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

public import PaperLib.Computability.QueryComplexity.FractionalBlockSensitivity

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preliminaries for Sensitive AI Debate (`arXiv:2610.02557`, Section 3)

This module formalizes Section 3 of *"How to Have a Sensitive Debate: An Instance-Optimal Protocol
for AI Debate"* (`arXiv:2610.02557`) by Jiawei Li, Zhiyang Xun, Lijie Chen, and Jonah Brown-Cohen
under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2610.02557».HumanOracle`, `Papers.«arxiv-2610.02557».DecisionLanguage`:
  human-judgment oracle `O : {0, 1}^n → {0, 1}` and Boolean decision language
  `L : {0, 1}^n → {0, 1}` (Section 3.1).
* `Papers.«arxiv-2610.02557».OneStepAggregator`: width-`q` one-step aggregator `M_D` for `L`
  (Definition 3.1), returning `none` (`⊥`) on rejected decompositions `(x, y)` and `some b` on
  accepted decompositions, agreeing with `L x` when `z_i = L(y_i)`.
* `Papers.«arxiv-2610.02557».DecompTree`, `Papers.«arxiv-2610.02557».NodeAddr`,
  `Papers.«arxiv-2610.02557».InternalAddr`, `Papers.«arxiv-2610.02557».LeafAddr`,
  `Papers.«arxiv-2610.02557».IsDecompositionTree`: depth-`d`, width-`q` syntactic and valid
  decomposition trees for `x` with `q ^ d` leaves (Definition 3.2).
* `Papers.«arxiv-2610.02557».flipBitSet`, `Papers.«arxiv-2610.02557».IsSensitiveBlockAt`,
  `Papers.«arxiv-2610.02557».sensitiveBlockFamily`, `Papers.«arxiv-2610.02557».fbsAt`,
  `Papers.«arxiv-2610.02557».fbs`, `Papers.«arxiv-2610.02557».dualFbsAt`: primal and dual
  fractional block sensitivity (Definitions 3.3 and 3.4), recalling
  `PaperLib.QueryComplexity.fractionalBlockSensitivityAt` and
  `PaperLib.QueryComplexity.fractionalCertificateComplexityAt`.
* `Papers.«arxiv-2610.02557».boolAnd`, `Papers.«arxiv-2610.02557».strictMajority`,
  `Papers.«arxiv-2610.02557».andAggregator`, `Papers.«arxiv-2610.02557».strictMajorityAggregator`:
  canonical Boolean `AND` and strict `Majority` functions and one-step aggregators.

## Main results

* `Papers.«arxiv-2610.02557».card_leafAddr`: a depth-`d`, width-`q` decomposition tree has `q ^ d`
  leaves.
* `Papers.«arxiv-2610.02557».isDecompositionTree_leaf_iff`,
  `Papers.«arxiv-2610.02557».isDecompositionTree_node_iff`: recursive characterization of
  Definition 3.2.
* `Papers.«arxiv-2610.02557».fbsAt_eq_dualFbsAt`,
  `Papers.«arxiv-2610.02557».exists_optimal_dualFbsAt`: strong LP duality and dual attainment for
  fractional block sensitivity (Section 3.3).
* `Papers.«arxiv-2610.02557».fbsAt_boolAnd_allTrue`,
  `Papers.«arxiv-2610.02557».fbsAt_strictMajority_twoThirds`: motivating Section 3.3 examples
  `fbs_{1^n}(AND_n) = n` and `fbs_x(Majority_{6k}) = 4` when `4k` of `6k` bits are `1` (`k ≥ 1`).
* `Papers.«arxiv-2610.02557».fbsAt_le_inv_of_eps_robust`: Section 2 Footnote 2 bound `fbs_x(f) ≤
  ε⁻¹` for `ε`-robust Boolean functions.

## References

* Jiawei Li, Zhiyang Xun, Lijie Chen, and Jonah Brown-Cohen, *How to Have a Sensitive Debate: An
  Instance-Optimal Protocol for AI Debate*, `arXiv:2610.02557` (2026).
-/

public section

namespace Papers.arxiv_2610_02557

open PaperLib
open PaperLib.QueryComplexity
open scoped BigOperators

/-! ### Section 3.1: Complexity-Theoretic Framework of AI Debate -/

/-- Human-judgment oracle `O : {0, 1}^n → {0, 1}` mapping each length-`n` binary question `u` to a
Boolean human judgment (Section 3.1). -/
abbrev HumanOracle (n : ℕ) : Type :=
  Cslib.BitString n → Bool

/-- Decision problem / language `L : {0, 1}^n → {0, 1}` on length-`n` binary inputs (Section 3.1).
-/
abbrev DecisionLanguage (n : ℕ) : Type :=
  Cslib.BooleanFunction n

/-! ### Section 3.2: One-Step Aggregators (Definition 3.1) -/

/-- **One-step aggregator** (Definition 3.1, `prelims.tex:18-24`): a width-`q` one-step aggregator
`M_D` for a decision language `L : {0, 1}^n → {0, 1}` takes a problem instance `x ∈ {0, 1}^n`, a
tuple of `q` sub-problems `y ∈ ({0, 1}^n)^q`, and a tuple of `q` alleged answers `z ∈ {0, 1}^q`.
It returns `none` (`⊥`) if `(x, y)` is rejected and `some b` (`b ∈ {0, 1}`) if `(x, y)` is
accepted, where acceptance depends only on `(x, y)` and accepted decompositions satisfy
`M_D(x, y, (L(y_1), ..., L(y_q))) = L(x)`. -/
@[ext]
structure OneStepAggregator {n : ℕ} (q : ℕ) (L : DecisionLanguage n) where
  /-- Output of `M_D(x, y, z)`, with `none` representing `⊥` (rejection of `(x, y)`) and `some b`
  representing acceptance with Boolean value `b`. -/
  eval : Cslib.BitString n → (Fin q → Cslib.BitString n) → (Fin q → Bool) → Option Bool
  /-- Acceptance/rejection of a one-step decomposition `(x, y)` is independent of `z`. -/
  isSome_eval_eq : ∀ (x : Cslib.BitString n) (y : Fin q → Cslib.BitString n)
    (z₁ z₂ : Fin q → Bool), (eval x y z₁).isSome = (eval x y z₂).isSome
  /-- If `M_D` accepts `(x, y)`, then feeding the true answers `z_i = L(y_i)` yields `some (L x)`.
  -/
  eval_true_answers : ∀ (x : Cslib.BitString n) (y : Fin q → Cslib.BitString n)
    (z : Fin q → Bool), (eval x y z).isSome = true → eval x y (fun i ↦ L (y i)) = some (L x)

namespace OneStepAggregator

variable {n q : ℕ} {L : DecisionLanguage n}

/-- Predicate recording that `M_D` accepts the one-step decomposition `(x, y)` (does not output
`⊥`). -/
def Accepts (M_D : OneStepAggregator q L) (x : Cslib.BitString n)
    (y : Fin q → Cslib.BitString n) : Prop :=
  (M_D.eval x y (fun _ ↦ false)).isSome = true

/-- Acceptance of `(x, y)` can be tested at any answer vector `z`. -/
theorem accepts_iff_isSome (M_D : OneStepAggregator q L) (x : Cslib.BitString n)
    (y : Fin q → Cslib.BitString n) (z : Fin q → Bool) :
    M_D.Accepts x y ↔ (M_D.eval x y z).isSome = true := by
  rw [Accepts, M_D.isSome_eval_eq x y (fun _ ↦ false) z]

/-- Rejection (`¬ M_D.Accepts x y`) means `M_D(x, y, z) = ⊥` (`none`) for every `z`. -/
theorem not_accepts_iff_eq_none (M_D : OneStepAggregator q L) (x : Cslib.BitString n)
    (y : Fin q → Cslib.BitString n) :
    ¬ M_D.Accepts x y ↔ ∀ z : Fin q → Bool, M_D.eval x y z = none := by
  constructor
  · intro hnot z
    cases h : M_D.eval x y z with
    | none => rfl
    | some b => exact (hnot ((M_D.accepts_iff_isSome x y z).mpr (by simp [h]))).elim
  · intro hall hacc
    rw [Accepts, hall (fun _ ↦ false)] at hacc
    cases hacc

/-- Any `some b` evaluation witnesses `M_D.Accepts x y`. -/
theorem accepts_of_eval_eq_some {M_D : OneStepAggregator q L} {x : Cslib.BitString n}
    {y : Fin q → Cslib.BitString n} {z : Fin q → Bool} {b : Bool}
    (h : M_D.eval x y z = some b) : M_D.Accepts x y := by
  rw [M_D.accepts_iff_isSome x y z, h]
  rfl

/-- On an accepted decomposition `(x, y)`, feeding the true sub-problem answers `z_i = L(y_i)`
produces `some (L x)`. -/
theorem eval_true_of_accepts {M_D : OneStepAggregator q L} {x : Cslib.BitString n}
    {y : Fin q → Cslib.BitString n} (h : M_D.Accepts x y) :
    M_D.eval x y (fun i ↦ L (y i)) = some (L x) :=
  M_D.eval_true_answers x y (fun _ ↦ false) h

/-- Induced total Boolean aggregation function `M_D(x, y, ·) : {0, 1}^q → {0, 1}` on answer vectors
`z` (defaulting to `false` only on rejected `(x, y)` where `M_D` outputs `⊥`). -/
@[expose]
def localFunc (M_D : OneStepAggregator q L) (x : Cslib.BitString n)
    (y : Fin q → Cslib.BitString n) (z : Fin q → Bool) : Bool :=
  (M_D.eval x y z).getD false

/-- Whenever `M_D` accepts `(x, y)`, `M_D.eval x y z = some (M_D.localFunc x y z)` for all `z`. -/
theorem eval_eq_some_localFunc_of_accepts {M_D : OneStepAggregator q L} {x : Cslib.BitString n}
    {y : Fin q → Cslib.BitString n} (h : M_D.Accepts x y) (z : Fin q → Bool) :
    M_D.eval x y z = some (M_D.localFunc x y z) := by
  have hisSome : (M_D.eval x y z).isSome = true := (M_D.accepts_iff_isSome x y z).mp h
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hisSome
  simp [localFunc, hb]

/-- Whenever `M_D.eval x y z = some b`, `M_D.localFunc x y z = b`. -/
theorem localFunc_eq_of_eval_eq_some {M_D : OneStepAggregator q L} {x : Cslib.BitString n}
    {y : Fin q → Cslib.BitString n} {z : Fin q → Bool} {b : Bool}
    (h : M_D.eval x y z = some b) : M_D.localFunc x y z = b := by
  simp [localFunc, h]

/-- Whenever `M_D` accepts `(x, y)`, `M_D.localFunc x y (fun i ↦ L (y i)) = L x`. -/
theorem localFunc_true_of_accepts {M_D : OneStepAggregator q L} {x : Cslib.BitString n}
    {y : Fin q → Cslib.BitString n} (h : M_D.Accepts x y) :
    M_D.localFunc x y (fun i ↦ L (y i)) = L x :=
  localFunc_eq_of_eval_eq_some (eval_true_of_accepts h)

/-- Construct a `OneStepAggregator` from a Boolean acceptance test `acceptXY` on decompositions
`(x, y)` and a Boolean combination rule `combine`, provided accepted decompositions satisfy
`combine x y (fun i ↦ L (y i)) = L x`. -/
@[expose]
def ofRule (acceptXY : Cslib.BitString n → (Fin q → Cslib.BitString n) → Bool)
    (combine : Cslib.BitString n → (Fin q → Cslib.BitString n) → (Fin q → Bool) → Bool)
    (hcorrect : ∀ x y, acceptXY x y = true → combine x y (fun i ↦ L (y i)) = L x) :
    OneStepAggregator q L where
  eval x y z := if acceptXY x y then some (combine x y z) else none
  isSome_eval_eq x y z₁ z₂ := by
    cases acceptXY x y <;> rfl
  eval_true_answers x y z hz := by
    cases hacc : acceptXY x y
    · simp [hacc] at hz
    · simp [hcorrect x y hacc]

end OneStepAggregator

/-- The `q`-ary Boolean `AND` function `AND_q(z) = ⋀_{i=1}^q z_i`. -/
def boolAnd (q : ℕ) (z : Fin q → Bool) : Bool :=
  decide (∀ i : Fin q, z i = true)

/-- Evaluation characterization for `boolAnd`: `boolAnd q z = true ↔ ∀ i, z i = true`. -/
@[simp]
theorem boolAnd_eq_true_iff {q : ℕ} {z : Fin q → Bool} :
    boolAnd q z = true ↔ ∀ i : Fin q, z i = true :=
  decide_eq_true_iff

/-- The `q`-ary strict majority vote function `Majority_q(z) = 1` iff strictly more than `q / 2`
coordinates of `z` equal `true` (`2 * |{i : z_i = 1}| > q`). -/
def strictMajority (q : ℕ) (z : Fin q → Bool) : Bool :=
  decide (q < 2 * (Finset.univ.filter fun i : Fin q ↦ z i = true).card)

/-- Evaluation characterization for `strictMajority`. -/
@[simp]
theorem strictMajority_eq_true_iff {q : ℕ} {z : Fin q → Bool} :
    strictMajority q z = true ↔
      q < 2 * (Finset.univ.filter fun i : Fin q ↦ z i = true).card :=
  decide_eq_true_iff

/-- Canonical width-`q` `AND` one-step aggregator (`prelims.tex:26`) equipped with a decomposition
filter `acceptXY` ensuring soundness on accepted decompositions. -/
@[expose]
def andAggregator {n : ℕ} (q : ℕ) (L : DecisionLanguage n)
    (acceptXY : Cslib.BitString n → (Fin q → Cslib.BitString n) → Bool)
    (hcorrect : ∀ x y, acceptXY x y = true → boolAnd q (fun i ↦ L (y i)) = L x) :
    OneStepAggregator q L :=
  OneStepAggregator.ofRule acceptXY (fun _ _ z ↦ boolAnd q z) hcorrect

/-- Canonical width-`q` strict-majority one-step aggregator (`prelims.tex:26`) equipped with a
decomposition filter `acceptXY` ensuring soundness on accepted decompositions. -/
@[expose]
def strictMajorityAggregator {n : ℕ} (q : ℕ) (L : DecisionLanguage n)
    (acceptXY : Cslib.BitString n → (Fin q → Cslib.BitString n) → Bool)
    (hcorrect : ∀ x y, acceptXY x y = true → strictMajority q (fun i ↦ L (y i)) = L x) :
    OneStepAggregator q L :=
  OneStepAggregator.ofRule acceptXY (fun _ _ z ↦ strictMajority q z) hcorrect

/-! ### Section 3.2: Decomposition Trees (Definition 3.2) -/

/-- Syntactic depth-`d`, width-`q` decomposition tree whose nodes carry problem instances in
`{0, 1}^n` and whose leaves (at level `0`) carry base-case oracle queries in `{0, 1}^n`. -/
inductive DecompTree (n q : ℕ) : ℕ → Type
  | leaf (inst : Cslib.BitString n) (query : Cslib.BitString n) : DecompTree n q 0
  | node {d : ℕ} (inst : Cslib.BitString n) (children : Fin q → DecompTree n q d) :
      DecompTree n q (d + 1)

/-- Address of an arbitrary node (at any level `k ∈ {0, ..., d}`) in a depth-`d`, width-`q` tree.
-/
inductive NodeAddr (q : ℕ) : ℕ → Type
  | leaf : NodeAddr q 0
  | root {d : ℕ} : NodeAddr q (d + 1)
  | child {d : ℕ} (i : Fin q) (u : NodeAddr q d) : NodeAddr q (d + 1)

/-- Address of an internal (non-leaf, level `k > 0`) node in a depth-`d`, width-`q` tree. -/
inductive InternalAddr (q : ℕ) : ℕ → Type
  | root {d : ℕ} : InternalAddr q (d + 1)
  | child {d : ℕ} (i : Fin q) (u : InternalAddr q d) : InternalAddr q (d + 1)

/-- Address of a leaf (level `k = 0`) node in a depth-`d`, width-`q` tree, represented as the tuple
of `d` child choices `Fin d → Fin q` from the root to the leaf. -/
abbrev LeafAddr (q d : ℕ) : Type :=
  Fin d → Fin q

/-- A depth-`d`, width-`q` decomposition tree has exactly `q ^ d` leaves (`prelims.tex:47`). -/
theorem card_leafAddr (q d : ℕ) : Fintype.card (LeafAddr q d) = q ^ d := by
  simp [LeafAddr]

/-- Embed a child path `Fin d → Fin q` under branch `i : Fin q` into `LeafAddr q (d + 1)`. -/
@[expose]
def LeafAddr.cons {q d : ℕ} (i : Fin q) (ℓ : LeafAddr q d) : LeafAddr q (d + 1) :=
  Fin.cons i ℓ

/-- Equivalence `(Fin q × LeafAddr q d) ≃ LeafAddr q (d + 1)` splitting the top branch choice. -/
@[expose]
def leafAddrSuccEquiv (q d : ℕ) : (Fin q × LeafAddr q d) ≃ LeafAddr q (d + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun ℓ := (ℓ 0, Fin.tail ℓ)
  left_inv p := by simp
  right_inv ℓ := Fin.cons_self_tail ℓ

/-- Level `k ∈ {0, ..., d}` of a node address `u : NodeAddr q d` (`d` at the root, `0` at leaves).
-/
@[expose]
def NodeAddr.level {q : ℕ} : {d : ℕ} → NodeAddr q d → ℕ
  | 0, .leaf => 0
  | d + 1, .root => d + 1
  | _ + 1, .child _ u => u.level

/-- Every node in a depth-`d` tree has level at most `d`. -/
theorem NodeAddr.level_le {q : ℕ} : {d : ℕ} → (u : NodeAddr q d) → u.level ≤ d
  | 0, .leaf => le_rfl
  | _ + 1, .root => le_rfl
  | _ + 1, .child _ u => (u.level_le).trans (Nat.le_succ _)

/-- Embed an internal node address into `NodeAddr`. -/
@[expose]
def InternalAddr.toNode {q : ℕ} : {d : ℕ} → InternalAddr q d → NodeAddr q d
  | _ + 1, .root => .root
  | _ + 1, .child i u => .child i u.toNode

/-- Every internal node has strictly positive level `0 < k`. -/
theorem InternalAddr.level_pos {q : ℕ} : {d : ℕ} → (u : InternalAddr q d) → 0 < u.toNode.level
  | _ + 1, .root => Nat.succ_pos _
  | _ + 1, .child _ u => u.level_pos

/-- Embed a leaf address into `NodeAddr`. -/
@[expose]
def LeafAddr.toNode {q : ℕ} : {d : ℕ} → LeafAddr q d → NodeAddr q d
  | 0, _ => .leaf
  | _ + 1, ℓ => .child (ℓ 0) (LeafAddr.toNode (Fin.tail ℓ))

/-- Every leaf node has level `0`. -/
@[simp]
theorem LeafAddr.toNode_level {q : ℕ} : {d : ℕ} → (ℓ : LeafAddr q d) → (LeafAddr.toNode ℓ).level = 0
  | 0, _ => rfl
  | _ + 1, ℓ => LeafAddr.toNode_level (Fin.tail ℓ)

/-- The `i`-th child node address of an internal node `u : InternalAddr q d`. -/
@[expose]
def InternalAddr.childNode {q : ℕ} : {d : ℕ} → InternalAddr q d → Fin q → NodeAddr q d
  | 1, .root, i => .child i .leaf
  | _ + 2, .root, i => .child i .root
  | _ + 1, .child j u, i => .child j (u.childNode i)

/-- Child node of `.root` in a depth-`1` tree is `.child i .leaf`. -/
theorem InternalAddr.childNode_root_one {q : ℕ} (i : Fin q) :
    (InternalAddr.root : InternalAddr q 1).childNode i = .child i .leaf :=
  rfl

/-- Child node of `.root` in a depth-`(d + 2)` tree is `.child i .root`. -/
theorem InternalAddr.childNode_root_succ {q d : ℕ} (i : Fin q) :
    (InternalAddr.root : InternalAddr q (d + 2)).childNode i = .child i .root :=
  rfl

namespace DecompTree

variable {n q : ℕ}

/-- Problem instance `x̂_root` stored at the root of `T` (at level `d`). -/
@[expose]
def rootInstance : {d : ℕ} → DecompTree n q d → Cslib.BitString n
  | 0, .leaf inst _ => inst
  | _ + 1, .node inst _ => inst

/-- Direct access to the `i`-th child subtree of a positive-depth tree `T : DecompTree n q (d + 1)`.
-/
@[expose]
def childSubtree {d : ℕ} : DecompTree n q (d + 1) → Fin q → DecompTree n q d
  | .node _ children, i => children i

/-- Problem instance `x̂_u` stored at an arbitrary node `u : NodeAddr q d`. -/
@[expose]
def nodeInstance : {d : ℕ} → DecompTree n q d → NodeAddr q d → Cslib.BitString n
  | 0, .leaf inst _, .leaf => inst
  | _ + 1, .node inst _, .root => inst
  | _ + 1, .node _ children, .child i u => (children i).nodeInstance u

/-- Problem instance `x̂_u` stored at an internal node `u : InternalAddr q d`. -/
@[expose]
def internalInstance : {d : ℕ} → DecompTree n q d → InternalAddr q d → Cslib.BitString n
  | _ + 1, .node inst _, .root => inst
  | _ + 1, .node _ children, .child i u => (children i).internalInstance u

/-- Tuple of `q` child problem instances `y_u = (y_{u,1}, ..., y_{u,q})` of an internal node `u`. -/
@[expose]
def childInstances : {d : ℕ} → DecompTree n q d → InternalAddr q d → (Fin q → Cslib.BitString n)
  | _ + 1, .node _ children, .root => fun i ↦ (children i).rootInstance
  | _ + 1, .node _ children, .child i u => (children i).childInstances u

/-- Problem instance `x̂_ℓ` stored at a leaf `ℓ : LeafAddr q d`. -/
@[expose]
def leafInstance : {d : ℕ} → DecompTree n q d → LeafAddr q d → Cslib.BitString n
  | 0, .leaf inst _, _ => inst
  | _ + 1, .node _ children, ℓ => (children (ℓ 0)).leafInstance (Fin.tail ℓ)

/-- Base-case oracle query `q_ℓ ∈ {0, 1}^n` stored at a leaf `ℓ : LeafAddr q d`. -/
@[expose]
def leafQuery : {d : ℕ} → DecompTree n q d → LeafAddr q d → Cslib.BitString n
  | 0, .leaf _ q₀, _ => q₀
  | _ + 1, .node _ children, ℓ => (children (ℓ 0)).leafQuery (Fin.tail ℓ)

/-- At a depth-`0` leaf tree, `leafQuery` returns the stored query `q₀`. -/
theorem leafQuery_leaf (inst q₀ : Cslib.BitString n) (ℓ : LeafAddr q 0) :
    (DecompTree.leaf inst q₀ : DecompTree n q 0).leafQuery ℓ = q₀ :=
  rfl

/-- `internalInstance` agrees with `nodeInstance` via `InternalAddr.toNode`. -/
@[simp]
theorem nodeInstance_toNode_internal : {d : ℕ} → (T : DecompTree n q d) → (u : InternalAddr q d) →
    T.nodeInstance u.toNode = T.internalInstance u
  | _ + 1, .node _ _, .root => rfl
  | _ + 1, .node _ children, .child i u => nodeInstance_toNode_internal (children i) u

/-- `leafInstance` agrees with `nodeInstance` via `LeafAddr.toNode`. -/
@[simp]
theorem nodeInstance_toNode_leaf : {d : ℕ} → (T : DecompTree n q d) → (ℓ : LeafAddr q d) →
    T.nodeInstance (LeafAddr.toNode ℓ) = T.leafInstance ℓ
  | 0, .leaf _ _, _ => rfl
  | _ + 1, .node _ children, ℓ => nodeInstance_toNode_leaf (children (ℓ 0)) (Fin.tail ℓ)

/-- `childInstances` agrees with `nodeInstance` at `u.childNode i`. -/
theorem nodeInstance_childNode : {d : ℕ} → (T : DecompTree n q d) → (u : InternalAddr q d) →
    (i : Fin q) → T.nodeInstance (u.childNode i) = T.childInstances u i
  | 1, .node _ children, .root, i => by
    rcases h : children i with ⟨inst', q'⟩
    simp [InternalAddr.childNode, nodeInstance, childInstances, rootInstance, h]
  | _ + 2, .node _ children, .root, i => by
    rcases h : children i with ⟨inst', ch'⟩
    simp [InternalAddr.childNode, nodeInstance, childInstances, rootInstance, h]
  | _ + 2, .node _ children, .child j u, i =>
    nodeInstance_childNode (children j) u i

/-- Every node address `u : NodeAddr q d` is either an internal node or a leaf node. -/
theorem eq_internal_or_eq_leaf : {d : ℕ} → (u : NodeAddr q d) →
    (∃ v : InternalAddr q d, u = v.toNode) ∨ (∃ ℓ : LeafAddr q d, u = LeafAddr.toNode ℓ)
  | 0, .leaf => Or.inr ⟨fun j ↦ Fin.elim0 j, rfl⟩
  | _ + 1, .root => Or.inl ⟨.root, rfl⟩
  | _ + 1, .child i u => by
    rcases eq_internal_or_eq_leaf u with ⟨v, rfl⟩ | ⟨ℓ, rfl⟩
    · exact Or.inl ⟨.child i v, rfl⟩
    · refine Or.inr ⟨Fin.cons i ℓ, ?_⟩
      simp [LeafAddr.toNode]

end DecompTree

/-- **Decomposition tree validity** (Definition 3.2, `prelims.tex:36-45`): `T` is a valid depth-`d`,
width-`q` decomposition tree for input `x ∈ {0, 1}^n` with respect to `L`, `O`, and `M_D` when:
1. the root node at level `d` corresponds to `x`;
2. every non-leaf node `u` satisfies
   `M_D(x̂_u, y_u, (L(y_{u,1}), ..., L(y_{u,q}))) = some (L(x̂_u))`
   (in particular `M_D` accepts `(x̂_u, y_u)`);
3. every leaf node `ℓ` at level `0` satisfies `L(x̂_ℓ) = O(q_ℓ)`. -/
@[expose]
def IsDecompositionTree {n q d : ℕ} (L : DecisionLanguage n) (O : HumanOracle n)
    (M_D : OneStepAggregator q L) (x : Cslib.BitString n) (T : DecompTree n q d) : Prop :=
  T.rootInstance = x ∧
  (∀ u : InternalAddr q d,
    M_D.eval (T.internalInstance u) (T.childInstances u)
      (fun i ↦ L (T.childInstances u i)) = some (L (T.internalInstance u))) ∧
  (∀ ℓ : LeafAddr q d, L (T.leafInstance ℓ) = O (T.leafQuery ℓ))

/-- At depth `0`, `DecompTree.leaf inst q₀` is a valid decomposition tree for `x` iff `inst = x` and
`L x = O q₀`. -/
theorem isDecompositionTree_leaf_iff {n q : ℕ} {L : DecisionLanguage n} {O : HumanOracle n}
    {M_D : OneStepAggregator q L} {x inst q₀ : Cslib.BitString n} :
    IsDecompositionTree L O M_D x (DecompTree.leaf inst q₀) ↔ inst = x ∧ L inst = O q₀ := by
  constructor
  · rintro ⟨hroot, _, hleaf⟩
    exact ⟨hroot, hleaf (fun i ↦ Fin.elim0 i)⟩
  · rintro ⟨rfl, hleaf⟩
    refine ⟨rfl, ?_, fun _ ↦ hleaf⟩
    intro u
    nomatch u

/-- At depth `d + 1`, `DecompTree.node inst children` is a valid decomposition tree for `x` iff
`inst = x`, `M_D` aggregates the true child answers to `some (L x)` at the root, and each child
subtree `children i` is a valid depth-`d` decomposition tree for `(children i).rootInstance`. -/
theorem isDecompositionTree_node_iff {n q d : ℕ} {L : DecisionLanguage n} {O : HumanOracle n}
    {M_D : OneStepAggregator q L} {x inst : Cslib.BitString n}
    {children : Fin q → DecompTree n q d} :
    IsDecompositionTree L O M_D x (DecompTree.node inst children) ↔
      inst = x ∧
      M_D.eval inst (fun i ↦ (children i).rootInstance)
        (fun i ↦ L ((children i).rootInstance)) = some (L inst) ∧
      ∀ i : Fin q, IsDecompositionTree L O M_D ((children i).rootInstance) (children i) := by
  constructor
  · rintro ⟨hroot, hint, hleaf⟩
    refine ⟨hroot, hint .root, fun i ↦ ⟨rfl, fun u ↦ hint (.child i u), fun ℓ ↦ ?_⟩⟩
    simpa [DecompTree.leafInstance, DecompTree.leafQuery] using hleaf (Fin.cons i ℓ)
  · rintro ⟨rfl, hroot_eval, hchildren⟩
    refine ⟨rfl, ?_, ?_⟩
    · intro u
      cases u with
      | root => exact hroot_eval
      | child i u => exact (hchildren i).2.1 u
    · intro ℓ
      exact (hchildren (ℓ 0)).2.2 (Fin.tail ℓ)

/-- In any valid decomposition tree `T`, `M_D` accepts `(x̂_u, y_u)` at every internal node `u`. -/
theorem IsDecompositionTree.accepts_internal {n q d : ℕ} {L : DecisionLanguage n}
    {O : HumanOracle n} {M_D : OneStepAggregator q L} {x : Cslib.BitString n}
    {T : DecompTree n q d} (hT : IsDecompositionTree L O M_D x T) (u : InternalAddr q d) :
    M_D.Accepts (T.internalInstance u) (T.childInstances u) :=
  OneStepAggregator.accepts_of_eval_eq_some (hT.2.1 u)

/-! ### Section 3.3: Fractional Block Sensitivity and Its Dual (Definitions 3.3 & 3.4) -/

/-- Flipped bit-string `x^B` obtained from `x ∈ {0, 1}^n` by flipping all coordinates in `B ⊆ [n]`
(Definition 3.3, `prelims.tex:58-64`), recalling `PaperLib.QueryComplexity.flipCoords`. -/
noncomputable abbrev flipBitSet {n : ℕ} (B : Finset (Fin n)) (x : Cslib.BitString n) :
    Cslib.BitString n :=
  PaperLib.QueryComplexity.flipCoords B x

/-- Sensitive block predicate `f(x^B) ≠ f(x)` for `f : {0, 1}^n → {0, 1}` at `x ∈ {0, 1}^n`
(Definition 3.3, `prelims.tex:65`), recalling `PaperLib.QueryComplexity.IsSensitiveCoordSet`. -/
abbrev IsSensitiveBlockAt {n : ℕ} (f : Cslib.BooleanFunction n) (x : Cslib.BitString n)
    (B : Finset (Fin n)) : Prop :=
  PaperLib.QueryComplexity.IsSensitiveCoordSet f x B

/-- Finite family `S_x(f)` of all sensitive blocks for `f` at `x` (Definition 3.3,
`prelims.tex:65`), recalling `PaperLib.QueryComplexity.sensitiveCoordSets`. -/
noncomputable abbrev sensitiveBlockFamily {n : ℕ} (f : Cslib.BooleanFunction n)
    (x : Cslib.BitString n) : Finset (Finset (Fin n)) :=
  PaperLib.QueryComplexity.sensitiveCoordSets f x

/-- Membership characterization for `sensitiveBlockFamily`: `B ∈ sensitiveBlockFamily f x` iff
flipping `B` flips `f x`. -/
theorem mem_sensitiveBlockFamily {n : ℕ} {f : Cslib.BooleanFunction n}
    {x : Cslib.BitString n} {B : Finset (Fin n)} :
    B ∈ sensitiveBlockFamily f x ↔ f (flipCoords B x) ≠ f x :=
  PaperLib.QueryComplexity.mem_sensitiveCoordSets

/-- **Fractional block sensitivity** `fbs_x(f)` at `x` (Definition 3.3, `prelims.tex:67-75`),
recalling `PaperLib.QueryComplexity.fractionalBlockSensitivityAt`. -/
noncomputable abbrev fbsAt {n : ℕ} (f : Cslib.BooleanFunction n) (x : Cslib.BitString n) : ℝ :=
  PaperLib.QueryComplexity.fractionalBlockSensitivityAt f x

/-- **Fractional block sensitivity** `fbs(f) = max_{x ∈ {0, 1}^n} fbs_x(f)` (Definition 3.3,
`prelims.tex:76-79`), recalling `PaperLib.QueryComplexity.fractionalBlockSensitivity`. -/
noncomputable abbrev fbs {n : ℕ} (f : Cslib.BooleanFunction n) : ℝ :=
  PaperLib.QueryComplexity.fractionalBlockSensitivity f

/-- **Dual of fractional block sensitivity** at `x` (Definition 3.4, `prelims.tex:82-98`),
minimizing `∑_{i=1}^n t_i` subject to `t_i ≥ 0` and `∑_{i ∈ B} t_i ≥ 1` for all `B ∈ S_x(f)`,
recalling `PaperLib.QueryComplexity.fractionalCertificateComplexityAt`. -/
noncomputable abbrev dualFbsAt {n : ℕ} (f : Cslib.BooleanFunction n) (x : Cslib.BitString n) : ℝ :=
  PaperLib.QueryComplexity.fractionalCertificateComplexityAt f x

/-- **Strong duality for fractional block sensitivity** (`prelims.tex:102`): the primal value
`fbsAt f x` equals the dual optimum `dualFbsAt f x`. -/
theorem fbsAt_eq_dualFbsAt {n : ℕ} (f : Cslib.BooleanFunction n) (x : Cslib.BitString n) :
    fbsAt f x = dualFbsAt f x :=
  PaperLib.QueryComplexity.fractionalBlockSensitivityAt_eq_fractionalCertificateComplexityAt f x

/-- Attainment of the dual LP for fractional block sensitivity (Definition 3.4): there exists a
nonnegative weight vector `t : Fin n → ℝ` covering every sensitive block with weight `≥ 1` and
achieving `∑ i, t i = fbsAt f x`. -/
theorem exists_optimal_dualFbsAt {n : ℕ} (f : Cslib.BooleanFunction n) (x : Cslib.BitString n) :
    ∃ t : Fin n → ℝ, IsFractionalCertificate f x t ∧ (∑ i : Fin n, t i) = fbsAt f x :=
  PaperLib.QueryComplexity.exists_optimal_fractionalCertificate f x

/-! ### Section 3.3 & Section 2 Footnote 2: Canonical Examples and Robustness Bound -/

/-- The all-ones (`true`) bit-string `1^n ∈ {0, 1}^n`. -/
@[expose]
def allTrueBits (n : ℕ) : Cslib.BitString n :=
  fun _ ↦ true

/-- **Boolean `AND` fractional block sensitivity example** (`prelims.tex:55`): on the all-ones input
`1^n`, `fbs_{1^n}(AND_n) = n`. -/
theorem fbsAt_boolAnd_allTrue (n : ℕ) :
    fbsAt (boolAnd n) (allTrueBits n) = (n : ℝ) := by
  apply le_antisymm
  · simpa using fractionalBlockSensitivityAt_le_card (boolAnd n) (allTrueBits n)
  · let emb : Fin n ↪ Cslib.QueryComplexity.Block n :=
      ⟨fun i ↦ ({i} : Finset (Fin n)), fun _ _ h ↦ Finset.singleton_injective h⟩
    let F : Finset (Cslib.QueryComplexity.Block n) := Finset.univ.map emb
    have hfam : Cslib.QueryComplexity.IsSensitiveFamily (boolAnd n) (allTrueBits n) F := by
      refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hB
        change boolAnd n (Cslib.BitString.flipBlock {i} (allTrueBits n)) ≠
          boolAnd n (allTrueBits n)
        have hfalse : boolAnd n (Cslib.BitString.flipBlock {i} (allTrueBits n)) = false := by
          rw [Bool.eq_false_iff, Ne, boolAnd_eq_true_iff]
          intro hall
          have hi := hall i
          rw [Cslib.BitString.flipBlock_apply_of_mem (Finset.mem_singleton_self i),
            allTrueBits] at hi
          cases hi
        have htrue : boolAnd n (allTrueBits n) = true :=
          boolAnd_eq_true_iff.mpr fun _ ↦ rfl
        rw [hfalse, htrue]
        decide
      · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hB₁
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hB₂
        have hij : i ≠ j := fun h ↦ hne (congrArg emb h)
        change Disjoint {i} {j}
        exact Finset.disjoint_singleton.mpr hij
    have hcard_F : F.card = n := by
      simp [F]
    have hnat : n ≤ Cslib.QueryComplexity.blockSensitivityAt (boolAnd n) (allTrueBits n) := by
      calc
        n = F.card := hcard_F.symm
        _ ≤ Cslib.QueryComplexity.blockSensitivityAt (boolAnd n) (allTrueBits n) :=
          Cslib.QueryComplexity.card_le_blockSensitivityAt hfam
    have hbs : (n : ℝ) ≤ (Cslib.QueryComplexity.blockSensitivityAt (boolAnd n) (allTrueBits n) :
        ℝ) := by
      exact_mod_cast hnat
    exact hbs.trans (blockSensitivityAt_le_fractionalBlockSensitivityAt (boolAnd n) (allTrueBits n))

/-- Bit-string of length `6 * k` in which the first `4 * k` (`2 / 3`) bits are `true` (`1`) and the
remaining `2 * k` (`1 / 3`) bits are `false` (`0`) (`prelims.tex:53`). -/
def twoThirdsOnes (k : ℕ) : Cslib.BitString (6 * k) :=
  fun i ↦ decide (i.val < 4 * k)

/-- Coordinate evaluation of `twoThirdsOnes k`. -/
theorem twoThirdsOnes_apply (k : ℕ) (i : Fin (6 * k)) :
    twoThirdsOnes k i = decide (i.val < 4 * k) := by
  rfl

private theorem card_filter_lt_six_mul {k m : ℕ} (hm : m ≤ 6 * k) :
    (Finset.univ.filter fun i : Fin (6 * k) ↦ i.val < m).card = m := by
  let emb : Fin m ↪ Fin (6 * k) :=
    ⟨fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩,
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hEq : (Finset.univ.filter fun i : Fin (6 * k) ↦ i.val < m) = Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    refine ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, ?_⟩
    rintro ⟨j, rfl⟩
    exact j.isLt
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem card_filter_interval_six_mul {k a b : ℕ} (hab : a ≤ b) (hb : b ≤ 6 * k) :
    (Finset.univ.filter fun i : Fin (6 * k) ↦ a ≤ i.val ∧ i.val < b).card = b - a := by
  let emb : Fin (b - a) ↪ Fin (6 * k) :=
    ⟨fun j ↦ ⟨a + j.val, by omega⟩, fun u v h ↦ Fin.ext (by
      have hv : a + u.val = a + v.val := by simpa using congrArg Fin.val h
      omega)⟩
  have hEq : (Finset.univ.filter fun i : Fin (6 * k) ↦ a ≤ i.val ∧ i.val < b) =
      Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    constructor
    · rintro ⟨hai, hib⟩
      refine ⟨⟨i.val - a, by omega⟩, Fin.ext ?_⟩
      change a + (i.val - a) = i.val
      omega
    · rintro ⟨j, rfl⟩
      have hj : j.val < b - a := j.isLt
      change a ≤ a + j.val ∧ a + j.val < b
      omega
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- On `twoThirdsOnes k` (`k ≥ 1`), `strictMajority (6 * k)` evaluates to `true`. -/
theorem strictMajority_twoThirdsOnes {k : ℕ} (hk : 0 < k) :
    strictMajority (6 * k) (twoThirdsOnes k) = true := by
  rw [strictMajority_eq_true_iff]
  have hsub : (Finset.univ.filter fun i : Fin (6 * k) ↦ twoThirdsOnes k i = true) =
      Finset.univ.filter fun i : Fin (6 * k) ↦ i.val < 4 * k := by
    ext i
    simp [twoThirdsOnes]
  rw [hsub, card_filter_lt_six_mul (by omega)]
  omega

/-- **Strict `Majority` fractional block sensitivity example** (`prelims.tex:53`): on a string of
length `6 * k` (`k ≥ 1`) whose first `4 * k` (`2 / 3`) bits are `1` and remaining `2 * k` (`1 / 3`)
bits are `0`, `fbs_x(Majority_{6k}) = 4`. -/
theorem fbsAt_strictMajority_twoThirds {k : ℕ} (hk : 0 < k) :
    fbsAt (strictMajority (6 * k)) (twoThirdsOnes k) = 4 := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let Ones : Finset (Fin (6 * k)) := Finset.univ.filter fun i : Fin (6 * k) ↦ i.val < 4 * k
  have hOnes_card : Ones.card = 4 * k := card_filter_lt_six_mul (by omega)
  apply le_antisymm
  · -- Upper bound `≤ 4` via dual certificate assigning `1 / k` to the `4 * k` ones and `0` to zeros
    let t : Fin (6 * k) → ℝ := fun i ↦ if i ∈ Ones then (k : ℝ)⁻¹ else 0
    have ht : IsFractionalCertificate (strictMajority (6 * k)) (twoThirdsOnes k) t := by
      refine ⟨fun i ↦ by dsimp only [t]; split_ifs <;> positivity, fun B hB ↦ ?_⟩
      have hsens : IsSensitiveCoordSet (strictMajority (6 * k)) (twoThirdsOnes k) B :=
        mem_sensitiveCoordSets.mp hB
      let B₁ : Finset (Fin (6 * k)) := B.filter (· ∈ Ones)
      have hk_le : k ≤ B₁.card := by
        by_contra hlt
        have hrem_sub : Ones \ B₁ ⊆
            Finset.univ.filter
              (fun i : Fin (6 * k) ↦ flipCoords B (twoThirdsOnes k) i = true) := by
          intro i hi
          obtain ⟨hiO, hiB₁⟩ := Finset.mem_sdiff.mp hi
          have hiB : i ∉ B := fun h ↦ hiB₁ (Finset.mem_filter.mpr ⟨h, hiO⟩)
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ i, ?_⟩
          rw [flipCoords_apply_of_notMem hiB]
          simpa [Ones, twoThirdsOnes] using hiO
        have hB₁_sub : B₁ ⊆ Ones := fun i hi ↦ (Finset.mem_filter.mp hi).2
        have hsdiff_card : (Ones \ B₁).card = 4 * k - B₁.card := by
          rw [Finset.card_sdiff_of_subset hB₁_sub, hOnes_card]
        have htrue_card :
            4 * k - B₁.card ≤
              (Finset.univ.filter
                (fun i : Fin (6 * k) ↦ flipCoords B (twoThirdsOnes k) i = true)).card := by
          rw [← hsdiff_card]
          exact Finset.card_le_card hrem_sub
        have hflip_true : strictMajority (6 * k) (flipCoords B (twoThirdsOnes k)) = true := by
          rw [strictMajority_eq_true_iff]
          omega
        exact hsens (hflip_true.trans (strictMajority_twoThirdsOnes hk).symm)
      have hsum_B : ∑ i ∈ B, t i = (B₁.card : ℝ) * (k : ℝ)⁻¹ := by
        simp only [t, ← Finset.sum_filter, B₁, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_B]
      calc
        (1 : ℝ) = (k : ℝ) * (k : ℝ)⁻¹ := (mul_inv_cancel₀ hkR.ne').symm
        _ ≤ (B₁.card : ℝ) * (k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) (by positivity)
    refine (fractionalBlockSensitivityAt_le_sum ht).trans_eq ?_
    have hsum_all : ∑ i : Fin (6 * k), t i = (Ones.card : ℝ) * (k : ℝ)⁻¹ := by
      simp only [t, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_all, hOnes_card, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  · -- Lower bound `4 ≤` via 4 pairwise-disjoint sensitive blocks of `k` ones each
    let blockOf : Fin 4 → Cslib.QueryComplexity.Block (6 * k) := fun r ↦
      Finset.univ.filter fun i : Fin (6 * k) ↦ r.val * k ≤ i.val ∧ i.val < (r.val + 1) * k
    have hsucc_mul : ∀ r : Fin 4, (r.val + 1) * k = r.val * k + k :=
      fun r ↦ Nat.succ_mul r.val k
    have hr_bound : ∀ r : Fin 4, (r.val + 1) * k ≤ 4 * k :=
      fun r ↦ Nat.mul_le_mul_right k r.isLt
    have hblock_card : ∀ r : Fin 4, (blockOf r).card = k := fun r ↦ by
      have h1 : r.val * k ≤ (r.val + 1) * k := by rw [hsucc_mul r]; omega
      have h2 : (r.val + 1) * k ≤ 6 * k := (hr_bound r).trans (by omega)
      rw [card_filter_interval_six_mul h1 h2, hsucc_mul r]
      omega
    have hblock_inj : Function.Injective blockOf := by
      intro r₁ r₂ hEq
      by_contra hne
      have hidx_lt : r₁.val * k < 6 * k := by
        have := hr_bound r₁
        have := hsucc_mul r₁
        omega
      let idx : Fin (6 * k) := ⟨r₁.val * k, hidx_lt⟩
      have hmem₁ : idx ∈ blockOf r₁ := by
        simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and, idx, hsucc_mul r₁]
        omega
      have hmem₂ : idx ∈ blockOf r₂ := hEq ▸ hmem₁
      simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and, idx] at hmem₂
      have hr : r₁.val = r₂.val := by
        by_cases hlt : r₁.val < r₂.val
        · have : (r₁.val + 1) * k ≤ r₂.val * k := Nat.mul_le_mul_right k hlt
          have := hsucc_mul r₁
          omega
        · have hgt : r₂.val < r₁.val :=
            Nat.lt_of_le_of_ne (le_of_not_gt hlt) (fun h ↦ hne (Fin.ext h.symm))
          have : (r₂.val + 1) * k ≤ r₁.val * k := Nat.mul_le_mul_right k hgt
          omega
      exact hne (Fin.ext hr)
    let F : Finset (Cslib.QueryComplexity.Block (6 * k)) :=
      Finset.univ.map ⟨blockOf, hblock_inj⟩
    have hfam :
        Cslib.QueryComplexity.IsSensitiveFamily (strictMajority (6 * k)) (twoThirdsOnes k) F := by
      refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_⟩
      · obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hB
        change strictMajority (6 * k)
            (Cslib.BitString.flipBlock (blockOf r) (twoThirdsOnes k)) ≠
          strictMajority (6 * k) (twoThirdsOnes k)
        have hbr := hr_bound r
        have hones_flip :
            (Finset.univ.filter fun i : Fin (6 * k) ↦
              Cslib.BitString.flipBlock (blockOf r) (twoThirdsOnes k) i = true) =
            Ones \ blockOf r := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Ones, blockOf]
          by_cases hiB : r.val * k ≤ i.val ∧ i.val < (r.val + 1) * k
          · have hmem : i ∈ blockOf r := by
              simp [blockOf, hiB]
            rw [Cslib.BitString.flipBlock_apply_of_mem hmem]
            have hi4 : i.val < 4 * k := lt_of_lt_of_le hiB.2 hbr
            simp [twoThirdsOnes, hi4, hiB]
          · have hnotMem : i ∉ blockOf r := by
              simp [blockOf, hiB]
            rw [Cslib.BitString.flipBlock_apply_of_notMem hnotMem]
            simp [twoThirdsOnes, hiB]
        have hsub_ones : blockOf r ⊆ Ones := by
          intro i hi
          simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Ones, Finset.mem_filter, Finset.mem_univ, true_and]
          exact lt_of_lt_of_le hi.2 hbr
        have hcard_flip :
            (Finset.univ.filter fun i : Fin (6 * k) ↦
              Cslib.BitString.flipBlock (blockOf r) (twoThirdsOnes k) i = true).card = 3 * k := by
          rw [hones_flip, Finset.card_sdiff_of_subset hsub_ones, hOnes_card, hblock_card r]
          omega
        have hfalse :
            strictMajority (6 * k)
              (Cslib.BitString.flipBlock (blockOf r) (twoThirdsOnes k)) = false := by
          rw [Bool.eq_false_iff, Ne, strictMajority_eq_true_iff, hcard_flip]
          omega
        rw [hfalse, strictMajority_twoThirdsOnes hk]
        decide
      · obtain ⟨r₁, _, rfl⟩ := Finset.mem_map.mp hB₁
        obtain ⟨r₂, _, rfl⟩ := Finset.mem_map.mp hB₂
        have hr_ne : r₁.val ≠ r₂.val := fun h ↦ hne (congrArg blockOf (Fin.ext h))
        change Disjoint (blockOf r₁) (blockOf r₂)
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
        · have : (r₁.val + 1) * k ≤ r₂.val * k := Nat.mul_le_mul_right k hlt
          omega
        · exact hr_ne heq
        · have : (r₂.val + 1) * k ≤ r₁.val * k := Nat.mul_le_mul_right k hgt
          omega
    have hcard_F : F.card = 4 := by
      simp [F]
    have hnat :
        4 ≤ Cslib.QueryComplexity.blockSensitivityAt (strictMajority (6 * k)) (twoThirdsOnes k)
          := by
      calc
        4 = F.card := hcard_F.symm
        _ ≤ Cslib.QueryComplexity.blockSensitivityAt (strictMajority (6 * k)) (twoThirdsOnes k) :=
          Cslib.QueryComplexity.card_le_blockSensitivityAt hfam
    have hbs : (4 : ℝ) ≤
        (Cslib.QueryComplexity.blockSensitivityAt (strictMajority (6 * k)) (twoThirdsOnes k) :
          ℝ) := by
      exact_mod_cast hnat
    exact hbs.trans
      (blockSensitivityAt_le_fractionalBlockSensitivityAt (strictMajority (6 * k))
        (twoThirdsOnes k))

/-- **Section 2 Footnote 2 (`relatedwork.tex:8-12`)**: if `f : {0, 1}^ℓ → {0, 1}` is `ε`-robust at
`x` (`0 < ε` and every sensitive block `B ∈ S_x(f)` has `ε * ℓ ≤ |B|`), then uniformly assigning
dual weight `(ε * ℓ)⁻¹` to every coordinate yields `fbs_x(f) ≤ ε⁻¹`. -/
theorem fbsAt_le_inv_of_eps_robust {ℓ : ℕ} (hℓ : 0 < ℓ) {f : Cslib.BooleanFunction ℓ}
    {x : Cslib.BitString ℓ} {ε : ℝ} (hε : 0 < ε)
    (hrobust : ∀ B ∈ sensitiveBlockFamily f x, ε * (ℓ : ℝ) ≤ (B.card : ℝ)) :
    fbsAt f x ≤ ε⁻¹ := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hεℓ : 0 < ε * (ℓ : ℝ) := mul_pos hε hℓR
  let t : Fin ℓ → ℝ := fun _ ↦ (ε * (ℓ : ℝ))⁻¹
  have ht : IsFractionalCertificate f x t := by
    refine ⟨fun _ ↦ by positivity, fun B hB ↦ ?_⟩
    have hB_card := hrobust B hB
    calc
      (1 : ℝ) = (ε * (ℓ : ℝ)) * (ε * (ℓ : ℝ))⁻¹ := (mul_inv_cancel₀ hεℓ.ne').symm
      _ ≤ (B.card : ℝ) * (ε * (ℓ : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right hB_card (by positivity)
      _ = ∑ _i ∈ B, t _i := by simp [t, Finset.sum_const, nsmul_eq_mul]
  refine (fractionalBlockSensitivityAt_le_sum ht).trans_eq ?_
  simp only [t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Papers.arxiv_2610_02557
