module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Piotr Frydrych, "The Extremum Stack is a
Minimal Sufficient Statistic for Rate-Independent Functionals: A Kolmogorov Complexity
Characterisation", arXiv:2605.18885 (v1), https://arxiv.org/abs/2605.18885v1.
Original paper copyright (c) 2026 Piotr Frydrych, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Denumerable

/-!
# Discrete Grid, Sequences, and Online Extremum-Stack Automata

This module defines the discrete value grid $\mathcal{G}_L$, nonempty input sequences
$u_{0:n} \in \mathcal{G}_L^{n+1}$, and the online wiping-out extremum-stack automata from
Piotr Frydrych, *The Extremum Stack is a Minimal Sufficient Statistic for Rate-Independent
Functionals: A Kolmogorov Complexity Characterisation* (`arXiv:2605.18885v1`, Section 2.1 & 2.3):

- **Discrete grid and sequences** (Section 2.1): `GridPoint L` modeling
  $\mathcal{G}_L = \{0, 1/L, 2/L, \ldots, 1\} \subset \mathbb{R}$ with spacing $\Delta = 1/L$,
  order-embeddings into $\mathbb{Q}$ and $\mathbb{R}$, and
  `GridSeq L` ($u_{0:n} \in \mathcal{G}_L^{n+1}$).
- **Repaired online extremum stack**: `StackDir`,
  `StackState`, `popWhileMax`, `popWhileMin`, `stackStep`, `finalizeStack`, `runStack`,
  `extremumStack`, `extremumStackFin`, and `IsValidExtremumStack` (requiring strict pair
  dominance $M_i > m_i$).
- **Staircase-complete extremum stack**: `finalizeStaircase`, `staircaseStack`, `staircaseStackFin`,
  and `IsValidStaircaseStack` (retaining a final ascending/initial endpoint $(u_n, u_n)$ with
  weak $M_k \ge m_k$, matching the $M \ge m$ index family and Preisach staircase geometry).

## Main declarations

- `Papers.arxiv_2605_18885.GridPoint`, `Papers.arxiv_2605_18885.gridStep`,
  `Papers.arxiv_2605_18885.GridPoint.toRat`, `Papers.arxiv_2605_18885.GridPoint.toReal`,
  `Papers.arxiv_2605_18885.GridPoint.orderEmbeddingReal`,
  `Papers.arxiv_2605_18885.GridSeq`, `Papers.arxiv_2605_18885.GridSeq.ofFn`,
  `Papers.arxiv_2605_18885.GridSeq.toFn`.
- `Papers.arxiv_2605_18885.StackDir`, `Papers.arxiv_2605_18885.StackState`,
  `Papers.arxiv_2605_18885.popWhileMax`, `Papers.arxiv_2605_18885.popWhileMin`,
  `Papers.arxiv_2605_18885.stackStep`, `Papers.arxiv_2605_18885.finalizeStack`,
  `Papers.arxiv_2605_18885.runStack`, `Papers.arxiv_2605_18885.extremumStack`,
  `Papers.arxiv_2605_18885.IsValidExtremumStack`.
- `Papers.arxiv_2605_18885.finalizeStaircase`, `Papers.arxiv_2605_18885.staircaseStack`,
  `Papers.arxiv_2605_18885.staircaseStackFin`,
  `Papers.arxiv_2605_18885.IsValidStaircaseStack`.

## Source correspondence

- `preisach_letter_preprint.tex` (`arXiv:2605.18885v1`):
  - Section 2.1: `GridPoint`, `gridStep`, `GridPoint.toRat`, `GridPoint.toReal`,
    `GridPoint.orderEmbeddingReal`, `GridSeq`, `GridSeq.ofFn`, `GridSeq.toFn`.
  - `\label{def:stack}`, `\label{rem:alg}`: `StackDir`, `StackState`,
    `popWhileMax`, `popWhileMin`, `stackStep`, `finalizeStack`, `runStack`, `extremumStack`,
    `IsValidExtremumStack`, `finalizeStaircase`, `staircaseStack`, `IsValidStaircaseStack`.

## Formalization Notes

See `README.md#formalization-notes`, `Papers/arxiv_2605_18885/CounterexampleAlg1.lean`, and
`Papers/arxiv_2605_18885/Preisach.lean` for notes on Algorithm 1 and the
trailing-ascent discrepancy between `extremumStack` (`M_i > m_i`) and
`staircaseStack` (`M_k ≥ m_k`).
-/

public section

namespace Papers.arxiv_2605_18885

/-! ### Section 2.1: Discrete Grid and Sequences -/

section DiscreteGrid

/-- A grid point $k / L$ on the uniform discrete grid
$\mathcal{G}_L = \{0, 1/L, 2/L, \ldots, 1\}$ of resolution `L`. -/
@[ext]
structure GridPoint (L : ℕ) where
  /-- Integer numerator index $k \in \{0, \ldots, L\}$ of the grid point $k / L$. -/
  index : Fin (L + 1)
  deriving DecidableEq, Repr

/-- Canonical equivalence between `GridPoint L` and `Fin (L + 1)`. -/
@[expose]
def gridPointEquivFin (L : ℕ) : GridPoint L ≃ Fin (L + 1) where
  toFun := GridPoint.index
  invFun := GridPoint.mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl

instance (L : ℕ) : Fintype (GridPoint L) :=
  Fintype.ofEquiv (Fin (L + 1)) (gridPointEquivFin L).symm

instance (L : ℕ) : Primcodable (GridPoint L) :=
  Primcodable.ofEquiv (Fin (L + 1)) (gridPointEquivFin L)

instance (L : ℕ) : LinearOrder (GridPoint L) :=
  LinearOrder.lift' GridPoint.index (fun ⟨a⟩ ⟨b⟩ h ↦ by cases h; rfl)

instance (L : ℕ) : BoundedOrder (GridPoint L) where
  top := ⟨⟨L, Nat.lt_succ_self L⟩⟩
  le_top x := Nat.le_of_lt_succ x.index.isLt
  bot := ⟨0⟩
  bot_le x := Nat.zero_le x.index.1

/-- Grid spacing $\Delta = 1 / L$ in $\mathbb{R}$. -/
@[expose]
noncomputable def gridStep (L : ℕ) : ℝ := 1 / (L : ℝ)

/-- Definitional characterization of `gridStep`. -/
lemma gridStep_def (L : ℕ) : gridStep L = 1 / (L : ℝ) := rfl

/-- For positive resolution `0 < L`, the grid spacing `gridStep L` is strictly positive. -/
lemma gridStep_pos {L : ℕ} (hL : 0 < L) : 0 < gridStep L := by
  rw [gridStep_def]
  exact one_div_pos.mpr (Nat.cast_pos.mpr hL)

/-- Rational value $k / L \in \mathbb{Q}$ of a grid point on $\mathcal{G}_L$. -/
@[expose]
def GridPoint.toRat {L : ℕ} (x : GridPoint L) : ℚ := (x.index : ℚ) / (L : ℚ)

/-- Definitional characterization of `GridPoint.toRat`. -/
lemma GridPoint.toRat_def {L : ℕ} (x : GridPoint L) :
    x.toRat = (x.index : ℚ) / (L : ℚ) := rfl

/-- Real value $k / L \in \mathbb{R}$ of a grid point on $\mathcal{G}_L$. -/
@[expose]
noncomputable def GridPoint.toReal {L : ℕ} (x : GridPoint L) : ℝ := (x.index : ℝ) / (L : ℝ)

/-- Definitional characterization of `GridPoint.toReal`. -/
lemma GridPoint.toReal_def {L : ℕ} (x : GridPoint L) :
    x.toReal = (x.index : ℝ) / (L : ℝ) := rfl

/-- Casting `GridPoint.toRat x` to `ℝ` equals `GridPoint.toReal x`. -/
@[simp, grind =]
lemma GridPoint.coe_toRat {L : ℕ} (x : GridPoint L) : (x.toRat : ℝ) = x.toReal := by
  rw [GridPoint.toRat_def, GridPoint.toReal_def]
  push_cast
  rfl

/-- Comparison of grid points via `GridPoint.index`. -/
@[simp, grind =]
lemma GridPoint.le_iff_index {L : ℕ} {x y : GridPoint L} : x ≤ y ↔ x.index ≤ y.index :=
  Iff.rfl

/-- Strict comparison of grid points via `GridPoint.index`. -/
@[simp, grind =]
lemma GridPoint.lt_iff_index {L : ℕ} {x y : GridPoint L} : x < y ↔ x.index < y.index :=
  Iff.rfl

/-- Cardinality of the discrete grid $\mathcal{G}_L$ is `L + 1`. -/
@[simp, grind =]
lemma card_gridPoint (L : ℕ) : Fintype.card (GridPoint L) = L + 1 := by
  rw [Fintype.card_congr (gridPointEquivFin L), Fintype.card_fin]

/-- For positive resolution `0 < L`, `GridPoint.toRat` is strictly order-preserving into `ℚ`. -/
lemma GridPoint.toRat_strictMono {L : ℕ} (hL : 0 < L) :
    StrictMono (GridPoint.toRat (L := L)) := by
  intro x y hxy
  have hLpos : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr hL
  rw [GridPoint.toRat_def, GridPoint.toRat_def]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hxy) hLpos

/-- For positive resolution `0 < L`, `GridPoint.toReal` is strictly order-preserving into `ℝ`. -/
lemma GridPoint.toReal_strictMono {L : ℕ} (hL : 0 < L) :
    StrictMono (GridPoint.toReal (L := L)) := by
  intro x y hxy
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [GridPoint.toReal_def, GridPoint.toReal_def]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hxy) hLpos

/-- Order comparison in `GridPoint L` agrees with `GridPoint.toReal` when `0 < L`. -/
lemma GridPoint.toReal_le_iff {L : ℕ} (hL : 0 < L) {x y : GridPoint L} :
    x.toReal ≤ y.toReal ↔ x ≤ y :=
  (GridPoint.toReal_strictMono hL).le_iff_le

/-- Strict order comparison in `GridPoint L` agrees with `GridPoint.toReal` when `0 < L`. -/
lemma GridPoint.toReal_lt_iff {L : ℕ} (hL : 0 < L) {x y : GridPoint L} :
    x.toReal < y.toReal ↔ x < y :=
  (GridPoint.toReal_strictMono hL).lt_iff_lt

/-- Order-preserving embedding of $\mathcal{G}_L$ into $\mathbb{R}$ for `0 < L`. -/
@[expose]
noncomputable def GridPoint.orderEmbeddingReal {L : ℕ} (hL : 0 < L) : GridPoint L ↪o ℝ :=
  OrderEmbedding.ofStrictMono GridPoint.toReal (GridPoint.toReal_strictMono hL)

/-- Every grid point lies in the unit interval `[0, 1] ⊆ ℝ` when `0 < L`. -/
lemma GridPoint.toReal_mem_Icc {L : ℕ} (hL : 0 < L) (x : GridPoint L) :
    x.toReal ∈ Set.Icc (0 : ℝ) 1 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [Set.mem_Icc, GridPoint.toReal_def]
  refine ⟨div_nonneg (Nat.cast_nonneg _) hLpos.le, ?_⟩
  rw [div_le_one hLpos]
  exact Nat.cast_le.mpr (Nat.le_of_lt_succ x.index.isLt)

/-- The image of `GridPoint.toReal` is `{k / L : 0 ≤ k ≤ L} ⊆ ℝ` (`0 < L`). -/
lemma GridPoint.range_toReal (L : ℕ) :
    Set.range (GridPoint.toReal (L := L)) =
      {r : ℝ | ∃ k ≤ L, r = (k : ℝ) / (L : ℝ)} := by
  ext r
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.index.1, Nat.le_of_lt_succ x.index.isLt, GridPoint.toReal_def x⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨⟨k, Nat.lt_succ_of_le hk⟩⟩, GridPoint.toReal_def _⟩

/-- Nonempty finite sequence $u_{0:n} \in \mathcal{G}_L^{n+1}$ over the discrete grid
$\mathcal{G}_L$. -/
@[ext]
structure GridSeq (L : ℕ) where
  /-- Underlying nonempty list of grid values $[u_0, u_1, \ldots, u_n]$. -/
  toList : List (GridPoint L)
  /-- Nonemptiness witness ensuring `toList` has length $n + 1 \ge 1$. -/
  ne_nil : toList ≠ []
  deriving DecidableEq

/-- Equivalence between nonempty sequences `GridSeq L` and head-tail pairs. -/
@[expose]
def gridSeqEquivProd (L : ℕ) :
    GridSeq L ≃ GridPoint L × List (GridPoint L) where
  toFun u := (u.toList.head u.ne_nil, u.toList.tail)
  invFun p := ⟨p.1 :: p.2, List.cons_ne_nil p.1 p.2⟩
  left_inv u := by
    rcases u with ⟨_ | ⟨x, xs⟩, hne⟩
    · exact False.elim (hne rfl)
    · rfl
  right_inv _ := rfl

instance (L : ℕ) : Primcodable (GridSeq L) :=
  Primcodable.ofEquiv (GridPoint L × List (GridPoint L)) (gridSeqEquivProd L)

instance (L : ℕ) : Infinite (GridSeq L) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨List.replicate (n + 1) (⊥ : GridPoint L), by simp⟩ : GridSeq L)) ?_
  intro m n hmn
  have hlen := congrArg (fun u : GridSeq L ↦ u.toList.length) hmn
  simp only [List.length_replicate] at hlen
  omega

/-- Horizon index $n \in \mathbb{N}$ of $u_{0:n} \in \mathcal{G}_L^{n+1}$, equal to
`u.toList.length - 1`. -/
@[expose]
def GridSeq.order {L : ℕ} (u : GridSeq L) : ℕ := u.toList.length - 1

/-- Definitional characterization of `GridSeq.order`. -/
lemma GridSeq.order_def {L : ℕ} (u : GridSeq L) : u.order = u.toList.length - 1 := rfl

/-- Length of `u.toList` is `u.order + 1`. -/
@[simp, grind =]
lemma GridSeq.length_toList {L : ℕ} (u : GridSeq L) : u.toList.length = u.order + 1 := by
  have hpos : 0 < u.toList.length := List.length_pos_of_ne_nil u.ne_nil
  rw [GridSeq.order_def]
  omega

/-- Constructs a `GridSeq L` from an indexed tuple `Fin (n + 1) → GridPoint L`. -/
@[expose]
def GridSeq.ofFn {L n : ℕ} (u : Fin (n + 1) → GridPoint L) : GridSeq L :=
  ⟨List.ofFn u, by intro h; have hlen := congr_arg List.length h; simp at hlen⟩

/-- Definitional characterization of `GridSeq.ofFn`. -/
lemma GridSeq.ofFn_def {L n : ℕ} (u : Fin (n + 1) → GridPoint L) :
    GridSeq.ofFn u =
      ⟨List.ofFn u, by intro h; have hlen := congr_arg List.length h; simp at hlen⟩ := rfl

/-- The horizon index of `GridSeq.ofFn u` is `n`. -/
@[simp, grind =]
lemma GridSeq.order_ofFn {L n : ℕ} (u : Fin (n + 1) → GridPoint L) :
    (GridSeq.ofFn u).order = n := by
  simp [GridSeq.order, GridSeq.ofFn]

/-- Indexed view `Fin (u.order + 1) → GridPoint L` of a nonempty grid sequence `u`. -/
@[expose]
def GridSeq.toFn {L : ℕ} (u : GridSeq L) (i : Fin (u.order + 1)) : GridPoint L :=
  u.toList[i.1]'(by rw [u.length_toList]; exact i.isLt)

/-- Definitional characterization of `GridSeq.toFn`. -/
lemma GridSeq.toFn_def {L : ℕ} (u : GridSeq L) (i : Fin (u.order + 1)) :
    u.toFn i = u.toList[i.1]'(by rw [u.length_toList]; exact i.isLt) := rfl

/-- Rebuilding a `GridSeq L` from `u.toFn` recovers `u`. -/
@[simp]
lemma GridSeq.ofFn_toFn {L : ℕ} (u : GridSeq L) : GridSeq.ofFn u.toFn = u := by
  ext1
  refine List.ext_getElem (by simp [GridSeq.ofFn]) fun i hi₁ hi₂ ↦ ?_
  have hlen : i < (List.ofFn u.toFn).length := hi₁
  change (List.ofFn u.toFn)[i]'hlen = u.toList[i]
  rw [List.getElem_ofFn]
  rfl

/-- Indexing `GridSeq.ofFn u` recovers `u` modulo the horizon equality. -/
lemma GridSeq.toFn_ofFn {L n : ℕ} (u : Fin (n + 1) → GridPoint L) (i : Fin (n + 1)) :
    (GridSeq.ofFn u).toFn (i.cast (congrArg Nat.succ (GridSeq.order_ofFn u).symm)) = u i := by
  rw [GridSeq.toFn_def]
  change (List.ofFn u)[i.1] = u i
  rw [List.getElem_ofFn]

/-- Initial value $u_0 \in \mathcal{G}_L$ of a nonempty grid sequence. -/
@[expose]
def GridSeq.head {L : ℕ} (u : GridSeq L) : GridPoint L := u.toList.head u.ne_nil

/-- Definitional characterization of `GridSeq.head`. -/
lemma GridSeq.head_def {L : ℕ} (u : GridSeq L) : u.head = u.toList.head u.ne_nil := rfl

/-- Tail list $[u_1, \ldots, u_n]$ of a nonempty grid sequence. -/
@[expose]
def GridSeq.tail {L : ℕ} (u : GridSeq L) : List (GridPoint L) := u.toList.tail

/-- Definitional characterization of `GridSeq.tail`. -/
lemma GridSeq.tail_def {L : ℕ} (u : GridSeq L) : u.tail = u.toList.tail := rfl

/-- Length of `u.tail` is `u.order`. -/
@[simp, grind =]
lemma GridSeq.length_tail {L : ℕ} (u : GridSeq L) : u.tail.length = u.order := by
  rw [GridSeq.tail_def, List.length_tail, GridSeq.order_def]

end DiscreteGrid

/-! ### Section 2.3: Extremum Stack and Online Wiping Automaton -/

section ExtremumStack

/-- Monotonicity direction tracked by the online extremum-stack automaton. -/
inductive StackDir : Type
  | flat
  | up
  | down
  deriving DecidableEq, Repr

/-- Equivalence between `StackDir` and `Fin 3`. -/
@[expose]
def stackDirEquivFin : StackDir ≃ Fin 3 where
  toFun
    | .flat => 0
    | .up => 1
    | .down => 2
  invFun i :=
    match i with
    | ⟨0, _⟩ => .flat
    | ⟨1, _⟩ => .up
    | ⟨2, _⟩ => .down
  left_inv d := by cases d <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _ | k, hk⟩ <;> first | rfl | omega

instance : Primcodable StackDir :=
  Primcodable.ofEquiv (Fin 3) stackDirEquivFin

/-- State of the online extremum-stack automaton, maintaining the
top-first list of completed pairs `topPairs`, an optional pending local maximum `pendingMax`
awaiting its following local minimum, the current running extremum `ePrev`, and the current
monotonicity direction `dir`. -/
@[ext]
structure StackState (L : ℕ) where
  /-- Completed surviving `(M, m)` pairs in top-to-bottom order. -/
  topPairs : List (GridPoint L × GridPoint L)
  /-- Confirmed local maximum awaiting its following local minimum while descending. -/
  pendingMax : Option (GridPoint L)
  /-- Most recent running extremum value. -/
  ePrev : GridPoint L
  /-- Current direction of motion. -/
  dir : StackDir
  deriving DecidableEq

/-- Equivalence between `StackState L` and nested pairs for primitive recursive coding. -/
@[expose]
def stackStateEquiv (L : ℕ) :
    StackState L ≃
      (List (GridPoint L × GridPoint L) × Option (GridPoint L)) × (GridPoint L × StackDir) where
  toFun st := ((st.topPairs, st.pendingMax), (st.ePrev, st.dir))
  invFun x := ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

instance (L : ℕ) : Primcodable (StackState L) :=
  Primcodable.ofEquiv _ (stackStateEquiv L)

/-- Pops all pairs `(M', m')` from the top of `s` with `M' ≤ M` when a new local maximum `M`
arrives. -/
@[expose]
def popWhileMax {L : ℕ} (M : GridPoint L) :
    List (GridPoint L × GridPoint L) → List (GridPoint L × GridPoint L)
  | [] => []
  | (M', m') :: rest => if M' ≤ M then popWhileMax M rest else (M', m') :: rest

/-- Definitional characterization of `popWhileMax`. -/
lemma popWhileMax_def {L : ℕ} (M : GridPoint L) (s : List (GridPoint L × GridPoint L)) :
    popWhileMax M s =
      match s with
      | [] => []
      | (M', m') :: rest => if M' ≤ M then popWhileMax M rest else (M', m') :: rest := by
  cases s <;> rfl

/-- `popWhileMax` at the empty list is `[]`. -/
@[simp, grind =]
lemma popWhileMax_nil {L : ℕ} (M : GridPoint L) :
    popWhileMax M ([] : List (GridPoint L × GridPoint L)) = [] := rfl

/-- `popWhileMax` on a cons cell. -/
@[simp, grind =]
lemma popWhileMax_cons {L : ℕ} (M M' m' : GridPoint L)
    (rest : List (GridPoint L × GridPoint L)) :
    popWhileMax M ((M', m') :: rest) =
      if M' ≤ M then popWhileMax M rest else (M', m') :: rest := rfl

/-- Pops all pairs `(M', m')` from the top of `s` with `m ≤ m'` when a local minimum `m` arrives
after pending maximum `M`, returning the surviving dominant maximum `M_curr` paired with `m`
and the remaining stack tail. -/
@[expose]
def popWhileMin {L : ℕ} (M m : GridPoint L) :
    List (GridPoint L × GridPoint L) → GridPoint L × List (GridPoint L × GridPoint L)
  | [] => (M, [])
  | (M', m') :: rest => if m ≤ m' then popWhileMin M' m rest else (M, (M', m') :: rest)

/-- Definitional characterization of `popWhileMin`. -/
lemma popWhileMin_def {L : ℕ} (M m : GridPoint L) (s : List (GridPoint L × GridPoint L)) :
    popWhileMin M m s =
      match s with
      | [] => (M, [])
      | (M', m') :: rest => if m ≤ m' then popWhileMin M' m rest else (M, (M', m') :: rest) := by
  cases s <;> rfl

/-- `popWhileMin` at the empty list returns `(M, [])`. -/
@[simp, grind =]
lemma popWhileMin_nil {L : ℕ} (M m : GridPoint L) :
    popWhileMin M m ([] : List (GridPoint L × GridPoint L)) = (M, []) := rfl

/-- `popWhileMin` on a cons cell. -/
@[simp, grind =]
lemma popWhileMin_cons {L : ℕ} (M m M' m' : GridPoint L)
    (rest : List (GridPoint L × GridPoint L)) :
    popWhileMin M m ((M', m') :: rest) =
      if m ≤ m' then popWhileMin M' m rest else (M, (M', m') :: rest) := rfl

/-- Single online transition of the extremum-stack automaton on a new observation `u`. -/
@[expose]
def stackStep {L : ℕ} (st : StackState L) (u : GridPoint L) : StackState L :=
  if u = st.ePrev then st
  else match st.dir with
  | .flat =>
    if st.ePrev < u then
      { st with ePrev := u, dir := .up }
    else
      { st with pendingMax := some st.ePrev, ePrev := u, dir := .down }
  | .up =>
    if st.ePrev < u then
      { st with ePrev := u }
    else
      { topPairs := popWhileMax st.ePrev st.topPairs
        pendingMax := some st.ePrev
        ePrev := u
        dir := .down }
  | .down =>
    if u < st.ePrev then
      { st with ePrev := u }
    else
      match st.pendingMax with
      | none => { st with ePrev := u, dir := .up }
      | some M =>
        let res := popWhileMin M st.ePrev st.topPairs
        { topPairs := (res.1, st.ePrev) :: res.2
          pendingMax := none
          ePrev := u
          dir := .up }

/-- Definitional characterization of `stackStep`. -/
lemma stackStep_def {L : ℕ} (st : StackState L) (u : GridPoint L) :
    stackStep st u =
      if u = st.ePrev then st
      else match st.dir with
      | .flat =>
        if st.ePrev < u then
          { st with ePrev := u, dir := .up }
        else
          { st with pendingMax := some st.ePrev, ePrev := u, dir := .down }
      | .up =>
        if st.ePrev < u then
          { st with ePrev := u }
        else
          { topPairs := popWhileMax st.ePrev st.topPairs
            pendingMax := some st.ePrev
            ePrev := u
            dir := .down }
      | .down =>
        if u < st.ePrev then
          { st with ePrev := u }
        else
          match st.pendingMax with
          | none => { st with ePrev := u, dir := .up }
          | some M =>
            let res := popWhileMin M st.ePrev st.topPairs
            { topPairs := (res.1, st.ePrev) :: res.2
              pendingMax := none
              ePrev := u
              dir := .up } :=
  rfl

/-- Finalizes any pending descending maximum at the end of the sequence, returning the top-first
list of surviving confirmed pairs with $M_i > m_i$. -/
@[expose]
def finalizeStack {L : ℕ} (st : StackState L) : List (GridPoint L × GridPoint L) :=
  match st.pendingMax with
  | none => st.topPairs
  | some M =>
    let res := popWhileMin M st.ePrev st.topPairs
    (res.1, st.ePrev) :: res.2

/-- Definitional characterization of `finalizeStack`. -/
lemma finalizeStack_def {L : ℕ} (st : StackState L) :
    finalizeStack st =
      match st.pendingMax with
      | none => st.topPairs
      | some M =>
        let res := popWhileMin M st.ePrev st.topPairs
        (res.1, st.ePrev) :: res.2 :=
  rfl

/-- Executes the online extremum-stack automaton over a nonempty sequence `u : GridSeq L`. -/
@[expose]
def runStack {L : ℕ} (u : GridSeq L) : StackState L :=
  u.tail.foldl stackStep ⟨[], none, u.head, .flat⟩

/-- Definitional characterization of `runStack`. -/
lemma runStack_def {L : ℕ} (u : GridSeq L) :
    runStack u = u.tail.foldl stackStep ⟨[], none, u.head, .flat⟩ := rfl

/-- The extremum stack $\Pi_n(u) = [(M_1, m_1), \ldots, (M_k, m_k)]$ of `u : GridSeq L`, ordered
from oldest (bottom) to newest (top). -/
@[expose]
def extremumStack {L : ℕ} (u : GridSeq L) : List (GridPoint L × GridPoint L) :=
  (finalizeStack (runStack u)).reverse

/-- Definitional characterization of `extremumStack`. -/
lemma extremumStack_def {L : ℕ} (u : GridSeq L) :
    extremumStack u = (finalizeStack (runStack u)).reverse := rfl

/-- The extremum stack of an indexed sequence `u : Fin (n + 1) → GridPoint L`. -/
@[expose]
def extremumStackFin {L n : ℕ} (u : Fin (n + 1) → GridPoint L) :
    List (GridPoint L × GridPoint L) :=
  extremumStack (GridSeq.ofFn u)

/-- Definitional characterization of `extremumStackFin`. -/
lemma extremumStackFin_def {L n : ℕ} (u : Fin (n + 1) → GridPoint L) :
    extremumStackFin u = extremumStack (GridSeq.ofFn u) := rfl

/-- Structural validity predicate for an extremum stack `[(M_1, m_1), ..., (M_k, m_k)]`:
strictly decreasing maxima $M_1 > \cdots > M_k$, strictly increasing
minima $m_1 < \cdots < m_k$, and $M_i > m_i$ for each pair. -/
@[expose]
def IsValidExtremumStack {L : ℕ} (s : List (GridPoint L × GridPoint L)) : Prop :=
  List.Pairwise (· > ·) (s.map Prod.fst) ∧
    List.Pairwise (· < ·) (s.map Prod.snd) ∧
    ∀ p ∈ s, p.2 < p.1

/-- Definitional characterization of `IsValidExtremumStack`. -/
lemma isValidExtremumStack_def {L : ℕ} (s : List (GridPoint L × GridPoint L)) :
    IsValidExtremumStack s =
      (List.Pairwise (· > ·) (s.map Prod.fst) ∧
        List.Pairwise (· < ·) (s.map Prod.snd) ∧
        ∀ p ∈ s, p.2 < p.1) :=
  rfl

/-- Unfolding equivalence for `IsValidExtremumStack`. -/
@[simp, grind =]
lemma isValidExtremumStack_iff {L : ℕ} {s : List (GridPoint L × GridPoint L)} :
    IsValidExtremumStack s ↔
      List.Pairwise (· > ·) (s.map Prod.fst) ∧
        List.Pairwise (· < ·) (s.map Prod.snd) ∧
        ∀ p ∈ s, p.2 < p.1 :=
  Iff.rfl

/-- The empty stack `[]` is a valid extremum stack. -/
lemma isValidExtremumStack_nil {L : ℕ} :
    IsValidExtremumStack ([] : List (GridPoint L × GridPoint L)) := by
  simp

/-- Finalizes the online automaton into the complete Mayergoyz Preisach staircase stack (in
top-first order): pending descents finalize identically to `finalizeStack`, while non-descending
terminations push `(ePrev, ePrev)` after wiping prior maxima `M' ≤ ePrev`. -/
@[expose]
def finalizeStaircase {L : ℕ} (st : StackState L) : List (GridPoint L × GridPoint L) :=
  match st.pendingMax with
  | none => (st.ePrev, st.ePrev) :: popWhileMax st.ePrev st.topPairs
  | some M =>
    let res := popWhileMin M st.ePrev st.topPairs
    (res.1, st.ePrev) :: res.2

/-- Definitional characterization of `finalizeStaircase`. -/
lemma finalizeStaircase_def {L : ℕ} (st : StackState L) :
    finalizeStaircase st =
      match st.pendingMax with
      | none => (st.ePrev, st.ePrev) :: popWhileMax st.ePrev st.topPairs
      | some M =>
        let res := popWhileMin M st.ePrev st.topPairs
        (res.1, st.ePrev) :: res.2 :=
  rfl

/-- Complete staircase extremum stack $\Pi_n^{\mathrm{st}}(u) \in
(\mathcal{G}_L \times \mathcal{G}_L)^+$ ordered from oldest (bottom) to newest (top),
retaining any unclosed final ascent `(u_n, u_n)`. -/
@[expose]
def staircaseStack {L : ℕ} (u : GridSeq L) : List (GridPoint L × GridPoint L) :=
  (finalizeStaircase (runStack u)).reverse

/-- Definitional characterization of `staircaseStack`. -/
lemma staircaseStack_def {L : ℕ} (u : GridSeq L) :
    staircaseStack u = (finalizeStaircase (runStack u)).reverse := rfl

/-- The complete staircase stack of an indexed sequence `u : Fin (n + 1) → GridPoint L`. -/
@[expose]
def staircaseStackFin {L n : ℕ} (u : Fin (n + 1) → GridPoint L) :
    List (GridPoint L × GridPoint L) :=
  staircaseStack (GridSeq.ofFn u)

/-- Definitional characterization of `staircaseStackFin`. -/
lemma staircaseStackFin_def {L n : ℕ} (u : Fin (n + 1) → GridPoint L) :
    staircaseStackFin u = staircaseStack (GridSeq.ofFn u) := rfl

/-- Structural validity predicate for a complete staircase stack `[(M_1, m_1), ..., (M_k, m_k)]`:
nonempty, strictly decreasing maxima $M_1 > \cdots > M_k$, strictly increasing minima
$m_1 < \cdots < m_k$, and $M_i \ge m_i$ for every pair (which automatically implies $M_i > m_i$
for every non-terminal pair). -/
@[expose]
def IsValidStaircaseStack {L : ℕ} (s : List (GridPoint L × GridPoint L)) : Prop :=
  s ≠ [] ∧
    List.Pairwise (· > ·) (s.map Prod.fst) ∧
    List.Pairwise (· < ·) (s.map Prod.snd) ∧
    ∀ p ∈ s, p.2 ≤ p.1

/-- Definitional characterization of `IsValidStaircaseStack`. -/
lemma isValidStaircaseStack_def {L : ℕ} (s : List (GridPoint L × GridPoint L)) :
    IsValidStaircaseStack s =
      (s ≠ [] ∧
        List.Pairwise (· > ·) (s.map Prod.fst) ∧
        List.Pairwise (· < ·) (s.map Prod.snd) ∧
        ∀ p ∈ s, p.2 ≤ p.1) :=
  rfl

/-- Unfolding equivalence for `IsValidStaircaseStack`. -/
@[simp, grind =]
lemma isValidStaircaseStack_iff {L : ℕ} {s : List (GridPoint L × GridPoint L)} :
    IsValidStaircaseStack s ↔
      s ≠ [] ∧
        List.Pairwise (· > ·) (s.map Prod.fst) ∧
        List.Pairwise (· < ·) (s.map Prod.snd) ∧
        ∀ p ∈ s, p.2 ≤ p.1 :=
  Iff.rfl

end ExtremumStack

end Papers.arxiv_2605_18885

end
