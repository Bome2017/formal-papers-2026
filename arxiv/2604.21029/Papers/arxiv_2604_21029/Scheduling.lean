module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Emil Korladinov, Antonin Novak,
   Zdeněk Hanzálek, Erik Sonntag, František Štěpánek, "Integrated packing, placement,
   scheduling, and routing of personalized production: a pharmaceutical Industry 4.0 use-case
   with a planar transport system", arXiv:2604.21029 (v1), https://arxiv.org/abs/2604.21029.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Scheduling.UniformMachine
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2604_21029.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Operational Scheduling Model and SHPPN Makespan Lower Bound

Formalizes the operational Constraint Programming (CP) scheduling formulation and the Shortest
Hamiltonian Path with Neighborhoods (SHPPN) parallel-machine makespan lower bound from Section 6
(, Eqs. (6.1)–(6.10) and Proposition 2) of Korladinov, Novák, Hanzálek,
Sonntag, and Štěpánek (`arXiv:2604.21029v1`).

## Main declarations

- **Operations & scheduling instance**: `OrderOp`, `orderOpEquiv`, `card_orderOp`,
  `SchedulingInstance`, `opDuration`, `TileCompatible`, `distMatrix`.
- **Feasible schedules & CP constraint equivalence**: `FeasibleSchedule`,
  `FeasibleSchedule.endTime`, `PairwiseCPFeasible`, `FeasibleSchedule.toPairwiseCPFeasible`,
  `PairwiseCPFeasible.of_disp_bounds`, `PairwiseCPFeasible.toFeasibleSchedule`,
  `scheduleMakespan`, `scheduleMakespan_eq_sup_finish`, `optimalScheduleMakespan`.
- **SHPPN lower bound (Proposition 2)**: `orderPathTime`, `orderPathTime_le_order_span`,
  `sum_nonoverlapping_spans_le`, `sum_orderPathTime_on_mover_le_makespan`,
  `shppn_lower_bound`, `shppn_lower_bound_le_optimalMakespan`.
- **Non-vacuity, tightness & contention-gap witnesses**: `exists_feasibleSchedule_tight`,
  `exists_feasibleSchedule_strict_gap`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2604.21029v1`): Section 6
  (, Eqs. (6.1)–(6.8), lines 888–1015) and Subsection 6.3
  (, Eqs. (6.9)–(6.10) and Proposition 2, lines 1018–1058).
- Reuses canonical uniform parallel-machine makespan scheduling from
  `PaperLib.Optimization.Scheduling.UniformMachine` (`Scheduling.optimalUniformMakespan`,
  `Scheduling.uniformMakespan`, `Scheduling.uniformMachineLoad`).

## Formalization Notes

None in Section 6; all proofs hold under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2604_21029

/-! ### Section 1: Order Operations and Scheduling Instance -/

/-- An individual operation in the task set of an order requiring drug set `S`: loading an
empty cartridge (`start`), dispensing a required drug `g ∈ S` (`disp g hg`), or collecting the
completed cartridge (`finish`). -/
inductive OrderOp {G : Type*} (S : Finset G) : Type _
  | start
  | disp (g : G) (hg : g ∈ S)
  | finish

/-- Equivalence between `OrderOp S` and `Bool ⊕ {g : G // g ∈ S}`. -/
def orderOpEquiv {G : Type*} (S : Finset G) : OrderOp S ≃ Bool ⊕ {g : G // g ∈ S} where
  toFun
    | .start => .inl false
    | .finish => .inl true
    | .disp g hg => .inr ⟨g, hg⟩
  invFun
    | .inl false => .start
    | .inl true => .finish
    | .inr ⟨g, hg⟩ => .disp g hg
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with b | ⟨g, hg⟩
    · cases b <;> rfl
    · rfl

instance instDecidableEqOrderOp {G : Type*} [DecidableEq G] (S : Finset G) :
    DecidableEq (OrderOp S) :=
  (orderOpEquiv S).decidableEq

instance instFintypeOrderOp {G : Type*} (S : Finset G) : Fintype (OrderOp S) :=
  Fintype.ofEquiv (Bool ⊕ {g : G // g ∈ S}) (orderOpEquiv S).symm

/-- An order requiring `S` has `S.card + 2` operations (all drug dispensings plus `start` and
`finish`). -/
theorem card_orderOp {G : Type*} (S : Finset G) : Fintype.card (OrderOp S) = S.card + 2 := by
  rw [Fintype.card_congr (orderOpEquiv S), Fintype.card_sum, Fintype.card_bool,
    Fintype.card_coe, Nat.add_comm]

/-- Input instance for the operational planar-transport scheduling problem: layout coordinates,
dispensing-tile and interface counts, packing, bijective placement, per-order required drugs
and dispensing durations, and constant cartridge exchange duration. -/
structure SchedulingInstance (G P M : Type*) [Fintype P] [Fintype M] [Nonempty M] where
  /-- Physical tile coordinates of the planar layout. -/
  layout : Finset (ℕ × ℕ)
  /-- Number of dispensing tiles. -/
  numDispTiles : ℕ
  /-- Number of interface tiles. -/
  numInterfaces : ℕ
  /-- Packing assigning each dispensing tile its finset of drugs. -/
  packing : Fin numDispTiles → Finset G
  /-- Bijective placement of dispensing tiles and interfaces onto `layout`. -/
  placement : Placement layout numDispTiles numInterfaces
  /-- Required drugs for each customer order. -/
  orderDrugs : P → Finset G
  /-- Dispensing duration for each order and drug. -/
  fillDuration : P → G → ℕ
  /-- Constant duration for cartridge loading (`start`) and collection (`finish`). -/
  trayDuration : ℕ

/-- Execution duration of operation `op` in order `p`. -/
def opDuration {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) (p : P) : OrderOp (inst.orderDrugs p) → ℕ
  | .start => inst.trayDuration
  | .disp g _ => inst.fillDuration p g
  | .finish => inst.trayDuration

@[simp] lemma opDuration_start {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) (p : P) :
    opDuration inst p .start = inst.trayDuration := rfl

@[simp] lemma opDuration_disp {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) (p : P) (g : G) (hg : g ∈ inst.orderDrugs p) :
    opDuration inst p (.disp g hg) = inst.fillDuration p g := rfl

@[simp] lemma opDuration_finish {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) (p : P) :
    opDuration inst p .finish = inst.trayDuration := rfl

/-- Compatibility between an order operation `op` and a physical tile slot: `start` and `finish`
must execute on an interface tile (`.inr _`), while `disp g hg` must execute on a dispensing
tile `.inl j` supplying drug `g ∈ inst.packing j`. -/
def TileCompatible {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) {S : Finset G} :
    OrderOp S → Fin inst.numDispTiles ⊕ Fin inst.numInterfaces → Prop
  | .start, .inr _ => True
  | .start, .inl _ => False
  | .finish, .inr _ => True
  | .finish, .inl _ => False
  | .disp g _, .inl j => g ∈ inst.packing j
  | .disp _ _, .inr _ => False

@[simp] lemma tileCompatible_start_inl {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) {S : Finset G} (j : Fin inst.numDispTiles) :
    TileCompatible inst (S := S) .start (.inl j) ↔ False := Iff.rfl

@[simp] lemma tileCompatible_start_inr {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) {S : Finset G} (i : Fin inst.numInterfaces) :
    TileCompatible inst (S := S) .start (.inr i) ↔ True := Iff.rfl

@[simp] lemma tileCompatible_finish_inl {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) {S : Finset G} (j : Fin inst.numDispTiles) :
    TileCompatible inst (S := S) .finish (.inl j) ↔ False := Iff.rfl

@[simp] lemma tileCompatible_finish_inr {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) {S : Finset G} (i : Fin inst.numInterfaces) :
    TileCompatible inst (S := S) .finish (.inr i) ↔ True := Iff.rfl

@[simp] lemma tileCompatible_disp_inl {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) {S : Finset G} (g : G) (hg : g ∈ S)
    (j : Fin inst.numDispTiles) :
    TileCompatible inst (.disp g hg) (.inl j) ↔ g ∈ inst.packing j := Iff.rfl

@[simp] lemma tileCompatible_disp_inr {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) {S : Finset G} (g : G) (hg : g ∈ S)
    (i : Fin inst.numInterfaces) :
    TileCompatible inst (.disp g hg) (.inr i) ↔ False := Iff.rfl

lemma TileCompatible.exists_start_iface {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} {S : Finset G}
    {s : Fin inst.numDispTiles ⊕ Fin inst.numInterfaces}
    (h : TileCompatible inst (S := S) .start s) :
    ∃ i : Fin inst.numInterfaces, s = .inr i := by
  cases s with
  | inl j => exact False.elim h
  | inr i => exact ⟨i, rfl⟩

lemma TileCompatible.exists_finish_iface {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} {S : Finset G}
    {s : Fin inst.numDispTiles ⊕ Fin inst.numInterfaces}
    (h : TileCompatible inst (S := S) .finish s) :
    ∃ i : Fin inst.numInterfaces, s = .inr i := by
  cases s with
  | inl j => exact False.elim h
  | inr i => exact ⟨i, rfl⟩

lemma TileCompatible.exists_disp_tile {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} {S : Finset G} {g : G} {hg : g ∈ S}
    {s : Fin inst.numDispTiles ⊕ Fin inst.numInterfaces}
    (h : TileCompatible inst (.disp g hg) s) :
    ∃ j : Fin inst.numDispTiles, s = .inl j ∧ g ∈ inst.packing j := by
  cases s with
  | inl j => exact ⟨j, rfl, h⟩
  | inr i => exact False.elim h

/-- Transition travel-time matrix between tile slots, equal to the Manhattan ($\ell_1$) distance
between their placed coordinates in `inst.layout`. -/
def distMatrix {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M)
    (s₁ s₂ : Fin inst.numDispTiles ⊕ Fin inst.numInterfaces) : ℕ :=
  manhattanDist (slotCoord inst.placement s₁) (slotCoord inst.placement s₂)

lemma distMatrix_def {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M)
    (s₁ s₂ : Fin inst.numDispTiles ⊕ Fin inst.numInterfaces) :
    distMatrix inst s₁ s₂ =
      manhattanDist (slotCoord inst.placement s₁) (slotCoord inst.placement s₂) := rfl

@[simp] lemma distMatrix_self {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M)
    (s : Fin inst.numDispTiles ⊕ Fin inst.numInterfaces) :
    distMatrix inst s s = 0 :=
  manhattanDist_self _

theorem distMatrix_comm {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M)
    (s₁ s₂ : Fin inst.numDispTiles ⊕ Fin inst.numInterfaces) :
    distMatrix inst s₁ s₂ = distMatrix inst s₂ s₁ :=
  manhattanDist_comm _ _

theorem distMatrix_triangle {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M)
    (s₁ s₂ s₃ : Fin inst.numDispTiles ⊕ Fin inst.numInterfaces) :
    distMatrix inst s₁ s₃ ≤ distMatrix inst s₁ s₂ + distMatrix inst s₂ s₃ :=
  manhattanDist_triangle _ _ _

/-! ### Section 2: Feasible Schedules and Literal CP Constraints Equivalence -/

/-- A feasible operational schedule for `inst`: assigns each order to a single take-give mover,
each operation to a compatible tile and start time, sequences each order's dispensing operations
between its `start` and `finish` with Manhattan travel gaps, enforces non-overlapping order
execution on each mover, and enforces mutual exclusion on every physical tile. -/
structure FeasibleSchedule {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) where
  /-- Take-give mover assigned to execute all operations of order `p`. -/
  moverOf : P → M
  /-- Tile slot assigned to each operation of each order. -/
  tileOf : ∀ p, OrderOp (inst.orderDrugs p) → Fin inst.numDispTiles ⊕ Fin inst.numInterfaces
  /-- Start time of each operation of each order. -/
  startTime : ∀ p, OrderOp (inst.orderDrugs p) → ℕ
  /-- Every operation executes on a compatible interface or dispensing tile. -/
  tileCompat : ∀ p op, TileCompatible inst op (tileOf p op)
  /-- Execution sequence of all dispensing operations for order `p`. -/
  orderSeq : ∀ p, List (OrderOp (inst.orderDrugs p))
  /-- Each dispensing operation appears at most once in `orderSeq p`. -/
  orderSeq_nodup : ∀ p, (orderSeq p).Nodup
  /-- The elements of `orderSeq p` are precisely the dispensing operations of order `p`. -/
  mem_orderSeq_iff : ∀ p op,
    op ∈ orderSeq p ↔ ∃ (g : G) (hg : g ∈ inst.orderDrugs p), op = .disp g hg
  /-- Consecutive operations along `.start :: (orderSeq p ++ [.finish])` respect duration and
  Manhattan travel time. -/
  order_chain : ∀ p,
    List.IsChain
      (fun a b ↦ startTime p a + opDuration inst p a +
        distMatrix inst (tileOf p a) (tileOf p b) ≤ startTime p b)
      (.start :: (orderSeq p ++ [.finish]))
  /-- Distinct orders assigned to the same mover do not overlap and respect interface-to-interface
  travel time. -/
  mover_order_no_overlap : ∀ p₁ p₂, p₁ ≠ p₂ → moverOf p₁ = moverOf p₂ →
    startTime p₁ .finish + opDuration inst p₁ .finish +
      distMatrix inst (tileOf p₁ .finish) (tileOf p₂ .start) ≤ startTime p₂ .start ∨
    startTime p₂ .finish + opDuration inst p₂ .finish +
      distMatrix inst (tileOf p₂ .finish) (tileOf p₁ .start) ≤ startTime p₁ .start
  /-- Distinct operations assigned to the same physical tile do not overlap in time. -/
  tile_no_overlap : ∀ p₁ op₁ p₂ op₂,
    (⟨p₁, op₁⟩ : Σ p, OrderOp (inst.orderDrugs p)) ≠ ⟨p₂, op₂⟩ →
    tileOf p₁ op₁ = tileOf p₂ op₂ →
    startTime p₁ op₁ + opDuration inst p₁ op₁ ≤ startTime p₂ op₂ ∨
    startTime p₂ op₂ + opDuration inst p₂ op₂ ≤ startTime p₁ op₁

/-- Completion time of operation `op` in order `p` under schedule `s`. -/
def FeasibleSchedule.endTime {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst)
    (p : P) (op : OrderOp (inst.orderDrugs p)) : ℕ :=
  s.startTime p op + opDuration inst p op

lemma FeasibleSchedule.endTime_def {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst)
    (p : P) (op : OrderOp (inst.orderDrugs p)) :
    s.endTime p op = s.startTime p op + opDuration inst p op := rfl

@[simp] lemma FeasibleSchedule.endTime_apply {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst)
    (p : P) (op : OrderOp (inst.orderDrugs p)) :
    s.endTime p op = s.startTime p op + opDuration inst p op := rfl

private lemma isChain_to_pairwise {α : Type*} {R : α → α → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l : List α}, List.IsChain R l → List.Pairwise R l
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    rw [List.isChain_cons_cons] at h
    have ih := isChain_to_pairwise htrans h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨fun c hc ↦ ?_, List.pairwise_cons.mpr ih⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact h.1
    · exact htrans a b c h.1 (ih.1 c hc')

/-- The full operation sequence `.start :: (s.orderSeq p ++ [.finish])` of an order `p` in a
feasible schedule satisfies `List.Pairwise` for the travel-separated precedence relation. -/
theorem FeasibleSchedule.order_pairwise {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) (p : P) :
    List.Pairwise
      (fun a b ↦ s.endTime p a + distMatrix inst (s.tileOf p a) (s.tileOf p b) ≤ s.startTime p b)
      (.start :: (s.orderSeq p ++ [.finish])) := by
  have htrans : ∀ a b c : OrderOp (inst.orderDrugs p),
      s.endTime p a + distMatrix inst (s.tileOf p a) (s.tileOf p b) ≤ s.startTime p b →
      s.endTime p b + distMatrix inst (s.tileOf p b) (s.tileOf p c) ≤ s.startTime p c →
      s.endTime p a + distMatrix inst (s.tileOf p a) (s.tileOf p c) ≤ s.startTime p c := by
    intro a b c hab hbc
    have htri := distMatrix_triangle inst (s.tileOf p a) (s.tileOf p b) (s.tileOf p c)
    have hle : s.startTime p b ≤ s.endTime p b := Nat.le_add_right _ _
    omega
  exact isChain_to_pairwise htrans (s.order_chain p)

/-- In any feasible schedule, every operation `op` of order `p` other than `start` starts no
earlier than `endTime p .start` plus the travel distance from the starting interface. -/
theorem FeasibleSchedule.start_precedes {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) (p : P)
    (op : OrderOp (inst.orderDrugs p)) (hop : op ≠ .start) :
    s.endTime p .start + distMatrix inst (s.tileOf p .start) (s.tileOf p op) ≤
      s.startTime p op := by
  have hp := List.pairwise_cons.mp (s.order_pairwise p)
  apply hp.1 op
  rw [List.mem_append, List.mem_singleton]
  cases op with
  | start => exact absurd rfl hop
  | disp g hg => exact Or.inl ((s.mem_orderSeq_iff p (.disp g hg)).mpr ⟨g, hg, rfl⟩)
  | finish => exact Or.inr rfl

/-- In any feasible schedule, every operation `op` of order `p` other than `finish` finishes
at least the travel distance before `startTime p .finish`. -/
theorem FeasibleSchedule.precedes_finish {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) (p : P)
    (op : OrderOp (inst.orderDrugs p)) (hop : op ≠ .finish) :
    s.endTime p op + distMatrix inst (s.tileOf p op) (s.tileOf p .finish) ≤
      s.startTime p .finish := by
  have hpw := s.order_pairwise p
  have hmem : op ∈ .start :: s.orderSeq p := by
    cases op with
    | start => exact List.mem_cons_self
    | disp g hg =>
      exact List.mem_cons_of_mem _ ((s.mem_orderSeq_iff p (.disp g hg)).mpr ⟨g, hg, rfl⟩)
    | finish => exact absurd rfl hop
  have heq : (.start :: (s.orderSeq p ++ [.finish])) =
      (.start :: s.orderSeq p) ++ [.finish] := rfl
  rw [heq, List.pairwise_append] at hpw
  exact hpw.2.2 op hmem .finish List.mem_cons_self

/-- In any feasible schedule, every operation `op` of order `p` ends no later than
`endTime p .finish`. -/
theorem FeasibleSchedule.endTime_le_finish {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) (p : P)
    (op : OrderOp (inst.orderDrugs p)) :
    s.endTime p op ≤ s.endTime p .finish := by
  by_cases h : op = .finish
  · subst h; exact le_rfl
  · have hle := s.precedes_finish p op h
    have hfin : s.startTime p .finish ≤ s.endTime p .finish := Nat.le_add_right _ _
    omega

/-- Literal pairwise Constraint Programming feasibility predicate encoding the CP constraints:
tile compatibility (`alternative`), pairwise mover `no_overlap` with Manhattan travel matrix,
`start` before every operation (`start_before_start`), every operation ending before `finish`
(`end_before_end`), non-overlapping order wrappers on each mover (`no_overlap(mover_wrap)`),
and non-overlapping operations on identical tiles (`no_overlap(wrapper_identical_tiles)`). -/
def PairwiseCPFeasible {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M)
    (moverOf : P → M)
    (tileOf : ∀ p, OrderOp (inst.orderDrugs p) → Fin inst.numDispTiles ⊕ Fin inst.numInterfaces)
    (startTime : ∀ p, OrderOp (inst.orderDrugs p) → ℕ) : Prop :=
  (∀ p op, TileCompatible inst op (tileOf p op)) ∧
  (∀ p₁ op₁ p₂ op₂, moverOf p₁ = moverOf p₂ →
    (⟨p₁, op₁⟩ : Σ p, OrderOp (inst.orderDrugs p)) ≠ ⟨p₂, op₂⟩ →
    startTime p₁ op₁ + opDuration inst p₁ op₁ +
      distMatrix inst (tileOf p₁ op₁) (tileOf p₂ op₂) ≤ startTime p₂ op₂ ∨
    startTime p₂ op₂ + opDuration inst p₂ op₂ +
      distMatrix inst (tileOf p₂ op₂) (tileOf p₁ op₁) ≤ startTime p₁ op₁) ∧
  (∀ p op, startTime p .start ≤ startTime p op) ∧
  (∀ p op, startTime p op + opDuration inst p op ≤
    startTime p .finish + opDuration inst p .finish) ∧
  (∀ p₁ p₂, p₁ ≠ p₂ → moverOf p₁ = moverOf p₂ →
    startTime p₁ .finish + opDuration inst p₁ .finish ≤ startTime p₂ .start ∨
    startTime p₂ .finish + opDuration inst p₂ .finish ≤ startTime p₁ .start) ∧
  (∀ p₁ op₁ p₂ op₂,
    (⟨p₁, op₁⟩ : Σ p, OrderOp (inst.orderDrugs p)) ≠ ⟨p₂, op₂⟩ →
    tileOf p₁ op₁ = tileOf p₂ op₂ →
    startTime p₁ op₁ + opDuration inst p₁ op₁ ≤ startTime p₂ op₂ ∨
    startTime p₂ op₂ + opDuration inst p₂ op₂ ≤ startTime p₁ op₁)

lemma pairwiseCPFeasible_def {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) (moverOf : P → M)
    (tileOf : ∀ p, OrderOp (inst.orderDrugs p) → Fin inst.numDispTiles ⊕ Fin inst.numInterfaces)
    (startTime : ∀ p, OrderOp (inst.orderDrugs p) → ℕ) :
    PairwiseCPFeasible inst moverOf tileOf startTime ↔
      (∀ p op, TileCompatible inst op (tileOf p op)) ∧
      (∀ p₁ op₁ p₂ op₂, moverOf p₁ = moverOf p₂ →
        (⟨p₁, op₁⟩ : Σ p, OrderOp (inst.orderDrugs p)) ≠ ⟨p₂, op₂⟩ →
        startTime p₁ op₁ + opDuration inst p₁ op₁ +
          distMatrix inst (tileOf p₁ op₁) (tileOf p₂ op₂) ≤ startTime p₂ op₂ ∨
        startTime p₂ op₂ + opDuration inst p₂ op₂ +
          distMatrix inst (tileOf p₂ op₂) (tileOf p₁ op₁) ≤ startTime p₁ op₁) ∧
      (∀ p op, startTime p .start ≤ startTime p op) ∧
      (∀ p op, startTime p op + opDuration inst p op ≤
        startTime p .finish + opDuration inst p .finish) ∧
      (∀ p₁ p₂, p₁ ≠ p₂ → moverOf p₁ = moverOf p₂ →
        startTime p₁ .finish + opDuration inst p₁ .finish ≤ startTime p₂ .start ∨
        startTime p₂ .finish + opDuration inst p₂ .finish ≤ startTime p₁ .start) ∧
      (∀ p₁ op₁ p₂ op₂,
        (⟨p₁, op₁⟩ : Σ p, OrderOp (inst.orderDrugs p)) ≠ ⟨p₂, op₂⟩ →
        tileOf p₁ op₁ = tileOf p₂ op₂ →
        startTime p₁ op₁ + opDuration inst p₁ op₁ ≤ startTime p₂ op₂ ∨
        startTime p₂ op₂ + opDuration inst p₂ op₂ ≤ startTime p₁ op₁) :=
  Iff.rfl

/-- Every `FeasibleSchedule` unconditionally satisfies `PairwiseCPFeasible`. -/
theorem FeasibleSchedule.toPairwiseCPFeasible {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) :
    PairwiseCPFeasible inst s.moverOf s.tileOf s.startTime := by
  refine ⟨s.tileCompat, ?_, ?_, ?_, ?_, s.tile_no_overlap⟩
  · intro p₁ op₁ p₂ op₂ hm hne
    by_cases hp : p₁ = p₂
    · subst hp
      have hop : op₁ ≠ op₂ := fun h ↦ hne (by subst h; rfl)
      have hpw := s.order_pairwise p₁
      have hmem₁ : op₁ ∈ .start :: (s.orderSeq p₁ ++ [.finish]) := by
        cases op₁ with
        | start => exact List.mem_cons_self
        | disp g hg =>
          exact List.mem_cons_of_mem _
            (List.mem_append_left _ ((s.mem_orderSeq_iff p₁ (.disp g hg)).mpr ⟨g, hg, rfl⟩))
        | finish => exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      have hmem₂ : op₂ ∈ .start :: (s.orderSeq p₁ ++ [.finish]) := by
        cases op₂ with
        | start => exact List.mem_cons_self
        | disp g hg =>
          exact List.mem_cons_of_mem _
            (List.mem_append_left _ ((s.mem_orderSeq_iff p₁ (.disp g hg)).mpr ⟨g, hg, rfl⟩))
        | finish => exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      rcases List.append_of_mem hmem₁ with ⟨l₁, l₂, hl⟩
      rw [hl] at hpw hmem₂
      have hmem₂' : op₂ ∈ l₁ ∨ op₂ ∈ l₂ := by
        simp only [List.mem_append, List.mem_cons] at hmem₂
        rcases hmem₂ with h | h | h
        · exact Or.inl h
        · exact absurd h.symm hop
        · exact Or.inr h
      rw [List.pairwise_append] at hpw
      rcases hmem₂' with h₂ | h₂
      · exact Or.inr (hpw.2.2 op₂ h₂ op₁ List.mem_cons_self)
      · exact Or.inl ((List.pairwise_cons.mp hpw.2.1).1 op₂ h₂)
    · have hbridge : ∀ (q₁ q₂ : P) (a : OrderOp (inst.orderDrugs q₁))
          (b : OrderOp (inst.orderDrugs q₂)),
          s.endTime q₁ .finish + distMatrix inst (s.tileOf q₁ .finish) (s.tileOf q₂ .start) ≤
            s.startTime q₂ .start →
          s.endTime q₁ a + distMatrix inst (s.tileOf q₁ a) (s.tileOf q₂ b) ≤
            s.startTime q₂ b := by
        intro q₁ q₂ a b hgap
        have h1 : s.endTime q₁ a + distMatrix inst (s.tileOf q₁ a) (s.tileOf q₁ .finish) ≤
            s.endTime q₁ .finish := by
          by_cases ha : a = .finish
          · subst ha; simp
          · have := s.precedes_finish q₁ a ha
            have hle : s.startTime q₁ .finish ≤ s.endTime q₁ .finish := Nat.le_add_right _ _
            omega
        have h2 : s.startTime q₂ .start +
            distMatrix inst (s.tileOf q₂ .start) (s.tileOf q₂ b) ≤ s.startTime q₂ b := by
          by_cases hb : b = .start
          · subst hb; simp
          · have := s.start_precedes q₂ b hb
            have hle : s.startTime q₂ .start ≤ s.endTime q₂ .start := Nat.le_add_right _ _
            omega
        have ht1 := distMatrix_triangle inst (s.tileOf q₁ a) (s.tileOf q₁ .finish) (s.tileOf q₂ b)
        have ht2 := distMatrix_triangle inst (s.tileOf q₁ .finish) (s.tileOf q₂ .start)
          (s.tileOf q₂ b)
        omega
      rcases s.mover_order_no_overlap p₁ p₂ hp hm with h12 | h21
      · exact Or.inl (hbridge p₁ p₂ op₁ op₂ h12)
      · exact Or.inr (hbridge p₂ p₁ op₂ op₁ h21)
  · intro p op
    by_cases h : op = .start
    · subst h; exact le_rfl
    · have := s.start_precedes p op h
      have hle : s.startTime p .start ≤ s.endTime p .start := Nat.le_add_right _ _
      omega
  · intro p op
    exact s.endTime_le_finish p op
  · intro p₁ p₂ hp hm
    rcases s.mover_order_no_overlap p₁ p₂ hp hm with h12 | h21
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- When every order requires at least one drug and all dispensing durations are positive, the
literal dispensing-only precedence inequalities (`start_before_start` and `end_before_end` on
dispensing operations) already imply `start` precedes and `finish` follows every operation,
yielding full `PairwiseCPFeasible`. -/
theorem PairwiseCPFeasible.of_disp_bounds {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M}
    {moverOf : P → M}
    {tileOf : ∀ p, OrderOp (inst.orderDrugs p) → Fin inst.numDispTiles ⊕ Fin inst.numInterfaces}
    {startTime : ∀ p, OrderOp (inst.orderDrugs p) → ℕ}
    (hfill : ∀ p, ∀ g ∈ inst.orderDrugs p, 0 < inst.fillDuration p g)
    (hnonempty : ∀ p, (inst.orderDrugs p).Nonempty)
    (htile : ∀ p op, TileCompatible inst op (tileOf p op))
    (hmover : ∀ p₁ op₁ p₂ op₂, moverOf p₁ = moverOf p₂ →
      (⟨p₁, op₁⟩ : Σ p, OrderOp (inst.orderDrugs p)) ≠ ⟨p₂, op₂⟩ →
      startTime p₁ op₁ + opDuration inst p₁ op₁ +
        distMatrix inst (tileOf p₁ op₁) (tileOf p₂ op₂) ≤ startTime p₂ op₂ ∨
      startTime p₂ op₂ + opDuration inst p₂ op₂ +
        distMatrix inst (tileOf p₂ op₂) (tileOf p₁ op₁) ≤ startTime p₁ op₁)
    (hsbs : ∀ p g (hg : g ∈ inst.orderDrugs p), startTime p .start ≤ startTime p (.disp g hg))
    (hebe : ∀ p g (hg : g ∈ inst.orderDrugs p),
      startTime p (.disp g hg) + opDuration inst p (.disp g hg) ≤
        startTime p .finish + opDuration inst p .finish)
    (hwrap : ∀ p₁ p₂, p₁ ≠ p₂ → moverOf p₁ = moverOf p₂ →
      startTime p₁ .finish + opDuration inst p₁ .finish ≤ startTime p₂ .start ∨
      startTime p₂ .finish + opDuration inst p₂ .finish ≤ startTime p₁ .start)
    (htile_no : ∀ p₁ op₁ p₂ op₂,
      (⟨p₁, op₁⟩ : Σ p, OrderOp (inst.orderDrugs p)) ≠ ⟨p₂, op₂⟩ →
      tileOf p₁ op₁ = tileOf p₂ op₂ →
      startTime p₁ op₁ + opDuration inst p₁ op₁ ≤ startTime p₂ op₂ ∨
      startTime p₂ op₂ + opDuration inst p₂ op₂ ≤ startTime p₁ op₁) :
    PairwiseCPFeasible inst moverOf tileOf startTime := by
  have hsf : ∀ p, startTime p .start ≤ startTime p .finish := by
    intro p
    rcases hnonempty p with ⟨g, hg⟩
    have h1 := hsbs p g hg
    have h2 := hebe p g hg
    have hgpos := hfill p g hg
    have hne : (⟨p, OrderOp.disp g hg⟩ : Σ q, OrderOp (inst.orderDrugs q)) ≠ ⟨p, .finish⟩ := by
      intro h; cases h
    rcases hmover p (.disp g hg) p .finish rfl hne with hlt | hgt
    · simp only [opDuration_disp] at hlt
      omega
    · simp only [opDuration_disp, opDuration_finish] at h2 hgt
      omega
  refine ⟨htile, hmover, ?_, ?_, hwrap, htile_no⟩
  · intro p op
    cases op with
    | start => exact le_rfl
    | disp g hg => exact hsbs p g hg
    | finish => exact hsf p
  · intro p op
    cases op with
    | start =>
      simp only [opDuration_start, opDuration_finish]
      exact Nat.add_le_add_right (hsf p) _
    | disp g hg => exact hebe p g hg
    | finish => exact le_rfl

/-- Any assignment satisfying the literal pairwise CP constraints `PairwiseCPFeasible` with
strictly positive operation durations constructs a `FeasibleSchedule` (by sorting each order's
dispensing operations by start time), proving that `FeasibleSchedule` introduces no hidden
strengthening beyond the CP model. -/
noncomputable def PairwiseCPFeasible.toFeasibleSchedule {G P M : Type*}
    [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M}
    {moverOf : P → M}
    {tileOf : ∀ p, OrderOp (inst.orderDrugs p) → Fin inst.numDispTiles ⊕ Fin inst.numInterfaces}
    {startTime : ∀ p, OrderOp (inst.orderDrugs p) → ℕ}
    (hcp : PairwiseCPFeasible inst moverOf tileOf startTime)
    (htray : 0 < inst.trayDuration)
    (hfill : ∀ p, ∀ g ∈ inst.orderDrugs p, 0 < inst.fillDuration p g) :
    FeasibleSchedule inst := by
  classical
  rcases hcp with ⟨htile, hmover, hstart, hfinish, hwrap, htile_no⟩
  have hop_pos : ∀ p (op : OrderOp (inst.orderDrugs p)), 0 < opDuration inst p op := by
    intro p op
    cases op with
    | start => exact htray
    | disp g hg => exact hfill p g hg
    | finish => exact htray
  have hsep : ∀ p (a b : OrderOp (inst.orderDrugs p)), a ≠ b →
      startTime p a ≤ startTime p b →
      startTime p a + opDuration inst p a + distMatrix inst (tileOf p a) (tileOf p b) ≤
        startTime p b := by
    intro p a b hab hle
    have hne : (⟨p, a⟩ : Σ q, OrderOp (inst.orderDrugs q)) ≠ ⟨p, b⟩ := by
      intro h; cases h; exact hab rfl
    rcases hmover p a p b rfl hne with h1 | h2
    · exact h1
    · have hbpos := hop_pos p b
      omega
  have hsep_fin : ∀ p (a : OrderOp (inst.orderDrugs p)), a ≠ .finish →
      startTime p a + opDuration inst p a + distMatrix inst (tileOf p a) (tileOf p .finish) ≤
        startTime p .finish := by
    intro p a ha
    have hne : (⟨p, a⟩ : Σ q, OrderOp (inst.orderDrugs q)) ≠ ⟨p, .finish⟩ := by
      intro h; cases h; exact ha rfl
    rcases hmover p a p .finish rfl hne with h1 | h2
    · exact h1
    · have hfa := hfinish p a
      have hapos := hop_pos p a
      omega
  let rawSeq : ∀ p, List (OrderOp (inst.orderDrugs p)) := fun p ↦
    (inst.orderDrugs p).attach.toList.map fun x ↦ OrderOp.disp x.1 x.2
  let leOp : ∀ p, OrderOp (inst.orderDrugs p) → OrderOp (inst.orderDrugs p) → Bool :=
    fun p a b ↦ decide (startTime p a ≤ startTime p b)
  let seq : ∀ p, List (OrderOp (inst.orderDrugs p)) := fun p ↦
    (rawSeq p).mergeSort (leOp p)
  have hperm : ∀ p, (seq p).Perm (rawSeq p) := fun p ↦
    List.mergeSort_perm (rawSeq p) (leOp p)
  have hraw_nodup : ∀ p, (rawSeq p).Nodup := fun p ↦ by
    refine (Finset.nodup_toList _).map ?_
    rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ h
    cases h
    rfl
  have hraw_mem : ∀ p op,
      op ∈ rawSeq p ↔ ∃ (g : G) (hg : g ∈ inst.orderDrugs p), op = .disp g hg := by
    intro p op
    simp only [rawSeq, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨g, hg, rfl⟩
  have hseq_mem : ∀ p op,
      op ∈ seq p ↔ ∃ (g : G) (hg : g ∈ inst.orderDrugs p), op = .disp g hg := fun p op ↦
    (hperm p).mem_iff.trans (hraw_mem p op)
  have hseq_nodup : ∀ p, (seq p).Nodup := fun p ↦
    (hperm p).nodup_iff.mpr (hraw_nodup p)
  refine {
    moverOf := moverOf
    tileOf := tileOf
    startTime := startTime
    tileCompat := htile
    orderSeq := seq
    orderSeq_nodup := hseq_nodup
    mem_orderSeq_iff := hseq_mem
    order_chain := fun p ↦ ?_
    mover_order_no_overlap := fun p₁ p₂ hp hm ↦ ?_
    tile_no_overlap := htile_no
  }
  · have hsort : List.Pairwise (fun a b ↦ leOp p a b = true) (seq p) := by
      refine List.pairwise_mergeSort (le := leOp p) ?_ ?_ (rawSeq p)
      · intro a b c hab hbc
        simp only [leOp, decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc
      · intro a b
        simp only [leOp, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (startTime p a) (startTime p b)
    have hsort_le : List.Pairwise (fun a b ↦ startTime p a ≤ startTime p b) (seq p) :=
      hsort.imp fun hab ↦ by simpa [leOp] using hab
    have hseq_pw : List.Pairwise
        (fun a b ↦ startTime p a + opDuration inst p a +
          distMatrix inst (tileOf p a) (tileOf p b) ≤ startTime p b) (seq p) :=
      (hseq_nodup p).and hsort_le |>.imp fun ⟨hne, hle⟩ ↦ hsep p _ _ hne hle
    have hfull_pw : List.Pairwise
        (fun a b ↦ startTime p a + opDuration inst p a +
          distMatrix inst (tileOf p a) (tileOf p b) ≤ startTime p b)
        (.start :: (seq p ++ [.finish])) := by
      rw [List.pairwise_cons, List.pairwise_append]
      refine ⟨?_, hseq_pw, List.pairwise_singleton _ _, ?_⟩
      · intro b hb
        rw [List.mem_append, List.mem_singleton] at hb
        have hne : OrderOp.start ≠ b := by
          rcases hb with h | rfl
          · rcases (hseq_mem p b).mp h with ⟨g, hg, rfl⟩
            intro h; cases h
          · intro h; cases h
        exact hsep p .start b hne (hstart p b)
      · intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        rcases (hseq_mem p a).mp ha with ⟨g, hg, rfl⟩
        exact hsep_fin p (.disp g hg) (by intro h; cases h)
    exact hfull_pw.isChain
  · have hne : (⟨p₁, OrderOp.finish⟩ : Σ q, OrderOp (inst.orderDrugs q)) ≠ ⟨p₂, .start⟩ := by
      intro h; cases h
    rcases hwrap p₁ p₂ hp hm with h12 | h21
    · rcases hmover p₁ .finish p₂ .start hm hne with hgood | hbad
      · exact Or.inl hgood
      · simp only [opDuration_finish, opDuration_start] at h12 hbad
        omega
    · have hne' : (⟨p₂, OrderOp.finish⟩ : Σ q, OrderOp (inst.orderDrugs q)) ≠ ⟨p₁, .start⟩ := by
        intro h; cases h
      rcases hmover p₂ .finish p₁ .start hm.symm hne' with hgood | hbad
      · exact Or.inr hgood
      · simp only [opDuration_finish, opDuration_start] at h21 hbad
        omega

/-- Makespan of a feasible schedule: maximum completion time over all operations of all orders. -/
def scheduleMakespan {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) : ℕ :=
  Finset.univ.sup (fun x : Σ p, OrderOp (inst.orderDrugs p) ↦ s.endTime x.1 x.2)

lemma scheduleMakespan_def {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) :
    scheduleMakespan s =
      Finset.univ.sup (fun x : Σ p, OrderOp (inst.orderDrugs p) ↦ s.endTime x.1 x.2) := rfl

/-- Every operation completes no later than `scheduleMakespan s`. -/
theorem endTime_le_scheduleMakespan {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst)
    (p : P) (op : OrderOp (inst.orderDrugs p)) :
    s.endTime p op ≤ scheduleMakespan s :=
  Finset.le_sup (f := fun x : Σ q, OrderOp (inst.orderDrugs q) ↦ s.endTime x.1 x.2)
    (Finset.mem_univ ⟨p, op⟩)

/-- Upper-bound characterization of `scheduleMakespan s`. -/
theorem scheduleMakespan_le_iff {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) {C : ℕ} :
    scheduleMakespan s ≤ C ↔ ∀ p op, s.endTime p op ≤ C := by
  rw [scheduleMakespan_def, Finset.sup_le_iff]
  exact ⟨fun h p op ↦ h ⟨p, op⟩ (Finset.mem_univ _), fun h x _ ↦ h x.1 x.2⟩

/-- Because every operation in order `p` completes no later than `finish`, the schedule makespan
equals the maximum `finish` completion time across all orders. -/
theorem scheduleMakespan_eq_sup_finish {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) :
    scheduleMakespan s = Finset.univ.sup (fun p ↦ s.endTime p .finish) := by
  apply le_antisymm
  · rw [scheduleMakespan_le_iff]
    intro p op
    exact (s.endTime_le_finish p op).trans
      (Finset.le_sup (f := fun q ↦ s.endTime q .finish) (Finset.mem_univ p))
  · exact Finset.sup_le fun p _ ↦ endTime_le_scheduleMakespan s p .finish

/-- Optimal makespan of a scheduling instance: minimum makespan over all feasible schedules. -/
noncomputable def optimalScheduleMakespan {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) : ℕ :=
  sInf {C : ℕ | ∃ s : FeasibleSchedule inst, scheduleMakespan s = C}

lemma optimalScheduleMakespan_def {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) :
    optimalScheduleMakespan inst =
      sInf {C : ℕ | ∃ s : FeasibleSchedule inst, scheduleMakespan s = C} := rfl

theorem optimalScheduleMakespan_le {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) :
    optimalScheduleMakespan inst ≤ scheduleMakespan s :=
  Nat.sInf_le ⟨s, rfl⟩

/-! ### Section 3: Order Path Time and the SHPPN Lower Bound -/

/-- Minimum order execution time $\eta'_p$: twice the cartridge exchange duration plus the inner
SHPPN travel cost plus the sum of dispensing durations for all drugs in order `p`. -/
noncomputable def orderPathTime {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) (p : P) : ℕ :=
  2 * inst.trayDuration + shppnCost inst.packing inst.placement (inst.orderDrugs p) +
    ∑ g ∈ inst.orderDrugs p, inst.fillDuration p g

lemma orderPathTime_def {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    (inst : SchedulingInstance G P M) (p : P) :
    orderPathTime inst p =
      2 * inst.trayDuration + shppnCost inst.packing inst.placement (inst.orderDrugs p) +
        ∑ g ∈ inst.orderDrugs p, inst.fillDuration p g := rfl

private lemma chain_telescope {α : Type*} (startT dur : α → ℕ) (coord : α → ℕ × ℕ) :
    ∀ (a : α) (rest : List α),
      List.IsChain
        (fun x y ↦ startT x + dur x + manhattanDist (coord x) (coord y) ≤ startT y)
        (a :: rest) →
      startT a + coordPathLength ((a :: rest).map coord) + ((a :: rest).map dur).sum ≤
        startT ((a :: rest).getLast (List.cons_ne_nil a rest)) +
          dur ((a :: rest).getLast (List.cons_ne_nil a rest))
  | a, [], _ => by simp
  | a, b :: rest, hchain => by
    rw [List.isChain_cons_cons] at hchain
    have ih := chain_telescope startT dur coord b rest hchain.2
    have hlast : (a :: b :: rest).getLast (List.cons_ne_nil a (b :: rest)) =
        (b :: rest).getLast (List.cons_ne_nil b rest) := rfl
    rw [hlast]
    simp only [List.map_cons, coordPathLength_cons_cons, List.sum_cons] at ih ⊢
    omega

private def extractOrderStops {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) (p : P) :
    List (OrderOp (inst.orderDrugs p)) → List (G × Fin inst.numDispTiles)
  | [] => []
  | op :: rest =>
    match op, s.tileOf p op with
    | .disp g _, .inl j => (g, j) :: extractOrderStops s p rest
    | _, _ => extractOrderStops s p rest

private lemma extractOrderStops_coords {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) (p : P) :
    ∀ (l : List (OrderOp (inst.orderDrugs p))),
      (∀ op ∈ l, ∃ g hg, op = .disp g hg) →
      ((extractOrderStops s p l).map Prod.snd).map (dispCoord inst.placement) =
        l.map (fun op ↦ slotCoord inst.placement (s.tileOf p op))
  | [], _ => rfl
  | op :: rest, hl => by
    rcases hl op List.mem_cons_self with ⟨g, hg, rfl⟩
    rcases (s.tileCompat p (.disp g hg)).exists_disp_tile with ⟨j, hj, _⟩
    have ih := extractOrderStops_coords s p rest (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
    simp only [extractOrderStops, hj, List.map_cons, slotCoord_inl, ih]

private lemma extractOrderStops_valid {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) (p : P) :
    ∀ (l : List (OrderOp (inst.orderDrugs p))) (x : G × Fin inst.numDispTiles),
      x ∈ extractOrderStops s p l → x.1 ∈ inst.packing x.2
  | [], _, hx => absurd hx List.not_mem_nil
  | op :: rest, x, hx => by
    cases op with
    | start => exact extractOrderStops_valid s p rest x hx
    | finish => exact extractOrderStops_valid s p rest x hx
    | disp g hg =>
      rcases (s.tileCompat p (.disp g hg)).exists_disp_tile with ⟨j, hj, hgj⟩
      simp only [extractOrderStops, hj, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hgj
      · exact extractOrderStops_valid s p rest x hx'

private lemma mem_extractOrderStops_fst {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) (p : P) :
    ∀ (l : List (OrderOp (inst.orderDrugs p))) (g : G),
      g ∈ (extractOrderStops s p l).map Prod.fst ↔
        ∃ hg : g ∈ inst.orderDrugs p, OrderOp.disp g hg ∈ l
  | [], g => by simp [extractOrderStops]
  | op :: rest, g => by
    cases op with
    | start =>
      simp only [extractOrderStops, List.mem_cons, mem_extractOrderStops_fst]
      exact ⟨fun ⟨hg, h⟩ ↦ ⟨hg, Or.inr h⟩,
        fun ⟨hg, h⟩ ↦ ⟨hg, h.resolve_left (by intro h'; cases h')⟩⟩
    | finish =>
      simp only [extractOrderStops, List.mem_cons, mem_extractOrderStops_fst]
      exact ⟨fun ⟨hg, h⟩ ↦ ⟨hg, Or.inr h⟩,
        fun ⟨hg, h⟩ ↦ ⟨hg, h.resolve_left (by intro h'; cases h')⟩⟩
    | disp g' hg' =>
      rcases (s.tileCompat p (.disp g' hg')).exists_disp_tile with ⟨j, hj, _⟩
      simp only [extractOrderStops, hj, List.map_cons, List.mem_cons, mem_extractOrderStops_fst]
      constructor
      · rintro (rfl | ⟨hg, hmem⟩)
        · exact ⟨hg', Or.inl rfl⟩
        · exact ⟨hg, Or.inr hmem⟩
      · rintro ⟨hg, heq | hmem⟩
        · cases heq; exact Or.inl rfl
        · exact Or.inr ⟨hg, hmem⟩

private lemma nodup_extractOrderStops_fst {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) (p : P) :
    ∀ (l : List (OrderOp (inst.orderDrugs p))),
      l.Nodup → ((extractOrderStops s p l).map Prod.fst).Nodup
  | [], _ => by simp [extractOrderStops]
  | op :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    cases op with
    | start => exact nodup_extractOrderStops_fst s p rest hnd.2
    | finish => exact nodup_extractOrderStops_fst s p rest hnd.2
    | disp g hg =>
      rcases (s.tileCompat p (.disp g hg)).exists_disp_tile with ⟨j, hj, _⟩
      simp only [extractOrderStops, hj, List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_extractOrderStops_fst s p rest hnd.2⟩
      intro hmem
      rcases (mem_extractOrderStops_fst s p rest g).mp hmem with ⟨hg', hrest⟩
      exact hnd.1 hrest

private lemma extractOrderStops_fillDuration_sum {G P M : Type*} [Fintype P] [Fintype M]
    [Nonempty M] {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) (p : P) :
    ∀ (l : List (OrderOp (inst.orderDrugs p))),
      (∀ op ∈ l, ∃ g hg, op = .disp g hg) →
      (l.map (opDuration inst p)).sum =
        (((extractOrderStops s p l).map Prod.fst).map (inst.fillDuration p)).sum
  | [], _ => rfl
  | op :: rest, hl => by
    rcases hl op List.mem_cons_self with ⟨g, hg, rfl⟩
    rcases (s.tileCompat p (.disp g hg)).exists_disp_tile with ⟨j, hj, _⟩
    have ih := extractOrderStops_fillDuration_sum s p rest
      (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
    simp only [extractOrderStops, hj, List.map_cons, List.sum_cons, opDuration_disp, ih]

private lemma list_sum_map_eq_finset_sum {G : Type*} (f : G → ℕ) :
    ∀ (l : List G) (S : Finset G), l.Nodup → (∀ g, g ∈ l ↔ g ∈ S) →
      (l.map f).sum = ∑ g ∈ S, f g
  | [], S, _, hmem => by
    have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun g hg ↦ by
      simpa using (hmem g).mpr hg
    simp [hS]
  | a :: l, S, hnd, hmem => by
    classical
    rw [List.nodup_cons] at hnd
    have haS : a ∈ S := (hmem a).mp List.mem_cons_self
    have hmem' : ∀ g, g ∈ l ↔ g ∈ S.erase a := by
      intro g
      rw [Finset.mem_erase, ← hmem g, List.mem_cons]
      constructor
      · intro hg
        exact ⟨fun h ↦ hnd.1 (h ▸ hg), Or.inr hg⟩
      · rintro ⟨hne, rfl | hg⟩
        · exact absurd rfl hne
        · exact hg
    rw [List.map_cons, List.sum_cons, list_sum_map_eq_finset_sum f l (S.erase a) hnd.2 hmem',
      Finset.add_sum_erase S f haS]

/-- In any feasible schedule, the span `[startTime p .start, endTime p .finish]` of order `p`
is at least `orderPathTime inst p`. -/
theorem orderPathTime_le_order_span {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) (p : P) :
    s.startTime p .start + orderPathTime inst p ≤ s.endTime p .finish := by
  rcases (s.tileCompat p .start).exists_start_iface with ⟨i₀, hi₀⟩
  rcases (s.tileCompat p .finish).exists_finish_iface with ⟨i₁, hi₁⟩
  have hdisp_only : ∀ op ∈ s.orderSeq p, ∃ g hg, op = .disp g hg := fun op hop ↦
    (s.mem_orderSeq_iff p op).mp hop
  let r : DispenserPermRoute inst.packing inst.numInterfaces (inst.orderDrugs p) := {
    startIface := i₀
    endIface := i₁
    stops := extractOrderStops s p (s.orderSeq p)
    nodup_drugs := nodup_extractOrderStops_fst s p (s.orderSeq p) (s.orderSeq_nodup p)
    covers_drugs := fun g ↦ by
      rw [mem_extractOrderStops_fst]
      constructor
      · rintro ⟨hg, _⟩; exact hg
      · intro hg; exact ⟨hg, (s.mem_orderSeq_iff p (.disp g hg)).mpr ⟨g, hg, rfl⟩⟩
    valid_stop := extractOrderStops_valid s p (s.orderSeq p)
  }
  have hshppn : shppnCost inst.packing inst.placement (inst.orderDrugs p) ≤
      r.length inst.placement :=
    shppnCost_le_dispenserPermRoute r
  have hcoords :
      ((.start :: (s.orderSeq p ++ [.finish])).map
        (fun op ↦ slotCoord inst.placement (s.tileOf p op))) =
      r.toSHPPNRoute.coords inst.placement := by
    rw [SHPPNRoute.coords_def]
    simp only [DispenserPermRoute.toSHPPNRoute_startIface,
      DispenserPermRoute.toSHPPNRoute_endIface, DispenserPermRoute.toSHPPNRoute_tiles, r,
      List.map_cons, List.map_append, List.map_nil, hi₀, hi₁, slotCoord_inr,
      extractOrderStops_coords s p (s.orderSeq p) hdisp_only]
  have hlen : coordPathLength
      ((.start :: (s.orderSeq p ++ [.finish])).map
        (fun op ↦ slotCoord inst.placement (s.tileOf p op))) =
      r.length inst.placement := by
    rw [DispenserPermRoute.length_def, SHPPNRoute.length_def, hcoords]
  have hdurs : ((.start :: (s.orderSeq p ++ [.finish])).map (opDuration inst p)).sum =
      2 * inst.trayDuration + ∑ g ∈ inst.orderDrugs p, inst.fillDuration p g := by
    simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append,
      opDuration_start, opDuration_finish, List.sum_nil, Nat.add_zero]
    rw [extractOrderStops_fillDuration_sum s p (s.orderSeq p) hdisp_only]
    have hsum := list_sum_map_eq_finset_sum (inst.fillDuration p)
      ((extractOrderStops s p (s.orderSeq p)).map Prod.fst) (inst.orderDrugs p)
      r.nodup_drugs r.covers_drugs
    rw [hsum]
    omega
  have htele := chain_telescope (s.startTime p) (opDuration inst p)
    (fun op ↦ slotCoord inst.placement (s.tileOf p op))
    .start (s.orderSeq p ++ [.finish])
    (by simpa only [distMatrix_def] using s.order_chain p)
  have hlast : (.start :: (s.orderSeq p ++ [.finish])).getLast (List.cons_ne_nil _ _) =
      .finish := by
    simp
  rw [hlast, hlen, hdurs] at htele
  rw [orderPathTime_def, FeasibleSchedule.endTime_def]
  omega

/-- If a finite family of intervals `[S p, E p]` inside `[0, C]` are pairwise non-overlapping
and each spans at least `w p`, then the sum of `w p` over `F` is at most `C`. -/
theorem sum_nonoverlapping_spans_le {α : Type*} (F : Finset α)
    (S E w : α → ℕ) (C : ℕ)
    (hspan : ∀ p ∈ F, S p + w p ≤ E p)
    (hbound : ∀ p ∈ F, E p ≤ C)
    (hdisj : ∀ p₁ ∈ F, ∀ p₂ ∈ F, p₁ ≠ p₂ → E p₁ ≤ S p₂ ∨ E p₂ ≤ S p₁) :
    ∑ p ∈ F, w p ≤ C := by
  classical
  induction hn : F.card generalizing F C with
  | zero =>
    rw [Finset.card_eq_zero.mp hn, Finset.sum_empty]
    exact Nat.zero_le C
  | succ n ih =>
    have hF : F.Nonempty := Finset.card_pos.mp (by omega)
    let key : α → ℕ := fun p ↦ E p * (C + 1) + S p
    rcases Finset.exists_max_image F key hF with ⟨pMax, hpMax, hmax⟩
    have hcard : (F.erase pMax).card = n := by
      rw [Finset.card_erase_of_mem hpMax, hn]
      rfl
    have hbound' : ∀ q ∈ F.erase pMax, E q ≤ S pMax := by
      intro q hq
      rcases Finset.mem_erase.mp hq with ⟨hne, hqF⟩
      rcases hdisj q hqF pMax hpMax hne with hle | hge
      · exact hle
      · have hkey : E q * (C + 1) + S q ≤ E pMax * (C + 1) + S pMax := hmax q hqF
        have hSq : S q ≤ E q := le_trans (Nat.le_add_right _ _) (hspan q hqF)
        have hSpMax : S pMax ≤ E pMax := le_trans (Nat.le_add_right _ _) (hspan pMax hpMax)
        have hEpMax : E pMax ≤ C := hbound pMax hpMax
        have hEq_le : E q ≤ E pMax := by
          by_contra hlt
          push Not at hlt
          have hmul : (E pMax + 1) * (C + 1) ≤ E q * (C + 1) :=
            Nat.mul_le_mul_right (C + 1) hlt
          have hlt2 : E pMax * (C + 1) + S pMax < (E pMax + 1) * (C + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
            omega
          omega
        have hEq_eq : E q = E pMax := by omega
        rw [hEq_eq] at hkey
        omega
    have hih := ih (F.erase pMax) (S pMax)
      (fun q hq ↦ hspan q (Finset.mem_of_mem_erase hq))
      hbound'
      (fun q₁ hq₁ q₂ hq₂ hne ↦
        hdisj q₁ (Finset.mem_of_mem_erase hq₁) q₂ (Finset.mem_of_mem_erase hq₂) hne)
      hcard
    rw [← Finset.add_sum_erase F w hpMax]
    have hpSpan := hspan pMax hpMax
    have hpBound := hbound pMax hpMax
    omega

/-- In any feasible schedule, the total `orderPathTime` of all orders assigned to mover `m`
never exceeds the schedule makespan. -/
theorem sum_orderPathTime_on_mover_le_makespan {G P M : Type*} [Fintype P] [Fintype M]
    [Nonempty M] [DecidableEq M] {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst)
    (m : M) :
    ∑ p ∈ Finset.univ.filter (fun p ↦ s.moverOf p = m), orderPathTime inst p ≤
      scheduleMakespan s := by
  classical
  refine sum_nonoverlapping_spans_le
    (Finset.univ.filter (fun p ↦ s.moverOf p = m))
    (fun p ↦ s.startTime p .start) (fun p ↦ s.endTime p .finish)
    (orderPathTime inst) (scheduleMakespan s) ?_ ?_ ?_
  · intro p _
    exact orderPathTime_le_order_span s p
  · intro p _
    exact endTime_le_scheduleMakespan s p .finish
  · intro p₁ hp₁ p₂ hp₂ hne
    have hm₁ : s.moverOf p₁ = m := (Finset.mem_filter.mp hp₁).2
    have hm₂ : s.moverOf p₂ = m := (Finset.mem_filter.mp hp₂).2
    rcases s.mover_order_no_overlap p₁ p₂ hne (hm₁.trans hm₂.symm) with h12 | h21
    · exact Or.inl (by rw [FeasibleSchedule.endTime_def]; omega)
    · exact Or.inr (by rw [FeasibleSchedule.endTime_def]; omega)

/-- SHPPN lower bound on operational schedule makespan: the optimal makespan of the identical
parallel-machine scheduling problem with unit speeds and job processing times `orderPathTime inst`
is a lower bound on the makespan of every feasible schedule. -/
theorem shppn_lower_bound {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (s : FeasibleSchedule inst) :
    Scheduling.optimalUniformMakespan (fun _ : M ↦ (1 : ℝ))
        (fun p : P ↦ (orderPathTime inst p : ℝ)) ≤
      (scheduleMakespan s : ℝ) := by
  classical
  refine (Scheduling.optimalUniformMakespan_le _ _ s.moverOf).trans ?_
  rw [Scheduling.uniformMakespan_le_iff]
  intro m
  rw [Scheduling.uniformMachineLoad_eq_filter, div_one]
  exact_mod_cast sum_orderPathTime_on_mover_le_makespan s m

/-- Whenever a scheduling instance admits at least one feasible schedule, the SHPPN identical
parallel-machine makespan is a lower bound on `optimalScheduleMakespan inst`. -/
theorem shppn_lower_bound_le_optimalMakespan {G P M : Type*} [Fintype P] [Fintype M] [Nonempty M]
    {inst : SchedulingInstance G P M} (hfeas : Nonempty (FeasibleSchedule inst)) :
    Scheduling.optimalUniformMakespan (fun _ : M ↦ (1 : ℝ))
        (fun p : P ↦ (orderPathTime inst p : ℝ)) ≤
      (optimalScheduleMakespan inst : ℝ) := by
  rcases hfeas with ⟨s₀⟩
  have hmem : optimalScheduleMakespan inst ∈
      {C : ℕ | ∃ s : FeasibleSchedule inst, scheduleMakespan s = C} :=
    Nat.sInf_mem ⟨scheduleMakespan s₀, s₀, rfl⟩
  rcases hmem with ⟨s, hs⟩
  rw [← hs]
  exact shppn_lower_bound s

/-! ### Section 4: Non-Vacuity, Tightness, and Dispenser Contention Witnesses -/

private noncomputable def tightPlacement : Placement (lineLayout 4) 2 2 where
  toFun
    | .inr 0 => ⟨(1, 1), by simp⟩
    | .inl 0 => ⟨(1, 2), by simp⟩
    | .inl 1 => ⟨(1, 3), by simp⟩
    | .inr 1 => ⟨(1, 4), by simp⟩
  invFun h :=
    match h.1.2 with
    | 1 => .inr 0
    | 2 => .inl 0
    | 3 => .inl 1
    | _ => .inr 1
  left_inv s := by rcases s with j | j <;> fin_cases j <;> rfl
  right_inv h := by
    rcases h with ⟨⟨r, c⟩, hc⟩
    rw [mem_lineLayout_iff] at hc
    rcases hc with ⟨hr, hc1, hc4⟩
    dsimp only at hr hc1 hc4
    subst hr
    have hcases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> rfl

private noncomputable abbrev tightInstance : SchedulingInstance (Fin 2) (Fin 2) (Fin 2) where
  layout := lineLayout 4
  numDispTiles := 2
  numInterfaces := 2
  packing := fun j ↦ {j}
  placement := tightPlacement
  orderDrugs := fun p ↦ {p}
  fillDuration := fun _ _ ↦ 2
  trayDuration := 1

private lemma two_le_route_of_mem_tile {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    {D : Fin k → Finset G} {φ : Placement H k m} {S : Finset G}
    (r : SHPPNRoute D m S) (j : Fin k) (hj : j ∈ r.tiles)
    (hdist : ∀ i : Fin m, 1 ≤ manhattanDist (ifaceCoord φ i) (dispCoord φ j)) :
    2 ≤ r.length φ := by
  rcases List.append_of_mem hj with ⟨l₁, l₂, htiles⟩
  have hlen : r.length φ =
      coordPathLength
        ((ifaceCoord φ r.startIface :: l₁.map (dispCoord φ)) ++
          dispCoord φ j :: (l₂.map (dispCoord φ) ++ [ifaceCoord φ r.endIface])) := by
    rw [SHPPNRoute.length_def, SHPPNRoute.coords_def, htiles]
    simp
  rw [hlen, coordPathLength_append_cons]
  have h1 : 1 ≤ coordPathLength
      ((ifaceCoord φ r.startIface :: l₁.map (dispCoord φ)) ++ [dispCoord φ j]) := by
    have hlast :
        ((ifaceCoord φ r.startIface :: (l₁.map (dispCoord φ) ++ [dispCoord φ j])).getLast
          (List.cons_ne_nil _ _)) = dispCoord φ j := by simp
    have hm := manhattanDist_le_coordPathLength (ifaceCoord φ r.startIface)
      (l₁.map (dispCoord φ) ++ [dispCoord φ j])
    rw [hlast] at hm
    have hd := hdist r.startIface
    simpa [List.cons_append] using hd.trans hm
  have h2 : 1 ≤ coordPathLength
      (dispCoord φ j :: (l₂.map (dispCoord φ) ++ [ifaceCoord φ r.endIface])) := by
    have hlast :
        ((dispCoord φ j :: (l₂.map (dispCoord φ) ++ [ifaceCoord φ r.endIface])).getLast
          (List.cons_ne_nil _ _)) = ifaceCoord φ r.endIface := by simp
    have hm := manhattanDist_le_coordPathLength (dispCoord φ j)
      (l₂.map (dispCoord φ) ++ [ifaceCoord φ r.endIface])
    rw [hlast, manhattanDist_comm] at hm
    exact (hdist r.endIface).trans hm
  omega

private lemma tightInstance_shppnCost (p : Fin 2) :
    shppnCost tightInstance.packing tightInstance.placement (tightInstance.orderDrugs p) = 2 := by
  apply le_antisymm
  · let r : SHPPNRoute tightInstance.packing 2 (tightInstance.orderDrugs p) := {
      startIface := p
      endIface := p
      tiles := [p]
      covers := fun g hg ↦ by
        rw [Finset.mem_singleton.mp hg]
        exact ⟨p, List.mem_cons_self, Finset.mem_singleton_self p⟩
    }
    have hle := shppnCost_le (φ := tightInstance.placement) r
    have hlen : r.length tightInstance.placement = 2 := by
      fin_cases p <;>
        simp [r, SHPPNRoute.length_def, SHPPNRoute.coords_def, ifaceCoord_def, dispCoord_def,
          tightPlacement, manhattanDist_def, Nat.dist]
    exact hle.trans hlen.le
  · have hfeas : OrderFeasible tightInstance.packing 2 (tightInstance.orderDrugs p) := by
      refine ⟨by omega, fun g hg ↦ ?_⟩
      rw [Finset.mem_singleton.mp hg]
      exact ⟨p, Finset.mem_singleton_self p⟩
    rw [le_shppnCost_iff hfeas]
    intro r
    rcases r.covers p (Finset.mem_singleton_self p) with ⟨j, hj, hpg⟩
    have hjp : j = p := (Finset.mem_singleton.mp hpg).symm
    subst j
    refine two_le_route_of_mem_tile r p hj fun i ↦ ?_
    fin_cases p <;> fin_cases i <;>
      simp [ifaceCoord_def, dispCoord_def, tightPlacement, manhattanDist_def, Nat.dist]

private lemma tightInstance_orderPathTime (p : Fin 2) : orderPathTime tightInstance p = 6 := by
  rw [orderPathTime_def, tightInstance_shppnCost p]
  simp

/-- Tightness and non-vacuity witness: there exists a 2-mover, 2-order, 2-drug, 2-interface
scheduling instance with strictly positive durations and travel distances admitting a feasible
schedule whose makespan equals the SHPPN parallel-machine lower bound exactly. -/
theorem exists_feasibleSchedule_tight :
    ∃ (inst : SchedulingInstance (Fin 2) (Fin 2) (Fin 2)) (s : FeasibleSchedule inst),
      0 < inst.trayDuration ∧
      (∀ p, ∀ g ∈ inst.orderDrugs p, 0 < inst.fillDuration p g) ∧
      Scheduling.optimalUniformMakespan (fun _ : Fin 2 ↦ (1 : ℝ))
          (fun p : Fin 2 ↦ (orderPathTime inst p : ℝ)) =
        (scheduleMakespan s : ℝ) := by
  let s : FeasibleSchedule tightInstance := {
    moverOf := id
    tileOf := fun p op ↦
      match op with
      | .start => .inr p
      | .disp _ _ => .inl p
      | .finish => .inr p
    startTime := fun _ op ↦
      match op with
      | .start => 0
      | .disp _ _ => 2
      | .finish => 5
    tileCompat := fun p op ↦ by
      cases op with
      | start => trivial
      | finish => trivial
      | disp g hg => exact hg
    orderSeq := fun p ↦ [.disp p (Finset.mem_singleton_self p)]
    orderSeq_nodup := fun _ ↦ List.nodup_singleton _
    mem_orderSeq_iff := fun p op ↦ by
      simp only [List.mem_singleton]
      constructor
      · intro h; exact ⟨p, Finset.mem_singleton_self p, h⟩
      · rintro ⟨g, hg, rfl⟩
        have hgp : g = p := Finset.mem_singleton.mp hg
        subst hgp; rfl
    order_chain := fun p ↦ by
      fin_cases p <;>
        simp [List.isChain_cons_cons, opDuration_start, opDuration_disp,
          distMatrix_def, slotCoord_def, tightPlacement, manhattanDist_def, Nat.dist]
    mover_order_no_overlap := fun p₁ p₂ hp hm ↦ absurd hm hp
    tile_no_overlap := fun p₁ op₁ p₂ op₂ hne htile ↦ by
      cases op₁ <;> cases op₂ <;> cases htile
      · exact absurd rfl hne
      · exact Or.inl (by simp)
      · rename_i g₁ hg₁ g₂ hg₂
        have h1 : g₁ = p₁ := Finset.mem_singleton.mp hg₁
        have h2 : g₂ = p₁ := Finset.mem_singleton.mp hg₂
        subst g₁; subst g₂; exact absurd rfl hne
      · exact Or.inr (by simp)
      · exact absurd rfl hne
  }
  have hms : scheduleMakespan s = 6 := by
    rw [scheduleMakespan_eq_sup_finish]
    apply le_antisymm
    · exact Finset.sup_le fun p _ ↦ by simp [s]
    · exact le_trans (by simp [s])
        (Finset.le_sup (f := fun p ↦ s.endTime p .finish) (Finset.mem_univ (0 : Fin 2)))
  refine ⟨tightInstance, s, Nat.zero_lt_one, fun _ _ _ ↦ Nat.zero_lt_two, ?_⟩
  apply le_antisymm
  · exact shppn_lower_bound s
  · have hlb := Scheduling.sum_div_sum_le_optimalUniformMakespan
      (M := Fin 2) (J := Fin 2) (v := fun _ ↦ (1 : ℝ)) (fun _ ↦ by norm_num)
      (fun p ↦ (orderPathTime tightInstance p : ℝ))
    have hsum : (∑ p : Fin 2, (orderPathTime tightInstance p : ℝ)) /
        (∑ _ : Fin 2, (1 : ℝ)) = 6 := by
      simp [tightInstance_orderPathTime]
    rw [hsum] at hlb
    simpa [hms] using hlb

private noncomputable def gapPlacement : Placement (lineLayout 3) 1 2 where
  toFun
    | .inr 0 => ⟨(1, 1), by simp⟩
    | .inl 0 => ⟨(1, 2), by simp⟩
    | .inr 1 => ⟨(1, 3), by simp⟩
  invFun h :=
    match h.1.2 with
    | 1 => .inr 0
    | 2 => .inl 0
    | _ => .inr 1
  left_inv s := by rcases s with j | j <;> fin_cases j <;> rfl
  right_inv h := by
    rcases h with ⟨⟨r, c⟩, hc⟩
    rw [mem_lineLayout_iff] at hc
    rcases hc with ⟨hr, hc1, hc3⟩
    dsimp only at hr hc1 hc3
    subst hr
    have hcases : c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hcases with rfl | rfl | rfl <;> rfl

private noncomputable abbrev gapInstance : SchedulingInstance (Fin 1) (Fin 2) (Fin 2) where
  layout := lineLayout 3
  numDispTiles := 1
  numInterfaces := 2
  packing := fun _ ↦ {0}
  placement := gapPlacement
  orderDrugs := fun _ ↦ {0}
  fillDuration := fun _ _ ↦ 2
  trayDuration := 1

private lemma gapInstance_shppnCost (p : Fin 2) :
    shppnCost gapInstance.packing gapInstance.placement (gapInstance.orderDrugs p) = 2 := by
  apply le_antisymm
  · let r : SHPPNRoute gapInstance.packing 2 (gapInstance.orderDrugs p) := {
      startIface := 0
      endIface := 0
      tiles := [0]
      covers := fun g hg ↦ by
        rw [Finset.mem_singleton.mp hg]
        exact ⟨0, List.mem_cons_self, Finset.mem_singleton_self 0⟩
    }
    have hle := shppnCost_le (φ := gapInstance.placement) r
    have hlen : r.length gapInstance.placement = 2 := by
      simp [r, SHPPNRoute.length_def, SHPPNRoute.coords_def, ifaceCoord_def, dispCoord_def,
        gapPlacement, manhattanDist_def, Nat.dist]
    exact hle.trans hlen.le
  · have hfeas : OrderFeasible gapInstance.packing 2 (gapInstance.orderDrugs p) := by
      refine ⟨by omega, fun g hg ↦ ?_⟩
      rw [Finset.mem_singleton.mp hg]
      exact ⟨0, Finset.mem_singleton_self 0⟩
    rw [le_shppnCost_iff hfeas]
    intro r
    rcases r.covers 0 (Finset.mem_singleton_self 0) with ⟨j, hj, _⟩
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    refine two_le_route_of_mem_tile r 0 hj fun i ↦ ?_
    fin_cases i <;>
      simp [ifaceCoord_def, dispCoord_def, gapPlacement, manhattanDist_def, Nat.dist]

private lemma gapInstance_orderPathTime (p : Fin 2) : orderPathTime gapInstance p = 6 := by
  rw [orderPathTime_def, gapInstance_shppnCost p]
  simp

/-- Strict contention-gap witness: there exists a 2-mover, 2-order scheduling instance sharing a
single dispenser tile (with a feasible schedule of makespan 8) such that every feasible schedule
has makespan strictly exceeding the SHPPN parallel-machine lower bound (6) due to dispenser
contention. -/
theorem exists_feasibleSchedule_strict_gap :
    ∃ inst : SchedulingInstance (Fin 1) (Fin 2) (Fin 2),
      Nonempty (FeasibleSchedule inst) ∧
      ∀ s : FeasibleSchedule inst,
        Scheduling.optimalUniformMakespan (fun _ : Fin 2 ↦ (1 : ℝ))
            (fun p : Fin 2 ↦ (orderPathTime inst p : ℝ)) <
          (scheduleMakespan s : ℝ) := by
  let s₀ : FeasibleSchedule gapInstance := {
    moverOf := id
    tileOf := fun p op ↦
      match op with
      | .start => .inr p
      | .disp _ _ => .inl 0
      | .finish => .inr p
    startTime := fun p op ↦
      match p, op with
      | 0, .start => 0
      | 0, .disp _ _ => 2
      | 0, .finish => 5
      | 1, .start => 0
      | 1, .disp _ _ => 4
      | 1, .finish => 7
    tileCompat := fun p op ↦ by
      cases op with
      | start => trivial
      | finish => trivial
      | disp g hg => exact hg
    orderSeq := fun _ ↦ [.disp 0 (Finset.mem_singleton_self 0)]
    orderSeq_nodup := fun _ ↦ List.nodup_singleton _
    mem_orderSeq_iff := fun _ op ↦ by
      simp only [List.mem_singleton]
      constructor
      · intro h; exact ⟨0, Finset.mem_singleton_self 0, h⟩
      · rintro ⟨g, hg, rfl⟩
        have hg0 : g = 0 := Subsingleton.elim g 0
        subst hg0; rfl
    order_chain := fun p ↦ by
      fin_cases p <;>
        simp [List.isChain_cons_cons, opDuration_start, opDuration_disp,
          distMatrix_def, slotCoord_def, gapPlacement, manhattanDist_def, Nat.dist]
    mover_order_no_overlap := fun p₁ p₂ hp hm ↦ absurd hm hp
    tile_no_overlap := fun p₁ op₁ p₂ op₂ hne htile ↦ by
      cases op₁ <;> cases op₂ <;> cases htile
      · exact absurd rfl hne
      · fin_cases p₁ <;> exact Or.inl (by simp)
      · rename_i g₁ hg₁ g₂ hg₂
        have h1 : g₁ = 0 := Subsingleton.elim g₁ 0
        have h2 : g₂ = 0 := Subsingleton.elim g₂ 0
        subst g₁; subst g₂
        fin_cases p₁ <;> fin_cases p₂
        · exact absurd rfl hne
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
        · exact absurd rfl hne
      · fin_cases p₁ <;> exact Or.inr (by simp)
      · exact absurd rfl hne
  }
  refine ⟨gapInstance, ⟨s₀⟩, fun s ↦ ?_⟩
  have hlb_le : Scheduling.optimalUniformMakespan (fun _ : Fin 2 ↦ (1 : ℝ))
      (fun p : Fin 2 ↦ (orderPathTime gapInstance p : ℝ)) ≤ 6 := by
    refine (Scheduling.optimalUniformMakespan_le _ _ id).trans ?_
    rw [Scheduling.uniformMakespan_le_iff]
    intro m
    rw [Scheduling.uniformMachineLoad_eq_filter, div_one]
    fin_cases m <;> simp [gapInstance_orderPathTime, Finset.filter_eq']
  have hms_ge : 8 ≤ scheduleMakespan s := by
    let d : ∀ p : Fin 2, OrderOp (gapInstance.orderDrugs p) :=
      fun _ ↦ .disp 0 (Finset.mem_singleton_self 0)
    have htray : gapInstance.trayDuration = 1 := rfl
    have hdur : ∀ p : Fin 2, opDuration gapInstance p (d p) = 2 := fun _ ↦ rfl
    have hend : ∀ p : Fin 2, s.endTime p (d p) = s.startTime p (d p) + 2 := fun _ ↦ rfl
    have htile_disp : ∀ p : Fin 2, s.tileOf p (d p) = .inl 0 := fun p ↦ by
      rcases (s.tileCompat p (d p)).exists_disp_tile with ⟨j, hj, _⟩
      have hj0 : j = 0 := Subsingleton.elim j 0
      simpa [hj0] using hj
    have hdist_if : ∀ i : Fin 2,
        distMatrix gapInstance (.inr i) (.inl 0) = 1 := fun i ↦ by
      fin_cases i <;>
        simp [distMatrix_def, slotCoord_def, gapPlacement, manhattanDist_def, Nat.dist]
    have hstart_ge : ∀ p : Fin 2, 2 ≤ s.startTime p (d p) := fun p ↦ by
      have hp := s.start_precedes p (d p) (by intro h; cases h)
      rcases (s.tileCompat p .start).exists_start_iface with ⟨i, hi⟩
      rw [hi, htile_disp p, hdist_if i, FeasibleSchedule.endTime_def, opDuration_start,
        htray] at hp
      omega
    have hfin_ge : ∀ p : Fin 2, s.endTime p (d p) + 2 ≤ s.endTime p .finish := fun p ↦ by
      have hp := s.precedes_finish p (d p) (by intro h; cases h)
      rcases (s.tileCompat p .finish).exists_finish_iface with ⟨i, hi⟩
      rw [htile_disp p, hi, distMatrix_comm, hdist_if i] at hp
      rw [FeasibleSchedule.endTime_def s p .finish, opDuration_finish, htray]
      omega
    have hne : (⟨(0 : Fin 2), d 0⟩ : Σ p, OrderOp (gapInstance.orderDrugs p)) ≠
        ⟨(1 : Fin 2), d 1⟩ := by
      intro h; cases h
    rcases s.tile_no_overlap 0 (d 0) 1 (d 1) hne
        ((htile_disp 0).trans (htile_disp 1).symm) with h01 | h10
    · have hs0 := hstart_ge 0
      have hf1 := hfin_ge 1
      have hms1 := endTime_le_scheduleMakespan s 1 .finish
      rw [hdur 0] at h01
      rw [hend 1] at hf1
      omega
    · have hs1 := hstart_ge 1
      have hf0 := hfin_ge 0
      have hms0 := endTime_le_scheduleMakespan s 0 .finish
      rw [hdur 1] at h10
      rw [hend 0] at hf0
      omega
  have hms_real : (8 : ℝ) ≤ (scheduleMakespan s : ℝ) := by exact_mod_cast hms_ge
  linarith

end Papers.arxiv_2604_21029
