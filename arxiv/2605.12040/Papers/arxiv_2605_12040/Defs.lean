module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Georgios Birmpas, Georgios
   Chionas, Piotr Krysta, "Position Auctions with a Capacity Constraint", arXiv:2605.12040,
   https://arxiv.org/abs/2605.12040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Mechanism.LinearValuation
public import CslibFrontier.GameTheory.Mechanism.Myerson
public import CslibFrontier.GameTheory.Mechanism.Randomized
public import CslibFrontier.GameTheory.Mechanism.SingleParameter
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capacity-Constrained Matching and Position Auctions: Core Definitions

Core mathematical models, feasibility predicates, single-item baseline `G(v_max)`, and upstream
`Cslib` mechanism-design bridges for *Position Auctions with a Capacity Constraint*
(`arXiv:2605.12040`, Section 2).

## Main definitions

* `MatchingInstance`, `ValidMatchingInstance`, `StrictMatchingInstance`: general
  capacity-constrained bipartite matching instances between `n` agents and `k` positions.
* `PositionAuction`, `ValidPositionAuction`, `StrictPositionAuction`: single-parameter position
  auctions with strictly decreasing click-through rates `a₁ > ⋯ > aₖ ≥ 0`, public ad sizes
  `sᵢ > 0`, and global capacity `W`.
* `Allocation`, `IsMatching`, `usedCapacity`, `welfare`, `IsFeasibleWith`, `IsFeasible`,
  `maxFeasibleSingleValue`, `gVMax`: matchings, social welfare, and single-item baseline
  `G(v_max)`.
* `IsTruthfulMechanism`, `IsMonotoneRule`, `IsUniversallyTruthfulMechanism`,
  `twoBranchRandomized`: bridges to `Cslib.GameTheory.SingleParameter` and
  `Cslib.GameTheory.RandomizedMechanism` (Definitions 1 and 2, `main.tex:274-288`).
-/

public section

namespace Papers.arxiv_2605_12040

open scoped NNReal

/-! ### Matching and Position Auction Instances -/

/-- A general capacity-constrained bipartite matching instance (`main.tex:253`) with `n` agents,
`k` positions, edge values `val i j`, agent ad sizes `size i`, and global capacity `cap`. -/
@[ext] structure MatchingInstance (n k : ℕ) where
  /-- Value `v_{ij}` of assigning agent `i` to position `j`. -/
  val : Fin n → Fin k → ℝ
  /-- Ad size `s_i` of agent `i`. -/
  size : Fin n → ℝ
  /-- Global page capacity `W`. -/
  cap : ℝ

/-- Density `d_{ij} = v_{ij} / s_i` of assigning agent `i` to position `j` (`main.tex:255`). -/
@[expose] noncomputable def MatchingInstance.density {n k : ℕ} (inst : MatchingInstance n k)
    (i : Fin n) (j : Fin k) : ℝ :=
  inst.val i j / inst.size i

/-- Density equals value divided by size. -/
theorem MatchingInstance.density_eq {n k : ℕ} (inst : MatchingInstance n k)
    (i : Fin n) (j : Fin k) : inst.density i j = inst.val i j / inst.size i := rfl

/-- Standing validity hypotheses for a capacity-constrained matching instance: nonnegative values,
strictly positive sizes fitting within the nonnegative capacity (`s_i ≤ W`, matching
`main.tex:253,436`). -/
structure ValidMatchingInstance {n k : ℕ} (inst : MatchingInstance n k) : Prop where
  /-- Edge values are nonnegative. -/
  val_nonneg : ∀ i j, 0 ≤ inst.val i j
  /-- Agent sizes are strictly positive. -/
  size_pos : ∀ i, 0 < inst.size i
  /-- Global capacity is nonnegative. -/
  cap_nonneg : 0 ≤ inst.cap
  /-- Every agent individually fits in the global capacity. -/
  size_le_cap : ∀ i, inst.size i ≤ inst.cap

/-- Strict-positivity hypotheses for a capacity-constrained matching instance (`v_{ij} > 0`,
`s_i > 0`, `W > 0`, `s_i ≤ W`, matching `main.tex:253`). -/
structure StrictMatchingInstance {n k : ℕ} (inst : MatchingInstance n k) : Prop where
  /-- Edge values are strictly positive. -/
  val_pos : ∀ i j, 0 < inst.val i j
  /-- Agent sizes are strictly positive. -/
  size_pos : ∀ i, 0 < inst.size i
  /-- Global capacity is strictly positive. -/
  cap_pos : 0 < inst.cap
  /-- Every agent individually fits in the global capacity. -/
  size_le_cap : ∀ i, inst.size i ≤ inst.cap

/-- Every strictly positive matching instance is a valid matching instance. -/
theorem StrictMatchingInstance.toValid {n k : ℕ} {inst : MatchingInstance n k}
    (h : StrictMatchingInstance inst) : ValidMatchingInstance inst where
  val_nonneg i j := (h.val_pos i j).le
  size_pos := h.size_pos
  cap_nonneg := h.cap_pos.le
  size_le_cap := h.size_le_cap

/-- A position auction with a capacity constraint (`main.tex:255`): `n` single-parameter agents
with public sizes `size i`, `k` positions with publicly known click-through rates `ctr j`, and
global page capacity `cap`. -/
@[ext] structure PositionAuction (n k : ℕ) where
  /-- Position click-through rates `a_1 > a_2 > ⋯ > a_k ≥ 0`. -/
  ctr : Fin k → ℝ
  /-- Public ad sizes `s_i > 0`. -/
  size : Fin n → ℝ
  /-- Global page capacity `W`. -/
  cap : ℝ

/-- The matching instance induced by a position auction `P` and bid/value profile `b`, with
realized values `v_{ij} = b_i · a_j` (`main.tex:255`). -/
@[expose] def PositionAuction.toMatchingInstance {n k : ℕ} (P : PositionAuction n k)
    (b : Fin n → ℝ) : MatchingInstance n k where
  val i j := b i * P.ctr j
  size := P.size
  cap := P.cap

/-- Value projection of `PositionAuction.toMatchingInstance`. -/
@[simp] theorem PositionAuction.toMatchingInstance_val {n k : ℕ} (P : PositionAuction n k)
    (b : Fin n → ℝ) (i : Fin n) (j : Fin k) :
    (P.toMatchingInstance b).val i j = b i * P.ctr j := rfl

/-- Size projection of `PositionAuction.toMatchingInstance`. -/
@[simp] theorem PositionAuction.toMatchingInstance_size {n k : ℕ} (P : PositionAuction n k)
    (b : Fin n → ℝ) : (P.toMatchingInstance b).size = P.size := rfl

/-- Capacity projection of `PositionAuction.toMatchingInstance`. -/
@[simp] theorem PositionAuction.toMatchingInstance_cap {n k : ℕ} (P : PositionAuction n k)
    (b : Fin n → ℝ) : (P.toMatchingInstance b).cap = P.cap := rfl

/-- Density formula for the matching instance induced by a position auction. -/
theorem PositionAuction.toMatchingInstance_density {n k : ℕ} (P : PositionAuction n k)
    (b : Fin n → ℝ) (i : Fin n) (j : Fin k) :
    (P.toMatchingInstance b).density i j = b i * P.ctr j / P.size i := rfl

/-- Standing validity hypotheses for a position auction (`main.tex:255`): strictly decreasing
nonnegative CTRs, strictly positive sizes fitting within capacity `W ≥ 0`. -/
structure ValidPositionAuction {n k : ℕ} (P : PositionAuction n k) : Prop where
  /-- CTRs are strictly decreasing in position index. -/
  ctr_strictAnti : StrictAnti P.ctr
  /-- CTRs are nonnegative. -/
  ctr_nonneg : ∀ j, 0 ≤ P.ctr j
  /-- Ad sizes are strictly positive. -/
  size_pos : ∀ i, 0 < P.size i
  /-- Global capacity is nonnegative. -/
  cap_nonneg : 0 ≤ P.cap
  /-- Every ad individually fits in the global capacity. -/
  size_le_cap : ∀ i, P.size i ≤ P.cap

/-- Strictly positive position auction hypotheses (`a_j > 0`, `s_i > 0`, `W > 0`, `s_i ≤ W`). -/
structure StrictPositionAuction {n k : ℕ} (P : PositionAuction n k) : Prop where
  /-- CTRs are strictly decreasing in position index. -/
  ctr_strictAnti : StrictAnti P.ctr
  /-- CTRs are strictly positive. -/
  ctr_pos : ∀ j, 0 < P.ctr j
  /-- Ad sizes are strictly positive. -/
  size_pos : ∀ i, 0 < P.size i
  /-- Global capacity is strictly positive. -/
  cap_pos : 0 < P.cap
  /-- Every ad individually fits in the global capacity. -/
  size_le_cap : ∀ i, P.size i ≤ P.cap

/-- Every strictly positive position auction is a valid position auction. -/
theorem StrictPositionAuction.toValid {n k : ℕ} {P : PositionAuction n k}
    (h : StrictPositionAuction P) : ValidPositionAuction P where
  ctr_strictAnti := h.ctr_strictAnti
  ctr_nonneg j := (h.ctr_pos j).le
  size_pos := h.size_pos
  cap_nonneg := h.cap_pos.le
  size_le_cap := h.size_le_cap

/-- A valid position auction paired with nonnegative bids yields a valid matching instance. -/
theorem ValidPositionAuction.toValidMatchingInstance {n k : ℕ} {P : PositionAuction n k}
    (hP : ValidPositionAuction P) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) :
    ValidMatchingInstance (P.toMatchingInstance b) where
  val_nonneg i j := mul_nonneg (hb i) (hP.ctr_nonneg j)
  size_pos := hP.size_pos
  cap_nonneg := hP.cap_nonneg
  size_le_cap := hP.size_le_cap

/-- A strict position auction paired with strictly positive bids yields a strict matching
instance. -/
theorem StrictPositionAuction.toStrictMatchingInstance {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) {b : Fin n → ℝ} (hb : ∀ i, 0 < b i) :
    StrictMatchingInstance (P.toMatchingInstance b) where
  val_pos i j := mul_pos (hb i) (hP.ctr_pos j)
  size_pos := hP.size_pos
  cap_pos := hP.cap_pos
  size_le_cap := hP.size_le_cap

/-! ### Allocations, Matchings, Welfare, and `G(v_max)` -/

/-- An allocation assigns at most one agent `occ j : Option (Fin n)` to each position
`j : Fin k`. -/
abbrev Allocation (n k : ℕ) := Fin k → Option (Fin n)

/-- Binary allocation indicator `x_{ij} ∈ {0, 1}` (`main.tex:262`). -/
@[expose] def Allocation.indicator {n k : ℕ} (occ : Allocation n k) (i : Fin n) (j : Fin k) : ℝ :=
  if occ j = some i then 1 else 0

/-- An allocation is a valid matching if each agent is assigned to at most one position. -/
@[expose] def IsMatching {n k : ℕ} (occ : Allocation n k) : Prop :=
  ∀ j₁ j₂ i, occ j₁ = some i → occ j₂ = some i → j₁ = j₂

/-- The empty allocation assigns no agent to any position. -/
@[expose] def emptyAllocation (n k : ℕ) : Allocation n k := fun _ ↦ none

/-- Every position is unoccupied in the empty allocation. -/
theorem emptyAllocation_eq_none (n k : ℕ) (j : Fin k) : emptyAllocation n k j = none := rfl

/-- A single-pair allocation assigns agent `i` to position `j` and leaves all other positions
empty. -/
@[expose] def singleAllocation {n k : ℕ} (i : Fin n) (j : Fin k) : Allocation n k :=
  fun j' ↦ if j' = j then some i else none

/-- At position `j`, `singleAllocation i j` returns `some i`. -/
@[simp] theorem singleAllocation_self {n k : ℕ} (i : Fin n) (j : Fin k) :
    singleAllocation i j j = some i := by
  unfold singleAllocation; exact ite_eq_left rfl

/-- Away from position `j`, `singleAllocation i j` returns `none`. -/
@[simp] theorem singleAllocation_of_ne {n k : ℕ} (i : Fin n) {j j' : Fin k} (h : j' ≠ j) :
    singleAllocation i j j' = none := by
  unfold singleAllocation; simp [h]

/-- The finset of agents assigned to some position under `occ`. -/
noncomputable def assignedAgents {n k : ℕ} (occ : Allocation n k) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i ↦ ∃ j : Fin k, occ j = some i)

/-- Total ad size consumed by an allocation `occ` (`main.tex:269`). -/
@[expose] def usedCapacity {n k : ℕ} (inst : MatchingInstance n k) (occ : Allocation n k) : ℝ :=
  ∑ j : Fin k, match occ j with
    | none => 0
    | some i => inst.size i

/-- Sum formula for `usedCapacity`. -/
theorem usedCapacity_eq_sum {n k : ℕ} (inst : MatchingInstance n k) (occ : Allocation n k) :
    usedCapacity inst occ =
      ∑ j : Fin k, match occ j with | none => 0 | some i => inst.size i := rfl

/-- Social welfare `SW(occ) = ∑_{(i,j) ∈ M} v_{ij}` of an allocation (`main.tex:269,358`). -/
@[expose] def welfare {n k : ℕ} (inst : MatchingInstance n k) (occ : Allocation n k) : ℝ :=
  ∑ j : Fin k, match occ j with
    | none => 0
    | some i => inst.val i j

/-- Sum formula for `welfare`. -/
theorem welfare_eq_sum {n k : ℕ} (inst : MatchingInstance n k) (occ : Allocation n k) :
    welfare inst occ =
      ∑ j : Fin k, match occ j with | none => 0 | some i => inst.val i j := rfl

/-- Feasibility of an allocation under a capacity bound `W'`. -/
@[expose] def IsFeasibleWith {n k : ℕ} (inst : MatchingInstance n k) (W' : ℝ)
    (occ : Allocation n k) : Prop :=
  IsMatching occ ∧ usedCapacity inst occ ≤ W'

/-- Feasibility of an allocation under the instance capacity `inst.cap`. -/
@[expose] def IsFeasible {n k : ℕ} (inst : MatchingInstance n k) (occ : Allocation n k) : Prop :=
  IsFeasibleWith inst inst.cap occ

/-- Welfare equals the double sum `∑_i ∑_j v_{ij} x_{ij}` (`main.tex:269`). -/
theorem welfare_eq_sum_indicator {n k : ℕ} (inst : MatchingInstance n k) (occ : Allocation n k) :
    welfare inst occ = ∑ i : Fin n, ∑ j : Fin k, inst.val i j * occ.indicator i j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases h : occ j with
  | none =>
    simp [Allocation.indicator, h]
  | some i =>
    rw [Finset.sum_eq_single i]
    · simp [Allocation.indicator, h]
    · intro i' _ hi'
      simp [Allocation.indicator, h, Ne.symm hi']
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- Used capacity equals the double sum `∑_i ∑_j s_i x_{ij}` (`main.tex:269`). -/
theorem usedCapacity_eq_sum_indicator {n k : ℕ} (inst : MatchingInstance n k)
    (occ : Allocation n k) :
    usedCapacity inst occ = ∑ i : Fin n, ∑ j : Fin k, inst.size i * occ.indicator i j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases h : occ j with
  | none =>
    simp [Allocation.indicator, h]
  | some i =>
    rw [Finset.sum_eq_single i]
    · simp [Allocation.indicator, h]
    · intro i' _ hi'
      simp [Allocation.indicator, h, Ne.symm hi']
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- The empty allocation is a matching. -/
theorem isMatching_empty (n k : ℕ) : IsMatching (emptyAllocation n k) := by
  intro j₁ _ _ h
  simp [emptyAllocation] at h

/-- A single-pair allocation is a matching. -/
theorem isMatching_single {n k : ℕ} (i : Fin n) (j : Fin k) :
    IsMatching (singleAllocation i j) := by
  intro j₁ j₂ i' h₁ h₂
  simp only [singleAllocation] at h₁ h₂
  split_ifs at h₁ h₂ with c₁ c₂
  · exact c₁.trans c₂.symm

/-- Welfare of the empty allocation is zero. -/
theorem welfare_empty {n k : ℕ} (inst : MatchingInstance n k) :
    welfare inst (emptyAllocation n k) = 0 := by
  simp [welfare, emptyAllocation]

/-- Used capacity of the empty allocation is zero. -/
theorem usedCapacity_empty {n k : ℕ} (inst : MatchingInstance n k) :
    usedCapacity inst (emptyAllocation n k) = 0 := by
  simp [usedCapacity, emptyAllocation]

/-- Welfare of a single-pair allocation `(i, j)` equals `inst.val i j`. -/
theorem welfare_single {n k : ℕ} (inst : MatchingInstance n k) (i : Fin n) (j : Fin k) :
    welfare inst (singleAllocation i j) = inst.val i j := by
  unfold welfare singleAllocation
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [hj']
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Used capacity of a single-pair allocation `(i, j)` equals `inst.size i`. -/
theorem usedCapacity_single {n k : ℕ} (inst : MatchingInstance n k) (i : Fin n) (j : Fin k) :
    usedCapacity inst (singleAllocation i j) = inst.size i := by
  unfold usedCapacity singleAllocation
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [hj']
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Updating position `j` to `some a` adjusts `usedCapacity` by `inst.size a` minus the previous
occupant's size (if any). -/
theorem usedCapacity_update {n k : ℕ} (inst : MatchingInstance n k) (occ : Allocation n k)
    (j : Fin k) (a : Fin n) :
    usedCapacity inst (Function.update occ j (some a)) =
      usedCapacity inst occ + inst.size a -
        (match occ j with | none => 0 | some ip => inst.size ip) := by
  unfold usedCapacity
  have hsum := Finset.add_sum_erase Finset.univ
    (fun r : Fin k ↦ match Function.update occ j (some a) r with
      | none => (0 : ℝ) | some u => inst.size u) (Finset.mem_univ j)
  have hsum2 := Finset.add_sum_erase Finset.univ
    (fun r : Fin k ↦ match occ r with | none => (0 : ℝ) | some u => inst.size u)
    (Finset.mem_univ j)
  have heq : ∑ r ∈ Finset.univ.erase j,
      (match Function.update occ j (some a) r with
        | none => (0 : ℝ) | some u => inst.size u) =
      ∑ r ∈ Finset.univ.erase j,
      (match occ r with | none => (0 : ℝ) | some u => inst.size u) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  rw [← hsum, ← hsum2, heq, Function.update_self]
  ring

/-- The finset of individually feasible agent-position pairs `(i, j)` with `s_i ≤ W`. -/
noncomputable def feasiblePairs {n k : ℕ} (inst : MatchingInstance n k) :
    Finset (Fin n × Fin k) := by
  classical
  exact Finset.univ.filter (fun p : Fin n × Fin k ↦ inst.size p.1 ≤ inst.cap)

/-- Value `v(G(v_max))` of the highest-valued feasible single agent-position pair (or `0` if no
feasible pair exists, `main.tex:301,436`). -/
noncomputable def maxFeasibleSingleValue {n k : ℕ} (inst : MatchingInstance n k) : ℝ :=
  if h : (feasiblePairs inst).Nonempty then
    max 0 ((feasiblePairs inst).sup' h (fun p ↦ inst.val p.1 p.2))
  else 0

/-- `maxFeasibleSingleValue` is always nonnegative. -/
theorem maxFeasibleSingleValue_nonneg {n k : ℕ} (inst : MatchingInstance n k) :
    0 ≤ maxFeasibleSingleValue inst := by
  unfold maxFeasibleSingleValue
  split_ifs with h
  · exact le_max_left _ _
  · exact le_rfl

/-- Every individually feasible pair `(i, j)` has value at most `maxFeasibleSingleValue inst`. -/
theorem val_le_maxFeasibleSingleValue {n k : ℕ} (inst : MatchingInstance n k) {i : Fin n}
    {j : Fin k} (hfit : inst.size i ≤ inst.cap) :
    inst.val i j ≤ maxFeasibleSingleValue inst := by
  classical
  unfold maxFeasibleSingleValue
  have hmem : (i, j) ∈ feasiblePairs inst := by
    unfold feasiblePairs
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hfit⟩
  have hne : (feasiblePairs inst).Nonempty := ⟨(i, j), hmem⟩
  simp only [hne, ↓reduceDIte]
  exact le_trans (Finset.le_sup' (f := fun p : Fin n × Fin k ↦ inst.val p.1 p.2) hmem)
    (le_max_right _ _)

/-- Upper bound on `maxFeasibleSingleValue inst` from a uniform bound on feasible pairs. -/
theorem maxFeasibleSingleValue_le {n k : ℕ} (inst : MatchingInstance n k) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, inst.size i ≤ inst.cap → inst.val i j ≤ B) :
    maxFeasibleSingleValue inst ≤ B := by
  unfold maxFeasibleSingleValue
  split_ifs with hne
  · refine max_le hB (Finset.sup'_le hne _ fun q hq ↦ ?_)
    exact h q.1 q.2 (Finset.mem_filter.1 hq).2
  · exact hB

/-- Strict total order on pairs by decreasing value, breaking ties lexicographically by `(i, j)`.
Used to define the deterministic single-item allocation rule `G(v_max)` and `Greedy-by-Value`. -/
@[expose] def valPairLt {n k : ℕ} (inst : MatchingInstance n k)
    (p q : Fin n × Fin k) : Prop :=
  inst.val q.1 q.2 < inst.val p.1 p.2 ∨
    (inst.val p.1 p.2 = inst.val q.1 q.2 ∧
      (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

/-- `valPairLt` is irreflexive. -/
theorem valPairLt_irrefl {n k : ℕ} (inst : MatchingInstance n k) (p : Fin n × Fin k) :
    ¬ valPairLt inst p p := by
  rintro (h | ⟨_, h | ⟨_, h⟩⟩) <;> exact lt_irrefl _ h

/-- `valPairLt` is transitive. -/
theorem valPairLt_trans {n k : ℕ} (inst : MatchingInstance n k) {p q r : Fin n × Fin k}
    (hpq : valPairLt inst p q) (hqr : valPairLt inst q r) : valPairLt inst p r := by
  rcases hpq with h₁ | ⟨he₁, h₁ | ⟨hp₁, h₁⟩⟩ <;> rcases hqr with h₂ | ⟨he₂, h₂ | ⟨hp₂, h₂⟩⟩
  · exact Or.inl (lt_trans h₂ h₁)
  · exact Or.inl (he₂ ▸ h₁)
  · exact Or.inl (he₂ ▸ h₁)
  · exact Or.inl (he₁.symm ▸ h₂)
  · exact Or.inr ⟨he₁.trans he₂, Or.inl (lt_trans h₁ h₂)⟩
  · exact Or.inr ⟨he₁.trans he₂, Or.inl (hp₂ ▸ h₁)⟩
  · exact Or.inl (he₁.symm ▸ h₂)
  · exact Or.inr ⟨he₁.trans he₂, Or.inl (hp₁.symm ▸ h₂)⟩
  · exact Or.inr ⟨he₁.trans he₂, Or.inr ⟨hp₁.trans hp₂, lt_trans h₁ h₂⟩⟩

/-- `valPairLt` satisfies trichotomy. -/
theorem valPairLt_trichotomy {n k : ℕ} (inst : MatchingInstance n k) (p q : Fin n × Fin k) :
    valPairLt inst p q ∨ p = q ∨ valPairLt inst q p := by
  rcases lt_trichotomy (inst.val q.1 q.2) (inst.val p.1 p.2) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy p.1 q.1 with h₁ | h₁ | h₁
    · exact Or.inl (Or.inr ⟨h.symm, Or.inl h₁⟩)
    · rcases lt_trichotomy p.2 q.2 with h₂ | h₂ | h₂
      · exact Or.inl (Or.inr ⟨h.symm, Or.inr ⟨h₁, h₂⟩⟩)
      · exact Or.inr (Or.inl (Prod.ext h₁ h₂))
      · exact Or.inr (Or.inr (Or.inr ⟨h, Or.inr ⟨h₁.symm, h₂⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, Or.inl h₁⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Every nonempty finset has a minimum under any transitive, trichotomous relation `r`. -/
theorem exists_min_of_strictLinear {α : Type*} (r : α → α → Prop)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (htrich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (S : Finset α) (hS : S.Nonempty) :
    ∃ p ∈ S, ∀ q ∈ S, q = p ∨ r p q := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨p, hp, hmin⟩ := ih hs
      rcases htrich a p with hap | rfl | hpa
      · refine ⟨a, Finset.mem_insert_self a s, fun q hq ↦ ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hqs
        · exact Or.inl rfl
        · rcases hmin q hqs with rfl | hpq
          · exact Or.inr hap
          · exact Or.inr (htrans hap hpq)
      · refine ⟨a, Finset.mem_insert_self a s, fun q hq ↦ ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hqs
        · exact Or.inl rfl
        · exact hmin q hqs
      · refine ⟨p, Finset.mem_insert_of_mem hp, fun q hq ↦ ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hqs
        · exact Or.inr hpa
        · exact hmin q hqs
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨a, Finset.mem_singleton_self a, fun q hq ↦ ?_⟩
      exact Or.inl (Finset.mem_singleton.1 hq)

/-- Deterministic single-item allocation rule `G(v_max)` (`main.tex:301`): selects the
highest-valued feasible pair `(i, j)` with `s_i ≤ W` (breaking ties lexicographically by `(i, j)`),
or the empty allocation if no feasible pair exists. -/
noncomputable def gVMax {n k : ℕ} (inst : MatchingInstance n k) : Allocation n k :=
  if h : (feasiblePairs inst).Nonempty then
    let p := Classical.choose (exists_min_of_strictLinear (valPairLt inst)
      (fun a b ↦ valPairLt_trans inst a b)
      (valPairLt_trichotomy inst) (feasiblePairs inst) h)
    singleAllocation p.1 p.2
  else
    emptyAllocation n k

/-- `gVMax` always produces a feasible allocation when `0 ≤ inst.cap`. -/
theorem gVMax_isFeasible {n k : ℕ} (inst : MatchingInstance n k) (hcap : 0 ≤ inst.cap) :
    IsFeasible inst (gVMax inst) := by
  classical
  unfold gVMax
  split_ifs with h
  · set p := Classical.choose (exists_min_of_strictLinear (valPairLt inst)
      (fun a b ↦ valPairLt_trans inst a b)
      (valPairLt_trichotomy inst) (feasiblePairs inst) h)
    have hp : p ∈ feasiblePairs inst := (Classical.choose_spec (exists_min_of_strictLinear
      (valPairLt inst) (fun a b ↦ valPairLt_trans inst a b)
      (valPairLt_trichotomy inst) (feasiblePairs inst) h)).1
    refine ⟨isMatching_single p.1 p.2, ?_⟩
    rw [usedCapacity_single]
    unfold feasiblePairs at hp
    exact (Finset.mem_filter.1 hp).2
  · exact ⟨isMatching_empty n k, by rw [usedCapacity_empty]; exact hcap⟩

/-- For nonnegative edge values, `welfare inst (gVMax inst) = maxFeasibleSingleValue inst`. -/
theorem welfare_gVMax {n k : ℕ} (inst : MatchingInstance n k)
    (hval : ∀ i j, 0 ≤ inst.val i j) :
    welfare inst (gVMax inst) = maxFeasibleSingleValue inst := by
  classical
  unfold gVMax maxFeasibleSingleValue
  split_ifs with h
  · set p := Classical.choose (exists_min_of_strictLinear (valPairLt inst)
      (fun a b ↦ valPairLt_trans inst a b)
      (valPairLt_trichotomy inst) (feasiblePairs inst) h)
    have hspec := Classical.choose_spec (exists_min_of_strictLinear (valPairLt inst)
      (fun a b ↦ valPairLt_trans inst a b)
      (valPairLt_trichotomy inst) (feasiblePairs inst) h)
    rw [welfare_single]
    have hge : (feasiblePairs inst).sup' h (fun q ↦ inst.val q.1 q.2) = inst.val p.1 p.2 := by
      apply le_antisymm
      · refine Finset.sup'_le h _ fun q hq ↦ ?_
        rcases hspec.2 q hq with rfl | hlt
        · exact le_rfl
        · rcases hlt with hlt | ⟨heq, _⟩
          · exact hlt.le
          · exact heq.ge
      · exact Finset.le_sup' (f := fun q : Fin n × Fin k ↦ inst.val q.1 q.2) hspec.1
    rw [hge, max_eq_right (hval p.1 p.2)]
  · exact welfare_empty inst

/-! ### Upstream Mechanism Design Bridges (Definitions 1 & 2) -/

/-- Effective scalar allocation (realized CTR) `∑_j a_j x_{ij}` received by agent `i` under
allocation `occ` (`main.tex:266`). -/
@[expose] def PositionAuction.effectiveAlloc {n k : ℕ} (P : PositionAuction n k)
    (occ : Allocation n k) (i : Fin n) : ℝ :=
  ∑ j : Fin k, if occ j = some i then P.ctr j else 0

/-- Sum formula for `PositionAuction.effectiveAlloc`. -/
theorem PositionAuction.effectiveAlloc_eq_sum {n k : ℕ} (P : PositionAuction n k)
    (occ : Allocation n k) (i : Fin n) :
    P.effectiveAlloc occ i = ∑ j : Fin k, if occ j = some i then P.ctr j else 0 := rfl

/-- Under a matching, an agent assigned to position `j` receives effective allocation `P.ctr j`. -/
theorem PositionAuction.effectiveAlloc_of_eq_some {n k : ℕ} (P : PositionAuction n k)
    {occ : Allocation n k} (hm : IsMatching occ) {j : Fin k} {i : Fin n} (h : occ j = some i) :
    P.effectiveAlloc occ i = P.ctr j := by
  unfold PositionAuction.effectiveAlloc
  rw [Finset.sum_eq_single j]
  · simp [h]
  · intro j' _ hj'
    have hne : occ j' ≠ some i := fun h' ↦ hj' (hm j' j i h' h)
    simp [hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- An unassigned agent receives effective allocation `0`. -/
theorem PositionAuction.effectiveAlloc_of_unassigned {n k : ℕ} (P : PositionAuction n k)
    {occ : Allocation n k} {i : Fin n} (h : ∀ j, occ j ≠ some i) :
    P.effectiveAlloc occ i = 0 := by
  unfold PositionAuction.effectiveAlloc
  exact Finset.sum_eq_zero fun j _ ↦ by simp [h j]

/-- Effective allocation is nonnegative whenever CTRs are nonnegative. -/
theorem PositionAuction.effectiveAlloc_nonneg {n k : ℕ} (P : PositionAuction n k)
    (hctr : ∀ j, 0 ≤ P.ctr j) (occ : Allocation n k) (i : Fin n) :
    0 ≤ P.effectiveAlloc occ i := by
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact hctr j
  · exact le_rfl

/-- Convert a position-auction allocation rule `rule : (Fin n → ℝ) → Allocation n k` into a
single-parameter scalar allocation rule `(Fin n → ℝ) → Fin n → ℝ` for
`Cslib.GameTheory.SingleParameter`. -/
@[expose] def PositionAuction.toSingleParamRule {n k : ℕ} (P : PositionAuction n k)
    (rule : (Fin n → ℝ) → Allocation n k) : (Fin n → ℝ) → Fin n → ℝ :=
  fun b i ↦ P.effectiveAlloc (rule b) i

/-- **Definition 1, part 1 (`main.tex:274-277`)**: deterministic truthfulness (DSIC) in a
single-parameter environment, referencing `Cslib.GameTheory.SingleParameter.Mechanism.IsDSIC`. -/
abbrev IsTruthfulMechanism {n : ℕ}
    (M : Cslib.GameTheory.SingleParameter.Mechanism (Fin n)) : Prop :=
  M.IsDSIC

/-- **Definition 2 (`main.tex:281-288`)**: monotonicity of a single-parameter allocation rule,
directly referencing `Cslib.GameTheory.SingleParameter.IsMonotone`. -/
abbrev IsMonotoneRule {n : ℕ} (x : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  Cslib.GameTheory.SingleParameter.IsMonotone x

/-- **Definition 1, part 2 (`main.tex:274-277`)**: universal truthfulness of a randomized
single-parameter mechanism on the linear valuation domain, directly referencing
`Cslib.GameTheory.RandomizedMechanism.IsUniversallyDSICOn`. -/
abbrev IsUniversallyTruthfulMechanism {n : ℕ}
    (R : Cslib.GameTheory.RandomizedMechanism (Fin n) (Fin n → ℝ)) : Prop :=
  R.IsUniversallyDSICOn (Cslib.GameTheory.Mechanism.linearDomain id)

/-- Coin-flip PMF on `Bool` returning `true` with probability `p` and `false` with `1 - p`. -/
noncomputable def coinPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun c : Bool ↦ if c then (p : ENNReal) else ((1 - p : ℝ≥0) : ENNReal)) <| by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one]

/-- Construct a two-branch randomized single-parameter mechanism choosing `M₁` with probability `p`
and `M₂` with probability `1 - p`. -/
noncomputable def twoBranchRandomized {n : ℕ} (p : ℝ≥0) (hp : p ≤ 1)
    (M₁ M₂ : Cslib.GameTheory.SingleParameter.Mechanism (Fin n)) :
    Cslib.GameTheory.RandomizedMechanism (Fin n) (Fin n → ℝ) :=
  ⟨(coinPMF p hp).map (fun c ↦ if c then M₁.toMechanism else M₂.toMechanism)⟩

/-- If `p ≠ 0` and a two-branch randomized mechanism is universally truthful, then its first branch
`M₁` is DSIC (and hence its allocation rule is monotone by Myerson's Lemma). -/
theorem twoBranchRandomized_isDSIC_left {n : ℕ} {p : ℝ≥0} {hp : p ≤ 1} (hp0 : p ≠ 0)
    {M₁ M₂ : Cslib.GameTheory.SingleParameter.Mechanism (Fin n)}
    (hU : IsUniversallyTruthfulMechanism (twoBranchRandomized p hp M₁ M₂)) :
    IsTruthfulMechanism M₁ := by
  have hmem : M₁.toMechanism ∈ (twoBranchRandomized p hp M₁ M₂).dist.support := by
    rw [twoBranchRandomized, PMF.support_map]
    refine ⟨true, ?_, rfl⟩
    rw [PMF.mem_support_iff, coinPMF, PMF.ofFintype_apply]
    simp only [↓reduceIte, ne_eq, ENNReal.coe_eq_zero]
    exact hp0
  exact Cslib.GameTheory.SingleParameter.Mechanism.isDSIC_iff_isDSICOn_toMechanism.2
    (hU M₁.toMechanism hmem)

/-- Every monotone single-parameter allocation rule is implemented as a truthful, individually
rational mechanism by Myerson's payment scheme (`main.tex:290`), referencing
`Cslib.GameTheory.SingleParameter.myerson_isDSIC` and `myerson_isIR`. -/
theorem monotone_admits_truthful_ir_mechanism {n : ℕ} {x : (Fin n → ℝ) → Fin n → ℝ}
    (hmon : IsMonotoneRule x) (hnonneg : ∀ b, 0 ≤ b → 0 ≤ x b) :
    IsTruthfulMechanism (Cslib.GameTheory.SingleParameter.myerson x) ∧
      (Cslib.GameTheory.SingleParameter.myerson x).IsIR :=
  ⟨Cslib.GameTheory.SingleParameter.myerson_isDSIC hmon,
    Cslib.GameTheory.SingleParameter.myerson_isIR hnonneg⟩


/-! ### Standing-Hypothesis Non-Vacuity Witnesses -/

/-- Non-degenerate witness showing `StrictMatchingInstance` (and `ValidMatchingInstance`) is
inhabited on a 2-agent, 2-position instance with distinct positive values and sizes. -/
theorem strictMatchingInstance_nonvacuous :
    ∃ inst : MatchingInstance 2 2, StrictMatchingInstance inst ∧ ValidMatchingInstance inst := by
  refine ⟨⟨fun i j ↦ (i.val + 1 : ℝ) * (2 - j.val : ℝ), fun i ↦ (i.val + 1 : ℝ), 5⟩, ?_, ?_⟩
  · refine ⟨fun i j ↦ ?_, fun i ↦ ?_, by norm_num, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
  · refine ⟨fun i j ↦ ?_, fun i ↦ ?_, by norm_num, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num

/-- Non-degenerate witness showing `StrictPositionAuction` (and `ValidPositionAuction`) is
inhabited on a 3-agent, 2-position auction with strictly decreasing positive CTRs. -/
theorem strictPositionAuction_nonvacuous :
    ∃ P : PositionAuction 3 2, StrictPositionAuction P ∧ ValidPositionAuction P := by
  let P : PositionAuction 3 2 :=
    ⟨![3, 1], ![1, 2, 3], 5⟩
  have hS : StrictPositionAuction P := by
    refine ⟨?_, fun j ↦ ?_, fun i ↦ ?_, by norm_num, fun i ↦ ?_⟩
    · intro j₁ j₂ h
      fin_cases j₁ <;> fin_cases j₂ <;> simp_all [P]
    · fin_cases j <;> norm_num [P]
    · fin_cases i <;> norm_num [P]
    · fin_cases i <;> norm_num [P]
  exact ⟨P, hS, hS.toValid⟩

end Papers.arxiv_2605_12040
