module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Afshani, Rezaul Chowdhury, Inge Li
   Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon, "How many users have been here
   for a long time? Efficient solutions for counting long aggregated visits", arXiv:2601.09489,
   https://arxiv.org/abs/2601.09489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.CellProbe.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Counting Long Aggregated Visits (CLAV)

This module defines the fundamental problem objects and computational models for
`arXiv:2601.09489` (*How many users have been here for a long time? Efficient solutions for
counting long aggregated visits*):

* **Definition 1.1 (`def:general`)**: The `(k, r)`-CLAV problem (`CLAVInstance`, `aggTime`,
  `clavCount`, `triples`, `tripleCount`, `regionUsers`, `queryTriples`, `queryTripleCount`,
  `queryDistinctUsers`).
* **Definition 1.2 (`def:geometric`)**: The Geometric-CLAV problem (`Hyperrectangle`,
  `GeoCLAVInstance`, `geoClavCount`).
* **Auxiliary problem definitions**: `SetFamilyInstance` for `r`-SetDisjointness and
  `r`-SetIntersectionCount (Section 2.1, Section 4.2), and `boolMatMul` for Boolean Matrix
  Multiplication (Section 4.3).
* **Static cell-probe data structures (`StaticCellProbeDS`)**: Built directly on
  `Cslib.CellProbe.Mem` and `Cslib.CellProbe.ProbeTree` (`CslibFrontier`), where space is literally
  the number `S` of `w`-bit memory cells and query time is the exact number of cell probes
  `ProbeTree.probes`.

All declarations live in `namespace Papers.arxiv_2601_09489` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_09489

open Finset Cslib.CellProbe
open scoped BigOperators

/-! ### Definition 1.1: General `(k, r)`-CLAV -/

/-- An instance of the Counting Long Aggregated Visits (CLAV) problem (Definition 1.1,
`def:general`): `n` users indexed by `Fin n`, `m` regions indexed by `Fin m`, and nonnegative
stay times `τ i j ≥ 0` representing the triplet table `T = {(i, j, τ i j) | τ i j > 0}` (with
at most one triplet per `(i, j)` pair, as noted without loss of generality after Definition 1.1). -/
@[ext]
structure CLAVInstance (n m : ℕ) : Type where
  /-- Time spent by user `i` in region `j` (`0` when no triplet `(i, j, ·)` appears in `T`). -/
  time : Fin n → Fin m → ℝ
  /-- Every stay time is nonnegative. -/
  time_nonneg : ∀ i j, 0 ≤ time i j

namespace CLAVInstance

variable {n m : ℕ} (inst : CLAVInstance n m)

/-- The finite set of positive-time triplets `T = {(i, j) | τ_{i,j} > 0}`. -/
noncomputable def triples : Finset (Fin n × Fin m) := by
  classical
  exact univ.filter fun p => 0 < inst.time p.1 p.2

/-- Total number of triplets `N = |T|` in the CLAV instance. -/
noncomputable def tripleCount : ℕ :=
  inst.triples.card

/-- The set `R_j = {i | τ_{i,j} > 0}` of users spending strictly positive time in region `j`. -/
noncomputable def regionUsers (j : Fin m) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => 0 < inst.time i j

/-- Total aggregate time `∑_{j ∈ Q} τ_{i,j}` spent by user `i` across the query regions `Q`. -/
def aggTime (i : Fin n) (Q : Finset (Fin m)) : ℝ :=
  ∑ j ∈ Q, inst.time i j

/-- The set of users whose aggregate time in query `Q` is at least `k`. -/
noncomputable def qualifyingUsers (Q : Finset (Fin m)) (k : ℝ) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => k ≤ inst.aggTime i Q

/-- Exact answer `n_{Q,k} = |{u_i ∈ U | ∑_{j ∈ Q} τ_{i,j} ≥ k}|` to a CLAV query `(Q, k)`. -/
noncomputable def clavCount (Q : Finset (Fin m)) (k : ℝ) : ℕ :=
  (inst.qualifyingUsers Q k).card

/-- The set `T_Q = {(i, j) ∈ T | j ∈ Q}` of triplets belonging to regions in `Q`. -/
noncomputable def queryTriples (Q : Finset (Fin m)) : Finset (Fin n × Fin m) :=
  inst.triples.filter fun p => p.2 ∈ Q

/-- Number of triplets `N_Q = |T_Q|` falling in query regions `Q`. -/
noncomputable def queryTripleCount (Q : Finset (Fin m)) : ℕ :=
  (inst.queryTriples Q).card

/-- The set of distinct users appearing with positive stay time in at least one region of `Q`. -/
noncomputable def queryUsers (Q : Finset (Fin m)) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => ∃ j ∈ Q, 0 < inst.time i j

/-- Number `n_Q` of distinct users appearing in at least one region of `Q`. -/
noncomputable def queryDistinctUsers (Q : Finset (Fin m)) : ℕ :=
  (inst.queryUsers Q).card

/-- Number `c_i` of regions in `Q` in which user `i` spends strictly positive time. -/
noncomputable def userRegionCount (Q : Finset (Fin m)) (i : Fin n) : ℕ := by
  classical
  exact (Q.filter fun j => 0 < inst.time i j).card

/-- `aggTime` equals the sum of stay times over the query regions. -/
theorem aggTime_eq_sum (i : Fin n) (Q : Finset (Fin m)) :
    inst.aggTime i Q = ∑ j ∈ Q, inst.time i j := by rfl

/-- `clavCount` equals the cardinality of `qualifyingUsers`. -/
theorem clavCount_eq_card_qualifyingUsers (Q : Finset (Fin m)) (k : ℝ) :
    inst.clavCount Q k = (inst.qualifyingUsers Q k).card := by rfl

/-- `queryDistinctUsers` equals the cardinality of `queryUsers`. -/
theorem queryDistinctUsers_eq_card_queryUsers (Q : Finset (Fin m)) :
    inst.queryDistinctUsers Q = (inst.queryUsers Q).card := by rfl

/-- `tripleCount` equals the cardinality of `triples`. -/
theorem tripleCount_eq_card_triples : inst.tripleCount = inst.triples.card := by rfl

/-- `queryTripleCount` equals the cardinality of `queryTriples`. -/
theorem queryTripleCount_eq_card_queryTriples (Q : Finset (Fin m)) :
    inst.queryTripleCount Q = (inst.queryTriples Q).card := by rfl

/-- `userRegionCount` equals the number of regions in `Q` with positive stay time for user `i`. -/
theorem userRegionCount_eq_card_filter (Q : Finset (Fin m)) (i : Fin n)
    [DecidablePred fun j => 0 < inst.time i j] :
    inst.userRegionCount Q i = (Q.filter fun j => 0 < inst.time i j).card := by
  classical
  unfold userRegionCount
  congr 1
  ext j
  simp

/-- Membership in `inst.triples` characterizes strictly positive stay times. -/
theorem mem_triples_iff (p : Fin n × Fin m) :
    p ∈ inst.triples ↔ 0 < inst.time p.1 p.2 := by
  classical
  simp [triples]

/-- Membership in `inst.regionUsers j` characterizes users with positive stay time in `j`. -/
theorem mem_regionUsers_iff (j : Fin m) (i : Fin n) :
    i ∈ inst.regionUsers j ↔ 0 < inst.time i j := by
  classical
  simp [regionUsers]

/-- Aggregate time in any query region set is nonnegative. -/
theorem aggTime_nonneg (i : Fin n) (Q : Finset (Fin m)) : 0 ≤ inst.aggTime i Q :=
  sum_nonneg fun j _ => inst.time_nonneg i j

/-- Aggregate time in the empty query is zero. -/
@[simp]
theorem aggTime_empty (i : Fin n) : inst.aggTime i ∅ = 0 := by
  simp [aggTime]

/-- Aggregate time splits additively across disjoint region subsets. -/
theorem aggTime_union_of_disjoint (i : Fin n) {Q₁ Q₂ : Finset (Fin m)} (h : Disjoint Q₁ Q₂) :
    inst.aggTime i (Q₁ ∪ Q₂) = inst.aggTime i Q₁ + inst.aggTime i Q₂ :=
  sum_union h

/-- Aggregate time is monotone with respect to inclusion of query region sets. -/
theorem aggTime_mono (i : Fin n) {Q₁ Q₂ : Finset (Fin m)} (h : Q₁ ⊆ Q₂) :
    inst.aggTime i Q₁ ≤ inst.aggTime i Q₂ :=
  sum_le_sum_of_subset_of_nonneg h fun j _ _ => inst.time_nonneg i j

/-- Membership in `inst.qualifyingUsers Q k` characterizes aggregate time at least `k`. -/
theorem mem_qualifyingUsers_iff (Q : Finset (Fin m)) (k : ℝ) (i : Fin n) :
    i ∈ inst.qualifyingUsers Q k ↔ k ≤ inst.aggTime i Q := by
  classical
  simp [qualifyingUsers]

/-- Membership in `inst.queryTriples Q` characterizes positive-time pairs inside `Q`. -/
theorem mem_queryTriples_iff (Q : Finset (Fin m)) (p : Fin n × Fin m) :
    p ∈ inst.queryTriples Q ↔ 0 < inst.time p.1 p.2 ∧ p.2 ∈ Q := by
  simp [queryTriples, mem_triples_iff]

/-- Membership in `inst.queryUsers Q` characterizes users visiting at least one region in `Q`. -/
theorem mem_queryUsers_iff (Q : Finset (Fin m)) (i : Fin n) :
    i ∈ inst.queryUsers Q ↔ ∃ j ∈ Q, 0 < inst.time i j := by
  classical
  simp [queryUsers]

/-- Every user with aggregate time at least `k > 0` visits at least one region of `Q`. -/
theorem qualifyingUsers_subset_queryUsers (Q : Finset (Fin m)) {k : ℝ} (hk : 0 < k) :
    inst.qualifyingUsers Q k ⊆ inst.queryUsers Q := by
  intro i hi
  rw [mem_qualifyingUsers_iff] at hi
  rw [mem_queryUsers_iff]
  by_contra hnone
  push Not at hnone
  have hzero : inst.aggTime i Q = 0 := sum_eq_zero fun j hj =>
    le_antisymm (hnone j hj) (inst.time_nonneg i j)
  linarith

/-- For any positive threshold `k > 0`, `n_{Q,k} ≤ n_Q`. -/
theorem clavCount_le_queryDistinctUsers (Q : Finset (Fin m)) {k : ℝ} (hk : 0 < k) :
    inst.clavCount Q k ≤ inst.queryDistinctUsers Q :=
  card_le_card (inst.qualifyingUsers_subset_queryUsers Q hk)

/-- The number of triplets in `Q` equals `∑_{j ∈ Q} |R_j|`. -/
theorem queryTripleCount_eq_sum_regionUsers (Q : Finset (Fin m)) :
    inst.queryTripleCount Q = ∑ j ∈ Q, (inst.regionUsers j).card := by
  classical
  unfold queryTripleCount
  let f : Fin m → Finset (Fin n × Fin m) := fun j =>
    (inst.regionUsers j).map ⟨fun i => (i, j), fun _ _ h => (Prod.mk.inj h).1⟩
  have hbij : inst.queryTriples Q = Q.biUnion f := by
    ext ⟨i, j⟩
    simp only [mem_queryTriples_iff, mem_biUnion, f, mem_map, mem_regionUsers_iff]
    constructor
    · rintro ⟨ht, hj⟩
      exact ⟨j, hj, i, ht, rfl⟩
    · rintro ⟨j', hj', i', ht', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨ht', hj'⟩
  rw [hbij, card_biUnion]
  · refine sum_congr rfl fun j _ => card_map _
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    simp only [f, mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).2.symm

/-- Total number of triplets `N` equals `∑_j |R_j|`. -/
theorem tripleCount_eq_sum_regionUsers :
    inst.tripleCount = ∑ j : Fin m, (inst.regionUsers j).card := by
  have h : inst.queryTriples univ = inst.triples := by
    ext p; simp [queryTriples]
  simpa [tripleCount, queryTripleCount, h] using inst.queryTripleCount_eq_sum_regionUsers univ

/-- The number of triplets in `Q` equals `∑_{i ∈ queryUsers Q} c_i`. -/
theorem queryTripleCount_eq_sum_userRegionCount (Q : Finset (Fin m)) :
    inst.queryTripleCount Q = ∑ i ∈ inst.queryUsers Q, inst.userRegionCount Q i := by
  classical
  unfold queryTripleCount userRegionCount
  let g : Fin n → Finset (Fin n × Fin m) := fun i =>
    (Q.filter fun j => 0 < inst.time i j).map
      ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩
  have hbij : inst.queryTriples Q = (inst.queryUsers Q).biUnion g := by
    ext ⟨i, j⟩
    simp only [mem_queryTriples_iff, mem_biUnion, g, mem_map, mem_filter, mem_queryUsers_iff]
    constructor
    · rintro ⟨ht, hj⟩
      exact ⟨i, ⟨j, hj, ht⟩, j, ⟨hj, ht⟩, rfl⟩
    · rintro ⟨i', _, j', ⟨hj', ht'⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨ht', hj'⟩
  rw [hbij, card_biUnion]
  · refine sum_congr rfl fun i _ => card_map _
  · intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    simp only [g, mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm

/-- Every user visits at most `|Q|` regions of `Q`, so `N_Q ≤ |Q| · n_Q`. -/
theorem queryTripleCount_le_card_mul_queryDistinctUsers (Q : Finset (Fin m)) :
    inst.queryTripleCount Q ≤ Q.card * inst.queryDistinctUsers Q := by
  rw [inst.queryTripleCount_eq_sum_userRegionCount Q, queryDistinctUsers, mul_comm]
  calc
    ∑ i ∈ inst.queryUsers Q, inst.userRegionCount Q i
      ≤ ∑ _i ∈ inst.queryUsers Q, Q.card :=
        sum_le_sum fun i _ => card_filter_le Q _
    _ = (inst.queryUsers Q).card * Q.card := by
        rw [sum_const, smul_eq_mul]

/-- Monotonicity of `clavCount` in the threshold `k`: lower threshold counts at least as many
users. -/
theorem clavCount_anti_threshold (Q : Finset (Fin m)) {k₁ k₂ : ℝ} (h : k₁ ≤ k₂) :
    inst.clavCount Q k₂ ≤ inst.clavCount Q k₁ :=
  card_le_card fun i hi => by
    rw [mem_qualifyingUsers_iff] at hi ⊢
    exact h.trans hi

/-- Every user appearing in `Q` visits at least one region in `Q`. -/
theorem userRegionCount_pos_of_mem_queryUsers {Q : Finset (Fin m)} {i : Fin n}
    (hi : i ∈ inst.queryUsers Q) : 0 < inst.userRegionCount Q i := by
  classical
  rw [mem_queryUsers_iff] at hi
  rcases hi with ⟨j, hj, ht⟩
  exact card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, ht⟩⟩

/-- No user can visit more than `|Q|` regions inside `Q`. -/
theorem userRegionCount_le_card (Q : Finset (Fin m)) (i : Fin n) :
    inst.userRegionCount Q i ≤ Q.card :=
  card_filter_le Q _

/-- The query triplet count never exceeds the total triplet count `N`. -/
theorem queryTripleCount_le_tripleCount (Q : Finset (Fin m)) :
    inst.queryTripleCount Q ≤ inst.tripleCount :=
  card_filter_le _ _

/-- The number of distinct users in `Q` never exceeds `n`. -/
theorem queryDistinctUsers_le_users (Q : Finset (Fin m)) :
    inst.queryDistinctUsers Q ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin n)

end CLAVInstance

/-! ### Definition 1.2: Geometric-CLAV -/

/-- A closed axis-aligned hyperrectangle `∏_{c : Fin d} [lo c, hi c]` in `ℝ^d`. -/
@[ext]
structure Hyperrectangle (d : ℕ) : Type where
  /-- Lower coordinate bounds along each axis. -/
  lo : Fin d → ℝ
  /-- Upper coordinate bounds along each axis. -/
  hi : Fin d → ℝ

/-- Point membership in a closed axis-aligned hyperrectangle. -/
def Hyperrectangle.Mem {d : ℕ} (Q : Hyperrectangle d) (x : Fin d → ℝ) : Prop :=
  ∀ c : Fin d, Q.lo c ≤ x c ∧ x c ≤ Q.hi c

instance {d : ℕ} : Membership (Fin d → ℝ) (Hyperrectangle d) where
  mem Q x := Q.Mem x

/-- Coordinatewise characterization of membership in a hyperrectangle. -/
theorem Hyperrectangle.mem_iff {d : ℕ} (Q : Hyperrectangle d) (x : Fin d → ℝ) :
    x ∈ Q ↔ ∀ c : Fin d, Q.lo c ≤ x c ∧ x c ≤ Q.hi c :=
  Iff.rfl

/-- An instance of the `d`-dimensional Geometric-CLAV problem (Definition 1.2, `def:geometric`):
a `CLAVInstance n m` whose `m` regions are realized as `m` distinct points in `ℝ^d`. -/
@[ext]
structure GeoCLAVInstance (d n m : ℕ) : Type extends CLAVInstance n m where
  /-- Coordinates of the `m` distinct region points in `ℝ^d`. -/
  pts : Fin m → (Fin d → ℝ)
  /-- The `m` region points are pairwise distinct. -/
  pts_injective : Function.Injective pts

namespace GeoCLAVInstance

variable {d n m : ℕ} (inst : GeoCLAVInstance d n m)

/-- The subset of regions whose point coordinates fall inside the query hyperrectangle `Q`. -/
noncomputable def queryRegions (Q : Hyperrectangle d) : Finset (Fin m) := by
  classical
  exact univ.filter fun j => inst.pts j ∈ Q

/-- Exact answer `n_{Q,k}` to a Geometric-CLAV query `(Q, k)`. -/
noncomputable def geoClavCount (Q : Hyperrectangle d) (k : ℝ) : ℕ :=
  inst.toCLAVInstance.clavCount (inst.queryRegions Q) k

/-- `geoClavCount` equals `clavCount` on the regions whose points lie in `Q`. -/
theorem geoClavCount_eq (Q : Hyperrectangle d) (k : ℝ) :
    inst.geoClavCount Q k = inst.toCLAVInstance.clavCount (inst.queryRegions Q) k := by rfl

/-- A region `j` belongs to `inst.queryRegions Q` iff its point lies in `Q`. -/
theorem mem_queryRegions_iff (Q : Hyperrectangle d) (j : Fin m) :
    j ∈ inst.queryRegions Q ↔ inst.pts j ∈ Q := by
  classical
  simp [queryRegions]

end GeoCLAVInstance

/-! ### Auxiliary Problem Definitions: Set Disjointness & Boolean Matrix Multiplication -/

/-- An instance of the `r`-SetDisjointness and `r`-SetIntersectionCount problems (Section 2.1,
Section 4.2): `m` subsets `S_0, …, S_{m-1}` of a finite universe `Fin u`. -/
@[ext]
structure SetFamilyInstance (u m : ℕ) : Type where
  /-- The `m` subsets of `Fin u`. -/
  sets : Fin m → Finset (Fin u)

namespace SetFamilyInstance

variable {u m : ℕ} (inst : SetFamilyInstance u m)

/-- Total input size `N = ∑_{j=0}^{m-1} |S_j|`. -/
def totalSize : ℕ :=
  ∑ j : Fin m, (inst.sets j).card

/-- The intersection `⋂_{j ∈ Q} S_j` of the subsets indexed by `Q ⊆ Fin m`. -/
def queryInter (Q : Finset (Fin m)) : Finset (Fin u) :=
  univ.filter fun x => ∀ j ∈ Q, x ∈ inst.sets j

/-- The `r`-SetDisjointness answer: `true` iff `⋂_{j ∈ Q} S_j` is nonempty (not disjoint). -/
def isNotDisjoint (Q : Finset (Fin m)) : Bool :=
  decide (inst.queryInter Q).Nonempty

/-- The `r`-SetIntersectionCount answer: `|⋂_{j ∈ Q} S_j|`. -/
def interCount (Q : Finset (Fin m)) : ℕ :=
  (inst.queryInter Q).card

/-- `totalSize` equals the sum of subset cardinalities. -/
theorem totalSize_eq_sum_card : inst.totalSize = ∑ j : Fin m, (inst.sets j).card := by rfl

/-- `interCount` equals the cardinality of `queryInter`. -/
theorem interCount_eq_card_queryInter (Q : Finset (Fin m)) :
    inst.interCount Q = (inst.queryInter Q).card := by rfl

/-- `isNotDisjoint` decides nonemptiness of `queryInter`. -/
theorem isNotDisjoint_eq_decide (Q : Finset (Fin m)) :
    inst.isNotDisjoint Q = decide (inst.queryInter Q).Nonempty := by rfl

/-- Membership in `queryInter Q` means membership in every set `S_j` for `j ∈ Q`. -/
theorem mem_queryInter_iff (Q : Finset (Fin m)) (x : Fin u) :
    x ∈ inst.queryInter Q ↔ ∀ j ∈ Q, x ∈ inst.sets j := by
  simp [queryInter]

/-- `isNotDisjoint Q = true` iff the intersection `⋂_{j ∈ Q} S_j` is nonempty. -/
theorem isNotDisjoint_eq_true_iff (Q : Finset (Fin m)) :
    inst.isNotDisjoint Q = true ↔ (inst.queryInter Q).Nonempty := by
  simp [isNotDisjoint]

/-- `interCount Q` is strictly positive iff the intersection is nonempty. -/
theorem interCount_pos_iff (Q : Finset (Fin m)) :
    0 < inst.interCount Q ↔ (inst.queryInter Q).Nonempty :=
  Finset.card_pos

end SetFamilyInstance

/-- Boolean matrix multiplication (Section 4.3, `main.tex:809-817`):
`(boolMatMul A B) i j = ⋁_{k : Fin m} (A i k ∧ B k j)`. -/
def boolMatMul {m : ℕ} (A B : Matrix (Fin m) (Fin m) Bool) : Matrix (Fin m) (Fin m) Bool :=
  Matrix.of fun i j => decide (∃ k : Fin m, A i k = true ∧ B k j = true)

/-- Entry `(i, j)` of `boolMatMul A B` is `true` iff there exists a witness `k` with
`A i k = true` and `B k j = true`. -/
theorem boolMatMul_apply_eq_true_iff {m : ℕ} (A B : Matrix (Fin m) (Fin m) Bool) (i j : Fin m) :
    boolMatMul A B i j = true ↔ ∃ k : Fin m, A i k = true ∧ B k j = true := by
  simp [boolMatMul]

/-! ### Static Cell-Probe Data Structures (Built on `Cslib.CellProbe`) -/

/-- A static deterministic cell-probe data structure (`Cslib.CellProbe`) with `space` cells of
`wordBits`-bit words answering queries `Query` with results in `Ans`. The memory state is a genuine
`Cslib.CellProbe.Mem space wordBits`, and query evaluation executes a genuine adaptive decision
tree `Cslib.CellProbe.ProbeTree space wordBits Ans`, charging exact cell probes
`ProbeTree.probes`. -/
structure StaticCellProbeDS (Query : Type*) (Ans : Type) : Type _ where
  /-- Number of memory words `S`. -/
  space : ℕ
  /-- Word width `w` in bits. -/
  wordBits : ℕ
  /-- Preprocessed memory array of `space` cells, each holding a `wordBits`-bit word. -/
  mem : Mem space wordBits
  /-- Adaptive cell-probe decision tree executed on each query `q`. -/
  queryTree : Query → ProbeTree space wordBits Ans

namespace StaticCellProbeDS

variable {Query : Type*} {Ans : Type} (D : StaticCellProbeDS Query Ans)

/-- Answer returned by `D` on query `q`. -/
def answer (q : Query) : Ans :=
  (D.queryTree q).eval D.mem

/-- Exact number of cell probes performed by `D` on query `q`. -/
def queryProbes (q : Query) : ℕ :=
  (D.queryTree q).probes D.mem

/-- Worst-case probe depth of `D` on query `q` (over all memory configurations). -/
def queryDepth (q : Query) : ℕ :=
  (D.queryTree q).depth

/-- Total storage in bits: `space * wordBits`. -/
def bitSpace : ℕ :=
  D.space * D.wordBits

/-- `answer` evaluates `D.queryTree q` on `D.mem`. -/
theorem answer_eq (q : Query) : D.answer q = (D.queryTree q).eval D.mem := by rfl

/-- `queryProbes` counts the probes of `D.queryTree q` on `D.mem`. -/
theorem queryProbes_eq (q : Query) : D.queryProbes q = (D.queryTree q).probes D.mem := by rfl

/-- `bitSpace` equals `D.space * D.wordBits`. -/
theorem bitSpace_eq : D.bitSpace = D.space * D.wordBits := by rfl

/-- The pathwise probe count never exceeds the worst-case tree depth. -/
theorem queryProbes_le_queryDepth (q : Query) : D.queryProbes q ≤ D.queryDepth q :=
  ProbeTree.probes_le_depth (D.queryTree q) D.mem

/-- Post-compose the answer of a static cell-probe data structure with a pure function `f`,
preserving both memory space and exact probe count on every query. -/
def mapAns {Ans' : Type} (f : Ans → Ans') : StaticCellProbeDS Query Ans' where
  space := D.space
  wordBits := D.wordBits
  mem := D.mem
  queryTree q := (D.queryTree q).bind fun a => pure (f a)

/-- `mapAns` preserves the memory space in words. -/
@[simp]
theorem mapAns_space {Ans' : Type} (f : Ans → Ans') : (D.mapAns f).space = D.space := by
  rfl

/-- `mapAns` preserves the word width in bits. -/
@[simp]
theorem mapAns_wordBits {Ans' : Type} (f : Ans → Ans') : (D.mapAns f).wordBits = D.wordBits := by
  rfl

/-- `mapAns` applies `f` to every query answer. -/
theorem mapAns_answer {Ans' : Type} (f : Ans → Ans') (q : Query) :
    (D.mapAns f).answer q = f (D.answer q) := by
  simp [mapAns, answer, ProbeTree.eval]

/-- `mapAns` preserves the exact number of cell probes on every query. -/
theorem mapAns_queryProbes {Ans' : Type} (f : Ans → Ans') (q : Query) :
    (D.mapAns f).queryProbes q = D.queryProbes q := by
  simp [mapAns, queryProbes]

/-- Pre-compose the query type of a static cell-probe data structure with a query translation
`g : Query' → Query`, preserving space and exact probe count. -/
def comapQuery {Query' : Type*} (g : Query' → Query) : StaticCellProbeDS Query' Ans where
  space := D.space
  wordBits := D.wordBits
  mem := D.mem
  queryTree q := D.queryTree (g q)

/-- `comapQuery` preserves the memory space in words. -/
@[simp]
theorem comapQuery_space {Query' : Type*} (g : Query' → Query) :
    (D.comapQuery g).space = D.space := by
  rfl

/-- `comapQuery` preserves the word width in bits. -/
@[simp]
theorem comapQuery_wordBits {Query' : Type*} (g : Query' → Query) :
    (D.comapQuery g).wordBits = D.wordBits := by
  rfl

/-- `comapQuery` evaluates `D` on the translated query `g q`. -/
@[simp]
theorem comapQuery_answer {Query' : Type*} (g : Query' → Query) (q : Query') :
    (D.comapQuery g).answer q = D.answer (g q) := by
  rfl

/-- `comapQuery` incurs the exact same probe count as `D` on `g q`. -/
@[simp]
theorem comapQuery_queryProbes {Query' : Type*} (g : Query' → Query) (q : Query') :
    (D.comapQuery g).queryProbes q = D.queryProbes (g q) := by
  rfl

end StaticCellProbeDS

/-- A uniform static cell-probe solver family for a parameterized query problem:
for each instance `inst`, produces a memory array `preprocess inst : Mem space wordBits`,
while executing a single instance-independent adaptive query tree `queryTree q` per query `q`. -/
structure StaticCellProbeScheme (Inst Query : Type*) (Ans : Type) : Type _ where
  /-- Number of cells `S` allocated for an instance family. -/
  space : ℕ
  /-- Word width `w` in bits. -/
  wordBits : ℕ
  /-- Preprocessing map producing the memory array for each instance. -/
  preprocess : Inst → Mem space wordBits
  /-- Instance-independent adaptive cell-probe decision tree for each query. -/
  queryTree : Query → ProbeTree space wordBits Ans

namespace StaticCellProbeScheme

variable {Inst Query : Type*} {Ans : Type} (sch : StaticCellProbeScheme Inst Query Ans)

/-- Instantiate the scheme on a concrete input instance `inst`. -/
def onInstance (inst : Inst) : StaticCellProbeDS Query Ans where
  space := sch.space
  wordBits := sch.wordBits
  mem := sch.preprocess inst
  queryTree := sch.queryTree

/-- Answer produced by `sch` on instance `inst` and query `q`. -/
def answer (inst : Inst) (q : Query) : Ans :=
  (sch.queryTree q).eval (sch.preprocess inst)

/-- Exact probe count of `sch` on instance `inst` and query `q`. -/
def queryProbes (inst : Inst) (q : Query) : ℕ :=
  (sch.queryTree q).probes (sch.preprocess inst)

/-- `answer` evaluates `sch.queryTree q` on `sch.preprocess inst`. -/
theorem answer_eq (inst : Inst) (q : Query) :
    sch.answer inst q = (sch.queryTree q).eval (sch.preprocess inst) := by rfl

/-- `queryProbes` counts the probes of `sch.queryTree q` on `sch.preprocess inst`. -/
theorem queryProbes_eq (inst : Inst) (q : Query) :
    sch.queryProbes inst q = (sch.queryTree q).probes (sch.preprocess inst) := by rfl

/-- Worst-case query time over all instances `inst` and queries `q`. -/
def HasQueryTimeBound (T : ℕ) : Prop :=
  ∀ inst q, sch.queryProbes inst q ≤ T

/-- Characterization of `HasQueryTimeBound`. -/
theorem hasQueryTimeBound_iff (T : ℕ) :
    sch.HasQueryTimeBound T ↔ ∀ inst q, sch.queryProbes inst q ≤ T := by rfl

/-- Pull back a `StaticCellProbeScheme` along an instance reduction `f : Inst' → Inst` and query
translation `g : Query' → Query` with answer post-processing `h : Ans → Ans'`, preserving space,
word width, and exact query probe counts. -/
def reduce {Inst' Query' : Type*} {Ans' : Type}
    (f : Inst' → Inst) (g : Query' → Query) (h : Ans → Ans') :
    StaticCellProbeScheme Inst' Query' Ans' where
  space := sch.space
  wordBits := sch.wordBits
  preprocess inst' := sch.preprocess (f inst')
  queryTree q' := (sch.queryTree (g q')).bind fun a => pure (h a)

/-- `reduce` preserves space in words. -/
@[simp]
theorem reduce_space {Inst' Query' : Type*} {Ans' : Type}
    (f : Inst' → Inst) (g : Query' → Query) (h : Ans → Ans') :
    (sch.reduce f g h).space = sch.space := by rfl

/-- `reduce` preserves word width in bits. -/
@[simp]
theorem reduce_wordBits {Inst' Query' : Type*} {Ans' : Type}
    (f : Inst' → Inst) (g : Query' → Query) (h : Ans → Ans') :
    (sch.reduce f g h).wordBits = sch.wordBits := by rfl

/-- `reduce` composes the answer with `h` on the translated instance and query. -/
theorem reduce_answer {Inst' Query' : Type*} {Ans' : Type}
    (f : Inst' → Inst) (g : Query' → Query) (h : Ans → Ans') (inst' : Inst') (q' : Query') :
    (sch.reduce f g h).answer inst' q' = h (sch.answer (f inst') (g q')) := by
  simp [reduce, answer, ProbeTree.eval]

/-- `reduce` preserves the exact number of cell probes on every instance and query. -/
theorem reduce_queryProbes {Inst' Query' : Type*} {Ans' : Type}
    (f : Inst' → Inst) (g : Query' → Query) (h : Ans → Ans') (inst' : Inst') (q' : Query') :
    (sch.reduce f g h).queryProbes inst' q' = sch.queryProbes (f inst') (g q') := by
  simp [reduce, queryProbes]

/-- `reduce` preserves worst-case query time bounds. -/
theorem reduce_hasQueryTimeBound {Inst' Query' : Type*} {Ans' : Type}
    (f : Inst' → Inst) (g : Query' → Query) (h : Ans → Ans') {T : ℕ}
    (hT : sch.HasQueryTimeBound T) : (sch.reduce f g h).HasQueryTimeBound T := by
  intro inst' q'
  rw [sch.reduce_queryProbes]
  exact hT (f inst') (g q')

end StaticCellProbeScheme

end Papers.arxiv_2601_09489
