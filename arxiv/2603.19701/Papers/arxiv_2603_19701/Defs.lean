module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Shibatani, Yutaro Yamaguchi,
   "Envy-Free School Redistricting Between Two Groups", arXiv:2603.19701,
   https://arxiv.org/abs/2603.19701. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Tactic.Linarith

/-!
# School Redistricting Model and 1-Relaxed Envy-Freeness

Formalizes the mathematical model of the school redistricting problem and the notion of
1-relaxed envy-freeness from Section 2 (`main.tex:89-122`) and Section 3.2
(`main.tex:192`, `main.tex:379-391`, `main.tex:470`) of Daisuke Shibatani and Yutaro Yamaguchi,
*"Envy-Free School Redistricting Between Two Groups"* (`arXiv:2603.19701`).

## Main definitions

* `Papers.arxiv_2603_19701.SchoolRedistrictingInstance`: an instance of the school
  redistricting problem with student set `N`, school set `M`, group set `G`, common school
  values `value : M → R`, bipartite accessibility graph `accessible : N → M → Prop`, and an
  initial allocation `initial : N → M` defining capacities `c_k = |B⁻¹(k)|`.
* `Papers.arxiv_2603_19701.Allocation`: a feasible student-to-school assignment respecting the
  bipartite accessibility graph.
* `Papers.arxiv_2603_19701.Allocation.IsAmountPreserving`: exact capacity preservation
  `|A⁻¹(k)| = c_k` for all `k ∈ M`.
* `Papers.arxiv_2603_19701.Allocation.Envies` and
  `Papers.arxiv_2603_19701.Allocation.IsOneRelaxedEnvyFree`: Definition 1 (`def:1-relax`,
  equations `(a)`–`(d)` in `main.tex:111-122`).
* `Papers.arxiv_2603_19701.Allocation.IsPerfectlySwapped`: perfectly-swapped allocation for
  two groups (`main.tex:192`).
* `Papers.arxiv_2603_19701.Allocation.discrepancy`, `IsBalanced`, `excessSchools`,
  `deficientSchools`, `potential`, `adjRel`: quantities and directed graph `G_X` for
  Algorithm 1 (`main.tex:379-391`, `main.tex:470`).
-/

public section

namespace Papers.arxiv_2603_19701

/-- An instance of the school redistricting problem with an initial allocation (`main.tex:90-106`).

Students in `N` are partitioned into groups indexed by `G` via `group : N → G` (so `N_i` is the
fiber `group⁻¹(i)`). Each school `k ∈ M` has a common value `value k : R`, and `accessible j k`
records the bipartite accessibility graph `𝒢 = (N ∪ M, ℰ)`. The initial allocation `initial`
determines each school's capacity `c_k = |initial⁻¹(k)|`. -/
@[ext]
structure SchoolRedistrictingInstance (N M G R : Type*) where
  /-- Group assignment partitioning students `N` into `G`-indexed groups `N_i`. -/
  group : N → G
  /-- Common school value `v_k` shared by all students. -/
  value : M → R
  /-- Bipartite accessibility relation `{j, k} ∈ ℰ`. -/
  accessible : N → M → Prop
  /-- Initial feasible allocation `B : N → M` determining capacities `c_k = |B⁻¹(k)|`. -/
  initial : N → M
  /-- Feasibility of the initial allocation `B`. -/
  initial_accessible : ∀ j : N, accessible j (initial j)

/-- A feasible allocation `A : N → M` respecting the bipartite accessibility graph
(`main.tex:98`). -/
@[ext]
structure Allocation {N M G R : Type*} (I : SchoolRedistrictingInstance N M G R) where
  /-- Assigned school `A(j)` of student `j`. -/
  toFun : N → M
  /-- Every student is assigned to an accessible school. -/
  accessible : ∀ j : N, I.accessible j (toFun j)

instance {N M G R : Type*} {I : SchoolRedistrictingInstance N M G R} :
    FunLike (Allocation I) N M where
  coe := Allocation.toFun
  coe_injective A₁ A₂ h := by
    cases A₁
    cases A₂
    cases h
    rfl

private theorem sum_card_filter_eq_card {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (f : α → β) :
    ∑ b : β, (s.filter fun a ↦ f a = b).card = s.card := by
  exact (Finset.card_eq_sum_card_fiberwise (f := f) (s := s) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _).symm

namespace SchoolRedistrictingInstance

variable {N M G R : Type*} (I : SchoolRedistrictingInstance N M G R)

/-- The initial allocation `B` packaged as a feasible `Allocation I`. -/
def initialAllocation : Allocation I where
  toFun := I.initial
  accessible := I.initial_accessible

@[simp]
theorem initialAllocation_apply (j : N) : I.initialAllocation j = I.initial j := by rfl

/-- The set `N_i = {j ∈ N | g(j) = i}` of students in group `i`. -/
def groupStudents [Fintype N] [DecidableEq G] (i : G) : Finset N :=
  Finset.univ.filter fun j ↦ I.group j = i

theorem mem_groupStudents [Fintype N] [DecidableEq G] {i : G} {j : N} :
    j ∈ I.groupStudents i ↔ I.group j = i := by
  simp [groupStudents]

/-- The capacity `c_k = |B⁻¹(k)|` of school `k` determined by the initial allocation `B`
(`main.tex:103`). -/
def capacity [Fintype N] [DecidableEq M] (k : M) : ℕ :=
  (Finset.univ.filter fun j : N ↦ I.initial j = k).card

theorem sum_capacity [Fintype N] [Fintype M] [DecidableEq M] :
    ∑ k : M, I.capacity k = Fintype.card N := by
  simpa [capacity] using sum_card_filter_eq_card (Finset.univ : Finset N) I.initial

theorem sum_card_groupStudents [Fintype N] [Fintype G] [DecidableEq G] :
    ∑ i : G, (I.groupStudents i).card = Fintype.card N := by
  simpa [groupStudents] using sum_card_filter_eq_card (Finset.univ : Finset N) I.group

theorem card_groupStudents_add_two {N M R : Type*} [Fintype N]
    (I : SchoolRedistrictingInstance N M (Fin 2) R) :
    (I.groupStudents 0).card + (I.groupStudents 1).card = Fintype.card N := by
  simpa [Fin.sum_univ_two] using I.sum_card_groupStudents

end SchoolRedistrictingInstance

namespace Allocation

variable {N M G R : Type*} {I : SchoolRedistrictingInstance N M G R}

instance [Finite N] [Finite M] : Finite (Allocation I) := by
  refine Finite.of_injective (fun A : Allocation I ↦ (A : N → M)) ?_
  intro A₁ A₂ h
  exact DFunLike.coe_injective h

/-- The set `A⁻¹(k) = {j ∈ N | A(j) = k}` of students assigned to school `k` (`main.tex:99`). -/
def schoolStudents [Fintype N] [DecidableEq M] (A : Allocation I) (k : M) : Finset N :=
  Finset.univ.filter fun j ↦ A j = k

theorem mem_schoolStudents [Fintype N] [DecidableEq M] {A : Allocation I} {k : M} {j : N} :
    j ∈ A.schoolStudents k ↔ A j = k := by
  simp [schoolStudents]

/-- The set `A⁻¹_i(k) = A⁻¹(k) ∩ N_i` of group-`i` students assigned to school `k`
(`main.tex:99`). -/
def groupSchoolStudents [Fintype N] [DecidableEq M] [DecidableEq G]
    (A : Allocation I) (i : G) (k : M) : Finset N :=
  Finset.univ.filter fun j ↦ A j = k ∧ I.group j = i

theorem mem_groupSchoolStudents [Fintype N] [DecidableEq M] [DecidableEq G]
    {A : Allocation I} {i : G} {k : M} {j : N} :
    j ∈ A.groupSchoolStudents i k ↔ A j = k ∧ I.group j = i := by
  simp [groupSchoolStudents]

theorem groupSchoolStudents_eq_inter [Fintype N] [DecidableEq N] [DecidableEq M] [DecidableEq G]
    (A : Allocation I) (i : G) (k : M) :
    A.groupSchoolStudents i k = A.schoolStudents k ∩ I.groupStudents i := by
  ext j
  simp [mem_groupSchoolStudents, mem_schoolStudents, SchoolRedistrictingInstance.mem_groupStudents]

theorem card_initial_schoolStudents [Fintype N] [DecidableEq M] (k : M) :
    (I.initialAllocation.schoolStudents k).card = I.capacity k := by
  rfl

theorem sum_card_schoolStudents [Fintype N] [Fintype M] [DecidableEq M] (A : Allocation I) :
    ∑ k : M, (A.schoolStudents k).card = Fintype.card N := by
  simpa [schoolStudents] using sum_card_filter_eq_card (Finset.univ : Finset N) A

theorem sum_card_groupSchoolStudents [Fintype N] [Fintype M] [DecidableEq M] [DecidableEq G]
    (A : Allocation I) (i : G) :
    ∑ k : M, (A.groupSchoolStudents i k).card = (I.groupStudents i).card := by
  have h : ∀ k : M, A.groupSchoolStudents i k = (I.groupStudents i).filter (fun j ↦ A j = k) := by
    intro k
    ext j
    simp [mem_groupSchoolStudents, SchoolRedistrictingInstance.mem_groupStudents, and_comm]
  simp only [h]
  exact sum_card_filter_eq_card (I.groupStudents i) A

theorem card_schoolStudents_eq_sum_groups [Fintype N] [Fintype G] [DecidableEq M] [DecidableEq G]
    (A : Allocation I) (k : M) :
    (A.schoolStudents k).card = ∑ i : G, (A.groupSchoolStudents i k).card := by
  have h : ∀ i : G,
      A.groupSchoolStudents i k = (A.schoolStudents k).filter (fun j ↦ I.group j = i) := by
    intro i
    ext j
    simp [mem_groupSchoolStudents, mem_schoolStudents]
  simp only [h]
  exact (sum_card_filter_eq_card (A.schoolStudents k) I.group).symm

theorem card_schoolStudents_two {N M R : Type*} [Fintype N] [DecidableEq M]
    {I : SchoolRedistrictingInstance N M (Fin 2) R} (A : Allocation I) (k : M) :
    (A.schoolStudents k).card =
      (A.groupSchoolStudents 0 k).card + (A.groupSchoolStudents 1 k).card := by
  simpa [Fin.sum_univ_two] using A.card_schoolStudents_eq_sum_groups k

/-- Utility `u(i, A) = ∑_{j ∈ N_i} v_{A(j)}` of group `i` under allocation `A` (`main.tex:100`). -/
def utility [Fintype N] [DecidableEq G] [AddCommMonoid R] (A : Allocation I) (i : G) : R :=
  ∑ j ∈ I.groupStudents i, I.value (A j)

theorem utility_eq_sum_card_nsmul [Fintype N] [Fintype M] [DecidableEq M] [DecidableEq G]
    [AddCommMonoid R] (A : Allocation I) (i : G) :
    A.utility i = ∑ k : M, (A.groupSchoolStudents i k).card • I.value k := by
  classical
  unfold utility
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun j ↦ A j) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilter :
      (I.groupStudents i).filter (fun j ↦ A j = k) = A.groupSchoolStudents i k := by
    ext j
    simp [SchoolRedistrictingInstance.mem_groupStudents, mem_groupSchoolStudents, and_comm]
  rw [hfilter]
  calc
    ∑ j ∈ A.groupSchoolStudents i k, I.value (A j)
        = ∑ _j ∈ A.groupSchoolStudents i k, I.value k :=
          Finset.sum_congr rfl fun j hj ↦ by rw [(mem_groupSchoolStudents.mp hj).1]
    _ = (A.groupSchoolStudents i k).card • I.value k := Finset.sum_const _

/-- An allocation `A` is *amount-preserving* if `|A⁻¹(k)| = c_k` for all `k ∈ M`
(`main.tex:106`). -/
def IsAmountPreserving [Fintype N] [DecidableEq M] (A : Allocation I) : Prop :=
  ∀ k : M, (A.schoolStudents k).card = I.capacity k

theorem isAmountPreserving_iff [Fintype N] [DecidableEq M] {A : Allocation I} :
    A.IsAmountPreserving ↔ ∀ k : M, (A.schoolStudents k).card = I.capacity k := by
  rfl

theorem isAmountPreserving_initial [Fintype N] [DecidableEq M] :
    I.initialAllocation.IsAmountPreserving :=
  fun k ↦ card_initial_schoolStudents k

/-- Capacity deviation `||A⁻¹(k)| - c_k|` at school `k`. -/
def capacityDevAt [Fintype N] [DecidableEq M] (A : Allocation I) (k : M) : ℕ :=
  Int.natAbs (((A.schoolStudents k).card : ℤ) - (I.capacity k : ℤ))

theorem capacityDevAt_eq_natAbs [Fintype N] [DecidableEq M] (A : Allocation I) (k : M) :
    A.capacityDevAt k = Int.natAbs (((A.schoolStudents k).card : ℤ) - (I.capacity k : ℤ)) := by
  rfl

theorem capacityDevAt_eq_zero_iff [Fintype N] [DecidableEq M] (A : Allocation I) (k : M) :
    A.capacityDevAt k = 0 ↔ (A.schoolStudents k).card = I.capacity k := by
  simp only [capacityDevAt, Int.natAbs_eq_zero, sub_eq_zero, Nat.cast_inj]

theorem capacityDevAt_le_card [Fintype N] [DecidableEq M] (A : Allocation I) (k : M) :
    A.capacityDevAt k ≤ Fintype.card N := by
  have h1 : (A.schoolStudents k).card ≤ Fintype.card N := Finset.card_le_univ _
  have h2 : I.capacity k ≤ Fintype.card N := Finset.card_le_univ _
  unfold capacityDevAt
  omega

/-- Maximum per-school capacity deviation `max_{k ∈ M} ||A⁻¹(k)| - c_k|` (`main.tex:114`). -/
def maxCapacityDev [Fintype N] [Fintype M] [DecidableEq M] (A : Allocation I) : ℕ :=
  Finset.univ.sup A.capacityDevAt

theorem capacityDevAt_le_maxCapacityDev [Fintype N] [Fintype M] [DecidableEq M]
    (A : Allocation I) (k : M) : A.capacityDevAt k ≤ A.maxCapacityDev :=
  Finset.le_sup (f := A.capacityDevAt) (Finset.mem_univ k)

theorem maxCapacityDev_le_iff [Fintype N] [Fintype M] [DecidableEq M]
    (A : Allocation I) (d : ℕ) :
    A.maxCapacityDev ≤ d ↔ ∀ k : M, A.capacityDevAt k ≤ d := by
  simp [maxCapacityDev, Finset.sup_le_iff]

theorem maxCapacityDev_eq_zero_iff [Fintype N] [Fintype M] [DecidableEq M] (A : Allocation I) :
    A.maxCapacityDev = 0 ↔ A.IsAmountPreserving := by
  rw [← Nat.le_zero, maxCapacityDev_le_iff]
  simp [capacityDevAt_eq_zero_iff, IsAmountPreserving]

theorem maxCapacityDev_le_card [Fintype N] [Fintype M] [DecidableEq M] (A : Allocation I) :
    A.maxCapacityDev ≤ Fintype.card N :=
  (A.maxCapacityDev_le_iff _).mpr A.capacityDevAt_le_card

theorem maxCapacityDev_of_isAmountPreserving [Fintype N] [Fintype M] [DecidableEq M]
    {A : Allocation I} (hA : A.IsAmountPreserving) : A.maxCapacityDev = 0 :=
  (A.maxCapacityDev_eq_zero_iff).mpr hA

/-- Group `i₁` *envies* group `i₂` under allocation `A` if there exists a feasible allocation
`A'` satisfying inequalities `(b)`, `(c)`, and `(d)` of Definition 1 (`def:1-relax`,
`main.tex:116-125`). -/
def Envies [Fintype N] [Fintype M] [DecidableEq M] [DecidableEq G]
    [AddCommMonoid R] [LinearOrder R]
    (A : Allocation I) (i₁ i₂ : G) : Prop :=
  ∃ A' : Allocation I,
    A'.maxCapacityDev ≤ Fintype.card N * A.maxCapacityDev ∧
    A.utility i₁ < A'.utility i₁ ∧
    ∀ k : M, (A'.groupSchoolStudents i₁ k).card ≤ (A.groupSchoolStudents i₂ k).card

theorem envies_iff [Fintype N] [Fintype M] [DecidableEq M] [DecidableEq G]
    [AddCommMonoid R] [LinearOrder R] {A : Allocation I} {i₁ i₂ : G} :
    A.Envies i₁ i₂ ↔
      ∃ A' : Allocation I,
        A'.maxCapacityDev ≤ Fintype.card N * A.maxCapacityDev ∧
        A.utility i₁ < A'.utility i₁ ∧
        ∀ k : M, (A'.groupSchoolStudents i₁ k).card ≤ (A.groupSchoolStudents i₂ k).card := by
  rfl

/-- Definition 1 (`def:1-relax`, `main.tex:111-122`): an allocation `A` is *1-relaxed envy-free*
if `max_{k ∈ M} ||A⁻¹(k)| - c_k| ≤ 1` and no group `i₁` envies any group `i₂`. -/
def IsOneRelaxedEnvyFree [Fintype N] [Fintype M] [DecidableEq M] [DecidableEq G]
    [AddCommMonoid R] [LinearOrder R]
    (A : Allocation I) : Prop :=
  A.maxCapacityDev ≤ 1 ∧ ∀ i₁ i₂ : G, ¬ A.Envies i₁ i₂

theorem isOneRelaxedEnvyFree_iff [Fintype N] [Fintype M] [DecidableEq M] [DecidableEq G]
    [AddCommMonoid R] [LinearOrder R] {A : Allocation I} :
    A.IsOneRelaxedEnvyFree ↔ A.maxCapacityDev ≤ 1 ∧ ∀ i₁ i₂ : G, ¬ A.Envies i₁ i₂ := by
  rfl

/-- Under equal total counts `∑_k f(k) = ∑_k g(k)`, pointwise inequality `f ≤ g` forces
pointwise equality `f = g`. -/
theorem eq_of_le_of_sum_eq {α : Type*} [Fintype α] {f g : α → ℕ}
    (hle : ∀ k, f k ≤ g k) (hsum : ∑ k, f k = ∑ k, g k) : ∀ k, f k = g k := by
  intro k
  by_contra hne
  have hlt : f k < g k := lt_of_le_of_ne (hle k) hne
  have hsum_lt : ∑ x, f x < ∑ x, g x :=
    Finset.sum_lt_sum (fun x _ ↦ hle x) ⟨k, Finset.mem_univ k, hlt⟩
  omega

/-- No group can envy itself under any allocation (`main.tex:116-122`). -/
theorem not_envies_self [Fintype N] [Fintype M] [DecidableEq M] [DecidableEq G]
    [AddCommMonoid R] [LinearOrder R] (A : Allocation I) (i : G) : ¬ A.Envies i i := by
  rintro ⟨A', _, hutil, hle⟩
  have hsum : ∑ k : M, (A'.groupSchoolStudents i k).card =
      ∑ k : M, (A.groupSchoolStudents i k).card := by
    rw [A'.sum_card_groupSchoolStudents, A.sum_card_groupSchoolStudents]
  have heq := eq_of_le_of_sum_eq hle hsum
  have hu : A'.utility i = A.utility i := by
    rw [A'.utility_eq_sum_card_nsmul, A.utility_eq_sum_card_nsmul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [heq k]
  exact (ne_of_gt hutil) hu

/-! ### Two-group predicates and Algorithm 1 quantities -/

section TwoGroups

variable {N M R : Type*} {I : SchoolRedistrictingInstance N M (Fin 2) R}

/-- An allocation `A'` is *perfectly-swapped* with respect to `A` (`main.tex:192`) if
`|A'⁻¹_1(k)| = |A⁻¹_2(k)|` and `|A'⁻¹_2(k)| = |A⁻¹_1(k)|` for all `k ∈ M`. -/
def IsPerfectlySwapped [Fintype N] [DecidableEq M] (A A' : Allocation I) : Prop :=
  ∀ k : M,
    (A'.groupSchoolStudents 0 k).card = (A.groupSchoolStudents 1 k).card ∧
    (A'.groupSchoolStudents 1 k).card = (A.groupSchoolStudents 0 k).card

theorem isPerfectlySwapped_iff [Fintype N] [DecidableEq M] {A A' : Allocation I} :
    A.IsPerfectlySwapped A' ↔
      ∀ k : M,
        (A'.groupSchoolStudents 0 k).card = (A.groupSchoolStudents 1 k).card ∧
        (A'.groupSchoolStudents 1 k).card = (A.groupSchoolStudents 0 k).card := by
  rfl

theorem IsPerfectlySwapped.symm [Fintype N] [DecidableEq M] {A A' : Allocation I}
    (h : A.IsPerfectlySwapped A') : A'.IsPerfectlySwapped A :=
  fun k ↦ ⟨(h k).2.symm, (h k).1.symm⟩

theorem IsPerfectlySwapped.isAmountPreserving [Fintype N] [DecidableEq M] {A A' : Allocation I}
    (hA : A.IsAmountPreserving) (hswap : A.IsPerfectlySwapped A') : A'.IsAmountPreserving := by
  intro k
  rw [A'.card_schoolStudents_two, (hswap k).1, (hswap k).2, add_comm, ← A.card_schoolStudents_two]
  exact hA k

theorem IsPerfectlySwapped.card_groups_eq [Fintype N] [Finite M] [DecidableEq M]
    {A A' : Allocation I} (hswap : A.IsPerfectlySwapped A') :
    (I.groupStudents 0).card = (I.groupStudents 1).card := by
  have := Fintype.ofFinite M
  rw [← A'.sum_card_groupSchoolStudents 0, ← A.sum_card_groupSchoolStudents 1]
  exact Finset.sum_congr rfl fun k _ ↦ (hswap k).1

/-- Discrepancy `Δ_{A, k} = |A⁻¹_1(k)| - |A⁻¹_2(k)|` at school `k` (`main.tex:379`). -/
def discrepancy [Fintype N] [DecidableEq M] (A : Allocation I) (k : M) : ℤ :=
  ((A.groupSchoolStudents 0 k).card : ℤ) - ((A.groupSchoolStudents 1 k).card : ℤ)

theorem discrepancy_eq_sub [Fintype N] [DecidableEq M] (A : Allocation I) (k : M) :
    A.discrepancy k =
      ((A.groupSchoolStudents 0 k).card : ℤ) - ((A.groupSchoolStudents 1 k).card : ℤ) := by
  rfl

theorem discrepancy_perfectlySwapped [Fintype N] [DecidableEq M] {A A' : Allocation I}
    (hswap : A.IsPerfectlySwapped A') (k : M) :
    A'.discrepancy k = -A.discrepancy k := by
  unfold discrepancy
  rw [(hswap k).1, (hswap k).2]
  omega

theorem sum_discrepancy [Fintype N] [Fintype M] [DecidableEq M] (A : Allocation I) :
    ∑ k : M, A.discrepancy k =
      ((I.groupStudents 0).card : ℤ) - ((I.groupStudents 1).card : ℤ) := by
  simp only [discrepancy, Finset.sum_sub_distrib]
  have h0 : (∑ k : M, ((A.groupSchoolStudents 0 k).card : ℤ)) = ((I.groupStudents 0).card : ℤ) := by
    rw [← Nat.cast_sum, A.sum_card_groupSchoolStudents]
  have h1 : (∑ k : M, ((A.groupSchoolStudents 1 k).card : ℤ)) = ((I.groupStudents 1).card : ℤ) := by
    rw [← Nat.cast_sum, A.sum_card_groupSchoolStudents]
  rw [h0, h1]

/-- An allocation `A` is *balanced* if `||A⁻¹_1(k)| - |A⁻¹_2(k)|| ≤ 1` for all `k ∈ M`
(`main.tex:234`). -/
def IsBalanced [Fintype N] [DecidableEq M] (A : Allocation I) : Prop :=
  ∀ k : M, (A.discrepancy k).natAbs ≤ 1

theorem isBalanced_iff [Fintype N] [DecidableEq M] {A : Allocation I} :
    A.IsBalanced ↔ ∀ k : M, (A.discrepancy k).natAbs ≤ 1 := by
  rfl

theorem IsBalanced.discrepancy_mem [Fintype N] [DecidableEq M] {A : Allocation I}
    (hA : A.IsBalanced) (k : M) :
    A.discrepancy k = -1 ∨ A.discrepancy k = 0 ∨ A.discrepancy k = 1 := by
  have h := hA k
  omega

theorem IsBalanced.of_perfectlySwapped [Fintype N] [DecidableEq M] {A A' : Allocation I}
    (hA : A.IsBalanced) (hswap : A.IsPerfectlySwapped A') : A'.IsBalanced := by
  intro k
  rw [discrepancy_perfectlySwapped hswap, Int.natAbs_neg]
  exact hA k

/-- The set `S_X = {k ∈ M | Δ_{X, k} = 1}` of *excess* schools (`main.tex:380`, `391`). -/
def excessSchools [Fintype N] [Fintype M] [DecidableEq M] (X : Allocation I) : Finset M :=
  Finset.univ.filter fun k ↦ X.discrepancy k = 1

theorem mem_excessSchools [Fintype N] [Fintype M] [DecidableEq M] {X : Allocation I} {k : M} :
    k ∈ X.excessSchools ↔ X.discrepancy k = 1 := by
  simp [excessSchools]

/-- The set `T_X = {k ∈ M | Δ_{X, k} = -1}` of *deficient* schools (`main.tex:380`, `391`). -/
def deficientSchools [Fintype N] [Fintype M] [DecidableEq M] (X : Allocation I) : Finset M :=
  Finset.univ.filter fun k ↦ X.discrepancy k = -1

theorem mem_deficientSchools [Fintype N] [Fintype M] [DecidableEq M] {X : Allocation I} {k : M} :
    k ∈ X.deficientSchools ↔ X.discrepancy k = -1 := by
  simp [deficientSchools]

/-- The potential `Φ_X = ∑_{k ∈ M} |Δ_{X, k}|` used in Lemma 6 (`lem:g`, `main.tex:470`). -/
def potential [Fintype N] [Fintype M] [DecidableEq M] (X : Allocation I) : ℕ :=
  ∑ k : M, (X.discrepancy k).natAbs

theorem potential_eq_sum [Fintype N] [Fintype M] [DecidableEq M] (X : Allocation I) :
    X.potential = ∑ k : M, (X.discrepancy k).natAbs := by
  rfl

theorem potential_le_card [Fintype N] [Fintype M] [DecidableEq M] {X : Allocation I}
    (hX : X.IsBalanced) : X.potential ≤ Fintype.card M := by
  calc
    X.potential = ∑ k : M, (X.discrepancy k).natAbs := rfl
    _ ≤ ∑ _k : M, 1 := Finset.sum_le_sum fun k _ ↦ hX k
    _ = Fintype.card M := by simp

theorem discrepancy_eq_zero_of_excessSchools_eq_empty [Fintype N] [Fintype M] [DecidableEq M]
    {X : Allocation I} (heq : (I.groupStudents 0).card = (I.groupStudents 1).card)
    (hbal : X.IsBalanced) (hS : X.excessSchools = ∅) :
    ∀ k : M, X.discrepancy k = 0 := by
  have hnonpos : ∀ k ∈ (Finset.univ : Finset M), X.discrepancy k ≤ 0 := by
    intro k _
    rcases hbal.discrepancy_mem k with h | h | h
    · omega
    · omega
    · exfalso
      have hk : k ∈ X.excessSchools := mem_excessSchools.mpr h
      rw [hS] at hk
      exact Finset.notMem_empty k hk
  have hsum : ∑ k ∈ (Finset.univ : Finset M), X.discrepancy k = 0 := by
    rw [X.sum_discrepancy, heq, sub_self]
  intro k
  exact (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum k (Finset.mem_univ k)

/-- Directed adjacency relation of the school graph `G_X = (M, E_X)` (`eq:E_X`, `main.tex:386`):
there is a directed edge from `u` to `v` iff some group-1 student `j ∈ N_1` satisfies
`X(j) = u` and `A'(j) = v`. -/
def adjRel (X A' : Allocation I) (u v : M) : Prop :=
  ∃ j : N, I.group j = 0 ∧ X j = u ∧ A' j = v

theorem adjRel_iff {X A' : Allocation I} {u v : M} :
    adjRel X A' u v ↔ ∃ j : N, I.group j = 0 ∧ X j = u ∧ A' j = v := by
  rfl

/-- Reachability `s ⇝ k` in `G_X` (`main.tex:423`). -/
def Reachable (X A' : Allocation I) (s k : M) : Prop :=
  Relation.ReflTransGen (adjRel X A') s k

theorem reachable_iff {X A' : Allocation I} {s k : M} :
    Reachable X A' s k ↔ Relation.ReflTransGen (adjRel X A') s k := by
  rfl

theorem reachable_refl (X A' : Allocation I) (s : M) : Reachable X A' s s :=
  Relation.ReflTransGen.refl

theorem Reachable.step {X A' : Allocation I} {s u v : M}
    (hsu : Reachable X A' s u) (huv : adjRel X A' u v) : Reachable X A' s v :=
  hsu.tail huv

end TwoGroups

end Allocation

end Papers.arxiv_2603_19701
