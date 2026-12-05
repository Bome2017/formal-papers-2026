module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somya Singh, Sharayu Moharir, Neeraja
   Sahasrabudhe, "Opinion Dynamics with Memory Loss and Communication Delays", arXiv:2608.10491,
   https://arxiv.org/abs/2608.10491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Core Definitions for Opinion Dynamics with Memory Loss and Communication Delays

Canonical structures, feasibility predicates, memory-set schedules, indicator matrices, block
companion matrices, fixed-point formulas, Friedman-urn models, and bot-augmented networks for the
model of opinion dynamics with pairwise finitely recent, time-homogeneous memory sets
(`arXiv:2608.10491`).

## Main declarations

* `MemorySchedule`, `IsFinitelyRecent`, `delayOffsets`, `memoryDepth`, `indicatorMatrix`,
  `standardMemorySchedule`.
* `IsHomogeneousFeasible`, `IsPreActivationFeasible`, `IsNonHomoFeasible`, `IsStrictInterior`.
* `blockCompanion`, `headBlockVec`, `blockConstantVec`, `literalBlockCoeffs`,
  `shiftedBlockCoeffs`, `literalCompanion`, `repairedCompanion`, `homoCoeffMatrix`,
  `nonHomoCoeffMatrix`.
* `homoFixedPtScalar`, `homoFixedPtVec`, `nonHomoFixedPt`.
* `FriedmanUrn`, `IsFriedmanAdmissible`, `c₁Friedman`, `c₂Friedman`.
* `BotNetwork`, `IsStochasticBotNetwork`, `EveryBotInfluences`, `EveryNodeReachesBot`,
  `BotNetwork.botForcing`, `BotNetwork.fixedPt`, `BotNetwork.centeredStrength`.

## Source correspondence

Corresponds to `main.tex` (`sec:preliminaries`, `sec:model`,
and `\label{eqn:S_bots}`).

## Formalization Notes

See `README.md#formalization-notes` regarding the lag-$(L+1)$ delay shift between the delayed
belief recursion and the companion-matrix state dimension, and the boundary $L \le T$ when $M = T$.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2608_10491

/-! ### 1. Pairwise memory sets and indicator matrices -/

/-- Pairwise time-indexed memory schedule on `N` agents, encoding activation time `T`, target
post-activation memory size `M`, and subsets `sets j i t ⊆ ℕ` of past times when `j`'s expressed
opinion reaches `i` at update step `t`. -/
@[ext]
structure MemorySchedule (N : ℕ) where
  /-- Fixed memory activation time `T`. -/
  activationTime : ℕ
  /-- Post-activation memory cardinality `M`. -/
  memorySize : ℕ
  /-- Time-indexed memory set `M_{ji}^{(t, T)}`. -/
  sets : Fin N → Fin N → ℕ → Finset ℕ

/-- A memory schedule is finitely recent and time-homogeneous if every recorded opinion time lies
strictly between `0` and `t`, initialization at `t = 0` is empty, pre-activation memories (`1 ≤ t ≤
T`) equal `{1, …, t - 1}`, post-activation memories (`t > T`) have constant cardinality `0 < M ≤ T`
and shift by `+1` per time step. -/
def IsFinitelyRecent {N : ℕ} (S : MemorySchedule N) : Prop :=
  0 < S.memorySize ∧ S.memorySize ≤ S.activationTime ∧
    (∀ j i t, ∀ n ∈ S.sets j i t, 1 ≤ n ∧ n < t) ∧
    (∀ j i, S.sets j i 0 = ∅) ∧
    (∀ j i t, 1 ≤ t → t ≤ S.activationTime → S.sets j i t = Finset.Ico 1 t) ∧
    (∀ j i t, S.activationTime < t → (S.sets j i t).card = S.memorySize) ∧
    (∀ j i t, S.activationTime < t →
      S.sets j i (t + 1) = (S.sets j i t).image (· + 1))

theorem isFinitelyRecent_def {N : ℕ} (S : MemorySchedule N) :
    IsFinitelyRecent S ↔
      0 < S.memorySize ∧ S.memorySize ≤ S.activationTime ∧
        (∀ j i t, ∀ n ∈ S.sets j i t, 1 ≤ n ∧ n < t) ∧
        (∀ j i, S.sets j i 0 = ∅) ∧
        (∀ j i t, 1 ≤ t → t ≤ S.activationTime → S.sets j i t = Finset.Ico 1 t) ∧
        (∀ j i t, S.activationTime < t → (S.sets j i t).card = S.memorySize) ∧
        (∀ j i t, S.activationTime < t →
          S.sets j i (t + 1) = (S.sets j i t).image (· + 1)) := Iff.rfl

theorem IsFinitelyRecent.memorySize_pos {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) : 0 < S.memorySize := hS.1

theorem IsFinitelyRecent.memorySize_le_activationTime {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) : S.memorySize ≤ S.activationTime := hS.2.1

theorem IsFinitelyRecent.activationTime_pos {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) : 0 < S.activationTime :=
  lt_of_lt_of_le hS.memorySize_pos hS.memorySize_le_activationTime

theorem IsFinitelyRecent.mem_bounds {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {j i : Fin N} {t n : ℕ} (hn : n ∈ S.sets j i t) : 1 ≤ n ∧ n < t :=
  hS.2.2.1 j i t n hn

@[simp]
theorem IsFinitelyRecent.sets_zero {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    (j i : Fin N) : S.sets j i 0 = ∅ := hS.2.2.2.1 j i

theorem IsFinitelyRecent.sets_pre {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    (j i : Fin N) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ S.activationTime) :
    S.sets j i t = Finset.Ico 1 t := hS.2.2.2.2.1 j i t ht1 htT

theorem IsFinitelyRecent.card_sets {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    (j i : Fin N) {t : ℕ} (ht : S.activationTime < t) :
    (S.sets j i t).card = S.memorySize := hS.2.2.2.2.2.1 j i t ht

theorem IsFinitelyRecent.sets_succ {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    (j i : Fin N) {t : ℕ} (ht : S.activationTime < t) :
    S.sets j i (t + 1) = (S.sets j i t).image (· + 1) := hS.2.2.2.2.2.2 j i t ht

/-- Shifted post-activation memory set equality `M_{ji}^{(t + h)} = M_{ji}^{(t)} + h`. -/
theorem IsFinitelyRecent.sets_add {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    (j i : Fin N) {t : ℕ} (ht : S.activationTime < t) (h : ℕ) :
    S.sets j i (t + h) = (S.sets j i t).image (· + h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← add_assoc, hS.sets_succ j i (by omega), ih, Finset.image_image]
    ext x
    simp

/-- Relative delay offsets `k = t - n` extracted from post-activation memory sets at
`t = S.activationTime + 1`. -/
def delayOffsets {N : ℕ} (S : MemorySchedule N) (j i : Fin N) : Finset ℕ :=
  (S.sets j i (S.activationTime + 1)).image (fun n ↦ S.activationTime + 1 - n)

theorem delayOffsets_def {N : ℕ} (S : MemorySchedule N) (j i : Fin N) :
    delayOffsets S j i =
      (S.sets j i (S.activationTime + 1)).image (fun n ↦ S.activationTime + 1 - n) := rfl

@[simp, grind =]
theorem mem_delayOffsets {N : ℕ} (S : MemorySchedule N) (j i : Fin N) (k : ℕ) :
    k ∈ delayOffsets S j i ↔
      ∃ n ∈ S.sets j i (S.activationTime + 1), S.activationTime + 1 - n = k := by
  simp [delayOffsets]

/-- Post-activation membership characterization `M_{ji}^{(t)} = {t - k | k ∈ delayOffsets}`. -/
theorem IsFinitelyRecent.mem_sets_iff_delayOffsets {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) (j i : Fin N) {t : ℕ} (ht : S.activationTime < t) (n : ℕ) :
    n ∈ S.sets j i t ↔ ∃ k ∈ delayOffsets S j i, k ≤ t ∧ n = t - k := by
  have hsets : S.sets j i t = (S.sets j i (S.activationTime + 1)).image
      (· + (t - (S.activationTime + 1))) := by
    simpa [Nat.add_sub_cancel' ht] using
      hS.sets_add j i (Nat.lt_succ_self S.activationTime) (t - (S.activationTime + 1))
  rw [hsets, Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hm1, hmT⟩ := hS.mem_bounds hm
    refine ⟨S.activationTime + 1 - m, (mem_delayOffsets S j i _).mpr ⟨m, hm, rfl⟩, ?_, ?_⟩
    · omega
    · omega
  · rintro ⟨k, hk, _, rfl⟩
    obtain ⟨m, hm, rfl⟩ := (mem_delayOffsets S j i k).mp hk
    obtain ⟨hm1, hmT⟩ := hS.mem_bounds hm
    exact ⟨m, hm, by omega⟩

/-- Every delay offset lies in `{1, …, T}`. -/
theorem IsFinitelyRecent.delayOffsets_subset_Icc {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) (j i : Fin N) :
    delayOffsets S j i ⊆ Finset.Icc 1 S.activationTime := by
  intro k hk
  obtain ⟨n, hn, rfl⟩ := (mem_delayOffsets S j i k).mp hk
  obtain ⟨hn1, hnT⟩ := hS.mem_bounds hn
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Bounds `1 ≤ k ≤ T` for every offset `k ∈ delayOffsets S j i`. -/
theorem IsFinitelyRecent.mem_delayOffsets_bounds {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) {j i : Fin N} {k : ℕ} (hk : k ∈ delayOffsets S j i) :
    1 ≤ k ∧ k ≤ S.activationTime :=
  Finset.mem_Icc.mp (hS.delayOffsets_subset_Icc j i hk)

/-- Each pair `(j, i)` has exactly `S.memorySize` delay offsets. -/
theorem IsFinitelyRecent.card_delayOffsets {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) (j i : Fin N) : (delayOffsets S j i).card = S.memorySize := by
  rw [delayOffsets_def, Finset.card_image_of_injOn]
  · exact hS.card_sets j i (Nat.lt_succ_self S.activationTime)
  · intro a ha b hb hab
    dsimp only at hab
    have haB := (hS.mem_bounds ha).2
    have hbB := (hS.mem_bounds hb).2
    omega

/-- Finitely recent lag bound: `t - n < T + 1` for every `n ∈ S.sets j i t`. -/
theorem IsFinitelyRecent.finitelyRecent_bound {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) (j i : Fin N) :
    ∃ K : ℕ, 0 < K ∧ ∀ t, ∀ n ∈ S.sets j i t, t - n < K := by
  refine ⟨S.activationTime + 1, Nat.succ_pos _, fun t n hn ↦ ?_⟩
  by_cases ht : S.activationTime < t
  · obtain ⟨k, hk, _, rfl⟩ := (hS.mem_sets_iff_delayOffsets j i ht n).mp hn
    have hk_le := (hS.mem_delayOffsets_bounds hk).2
    omega
  · have := (hS.mem_bounds hn).1
    omega

/-- Decreasingly sorted memory lists shift elementwise by `+ h` after activation time. -/
theorem IsFinitelyRecent.sort_sets_add {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    (j i : Fin N) {t : ℕ} (ht : S.activationTime < t) (h : ℕ) :
    (S.sets j i (t + h)).sort (· ≥ ·) = ((S.sets j i t).sort (· ≥ ·)).map (· + h) := by
  let f : ℕ ↪ ℕ := ⟨(· + h), fun _ _ hab ↦ Nat.add_right_cancel hab⟩
  rw [hS.sets_add j i ht h]
  change ((S.sets j i t).image f).sort (· ≥ ·) = ((S.sets j i t).sort (· ≥ ·)).map f
  rw [← Finset.map_eq_image]
  exact (Finset.map_sort f (S.sets j i t) (· ≥ ·) (· ≥ ·)
    fun _ _ _ _ ↦ Nat.add_le_add_iff_right.symm).symm

/-- Memory depth `L` of a memory schedule: maximum delay offset `k` across all ordered pairs. -/
def memoryDepth {N : ℕ} (S : MemorySchedule N) : ℕ :=
  Finset.univ.sup (fun p : Fin N × Fin N ↦ (delayOffsets S p.1 p.2).sup id)

theorem memoryDepth_def {N : ℕ} (S : MemorySchedule N) :
    memoryDepth S = Finset.univ.sup (fun p : Fin N × Fin N ↦ (delayOffsets S p.1 p.2).sup id) :=
  rfl

/-- The memory depth `L` never exceeds the activation time `T`. -/
theorem IsFinitelyRecent.memoryDepth_le_activationTime {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) : memoryDepth S ≤ S.activationTime := by
  refine Finset.sup_le fun p _ ↦ Finset.sup_le fun k hk ↦ ?_
  exact (hS.mem_delayOffsets_bounds hk).2

/-- On a nonempty network, a finitely recent schedule has strictly positive memory depth `L`. -/
theorem IsFinitelyRecent.memoryDepth_pos {N : ℕ} [NeZero N] {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) : 0 < memoryDepth S := by
  have hcard : 0 < (delayOffsets S 0 0).card := by
    rw [hS.card_delayOffsets 0 0]
    exact hS.memorySize_pos
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
  have hk_pos : 0 < k := (hS.mem_delayOffsets_bounds hk).1
  have hk_le : k ≤ (delayOffsets S 0 0).sup id :=
    Finset.le_sup (f := id) hk
  have hle : (delayOffsets S 0 0).sup id ≤ memoryDepth S :=
    Finset.le_sup (f := fun p : Fin N × Fin N ↦ (delayOffsets S p.1 p.2).sup id)
      (Finset.mem_univ (0, 0))
  omega

/-- Every offset `k ∈ delayOffsets S j i` is bounded above by `memoryDepth S`. -/
theorem le_memoryDepth_of_mem_delayOffsets {N : ℕ} {S : MemorySchedule N} {j i : Fin N} {k : ℕ}
    (hk : k ∈ delayOffsets S j i) : k ≤ memoryDepth S :=
  le_trans (Finset.le_sup (f := id) hk)
    (Finset.le_sup (f := fun p : Fin N × Fin N ↦ (delayOffsets S p.1 p.2).sup id)
      (Finset.mem_univ (j, i)))

/-- Indicator matrix `M_N^{(n)}` for delay offset `n`: `(M_N^{(n)})_{ij} = 1` when
`n ∈ delayOffsets S j i`, and `0` otherwise. -/
def indicatorMatrix {N : ℕ} (S : MemorySchedule N) (n : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if n ∈ delayOffsets S j i then 1 else 0

theorem indicatorMatrix_def {N : ℕ} (S : MemorySchedule N) (n : ℕ) :
    indicatorMatrix S n = Matrix.of fun i j ↦ if n ∈ delayOffsets S j i then 1 else 0 := rfl

@[simp, grind =]
theorem indicatorMatrix_apply {N : ℕ} (S : MemorySchedule N) (n : ℕ) (i j : Fin N) :
    indicatorMatrix S n i j = if n ∈ delayOffsets S j i then 1 else 0 := rfl

/-- Entries of each indicator matrix are nonnegative. -/
theorem indicatorMatrix_nonneg {N : ℕ} (S : MemorySchedule N) (n : ℕ) (i j : Fin N) :
    0 ≤ indicatorMatrix S n i j := by
  by_cases h : n ∈ delayOffsets S j i <;> simp [h]

/-- Entries of each indicator matrix are at most `1`. -/
theorem indicatorMatrix_le_one {N : ℕ} (S : MemorySchedule N) (n : ℕ) (i j : Fin N) :
    indicatorMatrix S n i j ≤ 1 := by
  by_cases h : n ∈ delayOffsets S j i <;> simp [h]

/-- Each entry `(i, j)` sums to `M` across indicator matrices `n = 1, …, L`. -/
theorem IsFinitelyRecent.sum_indicatorMatrix {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) (i j : Fin N) :
    ∑ k ∈ Finset.Icc 1 (memoryDepth S), indicatorMatrix S k i j = (S.memorySize : ℝ) := by
  have hsub : delayOffsets S j i ⊆ Finset.Icc 1 (memoryDepth S) := fun k hk ↦
    Finset.mem_Icc.mpr ⟨(hS.mem_delayOffsets_bounds hk).1, le_memoryDepth_of_mem_delayOffsets hk⟩
  calc
    ∑ k ∈ Finset.Icc 1 (memoryDepth S), indicatorMatrix S k i j
        = ∑ k ∈ Finset.Icc 1 (memoryDepth S), if k ∈ delayOffsets S j i then (1 : ℝ) else 0 :=
          rfl
    _ = ((Finset.Icc 1 (memoryDepth S)).filter (· ∈ delayOffsets S j i)).card := by
          rw [Finset.sum_boole]
    _ = (delayOffsets S j i).card := by
          rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    _ = S.memorySize := by rw [hS.card_delayOffsets j i]

/-- Reindexed `Fin L` sum of indicator matrix entries equals `M`. -/
theorem IsFinitelyRecent.sum_indicatorMatrix_fin {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) (i j : Fin N) :
    ∑ l : Fin (memoryDepth S), indicatorMatrix S (l.1 + 1) i j = (S.memorySize : ℝ) := by
  have hbij : ∑ l : Fin (memoryDepth S), indicatorMatrix S (l.1 + 1) i j =
      ∑ k ∈ Finset.Icc 1 (memoryDepth S), indicatorMatrix S k i j := by
    refine Finset.sum_bij (fun l _ ↦ l.1 + 1) (fun l _ ↦ Finset.mem_Icc.mpr ⟨by omega, l.2⟩)
      (fun a _ b _ h ↦ Fin.ext (by omega)) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  rw [hbij]
  exact hS.sum_indicatorMatrix i j

/-- Standard common sliding-window memory schedule `M_{ji}^{(t, T)} = {t - 1, …, t - M}` for
`t > T`, `{1, …, t - 1}` for `1 ≤ t ≤ T`, and `∅` at `t = 0`. -/
def standardMemorySchedule (N T M : ℕ) : MemorySchedule N where
  activationTime := T
  memorySize := M
  sets := fun _ _ t ↦
    if t = 0 then ∅
    else if t ≤ T then Finset.Ico 1 t
    else Finset.Icc (t - M) (t - 1)

theorem standardMemorySchedule_activationTime (N T M : ℕ) :
    (standardMemorySchedule N T M).activationTime = T := rfl

theorem standardMemorySchedule_memorySize (N T M : ℕ) :
    (standardMemorySchedule N T M).memorySize = M := rfl

@[simp, grind =]
theorem standardMemorySchedule_sets (N T M : ℕ) (j i : Fin N) (t : ℕ) :
    (standardMemorySchedule N T M).sets j i t =
      if t = 0 then ∅ else if t ≤ T then Finset.Ico 1 t else Finset.Icc (t - M) (t - 1) := rfl

/-- The standard sliding-window schedule is finitely recent and time-homogeneous whenever
`0 < M ≤ T`. -/
theorem isFinitelyRecent_standardMemorySchedule {N T M : ℕ} (hM : 0 < M) (hMT : M ≤ T) :
    IsFinitelyRecent (standardMemorySchedule N T M) := by
  refine ⟨hM, hMT, ?_, fun _ _ ↦ by simp, ?_, ?_, ?_⟩
  · intro j i t n hn
    by_cases ht0 : t = 0
    · simp only [standardMemorySchedule_sets, ht0, ↓reduceIte, Finset.notMem_empty] at hn
    · by_cases htT : t ≤ T
      · simp only [standardMemorySchedule_sets, ht0, ↓reduceIte, htT, Finset.mem_Ico] at hn
        exact hn
      · simp only [standardMemorySchedule_sets, ht0, ↓reduceIte, htT, Finset.mem_Icc] at hn
        exact ⟨by omega, by omega⟩
  · intro j i t ht1 htT
    simp only [standardMemorySchedule_activationTime] at htT
    have ht0 : t ≠ 0 := by omega
    simp [ht0, htT]
  · intro j i t ht
    simp only [standardMemorySchedule_activationTime, standardMemorySchedule_memorySize] at ht ⊢
    have ht0 : t ≠ 0 := by omega
    have hnot : ¬ t ≤ T := by omega
    simp only [standardMemorySchedule_sets, ht0, ↓reduceIte, hnot, Nat.card_Icc]
    omega
  · intro j i t ht
    simp only [standardMemorySchedule_activationTime] at ht
    have ht0 : t ≠ 0 := by omega
    have hnot : ¬ t ≤ T := by omega
    have ht0' : t + 1 ≠ 0 := by omega
    have hnot' : ¬ t + 1 ≤ T := by omega
    simp only [standardMemorySchedule_sets, ht0, ↓reduceIte, hnot, ht0', hnot']
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro ⟨hx1, hx2⟩
      refine ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨by omega, by omega⟩

/-- The memory depth of `standardMemorySchedule N T M` equals `M` on any nonempty network. -/
theorem memoryDepth_standardMemorySchedule {N T M : ℕ} [NeZero N] (hM : 0 < M) (hMT : M ≤ T) :
    memoryDepth (standardMemorySchedule N T M) = M := by
  have hdelay : ∀ j i, delayOffsets (standardMemorySchedule N T M) j i = Finset.Icc 1 M := by
    intro j i
    ext k
    simp only [mem_delayOffsets, standardMemorySchedule_sets, standardMemorySchedule_activationTime,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      show ¬ T + 1 ≤ T by omega, Finset.mem_Icc]
    constructor
    · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
      omega
    · intro ⟨hk1, hk2⟩
      exact ⟨T + 1 - k, ⟨by omega, by omega⟩, by omega⟩
  apply le_antisymm
  · refine Finset.sup_le fun p _ ↦ Finset.sup_le fun k hk ↦ ?_
    rw [hdelay] at hk
    exact (Finset.mem_Icc.mp hk).2
  · have hMmem : M ∈ delayOffsets (standardMemorySchedule N T M) 0 0 := by
      rw [hdelay]
      exact Finset.mem_Icc.mpr ⟨hM, le_rfl⟩
    exact le_memoryDepth_of_mem_delayOffsets hMmem

/-! ### 2. Feasibility conditions on bias parameters -/

/-- Homogeneous parameter feasibility: `c₁ + c₂ K ∈ [0, 1]` for every `K ≤ M`, with `c₂ ≠ 0`
and `|c₂| * M < 1`. -/
def IsHomogeneousFeasible (M : ℕ) (c₁ c₂ : ℝ) : Prop :=
  (∀ K : ℕ, K ≤ M → max 0 (-c₂ * K) ≤ c₁ ∧ c₁ ≤ min 1 (1 - c₂ * K)) ∧
    c₂ ≠ 0 ∧ |c₂| * M < 1

theorem isHomogeneousFeasible_def (M : ℕ) (c₁ c₂ : ℝ) :
    IsHomogeneousFeasible M c₁ c₂ ↔
      (∀ K : ℕ, K ≤ M → max 0 (-c₂ * K) ≤ c₁ ∧ c₁ ≤ min 1 (1 - c₂ * K)) ∧
        c₂ ≠ 0 ∧ |c₂| * M < 1 := Iff.rfl

/-- Two-case characterization of homogeneous parameter feasibility (`0 < c₂` vs `c₂ < 0`). -/
theorem isHomogeneousFeasible_iff_cases (M : ℕ) (c₁ c₂ : ℝ) :
    IsHomogeneousFeasible M c₁ c₂ ↔
      ((0 < c₂ ∧ 0 ≤ c₁ ∧ c₁ ≤ 1 - c₂ * M ∧ c₂ * M < 1) ∨
        (c₂ < 0 ∧ -c₂ * M ≤ c₁ ∧ c₁ ≤ 1 ∧ -c₂ * M < 1)) := by
  rw [isHomogeneousFeasible_def]
  constructor
  · rintro ⟨hK, hc₂, hMabs⟩
    rcases lt_trichotomy c₂ 0 with hneg | rfl | hpos
    · right
      have hMle := hK M le_rfl
      have h0 := hK 0 (Nat.zero_le M)
      rw [abs_of_neg hneg] at hMabs
      exact ⟨hneg, (le_max_right 0 _).trans hMle.1, h0.2.trans (min_le_left _ _), hMabs⟩
    · exact absurd rfl hc₂
    · left
      have hMle := hK M le_rfl
      have h0 := hK 0 (Nat.zero_le M)
      rw [abs_of_pos hpos] at hMabs
      exact ⟨hpos, (le_max_left 0 _).trans h0.1, hMle.2.trans (min_le_right _ _), hMabs⟩
  · rintro (⟨hpos, hc₁0, hc₁ub, hc₂M⟩ | ⟨hneg, hc₁lb, hc₁1, hc₂M⟩)
    · refine ⟨fun K hKM ↦ ?_, hpos.ne', by rwa [abs_of_pos hpos]⟩
      have hKM' : (K : ℝ) ≤ M := by exact_mod_cast hKM
      have hnonneg : 0 ≤ c₂ * K := mul_nonneg hpos.le (Nat.cast_nonneg K)
      have hmul : c₂ * K ≤ c₂ * M := mul_le_mul_of_nonneg_left hKM' hpos.le
      refine ⟨max_le hc₁0 (by linarith), le_min (by linarith) (by linarith)⟩
    · refine ⟨fun K hKM ↦ ?_, hneg.ne, by rwa [abs_of_neg hneg]⟩
      have hKM' : (K : ℝ) ≤ M := by exact_mod_cast hKM
      have hnonpos : c₂ * K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg K)
      have hmul : -c₂ * K ≤ -c₂ * M := mul_le_mul_of_nonneg_left hKM' (by linarith)
      refine ⟨max_le (by linarith) (by linarith), le_min hc₁1 (by linarith)⟩

/-- Relative bias values `c₁ + c₂ * K` lie in `[0, 1]` for all `K ≤ M`. -/
theorem IsHomogeneousFeasible.affine_mem_Icc {M : ℕ} {c₁ c₂ : ℝ}
    (h : IsHomogeneousFeasible M c₁ c₂) {K : ℕ} (hK : K ≤ M) :
    0 ≤ c₁ + c₂ * K ∧ c₁ + c₂ * K ≤ 1 := by
  obtain ⟨h1, h2⟩ := h.1 K hK
  have h1' : -c₂ * K ≤ c₁ := (le_max_right _ _).trans h1
  have h2' : c₁ ≤ 1 - c₂ * K := h2.trans (min_le_right _ _)
  exact ⟨by linarith, by linarith⟩

/-- Nonnegativity of `c₁` under homogeneous parameter feasibility. -/
theorem IsHomogeneousFeasible.c₁_nonneg {M : ℕ} {c₁ c₂ : ℝ}
    (h : IsHomogeneousFeasible M c₁ c₂) : 0 ≤ c₁ := by
  simpa using (h.affine_mem_Icc (Nat.zero_le M)).1

/-- Upper bound `c₁ ≤ 1` under homogeneous parameter feasibility. -/
theorem IsHomogeneousFeasible.c₁_le_one {M : ℕ} {c₁ c₂ : ℝ}
    (h : IsHomogeneousFeasible M c₁ c₂) : c₁ ≤ 1 := by
  simpa using (h.affine_mem_Icc (Nat.zero_le M)).2

/-- Strict positivity of `1 - c₂ * M` under homogeneous feasibility. -/
theorem IsHomogeneousFeasible.one_sub_mul_pos {M : ℕ} {c₁ c₂ : ℝ}
    (h : IsHomogeneousFeasible M c₁ c₂) : 0 < 1 - c₂ * M := by
  have habs := h.2.2
  have hle : c₂ * M ≤ |c₂| * M := mul_le_mul_of_nonneg_right (le_abs_self c₂) (Nat.cast_nonneg M)
  linarith

/-- The homogeneous fixed-point scalar `c₁ / (1 - c₂ * M)` lies in `[0, 1]`. -/
theorem IsHomogeneousFeasible.fixedPt_mem_Icc {M : ℕ} {c₁ c₂ : ℝ}
    (h : IsHomogeneousFeasible M c₁ c₂) :
    0 ≤ c₁ / (1 - c₂ * M) ∧ c₁ / (1 - c₂ * M) ≤ 1 := by
  have hden := h.one_sub_mul_pos
  have hM := h.affine_mem_Icc le_rfl
  exact ⟨div_nonneg h.c₁_nonneg hden.le, (div_le_one hden).mpr (by linarith [hM.2])⟩

/-- Pre-activation feasibility guarantees that even during `1 ≤ t ≤ T` (when the active memory
window has size `t - 1`), `c₁ + c₂ * K ∈ [0, 1]` for all `K < T`. -/
def IsPreActivationFeasible (T M : ℕ) (c₁ c₂ : ℝ) : Prop :=
  IsHomogeneousFeasible M c₁ c₂ ∧ ∀ K : ℕ, K < T → 0 ≤ c₁ + c₂ * K ∧ c₁ + c₂ * K ≤ 1

theorem isPreActivationFeasible_def (T M : ℕ) (c₁ c₂ : ℝ) :
    IsPreActivationFeasible T M c₁ c₂ ↔
      IsHomogeneousFeasible M c₁ c₂ ∧ ∀ K : ℕ, K < T → 0 ≤ c₁ + c₂ * K ∧ c₁ + c₂ * K ≤ 1 :=
  Iff.rfl

/-- Non-homogeneous parameter feasibility: every agent's coefficients `(c₁ i, c₂ i)` satisfy
`IsHomogeneousFeasible M`. -/
def IsNonHomoFeasible {N : ℕ} (M : ℕ) (c₁ c₂ : Fin N → ℝ) : Prop :=
  ∀ i, IsHomogeneousFeasible M (c₁ i) (c₂ i)

theorem isNonHomoFeasible_def {N : ℕ} (M : ℕ) (c₁ c₂ : Fin N → ℝ) :
    IsNonHomoFeasible M c₁ c₂ ↔ ∀ i, IsHomogeneousFeasible M (c₁ i) (c₂ i) := Iff.rfl

@[simp, grind =]
theorem isNonHomoFeasible_iff {N : ℕ} (M : ℕ) (c₁ c₂ : Fin N → ℝ) :
    IsNonHomoFeasible M c₁ c₂ ↔ ∀ i, IsHomogeneousFeasible M (c₁ i) (c₂ i) := Iff.rfl

/-- Strict interior feasibility: for every agent `i` and every `K ≤ M`, the relative bias
`c₁ i + c₂ i * K` lies strictly in `(0, 1)`, and `c₂ i ≠ 0`, `|c₂ i| * M < 1`. -/
def IsStrictInterior {N : ℕ} (M : ℕ) (c₁ c₂ : Fin N → ℝ) : Prop :=
  (∀ i, ∀ K : ℕ, K ≤ M → 0 < c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K < 1) ∧
    ∀ i, c₂ i ≠ 0 ∧ |c₂ i| * M < 1

theorem isStrictInterior_def {N : ℕ} (M : ℕ) (c₁ c₂ : Fin N → ℝ) :
    IsStrictInterior M c₁ c₂ ↔
      (∀ i, ∀ K : ℕ, K ≤ M → 0 < c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K < 1) ∧
        ∀ i, c₂ i ≠ 0 ∧ |c₂ i| * M < 1 := Iff.rfl

/-- Strict interior parameters satisfy non-homogeneous feasibility. -/
theorem IsStrictInterior.isNonHomoFeasible {N : ℕ} {M : ℕ} {c₁ c₂ : Fin N → ℝ}
    (h : IsStrictInterior M c₁ c₂) : IsNonHomoFeasible M c₁ c₂ := by
  intro i
  refine ⟨fun K hKM ↦ ?_, (h.2 i).1, (h.2 i).2⟩
  obtain ⟨h0, h1⟩ := h.1 i K hKM
  have h0_zero := (h.1 i 0 (Nat.zero_le M)).1
  have h1_zero := (h.1 i 0 (Nat.zero_le M)).2
  simp only [Nat.cast_zero, mul_zero, add_zero] at h0_zero h1_zero
  exact ⟨max_le h0_zero.le (by linarith), le_min h1_zero.le (by linarith)⟩

/-! ### 3. Block companion matrices and lag-shifted coefficients -/

/-- `d`-block companion matrix over `Fin d × Fin N` whose first block row is `[B 0 | … | B (d - 1)]`
and whose lower subdiagonal blocks `(k + 1, k)` equal `I_N`. -/
def blockCompanion {d N : ℕ} (B : Fin d → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ :=
  Matrix.of fun r c ↦
    if r.1.1 = 0 then B c.1 r.2 c.2
    else if c.1.1 + 1 = r.1.1 then (if r.2 = c.2 then 1 else 0)
    else 0

theorem blockCompanion_def {d N : ℕ} (B : Fin d → Matrix (Fin N) (Fin N) ℝ) :
    blockCompanion B = Matrix.of fun r c ↦
      if r.1.1 = 0 then B c.1 r.2 c.2
      else if c.1.1 + 1 = r.1.1 then (if r.2 = c.2 then 1 else 0)
      else 0 := rfl

@[simp, grind =]
theorem blockCompanion_apply {d N : ℕ} (B : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (r c : Fin d × Fin N) :
    blockCompanion B r c =
      if r.1.1 = 0 then B c.1 r.2 c.2
      else if c.1.1 + 1 = r.1.1 then (if r.2 = c.2 then 1 else 0)
      else 0 := rfl

/-- Column vector `[b | 0 | … | 0]` supported on the `0`-th block of `Fin d × Fin N`. -/
def headBlockVec {d N : ℕ} (b : Fin N → ℝ) : (Fin d × Fin N) → ℝ :=
  fun r ↦ if r.1.1 = 0 then b r.2 else 0

theorem headBlockVec_def {d N : ℕ} (b : Fin N → ℝ) :
    headBlockVec (d := d) b = fun r ↦ if r.1.1 = 0 then b r.2 else 0 := rfl

@[simp, grind =]
theorem headBlockVec_apply {d N : ℕ} (b : Fin N → ℝ) (r : Fin d × Fin N) :
    headBlockVec b r = if r.1.1 = 0 then b r.2 else 0 := rfl

/-- Constant-across-blocks vector `(p, p, …, p)` in `(Fin d × Fin N) → ℝ`. -/
def blockConstantVec (d : ℕ) {N : ℕ} (p : Fin N → ℝ) : (Fin d × Fin N) → ℝ :=
  fun r ↦ p r.2

theorem blockConstantVec_def (d : ℕ) {N : ℕ} (p : Fin N → ℝ) :
    blockConstantVec d p = fun r ↦ p r.2 := rfl

@[simp, grind =]
theorem blockConstantVec_apply (d : ℕ) {N : ℕ} (p : Fin N → ℝ) (r : Fin d × Fin N) :
    blockConstantVec d p r = p r.2 := rfl

/-- Literal `L`-block top-row coefficients `[A ⊙ M_N^{(1)}, …, A ⊙ M_N^{(L)}]`. -/
def literalBlockCoeffs {N : ℕ} (S : MemorySchedule N) (A : Matrix (Fin N) (Fin N) ℝ)
    (L : ℕ) : Fin L → Matrix (Fin N) (Fin N) ℝ :=
  fun l ↦ A ⊙ indicatorMatrix S (l.1 + 1)

theorem literalBlockCoeffs_def {N : ℕ} (S : MemorySchedule N) (A : Matrix (Fin N) (Fin N) ℝ)
    (L : ℕ) (l : Fin L) :
    literalBlockCoeffs S A L l = A ⊙ indicatorMatrix S (l.1 + 1) := rfl

@[simp, grind =]
theorem literalBlockCoeffs_apply {N : ℕ} (S : MemorySchedule N) (A : Matrix (Fin N) (Fin N) ℝ)
    (L : ℕ) (l : Fin L) (i j : Fin N) :
    literalBlockCoeffs S A L l i j = A i j * indicatorMatrix S (l.1 + 1) i j := rfl

/-- Shifted `(L + 1)`-block top-row coefficients `[0, A ⊙ M_N^{(1)}, …, A ⊙ M_N^{(L)}]`
matching the exact lags `t - 1 - n` (`n ∈ {1, …, L}`) of the belief recursion. -/
def shiftedBlockCoeffs {N : ℕ} (S : MemorySchedule N) (A : Matrix (Fin N) (Fin N) ℝ)
    (L : ℕ) : Fin (L + 1) → Matrix (Fin N) (Fin N) ℝ :=
  Fin.cases 0 (fun l ↦ A ⊙ indicatorMatrix S (l.1 + 1))

theorem shiftedBlockCoeffs_def {N : ℕ} (S : MemorySchedule N) (A : Matrix (Fin N) (Fin N) ℝ)
    (L : ℕ) :
    shiftedBlockCoeffs S A L = Fin.cases 0 (fun l ↦ A ⊙ indicatorMatrix S (l.1 + 1)) := rfl

@[simp, grind =]
theorem shiftedBlockCoeffs_zero {N : ℕ} (S : MemorySchedule N) (A : Matrix (Fin N) (Fin N) ℝ)
    (L : ℕ) : shiftedBlockCoeffs S A L 0 = 0 := rfl

@[simp, grind =]
theorem shiftedBlockCoeffs_succ {N : ℕ} (S : MemorySchedule N) (A : Matrix (Fin N) (Fin N) ℝ)
    (L : ℕ) (l : Fin L) :
    shiftedBlockCoeffs S A L l.succ = A ⊙ indicatorMatrix S (l.1 + 1) := rfl

/-- Literal `L`-block companion matrix `J_N^{(L)}`. -/
def literalCompanion {N : ℕ} (S : MemorySchedule N) (A : Matrix (Fin N) (Fin N) ℝ) (L : ℕ) :
    Matrix (Fin L × Fin N) (Fin L × Fin N) ℝ :=
  blockCompanion (literalBlockCoeffs S A L)

theorem literalCompanion_def {N : ℕ} (S : MemorySchedule N) (A : Matrix (Fin N) (Fin N) ℝ)
    (L : ℕ) : literalCompanion S A L = blockCompanion (literalBlockCoeffs S A L) := rfl

/-- Repaired `(L + 1)`-block companion matrix `J_N^{(L + 1)}` with zero lag-1 block. -/
def repairedCompanion {N : ℕ} (S : MemorySchedule N) (A : Matrix (Fin N) (Fin N) ℝ) (L : ℕ) :
    Matrix (Fin (L + 1) × Fin N) (Fin (L + 1) × Fin N) ℝ :=
  blockCompanion (shiftedBlockCoeffs S A L)

theorem repairedCompanion_def {N : ℕ} (S : MemorySchedule N) (A : Matrix (Fin N) (Fin N) ℝ)
    (L : ℕ) : repairedCompanion S A L = blockCompanion (shiftedBlockCoeffs S A L) := rfl

/-- Homogeneous coefficient matrix `c₂ • S_N`. -/
def homoCoeffMatrix {N : ℕ} (c₂ : ℝ) (S_mat : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := c₂ • S_mat

theorem homoCoeffMatrix_def {N : ℕ} (c₂ : ℝ) (S_mat : Matrix (Fin N) (Fin N) ℝ) :
    homoCoeffMatrix c₂ S_mat = c₂ • S_mat := rfl

@[simp, grind =]
theorem homoCoeffMatrix_apply {N : ℕ} (c₂ : ℝ) (S_mat : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) : homoCoeffMatrix c₂ S_mat i j = c₂ * S_mat i j := rfl

/-- Non-homogeneous coefficient matrix `C_{2,M}^{(N)} ⊙ S_N` with `(i, j)` entry `c₂ i * S_{ij}`. -/
def nonHomoCoeffMatrix {N : ℕ} (c₂ : Fin N → ℝ) (S_mat : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (fun i _ ↦ c₂ i) ⊙ S_mat

theorem nonHomoCoeffMatrix_def {N : ℕ} (c₂ : Fin N → ℝ) (S_mat : Matrix (Fin N) (Fin N) ℝ) :
    nonHomoCoeffMatrix c₂ S_mat = Matrix.of (fun i _ ↦ c₂ i) ⊙ S_mat := rfl

@[simp, grind =]
theorem nonHomoCoeffMatrix_apply {N : ℕ} (c₂ : Fin N → ℝ) (S_mat : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) : nonHomoCoeffMatrix c₂ S_mat i j = c₂ i * S_mat i j := rfl

/-! ### 4. Finite-memory Friedman urn specialization -/

/-- Two-color Friedman urn with initial red-ball ratio `ρ`, same-color reinforcement `δ`, and
opposite-color reinforcement `φ`. -/
@[ext]
structure FriedmanUrn where
  /-- Initial red-ball ratio `ρ`. -/
  initRatio : ℝ
  /-- Diagonal reinforcement parameter `δ`. -/
  diagAdd : ℝ
  /-- Off-diagonal reinforcement parameter `φ`. -/
  offDiagAdd : ℝ

/-- Admissibility of a Friedman urn (`ρ ∈ (0, 1]`, `δ, φ ≥ 0`, `δ + φ > 0`). -/
def IsFriedmanAdmissible (p : FriedmanUrn) : Prop :=
  0 < p.initRatio ∧ p.initRatio ≤ 1 ∧ 0 ≤ p.diagAdd ∧ 0 ≤ p.offDiagAdd ∧
    0 < p.diagAdd + p.offDiagAdd

theorem isFriedmanAdmissible_def (p : FriedmanUrn) :
    IsFriedmanAdmissible p ↔
      0 < p.initRatio ∧ p.initRatio ≤ 1 ∧ 0 ≤ p.diagAdd ∧ 0 ≤ p.offDiagAdd ∧
        0 < p.diagAdd + p.offDiagAdd := Iff.rfl

/-- Constant bias term `c_{1,M} = (ρ + M φ) / (1 + M (δ + φ))` for a finite-memory Friedman urn. -/
noncomputable def c₁Friedman (p : FriedmanUrn) (M : ℕ) : ℝ :=
  (p.initRatio + M * p.offDiagAdd) / (1 + M * (p.diagAdd + p.offDiagAdd))

theorem c₁Friedman_def (p : FriedmanUrn) (M : ℕ) :
    c₁Friedman p M = (p.initRatio + M * p.offDiagAdd) / (1 + M * (p.diagAdd + p.offDiagAdd)) :=
  rfl

/-- Slope term `c_{2,M} = (δ - φ) / (1 + M (δ + φ))` for a finite-memory Friedman urn. -/
noncomputable def c₂Friedman (p : FriedmanUrn) (M : ℕ) : ℝ :=
  (p.diagAdd - p.offDiagAdd) / (1 + M * (p.diagAdd + p.offDiagAdd))

theorem c₂Friedman_def (p : FriedmanUrn) (M : ℕ) :
    c₂Friedman p M = (p.diagAdd - p.offDiagAdd) / (1 + M * (p.diagAdd + p.offDiagAdd)) := rfl

/-! ### 5. Bot-augmented networks -/

/-- Network of `N` updating individuals coupled to `K` persistent bots with fixed strengths
`strength k`. -/
@[ext]
structure BotNetwork (N K : ℕ) where
  /-- Regular-to-regular interaction submatrix `S̃_N`. -/
  regMatrix : Matrix (Fin N) (Fin N) ℝ
  /-- Bot-to-regular influence submatrix `S̃_B`. -/
  botMatrix : Matrix (Fin N) (Fin K) ℝ
  /-- Constant bot opinion biases `η_k ∈ (0, 1]`. -/
  strength : Fin K → ℝ

/-- Full `(N + K) × (N + K)` block interaction matrix `[[S̃_N, S̃_B], [0, I_K]]`. -/
def BotNetwork.augmentedMatrix {N K : ℕ} (G : BotNetwork N K) :
    Matrix (Fin N ⊕ Fin K) (Fin N ⊕ Fin K) ℝ :=
  Matrix.fromBlocks G.regMatrix G.botMatrix 0 1

theorem BotNetwork.augmentedMatrix_def {N K : ℕ} (G : BotNetwork N K) :
    G.augmentedMatrix = Matrix.fromBlocks G.regMatrix G.botMatrix 0 1 := rfl

@[simp, grind =]
theorem BotNetwork.augmentedMatrix_inl_inl {N K : ℕ} (G : BotNetwork N K) (i j : Fin N) :
    G.augmentedMatrix (Sum.inl i) (Sum.inl j) = G.regMatrix i j := rfl

@[simp, grind =]
theorem BotNetwork.augmentedMatrix_inl_inr {N K : ℕ} (G : BotNetwork N K) (i : Fin N) (k : Fin K) :
    G.augmentedMatrix (Sum.inl i) (Sum.inr k) = G.botMatrix i k := rfl

@[simp, grind =]
theorem BotNetwork.augmentedMatrix_inr_inl {N K : ℕ} (G : BotNetwork N K) (k : Fin K) (j : Fin N) :
    G.augmentedMatrix (Sum.inr k) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem BotNetwork.augmentedMatrix_inr_inr {N K : ℕ} (G : BotNetwork N K) (k₁ k₂ : Fin K) :
    G.augmentedMatrix (Sum.inr k₁) (Sum.inr k₂) = if k₁ = k₂ then 1 else 0 := rfl

/-- Stochasticity and bot-strength bounds for a bot-augmented network. -/
def IsStochasticBotNetwork {N K : ℕ} (G : BotNetwork N K) : Prop :=
  (∀ i j, 0 ≤ G.regMatrix i j) ∧
    (∀ i k, 0 ≤ G.botMatrix i k) ∧
    (∀ i, ∑ j, G.regMatrix i j + ∑ k, G.botMatrix i k = 1) ∧
    (∀ k, 0 < G.strength k ∧ G.strength k ≤ 1)

theorem isStochasticBotNetwork_def {N K : ℕ} (G : BotNetwork N K) :
    IsStochasticBotNetwork G ↔
      (∀ i j, 0 ≤ G.regMatrix i j) ∧
        (∀ i k, 0 ≤ G.botMatrix i k) ∧
        (∀ i, ∑ j, G.regMatrix i j + ∑ k, G.botMatrix i k = 1) ∧
        (∀ k, 0 < G.strength k ∧ G.strength k ≤ 1) := Iff.rfl

theorem isStochasticBotNetwork_iff_mem_rowStochastic {N K : ℕ} (G : BotNetwork N K) :
    IsStochasticBotNetwork G ↔
      G.augmentedMatrix ∈ Matrix.rowStochastic ℝ (Fin N ⊕ Fin K) ∧
        (∀ k, 0 < G.strength k ∧ G.strength k ≤ 1) := by
  rw [isStochasticBotNetwork_def, Matrix.mem_rowStochastic_iff_sum]
  constructor
  · rintro ⟨hreg, hbot, hrow, hstr⟩
    refine ⟨⟨?_, ?_⟩, hstr⟩
    · rintro (i | k) (j | l)
      · exact hreg i j
      · exact hbot i l
      · simp
      · by_cases hkl : k = l <;> simp [hkl]
    · rintro (i | k)
      · simp [Fintype.sum_sum_type, hrow i]
      · simp [Fintype.sum_sum_type]
  · rintro ⟨⟨hnn, hsum⟩, hstr⟩
    refine ⟨fun i j ↦ hnn (Sum.inl i) (Sum.inl j), fun i k ↦ hnn (Sum.inl i) (Sum.inr k),
      fun i ↦ ?_, hstr⟩
    simpa [Fintype.sum_sum_type] using hsum (Sum.inl i)

/-- Every bot has at least one strictly positive outgoing edge to a regular node. -/
def EveryBotInfluences {N K : ℕ} (G : BotNetwork N K) : Prop :=
  ∀ k : Fin K, ∃ i : Fin N, 0 < G.botMatrix i k

theorem everyBotInfluences_def {N K : ℕ} (G : BotNetwork N K) :
    EveryBotInfluences G ↔ ∀ k : Fin K, ∃ i : Fin N, 0 < G.botMatrix i k := Iff.rfl

/-- Every regular node has a directed walk in `G.regMatrix` reaching some regular node that
directly receives positive influence from at least one bot. -/
def EveryNodeReachesBot {N K : ℕ} (G : BotNetwork N K) : Prop :=
  ∀ i : Fin N, ∃ j : Fin N, ∃ k : Fin K, ∃ m : ℕ, 0 < (G.regMatrix ^ m) i j ∧ 0 < G.botMatrix j k

theorem everyNodeReachesBot_def {N K : ℕ} (G : BotNetwork N K) :
    EveryNodeReachesBot G ↔
      ∀ i : Fin N, ∃ j : Fin N, ∃ k : Fin K, ∃ m : ℕ,
        0 < (G.regMatrix ^ m) i j ∧ 0 < G.botMatrix j k := Iff.rfl

/-- Top-block forcing vector `c_{1,M} (S̃_N 1_N) + S̃_B η` of the bot-augmented belief
dynamics. -/
def BotNetwork.botForcing {N K : ℕ} (G : BotNetwork N K) (c₁ : ℝ) : Fin N → ℝ :=
  fun i ↦ c₁ * ∑ j, G.regMatrix i j + ∑ k, G.botMatrix i k * G.strength k

theorem BotNetwork.botForcing_def {N K : ℕ} (G : BotNetwork N K) (c₁ : ℝ) :
    G.botForcing c₁ = fun i ↦ c₁ * ∑ j, G.regMatrix i j + ∑ k, G.botMatrix i k * G.strength k :=
  rfl

@[simp, grind =]
theorem BotNetwork.botForcing_apply {N K : ℕ} (G : BotNetwork N K) (c₁ : ℝ) (i : Fin N) :
    G.botForcing c₁ i = c₁ * ∑ j, G.regMatrix i j + ∑ k, G.botMatrix i k * G.strength k := rfl

/-! ### 6. Fixed-point vectors and centered bot strength -/

/-- Scalar equilibrium belief `p^{(*)} = c_{1,M} / (1 - c_{2,M} M)` of a homogeneous network. -/
noncomputable def homoFixedPtScalar (M : ℕ) (c₁ c₂ : ℝ) : ℝ :=
  c₁ / (1 - c₂ * M)

theorem homoFixedPtScalar_def (M : ℕ) (c₁ c₂ : ℝ) :
    homoFixedPtScalar M c₁ c₂ = c₁ / (1 - c₂ * M) := rfl

/-- Constant equilibrium belief vector `P^{(*)} = p^{(*)} 1_N` of a homogeneous network. -/
noncomputable def homoFixedPtVec (N M : ℕ) (c₁ c₂ : ℝ) : Fin N → ℝ :=
  fun _ ↦ homoFixedPtScalar M c₁ c₂

theorem homoFixedPtVec_def (N M : ℕ) (c₁ c₂ : ℝ) :
    homoFixedPtVec N M c₁ c₂ = fun _ ↦ homoFixedPtScalar M c₁ c₂ := rfl

@[simp, grind =]
theorem homoFixedPtVec_apply (N M : ℕ) (c₁ c₂ : ℝ) (i : Fin N) :
    homoFixedPtVec N M c₁ c₂ i = homoFixedPtScalar M c₁ c₂ := rfl

/-- Unique fixed-point vector `(I_N - M (C_{2,M}^{(N)} ⊙ S_N))⁻¹ c_{1,M}` of the non-homogeneous
belief dynamics. -/
noncomputable def nonHomoFixedPt {N : ℕ} (S_mat : Matrix (Fin N) (Fin N) ℝ) (M : ℕ)
    (c₁ c₂ : Fin N → ℝ) : Fin N → ℝ :=
  ((1 : Matrix (Fin N) (Fin N) ℝ) - (M : ℝ) • nonHomoCoeffMatrix c₂ S_mat)⁻¹ *ᵥ c₁

theorem nonHomoFixedPt_def {N : ℕ} (S_mat : Matrix (Fin N) (Fin N) ℝ) (M : ℕ)
    (c₁ c₂ : Fin N → ℝ) :
    nonHomoFixedPt S_mat M c₁ c₂ =
      ((1 : Matrix (Fin N) (Fin N) ℝ) - (M : ℝ) • nonHomoCoeffMatrix c₂ S_mat)⁻¹ *ᵥ c₁ := rfl

/-- Unique fixed-point vector `P^{(B,*)} = (I_N - c_{2,M} M S̃_N)⁻¹ (c_{1,M} S̃_N 1_N + S̃_B η)`
of a bot-augmented homogeneous network. -/
noncomputable def BotNetwork.fixedPt {N K : ℕ} (G : BotNetwork N K) (M : ℕ) (c₁ c₂ : ℝ) :
    Fin N → ℝ :=
  ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ *ᵥ G.botForcing c₁

theorem BotNetwork.fixedPt_def {N K : ℕ} (G : BotNetwork N K) (M : ℕ) (c₁ c₂ : ℝ) :
    G.fixedPt M c₁ c₂ =
      ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ *ᵥ G.botForcing c₁ := rfl

/-- Centered bot strength vector `η_{p^{(*)}} = (η_{B_1} - p^{(*)}, …, η_{B_K} - p^{(*)})`. -/
noncomputable def BotNetwork.centeredStrength {N K : ℕ} (G : BotNetwork N K) (M : ℕ) (c₁ c₂ : ℝ) :
    Fin K → ℝ :=
  fun k ↦ G.strength k - homoFixedPtScalar M c₁ c₂

theorem BotNetwork.centeredStrength_def {N K : ℕ} (G : BotNetwork N K) (M : ℕ) (c₁ c₂ : ℝ) :
    G.centeredStrength M c₁ c₂ = fun k ↦ G.strength k - homoFixedPtScalar M c₁ c₂ := rfl

@[simp, grind =]
theorem BotNetwork.centeredStrength_apply {N K : ℕ} (G : BotNetwork N K) (M : ℕ) (c₁ c₂ : ℝ)
    (k : Fin K) :
    G.centeredStrength M c₁ c₂ k = G.strength k - homoFixedPtScalar M c₁ c₂ := rfl

end Papers.arxiv_2608_10491
