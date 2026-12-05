module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kui-Wang Choi, Minming Li, "Temporal Fair
   Division of Indivisible Goods with Structured Constraints", arXiv:2607.17224,
   https://arxiv.org/abs/2607.17224. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Temporal Fair Division Preliminaries

Foundational definitions and preliminary lemmas for the formalization of
Kui-Wang Choi and Minming Li, *Temporal Fair Division of Indivisible Goods with Structured
Constraints* (`arXiv:2607.17224`, Section 2).

All static allocation and valuation carriers reuse
`Cslib.GameTheory.FairDivision.Indivisible.{BundleAllocation, MonotoneValuation, AdditiveValuation}`
from `CslibFrontier`.

## Main definitions

* `TemporalInstance`: informed online temporal fair division instance
  `(N, T, {O_t}_{t ∈ [T]}, v)` modeled via an `AdditiveValuation n m R` and arrival map
  `arrival : Fin m → Fin T`.
* `IsEFX`, `TemporalInstance.IsTEFX`, `TemporalInstance.IsTEFXUpTo`: static and temporal
  envy-freeness up to any good (`main.tex:144-150`).
* `IsAlphaEFX`, `TemporalInstance.IsAlphaTEFX`, `TemporalInstance.IsAlphaTEFXUpTo`:
  approximate static and temporal EFX (`main.tex:152-158`).
* `allocationsOn`, `maximinShare`, `IsMMSOn`, `IsMMS`, `TemporalInstance.IsTMMS`,
  `TemporalInstance.IsTMMSUpTo`: static and temporal maximin share fairness (`main.tex:160-169`).
* `TemporalInstance.IsStrongBinary`, `TemporalInstance.IsIdenticalDays`,
  `TemporalInstance.IsIdenticalValuation`, `TemporalInstance.IsBiValued`,
  `TemporalInstance.IsBiValuedInstance`: the four structured constraints (`main.tex:195-619`).

## Main results

* `no_pos_const_alpha_tefx`, `no_algorithm_const_alpha_tefx`: Lemma 1 (`\label{thm:atefxconst}`,
  `main.tex:172-175`), no positive constant approximation exists for `α`-TEFX.
* `toUnitRoundInstance`, `exists_temporal_fair_of_unitRound`,
  `exists_tefx_of_unitRound`, `exists_alphaTEFX_of_unitRound`, `exists_tmms_of_unitRound`:
  Lemma 2 (`main.tex:186-188`), reduction from multi-item rounds to one item per round.
-/

public section

namespace Papers.arxiv_2607_17224

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Part 1: Bundle restrictions, allocations on subsets, and temporal instances -/

/-- Restricts a `BundleAllocation n m` to goods belonging to a subset `S : Finset (Fin m)`. -/
@[expose] def restrictAlloc {n m : ℕ} (A : BundleAllocation n m) (S : Finset (Fin m)) :
    BundleAllocation n m where
  bundle i := A.bundle i ∩ S
  pairwiseDisjoint _ _ hij :=
    (A.pairwiseDisjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left

@[simp] theorem restrictAlloc_bundle {n m : ℕ} (A : BundleAllocation n m) (S : Finset (Fin m))
    (i : Fin n) :
    (restrictAlloc A S).bundle i = A.bundle i ∩ S := rfl

@[simp] theorem restrictAlloc_empty {n m : ℕ} (A : BundleAllocation n m) :
    restrictAlloc A ∅ = BundleAllocation.empty := by
  ext i g
  simp

@[simp] theorem restrictAlloc_univ {n m : ℕ} (A : BundleAllocation n m) :
    restrictAlloc A Finset.univ = A := by
  ext i g
  simp

theorem allocatedGoods_restrictAlloc {n m : ℕ} (A : BundleAllocation n m) (S : Finset (Fin m)) :
    (restrictAlloc A S).allocatedGoods = A.allocatedGoods ∩ S := by
  ext g
  simp only [BundleAllocation.mem_allocatedGoods, restrictAlloc_bundle, Finset.mem_inter]
  exact ⟨fun ⟨i, hi, hs⟩ => ⟨⟨i, hi⟩, hs⟩, fun ⟨⟨i, hi⟩, hs⟩ => ⟨i, hi, hs⟩⟩

theorem allocatedGoods_restrictAlloc_of_isComplete {n m : ℕ} {A : BundleAllocation n m}
    (hA : A.IsComplete) (S : Finset (Fin m)) :
    (restrictAlloc A S).allocatedGoods = S := by
  rw [allocatedGoods_restrictAlloc, BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 hA,
    Finset.univ_inter]

/-- Finite collection `M_n(S)` of all allocations of exactly the goods in `S` among `n` agents. -/
@[expose] def allocationsOn (n : ℕ) {m : ℕ} (S : Finset (Fin m)) :
    Finset (BundleAllocation n m) :=
  (BundleAllocation.completeAllocations n m).image (fun A => restrictAlloc A S)

theorem mem_allocationsOn_iff {n m : ℕ} (hn : 0 < n) {S : Finset (Fin m)}
    {B : BundleAllocation n m} :
    B ∈ allocationsOn n S ↔ B.allocatedGoods = S := by
  rw [allocationsOn, Finset.mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact allocatedGoods_restrictAlloc_of_isComplete
      (BundleAllocation.mem_completeAllocations_iff.1 hA) S
  · intro hB
    let f : Fin m → Fin n := fun g =>
      if h : ∃ i : Fin n, g ∈ B.bundle i then
        (Finset.univ.filter fun i : Fin n => g ∈ B.bundle i).min' <| by
          obtain ⟨i, hi⟩ := h
          exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
      else ⟨0, hn⟩
    refine ⟨BundleAllocation.ofAssignment f,
      BundleAllocation.mem_completeAllocations_iff.2 (BundleAllocation.isComplete_ofAssignment f),
      ?_⟩
    ext i g
    simp only [restrictAlloc_bundle, Finset.mem_inter, BundleAllocation.mem_ofAssignment]
    constructor
    · rintro ⟨hfg, hgS⟩
      have hex : ∃ j : Fin n, g ∈ B.bundle j := by
        rw [← BundleAllocation.mem_allocatedGoods, hB]
        exact hgS
      have hmin := Finset.mem_filter.1 <|
        (Finset.univ.filter fun j : Fin n => g ∈ B.bundle j).min'_mem (by
          obtain ⟨j, hj⟩ := hex
          exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩)
      simp only [f, dite_eq_left hex] at hfg
      exact hfg ▸ hmin.2
    · intro hgi
      have hgS : g ∈ S := by
        rw [← hB, BundleAllocation.mem_allocatedGoods]
        exact ⟨i, hgi⟩
      have hex : ∃ j : Fin n, g ∈ B.bundle j := ⟨i, hgi⟩
      have hmin := Finset.mem_filter.1 <|
        (Finset.univ.filter fun j : Fin n => g ∈ B.bundle j).min'_mem (by
          exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hgi⟩⟩)
      refine ⟨?_, hgS⟩
      simp only [f, dite_eq_left hex]
      exact B.eq_of_mem_bundle hmin.2 hgi

theorem allocationsOn_nonempty {n m : ℕ} (hn : 0 < n) (S : Finset (Fin m)) :
    (allocationsOn n S).Nonempty := by
  refine ⟨restrictAlloc (BundleAllocation.ofAssignment fun _ : Fin m => ⟨0, hn⟩) S, ?_⟩
  exact Finset.mem_image_of_mem _
    (BundleAllocation.mem_completeAllocations_iff.2 (BundleAllocation.isComplete_ofAssignment _))

/-- Relabels goods in a `BundleAllocation` along an equivalence `e : Fin m₁ ≃ Fin m₂`. -/
@[expose] def reindexAlloc {n m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂) (A : BundleAllocation n m₁) :
    BundleAllocation n m₂ where
  bundle i := (A.bundle i).map e.toEmbedding
  pairwiseDisjoint _ _ hij :=
    Finset.disjoint_left.2 fun g hgi hgj => by
      obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_map.1 hgi
      obtain ⟨g₂, hg₂, heq⟩ := Finset.mem_map.1 hgj
      have h12 : g₂ = g₁ := e.injective heq
      exact Finset.disjoint_left.1 (A.pairwiseDisjoint hij) hg₁ (h12 ▸ hg₂)

theorem reindexAlloc_bundle {n m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂)
    (A : BundleAllocation n m₁) (i : Fin n) :
    (reindexAlloc e A).bundle i = (A.bundle i).map e.toEmbedding := rfl

@[simp] theorem mem_reindexAlloc_bundle {n m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂)
    (A : BundleAllocation n m₁) (i : Fin n) (g : Fin m₂) :
    g ∈ (reindexAlloc e A).bundle i ↔ e.symm g ∈ A.bundle i := by
  simp only [reindexAlloc, Finset.mem_map, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨x, hx, hxg⟩ => by rw [← hxg, e.symm_apply_apply]; exact hx,
    fun h => ⟨e.symm g, h, e.apply_symm_apply g⟩⟩

theorem isComplete_reindexAlloc {n m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂)
    {A : BundleAllocation n m₁} (hA : A.IsComplete) :
    (reindexAlloc e A).IsComplete := fun g => by
  obtain ⟨i, hi⟩ := hA (e.symm g)
  exact ⟨i, (mem_reindexAlloc_bundle e A i g).2 hi⟩

/-- An informed temporal fair division instance `(N, T, {O_t}_{t ∈ [T]}, v)` with `n` agents,
`m` indivisible goods, `T` discrete rounds, nonnegative additive valuations `val`, and arrival
round `arrival g : Fin T` for each good `g : Fin m`. -/
@[ext]
structure TemporalInstance (n m T : ℕ) (R : Type*) [AddCommMonoid R] [PartialOrder R] where
  /-- Nonnegative additive valuation profile of the `n` agents over all `m` goods. -/
  val : AdditiveValuation n m R
  /-- Round `arrival g ∈ Fin T` in which good `g` arrives. -/
  arrival : Fin m → Fin T

namespace TemporalInstance

variable {n m T : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]

/-- Set `O_t` of goods arriving in round `t : Fin T`. -/
@[expose] def roundGoods (I : TemporalInstance n m T R) (t : Fin T) : Finset (Fin m) :=
  Finset.univ.filter fun g => I.arrival g = t

@[simp] theorem mem_roundGoods (I : TemporalInstance n m T R) (t : Fin T) (g : Fin m) :
    g ∈ I.roundGoods t ↔ I.arrival g = t := by
  simp [roundGoods]

/-- Cumulative set `O^t = ⋃_{s ≤ t} O_s` of goods arriving up to and including round `t`. -/
@[expose] def prefixGoods (I : TemporalInstance n m T R) (t : Fin T) : Finset (Fin m) :=
  Finset.univ.filter fun g => I.arrival g ≤ t

@[simp] theorem mem_prefixGoods (I : TemporalInstance n m T R) (t : Fin T) (g : Fin m) :
    g ∈ I.prefixGoods t ↔ I.arrival g ≤ t := by
  simp [prefixGoods]

theorem prefixGoods_mono (I : TemporalInstance n m T R) {s t : Fin T} (hst : s ≤ t) :
    I.prefixGoods s ⊆ I.prefixGoods t := fun g hg =>
  (mem_prefixGoods I t g).2 (((mem_prefixGoods I s g).1 hg).trans hst)

theorem roundGoods_subset_prefixGoods (I : TemporalInstance n m T R) (t : Fin T) :
    I.roundGoods t ⊆ I.prefixGoods t := fun g hg =>
  (mem_prefixGoods I t g).2 ((mem_roundGoods I t g).1 hg).le

theorem pairwiseDisjoint_roundGoods (I : TemporalInstance n m T R) :
    Pairwise fun s t : Fin T => Disjoint (I.roundGoods s) (I.roundGoods t) := fun s t hst =>
  Finset.disjoint_left.2 fun g hgs hgt =>
    hst (((mem_roundGoods I s g).1 hgs).symm.trans ((mem_roundGoods I t g).1 hgt))

/-- Cumulative allocation `A^t` of `A` restricted to goods arriving up to round `t`. -/
@[expose] def prefixAlloc (I : TemporalInstance n m T R) (A : BundleAllocation n m) (t : Fin T) :
    BundleAllocation n m :=
  restrictAlloc A (I.prefixGoods t)

@[simp] theorem prefixAlloc_bundle (I : TemporalInstance n m T R) (A : BundleAllocation n m)
    (t : Fin T) (i : Fin n) :
    (I.prefixAlloc A t).bundle i = A.bundle i ∩ I.prefixGoods t := rfl

theorem allocatedGoods_prefixAlloc_of_isComplete (I : TemporalInstance n m T R)
    {A : BundleAllocation n m} (hA : A.IsComplete) (t : Fin T) :
    (I.prefixAlloc A t).allocatedGoods = I.prefixGoods t :=
  allocatedGoods_restrictAlloc_of_isComplete hA (I.prefixGoods t)

/-- Predicate asserting that every round receives exactly one good (`|O_t| = 1` for all `t`). -/
def IsUnitRound (I : TemporalInstance n m T R) : Prop :=
  ∀ t : Fin T, (I.roundGoods t).card = 1

theorem isUnitRound_iff (I : TemporalInstance n m T R) :
    I.IsUnitRound ↔ ∀ t : Fin T, (I.roundGoods t).card = 1 := Iff.rfl

end TemporalInstance

/-! ### Part 2: Fairness notions (EFX, TEFX, α-EFX, α-TEFX, MMS, TMMS) -/

section EFXDefs

variable {n m T : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- **Definition 1 (EFX, `main.tex:144-146`)**: an allocation `A` is envy-free up to any good
(`EFX`) under additive valuation `W`, directly reusing `CslibFrontier`'s
`MonotoneValuation.IsEFX`. -/
public abbrev IsEFX (W : AdditiveValuation n m R) (A : BundleAllocation n m) : Prop :=
  W.toMonotoneValuation.IsEFX A

theorem isEFX_iff (W : AdditiveValuation n m R) (A : BundleAllocation n m) :
    IsEFX W A ↔
      ∀ i j : Fin n, ∀ g ∈ A.bundle j,
        W.bundleVal i (A.bundle j \ {g}) ≤ W.bundleVal i (A.bundle i) := Iff.rfl

theorem isEFX_empty (W : AdditiveValuation n m R) : IsEFX W BundleAllocation.empty :=
  W.toMonotoneValuation.isEnvyFree_empty.isEFX

/-- **Definition 2 (TEFX up to round `t`, `main.tex:148-150`)**: `A^{t'}` is EFX for all
`t' ≤ t`. -/
def TemporalInstance.IsTEFXUpTo (I : TemporalInstance n m T R) (A : BundleAllocation n m)
    (t : Fin T) : Prop :=
  ∀ t' : Fin T, t' ≤ t → IsEFX I.val (I.prefixAlloc A t')

/-- **Definition 2 (TEFX, `main.tex:148-150`)**: `A^t` is EFX for every round `t ∈ Fin T`. -/
def TemporalInstance.IsTEFX (I : TemporalInstance n m T R) (A : BundleAllocation n m) : Prop :=
  ∀ t : Fin T, IsEFX I.val (I.prefixAlloc A t)

theorem TemporalInstance.isTEFX_iff (I : TemporalInstance n m T R) (A : BundleAllocation n m) :
    I.IsTEFX A ↔ ∀ t : Fin T, IsEFX I.val (I.prefixAlloc A t) := Iff.rfl

theorem TemporalInstance.isTEFXUpTo_of_isTEFX {I : TemporalInstance n m T R}
    {A : BundleAllocation n m} (h : I.IsTEFX A) (t : Fin T) :
    I.IsTEFXUpTo A t := fun t' _ => h t'

end EFXDefs

section MMSDefs

variable {n m T : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]

/-- **Definition 5 (Maximin Share `μ_i^n(S)`, `main.tex:160-165`)**: maximum over all allocations
`B ∈ M_n(S)` of the minimum bundle value `min_k v_i(B_k)` for agent `i`. -/
@[expose] def maximinShare (W : AdditiveValuation n m R) (hn : 0 < n) (i : Fin n)
    (S : Finset (Fin m)) : R :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  ((allocationsOn n S).image fun B =>
    (Finset.univ.image fun k : Fin n => W.bundleVal i (B.bundle k)).min'
      (Finset.univ_nonempty.image _)).max'
    ((allocationsOn_nonempty hn S).image _)

theorem maximinShare_le_iff (W : AdditiveValuation n m R) (hn : 0 < n) (i : Fin n)
    (S : Finset (Fin m)) (x : R) :
    maximinShare W hn i S ≤ x ↔
      ∀ B : BundleAllocation n m, B.allocatedGoods = S →
        ∃ k : Fin n, W.bundleVal i (B.bundle k) ≤ x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let g (B : BundleAllocation n m) : R :=
    (Finset.univ.image fun k : Fin n => W.bundleVal i (B.bundle k)).min'
      (Finset.univ_nonempty.image _)
  change ((allocationsOn n S).image g).max' ((allocationsOn_nonempty hn S).image g) ≤ x ↔ _
  rw [Finset.max'_le_iff]
  constructor
  · intro h B hB
    have hle : g B ≤ x := h (g B) (Finset.mem_image_of_mem g ((mem_allocationsOn_iff hn).2 hB))
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1
      (Finset.min'_mem _ (Finset.univ_nonempty.image fun k : Fin n => W.bundleVal i (B.bundle k)))
    exact ⟨k, hk ▸ hle⟩
  · intro h y hy
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨k, hk⟩ := h B ((mem_allocationsOn_iff hn).1 hB)
    exact (Finset.min'_le _ _
      (Finset.mem_image_of_mem (fun k : Fin n => W.bundleVal i (B.bundle k))
        (Finset.mem_univ k))).trans hk

theorem le_maximinShare_iff (W : AdditiveValuation n m R) (hn : 0 < n) (i : Fin n)
    (S : Finset (Fin m)) (x : R) :
    x ≤ maximinShare W hn i S ↔
      ∃ B : BundleAllocation n m, B.allocatedGoods = S ∧
        ∀ k : Fin n, x ≤ W.bundleVal i (B.bundle k) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let g (B : BundleAllocation n m) : R :=
    (Finset.univ.image fun k : Fin n => W.bundleVal i (B.bundle k)).min'
      (Finset.univ_nonempty.image _)
  change x ≤ ((allocationsOn n S).image g).max' ((allocationsOn_nonempty hn S).image g) ↔ _
  constructor
  · intro hx
    obtain ⟨B, hB, hEq⟩ := Finset.mem_image.1
      (Finset.max'_mem _ ((allocationsOn_nonempty hn S).image g))
    refine ⟨B, (mem_allocationsOn_iff hn).1 hB, fun k => ?_⟩
    exact hx.trans (hEq ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  · rintro ⟨B, hB, hle⟩
    have hmin : x ≤ g B := by
      rw [Finset.le_min'_iff]
      rintro _ hy
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
      exact hle k
    exact hmin.trans (Finset.le_max' ((allocationsOn n S).image g) (g B)
      (Finset.mem_image_of_mem g ((mem_allocationsOn_iff hn).2 hB)))

theorem maximinShare_empty (W : AdditiveValuation n m R) (hn : 0 < n) (i : Fin n) :
    maximinShare W hn i ∅ = 0 := by
  apply le_antisymm
  · rw [maximinShare_le_iff]
    intro B hB
    refine ⟨⟨0, hn⟩, ?_⟩
    have hsub : B.bundle ⟨0, hn⟩ = ∅ := Finset.eq_empty_of_forall_notMem fun g hg => by
      have : g ∈ B.allocatedGoods := BundleAllocation.mem_allocatedGoods.2 ⟨⟨0, hn⟩, hg⟩
      rw [hB] at this
      exact Finset.notMem_empty g this
    simp [hsub]
  · rw [le_maximinShare_iff]
    exact ⟨BundleAllocation.empty, BundleAllocation.allocatedGoods_empty, fun k => by simp⟩

/-- **Definition 5 (MMS on good set `S`, `main.tex:160-165`)**: every agent receives at least her
maximin share `μ_i^n(S)`. -/
def IsMMSOn (W : AdditiveValuation n m R) (hn : 0 < n) (S : Finset (Fin m))
    (A : BundleAllocation n m) : Prop :=
  ∀ i : Fin n, maximinShare W hn i S ≤ W.bundleVal i (A.bundle i)

theorem isMMSOn_iff (W : AdditiveValuation n m R) (hn : 0 < n) (S : Finset (Fin m))
    (A : BundleAllocation n m) :
    IsMMSOn W hn S A ↔ ∀ i : Fin n, maximinShare W hn i S ≤ W.bundleVal i (A.bundle i) := Iff.rfl

/-- **Definition 5 (MMS on all goods `O`, `main.tex:160-165`)**. -/
def IsMMS (W : AdditiveValuation n m R) (hn : 0 < n) (A : BundleAllocation n m) : Prop :=
  IsMMSOn W hn Finset.univ A

theorem isMMSOn_empty (W : AdditiveValuation n m R) (hn : 0 < n) :
    IsMMSOn W hn ∅ BundleAllocation.empty := fun i => by
  simp [maximinShare_empty]

/-- **Definition 6 (TMMS up to round `t`, `main.tex:167-169`)**: `A^{t'}` is MMS on `O^{t'}` for
all `t' ≤ t`. -/
def TemporalInstance.IsTMMSUpTo (I : TemporalInstance n m T R) (hn : 0 < n)
    (A : BundleAllocation n m) (t : Fin T) : Prop :=
  ∀ t' : Fin T, t' ≤ t → IsMMSOn I.val hn (I.prefixGoods t') (I.prefixAlloc A t')

/-- **Definition 6 (TMMS, `main.tex:167-169`)**: `A^t` is MMS on `O^t` for every round `t`. -/
def TemporalInstance.IsTMMS (I : TemporalInstance n m T R) (hn : 0 < n)
    (A : BundleAllocation n m) : Prop :=
  ∀ t : Fin T, IsMMSOn I.val hn (I.prefixGoods t) (I.prefixAlloc A t)

theorem TemporalInstance.isTMMS_iff (I : TemporalInstance n m T R) (hn : 0 < n)
    (A : BundleAllocation n m) :
    I.IsTMMS hn A ↔ ∀ t : Fin T, IsMMSOn I.val hn (I.prefixGoods t) (I.prefixAlloc A t) :=
  Iff.rfl

end MMSDefs

section AlphaFairnessBasic

variable {n m T : ℕ} {R : Type*} [Semiring R] [LinearOrder R]

/-- **Definition 3 (`α`-EFX, `main.tex:152-154`)**: for every pair of agents `i, j` and every
good `g ∈ A_j`, `v_i(A_i) ≥ α * v_i(A_j \ {g})`. -/
def IsAlphaEFX (W : AdditiveValuation n m R) (α : R) (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, ∀ g ∈ A.bundle j,
    α * W.bundleVal i (A.bundle j \ {g}) ≤ W.bundleVal i (A.bundle i)

theorem isAlphaEFX_iff (W : AdditiveValuation n m R) (α : R) (A : BundleAllocation n m) :
    IsAlphaEFX W α A ↔
      ∀ i j : Fin n, ∀ g ∈ A.bundle j,
        α * W.bundleVal i (A.bundle j \ {g}) ≤ W.bundleVal i (A.bundle i) := Iff.rfl

theorem isAlphaEFX_empty (W : AdditiveValuation n m R) (α : R) :
    IsAlphaEFX W α BundleAllocation.empty :=
  fun _ _ _ hg => absurd hg (Finset.notMem_empty _)

/-- **Definition 4 (`α`-TEFX up to round `t`, `main.tex:156-158`)**. -/
def TemporalInstance.IsAlphaTEFXUpTo (I : TemporalInstance n m T R) (α : R)
    (A : BundleAllocation n m) (t : Fin T) : Prop :=
  ∀ t' : Fin T, t' ≤ t → IsAlphaEFX I.val α (I.prefixAlloc A t')

/-- **Definition 4 (`α`-TEFX, `main.tex:156-158`)**: `A^t` is `α`-EFX at every round `t`. -/
def TemporalInstance.IsAlphaTEFX (I : TemporalInstance n m T R) (α : R)
    (A : BundleAllocation n m) : Prop :=
  ∀ t : Fin T, IsAlphaEFX I.val α (I.prefixAlloc A t)

theorem TemporalInstance.isAlphaTEFX_iff (I : TemporalInstance n m T R) (α : R)
    (A : BundleAllocation n m) :
    I.IsAlphaTEFX α A ↔ ∀ t : Fin T, IsAlphaEFX I.val α (I.prefixAlloc A t) := Iff.rfl

end AlphaFairnessBasic

section AlphaFairnessOrdered

variable {n m T : ℕ} {R : Type*} [Semiring R] [LinearOrder R] [IsOrderedRing R]

theorem isAlphaEFX_one_iff (W : AdditiveValuation n m R) (A : BundleAllocation n m) :
    IsAlphaEFX W 1 A ↔ IsEFX W A := by
  simp [IsAlphaEFX, IsEFX, MonotoneValuation.IsEFX]

theorem isAlphaEFX_of_isEFX {W : AdditiveValuation n m R} {A : BundleAllocation n m}
    (hEFX : IsEFX W A) {α : R} (hα : α ≤ 1) :
    IsAlphaEFX W α A := fun i j g hg => by
  have hnn : 0 ≤ W.bundleVal i (A.bundle j \ {g}) := W.bundleVal_nonneg i _
  calc α * W.bundleVal i (A.bundle j \ {g})
      ≤ 1 * W.bundleVal i (A.bundle j \ {g}) := mul_le_mul_of_nonneg_right hα hnn
    _ = W.bundleVal i (A.bundle j \ {g}) := one_mul _
    _ ≤ W.bundleVal i (A.bundle i) := hEFX i j g hg

theorem TemporalInstance.isAlphaTEFX_one_iff (I : TemporalInstance n m T R)
    (A : BundleAllocation n m) :
    I.IsAlphaTEFX 1 A ↔ I.IsTEFX A := by
  simp [IsAlphaTEFX, IsTEFX, isAlphaEFX_one_iff]

end AlphaFairnessOrdered

/-! ### Part 3: Structured Constraints (Definitions 7–10) -/

section Constraints

variable {n m T : ℕ} {R : Type*}

/-- **Definition (Strong Binary Valuation, `main.tex:195-197`)**: every valuation lies in `{0, 1}`
and every good is valued positively by at least one agent. -/
def TemporalInstance.IsStrongBinary [Semiring R] [PartialOrder R]
    (I : TemporalInstance n m T R) : Prop :=
  (∀ (i : Fin n) (g : Fin m), I.val.weight i g = 0 ∨ I.val.weight i g = 1) ∧
    (∀ g : Fin m, ∃ i : Fin n, 0 < I.val.weight i g)

theorem TemporalInstance.isStrongBinary_iff [Semiring R] [PartialOrder R]
    (I : TemporalInstance n m T R) :
    I.IsStrongBinary ↔
      (∀ (i : Fin n) (g : Fin m), I.val.weight i g = 0 ∨ I.val.weight i g = 1) ∧
        (∀ g : Fin m, ∃ i : Fin n, 0 < I.val.weight i g) := Iff.rfl

/-- **Definition (Identical Days, `main.tex:568-570`)**: for every pair of rounds `t, t'`, there
exists a valuation-preserving bijection between `O_t` and `O_{t'}`. -/
def TemporalInstance.IsIdenticalDays [AddCommMonoid R] [PartialOrder R]
    (I : TemporalInstance n m T R) : Prop :=
  ∀ t t' : Fin T, ∃ f : {g : Fin m // g ∈ I.roundGoods t} ≃ {g : Fin m // g ∈ I.roundGoods t'},
    ∀ (i : Fin n) (g : {g : Fin m // g ∈ I.roundGoods t}),
      I.val.weight i g.1 = I.val.weight i (f g).1

theorem TemporalInstance.isIdenticalDays_iff [AddCommMonoid R] [PartialOrder R]
    (I : TemporalInstance n m T R) :
    I.IsIdenticalDays ↔
      ∀ t t' : Fin T, ∃ f : {g : Fin m // g ∈ I.roundGoods t} ≃ {g : Fin m // g ∈ I.roundGoods t'},
        ∀ (i : Fin n) (g : {g : Fin m // g ∈ I.roundGoods t}),
          I.val.weight i g.1 = I.val.weight i (f g).1 := Iff.rfl

/-- **Definition (Identical Valuation, `main.tex:596-598`)**: all agents assign the same value to
every good. -/
def TemporalInstance.IsIdenticalValuation [AddCommMonoid R] [PartialOrder R]
    (I : TemporalInstance n m T R) : Prop :=
  ∀ (g : Fin m) (i j : Fin n), I.val.weight i g = I.val.weight j g

theorem TemporalInstance.isIdenticalValuation_iff [AddCommMonoid R] [PartialOrder R]
    (I : TemporalInstance n m T R) :
    I.IsIdenticalValuation ↔
      ∀ (g : Fin m) (i j : Fin n), I.val.weight i g = I.val.weight j g := Iff.rfl

/-- **Definition (Bi-valued Valuation with parameters `a ≤ b`, `main.tex:617-619`)**:
`0 < a ≤ b` and every agent values every good at either `a` or `b`. -/
def TemporalInstance.IsBiValued [AddCommMonoid R] [PartialOrder R]
    (I : TemporalInstance n m T R) (a b : R) : Prop :=
  0 < a ∧ a ≤ b ∧ ∀ (i : Fin n) (g : Fin m), I.val.weight i g = a ∨ I.val.weight i g = b

theorem TemporalInstance.isBiValued_iff [AddCommMonoid R] [PartialOrder R]
    (I : TemporalInstance n m T R) (a b : R) :
    I.IsBiValued a b ↔
      0 < a ∧ a ≤ b ∧
        ∀ (i : Fin n) (g : Fin m), I.val.weight i g = a ∨ I.val.weight i g = b := Iff.rfl

/-- **Definition (Bi-valued Valuation, existential form, `main.tex:617-619`)**. -/
def TemporalInstance.IsBiValuedInstance [AddCommMonoid R] [PartialOrder R]
    (I : TemporalInstance n m T R) : Prop :=
  ∃ a b : R, I.IsBiValued a b

theorem TemporalInstance.isBiValuedInstance_iff [AddCommMonoid R] [PartialOrder R]
    (I : TemporalInstance n m T R) :
    I.IsBiValuedInstance ↔ ∃ a b : R, I.IsBiValued a b := Iff.rfl

end Constraints

/-! ### Part 4: Lemma 1 (`\label{thm:atefxconst}`, `main.tex:172-183`) -/

section Lemma1

/-- The 2-agent, 3-round, identical-valuation instance used to refute any constant `α > 0`
approximation for `α`-TEFX: `v(g₀) = v(g₁) = 1` and `v(g₂) = 1 / α + 1` (`main.tex:177-178`). -/
noncomputable def noConstAlphaInstance (α : ℝ) (hα : 0 < α) : TemporalInstance 2 3 3 ℝ where
  val :=
    { weight := fun _ g => match g with
        | ⟨0, _⟩ => 1
        | ⟨1, _⟩ => 1
        | ⟨2, _⟩ => α⁻¹ + 1
      weight_nonneg := fun _ g => by
        fin_cases g
        · norm_num
        · norm_num
        · positivity }
  arrival := id

theorem noConstAlphaInstance_isIdenticalValuation (α : ℝ) (hα : 0 < α) :
    (noConstAlphaInstance α hα).IsIdenticalValuation := fun _ _ _ => rfl

theorem noConstAlphaInstance_isUnitRound (α : ℝ) (hα : 0 < α) :
    (noConstAlphaInstance α hα).IsUnitRound := fun t => by
  have heq : (noConstAlphaInstance α hα).roundGoods t = {t} := by
    ext g
    simp [noConstAlphaInstance]
  rw [heq, Finset.card_singleton]

/-- **Lemma 1 (`\label{thm:atefxconst}`, `main.tex:172-175`)**: for every `α > 0`, there exists a
2-agent, 3-round identical-valuation unit-round instance admitting no complete `α`-TEFX
allocation. -/
theorem no_pos_const_alpha_tefx (α : ℝ) (hα : 0 < α) :
    ∃ I : TemporalInstance 2 3 3 ℝ,
      I.IsIdenticalValuation ∧ I.IsUnitRound ∧
        ¬ ∃ A : BundleAllocation 2 3, A.IsComplete ∧ I.IsAlphaTEFX α A := by
  refine ⟨noConstAlphaInstance α hα, noConstAlphaInstance_isIdenticalValuation α hα,
    noConstAlphaInstance_isUnitRound α hα, ?_⟩
  rintro ⟨A, hcomp, hTEFX⟩
  let I := noConstAlphaInstance α hα
  have hmem (g : Fin 3) : g ∈ A.bundle 0 ∨ g ∈ A.bundle 1 := by
    obtain ⟨i, hi⟩ := hcomp g
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have hdisj {g : Fin 3} (h0 : g ∈ A.bundle 0) (h1 : g ∈ A.bundle 1) : False :=
    absurd (A.eq_of_mem_bundle h0 h1) (by decide)
  have hprefix1 (i : Fin 2) :
      (I.prefixAlloc A ⟨1, by decide⟩).bundle i =
        A.bundle i ∩ {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext g
    simp only [TemporalInstance.prefixAlloc_bundle, Finset.mem_inter,
      TemporalInstance.mem_prefixGoods, Finset.mem_insert, Finset.mem_singleton, I,
      noConstAlphaInstance, id_eq]
    fin_cases g <;> simp
  have hprefix2 (i : Fin 2) : (I.prefixAlloc A 2).bundle i = A.bundle i := by
    ext g
    simp only [TemporalInstance.prefixAlloc_bundle, Finset.mem_inter,
      TemporalInstance.mem_prefixGoods, I, noConstAlphaInstance, id_eq, and_iff_left_iff_imp]
    intro _
    exact Fin.le_last g
  -- Round 2 (`t = 1`): goods 0 and 1 must go to distinct agents.
  have h01_diff :
      ((⟨0, by decide⟩ : Fin 3) ∈ A.bundle 0 ∧ (⟨1, by decide⟩ : Fin 3) ∈ A.bundle 1) ∨
      ((⟨0, by decide⟩ : Fin 3) ∈ A.bundle 1 ∧ (⟨1, by decide⟩ : Fin 3) ∈ A.bundle 0) := by
    rcases hmem ⟨0, by decide⟩ with h00 | h01 <;> rcases hmem ⟨1, by decide⟩ with h10 | h11
    · exfalso
      have hB1 : (I.prefixAlloc A ⟨1, by decide⟩).bundle 1 = ∅ := by
        rw [hprefix1]; ext g; simp only [Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro hg (rfl | rfl)
        · exact hdisj h00 hg
        · exact hdisj h10 hg
      have hB0 : (I.prefixAlloc A ⟨1, by decide⟩).bundle 0 =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by
        rw [hprefix1]; ext g; simp only [Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton, and_iff_right_iff_imp]
        rintro (rfl | rfl) <;> assumption
      have h1 := hTEFX ⟨1, by decide⟩ 1 0 ⟨0, by decide⟩ (by rw [hB0]; simp)
      have hsdiff : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 3)) \ {⟨0, by decide⟩} =
          {⟨1, by decide⟩} := by decide
      rw [hB0, hB1, hsdiff] at h1
      simp only [AdditiveValuation.bundleVal_singleton, AdditiveValuation.bundleVal_empty,
        noConstAlphaInstance, mul_one] at h1
      linarith
    · exact Or.inl ⟨h00, h11⟩
    · exact Or.inr ⟨h01, h10⟩
    · exfalso
      have hB0 : (I.prefixAlloc A ⟨1, by decide⟩).bundle 0 = ∅ := by
        rw [hprefix1]; ext g; simp only [Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro hg (rfl | rfl)
        · exact hdisj hg h01
        · exact hdisj hg h11
      have hB1 : (I.prefixAlloc A ⟨1, by decide⟩).bundle 1 =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by
        rw [hprefix1]; ext g; simp only [Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton, and_iff_right_iff_imp]
        rintro (rfl | rfl) <;> assumption
      have h1 := hTEFX ⟨1, by decide⟩ 0 1 ⟨0, by decide⟩ (by rw [hB1]; simp)
      have hsdiff : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 3)) \ {⟨0, by decide⟩} =
          {⟨1, by decide⟩} := by decide
      rw [hB0, hB1, hsdiff] at h1
      simp only [AdditiveValuation.bundleVal_singleton, AdditiveValuation.bundleVal_empty,
        noConstAlphaInstance, mul_one] at h1
      linarith
  -- Round 3 (`t = 2`): whichever agent receives `g₂`, removing their value-1 good violates `α`-EFX.
  have hcontra {i j : Fin 2} {g1 g2 : Fin 3}
      (hg2_val : I.val.weight j g2 = 1) (hg12 : g1 ≠ 2)
      (hBi : A.bundle i = {g1, 2}) (hBj : A.bundle j = {g2}) : False := by
    have h2 : α * I.val.bundleVal j ((I.prefixAlloc A 2).bundle i \ {g1}) ≤
        I.val.bundleVal j ((I.prefixAlloc A 2).bundle j) :=
      hTEFX 2 j i g1 (by rw [hprefix2, hBi]; simp)
    rw [hprefix2, hprefix2, hBi, hBj] at h2
    have hsdiff : ({g1, (2 : Fin 3)} : Finset (Fin 3)) \ {g1} = {2} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hne⟩ => hx.resolve_left hne, fun hx => ⟨Or.inr hx, hx ▸ hg12.symm⟩⟩
    rw [hsdiff, AdditiveValuation.bundleVal_singleton, AdditiveValuation.bundleVal_singleton,
      hg2_val] at h2
    have hw2 : I.val.weight j 2 = α⁻¹ + 1 := rfl
    rw [hw2] at h2
    have hmul : α * (α⁻¹ + 1) = 1 + α := by field_simp
    linarith
  have hbundles {i j : Fin 2} {a b c : Fin 3} (hij : i ≠ j)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (ha : a ∈ A.bundle i) (hb : b ∈ A.bundle i) (hc : c ∈ A.bundle j) :
      A.bundle i = {a, b} ∧ A.bundle j = {c} := by
    have huniv (g : Fin 3) : g = a ∨ g = b ∨ g = c := by
      by_contra h
      push Not at h
      have h1 : a.val ≠ b.val := fun e => hab (Fin.ext e)
      have h2 : a.val ≠ c.val := fun e => hac (Fin.ext e)
      have h3 : b.val ≠ c.val := fun e => hbc (Fin.ext e)
      have h4 : g.val ≠ a.val := fun e => h.1 (Fin.ext e)
      have h5 : g.val ≠ b.val := fun e => h.2.1 (Fin.ext e)
      have h6 : g.val ≠ c.val := fun e => h.2.2 (Fin.ext e)
      omega
    refine ⟨Finset.ext fun g => ?_, Finset.ext fun g => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hg => ?_, fun h => h.elim (· ▸ ha) (· ▸ hb)⟩
      rcases huniv g with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (A.eq_of_mem_bundle hg hc) hij
    · simp only [Finset.mem_singleton]
      refine ⟨fun hg => ?_, fun h => h ▸ hc⟩
      rcases huniv g with rfl | rfl | rfl
      · exact absurd (A.eq_of_mem_bundle ha hg) hij
      · exact absurd (A.eq_of_mem_bundle hb hg) hij
      · rfl
  have h01' :
      ((0 : Fin 3) ∈ A.bundle 0 ∧ (1 : Fin 3) ∈ A.bundle 1) ∨
      ((0 : Fin 3) ∈ A.bundle 1 ∧ (1 : Fin 3) ∈ A.bundle 0) := h01_diff
  rcases h01' with ⟨h00, h11⟩ | ⟨h01, h10⟩
  · rcases hmem 2 with h20 | h21
    · obtain ⟨hB0, hB1⟩ := hbundles (by decide) (by decide) (by decide) (by decide) h00 h20 h11
      exact hcontra (i := 0) (j := 1) (g1 := 0) (g2 := 1) rfl (by decide) hB0 hB1
    · obtain ⟨hB1, hB0⟩ := hbundles (by decide) (by decide) (by decide) (by decide) h11 h21 h00
      exact hcontra (i := 1) (j := 0) (g1 := 1) (g2 := 0) rfl (by decide) hB1 hB0
  · rcases hmem 2 with h20 | h21
    · obtain ⟨hB0, hB1⟩ := hbundles (by decide) (by decide) (by decide) (by decide) h10 h20 h01
      exact hcontra (i := 0) (j := 1) (g1 := 1) (g2 := 0) rfl (by decide) hB0 hB1
    · obtain ⟨hB1, hB0⟩ := hbundles (by decide) (by decide) (by decide) (by decide) h01 h21 h10
      exact hcontra (i := 1) (j := 0) (g1 := 0) (g2 := 1) rfl (by decide) hB1 hB0

/-- Algorithm-level corollary of **Lemma 1 (`\label{thm:atefxconst}`, `main.tex:172-175`)**: no
algorithm mapping every temporal fair division instance to an allocation can guarantee a positive
constant approximation ratio `α > 0` for `α`-TEFX. -/
theorem no_algorithm_const_alpha_tefx
    (alg : ∀ {n m T : ℕ}, TemporalInstance n m T ℝ → BundleAllocation n m) :
    ¬ ∃ α : ℝ, 0 < α ∧
      ∀ {n m T : ℕ} (I : TemporalInstance n m T ℝ),
        (alg I).IsComplete ∧ I.IsAlphaTEFX α (alg I) := by
  rintro ⟨α, hα, halg⟩
  obtain ⟨I, _, _, hno⟩ := no_pos_const_alpha_tefx α hα
  exact hno ⟨alg I, halg I⟩

end Lemma1

/-! ### Part 5: Lemma 2 (Single-item-per-round reduction, `main.tex:186-188`) -/

section Lemma2

variable {n m T : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]

/-- Strictly injective arrival-time key `m * (arrival g) + g` ordering goods by arrival round. -/
@[expose] def unitRoundKey (I : TemporalInstance n m T R) (g : Fin m) : ℕ :=
  m * (I.arrival g).val + g.val

theorem unitRoundKey_injective (I : TemporalInstance n m T R) :
    Function.Injective (unitRoundKey I) := by
  intro g₁ g₂ h
  dsimp only [unitRoundKey] at h
  have hmod := congrArg (· % m) h
  rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt g₁.isLt, Nat.mod_eq_of_lt g₂.isLt] at hmod
  exact Fin.ext hmod

theorem arrival_le_of_unitRoundKey_le (I : TemporalInstance n m T R) {g₁ g₂ : Fin m}
    (h : unitRoundKey I g₁ ≤ unitRoundKey I g₂) :
    I.arrival g₁ ≤ I.arrival g₂ := by
  dsimp only [unitRoundKey] at h
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm0 => Fin.elim0 (hm0 ▸ g₁))
  rw [Fin.le_iff_val_le_val]
  have hdiv : (m * (I.arrival g₁).val + g₁.val) / m ≤ (m * (I.arrival g₂).val + g₂.val) / m :=
    Nat.div_le_div_right h
  rw [Nat.mul_add_div hm, Nat.mul_add_div hm, Nat.div_eq_of_lt g₁.isLt, Nat.div_eq_of_lt g₂.isLt,
    add_zero, add_zero] at hdiv
  exact hdiv

/-- Sorted key embedding `Fin m ↪o ℕ` enumerating `Finset.univ.image (unitRoundKey I)` in strictly
increasing order. -/
@[expose] def unitRoundKeyEmb (I : TemporalInstance n m T R) : Fin m ↪o ℕ :=
  (Finset.univ.image (unitRoundKey I)).orderEmbOfFin <| by
    rw [Finset.card_image_of_injective _ (unitRoundKey_injective I), Finset.card_univ,
      Fintype.card_fin]

/-- Computable forward map of `unitRoundEquiv`: returns the `k`-th good in arrival order. -/
@[expose] def unitRoundFun (I : TemporalInstance n m T R) (k : Fin m) : Fin m :=
  (Finset.univ.filter fun g : Fin m => unitRoundKey I g = unitRoundKeyEmb I k).min' <| by
    have hmem : unitRoundKeyEmb I k ∈ Finset.univ.image (unitRoundKey I) :=
      Finset.orderEmbOfFin_mem _ _ k
    obtain ⟨g, _, hg⟩ := Finset.mem_image.1 hmem
    exact ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ g, hg⟩⟩

theorem unitRoundKey_unitRoundFun (I : TemporalInstance n m T R) (k : Fin m) :
    unitRoundKey I (unitRoundFun I k) = unitRoundKeyEmb I k := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun g : Fin m => unitRoundKey I g = unitRoundKeyEmb I k)
    (by
      have hm : unitRoundKeyEmb I k ∈ Finset.univ.image (unitRoundKey I) :=
        Finset.orderEmbOfFin_mem _ _ k
      obtain ⟨g, _, hg⟩ := Finset.mem_image.1 hm
      exact ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ g, hg⟩⟩)
  exact (Finset.mem_filter.1 hmem).2

/-- Computable inverse map of `unitRoundEquiv`: returns the arrival-order position of good `g`. -/
@[expose] def unitRoundInvFun (I : TemporalInstance n m T R) (g : Fin m) : Fin m :=
  (Finset.univ.filter fun k : Fin m => unitRoundKeyEmb I k = unitRoundKey I g).min' <| by
    have hmem : unitRoundKey I g ∈ Set.range (unitRoundKeyEmb I) := by
      rw [unitRoundKeyEmb, Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ g)
    obtain ⟨k, hk⟩ := hmem
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩

theorem unitRoundKeyEmb_unitRoundInvFun (I : TemporalInstance n m T R) (g : Fin m) :
    unitRoundKeyEmb I (unitRoundInvFun I g) = unitRoundKey I g := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun k : Fin m => unitRoundKeyEmb I k = unitRoundKey I g)
    (by
      have hm : unitRoundKey I g ∈ Set.range (unitRoundKeyEmb I) := by
        rw [unitRoundKeyEmb, Finset.range_orderEmbOfFin]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ g)
      obtain ⟨k, hk⟩ := hm
      exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩)
  exact (Finset.mem_filter.1 hmem).2

/-- Canonical computable arrival-ordered sorting equivalence `Fin m ≃ Fin m`: places goods in
nondecreasing order of `I.arrival`. -/
@[expose] def unitRoundEquiv (I : TemporalInstance n m T R) : Fin m ≃ Fin m where
  toFun := unitRoundFun I
  invFun := unitRoundInvFun I
  left_inv k := (unitRoundKeyEmb I).injective <| by
    rw [unitRoundKeyEmb_unitRoundInvFun, unitRoundKey_unitRoundFun]
  right_inv g := unitRoundKey_injective I <| by
    rw [unitRoundKey_unitRoundFun, unitRoundKeyEmb_unitRoundInvFun]

theorem unitRoundKey_unitRoundEquiv (I : TemporalInstance n m T R) (k : Fin m) :
    unitRoundKey I (unitRoundEquiv I k) = unitRoundKeyEmb I k :=
  unitRoundKey_unitRoundFun I k

theorem arrival_unitRoundEquiv_mono (I : TemporalInstance n m T R) {a b : Fin m} (hab : a ≤ b) :
    I.arrival (unitRoundEquiv I a) ≤ I.arrival (unitRoundEquiv I b) := by
  apply arrival_le_of_unitRoundKey_le
  rw [unitRoundKey_unitRoundEquiv, unitRoundKey_unitRoundEquiv]
  exact (unitRoundKeyEmb I).monotone hab

/-- **Lemma 2 (`main.tex:186-188`)**: single-item-per-round transformation `ℐ^{=1}` of `I` with
`m` rounds (one good per round) preserving arrival order and item valuations. -/
@[expose] def toUnitRoundInstance (I : TemporalInstance n m T R) : TemporalInstance n m m R where
  val :=
    { weight := fun i k => I.val.weight i (unitRoundEquiv I k)
      weight_nonneg := fun i k => I.val.weight_nonneg i (unitRoundEquiv I k) }
  arrival := id

theorem toUnitRoundInstance_arrival (I : TemporalInstance n m T R) (k : Fin m) :
    (toUnitRoundInstance I).arrival k = k := rfl

theorem toUnitRoundInstance_isUnitRound (I : TemporalInstance n m T R) :
    (toUnitRoundInstance I).IsUnitRound := fun k => by
  have heq : (toUnitRoundInstance I).roundGoods k = {k} := by
    ext g
    simp [toUnitRoundInstance]
  rw [heq, Finset.card_singleton]

theorem toUnitRoundInstance_isStrongBinary {S : Type*} [Semiring S] [PartialOrder S]
    {I : TemporalInstance n m T S} (h : I.IsStrongBinary) :
    (toUnitRoundInstance I).IsStrongBinary :=
  ⟨fun i k => h.1 i (unitRoundEquiv I k), fun k => h.2 (unitRoundEquiv I k)⟩

theorem toUnitRoundInstance_isIdenticalValuation {I : TemporalInstance n m T R}
    (h : I.IsIdenticalValuation) :
    (toUnitRoundInstance I).IsIdenticalValuation :=
  fun k i j => h (unitRoundEquiv I k) i j

theorem toUnitRoundInstance_isBiValued {I : TemporalInstance n m T R} {a b : R}
    (h : I.IsBiValued a b) :
    (toUnitRoundInstance I).IsBiValued a b :=
  ⟨h.1, h.2.1, fun i k => h.2.2 i (unitRoundEquiv I k)⟩

/-- Maps an allocation `B` of `toUnitRoundInstance I` back to an allocation of `I`. -/
@[expose] def pullBackUnitRoundAlloc (I : TemporalInstance n m T R) (B : BundleAllocation n m) :
    BundleAllocation n m :=
  reindexAlloc (unitRoundEquiv I) B

theorem mem_pullBackUnitRoundAlloc_bundle (I : TemporalInstance n m T R) (B : BundleAllocation n m)
    (i : Fin n) (g : Fin m) :
    g ∈ (pullBackUnitRoundAlloc I B).bundle i ↔ (unitRoundEquiv I).symm g ∈ B.bundle i :=
  mem_reindexAlloc_bundle (unitRoundEquiv I) B i g

theorem isComplete_pullBackUnitRoundAlloc (I : TemporalInstance n m T R)
    {B : BundleAllocation n m} (hB : B.IsComplete) :
    (pullBackUnitRoundAlloc I B).IsComplete :=
  isComplete_reindexAlloc (unitRoundEquiv I) hB

theorem bundleVal_reindexAlloc (I : TemporalInstance n m T R) (B : BundleAllocation n m)
    (i : Fin n) :
    I.val.bundleVal i ((pullBackUnitRoundAlloc I B).bundle i) =
      (toUnitRoundInstance I).val.bundleVal i (B.bundle i) := by
  simp only [AdditiveValuation.bundleVal, pullBackUnitRoundAlloc, reindexAlloc,
    Finset.sum_map, Equiv.toEmbedding_apply, toUnitRoundInstance]

theorem bundleVal_map_unitRoundEquiv (I : TemporalInstance n m T R) (i : Fin n)
    (S : Finset (Fin m)) :
    I.val.bundleVal i (S.map (unitRoundEquiv I).toEmbedding) =
      (toUnitRoundInstance I).val.bundleVal i S := by
  simp only [AdditiveValuation.bundleVal, Finset.sum_map, Equiv.toEmbedding_apply,
    toUnitRoundInstance]

theorem prefixGoods_eq_empty_or_map (I : TemporalInstance n m T R) (t : Fin T) :
    I.prefixGoods t = ∅ ∨
      ∃ k : Fin m,
        I.prefixGoods t =
          ((toUnitRoundInstance I).prefixGoods k).map (unitRoundEquiv I).toEmbedding := by
  let S : Finset (Fin m) := Finset.univ.filter fun k => I.arrival (unitRoundEquiv I k) ≤ t
  rcases S.eq_empty_or_nonempty with hS | hSne
  · left
    ext g
    simp only [TemporalInstance.mem_prefixGoods, Finset.notMem_empty, iff_false]
    intro hle
    have hmem : (unitRoundEquiv I).symm g ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      exact hle
    rw [hS] at hmem
    exact Finset.notMem_empty _ hmem
  · right
    let k := S.max' hSne
    refine ⟨k, ?_⟩
    have hk_le : I.arrival (unitRoundEquiv I k) ≤ t := (Finset.mem_filter.1 (S.max'_mem hSne)).2
    ext g
    simp only [TemporalInstance.mem_prefixGoods, Finset.mem_map, Equiv.toEmbedding_apply,
      toUnitRoundInstance, id_eq]
    constructor
    · intro hg
      refine ⟨(unitRoundEquiv I).symm g, ?_, Equiv.apply_symm_apply _ g⟩
      exact Finset.le_max' S _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hg⟩)
    · rintro ⟨x, hxk, rfl⟩
      exact (arrival_unitRoundEquiv_mono I hxk).trans hk_le

theorem prefixAlloc_pullBack_eq_empty_or_reindex (I : TemporalInstance n m T R)
    (B : BundleAllocation n m) (t : Fin T) :
    I.prefixAlloc (pullBackUnitRoundAlloc I B) t = BundleAllocation.empty ∨
      ∃ k : Fin m,
        I.prefixAlloc (pullBackUnitRoundAlloc I B) t =
          reindexAlloc (unitRoundEquiv I) ((toUnitRoundInstance I).prefixAlloc B k) := by
  rcases prefixGoods_eq_empty_or_map I t with hemp | ⟨k, hmap⟩
  · left
    simp [TemporalInstance.prefixAlloc, hemp]
  · right
    refine ⟨k, ?_⟩
    ext i g
    simp only [TemporalInstance.prefixAlloc_bundle, Finset.mem_inter, pullBackUnitRoundAlloc,
      mem_reindexAlloc_bundle, hmap, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨hgB, x, hxk, hxg⟩
      have hx : x = (unitRoundEquiv I).symm g := (unitRoundEquiv I).injective (by simpa using hxg)
      exact ⟨hgB, hx ▸ hxk⟩
    · rintro ⟨hgB, hgk⟩
      exact ⟨hgB, (unitRoundEquiv I).symm g, hgk, Equiv.apply_symm_apply _ g⟩

/-- **Lemma 2 (`main.tex:186-188`)**, general temporal-fairness transfer: any fairness predicate
`P` that holds on the empty allocation and is invariant under good-relabeling transfers from the
single-item-per-round instance `toUnitRoundInstance I` back to `I`. -/
theorem exists_temporal_fair_of_unitRound (I : TemporalInstance n m T R)
    (P : ∀ {T' : ℕ}, TemporalInstance n m T' R → Fin T' → BundleAllocation n m → Prop)
    (hEmpty : ∀ t : Fin T, I.prefixGoods t = ∅ → P I t BundleAllocation.empty)
    (hTransfer : ∀ (t : Fin T) (k : Fin m) (B : BundleAllocation n m),
      I.prefixGoods t =
        ((toUnitRoundInstance I).prefixGoods k).map (unitRoundEquiv I).toEmbedding →
      P (toUnitRoundInstance I) k ((toUnitRoundInstance I).prefixAlloc B k) →
      P I t (reindexAlloc (unitRoundEquiv I) ((toUnitRoundInstance I).prefixAlloc B k)))
    (hUnit : ∃ B : BundleAllocation n m, B.IsComplete ∧
      ∀ k : Fin m,
        P (toUnitRoundInstance I) k ((toUnitRoundInstance I).prefixAlloc B k)) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧ ∀ t : Fin T, P I t (I.prefixAlloc A t) := by
  obtain ⟨B, hBcomp, hBfair⟩ := hUnit
  refine ⟨pullBackUnitRoundAlloc I B, isComplete_pullBackUnitRoundAlloc I hBcomp, fun t => ?_⟩
  rcases prefixGoods_eq_empty_or_map I t with hemp | ⟨k, hmap⟩
  · have hAempty : I.prefixAlloc (pullBackUnitRoundAlloc I B) t = BundleAllocation.empty := by
      simp [TemporalInstance.prefixAlloc, hemp]
    rw [hAempty]
    exact hEmpty t hemp
  · have hAeq : I.prefixAlloc (pullBackUnitRoundAlloc I B) t =
        reindexAlloc (unitRoundEquiv I) ((toUnitRoundInstance I).prefixAlloc B k) := by
      ext i g
      simp only [TemporalInstance.prefixAlloc_bundle, Finset.mem_inter, pullBackUnitRoundAlloc,
        mem_reindexAlloc_bundle, hmap, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hgB, x, hxk, hxg⟩
        have hx : x = (unitRoundEquiv I).symm g :=
          (unitRoundEquiv I).injective (by simpa using hxg)
        exact ⟨hgB, hx ▸ hxk⟩
      · rintro ⟨hgB, hgk⟩
        exact ⟨hgB, (unitRoundEquiv I).symm g, hgk, Equiv.apply_symm_apply _ g⟩
    rw [hAeq]
    exact hTransfer t k B hmap (hBfair k)

theorem isTEFX_pullBackUnitRoundAlloc {S : Type*} [AddCommMonoid S] [LinearOrder S]
    [IsOrderedAddMonoid S] (I : TemporalInstance n m T S) {B : BundleAllocation n m}
    (hB : (toUnitRoundInstance I).IsTEFX B) :
    I.IsTEFX (pullBackUnitRoundAlloc I B) := by
  intro t
  rcases prefixAlloc_pullBack_eq_empty_or_reindex I B t with hemp | ⟨k, hre⟩
  · rw [hemp]
    exact isEFX_empty I.val
  · rw [hre]
    intro i j g hg
    simp only [AdditiveValuation.toMonotoneValuation_val]
    have hg' : (unitRoundEquiv I).symm g ∈ ((toUnitRoundInstance I).prefixAlloc B k).bundle j :=
      (mem_reindexAlloc_bundle _ _ j g).1 hg
    have hsdiff :
        (reindexAlloc (unitRoundEquiv I)
          ((toUnitRoundInstance I).prefixAlloc B k)).bundle j \ {g} =
          (((toUnitRoundInstance I).prefixAlloc B k).bundle j \ {(unitRoundEquiv I).symm g}).map
            (unitRoundEquiv I).toEmbedding := by
      ext x
      simp only [Finset.mem_sdiff, mem_reindexAlloc_bundle, Finset.mem_singleton, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hx, hxg⟩
        exact ⟨(unitRoundEquiv I).symm x, ⟨hx, fun h => hxg ((unitRoundEquiv I).symm.injective h)⟩,
          Equiv.apply_symm_apply _ x⟩
      · rintro ⟨y, ⟨hy, hyne⟩, rfl⟩
        exact ⟨by simpa using hy, fun h => hyne (by simpa using congrArg (unitRoundEquiv I).symm h)⟩
    rw [hsdiff, bundleVal_map_unitRoundEquiv]
    have hbi : I.val.bundleVal i
        ((reindexAlloc (unitRoundEquiv I) ((toUnitRoundInstance I).prefixAlloc B k)).bundle i) =
        (toUnitRoundInstance I).val.bundleVal i
          (((toUnitRoundInstance I).prefixAlloc B k).bundle i) :=
      bundleVal_map_unitRoundEquiv I i _
    rw [hbi]
    exact hB k i j ((unitRoundEquiv I).symm g) hg'

/-- **Lemma 2 (`main.tex:186-188`)** instantiated for TEFX. -/
theorem exists_tefx_of_unitRound {S : Type*} [AddCommMonoid S] [LinearOrder S]
    [IsOrderedAddMonoid S] (I : TemporalInstance n m T S)
    (h : ∃ B : BundleAllocation n m, B.IsComplete ∧ (toUnitRoundInstance I).IsTEFX B) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧ I.IsTEFX A := by
  obtain ⟨B, hcomp, hTEFX⟩ := h
  exact ⟨pullBackUnitRoundAlloc I B, isComplete_pullBackUnitRoundAlloc I hcomp,
    isTEFX_pullBackUnitRoundAlloc I hTEFX⟩

theorem isAlphaTEFX_pullBackUnitRoundAlloc {S : Type*} [Semiring S] [LinearOrder S]
    (I : TemporalInstance n m T S) {α : S} {B : BundleAllocation n m}
    (hB : (toUnitRoundInstance I).IsAlphaTEFX α B) :
    I.IsAlphaTEFX α (pullBackUnitRoundAlloc I B) := by
  intro t
  rcases prefixAlloc_pullBack_eq_empty_or_reindex I B t with hemp | ⟨k, hre⟩
  · rw [hemp]
    exact isAlphaEFX_empty I.val α
  · rw [hre]
    intro i j g hg
    have hg' : (unitRoundEquiv I).symm g ∈ ((toUnitRoundInstance I).prefixAlloc B k).bundle j :=
      (mem_reindexAlloc_bundle _ _ j g).1 hg
    have hsdiff :
        (reindexAlloc (unitRoundEquiv I)
          ((toUnitRoundInstance I).prefixAlloc B k)).bundle j \ {g} =
          (((toUnitRoundInstance I).prefixAlloc B k).bundle j \ {(unitRoundEquiv I).symm g}).map
            (unitRoundEquiv I).toEmbedding := by
      ext x
      simp only [Finset.mem_sdiff, mem_reindexAlloc_bundle, Finset.mem_singleton, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hx, hxg⟩
        exact ⟨(unitRoundEquiv I).symm x, ⟨hx, fun h => hxg ((unitRoundEquiv I).symm.injective h)⟩,
          Equiv.apply_symm_apply _ x⟩
      · rintro ⟨y, ⟨hy, hyne⟩, rfl⟩
        exact ⟨by simpa using hy, fun h => hyne (by simpa using congrArg (unitRoundEquiv I).symm h)⟩
    rw [hsdiff, bundleVal_map_unitRoundEquiv]
    have hbi : I.val.bundleVal i
        ((reindexAlloc (unitRoundEquiv I) ((toUnitRoundInstance I).prefixAlloc B k)).bundle i) =
        (toUnitRoundInstance I).val.bundleVal i
          (((toUnitRoundInstance I).prefixAlloc B k).bundle i) :=
      bundleVal_map_unitRoundEquiv I i _
    rw [hbi]
    exact hB k i j ((unitRoundEquiv I).symm g) hg'

/-- **Lemma 2 (`main.tex:186-188`)** instantiated for `α`-TEFX. -/
theorem exists_alphaTEFX_of_unitRound {S : Type*} [Semiring S] [LinearOrder S]
    (I : TemporalInstance n m T S) (α : S)
    (h : ∃ B : BundleAllocation n m, B.IsComplete ∧ (toUnitRoundInstance I).IsAlphaTEFX α B) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧ I.IsAlphaTEFX α A := by
  obtain ⟨B, hcomp, hTEFX⟩ := h
  exact ⟨pullBackUnitRoundAlloc I B, isComplete_pullBackUnitRoundAlloc I hcomp,
    isAlphaTEFX_pullBackUnitRoundAlloc I hTEFX⟩

theorem isTMMS_pullBackUnitRoundAlloc {S : Type*} [AddCommMonoid S] [LinearOrder S]
    (I : TemporalInstance n m T S) (hn : 0 < n)
    {B : BundleAllocation n m} (hB : (toUnitRoundInstance I).IsTMMS hn B) :
    I.IsTMMS hn (pullBackUnitRoundAlloc I B) := by
  intro t
  rcases prefixGoods_eq_empty_or_map I t with hemp | ⟨k, hmap⟩
  · have hAempty : I.prefixAlloc (pullBackUnitRoundAlloc I B) t = BundleAllocation.empty := by
      simp [TemporalInstance.prefixAlloc, hemp]
    rw [hemp, hAempty]
    exact isMMSOn_empty I.val hn
  · have hAeq : I.prefixAlloc (pullBackUnitRoundAlloc I B) t =
        reindexAlloc (unitRoundEquiv I) ((toUnitRoundInstance I).prefixAlloc B k) := by
      ext i g
      simp only [TemporalInstance.prefixAlloc_bundle, Finset.mem_inter, pullBackUnitRoundAlloc,
        mem_reindexAlloc_bundle, hmap, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hgB, x, hxk, hxg⟩
        have hx : x = (unitRoundEquiv I).symm g :=
          (unitRoundEquiv I).injective (by simpa using hxg)
        exact ⟨hgB, hx ▸ hxk⟩
      · rintro ⟨hgB, hgk⟩
        exact ⟨hgB, (unitRoundEquiv I).symm g, hgk, Equiv.apply_symm_apply _ g⟩
    rw [hAeq]
    intro i
    rw [maximinShare_le_iff]
    intro C hC
    let C' : BundleAllocation n m := reindexAlloc (unitRoundEquiv I).symm C
    have hC' : C'.allocatedGoods = (toUnitRoundInstance I).prefixGoods k := by
      ext x
      simp only [C', BundleAllocation.mem_allocatedGoods, mem_reindexAlloc_bundle,
        Equiv.symm_symm]
      have hx : unitRoundEquiv I x ∈ C.allocatedGoods ↔ unitRoundEquiv I x ∈ I.prefixGoods t := by
        rw [hC]
      rw [hmap, Finset.mem_map] at hx
      simp only [Equiv.toEmbedding_apply, BundleAllocation.mem_allocatedGoods] at hx
      rw [hx]
      exact ⟨fun ⟨y, hy, hyx⟩ => (unitRoundEquiv I).injective hyx ▸ hy,
        fun hx' => ⟨x, hx', rfl⟩⟩
    have hBi := (maximinShare_le_iff (toUnitRoundInstance I).val hn i
      ((toUnitRoundInstance I).prefixGoods k) _).1 (hB k i) C' hC'
    obtain ⟨j, hj⟩ := hBi
    refine ⟨j, ?_⟩
    have hvalC : I.val.bundleVal i (C.bundle j) =
        (toUnitRoundInstance I).val.bundleVal i (C'.bundle j) := by
      have hCmap : C.bundle j = (C'.bundle j).map (unitRoundEquiv I).toEmbedding := by
        ext g
        simp [C']
      rw [hCmap, bundleVal_map_unitRoundEquiv]
    have hvalB : I.val.bundleVal i
        ((reindexAlloc (unitRoundEquiv I) ((toUnitRoundInstance I).prefixAlloc B k)).bundle i) =
        (toUnitRoundInstance I).val.bundleVal i
          (((toUnitRoundInstance I).prefixAlloc B k).bundle i) :=
      bundleVal_map_unitRoundEquiv I i _
    rw [hvalC, hvalB]
    exact hj

/-- **Lemma 2 (`main.tex:186-188`)** instantiated for TMMS. -/
theorem exists_tmms_of_unitRound {S : Type*} [AddCommMonoid S] [LinearOrder S]
    (I : TemporalInstance n m T S) (hn : 0 < n)
    (h : ∃ B : BundleAllocation n m, B.IsComplete ∧ (toUnitRoundInstance I).IsTMMS hn B) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧ I.IsTMMS hn A := by
  obtain ⟨B, hcomp, hTMMS⟩ := h
  exact ⟨pullBackUnitRoundAlloc I B, isComplete_pullBackUnitRoundAlloc I hcomp,
    isTMMS_pullBackUnitRoundAlloc I hn hTMMS⟩

end Lemma2

end Papers.arxiv_2607_17224
