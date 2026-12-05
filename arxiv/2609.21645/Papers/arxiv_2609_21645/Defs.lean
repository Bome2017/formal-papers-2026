module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirban Banerjee, Abisek Dewan, Rajiv
   Mishra, "Even-Intersecting Families of Permutations", arXiv:2609.21645,
   https://arxiv.org/abs/2609.21645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import Mathlib.Data.Nat.Factorial.BigOperators
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.Partitions

/-!
# Core Definitions for Even-Intersecting Families of Permutations

Foundational definitions and API lemmas for *Even-Intersecting Families of Permutations*
(`arXiv:2609.21645`), covering:
- agreement intersections `permInter`, even-intersecting families `IsEvenIntersecting`,
  extremal counts `maxEvenIntersecting` ($M(n)$), odd-fixed-point permutations `oddFixedPermSet`
  ($O_n$), the Cayley graph `oddFixedCayleyGraph` ($\Gamma = \mathrm{Cay}(S_n, O_n)$), and
  odd-fixed-point partitions `oddFixedPartitions` ($\mathcal{O}_n$);
- partition first row `firstRowLen` ($\ell$), tail sum `tailSum` ($d = n - \ell$), tail
  partition `tailPartition` ($\overline{\lambda} \vdash d$), truncated exponential `truncExp`
  ($E_m(t)$), fixed-point transform `fixedPointTransform` ($\Phi_\lambda(t)$), series
  coefficients `phiSeriesCoeff` ($A_{\lambda,j}$), and scaling parameters `scaleX`, `scaleY`;
- Cameron--Deza--Frankl character sum `cdfCharSum` ($S(n)$).

## Main declarations

* `Papers.arxiv_2609_21645.permInter`, `Papers.arxiv_2609_21645.IsEvenIntersecting`,
  `Papers.arxiv_2609_21645.maxEvenIntersecting`.
* `Papers.arxiv_2609_21645.oddFixedPermSet`, `Papers.arxiv_2609_21645.oddFixedCayleyGraph`,
  `Papers.arxiv_2609_21645.oddFixedPartitions`.
* `Papers.arxiv_2609_21645.firstRowLen`, `Papers.arxiv_2609_21645.tailSum`,
  `Papers.arxiv_2609_21645.tailPartition`, `Papers.arxiv_2609_21645.truncExp`,
  `Papers.arxiv_2609_21645.truncExpPoly`, `Papers.arxiv_2609_21645.fixedPointTransform`,
  `Papers.arxiv_2609_21645.phiSeriesCoeff`, `Papers.arxiv_2609_21645.scaleX`,
  `Papers.arxiv_2609_21645.scaleY`, `Papers.arxiv_2609_21645.cdfCharSum`.
-/

public section

namespace Papers.arxiv_2609_21645

open Finset Equiv TauCeti

/-! ### Section 1: Even-Intersecting Families and the Odd-Fixed-Point Cayley Graph -/

section EvenIntersecting

/-- The agreement intersection `σ ∩ π = {i : Fin n | σ i = π i}` of two permutations in
`S_n`. -/
def permInter {n : ℕ} (σ π : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ σ i = π i

/-- Definitional unfolding of `permInter`. -/
theorem permInter_def {n : ℕ} (σ π : Perm (Fin n)) :
    permInter σ π = Finset.univ.filter fun i ↦ σ i = π i := (rfl)

@[simp, grind =]
theorem mem_permInter_iff {n : ℕ} {σ π : Perm (Fin n)} {i : Fin n} :
    i ∈ permInter σ π ↔ σ i = π i := by
  simp [permInter_def]

/-- The cardinality of `σ ∩ π` equals `|Fix(σ * π⁻¹)|`. -/
theorem card_permInter_eq_card_fixedPoints_mul_inv {n : ℕ} (σ π : Perm (Fin n)) :
    #(permInter σ π) = Fintype.card (Function.fixedPoints (σ * π⁻¹)) := by
  classical
  rw [← Fintype.card_coe (permInter σ π)]
  refine Fintype.card_congr
    { toFun := fun i ↦ ⟨π i.1, by
        have hi := mem_permInter_iff.mp i.2
        rw [Function.mem_fixedPoints_iff, Perm.mul_apply]
        simp [hi]⟩
      invFun := fun j ↦ ⟨π⁻¹ j.1, by
        have hj := j.2
        rw [Function.mem_fixedPoints_iff, Perm.mul_apply] at hj
        exact mem_permInter_iff.mpr (by simpa using hj)⟩
      left_inv := fun i ↦ Subtype.ext (by simp)
      right_inv := fun j ↦ Subtype.ext (by simp) }

/-- `|Fix(σ⁻¹)| = |Fix(σ)|` for any permutation `σ : Equiv.Perm α`. -/
theorem card_fixedPoints_inv {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    Fintype.card (Function.fixedPoints (σ⁻¹ : Perm α)) =
      Fintype.card (Function.fixedPoints σ) := by
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1, by
        have hx := x.2
        rw [Function.mem_fixedPoints_iff] at hx ⊢
        exact (Perm.inv_eq_iff_eq.mp hx).symm⟩
      invFun := fun x ↦ ⟨x.1, by
        have hx := x.2
        rw [Function.mem_fixedPoints_iff] at hx ⊢
        exact Perm.inv_eq_iff_eq.mpr hx.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Conjugation preserves the number of fixed points: `|Fix(τ * σ * τ⁻¹)| = |Fix(σ)|`. -/
theorem card_fixedPoints_conj {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Perm α) :
    Fintype.card (Function.fixedPoints ((τ * σ * τ⁻¹ : Perm α))) =
      Fintype.card (Function.fixedPoints σ) := by
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨τ⁻¹ x.1, by
        have hx := x.2
        rw [Function.mem_fixedPoints_iff] at hx ⊢
        simpa [Perm.mul_apply] using congrArg (fun a ↦ τ⁻¹ a) hx⟩
      invFun := fun x ↦ ⟨τ x.1, by
        have hx := x.2
        rw [Function.mem_fixedPoints_iff] at hx ⊢
        simp [Perm.mul_apply, hx]⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp) }

/-- The cardinality of `σ ∩ π` also equals `|Fix(σ⁻¹ * π)|`. -/
theorem card_permInter_eq_card_fixedPoints_inv_mul {n : ℕ} (σ π : Perm (Fin n)) :
    #(permInter σ π) = Fintype.card (Function.fixedPoints (σ⁻¹ * π)) := by
  have h1 : σ * π⁻¹ = σ * (σ⁻¹ * π)⁻¹ * σ⁻¹ := by group
  rw [card_permInter_eq_card_fixedPoints_mul_inv, h1, card_fixedPoints_conj,
    card_fixedPoints_inv]

/-- Symmetry of agreement intersection size. -/
theorem card_permInter_comm {n : ℕ} (σ π : Perm (Fin n)) :
    #(permInter σ π) = #(permInter π σ) := by
  simp only [permInter_def, eq_comm]

/-- A family `F ⊆ S_n` is **even-intersecting** if every pair of distinct permutations in `F`
agrees in an even number of positions. -/
def IsEvenIntersecting {n : ℕ} (F : Finset (Perm (Fin n))) : Prop :=
  ∀ σ ∈ F, ∀ τ ∈ F, σ ≠ τ → Even #(permInter σ τ)

/-- Definitional unfolding of `IsEvenIntersecting`. -/
theorem isEvenIntersecting_def {n : ℕ} (F : Finset (Perm (Fin n))) :
    IsEvenIntersecting F = ∀ σ ∈ F, ∀ τ ∈ F, σ ≠ τ → Even #(permInter σ τ) := (rfl)

@[simp, grind =]
theorem isEvenIntersecting_iff {n : ℕ} {F : Finset (Perm (Fin n))} :
    IsEvenIntersecting F ↔ ∀ σ ∈ F, ∀ τ ∈ F, σ ≠ τ → Even #(permInter σ τ) := Iff.rfl

/-- Characterization of `IsEvenIntersecting` via fixed points of `σ * τ⁻¹`. -/
theorem isEvenIntersecting_iff_fixedPoints_mul_inv {n : ℕ} {F : Finset (Perm (Fin n))} :
    IsEvenIntersecting F ↔
      ∀ σ ∈ F, ∀ τ ∈ F, σ ≠ τ → Even (Fintype.card (Function.fixedPoints (σ * τ⁻¹))) := by
  simp only [isEvenIntersecting_iff, card_permInter_eq_card_fixedPoints_mul_inv]

theorem IsEvenIntersecting.subset {n : ℕ} {F₁ F₂ : Finset (Perm (Fin n))}
    (hsub : F₁ ⊆ F₂) (h : IsEvenIntersecting F₂) : IsEvenIntersecting F₁ :=
  fun σ hσ τ hτ hne ↦ h σ (hsub hσ) τ (hsub hτ) hne

theorem isEvenIntersecting_empty (n : ℕ) : IsEvenIntersecting (∅ : Finset (Perm (Fin n))) :=
  fun _ h ↦ (Finset.notMem_empty _ h).elim

theorem isEvenIntersecting_singleton {n : ℕ} (σ : Perm (Fin n)) :
    IsEvenIntersecting ({σ} : Finset (Perm (Fin n))) := by
  intro a ha b hb hab
  simp only [Finset.mem_singleton] at ha hb
  exact (hab (ha.trans hb.symm)).elim

/-- `M(n)`: the maximum cardinality of an even-intersecting family in `S_n`. -/
noncomputable def maxEvenIntersecting (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ F : Finset (Perm (Fin n)), IsEvenIntersecting F ∧ #F = k}

/-- Definitional unfolding of `maxEvenIntersecting`. -/
theorem maxEvenIntersecting_def (n : ℕ) :
    maxEvenIntersecting n =
      sSup {k : ℕ | ∃ F : Finset (Perm (Fin n)), IsEvenIntersecting F ∧ #F = k} := (rfl)

private theorem bddAbove_evenIntersecting_cards (n : ℕ) :
    BddAbove {k : ℕ | ∃ F : Finset (Perm (Fin n)), IsEvenIntersecting F ∧ #F = k} :=
  ⟨Fintype.card (Perm (Fin n)), by
    rintro k ⟨F, _, rfl⟩
    exact Finset.card_le_univ F⟩

/-- Every even-intersecting family in `S_n` has size at most `M(n)`. -/
theorem card_le_maxEvenIntersecting_of_isEvenIntersecting {n : ℕ}
    {F : Finset (Perm (Fin n))} (hF : IsEvenIntersecting F) :
    #F ≤ maxEvenIntersecting n :=
  le_csSup (bddAbove_evenIntersecting_cards n) ⟨F, hF, rfl⟩

/-- There exists an even-intersecting family in `S_n` attaining `M(n)`. -/
theorem exists_isEvenIntersecting_card_eq_maxEvenIntersecting (n : ℕ) :
    ∃ F : Finset (Perm (Fin n)), IsEvenIntersecting F ∧ #F = maxEvenIntersecting n := by
  have hne : {k : ℕ | ∃ F : Finset (Perm (Fin n)), IsEvenIntersecting F ∧ #F = k}.Nonempty :=
    ⟨0, ∅, isEvenIntersecting_empty n, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_evenIntersecting_cards n)

theorem maxEvenIntersecting_pos (n : ℕ) : 0 < maxEvenIntersecting n := by
  have h : #({(1 : Perm (Fin n))} : Finset (Perm (Fin n))) ≤ maxEvenIntersecting n :=
    card_le_maxEvenIntersecting_of_isEvenIntersecting (isEvenIntersecting_singleton 1)
  rw [Finset.card_singleton] at h
  exact h

/-- `O_n = {σ ∈ S_n : |Fix(σ)| is odd}`. -/
def oddFixedPermSet (n : ℕ) : Set (Perm (Fin n)) :=
  {σ : Perm (Fin n) | Odd (Fintype.card (Function.fixedPoints σ))}

/-- Definitional unfolding of `oddFixedPermSet`. -/
theorem oddFixedPermSet_def (n : ℕ) :
    oddFixedPermSet n = {σ : Perm (Fin n) | Odd (Fintype.card (Function.fixedPoints σ))} :=
  (rfl)

@[simp, grind =]
theorem mem_oddFixedPermSet_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ oddFixedPermSet n ↔ Odd (Fintype.card (Function.fixedPoints σ)) := Iff.rfl

theorem inv_mem_oddFixedPermSet_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ⁻¹ ∈ oddFixedPermSet n ↔ σ ∈ oddFixedPermSet n := by
  rw [mem_oddFixedPermSet_iff, mem_oddFixedPermSet_iff, card_fixedPoints_inv]

theorem conj_mem_oddFixedPermSet_iff {n : ℕ} (τ σ : Perm (Fin n)) :
    τ * σ * τ⁻¹ ∈ oddFixedPermSet n ↔ σ ∈ oddFixedPermSet n := by
  rw [mem_oddFixedPermSet_iff, mem_oddFixedPermSet_iff, card_fixedPoints_conj]

theorem one_notMem_oddFixedPermSet_of_even {n : ℕ} (hn : Even n) :
    (1 : Perm (Fin n)) ∉ oddFixedPermSet n := by
  rw [mem_oddFixedPermSet_iff]
  have hcard : Fintype.card (Function.fixedPoints (1 : Perm (Fin n))) = n := by
    calc Fintype.card (Function.fixedPoints (1 : Perm (Fin n)))
        = Fintype.card (Fin n) := Fintype.card_congr
          { toFun := fun x ↦ x.1
            invFun := fun i ↦ ⟨i, by simp⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      _ = n := Fintype.card_fin n
  rw [hcard, Nat.not_odd_iff_even]
  exact hn

/-- The normal Cayley graph `Γ = Cay(S_n, O_n)` generated by permutations with an odd number of
fixed points. -/
def oddFixedCayleyGraph (n : ℕ) : SimpleGraph (Perm (Fin n)) :=
  SimpleGraph.mulCayley (oddFixedPermSet n)

/-- Definitional unfolding of `oddFixedCayleyGraph`. -/
theorem oddFixedCayleyGraph_def (n : ℕ) :
    oddFixedCayleyGraph n = SimpleGraph.mulCayley (oddFixedPermSet n) := (rfl)

/-- For even `n`, two permutations are adjacent in `Γ = Cay(S_n, O_n)` iff they agree in an odd
number of positions. -/
theorem oddFixedCayleyGraph_adj_iff {n : ℕ} (hn : Even n) (σ τ : Perm (Fin n)) :
    (oddFixedCayleyGraph n).Adj σ τ ↔ Odd #(permInter σ τ) := by
  rw [oddFixedCayleyGraph_def, SimpleGraph.mulCayley_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rw [card_permInter_eq_card_fixedPoints_inv_mul]
      exact mem_oddFixedPermSet_iff.mp h
    · rw [card_permInter_comm, card_permInter_eq_card_fixedPoints_inv_mul]
      exact mem_oddFixedPermSet_iff.mp h
  · intro hodd
    have hne : σ ≠ τ := by
      rintro rfl
      have hall : #(permInter σ σ) = n := by
        simp [permInter_def]
      rw [hall] at hodd
      exact Nat.not_odd_iff_even.mpr hn hodd
    refine ⟨hne, Or.inl ?_⟩
    rw [mem_oddFixedPermSet_iff, ← card_permInter_eq_card_fixedPoints_inv_mul]
    exact hodd

/-- For even `n`, `F ⊆ S_n` is even-intersecting iff it is an independent set in
`Γ = Cay(S_n, O_n)`. -/
theorem isEvenIntersecting_iff_isIndepSet {n : ℕ} (hn : Even n) (F : Finset (Perm (Fin n))) :
    IsEvenIntersecting F ↔ (oddFixedCayleyGraph n).IsIndepSet (F : Set (Perm (Fin n))) := by
  rw [isEvenIntersecting_iff, SimpleGraph.isIndepSet_iff]
  refine ⟨fun h σ hσ τ hτ hne ↦ ?_, fun h σ hσ τ hτ hne ↦ ?_⟩
  · change ¬ (oddFixedCayleyGraph n).Adj σ τ
    rw [oddFixedCayleyGraph_adj_iff hn, Nat.not_odd_iff_even]
    exact h σ hσ τ hτ hne
  · have hadj : ¬ (oddFixedCayleyGraph n).Adj σ τ := h hσ hτ hne
    rwa [oddFixedCayleyGraph_adj_iff hn, Nat.not_odd_iff_even] at hadj

/-- For even `n`, `M(n) = α(Cay(S_n, O_n))`. -/
theorem maxEvenIntersecting_eq_indepNum {n : ℕ} (hn : Even n) :
    maxEvenIntersecting n = (oddFixedCayleyGraph n).indepNum := by
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hF, hcard⟩ := exists_isEvenIntersecting_card_eq_maxEvenIntersecting n
    rw [← hcard]
    exact ((isEvenIntersecting_iff_isIndepSet hn F).mp hF).card_le_indepNum
  · obtain ⟨I, hI⟩ := (oddFixedCayleyGraph n).exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    exact card_le_maxEvenIntersecting_of_isEvenIntersecting
      ((isEvenIntersecting_iff_isIndepSet hn I).mpr hI.isIndepSet)

/-- `𝒪_n = {ρ ⊢ n : m_1(ρ) is odd}`: partitions of `n` having an odd number of parts of size `1`.
-/
def oddFixedPartitions (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun ρ : n.Partition ↦ Odd (partMultiplicity ρ 1)

/-- Definitional unfolding of `oddFixedPartitions`. -/
theorem oddFixedPartitions_def (n : ℕ) :
    oddFixedPartitions n =
      Finset.univ.filter fun ρ : n.Partition ↦ Odd (partMultiplicity ρ 1) := (rfl)

@[simp, grind =]
theorem mem_oddFixedPartitions_iff {n : ℕ} {ρ : n.Partition} :
    ρ ∈ oddFixedPartitions n ↔ Odd (partMultiplicity ρ 1) := by
  simp [oddFixedPartitions_def]

/-- `m_1(σ.partition) = |Fix(σ)|` for any permutation `σ : Perm (Fin n)`. -/
theorem partMultiplicity_one_partition_eq_card_fixedPoints {n : ℕ} (σ : Perm (Fin n)) :
    partMultiplicity σ.partition 1 = Fintype.card (Function.fixedPoints σ) := by
  classical
  rw [partMultiplicity_eq_count, Perm.parts_partition, Multiset.count_add,
    Multiset.count_replicate, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    Multiset.count_eq_zero.mpr (fun h ↦ by have := Perm.two_le_of_mem_cycleType h; omega),
    zero_add, Fintype.card_fin]
  have hcard : #(σ.supportᶜ) = n - #σ.support := by
    rw [Finset.card_compl, Fintype.card_fin]
  rw [← hcard, ← Fintype.card_coe (σ.supportᶜ)]
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1, by
        have hx := Finset.mem_compl.mp x.2
        rw [Function.mem_fixedPoints_iff]
        simpa [Perm.mem_support] using hx⟩
      invFun := fun x ↦ ⟨x.1, by
        have hx := x.2
        rw [Function.mem_fixedPoints_iff] at hx
        simpa [Finset.mem_compl, Perm.mem_support] using hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `m_1` of the partition indexing the conjugacy class of `σ` equals `|Fix(σ)|`. -/
theorem partMultiplicity_one_partitionEquivConjClasses_symm {n : ℕ} (σ : Perm (Fin n)) :
    partMultiplicity ((partitionEquivConjClasses n).symm (ConjClasses.mk σ)) 1 =
      Fintype.card (Function.fixedPoints σ) := by
  rw [partMultiplicity_eq_count, parts_partitionEquivConjClasses_symm_mk,
    ← partMultiplicity_eq_count, partMultiplicity_one_partition_eq_card_fixedPoints]

theorem mem_oddFixedPermSet_iff_mem_oddFixedPartitions {n : ℕ} (σ : Perm (Fin n)) :
    σ ∈ oddFixedPermSet n ↔
      (partitionEquivConjClasses n).symm (ConjClasses.mk σ) ∈ oddFixedPartitions n := by
  rw [mem_oddFixedPermSet_iff, mem_oddFixedPartitions_iff,
    partMultiplicity_one_partitionEquivConjClasses_symm]

/-- For `n ≥ 2`, the hook partition `(n - 1, 1) ⊢ n` (`TauCeti.Nat.Partition.singletonSecondRow`).
-/
def hookTwoPartition (n : ℕ) (hn : 2 ≤ n) : n.Partition :=
  Equiv.cast (congrArg Nat.Partition (Nat.sub_add_cancel hn))
    (TauCeti.Nat.Partition.singletonSecondRow (n - 2))

theorem hookTwoPartition_parts (n : ℕ) (hn : 2 ≤ n) :
    (hookTwoPartition n hn).parts = {n - 1, 1} := by
  rw [hookTwoPartition, parts_equivCast (Nat.sub_add_cancel hn),
    TauCeti.Nat.Partition.singletonSecondRow_parts, show n - 2 + 1 = n - 1 by omega]

theorem hookTwoPartition_mem_oddFixedPartitions {n : ℕ} (hn : 3 ≤ n) :
    hookTwoPartition n (by omega) ∈ oddFixedPartitions n := by
  rw [mem_oddFixedPartitions_iff, partMultiplicity_eq_count, hookTwoPartition_parts n (by omega)]
  have hne : n - 1 ≠ 1 := by omega
  have hc : ({n - 1, 1} : Multiset ℕ).count 1 = 1 := by
    rw [Multiset.insert_eq_cons, Multiset.count_cons_of_ne hne.symm, Multiset.count_singleton_self]
  rw [hc]
  exact odd_one

theorem oddFixedPartitions_nonempty_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (oddFixedPartitions n).Nonempty :=
  ⟨hookTwoPartition n (by omega), hookTwoPartition_mem_oddFixedPartitions hn⟩

theorem notMem_oddFixedPartitions_indiscrete_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Nat.Partition.indiscrete n ∉ oddFixedPartitions n := by
  rw [mem_oddFixedPartitions_iff, partMultiplicity_eq_count,
    Nat.Partition.indiscrete_parts (by omega : n ≠ 0), Multiset.count_singleton]
  simp [show (1 : ℕ) ≠ n by omega]

end EvenIntersecting

/-! ### Section 3.1: Partition Tail, Truncated Exponential, and Fixed-Point Transform -/

section FixedPointDefs

/-- `ℓ := λ_1`, the length of the first row of `λ ⊢ n`. -/
def firstRowLen {n : ℕ} (μ : n.Partition) : ℕ :=
  (YoungDiagram.ofPartition μ).rowLen 0

/-- Definitional unfolding of `firstRowLen`. -/
theorem firstRowLen_def {n : ℕ} (μ : n.Partition) :
    firstRowLen μ = (YoungDiagram.ofPartition μ).rowLen 0 := (rfl)

theorem firstRowLen_eq_headD {n : ℕ} (μ : n.Partition) :
    firstRowLen μ = (μ.parts.sort (· ≥ ·)).getD 0 0 :=
  YoungDiagram.rowLen_ofPartition μ 0

theorem firstRowLen_le {n : ℕ} (μ : n.Partition) : firstRowLen μ ≤ n := by
  have h := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition μ) (N := n + 1)
    (by rw [YoungDiagram.colLen_zero_ofPartition]; exact μ.card_parts_le.trans (Nat.le_succ n))
  rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ', ← firstRowLen_def] at h
  omega

theorem firstRowLen_pos {n : ℕ} (hn : 0 < n) (μ : n.Partition) : 0 < firstRowLen μ := by
  rw [firstRowLen_eq_headD]
  have hne : μ.parts ≠ 0 := by
    intro h0
    have := μ.parts_sum
    rw [h0, Multiset.sum_zero] at this
    omega
  have hlen : 0 < (μ.parts.sort (· ≥ ·)).length := by
    rw [Multiset.length_sort]
    exact Multiset.card_pos.mpr hne
  rw [List.getD_eq_getElem _ _ hlen]
  exact μ.parts_pos ((Multiset.mem_sort _).mp (List.getElem_mem hlen))

@[simp]
theorem firstRowLen_indiscrete (n : ℕ) : firstRowLen (Nat.Partition.indiscrete n) = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [firstRowLen_def]
  · rw [firstRowLen_eq_headD, Nat.Partition.indiscrete_parts hn, Multiset.sort_singleton]
    rfl

theorem firstRowLen_mem_parts {n : ℕ} (hn : 0 < n) (μ : n.Partition) :
    firstRowLen μ ∈ μ.parts := by
  rw [firstRowLen_eq_headD]
  have hne : μ.parts ≠ 0 := by
    intro h0
    have := μ.parts_sum
    rw [h0, Multiset.sum_zero] at this
    omega
  have hlen : 0 < (μ.parts.sort (· ≥ ·)).length := by
    rw [Multiset.length_sort]
    exact Multiset.card_pos.mpr hne
  rw [List.getD_eq_getElem _ _ hlen]
  exact (Multiset.mem_sort _).mp (List.getElem_mem hlen)

/-- `d := n - ℓ`, the sum of parts below the first row of `λ ⊢ n`. -/
def tailSum {n : ℕ} (μ : n.Partition) : ℕ := n - firstRowLen μ

/-- Definitional unfolding of `tailSum`. -/
theorem tailSum_def {n : ℕ} (μ : n.Partition) : tailSum μ = n - firstRowLen μ := (rfl)

theorem firstRowLen_add_tailSum {n : ℕ} (μ : n.Partition) :
    firstRowLen μ + tailSum μ = n :=
  Nat.add_sub_of_le (firstRowLen_le μ)

@[simp]
theorem tailSum_indiscrete (n : ℕ) : tailSum (Nat.Partition.indiscrete n) = 0 := by
  simp [tailSum_def]

theorem tailSum_pos_of_ne_indiscrete {n : ℕ} {μ : n.Partition}
    (hμ : μ ≠ Nat.Partition.indiscrete n) : 0 < tailSum μ := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact (hμ (Subsingleton.elim _ _)).elim
  · have hlt : firstRowLen μ < n := by
      refine lt_of_le_of_ne (firstRowLen_le μ) fun heq ↦ hμ ?_
      ext1
      have hmem := firstRowLen_mem_parts (Nat.pos_of_ne_zero hn) μ
      rw [heq] at hmem
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmem
      have hsum := μ.parts_sum
      rw [hs, Multiset.sum_cons] at hsum
      have hs0 : s = 0 := by
        by_contra hsne
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hsne
        have hxpos := μ.parts_pos (hs ▸ Multiset.mem_cons_of_mem hx)
        have hxle : x ≤ s.sum := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hx
        omega
      rw [hs, hs0, Multiset.cons_zero, Nat.Partition.indiscrete_parts hn]
    rw [tailSum_def]
    omega

/-- `overline(λ) := (λ_2, ..., λ_r) ⊢ d`, obtained by removing the first part `λ_1` from `λ`. -/
def tailPartition {n : ℕ} (μ : n.Partition) : (tailSum μ).Partition where
  parts := μ.parts.erase (firstRowLen μ)
  parts_pos {k hk} := μ.parts_pos (Multiset.mem_of_mem_erase hk)
  parts_sum := by
    rcases eq_or_ne n 0 with rfl | hn
    · have hp : μ.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
        have hpos := μ.parts_pos hx
        have hle : x ≤ μ.parts.sum := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hx
        rw [μ.parts_sum] at hle
        omega
      rw [tailSum_def, hp]
      simp
    · have hmem := firstRowLen_mem_parts (Nat.pos_of_ne_zero hn) μ
      have hsum := congrArg Multiset.sum (Multiset.cons_erase hmem)
      rw [Multiset.sum_cons, μ.parts_sum] at hsum
      rw [tailSum_def]
      omega

theorem tailPartition_parts {n : ℕ} (μ : n.Partition) :
    (tailPartition μ).parts = μ.parts.erase (firstRowLen μ) := (rfl)

/-- The sorted parts of `tailPartition μ` are the tail of the descending sorted parts of `μ`. -/
theorem sort_parts_tailPartition {n : ℕ} (μ : n.Partition) :
    (tailPartition μ).parts.sort (· ≥ ·) = (μ.parts.sort (· ≥ ·)).tail := by
  rw [tailPartition_parts]
  rcases eq_or_ne n 0 with rfl | hn
  · have hp : μ.parts = 0 := Subsingleton.elim μ (.indiscrete 0) ▸ rfl
    rw [hp]
    simp
  · have hmem := firstRowLen_mem_parts (Nat.pos_of_ne_zero hn) μ
    have hsort : μ.parts.sort (· ≥ ·) = firstRowLen μ :: (μ.parts.sort (· ≥ ·)).tail := by
      have hne : μ.parts.sort (· ≥ ·) ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [Multiset.length_sort, List.length_nil] at this
        have hpos : 0 < μ.parts.card := Multiset.card_pos.mpr (by
          intro h0'; rw [h0'] at hmem; exact Multiset.notMem_zero _ hmem)
        omega
      rcases List.exists_cons_of_ne_nil hne with ⟨a, t, hat⟩
      have ha : a = firstRowLen μ := by
        rw [firstRowLen_eq_headD, hat]
        rfl
      rw [hat, ha, List.tail_cons]
    have hperm : ((firstRowLen μ :: (μ.parts.sort (· ≥ ·)).tail : List ℕ) : Multiset ℕ) =
        μ.parts := by
      rw [← hsort, Multiset.sort_eq]
    have herase : ((μ.parts.sort (· ≥ ·)).tail : Multiset ℕ) = μ.parts.erase (firstRowLen μ) := by
      have h := congrArg (fun m : Multiset ℕ ↦ m.erase (firstRowLen μ)) hperm
      change (firstRowLen μ ::ₘ ((μ.parts.sort (· ≥ ·)).tail : Multiset ℕ)).erase
        (firstRowLen μ) = μ.parts.erase (firstRowLen μ) at h
      rwa [Multiset.erase_cons_head] at h
    have hpair : (μ.parts.sort (· ≥ ·)).tail.Pairwise (· ≥ ·) :=
      (Multiset.pairwise_sort μ.parts (· ≥ ·)).tail
    have hanti : Std.Antisymm (fun x y : ℕ ↦ x ≥ y) := ⟨fun _ _ h1 h2 ↦ le_antisymm h2 h1⟩
    refine @List.Perm.eq_of_pairwise' _ (· ≥ ·) hanti _ _
      (Multiset.pairwise_sort (μ.parts.erase (firstRowLen μ)) (· ≥ ·)) hpair ?_
    exact Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq, herase])

/-- Row `i` of `tailPartition μ` equals row `i + 1` of `μ`. -/
@[grind =]
theorem rowLen_ofPartition_tailPartition {n : ℕ} (μ : n.Partition) (i : ℕ) :
    (YoungDiagram.ofPartition (tailPartition μ)).rowLen i =
      (YoungDiagram.ofPartition μ).rowLen (i + 1) := by
  rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition, sort_parts_tailPartition]
  cases h : μ.parts.sort (· ≥ ·) with
  | nil => simp
  | cons a t => simp

theorem colLen_zero_ofPartition_tailPartition {n : ℕ} (hn : 0 < n) (μ : n.Partition) :
    (YoungDiagram.ofPartition (tailPartition μ)).colLen 0 + 1 =
      (YoungDiagram.ofPartition μ).colLen 0 := by
  rw [YoungDiagram.colLen_zero_ofPartition, YoungDiagram.colLen_zero_ofPartition,
    tailPartition_parts, Multiset.card_erase_of_mem (firstRowLen_mem_parts hn μ)]
  have hpos : 0 < μ.parts.card := Multiset.card_pos.mpr (by
    intro h0; have hm := firstRowLen_mem_parts hn μ; rw [h0] at hm
    exact Multiset.notMem_zero _ hm)
  exact Nat.sub_add_cancel hpos

/-- Truncated exponential polynomial `E_m(t) = ∑_{j=0}^m t^j / j!` for `m ≥ 0`, and `0` for
`m < 0`. -/
noncomputable def truncExp (m : ℤ) (t : ℝ) : ℝ :=
  if 0 ≤ m then ∑ j ∈ Finset.range (m.toNat + 1), t ^ j / (Nat.factorial j : ℝ) else 0

/-- Definitional unfolding of `truncExp`. -/
theorem truncExp_def (m : ℤ) (t : ℝ) :
    truncExp m t =
      if 0 ≤ m then ∑ j ∈ Finset.range (m.toNat + 1), t ^ j / (Nat.factorial j : ℝ) else 0 :=
  (rfl)

@[simp]
theorem truncExp_of_neg {m : ℤ} (hm : m < 0) (t : ℝ) : truncExp m t = 0 := by
  simp [truncExp_def, not_le.mpr hm]

theorem truncExp_of_nonneg {m : ℤ} (hm : 0 ≤ m) (t : ℝ) :
    truncExp m t = ∑ j ∈ Finset.range (m.toNat + 1), t ^ j / (Nat.factorial j : ℝ) := by
  simp [truncExp_def, hm]

@[simp]
theorem truncExp_natCast (m : ℕ) (t : ℝ) :
    truncExp (m : ℤ) t = ∑ j ∈ Finset.range (m + 1), t ^ j / (Nat.factorial j : ℝ) := by
  simp [truncExp_def]

@[simp]
theorem truncExp_zero (t : ℝ) : truncExp 0 t = 1 := by
  simpa using truncExp_natCast 0 t

theorem truncExp_sub_truncExp_pred {m : ℤ} (hm : 0 ≤ m) (t : ℝ) :
    truncExp m t - truncExp (m - 1) t = t ^ m.toNat / (Nat.factorial m.toNat : ℝ) := by
  rcases eq_or_lt_of_le hm with rfl | hpos
  · simp
  · have hm1 : 0 ≤ m - 1 := by omega
    rw [truncExp_of_nonneg hm, truncExp_of_nonneg hm1,
      show m.toNat = (m - 1).toNat + 1 by omega, Finset.sum_range_succ, add_sub_cancel_left]

theorem truncExp_mono_of_nonneg {t : ℝ} (ht : 0 ≤ t) {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂) :
    truncExp m₁ t ≤ truncExp m₂ t := by
  by_cases h1 : 0 ≤ m₁
  · have h2 : 0 ≤ m₂ := h1.trans hm
    rw [truncExp_of_nonneg h1, truncExp_of_nonneg h2]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ ↦ ?_
    exact div_nonneg (pow_nonneg ht j) (Nat.cast_nonneg _)
  · rw [truncExp_of_neg (not_le.mp h1)]
    by_cases h2 : 0 ≤ m₂
    · rw [truncExp_of_nonneg h2]
      exact Finset.sum_nonneg fun j _ ↦ div_nonneg (pow_nonneg ht j) (Nat.cast_nonneg _)
    · rw [truncExp_of_neg (not_le.mp h2)]

/-- Polynomial form `E_m(X) ∈ ℝ[X]` of the truncated exponential. -/
noncomputable def truncExpPoly (m : ℤ) : Polynomial ℝ :=
  if 0 ≤ m then
    ∑ j ∈ Finset.range (m.toNat + 1), Polynomial.C ((Nat.factorial j : ℝ)⁻¹) * Polynomial.X ^ j
  else 0

theorem truncExpPoly_def (m : ℤ) :
    truncExpPoly m =
      if 0 ≤ m then
        ∑ j ∈ Finset.range (m.toNat + 1),
          Polynomial.C ((Nat.factorial j : ℝ)⁻¹) * Polynomial.X ^ j
      else 0 := (rfl)

@[simp]
theorem eval_truncExpPoly (m : ℤ) (t : ℝ) : (truncExpPoly m).eval t = truncExp m t := by
  rw [truncExpPoly_def, truncExp_def]
  split_ifs
  · rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [div_eq_inv_mul]
  · simp

@[simp]
theorem truncExpPoly_of_neg {m : ℤ} (hm : m < 0) : truncExpPoly m = 0 := by
  simp [truncExpPoly_def, not_le.mpr hm]

theorem truncExpPoly_sub_pred {m : ℤ} (hm : 0 ≤ m) :
    truncExpPoly m - truncExpPoly (m - 1) =
      Polynomial.C ((Nat.factorial m.toNat : ℝ)⁻¹) * Polynomial.X ^ m.toNat := by
  refine Polynomial.funext fun t ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, eval_truncExpPoly, truncExp_sub_truncExp_pred hm t, div_eq_inv_mul, mul_comm]

/-- The **fixed-point transform**
`Φ_λ(t) = ∑_{ρ ⊢ n} (t^{m_1(ρ)} / z_ρ) χ^λ(ρ)` for `λ ⊢ n` and `t ∈ ℝ`. -/
noncomputable def fixedPointTransform {n : ℕ} (μ : n.Partition) (t : ℝ) : ℝ :=
  ∑ ρ : n.Partition, t ^ (partMultiplicity ρ 1) / (zPart ρ : ℝ) * (spechtCharValue μ ρ : ℝ)

/-- Definitional unfolding of `fixedPointTransform`. -/
theorem fixedPointTransform_def {n : ℕ} (μ : n.Partition) (t : ℝ) :
    fixedPointTransform μ t =
      ∑ ρ : n.Partition,
        t ^ (partMultiplicity ρ 1) / (zPart ρ : ℝ) * (spechtCharValue μ ρ : ℝ) := (rfl)

/-- The series expansion coefficient `A_{λ,j} = ⟨p_1^j h_{n-j}, s_λ⟩` in `Λ_ℝ^n` (zero when
`j > n`). -/
noncomputable def phiSeriesCoeff {n : ℕ} (μ : n.Partition) (j : ℕ) : ℝ :=
  SymmetricFunction.hallInner ℝ
    ((DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) ^ j *
      DirectSum.of _ (n - j) (stableHsymm ℝ (n - j)))
    (DirectSum.of _ n (stableSchur ℝ μ))

/-- Definitional unfolding of `phiSeriesCoeff`. -/
theorem phiSeriesCoeff_def {n : ℕ} (μ : n.Partition) (j : ℕ) :
    phiSeriesCoeff μ j =
      SymmetricFunction.hallInner ℝ
        ((DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) ^ j *
          DirectSum.of _ (n - j) (stableHsymm ℝ (n - j)))
        (DirectSum.of _ n (stableSchur ℝ μ)) := (rfl)

theorem phiSeriesCoeff_eq_zero_of_lt {n : ℕ} (μ : n.Partition) {j : ℕ} (hj : n < j) :
    phiSeriesCoeff μ j = 0 := by
  have hn : n - j = 0 := Nat.sub_eq_zero_of_le hj.le
  rw [phiSeriesCoeff_def, hn, stableHsymm_zero, SymmetricFunction.of_stableSymmetricOne, mul_one,
    ← stablePsumPart_indiscrete_bases one_ne_zero]
  have hpow : ∀ k : ℕ, ∃ g : stableSymmetricSubmodule ℝ k,
      (DirectSum.of _ 1 (stablePsumPartBases ℝ (Nat.Partition.indiscrete 1)) :
        SymmetricFunction ℝ) ^ k = DirectSum.of _ k g := by
    intro k
    induction k with
    | zero => exact ⟨stableSymmetricOne ℝ, by simp [SymmetricFunction.of_stableSymmetricOne]⟩
    | succ k ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨stableSymmetricMul ℝ k 1 g (stablePsumPartBases ℝ (Nat.Partition.indiscrete 1)), ?_⟩
      rw [pow_succ, hg, DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule]
  obtain ⟨g, hg⟩ := hpow j
  rw [hg, SymmetricFunction.hallInner_of_ne hj.ne']

/-- Scaling parameter `X := √n + 1`. -/
noncomputable def scaleX (n : ℕ) : ℝ := Real.sqrt n + 1

@[simp, grind =]
theorem scaleX_def (n : ℕ) : scaleX n = Real.sqrt n + 1 := (rfl)

/-- Scaling parameter `Y := √n - 1`. -/
noncomputable def scaleY (n : ℕ) : ℝ := Real.sqrt n - 1

@[simp, grind =]
theorem scaleY_def (n : ℕ) : scaleY n = Real.sqrt n - 1 := (rfl)

/-- The Cameron--Deza--Frankl character sum `S(n) = ∑_{λ ⊢ n, λ_1 ≥ n / 2} (f^λ)^2`. -/
noncomputable def cdfCharSum (n : ℕ) : ℕ :=
  ∑ μ ∈ Finset.univ.filter (fun μ : n.Partition ↦ n / 2 ≤ firstRowLen μ),
    (standardCount (YoungDiagram.ofPartition μ)) ^ 2

theorem cdfCharSum_def (n : ℕ) :
    cdfCharSum n =
      ∑ μ ∈ Finset.univ.filter (fun μ : n.Partition ↦ n / 2 ≤ firstRowLen μ),
        (standardCount (YoungDiagram.ofPartition μ)) ^ 2 := (rfl)

end FixedPointDefs

end Papers.arxiv_2609_21645
