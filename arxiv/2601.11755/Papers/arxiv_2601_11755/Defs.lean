module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjing Chen, Yixin Chen, Victoria G.
   Crawford, "Bicriteria Algorithms for Submodular Cover with Partition and Fairness
   Constraints", arXiv:2601.11755, https://arxiv.org/abs/2601.11755. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Combinatorics.Matroid.BasisExchange
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Bicriteria Submodular Cover with Partition and Fairness Constraints

This module defines the shared mathematical objects, problem formulations, bicriteria approximation
predicates, submodular marginal-gain helper lemmas, elementary real-analysis inequalities, and
concrete application objectives for the formalization of Wenjing Chen, Yixin Chen, and Victoria G.
Crawford, *Bicriteria Algorithms for Submodular Cover with Partition and Fairness Constraints*
(`arXiv:2601.11755`).

## Main definitions

* `Papers.arxiv_2601_11755.DisjointPartition`: a finite ground set partitioned into pairwise
  disjoint finite blocks `U_j` (`j : ι`), together with its canonical `PaperLib` partition matroid
  `DisjointPartition.toPartitionMatroid`.
* `Papers.arxiv_2601_11755.setMarginalGain`: the set marginal gain `Δf(S, T) = f (S ∪ T) - f S`.
* `Papers.arxiv_2601_11755.IsSMPFeasible`, `Papers.arxiv_2601_11755.IsSCPFeasible`,
  `Papers.arxiv_2601_11755.IsSMPBicriteriaApprox`,
  `Papers.arxiv_2601_11755.IsSCPBicriteriaApprox`: feasibility and bicriteria approximation
  definitions for SMP and SCP (Definitions 1–2, `main.tex:357-373`).
* `Papers.arxiv_2601_11755.IsSMKPFeasible`, `Papers.arxiv_2601_11755.IsSCKPFeasible`,
  `Papers.arxiv_2601_11755.IsSCKP1Feasible`: feasibility predicates for SMKP, SCKP (`(P2)`),
  and the relaxed balanced-cost problem `(P1)`.
* `Papers.arxiv_2601_11755.setCoverObj`, `Papers.arxiv_2601_11755.graphMaxCoverObj`,
  `Papers.arxiv_2601_11755.dppObj`, `Papers.arxiv_2601_11755.graphCutObj`: concrete
  submodular objectives from Appendix F (`main.tex:1290-1320`).

## Main results

* `Papers.arxiv_2601_11755.submodular_setMarginalGain_disjoint_antitone`: diminishing returns for
  set marginal gains without monotonicity when the added set is disjoint from the increment.
* `Papers.arxiv_2601_11755.submodular_subadditive_biUnion`: subadditivity of submodular
  functions with `0 ≤ f ∅` across finite unions.
* `Papers.arxiv_2601_11755.isSubmodular_setCoverObj`,
  `Papers.arxiv_2601_11755.isSubmodular_graphMaxCoverObj`,
  `Papers.arxiv_2601_11755.isSubmodular_graphCutObj`: submodularity of the concrete application
  objectives.
* `Papers.arxiv_2601_11755.one_sub_inv_pow_pred_ge_exp_neg_one`,
  `Papers.arxiv_2601_11755.div_succ_pow_succ_le_exp_neg_one`,
  `Papers.arxiv_2601_11755.half_recurrence_le`: analytic inequalities used across all
  approximation ratio proofs.
-/

public section

namespace Papers.arxiv_2601_11755

open Cslib.Algorithms.Lean.Submodular

/-! ## Finite disjoint partitions and partition matroids -/

/-- A finite ground set `ground : Finset α` partitioned into pairwise disjoint finite subsets
`part j` indexed by a finite type `ι`. -/
@[ext]
structure DisjointPartition (α : Type*) (ι : Type*) [DecidableEq α] [Fintype ι] where
  /-- The full finite ground set `U`. -/
  ground : Finset α
  /-- The `j`-th partition block `U_j`. -/
  part : ι → Finset α
  /-- The blocks cover the ground set: `⋃_j U_j = U`. -/
  biUnion_part : Finset.univ.biUnion part = ground
  /-- Distinct blocks are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j => Disjoint (part i) (part j)

namespace DisjointPartition

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Every block is a subset of the ground set. -/
theorem part_subset_ground (P : DisjointPartition α ι) (j : ι) : P.part j ⊆ P.ground := by
  rw [← P.biUnion_part]
  exact Finset.subset_biUnion_of_mem P.part (Finset.mem_univ j)

/-- Every ground element belongs to some block. -/
theorem exists_mem_part (P : DisjointPartition α ι) {x : α} (hx : x ∈ P.ground) :
    ∃ j : ι, x ∈ P.part j := by
  rw [← P.biUnion_part, Finset.mem_biUnion] at hx
  obtain ⟨j, _, hj⟩ := hx
  exact ⟨j, hj⟩

/-- Ground membership is equivalent to membership in some block. -/
theorem mem_ground_iff (P : DisjointPartition α ι) {x : α} :
    x ∈ P.ground ↔ ∃ j : ι, x ∈ P.part j :=
  ⟨P.exists_mem_part, fun ⟨j, hj⟩ => P.part_subset_ground j hj⟩

/-- Any subset `S ⊆ P.ground` is the disjoint union of its intersections `S ∩ P.part j`. -/
theorem biUnion_inter_part (P : DisjointPartition α ι) {S : Finset α} (hS : S ⊆ P.ground) :
    Finset.univ.biUnion (fun j => S ∩ P.part j) = S := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
  constructor
  · rintro ⟨_, hxS, _⟩; exact hxS
  · intro hxS
    obtain ⟨j, hj⟩ := P.exists_mem_part (hS hxS)
    exact ⟨j, hxS, hj⟩

/-- The blocks `S ∩ P.part j` are pairwise disjoint. -/
theorem pairwise_disjoint_inter (P : DisjointPartition α ι) (S : Finset α) :
    Pairwise fun i j => Disjoint (S ∩ P.part i) (S ∩ P.part j) :=
  fun _ _ hij => (P.pairwise_disjoint hij).mono Finset.inter_subset_right Finset.inter_subset_right

/-- Cardinality of `S ⊆ P.ground` decomposes as the sum of block cardinalities. -/
theorem card_eq_sum_inter_part (P : DisjointPartition α ι) {S : Finset α} (hS : S ⊆ P.ground) :
    S.card = ∑ j : ι, (S ∩ P.part j).card := by
  conv_lhs => rw [← P.biUnion_inter_part hS]
  rw [Finset.card_biUnion]
  intro i _ j _ hij
  exact P.pairwise_disjoint_inter S hij

/-- Any modular sum over `S ⊆ P.ground` decomposes across the blocks `P.part j`. -/
theorem modularSum_eq_sum_inter_part {β : Type*} [AddCommMonoid β]
    (P : DisjointPartition α ι) (w : α → β) {S : Finset α} (hS : S ⊆ P.ground) :
    modularSum w S = ∑ j : ι, modularSum w (S ∩ P.part j) := by
  dsimp only [modularSum]
  conv_lhs => rw [← P.biUnion_inter_part hS]
  rw [Finset.sum_biUnion]
  intro i _ j _ hij
  exact P.pairwise_disjoint_inter S hij

/-- The canonical Mathlib `Matroid` associated to `P` with integer block capacities `k : ι → ℕ`,
built from `PaperLib.Matroid.partitionMatroid`. -/
noncomputable def toPartitionMatroid (P : DisjointPartition α ι) (k : ι → ℕ) : Matroid α :=
  Matroid.partitionMatroid (P.ground : Set α) (fun j => (P.part j : Set α)) k
    (show Pairwise (Function.onFun Disjoint fun j => (P.part j : Set α)) from
      fun _ _ hij => Finset.disjoint_coe.mpr (P.pairwise_disjoint hij))

/-- Independence of a finite set `S` in `P.toPartitionMatroid k` holds iff `S ⊆ P.ground` and
`(S ∩ P.part j).card ≤ k j` for all `j`. -/
theorem toPartitionMatroid_indep_finset_iff (P : DisjointPartition α ι) (k : ι → ℕ)
    {S : Finset α} :
    (P.toPartitionMatroid k).Indep (S : Set α) ↔
      S ⊆ P.ground ∧ ∀ j : ι, (S ∩ P.part j).card ≤ k j := by
  have hcov : (P.ground : Set α) ⊆ ⋃ j, (P.part j : Set α) := by
    intro x hx
    obtain ⟨j, hj⟩ := P.exists_mem_part (Finset.mem_coe.mp hx)
    exact Set.mem_iUnion.mpr ⟨j, Finset.mem_coe.mpr hj⟩
  rw [toPartitionMatroid, Matroid.partitionMatroid_indep_iff_of_subset hcov]
  simp only [Finset.coe_subset, ← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard,
    Nat.cast_le]

end DisjointPartition

/-! ## Set marginal gain and submodular helper lemmas -/

/-- Set marginal gain `Δf(S, T) = f (S ∪ T) - f S`. -/
def setMarginalGain {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (S T : Finset α) : ℝ :=
  f (S ∪ T) - f S

theorem setMarginalGain_eq {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (S T : Finset α) :
    setMarginalGain f S T = f (S ∪ T) - f S := by rfl

@[simp]
theorem setMarginalGain_empty {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (S : Finset α) :
    setMarginalGain f S ∅ = 0 := by
  simp [setMarginalGain]

theorem setMarginalGain_singleton {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    (S : Finset α) (x : α) :
    setMarginalGain f S {x} = marginalGain f S x := by
  simp [setMarginalGain, marginalGain, Finset.union_singleton]

/-- Submodular diminishing returns for sets without monotonicity: if `A ⊆ B` and
`Disjoint (B \ A) C`, then `Δf(B, C) ≤ Δf(A, C)`. -/
theorem submodular_setMarginalGain_disjoint_antitone {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) {A B C : Finset α}
    (hAB : A ⊆ B) (hdisj : Disjoint (B \ A) C) :
    setMarginalGain f B C ≤ setMarginalGain f A C := by
  have h1 := hf B (A ∪ C)
  have hunion : B ∪ (A ∪ C) = B ∪ C := by
    ext x
    simp only [Finset.mem_union]
    exact ⟨fun h => by tauto, fun h => by tauto⟩
  have hinter : B ∩ (A ∪ C) = A := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hxB, hxA | hxC⟩
      · exact hxA
      · by_contra hxA
        exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hxB, hxA⟩) hxC
    · intro hxA
      exact ⟨hAB hxA, Or.inl hxA⟩
  rw [hunion, hinter] at h1
  dsimp only [setMarginalGain]
  linarith

/-- For monotone submodular `f`, `Δf(B, C) ≤ Δf(A, C)` whenever `A ⊆ B` (no disjointness needed). -/
theorem submodular_setMarginalGain_antitone_of_monotone {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) {A B C : Finset α}
    (hAB : A ⊆ B) :
    setMarginalGain f B C ≤ setMarginalGain f A C := by
  have h1 := hf B (A ∪ C)
  have hunion : B ∪ (A ∪ C) = B ∪ C := by
    ext x; simp only [Finset.mem_union]; tauto
  have hsub : A ⊆ B ∩ (A ∪ C) := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨hAB hx, Finset.mem_union_left C hx⟩
  have hle : f A ≤ f (B ∩ (A ∪ C)) := hmono hsub
  rw [hunion] at h1
  dsimp only [setMarginalGain]
  linarith

/-- Subadditivity of `setMarginalGain` over a pairwise disjoint family (no monotonicity needed). -/
theorem submodular_setMarginalGain_biUnion_le_sum {α ι : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (S : Finset α) (I : Finset ι)
    (T : ι → Finset α) (hdisj : (I : Set ι).PairwiseDisjoint T) :
    setMarginalGain f S (I.biUnion T) ≤ ∑ i ∈ I, setMarginalGain f S (T i) := by
  classical
  induction I using Finset.induction with
  | empty => simp [setMarginalGain]
  | insert j I' hj ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hj]
    have hdisj' : (I' : Set ι).PairwiseDisjoint T :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert j I'))
    have h1 := ih hdisj'
    have hdisj_j : Disjoint (I'.biUnion T) (T j) := by
      rw [Finset.disjoint_biUnion_left]
      intro i hi
      exact hdisj (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self j I')
        (ne_of_mem_of_not_mem hi hj)
    have hdisj_sdiff : Disjoint ((S ∪ I'.biUnion T) \ S) (T j) := by
      refine hdisj_j.mono_left fun x hx => ?_
      have hx' := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp hx'.1).resolve_left hx'.2
    have hstep :=
      submodular_setMarginalGain_disjoint_antitone hf Finset.subset_union_left hdisj_sdiff
    have heq : S ∪ (T j ∪ I'.biUnion T) = (S ∪ I'.biUnion T) ∪ T j := by
      ext x; simp only [Finset.mem_union]; tauto
    dsimp only [setMarginalGain] at h1 hstep ⊢
    rw [heq]
    linarith

/-- For submodular `f` with `0 ≤ f ∅`, `f` is subadditive over nonempty finite disjoint unions:
`f (I.biUnion T) ≤ ∑ i ∈ I, f (T i)`. -/
theorem submodular_subadditive_biUnion {α ι : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hf0 : 0 ≤ f ∅) {I : Finset ι}
    (hI : I.Nonempty) (T : ι → Finset α) (hdisj : (I : Set ι).PairwiseDisjoint T) :
    f (I.biUnion T) ≤ ∑ i ∈ I, f (T i) := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a I' ha hI' ih =>
    rw [Finset.cons_eq_insert, Finset.biUnion_insert, Finset.sum_insert ha]
    have hdisj' : (I' : Set ι).PairwiseDisjoint T :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_cons ha))
    have hdisj_a : Disjoint (T a) (I'.biUnion T) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj (Finset.mem_cons_self a I') (Finset.mem_cons_of_mem hi)
        (ne_of_mem_of_not_mem hi ha).symm
    have hsub := hf (T a) (I'.biUnion T)
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj_a] at hsub
    linarith [ih hdisj']

/-- Shifting a submodular function by a fixed set `S₀` preserves submodularity. -/
theorem isSubmodular_union_left {α : Type*} [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsSubmodular f) (S₀ : Finset α) :
    IsSubmodular (fun B => f (S₀ ∪ B)) := by
  intro A B
  dsimp only
  have h1 : S₀ ∪ (A ∪ B) = (S₀ ∪ A) ∪ (S₀ ∪ B) := by ext x; simp; tauto
  have h2 : S₀ ∪ (A ∩ B) = (S₀ ∪ A) ∩ (S₀ ∪ B) := by ext x; simp; tauto
  rw [h1, h2]
  exact hf (S₀ ∪ A) (S₀ ∪ B)

/-- Shifting a monotone function by a fixed set `S₀` preserves monotonicity. -/
theorem monotone_union_left {α : Type*} [DecidableEq α] {f : Finset α → ℝ}
    (hmono : Monotone f) (S₀ : Finset α) :
    Monotone (fun B => f (S₀ ∪ B)) :=
  fun _ _ hAB => hmono (Finset.union_subset_union_right hAB)

/-- Submodular diminishing-returns sum bound using all elements of `T` (including those in `S`,
which contribute `0`), without requiring monotonicity. -/
theorem submodular_setMarginalGain_le_sum_marginalGain {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (S T : Finset α) :
    setMarginalGain f S T ≤ ∑ x ∈ T, marginalGain f S x := by
  have h1 := hf.sub_le_sum_marginalGain_sdiff S T
  have h2 : ∑ x ∈ T \ S, marginalGain f S x = ∑ x ∈ T, marginalGain f S x := by
    refine Finset.sum_subset Finset.sdiff_subset fun x hxT hxnot => ?_
    have hxS : x ∈ S := by
      by_contra h
      exact hxnot (Finset.mem_sdiff.mpr ⟨hxT, h⟩)
    exact marginalGain_of_mem hxS
  rw [← h2]
  exact h1

/-- Non-monotone submodular marginal gain upper bound by positive parts on a subset `A ⊆ B`. -/
theorem marginalGain_le_max_zero_of_subset {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) {A B : Finset α} (hAB : A ⊆ B) (x : α) :
    marginalGain f B x ≤ max (marginalGain f A x) 0 := by
  by_cases hxB : x ∈ B
  · rw [marginalGain_of_mem hxB]
    exact le_max_right _ _
  · exact (hf.marginalGain_le x hAB hxB).trans (le_max_left _ _)

/-! ## Problem feasibility and bicriteria approximation definitions -/

section ProblemDefs

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Feasibility of `S` for integer-capacity partition matroid `𝒫 = {S ⊆ U : |S ∩ U_j| ≤ k_j}`. -/
structure IsPartitionCapFeasible (P : DisjointPartition α ι) (k : ι → ℕ)
    (S : Finset α) : Prop where
  /-- `S` lies inside the ground set `U`. -/
  subset : S ⊆ P.ground
  /-- Each partition block intersection satisfies `|S ∩ U_j| ≤ k_j`. -/
  cap : ∀ j : ι, (S ∩ P.part j).card ≤ k j

theorem isPartitionCapFeasible_iff_indep (P : DisjointPartition α ι) (k : ι → ℕ) {S : Finset α} :
    IsPartitionCapFeasible P k S ↔ (P.toPartitionMatroid k).Indep (S : Set α) := by
  rw [P.toPartitionMatroid_indep_finset_iff k]
  exact ⟨fun h => ⟨h.subset, h.cap⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Feasibility of `S` for SMP with proportions `p : ι → ℝ` and budget `v : ℝ`
(`main.tex:356`). -/
structure IsSMPFeasible (P : DisjointPartition α ι) (p : ι → ℝ) (v : ℝ)
    (S : Finset α) : Prop where
  /-- `S` lies inside the ground set `U`. -/
  subset : S ⊆ P.ground
  /-- Each partition satisfies `|S ∩ U_j| ≤ p_j v`. -/
  cap : ∀ j : ι, ((S ∩ P.part j).card : ℝ) ≤ p j * v

/-- Feasibility of `S` in the `β`-extension of the partition matroid `ℳ(v)` (`main.tex:641`):
`|S ∩ U_j| ≤ β * ⌊p_j v⌋`. -/
structure IsSMPExtFeasible (P : DisjointPartition α ι) (p : ι → ℝ) (v : ℝ) (β : ℕ)
    (S : Finset α) : Prop where
  /-- `S` lies inside the ground set `U`. -/
  subset : S ⊆ P.ground
  /-- Each partition satisfies `|S ∩ U_j| ≤ β * ⌊p_j v⌋`. -/
  cap : ∀ j : ι, (S ∩ P.part j).card ≤ β * Nat.floor (p j * v)

/-- Any set in the `β`-extension is `β`-relaxed SMP feasible when `0 ≤ p_j * v`. -/
theorem IsSMPExtFeasible.to_relaxed {P : DisjointPartition α ι} {p : ι → ℝ} {v : ℝ} {β : ℕ}
    {S : Finset α} (hS : IsSMPExtFeasible P p v β S) (hpv : ∀ j, 0 ≤ p j * v) :
    IsSMPFeasible P p (β * v) S := by
  refine ⟨hS.subset, fun j => ?_⟩
  have h1 : ((S ∩ P.part j).card : ℝ) ≤ (β : ℝ) * (Nat.floor (p j * v) : ℝ) := by
    exact_mod_cast hS.cap j
  have h2 : (Nat.floor (p j * v) : ℝ) ≤ p j * v := Nat.floor_le (hpv j)
  calc ((S ∩ P.part j).card : ℝ)
      ≤ (β : ℝ) * (Nat.floor (p j * v) : ℝ) := h1
    _ ≤ (β : ℝ) * (p j * v) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg β)
    _ = p j * ((β : ℝ) * v) := by ring

/-- Feasibility of `(S, v)` for SCP with threshold `τ` (`main.tex:340-344`). -/
structure IsSCPFeasible (P : DisjointPartition α ι) (f : Finset α → ℝ) (p : ι → ℝ)
    (τ v : ℝ) (S : Finset α) : Prop where
  /-- Partition budget feasibility `|S ∩ U_j| ≤ p_j v`. -/
  smp : IsSMPFeasible P p v S
  /-- Coverage threshold `f(S) ≥ τ`. -/
  cover : τ ≤ f S

/-- **Definition 1** (`main.tex:357-364`): Deterministic `(α, β)`-bicriteria approximation for SMP
with input budget `v` and optimal solution `OPT`. -/
structure IsSMPBicriteriaApprox (P : DisjointPartition α ι) (f : Finset α → ℝ) (p : ι → ℝ)
    (v α_r β_r : ℝ) (OPT X : Finset α) : Prop where
  /-- Objective guarantee `f(X) ≥ α f(OPT)`. -/
  value : α_r * f OPT ≤ f X
  /-- Ground-set containment `X ⊆ U`. -/
  subset : X ⊆ P.ground
  /-- Relaxed budget guarantee `|X ∩ U_j| ≤ β p_j v`. -/
  cap : ∀ j : ι, ((X ∩ P.part j).card : ℝ) ≤ β_r * p j * v

/-- Expected value of `g : Finset α → ℝ` under a finite-support `PMF (Finset α)` over `P.ground`. -/
noncomputable def pmfExpect (P : DisjointPartition α ι) (μ : PMF (Finset α))
    (g : Finset α → ℝ) : ℝ :=
  ∑ S ∈ P.ground.powerset, (μ S).toReal * g S

theorem pmfExpect_eq (P : DisjointPartition α ι) (μ : PMF (Finset α)) (g : Finset α → ℝ) :
    pmfExpect P μ g = ∑ S ∈ P.ground.powerset, (μ S).toReal * g S := by rfl

/-- **Definition 1 (randomized in expectation)** (`main.tex:357-364, 381-384`):
A randomized `(γ, β)`-bicriteria approximation algorithm for SMP with input budget `v`,
where `γ` holds in expectation and the budget bound holds pointwise on the support. -/
structure IsSMPRandBicriteriaApprox (P : DisjointPartition α ι) (f : Finset α → ℝ) (p : ι → ℝ)
    (v γ β : ℝ) (OPT : Finset α) (μ : PMF (Finset α)) : Prop where
  /-- Expected objective guarantee `E[f(X)] ≥ γ f(OPT)`. -/
  expect_value : γ * f OPT ≤ pmfExpect P μ f
  /-- Pointwise ground containment and relaxed budget on support. -/
  support_feasible :
    ∀ S ∈ μ.support, S ⊆ P.ground ∧ ∀ j : ι, ((S ∩ P.part j).card : ℝ) ≤ β * p j * v

/-- **Definition 2** (`main.tex:365-373`): `(α, β)`-bicriteria approximation for SCP with optimal
budget `v_OPT` and threshold `τ`. -/
structure IsSCPBicriteriaApprox (P : DisjointPartition α ι) (f : Finset α → ℝ) (p : ι → ℝ)
    (τ v_OPT α_r β_r : ℝ) (X : Finset α) (v_X : ℝ) : Prop where
  /-- Budget ratio `v_X ≤ α v_OPT`. -/
  budget : v_X ≤ α_r * v_OPT
  /-- Partition budget feasibility `|X ∩ U_j| ≤ p_j v_X`. -/
  smp : IsSMPFeasible P p v_X X
  /-- Coverage ratio `f(X) ≥ β τ`. -/
  cover : β_r * τ ≤ f X

/-- Feasibility of `S` for SMKP (Submodular Maximization under Knapsack Partition Constraints)
with element costs `c : α → ℝ`, proportions `p : ι → ℝ`, and budget `v : ℝ`
(`main.tex:279, 805`). -/
structure IsSMKPFeasible (P : DisjointPartition α ι) (c : α → ℝ) (p : ι → ℝ)
    (v : ℝ) (S : Finset α) : Prop where
  /-- `S` lies inside the ground set `U`. -/
  subset : S ⊆ P.ground
  /-- Each partition satisfies `c(S ∩ U_j) ≤ p_j v`. -/
  cost : ∀ j : ι, modularSum c (S ∩ P.part j) ≤ p j * v

/-- Feasibility of `(S, v)` for SCKP (`(P2)`, `main.tex:753-758`). -/
structure IsSCKPFeasible (P : DisjointPartition α ι) (f : Finset α → ℝ) (c : α → ℝ)
    (p : ι → ℝ) (τ v : ℝ) (S : Finset α) : Prop where
  /-- Knapsack partition budget feasibility. -/
  smkp : IsSMKPFeasible P c p v S
  /-- Coverage threshold `f(S) ≥ τ`. -/
  cover : τ ≤ f S

/-- Maximum singleton cost `c_j = max { c(s) : s ∈ U_j }` (0 if `U_j = ∅`) (`main.tex:742`). -/
noncomputable def maxPartCost (P : DisjointPartition α ι) (c : α → ℝ) (j : ι) : ℝ :=
  if h : (P.part j).Nonempty then (P.part j).sup' h c else 0

theorem maxPartCost_eq_sup' {P : DisjointPartition α ι} {c : α → ℝ} {j : ι}
    (hne : (P.part j).Nonempty) :
    maxPartCost P c j = (P.part j).sup' hne c := by
  simp [maxPartCost, hne]

theorem le_maxPartCost {P : DisjointPartition α ι} {c : α → ℝ} {j : ι} {x : α}
    (hx : x ∈ P.part j) : c x ≤ maxPartCost P c j := by
  have hne : (P.part j).Nonempty := ⟨x, hx⟩
  rw [maxPartCost_eq_sup' hne]
  exact Finset.le_sup' c hx

theorem maxPartCost_nonneg {P : DisjointPartition α ι} {c : α → ℝ}
    (hc : ∀ x ∈ P.ground, 0 ≤ c x) (j : ι) : 0 ≤ maxPartCost P c j := by
  by_cases hne : (P.part j).Nonempty
  · obtain ⟨x, hx⟩ := hne
    exact (hc x (P.part_subset_ground j hx)).trans (le_maxPartCost hx)
  · simp [maxPartCost, hne]

/-- Feasibility of `S` for the relaxed balanced-cost problem `(P1)` (`main.tex:745-750`):
`f(S) ≥ τ` and `c(S ∩ U_j) ≤ p_j c(S) + c_j` for all `j`. -/
structure IsSCKP1Feasible (P : DisjointPartition α ι) (f : Finset α → ℝ) (c : α → ℝ)
    (p : ι → ℝ) (τ : ℝ) (S : Finset α) : Prop where
  /-- `S` lies inside the ground set `U`. -/
  subset : S ⊆ P.ground
  /-- Coverage threshold `f(S) ≥ τ`. -/
  cover : τ ≤ f S
  /-- Relaxed balanced cost constraint `c(S ∩ U_j) ≤ p_j c(S) + c_j`. -/
  balance : ∀ j : ι, modularSum c (S ∩ P.part j) ≤ p j * modularSum c S + maxPartCost P c j

/-- `(α, β)`-bicriteria approximation for SCKP (`main.tex:465-473, 891-898`). -/
structure IsSCKPBicriteriaApprox (P : DisjointPartition α ι) (f : Finset α → ℝ) (c : α → ℝ)
    (p : ι → ℝ) (τ v_OPT α_r β_r : ℝ) (S : Finset α) (v_S : ℝ) : Prop where
  /-- Budget ratio `v_S ≤ α v_OPT`. -/
  budget : v_S ≤ α_r * v_OPT
  /-- Knapsack partition feasibility `c(S ∩ U_j) ≤ p_j v_S`. -/
  smkp : IsSMKPFeasible P c p v_S S
  /-- Coverage ratio `f(S) ≥ β τ`. -/
  cover : β_r * τ ≤ f S

/-- `(γ, β)`-bicriteria approximation for SMKP (`main.tex:893-894`). -/
structure IsSMKPBicriteriaApprox (P : DisjointPartition α ι) (f : Finset α → ℝ) (c : α → ℝ)
    (p : ι → ℝ) (v γ β : ℝ) (OPT S : Finset α) : Prop where
  /-- Objective ratio `f(S) ≥ γ f(OPT)`. -/
  value : γ * f OPT ≤ f S
  /-- Ground-set containment `S ⊆ U`. -/
  subset : S ⊆ P.ground
  /-- Relaxed knapsack cost `c(S ∩ U_j) ≤ β p_j v`. -/
  cost : ∀ j : ι, modularSum c (S ∩ P.part j) ≤ β * p j * v

end ProblemDefs

/-! ## Elementary real-analysis inequalities -/

/-- Bernoulli-type power bound: `(1 - 1 / (φ * k))^k ≥ 1 - 1 / φ` for `φ ≥ 1`, `k ≥ 1`
(used in `thm:nonmonobi` and `thm:chunkgreedynonmono`, `main.tex:702, 1095`). -/
theorem one_sub_inv_mul_pow_ge {φ k : ℕ} (hφ : 1 ≤ φ) (hk : 1 ≤ k) :
    (1 - 1 / ((φ : ℝ) * (k : ℝ))) ^ k ≥ 1 - 1 / (φ : ℝ) := by
  have hφpos : (0 : ℝ) < φ := Nat.cast_pos.mpr hφ
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hge : (-2 : ℝ) ≤ -(1 / ((φ : ℝ) * (k : ℝ))) := by
    have h1 : (1 : ℝ) ≤ (φ : ℝ) * (k : ℝ) := by
      have : (1 : ℝ) ≤ φ := by exact_mod_cast hφ
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have : 1 / ((φ : ℝ) * (k : ℝ)) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  have hbern := one_add_mul_le_pow hge k
  have hmul : (k : ℝ) * -(1 / ((φ : ℝ) * (k : ℝ))) = -(1 / (φ : ℝ)) := by
    field_simp
  rw [hmul] at hbern
  simpa [sub_eq_add_neg] using hbern

/-- For any integer `φ ≥ 2`, `(1 - 1/φ)^(φ - 1) ≥ exp (-1)` (`main.tex:719, 1111`). -/
theorem one_sub_inv_pow_pred_ge_exp_neg_one {φ : ℕ} (hφ : 2 ≤ φ) :
    Real.exp (-1) ≤ (1 - 1 / (φ : ℝ)) ^ (φ - 1) := by
  have hφpos : (0 : ℝ) < φ := by positivity
  have hmpos : (0 : ℝ) < ((φ - 1 : ℕ) : ℝ) := by
    have : 1 ≤ φ - 1 := by omega
    positivity
  have hcast : ((φ - 1 : ℕ) : ℝ) = (φ : ℝ) - 1 := by
    simp [Nat.cast_sub (by omega : 1 ≤ φ)]
  have h1 : (1 + 1 / ((φ - 1 : ℕ) : ℝ)) ≤ Real.exp (1 / ((φ - 1 : ℕ) : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / ((φ - 1 : ℕ) : ℝ))]
  have h2 : (1 + 1 / ((φ - 1 : ℕ) : ℝ)) ^ (φ - 1) ≤ Real.exp 1 := by
    calc (1 + 1 / ((φ - 1 : ℕ) : ℝ)) ^ (φ - 1)
        ≤ (Real.exp (1 / ((φ - 1 : ℕ) : ℝ))) ^ (φ - 1) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = Real.exp (((φ - 1 : ℕ) : ℝ) * (1 / ((φ - 1 : ℕ) : ℝ))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by
          congr 1
          field_simp
  have hinv : (1 - 1 / (φ : ℝ)) = (1 + 1 / ((φ - 1 : ℕ) : ℝ))⁻¹ := by
    rw [hcast]
    have hne : (φ : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ φ by exact_mod_cast hφ]
    refine eq_inv_of_mul_eq_one_left ?_
    field_simp
    ring
  rw [hinv, inv_pow, Real.exp_neg]
  exact inv_anti₀ (by positivity) h2

/-- For any integer `φ ≥ 1`, `(φ / (φ + 1))^(φ + 1) ≤ exp (-1)` (used in `thm:chunkgreedy` and
`thm:greedy-gcd`, `main.tex:1209, 1235`). -/
theorem div_succ_pow_succ_le_exp_neg_one (φ : ℕ) :
    ((φ : ℝ) / ((φ : ℝ) + 1)) ^ (φ + 1) ≤ Real.exp (-1) := by
  have h1 : (φ : ℝ) / ((φ : ℝ) + 1) = 1 + (-(1 / ((φ : ℝ) + 1))) := by
    have : (φ : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h2 : (φ : ℝ) / ((φ : ℝ) + 1) ≤ Real.exp (-(1 / ((φ : ℝ) + 1))) := by
    rw [h1]
    linarith [Real.add_one_le_exp (-(1 / ((φ : ℝ) + 1)))]
  calc ((φ : ℝ) / ((φ : ℝ) + 1)) ^ (φ + 1)
      ≤ (Real.exp (-(1 / ((φ : ℝ) + 1)))) ^ (φ + 1) :=
        pow_le_pow_left₀ (by positivity) h2 _
    _ = Real.exp (((φ + 1 : ℕ) : ℝ) * -(1 / ((φ : ℝ) + 1))) := by
        rw [← Real.exp_nat_mul]
    _ = Real.exp (-1) := by
        congr 1
        push_cast
        have : (φ : ℝ) + 1 ≠ 0 := by positivity
        field_simp

/-- Corollary for `thm:greedy-gcd` (`main.tex:1209`): for `c ≥ 1`,
`1 - 1 / exp 1 - 1 / c ≤ 1 - (c / (c + 1))^c`. -/
theorem one_sub_div_succ_pow_ge {c : ℕ} (hc : 1 ≤ c) :
    1 - 1 / Real.exp 1 - 1 / (c : ℝ) ≤ 1 - ((c : ℝ) / ((c : ℝ) + 1)) ^ c := by
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hstep := div_succ_pow_succ_le_exp_neg_one c
  rw [pow_succ, Real.exp_neg] at hstep
  have hle : ((c : ℝ) / ((c : ℝ) + 1)) ^ c ≤ (Real.exp 1)⁻¹ * (((c : ℝ) + 1) / (c : ℝ)) := by
    have hmul : ((c : ℝ) / ((c : ℝ) + 1)) ^ c * ((c : ℝ) / ((c : ℝ) + 1)) *
        (((c : ℝ) + 1) / (c : ℝ)) ≤ (Real.exp 1)⁻¹ * (((c : ℝ) + 1) / (c : ℝ)) :=
      mul_le_mul_of_nonneg_right hstep (by positivity)
    have hcancel : ((c : ℝ) / ((c : ℝ) + 1)) * (((c : ℝ) + 1) / (c : ℝ)) = 1 := by
      field_simp
    rwa [mul_assoc, hcancel, mul_one] at hmul
  have hexp : (Real.exp 1)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (Real.exp_pos 1)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexpand : (Real.exp 1)⁻¹ * (((c : ℝ) + 1) / (c : ℝ)) =
      1 / Real.exp 1 + (Real.exp 1)⁻¹ * (1 / (c : ℝ)) := by
    field_simp
  have hterm : (Real.exp 1)⁻¹ * (1 / (c : ℝ)) ≤ 1 / (c : ℝ) := by
    nlinarith [div_nonneg zero_le_one hcpos.le]
  linarith

/-- Halving recurrence used in `thm:SM_knapsack` (`main.tex:876-879`) and `thm:fair_greedy`
(`main.tex:991-994`): if `a (i + 1) ≥ (a i + M) / 2` and `0 ≤ a 0`, then
`a k ≥ (1 - 1 / 2^k) * M`. -/
theorem half_recurrence_le {a : ℕ → ℝ} {M : ℝ} (h0 : 0 ≤ a 0)
    (hstep : ∀ i, (a i + M) / 2 ≤ a (i + 1)) :
    ∀ k : ℕ, (1 - 1 / (2 : ℝ) ^ k) * M ≤ a k := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have h := hstep k
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have halg : (1 - 1 / (2 : ℝ) ^ (k + 1)) * M = ((1 - 1 / (2 : ℝ) ^ k) * M + M) / 2 := by
      rw [hpow]; field_simp; ring
    linarith

/-- For `0 < ε ≤ 1` and `φ : ℕ` with `Real.log (1 / ε) / Real.log 2 ≤ φ`, we have
`1 - ε ≤ 1 - 1 / 2^φ`. -/
theorem one_sub_eps_le_one_sub_inv_two_pow {ε : ℝ} (hε0 : 0 < ε) {φ : ℕ}
    (hφ : Real.log (1 / ε) / Real.log 2 ≤ (φ : ℝ)) :
    1 - ε ≤ 1 - 1 / (2 : ℝ) ^ φ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log (1 / ε) ≤ (φ : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hφ
  have h2 : 1 / ε ≤ (2 : ℝ) ^ φ := by
    have hexp := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
    exact hexp
  have h3 : 1 / (2 : ℝ) ^ φ ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h2 hε0.le
    rw [mul_one_div_cancel hε0.ne'] at hmul
    linarith
  linarith

/-! ## Concrete application objectives from Appendix F (`main.tex:1290-1320`) -/

section Applications

/-- **Definition (Set Cover)** (`main.tex:1290-1295`): `f(S) = |⋃_{s ∈ S} t(s)|`. -/
def setCoverObj {α T : Type*} [DecidableEq T] (t : α → Finset T) (S : Finset α) : ℝ :=
  weightedCoverage t (fun _ => (1 : ℝ)) S

theorem setCoverObj_eq_card_biUnion {α T : Type*} [DecidableEq T]
    (t : α → Finset T) (S : Finset α) :
    setCoverObj t S = ((S.biUnion t).card : ℝ) := by
  simp [setCoverObj, weightedCoverage]

theorem isSubmodular_setCoverObj {α T : Type*} [DecidableEq α] [DecidableEq T]
    (t : α → Finset T) : IsSubmodular (setCoverObj t) :=
  isSubmodular_weightedCoverage t (fun _ => zero_le_one)

theorem monotone_setCoverObj {α T : Type*} [DecidableEq T]
    (t : α → Finset T) : Monotone (setCoverObj t) :=
  monotone_weightedCoverage t (fun _ => zero_le_one)

/-- **Definition (Max Cover on graphs, titled "Max Cut" in `main.tex:1297-1302`)**:
for a finite vertex set `V` and nonnegative edge weights `w : V × V → ℝ`,
`f(X) = ∑_{e ∈ E, e.1 ∈ X ∨ e.2 ∈ X} w(e)`. -/
def graphMaxCoverObj {V : Type*} [DecidableEq V] (E : Finset (V × V)) (w : V × V → ℝ)
    (X : Finset V) : ℝ :=
  weightedCoverage (fun v => E.filter fun e => e.1 = v ∨ e.2 = v) w X

theorem graphMaxCoverObj_eq_sum {V : Type*} [DecidableEq V] (E : Finset (V × V)) (w : V × V → ℝ)
    (X : Finset V) :
    graphMaxCoverObj E w X = ∑ e ∈ E.filter (fun e => e.1 ∈ X ∨ e.2 ∈ X), w e := by
  dsimp only [graphMaxCoverObj, weightedCoverage]
  congr 1
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨v, hvX, heE, rfl | rfl⟩
    · exact ⟨heE, Or.inl hvX⟩
    · exact ⟨heE, Or.inr hvX⟩
  · rintro ⟨heE, h1 | h2⟩
    · exact ⟨e.1, h1, heE, Or.inl rfl⟩
    · exact ⟨e.2, h2, heE, Or.inr rfl⟩

theorem isSubmodular_graphMaxCoverObj {V : Type*} [DecidableEq V] (E : Finset (V × V))
    {w : V × V → ℝ} (hw : ∀ e, 0 ≤ w e) :
    IsSubmodular (graphMaxCoverObj E w) :=
  isSubmodular_weightedCoverage _ hw

theorem monotone_graphMaxCoverObj {V : Type*} [DecidableEq V] (E : Finset (V × V))
    {w : V × V → ℝ} (hw : ∀ e, 0 ≤ w e) :
    Monotone (graphMaxCoverObj E w) :=
  monotone_weightedCoverage _ hw

/-- **Definition (Image Summarization / Determinantal Point Process)** (`main.tex:1304-1310`):
`f(S) = log det (I + K_S)` where `K_S` is the principal submatrix of `K` indexed by `S`. -/
noncomputable def dppObj {V : Type*} [DecidableEq V] (K : Matrix V V ℝ) (S : Finset V) : ℝ :=
  Real.log ((1 + K.submatrix (fun x : S => x.1) (fun x : S => x.1)).det)

/-- **Definition (Graph Cut)** (`main.tex:1315-1320`):
`f(X) = ∑_{x ∈ X ∩ V, y ∈ V \ X} w(x, y)` (equals `∑_{x ∈ X, y ∈ V \ X} w(x, y)` for `X ⊆ V`). -/
def graphCutObj {V : Type*} [DecidableEq V] (V_all : Finset V) (w : V → V → ℝ)
    (X : Finset V) : ℝ :=
  ∑ x ∈ X ∩ V_all, ∑ y ∈ V_all \ X, w x y

@[simp]
theorem graphCutObj_empty {V : Type*} [DecidableEq V] (V_all : Finset V) (w : V → V → ℝ) :
    graphCutObj V_all w ∅ = 0 := by
  simp [graphCutObj]

theorem graphCutObj_eq_of_subset {V : Type*} [DecidableEq V] {V_all X : Finset V}
    (hX : X ⊆ V_all) (w : V → V → ℝ) :
    graphCutObj V_all w X = ∑ x ∈ X, ∑ y ∈ V_all \ X, w x y := by
  simp [graphCutObj, Finset.inter_eq_left.mpr hX]

theorem graphCutObj_nonneg {V : Type*} [DecidableEq V] (V_all : Finset V)
    {w : V → V → ℝ} (hw : ∀ x y, 0 ≤ w x y) (X : Finset V) :
    0 ≤ graphCutObj V_all w X :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hw x y

/-- Nonnegative directed/undirected graph cut is submodular (and in general non-monotone). -/
theorem isSubmodular_graphCutObj {V : Type*} [DecidableEq V] (V_all : Finset V)
    {w : V → V → ℝ} (hw : ∀ x y, 0 ≤ w x y) :
    IsSubmodular (graphCutObj V_all w) := by
  have hrewrite : ∀ X : Finset V,
      graphCutObj V_all w X =
        ∑ p ∈ V_all ×ˢ V_all, if p.1 ∈ X ∧ p.2 ∉ X then w p.1 p.2 else 0 := by
    intro X
    rw [Finset.sum_product]
    dsimp only [graphCutObj]
    have hinner : ∀ x ∈ V_all,
        (∑ y ∈ V_all, if x ∈ X ∧ y ∉ X then w x y else 0) =
          if x ∈ X then ∑ y ∈ V_all \ X, w x y else 0 := by
      intro x _
      by_cases hx : x ∈ X
      · simp only [hx, true_and, ↓reduceIte, ← Finset.sum_filter]
        congr 1
        ext y
        simp [Finset.mem_sdiff, Finset.mem_filter]
      · simp [hx]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    congr 1
    ext x
    simp [Finset.mem_inter, Finset.mem_filter, and_comm]
  intro A B
  rw [hrewrite, hrewrite, hrewrite, hrewrite, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have hw0 := hw p.1 p.2
  by_cases h1A : p.1 ∈ A <;> by_cases h1B : p.1 ∈ B <;>
    by_cases h2A : p.2 ∈ A <;> by_cases h2B : p.2 ∈ B <;>
    simp [h1A, h1B, h2A, h2B] <;>
    linarith

end Applications

end Papers.arxiv_2601_11755
