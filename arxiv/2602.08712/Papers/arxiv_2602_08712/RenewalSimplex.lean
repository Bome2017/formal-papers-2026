module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "How far from the edge
   need a population be to survive? A probability model", arXiv:2602.08712,
   https://arxiv.org/abs/2602.08712. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08712.Construction

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Renewal.Intensity

/-!
# Distance-Type Slices and Renewal-Simplex Expectation for Branching Random Walks

This module formalizes under standard Lean axioms the distance-from-origin type decomposition
of individuals in the finite box `I_N = {-N, ..., N}` and computes the exact renewal-simplex
expectation `e^{-t} (\lambda t)^n / n!` of direction-projected Ulam–Harris lineages on the
single-ancestor sample space `singleTreeMeasure`.

## Main declarations

* `Papers.«arxiv-2602.08712».typeSitesFinset`: the finite slice of sites in `I_N` at distance `k`
  from the origin.
* `Papers.«arxiv-2602.08712».typeAliveParticles`, `Papers.«arxiv-2602.08712».typePopCount`,
  `Papers.«arxiv-2602.08712».initTypeVec`: distance-type alive particle sets, population counts,
  and initial type-count vector on `Fin (N + 1)`.
* `Papers.«arxiv-2602.08712».dirWalkPos`, `Papers.«arxiv-2602.08712».dirStaysIn`,
  `Papers.«arxiv-2602.08712».dirAliveCount`: direction-projected spatial trajectories, domain
  confinement along direction words, and extended lineage counts.
* `Papers.«arxiv-2602.08712».measurable_dirAliveCount_uncurry`,
  `Papers.«arxiv-2602.08712».measurable_dirAliveCount`: joint and fiberwise Borel measurability of
  direction-projected alive counts.
* `Papers.«arxiv-2602.08712».lintegral_dirAliveCount_of_dirStaysIn`,
  `Papers.«arxiv-2602.08712».lintegral_dirAliveCount_of_not_dirStaysIn`,
  `Papers.«arxiv-2602.08712».lintegral_dirAliveCount`: exact renewal-simplex expectation formulas
  under `singleTreeMeasure`.

## Source correspondence

* Section 4.3 (`main_15.tex`, lines 117–129): distance-from-origin multi-type representation of the
  branching random walk on `I_N = \{-N, \dots, N\}`, decomposing alive lineages at time `t` by
  nearest-neighbor step sequences and evaluating their Poisson–exponential renewal expectations.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2602_08712

/-! ### 1. Distance-Type Site Slices and Population Observables -/

/-- Finite set of integer sites in `boxFinset N` at distance `k` from the origin. -/
def typeSitesFinset (N : ℕ) (k : Fin (N + 1)) : Finset ℤ :=
  (boxFinset N).filter fun x ↦ x.natAbs = k.1

/-- Defining unfolding of `typeSitesFinset`. -/
theorem typeSitesFinset_def (N : ℕ) (k : Fin (N + 1)) :
    typeSitesFinset N k = (boxFinset N).filter fun x ↦ x.natAbs = k.1 := rfl

/-- Membership characterization for `typeSitesFinset`. -/
@[simp, grind =]
theorem mem_typeSitesFinset_iff {N : ℕ} {k : Fin (N + 1)} {x : ℤ} :
    x ∈ typeSitesFinset N k ↔ x ∈ boxFinset N ∧ x.natAbs = k.1 := by
  rw [typeSitesFinset_def, Finset.mem_filter]

/-- An integer belongs to `typeSitesFinset N k` iff `|x| = k`. -/
theorem mem_typeSitesFinset_iff_natAbs {N : ℕ} {k : Fin (N + 1)} {x : ℤ} :
    x ∈ typeSitesFinset N k ↔ x.natAbs = k.1 := by
  rw [mem_typeSitesFinset_iff, mem_boxFinset_iff]
  have hk : k.1 ≤ N := Nat.le_of_lt_succ k.2
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

/-- Distinct distance-type slices `typeSitesFinset N k` are pairwise disjoint. -/
theorem pairwiseDisjoint_typeSitesFinset (N : ℕ) :
    (Set.univ : Set (Fin (N + 1))).PairwiseDisjoint (typeSitesFinset N) := by
  intro j _ k _ hjk
  refine Finset.disjoint_left.mpr fun x hxj hxk ↦ hjk ?_
  rw [mem_typeSitesFinset_iff_natAbs] at hxj hxk
  exact Fin.ext (hxj.symm.trans hxk)

/-- The distance-type slices partition `boxFinset N`. -/
theorem biUnion_typeSitesFinset (N : ℕ) :
    Finset.univ.biUnion (typeSitesFinset N) = boxFinset N := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_typeSitesFinset_iff]
  refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
  have hx_le : x.natAbs ≤ N := by rw [mem_boxFinset_iff] at hx; omega
  exact ⟨⟨x.natAbs, Nat.lt_succ_of_le hx_le⟩, hx, rfl⟩

/-- Set of genealogical individuals `(p, u)` alive at time `t` in `boxSet N` whose current site
has distance `k` from the origin. -/
def typeAliveParticles (η₀ : ℤ →₀ ℕ) (N : ℕ) (lam t : ℝ) (k : Fin (N + 1))
    (ω : BrwSample) : Set (InitParticle × List BrwStep) :=
  {q | q.1.2 < η₀ q.1.1 ∧ (walkPos q.1.1 q.2).natAbs = k.1 ∧
    isAliveTreeAt (boxSet N) lam t (ω q.1) q.1.1 q.2}

/-- Defining unfolding of `typeAliveParticles`. -/
theorem typeAliveParticles_def (η₀ : ℤ →₀ ℕ) (N : ℕ) (lam t : ℝ) (k : Fin (N + 1))
    (ω : BrwSample) :
    typeAliveParticles η₀ N lam t k ω =
      {q | q.1.2 < η₀ q.1.1 ∧ (walkPos q.1.1 q.2).natAbs = k.1 ∧
        isAliveTreeAt (boxSet N) lam t (ω q.1) q.1.1 q.2} := rfl

/-- Membership characterization for `typeAliveParticles`. -/
@[simp, grind =]
theorem mem_typeAliveParticles_iff {η₀ : ℤ →₀ ℕ} {N : ℕ} {lam t : ℝ} {k : Fin (N + 1)}
    {ω : BrwSample} {q : InitParticle × List BrwStep} :
    q ∈ typeAliveParticles η₀ N lam t k ω ↔
      q.1.2 < η₀ q.1.1 ∧ (walkPos q.1.1 q.2).natAbs = k.1 ∧
        isAliveTreeAt (boxSet N) lam t (ω q.1) q.1.1 q.2 := Iff.rfl

/-- Number of individuals of distance type `k` alive at time `t` on `boxSet N`. -/
def typePopCount (η₀ : ℤ →₀ ℕ) (N : ℕ) (lam t : ℝ) (k : Fin (N + 1)) (ω : BrwSample) : ℕ :=
  (typeAliveParticles η₀ N lam t k ω).ncard

/-- Defining unfolding of `typePopCount`. -/
theorem typePopCount_def (η₀ : ℤ →₀ ℕ) (N : ℕ) (lam t : ℝ) (k : Fin (N + 1)) (ω : BrwSample) :
    typePopCount η₀ N lam t k ω = (typeAliveParticles η₀ N lam t k ω).ncard := rfl

/-- Every type-`k` alive particle belongs to `totalAliveParticles`. -/
theorem typeAliveParticles_subset_totalAliveParticles (η₀ : ℤ →₀ ℕ) (N : ℕ) (lam t : ℝ)
    (k : Fin (N + 1)) (ω : BrwSample) :
    typeAliveParticles η₀ N lam t k ω ⊆ totalAliveParticles η₀ (boxSet N) lam t ω := by
  intro q hq
  rw [mem_typeAliveParticles_iff] at hq
  rw [mem_totalAliveParticles_iff]
  exact ⟨hq.1, hq.2.2⟩

/-- `typeAliveParticles` is the disjoint union of `aliveParticles` over sites at distance `k`. -/
theorem typeAliveParticles_eq_biUnion (η₀ : ℤ →₀ ℕ) (N : ℕ) (lam t : ℝ) (k : Fin (N + 1))
    (ω : BrwSample) :
    typeAliveParticles η₀ N lam t k ω =
      ⋃ x ∈ typeSitesFinset N k, aliveParticles η₀ (boxSet N) lam t x ω := by
  ext q
  simp only [mem_typeAliveParticles_iff, Set.mem_iUnion, mem_typeSitesFinset_iff_natAbs,
    mem_aliveParticles_iff]
  refine ⟨fun ⟨hq1, hq2, hq3⟩ ↦ ⟨walkPos q.1.1 q.2, hq2, hq1, rfl, hq3⟩, ?_⟩
  rintro ⟨x, hx, hq1, hpos, hq3⟩
  exact ⟨hq1, hpos ▸ hx, hq3⟩

/-- `totalAliveParticles` on `boxSet N` is the union of `typeAliveParticles` across `k`. -/
theorem iUnion_typeAliveParticles (η₀ : ℤ →₀ ℕ) (N : ℕ) (lam t : ℝ) (ω : BrwSample) :
    (⋃ k : Fin (N + 1), typeAliveParticles η₀ N lam t k ω) =
      totalAliveParticles η₀ (boxSet N) lam t ω := by
  ext q
  simp only [Set.mem_iUnion, mem_typeAliveParticles_iff, mem_totalAliveParticles_iff]
  refine ⟨fun ⟨_, h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ?_⟩
  have hmem : walkPos q.1.1 q.2 ∈ boxSet N := walkPos_mem_of_isBornTree h3.1
  exact ⟨⟨(walkPos q.1.1 q.2).natAbs, Nat.lt_succ_of_le (mem_boxSet_iff_natAbs_le.mp hmem)⟩,
    h1, rfl, h3⟩

private lemma encard_biUnion_finset_eq_sum {α ι : Type*} (s : Finset ι) (f : ι → Set α)
    (hdisj : (s : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).encard = ∑ i ∈ s, (f i).encard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj' : (s : Set ι).PairwiseDisjoint f :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hda : Disjoint (f a) (⋃ i ∈ s, f i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (ne_of_mem_of_not_mem hi ha).symm
    rw [Finset.set_biUnion_insert, Set.encard_union_eq hda, Finset.sum_insert ha, ih hdisj']

/-- Extended cardinality of `typeAliveParticles` equals the sum of sitewise `encard`s over
`typeSitesFinset N k`. -/
theorem encard_typeAliveParticles_eq_sum (η₀ : ℤ →₀ ℕ) (N : ℕ) (lam t : ℝ) (k : Fin (N + 1))
    (ω : BrwSample) :
    (typeAliveParticles η₀ N lam t k ω).encard =
      ∑ x ∈ typeSitesFinset N k, (aliveParticles η₀ (boxSet N) lam t x ω).encard := by
  rw [typeAliveParticles_eq_biUnion]
  refine encard_biUnion_finset_eq_sum (typeSitesFinset N k)
    (fun x ↦ aliveParticles η₀ (boxSet N) lam t x ω) fun x _ y _ hxy ↦
      Set.disjoint_left.mpr fun q hqx hqy ↦ hxy ?_
  rw [mem_aliveParticles_iff] at hqx hqy
  exact hqx.2.1.symm.trans hqy.2.1

/-- Summing extended cardinalities of `typeAliveParticles` over `k` recovers
`(totalAliveParticles η₀ (boxSet N) lam t ω).encard`. -/
theorem sum_encard_typeAliveParticles (η₀ : ℤ →₀ ℕ) (N : ℕ) (lam t : ℝ) (ω : BrwSample) :
    ∑ k : Fin (N + 1), (typeAliveParticles η₀ N lam t k ω).encard =
      (totalAliveParticles η₀ (boxSet N) lam t ω).encard := by
  rw [← iUnion_typeAliveParticles]
  have heq : (⋃ k : Fin (N + 1), typeAliveParticles η₀ N lam t k ω) =
      ⋃ k ∈ (Finset.univ : Finset (Fin (N + 1))), typeAliveParticles η₀ N lam t k ω := by simp
  rw [heq]
  refine (encard_biUnion_finset_eq_sum Finset.univ
    (fun k ↦ typeAliveParticles η₀ N lam t k ω) fun j _ k _ hjk ↦
      Set.disjoint_left.mpr fun q hqj hqk ↦ hjk ?_).symm
  rw [mem_typeAliveParticles_iff] at hqj hqk
  exact Fin.ext (hqj.2.1.symm.trans hqk.2.1)

/-- `typePopCount` equals the sum of `sitePopCount` over `typeSitesFinset N k` whenever the
type-`k` alive set is finite. -/
theorem typePopCount_eq_sum_sitePopCount {η₀ : ℤ →₀ ℕ} {N : ℕ} {lam t : ℝ} {k : Fin (N + 1)}
    {ω : BrwSample} (hfin : (typeAliveParticles η₀ N lam t k ω).Finite) :
    typePopCount η₀ N lam t k ω =
      ∑ x ∈ typeSitesFinset N k, sitePopCount η₀ (boxSet N) lam t x ω := by
  have hfin_site : ∀ x ∈ typeSitesFinset N k,
      (aliveParticles η₀ (boxSet N) lam t x ω).Finite := by
    intro x hx
    refine hfin.subset fun q hq ↦ ?_
    rw [typeAliveParticles_eq_biUnion]
    exact Set.mem_biUnion hx hq
  have hcast : ((typePopCount η₀ N lam t k ω : ℕ) : ℕ∞) =
      ((∑ x ∈ typeSitesFinset N k, sitePopCount η₀ (boxSet N) lam t x ω : ℕ) : ℕ∞) := by
    rw [typePopCount_def, hfin.cast_ncard_eq, encard_typeAliveParticles_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [sitePopCount_def, (hfin_site x hx).cast_ncard_eq]
  exact Nat.cast_injective hcast

/-- Summing `typePopCount` over `k : Fin (N + 1)` recovers `boxPopCount` when the total alive
population in `boxSet N` is finite. -/
theorem sum_typePopCount_eq_boxPopCount {η₀ : ℤ →₀ ℕ} {N : ℕ} {lam t : ℝ} {ω : BrwSample}
    (hfin : (totalAliveParticles η₀ (boxSet N) lam t ω).Finite) :
    ∑ k : Fin (N + 1), typePopCount η₀ N lam t k ω = boxPopCount η₀ N lam t ω := by
  have hfin_type : ∀ k : Fin (N + 1), (typeAliveParticles η₀ N lam t k ω).Finite :=
    fun k ↦ hfin.subset (typeAliveParticles_subset_totalAliveParticles η₀ N lam t k ω)
  have hcast : ((∑ k : Fin (N + 1), typePopCount η₀ N lam t k ω : ℕ) : ℕ∞) =
      ((boxPopCount η₀ N lam t ω : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum, boxPopCount_def, popCount_def, hfin.cast_ncard_eq,
      ← sum_encard_typeAliveParticles]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [typePopCount_def, (hfin_type k).cast_ncard_eq]
  exact Nat.cast_injective hcast

/-- Initial distance-type population count vector on `Fin (N + 1)` associated with `η₀`. -/
def initTypeVec (η₀ : ℤ →₀ ℕ) (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  ∑ x ∈ typeSitesFinset N j, (η₀ x : ℝ)

/-- Defining unfolding of `initTypeVec`. -/
theorem initTypeVec_def (η₀ : ℤ →₀ ℕ) (N : ℕ) (j : Fin (N + 1)) :
    initTypeVec η₀ N j = ∑ x ∈ typeSitesFinset N j, (η₀ x : ℝ) := rfl

/-- Every coordinate of `initTypeVec` is nonnegative. -/
theorem initTypeVec_nonneg (η₀ : ℤ →₀ ℕ) (N : ℕ) (j : Fin (N + 1)) :
    0 ≤ initTypeVec η₀ N j :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Entrywise formula for `initTypeVec` of a single particle at `x₀ ∈ boxSet N`. -/
theorem initTypeVec_single_apply {N : ℕ} {x₀ : ℤ} (hx₀ : x₀ ∈ boxSet N) (j : Fin (N + 1)) :
    initTypeVec (Finsupp.single x₀ 1) N j = if x₀.natAbs = j.1 then 1 else 0 := by
  rw [initTypeVec_def]
  have hx₀_box : x₀ ∈ boxFinset N := by rw [← Finset.mem_coe, coe_boxFinset]; exact hx₀
  by_cases hj : x₀.natAbs = j.1
  · rw [Finset.sum_eq_single x₀, ite_eq_left hj]
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro hnot; exact absurd (mem_typeSitesFinset_iff.mpr ⟨hx₀_box, hj⟩) hnot
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    rw [mem_typeSitesFinset_iff_natAbs] at hy
    simp [show x₀ ≠ y from fun h ↦ hj (h ▸ hy)]

/-- Vector form of `initTypeVec` for a single particle at `x₀ ∈ boxSet N`. -/
theorem initTypeVec_single {N : ℕ} {x₀ : ℤ} (hx₀ : x₀ ∈ boxSet N) :
    initTypeVec (Finsupp.single x₀ 1) N =
      Pi.single ⟨x₀.natAbs, Nat.lt_succ_of_le (mem_boxSet_iff_natAbs_le.mp hx₀)⟩ (1 : ℝ) := by
  ext j
  rw [initTypeVec_single_apply hx₀, Pi.single_apply]
  split_ifs <;> simp_all [Fin.ext_iff]

/-! ### 2. Direction-Projected Genealogies and Exact Renewal-Simplex Expectation -/

/-- Spatial endpoint reached from `x₀ : ℤ` along a list of nearest-neighbor directions. -/
def dirWalkPos (x₀ : ℤ) : List Bool → ℤ
  | [] => x₀
  | d :: ds => dirWalkPos (x₀ + dirStep d) ds

/-- Base case of `dirWalkPos` at `[]`. -/
@[simp, grind =]
theorem dirWalkPos_nil (x₀ : ℤ) : dirWalkPos x₀ [] = x₀ := rfl

/-- Cons recursion for `dirWalkPos`. -/
@[simp, grind =]
theorem dirWalkPos_cons (x₀ : ℤ) (d : Bool) (ds : List Bool) :
    dirWalkPos x₀ (d :: ds) = dirWalkPos (x₀ + dirStep d) ds := rfl

/-- `walkPos` depends only on the direction projection `u.map Prod.fst`. -/
theorem walkPos_eq_dirWalkPos (x₀ : ℤ) (u : List BrwStep) :
    walkPos x₀ u = dirWalkPos x₀ (u.map Prod.fst) := by
  induction u generalizing x₀ with
  | nil => rfl
  | cons s u ih => rw [walkPos_cons, List.map_cons, dirWalkPos_cons]; exact ih (x₀ + dirStep s.1)

/-- Predicate that every site visited along direction list `ds` starting at `x₀` lies in `S`. -/
def dirStaysIn (S : Set ℤ) (x₀ : ℤ) : List Bool → Prop
  | [] => x₀ ∈ S
  | d :: ds => x₀ ∈ S ∧ dirStaysIn S (x₀ + dirStep d) ds

/-- Base case of `dirStaysIn` at `[]`. -/
@[simp, grind =]
theorem dirStaysIn_nil (S : Set ℤ) (x₀ : ℤ) : dirStaysIn S x₀ [] ↔ x₀ ∈ S := Iff.rfl

/-- Cons recursion for `dirStaysIn`. -/
@[simp, grind =]
theorem dirStaysIn_cons (S : Set ℤ) (x₀ : ℤ) (d : Bool) (ds : List Bool) :
    dirStaysIn S x₀ (d :: ds) ↔ x₀ ∈ S ∧ dirStaysIn S (x₀ + dirStep d) ds := Iff.rfl

/-- `staysIn` depends only on the direction projection `u.map Prod.fst`. -/
theorem staysIn_iff_dirStaysIn (S : Set ℤ) (x₀ : ℤ) (u : List BrwStep) :
    staysIn S x₀ u ↔ dirStaysIn S x₀ (u.map Prod.fst) := by
  induction u generalizing x₀ with
  | nil => rfl
  | cons s u ih =>
    rw [staysIn_cons, List.map_cons, dirStaysIn_cons]
    exact and_congr_right fun _ ↦ ih (x₀ + dirStep s.1)

/-- Any trajectory satisfying `dirStaysIn S x₀ ds` begins at a site `x₀ ∈ S`. -/
theorem dirStaysIn_head_mem {S : Set ℤ} {x₀ : ℤ} {ds : List Bool}
    (h : dirStaysIn S x₀ ds) : x₀ ∈ S := by
  cases ds with
  | nil => exact h
  | cons _ _ => exact h.1

/-- Any trajectory satisfying `dirStaysIn S x₀ ds` ends at `dirWalkPos x₀ ds ∈ S`. -/
theorem dirWalkPos_mem_of_dirStaysIn {S : Set ℤ} {x₀ : ℤ} {ds : List Bool}
    (h : dirStaysIn S x₀ ds) : dirWalkPos x₀ ds ∈ S := by
  induction ds generalizing x₀ with
  | nil => exact h
  | cons _ _ ih => exact ih h.2

/-- Extended count of individuals alive at time `t` on `S` in tree `ω` starting at `x₀` whose
Ulam–Harris direction sequence equals `dirs`. -/
def dirAliveCount (S : Set ℤ) (lam t : ℝ) (ω : SingleTreeSample) (x₀ : ℤ)
    (dirs : List Bool) : ℝ≥0∞ :=
  ∑' u : List BrwStep,
    {u | u.map Prod.fst = dirs ∧ isAliveTreeAt S lam t ω x₀ u}.indicator
      (fun _ ↦ (1 : ℝ≥0∞)) u

/-- Defining unfolding of `dirAliveCount`. -/
theorem dirAliveCount_def (S : Set ℤ) (lam t : ℝ) (ω : SingleTreeSample) (x₀ : ℤ)
    (dirs : List Bool) :
    dirAliveCount S lam t ω x₀ dirs =
      ∑' u : List BrwStep,
        {u | u.map Prod.fst = dirs ∧ isAliveTreeAt S lam t ω x₀ u}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) u := rfl

private def listConsEquiv (α : Type*) : Unit ⊕ (α × List α) ≃ List α where
  toFun | .inl () => [] | .inr p => p.1 :: p.2
  invFun | [] => .inl () | a :: l => .inr (a, l)
  left_inv | .inl () => rfl | .inr _ => rfl
  right_inv | [] => rfl | _ :: _ => rfl

/-- Base case of `dirAliveCount` at `[]`. -/
theorem dirAliveCount_nil (S : Set ℤ) (lam t : ℝ) (ω : SingleTreeSample) (x₀ : ℤ) :
    dirAliveCount S lam t ω x₀ [] =
      {ω' : SingleTreeSample | isAliveTreeAt S lam t ω' x₀ []}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  classical
  rw [dirAliveCount_def]
  have hsingle : (∑' u : List BrwStep,
      {u | u.map Prod.fst = [] ∧ isAliveTreeAt S lam t ω x₀ u}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) u) =
      {u : List BrwStep | u.map Prod.fst = [] ∧ isAliveTreeAt S lam t ω x₀ u}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) [] := by
    refine tsum_eq_single ([] : List BrwStep) fun u hu ↦ Set.indicator_of_notMem ?_ _
    cases u with
    | nil => exact absurd rfl hu
    | cons _ _ => simp
  rw [hsingle]
  simp [Set.indicator_apply]

/-- Cons recursion for `dirAliveCount`. -/
theorem dirAliveCount_cons (S : Set ℤ) (lam t : ℝ) (ω : SingleTreeSample) (x₀ : ℤ)
    (d : Bool) (ds : List Bool) :
    dirAliveCount S lam t ω x₀ (d :: ds) = ∑' k : ℕ,
      {loc : NodeLocalSample |
        x₀ ∈ S ∧ 0 < lam ∧ birthArrivalAge lam loc d k < nodeLifetime loc}.indicator
        (fun _ ↦ dirAliveCount S lam (t - birthArrivalAge lam (ω []) d k)
          (treeShift (d, k) ω) (x₀ + dirStep d) ds) (ω []) := by
  classical
  rw [dirAliveCount_def, ← (listConsEquiv BrwStep).tsum_eq,
    CompleteLattice.summable.tsum_sum CompleteLattice.summable]
  have hnil : (∑' _ : Unit,
      {u : List BrwStep | u.map Prod.fst = d :: ds ∧ isAliveTreeAt S lam t ω x₀ u}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (listConsEquiv BrwStep (.inl ()))) = 0 :=
    tsum_eq_zero_iff.mpr fun _ ↦ Set.indicator_of_notMem (by simp [listConsEquiv]) _
  rw [hnil, zero_add]
  change (∑' p : BrwStep × List BrwStep,
      {u : List BrwStep | u.map Prod.fst = d :: ds ∧ isAliveTreeAt S lam t ω x₀ u}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (p.1 :: p.2)) = _
  rw [tsum_prod']
  have hprod : (∑' a : BrwStep, ∑' b : List BrwStep,
      {u : List BrwStep | u.map Prod.fst = d :: ds ∧ isAliveTreeAt S lam t ω x₀ u}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ((a, b).1 :: (a, b).2)) =
      ∑' p : Bool × ℕ, ∑' v : List BrwStep,
        {u : List BrwStep | u.map Prod.fst = d :: ds ∧ isAliveTreeAt S lam t ω x₀ u}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, p.2) :: v) := rfl
  rw [hprod, tsum_prod']
  rw [tsum_eq_single d]
  · refine tsum_congr fun k ↦ ?_
    by_cases hcond : x₀ ∈ S ∧ 0 < lam ∧
        birthArrivalAge lam (ω []) d k < nodeLifetime (ω [])
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hcond, dirAliveCount_def]
      refine tsum_congr fun v ↦ ?_
      simp [isAliveTreeAt_cons_iff, hcond]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hcond]
      refine tsum_eq_zero_iff.mpr fun v ↦ ?_
      simp only [List.map_cons, List.cons.injEq, true_and, isAliveTreeAt_cons_iff, ite_eq_right_iff,
        one_ne_zero, imp_false, not_and]
      exact fun _ hx hlam hage _ ↦ hcond ⟨hx, hlam, hage⟩
  · intro b hb
    refine tsum_eq_zero_iff.mpr fun k ↦ tsum_eq_zero_iff.mpr fun v ↦
      Set.indicator_of_notMem ?_ _
    simp only [Set.mem_ofPred_eq, List.map_cons, List.cons.injEq]
    exact fun h ↦ hb h.1.1

/-- No lineage is alive at a negative time `t < 0`. -/
theorem dirAliveCount_eq_zero_of_neg (S : Set ℤ) (lam : ℝ) {t : ℝ} (ht : t < 0)
    (ω : SingleTreeSample) (x₀ : ℤ) (dirs : List Bool) :
    dirAliveCount S lam t ω x₀ dirs = 0 := by
  rw [dirAliveCount_def]
  refine tsum_eq_zero_iff.mpr fun u ↦ Set.indicator_of_notMem ?_ _
  rintro ⟨_, h⟩
  linarith [birthTimeTree_nonneg lam ω u, h.2.1]

/-- If the direction list leaves `S`, `dirAliveCount` vanishes identically. -/
theorem dirAliveCount_eq_zero_of_not_dirStaysIn {S : Set ℤ} {x₀ : ℤ} {dirs : List Bool}
    (hnot : ¬ dirStaysIn S x₀ dirs) (lam t : ℝ) (ω : SingleTreeSample) :
    dirAliveCount S lam t ω x₀ dirs = 0 := by
  rw [dirAliveCount_def]
  refine tsum_eq_zero_iff.mpr fun u ↦ Set.indicator_of_notMem ?_ _
  rintro ⟨hmap, h⟩
  exact hnot (hmap ▸ (staysIn_iff_dirStaysIn S x₀ u).mp (staysIn_of_isBornTree h.1))

/-- Joint measurability of `(t, ω) ↦ dirAliveCount S lam t ω x₀ dirs`. -/
theorem measurable_dirAliveCount_uncurry (S : Set ℤ) (lam : ℝ) (x₀ : ℤ) (dirs : List Bool) :
    Measurable fun p : ℝ × SingleTreeSample ↦ dirAliveCount S lam p.1 p.2 x₀ dirs := by
  classical
  induction dirs generalizing x₀ with
  | nil =>
    have heq : (fun p : ℝ × SingleTreeSample ↦ dirAliveCount S lam p.1 p.2 x₀ []) =
        {p : ℝ × SingleTreeSample | x₀ ∈ S ∧ 0 ≤ p.1 ∧ p.1 < nodeLifetime (p.2 [])}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext p; rcases p with ⟨t, ω⟩
      rw [dirAliveCount_nil]
      simp [Set.indicator_apply, isAliveTreeAt_nil_iff]
    rw [heq]
    have hlife_snd : Measurable fun p : ℝ × SingleTreeSample ↦ nodeLifetime (p.2 []) :=
      measurable_nodeLifetime.comp ((measurable_pi_apply ([] : List BrwStep)).comp measurable_snd)
    have hm : MeasurableSet
        {p : ℝ × SingleTreeSample | x₀ ∈ S ∧ 0 ≤ p.1 ∧ p.1 < nodeLifetime (p.2 [])} := by
      have hsub : {p : ℝ × SingleTreeSample | x₀ ∈ S ∧ 0 ≤ p.1 ∧ p.1 < nodeLifetime (p.2 [])} =
          {p | x₀ ∈ S} ∩ ({p | 0 ≤ p.1} ∩ {p | p.1 < nodeLifetime (p.2 [])}) := by
        ext p; simp [Set.mem_ofPred_eq]
      rw [hsub]
      exact (MeasurableSet.const _).inter
        ((measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst hlife_snd))
    exact measurable_const.indicator hm
  | cons d ds ih =>
    have heq : (fun p : ℝ × SingleTreeSample ↦ dirAliveCount S lam p.1 p.2 x₀ (d :: ds)) =
        fun p ↦ ∑' k : ℕ,
          {p' : ℝ × SingleTreeSample |
            x₀ ∈ S ∧ 0 < lam ∧ birthArrivalAge lam (p'.2 []) d k < nodeLifetime (p'.2 [])}.indicator
            (fun p' ↦ dirAliveCount S lam (p'.1 - birthArrivalAge lam (p'.2 []) d k)
              (treeShift (d, k) p'.2) (x₀ + dirStep d) ds) p := by
      funext p; rcases p with ⟨t, ω⟩
      rw [dirAliveCount_cons]
      refine tsum_congr fun k ↦ ?_
      simp [Set.indicator_apply]
    rw [heq]
    refine Measurable.tsum fun k ↦ ?_
    have hroot_snd : Measurable fun p : ℝ × SingleTreeSample ↦ p.2 [] :=
      (measurable_pi_apply ([] : List BrwStep)).comp measurable_snd
    have hage_meas : Measurable fun p : ℝ × SingleTreeSample ↦
        birthArrivalAge lam (p.2 []) d k :=
      (measurable_birthArrivalAge lam d k).comp hroot_snd
    have hlife_meas : Measurable fun p : ℝ × SingleTreeSample ↦ nodeLifetime (p.2 []) :=
      measurable_nodeLifetime.comp hroot_snd
    have hset : MeasurableSet {p : ℝ × SingleTreeSample |
        x₀ ∈ S ∧ 0 < lam ∧ birthArrivalAge lam (p.2 []) d k < nodeLifetime (p.2 [])} := by
      have hsub : {p : ℝ × SingleTreeSample |
          x₀ ∈ S ∧ 0 < lam ∧ birthArrivalAge lam (p.2 []) d k < nodeLifetime (p.2 [])} =
          {p | x₀ ∈ S} ∩ ({p | 0 < lam} ∩
            {p | birthArrivalAge lam (p.2 []) d k < nodeLifetime (p.2 [])}) := by
        ext p; simp [Set.mem_ofPred_eq]
      rw [hsub]
      exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        (measurableSet_lt hage_meas hlife_meas))
    have harg : Measurable fun p : ℝ × SingleTreeSample ↦
        (p.1 - birthArrivalAge lam (p.2 []) d k, treeShift (d, k) p.2) :=
      (measurable_fst.sub hage_meas).prodMk ((measurable_treeShift (d, k)).comp measurable_snd)
    exact ((ih (x₀ + dirStep d)).comp harg).indicator hset

/-- For fixed `t`, `ω ↦ dirAliveCount S lam t ω x₀ dirs` is measurable on `SingleTreeSample`. -/
@[fun_prop]
theorem measurable_dirAliveCount (S : Set ℤ) (lam t : ℝ) (x₀ : ℤ) (dirs : List Bool) :
    Measurable fun ω : SingleTreeSample ↦ dirAliveCount S lam t ω x₀ dirs :=
  (measurable_dirAliveCount_uncurry S lam x₀ dirs).comp
    ((measurable_const (a := t)).prodMk measurable_id)

private lemma measurable_scaledCoord (lam : ℝ) (k : ℕ) :
    Measurable fun w : ℕ → ℝ ↦ Real.toNNReal (w k / lam) :=
  ((measurable_pi_apply k : Measurable fun w : ℕ → ℝ ↦ w k).div_const lam).real_toNNReal

private lemma iIndepFun_scaledStream {lam : ℝ} :
    iIndepFun (fun (k : ℕ) (w : ℕ → ℝ) ↦ Real.toNNReal (w k / lam)) clockStreamMeasure := by
  let _ := isProbabilityMeasure_expMeasure zero_lt_one
  rw [clockStreamMeasure_def]
  exact iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1)
    (X := fun _ (x : ℝ) ↦ Real.toNNReal (x / lam))
    (fun _ ↦ (measurable_id.div_const lam).real_toNNReal)

private lemma hasLaw_scaledStream_expMeasure {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    HasLaw (fun w : ℕ → ℝ ↦ ((Real.toNNReal (w k / lam) : ℝ≥0) : ℝ))
      (ProbabilityTheory.expMeasure (Real.toNNReal lam)) clockStreamMeasure := by
  let _ := isProbabilityMeasure_expMeasure zero_lt_one
  have heval : HasLaw (fun w : ℕ → ℝ ↦ w k)
      (ProbabilityTheory.expMeasure 1) clockStreamMeasure := by
    rw [clockStreamMeasure_def]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1) k).hasLaw
  have hscale : HasLaw (fun w : ℕ → ℝ ↦ lam⁻¹ * w k)
      (ProbabilityTheory.expMeasure (Real.toNNReal lam)) clockStreamMeasure := by
    have hmap : HasLaw ((lam⁻¹ * ·) ∘ fun w : ℕ → ℝ ↦ w k)
        ((ProbabilityTheory.expMeasure 1).map (lam⁻¹ * ·)) clockStreamMeasure :=
      (hasLaw_map (measurable_const_mul lam⁻¹).aemeasurable).comp heval
    rw [TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hlam), one_div, inv_inv] at hmap
    rw [Real.coe_toNNReal lam hlam.le]
    exact hmap
  refine hscale.congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure heval] with w hw
  have hdiv : w k / lam = lam⁻¹ * w k := by ring
  rw [Real.coe_toNNReal', hdiv]
  exact max_eq_left (mul_pos (inv_pos.mpr hlam) hw).le

private lemma arrival_scaledStream_eq {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (w : ℕ → ℝ) :
    (TauCeti.Probability.arrival
        (fun k (u : ℕ → ℝ) ↦ Real.toNNReal (u k / lam)) n w : ℝ) =
      partialInterarrivalSum n w / lam := by
  rw [TauCeti.Probability.arrival_def, partialInterarrivalSum_def, NNReal.coe_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.coe_toNNReal']
  by_cases hw : 0 ≤ w j
  · rw [max_eq_left (div_nonneg hw hlam.le), max_eq_left hw]
  · push Not at hw
    rw [max_eq_right (div_neg_of_neg_of_pos hw hlam).le, max_eq_right hw.le, zero_div]

private lemma lintegral_nnvolume_simplex {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (n : ℕ) :
    (∫⁻ s : ℝ≥0,
      {s' : ℝ≥0 | (s' : ℝ) ≤ t}.indicator
        (fun s' ↦ ENNReal.ofReal (Real.exp (-t) * lam ^ n * (t - (s' : ℝ)) ^ n / n.factorial)) s
      ∂TauCeti.nnvolume) =
      ENNReal.ofReal (Real.exp (-t) * lam ^ n / n.factorial *
        (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) := by
  classical
  let h : ℝ → ℝ := fun x ↦ Real.exp (-t) * lam ^ n * (t - x) ^ n / n.factorial
  let F : ℝ → ℝ≥0∞ := (Set.Iic t).indicator fun x ↦ ENNReal.ofReal (h x)
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp (by unfold h; fun_prop)).indicator measurableSet_Iic
  have hF_eq : (fun s : ℝ≥0 ↦
      {s' : ℝ≥0 | (s' : ℝ) ≤ t}.indicator
        (fun s' ↦ ENNReal.ofReal (Real.exp (-t) * lam ^ n * (t - (s' : ℝ)) ^ n / n.factorial)) s) =
      fun s : ℝ≥0 ↦ F (s : ℝ) := by
    ext s; simp only [F, h, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iic]
  rw [hF_eq, ← lintegral_map (f := F) hF_meas measurable_coe_nnreal_real, TauCeti.map_coe_nnvolume]
  have hind : (Set.Ici (0 : ℝ)).indicator F =
      (Set.Icc (0 : ℝ) t).indicator (fun x ↦ ENNReal.ofReal (h x)) := by
    ext x
    by_cases hx0 : 0 ≤ x <;> by_cases hxt : x ≤ t <;> simp [F, hx0, hxt]
  rw [← lintegral_indicator measurableSet_Ici, hind, lintegral_indicator measurableSet_Icc,
    ← restrict_Ioc_eq_restrict_Icc]
  have hh_int : IntegrableOn h (Set.Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      ((by unfold h; fun_prop : Continuous h).intervalIntegrable 0 t)
  have hh_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 t)] h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    dsimp [h]
    have hsub : 0 ≤ t - x := sub_nonneg.mpr hx.2
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hh_int hh_nn, ← intervalIntegral.integral_of_le ht]
  congr 1
  have hh_eq : h = fun x ↦ (Real.exp (-t) * lam ^ n / n.factorial) * (t - x) ^ n := by
    ext x; dsimp [h]; ring
  rw [hh_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n) t, sub_self, sub_zero, integral_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.cast_succ]

private lemma lintegral_dirAliveCount_nil (S : Set ℤ) (x₀ : ℤ) (lam : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hx₀ : x₀ ∈ S) :
    ∫⁻ ω, dirAliveCount S lam t ω x₀ [] ∂singleTreeMeasure =
      ENNReal.ofReal (Real.exp (-t)) := by
  classical
  have heq : (fun ω : SingleTreeSample ↦ dirAliveCount S lam t ω x₀ []) =
      fun ω : SingleTreeSample ↦
        (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (nodeLifetime (ω [])) := by
    ext ω
    rw [dirAliveCount_nil, Set.indicator_apply, Set.indicator_apply]
    simp [isAliveTreeAt_nil_iff, hx₀, ht]
  have hroot : HasLaw (fun ω : SingleTreeSample ↦ ω []) nodeLocalMeasure singleTreeMeasure := by
    rw [singleTreeMeasure_def]
    exact (measurePreserving_eval_infinitePi (fun _ : List BrwStep ↦ nodeLocalMeasure) []).hasLaw
  have hlife : HasLaw (fun ω : SingleTreeSample ↦ nodeLifetime (ω []))
      (ProbabilityTheory.expMeasure 1) singleTreeMeasure := hasLaw_nodeLifetime.comp hroot
  have hind_meas : Measurable ((Set.Ioi t).indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_Ioi
  have hlife_meas : Measurable fun ω : SingleTreeSample ↦ nodeLifetime (ω []) :=
    measurable_nodeLifetime.comp (measurable_pi_apply ([] : List BrwStep))
  rw [heq, ← lintegral_map (f := (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ≥0∞))) hind_meas hlife_meas,
    hlife.map_eq, lintegral_indicator measurableSet_Ioi, setLIntegral_one,
    TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one t, ite_eq_left ht, one_mul]

private lemma lintegral_dirAliveCount_pos (S : Set ℤ) (x₀ : ℤ) (dirs : List Bool)
    {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) (hstay : dirStaysIn S x₀ dirs) :
    ∫⁻ ω, dirAliveCount S lam t ω x₀ dirs ∂singleTreeMeasure =
      ENNReal.ofReal (Real.exp (-t) * (lam * t) ^ dirs.length / dirs.length.factorial) := by
  classical
  induction dirs generalizing x₀ t with
  | nil => simpa using lintegral_dirAliveCount_nil S x₀ lam ht hstay
  | cons d ds ih =>
    have hx₀ : x₀ ∈ S := hstay.1
    have hstay₁ : dirStaysIn S (x₀ + dirStep d) ds := hstay.2
    have hcongr : (fun ω : SingleTreeSample ↦ dirAliveCount S lam t ω x₀ (d :: ds)) =
        fun ω ↦ ∑' k : ℕ,
          {loc : NodeLocalSample | birthArrivalAge lam loc d k < nodeLifetime loc}.indicator
            (fun _ ↦ dirAliveCount S lam (t - birthArrivalAge lam (ω []) d k)
              (treeShift (d, k) ω) (x₀ + dirStep d) ds) (ω []) := by
      ext ω
      rw [dirAliveCount_cons]
      refine tsum_congr fun k ↦ ?_
      simp [Set.indicator_apply, hx₀, hlam]
    rw [hcongr, lintegral_tsum fun k ↦ ?_]
    swap
    · have hroot : Measurable fun ω : SingleTreeSample ↦ ω [] :=
        measurable_pi_apply ([] : List BrwStep)
      have hset : MeasurableSet {ω : SingleTreeSample |
          birthArrivalAge lam (ω []) d k < nodeLifetime (ω [])} :=
        measurableSet_lt ((measurable_birthArrivalAge lam d k).comp hroot)
          (measurable_nodeLifetime.comp hroot)
      have harg : Measurable fun ω : SingleTreeSample ↦
          (t - birthArrivalAge lam (ω []) d k, treeShift (d, k) ω) :=
        (measurable_const.sub
          ((measurable_birthArrivalAge lam d k).comp hroot)).prodMk
          (measurable_treeShift (d, k))
      exact (((measurable_dirAliveCount_uncurry S lam (x₀ + dirStep d) ds).comp
        harg).indicator hset).aemeasurable
    let G : ℝ → ℝ≥0∞ := (Set.Iic t).indicator fun s ↦
      ENNReal.ofReal (Real.exp (-(t - s)) * (lam * (t - s)) ^ ds.length / ds.length.factorial)
    have hG_meas : Measurable G :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_Iic
    have hk_eval (k : ℕ) :
        (∫⁻ ω, {loc : NodeLocalSample | birthArrivalAge lam loc d k < nodeLifetime loc}.indicator
          (fun _ ↦ dirAliveCount S lam (t - birthArrivalAge lam (ω []) d k)
            (treeShift (d, k) ω) (x₀ + dirStep d) ds) (ω []) ∂singleTreeMeasure) =
        ∫⁻ w : ℕ → ℝ, G (partialInterarrivalSum (k + 1) w / lam) *
          ENNReal.ofReal (Real.exp (-(partialInterarrivalSum (k + 1) w / lam)))
          ∂clockStreamMeasure := by
      let Φ : NodeLocalSample × SingleTreeSample → ℝ≥0∞ := fun p ↦
        {loc : NodeLocalSample | birthArrivalAge lam loc d k < nodeLifetime loc}.indicator
          (fun loc ↦ dirAliveCount S lam (t - birthArrivalAge lam loc d k)
            p.2 (x₀ + dirStep d) ds) p.1
      have hΦ_meas : Measurable Φ := by
        have hset : MeasurableSet {p : NodeLocalSample × SingleTreeSample |
            birthArrivalAge lam p.1 d k < nodeLifetime p.1} :=
          measurableSet_lt ((measurable_birthArrivalAge lam d k).comp measurable_fst)
            (measurable_nodeLifetime.comp measurable_fst)
        have harg : Measurable fun p : NodeLocalSample × SingleTreeSample ↦
            (t - birthArrivalAge lam p.1 d k, p.2) :=
          (measurable_const.sub
            ((measurable_birthArrivalAge lam d k).comp measurable_fst)).prodMk measurable_snd
        have heq : Φ = {p : NodeLocalSample × SingleTreeSample |
            birthArrivalAge lam p.1 d k < nodeLifetime p.1}.indicator
            (fun p ↦ dirAliveCount S lam (t - birthArrivalAge lam p.1 d k)
              p.2 (x₀ + dirStep d) ds) := by
          ext ⟨loc, ω'⟩; simp [Φ, Set.indicator_apply]
        rw [heq]
        exact ((measurable_dirAliveCount_uncurry S lam (x₀ + dirStep d) ds).comp
          harg).indicator hset
      have hroot : HasLaw (fun ω : SingleTreeSample ↦ ω []) nodeLocalMeasure singleTreeMeasure := by
        rw [singleTreeMeasure_def]
        exact (measurePreserving_eval_infinitePi
          (fun _ : List BrwStep ↦ nodeLocalMeasure) []).hasLaw
      have hpair : HasLaw (fun ω : SingleTreeSample ↦ (ω [], treeShift (d, k) ω))
          (nodeLocalMeasure.prod singleTreeMeasure) singleTreeMeasure :=
        (indepFun_root_treeShift.comp measurable_id (measurable_pi_apply (d, k))).hasLaw_prod
          hroot (measurePreserving_treeShift (d, k)).hasLaw
      have hstep1 :
          (∫⁻ ω, Φ (ω [], treeShift (d, k) ω) ∂singleTreeMeasure) =
            ∫⁻ loc, ∫⁻ ω', Φ (loc, ω') ∂singleTreeMeasure ∂nodeLocalMeasure := by
        rw [← lintegral_map hΦ_meas
            ((measurable_pi_apply ([] : List BrwStep)).prodMk (measurable_treeShift (d, k))),
          hpair.map_eq, lintegral_prod _ hΦ_meas.aemeasurable]
      have hinner (loc : NodeLocalSample) :
          (∫⁻ ω', Φ (loc, ω') ∂singleTreeMeasure) =
            {loc' : NodeLocalSample | birthArrivalAge lam loc' d k < nodeLifetime loc'}.indicator
              (fun loc' ↦ G (birthArrivalAge lam loc' d k)) loc := by
        by_cases hage : birthArrivalAge lam loc d k < nodeLifetime loc
        · have hmem : loc ∈ {loc' : NodeLocalSample |
              birthArrivalAge lam loc' d k < nodeLifetime loc'} := Set.mem_ofPred_eq.mpr hage
          have hPhi : (fun ω' ↦ Φ (loc, ω')) = fun ω' ↦
              dirAliveCount S lam (t - birthArrivalAge lam loc d k) ω' (x₀ + dirStep d) ds := by
            ext ω'; simp [Φ, Set.indicator_of_mem hmem]
          rw [Set.indicator_of_mem hmem, hPhi]
          by_cases hle : birthArrivalAge lam loc d k ≤ t
          · rw [ih (x₀ + dirStep d) (sub_nonneg.mpr hle) hstay₁]
            dsimp [G]
            rw [Set.indicator_of_mem (Set.mem_Iic.mpr hle)]
          · push Not at hle
            dsimp [G]
            rw [Set.indicator_of_notMem (s := Set.Iic t) (Set.notMem_Iic.mpr hle)]
            simp_rw [dirAliveCount_eq_zero_of_neg S lam (sub_neg.mpr hle)]
            rw [lintegral_zero]
        · have hnmem : loc ∉ {loc' : NodeLocalSample |
              birthArrivalAge lam loc' d k < nodeLifetime loc'} := mt Set.mem_ofPred_eq.mp hage
          have hPhi (ω' : SingleTreeSample) : Φ (loc, ω') = 0 := by
            simp [Φ, Set.indicator_of_notMem hnmem]
          rw [Set.indicator_of_notMem hnmem]
          simp_rw [hPhi]
          rw [lintegral_zero]
      have hΦ_eq : (fun ω : SingleTreeSample ↦
          {loc : NodeLocalSample | birthArrivalAge lam loc d k < nodeLifetime loc}.indicator
            (fun _ ↦ dirAliveCount S lam (t - birthArrivalAge lam (ω []) d k)
              (treeShift (d, k) ω) (x₀ + dirStep d) ds) (ω [])) =
          fun ω ↦ Φ (ω [], treeShift (d, k) ω) := by
        ext ω; simp [Φ, Set.indicator_apply]
      rw [hΦ_eq, hstep1]
      simp_rw [hinner]
      let τ : (ℕ → ℝ) → ℝ := fun w ↦ partialInterarrivalSum (k + 1) w / lam
      have hτ_meas : Measurable τ := (measurable_partialInterarrivalSum (k + 1)).div_const lam
      let Ψ : ℝ × (ℕ → ℝ) → ℝ≥0∞ := fun q ↦ if τ q.2 < q.1 then G (τ q.2) else 0
      have hΨ_meas : Measurable Ψ :=
        Measurable.ite (measurableSet_lt (hτ_meas.comp measurable_snd) measurable_fst)
          (hG_meas.comp (hτ_meas.comp measurable_snd)) measurable_const
      have hloc_eq : (fun loc : NodeLocalSample ↦
          {loc' : NodeLocalSample | birthArrivalAge lam loc' d k < nodeLifetime loc'}.indicator
            (fun loc' ↦ G (birthArrivalAge lam loc' d k)) loc) =
          fun loc ↦ Ψ (nodeLifetime loc, dirStream loc d) := by
        ext loc
        have hage_eq : birthArrivalAge lam loc d k = τ (dirStream loc d) := by
          rw [birthArrivalAge_def, ite_eq_left hlam]
        simp [Set.indicator_apply, Ψ, ← hage_eq]
      have hpair2 : HasLaw (fun loc : NodeLocalSample ↦ (nodeLifetime loc, dirStream loc d))
          ((ProbabilityTheory.expMeasure 1).prod clockStreamMeasure) nodeLocalMeasure :=
        (indepFun_nodeLifetime_dirStream d).hasLaw_prod hasLaw_nodeLifetime
          (measurePreserving_dirStream d).hasLaw
      rw [hloc_eq,
        ← lintegral_map hΨ_meas (measurable_nodeLifetime.prodMk (measurable_dirStream d)),
        hpair2.map_eq]
      let _ := isProbabilityMeasure_expMeasure zero_lt_one
      rw [lintegral_prod_symm _ hΨ_meas.aemeasurable]
      refine lintegral_congr fun w ↦ ?_
      have hτ_nn : 0 ≤ τ w := div_nonneg (partialInterarrivalSum_nonneg _ _) hlam.le
      have hind_y : (fun y : ℝ ↦ Ψ (y, w)) =
          (Set.Ioi (τ w)).indicator (fun _ ↦ G (τ w)) := by
        ext y; simp [Ψ, Set.indicator_apply]
      rw [hind_y, lintegral_indicator measurableSet_Ioi, setLIntegral_const,
        TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one (τ w), ite_eq_left hτ_nn, one_mul]
    simp_rw [hk_eval]
    let T : ℕ → (ℕ → ℝ) → ℝ≥0 := fun j w ↦ Real.toNNReal (w j / lam)
    let H : ℝ≥0 → ℝ≥0∞ := fun s ↦ G (s : ℝ) * ENNReal.ofReal (Real.exp (-(s : ℝ)))
    have hT_meas : ∀ j, Measurable (T j) := measurable_scaledCoord lam
    have hH_meas : Measurable H :=
      (hG_meas.comp measurable_coe_nnreal_real).mul
        (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp measurable_coe_nnreal_real.neg))
    have htsum_eq : (∑' k : ℕ, ∫⁻ w : ℕ → ℝ, G (partialInterarrivalSum (k + 1) w / lam) *
        ENNReal.ofReal (Real.exp (-(partialInterarrivalSum (k + 1) w / lam)))
        ∂clockStreamMeasure) =
        ∫⁻ w : ℕ → ℝ, ∑' k : ℕ, H (TauCeti.Probability.arrival T (k + 1) w)
          ∂clockStreamMeasure := by
      calc
        (∑' k : ℕ, ∫⁻ w : ℕ → ℝ, G (partialInterarrivalSum (k + 1) w / lam) *
            ENNReal.ofReal (Real.exp (-(partialInterarrivalSum (k + 1) w / lam)))
            ∂clockStreamMeasure)
            = ∑' k : ℕ, ∫⁻ w : ℕ → ℝ, H (TauCeti.Probability.arrival T (k + 1) w)
                ∂clockStreamMeasure := by
              refine tsum_congr fun k ↦ lintegral_congr fun w ↦ ?_
              dsimp [H]; rw [arrival_scaledStream_eq hlam (k + 1) w]
        _ = ∫⁻ w : ℕ → ℝ, ∑' k : ℕ, H (TauCeti.Probability.arrival T (k + 1) w)
              ∂clockStreamMeasure := by
              refine (lintegral_tsum fun k ↦ ?_).symm
              exact (hH_meas.comp
                (TauCeti.Probability.measurable_arrival hT_meas (k + 1))).aemeasurable
    rw [htsum_eq]
    simp_rw [← TauCeti.Probability.lintegral_renewalArrivalMeasure T _ H]
    rw [← Measure.lintegral_bind
        (TauCeti.Probability.measurable_renewalArrivalMeasure hT_meas).aemeasurable
        hH_meas.aemeasurable,
      TauCeti.Probability.bind_renewalArrivalMeasure_of_expMeasure hT_meas iIndepFun_scaledStream
        (hasLaw_scaledStream_expMeasure hlam),
      lintegral_smul_measure, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal lam hlam.le]
    have hH_simp : H = fun s : ℝ≥0 ↦
        {s' : ℝ≥0 | (s' : ℝ) ≤ t}.indicator
          (fun s' ↦ ENNReal.ofReal (Real.exp (-t) * lam ^ ds.length *
            (t - (s' : ℝ)) ^ ds.length / ds.length.factorial)) s := by
      ext s
      by_cases hs : (s : ℝ) ≤ t
      · rw [Set.indicator_of_mem (s := {s' : ℝ≥0 | (s' : ℝ) ≤ t}) (Set.mem_ofPred_eq.mpr hs)]
        dsimp [H, G]
        rw [Set.indicator_of_mem (Set.mem_Iic.mpr hs)]
        have hnn1 : 0 ≤ Real.exp (-(t - (s : ℝ))) *
            (lam * (t - (s : ℝ))) ^ ds.length / ds.length.factorial := by
          have hsub : 0 ≤ t - (s : ℝ) := sub_nonneg.mpr hs
          positivity
        rw [← ENNReal.ofReal_mul hnn1]
        congr 1
        have hexp : Real.exp (-(t - (s : ℝ))) * Real.exp (-(s : ℝ)) = Real.exp (-t) := by
          rw [← Real.exp_add]; ring_nf
        rw [mul_pow]
        calc
          Real.exp (-(t - (s : ℝ))) * (lam ^ ds.length * (t - (s : ℝ)) ^ ds.length) /
              ds.length.factorial * Real.exp (-(s : ℝ))
              = (Real.exp (-(t - (s : ℝ))) * Real.exp (-(s : ℝ))) *
                  lam ^ ds.length * (t - (s : ℝ)) ^ ds.length / ds.length.factorial := by ring
          _ = Real.exp (-t) * lam ^ ds.length * (t - (s : ℝ)) ^ ds.length /
                ds.length.factorial := by rw [hexp]
      · rw [Set.indicator_of_notMem (s := {s' : ℝ≥0 | (s' : ℝ) ≤ t}) (mt Set.mem_ofPred_eq.mp hs)]
        dsimp [H, G]
        rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp hs), zero_mul]
    rw [hH_simp, lintegral_nnvolume_simplex hlam.le ht ds.length, smul_eq_mul,
      ← ENNReal.ofReal_mul (p := lam) hlam.le]
    congr 1
    rw [List.length_cons, Nat.factorial_succ, Nat.cast_mul, mul_pow]
    simp only [div_eq_mul_inv, mul_inv]
    push_cast; ring

/-- Exact renewal-simplex expectation for confined direction lists `dirs` when `0 ≤ lam` and
`0 ≤ t`. -/
theorem lintegral_dirAliveCount_of_dirStaysIn {S : Set ℤ} {x₀ : ℤ} {dirs : List Bool}
    (hstay : dirStaysIn S x₀ dirs) {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    ∫⁻ ω, dirAliveCount S lam t ω x₀ dirs ∂singleTreeMeasure =
      ENNReal.ofReal (Real.exp (-t) * (lam * t) ^ dirs.length / dirs.length.factorial) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · cases dirs with
    | nil => simpa using lintegral_dirAliveCount_nil S x₀ 0 ht hstay
    | cons d ds =>
      have hzero : ∀ ω, dirAliveCount S 0 t ω x₀ (d :: ds) = 0 := fun ω ↦ by
        rw [dirAliveCount_cons]
        exact tsum_eq_zero_iff.mpr fun k ↦
          Set.indicator_of_notMem (fun h ↦ absurd (Set.mem_ofPred_eq.mp h).2.1 (lt_irrefl 0)) _
      simp [hzero]
  · exact lintegral_dirAliveCount_pos S x₀ dirs hlam_pos ht hstay

/-- When the direction list exits `S`, the expected value of `dirAliveCount` vanishes. -/
theorem lintegral_dirAliveCount_of_not_dirStaysIn {S : Set ℤ} {x₀ : ℤ} {dirs : List Bool}
    (hnot : ¬ dirStaysIn S x₀ dirs) (lam t : ℝ) :
    ∫⁻ ω, dirAliveCount S lam t ω x₀ dirs ∂singleTreeMeasure = 0 := by
  simp [dirAliveCount_eq_zero_of_not_dirStaysIn hnot lam t]

/-- Combined indicator form of the renewal-simplex expectation under `singleTreeMeasure`. -/
theorem lintegral_dirAliveCount (S : Set ℤ) (x₀ : ℤ) (dirs : List Bool)
    {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    ∫⁻ ω, dirAliveCount S lam t ω x₀ dirs ∂singleTreeMeasure =
      {ds : List Bool | dirStaysIn S x₀ ds}.indicator
        (fun ds ↦ ENNReal.ofReal (Real.exp (-t) * (lam * t) ^ ds.length / ds.length.factorial))
        dirs := by
  by_cases hstay : dirStaysIn S x₀ dirs
  · rw [Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hstay),
      lintegral_dirAliveCount_of_dirStaysIn hstay hlam ht]
  · rw [Set.indicator_of_notMem (mt Set.mem_ofPred_eq.mp hstay),
      lintegral_dirAliveCount_of_not_dirStaysIn hstay lam t]

end Papers.arxiv_2602_08712
