module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Radisic, "Optimal Equivariant
   Matchings on the 6-Cube with an Application to the King Wen Sequence", arXiv:2601.07175 (v3),
   https://arxiv.org/abs/2601.07175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07175.CubeKleinFour
public import Papers.arxiv_2601_07175.WeightedMatching

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Optimality and Uniqueness of Equivariant Matchings on the Boolean Hypercube

This module formalizes (under standard Lean axioms) the optimality, uniqueness, orbit counts,
cost evaluations, and subgroup obstructions for Klein four-group equivariant perfect matchings
on the Boolean hypercube `CubeVertex n` and on `Hexagram = CubeVertex 6`.

## Main definitions

* `Papers.arxiv_2601_07175.UsesCompOrRev`: Predicate that every edge of a matching pairs a vertex
  with its bitwise complement or bit reversal.
* `Papers.arxiv_2601_07175.FollowsReversePriority`: Predicate that adjacency in a matching is
  given by `priorityPartner`.
* `Papers.arxiv_2601_07175.IsOrbitMatching`: Predicate that every edge of a matching stays
  within the Klein four-group orbit `kleinOrbit`.
* `Papers.arxiv_2601_07175.reversePriorityMatching`: The perfect matching induced by
  `priorityPartner` for `1 ≤ n`.
* `Papers.arxiv_2601_07175.complementMatching`: The perfect matching induced by `cubeComp` for
  `1 ≤ n`.
* `Papers.arxiv_2601_07175.k4OptimalPartner`, `Papers.arxiv_2601_07175.k4OptimalMatching`:
  The per-orbit minimum-Hamming-distance partner map and matching using `cubeCompRev` on generic
  vertices when reversal has distance exceeding `n / 2`.

## Main results

* `Papers.arxiv_2601_07175.reversePriorityMatching_cost_le`,
  `Papers.arxiv_2601_07175.reversePriorityMatching_unique_optimal`,
  `Papers.arxiv_2601_07175.reversePriorityMatching_unique_equivariant_optimal`,
  `Papers.arxiv_2601_07175.reversePriorityMatching_six_existsUnique_optimal`: Global optimality
  and uniqueness of `reversePriorityMatching` among `UsesCompOrRev` (and `kleinPermSubgroup`-
  equivariant `UsesCompOrRev`) perfect matchings for `1 ≤ n` and `n = 6`.
* `Papers.arxiv_2601_07175.card_palindrome_hexagram`,
  `Papers.arxiv_2601_07175.card_antiSymmetric_hexagram`,
  `Papers.arxiv_2601_07175.card_generic_hexagram`,
  `Papers.arxiv_2601_07175.card_kleinOrbitQuotient_hexagram`: Vertex counts (`8`, `8`, `48`) and
  Klein four-group orbit counts (`20` total: `4` palindromic, `4` anti-symmetric, `12` generic).
* `Papers.arxiv_2601_07175.matchingCost_reversePriorityMatching_six`,
  `Papers.arxiv_2601_07175.matchingCost_complementMatching_six`,
  `Papers.arxiv_2601_07175.matchingCost_k4OptimalMatching_six`,
  `Papers.arxiv_2601_07175.k4OptimalMatching_six_unique_optimal`: Exact Hamming costs on the
  6-cube (`120`, `192`, and `96`) and unique optimality of `k4OptimalMatching` among all orbit
  matchings on `Hexagram`.
* `Papers.arxiv_2601_07175.complementMatching_unique`,
  `Papers.arxiv_2601_07175.not_exists_reverseOnly_perfectMatching`: Uniqueness of the
  complement-only matching and non-existence of a reversal-only perfect matching.

## Source correspondence

Formalizes Section 1, Section 2.2 (orbit counts), Section 4
(, , , Cor. 4.10,
), and Section 5 (orbit structure and subgroup matchings) of Radisic
(`arXiv:2601.07175v3`) under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2601_07175

open SimpleGraph

/-! ### Private Group-Action and Coordinate Helpers -/

private theorem coe_cubeCompPerm (n : ℕ) (h : CubeVertex n) :
    cubeCompPerm n h = cubeComp h :=
  rfl

private theorem coe_cubeRevPerm (n : ℕ) (h : CubeVertex n) :
    cubeRevPerm n h = cubeRev h :=
  rfl

private theorem coe_cubeCompRevPerm (n : ℕ) (h : CubeVertex n) :
    cubeCompRevPerm n h = cubeCompRev h :=
  rfl

private theorem cubeCompRevPerm_mem (n : ℕ) :
    cubeCompRevPerm n ∈ kleinPermSubgroup n := by
  rw [← SetLike.mem_coe, kleinPermSubgroup_eq_set]
  simp

private def k4One (n : ℕ) : kleinPermSubgroup n :=
  ⟨1, (kleinPermSubgroup n).one_mem⟩

private def k4Comp (n : ℕ) : kleinPermSubgroup n :=
  ⟨cubeCompPerm n, Subgroup.subset_closure (by simp)⟩

private def k4Rev (n : ℕ) : kleinPermSubgroup n :=
  ⟨cubeRevPerm n, Subgroup.subset_closure (by simp)⟩

private def k4CompRev (n : ℕ) : kleinPermSubgroup n :=
  ⟨cubeCompRevPerm n, cubeCompRevPerm_mem n⟩

@[simp]
private lemma k4One_smul {n : ℕ} (h : CubeVertex n) : k4One n • h = h :=
  one_smul _ h

@[simp]
private lemma k4Comp_smul {n : ℕ} (h : CubeVertex n) : k4Comp n • h = cubeComp h :=
  rfl

@[simp]
private lemma k4Rev_smul {n : ℕ} (h : CubeVertex n) : k4Rev n • h = cubeRev h :=
  rfl

@[simp]
private lemma k4CompRev_smul {n : ℕ} (h : CubeVertex n) : k4CompRev n • h = cubeCompRev h :=
  rfl

private lemma kleinPermSubgroup_smul_cases {n : ℕ}
    (g : kleinPermSubgroup n) (h : CubeVertex n) :
    g • h = h ∨ g • h = cubeComp h ∨ g • h = cubeRev h ∨ g • h = cubeCompRev h := by
  rcases g with ⟨g, hg⟩
  change g ∈ (kleinPermSubgroup n : Set (Equiv.Perm (CubeVertex n))) at hg
  rw [kleinPermSubgroup_eq_set] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma kleinPermSubgroup_comm_of_comm {n : ℕ} (σ : CubeVertex n → CubeVertex n)
    (hcomp : ∀ h, σ (cubeComp h) = cubeComp (σ h))
    (hrev : ∀ h, σ (cubeRev h) = cubeRev (σ h))
    (g : kleinPermSubgroup n) (h : CubeVertex n) :
    σ (g • h) = g • σ h := by
  rcases g with ⟨g, hg⟩
  change g ∈ (kleinPermSubgroup n : Set (Equiv.Perm (CubeVertex n))) at hg
  rw [kleinPermSubgroup_eq_set] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · rfl
  · exact hcomp h
  · exact hrev h
  · simp only [Subgroup.smul_def, Equiv.Perm.smul_def, coe_cubeCompRevPerm,
      cubeCompRev_def, hcomp, hrev]

private lemma isPalindrome_cubeComp_iff {n : ℕ} (h : CubeVertex n) :
    IsPalindrome (cubeComp h) ↔ IsPalindrome h :=
  ⟨fun hp => by simpa [cubeComp_involutive n h] using isPalindrome_cubeComp hp,
    isPalindrome_cubeComp⟩

private lemma isPalindrome_cubeRev_iff {n : ℕ} (h : CubeVertex n) :
    IsPalindrome (cubeRev h) ↔ IsPalindrome h :=
  ⟨fun hp => by_contra fun hnp => not_isPalindrome_cubeRev hnp hp,
    fun hp => by rwa [(isPalindrome_def h).mp hp]⟩

private lemma isAntiSymmetric_cubeComp_iff {n : ℕ} (h : CubeVertex n) :
    IsAntiSymmetric (cubeComp h) ↔ IsAntiSymmetric h :=
  ⟨fun ha => by simpa [cubeComp_involutive n h] using isAntiSymmetric_cubeComp ha,
    isAntiSymmetric_cubeComp⟩

private lemma isAntiSymmetric_cubeRev_iff {n : ℕ} (h : CubeVertex n) :
    IsAntiSymmetric (cubeRev h) ↔ IsAntiSymmetric h :=
  ⟨fun ha => by simpa [cubeRev_involutive n h] using isAntiSymmetric_cubeRev ha,
    isAntiSymmetric_cubeRev⟩

private lemma hammingDist_cubeComp_cubeComp {n : ℕ} (x y : CubeVertex n) :
    hammingDist (cubeComp x) (cubeComp y) = hammingDist x y := by
  rw [hammingDist, hammingDist]
  simp only [cubeComp_apply, (Function.Involutive.injective flipBit_flipBit).ne_iff]

private lemma hammingDist_cubeComp_cubeRev {n : ℕ} (h : CubeVertex n) :
    hammingDist (cubeComp h) (cubeRev (cubeComp h)) = hammingDist h (cubeRev h) := by
  rw [← cubeComp_cubeRev_comm, hammingDist_cubeComp_cubeComp]

private lemma hammingDist_cubeRev_cubeRev {n : ℕ} (h : CubeVertex n) :
    hammingDist (cubeRev h) (cubeRev (cubeRev h)) = hammingDist h (cubeRev h) := by
  rw [cubeRev_involutive n h, hammingDist_comm]

/-! ### Admissibility Predicates and Basic Matchings -/

/-- A subgraph `M` of the complete graph on `CubeVertex n` uses only complement or reversal if
every adjacent pair `(u, v)` satisfies `v = cubeComp u` or `v = cubeRev u`. -/
def UsesCompOrRev {n : ℕ} (M : Subgraph (⊤ : SimpleGraph (CubeVertex n))) : Prop :=
  ∀ u v, M.Adj u v → v = cubeComp u ∨ v = cubeRev u

/-- Definitional characterization of `UsesCompOrRev`. -/
theorem usesCompOrRev_def {n : ℕ} (M : Subgraph (⊤ : SimpleGraph (CubeVertex n))) :
    UsesCompOrRev M ↔ ∀ u v, M.Adj u v → v = cubeComp u ∨ v = cubeRev u :=
  Iff.rfl

/-- A subgraph `M` of the complete graph on `CubeVertex n` follows the reverse-priority rule if
`M.Adj u v` holds if and only if `v = priorityPartner u`. -/
def FollowsReversePriority {n : ℕ} (M : Subgraph (⊤ : SimpleGraph (CubeVertex n))) : Prop :=
  ∀ u v, M.Adj u v ↔ v = priorityPartner u

/-- Definitional characterization of `FollowsReversePriority`. -/
theorem followsReversePriority_def {n : ℕ} (M : Subgraph (⊤ : SimpleGraph (CubeVertex n))) :
    FollowsReversePriority M ↔ ∀ u v, M.Adj u v ↔ v = priorityPartner u :=
  Iff.rfl

/-- A subgraph `M` of the complete graph on `CubeVertex n` is an orbit matching if every adjacent
pair `(u, v)` lies in the same Klein four-group orbit (`v ∈ kleinOrbit u`). -/
def IsOrbitMatching {n : ℕ} (M : Subgraph (⊤ : SimpleGraph (CubeVertex n))) : Prop :=
  ∀ u v, M.Adj u v → v ∈ kleinOrbit u

/-- Definitional characterization of `IsOrbitMatching`. -/
theorem isOrbitMatching_def {n : ℕ} (M : Subgraph (⊤ : SimpleGraph (CubeVertex n))) :
    IsOrbitMatching M ↔ ∀ u v, M.Adj u v → v ∈ kleinOrbit u :=
  Iff.rfl

/-- The reverse-priority matching on `CubeVertex n` for `1 ≤ n`, pairing each vertex `v` with
`priorityPartner v`. -/
def reversePriorityMatching (n : ℕ) (hn : 1 ≤ n) :
    Subgraph (⊤ : SimpleGraph (CubeVertex n)) :=
  matchingOfInvol ⊤ priorityPartner (priorityPartner_involutive n)
    fun v => (top_adj v (priorityPartner v)).mpr (priorityPartner_ne_self hn v).symm

private theorem reversePriorityMatching_verts (n : ℕ) (hn : 1 ≤ n) :
    (reversePriorityMatching n hn).verts = Set.univ :=
  matchingOfInvol_verts ⊤ priorityPartner (priorityPartner_involutive n)
    fun v => (top_adj v (priorityPartner v)).mpr (priorityPartner_ne_self hn v).symm

/-- Two vertices `u` and `v` are adjacent in `reversePriorityMatching n hn` if and only if
`v = priorityPartner u`. -/
@[simp]
theorem reversePriorityMatching_adj (n : ℕ) (hn : 1 ≤ n) (u v : CubeVertex n) :
    (reversePriorityMatching n hn).Adj u v ↔ v = priorityPartner u :=
  matchingOfInvol_adj ⊤ priorityPartner (priorityPartner_involutive n)
    (fun w => (top_adj w (priorityPartner w)).mpr (priorityPartner_ne_self hn w).symm) u v

/-- For `1 ≤ n`, `reversePriorityMatching n hn` is a perfect matching on `CubeVertex n`. -/
theorem reversePriorityMatching_isPerfectMatching (n : ℕ) (hn : 1 ≤ n) :
    (reversePriorityMatching n hn).IsPerfectMatching :=
  matchingOfInvol_isPerfectMatching ⊤ priorityPartner (priorityPartner_involutive n)
    fun v => (top_adj v (priorityPartner v)).mpr (priorityPartner_ne_self hn v).symm

/-- The partner of `v` in `reversePriorityMatching n hn` is `priorityPartner v`. -/
@[simp]
theorem partnerOf_reversePriorityMatching (n : ℕ) (hn : 1 ≤ n) (v : CubeVertex n) :
    partnerOf (reversePriorityMatching_isPerfectMatching n hn) v = priorityPartner v :=
  partnerOf_matchingOfInvol ⊤ priorityPartner (priorityPartner_involutive n)
    (fun w => (top_adj w (priorityPartner w)).mpr (priorityPartner_ne_self hn w).symm) v

/-- Every edge of `reversePriorityMatching n hn` uses either `cubeComp` or `cubeRev`. -/
theorem usesCompOrRev_reversePriorityMatching (n : ℕ) (hn : 1 ≤ n) :
    UsesCompOrRev (reversePriorityMatching n hn) := by
  rw [usesCompOrRev_def]
  intro u v huv
  rw [reversePriorityMatching_adj] at huv
  subst huv
  by_cases hp : IsPalindrome u
  · exact Or.inl (priorityPartner_of_isPalindrome hp)
  · exact Or.inr (priorityPartner_of_not_isPalindrome hp)

/-- `reversePriorityMatching n hn` satisfies `FollowsReversePriority`. -/
theorem followsReversePriority_reversePriorityMatching (n : ℕ) (hn : 1 ≤ n) :
    FollowsReversePriority (reversePriorityMatching n hn) := by
  rw [followsReversePriority_def]
  exact reversePriorityMatching_adj n hn

/-- `reversePriorityMatching n hn` is equivariant under `kleinPermSubgroup n`. -/
theorem isEquivariantMatching_reversePriorityMatching (n : ℕ) (hn : 1 ≤ n) :
    IsEquivariantMatching (kleinPermSubgroup n) (reversePriorityMatching n hn) :=
  isEquivariantMatching_matchingOfInvol (kleinPermSubgroup n) ⊤ priorityPartner
    (priorityPartner_involutive n)
    (fun v => (top_adj v (priorityPartner v)).mpr (priorityPartner_ne_self hn v).symm)
    (kleinPermSubgroup_comm_of_comm priorityPartner priorityPartner_cubeComp
      priorityPartner_cubeRev)

/-- Every edge of `reversePriorityMatching n hn` stays inside the Klein four-group orbit. -/
theorem isOrbitMatching_reversePriorityMatching (n : ℕ) (hn : 1 ≤ n) :
    IsOrbitMatching (reversePriorityMatching n hn) := by
  rw [isOrbitMatching_def]
  intro u v huv
  rw [reversePriorityMatching_adj] at huv
  subst huv
  rw [kleinOrbit_eq_insert]
  by_cases hp : IsPalindrome u
  · simp [priorityPartner_of_isPalindrome hp]
  · simp [priorityPartner_of_not_isPalindrome hp]

/-- The complement-only matching on `CubeVertex n` for `1 ≤ n`, pairing every vertex `v` with
`cubeComp v`. -/
def complementMatching (n : ℕ) (hn : 1 ≤ n) :
    Subgraph (⊤ : SimpleGraph (CubeVertex n)) :=
  matchingOfInvol ⊤ cubeComp (cubeComp_involutive n)
    fun v => (top_adj v (cubeComp v)).mpr (cubeComp_ne_self hn v).symm

/-- Two vertices `u` and `v` are adjacent in `complementMatching n hn` if and only if
`v = cubeComp u`. -/
@[simp]
theorem complementMatching_adj (n : ℕ) (hn : 1 ≤ n) (u v : CubeVertex n) :
    (complementMatching n hn).Adj u v ↔ v = cubeComp u :=
  matchingOfInvol_adj ⊤ cubeComp (cubeComp_involutive n)
    (fun w => (top_adj w (cubeComp w)).mpr (cubeComp_ne_self hn w).symm) u v

/-- For `1 ≤ n`, `complementMatching n hn` is a perfect matching on `CubeVertex n`. -/
theorem complementMatching_isPerfectMatching (n : ℕ) (hn : 1 ≤ n) :
    (complementMatching n hn).IsPerfectMatching :=
  matchingOfInvol_isPerfectMatching ⊤ cubeComp (cubeComp_involutive n)
    fun v => (top_adj v (cubeComp v)).mpr (cubeComp_ne_self hn v).symm

/-- The partner of `v` in `complementMatching n hn` is `cubeComp v`. -/
@[simp]
theorem partnerOf_complementMatching (n : ℕ) (hn : 1 ≤ n) (v : CubeVertex n) :
    partnerOf (complementMatching_isPerfectMatching n hn) v = cubeComp v :=
  partnerOf_matchingOfInvol ⊤ cubeComp (cubeComp_involutive n)
    (fun w => (top_adj w (cubeComp w)).mpr (cubeComp_ne_self hn w).symm) v

/-- Every edge of `complementMatching n hn` satisfies `UsesCompOrRev`. -/
theorem usesCompOrRev_complementMatching (n : ℕ) (hn : 1 ≤ n) :
    UsesCompOrRev (complementMatching n hn) := by
  rw [usesCompOrRev_def]
  intro u v huv
  rw [complementMatching_adj] at huv
  exact Or.inl huv

/-- `complementMatching n hn` is equivariant under `kleinPermSubgroup n`. -/
theorem isEquivariantMatching_complementMatching (n : ℕ) (hn : 1 ≤ n) :
    IsEquivariantMatching (kleinPermSubgroup n) (complementMatching n hn) :=
  isEquivariantMatching_matchingOfInvol (kleinPermSubgroup n) ⊤ cubeComp
    (cubeComp_involutive n)
    (fun v => (top_adj v (cubeComp v)).mpr (cubeComp_ne_self hn v).symm)
    (kleinPermSubgroup_comm_of_comm cubeComp (fun _ => rfl)
      fun h => (cubeComp_cubeRev_comm h).symm)

/-- For `1 ≤ n`, the total Hamming cost of `complementMatching n hn` is `n * 2 ^ (n - 1)`. -/
theorem matchingCost_complementMatching (n : ℕ) (hn : 1 ≤ n) :
    matchingCost hammingDist hammingDist_comm (complementMatching n hn) = n * 2 ^ (n - 1) := by
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  have hcost := matchingCost_matchingOfInvol hammingDist hammingDist_comm cubeComp
    (cubeComp_involutive n)
    fun v => (top_adj v (cubeComp v)).mpr (cubeComp_ne_self hn v).symm
  change 2 * matchingCost hammingDist hammingDist_comm (complementMatching n hn) =
    ∑ v : CubeVertex n, hammingDist v (cubeComp v) at hcost
  rw [hcost]
  simp only [hammingDist_cubeComp, Finset.sum_const, Finset.card_univ, card_cubeVertex,
    smul_eq_mul]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  rw [pow_succ']
  ring

/-! ### General-Dimension Optimality and Uniqueness -/

private lemma hammingDist_priorityPartner_le_of_comp_or_rev {n : ℕ} (v u : CubeVertex n)
    (huv : u ≠ v) (hcr : u = cubeComp v ∨ u = cubeRev v) :
    hammingDist v (priorityPartner v) ≤ hammingDist v u := by
  rcases hcr with rfl | rfl
  · exact hammingDist_priorityPartner_le_cubeComp v
  · have hnp : ¬IsPalindrome v := fun hp => huv ((isPalindrome_def v).mp hp)
    rw [priorityPartner_of_not_isPalindrome hnp]

private lemma hammingDist_priorityPartner_lt_of_comp_or_rev {n : ℕ} (v u : CubeVertex n)
    (huv : u ≠ v) (hup : u ≠ priorityPartner v) (hcr : u = cubeComp v ∨ u = cubeRev v) :
    hammingDist v (priorityPartner v) < hammingDist v u := by
  by_cases hp : IsPalindrome v
  · rw [priorityPartner_of_isPalindrome hp] at hup
    rcases hcr with rfl | rfl
    · exact absurd rfl hup
    · exact absurd ((isPalindrome_def v).mp hp) huv
  · rw [priorityPartner_of_not_isPalindrome hp] at hup
    rcases hcr with rfl | rfl
    · have ha : ¬IsAntiSymmetric v := fun has =>
        hup ((isAntiSymmetric_iff_cubeRev_eq_cubeComp v).mp has).symm
      exact hammingDist_priorityPartner_lt_cubeComp hp ha
    · exact absurd rfl hup

/-- For `1 ≤ n`, `reversePriorityMatching n hn` minimizes total Hamming cost among all perfect
matchings on `CubeVertex n` satisfying `UsesCompOrRev`. -/
theorem reversePriorityMatching_cost_le {n : ℕ} (hn : 1 ≤ n)
    {M : Subgraph (⊤ : SimpleGraph (CubeVertex n))}
    (hM : M.IsPerfectMatching) (hCompRev : UsesCompOrRev M) :
    matchingCost hammingDist hammingDist_comm (reversePriorityMatching n hn) ≤
      matchingCost hammingDist hammingDist_comm M :=
  matchingCost_le_of_pointwise_le hammingDist hammingDist_comm priorityPartner
    (priorityPartner_involutive n)
    (fun v => (top_adj v (priorityPartner v)).mpr (priorityPartner_ne_self hn v).symm)
    (fun v u => u = cubeComp v ∨ u = cubeRev v)
    hammingDist_priorityPartner_le_of_comp_or_rev
    hM ((usesCompOrRev_def M).mp hCompRev)

/-- For `1 ≤ n`, `reversePriorityMatching n hn` is the unique cost-minimizing perfect matching
on `CubeVertex n` among all perfect matchings satisfying `UsesCompOrRev` (in particular, among
all `kleinPermSubgroup n`-equivariant perfect matchings satisfying `UsesCompOrRev`). -/
theorem reversePriorityMatching_unique_optimal {n : ℕ} (hn : 1 ≤ n)
    {M : Subgraph (⊤ : SimpleGraph (CubeVertex n))}
    (hM : M.IsPerfectMatching) (hCompRev : UsesCompOrRev M)
    (hCost : matchingCost hammingDist hammingDist_comm M ≤
      matchingCost hammingDist hammingDist_comm (reversePriorityMatching n hn)) :
    M = reversePriorityMatching n hn :=
  eq_matchingOfInvol_of_pointwise_lt hammingDist hammingDist_comm priorityPartner
    (priorityPartner_involutive n)
    (fun v => (top_adj v (priorityPartner v)).mpr (priorityPartner_ne_self hn v).symm)
    (fun v u => u = cubeComp v ∨ u = cubeRev v)
    hammingDist_priorityPartner_le_of_comp_or_rev
    hammingDist_priorityPartner_lt_of_comp_or_rev
    hM ((usesCompOrRev_def M).mp hCompRev) hCost

/-- For `1 ≤ n`, there exists a unique `kleinPermSubgroup n`-equivariant perfect matching on
`CubeVertex n` satisfying `UsesCompOrRev` that minimizes total Hamming cost among all
`kleinPermSubgroup n`-equivariant perfect matchings satisfying `UsesCompOrRev`, and it is
`reversePriorityMatching n hn`. -/
theorem reversePriorityMatching_unique_equivariant_optimal {n : ℕ} (hn : 1 ≤ n) :
    ∃! M : Subgraph (⊤ : SimpleGraph (CubeVertex n)),
      M.IsPerfectMatching ∧ IsEquivariantMatching (kleinPermSubgroup n) M ∧
      UsesCompOrRev M ∧
      ∀ M' : Subgraph (⊤ : SimpleGraph (CubeVertex n)),
        M'.IsPerfectMatching → IsEquivariantMatching (kleinPermSubgroup n) M' →
        UsesCompOrRev M' →
        matchingCost hammingDist hammingDist_comm M ≤
          matchingCost hammingDist hammingDist_comm M' := by
  refine ⟨reversePriorityMatching n hn,
    ⟨reversePriorityMatching_isPerfectMatching n hn,
      isEquivariantMatching_reversePriorityMatching n hn,
      usesCompOrRev_reversePriorityMatching n hn,
      fun M' hM' _ hCR' => reversePriorityMatching_cost_le hn hM' hCR'⟩, ?_⟩
  rintro M ⟨hM, _, hCR, hMin⟩
  exact reversePriorityMatching_unique_optimal hn hM hCR
    (hMin (reversePriorityMatching n hn)
      (reversePriorityMatching_isPerfectMatching n hn)
      (isEquivariantMatching_reversePriorityMatching n hn)
      (usesCompOrRev_reversePriorityMatching n hn))

/-- For `1 ≤ n`, any subgraph `M` satisfying `FollowsReversePriority M` equals
`reversePriorityMatching n hn`. -/
theorem eq_reversePriorityMatching_of_followsReversePriority {n : ℕ} (hn : 1 ≤ n)
    {M : Subgraph (⊤ : SimpleGraph (CubeVertex n))} (hM : FollowsReversePriority M) :
    M = reversePriorityMatching n hn := by
  rw [followsReversePriority_def] at hM
  refine Subgraph.ext (Set.ext fun v => ?_) (funext fun u => funext fun v => propext ?_)
  · rw [reversePriorityMatching_verts]
    simp only [Set.mem_univ, iff_true]
    exact M.edge_vert ((hM v (priorityPartner v)).mpr rfl)
  · exact (hM u v).trans (reversePriorityMatching_adj n hn u v).symm

/-- Any map `f : CubeVertex n → CubeVertex n` agreeing with `cubeComp` on palindromes and with
`cubeRev` on non-palindromes equals `priorityPartner`. -/
theorem eq_priorityPartner_of_rule {n : ℕ} (f : CubeVertex n → CubeVertex n)
    (hf : (∀ h, IsPalindrome h → f h = cubeComp h) ∧
      (∀ h, ¬IsPalindrome h → f h = cubeRev h)) :
    f = priorityPartner := by
  ext h
  by_cases hp : IsPalindrome h
  · rw [hf.1 h hp, priorityPartner_of_isPalindrome hp]
  · rw [hf.2 h hp, priorityPartner_of_not_isPalindrome hp]

/-- In dimension `0`, the complete graph on `CubeVertex 0` admits no perfect matching. -/
theorem not_exists_isPerfectMatching_zero :
    ¬ ∃ M : Subgraph (⊤ : SimpleGraph (CubeVertex 0)), M.IsPerfectMatching := by
  rintro ⟨M, hM⟩
  let v : CubeVertex 0 := fun i => Fin.elim0 i
  obtain ⟨w, hvw, _⟩ := (Subgraph.isPerfectMatching_iff.mp hM) v
  exact (M.adj_sub hvw).ne (Subsingleton.elim v w)

/-! ### Dimension `6` Vertex and Orbit Counts -/

private def halfToPalHexagram (b : CubeVertex 3) : {h : Hexagram // IsPalindrome h} :=
  ⟨fun i => if hlt : i.val < 3 then b ⟨i.val, hlt⟩ else b ⟨5 - i.val, by omega⟩, by
    rw [isPalindrome_def]
    funext i
    rw [cubeRev_apply]
    fin_cases i <;> rfl⟩

private def palHexagramEquivHalf : CubeVertex 3 ≃ {h : Hexagram // IsPalindrome h} where
  toFun := halfToPalHexagram
  invFun h := fun j => h.1 ⟨j.val, by omega⟩
  left_inv b := by
    funext j
    simp [halfToPalHexagram, j.isLt]
  right_inv h := by
    rcases h with ⟨h, hp⟩
    have hrev : cubeRev h = h := (isPalindrome_def h).mp hp
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact congrFun hrev 3
    · exact congrFun hrev 4
    · exact congrFun hrev 5

private def halfToAntiHexagram (b : CubeVertex 3) : {h : Hexagram // IsAntiSymmetric h} :=
  ⟨fun i => if hlt : i.val < 3 then b ⟨i.val, hlt⟩ else flipBit (b ⟨5 - i.val, by omega⟩), by
    rw [isAntiSymmetric_def]
    intro i
    fin_cases i <;> simp [Fin.rev, flipBit_ne, (flipBit_ne _).symm]⟩

private def antiHexagramEquivHalf : CubeVertex 3 ≃ {h : Hexagram // IsAntiSymmetric h} where
  toFun := halfToAntiHexagram
  invFun h := fun j => h.1 ⟨j.val, by omega⟩
  left_inv b := by
    funext j
    simp [halfToAntiHexagram, j.isLt]
  right_inv h := by
    rcases h with ⟨h, ha⟩
    refine Subtype.ext (funext fun i => ?_)
    have hai := (isAntiSymmetric_def h).mp ha
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact (eq_flipBit_of_ne (hai 3)).symm
    · exact (eq_flipBit_of_ne (hai 4)).symm
    · exact (eq_flipBit_of_ne (hai 5)).symm

/-- There are `8` palindromic hexagrams in `Hexagram = CubeVertex 6`. -/
theorem card_palindrome_hexagram :
    (Finset.univ.filter (IsPalindrome (n := 6))).card = 8 := by
  rw [← Fintype.card_subtype, ← Fintype.card_congr palHexagramEquivHalf, card_cubeVertex]
  norm_num

/-- There are `8` anti-symmetric hexagrams in `Hexagram = CubeVertex 6`. -/
theorem card_antiSymmetric_hexagram :
    (Finset.univ.filter (IsAntiSymmetric (n := 6))).card = 8 := by
  rw [← Fintype.card_subtype, ← Fintype.card_congr antiHexagramEquivHalf, card_cubeVertex]
  norm_num

/-- There are `48` generic hexagrams (neither palindromic nor anti-symmetric) in `Hexagram`. -/
theorem card_generic_hexagram :
    (Finset.univ.filter (fun h : Hexagram ↦ ¬IsPalindrome h ∧ ¬IsAntiSymmetric h)).card = 48 := by
  have h1 : (Finset.univ.filter (IsPalindrome (n := 6))).card +
      (Finset.univ.filter fun h : Hexagram ↦ ¬IsPalindrome h).card =
      (Finset.univ : Finset Hexagram).card :=
    Finset.card_filter_add_card_filter_not _
  have h2 : ((Finset.univ.filter fun h : Hexagram ↦ ¬IsPalindrome h).filter
      (IsAntiSymmetric (n := 6))).card +
      ((Finset.univ.filter fun h : Hexagram ↦ ¬IsPalindrome h).filter
      fun h : Hexagram ↦ ¬IsAntiSymmetric h).card =
      (Finset.univ.filter fun h : Hexagram ↦ ¬IsPalindrome h).card :=
    Finset.card_filter_add_card_filter_not _
  have hanti : (Finset.univ.filter fun h : Hexagram ↦ ¬IsPalindrome h).filter
      (IsAntiSymmetric (n := 6)) = Finset.univ.filter (IsAntiSymmetric (n := 6)) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact not_isPalindrome_of_isAntiSymmetric (by omega : 1 ≤ 6)
  have hgen : (Finset.univ.filter fun h : Hexagram ↦ ¬IsPalindrome h).filter
      (fun h : Hexagram ↦ ¬IsAntiSymmetric h) =
      Finset.univ.filter (fun h : Hexagram ↦ ¬IsPalindrome h ∧ ¬IsAntiSymmetric h) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hanti, hgen] at h2
  rw [Finset.card_univ, card_hexagram, card_palindrome_hexagram] at h1
  rw [card_antiSymmetric_hexagram] at h2
  omega

private def fin4EquivKleinAdd : Fin 4 ≃ Multiplicative (ZMod 2 × ZMod 2) where
  toFun
    | 0 => Multiplicative.ofAdd (0, 0)
    | 1 => Multiplicative.ofAdd (1, 0)
    | 2 => Multiplicative.ofAdd (0, 1)
    | 3 => Multiplicative.ofAdd (1, 1)
  invFun x :=
    if x.toAdd.1.val = 0 then
      if x.toAdd.2.val = 0 then 0 else 2
    else
      if x.toAdd.2.val = 0 then 1 else 3
  left_inv i := by
    fin_cases i <;> rfl
  right_inv x := by
    rcases Fin.exists_fin_two.mp ⟨x.toAdd.1, rfl⟩ with h1 | h1 <;>
      rcases Fin.exists_fin_two.mp ⟨x.toAdd.2, rfl⟩ with h2 | h2
    · rw [show x = Multiplicative.ofAdd (0, 0) from Prod.ext h1 h2]; rfl
    · rw [show x = Multiplicative.ofAdd (0, 1) from Prod.ext h1 h2]; rfl
    · rw [show x = Multiplicative.ofAdd (1, 0) from Prod.ext h1 h2]; rfl
    · rw [show x = Multiplicative.ofAdd (1, 1) from Prod.ext h1 h2]; rfl

private lemma fin4EquivKleinAdd_zero :
    fin4EquivKleinAdd 0 = Multiplicative.ofAdd (0, 0) := rfl

private lemma fin4EquivKleinAdd_one :
    fin4EquivKleinAdd 1 = Multiplicative.ofAdd (1, 0) := rfl

private lemma fin4EquivKleinAdd_two :
    fin4EquivKleinAdd 2 = Multiplicative.ofAdd (0, 1) := rfl

private lemma fin4EquivKleinAdd_three :
    fin4EquivKleinAdd 3 = Multiplicative.ofAdd (1, 1) := rfl

private lemma kleinMulEquiv_zero_zero (n : ℕ) (hn : 2 ≤ n) :
    kleinMulEquiv n hn (Multiplicative.ofAdd (0, 0)) = k4One n :=
  Subtype.ext rfl

private lemma kleinMulEquiv_one_zero (n : ℕ) (hn : 2 ≤ n) :
    kleinMulEquiv n hn (Multiplicative.ofAdd (1, 0)) = k4Comp n :=
  Subtype.ext rfl

private lemma kleinMulEquiv_zero_one (n : ℕ) (hn : 2 ≤ n) :
    kleinMulEquiv n hn (Multiplicative.ofAdd (0, 1)) = k4Rev n :=
  Subtype.ext rfl

private lemma kleinMulEquiv_one_one (n : ℕ) (hn : 2 ≤ n) :
    kleinMulEquiv n hn (Multiplicative.ofAdd (1, 1)) = k4CompRev n :=
  Subtype.ext rfl

private theorem four_mul_card_orbits_eq {n : ℕ} (hn : 2 ≤ n) (α : Type*)
    [Finite α] [MulAction (kleinPermSubgroup n) α] :
    4 * Nat.card (MulAction.orbitRel.Quotient (kleinPermSubgroup n) α) =
      Nat.card (MulAction.fixedBy α (k4One n)) +
      Nat.card (MulAction.fixedBy α (k4Comp n)) +
      Nat.card (MulAction.fixedBy α (k4Rev n)) +
      Nat.card (MulAction.fixedBy α (k4CompRev n)) := by
  classical
  let instFinAlpha : Fintype α := Fintype.ofFinite α
  let instFinMul : Fintype (Multiplicative (ZMod 2 × ZMod 2)) :=
    Fintype.ofEquiv (ZMod 2 × ZMod 2) Multiplicative.ofAdd
  let instFinK4 : Fintype (kleinPermSubgroup n) :=
    Fintype.ofEquiv (Multiplicative (ZMod 2 × ZMod 2)) (kleinMulEquiv n hn).toEquiv
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (kleinPermSubgroup n) α
  have hcardG : Fintype.card (kleinPermSubgroup n) = 4 := by
    rw [Fintype.card_congr (kleinMulEquiv n hn).toEquiv.symm,
      Fintype.card_congr Multiplicative.toAdd]
    decide
  rw [hcardG, mul_comm] at hburn
  rw [Fintype.sum_equiv (kleinMulEquiv n hn).toEquiv.symm _
    (fun x => Fintype.card (MulAction.fixedBy α (kleinMulEquiv n hn x)))
    (fun g => by simp)] at hburn
  rw [Fintype.sum_equiv fin4EquivKleinAdd.symm _
    (fun i : Fin 4 =>
      Fintype.card (MulAction.fixedBy α (kleinMulEquiv n hn (fin4EquivKleinAdd i))))
    (fun x => by simp)] at hburn
  rw [Fin.sum_univ_four] at hburn
  simp only [fin4EquivKleinAdd_zero, fin4EquivKleinAdd_one, fin4EquivKleinAdd_two,
    fin4EquivKleinAdd_three, kleinMulEquiv_zero_zero, kleinMulEquiv_one_zero,
    kleinMulEquiv_zero_one, kleinMulEquiv_one_one, ← Nat.card_eq_fintype_card] at hburn
  exact hburn.symm

private def palindromeSubMulAction (n : ℕ) :
    SubMulAction (kleinPermSubgroup n) (CubeVertex n) where
  carrier := {h | IsPalindrome h}
  smul_mem' g h hp := by
    change IsPalindrome (g • h)
    change IsPalindrome h at hp
    rcases kleinPermSubgroup_smul_cases g h with heq | heq | heq | heq <;> rw [heq]
    · exact hp
    · exact isPalindrome_cubeComp hp
    · exact (isPalindrome_cubeRev_iff h).mpr hp
    · rw [cubeCompRev_def, isPalindrome_cubeComp_iff, isPalindrome_cubeRev_iff]
      exact hp

private def antiSymmetricSubMulAction (n : ℕ) :
    SubMulAction (kleinPermSubgroup n) (CubeVertex n) where
  carrier := {h | IsAntiSymmetric h}
  smul_mem' g h ha := by
    change IsAntiSymmetric (g • h)
    change IsAntiSymmetric h at ha
    rcases kleinPermSubgroup_smul_cases g h with heq | heq | heq | heq <;> rw [heq]
    · exact ha
    · exact isAntiSymmetric_cubeComp ha
    · exact isAntiSymmetric_cubeRev ha
    · rw [cubeCompRev_def]
      exact isAntiSymmetric_cubeComp (isAntiSymmetric_cubeRev ha)

private def genericSubMulAction (n : ℕ) :
    SubMulAction (kleinPermSubgroup n) (CubeVertex n) where
  carrier := {h | ¬IsPalindrome h ∧ ¬IsAntiSymmetric h}
  smul_mem' g h hg := by
    change ¬IsPalindrome (g • h) ∧ ¬IsAntiSymmetric (g • h)
    change ¬IsPalindrome h ∧ ¬IsAntiSymmetric h at hg
    rcases kleinPermSubgroup_smul_cases g h with heq | heq | heq | heq <;> rw [heq]
    · exact hg
    · exact ⟨(isPalindrome_cubeComp_iff h).not.mpr hg.1,
        (isAntiSymmetric_cubeComp_iff h).not.mpr hg.2⟩
    · exact ⟨not_isPalindrome_cubeRev hg.1,
        (isAntiSymmetric_cubeRev_iff h).not.mpr hg.2⟩
    · rw [cubeCompRev_def]
      exact ⟨by rw [isPalindrome_cubeComp_iff, isPalindrome_cubeRev_iff]; exact hg.1,
        by rw [isAntiSymmetric_cubeComp_iff, isAntiSymmetric_cubeRev_iff]; exact hg.2⟩

private noncomputable def subMulActionOrbitEquiv {G X : Type*} [Group G] [MulAction G X]
    (S : SubMulAction G X) :
    MulAction.orbitRel.Quotient G S ≃
      {q : MulAction.orbitRel.Quotient G X //
        ∀ x ∈ MulAction.orbitRel.Quotient.orbit q, x ∈ S} where
  toFun q :=
    Quotient.liftOn' q
      (fun x => ⟨Quotient.mk'' (x : X), fun y hy => by
        rw [MulAction.orbitRel.Quotient.orbit_mk, MulAction.mem_orbit_iff] at hy
        rcases hy with ⟨g, rfl⟩
        exact S.smul_mem g x.2⟩)
      (fun x₁ x₂ h => by
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
        rcases h with ⟨g, rfl⟩
        exact Subtype.ext (MulAction.orbitRel.Quotient.quotient_smul_eq))
  invFun q :=
    have hmem : q.1.out ∈ S :=
      q.2 q.1.out (MulAction.orbitRel.Quotient.mem_orbit.mpr (@Quotient.out_eq' X _ q.1))
    Quotient.mk'' ⟨q.1.out, hmem⟩
  left_inv q := by
    induction q using Quotient.inductionOn' with | _ x =>
    let qx : MulAction.orbitRel.Quotient G X := Quotient.mk'' (x : X)
    have hout : qx.out ∈ qx.orbit :=
      MulAction.orbitRel.Quotient.mem_orbit.mpr (@Quotient.out_eq' X _ qx)
    rw [MulAction.orbitRel.Quotient.orbit_mk, MulAction.mem_orbit_iff] at hout
    rcases hout with ⟨g, hg⟩
    rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨g, Subtype.ext hg⟩
  right_inv q := by
    ext1
    exact @Quotient.out_eq' X _ q.1

private lemma card_fixedBy_eq_self {G α : Type*} [Group G] [MulAction G α] (g : G)
    (hg : ∀ x : α, g • x = x) :
    Nat.card (MulAction.fixedBy α g) = Nat.card α := by
  have e : MulAction.fixedBy α g ≃ α :=
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, hg x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

private lemma card_fixedBy_eq_zero {G α : Type*} [Group G] [MulAction G α] (g : G)
    (hg : ∀ x : α, g • x ≠ x) :
    Nat.card (MulAction.fixedBy α g) = 0 := by
  have hempty : IsEmpty (MulAction.fixedBy α g) := ⟨fun ⟨x, hx⟩ => hg x hx⟩
  exact Nat.card_of_isEmpty

/-- The quotient of `Hexagram` by the action of `kleinPermSubgroup 6` has cardinality `20`. -/
theorem card_kleinOrbitQuotient_hexagram :
    Nat.card (MulAction.orbitRel.Quotient (kleinPermSubgroup 6) Hexagram) = 20 := by
  have hburn := four_mul_card_orbits_eq (by omega : 2 ≤ 6) Hexagram
  have h1 : Nat.card (MulAction.fixedBy Hexagram (k4One 6)) = 64 := by
    rw [card_fixedBy_eq_self (k4One 6) k4One_smul, Nat.card_eq_fintype_card, card_hexagram]
  have h2 : Nat.card (MulAction.fixedBy Hexagram (k4Comp 6)) = 0 :=
    card_fixedBy_eq_zero (k4Comp 6) fun x => cubeComp_ne_self (by omega : 1 ≤ 6) x
  have h3 : Nat.card (MulAction.fixedBy Hexagram (k4Rev 6)) = 8 := by
    have e : MulAction.fixedBy Hexagram (k4Rev 6) ≃ {h : Hexagram // IsPalindrome h} :=
      { toFun := fun x => ⟨x.1, (isPalindrome_def x.1).mpr x.2⟩
        invFun := fun x => ⟨x.1, (isPalindrome_def x.1).mp x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, card_palindrome_hexagram]
  have h4 : Nat.card (MulAction.fixedBy Hexagram (k4CompRev 6)) = 8 := by
    have e : MulAction.fixedBy Hexagram (k4CompRev 6) ≃ {h : Hexagram // IsAntiSymmetric h} :=
      { toFun := fun x => ⟨x.1,
          (isAntiSymmetric_iff_cubeRev_eq_cubeComp x.1).mpr ((cubeCompRev_eq_self_iff x.1).mp x.2)⟩
        invFun := fun x => ⟨x.1,
          (cubeCompRev_eq_self_iff x.1).mpr ((isAntiSymmetric_iff_cubeRev_eq_cubeComp x.1).mp x.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_antiSymmetric_hexagram]
  omega

/-- There are `4` palindromic Klein four-group orbits on `Hexagram`. -/
theorem card_palindromeOrbits_hexagram :
    Nat.card {q : MulAction.orbitRel.Quotient (kleinPermSubgroup 6) Hexagram //
      ∀ h ∈ MulAction.orbitRel.Quotient.orbit q, IsPalindrome h} = 4 := by
  classical
  change Nat.card {q : MulAction.orbitRel.Quotient (kleinPermSubgroup 6) Hexagram //
    ∀ x ∈ MulAction.orbitRel.Quotient.orbit q, x ∈ palindromeSubMulAction 6} = 4
  rw [← Nat.card_congr (subMulActionOrbitEquiv (palindromeSubMulAction 6))]
  have hburn := four_mul_card_orbits_eq (by omega : 2 ≤ 6) (palindromeSubMulAction 6)
  have hcardS : Nat.card (palindromeSubMulAction 6) = 8 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    convert card_palindrome_hexagram
    rfl
  have h1 : Nat.card (MulAction.fixedBy (palindromeSubMulAction 6) (k4One 6)) = 8 :=
    (card_fixedBy_eq_self (k4One 6) fun x => Subtype.ext (k4One_smul x.1)).trans hcardS
  have h2 : Nat.card (MulAction.fixedBy (palindromeSubMulAction 6) (k4Comp 6)) = 0 :=
    card_fixedBy_eq_zero (k4Comp 6) fun x hx =>
      cubeComp_ne_self (by omega : 1 ≤ 6) x.1 (congrArg Subtype.val hx)
  have h3 : Nat.card (MulAction.fixedBy (palindromeSubMulAction 6) (k4Rev 6)) = 8 :=
    (card_fixedBy_eq_self (k4Rev 6) fun x : palindromeSubMulAction 6 =>
      Subtype.ext ((isPalindrome_def x.1).mp x.2)).trans hcardS
  have h4 : Nat.card (MulAction.fixedBy (palindromeSubMulAction 6) (k4CompRev 6)) = 0 :=
    card_fixedBy_eq_zero (k4CompRev 6) fun x hx => by
      have ha : IsAntiSymmetric x.1 :=
        (isAntiSymmetric_iff_cubeRev_eq_cubeComp x.1).mpr
          ((cubeCompRev_eq_self_iff x.1).mp (congrArg Subtype.val hx))
      exact not_isPalindrome_of_isAntiSymmetric (by omega : 1 ≤ 6) ha x.2
  omega

/-- There are `4` anti-symmetric Klein four-group orbits on `Hexagram`. -/
theorem card_antiSymmetricOrbits_hexagram :
    Nat.card {q : MulAction.orbitRel.Quotient (kleinPermSubgroup 6) Hexagram //
      ∀ h ∈ MulAction.orbitRel.Quotient.orbit q, IsAntiSymmetric h} = 4 := by
  classical
  change Nat.card {q : MulAction.orbitRel.Quotient (kleinPermSubgroup 6) Hexagram //
    ∀ x ∈ MulAction.orbitRel.Quotient.orbit q, x ∈ antiSymmetricSubMulAction 6} = 4
  rw [← Nat.card_congr (subMulActionOrbitEquiv (antiSymmetricSubMulAction 6))]
  have hburn := four_mul_card_orbits_eq (by omega : 2 ≤ 6) (antiSymmetricSubMulAction 6)
  have hcardS : Nat.card (antiSymmetricSubMulAction 6) = 8 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    convert card_antiSymmetric_hexagram
    rfl
  have h1 : Nat.card (MulAction.fixedBy (antiSymmetricSubMulAction 6) (k4One 6)) = 8 :=
    (card_fixedBy_eq_self (k4One 6) fun x => Subtype.ext (k4One_smul x.1)).trans hcardS
  have h2 : Nat.card (MulAction.fixedBy (antiSymmetricSubMulAction 6) (k4Comp 6)) = 0 :=
    card_fixedBy_eq_zero (k4Comp 6) fun x hx =>
      cubeComp_ne_self (by omega : 1 ≤ 6) x.1 (congrArg Subtype.val hx)
  have h3 : Nat.card (MulAction.fixedBy (antiSymmetricSubMulAction 6) (k4Rev 6)) = 0 :=
    card_fixedBy_eq_zero (k4Rev 6) fun x hx =>
      not_isPalindrome_of_isAntiSymmetric (by omega : 1 ≤ 6) x.2
        ((isPalindrome_def x.1).mpr (congrArg Subtype.val hx))
  have h4 : Nat.card (MulAction.fixedBy (antiSymmetricSubMulAction 6) (k4CompRev 6)) = 8 :=
    (card_fixedBy_eq_self (k4CompRev 6) fun x : antiSymmetricSubMulAction 6 =>
      Subtype.ext ((cubeCompRev_eq_self_iff x.1).mpr
        ((isAntiSymmetric_iff_cubeRev_eq_cubeComp x.1).mp x.2))).trans hcardS
  omega

/-- There are `12` generic Klein four-group orbits on `Hexagram`. -/
theorem card_genericOrbits_hexagram :
    Nat.card {q : MulAction.orbitRel.Quotient (kleinPermSubgroup 6) Hexagram //
      ∀ h ∈ MulAction.orbitRel.Quotient.orbit q, ¬IsPalindrome h ∧ ¬IsAntiSymmetric h} = 12 := by
  classical
  change Nat.card {q : MulAction.orbitRel.Quotient (kleinPermSubgroup 6) Hexagram //
    ∀ x ∈ MulAction.orbitRel.Quotient.orbit q, x ∈ genericSubMulAction 6} = 12
  rw [← Nat.card_congr (subMulActionOrbitEquiv (genericSubMulAction 6))]
  have hburn := four_mul_card_orbits_eq (by omega : 2 ≤ 6) (genericSubMulAction 6)
  have hcardS : Nat.card (genericSubMulAction 6) = 48 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    convert card_generic_hexagram
    rfl
  have h1 : Nat.card (MulAction.fixedBy (genericSubMulAction 6) (k4One 6)) = 48 :=
    (card_fixedBy_eq_self (k4One 6) fun x => Subtype.ext (k4One_smul x.1)).trans hcardS
  have h2 : Nat.card (MulAction.fixedBy (genericSubMulAction 6) (k4Comp 6)) = 0 :=
    card_fixedBy_eq_zero (k4Comp 6) fun x hx =>
      cubeComp_ne_self (by omega : 1 ≤ 6) x.1 (congrArg Subtype.val hx)
  have h3 : Nat.card (MulAction.fixedBy (genericSubMulAction 6) (k4Rev 6)) = 0 :=
    card_fixedBy_eq_zero (k4Rev 6) fun x hx =>
      x.2.1 ((isPalindrome_def x.1).mpr (congrArg Subtype.val hx))
  have h4 : Nat.card (MulAction.fixedBy (genericSubMulAction 6) (k4CompRev 6)) = 0 :=
    card_fixedBy_eq_zero (k4CompRev 6) fun x hx =>
      x.2.2 ((isAntiSymmetric_iff_cubeRev_eq_cubeComp x.1).mpr
        ((cubeCompRev_eq_self_iff x.1).mp (congrArg Subtype.val hx)))
  omega

/-- There are `12` Klein four-group orbits of cardinality `4` on `Hexagram`. -/
theorem card_sizeFourOrbits_hexagram :
    Nat.card {q : MulAction.orbitRel.Quotient (kleinPermSubgroup 6) Hexagram //
      (MulAction.orbitRel.Quotient.orbit q).ncard = 4} = 12 := by
  have e : {q : MulAction.orbitRel.Quotient (kleinPermSubgroup 6) Hexagram //
      (MulAction.orbitRel.Quotient.orbit q).ncard = 4} ≃
      {q : MulAction.orbitRel.Quotient (kleinPermSubgroup 6) Hexagram //
      ∀ h ∈ MulAction.orbitRel.Quotient.orbit q, ¬IsPalindrome h ∧ ¬IsAntiSymmetric h} :=
    Equiv.subtypeEquivRight fun q => by
      induction q using Quotient.inductionOn' with | _ x =>
      rw [MulAction.orbitRel.Quotient.orbit_mk]
      change (kleinOrbit x).ncard = 4 ↔ ∀ h ∈ kleinOrbit x, ¬IsPalindrome h ∧ ¬IsAntiSymmetric h
      rw [kleinOrbit_ncard_eq_four_iff (by omega : 1 ≤ 6) x]
      constructor
      · rintro ⟨hnp, hna⟩ h hh
        rw [kleinOrbit_eq_insert] at hh
        rcases hh with rfl | rfl | rfl | rfl
        · exact ⟨hnp, hna⟩
        · exact ⟨(isPalindrome_cubeComp_iff x).not.mpr hnp,
            (isAntiSymmetric_cubeComp_iff x).not.mpr hna⟩
        · exact ⟨not_isPalindrome_cubeRev hnp,
            (isAntiSymmetric_cubeRev_iff x).not.mpr hna⟩
        · rw [cubeCompRev_def]
          exact ⟨by rw [isPalindrome_cubeComp_iff, isPalindrome_cubeRev_iff]; exact hnp,
            by rw [isAntiSymmetric_cubeComp_iff, isAntiSymmetric_cubeRev_iff]; exact hna⟩
      · intro hall
        exact hall x (by rw [kleinOrbit_eq_insert]; simp)
  rw [Nat.card_congr e, card_genericOrbits_hexagram]

private lemma isPalindrome_forall_kleinOrbit {n : ℕ} {x : CubeVertex n}
    (hp : IsPalindrome x) : ∀ h ∈ kleinOrbit x, IsPalindrome h := by
  intro h hh
  rw [kleinOrbit_eq_insert] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact hp
  · exact isPalindrome_cubeComp hp
  · exact (isPalindrome_cubeRev_iff x).mpr hp
  · rw [cubeCompRev_def, isPalindrome_cubeComp_iff, isPalindrome_cubeRev_iff]
    exact hp

private lemma isAntiSymmetric_forall_kleinOrbit {n : ℕ} {x : CubeVertex n}
    (ha : IsAntiSymmetric x) : ∀ h ∈ kleinOrbit x, IsAntiSymmetric h := by
  intro h hh
  rw [kleinOrbit_eq_insert] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact ha
  · exact isAntiSymmetric_cubeComp ha
  · exact isAntiSymmetric_cubeRev ha
  · rw [cubeCompRev_def]
    exact isAntiSymmetric_cubeComp (isAntiSymmetric_cubeRev ha)

/-- There are `8` Klein four-group orbits of cardinality `2` on `Hexagram`. -/
theorem card_sizeTwoOrbits_hexagram :
    Nat.card {q : MulAction.orbitRel.Quotient (kleinPermSubgroup 6) Hexagram //
      (MulAction.orbitRel.Quotient.orbit q).ncard = 2} = 8 := by
  classical
  let Q := MulAction.orbitRel.Quotient (kleinPermSubgroup 6) Hexagram
  have e : {q : Q // (MulAction.orbitRel.Quotient.orbit q).ncard = 2} ≃
      {q : Q // ∀ h ∈ MulAction.orbitRel.Quotient.orbit q, IsPalindrome h} ⊕
      {q : Q // ∀ h ∈ MulAction.orbitRel.Quotient.orbit q, IsAntiSymmetric h} :=
    { toFun := fun ⟨q, hq⟩ =>
        if hp : ∀ h ∈ MulAction.orbitRel.Quotient.orbit q, IsPalindrome h then
          Sum.inl ⟨q, hp⟩
        else
          Sum.inr ⟨q, by
            induction q using Quotient.inductionOn' with | _ x =>
            rw [MulAction.orbitRel.Quotient.orbit_mk] at hq hp ⊢
            change (kleinOrbit x).ncard = 2 at hq
            change ¬∀ h ∈ kleinOrbit x, IsPalindrome h at hp
            change ∀ h ∈ kleinOrbit x, IsAntiSymmetric h
            rw [kleinOrbit_ncard_eq_two_iff (by omega : 1 ≤ 6) x] at hq
            have hnp : ¬IsPalindrome x := fun hpx => hp (isPalindrome_forall_kleinOrbit hpx)
            exact isAntiSymmetric_forall_kleinOrbit (hq.resolve_left hnp)⟩
      invFun := Sum.elim
        (fun ⟨q, hp⟩ => ⟨q, by
          induction q using Quotient.inductionOn' with | _ x =>
          rw [MulAction.orbitRel.Quotient.orbit_mk] at hp
          change ∀ h ∈ kleinOrbit x, IsPalindrome h at hp
          exact kleinOrbit_ncard_eq_two_of_isPalindrome (by omega : 1 ≤ 6)
            (hp x (by rw [kleinOrbit_eq_insert]; simp))⟩)
        (fun ⟨q, ha⟩ => ⟨q, by
          induction q using Quotient.inductionOn' with | _ x =>
          rw [MulAction.orbitRel.Quotient.orbit_mk] at ha
          change ∀ h ∈ kleinOrbit x, IsAntiSymmetric h at ha
          exact kleinOrbit_ncard_eq_two_of_isAntiSymmetric (by omega : 1 ≤ 6)
            (ha x (by rw [kleinOrbit_eq_insert]; simp))⟩)
      left_inv := fun ⟨q, hq⟩ => by
        dsimp only
        split_ifs <;> rfl
      right_inv := by
        rintro (⟨q, hp⟩ | ⟨q, ha⟩)
        · dsimp only
          split_ifs
          · rfl
          · contradiction
        · have hnp : ¬∀ h ∈ MulAction.orbitRel.Quotient.orbit q, IsPalindrome h := by
            induction q using Quotient.inductionOn' with | _ x =>
            rw [MulAction.orbitRel.Quotient.orbit_mk] at ha ⊢
            change ∀ h ∈ kleinOrbit x, IsAntiSymmetric h at ha
            change ¬∀ h ∈ kleinOrbit x, IsPalindrome h
            intro hp
            exact not_isPalindrome_of_isAntiSymmetric (by omega : 1 ≤ 6)
              (ha x (by rw [kleinOrbit_eq_insert]; simp))
              (hp x (by rw [kleinOrbit_eq_insert]; simp))
          dsimp only
          split_ifs
          · contradiction
          · rfl }
  rw [Nat.card_congr e, Nat.card_sum, card_palindromeOrbits_hexagram,
    card_antiSymmetricOrbits_hexagram]

/-! ### Dimension `6` Cost Values, `comp ∘ rev` Alternative, and Subgroup Matchings -/

private lemma ite_ne_cubeRev (h : Hexagram) (i j : Fin 6) (hij : Fin.rev i = j) :
    (if h i ≠ cubeRev h i then 1 else 0) = (if h i ≠ h j then 1 else 0) := by
  subst hij
  rfl

private lemma hammingDist_cubeRev_hexagram_eq (h : Hexagram) :
    hammingDist h (cubeRev h) =
      2 * ((if h 0 ≠ h 5 then 1 else 0) +
           (if h 1 ≠ h 4 then 1 else 0) +
           (if h 2 ≠ h 3 then 1 else 0)) := by
  rw [hammingDist, Finset.card_filter, Fin.sum_univ_six,
    ite_ne_cubeRev h 0 5 rfl, ite_ne_cubeRev h 1 4 rfl, ite_ne_cubeRev h 2 3 rfl,
    ite_ne_cubeRev h 3 2 rfl, ite_ne_cubeRev h 4 1 rfl, ite_ne_cubeRev h 5 0 rfl]
  have h50 : (h 5 ≠ h 0) ↔ (h 0 ≠ h 5) := ne_comm
  have h41 : (h 4 ≠ h 1) ↔ (h 1 ≠ h 4) := ne_comm
  have h32 : (h 3 ≠ h 2) ↔ (h 2 ≠ h 3) := ne_comm
  simp only [h50, h41, h32]
  omega

private def toggleBitAt (i : Fin 6) : Hexagram ≃ Hexagram where
  toFun h := Function.update h i (flipBit (h i))
  invFun h := Function.update h i (flipBit (h i))
  left_inv h := by
    ext k
    by_cases hk : k = i <;> simp [hk]
  right_inv h := by
    ext k
    by_cases hk : k = i <;> simp [hk]

private lemma sum_coord_ne_hexagram {i j : Fin 6} (hij : i ≠ j) :
    (∑ h : Hexagram, if h i ≠ h j then 1 else 0) = 32 := by
  have h2 : 2 * (∑ h : Hexagram, if h i ≠ h j then 1 else 0) = 64 := by
    rw [two_mul]
    conv_lhs =>
      rhs
      rw [Fintype.sum_equiv (toggleBitAt i).symm _
        (fun h => if toggleBitAt i h i ≠ toggleBitAt i h j then 1 else 0)
        (fun h => by simp only [Equiv.apply_symm_apply])]
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ h : Hexagram,
        (if h i ≠ h j then 1 else 0) +
          (if toggleBitAt i h i ≠ toggleBitAt i h j then 1 else 0) = 1 := by
      intro h
      have hti : toggleBitAt i h i = flipBit (h i) := Function.update_self i _ h
      have htj : toggleBitAt i h j = h j := Function.update_of_ne hij.symm _ h
      rw [hti, htj]
      rcases Fin.exists_fin_two.mp ⟨h i, rfl⟩ with ha | ha <;>
        rcases Fin.exists_fin_two.mp ⟨h j, rfl⟩ with hb | hb <;>
        simp [ha, hb]
    simp_rw [hpt]
    simp
  omega

private lemma sum_hammingDist_cubeRev_hexagram :
    (∑ h : Hexagram, hammingDist h (cubeRev h)) = 192 := by
  simp_rw [hammingDist_cubeRev_hexagram_eq, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [sum_coord_ne_hexagram (by decide), sum_coord_ne_hexagram (by decide),
    sum_coord_ne_hexagram (by decide)]
  norm_num

/-- On `Hexagram = CubeVertex 6`, `reversePriorityMatching 6 _` has total Hamming cost `120`. -/
theorem matchingCost_reversePriorityMatching_six :
    matchingCost hammingDist hammingDist_comm (reversePriorityMatching 6 (by omega)) = 120 := by
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  have hcost := matchingCost_matchingOfInvol hammingDist hammingDist_comm priorityPartner
    (priorityPartner_involutive 6)
    fun v => (top_adj v (priorityPartner v)).mpr (priorityPartner_ne_self (by omega : 1 ≤ 6) v).symm
  change 2 * matchingCost hammingDist hammingDist_comm (reversePriorityMatching 6 (by omega)) =
    ∑ h : Hexagram, hammingDist h (priorityPartner h) at hcost
  have hpt : ∀ h : Hexagram,
      hammingDist h (priorityPartner h) =
        (if IsPalindrome h then 6 else 0) + hammingDist h (cubeRev h) := by
    intro h
    by_cases hp : IsPalindrome h
    · rw [priorityPartner_of_isPalindrome hp, hammingDist_cubeComp,
        (isPalindrome_def h).mp hp, hammingDist_self]
      simp [hp]
    · rw [priorityPartner_of_not_isPalindrome hp]
      simp [hp]
  rw [hcost]
  simp_rw [hpt, Finset.sum_add_distrib]
  have hpal : (∑ h : Hexagram, if IsPalindrome h then 6 else 0) = 48 := by
    rw [← Finset.sum_filter, Finset.sum_const, card_palindrome_hexagram, smul_eq_mul]
  rw [hpal, sum_hammingDist_cubeRev_hexagram]

/-- On `Hexagram = CubeVertex 6`, `complementMatching 6 _` has total Hamming cost `192`. -/
theorem matchingCost_complementMatching_six :
    matchingCost hammingDist hammingDist_comm (complementMatching 6 (by omega)) = 192 := by
  rw [matchingCost_complementMatching]
  norm_num

private lemma generic_eq_distTwo_union_distFour :
    (Finset.univ.filter fun h : Hexagram ↦ hammingDist h (cubeRev h) = 2) ∪
    (Finset.univ.filter fun h : Hexagram ↦ hammingDist h (cubeRev h) = 4) =
    Finset.univ.filter (fun h : Hexagram ↦ ¬IsPalindrome h ∧ ¬IsAntiSymmetric h) := by
  ext h
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h2 | h4)
    · exact ⟨fun hp => by rw [(isPalindrome_def h).mp hp, hammingDist_self] at h2; omega,
        fun ha => by rw [(hammingDist_cubeRev_eq_iff h).mpr ha] at h2; omega⟩
    · exact ⟨fun hp => by rw [(isPalindrome_def h).mp hp, hammingDist_self] at h4; omega,
        fun ha => by rw [(hammingDist_cubeRev_eq_iff h).mpr ha] at h4; omega⟩
  · rintro ⟨hnp, hna⟩
    have hle := hammingDist_cubeRev_le h
    have hne0 : hammingDist h (cubeRev h) ≠ 0 := fun h0 =>
      hnp ((isPalindrome_iff_eq_cubeRev h).mpr (hammingDist_eq_zero.mp h0))
    have hne6 : hammingDist h (cubeRev h) ≠ 6 := (hammingDist_cubeRev_eq_iff h).not.mpr hna
    have heven := hammingDist_cubeRev_hexagram_eq h
    omega

private lemma filter_generic_dist_eq (d : ℕ) (hd0 : d ≠ 0) (hd6 : d ≠ 6) :
    (Finset.univ.filter fun h : Hexagram ↦
      ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = d) =
    Finset.univ.filter fun h : Hexagram ↦ hammingDist h (cubeRev h) = d := by
  refine Finset.filter_congr fun h _ => ⟨fun ⟨_, _, hd⟩ => hd, fun hd => ⟨?_, ?_, hd⟩⟩
  · intro hp; rw [(isPalindrome_def h).mp hp, hammingDist_self] at hd; omega
  · intro ha; rw [(hammingDist_cubeRev_eq_iff h).mpr ha] at hd; omega

/-- Exactly `24` generic hexagrams have `hammingDist h (cubeRev h) = 2` (forming `12` pairs). -/
theorem card_generic_distTwo_hexagram :
    (Finset.univ.filter fun h : Hexagram ↦
      ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = 2).card = 24 := by
  rw [filter_generic_dist_eq 2 (by omega) (by omega)]
  let swapHalf : Hexagram → Hexagram := fun h i => if i.val < 3 then h i else flipBit (h i)
  have hswapSum : ∀ h : Hexagram,
      hammingDist h (cubeRev h) + hammingDist (swapHalf h) (cubeRev (swapHalf h)) = 6 := by
    intro h
    rw [hammingDist_cubeRev_hexagram_eq h, hammingDist_cubeRev_hexagram_eq (swapHalf h)]
    have hpair : ∀ a b : Fin 2,
        (if a ≠ b then 1 else 0) + (if a ≠ flipBit b then 1 else 0) = 1 := by
      intro a b; fin_cases a <;> fin_cases b <;> rfl
    have h05 := hpair (h 0) (h 5)
    have h14 := hpair (h 1) (h 4)
    have h23 := hpair (h 2) (h 3)
    have hs0 : swapHalf h 0 = h 0 := rfl
    have hs1 : swapHalf h 1 = h 1 := rfl
    have hs2 : swapHalf h 2 = h 2 := rfl
    have hs3 : swapHalf h 3 = flipBit (h 3) := rfl
    have hs4 : swapHalf h 4 = flipBit (h 4) := rfl
    have hs5 : swapHalf h 5 = flipBit (h 5) := rfl
    rw [hs0, hs1, hs2, hs3, hs4, hs5]
    omega
  have hdisj : Disjoint
      (Finset.univ.filter fun h : Hexagram ↦ hammingDist h (cubeRev h) = 2)
      (Finset.univ.filter fun h : Hexagram ↦ hammingDist h (cubeRev h) = 4) := by
    rw [Finset.disjoint_filter]; intro _ _ h2 h4; omega
  have h24 : (Finset.univ.filter fun h : Hexagram ↦ hammingDist h (cubeRev h) = 2).card +
      (Finset.univ.filter fun h : Hexagram ↦ hammingDist h (cubeRev h) = 4).card = 48 := by
    rw [← Finset.card_union_of_disjoint hdisj, generic_eq_distTwo_union_distFour,
      card_generic_hexagram]
  have hbij :
      (Finset.univ.filter fun h : Hexagram ↦ hammingDist h (cubeRev h) = 2).card =
      (Finset.univ.filter fun h : Hexagram ↦ hammingDist h (cubeRev h) = 4).card := by
    refine Finset.card_bij (fun h _ => swapHalf h) ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      have := hswapSum h; omega
    · intro h₁ _ h₂ _ heq
      funext i
      have hi := congrFun heq i
      dsimp only [swapHalf] at hi
      split_ifs at hi
      · exact hi
      · exact (Function.Involutive.injective flipBit_flipBit) hi
    · intro h hh
      refine ⟨swapHalf h, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        have := hswapSum h; omega
      · funext i
        dsimp only [swapHalf]
        split_ifs
        · rfl
        · exact flipBit_flipBit (h i)
  omega

/-- Exactly `24` generic hexagrams have `hammingDist h (cubeRev h) = 4` (forming `12` pairs). -/
theorem card_generic_distFour_hexagram :
    (Finset.univ.filter fun h : Hexagram ↦
      ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = 4).card = 24 := by
  rw [filter_generic_dist_eq 4 (by omega) (by omega)]
  have hdisj : Disjoint
      (Finset.univ.filter fun h : Hexagram ↦ hammingDist h (cubeRev h) = 2)
      (Finset.univ.filter fun h : Hexagram ↦ hammingDist h (cubeRev h) = 4) := by
    rw [Finset.disjoint_filter]; intro _ _ h2 h4; omega
  have h2 := card_generic_distTwo_hexagram
  rw [filter_generic_dist_eq 2 (by omega) (by omega)] at h2
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [generic_eq_distTwo_union_distFour, card_generic_hexagram, h2] at hsum
  omega

/-- On `Hexagram = CubeVertex 6`, there exists a unique `kleinPermSubgroup 6`-equivariant perfect
matching using only complement or reversal that minimizes total Hamming distance; it is
`reversePriorityMatching 6 _`, with total cost `120` versus `192` for `complementMatching 6 _`. -/
theorem reversePriorityMatching_six_existsUnique_optimal :
    (∃! M : Subgraph (⊤ : SimpleGraph Hexagram),
      M.IsPerfectMatching ∧ IsEquivariantMatching (kleinPermSubgroup 6) M ∧
      UsesCompOrRev M ∧
      ∀ M' : Subgraph (⊤ : SimpleGraph Hexagram),
        M'.IsPerfectMatching → IsEquivariantMatching (kleinPermSubgroup 6) M' →
        UsesCompOrRev M' →
        matchingCost hammingDist hammingDist_comm M ≤
          matchingCost hammingDist hammingDist_comm M') ∧
    matchingCost hammingDist hammingDist_comm (reversePriorityMatching 6 (by omega)) = 120 ∧
    matchingCost hammingDist hammingDist_comm (complementMatching 6 (by omega)) = 192 :=
  ⟨reversePriorityMatching_unique_equivariant_optimal (by omega : 1 ≤ 6),
    matchingCost_reversePriorityMatching_six,
    matchingCost_complementMatching_six⟩

/-- The per-orbit minimum-Hamming-distance partner map on `CubeVertex n`: use `cubeComp h` on
palindromes, `cubeRev h` on anti-symmetric vertices, and `if hammingDist h (cubeRev h) ≤ n / 2`
`then cubeRev h else cubeCompRev h` on generic vertices. -/
def k4OptimalPartner {n : ℕ} (h : CubeVertex n) : CubeVertex n :=
  if IsPalindrome h then cubeComp h
  else if IsAntiSymmetric h then cubeRev h
  else if hammingDist h (cubeRev h) ≤ n / 2 then cubeRev h
  else cubeCompRev h

/-- Definitional unfolding of `k4OptimalPartner`. -/
theorem k4OptimalPartner_def {n : ℕ} (h : CubeVertex n) :
    k4OptimalPartner h =
      if IsPalindrome h then cubeComp h
      else if IsAntiSymmetric h then cubeRev h
      else if hammingDist h (cubeRev h) ≤ n / 2 then cubeRev h
      else cubeCompRev h :=
  rfl

/-- On palindromes, `k4OptimalPartner` returns `cubeComp h`. -/
@[simp]
theorem k4OptimalPartner_of_isPalindrome {n : ℕ} {h : CubeVertex n} (hp : IsPalindrome h) :
    k4OptimalPartner h = cubeComp h := by
  simp [k4OptimalPartner_def, hp]

/-- On anti-symmetric vertices, `k4OptimalPartner` returns `cubeRev h`. -/
@[simp]
theorem k4OptimalPartner_of_isAntiSymmetric {n : ℕ} {h : CubeVertex n}
    (ha : IsAntiSymmetric h) :
    k4OptimalPartner h = cubeRev h := by
  by_cases hp : IsPalindrome h
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [k4OptimalPartner_of_isPalindrome hp]
      exact Subsingleton.elim _ _
    · exact absurd hp (not_isPalindrome_of_isAntiSymmetric hn ha)
  · simp [k4OptimalPartner_def, hp, ha]

private lemma k4OptimalPartner_of_generic_le {n : ℕ} {h : CubeVertex n}
    (hp : ¬IsPalindrome h) (ha : ¬IsAntiSymmetric h)
    (hle : hammingDist h (cubeRev h) ≤ n / 2) :
    k4OptimalPartner h = cubeRev h := by
  simp [k4OptimalPartner_def, hp, ha, hle]

private lemma k4OptimalPartner_of_generic_gt {n : ℕ} {h : CubeVertex n}
    (hp : ¬IsPalindrome h) (ha : ¬IsAntiSymmetric h)
    (hgt : ¬hammingDist h (cubeRev h) ≤ n / 2) :
    k4OptimalPartner h = cubeCompRev h := by
  simp [k4OptimalPartner_def, hp, ha, hgt]

/-- `k4OptimalPartner` is an involution on `CubeVertex n`. -/
theorem k4OptimalPartner_involutive (n : ℕ) :
    Function.Involutive (k4OptimalPartner (n := n)) := by
  intro h
  by_cases hp : IsPalindrome h
  · rw [k4OptimalPartner_of_isPalindrome hp,
      k4OptimalPartner_of_isPalindrome (isPalindrome_cubeComp hp),
      cubeComp_involutive n h]
  · by_cases ha : IsAntiSymmetric h
    · rw [k4OptimalPartner_of_isAntiSymmetric ha,
        k4OptimalPartner_of_isAntiSymmetric (isAntiSymmetric_cubeRev ha),
        cubeRev_involutive n h]
    · by_cases hle : hammingDist h (cubeRev h) ≤ n / 2
      · have hp' : ¬IsPalindrome (cubeRev h) := not_isPalindrome_cubeRev hp
        have ha' : ¬IsAntiSymmetric (cubeRev h) := (isAntiSymmetric_cubeRev_iff h).not.mpr ha
        have hle' : hammingDist (cubeRev h) (cubeRev (cubeRev h)) ≤ n / 2 := by
          simpa [hammingDist_cubeRev_cubeRev] using hle
        rw [k4OptimalPartner_of_generic_le hp ha hle,
          k4OptimalPartner_of_generic_le hp' ha' hle',
          cubeRev_involutive n h]
      · have hp' : ¬IsPalindrome (cubeCompRev h) := by
          rw [cubeCompRev_def, isPalindrome_cubeComp_iff]
          exact not_isPalindrome_cubeRev hp
        have ha' : ¬IsAntiSymmetric (cubeCompRev h) := by
          rw [cubeCompRev_def, isAntiSymmetric_cubeComp_iff, isAntiSymmetric_cubeRev_iff]
          exact ha
        have hgt' : ¬hammingDist (cubeCompRev h) (cubeRev (cubeCompRev h)) ≤ n / 2 := by
          rw [cubeCompRev_def, ← cubeComp_cubeRev_comm, hammingDist_cubeComp_cubeComp,
            hammingDist_cubeRev_cubeRev]
          exact hle
        rw [k4OptimalPartner_of_generic_gt hp ha hle,
          k4OptimalPartner_of_generic_gt hp' ha' hgt',
          cubeCompRev_involutive n h]

/-- In positive dimension `1 ≤ n`, `k4OptimalPartner` has no fixed points. -/
theorem k4OptimalPartner_ne_self {n : ℕ} (hn : 1 ≤ n) (h : CubeVertex n) :
    k4OptimalPartner h ≠ h := by
  by_cases hp : IsPalindrome h
  · rw [k4OptimalPartner_of_isPalindrome hp]
    exact cubeComp_ne_self hn h
  · by_cases ha : IsAntiSymmetric h
    · rw [k4OptimalPartner_of_isAntiSymmetric ha]
      exact fun heq => hp ((isPalindrome_def h).mpr heq)
    · by_cases hle : hammingDist h (cubeRev h) ≤ n / 2
      · rw [k4OptimalPartner_of_generic_le hp ha hle]
        exact fun heq => hp ((isPalindrome_def h).mpr heq)
      · rw [k4OptimalPartner_of_generic_gt hp ha hle]
        exact fun heq => ha ((isAntiSymmetric_iff_cubeRev_eq_cubeComp h).mpr
          ((cubeCompRev_eq_self_iff h).mp heq))

private lemma k4OptimalPartner_cubeComp {n : ℕ} (h : CubeVertex n) :
    k4OptimalPartner (cubeComp h) = cubeComp (k4OptimalPartner h) := by
  simp only [k4OptimalPartner_def, isPalindrome_cubeComp_iff, isAntiSymmetric_cubeComp_iff,
    hammingDist_cubeComp_cubeRev]
  split_ifs <;> simp [cubeComp_cubeRev_comm, cubeCompRev_def]

private lemma k4OptimalPartner_cubeRev {n : ℕ} (h : CubeVertex n) :
    k4OptimalPartner (cubeRev h) = cubeRev (k4OptimalPartner h) := by
  simp only [k4OptimalPartner_def, isPalindrome_cubeRev_iff, isAntiSymmetric_cubeRev_iff,
    hammingDist_cubeRev_cubeRev]
  split_ifs <;> simp [cubeComp_cubeRev_comm, cubeCompRev_def]

/-- The per-orbit minimum-Hamming-distance matching on `CubeVertex n` for `1 ≤ n`. -/
def k4OptimalMatching (n : ℕ) (hn : 1 ≤ n) :
    Subgraph (⊤ : SimpleGraph (CubeVertex n)) :=
  matchingOfInvol ⊤ k4OptimalPartner (k4OptimalPartner_involutive n)
    fun v => (top_adj v (k4OptimalPartner v)).mpr (k4OptimalPartner_ne_self hn v).symm

/-- Two vertices `u` and `v` are adjacent in `k4OptimalMatching n hn` if and only if
`v = k4OptimalPartner u`. -/
@[simp]
theorem k4OptimalMatching_adj (n : ℕ) (hn : 1 ≤ n) (u v : CubeVertex n) :
    (k4OptimalMatching n hn).Adj u v ↔ v = k4OptimalPartner u :=
  matchingOfInvol_adj ⊤ k4OptimalPartner (k4OptimalPartner_involutive n)
    (fun w => (top_adj w (k4OptimalPartner w)).mpr (k4OptimalPartner_ne_self hn w).symm) u v

/-- For `1 ≤ n`, `k4OptimalMatching n hn` is a perfect matching on `CubeVertex n`. -/
theorem k4OptimalMatching_isPerfectMatching (n : ℕ) (hn : 1 ≤ n) :
    (k4OptimalMatching n hn).IsPerfectMatching :=
  matchingOfInvol_isPerfectMatching ⊤ k4OptimalPartner (k4OptimalPartner_involutive n)
    fun v => (top_adj v (k4OptimalPartner v)).mpr (k4OptimalPartner_ne_self hn v).symm

/-- The partner of `v` in `k4OptimalMatching n hn` is `k4OptimalPartner v`. -/
@[simp]
theorem partnerOf_k4OptimalMatching (n : ℕ) (hn : 1 ≤ n) (v : CubeVertex n) :
    partnerOf (k4OptimalMatching_isPerfectMatching n hn) v = k4OptimalPartner v :=
  partnerOf_matchingOfInvol ⊤ k4OptimalPartner (k4OptimalPartner_involutive n)
    (fun w => (top_adj w (k4OptimalPartner w)).mpr (k4OptimalPartner_ne_self hn w).symm) v

/-- `k4OptimalMatching n hn` is equivariant under `kleinPermSubgroup n`. -/
theorem isEquivariantMatching_k4OptimalMatching (n : ℕ) (hn : 1 ≤ n) :
    IsEquivariantMatching (kleinPermSubgroup n) (k4OptimalMatching n hn) :=
  isEquivariantMatching_matchingOfInvol (kleinPermSubgroup n) ⊤ k4OptimalPartner
    (k4OptimalPartner_involutive n)
    (fun v => (top_adj v (k4OptimalPartner v)).mpr (k4OptimalPartner_ne_self hn v).symm)
    (kleinPermSubgroup_comm_of_comm k4OptimalPartner k4OptimalPartner_cubeComp
      k4OptimalPartner_cubeRev)

/-- Every edge of `k4OptimalMatching n hn` stays within the Klein four-group orbit. -/
theorem isOrbitMatching_k4OptimalMatching (n : ℕ) (hn : 1 ≤ n) :
    IsOrbitMatching (k4OptimalMatching n hn) := by
  rw [isOrbitMatching_def]
  intro u v huv
  rw [k4OptimalMatching_adj] at huv
  subst huv
  rw [kleinOrbit_eq_insert, k4OptimalPartner_def]
  split_ifs <;> simp

private lemma hammingDist_cubeRev_generic_hexagram {h : Hexagram}
    (hp : ¬IsPalindrome h) (ha : ¬IsAntiSymmetric h) :
    hammingDist h (cubeRev h) = 2 ∨ hammingDist h (cubeRev h) = 4 := by
  have hle : hammingDist h (cubeRev h) ≤ 6 := hammingDist_cubeRev_le h
  have hne0 : hammingDist h (cubeRev h) ≠ 0 := fun h0 =>
    hp ((isPalindrome_iff_eq_cubeRev h).mpr (hammingDist_eq_zero.mp h0))
  have hne6 : hammingDist h (cubeRev h) ≠ 6 :=
    (hammingDist_cubeRev_eq_iff h).not.mpr ha
  have heven := hammingDist_cubeRev_hexagram_eq h
  omega

/-- On `Hexagram = CubeVertex 6`, `k4OptimalMatching 6 _` has total Hamming cost `96`. -/
theorem matchingCost_k4OptimalMatching_six :
    matchingCost hammingDist hammingDist_comm (k4OptimalMatching 6 (by omega)) = 96 := by
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  have hcost := matchingCost_matchingOfInvol hammingDist hammingDist_comm k4OptimalPartner
    (k4OptimalPartner_involutive 6)
    fun v => (top_adj v (k4OptimalPartner v)).mpr
      (k4OptimalPartner_ne_self (by omega : 1 ≤ 6) v).symm
  change 2 * matchingCost hammingDist hammingDist_comm (k4OptimalMatching 6 (by omega)) =
    ∑ h : Hexagram, hammingDist h (k4OptimalPartner h) at hcost
  have hpt : ∀ h : Hexagram,
      hammingDist h (k4OptimalPartner h) =
        (if IsPalindrome h then 4 else 0) +
        (if IsAntiSymmetric h then 4 else 0) + 2 := by
    intro h
    by_cases hp : IsPalindrome h
    · have hna : ¬IsAntiSymmetric h := fun ha =>
        not_isPalindrome_of_isAntiSymmetric (by omega : 1 ≤ 6) ha hp
      rw [k4OptimalPartner_of_isPalindrome hp, hammingDist_cubeComp]
      simp [hp, hna]
    · by_cases ha : IsAntiSymmetric h
      · rw [k4OptimalPartner_of_isAntiSymmetric ha, (hammingDist_cubeRev_eq_iff h).mpr ha]
        simp [hp, ha]
      · have hsum : hammingDist h (cubeRev h) + hammingDist h (cubeCompRev h) = 6 :=
          hammingDist_cubeRev_add_cubeCompRev h
        rcases hammingDist_cubeRev_generic_hexagram hp ha with h2 | h4
        · have hle : hammingDist h (cubeRev h) ≤ 6 / 2 := by omega
          rw [k4OptimalPartner_of_generic_le hp ha hle, h2]
          simp [hp, ha]
        · have hgt : ¬hammingDist h (cubeRev h) ≤ 6 / 2 := by omega
          rw [k4OptimalPartner_of_generic_gt hp ha hgt]
          simp [hp, ha]
          omega
  rw [hcost]
  simp_rw [hpt, Finset.sum_add_distrib]
  have hpal : (∑ h : Hexagram, if IsPalindrome h then 4 else 0) = 32 := by
    rw [← Finset.sum_filter, Finset.sum_const, card_palindrome_hexagram, smul_eq_mul]
  have hanti : (∑ h : Hexagram, if IsAntiSymmetric h then 4 else 0) = 32 := by
    rw [← Finset.sum_filter, Finset.sum_const, card_antiSymmetric_hexagram, smul_eq_mul]
  have htwo : (∑ _h : Hexagram, 2) = 128 := by
    rw [Finset.sum_const, Finset.card_univ, card_hexagram, smul_eq_mul]
  rw [hpal, hanti, htwo]

private lemma hammingDist_k4OptimalPartner_lt_hexagram (v u : Hexagram)
    (huv : u ≠ v) (hup : u ≠ k4OptimalPartner v) (horb : u ∈ kleinOrbit v) :
    hammingDist v (k4OptimalPartner v) < hammingDist v u := by
  rw [kleinOrbit_eq_insert] at horb
  rcases horb with rfl | rfl | rfl | rfl
  · exact absurd rfl huv
  · by_cases hp : IsPalindrome v
    · rw [k4OptimalPartner_of_isPalindrome hp] at hup
      exact absurd rfl hup
    · by_cases ha : IsAntiSymmetric v
      · rw [k4OptimalPartner_of_isAntiSymmetric ha] at hup
        exact absurd ((isAntiSymmetric_iff_cubeRev_eq_cubeComp v).mp ha).symm hup
      · rw [hammingDist_cubeComp]
        rcases hammingDist_cubeRev_generic_hexagram hp ha with h2 | h4
        · rw [k4OptimalPartner_of_generic_le hp ha (by omega)]
          omega
        · rw [k4OptimalPartner_of_generic_gt hp ha (by omega)]
          have hsum := hammingDist_cubeRev_add_cubeCompRev v
          omega
  · by_cases hp : IsPalindrome v
    · exact absurd ((isPalindrome_def v).mp hp) huv
    · by_cases ha : IsAntiSymmetric v
      · rw [k4OptimalPartner_of_isAntiSymmetric ha] at hup
        exact absurd rfl hup
      · rcases hammingDist_cubeRev_generic_hexagram hp ha with h2 | h4
        · rw [k4OptimalPartner_of_generic_le hp ha (by omega)] at hup
          exact absurd rfl hup
        · rw [k4OptimalPartner_of_generic_gt hp ha (by omega)]
          have hsum := hammingDist_cubeRev_add_cubeCompRev v
          omega
  · by_cases hp : IsPalindrome v
    · rw [k4OptimalPartner_of_isPalindrome hp] at hup
      have hcr : cubeCompRev v = cubeComp v :=
        (cubeCompRev_eq_cubeComp_iff v).mpr ((isPalindrome_def v).mp hp)
      exact absurd hcr hup
    · by_cases ha : IsAntiSymmetric v
      · have hcr : cubeCompRev v = v :=
          (cubeCompRev_eq_self_iff v).mpr ((isAntiSymmetric_iff_cubeRev_eq_cubeComp v).mp ha)
        exact absurd hcr huv
      · rcases hammingDist_cubeRev_generic_hexagram hp ha with h2 | h4
        · rw [k4OptimalPartner_of_generic_le hp ha (by omega)]
          have hsum := hammingDist_cubeRev_add_cubeCompRev v
          omega
        · rw [k4OptimalPartner_of_generic_gt hp ha (by omega)] at hup
          exact absurd rfl hup

private lemma hammingDist_k4OptimalPartner_le_hexagram (v u : Hexagram)
    (huv : u ≠ v) (horb : u ∈ kleinOrbit v) :
    hammingDist v (k4OptimalPartner v) ≤ hammingDist v u := by
  by_cases hup : u = k4OptimalPartner v
  · subst hup
    exact le_rfl
  · exact le_of_lt (hammingDist_k4OptimalPartner_lt_hexagram v u huv hup horb)

/-- Among all `IsOrbitMatching` perfect matchings on `Hexagram = CubeVertex 6`,
`k4OptimalMatching 6 _` minimizes total Hamming cost. -/
theorem k4OptimalMatching_six_cost_le
    {M : Subgraph (⊤ : SimpleGraph Hexagram)}
    (hM : M.IsPerfectMatching) (hOrb : IsOrbitMatching M) :
    matchingCost hammingDist hammingDist_comm (k4OptimalMatching 6 (by omega)) ≤
      matchingCost hammingDist hammingDist_comm M :=
  matchingCost_le_of_pointwise_le hammingDist hammingDist_comm k4OptimalPartner
    (k4OptimalPartner_involutive 6)
    (fun v => (top_adj v (k4OptimalPartner v)).mpr
      (k4OptimalPartner_ne_self (by omega : 1 ≤ 6) v).symm)
    (fun v u => u ∈ kleinOrbit v)
    hammingDist_k4OptimalPartner_le_hexagram
    hM ((isOrbitMatching_def M).mp hOrb)

/-- Among all `IsOrbitMatching` perfect matchings on `Hexagram = CubeVertex 6`,
`k4OptimalMatching 6 _` uniquely minimizes total Hamming cost. -/
theorem k4OptimalMatching_six_unique_optimal
    {M : Subgraph (⊤ : SimpleGraph Hexagram)}
    (hM : M.IsPerfectMatching) (hOrb : IsOrbitMatching M)
    (hCost : matchingCost hammingDist hammingDist_comm M ≤
      matchingCost hammingDist hammingDist_comm (k4OptimalMatching 6 (by omega))) :
    M = k4OptimalMatching 6 (by omega) :=
  eq_matchingOfInvol_of_pointwise_lt hammingDist hammingDist_comm k4OptimalPartner
    (k4OptimalPartner_involutive 6)
    (fun v => (top_adj v (k4OptimalPartner v)).mpr
      (k4OptimalPartner_ne_self (by omega : 1 ≤ 6) v).symm)
    (fun v u => u ∈ kleinOrbit v)
    hammingDist_k4OptimalPartner_le_hexagram
    hammingDist_k4OptimalPartner_lt_hexagram
    hM ((isOrbitMatching_def M).mp hOrb) hCost

/-- For `1 ≤ n`, any perfect matching `M` on `CubeVertex n` whose edges pair each vertex `u`
exclusively with `cubeComp u` equals `complementMatching n hn`. -/
theorem complementMatching_unique {n : ℕ} (hn : 1 ≤ n)
    {M : Subgraph (⊤ : SimpleGraph (CubeVertex n))}
    (hM : M.IsPerfectMatching) (hComp : ∀ u v, M.Adj u v → v = cubeComp u) :
    M = complementMatching n hn := by
  refine eq_of_partnerOf_eq hM (complementMatching_isPerfectMatching n hn) fun v => ?_
  rw [partnerOf_complementMatching]
  exact hComp v _ (partnerOf_spec hM v)

/-- For every dimension `n`, there is no perfect matching `M` on `CubeVertex n` whose edges pair
each vertex `u` exclusively with `cubeRev u`. -/
theorem not_exists_reverseOnly_perfectMatching (n : ℕ) :
    ¬ ∃ M : Subgraph (⊤ : SimpleGraph (CubeVertex n)),
      M.IsPerfectMatching ∧ ∀ u v, M.Adj u v → v = cubeRev u := by
  rintro ⟨M, hM, hRev⟩
  let v : CubeVertex n := fun _ => 0
  obtain ⟨w, hvw, _⟩ := (Subgraph.isPerfectMatching_iff.mp hM) v
  have hw : w = cubeRev v := hRev v w hvw
  have hrev : cubeRev v = v := by
    ext i
    rfl
  exact (M.adj_sub hvw).ne (hw.trans hrev).symm

end Papers.arxiv_2601_07175
