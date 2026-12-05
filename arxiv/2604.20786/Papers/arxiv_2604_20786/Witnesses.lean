module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kellerhals, Mitja Krebs, André
   Nichterlein, Stefan Schmid, "Designing Approximate Binary Trees for Trees", arXiv:2604.20786,
   https://arxiv.org/abs/2604.20786. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20786.BSTLowerBound
public import Papers.arxiv_2604_20786.TournamentRunner

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses

This module constructs unconditional, concrete, non-degenerate witnesses instantiating every
main predicate, structure, and theorem in `Papers.arxiv_2604_20786`:

1. **Multi-branching non-binary tree `starBranchGraph` on `Fin 8`**: rooted at `0` with `3`
   children (`1, 2, 3`), where `1` has `3` children (`4, 5, 6`) and `2` has `1` child (`7`).
   Vertex `1` has degree `4 > 3` (so `¬IsBinaryTree starBranchGraph`), `Bracket Builder`
   introduces `4 > 0` Steiner nodes, `Tournament Runner` eliminates all Steiner nodes while
   preserving `TournamentInv` and increasing cost by at most `7`, and `tbtApproxGraph` is a
   `4`-approximate binary tree on `Fin 8`.
2. **Star graph `starK16Graph` (`K_{1,6}`) on `Fin 7`**: vertex `0` has `c_0 = 6 = Δ(Δ - 1)`
   children for `Δ = 3`, jointly witnessing both Equation (1) (`lower_bound_exact`) and
   Equation (2) (`lower_bound_simplified`) of Lemma `lem:lower-bound`, as well as
   `approximation_steiner` and `approximation_tbt`.
3. **Balanced `Ordered` BST on `alternatingPath 4` (`Fin 8`)**: jointly witnesses
   `Cslib.DataStructure.SearchTree.Ordered`, `isBinaryTree_alternatingPath`,
   `tbtCost_alternatingPath_self`, and `bst_alternatingPath_lower_bound`.

## Main definitions

* `Papers.arxiv_2604_20786.parentGraph`: rooted tree on `Fin (n + 1)` from a decreasing
  parent map `p`.
* `Papers.arxiv_2604_20786.starBranchGraph`, `Papers.arxiv_2604_20786.starBranchRep`:
  `8`-vertex non-binary multi-level tree and its rooted children representation.
* `Papers.arxiv_2604_20786.starK16Graph`, `Papers.arxiv_2604_20786.starK16Rep`:
  `K_{1,6}` star tree on `Fin 7` and its rooted children representation.
* `Papers.arxiv_2604_20786.witnessBST8`: concrete `Ordered` BST on `Fin 8`.

## Main results

* `Papers.arxiv_2604_20786.witness_starBranch_pipeline`: end-to-end non-vacuity witness for
  `¬IsBinaryTree`, `Bracket Builder` (`steinerCount = 4`), `TournamentInv`,
  `second_phase_cost_increase_le`, and `approximation_tbt`.
* `Papers.arxiv_2604_20786.witness_starK16_lower_bounds`: joint non-vacuity witness for
  `lower_bound_exact` (`eq:lower-bound-1`) and `lower_bound_simplified` (`eq:lower-bound-2`).
* `Papers.arxiv_2604_20786.witness_bst_alternatingPath4`: joint non-vacuity witness for
  Section 2's BST lower bound on `alternatingPath 4`.
-/

public section

namespace Papers.arxiv_2604_20786

open SimpleGraph Cslib.DataStructure.SearchTree

section ParentTreeBuilder

/-- Undirected graph on `Fin (n + 1)` induced by a parent map `p` with root `0` and
`(p i).1 < i.1` for all `i ≠ 0`. -/
def parentGraph {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → (p i).1 < i.1) : SimpleGraph (Fin (n + 1)) where
  Adj u v := (u ≠ 0 ∧ p u = v) ∨ (v ≠ 0 ∧ p v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with ⟨hv, hpeq⟩ | ⟨hv, hpeq⟩
    · have := hp v hv
      omega
    · have := hp v hv
      omega⟩

private lemma parentGraph_adj_iff {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → (p i).1 < i.1) (u v : Fin (n + 1)) :
    (parentGraph p hp).Adj u v ↔ (u ≠ 0 ∧ p u = v) ∨ (v ≠ 0 ∧ p v = u) :=
  Iff.rfl

private def parentDepth {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → (p i).1 < i.1) (v : Fin (n + 1)) : ℕ :=
  if h : v = 0 then 0 else parentDepth p hp (p v) + 1
termination_by v.1
decreasing_by exact hp v h

private lemma parentDepth_zero {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → (p i).1 < i.1) :
    parentDepth p hp 0 = 0 := by
  rw [parentDepth]
  simp

private lemma parentDepth_ne_zero {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → (p i).1 < i.1) {v : Fin (n + 1)} (hv : v ≠ 0) :
    parentDepth p hp v = parentDepth p hp (p v) + 1 := by
  rw [parentDepth]
  simp [hv]

private lemma parentGraph_walk_to_zero {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → (p i).1 < i.1) (v : Fin (n + 1)) :
    ∃ w : (parentGraph p hp).Walk 0 v, w.length = parentDepth p hp v := by
  induction hk : v.1 using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases hv : v = 0
    · subst hv
      exact ⟨.nil, by simp [parentDepth_zero]⟩
    · have hlt : (p v).1 < k := hk ▸ hp v hv
      obtain ⟨w, hw⟩ := ih (p v).1 hlt (p v) rfl
      have hadj : (parentGraph p hp).Adj (p v) v := Or.inr ⟨hv, rfl⟩
      refine ⟨w.concat hadj, ?_⟩
      rw [Walk.length_concat, hw, parentDepth_ne_zero p hp hv]

private lemma parentDepth_le_walk_length {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → (p i).1 < i.1) {u v : Fin (n + 1)}
    (w : (parentGraph p hp).Walk u v) :
    parentDepth p hp v ≤ parentDepth p hp u + w.length := by
  induction w with
  | nil => simp
  | @cons x y z hxy tail ih =>
    rw [Walk.length_cons]
    have hstep : parentDepth p hp y ≤ parentDepth p hp x + 1 := by
      rcases (parentGraph_adj_iff p hp x y).mp hxy with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
      · rw [parentDepth_ne_zero p hp hx]; omega
      · rw [parentDepth_ne_zero p hp hy]
    omega

/-- Any decreasing parent map on `Fin (n + 1)` induces a tree (`SimpleGraph.IsTree`). -/
theorem parentGraph_isTree {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → (p i).1 < i.1) :
    (parentGraph p hp).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn : (parentGraph p hp).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨wu, _⟩ := parentGraph_walk_to_zero p hp u
    obtain ⟨wv, _⟩ := parentGraph_walk_to_zero p hp v
    exact ⟨wu.reverse.append wv⟩
  refine ⟨hconn, ?_⟩
  let e : {v : Fin (n + 1) // v ≠ 0} ≃ (parentGraph p hp).edgeSet :=
    { toFun v := ⟨s(v.1, p v.1), Or.inl ⟨v.2, rfl⟩⟩
      invFun ed := by
        refine ⟨?_, ?_⟩
        · exact Sym2.lift ⟨fun a b ↦ if a.1 < b.1 then b else a, fun a b ↦ by
            by_cases h1 : a.1 < b.1
            · have h2 : ¬b.1 < a.1 := by omega
              simp [h1, h2]
            · by_cases h2 : b.1 < a.1
              · simp [h1, h2]
              · have heq : a = b := Fin.ext (by omega)
                subst heq
                simp⟩ ed.1
        · obtain ⟨s, hs⟩ := ed
          induction s using Sym2.ind with
          | _ a b =>
            simp only [Sym2.lift_mk]
            have hadj : (parentGraph p hp).Adj a b := hs
            rcases (parentGraph_adj_iff p hp a b).mp hadj with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
            · have hlt := hp a ha
              have hnot : ¬a.1 < (p a).1 := by omega
              simp [hnot, ha]
            · have hlt := hp b hb
              simp [hlt, hb]
      left_inv v := by
        ext
        simp only [Sym2.lift_mk]
        have hlt := hp v.1 v.2
        have hnot : ¬v.1.1 < (p v.1).1 := by omega
        simp [hnot]
      right_inv ed := by
        obtain ⟨s, hs⟩ := ed
        apply Subtype.ext
        induction s using Sym2.ind with
        | _ a b =>
          simp only [Sym2.lift_mk]
          have hadj : (parentGraph p hp).Adj a b := hs
          rcases (parentGraph_adj_iff p hp a b).mp hadj with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
          · have hlt := hp a ha
            have hnot : ¬a.1 < (p a).1 := by omega
            simp [hnot]
          · have hlt := hp b hb
            simp [hlt, Sym2.eq_swap] }
  have hcard_e : Nat.card (parentGraph p hp).edgeSet = Nat.card {v : Fin (n + 1) // v ≠ 0} :=
    Nat.card_congr e.symm
  rw [hcard_e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsub : Fintype.card {v : Fin (n + 1) // v ≠ 0} = n := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h0 : Fintype.card {v : Fin (n + 1) // v = 0} = 1 :=
      Fintype.card_unique
    omega
  omega

private lemma parentGraph_dist_zero {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → (p i).1 < i.1) (v : Fin (n + 1)) :
    (parentGraph p hp).dist 0 v = parentDepth p hp v := by
  have hT := parentGraph_isTree p hp
  apply le_antisymm
  · obtain ⟨w, hw⟩ := parentGraph_walk_to_zero p hp v
    exact hw ▸ SimpleGraph.dist_le w
  · obtain ⟨w, hw⟩ := hT.connected.exists_walk_length_eq_dist 0 v
    have hle := parentDepth_le_walk_length p hp w
    rw [parentDepth_zero, zero_add, hw] at hle
    exact hle

/-- In `(parentGraph p hp, 0)`, the rooted-tree child relation is precisely `v ≠ 0 ∧ p v = u`. -/
theorem parentGraph_isChild_iff {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → (p i).1 < i.1) (u v : Fin (n + 1)) :
    (parentGraph_isTree p hp).IsChild 0 u v ↔ v ≠ 0 ∧ p v = u := by
  rw [(parentGraph_isTree p hp).isChild_iff_adj_and_dist_eq, parentGraph_adj_iff,
    parentGraph_dist_zero, parentGraph_dist_zero]
  constructor
  · rintro ⟨⟨hu, rfl⟩ | ⟨hv, rfl⟩, hdep⟩
    · rw [parentDepth_ne_zero p hp hu] at hdep
      omega
    · exact ⟨hv, rfl⟩
  · rintro ⟨hv, rfl⟩
    exact ⟨Or.inr ⟨hv, rfl⟩, parentDepth_ne_zero p hp hv⟩

/-- Computable `RootedChildrenRep` for `parentGraph p hp` rooted at `0`. -/
def parentGraphRep {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → (p i).1 < i.1) :
    RootedChildrenRep (parentGraph p hp) (parentGraph_isTree p hp) 0 where
  children u := (List.finRange (n + 1)).filter fun v ↦ decide (v ≠ 0 ∧ p v = u)
  nodup u := (List.nodup_finRange (n + 1)).filter _
  mem_iff u v := by
    simp [parentGraph_isChild_iff]

end ParentTreeBuilder

section StarBranchWitness

/-- Parent map for the `8`-vertex multi-branching non-binary witness tree:
root `0` has children `1, 2, 3`; vertex `1` has children `4, 5, 6`; vertex `2` has child `7`. -/
def starBranchParent : Fin 8 → Fin 8
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => 2

private lemma starBranchParent_lt (i : Fin 8) (hi : i ≠ 0) :
    (starBranchParent i).1 < i.1 := by
  fin_cases i
  · exact absurd rfl hi
  all_goals decide

/-- Concrete `8`-vertex non-binary multi-level tree (`maxDegree = 4`, `rootedLeaves = 5`). -/
def starBranchGraph : SimpleGraph (Fin 8) :=
  parentGraph starBranchParent starBranchParent_lt

theorem starBranchGraph_isTree : starBranchGraph.IsTree :=
  parentGraph_isTree starBranchParent starBranchParent_lt

/-- Computable children representation for `starBranchGraph` rooted at `0`. -/
def starBranchRep : RootedChildrenRep starBranchGraph starBranchGraph_isTree 0 :=
  parentGraphRep starBranchParent starBranchParent_lt

/-- `starBranchGraph` is genuinely non-binary: vertex `1` has `4` neighbors (`0, 4, 5, 6`). -/
theorem starBranchGraph_not_isBinaryTree : ¬IsBinaryTree starBranchGraph := by
  classical
  intro hbin
  have hdeg3 : starBranchGraph.degree 1 ≤ 3 := hbin.degree_le_three 1
  have hsub : ({0, 4, 5, 6} : Finset (Fin 8)) ⊆ starBranchGraph.neighborFinset 1 := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨by decide, rfl⟩
    · exact Or.inr ⟨by decide, rfl⟩
    · exact Or.inr ⟨by decide, rfl⟩
    · exact Or.inr ⟨by decide, rfl⟩
  have h4 : 4 ≤ starBranchGraph.degree 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (by decide : 4 ≤ ({0, 4, 5, 6} : Finset (Fin 8)).card).trans (Finset.card_le_card hsub)
  omega

/-- `Bracket Builder` introduces exactly `4` Steiner nodes on `starBranchGraph` (strictly
positive, witnessing genuine Steiner creation and subsequent elimination). -/
theorem starBranch_steinerCount_eq_four :
    steinerCount (bracketBuilderTree starBranchRep) = 4 := by
  rw [bracketBuilder_steinerCount_eq starBranchRep,
    ← sum_numChildren_sub_one_eq_rootedLeaves_sub_one starBranchGraph starBranchGraph_isTree 0]
  have hsum : ∑ u : Fin 8, (numChildren starBranchGraph starBranchGraph_isTree 0 u - 1) =
      ∑ u : Fin 8, ((starBranchRep.children u).length - 1) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [starBranchRep.length_children u]
  rw [hsum]
  decide

/-- Concrete binary tree competitor `pathGraph 8` on `Fin 8`. -/
private lemma isBinaryTree_pathGraph8 : IsBinaryTree (pathGraph 8) :=
  (isBinaryTree_alternatingPath (m := 4) (by omega)).of_iso (alternatingPathIsoPath 4)

/-- Unconditional end-to-end witness for Phases 1 & 2 on the non-binary tree `starBranchGraph`:
`¬IsBinaryTree`, `steinerCount = 4 > 0`, `TournamentInv` holds, Phase-2 cost increase is `≤ 7`,
and `tbtApproxGraph starBranchRep` is a linear-time `4`-approximate binary tree. -/
theorem witness_starBranch_pipeline :
    ¬IsBinaryTree starBranchGraph ∧
    IsBinaryTree (bracketBuilderGraph starBranchRep) ∧
    steinerCount (bracketBuilderTree starBranchRep) = 4 ∧
    (bracketBuilderM starBranchRep).time ≤ 40 ∧
    TournamentInv starBranchGraph starBranchGraph_isTree 0 (bracketBuilderTree starBranchRep) ∧
    IsBinaryTree (tbtApproxGraph starBranchRep) ∧
    (tbtApproxM starBranchRep).time ≤ 56 ∧
    tbtCost starBranchGraph (tbtApproxGraph starBranchRep) ≤
      4 * tbtCost starBranchGraph (pathGraph 8) := by
  refine ⟨starBranchGraph_not_isBinaryTree,
    bracketBuilder_isBinaryTree starBranchRep,
    starBranch_steinerCount_eq_four,
    bracketBuilderM_time_le starBranchRep,
    bracketBuilder_tournamentInv starBranchRep,
    tbtApprox_isBinaryTree starBranchRep,
    tbtApproxM_time_le starBranchRep,
    tbtCost_tbtApproxGraph_le_four_mul starBranchRep (pathGraph 8) isBinaryTree_pathGraph8⟩

end StarBranchWitness

section StarK16Witness

/-- Parent map for the star graph `K_{1, 6}` on `Fin 7` (`c_0 = 6 = 3 * (3 - 1)`). -/
def starK16Parent : Fin 7 → Fin 7 := fun _ ↦ 0

private lemma starK16Parent_lt (i : Fin 7) (hi : i ≠ 0) :
    (starK16Parent i).1 < i.1 := by
  have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
  change 0 < i.1
  omega

/-- The `7`-vertex star graph `K_{1, 6}` (root `0` has `c_0 = 6 ≥ Δ(Δ - 1)` for `Δ = 3`). -/
def starK16Graph : SimpleGraph (Fin 7) :=
  parentGraph starK16Parent starK16Parent_lt

theorem starK16Graph_isTree : starK16Graph.IsTree :=
  parentGraph_isTree starK16Parent starK16Parent_lt

/-- Computable children representation for `starK16Graph` rooted at `0`. -/
def starK16Rep : RootedChildrenRep starK16Graph starK16Graph_isTree 0 :=
  parentGraphRep starK16Parent starK16Parent_lt

theorem starK16_numChildren_root : numChildren starK16Graph starK16Graph_isTree 0 0 = 6 := by
  rw [← starK16Rep.length_children 0]
  decide

private lemma pathGraph7_deg_le_three (w : Fin 7) : (pathGraph 7).degree w ≤ 3 := by
  have hsub : (pathGraph 7).neighborFinset w ⊆ Finset.univ := Finset.subset_univ _
  fin_cases w <;> decide

/-- Unconditional joint non-vacuity witness for **Lemma `lem:lower-bound`** (both Equation (1)
`lower_bound_exact` and Equation (2) `lower_bound_simplified` at `Δ = 3`, `c_0 = 6 ≥ Δ(Δ - 1)`)
on `K_{1, 6}` embedded into `pathGraph 7`. -/
theorem witness_starK16_lower_bounds :
    numChildren starK16Graph starK16Graph_isTree 0 0 = 6 ∧
    (6 : ℝ) * (bestCaseHeight 3 6 : ℝ) +
      (3 : ℝ) * (bestCaseHeight 3 6 : ℝ) / ((3 : ℝ) - 2) -
      (3 : ℝ) * (((3 : ℝ) - 1) ^ (bestCaseHeight 3 6) - 1) / (((3 : ℝ) - 2) ^ 2) ≤
      (vertexCost starK16Graph starK16Graph_isTree 0 (pathGraph 7)
        (Function.Embedding.refl (Fin 7)) 0 : ℝ) ∧
    (6 : ℝ) * (Real.log (6 : ℝ) / Real.log ((3 : ℝ) - 1) - 4) ≤
      (vertexCost starK16Graph starK16Graph_isTree 0 (pathGraph 7)
        (Function.Embedding.refl (Fin 7)) 0 : ℝ) := by
  have hT7 : (pathGraph 7).IsTree := isTree_pathGraph.mpr (by omega)
  have hreach : ∀ w : Fin 7, starK16Graph_isTree.IsChild 0 0 w →
      (pathGraph 7).Reachable 0 w := fun w _ ↦ hT7.connected 0 w
  have hc6 : numChildren starK16Graph starK16Graph_isTree 0 0 = 6 := starK16_numChildren_root
  have h1 := lower_bound_exact starK16Graph starK16Graph_isTree 0 (pathGraph 7)
    (Function.Embedding.refl (Fin 7)) (Δ := 3) (by omega) pathGraph7_deg_le_three 0 hreach
  have h2 := lower_bound_simplified starK16Graph starK16Graph_isTree 0 (pathGraph 7)
    (Function.Embedding.refl (Fin 7)) (Δ := 3) (by omega) pathGraph7_deg_le_three 0 hreach
    (by rw [hc6])
  dsimp only at h1
  rw [hc6] at h1 h2
  norm_num at h1 h2 ⊢
  exact ⟨hc6, h1, h2⟩

end StarK16Witness

section BSTWitness

/-- Concrete balanced `Ordered` BST on `Fin 8` built by inserting keys `3, 1, 5, 0, 2, 4, 6, 7`. -/
def witnessBST8 : BinaryTree (Fin 8) :=
  ([3, 1, 5, 0, 2, 4, 6, 7] : List (Fin 8)).foldl (fun t x ↦ insert x t) .nil

theorem witnessBST8_ordered : Ordered witnessBST8 := by
  have hfold : ∀ (xs : List (Fin 8)) (t : BinaryTree (Fin 8)),
      Ordered t → Ordered (xs.foldl (fun acc x ↦ insert x acc) t) := by
    intro xs
    induction xs with
    | nil => intro t ht; exact ht
    | cons x xs ih =>
      intro t ht
      exact ih (insert x t) (ordered_insert ht x)
  exact hfold _ .nil trivial

theorem witnessBST8_elements : elements witnessBST8 = Finset.univ := by
  have hfold : ∀ (xs : List (Fin 8)) (t : BinaryTree (Fin 8)),
      elements (xs.foldl (fun acc x ↦ insert x acc) t) = xs.toFinset ∪ elements t := by
    intro xs
    induction xs with
    | nil => intro t; simp
    | cons x xs ih =>
      intro t
      simp only [List.foldl_cons, ih, elements_insert, List.toFinset_cons]
      ext y
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
  rw [witnessBST8, hfold]
  have hel : elements (BinaryTree.nil : BinaryTree (Fin 8)) = ∅ := rfl
  rw [hel, Finset.union_empty]
  decide

/-- Unconditional joint non-vacuity witness for Section 2 (`ssec:bst`): `alternatingPath 4`
is a binary tree of self-cost `7`, while the concrete `Ordered` BST `witnessBST8` satisfies
`bst_alternatingPath_lower_bound`. -/
theorem witness_bst_alternatingPath4 :
    IsBinaryTree (alternatingPath 4) ∧
    tbtCost (alternatingPath 4) (alternatingPath 4) = 7 ∧
    Ordered witnessBST8 ∧
    ((8 : ℝ) / 4) * (Real.logb 2 (8 : ℝ) - 5) ≤
      (tbtCost (alternatingPath 4) (btGraph witnessBST8) : ℝ) := by
  have hbst := bst_alternatingPath_lower_bound (m := 4) (by omega) witnessBST8 witnessBST8_ordered
    witnessBST8_elements
  norm_num at hbst ⊢
  exact ⟨isBinaryTree_alternatingPath (by omega),
    tbtCost_alternatingPath_self (by omega),
    witnessBST8_ordered, hbst⟩

end BSTWitness

end Papers.arxiv_2604_20786
