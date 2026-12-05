module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Jun Ge and Zixiang Xu,
   "The sharp asymptotic density of zero-sum-free spherical sets", arXiv:2607.05099 (v2),
   https://arxiv.org/abs/2607.05099v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Papers.arxiv_2607_05099.H4Symmetry

/-!
# $H_4$ Line Valencies, $A_2$-Completion, Transition Table, and Walk Polynomials

Formalizes the finite combinatorial counts and spectral matrix polynomial of the $60$-vertex
line graph $\Gamma$ (`h4Graph` and `h4LineGraph`) for Hong-Jun Ge and Zixiang Xu, *The sharp
asymptotic density of zero-sum-free spherical sets* (`arXiv:2607.05099v2`):

1. **Line valencies (`\label{lem:app-H4-line-valencies}`, `\label{lem:H4-line-incidence}(ii)`)**:
   every line $L \in \mathcal{L}$ has exact stratum counts `(1, 20, 15, 12, 12)` at absolute inner
   products `(1, 1/2, 0, φ⁻¹/2, φ/2)` (and `20, 15, 12, 12` among the other `59` lines),
   including the explicit $\Phi_1, \Phi_2, \Phi_3$ sub-block counts; hence $\Gamma$ is `20`-regular.
2. **$A_2$-completion**:
   every edge of $\Gamma$ has a unique third line completing it to an $A_2$-subsystem
   (`IsA2Triple`), and for every fixed line $T \in \mathcal{L}$, completion partitions the `20`
   neighbors of $T$ into `10` disjoint unordered pairs (`a2NeighborPairs`).
3. **Transition table, walk counts, and quartic polynomial
   (`\label{lem:app-H4-transition-table}`,
   `\label{lem:H4-line-incidence}(iv)`)**:
   exact pair-transitivity proof of the `5 × 5` transition matrix $P$, exact stratum-constant
   formulas for $A_\Gamma^2, A_\Gamma^3, A_\Gamma^4$, and the matrix identity
   $A_\Gamma(A_\Gamma - 5I)(A_\Gamma + 4I)(A_\Gamma - 20I) = 0$.

## Main declarations

* `Papers.arxiv_2607_05099.stratumCount`, `Papers.arxiv_2607_05099.expectedStratumCount`,
  `Papers.arxiv_2607_05099.stratumCount_eq`,
  `Papers.arxiv_2607_05099.h4Graph_isRegularOfDegree`,
  `Papers.arxiv_2607_05099.ncard_neighborSet_h4LineGraph`,
  `Papers.arxiv_2607_05099.h4LineGraph_isRegularOfDegree`: line valencies and `20`-regularity.
* `Papers.arxiv_2607_05099.IsA2Triple`, `Papers.arxiv_2607_05099.IsA2LineTriple`,
  `Papers.arxiv_2607_05099.existsUnique_a2Completion`,
  `Papers.arxiv_2607_05099.existsUnique_a2LineCompletion`,
  `Papers.arxiv_2607_05099.a2Partner`, `Papers.arxiv_2607_05099.a2NeighborPairs`,
  `Papers.arxiv_2607_05099.a2NeighborPairs_card`: unique $A_2$-completion and `10`-pair
  partition of the neighborhood of any line.
* `Papers.arxiv_2607_05099.transitionCount`, `Papers.arxiv_2607_05099.transitionTable`,
  `Papers.arxiv_2607_05099.transitionCount_eq`,
  `Papers.arxiv_2607_05099.h4Graph_adjMatrix_sq_apply`,
  `Papers.arxiv_2607_05099.h4Graph_adjMatrix_pow_three_apply`,
  `Papers.arxiv_2607_05099.h4Graph_adjMatrix_pow_four_apply`,
  `Papers.arxiv_2607_05099.h4Graph_adjMatrix_minpoly`,
  `Papers.arxiv_2607_05099.h4LineGraph_adjMatrix_minpoly`: transition matrix $P$, walk counts
  $A_\Gamma^2, A_\Gamma^3, A_\Gamma^4$, and $A_\Gamma(A_\Gamma - 5I)(A_\Gamma + 4I)(A_\Gamma -
  20I) = 0$.

## Source correspondence

* `v2v2.tex` (`arXiv:2607.05099v2`):
  - Section 3 (`\label{lem:H4-line-incidence}` parts (ii), (iv) and `\label{lem:H4-A2-completion}`):
    `h4Graph_isRegularOfDegree`, `h4LineGraph_isRegularOfDegree`,
    `existsUnique_a2Completion`, `existsUnique_a2LineCompletion`, `a2NeighborPairs`,
    `a2NeighborPairs_card`, `h4Graph_adjMatrix_minpoly`, `h4LineGraph_adjMatrix_minpoly`.
  - Appendix A.1, Appendix A.2, and Appendix A.4: `stratumCount_eq`, `transitionCount_eq`,
    `h4Graph_adjMatrix_sq_apply`, `h4Graph_adjMatrix_pow_three_apply`,
    `h4Graph_adjMatrix_pow_four_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_05099

open Finset Matrix Metric Set SimpleGraph
open scoped InnerProductSpace

/-! ### 1. Line Valencies and `20`-Regularity of $\Gamma$ -/

section LineValencies

/-- Number of lines `j : Fin 60` in stratum `s` relative to `i : Fin 60`. -/
@[expose] def stratumCount (i : Fin 60) (s : H4Stratum) : ℕ :=
  (Finset.univ.filter fun j : Fin 60 ↦ stratum i j = s).card

/-- Expected line valency for each `H4Stratum` (`1, 20, 15, 12, 12`). -/
@[expose] def expectedStratumCount : H4Stratum → ℕ
  | .s1 => 1
  | .sHalf => 20
  | .sZero => 15
  | .sPhiInvHalf => 12
  | .sPhiHalf => 12

/-- `stratumCount` is invariant under `H4Symm`. -/
theorem stratumCount_perm (g : H4Symm) (i : Fin 60) (s : H4Stratum) :
    stratumCount (g.perm i) s = stratumCount i s := by
  refine Finset.card_bij (fun j _ ↦ g.perm.symm j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    calc stratum i (g.perm.symm j)
        = stratum (g.perm i) (g.perm (g.perm.symm j)) := (g.stratum_perm i (g.perm.symm j)).symm
      _ = stratum (g.perm i) j := by rw [g.perm.apply_symm_apply]
      _ = s := hj
  · intro a _ b _ h
    exact g.perm.symm.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨g.perm j, ?_, g.perm.symm_apply_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g.stratum_perm, hj]

private lemma stratumCount_zero (s : H4Stratum) :
    stratumCount 0 s = expectedStratumCount s := by
  cases s <;> decide

/-- Exact stratum valency count `(1, 20, 15, 12, 12)` around every line `i : Fin 60`. -/
theorem stratumCount_eq (i : Fin 60) (s : H4Stratum) :
    stratumCount i s = expectedStratumCount s := by
  obtain ⟨g, hg⟩ := exists_h4Symm_apply_zero i
  rw [← hg, stratumCount_perm, stratumCount_zero]

/-- Number of lines `j : Fin 60` with `lineAbsInner i j = s.val` equals `expectedStratumCount s`.
-/
theorem card_filter_lineAbsInner_eq_val (i : Fin 60) (s : H4Stratum) :
    (Finset.univ.filter fun j : Fin 60 ↦ lineAbsInner i j = s.val).card =
      expectedStratumCount s := by
  classical
  rw [← stratumCount_eq i s, stratumCount]
  congr 1
  ext j
  simp [lineAbsInner_eq_stratum_val]

/-- Number of other lines `j ≠ i` in `Fin 60` with `lineAbsInner i j = s.val` for `s ≠ .s1` equals
`(20, 15, 12, 12)` respectively. -/
theorem card_filter_ne_lineAbsInner_eq_val (i : Fin 60) {s : H4Stratum} (hs : s ≠ .s1) :
    (Finset.univ.filter fun j : Fin 60 ↦ j ≠ i ∧ lineAbsInner i j = s.val).card =
      expectedStratumCount s := by
  classical
  rw [← card_filter_lineAbsInner_eq_val i s]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro hval hji
  subst hji
  rw [lineAbsInner_self, ← H4Stratum.val_s1, H4Stratum.val_inj] at hval
  exact hs hval.symm

/-- Every vertex of `h4Graph` has degree `20`. -/
theorem h4Graph_degree_eq (i : Fin 60) : h4Graph.degree i = 20 := by
  rw [← h4Graph.card_neighborFinset_eq_degree]
  have hset : h4Graph.neighborFinset i =
      Finset.univ.filter fun j : Fin 60 ↦ stratum i j = .sHalf := by
    ext j
    simp [h4Graph_def]
  rw [hset]
  exact stratumCount_eq i .sHalf

/-- `h4Graph` is `20`-regular. -/
theorem h4Graph_isRegularOfDegree : h4Graph.IsRegularOfDegree 20 :=
  h4Graph_degree_eq

/-- Every line `L : h4Lines` has `20` neighbors in `h4LineGraph`. -/
theorem ncard_neighborSet_h4LineGraph (L : h4Lines) :
    (h4LineGraph.neighborSet L).ncard = 20 := by
  let i := h4LineEquiv.symm L
  have hL : h4LineEquiv i = L := h4LineEquiv.apply_symm_apply L
  rw [← hL]
  have himg : h4LineEquiv '' (h4Graph.neighborSet i) = h4LineGraph.neighborSet (h4LineEquiv i) := by
    ext M
    rw [← h4LineEquiv.apply_symm_apply M]
    simp only [mem_image, mem_neighborSet, Equiv.apply_eq_iff_eq, exists_eq_right]
    rw [← h4GraphIsoLineGraph_apply i, ← h4GraphIsoLineGraph_apply (h4LineEquiv.symm M),
      h4GraphIsoLineGraph.map_rel_iff]
  rw [← himg, Set.ncard_image_of_injective _ h4LineEquiv.injective,
    ← coe_neighborFinset (G := h4Graph) i, Set.ncard_coe_finset,
    h4Graph.card_neighborFinset_eq_degree, h4Graph_degree_eq]

/-- `h4LineGraph` is `20`-regular. -/
theorem h4LineGraph_isRegularOfDegree [DecidableRel h4LineGraph.Adj] :
    let _ : Fintype h4Lines := Fintype.ofEquiv (Fin 60) h4LineEquiv
    h4LineGraph.IsRegularOfDegree 20 := by
  intro _ L
  rw [← h4LineGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
    h4LineGraph.coe_neighborFinset, ncard_neighborSet_h4LineGraph]

/-- Explicit part-level valency verification from Appendix A.1 (`Φ₁`, `Φ₂`, `Φ₃`) for the three
part representatives `0` ($\Phi_1$), `4` ($\Phi_2$), and `12` ($\Phi_3$). -/
theorem part_stratum_counts_reps :
    let partOf (j : Fin 60) : Fin 3 :=
      if j.1 < 4 then 0 else if j.1 < 12 then 1 else 2
    let cnt (i : Fin 60) (p : Fin 3) (s : H4Stratum) : ℕ :=
      (Finset.univ.filter fun j : Fin 60 ↦ j ≠ i ∧ partOf j = p ∧ stratum i j = s).card
    (cnt 0 0 .sHalf = 0 ∧ cnt 0 0 .sZero = 3 ∧
        cnt 0 0 .sPhiInvHalf = 0 ∧ cnt 0 0 .sPhiHalf = 0) ∧
      (cnt 0 1 .sHalf = 8 ∧ cnt 0 1 .sZero = 0 ∧
        cnt 0 1 .sPhiInvHalf = 0 ∧ cnt 0 1 .sPhiHalf = 0) ∧
      (cnt 0 2 .sHalf = 12 ∧ cnt 0 2 .sZero = 12 ∧
        cnt 0 2 .sPhiInvHalf = 12 ∧ cnt 0 2 .sPhiHalf = 12) ∧
      (cnt 4 0 .sHalf = 4 ∧ cnt 4 0 .sZero = 0 ∧
        cnt 4 0 .sPhiInvHalf = 0 ∧ cnt 4 0 .sPhiHalf = 0) ∧
      (cnt 4 1 .sHalf = 4 ∧ cnt 4 1 .sZero = 3 ∧
        cnt 4 1 .sPhiInvHalf = 0 ∧ cnt 4 1 .sPhiHalf = 0) ∧
      (cnt 4 2 .sHalf = 12 ∧ cnt 4 2 .sZero = 12 ∧
        cnt 4 2 .sPhiInvHalf = 12 ∧ cnt 4 2 .sPhiHalf = 12) ∧
      (cnt 12 0 .sHalf = 1 ∧ cnt 12 0 .sZero = 1 ∧
        cnt 12 0 .sPhiInvHalf = 1 ∧ cnt 12 0 .sPhiHalf = 1) ∧
      (cnt 12 1 .sHalf = 2 ∧ cnt 12 1 .sZero = 2 ∧
        cnt 12 1 .sPhiInvHalf = 2 ∧ cnt 12 1 .sPhiHalf = 2) ∧
      (cnt 12 2 .sHalf = 17 ∧ cnt 12 2 .sZero = 12 ∧
        cnt 12 2 .sPhiInvHalf = 9 ∧ cnt 12 2 .sPhiHalf = 9) := by
  decide

end LineValencies

/-! ### 2. Unique $A_2$-Completion and `10`-Pair Neighborhood Partition -/

section A2Completion

/-- Three lines `i, j, k : Fin 60` form an $A_2$-subsystem (`IsA2Triple`) if they admit
representatives `x ∈ h4Line i`, `y ∈ h4Line j`, `z ∈ h4Line k` satisfying `x + y + z = 0`. -/
def IsA2Triple (i j k : Fin 60) : Prop :=
  ∃ x ∈ h4Line i, ∃ y ∈ h4Line j, ∃ z ∈ h4Line k,
    (x : EuclideanSpace ℝ (Fin 4)) + (y : EuclideanSpace ℝ (Fin 4)) +
      (z : EuclideanSpace ℝ (Fin 4)) = 0

/-- Definitional unfolding of `IsA2Triple`. -/
theorem isA2Triple_def (i j k : Fin 60) :
    IsA2Triple i j k =
      (∃ x ∈ h4Line i, ∃ y ∈ h4Line j, ∃ z ∈ h4Line k,
        (x : EuclideanSpace ℝ (Fin 4)) + (y : EuclideanSpace ℝ (Fin 4)) +
          (z : EuclideanSpace ℝ (Fin 4)) = 0) := by
  rfl

/-- Logical characterization of `IsA2Triple`. -/
@[simp]
theorem isA2Triple_iff {i j k : Fin 60} :
    IsA2Triple i j k ↔
      ∃ x ∈ h4Line i, ∃ y ∈ h4Line j, ∃ z ∈ h4Line k,
        (x : EuclideanSpace ℝ (Fin 4)) + (y : EuclideanSpace ℝ (Fin 4)) +
          (z : EuclideanSpace ℝ (Fin 4)) = 0 := by
  rfl

/-- Three lines `L, M, N : h4Lines` form an $A_2$-subsystem (`IsA2LineTriple`) if they admit
representatives `x ∈ L.1`, `y ∈ M.1`, `z ∈ N.1` satisfying `x + y + z = 0`. -/
def IsA2LineTriple (L M N : h4Lines) : Prop :=
  ∃ x ∈ L.1, ∃ y ∈ M.1, ∃ z ∈ N.1,
    (x : EuclideanSpace ℝ (Fin 4)) + (y : EuclideanSpace ℝ (Fin 4)) +
      (z : EuclideanSpace ℝ (Fin 4)) = 0

/-- Equivalence between `IsA2Triple` and `IsA2LineTriple` along `h4LineEquiv`. -/
theorem isA2LineTriple_h4LineEquiv_iff (i j k : Fin 60) :
    IsA2LineTriple (h4LineEquiv i) (h4LineEquiv j) (h4LineEquiv k) ↔ IsA2Triple i j k := by
  simp [IsA2LineTriple, IsA2Triple]

/-- Symmetry of `IsA2Triple` in its first two arguments. -/
theorem IsA2Triple.symm12 {i j k : Fin 60} (h : IsA2Triple i j k) : IsA2Triple j i k := by
  rcases h with ⟨x, hx, y, hy, z, hz, hsum⟩
  exact ⟨y, hy, x, hx, z, hz, by simpa [add_comm (y : EuclideanSpace ℝ (Fin 4)) x] using hsum⟩

/-- Symmetry of `IsA2Triple` in its last two arguments. -/
theorem IsA2Triple.symm23 {i j k : Fin 60} (h : IsA2Triple i j k) : IsA2Triple i k j := by
  rcases h with ⟨x, hx, y, hy, z, hz, hsum⟩
  exact ⟨x, hx, z, hz, y, hy, by simpa [add_right_comm] using hsum⟩

/-- Cyclic rotation symmetry of `IsA2Triple`. -/
theorem IsA2Triple.rot {i j k : Fin 60} (h : IsA2Triple i j k) : IsA2Triple j k i :=
  h.symm12.symm23

/-- Any `IsA2Triple i j k` implies `h4Graph.Adj i j`, `h4Graph.Adj j k`, and `h4Graph.Adj k i`. -/
theorem IsA2Triple.adj_all {i j k : Fin 60} (h : IsA2Triple i j k) :
    h4Graph.Adj i j ∧ h4Graph.Adj j k ∧ h4Graph.Adj k i := by
  rcases h with ⟨x, hx, y, hy, z, hz, hsum⟩
  obtain ⟨hxy, hyz, hzx⟩ := add_eq_zero_iff_inner_eq_neg_one_half.mp hsum
  have ha12 : lineAbsInner i j = 1 / 2 := by
    rw [← lineAbsInner_eq_of_mem_h4Line hx hy, hxy]; norm_num
  have ha23 : lineAbsInner j k = 1 / 2 := by
    rw [← lineAbsInner_eq_of_mem_h4Line hy hz, hyz]; norm_num
  have ha31 : lineAbsInner k i = 1 / 2 := by
    rw [← lineAbsInner_eq_of_mem_h4Line hz hx, hzx]; norm_num
  have adj_of_half {a b : Fin 60} (hab : lineAbsInner a b = 1 / 2) : h4Graph.Adj a b := by
    rw [lineAbsInner_eq_stratum_val, ← H4Stratum.val_sHalf, H4Stratum.val_inj] at hab
    rw [h4Graph_def]
    exact hab
  exact ⟨adj_of_half ha12, adj_of_half ha23, adj_of_half ha31⟩

/-- Adjacency of `(i, j)` in an `IsA2Triple i j k`. -/
theorem IsA2Triple.adj12 {i j k : Fin 60} (h : IsA2Triple i j k) : h4Graph.Adj i j :=
  h.adj_all.1

/-- Adjacency of `(j, k)` in an `IsA2Triple i j k`. -/
theorem IsA2Triple.adj23 {i j k : Fin 60} (h : IsA2Triple i j k) : h4Graph.Adj j k :=
  h.adj_all.2.1

/-- Adjacency of `(i, k)` in an `IsA2Triple i j k`. -/
theorem IsA2Triple.adj13 {i j k : Fin 60} (h : IsA2Triple i j k) : h4Graph.Adj i k :=
  h.adj_all.2.2.symm

/-- Distinctness `i ≠ k` in an `IsA2Triple i j k`. -/
theorem IsA2Triple.ne13 {i j k : Fin 60} (h : IsA2Triple i j k) : i ≠ k :=
  h4Graph.ne_of_adj h.adj13

/-- Distinctness `j ≠ k` in an `IsA2Triple i j k`. -/
theorem IsA2Triple.ne23 {i j k : Fin 60} (h : IsA2Triple i j k) : j ≠ k :=
  h4Graph.ne_of_adj h.adj23

private lemma mem_h4Line_perm_of_mem_h4Line (g : H4Symm) {i : Fin 60}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ h4Line i) :
    Convex.toHomeomorphSphere g.toEquiv x ∈ h4Line (g.perm i) := by
  have hneg : Convex.toHomeomorphSphere g.toEquiv (-lineVec i) =
      -Convex.toHomeomorphSphere g.toEquiv (lineVec i) := by
    apply Subtype.ext
    simp [Convex.toHomeomorphSphere_apply]
  rcases mem_h4Line_iff.mp hx with rfl | rfl
  · rcases g.map_lineVec i with h | h <;> simp [h]
  · rw [hneg]
    rcases g.map_lineVec i with h | h <;> simp [h]

/-- `H4Symm` preserves `IsA2Triple`. -/
theorem isA2Triple_perm (g : H4Symm) {i j k : Fin 60} :
    IsA2Triple (g.perm i) (g.perm j) (g.perm k) ↔ IsA2Triple i j k := by
  have forward : ∀ (hsym : H4Symm) (a b c : Fin 60),
      IsA2Triple a b c → IsA2Triple (hsym.perm a) (hsym.perm b) (hsym.perm c) := by
    rintro hsym a b c ⟨x, hx, y, hy, z, hz, hsum⟩
    refine ⟨Convex.toHomeomorphSphere hsym.toEquiv x, mem_h4Line_perm_of_mem_h4Line hsym hx,
      Convex.toHomeomorphSphere hsym.toEquiv y, mem_h4Line_perm_of_mem_h4Line hsym hy,
      Convex.toHomeomorphSphere hsym.toEquiv z, mem_h4Line_perm_of_mem_h4Line hsym hz, ?_⟩
    simp only [Convex.toHomeomorphSphere_apply, ← map_add, hsum, map_zero]
  refine ⟨fun h ↦ ?_, forward g i j k⟩
  have h' := forward g.symm _ _ _ h
  simpa using h'

private lemma base_a2Triple_0_4_11 : IsA2Triple 0 4 11 := by
  have hz : -lineRepZ 0 + lineRepZ 4 + lineRepZ 11 = 0 := by decide
  refine ⟨-lineVec 0, by simp, lineVec 4, by simp, lineVec 11, by simp, ?_⟩
  simp only [coe_neg_sphere, coe_lineVec]
  rw [← zphiVecToHalfSpace_neg, ← zphiVecToHalfSpace_add, ← zphiVecToHalfSpace_add, hz]
  ext k
  simp

private lemma a2Triple_unique_third {i j k₁ k₂ : Fin 60}
    (h₁ : IsA2Triple i j k₁) (h₂ : IsA2Triple i j k₂) : k₁ = k₂ := by
  rcases h₁ with ⟨x₁, hx₁, y₁, hy₁, z₁, hz₁, hsum₁⟩
  rcases h₂ with ⟨x₂, hx₂, y₂, hy₂, z₂, hz₂, hsum₂⟩
  obtain ⟨hi₁, -, -⟩ := add_eq_zero_iff_inner_eq_neg_one_half.mp hsum₁
  obtain ⟨hi₂, -, -⟩ := add_eq_zero_iff_inner_eq_neg_one_half.mp hsum₂
  have same_line_of_vec {a b : Fin 60} {z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
      (hza : z ∈ h4Line a) (hzb : z ∈ h4Line b) : a = b := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_h4Line hne) hza hzb
  have hxy_cases : (x₂ = x₁ ∧ y₂ = y₁) ∨ (x₂ = -x₁ ∧ y₂ = -y₁) := by
    have hx_alt : x₂ = x₁ ∨ x₂ = -x₁ := by
      rcases mem_h4Line_iff.mp hx₁ with rfl | rfl <;>
        rcases mem_h4Line_iff.mp hx₂ with rfl | rfl <;> simp
    have hy_alt : y₂ = y₁ ∨ y₂ = -y₁ := by
      rcases mem_h4Line_iff.mp hy₁ with rfl | rfl <;>
        rcases mem_h4Line_iff.mp hy₂ with rfl | rfl <;> simp
    rcases hx_alt with hxe | hxe <;> rcases hy_alt with hye | hye
    · exact Or.inl ⟨hxe, hye⟩
    · simp only [hxe, hye, coe_neg_sphere, inner_neg_right, hi₁] at hi₂; norm_num at hi₂
    · simp only [hxe, hye, coe_neg_sphere, inner_neg_left, hi₁] at hi₂; norm_num at hi₂
    · exact Or.inr ⟨hxe, hye⟩
  rcases hxy_cases with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hz_eq : (z₁ : EuclideanSpace ℝ (Fin 4)) = z₂ := by
      have h1 : (z₁ : EuclideanSpace ℝ (Fin 4)) = -((x₁ : _) + (y₁ : _)) :=
        eq_neg_of_add_eq_zero_right hsum₁
      have h2 : (z₂ : EuclideanSpace ℝ (Fin 4)) = -((x₁ : _) + (y₁ : _)) := by
        rw [hx, hy] at hsum₂
        exact eq_neg_of_add_eq_zero_right hsum₂
      exact h1.trans h2.symm
    exact same_line_of_vec hz₁ (Subtype.ext hz_eq ▸ hz₂)
  · have hz_eq : (↑(-z₁) : EuclideanSpace ℝ (Fin 4)) = z₂ := by
      have h1 : (z₁ : EuclideanSpace ℝ (Fin 4)) = -((x₁ : _) + (y₁ : _)) :=
        eq_neg_of_add_eq_zero_right hsum₁
      have h2 : (z₂ : EuclideanSpace ℝ (Fin 4)) = -(-(x₁ : _) + -(y₁ : _)) := by
        rw [hx, hy] at hsum₂
        simpa [coe_neg_sphere] using eq_neg_of_add_eq_zero_right hsum₂
      rw [coe_neg_sphere, h1, h2]
      abel
    have hnz₁ : -z₁ ∈ h4Line k₁ := by
      rcases mem_h4Line_iff.mp hz₁ with rfl | rfl <;> simp
    exact same_line_of_vec hnz₁ (Subtype.ext hz_eq ▸ hz₂)

/-- **Unique $A_2$-completion in `h4Graph`**: every edge `h4Graph.Adj i j` has a unique third line
`k : Fin 60` completing it to an $A_2$-subsystem. -/
theorem existsUnique_a2Completion {i j : Fin 60} (h : h4Graph.Adj i j) :
    ∃! k : Fin 60, IsA2Triple i j k := by
  rw [h4Graph_def] at h
  have hst : stratum 0 4 = stratum i j := by
    rw [show stratum 0 4 = .sHalf by decide, h]
  obtain ⟨g, hg0, hg4⟩ := exists_h4Symm_pair hst
  refine ⟨g.perm 11, ?_, fun k hk ↦ a2Triple_unique_third hk ?_⟩
  · dsimp only
    rw [← hg0, ← hg4, isA2Triple_perm]
    exact base_a2Triple_0_4_11
  · rw [← hg0, ← hg4, isA2Triple_perm]
    exact base_a2Triple_0_4_11

/-- **Unique $A_2$-completion in `h4LineGraph`**: every edge `h4LineGraph.Adj L M` has a unique
third line `N : h4Lines` completing `{L, M, N}` to an $A_2$-subsystem. -/
theorem existsUnique_a2LineCompletion {L M : h4Lines} (h : h4LineGraph.Adj L M) :
    ∃! N : h4Lines, IsA2LineTriple L M N := by
  obtain ⟨i, rfl⟩ := h4LineEquiv.surjective L
  obtain ⟨j, rfl⟩ := h4LineEquiv.surjective M
  rw [← h4GraphIsoLineGraph_apply i, ← h4GraphIsoLineGraph_apply j,
    h4GraphIsoLineGraph.map_rel_iff] at h
  obtain ⟨k, hk, hunk⟩ := existsUnique_a2Completion h
  refine ⟨h4LineEquiv k, (isA2LineTriple_h4LineEquiv_iff i j k).mpr hk, fun N hN ↦ ?_⟩
  obtain ⟨k', rfl⟩ := h4LineEquiv.surjective N
  rw [hunk k' ((isA2LineTriple_h4LineEquiv_iff i j k').mp hN)]

/-- Unique $A_2$-completion partner of an adjacent edge `(i, j)` in `h4Graph`. -/
noncomputable def a2Partner {i j : Fin 60} (h : h4Graph.Adj i j) : Fin 60 :=
  (existsUnique_a2Completion h).choose

/-- `(i, j, a2Partner h)` is an $A_2$-triple. -/
theorem isA2Triple_a2Partner {i j : Fin 60} (h : h4Graph.Adj i j) :
    IsA2Triple i j (a2Partner h) :=
  (existsUnique_a2Completion h).choose_spec.1

/-- Characterization of `a2Partner` by `IsA2Triple`. -/
theorem eq_a2Partner_of_isA2Triple {i j k : Fin 60} (h : h4Graph.Adj i j)
    (htri : IsA2Triple i j k) : k = a2Partner h :=
  (existsUnique_a2Completion h).choose_spec.2 k htri

/-- `a2Partner h` is adjacent to `i` in `h4Graph`. -/
theorem h4Graph_adj_a2Partner_left {i j : Fin 60} (h : h4Graph.Adj i j) :
    h4Graph.Adj i (a2Partner h) :=
  (isA2Triple_a2Partner h).adj13

/-- `a2Partner h` is adjacent to `j` in `h4Graph`. -/
theorem h4Graph_adj_a2Partner_right {i j : Fin 60} (h : h4Graph.Adj i j) :
    h4Graph.Adj j (a2Partner h) :=
  (isA2Triple_a2Partner h).adj23

/-- `a2Partner h` is distinct from `j`. -/
theorem a2Partner_ne_right {i j : Fin 60} (h : h4Graph.Adj i j) : a2Partner h ≠ j :=
  (isA2Triple_a2Partner h).ne23.symm

/-- `a2Partner` is symmetric in the ordered edge `(i, j)` vs `(j, i)`. -/
theorem a2Partner_symm {i j : Fin 60} (h : h4Graph.Adj i j) :
    a2Partner h.symm = a2Partner h :=
  (eq_a2Partner_of_isA2Triple h.symm (isA2Triple_a2Partner h).symm12).symm

/-- `a2Partner` acts as an involution on the neighbors of a fixed line `t`. -/
theorem a2Partner_a2Partner {t n : Fin 60} (h : h4Graph.Adj t n) :
    a2Partner (h4Graph_adj_a2Partner_left h) = n :=
  (eq_a2Partner_of_isA2Triple (h4Graph_adj_a2Partner_left h)
    (isA2Triple_a2Partner h).symm23).symm

/-- The `10` unordered completion pairs partitioning `h4Graph.neighborFinset t`. -/
noncomputable def a2NeighborPairs (t : Fin 60) : Finset (Sym2 (Fin 60)) :=
  (h4Graph.neighborFinset t).attach.image fun n ↦
    s(n.1, a2Partner ((h4Graph.mem_neighborFinset t n.1).mp n.2))

/-- Membership characterization for `a2NeighborPairs t`. -/
theorem mem_a2NeighborPairs {t : Fin 60} {p : Sym2 (Fin 60)} :
    p ∈ a2NeighborPairs t ↔
      ∃ (n : Fin 60) (hn : h4Graph.Adj t n), p = s(n, a2Partner hn) := by
  simp only [a2NeighborPairs, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    mem_neighborFinset, eq_comm]

/-- Every pair in `a2NeighborPairs t` consists of two distinct neighbors of `t` completing `t` to an
$A_2$-subsystem. -/
theorem isA2Triple_of_mem_a2NeighborPairs {t : Fin 60} {p : Sym2 (Fin 60)}
    (hp : p ∈ a2NeighborPairs t) :
    ¬ p.IsDiag ∧ ∀ ⦃a b : Fin 60⦄, p = s(a, b) →
      h4Graph.Adj t a ∧ h4Graph.Adj t b ∧ IsA2Triple t a b := by
  obtain ⟨n, hn, rfl⟩ := mem_a2NeighborPairs.mp hp
  refine ⟨fun hd ↦ (a2Partner_ne_right hn).symm (by simpa using hd),
    fun a b hab ↦ ?_⟩
  rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hn, h4Graph_adj_a2Partner_left hn, isA2Triple_a2Partner hn⟩
  · exact ⟨h4Graph_adj_a2Partner_left hn, hn, (isA2Triple_a2Partner hn).symm23⟩

/-- The `10` completion pairs around `t` have exact cardinality `10` and pair the `20` neighbors of
`t` into disjoint `2`-element pairs. -/
theorem a2NeighborPairs_card (t : Fin 60) : (a2NeighborPairs t).card = 10 := by
  classical
  let f : {n // n ∈ h4Graph.neighborFinset t} → Sym2 (Fin 60) :=
    fun n ↦ s(n.1, a2Partner ((h4Graph.mem_neighborFinset t n.1).mp n.2))
  have hfib : ∀ p ∈ a2NeighborPairs t,
      ((Finset.univ : Finset {n // n ∈ h4Graph.neighborFinset t}).filter fun n ↦ f n = p).card =
        2 := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_a2NeighborPairs.mp hp
    let n₁ : {x // x ∈ h4Graph.neighborFinset t} := ⟨n, (h4Graph.mem_neighborFinset t n).mpr hn⟩
    let hn' : h4Graph.Adj t (a2Partner hn) := h4Graph_adj_a2Partner_left hn
    let n₂ : {x // x ∈ h4Graph.neighborFinset t} :=
      ⟨a2Partner hn, (h4Graph.mem_neighborFinset t _).mpr hn'⟩
    have hne : n₁ ≠ n₂ := fun heq ↦ a2Partner_ne_right hn (congrArg Subtype.val heq).symm
    have heqset :
        ((Finset.univ : Finset {x // x ∈ h4Graph.neighborFinset t}).filter fun x ↦
          f x = s(n, a2Partner hn)) = {n₁, n₂} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, f]
      constructor
      · intro hfx
        rcases Sym2.eq_iff.mp hfx with ⟨hx1, _⟩ | ⟨hx1, _⟩
        · exact Or.inl (Subtype.ext hx1)
        · exact Or.inr (Subtype.ext hx1)
      · rintro (rfl | rfl)
        · rfl
        · rw [Sym2.eq_swap, a2Partner_a2Partner hn]
    rw [heqset, Finset.card_pair hne]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := f)
    (s := (Finset.univ : Finset {x // x ∈ h4Graph.neighborFinset t}))
    (t := a2NeighborPairs t) fun x _ ↦
      Finset.mem_image.mpr ⟨x, Finset.mem_attach _ x, rfl⟩
  have h20 : (Finset.univ : Finset {x // x ∈ h4Graph.neighborFinset t}).card = 20 := by
    rw [Finset.card_univ, Fintype.card_coe, h4Graph.card_neighborFinset_eq_degree,
      h4Graph_degree_eq]
  rw [h20, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
  omega

/-- Distinct pairs in `a2NeighborPairs t` are disjoint. -/
theorem disjoint_of_mem_a2NeighborPairs {t : Fin 60} {p q : Sym2 (Fin 60)}
    (hp : p ∈ a2NeighborPairs t) (hq : q ∈ a2NeighborPairs t) (hpq : p ≠ q)
    {x : Fin 60} (hx : x ∈ p) : x ∉ q := by
  intro hxq
  obtain ⟨a, ha, rfl⟩ := mem_a2NeighborPairs.mp hp
  obtain ⟨b, hb, rfl⟩ := mem_a2NeighborPairs.mp hq
  set pa := a2Partner ha
  set pb := a2Partner hb
  have htri_a : IsA2Triple t a pa := isA2Triple_a2Partner ha
  have htri_b : IsA2Triple t b pb := isA2Triple_a2Partner hb
  simp only [Sym2.mem_iff] at hx hxq
  rcases hx with hxa | hxa <;> rcases hxq with hxb | hxb
  · have hab : a = b := hxa.symm.trans hxb
    have hpab : pa = pb := a2Triple_unique_third htri_a (hab ▸ htri_b)
    exact hpq (by rw [hab, hpab])
  · have hab : a = pb := hxa.symm.trans hxb
    have hpab : pa = b := a2Triple_unique_third htri_a (hab ▸ htri_b.symm23)
    exact hpq (by rw [hab, hpab, Sym2.eq_swap])
  · have hba : b = pa := hxb.symm.trans hxa
    have hpba : pb = a := a2Triple_unique_third htri_b (hba ▸ htri_a.symm23)
    exact hpq (by rw [hba, hpba, Sym2.eq_swap])
  · have hpab : pa = pb := hxa.symm.trans hxb
    have hab : a = b := a2Triple_unique_third htri_a.symm23 (hpab ▸ htri_b.symm23)
    exact hpq (by rw [hab, hpab])

end A2Completion

/-! ### 3. Transition Matrix $P$, Walk Counts, and Quartic Polynomial -/

section TransitionAndWalks

/-- Number of neighbors `n` of `i` in `h4Graph` whose stratum relative to `j` is `t`. -/
def transitionCount (i j : Fin 60) (t : H4Stratum) : ℕ :=
  (Finset.univ.filter fun n : Fin 60 ↦ h4Graph.Adj i n ∧ stratum n j = t).card

/-- Computable `stratum`-filter form of `transitionCount`. -/
theorem transitionCount_eq_filter_stratum (i j : Fin 60) (t : H4Stratum) :
    transitionCount i j t =
      (Finset.univ.filter fun n : Fin 60 ↦ stratum i n = .sHalf ∧ stratum n j = t).card := by
  simp [transitionCount, h4Graph_def]

/-- The `5 × 5` transition matrix $P = (p_{st})$ indexed by `(s, t) : H4Stratum × H4Stratum`. -/
@[expose] def transitionTable : H4Stratum → H4Stratum → ℕ
  | .s1, .sHalf => 20
  | .s1, _ => 0
  | .sHalf, .s1 => 1
  | .sHalf, .sHalf => 7
  | .sHalf, .sZero => 6
  | .sHalf, .sPhiInvHalf => 3
  | .sHalf, .sPhiHalf => 3
  | .sZero, .s1 => 0
  | .sZero, .sHalf => 8
  | .sZero, .sZero => 4
  | .sZero, .sPhiInvHalf => 4
  | .sZero, .sPhiHalf => 4
  | .sPhiInvHalf, .s1 => 0
  | .sPhiInvHalf, _ => 5
  | .sPhiHalf, .s1 => 0
  | .sPhiHalf, _ => 5

/-- `transitionCount` is invariant under `H4Symm`. -/
theorem transitionCount_perm (g : H4Symm) (i j : Fin 60) (t : H4Stratum) :
    transitionCount (g.perm i) (g.perm j) t = transitionCount i j t := by
  refine Finset.card_bij (fun n _ ↦ g.perm.symm n) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
    refine ⟨?_, ?_⟩
    · have h1 := g.h4Graph_adj_perm i (g.perm.symm n)
      rw [g.perm.apply_symm_apply] at h1
      exact h1.mp hn.1
    · calc stratum (g.perm.symm n) j
          = stratum (g.perm (g.perm.symm n)) (g.perm j) :=
            (g.stratum_perm (g.perm.symm n) j).symm
        _ = stratum n (g.perm j) := by rw [g.perm.apply_symm_apply]
        _ = t := hn.2
  · intro a _ b _ h
    exact g.perm.symm.injective h
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    refine ⟨g.perm n, ?_, g.perm.symm_apply_apply n⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g.h4Graph_adj_perm,
      g.stratum_perm, hn]

private lemma transitionCount_zero_stratumRep (s t : H4Stratum) :
    transitionCount 0 (stratumRep s) t = transitionTable s t := by
  rw [transitionCount_eq_filter_stratum]
  cases s <;> cases t <;> decide

/-- **Transition table formula**: for every pair `(i, j)`
and every `t : H4Stratum`, `transitionCount i j t = transitionTable (stratum i j) t`. -/
theorem transitionCount_eq (i j : Fin 60) (t : H4Stratum) :
    transitionCount i j t = transitionTable (stratum i j) t := by
  have hst : stratum 0 (stratumRep (stratum i j)) = stratum i j :=
    stratum_zero_stratumRep (stratum i j)
  obtain ⟨g, hg0, hgj⟩ := exists_h4Symm_pair hst
  calc transitionCount i j t
      = transitionCount (g.perm 0) (g.perm (stratumRep (stratum i j))) t := by rw [hg0, hgj]
    _ = transitionCount 0 (stratumRep (stratum i j)) t := transitionCount_perm g _ _ t
    _ = transitionTable (stratum i j) t := transitionCount_zero_stratumRep (stratum i j) t

/-- Multiplying a stratum-constant matrix by `h4Graph.adjMatrix ℝ` on the left produces another
stratum-constant matrix via the transition table `transitionTable`. -/
theorem adjMatrix_mul_stratumFun (f : H4Stratum → ℝ) (i j : Fin 60) :
    (h4Graph.adjMatrix ℝ * Matrix.of fun a b ↦ f (stratum a b)) i j =
      ∑ t : H4Stratum, (transitionTable (stratum i j) t : ℝ) * f t := by
  simp only [SimpleGraph.adjMatrix_mul_apply, Matrix.of_apply]
  calc ∑ u ∈ h4Graph.neighborFinset i, f (stratum u j)
      = ∑ u ∈ h4Graph.neighborFinset i, ∑ t : H4Stratum, if stratum u j = t then f t else 0 :=
        Finset.sum_congr rfl fun u _ ↦ by simp
    _ = ∑ t : H4Stratum, ∑ u ∈ h4Graph.neighborFinset i, if stratum u j = t then f t else 0 :=
        Finset.sum_comm
    _ = ∑ t : H4Stratum, (transitionTable (stratum i j) t : ℝ) * f t := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hfc :
            (h4Graph.neighborFinset i).filter (fun u ↦ stratum u j = t) =
              Finset.univ.filter fun u : Fin 60 ↦ h4Graph.Adj i u ∧ stratum u j = t := by
          ext n
          simp [mem_neighborFinset]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfc, ← transitionCount,
          transitionCount_eq i j t]

private lemma sum_h4Stratum (g : H4Stratum → ℝ) :
    (∑ t : H4Stratum, g t) =
      g .s1 + g .sHalf + g .sZero + g .sPhiInvHalf + g .sPhiHalf := by
  have hu : (Finset.univ : Finset H4Stratum) =
      {.s1, .sHalf, .sZero, .sPhiInvHalf, .sPhiHalf} := rfl
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma h4Graph_adjMatrix_eq_stratumFun :
    h4Graph.adjMatrix ℝ =
      Matrix.of fun i j ↦ if stratum i j = .sHalf then (1 : ℝ) else 0 := by
  ext i j
  simp [h4Graph_def]

/-- Expected stratum-constant entries of `A_Γ ^ 2` (`(20, 7, 8, 5, 5)`). -/
@[expose] def walk2Val : H4Stratum → ℝ
  | .s1 => 20
  | .sHalf => 7
  | .sZero => 8
  | .sPhiInvHalf => 5
  | .sPhiHalf => 5

@[simp] theorem walk2Val_s1 : walk2Val .s1 = 20 := rfl
@[simp] theorem walk2Val_sHalf : walk2Val .sHalf = 7 := rfl
@[simp] theorem walk2Val_sZero : walk2Val .sZero = 8 := rfl
@[simp] theorem walk2Val_sPhiInvHalf : walk2Val .sPhiInvHalf = 5 := rfl
@[simp] theorem walk2Val_sPhiHalf : walk2Val .sPhiHalf = 5 := rfl

/-- Expected stratum-constant entries of `A_Γ ^ 3` (`(140, 147, 128, 125, 125)`). -/
@[expose] def walk3Val : H4Stratum → ℝ
  | .s1 => 140
  | .sHalf => 147
  | .sZero => 128
  | .sPhiInvHalf => 125
  | .sPhiHalf => 125

@[simp] theorem walk3Val_s1 : walk3Val .s1 = 140 := rfl
@[simp] theorem walk3Val_sHalf : walk3Val .sHalf = 147 := rfl
@[simp] theorem walk3Val_sZero : walk3Val .sZero = 128 := rfl
@[simp] theorem walk3Val_sPhiInvHalf : walk3Val .sPhiInvHalf = 125 := rfl
@[simp] theorem walk3Val_sPhiHalf : walk3Val .sPhiHalf = 125 := rfl

/-- Expected stratum-constant entries of `A_Γ ^ 4` (`(2940, 2687, 2688, 2625, 2625)`). -/
@[expose] def walk4Val : H4Stratum → ℝ
  | .s1 => 2940
  | .sHalf => 2687
  | .sZero => 2688
  | .sPhiInvHalf => 2625
  | .sPhiHalf => 2625

/-- Exact formula for `(h4Graph.adjMatrix ℝ) ^ 2` (`(20, 7, 8, 5, 5)`). -/
theorem h4Graph_adjMatrix_sq_eq :
    h4Graph.adjMatrix ℝ ^ 2 = Matrix.of fun i j ↦ walk2Val (stratum i j) := by
  let f1 : H4Stratum → ℝ := fun s ↦ if s = .sHalf then 1 else 0
  have hm : h4Graph.adjMatrix ℝ ^ 2 =
      h4Graph.adjMatrix ℝ * Matrix.of fun i j ↦ f1 (stratum i j) := by
    conv_lhs => rw [sq]; rhs; rw [h4Graph_adjMatrix_eq_stratumFun]
  ext i j
  rw [hm, adjMatrix_mul_stratumFun f1 i j, Matrix.of_apply, sum_h4Stratum]
  cases stratum i j <;> simp [f1, transitionTable, walk2Val]

/-- Entrywise form of `h4Graph_adjMatrix_sq_eq` for `\label{lem:app-H4-walk-counts}`. -/
theorem h4Graph_adjMatrix_sq_apply (i j : Fin 60) :
    (h4Graph.adjMatrix ℝ ^ 2) i j = walk2Val (stratum i j) := by
  rw [h4Graph_adjMatrix_sq_eq, Matrix.of_apply]

/-- Exact formula for `(h4Graph.adjMatrix ℝ) ^ 3` (`(140, 147, 128, 125, 125)`). -/
theorem h4Graph_adjMatrix_pow_three_eq :
    h4Graph.adjMatrix ℝ ^ 3 = Matrix.of fun i j ↦ walk3Val (stratum i j) := by
  ext i j
  rw [pow_succ', h4Graph_adjMatrix_sq_eq, adjMatrix_mul_stratumFun, Matrix.of_apply, sum_h4Stratum]
  cases stratum i j <;> simp [transitionTable, walk2Val, walk3Val] <;> norm_num

/-- Entrywise form of `h4Graph_adjMatrix_pow_three_eq` for `\label{lem:app-H4-walk-counts}`. -/
theorem h4Graph_adjMatrix_pow_three_apply (i j : Fin 60) :
    (h4Graph.adjMatrix ℝ ^ 3) i j = walk3Val (stratum i j) := by
  rw [h4Graph_adjMatrix_pow_three_eq, Matrix.of_apply]

/-- Exact formula for `(h4Graph.adjMatrix ℝ) ^ 4` (`(2940, 2687, 2688, 2625, 2625)`). -/
theorem h4Graph_adjMatrix_pow_four_eq :
    h4Graph.adjMatrix ℝ ^ 4 = Matrix.of fun i j ↦ walk4Val (stratum i j) := by
  ext i j
  rw [pow_succ', h4Graph_adjMatrix_pow_three_eq, adjMatrix_mul_stratumFun, Matrix.of_apply,
    sum_h4Stratum]
  cases stratum i j <;> simp [transitionTable, walk3Val, walk4Val] <;> norm_num

/-- Entrywise form of `h4Graph_adjMatrix_pow_four_eq` for `\label{lem:app-H4-walk-counts}`. -/
theorem h4Graph_adjMatrix_pow_four_apply (i j : Fin 60) :
    (h4Graph.adjMatrix ℝ ^ 4) i j = walk4Val (stratum i j) := by
  rw [h4Graph_adjMatrix_pow_four_eq, Matrix.of_apply]

/-- Expanded quartic polynomial identity `A ^ 4 - 21 • A ^ 3 + 400 • A = 0` for `h4Graph`. -/
theorem h4Graph_adjMatrix_poly_eq_zero :
    h4Graph.adjMatrix ℝ ^ 4 - (21 : ℝ) • h4Graph.adjMatrix ℝ ^ 3 +
      (400 : ℝ) • h4Graph.adjMatrix ℝ = 0 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    h4Graph_adjMatrix_pow_four_apply, h4Graph_adjMatrix_pow_three_apply, adjMatrix_apply,
    h4Graph_def]
  cases stratum i j <;> simp [walk4Val, walk3Val] <;> norm_num

/-- **Factored quartic polynomial (`\label{lem:H4-line-incidence}(iv)`)** for `h4Graph`:
`A * (A - 5•1) * (A + 4•1) * (A - 20•1) = 0`. -/
theorem h4Graph_adjMatrix_minpoly :
    let A : Matrix (Fin 60) (Fin 60) ℝ := h4Graph.adjMatrix ℝ
    A * (A - (5 : ℝ) • 1) * (A + (4 : ℝ) • 1) * (A - (20 : ℝ) • 1) = 0 := by
  intro A
  have hexp :
      A * (A - (5 : ℝ) • 1) * (A + (4 : ℝ) • 1) * (A - (20 : ℝ) • 1) =
        A ^ 4 - (21 : ℝ) • A ^ 3 + (400 : ℝ) • A := by
    simp only [Algebra.smul_def, mul_one, map_ofNat]
    noncomm_ring
  rw [hexp]
  exact h4Graph_adjMatrix_poly_eq_zero

/-- **Factored quartic polynomial (`\label{lem:H4-line-incidence}(iv)`)** transferred to
`h4LineGraph.adjMatrix ℝ` along `h4GraphIsoLineGraph`. -/
theorem h4LineGraph_adjMatrix_minpoly :
    let A : Matrix h4Lines h4Lines ℝ := h4LineGraph.adjMatrix ℝ
    A * (A - (5 : ℝ) • 1) * (A + (4 : ℝ) • 1) * (A - (20 : ℝ) • 1) = 0 := by
  intro A
  let φ := Matrix.reindexAlgEquiv ℝ ℝ h4GraphIsoLineGraph.toEquiv
  have hre : A = φ (h4Graph.adjMatrix ℝ) := by
    change A = (h4Graph.adjMatrix ℝ).reindex h4GraphIsoLineGraph.toEquiv
      h4GraphIsoLineGraph.toEquiv
    exact (h4GraphIsoLineGraph.reindex_adjMatrix ℝ).symm
  rw [hre]
  have hzero := congrArg φ h4Graph_adjMatrix_minpoly
  simpa only [map_mul, map_sub, map_add, map_smul, map_one, map_zero] using hzero

end TransitionAndWalks

end Papers.arxiv_2607_05099
