module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia Ciacco, Luigi Di Puglia Pugliese,
   Francesca Guerriero, "Traveling Salesman Problem with a preprocessing method for classical
   and quantum optimization", arXiv:2603.23290 (v2), https://arxiv.org/abs/2603.23290v2, DOI:
   https://doi.org/10.1109/SmartComp-Companion70724.2026.00036. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23290.CafPreprocessing

/-!
# Threshold Sharpness, Optimality, and Metric TSP Instances (`arXiv:2603.23290v2`, §3 & §5)

This module complements `CafPreprocessing` by proving:
1. **Sharpness of the CAF threshold `k = ⌈n / 2⌉` (Subsection 3.1)**: reducing the retention
   parameter below `⌈n / 2⌉` (specifically `k = 2 < 3 = ⌈6 / 2⌉` on `n = 6` vertices) can produce
   a disconnected reduced graph that admits no Hamiltonian cycle, even for symmetric non-negative
   cost matrices satisfying the triangle inequality (`clusteredCost6`).
2. **Non-preservation of optimal tours in Euclidean TSP (Subsection 3.2 & Subsection 5.2)**: on a
   concrete 6-point planar Euclidean instance `euclideanPts6 : Fin 6 → EuclideanSpace ℝ (Fin 2)`,
   the CAF neighbor selection is unique and every CAF-feasible tour has cost at least `16`, whereas
   the complete graph admits a Hamiltonian tour of cost strictly less than `16`, yielding a strict
   optimality gap (`exists_strict_opt_gap_caf_euclidean`).
3. **Concrete non-degenerate 5-city metric TSP instance (Section 3 & Table 2)**: on `Fin 5`
   equipped with a symmetric non-negative metric cost matrix (`pentagonCost5`,
   `pentagonCost5Real`), CAF retains `18` of the `20` complete-graph arcs (matching Table 2,
   `V = 5`), preserves the optimal Hamiltonian cycle `finRotate 5` of minimum tour cost `5` in
   both the reduced and complete digraphs, and witnesses the joint non-vacuity of Theorem 1's
   standing hypotheses (`theorem1_standing_nonvacuity`).

## Main declarations

- `Papers.arxiv_2603_23290.IsThresholdNeighborSelection`: parameterized `k`-nearest-neighbor
  selection predicate.
- `Papers.arxiv_2603_23290.clusteredCost6` and
  `Papers.arxiv_2603_23290.exists_not_isHamiltonian_of_subthreshold`: sharpness of `k = ⌈n / 2⌉`
  on a 6-vertex metric cost instance with `k = 2`.
- `Papers.arxiv_2603_23290.euclideanPts6`,
  `Papers.arxiv_2603_23290.exists_strictly_suboptimal_caf_euclidean`, and
  `Papers.arxiv_2603_23290.exists_strict_opt_gap_caf_euclidean`: planar Euclidean 6-point
  witness demonstrating that CAF does not in general preserve optimal tours and exhibits a strict
  optimality gap.
- `Papers.arxiv_2603_23290.pentagonCost5`, `Papers.arxiv_2603_23290.pentagonCost5Real`,
  `Papers.arxiv_2603_23290.pentagonCafNeighbors`,
  `Papers.arxiv_2603_23290.arcCount_cafDigraph_pentagonCost5`,
  `Papers.arxiv_2603_23290.isDfjFeasible_cafDigraph_pentagonCost5`,
  `Papers.arxiv_2603_23290.isDfjOptimal_pentagonCost5Real`, and
  `Papers.arxiv_2603_23290.theorem1_standing_nonvacuity`: concrete 5-city metric TSP witness
  with `18 < 20` reduced arcs, proven optimal tour cost `5`, and joint Theorem 1 non-vacuity.

## Source correspondence

- `short_paper_v2.tex`:
  - Subsection 3.1 (`k = ⌈n / 2⌉` sufficiency vs subthreshold failure):
    `IsThresholdNeighborSelection`, `clusteredCost6`,
    `exists_not_isHamiltonian_of_subthreshold`.
  - Subsection 3.2 (`short_paper_v2.tex:294`) and Subsection 5.2 (`short_paper_v2.tex:422`):
    `euclideanPts6`, `exists_strictly_suboptimal_caf_euclidean`, and
    `exists_strict_opt_gap_caf_euclidean` formalize that CAF does not guarantee preservation of
    optimal tours on Euclidean TSP instances.
  - Section 3 & Section 5.1 (Theorem 1 and Table 2 `V = 5` at `short_paper_v2.tex:334`, reduction
    from `20` to `18` arcs and tour feasibility/optimality): `pentagonCost5`,
    `pentagonCost5Real`, `pentagonCafNeighbors`, `arcCount_cafDigraph_pentagonCost5`,
    `isDfjFeasible_cafDigraph_pentagonCost5`, `isDfjOptimal_pentagonCost5Real`, and
    `theorem1_standing_nonvacuity`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_23290

open Finset Function Equiv Equiv.Perm PaperLib.Optimization.TravelingSalesman

section ThresholdSharpness

/-- Parameterized `k`-nearest-neighbor selection predicate: for each vertex `i : V`, `N i` is a
subset of `V \ {i}` of cardinality `k` consisting of neighbors of minimal cost `c i j`. -/
def IsThresholdNeighborSelection {V α : Type*} [Fintype V] [DecidableEq V] [Preorder α]
    (k : ℕ) (c : Matrix V V α) (N : V → Finset V) : Prop :=
  ∀ i : V,
    N i ⊆ Finset.univ.erase i ∧
    (N i).card = k ∧
    ∀ j ∈ N i, ∀ j' ∈ Finset.univ.erase i \ N i, c i j ≤ c i j'

/-- Definitional expansion of `IsThresholdNeighborSelection`. -/
theorem isThresholdNeighborSelection_def {V α : Type*} [Fintype V] [DecidableEq V] [Preorder α]
    (k : ℕ) (c : Matrix V V α) (N : V → Finset V) :
    IsThresholdNeighborSelection k c N =
      ∀ i : V,
        N i ⊆ Finset.univ.erase i ∧
        (N i).card = k ∧
        ∀ j ∈ N i, ∀ j' ∈ Finset.univ.erase i \ N i, c i j ≤ c i j' := rfl

/-- Characterization of `IsThresholdNeighborSelection`. -/
@[simp, grind =]
theorem isThresholdNeighborSelection_iff {V α : Type*} [Fintype V] [DecidableEq V] [Preorder α]
    {k : ℕ} {c : Matrix V V α} {N : V → Finset V} :
    IsThresholdNeighborSelection k c N ↔
      ∀ i : V,
        N i ⊆ Finset.univ.erase i ∧
        (N i).card = k ∧
        ∀ j ∈ N i, ∀ j' ∈ Finset.univ.erase i \ N i, c i j ≤ c i j' := Iff.rfl

/-- When `k = cafNeighborCount (Fintype.card V)`, `IsThresholdNeighborSelection` coincides with
`IsCafNeighborSelection`. -/
theorem isThresholdNeighborSelection_cafNeighborCount_iff
    {V α : Type*} [Fintype V] [DecidableEq V] [Preorder α] (c : Matrix V V α) (N : V → Finset V) :
    IsThresholdNeighborSelection (cafNeighborCount (Fintype.card V)) c N ↔
      IsCafNeighborSelection c N := Iff.rfl

/-- Symmetric metric cost matrix on `Fin 6` partitioned into two 3-vertex clusters `{0, 1, 2}`
and `{3, 4, 5}`: intra-cluster travel cost is `1` and inter-cluster travel cost is `2`. -/
def clusteredCost6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if (i.1 < 3 ↔ j.1 < 3) then 1 else 2

/-- Definitional expansion of `clusteredCost6`. -/
theorem clusteredCost6_def :
    clusteredCost6 =
      Matrix.of (fun i j : Fin 6 ↦
        if i = j then (0 : ℝ) else if (i.1 < 3 ↔ j.1 < 3) then 1 else 2) := rfl

/-- `clusteredCost6` is symmetric and non-negative. -/
theorem isSymmetricNonnegCost_clusteredCost6 : IsSymmetricNonnegCost clusteredCost6 := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [clusteredCost6, Matrix.of_apply]
    split_ifs <;> norm_num
  · simp only [clusteredCost6, Matrix.of_apply, eq_comm (a := i), iff_comm]

/-- `clusteredCost6` satisfies the triangle inequality. -/
theorem satisfiesTriangleInequality_clusteredCost6 :
    SatisfiesTriangleInequality clusteredCost6 := by
  intro i j k
  simp only [clusteredCost6, Matrix.of_apply]
  split_ifs <;> norm_num
  all_goals simp_all

private def clusteredCluster6 (i : Fin 6) : Finset (Fin 6) :=
  if i.1 < 3 then {0, 1, 2} else {3, 4, 5}

private def clusteredSelection2 (i : Fin 6) : Finset (Fin 6) :=
  (clusteredCluster6 i).erase i

private lemma clusteredSelection2_spec :
    IsThresholdNeighborSelection 2 clusteredCost6 clusteredSelection2 := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
  · fin_cases i <;> decide
  · intro j hj j' hj'
    fin_cases i <;> fin_cases j <;> fin_cases j' <;>
      simp_all [clusteredSelection2, clusteredCluster6, clusteredCost6]

/-- Sharpness of the threshold `k = ⌈n / 2⌉`: on `n = 6` vertices with the symmetric metric cost
matrix `clusteredCost6`, retaining `k = 2 < 3 = ⌈6 / 2⌉` lowest-cost neighbors per vertex
disconnects `{0, 1, 2}` from `{3, 4, 5}` and yields a non-Hamiltonian reduced graph. -/
theorem exists_not_isHamiltonian_of_subthreshold :
    ∃ (c : Matrix (Fin 6) (Fin 6) ℝ) (N : Fin 6 → Finset (Fin 6)),
      IsSymmetricNonnegCost c ∧
      SatisfiesTriangleInequality c ∧
      2 < cafNeighborCount (Fintype.card (Fin 6)) ∧
      IsThresholdNeighborSelection 2 c N ∧
      ¬ (cafDigraph N).toSimpleGraphStrict.IsHamiltonian := by
  refine ⟨clusteredCost6, clusteredSelection2, isSymmetricNonnegCost_clusteredCost6,
    satisfiesTriangleInequality_clusteredCost6, by decide, clusteredSelection2_spec, ?_⟩
  intro hH
  have hconn := hH.connected
  obtain ⟨w⟩ := hconn.preconnected 0 3
  have hstay : ∀ {a b : Fin 6} (p : (cafDigraph clusteredSelection2).toSimpleGraphStrict.Walk a b),
      a.1 < 3 → b.1 < 3 := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons u v z hadj _ ih =>
      intro hu
      apply ih
      have hadj' : (cafDigraph clusteredSelection2).Adj u v := hadj.2.1
      fin_cases u <;> fin_cases v <;>
        simp_all [cafDigraph_adj, clusteredSelection2, clusteredCluster6]
  have h3 : (3 : Fin 6).1 < 3 := hstay w (by decide)
  omega

end ThresholdSharpness

section EuclideanNonOptimality

/-- Integer planar coordinates of the 6-point Euclidean witness:
`(5, 5), (5, 4), (4, 1), (2, 0), (5, 3), (1, 5)`. -/
def euclideanCoord6 : Fin 6 → ℤ × ℤ
  | 0 => (5, 5)
  | 1 => (5, 4)
  | 2 => (4, 1)
  | 3 => (2, 0)
  | 4 => (5, 3)
  | 5 => (1, 5)

/-- Definitional expansion of `euclideanCoord6`. -/
theorem euclideanCoord6_def (i : Fin 6) :
    euclideanCoord6 i =
      match i with
      | 0 => (5, 5)
      | 1 => (5, 4)
      | 2 => (4, 1)
      | 3 => (2, 0)
      | 4 => (5, 3)
      | 5 => (1, 5) := rfl

private def sqDist6 (i j : Fin 6) : ℤ :=
  ((euclideanCoord6 i).1 - (euclideanCoord6 j).1) ^ 2 +
    ((euclideanCoord6 i).2 - (euclideanCoord6 j).2) ^ 2

/-- Concrete 6-point configuration in `EuclideanSpace ℝ (Fin 2)` given by coordinates
`(5, 5), (5, 4), (4, 1), (2, 0), (5, 3), (1, 5)`. -/
noncomputable def euclideanPts6 (i : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((euclideanCoord6 i).1 : ℝ), ((euclideanCoord6 i).2 : ℝ)]

/-- Definitional expansion of `euclideanPts6`. -/
theorem euclideanPts6_def (i : Fin 6) :
    euclideanPts6 i =
      WithLp.toLp 2 ![((euclideanCoord6 i).1 : ℝ), ((euclideanCoord6 i).2 : ℝ)] := rfl

private lemma dist_euclideanPts6 (i j : Fin 6) :
    dist (euclideanPts6 i) (euclideanPts6 j) = Real.sqrt (sqDist6 i j : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [euclideanPts6_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs, sqDist6]
  push_cast
  rfl

private def euclideanCafNeighbors6 : Fin 6 → Finset (Fin 6)
  | 0 => {1, 4, 5}
  | 1 => {0, 2, 4}
  | 2 => {1, 3, 4}
  | 3 => {1, 2, 4}
  | 4 => {0, 1, 2}
  | 5 => {0, 1, 4}

private lemma sqDist6_strict_gap (i j j' : Fin 6) (hj : j ∈ euclideanCafNeighbors6 i)
    (hj' : j' ∈ Finset.univ.erase i \ euclideanCafNeighbors6 i) :
    sqDist6 i j < sqDist6 i j' := by
  revert hj hj'
  fin_cases i <;> fin_cases j <;> fin_cases j' <;> decide

private lemma sqDist6_ge_16_of_adj5 (u : Fin 6)
    (hu : (cafDigraph euclideanCafNeighbors6).Adj 5 u) :
    16 ≤ sqDist6 5 u := by
  revert hu
  fin_cases u <;> decide

private lemma sqDist6_pair_adj3 (u v : Fin 6)
    (hu : (cafDigraph euclideanCafNeighbors6).Adj 3 u)
    (hv : (cafDigraph euclideanCafNeighbors6).Adj 3 v)
    (hne : u ≠ v) :
    (4 ≤ sqDist6 3 u ∧ 16 ≤ sqDist6 3 v) ∨ (16 ≤ sqDist6 3 u ∧ 4 ≤ sqDist6 3 v) := by
  revert hu hv hne
  fin_cases u <;> fin_cases v <;> decide

private lemma one_le_sqDist6 (i j : Fin 6) (hne : i ≠ j) :
    1 ≤ sqDist6 i j := by
  revert hne
  fin_cases i <;> fin_cases j <;> decide

private lemma eq_euclideanCafNeighbors6_of_isCafNeighborSelection {N : Fin 6 → Finset (Fin 6)}
    (hN : IsCafNeighborSelection (euclideanCostMatrix euclideanPts6) N) :
    N = euclideanCafNeighbors6 := by
  funext i
  have hsub_eucl : euclideanCafNeighbors6 i ⊆ Finset.univ.erase i := by
    fin_cases i <;> decide
  have hcard_eucl : (euclideanCafNeighbors6 i).card = 3 := by
    fin_cases i <;> decide
  have hcard_N : (N i).card = 3 := by
    simpa [cafNeighborCount_def] using (hN i).2.1
  refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) (by omega)
  by_contra hj_not_eucl
  have hnot_sub : ¬ euclideanCafNeighbors6 i ⊆ N i := fun hsub ↦ by
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact hj_not_eucl (heq ▸ hj)
  obtain ⟨u, hu_eucl, hu_not_N⟩ := Finset.not_subset.mp hnot_sub
  have hu_sdiff : u ∈ Finset.univ.erase i \ N i :=
    Finset.mem_sdiff.mpr ⟨hsub_eucl hu_eucl, hu_not_N⟩
  have hj_sdiff : j ∈ Finset.univ.erase i \ euclideanCafNeighbors6 i :=
    Finset.mem_sdiff.mpr ⟨(hN i).1 hj, hj_not_eucl⟩
  have hle : dist (euclideanPts6 i) (euclideanPts6 j) ≤
      dist (euclideanPts6 i) (euclideanPts6 u) := by
    simpa [euclideanCostMatrix_apply] using (hN i).2.2 j hj u hu_sdiff
  have hsq_lt : sqDist6 i u < sqDist6 i j := sqDist6_strict_gap i u j hu_eucl hj_sdiff
  have hsq_nonneg : (0 : ℝ) ≤ (sqDist6 i u : ℝ) := by
    have h0 : 0 ≤ sqDist6 i u := by
      fin_cases i <;> fin_cases u <;> decide
    exact_mod_cast h0
  have hlt : dist (euclideanPts6 i) (euclideanPts6 u) <
      dist (euclideanPts6 i) (euclideanPts6 j) := by
    rw [dist_euclideanPts6, dist_euclideanPts6]
    exact Real.sqrt_lt_sqrt hsq_nonneg (by exact_mod_cast hsq_lt)
  linarith

private def optTourPerm6 : Perm (Fin 6) where
  toFun
    | 0 => 1
    | 1 => 4
    | 2 => 3
    | 3 => 5
    | 4 => 2
    | 5 => 0
  invFun
    | 0 => 5
    | 1 => 0
    | 2 => 4
    | 3 => 2
    | 4 => 1
    | 5 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma isCycle_optTourPerm6 : optTourPerm6.IsCycle := by
  refine ⟨0, by decide, fun y _ ↦ ?_⟩
  fin_cases y
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨5, by decide⟩

private lemma tourCost_optTourPerm6_lt_16 :
    tourCost (euclideanCostMatrix euclideanPts6) (permToMatrix optTourPerm6) < 16 := by
  rw [tourCost_permToMatrix]
  have hsum :
      ∑ i : Fin 6, euclideanCostMatrix euclideanPts6 i (optTourPerm6 i) =
        Real.sqrt 1 + Real.sqrt 1 + Real.sqrt 5 + Real.sqrt 26 + Real.sqrt 5 + Real.sqrt 16 := by
    rw [Fin.sum_univ_six]
    simp only [euclideanCostMatrix_apply, dist_euclideanPts6, optTourPerm6, Equiv.coe_fn_mk,
      sqDist6, euclideanCoord6]
    norm_num
  rw [hsum]
  have h1 : Real.sqrt 1 = 1 := Real.sqrt_one
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h5 : Real.sqrt 5 < 2.25 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h26 : Real.sqrt 26 < 5.1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma sixteen_le_tourCost_of_caf6 {y : Matrix (Fin 6) (Fin 6) ℝ}
    (hy : IsDfjFeasible (cafDigraph euclideanCafNeighbors6) y) :
    16 ≤ tourCost (euclideanCostMatrix euclideanPts6) y := by
  have hloop : (cafDigraph euclideanCafNeighbors6).IsLoopless :=
    isLoopless_cafDigraph fun i ↦ by fin_cases i <;> decide
  obtain ⟨σ, _, hnofix, hadj, hy_eq⟩ := exists_isCycle_of_isDfjFeasible hloop (by decide) hy
  rw [hy_eq, tourCost_permToMatrix]
  have hnot35 : ¬ (cafDigraph euclideanCafNeighbors6).Adj 3 5 := by decide
  have hnot53 : ¬ (cafDigraph euclideanCafNeighbors6).Adj 5 3 := by decide
  have h5_ne_inv5 : (5 : Fin 6) ≠ σ.symm 5 := fun h ↦
    hnofix 5 (by simpa using congrArg σ h)
  have h5_ne_3 : (5 : Fin 6) ≠ 3 := by decide
  have h5_ne_inv3 : (5 : Fin 6) ≠ σ.symm 3 := fun h ↦
    hnot53 (by rw [← (Equiv.eq_symm_apply σ).mp h]; exact hadj 5)
  have hinv5_ne_3 : σ.symm 5 ≠ 3 := fun h ↦
    hnot35 (by rw [(Equiv.symm_apply_eq σ).mp h]; exact hadj 3)
  have hinv5_ne_inv3 : σ.symm 5 ≠ σ.symm 3 := fun h ↦
    h5_ne_3 (σ.symm.injective h)
  have h3_ne_inv3 : (3 : Fin 6) ≠ σ.symm 3 := fun h ↦
    hnofix 3 (by simpa using congrArg σ h)
  have hσ3_ne_inv3 : σ 3 ≠ σ.symm 3 := by
    intro heq
    let S : Finset (Fin 6) := {3, σ 3}
    have hS_card : S.card = 2 := Finset.card_pair (hnofix 3).symm
    have hS_ne : S ≠ Finset.univ := fun h ↦ by
      have : S.card = 6 := by rw [h]; decide
      omega
    have hsub := hy.subtour_elim S hS_ne (by omega)
    have hσS : σ (σ 3) = 3 := by rw [heq, Equiv.apply_symm_apply]
    have hsumS : ∑ i ∈ S, ∑ j ∈ S, y i j = 2 := by
      rw [hy_eq, Finset.sum_pair (hnofix 3).symm]
      simp only [S, Finset.sum_pair (hnofix 3).symm, permToMatrix_apply, hσS, hnofix 3,
        (hnofix 3).symm, ↓reduceIte]
      norm_num
    rw [hsumS, hS_card] at hsub
    norm_num at hsub
  let T : Finset (Fin 6) := {5, σ.symm 5, 3, σ.symm 3}
  have hT_card : T.card = 4 := by
    simp [T, h5_ne_inv5, h5_ne_3, h5_ne_inv3, hinv5_ne_3, hinv5_ne_inv3, h3_ne_inv3]
  have hTc_card : Tᶜ.card = 2 := by
    rw [Finset.card_compl, hT_card]
    decide
  have hsplit :
      ∑ i : Fin 6, euclideanCostMatrix euclideanPts6 i (σ i) =
        (∑ i ∈ T, euclideanCostMatrix euclideanPts6 i (σ i)) +
          ∑ i ∈ Tᶜ, euclideanCostMatrix euclideanPts6 i (σ i) := by
    rw [Finset.sum_add_sum_compl]
  have hT_sum :
      ∑ i ∈ T, euclideanCostMatrix euclideanPts6 i (σ i) =
        dist (euclideanPts6 5) (euclideanPts6 (σ 5)) +
        dist (euclideanPts6 (σ.symm 5)) (euclideanPts6 5) +
        dist (euclideanPts6 3) (euclideanPts6 (σ 3)) +
        dist (euclideanPts6 (σ.symm 3)) (euclideanPts6 3) := by
    simp only [T, euclideanCostMatrix_apply]
    rw [Finset.sum_insert (by simp [h5_ne_inv5, h5_ne_3, h5_ne_inv3])]
    rw [Finset.sum_insert (by simp [hinv5_ne_3, hinv5_ne_inv3])]
    rw [Finset.sum_insert (by simp [h3_ne_inv3])]
    rw [Finset.sum_singleton, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    ring
  have hge4_of_adj5 : ∀ u : Fin 6, (cafDigraph euclideanCafNeighbors6).Adj 5 u →
      4 ≤ dist (euclideanPts6 5) (euclideanPts6 u) := by
    intro u hu
    rw [dist_euclideanPts6]
    have hsq : 16 ≤ sqDist6 5 u := sqDist6_ge_16_of_adj5 u hu
    have hsqR : (4 : ℝ) ^ 2 ≤ (sqDist6 5 u : ℝ) := by
      have : (16 : ℝ) ≤ (sqDist6 5 u : ℝ) := by exact_mod_cast hsq
      linarith
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr hsqR
  have h5_out : 4 ≤ dist (euclideanPts6 5) (euclideanPts6 (σ 5)) :=
    hge4_of_adj5 (σ 5) (hadj 5)
  have h5_in : 4 ≤ dist (euclideanPts6 (σ.symm 5)) (euclideanPts6 5) := by
    rw [dist_comm]
    refine hge4_of_adj5 (σ.symm 5) ?_
    exact (isSymmetric_cafDigraph euclideanCafNeighbors6) (by simpa using hadj (σ.symm 5))
  have h3_pair :
      6 ≤ dist (euclideanPts6 3) (euclideanPts6 (σ 3)) +
        dist (euclideanPts6 (σ.symm 3)) (euclideanPts6 3) := by
    rw [dist_comm (euclideanPts6 (σ.symm 3)) (euclideanPts6 3),
      dist_euclideanPts6, dist_euclideanPts6]
    have hadj_a : (cafDigraph euclideanCafNeighbors6).Adj 3 (σ 3) := hadj 3
    have hadj_b : (cafDigraph euclideanCafNeighbors6).Adj 3 (σ.symm 3) :=
      (isSymmetric_cafDigraph euclideanCafNeighbors6) (by simpa using hadj (σ.symm 3))
    have hcases := sqDist6_pair_adj3 (σ 3) (σ.symm 3) hadj_a hadj_b hσ3_ne_inv3
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' : (2 : ℝ) ≤ Real.sqrt (sqDist6 3 (σ 3) : ℝ) :=
        (Real.le_sqrt (by norm_num) (by exact_mod_cast (by omega : 0 ≤ sqDist6 3 (σ 3)))).mpr
          (by exact_mod_cast (by omega : 4 ≤ sqDist6 3 (σ 3)))
      have hb' : (4 : ℝ) ≤ Real.sqrt (sqDist6 3 (σ.symm 3) : ℝ) :=
        (Real.le_sqrt (by norm_num) (by exact_mod_cast (by omega : 0 ≤ sqDist6 3 (σ.symm 3)))).mpr
          (by exact_mod_cast (by omega : 16 ≤ sqDist6 3 (σ.symm 3)))
      linarith
    · have ha' : (4 : ℝ) ≤ Real.sqrt (sqDist6 3 (σ 3) : ℝ) :=
        (Real.le_sqrt (by norm_num) (by exact_mod_cast (by omega : 0 ≤ sqDist6 3 (σ 3)))).mpr
          (by exact_mod_cast (by omega : 16 ≤ sqDist6 3 (σ 3)))
      have hb' : (2 : ℝ) ≤ Real.sqrt (sqDist6 3 (σ.symm 3) : ℝ) :=
        (Real.le_sqrt (by norm_num) (by exact_mod_cast (by omega : 0 ≤ sqDist6 3 (σ.symm 3)))).mpr
          (by exact_mod_cast (by omega : 4 ≤ sqDist6 3 (σ.symm 3)))
      linarith
  have hTc_sum : 2 ≤ ∑ i ∈ Tᶜ, euclideanCostMatrix euclideanPts6 i (σ i) := by
    have hge1 : ∀ i ∈ Tᶜ, (1 : ℝ) ≤ euclideanCostMatrix euclideanPts6 i (σ i) := by
      intro i _
      rw [euclideanCostMatrix_apply, dist_euclideanPts6]
      have hsq : 1 ≤ sqDist6 i (σ i) := one_le_sqDist6 i (σ i) (hnofix i).symm
      exact (Real.le_sqrt (by norm_num) (by exact_mod_cast (by omega : 0 ≤ sqDist6 i (σ i)))).mpr
        (by exact_mod_cast (by omega : 1 ≤ sqDist6 i (σ i)))
    calc (2 : ℝ) = ∑ _i ∈ Tᶜ, (1 : ℝ) := by
          rw [Finset.sum_const, hTc_card]
          norm_num
      _ ≤ ∑ i ∈ Tᶜ, euclideanCostMatrix euclideanPts6 i (σ i) := Finset.sum_le_sum hge1
  linarith

/-- Non-preservation of optimal tours under Cost-based Arc Filtering: on the planar Euclidean
6-point configuration `euclideanPts6`, there exists a complete-graph DFJ-feasible tour `x` whose
cost is strictly smaller than the cost of every DFJ-feasible tour `y` on `cafDigraph N`, for
every valid CAF neighbor selection `N`. -/
theorem exists_strictly_suboptimal_caf_euclidean :
    ∃ x : Matrix (Fin 6) (Fin 6) ℝ,
      IsDfjFeasible (⊤ : SimpleGraph (Fin 6)).toDigraph x ∧
      ∀ (N : Fin 6 → Finset (Fin 6)),
        IsCafNeighborSelection (euclideanCostMatrix euclideanPts6) N →
        ∀ y : Matrix (Fin 6) (Fin 6) ℝ,
          IsDfjFeasible (cafDigraph N) y →
          tourCost (euclideanCostMatrix euclideanPts6) x <
            tourCost (euclideanCostMatrix euclideanPts6) y := by
  refine ⟨permToMatrix optTourPerm6, ?_, ?_⟩
  · refine isDfjFeasible_permToMatrix isCycle_optTourPerm6 (by decide) fun i ↦ ?_
    rw [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
    fin_cases i <;> decide
  · intro N hN y hy
    have hNeq := eq_euclideanCafNeighbors6_of_isCafNeighborSelection hN
    subst hNeq
    have hlt := tourCost_optTourPerm6_lt_16
    have hge := sixteen_le_tourCost_of_caf6 hy
    linarith

/-- Non-vacuous strict optimality gap for planar Euclidean TSP under CAF: `euclideanCostMatrix
euclideanPts6` is symmetric, non-negative, and satisfies the triangle inequality, admits at least
one valid CAF selection, and for every valid CAF selection `N`, optimal DFJ tours exist on both
the complete graph and `cafDigraph N` with the complete-graph optimum strictly cheaper than the
CAF optimum. -/
theorem exists_strict_opt_gap_caf_euclidean :
    IsSymmetricNonnegCost (euclideanCostMatrix euclideanPts6) ∧
      SatisfiesTriangleInequality (euclideanCostMatrix euclideanPts6) ∧
      (∃ N : Fin 6 → Finset (Fin 6),
        IsCafNeighborSelection (euclideanCostMatrix euclideanPts6) N) ∧
      ∀ (N : Fin 6 → Finset (Fin 6)),
        IsCafNeighborSelection (euclideanCostMatrix euclideanPts6) N →
        ∃ xOpt yOpt : Matrix (Fin 6) (Fin 6) ℝ,
          IsDfjOptimal (⊤ : SimpleGraph (Fin 6)).toDigraph
            (euclideanCostMatrix euclideanPts6) xOpt ∧
          IsDfjOptimal (cafDigraph N)
            (euclideanCostMatrix euclideanPts6) yOpt ∧
          tourCost (euclideanCostMatrix euclideanPts6) xOpt <
            tourCost (euclideanCostMatrix euclideanPts6) yOpt := by
  refine ⟨isSymmetricNonnegCost_euclideanCostMatrix euclideanPts6,
    satisfiesTriangleInequality_euclideanCostMatrix euclideanPts6,
    ⟨cafNeighbors (euclideanCostMatrix euclideanPts6),
      cafNeighbors_isCafNeighborSelection (by decide) _⟩,
    fun N hN ↦ ?_⟩
  obtain ⟨x, hx_feas, hx_lt⟩ := exists_strictly_suboptimal_caf_euclidean
  have hloop_top : (⊤ : SimpleGraph (Fin 6)).toDigraph.IsLoopless := by
    intro v hv
    rw [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj] at hv
    exact hv rfl
  have hsym_top : (⊤ : SimpleGraph (Fin 6)).toDigraph.IsSymmetric := by
    intro u v huv
    rw [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj] at huv ⊢
    exact huv.symm
  have hH_top : (⊤ : SimpleGraph (Fin 6)).toDigraph.toSimpleGraphStrict.IsHamiltonian :=
    (isDfjFeasible_nonempty_iff_isHamiltonian hloop_top hsym_top (by decide)).mp ⟨x, hx_feas⟩
  obtain ⟨xOpt, hxOpt⟩ :=
    exists_isDfjOptimal_of_isHamiltonian hloop_top hsym_top (by decide) hH_top
      (euclideanCostMatrix euclideanPts6)
  obtain ⟨yOpt, hyOpt⟩ := exists_isDfjOptimal_cafDigraph (by decide) hN
  exact ⟨xOpt, yOpt, hxOpt, hyOpt, lt_of_le_of_lt (hxOpt.2 x hx_feas) (hx_lt N hN yOpt hyOpt.1)⟩

end EuclideanNonOptimality

section FiveCityInstance

/-- Integer travel cost matrix on `Fin 5` assigning cost `1` to cycle edges `(i, i ± 1 mod 5)`
and cost `2` to chords. -/
def pentagonCost5 : Matrix (Fin 5) (Fin 5) ℕ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else if (i.1 + 1) % 5 = j.1 ∨ (j.1 + 1) % 5 = i.1 then 1
    else 2

/-- Definitional expansion of `pentagonCost5`. -/
theorem pentagonCost5_def :
    pentagonCost5 =
      Matrix.of (fun i j : Fin 5 ↦
        if i = j then 0
        else if (i.1 + 1) % 5 = j.1 ∨ (j.1 + 1) % 5 = i.1 then 1
        else 2) := rfl

/-- Real-valued travel cost matrix on `Fin 5` corresponding to `pentagonCost5`. -/
def pentagonCost5Real : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ (pentagonCost5 i j : ℝ)

/-- Definitional expansion of `pentagonCost5Real`. -/
theorem pentagonCost5Real_def :
    pentagonCost5Real = Matrix.of (fun i j : Fin 5 ↦ (pentagonCost5 i j : ℝ)) := rfl

/-- `pentagonCost5Real` is symmetric and non-negative. -/
theorem isSymmetricNonnegCost_pentagonCost5Real : IsSymmetricNonnegCost pentagonCost5Real := by
  refine ⟨fun i j ↦ Nat.cast_nonneg _, fun i j ↦ ?_⟩
  simp only [pentagonCost5Real, pentagonCost5, Matrix.of_apply, eq_comm (a := i), or_comm]

/-- `pentagonCost5Real` satisfies the triangle inequality. -/
theorem satisfiesTriangleInequality_pentagonCost5Real :
    SatisfiesTriangleInequality pentagonCost5Real := by
  intro i j k
  simp only [pentagonCost5Real, Matrix.of_apply]
  exact_mod_cast (show pentagonCost5 i j ≤ pentagonCost5 i k + pentagonCost5 k j by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide)

/-- Explicit 3-nearest-neighbor CAF selection on `Fin 5` for `pentagonCost5`: each vertex retains
its two cycle neighbors of cost `1` together with its lowest-indexed chord neighbor of cost `2`. -/
def pentagonCafNeighbors (i : Fin 5) : Finset (Fin 5) :=
  match i with
  | 0 => {1, 4, 2}
  | 1 => {2, 0, 3}
  | 2 => {3, 1, 0}
  | 3 => {4, 2, 0}
  | 4 => {0, 3, 1}

/-- Definitional expansion of `pentagonCafNeighbors`. -/
theorem pentagonCafNeighbors_def (i : Fin 5) :
    pentagonCafNeighbors i =
      match i with
      | 0 => {1, 4, 2}
      | 1 => {2, 0, 3}
      | 2 => {3, 1, 0}
      | 3 => {4, 2, 0}
      | 4 => {0, 3, 1} := rfl

/-- `pentagonCafNeighbors` is a valid CAF neighbor selection (`k = ⌈5 / 2⌉ = 3`) for the
integer cost matrix `pentagonCost5`. -/
theorem isCafNeighborSelection_pentagonCafNeighbors :
    IsCafNeighborSelection pentagonCost5 pentagonCafNeighbors := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · intro j hj j' hj'
    fin_cases i <;> fin_cases j <;> fin_cases j' <;>
      simp_all [pentagonCafNeighbors, pentagonCost5]

/-- `pentagonCafNeighbors` is a valid CAF neighbor selection (`k = ⌈5 / 2⌉ = 3`) for the
real-valued cost matrix `pentagonCost5Real`. -/
theorem isCafNeighborSelection_pentagonCafNeighbors_real :
    IsCafNeighborSelection pentagonCost5Real pentagonCafNeighbors := by
  intro i
  refine ⟨(isCafNeighborSelection_pentagonCafNeighbors i).1,
    (isCafNeighborSelection_pentagonCafNeighbors i).2.1, fun j hj j' hj' ↦ ?_⟩
  simp only [pentagonCost5Real, Matrix.of_apply]
  exact_mod_cast (isCafNeighborSelection_pentagonCafNeighbors i).2.2 j hj j' hj'

/-- Arc-count reduction on `Fin 5`: the complete loopless digraph has `20` arcs, while the
CAF-reduced digraph on `pentagonCost5` has `18` arcs. -/
theorem arcCount_cafDigraph_pentagonCost5 :
    (⊤ : SimpleGraph (Fin 5)).toDigraph.arcCount = 20 ∧
      (cafDigraph pentagonCafNeighbors).arcCount = 18 := by
  refine ⟨by rw [arcCount_toDigraph_top]; decide, ?_⟩
  rw [Digraph.arcCount_eq_card_filter]
  decide

/-- The undirected graph induced by the CAF-reduced digraph of `pentagonCost5` is Hamiltonian. -/
theorem isHamiltonian_cafDigraph_pentagonCost5 :
    (cafDigraph pentagonCafNeighbors).toSimpleGraphStrict.IsHamiltonian :=
  isHamiltonian_toSimpleGraphStrict_cafDigraph (by decide)
    isCafNeighborSelection_pentagonCafNeighbors

/-- Concrete DFJ ILP feasibility and tour cost on `Fin 5`: `finRotate 5` yields a feasible
DFJ solution in both the CAF-reduced digraph (`18` arcs) and the complete digraph (`20` arcs)
with tour cost `5`. -/
theorem isDfjFeasible_cafDigraph_pentagonCost5 :
    IsDfjFeasible (cafDigraph pentagonCafNeighbors) (permToMatrix (finRotate 5)) ∧
      IsDfjFeasible (⊤ : SimpleGraph (Fin 5)).toDigraph (permToMatrix (finRotate 5)) ∧
      tourCost pentagonCost5Real (permToMatrix (finRotate 5)) = 5 := by
  have hfeas_red :
      IsDfjFeasible (cafDigraph pentagonCafNeighbors) (permToMatrix (finRotate 5)) :=
    isDfjFeasible_permToMatrix (isCycle_finRotate (n := 3)) (by decide) (by decide)
  have hfeas_full :
      IsDfjFeasible (⊤ : SimpleGraph (Fin 5)).toDigraph (permToMatrix (finRotate 5)) :=
    hfeas_red.mono (cafDigraph_le_toDigraph_top fun i ↦
      (isCafNeighborSelection_pentagonCafNeighbors i).1)
  have hcost : tourCost pentagonCost5Real (permToMatrix (finRotate 5)) = 5 := by
    rw [tourCost_permToMatrix]
    simp only [pentagonCost5Real, Matrix.of_apply]
    norm_cast
  exact ⟨hfeas_red, hfeas_full, hcost⟩

/-- Optimality of `finRotate 5` on `pentagonCost5Real`: every DFJ-feasible tour on the complete
digraph (and hence on the CAF-reduced digraph) has cost at least `5`, so `permToMatrix
(finRotate 5)` is DFJ-optimal in both digraphs with minimum tour cost `5`. -/
theorem isDfjOptimal_pentagonCost5Real :
    IsDfjOptimal (cafDigraph pentagonCafNeighbors) pentagonCost5Real
        (permToMatrix (finRotate 5)) ∧
      IsDfjOptimal (⊤ : SimpleGraph (Fin 5)).toDigraph pentagonCost5Real
        (permToMatrix (finRotate 5)) := by
  obtain ⟨hfeas_red, hfeas_full, hcost⟩ := isDfjFeasible_cafDigraph_pentagonCost5
  have hlb :
      ∀ y : Matrix (Fin 5) (Fin 5) ℝ,
        IsDfjFeasible (⊤ : SimpleGraph (Fin 5)).toDigraph y →
        5 ≤ tourCost pentagonCost5Real y := by
    intro y hy
    have hloop : (⊤ : SimpleGraph (Fin 5)).toDigraph.IsLoopless := by
      intro v hv
      rw [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj] at hv
      exact hv rfl
    obtain ⟨σ, _, hnofix, _, hy_eq⟩ := exists_isCycle_of_isDfjFeasible hloop (by decide) hy
    rw [hy_eq, tourCost_permToMatrix]
    have hge1 : ∀ i : Fin 5, (1 : ℝ) ≤ pentagonCost5Real i (σ i) := by
      intro i
      simp only [pentagonCost5Real, Matrix.of_apply]
      have hne : i ≠ σ i := (hnofix i).symm
      have hnat : 1 ≤ pentagonCost5 i (σ i) := by
        simp only [pentagonCost5, Matrix.of_apply, hne, ↓reduceIte]
        split_ifs <;> omega
      exact_mod_cast hnat
    calc (5 : ℝ) = ∑ _i : Fin 5, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin 5, pentagonCost5Real i (σ i) := Finset.sum_le_sum fun i _ ↦ hge1 i
  refine ⟨⟨hfeas_red, fun y hy ↦ ?_⟩, ⟨hfeas_full, fun y hy ↦ ?_⟩⟩
  · rw [hcost]
    exact hlb y (hy.mono (cafDigraph_le_toDigraph_top fun i ↦
      (isCafNeighborSelection_pentagonCafNeighbors i).1))
  · rw [hcost]
    exact hlb y hy

/-- Joint non-vacuity witness for CAF feasibility (`isHamiltonian_toSimpleGraphStrict_cafDigraph`)
and all standing metric TSP hypotheses (`IsSymmetricNonnegCost`, `SatisfiesTriangleInequality`,
`3 ≤ n`, `IsCafNeighborSelection`, optimal reduced-graph DFJ feasibility, and strict arc
reduction from `20` to `18` arcs on `Fin 5`). -/
theorem theorem1_standing_nonvacuity :
    ∃ (c : Matrix (Fin 5) (Fin 5) ℝ) (N : Fin 5 → Finset (Fin 5))
      (xOpt : Matrix (Fin 5) (Fin 5) ℝ),
      IsSymmetricNonnegCost c ∧
        SatisfiesTriangleInequality c ∧
        3 ≤ Fintype.card (Fin 5) ∧
        IsCafNeighborSelection c N ∧
        (cafDigraph N).toSimpleGraphStrict.IsHamiltonian ∧
        IsDfjOptimal (cafDigraph N) c xOpt ∧
        (cafDigraph N).arcCount < (⊤ : SimpleGraph (Fin 5)).toDigraph.arcCount := by
  refine ⟨pentagonCost5Real, pentagonCafNeighbors, permToMatrix (finRotate 5),
    isSymmetricNonnegCost_pentagonCost5Real, satisfiesTriangleInequality_pentagonCost5Real,
    by decide, isCafNeighborSelection_pentagonCafNeighbors_real,
    isHamiltonian_cafDigraph_pentagonCost5, isDfjOptimal_pentagonCost5Real.1, ?_⟩
  obtain ⟨h20, h18⟩ := arcCount_cafDigraph_pentagonCost5
  omega

end FiveCityInstance

end Papers.arxiv_2603_23290
