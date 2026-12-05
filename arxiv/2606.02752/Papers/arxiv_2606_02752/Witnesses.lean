module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo V. L. Barboza, Robert Sabourin,
   Rafael M. O. Cruz, "Online K-d tree for approximate neighborhood search in data streams",
   arXiv:2606.02752, https://arxiv.org/abs/2606.02752. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02752.ANN
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses

Provides unconditional, non-degenerate witnesses on `EuclideanSpace ℝ (Fin 2)` at the paper's
default hyperparameters (`γ = 2`, `β = 0.3`, `main.tex:404`) establishing joint satisfiability of
every custom structure/predicate hypothesis and concretely demonstrating:

* `nonvacuity_onlineKDTree_streaming`: simultaneous inhabitation of `OnlineKDTree.WellFormed`,
  `KDTree.IsValid`, `KDTree.HasCyclicSplits`, `OnlineKDTreeRep`, `IsExactKNN` (under Canberra,
  Euclidean, and Manhattan distances with `k = 2`), and the memory bound
  `7 * size ≤ 10 * activeSize` on a 2D tree containing both active and lazy-deleted nodes.
* `witness_canberra_pruning_saves_visits`: concrete 2D valid K-d tree where exact Canberra search
  strictly prunes a subtree (`annVisits = 2 < 3 = size`) while returning the exact nearest neighbor.
* `witness_canberra_pruning_barrier`: concrete 2D valid K-d tree where all active instances have
  Canberra distance `2 > 1` from the query, causing exact Canberra search to visit all `3` nodes
  (`annVisits = size`, zero subtrees pruned, `main.tex:371`).
* `witness_lazyDelete_excludes_closest`: concrete 2D valid K-d tree demonstrating that lazy
  deletion of the nearest point preserves `IsValid`, `size`, and `height` while causing Algorithm 1
  to return the next-closest active neighbor.
-/

public section

namespace Papers.arxiv_2606_02752

/-- Construct a 2D feature vector in `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma pt2_zero (x y : ℝ) : pt2 x y 0 = x := by
  simp [pt2]

private lemma pt2_one (x y : ℝ) : pt2 x y 1 = y := by
  simp [pt2]

/-- Construct a labeled 2D instance. -/
private noncomputable def inst2 (x y : ℝ) (lbl : ℕ) : Instance 2 ℕ :=
  ⟨pt2 x y, lbl⟩

/-- Construct a 3-node balanced 2D K-d tree splitting on coordinate `0` at the root and coordinate
`1` at both leaf children. -/
private noncomputable def threeNode2 (pRoot pLeft pRight : Instance 2 ℕ) : KDTree 2 ℕ :=
  .node pRoot 0 true (.node pLeft 1 true .empty .empty) (.node pRight 1 true .empty .empty)

/-- Validity and cyclic-splits helper for `threeNode2`. -/
private lemma threeNode2_isValid {pRoot pLeft pRight : Instance 2 ℕ}
    (hlt : pLeft.features 0 < pRoot.features 0)
    (hge : pRoot.features 0 ≤ pRight.features 0) :
    (threeNode2 pRoot pLeft pRight).IsValid := by
  unfold threeNode2
  rw [KDTree.isValid_node_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [KDTree.toList_node, KDTree.toList_empty, List.append_nil, List.mem_singleton] at hx
    subst hx
    exact hlt
  · intro x hx
    simp only [KDTree.toList_node, KDTree.toList_empty, List.append_nil, List.mem_singleton] at hx
    subst hx
    exact hge
  · rw [KDTree.isValid_node_iff]; simp
  · rw [KDTree.isValid_node_iff]; simp

private lemma threeNode2_hasCyclicSplits (pRoot pLeft pRight : Instance 2 ℕ) :
    (threeNode2 pRoot pLeft pRight).HasCyclicSplits 0 := by
  unfold threeNode2
  rw [KDTree.hasCyclicSplits_node_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rw [KDTree.hasCyclicSplits_node_iff]; simp
  · rw [KDTree.hasCyclicSplits_node_iff]; simp

/-- **Joint Non-Vacuity Witness for `OnlineKDTree.WellFormed`, `OnlineKDTreeRep`, Memory Bound,
and Exact `k = 2` Search**: constructs a concrete 2D `OnlineKDTree` at the paper's hyperparameters
`γ = 2, β = 3 / 10` (`main.tex:404`) with `4` nodes (`3` active, `1` lazy-deleted), proving
`WellFormed`, `OnlineKDTreeRep`, `7 * size ≤ 10 * activeSize`, and exact `2`-NN search under
Canberra, Euclidean, and Manhattan distances simultaneously. -/
theorem nonvacuity_onlineKDTree_streaming :
    ∃ (st : OnlineKDTree 2 ℕ) (q : EuclideanSpace ℝ (Fin 2)),
      st.WellFormed ∧
      st.gamma = 2 ∧
      st.beta = 3 / 10 ∧
      st.tree.size = 4 ∧
      st.tree.activeSize = 3 ∧
      st.tree.deletedSize = 1 ∧
      7 * st.tree.size ≤ 10 * st.tree.activeSize ∧
      OnlineKDTreeRep 2 (3 / 10) st.tree.activeMultiset st ∧
      IsExactKNN canberraDist st.tree.activeMultiset q 2
        (annSearch canberraDist canberraSplitCriterion 0 st.tree q [] 2) ∧
      IsExactKNN dist st.tree.activeMultiset q 2
        (annSearch dist minkowskiSplitCriterion 0 st.tree q [] 2) ∧
      IsExactKNN manhattanDist st.tree.activeMultiset q 2
        (annSearch manhattanDist minkowskiSplitCriterion 0 st.tree q [] 2) := by
  let p0 := inst2 1 2 0
  let p1 := inst2 3 5 1
  let p2 := inst2 6 1 2
  let p3 := inst2 9 4 3
  let st₀ := OnlineKDTree.ofList [p0, p1, p2, p3] 2 (3 / 10)
  have hwf₀ : st₀.WellFormed :=
    OnlineKDTree.wellFormed_ofList [p0, p1, p2, p3] (by norm_num) (by norm_num) (by norm_num)
  have hmem_p1 : p1 ∈ st₀.tree.activeMultiset := by
    rw [OnlineKDTree.activeMultiset_ofList]
    simp
  have hsz₀ : st₀.tree.size = 4 := by
    simp [st₀]
  have hact₀ : st₀.tree.activeSize = 4 := by
    simp [st₀]
  have hdel₀ : st₀.tree.deletedSize = 0 := by
    simp [st₀]
  let t₁ := st₀.tree.lazyDelete p1
  have hsz₁ : t₁.size = 4 := by
    simp [t₁, hsz₀]
  have hact₁ : t₁.activeSize = 3 := by
    have h := KDTree.activeSize_lazyDelete_of_mem hwf₀.valid hmem_p1
    change t₁.activeSize + 1 = st₀.tree.activeSize at h
    omega
  have hdel₁ : t₁.deletedSize = 1 := by
    have h := KDTree.deletedSize_lazyDelete_of_mem hwf₀.valid hmem_p1
    change t₁.deletedSize = st₀.tree.deletedSize + 1 at h
    omega
  let st₁ : OnlineKDTree 2 ℕ := ⟨t₁, 4, 2, 3 / 10⟩
  have hwf₁ : st₁.WellFormed :=
    { valid := KDTree.isValid_lazyDelete p1 hwf₀.valid
      cyclic := KDTree.hasCyclicSplits_lazyDelete p1 hwf₀.cyclic
      gamma_gt_one := by norm_num
      beta_nonneg := by norm_num
      beta_lt_one := by norm_num
      initialSize_le_size := by simp [st₁, hsz₁]
      size_bound := by
        right
        simp only [st₁, hsz₁]
        norm_num
      deleted_bound := by
        simp only [st₁, hsz₁, hdel₁]
        norm_num }
  let q := pt2 2 3
  refine ⟨st₁, q, hwf₁, rfl, rfl, hsz₁, hact₁, hdel₁,
    OnlineKDTree.size_bound_paper_beta hwf₁ rfl,
    OnlineKDTreeRep.intro hwf₁ rfl rfl rfl,
    annSearch_canberra_isExactKNN (by omega) hwf₁.valid q,
    annSearch_euclidean_isExactKNN (by omega) hwf₁.valid q,
    annSearch_manhattan_isExactKNN (by omega) hwf₁.valid q⟩

/-- **Positive Canberra Pruning Witness (`main.tex:357-364`)**:
on a concrete 3-node valid 2D K-d tree (`root = (1, 1)`, `left = (0, 1)`, `right = (10, 1)`) and
query `q = (9, 1)`, exact Canberra search (`ε = 0`, `k = 1`) prunes the left subtree
(`annVisits = 2 < 3 = size`) while returning the exact nearest neighbor `(10, 1)`. -/
theorem witness_canberra_pruning_saves_visits :
    ∃ (t : KDTree 2 ℕ) (q : EuclideanSpace ℝ (Fin 2)),
      t.IsValid ∧
      t.HasCyclicSplits 0 ∧
      t.size = 3 ∧
      annVisits canberraDist canberraSplitCriterion 0 t q [] 1 = 2 ∧
      annVisits canberraDist canberraSplitCriterion 0 t q [] 1 < t.size ∧
      IsExactKNN canberraDist t.activeMultiset q 1
        (annSearch canberraDist canberraSplitCriterion 0 t q [] 1) := by
  let pRoot := inst2 1 1 0
  let pLeft := inst2 0 1 1
  let pRight := inst2 10 1 2
  let tLeft : KDTree 2 ℕ := .node pLeft 1 true .empty .empty
  let tRight : KDTree 2 ℕ := .node pRight 1 true .empty .empty
  let t : KDTree 2 ℕ := threeNode2 pRoot pLeft pRight
  let q := pt2 9 1
  have hval : t.IsValid := threeNode2_isValid
    (by simp only [pLeft, pRoot, inst2, pt2_zero]; norm_num)
    (by simp only [pRight, pRoot, inst2, pt2_zero]; norm_num)
  have hcyc : t.HasCyclicSplits 0 := threeNode2_hasCyclicSplits pRoot pLeft pRight
  have hgo : pRoot.features 0 ≤ q 0 := by
    simp only [pRoot, q, inst2, pt2_zero]
    norm_num
  have hd_root : canberraDist q pRoot.features = 4 / 5 := by
    rw [canberraDist_eq_sum, Fin.sum_univ_two]
    simp only [q, pRoot, inst2, pt2_zero, pt2_one, canberraCoord_self, add_zero, canberraCoord_eq]
    norm_num
  have hd_right : canberraDist q pRight.features = 1 / 19 := by
    rw [canberraDist_eq_sum, Fin.sum_univ_two]
    simp only [q, pRight, inst2, pt2_zero, pt2_one, canberraCoord_self, add_zero, canberraCoord_eq]
    norm_num
  have hcrit : canberraSplitCriterion q pRoot.features 0 = 4 / 5 := by
    rw [canberraSplitCriterion_eq]
    simp only [q, pRoot, inst2, pt2_zero, canberraCoord_eq]
    norm_num
  have hacc1 : updateNeighbors canberraDist q 1 [] pRoot = [pRoot] :=
    updateNeighbors_nil canberraDist q (by omega) pRoot
  have hacc2 : annSearch canberraDist canberraSplitCriterion 0 tRight q [pRoot] 1 = [pRight] := by
    rw [annSearch_leaf]
    simp only [↓reduceIte]
    exact updateNeighbors_singleton_one_of_lt (by rw [hd_right, hd_root]; norm_num)
  have hvis : annVisits canberraDist canberraSplitCriterion 0 t q [] 1 = 2 := by
    have hpruned := annVisits_node_pruned_right (distFn := canberraDist)
      (splitCrit := canberraSplitCriterion) (ε := 0) (inst := pRoot) (s := 0) (act := true)
      (l := tLeft) (r := tRight) (q := q) (neighbors := []) (k := 1) hgo
      (by simp [hacc1, hacc2])
      (by
        simp only [↓reduceIte, hacc1, hacc2, add_zero, one_mul, hcrit]
        rw [maxDist_eq_getLast canberraDist q (List.cons_ne_nil _ _)]
        simp only [List.getLast_singleton, hd_right]
        norm_num)
    have hleaf : annVisits canberraDist canberraSplitCriterion 0 tRight q [pRoot] 1 = 1 :=
      annVisits_leaf canberraDist canberraSplitCriterion 0 pRight 1 true q [pRoot] 1
    simpa only [t, threeNode2, tLeft, tRight, ↓reduceIte, hacc1, hleaf] using hpruned
  refine ⟨t, q, hval, hcyc, by simp [t, threeNode2], hvis, by rw [hvis]; simp [t, threeNode2],
    annSearch_canberra_isExactKNN (by omega) hval q⟩

/-- **Canberra Pruning Barrier Witness (`main.tex:371`)**:
on a concrete 3-node valid 2D K-d tree whose active points all lie in the first quadrant and
query `q = (-1, -1)`, every active point has Canberra distance `2 > 1` from `q`, so exact
Canberra search visits all `3` nodes (`annVisits = size`, zero subtrees pruned). -/
theorem witness_canberra_pruning_barrier :
    ∃ (t : KDTree 2 ℕ) (q : EuclideanSpace ℝ (Fin 2)),
      t.IsValid ∧
      t.HasCyclicSplits 0 ∧
      t.size = 3 ∧
      annVisits canberraDist canberraSplitCriterion 0 t q [] 1 = t.size := by
  let pRoot := inst2 2 2 0
  let pLeft := inst2 1 3 1
  let pRight := inst2 4 1 2
  let t : KDTree 2 ℕ := threeNode2 pRoot pLeft pRight
  let q := pt2 (-1) (-1)
  have hval : t.IsValid := threeNode2_isValid
    (by simp only [pLeft, pRoot, inst2, pt2_zero]; norm_num)
    (by simp only [pRight, pRoot, inst2, pt2_zero]; norm_num)
  have hcyc : t.HasCyclicSplits 0 := threeNode2_hasCyclicSplits pRoot pLeft pRight
  have hgt : ∀ x ∈ t.activeList, 1 + (0 : ℝ) < canberraDist q x.features := by
    intro x hx
    simp only [t, threeNode2, KDTree.activeList_node, KDTree.activeList_empty, ↓reduceIte,
      List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl <;>
    · rw [canberraDist_eq_sum, Fin.sum_univ_two]
      simp only [q, pRoot, pLeft, pRight, inst2, pt2_zero, pt2_one, canberraCoord_eq]
      norm_num
  exact ⟨t, q, hval, hcyc, by simp [t, threeNode2],
    annVisits_canberra_eq_size_of_dist_gt (le_refl 0) (by omega) t q hgt⟩

/-- **Lazy-Deletion Exclusion Witness (`main.tex:204, 258`)**:
lazily deleting the exact-match query point `(2, 2)` from a 3-node valid 2D K-d tree preserves
`IsValid`, `size = 3`, and `height = 2`, while causing exact Canberra `1`-NN search to ignore the
deleted node and return the unique nearest remaining active neighbor `(4, 2)`
(distance `1 / 3 < 2`). -/
theorem witness_lazyDelete_excludes_closest :
    ∃ (t : KDTree 2 ℕ) (pDel pNext : Instance 2 ℕ),
      t.IsValid ∧
      (t.lazyDelete pDel).IsValid ∧
      (t.lazyDelete pDel).size = t.size ∧
      (t.lazyDelete pDel).height = t.height ∧
      pDel ∉ (t.lazyDelete pDel).activeMultiset ∧
      annSearch canberraDist canberraSplitCriterion 0 (t.lazyDelete pDel) pDel.features [] 1 =
        [pNext] := by
  let pDel := inst2 2 2 0
  let pFar := inst2 (-2) (-2) 1
  let pNext := inst2 4 2 2
  let t : KDTree 2 ℕ := threeNode2 pDel pFar pNext
  have hval : t.IsValid := threeNode2_isValid
    (by simp only [pFar, pDel, inst2, pt2_zero]; norm_num)
    (by simp only [pNext, pDel, inst2, pt2_zero]; norm_num)
  have hval_del : (t.lazyDelete pDel).IsValid := KDTree.isValid_lazyDelete pDel hval
  have hmem : pDel ∈ t.activeMultiset := by
    simp [t, threeNode2]
  have hms_del :
      (t.lazyDelete pDel).activeMultiset = ({pFar, pNext} : Multiset (Instance 2 ℕ)) := by
    have hadd := KDTree.activeMultiset_lazyDelete_add_of_mem hval hmem
    have ht_ms : t.activeMultiset = ({pFar, pNext} : Multiset (Instance 2 ℕ)) + {pDel} := by
      simp only [t, threeNode2, KDTree.activeMultiset_node, KDTree.activeMultiset_empty,
        ↓reduceIte, add_zero, Multiset.insert_eq_cons, ← Multiset.singleton_add]
      abel
    rw [ht_ms] at hadd
    exact add_right_cancel hadd
  have hne_far : pDel ≠ pFar := by
    intro h
    have h0 := congrArg (fun u : Instance 2 ℕ ↦ u.features 0) h
    simp only [pDel, pFar, inst2, pt2_zero] at h0
    norm_num at h0
  have hne_next : pDel ≠ pNext := by
    intro h
    have h0 := congrArg (fun u : Instance 2 ℕ ↦ u.features 0) h
    simp only [pDel, pNext, inst2, pt2_zero] at h0
    norm_num at h0
  have hnotmem : pDel ∉ (t.lazyDelete pDel).activeMultiset := by
    rw [hms_del]
    simp [hne_far, hne_next]
  have hknn := annSearch_canberra_isExactKNN (k := 1) (by omega) hval_del pDel.features
  have hpos : 0 < (t.lazyDelete pDel).activeMultiset.card := by
    rw [hms_del]
    simp
  obtain ⟨z, hout, hz_mem, hz_min⟩ := nearest_of_isExactKNN_one hknn hpos
  have hd_next : canberraDist pDel.features pNext.features = 1 / 3 := by
    rw [canberraDist_eq_sum, Fin.sum_univ_two]
    simp only [pDel, pNext, inst2, pt2_zero, pt2_one, canberraCoord_self, add_zero,
      canberraCoord_eq]
    norm_num
  have hd_far : canberraDist pDel.features pFar.features = 2 := by
    rw [canberraDist_eq_sum, Fin.sum_univ_two]
    simp only [pDel, pFar, inst2, pt2_zero, pt2_one, canberraCoord_eq]
    norm_num
  have hz_eq : z = pNext := by
    rw [hms_del] at hz_mem hz_min
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz_mem
    rcases hz_mem with rfl | rfl
    · have hle := hz_min pNext (by simp)
      rw [hd_far, hd_next] at hle
      linarith
    · rfl
  subst hz_eq
  exact ⟨t, pDel, pNext, hval, hval_del, KDTree.size_lazyDelete pDel t,
    KDTree.height_lazyDelete pDel t, hnotmem, hout⟩

end Papers.arxiv_2606_02752
