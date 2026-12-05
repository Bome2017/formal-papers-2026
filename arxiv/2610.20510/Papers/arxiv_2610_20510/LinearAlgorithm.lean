/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, "Claw-Free and Line Graph Edge
   Deletion on Block Graphs", arXiv:2610.20510 (v1), https://arxiv.org/abs/2610.20510. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20510.TreeOptimization

/-!
# Linear-Time DP Equations, Per-Component Optimality, and Unconditional Main Theorems

Connects the local dynamic programming recurrences and bucket-grouped linear-time cost sorting
(Sections 5–6, Equations (5)–(9), Lemma 4) directly to the global `RootedBlockDecomposition`
tables `D` and `M`, proves the per-component optimality statement of Proposition 2
(`\label{dp_prop}`, lines 358–364), and proves completely unconditional empty-or-nonempty forms of
Theorem 1 (`\label{main}`, lines 75–81) and Theorem 2 (`\label{thm:stars}`, lines 491–493) from:

- Rajat Adak, *"Claw-Free and Line Graph Edge Deletion on Block Graphs"*, `arXiv:2610.20510v1`.
-/

public section

namespace Papers.arxiv_2610_20510

open SimpleGraph Set Finset
open scoped BigOperators

universe u

variable {V : Type u}

/-! ### 1. Global DP Table Equations (5)–(9) and Bucket-Grouped Block Recovery -/

namespace RootedBlockDecomposition

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} (decomp : RootedBlockDecomposition G)

/-- **Equation (5) on global DP table `D` (`x = 0`, Section 5, line 333)**:
$$D_v(0) = \sum_{B \in \ch(v)} M_B(0) + g_1(v) + g_2(v).$$ -/
theorem D_eqn5_zero (v : V) :
    decomp.D 2 v 0 =
      (∑ B ∈ decomp.childBlocks v, decomp.M 2 B 0) +
        topGain (decomp.childBlocks v) (fun B ↦ decomp.M 2 B 0) (fun B ↦ decomp.M 2 B 1) 0 +
        topGain (decomp.childBlocks v) (fun B ↦ decomp.M 2 B 0) (fun B ↦ decomp.M 2 B 1) 1 := by
  rw [decomp.D_eq]
  exact eqn5_dpVertex_zero (decomp.childBlocks v) (fun B ↦ decomp.M 2 B 0) (fun B ↦ decomp.M 2 B 1)

/-- **Equation (5) on global DP table `D` (`x = 1`, Section 5, line 335)**:
$$D_v(1) = \sum_{B \in \ch(v)} M_B(0) + g_1(v).$$ -/
theorem D_eqn5_one (v : V) :
    decomp.D 2 v 1 =
      (∑ B ∈ decomp.childBlocks v, decomp.M 2 B 0) +
        topGain (decomp.childBlocks v) (fun B ↦ decomp.M 2 B 0) (fun B ↦ decomp.M 2 B 1) 0 := by
  rw [decomp.D_eq]
  exact eqn5_dpVertex_one (decomp.childBlocks v) (fun B ↦ decomp.M 2 B 0) (fun B ↦ decomp.M 2 B 1)

/-- **Equation (6) and Section 8 cost identity on global DP table `D` (lines 340, 503)**:
For $r \ge 1$, the cost $c_v = D_v(0) - D_v(1)$ equals the $r$-th largest child gain $g_r(v)$. -/
theorem D_cost_eq_topGain {r : ℕ} (hr : 1 ≤ r) (v : V) :
    decomp.D r v 0 - decomp.D r v 1 =
      topGain (decomp.childBlocks v) (fun B ↦ decomp.M r B 0) (fun B ↦ decomp.M r B 1) (r - 1) := by
  rw [decomp.D_eq r v 0, decomp.D_eq r v 1]
  exact dpVertexCostR_eq_topGain hr (decomp.childBlocks v)
    (fun B ↦ decomp.M r B 0) (fun B ↦ decomp.M r B 1)

/-- **Equation (7) on global DP table `M` (Section 5, lines 350–354)**. -/
theorem M_eqn7 (r : ℕ) (B : Finset V) (x : ℕ) :
    (decomp.M r B x : ℤ) =
      (∑ u ∈ B.erase (decomp.parent B), (decomp.D r u 0 : ℤ)) +
        ((B.erase (decomp.parent B)).powerset.image
          (blockNetGain (fun u ↦ decomp.D r u 0 - decomp.D r u 1) x)).max'
          (by simp [Finset.powerset_nonempty]) := by
  rw [decomp.M_eq]
  exact eqn7_dpBlock B (decomp.parent B) (fun u _ ↦ decomp.D_one_le_D_zero r u) x

/-- **Equation (8) on global DP table `M` (Section 6, lines 398–406)**. -/
theorem M_eqn8 (r : ℕ) (B : Finset V) (x : ℕ) :
    (decomp.M r B x : ℤ) =
      (∑ u ∈ B.erase (decomp.parent B), (decomp.D r u 0 : ℤ)) +
        ((Finset.range ((B.erase (decomp.parent B)).card + 1)).image
          (fun j ↦ ((j + x).choose 2 : ℤ) -
            ∑ i ∈ Finset.range j,
              ((sortedChildCosts B (decomp.parent B)
                (fun u ↦ decomp.D r u 0 - decomp.D r u 1)).getD i 0 : ℤ))).max'
          (by simp) := by
  rw [decomp.M_eq]
  exact eqn8_dpBlock B (decomp.parent B) (fun u _ ↦ decomp.D_one_le_D_zero r u) x

/-- **Equation (9) on global DP table `M` (Section 6, lines 431–439)**:
For every block `B ∈ blocksFinset G` and state `x ≤ 1`, `decomp.M r B x` is evaluated over the
relevant children of cost `< |B|` using the prefix sums `prefixCostSum`. -/
theorem M_eqn9 (r : ℕ) {B : Finset V} (hB : B ∈ blocksFinset G) {x : ℕ} (hx : x ≤ 1) :
    (decomp.M r B x : ℤ) =
      (∑ u ∈ B.erase (decomp.parent B), (decomp.D r u 0 : ℤ)) +
        ((Finset.range ((relevantChildren B (decomp.parent B)
          (fun u ↦ decomp.D r u 0 - decomp.D r u 1)).card + 1)).image
          (fun j ↦ ((j + x).choose 2 : ℤ) -
            (prefixCostSum B (decomp.parent B)
              (fun u ↦ decomp.D r u 0 - decomp.D r u 1) j : ℤ))).max' (by simp) := by
  rw [decomp.M_eq]
  exact eqn9_dpBlock (fun u _ ↦ decomp.D_one_le_D_zero r u) (decomp.parent_mem B hB) hx

/-- **Section 6 Bucket-Grouped Optimal Child Recovery (lines 441, 456–461)**:
For every block `B ∈ blocksFinset G` and state `x ≤ 1`, there exists an index `0 ≤ j ≤ h`
maximizing Equation (9) such that taking the first `j` vertices from the `|B|` cost groups
attains `decomp.M r B x`. -/
theorem exists_bucketTake_eq_M (r : ℕ) {B : Finset V} (hB : B ∈ blocksFinset G)
    {x : ℕ} (hx : x ≤ 1) :
    let c := fun u ↦ decomp.D r u 0 - decomp.D r u 1
    ∃ j ≤ (relevantChildren B (decomp.parent B) c).card,
      let A := ((bucketSortedRelevantChildren B (decomp.parent B) c).take j).toFinset
      A ⊆ B.erase (decomp.parent B) ∧
      blockChoiceValue B (decomp.parent B) (fun u ↦ decomp.D r u 0)
        (fun u ↦ decomp.D r u 1) x A = decomp.M r B x := by
  let c := fun u ↦ decomp.D r u 0 - decomp.D r u 1
  let h := (relevantChildren B (decomp.parent B) c).card
  let f : ℕ → ℤ := fun j ↦ ((j + x).choose 2 : ℤ) - (prefixCostSum B (decomp.parent B) c j : ℤ)
  have hne : ((Finset.range (h + 1)).image f).Nonempty := by simp
  rcases Finset.mem_image.mp (Finset.max'_mem _ hne) with ⟨j, hj_mem, hj_eq⟩
  have hj_le : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
  have hmax : ∀ j' ≤ h, f j' ≤ f j := fun j' hj' ↦ by
    rw [hj_eq]
    exact Finset.le_max' _ _
      (Finset.mem_image_of_mem f (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')))
  obtain ⟨hsub, heq⟩ := blockChoiceValue_bucketTake_eq_dpBlock
    (fun u _ ↦ decomp.D_one_le_D_zero r u) (decomp.parent_mem B hB) hx hj_le hmax
  exact ⟨j, hj_le, hsub, heq⟩

end RootedBlockDecomposition

/-! ### 2. Per-Component Optimality in Proposition 2 (`\label{dp_prop}`, Section 5, l. 359–363) -/

/-- The vertices of the connected component of `G` containing `r₀`. -/
noncomputable def componentVerts [Fintype V] (G : SimpleGraph V) (r₀ : V) : Finset V := by
  classical exact Finset.univ.filter (fun v ↦ G.Reachable r₀ v)

@[simp]
theorem mem_componentVerts_iff [Fintype V] {G : SimpleGraph V} {r₀ v : V} :
    v ∈ componentVerts G r₀ ↔ G.Reachable r₀ v := by
  classical simp [componentVerts]

/-- The blocks of `G` contained in the connected component of `r₀`. -/
noncomputable def componentBlocks [Fintype V] (G : SimpleGraph V) (r₀ : V) : Finset (Finset V) := by
  classical exact (blocksFinset G).filter (fun B ↦ ∀ v ∈ B, G.Reachable r₀ v)

@[simp]
theorem mem_componentBlocks_iff [Fintype V] {G : SimpleGraph V} {r₀ : V} {B : Finset V} :
    B ∈ componentBlocks G r₀ ↔ B ∈ blocksFinset G ∧ ∀ v ∈ B, G.Reachable r₀ v := by
  classical simp [componentBlocks]

/-- In a block `B ∈ blocksFinset G`, if one vertex `v ∈ B` is reachable from `r₀`, then every
vertex of `B` is reachable from `r₀`. -/
private theorem mem_componentBlocks_of_mem_of_reachable [Fintype V] {G : SimpleGraph V}
    {r₀ v : V} {B : Finset V} (hB : B ∈ blocksFinset G) (hvB : v ∈ B) (hreach : G.Reachable r₀ v) :
    B ∈ componentBlocks G r₀ := by
  rw [mem_componentBlocks_iff]
  refine ⟨hB, fun w hwB ↦ hreach.trans ?_⟩
  have hconn := (mem_blocksFinset_iff.mp hB).connected
  exact (hconn.preconnected ⟨v, hvB⟩ ⟨w, hwB⟩).map (Embedding.induce (B : Set V)).toHom

/-- For `decomp = canonicalRootedBlockDecomposition G` and a component root `r₀ ∈ decomp.roots`,
the unique root in `componentVerts G r₀` is `r₀`. -/
private theorem mem_roots_and_componentVerts_iff [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {r₀ v : V}
    (hr₀ : r₀ ∈ (canonicalRootedBlockDecomposition G).roots) :
    v ∈ (canonicalRootedBlockDecomposition G).roots ∧ v ∈ componentVerts G r₀ ↔ v = r₀ := by
  have hr₀_eq : r₀ = nodeRoot G (.inl r₀) :=
    mem_roots_canonicalRootedBlockDecomposition_iff.mp hr₀
  constructor
  · rintro ⟨hv_root, hv_comp⟩
    have hv_eq : v = nodeRoot G (.inl v) :=
      mem_roots_canonicalRootedBlockDecomposition_iff.mp hv_root
    have hcomp : blockVertexComponent G (.inl r₀) = blockVertexComponent G (.inl v) :=
      ConnectedComponent.sound (mem_componentVerts_iff.mp hv_comp)
    have hnr : nodeRoot G (.inl r₀) = nodeRoot G (.inl v) :=
      nodeRoot_eq_of_blockVertexComponent_eq hcomp
    exact hv_eq.trans (hnr.symm.trans hr₀_eq.symm)
  · rintro rfl
    exact ⟨hr₀, mem_componentVerts_iff.mpr Reachable.rfl⟩

/-- The child-block sets of vertices in `componentVerts G r₀` partition `componentBlocks G r₀`. -/
private theorem sum_componentBlocks_eq_sum_childBlocks [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (r₀ : V) (f : Finset V → ℕ) :
    (∑ B ∈ componentBlocks G r₀, f B) =
      ∑ v ∈ componentVerts G r₀,
        ∑ B ∈ (canonicalRootedBlockDecomposition G).childBlocks v, f B := by
  let decomp := canonicalRootedBlockDecomposition G
  have hbi : (componentVerts G r₀).biUnion decomp.childBlocks = componentBlocks G r₀ := by
    ext B
    simp only [Finset.mem_biUnion, decomp.mem_childBlocks_iff, mem_componentVerts_iff,
      mem_componentBlocks_iff]
    constructor
    · rintro ⟨v, hv, hB, hp⟩
      have hmem := mem_componentBlocks_of_mem_of_reachable hB (hp ▸ decomp.parent_mem B hB) hv
      exact (mem_componentBlocks_iff.mp hmem)
    · rintro ⟨hB, hall⟩
      exact ⟨decomp.parent B, hall _ (decomp.parent_mem B hB), hB, rfl⟩
  rw [← hbi, Finset.sum_biUnion]
  intro u _ v _ huv
  refine Finset.disjoint_left.mpr fun B hBu hBv ↦ huv ?_
  rw [← (decomp.mem_childBlocks_iff.mp hBu).2, (decomp.mem_childBlocks_iff.mp hBv).2]

/-- The child-vertex sets `B.erase (decomp.parent B)` for `B ∈ componentBlocks G r₀` partition
`(componentVerts G r₀).erase r₀`. -/
private theorem sum_componentVerts_erase_eq_sum_componentBlocks [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {r₀ : V}
    (hr₀ : r₀ ∈ (canonicalRootedBlockDecomposition G).roots) (g : V → ℕ) :
    (∑ u ∈ (componentVerts G r₀).erase r₀, g u) =
      ∑ B ∈ componentBlocks G r₀,
        ∑ u ∈ B.erase ((canonicalRootedBlockDecomposition G).parent B), g u := by
  let decomp := canonicalRootedBlockDecomposition G
  have hbi : (componentBlocks G r₀).biUnion (fun B ↦ B.erase (decomp.parent B)) =
      (componentVerts G r₀).erase r₀ := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_erase, mem_componentBlocks_iff,
      mem_componentVerts_iff]
    constructor
    · rintro ⟨B, ⟨hB, hall⟩, hu⟩
      have hune : u ≠ r₀ := fun h ↦
        decomp.root_not_mem_erase_parent r₀ hr₀ B hB (h ▸ Finset.mem_erase.mpr hu)
      exact ⟨hune, hall u hu.2⟩
    · rintro ⟨hune, hreach⟩
      have hnr : u ∉ decomp.roots := fun hroot ↦
        hune ((mem_roots_and_componentVerts_iff hr₀).mp
          ⟨hroot, mem_componentVerts_iff.mpr hreach⟩)
      have hPB_mem : decomp.parentBlock u ∈ blocksFinset G := decomp.parentBlock_mem u hnr
      have hu_erase := decomp.mem_erase_parent_parentBlock u hnr
      have hPB_comp := mem_componentBlocks_of_mem_of_reachable hPB_mem
        (Finset.mem_of_mem_erase hu_erase) hreach
      exact ⟨decomp.parentBlock u, mem_componentBlocks_iff.mp hPB_comp,
        Finset.mem_erase.mp hu_erase⟩
  rw [← hbi, Finset.sum_biUnion]
  intro B₁ hB₁ B₂ hB₂ hne
  refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
  rw [← decomp.parentBlock_eq_of_mem_erase_parent (mem_componentBlocks_iff.mp hB₁).1 hu₁,
    decomp.parentBlock_eq_of_mem_erase_parent (mem_componentBlocks_iff.mp hB₂).1 hu₂]

/-- For every $r$-selection `S` and every component root `r₀` of
`canonicalRootedBlockDecomposition G`, the number of kept edges in the component of `r₀` is at
most `D r r₀ 0` (Proposition 2, line 359). -/
theorem componentSelectionEdges_le_D [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {r : ℕ} {S : Finset V → Finset V} (hS : IsRSelection r G S)
    {r₀ : V} (hr₀ : r₀ ∈ (canonicalRootedBlockDecomposition G).roots) :
    (∑ B ∈ componentBlocks G r₀, (S B).card.choose 2) ≤
      (canonicalRootedBlockDecomposition G).D r r₀ 0 := by
  let decomp := canonicalRootedBlockDecomposition G
  have hr₀' : r₀ ∈ decomp.roots := hr₀
  have h1 : (∑ B ∈ componentBlocks G r₀, (S B).card.choose 2) +
      (∑ u ∈ (componentVerts G r₀).erase r₀, decomp.D r u (decomp.vertexState S u)) ≤
      ∑ B ∈ componentBlocks G r₀, decomp.M r B (decomp.blockState S B) := by
    rw [sum_componentVerts_erase_eq_sum_componentBlocks hr₀, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun B hB ↦
      decomp.choose_add_sum_erase_D_le_M r (mem_componentBlocks_iff.mp hB).1
        (hS.1 B (mem_componentBlocks_iff.mp hB).1)
  have h2 : (∑ B ∈ componentBlocks G r₀, decomp.M r B (decomp.blockState S B)) ≤
      ∑ v ∈ componentVerts G r₀, decomp.D r v (decomp.vertexState S v) := by
    rw [sum_componentBlocks_eq_sum_childBlocks]
    exact Finset.sum_le_sum fun v _ ↦ decomp.sum_childBlocks_M_le_D hS v
  have hr₀_mem : r₀ ∈ componentVerts G r₀ := mem_componentVerts_iff.mpr Reachable.rfl
  have h3 : (∑ v ∈ componentVerts G r₀, decomp.D r v (decomp.vertexState S v)) =
      decomp.D r r₀ 0 +
        ∑ u ∈ (componentVerts G r₀).erase r₀, decomp.D r u (decomp.vertexState S u) := by
    rw [← Finset.add_sum_erase _ _ hr₀_mem, decomp.vertexState_of_mem_roots S hr₀']
  change _ ≤ decomp.D r r₀ 0
  omega

/-- The top-down recovered selection achieves `D r r₀ 0` kept edges in the component of each root
`r₀` (Proposition 2, lines 359–366). -/
theorem componentSelectionEdges_recoveredSelection [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    {r₀ : V} (hr₀ : r₀ ∈ (canonicalRootedBlockDecomposition G).roots) :
    (∑ B ∈ componentBlocks G r₀,
      ((canonicalRootedBlockDecomposition G).recoveredSelection r B).card.choose 2) =
      (canonicalRootedBlockDecomposition G).D r r₀ 0 := by
  let decomp := canonicalRootedBlockDecomposition G
  have hS : IsRSelection r G (decomp.recoveredSelection r) :=
    decomp.isRSelection_recoveredSelection hr
  have hpart : (blocksFinset G) = decomp.roots.biUnion (componentBlocks G) := by
    ext B
    simp only [Finset.mem_biUnion, mem_componentBlocks_iff]
    constructor
    · intro hB
      let r' := nodeRoot G (.inl (decomp.parent B))
      have hr'_root : r' ∈ decomp.roots :=
        mem_roots_canonicalRootedBlockDecomposition_iff.mpr
          (nodeRoot_inl_nodeRoot G (.inl (decomp.parent B))).symm
      have hreach : G.Reachable r' (decomp.parent B) := by
        exact (ConnectedComponent.exact (connectedComponentMk_nodeRoot G (.inl (decomp.parent B))))
      exact ⟨r', hr'_root,
        mem_componentBlocks_iff.mp
          (mem_componentBlocks_of_mem_of_reachable hB (decomp.parent_mem B hB) hreach)⟩
    · rintro ⟨_, _, hB, _⟩; exact hB
  have hdisj : Set.PairwiseDisjoint (decomp.roots : Set V) (componentBlocks G) := by
    intro r₁ hr₁ r₂ hr₂ hne
    refine Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ hne ?_
    have hB := (mem_componentBlocks_iff.mp hB₁).1
    have hp := decomp.parent_mem B hB
    have hreach : G.Reachable r₁ r₂ :=
      ((mem_componentBlocks_iff.mp hB₁).2 _ hp).trans
        ((mem_componentBlocks_iff.mp hB₂).2 _ hp).symm
    exact ((mem_roots_and_componentVerts_iff hr₁).mp
      ⟨hr₂, mem_componentVerts_iff.mpr hreach⟩).symm
  have hsum_eq :
      ∑ r₁ ∈ decomp.roots,
        ∑ B ∈ componentBlocks G r₁, (decomp.recoveredSelection r B).card.choose 2 =
      ∑ r₁ ∈ decomp.roots, decomp.D r r₁ 0 := by
    rw [← Finset.sum_biUnion hdisj, ← hpart]
    exact decomp.selectionEdges_recoveredSelection r
  have hle : ∀ r₁ ∈ decomp.roots,
      (∑ B ∈ componentBlocks G r₁, (decomp.recoveredSelection r B).card.choose 2) ≤
        decomp.D r r₁ 0 :=
    fun r₁ hr₁ ↦ componentSelectionEdges_le_D hS hr₁
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq r₀ hr₀

/-- **Proposition 2 (Per-Component Optimality, Section 5, lines 358–360)**:
For each connected component of `G` with root `r₀` in `canonicalRootedBlockDecomposition G`,
`D r r₀ 0` equals the maximum number of edges that can be kept in that component by an
$r$-selection ($r \ge 1$). -/
theorem prop2_dp_component_optR [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    {r₀ : V} (hr₀ : r₀ ∈ (canonicalRootedBlockDecomposition G).roots) :
    (canonicalRootedBlockDecomposition G).D r r₀ 0 =
      sSup {k : ℕ | ∃ S : Finset V → Finset V, IsRSelection r G S ∧
        (∑ B ∈ componentBlocks G r₀, (S B).card.choose 2) = k} := by
  let decomp := canonicalRootedBlockDecomposition G
  apply le_antisymm
  · rw [← componentSelectionEdges_recoveredSelection hr hr₀]
    refine le_csSup ⟨decomp.D r r₀ 0, ?_⟩
      ⟨decomp.recoveredSelection r, decomp.isRSelection_recoveredSelection hr, rfl⟩
    rintro k ⟨S, hS, rfl⟩
    exact componentSelectionEdges_le_D hS hr₀
  · refine csSup_le ⟨0, fun _ ↦ ∅, isRSelection_empty r G, by simp⟩ ?_
    rintro k ⟨S, hS, rfl⟩
    exact componentSelectionEdges_le_D hS hr₀

/-- **Proposition 2 (Per-Component Optimality, claw-free case `r = 2`, lines 358–360)**. -/
theorem prop2_dp_component_opt [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V}
    {r₀ : V} (hr₀ : r₀ ∈ (canonicalRootedBlockDecomposition G).roots) :
    (canonicalRootedBlockDecomposition G).D 2 r₀ 0 =
      sSup {k : ℕ | ∃ S : Finset V → Finset V, IsSelection G S ∧
        (∑ B ∈ componentBlocks G r₀, (S B).card.choose 2) = k} :=
  prop2_dp_component_optR (by decide) hr₀

/-! ### 3. Unconditional Empty-or-Nonempty Forms of Theorem 1 and Theorem 2 -/

/-- **Theorem 1 (Unconditional Form Without `[Nonempty V]`, lines 75–81)**:
For every finite block graph `G` (empty or nonempty),
$$\CFD(G) = \LGD(G) = \LFD(G) = \CDFD(G),$$
and there exist an optimal edge deletion set `D ⊆ E(G)` of size $\CFD(G)$ and a forest `R` on a
vertex type `W : Type u` with `|W| ≤ 3|V|` and `|E(R)| = |V|` such that $G - D \cong L(R)$. -/
theorem theorem1_main_unconditional [Fintype V] {G : SimpleGraph V} (hG : G.IsBlockGraph) :
    cfd G = lgd G ∧ lgd G = lfd G ∧ cdfd G = cfd G ∧
    ∃ (D : Finset (Sym2 V)) (W : Type u) (R : SimpleGraph W),
      (D : Set (Sym2 V)) ⊆ G.edgeSet ∧
      D.card = cfd G ∧
      R.IsAcyclic ∧
      Nat.card W ≤ 3 * Fintype.card V ∧
      R.edgeSet.ncard = Fintype.card V ∧
      Nonempty ((G \ SimpleGraph.fromEdgeSet (D : Set (Sym2 V))) ≃g R.lineGraph) := by
  classical
  have hsame := prop1_same_ineq hG
  have hdiam := cor1_diamond hG
  obtain ⟨S, hS, hS_eq⟩ := exists_isSelection_selectionEdges_eq_opt G
  let D : Finset (Sym2 V) := G.edgeFinset \ (selectionGraph G S).edgeFinset
  have ⟨hsdiff_eq, hsdiff_card⟩ := sdiff_fromEdgeSet_sdiff_edgeFinset (selectionGraph_le hG hS.1)
  have hDsub : (D : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦ by
    rw [Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at he
    exact he.1
  have hDcard : D.card = cfd G := by
    rw [hsdiff_card, card_edgeFinset_selectionGraph hS.1, hS_eq, hsame.1]
  refine ⟨hsame.2.2.2.1, hsame.2.2.2.2, hdiam.1,
    D, RootVertex G S, rootForest G S, hDsub, hDcard, rootForest_isAcyclic hS,
    card_rootVertex_le hS, ncard_edgeSet_rootForest hS, ⟨?_⟩⟩
  rw [hsdiff_eq]
  exact selectionGraphIsoLineGraphRootForest hS

/-- **Theorem 2 (Unconditional Form Without `[Nonempty V]`, lines 491–493)**:
For every fixed $r \ge 1$ and every finite block graph `G` (empty or nonempty),
$\mathrm{SFD}_r(G) = |E(G)| - \OPT_r(G)$ and there exists an optimal edge deletion set
`D ⊆ E(G)` of size $\mathrm{SFD}_r(G)$ such that $G - D$ is $K_{1,r+1}$-free. -/
theorem theorem2_stars_unconditional [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsBlockGraph) :
    sfd r G = G.edgeFinset.card - optR r G ∧
    ∃ D : Finset (Sym2 V),
      (D : Set (Sym2 V)) ⊆ G.edgeSet ∧
      D.card = sfd r G ∧
      IsStarFree r (G \ SimpleGraph.fromEdgeSet (D : Set (Sym2 V))) := by
  classical
  have hsfd := sfd_eq_card_edgeFinset_sub_optR (r := r) hG
  obtain ⟨S, hS, hS_eq⟩ := exists_isRSelection_selectionEdges_eq_optR r G
  let D : Finset (Sym2 V) := G.edgeFinset \ (selectionGraph G S).edgeFinset
  have ⟨hsdiff_eq, hsdiff_card⟩ := sdiff_fromEdgeSet_sdiff_edgeFinset (selectionGraph_le hG hS.1)
  have hDsub : (D : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦ by
    rw [Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at he
    exact he.1
  have hDcard : D.card = sfd r G := by
    rw [hsdiff_card, card_edgeFinset_selectionGraph hS.1, hS_eq, hsfd]
  refine ⟨hsfd, D, hDsub, hDcard, ?_⟩
  rw [hsdiff_eq]
  exact isStarFree_selectionGraph hS

end Papers.arxiv_2610_20510
