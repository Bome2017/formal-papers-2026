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

public import Papers.arxiv_2610_20510.BlockVertexForest
public import Papers.arxiv_2610_20510.CompletionAndSelection
public import Papers.arxiv_2610_20510.DynamicProgramming

/-!
# Global Tree Dynamic Programming, Top-Down Reconstruction, and Main Theorems

Formalizes the global rooted block-vertex forest dynamic program and top-down selection
reconstruction (Section 5, Proposition 2 `\label{dp_prop}`; Section 6, lines 443–473), the
canonical rooting of the block-vertex forest $T(G)$ for every finite graph `G`, the
claw-free / line-graph / forest-line-graph headline equivalence and reconstruction theorem
(Section 1.1, Theorem 1 `\label{main}`), and the $K_{1,r+1}$-free star edge-deletion theorem
(Section 8, Theorem 2 `\label{thm:stars}`) from:

- Rajat Adak, *"Claw-Free and Line Graph Edge Deletion on Block Graphs"*, `arXiv:2610.20510v1`.
-/

@[expose] public section

namespace Papers.arxiv_2610_20510

open SimpleGraph Set Finset
open scoped BigOperators

universe u

variable {V : Type u}

/-! ### 1. Proposition 2 (`\label{dp_prop}`, Section 5): Global Tree Induction & Recovery -/

/-- A rooted block-vertex forest decomposition of a finite simple graph `G` (Section 5, lines
313–317): each component of $T(G)$ is rooted at a vertex node `r₀ ∈ roots`, each block
`B ∈ blocksFinset G` has a parent vertex `parent B ∈ B`, each non-root vertex `v ∉ roots` belongs
to a unique parent block `parentBlock v ∈ blocksFinset G` as a child, no root is a child of any
block, and `height : V → ℕ` strictly increases from child vertices to `parent B`. -/
structure RootedBlockDecomposition [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  /-- The set of chosen component root vertices of the block-vertex forest $T(G)$. -/
  roots : Finset V
  /-- The parent vertex $p \in B$ of each block $B \in \mathcal{B}(G)$. -/
  parent : Finset V → V
  /-- The parent block $B \in \mathcal{B}(G)$ of each non-root vertex $v \notin \text{roots}$. -/
  parentBlock : V → Finset V
  /-- Bottom-up height ranking of vertices, strictly increasing from child vertices to parent. -/
  height : V → ℕ
  /-- The parent vertex of every block $B \in \mathcal{B}(G)$ belongs to $B$. -/
  parent_mem : ∀ B ∈ blocksFinset G, parent B ∈ B
  /-- No component root vertex is a child vertex of any block. -/
  root_not_mem_erase_parent : ∀ r₀ ∈ roots, ∀ B ∈ blocksFinset G, r₀ ∉ B.erase (parent B)
  /-- Every non-root vertex has a parent block in $\mathcal{B}(G)$. -/
  parentBlock_mem : ∀ v : V, v ∉ roots → parentBlock v ∈ blocksFinset G
  /-- Every non-root vertex is a child vertex of its parent block. -/
  mem_erase_parent_parentBlock :
    ∀ v : V, v ∉ roots → v ∈ (parentBlock v).erase (parent (parentBlock v))
  /-- The parent block of a child vertex $v \in B \setminus \{p\}$ is uniquely $B$. -/
  parentBlock_eq_of_mem_erase_parent :
    ∀ {v : V} {B : Finset V}, B ∈ blocksFinset G → v ∈ B.erase (parent B) → parentBlock v = B
  /-- Child vertices of a block have strictly smaller bottom-up height than the block's parent. -/
  height_lt_parent :
    ∀ B ∈ blocksFinset G, ∀ u ∈ B.erase (parent B), height u < height (parent B)

namespace RootedBlockDecomposition

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} (decomp : RootedBlockDecomposition G)

/-- The set $\ch(v)$ of child blocks of vertex `v` in the rooted block-vertex forest (l. 331). -/
noncomputable def childBlocks (v : V) : Finset (Finset V) :=
  (blocksFinset G).filter (fun B ↦ decomp.parent B = v)

@[simp] theorem mem_childBlocks_iff {v : V} {B : Finset V} :
    B ∈ decomp.childBlocks v ↔ B ∈ blocksFinset G ∧ decomp.parent B = v := by simp [childBlocks]

/-- Step-indexed bottom-up evaluation of the vertex DP table $D_v(x)$. -/
noncomputable def DAux (r : ℕ) : ℕ → V → ℕ → ℕ
  | 0, _, _ => 0
  | h + 1, v, x =>
    let M₀ := fun B ↦ dpBlock B (decomp.parent B) (fun u ↦ DAux r h u 0) (fun u ↦ DAux r h u 1) 0
    let M₁ := fun B ↦ dpBlock B (decomp.parent B) (fun u ↦ DAux r h u 0) (fun u ↦ DAux r h u 1) 1
    dpVertexR r (decomp.childBlocks v) M₀ M₁ x

/-- Stabilization of `DAux` once the step bound exceeds `decomp.height v`. -/
theorem DAux_eq_of_height_lt (r : ℕ) : ∀ {h₁ h₂ : ℕ} {v : V} (x : ℕ),
      decomp.height v < h₁ → decomp.height v < h₂ →
      decomp.DAux r h₁ v x = decomp.DAux r h₂ v x := by
  intro h₁; induction h₁ with
  | zero => intro _ _ _ h1 _; exact absurd h1 (Nat.not_lt_zero _)
  | succ h₁ ih =>
    intro h₂ v x h1 h2; cases h₂ with
    | zero => exact absurd h2 (Nat.not_lt_zero _)
    | succ h₂ =>
      simp only [DAux]
      have hB_eq : ∀ B ∈ decomp.childBlocks v, ∀ y,
          dpBlock B (decomp.parent B) (fun u ↦ decomp.DAux r h₁ u 0)
            (fun u ↦ decomp.DAux r h₁ u 1) y =
          dpBlock B (decomp.parent B) (fun u ↦ decomp.DAux r h₂ u 0)
            (fun u ↦ decomp.DAux r h₂ u 1) y := fun B hB y ↦ by
        rcases decomp.mem_childBlocks_iff.mp hB with ⟨hBmem, hBp⟩
        refine dpBlock_congr B (decomp.parent B) (fun u hu ↦ ?_) (fun u hu ↦ ?_) y <;>
          { have := hBp ▸ decomp.height_lt_parent B hBmem u hu; exact ih _ (by omega) (by omega) }
      exact dpVertexR_congr r (decomp.childBlocks v) (fun B hB ↦ hB_eq B hB 0)
        (fun B hB ↦ hB_eq B hB 1) x

/-- Bottom-up vertex DP table $D_v(x)$ for $r$-selections (Section 5, Eq. (5); Section 8). -/
noncomputable def D (r : ℕ) (v : V) (x : ℕ) : ℕ := decomp.DAux r (decomp.height v + 1) v x

/-- Bottom-up block DP table $M_B(x)$ for $r$-selections (Section 5, Equation (7)). -/
noncomputable def M (r : ℕ) (B : Finset V) (x : ℕ) : ℕ :=
  dpBlock B (decomp.parent B) (fun u ↦ decomp.D r u 0) (fun u ↦ decomp.D r u 1) x

theorem M_eq (r : ℕ) (B : Finset V) (x : ℕ) : decomp.M r B x =
    dpBlock B (decomp.parent B) (fun u ↦ decomp.D r u 0) (fun u ↦ decomp.D r u 1) x := rfl

theorem M_zero_le_M_one (r : ℕ) (B : Finset V) : decomp.M r B 0 ≤ decomp.M r B 1 :=
  dpBlock_zero_le_dpBlock_one B (decomp.parent B) (fun u ↦ decomp.D r u 0) (fun u ↦ decomp.D r u 1)

/-- Defining recurrence for `decomp.D`: $D_v(x)$ equals `dpVertexR` on `decomp.childBlocks v`. -/
theorem D_eq (r : ℕ) (v : V) (x : ℕ) : decomp.D r v x = dpVertexR r (decomp.childBlocks v)
      (fun B ↦ decomp.M r B 0) (fun B ↦ decomp.M r B 1) x := by
  simp only [D, DAux, M]
  have hB_eq : ∀ B ∈ decomp.childBlocks v, ∀ y,
      dpBlock B (decomp.parent B) (fun u ↦ decomp.DAux r (decomp.height v) u 0)
        (fun u ↦ decomp.DAux r (decomp.height v) u 1) y =
      dpBlock B (decomp.parent B) (fun u ↦ decomp.DAux r (decomp.height u + 1) u 0)
        (fun u ↦ decomp.DAux r (decomp.height u + 1) u 1) y := fun B hB y ↦ by
    rcases decomp.mem_childBlocks_iff.mp hB with ⟨hBmem, hBp⟩
    refine dpBlock_congr B (decomp.parent B) (fun u hu ↦ ?_) (fun u hu ↦ ?_) y <;>
      exact decomp.DAux_eq_of_height_lt r _ (hBp ▸ decomp.height_lt_parent B hBmem u hu)
        (Nat.lt_succ_self _)
  exact dpVertexR_congr r (decomp.childBlocks v) (fun B hB ↦ hB_eq B hB 0)
    (fun B hB ↦ hB_eq B hB 1) x

theorem D_one_le_D_zero (r : ℕ) (v : V) : decomp.D r v 1 ≤ decomp.D r v 0 := by
  rw [decomp.D_eq r v 1, decomp.D_eq r v 0]
  exact dpVertexR_anti_state r (decomp.childBlocks v) _ _ (by decide)

/-- The child-block sets `decomp.childBlocks v` partition `blocksFinset G`. -/
theorem sum_blocksFinset_eq_sum_childBlocks (f : Finset V → ℕ) :
    (∑ B ∈ blocksFinset G, f B) = ∑ v : V, ∑ B ∈ decomp.childBlocks v, f B := by
  have hbi : Finset.univ.biUnion decomp.childBlocks = blocksFinset G := by
    ext B; simp [mem_childBlocks_iff]
  rw [← hbi, Finset.sum_biUnion]
  intro u _ v _ huv; refine Finset.disjoint_left.mpr fun B hBu hBv ↦ huv ?_
  rw [← (decomp.mem_childBlocks_iff.mp hBu).2, (decomp.mem_childBlocks_iff.mp hBv).2]

/-- The child-vertex sets `B.erase (decomp.parent B)` partition `Finset.univ \ decomp.roots`. -/
theorem sum_nonroots_eq_sum_blocksFinset_erase (g : V → ℕ) :
    (∑ u ∈ Finset.univ \ decomp.roots, g u) =
      ∑ B ∈ blocksFinset G, ∑ u ∈ B.erase (decomp.parent B), g u := by
  have hbi : (blocksFinset G).biUnion (fun B ↦ B.erase (decomp.parent B)) =
      Finset.univ \ decomp.roots := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun ⟨B, hB, hu⟩ hr ↦ decomp.root_not_mem_erase_parent u hr B hB hu,
      fun hnr ↦ ⟨decomp.parentBlock u, decomp.parentBlock_mem u hnr,
        decomp.mem_erase_parent_parentBlock u hnr⟩⟩
  rw [← hbi, Finset.sum_biUnion]
  intro B₁ hB₁ B₂ hB₂ hne; refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
  rw [← decomp.parentBlock_eq_of_mem_erase_parent hB₁ hu₁,
    decomp.parentBlock_eq_of_mem_erase_parent hB₂ hu₂]

/-- Induced state of vertex `v` in its parent block under `S`. -/
def vertexState (S : Finset V → Finset V) (v : V) : ℕ :=
  if v ∉ decomp.roots ∧ v ∈ S (decomp.parentBlock v) then 1 else 0

@[simp]
theorem vertexState_of_mem_roots (S : Finset V → Finset V) {r₀ : V} (hr₀ : r₀ ∈ decomp.roots) :
    decomp.vertexState S r₀ = 0 := by
  simp [vertexState, hr₀]

/-- Induced state of block `B` at its parent vertex under `S`. -/
def blockState (S : Finset V → Finset V) (B : Finset V) : ℕ :=
  if decomp.parent B ∈ S B then 1 else 0

/-- Local vertex DP bound for any $r$-selection `S` at vertex `v`. -/
theorem sum_childBlocks_M_le_D {r : ℕ} {S : Finset V → Finset V} (hS : IsRSelection r G S) (v : V) :
    (∑ B ∈ decomp.childBlocks v, decomp.M r B (decomp.blockState S B)) ≤
      decomp.D r v (decomp.vertexState S v) := by
  let K := (decomp.childBlocks v).filter (fun B ↦ v ∈ S B)
  have hKsub : K ⊆ decomp.childBlocks v := Finset.filter_subset _ _
  have hK_act : K ⊆ activeBlocksOfVertex G S v := fun B hB ↦ by
    rcases Finset.mem_filter.mp hB with ⟨hBch, hvS⟩
    exact mem_activeBlocksOfVertex_iff.mpr ⟨(decomp.mem_childBlocks_iff.mp hBch).1, hvS⟩
  have hKcard : K.card ≤ r - decomp.vertexState S v := by
    by_cases hv : v ∉ decomp.roots ∧ v ∈ S (decomp.parentBlock v)
    · have hstate : decomp.vertexState S v = 1 := by simp [vertexState, hv]
      have hP_act : decomp.parentBlock v ∈ activeBlocksOfVertex G S v :=
        mem_activeBlocksOfVertex_iff.mpr ⟨decomp.parentBlock_mem v hv.1, hv.2⟩
      have hP_not_K : decomp.parentBlock v ∉ K := fun hmem ↦ by
        have hp := (decomp.mem_childBlocks_iff.mp (hKsub hmem)).2
        exact (Finset.mem_erase.mp (decomp.mem_erase_parent_parentBlock v hv.1)).1 hp.symm
      have hle := (Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hP_act, hK_act⟩)).trans
        (hS.2 v)
      rw [Finset.card_insert_of_notMem hP_not_K] at hle; omega
    · have hstate : decomp.vertexState S v = 0 := by simp [vertexState, hv]
      have hle := (Finset.card_le_card hK_act).trans (hS.2 v); omega
  have hsum_eq : (∑ B ∈ decomp.childBlocks v, decomp.M r B (decomp.blockState S B)) =
      (∑ B ∈ K, decomp.M r B 1) + (∑ B ∈ decomp.childBlocks v \ K, decomp.M r B 0) := by
    rw [← Finset.sum_sdiff hKsub, add_comm]; congr 1
    · refine Finset.sum_congr rfl fun B hB ↦ ?_
      rcases Finset.mem_filter.mp hB with ⟨hBch, hvS⟩
      simp [blockState, (decomp.mem_childBlocks_iff.mp hBch).2, hvS]
    · refine Finset.sum_congr rfl fun B hB ↦ ?_
      rcases Finset.mem_sdiff.mp hB with ⟨hBch, hnotK⟩
      have hvS : v ∉ S B := fun h ↦ hnotK (Finset.mem_filter.mpr ⟨hBch, h⟩)
      simp [blockState, (decomp.mem_childBlocks_iff.mp hBch).2, hvS]
  rw [hsum_eq, decomp.D_eq]
  exact sum_le_dpVertexR (fun B _ ↦ decomp.M_zero_le_M_one r B) hKsub hKcard

/-- Local block DP bound for any `S` with `S B ⊆ B` at block `B ∈ blocksFinset G`. -/
theorem choose_add_sum_erase_D_le_M (r : ℕ) {S : Finset V → Finset V} {B : Finset V}
    (hB : B ∈ blocksFinset G) (hSB : S B ⊆ B) :
    (S B).card.choose 2 + (∑ u ∈ B.erase (decomp.parent B), decomp.D r u (decomp.vertexState S u)) ≤
      decomp.M r B (decomp.blockState S B) := by
  let p := decomp.parent B; let A := (S B).erase p
  have hAsub : A ⊆ B.erase p := Finset.erase_subset_erase p hSB
  have hcard : A.card + decomp.blockState S B = (S B).card := by
    by_cases hp : p ∈ S B
    · have hst : decomp.blockState S B = 1 := by simp [blockState, p, hp]
      rw [hst]; exact Finset.card_erase_add_one hp
    · have hst : decomp.blockState S B = 0 := by simp [blockState, p, hp]
      rw [hst, add_zero]; exact congrArg Finset.card (Finset.erase_eq_of_notMem hp)
  have hsum_eq : (∑ u ∈ B.erase p, decomp.D r u (decomp.vertexState S u)) =
      (∑ u ∈ A, decomp.D r u 1) + (∑ u ∈ (B.erase p) \ A, decomp.D r u 0) := by
    rw [← Finset.sum_sdiff hAsub, add_comm]; congr 1
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huB := hAsub hu
      have hnr : u ∉ decomp.roots := fun hr ↦ decomp.root_not_mem_erase_parent u hr B hB huB
      simp [vertexState, hnr, decomp.parentBlock_eq_of_mem_erase_parent hB huB,
        Finset.mem_of_mem_erase hu]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rcases Finset.mem_sdiff.mp hu with ⟨huB, huA⟩
      have hnr : u ∉ decomp.roots := fun hr ↦ decomp.root_not_mem_erase_parent u hr B hB huB
      have huS : u ∉ S B := fun h ↦ huA (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huB).1, h⟩)
      simp [vertexState, hnr, decomp.parentBlock_eq_of_mem_erase_parent hB huB, huS]
  have hval : (S B).card.choose 2 + (∑ u ∈ B.erase p, decomp.D r u (decomp.vertexState S u)) =
      blockChoiceValue B p (fun u ↦ decomp.D r u 0) (fun u ↦ decomp.D r u 1)
        (decomp.blockState S B) A := by rw [blockChoiceValue_def, hcard, hsum_eq, add_assoc]
  rw [hval, decomp.M_eq]; exact blockChoiceValue_le_dpBlock _ _ _ hAsub

/-- **Proposition 2 (Upper Bound, Section 5, lines 358–364)**. -/
theorem selectionEdges_le_sum_roots_D {r : ℕ} {S : Finset V → Finset V}
    (hS : IsRSelection r G S) : selectionEdges G S ≤ ∑ r₀ ∈ decomp.roots, decomp.D r r₀ 0 := by
  have h1 : selectionEdges G S +
      ∑ u ∈ Finset.univ \ decomp.roots, decomp.D r u (decomp.vertexState S u) ≤
      ∑ B ∈ blocksFinset G, decomp.M r B (decomp.blockState S B) := by
    rw [selectionEdges_def, decomp.sum_nonroots_eq_sum_blocksFinset_erase, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun B hB ↦ decomp.choose_add_sum_erase_D_le_M r hB (hS.1 B hB)
  have h2 : (∑ B ∈ blocksFinset G, decomp.M r B (decomp.blockState S B)) ≤
      ∑ v : V, decomp.D r v (decomp.vertexState S v) := by
    rw [decomp.sum_blocksFinset_eq_sum_childBlocks]
    exact Finset.sum_le_sum fun v _ ↦ decomp.sum_childBlocks_M_le_D hS v
  have h3 : (∑ v : V, decomp.D r v (decomp.vertexState S v)) =
      (∑ u ∈ Finset.univ \ decomp.roots, decomp.D r u (decomp.vertexState S u)) +
        ∑ r₀ ∈ decomp.roots, decomp.D r r₀ 0 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ decomp.roots)]
    congr 1; refine Finset.sum_congr rfl fun r₀ hr₀ ↦ by simp [vertexState, hr₀]
  omega

/-- An optimal subset of child blocks of `v` in state `x` achieving `decomp.D r v x`. -/
noncomputable def optChildBlocks (r : ℕ) (v : V) (x : ℕ) : Finset (Finset V) :=
  Classical.choose (exists_subset_eq_dpVertexR r x (decomp.childBlocks v)
    (fun B _ ↦ decomp.M_zero_le_M_one r B))

theorem optChildBlocks_spec (r : ℕ) (v : V) (x : ℕ) :
    decomp.optChildBlocks r v x ⊆ decomp.childBlocks v ∧
    (decomp.optChildBlocks r v x).card ≤ r - x ∧
    (∑ B ∈ decomp.optChildBlocks r v x, decomp.M r B 1) +
      (∑ B ∈ decomp.childBlocks v \ decomp.optChildBlocks r v x, decomp.M r B 0) =
      decomp.D r v x := by
  rw [decomp.D_eq]
  exact Classical.choose_spec (exists_subset_eq_dpVertexR r x (decomp.childBlocks v)
    (fun B _ ↦ decomp.M_zero_le_M_one r B))

/-- An optimal subset of child vertices of `B` in state `y` achieving `decomp.M r B y`. -/
noncomputable def optChildVertices (r : ℕ) (B : Finset V) (y : ℕ) : Finset V :=
  Classical.choose (exists_subset_eq_dpBlock B (decomp.parent B)
    (fun u ↦ decomp.D r u 0) (fun u ↦ decomp.D r u 1) y)

theorem optChildVertices_spec (r : ℕ) (B : Finset V) (y : ℕ) :
    decomp.optChildVertices r B y ⊆ B.erase (decomp.parent B) ∧
    blockChoiceValue B (decomp.parent B) (fun u ↦ decomp.D r u 0) (fun u ↦ decomp.D r u 1)
      y (decomp.optChildVertices r B y) = decomp.M r B y :=
  Classical.choose_spec (exists_subset_eq_dpBlock B (decomp.parent B)
    (fun u ↦ decomp.D r u 0) (fun u ↦ decomp.D r u 1) y)

/-- Maximum vertex height across `G`. -/
noncomputable def maxHeight : ℕ := Finset.univ.sup decomp.height

theorem height_le_maxHeight (v : V) : decomp.height v ≤ decomp.maxHeight :=
  Finset.le_sup (f := decomp.height) (Finset.mem_univ v)

/-- Step-indexed top-down evaluation of the optimal state of each vertex `v` (lines 452–463). -/
noncomputable def topDownStateAux (r : ℕ) : ℕ → V → ℕ
  | 0, _ => 0
  | h + 1, v =>
    if v ∈ decomp.roots then 0
    else let B := decomp.parentBlock v; let p := decomp.parent B
      let y := if B ∈ decomp.optChildBlocks r p (topDownStateAux r h p) then 1 else 0
      if v ∈ decomp.optChildVertices r B y then 1 else 0

/-- Stabilization of `topDownStateAux` above `decomp.maxHeight - decomp.height v`. -/
theorem topDownStateAux_eq_of_lt (r : ℕ) : ∀ {h₁ h₂ : ℕ} {v : V},
      decomp.maxHeight - decomp.height v < h₁ → decomp.maxHeight - decomp.height v < h₂ →
      decomp.topDownStateAux r h₁ v = decomp.topDownStateAux r h₂ v := by
  intro h₁; induction h₁ with
  | zero => intro _ _ h1 _; exact absurd h1 (Nat.not_lt_zero _)
  | succ h₁ ih =>
    intro h₂ v h1 h2; cases h₂ with
    | zero => exact absurd h2 (Nat.not_lt_zero _)
    | succ h₂ =>
      simp only [topDownStateAux]
      by_cases hv : v ∈ decomp.roots
      · simp [hv]
      · simp only [hv, ↓reduceIte]
        have hlt := decomp.height_lt_parent (decomp.parentBlock v)
          (decomp.parentBlock_mem v hv) v (decomp.mem_erase_parent_parentBlock v hv)
        have hle := decomp.height_le_maxHeight (decomp.parent (decomp.parentBlock v))
        rw [@ih h₂ (decomp.parent (decomp.parentBlock v)) (by omega) (by omega)]

/-- Top-down recovered state $x^*(v) \in \{0, 1\}$ of a vertex `v` (Section 6, lines 454–463). -/
noncomputable def topDownVertexState (r : ℕ) (v : V) : ℕ :=
  decomp.topDownStateAux r (decomp.maxHeight - decomp.height v + 1) v

/-- The top-down recovered state $y^*(B) \in \{0, 1\}$ of a block `B` (Section 6, lines 454–456). -/
noncomputable def topDownBlockState (r : ℕ) (B : Finset V) : ℕ :=
  if B ∈ decomp.optChildBlocks r (decomp.parent B)
      (decomp.topDownVertexState r (decomp.parent B)) then 1 else 0

theorem topDownVertexState_of_mem_roots (r : ℕ) {r₀ : V} (hr₀ : r₀ ∈ decomp.roots) :
    decomp.topDownVertexState r r₀ = 0 := by simp [topDownVertexState, topDownStateAux, hr₀]

theorem topDownVertexState_of_not_mem_roots (r : ℕ) {v : V} (hv : v ∉ decomp.roots) :
    decomp.topDownVertexState r v =
      if v ∈ decomp.optChildVertices r (decomp.parentBlock v)
          (decomp.topDownBlockState r (decomp.parentBlock v)) then 1 else 0 := by
  conv_lhs => unfold topDownVertexState; rw [topDownStateAux]
  simp only [hv, ↓reduceIte, topDownBlockState]
  have hlt := decomp.height_lt_parent (decomp.parentBlock v)
    (decomp.parentBlock_mem v hv) v (decomp.mem_erase_parent_parentBlock v hv)
  have hle := decomp.height_le_maxHeight (decomp.parent (decomp.parentBlock v))
  have h1' : decomp.maxHeight - decomp.height (decomp.parent (decomp.parentBlock v)) <
      decomp.maxHeight - decomp.height v := by omega
  rw [decomp.topDownStateAux_eq_of_lt r h1' (Nat.lt_succ_self _)]; rfl

/-- The top-down recovered optimal selection $S_B$ for each block `B`
(Section 5, Proposition 2, line 365; Section 6, lines 456–461). -/
noncomputable def recoveredSelection (r : ℕ) (B : Finset V) : Finset V :=
  if B ∈ blocksFinset G then
    if decomp.topDownBlockState r B = 1 then
      insert (decomp.parent B) (decomp.optChildVertices r B (decomp.topDownBlockState r B))
    else decomp.optChildVertices r B (decomp.topDownBlockState r B)
  else ∅

/-- The top-down recovered selection `decomp.recoveredSelection r` is a valid $r$-selection for
every $r \ge 1$ (Proposition 2, lines 365–366; Section 8, line 488). -/
theorem isRSelection_recoveredSelection {r : ℕ} (hr : 1 ≤ r) :
    IsRSelection r G (decomp.recoveredSelection r) := by
  refine ⟨fun B hB ↦ ?_, fun v ↦ ?_⟩
  · have hsub : decomp.optChildVertices r B (decomp.topDownBlockState r B) ⊆ B :=
      (decomp.optChildVertices_spec r B _).1.trans (Finset.erase_subset _ B)
    simp only [recoveredSelection, hB, ↓reduceIte]; split_ifs
    · exact Finset.insert_subset_iff.mpr ⟨decomp.parent_mem B hB, hsub⟩
    · exact hsub
  · have hsub : activeBlocksOfVertex G (decomp.recoveredSelection r) v ⊆
        decomp.optChildBlocks r v (decomp.topDownVertexState r v) ∪
          (if decomp.topDownVertexState r v = 1 then {decomp.parentBlock v} else ∅) := by
      intro B hB
      rcases mem_activeBlocksOfVertex_iff.mp hB with ⟨hBmem, hvS⟩
      simp only [recoveredSelection, hBmem, ↓reduceIte] at hvS; rw [Finset.mem_union]
      by_cases hp : decomp.parent B = v
      · left
        have hnot : decomp.parent B ∉ decomp.optChildVertices r B (decomp.topDownBlockState r B) :=
          fun h ↦ (Finset.mem_erase.mp ((decomp.optChildVertices_spec r B _).1 h)).1 rfl
        have hy1 : decomp.topDownBlockState r B = 1 := by
          by_contra hy; simp only [hy, ↓reduceIte, ← hp] at hvS; exact hnot hvS
        have hmem : B ∈ decomp.optChildBlocks r (decomp.parent B)
            (decomp.topDownVertexState r (decomp.parent B)) := by
          by_contra hnotB; simp [topDownBlockState, hnotB] at hy1
        simpa [hp] using hmem
      · right
        have hvOpt : v ∈ decomp.optChildVertices r B (decomp.topDownBlockState r B) := by
          split_ifs at hvS
          · exact (Finset.mem_insert.mp hvS).resolve_left (Ne.symm hp)
          · exact hvS
        have hvB : v ∈ B.erase (decomp.parent B) := (decomp.optChildVertices_spec r B _).1 hvOpt
        have hnr : v ∉ decomp.roots := fun h ↦ decomp.root_not_mem_erase_parent v h B hBmem hvB
        have hPB : decomp.parentBlock v = B := decomp.parentBlock_eq_of_mem_erase_parent hBmem hvB
        have hst1 : decomp.topDownVertexState r v = 1 := by
          rw [decomp.topDownVertexState_of_not_mem_roots r hnr, hPB]; simp [hvOpt]
        simp [hst1, hPB]
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hopt_card := (decomp.optChildBlocks_spec r v (decomp.topDownVertexState r v)).2.1
    by_cases hst : decomp.topDownVertexState r v = 1
    · rw [hst] at hcard_le hopt_card
      simp only [↓reduceIte, Finset.card_singleton] at hcard_le; omega
    · have hst0 : decomp.topDownVertexState r v = 0 := by
        by_cases hvr : v ∈ decomp.roots
        · exact decomp.topDownVertexState_of_mem_roots r hvr
        · have := decomp.topDownVertexState_of_not_mem_roots r hvr; split_ifs at this <;> omega
      simp only [hst, ↓reduceIte, Finset.card_empty, add_zero] at hcard_le
      rw [hst0] at hcard_le hopt_card; omega

/-- The top-down recovered selection `decomp.recoveredSelection r` achieves kept-edge count equal
to `∑ r₀ ∈ decomp.roots, decomp.D r r₀ 0` (Proposition 2, lines 360–366). -/
theorem selectionEdges_recoveredSelection (r : ℕ) :
    selectionEdges G (decomp.recoveredSelection r) = ∑ r₀ ∈ decomp.roots, decomp.D r r₀ 0 := by
  have hV : ∀ v : V,
      (∑ B ∈ decomp.childBlocks v, decomp.M r B (decomp.topDownBlockState r B)) =
        decomp.D r v (decomp.topDownVertexState r v) := fun v ↦ by
    obtain ⟨hKsub, _, hKeq⟩ := decomp.optChildBlocks_spec r v (decomp.topDownVertexState r v)
    rw [← hKeq, ← Finset.sum_sdiff hKsub, add_comm]; congr 1
    · refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hp := (decomp.mem_childBlocks_iff.mp (hKsub hB)).2
      have hB' : B ∈ decomp.optChildBlocks r (decomp.parent B)
          (decomp.topDownVertexState r (decomp.parent B)) := by simpa [hp] using hB
      simp [topDownBlockState, hB']
    · refine Finset.sum_congr rfl fun B hB ↦ ?_
      rcases Finset.mem_sdiff.mp hB with ⟨hBch, hnotK⟩
      have hp := (decomp.mem_childBlocks_iff.mp hBch).2
      have hB' : B ∉ decomp.optChildBlocks r (decomp.parent B)
          (decomp.topDownVertexState r (decomp.parent B)) := by simpa [hp] using hnotK
      simp [topDownBlockState, hB']
  have hB_eq : ∀ B ∈ blocksFinset G,
      (decomp.recoveredSelection r B).card.choose 2 +
        (∑ u ∈ B.erase (decomp.parent B), decomp.D r u (decomp.topDownVertexState r u)) =
        decomp.M r B (decomp.topDownBlockState r B) := fun B hB ↦ by
    obtain ⟨hAsub, hAeq⟩ := decomp.optChildVertices_spec r B (decomp.topDownBlockState r B)
    have hnot : decomp.parent B ∉ decomp.optChildVertices r B (decomp.topDownBlockState r B) :=
      fun h ↦ (Finset.mem_erase.mp (hAsub h)).1 rfl
    have hcard : (decomp.optChildVertices r B (decomp.topDownBlockState r B)).card +
        decomp.topDownBlockState r B = (decomp.recoveredSelection r B).card := by
      simp only [recoveredSelection, hB, ↓reduceIte]
      by_cases hy : decomp.topDownBlockState r B = 1
      · simp only [hy, ↓reduceIte]; rw [← hy, Finset.card_insert_of_notMem hnot, hy]
      · have hy0 : decomp.topDownBlockState r B = 0 := by
          unfold topDownBlockState at hy ⊢; split_ifs at hy ⊢ <;> omega
        simp [hy0]
    have hsum_eq : (∑ u ∈ B.erase (decomp.parent B), decomp.D r u (decomp.topDownVertexState r u)) =
        (∑ u ∈ decomp.optChildVertices r B (decomp.topDownBlockState r B), decomp.D r u 1) +
        (∑ u ∈ (B.erase (decomp.parent B)) \
          decomp.optChildVertices r B (decomp.topDownBlockState r B), decomp.D r u 0) := by
      rw [← Finset.sum_sdiff hAsub, add_comm]; congr 1
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have huB := hAsub hu
        have hnr : u ∉ decomp.roots := fun hr ↦ decomp.root_not_mem_erase_parent u hr B hB huB
        rw [decomp.topDownVertexState_of_not_mem_roots r hnr,
          decomp.parentBlock_eq_of_mem_erase_parent hB huB]; simp [hu]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        rcases Finset.mem_sdiff.mp hu with ⟨huB, hunotA⟩
        have hnr : u ∉ decomp.roots := fun hr ↦ decomp.root_not_mem_erase_parent u hr B hB huB
        rw [decomp.topDownVertexState_of_not_mem_roots r hnr,
          decomp.parentBlock_eq_of_mem_erase_parent hB huB]; simp [hunotA]
    rw [← hAeq, blockChoiceValue_def, hcard, hsum_eq, add_assoc]
  have h1 : selectionEdges G (decomp.recoveredSelection r) +
      ∑ u ∈ Finset.univ \ decomp.roots, decomp.D r u (decomp.topDownVertexState r u) =
      ∑ B ∈ blocksFinset G, decomp.M r B (decomp.topDownBlockState r B) := by
    rw [selectionEdges_def, decomp.sum_nonroots_eq_sum_blocksFinset_erase, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hB_eq
  have h2 : (∑ B ∈ blocksFinset G, decomp.M r B (decomp.topDownBlockState r B)) =
      ∑ v : V, decomp.D r v (decomp.topDownVertexState r v) := by
    rw [decomp.sum_blocksFinset_eq_sum_childBlocks]; exact Finset.sum_congr rfl fun v _ ↦ hV v
  have h3 : (∑ v : V, decomp.D r v (decomp.topDownVertexState r v)) =
      (∑ u ∈ Finset.univ \ decomp.roots, decomp.D r u (decomp.topDownVertexState r u)) +
        ∑ r₀ ∈ decomp.roots, decomp.D r r₀ 0 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ decomp.roots)]; congr 1
    refine Finset.sum_congr rfl fun r₀ hr₀ ↦ by rw [decomp.topDownVertexState_of_mem_roots r hr₀]
  omega

/-- **Proposition 2 (`\label{dp_prop}`, Section 5, lines 358–364; Section 8, lines 500–506)**:
Evaluating the $r$-slot dynamic program ($r \ge 1$) bottom-up on a rooted block-vertex forest
decomposition computes $\OPT_r(G) = \sum_{r_0 \in \text{roots}} D_{r_0}(0)$. -/
theorem prop2_dp_optR {r : ℕ} (hr : 1 ≤ r) : optR r G = ∑ r₀ ∈ decomp.roots, decomp.D r r₀ 0 := by
  apply le_antisymm
  · refine csSup_le ⟨0, fun _ ↦ ∅, isRSelection_empty r G, by simp [selectionEdges_def]⟩ ?_
    rintro k ⟨S, hS, rfl⟩; exact decomp.selectionEdges_le_sum_roots_D hS
  · rw [← decomp.selectionEdges_recoveredSelection r]
    refine le_csSup ⟨(blocksFinset G).sum (fun B ↦ B.card.choose 2), ?_⟩
      ⟨decomp.recoveredSelection r, decomp.isRSelection_recoveredSelection hr, rfl⟩
    rintro k ⟨S, hS, rfl⟩
    exact Finset.sum_le_sum fun B hB ↦ Nat.choose_le_choose 2 (Finset.card_le_card (hS.1 B hB))

/-- **Proposition 2 (`\label{dp_prop}`, Section 5, lines 358–364, claw-free case `r = 2`)**:
$$\OPT(G) = \sum_{r_0 \in \text{roots}} D_{r_0}(0).$$ -/
theorem prop2_dp_opt : opt G = ∑ r₀ ∈ decomp.roots, decomp.D 2 r₀ 0 :=
  decomp.prop2_dp_optR (by decide)

/-- **Proposition 2 (Top-Down Optimal Selection Recovery, lines 365–366)**:
For $r \ge 1$, `decomp.recoveredSelection r` is an optimal $r$-selection attaining $\OPT_r(G)$. -/
theorem prop2_recoveredSelection_optimal {r : ℕ} (hr : 1 ≤ r) :
    IsRSelection r G (decomp.recoveredSelection r) ∧
    selectionEdges G (decomp.recoveredSelection r) = optR r G :=
  ⟨decomp.isRSelection_recoveredSelection hr,
    (decomp.selectionEdges_recoveredSelection r).trans (decomp.prop2_dp_optR hr).symm⟩

/-! ### 2. Top-Down Deletion Set & Root Forest Reconstruction: Theorem 1 and Theorem 2 -/

/-- The optimal edge deletion set $D \subseteq E(G)$ recovered by the linear-time top-down scan
(Section 6, lines 465–468). -/
noncomputable def recoveredDeletionSet [DecidableRel G.Adj] (r : ℕ) : Finset (Sym2 V) :=
  G.edgeFinset \ (selectionGraph G (decomp.recoveredSelection r)).edgeFinset

/-- The root forest $R$ constructed from `recoveredSelection 2` such that $G - D \cong L(R)$. -/
noncomputable def recoveredRootForest :
    SimpleGraph (RootVertex G (decomp.recoveredSelection 2)) :=
  rootForest G (decomp.recoveredSelection 2)

/-- **Theorem 1 (`\label{main}`, Section 1.1, lines 75–81; Section 6, lines 465–473)**:
For every block graph `G`:
1. $\CFD(G) = \LGD(G) = \LFD(G) = \CDFD(G) = m - \OPT(G) = m - \sum_{r_0} D_{r_0}(0)$,
2. The recovered deletion set `D = decomp.recoveredDeletionSet 2` satisfies $D \subseteq E(G)$ and
   $|D| = \CFD(G) = \LGD(G) = \LFD(G) = \CDFD(G)$,
3. The recovered root graph `R = decomp.recoveredRootForest` is a forest (`R.IsAcyclic`) and
   $G - D \cong L(R)$ (hence $G - D$ is claw-free, diamond-free, a line graph, and the line graph
   of a forest). -/
theorem theorem1_main [DecidableRel G.Adj] (hG : G.IsBlockGraph) :
    cfd G = lgd G ∧ lgd G = lfd G ∧ cdfd G = cfd G ∧
    cfd G = G.edgeFinset.card - ∑ r₀ ∈ decomp.roots, decomp.D 2 r₀ 0 ∧
    (decomp.recoveredDeletionSet 2 : Set (Sym2 V)) ⊆ G.edgeSet ∧
    (decomp.recoveredDeletionSet 2).card = cfd G ∧
    decomp.recoveredRootForest.IsAcyclic ∧
    Nonempty ((G \ SimpleGraph.fromEdgeSet (decomp.recoveredDeletionSet 2 : Set (Sym2 V))) ≃g
      decomp.recoveredRootForest.lineGraph) := by
  have hsame := prop1_same_ineq hG
  have hdiam := cor1_diamond hG
  have hS : IsSelection G (decomp.recoveredSelection 2) :=
    decomp.isRSelection_recoveredSelection (by decide)
  have ⟨hsdiff_eq, hsdiff_card⟩ := sdiff_fromEdgeSet_sdiff_edgeFinset (selectionGraph_le hG hS.1)
  have hcard_sel : (selectionGraph G (decomp.recoveredSelection 2)).edgeFinset.card =
      ∑ r₀ ∈ decomp.roots, decomp.D 2 r₀ 0 := by
    rw [card_edgeFinset_selectionGraph hS.1, decomp.selectionEdges_recoveredSelection 2]
  have hDsub : (decomp.recoveredDeletionSet 2 : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦ by
    rw [recoveredDeletionSet, Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at he
    exact he.1
  refine ⟨hsame.2.2.2.1, hsame.2.2.2.2, hdiam.1, by rw [hsame.1, decomp.prop2_dp_opt], hDsub,
    by rw [recoveredDeletionSet, hsdiff_card, hcard_sel, hsame.1, decomp.prop2_dp_opt],
    rootForest_isAcyclic hS, ⟨?_⟩⟩
  rw [recoveredDeletionSet, hsdiff_eq]; exact selectionGraphIsoLineGraphRootForest hS

/-- **Theorem 2 (`\label{thm:stars}`, Section 8, lines 491–507)**:
For every fixed $r \ge 1$ and every block graph `G`:
1. The minimum number of edges whose deletion makes `G` $K_{1,r+1}$-free equals
   $$\mathrm{SFD}_r(G) = m - \OPT_r(G) = m - \sum_{r_0 \in \text{roots}} D_{r_0}^{(r)}(0),$$
2. The top-down recovered deletion set `D = decomp.recoveredDeletionSet r` satisfies
   $D \subseteq E(G)$, $|D| = \mathrm{SFD}_r(G)$, and $G - D$ is $K_{1,r+1}$-free. -/
theorem theorem2_stars [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hG : G.IsBlockGraph) :
    sfd r G = G.edgeFinset.card - optR r G ∧
    sfd r G = G.edgeFinset.card - ∑ r₀ ∈ decomp.roots, decomp.D r r₀ 0 ∧
    (decomp.recoveredDeletionSet r : Set (Sym2 V)) ⊆ G.edgeSet ∧
    (decomp.recoveredDeletionSet r).card = sfd r G ∧
    IsStarFree r (G \ SimpleGraph.fromEdgeSet (decomp.recoveredDeletionSet r : Set (Sym2 V))) := by
  have hsfd := sfd_eq_card_edgeFinset_sub_optR (r := r) hG
  have hS : IsRSelection r G (decomp.recoveredSelection r) :=
    decomp.isRSelection_recoveredSelection hr
  have ⟨hsdiff_eq, hsdiff_card⟩ := sdiff_fromEdgeSet_sdiff_edgeFinset (selectionGraph_le hG hS.1)
  have hcard_sel : (selectionGraph G (decomp.recoveredSelection r)).edgeFinset.card =
      ∑ r₀ ∈ decomp.roots, decomp.D r r₀ 0 := by
    rw [card_edgeFinset_selectionGraph hS.1, decomp.selectionEdges_recoveredSelection r]
  have hDsub : (decomp.recoveredDeletionSet r : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦ by
    rw [recoveredDeletionSet, Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at he
    exact he.1
  refine ⟨hsfd, by rw [hsfd, decomp.prop2_dp_optR hr], hDsub,
    by rw [recoveredDeletionSet, hsdiff_card, hcard_sel, hsfd, decomp.prop2_dp_optR hr], ?_⟩
  rw [recoveredDeletionSet, hsdiff_eq]; exact isStarFree_selectionGraph hS

end RootedBlockDecomposition

/-! ### 3. Canonical Rooted Block-Vertex Forest Decomposition for Every Finite Graph -/

/-- The chosen root vertex in `V` of the connected component of a node `x` in `blockVertexGraph G`
(Section 5, line 313: "Root every component of the block-vertex forest $T$ at a vertex node"). -/
noncomputable def nodeRoot (G : SimpleGraph V) (x : BlockVertexNode G) : V :=
  Classical.choose (blockVertexComponent G x).exists_rep

theorem connectedComponentMk_nodeRoot (G : SimpleGraph V) (x : BlockVertexNode G) :
    G.connectedComponentMk (nodeRoot G x) = blockVertexComponent G x :=
  Classical.choose_spec (blockVertexComponent G x).exists_rep

theorem nodeRoot_eq_of_adj {G : SimpleGraph V} {x y : BlockVertexNode G}
    (hadj : (blockVertexGraph G).Adj x y) : nodeRoot G x = nodeRoot G y :=
  congrArg (fun c : G.ConnectedComponent ↦ Classical.choose c.exists_rep)
    (blockVertexComponent_eq_of_adj hadj)

theorem nodeRoot_eq_of_blockVertexComponent_eq {G : SimpleGraph V} {x y : BlockVertexNode G}
    (h : blockVertexComponent G x = blockVertexComponent G y) : nodeRoot G x = nodeRoot G y :=
  congrArg (fun c : G.ConnectedComponent ↦ Classical.choose c.exists_rep) h

@[simp]
theorem nodeRoot_inl_nodeRoot (G : SimpleGraph V) (x : BlockVertexNode G) :
    nodeRoot G (.inl (nodeRoot G x)) = nodeRoot G x :=
  nodeRoot_eq_of_blockVertexComponent_eq (connectedComponentMk_nodeRoot G x)

theorem reachable_nodeRoot [Finite V] (G : SimpleGraph V) (x : BlockVertexNode G) :
    (blockVertexGraph G).Reachable x (.inl (nodeRoot G x)) := by
  rw [blockVertexGraph_reachable_iff, blockVertexComponent_inl, connectedComponentMk_nodeRoot]

/-- The unique path in `blockVertexGraph G` from `x` to its component root `.inl (nodeRoot G x)`. -/
noncomputable def pathToRoot [Finite V] (G : SimpleGraph V) (x : BlockVertexNode G) :
    (blockVertexGraph G).Path x (.inl (nodeRoot G x)) := by
  classical exact (reachable_nodeRoot G x).some.toPath

/-- Distance (path length) in `blockVertexGraph G` from `x` to its component root. -/
noncomputable def distToRoot [Finite V] (G : SimpleGraph V) (x : BlockVertexNode G) : ℕ :=
  (pathToRoot G x).1.length

/-- Uniqueness of paths to `.inl r` in the forest `blockVertexGraph G`. -/
theorem pathToRoot_eq_of_isPath [Finite V] {G : SimpleGraph V} {x : BlockVertexNode G} {r : V}
    (hr : nodeRoot G x = r) (q : (blockVertexGraph G).Walk x (.inl r)) (hq : q.IsPath) :
    (pathToRoot G x).1 = hr ▸ q ∧ distToRoot G x = q.length ∧ (pathToRoot G x).1.snd = q.snd := by
  subst hr
  have hval : (pathToRoot G x).1 = q :=
    congrArg Subtype.val (((blockVertexGraph_isAcyclic G).subsingleton_path _ _).elim _ ⟨q, hq⟩)
  exact ⟨hval, congrArg Walk.length hval, congrArg Walk.snd hval⟩

private theorem isPath_step_to_root [Finite V] {G : SimpleGraph V}
    {x y rNode : BlockVertexNode G} {r : V} (hadj : (blockVertexGraph G).Adj x y)
    (hcomp : nodeRoot G y = r) (hr : rNode = .inl r) (p : (blockVertexGraph G).Walk x rNode)
    (hp : p.IsPath) (hy : y ∈ p.support) (hysnd : y = p.snd) : p.length = distToRoot G y + 1 := by
  cases p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hy; exact (hadj.ne hy.symm).elim
  | cons h₁ p_tail =>
    rw [Walk.snd_cons] at hysnd; subst hysnd; subst hr
    have hp_tail : p_tail.IsPath := (Walk.cons_isPath_iff h₁ p_tail).mp hp |>.1
    rw [(pathToRoot_eq_of_isPath hcomp p_tail hp_tail).2.1, Walk.length_cons]

/-- For any non-root node `x ≠ .inl (nodeRoot G x)`, `x` is adjacent to `(pathToRoot G x).1.snd`
and `distToRoot G x = distToRoot G (pathToRoot G x).1.snd + 1`. -/
theorem adj_snd_and_distToRoot_eq [Finite V] {G : SimpleGraph V} {x : BlockVertexNode G}
    (hne : x ≠ .inl (nodeRoot G x)) : (blockVertexGraph G).Adj x (pathToRoot G x).1.snd ∧
      distToRoot G x = distToRoot G (pathToRoot G x).1.snd + 1 := by
  have aux : ∀ {rNode : BlockVertexNode G} {r : V} (hr : rNode = .inl r)
      (hxr : nodeRoot G x = r) (hne' : x ≠ rNode) (p : (blockVertexGraph G).Walk x rNode)
      (hp : p.IsPath), (blockVertexGraph G).Adj x p.snd ∧ p.length = distToRoot G p.snd + 1 := by
    intro rNode r hr hxr hne' p hp; cases p with
    | nil => exact (hne' rfl).elim
    | cons h₁ p_tail =>
      subst hr; rw [Walk.snd_cons, Walk.length_cons]
      have hp_tail : p_tail.IsPath := (Walk.cons_isPath_iff h₁ p_tail).mp hp |>.1
      have hcomp : nodeRoot G _ = r := (nodeRoot_eq_of_adj h₁).symm.trans hxr
      exact ⟨h₁, by rw [(pathToRoot_eq_of_isPath hcomp p_tail hp_tail).2.1]⟩
  exact aux rfl rfl hne (pathToRoot G x).1 (pathToRoot G x).2

/-- Along any edge `hadj : (blockVertexGraph G).Adj x y`, one endpoint is the parent (`snd` on
`pathToRoot`) of the other with `distToRoot` differing by `1`. -/
theorem adj_pathToRoot_dichotomy [Finite V] {G : SimpleGraph V} {x y : BlockVertexNode G}
    (hadj : (blockVertexGraph G).Adj x y) :
    (y = (pathToRoot G x).1.snd ∧ distToRoot G x = distToRoot G y + 1) ∨
    (x = (pathToRoot G y).1.snd ∧ distToRoot G y = distToRoot G x + 1) := by
  have hcomp : nodeRoot G y = nodeRoot G x := (nodeRoot_eq_of_adj hadj).symm
  let p := (pathToRoot G x).1; have hp : p.IsPath := (pathToRoot G x).2
  by_cases hy : y ∈ p.support
  · left; have hysnd : y = p.snd := (blockVertexGraph_isAcyclic G).eq_snd_of_adj_start hp hadj hy
    exact ⟨hysnd, isPath_step_to_root hadj hcomp rfl p hp hy hysnd⟩
  · right; have hcons : (Walk.cons hadj.symm p).IsPath := Walk.IsPath.cons hp hy
    obtain ⟨_, hlen_y, hsnd_y⟩ := pathToRoot_eq_of_isPath hcomp (Walk.cons hadj.symm p) hcons
    rw [Walk.snd_cons] at hsnd_y; exact ⟨hsnd_y.symm, hlen_y⟩

/-- For any block `B : G.BlockVertex`, the first step on `pathToRoot G (.inr B)` is a vertex
`.inl p` with `p ∈ (B : Set V)` and `distToRoot G (.inr B) = distToRoot G (.inl p) + 1`. -/
theorem exists_parent_of_blockVertex [Finite V] (G : SimpleGraph V) (B : G.BlockVertex) :
    ∃ p : V, p ∈ (B : Set V) ∧ (pathToRoot G (.inr B)).1.snd = .inl p ∧
      distToRoot G (.inr B) = distToRoot G (.inl p) + 1 := by
  obtain ⟨hadj, hdist⟩ := adj_snd_and_distToRoot_eq
    (by simp : (.inr B : BlockVertexNode G) ≠ .inl (nodeRoot G (.inr B)))
  rcases h : (pathToRoot G (.inr B)).1.snd with p | C
  · rw [h, blockVertexGraph_adj_inr_inl] at hadj; rw [h] at hdist; exact ⟨p, hadj, rfl, hdist⟩
  · rw [h] at hadj; exact (not_blockVertexGraph_adj_inr_inr G B C hadj).elim

/-- For any non-root vertex `v ≠ nodeRoot G (.inl v)`, the first step on `pathToRoot G (.inl v)`
is a block `.inr B` with `v ∈ (B : Set V)` and distance differing by `1`. -/
theorem exists_parentBlock_of_ne_nodeRoot [Finite V] (G : SimpleGraph V) {v : V}
    (hv : v ≠ nodeRoot G (.inl v)) :
    ∃ B : G.BlockVertex, v ∈ (B : Set V) ∧ (pathToRoot G (.inl v)).1.snd = .inr B ∧
      distToRoot G (.inl v) = distToRoot G (.inr B) + 1 := by
  obtain ⟨hadj, hdist⟩ := adj_snd_and_distToRoot_eq (fun h ↦ hv (Sum.inl.inj h))
  rcases h : (pathToRoot G (.inl v)).1.snd with w | B
  · rw [h] at hadj; exact (not_blockVertexGraph_adj_inl_inl G v w hadj).elim
  · rw [h, blockVertexGraph_adj_inl_inr] at hadj; rw [h] at hdist; exact ⟨B, hadj, rfl, hdist⟩

/-- Every finite nonempty simple graph `G` admits a canonical rooted block-vertex forest
decomposition obtained by rooting each connected component of $T(G)$ at its chosen vertex `nodeRoot`
(Section 5, line 313). -/
noncomputable def canonicalRootedBlockDecomposition [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) : RootedBlockDecomposition G := by
  classical
  let roots : Finset V := Finset.univ.filter (fun v : V ↦ v = nodeRoot G (.inl v))
  let parent : Finset V → V := fun B ↦
    if hB : B ∈ blocksFinset G then
      Classical.choose (exists_parent_of_blockVertex G ⟨(B : Set V), mem_blocksFinset_iff.mp hB⟩)
    else Classical.arbitrary V
  let parentBlock : V → Finset V := fun v ↦
    if hv : v ≠ nodeRoot G (.inl v) then
      ((Classical.choose (exists_parentBlock_of_ne_nodeRoot G hv) : G.BlockVertex).1).toFinset
    else ∅
  let N : ℕ := Fintype.card (BlockVertexNode G) + 2
  let height : V → ℕ := fun v ↦ N - distToRoot G (.inl v)
  have hparent_spec : ∀ (B : Finset V) (hB : B ∈ blocksFinset G),
      parent B ∈ B ∧
      (pathToRoot G (.inr ⟨(B : Set V), mem_blocksFinset_iff.mp hB⟩)).1.snd = .inl (parent B) ∧
      distToRoot G (.inr ⟨(B : Set V), mem_blocksFinset_iff.mp hB⟩) =
        distToRoot G (.inl (parent B)) + 1 := fun B hB ↦ by
    have hspec := Classical.choose_spec
      (exists_parent_of_blockVertex G ⟨(B : Set V), mem_blocksFinset_iff.mp hB⟩)
    have hp_eq : parent B = Classical.choose
        (exists_parent_of_blockVertex G ⟨(B : Set V), mem_blocksFinset_iff.mp hB⟩) :=
      dite_eq_left_of_eq_true (eq_true hB)
    rw [hp_eq]; exact ⟨hspec.1, hspec.2.1, hspec.2.2⟩
  have hchild_spec : ∀ {B : Finset V} (hB : B ∈ blocksFinset G) {u : V},
      u ∈ B.erase (parent B) →
      (pathToRoot G (.inl u)).1.snd = .inr ⟨(B : Set V), mem_blocksFinset_iff.mp hB⟩ ∧
      distToRoot G (.inl u) =
        distToRoot G (.inr ⟨(B : Set V), mem_blocksFinset_iff.mp hB⟩) + 1 := by
    intro B hB u hu; rcases Finset.mem_erase.mp hu with ⟨hune, huB⟩
    obtain ⟨_, hsndB, _⟩ := hparent_spec B hB
    have hadj :=
      (blockVertexGraph_adj_inr_inl G ⟨(B : Set V), mem_blocksFinset_iff.mp hB⟩ u).mpr huB
    rcases adj_pathToRoot_dichotomy hadj with ⟨h1, _⟩ | ⟨h2, hdist⟩
    · rw [hsndB] at h1; exact (hune (Sum.inl.inj h1)).elim
    · exact ⟨h2.symm, hdist⟩
  have hnr : ∀ {v}, v ∉ roots → v ≠ nodeRoot G (.inl v) :=
    fun hv h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  refine {
    roots := roots, parent := parent, parentBlock := parentBlock, height := height
    parent_mem := fun B hB ↦ (hparent_spec B hB).1
    root_not_mem_erase_parent := fun r₀ hr₀ B hB hrB ↦ by
      have hr_eq : r₀ = nodeRoot G (.inl r₀) := (Finset.mem_filter.mp hr₀).2
      have hdist0 : distToRoot G (.inl r₀) = 0 :=
        (pathToRoot_eq_of_isPath hr_eq.symm Walk.nil Walk.IsPath.nil).2.1
      have hdist_pos := (hchild_spec hB hrB).2; omega
    parentBlock_mem := fun v hv ↦ by
      have hPB : parentBlock v = ((Classical.choose
          (exists_parentBlock_of_ne_nodeRoot G (hnr hv)) : G.BlockVertex).1).toFinset :=
        dite_eq_left_of_eq_true (eq_true (hnr hv))
      rw [hPB]; exact mem_blocksFinset_iff.mpr
        (by simpa using (Classical.choose (exists_parentBlock_of_ne_nodeRoot G (hnr hv))).2)
    mem_erase_parent_parentBlock := fun v hv ↦ by
      have hspec := Classical.choose_spec (exists_parentBlock_of_ne_nodeRoot G (hnr hv))
      let Bv : G.BlockVertex := Classical.choose (exists_parentBlock_of_ne_nodeRoot G (hnr hv))
      have hPB : parentBlock v = Bv.1.toFinset := dite_eq_left_of_eq_true (eq_true (hnr hv))
      have hPB_mem : parentBlock v ∈ blocksFinset G := by
        rw [hPB]; exact mem_blocksFinset_iff.mpr (by simpa using Bv.2)
      have hv_in_PB : v ∈ parentBlock v := by rw [hPB, Set.mem_toFinset]; exact hspec.1
      have hBv_eq : (⟨(parentBlock v : Set V), mem_blocksFinset_iff.mp hPB_mem⟩ : G.BlockVertex) =
          Bv := by ext x; simp [hPB]
      have hdist_p := (hparent_spec (parentBlock v) hPB_mem).2.2; rw [hBv_eq] at hdist_p
      have hdist_v : distToRoot G (.inl v) = distToRoot G (.inr Bv) + 1 := hspec.2.2
      exact Finset.mem_erase.mpr ⟨fun h_eq ↦ by rw [h_eq] at hdist_v; omega, hv_in_PB⟩
    parentBlock_eq_of_mem_erase_parent := fun {v B} hB hvB ↦ by
      obtain ⟨hsnd, hdist⟩ := hchild_spec hB hvB
      have hv_ne : v ≠ nodeRoot G (.inl v) := fun h_eq ↦ by
        have hlen0 := (pathToRoot_eq_of_isPath h_eq.symm Walk.nil Walk.IsPath.nil).2.1
        rw [Walk.length_nil] at hlen0; omega
      have hspec := Classical.choose_spec (exists_parentBlock_of_ne_nodeRoot G hv_ne)
      have hPB : parentBlock v = ((Classical.choose
          (exists_parentBlock_of_ne_nodeRoot G hv_ne) : G.BlockVertex).1).toFinset :=
        dite_eq_left_of_eq_true (eq_true hv_ne)
      have h_set_eq : (Classical.choose
          (exists_parentBlock_of_ne_nodeRoot G hv_ne) : G.BlockVertex).1 = (B : Set V) :=
        congrArg Subtype.val (Sum.inr.inj (hspec.2.1.symm.trans hsnd))
      rw [hPB, h_set_eq, Finset.toFinset_coe]
    height_lt_parent := fun B hB u hu ↦ by
      have hdist_u := (hchild_spec hB hu).2; have hdist_B := (hparent_spec B hB).2.2
      have hlen_lt : distToRoot G (.inl u) < Fintype.card (BlockVertexNode G) :=
        (pathToRoot G (.inl u)).2.length_lt
      dsimp [height, N]; omega
  }

@[simp]
theorem mem_roots_canonicalRootedBlockDecomposition_iff [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {v : V} :
    v ∈ (canonicalRootedBlockDecomposition G).roots ↔ v = nodeRoot G (.inl v) := by
  simp [canonicalRootedBlockDecomposition]

/-- **Theorem 1 (Unconditional Block-Graph Form, Section 1.1, lines 75–81)**:
For every nonempty block graph `G`, $\CFD(G) = \LGD(G) = \LFD(G) = \CDFD(G)$, and the canonical
top-down DP reconstruction produces an optimal deletion set `D ⊆ E(G)` of size $\CFD(G)$ together
with a root forest `R` such that $G - D \cong L(R)$. -/
theorem theorem1_main_of_isBlockGraph [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBlockGraph) :
    let decomp := canonicalRootedBlockDecomposition G
    cfd G = lgd G ∧ lgd G = lfd G ∧ cdfd G = cfd G ∧
    cfd G = G.edgeFinset.card - ∑ r₀ ∈ decomp.roots, decomp.D 2 r₀ 0 ∧
    (decomp.recoveredDeletionSet 2 : Set (Sym2 V)) ⊆ G.edgeSet ∧
    (decomp.recoveredDeletionSet 2).card = cfd G ∧
    decomp.recoveredRootForest.IsAcyclic ∧
    Nonempty ((G \ SimpleGraph.fromEdgeSet (decomp.recoveredDeletionSet 2 : Set (Sym2 V))) ≃g
      decomp.recoveredRootForest.lineGraph) :=
  (canonicalRootedBlockDecomposition G).theorem1_main hG

/-- **Theorem 2 (Unconditional Block-Graph Form, Section 8, lines 491–507)**:
For every fixed $r \ge 1$ and every nonempty block graph `G`, the canonical top-down $r$-slot DP
reconstruction computes $\mathrm{SFD}_r(G) = m - \sum_{r_0} D_{r_0}^{(r)}(0)$ and produces an
optimal deletion set `D ⊆ E(G)` of size $\mathrm{SFD}_r(G)$ such that $G - D$ is
$K_{1,r+1}$-free. -/
theorem theorem2_stars_of_isBlockGraph [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hG : G.IsBlockGraph) :
    let decomp := canonicalRootedBlockDecomposition G
    sfd r G = G.edgeFinset.card - optR r G ∧
    sfd r G = G.edgeFinset.card - ∑ r₀ ∈ decomp.roots, decomp.D r r₀ 0 ∧
    (decomp.recoveredDeletionSet r : Set (Sym2 V)) ⊆ G.edgeSet ∧
    (decomp.recoveredDeletionSet r).card = sfd r G ∧
    IsStarFree r (G \ SimpleGraph.fromEdgeSet (decomp.recoveredDeletionSet r : Set (Sym2 V))) :=
  (canonicalRootedBlockDecomposition G).theorem2_stars hr hG

end Papers.arxiv_2610_20510
