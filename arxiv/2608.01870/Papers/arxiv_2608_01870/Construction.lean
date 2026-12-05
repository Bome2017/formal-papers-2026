module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiongxin Yang, "$0/1$-Polytopes with
   Exponentially Small Edge Expansion", arXiv:2608.01870, https://arxiv.org/abs/2608.01870.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01870.ProductPolytopes
public import Papers.arxiv_2608_01870.BaseBlocks

import Mathlib.Tactic.FinCases

/-!
# Construction of the $0/1$-Polytope `P_n`, Dimension, Edges, and Figure 1 Witnesses

This module formalizes the geometric construction, full dimensionality, same-layer and cross-layer
edge characterizations, and Figure 1 benchmark witnesses from Section 3 (,
lines 358–605) of Xiongxin Yang, *$0/1$-Polytopes with Exponentially Small Edge Expansion*
(`arXiv:2608.01870`), under standard Lean axioms (see `ConstructionCounts` for the vertex/edge
counts and cross-layer connected components):

1. **Coordinate indexing and polytope construction**: block-coordinate equivalence
   `blockIndexEquiv n : ((Fin n ⊕ Fin n) × Fin 2) ≃ Fin (4 * n)`, block projections `block1`,
   `block2`, Boolean point sets `lowerPointsX n` (`X_n = C^n × D^n`) and `upperPointsY n`
   (`Y_n = D^n × C^n`), the Cayley sum `polytopeP n` (`P_n = X_n * Y_n`), `0/1`-polytope property
   `isZeroOnePolytope_polytopeP`, and vertex set `vertexSet_polytopeP`.
2. **Dimension and edge characterizations**: full affine dimension `lemma_dimension`
   (`dim(P_n) = 4n + 1`), same-layer edge characterizations `lemma_same_layer_lower` and
   `lemma_same_layer_upper`, and the cross-layer edge criterion `corollary_cross_rule`.
3. **Figure 1 benchmark witnesses**: explicit verification of the `C * D` cross-layer edges
   (`figure1a_cayleySum_CD_cross_edges`), the same-layer edge of `P_2`
   (`figure1b_same_layer_edge_P2`), and the cross-layer edge of `P_2`
   (`figure1c_cross_layer_edge_P2`).

## Main declarations

- `Papers.arxiv_2608_01870.blockIndexEquiv`, `Papers.arxiv_2608_01870.block1`,
  `Papers.arxiv_2608_01870.block2`, `Papers.arxiv_2608_01870.lowerPointsX`,
  `Papers.arxiv_2608_01870.upperPointsY`, `Papers.arxiv_2608_01870.polytopeP`,
  `Papers.arxiv_2608_01870.generatorSetV`, `Papers.arxiv_2608_01870.snoc_zero_inj`,
  `Papers.arxiv_2608_01870.snoc_one_inj`,
  `Papers.arxiv_2608_01870.isZeroOnePolytope_polytopeP`,
  `Papers.arxiv_2608_01870.vertexSet_polytopeP`.
- `Papers.arxiv_2608_01870.lemma_dimension`, `Papers.arxiv_2608_01870.lemma_same_layer_lower`,
  `Papers.arxiv_2608_01870.lemma_same_layer_upper`,
  `Papers.arxiv_2608_01870.corollary_cross_rule`.
- `Papers.arxiv_2608_01870.figure1a_cayleySum_CD_cross_edges`,
  `Papers.arxiv_2608_01870.figure1b_same_layer_edge_P2`,
  `Papers.arxiv_2608_01870.figure1c_cross_layer_edge_P2`.

## Source correspondence

In `main.tex` (`arXiv:2608.01870`):
- Section 3 (, lines 360–391): `blockIndexEquiv`, `block1`, `block2`,
  `lowerPointsX` (`X_n`), `upperPointsY` (`Y_n`), `polytopeP` (`P_n`), `generatorSetV` (`V_n`),
  `isZeroOnePolytope_polytopeP`, and `vertexSet_polytopeP`.
- Section 3,  (lines 375–386): `lemma_dimension`.
- Section 3,  (lines 396–408): `lemma_same_layer_lower`,
  `lemma_same_layer_upper`.
- Section 3,  (lines 440–451): `corollary_cross_rule`.
- Section 3,  (lines 453–605): `figure1a_cayleySum_CD_cross_edges`,
  `figure1b_same_layer_edge_P2`, `figure1c_cross_layer_edge_P2`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Function
open scoped BigOperators

namespace Papers.arxiv_2608_01870

/-! ### 1. Coordinate Indexing, Block Projections, and Polytope `P_n` -/

section PolytopeConstruction

/-- Equivalence indexing the `4 * n` ambient coordinates of a layer by `2 * n` blocks of size `2`,
splitting into the `n` first-group blocks (`Sum.inl i`) and `n` second-group blocks (`Sum.inr i`).
-/
def blockIndexEquiv (n : ℕ) : ((Fin n ⊕ Fin n) × Fin 2) ≃ Fin (4 * n) where
  toFun
    | (Sum.inl i, j) => ⟨2 * i.1 + j.1, by omega⟩
    | (Sum.inr i, j) => ⟨2 * n + 2 * i.1 + j.1, by omega⟩
  invFun k :=
    if h : k.1 < 2 * n then
      (Sum.inl ⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
    else
      (Sum.inr ⟨(k.1 - 2 * n) / 2, by omega⟩, ⟨(k.1 - 2 * n) % 2, by omega⟩)
  left_inv := by
    rintro ⟨(i | i), j⟩
    · have hlt : 2 * i.1 + j.1 < 2 * n := by omega
      simp only [hlt, ↓reduceDIte, Prod.mk.injEq, Sum.inl.injEq, Fin.ext_iff]
      omega
    · have hnlt : ¬ (2 * n + 2 * i.1 + j.1 < 2 * n) := by omega
      simp only [hnlt, ↓reduceDIte, Prod.mk.injEq, Sum.inr.injEq, Fin.ext_iff]
      omega
  right_inv k := by
    by_cases h : k.1 < 2 * n
    · simp only [h, ↓reduceDIte]
      ext
      dsimp only
      omega
    · simp only [h, ↓reduceDIte]
      ext
      dsimp only
      omega

@[simp]
theorem blockIndexEquiv_apply_inl (n : ℕ) (i : Fin n) (j : Fin 2) :
    blockIndexEquiv n (Sum.inl i, j) = ⟨2 * i.1 + j.1, by omega⟩ := rfl

@[simp]
theorem blockIndexEquiv_apply_inr (n : ℕ) (i : Fin n) (j : Fin 2) :
    blockIndexEquiv n (Sum.inr i, j) = ⟨2 * n + 2 * i.1 + j.1, by omega⟩ := rfl

/-- Sigma-indexed coordinate equivalence `(Σ _ : Fin n ⊕ Fin n, Fin 2) ≃ Fin (4 * n)` used to
identify layers of `P_n` with `piPolytope`. -/
def piIndexEquiv (n : ℕ) : (Σ _ : Fin n ⊕ Fin n, Fin 2) ≃ Fin (4 * n) :=
  (Equiv.sigmaEquivProd (Fin n ⊕ Fin n) (Fin 2)).trans (blockIndexEquiv n)

@[simp]
theorem piIndexEquiv_apply (n : ℕ) (k : Fin n ⊕ Fin n) (j : Fin 2) :
    piIndexEquiv n ⟨k, j⟩ = blockIndexEquiv n (k, j) := rfl

/-- Projection onto the `i`-th two-dimensional block in the first group (`1 ≤ i ≤ n`). -/
def block1 (n : ℕ) (x : Fin (4 * n) → ℝ) (i : Fin n) : Fin 2 → ℝ :=
  fun j ↦ x (blockIndexEquiv n (Sum.inl i, j))

/-- Projection onto the `i`-th two-dimensional block in the second group (`n + 1 ≤ n + i ≤ 2n`). -/
def block2 (n : ℕ) (x : Fin (4 * n) → ℝ) (i : Fin n) : Fin 2 → ℝ :=
  fun j ↦ x (blockIndexEquiv n (Sum.inr i, j))

/-- Unified projection onto block `k : Fin n ⊕ Fin n` of `x : Fin (4 * n) → ℝ`. -/
def block (n : ℕ) (x : Fin (4 * n) → ℝ) (k : Fin n ⊕ Fin n) : Fin 2 → ℝ :=
  fun j ↦ x (blockIndexEquiv n (k, j))

@[simp]
theorem block_inl (n : ℕ) (x : Fin (4 * n) → ℝ) (i : Fin n) :
    block n x (Sum.inl i) = block1 n x i := rfl

@[simp]
theorem block_inr (n : ℕ) (x : Fin (4 * n) → ℝ) (i : Fin n) :
    block n x (Sum.inr i) = block2 n x i := rfl

/-- Extensionality on `Fin (4 * n) → ℝ` via first-group and second-group blocks. -/
theorem ext_block {n : ℕ} {x y : Fin (4 * n) → ℝ}
    (h1 : ∀ i, block1 n x i = block1 n y i) (h2 : ∀ i, block2 n x i = block2 n y i) :
    x = y := by
  ext m
  obtain ⟨⟨k, j⟩, rfl⟩ := (blockIndexEquiv n).surjective m
  rcases k with i | i
  · exact congrFun (h1 i) j
  · exact congrFun (h2 i) j

/-- Assembles a vector in `Fin (4 * n) → ℝ` from first-group blocks `f` and second-group blocks `g`.
-/
def mkBlocks (n : ℕ) (f g : Fin n → Fin 2 → ℝ) : Fin (4 * n) → ℝ :=
  fun m ↦ match (blockIndexEquiv n).symm m with
    | (Sum.inl i, j) => f i j
    | (Sum.inr i, j) => g i j

@[simp]
theorem block1_mkBlocks (n : ℕ) (f g : Fin n → Fin 2 → ℝ) (i : Fin n) :
    block1 n (mkBlocks n f g) i = f i := by
  ext j
  simp only [block1, mkBlocks, Equiv.symm_apply_apply]

@[simp]
theorem block2_mkBlocks (n : ℕ) (f g : Fin n → Fin 2 → ℝ) (i : Fin n) :
    block2 n (mkBlocks n f g) i = g i := by
  ext j
  simp only [block2, mkBlocks, Equiv.symm_apply_apply]

@[simp]
theorem mkBlocks_block1_block2 (n : ℕ) (x : Fin (4 * n) → ℝ) :
    mkBlocks n (block1 n x) (block2 n x) = x :=
  ext_block (fun i ↦ block1_mkBlocks n _ _ i) (fun i ↦ block2_mkBlocks n _ _ i)

/-- Equivalence decomposing `Fin (4 * n) → ℝ` into first-group and second-group block families. -/
def blocksEquiv (n : ℕ) : (Fin (4 * n) → ℝ) ≃ (Fin n → Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ) where
  toFun x := (block1 n x, block2 n x)
  invFun p := mkBlocks n p.1 p.2
  left_inv x := mkBlocks_block1_block2 n x
  right_inv p := Prod.ext (funext fun i ↦ block1_mkBlocks n p.1 p.2 i)
    (funext fun i ↦ block2_mkBlocks n p.1 p.2 i)

@[simp]
theorem blocksEquiv_apply (n : ℕ) (x : Fin (4 * n) → ℝ) :
    blocksEquiv n x = (block1 n x, block2 n x) := rfl

@[simp]
theorem blocksEquiv_symm_apply (n : ℕ) (p : (Fin n → Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ)) :
    (blocksEquiv n).symm p = mkBlocks n p.1 p.2 := rfl

/-- The lower-layer Boolean point set `X_n = C^n × D^n ⊆ ℝ^{4n}`. -/
def lowerPointsX (n : ℕ) : Set (Fin (4 * n) → ℝ) :=
  {x | (∀ i, block1 n x i ∈ squareVertsC) ∧ (∀ i, block2 n x i ∈ simplexVertsD)}

/-- Definitional expansion of `lowerPointsX`. -/
theorem lowerPointsX_def (n : ℕ) :
    lowerPointsX n =
      {x | (∀ i, block1 n x i ∈ squareVertsC) ∧ (∀ i, block2 n x i ∈ simplexVertsD)} := rfl

/-- Membership characterization for `lowerPointsX`. -/
@[simp, grind =]
theorem mem_lowerPointsX_iff {n : ℕ} {x : Fin (4 * n) → ℝ} :
    x ∈ lowerPointsX n ↔
      (∀ i, block1 n x i ∈ squareVertsC) ∧ (∀ i, block2 n x i ∈ simplexVertsD) := Iff.rfl

/-- The upper-layer Boolean point set `Y_n = D^n × C^n ⊆ ℝ^{4n}`. -/
def upperPointsY (n : ℕ) : Set (Fin (4 * n) → ℝ) :=
  {x | (∀ i, block1 n x i ∈ simplexVertsD) ∧ (∀ i, block2 n x i ∈ squareVertsC)}

/-- Definitional expansion of `upperPointsY`. -/
theorem upperPointsY_def (n : ℕ) :
    upperPointsY n =
      {x | (∀ i, block1 n x i ∈ simplexVertsD) ∧ (∀ i, block2 n x i ∈ squareVertsC)} := rfl

/-- Membership characterization for `upperPointsY`. -/
@[simp, grind =]
theorem mem_upperPointsY_iff {n : ℕ} {x : Fin (4 * n) → ℝ} :
    x ∈ upperPointsY n ↔
      (∀ i, block1 n x i ∈ simplexVertsD) ∧ (∀ i, block2 n x i ∈ squareVertsC) := Iff.rfl

/-- The `0/1`-polytope `P_n = X_n * Y_n = conv((X_n × {0}) ∪ (Y_n × {1})) ⊆ ℝ^{4n + 1}`. -/
def polytopeP (n : ℕ) : Set (Fin (4 * n + 1) → ℝ) :=
  cayleySum (lowerPointsX n) (upperPointsY n)

/-- Definitional expansion of `polytopeP`. -/
theorem polytopeP_def (n : ℕ) :
    polytopeP n = cayleySum (lowerPointsX n) (upperPointsY n) := rfl

/-- The Boolean generating set `V_n = (X_n × {0}) ∪ (Y_n × {1}) ⊆ ℝ^{4n + 1}` of `P_n`. -/
def generatorSetV (n : ℕ) : Set (Fin (4 * n + 1) → ℝ) :=
  (fun x ↦ Fin.snoc x 0) '' lowerPointsX n ∪ (fun y ↦ Fin.snoc y 1) '' upperPointsY n

/-- Definitional expansion of `generatorSetV`. -/
theorem generatorSetV_def (n : ℕ) :
    generatorSetV n =
      (fun x ↦ Fin.snoc x 0) '' lowerPointsX n ∪ (fun y ↦ Fin.snoc y 1) '' upperPointsY n := rfl

theorem lowerPointsX_subset_booleanCube (n : ℕ) : lowerPointsX n ⊆ booleanCube (Fin (4 * n)) := by
  intro x hx m
  obtain ⟨⟨k, j⟩, rfl⟩ := (blockIndexEquiv n).surjective m
  rcases k with i | i
  · exact (squareVertsC_eq_booleanCube ▸ hx.1 i) j
  · exact simplexVertsD_subset_booleanCube (hx.2 i) j

theorem upperPointsY_subset_booleanCube (n : ℕ) : upperPointsY n ⊆ booleanCube (Fin (4 * n)) := by
  intro x hx m
  obtain ⟨⟨k, j⟩, rfl⟩ := (blockIndexEquiv n).surjective m
  rcases k with i | i
  · exact simplexVertsD_subset_booleanCube (hx.1 i) j
  · exact (squareVertsC_eq_booleanCube ▸ hx.2 i) j

theorem zero_mem_lowerPointsX (n : ℕ) : (0 : Fin (4 * n) → ℝ) ∈ lowerPointsX n := by
  have h1 : ∀ i, block1 n 0 i = vec00 := fun _ ↦ rfl
  have h2 : ∀ i, block2 n 0 i = vec00 := fun _ ↦ rfl
  exact ⟨fun i ↦ by rw [h1]; simp, fun i ↦ by rw [h2]; simp⟩

theorem zero_mem_upperPointsY (n : ℕ) : (0 : Fin (4 * n) → ℝ) ∈ upperPointsY n := by
  have h1 : ∀ i, block1 n 0 i = vec00 := fun _ ↦ rfl
  have h2 : ∀ i, block2 n 0 i = vec00 := fun _ ↦ rfl
  exact ⟨fun i ↦ by rw [h1]; simp, fun i ↦ by rw [h2]; simp⟩

theorem nonempty_lowerPointsX (n : ℕ) : (lowerPointsX n).Nonempty :=
  ⟨0, zero_mem_lowerPointsX n⟩

theorem nonempty_upperPointsY (n : ℕ) : (upperPointsY n).Nonempty :=
  ⟨0, zero_mem_upperPointsY n⟩

theorem finite_lowerPointsX (n : ℕ) : (lowerPointsX n).Finite :=
  (finite_booleanCube (Fin (4 * n))).subset (lowerPointsX_subset_booleanCube n)

theorem finite_upperPointsY (n : ℕ) : (upperPointsY n).Finite :=
  (finite_booleanCube (Fin (4 * n))).subset (upperPointsY_subset_booleanCube n)

/-- `P_n` is a `0/1`-polytope in `Fin (4 * n + 1) → ℝ`. -/
theorem isZeroOnePolytope_polytopeP (n : ℕ) : IsZeroOnePolytope (polytopeP n) :=
  isZeroOnePolytope_cayleySum (nonempty_lowerPointsX n)
    (lowerPointsX_subset_booleanCube n) (upperPointsY_subset_booleanCube n)

/-- `P_n` is a convex polytope. -/
theorem isPolytope_polytopeP (n : ℕ) : Convex.IsPolytope (polytopeP n) :=
  (isZeroOnePolytope_polytopeP n).isPolytope

/-- The vertex set of `P_n` is precisely `V_n = (X_n × {0}) ∪ (Y_n × {1})`. -/
@[simp]
theorem vertexSet_polytopeP (n : ℕ) : vertexSet (polytopeP n) = generatorSetV n :=
  vertexSet_cayleySum_of_subset_booleanCube (nonempty_lowerPointsX n)
    (lowerPointsX_subset_booleanCube n) (upperPointsY_subset_booleanCube n)

theorem snoc_zero_ne_snoc_one {d : ℕ} (x y : Fin d → ℝ) :
    (Fin.snoc x 0 : Fin (d + 1) → ℝ) ≠ Fin.snoc y 1 := fun h ↦ by
  have := congrFun h (Fin.last d)
  norm_num at this

theorem snoc_zero_inj {d : ℕ} {x y : Fin d → ℝ}
    (h : (Fin.snoc x 0 : Fin (d + 1) → ℝ) = Fin.snoc y 0) : x = y := by
  simpa using congrArg Fin.init h

theorem snoc_one_inj {d : ℕ} {x y : Fin d → ℝ}
    (h : (Fin.snoc x 1 : Fin (d + 1) → ℝ) = Fin.snoc y 1) : x = y := by
  simpa using congrArg Fin.init h

theorem snoc_zero_mem_vertexSet_polytopeP_iff {n : ℕ} {x : Fin (4 * n) → ℝ} :
    Fin.snoc x 0 ∈ vertexSet (polytopeP n) ↔ x ∈ lowerPointsX n := by
  rw [vertexSet_polytopeP, generatorSetV_def]
  simp

theorem snoc_one_mem_vertexSet_polytopeP_iff {n : ℕ} {y : Fin (4 * n) → ℝ} :
    Fin.snoc y 1 ∈ vertexSet (polytopeP n) ↔ y ∈ upperPointsY n := by
  rw [vertexSet_polytopeP, generatorSetV_def]
  simp

theorem mem_vertexSet_polytopeP_cases {n : ℕ} {u : Fin (4 * n + 1) → ℝ}
    (hu : u ∈ vertexSet (polytopeP n)) :
    (∃ x ∈ lowerPointsX n, u = Fin.snoc x 0) ∨ (∃ y ∈ upperPointsY n, u = Fin.snoc y 1) := by
  rw [vertexSet_polytopeP, generatorSetV_def] at hu
  rcases hu with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · exact Or.inl ⟨x, hx, rfl⟩
  · exact Or.inr ⟨y, hy, rfl⟩

end PolytopeConstruction

/-! ### 2. Affine Dimension and Same-Layer / Cross-Layer Edge Characterizations -/

section DimensionAndEdges

private lemma single_mem_lowerPointsX (n : ℕ) (m : Fin (4 * n)) :
    Pi.single (M := fun _ : Fin (4 * n) ↦ ℝ) m 1 ∈ lowerPointsX n := by
  obtain ⟨⟨k, j⟩, rfl⟩ := (blockIndexEquiv n).surjective m
  let e0 : Fin (4 * n) → ℝ := Pi.single (blockIndexEquiv n (k, j)) 1
  have hsingle : ∀ (k' : Fin n ⊕ Fin n),
      (fun j' : Fin 2 ↦ e0 (blockIndexEquiv n (k', j'))) ∈ squareVertsC ∩ simplexVertsD := by
    intro k'
    by_cases hk : k' = k
    · subst hk
      fin_cases j
      · have heq : (fun j' : Fin 2 ↦ e0 (blockIndexEquiv n (k', j'))) = vec10 := by
          ext j'; fin_cases j' <;> simp [e0]
        rw [heq]; simp
      · have heq : (fun j' : Fin 2 ↦ e0 (blockIndexEquiv n (k', j'))) = vec01 := by
          ext j'; fin_cases j' <;> simp [e0]
        rw [heq]; simp
    · have heq : (fun j' : Fin 2 ↦ e0 (blockIndexEquiv n (k', j'))) = vec00 := by
        ext j'
        have hne : blockIndexEquiv n (k', j') ≠ blockIndexEquiv n (k, j) := fun h ↦
          hk (Prod.mk.inj ((blockIndexEquiv n).injective h)).1
        simp [e0, hne]
      rw [heq]; simp
  exact ⟨fun i ↦ (hsingle (Sum.inl i)).1, fun i ↦ (hsingle (Sum.inr i)).2⟩

/-- **Lemma (`lem:dimension`)**: `P_n` is full-dimensional in `ℝ^{4n + 1}`, with
`Convex.affineDim (polytopeP n) = 4 * n + 1`. -/
theorem lemma_dimension (n : ℕ) : Convex.affineDim (polytopeP n) = 4 * n + 1 := by
  have hle : Convex.affineDim (polytopeP n) ≤ 4 * n + 1 := by
    rw [Convex.affineDim_def]
    calc Module.finrank ℝ (vectorSpan ℝ (polytopeP n))
        ≤ Module.finrank ℝ (Fin (4 * n + 1) → ℝ) := Submodule.finrank_le _
      _ = 4 * n + 1 := by simp
  have hge : (4 * n + 1 : ℤ) ≤ Convex.affineDim (polytopeP n) := by
    rw [Convex.affineDim_def]
    have h0_mem : (0 : Fin (4 * n + 1) → ℝ) ∈ polytopeP n := by
      have h0 : (Fin.snoc (0 : Fin (4 * n) → ℝ) (0 : ℝ) : Fin (4 * n + 1) → ℝ) ∈ polytopeP n :=
        subset_convexHull ℝ _ (Or.inl ⟨0, zero_mem_lowerPointsX n, rfl⟩)
      have heq : (Fin.snoc (0 : Fin (4 * n) → ℝ) (0 : ℝ) : Fin (4 * n + 1) → ℝ) = 0 := by
        ext r; refine Fin.lastCases ?_ (fun m ↦ ?_) r <;> simp
      rwa [heq] at h0
    have hbasis_mem : ∀ r : Fin (4 * n + 1),
        (Pi.single (M := fun _ : Fin (4 * n + 1) ↦ ℝ) r 1) ∈ vectorSpan ℝ (polytopeP n) := by
      intro r
      have hr_mem : Pi.single (M := fun _ : Fin (4 * n + 1) ↦ ℝ) r 1 ∈ polytopeP n := by
        refine Fin.lastCases ?_ (fun m ↦ ?_) r
        · have h1 : (Fin.snoc (0 : Fin (4 * n) → ℝ) (1 : ℝ) : Fin (4 * n + 1) → ℝ) ∈ polytopeP n :=
            subset_convexHull ℝ _ (Or.inr ⟨0, zero_mem_upperPointsY n, rfl⟩)
          have heq : (Fin.snoc (0 : Fin (4 * n) → ℝ) (1 : ℝ) : Fin (4 * n + 1) → ℝ) =
              Pi.single (Fin.last (4 * n)) 1 := by
            ext s; refine Fin.lastCases ?_ (fun m ↦ ?_) s <;> simp
          rwa [heq] at h1
        · let em : Fin (4 * n) → ℝ := Pi.single m 1
          have hm : (Fin.snoc em (0 : ℝ) : Fin (4 * n + 1) → ℝ) ∈ polytopeP n :=
            subset_convexHull ℝ _ (Or.inl ⟨em, single_mem_lowerPointsX n m, rfl⟩)
          have heq : (Fin.snoc em (0 : ℝ) : Fin (4 * n + 1) → ℝ) =
              Pi.single m.castSucc 1 := by
            ext s
            refine Fin.lastCases ?_ (fun k ↦ ?_) s
            · simp [Fin.ne_of_lt (Fin.castSucc_lt_last m)]
            · by_cases hk : k = m
              · subst hk; simp [em]
              · have hne : k.castSucc ≠ m.castSucc := fun h ↦ hk (Fin.castSucc_inj.mp h)
                simp [em, hk, hne]
          rwa [heq] at hm
      simpa using vsub_mem_vectorSpan ℝ hr_mem h0_mem
    let b : Fin (4 * n + 1) → vectorSpan ℝ (polytopeP n) := fun r ↦
      ⟨Pi.single r (1 : ℝ), hbasis_mem r⟩
    have hli : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]
      intro g hg r
      have hval := congrFun (congrArg Subtype.val hg) r
      simpa [b, Pi.single_apply] using hval
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    exact Int.ofNat_le.mpr hcard
  omega

private def lowerFactorVerts (n : ℕ) : Fin n ⊕ Fin n → Set (Fin 2 → ℝ) :=
  Sum.elim (fun _ ↦ squareVertsC) (fun _ ↦ simplexVertsD)

private def upperFactorVerts (n : ℕ) : Fin n ⊕ Fin n → Set (Fin 2 → ℝ) :=
  Sum.elim (fun _ ↦ simplexVertsD) (fun _ ↦ squareVertsC)

private def lowerFactorPolytopes (n : ℕ) : Fin n ⊕ Fin n → Set (Fin 2 → ℝ) :=
  Sum.elim (fun _ ↦ unitSquareQ) (fun _ ↦ stdSimplexDelta)

private def upperFactorPolytopes (n : ℕ) : Fin n ⊕ Fin n → Set (Fin 2 → ℝ) :=
  Sum.elim (fun _ ↦ stdSimplexDelta) (fun _ ↦ unitSquareQ)

private lemma block1_piCongrLeft' (n : ℕ) (z : (Σ _ : Fin n ⊕ Fin n, Fin 2) → ℝ) (i : Fin n) :
    block1 n (Equiv.piCongrLeft' (fun _ ↦ ℝ) (piIndexEquiv n) z) i =
      fun j ↦ z ⟨Sum.inl i, j⟩ := by
  ext j
  simp only [block1, Equiv.piCongrLeft'_apply, ← piIndexEquiv_apply, Equiv.symm_apply_apply]

private lemma block2_piCongrLeft' (n : ℕ) (z : (Σ _ : Fin n ⊕ Fin n, Fin 2) → ℝ) (i : Fin n) :
    block2 n (Equiv.piCongrLeft' (fun _ ↦ ℝ) (piIndexEquiv n) z) i =
      fun j ↦ z ⟨Sum.inr i, j⟩ := by
  ext j
  simp only [block2, Equiv.piCongrLeft'_apply, ← piIndexEquiv_apply, Equiv.symm_apply_apply]

private lemma lowerPointsX_eq_image_piPolytope (n : ℕ) :
    lowerPointsX n =
      Equiv.piCongrLeft' (fun _ ↦ ℝ) (piIndexEquiv n) '' piPolytope (lowerFactorVerts n) := by
  ext x
  constructor
  · intro hx
    refine ⟨fun p ↦ x (piIndexEquiv n p), fun k ↦ ?_, ?_⟩
    · rcases k with i | i
      · exact hx.1 i
      · exact hx.2 i
    · ext m
      simp [Equiv.piCongrLeft'_apply]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [block1_piCongrLeft']; exact hz (Sum.inl i)
    · rw [block2_piCongrLeft']; exact hz (Sum.inr i)

private lemma upperPointsY_eq_image_piPolytope (n : ℕ) :
    upperPointsY n =
      Equiv.piCongrLeft' (fun _ ↦ ℝ) (piIndexEquiv n) '' piPolytope (upperFactorVerts n) := by
  ext x
  constructor
  · intro hx
    refine ⟨fun p ↦ x (piIndexEquiv n p), fun k ↦ ?_, ?_⟩
    · rcases k with i | i
      · exact hx.1 i
      · exact hx.2 i
    · ext m
      simp [Equiv.piCongrLeft'_apply]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [block1_piCongrLeft']; exact hz (Sum.inl i)
    · rw [block2_piCongrLeft']; exact hz (Sum.inr i)

private lemma convexHull_lowerPointsX (n : ℕ) :
    convexHull ℝ (lowerPointsX n) =
      Equiv.piCongrLeft' (fun _ ↦ ℝ) (piIndexEquiv n) '' piPolytope (lowerFactorPolytopes n) := by
  let e := piIndexEquiv n
  let L : ((Σ _ : Fin n ⊕ Fin n, Fin 2) → ℝ) →ₗ[ℝ] (Fin (4 * n) → ℝ) :=
    LinearEquiv.piCongrLeft' ℝ (fun _ ↦ ℝ) e
  have hL : (L : ((Σ _ : Fin n ⊕ Fin n, Fin 2) → ℝ) → (Fin (4 * n) → ℝ)) =
      Equiv.piCongrLeft' (fun _ ↦ ℝ) e := rfl
  rw [lowerPointsX_eq_image_piPolytope, ← hL, ← L.image_convexHull, hL, convexHull_piPolytope]
  congr 2
  ext k
  rcases k with i | i <;> rfl

private lemma convexHull_upperPointsY (n : ℕ) :
    convexHull ℝ (upperPointsY n) =
      Equiv.piCongrLeft' (fun _ ↦ ℝ) (piIndexEquiv n) '' piPolytope (upperFactorPolytopes n) := by
  let e := piIndexEquiv n
  let L : ((Σ _ : Fin n ⊕ Fin n, Fin 2) → ℝ) →ₗ[ℝ] (Fin (4 * n) → ℝ) :=
    LinearEquiv.piCongrLeft' ℝ (fun _ ↦ ℝ) e
  have hL : (L : ((Σ _ : Fin n ⊕ Fin n, Fin 2) → ℝ) → (Fin (4 * n) → ℝ)) =
      Equiv.piCongrLeft' (fun _ ↦ ℝ) e := rfl
  rw [upperPointsY_eq_image_piPolytope, ← hL, ← L.image_convexHull, hL, convexHull_piPolytope]
  congr 2
  ext k
  rcases k with i | i <;> rfl

private lemma vertexSet_convexHull_lowerPointsX (n : ℕ) :
    vertexSet (convexHull ℝ (lowerPointsX n)) = lowerPointsX n :=
  vertexSet_convexHull_of_subset_booleanCube (nonempty_lowerPointsX n)
    (lowerPointsX_subset_booleanCube n)

private lemma vertexSet_convexHull_upperPointsY (n : ℕ) :
    vertexSet (convexHull ℝ (upperPointsY n)) = upperPointsY n :=
  vertexSet_convexHull_of_subset_booleanCube (nonempty_upperPointsY n)
    (upperPointsY_subset_booleanCube n)

private lemma iso_val_eq_block {n : ℕ} {P : Fin n ⊕ Fin n → Set (Fin 2 → ℝ)}
    {u : Fin (4 * n) → ℝ}
    (huV : u ∈ vertexSet (Equiv.piCongrLeft' (fun _ ↦ ℝ) (piIndexEquiv n) '' piPolytope P))
    (k : Fin n ⊕ Fin n) :
    (((polytopeGraphReindexIso (piIndexEquiv n) (piPolytope P)).symm.trans
      (polytopeGraphPiIso P)) ⟨u, huV⟩ k).1 = block n u k := by
  change (fun j ↦ (Equiv.piCongrLeft' (fun _ ↦ ℝ) (piIndexEquiv n)).symm u ⟨k, j⟩) = block n u k
  ext j
  simp [Equiv.piCongrLeft'_apply, block]

private lemma isEdge_convexHull_lowerPointsX_iff {n : ℕ} {u v : Fin (4 * n) → ℝ}
    (hu : u ∈ lowerPointsX n) (hv : v ∈ lowerPointsX n) :
    Convex.IsEdge (convexHull ℝ (lowerPointsX n)) (segment ℝ u v) ↔
      ∃ k : Fin n ⊕ Fin n,
        (∀ k', k' ≠ k → block n u k' = block n v k') ∧
        match k with
        | Sum.inl i => squareAdj (block1 n u i) (block1 n v i)
        | Sum.inr j => simplexAdj (block2 n u j) (block2 n v j) := by
  have huV : u ∈ vertexSet (convexHull ℝ (lowerPointsX n)) :=
    (vertexSet_convexHull_lowerPointsX n).symm ▸ hu
  have hvV : v ∈ vertexSet (convexHull ℝ (lowerPointsX n)) :=
    (vertexSet_convexHull_lowerPointsX n).symm ▸ hv
  rw [convexHull_lowerPointsX] at huV hvV ⊢
  let e := piIndexEquiv n
  let P_pi := piPolytope (lowerFactorPolytopes n)
  let iso :=
    (polytopeGraphReindexIso e P_pi).symm.trans (polytopeGraphPiIso (lowerFactorPolytopes n))
  have hadj_iff : Convex.IsEdge (Equiv.piCongrLeft' (fun _ ↦ ℝ) e '' P_pi) (segment ℝ u v) ↔
      (piBoxProd (fun k ↦ polytopeGraph (lowerFactorPolytopes n k))).Adj
        (iso ⟨u, huV⟩) (iso ⟨v, hvV⟩) := by
    rw [iso.map_rel_iff, polytopeGraph_adj_iff]
    refine ⟨fun h ↦ ⟨fun huv ↦ ?_, h⟩, fun h ↦ h.2⟩
    subst huv
    rw [Convex.isEdge_iff, Convex.isKFace_iff, segment_same, Convex.affineDim_singleton] at h
    omega
  rw [hadj_iff, piBoxProd_adj_iff]
  refine exists_congr fun k ↦ and_congr ?_ ?_
  · refine forall_congr' fun k' ↦ imp_congr_right fun _ ↦ ?_
    rw [Subtype.ext_iff, iso_val_eq_block, iso_val_eq_block]
  · rcases k with i | j
    · rw [polytopeGraph_adj_iff, iso_val_eq_block, iso_val_eq_block]
      dsimp only [block_inl, lowerFactorPolytopes, Sum.elim_inl]
      rw [← isEdge_unitSquareQ_iff (hu.1 i) (hv.1 i)]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
      rw [heq, Convex.isEdge_iff, Convex.isKFace_iff, segment_same,
        Convex.affineDim_singleton] at h
      omega
    · rw [polytopeGraph_adj_iff, iso_val_eq_block, iso_val_eq_block]
      dsimp only [block_inr, lowerFactorPolytopes, Sum.elim_inr]
      rw [← isEdge_stdSimplexDelta_iff (hu.2 j) (hv.2 j)]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
      rw [heq, Convex.isEdge_iff, Convex.isKFace_iff, segment_same,
        Convex.affineDim_singleton] at h
      omega

private lemma isEdge_convexHull_upperPointsY_iff {n : ℕ} {u v : Fin (4 * n) → ℝ}
    (hu : u ∈ upperPointsY n) (hv : v ∈ upperPointsY n) :
    Convex.IsEdge (convexHull ℝ (upperPointsY n)) (segment ℝ u v) ↔
      ∃ k : Fin n ⊕ Fin n,
        (∀ k', k' ≠ k → block n u k' = block n v k') ∧
        match k with
        | Sum.inl i => simplexAdj (block1 n u i) (block1 n v i)
        | Sum.inr j => squareAdj (block2 n u j) (block2 n v j) := by
  have huV : u ∈ vertexSet (convexHull ℝ (upperPointsY n)) :=
    (vertexSet_convexHull_upperPointsY n).symm ▸ hu
  have hvV : v ∈ vertexSet (convexHull ℝ (upperPointsY n)) :=
    (vertexSet_convexHull_upperPointsY n).symm ▸ hv
  rw [convexHull_upperPointsY] at huV hvV ⊢
  let e := piIndexEquiv n
  let P_pi := piPolytope (upperFactorPolytopes n)
  let iso :=
    (polytopeGraphReindexIso e P_pi).symm.trans (polytopeGraphPiIso (upperFactorPolytopes n))
  have hadj_iff : Convex.IsEdge (Equiv.piCongrLeft' (fun _ ↦ ℝ) e '' P_pi) (segment ℝ u v) ↔
      (piBoxProd (fun k ↦ polytopeGraph (upperFactorPolytopes n k))).Adj
        (iso ⟨u, huV⟩) (iso ⟨v, hvV⟩) := by
    rw [iso.map_rel_iff, polytopeGraph_adj_iff]
    refine ⟨fun h ↦ ⟨fun huv ↦ ?_, h⟩, fun h ↦ h.2⟩
    subst huv
    rw [Convex.isEdge_iff, Convex.isKFace_iff, segment_same, Convex.affineDim_singleton] at h
    omega
  rw [hadj_iff, piBoxProd_adj_iff]
  refine exists_congr fun k ↦ and_congr ?_ ?_
  · refine forall_congr' fun k' ↦ imp_congr_right fun _ ↦ ?_
    rw [Subtype.ext_iff, iso_val_eq_block, iso_val_eq_block]
  · rcases k with i | j
    · rw [polytopeGraph_adj_iff, iso_val_eq_block, iso_val_eq_block]
      dsimp only [block_inl, upperFactorPolytopes, Sum.elim_inl]
      rw [← isEdge_stdSimplexDelta_iff (hu.1 i) (hv.1 i)]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
      rw [heq, Convex.isEdge_iff, Convex.isKFace_iff, segment_same,
        Convex.affineDim_singleton] at h
      omega
    · rw [polytopeGraph_adj_iff, iso_val_eq_block, iso_val_eq_block]
      dsimp only [block_inr, upperFactorPolytopes, Sum.elim_inr]
      rw [← isEdge_unitSquareQ_iff (hu.2 j) (hv.2 j)]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
      rw [heq, Convex.isEdge_iff, Convex.isKFace_iff, segment_same,
        Convex.affineDim_singleton] at h
      omega

/-- **Lemma (`lem:same-layer`, lower layer `t = 0`)**: two lower-layer vertices `(u, 0)` and
`(v, 0)` form an edge of `P_n` if and only if `u` and `v` agree in all but one block
`k : Fin n ⊕ Fin n` and are adjacent in `Q` (for `k = Sum.inl i`) or `Δ` (for `k = Sum.inr j`). -/
theorem lemma_same_layer_lower {n : ℕ} {u v : Fin (4 * n) → ℝ}
    (hu : u ∈ lowerPointsX n) (hv : v ∈ lowerPointsX n) :
    Convex.IsEdge (polytopeP n) (segment ℝ (Fin.snoc u 0) (Fin.snoc v 0)) ↔
      ∃ k : Fin n ⊕ Fin n,
        (∀ k', k' ≠ k → block n u k' = block n v k') ∧
        match k with
        | Sum.inl i => squareAdj (block1 n u i) (block1 n v i)
        | Sum.inr j => simplexAdj (block2 n u j) (block2 n v j) :=
  (isEdge_cayleySum_lower_iff (finite_lowerPointsX n) (finite_upperPointsY n)).trans
    (isEdge_convexHull_lowerPointsX_iff hu hv)

/-- **Lemma (`lem:same-layer`, upper layer `t = 1`)**: two upper-layer vertices `(u, 1)` and
`(v, 1)` form an edge of `P_n` if and only if `u` and `v` agree in all but one block
`k : Fin n ⊕ Fin n` and are adjacent in `Δ` (for `k = Sum.inl i`) or `Q` (for `k = Sum.inr j`). -/
theorem lemma_same_layer_upper {n : ℕ} {u v : Fin (4 * n) → ℝ}
    (hu : u ∈ upperPointsY n) (hv : v ∈ upperPointsY n) :
    Convex.IsEdge (polytopeP n) (segment ℝ (Fin.snoc u 1) (Fin.snoc v 1)) ↔
      ∃ k : Fin n ⊕ Fin n,
        (∀ k', k' ≠ k → block n u k' = block n v k') ∧
        match k with
        | Sum.inl i => simplexAdj (block1 n u i) (block1 n v i)
        | Sum.inr j => squareAdj (block2 n u j) (block2 n v j) :=
  (isEdge_cayleySum_upper_iff (finite_lowerPointsX n) (finite_upperPointsY n)).trans
    (isEdge_convexHull_upperPointsY_iff hu hv)

/-- **Corollary (`cor:cross-rule`)**: for `u ∈ X_n` and `v ∈ Y_n`, the cross-layer segment
`[(u, 0), (v, 1)]` is an edge of `P_n` if and only if `(u_i, v_i) ∈ R` and
`(v_{n + j}, u_{n + j}) ∈ R` for all `i, j ∈ Fin n`. -/
theorem corollary_cross_rule {n : ℕ} {u v : Fin (4 * n) → ℝ}
    (hu : u ∈ lowerPointsX n) (hv : v ∈ upperPointsY n) :
    Convex.IsEdge (polytopeP n) (segment ℝ (Fin.snoc u 0) (Fin.snoc v 1)) ↔
      (∀ i : Fin n, compatRelR (block1 n u i) (block1 n v i)) ∧
        (∀ j : Fin n, compatRelR (block2 n v j) (block2 n u j)) := by
  rw [polytopeP_def,
    isEdge_cayleySum_cross_iff (finite_lowerPointsX n) (finite_upperPointsY n) hu hv]
  let e := piIndexEquiv n
  let pull : (Fin (4 * n) → ℝ) → (Σ _ : Fin n ⊕ Fin n, Fin 2) → ℝ := fun x p ↦ x (e p)
  have hpull_inj : Function.Injective pull := fun x y hxy ↦ by
    ext m
    obtain ⟨p, rfl⟩ := e.surjective m
    exact congrFun hxy p
  have hpull_dot : ∀ w x : Fin (4 * n) → ℝ, w ⬝ᵥ x = pull w ⬝ᵥ pull x := fun w x ↦ by
    simp only [dotProduct, pull]
    exact (Equiv.sum_comp e fun m ↦ w m * x m).symm
  have hpull_X :
      ∀ x : Fin (4 * n) → ℝ, x ∈ lowerPointsX n ↔ pull x ∈ piPolytope (lowerFactorVerts n) :=
    fun x ↦ ⟨fun hx k ↦ match k with | Sum.inl i => hx.1 i | Sum.inr j => hx.2 j,
      fun hx ↦ ⟨fun i ↦ hx (Sum.inl i), fun j ↦ hx (Sum.inr j)⟩⟩
  have hpull_Y :
      ∀ y : Fin (4 * n) → ℝ, y ∈ upperPointsY n ↔ pull y ∈ piPolytope (upperFactorVerts n) :=
    fun y ↦ ⟨fun hy k ↦ match k with | Sum.inl i => hy.1 i | Sum.inr j => hy.2 j,
      fun hy ↦ ⟨fun i ↦ hy (Sum.inl i), fun j ↦ hy (Sum.inr j)⟩⟩
  have hblock_iff :
      (∃ w : Fin (4 * n) → ℝ,
        (∀ x ∈ lowerPointsX n, x ≠ u → w ⬝ᵥ x < w ⬝ᵥ u) ∧
        (∀ y ∈ upperPointsY n, y ≠ v → w ⬝ᵥ y < w ⬝ᵥ v)) ↔
      ∀ k : Fin n ⊕ Fin n, ∃ wk : Fin 2 → ℝ,
        (∀ a ∈ lowerFactorVerts n k, a ≠ block n u k → wk ⬝ᵥ a < wk ⬝ᵥ block n u k) ∧
        (∀ b ∈ upperFactorVerts n k, b ≠ block n v k → wk ⬝ᵥ b < wk ⬝ᵥ block n v k) := by
    constructor
    · rintro ⟨w, hwX, hwY⟩
      have hwX' : ∀ z ∈ piPolytope (lowerFactorVerts n), z ≠ pull u →
          pull w ⬝ᵥ z < pull w ⬝ᵥ pull u := by
        intro z hz hne
        let x : Fin (4 * n) → ℝ := fun m ↦ z (e.symm m)
        have hxz : pull x = z := by ext p; simp [pull, x]
        have hxX : x ∈ lowerPointsX n := (hpull_X x).mpr (hxz ▸ hz)
        have hxu : x ≠ u := fun h ↦ hne (hxz ▸ congrArg pull h)
        simpa [hpull_dot, hxz] using hwX x hxX hxu
      have hwY' : ∀ z ∈ piPolytope (upperFactorVerts n), z ≠ pull v →
          pull w ⬝ᵥ z < pull w ⬝ᵥ pull v := by
        intro z hz hne
        let y : Fin (4 * n) → ℝ := fun m ↦ z (e.symm m)
        have hyz : pull y = z := by ext p; simp [pull, y]
        have hyY : y ∈ upperPointsY n := (hpull_Y y).mpr (hyz ▸ hz)
        have hyv : y ≠ v := fun h ↦ hne (hyz ▸ congrArg pull h)
        simpa [hpull_dot, hyz] using hwY y hyY hyv
      have h1 := (unique_max_piPolytope_iff ((hpull_X u).mp hu) (pull w)).mp hwX'
      have h2 := (unique_max_piPolytope_iff ((hpull_Y v).mp hv) (pull w)).mp hwY'
      exact fun k ↦ ⟨block n w k, h1 k, h2 k⟩
    · intro hall
      choose wk hwk using hall
      let w : Fin (4 * n) → ℝ := fun m ↦
        let p := e.symm m
        wk p.1 p.2
      have hw_block : ∀ k : Fin n ⊕ Fin n, (fun j ↦ pull w ⟨k, j⟩) = wk k := fun k ↦ by
        ext j
        simp [pull, w]
      have hwX' : ∀ z ∈ piPolytope (lowerFactorVerts n), z ≠ pull u →
          pull w ⬝ᵥ z < pull w ⬝ᵥ pull u :=
        (unique_max_piPolytope_iff ((hpull_X u).mp hu) (pull w)).mpr fun k ↦ by
          rw [hw_block k]; exact (hwk k).1
      have hwY' : ∀ z ∈ piPolytope (upperFactorVerts n), z ≠ pull v →
          pull w ⬝ᵥ z < pull w ⬝ᵥ pull v :=
        (unique_max_piPolytope_iff ((hpull_Y v).mp hv) (pull w)).mpr fun k ↦ by
          rw [hw_block k]; exact (hwk k).2
      refine ⟨w, fun x hx hxu ↦ ?_, fun y hy hyv ↦ ?_⟩
      · rw [hpull_dot w x, hpull_dot w u]
        exact hwX' (pull x) ((hpull_X x).mp hx) (fun h ↦ hxu (hpull_inj h))
      · rw [hpull_dot w y, hpull_dot w v]
        exact hwY' (pull y) ((hpull_Y y).mp hy) (fun h ↦ hyv (hpull_inj h))
  rw [hblock_iff, Sum.forall]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_)
  · exact lemma_block (hu.1 i) (hv.1 i)
  · rw [← lemma_block (hv.2 j) (hu.2 j)]
    exact exists_congr fun _ ↦ and_comm

end DimensionAndEdges

/-! ### 3. Figure 1 Benchmark Witnesses -/

section Figure1Benchmarks

private lemma cayleySum_CD_cross_iff {c d : Fin 2 → ℝ}
    (hc : c ∈ squareVertsC) (hd : d ∈ simplexVertsD) :
    Convex.IsEdge (cayleySum squareVertsC simplexVertsD)
      (segment ℝ (Fin.snoc c 0) (Fin.snoc d 1)) ↔ compatRelR c d :=
  (isEdge_cayleySum_cross_iff finite_squareVertsC finite_simplexVertsD hc hd).trans
    (lemma_block hc hd)

/-- **Figure 1(a) witness**: in the single-block Cayley sum `C * D`, the five compatible pairs
`(00, 00)`, `(10, 10)`, `(01, 01)`, `(11, 10)`, and `(11, 01)` form cross-layer edges, whereas
`(11, 00)` does not. -/
theorem figure1a_cayleySum_CD_cross_edges :
    Convex.IsEdge (cayleySum squareVertsC simplexVertsD)
      (segment ℝ (Fin.snoc vec00 0) (Fin.snoc vec00 1)) ∧
    Convex.IsEdge (cayleySum squareVertsC simplexVertsD)
      (segment ℝ (Fin.snoc vec10 0) (Fin.snoc vec10 1)) ∧
    Convex.IsEdge (cayleySum squareVertsC simplexVertsD)
      (segment ℝ (Fin.snoc vec01 0) (Fin.snoc vec01 1)) ∧
    Convex.IsEdge (cayleySum squareVertsC simplexVertsD)
      (segment ℝ (Fin.snoc vec11 0) (Fin.snoc vec10 1)) ∧
    Convex.IsEdge (cayleySum squareVertsC simplexVertsD)
      (segment ℝ (Fin.snoc vec11 0) (Fin.snoc vec01 1)) ∧
    ¬ Convex.IsEdge (cayleySum squareVertsC simplexVertsD)
      (segment ℝ (Fin.snoc vec11 0) (Fin.snoc vec00 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (cayleySum_CD_cross_iff (by simp) (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)
  · exact (cayleySum_CD_cross_iff (by simp) (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact (cayleySum_CD_cross_iff (by simp) (by simp)).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact (cayleySum_CD_cross_iff (by simp) (by simp)).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · exact (cayleySum_CD_cross_iff (by simp) (by simp)).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  · rw [cayleySum_CD_cross_iff (by simp) (by simp)]
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · exact vec00_ne_vec11 h.symm
    · exact vec10_ne_vec11 h.symm
    · exact vec01_ne_vec11 h.symm
    · exact vec00_ne_vec10 h
    · exact vec00_ne_vec01 h

/-- **Figure 1(b) witness**: in `P_2`, the lower-layer points `u = (11, 00, 10, 01; 0)` and
`v = (11, 10, 10, 01; 0)` form a same-layer edge changing only block `2` from `00` to `10`. -/
theorem figure1b_same_layer_edge_P2 :
    let u : Fin (4 * 2) → ℝ :=
      mkBlocks 2 (fun i ↦ if i = 0 then vec11 else vec00) (fun i ↦ if i = 0 then vec10 else vec01)
    let v : Fin (4 * 2) → ℝ :=
      mkBlocks 2 (fun i ↦ if i = 0 then vec11 else vec10) (fun i ↦ if i = 0 then vec10 else vec01)
    u ∈ lowerPointsX 2 ∧ v ∈ lowerPointsX 2 ∧
      Convex.IsEdge (polytopeP 2) (segment ℝ (Fin.snoc u 0) (Fin.snoc v 0)) := by
  dsimp only
  set u : Fin (4 * 2) → ℝ :=
    mkBlocks 2 (fun i ↦ if i = 0 then vec11 else vec00) (fun i ↦ if i = 0 then vec10 else vec01)
  set v : Fin (4 * 2) → ℝ :=
    mkBlocks 2 (fun i ↦ if i = 0 then vec11 else vec10) (fun i ↦ if i = 0 then vec10 else vec01)
  have hu : u ∈ lowerPointsX 2 :=
    ⟨fun i ↦ by fin_cases i <;> simp [u], fun i ↦ by fin_cases i <;> simp [u]⟩
  have hv : v ∈ lowerPointsX 2 :=
    ⟨fun i ↦ by fin_cases i <;> simp [v], fun i ↦ by fin_cases i <;> simp [v]⟩
  refine ⟨hu, hv, (lemma_same_layer_lower hu hv).mpr ⟨Sum.inl 1, ?_, ?_⟩⟩
  · rintro (i | i) hne
    · fin_cases i
      · simp [u, v]
      · exact False.elim (hne rfl)
    · fin_cases i <;> simp [u, v]
  · dsimp only
    rw [squareAdj_def]
    simp [u, v, vec00_ne_vec10]

/-- **Figure 1(c) witness**: in `P_2`, `u = (11, 00, 10, 01; 0)` and `v' = (01, 00, 11, 01; 1)`
form a cross-layer edge selecting a compatible pair in every block. -/
theorem figure1c_cross_layer_edge_P2 :
    let u : Fin (4 * 2) → ℝ :=
      mkBlocks 2 (fun i ↦ if i = 0 then vec11 else vec00) (fun i ↦ if i = 0 then vec10 else vec01)
    let v' : Fin (4 * 2) → ℝ :=
      mkBlocks 2 (fun i ↦ if i = 0 then vec01 else vec00) (fun i ↦ if i = 0 then vec11 else vec01)
    u ∈ lowerPointsX 2 ∧ v' ∈ upperPointsY 2 ∧
      Convex.IsEdge (polytopeP 2) (segment ℝ (Fin.snoc u 0) (Fin.snoc v' 1)) := by
  dsimp only
  set u : Fin (4 * 2) → ℝ :=
    mkBlocks 2 (fun i ↦ if i = 0 then vec11 else vec00) (fun i ↦ if i = 0 then vec10 else vec01)
  set v' : Fin (4 * 2) → ℝ :=
    mkBlocks 2 (fun i ↦ if i = 0 then vec01 else vec00) (fun i ↦ if i = 0 then vec11 else vec01)
  have hu : u ∈ lowerPointsX 2 :=
    ⟨fun i ↦ by fin_cases i <;> simp [u], fun i ↦ by fin_cases i <;> simp [u]⟩
  have hv' : v' ∈ upperPointsY 2 :=
    ⟨fun i ↦ by fin_cases i <;> simp [v'], fun i ↦ by fin_cases i <;> simp [v']⟩
  refine ⟨hu, hv', (corollary_cross_rule hu hv').mpr ⟨?_, ?_⟩⟩
  · intro i
    fin_cases i
    · simp only [u, v', block1_mkBlocks]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · simp only [u, v', block1_mkBlocks]
      exact Or.inl ⟨rfl, rfl⟩
  · intro j
    fin_cases j
    · simp only [u, v', block2_mkBlocks]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · simp only [u, v', block2_mkBlocks]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

end Figure1Benchmarks

end Papers.arxiv_2608_01870
