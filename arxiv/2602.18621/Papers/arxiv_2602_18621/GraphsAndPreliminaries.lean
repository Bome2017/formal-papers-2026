module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Smith, "The Sandpile Group of a Cone
   Over a Bi-Coconut Tree", arXiv:2602.18621, https://arxiv.org/abs/2602.18621. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import PaperLib.Combinatorics.MatrixTree.Laplacian
import PaperLib.Combinatorics.SimpleGraph.WheelCriticalGroup
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Graph Families, Sandpile Groups, and Preliminaries

Foundational graph families, sandpile-group presentations, Kirchhoff matrix-tree bridges, leaf
deletion-contraction recurrences, and leaf-generator bounds under standard Lean axioms for
`arXiv:2602.18621v1`: `IsSimpleLeaf`, `leafCount`, `lapMatrixInt`, `sandpileGroup`, `sandpileRank`,
`coneReducedLaplacian`, `coneSandpileGroup`, `coneFullCokernelEquiv`,
`coneSandpileGroupEquivSandpileGroup`, `det_coneReducedLaplacian_eq_card_spanningTree`,
`spanningTreeCount_ofSimpleGraph_coneGraph`, `natCard_sandpileGroup_coneGraph`, `basisCoset`,
`deg_add_one_smul_basisCoset`, `conePlusMultigraph`, `det_coneReducedLaplacian_add_single`,
`spanningTreeCount_cone_tree_leaf`, `spanningTreeCount_conePlus_tree_leaf`,
`closure_leaf_basisCosets_eq_top`, `sandpileRank_coneGraph_le_leafCount_sub_one`, `coconutTree`,
`biCoconutTree`, and `leftCombTree`.

## Source correspondence
Section 1, 4, and 5 setup of `main.tex` (`arXiv:2602.18621v1`,
lines 129–195, 279–375, 2008; `drawing1.tex`–`drawing3.tex`):
`\label{sandpile-group-presentation}`, and
`\label{generators}`.

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2602_18621
open scoped BigOperators Graph Matrix
section Preliminaries
variable {V V₁ V₂ W W₁ W₂ : Type*}

/-! ### 1. Leaves, Sandpile Groups, and Minimum Generator Rank -/
/-- A vertex `v` of a simple graph `G` is a leaf if its neighbor set has cardinality `1`. -/
def IsSimpleLeaf (G : SimpleGraph V) (v : V) : Prop := (G.neighborSet v).ncard = 1
/-- Definitional characterization of `IsSimpleLeaf`. -/
theorem isSimpleLeaf_def (G : SimpleGraph V) (v : V) :
    IsSimpleLeaf G v ↔ (G.neighborSet v).ncard = 1 := by rfl
/-- On a finite simple graph with decidable adjacency, `v` is a leaf iff `G.degree v = 1`. -/
@[simp, grind =] theorem isSimpleLeaf_iff_degree_eq_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : IsSimpleLeaf G v ↔ G.degree v = 1 := by
  have hcoe : ((G.neighborFinset v : Finset V) : Set V) = G.neighborSet v := by ext w; simp
  rw [isSimpleLeaf_def, ← congrArg Set.ncard hcoe, Set.ncard_coe_finset,
    SimpleGraph.card_neighborFinset_eq_degree]
/-- Every leaf vertex `v` of `G` has a unique adjacent neighbor in `G`. -/
theorem IsSimpleLeaf.existsUnique_adj {G : SimpleGraph V} {v : V} (hv : IsSimpleLeaf G v) :
    ∃! w : V, G.Adj v w := by
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hv
  have hmem : w ∈ G.neighborSet v := hw ▸ Set.mem_singleton w
  exact ⟨w, hmem, fun u (hu : u ∈ G.neighborSet v) ↦ Set.mem_singleton_iff.mp (hw ▸ hu)⟩
/-- A vertex `v` of `G` is a leaf if and only if it has a unique neighbor in `G`. -/
theorem isSimpleLeaf_iff_existsUnique_adj {G : SimpleGraph V} {v : V} :
    IsSimpleLeaf G v ↔ ∃! w : V, G.Adj v w := by
  refine ⟨IsSimpleLeaf.existsUnique_adj, fun ⟨w, hvw, huniq⟩ ↦ ?_⟩
  rw [isSimpleLeaf_def, Set.ncard_eq_one]
  exact ⟨w, Set.ext fun u ↦ ⟨fun hu ↦ huniq u hu, fun hu ↦ Set.mem_singleton_iff.mp hu ▸ hvw⟩⟩
/-- Graph isomorphisms preserve leaf vertices. -/
@[simp] theorem isSimpleLeaf_map_iso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    (v : V₁) : IsSimpleLeaf G₂ (e v) ↔ IsSimpleLeaf G₁ v := by
  rw [isSimpleLeaf_iff_existsUnique_adj, isSimpleLeaf_iff_existsUnique_adj]
  refine ⟨fun ⟨w, hvw, huniq⟩ ↦ ⟨e.symm w, e.map_rel_iff.mp (by simpa using hvw), fun u hu ↦
      e.injective (by simpa using huniq (e u) (e.map_rel_iff.mpr hu))⟩,
    fun ⟨w, hvw, huniq⟩ ↦ ⟨e w, e.map_rel_iff.mpr hvw, fun u hu ↦ by
      simpa using congrArg e (huniq (e.symm u) (e.map_rel_iff.mp (by simpa using hu)))⟩⟩
/-- Deleting a leaf vertex from a finite tree with an adjacent vertex yields a tree. -/
theorem isTree_induce_ne_of_isSimpleLeaf [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {ℓ v : V}
    (hℓ : IsSimpleLeaf T ℓ) (hv : T.Adj ℓ v) : (T.induce {x : V | x ≠ ℓ}).IsTree := by
  classical
  let _ := Fintype.ofFinite V
  have hdeg : T.degree ℓ = 1 := (isSimpleLeaf_iff_degree_eq_one T ℓ).mp hℓ
  have hset : ({x : V | x ≠ ℓ} : Set V) = {ℓ}ᶜ := rfl
  have _ : Nonempty {x : V | x ≠ ℓ} := ⟨⟨v, hv.ne.symm⟩⟩
  exact ⟨hset ▸ hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce _⟩
/-- The number of leaf vertices of a simple graph `G`. -/
noncomputable def leafCount (G : SimpleGraph V) : ℕ := {v : V | IsSimpleLeaf G v}.ncard
/-- Definitional formula for `leafCount`. -/
theorem leafCount_def (G : SimpleGraph V) : leafCount G = {v : V | IsSimpleLeaf G v}.ncard := by rfl
/-- On a finite simple graph with decidable adjacency, `leafCount G` counts degree-`1` vertices. -/
theorem leafCount_eq_card_filter [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    leafCount G = (Finset.univ.filter fun v : V ↦ G.degree v = 1).card := by
  rw [leafCount_def, show ({v : V | IsSimpleLeaf G v} : Set V) =
      ↑(Finset.univ.filter fun v : V ↦ G.degree v = 1) by ext v; simp, Set.ncard_coe_finset]
/-- Graph isomorphisms preserve `leafCount`. -/
theorem leafCount_congr_iso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    leafCount G₁ = leafCount G₂ := by
  have himg : e '' {v : V₁ | IsSimpleLeaf G₁ v} = {w : V₂ | IsSimpleLeaf G₂ w} := by
    ext w; refine ⟨by rintro ⟨v, hv, rfl⟩; exact (isSimpleLeaf_map_iso e v).mpr hv, fun hw ↦
      ⟨e.symm w, (isSimpleLeaf_map_iso e (e.symm w)).mp (by simpa using hw), e.apply_symm_apply w⟩⟩
  rw [leafCount_def, leafCount_def, ← himg, Set.ncard_image_of_injective _ e.injective]
/-- The integer combinatorial Laplacian matrix of a finite simple graph `G`. -/
noncomputable def lapMatrixInt [Fintype W] [DecidableEq W] (G : SimpleGraph W) : Matrix W W ℤ := by
  classical exact G.lapMatrix ℤ
/-- Compatibility between `lapMatrixInt G` and `G.lapMatrix ℤ` for any decidable adjacency. -/
theorem lapMatrixInt_eq_lapMatrix [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] : lapMatrixInt G = G.lapMatrix ℤ := by
  ext i j; simp only [lapMatrixInt, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]; congr 1
  · split_ifs with h
    · subst h; congr 1; rw [SimpleGraph.degree, SimpleGraph.degree]; congr 1; ext k; simp
    · rfl
  · split_ifs <;> simp_all
/-- Diagonal entry of `lapMatrixInt G`. -/
@[simp, grind =] theorem lapMatrixInt_apply_diag [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (v : W) : lapMatrixInt G v v = G.degree v := by
  rw [lapMatrixInt_eq_lapMatrix]; simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
/-- Entry of `lapMatrixInt G` at an adjacent pair of vertices. -/
theorem lapMatrixInt_apply_of_adj [Fintype W] [DecidableEq W] (G : SimpleGraph W) {u v : W}
    (h : G.Adj u v) : lapMatrixInt G u v = -1 := by
  classical rw [lapMatrixInt_eq_lapMatrix]
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ h.ne, h]
/-- Entry of `lapMatrixInt G` at distinct non-adjacent vertices. -/
theorem lapMatrixInt_apply_of_ne_of_not_adj [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    {u v : W} (hne : u ≠ v) (h : ¬ G.Adj u v) : lapMatrixInt G u v = 0 := by
  classical rw [lapMatrixInt_eq_lapMatrix]
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ hne, h]
/-- `lapMatrixInt G` is symmetric. -/
theorem lapMatrixInt_isSymm [Fintype W] [DecidableEq W] (G : SimpleGraph W) :
    (lapMatrixInt G).IsSymm := by
  classical rw [lapMatrixInt_eq_lapMatrix]; exact G.isSymm_lapMatrix ℤ
private theorem lapMatrixInt_submatrix_iso [Fintype W₁] [DecidableEq W₁] [Fintype W₂]
    [DecidableEq W₂] {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) :
    (lapMatrixInt G₂).submatrix e.toEquiv e.toEquiv = lapMatrixInt G₁ := by
  classical
  ext i j; rw [Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij; change lapMatrixInt G₂ (e i) (e i) = lapMatrixInt G₁ i i
    rw [lapMatrixInt_apply_diag, lapMatrixInt_apply_diag]; congr 1
    have hc₁ : ((G₁.neighborFinset i : Finset W₁) : Set W₁) = G₁.neighborSet i := by ext; simp
    have hc₂ : ((G₂.neighborFinset (e i) : Finset W₂) : Set W₂) = G₂.neighborSet (e i) := by
      ext; simp
    have himg : e '' G₁.neighborSet i = G₂.neighborSet (e i) := by
      ext w; refine ⟨by rintro ⟨u, hu, rfl⟩; exact e.map_rel_iff.mpr hu, fun hw ↦
        ⟨e.symm w, e.map_rel_iff.mp (by simpa using hw), e.apply_symm_apply w⟩⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← Set.ncard_coe_finset, ← Set.ncard_coe_finset, congrArg Set.ncard hc₁,
      congrArg Set.ncard hc₂, ← himg, Set.ncard_image_of_injective _ e.injective]
  · have heij : e i ≠ e j := fun h ↦ hij (e.injective h)
    change lapMatrixInt G₂ (e i) (e j) = lapMatrixInt G₁ i j
    by_cases hadj : G₁.Adj i j
    · rw [lapMatrixInt_apply_of_adj G₂ (e.map_rel_iff.mpr hadj), lapMatrixInt_apply_of_adj G₁ hadj]
    · rw [lapMatrixInt_apply_of_ne_of_not_adj G₂ heij (fun h ↦ hadj (e.map_rel_iff.mp h)),
        lapMatrixInt_apply_of_ne_of_not_adj G₁ hij hadj]
/-- The sandpile group (critical group) of a finite simple graph `G`. -/
abbrev sandpileGroup [Fintype W] [DecidableEq W] (G : SimpleGraph W) : Type _ :=
  Matrix.intCriticalGroup (lapMatrixInt G)
/-- `sandpileGroup G` is a finite abelian group for every finite simple graph `G`. -/
instance instFiniteSandpileGroup [Fintype W] [DecidableEq W] (G : SimpleGraph W) :
    Finite (sandpileGroup G) := Matrix.finite_intCriticalGroup (lapMatrixInt G)
private def intCriticalGroupCongrEq {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℤ} (h : A = B) :
    Matrix.intCriticalGroup A ≃+ Matrix.intCriticalGroup B := h ▸ AddEquiv.refl _
/-- A graph isomorphism `G₁ ≃g G₂` induces an additive isomorphism between sandpile groups. -/
noncomputable def sandpileGroupCongrIso [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) :
    sandpileGroup G₁ ≃+ sandpileGroup G₂ :=
  (intCriticalGroupCongrEq (lapMatrixInt_submatrix_iso e).symm).trans
    (Matrix.intCriticalGroupEquivSubmatrix e.toEquiv (lapMatrixInt G₂))
/-- A graph isomorphism `G₁ ≃g G₂` lifts canonically to an isomorphism of cone graphs. -/
def coneGraphIso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    SimpleGraph.coneGraph G₁ ≃g SimpleGraph.coneGraph G₂ where
  toEquiv := Equiv.optionCongr e.toEquiv
  map_rel_iff' := by
    intro a b; cases a <;> cases b <;> simp [SimpleGraph.coneGraph_adj, e.map_rel_iff]
/-- The minimum number of generators `μ(G)` of the sandpile group `sandpileGroup G`. -/
noncomputable def sandpileRank [Fintype W] [DecidableEq W] (G : SimpleGraph W) : ℕ :=
  AddGroup.rank (sandpileGroup G)
/-- Definitional equation for `sandpileRank`. -/
theorem sandpileRank_def [Fintype W] [DecidableEq W] (G : SimpleGraph W) :
    sandpileRank G = AddGroup.rank (sandpileGroup G) := by rfl
/-- Additive group isomorphism preserves `sandpileRank`. -/
theorem sandpileRank_congr_addEquiv [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : sandpileGroup G₁ ≃+ sandpileGroup G₂) :
    sandpileRank G₁ = sandpileRank G₂ := AddGroup.rank_congr e
/-- Transporting `sandpileRank G` across an additive equivalence to a finitely generated group. -/
theorem sandpileRank_eq_rank_of_addEquiv [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {H : Type*} [AddGroup H] [AddGroup.FG H] (e : sandpileGroup G ≃+ H) :
    sandpileRank G = AddGroup.rank H := AddGroup.rank_congr e
/-- Graph isomorphism preserves `sandpileRank`. -/
theorem sandpileRank_congr_iso [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) :
    sandpileRank G₁ = sandpileRank G₂ := sandpileRank_congr_addEquiv (sandpileGroupCongrIso e)
private theorem addGroup_rank_le_one_iff_isAddCyclic {A : Type*} [AddGroup A] [AddGroup.FG A] :
    AddGroup.rank A ≤ 1 ↔ IsAddCyclic A := by
  refine ⟨fun hrank ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · obtain ⟨S, hScard, hSgen⟩ := AddGroup.rank_spec A
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hScard.trans_le hrank) with h0 | h1
    · rw [Finset.card_eq_zero] at h0; subst h0
      have _ : Subsingleton A := by simpa [subsingleton_iff_bot_eq_top] using hSgen
      exact isAddCyclic_of_subsingleton
    · obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp h1
      refine ⟨g, fun x ↦ AddSubgroup.mem_zmultiples_iff.mp ?_⟩
      rw [AddSubgroup.zmultiples_eq_closure, ← Finset.coe_singleton, hSgen]; trivial
  · refine (AddGroup.rank_le (S := {g}) ?_).trans (by simp)
    rw [Finset.coe_singleton, ← AddSubgroup.zmultiples_eq_closure, eq_top_iff]
    exact fun x _ ↦ AddSubgroup.mem_zmultiples_iff.mpr (hg x)
/-- `sandpileRank G ≤ 1` if and only if `sandpileGroup G` is cyclic. -/
theorem sandpileRank_le_one_iff [Fintype W] [DecidableEq W] (G : SimpleGraph W) :
    sandpileRank G ≤ 1 ↔ IsAddCyclic (sandpileGroup G) := addGroup_rank_le_one_iff_isAddCyclic
/-- `sandpileRank G = 1` if and only if `sandpileGroup G` is cyclic and nontrivial. -/
theorem sandpileRank_eq_one_iff [Fintype W] [DecidableEq W] (G : SimpleGraph W) :
    sandpileRank G = 1 ↔ IsAddCyclic (sandpileGroup G) ∧ Nontrivial (sandpileGroup G) := by
  rw [sandpileRank_def]
  refine ⟨fun h ↦ ⟨addGroup_rank_le_one_iff_isAddCyclic.mp h.le, ?_⟩, fun ⟨hcyc, _⟩ ↦ ?_⟩
  · rw [← not_subsingleton_iff_nontrivial, ← AddGroup.rank_eq_zero_iff]; omega
  · have hle := addGroup_rank_le_one_iff_isAddCyclic.mpr hcyc
    have hpos := AddGroup.rank_pos (sandpileGroup G); omega

/-! ### 2. Rooted Cone Presentation, Kirchhoff Bridges, and Basis Cosets -/
/-- Reduced Laplacian matrix of `SimpleGraph.coneGraph G` obtained by deleting the apex `none`. -/
noncomputable def coneReducedLaplacian [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Matrix V V ℤ := (lapMatrixInt (SimpleGraph.coneGraph G)).submatrix Option.some Option.some
/-- Definitional formula for `coneReducedLaplacian`. -/
theorem coneReducedLaplacian_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    coneReducedLaplacian G =
      (lapMatrixInt (SimpleGraph.coneGraph G)).submatrix Option.some Option.some := by rfl
private theorem degree_coneGraph_some [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (SimpleGraph.coneGraph G).Adj] (v : V) :
    (SimpleGraph.coneGraph G).degree (some v) = G.degree v + 1 := by
  classical
  have hfin : (SimpleGraph.coneGraph G).neighborFinset (some v) =
      insert none ((G.neighborFinset v).map ⟨Option.some, Option.some_injective V⟩) := by
    ext u; cases u <;> simp [SimpleGraph.coneGraph_adj]
  rw [SimpleGraph.degree, hfin, Finset.card_insert_of_notMem (by simp), Finset.card_map,
    SimpleGraph.degree]
/-- The reduced Laplacian of `coneGraph G` deleting the apex equals `lapMatrixInt G + 1`. -/
theorem coneReducedLaplacian_eq_lapMatrixInt_add_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : coneReducedLaplacian G = lapMatrixInt G + 1 := by
  classical
  ext i j; rw [coneReducedLaplacian_def, Matrix.submatrix_apply, Matrix.add_apply]
  by_cases hij : i = j
  · subst hij; rw [lapMatrixInt_apply_diag, lapMatrixInt_apply_diag, degree_coneGraph_some]; simp
  · have hs : (some i : Option V) ≠ some j := fun h ↦ hij (Option.some.inj h)
    rw [Matrix.one_apply_ne hij, add_zero]
    by_cases hadj : G.Adj i j
    · rw [lapMatrixInt_apply_of_adj _ ((SimpleGraph.coneGraph_adj_some_some G i j).mpr hadj),
        lapMatrixInt_apply_of_adj G hadj]
    · rw [lapMatrixInt_apply_of_ne_of_not_adj _ hs
          (by simpa [SimpleGraph.coneGraph_adj_some_some] using hadj),
        lapMatrixInt_apply_of_ne_of_not_adj G hij hadj]
/-- Diagonal entry of `coneReducedLaplacian G`: `(G.degree v : ℤ) + 1`. -/
@[simp, grind =] theorem coneReducedLaplacian_apply_diag [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    coneReducedLaplacian G v v = (G.degree v : ℤ) + 1 := by
  rw [coneReducedLaplacian_eq_lapMatrixInt_add_one, Matrix.add_apply, lapMatrixInt_apply_diag,
    Matrix.one_apply_eq]
/-- Off-diagonal entry of `coneReducedLaplacian G` at an adjacent pair `(u, v)`. -/
theorem coneReducedLaplacian_apply_of_adj [Fintype V] [DecidableEq V] (G : SimpleGraph V) {u v : V}
    (h : G.Adj u v) : coneReducedLaplacian G u v = -1 := by
  rw [coneReducedLaplacian_eq_lapMatrixInt_add_one, Matrix.add_apply,
    lapMatrixInt_apply_of_adj G h, Matrix.one_apply_ne h.ne, add_zero]
/-- Off-diagonal entry of `coneReducedLaplacian G` at distinct non-adjacent vertices `(u, v)`. -/
theorem coneReducedLaplacian_apply_of_ne_of_not_adj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {u v : V} (hne : u ≠ v) (h : ¬ G.Adj u v) : coneReducedLaplacian G u v = 0 := by
  rw [coneReducedLaplacian_eq_lapMatrixInt_add_one, Matrix.add_apply,
    lapMatrixInt_apply_of_ne_of_not_adj G hne h, Matrix.one_apply_ne hne, add_zero]
/-- `coneReducedLaplacian G` is symmetric. -/
theorem coneReducedLaplacian_isSymm [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (coneReducedLaplacian G).IsSymm := by
  rw [coneReducedLaplacian_eq_lapMatrixInt_add_one]
  exact (lapMatrixInt_isSymm G).add Matrix.isSymm_one
/-- The determinant of `coneReducedLaplacian G` is strictly positive. -/
theorem det_coneReducedLaplacian_pos [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    0 < (coneReducedLaplacian G).det := by
  classical
  rw [coneReducedLaplacian_def, lapMatrixInt_eq_lapMatrix]
  exact SimpleGraph.reducedLaplacian_det_pos _ (SimpleGraph.connected_coneGraph G)
/-- The rooted cone sandpile presentation `ℤ^V / im(coneReducedLaplacian G)`. -/
abbrev coneSandpileGroup [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Type _ :=
  (V → ℤ) ⧸ LinearMap.range (coneReducedLaplacian G).mulVecLin
/-- `coneSandpileGroup G` is finite for every finite simple graph `G`. -/
instance instFiniteConeSandpileGroup [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finite (coneSandpileGroup G) :=
  Matrix.finite_intCokernel_of_det_ne_zero (det_coneReducedLaplacian_pos G).ne'
/-- Splitting of `intCokernel (lapMatrixInt (coneGraph G))` as `coneSandpileGroup G × ℤ`. -/
noncomputable def coneFullCokernelEquiv [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Matrix.intCokernel (lapMatrixInt (SimpleGraph.coneGraph G)) ≃+ coneSandpileGroup G × ℤ := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel (SimpleGraph.coneGraph G).Adj := Classical.decRel _
  have hL := lapMatrixInt_eq_lapMatrix (SimpleGraph.coneGraph G)
  have hLr : coneReducedLaplacian G =
      (((SimpleGraph.coneGraph G).lapMatrix ℤ).submatrix Option.some Option.some) := by
    rw [coneReducedLaplacian_def, hL]
  exact (Submodule.quotEquivOfEq _ _ (by rw [hL])).toAddEquiv.trans <|
    (SimpleGraph.laplacianCokernelEquivReducedProdInt (SimpleGraph.coneGraph G)).trans
      ((Submodule.quotEquivOfEq _ _ (by rw [← hLr])).toAddEquiv.prodCongr (AddEquiv.refl ℤ))
/-- Canonical additive isomorphism `coneSandpileGroup G ≃+ sandpileGroup (coneGraph G)`. -/
noncomputable def coneSandpileGroupEquivSandpileGroup [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : coneSandpileGroup G ≃+ sandpileGroup (SimpleGraph.coneGraph G) := by
  classical
  let _ : DecidableRel (SimpleGraph.coneGraph G).Adj := Classical.decRel _
  have hL := lapMatrixInt_eq_lapMatrix (SimpleGraph.coneGraph G)
  have hLr : coneReducedLaplacian G =
      (((SimpleGraph.coneGraph G).lapMatrix ℤ).submatrix Option.some Option.some) := by
    rw [coneReducedLaplacian_def, hL]
  let e1 : coneSandpileGroup G ≃+
      AddCommGroup.torsion (Matrix.intCokernel ((SimpleGraph.coneGraph G).lapMatrix ℤ)) :=
    (Submodule.quotEquivOfEq _ _ (by rw [hLr])).toAddEquiv.trans
      (SimpleGraph.reducedCokernelEquivTorsion (SimpleGraph.coneGraph G)
        (SimpleGraph.connected_coneGraph G))
  let qEquiv : Matrix.intCokernel ((SimpleGraph.coneGraph G).lapMatrix ℤ) ≃+
      Matrix.intCokernel (lapMatrixInt (SimpleGraph.coneGraph G)) :=
    (Submodule.quotEquivOfEq _ _ (by rw [hL])).toAddEquiv
  exact e1.trans
    { toFun := fun x ↦ ⟨qEquiv x.1, (Matrix.mem_intCriticalGroup_iff_isOfFinAddOrder _ _).mpr
        (qEquiv.toAddMonoidHom.isOfFinAddOrder x.2)⟩
      invFun := fun y ↦ ⟨qEquiv.symm y.1, qEquiv.symm.toAddMonoidHom.isOfFinAddOrder
        ((Matrix.mem_intCriticalGroup_iff_isOfFinAddOrder _ _).mp y.2)⟩
      left_inv := fun x ↦ Subtype.ext (qEquiv.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (qEquiv.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (qEquiv.map_add x.1 y.1) }
private def intCokernelCongrEq {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℤ} (h : A = B) :
    Matrix.intCokernel A ≃+ Matrix.intCokernel B := h ▸ AddEquiv.refl _
private theorem coneReducedLaplacian_submatrix_iso [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    (coneReducedLaplacian G₂).submatrix e.toEquiv e.toEquiv = coneReducedLaplacian G₁ := by
  ext i j; have hL := congrFun (congrFun (lapMatrixInt_submatrix_iso e) i) j
  simp only [Matrix.submatrix_apply] at hL ⊢
  rw [coneReducedLaplacian_eq_lapMatrixInt_add_one, coneReducedLaplacian_eq_lapMatrixInt_add_one,
    Matrix.add_apply, Matrix.add_apply, hL]
  congr 1; simp [Matrix.one_apply, e.injective.eq_iff]
/-- A graph isomorphism `G₁ ≃g G₂` induces an additive isomorphism on `coneSandpileGroup`. -/
noncomputable def coneSandpileGroupCongrIso [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    coneSandpileGroup G₁ ≃+ coneSandpileGroup G₂ :=
  (intCokernelCongrEq (coneReducedLaplacian_submatrix_iso e).symm).trans
    (Matrix.intCokernelEquivSubmatrix e.toEquiv (coneReducedLaplacian G₂))
/-- Generator rank of `sandpileGroup (coneGraph G)` equals `AddGroup.rank (coneSandpileGroup G)`. -/
theorem sandpileRank_coneGraph_eq_rank_coneSandpileGroup [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    sandpileRank (SimpleGraph.coneGraph G) = AddGroup.rank (coneSandpileGroup G) :=
  AddGroup.rank_congr (coneSandpileGroupEquivSandpileGroup G).symm
/-- Cardinality of `coneSandpileGroup G` equals `(coneReducedLaplacian G).det.natAbs`. -/
theorem natCard_coneSandpileGroup_eq_det [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Nat.card (coneSandpileGroup G) = (coneReducedLaplacian G).det.natAbs :=
  Matrix.natCard_intCokernel_of_det_ne_zero (det_coneReducedLaplacian_pos G).ne'
/-- Kirchhoff's matrix-tree identity on `SimpleGraph.SpanningTree` for `coneReducedLaplacian G`. -/
theorem det_coneReducedLaplacian_eq_card_spanningTree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (coneReducedLaplacian G).det = Fintype.card (SimpleGraph.coneGraph G).SpanningTree := by
  classical
  have hmat : coneReducedLaplacian G =
      SimpleGraph.groundedLapMatrix G (fun _ _ ↦ (1 : ℤ)) (fun _ ↦ (1 : ℤ)) := by
    ext i j; by_cases hij : i = j
    · subst hij; rw [coneReducedLaplacian_apply_diag, SimpleGraph.groundedLapMatrix_apply_same]
      simp [SimpleGraph.degree_eq_sum_if_adj G i, SimpleGraph.adj_comm]
    · rw [SimpleGraph.groundedLapMatrix_apply_of_ne _ _ _ hij,
        SimpleGraph.weightedLapMatrix_apply_of_ne _ _ hij]
      by_cases hadj : G.Adj i j
      · simp [hadj, coneReducedLaplacian_apply_of_adj G hadj]
      · simp [hadj, coneReducedLaplacian_apply_of_ne_of_not_adj G hij hadj]
  rw [hmat, SimpleGraph.det_groundedLapMatrix_eq_sum_spanningTree_cone G (fun _ _ ↦ rfl) _]
  have hprod : ∀ T : (SimpleGraph.coneGraph G).SpanningTree,
      (∏ e ∈ T.toSimpleGraph.edgeFinsetClassical,
        SimpleGraph.sym2Weight (SimpleGraph.coneWeight (fun _ _ ↦ (1 : ℤ)) (fun _ ↦ 1)) e) = 1 :=
    fun T ↦ Finset.prod_eq_one fun e he ↦ by
      have he' := (SimpleGraph.mem_edgeFinsetClassical T.toSimpleGraph e).mp he
      induction e using Sym2.ind with | _ u v =>
        rw [SimpleGraph.sym2Weight_mk_of_symm
          (SimpleGraph.coneWeight_symm (fun _ _ ↦ rfl) (fun _ ↦ (1 : ℤ)))]
        cases u <;> cases v
        · exact (T.toSimpleGraph.loopless.irrefl none (T.toSimpleGraph.mem_edgeSet.mp he')).elim
        all_goals rfl
  simp [hprod]
private lemma weightedLaplacian_ofSimpleGraph_one [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (x y : V(Graph.ofSimpleGraph H)) :
    (Graph.ofSimpleGraph H).weightedLaplacian (fun _ ↦ (1 : ℤ)) x y = lapMatrixInt H x.1 y.1 := by
  classical
  let M := Graph.ofSimpleGraph H; have hEfin : E(M).Finite := Set.toFinite E(M)
  by_cases hxy : x = y
  · subst hxy; rw [Graph.weightedLaplacian_apply_self, lapMatrixInt_apply_diag,
      finsum_mem_eq_finite_toFinset_sum _ hEfin]
    have hfilt : (hEfin.toFinset.filter fun e ↦ M.IsNonloopAt e x.1) =
        (H.neighborFinset x.1).map ⟨fun z ↦ s(x.1, z), fun z₁ z₂ h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · exact h2.trans h1⟩ := by
      ext e; induction e using Sym2.ind with | _ u v =>
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_map, H.mem_neighborFinset]
        refine ⟨fun ⟨_, w, _, heq, hadj⟩ ↦ ?_, fun ⟨w, hadj, heq⟩ ↦ ?_⟩
        · have huv : H.Adj u v := hadj
          refine ⟨w, ?_, heq.symm⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact huv.symm
        · have heq' : s(x.1, w) = s(u, v) := heq
          have he : s(u, v) ∈ E(M) := by
            rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj
            · exact hadj.symm
          exact ⟨he, w, hadj.ne.symm, heq'.symm, he⟩
    have hset : (hEfin.toFinset.filter fun e ↦ M.IsNonloopAt e x.1).card = H.degree x.1 := by
      rw [hfilt, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
    rw [← hset, Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  · have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    rw [Graph.weightedLaplacian_apply_of_ne _ _ hxy, finsum_mem_eq_finite_toFinset_sum _ hEfin]
    by_cases hadj : H.Adj x.1 y.1
    · rw [lapMatrixInt_apply_of_adj H hadj, Finset.sum_eq_single s(x.1, y.1) (fun _ _ he ↦ by
          split_ifs with hlk
          · exact absurd hlk.1 he
          · rfl)
        (fun h ↦ absurd (hEfin.mem_toFinset.mpr hadj) h)]
      split_ifs with hlk
      · rfl
      · exact absurd ⟨rfl, hadj⟩ hlk
    · rw [lapMatrixInt_apply_of_ne_of_not_adj H hxy' hadj, Finset.sum_eq_zero, neg_zero]
      intro e _; split_ifs with hlk
      · rcases hlk with ⟨rfl, he⟩; exact absurd he hadj
      · rfl
/-- Equality between `(ofSimpleGraph (coneGraph G)).spanningTreeCount` and `SpanningTree` card. -/
theorem spanningTreeCount_ofSimpleGraph_coneGraph [Fintype V] (G : SimpleGraph V) :
    (Graph.ofSimpleGraph (SimpleGraph.coneGraph G)).spanningTreeCount =
      Fintype.card (SimpleGraph.coneGraph G).SpanningTree := by
  classical
  let M := Graph.ofSimpleGraph (SimpleGraph.coneGraph G)
  have _ : Fintype V(M) := Fintype.ofFinite V(M); have _ : Finite E(M) := Set.toFinite E(M)
  let e : V ≃ {x : V(M) // x ≠ ⟨none, trivial⟩} :=
    { toFun := fun u ↦ ⟨⟨some u, trivial⟩, fun h ↦ nomatch congrArg Subtype.val h⟩
      invFun := fun x ↦ x.1.1.get (Option.isSome_iff_ne_none.mpr fun h ↦ x.2 (Subtype.ext h))
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by
        rcases x with ⟨⟨_ | _, _⟩, hx⟩
        · exact absurd rfl hx
        · rfl }
  have hsub : (M.reducedLaplacian (fun _ ↦ (1 : ℤ)) ⟨none, trivial⟩).submatrix e e =
      coneReducedLaplacian G := by
    ext i j; rw [Matrix.submatrix_apply, Graph.reducedLaplacian_apply,
      weightedLaplacian_ofSimpleGraph_one (SimpleGraph.coneGraph G),
      coneReducedLaplacian_def, Matrix.submatrix_apply]; rfl
  have hdet : (coneReducedLaplacian G).det = (M.spanningTreeCount : ℤ) := by
    rw [← hsub, Matrix.det_submatrix_equiv_self e, Graph.det_reducedLaplacian_one (R := ℤ) M _]
  exact Nat.cast_injective (R := ℤ)
    (hdet.symm.trans (det_coneReducedLaplacian_eq_card_spanningTree G))
/-- Graph isomorphism preserves the spanning-tree count of finite cone graphs. -/
theorem spanningTreeCount_ofSimpleGraph_coneGraph_congr [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    (Graph.ofSimpleGraph (SimpleGraph.coneGraph G₁)).spanningTreeCount =
      (Graph.ofSimpleGraph (SimpleGraph.coneGraph G₂)).spanningTreeCount := by
  classical
  let _ := Fintype.ofFinite V₁; let _ := Fintype.ofFinite V₂
  rw [spanningTreeCount_ofSimpleGraph_coneGraph, spanningTreeCount_ofSimpleGraph_coneGraph]
  exact Nat.cast_injective (R := ℤ) <| by
    rw [← det_coneReducedLaplacian_eq_card_spanningTree G₁,
      ← det_coneReducedLaplacian_eq_card_spanningTree G₂,
      ← coneReducedLaplacian_submatrix_iso e, Matrix.det_submatrix_equiv_self]
/-- Kirchhoff's theorem: `Nat.card (sandpileGroup (coneGraph G))` equals spanning-tree count. -/
theorem natCard_sandpileGroup_coneGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Nat.card (sandpileGroup (SimpleGraph.coneGraph G)) =
      (Graph.ofSimpleGraph (SimpleGraph.coneGraph G)).spanningTreeCount := by
  rw [← Nat.card_congr (coneSandpileGroupEquivSandpileGroup G).toEquiv,
    natCard_coneSandpileGroup_eq_det, spanningTreeCount_ofSimpleGraph_coneGraph]
  have _ := det_coneReducedLaplacian_eq_card_spanningTree G; omega
/-- The image `e_v` of the `v`-th standard basis vector inside `coneSandpileGroup G`. -/
noncomputable def basisCoset [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    coneSandpileGroup G := Submodule.Quotient.mk (Pi.single v 1)
/-- Definitional formula for `basisCoset`. -/
theorem basisCoset_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    basisCoset G v = Submodule.Quotient.mk (Pi.single v 1) := by rfl
/-- Every coset in `coneSandpileGroup G` expands as a `ℤ`-linear combination of `basisCoset G v`. -/
theorem coneSandpileGroup_mk_eq_sum_basisCoset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f : V → ℤ) :
    (Submodule.Quotient.mk f : coneSandpileGroup G) = ∑ v : V, f v • basisCoset G v := by
  conv_lhs => rw [show f = ∑ v : V, f v • Pi.single v (1 : ℤ) by
    ext w; simp [Finset.sum_apply, Pi.single_apply]]
  rw [← Submodule.mkQ_apply, map_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul, basisCoset_def]
/-- The standard basis cosets `{basisCoset G v | v : V}` generate `coneSandpileGroup G`. -/
theorem closure_range_basisCoset [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    AddSubgroup.closure (Set.range (basisCoset G)) = ⊤ := by
  rw [eq_top_iff]; intro x _; obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [coneSandpileGroup_mk_eq_sum_basisCoset]
  exact sum_mem fun v _ ↦ zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self v)) (f v)
/-- Column relation `((G.degree u : ℤ) + 1) • basisCoset G u = ∑ w, basisCoset G w`. -/
theorem deg_add_one_smul_basisCoset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    ((G.degree u : ℤ) + 1) • basisCoset G u = ∑ w ∈ G.neighborFinset u, basisCoset G w := by
  have hcol : coneReducedLaplacian G *ᵥ Pi.single u (1 : ℤ) =
      ((G.degree u : ℤ) + 1) • Pi.single u (1 : ℤ) -
        ∑ w ∈ G.neighborFinset u, Pi.single w (1 : ℤ) := by
    ext z; rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply]
    by_cases hzu : z = u
    · cases hzu; rw [coneReducedLaplacian_apply_diag, Pi.single_eq_same, mul_one,
        Finset.sum_eq_zero (fun w hw ↦ by
          have hne := G.ne_of_adj ((G.mem_neighborFinset u w).mp hw); simp [hne]), sub_zero]
    · rw [Pi.single_eq_of_ne hzu, mul_zero, zero_sub]
      by_cases hadj : G.Adj u z
      · rw [coneReducedLaplacian_apply_of_adj G hadj.symm, Finset.sum_eq_single z
          (fun _ _ hwz ↦ by simp [hwz.symm])
          (fun hz ↦ absurd ((G.mem_neighborFinset u z).mpr hadj) hz), Pi.single_eq_same]
      · rw [coneReducedLaplacian_apply_of_ne_of_not_adj G hzu (fun h ↦ hadj h.symm),
          Finset.sum_eq_zero (fun w hw ↦ by
            have hzw : z ≠ w := fun h ↦ hadj (h ▸ (G.mem_neighborFinset u w).mp hw)
            simp [hzw]), neg_zero]
  have hzero : (Submodule.Quotient.mk (coneReducedLaplacian G *ᵥ Pi.single u 1) :
      coneSandpileGroup G) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨Pi.single u 1, rfl⟩
  rw [hcol, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, ← basisCoset_def,
    show (Submodule.Quotient.mk (∑ w ∈ G.neighborFinset u, Pi.single w (1 : ℤ)) :
        coneSandpileGroup G) = ∑ w ∈ G.neighborFinset u, basisCoset G w by
      rw [← Submodule.mkQ_apply, map_sum]; rfl] at hzero
  exact sub_eq_zero.mp hzero

/-! ### 3. Augmented Cone Multigraph, Leaf Deletion-Contraction, and Leaf Generators -/
/-- Augmented cone multigraph `Cone^{(+v)}(G)` adjoining a second edge `(none, some v)`. -/
def conePlusMultigraph (G : SimpleGraph V) (v : V) : Graph (Option V) (Sym2 (Option V) ⊕ Unit) where
  vertexSet := Set.univ
  IsLink e x y := match e with
    | Sum.inl e₀ => e₀ = s(x, y) ∧ e₀ ∈ (SimpleGraph.coneGraph G).edgeSet
    | Sum.inr () => s(x, y) = s(none, some v)
  edgeSet := (Sum.inl '' (SimpleGraph.coneGraph G).edgeSet) ∪ {Sum.inr ()}
  isLink_symm e _ := ⟨fun _ _ h ↦ by
    cases e with
    | inl _ => exact ⟨h.1.trans Sym2.eq_swap, h.2⟩
    | inr u => cases u; exact Sym2.eq_swap.trans h⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h1 h2 := by
    cases e with
    | inl _ => rcases Sym2.eq_iff.mp (h1.1.symm.trans h2.1) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    | inr u => cases u; rcases Sym2.eq_iff.mp (h1.trans h2.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    cases e with
    | inl e₀ => induction e₀ using Sym2.ind with | _ a b =>
        simp only [Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right,
          Set.mem_singleton_iff, reduceCtorEq, or_false]
        exact ⟨fun h ↦ ⟨a, b, rfl, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩
    | inr u => cases u; simp only [Set.mem_union, Set.mem_image, reduceCtorEq, and_false,
        exists_false, Set.mem_singleton_iff, or_true, true_iff]; exact ⟨none, some v, rfl⟩
  left_mem_of_isLink _ _ _ _ := trivial
/-- Vertex set of `conePlusMultigraph G v`. -/
@[simp, grind =] theorem conePlusMultigraph_vertexSet (G : SimpleGraph V) (v : V) :
    V(conePlusMultigraph G v) = Set.univ := by rfl
/-- Edge set of `conePlusMultigraph G v`. -/
@[simp, grind =] theorem conePlusMultigraph_edgeSet (G : SimpleGraph V) (v : V) :
    E(conePlusMultigraph G v) = (Sum.inl '' (SimpleGraph.coneGraph G).edgeSet) ∪ {Sum.inr ()} := by
  rfl
/-- Link relation on base-cone edges `Sum.inl e₀` in `conePlusMultigraph G v`. -/
@[simp, grind =] theorem conePlusMultigraph_isLink_inl (G : SimpleGraph V) (v : V)
    (e₀ : Sym2 (Option V)) (x y : Option V) :
    (conePlusMultigraph G v).IsLink (Sum.inl e₀) x y ↔
      e₀ = s(x, y) ∧ e₀ ∈ (SimpleGraph.coneGraph G).edgeSet := by rfl
/-- Link relation on the parallel edge `Sum.inr u` in `conePlusMultigraph G v`. -/
@[simp, grind =] theorem conePlusMultigraph_isLink_inr (G : SimpleGraph V) (v : V) (u : Unit)
    (x y : Option V) :
    (conePlusMultigraph G v).IsLink (Sum.inr u) x y ↔ s(x, y) = s(none, some v) := by cases u; rfl
/-- `conePlusMultigraph G v` has no self-loops. -/
instance instLooplessConePlusMultigraph (G : SimpleGraph V) (v : V) :
    (conePlusMultigraph G v).Loopless where
  not_isLoopAt e x h := by
    cases e with
    | inl _ => rw [Graph.IsLoopAt, conePlusMultigraph_isLink_inl] at h
               exact (SimpleGraph.coneGraph G).loopless.irrefl x
                 ((SimpleGraph.coneGraph G).mem_edgeSet.mp (h.1 ▸ h.2))
    | inr u => cases u; rw [Graph.IsLoopAt, conePlusMultigraph_isLink_inr, Sym2.eq_iff] at h
               rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact nomatch h1.symm.trans h2
/-- Theorem alias for looplessness of `conePlusMultigraph G v`. -/
theorem conePlusMultigraph_loopless (G : SimpleGraph V) (v : V) :
    (conePlusMultigraph G v).Loopless := inferInstance
/-- `conePlusMultigraph G v` is connected for every graph `G` and vertex `v`. -/
theorem conePlusMultigraph_connected (G : SimpleGraph V) (v : V) :
    (conePlusMultigraph G v).Connected := by
  rw [Graph.connected_iff_forall_reachable]; refine ⟨⟨none, trivial⟩, fun x y _ _ ↦ ?_⟩
  have hnone : ∀ z : Option V, (conePlusMultigraph G v).Reachable none z := fun
    | none => Graph.Reachable.refl trivial
    | some u => (show (conePlusMultigraph G v).IsLink (Sum.inl s(none, some u)) none (some u) from
        ⟨rfl, SimpleGraph.coneGraph_adj_none_some G u⟩).reachable
  exact (hnone x).symm.trans (hnone y)
/-- The set of edges linking `none` and `some v` in `conePlusMultigraph G v` has two elements. -/
theorem setOf_isLink_conePlusMultigraph_none_self (G : SimpleGraph V) (v : V) :
    {e | (conePlusMultigraph G v).IsLink e none (some v)} =
      {Sum.inl s(none, some v), Sum.inr ()} := by
  ext (e₀ | ⟨⟩)
  · simp only [Set.mem_ofPred_eq, conePlusMultigraph_isLink_inl, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, or_false]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ SimpleGraph.coneGraph_adj_none_some G v⟩⟩
  · simp
/-- Edge multiplicity between `none` and `some v` in `conePlusMultigraph G v` equals `2`. -/
theorem ncard_isLink_conePlusMultigraph_none_self (G : SimpleGraph V) (v : V) :
    {e | (conePlusMultigraph G v).IsLink e none (some v)}.ncard = 2 := by
  rw [setOf_isLink_conePlusMultigraph_none_self, Set.ncard_pair (by simp)]
/-- For `w ≠ v`, `Sum.inl s(none, some w)` is the unique edge linking `none` and `some w`. -/
theorem setOf_isLink_conePlusMultigraph_none_of_ne (G : SimpleGraph V) {v w : V} (hw : w ≠ v) :
    {e | (conePlusMultigraph G v).IsLink e none (some w)} = {Sum.inl s(none, some w)} := by
  ext (e₀ | ⟨⟩)
  · simp only [Set.mem_ofPred_eq, conePlusMultigraph_isLink_inl, Set.mem_singleton_iff,
      Sum.inl.injEq]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ SimpleGraph.coneGraph_adj_none_some G w⟩⟩
  · simp only [Set.mem_ofPred_eq, conePlusMultigraph_isLink_inr, Sym2.eq_iff,
      Set.mem_singleton_iff, reduceCtorEq, iff_false]
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact hw (Option.some.inj h)
    · nomatch h
/-- For `w ≠ v`, edge multiplicity between `none` and `some w` in `conePlusMultigraph` is `1`. -/
theorem ncard_isLink_conePlusMultigraph_none_of_ne (G : SimpleGraph V) {v w : V} (hw : w ≠ v) :
    {e | (conePlusMultigraph G v).IsLink e none (some w)}.ncard = 1 := by
  rw [setOf_isLink_conePlusMultigraph_none_of_ne G hw, Set.ncard_singleton]
/-- Kirchhoff's matrix-tree determinant formula for `conePlusMultigraph G v`. -/
theorem det_coneReducedLaplacian_add_single [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) : (coneReducedLaplacian G + Matrix.single v v 1).det =
      ((conePlusMultigraph G v).spanningTreeCount : ℤ) := by
  classical
  let M := conePlusMultigraph G v; let M₀ := Graph.ofSimpleGraph (SimpleGraph.coneGraph G)
  have _ : Fintype V(M) := Fintype.ofFinite V(M); have hE₀fin : E(M₀).Finite := Set.toFinite E(M₀)
  have _ : Finite E(M) := ((hE₀fin.image Sum.inl).union (Set.finite_singleton _)).to_subtype
  let v₀ : V(M) := ⟨none, trivial⟩
  let e : V ≃ {x : V(M) // x ≠ v₀} :=
    { toFun := fun u ↦ ⟨⟨some u, trivial⟩, fun h ↦ nomatch congrArg Subtype.val h⟩
      invFun := fun x ↦ x.1.1.get (Option.isSome_iff_ne_none.mpr fun h ↦ x.2 (Subtype.ext h))
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by
        rcases x with ⟨⟨_ | _, _⟩, hx⟩
        · exact absurd rfl hx
        · rfl }
  have hsub : (M.reducedLaplacian (fun _ ↦ (1 : ℤ)) v₀).submatrix e e =
      coneReducedLaplacian G + Matrix.single v v 1 := by
    ext i j; rw [Matrix.submatrix_apply, Graph.reducedLaplacian_apply, Matrix.add_apply]
    have hsplit : E(M) = (Sum.inl '' E(M₀)) ∪ {Sum.inr ()} := rfl
    have hdisj : Disjoint (Sum.inl '' E(M₀) : Set (Sym2 (Option V) ⊕ Unit)) {Sum.inr ()} := by
      simp [Set.disjoint_singleton_right]
    by_cases hij : i = j
    · subst hij
      change M.weightedLaplacian (fun _ ↦ (1 : ℤ)) ⟨some i, trivial⟩ ⟨some i, trivial⟩ = _
      rw [Graph.weightedLaplacian_apply_self, hsplit,
        finsum_mem_union hdisj (hE₀fin.image Sum.inl) (Set.finite_singleton _),
        finsum_mem_image Sum.inl_injective.injOn, finsum_mem_singleton]
      have hsum₀ : (∑ᶠ a ∈ E(M₀), @ite ℤ (M.IsNonloopAt (Sum.inl a) (some i))
            (Classical.propDecidable _) 1 0) = coneReducedLaplacian G i i := by
        have h1 := weightedLaplacian_ofSimpleGraph_one (SimpleGraph.coneGraph G)
          ⟨some i, trivial⟩ ⟨some i, trivial⟩
        rw [Graph.weightedLaplacian_apply_self] at h1
        rw [coneReducedLaplacian_def, Matrix.submatrix_apply, ← h1]; rfl
      have hinr : M.IsNonloopAt (Sum.inr ()) (some i) ↔ i = v := by
        refine ⟨fun ⟨y, _, hy⟩ ↦ ?_, fun hiv ↦ ⟨none, by simp, ?_⟩⟩
        · change s(some i, y) = s(none, some v) at hy
          rcases Sym2.eq_iff.mp hy with ⟨h1, _⟩ | ⟨h1, _⟩
          · nomatch h1
          · exact Option.some.inj h1
        · change s(some i, none) = s(none, some v); rw [hiv, Sym2.eq_swap]
      rw [hsum₀]; by_cases hiv : i = v
      · subst hiv; simp [hinr, Matrix.single]
      · simp [hinr, hiv, Ne.symm hiv, Matrix.single]
    · have hs : (⟨some i, trivial⟩ : V(M)) ≠ ⟨some j, trivial⟩ :=
        fun h ↦ hij (Option.some.inj (congrArg Subtype.val h))
      change M.weightedLaplacian (fun _ ↦ (1 : ℤ)) ⟨some i, trivial⟩ ⟨some j, trivial⟩ = _
      rw [Graph.weightedLaplacian_apply_of_ne _ _ hs, hsplit,
        finsum_mem_union hdisj (hE₀fin.image Sum.inl) (Set.finite_singleton _),
        finsum_mem_image Sum.inl_injective.injOn, finsum_mem_singleton]
      have hinr : ¬ M.IsLink (Sum.inr ()) (some i) (some j) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [nomatch h1; nomatch h2]
      have h1 := weightedLaplacian_ofSimpleGraph_one (SimpleGraph.coneGraph G)
        ⟨some i, trivial⟩ ⟨some j, trivial⟩
      rw [Graph.weightedLaplacian_apply_of_ne _ _
        (fun h ↦ hij (Option.some.inj (congrArg Subtype.val h)))] at h1
      have h0 : (Matrix.single v v (1 : ℤ)) i j = 0 := by
        simp only [Matrix.single, Matrix.of_apply]
        exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hij
      simp only [hinr, ↓reduceIte, add_zero, h0]
      rw [coneReducedLaplacian_def, Matrix.submatrix_apply, ← h1]; rfl
  rw [← hsub, Matrix.det_submatrix_equiv_self e, Graph.det_reducedLaplacian_one (R := ℤ) M v₀]
/-- Spanning-tree count of `conePlusMultigraph` is invariant under `e : G₁ ≃g G₂`. -/
theorem spanningTreeCount_conePlusMultigraph_congr [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (v : V₁) :
    (conePlusMultigraph G₁ v).spanningTreeCount =
      (conePlusMultigraph G₂ (e v)).spanningTreeCount := by
  classical
  let _ := Fintype.ofFinite V₁; let _ := Fintype.ofFinite V₂; refine Nat.cast_injective (R := ℤ) ?_
  rw [← det_coneReducedLaplacian_add_single G₁ v, ← det_coneReducedLaplacian_add_single G₂ (e v)]
  have hmat : (coneReducedLaplacian G₂ + Matrix.single (e v) (e v) (1 : ℤ)).submatrix
      e.toEquiv e.toEquiv = coneReducedLaplacian G₁ + Matrix.single v v 1 := by
    ext i j; have hL := congrFun (congrFun (coneReducedLaplacian_submatrix_iso e) i) j
    simp only [Matrix.submatrix_apply, Matrix.add_apply] at hL ⊢
    rw [hL]; congr 1; simp [Matrix.single, e.injective.eq_iff]
  rw [← hmat, Matrix.det_submatrix_equiv_self]
private lemma det_add_single_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (i : ι) :
    (A + Matrix.single i i (1 : ℤ)).det =
      A.det + (A.submatrix (Subtype.val : {x : ι // x ≠ i} → ι)
        (Subtype.val : {x : ι // x ≠ i} → ι)).det := by
  let B : Matrix ι ι ℤ := A + Matrix.single i i 1
  let sub : {x : ι // x ≠ i} → ι := Subtype.val
  have hsub : B.submatrix sub sub = A.submatrix sub sub := by
    ext x y; simp [B, sub, Matrix.single, x.2.symm]
  have hrow : (fun j : {x : ι // x ≠ i} ↦ B i j.1) = fun j ↦ A i j.1 := by
    ext j; simp [B, Matrix.single, j.2.symm]
  have hcol : (fun k : {x : ι // x ≠ i} ↦ B k.1 i) = fun k ↦ A k.1 i := by
    ext k; simp [B, Matrix.single, k.2.symm]
  have hdiag : B i i = A i i + 1 := by simp [B]
  have h1 := Matrix.det_eq_submatrix_ne_mul_sub B i
  have h2 := Matrix.det_eq_submatrix_ne_mul_sub A i
  change B.det = (B.submatrix sub sub).det * B i i -
    (fun j : {x : ι // x ≠ i} ↦ B i j.1) ⬝ᵥ
      ((B.submatrix sub sub).adjugate *ᵥ fun k : {x : ι // x ≠ i} ↦ B k.1 i) at h1
  rw [hsub, hdiag, hrow, hcol] at h1; linarith [h1, h2]
private lemma coneReducedLaplacian_leaf_setup [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {ℓ v : V} (hℓ : IsSimpleLeaf T ℓ) (hv : T.Adj ℓ v) :
    coneReducedLaplacian T ℓ ℓ = 2 ∧
      (fun j : {x : V // x ≠ ℓ} ↦ coneReducedLaplacian T ℓ j.1) =
        -Pi.single (⟨v, hv.ne.symm⟩ : {x : V | x ≠ ℓ}) 1 ∧
      (fun i : {x : V // x ≠ ℓ} ↦ coneReducedLaplacian T i.1 ℓ) =
        -Pi.single (⟨v, hv.ne.symm⟩ : {x : V | x ≠ ℓ}) 1 ∧
      (coneReducedLaplacian T).submatrix
          (Subtype.val : {x : V // x ≠ ℓ} → V) (Subtype.val : {x : V // x ≠ ℓ} → V) =
        coneReducedLaplacian (T.induce {x : V | x ≠ ℓ}) +
          Matrix.single (⟨v, hv.ne.symm⟩ : {x : V | x ≠ ℓ}) ⟨v, hv.ne.symm⟩ 1 := by
  classical
  have _ := hT.isAcyclic; let v' : {x : V | x ≠ ℓ} := ⟨v, hv.ne.symm⟩
  let T' := T.induce {x : V | x ≠ ℓ}
  obtain ⟨u₀, _, huniq⟩ := hℓ.existsUnique_adj; have hvu₀ : v = u₀ := huniq v hv
  have hdiag : coneReducedLaplacian T ℓ ℓ = 2 := by
    rw [coneReducedLaplacian_apply_diag, (isSimpleLeaf_iff_degree_eq_one T ℓ).mp hℓ]; norm_num
  have hrow : (fun j : {x : V // x ≠ ℓ} ↦ coneReducedLaplacian T ℓ j.1) = -Pi.single v' 1 := by
    ext j; by_cases hj : j = v'
    · subst hj; rw [coneReducedLaplacian_apply_of_adj T hv, Pi.neg_apply, Pi.single_eq_same]
    · have hjv : j.1 ≠ v := fun h ↦ hj (Subtype.ext h)
      rw [coneReducedLaplacian_apply_of_ne_of_not_adj T j.2.symm
          (fun hadj ↦ hjv ((huniq j.1 hadj).trans hvu₀.symm)), Pi.neg_apply,
        Pi.single_eq_of_ne hj, neg_zero]
  have hcol : (fun i : {x : V // x ≠ ℓ} ↦ coneReducedLaplacian T i.1 ℓ) = -Pi.single v' 1 :=
    funext fun i ↦ ((coneReducedLaplacian_isSymm T).apply ℓ i.1).trans (congrFun hrow i)
  have hnb_erase : ∀ u : {x : V | x ≠ ℓ},
      (T'.neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ =
        (T.neighborFinset u.1).erase ℓ := fun u ↦ by
    ext z; simp only [Finset.mem_map, T'.mem_neighborFinset, Finset.mem_erase,
      T.mem_neighborFinset, Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩, fun ⟨hz, hadj⟩ ↦ ⟨⟨z, hz⟩, hadj, rfl⟩⟩
  have hsub : (coneReducedLaplacian T).submatrix
      (Subtype.val : {x : V // x ≠ ℓ} → V) (Subtype.val : {x : V // x ≠ ℓ} → V) =
      coneReducedLaplacian T' + Matrix.single v' v' 1 := by
    ext x y; rw [Matrix.submatrix_apply, Matrix.add_apply]
    by_cases hxy : x = y
    · subst hxy; rw [coneReducedLaplacian_apply_diag, coneReducedLaplacian_apply_diag]
      by_cases hxv : x = v'
      · subst hxv
        have hdegv : T.degree v = T'.degree v' + 1 := by
          have hmem : ℓ ∈ T.neighborFinset v := (T.mem_neighborFinset v ℓ).mpr hv.symm
          have hc := congrArg Finset.card (hnb_erase v')
          rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
            Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree] at hc
          have hpos : 1 ≤ T.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨ℓ, hmem⟩
          change T.degree v = T'.degree v' + 1; omega
        rw [show (v' : V) = v from rfl, hdegv, Matrix.single_apply_same]; push_cast; ring
      · have hnmem : ℓ ∉ T.neighborFinset x.1 := fun hm ↦
          hxv (Subtype.ext ((huniq x.1 ((T.mem_neighborFinset x.1 ℓ).mp hm).symm).trans hvu₀.symm))
        have hc := congrArg Finset.card (hnb_erase x)
        rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
          Finset.erase_eq_of_notMem hnmem, SimpleGraph.card_neighborFinset_eq_degree] at hc
        have hs0 : (Matrix.single v' v' (1 : ℤ)) x x = 0 := by simp [Matrix.single, Ne.symm hxv]
        rw [← hc, hs0, add_zero]
    · have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      have hs0 : (Matrix.single v' v' (1 : ℤ)) x y = 0 := by
        simp only [Matrix.single, Matrix.of_apply]
        exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hxy
      rw [hs0, add_zero]
      by_cases hadj : T'.Adj x y
      · exact (coneReducedLaplacian_apply_of_adj T (show T.Adj x.1 y.1 from hadj)).trans
          (coneReducedLaplacian_apply_of_adj T' hadj).symm
      · exact (coneReducedLaplacian_apply_of_ne_of_not_adj T hxy' hadj).trans
          (coneReducedLaplacian_apply_of_ne_of_not_adj T' hxy hadj).symm
  exact ⟨hdiag, hrow, hcol, hsub⟩
/-- Leaf deletion-contraction recurrence for `SimpleGraph.coneGraph T` at a leaf `ℓ`. -/
theorem spanningTreeCount_cone_tree_leaf [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {ℓ v : V}
    (hℓ : IsSimpleLeaf T ℓ) (hv : T.Adj ℓ v) :
    (Graph.ofSimpleGraph (SimpleGraph.coneGraph T)).spanningTreeCount =
      (Graph.ofSimpleGraph (SimpleGraph.coneGraph (T.induce {x : V | x ≠ ℓ}))).spanningTreeCount +
        (conePlusMultigraph (T.induce {x : V | x ≠ ℓ}) ⟨v, hv.ne.symm⟩).spanningTreeCount := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨hdiag, hrow, hcol, hsub⟩ := coneReducedLaplacian_leaf_setup hT hℓ hv
  let v' : {x : V | x ≠ ℓ} := ⟨v, hv.ne.symm⟩; let T' := T.induce {x : V | x ≠ ℓ}
  let N := coneReducedLaplacian T' + Matrix.single v' v' 1
  let subN : {y : {x : V | x ≠ ℓ} // y ≠ v'} → {x : V | x ≠ ℓ} := Subtype.val
  have hNsub : N.submatrix subN subN = (coneReducedLaplacian T').submatrix subN subN := by
    ext x y; simp [N, subN, Matrix.single, x.2.symm]
  have hadj_N : N.adjugate v' v' = N.det - (coneReducedLaplacian T').det := by
    have h1 := Matrix.adjugate_apply_self_eq_det_submatrix_ne N v'
    change N.adjugate v' v' = (N.submatrix subN subN).det at h1
    rw [h1, hNsub]; linarith [det_add_single_self (coneReducedLaplacian T') v']
  let subV : {x : V // x ≠ ℓ} → V := Subtype.val
  have hexp := Matrix.det_eq_submatrix_ne_mul_sub (coneReducedLaplacian T) ℓ
  have hsub_det : ((coneReducedLaplacian T).submatrix subV subV).det = N.det :=
    congrArg Matrix.det hsub
  have hsub_adj : ((coneReducedLaplacian T).submatrix subV subV).adjugate = N.adjugate :=
    congrArg Matrix.adjugate hsub
  have hquad : (fun j : {x : V // x ≠ ℓ} ↦ coneReducedLaplacian T ℓ j.1) ⬝ᵥ
      (((coneReducedLaplacian T).submatrix subV subV).adjugate *ᵥ
        fun i : {x : V // x ≠ ℓ} ↦ coneReducedLaplacian T i.1 ℓ) = N.adjugate v' v' := by
    rw [hrow, hcol, hsub_adj]; simp [Matrix.mulVec_neg, Matrix.mulVec_single]; rfl
  have hdetT : (coneReducedLaplacian T).det = (coneReducedLaplacian T').det + N.det := by
    change (coneReducedLaplacian T).det = ((coneReducedLaplacian T).submatrix subV subV).det *
        coneReducedLaplacian T ℓ ℓ -
      (fun j : {x : V // x ≠ ℓ} ↦ coneReducedLaplacian T ℓ j.1) ⬝ᵥ
        (((coneReducedLaplacian T).submatrix subV subV).adjugate *ᵥ
          fun i : {x : V // x ≠ ℓ} ↦ coneReducedLaplacian T i.1 ℓ) at hexp
    rw [hsub_det, hdiag, hquad, hadj_N] at hexp; linarith
  rw [det_coneReducedLaplacian_eq_card_spanningTree T,
    ← spanningTreeCount_ofSimpleGraph_coneGraph T,
    det_coneReducedLaplacian_eq_card_spanningTree T',
    ← spanningTreeCount_ofSimpleGraph_coneGraph T',
    det_coneReducedLaplacian_add_single T' v'] at hdetT
  exact_mod_cast hdetT
/-- Leaf deletion-contraction recurrence for `conePlusMultigraph T ℓ` at a leaf `ℓ`. -/
theorem spanningTreeCount_conePlus_tree_leaf [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {ℓ v : V} (hℓ : IsSimpleLeaf T ℓ) (hv : T.Adj ℓ v) :
    (conePlusMultigraph T ℓ).spanningTreeCount =
      (Graph.ofSimpleGraph (SimpleGraph.coneGraph T)).spanningTreeCount +
        (conePlusMultigraph (T.induce {x : V | x ≠ ℓ}) ⟨v, hv.ne.symm⟩).spanningTreeCount := by
  classical
  let _ := Fintype.ofFinite V; obtain ⟨_, _, _, hsub⟩ := coneReducedLaplacian_leaf_setup hT hℓ hv
  let v' : {x : V | x ≠ ℓ} := ⟨v, hv.ne.symm⟩
  have hdet : (coneReducedLaplacian T + Matrix.single ℓ ℓ 1).det = (coneReducedLaplacian T).det +
        (coneReducedLaplacian (T.induce {x : V | x ≠ ℓ}) + Matrix.single v' v' 1).det := by
    linarith [det_add_single_self (coneReducedLaplacian T) ℓ, congrArg Matrix.det hsub]
  rw [det_coneReducedLaplacian_add_single T ℓ, det_coneReducedLaplacian_eq_card_spanningTree T,
    ← spanningTreeCount_ofSimpleGraph_coneGraph T,
    det_coneReducedLaplacian_add_single (T.induce {x : V | x ≠ ℓ}) v'] at hdet
  exact_mod_cast hdet
private lemma unique_parent_of_isTree {T : SimpleGraph V} (hT : T.IsTree) (v₁ x y₁ y₂ : V)
    (h₁ : T.Adj x y₁) (h₂ : T.Adj x y₂) (hd₁ : T.dist v₁ x = T.dist v₁ y₁ + 1)
    (hd₂ : T.dist v₁ x = T.dist v₁ y₂ + 1) : y₁ = y₂ := by
  classical
  obtain ⟨p₁, hp₁, hl₁⟩ := hT.connected.exists_path_of_dist v₁ y₁
  obtain ⟨p₂, hp₂, hl₂⟩ := hT.connected.exists_path_of_dist v₁ y₂
  have hx₁ : x ∉ p₁.support := fun hx ↦ by
    have := SimpleGraph.dist_le (p₁.takeUntil x hx)
    have := p₁.length_takeUntil_lt_length hx (by rintro rfl; omega); omega
  have hx₂ : x ∉ p₂.support := fun hx ↦ by
    have := SimpleGraph.dist_le (p₂.takeUntil x hx)
    have := p₂.length_takeUntil_lt_length hx (by rintro rfl; omega); omega
  have heq : p₁.concat h₁.symm = p₂.concat h₂.symm :=
    Subtype.ext_iff.mp ((hT.isAcyclic.subsingleton_path v₁ x).elim
      ⟨_, hp₁.concat hx₁ h₁.symm⟩ ⟨_, hp₂.concat hx₂ h₂.symm⟩)
  have hrev := congrArg SimpleGraph.Walk.reverse heq
  simp only [SimpleGraph.Walk.reverse_concat] at hrev; exact (SimpleGraph.Walk.cons.inj hrev).1
/-- `coneSandpileGroup T` is generated by leaf cosets `{basisCoset T v | v ≠ v₁}`. -/
theorem closure_leaf_basisCosets_eq_top [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {v₁ : V} (hv₁ : IsSimpleLeaf T v₁) :
    AddSubgroup.closure (basisCoset T '' {v : V | IsSimpleLeaf T v ∧ v ≠ v₁}) = ⊤ := by
  classical
  set H : AddSubgroup (coneSandpileGroup T) :=
    AddSubgroup.closure (basisCoset T '' {v : V | IsSimpleLeaf T v ∧ v ≠ v₁})
  have hdist_lt : ∀ u : V, T.dist v₁ u < Fintype.card V := fun u ↦ by
    obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist v₁ u
    have hnodup := hp.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support, hlen] at hnodup; omega
  have hmem : ∀ m : ℕ, ∀ u : V, Fintype.card V - T.dist v₁ u = m → basisCoset T u ∈ H := by
    intro m; induction m using Nat.strong_induction_on with | _ m ih =>
      intro u hm; by_cases hleaf_ne : IsSimpleLeaf T u ∧ u ≠ v₁
      · exact AddSubgroup.subset_closure ⟨u, hleaf_ne, rfl⟩
      · have hex_child : ∃ w : V, T.Adj u w ∧ T.dist v₁ w = T.dist v₁ u + 1 := by
          by_cases huv₁ : u = v₁
          · subst huv₁; obtain ⟨w, hvw, _⟩ := hv₁.existsUnique_adj
            exact ⟨w, hvw, by simp [SimpleGraph.dist_eq_one_iff_adj.mpr hvw]⟩
          · have hdeg_ne_one : T.degree u ≠ 1 :=
              fun hd ↦ hleaf_ne ⟨(isSimpleLeaf_iff_degree_eq_one T u).mpr hd, huv₁⟩
            have hdeg_pos : 0 < T.degree u := by
              obtain ⟨p, _, _⟩ := hT.connected.exists_path_of_dist u v₁
              cases p with
              | nil => exact absurd rfl huv₁
              | @cons _ w _ hadj _ =>
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨w, (T.mem_neighborFinset u w).mpr hadj⟩
            have htwo : 1 < (T.neighborFinset u).card := by
              rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
            obtain ⟨y₁, hy₁, y₂, hy₂, hy₁₂⟩ := Finset.one_lt_card.mp htwo
            have hadj₁ : T.Adj u y₁ := (T.mem_neighborFinset u y₁).mp hy₁
            have hadj₂ : T.Adj u y₂ := (T.mem_neighborFinset u y₂).mp hy₂
            rcases hT.dist_eq_dist_add_one_of_adj v₁ hadj₁ with hd₁ | hd₁
            · rcases hT.dist_eq_dist_add_one_of_adj v₁ hadj₂ with hd₂ | hd₂
              · exact absurd (unique_parent_of_isTree hT v₁ u y₁ y₂ hadj₁ hadj₂ hd₁ hd₂) hy₁₂
              · exact ⟨y₂, hadj₂, hd₂⟩
            · exact ⟨y₁, hadj₁, hd₁⟩
        obtain ⟨w, huw, hdw⟩ := hex_child
        have hw_mem : basisCoset T w ∈ H := ih _ (by have := hdist_lt w; omega) w rfl
        have hz_mem : ∀ z ∈ (T.neighborFinset w).erase u, basisCoset T z ∈ H := fun z hz ↦ by
          obtain ⟨hzu, hz_adj⟩ := Finset.mem_erase.mp hz
          have hwz : T.Adj w z := (T.mem_neighborFinset w z).mp hz_adj
          have hdz : T.dist v₁ z = T.dist v₁ w + 1 := by
            rcases hT.dist_eq_dist_add_one_of_adj v₁ hwz with hpar | hch
            · exact absurd (unique_parent_of_isTree hT v₁ w z u hwz huw.symm hpar hdw) hzu
            · exact hch
          exact ih _ (by have := hdist_lt z; omega) z rfl
        have hrel := deg_add_one_smul_basisCoset T w
        rw [← Finset.add_sum_erase _ _ ((T.mem_neighborFinset w u).mpr huw.symm)] at hrel
        have hu_eq : basisCoset T u = ((T.degree w : ℤ) + 1) • basisCoset T w -
            ∑ z ∈ (T.neighborFinset w).erase u, basisCoset T z := by rw [hrel]; abel
        rw [hu_eq]; exact sub_mem (zsmul_mem hw_mem _) (sum_mem hz_mem)
  rw [eq_top_iff, ← closure_range_basisCoset T]
  exact (AddSubgroup.closure_le H).mpr (by rintro _ ⟨u, rfl⟩; exact hmem _ u rfl)
/-- Every finite tree on at least `2` vertices has at least `2` leaves. -/
theorem two_le_leafCount_of_isTree [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 2 ≤ Fintype.card V) : 2 ≤ leafCount T := by
  classical
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
  have hsub : ({u, v} : Set V) ⊆ {w : V | IsSimpleLeaf T w} := fun w hw ↦ by
    rcases Set.mem_insert_iff.mp hw with hw₁ | hw₂
    · rw [hw₁]; exact (isSimpleLeaf_iff_degree_eq_one T u).mpr hu
    · rw [Set.mem_singleton_iff.mp hw₂]; exact (isSimpleLeaf_iff_degree_eq_one T v).mpr hv
  rw [leafCount_def, ← Set.ncard_pair huv]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
/-- Generator bound `sandpileRank (coneGraph T) ≤ leafCount T - 1` given a leaf. -/
theorem sandpileRank_coneGraph_le_leafCount_sub_one_of_exists_leaf [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hleaf : ∃ v₁, IsSimpleLeaf T v₁) :
    sandpileRank (SimpleGraph.coneGraph T) ≤ leafCount T - 1 := by
  classical
  obtain ⟨v₁, hv₁⟩ := hleaf; rw [sandpileRank_coneGraph_eq_rank_coneSandpileGroup]
  let L : Finset V := Finset.univ.filter fun v : V ↦ IsSimpleLeaf T v
  let S : Finset (coneSandpileGroup T) := (L.erase v₁).image (basisCoset T)
  have hgen : AddSubgroup.closure (S : Set (coneSandpileGroup T)) = ⊤ := by
    rw [show (S : Set (coneSandpileGroup T)) =
      basisCoset T '' {v : V | IsSimpleLeaf T v ∧ v ≠ v₁} by ext x; simp [S, L, and_comm]]
    exact closure_leaf_basisCosets_eq_top hT hv₁
  have hLcard : L.card = leafCount T := by
    rw [leafCount_def, ← Set.ncard_coe_finset]; congr 1; ext v; simp [L]
  calc
    AddGroup.rank (coneSandpileGroup T) ≤ S.card := AddGroup.rank_le hgen
    _ ≤ (L.erase v₁).card := Finset.card_image_le
    _ = L.card - 1 := Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, hv₁⟩)
    _ = leafCount T - 1 := by rw [hLcard]
/-- Generator bound `sandpileRank (coneGraph T) ≤ leafCount T - 1` for trees with `2 ≤ |V|`. -/
theorem sandpileRank_coneGraph_le_leafCount_sub_one [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    sandpileRank (SimpleGraph.coneGraph T) ≤ leafCount T - 1 := by
  have h2 := two_le_leafCount_of_isTree hT hcard
  have hpos : 0 < ({v : V | IsSimpleLeaf T v}).ncard := by rw [← leafCount_def]; omega
  obtain ⟨v₁, hv₁⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  exact sandpileRank_coneGraph_le_leafCount_sub_one_of_exists_leaf hT ⟨v₁, hv₁⟩

end Preliminaries

/-! ### 4. Concrete Tree Families: Coconut, Bi-Coconut, and Left Comb Trees -/
private lemma isTree_of_parent_depth {V : Type*} [Finite V] {G : SimpleGraph V} (r : V)
    (parent : V → V) (depth : V → ℕ) (hdepth : ∀ u : V, u ≠ r → depth (parent u) < depth u)
    (hadj : ∀ u v : V, G.Adj u v ↔ (u ≠ r ∧ v = parent u) ∨ (v ≠ r ∧ u = parent v)) :
    G.IsTree := by
  classical
  let _ := Fintype.ofFinite V
  have hreach_r : ∀ d : ℕ, ∀ u : V, depth u = d → G.Reachable r u := by
    intro d; induction d using Nat.strong_induction_on with | _ d ih =>
      intro u hd; by_cases hur : u = r
      · subst hur; exact SimpleGraph.Reachable.rfl
      · exact (ih _ (hd ▸ hdepth u hur) (parent u) rfl).trans
          (SimpleGraph.Adj.reachable ((hadj (parent u) u).mpr (Or.inr ⟨hur, rfl⟩)))
  have _ : Nonempty V := ⟨r⟩
  let φ : {u : V // u ≠ r} ≃ G.edgeSet :=
    Equiv.ofBijective
      (fun u ↦ ⟨s(u.1, parent u.1), (hadj u.1 (parent u.1)).mpr (Or.inl ⟨u.2, rfl⟩)⟩)
      ⟨fun u₁ u₂ h ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Subtype.ext h1
        · have hd₁ := hdepth u₁.1 u₁.2; have hd₂ := hdepth u₂.1 u₂.2
          rw [← h1] at hd₂; rw [h2] at hd₁; omega,
       fun ⟨e, he⟩ ↦ by
        induction e using Sym2.ind with | _ x y =>
          rcases (hadj x y).mp he with ⟨hxr, rfl⟩ | ⟨hyr, rfl⟩
          · exact ⟨⟨x, hxr⟩, rfl⟩
          · exact ⟨⟨y, hyr⟩, Subtype.ext Sym2.eq_swap⟩⟩
  refine SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨⟨fun u v ↦ (hreach_r _ u rfl).symm.trans (hreach_r _ v rfl)⟩, ?_⟩
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [← Nat.card_congr φ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
private def finPredNeZero {n : ℕ} (i : Fin n) (hi : i.1 ≠ 0) : Fin (n - 1) :=
  ⟨i.1 - 1, by have := i.2; omega⟩
private def finNeZeroEquiv {n : ℕ} (hn : 1 ≤ n) : {i : Fin n // i ≠ ⟨0, hn⟩} ≃ Fin (n - 1) where
  toFun x := finPredNeZero x.1 fun h0 ↦ x.2 (Fin.ext h0)
  invFun k := ⟨⟨k.1 + 1, by omega⟩, fun h ↦ by have := Fin.mk.inj h; omega⟩
  left_inv x := by
    have h0 : x.1.1 ≠ 0 := fun h ↦ x.2 (Fin.ext h)
    exact Subtype.ext (Fin.ext (by dsimp [finPredNeZero]; omega))
  right_inv k := Fin.ext (by dsimp [finPredNeZero])
private def subtypeNeInlEquiv {α β : Type*} (a₀ : α) :
    {x : α ⊕ β // x ≠ Sum.inl a₀} ≃ {a : α // a ≠ a₀} ⊕ β where
  toFun x := match x with
    | ⟨Sum.inl a, hx⟩ => Sum.inl ⟨a, fun h ↦ hx (congrArg Sum.inl h)⟩
    | ⟨Sum.inr b, _⟩ => Sum.inr b
  invFun y := match y with
    | Sum.inl a => ⟨Sum.inl a.1, fun h ↦ a.2 (Sum.inl.inj h)⟩
    | Sum.inr b => ⟨Sum.inr b, Sum.inr_ne_inl⟩
  left_inv x := by rcases x with ⟨_ | _, _⟩ <;> rfl
  right_inv y := by rcases y with _ | _ <;> rfl
private def subtypeNeInrEquiv {α β : Type*} (b₀ : β) :
    {x : α ⊕ β // x ≠ Sum.inr b₀} ≃ α ⊕ {b : β // b ≠ b₀} where
  toFun x := match x with
    | ⟨Sum.inl a, _⟩ => Sum.inl a
    | ⟨Sum.inr b, hx⟩ => Sum.inr ⟨b, fun h ↦ hx (congrArg Sum.inr h)⟩
  invFun y := match y with
    | Sum.inl a => ⟨Sum.inl a, Sum.inl_ne_inr⟩
    | Sum.inr b => ⟨Sum.inr b.1, fun h ↦ b.2 (Sum.inr.inj h)⟩
  left_inv x := by rcases x with ⟨_ | _, _⟩ <;> rfl
  right_inv y := by rcases y with _ | _ <;> rfl
/-- Vertex type `Fin p ⊕ Fin s` of the coconut tree `CT(p, s)`. -/
abbrev CoconutVert (p s : ℕ) : Type := Fin p ⊕ Fin s
/-- Cardinality of `CoconutVert p s`. -/
theorem card_coconutVert (p s : ℕ) : Fintype.card (CoconutVert p s) = p + s := by
  simp [CoconutVert]
/-- Coconut tree `CT(p, s)` on `Fin p ⊕ Fin s`: path on `Fin p` with `s` leaves on `p - 1`. -/
def coconutTree (p s : ℕ) : SimpleGraph (CoconutVert p s) where
  Adj
    | Sum.inl i, Sum.inl i' => (i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i
    | Sum.inl i, Sum.inr _ => 1 ≤ p ∧ (i : ℕ) + 1 = p
    | Sum.inr _, Sum.inl i => 1 ≤ p ∧ (i : ℕ) + 1 = p
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> [exact h.symm; exact h; exact h; exact h]⟩
  loopless := ⟨fun u h ↦ by cases u with | inl _ => dsimp at h; omega | inr _ => exact h⟩
/-- Decidable adjacency instance for `coconutTree p s`. -/
instance instDecidableRelCoconutTreeAdj (p s : ℕ) : DecidableRel (coconutTree p s).Adj
  | Sum.inl i, Sum.inl i' => inferInstanceAs (Decidable ((i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i))
  | Sum.inl i, Sum.inr _ => inferInstanceAs (Decidable (1 ≤ p ∧ (i : ℕ) + 1 = p))
  | Sum.inr _, Sum.inl i => inferInstanceAs (Decidable (1 ≤ p ∧ (i : ℕ) + 1 = p))
  | Sum.inr _, Sum.inr _ => inferInstanceAs (Decidable False)
/-- Path-path adjacency in `coconutTree p s`. -/
@[simp, grind =] theorem coconutTree_adj_inl_inl {p s : ℕ} (i i' : Fin p) :
    (coconutTree p s).Adj (Sum.inl i) (Sum.inl i') ↔ (i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i := by rfl
/-- Path-leaf adjacency in `coconutTree p s`. -/
@[simp, grind =] theorem coconutTree_adj_inl_inr {p s : ℕ} (i : Fin p) (j : Fin s) :
    (coconutTree p s).Adj (Sum.inl i) (Sum.inr j) ↔ 1 ≤ p ∧ (i : ℕ) + 1 = p := by rfl
/-- Leaf-path adjacency in `coconutTree p s`. -/
@[simp, grind =] theorem coconutTree_adj_inr_inl {p s : ℕ} (j : Fin s) (i : Fin p) :
    (coconutTree p s).Adj (Sum.inr j) (Sum.inl i) ↔ 1 ≤ p ∧ (i : ℕ) + 1 = p := by rfl
/-- Distinct leaves in `Fin s` are non-adjacent in `coconutTree p s`. -/
@[simp] theorem coconutTree_adj_inr_inr {p s : ℕ} (j j' : Fin s) :
    ¬ (coconutTree p s).Adj (Sum.inr j) (Sum.inr j') := id
/-- The initial path endpoint `π₁ = Sum.inl ⟨0, hp⟩` of `coconutTree p s` (`1 ≤ p`). -/
@[expose] def coconutStart {p : ℕ} (s : ℕ) (hp : 1 ≤ p) : CoconutVert p s := Sum.inl ⟨0, hp⟩
/-- Definitional formula for `coconutStart`. -/
theorem coconutStart_def {p : ℕ} (s : ℕ) (hp : 1 ≤ p) :
    coconutStart s hp = Sum.inl ⟨0, hp⟩ := by rfl
/-- For `1 ≤ p`, `coconutTree p s` is a tree. -/
theorem isTree_coconutTree {p : ℕ} (s : ℕ) (hp : 1 ≤ p) : (coconutTree p s).IsTree := by
  refine isTree_of_parent_depth (coconutStart s hp)
    (fun | Sum.inl i => Sum.inl ⟨i.1 - 1, by omega⟩
         | Sum.inr _ => Sum.inl ⟨p - 1, by omega⟩)
    (fun | Sum.inl i => i.1 | Sum.inr _ => p) ?_ ?_
  · rintro (⟨i, _⟩ | _) hne
    · have hi0 : i ≠ 0 := fun h ↦ hne (by subst h; rfl); dsimp; omega
    · dsimp; omega
  · rintro (⟨_, _⟩ | _) (⟨_, _⟩ | _) <;> simp [coconutStart, Fin.ext_iff] <;> omega
/-- For `2 ≤ p`, `coconutStart` is adjacent to `Sum.inl ⟨1, hp⟩` in `coconutTree p s`. -/
theorem coconutTree_adj_coconutStart {p : ℕ} (s : ℕ) (hp : 2 ≤ p) :
    (coconutTree p s).Adj (coconutStart s (by omega)) (Sum.inl ⟨1, hp⟩) := by simp [coconutStart]
/-- For `2 ≤ p`, `Sum.inl ⟨1, hp⟩` is the unique neighbor of `coconutStart` in `coconutTree p s`. -/
@[simp] theorem coconutTree_adj_coconutStart_iff {p : ℕ} (s : ℕ) (hp : 2 ≤ p)
    (w : CoconutVert p s) :
    (coconutTree p s).Adj (coconutStart s (by omega)) w ↔ w = Sum.inl ⟨1, hp⟩ := by
  rcases w with ⟨_, _⟩ | _ <;> simp [coconutStart, Fin.ext_iff] <;> omega
/-- For `2 ≤ p`, `coconutStart` is a leaf of `coconutTree p s`. -/
theorem isSimpleLeaf_coconutStart {p : ℕ} (s : ℕ) (hp : 2 ≤ p) :
    IsSimpleLeaf (coconutTree p s) (coconutStart s (by omega)) :=
  isSimpleLeaf_iff_existsUnique_adj.mpr ⟨Sum.inl ⟨1, hp⟩, coconutTree_adj_coconutStart s hp,
    fun w hw ↦ (coconutTree_adj_coconutStart_iff s hp w).mp hw⟩
/-- For `1 ≤ p`, every vertex `Sum.inr j` (`j : Fin s`) is a leaf of `coconutTree p s`. -/
theorem isSimpleLeaf_coconutTree_inr {p s : ℕ} (hp : 1 ≤ p) (j : Fin s) :
    IsSimpleLeaf (coconutTree p s) (Sum.inr j) := by
  refine isSimpleLeaf_iff_existsUnique_adj.mpr
    ⟨Sum.inl ⟨p - 1, by omega⟩, by simp; omega, fun w hw ↦ ?_⟩
  rcases w with ⟨_, _⟩ | _
  · simp only [coconutTree_adj_inr_inl] at hw; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
  · exact hw.elim
/-- Deleting `coconutStart` (`2 ≤ p`) from `coconutTree p s` yields `coconutTree (p - 1) s`. -/
def coconutTreeInduceNeStartIso {p : ℕ} (s : ℕ) (hp : 2 ≤ p) :
    (coconutTree p s).induce {x | x ≠ coconutStart s (by omega)} ≃g coconutTree (p - 1) s where
  toEquiv := (subtypeNeInlEquiv (⟨0, by omega⟩ : Fin p)).trans
    (Equiv.sumCongr (finNeZeroEquiv (n := p) (by omega)) (Equiv.refl (Fin s)))
  map_rel_iff' := by
    rintro ⟨⟨i₁, _⟩ | j₁, h₁⟩ ⟨⟨i₂, _⟩ | j₂, h₂⟩
    · have hi₁ : i₁ ≠ 0 := fun h0 ↦ h₁ (by subst h0; rfl)
      have hi₂ : i₂ ≠ 0 := fun h0 ↦ h₂ (by subst h0; rfl)
      change (coconutTree (p - 1) s).Adj (Sum.inl ⟨i₁ - 1, _⟩) (Sum.inl ⟨i₂ - 1, _⟩) ↔ _
      simp; omega
    · have hi₁ : i₁ ≠ 0 := fun h0 ↦ h₁ (by subst h0; rfl)
      change (coconutTree (p - 1) s).Adj (Sum.inl ⟨i₁ - 1, _⟩) (Sum.inr j₂) ↔ _; simp; omega
    · have hi₂ : i₂ ≠ 0 := fun h0 ↦ h₂ (by subst h0; rfl)
      change (coconutTree (p - 1) s).Adj (Sum.inr j₁) (Sum.inl ⟨i₂ - 1, _⟩) ↔ _; simp; omega
    · change (coconutTree (p - 1) s).Adj (Sum.inr j₁) (Sum.inr j₂) ↔ _; simp
/-- `coconutTreeInduceNeStartIso` maps the neighbor `Sum.inl ⟨1, hp⟩` to `coconutStart`. -/
@[simp] theorem coconutTreeInduceNeStartIso_apply_one {p : ℕ} (s : ℕ) (hp : 2 ≤ p)
    (h : (Sum.inl ⟨1, hp⟩ : CoconutVert p s) ≠ coconutStart s (by omega)) :
    coconutTreeInduceNeStartIso s hp ⟨Sum.inl ⟨1, hp⟩, h⟩ = coconutStart s (by omega) := by rfl
/-- Deleting `Sum.inr ⟨0, hs⟩` from `coconutTree p s` yields `coconutTree p (s - 1)`. -/
def coconutTreeInduceNeLeafIso {p s : ℕ} (hs : 1 ≤ s) :
    (coconutTree p s).induce {x | x ≠ Sum.inr ⟨0, hs⟩} ≃g coconutTree p (s - 1) where
  toEquiv := (subtypeNeInrEquiv (⟨0, hs⟩ : Fin s)).trans
    (Equiv.sumCongr (Equiv.refl (Fin p)) (finNeZeroEquiv hs))
  map_rel_iff' := by
    rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;>
      dsimp [Equiv.trans_apply, Equiv.sumCongr_apply, subtypeNeInrEquiv] <;> simp
/-- `coconutTreeInduceNeLeafIso` preserves `coconutStart`. -/
@[simp] theorem coconutTreeInduceNeLeafIso_apply_start {p s : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s)
    (h : coconutStart s hp ≠ Sum.inr ⟨0, hs⟩) :
    coconutTreeInduceNeLeafIso hs ⟨coconutStart s hp, h⟩ = coconutStart (s - 1) hp := by rfl
/-- Vertex type `Fin p ⊕ Fin s₁ ⊕ Fin s₂` of the bi-coconut tree `T(p, s₁, s₂)`. -/
abbrev BiCoconutVert (p s₁ s₂ : ℕ) : Type := Fin p ⊕ Fin s₁ ⊕ Fin s₂
/-- Cardinality of `BiCoconutVert p s₁ s₂`. -/
theorem card_biCoconutVert (p s₁ s₂ : ℕ) :
    Fintype.card (BiCoconutVert p s₁ s₂) = p + s₁ + s₂ := by simp [BiCoconutVert, Nat.add_assoc]
/-- The `i`-th path vertex `π_{i+1}` of `biCoconutTree p s₁ s₂`. -/
@[expose] def biCoconutPath {p s₁ s₂ : ℕ} (i : Fin p) : BiCoconutVert p s₁ s₂ := Sum.inl i
/-- The `j`-th left leaf vertex `σ_{(1, j+1)}` of `biCoconutTree p s₁ s₂`. -/
@[expose] def biCoconutLeftLeaf {p s₁ s₂ : ℕ} (j : Fin s₁) : BiCoconutVert p s₁ s₂ :=
  Sum.inr (Sum.inl j)
/-- The `k`-th right leaf vertex `σ_{(2, k+1)}` of `biCoconutTree p s₁ s₂`. -/
@[expose] def biCoconutRightLeaf {p s₁ s₂ : ℕ} (k : Fin s₂) : BiCoconutVert p s₁ s₂ :=
  Sum.inr (Sum.inr k)
/-- Bi-coconut tree `T(p, s₁, s₂)`: `p`-path with `s₁` leaves on `0` and `s₂` on `p - 1`. -/
def biCoconutTree (p s₁ s₂ : ℕ) : SimpleGraph (BiCoconutVert p s₁ s₂) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl i' => (i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i
    | Sum.inl i, Sum.inr (Sum.inl _) => (i : ℕ) = 0
    | Sum.inr (Sum.inl _), Sum.inl i => (i : ℕ) = 0
    | Sum.inl i, Sum.inr (Sum.inr _) => (i : ℕ) + 1 = p
    | Sum.inr (Sum.inr _), Sum.inl i => (i : ℕ) + 1 = p
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => False
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => False
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => False
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => False
  symm := ⟨fun u v h ↦ by
    rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _)
    · exact h.symm
    all_goals exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with _ | (_ | _)
    · dsimp at h; omega
    · exact h
    · exact h⟩
/-- Decidable adjacency instance for `biCoconutTree p s₁ s₂`. -/
instance instDecidableRelBiCoconutTreeAdj (p s₁ s₂ : ℕ) : DecidableRel (biCoconutTree p s₁ s₂).Adj
  | Sum.inl i, Sum.inl i' => inferInstanceAs (Decidable ((i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i))
  | Sum.inl i, Sum.inr (Sum.inl _) => inferInstanceAs (Decidable ((i : ℕ) = 0))
  | Sum.inr (Sum.inl _), Sum.inl i => inferInstanceAs (Decidable ((i : ℕ) = 0))
  | Sum.inl i, Sum.inr (Sum.inr _) => inferInstanceAs (Decidable ((i : ℕ) + 1 = p))
  | Sum.inr (Sum.inr _), Sum.inl i => inferInstanceAs (Decidable ((i : ℕ) + 1 = p))
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => inferInstanceAs (Decidable False)
/-- Path-path adjacency in `biCoconutTree p s₁ s₂`. -/
@[simp, grind =] theorem biCoconutTree_adj_path_path {p s₁ s₂ : ℕ} (i i' : Fin p) :
    (biCoconutTree p s₁ s₂).Adj (biCoconutPath i) (biCoconutPath i') ↔
      (i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i := by rfl
/-- Path-leftLeaf adjacency in `biCoconutTree p s₁ s₂`. -/
@[simp, grind =] theorem biCoconutTree_adj_path_leftLeaf {p s₁ s₂ : ℕ} (i : Fin p) (j : Fin s₁) :
    (biCoconutTree p s₁ s₂).Adj (biCoconutPath i) (biCoconutLeftLeaf j) ↔ (i : ℕ) = 0 := by rfl
/-- LeftLeaf-path adjacency in `biCoconutTree p s₁ s₂`. -/
@[simp, grind =] theorem biCoconutTree_adj_leftLeaf_path {p s₁ s₂ : ℕ} (j : Fin s₁) (i : Fin p) :
    (biCoconutTree p s₁ s₂).Adj (biCoconutLeftLeaf j) (biCoconutPath i) ↔ (i : ℕ) = 0 := by rfl
/-- Path-rightLeaf adjacency in `biCoconutTree p s₁ s₂`. -/
@[simp, grind =] theorem biCoconutTree_adj_path_rightLeaf {p s₁ s₂ : ℕ} (i : Fin p) (k : Fin s₂) :
    (biCoconutTree p s₁ s₂).Adj (biCoconutPath i) (biCoconutRightLeaf k) ↔ (i : ℕ) + 1 = p := by rfl
/-- RightLeaf-path adjacency in `biCoconutTree p s₁ s₂`. -/
@[simp, grind =] theorem biCoconutTree_adj_rightLeaf_path {p s₁ s₂ : ℕ} (k : Fin s₂) (i : Fin p) :
    (biCoconutTree p s₁ s₂).Adj (biCoconutRightLeaf k) (biCoconutPath i) ↔ (i : ℕ) + 1 = p := by rfl
/-- No two leaf vertices (left or right) are adjacent in `biCoconutTree p s₁ s₂`. -/
@[simp] theorem biCoconutTree_adj_inr_inr {p s₁ s₂ : ℕ} (x y : Fin s₁ ⊕ Fin s₂) :
    ¬ (biCoconutTree p s₁ s₂).Adj (Sum.inr x) (Sum.inr y) := by
  rcases x with _ | _ <;> rcases y with _ | _ <;> exact id
/-- For `1 ≤ p`, `biCoconutTree p s₁ s₂` is a tree. -/
theorem isTree_biCoconutTree {p : ℕ} (s₁ s₂ : ℕ) (hp : 1 ≤ p) : (biCoconutTree p s₁ s₂).IsTree := by
  refine isTree_of_parent_depth (biCoconutPath ⟨0, hp⟩)
    (fun | Sum.inl i => Sum.inl ⟨i.1 - 1, by omega⟩
         | Sum.inr (Sum.inl _) => Sum.inl ⟨0, hp⟩
         | Sum.inr (Sum.inr _) => Sum.inl ⟨p - 1, by omega⟩)
    (fun | Sum.inl i => i.1 | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => p) ?_ ?_
  · rintro (⟨i, _⟩ | (_ | _)) hne
    · have hi0 : i ≠ 0 := fun h ↦ hne (by subst h; rfl); dsimp; omega
    · dsimp; omega
    · dsimp; omega
  · rintro (⟨_, _⟩ | (_ | _)) (⟨_, _⟩ | (_ | _)) <;>
      simp [biCoconutPath, biCoconutTree, Fin.ext_iff] <;> omega
/-- Every left leaf `biCoconutLeftLeaf j` is adjacent to `biCoconutPath ⟨0, hp⟩`. -/
theorem biCoconutTree_adj_leftLeaf_zero {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (j : Fin s₁) :
    (biCoconutTree p s₁ s₂).Adj (biCoconutLeftLeaf j) (biCoconutPath ⟨0, hp⟩) :=
  (biCoconutTree_adj_leftLeaf_path j ⟨0, hp⟩).mpr rfl
/-- Every left leaf `biCoconutLeftLeaf j` (`1 ≤ p`) is a leaf of `biCoconutTree p s₁ s₂`. -/
theorem isSimpleLeaf_biCoconutLeftLeaf {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (j : Fin s₁) :
    IsSimpleLeaf (biCoconutTree p s₁ s₂) (biCoconutLeftLeaf j) := by
  refine isSimpleLeaf_iff_existsUnique_adj.mpr
    ⟨biCoconutPath ⟨0, hp⟩, biCoconutTree_adj_leftLeaf_zero hp j, fun w hw ↦ ?_⟩
  rcases w with ⟨_, _⟩ | (_ | _)
  · exact congrArg Sum.inl (Fin.ext hw)
  · exact hw.elim
  · exact hw.elim
/-- Every right leaf `biCoconutRightLeaf k` (`1 ≤ p`) is a leaf of `biCoconutTree p s₁ s₂`. -/
theorem isSimpleLeaf_biCoconutRightLeaf {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (k : Fin s₂) :
    IsSimpleLeaf (biCoconutTree p s₁ s₂) (biCoconutRightLeaf k) := by
  refine isSimpleLeaf_iff_existsUnique_adj.mpr
    ⟨biCoconutPath ⟨p - 1, by omega⟩, (biCoconutTree_adj_rightLeaf_path k ⟨p - 1, by omega⟩).mpr
      (by dsimp; omega), fun w hw ↦ ?_⟩
  rcases w with ⟨i, _⟩ | (_ | _)
  · have hip : i + 1 = p := hw; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
  · exact hw.elim
  · exact hw.elim
/-- For `1 ≤ p`, `1 ≤ s₁`, and `1 ≤ s₂`, no path vertex `biCoconutPath i` is a leaf. -/
theorem not_isSimpleLeaf_biCoconutPath {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (i : Fin p) : ¬ IsSimpleLeaf (biCoconutTree p s₁ s₂) (biCoconutPath i) := by
  have _ := i.2; rw [isSimpleLeaf_iff_existsUnique_adj]; rintro ⟨w, _, huniq⟩
  by_cases hp1 : p = 1
  · have hi0 : (i : ℕ) = 0 := by omega
    nomatch (huniq (biCoconutLeftLeaf ⟨0, hs₁⟩) (by simp [hi0])).trans
      (huniq (biCoconutRightLeaf ⟨0, hs₂⟩) (by simp [hi0, hp1])).symm
  · by_cases hi0 : (i : ℕ) = 0
    · nomatch (huniq (biCoconutLeftLeaf ⟨0, hs₁⟩) (by simp [hi0])).trans
        (huniq (biCoconutPath ⟨1, by omega⟩) (by simp [hi0])).symm
    · by_cases hip : (i : ℕ) + 1 = p
      · nomatch (huniq (biCoconutRightLeaf ⟨0, hs₂⟩) (by simp [hip])).trans
          (huniq (biCoconutPath ⟨i.1 - 1, by omega⟩) (by simp; omega)).symm
      · have h1 := huniq (biCoconutPath ⟨i.1 - 1, by omega⟩) (by simp; omega)
        have h2 := huniq (biCoconutPath ⟨i.1 + 1, by omega⟩) (by simp)
        have _ := Fin.mk.inj (Sum.inl.inj (h1.trans h2.symm)); omega
/-- For `1 ≤ p`, `1 ≤ s₁`, and `1 ≤ s₂`, `biCoconutTree p s₁ s₂` has `s₁ + s₂` leaves. -/
theorem leafCount_biCoconutTree {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    leafCount (biCoconutTree p s₁ s₂) = s₁ + s₂ := by
  have hset : {v : BiCoconutVert p s₁ s₂ | IsSimpleLeaf (biCoconutTree p s₁ s₂) v} =
      Set.range (Sum.inr : Fin s₁ ⊕ Fin s₂ → BiCoconutVert p s₁ s₂) := by
    ext (i | (j | k))
    · exact ⟨fun h ↦ (not_isSimpleLeaf_biCoconutPath hp hs₁ hs₂ i h).elim,
        fun ⟨_, hx⟩ ↦ nomatch hx⟩
    · exact ⟨fun _ ↦ ⟨Sum.inl j, rfl⟩, fun _ ↦ isSimpleLeaf_biCoconutLeftLeaf hp j⟩
    · exact ⟨fun _ ↦ ⟨Sum.inr k, rfl⟩, fun _ ↦ isSimpleLeaf_biCoconutRightLeaf hp k⟩
  rw [leafCount_def, hset, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
/-- Left-right path-reversal symmetry `T(p, s₁, s₂) ≃g T(p, s₂, s₁)`. -/
def biCoconutTreeSymmIso (p s₁ s₂ : ℕ) : biCoconutTree p s₁ s₂ ≃g biCoconutTree p s₂ s₁ where
  toEquiv := Equiv.sumCongr Fin.revPerm (Equiv.sumComm (Fin s₁) (Fin s₂))
  map_rel_iff' := by
    rintro (⟨_, _⟩ | (_ | _)) (⟨_, _⟩ | (_ | _)) <;>
      simp [biCoconutTree, Fin.revPerm_apply, Fin.val_rev] <;> omega
/-- Specialization isomorphism `CT(p, s) ≃g T(p - 1, 1, s)` for `2 ≤ p`. -/
def coconutTreeIsoBiCoconutTree {p : ℕ} (s : ℕ) (hp : 2 ≤ p) :
    coconutTree p s ≃g biCoconutTree (p - 1) 1 s where
  toEquiv :=
    { toFun := fun u ↦ match u with
        | Sum.inl i =>
          if hi : i.1 = 0 then biCoconutLeftLeaf ⟨0, Nat.one_pos⟩
          else biCoconutPath (finPredNeZero i hi)
        | Sum.inr k => biCoconutRightLeaf k
      invFun := fun v ↦ match v with
        | Sum.inl i => Sum.inl ⟨i.1 + 1, by have := i.2; omega⟩
        | Sum.inr (Sum.inl _) => Sum.inl ⟨0, by omega⟩
        | Sum.inr (Sum.inr k) => Sum.inr k
      left_inv := fun u ↦ by
        rcases u with ⟨i, _⟩ | _
        · by_cases hi : i = 0
          · subst hi; rfl
          · simp only [hi, ↓reduceDIte, biCoconutPath, finPredNeZero]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        · rfl
      right_inv := fun v ↦ by
        rcases v with _ | (j | _)
        · simp only [Nat.add_one_ne_zero, ↓reduceDIte, biCoconutPath, finPredNeZero]
          exact congrArg Sum.inl (Fin.ext (by dsimp))
        · simp [biCoconutLeftLeaf, Fin.eq_zero j]
        · rfl }
  map_rel_iff' := by
    rintro (⟨i₁, _⟩ | _) (⟨i₂, _⟩ | _)
    · by_cases h₁ : i₁ = 0 <;> by_cases h₂ : i₂ = 0
      · simp [h₁, h₂, biCoconutLeftLeaf]
      · simp only [Equiv.coe_fn_mk, h₁, h₂, ↓reduceDIte, biCoconutTree_adj_leftLeaf_path,
          coconutTree_adj_inl_inl, finPredNeZero]; omega
      · simp only [Equiv.coe_fn_mk, h₁, h₂, ↓reduceDIte, biCoconutTree_adj_path_leftLeaf,
          coconutTree_adj_inl_inl, finPredNeZero]; omega
      · simp only [Equiv.coe_fn_mk, h₁, h₂, ↓reduceDIte, biCoconutTree_adj_path_path,
          coconutTree_adj_inl_inl, finPredNeZero]; omega
    · by_cases h₁ : i₁ = 0
      · simp only [Equiv.coe_fn_mk, h₁, ↓reduceDIte, biCoconutLeftLeaf, biCoconutRightLeaf,
          biCoconutTree_adj_inr_inr, coconutTree_adj_inl_inr, false_iff]; omega
      · simp only [Equiv.coe_fn_mk, h₁, ↓reduceDIte, biCoconutTree_adj_path_rightLeaf,
          coconutTree_adj_inl_inr, finPredNeZero]; omega
    · by_cases h₂ : i₂ = 0
      · simp only [Equiv.coe_fn_mk, h₂, ↓reduceDIte, biCoconutLeftLeaf, biCoconutRightLeaf,
          biCoconutTree_adj_inr_inr, coconutTree_adj_inr_inl, false_iff]; omega
      · simp only [Equiv.coe_fn_mk, h₂, ↓reduceDIte, biCoconutTree_adj_rightLeaf_path,
          coconutTree_adj_inr_inl, finPredNeZero]; omega
    · simp [biCoconutRightLeaf]
/-- Isomorphism `T(p, 1, s) ≃g CT(p + 1, s)` for `1 ≤ p`. -/
def biCoconutTreeOneIsoCoconutTree {p : ℕ} (s : ℕ) (hp : 1 ≤ p) :
    biCoconutTree p 1 s ≃g coconutTree (p + 1) s :=
  (coconutTreeIsoBiCoconutTree s (p := p + 1) (by omega)).symm
/-- `biCoconutTreeOneIsoCoconutTree` maps the unique left leaf to `coconutStart`. -/
@[simp] theorem biCoconutTreeOneIsoCoconutTree_apply_leftLeaf {p : ℕ} (s : ℕ) (hp : 1 ≤ p)
    (j : Fin 1) :
    biCoconutTreeOneIsoCoconutTree s hp (biCoconutLeftLeaf j) = coconutStart s (by omega) := by rfl
/-- `biCoconutTreeOneIsoCoconutTree` shifts path vertex `i` to `Sum.inl ⟨i + 1, _⟩`. -/
@[simp] theorem biCoconutTreeOneIsoCoconutTree_apply_path {p : ℕ} (s : ℕ) (hp : 1 ≤ p) (i : Fin p) :
    biCoconutTreeOneIsoCoconutTree s hp (biCoconutPath i) = Sum.inl ⟨i.1 + 1, by omega⟩ := by rfl
/-- Deleting a left leaf from `biCoconutTree p s₁ s₂` yields `biCoconutTree p (s₁ - 1) s₂`. -/
def biCoconutTreeInduceNeLeftLeafIso {p s₁ : ℕ} (s₂ : ℕ) (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) :
    (biCoconutTree p s₁ s₂).induce {x | x ≠ biCoconutLeftLeaf ⟨0, hs₁⟩} ≃g
      biCoconutTree p (s₁ - 1) s₂ where
  toEquiv := (subtypeNeInrEquiv (Sum.inl (⟨0, hs₁⟩ : Fin s₁) : Fin s₁ ⊕ Fin s₂)).trans <|
    Equiv.sumCongr (Equiv.refl (Fin p)) <|
      (subtypeNeInlEquiv (⟨0, hs₁⟩ : Fin s₁)).trans
        (Equiv.sumCongr (finNeZeroEquiv hs₁) (Equiv.refl (Fin s₂)))
  map_rel_iff' := by
    have hz0 : ∀ i : Fin p, (i : ℕ) = 0 ↔ i = ⟨0, hp⟩ :=
      fun _ ↦ ⟨fun h ↦ Fin.ext h, congrArg Fin.val⟩
    rintro ⟨i₁ | (_ | _), _⟩ ⟨i₂ | (_ | _), _⟩
    · rfl
    · change (i₁ : ℕ) = 0 ↔ (i₁ : ℕ) = 0; rw [hz0]
    · rfl
    · change (i₂ : ℕ) = 0 ↔ (i₂ : ℕ) = 0; rw [hz0]
    all_goals rfl
/-- `biCoconutTreeInduceNeLeftLeafIso` fixes the initial path vertex `biCoconutPath ⟨0, hp⟩`. -/
@[simp] theorem biCoconutTreeInduceNeLeftLeafIso_apply_path_zero {p s₁ : ℕ} (s₂ : ℕ) (hp : 1 ≤ p)
    (hs₁ : 1 ≤ s₁)
    (h : (biCoconutPath ⟨0, hp⟩ : BiCoconutVert p s₁ s₂) ≠ biCoconutLeftLeaf ⟨0, hs₁⟩) :
    biCoconutTreeInduceNeLeftLeafIso s₂ hp hs₁ ⟨biCoconutPath ⟨0, hp⟩, h⟩ =
      biCoconutPath ⟨0, hp⟩ := by rfl
/-- Isomorphism `biCoconutTree p 0 s₂ ≃g coconutTree p s₂` (`1 ≤ p`). -/
def biCoconutTreeZeroLeftIsoCoconutTree {p : ℕ} (s₂ : ℕ) (hp : 1 ≤ p) :
    biCoconutTree p 0 s₂ ≃g coconutTree p s₂ where
  toEquiv := Equiv.sumCongr (Equiv.refl (Fin p)) (Equiv.emptySum (Fin 0) (Fin s₂))
  map_rel_iff' := by
    rintro (_ | (j₁ | _)) (_ | (j₂ | _))
    · rfl
    · exact Fin.elim0 j₂
    · simp [biCoconutTree, hp]
    · exact Fin.elim0 j₁
    · exact Fin.elim0 j₁
    · exact Fin.elim0 j₁
    · simp [biCoconutTree, hp]
    · exact Fin.elim0 j₂
    · rfl
/-- `biCoconutTreeZeroLeftIsoCoconutTree` maps `biCoconutPath ⟨0, hp⟩` to `coconutStart s₂ hp`. -/
@[simp] theorem biCoconutTreeZeroLeftIsoCoconutTree_apply_path_zero {p : ℕ} (s₂ : ℕ) (hp : 1 ≤ p) :
    biCoconutTreeZeroLeftIsoCoconutTree s₂ hp (biCoconutPath ⟨0, hp⟩) = coconutStart s₂ hp := by rfl
/-- Vertex type `Fin p ⊕ Fin (p - 1)` of the left comb tree `T_p`. -/
abbrev LeftCombVert (p : ℕ) : Type := Fin p ⊕ Fin (p - 1)
/-- For `1 ≤ p`, `LeftCombVert p` has `2 * p - 1` vertices. -/
theorem card_leftCombVert {p : ℕ} (hp : 1 ≤ p) : Fintype.card (LeftCombVert p) = 2 * p - 1 := by
  simp only [LeftCombVert, Fintype.card_sum, Fintype.card_fin]; omega
/-- The `i`-th spine vertex `π_{i+1}` of `leftCombTree p`. -/
@[expose] def leftCombSpine {p : ℕ} (i : Fin p) : LeftCombVert p := Sum.inl i
/-- The `j`-th right-child leaf vertex `ℓ_{j+1}` of `leftCombTree p`. -/
@[expose] def leftCombLeaf {p : ℕ} (j : Fin (p - 1)) : LeftCombVert p := Sum.inr j
/-- Left comb tree `T_p` on `Fin p ⊕ Fin (p - 1)`. -/
def leftCombTree (p : ℕ) : SimpleGraph (LeftCombVert p) where
  Adj
    | Sum.inl i, Sum.inl i' => (i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i
    | Sum.inl i, Sum.inr j => (i : ℕ) = (j : ℕ) + 1
    | Sum.inr j, Sum.inl i => (i : ℕ) = (j : ℕ) + 1
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> [exact h.symm; exact h; exact h; exact h]⟩
  loopless := ⟨fun u h ↦ by cases u with | inl _ => dsimp at h; omega | inr _ => exact h⟩
/-- Decidable adjacency instance for `leftCombTree p`. -/
instance instDecidableRelLeftCombTreeAdj (p : ℕ) : DecidableRel (leftCombTree p).Adj
  | Sum.inl i, Sum.inl i' => inferInstanceAs (Decidable ((i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i))
  | Sum.inl i, Sum.inr j => inferInstanceAs (Decidable ((i : ℕ) = (j : ℕ) + 1))
  | Sum.inr j, Sum.inl i => inferInstanceAs (Decidable ((i : ℕ) = (j : ℕ) + 1))
  | Sum.inr _, Sum.inr _ => inferInstanceAs (Decidable False)
/-- Spine-spine adjacency in `leftCombTree p`. -/
@[simp, grind =] theorem leftCombTree_adj_spine_spine {p : ℕ} (i i' : Fin p) :
    (leftCombTree p).Adj (leftCombSpine i) (leftCombSpine i') ↔
      (i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i := by rfl
/-- Spine-leaf adjacency in `leftCombTree p`. -/
@[simp, grind =] theorem leftCombTree_adj_spine_leaf {p : ℕ} (i : Fin p) (j : Fin (p - 1)) :
    (leftCombTree p).Adj (leftCombSpine i) (leftCombLeaf j) ↔ (i : ℕ) = (j : ℕ) + 1 := by rfl
/-- Leaf-spine adjacency in `leftCombTree p`. -/
@[simp, grind =] theorem leftCombTree_adj_leaf_spine {p : ℕ} (j : Fin (p - 1)) (i : Fin p) :
    (leftCombTree p).Adj (leftCombLeaf j) (leftCombSpine i) ↔ (i : ℕ) = (j : ℕ) + 1 := by rfl
/-- Leaf-leaf non-adjacency in `leftCombTree p`. -/
@[simp] theorem leftCombTree_adj_leaf_leaf {p : ℕ} (j j' : Fin (p - 1)) :
    ¬ (leftCombTree p).Adj (leftCombLeaf j) (leftCombLeaf j') := id
/-- For `1 ≤ p`, `leftCombTree p` is a tree. -/
theorem isTree_leftCombTree {p : ℕ} (hp : 1 ≤ p) : (leftCombTree p).IsTree := by
  refine isTree_of_parent_depth (leftCombSpine ⟨0, hp⟩)
    (fun | Sum.inl i => Sum.inl ⟨i.1 - 1, by omega⟩
         | Sum.inr j => Sum.inl ⟨j.1 + 1, by have := j.2; omega⟩)
    (fun | Sum.inl i => i.1 | Sum.inr j => j.1 + 2) ?_ ?_
  · rintro (⟨i, _⟩ | ⟨_, _⟩) hne
    · have hi0 : i ≠ 0 := fun h ↦ hne (by subst h; rfl); dsimp; omega
    · dsimp; omega
  · rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩)
    · simp [leftCombSpine, leftCombTree, Fin.ext_iff]; omega
    · simp [leftCombSpine, leftCombTree, Fin.ext_iff]
    · simp [leftCombSpine, leftCombTree, Fin.ext_iff]
    · simp [leftCombSpine, leftCombTree]
/-- For `2 ≤ p`, the initial spine vertex `leftCombSpine ⟨0, _⟩` has degree `1`. -/
theorem degree_leftCombSpine_zero {p : ℕ} (hp : 2 ≤ p) :
    (leftCombTree p).degree (leftCombSpine ⟨0, by omega⟩) = 1 := by
  have hnb : (leftCombTree p).neighborFinset (leftCombSpine ⟨0, by omega⟩) =
      {leftCombSpine ⟨1, hp⟩} := by
    ext w; rw [(leftCombTree p).mem_neighborFinset, Finset.mem_singleton]
    rcases w with ⟨_, _⟩ | ⟨_, _⟩
    · simp [leftCombSpine, leftCombTree, Fin.ext_iff]; omega
    · simp [leftCombSpine, leftCombTree]
  rw [SimpleGraph.degree, hnb, Finset.card_singleton]
/-- Interior spine vertices `leftCombSpine i` (`0 < i < p - 1`) have degree `3`. -/
theorem degree_leftCombSpine_interior {p : ℕ} (i : Fin p) (hi₀ : 0 < (i : ℕ))
    (hi₁ : (i : ℕ) < p - 1) : (leftCombTree p).degree (leftCombSpine i) = 3 := by
  have _ := i.2; let a : LeftCombVert p := leftCombSpine ⟨i.1 - 1, by omega⟩
  let b : LeftCombVert p := leftCombSpine ⟨i.1 + 1, by omega⟩
  let c : LeftCombVert p := leftCombLeaf ⟨i.1 - 1, by omega⟩
  have hnb : (leftCombTree p).neighborFinset (leftCombSpine i) = {a, b, c} := by
    ext w; rw [(leftCombTree p).mem_neighborFinset]
    rcases w with ⟨_, _⟩ | ⟨_, _⟩ <;>
      simp [leftCombSpine, leftCombLeaf, leftCombTree, Fin.ext_iff, a, b, c] <;> omega
  have hab : a ≠ b := fun h ↦ by have := Fin.mk.inj (Sum.inl.inj h); omega
  have hac : a ≠ c := Sum.inl_ne_inr; have hbc : b ≠ c := Sum.inl_ne_inr
  rw [SimpleGraph.degree, hnb, Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
/-- For `2 ≤ p`, the top spine vertex `leftCombSpine ⟨p - 1, _⟩` has degree `2`. -/
theorem degree_leftCombSpine_last {p : ℕ} (hp : 2 ≤ p) :
    (leftCombTree p).degree (leftCombSpine ⟨p - 1, by omega⟩) = 2 := by
  let a : LeftCombVert p := leftCombSpine ⟨p - 2, by omega⟩
  let c : LeftCombVert p := leftCombLeaf ⟨p - 2, by omega⟩
  have hnb : (leftCombTree p).neighborFinset (leftCombSpine ⟨p - 1, by omega⟩) = {a, c} := by
    ext w; rw [(leftCombTree p).mem_neighborFinset]
    rcases w with ⟨_, _⟩ | ⟨_, _⟩ <;>
      simp [leftCombSpine, leftCombLeaf, leftCombTree, Fin.ext_iff, a, c] <;> omega
  have hac : a ≠ c := Sum.inl_ne_inr; rw [SimpleGraph.degree, hnb, Finset.card_pair hac]
/-- Every right-child vertex `leftCombLeaf j` has degree `1` in `leftCombTree p`. -/
@[simp] theorem degree_leftCombLeaf {p : ℕ} (j : Fin (p - 1)) :
    (leftCombTree p).degree (leftCombLeaf j) = 1 := by
  have _ := j.2
  have hnb : (leftCombTree p).neighborFinset (leftCombLeaf j) =
      {leftCombSpine ⟨j.1 + 1, by omega⟩} := by
    ext w; rw [(leftCombTree p).mem_neighborFinset, Finset.mem_singleton]
    rcases w with ⟨_, _⟩ | ⟨_, _⟩
    · simp [leftCombSpine, leftCombLeaf, leftCombTree, Fin.ext_iff]
    · simp [leftCombSpine, leftCombLeaf, leftCombTree]
  rw [SimpleGraph.degree, hnb, Finset.card_singleton]
/-- For `2 ≤ p`, `leftCombSpine ⟨0, _⟩` is a leaf of `leftCombTree p`. -/
theorem isSimpleLeaf_leftCombSpine_zero {p : ℕ} (hp : 2 ≤ p) :
    IsSimpleLeaf (leftCombTree p) (leftCombSpine ⟨0, by omega⟩) :=
  (isSimpleLeaf_iff_degree_eq_one _ _).mpr (degree_leftCombSpine_zero hp)
/-- Every right-child vertex `leftCombLeaf j` is a leaf of `leftCombTree p`. -/
theorem isSimpleLeaf_leftCombLeaf {p : ℕ} (j : Fin (p - 1)) :
    IsSimpleLeaf (leftCombTree p) (leftCombLeaf j) :=
  (isSimpleLeaf_iff_degree_eq_one _ _).mpr (degree_leftCombLeaf j)
/-- For `2 ≤ p`, `leftCombTree p` has `p` leaves. -/
theorem leafCount_leftCombTree {p : ℕ} (hp : 2 ≤ p) : leafCount (leftCombTree p) = p := by
  rw [leafCount_eq_card_filter]
  have hfilt : (Finset.univ.filter fun v : LeftCombVert p ↦ (leftCombTree p).degree v = 1) =
      insert (leftCombSpine ⟨0, by omega⟩)
        ((Finset.univ : Finset (Fin (p - 1))).map ⟨leftCombLeaf, Sum.inr_injective⟩) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map]
    rcases v with ⟨i, hi⟩ | j
    · refine ⟨fun hdeg ↦ ?_, ?_⟩
      · by_cases hi0 : i = 0
        · exact Or.inl (congrArg Sum.inl (Fin.ext hi0))
        · exfalso; by_cases hip : i = p - 1
          · have heq : (⟨i, hi⟩ : Fin p) = ⟨p - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := Fin.ext hip
            change (leftCombTree p).degree (leftCombSpine ⟨i, hi⟩) = 1 at hdeg
            rw [heq, degree_leftCombSpine_last hp] at hdeg; omega
          · have hpos : 0 < (⟨i, hi⟩ : Fin p).1 := by dsimp; omega
            have hlt : (⟨i, hi⟩ : Fin p).1 < p - 1 := by dsimp; omega
            have hd3 := degree_leftCombSpine_interior ⟨i, hi⟩ hpos hlt
            change (leftCombTree p).degree (leftCombSpine ⟨i, hi⟩) = 1 at hdeg; omega
      · rintro (heq | ⟨_, hk⟩)
        · have hi0 : (⟨i, hi⟩ : Fin p) = ⟨0, Nat.lt_of_lt_of_le Nat.one_pos (by omega)⟩ :=
            Sum.inl.inj heq
          change (leftCombTree p).degree (leftCombSpine ⟨i, hi⟩) = 1
          rw [hi0]; exact degree_leftCombSpine_zero hp
        · nomatch hk
    · exact ⟨fun _ ↦ Or.inr ⟨j, rfl⟩, fun _ ↦ degree_leftCombLeaf j⟩
  have hnotMem : leftCombSpine ⟨0, by omega⟩ ∉
      (Finset.univ : Finset (Fin (p - 1))).map ⟨leftCombLeaf, Sum.inr_injective⟩ := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]; intro _ hx; nomatch hx
  rw [hfilt, Finset.card_insert_of_notMem hnotMem, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]; omega

end Papers.arxiv_2602_18621
