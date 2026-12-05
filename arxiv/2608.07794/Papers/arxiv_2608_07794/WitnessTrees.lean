module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Hamidreza Amini Khorasgani,
Hemanta K. Maji, and Hai H. Nguyen, "Solving polynomial inequalities over spaces of convex sets and
applications", arXiv:2608.07794 (v1), https://arxiv.org/abs/2608.07794v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_2608_07794.LaminationHulls

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Witness Trees, Gridded Witness Trees, and Extreme-Point Simplex Decomposition

This module formalizes witness trees, gridded witness trees, sufficiently fine grids, and the
barycentric extreme-point decomposition lemma in `arXiv:2608.07794v1` (Subsection 3.2 and the
auxiliary barycentric lemma of Subsection 3.3):

1. **Witness trees and gridded witness trees**: inductive finite trees `Lamination.WitnessTree`,
   validity `IsWitnessTree` / `IsWitnessTreeFor`, equivalence with membership in the lamination
   hull (`Lamination.mem_hull_iff_exists_witnessTree`), finite coordinate grids `gridSet`,
   non-grid coordinate sets `nonGridCoords`, gridded witness trees `IsGridded`, depth-level
   equivalence `isGridded_iff_nodesAtDepth`, and sufficiently fine grids `IsSufficientlyFineGrid`.
2. **Barycentric extreme-point decomposition**: both the normed-space relative-interior version and
   the purely algebraic finite-dimensional corollary expressing any convex representation of a point
   as a convex combination of minimal affinely independent simplex representations.

## Main declarations

- `Lamination.WitnessTree`, `Lamination.WitnessTree.val`, `Lamination.WitnessTree.height`,
  `Lamination.WitnessTree.child_height_lt`, `Lamination.WitnessTree.nodesAtDepth`,
  `Lamination.WitnessTree.recOnSubtrees`
- `Lamination.Decomp.IsWitnessTree`, `Lamination.Decomp.IsWitnessTreeFor`,
  `Lamination.Decomp.projW_mem_convexHull_image_of_isWitnessTree`,
  `Lamination.mem_hull_iff_exists_witnessTree`
- `Lamination.Decomp.gridSet`, `Lamination.Decomp.finite_gridSet`,
  `Lamination.Decomp.nonGridCoords`, `Lamination.Decomp.AllInGrid`,
  `Lamination.Decomp.IsGridded`, `Lamination.Decomp.isGridded_iff_nodesAtDepth`,
  `Lamination.Decomp.IsGriddedWitnessTreeFor`, `Lamination.Decomp.AdmitsGriddedWitnessTree`,
  `Lamination.Decomp.IsSufficientlyFineGrid`
- `Lamination.exists_convexComb_barycentric_eq_of_normed`,
  `Lamination.exists_convexComb_barycentric_eq`

## Source correspondence

- `arxiv-laminar.tex` (`arXiv:2608.07794v1`):
  - Subsection `\label{subsec:witness-tree}`: `Lamination.WitnessTree`,
    `Lamination.WitnessTree.val`, `Lamination.WitnessTree.height`.
  - `\label{rem:subtree}`: `Lamination.WitnessTree.child_height_lt`.
  - `\label{def:witness-tree}`: `Lamination.Decomp.IsWitnessTree`,
    `Lamination.Decomp.IsWitnessTreeFor`.
  - `\label{lem:every-point-has-a-witness-tree}`: `Lamination.mem_hull_iff_exists_witnessTree`.
  - `\label{def:gridded-witness-tree}`: `Lamination.Decomp.gridSet`,
    `Lamination.Decomp.nonGridCoords`, `Lamination.Decomp.AllInGrid`,
    `Lamination.Decomp.IsGridded`, `Lamination.Decomp.isGridded_iff_nodesAtDepth`,
    `Lamination.Decomp.IsGriddedWitnessTreeFor`, `Lamination.Decomp.AdmitsGriddedWitnessTree`.
  - `\label{def:fine-grid}`: `Lamination.Decomp.IsSufficientlyFineGrid`.
  - `\label{lem:new}`: `Lamination.exists_convexComb_barycentric_eq_of_normed`,
    `Lamination.exists_convexComb_barycentric_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_07794
open Set Finset

namespace Lamination

/-! ### 3. Witness Trees, Gridded Witness Trees, and Sufficiently Fine Grids -/

section WitnessTrees

/-- Finite witness trees tracking iterated convex combinations along directions `Fin k`. -/
inductive WitnessTree (V : Type*) (k : ℕ) : Type _
  | leaf (val : V) : WitnessTree V k
  | node (val : V) (dir : Fin k) (children : List (ℝ × WitnessTree V k)) : WitnessTree V k

namespace WitnessTree

variable {V : Type*} {k : ℕ}

/-- The point $v(\mathrm{root}(T)) \in V$ stored at the root of a witness tree. -/
def val : WitnessTree V k → V
  | leaf v => v
  | node v _ _ => v

@[simp, grind =]
theorem val_leaf (v : V) : (WitnessTree.leaf (k := k) v).val = v := rfl

@[simp, grind =]
theorem val_node (v : V) (d : Fin k) (children : List (ℝ × WitnessTree V k)) :
    (WitnessTree.node v d children).val = v := rfl

/-- The height $\mathrm{ht}(T)$ of a witness tree, i.e. the maximum root-to-leaf path length. -/
def height : WitnessTree V k → ℕ
  | leaf _ => 0
  | node _ _ [] => 0
  | node _ _ (c :: cs) => 1 + listMaxHeight (c :: cs)
where
  /-- Maximum height among a list of weighted child subtrees. -/
  listMaxHeight : List (ℝ × WitnessTree V k) → ℕ
    | [] => 0
    | d :: ds => max (height d.2) (listMaxHeight ds)

@[simp, grind =]
theorem height_leaf (v : V) : (WitnessTree.leaf (k := k) v).height = 0 := rfl

@[simp]
theorem height_node_nil (v : V) (d : Fin k) :
    (WitnessTree.node v d ([] : List (ℝ × WitnessTree V k))).height = 0 := rfl

private lemma le_listMaxHeight {children : List (ℝ × WitnessTree V k)}
    {p : ℝ × WitnessTree V k} (hp : p ∈ children) :
    p.2.height ≤ height.listMaxHeight children := by
  induction children with
  | nil => simp at hp
  | cons hd tl ih =>
    rw [height.listMaxHeight]
    rcases List.mem_cons.mp hp with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

/-- Every child subtree $T'$ of an internal node in $T$ has strictly smaller height than $T$. -/
theorem child_height_lt {v : V} {d : Fin k} {children : List (ℝ × WitnessTree V k)}
    {p : ℝ × WitnessTree V k} (hp : p ∈ children) :
    p.2.height < (WitnessTree.node v d children).height := by
  cases hch : children with
  | nil => subst hch; simp at hp
  | cons hd tl =>
    rw [height]
    have hle : p.2.height ≤ height.listMaxHeight (hd :: tl) :=
      le_listMaxHeight (hch ▸ hp)
    omega

/-- The list of node subtrees at depth `d` of a witness tree. -/
def nodesAtDepth : ℕ → WitnessTree V k → List (WitnessTree V k)
  | 0, T => [T]
  | _ + 1, leaf _ => []
  | d + 1, node _ _ children => children.flatMap (fun p ↦ nodesAtDepth d p.2)

@[simp, grind =]
theorem nodesAtDepth_zero (T : WitnessTree V k) : nodesAtDepth 0 T = [T] := rfl

@[simp, grind =]
theorem nodesAtDepth_succ_leaf (d : ℕ) (v : V) :
    nodesAtDepth (d + 1) (WitnessTree.leaf (k := k) v) = [] := rfl

@[simp, grind =]
theorem nodesAtDepth_succ_node (d : ℕ) (v : V) (dir : Fin k)
    (children : List (ℝ × WitnessTree V k)) :
    nodesAtDepth (d + 1) (WitnessTree.node v dir children) =
      children.flatMap (fun p ↦ nodesAtDepth d p.2) := rfl

/-- Size bound showing that a child subtree has strictly smaller `sizeOf` than its parent node. -/
theorem sizeOf_snd_lt_node {v : V} {dir : Fin k}
    {children : List (ℝ × WitnessTree V k)} {p : ℝ × WitnessTree V k} (hp : p ∈ children) :
    sizeOf p.2 < sizeOf (WitnessTree.node v dir children) := by
  have h1 : sizeOf p.2 < sizeOf p := by cases p; simp
  have h2 : sizeOf p < sizeOf children := List.sizeOf_lt_of_mem hp
  simp only [WitnessTree.node.sizeOf_spec]
  omega

/-- Custom structural induction principle for `Lamination.WitnessTree`. -/
theorem recOnSubtrees {P : WitnessTree V k → Prop}
    (hleaf : ∀ v, P (.leaf v))
    (hnode : ∀ v dir children, (∀ p ∈ children, P p.2) → P (.node v dir children))
    (T : WitnessTree V k) : P T :=
  match T with
  | .leaf v => hleaf v
  | .node v dir children =>
    hnode v dir children fun p _hp ↦
      recOnSubtrees hleaf hnode p.2
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node (by assumption)

end WitnessTree

section DecompWitnessTree

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

/-- Validity predicate for a witness tree relative to $S$: every leaf lies in $S$, and every
internal node has non-empty children with positive weights summing to $1$, satisfies the convex
combination identity, preserves $\pi_j$ for $j \ne i(n)$, and recursively has valid child witness
trees. -/
def Decomp.IsWitnessTree (D : Decomp V k) (S : Set V) : WitnessTree V k → Prop
  | .leaf v => v ∈ S
  | .node v dir children =>
    children ≠ [] ∧
    (∀ p ∈ children, 0 < p.1) ∧
    (children.map Prod.fst).sum = 1 ∧
    (children.map (fun p ↦ p.1 • p.2.val)).sum = v ∧
    (∀ p ∈ children, ∀ j ≠ dir, D.projW j p.2.val = D.projW j v) ∧
    (∀ p ∈ children, Decomp.IsWitnessTree D S p.2)
termination_by T => sizeOf T
decreasing_by
  exact WitnessTree.sizeOf_snd_lt_node (by assumption)

variable (D : Decomp V k)

/-- Leaf case of `Lamination.Decomp.IsWitnessTree`. -/
@[simp, grind =]
theorem Decomp.isWitnessTree_leaf_iff (S : Set V) (v : V) :
    D.IsWitnessTree S (.leaf v) ↔ v ∈ S := by
  rw [Decomp.IsWitnessTree]

/-- Internal-node case of `Lamination.Decomp.IsWitnessTree`. -/
@[simp, grind =]
theorem Decomp.isWitnessTree_node_iff (S : Set V) (v : V) (dir : Fin k)
    (children : List (ℝ × WitnessTree V k)) :
    D.IsWitnessTree S (.node v dir children) ↔
      children ≠ [] ∧
      (∀ p ∈ children, 0 < p.1) ∧
      (children.map Prod.fst).sum = 1 ∧
      (children.map (fun p ↦ p.1 • p.2.val)).sum = v ∧
      (∀ p ∈ children, ∀ j ≠ dir, D.projW j p.2.val = D.projW j v) ∧
      (∀ p ∈ children, D.IsWitnessTree S p.2) := by
  rw [Decomp.IsWitnessTree]

/-- $T$ is a valid witness tree for $v$ relative to $S$. -/
def Decomp.IsWitnessTreeFor (S : Set V) (T : WitnessTree V k) (v : V) : Prop :=
  T.val = v ∧ D.IsWitnessTree S T

/-- Characterization of `Lamination.Decomp.IsWitnessTreeFor`. -/
@[simp, grind =]
theorem Decomp.isWitnessTreeFor_iff (S : Set V) (T : WitnessTree V k) (v : V) :
    D.IsWitnessTreeFor S T v ↔ T.val = v ∧ D.IsWitnessTree S T :=
  Iff.rfl

/-- For every valid witness tree $T$, $\pi_i(v(\mathrm{root}(T))) \in \mathrm{conv}(\pi_i(S))$. -/
theorem Decomp.projW_mem_convexHull_image_of_isWitnessTree {S : Set V} {T : WitnessTree V k}
    (hT : D.IsWitnessTree S T) (i : Fin k) :
    D.projW i T.val ∈ convexHull ℝ (D.projW i '' S) := by
  induction T using WitnessTree.recOnSubtrees with
  | hleaf v =>
    rw [D.isWitnessTree_leaf_iff] at hT
    exact subset_convexHull ℝ _ (mem_image_of_mem _ hT)
  | hnode v dir children ih =>
    rcases (D.isWitnessTree_node_iff S v dir children).mp hT with
      ⟨-, hpos, hsum1, hcombo, -, hch⟩
    rw [WitnessTree.val_node, ← hcombo]
    have hmap : D.projW i (children.map (fun p ↦ p.1 • p.2.val)).sum =
        ∑ r : Fin children.length,
          (children.get r).1 • D.projW i (children.get r).2.val := by
      rw [map_list_sum, List.map_map, ← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro m hm1 hm2
        simp
    rw [hmap]
    have hmem_ch :
        ∑ r : Fin children.length, (children.get r).1 • D.projW i (children.get r).2.val ∈
          convexHull ℝ (convexHull ℝ (D.projW i '' S)) := by
      refine mem_convexHull_of_exists_fintype
        (fun r : Fin children.length ↦ (children.get r).1)
        (fun r : Fin children.length ↦ D.projW i (children.get r).2.val)
        (fun r ↦ (hpos _ (List.get_mem _ _)).le) ?_ ?_ rfl
      · rw [← List.sum_ofFn]
        have hmap_fst : List.ofFn (fun r : Fin children.length ↦ (children.get r).1) =
            children.map Prod.fst := by
          apply List.ext_getElem
          · simp
          · intro m hm1 hm2
            simp
        rw [hmap_fst, hsum1]
      · intro r
        exact ih (children.get r) (List.get_mem _ _) (hch _ (List.get_mem _ _))
    exact convexHull_min Set.Subset.rfl (convex_convexHull ℝ _) hmem_ch

/-- Helper: every valid witness tree has its root value in `hull D.admissibleDirs S`. -/
private theorem Decomp.val_mem_hull_of_isWitnessTree {S : Set V} {T : WitnessTree V k}
    (hT : D.IsWitnessTree S T) : T.val ∈ hull D.admissibleDirs S := by
  induction T using WitnessTree.recOnSubtrees with
  | hleaf v =>
    rw [D.isWitnessTree_leaf_iff] at hT
    exact subset_hull D.admissibleDirs S hT
  | hnode v dir children ih =>
    rcases (D.isWitnessTree_node_iff S v dir children).mp hT with
      ⟨_, hpos, hsum1, hcombo, hproj, hch⟩
    rw [WitnessTree.val_node, ← hcombo]
    have hsum_eq : (children.map (fun p ↦ p.1 • p.2.val)).sum =
        ∑ r : Fin children.length, (children.get r).1 • (children.get r).2.val := by
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro m hm1 hm2
        simp
    have hw_eq : (children.map Prod.fst).sum =
        ∑ r : Fin children.length, (children.get r).1 := by
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro m hm1 hm2
        simp
    rw [hsum_eq]
    refine convexComb_mem_hull_of_sub_mem_submodule (Λ := D.admissibleDirs)
      (H := D.U ⊔ D.W dir) (fun x hx ↦ D.mem_admissibleDirs_iff.mpr ⟨dir, hx⟩)
      Finset.univ (fun r ↦ (children.get r).2.val) (fun r ↦ (children.get r).1)
      (fun r _ ↦ ih _ (List.get_mem _ _) (hch _ (List.get_mem _ _)))
      (fun r _ s _ ↦ (D.sub_mem_U_sup_W_iff dir _ _).mpr fun j hj ↦ by
        rw [hproj _ (List.get_mem _ _) j hj, hproj _ (List.get_mem _ _) j hj])
      (fun r _ ↦ (hpos _ (List.get_mem _ _)).le) (by rw [← hw_eq, hsum1])

/-- Over any finite-dimensional real vector space, $v \in G_\Lambda^{(\infty)}(S)$ if and only if
$v$ admits a valid witness tree relative to $S$. -/
theorem mem_hull_iff_exists_witnessTree [FiniteDimensional ℝ V] {D : Decomp V k}
    {S : Set V} {v : V} :
    v ∈ hull D.admissibleDirs S ↔ ∃ T : WitnessTree V k, D.IsWitnessTreeFor S T v := by
  constructor
  · intro hv
    rw [← D.tildeHull_eq_hull, D.mem_tildeHull_iff] at hv
    obtain ⟨t, ht⟩ := hv
    induction t generalizing v with
    | zero =>
      exact ⟨.leaf v, rfl, (D.isWitnessTree_leaf_iff S v).mpr ht⟩
    | succ t ih =>
      rw [D.tildeIter_succ, D.mem_tildeStep_iff] at ht
      obtain ⟨i, p, pts, l, hp1, -, hlpos, hl1, hpts, hproj, hsum⟩ := ht
      choose T hTval hTwit using fun r : Fin p ↦ ih (hpts r)
      let children : List (ℝ × WitnessTree V k) := List.ofFn fun r : Fin p ↦ (l r, T r)
      refine ⟨.node v i children, rfl, ?_⟩
      rw [D.isWitnessTree_node_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hnil
        have hlen := congrArg List.length hnil
        simp [children] at hlen
        omega
      · intro q hq
        rw [List.mem_ofFn] at hq
        obtain ⟨r, rfl⟩ := hq
        exact hlpos r
      · simp [children, List.sum_ofFn, hl1]
      · have hmap : children.map (fun q ↦ q.1 • q.2.val) =
            List.ofFn fun r : Fin p ↦ l r • pts r := by
          simp [children, List.map_ofFn, Function.comp_def, hTval]
        rw [hmap, List.sum_ofFn, hsum]
      · intro q hq j hj
        rw [List.mem_ofFn] at hq
        obtain ⟨r, rfl⟩ := hq
        have h1 : ∀ s : Fin p, D.projW j (pts s) = D.projW j (pts r) := fun s ↦
          hproj j hj s r
        calc D.projW j (T r).val = D.projW j (pts r) := by rw [hTval r]
          _ = ∑ s : Fin p, l s • D.projW j (pts r) := by
            rw [← Finset.sum_smul, hl1, one_smul]
          _ = ∑ s : Fin p, l s • D.projW j (pts s) :=
            Finset.sum_congr rfl fun s _ ↦ by rw [h1 s]
          _ = D.projW j (∑ s : Fin p, l s • pts s) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by rw [map_smul]
          _ = D.projW j v := by rw [hsum]
      · intro q hq
        rw [List.mem_ofFn] at hq
        obtain ⟨r, rfl⟩ := hq
        exact hTwit r
  · rintro ⟨T, rfl, hT⟩
    exact D.val_mem_hull_of_isWitnessTree hT

/-! #### Grids, Gridded Witness Trees, and Sufficiently Fine Grids -/

/-- The finite Cartesian grid $\mathcal{G} = \mathcal{G}^{(1)} \times \cdots \times
\mathcal{G}^{(k)} \subseteq W$ associated to coordinate grid sets
$G : \mathrm{Fin}\,k \to \mathrm{Set}\,V$. -/
noncomputable def Decomp.gridSet (G : Fin k → Set V) : Set V :=
  {w ∈ (⨆ i, D.W i : Submodule ℝ V) | ∀ i, D.projW i w ∈ G i}

/-- Definitional unfolding of `Lamination.Decomp.gridSet`. -/
theorem Decomp.gridSet_def (G : Fin k → Set V) :
    D.gridSet G = {w ∈ (⨆ i, D.W i : Submodule ℝ V) | ∀ i, D.projW i w ∈ G i} := rfl

/-- Membership characterization for `Lamination.Decomp.gridSet`. -/
@[simp, grind =]
theorem Decomp.mem_gridSet_iff {G : Fin k → Set V} {w : V} :
    w ∈ D.gridSet G ↔ w ∈ (⨆ i, D.W i : Submodule ℝ V) ∧ ∀ i, D.projW i w ∈ G i :=
  Iff.rfl

/-- If each coordinate grid $G_i \subseteq W_i$ is finite, then `D.gridSet G` is finite. -/
theorem Decomp.finite_gridSet {G : Fin k → Set V} (hfin : ∀ i, (G i).Finite) :
    (D.gridSet G).Finite := by
  let f : (∀ i : Fin k, G i) → V := fun g ↦ ∑ i : Fin k, (g i : V)
  have hsub : D.gridSet G ⊆ Set.range f := by
    intro w hw
    rcases (D.mem_gridSet_iff).mp hw with ⟨hwW, hwg⟩
    refine ⟨fun i ↦ ⟨D.projW i w, hwg i⟩, ?_⟩
    dsimp [f]
    rw [← D.projTotal_apply w]
    exact D.projTotal_of_mem_W hwW
  have : Finite (∀ i : Fin k, G i) := by
    have _inst : ∀ i, Finite (G i) := fun i ↦ (hfin i).to_subtype
    exact Pi.finite
  exact (Set.finite_range f).subset hsub

/-- The set of non-grid coordinate indices $\mathcal{I}_{\mathcal{G}}(v) = \{i \mid \pi_i(v) \notin
G_i\}$. -/
noncomputable def Decomp.nonGridCoords (G : Fin k → Set V) (v : V) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i ↦ D.projW i v ∉ G i

/-- Membership characterization for `Lamination.Decomp.nonGridCoords`. -/
@[simp, grind =]
theorem Decomp.mem_nonGridCoords_iff {G : Fin k → Set V} {v : V} {i : Fin k} :
    i ∈ D.nonGridCoords G v ↔ D.projW i v ∉ G i := by
  classical
  simp [Decomp.nonGridCoords]

/-- All coordinates of $v$ outside the list `rem` belong to the grid $G$. -/
noncomputable def Decomp.AllInGrid (G : Fin k → Set V) (rem : List (Fin k)) (v : V) : Prop :=
  ∀ i : Fin k, i ∉ rem → D.projW i v ∈ G i

/-- Characterization of `Lamination.Decomp.AllInGrid`. -/
@[simp, grind =]
theorem Decomp.allInGrid_iff (G : Fin k → Set V) (rem : List (Fin k)) (v : V) :
    D.AllInGrid G rem v ↔ ∀ i : Fin k, i ∉ rem → D.projW i v ∈ G i :=
  Iff.rfl

/-- Structural recursive formulation of a $(\Pi, \mathcal{G})$-gridded witness tree. Given the
remaining prescribed coordinate list `rem`:
- every node satisfies `AllInGrid G rem T.val`;
- if `rem = i :: rest`, then the root of $T$ is an internal node with splitting direction `i` and
  all children recursively satisfy `IsGridded G rest`. -/
noncomputable def Decomp.IsGridded (D : Decomp V k) (G : Fin k → Set V) :
    List (Fin k) → WitnessTree V k → Prop
  | [], .leaf v => D.AllInGrid G [] v
  | [], .node v _ children => D.AllInGrid G [] v ∧ ∀ p ∈ children, Decomp.IsGridded D G [] p.2
  | _ :: _, .leaf _ => False
  | i :: rest, .node v dir children =>
    D.AllInGrid G (i :: rest) v ∧ dir = i ∧ ∀ p ∈ children, Decomp.IsGridded D G rest p.2
termination_by _ T => sizeOf T
decreasing_by
  all_goals exact WitnessTree.sizeOf_snd_lt_node (by assumption)

/-- Leaf case of `Lamination.Decomp.IsGridded` when the remaining coordinate list is empty. -/
@[simp, grind =]
theorem Decomp.isGridded_nil_leaf_iff (G : Fin k → Set V) (v : V) :
    D.IsGridded G [] (.leaf v) ↔ D.AllInGrid G [] v := by
  rw [Decomp.IsGridded]

/-- Internal-node case of `Lamination.Decomp.IsGridded` when the remaining coordinate list is
empty. -/
@[simp, grind =]
theorem Decomp.isGridded_nil_node_iff (G : Fin k → Set V) (v : V) (dir : Fin k)
    (children : List (ℝ × WitnessTree V k)) :
    D.IsGridded G [] (.node v dir children) ↔
      D.AllInGrid G [] v ∧ ∀ p ∈ children, D.IsGridded G [] p.2 := by
  rw [Decomp.IsGridded]

/-- Leaf case of `Lamination.Decomp.IsGridded` when the remaining coordinate list is nonempty. -/
@[simp, grind =]
theorem Decomp.isGridded_cons_leaf_iff (G : Fin k → Set V) (i : Fin k) (rest : List (Fin k))
    (v : V) : D.IsGridded G (i :: rest) (.leaf v) ↔ False := by
  rw [Decomp.IsGridded]

/-- Internal-node case of `Lamination.Decomp.IsGridded` when the remaining coordinate list is
nonempty. -/
@[simp, grind =]
theorem Decomp.isGridded_cons_node_iff (G : Fin k → Set V) (i : Fin k) (rest : List (Fin k))
    (v : V) (dir : Fin k) (children : List (ℝ × WitnessTree V k)) :
    D.IsGridded G (i :: rest) (.node v dir children) ↔
      D.AllInGrid G (i :: rest) v ∧ dir = i ∧ ∀ p ∈ children, D.IsGridded G rest p.2 := by
  rw [Decomp.IsGridded]

/-- Equivalence between `Lamination.Decomp.IsGridded` and the depth-level characterization over
`WitnessTree.nodesAtDepth`. -/
theorem Decomp.isGridded_iff_nodesAtDepth (G : Fin k → Set V) (order : List (Fin k))
    (T : WitnessTree V k) :
    D.IsGridded G order T ↔
      ∀ d : ℕ, ∀ N ∈ T.nodesAtDepth d,
        D.AllInGrid G (order.drop d) N.val ∧
        (∀ hd : d < order.length, ∃ v children, N = .node v (order[d]'hd) children) := by
  induction order generalizing T with
  | nil =>
    induction T using WitnessTree.recOnSubtrees with
    | hleaf v =>
      simp only [isGridded_nil_leaf_iff, List.drop_nil, List.length_nil, Nat.not_lt_zero,
        IsEmpty.forall_iff, and_true]
      constructor
      · intro hv d N hN
        cases d with
        | zero =>
          simp only [WitnessTree.nodesAtDepth_zero, List.mem_singleton] at hN
          subst hN
          exact hv
        | succ d =>
          simp at hN
      · intro h
        exact h 0 (.leaf v) (by simp)
    | hnode v dir children ih =>
      constructor
      · intro h d N hN
        rw [D.isGridded_nil_node_iff] at h
        cases d with
        | zero =>
          simp only [WitnessTree.nodesAtDepth_zero, List.mem_singleton] at hN
          subst hN
          exact ⟨h.1, fun hd ↦ absurd hd (Nat.not_lt_zero _)⟩
        | succ d =>
          simp only [WitnessTree.nodesAtDepth_succ_node, List.mem_flatMap] at hN
          obtain ⟨p, hp, hNp⟩ := hN
          have ih_p := (ih p hp).mp (h.2 p hp) d N hNp
          simpa using ih_p
      · intro h
        rw [D.isGridded_nil_node_iff]
        refine ⟨(h 0 (.node v dir children) (by simp)).1, fun p hp ↦ (ih p hp).mpr ?_⟩
        intro d N hN
        simpa using h (d + 1) N (by
          simp only [WitnessTree.nodesAtDepth_succ_node, List.mem_flatMap]
          exact ⟨p, hp, hN⟩)
  | cons i rest ih =>
    cases T with
    | leaf v =>
      constructor
      · intro h
        exact False.elim ((D.isGridded_cons_leaf_iff G i rest v).mp h)
      · intro h
        obtain ⟨-, h0⟩ := h 0 (.leaf v) (by simp)
        obtain ⟨w, ch, hw⟩ := h0 (by simp)
        cases hw
    | node v dir children =>
      constructor
      · intro h d N hN
        rw [D.isGridded_cons_node_iff] at h
        cases d with
        | zero =>
          simp only [WitnessTree.nodesAtDepth_zero, List.mem_singleton] at hN
          subst hN
          rcases h with ⟨hgrid, rfl, -⟩
          exact ⟨hgrid, fun _ ↦ ⟨v, children, rfl⟩⟩
        | succ d =>
          simp only [WitnessTree.nodesAtDepth_succ_node, List.mem_flatMap] at hN
          obtain ⟨p, hp, hNp⟩ := hN
          simpa using (ih p.2).mp (h.2.2 p hp) d N hNp
      · intro h
        have h0 := h 0 (.node v dir children) (by simp)
        obtain ⟨w, ch, hw⟩ := h0.2 (by simp)
        cases hw
        rw [D.isGridded_cons_node_iff]
        refine ⟨h0.1, rfl, fun p hp ↦ (ih p.2).mpr fun d N hN ↦ ?_⟩
        simpa using h (d + 1) N (by
          simp only [WitnessTree.nodesAtDepth_succ_node, List.mem_flatMap]
          exact ⟨p, hp, hN⟩)

/-- A $(\Pi, \mathcal{G})$-gridded witness tree for $v$ relative to $S$: $T$ is a valid witness tree
for $v$, `order` is a duplicate-free list whose underlying finset equals `D.nonGridCoords G v`, and
`D.IsGridded G order T`. -/
noncomputable def Decomp.IsGriddedWitnessTreeFor (G : Fin k → Set V) (order : List (Fin k))
    (S : Set V) (T : WitnessTree V k) (v : V) : Prop :=
  D.IsWitnessTreeFor S T v ∧ order.Nodup ∧ order.toFinset = D.nonGridCoords G v ∧
    D.IsGridded G order T

/-- Characterization of `Lamination.Decomp.IsGriddedWitnessTreeFor`. -/
@[simp, grind =]
theorem Decomp.isGriddedWitnessTreeFor_iff (G : Fin k → Set V) (order : List (Fin k)) (S : Set V)
    (T : WitnessTree V k) (v : V) :
    D.IsGriddedWitnessTreeFor G order S T v ↔
      D.IsWitnessTreeFor S T v ∧ order.Nodup ∧ order.toFinset = D.nonGridCoords G v ∧
        D.IsGridded G order T :=
  Iff.rfl

/-- $v$ admits a $\mathcal{G}$-gridded witness tree relative to $S$. -/
noncomputable def Decomp.AdmitsGriddedWitnessTree (G : Fin k → Set V) (S : Set V) (v : V) :
    Prop :=
  ∃ order : List (Fin k), ∃ T : WitnessTree V k, D.IsGriddedWitnessTreeFor G order S T v

/-- Characterization of `Lamination.Decomp.AdmitsGriddedWitnessTree`. -/
@[simp, grind =]
theorem Decomp.admitsGriddedWitnessTree_iff (G : Fin k → Set V) (S : Set V) (v : V) :
    D.AdmitsGriddedWitnessTree G S v ↔
      ∃ order : List (Fin k), ∃ T : WitnessTree V k, D.IsGriddedWitnessTreeFor G order S T v :=
  Iff.rfl

/-- A grid $G$ is sufficiently fine for $S$ if each $G_i \subseteq W_i$ is finite,
$\pi(S) \subseteq \mathcal{G}$, and every point $v \in G_\Lambda^{(\infty)}(S)$ admits a
$\mathcal{G}$-gridded witness tree. -/
noncomputable def Decomp.IsSufficientlyFineGrid (G : Fin k → Set V) (S : Set V) : Prop :=
  (∀ i, (G i).Finite ∧ G i ⊆ D.W i) ∧
    D.projTotal '' S ⊆ D.gridSet G ∧
    ∀ v ∈ hull D.admissibleDirs S, D.AdmitsGriddedWitnessTree G S v

/-- Characterization of `Lamination.Decomp.IsSufficientlyFineGrid`. -/
@[simp, grind =]
theorem Decomp.isSufficientlyFineGrid_iff (G : Fin k → Set V) (S : Set V) :
    D.IsSufficientlyFineGrid G S ↔
      (∀ i, (G i).Finite ∧ G i ⊆ D.W i) ∧
        D.projTotal '' S ⊆ D.gridSet G ∧
        ∀ v ∈ hull D.admissibleDirs S, D.AdmitsGriddedWitnessTree G S v :=
  Iff.rfl

end DecompWitnessTree

end WitnessTrees

/-! ### 4. Barycentric Extreme-Point Decomposition -/

section BarycentricDecomposition

section NormedVersion

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper: the fiber polytope $P_v = \{\lambda \in \Delta(\iota) \mid \sum_i \lambda_i p_i = v\}$
is compact and convex. -/
private lemma isCompact_barycentricFiber (p : ι → E) (v : E) :
    IsCompact {l : ι → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧ ∑ i, l i • p i = v} := by
  have hunit : IsCompact (Set.univ.pi fun (_ : ι) ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsum_cont : Continuous fun l : ι → ℝ ↦ ∑ i, l i := by fun_prop
  have hsum_closed : IsClosed {l : ι → ℝ | ∑ i, l i = 1} :=
    isClosed_eq hsum_cont continuous_const
  have hvec_cont : Continuous fun l : ι → ℝ ↦ ∑ i, l i • p i := by fun_prop
  have hvec_closed : IsClosed {l : ι → ℝ | ∑ i, l i • p i = v} :=
    isClosed_eq hvec_cont continuous_const
  have hsub : {l : ι → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧ ∑ i, l i • p i = v} =
      ((Set.univ.pi fun (_ : ι) ↦ Set.Icc (0 : ℝ) 1) ∩ {l : ι → ℝ | ∑ i, l i = 1}) ∩
        {l : ι → ℝ | ∑ i, l i • p i = v} := by
    ext l
    refine ⟨fun ⟨hl0, hl1, hlv⟩ ↦ ⟨⟨fun i _ ↦ ⟨hl0 i, ?_⟩, hl1⟩, hlv⟩,
      fun ⟨⟨hl, hl1⟩, hlv⟩ ↦ ⟨fun i ↦ (hl i (Set.mem_univ i)).1, hl1, hlv⟩⟩
    exact hl1 ▸ Finset.single_le_sum (fun j _ ↦ hl0 j) (Finset.mem_univ i)
  rw [hsub]
  exact (hunit.inter_right hsum_closed).inter_right hvec_closed

private lemma convex_barycentricFiber (p : ι → E) (v : E) :
    Convex ℝ {l : ι → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧ ∑ i, l i • p i = v} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.1, hy.2.1]
    linarith
  · calc ∑ i, (a • x + b • y) i • p i
        = ∑ i, (a • (x i • p i) + b • (y i • p i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]
      _ = a • (∑ i, x i • p i) + b • (∑ i, y i • p i) := by
          rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
      _ = v := by
          rw [hx.2.2, hy.2.2, ← add_smul, hab, one_smul]

/-- Let $p : \iota \to E$ be a finite family of points in a real normed space, and let
$v = \sum_i \alpha_i p_i$ be a convex combination. Let $\mathcal{S}$ be the set of subsets
$\sigma \subseteq \iota$ whose points $\{p_i : i \in \sigma\}$ are affinely independent and satisfy
$v \in \mathrm{relint}(\mathrm{conv}\{p_i : i \in \sigma\})$, and for each $\sigma \in \mathcal{S}$
let $I_\sigma$ be the unique barycentric coordinate vector supported on $\sigma$. Then $\alpha$ is a
convex combination of $\{I_\sigma : \sigma \in \mathcal{S}\}$. -/
theorem exists_convexComb_barycentric_eq_of_normed
    (p : ι → E) {v : E} {α : ι → ℝ} (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1)
    (hαv : ∑ i, α i • p i = v) :
    ∃ (σs : Finset (Finset ι)) (t : Finset ι → ℝ) (bary : Finset ι → ι → ℝ),
      (∀ σ ∈ σs,
        AffineIndependent ℝ (fun j : σ ↦ p j.1) ∧
        v ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range (fun j : σ ↦ p j.1))) ∧
        (∀ i ∉ σ, bary σ i = 0) ∧
        (∀ i ∈ σ, 0 < bary σ i) ∧
        ∑ i ∈ σ, bary σ i = 1 ∧
        ∑ i ∈ σ, bary σ i • p i = v) ∧
      (∀ σ ∈ σs, 0 ≤ t σ) ∧
      ∑ σ ∈ σs, t σ = 1 ∧
      ∀ i, α i = ∑ σ ∈ σs, t σ * bary σ i := by
  classical
  let P : Set (ι → ℝ) := {l : ι → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧ ∑ i, l i • p i = v}
  have hP_comp : IsCompact P := isCompact_barycentricFiber p v
  have hP_conv : Convex ℝ P := convex_barycentricFiber p v
  have hαP : α ∈ P := ⟨hα0, hα1, hαv⟩
  have hα_ext : α ∈ convexHull ℝ (P.extremePoints ℝ) := by
    rw [hP_comp.convexHull_extremePoints hP_conv]
    exact hαP
  obtain ⟨κ, _, extFam, tFam, hext_sub, -, htFam_pos, htFam_sum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hα_ext
  have hext_aff : ∀ k : κ,
      AffineIndependent ℝ (fun j : {i : ι // 0 < extFam k i} ↦ p j.1) := by
    intro k
    have hk_ext : extFam k ∈ P.extremePoints ℝ := hext_sub (mem_range_self k)
    let σ : Finset ι := Finset.univ.filter fun i ↦ 0 < extFam k i
    by_contra hnot
    rw [affineIndependent_iff_of_fintype] at hnot
    push Not at hnot
    obtain ⟨c0, hc0_sum, hc0_v, j0, hc0_ne⟩ := hnot
    rw [Finset.weightedVSub_eq_linear_combination _ hc0_sum] at hc0_v
    let c : ι → ℝ := fun i ↦ if hi : 0 < extFam k i then c0 ⟨i, hi⟩ else 0
    let eσ : {i : ι // 0 < extFam k i} ≃ (σ : Set ι) :=
      { toFun := fun i ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
        invFun := fun i ↦ ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hc_sum : ∑ i, c i = 0 := by
      have h1 : ∑ i : {i : ι // 0 < extFam k i}, c0 i = ∑ i ∈ σ, c i := by
        rw [← Finset.sum_coe_sort σ c]
        refine Fintype.sum_equiv eσ c0 (fun i ↦ c i.1) fun i ↦ ?_
        have hce : c (eσ i).1 = if hi : 0 < extFam k i.1 then c0 ⟨i.1, hi⟩ else 0 := rfl
        rw [hce, dite_eq_left i.2]
      have h2 : ∑ i ∈ σ, c i = ∑ i : ι, c i :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
          have hni : ¬(0 < extFam k i) := fun h ↦
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact dite_eq_right hni
      rw [← h2, ← h1]
      exact hc0_sum
    have hc_v : ∑ i, c i • p i = 0 := by
      have h1 : ∑ i : {i : ι // 0 < extFam k i}, c0 i • p i.1 = ∑ i ∈ σ, c i • p i := by
        rw [← Finset.sum_coe_sort σ (fun i ↦ c i • p i)]
        refine Fintype.sum_equiv eσ (fun i ↦ c0 i • p i.1) (fun i ↦ c i.1 • p i.1) fun i ↦ ?_
        dsimp [c, eσ]
        rw [dite_eq_left i.2]
      have h2 : ∑ i ∈ σ, c i • p i = ∑ i : ι, c i • p i :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
          have hni : ¬(0 < extFam k i) := fun h ↦
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          dsimp [c]
          rw [dite_eq_right hni, zero_smul]
      rw [← h2, ← h1]
      exact hc0_v
    have hσ_ne : σ.Nonempty := ⟨j0.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j0.2⟩⟩
    have hc_pos : 0 < σ.sup' hσ_ne (fun i ↦ |c i|) := by
      rw [Finset.lt_sup'_iff]
      refine ⟨j0.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j0.2⟩, ?_⟩
      simpa [c, j0.2] using abs_pos.mpr hc0_ne
    let M : ℝ := σ.sup' hσ_ne (fun i ↦ |c i|)
    let m : ℝ := σ.inf' hσ_ne (fun i ↦ extFam k i)
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    let ε : ℝ := m / (2 * M)
    have hε_pos : 0 < ε := div_pos hm_pos (mul_pos two_pos hc_pos)
    let lPlus : ι → ℝ := fun i ↦ extFam k i + ε * c i
    let lMinus : ι → ℝ := fun i ↦ extFam k i - ε * c i
    have hbound_of : ∀ i ∈ σ, ε * |c i| ≤ m / 2 := fun i hiσ ↦ by
      have hM_ge : |c i| ≤ M := Finset.le_sup' (fun j ↦ |c j|) hiσ
      dsimp [ε]
      calc (m / (2 * M)) * |c i| = (m / 2) * (|c i| / M) := by ring
        _ ≤ (m / 2) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one hc_pos).mpr hM_ge) (by positivity)
        _ = m / 2 := mul_one _
    have hlPlus_nn : ∀ i, 0 ≤ lPlus i := fun i ↦ by
      by_cases hi : 0 < extFam k i
      · have hiσ : i ∈ σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hm_le : m ≤ extFam k i := Finset.inf'_le _ hiσ
        have hbound := hbound_of i hiσ
        have hci_abs : -(ε * |c i|) ≤ ε * c i := by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_abs_le (c i)) hε_pos.le
        dsimp [lPlus]
        linarith
      · have h0 : c i = 0 := by simp [c, hi]
        have he0 : 0 ≤ extFam k i := hk_ext.1.1 i
        simp [lPlus, h0, he0]
    have hlMinus_nn : ∀ i, 0 ≤ lMinus i := fun i ↦ by
      by_cases hi : 0 < extFam k i
      · have hiσ : i ∈ σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hm_le : m ≤ extFam k i := Finset.inf'_le _ hiσ
        have hbound := hbound_of i hiσ
        have hci_abs : ε * c i ≤ ε * |c i| :=
          mul_le_mul_of_nonneg_left (le_abs_self (c i)) hε_pos.le
        dsimp [lMinus]
        linarith
      · have h0 : c i = 0 := by simp [c, hi]
        have he0 : 0 ≤ extFam k i := hk_ext.1.1 i
        simp [lMinus, h0, he0]
    have hlPlus_P : lPlus ∈ P := ⟨hlPlus_nn, by
      simp [lPlus, Finset.sum_add_distrib, ← Finset.mul_sum, hc_sum, hk_ext.1.2.1], by
      simp only [lPlus, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hc_v,
        smul_zero, add_zero, hk_ext.1.2.2]⟩
    have hlMinus_P : lMinus ∈ P := ⟨hlMinus_nn, by
      simp [lMinus, Finset.sum_sub_distrib, ← Finset.mul_sum, hc_sum, hk_ext.1.2.1], by
      simp only [lMinus, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hc_v,
        smul_zero, sub_zero, hk_ext.1.2.2]⟩
    have hmid : extFam k ∈ openSegment ℝ lPlus lMinus := by
      refine ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i
      simp [lPlus, lMinus]
      ring
    have heq := (mem_extremePoints_iff_left.mp hk_ext).2 lPlus hlPlus_P lMinus hlMinus_P hmid
    have hj0_eq := congrFun heq j0.1
    dsimp [lPlus] at hj0_eq
    have hc_j0 : c j0.1 = 0 := by
      have : ε * c j0.1 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hε_pos.ne'
    exact hc0_ne (by simpa [c, j0.2] using hc_j0)
  -- Group extreme-point terms by their support finsets `suppOf k`.
  let suppOf (k : κ) : Finset ι := Finset.univ.filter fun i ↦ 0 < extFam k i
  let σs : Finset (Finset ι) := Finset.univ.image suppOf
  have haff_of : ∀ k : κ, AffineIndependent ℝ (fun j : (suppOf k : Set ι) ↦ p j.1) := fun k ↦ by
    let e : (suppOf k : Set ι) ≃ {i : ι // 0 < extFam k i} :=
      { toFun := fun j ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
        invFun := fun j ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (hext_aff k).comp_embedding e.toEmbedding
  -- Because two points in `P` with the same affinely independent support coincide, `extFam` depends
  -- only on `suppOf k`.
  have hext_unique : ∀ k₁ k₂ : κ, suppOf k₁ = suppOf k₂ → extFam k₁ = extFam k₂ := by
    intro k₁ k₂ hsupp
    have hk₁P := (hext_sub (mem_range_self k₁)).1
    have hk₂P := (hext_sub (mem_range_self k₂)).1
    have haff₁ := haff_of k₁
    ext i
    by_cases hi : i ∈ suppOf k₁
    · have h1sum : ∑ j : (suppOf k₁ : Set ι), extFam k₁ j.1 =
          ∑ j : (suppOf k₁ : Set ι), extFam k₂ j.1 := by
        have hcoe1 : (∑ j : (suppOf k₁ : Set ι), extFam k₁ j.1) =
            ∑ j ∈ suppOf k₁, extFam k₁ j := Finset.sum_coe_sort (suppOf k₁) (extFam k₁)
        have hcoe2 : (∑ j : (suppOf k₁ : Set ι), extFam k₂ j.1) =
            ∑ j ∈ suppOf k₁, extFam k₂ j := Finset.sum_coe_sort (suppOf k₁) (extFam k₂)
        rw [hcoe1, hcoe2]
        have hsum1 : ∑ j ∈ suppOf k₁, extFam k₁ j = ∑ j : ι, extFam k₁ j := by
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          have hle : extFam k₁ j ≤ 0 := by simpa [suppOf] using hj
          exact le_antisymm hle (hk₁P.1 j)
        have hsum2 : ∑ j ∈ suppOf k₁, extFam k₂ j = ∑ j : ι, extFam k₂ j := by
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          have hj2 : j ∉ suppOf k₂ := hsupp ▸ hj
          have hle : extFam k₂ j ≤ 0 := by simpa [suppOf] using hj2
          exact le_antisymm hle (hk₂P.1 j)
        rw [hsum1, hsum2, hk₁P.2.1, hk₂P.2.1]
      have hvsum : ∑ j : (suppOf k₁ : Set ι), extFam k₁ j.1 • p j.1 =
          ∑ j : (suppOf k₁ : Set ι), extFam k₂ j.1 • p j.1 := by
        have hcoe1 : (∑ j : (suppOf k₁ : Set ι), extFam k₁ j.1 • p j.1) =
            ∑ j ∈ suppOf k₁, extFam k₁ j • p j :=
          Finset.sum_coe_sort (suppOf k₁) (fun j ↦ extFam k₁ j • p j)
        have hcoe2 : (∑ j : (suppOf k₁ : Set ι), extFam k₂ j.1 • p j.1) =
            ∑ j ∈ suppOf k₁, extFam k₂ j • p j :=
          Finset.sum_coe_sort (suppOf k₁) (fun j ↦ extFam k₂ j • p j)
        rw [hcoe1, hcoe2]
        have hv1 : ∑ j ∈ suppOf k₁, extFam k₁ j • p j = ∑ j : ι, extFam k₁ j • p j := by
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          have hle : extFam k₁ j ≤ 0 := by simpa [suppOf] using hj
          rw [le_antisymm hle (hk₁P.1 j), zero_smul]
        have hv2 : ∑ j ∈ suppOf k₁, extFam k₂ j • p j = ∑ j : ι, extFam k₂ j • p j := by
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          have hj2 : j ∉ suppOf k₂ := hsupp ▸ hj
          have hle : extFam k₂ j ≤ 0 := by simpa [suppOf] using hj2
          rw [le_antisymm hle (hk₂P.1 j), zero_smul]
        rw [hv1, hv2, hk₁P.2.2, hk₂P.2.2]
      exact haff₁.eq_of_sum_eq_sum h1sum hvsum ⟨i, hi⟩ (Finset.mem_univ _)
    · have hi₁ : extFam k₁ i = 0 := by
        have hle : extFam k₁ i ≤ 0 := by simpa [suppOf] using hi
        exact le_antisymm hle (hk₁P.1 i)
      have hi₂ : extFam k₂ i = 0 := by
        have hi₂' : i ∉ suppOf k₂ := hsupp ▸ hi
        have hle : extFam k₂ i ≤ 0 := by simpa [suppOf] using hi₂'
        exact le_antisymm hle (hk₂P.1 i)
      rw [hi₁, hi₂]
  let t : Finset ι → ℝ := fun σ ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ suppOf k = σ), tFam k
  let bary : Finset ι → ι → ℝ := fun σ ↦
    if h : ∃ k : κ, suppOf k = σ then extFam h.choose else 0
  refine ⟨σs, t, bary, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hσ
    have hex : ∃ k' : κ, suppOf k' = suppOf k := ⟨k, rfl⟩
    have hbary_eq : bary (suppOf k) = extFam k := by
      dsimp [bary]
      rw [dite_eq_left hex]
      exact hext_unique hex.choose k hex.choose_spec
    have hkP := (hext_sub (mem_range_self k)).1
    have haff := haff_of k
    have hsub_eq : ∀ f : ι → ℝ, (∀ i ∉ suppOf k, f i = 0) →
        ∑ i ∈ suppOf k, f i = ∑ i : ι, f i := fun f hf ↦
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hf i hi
    have hzero : ∀ i ∉ suppOf k, bary (suppOf k) i = 0 := fun i hi ↦ by
      rw [hbary_eq]
      have hle : extFam k i ≤ 0 := by simpa [suppOf] using hi
      exact le_antisymm hle (hkP.1 i)
    have hpos : ∀ i ∈ suppOf k, 0 < bary (suppOf k) i := fun i hi ↦ by
      rw [hbary_eq]
      exact (Finset.mem_filter.mp hi).2
    have hsum1 : ∑ i ∈ suppOf k, bary (suppOf k) i = 1 := by
      rw [hsub_eq _ hzero, hbary_eq]
      exact hkP.2.1
    have hsumv : ∑ i ∈ suppOf k, bary (suppOf k) i • p i = v := by
      have h0v : ∀ i ∉ suppOf k, bary (suppOf k) i • p i = 0 := fun i hi ↦ by
        rw [hzero i hi, zero_smul]
      rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ h0v i hi, hbary_eq]
      exact hkP.2.2
    refine ⟨haff, ?_, hzero, hpos, hsum1, hsumv⟩
    -- Use `TauCeti`'s `AffineIndependent.mem_intrinsicInterior_convexHull_iff`.
    have hmem_int : v ∈ intrinsicInterior ℝ
        (convexHull ℝ (Set.range (fun j : (suppOf k : Set ι) ↦ p j.1))) := by
      rw [haff.mem_intrinsicInterior_convexHull_iff]
      have hcoe1 : (∑ j : (suppOf k : Set ι), bary (suppOf k) j.1) =
          ∑ j ∈ suppOf k, bary (suppOf k) j := Finset.sum_coe_sort (suppOf k) (bary (suppOf k))
      have hsum1_coe : ∑ j : (suppOf k : Set ι), bary (suppOf k) j.1 = 1 := hcoe1.trans hsum1
      refine ⟨fun j ↦ bary (suppOf k) j.1, fun j ↦ hpos j.1 j.2, hsum1_coe, ?_⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum1_coe]
      have hcoev : (∑ j : (suppOf k : Set ι), bary (suppOf k) j.1 • p j.1) =
          ∑ j ∈ suppOf k, bary (suppOf k) j • p j :=
        Finset.sum_coe_sort (suppOf k) (fun j ↦ bary (suppOf k) j • p j)
      rw [hcoev]
      exact hsumv
    exact hmem_int
  · intro σ _
    exact Finset.sum_nonneg fun k _ ↦ (htFam_pos k).le
  · dsimp [t, σs]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image suppOf) (g := suppOf)
      (fun k _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k)) tFam
    exact hfib.trans htFam_sum
  · intro i
    have hα_i : α i = ∑ k : κ, tFam k * extFam k i := by
      have h1 := congrFun hcomb i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1.symm
    rw [hα_i]
    dsimp [t, σs]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image suppOf)
      (g := suppOf) (fun k _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k))
      (fun k ↦ tFam k * extFam k i)]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    obtain ⟨k₀, -, rfl⟩ := Finset.mem_image.mp hσ
    have hex : ∃ k' : κ, suppOf k' = suppOf k₀ := ⟨k₀, rfl⟩
    have hbary_k : ∀ k ∈ Finset.univ.filter (fun k ↦ suppOf k = suppOf k₀),
        extFam k i = bary (suppOf k₀) i := fun k hk ↦ by
      have hks : suppOf k = suppOf k₀ := (Finset.mem_filter.mp hk).2
      dsimp [bary]
      rw [dite_eq_left hex]
      exact congrFun (hext_unique k hex.choose (hks.trans hex.choose_spec.symm)) i
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hbary_k k hk]

end NormedVersion

section AlgebraicVersion

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Let $E$ be any finite-dimensional real vector space (no norm required) and $p : \iota \to E$ a
finite family with $v = \sum_i \alpha_i p_i$ a convex combination. Then $\alpha$ is a convex
combination of unique strictly positive barycentric coordinate vectors $I_\sigma$ supported on
affinely independent subsets $\sigma \subseteq \iota$. -/
theorem exists_convexComb_barycentric_eq
    (p : ι → E) {v : E} {α : ι → ℝ} (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1)
    (hαv : ∑ i, α i • p i = v) :
    ∃ (σs : Finset (Finset ι)) (t : Finset ι → ℝ) (bary : Finset ι → ι → ℝ),
      (∀ σ ∈ σs,
        AffineIndependent ℝ (fun j : σ ↦ p j.1) ∧
        (∀ i ∉ σ, bary σ i = 0) ∧
        (∀ i ∈ σ, 0 < bary σ i) ∧
        ∑ i ∈ σ, bary σ i = 1 ∧
        ∑ i ∈ σ, bary σ i • p i = v) ∧
      (∀ σ ∈ σs, 0 ≤ t σ) ∧
      ∑ σ ∈ σs, t σ = 1 ∧
      ∀ i, α i = ∑ σ ∈ σs, t σ * bary σ i := by
  let b := Module.finBasis ℝ E
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    b.equivFun.trans (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toLinearEquiv
  have hαev : ∑ i, α i • e (p i) = e v := by
    rw [← hαv, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  obtain ⟨σs, t, bary, hσ, ht0, ht1, hαeq⟩ :=
    exists_convexComb_barycentric_eq_of_normed (fun i ↦ e (p i)) hα0 hα1 hαev
  refine ⟨σs, t, bary, fun σ hσmem ↦ ?_, ht0, ht1, hαeq⟩
  obtain ⟨haff, -, hzero, hpos, hsum1, hsumv⟩ := hσ σ hσmem
  refine ⟨?_, hzero, hpos, hsum1, ?_⟩
  · exact haff.of_comp e.toAffineMap
  · apply e.injective
    rw [map_sum]
    simpa [map_smul] using hsumv

end AlgebraicVersion

end BarycentricDecomposition

end Lamination
end Papers.arxiv_2608_07794
