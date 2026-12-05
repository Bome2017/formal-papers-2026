module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan J. Altschuler, "Improved Algorithms
   for Beck--Fiala with Bounded Sets", arXiv:2609.19714 (v1), https://arxiv.org/abs/2609.19714.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2609_19714.Defs

import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Small Connected Components via Distance-2 Independent Sets (`lem:components`)

This module formalizes Lemma `lem:components` (small subproblems) from Section 2 of Dylan J.
Altschuler's paper *"Improved Algorithms for Beck--Fiala with Bounded Sets"*:

1. **Rooted plane trees and Catalan upper bound**: `PlaneTree`, its vertex count `PlaneTree.size`,
   the Catalan splitting bijection on `{t : PlaneTree // t.size = r + 1}`, the exact count
   `Fintype.card {t : PlaneTree // t.size = r} = catalan (r - 1)`, and the upper bound
   `4 ^ (r - 1)` via `Nat.catalan_le_four_pow`.
2. **Distance-2 independent set extraction and decoding**: `inducedComponent`, the greedy
   extraction `exists_indepSet_distTwoTree_of_component_gt` producing a size-`r` independent set
   realized by a distance-2 labeled plane tree whenever a component of `G[B]` has more than
   `(⌊Δ⌋₊ + 1) * (r - 1)` vertices, and the finite decoded family `candidateIndepSets G Δ_nat r`
   of cardinality at most `N * (4 * Δ_nat ^ 2) ^ (r - 1)`.
3. **Union bound and component-size theorem**: `prob_exists_large_component_le`
   (`eq:component-probability`), `components_bound` (`eq:component-size` with constant `2`),
   the `PMF` specialization `pmf_components_bound` on `⊤ : MeasurableSpace Ω`, and the column-graph
   specializations `matrix_components_bound` and `pmf_matrix_components_bound`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_19714

/-! ### Rooted Plane Trees and Catalan Upper Bound -/

section RootedPlaneTrees

/-- A finite rooted ordered (plane) tree, stored recursively via its ordered list of child
subtrees. -/
inductive PlaneTree : Type
  | node (children : List PlaneTree) : PlaneTree

mutual
/-- Number of vertices in a rooted plane tree. -/
def PlaneTree.size : PlaneTree → ℕ
  | .node cs => 1 + PlaneTree.listSize cs

/-- Sum of vertex counts over a list of rooted plane trees. -/
def PlaneTree.listSize : List PlaneTree → ℕ
  | [] => 0
  | t :: ts => t.size + PlaneTree.listSize ts
end

/-- Recursive unfolding formula for `PlaneTree.size`. -/
@[simp]
theorem PlaneTree.size_node (cs : List PlaneTree) :
    (PlaneTree.node cs).size = 1 + PlaneTree.listSize cs := by rfl

/-- Base case for `PlaneTree.listSize`. -/
@[simp]
theorem PlaneTree.listSize_nil : PlaneTree.listSize [] = 0 := by rfl

/-- Step case for `PlaneTree.listSize`. -/
@[simp]
theorem PlaneTree.listSize_cons (t : PlaneTree) (ts : List PlaneTree) :
    PlaneTree.listSize (t :: ts) = t.size + PlaneTree.listSize ts := by rfl

/-- Every rooted plane tree has at least one vertex. -/
@[simp]
theorem PlaneTree.size_pos (t : PlaneTree) : 1 ≤ t.size := by
  cases t with
  | node cs => exact Nat.le_add_right 1 _

/-- A leaf `PlaneTree.node []` has size `1`. -/
theorem PlaneTree.size_node_nil : (PlaneTree.node []).size = 1 := by rfl

/-- `PlaneTree.listSize` equals the sum of child sizes. -/
theorem PlaneTree.listSize_eq_sum (cs : List PlaneTree) :
    PlaneTree.listSize cs = (cs.map PlaneTree.size).sum := by
  induction cs with
  | nil => rfl
  | cons t ts ih => simp [ih]

/-- A plane tree has size `1` if and only if it is a single leaf. -/
theorem PlaneTree.size_eq_one_iff (t : PlaneTree) : t.size = 1 ↔ t = .node [] := by
  cases t with
  | node cs =>
    cases cs with
    | nil => simp
    | cons c cs' =>
      have hc : 1 ≤ c.size := c.size_pos
      simp only [size_node, listSize_cons, PlaneTree.node.injEq, reduceCtorEq, iff_false]
      omega

/-- Rooted plane trees of size `1` are in bijection with `Unit`. -/
def planeTreeSizeOneEquivUnit : {t : PlaneTree // t.size = 1} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.node [], rfl⟩
  left_inv t := by
    apply Subtype.ext
    exact (t.1.size_eq_one_iff.mp t.2).symm
  right_inv _ := rfl

/-- The Catalan splitting bijection on rooted plane trees of size `r + 1` (`r ≥ 1`): split the
first child subtree `t₁` of size `i + 1` from the tree `t₂` formed by the root and remaining
siblings of size `r - i`. -/
def planeTreeSplitEquiv (r : ℕ) (hr : 1 ≤ r) :
    {t : PlaneTree // t.size = r + 1} ≃
      Σ i : Fin r, {t₁ : PlaneTree // t₁.size = i.1 + 1} ×
        {t₂ : PlaneTree // t₂.size = r - i.1} where
  toFun t :=
    match h : t.1 with
    | .node [] => by
      exfalso
      have ht := t.2
      rw [h, PlaneTree.size_node_nil] at ht
      omega
    | .node (t₁ :: rest) =>
      have ht : 1 + (t₁.size + PlaneTree.listSize rest) = r + 1 := by
        simpa [h] using t.2
      have ht₁ : 1 ≤ t₁.size := t₁.size_pos
      have hi : t₁.size - 1 < r := by omega
      ⟨⟨t₁.size - 1, hi⟩,
        ⟨t₁, by dsimp; omega⟩,
        ⟨.node rest, by simp only [PlaneTree.size_node]; omega⟩⟩
  invFun := fun ⟨i, ⟨t₁, ht₁⟩, ⟨.node rest, ht₂⟩⟩ ↦
    ⟨.node (t₁ :: rest), by
      simp only [PlaneTree.size_node, PlaneTree.listSize_cons] at ht₂ ⊢
      have hi : i.1 < r := i.2
      omega⟩
  left_inv t := by
    rcases t with ⟨⟨cs⟩, ht⟩
    cases cs with
    | nil =>
      simp only [PlaneTree.size_node_nil] at ht
      omega
    | cons t₁ rest => rfl
  right_inv := fun ⟨i, ⟨t₁, ht₁⟩, ⟨.node rest, ht₂⟩⟩ ↦ by
    have hi_eq : (⟨t₁.size - 1, by omega⟩ : Fin r) = i := by
      ext
      simp only [ht₁]
      omega
    have hpair : ∀ {a b : Fin r} (hab : a = b)
        {x : {t : PlaneTree // t.size = a.1 + 1}} {x' : {t : PlaneTree // t.size = b.1 + 1}}
        {y : {t : PlaneTree // t.size = r - a.1}} {y' : {t : PlaneTree // t.size = r - b.1}},
        x.1 = x'.1 → y.1 = y'.1 →
        (⟨a, (x, y)⟩ : Σ j : Fin r,
          {t : PlaneTree // t.size = j.1 + 1} × {t : PlaneTree // t.size = r - j.1}) =
          ⟨b, (x', y')⟩ := by
      intro a b hab x x' y y' hx hy
      subst hab
      congr 1
      ext <;> simp [hx, hy]
    exact hpair hi_eq rfl rfl

/-- Constructive `Fintype` instance on `{t : PlaneTree // t.size = r}` by strong recursion on
`r`. -/
@[instance_reducible]
def planeTreeSizeFintype : (r : ℕ) → Fintype {t : PlaneTree // t.size = r}
  | 0 => @Fintype.ofIsEmpty _ ⟨fun t ↦ by have := t.1.size_pos; omega⟩
  | 1 => Fintype.ofEquiv Unit planeTreeSizeOneEquivUnit.symm
  | r + 2 =>
    let instSigma : Fintype (Σ i : Fin (r + 1),
        {t₁ : PlaneTree // t₁.size = i.1 + 1} ×
          {t₂ : PlaneTree // t₂.size = (r + 1) - i.1}) :=
      @Sigma.instFintype (Fin (r + 1)) _
        (fun (i : Fin (r + 1)) ↦
          @instFintypeProd _ _
            (planeTreeSizeFintype (i.1 + 1))
            (planeTreeSizeFintype ((r + 1) - i.1)))
        inferInstance
    @Fintype.ofEquiv _ _ instSigma (planeTreeSplitEquiv (r + 1) (Nat.succ_pos r)).symm
termination_by r => r
decreasing_by
  · have := i.isLt; omega
  · omega

instance instFintypePlaneTreeSize (r : ℕ) : Fintype {t : PlaneTree // t.size = r} :=
  planeTreeSizeFintype r

/-- There are no rooted plane trees of size `0`. -/
@[simp]
theorem card_planeTree_size_zero :
    Fintype.card {t : PlaneTree // t.size = 0} = 0 := by
  have : IsEmpty {t : PlaneTree // t.size = 0} := ⟨fun t ↦ by have := t.1.size_pos; omega⟩
  exact Fintype.card_eq_zero

/-- The number of rooted plane trees with `r ≥ 1` vertices equals the `(r - 1)`-th Catalan
number. -/
theorem card_planeTree_size_eq_catalan :
    ∀ {r : ℕ}, 1 ≤ r → Fintype.card {t : PlaneTree // t.size = r} = catalan (r - 1)
  | 0, hr => by omega
  | 1, _ => by
    rw [Fintype.card_congr planeTreeSizeOneEquivUnit, Fintype.card_unit]
    simp
  | n + 2, _ => by
    have hsplit := Fintype.card_congr (planeTreeSplitEquiv (n + 1) (Nat.succ_pos n))
    rw [hsplit, Fintype.card_sigma]
    simp only [Fintype.card_prod]
    rw [show n + 2 - 1 = n + 1 by rfl, catalan_succ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : 1 ≤ i.1 + 1 := Nat.succ_pos i.1
    have hi2 : 1 ≤ (n + 1) - i.1 := by omega
    have hsub : (n + 1) - i.1 - 1 = n - i.1 := by omega
    rw [card_planeTree_size_eq_catalan hi1, card_planeTree_size_eq_catalan hi2,
      Nat.add_sub_cancel, hsub]
termination_by r => r
decreasing_by
  · omega
  · have := i.isLt; omega

/-- The number of rooted plane trees with `r ≥ 1` vertices is at most `4 ^ (r - 1)`. -/
theorem card_planeTree_size_le_four_pow {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card {t : PlaneTree // t.size = r} ≤ 4 ^ (r - 1) := by
  rw [card_planeTree_size_eq_catalan hr]
  exact Nat.catalan_le_four_pow (r - 1)

/-- A rooted ordered (plane) tree with vertex labels in `V`. -/
inductive LabeledPlaneTree (V : Type*) : Type _
  | node (label : V) (children : List (LabeledPlaneTree V)) : LabeledPlaneTree V

/-- Root label of a `LabeledPlaneTree`. -/
def LabeledPlaneTree.root {V : Type*} : LabeledPlaneTree V → V
  | .node v _ => v

/-- Root label evaluation on `LabeledPlaneTree.node`. -/
@[simp]
theorem LabeledPlaneTree.root_node {V : Type*} (v : V) (cs : List (LabeledPlaneTree V)) :
    (LabeledPlaneTree.node v cs).root = v := by rfl

mutual
/-- Underlying unlabeled `PlaneTree` shape of a `LabeledPlaneTree`. -/
def LabeledPlaneTree.shape {V : Type*} : LabeledPlaneTree V → PlaneTree
  | .node _ cs => .node (LabeledPlaneTree.shapeList cs)

/-- Underlying unlabeled `PlaneTree` shapes of a list of labeled plane trees. -/
def LabeledPlaneTree.shapeList {V : Type*} : List (LabeledPlaneTree V) → List PlaneTree
  | [] => []
  | c :: cs => c.shape :: LabeledPlaneTree.shapeList cs
end

/-- Unfolding formula for `LabeledPlaneTree.shape`. -/
@[simp]
theorem LabeledPlaneTree.shape_node {V : Type*} (v : V) (cs : List (LabeledPlaneTree V)) :
    (LabeledPlaneTree.node v cs).shape = .node (LabeledPlaneTree.shapeList cs) := by rfl

/-- Base case for `LabeledPlaneTree.shapeList`. -/
@[simp]
theorem LabeledPlaneTree.shapeList_nil {V : Type*} :
    LabeledPlaneTree.shapeList ([] : List (LabeledPlaneTree V)) = [] := by rfl

/-- Step case for `LabeledPlaneTree.shapeList`. -/
@[simp]
theorem LabeledPlaneTree.shapeList_cons {V : Type*} (c : LabeledPlaneTree V)
    (cs : List (LabeledPlaneTree V)) :
    LabeledPlaneTree.shapeList (c :: cs) = c.shape :: LabeledPlaneTree.shapeList cs := by rfl

mutual
/-- Preorder list of vertex labels of a `LabeledPlaneTree`. -/
def LabeledPlaneTree.vertices {V : Type*} : LabeledPlaneTree V → List V
  | .node v cs => v :: LabeledPlaneTree.verticesList cs

/-- Preorder concatenation of vertex labels over a list of labeled plane trees. -/
def LabeledPlaneTree.verticesList {V : Type*} : List (LabeledPlaneTree V) → List V
  | [] => []
  | c :: cs => c.vertices ++ LabeledPlaneTree.verticesList cs
end

/-- Unfolding formula for `LabeledPlaneTree.vertices`. -/
@[simp]
theorem LabeledPlaneTree.vertices_node {V : Type*} (v : V) (cs : List (LabeledPlaneTree V)) :
    (LabeledPlaneTree.node v cs).vertices = v :: LabeledPlaneTree.verticesList cs := by rfl

/-- Base case for `LabeledPlaneTree.verticesList`. -/
@[simp]
theorem LabeledPlaneTree.verticesList_nil {V : Type*} :
    LabeledPlaneTree.verticesList ([] : List (LabeledPlaneTree V)) = [] := by rfl

/-- Step case for `LabeledPlaneTree.verticesList`. -/
@[simp]
theorem LabeledPlaneTree.verticesList_cons {V : Type*} (c : LabeledPlaneTree V)
    (cs : List (LabeledPlaneTree V)) :
    LabeledPlaneTree.verticesList (c :: cs) = c.vertices ++ LabeledPlaneTree.verticesList cs := by
  rfl

/-- The root label always appears in `T.vertices`. -/
theorem LabeledPlaneTree.root_mem_vertices {V : Type*} (T : LabeledPlaneTree V) :
    T.root ∈ T.vertices := by
  cases T with
  | node v cs => simp

mutual
/-- The number of vertices in `T.vertices` equals `T.shape.size`. -/
theorem LabeledPlaneTree.shape_size_eq_vertices_length {V : Type*} :
    ∀ T : LabeledPlaneTree V, T.shape.size = T.vertices.length
  | .node _ cs => by
    simp [LabeledPlaneTree.shapeList_listSize_eq_verticesList_length cs]
    omega

/-- Forest version of `LabeledPlaneTree.shape_size_eq_vertices_length`. -/
theorem LabeledPlaneTree.shapeList_listSize_eq_verticesList_length {V : Type*} :
    ∀ cs : List (LabeledPlaneTree V),
      PlaneTree.listSize (LabeledPlaneTree.shapeList cs) =
        (LabeledPlaneTree.verticesList cs).length
  | [] => by simp
  | c :: cs => by
    simp [LabeledPlaneTree.shape_size_eq_vertices_length c,
      LabeledPlaneTree.shapeList_listSize_eq_verticesList_length cs]
end

mutual
/-- Predicate asserting that every parent-child edge `(p, c)` in a `LabeledPlaneTree` has a
length-2 `G`-walk `∃ w, G.Adj p w ∧ G.Adj w c`. -/
def LabeledPlaneTree.IsDistTwo {V : Type*} (G : SimpleGraph V) : LabeledPlaneTree V → Prop
  | .node v cs =>
    (∀ c ∈ cs, ∃ w, G.Adj v w ∧ G.Adj w c.root) ∧ LabeledPlaneTree.IsDistTwoList G cs

/-- Forest version of `LabeledPlaneTree.IsDistTwo`. -/
def LabeledPlaneTree.IsDistTwoList {V : Type*} (G : SimpleGraph V) :
    List (LabeledPlaneTree V) → Prop
  | [] => True
  | c :: cs => c.IsDistTwo G ∧ LabeledPlaneTree.IsDistTwoList G cs
end

/-- Unfolding formula for `LabeledPlaneTree.IsDistTwo`. -/
@[simp]
theorem LabeledPlaneTree.isDistTwo_node {V : Type*} (G : SimpleGraph V) (v : V)
    (cs : List (LabeledPlaneTree V)) :
    (LabeledPlaneTree.node v cs).IsDistTwo G ↔
      (∀ c ∈ cs, ∃ w, G.Adj v w ∧ G.Adj w c.root) ∧ LabeledPlaneTree.IsDistTwoList G cs := by
  rfl

/-- Base case for `LabeledPlaneTree.IsDistTwoList`. -/
@[simp]
theorem LabeledPlaneTree.isDistTwoList_nil {V : Type*} (G : SimpleGraph V) :
    LabeledPlaneTree.IsDistTwoList G [] := by trivial

/-- Step case for `LabeledPlaneTree.IsDistTwoList`. -/
@[simp]
theorem LabeledPlaneTree.isDistTwoList_cons {V : Type*} (G : SimpleGraph V)
    (c : LabeledPlaneTree V) (cs : List (LabeledPlaneTree V)) :
    LabeledPlaneTree.IsDistTwoList G (c :: cs) ↔
      c.IsDistTwo G ∧ LabeledPlaneTree.IsDistTwoList G cs := by rfl

mutual
/-- Attach a new leaf labeled `label` as a child of the first node labeled `parent`. -/
def LabeledPlaneTree.addChild {V : Type*} [DecidableEq V] (parent label : V) :
    LabeledPlaneTree V → LabeledPlaneTree V
  | .node v cs =>
    if v = parent then .node v (.node label [] :: cs)
    else .node v (LabeledPlaneTree.addChildList parent label cs)

/-- Attach a new leaf labeled `label` under the first subtree containing `parent`. -/
def LabeledPlaneTree.addChildList {V : Type*} [DecidableEq V] (parent label : V) :
    List (LabeledPlaneTree V) → List (LabeledPlaneTree V)
  | [] => []
  | c :: cs =>
    if parent ∈ c.vertices then c.addChild parent label :: cs
    else c :: LabeledPlaneTree.addChildList parent label cs
end

/-- Attaching a child never changes the root label. -/
@[simp]
theorem LabeledPlaneTree.root_addChild {V : Type*} [DecidableEq V]
    (T : LabeledPlaneTree V) (parent label : V) :
    (T.addChild parent label).root = T.root := by
  cases T with
  | node v cs =>
    dsimp [LabeledPlaneTree.addChild]
    split_ifs <;> rfl

mutual
/-- If `parent ∈ T.vertices`, attaching `label` under `parent` inserts `label` once into the
preorder vertex list (up to permutation). -/
theorem LabeledPlaneTree.vertices_addChild_perm {V : Type*} [DecidableEq V] (parent label : V) :
    ∀ T : LabeledPlaneTree V, parent ∈ T.vertices →
      (T.addChild parent label).vertices.Perm (label :: T.vertices)
  | .node v cs, hv => by
    dsimp [LabeledPlaneTree.addChild]
    split_ifs with hvp
    · simp only [vertices_node]
      exact List.Perm.swap label v _
    · simp only [vertices_node, List.mem_cons, Ne.symm hvp, false_or] at hv
      have ih := LabeledPlaneTree.verticesList_addChildList_perm parent label cs hv
      exact (ih.cons v).trans (List.Perm.swap label v _)

/-- Forest version of `LabeledPlaneTree.vertices_addChild_perm`. -/
theorem LabeledPlaneTree.verticesList_addChildList_perm {V : Type*} [DecidableEq V]
    (parent label : V) :
    ∀ cs : List (LabeledPlaneTree V), parent ∈ LabeledPlaneTree.verticesList cs →
      (LabeledPlaneTree.verticesList (LabeledPlaneTree.addChildList parent label cs)).Perm
        (label :: LabeledPlaneTree.verticesList cs)
  | [], hcs => by simp at hcs
  | c :: cs, hcs => by
    dsimp [LabeledPlaneTree.addChildList]
    split_ifs with hc
    · simp only [verticesList_cons]
      exact (LabeledPlaneTree.vertices_addChild_perm parent label c hc).append_right _
    · simp only [verticesList_cons, List.mem_append, hc, false_or] at hcs
      simp only [verticesList_cons]
      exact ((LabeledPlaneTree.verticesList_addChildList_perm parent label cs hcs).append_left
        c.vertices).trans (List.perm_middle (a := label) (l₁ := c.vertices)
          (l₂ := LabeledPlaneTree.verticesList cs))
end

mutual
/-- Attaching a distance-2 child of an existing vertex preserves `IsDistTwo`. -/
theorem LabeledPlaneTree.isDistTwo_addChild {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (parent label : V) (hedge : ∃ w, G.Adj parent w ∧ G.Adj w label) :
    ∀ T : LabeledPlaneTree V, T.IsDistTwo G → parent ∈ T.vertices →
      (T.addChild parent label).IsDistTwo G
  | .node v cs, ⟨hroot, hlist⟩, hv => by
    dsimp [LabeledPlaneTree.addChild]
    split_ifs with hvp
    · simp only [isDistTwo_node, isDistTwoList_cons, isDistTwoList_nil, List.mem_cons]
      refine ⟨?_, ?_, hlist⟩
      · rintro c (rfl | hc)
        · simpa [hvp] using hedge
        · exact hroot c hc
      · simp
    · simp only [vertices_node, List.mem_cons, Ne.symm hvp, false_or] at hv
      simp only [isDistTwo_node]
      exact LabeledPlaneTree.isDistTwoList_addChildList G parent label hedge v cs hroot hlist hv

/-- Forest version of `LabeledPlaneTree.isDistTwo_addChild`. -/
theorem LabeledPlaneTree.isDistTwoList_addChildList {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (parent label : V) (hedge : ∃ w, G.Adj parent w ∧ G.Adj w label)
    (v : V) :
    ∀ cs : List (LabeledPlaneTree V),
      (∀ c ∈ cs, ∃ w, G.Adj v w ∧ G.Adj w c.root) →
      LabeledPlaneTree.IsDistTwoList G cs →
      parent ∈ LabeledPlaneTree.verticesList cs →
      (∀ c ∈ LabeledPlaneTree.addChildList parent label cs,
        ∃ w, G.Adj v w ∧ G.Adj w c.root) ∧
      LabeledPlaneTree.IsDistTwoList G (LabeledPlaneTree.addChildList parent label cs)
  | [], _, _, h3 => by simp at h3
  | c :: cs, h1, h2, h3 => by
    dsimp [LabeledPlaneTree.addChildList]
    simp only [isDistTwoList_cons] at h2
    split_ifs with hc
    · refine ⟨?_, ?_, h2.2⟩
      · intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc''
        · rw [LabeledPlaneTree.root_addChild]
          exact h1 c (by simp)
        · exact h1 c' (by simp [hc''])
      · exact LabeledPlaneTree.isDistTwo_addChild G parent label hedge c h2.1 hc
    · simp only [verticesList_cons, List.mem_append, hc, false_or] at h3
      obtain ⟨ih1, ih2⟩ := LabeledPlaneTree.isDistTwoList_addChildList G parent label hedge v cs
        (fun c' hc' ↦ h1 c' (by simp [hc'])) h2.2 h3
      refine ⟨?_, h2.1, ih2⟩
      intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hc''
      · exact h1 c' (by simp)
      · exact ih1 c' hc''
end

end RootedPlaneTrees

/-! ### Connected Components, Distance-2 Independent Sets, and Tree Decoding -/

section DistTwoIndepSet

/-- The finite set of vertices of `B` belonging to a connected component `C` of `G[B]`. -/
noncomputable def inducedComponent {N : ℕ} (G : SimpleGraph (Fin N)) (B : Finset (Fin N))
    (C : (G.induce (B : Set (Fin N))).ConnectedComponent) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun v : Fin N ↦
    ∃ hv : v ∈ B, (G.induce (B : Set (Fin N))).connectedComponentMk ⟨v, hv⟩ = C

/-- Definitional formula for `inducedComponent`. -/
theorem inducedComponent_def {N : ℕ} (G : SimpleGraph (Fin N)) (B : Finset (Fin N))
    (C : (G.induce (B : Set (Fin N))).ConnectedComponent)
    [DecidablePred fun v : Fin N ↦
      ∃ hv : v ∈ B, (G.induce (B : Set (Fin N))).connectedComponentMk ⟨v, hv⟩ = C] :
    inducedComponent G B C = Finset.univ.filter fun v : Fin N ↦
      ∃ hv : v ∈ B, (G.induce (B : Set (Fin N))).connectedComponentMk ⟨v, hv⟩ = C := by
  dsimp [inducedComponent]
  congr!

/-- Membership characterization for `inducedComponent`. -/
@[simp]
theorem mem_inducedComponent {N : ℕ} (G : SimpleGraph (Fin N)) (B : Finset (Fin N))
    (C : (G.induce (B : Set (Fin N))).ConnectedComponent) (v : Fin N) :
    v ∈ inducedComponent G B C ↔
      ∃ hv : v ∈ B, (G.induce (B : Set (Fin N))).connectedComponentMk ⟨v, hv⟩ = C := by
  classical
  rw [inducedComponent_def]
  simp

/-- Every vertex of `inducedComponent G B C` belongs to `B`. -/
theorem inducedComponent_subset {N : ℕ} (G : SimpleGraph (Fin N)) (B : Finset (Fin N))
    (C : (G.induce (B : Set (Fin N))).ConnectedComponent) :
    inducedComponent G B C ⊆ B := by
  intro v hv
  exact ((mem_inducedComponent G B C v).mp hv).1

/-- Every connected component of `G[B]` is nonempty. -/
theorem inducedComponent_nonempty {N : ℕ} (G : SimpleGraph (Fin N)) (B : Finset (Fin N))
    (C : (G.induce (B : Set (Fin N))).ConnectedComponent) :
    (inducedComponent G B C).Nonempty := by
  obtain ⟨⟨v, hv⟩, hC⟩ := C.exists_rep
  exact ⟨v, (mem_inducedComponent G B C v).mpr ⟨hv, hC⟩⟩

/-- Any two vertices in `inducedComponent G B C` are reachable in `G.induce (B : Set (Fin N))`. -/
theorem reachable_induce_of_mem_inducedComponent {N : ℕ} {G : SimpleGraph (Fin N)}
    {B : Finset (Fin N)} {C : (G.induce (B : Set (Fin N))).ConnectedComponent}
    {u v : Fin N} (hu : u ∈ inducedComponent G B C) (hv : v ∈ inducedComponent G B C) :
    (G.induce (B : Set (Fin N))).Reachable
      ⟨u, (inducedComponent_subset G B C hu)⟩ ⟨v, (inducedComponent_subset G B C hv)⟩ := by
  obtain ⟨huB, huC⟩ := (mem_inducedComponent G B C u).mp hu
  obtain ⟨hvB, hvC⟩ := (mem_inducedComponent G B C v).mp hv
  exact SimpleGraph.ConnectedComponent.exact (huC.trans hvC.symm)

private theorem exists_distTwoTree_step {N : ℕ} (G : SimpleGraph (Fin N))
    [∀ v : Fin N, Fintype (G.neighborSet v)] (B : Finset (Fin N))
    (C : (G.induce (B : Set (Fin N))).ConnectedComponent)
    {Δ_nat : ℕ} (hdeg : ∀ v : Fin N, G.degree v ≤ Δ_nat) :
    ∀ k : ℕ, 1 ≤ k → (Δ_nat + 1) * (k - 1) < (inducedComponent G B C).card →
      ∃ T : LabeledPlaneTree (Fin N),
        T.vertices.length = k ∧ T.vertices.Nodup ∧
        T.vertices.toFinset ⊆ inducedComponent G B C ∧
        G.IsIndepSet (T.vertices.toFinset : Set (Fin N)) ∧ T.IsDistTwo G
  | 0, hk, _ => by omega
  | 1, _, _ => by
    classical
    obtain ⟨v₀, hv₀⟩ := inducedComponent_nonempty G B C
    refine ⟨.node v₀ [], by simp, by simp, ?_, ?_, by simp⟩
    · intro x hx
      have hx0 : x = v₀ := by simpa using hx
      exact hx0 ▸ hv₀
    · rw [SimpleGraph.isIndepSet_iff]
      simp [Set.pairwise_singleton]
  | k + 2, _, hcard => by
    classical
    have hcard_prev : (Δ_nat + 1) * (k + 1 - 1) < (inducedComponent G B C).card := by
      have hle : (Δ_nat + 1) * (k + 1 - 1) ≤ (Δ_nat + 1) * (k + 2 - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      exact hle.trans_lt hcard
    obtain ⟨T, hlen, hnodup, hsub, hindep, hdist2⟩ :=
      exists_distTwoTree_step G B C hdeg (k + 1) (Nat.succ_pos k) hcard_prev
    let R : Finset (Fin N) := T.vertices.toFinset
    have hR_card : R.card = k + 1 := by
      simpa [R, List.toFinset_card_of_nodup hnodup] using hlen
    have hR_ne : R.Nonempty := Finset.card_pos.mp (by rw [hR_card]; omega)
    let nbhd : Finset (Fin N) := R.biUnion fun v ↦ insert v (G.neighborFinset v)
    have hnbhd_card : nbhd.card ≤ (Δ_nat + 1) * (k + 1) := by
      calc nbhd.card
          ≤ ∑ v ∈ R, (insert v (G.neighborFinset v)).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ R, (Δ_nat + 1) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have h1 : (insert v (G.neighborFinset v)).card ≤ 1 + (G.neighborFinset v).card :=
            (Finset.card_insert_le _ _).trans (by omega)
          have h2 : (G.neighborFinset v).card ≤ Δ_nat := by
            simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg v
          omega
        _ = R.card * (Δ_nat + 1) := by simp
        _ = (Δ_nat + 1) * (k + 1) := by rw [hR_card, mul_comm]
    have hlt_S : nbhd.card < (inducedComponent G B C).card := by
      simpa [Nat.add_sub_cancel] using hnbhd_card.trans_lt hcard
    obtain ⟨u, huS, hu_not_nbhd⟩ : ∃ u ∈ inducedComponent G B C, u ∉ nbhd := by
      by_contra! hsub_nbhd
      exact hlt_S.not_ge (Finset.card_le_card hsub_nbhd)
    have huB : u ∈ B := inducedComponent_subset G B C huS
    let GB : SimpleGraph (B : Set (Fin N)) := G.induce (B : Set (Fin N))
    let distR : Fin N → ℕ := fun v ↦
      if hv : v ∈ B then GB.dist ⟨v, hv⟩ ⟨u, huB⟩ else 0
    obtain ⟨vstar, hvstarR, hvstar_min⟩ := Finset.exists_min_image R distR hR_ne
    have hvstarS : vstar ∈ inducedComponent G B C := hsub hvstarR
    have hvstarB : vstar ∈ B := inducedComponent_subset G B C hvstarS
    have hreach : GB.Reachable ⟨vstar, hvstarB⟩ ⟨u, huB⟩ :=
      reachable_induce_of_mem_inducedComponent hvstarS huS
    have hvstar_ne_u : (⟨vstar, hvstarB⟩ : (B : Set (Fin N))) ≠ ⟨u, huB⟩ := by
      intro heq
      apply hu_not_nbhd
      refine Finset.mem_biUnion.mpr ⟨vstar, hvstarR, ?_⟩
      have : u = vstar := congrArg Subtype.val heq |>.symm
      simp [this]
    have hvstar_not_adj : ¬ GB.Adj ⟨vstar, hvstarB⟩ ⟨u, huB⟩ := by
      intro hadj
      apply hu_not_nbhd
      refine Finset.mem_biUnion.mpr ⟨vstar, hvstarR, Finset.mem_insert_of_mem ?_⟩
      dsimp [GB] at hadj
      exact (SimpleGraph.mem_neighborFinset G vstar u).mpr hadj
    have hdist_gt_one : 1 < GB.dist ⟨vstar, hvstarB⟩ ⟨u, huB⟩ :=
      hreach.one_lt_dist_of_ne_of_not_adj hvstar_ne_u hvstar_not_adj
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hp2 : 2 ≤ p.length := by omega
    cases p with
    | nil => simp at hp2
    | @cons _ w₁ _ hadj1 p1 =>
      cases p1 with
      | nil => simp at hp2
      | @cons _ w₂ _ hadj2 q =>
        have hw₂B : w₂.1 ∈ B := w₂.2
        have hw₂S : w₂.1 ∈ inducedComponent G B C := by
          rw [mem_inducedComponent]
          refine ⟨hw₂B, ?_⟩
          have hvstarC := ((mem_inducedComponent G B C vstar).mp hvstarS).2
          have hreach2 : GB.Reachable ⟨vstar, hvstarB⟩ w₂ :=
            ⟨SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 .nil)⟩
          exact (SimpleGraph.ConnectedComponent.sound hreach2).symm.trans hvstarC
        have hw₂_not_nbhd : w₂.1 ∉ nbhd := by
          intro hw₂_mem
          rw [Finset.mem_biUnion] at hw₂_mem
          rcases hw₂_mem with ⟨v', hv'R, hv'_mem⟩
          have hv'S : v' ∈ inducedComponent G B C := hsub hv'R
          have hv'B : v' ∈ B := inducedComponent_subset G B C hv'S
          have hmin : distR vstar ≤ distR v' := hvstar_min v' hv'R
          simp only [distR, dite_eq_left hvstarB, dite_eq_left hv'B] at hmin
          rw [← hp, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons] at hmin
          rcases Finset.mem_insert.mp hv'_mem with heq | hadj'
          · have hv'w₂ : (⟨v', hv'B⟩ : (B : Set (Fin N))) = w₂ := Subtype.ext heq.symm
            have hd_le : GB.dist ⟨v', hv'B⟩ ⟨u, huB⟩ ≤ q.length := by
              rw [hv'w₂]
              exact GB.dist_le q
            omega
          · have hadjG : G.Adj v' w₂.1 := (SimpleGraph.mem_neighborFinset G v' w₂.1).mp hadj'
            have hadjB : GB.Adj ⟨v', hv'B⟩ w₂ := hadjG
            have hd_le : GB.dist ⟨v', hv'B⟩ ⟨u, huB⟩ ≤ q.length + 1 := by
              simpa [SimpleGraph.Walk.length_cons] using GB.dist_le (SimpleGraph.Walk.cons hadjB q)
            omega
        have hw₂_not_R : w₂.1 ∉ R := fun hw₂R ↦
          hw₂_not_nbhd (Finset.mem_biUnion.mpr ⟨w₂.1, hw₂R, Finset.mem_insert_self _ _⟩)
        have hw₂_not_adj : ∀ v' ∈ R, ¬ G.Adj v' w₂.1 := by
          intro v' hv'R hadj'
          apply hw₂_not_nbhd
          exact Finset.mem_biUnion.mpr ⟨v', hv'R,
            Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G v' w₂.1).mpr hadj')⟩
        have hvstar_mem_T : vstar ∈ T.vertices := by simpa [R] using hvstarR
        have hw₂_not_T : w₂.1 ∉ T.vertices := by simpa [R] using hw₂_not_R
        let T' := T.addChild vstar w₂.1
        have hperm : T'.vertices.Perm (w₂.1 :: T.vertices) :=
          T.vertices_addChild_perm vstar w₂.1 hvstar_mem_T
        refine ⟨T', ?_, ?_, ?_, ?_, ?_⟩
        · rw [hperm.length_eq, List.length_cons, hlen]
        · exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hw₂_not_T, hnodup⟩)
        · intro x hx
          have hx' : x = w₂.1 ∨ x ∈ R := by
            have := hperm.mem_iff.mp (List.mem_toFinset.mp hx)
            simpa [R] using this
          rcases hx' with rfl | hxR
          · exact hw₂S
          · exact hsub hxR
        · have hset : (T'.vertices.toFinset : Set (Fin N)) = insert w₂.1 (R : Set (Fin N)) := by
            ext x
            simp [R, hperm.mem_iff]
          rw [hset, SimpleGraph.isIndepSet_iff]
          intro x hx y hy hne
          rcases hx with rfl | hxR
          · rcases hy with rfl | hyR
            · exact absurd rfl hne
            · exact fun hadj ↦ hw₂_not_adj y hyR hadj.symm
          · rcases hy with rfl | hyR
            · exact hw₂_not_adj x hxR
            · exact (SimpleGraph.isIndepSet_iff _).mp hindep hxR hyR hne
        · exact T.isDistTwo_addChild G vstar w₂.1 ⟨w₁.1, hadj1, hadj2⟩ hdist2 hvstar_mem_T

/-- If a connected component `C` of `G[B]` has more than `(Δ_nat + 1) * (r - 1)` vertices (with
`r ≥ 1`), then there exists an independent set `R ⊆ B` of cardinality `r` realized by a
distance-2 labeled plane tree. -/
theorem exists_indepSet_distTwoTree_of_component_gt {N : ℕ} (G : SimpleGraph (Fin N))
    [∀ v : Fin N, Fintype (G.neighborSet v)] (B : Finset (Fin N))
    (C : (G.induce (B : Set (Fin N))).ConnectedComponent)
    {Δ_nat r : ℕ} (hr : 1 ≤ r) (hdeg : ∀ v : Fin N, G.degree v ≤ Δ_nat)
    (hcard : (Δ_nat + 1) * (r - 1) < (inducedComponent G B C).card) :
    ∃ (R : Finset (Fin N)) (T : LabeledPlaneTree (Fin N)),
      R ⊆ B ∧ R.card = r ∧ G.IsIndepSet (R : Set (Fin N)) ∧
        T.IsDistTwo G ∧ T.vertices.Nodup ∧ T.vertices.toFinset = R := by
  obtain ⟨T, hlen, hnodup, hsub, hindep, hdist2⟩ :=
    exists_distTwoTree_step G B C hdeg r hr hcard
  refine ⟨T.vertices.toFinset, T, hsub.trans (inducedComponent_subset G B C), ?_,
    hindep, hdist2, hnodup, rfl⟩
  rw [List.toFinset_card_of_nodup hnodup, hlen]

/-- Finite set of vertices reachable from `v` by a length-2 walk in `G`. -/
noncomputable def distTwoSet {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : Finset (Fin N) := by
  classical
  exact (G.neighborFinset v).biUnion fun w ↦ G.neighborFinset w

/-- Definitional formula for `distTwoSet`. -/
theorem distTwoSet_def {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N)
    [∀ u : Fin N, Fintype (G.neighborSet u)] :
    distTwoSet G v = (G.neighborFinset v).biUnion fun w ↦ G.neighborFinset w := by
  dsimp [distTwoSet]
  congr!

/-- Membership in `distTwoSet G v` characterizes existence of a length-2 walk from `v`. -/
@[simp]
theorem mem_distTwoSet {N : ℕ} (G : SimpleGraph (Fin N)) (v u : Fin N) :
    u ∈ distTwoSet G v ↔ ∃ w, G.Adj v w ∧ G.Adj w u := by
  classical
  rw [distTwoSet_def, Finset.mem_biUnion]
  simp only [SimpleGraph.mem_neighborFinset]

/-- Under maximum degree `Δ_nat`, `distTwoSet G v` has cardinality at most `Δ_nat ^ 2`. -/
theorem card_distTwoSet_le {N : ℕ} (G : SimpleGraph (Fin N))
    [∀ u : Fin N, Fintype (G.neighborSet u)] {Δ_nat : ℕ} (hdeg : ∀ u : Fin N, G.degree u ≤ Δ_nat)
    (v : Fin N) :
    (distTwoSet G v).card ≤ Δ_nat ^ 2 := by
  classical
  rw [distTwoSet_def]
  calc ((G.neighborFinset v).biUnion fun w ↦ G.neighborFinset w).card
      ≤ ∑ w ∈ G.neighborFinset v, (G.neighborFinset w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ G.neighborFinset v, Δ_nat := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg w
    _ = (G.neighborFinset v).card * Δ_nat := by simp
    _ ≤ Δ_nat * Δ_nat := by
      refine Nat.mul_le_mul_right Δ_nat ?_
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg v
    _ = Δ_nat ^ 2 := (sq Δ_nat).symm

/-- Look up the `idx`-th element of `distTwoSet G v` in sorted order, returning `none` if out of
range. -/
noncomputable def distTwoStep {N : ℕ} (G : SimpleGraph (Fin N)) (Δ_nat : ℕ) (v : Fin N)
    (idx : Fin (Δ_nat ^ 2)) : Option (Fin N) :=
  ((distTwoSet G v).sort (· ≤ ·))[idx.1]?

/-- Definitional formula for `distTwoStep`. -/
theorem distTwoStep_def {N : ℕ} (G : SimpleGraph (Fin N)) (Δ_nat : ℕ) (v : Fin N)
    (idx : Fin (Δ_nat ^ 2)) :
    distTwoStep G Δ_nat v idx = ((distTwoSet G v).sort (· ≤ ·))[idx.1]? := by rfl

/-- Every vertex at `G`-walk distance 2 from `v` is returned by `distTwoStep` for some index in
`Fin (Δ_nat ^ 2)`. -/
theorem exists_distTwoStep_eq_some {N : ℕ} (G : SimpleGraph (Fin N))
    [∀ u : Fin N, Fintype (G.neighborSet u)] {Δ_nat : ℕ} (hdeg : ∀ u : Fin N, G.degree u ≤ Δ_nat)
    {v u : Fin N} (h : ∃ w, G.Adj v w ∧ G.Adj w u) :
    ∃ idx : Fin (Δ_nat ^ 2), distTwoStep G Δ_nat v idx = some u := by
  have hu : u ∈ (distTwoSet G v).sort (· ≤ ·) := by
    rw [Finset.mem_sort, mem_distTwoSet]
    exact h
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hu
  have hk_le : ((distTwoSet G v).sort (· ≤ ·)).length ≤ Δ_nat ^ 2 := by
    rw [Finset.length_sort]
    exact card_distTwoSet_le G hdeg v
  refine ⟨⟨k, hk_lt.trans_le hk_le⟩, ?_⟩
  rw [distTwoStep_def, List.getElem?_eq_getElem hk_lt, hk_eq]

mutual
/-- Decode a `PlaneTree` from root `v` and preorder choice list `cs`, consuming `t.size - 1`
entries of `cs` and returning the vertex list together with the unconsumed tail. -/
noncomputable def decodePlaneTree {N : ℕ} (G : SimpleGraph (Fin N)) (Δ_nat : ℕ)
    (v : Fin N) (t : PlaneTree) (cs : List (Fin (Δ_nat ^ 2))) :
    Option (List (Fin N) × List (Fin (Δ_nat ^ 2))) :=
  match t with
  | .node children =>
    match decodePlaneForest G Δ_nat v children cs with
    | none => none
    | some (vs, rem) => some (v :: vs, rem)

/-- Decode a list of child `PlaneTree`s attached to `v`, threading the remaining choice list. -/
noncomputable def decodePlaneForest {N : ℕ} (G : SimpleGraph (Fin N)) (Δ_nat : ℕ)
    (v : Fin N) (children : List PlaneTree) (cs : List (Fin (Δ_nat ^ 2))) :
    Option (List (Fin N) × List (Fin (Δ_nat ^ 2))) :=
  match children with
  | [] => some ([], cs)
  | ch :: rest =>
    match cs with
    | [] => none
    | idx :: cs1 =>
      match distTwoStep G Δ_nat v idx with
      | none => none
      | some u =>
        match decodePlaneTree G Δ_nat u ch cs1 with
        | none => none
        | some (vs1, cs2) =>
          match decodePlaneForest G Δ_nat v rest cs2 with
          | none => none
          | some (vs2, cs3) => some (vs1 ++ vs2, cs3)
end

private theorem decodePlaneTree_append_aux {N : ℕ} (G : SimpleGraph (Fin N)) (Δ_nat : ℕ) :
    ∀ (n : ℕ) (t : PlaneTree), t.size ≤ n →
      ∀ (v : Fin N) (cs tail rem : List (Fin (Δ_nat ^ 2))) (vs : List (Fin N)),
        decodePlaneTree G Δ_nat v t cs = some (vs, rem) →
        decodePlaneTree G Δ_nat v t (cs ++ tail) = some (vs, rem ++ tail)
  | 0, t, hle, _, _, _, _, _, _ => by
    have := t.size_pos
    omega
  | n + 1, .node children, hle, v, cs, tail, rem, vs, hdec => by
    have hchildren : ∀ ch ∈ children,
        ∀ (u : Fin N) (cs1 tail1 rem1 : List (Fin (Δ_nat ^ 2))) (vs1 : List (Fin N)),
          decodePlaneTree G Δ_nat u ch cs1 = some (vs1, rem1) →
          decodePlaneTree G Δ_nat u ch (cs1 ++ tail1) = some (vs1, rem1 ++ tail1) := by
      intro ch hch
      have hch_le : ch.size ≤ n := by
        have hmem : ch.size ≤ PlaneTree.listSize children := by
          rw [PlaneTree.listSize_eq_sum]
          exact List.le_sum_of_mem (List.mem_map.mpr ⟨ch, hch, rfl⟩)
        simp only [PlaneTree.size_node] at hle
        omega
      exact decodePlaneTree_append_aux G Δ_nat n ch hch_le
    have hforest : ∀ (cs' rem' : List (Fin (Δ_nat ^ 2))) (vs' : List (Fin N)),
        decodePlaneForest G Δ_nat v children cs' = some (vs', rem') →
        decodePlaneForest G Δ_nat v children (cs' ++ tail) = some (vs', rem' ++ tail) := by
      clear hdec vs rem cs hle
      induction children with
      | nil =>
        intro cs' rem' vs' h
        simp only [decodePlaneForest, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [decodePlaneForest]
      | cons ch rest ih =>
        intro cs' rem' vs' h
        cases cs' with
        | nil => simp [decodePlaneForest] at h
        | cons idx cs1 =>
          dsimp [decodePlaneForest] at h ⊢
          split at h
          · simp at h
          · rename_i u hstep
            split at h
            · simp at h
            · rename_i vs1 cs2 htree
              split at h
              · simp at h
              · rename_i vs2 cs3 hrest
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                rw [hchildren ch (by simp) u cs1 tail cs2 vs1 htree]
                dsimp only
                rw [ih (fun c hc ↦ hchildren c (by simp [hc])) cs2 cs3 vs2 hrest]
    dsimp [decodePlaneTree] at hdec ⊢
    split at hdec
    · simp at hdec
    · rename_i vs' rem' hf
      simp only [Option.some.injEq, Prod.mk.injEq] at hdec
      rcases hdec with ⟨rfl, rfl⟩
      rw [hforest cs rem' vs' hf]

/-- Appending an unused suffix to `cs` preserves successful decoding of `PlaneTree`. -/
theorem decodePlaneTree_append {N : ℕ} (G : SimpleGraph (Fin N)) (Δ_nat : ℕ)
    (t : PlaneTree) (v : Fin N) (cs tail rem : List (Fin (Δ_nat ^ 2))) (vs : List (Fin N))
    (h : decodePlaneTree G Δ_nat v t cs = some (vs, rem)) :
    decodePlaneTree G Δ_nat v t (cs ++ tail) = some (vs, rem ++ tail) :=
  decodePlaneTree_append_aux G Δ_nat t.size t le_rfl v cs tail rem vs h

private theorem decodePlaneTree_of_labeledPlaneTree_aux {N : ℕ} (G : SimpleGraph (Fin N))
    [∀ u : Fin N, Fintype (G.neighborSet u)] {Δ_nat : ℕ}
    (hdeg : ∀ u : Fin N, G.degree u ≤ Δ_nat) :
    ∀ (n : ℕ) (T : LabeledPlaneTree (Fin N)), T.shape.size ≤ n → T.IsDistTwo G →
      ∃ cs : List (Fin (Δ_nat ^ 2)), cs.length = T.shape.size - 1 ∧
        decodePlaneTree G Δ_nat T.root T.shape cs = some (T.vertices, [])
  | 0, T, hle, _ => by
    have := T.shape.size_pos
    omega
  | n + 1, .node v children, hle, hdist2 => by
    simp only [LabeledPlaneTree.isDistTwo_node] at hdist2
    rcases hdist2 with ⟨hroot_edges, hlist_dist2⟩
    have hchildren : ∀ ch ∈ children,
        ∃ cs : List (Fin (Δ_nat ^ 2)), cs.length = ch.shape.size - 1 ∧
          decodePlaneTree G Δ_nat ch.root ch.shape cs = some (ch.vertices, []) := by
      intro ch hch
      have hch_mem : ch.shape ∈ LabeledPlaneTree.shapeList children := by
        clear hle hroot_edges hlist_dist2
        induction children with
        | nil => simp at hch
        | cons a as ih =>
          rcases List.mem_cons.mp hch with rfl | has
          · simp
          · simp [ih has]
      have hch_le : ch.shape.size ≤ n := by
        have hsum : ch.shape.size ≤ PlaneTree.listSize (LabeledPlaneTree.shapeList children) := by
          rw [PlaneTree.listSize_eq_sum]
          exact List.le_sum_of_mem (List.mem_map.mpr ⟨ch.shape, hch_mem, rfl⟩)
        simp only [LabeledPlaneTree.shape_node, PlaneTree.size_node] at hle
        omega
      have hch_dist2 : ch.IsDistTwo G := by
        clear hle hroot_edges hch_mem
        induction children with
        | nil => simp at hch
        | cons a as ih =>
          simp only [LabeledPlaneTree.isDistTwoList_cons] at hlist_dist2
          rcases List.mem_cons.mp hch with rfl | has
          · exact hlist_dist2.1
          · exact ih hlist_dist2.2 has
      exact decodePlaneTree_of_labeledPlaneTree_aux G hdeg n ch hch_le hch_dist2
    have hforest : ∃ cs : List (Fin (Δ_nat ^ 2)),
        cs.length = PlaneTree.listSize (LabeledPlaneTree.shapeList children) ∧
        decodePlaneForest G Δ_nat v (LabeledPlaneTree.shapeList children) cs =
          some (LabeledPlaneTree.verticesList children, []) := by
      clear hle hlist_dist2
      induction children with
      | nil => exact ⟨[], by simp, by simp [decodePlaneForest]⟩
      | cons ch rest ih =>
        obtain ⟨idx, hidx⟩ :=
          exists_distTwoStep_eq_some G hdeg (hroot_edges ch (by simp))
        obtain ⟨cs1, hcs1_len, hcs1_dec⟩ := hchildren ch (by simp)
        obtain ⟨cs2, hcs2_len, hcs2_dec⟩ :=
          ih (fun c hc ↦ hroot_edges c (by simp [hc])) (fun c hc ↦ hchildren c (by simp [hc]))
        refine ⟨idx :: (cs1 ++ cs2), ?_, ?_⟩
        · have hpos : 1 ≤ ch.shape.size := ch.shape.size_pos
          simp only [LabeledPlaneTree.shapeList_cons, PlaneTree.listSize_cons,
            List.length_cons, List.length_append]
          omega
        · simp only [LabeledPlaneTree.shapeList_cons, LabeledPlaneTree.verticesList_cons]
          dsimp [decodePlaneForest]
          rw [hidx]
          dsimp only
          have hcs1_app :=
            decodePlaneTree_append G Δ_nat ch.shape ch.root cs1 cs2 [] ch.vertices hcs1_dec
          simp only [List.nil_append] at hcs1_app
          rw [hcs1_app]
          dsimp only
          rw [hcs2_dec]
    obtain ⟨cs, hcs_len, hcs_dec⟩ := hforest
    refine ⟨cs, ?_, ?_⟩
    · simp only [LabeledPlaneTree.shape_node, PlaneTree.size_node, Nat.add_sub_cancel_left]
      exact hcs_len
    · simp only [LabeledPlaneTree.root_node, LabeledPlaneTree.shape_node,
        LabeledPlaneTree.vertices_node]
      dsimp [decodePlaneTree]
      rw [hcs_dec]

/-- Every distance-2 labeled plane tree is realized by `decodePlaneTree` for some choice list of
length `T.shape.size - 1`. -/
theorem decodePlaneTree_of_labeledPlaneTree {N : ℕ} (G : SimpleGraph (Fin N))
    [∀ u : Fin N, Fintype (G.neighborSet u)] {Δ_nat : ℕ}
    (hdeg : ∀ u : Fin N, G.degree u ≤ Δ_nat)
    (T : LabeledPlaneTree (Fin N)) (hdist2 : T.IsDistTwo G) :
    ∃ cs : List (Fin (Δ_nat ^ 2)), cs.length = T.shape.size - 1 ∧
      decodePlaneTree G Δ_nat T.root T.shape cs = some (T.vertices, []) :=
  decodePlaneTree_of_labeledPlaneTree_aux G hdeg T.shape.size T le_rfl hdist2

/-- Decode a triple `(tree shape, root, choice vector)` into a candidate `Finset (Fin N)` (or
`∅` if decoding fails). -/
noncomputable def decodeTreeSet {N : ℕ} (G : SimpleGraph (Fin N)) (Δ_nat r : ℕ)
    (x : {t : PlaneTree // t.size = r} × Fin N × (Fin (r - 1) → Fin (Δ_nat ^ 2))) :
    Finset (Fin N) := by
  classical
  exact match decodePlaneTree G Δ_nat x.2.1 x.1.1 (List.ofFn x.2.2) with
    | some (vs, _) => vs.toFinset
    | none => ∅

/-- Definitional formula for `decodeTreeSet`. -/
theorem decodeTreeSet_def {N : ℕ} (G : SimpleGraph (Fin N)) (Δ_nat r : ℕ)
    (x : {t : PlaneTree // t.size = r} × Fin N × (Fin (r - 1) → Fin (Δ_nat ^ 2))) :
    decodeTreeSet G Δ_nat r x = by
      classical
      exact match decodePlaneTree G Δ_nat x.2.1 x.1.1 (List.ofFn x.2.2) with
        | some (vs, _) => vs.toFinset
        | none => ∅ := by rfl

/-- The finite family of candidate size-`r` independent sets of `G` obtained by decoding all
rooted plane trees of size `r`, roots in `Fin N`, and `Δ_nat ^ 2`-ary distance-2 step choices. -/
noncomputable def candidateIndepSets {N : ℕ} (G : SimpleGraph (Fin N)) (Δ_nat r : ℕ) :
    Finset (Finset (Fin N)) := by
  classical
  exact Finset.filter
    (fun R : Finset (Fin N) ↦ R.card = r ∧ G.IsIndepSet (R : Set (Fin N)))
    ((Finset.univ : Finset
      ({t : PlaneTree // t.size = r} × Fin N × (Fin (r - 1) → Fin (Δ_nat ^ 2)))).image
        (decodeTreeSet G Δ_nat r))

/-- Definitional formula for `candidateIndepSets`. -/
theorem candidateIndepSets_def {N : ℕ} (G : SimpleGraph (Fin N)) (Δ_nat r : ℕ)
    [DecidablePred fun R : Finset (Fin N) ↦ R.card = r ∧ G.IsIndepSet (R : Set (Fin N))] :
    candidateIndepSets G Δ_nat r =
      Finset.filter
        (fun R : Finset (Fin N) ↦ R.card = r ∧ G.IsIndepSet (R : Set (Fin N)))
        ((Finset.univ : Finset
          ({t : PlaneTree // t.size = r} × Fin N × (Fin (r - 1) → Fin (Δ_nat ^ 2)))).image
            (decodeTreeSet G Δ_nat r)) := by
  classical
  dsimp [candidateIndepSets]
  congr!

/-- Every set in `candidateIndepSets G Δ_nat r` has cardinality `r` and is an independent set of
`G`. -/
theorem card_and_isIndepSet_of_mem_candidateIndepSets {N : ℕ} {G : SimpleGraph (Fin N)}
    {Δ_nat r : ℕ} {R : Finset (Fin N)} (hR : R ∈ candidateIndepSets G Δ_nat r) :
    R.card = r ∧ G.IsIndepSet (R : Set (Fin N)) := by
  classical
  rw [candidateIndepSets_def] at hR
  exact (Finset.mem_filter.mp hR).2

/-- Upper bound on the number of candidate size-`r` independent sets: at most
`N * (4 * Δ_nat ^ 2) ^ (r - 1)`. -/
theorem card_candidateIndepSets_le {N : ℕ} (G : SimpleGraph (Fin N)) (Δ_nat r : ℕ) :
    (candidateIndepSets G Δ_nat r).card ≤ N * (4 * Δ_nat ^ 2) ^ (r - 1) := by
  classical
  by_cases hr : r = 0
  · subst hr
    have hempty : candidateIndepSets G Δ_nat 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro R hR
      rw [candidateIndepSets_def, Finset.mem_filter, Finset.mem_image] at hR
      rcases hR with ⟨⟨⟨t, _, _⟩, _, _⟩, _⟩
      have := t.1.size_pos
      have := t.2
      omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
    rw [candidateIndepSets_def]
    calc (Finset.filter (fun R : Finset (Fin N) ↦ R.card = r ∧ G.IsIndepSet (R : Set (Fin N)))
            ((Finset.univ : Finset ({t : PlaneTree // t.size = r} × Fin N ×
              (Fin (r - 1) → Fin (Δ_nat ^ 2)))).image (decodeTreeSet G Δ_nat r))).card
        ≤ ((Finset.univ : Finset ({t : PlaneTree // t.size = r} × Fin N ×
            (Fin (r - 1) → Fin (Δ_nat ^ 2)))).image (decodeTreeSet G Δ_nat r)).card :=
          Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset ({t : PlaneTree // t.size = r} × Fin N ×
            (Fin (r - 1) → Fin (Δ_nat ^ 2)))).card := Finset.card_image_le
      _ = Fintype.card {t : PlaneTree // t.size = r} * (N * (Δ_nat ^ 2) ^ (r - 1)) := by
          simp [Fintype.card_prod]
      _ ≤ 4 ^ (r - 1) * (N * (Δ_nat ^ 2) ^ (r - 1)) := by
          exact Nat.mul_le_mul_right _ (card_planeTree_size_le_four_pow hr1)
      _ = N * (4 * Δ_nat ^ 2) ^ (r - 1) := by
          rw [mul_pow]
          ring

/-- Real-valued upper bound on `(candidateIndepSets G Δ_nat r).card` for `Δ_nat ≤ Δ`. -/
theorem card_candidateIndepSets_le_real {N : ℕ} (G : SimpleGraph (Fin N)) {Δ_nat r : ℕ} {Δ : ℝ}
    (_ : 0 ≤ Δ) (hΔ_nat : (Δ_nat : ℝ) ≤ Δ) :
    ((candidateIndepSets G Δ_nat r).card : ℝ) ≤ (N : ℝ) * (4 * Δ ^ 2) ^ (r - 1) := by
  have h1 : ((candidateIndepSets G Δ_nat r).card : ℝ) ≤
      (N : ℝ) * (4 * (Δ_nat : ℝ) ^ 2) ^ (r - 1) := by
    exact_mod_cast card_candidateIndepSets_le G Δ_nat r
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
  refine pow_le_pow_left₀ (by positivity) ?_ (r - 1)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact pow_le_pow_left₀ (Nat.cast_nonneg Δ_nat) hΔ_nat 2

/-- Any independent set of size `r` realized by a distance-2 labeled plane tree belongs to
`candidateIndepSets G Δ_nat r`. -/
theorem mem_candidateIndepSets_of_labeledPlaneTree {N : ℕ} (G : SimpleGraph (Fin N))
    [∀ u : Fin N, Fintype (G.neighborSet u)] {Δ_nat r : ℕ}
    (hdeg : ∀ u : Fin N, G.degree u ≤ Δ_nat)
    {R : Finset (Fin N)} {T : LabeledPlaneTree (Fin N)}
    (hR_card : R.card = r) (hR_indep : G.IsIndepSet (R : Set (Fin N)))
    (hdist2 : T.IsDistTwo G) (hnodup : T.vertices.Nodup) (hverts : T.vertices.toFinset = R) :
    R ∈ candidateIndepSets G Δ_nat r := by
  classical
  have hsize : T.shape.size = r := by
    rw [T.shape_size_eq_vertices_length, ← List.toFinset_card_of_nodup hnodup, hverts, hR_card]
  obtain ⟨cs, hcs_len, hcs_dec⟩ := decodePlaneTree_of_labeledPlaneTree G hdeg T hdist2
  have hlen : cs.length = r - 1 := by rw [hcs_len, hsize]
  let c : Fin (r - 1) → Fin (Δ_nat ^ 2) := fun i ↦ cs[i.1]'(by omega)
  have hc_ofFn : List.ofFn c = cs := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp [c]
  rw [candidateIndepSets_def, Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨(⟨T.shape, hsize⟩, T.root, c), Finset.mem_univ _, ?_⟩, hR_card, hR_indep⟩
  rw [decodeTreeSet_def]
  dsimp only
  rw [hc_ofFn, hcs_dec]
  exact hverts

/-- Any connected component of `G[B]` of size strictly exceeding `(Δ_nat + 1) * (r - 1)` contains
an independent set `R ∈ candidateIndepSets G Δ_nat r` of size `r`. -/
theorem exists_mem_candidateIndepSets_of_component_gt {N : ℕ} (G : SimpleGraph (Fin N))
    [∀ u : Fin N, Fintype (G.neighborSet u)] (B : Finset (Fin N))
    (C : (G.induce (B : Set (Fin N))).ConnectedComponent)
    {Δ_nat r : ℕ} (hr : 1 ≤ r) (hdeg : ∀ u : Fin N, G.degree u ≤ Δ_nat)
    (hcard : (Δ_nat + 1) * (r - 1) < (inducedComponent G B C).card) :
    ∃ R ∈ candidateIndepSets G Δ_nat r, R ⊆ B ∧ R.card = r ∧ G.IsIndepSet (R : Set (Fin N)) := by
  obtain ⟨R, T, hRB, hRcard, hRindep, hdist2, hnodup, hverts⟩ :=
    exists_indepSet_distTwoTree_of_component_gt G B C hr hdeg hcard
  exact ⟨R, mem_candidateIndepSets_of_labeledPlaneTree G hdeg hRcard hRindep hdist2 hnodup hverts,
    hRB, hRcard, hRindep⟩

end DistTwoIndepSet

/-! ### Union Bound and Component-Size Theorem (`lem:components`) -/

section ComponentSizeBound

/-- Any predicate on a random subset `B : Ω → Finset (Fin N)` is measurable whenever each
coordinate indicator `{ω | j ∈ B ω}` is measurable. -/
theorem measurableSet_pred_of_forall_mem {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {B : Ω → Finset (Fin N)} (hB : ∀ j : Fin N, MeasurableSet {ω | j ∈ B ω})
    (P : Finset (Fin N) → Prop) : MeasurableSet {ω | P (B ω)} := by
  classical
  have hfiber : ∀ S : Finset (Fin N), MeasurableSet {ω | B ω = S} := by
    intro S
    have heq : {ω | B ω = S} =
        (⋂ j ∈ S, {ω | j ∈ B ω}) ∩ (⋂ j ∈ Sᶜ, {ω | j ∈ B ω}ᶜ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl,
        Set.mem_compl_iff]
      constructor
      · rintro rfl
        exact ⟨fun _ hj ↦ hj, fun _ hj ↦ hj⟩
      · rintro ⟨h1, h2⟩
        ext j
        constructor
        · intro hj
          by_contra hjS
          exact h2 j hjS hj
        · exact fun hj ↦ h1 j hj
    rw [heq]
    exact (MeasurableSet.biInter S.countable_toSet fun j _ ↦ hB j).inter
      (MeasurableSet.biInter Sᶜ.countable_toSet fun j _ ↦ (hB j).compl)
  have hunion : {ω | P (B ω)} = ⋃ S ∈ Finset.univ.filter P, {ω | B ω = S} := by
    ext ω
    simp
  rw [hunion]
  exact Finset.measurableSet_biUnion (Finset.univ.filter P) fun S _ ↦ hfiber S

/-- Equation `eq:component-probability`: for every `r ≥ 1`, the probability that `G[B]` has a
connected component of size strictly greater than `(Δ + 1) * (r - 1)` is at most
`N * (4 * Δ ^ 2) ^ (r - 1) * Real.exp (-K * r)`. -/
theorem prob_exists_large_component_le {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {N : ℕ} (G : SimpleGraph (Fin N))
    [∀ v : Fin N, Fintype (G.neighborSet v)] (B : Ω → Finset (Fin N))
    {Δ K : ℝ} {r : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v : Fin N, (G.degree v : ℝ) ≤ Δ) (hr : 1 ≤ r)
    (h_indep : ∀ R : Finset (Fin N), G.IsIndepSet (R : Set (Fin N)) →
      μ.real {ω | R ⊆ B ω} ≤ Real.exp (-K * (R.card : ℝ))) :
    μ.real {ω | ∃ C, ((inducedComponent G (B ω) C).card : ℝ) > (Δ + 1) * ((r : ℝ) - 1)} ≤
      (N : ℝ) * (4 * Δ ^ 2) ^ (r - 1) * Real.exp (-K * (r : ℝ)) := by
  let Δ_nat : ℕ := ⌊Δ⌋₊
  have hΔ_nonneg : 0 ≤ Δ := zero_le_one.trans hΔ
  have hΔ_nat_le : (Δ_nat : ℝ) ≤ Δ := Nat.floor_le hΔ_nonneg
  have hdeg_nat : ∀ v : Fin N, G.degree v ≤ Δ_nat := fun v ↦ Nat.le_floor (hdeg v)
  have hsub :
      {ω | ∃ C, ((inducedComponent G (B ω) C).card : ℝ) > (Δ + 1) * ((r : ℝ) - 1)} ⊆
        ⋃ R ∈ candidateIndepSets G Δ_nat r, {ω | R ⊆ B ω} := by
    intro ω hω
    rcases hω with ⟨C, hC⟩
    have hle_real : ((Δ_nat + 1 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ) ≤ (Δ + 1) * ((r : ℝ) - 1) := by
      have h1 : (Δ_nat : ℝ) + 1 ≤ Δ + 1 := by linarith
      have h2 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub hr, Nat.cast_one]
      have h2_nonneg : 0 ≤ (r : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      rw [Nat.cast_add, Nat.cast_one, h2]
      exact mul_le_mul_of_nonneg_right h1 h2_nonneg
    have hgt_real : ((Δ_nat + 1 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ) <
        ((inducedComponent G (B ω) C).card : ℝ) := hle_real.trans_lt hC
    have hgt_nat : (Δ_nat + 1) * (r - 1) < (inducedComponent G (B ω) C).card := by
      exact_mod_cast hgt_real
    obtain ⟨R, hRmem, hRB, _⟩ :=
      exists_mem_candidateIndepSets_of_component_gt G (B ω) C hr hdeg_nat hgt_nat
    exact Set.mem_iUnion₂.mpr ⟨R, hRmem, hRB⟩
  calc μ.real {ω | ∃ C, ((inducedComponent G (B ω) C).card : ℝ) > (Δ + 1) * ((r : ℝ) - 1)}
      ≤ μ.real (⋃ R ∈ candidateIndepSets G Δ_nat r, {ω | R ⊆ B ω}) :=
        MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top μ _)
    _ ≤ ∑ R ∈ candidateIndepSets G Δ_nat r, μ.real {ω | R ⊆ B ω} :=
        MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _R ∈ candidateIndepSets G Δ_nat r, Real.exp (-K * (r : ℝ)) := by
        refine Finset.sum_le_sum fun R hR ↦ ?_
        obtain ⟨hRcard, hRindep⟩ := card_and_isIndepSet_of_mem_candidateIndepSets hR
        simpa [hRcard] using h_indep R hRindep
    _ = ((candidateIndepSets G Δ_nat r).card : ℝ) * Real.exp (-K * (r : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (4 * Δ ^ 2) ^ (r - 1) * Real.exp (-K * (r : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (card_candidateIndepSets_le_real G hΔ_nonneg hΔ_nat_le) (Real.exp_pos _).le

/-- Lemma `lem:components` (`eq:component-size`): if `K ≥ 2 * log (4 * Δ ^ 2)` (`0 < K`) and
every independent set `R` has `μ.real {ω | R ⊆ B ω} ≤ exp (-K * |R|)`, then with probability at
least `3 / 4`, every connected component of `G[B]` has size at most
`2 * (Δ + 1) * (1 + log (4 * N) / K)`. -/
theorem components_bound {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {N : ℕ} (G : SimpleGraph (Fin N))
    [∀ v : Fin N, Fintype (G.neighborSet v)] (B : Ω → Finset (Fin N))
    (hB_meas : ∀ j : Fin N, MeasurableSet {ω | j ∈ B ω})
    {Δ K : ℝ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v : Fin N, (G.degree v : ℝ) ≤ Δ)
    (hK_pos : 0 < K) (hK : 2 * Real.log (4 * Δ ^ 2) ≤ K)
    (h_indep : ∀ R : Finset (Fin N), G.IsIndepSet (R : Set (Fin N)) →
      μ.real {ω | R ⊆ B ω} ≤ Real.exp (-K * (R.card : ℝ))) :
    (3 : ℝ) / 4 ≤ μ.real {ω | ∀ C, ((inducedComponent G (B ω) C).card : ℝ) ≤
      2 * (Δ + 1) * (1 + Real.log (4 * (N : ℝ)) / K)} := by
  by_cases hN : N = 0
  · subst hN
    have huniv : {ω | ∀ C : (G.induce (B ω : Set (Fin 0))).ConnectedComponent,
        ((inducedComponent G (B ω) C).card : ℝ) ≤
          2 * (Δ + 1) * (1 + Real.log (4 * ((0 : ℕ) : ℝ)) / K)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro C
      obtain ⟨⟨v, _⟩, _⟩ := C.exists_rep
      exact Fin.elim0 v
    rw [huniv]
    simp only [MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
    norm_num
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := Nat.pos_of_ne_zero hN
      exact_mod_cast this
    have h4N_gt_one : (1 : ℝ) < 4 * (N : ℝ) := by linarith
    have hlog4N_pos : 0 < Real.log (4 * (N : ℝ)) := Real.log_pos h4N_gt_one
    let x : ℝ := 2 * Real.log (4 * (N : ℝ)) / K
    have hx_pos : 0 < x := by positivity
    let r : ℕ := Nat.ceil x
    have hr_pos : 1 ≤ r := Nat.ceil_pos.mpr hx_pos
    have hrx : x ≤ (r : ℝ) := Nat.le_ceil x
    have hr_lt : (r : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
    let E : Set Ω :=
      {ω | ∃ C, ((inducedComponent G (B ω) C).card : ℝ) > (Δ + 1) * ((r : ℝ) - 1)}
    have hE_meas : MeasurableSet E := by
      refine measurableSet_pred_of_forall_mem hB_meas
        (fun S ↦ ∃ C : (G.induce (S : Set (Fin N))).ConnectedComponent,
          ((inducedComponent G S C).card : ℝ) > (Δ + 1) * ((r : ℝ) - 1))
    have hprob_E : μ.real E ≤ 1 / 4 := by
      have h1 := prob_exists_large_component_le μ G B hΔ hdeg hr_pos h_indep
      have h4Δ2_pos : 0 < 4 * Δ ^ 2 := by positivity
      have hpow_le : (4 * Δ ^ 2) ^ (r - 1) ≤ Real.exp ((K / 2) * (r : ℝ)) := by
        have hbase : 4 * Δ ^ 2 ≤ Real.exp (K / 2) := by
          rw [← Real.exp_log h4Δ2_pos]
          exact Real.exp_le_exp.mpr (by linarith)
        calc (4 * Δ ^ 2) ^ (r - 1)
            ≤ (Real.exp (K / 2)) ^ (r - 1) := pow_le_pow_left₀ h4Δ2_pos.le hbase _
          _ = Real.exp (((r - 1 : ℕ) : ℝ) * (K / 2)) := (Real.exp_nat_mul (K / 2) (r - 1)).symm
          _ ≤ Real.exp ((r : ℝ) * (K / 2)) := by
            refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by positivity))
            exact_mod_cast Nat.sub_le r 1
          _ = Real.exp ((K / 2) * (r : ℝ)) := by ring_nf
      have hprod_le : (N : ℝ) * (4 * Δ ^ 2) ^ (r - 1) * Real.exp (-K * (r : ℝ)) ≤
          (N : ℝ) * Real.exp (-(K / 2) * (r : ℝ)) := by
        calc (N : ℝ) * (4 * Δ ^ 2) ^ (r - 1) * Real.exp (-K * (r : ℝ))
            ≤ (N : ℝ) * Real.exp ((K / 2) * (r : ℝ)) * Real.exp (-K * (r : ℝ)) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg N)) (Real.exp_pos _).le
          _ = (N : ℝ) * (Real.exp ((K / 2) * (r : ℝ)) * Real.exp (-K * (r : ℝ))) := by ring
          _ = (N : ℝ) * Real.exp (-(K / 2) * (r : ℝ)) := by
              rw [← Real.exp_add]
              ring_nf
      have hexp_le : Real.exp (-(K / 2) * (r : ℝ)) ≤ (4 * (N : ℝ))⁻¹ := by
        have harg : Real.log (4 * (N : ℝ)) ≤ (K / 2) * (r : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hrx (by positivity : 0 ≤ K / 2)
          have hcancel : (K / 2) * x = Real.log (4 * (N : ℝ)) := by
            dsimp [x]
            field_simp [hK_pos.ne']
          linarith
        calc Real.exp (-(K / 2) * (r : ℝ))
            ≤ Real.exp (-Real.log (4 * (N : ℝ))) := Real.exp_le_exp.mpr (by linarith)
          _ = (4 * (N : ℝ))⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      have hN_pos : (0 : ℝ) < N := by positivity
      calc μ.real E
          ≤ (N : ℝ) * (4 * Δ ^ 2) ^ (r - 1) * Real.exp (-K * (r : ℝ)) := h1
        _ ≤ (N : ℝ) * Real.exp (-(K / 2) * (r : ℝ)) := hprod_le
        _ ≤ (N : ℝ) * (4 * (N : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hexp_le hN_pos.le
        _ = 1 / 4 := by field_simp [hN_pos.ne']
    have hcompl_sub :
        Eᶜ ⊆ {ω | ∀ C, ((inducedComponent G (B ω) C).card : ℝ) ≤
          2 * (Δ + 1) * (1 + Real.log (4 * (N : ℝ)) / K)} := by
      intro ω hω C
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_lt] at hω
      have hC := hω C
      have hthresh : (Δ + 1) * ((r : ℝ) - 1) ≤
          2 * (Δ + 1) * (1 + Real.log (4 * (N : ℝ)) / K) := by
        have hr1_le : (r : ℝ) - 1 ≤ x := by linarith
        have hΔ1_nonneg : 0 ≤ Δ + 1 := by linarith
        calc (Δ + 1) * ((r : ℝ) - 1)
            ≤ (Δ + 1) * x := mul_le_mul_of_nonneg_left hr1_le hΔ1_nonneg
          _ = 2 * (Δ + 1) * (Real.log (4 * (N : ℝ)) / K) := by dsimp [x]; ring
          _ ≤ 2 * (Δ + 1) * (1 + Real.log (4 * (N : ℝ)) / K) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
      exact hC.trans hthresh
    have hcompl_ge : (3 : ℝ) / 4 ≤ μ.real Eᶜ := by
      linarith [MeasureTheory.probReal_add_probReal_compl (μ := μ) hE_meas]
    exact hcompl_ge.trans
      (MeasureTheory.measureReal_mono hcompl_sub (MeasureTheory.measure_ne_top μ _))

/-- Existential form of `lem:components` matching the paper statement verbatim (`∃ C > 0`). -/
theorem exists_components_bound {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {N : ℕ} (G : SimpleGraph (Fin N))
    [∀ v : Fin N, Fintype (G.neighborSet v)] (B : Ω → Finset (Fin N))
    (hB_meas : ∀ j : Fin N, MeasurableSet {ω | j ∈ B ω})
    {Δ K : ℝ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v : Fin N, (G.degree v : ℝ) ≤ Δ)
    (hK_pos : 0 < K) (hK : 2 * Real.log (4 * Δ ^ 2) ≤ K)
    (h_indep : ∀ R : Finset (Fin N), G.IsIndepSet (R : Set (Fin N)) →
      μ.real {ω | R ⊆ B ω} ≤ Real.exp (-K * (R.card : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ (3 : ℝ) / 4 ≤ μ.real {ω | ∀ S, ((inducedComponent G (B ω) S).card : ℝ) ≤
      C * (Δ + 1) * (1 + Real.log (4 * (N : ℝ)) / K)} :=
  ⟨2, by norm_num, components_bound μ G B hB_meas hΔ hdeg hK_pos hK h_indep⟩

/-- Discrete-measurable-space specialization of `components_bound` requiring no measurability
hypothesis on `B`. -/
theorem discrete_components_bound {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {N : ℕ} (G : SimpleGraph (Fin N)) [∀ v : Fin N, Fintype (G.neighborSet v)]
    (B : Ω → Finset (Fin N)) {Δ K : ℝ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : Fin N, (G.degree v : ℝ) ≤ Δ) (hK_pos : 0 < K)
    (hK : 2 * Real.log (4 * Δ ^ 2) ≤ K)
    (h_indep : ∀ R : Finset (Fin N), G.IsIndepSet (R : Set (Fin N)) →
      μ.real {ω | R ⊆ B ω} ≤ Real.exp (-K * (R.card : ℝ))) :
    (3 : ℝ) / 4 ≤ μ.real {ω | ∀ C, ((inducedComponent G (B ω) C).card : ℝ) ≤
      2 * (Δ + 1) * (1 + Real.log (4 * (N : ℝ)) / K)} :=
  components_bound μ G B (fun _ ↦ DiscreteMeasurableSpace.forall_measurableSet _)
    hΔ hdeg hK_pos hK h_indep

/-- `PMF` specialization of `components_bound` equipped with `⊤ : MeasurableSpace Ω`, requiring
no `MeasurableSpace` instance or measurability proofs on `Ω`. -/
theorem pmf_components_bound {Ω : Type*} {N : ℕ} (p : PMF Ω)
    (G : SimpleGraph (Fin N)) [∀ v : Fin N, Fintype (G.neighborSet v)]
    (B : Ω → Finset (Fin N)) {Δ K : ℝ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : Fin N, (G.degree v : ℝ) ≤ Δ) (hK_pos : 0 < K)
    (hK : 2 * Real.log (4 * Δ ^ 2) ≤ K)
    (h_indep : ∀ R : Finset (Fin N), G.IsIndepSet (R : Set (Fin N)) →
      (@MeasureTheory.Measure.real Ω ⊤ (@PMF.toMeasure Ω ⊤ p)) {ω | R ⊆ B ω} ≤
        Real.exp (-K * (R.card : ℝ))) :
    (3 : ℝ) / 4 ≤ (@MeasureTheory.Measure.real Ω ⊤ (@PMF.toMeasure Ω ⊤ p))
      {ω | ∀ C, ((inducedComponent G (B ω) C).card : ℝ) ≤
        2 * (Δ + 1) * (1 + Real.log (4 * (N : ℝ)) / K)} := by
  let m : MeasurableSpace Ω := ⊤
  exact components_bound (@PMF.toMeasure Ω m p) G B
    (fun _ ↦ MeasurableSpace.measurableSet_top) hΔ hdeg hK_pos hK h_indep

/-- Outer-measure `PMF` specialization of `components_bound`, avoiding any `MeasurableSpace Ω`
parameter in its statement. -/
theorem pmf_toOuterMeasure_components_bound {Ω : Type*} {N : ℕ} (p : PMF Ω)
    (G : SimpleGraph (Fin N)) [∀ v : Fin N, Fintype (G.neighborSet v)]
    (B : Ω → Finset (Fin N)) {Δ K : ℝ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : Fin N, (G.degree v : ℝ) ≤ Δ) (hK_pos : 0 < K)
    (hK : 2 * Real.log (4 * Δ ^ 2) ≤ K)
    (h_indep : ∀ R : Finset (Fin N), G.IsIndepSet (R : Set (Fin N)) →
      (p.toOuterMeasure {ω | R ⊆ B ω}).toReal ≤ Real.exp (-K * (R.card : ℝ))) :
    (3 : ℝ) / 4 ≤ (p.toOuterMeasure
      {ω | ∀ C, ((inducedComponent G (B ω) C).card : ℝ) ≤
        2 * (Δ + 1) * (1 + Real.log (4 * (N : ℝ)) / K)}).toReal := by
  have hconv : ∀ s : Set Ω,
      (@MeasureTheory.Measure.real Ω ⊤ (@PMF.toMeasure Ω ⊤ p)) s =
        (p.toOuterMeasure s).toReal := fun s ↦ by
    simp only [MeasureTheory.Measure.real]
    rw [@PMF.toMeasure_apply_eq_toOuterMeasure_apply Ω ⊤ p s MeasurableSpace.measurableSet_top]
  rw [← hconv]
  exact pmf_components_bound p G B hΔ hdeg hK_pos hK
    (fun R hR ↦ by simpa only [hconv] using h_indep R hR)

/-- Specialization of `components_bound` to `G = columnGraph A` for a matrix `A` with at most
`d` nonzeros per column and at most `s` nonzeros per row, using `Δ = max 1 (d * (s - 1))`. -/
theorem matrix_components_bound {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (B : Ω → Finset (Fin N)) (hB_meas : ∀ j : Fin N, MeasurableSet {ω | j ∈ B ω})
    {d s K : ℝ} (hd : ∀ j : Fin N, (colSupportCard A j : ℝ) ≤ d)
    (hs : ∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s)
    (hK_pos : 0 < K) (hK : 2 * Real.log (4 * (max 1 (d * (s - 1))) ^ 2) ≤ K)
    (h_indep : ∀ R : Finset (Fin N), (columnGraph A).IsIndepSet (R : Set (Fin N)) →
      μ.real {ω | R ⊆ B ω} ≤ Real.exp (-K * (R.card : ℝ))) :
    (3 : ℝ) / 4 ≤ μ.real {ω | ∀ C,
      ((inducedComponent (columnGraph A) (B ω) C).card : ℝ) ≤
        2 * (max 1 (d * (s - 1)) + 1) * (1 + Real.log (4 * (N : ℝ)) / K)} := by
  classical
  have hdeg : ∀ v : Fin N, ((columnGraph A).degree v : ℝ) ≤ max 1 (d * (s - 1)) := by
    intro v
    by_cases hs1 : 1 ≤ s
    · exact (degree_columnGraph_le (hd v) hs hs1).trans (le_max_right _ _)
    · have hs0 : ∀ i : Fin m, rowSupportCard A i ≤ 0 := by
        intro i
        have hi : (rowSupportCard A i : ℝ) < 1 := (hs i).trans_lt (not_le.mp hs1)
        exact (Nat.lt_one_iff.mp (by exact_mod_cast hi)).le
      have hdeg0 : (columnGraph A).degree v ≤ 0 := by
        simpa using degree_columnGraph_nat_le (colSupportCard_le_rows A v) hs0
      have hdeg_real : ((columnGraph A).degree v : ℝ) ≤ 1 := by
        exact_mod_cast hdeg0.trans (Nat.zero_le 1)
      exact hdeg_real.trans (le_max_left _ _)
  exact components_bound μ (columnGraph A) B hB_meas (le_max_left _ _) hdeg hK_pos hK h_indep

/-- `PMF` specialization of `matrix_components_bound` on `⊤ : MeasurableSpace Ω`. -/
theorem pmf_matrix_components_bound {Ω : Type*} {m N : ℕ} (p : PMF Ω)
    (A : Matrix (Fin m) (Fin N) ℝ) (B : Ω → Finset (Fin N))
    {d s K : ℝ} (hd : ∀ j : Fin N, (colSupportCard A j : ℝ) ≤ d)
    (hs : ∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s)
    (hK_pos : 0 < K) (hK : 2 * Real.log (4 * (max 1 (d * (s - 1))) ^ 2) ≤ K)
    (h_indep : ∀ R : Finset (Fin N), (columnGraph A).IsIndepSet (R : Set (Fin N)) →
      (@MeasureTheory.Measure.real Ω ⊤ (@PMF.toMeasure Ω ⊤ p)) {ω | R ⊆ B ω} ≤
        Real.exp (-K * (R.card : ℝ))) :
    (3 : ℝ) / 4 ≤ (@MeasureTheory.Measure.real Ω ⊤ (@PMF.toMeasure Ω ⊤ p)) {ω | ∀ C,
      ((inducedComponent (columnGraph A) (B ω) C).card : ℝ) ≤
        2 * (max 1 (d * (s - 1)) + 1) * (1 + Real.log (4 * (N : ℝ)) / K)} := by
  let mΩ : MeasurableSpace Ω := ⊤
  exact matrix_components_bound (@PMF.toMeasure Ω mΩ p) A B
    (fun _ ↦ MeasurableSpace.measurableSet_top) hd hs hK_pos hK h_indep

end ComponentSizeBound

end Papers.arxiv_2609_19714

