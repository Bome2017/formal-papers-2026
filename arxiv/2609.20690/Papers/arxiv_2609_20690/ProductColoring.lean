module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "A counterexample to the
   quantum Hedetniemi conjecture", arXiv:2609.20690, https://arxiv.org/abs/2609.20690v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2609_20690.GadgetGraph

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Papers.arxiv_2609_20690.CStarPositivity

/-!
# Product Coloring of $F[K_t] \times H_t$ (`arXiv:2609.20690`, Section 5)

This module formalizes the structural properties of the lexicographic blowup $F[K_t]$, the
distance-based vertex partition $(E_i, O_i, T_i)$ of a base graph $F$ without closed walks of
length $3$ or $5$ (`lem_regions`), Zhu's explicit coloring maps $\psi_y : V(F[K_t]) \to [3t + 2]$
(`productColorFun`) satisfying the list condition $\psi_y(x) \in L(y)$, and the resulting proper
$(3t + 2)$-coloring of the categorical product $F[K_t] \times H_t$ (`productColoring`,
`prop_product`), together with the remark that excluding closed walks of length $5$ already
suffices.

## Main declarations

* `Papers.arxiv_2609_20690.lexProd_top_fiber_isClique`,
  `Papers.arxiv_2609_20690.lexProd_top_adj_of_adj`,
  `Papers.arxiv_2609_20690.lexProd_top_crossEdges_card`: clique-fiber and complete-join
  structure of the lexicographic blowup $F[K_t]$.
* `Papers.arxiv_2609_20690.regionE`, `Papers.arxiv_2609_20690.regionO`,
  `Papers.arxiv_2609_20690.regionT`, `Papers.arxiv_2609_20690.lem_regions`,
  `Papers.arxiv_2609_20690.lem_regions_of_no_walk_five`: the partition of $V(F)$ into
  $E_i$, $O_i$, and $T_i$, independence of $E_i$ and $O_i$, and neighborhood containment.
* `Papers.arxiv_2609_20690.cliqueLabel`, `Papers.arxiv_2609_20690.cliqueLabel_injOn`,
  `Papers.arxiv_2609_20690.productColorFun`,
  `Papers.arxiv_2609_20690.productColorFun_mem_gadgetList`: the clique labels $\lambda_y$,
  injectivity on $C_i$, the maps $\psi_y$, and the list-containment property.
* `Papers.arxiv_2609_20690.productColorFun_ne_of_adj`,
  `Papers.arxiv_2609_20690.productColoring`,
  `Papers.arxiv_2609_20690.productColoring_of_no_walk_five`,
  `Papers.arxiv_2609_20690.colorable_tensorProd_lexProd_top_gadgetGraph`,
  `Papers.arxiv_2609_20690.chromaticNumber_tensorProd_lexProd_top_gadgetGraph_le`,
  `Papers.arxiv_2609_20690.prop_product`,
  `Papers.arxiv_2609_20690.prop_product_of_no_walk_five`: the proper $(3t + 2)$-coloring of
  $F[K_t] \times H_t$ and the bound $\chi(F[K_t] \times H_t) \le 3t + 2$.

## Source correspondence

Corresponds to Section 5 of `main.tex`
and Figure 3(a) of `construction_schematic.tex`:
* Figure 3(a) ($F[K_t]$ fibers and complete join): `lexProd_top_fiber_isClique`,
  `lexProd_top_adj_of_adj`, `lexProd_top_crossEdges_card`.
* Distance partition $(E_i, O_i, T_i)$ and `Lemma~\ref{lem:regions}`: `regionE`, `regionO`,
  `regionT`, `lem_regions`, `lem_regions_of_no_walk_five`.
* Coloring maps (`\eqref{eq:evaluation}`, `\eqref{eq:in-list}`): `cliqueLabel`,
  `productColorFun`, `productColorFun_of_mem_regionE`, `productColorFun_of_mem_regionO`,
  `productColorFun_of_mem_regionT`, `productColorFun_mem_gadgetList`.
* `Proposition~\ref{prop:product}` (`\eqref{eq:cross-condition}`) and `Remark~\ref{rem:hypotheses}`
  (i): `productColorFun_ne_of_adj`, `productColoring`, `productColoring_of_no_walk_five`,
  `prop_product`, `prop_product_of_no_walk_five`.

## Formalization Notes

None.
-/

open scoped Finset

namespace Papers.arxiv_2609_20690

/-! ### Lexicographic blowup `F[K_t]` -/

public section

/-- Adjacency characterization in `F.lexProd (⊤ : SimpleGraph (Fin t))`. -/
theorem lexProd_top_adj {V : Type*} {F : SimpleGraph V} {t : ℕ} {x y : V × Fin t} :
    (F.lexProd (⊤ : SimpleGraph (Fin t))).Adj x y ↔
      F.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 ≠ y.2) := by
  simp [SimpleGraph.lexProd_adj]

/-- Adjacency within a single fiber over `v : V` in `F.lexProd (⊤ : SimpleGraph (Fin t))`. -/
theorem lexProd_top_adj_same_fst {V : Type*} {F : SimpleGraph V} {t : ℕ} {v : V}
    {j j' : Fin t} :
    (F.lexProd (⊤ : SimpleGraph (Fin t))).Adj (v, j) (v, j') ↔ j ≠ j' := by
  simp

/-- Each fiber `{x | x.1 = v}` of `F.lexProd (⊤ : SimpleGraph (Fin t))` induces a clique. -/
theorem lexProd_top_fiber_isClique {V : Type*} (F : SimpleGraph V) (t : ℕ) (v : V) :
    (F.lexProd (⊤ : SimpleGraph (Fin t))).IsClique {x | x.1 = v} := by
  intro x hx y hy hxy
  rw [Set.mem_ofPred_eq] at hx hy
  refine lexProd_top_adj.mpr (Or.inr ⟨hx.trans hy.symm, fun heq ↦ hxy ?_⟩)
  exact Prod.ext (hx.trans hy.symm) heq

/-- Every edge `F.Adj u v` induces the complete bipartite join between the fibers over `u` and
`v` in `F.lexProd (⊤ : SimpleGraph (Fin t))`. -/
theorem lexProd_top_adj_of_adj {V : Type*} {F : SimpleGraph V} {t : ℕ} {u v : V}
    (huv : F.Adj u v) (j j' : Fin t) :
    (F.lexProd (⊤ : SimpleGraph (Fin t))).Adj (u, j) (v, j') :=
  lexProd_top_adj.mpr (Or.inl huv)

/-- For any edge `F.Adj u v`, all `t * t` cross-pairs between the fibers over `u` and `v` are
adjacent in `F.lexProd (⊤ : SimpleGraph (Fin t))`. -/
theorem lexProd_top_crossEdges_card {V : Type*} [DecidableEq V] {F : SimpleGraph V}
    [DecidableRel F.Adj] {t : ℕ} {u v : V} (huv : F.Adj u v) :
    (((Finset.univ : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin t))).filter
      fun jj : Fin t × Fin t ↦
        (F.lexProd (⊤ : SimpleGraph (Fin t))).Adj (u, jj.1) (v, jj.2)).card = t * t := by
  have hfilter :
      (((Finset.univ : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin t))).filter
        fun jj : Fin t × Fin t ↦
          (F.lexProd (⊤ : SimpleGraph (Fin t))).Adj (u, jj.1) (v, jj.2)) =
        (Finset.univ : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin t)) := by
    rw [Finset.filter_eq_self]
    intro jj _
    exact lexProd_top_adj_of_adj huv jj.1 jj.2
  rw [hfilter, Finset.card_product, Finset.card_univ, Fintype.card_fin]

end

/-! ### Distance partition `(E_i, O_i, T_i)` and `lem_regions` -/

@[expose] public section

/-- Vertices at extended distance `0` or `2` from `i` in `F`. -/
def regionE {V : Type*} (F : SimpleGraph V) (i : V) : Set V :=
  {v | F.edist i v = 0 ∨ F.edist i v = 2}

/-- Vertices at extended distance `1` from `i` in `F` (the neighbors of `i`). -/
def regionO {V : Type*} (F : SimpleGraph V) (i : V) : Set V :=
  {v | F.edist i v = 1}

/-- Vertices of `F` at extended distance strictly greater than `2` from `i` (including vertices
in other connected components). -/
def regionT {V : Type*} (F : SimpleGraph V) (i : V) : Set V :=
  (regionE F i ∪ regionO F i)ᶜ

end

public section

/-- Definitional unfolding of `regionE`. -/
theorem regionE_def {V : Type*} (F : SimpleGraph V) (i : V) :
    regionE F i = {v | F.edist i v = 0 ∨ F.edist i v = 2} :=
  rfl

/-- Definitional unfolding of `regionO`. -/
theorem regionO_def {V : Type*} (F : SimpleGraph V) (i : V) :
    regionO F i = {v | F.edist i v = 1} :=
  rfl

/-- Definitional unfolding of `regionT`. -/
theorem regionT_def {V : Type*} (F : SimpleGraph V) (i : V) :
    regionT F i = (regionE F i ∪ regionO F i)ᶜ :=
  rfl

/-- Membership characterization for `regionE`. -/
theorem mem_regionE {V : Type*} {F : SimpleGraph V} {i v : V} :
    v ∈ regionE F i ↔ F.edist i v = 0 ∨ F.edist i v = 2 :=
  Iff.rfl

/-- Membership characterization for `regionO` in terms of `SimpleGraph.edist`. -/
theorem mem_regionO {V : Type*} {F : SimpleGraph V} {i v : V} :
    v ∈ regionO F i ↔ F.edist i v = 1 :=
  Iff.rfl

/-- `regionO F i` coincides with the neighbor set of `i` in `F`. -/
@[simp]
theorem mem_regionO_iff_adj {V : Type*} {F : SimpleGraph V} {i v : V} :
    v ∈ regionO F i ↔ F.Adj i v :=
  SimpleGraph.edist_eq_one_iff_adj

/-- Membership characterization for `regionT`. -/
theorem mem_regionT {V : Type*} {F : SimpleGraph V} {i v : V} :
    v ∈ regionT F i ↔ v ∉ regionE F i ∧ v ∉ regionO F i := by
  simp [regionT_def]

/-- Characterization of `regionE F i ∪ regionO F i` as the closed `edist`-ball of radius `2`. -/
theorem mem_regionE_union_regionO_iff_edist_le_two {V : Type*} {F : SimpleGraph V} {i v : V} :
    v ∈ regionE F i ∪ regionO F i ↔ F.edist i v ≤ 2 := by
  simp only [Set.mem_union, mem_regionE, mem_regionO]
  rcases eq_or_ne (F.edist i v) ⊤ with htop | hne
  · simp [htop]
  · have hn : ((F.edist i v).toNat : ℕ∞) = F.edist i v := ENat.natCast_toNat hne
    rw [← hn]
    have h2 : (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) := rfl
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
    rw [h0, h1, h2]
    simp only [ENat.natCast_inj, ENat.natCast_le_natCast]
    omega

/-- Characterization of `regionT F i` as `{v | 2 < F.edist i v}`. -/
theorem mem_regionT_iff_two_lt_edist {V : Type*} {F : SimpleGraph V} {i v : V} :
    v ∈ regionT F i ↔ 2 < F.edist i v := by
  rw [regionT_def, Set.mem_compl_iff, mem_regionE_union_regionO_iff_edist_le_two, not_le]

/-- The center vertex `i` always lies in `regionE F i`. -/
@[simp]
theorem self_mem_regionE {V : Type*} (F : SimpleGraph V) (i : V) : i ∈ regionE F i :=
  Or.inl (SimpleGraph.edist_self (G := F) (v := i))

/-- The center vertex `i` does not lie in `regionO F i`. -/
theorem self_notMem_regionO {V : Type*} (F : SimpleGraph V) (i : V) : i ∉ regionO F i := by
  simp

/-- The center vertex `i` does not lie in `regionT F i`. -/
@[simp]
theorem self_notMem_regionT {V : Type*} (F : SimpleGraph V) (i : V) : i ∉ regionT F i := by
  simp [regionT_def]

/-- `insert i (regionO F i)` is contained in `regionE F i ∪ regionO F i`. -/
theorem insert_self_regionO_subset {V : Type*} (F : SimpleGraph V) (i : V) :
    insert i (regionO F i) ⊆ regionE F i ∪ regionO F i := by
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl | hv
  · exact Or.inl (self_mem_regionE F _)
  · exact Or.inr hv

/-- `regionE F i` and `regionO F i` are disjoint. -/
theorem disjoint_regionE_regionO {V : Type*} (F : SimpleGraph V) (i : V) :
    Disjoint (regionE F i) (regionO F i) := by
  rw [Set.disjoint_left]
  intro v hE hO
  rw [mem_regionO] at hO
  rcases hE with h | h <;> rw [h] at hO <;> exact absurd hO (by decide)

/-- `regionE F i` and `regionT F i` are disjoint. -/
theorem disjoint_regionE_regionT {V : Type*} (F : SimpleGraph V) (i : V) :
    Disjoint (regionE F i) (regionT F i) :=
  Set.disjoint_left.mpr fun _ hE hT ↦ hT (Or.inl hE)

/-- `regionO F i` and `regionT F i` are disjoint. -/
theorem disjoint_regionO_regionT {V : Type*} (F : SimpleGraph V) (i : V) :
    Disjoint (regionO F i) (regionT F i) :=
  Set.disjoint_left.mpr fun _ hO hT ↦ hT (Or.inr hO)

/-- The three regions `regionE F i`, `regionO F i`, and `regionT F i` cover the vertex set. -/
theorem regionE_union_regionO_union_regionT {V : Type*} (F : SimpleGraph V) (i : V) :
    regionE F i ∪ regionO F i ∪ regionT F i = Set.univ := by
  rw [regionT_def, Set.union_compl_self]

/-- Case exhaustion for membership in `regionE F i`, `regionO F i`, or `regionT F i`. -/
theorem region_cases {V : Type*} (F : SimpleGraph V) (i v : V) :
    v ∈ regionE F i ∨ v ∈ regionO F i ∨ v ∈ regionT F i := by
  by_cases hE : v ∈ regionE F i
  · exact Or.inl hE
  · by_cases hO : v ∈ regionO F i
    · exact Or.inr (Or.inl hO)
    · exact Or.inr (Or.inr (mem_regionT.mpr ⟨hE, hO⟩))

/-- `regionE F i` is an independent set whenever `F` has no closed walk of length `5` at `i`. -/
theorem regionE_isIndepSet {V : Type*} {F : SimpleGraph V} {i : V}
    (h5 : ∀ w : F.Walk i i, w.length ≠ 5) :
    F.IsIndepSet (regionE F i) := by
  intro u hu v hv _ hadj
  rcases hu with hu0 | hu2 <;> rcases hv with hv0 | hv2
  · rw [SimpleGraph.edist_eq_zero_iff] at hu0 hv0
    exact hadj.ne (hu0.symm.trans hv0)
  · rw [SimpleGraph.edist_eq_zero_iff] at hu0
    subst hu0
    have h1 : F.edist i v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
    rw [h1] at hv2
    exact absurd hv2 (by decide)
  · rw [SimpleGraph.edist_eq_zero_iff] at hv0
    subst hv0
    have h1 : F.edist i u = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm
    rw [h1] at hu2
    exact absurd hu2 (by decide)
  · obtain ⟨_, _, w, hw⟩ := SimpleGraph.edist_eq_two_iff.mp hu2
    obtain ⟨_, _, w', hw'⟩ := SimpleGraph.edist_eq_two_iff.mp hv2
    rw [SimpleGraph.mem_commonNeighbors] at hw hw'
    let walk5 : F.Walk i i :=
      .cons hw.1 (.cons hw.2.symm (.cons hadj (.cons hw'.2 (.cons hw'.1.symm .nil))))
    exact h5 walk5 rfl

/-- `regionO F i` is an independent set whenever `F` has no closed walk of length `3` at `i`. -/
theorem regionO_isIndepSet {V : Type*} {F : SimpleGraph V} {i : V}
    (h3 : ∀ w : F.Walk i i, w.length ≠ 3) :
    F.IsIndepSet (regionO F i) := by
  intro u hu v hv _ hadj
  rw [mem_regionO_iff_adj] at hu hv
  let walk3 : F.Walk i i := .cons hu (.cons hadj (.cons hv.symm .nil))
  exact h3 walk3 rfl

/-- Non-adjacency helper for vertices in `regionE F i`. -/
theorem not_adj_of_mem_regionE {V : Type*} {F : SimpleGraph V} {i u v : V}
    (h5 : ∀ w : F.Walk i i, w.length ≠ 5) (hu : u ∈ regionE F i) (hv : v ∈ regionE F i) :
    ¬ F.Adj u v := fun hadj ↦
  regionE_isIndepSet h5 hu hv hadj.ne hadj

/-- Non-adjacency helper for vertices in `regionO F i`. -/
theorem not_adj_of_mem_regionO {V : Type*} {F : SimpleGraph V} {i u v : V}
    (h3 : ∀ w : F.Walk i i, w.length ≠ 3) (hu : u ∈ regionO F i) (hv : v ∈ regionO F i) :
    ¬ F.Adj u v := fun hadj ↦
  regionO_isIndepSet h3 hu hv hadj.ne hadj

/-- Every neighbor of a vertex in `insert i (regionO F i)` lies in `regionE F i ∪ regionO F i`. -/
theorem adj_mem_regionE_union_regionO {V : Type*} {F : SimpleGraph V} {i u v : V}
    (hu : u ∈ insert i (regionO F i)) (huv : F.Adj u v) :
    v ∈ regionE F i ∪ regionO F i := by
  rcases hu with rfl | huO
  · exact Or.inr (mem_regionO_iff_adj.mpr huv)
  · rw [mem_regionO] at huO
    have huv1 : F.edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr huv
    have hle : F.edist i v ≤ 2 := by
      calc F.edist i v
        _ ≤ F.edist i u + F.edist u v := F.edist_triangle
        _ = 1 + 1 := by rw [huO, huv1]
        _ = 2 := one_add_one_eq_two
    exact mem_regionE_union_regionO_iff_edist_le_two.mpr hle

/-- There is no edge between `regionO F i` and `regionT F i`. -/
theorem not_adj_regionO_regionT {V : Type*} {F : SimpleGraph V} {i u v : V}
    (hu : u ∈ regionO F i) (hv : v ∈ regionT F i) :
    ¬ F.Adj u v := fun huv ↦
  hv (adj_mem_regionE_union_regionO (Set.mem_insert_of_mem i hu) huv)

/-- Region properties of the partition `(E_i, O_i, T_i)` when `F` has no closed walk of length
`3` or `5`. -/
theorem lem_regions {V : Type*} {F : SimpleGraph V}
    (hwalk : ∀ (u : V) (w : F.Walk u u), w.length ≠ 3 ∧ w.length ≠ 5) (i : V) :
    (F.IsIndepSet (regionE F i) ∧ F.IsIndepSet (regionO F i)) ∧
    (∀ u ∈ insert i (regionO F i), ∀ v, F.Adj u v → v ∈ regionE F i ∪ regionO F i) ∧
    (∀ u ∈ regionO F i, ∀ v ∈ regionT F i, ¬ F.Adj u v) :=
  ⟨⟨regionE_isIndepSet fun w ↦ (hwalk i w).2, regionO_isIndepSet fun w ↦ (hwalk i w).1⟩,
   fun _ hu _ huv ↦ adj_mem_regionE_union_regionO hu huv,
   fun _ hu _ hv ↦ not_adj_regionO_regionT hu hv⟩

/-- Variant of `lem_regions` assuming only the absence of closed walks of length `5`. -/
theorem lem_regions_of_no_walk_five {V : Type*} {F : SimpleGraph V}
    (h5 : ∀ (u : V) (w : F.Walk u u), w.length ≠ 5) (i : V) :
    (F.IsIndepSet (regionE F i) ∧ F.IsIndepSet (regionO F i)) ∧
    (∀ u ∈ insert i (regionO F i), ∀ v, F.Adj u v → v ∈ regionE F i ∪ regionO F i) ∧
    (∀ u ∈ regionO F i, ∀ v ∈ regionT F i, ¬ F.Adj u v) :=
  lem_regions (fun u w ↦ ⟨no_walk_three_of_no_walk_five h5 u w, h5 u w⟩) i

end

/-! ### Clique labels and product coloring map `ψ_y` -/

@[expose] public section

/-- The distinguished label `λ_y ∈ Fin (3 * t + 2)` for clique vertices `y ∈ C_i`: `o` on `.ell i o`
and `b` on `.z i b` (extended canonically outside `⋃ i, C_i`). -/
def cliqueLabel {t : ℕ} : GadgetVertex t → Fin (3 * t + 2)
  | .anchor r => r
  | .center => ⟨0, by omega⟩
  | .ell _ o => o.1
  | .z _ b => b.1
  | .h _ b => b.1

/-- The explicit product coloring map `ψ_y(x)` sending `(x, y)` to a label in `Fin (3 * t + 2)`. -/
noncomputable def productColorFun {t : ℕ} (F : SimpleGraph (Fin (2 * t)))
    (y : GadgetVertex t) (x : Fin (2 * t) × Fin t) : Fin (3 * t + 2) :=
  match y with
  | .anchor r => r
  | .center => liftLabel t x.1
  | .h i b =>
    let _ := Classical.dec (x.1 ∈ regionO F i)
    if x.1 = i ∨ x.1 ∈ regionO F i then b.1 else liftLabel t i
  | .ell i o =>
    let _ := Classical.dec (x.1 ∈ regionE F i)
    let _ := Classical.dec (x.1 ∈ regionO F i)
    if x.1 ∈ regionE F i then
      gadgetRho t i ⟨x.2.1, Eq.mpr (congrArg (x.2.1 < ·) (two_mul t))
        (Nat.lt_of_lt_of_le x.2.2 (Nat.le_add_left t t))⟩
    else if x.1 ∈ regionO F i then
      gadgetRho t i ⟨t + x.2.1, Eq.mpr (congrArg (t + x.2.1 < ·) (two_mul t))
        (Nat.add_lt_add_left x.2.2 t)⟩
    else o.1
  | .z i b =>
    let _ := Classical.dec (x.1 ∈ regionE F i)
    let _ := Classical.dec (x.1 ∈ regionO F i)
    if x.1 ∈ regionE F i then
      gadgetRho t i ⟨x.2.1, Eq.mpr (congrArg (x.2.1 < ·) (two_mul t))
        (Nat.lt_of_lt_of_le x.2.2 (Nat.le_add_left t t))⟩
    else if x.1 ∈ regionO F i then
      gadgetRho t i ⟨t + x.2.1, Eq.mpr (congrArg (t + x.2.1 < ·) (two_mul t))
        (Nat.add_lt_add_left x.2.2 t)⟩
    else b.1

end

public section

/-- Definitional unfolding of `cliqueLabel`. -/
theorem cliqueLabel_def {t : ℕ} (y : GadgetVertex t) :
    cliqueLabel y =
      match y with
      | .anchor r => r
      | .center => ⟨0, by omega⟩
      | .ell _ o => o.1
      | .z _ b => b.1
      | .h _ b => b.1 := by
  cases y <;> rfl

/-- Evaluation of `cliqueLabel` on `.ell i o`. -/
@[simp]
theorem cliqueLabel_ell {t : ℕ} (i : Fin (2 * t)) (o : gadgetO t i) :
    cliqueLabel (.ell i o) = o.1 :=
  rfl

/-- Evaluation of `cliqueLabel` on `.z i b`. -/
@[simp]
theorem cliqueLabel_z {t : ℕ} (i : Fin (2 * t)) (b : labelSetGamma t) :
    cliqueLabel (.z i b) = b.1 :=
  rfl

/-- For every `y ∈ gadgetClique t i`, `cliqueLabel y` belongs to `gadgetO t i ∪ labelSetGamma t`. -/
theorem cliqueLabel_mem_gadgetO_union_labelSetGamma {t : ℕ} {i : Fin (2 * t)} {y : GadgetVertex t}
    (hy : y ∈ gadgetClique t i) :
    cliqueLabel y ∈ gadgetO t i ∪ labelSetGamma t := by
  rcases mem_gadgetClique_iff.mp hy with ⟨o, rfl⟩ | ⟨b, rfl⟩
  · exact Finset.mem_union_left _ o.2
  · exact Finset.mem_union_right _ b.2

/-- For every `y ∈ gadgetClique t i`, `cliqueLabel y` belongs to `gadgetList t y`. -/
theorem cliqueLabel_mem_gadgetList {t : ℕ} {i : Fin (2 * t)} {y : GadgetVertex t}
    (hy : y ∈ gadgetClique t i) :
    cliqueLabel y ∈ gadgetList t y := by
  rcases mem_gadgetClique_iff.mp hy with ⟨o, rfl⟩ | ⟨b, rfl⟩
  · exact gadgetO_subset_labelSetLambdaCompl t i o.2
  · exact Finset.mem_insert_self _ _

/-- The map `y ↦ cliqueLabel y` is injective on each clique `gadgetClique t i`. -/
theorem cliqueLabel_injOn (t : ℕ) (i : Fin (2 * t)) :
    Set.InjOn cliqueLabel (gadgetClique t i : Set (GadgetVertex t)) := by
  intro y₁ hy₁ y₂ hy₂ heq
  rcases mem_gadgetClique_iff.mp hy₁ with ⟨o₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
    rcases mem_gadgetClique_iff.mp hy₂ with ⟨o₂, rfl⟩ | ⟨b₂, rfl⟩
  · exact congrArg (GadgetVertex.ell i) (Subtype.ext heq)
  · simp only [cliqueLabel_ell, cliqueLabel_z] at heq
    exact absurd (heq ▸ gadgetO_subset_labelSetLambda t i o₁.2)
      (notMem_labelSetLambda_of_mem_labelSetGamma b₂.2)
  · simp only [cliqueLabel_z, cliqueLabel_ell] at heq
    exact absurd (heq.symm ▸ gadgetO_subset_labelSetLambda t i o₂.2)
      (notMem_labelSetLambda_of_mem_labelSetGamma b₁.2)
  · exact congrArg (GadgetVertex.z i) (Subtype.ext heq)

/-- Distinct vertices of `gadgetClique t i` have distinct `cliqueLabel` values. -/
theorem cliqueLabel_ne_of_ne {t : ℕ} {i : Fin (2 * t)} {y₁ y₂ : GadgetVertex t}
    (hy₁ : y₁ ∈ gadgetClique t i) (hy₂ : y₂ ∈ gadgetClique t i) (hne : y₁ ≠ y₂) :
    cliqueLabel y₁ ≠ cliqueLabel y₂ :=
  fun heq ↦ hne (cliqueLabel_injOn t i hy₁ hy₂ heq)

/-- Definitional unfolding of `productColorFun`. -/
theorem productColorFun_def {t : ℕ} (F : SimpleGraph (Fin (2 * t))) (y : GadgetVertex t)
    (x : Fin (2 * t) × Fin t) :
    productColorFun F y x =
      match y with
      | .anchor r => r
      | .center => liftLabel t x.1
      | .h i b =>
        let _ := Classical.dec (x.1 ∈ regionO F i)
        if x.1 = i ∨ x.1 ∈ regionO F i then b.1 else liftLabel t i
      | .ell i o =>
        let _ := Classical.dec (x.1 ∈ regionE F i)
        let _ := Classical.dec (x.1 ∈ regionO F i)
        if x.1 ∈ regionE F i then
          gadgetRho t i ⟨x.2.1, Eq.mpr (congrArg (x.2.1 < ·) (two_mul t))
            (Nat.lt_of_lt_of_le x.2.2 (Nat.le_add_left t t))⟩
        else if x.1 ∈ regionO F i then
          gadgetRho t i ⟨t + x.2.1, Eq.mpr (congrArg (t + x.2.1 < ·) (two_mul t))
            (Nat.add_lt_add_left x.2.2 t)⟩
        else o.1
      | .z i b =>
        let _ := Classical.dec (x.1 ∈ regionE F i)
        let _ := Classical.dec (x.1 ∈ regionO F i)
        if x.1 ∈ regionE F i then
          gadgetRho t i ⟨x.2.1, Eq.mpr (congrArg (x.2.1 < ·) (two_mul t))
            (Nat.lt_of_lt_of_le x.2.2 (Nat.le_add_left t t))⟩
        else if x.1 ∈ regionO F i then
          gadgetRho t i ⟨t + x.2.1, Eq.mpr (congrArg (t + x.2.1 < ·) (two_mul t))
            (Nat.add_lt_add_left x.2.2 t)⟩
        else b.1 := by
  cases y <;> rfl

/-- Evaluation of `productColorFun` on an anchor vertex. -/
@[simp]
theorem productColorFun_anchor {t : ℕ} (F : SimpleGraph (Fin (2 * t))) (r : Fin (3 * t + 2))
    (x : Fin (2 * t) × Fin t) :
    productColorFun F (.anchor r) x = r :=
  rfl

/-- Evaluation of `productColorFun` on the center vertex. -/
@[simp]
theorem productColorFun_center {t : ℕ} (F : SimpleGraph (Fin (2 * t)))
    (x : Fin (2 * t) × Fin t) :
    productColorFun F .center x = liftLabel t x.1 :=
  rfl

/-- Evaluation of `productColorFun` on `.h i b` when `x.1 ∈ insert i (regionO F i)`. -/
theorem productColorFun_h_of_mem {t : ℕ} {F : SimpleGraph (Fin (2 * t))} {i : Fin (2 * t)}
    {b : labelSetGamma t} {x : Fin (2 * t) × Fin t} (hx : x.1 ∈ insert i (regionO F i)) :
    productColorFun F (.h i b) x = b.1 := by
  classical
  have hx' : x.1 = i ∨ x.1 ∈ regionO F i := by simpa using hx
  dsimp only [productColorFun]
  split_ifs
  rfl

/-- Evaluation of `productColorFun` on `.h i b` when `x.1 ∉ insert i (regionO F i)`. -/
theorem productColorFun_h_of_notMem {t : ℕ} {F : SimpleGraph (Fin (2 * t))} {i : Fin (2 * t)}
    {b : labelSetGamma t} {x : Fin (2 * t) × Fin t} (hx : x.1 ∉ insert i (regionO F i)) :
    productColorFun F (.h i b) x = liftLabel t i := by
  classical
  have hx' : ¬ (x.1 = i ∨ x.1 ∈ regionO F i) := by simpa using hx
  dsimp only [productColorFun]
  split_ifs
  rfl

/-- Values of `productColorFun` on `.h i b` belong to `{liftLabel t i, b.1}`. -/
theorem productColorFun_h_mem_pair {t : ℕ} (F : SimpleGraph (Fin (2 * t))) (i : Fin (2 * t))
    (b : labelSetGamma t) (x : Fin (2 * t) × Fin t) :
    productColorFun F (.h i b) x ∈ ({liftLabel t i, b.1} : Finset (Fin (3 * t + 2))) := by
  by_cases hx : x.1 ∈ insert i (regionO F i)
  · simp [productColorFun_h_of_mem hx]
  · simp [productColorFun_h_of_notMem hx]

/-- Evaluation of `productColorFun` on `y ∈ gadgetClique t i` when `x.1 ∈ regionE F i`. -/
theorem productColorFun_of_mem_regionE {t : ℕ} {F : SimpleGraph (Fin (2 * t))}
    {i : Fin (2 * t)} {y : GadgetVertex t} (hy : y ∈ gadgetClique t i)
    {x : Fin (2 * t) × Fin t} (hx : x.1 ∈ regionE F i) :
    productColorFun F y x = gadgetRho t i ⟨x.2.1, by omega⟩ := by
  classical
  rcases mem_gadgetClique_iff.mp hy with ⟨o, rfl⟩ | ⟨b, rfl⟩ <;>
  · dsimp only [productColorFun]
    split_ifs
    rfl

/-- Evaluation of `productColorFun` on `y ∈ gadgetClique t i` when `x.1 ∈ regionO F i`. -/
theorem productColorFun_of_mem_regionO {t : ℕ} {F : SimpleGraph (Fin (2 * t))}
    {i : Fin (2 * t)} {y : GadgetVertex t} (hy : y ∈ gadgetClique t i)
    {x : Fin (2 * t) × Fin t} (hx : x.1 ∈ regionO F i) :
    productColorFun F y x = gadgetRho t i ⟨t + x.2.1, by omega⟩ := by
  classical
  have hnotE : x.1 ∉ regionE F i := Set.disjoint_right.mp (disjoint_regionE_regionO F i) hx
  rcases mem_gadgetClique_iff.mp hy with ⟨o, rfl⟩ | ⟨b, rfl⟩ <;>
  · dsimp only [productColorFun]
    split_ifs
    rfl

/-- Evaluation of `productColorFun` on `y ∈ gadgetClique t i` when `x.1 ∈ regionT F i`. -/
theorem productColorFun_of_mem_regionT {t : ℕ} {F : SimpleGraph (Fin (2 * t))}
    {i : Fin (2 * t)} {y : GadgetVertex t} (hy : y ∈ gadgetClique t i)
    {x : Fin (2 * t) × Fin t} (hx : x.1 ∈ regionT F i) :
    productColorFun F y x = cliqueLabel y := by
  classical
  obtain ⟨hnotE, hnotO⟩ := mem_regionT.mp hx
  rcases mem_gadgetClique_iff.mp hy with ⟨o, rfl⟩ | ⟨b, rfl⟩ <;>
  · dsimp only [productColorFun]
    split_ifs
    rfl

/-- On `regionE F i ∪ regionO F i`, a clique vertex `y ∈ gadgetClique t i` always receives a
label in `labelSetLambdaCompl t i`. -/
theorem productColorFun_mem_labelSetLambdaCompl_of_mem_regionE_union_regionO {t : ℕ}
    {F : SimpleGraph (Fin (2 * t))} {i : Fin (2 * t)} {y : GadgetVertex t}
    (hy : y ∈ gadgetClique t i) {x : Fin (2 * t) × Fin t}
    (hx : x.1 ∈ regionE F i ∪ regionO F i) :
    productColorFun F y x ∈ labelSetLambdaCompl t i := by
  rcases hx with hE | hO
  · rw [productColorFun_of_mem_regionE hy hE]
    exact gadgetRho_mem_labelSetLambdaCompl t i _
  · rw [productColorFun_of_mem_regionO hy hO]
    exact gadgetRho_mem_labelSetLambdaCompl t i _

/-- On `regionE F i`, `productColorFun F y x` lies in `gadgetE t i` for `y ∈ gadgetClique t i`.
-/
theorem productColorFun_mem_gadgetE {t : ℕ} {F : SimpleGraph (Fin (2 * t))} {i : Fin (2 * t)}
    {y : GadgetVertex t} (hy : y ∈ gadgetClique t i) {x : Fin (2 * t) × Fin t}
    (hx : x.1 ∈ regionE F i) :
    productColorFun F y x ∈ gadgetE t i := by
  rw [productColorFun_of_mem_regionE hy hx]
  exact gadgetRho_mem_gadgetE t i x.2

/-- On `regionO F i`, `productColorFun F y x` lies in `gadgetO t i` for `y ∈ gadgetClique t i`.
-/
theorem productColorFun_mem_gadgetO {t : ℕ} {F : SimpleGraph (Fin (2 * t))} {i : Fin (2 * t)}
    {y : GadgetVertex t} (hy : y ∈ gadgetClique t i) {x : Fin (2 * t) × Fin t}
    (hx : x.1 ∈ regionO F i) :
    productColorFun F y x ∈ gadgetO t i := by
  rw [productColorFun_of_mem_regionO hy hx]
  exact gadgetRho_add_mem_gadgetO t i x.2

/-- List containment: `productColorFun F y x ∈ gadgetList t y` for all `y` and `x`. -/
theorem productColorFun_mem_gadgetList {t : ℕ} (F : SimpleGraph (Fin (2 * t)))
    (y : GadgetVertex t) (x : Fin (2 * t) × Fin t) :
    productColorFun F y x ∈ gadgetList t y := by
  cases y with
  | anchor r => simp
  | center => simp
  | h i b =>
    rw [gadgetList_h]
    exact productColorFun_h_mem_pair F i b x
  | ell i o =>
    have hy : GadgetVertex.ell i o ∈ gadgetClique t i := ell_mem_gadgetClique t i o
    rcases region_cases F i x.1 with hE | hO | hT
    · exact gadgetList_ell t i o ▸
        productColorFun_mem_labelSetLambdaCompl_of_mem_regionE_union_regionO hy (Or.inl hE)
    · exact gadgetList_ell t i o ▸
        productColorFun_mem_labelSetLambdaCompl_of_mem_regionE_union_regionO hy (Or.inr hO)
    · rw [productColorFun_of_mem_regionT hy hT]
      exact cliqueLabel_mem_gadgetList hy
  | z i b =>
    have hy : GadgetVertex.z i b ∈ gadgetClique t i := z_mem_gadgetClique t i b
    rcases region_cases F i x.1 with hE | hO | hT
    · rw [gadgetList_z]
      exact Finset.mem_insert_of_mem
        (productColorFun_mem_labelSetLambdaCompl_of_mem_regionE_union_regionO hy (Or.inl hE))
    · rw [gadgetList_z]
      exact Finset.mem_insert_of_mem
        (productColorFun_mem_labelSetLambdaCompl_of_mem_regionE_union_regionO hy (Or.inr hO))
    · rw [productColorFun_of_mem_regionT hy hT]
      exact cliqueLabel_mem_gadgetList hy

end

/-! ### Proper product coloring (`prop_product`) -/

public section

private theorem productColorFun_ne_of_adj_clique {t : ℕ} {F : SimpleGraph (Fin (2 * t))}
    (hwalk : ∀ (u : Fin (2 * t)) (w : F.Walk u u), w.length ≠ 3 ∧ w.length ≠ 5)
    (i : Fin (2 * t)) {y y' : GadgetVertex t} (hy : y ∈ gadgetClique t i)
    (hy' : y' ∈ gadgetClique t i) (hne : y ≠ y') {x x' : Fin (2 * t) × Fin t}
    (hx : (F.lexProd (⊤ : SimpleGraph (Fin t))).Adj x x') :
    productColorFun F y x ≠ productColorFun F y' x' := by
  obtain ⟨⟨hEind, hOind⟩, _, hOT⟩ := lem_regions hwalk i
  have hnotE : x.1 ∈ regionE F i → x'.1 ∈ regionE F i → ¬ F.Adj x.1 x'.1 := fun h1 h2 hadj ↦
    hEind h1 h2 hadj.ne hadj
  have hnotO : x.1 ∈ regionO F i → x'.1 ∈ regionO F i → ¬ F.Adj x.1 x'.1 := fun h1 h2 hadj ↦
    hOind h1 h2 hadj.ne hadj
  rcases region_cases F i x.1 with hvE | hvO | hvT <;>
    rcases region_cases F i x'.1 with hv'E | hv'O | hv'T
  · have hsame : x.1 = x'.1 ∧ x.2 ≠ x'.2 := by
      rcases lexProd_top_adj.mp hx with hadj | h
      · exact absurd hadj (hnotE hvE hv'E)
      · exact h
    rw [productColorFun_of_mem_regionE hy hvE, productColorFun_of_mem_regionE hy' hv'E]
    intro heq
    exact hsame.2 (Fin.ext (Fin.mk.inj (gadgetRho_inj.mp heq)))
  · intro heq
    have hmem : productColorFun F y x ∈ gadgetO t i :=
      heq ▸ productColorFun_mem_gadgetO hy' hv'O
    exact Finset.disjoint_left.mp (disjoint_gadgetE_gadgetO t i)
      (productColorFun_mem_gadgetE hy hvE) hmem
  · intro heq
    have hmemE : productColorFun F y x ∈ gadgetE t i := productColorFun_mem_gadgetE hy hvE
    have hmemT : productColorFun F y x ∈ gadgetO t i ∪ labelSetGamma t := by
      rw [heq, productColorFun_of_mem_regionT hy' hv'T]
      exact cliqueLabel_mem_gadgetO_union_labelSetGamma hy'
    rcases Finset.mem_union.mp hmemT with hO | hG
    · exact Finset.disjoint_left.mp (disjoint_gadgetE_gadgetO t i) hmemE hO
    · exact Finset.disjoint_left.mp (disjoint_gadgetE_labelSetGamma t i) hmemE hG
  · intro heq
    have hmem : productColorFun F y x ∈ gadgetE t i :=
      heq ▸ productColorFun_mem_gadgetE hy' hv'E
    exact Finset.disjoint_right.mp (disjoint_gadgetE_gadgetO t i)
      (productColorFun_mem_gadgetO hy hvO) hmem
  · have hsame : x.1 = x'.1 ∧ x.2 ≠ x'.2 := by
      rcases lexProd_top_adj.mp hx with hadj | h
      · exact absurd hadj (hnotO hvO hv'O)
      · exact h
    rw [productColorFun_of_mem_regionO hy hvO, productColorFun_of_mem_regionO hy' hv'O]
    intro heq
    exact hsame.2 (Fin.ext (Nat.add_left_cancel (Fin.mk.inj (gadgetRho_inj.mp heq))))
  · rcases lexProd_top_adj.mp hx with hadj | ⟨heq, _⟩
    · exact absurd hadj (hOT _ hvO _ hv'T)
    · exact absurd (heq ▸ hvO) (Set.disjoint_right.mp (disjoint_regionO_regionT F i) hv'T)
  · intro heq
    have hmemE : productColorFun F y' x' ∈ gadgetE t i := productColorFun_mem_gadgetE hy' hv'E
    have hmemT : productColorFun F y' x' ∈ gadgetO t i ∪ labelSetGamma t := by
      rw [← heq, productColorFun_of_mem_regionT hy hvT]
      exact cliqueLabel_mem_gadgetO_union_labelSetGamma hy
    rcases Finset.mem_union.mp hmemT with hO | hG
    · exact Finset.disjoint_left.mp (disjoint_gadgetE_gadgetO t i) hmemE hO
    · exact Finset.disjoint_left.mp (disjoint_gadgetE_labelSetGamma t i) hmemE hG
  · rcases lexProd_top_adj.mp hx with hadj | ⟨heq, _⟩
    · exact absurd hadj.symm (hOT _ hv'O _ hvT)
    · exact absurd (heq.symm ▸ hv'O) (Set.disjoint_right.mp (disjoint_regionO_regionT F i) hvT)
  · rw [productColorFun_of_mem_regionT hy hvT, productColorFun_of_mem_regionT hy' hv'T]
    exact cliqueLabel_ne_of_ne hy hy' hne

/-- Cross-edge condition: adjacent pairs in `F[K_t]` and `H_t` receive distinct labels under
`productColorFun`. -/
theorem productColorFun_ne_of_adj {t : ℕ} {F : SimpleGraph (Fin (2 * t))}
    (hwalk : ∀ (u : Fin (2 * t)) (w : F.Walk u u), w.length ≠ 3 ∧ w.length ≠ 5)
    {x x' : Fin (2 * t) × Fin t} {y y' : GadgetVertex t}
    (hx : (F.lexProd (⊤ : SimpleGraph (Fin t))).Adj x x') (hy : (gadgetGraph t).Adj y y') :
    productColorFun F y x ≠ productColorFun F y' x' := by
  refine gadgetGraph_adj_cases
    (R := fun u v ↦ ∀ {z z' : Fin (2 * t) × Fin t},
      (F.lexProd (⊤ : SimpleGraph (Fin t))).Adj z z' →
      productColorFun F u z ≠ productColorFun F v z')
    (fun h _ _ hzz' ↦ (h hzz'.symm).symm) ?_ ?_ ?_ ?_ hy hx
  · intro u r hur z z' _
    rw [productColorFun_anchor]
    intro heq
    have hmem : r ∈ gadgetList t u := heq ▸ productColorFun_mem_gadgetList F u z
    exact (gadgetGraph_adj_anchor_right t u r).mp hur hmem
  · intro i b z z' hzz' heq
    rw [productColorFun_center] at heq
    by_cases hz' : z'.1 ∈ insert i (regionO F i)
    · rw [productColorFun_h_of_mem hz'] at heq
      exact liftLabel_ne_of_mem_labelSetGamma z.1 b.2 heq
    · rw [productColorFun_h_of_notMem hz'] at heq
      have hzi : z.1 = i := liftLabel_inj.mp heq
      rcases lexProd_top_adj.mp hzz' with hadj | ⟨hsame, _⟩
      · exact hz' (Set.mem_insert_of_mem i (mem_regionO_iff_adj.mpr (hzi ▸ hadj)))
      · exact hz' (Set.mem_insert_iff.mpr (Or.inl (hsame.symm.trans hzi)))
  · intro i b z z' hzz' heq
    have hnoti : productColorFun F (.z i b) z' ≠ liftLabel t i := by
      have hmem := productColorFun_mem_gadgetList F (.z i b) z'
      rw [gadgetList_z, Finset.mem_insert] at hmem
      rcases hmem with hb | hΛ
      · exact hb ▸ (liftLabel_ne_of_mem_labelSetGamma i b.2).symm
      · exact fun h ↦ liftLabel_notMem_labelSetLambdaCompl t i (h ▸ hΛ)
    have hz : z.1 ∈ insert i (regionO F i) := by
      by_contra hnot
      rw [productColorFun_h_of_notMem hnot] at heq
      exact hnoti heq.symm
    rw [productColorFun_h_of_mem hz] at heq
    have hz' : z'.1 ∈ regionE F i ∪ regionO F i := by
      rcases lexProd_top_adj.mp hzz' with hadj | ⟨hsame, _⟩
      · exact adj_mem_regionE_union_regionO hz hadj
      · exact hsame ▸ insert_self_regionO_subset F i hz
    have hmemΛ := productColorFun_mem_labelSetLambdaCompl_of_mem_regionE_union_regionO
      (z_mem_gadgetClique t i b) hz'
    exact notMem_labelSetLambdaCompl_of_mem_labelSetGamma i b.2 (heq ▸ hmemΛ)
  · intro i u v hu hv huv z z' hzz'
    exact productColorFun_ne_of_adj_clique hwalk i hu hv huv hzz'

/-- Proper `(3 * t + 2)`-coloring of `(F.lexProd (⊤ : SimpleGraph (Fin t))).tensorProd
(gadgetGraph t)` assuming `F` has no closed walk of length `3` or `5`. -/
@[expose]
noncomputable def productColoring {t : ℕ} (F : SimpleGraph (Fin (2 * t)))
    (hwalk : ∀ (u : Fin (2 * t)) (w : F.Walk u u), w.length ≠ 3 ∧ w.length ≠ 5) :
    ((F.lexProd (⊤ : SimpleGraph (Fin t))).tensorProd (gadgetGraph t)).Coloring
      (Fin (3 * t + 2)) :=
  SimpleGraph.Coloring.mk (fun p ↦ productColorFun F p.2 p.1) (by
    intro _ _ hadj
    exact productColorFun_ne_of_adj hwalk hadj.1 hadj.2)

/-- Evaluation of `productColoring`. -/
@[simp]
theorem productColoring_apply {t : ℕ} (F : SimpleGraph (Fin (2 * t)))
    (hwalk : ∀ (u : Fin (2 * t)) (w : F.Walk u u), w.length ≠ 3 ∧ w.length ≠ 5)
    (p : (Fin (2 * t) × Fin t) × GadgetVertex t) :
    productColoring F hwalk p = productColorFun F p.2 p.1 :=
  rfl

/-- Proper `(3 * t + 2)`-coloring of `(F.lexProd (⊤ : SimpleGraph (Fin t))).tensorProd
(gadgetGraph t)` assuming only that `F` has no closed walk of length `5`. -/
@[expose]
noncomputable def productColoring_of_no_walk_five {t : ℕ} (F : SimpleGraph (Fin (2 * t)))
    (h5 : ∀ (u : Fin (2 * t)) (w : F.Walk u u), w.length ≠ 5) :
    ((F.lexProd (⊤ : SimpleGraph (Fin t))).tensorProd (gadgetGraph t)).Coloring
      (Fin (3 * t + 2)) :=
  productColoring F (by exact fun u w ↦ ⟨no_walk_three_of_no_walk_five h5 u w, h5 u w⟩)

/-- Evaluation of `productColoring_of_no_walk_five`. -/
@[simp]
theorem productColoring_of_no_walk_five_apply {t : ℕ} (F : SimpleGraph (Fin (2 * t)))
    (h5 : ∀ (u : Fin (2 * t)) (w : F.Walk u u), w.length ≠ 5)
    (p : (Fin (2 * t) × Fin t) × GadgetVertex t) :
    productColoring_of_no_walk_five F h5 p = productColorFun F p.2 p.1 :=
  rfl

/-- `(F.lexProd (⊤ : SimpleGraph (Fin t))).tensorProd (gadgetGraph t)` is `(3 * t + 2)`-colorable
whenever `F` has no closed walk of length `3` or `5`. -/
theorem colorable_tensorProd_lexProd_top_gadgetGraph {t : ℕ} (F : SimpleGraph (Fin (2 * t)))
    (hwalk : ∀ (u : Fin (2 * t)) (w : F.Walk u u), w.length ≠ 3 ∧ w.length ≠ 5) :
    ((F.lexProd (⊤ : SimpleGraph (Fin t))).tensorProd (gadgetGraph t)).Colorable (3 * t + 2) :=
  ⟨productColoring F hwalk⟩

/-- `(F.lexProd (⊤ : SimpleGraph (Fin t))).tensorProd (gadgetGraph t)` is `(3 * t + 2)`-colorable
whenever `F` has no closed walk of length `5`. -/
theorem colorable_tensorProd_lexProd_top_gadgetGraph_of_no_walk_five {t : ℕ}
    (F : SimpleGraph (Fin (2 * t))) (h5 : ∀ (u : Fin (2 * t)) (w : F.Walk u u), w.length ≠ 5) :
    ((F.lexProd (⊤ : SimpleGraph (Fin t))).tensorProd (gadgetGraph t)).Colorable (3 * t + 2) :=
  ⟨productColoring_of_no_walk_five F h5⟩

/-- Chromatic-number upper bound `χ(F[K_t] × H_t) ≤ 3 * t + 2` when `F` has no closed walk of
length `3` or `5`. -/
theorem chromaticNumber_tensorProd_lexProd_top_gadgetGraph_le {t : ℕ}
    (F : SimpleGraph (Fin (2 * t)))
    (hwalk : ∀ (u : Fin (2 * t)) (w : F.Walk u u), w.length ≠ 3 ∧ w.length ≠ 5) :
    ((F.lexProd (⊤ : SimpleGraph (Fin t))).tensorProd (gadgetGraph t)).chromaticNumber ≤
      3 * t + 2 :=
  (colorable_tensorProd_lexProd_top_gadgetGraph F hwalk).chromaticNumber_le

/-- Chromatic-number upper bound `χ(F[K_t] × H_t) ≤ 3 * t + 2` when `F` has no closed walk of
length `5`. -/
theorem chromaticNumber_tensorProd_lexProd_top_gadgetGraph_le_of_no_walk_five {t : ℕ}
    (F : SimpleGraph (Fin (2 * t))) (h5 : ∀ (u : Fin (2 * t)) (w : F.Walk u u), w.length ≠ 5) :
    ((F.lexProd (⊤ : SimpleGraph (Fin t))).tensorProd (gadgetGraph t)).chromaticNumber ≤
      3 * t + 2 :=
  (colorable_tensorProd_lexProd_top_gadgetGraph_of_no_walk_five F h5).chromaticNumber_le

/-- Product coloring proposition: for every `F : SimpleGraph (Fin (2 * t))` with no closed walk of
length `3` or `5`, the categorical product `F[K_t] × H_t` is `(3 * t + 2)`-colorable and satisfies
`χ(F[K_t] × H_t) ≤ 3 * t + 2`. -/
theorem prop_product {t : ℕ} (F : SimpleGraph (Fin (2 * t)))
    (hwalk : ∀ (u : Fin (2 * t)) (w : F.Walk u u), w.length ≠ 3 ∧ w.length ≠ 5) :
    ((F.lexProd (⊤ : SimpleGraph (Fin t))).tensorProd (gadgetGraph t)).Colorable (3 * t + 2) ∧
      ((F.lexProd (⊤ : SimpleGraph (Fin t))).tensorProd (gadgetGraph t)).chromaticNumber ≤
        3 * t + 2 :=
  ⟨colorable_tensorProd_lexProd_top_gadgetGraph F hwalk,
   chromaticNumber_tensorProd_lexProd_top_gadgetGraph_le F hwalk⟩

/-- Variant of `prop_product` assuming only that `F` has no closed walk of length `5`. -/
theorem prop_product_of_no_walk_five {t : ℕ} (F : SimpleGraph (Fin (2 * t)))
    (h5 : ∀ (u : Fin (2 * t)) (w : F.Walk u u), w.length ≠ 5) :
    ((F.lexProd (⊤ : SimpleGraph (Fin t))).tensorProd (gadgetGraph t)).Colorable (3 * t + 2) ∧
      ((F.lexProd (⊤ : SimpleGraph (Fin t))).tensorProd (gadgetGraph t)).chromaticNumber ≤
        3 * t + 2 :=
  ⟨colorable_tensorProd_lexProd_top_gadgetGraph_of_no_walk_five F h5,
   chromaticNumber_tensorProd_lexProd_top_gadgetGraph_le_of_no_walk_five F h5⟩

end

/-! ### Boundary and non-vacuity checks on small graphs -/

public section

/-- In the edgeless graph on `Fin 2`, `regionO` is empty and `regionT` is `{1}`. -/
theorem regionO_bot_fin_two_eq_empty :
    regionO (⊥ : SimpleGraph (Fin 2)) 0 = ∅ := by
  ext v
  simp

/-- In `K_2`, `regionT` at `0` is empty while `regionO` is `{1}`. -/
theorem regionT_top_fin_two_eq_empty :
    regionT (⊤ : SimpleGraph (Fin 2)) 0 = ∅ := by
  ext v
  fin_cases v <;> simp [mem_regionT]

/-- On `cycleGraph 8` (`t = 4`, `p = 8`), `0` and `2` lie in `regionE`, `1` lies in `regionO`,
and `4` lies in `regionT`, and the product `(cycleGraph 8)[K_4] × H_4` is `14`-colorable. -/
theorem cycleGraph_eight_regions_and_product :
    (2 : Fin 8) ∈ regionE (SimpleGraph.cycleGraph 8) 0 ∧
    (1 : Fin 8) ∈ regionO (SimpleGraph.cycleGraph 8) 0 ∧
    (4 : Fin 8) ∈ regionT (SimpleGraph.cycleGraph 8) 0 ∧
    ((SimpleGraph.cycleGraph 8 |>.lexProd (⊤ : SimpleGraph (Fin 4))).tensorProd
      (gadgetGraph 4)).Colorable 14 := by
  have h1 : (1 : Fin 8) ∈ regionO (SimpleGraph.cycleGraph 8) 0 := by
    rw [mem_regionO_iff_adj]
    decide
  have h2 : (2 : Fin 8) ∈ regionE (SimpleGraph.cycleGraph 8) 0 := by
    refine Or.inr (SimpleGraph.edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, ?_⟩⟩)
    rw [SimpleGraph.mem_commonNeighbors]
    decide
  have h4 : (4 : Fin 8) ∈ regionT (SimpleGraph.cycleGraph 8) 0 := by
    rw [mem_regionT]
    refine ⟨?_, ?_⟩
    · rintro (h0 | h2')
      · rw [SimpleGraph.edist_eq_zero_iff] at h0
        exact absurd h0 (by decide)
      · obtain ⟨_, _, w, hw⟩ := SimpleGraph.edist_eq_two_iff.mp h2'
        rw [SimpleGraph.mem_commonNeighbors] at hw
        revert w hw
        decide
    · rw [mem_regionO_iff_adj]
      decide
  have hbip : (SimpleGraph.cycleGraph 8).IsBipartite :=
    SimpleGraph.IsBipartite.cycleGraph_of_even (by decide)
  have hwalk : ∀ (u : Fin 8) (w : (SimpleGraph.cycleGraph 8).Walk u u),
      w.length ≠ 3 ∧ w.length ≠ 5 :=
    ((rem_hypotheses_i (SimpleGraph.cycleGraph 8)).out 3 1).mp (Or.inl hbip)
  exact ⟨h2, h1, h4,
    colorable_tensorProd_lexProd_top_gadgetGraph (t := 4) (SimpleGraph.cycleGraph 8) hwalk⟩

end

end Papers.arxiv_2609_20690
