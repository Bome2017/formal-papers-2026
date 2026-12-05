module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. O. Ivanov, A. A. Tuzhilin, "Minimal Fillings of Finite Metric Spaces and Convex Polyhedra",
arXiv:2607.27211, https://arxiv.org/abs/2607.27211. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.WeightedGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Fillings and Generalized Fillings of Finite Metric Spaces (`arXiv:2607.27211`)

This module formalizes the foundational definitions and examples for fillings and generalized
fillings of finite metric (and pseudometric) spaces from Section 2 of
`T-poly-art-eng.tex` (`arXiv:2607.27211`):

1. **Edge weights, walk weights, and graph weights**: `SimpleGraph.edgeWalkWeight` and
   `SimpleGraph.graphWeight` for real-valued weight functions `ω : G.edgeSet → ℝ`.
2. **Path distance and induced pseudometric**: `SimpleGraph.pathDist`, attainment by simple
   paths on finite connected graphs (`SimpleGraph.exists_isPath_edgeWalkWeight_eq_pathDist`),
   compatibility with `SimpleGraph.weightedDist` (`SimpleGraph.pathDist_eq_weightedDist`),
   the induced pseudometric space (`SimpleGraph.pathPseudoMetricSpace`), and exact evaluation on
   trees for arbitrary real-valued weights (`SimpleGraph.IsTree.pathDist_eq_edgeWalkWeight`,
   `SimpleGraph.IsTree.pathDist_eq_sum_edges`).
3. **Fillings, generalized fillings, and minimal weights**: `SimpleGraph.IsGeneralizedFilling`,
   `SimpleGraph.IsFilling`, tree characterization (`SimpleGraph.IsTree.isGeneralizedFilling_iff`),
   metric-induced fillings (`SimpleGraph.metricInducedWeight`,
   `SimpleGraph.isFilling_metricInduced`), existence of fillings on any connected graph
   (`SimpleGraph.exists_isFilling_of_connected`), and minimal filling weights
   (`SimpleGraph.minimalParametricGeneralizedFillingWeight`,
   `SimpleGraph.minimalParametricFillingWeight`, `SimpleGraph.minimalFillingWeight`).

## Main declarations

- `edgeWalkWeight`, `graphWeight`,
  `edgeWalkWeight_eq_sum_of_isTrail`, `edgeWalkWeight_bypass_le`.
- `pathDist`, `finite_path_weight_set`,
  `exists_isPath_edgeWalkWeight_eq_pathDist`,
  `pathDist_le_edgeWalkWeight_of_isPath`, `pathDist_eq_weightedDist`,
  `pathPseudoMetricSpace`, `pathDist_eq_edgeWalkWeight_of_isTree`,
  `pathDist_eq_sum_edges_of_isTree`.
- `IsGeneralizedFilling`, `IsFilling`,
  `isGeneralizedFilling_iff_of_isTree`, `metricInducedWeight`,
  `isFilling_metricInduced`, `exists_isFilling_of_connected`,
  `minimalParametricGeneralizedFillingWeight`,
  `minimalParametricFillingWeight`, `minimalFillingWeight`,
  `minimalParametricGeneralizedFillingWeight_le_minimalParametricFillingWeight`.

## Source correspondence

Corresponds to `T-poly-art-eng.tex` (Section 2,
`subsection{Graphs, Metric Spaces and Fillings}` and
`subsection{Generalized Fillings, Multi-tours and Weight Formula}`, lines 131–164):
- Edge weights, route weights, graph weights (lines 134–138):
  `edgeWalkWeight`, `graphWeight`.
- Example 1 (lines 144–146): `pathDist`, `pathDist_nonneg`,
  `pathDist_triangle`, `pathPseudoMetricSpace`.
- Filling definition (line 148): `IsFilling`.
- Example 2 (`\label{example:net_fill}`, lines 150–152): `metricInducedWeight`,
  `isFilling_metricInduced`.
- Minimal filling and minimal parametric filling weights (line 154):
  `minimalParametricFillingWeight`, `minimalFillingWeight`.
- Generalized fillings and minimal parametric generalized filling weight (line 163):
  `IsGeneralizedFilling`, `minimalParametricGeneralizedFillingWeight`,
  `minimalParametricGeneralizedFillingWeight_le_minimalParametricFillingWeight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27211

open SimpleGraph

universe u

section EdgeAndGraphWeight

variable {V : Type*} {G : SimpleGraph V}

/-- Total edge weight of a walk `p : G.Walk u v` under an edge weight function
`ω : G.edgeSet → ℝ`. -/
def edgeWalkWeight (ω : G.edgeSet → ℝ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) hadj q => ω ⟨s(u, v), hadj⟩ + edgeWalkWeight ω q

@[simp, grind =]
lemma edgeWalkWeight_nil (ω : G.edgeSet → ℝ) (u : V) :
    edgeWalkWeight ω (.nil : G.Walk u u) = 0 := rfl

@[simp, grind =]
lemma edgeWalkWeight_cons (ω : G.edgeSet → ℝ) {u v z : V} (hadj : G.Adj u v)
    (q : G.Walk v z) :
    edgeWalkWeight ω (.cons hadj q) = ω ⟨s(u, v), hadj⟩ + edgeWalkWeight ω q := rfl

@[simp, grind =]
lemma edgeWalkWeight_append (ω : G.edgeSet → ℝ) {u v z : V} (p : G.Walk u v)
    (q : G.Walk v z) :
    edgeWalkWeight ω (p.append q) = edgeWalkWeight ω p + edgeWalkWeight ω q := by
  induction p with
  | nil => simp
  | cons hadj p ih => simp [ih, add_assoc]

@[simp, grind =]
lemma edgeWalkWeight_concat (ω : G.edgeSet → ℝ) {u v z : V} (p : G.Walk u v)
    (hadj : G.Adj v z) :
    edgeWalkWeight ω (p.concat hadj) = edgeWalkWeight ω p + ω ⟨s(v, z), hadj⟩ := by
  rw [Walk.concat_eq_append, edgeWalkWeight_append, edgeWalkWeight_cons, edgeWalkWeight_nil,
    add_zero]

@[simp]
lemma edgeWalkWeight_reverse (ω : G.edgeSet → ℝ) {u v : V} (p : G.Walk u v) :
    edgeWalkWeight ω p.reverse = edgeWalkWeight ω p := by
  induction p with
  | nil => simp
  | @cons a b _ hadj p ih =>
    have heq : (⟨s(b, a), hadj.symm⟩ : G.edgeSet) = ⟨s(a, b), hadj⟩ :=
      Subtype.ext Sym2.eq_swap
    rw [Walk.reverse_cons, edgeWalkWeight_append, ih, edgeWalkWeight_cons,
      edgeWalkWeight_nil, add_zero, edgeWalkWeight_cons, heq, add_comm]

/-- A walk has nonnegative edge-walk weight whenever all edge weights are nonnegative. -/
theorem edgeWalkWeight_nonneg {ω : G.edgeSet → ℝ} (hω : ∀ e : G.edgeSet, 0 ≤ ω e)
    {u v : V} (p : G.Walk u v) : 0 ≤ edgeWalkWeight ω p := by
  induction p with
  | nil => simp
  | cons hadj p ih => exact add_nonneg (hω ⟨s(_, _), hadj⟩) ih

private lemma edgeWalkWeight_dropUntil_le [DecidableEq V] {ω : G.edgeSet → ℝ}
    (hω : ∀ e : G.edgeSet, 0 ≤ ω e) {u v z : V} (p : G.Walk u v) (hz : z ∈ p.support) :
    edgeWalkWeight ω (p.dropUntil z hz) ≤ edgeWalkWeight ω p := by
  have hsplit := congrArg (edgeWalkWeight ω) (p.take_spec hz)
  rw [edgeWalkWeight_append] at hsplit
  linarith [edgeWalkWeight_nonneg hω (p.takeUntil z hz)]

/-- Removing cycles via `SimpleGraph.Walk.bypass` does not increase `edgeWalkWeight` under
nonnegative edge weights. -/
theorem edgeWalkWeight_bypass_le [DecidableEq V] {ω : G.edgeSet → ℝ}
    (hω : ∀ e : G.edgeSet, 0 ≤ ω e) {u v : V} (p : G.Walk u v) :
    edgeWalkWeight ω p.bypass ≤ edgeWalkWeight ω p := by
  induction p with
  | nil => simp [Walk.bypass]
  | cons hadj p ih =>
    simp only [Walk.bypass]
    split_ifs with hs
    · exact ((edgeWalkWeight_dropUntil_le hω p.bypass hs).trans ih).trans
        (le_add_of_nonneg_left (hω ⟨s(_, _), hadj⟩))
    · exact add_le_add_right ih _

private lemma edgeWalkWeight_eq_sum_of_isTrail_aux [DecidableEq V] [Fintype G.edgeSet]
    (ω : G.edgeSet → ℝ) {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    edgeWalkWeight ω p = ∑ e : G.edgeSet, if (e : Sym2 V) ∈ p.edges then ω e else 0 := by
  induction p with
  | nil =>
    simp only [edgeWalkWeight_nil, Walk.edges_nil, List.not_mem_nil, ↓reduceIte,
      Finset.sum_const_zero]
  | @cons a b z hadj q ih =>
    obtain ⟨hq, hnot⟩ := (Walk.isTrail_cons hadj q).mp hp
    let e₀ : G.edgeSet := ⟨s(a, b), hadj⟩
    have hsplit :
        (∑ e : G.edgeSet, if (e : Sym2 V) ∈ (Walk.cons hadj q).edges then ω e else 0) =
          (if (e₀ : Sym2 V) ∈ (Walk.cons hadj q).edges then ω e₀ else 0) +
            ∑ e ∈ Finset.univ.erase e₀,
              if (e : Sym2 V) ∈ (Walk.cons hadj q).edges then ω e else 0 :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀)).symm
    have hsplit_q :
        (∑ e : G.edgeSet, if (e : Sym2 V) ∈ q.edges then ω e else 0) =
          (if (e₀ : Sym2 V) ∈ q.edges then ω e₀ else 0) +
            ∑ e ∈ Finset.univ.erase e₀, if (e : Sym2 V) ∈ q.edges then ω e else 0 :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀)).symm
    have hhead : (if (e₀ : Sym2 V) ∈ (Walk.cons hadj q).edges then ω e₀ else 0) = ω e₀ := by
      simp [e₀]
    have hhead_q : (if (e₀ : Sym2 V) ∈ q.edges then ω e₀ else 0) = 0 := by
      simp [e₀, hnot]
    have htail :
        (∑ e ∈ Finset.univ.erase e₀,
            if (e : Sym2 V) ∈ (Walk.cons hadj q).edges then ω e else 0) =
          ∑ e ∈ Finset.univ.erase e₀, if (e : Sym2 V) ∈ q.edges then ω e else 0 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hne : (e : Sym2 V) ≠ s(a, b) := fun hval ↦
        (Finset.mem_erase.mp he).1 (Subtype.ext hval)
      simp [hne]
    rw [edgeWalkWeight_cons, ih hq, hsplit, hhead, htail, hsplit_q, hhead_q, zero_add]

/-- On a trail `p`, `edgeWalkWeight ω p` equals the sum of `ω e` over the edges of `p`. -/
theorem edgeWalkWeight_eq_sum_of_isTrail [Fintype G.edgeSet] (ω : G.edgeSet → ℝ) {u v : V}
    {p : G.Walk u v} [∀ e : G.edgeSet, Decidable ((e : Sym2 V) ∈ p.edges)]
    (hp : p.IsTrail) :
    edgeWalkWeight ω p = ∑ e : G.edgeSet, if (e : Sym2 V) ∈ p.edges then ω e else 0 := by
  classical
  rw [edgeWalkWeight_eq_sum_of_isTrail_aux ω hp]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> rfl

/-- The total weight of a finite graph `G` under an edge weight function `ω : G.edgeSet → ℝ`. -/
noncomputable def graphWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ω : G.edgeSet → ℝ) : ℝ := by
  classical
  exact ∑ e : G.edgeSet, ω e

theorem graphWeight_def {V : Type*} [Fintype V] (G : SimpleGraph V) [inst : Fintype G.edgeSet]
    (ω : G.edgeSet → ℝ) :
    graphWeight G ω = ∑ e : G.edgeSet, ω e := by
  classical
  dsimp only [graphWeight]
  exact congrArg (fun s ↦ ∑ e ∈ s, ω e)
    (congrArg (@Finset.univ G.edgeSet) (Subsingleton.elim _ inst))

@[simp]
theorem graphWeight_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ω₁ ω₂ : G.edgeSet → ℝ) :
    graphWeight G (ω₁ + ω₂) = graphWeight G ω₁ + graphWeight G ω₂ := by
  classical
  simp only [graphWeight_def, Pi.add_apply, Finset.sum_add_distrib]

@[simp]
theorem graphWeight_smul {V : Type*} [Fintype V] (G : SimpleGraph V) (c : ℝ)
    (ω : G.edgeSet → ℝ) :
    graphWeight G (c • ω) = c * graphWeight G ω := by
  classical
  simp only [graphWeight_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- A finite graph with nonnegative edge weights has nonnegative graph weight. -/
theorem graphWeight_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    {ω : G.edgeSet → ℝ} (hω : ∀ e : G.edgeSet, 0 ≤ ω e) :
    0 ≤ graphWeight G ω := by
  classical
  rw [graphWeight_def]
  exact Finset.sum_nonneg fun e _ ↦ hω e

end EdgeAndGraphWeight

section PathDist

variable {V : Type*}

/-- Path distance between `u` and `v` in `G` under edge weights `ω : G.edgeSet → ℝ`, defined as
the infimum of `edgeWalkWeight ω p` over all simple paths `p : G.Walk u v`. -/
noncomputable def pathDist (G : SimpleGraph V) (ω : G.edgeSet → ℝ) (u v : V) : ℝ :=
  sInf {r : ℝ | ∃ p : G.Walk u v, p.IsPath ∧ edgeWalkWeight ω p = r}

theorem pathDist_def (G : SimpleGraph V) (ω : G.edgeSet → ℝ) (u v : V) :
    pathDist G ω u v = sInf {r : ℝ | ∃ p : G.Walk u v, p.IsPath ∧ edgeWalkWeight ω p = r} :=
  rfl

@[simp, grind =]
theorem pathDist_self (G : SimpleGraph V) (ω : G.edgeSet → ℝ) (u : V) :
    pathDist G ω u u = 0 := by
  have hset : {r : ℝ | ∃ p : G.Walk u u, p.IsPath ∧ edgeWalkWeight ω p = r} = {0} := by
    ext r
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hnil : p = .nil := Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp hp)
      subst hnil
      simp
    · rintro rfl
      exact ⟨.nil, Walk.IsPath.nil, rfl⟩
  rw [pathDist_def, hset, csInf_singleton]

/-- Path distance is symmetric for any edge weight function `ω : G.edgeSet → ℝ`. -/
theorem pathDist_symm (G : SimpleGraph V) (ω : G.edgeSet → ℝ) (u v : V) :
    pathDist G ω u v = pathDist G ω v u := by
  rw [pathDist_def, pathDist_def]
  congr 1
  ext r
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p.reverse, hp.reverse, h ▸ edgeWalkWeight_reverse ω p⟩,
    fun ⟨p, hp, h⟩ ↦ ⟨p.reverse, hp.reverse, h ▸ edgeWalkWeight_reverse ω p⟩⟩

/-- On a finite vertex type, the set of weights of simple paths between `u` and `v` is finite. -/
theorem finite_path_weight_set [Finite V] (G : SimpleGraph V) (ω : G.edgeSet → ℝ) (u v : V) :
    {r : ℝ | ∃ p : G.Walk u v, p.IsPath ∧ edgeWalkWeight ω p = r}.Finite := by
  classical
  cases nonempty_fintype V
  have hset : {r : ℝ | ∃ p : G.Walk u v, p.IsPath ∧ edgeWalkWeight ω p = r} =
      Set.range (fun p : G.Path u v ↦ edgeWalkWeight ω p.1) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
    exact ⟨fun ⟨p, hp, hr⟩ ↦ ⟨p, hp, hr⟩, fun ⟨p, hp, hr⟩ ↦ ⟨p, hp, hr⟩⟩
  rw [hset]
  exact Set.finite_range _

/-- On a finite graph, `pathDist G ω u v` is at most the weight of any simple path `u ↝ v`. -/
theorem pathDist_le_edgeWalkWeight_of_isPath [Finite V] {G : SimpleGraph V}
    (ω : G.edgeSet → ℝ) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    pathDist G ω u v ≤ edgeWalkWeight ω p := by
  rw [pathDist_def]
  exact csInf_le (finite_path_weight_set G ω u v).bddBelow ⟨p, hp, rfl⟩

/-- On a finite connected graph, `pathDist G ω u v` is attained by some simple path `u ↝ v`. -/
theorem exists_isPath_edgeWalkWeight_eq_pathDist [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (ω : G.edgeSet → ℝ) (u v : V) :
    ∃ p : G.Walk u v, p.IsPath ∧ edgeWalkWeight ω p = pathDist G ω u v := by
  obtain ⟨p₀, hp₀⟩ := (hG u v).exists_isPath
  have hne : {r : ℝ | ∃ p : G.Walk u v, p.IsPath ∧ edgeWalkWeight ω p = r}.Nonempty :=
    ⟨edgeWalkWeight ω p₀, p₀, hp₀, rfl⟩
  exact hne.csInf_mem (finite_path_weight_set G ω u v)

private lemma edgeWalkWeight_eq_walk_weight {G : SimpleGraph V} {ω : G.edgeSet → ℝ}
    {w : V → V → ℝ} (hw : ∀ ⦃x y : V⦄ (h : G.Adj x y), w x y = ω ⟨s(x, y), h⟩)
    {u v : V} (p : G.Walk u v) :
    edgeWalkWeight ω p = p.weight w := by
  induction p with
  | nil => simp
  | cons hadj q ih => simp [hw hadj, ih]

/-- Under nonnegative edge weights, `pathDist G ω` agrees with `SimpleGraph.weightedDist w`
for any vertex-pair weight function `w` extending `ω` on edges. -/
theorem pathDist_eq_weightedDist {G : SimpleGraph V} {ω : G.edgeSet → ℝ}
    (hω : ∀ e : G.edgeSet, 0 ≤ ω e) {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄ (h : G.Adj x y), w x y = ω ⟨s(x, y), h⟩) (u v : V) :
    pathDist G ω u v = G.weightedDist w u v := by
  classical
  have hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y := fun x y h ↦ by
    rw [hw h]
    exact hω ⟨s(x, y), h⟩
  by_cases hreach : G.Reachable u v
  · obtain ⟨p₀, hp₀⟩ := hreach.exists_isPath
    have hne_path : {r : ℝ | ∃ p : G.Walk u v, p.IsPath ∧ edgeWalkWeight ω p = r}.Nonempty :=
      ⟨edgeWalkWeight ω p₀, p₀, hp₀, rfl⟩
    have hbdd_path :
        BddBelow {r : ℝ | ∃ p : G.Walk u v, p.IsPath ∧ edgeWalkWeight ω p = r} :=
      ⟨0, by rintro _ ⟨p, _, rfl⟩; exact edgeWalkWeight_nonneg hω p⟩
    refine le_antisymm ?_ ?_
    · rw [pathDist_def, weightedDist_def]
      refine le_csInf ⟨p₀.weight w, p₀, rfl⟩ ?_
      rintro _ ⟨q, rfl⟩
      have hle : edgeWalkWeight ω q.bypass ≤ q.weight w := by
        rw [← edgeWalkWeight_eq_walk_weight hw q]
        exact edgeWalkWeight_bypass_le hω q
      exact (csInf_le hbdd_path ⟨q.bypass, q.bypass_isPath, rfl⟩).trans hle
    · rw [pathDist_def]
      refine le_csInf hne_path ?_
      rintro _ ⟨p, _, rfl⟩
      rw [edgeWalkWeight_eq_walk_weight hw p]
      exact weightedDist_le_weight hw_nonneg p
  · have h1 : {r : ℝ | ∃ p : G.Walk u v, p.IsPath ∧ edgeWalkWeight ω p = r} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, _, _⟩
      exact hreach ⟨p⟩
    have h2 : {r : ℝ | ∃ p : G.Walk u v, p.weight w = r} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, _⟩
      exact hreach ⟨p⟩
    rw [pathDist_def, weightedDist_def, h1, h2]

/-- Path distance is nonnegative whenever all edge weights are nonnegative. -/
theorem pathDist_nonneg {G : SimpleGraph V} {ω : G.edgeSet → ℝ}
    (hω : ∀ e : G.edgeSet, 0 ≤ ω e) (u v : V) :
    0 ≤ pathDist G ω u v := by
  rw [pathDist_def]
  exact Real.sInf_nonneg fun _ ⟨p, _, hp⟩ ↦ hp ▸ edgeWalkWeight_nonneg hω p

/-- Triangle inequality for `pathDist` on a connected graph with nonnegative edge weights. -/
theorem pathDist_triangle {G : SimpleGraph V} (hG : G.Connected) {ω : G.edgeSet → ℝ}
    (hω : ∀ e : G.edgeSet, 0 ≤ ω e) (u v z : V) :
    pathDist G ω u z ≤ pathDist G ω u v + pathDist G ω v z := by
  classical
  let w : V → V → ℝ := fun x y ↦ if h : G.Adj x y then ω ⟨s(x, y), h⟩ else 0
  have hw : ∀ ⦃x y : V⦄ (h : G.Adj x y), w x y = ω ⟨s(x, y), h⟩ := fun x y h ↦ by
    simp [w, h]
  have hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y := fun x y h ↦ by
    rw [hw h]
    exact hω ⟨s(x, y), h⟩
  rw [pathDist_eq_weightedDist hω hw u z, pathDist_eq_weightedDist hω hw u v,
    pathDist_eq_weightedDist hω hw v z]
  exact weightedDist_triangle hG hw_nonneg u v z

/-- The pseudometric space structure on the vertex set `V` of a finite connected graph `G`
induced by a nonnegative edge weight function `ω : G.edgeSet → ℝ`. -/
@[instance_reducible]
noncomputable def pathPseudoMetricSpace (G : SimpleGraph V) (hG : G.Connected)
    (ω : G.edgeSet → ℝ) (hω : ∀ e : G.edgeSet, 0 ≤ ω e) : PseudoMetricSpace V where
  dist := pathDist G ω
  dist_self := pathDist_self G ω
  dist_comm := pathDist_symm G ω
  dist_triangle := pathDist_triangle hG hω

@[simp]
theorem pathPseudoMetricSpace_dist (G : SimpleGraph V) (hG : G.Connected)
    (ω : G.edgeSet → ℝ) (hω : ∀ e : G.edgeSet, 0 ≤ ω e) (u v : V) :
    @Dist.dist V (pathPseudoMetricSpace G hG ω hω).toDist u v = pathDist G ω u v :=
  rfl

/-- In a tree `G`, the path distance between `u` and `v` for an arbitrary (possibly negative)
edge weight function `ω` equals the edge-walk weight of the unique path `hT.uniquePath u v`. -/
theorem pathDist_eq_edgeWalkWeight_of_isTree {G : SimpleGraph V} (hT : G.IsTree)
    (ω : G.edgeSet → ℝ) (u v : V) :
    pathDist G ω u v = edgeWalkWeight ω (hT.uniquePath u v) := by
  have hset : {r : ℝ | ∃ p : G.Walk u v, p.IsPath ∧ edgeWalkWeight ω p = r} =
      {edgeWalkWeight ω (hT.uniquePath u v)} := by
    ext r
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hT.uniquePath_eq_of_isPath hp]
      rfl
    · rintro rfl
      exact ⟨hT.uniquePath u v, hT.uniquePath_isPath u v, rfl⟩
  rw [pathDist_def, hset, csInf_singleton]

/-- In a tree `G` with finitely many edges, the path distance between `u` and `v` for an
arbitrary edge weight function `ω` equals the sum of `ω e` over edges of `hT.uniquePath u v`. -/
theorem pathDist_eq_sum_edges_of_isTree {G : SimpleGraph V} (hT : G.IsTree) [Fintype G.edgeSet]
    (ω : G.edgeSet → ℝ) (u v : V)
    [∀ e : G.edgeSet, Decidable ((e : Sym2 V) ∈ (hT.uniquePath u v).edges)] :
    pathDist G ω u v =
      ∑ e : G.edgeSet, if (e : Sym2 V) ∈ (hT.uniquePath u v).edges then ω e else 0 := by
  rw [pathDist_eq_edgeWalkWeight_of_isTree hT ω u v]
  exact edgeWalkWeight_eq_sum_of_isTrail ω (hT.uniquePath_isPath u v).isTrail

end PathDist

section Fillings

/-- A connected graph `G` with vertex embedding `ι : M ↪ V` and arbitrary real edge
weights `ω : G.edgeSet → ℝ` is a *generalized filling* of `M` if `dist m₁ m₂ ≤
pathDist G ω (ι m₁) (ι m₂)` for all `m₁, m₂ : M`. -/
def IsGeneralizedFilling {M V : Type*} [PseudoMetricSpace M]
    (G : SimpleGraph V) (ι : M ↪ V) (ω : G.edgeSet → ℝ) : Prop :=
  G.Connected ∧ ∀ m₁ m₂ : M, Dist.dist m₁ m₂ ≤ pathDist G ω (ι m₁) (ι m₂)

theorem isGeneralizedFilling_def {M V : Type*} [PseudoMetricSpace M]
    (G : SimpleGraph V) (ι : M ↪ V) (ω : G.edgeSet → ℝ) :
    IsGeneralizedFilling G ι ω =
      (G.Connected ∧ ∀ m₁ m₂ : M, Dist.dist m₁ m₂ ≤ pathDist G ω (ι m₁) (ι m₂)) :=
  rfl

@[simp, grind =]
theorem isGeneralizedFilling_iff {M V : Type*} [PseudoMetricSpace M]
    (G : SimpleGraph V) (ι : M ↪ V) (ω : G.edgeSet → ℝ) :
    IsGeneralizedFilling G ι ω ↔
      G.Connected ∧ ∀ m₁ m₂ : M, Dist.dist m₁ m₂ ≤ pathDist G ω (ι m₁) (ι m₂) :=
  Iff.rfl

theorem IsGeneralizedFilling.connected {M V : Type*} [PseudoMetricSpace M]
    {G : SimpleGraph V} {ι : M ↪ V} {ω : G.edgeSet → ℝ}
    (h : IsGeneralizedFilling G ι ω) : G.Connected :=
  h.1

theorem IsGeneralizedFilling.le_pathDist {M V : Type*} [PseudoMetricSpace M]
    {G : SimpleGraph V} {ι : M ↪ V} {ω : G.edgeSet → ℝ}
    (h : IsGeneralizedFilling G ι ω) (m₁ m₂ : M) :
    Dist.dist m₁ m₂ ≤ pathDist G ω (ι m₁) (ι m₂) :=
  h.2 m₁ m₂

/-- A connected graph `G` with vertex embedding `ι : M ↪ V` and nonnegative edge weights
`ω : G.edgeSet → ℝ` is a *filling* of `M` if `dist m₁ m₂ ≤ pathDist G ω (ι m₁) (ι m₂)` for
all `m₁, m₂ : M`. -/
def IsFilling {M V : Type*} [PseudoMetricSpace M]
    (G : SimpleGraph V) (ι : M ↪ V) (ω : G.edgeSet → ℝ) : Prop :=
  IsGeneralizedFilling G ι ω ∧ ∀ e : G.edgeSet, 0 ≤ ω e

theorem isFilling_def {M V : Type*} [PseudoMetricSpace M]
    (G : SimpleGraph V) (ι : M ↪ V) (ω : G.edgeSet → ℝ) :
    IsFilling G ι ω = (IsGeneralizedFilling G ι ω ∧ ∀ e : G.edgeSet, 0 ≤ ω e) :=
  rfl

@[simp, grind =]
theorem isFilling_iff {M V : Type*} [PseudoMetricSpace M]
    (G : SimpleGraph V) (ι : M ↪ V) (ω : G.edgeSet → ℝ) :
    IsFilling G ι ω ↔ IsGeneralizedFilling G ι ω ∧ ∀ e : G.edgeSet, 0 ≤ ω e :=
  Iff.rfl

theorem IsFilling.to_isGeneralizedFilling {M V : Type*} [PseudoMetricSpace M]
    {G : SimpleGraph V} {ι : M ↪ V} {ω : G.edgeSet → ℝ}
    (h : IsFilling G ι ω) : IsGeneralizedFilling G ι ω :=
  h.1

theorem IsFilling.nonneg {M V : Type*} [PseudoMetricSpace M]
    {G : SimpleGraph V} {ι : M ↪ V} {ω : G.edgeSet → ℝ}
    (h : IsFilling G ι ω) (e : G.edgeSet) : 0 ≤ ω e :=
  h.2 e

/-- A tree `G` with edge weights `ω` is a generalized filling of `M` via `ι` if and only if the
weight of `hT.uniquePath (ι m₁) (ι m₂)` is at least the distance between `m₁` and `m₂` for all
`m₁, m₂ : M`. -/
theorem isGeneralizedFilling_iff_of_isTree {M V : Type*} [PseudoMetricSpace M]
    {G : SimpleGraph V} (hT : G.IsTree) (ι : M ↪ V) (ω : G.edgeSet → ℝ) :
    IsGeneralizedFilling G ι ω ↔
      ∀ m₁ m₂ : M, Dist.dist m₁ m₂ ≤ edgeWalkWeight ω (hT.uniquePath (ι m₁) (ι m₂)) := by
  rw [isGeneralizedFilling_iff]
  simp only [pathDist_eq_edgeWalkWeight_of_isTree hT, hT.connected, true_and]

/-- The edge weight function induced on a graph `G` by a map `f : V → X` into a pseudometric
space `X`, assigning `dist (f u) (f v)` to each edge `s(u, v)`. -/
def metricInducedWeight {X V : Type*} [PseudoMetricSpace X] {G : SimpleGraph V}
    (f : V → X) (e : G.edgeSet) : ℝ :=
  Sym2.lift ⟨fun u v ↦ Dist.dist (f u) (f v), fun _ _ ↦ _root_.dist_comm _ _⟩ e.1

@[simp, grind =]
lemma metricInducedWeight_apply {X V : Type*} [PseudoMetricSpace X] {G : SimpleGraph V}
    (f : V → X) {u v : V} (hadj : G.Adj u v) :
    metricInducedWeight f ⟨s(u, v), hadj⟩ = Dist.dist (f u) (f v) :=
  rfl

/-- The metric-induced edge weight is nonnegative on every edge. -/
theorem metricInducedWeight_nonneg {X V : Type*} [PseudoMetricSpace X] {G : SimpleGraph V}
    (f : V → X) (e : G.edgeSet) : 0 ≤ metricInducedWeight f e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v => exact dist_nonneg

private lemma dist_le_edgeWalkWeight_metricInduced {X V : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph V} (f : V → X) {u v : V} (p : G.Walk u v) :
    Dist.dist (f u) (f v) ≤ edgeWalkWeight (metricInducedWeight f) p := by
  induction p with
  | nil => simp
  | @cons a b z hadj q ih =>
    calc Dist.dist (f a) (f z)
        ≤ Dist.dist (f a) (f b) + Dist.dist (f b) (f z) := dist_triangle _ _ _
      _ ≤ metricInducedWeight f ⟨s(a, b), hadj⟩ + edgeWalkWeight (metricInducedWeight f) q := by
        rw [metricInducedWeight_apply]
        exact add_le_add_right ih _
      _ = edgeWalkWeight (metricInducedWeight f) (.cons hadj q) := rfl

/-- Any finite connected graph `G` on `V` equipped with a map `f : V → X` into a pseudometric
space `X` that is distance-preserving on `ι(M)` becomes a filling of `M` under
`metricInducedWeight f`. -/
theorem isFilling_metricInduced {X V M : Type*} [PseudoMetricSpace X] [PseudoMetricSpace M]
    [Finite V] {G : SimpleGraph V} (hG : G.Connected) (f : V → X) (ι : M ↪ V)
    (hf : ∀ m₁ m₂ : M, Dist.dist m₁ m₂ = Dist.dist (f (ι m₁)) (f (ι m₂))) :
    IsFilling G ι (metricInducedWeight f) := by
  refine ⟨⟨hG, fun m₁ m₂ ↦ ?_⟩, metricInducedWeight_nonneg f⟩
  obtain ⟨p, _, hp_eq⟩ :=
    exists_isPath_edgeWalkWeight_eq_pathDist hG (metricInducedWeight f) (ι m₁) (ι m₂)
  rw [hf m₁ m₂, ← hp_eq]
  exact dist_le_edgeWalkWeight_metricInduced f p

private lemma edgeWalkWeight_const {V : Type*} {G : SimpleGraph V} (c : ℝ) {u v : V}
    (p : G.Walk u v) :
    edgeWalkWeight (fun _ ↦ c) p = (p.length : ℝ) * c := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    rw [edgeWalkWeight_cons, ih, Walk.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- Every finite connected graph `G` with an embedding `ι : M ↪ V` admits a filling of `M` (in
particular, using a sufficiently large constant nonnegative edge weight). -/
theorem exists_isFilling_of_connected {M V : Type*} [PseudoMetricSpace M] [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (ι : M ↪ V) :
    ∃ ω : G.edgeSet → ℝ, IsFilling G ι ω := by
  have hfinM : Finite M := Finite.of_injective ι ι.injective
  cases nonempty_fintype M
  let C : ℝ := ∑ m₁ : M, ∑ m₂ : M, Dist.dist m₁ m₂
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun m₁ _ ↦ Finset.sum_nonneg fun m₂ _ ↦ dist_nonneg
  refine ⟨fun _ ↦ C, ⟨hG, fun m₁ m₂ ↦ ?_⟩, fun _ ↦ hC_nonneg⟩
  by_cases hm : m₁ = m₂
  · subst hm
    simp
  · have hne : ι m₁ ≠ ι m₂ := ι.injective.ne hm
    obtain ⟨p, _, hp_eq⟩ :=
      exists_isPath_edgeWalkWeight_eq_pathDist hG (fun _ : G.edgeSet ↦ C) (ι m₁) (ι m₂)
    have hlen_pos : 1 ≤ p.length := by
      by_contra hlt
      have hlen0 : p.length = 0 := by omega
      exact hne (Walk.eq_of_length_eq_zero hlen0)
    have hle_C : Dist.dist m₁ m₂ ≤ C := by
      have h1 : Dist.dist m₁ m₂ ≤ ∑ m₂' : M, Dist.dist m₁ m₂' :=
        Finset.single_le_sum (f := fun m₂' ↦ Dist.dist m₁ m₂') (fun m₂' _ ↦ dist_nonneg)
          (Finset.mem_univ m₂)
      have h2 : (∑ m₂' : M, Dist.dist m₁ m₂') ≤ C :=
        Finset.single_le_sum (f := fun m₁' ↦ ∑ m₂' : M, Dist.dist m₁' m₂')
          (fun m₁' _ ↦ Finset.sum_nonneg fun m₂' _ ↦ dist_nonneg) (Finset.mem_univ m₁)
      exact h1.trans h2
    have hC_le_p : C ≤ (p.length : ℝ) * C := by
      have h1 : (1 : ℝ) ≤ p.length := by exact_mod_cast hlen_pos
      simpa using mul_le_mul_of_nonneg_right h1 hC_nonneg
    rw [← hp_eq, edgeWalkWeight_const]
    exact hle_C.trans hC_le_p

/-- Every finite connected graph `G` with an embedding `ι : M ↪ V` admits a generalized filling of
`M`. -/
theorem exists_isGeneralizedFilling_of_connected {M V : Type*} [PseudoMetricSpace M] [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (ι : M ↪ V) :
    ∃ ω : G.edgeSet → ℝ, IsGeneralizedFilling G ι ω :=
  let ⟨ω, hω⟩ := exists_isFilling_of_connected hG ι
  ⟨ω, hω.to_isGeneralizedFilling⟩

/-- The weight of the minimal parametric generalized filling of `M` of type `(G, ι)`. -/
noncomputable def minimalParametricGeneralizedFillingWeight (M : Type*) [PseudoMetricSpace M]
    {V : Type*} [Fintype V] (G : SimpleGraph V) (ι : M ↪ V) : ℝ :=
  sInf {r : ℝ | ∃ ω : G.edgeSet → ℝ, IsGeneralizedFilling G ι ω ∧ graphWeight G ω = r}

theorem minimalParametricGeneralizedFillingWeight_def (M : Type*) [PseudoMetricSpace M]
    {V : Type*} [Fintype V] (G : SimpleGraph V) (ι : M ↪ V) :
    minimalParametricGeneralizedFillingWeight M G ι =
      sInf {r : ℝ | ∃ ω : G.edgeSet → ℝ, IsGeneralizedFilling G ι ω ∧ graphWeight G ω = r} :=
  rfl

/-- The weight of the minimal parametric filling of `M` of type `(G, ι)`. -/
noncomputable def minimalParametricFillingWeight (M : Type*) [PseudoMetricSpace M]
    {V : Type*} [Fintype V] (G : SimpleGraph V) (ι : M ↪ V) : ℝ :=
  sInf {r : ℝ | ∃ ω : G.edgeSet → ℝ, IsFilling G ι ω ∧ graphWeight G ω = r}

theorem minimalParametricFillingWeight_def (M : Type*) [PseudoMetricSpace M]
    {V : Type*} [Fintype V] (G : SimpleGraph V) (ι : M ↪ V) :
    minimalParametricFillingWeight M G ι =
      sInf {r : ℝ | ∃ ω : G.edgeSet → ℝ, IsFilling G ι ω ∧ graphWeight G ω = r} :=
  rfl

/-- The weight of a minimal filling of a pseudometric space `M`, taking the infimum over all
fillings `(V, G, ι, ω)` with `V : Type u` finite. -/
noncomputable def minimalFillingWeight (M : Type u) [PseudoMetricSpace M] : ℝ :=
  sInf {r : ℝ | ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V) (ι : M ↪ V)
    (ω : G.edgeSet → ℝ), IsFilling G ι ω ∧ graphWeight G ω = r}

theorem minimalFillingWeight_def (M : Type u) [PseudoMetricSpace M] :
    minimalFillingWeight M =
      sInf {r : ℝ | ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V) (ι : M ↪ V)
        (ω : G.edgeSet → ℝ), IsFilling G ι ω ∧ graphWeight G ω = r} :=
  rfl

/-- The minimal parametric generalized filling weight is at most the minimal parametric filling
weight whenever the generalized filling weights are bounded below and `G` is connected. -/
theorem minimalParametricGeneralizedFillingWeight_le_minimalParametricFillingWeight
    {M V : Type*} [PseudoMetricSpace M] [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (ι : M ↪ V)
    (hbdd : BddBelow {r : ℝ | ∃ ω : G.edgeSet → ℝ,
      IsGeneralizedFilling G ι ω ∧ graphWeight G ω = r}) :
    minimalParametricGeneralizedFillingWeight M G ι ≤ minimalParametricFillingWeight M G ι := by
  rw [minimalParametricGeneralizedFillingWeight_def, minimalParametricFillingWeight_def]
  obtain ⟨ω₀, hω₀⟩ := exists_isFilling_of_connected hG ι
  refine csInf_le_csInf hbdd ⟨graphWeight G ω₀, ω₀, hω₀, rfl⟩ ?_
  rintro r ⟨ω, hω, rfl⟩
  exact ⟨ω, hω.to_isGeneralizedFilling, rfl⟩

/-- Any filling of `M` of type `(G, ι)` gives an upper bound on the minimal parametric filling
weight. -/
theorem minimalParametricFillingWeight_le {M V : Type*} [PseudoMetricSpace M] [Fintype V]
    {G : SimpleGraph V} {ι : M ↪ V} {ω : G.edgeSet → ℝ} (hω : IsFilling G ι ω) :
    minimalParametricFillingWeight M G ι ≤ graphWeight G ω := by
  rw [minimalParametricFillingWeight_def]
  have hbdd : BddBelow {r : ℝ | ∃ ω' : G.edgeSet → ℝ,
      IsFilling G ι ω' ∧ graphWeight G ω' = r} :=
    ⟨0, fun _ ⟨ω', hω', hr⟩ ↦ hr ▸ graphWeight_nonneg G hω'.nonneg⟩
  exact csInf_le hbdd ⟨ω, hω, rfl⟩

/-- Any generalized filling of `M` of type `(G, ι)` gives an upper bound on the minimal parametric
generalized filling weight when the generalized filling weights are bounded below. -/
theorem minimalParametricGeneralizedFillingWeight_le {M V : Type*} [PseudoMetricSpace M]
    [Fintype V] {G : SimpleGraph V} {ι : M ↪ V} {ω : G.edgeSet → ℝ}
    (hω : IsGeneralizedFilling G ι ω)
    (hbdd : BddBelow {r : ℝ | ∃ ω' : G.edgeSet → ℝ,
      IsGeneralizedFilling G ι ω' ∧ graphWeight G ω' = r}) :
    minimalParametricGeneralizedFillingWeight M G ι ≤ graphWeight G ω := by
  rw [minimalParametricGeneralizedFillingWeight_def]
  exact csInf_le hbdd ⟨ω, hω, rfl⟩

/-- The minimal parametric filling weight is nonnegative. -/
theorem minimalParametricFillingWeight_nonneg (M : Type*) [PseudoMetricSpace M]
    {V : Type*} [Fintype V] (G : SimpleGraph V) (ι : M ↪ V) :
    0 ≤ minimalParametricFillingWeight M G ι := by
  rw [minimalParametricFillingWeight_def]
  exact Real.sInf_nonneg fun _ ⟨ω, hω, hr⟩ ↦ hr ▸ graphWeight_nonneg G hω.nonneg

/-- The minimal filling weight of any pseudometric space `M` is nonnegative. -/
theorem minimalFillingWeight_nonneg (M : Type u) [PseudoMetricSpace M] :
    0 ≤ minimalFillingWeight M := by
  rw [minimalFillingWeight_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, G, _, ω, hω, hr⟩ ↦ hr ▸ graphWeight_nonneg G hω.nonneg

/-- The minimal filling weight is at most the minimal parametric filling weight for any
connected finite graph `G` with `V : Type u` and `ι : M ↪ V`. -/
theorem minimalFillingWeight_le_minimalParametricFillingWeight
    {M V : Type u} [PseudoMetricSpace M] [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (ι : M ↪ V) :
    minimalFillingWeight M ≤ minimalParametricFillingWeight M G ι := by
  rw [minimalFillingWeight_def, minimalParametricFillingWeight_def]
  obtain ⟨ω₀, hω₀⟩ := exists_isFilling_of_connected hG ι
  have hbdd : BddBelow {r : ℝ | ∃ (V' : Type u) (_ : Fintype V') (G' : SimpleGraph V')
      (ι' : M ↪ V') (ω' : G'.edgeSet → ℝ), IsFilling G' ι' ω' ∧ graphWeight G' ω' = r} :=
    ⟨0, fun _ ⟨_, _, G', _, ω', hω', hr⟩ ↦ hr ▸ graphWeight_nonneg G' hω'.nonneg⟩
  refine csInf_le_csInf hbdd ⟨graphWeight G ω₀, ω₀, hω₀, rfl⟩ ?_
  rintro r ⟨ω, hω, rfl⟩
  exact ⟨V, inferInstance, G, ι, ω, hω, rfl⟩

end Fillings

end Papers.arxiv_2607_27211
