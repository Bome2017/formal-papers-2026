module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Bergmann, Christof Külske, and
Niklas Schubert, "Dynamical Gibbs-non-Gibbs transitions for finite-alphabet models on trees",
arXiv:2608.14802 (v1), https://arxiv.org/abs/2608.14802v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Papers.arxiv_2608_14802.BoundaryLawRecursion

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Spatially Homogeneous Tree-Indexed Markov Chains on Regular Trees

Outer vertex boundaries, finite connected subtrees, leaf-addition geometry on `(d + 1)`-regular
trees, and the Kolmogorov projective limit construction of the infinite-volume spatially
homogeneous tree-indexed Markov chain `μ^l` specified by a positive symmetric transfer operator `Q`
and a normalized boundary-law fixed point `l = f(l)` under standard Lean axioms
(`arXiv:2608.14802v1`).

## Main declarations

- **Tree outer boundary, connected finite subtrees, and leaf-addition geometry**:
  `outerBoundary`, `closureFinset`, `edgesMeeting`, `IsConnectedFinset`,
  `isConnectedFinset_ballFinset`, `mem_of_mem_uniquePath_of_isConnectedFinset`,
  `isConnectedFinset_insert_of_mem_outerBoundary`, `existsUnique_adj_mem_of_mem_outerBoundary`,
  `card_neighborFinset_erase_of_mem_outerBoundary`,
  `disjoint_neighborFinset_erase_closureFinset`.
- **Infinite-volume tree-indexed Markov chain `μ^l`**:
  `connMarkovWeight`, `connMarkovPartition`, `sum_connMarkovWeight_insert_outerBoundary`,
  `connMarkovClosedMeasure`, `map_connMarkovClosedMeasure_of_subset`, `treeMarkovMarginal`,
  `isProjectiveMeasureFamily_treeMarkovMarginal`, `treeMarkovMeasure`,
  `treeMarkovMeasure_cylinder_closureFinset`, `treeMarkovMeasure_real_cylinder_closureFinset`.

## Source correspondence

Corresponds to `arXiv:2608.14802v1`:
`\label{eq: Finite-volume marginals time-independent GM}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_14802

open Finset MeasureTheory Set SimpleGraph
open scoped ENNReal

/-! ### 1. Tree Boundary, Connected Finite Subtrees, and Leaf-Addition Geometry -/

section TreeBoundary

variable {V : Type*}

/-- Outer vertex boundary `∂Λ = {y ∉ Λ | ∃ x ∈ Λ, G.Adj x y}` of a finite vertex set `Λ`. -/
noncomputable def outerBoundary (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V) : Finset V :=
  by classical exact (Λ.biUnion fun x ↦ G.neighborFinset x) \ Λ

@[simp, grind =]
theorem mem_outerBoundary_iff {G : SimpleGraph V} [G.LocallyFinite] {Λ : Finset V} {y : V} :
    y ∈ outerBoundary G Λ ↔ y ∉ Λ ∧ ∃ x ∈ Λ, G.Adj x y := by
  classical change y ∈ (Λ.biUnion fun x ↦ G.neighborFinset x) \ Λ ↔ _; simp [and_comm]
theorem disjoint_outerBoundary (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V) :
    Disjoint Λ (outerBoundary G Λ) :=
  Finset.disjoint_right.mpr fun _ hy ↦ (mem_outerBoundary_iff.mp hy).1

/-- Closure `Λ̄ = Λ ∪ ∂Λ` of a finite vertex set `Λ`. -/
noncomputable def closureFinset (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V) : Finset V :=
  by classical exact Λ ∪ outerBoundary G Λ

@[simp, grind =]
theorem mem_closureFinset_iff {G : SimpleGraph V} [G.LocallyFinite] {Λ : Finset V} {y : V} :
    y ∈ closureFinset G Λ ↔ y ∈ Λ ∨ y ∈ outerBoundary G Λ := by classical exact Finset.mem_union
theorem mem_closureFinset_iff_mem_or_adj {G : SimpleGraph V} [G.LocallyFinite] {Λ : Finset V}
    {y : V} : y ∈ closureFinset G Λ ↔ y ∈ Λ ∨ ∃ x ∈ Λ, G.Adj x y := by
  rw [mem_closureFinset_iff, mem_outerBoundary_iff]; by_cases hy : y ∈ Λ <;> simp [hy]
theorem subset_closureFinset (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V) :
    Λ ⊆ closureFinset G Λ := fun _ hy ↦ mem_closureFinset_iff.mpr (Or.inl hy)
theorem outerBoundary_subset_closureFinset (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V) :
    outerBoundary G Λ ⊆ closureFinset G Λ := fun _ hy ↦ mem_closureFinset_iff.mpr (Or.inr hy)
theorem closureFinset_mono {G : SimpleGraph V} [G.LocallyFinite] {Λ₁ Λ₂ : Finset V}
    (h : Λ₁ ⊆ Λ₂) : closureFinset G Λ₁ ⊆ closureFinset G Λ₂ := fun _ hy ↦
  mem_closureFinset_iff_mem_or_adj.mpr <|
    (mem_closureFinset_iff_mem_or_adj.mp hy).imp (fun h1 ↦ h h1) fun ⟨x, hx, hadj⟩ ↦ ⟨x, h hx, hadj⟩

/-- Finite set of undirected edges `{x, y}` of `G` with `{x, y} ∩ Λ ≠ ∅`. -/
noncomputable def edgesMeeting (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V) :
    Finset (Sym2 V) := by
  classical exact Λ.biUnion fun x ↦ (G.neighborFinset x).image fun y ↦ s(x, y)

@[simp]
theorem mk_mem_edgesMeeting_iff {G : SimpleGraph V} [G.LocallyFinite] {Λ : Finset V} {u v : V} :
    s(u, v) ∈ edgesMeeting G Λ ↔ G.Adj u v ∧ (u ∈ Λ ∨ v ∈ Λ) := by
  classical
  change s(u, v) ∈ Λ.biUnion (fun x ↦ (G.neighborFinset x).image fun y ↦ s(x, y)) ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_image, G.mem_neighborFinset, Sym2.eq, Sym2.rel_iff',
    Prod.mk.injEq, Prod.swap_prod_mk]
  exact ⟨by rintro ⟨x, hx, y, hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact ⟨hadj, Or.inl hx⟩
            · exact ⟨hadj.symm, Or.inr hx⟩,
    by rintro ⟨hadj, hu | hv⟩
       · exact ⟨u, hu, v, hadj, Or.inl ⟨rfl, rfl⟩⟩
       · exact ⟨v, hv, u, hadj.symm, Or.inr ⟨rfl, rfl⟩⟩⟩

theorem mem_closureFinset_of_mem_edgesMeeting {G : SimpleGraph V} [G.LocallyFinite] {Λ : Finset V}
    {e : Sym2 V} (he : e ∈ edgesMeeting G Λ) : ∀ v ∈ e, v ∈ closureFinset G Λ := by
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨hadj, hx | hy⟩ := mk_mem_edgesMeeting_iff.mp he <;> intro v hv <;>
      rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact subset_closureFinset G Λ hx
    · exact mem_closureFinset_iff_mem_or_adj.mpr (Or.inr ⟨x, hx, hadj⟩)
    · exact mem_closureFinset_iff_mem_or_adj.mpr (Or.inr ⟨y, hy, hadj.symm⟩)
    · exact subset_closureFinset G Λ hy

/-- Predicate that a finite vertex set `Λ` is nonempty and induces a connected subgraph of `G`. -/
def IsConnectedFinset (G : SimpleGraph V) (Λ : Finset V) : Prop :=
  Λ.Nonempty ∧ (G.induce (Λ : Set V)).Connected
@[simp] theorem isConnectedFinset_iff {G : SimpleGraph V} {Λ : Finset V} :
    IsConnectedFinset G Λ ↔ Λ.Nonempty ∧ (G.induce (Λ : Set V)).Connected := Iff.rfl

/-- Every closed root ball `hTree.ballFinset o n` in a locally finite tree is nonempty and
connected. -/
theorem isConnectedFinset_ballFinset {G : SimpleGraph V} [G.LocallyFinite] (hTree : G.IsTree)
    (o : V) (n : ℕ) : IsConnectedFinset G (hTree.ballFinset o n) := by
  have ho : o ∈ hTree.ballFinset o n := by simp
  have : Nonempty (hTree.ballFinset o n : Set V) := ⟨⟨o, ho⟩⟩
  refine ⟨⟨o, ho⟩, Connected.mk fun u v ↦ ?_⟩
  have hreach : ∀ w : (hTree.ballFinset o n : Set V),
      (G.induce (hTree.ballFinset o n : Set V)).Reachable ⟨o, ho⟩ w := fun ⟨w, hw⟩ ↦ by
    have hw' : G.vertexLength o w ≤ n := (hTree.mem_ballFinset_iff).mp hw
    exact ⟨(hTree.uniquePath o w).induce (hTree.ballFinset o n : Set V) fun z hz ↦
      Finset.mem_coe.mpr <| (hTree.mem_ballFinset_iff).mpr <|
        (hTree.vertexLength_le_of_isAncestor hz).trans hw'⟩
  exact (hreach u).symm.trans (hreach v)

/-- On a tree `G`, `IsConnectedFinset G Λ` implies geodesic convexity: the unique path between any
two vertices of `Λ` stays inside `Λ`. -/
theorem mem_of_mem_uniquePath_of_isConnectedFinset {G : SimpleGraph V} (hTree : G.IsTree)
    {Λ : Finset V} (hΛ : IsConnectedFinset G Λ) {u v : V} (hu : u ∈ Λ) (hv : v ∈ Λ)
    {w : V} (hw : w ∈ (hTree.uniquePath u v).support) : w ∈ Λ := by
  obtain ⟨p, hp⟩ := hΛ.2.exists_isPath ⟨u, hu⟩ ⟨v, hv⟩
  let f : G.induce (Λ : Set V) ↪g G := Embedding.induce (Λ : Set V)
  have hmap_path : (p.map f.toHom).IsPath := hp.map f.injective
  have hw' : w ∈ (p.map f.toHom).support := (hTree.uniquePath_eq_of_isPath hmap_path).symm ▸ hw
  rw [Walk.support_map, List.mem_map] at hw'
  rcases hw' with ⟨z, _, rfl⟩; exact z.2

variable {G : SimpleGraph V} [G.LocallyFinite]

/-- Adding any outer-boundary vertex `z ∈ outerBoundary G Λ` to a connected finite set `Λ`
preserves `IsConnectedFinset`. -/
theorem isConnectedFinset_insert_of_mem_outerBoundary [DecidableEq V] {Λ : Finset V}
    (hΛ : IsConnectedFinset G Λ) {z : V} (hz : z ∈ outerBoundary G Λ) :
    IsConnectedFinset G (insert z Λ) := by
  obtain ⟨_, x₀, hx₀, hadj⟩ := mem_outerBoundary_iff.mp hz
  let S_ins : Set V := ((insert z Λ : Finset V) : Set V)
  have hx₀' : x₀ ∈ S_ins := Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx₀)
  have hsub : (Λ : Set V) ≤ S_ins := fun _ hy ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy)
  have : Nonempty S_ins := ⟨⟨x₀, hx₀'⟩⟩
  refine ⟨Finset.insert_nonempty z Λ, Connected.mk fun u v ↦ ?_⟩
  have hreach : ∀ w : S_ins, (G.induce S_ins).Reachable ⟨x₀, hx₀'⟩ w := fun ⟨w, hw⟩ ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hwΛ
    · exact Adj.reachable hadj
    · obtain ⟨p⟩ := hΛ.2.preconnected ⟨x₀, hx₀⟩ ⟨w, hwΛ⟩
      exact ⟨p.map (SimpleGraph.induceHomOfLE G hsub).toHom⟩
  exact (hreach u).symm.trans (hreach v)

/-- On a tree, every outer-boundary vertex `z ∈ outerBoundary G Λ` of a connected finite set `Λ`
has a unique neighbor `x₀ ∈ Λ`. -/
theorem existsUnique_adj_mem_of_mem_outerBoundary (hTree : G.IsTree) {Λ : Finset V}
    (hΛ : IsConnectedFinset G Λ) {z : V} (hz : z ∈ outerBoundary G Λ) :
    ∃! x₀, x₀ ∈ Λ ∧ G.Adj x₀ z := by
  obtain ⟨hz_not, x₀, hx₀, hadj₀⟩ := mem_outerBoundary_iff.mp hz
  refine ⟨x₀, ⟨hx₀, hadj₀⟩, fun x₁ ⟨hx₁, hadj₁⟩ ↦ ?_⟩
  by_contra hne
  let w : G.Walk x₁ x₀ := Walk.cons hadj₁ (Walk.cons hadj₀.symm Walk.nil)
  have hw_path : w.IsPath := by rw [Walk.isPath_def]; simp [w, hadj₁.ne, hadj₀.ne.symm, hne]
  have hz_supp : z ∈ (hTree.uniquePath x₁ x₀).support := by
    rw [← hTree.uniquePath_eq_of_isPath hw_path]; simp [w]
  exact hz_not (mem_of_mem_uniquePath_of_isConnectedFinset hTree hΛ hx₁ hx₀ hz_supp)

/-- On a `(d + 1)`-regular graph, removing any neighbor `x₀` of `z` from `G.neighborFinset z`
leaves exactly `d` neighbors. -/
theorem card_neighborFinset_erase_of_mem_outerBoundary {d : ℕ}
    (hReg : G.IsRegularOfDegree (d + 1)) [DecidableEq V] {z x₀ : V} (hadj : G.Adj x₀ z) :
    ((G.neighborFinset z).erase x₀).card = d := by
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset z x₀).mpr hadj.symm),
    G.card_neighborFinset_eq_degree, hReg z]
  omega

/-- On a tree, for a connected finite set `Λ`, `z ∈ outerBoundary G Λ`, and its unique neighbor
`x₀ ∈ Λ`, the remaining neighbors `(G.neighborFinset z).erase x₀` are disjoint from
`closureFinset G Λ`. -/
theorem disjoint_neighborFinset_erase_closureFinset (hTree : G.IsTree) [DecidableEq V]
    {Λ : Finset V} (hΛ : IsConnectedFinset G Λ) {z x₀ : V}
    (hz : z ∈ outerBoundary G Λ) (hx₀ : x₀ ∈ Λ) (hadj₀ : G.Adj x₀ z) :
    Disjoint ((G.neighborFinset z).erase x₀) (closureFinset G Λ) := by
  obtain ⟨u₀, _, huniq⟩ := existsUnique_adj_mem_of_mem_outerBoundary hTree hΛ hz
  have hu₀_eq : x₀ = u₀ := huniq x₀ ⟨hx₀, hadj₀⟩
  have hz_not : z ∉ Λ := (mem_outerBoundary_iff.mp hz).1
  rw [Finset.disjoint_left]
  intro w hw hcl
  obtain ⟨hw_ne, hadj_zw⟩ := Finset.mem_erase.mp hw
  rw [G.mem_neighborFinset] at hadj_zw
  rcases mem_closureFinset_iff.mp hcl with hwΛ | hw_bdry
  · exact hw_ne ((huniq w ⟨hwΛ, hadj_zw.symm⟩).trans hu₀_eq.symm)
  · obtain ⟨hw_not, y, hyΛ, hadj_yw⟩ := mem_outerBoundary_iff.mp hw_bdry
    let p : G.Walk x₀ y := hTree.uniquePath x₀ y
    have hp_sub : ∀ v ∈ p.support, v ∈ Λ :=
      fun v hv ↦ mem_of_mem_uniquePath_of_isConnectedFinset hTree hΛ hx₀ hyΛ hv
    have hp₁ : (p.concat hadj_yw).IsPath :=
      (hTree.uniquePath_isPath x₀ y).concat (fun h ↦ hw_not (hp_sub w h)) hadj_yw
    have hz_not_p₁ : z ∉ (p.concat hadj_yw).support := by
      rw [Walk.support_concat, List.mem_append, List.mem_singleton]
      rintro (hzp | rfl)
      · exact hz_not (hp_sub z hzp)
      · exact hadj_zw.ne rfl
    have hp₂ : ((p.concat hadj_yw).concat hadj_zw.symm).IsPath :=
      hp₁.concat hz_not_p₁ hadj_zw.symm
    have h1_path : hadj₀.toWalk.IsPath := by rw [Walk.isPath_def]; simp [hadj₀.ne]
    have hlen := congrArg Walk.length
      ((hTree.uniquePath_eq_of_isPath hp₂).trans (hTree.uniquePath_eq_of_isPath h1_path).symm)
    simp at hlen

private theorem outerBoundary_insert_of_mem_outerBoundary (hTree : G.IsTree) [DecidableEq V]
    {Λ : Finset V} (hΛ : IsConnectedFinset G Λ) {z x₀ : V}
    (hz : z ∈ outerBoundary G Λ) (hx₀ : x₀ ∈ Λ) (hadj₀ : G.Adj x₀ z) :
    outerBoundary G (insert z Λ) =
      (outerBoundary G Λ).erase z ∪ (G.neighborFinset z).erase x₀ := by
  have hdisj := disjoint_neighborFinset_erase_closureFinset hTree hΛ hz hx₀ hadj₀
  ext y
  simp only [mem_outerBoundary_iff, Finset.mem_insert, not_or, Finset.mem_union,
    Finset.mem_erase, G.mem_neighborFinset]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hyz, hyΛ⟩, x, rfl | hxΛ, hadj⟩
    · exact Or.inr ⟨fun hyx₀ ↦ hyΛ (hyx₀ ▸ hx₀), hadj⟩
    · exact Or.inl ⟨hyz, hyΛ, x, hxΛ, hadj⟩
  · rintro (⟨hyz, hyΛ, x, hxΛ, hadj⟩ | ⟨hyx₀, hadj⟩)
    · exact ⟨⟨hyz, hyΛ⟩, x, Or.inr hxΛ, hadj⟩
    · have hy_not_cl : y ∉ closureFinset G Λ := Finset.disjoint_left.mp hdisj
        (Finset.mem_erase.mpr ⟨hyx₀, (G.mem_neighborFinset z y).mpr hadj⟩)
      exact ⟨⟨hadj.ne.symm, fun h ↦ hy_not_cl (subset_closureFinset G Λ h)⟩, z, Or.inl rfl, hadj⟩

private theorem closureFinset_insert_of_mem_outerBoundary (hTree : G.IsTree) [DecidableEq V]
    {Λ : Finset V} (hΛ : IsConnectedFinset G Λ) {z x₀ : V}
    (hz : z ∈ outerBoundary G Λ) (hx₀ : x₀ ∈ Λ) (hadj₀ : G.Adj x₀ z) :
    closureFinset G (insert z Λ) = closureFinset G Λ ∪ (G.neighborFinset z).erase x₀ := by
  ext y
  rw [mem_closureFinset_iff, outerBoundary_insert_of_mem_outerBoundary hTree hΛ hz hx₀ hadj₀]
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase, mem_closureFinset_iff]
  by_cases hyz : y = z <;> simp [hyz, hz, or_assoc]

private theorem edgesMeeting_insert_of_mem_outerBoundary (hTree : G.IsTree) [DecidableEq V]
    {Λ : Finset V} (hΛ : IsConnectedFinset G Λ) {z x₀ : V}
    (hz : z ∈ outerBoundary G Λ) (hx₀ : x₀ ∈ Λ) (hadj₀ : G.Adj x₀ z) :
    edgesMeeting G (insert z Λ) =
      edgesMeeting G Λ ∪ ((G.neighborFinset z).erase x₀).image (fun w ↦ s(z, w)) ∧
    Disjoint (edgesMeeting G Λ) (((G.neighborFinset z).erase x₀).image (fun w ↦ s(z, w))) := by
  have hdisj_cl := disjoint_neighborFinset_erase_closureFinset hTree hΛ hz hx₀ hadj₀
  have hz_not : z ∉ Λ := (mem_outerBoundary_iff.mp hz).1
  refine ⟨?_, Finset.disjoint_right.mpr ?_⟩
  · ext e; induction e using Sym2.ind with | _ u v =>
    simp only [mk_mem_edgesMeeting_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_erase, G.mem_neighborFinset, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk]
    refine ⟨?_, ?_⟩
    · rintro ⟨hadj, (rfl | huΛ) | (rfl | hvΛ)⟩
      · by_cases hvx₀ : v = x₀
        · exact Or.inl ⟨hadj, Or.inr (hvx₀ ▸ hx₀)⟩
        · exact Or.inr ⟨v, ⟨hvx₀, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨hadj, Or.inl huΛ⟩
      · by_cases hux₀ : u = x₀
        · exact Or.inl ⟨hadj, Or.inl (hux₀ ▸ hx₀)⟩
        · exact Or.inr ⟨u, ⟨hux₀, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨hadj, Or.inr hvΛ⟩
    · rintro (⟨hadj, huΛ | hvΛ⟩ | ⟨w, ⟨_, hadj⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact ⟨hadj, Or.inl (Or.inr huΛ)⟩
      · exact ⟨hadj, Or.inr (Or.inr hvΛ)⟩
      · exact ⟨hadj, Or.inl (Or.inl rfl)⟩
      · exact ⟨hadj.symm, Or.inr (Or.inl rfl)⟩
  · intro e he_img he_old
    rcases Finset.mem_image.mp he_img with ⟨w, hw, rfl⟩
    exact (mk_mem_edgesMeeting_iff.mp he_old).2.elim hz_not
      fun hwΛ ↦ Finset.disjoint_left.mp hdisj_cl hw (subset_closureFinset G Λ hwΛ)

end TreeBoundary

/-! ### 2. Infinite-Volume Spatially Homogeneous Tree-Indexed Markov Chain `μ^l` -/

section TreeMarkovWeights

variable {V S : Type*}

/-- Unnormalized finite-volume tree-Markov weight on `closureFinset G Λ → S`:
`(∏_{e ∈ edgesMeeting G Λ} Q(ω_e)) * (∏_{z ∈ outerBoundary G Λ} l(ω_z))`. -/
noncomputable def connMarkovWeight (G : SimpleGraph V) [G.LocallyFinite] {Q : S → S → ℝ}
    (hQ : IsPosSymmetricTransfer Q) (l : S → ℝ) (Λ : Finset V) (ω : closureFinset G Λ → S) : ℝ :=
  (∏ e ∈ (edgesMeeting G Λ).attach, Sym2.lift ⟨Q, hQ.symm⟩
    (e.1.pmap (fun v hv ↦ ω ⟨v, hv⟩) (mem_closureFinset_of_mem_edgesMeeting e.2))) *
  (∏ z ∈ (outerBoundary G Λ).attach, l (ω ⟨z.1, outerBoundary_subset_closureFinset G Λ z.2⟩))
theorem connMarkovWeight_def (G : SimpleGraph V) [G.LocallyFinite] {Q : S → S → ℝ}
    (hQ : IsPosSymmetricTransfer Q) (l : S → ℝ) (Λ : Finset V) (ω : closureFinset G Λ → S) :
    connMarkovWeight G hQ l Λ ω =
      (∏ e ∈ (edgesMeeting G Λ).attach, Sym2.lift ⟨Q, hQ.symm⟩
        (e.1.pmap (fun v hv ↦ ω ⟨v, hv⟩) (mem_closureFinset_of_mem_edgesMeeting e.2))) *
      (∏ z ∈ (outerBoundary G Λ).attach,
        l (ω ⟨z.1, outerBoundary_subset_closureFinset G Λ z.2⟩)) := rfl

theorem connMarkovWeight_pos (G : SimpleGraph V) [G.LocallyFinite] {Q : S → S → ℝ}
    (hQ : IsPosSymmetricTransfer Q) {l : S → ℝ} (hl_pos : ∀ i, 0 < l i) (Λ : Finset V)
    (ω : closureFinset G Λ → S) : 0 < connMarkovWeight G hQ l Λ ω := by
  refine mul_pos (Finset.prod_pos fun ⟨e, _⟩ _ ↦ ?_) (Finset.prod_pos fun _ _ ↦ hl_pos _)
  induction e using Sym2.ind with | _ u v => exact hQ.pos _ _

/-- Finite-volume normalizing constant `Z_Λ = ∑ ω, connMarkovWeight G hQ l Λ ω`. -/
noncomputable def connMarkovPartition [Fintype S] (G : SimpleGraph V) [G.LocallyFinite]
    {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q) (l : S → ℝ) (Λ : Finset V) : ℝ := by
  classical exact ∑ ω : (closureFinset G Λ → S), connMarkovWeight G hQ l Λ ω

theorem connMarkovPartition_pos [Fintype S] [Nonempty S] (G : SimpleGraph V) [G.LocallyFinite]
    {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q) {l : S → ℝ} (hl_pos : ∀ i, 0 < l i)
    (Λ : Finset V) : 0 < connMarkovPartition G hQ l Λ := by
  classical
  exact Finset.sum_pos (fun ω _ ↦ connMarkovWeight_pos G hQ hl_pos Λ ω) Finset.univ_nonempty

private def finsetUnionPiEquiv {α β : Type*} [DecidableEq α] {A B C : Finset α}
    (hdisj : Disjoint A B) (hC : C = A ∪ B) : (C → β) ≃ (A → β) × (B → β) where
  toFun f := (fun x ↦ f ⟨x.1, hC ▸ Finset.mem_union_left B x.2⟩,
    fun x ↦ f ⟨x.1, hC ▸ Finset.mem_union_right A x.2⟩)
  invFun p x := if hx : x.1 ∈ A then p.1 ⟨x.1, hx⟩
    else p.2 ⟨x.1, (Finset.mem_union.mp (hC ▸ x.2)).resolve_left hx⟩
  left_inv f := by ext ⟨x, hx⟩; dsimp only; split_ifs <;> rfl
  right_inv := fun ⟨fA, fB⟩ ↦ Prod.ext (funext fun ⟨x, hxA⟩ ↦ by simp [hxA])
    (funext fun ⟨x, hxB⟩ ↦ by simp [Finset.disjoint_right.mp hdisj hxB])

/-- Leaf-addition marginal identity: adding one outer-boundary vertex `z ∈ outerBoundary G Λ` to a
connected finite subtree `Λ` on a `(d + 1)`-regular tree and summing `connMarkovWeight` over all
configurations extending `ω : closureFinset G Λ → S` multiplies `connMarkovWeight G hQ l Λ ω` by
`∑ k : S, (transferLinear Q l k) ^ d`. -/
theorem sum_connMarkovWeight_insert_outerBoundary [Fintype S] [DecidableEq S]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) [DecidableEq V] {Q : S → S → ℝ}
    (hQ : IsPosSymmetricTransfer Q) {l : S → ℝ} (hl_mem : l ∈ simplex S)
    (hl_fp : homRecursion Q d l = l) {Λ : Finset V} (hΛ : IsConnectedFinset G Λ)
    {z : V} (hz : z ∈ outerBoundary G Λ) (ω : closureFinset G Λ → S) :
    (∑ ω' : (closureFinset G (insert z Λ) → S) with
        Finset.restrict₂ (π := fun _ : V ↦ S)
          (closureFinset_mono (G := G) (Finset.subset_insert z Λ)) ω' = ω,
      connMarkovWeight G hQ l (insert z Λ) ω') =
      (∑ k : S, (transferLinear Q l k) ^ d) * connMarkovWeight G hQ l Λ ω := by
  let hEx := existsUnique_adj_mem_of_mem_outerBoundary hTree hΛ hz; let x₀ := Classical.choose hEx
  have hx₀ : x₀ ∈ Λ := (Classical.choose_spec hEx).1.1
  have hadj₀ : G.Adj x₀ z := (Classical.choose_spec hEx).1.2
  let Nz : Finset V := (G.neighborFinset z).erase x₀
  have hdisj := (disjoint_neighborFinset_erase_closureFinset hTree hΛ hz hx₀ hadj₀).symm
  have hcl_eq := closureFinset_insert_of_mem_outerBoundary hTree hΛ hz hx₀ hadj₀
  have hbdry_eq := outerBoundary_insert_of_mem_outerBoundary hTree hΛ hz hx₀ hadj₀
  have hbdry_disj : Disjoint ((outerBoundary G Λ).erase z) Nz :=
    hdisj.mono_left ((Finset.erase_subset z _).trans (outerBoundary_subset_closureFinset G Λ))
  obtain ⟨hedges_eq, hedges_disj⟩ := edgesMeeting_insert_of_mem_outerBoundary hTree hΛ hz hx₀ hadj₀
  have hz_cl : z ∈ closureFinset G Λ := outerBoundary_subset_closureFinset G Λ hz
  let eqv := finsetUnionPiEquiv (β := S) hdisj hcl_eq
  let proj := Finset.restrict₂ (π := fun _ : V ↦ S)
    (closureFinset_mono (G := G) (Finset.subset_insert z Λ))
  have heqv_left : ∀ (τ : Nz → S) (v : V) (hv : v ∈ closureFinset G Λ)
      (hv' : v ∈ closureFinset G (insert z Λ)), eqv.symm (ω, τ) ⟨v, hv'⟩ = ω ⟨v, hv⟩ :=
    fun _ _ hv _ ↦ by simp [eqv, finsetUnionPiEquiv, hv]
  have heqv_right : ∀ (τ : Nz → S) (w : V) (hw : w ∈ Nz)
      (hw' : w ∈ closureFinset G (insert z Λ)), eqv.symm (ω, τ) ⟨w, hw'⟩ = τ ⟨w, hw⟩ :=
    fun _ _ hw _ ↦ by simp [eqv, finsetUnionPiEquiv, Finset.disjoint_right.mp hdisj hw]
  have hfilter_eq : (Finset.univ.filter fun ω' ↦ proj ω' = ω) =
      Finset.univ.image fun τ : (Nz → S) ↦ eqv.symm (ω, τ) := by
    ext ω'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hproj ↦ ⟨(eqv ω').2, ?_⟩,
      fun ⟨τ, hτ⟩ ↦ hτ ▸ funext fun ⟨v, hv⟩ ↦ heqv_left τ v hv _⟩
    have h1 : (eqv ω').1 = ω := hproj
    exact (congrArg eqv.symm (Prod.ext h1.symm rfl : (ω, (eqv ω').2) = eqv ω')).trans
      (eqv.symm_apply_apply ω')
  rw [hfilter_eq, Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj (eqv.symm.injective h)).2]
  have hinj_edge : Set.InjOn (fun w : V ↦ s(z, w)) (Nz : Set V) := fun w₁ hw₁ w₂ _ heq ↦ by
    have hadj₁ : G.Adj z w₁ := (G.mem_neighborFinset z w₁).mp (Finset.mem_of_mem_erase hw₁)
    exact (Sym2.eq_iff.mp heq).elim (fun h ↦ h.2) fun h ↦ (hadj₁.ne h.2.symm).elim
  let E_Λ : ℝ := ∏ e ∈ (edgesMeeting G Λ).attach, Sym2.lift ⟨Q, hQ.symm⟩
    (e.1.pmap (fun v hv ↦ ω ⟨v, hv⟩) (mem_closureFinset_of_mem_edgesMeeting e.2))
  let B_Λ : ℝ := ∏ y ∈ ((outerBoundary G Λ).erase z).attach,
    l (ω ⟨y.1, outerBoundary_subset_closureFinset G Λ (Finset.mem_of_mem_erase y.2)⟩)
  have hweight : ∀ τ : (Nz → S), connMarkovWeight G hQ l (insert z Λ) (eqv.symm (ω, τ)) =
      E_Λ * B_Λ * (∏ w : Nz, (Q (ω ⟨z, hz_cl⟩) (τ w) * l (τ w))) := fun τ ↦ by
    let ω' := eqv.symm (ω, τ)
    let gEdge : Sym2 V → ℝ := fun e ↦ if he : e ∈ edgesMeeting G (insert z Λ) then
      Sym2.lift ⟨Q, hQ.symm⟩
        (e.pmap (fun v hv ↦ ω' ⟨v, hv⟩) (mem_closureFinset_of_mem_edgesMeeting he)) else 1
    let gBdry : V → ℝ := fun y ↦ if hy : y ∈ closureFinset G (insert z Λ) then l (ω' ⟨y, hy⟩) else 1
    have hedge_split : (∏ e ∈ (edgesMeeting G (insert z Λ)).attach, Sym2.lift ⟨Q, hQ.symm⟩
        (e.1.pmap (fun v hv ↦ ω' ⟨v, hv⟩) (mem_closureFinset_of_mem_edgesMeeting e.2))) =
        E_Λ * (∏ w : Nz, Q (ω ⟨z, hz_cl⟩) (τ w)) := by
      trans ∏ e ∈ edgesMeeting G (insert z Λ), gEdge e
      · rw [← Finset.prod_attach (s := edgesMeeting G (insert z Λ)) (f := gEdge)]
        exact Finset.prod_congr rfl fun e _ ↦ by simp [gEdge, e.2]
      · rw [hedges_eq, Finset.prod_union hedges_disj, Finset.prod_image hinj_edge]
        congr 1
        · rw [← Finset.prod_attach (s := edgesMeeting G Λ) (f := gEdge)]
          refine Finset.prod_congr rfl fun ⟨e, he⟩ _ ↦ ?_
          have he' : e ∈ edgesMeeting G (insert z Λ) := hedges_eq ▸ Finset.mem_union_left _ he
          simp only [gEdge, he', ↓reduceDIte]
          induction e using Sym2.ind with | _ u v =>
            have hu := mem_closureFinset_of_mem_edgesMeeting he u (Sym2.mem_mk_left u v)
            have hv := mem_closureFinset_of_mem_edgesMeeting he v (Sym2.mem_mk_right u v)
            simp only [Sym2.pmap_pair, Sym2.lift_mk]; dsimp only [ω']
            rw [heqv_left τ u hu, heqv_left τ v hv]
        · rw [← Finset.prod_coe_sort Nz]
          refine Finset.prod_congr rfl fun ⟨w, hw⟩ _ ↦ ?_
          have he' : s(z, w) ∈ edgesMeeting G (insert z Λ) :=
            hedges_eq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
          simp only [gEdge, he', ↓reduceDIte, Sym2.pmap_pair, Sym2.lift_mk]; dsimp only [ω']
          rw [heqv_left τ z hz_cl, heqv_right τ w hw]
    have hbdry_split : (∏ y ∈ (outerBoundary G (insert z Λ)).attach,
        l (ω' ⟨y.1, outerBoundary_subset_closureFinset G (insert z Λ) y.2⟩)) =
        B_Λ * (∏ w : Nz, l (τ w)) := by
      trans ∏ y ∈ outerBoundary G (insert z Λ), gBdry y
      · rw [← Finset.prod_attach (s := outerBoundary G (insert z Λ)) (f := gBdry)]
        exact Finset.prod_congr rfl fun y _ ↦ by
          simp [gBdry, outerBoundary_subset_closureFinset G (insert z Λ) y.2]
      · rw [hbdry_eq, Finset.prod_union hbdry_disj]
        congr 1
        · rw [← Finset.prod_attach (s := (outerBoundary G Λ).erase z) (f := gBdry)]
          refine Finset.prod_congr rfl fun ⟨y, hy⟩ _ ↦ ?_
          have hy_cl := outerBoundary_subset_closureFinset G Λ (Finset.mem_of_mem_erase hy)
          have hy_cl' : y ∈ closureFinset G (insert z Λ) := hcl_eq ▸ Finset.mem_union_left _ hy_cl
          simp only [gBdry, hy_cl', ↓reduceDIte]; dsimp only [ω']
          rw [heqv_left τ y hy_cl hy_cl']
        · rw [← Finset.prod_coe_sort Nz]
          refine Finset.prod_congr rfl fun ⟨w, hw⟩ _ ↦ ?_
          have hw_cl' : w ∈ closureFinset G (insert z Λ) := hcl_eq ▸ Finset.mem_union_right _ hw
          simp only [gBdry, hw_cl', ↓reduceDIte]; dsimp only [ω']
          rw [heqv_right τ w hw hw_cl']
    rw [connMarkovWeight_def, hedge_split, hbdry_split]
    calc
      (E_Λ * ∏ w : Nz, Q (ω ⟨z, hz_cl⟩) (τ w)) * (B_Λ * ∏ w : Nz, l (τ w)) =
          E_Λ * B_Λ * ((∏ w : Nz, Q (ω ⟨z, hz_cl⟩) (τ w)) * ∏ w : Nz, l (τ w)) := by ring
      _ = E_Λ * B_Λ * ∏ w : Nz, (Q (ω ⟨z, hz_cl⟩) (τ w) * l (τ w)) := by
          rw [Finset.prod_mul_distrib]
  simp_rw [hweight, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (_ : Nz) (s : S) ↦ Q (ω ⟨z, hz_cl⟩) s * l s)]
  have hcard : Fintype.card Nz = d :=
    (Fintype.card_coe Nz).trans (card_neighborFinset_erase_of_mem_outerBoundary hReg hadj₀)
  have hprod_Nz : (∏ _w : Nz, ∑ s : S, Q (ω ⟨z, hz_cl⟩) s * l s) =
      (∑ k : S, (transferLinear Q l k) ^ d) * l (ω ⟨z, hz_cl⟩) := by
    have hfp_z : homRecursion Q d l (ω ⟨z, hz_cl⟩) = l (ω ⟨z, hz_cl⟩) := congr_fun hl_fp _
    rw [homRecursion_apply, div_eq_iff (sum_transferLinear_pow_pos hQ.pos d hl_mem).ne'] at hfp_z
    simp only [Finset.prod_const, Finset.card_univ, hcard, ← transferLinear_apply]
    linarith
  have herase_bdry : l (ω ⟨z, hz_cl⟩) * B_Λ =
      ∏ y ∈ (outerBoundary G Λ).attach,
        l (ω ⟨y.1, outerBoundary_subset_closureFinset G Λ y.2⟩) := by
    let fB : V → ℝ := fun y ↦ if hy : y ∈ closureFinset G Λ then l (ω ⟨y, hy⟩) else 1
    have h1 : B_Λ = ∏ y ∈ (outerBoundary G Λ).erase z, fB y := by
      rw [← Finset.prod_attach (s := (outerBoundary G Λ).erase z) (f := fB)]
      exact Finset.prod_congr rfl fun y _ ↦ by
        simp [fB, outerBoundary_subset_closureFinset G Λ (Finset.mem_of_mem_erase y.2)]
    have h2 : (∏ y ∈ (outerBoundary G Λ).attach,
        l (ω ⟨y.1, outerBoundary_subset_closureFinset G Λ y.2⟩)) =
        ∏ y ∈ outerBoundary G Λ, fB y := by
      rw [← Finset.prod_attach (s := outerBoundary G Λ) (f := fB)]
      exact Finset.prod_congr rfl fun y _ ↦ by
        simp [fB, outerBoundary_subset_closureFinset G Λ y.2]
    rw [h1, h2, show l (ω ⟨z, hz_cl⟩) = fB z by simp [fB, hz_cl], Finset.mul_prod_erase _ _ hz]
  rw [hprod_Nz, connMarkovWeight_def]
  calc
    E_Λ * B_Λ * ((∑ k : S, (transferLinear Q l k) ^ d) * l (ω ⟨z, hz_cl⟩)) =
        (∑ k : S, (transferLinear Q l k) ^ d) * (E_Λ * (l (ω ⟨z, hz_cl⟩) * B_Λ)) := by ring
    _ = _ := by rw [herase_bdry]

end TreeMarkovWeights

section TreeMarkovProjectiveLimit

variable {V S : Type*} [Fintype S] [MeasurableSpace S]

/-- Finite-volume probability measure on `closureFinset G Λ → S` proportional to
`connMarkovWeight G hQ l Λ`. -/
noncomputable def connMarkovClosedMeasure (G : SimpleGraph V) [G.LocallyFinite]
    {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q) (l : S → ℝ)
    (Λ : Finset V) : Measure (closureFinset G Λ → S) :=
  Measure.sum fun ω : (closureFinset G Λ → S) ↦
    ENNReal.ofReal (connMarkovWeight G hQ l Λ ω / connMarkovPartition G hQ l Λ) • Measure.dirac ω

@[simp] theorem connMarkovClosedMeasure_singleton [DiscreteMeasurableSpace S]
    (G : SimpleGraph V) [G.LocallyFinite] {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    (l : S → ℝ) (Λ : Finset V) (ω : closureFinset G Λ → S) :
    connMarkovClosedMeasure G hQ l Λ {ω} =
      ENNReal.ofReal (connMarkovWeight G hQ l Λ ω / connMarkovPartition G hQ l Λ) := by
  classical
  rw [connMarkovClosedMeasure, Measure.sum_apply _ (measurableSet_singleton ω), tsum_fintype]
  simp [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton ω), Set.indicator_apply]

theorem isProbabilityMeasure_connMarkovClosedMeasure [Nonempty S] (G : SimpleGraph V)
    [G.LocallyFinite] {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    {l : S → ℝ} (hl_pos : ∀ i, 0 < l i) (Λ : Finset V) :
    IsProbabilityMeasure (connMarkovClosedMeasure G hQ l Λ) := by
  classical
  have hZ : 0 < connMarkovPartition G hQ l Λ := connMarkovPartition_pos G hQ hl_pos Λ
  refine ⟨?_⟩
  rw [connMarkovClosedMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one]
  have hZ_eq : connMarkovPartition G hQ l Λ =
      ∑ ω : (closureFinset G Λ → S), connMarkovWeight G hQ l Λ ω := rfl
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun ω _ ↦ div_nonneg (connMarkovWeight_pos G hQ hl_pos Λ ω).le hZ.le),
    ← Finset.sum_div, ← hZ_eq, div_self hZ.ne', ENNReal.ofReal_one]

private theorem exists_mem_outerBoundary_inter_of_ssubset {G : SimpleGraph V} [G.LocallyFinite]
    {Λ₁ Λ₂ : Finset V} (hΛ₁ : Λ₁.Nonempty) (hΛ₂ : IsConnectedFinset G Λ₂) (hssub : Λ₁ ⊂ Λ₂) :
    ∃ z ∈ outerBoundary G Λ₁, z ∈ Λ₂ := by
  classical
  obtain ⟨u, hu₁⟩ := hΛ₁; obtain ⟨v, hv₂, hv_not₁⟩ := Finset.exists_of_ssubset hssub
  obtain ⟨p⟩ := hΛ₂.2.preconnected ⟨u, hssub.subset hu₁⟩ ⟨v, hv₂⟩
  suffices ∀ {a b : (Λ₂ : Set V)} (_ : (G.induce (Λ₂ : Set V)).Walk a b),
      a.1 ∈ Λ₁ → b.1 ∉ Λ₁ → ∃ z ∈ outerBoundary G Λ₁, z ∈ Λ₂ from this p hu₁ hv_not₁
  intro a b q ha hb; induction q with
  | nil => exact (hb ha).elim
  | @cons x y _ hadj _ ih => exact if hy₁ : y.1 ∈ Λ₁ then ih hy₁ hb
      else ⟨y.1, mem_outerBoundary_iff.mpr ⟨hy₁, x.1, ha, hadj⟩, y.2⟩

private theorem map_connMarkovClosedMeasure_insert [DiscreteMeasurableSpace S]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) [DecidableEq V] {Q : S → S → ℝ}
    (hQ : IsPosSymmetricTransfer Q) {l : S → ℝ} (hl_mem : l ∈ simplex S)
    (hl_fp : homRecursion Q d l = l) {Λ : Finset V} (hΛ : IsConnectedFinset G Λ)
    {z : V} (hz : z ∈ outerBoundary G Λ) : (connMarkovClosedMeasure G hQ l (insert z Λ)).map
      (Finset.restrict₂ (π := fun _ : V ↦ S) (closureFinset_mono (Finset.subset_insert z Λ))) =
    connMarkovClosedMeasure G hQ l Λ := by
  classical
  have : Nonempty S := nonempty_of_mem_simplex hl_mem
  have hl_pos : ∀ i, 0 < l i := (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp).2
  let C_l : ℝ := ∑ k : S, (transferLinear Q l k) ^ d
  have hC_pos : 0 < C_l := sum_transferLinear_pow_pos hQ.pos d hl_mem
  let proj := Finset.restrict₂ (π := fun _ : V ↦ S)
    (closureFinset_mono (G := G) (Finset.subset_insert z Λ))
  have hproj_meas : Measurable proj := Finset.measurable_restrict₂ (X := fun _ : V ↦ S) _
  have hsum_ω : ∀ ω : (closureFinset G Λ → S),
      (∑ ω' : (closureFinset G (insert z Λ) → S) with proj ω' = ω,
        connMarkovWeight G hQ l (insert z Λ) ω') = C_l * connMarkovWeight G hQ l Λ ω :=
    sum_connMarkovWeight_insert_outerBoundary hTree hReg hQ hl_mem hl_fp hΛ hz
  have hZ_eq_Λ : connMarkovPartition G hQ l Λ =
      ∑ ω : (closureFinset G Λ → S), connMarkovWeight G hQ l Λ ω := by
    unfold connMarkovPartition; convert rfl
  have hZ_ins : connMarkovPartition G hQ l (insert z Λ) = C_l * connMarkovPartition G hQ l Λ := by
    have hZ_eq_ins : connMarkovPartition G hQ l (insert z Λ) =
        ∑ ω' : (closureFinset G (insert z Λ) → S), connMarkovWeight G hQ l (insert z Λ) ω' := by
      unfold connMarkovPartition; convert rfl
    rw [hZ_eq_ins, ← Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ ↦ Finset.mem_univ _)]
    simp_rw [hsum_ω, ← Finset.mul_sum, ← hZ_eq_Λ]
  have hZ_ins_pos : 0 < connMarkovPartition G hQ l (insert z Λ) :=
    hZ_ins ▸ mul_pos hC_pos (connMarkovPartition_pos G hQ hl_pos Λ)
  ext A _
  have hsingleton_sum : ∀ μ' : Measure (closureFinset G Λ → S),
      μ' A = ∑ ω ∈ Finset.univ.filter (· ∈ A), μ' {ω} := fun μ' ↦ by
    conv_lhs => rw [show A = ⋃ ω ∈ Finset.univ.filter (· ∈ A), ({ω} : Set _) by ext ω; simp]
    exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun ω _ ↦ measurableSet_singleton ω)
  rw [hsingleton_sum, hsingleton_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Measure.map_apply hproj_meas (measurableSet_singleton ω), connMarkovClosedMeasure_singleton,
    connMarkovClosedMeasure, Measure.sum_apply _ (hproj_meas (measurableSet_singleton ω)),
    tsum_fintype]
  have hterm : ∀ ω' : (closureFinset G (insert z Λ) → S),
      (ENNReal.ofReal (connMarkovWeight G hQ l (insert z Λ) ω' /
        connMarkovPartition G hQ l (insert z Λ)) • Measure.dirac ω') (proj ⁻¹' {ω}) =
      if proj ω' = ω then ENNReal.ofReal (connMarkovWeight G hQ l (insert z Λ) ω' /
        connMarkovPartition G hQ l (insert z Λ)) else 0 := fun ω' ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hproj_meas (measurableSet_singleton ω))]
    by_cases h : proj ω' = ω <;> simp [h]
  simp_rw [hterm, ← Finset.sum_filter,
    ← ENNReal.ofReal_sum_of_nonneg (fun ω' _ ↦
      div_nonneg (connMarkovWeight_pos G hQ hl_pos (insert z Λ) ω').le hZ_ins_pos.le),
    ← Finset.sum_div, hsum_ω ω, hZ_ins, mul_div_mul_left _ _ hC_pos.ne']

/-- Consistency of `connMarkovClosedMeasure` between any two finite connected nonempty vertex sets
`Λ₁ ⊆ Λ₂` on a `(d + 1)`-regular tree. -/
theorem map_connMarkovClosedMeasure_of_subset [DiscreteMeasurableSpace S]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    {l : S → ℝ} (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    {Λ₁ Λ₂ : Finset V} (hΛ₁ : IsConnectedFinset G Λ₁) (hΛ₂ : IsConnectedFinset G Λ₂)
    (hsub : Λ₁ ⊆ Λ₂) : (connMarkovClosedMeasure G hQ l Λ₂).map
      (Finset.restrict₂ (π := fun _ : V ↦ S) (closureFinset_mono hsub)) =
    connMarkovClosedMeasure G hQ l Λ₁ := by
  classical
  suffices ∀ (k : ℕ) (A : Finset V), IsConnectedFinset G A → (hA_sub : A ⊆ Λ₂) →
      (Λ₂ \ A).card = k → (connMarkovClosedMeasure G hQ l Λ₂).map
        (Finset.restrict₂ (π := fun _ : V ↦ S) (closureFinset_mono (G := G) hA_sub)) =
      connMarkovClosedMeasure G hQ l A from this (Λ₂ \ Λ₁).card Λ₁ hΛ₁ hsub rfl
  intro k; induction k with
  | zero =>
    intro A _ hA_sub hcard
    cases Finset.Subset.antisymm hA_sub
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))
    rw [show Finset.restrict₂ (π := fun _ : V ↦ S)
      (closureFinset_mono (G := G) (Finset.Subset.refl Λ₂)) = id by ext ω v; rfl, Measure.map_id]
  | succ k ih =>
    intro A hA hA_sub hcard
    obtain ⟨z, hz_bdry, hz₂⟩ := exists_mem_outerBoundary_inter_of_ssubset hA.1 hΛ₂
      (Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, fun hEq ↦ by simp [hEq] at hcard⟩)
    have h_sdiff : Λ₂ \ insert z A = (Λ₂ \ A).erase z := by
      ext y; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, and_left_comm]
    have hcard' : (Λ₂ \ insert z A).card = k := by
      rw [h_sdiff, Finset.card_erase_of_mem
        (Finset.mem_sdiff.mpr ⟨hz₂, (mem_outerBoundary_iff.mp hz_bdry).1⟩), hcard]; rfl
    rw [← map_connMarkovClosedMeasure_insert hTree hReg hQ hl_mem hl_fp hA hz_bdry,
      ← ih (insert z A) (isConnectedFinset_insert_of_mem_outerBoundary hA hz_bdry)
        (Finset.insert_subset hz₂ hA_sub) hcard',
      Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : V ↦ S) _)
        (Finset.measurable_restrict₂ (X := fun _ : V ↦ S) _)]; rfl

/-- Canonical finite-dimensional marginal of the tree-indexed Markov chain `μ^l` on `J`. -/
noncomputable def treeMarkovMarginal (G : SimpleGraph V) [G.LocallyFinite] (hTree : G.IsTree)
    {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q) (l : S → ℝ) (J : Finset V) : Measure (J → S) :=
  let o₀ : V := Classical.choice hTree.connected.nonempty
  let B : Finset V := hTree.ballFinset o₀ (J.sup (G.vertexLength o₀))
  (connMarkovClosedMeasure G hQ l B).map <| Finset.restrict₂ (π := fun _ : V ↦ S) fun _ hv ↦
    subset_closureFinset G B ((hTree.mem_ballFinset_iff).mpr (Finset.le_sup hv))

/-- Universal characterization of `treeMarkovMarginal` on any connected `Λ` with `J ⊆ Λ̄`. -/
theorem treeMarkovMarginal_eq_map_of_subset_closure [DiscreteMeasurableSpace S]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    {l : S → ℝ} (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    {Λ J : Finset V} (hΛ : IsConnectedFinset G Λ) (hJ : J ⊆ closureFinset G Λ) :
    treeMarkovMarginal G hTree hQ l J =
      (connMarkovClosedMeasure G hQ l Λ).map (Finset.restrict₂ (π := fun _ : V ↦ S) hJ) := by
  let o₀ : V := Classical.choice hTree.connected.nonempty
  let R₁ : ℕ := J.sup (G.vertexLength o₀); let R₂ : ℕ := Λ.sup (G.vertexLength o₀)
  let B₁ : Finset V := hTree.ballFinset o₀ R₁; let B : Finset V := hTree.ballFinset o₀ (max R₁ R₂)
  have hB₁_sub : B₁ ⊆ B := fun _ hv ↦
    (hTree.mem_ballFinset_iff).mpr (((hTree.mem_ballFinset_iff).mp hv).trans (le_max_left R₁ R₂))
  have hΛ_sub : Λ ⊆ B := fun _ hv ↦
    (hTree.mem_ballFinset_iff).mpr ((Finset.le_sup hv).trans (le_max_right R₁ R₂))
  have hJ₁ : J ⊆ closureFinset G B₁ := fun _ hv ↦
    subset_closureFinset G B₁ ((hTree.mem_ballFinset_iff).mpr (Finset.le_sup hv))
  have hB_conn := isConnectedFinset_ballFinset hTree o₀ (max R₁ R₂)
  have hc₁ := map_connMarkovClosedMeasure_of_subset hTree hReg hQ hl_mem hl_fp
    (isConnectedFinset_ballFinset hTree o₀ R₁) hB_conn hB₁_sub
  have hc₂ := map_connMarkovClosedMeasure_of_subset hTree hReg hQ hl_mem hl_fp hΛ hB_conn hΛ_sub
  change (connMarkovClosedMeasure G hQ l B₁).map (Finset.restrict₂ (π := fun _ : V ↦ S) hJ₁) = _
  rw [← hc₁, ← hc₂, Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : V ↦ S) _)
      (Finset.measurable_restrict₂ (X := fun _ : V ↦ S) _),
    Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : V ↦ S) _)
      (Finset.measurable_restrict₂ (X := fun _ : V ↦ S) _)]; rfl

theorem isProbabilityMeasure_treeMarkovMarginal (G : SimpleGraph V) [G.LocallyFinite]
    (hTree : G.IsTree) {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q) {l : S → ℝ}
    (hl_mem : l ∈ simplex S) {d : ℕ} (hl_fp : homRecursion Q d l = l) (J : Finset V) :
    IsProbabilityMeasure (treeMarkovMarginal G hTree hQ l J) := by
  have : Nonempty S := nonempty_of_mem_simplex hl_mem
  have hl_pos : ∀ i, 0 < l i := (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp).2
  exact (Measure.isProbabilityMeasure_map_iff
    (Finset.measurable_restrict₂ (X := fun _ : V ↦ S) _).aemeasurable).mpr
      (isProbabilityMeasure_connMarkovClosedMeasure G hQ hl_pos _)

/-- The finite-dimensional marginals `treeMarkovMarginal` form a Kolmogorov projective family. -/
theorem isProjectiveMeasureFamily_treeMarkovMarginal [DiscreteMeasurableSpace S]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    {l : S → ℝ} (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l) :
    IsProjectiveMeasureFamily (α := fun _ : V ↦ S) (treeMarkovMarginal G hTree hQ l) := by
  intro I J hJI
  let o₀ : V := Classical.choice hTree.connected.nonempty
  let B : Finset V := hTree.ballFinset o₀ (I.sup (G.vertexLength o₀))
  have hB : IsConnectedFinset G B := isConnectedFinset_ballFinset hTree o₀ _
  have hI : I ⊆ closureFinset G B := fun _ hv ↦
    subset_closureFinset G B ((hTree.mem_ballFinset_iff).mpr (Finset.le_sup hv))
  rw [treeMarkovMarginal_eq_map_of_subset_closure hTree hReg hQ hl_mem hl_fp hB (hJI.trans hI),
    treeMarkovMarginal_eq_map_of_subset_closure hTree hReg hQ hl_mem hl_fp hB hI,
    Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : V ↦ S) _)
      (Finset.measurable_restrict₂ (X := fun _ : V ↦ S) _)]; rfl

variable (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ} {Q : S → S → ℝ} {l : S → ℝ}

/-- Infinite-volume spatially homogeneous tree-indexed Markov chain `μ^l` on `V → S`. -/
noncomputable def treeMarkovMeasure [DiscreteMeasurableSpace S] (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) (hQ : IsPosSymmetricTransfer Q)
    (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l) : Measure (V → S) :=
  have : ∀ J : Finset V, IsProbabilityMeasure (treeMarkovMarginal G hTree hQ l J) :=
    isProbabilityMeasure_treeMarkovMarginal G hTree hQ hl_mem hl_fp
  MeasureTheory.projectiveLimitExtension (α := fun _ : V ↦ S) (treeMarkovMarginal G hTree hQ l)
    (isProjectiveMeasureFamily_treeMarkovMarginal hTree hReg hQ hl_mem hl_fp)

/-- Probability-measure instance for the infinite-volume tree-indexed Markov chain `μ^l`. -/
instance instIsProbabilityMeasureTreeMarkovMeasure [DiscreteMeasurableSpace S] (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) (hQ : IsPosSymmetricTransfer Q)
    (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l) :
    IsProbabilityMeasure (treeMarkovMeasure G hTree hReg hQ hl_mem hl_fp) := by
  have : ∀ J : Finset V, IsProbabilityMeasure (treeMarkovMarginal G hTree hQ l J) :=
    isProbabilityMeasure_treeMarkovMarginal G hTree hQ hl_mem hl_fp
  exact MeasureTheory.instIsProbabilityMeasureProjectiveLimit _ _

/-- Pushing `treeMarkovMeasure` forward along `(closureFinset G Λ).restrict` for any connected
finite set `Λ` recovers `connMarkovClosedMeasure G hQ l Λ`. -/
theorem map_restrict_closureFinset_treeMarkovMeasure [DiscreteMeasurableSpace S] (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) (hQ : IsPosSymmetricTransfer Q)
    (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    {Λ : Finset V} (hΛ : IsConnectedFinset G Λ) :
    (treeMarkovMeasure G hTree hReg hQ hl_mem hl_fp).map
        (Finset.restrict (π := fun _ : V ↦ S) (closureFinset G Λ)) =
      connMarkovClosedMeasure G hQ l Λ := by
  have : ∀ J : Finset V, IsProbabilityMeasure (treeMarkovMarginal G hTree hQ l J) :=
    isProbabilityMeasure_treeMarkovMarginal G hTree hQ hl_mem hl_fp
  rw [treeMarkovMeasure, MeasureTheory.map_restrict_projectiveLimit,
    treeMarkovMarginal_eq_map_of_subset_closure hTree hReg hQ hl_mem hl_fp hΛ Finset.Subset.rfl,
    show Finset.restrict₂ (π := fun _ : V ↦ S) (Finset.Subset.refl (closureFinset G Λ)) = id by
      ext ω v; rfl, Measure.map_id]

/-- Finite-volume marginal identity for `treeMarkovMeasure` on `cylinder (closureFinset G Λ) {ω}`
over a connected finite subtree `Λ`. -/
theorem treeMarkovMeasure_cylinder_closureFinset [DiscreteMeasurableSpace S] (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) (hQ : IsPosSymmetricTransfer Q)
    (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    {Λ : Finset V} (hΛ : IsConnectedFinset G Λ) (ω : closureFinset G Λ → S) :
    treeMarkovMeasure G hTree hReg hQ hl_mem hl_fp
        (cylinder (α := fun _ : V ↦ S) (closureFinset G Λ) {ω}) =
      ENNReal.ofReal (connMarkovWeight G hQ l Λ ω / connMarkovPartition G hQ l Λ) := by
  rw [cylinder, ← Measure.map_apply
      (Finset.measurable_restrict (X := fun _ : V ↦ S) _) (measurableSet_singleton ω),
    map_restrict_closureFinset_treeMarkovMeasure G hTree hReg hQ hl_mem hl_fp hΛ,
    connMarkovClosedMeasure_singleton]

/-- Real-valued finite-volume marginal identity for `treeMarkovMeasure` on
`cylinder (closureFinset G Λ) {ω}` over a connected finite subtree `Λ`. -/
theorem treeMarkovMeasure_real_cylinder_closureFinset [DiscreteMeasurableSpace S]
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1)) (hQ : IsPosSymmetricTransfer Q)
    (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l) {Λ : Finset V}
    (hΛ : IsConnectedFinset G Λ) (ω : closureFinset G Λ → S) :
    (treeMarkovMeasure G hTree hReg hQ hl_mem hl_fp).real
        (cylinder (α := fun _ : V ↦ S) (closureFinset G Λ) {ω}) =
      connMarkovWeight G hQ l Λ ω / connMarkovPartition G hQ l Λ := by
  have : Nonempty S := nonempty_of_mem_simplex hl_mem
  have hl_pos : ∀ i, 0 < l i := (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp).2
  rw [Measure.real, treeMarkovMeasure_cylinder_closureFinset G hTree hReg hQ hl_mem hl_fp hΛ ω,
    ENNReal.toReal_ofReal (div_nonneg (connMarkovWeight_pos G hQ hl_pos Λ ω).le
      (connMarkovPartition_pos G hQ hl_pos Λ).le)]

end TreeMarkovProjectiveLimit

end Papers.arxiv_2608_14802
