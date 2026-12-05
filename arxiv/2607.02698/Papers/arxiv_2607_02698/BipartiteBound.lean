module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitesh Kumar, Bojan Mohar, Shivaramakrishna
   Pragada, "An improved bound for the strong clique index of graphs", arXiv:2607.02698,
   https://arxiv.org/abs/2607.02698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.StrongClique
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2607_02698.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Strong Clique Bound in the Square of a Line Graph

This module formalizes the edge-count bound for bipartite strong cliques in a simple graph `G`
in terms of the optimal quartic parameter `betaStar` and the explicit rational threshold
`620 / 1987`:

* `Papers.«arxiv-2607.02698».ncard_edgeSet_le_betaStar_mul_oreDegree_sq`:
  for any finite simple graph `G` and any bipartite strong clique subgraph `H ≤ G`,
  `|E(H)| ≤ β* σ_G(H)^2`.
* `Papers.«arxiv-2607.02698».ncard_edgeSet_le_620_div_1987_mul_oreDegree_sq`:
  for any finite simple graph `G` and any bipartite strong clique subgraph `H ≤ G`,
  `|E(H)| ≤ (620 / 1987) σ_G(H)^2`.

All proofs rely solely on standard Lean axioms.

## Main Definitions and Structural Results

* `Papers.«arxiv-2607.02698».outsideClosedNhd`: the vertex set `B = V \ N_G[v]` outside the
  closed `G`-neighborhood of a vertex `v`.
* `Papers.«arxiv-2607.02698».spanningPi`: the wasted-degree count `Π` of `G`-edges between
  `A = N_H(v)` and `B = V \ N_G[v]` that do not lie in `H`.
* `Papers.«arxiv-2607.02698».oreDegree_induced_outsideClosedNhd_le`: Ore-degree drop
  `σ_{G[B]}(H[B]) ≤ σ_G(H) - deg_H(v)` on the complement `B` of `N_G[v]`.
* `Papers.«arxiv-2607.02698».card_edgeFinset_le_degree_mul_sub_add_sum_div`: the cancelled
  degree-and-neighborhood edge bound
  `|E(H)| ≤ Δ(σ - Δ) + (1 / Δ) ∑_{x ∈ B_X} h_x f_x` (`Δ = deg_H(v)`).
* `Papers.«arxiv-2607.02698».sum_nhdInter_le_degree_mul_maxDegree`: the cross-neighborhood sum
  estimate `∑_{x ∈ B_X} h_x ≤ Δ^2` when `deg_H(v) = Δ(H)`.
* `Papers.«arxiv-2607.02698».sum_inducedDegree_le_betaStar_mul_sub_sq`: the inductive residual
  degree sum estimate `∑_{x ∈ B_X} f_x = |E(F)| ≤ β* (σ - Δ)^2`.
* `Papers.«arxiv-2607.02698».completeBipartiteTwo_bipartite_strongClique_witness`: concrete
  intended-domain witness on `K_{2,2} ≅ C_4` verifying joint satisfiability of `IsBipartite`,
  `IsStrongClique`, positive edge count, and tightness against `β* σ_G(H)^2`.

## Source correspondence

Corresponds to `arXiv:2607.02698v1` (`line_graph.tex`):
* `\label{thm:bipartite_subgraph}` (`line_graph.tex`, lines 128–134 & 383):
  `ncard_edgeSet_le_620_div_1987_mul_oreDegree_sq`.
* `\label{lemma:beta}` (`line_graph.tex`, lines 215–217): `quarter_lt_betaStar_le_620_div_1987`.
* `\label{lemma:bipartite_subgraph}` (`line_graph.tex`, lines 251–381, including
  `\label{eq:H_bound_1}`, `\label{eq:C_bound}`, `\label{eq:A_bound}`, `\label{eq:Pi_bound}`,
  `\label{eq:H_bound_2}`, `\label{eq:h_x_estimate}`, and `\label{eq:f_x_estimate}`):
  `outsideClosedNhd`, `spanningPi`, `oreDegree_induced_outsideClosedNhd_le`,
  `card_edgeFinset_le_degree_mul_sub_add_sum_div`, `sum_nhdInter_le_degree_mul_maxDegree`,
  `sum_inducedDegree_le_betaStar_mul_sub_sq`, `ncard_edgeSet_le_betaStar_mul_oreDegree_sq`.
-/

public section

namespace Papers.arxiv_2607_02698

open SimpleGraph

/-! ### Threshold Re-exports and Base Estimates -/

/-- Two-sided enclosure `1/4 < β* ≤ 620/1987 < 0.3120282 < 5/16` for the optimal quartic threshold
`betaStar`. -/
theorem quarter_lt_betaStar_le_620_div_1987 :
    (1 / 4 : ℝ) < betaStar ∧
      betaStar ≤ 620 / 1987 ∧
      (620 / 1987 : ℝ) < 3120282 / 10000000 ∧
      (3120282 / 10000000 : ℝ) < 5 / 16 :=
  betaStar_bounds

/-! ### Bipartition and Incident-Edge Counting Helpers on Spanning Subgraphs -/

section SpanningHelpers

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The Finset `B = V \ N_G[v]` of vertices outside the closed `G`-neighborhood of `v`. -/
def outsideClosedNhd (G : SimpleGraph W) [DecidableRel G.Adj] (v : W) : Finset W :=
  Finset.univ \ insert v (G.neighborFinset v)

/-- Definitional expansion of `outsideClosedNhd`. -/
theorem outsideClosedNhd_def (G : SimpleGraph W) [DecidableRel G.Adj] (v : W) :
    outsideClosedNhd G v = Finset.univ \ insert v (G.neighborFinset v) := by
  unfold outsideClosedNhd
  rfl

/-- Membership characterization for `outsideClosedNhd G v`. -/
@[simp]
theorem mem_outsideClosedNhd_iff {G : SimpleGraph W} [DecidableRel G.Adj] {v u : W} :
    u ∈ outsideClosedNhd G v ↔ u ≠ v ∧ ¬ G.Adj v u := by
  rw [outsideClosedNhd_def]
  simp [SimpleGraph.mem_neighborFinset, not_or]

/-- The wasted-degree count
`Π = ∑_{y ∈ B ∩ Y} |N_G(y) ∩ A| + ∑_{x ∈ B ∩ X} |(N_G(x) ∩ A) \ N_H(x)|`
measuring `G`-edges between `A = N_H(v)` and `B = V \ N_G[v]` not belonging to `H`. -/
def spanningPi (G H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (v : W) (X Y : Finset W) : ℕ :=
  ∑ y ∈ outsideClosedNhd G v ∩ Y, (G.neighborFinset y ∩ H.neighborFinset v).card +
    ∑ x ∈ outsideClosedNhd G v ∩ X,
      ((G.neighborFinset x ∩ H.neighborFinset v) \ H.neighborFinset x).card

/-- Definitional expansion of `spanningPi`. -/
theorem spanningPi_def (G H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (v : W) (X Y : Finset W) :
    spanningPi G H v X Y =
      ∑ y ∈ outsideClosedNhd G v ∩ Y, (G.neighborFinset y ∩ H.neighborFinset v).card +
        ∑ x ∈ outsideClosedNhd G v ∩ X,
          ((G.neighborFinset x ∩ H.neighborFinset v) \ H.neighborFinset x).card := by
  unfold spanningPi
  rfl

/-- Every bipartite graph `H` on a finite vertex type admits a spanning bipartition `(X, Y)` with
`Disjoint X Y`, `X ∪ Y = Finset.univ`, `v ∈ X`, and every `H`-edge having one endpoint in `X` and
one in `Y`. -/
private lemma exists_spanning_bipartition (H : SimpleGraph W) (hbip : H.IsBipartite) (v : W) :
    ∃ X Y : Finset W,
      Disjoint X Y ∧
      X ∪ Y = Finset.univ ∧
      v ∈ X ∧
      (∀ ⦃u w : W⦄, H.Adj u w → (u ∈ X ∧ w ∈ Y) ∨ (u ∈ Y ∧ w ∈ X)) := by
  obtain ⟨c⟩ := hbip
  let X₀ : Finset W := Finset.univ.filter (fun u ↦ c u = c v)
  let Y₀ : Finset W := Finset.univ.filter (fun u ↦ c u ≠ c v)
  refine ⟨X₀, Y₀, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro u huX huY
    simp only [X₀, Y₀, Finset.mem_filter, Finset.mem_univ, true_and] at huX huY
    exact huY huX
  · ext u
    simp only [X₀, Y₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (c u = c v)
  · simp [X₀]
  · intro u w hadj
    have hne : c u ≠ c w := c.valid hadj
    by_cases hu : c u = c v
    · left
      refine ⟨by simp [X₀, hu], ?_⟩
      simp only [Y₀, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hw
      exact hne (hu.trans hw.symm)
    · right
      refine ⟨by simp [Y₀, hu], ?_⟩
      simp only [X₀, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcv : Fin.val (c v) < 2 := (c v).isLt
      have hcu : Fin.val (c u) < 2 := (c u).isLt
      have hcw : Fin.val (c w) < 2 := (c w).isLt
      have hne' : Fin.val (c u) ≠ Fin.val (c w) := fun h ↦ hne (Fin.ext h)
      have hu' : Fin.val (c u) ≠ Fin.val (c v) := fun h ↦ hu (Fin.ext h)
      exact Fin.ext (by omega)

omit [DecidableEq W] in
/-- For a spanning bipartition `(X, Y)` of `H`, the map `(x, y) ↦ s(x, y)` bijects the adjacent
pairs in `X ×ˢ Y` onto `H.edgeFinset`, so `#H.edgeFinset = ∑ x ∈ X, #H.neighborFinset x`. -/
private lemma card_edgeFinset_eq_sum_left (H : SimpleGraph W) [DecidableRel H.Adj]
    {X Y : Finset W} (hdisj : Disjoint X Y)
    (hbip : ∀ ⦃u w : W⦄, H.Adj u w → (u ∈ X ∧ w ∈ Y) ∨ (u ∈ Y ∧ w ∈ X)) :
    H.edgeFinset.card = ∑ x ∈ X, (H.neighborFinset x).card := by
  classical
  have hsub : ∀ x ∈ X, H.neighborFinset x ⊆ Y := by
    intro x hx y hy
    rw [H.mem_neighborFinset] at hy
    rcases hbip hy with ⟨_, hyY⟩ | ⟨hxY, _⟩
    · exact hyY
    · exact False.elim (Finset.disjoint_left.mp hdisj hx hxY)
  let pairs : Finset (W × W) := (X ×ˢ Y).filter (fun p ↦ H.Adj p.1 p.2)
  have hcard_pairs : pairs.card = ∑ x ∈ X, (H.neighborFinset x).card := by
    have hbi : pairs = X.biUnion (fun x ↦ (H.neighborFinset x).map
        ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
      ext ⟨x, y⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map, H.mem_neighborFinset]
      constructor
      · rintro ⟨⟨hx, _⟩, hadj⟩
        exact ⟨x, hx, y, hadj, rfl⟩
      · rintro ⟨x', hx', y', hadj, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨⟨hx', hsub x' hx' ((H.mem_neighborFinset x' y').mpr hadj)⟩, hadj⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ ↦ Finset.card_map _
    · intro x₁ _ x₂ _ hne s hs₁ hs₂ p hp
      obtain ⟨y₁, _, hp₁⟩ := Finset.mem_map.mp (hs₁ hp)
      obtain ⟨y₂, _, hp₂⟩ := Finset.mem_map.mp (hs₂ hp)
      exact False.elim (hne (Prod.mk.inj (hp₁.trans hp₂.symm)).1)
  rw [← hcard_pairs]
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [pairs, Finset.mem_filter] at hp
    exact H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hp.2)
  · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hdisj hp₁.1.1 hp₂.1.2)
  · intro e he
    have he' : e ∈ H.edgeSet := H.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ u w =>
      rw [H.mem_edgeSet] at he'
      rcases hbip he' with ⟨huX, hwY⟩ | ⟨huY, hwX⟩
      · exact ⟨(u, w), by simp [pairs, huX, hwY, he'], rfl⟩
      · exact ⟨(w, u), by simp [pairs, hwX, huY, he'.symm], Sym2.eq_swap⟩

/-- Induced-edge count identity on a subset `B : Finset W`: for a bipartite graph `H` on `(X, Y)`,
the edge count of `H.induce B` equals `∑ x ∈ B ∩ X, #(H.neighborFinset x ∩ B)` and also equals
`∑ y ∈ B ∩ Y, #(H.neighborFinset y ∩ B)`. -/
private lemma ncard_edgeSet_induce_bipartite (H : SimpleGraph W) [DecidableRel H.Adj]
    {X Y : Finset W} (hdisj : Disjoint X Y)
    (hbip : ∀ ⦃u w : W⦄, H.Adj u w → (u ∈ X ∧ w ∈ Y) ∨ (u ∈ Y ∧ w ∈ X))
    (B : Finset W) :
    (H.induce (B : Set W)).edgeSet.ncard =
      ∑ x ∈ B ∩ X, (H.neighborFinset x ∩ B).card ∧
    (H.induce (B : Set W)).edgeSet.ncard =
      ∑ y ∈ B ∩ Y, (H.neighborFinset y ∩ B).card := by
  let F : SimpleGraph (B : Set W) := H.induce (B : Set W)
  let XB : Finset (B : Set W) := Finset.univ.filter (fun u ↦ u.1 ∈ X)
  let YB : Finset (B : Set W) := Finset.univ.filter (fun u ↦ u.1 ∈ Y)
  have hdisjB : Disjoint XB YB := by
    rw [Finset.disjoint_left]
    intro u huX huY
    simp only [XB, YB, Finset.mem_filter, Finset.mem_univ, true_and] at huX huY
    exact Finset.disjoint_left.mp hdisj huX huY
  have hbipB : ∀ ⦃u w : (B : Set W)⦄, F.Adj u w → (u ∈ XB ∧ w ∈ YB) ∨ (u ∈ YB ∧ w ∈ XB) := by
    intro u w hadj
    have hadjH : H.Adj u.1 w.1 := hadj
    rcases hbip hadjH with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · exact Or.inl ⟨by simp [XB, hu], by simp [YB, hw]⟩
    · exact Or.inr ⟨by simp [YB, hu], by simp [XB, hw]⟩
  have hncard : F.edgeSet.ncard = F.edgeFinset.card := by
    rw [← F.coe_edgeFinset, Set.ncard_coe_finset]
  have hleft : F.edgeFinset.card = ∑ u ∈ XB, (F.neighborFinset u).card :=
    card_edgeFinset_eq_sum_left F hdisjB hbipB
  have hright : F.edgeFinset.card = ∑ u ∈ YB, (F.neighborFinset u).card :=
    card_edgeFinset_eq_sum_left F hdisjB.symm
      (fun _ _ hadj ↦ (hbipB hadj).symm)
  have hnhd_card : ∀ u : (B : Set W),
      (F.neighborFinset u).card = (H.neighborFinset u.1 ∩ B).card := by
    intro u
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      have hadj : H.Adj u.1 w.1 := (F.mem_neighborFinset u w).mp hw
      exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u.1 w.1).mpr hadj, w.2⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro z hz
      obtain ⟨hzH, hzB⟩ := Finset.mem_inter.mp hz
      have hadj : F.Adj u ⟨z, hzB⟩ := (H.mem_neighborFinset u.1 z).mp hzH
      exact ⟨⟨z, hzB⟩, (F.mem_neighborFinset u ⟨z, hzB⟩).mpr hadj, rfl⟩
  have hsumX : ∑ u ∈ XB, (F.neighborFinset u).card =
      ∑ x ∈ B ∩ X, (H.neighborFinset x ∩ B).card := by
    refine Finset.sum_bij (fun u _ ↦ u.1) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [XB, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact Finset.mem_inter.mpr ⟨u.2, hu⟩
    · intro u₁ _ u₂ _ h
      exact Subtype.ext h
    · intro x hx
      obtain ⟨hxB, hxX⟩ := Finset.mem_inter.mp hx
      exact ⟨⟨x, hxB⟩, by simp [XB, hxX], rfl⟩
    · intro u _
      exact hnhd_card u
  have hsumY : ∑ u ∈ YB, (F.neighborFinset u).card =
      ∑ y ∈ B ∩ Y, (H.neighborFinset y ∩ B).card := by
    refine Finset.sum_bij (fun u _ ↦ u.1) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [YB, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact Finset.mem_inter.mpr ⟨u.2, hu⟩
    · intro u₁ _ u₂ _ h
      exact Subtype.ext h
    · intro y hy
      obtain ⟨hyB, hyY⟩ := Finset.mem_inter.mp hy
      exact ⟨⟨y, hyB⟩, by simp [YB, hyY], rfl⟩
    · intro u _
      exact hnhd_card u
  exact ⟨hncard.trans (hleft.trans hsumX), hncard.trans (hright.trans hsumY)⟩

/-- Strong-clique neighborhood cover: if `H ≤ G` is a strong clique in `G`, `v` is a vertex, and
`xy` is an `H`-edge with both endpoints in `B = V \ N_G[v]`, then every `a ∈ N_H(v)` is adjacent
in `G` to `x` or to `y`. -/
private lemma nhd_subset_union_of_strongClique {G H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {hle : H ≤ G}
    (hsc : (SimpleGraph.toSubgraph H hle).IsStrongClique) {v x y : W}
    (hxB : x ∈ outsideClosedNhd G v) (hyB : y ∈ outsideClosedNhd G v) (hxy : H.Adj x y) :
    H.neighborFinset v ⊆ G.neighborFinset x ∪ G.neighborFinset y := by
  intro a ha
  have hva : H.Adj v a := (H.mem_neighborFinset v a).mp ha
  have hvaG : G.Adj v a := hle hva
  obtain ⟨hxv, hnvx⟩ := mem_outsideClosedNhd_iff.mp hxB
  obtain ⟨hyv, hnvy⟩ := mem_outsideClosedNhd_iff.mp hyB
  have hva' : (SimpleGraph.toSubgraph H hle).Adj v a := hva
  have hxy' : (SimpleGraph.toSubgraph H hle).Adj x y := hxy
  rcases hsc.eq_or_adj_of_adj hva' hxy' with
      rfl | rfl | rfl | rfl | hGvx | hGvy | hGax | hGay
  · exact False.elim (hxv rfl)
  · exact False.elim (hyv rfl)
  · exact False.elim (hnvx hvaG)
  · exact False.elim (hnvy hvaG)
  · exact False.elim (hnvx hGvx)
  · exact False.elim (hnvy hGvy)
  · exact Finset.mem_union_left _ ((G.mem_neighborFinset x a).mpr hGax.symm)
  · exact Finset.mem_union_right _ ((G.mem_neighborFinset y a).mpr hGay.symm)

omit [Fintype W] [DecidableEq W] in
/-- Monotonicity of `SimpleGraph.induce` with respect to subgraph inclusion `H ≤ G`. -/
theorem induce_mono {G H : SimpleGraph W} (hle : H ≤ G) (s : Set W) :
    H.induce s ≤ G.induce s := fun _ _ hadj ↦ hle hadj

/-- Ore-degree drop on `B = V \ N_G[v]`: for any strong clique `H ≤ G` and any vertex `v`,
restricting `(G, H)` to `B = outsideClosedNhd G v` reduces the Ore-degree by at least `deg_H(v)`,
i.e., `σ_{G[B]}(H[B]) ≤ σ_G(H) - deg_H(v)`. -/
theorem oreDegree_induced_outsideClosedNhd_le {G H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hle : H ≤ G)
    (hsc : (SimpleGraph.toSubgraph H hle).IsStrongClique) (v : W) :
    (SimpleGraph.toSubgraph (H.induce (outsideClosedNhd G v : Set W))
        (induce_mono hle (outsideClosedNhd G v : Set W))).oreDegree ≤
      (SimpleGraph.toSubgraph H hle).oreDegree - H.degree v := by
  let B := outsideClosedNhd G v
  rw [Subgraph.oreDegree_le_iff]
  intro x y hxy
  have hxB : x.1 ∈ B := x.2
  have hyB : y.1 ∈ B := y.2
  have hxyH : H.Adj x.1 y.1 := hxy
  have hcov : H.neighborFinset v ⊆ G.neighborFinset x.1 ∪ G.neighborFinset y.1 :=
    nhd_subset_union_of_strongClique hsc hxB hyB hxyH
  have hA_disj_B : Disjoint (H.neighborFinset v) B := by
    rw [Finset.disjoint_left]
    intro a ha haB
    exact (mem_outsideClosedNhd_iff.mp haB).2 (hle ((H.mem_neighborFinset v a).mp ha))
  have hdeg_ind : ∀ u : (B : Set W),
      Nat.card ((G.induce (B : Set W)).neighborSet u) = (G.neighborFinset u.1 ∩ B).card := by
    intro u
    rw [Nat.card_eq_fintype_card, (G.induce (B : Set W)).card_neighborSet_eq_degree u,
      ← (G.induce (B : Set W)).card_neighborFinset_eq_degree u]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      have hadjG : G.Adj u.1 w.1 := ((G.induce (B : Set W)).mem_neighborFinset u w).mp hw
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u.1 w.1).mpr hadjG, w.2⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro z hz
      obtain ⟨hzG, hzB⟩ := Finset.mem_inter.mp hz
      have hadjG : (G.induce (B : Set W)).Adj u ⟨z, hzB⟩ := (G.mem_neighborFinset u.1 z).mp hzG
      exact ⟨⟨z, hzB⟩, ((G.induce (B : Set W)).mem_neighborFinset u ⟨z, hzB⟩).mpr hadjG, rfl⟩
  have hsplit : ∀ u : W,
      (G.neighborFinset u ∩ B).card + (G.neighborFinset u ∩ H.neighborFinset v).card ≤
        G.degree u := by
    intro u
    have hdisj_u : Disjoint (G.neighborFinset u ∩ B)
        (G.neighborFinset u ∩ H.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact Finset.disjoint_left.mp hA_disj_B (Finset.mem_inter.mp hz2).2
        (Finset.mem_inter.mp hz1).2
    rw [← Finset.card_union_of_disjoint hdisj_u, ← G.card_neighborFinset_eq_degree u]
    refine Finset.card_le_card ?_
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · exact (Finset.mem_inter.mp hz1).1
    · exact (Finset.mem_inter.mp hz2).1
  have hA_le : H.degree v ≤
      (G.neighborFinset x.1 ∩ H.neighborFinset v).card +
        (G.neighborFinset y.1 ∩ H.neighborFinset v).card := by
    have hsubA : H.neighborFinset v ⊆
        (G.neighborFinset x.1 ∩ H.neighborFinset v) ∪
          (G.neighborFinset y.1 ∩ H.neighborFinset v) := by
      intro a ha
      rcases Finset.mem_union.mp (hcov ha) with hax | hay
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hax, ha⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hay, ha⟩)
    calc
      H.degree v = (H.neighborFinset v).card := (H.card_neighborFinset_eq_degree v).symm
      _ ≤ ((G.neighborFinset x.1 ∩ H.neighborFinset v) ∪
            (G.neighborFinset y.1 ∩ H.neighborFinset v)).card := Finset.card_le_card hsubA
      _ ≤ (G.neighborFinset x.1 ∩ H.neighborFinset v).card +
            (G.neighborFinset y.1 ∩ H.neighborFinset v).card := Finset.card_union_le _ _
  have hore : G.degree x.1 + G.degree y.1 ≤ (SimpleGraph.toSubgraph H hle).oreDegree :=
    (SimpleGraph.toSubgraph H hle).degree_add_degree_le_oreDegree hxyH
  rw [hdeg_ind x, hdeg_ind y]
  have h1 := hsplit x.1
  have h2 := hsplit y.1
  omega

omit [Fintype W] [DecidableEq W] in
/-- Induced subgraph preservation: if `H ≤ G` is bipartite and a strong clique in `G`, then for any
subset `B : Set W`, `H.induce B` is bipartite and forms a strong clique in `G.induce B`. -/
private lemma induce_isBipartite_and_isStrongClique {G H : SimpleGraph W}
    (hle : H ≤ G) (hbip : H.IsBipartite)
    (hsc : (SimpleGraph.toSubgraph H hle).IsStrongClique) (s : Set W) :
    (H.induce s).IsBipartite ∧
      (SimpleGraph.toSubgraph (H.induce s) (induce_mono hle s)).IsStrongClique := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c⟩ := hbip
    exact ⟨c.comp ⟨Subtype.val, fun h ↦ h⟩⟩
  · refine Subgraph.isStrongClique_of_adj fun u₁ v₁ u₂ v₂ h₁ h₂ ↦ ?_
    have h₁' : (SimpleGraph.toSubgraph H hle).Adj u₁.1 v₁.1 := h₁
    have h₂' : (SimpleGraph.toSubgraph H hle).Adj u₂.1 v₂.1 := h₂
    rcases hsc.eq_or_adj_of_adj h₁' h₂' with h | h | h | h | h | h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

/-- Edge-partition and wasted-degree upper bound combining `(2.1)`, `(2.2)`, and `(2.3)` in `ℕ`:
`|E(H)| + Π ≤ |E(F)| + Δ * (σ - Δ)`, where `Δ = deg_H(v)` and `σ = σ_G(H)`. -/
private lemma card_edgeFinset_add_pi_le {G H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hle : H ≤ G)
    {X Y : Finset W} (hdisj : Disjoint X Y)
    {v : W} (hvX : v ∈ X)
    (hbip : ∀ ⦃u w : W⦄, H.Adj u w → (u ∈ X ∧ w ∈ Y) ∨ (u ∈ Y ∧ w ∈ X))
    (hmax : ∀ u : W, H.degree u ≤ H.degree v)
    (hne : 1 ≤ H.degree v) :
    H.edgeFinset.card + spanningPi G H v X Y ≤
      (H.induce (outsideClosedNhd G v : Set W)).edgeSet.ncard +
        H.degree v * ((SimpleGraph.toSubgraph H hle).oreDegree - H.degree v) := by
  let Δ := H.degree v
  let σ := (SimpleGraph.toSubgraph H hle).oreDegree
  let A := H.neighborFinset v
  let C := G.neighborFinset v \ A
  let B := outsideClosedNhd G v
  let BX := B ∩ X
  let BY := B ∩ Y
  have hA_sub_G : A ⊆ G.neighborFinset v := fun u hu ↦
    (G.mem_neighborFinset v u).mpr (hle ((H.mem_neighborFinset v u).mp hu))
  have hA_card : A.card = Δ := H.card_neighborFinset_eq_degree v
  have hC_card : C.card = G.degree v - Δ := by
    rw [Finset.card_sdiff_of_subset hA_sub_G, G.card_neighborFinset_eq_degree v, hA_card]
  have hA_sub_Y : A ⊆ Y := by
    intro a ha
    rcases hbip ((H.mem_neighborFinset v a).mp ha) with ⟨_, haY⟩ | ⟨hvY, _⟩
    · exact haY
    · exact False.elim (Finset.disjoint_left.mp hdisj hvX hvY)
  -- Partition edges of H into those inside B, those incident to A, and those incident to C.
  let pairs : Finset (W × W) := (X ×ˢ Y).filter (fun p ↦ H.Adj p.1 p.2)
  have hpairs_card : pairs.card = H.edgeFinset.card := by
    rw [card_edgeFinset_eq_sum_left H hdisj hbip]
    have hsub : ∀ x ∈ X, H.neighborFinset x ⊆ Y := by
      intro x hx y hy
      rcases hbip ((H.mem_neighborFinset x y).mp hy) with ⟨_, hyY⟩ | ⟨hxY, _⟩
      · exact hyY
      · exact False.elim (Finset.disjoint_left.mp hdisj hx hxY)
    have hbi : pairs = X.biUnion (fun x ↦ (H.neighborFinset x).map
        ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
      ext ⟨x, y⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map, H.mem_neighborFinset]
      constructor
      · rintro ⟨⟨hx, _⟩, hadj⟩
        exact ⟨x, hx, y, hadj, rfl⟩
      · rintro ⟨x', hx', y', hadj, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨⟨hx', hsub x' hx' ((H.mem_neighborFinset x' y').mpr hadj)⟩, hadj⟩
    rw [hbi, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun x _ ↦ Finset.card_map _
    · intro x₁ _ x₂ _ hne' s hs₁ hs₂ p hp
      obtain ⟨_, _, hp₁⟩ := Finset.mem_map.mp (hs₁ hp)
      obtain ⟨_, _, hp₂⟩ := Finset.mem_map.mp (hs₂ hp)
      exact False.elim (hne' (Prod.mk.inj (hp₁.trans hp₂.symm)).1)
  let pairsF : Finset (W × W) := pairs.filter (fun p ↦ p.1 ∈ B ∧ p.2 ∈ B)
  let pairsA : Finset (W × W) := pairs.filter (fun p ↦ p.2 ∈ A)
  let pairsC : Finset (W × W) := pairs.filter (fun p ↦ p.1 ∈ C ∨ p.2 ∈ C)
  have hpairs_cov : pairs ⊆ pairsF ∪ pairsA ∪ pairsC := by
    intro ⟨x, y⟩ hp
    simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hxX, hyY⟩, hxy⟩ := hp
    by_cases hxB : x ∈ B
    · by_cases hyB : y ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (by simp [pairsF, pairs, hxX, hyY, hxy, hxB, hyB]))
      · have hyv : y ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj hvX (h ▸ hyY)
        have hyG : G.Adj v y := by
          by_contra hnG
          exact hyB (mem_outsideClosedNhd_iff.mpr ⟨hyv, hnG⟩)
        by_cases hyA : y ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (by simp [pairsA, pairs, hxX, hyY, hxy, hyA]))
        · have hyC : y ∈ C := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v y).mpr hyG, hyA⟩
          exact Finset.mem_union_right _ (by simp [pairsC, pairs, hxX, hyY, hxy, hyC])
    · by_cases hxv : x = v
      · subst hxv
        have hyA : y ∈ A := (H.mem_neighborFinset x y).mpr hxy
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (by simp [pairsA, pairs, hvX, hyY, hxy, hyA]))
      · have hxG : G.Adj v x := by
          by_contra hnG
          exact hxB (mem_outsideClosedNhd_iff.mpr ⟨hxv, hnG⟩)
        have hx_not_A : x ∉ A := fun hxA ↦
          Finset.disjoint_left.mp hdisj hxX (hA_sub_Y hxA)
        have hxC : x ∈ C := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v x).mpr hxG, hx_not_A⟩
        exact Finset.mem_union_right _ (by simp [pairsC, pairs, hxX, hyY, hxy, hxC])
  have hpairsF_card : pairsF.card = (H.induce (B : Set W)).edgeSet.ncard := by
    rw [(ncard_edgeSet_induce_bipartite H hdisj hbip B).1]
    have hbi : pairsF = BX.biUnion (fun x ↦ (H.neighborFinset x ∩ B).map
        ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
      ext ⟨x, y⟩
      simp only [pairsF, pairs, BX, Finset.mem_filter, Finset.mem_product, Finset.mem_inter,
        Finset.mem_biUnion, Finset.mem_map, H.mem_neighborFinset]
      constructor
      · rintro ⟨⟨⟨hxX, _⟩, hxy⟩, hxB, hyB⟩
        exact ⟨x, ⟨hxB, hxX⟩, y, ⟨hxy, hyB⟩, rfl⟩
      · rintro ⟨x', ⟨hxB, hxX⟩, y', ⟨hxy, hyB⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hyY : y' ∈ Y := by
          rcases hbip hxy with ⟨_, hyY⟩ | ⟨hxY, _⟩
          · exact hyY
          · exact False.elim (Finset.disjoint_left.mp hdisj hxX hxY)
        exact ⟨⟨⟨hxX, hyY⟩, hxy⟩, hxB, hyB⟩
    rw [hbi, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
    · intro x₁ _ x₂ _ hne' s hs₁ hs₂ p hp
      obtain ⟨_, _, hp₁⟩ := Finset.mem_map.mp (hs₁ hp)
      obtain ⟨_, _, hp₂⟩ := Finset.mem_map.mp (hs₂ hp)
      exact False.elim (hne' (Prod.mk.inj (hp₁.trans hp₂.symm)).1)
  have hpairsA_card : pairsA.card = ∑ a ∈ A, H.degree a := by
    have hbi : pairsA = A.biUnion (fun a ↦ (H.neighborFinset a).map
        ⟨fun x ↦ (x, a), fun _ _ h ↦ (Prod.mk.inj h).1⟩) := by
      ext ⟨x, a⟩
      simp only [pairsA, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map, H.mem_neighborFinset]
      constructor
      · rintro ⟨⟨_, hxa⟩, haA⟩
        exact ⟨a, haA, x, hxa.symm, rfl⟩
      · rintro ⟨a', haA, x', hax, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have haY : a' ∈ Y := hA_sub_Y haA
        have hxX : x' ∈ X := by
          rcases hbip hax with ⟨haX, _⟩ | ⟨_, hxX⟩
          · exact False.elim (Finset.disjoint_left.mp hdisj haX haY)
          · exact hxX
        exact ⟨⟨⟨hxX, haY⟩, hax.symm⟩, haA⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.card_map, H.card_neighborFinset_eq_degree a]
    · intro a₁ _ a₂ _ hne' s hs₁ hs₂ p hp
      obtain ⟨_, _, hp₁⟩ := Finset.mem_map.mp (hs₁ hp)
      obtain ⟨_, _, hp₂⟩ := Finset.mem_map.mp (hs₂ hp)
      exact False.elim (hne' (Prod.mk.inj (hp₁.trans hp₂.symm)).2)
  have hpairsC_le : pairsC.card ≤ Δ * (G.degree v - Δ) := by
    have hsubC : pairsC ⊆ C.biUnion (fun c ↦ (H.neighborFinset c).map
        ⟨fun w ↦ if c ∈ X then (c, w) else (w, c), fun w₁ w₂ h ↦ by
          split_ifs at h with hcX
          · exact (Prod.mk.inj h).2
          · exact (Prod.mk.inj h).1⟩) := by
      intro ⟨x, y⟩ hp
      simp only [pairsC, pairs, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨⟨hxX, hyY⟩, hxy⟩, hCxy⟩ := hp
      rcases hCxy with hxC | hyC
      · refine Finset.mem_biUnion.mpr ⟨x, hxC, Finset.mem_map.mpr ⟨y,
          (H.mem_neighborFinset x y).mpr hxy, ?_⟩⟩
        simp [hxX]
      · have hy_not_X : y ∉ X := Finset.disjoint_right.mp hdisj hyY
        refine Finset.mem_biUnion.mpr ⟨y, hyC, Finset.mem_map.mpr ⟨x,
          (H.mem_neighborFinset y x).mpr hxy.symm, ?_⟩⟩
        simp [hy_not_X]
    calc
      pairsC.card ≤ (C.biUnion _).card := Finset.card_le_card hsubC
      _ ≤ ∑ c ∈ C, ((H.neighborFinset c).map _).card := Finset.card_biUnion_le
      _ = ∑ c ∈ C, H.degree c := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.card_map, H.card_neighborFinset_eq_degree c]
      _ ≤ C.card * Δ := by simpa using Finset.sum_le_card_nsmul C _ Δ fun c _ ↦ hmax c
      _ = Δ * (G.degree v - Δ) := by rw [hC_card, mul_comm]
  have hpi_eq : spanningPi G H v X Y =
      ∑ a ∈ A, ((G.neighborFinset a ∩ BY).card +
        ((G.neighborFinset a ∩ BX) \ H.neighborFinset a).card) := by
    rw [spanningPi_def, Finset.sum_add_distrib]
    congr 1
    · have h1 : ∀ y ∈ BY, (G.neighborFinset y ∩ A).card =
          ∑ a ∈ A, if G.Adj a y then 1 else 0 := by
        intro y _
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext a
        simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter]
        exact ⟨fun ⟨h, ha⟩ ↦ ⟨ha, h.symm⟩, fun ⟨ha, h⟩ ↦ ⟨h.symm, ha⟩⟩
      have h2 : ∀ a ∈ A, (G.neighborFinset a ∩ BY).card =
          ∑ y ∈ BY, if G.Adj a y then 1 else 0 := by
        intro a _
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext y
        simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter]
        exact ⟨fun ⟨h, hy⟩ ↦ ⟨hy, h⟩, fun ⟨hy, h⟩ ↦ ⟨h, hy⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_congr rfl h2]
    · have h1 : ∀ x ∈ BX, ((G.neighborFinset x ∩ A) \ H.neighborFinset x).card =
          ∑ a ∈ A, if G.Adj a x ∧ ¬ H.Adj a x then 1 else 0 := by
        intro x _
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset,
          H.mem_neighborFinset, Finset.mem_filter]
        exact ⟨fun ⟨⟨hG, haA⟩, hH⟩ ↦ ⟨haA, hG.symm, fun h ↦ hH h.symm⟩,
          fun ⟨haA, hG, hH⟩ ↦ ⟨⟨hG.symm, haA⟩, fun h ↦ hH h.symm⟩⟩
      have h2 : ∀ a ∈ A, ((G.neighborFinset a ∩ BX) \ H.neighborFinset a).card =
          ∑ x ∈ BX, if G.Adj a x ∧ ¬ H.Adj a x then 1 else 0 := by
        intro a _
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset,
          H.mem_neighborFinset, Finset.mem_filter]
        exact ⟨fun ⟨⟨hG, hx⟩, hH⟩ ↦ ⟨hx, hG, hH⟩, fun ⟨hx, hG, hH⟩ ↦ ⟨⟨hG, hx⟩, hH⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_congr rfl h2]
  have ha_bound : ∀ a ∈ A,
      H.degree a + ((G.neighborFinset a ∩ BY).card +
        ((G.neighborFinset a ∩ BX) \ H.neighborFinset a).card) ≤ G.degree a := by
    intro a haA
    have haY : a ∈ Y := hA_sub_Y haA
    let S₁ := H.neighborFinset a
    let S₂ := G.neighborFinset a ∩ BY
    let S₃ := (G.neighborFinset a ∩ BX) \ H.neighborFinset a
    have hS₁_X : S₁ ⊆ X := by
      intro u hu
      rcases hbip ((H.mem_neighborFinset a u).mp hu) with ⟨haX, _⟩ | ⟨_, huX⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj haX haY)
      · exact huX
    have h12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact Finset.disjoint_left.mp hdisj (hS₁_X hu1)
        (Finset.mem_inter.mp (Finset.mem_inter.mp hu2).2).2
    have h13 : Disjoint S₁ S₃ := by
      rw [Finset.disjoint_left]
      intro u hu1 hu3
      exact (Finset.mem_sdiff.mp hu3).2 hu1
    have h23 : Disjoint S₂ S₃ := by
      rw [Finset.disjoint_left]
      intro u hu2 hu3
      have huY : u ∈ Y := (Finset.mem_inter.mp (Finset.mem_inter.mp hu2).2).2
      have huX : u ∈ X :=
        (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu3).1).2).2
      exact Finset.disjoint_left.mp hdisj huX huY
    have h12_3 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
    have hsubG : S₁ ∪ S₂ ∪ S₃ ⊆ G.neighborFinset a := by
      intro u hu
      rcases Finset.mem_union.mp hu with hu12 | hu3
      · rcases Finset.mem_union.mp hu12 with hu1 | hu2
        · exact (G.mem_neighborFinset a u).mpr (hle ((H.mem_neighborFinset a u).mp hu1))
        · exact (Finset.mem_inter.mp hu2).1
      · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu3).1).1
    have hcard_u : (S₁ ∪ S₂ ∪ S₃).card = S₁.card + (S₂.card + S₃.card) := by
      rw [Finset.card_union_of_disjoint h12_3, Finset.card_union_of_disjoint h12, add_assoc]
    rw [← H.card_neighborFinset_eq_degree a, ← G.card_neighborFinset_eq_degree a, ← hcard_u]
    exact Finset.card_le_card hsubG
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hva₀ : H.Adj v a₀ := (H.mem_neighborFinset v a₀).mp ha₀
  have hdeg_v_le : Δ ≤ G.degree v := by
    rw [← hA_card, ← G.card_neighborFinset_eq_degree v]
    exact Finset.card_le_card hA_sub_G
  have ha₀_pos : 1 ≤ G.degree a₀ := by
    rw [← G.card_neighborFinset_eq_degree a₀]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset a₀ v).mpr (hle hva₀).symm⟩
  have hv_lt_σ : G.degree v < σ := by
    have hore₀ := (SimpleGraph.toSubgraph H hle).degree_add_degree_le_oreDegree hva₀
    omega
  have hsum_A : pairsA.card + spanningPi G H v X Y ≤ Δ * (σ - G.degree v) := by
    rw [hpairsA_card, hpi_eq, ← Finset.sum_add_distrib]
    calc
      ∑ a ∈ A, (H.degree a + ((G.neighborFinset a ∩ BY).card +
          ((G.neighborFinset a ∩ BX) \ H.neighborFinset a).card))
        ≤ ∑ a ∈ A, G.degree a := Finset.sum_le_sum ha_bound
      _ ≤ ∑ _a ∈ A, (σ - G.degree v) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have hore := (SimpleGraph.toSubgraph H hle).degree_add_degree_le_oreDegree
          ((H.mem_neighborFinset v a).mp ha)
        omega
      _ = Δ * (σ - G.degree v) := by simp [hA_card]
  have hpairs_le : H.edgeFinset.card ≤ pairsF.card + pairsA.card + pairsC.card := by
    rw [← hpairs_card]
    exact (Finset.card_le_card hpairs_cov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcancel : Δ * (σ - G.degree v) + Δ * (G.degree v - Δ) = Δ * (σ - Δ) := by
    rw [← mul_add]
    congr 1
    omega
  rw [← hpairsF_card]
  dsimp only [Δ, σ] at hcancel hsum_A hpairsC_le
  linarith

/-- Lower bound `(2.4)` on `Π`: for a strong clique `H ≤ G` with bipartition `(X, Y)` and `v ∈ X`
of maximum `H`-degree `Δ = deg_H(v)`,
`Δ * |E(F)| ≤ Π * Δ + ∑_{x ∈ B ∩ X} #(N_H(x) ∩ A) * #(N_H(x) ∩ B)`. -/
private lemma mul_ncard_edgeSet_induce_le_pi {G H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hle : H ≤ G)
    (hsc : (SimpleGraph.toSubgraph H hle).IsStrongClique)
    {X Y : Finset W} (hdisj : Disjoint X Y)
    (hbip : ∀ ⦃u w : W⦄, H.Adj u w → (u ∈ X ∧ w ∈ Y) ∨ (u ∈ Y ∧ w ∈ X))
    (v : W) (hmax : ∀ u : W, H.degree u ≤ H.degree v) :
    H.degree v * (H.induce (outsideClosedNhd G v : Set W)).edgeSet.ncard ≤
      spanningPi G H v X Y * H.degree v +
        ∑ x ∈ outsideClosedNhd G v ∩ X,
          (H.neighborFinset x ∩ H.neighborFinset v).card *
            (H.neighborFinset x ∩ outsideClosedNhd G v).card := by
  let Δ := H.degree v
  let A := H.neighborFinset v
  let B := outsideClosedNhd G v
  let BX := B ∩ X
  let BY := B ∩ Y
  have hA_card : A.card = Δ := H.card_neighborFinset_eq_degree v
  obtain ⟨hFX, _⟩ := ncard_edgeSet_induce_bipartite H hdisj hbip B
  have hedge_ineq : ∀ x ∈ BX, ∀ y ∈ H.neighborFinset x ∩ B,
      Δ ≤ (G.neighborFinset y ∩ A).card +
        ((G.neighborFinset x ∩ A) \ H.neighborFinset x).card +
        (H.neighborFinset x ∩ A).card := by
    intro x hx y hy
    have hxB : x ∈ B := (Finset.mem_inter.mp hx).1
    obtain ⟨hyH, hyB⟩ := Finset.mem_inter.mp hy
    have hxy : H.Adj x y := (H.mem_neighborFinset x y).mp hyH
    have hcov : A ⊆ G.neighborFinset x ∪ G.neighborFinset y :=
      nhd_subset_union_of_strongClique hsc hxB hyB hxy
    have hsubA : A ⊆ (G.neighborFinset y ∩ A) ∪ (G.neighborFinset x ∩ A) := by
      intro a ha
      rcases Finset.mem_union.mp (hcov ha) with hax | hay
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hax, ha⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hay, ha⟩)
    have hsplit_x : (G.neighborFinset x ∩ A).card ≤
        ((G.neighborFinset x ∩ A) \ H.neighborFinset x).card +
          (H.neighborFinset x ∩ A).card := by
      have hsubx : G.neighborFinset x ∩ A ⊆
          ((G.neighborFinset x ∩ A) \ H.neighborFinset x) ∪ (H.neighborFinset x ∩ A) := by
        intro a ha
        by_cases haH : a ∈ H.neighborFinset x
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨haH, (Finset.mem_inter.mp ha).2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, haH⟩)
      exact (Finset.card_le_card hsubx).trans (Finset.card_union_le _ _)
    have hA_le : Δ ≤ (G.neighborFinset y ∩ A).card + (G.neighborFinset x ∩ A).card := by
      rw [← hA_card]
      exact (Finset.card_le_card hsubA).trans (Finset.card_union_le _ _)
    omega
  have hsum1 : Δ * (H.induce (B : Set W)).edgeSet.ncard =
      ∑ x ∈ BX, ∑ _y ∈ H.neighborFinset x ∩ B, Δ := by
    rw [hFX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [mul_comm]
  have hswapY : ∑ x ∈ BX, ∑ y ∈ H.neighborFinset x ∩ B, (G.neighborFinset y ∩ A).card =
      ∑ y ∈ BY, (G.neighborFinset y ∩ A).card * (H.neighborFinset y ∩ B).card := by
    have hlhs : ∀ x ∈ BX, ∑ y ∈ H.neighborFinset x ∩ B, (G.neighborFinset y ∩ A).card =
        ∑ y ∈ BY, if H.Adj x y then (G.neighborFinset y ∩ A).card else 0 := by
      intro x hx
      have hxX : x ∈ X := (Finset.mem_inter.mp hx).2
      rw [← Finset.sum_filter]
      congr 1
      ext y
      simp only [BY, Finset.mem_inter, H.mem_neighborFinset, Finset.mem_filter]
      constructor
      · rintro ⟨hxy, hyB⟩
        rcases hbip hxy with ⟨_, hyY⟩ | ⟨hxY, _⟩
        · exact ⟨⟨hyB, hyY⟩, hxy⟩
        · exact False.elim (Finset.disjoint_left.mp hdisj hxX hxY)
      · rintro ⟨⟨hyB, _⟩, hxy⟩
        exact ⟨hxy, hyB⟩
    have hrhs : ∀ y ∈ BY, (G.neighborFinset y ∩ A).card * (H.neighborFinset y ∩ B).card =
        ∑ x ∈ BX, if H.Adj x y then (G.neighborFinset y ∩ A).card else 0 := by
      intro y hy
      have hyY : y ∈ Y := (Finset.mem_inter.mp hy).2
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 2
      ext x
      simp only [BX, Finset.mem_inter, H.mem_neighborFinset, Finset.mem_filter]
      constructor
      · rintro ⟨hyx, hxB⟩
        rcases hbip hyx with ⟨hyX, _⟩ | ⟨_, hxX⟩
        · exact False.elim (Finset.disjoint_left.mp hdisj hyX hyY)
        · exact ⟨⟨hxB, hxX⟩, hyx.symm⟩
      · rintro ⟨⟨hxB, _⟩, hxy⟩
        exact ⟨hxy.symm, hxB⟩
    rw [Finset.sum_congr rfl hlhs, Finset.sum_comm, ← Finset.sum_congr rfl hrhs]
  have hf_le_X : ∀ x ∈ BX, (H.neighborFinset x ∩ B).card ≤ Δ := fun x _ ↦
    (Finset.card_le_card Finset.inter_subset_left).trans
      ((H.card_neighborFinset_eq_degree x).trans_le (hmax x))
  have hf_le_Y : ∀ y ∈ BY, (H.neighborFinset y ∩ B).card ≤ Δ := fun y _ ↦
    (Finset.card_le_card Finset.inter_subset_left).trans
      ((H.card_neighborFinset_eq_degree y).trans_le (hmax y))
  calc
    Δ * (H.induce (B : Set W)).edgeSet.ncard
      = ∑ x ∈ BX, ∑ _y ∈ H.neighborFinset x ∩ B, Δ := hsum1
    _ ≤ ∑ x ∈ BX, ∑ y ∈ H.neighborFinset x ∩ B,
          ((G.neighborFinset y ∩ A).card +
            ((G.neighborFinset x ∩ A) \ H.neighborFinset x).card +
            (H.neighborFinset x ∩ A).card) :=
        Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hedge_ineq x hx y hy
    _ = (∑ x ∈ BX, ∑ y ∈ H.neighborFinset x ∩ B, (G.neighborFinset y ∩ A).card) +
          (∑ x ∈ BX, ((G.neighborFinset x ∩ A) \ H.neighborFinset x).card *
            (H.neighborFinset x ∩ B).card) +
          (∑ x ∈ BX, (H.neighborFinset x ∩ A).card * (H.neighborFinset x ∩ B).card) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        congr 1
        · congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = (∑ y ∈ BY, (G.neighborFinset y ∩ A).card * (H.neighborFinset y ∩ B).card) +
          (∑ x ∈ BX, ((G.neighborFinset x ∩ A) \ H.neighborFinset x).card *
            (H.neighborFinset x ∩ B).card) +
          (∑ x ∈ BX, (H.neighborFinset x ∩ A).card * (H.neighborFinset x ∩ B).card) := by
        rw [hswapY]
    _ ≤ (∑ y ∈ BY, (G.neighborFinset y ∩ A).card * Δ) +
          (∑ x ∈ BX, ((G.neighborFinset x ∩ A) \ H.neighborFinset x).card * Δ) +
          (∑ x ∈ BX, (H.neighborFinset x ∩ A).card * (H.neighborFinset x ∩ B).card) := by
        refine Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _
        · exact Finset.sum_le_sum fun y hy ↦ Nat.mul_le_mul_left _ (hf_le_Y y hy)
        · exact Finset.sum_le_sum fun x hx ↦ Nat.mul_le_mul_left _ (hf_le_X x hx)
    _ = spanningPi G H v X Y * Δ +
          ∑ x ∈ BX, (H.neighborFinset x ∩ A).card * (H.neighborFinset x ∩ B).card := by
        rw [spanningPi_def, ← Finset.sum_mul, ← Finset.sum_mul, add_mul]

omit [DecidableEq W] in
/-- Any vertex `v` of positive `H`-degree satisfies `deg_H(v) < σ_G(H)`. -/
private lemma degree_lt_oreDegree_of_pos {G H : SimpleGraph W}
    [DecidableRel H.Adj] (hle : H ≤ G) {v : W} (hΔ : 1 ≤ H.degree v) :
    H.degree v < (SimpleGraph.toSubgraph H hle).oreDegree := by
  classical
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp
    (by rw [H.card_neighborFinset_eq_degree v]; omega : 0 < (H.neighborFinset v).card)
  have hva₀ : H.Adj v a₀ := (H.mem_neighborFinset v a₀).mp ha₀
  have hdeg_v : H.degree v ≤ G.degree v := by
    rw [← H.card_neighborFinset_eq_degree v, ← G.card_neighborFinset_eq_degree v]
    exact Finset.card_le_card fun u hu ↦
      (G.mem_neighborFinset v u).mpr (hle ((H.mem_neighborFinset v u).mp hu))
  have ha₀_pos : 1 ≤ G.degree a₀ := by
    rw [← G.card_neighborFinset_eq_degree a₀]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset a₀ v).mpr (hle hva₀).symm⟩
  have hore₀ := (SimpleGraph.toSubgraph H hle).degree_add_degree_le_oreDegree hva₀
  omega

/-- Cancelled edge-count inequality `(2.5)`: for a strong clique `H ≤ G` with bipartition `(X, Y)`,
vertex `v ∈ X` attaining maximum `H`-degree `Δ = deg_H(v) ≥ 1`, and `σ = σ_G(H)`,
`|E(H)| ≤ Δ * (σ - Δ) + (1 / Δ) * ∑_{x ∈ B ∩ X} h_x * f_x`. -/
theorem card_edgeFinset_le_degree_mul_sub_add_sum_div {G H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hle : H ≤ G)
    (hsc : (SimpleGraph.toSubgraph H hle).IsStrongClique)
    {X Y : Finset W} (hdisj : Disjoint X Y) {v : W} (hvX : v ∈ X)
    (hbip : ∀ ⦃u w : W⦄, H.Adj u w → (u ∈ X ∧ w ∈ Y) ∨ (u ∈ Y ∧ w ∈ X))
    (hmax : ∀ u : W, H.degree u ≤ H.degree v) (hΔ : 1 ≤ H.degree v) :
    (H.edgeFinset.card : ℝ) ≤
      (H.degree v : ℝ) * (((SimpleGraph.toSubgraph H hle).oreDegree : ℝ) - (H.degree v : ℝ)) +
        (1 / (H.degree v : ℝ)) *
          ∑ x ∈ outsideClosedNhd G v ∩ X,
            ((H.neighborFinset x ∩ H.neighborFinset v).card : ℝ) *
              ((H.neighborFinset x ∩ outsideClosedNhd G v).card : ℝ) := by
  have h1 := card_edgeFinset_add_pi_le hle hdisj hvX hbip hmax hΔ
  have h2 := mul_ncard_edgeSet_induce_le_pi hle hsc hdisj hbip v hmax
  have hΔ_le_σ : H.degree v ≤ (SimpleGraph.toSubgraph H hle).oreDegree :=
    (degree_lt_oreDegree_of_pos hle hΔ).le
  have h1_mul : H.degree v * H.edgeFinset.card + spanningPi G H v X Y * H.degree v ≤
      H.degree v * (H.induce (outsideClosedNhd G v : Set W)).edgeSet.ncard +
        H.degree v * (H.degree v * ((SimpleGraph.toSubgraph H hle).oreDegree - H.degree v)) := by
    have hm := Nat.mul_le_mul_left (H.degree v) h1
    linarith
  have hcomb_nat : H.degree v * H.edgeFinset.card ≤
      H.degree v * (H.degree v * ((SimpleGraph.toSubgraph H hle).oreDegree - H.degree v)) +
        ∑ x ∈ outsideClosedNhd G v ∩ X,
          (H.neighborFinset x ∩ H.neighborFinset v).card *
            (H.neighborFinset x ∩ outsideClosedNhd G v).card := by
    omega
  have hΔ_pos : (0 : ℝ) < (H.degree v : ℝ) := by exact_mod_cast hΔ
  have hcomb_real : (H.degree v : ℝ) * (H.edgeFinset.card : ℝ) ≤
      (H.degree v : ℝ) * ((H.degree v : ℝ) *
          (((SimpleGraph.toSubgraph H hle).oreDegree : ℝ) - (H.degree v : ℝ))) +
        ∑ x ∈ outsideClosedNhd G v ∩ X,
          ((H.neighborFinset x ∩ H.neighborFinset v).card : ℝ) *
            ((H.neighborFinset x ∩ outsideClosedNhd G v).card : ℝ) := by
    have hcast : ((H.degree v * H.edgeFinset.card : ℕ) : ℝ) ≤
        ((H.degree v * (H.degree v * ((SimpleGraph.toSubgraph H hle).oreDegree - H.degree v)) +
          ∑ x ∈ outsideClosedNhd G v ∩ X,
            (H.neighborFinset x ∩ H.neighborFinset v).card *
              (H.neighborFinset x ∩ outsideClosedNhd G v).card : ℕ) : ℝ) := by
      exact_mod_cast hcomb_nat
    simpa [Nat.cast_sub hΔ_le_σ] using hcast
  rw [← mul_le_mul_iff_right₀ hΔ_pos]
  calc
    (H.degree v : ℝ) * (H.edgeFinset.card : ℝ)
      ≤ (H.degree v : ℝ) * ((H.degree v : ℝ) *
            (((SimpleGraph.toSubgraph H hle).oreDegree : ℝ) - (H.degree v : ℝ))) +
          ∑ x ∈ outsideClosedNhd G v ∩ X,
            ((H.neighborFinset x ∩ H.neighborFinset v).card : ℝ) *
              ((H.neighborFinset x ∩ outsideClosedNhd G v).card : ℝ) := hcomb_real
    _ = (H.degree v : ℝ) *
          ((H.degree v : ℝ) * (((SimpleGraph.toSubgraph H hle).oreDegree : ℝ) - (H.degree v : ℝ)) +
            (1 / (H.degree v : ℝ)) *
              ∑ x ∈ outsideClosedNhd G v ∩ X,
                ((H.neighborFinset x ∩ H.neighborFinset v).card : ℝ) *
                  ((H.neighborFinset x ∩ outsideClosedNhd G v).card : ℝ)) := by
        have hne_zero : (H.degree v : ℝ) ≠ 0 := hΔ_pos.ne'
        field_simp

/-- Cross-neighborhood sum estimate `(2.6)`: for any vertex `v` and any set `S : Finset W`,
`∑_{x ∈ S} #(N_H(x) ∩ N_H(v)) ≤ deg_H(v) * Δ(H)` (equal to `deg_H(v)^2` when `deg_H(v) = Δ(H)`). -/
theorem sum_nhdInter_le_degree_mul_maxDegree (H : SimpleGraph W) [DecidableRel H.Adj]
    (v : W) (S : Finset W) :
    ∑ x ∈ S, (H.neighborFinset x ∩ H.neighborFinset v).card ≤ H.degree v * H.maxDegree := by
  let A := H.neighborFinset v
  have h1 : ∀ x ∈ S, (H.neighborFinset x ∩ A).card =
      ∑ a ∈ A, if H.Adj a x then 1 else 0 := by
    intro x _
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext a
    simp only [Finset.mem_inter, H.mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun ⟨h, ha⟩ ↦ ⟨ha, h.symm⟩, fun ⟨ha, h⟩ ↦ ⟨h.symm, ha⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  calc
    ∑ a ∈ A, ∑ x ∈ S, (if H.Adj a x then 1 else 0)
      ≤ ∑ a ∈ A, H.degree a := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [Finset.sum_boole, Nat.cast_id, ← H.card_neighborFinset_eq_degree a]
        exact Finset.card_le_card fun x hx ↦
          (H.mem_neighborFinset a x).mpr (Finset.mem_filter.mp hx).2
    _ ≤ A.card * H.maxDegree := by
        simpa using Finset.sum_le_card_nsmul A _ H.maxDegree fun a _ ↦ H.degree_le_maxDegree a
    _ = H.degree v * H.maxDegree := by rw [H.card_neighborFinset_eq_degree v]

/-- Inductive residual degree sum estimate `(2.7)`: if the induced subgraph `F = H[B]` on
`B = outsideClosedNhd G v` satisfies `|E(F)| ≤ β* σ_{G[B]}(F)^2` and `v` has `deg_H(v) ≥ 1`, then
`∑_{x ∈ B ∩ X} #(N_H(x) ∩ B) ≤ β* (σ_G(H) - deg_H(v))^2`. -/
theorem sum_inducedDegree_le_betaStar_mul_sub_sq {G H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hle : H ≤ G)
    (hsc : (SimpleGraph.toSubgraph H hle).IsStrongClique)
    {X Y : Finset W} (hdisj : Disjoint X Y)
    (hbip : ∀ ⦃u w : W⦄, H.Adj u w → (u ∈ X ∧ w ∈ Y) ∨ (u ∈ Y ∧ w ∈ X))
    (v : W) (hΔ : 1 ≤ H.degree v)
    (hrec : ((H.induce (outsideClosedNhd G v : Set W)).edgeSet.ncard : ℝ) ≤
      betaStar * ((SimpleGraph.toSubgraph (H.induce (outsideClosedNhd G v : Set W))
        (induce_mono hle (outsideClosedNhd G v : Set W))).oreDegree : ℝ) ^ 2) :
    (∑ x ∈ outsideClosedNhd G v ∩ X,
        ((H.neighborFinset x ∩ outsideClosedNhd G v).card : ℝ)) ≤
      betaStar * (((SimpleGraph.toSubgraph H hle).oreDegree : ℝ) - (H.degree v : ℝ)) ^ 2 := by
  obtain ⟨hFX, _⟩ := ncard_edgeSet_induce_bipartite H hdisj hbip (outsideClosedNhd G v)
  have hsum_eq : (∑ x ∈ outsideClosedNhd G v ∩ X,
      ((H.neighborFinset x ∩ outsideClosedNhd G v).card : ℝ)) =
      ((H.induce (outsideClosedNhd G v : Set W)).edgeSet.ncard : ℝ) := by
    exact_mod_cast hFX.symm
  have hΔ_le_σ : H.degree v ≤ (SimpleGraph.toSubgraph H hle).oreDegree :=
    (degree_lt_oreDegree_of_pos hle hΔ).le
  have horeB := oreDegree_induced_outsideClosedNhd_le hle hsc v
  have horeB_real : ((SimpleGraph.toSubgraph (H.induce (outsideClosedNhd G v : Set W))
      (induce_mono hle (outsideClosedNhd G v : Set W))).oreDegree : ℝ) ≤
      ((SimpleGraph.toSubgraph H hle).oreDegree : ℝ) - (H.degree v : ℝ) := by
    have hc : ((SimpleGraph.toSubgraph (H.induce (outsideClosedNhd G v : Set W))
        (induce_mono hle (outsideClosedNhd G v : Set W))).oreDegree : ℝ) ≤
        (((SimpleGraph.toSubgraph H hle).oreDegree - H.degree v : ℕ) : ℝ) := by
      exact_mod_cast horeB
    simpa [Nat.cast_sub hΔ_le_σ] using hc
  have hsq_le : ((SimpleGraph.toSubgraph (H.induce (outsideClosedNhd G v : Set W))
      (induce_mono hle (outsideClosedNhd G v : Set W))).oreDegree : ℝ) ^ 2 ≤
      (((SimpleGraph.toSubgraph H hle).oreDegree : ℝ) - (H.degree v : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) horeB_real 2
  rw [hsum_eq]
  exact hrec.trans (mul_le_mul_of_nonneg_left hsq_le betaStar_nonneg)

end SpanningHelpers

/-! ### Strong Induction on Edge Count and Main Theorems -/

/-- Strong-inductive engine on spanning subgraphs `H ≤ G`: for every integer `m ≥ 0` and every
finite spanning bipartite strong clique `H ≤ G` with `|E(H)| ≤ m`, `|E(H)| ≤ β* σ_G(H)^2`. -/
private lemma spanning_bipartite_strongClique_ind :
    ∀ (m : ℕ) {W : Type*} [Finite W] (G H : SimpleGraph W) (hle : H ≤ G),
      H.IsBipartite →
      (SimpleGraph.toSubgraph H hle).IsStrongClique →
      H.edgeSet.ncard ≤ m →
      (H.edgeSet.ncard : ℝ) ≤ betaStar * ((SimpleGraph.toSubgraph H hle).oreDegree : ℝ) ^ 2
  | 0, W, _, G, H, hle, _, _, hm => by
    have hm0 : H.edgeSet.ncard = 0 := Nat.eq_zero_of_le_zero hm
    rw [hm0]
    simp only [Nat.cast_zero]
    exact mul_nonneg betaStar_nonneg (sq_nonneg _)
  | m + 1, W, _, G, H, hle, hbip, hsc, hm => by
    classical
    cases nonempty_fintype W
    have hncard_eq : H.edgeSet.ncard = H.edgeFinset.card := by
      rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hncard_eq]
    rcases lt_or_ge H.edgeFinset.card 2 with hlt2 | hge2
    · interval_cases hc : H.edgeFinset.card
      · simp only [Nat.cast_zero]
        exact mul_nonneg betaStar_nonneg (sq_nonneg _)
      · have hne_edge : (SimpleGraph.toSubgraph H hle).edgeSet.Nonempty := by
          obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < H.edgeFinset.card)
          have heH : e ∈ H.edgeSet := H.mem_edgeFinset.mp he
          induction e using Sym2.ind with
          | _ u w => exact ⟨s(u, w), Subgraph.mem_edgeSet.mpr (H.mem_edgeSet.mp heH)⟩
        have hσ2 : 2 ≤ (SimpleGraph.toSubgraph H hle).oreDegree :=
          (SimpleGraph.toSubgraph H hle).two_le_oreDegree_of_nonempty hne_edge
        have hσ_real : (2 : ℝ) ≤ ((SimpleGraph.toSubgraph H hle).oreDegree : ℝ) := by
          exact_mod_cast hσ2
        have hsq4 : (4 : ℝ) ≤ ((SimpleGraph.toSubgraph H hle).oreDegree : ℝ) ^ 2 := by nlinarith
        have hβ : (1 / 4 : ℝ) < betaStar := quarter_lt_betaStar
        have hmul := mul_le_mul_of_nonneg_left hsq4 betaStar_nonneg
        simp only [Nat.cast_one]
        linarith
    · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < H.edgeFinset.card)
      have hne_W : Nonempty W := by
        induction e₀ using Sym2.ind with
        | _ u _ => exact ⟨u⟩
      obtain ⟨v, hv_deg⟩ := H.exists_maximal_degree_vertex
      have hmax : ∀ u : W, H.degree u ≤ H.degree v := fun u ↦
        hv_deg ▸ H.degree_le_maxDegree u
      have hΔ_pos_nat : 1 ≤ H.degree v := by
        by_contra! h0
        have hbot : H.maxDegree = 0 := by omega
        have hHbot : H = ⊥ := H.maxDegree_eq_zero_iff.mp hbot
        subst hHbot
        simp at he₀
      obtain ⟨X, Y, hdisj, _, hvX, hbipXY⟩ := exists_spanning_bipartition H hbip v
      let B := outsideClosedNhd G v
      let F := H.induce (B : Set W)
      let G_B := G.induce (B : Set W)
      let hleB : F ≤ G_B := induce_mono hle (B : Set W)
      obtain ⟨hbipF, hscF⟩ := induce_isBipartite_and_isStrongClique hle hbip hsc (B : Set W)
      have hF_lt_H : F.edgeSet.ncard < H.edgeFinset.card := by
        obtain ⟨hFX, _⟩ := ncard_edgeSet_induce_bipartite H hdisj hbipXY B
        rw [hFX, card_edgeFinset_eq_sum_left H hdisj hbipXY]
        have hBX_sub : B ∩ X ⊆ X.erase v := by
          intro x hx
          obtain ⟨hxB, hxX⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_erase.mpr ⟨(mem_outsideClosedNhd_iff.mp hxB).1, hxX⟩
        have hle_sum : ∑ x ∈ B ∩ X, (H.neighborFinset x ∩ B).card ≤
            ∑ x ∈ X.erase v, (H.neighborFinset x).card := by
          calc
            ∑ x ∈ B ∩ X, (H.neighborFinset x ∩ B).card
              ≤ ∑ x ∈ B ∩ X, (H.neighborFinset x).card :=
                Finset.sum_le_sum fun x _ ↦ Finset.card_le_card Finset.inter_subset_left
            _ ≤ ∑ x ∈ X.erase v, (H.neighborFinset x).card :=
                Finset.sum_le_sum_of_subset_of_nonneg hBX_sub fun _ _ _ ↦ Nat.zero_le _
        have herase_add : ∑ x ∈ X.erase v, (H.neighborFinset x).card +
            (H.neighborFinset v).card = ∑ x ∈ X, (H.neighborFinset x).card :=
          Finset.sum_erase_add X (fun x ↦ (H.neighborFinset x).card) hvX
        have hv_card : 1 ≤ (H.neighborFinset v).card := by
          rwa [H.card_neighborFinset_eq_degree v]
        omega
      have hF_le_m : F.edgeSet.ncard ≤ m := by
        rw [hncard_eq] at hm
        omega
      have hrec : (F.edgeSet.ncard : ℝ) ≤
          betaStar * ((SimpleGraph.toSubgraph F hleB).oreDegree : ℝ) ^ 2 :=
        spanning_bipartite_strongClique_ind m G_B F hleB hbipF hscF hF_le_m
      have hbound_H := card_edgeFinset_le_degree_mul_sub_add_sum_div hle hsc hdisj hvX
        hbipXY hmax hΔ_pos_nat
      have hsum_h_nat : ∑ x ∈ B ∩ X, (H.neighborFinset x ∩ H.neighborFinset v).card ≤
          H.degree v ^ 2 := by
        have hs := sum_nhdInter_le_degree_mul_maxDegree H v (B ∩ X)
        rwa [hv_deg, ← sq] at hs
      have hsum_h : (∑ x ∈ B ∩ X,
          ((H.neighborFinset x ∩ H.neighborFinset v).card : ℝ)) ≤
          (H.degree v : ℝ) ^ 2 := by
        exact_mod_cast hsum_h_nat
      have hsum_f : (∑ x ∈ B ∩ X, ((H.neighborFinset x ∩ B).card : ℝ)) ≤
          betaStar * (((SimpleGraph.toSubgraph H hle).oreDegree : ℝ) - (H.degree v : ℝ)) ^ 2 :=
        sum_inducedDegree_le_betaStar_mul_sub_sq hle hsc hdisj hbipXY v hΔ_pos_nat hrec
      have hhf_le : ∀ x ∈ B ∩ X,
          ((H.neighborFinset x ∩ H.neighborFinset v).card : ℝ) +
            ((H.neighborFinset x ∩ B).card : ℝ) ≤ (H.degree v : ℝ) := by
        intro x _
        have hA_disj_B : Disjoint (H.neighborFinset x ∩ H.neighborFinset v)
            (H.neighborFinset x ∩ B) := by
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          exact (mem_outsideClosedNhd_iff.mp (Finset.mem_inter.mp ha2).2).2
            (hle ((H.mem_neighborFinset v a).mp (Finset.mem_inter.mp ha1).2))
        have hnat : (H.neighborFinset x ∩ H.neighborFinset v).card +
            (H.neighborFinset x ∩ B).card ≤ H.degree v := by
          rw [← Finset.card_union_of_disjoint hA_disj_B]
          refine (Finset.card_le_card ?_).trans
            ((H.card_neighborFinset_eq_degree x).trans_le (hmax x))
          intro a ha
          rcases Finset.mem_union.mp ha with ha1 | ha2
          · exact (Finset.mem_inter.mp ha1).1
          · exact (Finset.mem_inter.mp ha2).1
        exact_mod_cast hnat
      have hΔ_lt_σ_nat : H.degree v < (SimpleGraph.toSubgraph H hle).oreDegree :=
        degree_lt_oreDegree_of_pos hle hΔ_pos_nat
      let Δr : ℝ := (H.degree v : ℝ)
      let σr : ℝ := ((SimpleGraph.toSubgraph H hle).oreDegree : ℝ)
      have hΔr_pos : 0 < Δr := Nat.cast_pos.mpr hΔ_pos_nat
      have hΔr_lt_σr : Δr < σr := Nat.cast_lt.mpr hΔ_lt_σ_nat
      let A_wt : ℝ := Δr ^ 2
      let B_wt : ℝ := betaStar * (σr - Δr) ^ 2
      have hA_wt_pos : 0 < A_wt := pow_pos hΔr_pos 2
      have hB_wt_nonneg : 0 ≤ B_wt := mul_nonneg betaStar_nonneg (sq_nonneg _)
      let p : ℝ := B_wt / (A_wt + B_wt)
      let q : ℝ := A_wt / (A_wt + B_wt)
      have hpq : p + q = 1 := opt_pq_add_eq_one hA_wt_pos hB_wt_nonneg
      have hterm_le : ∀ x ∈ B ∩ X,
          ((H.neighborFinset x ∩ H.neighborFinset v).card : ℝ) *
              ((H.neighborFinset x ∩ B).card : ℝ) / Δr ≤
            p ^ 2 * ((H.neighborFinset x ∩ H.neighborFinset v).card : ℝ) +
              q ^ 2 * ((H.neighborFinset x ∩ B).card : ℝ) := fun x hx ↦
        mul_div_Delta_le_sq_comb hΔr_pos hpq (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hhf_le x hx)
      have hsum_div_le :
          (1 / Δr) * ∑ x ∈ B ∩ X,
              ((H.neighborFinset x ∩ H.neighborFinset v).card : ℝ) *
                ((H.neighborFinset x ∩ B).card : ℝ) ≤
            Δr ^ 2 * betaStar * (σr - Δr) ^ 2 / (Δr ^ 2 + betaStar * (σr - Δr) ^ 2) := by
        have hdiv_eq : (1 / Δr) * ∑ x ∈ B ∩ X,
            ((H.neighborFinset x ∩ H.neighborFinset v).card : ℝ) *
              ((H.neighborFinset x ∩ B).card : ℝ) =
            ∑ x ∈ B ∩ X, ((H.neighborFinset x ∩ H.neighborFinset v).card : ℝ) *
              ((H.neighborFinset x ∩ B).card : ℝ) / Δr := by
          rw [one_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          ring
        rw [hdiv_eq]
        calc
          ∑ x ∈ B ∩ X, ((H.neighborFinset x ∩ H.neighborFinset v).card : ℝ) *
              ((H.neighborFinset x ∩ B).card : ℝ) / Δr
            ≤ ∑ x ∈ B ∩ X, (p ^ 2 * ((H.neighborFinset x ∩ H.neighborFinset v).card : ℝ) +
                q ^ 2 * ((H.neighborFinset x ∩ B).card : ℝ)) :=
              Finset.sum_le_sum hterm_le
          _ = p ^ 2 * (∑ x ∈ B ∩ X, ((H.neighborFinset x ∩ H.neighborFinset v).card : ℝ)) +
                q ^ 2 * (∑ x ∈ B ∩ X, ((H.neighborFinset x ∩ B).card : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ p ^ 2 * A_wt + q ^ 2 * B_wt :=
              add_le_add (mul_le_mul_of_nonneg_left hsum_h (sq_nonneg p))
                (mul_le_mul_of_nonneg_left hsum_f (sq_nonneg q))
          _ = A_wt * B_wt / (A_wt + B_wt) := opt_pq_comb hA_wt_pos hB_wt_nonneg
          _ = Δr ^ 2 * betaStar * (σr - Δr) ^ 2 / (Δr ^ 2 + betaStar * (σr - Δr) ^ 2) := by
              dsimp [A_wt, B_wt]
              ring
      calc
        (H.edgeFinset.card : ℝ)
          ≤ Δr * (σr - Δr) + (1 / Δr) * ∑ x ∈ B ∩ X,
              ((H.neighborFinset x ∩ H.neighborFinset v).card : ℝ) *
                ((H.neighborFinset x ∩ B).card : ℝ) := hbound_H
        _ ≤ Δr * (σr - Δr) +
              Δr ^ 2 * betaStar * (σr - Δr) ^ 2 / (Δr ^ 2 + betaStar * (σr - Δr) ^ 2) :=
            add_le_add le_rfl hsum_div_le
        _ ≤ betaStar * σr ^ 2 := step_bound_le_betaStar_mul_sq hΔr_pos hΔr_lt_σr

/-- **Optimal Quartic Bipartite Strong Clique Bound**: for any finite simple graph `G` and any
bipartite subgraph `H ≤ G` whose edge set forms a clique in `L(G)^{(2)}`,
`|E(H)| ≤ β* σ_G(H)^2`. -/
theorem ncard_edgeSet_le_betaStar_mul_oreDegree_sq {V : Type*} [Finite V]
    (G : SimpleGraph V) (H : G.Subgraph) (hbip : H.coe.IsBipartite)
    (hsc : H.IsStrongClique) :
    (H.edgeSet.ncard : ℝ) ≤ betaStar * (H.oreDegree : ℝ) ^ 2 := by
  cases nonempty_fintype H.verts
  let G₀ : SimpleGraph H.verts := G.induce H.verts
  let H₀ : SimpleGraph H.verts := H.toInducedSubgraph.spanningCoe
  have hle₀ : H₀ ≤ G₀ := H.toInducedSubgraph.spanningCoe_le
  have hsub_eq : SimpleGraph.toSubgraph H₀ hle₀ = H.toInducedSubgraph := by
    ext x y
    · simp
    · simp [H₀]
  have hspan : H.toInducedSubgraph.IsSpanning := by
    rw [Subgraph.isSpanning_iff, H.toInducedSubgraph_verts]
  have hbip₀ : H₀.IsBipartite := by
    have hbip_ind : H.toInducedSubgraph.coe.IsBipartite :=
      (H.isBipartite_coe_toInducedSubgraph).mpr hbip
    exact hbip_ind.of_hom (H.toInducedSubgraph.spanningCoeEquivCoeOfSpanning hspan).toHom
  have hsc₀ : (SimpleGraph.toSubgraph H₀ hle₀).IsStrongClique := by
    rw [hsub_eq]
    exact hsc.toInducedSubgraph
  have hedge_eq : H₀.edgeSet = H.toInducedSubgraph.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y => simp [H₀]
  have hstep₀ : (H₀.edgeSet.ncard : ℝ) ≤
      betaStar * ((SimpleGraph.toSubgraph H₀ hle₀).oreDegree : ℝ) ^ 2 :=
    spanning_bipartite_strongClique_ind H₀.edgeSet.ncard G₀ H₀ hle₀ hbip₀ hsc₀ le_rfl
  rw [hedge_eq, H.ncard_edgeSet_toInducedSubgraph, hsub_eq] at hstep₀
  have hore_le : (H.toInducedSubgraph.oreDegree : ℝ) ≤ (H.oreDegree : ℝ) :=
    Nat.cast_le.mpr H.oreDegree_toInducedSubgraph_le
  have hsq_le : (H.toInducedSubgraph.oreDegree : ℝ) ^ 2 ≤ (H.oreDegree : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hore_le 2
  exact hstep₀.trans (mul_le_mul_of_nonneg_left hsq_le betaStar_nonneg)

/-- **Explicit Rational Bipartite Strong Clique Bound**: for any finite simple graph `G` and any
bipartite subgraph `H ≤ G` whose edge set forms a clique in `L(G)^{(2)}`,
`|E(H)| ≤ (620 / 1987) σ_G(H)^2`. -/
theorem ncard_edgeSet_le_620_div_1987_mul_oreDegree_sq {V : Type*} [Finite V]
    (G : SimpleGraph V) (H : G.Subgraph) (hbip : H.coe.IsBipartite)
    (hsc : H.IsStrongClique) :
    (H.edgeSet.ncard : ℝ) ≤ (620 / 1987 : ℝ) * (H.oreDegree : ℝ) ^ 2 :=
  (ncard_edgeSet_le_betaStar_mul_oreDegree_sq G H hbip hsc).trans
    (mul_le_mul_of_nonneg_right betaStar_le_620_div_1987 (sq_nonneg _))

/-! ### Intended-Domain Witness on `K_{2,2} ≅ C_4` -/

/-- Non-degenerate intended-domain witness: the complete bipartite graph `K_{2,2}` (`C_4`) as a
spanning subgraph of itself is bipartite, forms a strong clique with `4` edges and Ore-degree `4`,
and satisfies `4 < β* * 4^2 ≤ (620 / 1987) * 4^2`. -/
theorem completeBipartiteTwo_bipartite_strongClique_witness :
    let G := completeBipartiteGraph (Fin 2) (Fin 2)
    let H := (⊤ : G.Subgraph)
    H.coe.IsBipartite ∧
      H.IsStrongClique ∧
      H.edgeSet.ncard = 4 ∧
      H.oreDegree = 4 ∧
      (H.edgeSet.ncard : ℝ) < betaStar * (H.oreDegree : ℝ) ^ 2 := by
  classical
  intro G H
  have hspan : H.IsSpanning := by simp [H, Subgraph.isSpanning_iff]
  have hbip : H.coe.IsBipartite := by
    have hG : G.IsBipartite := IsBipartite.completeBipartiteGraph (Fin 2) (Fin 2)
    have hiso : G ≃g H.coe := H.spanningCoeEquivCoeOfSpanning hspan
    exact hG.of_hom hiso.symm.toHom
  have hsc : H.IsStrongClique := by
    refine Subgraph.isStrongClique_of_adj fun u₁ v₁ u₂ v₂ h₁ h₂ ↦ ?_
    simp only [H, Subgraph.top_adj, G, completeBipartiteGraph_adj] at h₁ h₂
    rcases h₁ with ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩ <;> rcases h₂ with ⟨hu₂, hv₂⟩ | ⟨hu₂, hv₂⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hu₁, hv₂⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hu₁, hu₂⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv₁, hv₂⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hv₁, hu₂⟩)))))))
  have hedge : H.edgeSet.ncard = 4 := by
    rw [Subgraph.edgeSet_top]
    let S : Finset (Sym2 (Fin 2 ⊕ Fin 2)) :=
      {s(Sum.inl 0, Sum.inr 0), s(Sum.inl 0, Sum.inr 1),
       s(Sum.inl 1, Sum.inr 0), s(Sum.inl 1, Sum.inr 1)}
    have heq : G.edgeSet = (S : Set (Sym2 (Fin 2 ⊕ Fin 2))) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
          simp [S, G]
    rw [heq, Set.ncard_coe_finset]
    decide
  have hdeg : ∀ u : Fin 2 ⊕ Fin 2, Nat.card (G.neighborSet u) = 2 := by
    intro u
    let Nu : Finset (Fin 2 ⊕ Fin 2) :=
      match u with
      | Sum.inl _ => {Sum.inr 0, Sum.inr 1}
      | Sum.inr _ => {Sum.inl 0, Sum.inl 1}
    have heq : G.neighborSet u = (Nu : Set (Fin 2 ⊕ Fin 2)) := by
      ext w
      rcases u with a | a <;> rcases w with b | b <;> fin_cases a <;> fin_cases b <;>
        simp [Nu, G, SimpleGraph.neighborSet]
    rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rcases u with a | a <;> fin_cases a <;> decide
  have hore : H.oreDegree = 4 := by
    refine le_antisymm ?_ ?_
    · rw [Subgraph.oreDegree_le_iff]
      intro x y _
      rw [hdeg x, hdeg y]
    · have hadj0 : H.Adj (Sum.inl 0) (Sum.inr 0) := by
        simp [H, G]
      have hle := H.le_oreDegree_of_adj hadj0
      rw [hdeg, hdeg] at hle
      exact hle
  refine ⟨hbip, hsc, hedge, hore, ?_⟩
  rw [hedge, hore]
  have hβ : (1 / 4 : ℝ) < betaStar := quarter_lt_betaStar
  norm_num
  linarith

end Papers.arxiv_2607_02698
