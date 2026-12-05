module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Aubian, Luis Kuffner,
   "(Claw, C_3)-free Digraphs with Unbounded Dichromatic Number", arXiv:2602.08736 (v1),
   https://arxiv.org/abs/2602.08736v1. Original paper copyright (c) 2026 Guillaume Aubian,
   Luis Kuffner, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Chessboard.Basic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import PaperLib.Combinatorics.Ramsey.VanDerWaerden

/-!
# Claw-Freeness of Line and Rook Graphs and Monochromatic Axis-Parallel Squares

This module formalizes the structural graph-theoretic and Ramsey-theoretic foundations for
Guillaume Aubian and Luis Kuffner, *(Claw, $\vec{C}_3$)-free Digraphs with Unbounded Dichromatic
Number* (`arXiv:2602.08736v1`, `main.tex`), proved in Lean with
standard Lean axioms:

1. **Claw-freeness of line graphs**: For any simple graph $G$, its line graph $L(G)$ is claw-free
   (`Papers.arxiv_2602_08736.isClawFree_lineGraph`), because the neighborhood in $L(G)$ of any
   edge $e_0 = xy$ is covered by the two cliques of edges incident to $x$ and edges incident to $y$.
2. **Absence of induced oriented claws in orientations of claw-free graphs**: If $G$ is claw-free,
   $D$ is an orientation of $G$, and $S$ is any orientation of $K_{1,3}$
   (`completeBipartiteGraph (Fin 1) (Fin 3)`), then $D$ contains no induced subdigraph isomorphic
   to $S$ (`Papers.arxiv_2602_08736.not_exists_induce_iso_of_isClawFree`).
3. **Rook graphs as line graphs of $K_{N,N}$, claw-freeness, and triangles**: The $N \times N$ rook
   graph `rookGraph (squareBoard N)` is canonically isomorphic to the line graph of $K_{N,N}$
   (`Papers.arxiv_2602_08736.rookGraphIsoLineGraphCompleteBipartite`) and hence is claw-free
   (`Papers.arxiv_2602_08736.isClawFree_rookGraph_squareBoard`); more generally, `rookGraph B` is
   claw-free on any board $B \subseteq \mathbb{Z} \times \mathbb{Z}$
   (`Papers.arxiv_2602_08736.isClawFree_rookGraph`), and every triangle in `rookGraph B` lies
   entirely in a single column (`fst` equal) or a single row (`snd` equal)
   (`Papers.arxiv_2602_08736.rookGraph_triangle_same_fst_or_same_snd`).
4. **Monochromatic axis-parallel squares via Gallai--Witt**: For every finite color palette $\kappa$
   (and in particular `Fin k`), there exists $N \ge 1$ such that every coloring of
   `squareBoard N` ($[1, N]^2$) admits a monochromatic axis-parallel square
   $(x, y), (x + t, y), (x, y + t), (x + t, y + t)$ with $x, y, t > 0$
   (`Papers.arxiv_2602_08736.exists_monochromatic_axisParallelSquare`,
   `Papers.arxiv_2602_08736.exists_monochromatic_axisParallelSquare_fin`).

## Main declarations

- `Papers.arxiv_2602_08736.isClawFree_lineGraph`: the line graph of every simple graph is
  claw-free.
- `Papers.arxiv_2602_08736.not_exists_induce_iso_of_isClawFree`: orientations of claw-free graphs
  exclude every orientation of $K_{1,3}$ as an induced subdigraph.
- `Papers.arxiv_2602_08736.rookGraphIsoLineGraphCompleteBipartite`,
  `Papers.arxiv_2602_08736.rookGraphIsoLineGraphCompleteBipartite_def`,
  `Papers.arxiv_2602_08736.rookGraphIsoLineGraphCompleteBipartite_apply`,
  `Papers.arxiv_2602_08736.rookGraphIsoLineGraphCompleteBipartite_symm_apply_mk`: canonical graph
  isomorphism `rookGraph (squareBoard N) ≃g (completeBipartiteGraph (Fin N) (Fin N)).lineGraph` and
  its evaluation lemmas.
- `Papers.arxiv_2602_08736.isClawFree_rookGraph_squareBoard`,
  `Papers.arxiv_2602_08736.isClawFree_rookGraph`: claw-freeness of `rookGraph (squareBoard N)` and
  of `rookGraph B` for arbitrary $B \subseteq \mathbb{Z} \times \mathbb{Z}$.
- `Papers.arxiv_2602_08736.rookGraph_triangle_same_fst_or_same_snd`: every triangle in a rook
  graph has all three vertices sharing their first coordinate or sharing their second coordinate.
- `Papers.arxiv_2602_08736.exists_monochromatic_axisParallelSquare`,
  `Papers.arxiv_2602_08736.exists_monochromatic_axisParallelSquare_fin`: existence of
  monochromatic axis-parallel squares in $[1, N]^2$ for $N$ sufficiently large via the finitary
  Gallai--Witt theorem.

## Source correspondence

- `main.tex`, Section 1 (line 40) & Section 2 (line 48):
  - Line graphs are claw-free and $R_N \cong L(K_{N,N})$:
    `Papers.arxiv_2602_08736.isClawFree_lineGraph`,
    `Papers.arxiv_2602_08736.rookGraphIsoLineGraphCompleteBipartite`,
    `Papers.arxiv_2602_08736.isClawFree_rookGraph_squareBoard`,
    `Papers.arxiv_2602_08736.isClawFree_rookGraph`.
  - Orientations of claw-free graphs avoid every oriented $K_{1,3}$ as an induced subdigraph:
    `Papers.arxiv_2602_08736.not_exists_induce_iso_of_isClawFree`.
- `main.tex`, Section 2, Proposition 1 proof (line 54):
  - Every triangle in a rook graph is contained in a single row or column:
    `Papers.arxiv_2602_08736.rookGraph_triangle_same_fst_or_same_snd`.
- `main.tex`, Section 2, Theorem 1 proof (line 74):
  - Monochromatic axis-parallel squares in $k$-colorings of $[1, N]^2$ by the Gallai--Witt theorem:
    `Papers.arxiv_2602_08736.exists_monochromatic_axisParallelSquare`,
    `Papers.arxiv_2602_08736.exists_monochromatic_axisParallelSquare_fin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_08736

open Combinatorics.Chessboard

/-! ### 1. Claw-freeness of line graphs -/

/-- The line graph `G.lineGraph` of any simple graph `G` is claw-free: for every edge `e₀` with
endpoints `x` and `y`, its neighborhood in `G.lineGraph` is covered by the two cliques of edges
incident to `x` and edges incident to `y`. -/
theorem isClawFree_lineGraph {V : Type*} (G : SimpleGraph V) : G.lineGraph.IsClawFree := by
  rw [SimpleGraph.isClawFree_def]
  rintro ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | h x y =>
    let C : Bool → Set G.edgeSet := fun b ↦
      if b then {e : G.edgeSet | x ∈ (e : Sym2 V)} else {e : G.edgeSet | y ∈ (e : Sym2 V)}
    have hC : ∀ b : Bool, G.lineGraph.IsClique (C b) := by
      intro b e₁ he₁ e₂ he₂ hne
      cases b
      · exact SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, y, he₁, he₂⟩
      · exact SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, x, he₁, he₂⟩
    have hsub : G.lineGraph.neighborSet ⟨s(x, y), he₀⟩ ⊆ ⋃ b : Bool, C b := by
      intro e he
      obtain ⟨_, w, hw₀, hwe⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp he
      rcases Sym2.mem_iff.mp hw₀ with rfl | rfl
      · exact Set.mem_iUnion.mpr ⟨true, hwe⟩
      · exact Set.mem_iUnion.mpr ⟨false, hwe⟩
    exact SimpleGraph.indepSetFreeOn_neighborSet_of_subset_iUnion_isClique hC hsub

/-! ### 2. Orientations of claw-free graphs exclude oriented claws -/

/-- If `G` is a claw-free simple graph, `D` is an orientation of `G`, and `S` is any orientation
of the claw `completeBipartiteGraph (Fin 1) (Fin 3)`, then `D` contains no induced subdigraph
isomorphic to `S`. -/
theorem not_exists_induce_iso_of_isClawFree {V : Type*} {G : SimpleGraph V}
    {D : Digraph V} {S : Digraph (Fin 1 ⊕ Fin 3)} (hG : G.IsClawFree)
    (hD : D.IsOrientationOf G)
    (hS : S.IsOrientationOf (completeBipartiteGraph (Fin 1) (Fin 3))) :
    ¬ ∃ X : Set V, Nonempty (S.Iso (D.induce X)) := by
  rintro ⟨X, ⟨φ⟩⟩
  let v₀ : V := (φ (Sum.inl 0)).1
  let f : Fin 3 ↪ V :=
    ⟨fun i ↦ (φ (Sum.inr i)).1, fun i j hij ↦ Sum.inr_injective (φ.injective (Subtype.ext hij))⟩
  let t : Finset V := Finset.univ.map f
  have hsub : (t : Set V) ⊆ G.neighborSet v₀ := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    have hadjK : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (Sum.inl 0) (Sum.inr i) := by simp
    rcases hS.adj_or_adj_of_adj hadjK with h0i | hi0
    · exact hD.adj_of_adj (Digraph.induce_adj.mp (φ.map_rel_iff.mpr h0i))
    · exact (hD.adj_of_adj (Digraph.induce_adj.mp (φ.map_rel_iff.mpr hi0))).symm
  have hindep : G.IsIndepSet (t : Set V) := by
    intro u hu w hw _ hadj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
    have hnotK :
        ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (Sum.inr i) (Sum.inr j) := by simp
    rcases hD.adj_or_adj_of_adj hadj with hij | hji
    · have hijS : S.Adj (Sum.inr i) (Sum.inr j) := φ.map_rel_iff.mp (Digraph.induce_adj.mpr hij)
      exact hnotK (hS.adj_of_adj hijS)
    · have hjiS : S.Adj (Sum.inr j) (Sum.inr i) := φ.map_rel_iff.mp (Digraph.induce_adj.mpr hji)
      exact hnotK (hS.adj_of_adj hjiS).symm
  exact (SimpleGraph.isClawFree_iff G).mp hG v₀ t hsub ⟨hindep, by simp [t]⟩

/-! ### 3. Rook graphs as line graphs of $K_{N,N}$, claw-freeness, and triangles -/

section RookLineGraphAndTriangles

private lemma rookToBipartiteEdge_bijective (N : ℕ) :
    Function.Bijective (fun u : squareBoard N ↦
      (⟨s(Sum.inl (rectBoardEquivFin N N u).1, Sum.inr (rectBoardEquivFin N N u).2),
        by simp⟩ : (completeBipartiteGraph (Fin N) (Fin N)).edgeSet)) := by
  constructor
  · intro u v huv
    have hsym :
        s(Sum.inl (rectBoardEquivFin N N u).1, Sum.inr (rectBoardEquivFin N N u).2) =
          s(Sum.inl (rectBoardEquivFin N N v).1, Sum.inr (rectBoardEquivFin N N v).2) :=
      Subtype.ext_iff.mp huv
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hpq : rectBoardEquivFin N N u = rectBoardEquivFin N N v :=
        Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      exact Subtype.ext (Subtype.ext_iff.mp ((rectBoardEquivFin N N).injective hpq))
    · exact absurd h1 Sum.inl_ne_inr
  · rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | h a b =>
      have hadj : (completeBipartiteGraph (Fin N) (Fin N)).Adj a b :=
        (completeBipartiteGraph (Fin N) (Fin N)).mem_edgeSet.mp hs
      cases a with
      | inl i =>
        cases b with
        | inl _ => simp at hadj
        | inr j =>
          let u : squareBoard N := ⟨((rectBoardEquivFin N N).symm (i, j)).1,
            by rw [squareBoard_eq_rectBoard]; exact ((rectBoardEquivFin N N).symm (i, j)).2⟩
          have hu_eq : rectBoardEquivFin N N u = (i, j) :=
            (rectBoardEquivFin N N).apply_symm_apply (i, j)
          refine ⟨u, Subtype.ext ?_⟩
          dsimp only
          rw [hu_eq]
      | inr j =>
        cases b with
        | inl i =>
          let u : squareBoard N := ⟨((rectBoardEquivFin N N).symm (i, j)).1,
            by rw [squareBoard_eq_rectBoard]; exact ((rectBoardEquivFin N N).symm (i, j)).2⟩
          have hu_eq : rectBoardEquivFin N N u = (i, j) :=
            (rectBoardEquivFin N N).apply_symm_apply (i, j)
          refine ⟨u, Subtype.ext ?_⟩
          dsimp only
          rw [hu_eq]
          exact Sym2.eq_swap
        | inr _ => simp at hadj

/-- Canonical bundled graph isomorphism identifying the $N \times N$ rook graph
`rookGraph (squareBoard N)` with the line graph of the complete bipartite graph $K_{N,N}$
(`(completeBipartiteGraph (Fin N) (Fin N)).lineGraph`), sending `u : squareBoard N` with
`rectBoardEquivFin N N u = (i, j)` to the edge `s(Sum.inl i, Sum.inr j)`. -/
noncomputable def rookGraphIsoLineGraphCompleteBipartite (N : ℕ) :
    rookGraph (squareBoard N) ≃g (completeBipartiteGraph (Fin N) (Fin N)).lineGraph where
  toEquiv := Equiv.ofBijective
    (fun u : squareBoard N ↦
      (⟨s(Sum.inl (rectBoardEquivFin N N u).1, Sum.inr (rectBoardEquivFin N N u).2),
        by simp⟩ : (completeBipartiteGraph (Fin N) (Fin N)).edgeSet))
    (rookToBipartiteEdge_bijective N)
  map_rel_iff' {u v} := by
    rw [SimpleGraph.lineGraph_adj_iff_exists, rookGraph_adj, rookAdj_def]
    let e := Equiv.ofBijective
      (fun w : squareBoard N ↦
        (⟨s(Sum.inl (rectBoardEquivFin N N w).1, Sum.inr (rectBoardEquivFin N N w).2),
          by simp⟩ : (completeBipartiteGraph (Fin N) (Fin N)).edgeSet))
      (rookToBipartiteEdge_bijective N)
    have hne : e u ≠ e v ↔ u.1 ≠ v.1 := by
      rw [ne_eq, e.injective.eq_iff, Subtype.ext_iff, ← ne_eq]
    change (e u ≠ e v ∧
        ∃ w : Fin N ⊕ Fin N, w ∈ (e u : Sym2 (Fin N ⊕ Fin N)) ∧
          w ∈ (e v : Sym2 (Fin N ⊕ Fin N))) ↔
      u.1 ≠ v.1 ∧ (u.1.1 = v.1.1 ∨ u.1.2 = v.1.2)
    rw [hne]
    refine and_congr_right fun _ ↦ ?_
    have hu := mem_squareBoard_iff.mp u.2
    have hv := mem_squareBoard_iff.mp v.2
    have hp_eq : rectBoardEquivFin N N u = rookGraphSquareIso N u := rfl
    have hq_eq : rectBoardEquivFin N N v = rookGraphSquareIso N v := rfl
    have h1 : (rectBoardEquivFin N N u).1 = (rectBoardEquivFin N N v).1 ↔ u.1.1 = v.1.1 := by
      rw [hp_eq, hq_eq, rookGraphSquareIso_apply, rookGraphSquareIso_apply, Fin.ext_iff]
      dsimp only
      omega
    have h2 : (rectBoardEquivFin N N u).2 = (rectBoardEquivFin N N v).2 ↔ u.1.2 = v.1.2 := by
      rw [hp_eq, hq_eq, rookGraphSquareIso_apply, rookGraphSquareIso_apply, Fin.ext_iff]
      dsimp only
      omega
    change (∃ w : Fin N ⊕ Fin N,
        w ∈ s(Sum.inl (rectBoardEquivFin N N u).1, Sum.inr (rectBoardEquivFin N N u).2) ∧
          w ∈ s(Sum.inl (rectBoardEquivFin N N v).1, Sum.inr (rectBoardEquivFin N N v).2)) ↔
      u.1.1 = v.1.1 ∨ u.1.2 = v.1.2
    rw [← h1, ← h2]
    constructor
    · rintro ⟨w, hwu, hwv⟩
      rcases Sym2.mem_iff.mp hwu with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hwv with h | h
      · exact Or.inl (Sum.inl.inj h)
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · exact Or.inr (Sum.inr.inj h)
    · rintro (h | h)
      · exact ⟨Sum.inl (rectBoardEquivFin N N u).1, Sym2.mem_mk_left _ _,
          h ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨Sum.inr (rectBoardEquivFin N N u).2, Sym2.mem_mk_right _ _,
          h ▸ Sym2.mem_mk_right _ _⟩

/-- Definitional formula for `Papers.arxiv_2602_08736.rookGraphIsoLineGraphCompleteBipartite`. -/
lemma rookGraphIsoLineGraphCompleteBipartite_def (N : ℕ) (u : squareBoard N) :
    rookGraphIsoLineGraphCompleteBipartite N u =
      ⟨s(Sum.inl (rectBoardEquivFin N N u).1, Sum.inr (rectBoardEquivFin N N u).2),
        by simp⟩ := by rfl

@[simp, grind =]
lemma rookGraphIsoLineGraphCompleteBipartite_apply {N : ℕ} (u : squareBoard N) :
    ((rookGraphIsoLineGraphCompleteBipartite N u :
        (completeBipartiteGraph (Fin N) (Fin N)).edgeSet) : Sym2 (Fin N ⊕ Fin N)) =
      s(Sum.inl (rectBoardEquivFin N N u).1, Sum.inr (rectBoardEquivFin N N u).2) := by rfl

@[simp, grind =]
lemma rookGraphIsoLineGraphCompleteBipartite_symm_apply_mk {N : ℕ} (i j : Fin N)
    (h : s(Sum.inl i, Sum.inr j) ∈ (completeBipartiteGraph (Fin N) (Fin N)).edgeSet) :
    ((rookGraphIsoLineGraphCompleteBipartite N).symm ⟨s(Sum.inl i, Sum.inr j), h⟩ : ℤ × ℤ) =
      ((i : ℤ) + 1, (j : ℤ) + 1) := by
  let u : squareBoard N := (rookGraphSquareIso N).symm (i, j)
  have hu_apply : rookGraphIsoLineGraphCompleteBipartite N u = ⟨s(Sum.inl i, Sum.inr j), h⟩ := by
    apply Subtype.ext
    rw [rookGraphIsoLineGraphCompleteBipartite_apply]
    have hcoord : rectBoardEquivFin N N u = (i, j) :=
      (rectBoardEquivFin N N).apply_symm_apply (i, j)
    rw [hcoord]
  rw [← hu_apply, RelIso.symm_apply_apply]
  exact rookGraphSquareIso_symm_apply (i, j)

/-- The $N \times N$ rook graph `rookGraph (squareBoard N)` is claw-free, as it is isomorphic to the
line graph of $K_{N,N}$. -/
theorem isClawFree_rookGraph_squareBoard (N : ℕ) : (rookGraph (squareBoard N)).IsClawFree :=
  (rookGraphIsoLineGraphCompleteBipartite N).isClawFree_iff.mpr (isClawFree_lineGraph _)

/-- For any board $B \subseteq \mathbb{Z} \times \mathbb{Z}$, the rook graph `rookGraph B` is
claw-free: every vertex neighborhood is covered by its column clique and its row clique. -/
theorem isClawFree_rookGraph (B : Set (ℤ × ℤ)) : (rookGraph B).IsClawFree := by
  rw [SimpleGraph.isClawFree_def]
  intro u₀
  let C : Bool → Set B := fun b ↦
    if b then {u : B | u.1.1 = u₀.1.1} else {u : B | u.1.2 = u₀.1.2}
  have hC : ∀ b : Bool, (rookGraph B).IsClique (C b) := by
    intro b u hu v hv hne
    rw [rookGraph_adj, rookAdj_def]
    refine ⟨Subtype.coe_ne_coe.mpr hne, ?_⟩
    cases b
    · exact Or.inr (hu.trans hv.symm)
    · exact Or.inl (hu.trans hv.symm)
  have hsub : (rookGraph B).neighborSet u₀ ⊆ ⋃ b : Bool, C b := by
    intro u hu
    rcases (rookAdj_def _ _).mp (rookGraph_adj.mp hu) with ⟨_, h1 | h2⟩
    · exact Set.mem_iUnion.mpr ⟨true, h1.symm⟩
    · exact Set.mem_iUnion.mpr ⟨false, h2.symm⟩
  exact SimpleGraph.indepSetFreeOn_neighborSet_of_subset_iUnion_isClique hC hsub

/-- Every triangle in a rook graph `rookGraph B` is contained entirely in a single column
(`u.1.1 = v.1.1 ∧ v.1.1 = w.1.1`) or in a single row (`u.1.2 = v.1.2 ∧ v.1.2 = w.1.2`). -/
theorem rookGraph_triangle_same_fst_or_same_snd {B : Set (ℤ × ℤ)} {u v w : B}
    (huv : (rookGraph B).Adj u v) (hvw : (rookGraph B).Adj v w) (hwu : (rookGraph B).Adj w u) :
    (u.1.1 = v.1.1 ∧ v.1.1 = w.1.1) ∨ (u.1.2 = v.1.2 ∧ v.1.2 = w.1.2) := by
  rw [rookGraph_adj, rookAdj_def] at huv hvw hwu
  rcases huv.2 with h1 | h2 <;> rcases hvw.2 with h3 | h4 <;> rcases hwu.2 with h5 | h6 <;> omega

end RookLineGraphAndTriangles

/-! ### 4. Monochromatic axis-parallel squares via Gallai--Witt -/

section MonochromaticSquares

/-- By the two-dimensional finitary Gallai--Witt theorem, for every finite color palette `κ`, there
exists `N ≥ 1` such that every coloring `c : squareBoard N → κ` of `[1, N]²` admits a monochromatic
axis-parallel square `(x, y), (x + t, y), (x, y + t), (x + t, y + t)` in `squareBoard N` with
`0 < x`, `0 < y`, and `0 < t`. -/
theorem exists_monochromatic_axisParallelSquare {κ : Type*} [Finite κ] :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ c : squareBoard N → κ,
      ∃ (x y t : ℤ) (i : κ)
        (hxy : (x, y) ∈ squareBoard N)
        (hxty : (x + t, y) ∈ squareBoard N)
        (hxyt : (x, y + t) ∈ squareBoard N)
        (hxtyt : (x + t, y + t) ∈ squareBoard N),
        0 < x ∧ 0 < y ∧ 0 < t ∧
          c ⟨(x, y), hxy⟩ = i ∧
          c ⟨(x + t, y), hxty⟩ = i ∧
          c ⟨(x, y + t), hxyt⟩ = i ∧
          c ⟨(x + t, y + t), hxtyt⟩ = i := by
  classical
  let p00 : Fin 2 → ℕ := fun _ ↦ 0
  let p10 : Fin 2 → ℕ := fun r ↦ if r = 0 then 1 else 0
  let p01 : Fin 2 → ℕ := fun r ↦ if r = 0 then 0 else 1
  let p11 : Fin 2 → ℕ := fun _ ↦ 1
  let F : Finset (Fin 2 → ℕ) := {p00, p10, p01, p11}
  obtain ⟨N, hN, hbox⟩ := Combinatorics.exists_fin_mono_homothetic_copy (κ := κ) 2 F
  refine ⟨N, hN, fun c ↦ ?_⟩
  have hv_mem : ∀ v : Fin 2 → Fin N, ((v 0 : ℤ) + 1, (v 1 : ℤ) + 1) ∈ squareBoard N := fun v ↦ by
    rw [mem_squareBoard_iff]
    have h0 := (v 0).2
    have h1 := (v 1).2
    omega
  obtain ⟨a, d, i, hd, hmono⟩ := hbox (fun v ↦ c ⟨((v 0 : ℤ) + 1, (v 1 : ℤ) + 1), hv_mem v⟩)
  obtain ⟨h00, hc00⟩ := hmono p00 (by simp [F])
  obtain ⟨h10, hc10⟩ := hmono p10 (by simp [F])
  obtain ⟨h01, hc01⟩ := hmono p01 (by simp [F])
  obtain ⟨h11, hc11⟩ := hmono p11 (by simp [F])
  have ha0 : a 0 + d < N := by simpa [p11] using h11 0
  have ha1 : a 1 + d < N := by simpa [p11] using h11 1
  let x : ℤ := (a 0 : ℤ) + 1
  let y : ℤ := (a 1 : ℤ) + 1
  let t : ℤ := (d : ℤ)
  have hxy : (x, y) ∈ squareBoard N := by rw [mem_squareBoard_iff]; omega
  have hxty : (x + t, y) ∈ squareBoard N := by rw [mem_squareBoard_iff]; omega
  have hxyt : (x, y + t) ∈ squareBoard N := by rw [mem_squareBoard_iff]; omega
  have hxtyt : (x + t, y + t) ∈ squareBoard N := by rw [mem_squareBoard_iff]; omega
  refine ⟨x, y, t, i, hxy, hxty, hxyt, hxtyt, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · exact (congrArg c (Subtype.ext (Prod.ext (by dsimp [p00, x])
      (by dsimp [p00, y])))).trans hc00
  · exact (congrArg c (Subtype.ext (Prod.ext (by dsimp [p10, x, t]; omega)
      (by dsimp [p10, y])))).trans hc10
  · exact (congrArg c (Subtype.ext (Prod.ext (by dsimp [p01, x])
      (by dsimp [p01, y, t]; omega)))).trans hc01
  · exact (congrArg c (Subtype.ext (Prod.ext (by dsimp [p11, x, t]; omega)
      (by dsimp [p11, y, t]; omega)))).trans hc11

/-- Specialization of `Papers.arxiv_2602_08736.exists_monochromatic_axisParallelSquare` to
`k`-colorings valued in `Fin k`. -/
theorem exists_monochromatic_axisParallelSquare_fin (k : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ c : squareBoard N → Fin k,
      ∃ (x y t : ℤ) (i : Fin k)
        (hxy : (x, y) ∈ squareBoard N)
        (hxty : (x + t, y) ∈ squareBoard N)
        (hxyt : (x, y + t) ∈ squareBoard N)
        (hxtyt : (x + t, y + t) ∈ squareBoard N),
        0 < x ∧ 0 < y ∧ 0 < t ∧
          c ⟨(x, y), hxy⟩ = i ∧
          c ⟨(x + t, y), hxty⟩ = i ∧
          c ⟨(x, y + t), hxyt⟩ = i ∧
          c ⟨(x + t, y + t), hxtyt⟩ = i :=
  exists_monochromatic_axisParallelSquare

end MonochromaticSquares

end Papers.arxiv_2602_08736
