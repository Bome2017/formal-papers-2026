module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian M. Cioabă, LeLe Liu, Yi Wang,
   "Two-place Laplacian matching root integral variations are impossible", arXiv:2605.01760 (v1),
   https://arxiv.org/abs/2605.01760v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01760.PowerSums

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.EquivFin

/-!
# Impossibility of Two-Place Laplacian Matching Root Integral Variations

This module completes the formalization of Cioabă, Liu, and Wang (`arXiv:2605.01760v1`) under
standard Lean axioms: neighbor degree sums and neighbor degree-square sums, the edge-addition
variation formulas for the edge degree-product and cubic edge-degree invariants, the fourth- and
fifth-power root-variation identities, the two linear-quadratic relations on `S_u, S_v, T_u, T_v`
under two-place Laplacian matching root integral variation (LMRIV), the Cauchy–Schwarz lower bounds
and quadratic-completion contradiction settling the conjecture of Wang, Cui, and Cioabă, the
impossibility of one-place LMRIV on connected graphs, the multi-edge LMRIV predicate together with
its single-edge pattern classification and the multi-edge LMRIV conjecture, and a concrete
connected-graph witness on `Fin 3`.

## Main declarations

* `Papers.arxiv_2605_01760.neighborDegSum`,
  `Papers.arxiv_2605_01760.neighborDegSqSum`,
  `Papers.arxiv_2605_01760.edgeDegProdSum_sup_edge_sub`,
  `Papers.arxiv_2605_01760.edgeDegCubicSum_sup_edge_sub`:
  neighbor degree sum `S_w`, neighbor degree-square sum `T_w`, and exact edge-addition variations
  `\Delta B = B(G + uv) - B(G)` and `\Delta C = C(G + uv) - C(G)` for a non-edge `uv`.
* `Papers.arxiv_2605_01760.laplacianMatchingPowerSum_four_sup_edge_sub`,
  `Papers.arxiv_2605_01760.laplacianMatchingPowerSum_four_sub_of_roots_twoPlace_shift`,
  `Papers.arxiv_2605_01760.sq_add_sq_of_roots_twoPlace_shift`,
  `Papers.arxiv_2605_01760.cube_add_cube_of_roots_twoPlace_shift`,
  `Papers.arxiv_2605_01760.pow_four_add_pow_four_of_roots_twoPlace_shift`,
  `Papers.arxiv_2605_01760.laplacianMatchingPowerSum_five_sup_edge_sub`,
  `Papers.arxiv_2605_01760.laplacianMatchingPowerSum_five_sub_of_roots_twoPlace_shift`:
  combinatorial and root-shift expansions of `p_4(G + uv) - p_4(G)` and `p_5(G + uv) - p_5(G)`.
* `Papers.arxiv_2605_01760.neighborDegSum_add_of_isTwoPlaceLMRIV`,
  `Papers.arxiv_2605_01760.weighted_neighborDegSum_add_neighborDegSqSum_of_isTwoPlaceLMRIV`:
  the neighbor-sum identity `S_u + S_v = 2 a b + a + b` and weighted neighbor-square identity
  `(2 a + 3) S_u + (2 b + 3) S_v + T_u + T_v =`
  `3 a^2 b + 3 a b^2 + 8 a b + 2 a^2 + 2 b^2 + 4 a + 4 b` under two-place LMRIV.
* `Papers.arxiv_2605_01760.sq_neighborDegSum_le_degree_mul_neighborDegSqSum`,
  `Papers.arxiv_2605_01760.div_degree_sq_neighborDegSum_le_neighborDegSqSum`,
  `Papers.arxiv_2605_01760.quadratic_completion_twoPlaceLMRIV`,
  `Papers.arxiv_2605_01760.not_isTwoPlaceLMRIV`,
  `Papers.arxiv_2605_01760.not_isTwoPlaceLMRIVEdge`,
  `Papers.arxiv_2605_01760.not_isTwoPlaceLMRIVOrdered`,
  `Papers.arxiv_2605_01760.not_exists_roots_twoPlace_shift`:
  Cauchy–Schwarz bounds on neighbor degrees, exact completion of the square, and the main theorem
  that two-place LMRIV cannot occur when adding a non-edge to a connected graph.
* `Papers.arxiv_2605_01760.degree_eq_zero_of_isOnePlaceLMRIV`,
  `Papers.arxiv_2605_01760.not_isOnePlaceLMRIV`,
  `Papers.arxiv_2605_01760.IsMultiEdgeLMRIV`,
  `Papers.arxiv_2605_01760.isMultiEdgeLMRIV_singleton_iff`,
  `Papers.arxiv_2605_01760.not_isMultiEdgeLMRIV_of_card_eq_one`,
  `Papers.arxiv_2605_01760.MultiEdgeLMRIVConjecture`,
  `Papers.arxiv_2605_01760.multiEdgeLMRIVConjecture_iff_forall_fintype`:
  one-place LMRIV impossibility on connected graphs, multi-edge LMRIV, its `#F = 1` equivalence
  with one-place or two-place LMRIV, unconditional impossibility for `#F = 1`, and the general
  multi-edge LMRIV conjecture.
* `Papers.arxiv_2605_01760.pathGraphFinThree`,
  `Papers.arxiv_2605_01760.pathGraphFinThree_connected_and_nonEdge`:
  intended-domain connected non-vacuity witness `P_3` on `Fin 3`.

## Source correspondence

`LMRIV-wang0503.tex`, Sections 1 and 3:
* Section 1 (lines 109–110): `degree_eq_zero_of_isOnePlaceLMRIV`,
  `not_isOnePlaceLMRIV_of_degree_add_pos`, `not_isOnePlaceLMRIV`.
* `\label{conj:WCC}`, `\label{thm:main}` (lines 113–123, 262–400): `not_isTwoPlaceLMRIV`,
  `not_isTwoPlaceLMRIVEdge`, `not_isTwoPlaceLMRIVOrdered`, `not_exists_roots_twoPlace_shift`.
* Section 3 definitions (lines 268–272): `neighborDegSum`, `neighborDegSqSum`.
* `\label{eq:DeltaB}` (line 289): `edgeDegProdSum_sup_edge_sub`.
* `\label{eq:delta-p4-comb-expanded}` (lines 297–300):
  `laplacianMatchingPowerSum_four_sup_edge_sub`.
* `\label{eq:delta-p4-roots}` (lines 304–308):
  `laplacianMatchingPowerSum_four_sub_of_roots_twoPlace_shift`.
* `\label{eq:squaresum}`, `\label{eq:cubesum}` (lines 312–321):
  `sq_add_sq_of_roots_twoPlace_shift`, `cube_add_cube_of_roots_twoPlace_shift`,
  `laplacianMatchingPowerSum_four_sup_edge_sub_of_isTwoPlaceLMRIV`.
* `\label{claim-1}` (lines 275–323): `neighborDegSum_add_of_isTwoPlaceLMRIV`.
* `\label{eq:DeltaC}` (line 344): `edgeDegCubicSum_sup_edge_sub`.
* `\label{eq:delta-p5-comb-expanded}` (lines 353–360):
  `laplacianMatchingPowerSum_five_sup_edge_sub`.
* `\label{eq:delta-p5-roots-expanded}` (lines 363–381):
  `laplacianMatchingPowerSum_five_sub_of_roots_twoPlace_shift`,
  `pow_four_add_pow_four_of_roots_twoPlace_shift`,
  `laplacianMatchingPowerSum_five_sup_edge_sub_of_isTwoPlaceLMRIV`.
* `\label{claim-2}` (lines 325–383):
  `weighted_neighborDegSum_add_neighborDegSqSum_of_isTwoPlaceLMRIV`.
* Section 3 Cauchy–Schwarz & completion of the square (lines 385–400):
  `sq_neighborDegSum_le_degree_mul_neighborDegSqSum`,
  `div_degree_sq_neighborDegSum_le_neighborDegSqSum`, `quadratic_completion_twoPlaceLMRIV`.
* Section 3 multi-edge LMRIV & final conjecture (lines 403–422): `IsMultiEdgeLMRIV`,
  `isMultiEdgeLMRIV_singleton_iff`, `not_isMultiEdgeLMRIV_of_card_eq_one`,
  `MultiEdgeLMRIVConjecture`, `multiEdgeLMRIVConjecture_iff_forall_fintype`.

## Formalization Notes

None.
-/

public section

open scoped Finset Polynomial

namespace Papers.arxiv_2605_01760

/-! ### 1. Neighbor Degree Sums `S_w`, `T_w` and Edge-Addition Variations `\Delta B`, `\Delta C` -/

section NeighborDegreeSums

private lemma degree_eq_of_fintype {V : Type*} (G : SimpleGraph V) (v : V)
    (inst₁ inst₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v inst₁ = @SimpleGraph.degree V G v inst₂ := by
  congr 1; exact Subsingleton.elim inst₁ inst₂

private lemma neighborFinset_eq_of_fintype {V : Type*} (G : SimpleGraph V) (w : V)
    (inst₁ inst₂ : Fintype (G.neighborSet w)) :
    @SimpleGraph.neighborFinset V G w inst₁ = @SimpleGraph.neighborFinset V G w inst₂ := by
  congr 1; exact Subsingleton.elim inst₁ inst₂

/-- The neighbor degree sum `S_w = ∑_{x ∈ N_G(w)} d_G(x)` of a vertex `w` in a finite simple graph
`G`, defined without requiring decidable adjacency on `G`. -/
noncomputable def neighborDegSum {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) : ℝ :=
  let _ := Classical.decRel G.Adj
  ∑ x ∈ G.neighborFinset w, (G.degree x : ℝ)

theorem neighborDegSum_def {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) :
    neighborDegSum G w =
      (let _ := Classical.decRel G.Adj
      ∑ x ∈ G.neighborFinset w, (G.degree x : ℝ)) := by rfl

/-- Explicit `G.neighborFinset w` sum formula for `neighborDegSum G w` given
`[DecidableRel G.Adj]`. -/
theorem neighborDegSum_eq_sum_neighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V) :
    neighborDegSum G w = ∑ x ∈ G.neighborFinset w, (G.degree x : ℝ) := by
  rw [neighborDegSum_def, neighborFinset_eq_of_fintype G w _ _]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [degree_eq_of_fintype G x _ _]

@[simp]
theorem neighborDegSum_bot {V : Type*} [Fintype V] (w : V) :
    neighborDegSum (⊥ : SimpleGraph V) w = 0 := by
  rw [neighborDegSum_eq_sum_neighborFinset]; simp

/-- The neighbor degree-square sum `T_w = ∑_{x ∈ N_G(w)} d_G(x)^2` of a vertex `w` in a finite
simple graph `G`, defined without requiring decidable adjacency on `G`. -/
noncomputable def neighborDegSqSum {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) : ℝ :=
  let _ := Classical.decRel G.Adj
  ∑ x ∈ G.neighborFinset w, (G.degree x : ℝ) ^ 2

theorem neighborDegSqSum_def {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) :
    neighborDegSqSum G w =
      (let _ := Classical.decRel G.Adj
      ∑ x ∈ G.neighborFinset w, (G.degree x : ℝ) ^ 2) := by rfl

/-- Explicit `G.neighborFinset w` sum formula for `neighborDegSqSum G w` given
`[DecidableRel G.Adj]`. -/
theorem neighborDegSqSum_eq_sum_neighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V) :
    neighborDegSqSum G w = ∑ x ∈ G.neighborFinset w, (G.degree x : ℝ) ^ 2 := by
  rw [neighborDegSqSum_def, neighborFinset_eq_of_fintype G w _ _]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [degree_eq_of_fintype G x _ _]

@[simp]
theorem neighborDegSqSum_bot {V : Type*} [Fintype V] (w : V) :
    neighborDegSqSum (⊥ : SimpleGraph V) w = 0 := by
  rw [neighborDegSqSum_eq_sum_neighborFinset]; simp

private lemma degree_sup_edge_left {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj] :
    (G ⊔ SimpleGraph.edge u v).degree u = G.degree u + 1 := by
  let _ := Classical.decEq V
  let G' := G ⊔ SimpleGraph.edge u v
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  have hnb : G'.neighborFinset u = insert v (G.neighborFinset u) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, G', SimpleGraph.sup_adj,
      SimpleGraph.edge_adj]
    refine ⟨fun h ↦ h.elim Or.inr fun ⟨h1, _⟩ ↦
        h1.elim (fun ⟨_, hyv⟩ ↦ Or.inl hyv) (fun ⟨huv', _⟩ ↦ (huv huv').elim),
      fun h ↦ h.elim (fun hyv ↦ Or.inr ⟨Or.inl ⟨trivial, hyv⟩, hyv ▸ huv⟩) Or.inl⟩
  have hnv : v ∉ G.neighborFinset u := fun hm ↦ hnadj ((G.mem_neighborFinset u v).mp hm)
  rw [hnb, Finset.card_insert_of_notMem hnv]

private lemma degree_sup_edge_right {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj] :
    (G ⊔ SimpleGraph.edge u v).degree v = G.degree v + 1 := by
  let _ := Classical.decEq V
  let G' := G ⊔ SimpleGraph.edge u v
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  have hnb : G'.neighborFinset v = insert u (G.neighborFinset v) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, G', SimpleGraph.sup_adj,
      SimpleGraph.edge_adj]
    refine ⟨fun h ↦ h.elim Or.inr fun ⟨h1, _⟩ ↦
        h1.elim (fun ⟨hvu, _⟩ ↦ (huv.symm hvu).elim) (fun ⟨_, hyu⟩ ↦ Or.inl hyu),
      fun h ↦ h.elim (fun hyu ↦ Or.inr ⟨Or.inr ⟨trivial, hyu⟩, hyu ▸ huv.symm⟩) Or.inl⟩
  have hnu : u ∉ G.neighborFinset v := fun hm ↦
    hnadj ((G.mem_neighborFinset v u).mp hm).symm
  rw [hnb, Finset.card_insert_of_notMem hnu]

private lemma degree_sup_edge_of_ne {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj] :
    (G ⊔ SimpleGraph.edge u v).degree x = G.degree x := by
  let G' := G ⊔ SimpleGraph.edge u v
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  congr 1; ext y
  simp only [SimpleGraph.mem_neighborFinset, G', SimpleGraph.sup_adj, SimpleGraph.edge_adj,
    or_iff_left_iff_imp]
  rintro ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩ <;> [exact (hxu rfl).elim; exact (hxv rfl).elim]

private lemma sum_filter_mem_edgeFinset_eq_sum_neighborFinset {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (h : Sym2 V → ℝ) :
    ∑ e ∈ G.edgeFinset.filter (w ∈ ·), h e =
      ∑ x ∈ G.neighborFinset w, h s(w, x) := by
  refine (Finset.sum_bij (fun x _ ↦ s(w, x)) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro x hx
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr ((G.mem_neighborFinset w x).mp hx),
      Sym2.mem_mk_left w x⟩
  · intro x₁ hx₁ x₂ _ heq
    have hwx₁ : w ≠ x₁ := ((G.mem_neighborFinset w x₁).mp hx₁).ne
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2
    · exact (hwx₁ h2.symm).elim
  · intro e he
    obtain ⟨he_edge, hwe⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ a b =>
      have hadj : G.Adj a b := G.mem_edgeFinset.mp he_edge
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact ⟨b, (G.mem_neighborFinset w b).mpr hadj, rfl⟩
      · exact ⟨a, (G.mem_neighborFinset w a).mpr hadj.symm, Sym2.eq_swap⟩

private lemma edgeFinset_eq_of_fintype {V : Type*} (G : SimpleGraph V)
    (inst₁ inst₂ : Fintype G.edgeSet) :
    @SimpleGraph.edgeFinset V G inst₁ = @SimpleGraph.edgeFinset V G inst₂ := by
  congr 1; exact Subsingleton.elim inst₁ inst₂

private lemma sum_edgeFinset_sup_edge_sub {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj]
    (g : ℝ → ℝ → ℝ) (hg : ∀ p q, g p q = g q p) :
    (∑ e ∈ (G ⊔ SimpleGraph.edge u v).edgeFinset,
        Sym2.lift ⟨fun x y : V ↦
          g ((G ⊔ SimpleGraph.edge u v).degree x : ℝ)
            ((G ⊔ SimpleGraph.edge u v).degree y : ℝ),
          fun _ _ ↦ hg _ _⟩ e) -
      (∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun x y : V ↦ g (G.degree x : ℝ) (G.degree y : ℝ),
          fun _ _ ↦ hg _ _⟩ e) =
      (∑ x ∈ G.neighborFinset u,
        (g ((G.degree u : ℝ) + 1) (G.degree x : ℝ) - g (G.degree u : ℝ) (G.degree x : ℝ))) +
      (∑ x ∈ G.neighborFinset v,
        (g ((G.degree v : ℝ) + 1) (G.degree x : ℝ) - g (G.degree v : ℝ) (G.degree x : ℝ))) +
      g ((G.degree u : ℝ) + 1) ((G.degree v : ℝ) + 1) := by
  let _ := Classical.decEq V
  let G' := G ⊔ SimpleGraph.edge u v
  let f' : Sym2 V → ℝ :=
    Sym2.lift ⟨fun x y : V ↦ g (G'.degree x : ℝ) (G'.degree y : ℝ), fun _ _ ↦ hg _ _⟩
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun x y : V ↦ g (G.degree x : ℝ) (G.degree y : ℝ), fun _ _ ↦ hg _ _⟩
  have hedge_eq : G'.edgeFinset = insert s(u, v) G.edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, G', SimpleGraph.edgeSet_sup,
      SimpleGraph.edgeSet_edge_of_ne huv, Set.mem_union, Set.mem_singleton_iff, or_comm]
  have hnotMem : s(u, v) ∉ G.edgeFinset := by
    simp [SimpleGraph.mem_edgeFinset, hnadj]
  have hdu : (G'.degree u : ℝ) = (G.degree u : ℝ) + 1 := by
    exact_mod_cast degree_sup_edge_left G huv hnadj
  have hdv : (G'.degree v : ℝ) = (G.degree v : ℝ) + 1 := by
    exact_mod_cast degree_sup_edge_right G huv hnadj
  let Iu := G.edgeFinset.filter (u ∈ ·)
  let Iv := G.edgeFinset.filter (v ∈ ·)
  let Ir := G.edgeFinset.filter (fun e ↦ u ∉ e ∧ v ∉ e)
  have hdisj_uv : Disjoint Iu Iv := Finset.disjoint_left.mpr fun e heu hev ↦ by
    obtain ⟨he_edge, hu_mem⟩ := Finset.mem_filter.mp heu
    have hv_mem := (Finset.mem_filter.mp hev).2
    have he_eq : e = s(u, v) := (Sym2.mem_and_mem_iff huv).mp ⟨hu_mem, hv_mem⟩
    exact hnotMem (he_eq ▸ he_edge)
  have hdisj_r : Disjoint (Iu ∪ Iv) Ir := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨_, hnu, hnv⟩ := Finset.mem_filter.mp h2
    rcases Finset.mem_union.mp h1 with hu | hv
    · exact hnu (Finset.mem_filter.mp hu).2
    · exact hnv (Finset.mem_filter.mp hv).2
  have hpart : G.edgeFinset = (Iu ∪ Iv) ∪ Ir := by
    ext e; simp only [Iu, Iv, Ir, Finset.mem_union, Finset.mem_filter]; tauto
  have hsum_u : ∑ e ∈ Iu, (f' e - f e) =
      ∑ x ∈ G.neighborFinset u,
        (g ((G.degree u : ℝ) + 1) (G.degree x : ℝ) - g (G.degree u : ℝ) (G.degree x : ℝ)) := by
    rw [sum_filter_mem_edgeFinset_eq_sum_neighborFinset]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hadj : G.Adj u x := (G.mem_neighborFinset u x).mp hx
    have hxu : x ≠ u := hadj.ne.symm
    have hxv : x ≠ v := fun h ↦ hnadj (h ▸ hadj)
    have hdx : (G'.degree x : ℝ) = (G.degree x : ℝ) :=
      congrArg Nat.cast (degree_sup_edge_of_ne G hxu hxv)
    simp only [f', f, Sym2.lift_mk, hdu, hdx]
  have hsum_v : ∑ e ∈ Iv, (f' e - f e) =
      ∑ x ∈ G.neighborFinset v,
        (g ((G.degree v : ℝ) + 1) (G.degree x : ℝ) - g (G.degree v : ℝ) (G.degree x : ℝ)) := by
    rw [sum_filter_mem_edgeFinset_eq_sum_neighborFinset]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
    have hxv : x ≠ v := hadj.ne.symm
    have hxu : x ≠ u := fun h ↦ hnadj (h ▸ hadj.symm)
    have hdx : (G'.degree x : ℝ) = (G.degree x : ℝ) :=
      congrArg Nat.cast (degree_sup_edge_of_ne G hxu hxv)
    simp only [f', f, Sym2.lift_mk, hdv, hdx]
  have hsum_r : ∑ e ∈ Ir, (f' e - f e) = 0 :=
    Finset.sum_eq_zero fun e he ↦ by
      obtain ⟨_, hnu, hnv⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with | _ x y =>
        have hxu : x ≠ u := fun h ↦ hnu (h ▸ Sym2.mem_mk_left x y)
        have hxv : x ≠ v := fun h ↦ hnv (h ▸ Sym2.mem_mk_left x y)
        have hyu : y ≠ u := fun h ↦ hnu (h ▸ Sym2.mem_mk_right x y)
        have hyv : y ≠ v := fun h ↦ hnv (h ▸ Sym2.mem_mk_right x y)
        dsimp only [f', f, G', Sym2.lift_mk]
        rw [degree_sup_edge_of_ne G hxu hxv, degree_sup_edge_of_ne G hyu hyv, sub_self]
  rw [edgeFinset_eq_of_fintype G' _ _]
  change (∑ e ∈ G'.edgeFinset, f' e) - (∑ e ∈ G.edgeFinset, f e) = _
  rw [hedge_eq, Finset.sum_insert hnotMem, add_sub_assoc, ← Finset.sum_sub_distrib,
    hpart, Finset.sum_union hdisj_r, Finset.sum_union hdisj_uv, hsum_u, hsum_v, hsum_r, add_zero]
  simp only [f', Sym2.lift_mk, hdu, hdv]
  ring

/-- Variation `\Delta B = B(G + uv) - B(G)` of the edge degree-product sum upon adding a non-edge
`uv`: `\Delta B = S_u + S_v + (d_G(u) + 1) (d_G(v) + 1)`. -/
theorem edgeDegProdSum_sup_edge_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    edgeDegProdSum (G ⊔ SimpleGraph.edge u v) - edgeDegProdSum G =
      neighborDegSum G u + neighborDegSum G v +
        ((G.degree u : ℝ) + 1) * ((G.degree v : ℝ) + 1) := by
  let _ := Classical.decRel (G ⊔ SimpleGraph.edge u v).Adj
  rw [edgeDegProdSum_eq_sum_edgeFinset (G ⊔ SimpleGraph.edge u v),
    edgeDegProdSum_eq_sum_edgeFinset G,
    sum_edgeFinset_sup_edge_sub G huv hnadj (fun p q ↦ p * q) (fun _ _ ↦ mul_comm _ _),
    neighborDegSum_eq_sum_neighborFinset G u, neighborDegSum_eq_sum_neighborFinset G v]
  have hu : ∑ x ∈ G.neighborFinset u,
      (((G.degree u : ℝ) + 1) * (G.degree x : ℝ) - (G.degree u : ℝ) * (G.degree x : ℝ)) =
      ∑ x ∈ G.neighborFinset u, (G.degree x : ℝ) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hv : ∑ x ∈ G.neighborFinset v,
      (((G.degree v : ℝ) + 1) * (G.degree x : ℝ) - (G.degree v : ℝ) * (G.degree x : ℝ)) =
      ∑ x ∈ G.neighborFinset v, (G.degree x : ℝ) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hu, hv]

/-- Variation `\Delta C = C(G + uv) - C(G)` of the cubic edge-degree sum upon adding a non-edge
`uv`:
`\Delta C = (2 d_G(u) + 1) S_u + T_u + (2 d_G(v) + 1) S_v + T_v`
`+ (d_G(u) + 1)(d_G(v) + 1)(d_G(u) + d_G(v) + 2)`. -/
theorem edgeDegCubicSum_sup_edge_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    edgeDegCubicSum (G ⊔ SimpleGraph.edge u v) - edgeDegCubicSum G =
      (2 * (G.degree u : ℝ) + 1) * neighborDegSum G u + neighborDegSqSum G u +
        (2 * (G.degree v : ℝ) + 1) * neighborDegSum G v + neighborDegSqSum G v +
        ((G.degree u : ℝ) + 1) * ((G.degree v : ℝ) + 1) *
          ((G.degree u : ℝ) + (G.degree v : ℝ) + 2) := by
  let _ := Classical.decRel (G ⊔ SimpleGraph.edge u v).Adj
  rw [edgeDegCubicSum_eq_sum_edgeFinset (G ⊔ SimpleGraph.edge u v),
    edgeDegCubicSum_eq_sum_edgeFinset G,
    sum_edgeFinset_sup_edge_sub G huv hnadj (fun p q ↦ p ^ 2 * q + p * q ^ 2) (fun _ _ ↦ by ring),
    neighborDegSum_eq_sum_neighborFinset G u, neighborDegSqSum_eq_sum_neighborFinset G u,
    neighborDegSum_eq_sum_neighborFinset G v, neighborDegSqSum_eq_sum_neighborFinset G v]
  have hu : ∑ x ∈ G.neighborFinset u,
      ((((G.degree u : ℝ) + 1) ^ 2 * (G.degree x : ℝ) +
          ((G.degree u : ℝ) + 1) * (G.degree x : ℝ) ^ 2) -
        ((G.degree u : ℝ) ^ 2 * (G.degree x : ℝ) +
          (G.degree u : ℝ) * (G.degree x : ℝ) ^ 2)) =
      (2 * (G.degree u : ℝ) + 1) * ∑ x ∈ G.neighborFinset u, (G.degree x : ℝ) +
        ∑ x ∈ G.neighborFinset u, (G.degree x : ℝ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hv : ∑ x ∈ G.neighborFinset v,
      ((((G.degree v : ℝ) + 1) ^ 2 * (G.degree x : ℝ) +
          ((G.degree v : ℝ) + 1) * (G.degree x : ℝ) ^ 2) -
        ((G.degree v : ℝ) ^ 2 * (G.degree x : ℝ) +
          (G.degree v : ℝ) * (G.degree x : ℝ) ^ 2)) =
      (2 * (G.degree v : ℝ) + 1) * ∑ x ∈ G.neighborFinset v, (G.degree x : ℝ) +
        ∑ x ∈ G.neighborFinset v, (G.degree x : ℝ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hu, hv]
  ring

end NeighborDegreeSums

/-! ### 2. Fourth- and Fifth-Power Difference Identities and Neighbor Degree Relations -/

section PowerSumDifferenceAndClaims

/-- Combinatorial expansion of `p_4(G + uv) - p_4(G)` upon adding a non-edge `uv`, in terms of
`S_u + S_v` and the endpoint degrees `a = d_G(u)` and `b = d_G(v)`. -/
theorem laplacianMatchingPowerSum_four_sup_edge_sub {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    laplacianMatchingPowerSum (G ⊔ SimpleGraph.edge u v) 4 -
      laplacianMatchingPowerSum G 4 =
    4 * (neighborDegSum G u + neighborDegSum G v) +
      4 * (G.degree u : ℝ) ^ 3 + 18 * (G.degree u : ℝ) ^ 2 +
      4 * (G.degree u : ℝ) * (G.degree v : ℝ) + 24 * (G.degree u : ℝ) +
      4 * (G.degree v : ℝ) ^ 3 + 18 * (G.degree v : ℝ) ^ 2 +
      24 * (G.degree v : ℝ) + 16 := by
  let _ := Classical.decEq V
  let _ := Classical.decRel (G ⊔ SimpleGraph.edge u v).Adj
  have hd4 := degPowerSum_sup_edge_sub G huv hnadj 4
  have hd3 := degPowerSum_sup_edge_sub G huv hnadj 3
  have hd2 := degPowerSum_sup_edge_sub G huv hnadj 2
  have hdB := edgeDegProdSum_sup_edge_sub G huv hnadj
  have hedge : (#(@SimpleGraph.edgeFinset V (G ⊔ SimpleGraph.edge u v)
      (G ⊔ SimpleGraph.edge u v).fintypeEdgeSet) : ℝ) =
      (#G.edgeFinset : ℝ) + 1 := by
    have hc := @SimpleGraph.card_edgeFinset_sup_edge V G u v _ _
      (G ⊔ SimpleGraph.edge u v).fintypeEdgeSet hnadj huv
    exact_mod_cast hc
  rw [laplacianMatchingPowerSum_four (G ⊔ SimpleGraph.edge u v),
    laplacianMatchingPowerSum_four G, hedge]
  linarith

/-- Root-shift expansion of `p_4(G + uv) - p_4(G)` when two roots `\alpha, \beta` increase by `1`
and all remaining roots stay unchanged. -/
theorem laplacianMatchingPowerSum_four_sub_of_roots_twoPlace_shift {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v : V) {α β : ℝ} {R : Multiset ℝ}
    (hG : (laplacianMatchingPoly G).roots = α ::ₘ β ::ₘ R)
    (hG' : (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots =
      (α + 1) ::ₘ (β + 1) ::ₘ R) :
    laplacianMatchingPowerSum (G ⊔ SimpleGraph.edge u v) 4 -
      laplacianMatchingPowerSum G 4 =
    4 * (α ^ 3 + β ^ 3) + 6 * (α ^ 2 + β ^ 2) + 4 * (α + β) + 2 := by
  rw [laplacianMatchingPowerSum_eq_sum_roots, laplacianMatchingPowerSum_eq_sum_roots, hG', hG]
  simp only [Multiset.map_cons, Multiset.sum_cons]
  ring

/-- Changed-root square sum `\alpha^2 + \beta^2 = a^2 + b^2 + 2 a + 2 b + 1` under a two-place unit
shift upon adding a non-edge `uv` with `a = d_G(u)` and `b = d_G(v)`. -/
theorem sq_add_sq_of_roots_twoPlace_shift {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    {α β : ℝ} {R : Multiset ℝ}
    (hG : (laplacianMatchingPoly G).roots = α ::ₘ β ::ₘ R)
    (hG' : (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots =
      (α + 1) ::ₘ (β + 1) ::ₘ R) :
    α ^ 2 + β ^ 2 =
      (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 +
        2 * (G.degree u : ℝ) + 2 * (G.degree v : ℝ) + 1 := by
  obtain ⟨hsum, hmul⟩ := sum_and_mul_of_roots_twoPlace_shift G huv hnadj hG hG'
  calc
    α ^ 2 + β ^ 2 = (α + β) ^ 2 - 2 * (α * β) := by ring
    _ = (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 +
          2 * (G.degree u : ℝ) + 2 * (G.degree v : ℝ) + 1 := by
      rw [hsum, hmul]; ring

/-- Changed-root cube sum `\alpha^3 + \beta^3 = a^3 + b^3 + 3 a^2 + 3 b^2 + 3 a b + 3 a + 3 b + 1`
under a two-place unit shift upon adding a non-edge `uv` with `a = d_G(u)` and `b = d_G(v)`. -/
theorem cube_add_cube_of_roots_twoPlace_shift {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    {α β : ℝ} {R : Multiset ℝ}
    (hG : (laplacianMatchingPoly G).roots = α ::ₘ β ::ₘ R)
    (hG' : (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots =
      (α + 1) ::ₘ (β + 1) ::ₘ R) :
    α ^ 3 + β ^ 3 =
      (G.degree u : ℝ) ^ 3 + (G.degree v : ℝ) ^ 3 +
        3 * (G.degree u : ℝ) ^ 2 + 3 * (G.degree v : ℝ) ^ 2 +
        3 * (G.degree u : ℝ) * (G.degree v : ℝ) +
        3 * (G.degree u : ℝ) + 3 * (G.degree v : ℝ) + 1 := by
  obtain ⟨hsum, hmul⟩ := sum_and_mul_of_roots_twoPlace_shift G huv hnadj hG hG'
  calc
    α ^ 3 + β ^ 3 = (α + β) ^ 3 - 3 * (α * β) * (α + β) := by ring
    _ = (G.degree u : ℝ) ^ 3 + (G.degree v : ℝ) ^ 3 +
          3 * (G.degree u : ℝ) ^ 2 + 3 * (G.degree v : ℝ) ^ 2 +
          3 * (G.degree u : ℝ) * (G.degree v : ℝ) +
          3 * (G.degree u : ℝ) + 3 * (G.degree v : ℝ) + 1 := by
      rw [hsum, hmul]; ring

/-- Exact degree-polynomial value of `p_4(G + uv) - p_4(G)` under `IsTwoPlaceLMRIV G u v` on a
non-edge `uv`. -/
theorem laplacianMatchingPowerSum_four_sup_edge_sub_of_isTwoPlaceLMRIV
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (h : IsTwoPlaceLMRIV G u v) :
    laplacianMatchingPowerSum (G ⊔ SimpleGraph.edge u v) 4 -
      laplacianMatchingPowerSum G 4 =
    4 * (G.degree u : ℝ) ^ 3 + 18 * (G.degree u : ℝ) ^ 2 +
      12 * (G.degree u : ℝ) * (G.degree v : ℝ) + 28 * (G.degree u : ℝ) +
      4 * (G.degree v : ℝ) ^ 3 + 18 * (G.degree v : ℝ) ^ 2 +
      28 * (G.degree v : ℝ) + 16 := by
  obtain ⟨α, β, R, hG, hG'⟩ := (isTwoPlaceLMRIV_iff_exists_multiset G u v).mp h
  obtain ⟨h1, _⟩ := sum_and_mul_of_roots_twoPlace_shift G huv hnadj hG hG'
  have h2 := sq_add_sq_of_roots_twoPlace_shift G huv hnadj hG hG'
  have h3 := cube_add_cube_of_roots_twoPlace_shift G huv hnadj hG hG'
  rw [laplacianMatchingPowerSum_four_sub_of_roots_twoPlace_shift G u v hG hG', h3, h2, h1]
  ring

/-- Sum of neighbor degree sums under two-place LMRIV on a non-edge `uv`:
`S_u + S_v = 2 d_G(u) d_G(v) + d_G(u) + d_G(v)`. -/
theorem neighborDegSum_add_of_isTwoPlaceLMRIV {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (h : IsTwoPlaceLMRIV G u v) :
    neighborDegSum G u + neighborDegSum G v =
      2 * (G.degree u : ℝ) * (G.degree v : ℝ) + (G.degree u : ℝ) + (G.degree v : ℝ) := by
  have hcomb := laplacianMatchingPowerSum_four_sup_edge_sub G huv hnadj
  have hroots := laplacianMatchingPowerSum_four_sup_edge_sub_of_isTwoPlaceLMRIV G huv hnadj h
  linarith

/-- Combinatorial expansion of `p_5(G + uv) - p_5(G)` upon adding a non-edge `uv`, in terms of
`S_u, S_v, T_u, T_v` and the endpoint degrees `a = d_G(u)` and `b = d_G(v)`. -/
theorem laplacianMatchingPowerSum_five_sup_edge_sub {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    laplacianMatchingPowerSum (G ⊔ SimpleGraph.edge u v) 5 -
      laplacianMatchingPowerSum G 5 =
    10 * (G.degree u : ℝ) * neighborDegSum G u + 15 * neighborDegSum G u +
      10 * (G.degree v : ℝ) * neighborDegSum G v + 15 * neighborDegSum G v +
      5 * neighborDegSqSum G u + 5 * neighborDegSqSum G v +
      5 * (G.degree u : ℝ) ^ 4 + 30 * (G.degree u : ℝ) ^ 3 +
      5 * (G.degree u : ℝ) ^ 2 * (G.degree v : ℝ) + 60 * (G.degree u : ℝ) ^ 2 +
      5 * (G.degree u : ℝ) * (G.degree v : ℝ) ^ 2 +
      30 * (G.degree u : ℝ) * (G.degree v : ℝ) + 55 * (G.degree u : ℝ) +
      5 * (G.degree v : ℝ) ^ 4 + 30 * (G.degree v : ℝ) ^ 3 +
      60 * (G.degree v : ℝ) ^ 2 + 55 * (G.degree v : ℝ) + 32 := by
  have hd5 := degPowerSum_sup_edge_sub G huv hnadj 5
  have hd4 := degPowerSum_sup_edge_sub G huv hnadj 4
  have hd3 := degPowerSum_sup_edge_sub G huv hnadj 3
  have hd2 := degPowerSum_sup_edge_sub G huv hnadj 2
  have hdB := edgeDegProdSum_sup_edge_sub G huv hnadj
  have hdC := edgeDegCubicSum_sup_edge_sub G huv hnadj
  rw [laplacianMatchingPowerSum_five (G ⊔ SimpleGraph.edge u v),
    laplacianMatchingPowerSum_five G]
  linarith

/-- Root-shift expansion of `p_5(G + uv) - p_5(G)` when two roots `\alpha, \beta` increase by `1`
and all remaining roots stay unchanged. -/
theorem laplacianMatchingPowerSum_five_sub_of_roots_twoPlace_shift {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v : V) {α β : ℝ} {R : Multiset ℝ}
    (hG : (laplacianMatchingPoly G).roots = α ::ₘ β ::ₘ R)
    (hG' : (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots =
      (α + 1) ::ₘ (β + 1) ::ₘ R) :
    laplacianMatchingPowerSum (G ⊔ SimpleGraph.edge u v) 5 -
      laplacianMatchingPowerSum G 5 =
    5 * (α ^ 4 + β ^ 4) + 10 * (α ^ 3 + β ^ 3) +
      10 * (α ^ 2 + β ^ 2) + 5 * (α + β) + 2 := by
  rw [laplacianMatchingPowerSum_eq_sum_roots, laplacianMatchingPowerSum_eq_sum_roots, hG', hG]
  simp only [Multiset.map_cons, Multiset.sum_cons]
  ring

/-- Changed-root fourth-power sum `\alpha^4 + \beta^4` under a two-place unit shift upon adding a
non-edge `uv` with `a = d_G(u)` and `b = d_G(v)`. -/
theorem pow_four_add_pow_four_of_roots_twoPlace_shift {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    {α β : ℝ} {R : Multiset ℝ}
    (hG : (laplacianMatchingPoly G).roots = α ::ₘ β ::ₘ R)
    (hG' : (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots =
      (α + 1) ::ₘ (β + 1) ::ₘ R) :
    α ^ 4 + β ^ 4 =
      (G.degree u : ℝ) ^ 4 + (G.degree v : ℝ) ^ 4 +
        4 * (G.degree u : ℝ) ^ 3 + 4 * (G.degree v : ℝ) ^ 3 +
        4 * (G.degree u : ℝ) ^ 2 * (G.degree v : ℝ) +
        4 * (G.degree u : ℝ) * (G.degree v : ℝ) ^ 2 +
        6 * (G.degree u : ℝ) ^ 2 + 6 * (G.degree v : ℝ) ^ 2 +
        8 * (G.degree u : ℝ) * (G.degree v : ℝ) +
        4 * (G.degree u : ℝ) + 4 * (G.degree v : ℝ) + 1 := by
  obtain ⟨_, hmul⟩ := sum_and_mul_of_roots_twoPlace_shift G huv hnadj hG hG'
  have hsq := sq_add_sq_of_roots_twoPlace_shift G huv hnadj hG hG'
  calc
    α ^ 4 + β ^ 4 = (α ^ 2 + β ^ 2) ^ 2 - 2 * (α * β) ^ 2 := by ring
    _ = (G.degree u : ℝ) ^ 4 + (G.degree v : ℝ) ^ 4 +
          4 * (G.degree u : ℝ) ^ 3 + 4 * (G.degree v : ℝ) ^ 3 +
          4 * (G.degree u : ℝ) ^ 2 * (G.degree v : ℝ) +
          4 * (G.degree u : ℝ) * (G.degree v : ℝ) ^ 2 +
          6 * (G.degree u : ℝ) ^ 2 + 6 * (G.degree v : ℝ) ^ 2 +
          8 * (G.degree u : ℝ) * (G.degree v : ℝ) +
          4 * (G.degree u : ℝ) + 4 * (G.degree v : ℝ) + 1 := by
      rw [hsq, hmul]; ring

/-- Exact degree-polynomial value of `p_5(G + uv) - p_5(G)` under `IsTwoPlaceLMRIV G u v` on a
non-edge `uv`. -/
theorem laplacianMatchingPowerSum_five_sup_edge_sub_of_isTwoPlaceLMRIV
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (h : IsTwoPlaceLMRIV G u v) :
    laplacianMatchingPowerSum (G ⊔ SimpleGraph.edge u v) 5 -
      laplacianMatchingPowerSum G 5 =
    5 * (G.degree u : ℝ) ^ 4 + 30 * (G.degree u : ℝ) ^ 3 +
      20 * (G.degree u : ℝ) ^ 2 * (G.degree v : ℝ) + 70 * (G.degree u : ℝ) ^ 2 +
      20 * (G.degree u : ℝ) * (G.degree v : ℝ) ^ 2 +
      70 * (G.degree u : ℝ) * (G.degree v : ℝ) + 75 * (G.degree u : ℝ) +
      5 * (G.degree v : ℝ) ^ 4 + 30 * (G.degree v : ℝ) ^ 3 +
      70 * (G.degree v : ℝ) ^ 2 + 75 * (G.degree v : ℝ) + 32 := by
  obtain ⟨α, β, R, hG, hG'⟩ := (isTwoPlaceLMRIV_iff_exists_multiset G u v).mp h
  obtain ⟨h1, _⟩ := sum_and_mul_of_roots_twoPlace_shift G huv hnadj hG hG'
  have h2 := sq_add_sq_of_roots_twoPlace_shift G huv hnadj hG hG'
  have h3 := cube_add_cube_of_roots_twoPlace_shift G huv hnadj hG hG'
  have h4 := pow_four_add_pow_four_of_roots_twoPlace_shift G huv hnadj hG hG'
  rw [laplacianMatchingPowerSum_five_sub_of_roots_twoPlace_shift G u v hG hG', h4, h3, h2, h1]
  ring

/-- Weighted neighbor-degree and neighbor-degree-square identity under two-place LMRIV on a
non-edge `uv`:
`(2 a + 3) S_u + (2 b + 3) S_v + T_u + T_v = 3 a^2 b + 3 a b^2 + 8 a b + 2 a^2 + 2 b^2 + 4 a + 4 b`
where `a = d_G(u)` and `b = d_G(v)`. -/
theorem weighted_neighborDegSum_add_neighborDegSqSum_of_isTwoPlaceLMRIV
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (h : IsTwoPlaceLMRIV G u v) :
    (2 * (G.degree u : ℝ) + 3) * neighborDegSum G u +
      (2 * (G.degree v : ℝ) + 3) * neighborDegSum G v +
      neighborDegSqSum G u + neighborDegSqSum G v =
    3 * (G.degree u : ℝ) ^ 2 * (G.degree v : ℝ) +
      3 * (G.degree u : ℝ) * (G.degree v : ℝ) ^ 2 +
      8 * (G.degree u : ℝ) * (G.degree v : ℝ) +
      2 * (G.degree u : ℝ) ^ 2 + 2 * (G.degree v : ℝ) ^ 2 +
      4 * (G.degree u : ℝ) + 4 * (G.degree v : ℝ) := by
  have hcomb := laplacianMatchingPowerSum_five_sup_edge_sub G huv hnadj
  have hroots := laplacianMatchingPowerSum_five_sup_edge_sub_of_isTwoPlaceLMRIV G huv hnadj h
  linarith

end PowerSumDifferenceAndClaims

/-! ### 3. Cauchy–Schwarz Bounds and Impossibility of Two-Place LMRIV on Connected Graphs -/

section MainTheorem

/-- Cauchy–Schwarz inequality for neighbor degrees in multiplicative form:
`S_w^2 ≤ d_G(w) * T_w`. -/
theorem sq_neighborDegSum_le_degree_mul_neighborDegSqSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    neighborDegSum G w ^ 2 ≤ (G.degree w : ℝ) * neighborDegSqSum G w := by
  rw [neighborDegSum_eq_sum_neighborFinset, neighborDegSqSum_eq_sum_neighborFinset]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (G.neighborFinset w)
    (fun _ ↦ (1 : ℝ)) (fun x ↦ (G.degree x : ℝ))
  simpa [G.card_neighborFinset_eq_degree] using hcs

/-- Cauchy–Schwarz inequality for neighbor degrees in division form for any vertex `w` of positive
degree: `S_w^2 / d_G(w) ≤ T_w`. -/
theorem div_degree_sq_neighborDegSum_le_neighborDegSqSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V} (hw : 0 < G.degree w) :
    neighborDegSum G w ^ 2 / (G.degree w : ℝ) ≤ neighborDegSqSum G w := by
  have hw_pos : (0 : ℝ) < (G.degree w : ℝ) := Nat.cast_pos.mpr hw
  rw [div_le_iff₀ hw_pos, mul_comm (neighborDegSqSum G w)]
  exact sq_neighborDegSum_le_degree_mul_neighborDegSqSum G w

/-- Exact completion-of-the-square identity showing that for any nonzero `a, b : ℝ` and `x : ℝ`,
`x^2 / a + (2 a b + a + b - x)^2 / b + (2 a + 3) x + (2 b + 3)(2 a b + a + b - x)` equals
`(3 a^2 b + 3 a b^2 + 8 a b + 2 a^2 + 2 b^2 + 4 a + 4 b) + 2 a b`
`+ ((a + b) / (a b)) (x - a (b + 1))^2`. -/
theorem quadratic_completion_twoPlaceLMRIV {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (x : ℝ) :
    x ^ 2 / a + (2 * a * b + a + b - x) ^ 2 / b + (2 * a + 3) * x +
        (2 * b + 3) * (2 * a * b + a + b - x) =
      (3 * a ^ 2 * b + 3 * a * b ^ 2 + 8 * a * b + 2 * a ^ 2 + 2 * b ^ 2 + 4 * a + 4 * b) +
        2 * a * b + (a + b) / (a * b) * (x - a * (b + 1)) ^ 2 := by
  field_simp
  ring

/-- Main theorem (vertex-pair form): if `G` is a finite connected simple graph and `u ≠ v` are
non-adjacent vertices of `G`, then two-place Laplacian matching root integral variation cannot
occur when adding the edge `uv`. -/
theorem not_isTwoPlaceLMRIV {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ¬ IsTwoPlaceLMRIV G u v := by
  let _ := Classical.decRel G.Adj
  intro h
  have hu_pos : 0 < G.degree u := SimpleGraph.Reachable.degree_pos_left huv (hconn u v)
  have hv_pos : 0 < G.degree v := SimpleGraph.Reachable.degree_pos_right huv (hconn u v)
  set a : ℝ := (G.degree u : ℝ)
  set b : ℝ := (G.degree v : ℝ)
  have ha1 : 1 ≤ a := Nat.one_le_cast.mpr hu_pos
  have hb1 : 1 ≤ b := Nat.one_le_cast.mpr hv_pos
  have ha0 : a ≠ 0 := by linarith
  have hb0 : b ≠ 0 := by linarith
  have hc1 := neighborDegSum_add_of_isTwoPlaceLMRIV G huv hnadj h
  have hc2 := weighted_neighborDegSum_add_neighborDegSqSum_of_isTwoPlaceLMRIV G huv hnadj h
  have hTu := div_degree_sq_neighborDegSum_le_neighborDegSqSum G hu_pos
  have hTv := div_degree_sq_neighborDegSum_le_neighborDegSqSum G hv_pos
  set x : ℝ := neighborDegSum G u
  have hSv : neighborDegSum G v = 2 * a * b + a + b - x := by linarith
  set R : ℝ :=
    3 * a ^ 2 * b + 3 * a * b ^ 2 + 8 * a * b + 2 * a ^ 2 + 2 * b ^ 2 + 4 * a + 4 * b
  have hlow :
      x ^ 2 / a + (2 * a * b + a + b - x) ^ 2 / b + (2 * a + 3) * x +
          (2 * b + 3) * (2 * a * b + a + b - x) ≤ R := by
    rw [← hSv]
    linarith
  rw [quadratic_completion_twoPlaceLMRIV ha0 hb0 x] at hlow
  have hsq_nonneg : 0 ≤ (a + b) / (a * b) * (x - a * (b + 1)) ^ 2 := by positivity
  have hab_pos : 0 < 2 * a * b := by positivity
  linarith

/-- Main theorem (complement-edge form): if `G` is a finite connected simple graph and
`e ∈ Gᶜ.edgeSet` is a non-edge of `G`, then `IsTwoPlaceLMRIVEdge G e` does not hold. -/
theorem not_isTwoPlaceLMRIVEdge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {e : Sym2 V} (he : e ∈ Gᶜ.edgeSet) :
    ¬ IsTwoPlaceLMRIVEdge G e := by
  induction e using Sym2.ind with | _ u v =>
    obtain ⟨huv, hnadj⟩ := (SimpleGraph.compl_adj G u v).mp he
    rw [isTwoPlaceLMRIVEdge_mk]
    exact not_isTwoPlaceLMRIV hconn huv hnadj

/-- Main theorem (ordered-root form): if `G` is a finite connected simple graph and `u ≠ v` are
non-adjacent vertices of `G`, then `IsTwoPlaceLMRIVOrdered G u v` does not hold. -/
theorem not_isTwoPlaceLMRIVOrdered {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ¬ IsTwoPlaceLMRIVOrdered G u v :=
  fun h ↦ not_isTwoPlaceLMRIV hconn huv hnadj h.isTwoPlaceLMRIV

/-- Main theorem (root-multiset form): if `G` is a finite connected simple graph and
`e ∈ Gᶜ.edgeSet` is a non-edge of `G`, then the Laplacian matching root multiset of
`G ⊔ SimpleGraph.fromEdgeSet {e}` cannot be obtained from that of `G` by increasing two roots by
`1` and leaving all other roots unchanged. -/
theorem not_exists_roots_twoPlace_shift {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {e : Sym2 V} (he : e ∈ Gᶜ.edgeSet) :
    ¬ ∃ α β : ℝ, ∃ R : Multiset ℝ,
      (laplacianMatchingPoly G).roots = α ::ₘ β ::ₘ R ∧
      (laplacianMatchingPoly (G ⊔ SimpleGraph.fromEdgeSet {e})).roots =
        (α + 1) ::ₘ (β + 1) ::ₘ R := by
  induction e using Sym2.ind with | _ u v =>
    obtain ⟨huv, hnadj⟩ := (SimpleGraph.compl_adj G u v).mp he
    change ¬ ∃ α β : ℝ, ∃ R : Multiset ℝ,
      (laplacianMatchingPoly G).roots = α ::ₘ β ::ₘ R ∧
      (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots =
        (α + 1) ::ₘ (β + 1) ::ₘ R
    rw [← isTwoPlaceLMRIV_iff_exists_multiset]
    exact not_isTwoPlaceLMRIV hconn huv hnadj

end MainTheorem

/-! ### 4. One-Place LMRIV Impossibility, Multi-Edge LMRIV, and Multi-Edge Conjecture -/

section MultiEdgeLMRIV

/-- Necessary degree condition for one-place LMRIV upon adding a non-edge `uv`: both `u` and `v`
must be isolated vertices (`d_G(u) = 0` and `d_G(v) = 0`), proved by comparing `\Delta p_2` and
`\Delta p_3`. -/
theorem degree_eq_zero_of_isOnePlaceLMRIV {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (h : IsOnePlaceLMRIV G u v) :
    G.degree u = 0 ∧ G.degree v = 0 := by
  let _ := Classical.decEq V
  let _ := Classical.decRel (G ⊔ SimpleGraph.edge u v).Adj
  obtain ⟨α, R, hG, hG'⟩ := (isOnePlaceLMRIV_iff_exists_multiset G u v).mp h
  set a : ℝ := (G.degree u : ℝ)
  set b : ℝ := (G.degree v : ℝ)
  have hp2_roots :
      laplacianMatchingPowerSum (G ⊔ SimpleGraph.edge u v) 2 -
        laplacianMatchingPowerSum G 2 = 4 * α + 4 := by
    rw [laplacianMatchingPowerSum_eq_sum_roots, laplacianMatchingPowerSum_eq_sum_roots, hG', hG]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    ring
  have hp2_comb :
      laplacianMatchingPowerSum (G ⊔ SimpleGraph.edge u v) 2 -
        laplacianMatchingPowerSum G 2 = 2 * (a + b) + 4 := by
    have hd2 := degPowerSum_sup_edge_sub G huv hnadj 2
    have hedge : (#(@SimpleGraph.edgeFinset V (G ⊔ SimpleGraph.edge u v)
        (G ⊔ SimpleGraph.edge u v).fintypeEdgeSet) : ℝ) =
        (#G.edgeFinset : ℝ) + 1 := by
      have hc := @SimpleGraph.card_edgeFinset_sup_edge V G u v _ _
        (G ⊔ SimpleGraph.edge u v).fintypeEdgeSet hnadj huv
      exact_mod_cast hc
    rw [laplacianMatchingPowerSum_two (G ⊔ SimpleGraph.edge u v),
      laplacianMatchingPowerSum_two G, hedge]
    linarith
  have h2α : 2 * α = a + b := by linarith
  have hp3_roots :
      laplacianMatchingPowerSum (G ⊔ SimpleGraph.edge u v) 3 -
        laplacianMatchingPowerSum G 3 = 6 * α ^ 2 + 12 * α + 8 := by
    rw [laplacianMatchingPowerSum_eq_sum_roots, laplacianMatchingPowerSum_eq_sum_roots, hG', hG]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    ring
  have hp3_comb :
      laplacianMatchingPowerSum (G ⊔ SimpleGraph.edge u v) 3 -
        laplacianMatchingPowerSum G 3 = 3 * a ^ 2 + 3 * b ^ 2 + 9 * a + 9 * b + 8 := by
    have hd2 := degPowerSum_sup_edge_sub G huv hnadj 2
    have hd3 := degPowerSum_sup_edge_sub G huv hnadj 3
    rw [laplacianMatchingPowerSum_three, laplacianMatchingPowerSum_three]
    linarith
  have hident : 3 * (a - b) ^ 2 + 6 * (a + b) = 0 := by
    have h2p3 : 12 * α ^ 2 + 24 * α + 16 = 6 * a ^ 2 + 6 * b ^ 2 + 18 * a + 18 * b + 16 := by
      linarith
    have hsub : 12 * α ^ 2 + 24 * α + 16 = 3 * (2 * α) ^ 2 + 12 * (2 * α) + 16 := by ring
    rw [hsub, h2α] at h2p3
    linarith
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  have ha_nonneg : 0 ≤ a := Nat.cast_nonneg _
  have hb_nonneg : 0 ≤ b := Nat.cast_nonneg _
  have ha0 : a = 0 := by linarith
  have hb0 : b = 0 := by linarith
  exact ⟨Nat.cast_eq_zero.mp ha0, Nat.cast_eq_zero.mp hb0⟩

/-- One-place LMRIV cannot occur upon adding a non-edge `uv` whenever `0 < d_G(u) + d_G(v)`. -/
theorem not_isOnePlaceLMRIV_of_degree_add_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hdeg : 0 < G.degree u + G.degree v) :
    ¬ IsOnePlaceLMRIV G u v := by
  intro h
  obtain ⟨hu0, hv0⟩ := degree_eq_zero_of_isOnePlaceLMRIV G huv hnadj h
  omega

/-- Impossibility of one-place LMRIV on connected graphs: if `G` is a finite connected simple graph
and `u ≠ v` are non-adjacent vertices of `G`, then `IsOnePlaceLMRIV G u v` does not hold. -/
theorem not_isOnePlaceLMRIV {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ¬ IsOnePlaceLMRIV G u v := by
  let _ := Classical.decRel G.Adj
  have hu_pos : 0 < G.degree u := SimpleGraph.Reachable.degree_pos_left huv (hconn u v)
  exact not_isOnePlaceLMRIV_of_degree_add_pos huv hnadj (Nat.add_pos_left hu_pos _)

/-- Multi-edge Laplacian matching root integral variation for `G` upon adding an edge finset `F`:
there exist nonnegative integers `t_1, …, t_n` summing to `2 * #F` such that the Laplacian matching
root multiset of `G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))` equals
`{\lambda_1(G) + t_1, …, \lambda_n(G) + t_n}`. -/
def IsMultiEdgeLMRIV {V : Type*} [Fintype V] (G : SimpleGraph V) (F : Finset (Sym2 V)) :
    Prop :=
  ∃ t : Fin (Fintype.card V) → ℕ,
    ∑ i, t i = 2 * #F ∧
      (laplacianMatchingPoly (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))).roots =
        Finset.univ.val.map fun i ↦ laplacianMatchingRoot G i + (t i : ℝ)

theorem isMultiEdgeLMRIV_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (F : Finset (Sym2 V)) :
    IsMultiEdgeLMRIV G F =
      (∃ t : Fin (Fintype.card V) → ℕ,
        ∑ i, t i = 2 * #F ∧
          (laplacianMatchingPoly (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))).roots =
            Finset.univ.val.map fun i ↦ laplacianMatchingRoot G i + (t i : ℝ)) := by rfl

/-- Adding the empty edge finset `∅` trivially satisfies `IsMultiEdgeLMRIV G ∅` via the zero shift
vector `t = 0`, showing why `F.Nonempty` is necessary in `MultiEdgeLMRIVConjecture`. -/
@[simp]
theorem isMultiEdgeLMRIV_empty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsMultiEdgeLMRIV G ∅ := by
  rw [isMultiEdgeLMRIV_def]
  refine ⟨0, by simp, ?_⟩
  simp [← multiset_map_laplacianMatchingRoot_eq_roots G]

private lemma fin_erase_eq_of_decidableEq {n : ℕ} (inst₁ inst₂ : DecidableEq (Fin n))
    (s : Finset (Fin n)) (i : Fin n) :
    @Finset.erase (Fin n) inst₁ s i = @Finset.erase (Fin n) inst₂ s i := by
  congr 1; exact Subsingleton.elim inst₁ inst₂

private lemma univ_val_eq_cons_erase {n : ℕ} (i : Fin n) :
    (Finset.univ : Finset (Fin n)).val = i ::ₘ (Finset.univ.erase i).val := by
  rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ i)]

/-- Pattern classification for `#F = 1`: `IsMultiEdgeLMRIV G {s(u, v)}` holds if and only if
either one-place LMRIV (`(2, 0)` shift pattern) or two-place LMRIV (`(1, 1)` shift pattern) occurs
upon adding `uv`. -/
theorem isMultiEdgeLMRIV_singleton_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u v : V) :
    IsMultiEdgeLMRIV G {s(u, v)} ↔ IsOnePlaceLMRIV G u v ∨ IsTwoPlaceLMRIV G u v := by
  rw [isMultiEdgeLMRIV_def]
  have hcard : #({s(u, v)} : Finset (Sym2 V)) = 1 := Finset.card_singleton _
  have hedge : SimpleGraph.fromEdgeSet (({s(u, v)} : Finset (Sym2 V)) : Set (Sym2 V)) =
      SimpleGraph.edge u v := by rw [Finset.coe_singleton]; rfl
  rw [hcard, mul_one, hedge]
  constructor
  · rintro ⟨t, ht_sum, hroots⟩
    by_cases hall : ∀ j, t j ≤ 1
    · exact Or.inr ((isTwoPlaceLMRIV_iff_exists_pattern G u v).mpr ⟨t, hall, ht_sum, hroots⟩)
    · left
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hsplit := Finset.add_sum_erase Finset.univ t (Finset.mem_univ i)
      rw [ht_sum] at hsplit
      have hti : t i = 2 := by omega
      have herase_sum : ∑ j ∈ Finset.univ.erase i, t j = 0 := by omega
      have herase_zero : ∀ j ∈ Finset.univ.erase i, t j = 0 :=
        Finset.sum_eq_zero_iff.mp herase_sum
      rw [isOnePlaceLMRIV_def]
      simp_rw [fin_erase_eq_of_decidableEq (Classical.decEq _) inferInstance]
      refine ⟨i, ?_⟩
      rw [hroots, univ_val_eq_cons_erase i, Multiset.map_cons, hti, Nat.cast_ofNat]
      congr 1
      refine Multiset.map_congr rfl fun j hj ↦ ?_
      rw [herase_zero j (Finset.mem_def.mpr hj), Nat.cast_zero, add_zero]
  · rintro (h1 | h2)
    · rw [isOnePlaceLMRIV_def] at h1
      simp_rw [fin_erase_eq_of_decidableEq (Classical.decEq _) inferInstance] at h1
      obtain ⟨i, hroots⟩ := h1
      refine ⟨fun j ↦ if j = i then 2 else 0, by simp, ?_⟩
      rw [hroots, univ_val_eq_cons_erase i, Multiset.map_cons]
      simp only [↓reduceIte, Nat.cast_ofNat]
      congr 1
      refine Multiset.map_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_def.mpr hj)).1
      simp [hji]
    · obtain ⟨t, _, ht_sum, hroots⟩ := (isTwoPlaceLMRIV_iff_exists_pattern G u v).mp h2
      exact ⟨t, ht_sum, hroots⟩

/-- Unconditional `#F = 1` case of the multi-edge LMRIV conjecture: if `G` is a finite connected
simple graph and `F ⊆ Gᶜ.edgeSet` has `#F = 1`, then `IsMultiEdgeLMRIV G F` does not hold. -/
theorem not_isMultiEdgeLMRIV_of_card_eq_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {F : Finset (Sym2 V)} (hcard : #F = 1)
    (hsub : (F : Set (Sym2 V)) ⊆ Gᶜ.edgeSet) :
    ¬ IsMultiEdgeLMRIV G F := by
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
  have he : e ∈ Gᶜ.edgeSet := hsub (by simp)
  induction e using Sym2.ind with | _ u v =>
    obtain ⟨huv, hnadj⟩ := (SimpleGraph.compl_adj G u v).mp he
    rw [isMultiEdgeLMRIV_singleton_iff]
    rintro (h1 | h2)
    · exact not_isOnePlaceLMRIV hconn huv hnadj h1
    · exact not_isTwoPlaceLMRIV hconn huv hnadj h2

private def supFromEdgeSetIso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (F : Finset (Sym2 V)) :
    (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) ≃g
      (G' ⊔ SimpleGraph.fromEdgeSet
        ((F.map e.toEquiv.toEmbedding.sym2Map : Finset (Sym2 W)) : Set (Sym2 W))) where
  toFun := e.toFun
  invFun := e.invFun
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_rel_iff' := by
    intro x y
    let emb := e.toEquiv.toEmbedding.sym2Map
    have hmem : emb s(x, y) ∈ F.map emb ↔ s(x, y) ∈ F :=
      ⟨fun h ↦ by obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp h; exact emb.injective heq ▸ ha,
        Finset.mem_map_of_mem emb⟩
    simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    change G'.Adj (e x) (e y) ∨ emb s(x, y) ∈ F.map emb ∧ e x ≠ e y ↔
      G.Adj x y ∨ s(x, y) ∈ F ∧ x ≠ y
    rw [e.map_rel_iff, hmem, ne_eq, e.injective.eq_iff]

private lemma isMultiEdgeLMRIV_of_iso_map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (F : Finset (Sym2 V))
    (h : IsMultiEdgeLMRIV G' (F.map e.toEquiv.toEmbedding.sym2Map)) :
    IsMultiEdgeLMRIV G F := by
  obtain ⟨t', ht'_sum, hroots'⟩ := h
  rw [Finset.card_map] at ht'_sum
  let φ : Fin (Fintype.card V) ≃ Fin (Fintype.card W) :=
    finCongr (Fintype.card_congr e.toEquiv)
  refine ⟨fun i ↦ t' (φ i), by rw [Equiv.sum_comp φ t', ht'_sum], ?_⟩
  rw [laplacianMatchingPoly_iso (supFromEdgeSetIso e F), hroots']
  have huniv_map : (Finset.univ : Finset (Fin (Fintype.card W))).val =
      (Finset.univ : Finset (Fin (Fintype.card V))).val.map φ := by
    have hfin : (Finset.univ : Finset (Fin (Fintype.card W))) =
        Finset.univ.map φ.toEmbedding := by ext j; simp
    rw [hfin, Finset.map_val]; rfl
  rw [huniv_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, φ, finCongr_apply, ← laplacianMatchingRoot_iso e i]

/-- Graph isomorphism invariance of `IsMultiEdgeLMRIV`. -/
theorem isMultiEdgeLMRIV_iso_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (F : Finset (Sym2 V)) :
    IsMultiEdgeLMRIV G F ↔
      IsMultiEdgeLMRIV G' (F.map e.toEquiv.toEmbedding.sym2Map) := by
  refine ⟨fun h ↦ ?_, isMultiEdgeLMRIV_of_iso_map e F⟩
  have hmap : ((F.map e.toEquiv.toEmbedding.sym2Map).map e.symm.toEquiv.toEmbedding.sym2Map) =
      F := by
    rw [Finset.map_map]
    ext a
    simp [Function.Embedding.sym2Map_apply, Sym2.map_map]
  exact isMultiEdgeLMRIV_of_iso_map e.symm (F.map e.toEquiv.toEmbedding.sym2Map) (hmap.symm ▸ h)

/-- Multi-edge Laplacian matching root integral variation conjecture of Cioabă, Liu, and Wang:
for every connected finite simple graph `G` and every nonempty set `F ⊆ E(Gᶜ)` of non-edges of `G`,
multi-edge Laplacian matching root integral variation does not occur upon adding `F` to `G`. -/
def MultiEdgeLMRIVConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    ∀ (F : Finset (Sym2 (Fin n))), F.Nonempty → (F : Set (Sym2 (Fin n))) ⊆ Gᶜ.edgeSet →
      ¬ IsMultiEdgeLMRIV G F

theorem multiEdgeLMRIVConjecture_def :
    MultiEdgeLMRIVConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
        ∀ (F : Finset (Sym2 (Fin n))), F.Nonempty → (F : Set (Sym2 (Fin n))) ⊆ Gᶜ.edgeSet →
          ¬ IsMultiEdgeLMRIV G F) := by rfl

/-- Equivalence of `MultiEdgeLMRIVConjecture` (indexed over `Fin n`) with the statement quantified
over all finite vertex types `V : Type` with `[Fintype V]`. -/
theorem multiEdgeLMRIVConjecture_iff_forall_fintype :
    MultiEdgeLMRIVConjecture ↔
      ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), G.Connected →
        ∀ (F : Finset (Sym2 V)), F.Nonempty → (F : Set (Sym2 V)) ⊆ Gᶜ.edgeSet →
          ¬ IsMultiEdgeLMRIV G F := by
  rw [multiEdgeLMRIVConjecture_def]
  constructor
  · intro hconj V _ G hconn F hne hsub hmulti
    let eqv : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap eqv.symm
    let iso : G ≃g G' :=
      { toFun := eqv
        invFun := eqv.symm
        left_inv := eqv.left_inv
        right_inv := eqv.right_inv
        map_rel_iff' := by intro x y; simp [G'] }
    let F' : Finset (Sym2 (Fin (Fintype.card V))) := F.map iso.toEquiv.toEmbedding.sym2Map
    have hconn' : G'.Connected := iso.connected_iff.mp hconn
    have hne' : F'.Nonempty := hne.map
    have hsub' : (F' : Set (Sym2 (Fin (Fintype.card V)))) ⊆ G'ᶜ.edgeSet := by
      intro e' he'
      obtain ⟨e, heF, rfl⟩ := Finset.mem_map.mp he'
      have he_compl := hsub heF
      induction e using Sym2.ind with | _ u v =>
        obtain ⟨huv, hnadj⟩ := (SimpleGraph.compl_adj G u v).mp he_compl
        exact (SimpleGraph.compl_adj G' (iso u) (iso v)).mpr
          ⟨iso.injective.ne huv, fun hadj' ↦ hnadj (iso.map_rel_iff.mp hadj')⟩
    exact hconj (Fintype.card V) G' hconn' F' hne' hsub'
      ((isMultiEdgeLMRIV_iso_iff iso F).mp hmulti)
  · intro hall n G hconn F hne hsub
    exact hall G hconn F hne hsub

end MultiEdgeLMRIV

/-! ### 5. Intended-Domain Connected Non-Vacuity Witness (`P_3` on `Fin 3`) -/

section ConnectedWitness

/-- The `3`-vertex path graph `P_3` on `Fin 3` with edges `{0, 1}` and `{1, 2}` and non-edge
`{0, 2}`. -/
def pathGraphFinThree : SimpleGraph (Fin 3) :=
  SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 1 2

theorem pathGraphFinThree_def :
    pathGraphFinThree = SimpleGraph.edge (0 : Fin 3) 1 ⊔ SimpleGraph.edge 1 2 := by rfl

private lemma neighborFinset_and_degree_pathGraphFinThree
    [DecidableRel pathGraphFinThree.Adj] :
    pathGraphFinThree.neighborFinset 0 = {1} ∧
      pathGraphFinThree.neighborFinset 1 = {0, 2} ∧
      pathGraphFinThree.neighborFinset 2 = {1} ∧
      (pathGraphFinThree.degree 0 : ℝ) = 1 ∧
      (pathGraphFinThree.degree 1 : ℝ) = 2 ∧
      (pathGraphFinThree.degree 2 : ℝ) = 1 := by
  have hnb0 : pathGraphFinThree.neighborFinset 0 = {1} := by
    ext x; fin_cases x <;> simp [pathGraphFinThree_def, SimpleGraph.edge_adj]
  have hnb1 : pathGraphFinThree.neighborFinset 1 = {0, 2} := by
    ext x; fin_cases x <;> simp [pathGraphFinThree_def, SimpleGraph.edge_adj]
  have hnb2 : pathGraphFinThree.neighborFinset 2 = {1} := by
    ext x; fin_cases x <;> simp [pathGraphFinThree_def, SimpleGraph.edge_adj]
  refine ⟨hnb0, hnb1, hnb2, ?_, ?_, ?_⟩
  · rw [← pathGraphFinThree.card_neighborFinset_eq_degree, hnb0]; simp
  · rw [← pathGraphFinThree.card_neighborFinset_eq_degree, hnb1]; norm_num
  · rw [← pathGraphFinThree.card_neighborFinset_eq_degree, hnb2]; simp

/-- Benchmark evaluation of `neighborDegSum` on the connected path graph `pathGraphFinThree`:
`S_0 = 2`, `S_1 = 2`, and `S_2 = 2`. -/
theorem neighborDegSum_pathGraphFinThree :
    neighborDegSum pathGraphFinThree 0 = 2 ∧
      neighborDegSum pathGraphFinThree 1 = 2 ∧
      neighborDegSum pathGraphFinThree 2 = 2 := by
  let _ := Classical.decRel pathGraphFinThree.Adj
  obtain ⟨hnb0, hnb1, hnb2, hd0, hd1, hd2⟩ := neighborFinset_and_degree_pathGraphFinThree
  refine ⟨?_, ?_, ?_⟩
  · rw [neighborDegSum_eq_sum_neighborFinset, hnb0, Finset.sum_singleton, hd1]
  · rw [neighborDegSum_eq_sum_neighborFinset, hnb1, Finset.sum_pair (by decide), hd0, hd2]; norm_num
  · rw [neighborDegSum_eq_sum_neighborFinset, hnb2, Finset.sum_singleton, hd1]

/-- Benchmark evaluation of `neighborDegSqSum` on the connected path graph `pathGraphFinThree`:
`T_0 = 4`, `T_1 = 2`, and `T_2 = 4`. -/
theorem neighborDegSqSum_pathGraphFinThree :
    neighborDegSqSum pathGraphFinThree 0 = 4 ∧
      neighborDegSqSum pathGraphFinThree 1 = 2 ∧
      neighborDegSqSum pathGraphFinThree 2 = 4 := by
  let _ := Classical.decRel pathGraphFinThree.Adj
  obtain ⟨hnb0, hnb1, hnb2, hd0, hd1, hd2⟩ := neighborFinset_and_degree_pathGraphFinThree
  refine ⟨?_, ?_, ?_⟩
  · rw [neighborDegSqSum_eq_sum_neighborFinset, hnb0, Finset.sum_singleton, hd1]; norm_num
  · rw [neighborDegSqSum_eq_sum_neighborFinset, hnb1, Finset.sum_pair (by decide), hd0, hd2]
    norm_num
  · rw [neighborDegSqSum_eq_sum_neighborFinset, hnb2, Finset.sum_singleton, hd1]; norm_num

/-- Joint intended-domain non-vacuity witness: `pathGraphFinThree` (`P_3` on `Fin 3`) is connected,
`s(0, 2)` is a genuine non-edge in `pathGraphFinThreeᶜ.edgeSet`, and neither two-place LMRIV nor
single-edge multi-edge LMRIV occurs upon adding `s(0, 2)`. -/
theorem pathGraphFinThree_connected_and_nonEdge :
    pathGraphFinThree.Connected ∧
      s((0 : Fin 3), 2) ∈ pathGraphFinThreeᶜ.edgeSet ∧
      ¬ IsTwoPlaceLMRIV pathGraphFinThree 0 2 ∧
      ¬ IsMultiEdgeLMRIV pathGraphFinThree {s(0, 2)} := by
  have hadj01 : pathGraphFinThree.Adj 0 1 := by
    simp [pathGraphFinThree_def, SimpleGraph.edge_adj]
  have hadj12 : pathGraphFinThree.Adj 1 2 := by
    simp [pathGraphFinThree_def, SimpleGraph.edge_adj]
  have hconn : pathGraphFinThree.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨1, fun x ↦ ?_⟩
    fin_cases x
    · exact hadj01.symm.reachable
    · exact SimpleGraph.Reachable.refl 1
    · exact hadj12.reachable
  have hnadj02 : ¬ pathGraphFinThree.Adj 0 2 := by
    simp [pathGraphFinThree_def, SimpleGraph.edge_adj]
  have hnonEdge : s((0 : Fin 3), 2) ∈ pathGraphFinThreeᶜ.edgeSet :=
    (SimpleGraph.compl_adj pathGraphFinThree 0 2).mpr ⟨by decide, hnadj02⟩
  refine ⟨hconn, hnonEdge, not_isTwoPlaceLMRIV hconn (by decide) hnadj02, ?_⟩
  exact not_isMultiEdgeLMRIV_of_card_eq_one hconn (Finset.card_singleton _)
    (by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact hnonEdge)

end ConnectedWitness

end Papers.arxiv_2605_01760
