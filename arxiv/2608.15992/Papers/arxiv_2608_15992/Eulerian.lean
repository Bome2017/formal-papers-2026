module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metrose Metsidik, Xian'an Jin, "Two
   conjectures on graphs and their edge-path matrices", arXiv:2608.15992,
   https://arxiv.org/abs/2608.15992. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeConnectivity.Mader
public import PaperLib.Combinatorics.SimpleGraph.Eulerian
public import Papers.arxiv_2608_15992.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

/-!
# Eulerian Graphs and Edge-Path Matrices

This module formalizes the characterization of Eulerian simple graphs via parity of their
edge-path matrices, corresponding to the third section of Metrose Metsidik and Xian'an Jin,
"Two conjectures on graphs and their edge-path matrices" (`arXiv:2608.15992`).

## Main declarations

- **Odd-degree edge-path parity**: `exists_ne_odd_edgePathMatrix_of_odd_degree`, showing via a
  Gomory–Hu cut tree that every odd-degree vertex `v` in a finite simple graph has an odd
  edge-path matrix entry `edgePathMatrix G v u` with some vertex `u ≠ v`.
- **Euler's theorem**: `euler_theorem` and `euler_theorem_of_isActiveConnected`.
- **Edge-path matrix characterization of Eulerian graphs**:
  `isEulerianGraph_iff_forall_even_edgePathMatrix_of_isActiveConnected`,
  `isEulerianGraph_iff_forall_even_edgePathMatrix`,
  `isEulerianGraph_iff_forall_even_edgeReachability_of_isActiveConnected`, and
  `isEulerianGraph_iff_forall_even_edgeReachability`.
- **Witnesses and counterexamples**: `nonvacuity_eulerian_cycleGraph_four`,
  `sharpness_isActiveConnected_sum_cycleGraph_three`, and
  `completeBipartiteGraph_two_three_counterexample`.

## Source correspondence

Corresponds to Section 3 of `arXiv:2608.15992`:
- `exists_ne_odd_edgePathMatrix_of_odd_degree`: repaired odd-degree edge-path parity lemma.
- `euler_theorem`: Euler's characterization of connected Eulerian graphs.
- `isEulerianGraph_iff_forall_even_edgePathMatrix_of_isActiveConnected` and
  `isEulerianGraph_iff_forall_even_edgePathMatrix`: characterization of Eulerian graphs via even
  entries of the edge-path matrix.
- `isEulerianGraph_iff_forall_even_edgeReachability_of_isActiveConnected` and
  `isEulerianGraph_iff_forall_even_edgeReachability`: local edge-connectivity formulation.

## Formalization Notes

- The opening lemma of Section 3 in `arXiv:2608.15992` asserts that an odd-degree vertex `v` has
  an odd number of edge-disjoint paths to at least one neighbor of `v`. On the complete bipartite
  graph `K_{2,3}` (`completeBipartiteGraph (Fin 2) (Fin 3)`), vertex `.inl 0` has odd degree `3`
  while every neighbor `.inr j` has degree `2` and edge connectivity `2` to `.inl 0`
  (`completeBipartiteGraph_two_three_counterexample`). Weakening neighbor adjacency to `u ≠ v`
  gives the valid statement `exists_ne_odd_edgePathMatrix_of_odd_degree` (attained in `K_{2,3}` at
  `u = .inl 1` with value `3`), which suffices for the main Eulerian characterization.
-/

public section

namespace Papers.arxiv_2608_15992

open Finset SimpleGraph

section CutTreeParityHelpers

variable {V : Type*}

private lemma pairCutCapacity_unitPairCapacity_eq_ncard_between [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    TauCeti.pairCutCapacity G.unitPairCapacity S =
      (G.between (S : Set V) (S : Set V)ᶜ).edgeSet.ncard := by
  classical
  rw [TauCeti.pairCutCapacity_def]
  have hsum :
      (∑ p : Sym2 V, if p.Crosses (S : Set V) then G.unitPairCapacity p else 0) =
        ∑ p : Sym2 V,
          if p ∈ (G.between (S : Set V) (S : Set V)ᶜ).edgeFinset then 1 else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    induction p using Sym2.ind with | _ x y =>
      have hmem :
          s(x, y) ∈ (G.between (S : Set V) (S : Set V)ᶜ).edgeFinset ↔
            s(x, y) ∈ G.edgeSet ∧ s(x, y).Crosses (S : Set V) := by
        rw [mem_edgeFinset, mem_edgeSet, G.between_adj, mem_edgeSet, Sym2.crosses_mk_iff]
        simp only [Set.mem_compl_iff, Finset.mem_coe]
        tauto
      by_cases hc : s(x, y).Crosses (S : Set V)
      · by_cases he : s(x, y) ∈ G.edgeSet
        · have hmem' : s(x, y) ∈ (G.between (S : Set V) (S : Set V)ᶜ).edgeFinset :=
            hmem.mpr ⟨he, hc⟩
          simp [hc, he, hmem']
        · have hnot : s(x, y) ∉ (G.between (S : Set V) (S : Set V)ᶜ).edgeFinset :=
            fun h ↦ he (hmem.mp h).1
          simp [hc, he, hnot]
      · have hnot : s(x, y) ∉ (G.between (S : Set V) (S : Set V)ᶜ).edgeFinset :=
          fun h ↦ hc (hmem.mp h).2
        simp [hc, hnot]
  rw [hsum, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← (G.between (S : Set V) (S : Set V)ᶜ).coe_edgeFinset, Set.ncard_coe_finset]

private lemma pairwiseDisjoint_edgeSide_neighborFinset [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (v : V) :
    Set.PairwiseDisjoint (T.neighborFinset v : Set V) (fun b ↦ T.edgeSide b v) := by
  classical
  intro b₁ hb₁ b₂ hb₂ hb₁₂
  rw [Finset.mem_coe, mem_neighborFinset] at hb₁ hb₂
  have hbr₁ : T.IsBridge s(b₁, v) :=
    isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hb₁.symm
  have hbr₂ : T.IsBridge s(b₂, v) :=
    isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hb₂.symm
  rw [Function.onFun, Finset.disjoint_right]
  intro x hx
  have hrt := (reachable_iff_reflTransGen b₂ x).mp (mem_edgeSide.mp hx)
  clear hx
  induction hrt with
  | refl => exact hbr₁.notMem_edgeSide_of_adj hb₂ hb₁₂.symm
  | @tail y z hby hyz ih =>
    have hbyr : (T.deleteEdges {s(b₂, v)}).Reachable b₂ y :=
      (reachable_iff_reflTransGen b₂ y).mpr hby
    have hyv : y ≠ v := by
      rintro rfl
      exact hbr₂.notMem_edgeSide (mem_edgeSide.mpr hbyr)
    have hzv : z ≠ v := by
      rintro rfl
      exact hbr₂.notMem_edgeSide (mem_edgeSide.mpr (hbyr.trans hyz.reachable))
    obtain ⟨hyzT, -⟩ := deleteEdges_adj.mp hyz
    exact mt (hyzT.mem_edgeSide_iff_of_ne hyv hzv).mpr ih

private lemma biUnion_edgeSide_neighborFinset [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (v : V) :
    (T.neighborFinset v).biUnion (fun b ↦ T.edgeSide b v) = Finset.univ.erase v := by
  ext x
  simp only [Finset.mem_biUnion, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨b, hvb, hxb⟩ rfl
    exact (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hvb.symm).notMem_edgeSide hxb
  · intro hxv
    exact (hT.connected.preconnected v x).exists_adj_mem_edgeSide hxv

end CutTreeParityHelpers

section EulerianTheorems

variable {V : Type*}

/-- **Odd-degree edge-path parity lemma** (repaired form): if a vertex `v` of a finite simple
graph `G` has odd degree, then there exists a distinct vertex `u ≠ v` such that
`edgePathMatrix G v u` is odd. -/
theorem exists_ne_odd_edgePathMatrix_of_odd_degree [Finite V] (G : SimpleGraph V) {v : V}
    [instV : Fintype (G.neighborSet v)] (hv : Odd (G.degree v)) :
    ∃ u : V, u ≠ v ∧ Odd (edgePathMatrix G v u) := by
  have := Fintype.ofFinite V
  classical
  have : Nonempty V := ⟨v⟩
  have hv_deg : Odd (@SimpleGraph.degree V G v (Subtype.fintype _)) := by
    have hdeg_eq :
        @SimpleGraph.degree V G v instV = @SimpleGraph.degree V G v (Subtype.fintype _) :=
      congrArg (@SimpleGraph.degree V G v) (Subsingleton.elim _ _)
    rwa [← hdeg_eq]
  obtain ⟨T, w, hT, hTw⟩ := G.exists_cutTree_edgeReachability
  have heven_total : Even (∑ x : V, @SimpleGraph.degree V G x (Subtype.fintype _)) := by
    rw [G.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  have hsplit_total :
      @SimpleGraph.degree V G v (Subtype.fintype _) +
        ∑ x ∈ Finset.univ.erase v, @SimpleGraph.degree V G x (Subtype.fintype _) =
        ∑ x : V, @SimpleGraph.degree V G x (Subtype.fintype _) :=
    Finset.add_sum_erase Finset.univ
      (fun x ↦ @SimpleGraph.degree V G x (Subtype.fintype _)) (Finset.mem_univ v)
  have hodd_erase :
      Odd (∑ x ∈ Finset.univ.erase v, @SimpleGraph.degree V G x (Subtype.fintype _)) := by
    rw [← Nat.not_even_iff_odd]
    intro hev_erase
    have hev_v : Even (@SimpleGraph.degree V G v (Subtype.fintype _)) :=
      (Nat.even_add.mp (hsplit_total ▸ heven_total)).mpr hev_erase
    exact (Nat.not_even_iff_odd.mpr hv_deg) hev_v
  have hsum_branches :
      ∑ x ∈ Finset.univ.erase v, @SimpleGraph.degree V G x (Subtype.fintype _) =
        ∑ b ∈ T.neighborFinset v,
          ∑ x ∈ T.edgeSide b v, @SimpleGraph.degree V G x (Subtype.fintype _) := by
    rw [← biUnion_edgeSide_neighborFinset hT.isTree v,
      Finset.sum_biUnion (pairwiseDisjoint_edgeSide_neighborFinset hT.isTree v)]
  have hex_odd :
      ∃ b ∈ T.neighborFinset v,
        ¬ Even (∑ x ∈ T.edgeSide b v, @SimpleGraph.degree V G x (Subtype.fintype _)) := by
    by_contra hnone
    push Not at hnone
    have hev_sum :
        Even (∑ b ∈ T.neighborFinset v,
          ∑ x ∈ T.edgeSide b v, @SimpleGraph.degree V G x (Subtype.fintype _)) :=
      Finset.sum_induction _ Even (fun _ _ ha hb ↦ ha.add hb) .zero hnone
    rw [← hsum_branches] at hev_sum
    exact (Nat.not_even_iff_odd.mpr hodd_erase) hev_sum
  obtain ⟨b, hbN, hodd_b⟩ := hex_odd
  have hvb : T.Adj v b := (T.mem_neighborFinset v b).mp hbN
  have hbv : T.Adj b v := hvb.symm
  have hnot_even_cut :
      ¬ Even (G.between (T.edgeSide b v : Set V) (T.edgeSide b v : Set V)ᶜ).edgeSet.ncard := by
    rwa [← even_sum_degree_iff_even_ncard_between_edgeSet (G := G) (T.edgeSide b v)]
  have hcut_eq :
      (G.between (T.edgeSide b v : Set V) (T.edgeSide b v : Set V)ᶜ).edgeSet.ncard =
        edgePathMatrix G v b := by
    rw [← pairCutCapacity_unitPairCapacity_eq_ncard_between, (hTw hbv).2, edgePathMatrix_symm]
    have hcoe : ((edgePathMatrix G b v : ℕ) : ℕ∞) = (w s(b, v) : ℕ∞) := by
      rw [coe_edgePathMatrix_of_ne G hbv.ne, (hTw hbv).1]
    exact (Nat.cast_injective hcoe).symm
  refine ⟨b, hbv.ne, ?_⟩
  rw [← Nat.not_even_iff_odd, ← hcut_eq]
  exact hnot_even_cut

/-- **Euler's theorem (active-connectivity form)**: a finite simple graph on a nonempty vertex type
that is actively connected is Eulerian if and only if every vertex has even degree. -/
theorem euler_theorem_of_isActiveConnected [Finite V] [Nonempty V] {G : SimpleGraph V}
    [instN : ∀ v, Fintype (G.neighborSet v)] (hact : G.IsActiveConnected) :
    IsEulerianGraph G ↔ ∀ v : V, Even (G.degree v) := by
  have := Fintype.ofFinite V
  classical
  rw [isEulerianGraph_iff, exists_vertex_closed_isEulerian_iff,
    and_iff_right ‹Nonempty V›, and_iff_right hact]
  refine forall_congr' fun v ↦ ?_
  have hdeg_eq :
      @SimpleGraph.degree V G v (instN v) = @SimpleGraph.degree V G v (Subtype.fintype _) :=
    congrArg (@SimpleGraph.degree V G v) (Subsingleton.elim _ _)
  rw [hdeg_eq]

/-- **Euler's theorem**: a finite connected simple graph is Eulerian if and only if every vertex has
even degree. -/
theorem euler_theorem [Finite V] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    (hconn : G.Connected) :
    IsEulerianGraph G ↔ ∀ v : V, Even (G.degree v) :=
  have : Nonempty V := hconn.nonempty
  euler_theorem_of_isActiveConnected hconn.isActiveConnected

/-- **Characterization of Eulerian graphs by even edge-path matrices (active-connectivity form)**:
an actively connected finite simple graph on a nonempty vertex type is Eulerian if and only if
every entry of `edgePathMatrix G` is even. -/
theorem isEulerianGraph_iff_forall_even_edgePathMatrix_of_isActiveConnected
    [Finite V] [Nonempty V] {G : SimpleGraph V} (hact : G.IsActiveConnected) :
    IsEulerianGraph G ↔ ∀ u v : V, Even (edgePathMatrix G u v) := by
  have := Fintype.ofFinite V
  classical
  constructor
  · intro hEul u v
    have heven : ∀ w : V, Even (G.degree w) :=
      (euler_theorem_of_isActiveConnected hact).mp hEul
    by_cases huv : u = v
    · subst huv; simp
    · obtain ⟨T, w, hT, hTw⟩ := G.exists_cutTree_edgeReachability
      obtain ⟨p, hp, -⟩ := hT.isTree.existsUnique_path u v
      obtain ⟨e, he, hwe⟩ := hT.exists_weight_eq huv hp
      induction e using Sym2.ind with | _ a b =>
        have hab : T.Adj a b := p.adj_of_mem_edges he
        have hcoe :
            ((edgePathMatrix G u v : ℕ) : ℕ∞) =
              ((TauCeti.TerminalCut.pairMinimumValue
                (TauCeti.pairCutCapacity G.unitPairCapacity) u v : ℕ) : ℕ∞) := by
          rw [coe_edgePathMatrix_of_ne G huv, G.edgeReachability_eq_pairMinimumValue huv]
        have hep_eq :
            edgePathMatrix G u v =
              (G.between (T.edgeSide a b : Set V) (T.edgeSide a b : Set V)ᶜ).edgeSet.ncard := by
          calc
            edgePathMatrix G u v
              = TauCeti.TerminalCut.pairMinimumValue
                  (TauCeti.pairCutCapacity G.unitPairCapacity) u v := Nat.cast_injective hcoe
            _ = w s(a, b) := hwe.symm
            _ = TauCeti.pairCutCapacity G.unitPairCapacity (T.edgeSide a b) := (hTw hab).2.symm
            _ = (G.between (T.edgeSide a b : Set V) (T.edgeSide a b : Set V)ᶜ).edgeSet.ncard :=
              pairCutCapacity_unitPairCapacity_eq_ncard_between G (T.edgeSide a b)
        rw [hep_eq]
        exact forall_even_degree_iff_forall_even_ncard_between_edgeSet.mp heven
          (T.edgeSide a b : Set V)
  · intro heven_ep
    refine (euler_theorem_of_isActiveConnected hact).mpr fun v ↦ ?_
    by_contra hodd
    obtain ⟨u, -, hodd_ep⟩ :=
      exists_ne_odd_edgePathMatrix_of_odd_degree G (Nat.not_even_iff_odd.mp hodd)
    exact (Nat.not_even_iff_odd.mpr hodd_ep) (heven_ep v u)

/-- **Characterization of Eulerian graphs by even edge-path matrices**: a finite connected simple
graph is Eulerian if and only if every entry of its edge-path matrix `edgePathMatrix G` is even. -/
theorem isEulerianGraph_iff_forall_even_edgePathMatrix [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    IsEulerianGraph G ↔ ∀ u v : V, Even (edgePathMatrix G u v) :=
  have : Nonempty V := hconn.nonempty
  isEulerianGraph_iff_forall_even_edgePathMatrix_of_isActiveConnected hconn.isActiveConnected

/-- **Local edge-connectivity characterization of Eulerian graphs (active-connectivity form)**:
an actively connected finite simple graph on a nonempty vertex type is Eulerian if and only if the
local edge connectivity `(G.edgeReachability u v).toNat` is even for every pair `u ≠ v`. -/
theorem isEulerianGraph_iff_forall_even_edgeReachability_of_isActiveConnected
    [Finite V] [Nonempty V] {G : SimpleGraph V} (hact : G.IsActiveConnected) :
    IsEulerianGraph G ↔ ∀ u v : V, u ≠ v → Even (G.edgeReachability u v).toNat := by
  rw [isEulerianGraph_iff_forall_even_edgePathMatrix_of_isActiveConnected hact]
  constructor
  · intro h u v huv
    rw [← edgePathMatrix_of_ne G huv]
    exact h u v
  · intro h u v
    by_cases huv : u = v
    · subst huv; simp
    · rw [edgePathMatrix_of_ne G huv]
      exact h u v huv

/-- **Local edge-connectivity characterization of Eulerian graphs**: a finite connected simple
graph is Eulerian if and only if `(G.edgeReachability u v).toNat` is even for all `u ≠ v`. -/
theorem isEulerianGraph_iff_forall_even_edgeReachability [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    IsEulerianGraph G ↔ ∀ u v : V, u ≠ v → Even (G.edgeReachability u v).toNat :=
  have : Nonempty V := hconn.nonempty
  isEulerianGraph_iff_forall_even_edgeReachability_of_isActiveConnected hconn.isActiveConnected

end EulerianTheorems

section WitnessesAndCounterexamples

/-- Non-vacuity witness on `cycleGraph 4`: nontrivial, connected, Eulerian, and every entry of
`edgePathMatrix (cycleGraph 4)` is even. -/
theorem nonvacuity_eulerian_cycleGraph_four :
    Nontrivial (Fin 4) ∧ (cycleGraph 4).Connected ∧ IsEulerianGraph (cycleGraph 4) ∧
      ∀ u v : Fin 4, Even (edgePathMatrix (cycleGraph 4) u v) := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have heul : IsEulerianGraph (cycleGraph 4) :=
    (euler_theorem hconn).mpr fun v ↦ by rw [cycleGraph_degree_three_le]; exact even_two
  exact ⟨inferInstance, hconn, heul,
    (isEulerianGraph_iff_forall_even_edgePathMatrix hconn).mp heul⟩

/-- Sharpness witness for active connectivity on `cycleGraph 3 ⊕g cycleGraph 3`: every entry of
the edge-path matrix is even, yet the disjoint sum fails active connectivity and is not Eulerian. -/
theorem sharpness_isActiveConnected_sum_cycleGraph_three :
    ¬ (cycleGraph 3 ⊕g cycleGraph 3).IsActiveConnected ∧
      ¬ IsEulerianGraph (cycleGraph 3 ⊕g cycleGraph 3) ∧
      ∀ u v : Fin 3 ⊕ Fin 3, Even (edgePathMatrix (cycleGraph 3 ⊕g cycleGraph 3) u v) := by
  have hw := SimpleGraph.eulerian_witness_sum_cycleGraph_three
  have hnotEul : ¬ IsEulerianGraph (cycleGraph 3 ⊕g cycleGraph 3) := by
    rw [isEulerianGraph_iff]
    intro ⟨u, p, hp⟩
    exact hw.2.2.2 ⟨u, u, p, hp⟩
  refine ⟨hw.2.2.1, hnotEul, fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; simp
  · have h_diag : ∀ a b : Fin 3, a ≠ b →
        edgePathMatrix (cycleGraph 3 ⊕g cycleGraph 3) (.inl a) (.inl b) = 2 := by
      intro a b hab
      have hle : edgePathMatrix (cycleGraph 3 ⊕g cycleGraph 3) (.inl a) (.inl b) ≤ 2 := by
        have hd := edgePathMatrix_le_degree (cycleGraph 3 ⊕g cycleGraph 3)
          (u := (.inl a : Fin 3 ⊕ Fin 3)) (.inl b)
        have hdeg_inl : (cycleGraph 3 ⊕g cycleGraph 3).degree (.inl a) = 2 := by
          calc
            (cycleGraph 3 ⊕g cycleGraph 3).degree (.inl a)
              = Fintype.card ((cycleGraph 3 ⊕g cycleGraph 3).neighborSet (.inl a)) :=
                (card_neighborSet_eq_degree _ _).symm
            _ = Fintype.card ((cycleGraph 3).neighborSet a) := by
                refine Fintype.card_congr
                  { toFun := fun x ↦ match x with
                      | ⟨.inl b, hb⟩ => ⟨b, by simpa using hb⟩
                      | ⟨.inr _, hb⟩ => absurd hb (by simp)
                    invFun := fun y ↦ ⟨.inl y.1, by
                      rw [neighborSet_sum_inl]
                      exact Set.mem_image_of_mem Sum.inl y.2⟩
                    left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> [rfl; exact absurd hx (by simp)]
                    right_inv := fun _ ↦ rfl }
            _ = (cycleGraph 3).degree a := card_neighborSet_eq_degree _ _
            _ = 2 := cycleGraph_degree_three_le
        rwa [hdeg_inl] at hd
      have hge : 2 ≤ edgePathMatrix (cycleGraph 3 ⊕g cycleGraph 3) (.inl a) (.inl b) := by
        have hc3 : edgePathMatrix (cycleGraph 3) a b = 2 := by
          rw [edgePathMatrix_cycleGraph (by decide)]
          simp [Matrix.smul_apply, hab]
        obtain ⟨P, hcard, hdisj⟩ :=
          (le_edgePathMatrix_iff_exists_paths (cycleGraph 3) hab 2).mp hc3.ge
        let liftPath : {p : (cycleGraph 3).Walk a b // p.IsPath} →
            {p : (cycleGraph 3 ⊕g cycleGraph 3).Walk (.inl a) (.inl b) // p.IsPath} := fun p ↦
          ⟨p.1.map (Embedding.sumInl (G := cycleGraph 3) (H := cycleGraph 3)).toHom,
            p.2.map (Embedding.sumInl (G := cycleGraph 3) (H := cycleGraph 3)).injective⟩
        have hinj : Function.Injective liftPath := fun p₁ p₂ hp ↦ Subtype.ext
          (Walk.map_injective_of_injective
            (Embedding.sumInl (G := cycleGraph 3) (H := cycleGraph 3)).injective
            _ _ (congrArg Subtype.val hp))
        rw [le_edgePathMatrix_iff_exists_paths (cycleGraph 3 ⊕g cycleGraph 3)
          (by simpa using hab) 2]
        classical
        refine ⟨P.image liftPath, by rw [Finset.card_image_of_injective _ hinj, hcard], ?_⟩
        intro p hp q hq hpq
        simp only [Finset.mem_image] at hp hq
        obtain ⟨p₀, hp₀, rfl⟩ := hp
        obtain ⟨q₀, hq₀, rfl⟩ := hq
        have hpq₀ : p₀ ≠ q₀ := fun h ↦ hpq (by subst h; rfl)
        have hdisj₀ := List.disjoint_left.mp (hdisj p₀ hp₀ q₀ hq₀ hpq₀)
        rw [List.disjoint_left]
        intro e hep heq
        change e ∈ (p₀.1.map
          (Embedding.sumInl (G := cycleGraph 3) (H := cycleGraph 3)).toHom).edges at hep
        change e ∈ (q₀.1.map
          (Embedding.sumInl (G := cycleGraph 3) (H := cycleGraph 3)).toHom).edges at heq
        rw [Walk.edges_map, List.mem_map] at hep heq
        obtain ⟨e₁, he₁, rfl⟩ := hep
        obtain ⟨e₂, he₂, heq'⟩ := heq
        have he12 : e₁ = e₂ :=
          Sym2.map.injective
            (Embedding.sumInl (G := cycleGraph 3) (H := cycleGraph 3)).injective heq'.symm
        exact hdisj₀ he₁ (he12 ▸ he₂)
      omega
    rcases u with a | a <;> rcases v with b | b
    · have hab : a ≠ b := fun h ↦ huv (congrArg Sum.inl h)
      rw [h_diag a b hab]; exact even_two
    · have hzero : edgePathMatrix (cycleGraph 3 ⊕g cycleGraph 3) (.inl a) (.inr b) = 0 := by
        by_contra hpos
        have hge : 1 ≤ edgePathMatrix (cycleGraph 3 ⊕g cycleGraph 3) (.inl a) (.inr b) := by omega
        have hreach : (cycleGraph 3 ⊕g cycleGraph 3).Reachable (.inl a) (.inr b) :=
          isEdgeReachable_one.mp
            ((le_edgePathMatrix_iff_isEdgeReachable _ huv 1).mp hge)
        exact not_reachable_sum_inl_inr a b hreach
      rw [hzero]; exact Even.zero
    · have hzero : edgePathMatrix (cycleGraph 3 ⊕g cycleGraph 3) (.inr a) (.inl b) = 0 := by
        rw [edgePathMatrix_symm]
        by_contra hpos
        have hge : 1 ≤ edgePathMatrix (cycleGraph 3 ⊕g cycleGraph 3) (.inl b) (.inr a) := by omega
        have hreach : (cycleGraph 3 ⊕g cycleGraph 3).Reachable (.inl b) (.inr a) :=
          isEdgeReachable_one.mp
            ((le_edgePathMatrix_iff_isEdgeReachable _ (Ne.symm huv) 1).mp hge)
        exact not_reachable_sum_inl_inr b a hreach
      rw [hzero]; exact Even.zero
    · have hab : a ≠ b := fun h ↦ huv (congrArg Sum.inr h)
      have hcomm :
          edgePathMatrix (cycleGraph 3 ⊕g cycleGraph 3) (.inr a) (.inr b) =
            edgePathMatrix (cycleGraph 3 ⊕g cycleGraph 3) (.inl a) (.inl b) := by
        have hiso := edgePathMatrix_iso
          (Iso.sumComm (G := cycleGraph 3) (H := cycleGraph 3)) (.inr a) (.inr b)
        simpa [Iso.sumComm] using hiso.symm
      rw [hcomm, h_diag a b hab]; exact even_two

/-- Counterexample on `K_{2,3}` (`completeBipartiteGraph (Fin 2) (Fin 3)`): the graph is finite
and connected, `.inl 0` has odd degree `3`, every neighbor `u` of `.inl 0` has even entry
`edgePathMatrix (completeBipartiteGraph (Fin 2) (Fin 3)) (.inl 0) u = 2`, while the non-neighbor
`.inl 1` has odd entry `3`. -/
theorem completeBipartiteGraph_two_three_counterexample :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Connected ∧
      (by classical exact Odd ((completeBipartiteGraph (Fin 2) (Fin 3)).degree (.inl 0))) ∧
      (∀ u : Fin 2 ⊕ Fin 3, (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl 0) u →
        edgePathMatrix (completeBipartiteGraph (Fin 2) (Fin 3)) (.inl 0) u = 2 ∧
          Even (edgePathMatrix (completeBipartiteGraph (Fin 2) (Fin 3)) (.inl 0) u)) ∧
      edgePathMatrix (completeBipartiteGraph (Fin 2) (Fin 3)) (.inl 0) (.inl 1) = 3 := by
  let K := completeBipartiteGraph (Fin 2) (Fin 3)
  classical
  have hconn : K.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have hreach0 : ∀ z : Fin 2 ⊕ Fin 3, K.Reachable (.inl 0) z := by
      rintro (i | j)
      · exact (by simp [K] : K.Adj (.inl 0) (.inr 0)).reachable.trans
          (by simp [K] : K.Adj (.inr 0) (.inl i)).reachable
      · exact (by simp [K] : K.Adj (.inl 0) (.inr j)).reachable
    exact (hreach0 x).symm.trans (hreach0 y)
  have hdeg0 : ∀ inst : Fintype (K.neighborSet (.inl 0)),
      @SimpleGraph.degree _ K (.inl 0) inst = 3 := fun inst ↦ by
    rw [← @SimpleGraph.card_neighborSet_eq_degree _ K (.inl 0) inst]
    refine (Fintype.card_congr ?_).trans (Fintype.card_fin 3)
    exact
      { toFun := fun x ↦ match x with
          | ⟨.inr j, _⟩ => j
          | ⟨.inl _, h⟩ => absurd h (by simp [K])
        invFun := fun j ↦ ⟨.inr j, by simp [K]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          cases x with
          | inl _ => simp [K] at hx
          | inr _ => rfl
        right_inv := fun _ ↦ rfl }
  have hdegj : ∀ (j : Fin 3) (inst : Fintype (K.neighborSet (.inr j))),
      @SimpleGraph.degree _ K (.inr j) inst = 2 := fun j inst ↦ by
    rw [← @SimpleGraph.card_neighborSet_eq_degree _ K (.inr j) inst]
    refine (Fintype.card_congr ?_).trans (Fintype.card_fin 2)
    exact
      { toFun := fun x ↦ match x with
          | ⟨.inl i, _⟩ => i
          | ⟨.inr _, h⟩ => absurd h (by simp [K])
        invFun := fun i ↦ ⟨.inl i, by simp [K]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          cases x with
          | inl _ => rfl
          | inr _ => simp [K] at hx
        right_inv := fun _ ↦ rfl }
  have hadj_val : ∀ u : Fin 2 ⊕ Fin 3, K.Adj (.inl 0) u → edgePathMatrix K (.inl 0) u = 2 := by
    rintro (i | j) hu
    · simp [K] at hu
    · have hne : (.inl 0 : Fin 2 ⊕ Fin 3) ≠ .inr j := by simp
      have hle : edgePathMatrix K (.inl 0) (.inr j) ≤ 2 := by
        rw [edgePathMatrix_symm]
        have hdeg := edgePathMatrix_le_degree K (u := (.inr j : Fin 2 ⊕ Fin 3)) (.inl 0)
        rwa [hdegj j _] at hdeg
      have hge : 2 ≤ edgePathMatrix K (.inl 0) (.inr j) := by
        rw [le_edgePathMatrix_iff_exists_paths K hne 2]
        let k : Fin 3 := j + 1
        have hkj : k ≠ j := by fin_cases j <;> decide
        let p₁ : K.Walk (.inl 0) (.inr j) := Walk.cons (v := .inr j) (by simp [K]) Walk.nil
        let p₂ : K.Walk (.inl 0) (.inr j) :=
          Walk.cons (v := .inr k) (by simp [K])
            (Walk.cons (v := .inl 1) (by simp [K])
              (Walk.cons (v := .inr j) (by simp [K]) Walk.nil))
        have hp₁ : p₁.IsPath := by simp [p₁]
        have hp₂ : p₂.IsPath := by
          rw [Walk.isPath_def]
          simp [p₂, k, hkj]
        have hne_p : (⟨p₁, hp₁⟩ : {p : K.Walk (.inl 0) (.inr j) // p.IsPath}) ≠ ⟨p₂, hp₂⟩ := by
          intro h
          have hlen := congrArg (fun x ↦ x.1.length) h
          simp [p₁, p₂] at hlen
        have hdisj : p₁.edges.Disjoint p₂.edges := by
          simp only [p₁, p₂, Walk.edges_cons, Walk.edges_nil, List.disjoint_cons_left,
            List.disjoint_nil_left, List.mem_cons, List.not_mem_nil, or_false, and_true, not_or]
          refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact hkj (Sum.inr.inj h2).symm
          · simp at h1
          · simp at h1
          · exact absurd (Sum.inl.inj h1) (by decide)
          · exact absurd (Sum.inl.inj h1) (by decide)
          · simp at h1
        refine ⟨{⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩}, Finset.card_pair hne_p, ?_⟩
        intro q₁ hq₁ q₂ hq₂ hqq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq₁ hq₂
        rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
        · exact (hqq rfl).elim
        · exact hdisj
        · exact hdisj.symm
        · exact (hqq rfl).elim
      omega
  have h01 : edgePathMatrix K (.inl 0) (.inl 1) = 3 := by
    have hne : (.inl 0 : Fin 2 ⊕ Fin 3) ≠ .inl 1 := by decide
    have hle : edgePathMatrix K (.inl 0) (.inl 1) ≤ 3 := by
      have hdeg := edgePathMatrix_le_degree K (u := (.inl 0 : Fin 2 ⊕ Fin 3)) (.inl 1)
      rwa [hdeg0 _] at hdeg
    have hge : 3 ≤ edgePathMatrix K (.inl 0) (.inl 1) := by
      rw [le_edgePathMatrix_iff_exists_paths K hne 3]
      let q : Fin 3 → K.Walk (.inl 0) (.inl 1) := fun j ↦
        Walk.cons (v := .inr j) (by simp [K]) (Walk.cons (v := .inl 1) (by simp [K]) Walk.nil)
      have hqp : ∀ j, (q j).IsPath := fun j ↦ by
        rw [Walk.isPath_def]
        simp [q]
      have hinj : Function.Injective (fun j : Fin 3 ↦
          (⟨q j, hqp j⟩ : {p : K.Walk (.inl 0) (.inl 1) // p.IsPath})) := by
        intro j₁ j₂ hj
        simpa [q] using congrArg (fun x ↦ x.1.support) hj
      refine ⟨Finset.univ.image (fun j ↦ ⟨q j, hqp j⟩),
        by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin], ?_⟩
      intro p hp r hr hpr
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp hr
      obtain ⟨j₁, rfl⟩ := hp
      obtain ⟨j₂, rfl⟩ := hr
      have hj : j₁ ≠ j₂ := fun h ↦ hpr (by subst h; rfl)
      simp only [q, Walk.edges_cons, Walk.edges_nil, List.disjoint_cons_left,
        List.disjoint_nil_left, List.mem_cons, List.not_mem_nil, or_false, and_true, not_or]
      refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
      · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hj (Sum.inr.inj h2)
        · simp at h1
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · simp at h1
        · exact absurd (Sum.inl.inj h1) (by decide)
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp at h1
        · simp at h2
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hj (Sum.inr.inj h1)
        · simp at h1
    omega
  refine ⟨hconn, ?_, fun u hu ↦ ⟨hadj_val u hu, by rw [hadj_val u hu]; exact even_two⟩, h01⟩
  rw [hdeg0 _]
  exact ⟨1, rfl⟩

end WitnessesAndCounterexamples

end Papers.arxiv_2608_15992
