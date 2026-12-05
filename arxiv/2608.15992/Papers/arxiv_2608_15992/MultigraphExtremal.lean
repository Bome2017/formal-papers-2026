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

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Papers.arxiv_2608_15992.StrictBound
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.MinimumCut.Graph

/-!
# Minimally Edge-Connected Graphs and Multigraph Extremal Bounds for `arXiv:2608.15992`

This module formalizes under standard Lean axioms Remarks 1 and 2 from Section 2 of Metrose
Metsidik and Xian'an Jin, "Two conjectures on graphs and their edge-path matrices"
(`arXiv:2608.15992`):

1. **Remark 1 (Minimally `$q$-edge-connected` simple graphs and Mader's gap)**:
   - `IsMinimallyEdgeConnected G k`: `G` is `k`-edge-connected and deleting any edge `e ∈ E(G)`
     destroys `k`-edge-connectivity.
   - `isMinimallyEdgeConnected_of_edgePathMatrix_eq`: on a finite vertex type,
     `edgePathMatrix G = q • offDiagOnes V` implies `IsMinimallyEdgeConnected G q`.
   - `mader_minus_kCactus_bound_eq_rat` and `mader_minus_kCactus_bound_pos`: exact algebraic gap
     `q * (n - q) - (q + 1) * (n - 1) / 2 = (n - 2 * q - 1) * (q - 1) / 2` between Mader's bound
     and the `$q$-cactus` bound.
   - `isMinimallyEdgeConnected_cycleGraph_four`: positive witness on `cycleGraph 4`.

2. **Remark 2 (Multigraph edge-count bound and sharp path-of-bananas family)**:
   - `ncard_edgeSet_le_of_loopless_edgeReachability_le`: for any finite loopless multigraph
     `G : Graph α β` whose distinct actual vertices satisfy `G.edgeReachability x y ≤ q`,
     `G.edgeSet.ncard ≤ q * (G.vertexSet.ncard - 1)` (proved via a unit-capacity Gomory–Hu cut
     tree `Graph.exists_isUnitCutTree`).
   - `ncard_edgeSet_le_of_loopless_edgeReachability_eq`: specialization when every pair of
     distinct actual vertices has `G.edgeReachability x y = q`.
   - `pathBananaGraph n q` and `pathBananaGraph_witness`: for all `n, q : ℕ` with `1 ≤ n`, a
     loopless multigraph on `Fin n` with `q` parallel edges between consecutive vertices, having
     `n` vertices, `q * (n - 1)` edges, `edgeReachability x y = q` for all `x ≠ y`, `q`-edge
     connectivity, and minimal `q`-edge-connectivity whenever `1 ≤ q`.

## Main declarations

- `IsMinimallyEdgeConnected`, `isMinimallyEdgeConnected_def`, `isMinimallyEdgeConnected_iff`,
  `IsMinimallyEdgeConnected.iso`, `isMinimallyEdgeConnected_of_edgePathMatrix_eq`
- `mader_minus_kCactus_bound_eq_rat`, `mader_minus_kCactus_bound_pos`,
  `isMinimallyEdgeConnected_cycleGraph_four`
- `ncard_edgeSet_le_of_loopless_edgeReachability_le`,
  `ncard_edgeSet_le_of_loopless_edgeReachability_eq`
- `pathBananaGraph`, `pathBananaGraph_witness`

## Source correspondence

Corresponds to the two remarks at the end of Section 2 of `arXiv:2608.15992`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15992

open Finset Matrix SimpleGraph
open scoped PaperLib.MatrixEntrywiseOrder

section MinimallyEdgeConnected

/-- A simple graph `G` is **minimally `k`-edge-connected** if `G` is `k`-edge-connected and for
every edge `e ∈ G.edgeSet`, `G.deleteEdges {e}` is not `k`-edge-connected. -/
def IsMinimallyEdgeConnected {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.IsEdgeConnected k ∧ ∀ e ∈ G.edgeSet, ¬(G.deleteEdges {e}).IsEdgeConnected k

/-- Definitional expansion of `IsMinimallyEdgeConnected`. -/
theorem isMinimallyEdgeConnected_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsMinimallyEdgeConnected G k =
      (G.IsEdgeConnected k ∧ ∀ e ∈ G.edgeSet, ¬(G.deleteEdges {e}).IsEdgeConnected k) := rfl

/-- Logical characterization of `IsMinimallyEdgeConnected`. -/
@[simp, grind =]
theorem isMinimallyEdgeConnected_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsMinimallyEdgeConnected G k ↔
      G.IsEdgeConnected k ∧ ∀ e ∈ G.edgeSet, ¬(G.deleteEdges {e}).IsEdgeConnected k := Iff.rfl

private lemma isMinimallyEdgeConnected_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ} (h : IsMinimallyEdgeConnected G k) :
    IsMinimallyEdgeConnected H k := by
  refine ⟨(φ.isEdgeConnected_iff (k := k)).mpr h.1, fun e he hconn ↦ ?_⟩
  let e₀ : Sym2 V := Sym2.map φ.symm e
  have he₀ : e₀ ∈ G.edgeSet := by
    induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeSet] at he
      simpa [e₀, mem_edgeSet] using (φ.symm.map_adj_iff).mpr he
  have hnot := h.2 e₀ he₀
  apply hnot
  intro u v F hF
  let F' : Set (Sym2 W) := Sym2.map φ '' F
  have hF' : F'.encard < (k : ℕ∞) :=
    (Set.encard_image_le _ _).trans_lt hF
  have hr : ((H.deleteEdges {e}).deleteEdges F').Reachable (φ u) (φ v) := hconn (φ u) (φ v) hF'
  obtain ⟨p⟩ := hr
  suffices hwalk : ∀ {a b : W},
      ((H.deleteEdges {e}).deleteEdges F').Walk a b →
        ((G.deleteEdges {e₀}).deleteEdges F).Reachable (φ.symm a) (φ.symm b) by
    simpa using hwalk p
  intro a b w
  induction w with
  | nil => exact .rfl
  | @cons x y z hxy _ ih =>
    obtain ⟨hxy_del, hnotF'⟩ := deleteEdges_adj.mp hxy
    obtain ⟨hxyH, hne_e⟩ := deleteEdges_adj.mp hxy_del
    have hxyG : G.Adj (φ.symm x) (φ.symm y) := (φ.symm.map_adj_iff).mpr hxyH
    have hne_e₀ : s(φ.symm x, φ.symm y) ∉ ({e₀} : Set (Sym2 V)) := by
      intro hmem
      rw [Set.mem_singleton_iff] at hmem
      apply hne_e
      rw [Set.mem_singleton_iff]
      have := congrArg (Sym2.map φ) hmem
      simpa [e₀, Sym2.map_map] using this
    have hnotF : s(φ.symm x, φ.symm y) ∉ F := by
      intro hmem
      apply hnotF'
      refine ⟨s(φ.symm x, φ.symm y), hmem, ?_⟩
      simp
    exact (Adj.reachable (deleteEdges_adj.mpr ⟨deleteEdges_adj.mpr ⟨hxyG, hne_e₀⟩, hnotF⟩)).trans ih

/-- Graph isomorphisms preserve `IsMinimallyEdgeConnected`. -/
theorem IsMinimallyEdgeConnected.iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (k : ℕ) :
    IsMinimallyEdgeConnected G k ↔ IsMinimallyEdgeConnected H k :=
  ⟨isMinimallyEdgeConnected_of_iso φ, isMinimallyEdgeConnected_of_iso φ.symm⟩

/-- If a finite simple graph `G` satisfies `edgePathMatrix G = q • offDiagOnes V`, then `G` is
minimally `q`-edge-connected. -/
theorem isMinimallyEdgeConnected_of_edgePathMatrix_eq {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {q : ℕ} (hEP : edgePathMatrix G = q • offDiagOnes V) :
    IsMinimallyEdgeConnected G q := by
  have := Fintype.ofFinite V
  classical
  have hconn : G.IsEdgeConnected q := by
    intro u v
    by_cases huv : u = v
    · subst huv; exact .rfl
    · refine (le_edgePathMatrix_iff_isEdgeReachable G huv q).mp ?_
      rw [(edgePathMatrix_eq_smul_offDiagOnes_iff G q).mp hEP u v huv]
  refine ⟨hconn, fun e he hdel ↦ ?_⟩
  induction e using Sym2.ind with | _ u v =>
    have huv_adj : G.Adj u v := G.mem_edgeSet.mp he
    have huv : u ≠ v := huv_adj.ne
    have hq_val : edgePathMatrix G u v = q :=
      (edgePathMatrix_eq_smul_offDiagOnes_iff G q).mp hEP u v huv
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · have h1 : 1 ≤ edgePathMatrix G u v :=
        (le_edgePathMatrix_iff_isEdgeReachable G huv 1).mpr
          (isEdgeReachable_one.mpr huv_adj.reachable)
      omega
    · have hnot_q1 : ¬ G.IsEdgeReachable ((q + 1 : ℕ) : ℕ∞) u v := by
        rw [← le_edgePathMatrix_iff_isEdgeReachable G huv (q + 1), hq_val]
        omega
      simp only [SimpleGraph.IsEdgeReachable] at hnot_q1
      push Not at hnot_q1
      obtain ⟨K, hK_lt, hK_unreach⟩ := hnot_q1
      let S : Finset V := Finset.univ.filter fun z ↦ (G.deleteEdges K).Reachable u z
      have huS : u ∈ S := by simp [S]
      have hvS : v ∉ S := by simpa [S] using hK_unreach
      let C : Set (Sym2 V) := (G.between (S : Set V) (S : Set V)ᶜ).edgeSet
      have hC_sub_K : C ⊆ K := by
        intro f hf
        induction f using Sym2.ind with | _ a b =>
          rw [mem_edgeSet, G.between_adj] at hf
          obtain ⟨habG, ⟨haS, hbS⟩ | ⟨haS, hbS⟩⟩ := hf
          · by_contra hfK
            have hr_u : (G.deleteEdges K).Reachable u a := (Finset.mem_filter.mp haS).2
            have hr_ab : (G.deleteEdges K).Reachable a b :=
              (deleteEdges_adj.mpr ⟨habG, hfK⟩).reachable
            exact hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hr_u.trans hr_ab⟩)
          · by_contra hfK
            have hr_u : (G.deleteEdges K).Reachable u b := (Finset.mem_filter.mp hbS).2
            have hr_ba : (G.deleteEdges K).Reachable b a :=
              (deleteEdges_adj.mpr ⟨habG.symm, by rwa [Sym2.eq_swap]⟩).reachable
            exact haS (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hr_u.trans hr_ba⟩)
      have heC : s(u, v) ∈ C := by
        rw [mem_edgeSet, G.between_adj]
        exact ⟨huv_adj, .inl ⟨huS, hvS⟩⟩
      let F : Set (Sym2 V) := C \ {s(u, v)}
      have hC_enc : C.encard ≤ (q : ℕ∞) :=
        Order.le_of_lt_add_one ((Set.encard_le_encard hC_sub_K).trans_lt (by simpa using hK_lt))
      have hF_lt : F.encard < (q : ℕ∞) := by
        have hdiff : C = insert s(u, v) F := (Set.insert_sdiff_self_of_mem heC).symm
        have hnotF : s(u, v) ∉ F := fun h ↦ h.2 rfl
        rw [hdiff, Set.encard_insert_of_notMem hnotF] at hC_enc
        have hF_fin : F.Finite := Set.toFinite F
        have hm : F.encard = (hF_fin.toFinset.card : ℕ∞) :=
          hF_fin.encard_eq_coe_toFinset_card
        rw [hm] at hC_enc ⊢
        exact_mod_cast (by
          have : hF_fin.toFinset.card + 1 ≤ q := by exact_mod_cast hC_enc
          omega : hF_fin.toFinset.card < q)
      have hr_del : ((G.deleteEdges {s(u, v)}).deleteEdges F).Reachable u v := hdel u v hF_lt
      obtain ⟨w⟩ := hr_del
      suffices hstay : ∀ {a b : V},
          ((G.deleteEdges {s(u, v)}).deleteEdges F).Walk a b → a ∈ S → b ∈ S from
        hvS (hstay w huS)
      intro a b p ha
      induction p with
      | nil => exact ha
      | @cons x y z hxy _ ih =>
        refine ih (by_contra fun hy ↦ ?_)
        obtain ⟨hxy_del, hnotF⟩ := deleteEdges_adj.mp hxy
        obtain ⟨hxyG, hne_uv⟩ := deleteEdges_adj.mp hxy_del
        have hxyC : s(x, y) ∈ C := by
          rw [mem_edgeSet, G.between_adj]
          exact ⟨hxyG, .inl ⟨ha, hy⟩⟩
        exact hnotF ⟨hxyC, hne_uv⟩

/-- For any `n, q : ℚ`, the difference between Mader's minimally `$q$-edge-connected` bound
`q * (n - q)` and the `$q$-cactus` bound `(q + 1) * (n - 1) / 2` equals
`(n - 2 * q - 1) * (q - 1) / 2`. -/
theorem mader_minus_kCactus_bound_eq_rat (n q : ℚ) :
    q * (n - q) - (q + 1) * (n - 1) / 2 = (n - 2 * q - 1) * (q - 1) / 2 := by
  ring

/-- When `2 ≤ q` and `2 * q + 2 ≤ n` (in particular whenever `3 * q - 2 ≤ n` and `3 ≤ q`), Mader's
upper bound `q * (n - q)` strictly exceeds the `$q$-cactus` upper bound `(q + 1) * (n - 1) / 2`. -/
theorem mader_minus_kCactus_bound_pos {n q : ℕ} (hq : 2 ≤ q) (hn : 2 * q + 2 ≤ n) :
    ((q + 1 : ℚ) * ((n : ℚ) - 1)) / 2 < (q : ℚ) * ((n : ℚ) - q) := by
  have hgap := mader_minus_kCactus_bound_eq_rat (n : ℚ) (q : ℚ)
  have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hn2 : (2 : ℚ) * q + 2 ≤ (n : ℚ) := by exact_mod_cast hn
  have hq' : (1 : ℚ) ≤ (q : ℚ) - 1 := by linarith
  have hn' : (1 : ℚ) ≤ (n : ℚ) - 2 * (q : ℚ) - 1 := by linarith
  have hpos : (0 : ℚ) < ((n : ℚ) - 2 * q - 1) * ((q : ℚ) - 1) / 2 := by nlinarith
  linarith

/-- Positive witness: `cycleGraph 4` has `edgePathMatrix = 2 • offDiagOnes (Fin 4)` and is
minimally `2`-edge-connected. -/
theorem isMinimallyEdgeConnected_cycleGraph_four :
    edgePathMatrix (cycleGraph 4) = 2 • offDiagOnes (Fin 4) ∧
      IsMinimallyEdgeConnected (cycleGraph 4) 2 := by
  have hEP := edgePathMatrix_cycleGraph (by decide : 3 ≤ 4)
  exact ⟨hEP, isMinimallyEdgeConnected_of_edgePathMatrix_eq hEP⟩

end MinimallyEdgeConnected

section MultigraphBounds

/-- **Multigraph edge-count upper bound**: let `G : Graph α β` be a loopless multigraph with
finite vertex and edge sets such that `G.edgeReachability x y ≤ q` for all distinct actual
vertices `x, y ∈ G.vertexSet`. Then `G.edgeSet.ncard ≤ q * (G.vertexSet.ncard - 1)`. -/
theorem ncard_edgeSet_le_of_loopless_edgeReachability_le {α β : Type*} (G : Graph α β)
    [Finite G.vertexSet] [Finite G.edgeSet] [G.Loopless] {q : ℕ}
    (hreach : ∀ x ∈ G.vertexSet, ∀ y ∈ G.vertexSet, x ≠ y → G.edgeReachability x y ≤ q) :
    G.edgeSet.ncard ≤ q * (G.vertexSet.ncard - 1) := by
  classical
  have := Fintype.ofFinite G.vertexSet
  have := Fintype.ofFinite G.edgeSet
  rcases Set.eq_empty_or_nonempty G.vertexSet with hVempty | hVne
  · have hEempty : G.edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      obtain ⟨x, _, hx⟩ := G.exists_isLink_of_mem_edgeSet he
      exact Set.notMem_empty x (hVempty ▸ hx.left_mem)
    simp [hVempty, hEempty]
  · have : Nonempty G.vertexSet := hVne.to_subtype
    obtain ⟨T, w, hT⟩ := G.exists_isUnitCutTree
    let cutEdges : Sym2 G.vertexSet → Finset G.edgeSet := fun f ↦
      Finset.univ.filter fun e : G.edgeSet ↦
        ∃ a b : G.vertexSet, f = s(a, b) ∧ T.Adj a b ∧
          e.1 ∈ G.edgeCut (Subtype.val '' (T.edgeSide a b : Set G.vertexSet))
    have hcover : (Finset.univ : Finset G.edgeSet) ⊆ T.edgeFinset.biUnion cutEdges := by
      intro e _
      obtain ⟨x, y, hlink⟩ := G.exists_isLink_of_mem_edgeSet e.2
      have hxy : x ≠ y := hlink.ne
      let x' : G.vertexSet := ⟨x, hlink.left_mem⟩
      let y' : G.vertexSet := ⟨y, hlink.right_mem⟩
      have hx'y' : x' ≠ y' := fun h ↦ hxy (congrArg Subtype.val h)
      obtain ⟨p, hp, -⟩ := hT.isTree.existsUnique_path x' y'
      have hcross : ∃ a b : G.vertexSet, T.Adj a b ∧ x' ∈ T.edgeSide a b ∧
          y' ∉ T.edgeSide a b := by
        suffices hgen : ∀ {u v : G.vertexSet} (q : T.Walk u v), u ≠ v → q.IsPath →
            ∃ a b : G.vertexSet, T.Adj a b ∧ u ∈ T.edgeSide a b ∧ v ∉ T.edgeSide a b from
          hgen p hx'y' hp
        intro u v q huv hq
        cases q with
        | nil => exact absurd rfl huv
        | @cons _ z _ huz q_tail =>
          have hv_not : v ∉ T.edgeSide u z :=
            (hq.mem_edges_iff_notMem_edgeSide hT.isTree.isAcyclic
              (self_mem_edgeSide T u z)).mp
              (by rw [Walk.edges_cons]; exact List.mem_cons_self)
          exact ⟨u, z, huz, self_mem_edgeSide T u z, hv_not⟩
      obtain ⟨a, b, hab, hxA, hyA⟩ := hcross
      rw [Finset.mem_biUnion]
      refine ⟨s(a, b), (T.mem_edgeFinset).mpr (T.mem_edgeSet.mpr hab), ?_⟩
      simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨a, b, rfl, hab, ?_⟩
      rw [hlink.mem_edgeCut_iff]
      refine .inl ⟨⟨x', hxA, rfl⟩, ?_⟩
      rintro ⟨z, hzA, hzy⟩
      have hzy' : z = y' := Subtype.ext hzy
      exact hyA (hzy' ▸ hzA)
    have hcard_cut : ∀ f ∈ T.edgeFinset, #(cutEdges f) ≤ q := by
      intro f hf
      induction f using Sym2.ind with | _ a b =>
        have hab : T.Adj a b := T.mem_edgeSet.mp ((T.mem_edgeFinset).mp hf)
        have hbr : T.IsBridge s(a, b) :=
          isAcyclic_iff_forall_adj_isBridge.mp hT.isTree.isAcyclic hab
        have hcompl_side :
            Subtype.val '' ((T.edgeSide b a : Finset G.vertexSet) : Set G.vertexSet) =
              G.vertexSet \
                Subtype.val '' ((T.edgeSide a b : Finset G.vertexSet) : Set G.vertexSet) := by
          have hc := hbr.compl_edgeSide hT.isTree.connected.preconnected
          ext z
          simp only [Set.mem_image, Finset.mem_coe, Set.mem_sdiff]
          constructor
          · rintro ⟨z', hz', rfl⟩
            refine ⟨z'.2, ?_⟩
            rintro ⟨z'', hz'', heq⟩
            obtain rfl : z'' = z' := Subtype.ext heq
            rw [← hc, Finset.mem_compl] at hz'
            exact hz' hz''
          · rintro ⟨hzV, hnot⟩
            refine ⟨⟨z, hzV⟩, ?_, rfl⟩
            rw [← hc, Finset.mem_compl]
            exact fun hz' ↦ hnot ⟨⟨z, hzV⟩, hz', rfl⟩
        have hcut_ba :
            G.edgeCut (Subtype.val '' ((T.edgeSide b a : Finset G.vertexSet) : Set G.vertexSet)) =
              G.edgeCut
                (Subtype.val '' ((T.edgeSide a b : Finset G.vertexSet) : Set G.vertexSet)) := by
          rw [hcompl_side, G.edgeCut_vertexSet_diff]
        have hsub_side :
            cutEdges s(a, b) ⊆
              Finset.univ.filter fun e : G.edgeSet ↦
                e.1 ∈ G.edgeCut
                  (Subtype.val '' ((T.edgeSide a b : Finset G.vertexSet) : Set G.vertexSet)) := by
          intro e he
          simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          obtain ⟨a', b', heq, _, hmem⟩ := he
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hmem
          · rwa [hcut_ba] at hmem
        have hcap_eq :
            #(Finset.univ.filter fun e : G.edgeSet ↦
                e.1 ∈ G.edgeCut
                  (Subtype.val '' ((T.edgeSide a b : Finset G.vertexSet) : Set G.vertexSet))) =
              G.edgeCutCapacity (fun _ ↦ (1 : ℕ)) (T.edgeSide a b) := by
          rw [G.edgeCutCapacity_def, Finset.card_filter]
        have hw_eq : G.edgeCutCapacity (fun _ ↦ (1 : ℕ)) (T.edgeSide a b) = w s(a, b) :=
          hT.apply_edgeSide hab
        have hw_le : w s(a, b) ≤ q := by
          have hne_val : a.1 ≠ b.1 := fun h ↦ hab.ne (Subtype.ext h)
          have hr_le : G.edgeReachability a.1 b.1 ≤ q := hreach a.1 a.2 b.1 b.2 hne_val
          rw [G.edgeReachability_eq_pairMinimumValue hab.ne, ← hT.weight_eq hab,
            Nat.cast_le] at hr_le
          exact hr_le
        exact (Finset.card_le_card hsub_side).trans (hcap_eq.trans_le (hw_eq ▸ hw_le))
    have htree_card : #T.edgeFinset = G.vertexSet.ncard - 1 := by
      have htree_add := hT.isTree.ncard_edgeSet_add_one
      rw [← T.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_coe_set_eq] at htree_add
      omega
    have hE_ncard : G.edgeSet.ncard = #(Finset.univ : Finset G.edgeSet) := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    calc
      G.edgeSet.ncard = #(Finset.univ : Finset G.edgeSet) := hE_ncard
      _ ≤ #(T.edgeFinset.biUnion cutEdges) := Finset.card_le_card hcover
      _ ≤ ∑ f ∈ T.edgeFinset, #(cutEdges f) := Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ T.edgeFinset, q := Finset.sum_le_sum hcard_cut
      _ = q * (G.vertexSet.ncard - 1) := by
        rw [Finset.sum_const, htree_card, smul_eq_mul, Nat.mul_comm]

/-- If `G : Graph α β` is a finite loopless multigraph in which every pair of distinct actual
vertices has `G.edgeReachability x y = q`, then
`G.edgeSet.ncard ≤ q * (G.vertexSet.ncard - 1)`. -/
theorem ncard_edgeSet_le_of_loopless_edgeReachability_eq {α β : Type*} (G : Graph α β)
    [Finite G.vertexSet] [Finite G.edgeSet] [G.Loopless] {q : ℕ}
    (hreach : ∀ x ∈ G.vertexSet, ∀ y ∈ G.vertexSet, x ≠ y → G.edgeReachability x y = q) :
    G.edgeSet.ncard ≤ q * (G.vertexSet.ncard - 1) :=
  ncard_edgeSet_le_of_loopless_edgeReachability_le G fun x hx y hy hxy ↦ (hreach x hx y hy hxy).le

/-- **Extremal path-of-bananas multigraph**: on vertex set `Fin n`, consecutive vertices `i` and
`i + 1` (`0 ≤ i < n - 1`) are joined by `q` parallel edges indexed by `Fin (n - 1) × Fin q`. -/
def pathBananaGraph (n q : ℕ) : Graph (Fin n) (Fin (n - 1) × Fin q) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    ((x : ℕ) = e.1 ∧ (y : ℕ) = (e.1 : ℕ) + 1) ∨
      ((x : ℕ) = (e.1 : ℕ) + 1 ∧ (y : ℕ) = e.1)
  isLink_symm _ _ :=
    ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ .inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ .inl ⟨hy, hx⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;> rcases h2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
    · exact .inl (Fin.ext (hx1.trans hx2.symm))
    · exact .inr (Fin.ext (hx1.trans hy2.symm))
    · exact .inr (Fin.ext (hx1.trans hy2.symm))
    · exact .inl (Fin.ext (hx1.trans hx2.symm))
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    have hlt : (e.1 : ℕ) < n - 1 := e.1.isLt
    exact ⟨⟨e.1, by omega⟩, ⟨(e.1 : ℕ) + 1, by omega⟩, .inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp]
private lemma vertexSet_pathBananaGraph (n q : ℕ) :
    (pathBananaGraph n q).vertexSet = Set.univ := rfl

@[simp]
private lemma edgeSet_pathBananaGraph (n q : ℕ) :
    (pathBananaGraph n q).edgeSet = Set.univ := rfl

private lemma pathBananaGraph_isLink_iff {n q : ℕ} (e : Fin (n - 1) × Fin q) (x y : Fin n) :
    (pathBananaGraph n q).IsLink e x y ↔
      ((x : ℕ) = e.1 ∧ (y : ℕ) = (e.1 : ℕ) + 1) ∨
        ((x : ℕ) = (e.1 : ℕ) + 1 ∧ (y : ℕ) = e.1) := Iff.rfl

private lemma pathBananaGraph_loopless (n q : ℕ) : (pathBananaGraph n q).Loopless where
  not_isLoopAt e x hx := by
    rw [← Graph.isLink_self_iff, pathBananaGraph_isLink_iff] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private lemma pathBananaGraph_reachable_step {n q : ℕ} (i : Fin (n - 1))
    (F : Set (Fin (n - 1) × Fin q)) (hF : F.encard < (q : ℕ∞)) :
    have h1 : (i : ℕ) + 1 < n := by have := i.isLt; omega
    ((pathBananaGraph n q).deleteEdges F).Reachable ⟨i, by omega⟩ ⟨(i : ℕ) + 1, h1⟩ := by
  intro h1
  have hex : ∃ j : Fin q, (i, j) ∉ F := by
    by_contra hall
    push Not at hall
    have hinj : Function.Injective (fun j : Fin q ↦ (i, j)) := fun a b h ↦ (Prod.mk.inj h).2
    have hle : (q : ℕ∞) ≤ F.encard := by
      have hcard : (Set.range fun j : Fin q ↦ (i, j)).encard = (q : ℕ∞) := by
        rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      rw [← hcard]
      exact Set.encard_le_encard (Set.range_subset_iff.mpr hall)
    exact not_lt_of_ge hle hF
  obtain ⟨j, hj⟩ := hex
  have hlink : (pathBananaGraph n q).IsLink (i, j) ⟨i, by omega⟩ ⟨(i : ℕ) + 1, h1⟩ := by
    rw [pathBananaGraph_isLink_iff]
    exact .inl ⟨rfl, rfl⟩
  have hlink_del :
      ((pathBananaGraph n q).deleteEdges F).IsLink (i, j) ⟨i, by omega⟩ ⟨(i : ℕ) + 1, h1⟩ := by
    rw [Graph.deleteEdges_isLink]
    exact ⟨hlink, hj⟩
  exact hlink_del.reachable

private lemma pathBananaGraph_isEdgeConnected (n q : ℕ) :
    (pathBananaGraph n q).IsEdgeConnected q := by
  rw [Graph.isEdgeConnected_def]
  intro x _ y _
  rw [Graph.isEdgeReachable_iff_forall_subset_edgeSet]
  intro F _ hF
  suffices hreach : ∀ d (a b : Fin n), (a : ℕ) + d = (b : ℕ) →
      ((pathBananaGraph n q).deleteEdges F).Reachable a b by
    rcases le_total (x : ℕ) (y : ℕ) with hle | hle
    · exact hreach ((y : ℕ) - (x : ℕ)) x y (by omega)
    · exact (hreach ((x : ℕ) - (y : ℕ)) y x (by omega)).symm
  intro d
  induction d with
  | zero =>
    intro a b hab
    have : a = b := Fin.ext (by omega)
    subst this
    exact Graph.Reachable.refl (by simp)
  | succ d ih =>
    intro a b hab
    have hb_lt : (b : ℕ) < n := b.isLt
    have hmid_lt : (a : ℕ) + d < n := by omega
    let mid : Fin n := ⟨(a : ℕ) + d, hmid_lt⟩
    have hr1 : ((pathBananaGraph n q).deleteEdges F).Reachable a mid := ih a mid rfl
    have hmid_lt_sub : (a : ℕ) + d < n - 1 := by omega
    have hr2 := pathBananaGraph_reachable_step ⟨(a : ℕ) + d, hmid_lt_sub⟩ F hF
    have hmid_succ : (⟨(a : ℕ) + d + 1, by omega⟩ : Fin n) = b := Fin.ext (by omega)
    exact hr1.trans (hmid_succ ▸ hr2)

private lemma pathBananaGraph_cut_le (n q : ℕ) {x y : Fin n} (hxy : x < y) :
    ((pathBananaGraph n q).edgeCut {z : Fin n | z ≤ x}).ncard ≤ q := by
  let S : Set (Fin n) := {z : Fin n | z ≤ x}
  have hx_lt_sub : (x : ℕ) < n - 1 := by have := y.isLt; omega
  let i₀ : Fin (n - 1) := ⟨x, hx_lt_sub⟩
  have hsub : (pathBananaGraph n q).edgeCut S ⊆ Set.range (fun j : Fin q ↦ (i₀, j)) := by
    intro e he
    obtain ⟨u, v, hlink, huS, hvS⟩ := Graph.mem_edgeCut_iff.mp he
    rw [pathBananaGraph_isLink_iff] at hlink
    simp only [S, Set.mem_ofPred_eq, Fin.le_def, not_le] at huS hvS
    have he1 : (e.1 : ℕ) = (x : ℕ) := by
      rcases hlink with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega
    exact ⟨e.2, Prod.ext (Fin.ext he1.symm) rfl⟩
  calc
    ((pathBananaGraph n q).edgeCut S).ncard
      ≤ (Set.range fun j : Fin q ↦ (i₀, j)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ q := by
      have hinj : Function.Injective (fun j : Fin q ↦ (i₀, j)) := fun a b h ↦ (Prod.mk.inj h).2
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Sharpness witness for multigraph edge-count upper bound**: for all `n, q : ℕ`,
`pathBananaGraph n q` is a loopless multigraph on `n` vertices with `q * (n - 1)` edges,
`q`-edge-connected, satisfying `edgeReachability x y = q` for all distinct vertices `x ≠ y`, and
minimally `q`-edge-connected whenever `1 ≤ q`. -/
theorem pathBananaGraph_witness (n q : ℕ) :
    (pathBananaGraph n q).Loopless ∧
      (pathBananaGraph n q).vertexSet.ncard = n ∧
      (pathBananaGraph n q).edgeSet.ncard = q * (n - 1) ∧
      (pathBananaGraph n q).IsEdgeConnected q ∧
      (∀ x y : Fin n, x ≠ y → (pathBananaGraph n q).edgeReachability x y = q) ∧
      (1 ≤ q → ∀ e ∈ (pathBananaGraph n q).edgeSet,
        ¬((pathBananaGraph n q).deleteEdges {e}).IsEdgeConnected q) := by
  have hloop : (pathBananaGraph n q).Loopless := pathBananaGraph_loopless n q
  have hv_card : (pathBananaGraph n q).vertexSet.ncard = n := by
    rw [vertexSet_pathBananaGraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have he_card : (pathBananaGraph n q).edgeSet.ncard = q * (n - 1) := by
    rw [edgeSet_pathBananaGraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  have hconn : (pathBananaGraph n q).IsEdgeConnected q := pathBananaGraph_isEdgeConnected n q
  have hreach_eq : ∀ x y : Fin n, x ≠ y → (pathBananaGraph n q).edgeReachability x y = q := by
    intro x y hxy
    refine le_antisymm ?_ ?_
    · wlog hlt : x < y generalizing x y
      · rw [Graph.edgeReachability_comm]
        exact this y x hxy.symm (lt_of_le_of_ne (not_lt.mp hlt) hxy.symm)
      · by_contra hgt
        push Not at hgt
        have hq1 : ((q + 1 : ℕ) : ℕ∞) ≤ (pathBananaGraph n q).edgeReachability x y :=
          Order.add_one_le_of_lt hgt
        have hr_q1 : (pathBananaGraph n q).IsEdgeReachable (q + 1) x y :=
          (Graph.isEdgeReachable_iff_le_edgeReachability (q + 1)).mpr hq1
        let C := (pathBananaGraph n q).edgeCut {z : Fin n | z ≤ x}
        have hC_sub : C ⊆ (pathBananaGraph n q).edgeSet := Graph.edgeCut_subset_edgeSet
        have hC_lt : C.encard < ((q + 1 : ℕ) : ℕ∞) := by
          have hfin : C.Finite := Set.toFinite C
          rw [← hfin.cast_ncard_eq, Nat.cast_lt]
          have hnc : C.ncard ≤ q := pathBananaGraph_cut_le n q hlt
          omega
        have hr_del := (Graph.isEdgeReachable_iff_forall_subset_edgeSet.mp hr_q1) hC_sub hC_lt
        exact (pathBananaGraph n q).not_reachable_deleteEdges_edgeCut
          (le_refl x) (not_le.mpr hlt) hr_del
    · exact (Graph.isEdgeReachable_iff_le_edgeReachability q).mp
        (hconn.isEdgeReachable (by simp) (by simp))
  refine ⟨hloop, hv_card, he_card, hconn, hreach_eq, fun hq1 e _ hdel ↦ ?_⟩
  let u : Fin n := ⟨e.1, by have := e.1.isLt; omega⟩
  let v : Fin n := ⟨(e.1 : ℕ) + 1, by have := e.1.isLt; omega⟩
  have huv_lt : u < v := by simp [u, v, Fin.lt_def]
  let S : Set (Fin n) := {z : Fin n | z ≤ u}
  let C : Set (Fin (n - 1) × Fin q) := (pathBananaGraph n q).edgeCut S
  have heC : e ∈ C := by
    have hlink : (pathBananaGraph n q).IsLink e u v := by
      rw [pathBananaGraph_isLink_iff]
      exact .inl ⟨rfl, rfl⟩
    rw [hlink.mem_edgeCut_iff]
    exact .inl ⟨le_refl u, not_le.mpr huv_lt⟩
  let F : Set (Fin (n - 1) × Fin q) := C \ {e}
  have hC_le : C.ncard ≤ q := pathBananaGraph_cut_le n q huv_lt
  have hC_ins : insert e F = C := Set.insert_sdiff_self_of_mem heC
  have hnotF : e ∉ F := fun h ↦ h.2 rfl
  have hF_card : F.ncard + 1 = C.ncard := by
    rw [← hC_ins, Set.ncard_insert_of_notMem hnotF (Set.toFinite F)]
  have hF_lt : F.encard < (q : ℕ∞) := by
    have hfin : F.Finite := Set.toFinite F
    rw [← hfin.cast_ncard_eq, Nat.cast_lt]
    omega
  have hF_sub : F ⊆ ((pathBananaGraph n q).deleteEdges {e}).edgeSet := by
    intro f hf
    rw [Graph.edgeSet_deleteEdges]
    exact ⟨Graph.edgeCut_subset_edgeSet hf.1, hf.2⟩
  have hr_uv : (((pathBananaGraph n q).deleteEdges {e}).deleteEdges F).Reachable u v :=
    (Graph.isEdgeReachable_iff_forall_subset_edgeSet.mp
      (hdel.isEdgeReachable (by simp) (by simp))) hF_sub hF_lt
  have hdel_eq : ((pathBananaGraph n q).deleteEdges {e}).deleteEdges F =
      (pathBananaGraph n q).deleteEdges C := by
    rw [Graph.deleteEdges_deleteEdges, Set.singleton_union, hC_ins]
  rw [hdel_eq] at hr_uv
  exact (pathBananaGraph n q).not_reachable_deleteEdges_edgeCut
    (le_refl u) (not_le.mpr huv_lt) hr_uv

end MultigraphBounds

end Papers.arxiv_2608_15992
