module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu and Bo Zhou, "On k-connected
   vertex-pancyclic graphs without pancyclic edges", arXiv:2605.21165,
   https://arxiv.org/abs/2605.21165. Original paper copyright (c) 2026 Leyou Xu and Bo Zhou,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21165.Construction
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Connectivity of the Graphs $G_k$

Formalization of the vertex-connectivity results for the graphs $G_k$
(`SimpleGraph.portTriangleGraph k`) and their layer subgraphs $G_k[L_r]$ from Subsection 3.1 of
Leyou Xu and Bo Zhou, *On $k$-connected vertex-pancyclic graphs without pancyclic edges*
(`arXiv:2605.21165`):

1. **Finite-deletion characterization**: `SimpleGraph.isVertexConnected_iff_finset_connected`
   bridges `SimpleGraph.IsVertexConnected` to deletion of finite vertex subsets of size `< k`.
2. **Layer connectivity and $k$-connectivity of $G_k$**: We prove that `portTriangleGraph 1` and
   every layer `(portTriangleGraph k).induce (layerSet k r)` are connected, and establish
   $k$-vertex-connectivity of `portTriangleGraph k` for all `0 < k`.
3. **$4$-connectivity of each layer and exact connectivity $2k + 2$ of $G_k$**: Using intact and
   damaged triangles, we show `portTriangleGraph 1` and every layer subgraph are
   $4$-vertex-connected, then deduce `(portTriangleGraph k).IsVertexConnected (2 * k + 2)` and the
   matching Whitney/degree upper bound to conclude
   `(portTriangleGraph k).vertexConnectivity = (2 * k + 2 : ℕ)`.
4. **Definition witness**: For `G₁ = portTriangleGraph 1`, we record that the minimum `m` (and
   minimum positive `m`) for which `G₁` is `m`-vertex-connected is `0` (resp. `1`), whereas the
   vertex connectivity (the supremum threshold) is `4`.

## Main declarations

- `SimpleGraph.isVertexConnected_iff_finset_connected`: finite-set deletion characterization of
  `IsVertexConnected`.
- `SimpleGraph.connected_portTriangleGraph_one`: connectedness of `portTriangleGraph 1`.
- `SimpleGraph.connected_induce_layerSet`: connectedness of each induced layer `layerSet k r`.
- `SimpleGraph.isVertexConnected_portTriangleGraph`: `portTriangleGraph k` is `k`-vertex-connected
  for `0 < k`.
- `SimpleGraph.isVertexConnected_four_portTriangleGraph_one`: `portTriangleGraph 1` is
  `4`-vertex-connected.
- `SimpleGraph.isVertexConnected_four_induce_layerSet`: each induced layer `layerSet k r` is
  `4`-vertex-connected.
- `SimpleGraph.isVertexConnected_two_mul_add_two_portTriangleGraph`: `portTriangleGraph k` is
  `(2 * k + 2)`-vertex-connected for `0 < k`.
- `SimpleGraph.vertexConnectivity_le_two_mul_add_two_portTriangleGraph`: degree/Whitney upper bound
  `(portTriangleGraph k).vertexConnectivity ≤ (2 * k + 2 : ℕ)`.
- `SimpleGraph.vertexConnectivity_portTriangleGraph`: exact vertex connectivity
  `(portTriangleGraph k).vertexConnectivity = (2 * k + 2 : ℕ)`.
- `SimpleGraph.sInf_isVertexConnected_portTriangleGraph_one`,
  `SimpleGraph.sInf_pos_isVertexConnected_portTriangleGraph_one`,
  `SimpleGraph.vertexConnectivity_portTriangleGraph_one`: minimum vs. maximum connectivity
  threshold witnesses on `portTriangleGraph 1`.

## Source correspondence

`pancyclic0518.tex`:
- Section 1 (line 81): `SimpleGraph.isVertexConnected_iff_finset_connected`.
- Section 3.1 (`\label{sec:connectivity}`, lines 494–554):
  - Layer connectedness claim (line 511): `SimpleGraph.connected_portTriangleGraph_one`,
    `SimpleGraph.connected_induce_layerSet`.
  - Lemma 2 (`\label{lem:connectivity}`, lines 504–519):
    `SimpleGraph.isVertexConnected_portTriangleGraph`.
  - Lemma 3 (`\label{layer}`, lines 523–535):
    `SimpleGraph.isVertexConnected_four_portTriangleGraph_one`,
    `SimpleGraph.isVertexConnected_four_induce_layerSet`.
  - Proposition 1 (lines 537–554):
    `SimpleGraph.isVertexConnected_two_mul_add_two_portTriangleGraph`,
    `SimpleGraph.vertexConnectivity_le_two_mul_add_two_portTriangleGraph`,
    `SimpleGraph.vertexConnectivity_portTriangleGraph`.

## Formalization Notes

- **Section 1, line 81 ("minimum" vs. "maximum")**: The source text defines $\kappa(G)$ as "The
  minimum such $k$" among thresholds $k$ for which $G$ is $k$-connected; under standard mathematical
  usage (and as used in Proposition 1, $\kappa(G_k) = 2k + 2$, and Whitney's inequality in its
  proof), $\kappa(G)$ is the *maximum* such $k$, as formalized by `SimpleGraph.vertexConnectivity`.
  We witness this discrepancy on $G_1$ in
  `SimpleGraph.sInf_isVertexConnected_portTriangleGraph_one`,
  `SimpleGraph.sInf_pos_isVertexConnected_portTriangleGraph_one`, and
  `SimpleGraph.vertexConnectivity_portTriangleGraph_one`.
-/

@[expose] public section

namespace SimpleGraph

private theorem reachable_induce_of_subset {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : A ⊆ B) {u v : A} (h : (G.induce A).Reachable u v) :
    (G.induce B).Reachable ⟨u.1, hAB u.2⟩ ⟨v.1, hAB v.2⟩ :=
  let f : G.induce A →g G.induce B := ⟨fun x ↦ ⟨x.1, hAB x.2⟩, fun hadj ↦ hadj⟩
  h.map f

/-- A finite simple graph is `k`-vertex-connected if and only if it has strictly more than `k`
vertices and remains connected after deleting any finite subset of fewer than `k` vertices. -/
theorem isVertexConnected_iff_finset_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} :
    G.IsVertexConnected k ↔
      k < Fintype.card V ∧ ∀ s : Finset V, s.card < k → (G.induce (sᶜ : Set V)).Connected := by
  classical
  rw [isVertexConnected_iff, ENat.card_eq_coe_fintype_card]
  constructor
  · rintro ⟨hcard, hpre⟩
    have hlt : k < Fintype.card V := by exact_mod_cast hcard
    refine ⟨hlt, fun s hs ↦ ?_⟩
    have hs_enc : (s : Set V).encard < (k : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hs
    have hpre_s := hpre hs_enc
    have hcard_lt : s.card < (Finset.univ : Finset V).card := by
      simpa using hs.trans hlt
    obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    exact (connected_iff _).mpr ⟨hpre_s, ⟨⟨v, hv⟩⟩⟩
  · rintro ⟨hlt, hconn⟩
    have hcard : (k : ℕ∞) + 1 ≤ Fintype.card V := by exact_mod_cast hlt
    refine ⟨hcard, fun s hs ↦ ?_⟩
    let sFin : Finset V := s.toFinite.toFinset
    have hs_coe : (sFin : Set V) = s := s.toFinite.coe_toFinset
    have hsFin_card : sFin.card < k := by
      have h_enc : (sFin.card : ℕ∞) < k := by
        simpa [← Set.encard_coe_eq_coe_finsetCard, hs_coe] using hs
      exact_mod_cast h_enc
    have hc := (hconn sFin hsFin_card).preconnected
    rw [← hs_coe]
    exact hc

/-- The base graph `portTriangleGraph 1` is connected. -/
theorem connected_portTriangleGraph_one : (portTriangleGraph 1).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨(0, 0, 0), fun ⟨y, j, r⟩ ↦ ?_⟩
  obtain rfl : r = 0 := Fin.eq_zero r
  have hreach_same : ∀ (z : Fin 3 → ZMod 2) (a b : Fin 3),
      (portTriangleGraph 1).Reachable (z, a, 0) (z, b, 0) := by
    intro z a b
    obtain rfl | hab := eq_or_ne a b
    · exact .rfl
    · exact (portTriangleGraph_adj_internal hab).reachable
  obtain rfl | hy := eq_or_ne (0 : Fin 3 → ZMod 2) y
  · exact hreach_same 0 0 j
  · let p := portColor (0 + y)
    have hp : (0 : Fin 3 → ZMod 2) + y ∈ portFinset p :=
      mem_portFinset_portColor_of_ne_zero (by simpa using hy.symm)
    exact (hreach_same 0 0 p).trans
      ((portTriangleGraph_adj_external hp).reachable.trans (hreach_same y p j))

/-- Every induced layer `(portTriangleGraph k).induce (layerSet k r)` is connected. -/
theorem connected_induce_layerSet {k : ℕ} (r : Fin k) :
    ((portTriangleGraph k).induce (layerSet k r)).Connected :=
  (induceLayerIsoOne k r).connected_iff.mpr connected_portTriangleGraph_one

/-- For every `0 < k`, `portTriangleGraph k` is `k`-vertex-connected. -/
theorem isVertexConnected_portTriangleGraph {k : ℕ} (hk : 0 < k) :
    (portTriangleGraph k).IsVertexConnected k := by
  classical
  rw [isVertexConnected_iff_finset_connected]
  refine ⟨by rw [card_portTriangleVertex]; omega, fun s hs ↦ ?_⟩
  have himg : (s.image (fun v ↦ v.2.2)).card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Finset.card_image_le.trans_lt hs
  obtain ⟨r₀, -, hr₀_not_img⟩ := Finset.exists_mem_notMem_of_card_lt_card himg
  have hr₀_sub : layerSet k r₀ ⊆ (sᶜ : Set ((Fin 3 → ZMod 2) × Fin 3 × Fin k)) := by
    intro v hv hvs
    rw [mem_layerSet] at hv
    exact hr₀_not_img (Finset.mem_image.mpr ⟨v, hvs, hv⟩)
  have hbase_mem : (0, 0, r₀) ∈ (sᶜ : Set ((Fin 3 → ZMod 2) × Fin 3 × Fin k)) :=
    hr₀_sub rfl
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨(0, 0, r₀), hbase_mem⟩, fun u ↦ ?_⟩
  rcases u with ⟨⟨x, i, r⟩, hu⟩
  have hlayer_reach : ∀ (y : Fin 3 → ZMod 2) (j : Fin 3),
      ((portTriangleGraph k).induce (sᶜ : Set _)).Reachable
        ⟨(0, 0, r₀), hbase_mem⟩ ⟨(y, j, r₀), hr₀_sub rfl⟩ := by
    intro y j
    exact reachable_induce_of_subset hr₀_sub
      ((connected_induce_layerSet r₀).preconnected ⟨(0, 0, r₀), rfl⟩ ⟨(y, j, r₀), rfl⟩)
  obtain ⟨a, ha⟩ := portFinset_nonempty i
  have hadj : ((portTriangleGraph k).induce (sᶜ : Set _)).Adj
      ⟨(x + a, i, r₀), hr₀_sub rfl⟩ ⟨(x, i, r), hu⟩ := by
    rw [induce_adj]
    refine portTriangleGraph_adj_external ?_
    simpa [add_right_comm, add_self_eq_zero_binary] using ha
  exact (hlayer_reach (x + a) i).trans hadj.reachable

private theorem reach_within_triangle_one
    {s : Finset ((Fin 3 → ZMod 2) × Fin 3 × Fin 1)} {z : Fin 3 → ZMod 2} {a b : Fin 3}
    (ha : (z, a, 0) ∉ s) (hb : (z, b, 0) ∉ s) :
    ((portTriangleGraph 1).induce (sᶜ : Set _)).Reachable ⟨(z, a, 0), ha⟩ ⟨(z, b, 0), hb⟩ := by
  obtain rfl | hab := eq_or_ne a b
  · exact .rfl
  · have hadj : ((portTriangleGraph 1).induce (sᶜ : Set _)).Adj ⟨(z, a, 0), ha⟩ ⟨(z, b, 0), hb⟩ :=
      induce_adj.mpr (portTriangleGraph_adj_internal hab)
    exact hadj.reachable

private theorem reach_intact_one
    {s : Finset ((Fin 3 → ZMod 2) × Fin 3 × Fin 1)} {x y : Fin 3 → ZMod 2}
    (hx : ∀ j : Fin 3, (x, j, 0) ∉ s) (hy : ∀ j : Fin 3, (y, j, 0) ∉ s) :
    ((portTriangleGraph 1).induce (sᶜ : Set _)).Reachable
      ⟨(x, 0, 0), hx 0⟩ ⟨(y, 0, 0), hy 0⟩ := by
  obtain rfl | hxy := eq_or_ne x y
  · exact .rfl
  · have hsum_ne : x + y ≠ 0 := by
      intro h0
      apply hxy
      have h := congrArg (x + ·) h0
      exact (by simpa [← add_assoc, add_self_eq_zero_binary] using h : y = x).symm
    let p := portColor (x + y)
    have hp : x + y ∈ portFinset p := mem_portFinset_portColor_of_ne_zero hsum_ne
    have hadj : ((portTriangleGraph 1).induce (sᶜ : Set _)).Adj
        ⟨(x, p, 0), hx p⟩ ⟨(y, p, 0), hy p⟩ :=
      induce_adj.mpr (portTriangleGraph_adj_external hp)
    exact (reach_within_triangle_one (hx 0) (hx p)).trans
      (hadj.reachable.trans (reach_within_triangle_one (hy p) (hy 0)))

private theorem damaged_neighbor_contradiction_one
    {s : Finset ((Fin 3 → ZMod 2) × Fin 3 × Fin 1)} (hs : s.card < 4)
    {x : Fin 3 → ZMod 2} {i : Fin 3} (hi : (x, i, 0) ∉ s)
    (hno : ∀ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (x, j, 0) ∉ s),
      ∀ a ∈ portFinset j, ∃ m : Fin 3, (x + a, m, 0) ∈ s) : False := by
  classical
  let I : Finset (Fin 3) := Finset.univ.filter (fun j ↦ (x, j, 0) ∉ s)
  have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hI_pos : 1 ≤ I.card := Finset.card_pos.mpr ⟨i, hiI⟩
  have hI_le : I.card ≤ 3 := by
    simpa using (Finset.card_le_univ I)
  let sX : Finset ((Fin 3 → ZMod 2) × Fin 3 × Fin 1) := s.filter (fun v ↦ v.1 = x)
  let sNX : Finset ((Fin 3 → ZMod 2) × Fin 3 × Fin 1) := s.filter (fun v ↦ v.1 ≠ x)
  have hs_split : sX.card + sNX.card = s.card :=
    Finset.card_filter_add_card_filter_not (fun v ↦ v.1 = x) (s := s)
  have hsX_lb : 3 - I.card ≤ sX.card := by
    have hsub : Iᶜ.image (fun j : Fin 3 ↦ (x, j, 0)) ⊆ sX := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      have hj_mem : (x, j, 0) ∈ s := by
        simpa [I] using hj
      exact Finset.mem_filter.mpr ⟨hj_mem, rfl⟩
    have hinj : Function.Injective
        (fun j : Fin 3 ↦ ((x, j, 0) : (Fin 3 → ZMod 2) × Fin 3 × Fin 1)) := by
      intro j₁ j₂ h
      simpa using h
    have hcard_eq :
        (Iᶜ.image (fun j : Fin 3 ↦ ((x, j, 0) : (Fin 3 → ZMod 2) × Fin 3 × Fin 1))).card =
          3 - I.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_compl, Fintype.card_fin]
    exact hcard_eq ▸ Finset.card_le_card hsub
  let B : Finset (Fin 3 → ZMod 2) := I.biUnion (fun j ↦ (portFinset j).image (fun a ↦ x + a))
  have hdisj_B : (I : Set (Fin 3)).PairwiseDisjoint
      (fun j ↦ (portFinset j).image (fun a ↦ x + a)) := by
    intro j₁ _ j₂ _ hj
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_image.mp hy₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨b, hb, hab⟩
    have hab' : b = a := add_left_cancel hab
    exact Finset.disjoint_left.mp (disjoint_portFinset hj) ha (hab' ▸ hb)
  have hB_card : 2 * I.card ≤ B.card := by
    rw [Finset.card_biUnion hdisj_B]
    have hsum : ∑ _j ∈ I, 2 ≤ ∑ j ∈ I, ((portFinset j).image (fun a ↦ x + a)).card := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.card_image_of_injective _ (add_right_injective x)]
      exact two_le_card_portFinset j
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hsum
  have hB_sub : B ⊆ sNX.image Prod.fst := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨j, hj, hyj⟩
    rcases Finset.mem_image.mp hyj with ⟨a, ha, rfl⟩
    obtain ⟨m, hm⟩ := hno j hj a ha
    have hne : x + a ≠ x := by
      intro heq
      have ha0 : a = 0 := by simpa using add_left_cancel (heq.trans (add_zero x).symm)
      exact ne_zero_of_mem_portFinset ha ha0
    exact Finset.mem_image.mpr ⟨(x + a, m, 0), Finset.mem_filter.mpr ⟨hm, hne⟩, rfl⟩
  have hsNX_lb : 2 * I.card ≤ sNX.card :=
    hB_card.trans ((Finset.card_le_card hB_sub).trans Finset.card_image_le)
  omega

/-- The graph `portTriangleGraph 1` is `4`-vertex-connected. -/
theorem isVertexConnected_four_portTriangleGraph_one :
    (portTriangleGraph 1).IsVertexConnected 4 := by
  classical
  change (portTriangleGraph 1).IsVertexConnected (4 : ℕ)
  rw [isVertexConnected_iff_finset_connected]
  refine ⟨by rw [card_portTriangleVertex]; decide, fun s hs ↦ ?_⟩
  have himg : (s.image Prod.fst).card < (Finset.univ : Finset (Fin 3 → ZMod 2)).card := by
    have hcardQ : (Finset.univ : Finset (Fin 3 → ZMod 2)).card = 8 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      norm_num
    rw [hcardQ]
    exact Finset.card_image_le.trans_lt (by omega)
  obtain ⟨x₀, -, hx₀_not_img⟩ := Finset.exists_mem_notMem_of_card_lt_card himg
  have hx₀_intact : ∀ j : Fin 3, (x₀, j, 0) ∉ s := fun j hj ↦
    hx₀_not_img (Finset.mem_image.mpr ⟨(x₀, j, 0), hj, rfl⟩)
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨(x₀, 0, 0), hx₀_intact 0⟩, fun u ↦ ?_⟩
  rcases u with ⟨⟨x, i, r⟩, hu⟩
  obtain rfl : r = 0 := Fin.eq_zero r
  by_cases hx_intact : ∀ j : Fin 3, (x, j, 0) ∉ s
  · exact (reach_intact_one hx₀_intact hx_intact).trans
      (reach_within_triangle_one (hx_intact 0) (hx_intact i))
  · by_cases hex : ∃ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (x, j, 0) ∉ s),
        ∃ a ∈ portFinset j, ∀ m : Fin 3, (x + a, m, 0) ∉ s
    · obtain ⟨j, hj, a, ha, hint⟩ := hex
      have hj_not : (x, j, 0) ∉ s := (Finset.mem_filter.mp hj).2
      have hadj : ((portTriangleGraph 1).induce (sᶜ : Set _)).Adj
          ⟨(x + a, j, 0), hint j⟩ ⟨(x, j, 0), hj_not⟩ := by
        rw [induce_adj]
        refine portTriangleGraph_adj_external ?_
        simpa [add_right_comm, add_self_eq_zero_binary] using ha
      exact ((reach_intact_one hx₀_intact hint).trans
        (reach_within_triangle_one (hint 0) (hint j))).trans
        (hadj.reachable.trans (reach_within_triangle_one hj_not hu))
    · push Not at hex
      exact (damaged_neighbor_contradiction_one hs hu hex).elim

/-- Every induced layer `(portTriangleGraph k).induce (layerSet k r)` is `4`-vertex-connected. -/
theorem isVertexConnected_four_induce_layerSet {k : ℕ} (r : Fin k) :
    ((portTriangleGraph k).induce (layerSet k r)).IsVertexConnected 4 :=
  (induceLayerIsoOne k r).isVertexConnected_iff.mp isVertexConnected_four_portTriangleGraph_one

private theorem not_reachable_layer_neighbor_contradiction {k : ℕ}
    {s : Finset ((Fin 3 → ZMod 2) × Fin 3 × Fin k)} (hs : s.card < 2 * k + 2)
    {r₀ : Fin k} (hr₀ : (s.filter (fun v ↦ v.2.2 = r₀)).card ≤ 2)
    {w₀ : (sᶜ : Set ((Fin 3 → ZMod 2) × Fin 3 × Fin k))}
    (hlayer_reach : ∀ {v : (Fin 3 → ZMod 2) × Fin 3 × Fin k},
      v ∈ layerSet k r₀ → ∀ (hvs : v ∉ s),
      ((portTriangleGraph k).induce (sᶜ : Set _)).Reachable ⟨v, hvs⟩ w₀)
    {x : Fin 3 → ZMod 2} {i : Fin 3} {r : Fin k}
    (hu : (x, i, r) ∉ s)
    (hnot : ¬ ((portTriangleGraph k).induce (sᶜ : Set _)).Reachable ⟨(x, i, r), hu⟩ w₀) :
    False := by
  classical
  have hNL_sub_s : (portFinset i).image (fun a ↦ (x + a, i, r₀)) ⊆
      s.filter (fun v ↦ v.2.2 = r₀) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, rfl⟩
    by_contra hnot_s
    have hadj : ((portTriangleGraph k).induce (sᶜ : Set _)).Adj
        ⟨(x, i, r), hu⟩ ⟨(x + a, i, r₀), hnot_s⟩ := by
      rw [induce_adj]
      refine portTriangleGraph_adj_external ?_
      simpa [← add_assoc, add_self_eq_zero_binary] using ha
    exact hnot (hadj.reachable.trans (hlayer_reach rfl hnot_s))
  have hinj_a : Function.Injective (fun a : Fin 3 → ZMod 2 ↦ (x + a, i, r₀)) := by
    intro a₁ a₂ h
    exact add_left_cancel (congrArg Prod.fst h)
  have himg_card : ((portFinset i).image (fun a ↦ (x + a, i, r₀))).card = (portFinset i).card :=
    Finset.card_image_of_injective _ hinj_a
  have hpi_le : (portFinset i).card ≤ 2 := by
    calc
      (portFinset i).card = ((portFinset i).image (fun a ↦ (x + a, i, r₀))).card := himg_card.symm
      _ ≤ (s.filter (fun v ↦ v.2.2 = r₀)).card := Finset.card_le_card hNL_sub_s
      _ ≤ 2 := hr₀
  have hpi_eq : (portFinset i).card = 2 :=
    le_antisymm hpi_le (two_le_card_portFinset i)
  have hNL_eq : (portFinset i).image (fun a ↦ (x + a, i, r₀)) = s.filter (fun v ↦ v.2.2 = r₀) :=
    Finset.eq_of_subset_of_card_le hNL_sub_s (by omega)
  have hneigh_sub : (portTriangleGraph k).neighborFinset (x, i, r) ⊆ s := by
    intro v hv
    rw [mem_neighborFinset] at hv
    by_contra hv_not_s
    rcases v with ⟨y, j, q⟩
    rcases portTriangleGraph_adj.mp hv with ⟨hxy, hrq, hij⟩ | ⟨_, hij, hsum⟩
    · dsimp only at hxy hrq hij
      subst hxy
      subst hrq
      obtain ⟨a, ha⟩ := portFinset_nonempty j
      have hxa_not_s : (x + a, j, r₀) ∉ s := by
        intro hmem
        have hmem_filt : (x + a, j, r₀) ∈ s.filter (fun v ↦ v.2.2 = r₀) :=
          Finset.mem_filter.mpr ⟨hmem, rfl⟩
        rw [← hNL_eq] at hmem_filt
        rcases Finset.mem_image.mp hmem_filt with ⟨b, _, heq⟩
        exact hij (by simpa using congrArg (fun w ↦ w.2.1) heq)
      have h1 : ((portTriangleGraph k).induce (sᶜ : Set _)).Adj
          ⟨(x, i, r), hu⟩ ⟨(x, j, r), hv_not_s⟩ :=
        induce_adj.mpr (portTriangleGraph_adj_internal hij)
      have h2 : ((portTriangleGraph k).induce (sᶜ : Set _)).Adj
          ⟨(x, j, r), hv_not_s⟩ ⟨(x + a, j, r₀), hxa_not_s⟩ := by
        rw [induce_adj]
        refine portTriangleGraph_adj_external ?_
        simpa [← add_assoc, add_self_eq_zero_binary] using ha
      exact hnot (h1.reachable.trans (h2.reachable.trans (hlayer_reach rfl hxa_not_s)))
    · dsimp only at hij hsum
      subst hij
      have hxi_not_s : (x, i, r₀) ∉ s := by
        intro hmem
        have hmem_filt : (x, i, r₀) ∈ s.filter (fun v ↦ v.2.2 = r₀) :=
          Finset.mem_filter.mpr ⟨hmem, rfl⟩
        rw [← hNL_eq] at hmem_filt
        rcases Finset.mem_image.mp hmem_filt with ⟨b, hb, heq⟩
        have hb0 : b = 0 := by
          have hxb : x + b = x := congrArg Prod.fst heq
          simpa using add_left_cancel (hxb.trans (add_zero x).symm)
        exact ne_zero_of_mem_portFinset hb hb0
      have h1 : ((portTriangleGraph k).induce (sᶜ : Set _)).Adj
          ⟨(x, i, r), hu⟩ ⟨(y, i, q), hv_not_s⟩ :=
        induce_adj.mpr hv
      have h2 : ((portTriangleGraph k).induce (sᶜ : Set _)).Adj
          ⟨(y, i, q), hv_not_s⟩ ⟨(x, i, r₀), hxi_not_s⟩ := by
        rw [induce_adj]
        exact portTriangleGraph_adj_external (by simpa [add_comm] using hsum)
      exact hnot (h1.reachable.trans (h2.reachable.trans (hlayer_reach rfl hxi_not_s)))
  have hdeg_le : 2 + 2 * k ≤ s.card := by
    have hcard := Finset.card_le_card hneigh_sub
    rw [card_neighborFinset_eq_degree, degree_portTriangleGraph, hpi_eq, mul_comm] at hcard
    exact hcard
  omega

/-- For every `0 < k`, `portTriangleGraph k` is `(2 * k + 2)`-vertex-connected. -/
theorem isVertexConnected_two_mul_add_two_portTriangleGraph {k : ℕ} (hk : 0 < k) :
    (portTriangleGraph k).IsVertexConnected (2 * k + 2) := by
  classical
  change (portTriangleGraph k).IsVertexConnected ((2 * k + 2 : ℕ) : ℕ∞)
  rw [isVertexConnected_iff_finset_connected]
  refine ⟨by rw [card_portTriangleVertex]; omega, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk1 | hk2
  · subst hk1
    have hs' : s.card < 4 := by omega
    exact (isVertexConnected_iff_finset_connected.mp
      isVertexConnected_four_portTriangleGraph_one).2 s hs'
  · have hex_r₀ : ∃ r₀ : Fin k, (s.filter (fun v ↦ v.2.2 = r₀)).card ≤ 2 := by
      by_contra hno
      push Not at hno
      have hsum_eq : s.card = ∑ r : Fin k, (s.filter (fun v ↦ v.2.2 = r)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
      have hsum_ge : ∑ _r : Fin k, 3 ≤ ∑ r : Fin k, (s.filter (fun v ↦ v.2.2 = r)).card :=
        Finset.sum_le_sum fun r _ ↦ hno r
      have h3k : 3 * k ≤ s.card := by
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
          ← hsum_eq] using hsum_ge
      omega
    obtain ⟨r₀, hr₀⟩ := hex_r₀
    let s₀ : Finset (layerSet k r₀) := s.subtype (· ∈ layerSet k r₀)
    have hs₀_card : s₀.card < 4 := by
      have hsub_card : s₀.card = (s.filter (· ∈ layerSet k r₀)).card :=
        Finset.card_subtype _ s
      have hfilt_eq : s.filter (· ∈ layerSet k r₀) = s.filter (fun v ↦ v.2.2 = r₀) := by
        ext v
        simp
      rw [hsub_card, hfilt_eq]
      omega
    have hlayer_conn :
        (((portTriangleGraph k).induce (layerSet k r₀)).induce (s₀ᶜ : Set _)).Connected :=
      (isVertexConnected_iff_finset_connected.mp
        (isVertexConnected_four_induce_layerSet r₀)).2 s₀ hs₀_card
    obtain ⟨⟨w₀_layer, hw₀_s₀⟩⟩ := hlayer_conn.nonempty
    have hw₀_s : w₀_layer.1 ∉ s := by
      simpa [s₀, Finset.mem_subtype] using hw₀_s₀
    let w₀ : (sᶜ : Set ((Fin 3 → ZMod 2) × Fin 3 × Fin k)) := ⟨w₀_layer.1, hw₀_s⟩
    have hlayer_reach : ∀ {v : (Fin 3 → ZMod 2) × Fin 3 × Fin k},
        v ∈ layerSet k r₀ → ∀ (hvs : v ∉ s),
        ((portTriangleGraph k).induce (sᶜ : Set _)).Reachable ⟨v, hvs⟩ w₀ := by
      intro v hvL hvs
      have hvs₀ : (⟨v, hvL⟩ : layerSet k r₀) ∉ s₀ := by
        simpa [s₀, Finset.mem_subtype] using hvs
      have hreach₀ := hlayer_conn.preconnected ⟨⟨v, hvL⟩, hvs₀⟩ ⟨w₀_layer, hw₀_s₀⟩
      let f : ((portTriangleGraph k).induce (layerSet k r₀)).induce (s₀ᶜ : Set _) →g
          (portTriangleGraph k).induce (sᶜ : Set _) :=
        ⟨fun z ↦ ⟨z.1.1, fun hmem ↦ z.2 (Finset.mem_subtype.mpr hmem)⟩, fun h ↦ h⟩
      exact hreach₀.map f
    refine (connected_iff_exists_forall_reachable _).mpr ⟨w₀, fun u ↦ ?_⟩
    rcases u with ⟨⟨x, i, r⟩, hu⟩
    by_contra hnot
    have hnot' : ¬ ((portTriangleGraph k).induce (sᶜ : Set _)).Reachable ⟨(x, i, r), hu⟩ w₀ :=
      fun h ↦ hnot h.symm
    exact not_reachable_layer_neighbor_contradiction hs hr₀ hlayer_reach hu hnot'

/-- For every `0 < k`, the vertex connectivity of `portTriangleGraph k` is at most `2 * k + 2`. -/
theorem vertexConnectivity_le_two_mul_add_two_portTriangleGraph {k : ℕ} (hk : 0 < k) :
    (portTriangleGraph k).vertexConnectivity ≤ (2 * k + 2 : ℕ) := by
  let r₀ : Fin k := ⟨0, hk⟩
  have hnt : Nontrivial ((Fin 3 → ZMod 2) × Fin 3 × Fin k) :=
    ⟨⟨(0, 0, r₀), (0, 1, r₀), fun h ↦ by simp at h⟩⟩
  calc
    (portTriangleGraph k).vertexConnectivity
        ≤ (portTriangleGraph k).edgeConnectivity := vertexConnectivity_le_edgeConnectivity
    _ ≤ ((portTriangleGraph k).degree (0, 0, r₀) : ℕ∞) := edgeConnectivity_le_degree _
    _ = ((2 * k + 2 : ℕ) : ℕ∞) := by
        rw [degree_portTriangleGraph_zero, Nat.add_comm]

/-- For every `0 < k`, the vertex connectivity of `portTriangleGraph k` equals `2 * k + 2`. -/
theorem vertexConnectivity_portTriangleGraph {k : ℕ} (hk : 0 < k) :
    (portTriangleGraph k).vertexConnectivity = (2 * k + 2 : ℕ) := by
  have hne : Nonempty ((Fin 3 → ZMod 2) × Fin 3 × Fin k) := ⟨(0, 0, ⟨0, hk⟩)⟩
  refine le_antisymm (vertexConnectivity_le_two_mul_add_two_portTriangleGraph hk) ?_
  exact (isVertexConnected_iff_le_vertexConnectivity (2 * k + 2)).mp
    (by simpa using isVertexConnected_two_mul_add_two_portTriangleGraph hk)

/-- The minimum natural `m` for which `portTriangleGraph 1` is `m`-vertex-connected is `0`. -/
theorem sInf_isVertexConnected_portTriangleGraph_one :
    sInf {m : ℕ | (portTriangleGraph 1).IsVertexConnected m} = 0 := by
  have h0 : (0 : ℕ) ∈ {m : ℕ | (portTriangleGraph 1).IsVertexConnected m} :=
    isVertexConnected_zero.mpr ⟨(0, 0, 0)⟩
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

/-- The minimum positive `m` for which `portTriangleGraph 1` is `m`-vertex-connected is `1`. -/
theorem sInf_pos_isVertexConnected_portTriangleGraph_one :
    sInf {m : ℕ | 0 < m ∧ (portTriangleGraph 1).IsVertexConnected m} = 1 := by
  have h1 : (1 : ℕ) ∈ {m : ℕ | 0 < m ∧ (portTriangleGraph 1).IsVertexConnected m} :=
    ⟨one_pos, isVertexConnected_four_portTriangleGraph_one.anti (by norm_num)⟩
  exact le_antisymm (Nat.sInf_le h1) (le_csInf ⟨1, h1⟩ fun _ hm ↦ hm.1)

/-- The vertex connectivity of `portTriangleGraph 1` is `4`. -/
theorem vertexConnectivity_portTriangleGraph_one :
    (portTriangleGraph 1).vertexConnectivity = 4 := by
  rw [vertexConnectivity_portTriangleGraph one_pos]
  norm_num

end SimpleGraph
