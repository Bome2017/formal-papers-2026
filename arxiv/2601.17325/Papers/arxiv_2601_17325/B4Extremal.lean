module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, Pragya Verma, "Bounds on Linear
   Turán Number for Trees", arXiv:2601.17325 (arXiv:2601.17325v4),
   https://arxiv.org/abs/2601.17325. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2601_17325.B4Bound
import Papers.arxiv_2601_17325.Defs

/-!
# Extremal Characterization and Exact Linear Turán Number for `B_4^r` (`arXiv:2601.17325v4`)

This module formalizes the extremal hypergraph characterization and exact linear Turán number
equality criteria for the four-edge hypertree configuration $B_4^r$ from Rajat Adak and Pragya
Verma, *Bounds on Linear Turán Number for Trees* (`arXiv:2601.17325v4`), proved under standard Lean
axioms:

1. **Extremal regularity and closed star neighborhood structure**:
   - `degree_eq_add_one_of_bFour_extremal`: every linear `B_4^r`-free `r`-uniform hypergraph
     (`2 ≤ r`) attaining `r * #H.edges = (r + 1) * Fintype.card V` is `(r + 1)`-regular.
   - `closedStarVerts`, `mem_closedStarVerts_iff`, `card_closedStarVerts_eq_sq`: the closed star
     vertex set around an `(r + 1)`-degree vertex in a linear `r`-uniform hypergraph has
     cardinality `r ^ 2`.
   - `closedStarVerts_eq_univ_of_connected` and
     `closedStarVerts_restrict_eq_univ_of_mem_components`: in any connected linear `B_4^r`-free
     `r`-uniform hypergraph, an `(r + 1)`-degree vertex's closed star spans all vertices.
   - `isBIBD_sq_of_connected_bFour_extremal`: every connected extremal linear `B_4^r`-free
     `r`-uniform hypergraph has `r ^ 2` vertices and forms a Steiner `2`-design `S(2, r, r ^ 2)`.
2. **Full extremal characterization and Turán equality**:
   - `isLinear_not_embeds_bFour_and_mul_card_edges_eq_iff` and
     `isLinear_not_embeds_bFour_and_card_edges_real_eq_iff`: a linear `r`-uniform hypergraph is
     `B_4^r`-free with `r * #H.edges = (r + 1) * Fintype.card V` if and only if it is isomorphic to
     a vertex-disjoint union of Steiner systems `S(2, r, r ^ 2)`.
   - `linearExtremalNumber_bFourHypergraph_eq_of_isBIBD`,
     `linearExtremalNumber_bFourHypergraph_real_eq_of_isBIBD`,
     `linearExtremalNumber_bFourHypergraph_eq_iff_dvd_of_exists_isBIBD`,
     `linearExtremalNumber_bFourHypergraph_eq_iff`, and the affine-plane witness
     `linearExtremalNumber_bFourHypergraph_three_nine_mul`.

## Main declarations

- `Papers.arxiv_2601_17325.degree_eq_add_one_of_bFour_extremal`
- `Papers.arxiv_2601_17325.closedStarVerts`,
  `Papers.arxiv_2601_17325.card_closedStarVerts_eq_sq`,
  `Papers.arxiv_2601_17325.closedStarVerts_eq_univ_of_connected`,
  `Papers.arxiv_2601_17325.isBIBD_sq_of_connected_bFour_extremal`
- `Papers.arxiv_2601_17325.isLinear_not_embeds_bFour_and_mul_card_edges_eq_iff`,
  `Papers.arxiv_2601_17325.isLinear_not_embeds_bFour_and_card_edges_real_eq_iff`
- `Papers.arxiv_2601_17325.linearExtremalNumber_bFourHypergraph_eq_of_isBIBD`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_bFourHypergraph_real_eq_of_isBIBD`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_bFourHypergraph_eq_iff_dvd_of_exists_isBIBD`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_bFourHypergraph_eq_iff`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_bFourHypergraph_three_nine_mul`

## Source correspondence

- `main.tex` (`arXiv:2601.17325v4`):
  - Section 4.2, Only-If part (`lines 339–396`):
    - Claim on lines 342–352 ($H$ is $(r + 1)$-regular):
      `degree_eq_add_one_of_bFour_extremal`.
    - Closed star set $X$ (`lines 354–360`) and Claim on lines 361–380 ($V(H) = X$):
      `closedStarVerts`, `card_closedStarVerts_eq_sq`, `closedStarVerts_eq_univ_of_connected`,
      `closedStarVerts_restrict_eq_univ_of_mem_components`.
    - Connected Steiner deduction (`lines 382–395`):
      `isBIBD_sq_of_connected_bFour_extremal`.
  - Section 2, Theorem 3 (`lines 225–227`) and Section 4.2 (`lines 305–396`):
    `isLinear_not_embeds_bFour_and_mul_card_edges_eq_iff`,
    `isLinear_not_embeds_bFour_and_card_edges_real_eq_iff`,
    `linearExtremalNumber_bFourHypergraph_eq_of_isBIBD`,
    `linearExtremalNumber_bFourHypergraph_real_eq_of_isBIBD`,
    `linearExtremalNumber_bFourHypergraph_eq_iff_dvd_of_exists_isBIBD`,
    `linearExtremalNumber_bFourHypergraph_eq_iff`,
    `linearExtremalNumber_bFourHypergraph_three_nine_mul`.
-/

public section

namespace Papers.arxiv_2601_17325

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph

/-! ### 1. Regularity and Closed Star Neighborhood of Extremal Hypergraphs -/

section ConnectedExtremal

private lemma minDeg_ge_two_of_bFour_extremal {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (hfree : ¬ (bFourHypergraph r hr).Embeds H)
    (hEq : r * #H.edges = (r + 1) * Fintype.card V) (v : V) :
    2 ≤ H.degree v := by
  by_contra hlt
  have hv_deg : H.degree v ≤ 1 := by omega
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  let S : Finset V := univ.erase v
  have hScard : Fintype.card ↥S = Fintype.card V - 1 := by
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ v), card_univ]
  have hSfree : ¬ (bFourHypergraph r hr).Embeds (H.restrict S) := fun h ↦ by
    rcases embeds_iff.mp h with ⟨f, hf⟩
    rcases embeds_iff.mp (H.restrict_embeds S) with ⟨g, hg⟩
    exact hfree (hg.comp hf).embeds
  have hbound := mul_card_edges_le_of_not_embeds_bFourHypergraph hr (hlin.restrict S) hSfree
  rw [hScard] at hbound
  have hsum : #(H.restrict S).edges + H.degree v = #H.edges := card_edges_restrict_erase H v
  have hmul_sub : (r + 1) * Fintype.card V = (r + 1) * (Fintype.card V - 1) + (r + 1) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpos
    rw [hd]; simp [mul_add, add_comm]
  have hmul_le : r * #H.edges ≤ r * #(H.restrict S).edges + r := by
    calc r * #H.edges ≤ r * (#(H.restrict S).edges + 1) := Nat.mul_le_mul_left r (by omega)
      _ = r * #(H.restrict S).edges + r := by ring
  omega

/-- Every linear `B_4^r`-free `r`-uniform hypergraph `H` (`2 ≤ r`) satisfying
`r * #H.edges = (r + 1) * Fintype.card V` is `(r + 1)`-regular: `H.degree v = r + 1` for all
`v : V`. -/
theorem degree_eq_add_one_of_bFour_extremal {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (hfree : ¬ (bFourHypergraph r hr).Embeds H)
    (hEq : r * #H.edges = (r + 1) * Fintype.card V) (v : V) :
    H.degree v = r + 1 := by
  have hmin : ∀ w : V, 2 ≤ H.degree w :=
    minDeg_ge_two_of_bFour_extremal hr hlin hfree hEq
  have hle_all : ∀ w : V, H.degree w ≤ r + 1 := fun w ↦ by
    by_contra hgt
    exact hfree (embeds_bFourHypergraph_of_minDeg_two_of_degree_ge_add_two hr hlin hmin
      (by omega : r + 2 ≤ H.degree w))
  have hsum : ∑ w : V, H.degree w = ∑ _w : V, (r + 1) := by
    rw [H.sum_degree_eq_mul_card_edges, hEq, sum_const, card_univ, smul_eq_mul, mul_comm]
  exact (Finset.sum_eq_sum_iff_of_le (fun w _ ↦ hle_all w)).mp hsum v (mem_univ v)

/-- The closed star vertex set `{v} ∪ ⋃_{e ∈ H.incEdges v} (e \ {v})` around a vertex `v` in an
`r`-uniform hypergraph `H`. -/
def closedStarVerts {V : Type*} [DecidableEq V] {r : ℕ}
    (H : UniformHypergraph r V) (v : V) : Finset V :=
  insert v ((H.incEdges v).biUnion fun e ↦ e.erase v)

lemma closedStarVerts_def {V : Type*} [DecidableEq V] {r : ℕ}
    (H : UniformHypergraph r V) (v : V) :
    closedStarVerts H v = insert v ((H.incEdges v).biUnion fun e ↦ e.erase v) := by
  rfl

@[simp]
theorem mem_closedStarVerts_iff {V : Type*} [DecidableEq V] {r : ℕ}
    {H : UniformHypergraph r V} {v x : V} :
    x ∈ closedStarVerts H v ↔ x = v ∨ ∃ e ∈ H.edges, v ∈ e ∧ x ∈ e := by
  rw [closedStarVerts_def, mem_insert, mem_biUnion]
  by_cases hxv : x = v
  · subst hxv; simp
  · simp only [hxv, false_or, mem_incEdges_iff, mem_erase, ne_eq, not_false_eq_true, true_and]
    exact ⟨fun ⟨e, ⟨he, hve⟩, hxe⟩ ↦ ⟨e, he, hve, hxe⟩,
      fun ⟨e, he, hve, hxe⟩ ↦ ⟨e, ⟨he, hve⟩, hxe⟩⟩

/-- In a linear `r`-uniform hypergraph `H` (`2 ≤ r`), if `H.degree v = r + 1`, then
`#(closedStarVerts H v) = r ^ 2`. -/
theorem card_closedStarVerts_eq_sq {V : Type*} [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    {H : UniformHypergraph r V} (hlin : H.IsLinear) {v : V} (hdeg : H.degree v = r + 1) :
    #(closedStarVerts H v) = r ^ 2 := by
  rw [closedStarVerts_def]
  have hv_not_bi : v ∉ (H.incEdges v).biUnion fun e ↦ e.erase v := by
    simp only [mem_biUnion, mem_incEdges_iff, mem_erase, not_exists, not_and]
    intro _ _ hne
    exact (hne rfl).elim
  have hdisj_er : ((H.incEdges v) : Set (Finset V)).PairwiseDisjoint (fun e ↦ e.erase v) := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    exact hne (hlin.eq_of_pair_subset (mem_incEdges_iff.mp he₁).1 (mem_incEdges_iff.mp he₂).1
      (mem_erase.mp hy₁).1.symm (mem_incEdges_iff.mp he₁).2 (mem_erase.mp hy₁).2
      (mem_incEdges_iff.mp he₂).2 (mem_erase.mp hy₂).2)
  rw [card_insert_of_notMem hv_not_bi, card_biUnion hdisj_er]
  have hsum_er : ∑ e ∈ H.incEdges v, #(e.erase v) = ∑ _e ∈ H.incEdges v, (r - 1) := by
    refine sum_congr rfl fun e he ↦ ?_
    rw [card_erase_of_mem (mem_incEdges_iff.mp he).2, H.edge_card e (mem_incEdges_iff.mp he).1]
  rw [hsum_er, sum_const, smul_eq_mul, ← degree_def, hdeg]
  zify [show 1 ≤ r by omega, show 1 ≤ r ^ 2 by nlinarith]
  ring

private lemma exists_edge_crossing_of_isConnected {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} {H : UniformHypergraph r V} (hconn : H.toHypergraph.IsConnected)
    {X : Finset V} (hX_ne : X.Nonempty) (hXc_ne : (Xᶜ : Finset V).Nonempty) :
    ∃ f ∈ H.edges, (f ∩ X).Nonempty ∧ (f ∩ Xᶜ).Nonempty := by
  obtain ⟨v₀, hv₀⟩ := hX_ne
  obtain ⟨w₀, hw₀⟩ := hXc_ne
  have hreach : H.toHypergraph.VertReachable v₀ w₀ := hconn.2 (by simp) (by simp)
  rcases hreach with ⟨_, _, hrel⟩
  have hind : ∀ y : V, Relation.ReflTransGen H.toHypergraph.Adj v₀ y → y ∉ X →
      ∃ f ∈ H.edges, (f ∩ X).Nonempty ∧ (f ∩ Xᶜ).Nonempty := by
    intro y hrel'
    induction hrel' with
    | refl =>
      intro hyX
      exact (hyX hv₀).elim
    | @tail b c _ hbc ih =>
      intro hcX
      rcases hbc with ⟨s, hs, hbs, hcs⟩
      rw [toHypergraph_edgeSet] at hs
      rcases hs with ⟨f, hf, rfl⟩
      by_cases hbX : b ∈ X
      · exact ⟨f, hf, ⟨b, mem_inter.mpr ⟨hbs, hbX⟩⟩, ⟨c, mem_inter.mpr ⟨hcs, mem_compl.mpr hcX⟩⟩⟩
      · exact ih hbX
  exact hind w₀ hrel (mem_compl.mp hw₀)

/-- In any connected linear `B_4^r`-free `r`-uniform hypergraph `H` (`2 ≤ r`), if a vertex `v` has
degree `r + 1`, then `closedStarVerts H v = univ`. -/
theorem closedStarVerts_eq_univ_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V} (hconn : H.toHypergraph.IsConnected)
    (hlin : H.IsLinear) (hfree : ¬ (bFourHypergraph r hr).Embeds H)
    {v : V} (hdeg : H.degree v = r + 1) :
    closedStarVerts H v = univ := by
  let X : Finset V := closedStarVerts H v
  change X = univ
  by_contra hne
  have hXc_ne : (Xᶜ : Finset V).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    apply hne
    rw [eq_univ_iff_forall]
    intro x
    by_contra hx
    have hmem : x ∈ (Xᶜ : Finset V) := mem_compl.mpr hx
    rw [h0] at hmem
    exact notMem_empty x hmem
  have hvX : v ∈ X := mem_closedStarVerts_iff.mpr (Or.inl rfl)
  obtain ⟨f, hf, ⟨u, hu⟩, ⟨w, hw⟩⟩ :=
    exists_edge_crossing_of_isConnected hconn ⟨v, hvX⟩ hXc_ne
  have huf : u ∈ f := (mem_inter.mp hu).1
  have huX : u ∈ X := (mem_inter.mp hu).2
  have hwf : w ∈ f := (mem_inter.mp hw).1
  have hwX : w ∉ X := mem_compl.mp (mem_inter.mp hw).2
  have hvf : v ∉ f := fun hvf ↦
    hwX (mem_closedStarVerts_iff.mpr (Or.inr ⟨f, hf, hvf, hwf⟩))
  have huv : u ≠ v := fun hEq ↦ hvf (hEq ▸ huf)
  obtain ⟨e₁, he₁, hve₁, hue₁⟩ := (mem_closedStarVerts_iff.mp huX).resolve_left huv
  let Meet := (H.incEdges v).filter (fun e ↦ ¬ Disjoint e f)
  let Disj := (H.incEdges v).filter (fun e ↦ Disjoint e f)
  have hvw : v ∉ f.erase w := fun h ↦ hvf (mem_erase.mp h).2
  have hmeet_le : #Meet ≤ #(f.erase w) := by
    refine card_incEdges_filter_not_disjoint_le hlin f (f.erase w) (fun e he ↦ ?_) hvw
    rcases not_disjoint_iff.mp (mem_filter.mp he).2 with ⟨x, hxe, hxf⟩
    rcases mem_incEdges_iff.mp (mem_filter.mp he).1 with ⟨heH, hve⟩
    have hxw : x ≠ w := fun hEq ↦
      hwX (hEq ▸ mem_closedStarVerts_iff.mpr (Or.inr ⟨e, heH, hve, hxe⟩))
    exact ⟨x, mem_erase.mpr ⟨hxw, hxf⟩, hxe⟩
  have hfw_card : #(f.erase w) = r - 1 := by rw [card_erase_of_mem hwf, H.edge_card f hf]
  have hpart : #Disj + #Meet = #(H.incEdges v) :=
    card_filter_add_card_filter_not (fun e ↦ Disjoint e f)
  have hdisj_ge : 2 ≤ #Disj := by
    rw [← degree_def, hdeg] at hpart
    omega
  obtain ⟨e₂, he₂_mem, e₃, he₃_mem, he₂₃⟩ := one_lt_card.mp (by omega : 1 < #Disj)
  rcases mem_filter.mp he₂_mem with ⟨he₂_inc, hd₂⟩
  rcases mem_filter.mp he₃_mem with ⟨he₃_inc, hd₃⟩
  rcases mem_incEdges_iff.mp he₂_inc with ⟨he₂, hve₂⟩
  rcases mem_incEdges_iff.mp he₃_inc with ⟨he₃, hve₃⟩
  have he₁_not_disj : ¬ Disjoint e₁ f := not_disjoint_iff.mpr ⟨u, hue₁, huf⟩
  have he₁₂ : e₁ ≠ e₂ := fun hEq' ↦ he₁_not_disj (hEq' ▸ hd₂)
  have he₁₃ : e₁ ≠ e₃ := fun hEq' ↦ he₁_not_disj (hEq' ▸ hd₃)
  exact hfree ((embeds_bFourHypergraph_iff hr hlin).mpr
    ⟨e₂, he₂, e₃, he₃, e₁, he₁, f, hf, he₂₃, he₁₂.symm, he₁₃.symm,
      ⟨v, hve₂, hve₃, hve₁⟩, hd₂, hd₃, ⟨u, mem_inter.mpr ⟨hue₁, huf⟩⟩⟩)

/-- Every connected component `C ∈ H.components` induces a connected uniform hypergraph
`H.restrict C`. -/
theorem isConnected_restrict_of_mem_components {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} {H : UniformHypergraph r V} {C : Finset V} (hC : C ∈ H.components) :
    (H.restrict C).toHypergraph.IsConnected := by
  obtain ⟨v₀, hv₀C⟩ := H.nonempty_of_mem_components hC
  refine ⟨⟨⟨v₀, hv₀C⟩, by simp⟩, fun x _ y _ ↦ ?_⟩
  have hreach : H.toHypergraph.VertReachable x.1 y.1 := by
    rw [← H.componentOf_eq_componentOf_iff,
      H.componentOf_eq_of_mem_components hC x.2,
      H.componentOf_eq_of_mem_components hC y.2]
  rcases hreach with ⟨_, _, hrel⟩
  have hind : ∀ z : V, Relation.ReflTransGen H.toHypergraph.Adj x.1 z →
      ∀ hzC : z ∈ C, (H.restrict C).toHypergraph.VertReachable x ⟨z, hzC⟩ := by
    intro z hrel'
    induction hrel' with
    | refl =>
      intro _
      exact Hypergraph.VertReachable.refl (by simp)
    | @tail b c hxb hbc ih =>
      intro hcC
      rcases hbc with ⟨s, hs, hbs, hcs⟩
      rw [toHypergraph_edgeSet] at hs
      rcases hs with ⟨f₀, hf₀, rfl⟩
      have hf₀_C : f₀ ⊆ C := fun w hw ↦ by
        rw [← H.componentOf_eq_of_mem_components hC x.2, mem_componentOf_iff]
        exact ⟨by simp, by simp,
          Relation.ReflTransGen.tail hxb ⟨_, coe_mem_toHypergraph_edgeSet.mpr hf₀, hbs, hw⟩⟩
      have hbC : b ∈ C := hf₀_C hbs
      let fSub : Finset ↥C := f₀.subtype (· ∈ C)
      have hfSub_mem : fSub ∈ (H.restrict C).edges := by
        rw [mem_edges_restrict_iff]
        have hmap : fSub.map (Function.Embedding.subtype _) = f₀ := by
          ext w
          simp only [fSub, mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
            exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨hf₀_C hw, hw⟩⟩
        rw [hmap]
        exact hf₀
      exact (ih hbC).trans (Hypergraph.VertReachable.of_mem_edgeSet
        (coe_mem_toHypergraph_edgeSet.mpr hfSub_mem)
        (mem_subtype.mpr hbs) (mem_subtype.mpr hcs))
  exact hind y.1 hrel y.2

/-- Component-restriction form of closed star surjectivity: for any `C ∈ H.components`, if
`H.restrict C` is linear, `B_4^r`-free (`2 ≤ r`), and `(H.restrict C).degree v = r + 1`, then
`closedStarVerts (H.restrict C) v = univ`. -/
theorem closedStarVerts_restrict_eq_univ_of_mem_components {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V} {C : Finset V} (hC : C ∈ H.components)
    (hHC_lin : (H.restrict C).IsLinear)
    (hHC_free : ¬ (bFourHypergraph r hr).Embeds (H.restrict C))
    {v : ↥C} (hdeg : (H.restrict C).degree v = r + 1) :
    closedStarVerts (H.restrict C) v = univ :=
  closedStarVerts_eq_univ_of_connected hr (isConnected_restrict_of_mem_components hC)
    hHC_lin hHC_free hdeg

/-- Every connected linear `B_4^r`-free `r`-uniform hypergraph `H` (`2 ≤ r`) attaining
`r * #H.edges = (r + 1) * Fintype.card V` has `r ^ 2` vertices and forms a Steiner `2`-design
`S(2, r, r ^ 2)` (`H.edges.IsBIBD (r ^ 2) r 1`). -/
theorem isBIBD_sq_of_connected_bFour_extremal {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V} (hconn : H.toHypergraph.IsConnected)
    (hlin : H.IsLinear) (hfree : ¬ (bFourHypergraph r hr).Embeds H)
    (hEq : r * #H.edges = (r + 1) * Fintype.card V) :
    Fintype.card V = r ^ 2 ∧ H.edges.IsBIBD (r ^ 2) r 1 := by
  obtain ⟨v, -⟩ := hconn.1
  have hdeg : H.degree v = r + 1 := degree_eq_add_one_of_bFour_extremal hr hlin hfree hEq v
  have hX_card : #(closedStarVerts H v) = r ^ 2 := card_closedStarVerts_eq_sq hr hlin hdeg
  have hX_univ : closedStarVerts H v = univ :=
    closedStarVerts_eq_univ_of_connected hr hconn hlin hfree hdeg
  have hV_card : Fintype.card V = r ^ 2 := by
    rw [← card_univ, ← hX_univ, hX_card]
  have hH_edges_eq : #H.edges = r * (r + 1) := by
    have hmul : r * #H.edges = r * (r * (r + 1)) := by
      calc r * #H.edges = (r + 1) * Fintype.card V := hEq
        _ = (r + 1) * r ^ 2 := by rw [hV_card]
        _ = r * (r * (r + 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) hmul
  have hchoose_eq : #H.edges * r.choose 2 = (Fintype.card V).choose 2 := by
    have h2 : 2 * (#H.edges * r.choose 2) = 2 * (Fintype.card V).choose 2 := by
      have hct : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := fun m ↦ by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
      rw [← mul_assoc, mul_comm 2 #H.edges, mul_assoc, hct r, hct (Fintype.card V),
        hH_edges_eq, hV_card]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
      have h1 : (2 + d) ^ 2 - 1 = (2 + d - 1) * (2 + d + 1) := by
        zify [show 1 ≤ (2 + d) ^ 2 by nlinarith, show 1 ≤ 2 + d by omega]
        ring
      rw [h1]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
  have hV2 : 2 ≤ Fintype.card V := by rw [hV_card]; nlinarith
  have hbibd := (hlin.card_edges_mul_choose_eq_iff_isBIBD hr hV2).mp hchoose_eq
  rw [hV_card] at hbibd
  exact ⟨hV_card, hbibd⟩

end ConnectedExtremal

/-! ### 2. Full Extremal Characterization and Exact Turán Equality -/

section FullExtremalCharacterization

private lemma exists_iso_sigmaUnion_of_b4_extremal {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (hfree : ¬ (bFourHypergraph r hr).Embeds H)
    (hEq : r * #H.edges = (r + 1) * Fintype.card V) :
    ∃ (m : ℕ) (B : Fin m → Finset (Finset (Fin (r ^ 2))))
      (hB : ∀ i, (B i).IsBIBD (r ^ 2) r 1), H.IsIso (sigmaUnion fun i ↦ ofBIBD (hB i)) := by
  let m := #H.components
  let eqC : Fin m ≃ ↥H.components := (H.components.equivFinOfCardEq rfl).symm
  have hcomp_bound : ∀ C ∈ H.components, r * #(H.compEdges C) ≤ (r + 1) * #C := fun C _ ↦ by
    have hC_free : ¬ (bFourHypergraph r hr).Embeds (H.restrict C) := fun h ↦ by
      rcases embeds_iff.mp h with ⟨f, hf⟩
      rcases embeds_iff.mp (H.restrict_embeds C) with ⟨g, hg⟩
      exact hfree (hg.comp hf).embeds
    have hb := mul_card_edges_le_of_not_embeds_bFourHypergraph hr (hlin.restrict C) hC_free
    rwa [card_edges_restrict, ← compEdges_eq_edges_induce, Fintype.card_coe] at hb
  have hcomp_sum : ∑ C ∈ H.components, r * #(H.compEdges C) =
      ∑ C ∈ H.components, (r + 1) * #C := by
    rw [← mul_sum, ← mul_sum, H.sum_card_compEdges_eq_card_edges (by omega : 1 ≤ r),
      H.sum_card_components, hEq]
  have hC_data : ∀ i : Fin m,
      #(eqC i).1 = r ^ 2 ∧ (H.restrict (eqC i).1).edges.IsBIBD (r ^ 2) r 1 := fun i ↦ by
    let C := (eqC i).1
    have hCi : C ∈ H.components := (eqC i).2
    have hC_eq : r * #(H.restrict C).edges = (r + 1) * Fintype.card ↥C := by
      have h1 := (Finset.sum_eq_sum_iff_of_le hcomp_bound).mp hcomp_sum C hCi
      rwa [card_edges_restrict, ← compEdges_eq_edges_induce, Fintype.card_coe]
    have hC_free : ¬ (bFourHypergraph r hr).Embeds (H.restrict C) := fun h ↦ by
      rcases embeds_iff.mp h with ⟨f, hf⟩
      rcases embeds_iff.mp (H.restrict_embeds C) with ⟨g, hg⟩
      exact hfree (hg.comp hf).embeds
    have hres := isBIBD_sq_of_connected_bFour_extremal hr
      (isConnected_restrict_of_mem_components hCi) (hlin.restrict C) hC_free hC_eq
    rwa [Fintype.card_coe] at hres
  let equivSq : ∀ i : Fin m, ↥(eqC i).1 ≃ Fin (r ^ 2) := fun i ↦
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, (hC_data i).1])
  let B : Fin m → Finset (Finset (Fin (r ^ 2))) := fun i ↦
    (H.restrict (eqC i).1).edges.image (Finset.map (equivSq i).toEmbedding)
  have hB : ∀ i : Fin m, (B i).IsBIBD (r ^ 2) r 1 := fun i ↦
    (Equiv.isBIBD_image_iff (equivSq i)).mpr (hC_data i).2
  let toFun : V → Σ _i : Fin m, Fin (r ^ 2) := fun v ↦
    let C := H.componentOf v
    let i := eqC.symm ⟨C, H.componentOf_mem_components v⟩
    ⟨i, equivSq i ⟨v, by
      have hi : (eqC i).1 = C := congrArg Subtype.val (eqC.apply_symm_apply _)
      rw [hi]
      exact H.mem_componentOf_self v⟩⟩
  let invFun : (Σ _i : Fin m, Fin (r ^ 2)) → V := fun ⟨i, x⟩ ↦ ((equivSq i).symm x).1
  have hto_left : Function.LeftInverse invFun toFun := fun v ↦ by
    dsimp [invFun, toFun]
    exact congrArg Subtype.val ((equivSq _).symm_apply_apply _)
  have hto_right : Function.RightInverse invFun toFun := by
    rintro ⟨i, x⟩
    dsimp [invFun, toFun]
    set y : ↥(eqC i).1 := (equivSq i).symm x
    have hcomp_eq' : H.componentOf y.1 = (eqC i).1 :=
      H.componentOf_eq_of_mem_components (eqC i).2 y.2
    have hi_eq : eqC.symm ⟨H.componentOf y.1, H.componentOf_mem_components y.1⟩ = i :=
      eqC.symm_apply_eq.mpr (Subtype.ext hcomp_eq')
    refine Sigma.ext hi_eq ?_
    have heq_sub : ∀ (j : Fin m) (hj : j = i) (z : ↥(eqC j).1) (hz : z.1 = y.1),
        HEq (equivSq j z) x := by
      intro j hj z hz
      subst hj
      obtain rfl : z = y := Subtype.ext hz
      simp [y]
    exact heq_sub _ hi_eq _ rfl
  let φ : V ≃ Σ _i : Fin m, Fin (r ^ 2) := ⟨toFun, invFun, hto_left, hto_right⟩
  refine ⟨m, B, hB, isIso_iff.mpr ⟨⟨φ, fun e _ ↦ ?_⟩⟩⟩
  have hmap_sub : ∀ (i : Fin m) (e₀ : Finset (Fin (r ^ 2))),
      ((e₀.map (equivSq i).symm.toEmbedding).map (Function.Embedding.subtype _)).map
        φ.toEmbedding = e₀.map ⟨Sigma.mk i, sigma_mk_injective⟩ := fun i e₀ ↦ by
    ext ⟨j, x⟩
    simp only [mem_map, Function.Embedding.coe_subtype, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨w, ⟨z, ⟨a, ha, rfl⟩, rfl⟩, hEq'⟩
      exact ⟨a, ha, (hto_right ⟨i, a⟩).symm.trans hEq'⟩
    · rintro ⟨a, ha, hEq'⟩
      exact ⟨((equivSq i).symm a).1, ⟨(equivSq i).symm a, ⟨a, ha, rfl⟩, rfl⟩,
        (hto_right ⟨i, a⟩).trans hEq'⟩
  constructor
  · intro heH
    obtain ⟨u, hu⟩ := card_pos.mp (by rw [H.edge_card e heH]; omega : 0 < #e)
    let i := eqC.symm ⟨H.componentOf u, H.componentOf_mem_components u⟩
    have hi_sub : e ⊆ (eqC i).1 := fun z hz ↦ by
      have hi : (eqC i).1 = H.componentOf u := congrArg Subtype.val (eqC.apply_symm_apply _)
      rw [hi, mem_componentOf_iff]
      exact Hypergraph.VertReachable.of_mem_edgeSet (coe_mem_toHypergraph_edgeSet.mpr heH) hu hz
    let eSub : Finset ↥(eqC i).1 := e.subtype (· ∈ (eqC i).1)
    have heSub_map : eSub.map (Function.Embedding.subtype _) = e := by
      ext z
      simp only [eSub, mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hi_sub hz, hz⟩⟩
    have heSub_mem : eSub ∈ (H.restrict (eqC i).1).edges := by
      rw [mem_edges_restrict_iff, heSub_map]; exact heH
    let e₀ : Finset (Fin (r ^ 2)) := eSub.map (equivSq i).toEmbedding
    have he₀_map : e₀.map (equivSq i).symm.toEmbedding = eSub := by
      ext y; simp only [e₀, mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ((equivSq i).symm_apply_apply z ▸ hy) ▸ hz,
        fun hy ↦ ⟨equivSq i y, ⟨y, hy, rfl⟩, (equivSq i).symm_apply_apply y⟩⟩
    refine mem_edges_sigmaUnion_iff.mpr ⟨i, e₀, ?_, ?_⟩
    · rw [edges_ofBIBD]; exact mem_image_of_mem _ heSub_mem
    · rw [← hmap_sub i e₀, he₀_map, heSub_map]
  · intro hσ
    rcases mem_edges_sigmaUnion_iff.mp hσ with ⟨i, e₀, he₀, hmap⟩
    rw [edges_ofBIBD] at he₀
    rcases mem_image.mp he₀ with ⟨eSub, heSub, rfl⟩
    have he₀_map : (eSub.map (equivSq i).toEmbedding).map (equivSq i).symm.toEmbedding = eSub := by
      ext y; simp only [mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ((equivSq i).symm_apply_apply z ▸ hy) ▸ hz,
        fun hy ↦ ⟨equivSq i y, ⟨y, hy, rfl⟩, (equivSq i).symm_apply_apply y⟩⟩
    have hmap2 := hmap_sub i (eSub.map (equivSq i).toEmbedding)
    rw [he₀_map] at hmap2
    rw [Finset.map_injective φ.toEmbedding (hmap.symm.trans hmap2.symm)]
    exact mem_edges_restrict_iff.mp heSub

private lemma sigmaUnion_ofBIBD_isLinear_not_bFour_and_card {r : ℕ} (hr : 2 ≤ r)
    (m : ℕ) (B : Fin m → Finset (Finset (Fin (r ^ 2))))
    (hB : ∀ i, (B i).IsBIBD (r ^ 2) r 1) :
    let U := sigmaUnion fun i ↦ ofBIBD (hB i)
    U.IsLinear ∧ ¬ (bFourHypergraph r hr).Embeds U ∧
      r * #U.edges = (r + 1) * Fintype.card (Σ _i : Fin m, Fin (r ^ 2)) := by
  intro U
  have hUlin : U.IsLinear := IsLinear.sigmaUnion fun i ↦ isLinear_ofBIBD (hB i)
  have hUfree : ¬ (bFourHypergraph r hr).Embeds U := by
    rw [(isLooseHypertree_bFourHypergraph r hr).embeds_sigmaUnion_iff (by omega : 1 ≤ r)]
    rintro ⟨i, hemb⟩
    have hBi : (ofBIBD (hB i)).edges.IsBIBD (r ^ 2) r 1 := by simpa [edges_ofBIBD] using hB i
    exact not_embeds_bFourHypergraph_of_isBIBD_sq hr hBi hemb
  have hUedges : #U.edges = m * (r * (r + 1)) := by
    rw [card_edges_sigmaUnion (by omega : 1 ≤ r)]
    calc ∑ i : Fin m, #(ofBIBD (hB i)).edges
        = ∑ _i : Fin m, (r * (r + 1)) := sum_congr rfl fun i _ ↦
            card_edges_isBIBD_sq hr (by simpa [edges_ofBIBD] using hB i)
      _ = m * (r * (r + 1)) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hUcard : Fintype.card (Σ _i : Fin m, Fin (r ^ 2)) = m * r ^ 2 := by
    rw [Fintype.card_sigma, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_fin]
  refine ⟨hUlin, hUfree, ?_⟩
  rw [hUedges, hUcard]; ring

/-- For `2 ≤ r`, a linear `r`-uniform hypergraph `H` on a finite vertex type `V` is `B_4^r`-free
and satisfies `r * #H.edges = (r + 1) * Fintype.card V` if and only if `H` is isomorphic to a
vertex-disjoint union of Steiner `2`-designs `S(2, r, r ^ 2)`. -/
theorem isLinear_not_embeds_bFour_and_mul_card_edges_eq_iff {V : Type*} [Fintype V]
    [DecidableEq V] {r : ℕ} (hr : 2 ≤ r) (H : UniformHypergraph r V) :
    (H.IsLinear ∧ ¬ (bFourHypergraph r hr).Embeds H ∧
        r * #H.edges = (r + 1) * Fintype.card V) ↔
      ∃ (m : ℕ) (B : Fin m → Finset (Finset (Fin (r ^ 2))))
        (hB : ∀ i, (B i).IsBIBD (r ^ 2) r 1), H.IsIso (sigmaUnion fun i ↦ ofBIBD (hB i)) := by
  constructor
  · rintro ⟨hlin, hfree, hEq⟩
    exact exists_iso_sigmaUnion_of_b4_extremal hr hlin hfree hEq
  · rintro ⟨m, B, hB, hiso⟩
    obtain ⟨hUlin, hUfree, hUmul⟩ := sigmaUnion_ofBIBD_isLinear_not_bFour_and_card hr m B hB
    rcases isIso_iff.mp hiso with ⟨φ⟩
    refine ⟨(Iso.isLinear_iff φ).mpr hUlin, fun h ↦ ?_, ?_⟩
    · rcases embeds_iff.mp h with ⟨f, hf⟩
      exact hUfree ((φ.isInducedEmbed.isEmbed).comp hf).embeds
    · rw [φ.card_edges_eq, Fintype.card_congr φ.toEquiv]; exact hUmul

/-- Real-valued extremal characterization for `bFourHypergraph r hr` (`2 ≤ r`): a linear
`r`-uniform hypergraph `H` on `V` is `B_4^r`-free with `(#H.edges : ℝ) = ((r + 1) * |V|) / r` if
and only if `H` is isomorphic to a vertex-disjoint union of Steiner `2`-designs `S(2, r, r ^ 2)`. -/
theorem isLinear_not_embeds_bFour_and_card_edges_real_eq_iff {V : Type*} [Fintype V]
    [DecidableEq V] {r : ℕ} (hr : 2 ≤ r) (H : UniformHypergraph r V) :
    (H.IsLinear ∧ ¬ (bFourHypergraph r hr).Embeds H ∧
        (#H.edges : ℝ) = ((r : ℝ) + 1) * (Fintype.card V : ℝ) / r) ↔
      ∃ (m : ℕ) (B : Fin m → Finset (Finset (Fin (r ^ 2))))
        (hB : ∀ i, (B i).IsBIBD (r ^ 2) r 1), H.IsIso (sigmaUnion fun i ↦ ofBIBD (hB i)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hiff : (#H.edges : ℝ) = ((r : ℝ) + 1) * (Fintype.card V : ℝ) / r ↔
      r * #H.edges = (r + 1) * Fintype.card V := by
    rw [eq_div_iff hrpos.ne', mul_comm (#H.edges : ℝ) (r : ℝ)]; norm_cast
  rw [hiff]
  exact isLinear_not_embeds_bFour_and_mul_card_edges_eq_iff hr H

/-- For `2 ≤ r`, if a Steiner `2`-design `S(2, r, r ^ 2)` exists and `r ^ 2 ∣ n`, then
`linearExtremalNumber (bFourHypergraph r hr) n = (r + 1) * n / r` and
`r * linearExtremalNumber (bFourHypergraph r hr) n = (r + 1) * n`. -/
theorem linearExtremalNumber_bFourHypergraph_eq_of_isBIBD {r n : ℕ} (hr : 2 ≤ r)
    (hdvd : r ^ 2 ∣ n) (hS : ∃ B : Finset (Finset (Fin (r ^ 2))), B.IsBIBD (r ^ 2) r 1) :
    linearExtremalNumber (bFourHypergraph r hr) n = (r + 1) * n / r ∧
      r * linearExtremalNumber (bFourHypergraph r hr) n = (r + 1) * n := by
  rcases hS with ⟨B, hB⟩
  set m := n / r ^ 2
  let U := sigmaUnion fun _ : Fin m ↦ ofBIBD hB
  have hcard : Fintype.card (Σ _i : Fin m, Fin (r ^ 2)) = n := by
    rw [Fintype.card_sigma, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_fin]
    exact Nat.div_mul_cancel hdvd
  let φ : (Σ _i : Fin m, Fin (r ^ 2)) ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let H : UniformHypergraph r (Fin n) := U.mapEquiv φ
  obtain ⟨hUlin, hUfree, hUmul⟩ :=
    sigmaUnion_ofBIBD_isLinear_not_bFour_and_card hr m (fun _ ↦ B) (fun _ ↦ hB)
  have hHlin : H.IsLinear := (isLinear_mapEquiv φ U).mpr hUlin
  have hHfree : ¬ (bFourHypergraph r hr).Embeds H := fun h ↦ by
    rcases embeds_iff.mp h with ⟨f, hf⟩
    exact hUfree (((U.isoMapEquiv φ).symm.isInducedEmbed.isEmbed).comp hf).embeds
  have hHmul : r * #H.edges = (r + 1) * n := by rw [card_edges_mapEquiv]; simpa [hcard] using hUmul
  have hlow := le_linearExtremalNumber_of_exists ⟨H, hHlin, hHfree, le_rfl⟩
  have hmul_eq : r * linearExtremalNumber (bFourHypergraph r hr) n = (r + 1) * n :=
    le_antisymm (linearExtremalNumber_bFourHypergraph_le hr n).1
      (by rw [← hHmul]; exact Nat.mul_le_mul_left r hlow)
  exact ⟨by rw [← hmul_eq, Nat.mul_div_right _ (by omega : 0 < r)], hmul_eq⟩

/-- Real-valued exact linear Turán number for `bFourHypergraph r hr` (`2 ≤ r`) when
`S(2, r, r ^ 2)` exists and `r ^ 2 ∣ n`:
`(linearExtremalNumber (bFourHypergraph r hr) n : ℝ) = ((r : ℝ) + 1) * n / r`. -/
theorem linearExtremalNumber_bFourHypergraph_real_eq_of_isBIBD {r n : ℕ} (hr : 2 ≤ r)
    (hdvd : r ^ 2 ∣ n) (hS : ∃ B : Finset (Finset (Fin (r ^ 2))), B.IsBIBD (r ^ 2) r 1) :
    (linearExtremalNumber (bFourHypergraph r hr) n : ℝ) = ((r : ℝ) + 1) * n / r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [eq_div_iff hrpos.ne', mul_comm (linearExtremalNumber (bFourHypergraph r hr) n : ℝ) (r : ℝ)]
  exact_mod_cast (linearExtremalNumber_bFourHypergraph_eq_of_isBIBD hr hdvd hS).2

/-- Unconditional linear Turán equality criterion for `bFourHypergraph r hr` (`2 ≤ r`) across all
`n : ℕ`: `r * linearExtremalNumber (bFourHypergraph r hr) n = (r + 1) * n` holds if and only if
`n = 0` or both `r ^ 2 ∣ n` and a Steiner `2`-design `S(2, r, r ^ 2)` exists. -/
theorem linearExtremalNumber_bFourHypergraph_eq_iff {r n : ℕ} (hr : 2 ≤ r) :
    r * linearExtremalNumber (bFourHypergraph r hr) n = (r + 1) * n ↔
      n = 0 ∨ (r ^ 2 ∣ n ∧ ∃ B : Finset (Finset (Fin (r ^ 2))), B.IsBIBD (r ^ 2) r 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hle := linearExtremalNumber_le_choose (bFourHypergraph r hr) 0
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < r)] at hle
    have h0 : linearExtremalNumber (bFourHypergraph r hr) 0 = 0 := Nat.eq_zero_of_le_zero hle
    simp [h0]
  · refine ⟨fun hEq ↦ Or.inr ?_, fun h ↦ ?_⟩
    · have hnot_empty : ¬ (bFourHypergraph r hr).Embeds (empty r (Fin n)) := by
        rw [embeds_bFourHypergraph_iff hr isLinear_empty]; simp
      rcases exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber hnot_empty with
        ⟨H, hlin, hfree, hcard⟩
      have hHmul : r * #H.edges = (r + 1) * Fintype.card (Fin n) := by
        simpa [Fintype.card_fin, hcard] using hEq
      rcases (isLinear_not_embeds_bFour_and_mul_card_edges_eq_iff hr H).mp
          ⟨hlin, hfree, hHmul⟩ with ⟨m, B, hB, hiso⟩
      rcases isIso_iff.mp hiso with ⟨φ⟩
      have hcard_n : n = m * r ^ 2 := by
        calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
          _ = Fintype.card (Σ _i : Fin m, Fin (r ^ 2)) := Fintype.card_congr φ.toEquiv
          _ = m * r ^ 2 := by
              rw [Fintype.card_sigma, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
                Fintype.card_fin]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, zero_mul] at hcard_n; omega
      exact ⟨⟨m, by rw [hcard_n, mul_comm]⟩, ⟨B ⟨0, hm_pos⟩, hB ⟨0, hm_pos⟩⟩⟩
    · rcases h with h0 | ⟨hdvd, hS⟩
      · omega
      · exact (linearExtremalNumber_bFourHypergraph_eq_of_isBIBD hr hdvd hS).2

/-- Assuming a Steiner `2`-design `S(2, r, r ^ 2)` exists (`2 ≤ r`), equality
`r * linearExtremalNumber (bFourHypergraph r hr) n = (r + 1) * n` holds if and only if
`r ^ 2 ∣ n` (for all `n : ℕ`, including `n = 0`). -/
theorem linearExtremalNumber_bFourHypergraph_eq_iff_dvd_of_exists_isBIBD {r n : ℕ}
    (hr : 2 ≤ r) (hS : ∃ B : Finset (Finset (Fin (r ^ 2))), B.IsBIBD (r ^ 2) r 1) :
    r * linearExtremalNumber (bFourHypergraph r hr) n = (r + 1) * n ↔ r ^ 2 ∣ n := by
  rw [linearExtremalNumber_bFourHypergraph_eq_iff hr]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ h0 ▸ dvd_zero (r ^ 2)) And.left, fun hdvd ↦ Or.inr ⟨hdvd, hS⟩⟩

/-- Concrete exact evaluation at `r = 3` and `n = 9 * q` using the affine plane `S(2, 3, 9)`
(`hesseBlocks_isBIBD`): `linearExtremalNumber (bFourHypergraph 3 _) (9 * q) = 12 * q`. -/
theorem linearExtremalNumber_bFourHypergraph_three_nine_mul (q : ℕ) :
    linearExtremalNumber (bFourHypergraph 3 (by decide)) (9 * q) = 12 * q := by
  have h := (linearExtremalNumber_bFourHypergraph_eq_of_isBIBD (r := 3) (n := 9 * q)
    (by decide) ⟨q, rfl⟩ ⟨hesseBlocks, hesseBlocks_isBIBD⟩).1
  omega

end FullExtremalCharacterization

end Papers.arxiv_2601_17325
