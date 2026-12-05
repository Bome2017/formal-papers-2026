module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia,
   "Ollivier--Ricci Idleness Functions and Edge-Connectivity of Hypergraphs"
   (arXiv metadata title: "Lin--Lu--Yau Curvature and Edge-Connectivity of Hypergraphs"),
   arXiv:2608.06029, https://arxiv.org/abs/2608.06029.
   Original paper copyright (c) 2026 Qing Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06029.EdgeCuts

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# A Combinatorial Inequality for Cut Hypergraphs

Combinatorial upper bounds on the minimum cross-side neighbor count `|S_{xy}^{\mathcal{H}}|` across
adjacent cross-part vertex pairs `(x, y) ∈ X × Y` in a finite isolated-free `r`-uniform linear
bipartite hypergraph (`3 ≤ r`) that is not a bipartite star.

## Main declarations

- `Papers.arxiv_2608_06029.exists_adj_graphCrossSideNeighbors_le`: finite non-star bipartite
  simple graph cross-neighbor upper bound `|S_{xy}^G| ≤ |E(G)| - |V(G)| / 2`.
- `Papers.arxiv_2608_06029.ncard_crossSideNeighbors_le_degree_add_sub_two_mul`,
  `Papers.arxiv_2608_06029.sum_degree_add_sub_two_le_size_sub_one`: pointwise cross-side neighbor
  degree bound and linear pairwise degree-excess sum bound along a hyperedge.
- `Papers.arxiv_2608_06029.exists_crossSideNeighbors_lt_of_isConnected`: connected case of the
  combinatorial cut-hypergraph inequality.
- `Papers.arxiv_2608_06029.IsBipartiteStarCenterLeft.ncard_right_eq_size_mul`,
  `Papers.arxiv_2608_06029.IsBipartiteStarCenterLeft.order_eq_one_add_size_mul`,
  `Papers.arxiv_2608_06029.IsBipartiteStarCenterLeft.ncard_crossSideNeighbors_eq`,
  `Papers.arxiv_2608_06029.IsBipartiteStarWRT.order_eq_one_add_size_mul`,
  `Papers.arxiv_2608_06029.IsBipartiteStarWRT.exists_crossSideNeighbors_eq`: exact order,
  leaf-part cardinality, and cross-side neighbor identities for uniform linear bipartite stars.
- `Papers.arxiv_2608_06029.size_mul_sub_one_sub_half_order_pos`: strict positivity
  `0 < m (r - 1) - n / 2` for nonempty isolated-free finite `r`-uniform hypergraphs (`3 ≤ r`).
- `Papers.arxiv_2608_06029.exists_crossSideNeighbors_lt`,
  `Papers.arxiv_2608_06029.nonempty_crossSideNeighbors_ncard_set`,
  `Papers.arxiv_2608_06029.sInf_crossSideNeighbors_mem`,
  `Papers.arxiv_2608_06029.sInf_crossSideNeighbors_lt`: full combinatorial inequality for cut
  hypergraphs in existential and minimum forms.

## Source correspondence

- `\label{sec:comb}` (`arXiv:2608.06029`): Section 4 combinatorial inequality for
  cut hypergraphs.
- `\label{thm:comb-main}`, `\label{eq:comb-main}`: `exists_crossSideNeighbors_lt`,
  `sInf_crossSideNeighbors_lt`, `exists_crossSideNeighbors_lt_of_isConnected`.
- `\label{eq:individual-upper-S}`: `ncard_crossSideNeighbors_le_degree_add_sub_two_mul`.
- `\label{eq:sum-degree-excess}`: `sum_degree_add_sub_two_le_size_sub_one`.
- `\label{eq:contradiction-lower-S}`, `\label{eq:connected-vertex-bound}`: Case 2 argument
  in `exists_crossSideNeighbors_lt_of_isConnected`.
- `\label{eq:component-positive}`: `size_mul_sub_one_sub_half_order_pos`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Finset Hypergraph

namespace Papers.arxiv_2608_06029

section BipartiteGraphBound

variable {W : Type*}

private lemma adj_mem_right_of_mem_left {G : SimpleGraph W} {X Y : Set W}
    (hdisj : Disjoint X Y)
    (hbip : ∀ u v, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (v ∈ X ∧ u ∈ Y))
    {x y : W} (hx : x ∈ X) (hxy : G.Adj x y) : y ∈ Y := by
  rcases hbip x y hxy with ⟨_, hy⟩ | ⟨_, hxY⟩
  · exact hy
  · exact False.elim (Set.disjoint_left.mp hdisj hx hxY)

private lemma adj_mem_left_of_mem_right {G : SimpleGraph W} {X Y : Set W}
    (hdisj : Disjoint X Y)
    (hbip : ∀ u v, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (v ∈ X ∧ u ∈ Y))
    {x y : W} (hy : y ∈ Y) (hxy : G.Adj x y) : x ∈ X := by
  rcases hbip x y hxy with ⟨hx, _⟩ | ⟨hyX, _⟩
  · exact hx
  · exact False.elim (Set.disjoint_left.mp hdisj hyX hy)

private lemma exists_disjoint_edges_of_bipartite_nonStar {G : SimpleGraph W} {X Y : Set W}
    (hdisj : Disjoint X Y) (hX : ¬ X.Subsingleton) (hY : ¬ Y.Subsingleton)
    (hbip : ∀ u v, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (v ∈ X ∧ u ∈ Y))
    (hne : ∀ w : W, ∃ z, G.Adj w z) :
    ∃ a₁ ∈ X, ∃ b₁ ∈ Y, ∃ a₂ ∈ X, ∃ b₂ ∈ Y,
      a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ G.Adj a₁ b₁ ∧ G.Adj a₂ b₂ := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Set.not_subsingleton_iff.mp hX
  obtain ⟨y₁, hxy₁⟩ := hne x₁
  have hy₁ : y₁ ∈ Y := adj_mem_right_of_mem_left hdisj hbip hx₁ hxy₁
  obtain ⟨y', hx₂y'⟩ := hne x₂
  have hy' : y' ∈ Y := adj_mem_right_of_mem_left hdisj hbip hx₂ hx₂y'
  by_cases hyy : y' ≠ y₁
  · exact ⟨x₁, hx₁, y₁, hy₁, x₂, hx₂, y', hy', hx12, hyy.symm, hxy₁, hx₂y'⟩
  · push Not at hyy
    subst hyy
    obtain ⟨yₐ, hyₐ, yᵦ, hyᵦ, hyab⟩ := Set.not_subsingleton_iff.mp hY
    obtain ⟨y₂, hy₂, hy21⟩ : ∃ y₂ ∈ Y, y₂ ≠ y' := by
      by_cases h1 : yₐ = y'
      · exact ⟨yᵦ, hyᵦ, fun h2 ↦ hyab (h1.trans h2.symm)⟩
      · exact ⟨yₐ, hyₐ, h1⟩
    obtain ⟨x', hy₂x'⟩ := hne y₂
    have hx'y₂ : G.Adj x' y₂ := hy₂x'.symm
    have hx' : x' ∈ X := adj_mem_left_of_mem_right hdisj hbip hy₂ hx'y₂
    by_cases hxx : x' ≠ x₁
    · exact ⟨x₁, hx₁, y', hy₁, x', hx', y₂, hy₂, hxx.symm, hy21.symm, hxy₁, hx'y₂⟩
    · push Not at hxx
      subst hxx
      exact ⟨x₂, hx₂, y', hy₁, x', hx₁, y₂, hy₂, hx12.symm, hy21.symm, hx₂y', hx'y₂⟩

/-- In a finite simple graph `G` without isolated vertices whose edges all cross between disjoint
non-subsingleton vertex sets `X` and `Y`, there exists an adjacent pair `x ∈ X`, `y ∈ Y` with
`(|S_{xy}^G| : ℝ) ≤ |E(G)| - |V(G)| / 2`. Note that `hbip` and `hdeg` automatically imply
`X ∪ Y = Set.univ`. -/
theorem exists_adj_graphCrossSideNeighbors_le [Fintype W] {G : SimpleGraph W} [G.LocallyFinite]
    {X Y : Set W} (hdisj : Disjoint X Y) (hX : ¬ X.Subsingleton) (hY : ¬ Y.Subsingleton)
    (hbip : ∀ u v, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (v ∈ X ∧ u ∈ Y))
    (hdeg : ∀ w : W, 0 < G.degree w) :
    ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y ∧
      ((graphCrossSideNeighbors G X Y x y).ncard : ℝ) ≤
        (Nat.card G.edgeSet : ℝ) - (Fintype.card W : ℝ) / 2 := by
  have hne : ∀ w : W, ∃ z, G.Adj w z := fun w ↦ by
    have hpos : 0 < Fintype.card (G.neighborSet w) := by
      rw [G.card_neighborSet_eq_degree]
      exact hdeg w
    obtain ⟨⟨z, hz⟩⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨z, (G.mem_neighborSet w z).mp hz⟩
  obtain ⟨a₁, ha₁, b₁, hb₁, a₂, ha₂, b₂, hb₂, ha12, hb12, hadj₁, hadj₂⟩ :=
    exists_disjoint_edges_of_bipartite_nonStar hdisj hX hY hbip hne
  have hXsub : ∀ x ∈ X, G.neighborSet x ⊆ Y := fun x hx z hz ↦
    adj_mem_right_of_mem_left hdisj hbip hx ((G.mem_neighborSet x z).mp hz)
  have hYsub : ∀ y ∈ Y, G.neighborSet y ⊆ X := fun y hy z hz ↦
    adj_mem_left_of_mem_right hdisj hbip hy ((G.mem_neighborSet y z).mp hz).symm
  have hc₁ : (graphCrossSideNeighbors G X Y a₁ b₁).ncard = G.degree a₁ + G.degree b₁ - 2 :=
    ncard_graphCrossSideNeighbors hdisj hadj₁ (hXsub a₁ ha₁) (hYsub b₁ hb₁)
  have hc₂ : (graphCrossSideNeighbors G X Y a₂ b₂).ncard = G.degree a₂ + G.degree b₂ - 2 :=
    ncard_graphCrossSideNeighbors hdisj hadj₂ (hXsub a₂ ha₂) (hYsub b₂ hb₂)
  classical
  have hab₁ : a₁ ≠ b₁ := fun h ↦ Set.disjoint_left.mp hdisj ha₁ (h ▸ hb₁)
  have hab₂ : a₁ ≠ b₂ := fun h ↦ Set.disjoint_left.mp hdisj ha₁ (h ▸ hb₂)
  have hba₁ : b₁ ≠ a₂ := fun h ↦ Set.disjoint_left.mp hdisj ha₂ (h ▸ hb₁)
  have ha₂b₂ : a₂ ≠ b₂ := fun h ↦ Set.disjoint_left.mp hdisj ha₂ (h ▸ hb₂)
  let S₄ : Finset W := {a₁, b₁, a₂, b₂}
  have hmem_b₁ : b₁ ∉ ({a₂, b₂} : Finset W) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hba₁, hb12⟩
  have hmem_a₁ : a₁ ∉ ({b₁, a₂, b₂} : Finset W) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab₁, ha12, hab₂⟩
  have hsum₄ : ∑ w ∈ S₄, (G.degree w - 1) =
      (G.degree a₁ - 1) + ((G.degree b₁ - 1) + ((G.degree a₂ - 1) + (G.degree b₂ - 1))) := by
    dsimp only [S₄]
    rw [Finset.sum_insert hmem_a₁, Finset.sum_insert hmem_b₁, Finset.sum_pair ha₂b₂]
  have hle_univ : ∑ w ∈ S₄, (G.degree w - 1) ≤ ∑ w : W, (G.degree w - 1) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ S₄)
  have hsum_deg : ∑ w : W, G.degree w = 2 * Nat.card G.edgeSet := by
    have h2 := G.sum_degrees_eq_twice_card_edges
    have h3 : G.edgeFinset.card = Nat.card G.edgeSet := by
      rw [← Set.ncard_coe_finset, G.coe_edgeFinset, Nat.card_coe_set_eq]
    rw [← h3, ← h2]
    exact Finset.sum_congr rfl fun w _ ↦ Subsingleton.elim (‹G.LocallyFinite› w) _ ▸ rfl
  have hsum_sub : (∑ w : W, (G.degree w - 1)) + Fintype.card W = ∑ w : W, G.degree w := by
    have hpt : ∀ w ∈ (Finset.univ : Finset W), (G.degree w - 1) + 1 = G.degree w := fun w _ ↦ by
      have hw := hdeg w
      omega
    have hones : ∑ _ : W, (1 : ℕ) = Fintype.card W := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    rw [← hones, ← Finset.sum_add_distrib, Finset.sum_congr rfl hpt]
  have hd_a₁ := hdeg a₁
  have hd_b₁ := hdeg b₁
  have hd_a₂ := hdeg a₂
  have hd_b₂ := hdeg b₂
  have hnat_bound :
      (graphCrossSideNeighbors G X Y a₁ b₁).ncard +
        (graphCrossSideNeighbors G X Y a₂ b₂).ncard + Fintype.card W ≤
      2 * Nat.card G.edgeSet := by
    omega
  have hreal_bound :
      ((graphCrossSideNeighbors G X Y a₁ b₁).ncard : ℝ) +
        ((graphCrossSideNeighbors G X Y a₂ b₂).ncard : ℝ) + (Fintype.card W : ℝ) ≤
      2 * (Nat.card G.edgeSet : ℝ) := by
    exact_mod_cast hnat_bound
  rcases le_total
      ((graphCrossSideNeighbors G X Y a₁ b₁).ncard : ℝ)
      ((graphCrossSideNeighbors G X Y a₂ b₂).ncard : ℝ) with h12 | h21
  · exact ⟨a₁, ha₁, b₁, hb₁, hadj₁, by linarith⟩
  · exact ⟨a₂, ha₂, b₂, hb₂, hadj₂, by linarith⟩

end BipartiteGraphBound

section ConnectedCase

variable {V : Type*}

private lemma ncard_inter_add_ncard_inter_eq {H : Hypergraph V} {r : ℕ} {X Y : Set V}
    (hu : H.IsUniform r) (hbip : IsBipartiteWRT H X Y) {e : Set V} (he : e ∈ E(H)) :
    (e ∩ X).ncard + (e ∩ Y).ncard = r := by
  have he_fin : e.Finite := hu.finite_of_mem he
  have hunion : (e ∩ X) ∪ (e ∩ Y) = e := by
    rw [← Set.inter_union_distrib_left, hbip.2.2.2.1,
      Set.inter_eq_self_of_subset_left (H.subset_vertexSet_of_mem_edgeSet he)]
  have hdisj : Disjoint (e ∩ X) (e ∩ Y) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ Set.disjoint_left.mp hbip.2.2.1 h₁.2 h₂.2
  rw [← Set.ncard_union_eq hdisj (he_fin.inter_of_left X) (he_fin.inter_of_left Y),
    hunion, hu.ncard_eq he]

private lemma card_crossNeighborGraph_edgeSet_of_min_eq_one {H : Hypergraph V} {r : ℕ}
    {X Y : Set V} (hV : V(H).Finite) (hu : H.IsUniform r) (hlin : H.IsLinear)
    (hbip : IsBipartiteWRT H X Y)
    (hmin : ∀ e ∈ E(H), min (e ∩ X).ncard (e ∩ Y).ncard = 1) :
    Nat.card (crossNeighborGraph H X Y).edgeSet = H.size * (r - 1) := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have _ : Finite V(H) := hV.to_subtype
  have _ : Finite E(H) := hE.to_subtype
  have hdisj : Disjoint X Y := hbip.2.2.1
  let G := crossNeighborGraph H X Y
  let CrossInc := Σ e : E(H), {x : V(H) // x.1 ∈ e.1 ∩ X} × {y : V(H) // y.1 ∈ e.1 ∩ Y}
  let f : CrossInc → G.edgeSet := fun p ↦
    ⟨s(p.2.1.1, p.2.2.1), by
      change G.Adj p.2.1.1 p.2.2.1
      rw [crossNeighborGraph_adj]
      have hx := p.2.1.2
      have hy := p.2.2.2
      have hne : p.2.1.1.1 ≠ p.2.2.1.1 :=
        fun h ↦ Set.disjoint_left.mp hdisj hx.2 (h ▸ hy.2)
      exact ⟨Or.inl ⟨hx.2, hy.2⟩, hne, p.1.1, p.1.2, hx.1, hy.1⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun p₁ p₂ heq ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · rcases p₁ with ⟨e₁, u₁, v₁⟩
      rcases p₂ with ⟨e₂, u₂, v₂⟩
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨hu_eq, hv_eq⟩ | ⟨huv_eq, _⟩
      · have hne : u₁.1.1 ≠ v₁.1.1 :=
          fun h ↦ Set.disjoint_left.mp hdisj u₁.2.2 (h ▸ v₁.2.2)
        have he_eq : e₁ = e₂ := by
          apply Subtype.ext
          by_contra hef
          exact hne (hlin.inter_subsingleton e₁.2 e₂.2 hef
            ⟨u₁.2.1, hu_eq ▸ u₂.2.1⟩ ⟨v₁.2.1, hv_eq ▸ v₂.2.1⟩)
        subst he_eq
        have hu' : u₁ = u₂ := Subtype.ext hu_eq
        have hv' : v₁ = v₂ := Subtype.ext hv_eq
        subst hu' hv'
        rfl
      · exact False.elim
          (Set.disjoint_left.mp hdisj u₁.2.2 ((congrArg Subtype.val huv_eq) ▸ v₂.2.2))
    · rcases q with ⟨a, b⟩
      change G.Adj a b at hq
      obtain ⟨hside, _, e, he, hae, hbe⟩ := crossNeighborGraph_adj.mp hq
      rcases hside with ⟨haX, hbY⟩ | ⟨hbX, haY⟩
      · exact ⟨⟨⟨e, he⟩, ⟨a, hae, haX⟩, ⟨b, hbe, hbY⟩⟩, rfl⟩
      · exact ⟨⟨⟨e, he⟩, ⟨b, hbe, hbX⟩, ⟨a, hae, haY⟩⟩, Subtype.ext Sym2.eq_swap⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij)]
  have _ : Fintype E(H) := Fintype.ofFinite E(H)
  rw [Nat.card_sigma]
  have hfiber : ∀ e : E(H),
      Nat.card ({x : V(H) // x.1 ∈ e.1 ∩ X} × {y : V(H) // y.1 ∈ e.1 ∩ Y}) = r - 1 :=
    fun e ↦ by
      rw [Nat.card_prod]
      have eqX : {x : V(H) // x.1 ∈ e.1 ∩ X} ≃ (e.1 ∩ X : Set V) :=
        ⟨fun x ↦ ⟨x.1.1, x.2⟩,
          fun x ↦ ⟨⟨x.1, H.mem_vertexSet_of_mem_edgeSet e.2 x.2.1⟩, x.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      have eqY : {y : V(H) // y.1 ∈ e.1 ∩ Y} ≃ (e.1 ∩ Y : Set V) :=
        ⟨fun y ↦ ⟨y.1.1, y.2⟩,
          fun y ↦ ⟨⟨y.1, H.mem_vertexSet_of_mem_edgeSet e.2 y.2.1⟩, y.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr eqX, Nat.card_congr eqY, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      have hadd := ncard_inter_add_ncard_inter_eq hu hbip e.2
      have hm := hmin e.1 e.2
      rcases le_total (e.1 ∩ X).ncard (e.1 ∩ Y).ncard with hle | hle
      · rw [min_eq_left hle] at hm
        rw [hm, one_mul]
        omega
      · rw [min_eq_right hle] at hm
        rw [hm, mul_one]
        omega
  simp only [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, smul_eq_mul,
    Hypergraph.size_def, Nat.card_coe_set_eq]

private lemma exists_crossSideNeighbors_lt_case_one {H : Hypergraph V} {r : ℕ} {X Y : Set V}
    [H.HasNoIsolated] (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 3 ≤ r)
    (hlin : H.IsLinear) (hbip : IsBipartiteWRT H X Y)
    (hnstar : ¬ IsBipartiteStarWRT H X Y)
    (hmin : ∀ e ∈ E(H), min (e ∩ X).ncard (e ∩ Y).ncard = 1) :
    ∃ x ∈ X, ∃ y ∈ Y, HAdj H x y ∧
      ((crossSideNeighbors H X Y x y).ncard : ℝ) <
        ((H.size : ℝ) + 1) * ((r : ℝ) - 1) - (H.order : ℝ) / 2 - 1 := by
  let _ : Fintype V(H) := hV.fintype
  have hLF : IsLocallyFinite H := isLocallyFinite_of_finite_vertexSet hV
  have hFL : IsFiniteLoopless H := isFiniteLoopless_of_isUniform hu (by omega)
  let G := crossNeighborGraph H X Y
  let _ : G.LocallyFinite := crossNeighborGraphLocallyFinite hLF hFL X Y
  let X' : Set V(H) := {u | u.1 ∈ X}
  let Y' : Set V(H) := {v | v.1 ∈ Y}
  have hdisj : Disjoint X Y := hbip.2.2.1
  have hdisj' : Disjoint X' Y' :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ Set.disjoint_left.mp hdisj h₁ h₂
  have hXV : X ⊆ V(H) := hbip.2.2.2.1 ▸ Set.subset_union_left
  have hYV : Y ⊆ V(H) := hbip.2.2.2.1 ▸ Set.subset_union_right
  have hX' : ¬ X'.Subsingleton := fun hsub ↦ hnstar ⟨hbip, Or.inl fun a ha b hb ↦
    congrArg Subtype.val (hsub (show (⟨a, hXV ha⟩ : V(H)) ∈ X' from ha)
      (show (⟨b, hXV hb⟩ : V(H)) ∈ X' from hb))⟩
  have hY' : ¬ Y'.Subsingleton := fun hsub ↦ hnstar ⟨hbip, Or.inr fun a ha b hb ↦
    congrArg Subtype.val (hsub (show (⟨a, hYV ha⟩ : V(H)) ∈ Y' from ha)
      (show (⟨b, hYV hb⟩ : V(H)) ∈ Y' from hb))⟩
  have hGbip : ∀ u v : V(H), G.Adj u v → (u ∈ X' ∧ v ∈ Y') ∨ (v ∈ X' ∧ u ∈ Y') :=
    fun _ _ huv ↦ (crossNeighborGraph_adj.mp huv).1
  have hGdeg : ∀ w : V(H), 0 < G.degree w := fun w ↦ by
    obtain ⟨e, he, hwe⟩ := Hypergraph.HasNoIsolated.exists_mem_edgeSet w.2
    have hwXY : w.1 ∈ X ∪ Y := hbip.2.2.2.1.symm ▸ w.2
    have hex : ∃ z : V(H), G.Adj w z := by
      rcases hwXY with hwX | hwY
      · obtain ⟨z, hze, hzY⟩ := (hbip.2.2.2.2 e he).2
        have hne : w.1 ≠ z := fun h ↦ Set.disjoint_left.mp hdisj hwX (h ▸ hzY)
        exact ⟨⟨z, H.mem_vertexSet_of_mem_edgeSet he hze⟩,
          crossNeighborGraph_adj.mpr ⟨Or.inl ⟨hwX, hzY⟩, hne, e, he, hwe, hze⟩⟩
      · obtain ⟨z, hze, hzX⟩ := (hbip.2.2.2.2 e he).1
        have hne : w.1 ≠ z := fun h ↦ Set.disjoint_left.mp hdisj (h ▸ hzX) hwY
        exact ⟨⟨z, H.mem_vertexSet_of_mem_edgeSet he hze⟩,
          crossNeighborGraph_adj.mpr ⟨Or.inr ⟨hzX, hwY⟩, hne, e, he, hwe, hze⟩⟩
    obtain ⟨z, hwz⟩ := hex
    rw [← G.card_neighborSet_eq_degree, Fintype.card_pos_iff]
    exact ⟨⟨z, (G.mem_neighborSet w z).mpr hwz⟩⟩
  obtain ⟨x, hx, y, hy, hxy, hle⟩ :=
    exists_adj_graphCrossSideNeighbors_le hdisj' hX' hY' hGbip hGdeg
  have hS_eq : (graphCrossSideNeighbors G X' Y' x y).ncard =
      (crossSideNeighbors H X Y x.1 y.1).ncard :=
    ncard_graphCrossSideNeighbors_crossNeighborGraph_eq hx hy
  have hedge : Nat.card G.edgeSet = H.size * (r - 1) :=
    card_crossNeighborGraph_edgeSet_of_min_eq_one hV hu hlin hbip hmin
  have hcardW : Fintype.card V(H) = H.order := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, Hypergraph.order_def]
  rw [hS_eq, hedge, hcardW, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hle
  have hr_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  refine ⟨x.1, hx, y.1, hy, (crossNeighborGraph_adj.mp hxy).2, ?_⟩
  linarith

private lemma ncard_biUnion_incEdges_sdiff_le {H : Hypergraph V} {r : ℕ}
    (hLF : IsLocallyFinite H) (hu : H.IsUniform r) {e : Set V} (he : e ∈ E(H))
    {x : V} (hxe : x ∈ e) :
    (⋃ f ∈ H.incEdges x \ {e}, f \ {x}).ncard ≤ (H.degree x - 1) * (r - 1) ∧
      (⋃ f ∈ H.incEdges x \ {e}, f \ {x}).Finite := by
  classical
  have hinc_fin : (H.incEdges x).Finite := hLF.finite_incEdges x
  have hsdiff_fin : (H.incEdges x \ {e}).Finite := hinc_fin.sdiff
  have hunion_fin : (⋃ f ∈ H.incEdges x \ {e}, f \ {x}).Finite :=
    hsdiff_fin.biUnion fun f hf ↦ (hu.finite_of_mem hf.1.1).sdiff
  refine ⟨?_, hunion_fin⟩
  let F₀ : Finset (Set V) := hsdiff_fin.toFinset
  let part : Set V → Finset V := fun f ↦
    if hf : f ∈ E(H) then ((hu.finite_of_mem hf).sdiff (t := {x})).toFinset else ∅
  have htoF : hunion_fin.toFinset = F₀.biUnion part := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion, F₀]
    constructor
    · rintro ⟨f, hf, hzf⟩
      exact ⟨f, hf, by simp [part, dite_eq_left hf.1.1, hzf.1, hzf.2]⟩
    · rintro ⟨f, hf, hzf⟩
      have hzf' : z ∈ f \ {x} := by simpa [part, dite_eq_left hf.1.1] using hzf
      exact ⟨f, hf, hzf'⟩
  have hpart_card : ∀ f ∈ F₀, (part f).card = r - 1 := fun f hfF ↦ by
    have hf := (Set.Finite.mem_toFinset hsdiff_fin).mp hfF
    have hfd : (f \ {x}).Finite := (hu.finite_of_mem hf.1.1).sdiff
    have hc : (part f).card = (f \ {x}).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hfd]
      simp [part, dite_eq_left hf.1.1]
    rw [hc, Set.ncard_sdiff_singleton_of_mem hf.1.2, hu.ncard_eq hf.1.1]
  have hF₀_card : F₀.card = H.degree x - 1 := by
    have hx_mem : e ∈ H.incEdges x := ⟨he, hxe⟩
    rw [← Set.ncard_eq_toFinset_card _ hsdiff_fin, Set.ncard_sdiff_singleton_of_mem hx_mem,
      Hypergraph.degree_def]
  calc
    (⋃ f ∈ H.incEdges x \ {e}, f \ {x}).ncard
      = hunion_fin.toFinset.card := Set.ncard_eq_toFinset_card _ hunion_fin
    _ = (F₀.biUnion part).card := by rw [htoF]
    _ ≤ ∑ f ∈ F₀, (part f).card := Finset.card_biUnion_le
    _ = ∑ _ ∈ F₀, (r - 1) := Finset.sum_congr rfl hpart_card
    _ = (H.degree x - 1) * (r - 1) := by rw [Finset.sum_const, smul_eq_mul, hF₀_card]

/-- In a locally finite `r`-uniform hypergraph with disjoint vertex sets `X` and `Y`, if
`e ∈ E(H)`, `x ∈ e ∩ X`, and `y ∈ e ∩ Y`, then
`|S_{xy}^{\mathcal{H}}| ≤ (d_x^{\mathcal{H}} + d_y^{\mathcal{H}} - 2) (r - 1) + (r - 2)`. -/
theorem ncard_crossSideNeighbors_le_degree_add_sub_two_mul {H : Hypergraph V} {r : ℕ}
    {X Y e : Set V} {x y : V} (hLF : IsLocallyFinite H) (hu : H.IsUniform r)
    (hdisj : Disjoint X Y) (he : e ∈ E(H)) (hx : x ∈ e ∩ X) (hy : y ∈ e ∩ Y) :
    (crossSideNeighbors H X Y x y).ncard ≤
      (H.degree x + H.degree y - 2) * (r - 1) + (r - 2) := by
  have hxy_ne : x ≠ y := fun h ↦ Set.disjoint_left.mp hdisj hx.2 (h ▸ hy.2)
  obtain ⟨hA₁_le, hA₁_fin⟩ := ncard_biUnion_incEdges_sdiff_le hLF hu he hx.1
  obtain ⟨hA₂_le, hA₂_fin⟩ := ncard_biUnion_incEdges_sdiff_le hLF hu he hy.1
  set A₀ : Set V := (e \ {x}) \ {y}
  set A₁ : Set V := ⋃ f ∈ H.incEdges x \ {e}, f \ {x}
  set A₂ : Set V := ⋃ f ∈ H.incEdges y \ {e}, f \ {y}
  have hA₀_fin : A₀.Finite := ((hu.finite_of_mem he).sdiff).sdiff
  have hA₀_card : A₀.ncard = r - 2 := by
    have hy_sdiff : y ∈ e \ {x} := ⟨hy.1, hxy_ne.symm⟩
    rw [Set.ncard_sdiff_singleton_of_mem hy_sdiff, Set.ncard_sdiff_singleton_of_mem hx.1,
      hu.ncard_eq he]
    omega
  have hsub : crossSideNeighbors H X Y x y ⊆ A₀ ∪ (A₁ ∪ A₂) := by
    intro z hz
    rcases mem_crossSideNeighbors_iff.mp hz with ⟨⟨_, f, hfE, hxf, hzf⟩, hzY, hzy⟩ |
        ⟨⟨_, f, hfE, hyf, hzf⟩, hzX, hzx⟩
    · by_cases hfe : f = e
      · subst hfe
        have hzx : z ≠ x := fun h ↦ Set.disjoint_left.mp hdisj hx.2 (h ▸ hzY)
        exact Or.inl ⟨⟨hzf, hzx⟩, hzy⟩
      · exact Or.inr (Or.inl (Set.mem_biUnion ⟨⟨hfE, hxf⟩, hfe⟩ ⟨hzf,
          fun h ↦ Set.disjoint_left.mp hdisj hx.2 (h ▸ hzY)⟩))
    · by_cases hfe : f = e
      · subst hfe
        have hzy : z ≠ y := fun h ↦ Set.disjoint_left.mp hdisj (h ▸ hzX) hy.2
        exact Or.inl ⟨⟨hzf, hzx⟩, hzy⟩
      · exact Or.inr (Or.inr (Set.mem_biUnion ⟨⟨hfE, hyf⟩, hfe⟩ ⟨hzf,
          fun h ↦ Set.disjoint_left.mp hdisj (h ▸ hzX) hy.2⟩))
  have hd_x : 1 ≤ H.degree x := by
    rw [Hypergraph.degree_def]
    exact (Set.ncard_pos (hLF.finite_incEdges x)).mpr ⟨e, he, hx.1⟩
  have hd_y : 1 ≤ H.degree y := by
    rw [Hypergraph.degree_def]
    exact (Set.ncard_pos (hLF.finite_incEdges y)).mpr ⟨e, he, hy.1⟩
  have h1 := Set.ncard_le_ncard hsub (hA₀_fin.union (hA₁_fin.union hA₂_fin))
  have h2 := Set.ncard_union_le A₀ (A₁ ∪ A₂)
  have h3 := Set.ncard_union_le A₁ A₂
  have hcombine : (H.degree x - 1) * (r - 1) + (H.degree y - 1) * (r - 1) =
      (H.degree x + H.degree y - 2) * (r - 1) := by
    rw [← add_mul]
    congr 1
    omega
  omega

/-- In a finite linear hypergraph with disjoint vertex sets `X` and `Y`, for any hyperedge
`e ∈ E(H)` and injective families `u, v : Fin p → V` into `e ∩ X` and `e ∩ Y`,
`∑ i : Fin p, (H.degree (u i) + H.degree (v i) - 2) ≤ H.size - 1`. -/
theorem sum_degree_add_sub_two_le_size_sub_one {H : Hypergraph V} {p : ℕ} {X Y e : Set V}
    {u v : Fin p → V} (hV : V(H).Finite) (hlin : H.IsLinear) (hdisj : Disjoint X Y)
    (he : e ∈ E(H)) (hu_inj : Function.Injective u) (hv_inj : Function.Injective v)
    (hu_mem : ∀ i, u i ∈ e ∩ X) (hv_mem : ∀ i, v i ∈ e ∩ Y) :
    ∑ i : Fin p, (H.degree (u i) + H.degree (v i) - 2) ≤ H.size - 1 := by
  classical
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  let E' : Finset (Set V) := (hE.sdiff (t := {e})).toFinset
  have hE'_card : E'.card = H.size - 1 := by
    rw [← Set.ncard_eq_toFinset_card _ hE.sdiff, Set.ncard_sdiff_singleton_of_mem he,
      Hypergraph.size_def]
  let w : Fin p ⊕ Fin p → V := Sum.elim u v
  have hw_e : ∀ s : Fin p ⊕ Fin p, w s ∈ e := by
    rintro (i | i)
    · exact (hu_mem i).1
    · exact (hv_mem i).1
  have hw_inj : Function.Injective w := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hu_inj h)
    · dsimp only [w, Sum.elim_inl, Sum.elim_inr] at h
      exact False.elim (Set.disjoint_left.mp hdisj (hu_mem i).2 (h ▸ (hv_mem j).2))
    · dsimp only [w, Sum.elim_inl, Sum.elim_inr] at h
      exact False.elim (Set.disjoint_left.mp hdisj (h ▸ (hu_mem j).2) (hv_mem i).2)
    · exact congrArg Sum.inr (hv_inj h)
  let F : Fin p ⊕ Fin p → Finset (Set V) := fun s ↦ E'.filter (fun f ↦ w s ∈ f)
  have hF_card : ∀ z : V, z ∈ e → (E'.filter (fun f ↦ z ∈ f)).card = H.degree z - 1 :=
    fun z hze ↦ by
      have hinc_fin : (H.incEdges z).Finite := H.finite_incEdges hV z
      have hsdiff_fin : (H.incEdges z \ {e}).Finite := hinc_fin.sdiff
      have hfeq : E'.filter (fun f ↦ z ∈ f) = hsdiff_fin.toFinset := by
        ext f
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_sdiff,
          Set.mem_singleton_iff, Hypergraph.mem_incEdges_iff, E']
        tauto
      have hz_mem : e ∈ H.incEdges z := ⟨he, hze⟩
      rw [hfeq, ← Set.ncard_eq_toFinset_card _ hsdiff_fin,
        Set.ncard_sdiff_singleton_of_mem hz_mem, Hypergraph.degree_def]
  have hdeg_pos : ∀ z : V, z ∈ e → 1 ≤ H.degree z := fun z hze ↦ by
    rw [Hypergraph.degree_def]
    exact (Set.ncard_pos (H.finite_incEdges hV z)).mpr ⟨e, he, hze⟩
  have hterm : ∀ i : Fin p,
      H.degree (u i) + H.degree (v i) - 2 = (F (Sum.inl i)).card + (F (Sum.inr i)).card :=
    fun i ↦ by
      have h₁ : (F (Sum.inl i)).card = H.degree (u i) - 1 :=
        hF_card (w (Sum.inl i)) (hw_e (Sum.inl i))
      have h₂ : (F (Sum.inr i)).card = H.degree (v i) - 1 :=
        hF_card (w (Sum.inr i)) (hw_e (Sum.inr i))
      have hd₁ := hdeg_pos (u i) (hu_mem i).1
      have hd₂ := hdeg_pos (v i) (hv_mem i).1
      omega
  have hdisjF : ((Finset.univ : Finset (Fin p ⊕ Fin p)) : Set (Fin p ⊕ Fin p)).PairwiseDisjoint
      F := fun s₁ _ s₂ _ hs12 ↦ Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ by
    obtain ⟨hfE', hw₁⟩ := Finset.mem_filter.mp hf₁
    obtain ⟨_, hw₂⟩ := Finset.mem_filter.mp hf₂
    obtain ⟨hfE, hfe⟩ := (Set.Finite.mem_toFinset _).mp hfE'
    exact hs12 (hw_inj (hlin.inter_subsingleton hfE he hfe ⟨hw₁, hw_e s₁⟩ ⟨hw₂, hw_e s₂⟩))
  have hsubE' : Finset.univ.biUnion F ⊆ E' := fun f hf ↦ by
    obtain ⟨s, _, hfs⟩ := Finset.mem_biUnion.mp hf
    exact (Finset.mem_filter.mp hfs).1
  calc
    ∑ i : Fin p, (H.degree (u i) + H.degree (v i) - 2)
      = ∑ i : Fin p, ((F (Sum.inl i)).card + (F (Sum.inr i)).card) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∑ s : Fin p ⊕ Fin p, (F s).card := by
        rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    _ = (Finset.univ.biUnion F).card := (Finset.card_biUnion hdisjF).symm
    _ ≤ E'.card := Finset.card_le_card hsubE'
    _ = H.size - 1 := hE'_card

private lemma exists_crossSideNeighbors_lt_of_two_le_le {H : Hypergraph V} {r : ℕ}
    {X Y e : Set V} (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 3 ≤ r)
    (hlin : H.IsLinear) (hc : H.IsConnected) (hbip : IsBipartiteWRT H X Y)
    (he : e ∈ E(H)) (hp2 : 2 ≤ (e ∩ X).ncard) (hpq : (e ∩ X).ncard ≤ (e ∩ Y).ncard) :
    ∃ x ∈ X, ∃ y ∈ Y, HAdj H x y ∧
      ((crossSideNeighbors H X Y x y).ncard : ℝ) <
        ((H.size : ℝ) + 1) * ((r : ℝ) - 1) - (H.order : ℝ) / 2 - 1 := by
  let p := (e ∩ X).ncard
  let q := (e ∩ Y).ncard
  have hLF : IsLocallyFinite H := isLocallyFinite_of_finite_vertexSet hV
  have hdisj : Disjoint X Y := hbip.2.2.1
  have heX_fin : (e ∩ X).Finite := (hu.finite_of_mem he).inter_of_left X
  have heY_fin : (e ∩ Y).Finite := (hu.finite_of_mem he).inter_of_left Y
  have _ : Fintype (e ∩ X : Set V) := heX_fin.fintype
  have _ : Fintype (e ∩ Y : Set V) := heY_fin.fintype
  have hcardX : Fintype.card (e ∩ X : Set V) = p := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  have hcardY : Fintype.card (e ∩ Y : Set V) = q := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  let eu : Fin p ≃ (e ∩ X : Set V) := (Fintype.equivFinOfCardEq hcardX).symm
  let ev : Fin q ≃ (e ∩ Y : Set V) := (Fintype.equivFinOfCardEq hcardY).symm
  let u : Fin p → V := fun i ↦ (eu i).1
  let v : Fin p → V := fun i ↦ (ev (Fin.castLE hpq i)).1
  have hu_inj : Function.Injective u := Subtype.val_injective.comp eu.injective
  have hv_inj : Function.Injective v :=
    Subtype.val_injective.comp (ev.injective.comp (Fin.castLE_injective hpq))
  have hu_mem : ∀ i, u i ∈ e ∩ X := fun i ↦ (eu i).2
  have hv_mem : ∀ i, v i ∈ e ∩ Y := fun i ↦ (ev (Fin.castLE hpq i)).2
  have hadj : ∀ i, HAdj H (u i) (v i) := fun i ↦
    ⟨fun h ↦ Set.disjoint_left.mp hdisj (hu_mem i).2 (h ▸ (hv_mem i).2),
      e, he, (hu_mem i).1, (hv_mem i).1⟩
  by_contra! hge
  have hsum_low : (p : ℝ) * (((H.size : ℝ) + 1) * ((r : ℝ) - 1) - (H.order : ℝ) / 2 - 1) ≤
      ∑ i : Fin p, ((crossSideNeighbors H X Y (u i) (v i)).ncard : ℝ) := by
    have hpt : ∀ i ∈ (Finset.univ : Finset (Fin p)),
        ((H.size : ℝ) + 1) * ((r : ℝ) - 1) - (H.order : ℝ) / 2 - 1 ≤
          ((crossSideNeighbors H X Y (u i) (v i)).ncard : ℝ) :=
      fun i _ ↦ hge (u i) (hu_mem i).2 (v i) (hv_mem i).2 (hadj i)
    calc
      (p : ℝ) * (((H.size : ℝ) + 1) * ((r : ℝ) - 1) - (H.order : ℝ) / 2 - 1)
        = ∑ _ : Fin p, (((H.size : ℝ) + 1) * ((r : ℝ) - 1) - (H.order : ℝ) / 2 - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin p, ((crossSideNeighbors H X Y (u i) (v i)).ncard : ℝ) :=
          Finset.sum_le_sum hpt
  have hsum_up_nat : ∑ i : Fin p, (crossSideNeighbors H X Y (u i) (v i)).ncard ≤
      (H.size - 1) * (r - 1) + p * (r - 2) := by
    have h1 : ∑ i : Fin p, (crossSideNeighbors H X Y (u i) (v i)).ncard ≤
        ∑ i : Fin p, ((H.degree (u i) + H.degree (v i) - 2) * (r - 1) + (r - 2)) :=
      Finset.sum_le_sum fun i _ ↦
        ncard_crossSideNeighbors_le_degree_add_sub_two_mul hLF hu hdisj he (hu_mem i) (hv_mem i)
    have h2 : ∑ i : Fin p, ((H.degree (u i) + H.degree (v i) - 2) * (r - 1) + (r - 2)) =
        (∑ i : Fin p, (H.degree (u i) + H.degree (v i) - 2)) * (r - 1) + p * (r - 2) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have h3 : (∑ i : Fin p, (H.degree (u i) + H.degree (v i) - 2)) * (r - 1) ≤
        (H.size - 1) * (r - 1) :=
      Nat.mul_le_mul_right (r - 1)
        (sum_degree_add_sub_two_le_size_sub_one hV hlin hdisj he hu_inj hv_inj hu_mem hv_mem)
    omega
  have hm1 : 1 ≤ H.size := by
    rw [Hypergraph.size_def]
    exact (Set.ncard_pos (H.finite_edgeSet_of_finite_vertexSet hV)).mpr ⟨e, he⟩
  have hsum_up : ∑ i : Fin p, ((crossSideNeighbors H X Y (u i) (v i)).ncard : ℝ) ≤
      ((H.size : ℝ) - 1) * ((r : ℝ) - 1) + (p : ℝ) * ((r : ℝ) - 2) := by
    have hcast : ((∑ i : Fin p, (crossSideNeighbors H X Y (u i) (v i)).ncard : ℕ) : ℝ) ≤
        (((H.size - 1) * (r - 1) + p * (r - 2) : ℕ) : ℝ) := by exact_mod_cast hsum_up_nat
    rw [Nat.cast_sum] at hcast
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm1,
      Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ r)] at hcast
    simpa using hcast
  have horder_nat : H.order ≤ H.size * (r - 1) + 1 :=
    order_le_size_mul_sub_one_add_one hV hu (by omega : 1 ≤ r) hc
  have horder : (H.order : ℝ) ≤ (H.size : ℝ) * ((r : ℝ) - 1) + 1 := by
    have hc' : (H.order : ℝ) ≤ ((H.size * (r - 1) + 1 : ℕ) : ℝ) := by exact_mod_cast horder_nat
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hc'
    exact hc'
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hm_real : (1 : ℝ) ≤ (H.size : ℝ) := by exact_mod_cast hm1
  have hr_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hM2 : (2 : ℝ) ≤ (H.size : ℝ) * ((r : ℝ) - 1) := by nlinarith
  have hprod1 : (H.size : ℝ) * ((r : ℝ) - 1) - 1 ≤
      (p : ℝ) * (((H.size : ℝ) * ((r : ℝ) - 1) - 1) / 2) := by
    have := mul_le_mul_of_nonneg_right hp_real
      (show (0 : ℝ) ≤ ((H.size : ℝ) * ((r : ℝ) - 1) - 1) / 2 by linarith)
    linarith
  have hprod2 : (p : ℝ) * (((H.size : ℝ) * ((r : ℝ) - 1) - 1) / 2) ≤
      (p : ℝ) * ((H.size : ℝ) * ((r : ℝ) - 1) - (H.order : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hcancel : (p : ℝ) * (((H.size : ℝ) + 1) * ((r : ℝ) - 1) - (H.order : ℝ) / 2 - 1) =
      (p : ℝ) * ((H.size : ℝ) * ((r : ℝ) - 1) - (H.order : ℝ) / 2) +
        (p : ℝ) * ((r : ℝ) - 2) := by ring
  have hsub_mul : ((H.size : ℝ) - 1) * ((r : ℝ) - 1) =
      (H.size : ℝ) * ((r : ℝ) - 1) - ((r : ℝ) - 1) := by ring
  linarith

private lemma exists_crossSideNeighbors_lt_case_two {H : Hypergraph V} {r : ℕ} {X Y : Set V}
    (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 3 ≤ r) (hlin : H.IsLinear)
    (hc : H.IsConnected) (hbip : IsBipartiteWRT H X Y)
    (hex : ∃ e ∈ E(H), 2 ≤ min (e ∩ X).ncard (e ∩ Y).ncard) :
    ∃ x ∈ X, ∃ y ∈ Y, HAdj H x y ∧
      ((crossSideNeighbors H X Y x y).ncard : ℝ) <
        ((H.size : ℝ) + 1) * ((r : ℝ) - 1) - (H.order : ℝ) / 2 - 1 := by
  obtain ⟨e, he, h2⟩ := hex
  rcases le_total (e ∩ X).ncard (e ∩ Y).ncard with hpq | hqp
  · rw [min_eq_left hpq] at h2
    exact exists_crossSideNeighbors_lt_of_two_le_le hV hu hr hlin hc hbip he h2 hpq
  · rw [min_eq_right hqp] at h2
    obtain ⟨y, hy, x, hx, hyx, hlt⟩ :=
      exists_crossSideNeighbors_lt_of_two_le_le hV hu hr hlin hc hbip.symm he h2 hqp
    rw [← crossSideNeighbors_symm H X Y x y] at hlt
    exact ⟨x, hx, y, hy, hyx.symm, hlt⟩

/-- **Connected case of the combinatorial inequality for cut hypergraphs.** For a finite connected
`r`-uniform linear hypergraph `H` (`3 ≤ r`) without isolated vertices that is bipartite with
respect to `(X, Y)` and not a bipartite star, there exist `x ∈ X` and `y ∈ Y` with `HAdj H x y`
and `|S_{xy}^{\mathcal{H}}| < (|E(H)| + 1)(r - 1) - |V(H)| / 2 - 1`. -/
theorem exists_crossSideNeighbors_lt_of_isConnected {H : Hypergraph V} {r : ℕ} {X Y : Set V}
    [H.HasNoIsolated] (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 3 ≤ r)
    (hlin : H.IsLinear) (hc : H.IsConnected) (hbip : IsBipartiteWRT H X Y)
    (hnstar : ¬ IsBipartiteStarWRT H X Y) :
    ∃ x ∈ X, ∃ y ∈ Y, HAdj H x y ∧
      ((crossSideNeighbors H X Y x y).ncard : ℝ) <
        ((H.size : ℝ) + 1) * ((r : ℝ) - 1) - (H.order : ℝ) / 2 - 1 := by
  by_cases hcase : ∀ e ∈ E(H), min (e ∩ X).ncard (e ∩ Y).ncard = 1
  · exact exists_crossSideNeighbors_lt_case_one hV hu hr hlin hbip hnstar hcase
  · push Not at hcase
    obtain ⟨e, he, hne1⟩ := hcase
    have he_fin : e.Finite := hu.finite_of_mem he
    have h1X : 1 ≤ (e ∩ X).ncard :=
      (Set.ncard_pos (he_fin.inter_of_left X)).mpr (hbip.2.2.2.2 e he).1
    have h1Y : 1 ≤ (e ∩ Y).ncard :=
      (Set.ncard_pos (he_fin.inter_of_left Y)).mpr (hbip.2.2.2.2 e he).2
    have h1min : 1 ≤ min (e ∩ X).ncard (e ∩ Y).ncard := le_min h1X h1Y
    exact exists_crossSideNeighbors_lt_case_two hV hu hr hlin hc hbip
      ⟨e, he, by omega⟩

end ConnectedCase

section BipartiteStarIdentities

variable {V : Type*}

private lemma neighborSet_center_eq_right {H : Hypergraph V} {B : Set V} {c : V}
    [H.HasNoIsolated] (hbip : IsBipartiteWRT H {c} B) :
    H.neighborSet c = B := by
  ext z
  rw [mem_neighborSet_iff_hAdj]
  constructor
  · intro hcz
    have hzV : z ∈ ({c} : Set V) ∪ B := hbip.2.2.2.1.symm ▸ hcz.mem_right
    rcases hzV with hzc | hzB
    · exact False.elim (hcz.ne (Set.mem_singleton_iff.mp hzc).symm)
    · exact hzB
  · intro hzB
    have hzV : z ∈ V(H) := hbip.2.2.2.1 ▸ Or.inr hzB
    obtain ⟨e, he, hze⟩ := Hypergraph.HasNoIsolated.exists_mem_edgeSet hzV
    obtain ⟨w, hwe, hwc⟩ := (hbip.2.2.2.2 e he).1
    have hce : c ∈ e := (Set.mem_singleton_iff.mp hwc) ▸ hwe
    have hcz_ne : c ≠ z := fun h ↦
      Set.disjoint_left.mp hbip.2.2.1 (Set.mem_singleton c) (h ▸ hzB)
    exact ⟨hcz_ne, e, he, hce, hze⟩

private lemma degree_center_eq_size {H : Hypergraph V} {B : Set V} {c : V}
    (hbip : IsBipartiteWRT H {c} B) :
    H.degree c = H.size := by
  have hinc : H.incEdges c = E(H) := by
    refine Set.Subset.antisymm (H.incEdges_subset_edgeSet c) fun e he ↦ ⟨he, ?_⟩
    obtain ⟨w, hwe, hwc⟩ := (hbip.2.2.2.2 e he).1
    exact (Set.mem_singleton_iff.mp hwc) ▸ hwe
  rw [Hypergraph.degree_def, hinc, Hypergraph.size_def]

/-- In a finite isolated-free `r`-uniform linear hypergraph that is a bipartite star with left
center `A = {c}`, the opposite part `B` has cardinality `|E(H)| (r - 1)`. -/
theorem IsBipartiteStarCenterLeft.ncard_right_eq_size_mul {H : Hypergraph V} {r : ℕ}
    {A B : Set V} [H.HasNoIsolated] (hstar : IsBipartiteStarCenterLeft H A B)
    (hV : V(H).Finite) (hu : H.IsUniform r) (hlin : H.IsLinear) :
    B.ncard = H.size * (r - 1) := by
  obtain ⟨hbip, c, rfl⟩ := hstar
  rw [← neighborSet_center_eq_right hbip,
    ncard_neighborSet_eq_mul (isLocallyFinite_of_finite_vertexSet hV) hu hlin c,
    degree_center_eq_size hbip, mul_comm]

/-- In a finite isolated-free `r`-uniform linear hypergraph that is a bipartite star with left
center `A = {c}`, the vertex count satisfies `|V(H)| = 1 + |E(H)| (r - 1)`. -/
theorem IsBipartiteStarCenterLeft.order_eq_one_add_size_mul {H : Hypergraph V} {r : ℕ}
    {A B : Set V} [H.HasNoIsolated] (hstar : IsBipartiteStarCenterLeft H A B)
    (hV : V(H).Finite) (hu : H.IsUniform r) (hlin : H.IsLinear) :
    H.order = 1 + H.size * (r - 1) := by
  have hBcard := hstar.ncard_right_eq_size_mul hV hu hlin
  obtain ⟨hbip, c, rfl⟩ := hstar
  have hBfin : B.Finite := hV.subset (hbip.2.2.2.1 ▸ Set.subset_union_right)
  have hcB : c ∉ B := fun h ↦ Set.disjoint_left.mp hbip.2.2.1 (Set.mem_singleton c) h
  rw [Hypergraph.order_def, ← hbip.2.2.2.1, Set.singleton_union,
    Set.ncard_insert_of_notMem hcB hBfin, hBcard, add_comm]

/-- In a finite isolated-free `r`-uniform linear hypergraph that is a bipartite star with left
center `A = {c}`, for every `y ∈ B` one has `HAdj H c y` and
`|S_{cy}^{\mathcal{H}}| = |E(H)| (r - 1) - 1`. -/
theorem IsBipartiteStarCenterLeft.ncard_crossSideNeighbors_eq {H : Hypergraph V} {r : ℕ}
    {A B : Set V} {c y : V} [H.HasNoIsolated] (hstar : IsBipartiteStarCenterLeft H A B)
    (hA : A = {c}) (hy : y ∈ B) (hV : V(H).Finite) (hu : H.IsUniform r) (hlin : H.IsLinear) :
    HAdj H c y ∧ (crossSideNeighbors H A B c y).ncard = H.size * (r - 1) - 1 := by
  have hBcard := hstar.ncard_right_eq_size_mul hV hu hlin
  subst hA
  have hbip := hstar.1
  have hN : H.neighborSet c = B := neighborSet_center_eq_right hbip
  have hadj : HAdj H c y := mem_neighborSet_iff_hAdj.mp (hN.symm ▸ hy)
  have hS : crossSideNeighbors H {c} B c y = B \ {y} := by
    rw [crossSideNeighbors_def, hN, Set.sdiff_self, Set.inter_empty, Set.union_empty,
      Set.inter_eq_self_of_subset_right Set.sdiff_subset]
  rw [hS, Set.ncard_sdiff_singleton_of_mem hy, hBcard]
  exact ⟨hadj, rfl⟩

/-- In a finite isolated-free `r`-uniform linear bipartite star `H`, the vertex count satisfies
`|V(H)| = 1 + |E(H)| (r - 1)`. -/
theorem IsBipartiteStarWRT.order_eq_one_add_size_mul {H : Hypergraph V} {r : ℕ}
    {A B : Set V} [H.HasNoIsolated] (hstar : IsBipartiteStarWRT H A B)
    (hV : V(H).Finite) (hu : H.IsUniform r) (hlin : H.IsLinear) :
    H.order = 1 + H.size * (r - 1) := by
  rcases isBipartiteStarWRT_iff_centerLeft_or_centerRight.mp hstar with hL | hR
  · exact hL.order_eq_one_add_size_mul hV hu hlin
  · exact hR.order_eq_one_add_size_mul hV hu hlin

/-- In a finite isolated-free `r`-uniform linear bipartite star `H` with respect to `(A, B)`,
there exist `x ∈ A` and `y ∈ B` with `HAdj H x y` and
`|S_{xy}^{\mathcal{H}}| = |E(H)| (r - 1) - 1`. -/
theorem IsBipartiteStarWRT.exists_crossSideNeighbors_eq {H : Hypergraph V} {r : ℕ}
    {A B : Set V} [H.HasNoIsolated] (hstar : IsBipartiteStarWRT H A B)
    (hV : V(H).Finite) (hu : H.IsUniform r) (hlin : H.IsLinear) :
    ∃ x ∈ A, ∃ y ∈ B, HAdj H x y ∧
      (crossSideNeighbors H A B x y).ncard = H.size * (r - 1) - 1 := by
  rcases isBipartiteStarWRT_iff_centerLeft_or_centerRight.mp hstar with hL | hR
  · obtain ⟨c, hc⟩ := hL.2
    obtain ⟨y, hy⟩ := hL.1.2.1
    obtain ⟨hadj, hcard⟩ := hL.ncard_crossSideNeighbors_eq hc hy hV hu hlin
    exact ⟨c, hc ▸ Set.mem_singleton c, y, hy, hadj, hcard⟩
  · obtain ⟨c, hc⟩ := hR.2
    obtain ⟨x, hx⟩ := hR.1.2.1
    obtain ⟨hadj, hcard⟩ := hR.ncard_crossSideNeighbors_eq hc hx hV hu hlin
    rw [← crossSideNeighbors_symm H A B x c] at hcard
    exact ⟨x, hx, c, hc ▸ Set.mem_singleton c, hadj.symm, hcard⟩

end BipartiteStarIdentities

section ComponentDecompositionAndMainTheorem

variable {V : Type*}

private lemma subset_of_mem_components_of_inter_nonempty {H : Hypergraph V} {C e : Set V}
    (hC : C ∈ H.components) (he : e ∈ E(H)) {x : V} (hxe : x ∈ e) (hxC : x ∈ C) :
    e ⊆ C := by
  rw [← H.componentOf_eq_of_mem_components hC hxC]
  exact H.subset_componentOf_of_mem_edgeSet he hxe

private lemma induce_vertexSet_eq_of_mem_components {H : Hypergraph V} {C : Set V}
    (hC : C ∈ H.components) : V(H.induce C) = C := by
  rw [Hypergraph.induce_vertexSet]
  exact Set.inter_eq_self_of_subset_right (H.subset_vertexSet_of_mem_components hC)

private lemma hasNoIsolated_induce_of_mem_components {H : Hypergraph V} [H.HasNoIsolated]
    {C : Set V} (hC : C ∈ H.components) : (H.induce C).HasNoIsolated := by
  rw [Hypergraph.hasNoIsolated_def, induce_vertexSet_eq_of_mem_components hC]
  intro x hxC hiso
  obtain ⟨e, he, hxe⟩ := Hypergraph.HasNoIsolated.exists_mem_edgeSet
    (H.subset_vertexSet_of_mem_components hC hxC)
  exact hiso e ⟨he, subset_of_mem_components_of_inter_nonempty hC he hxe hxC⟩ hxe

private lemma isConnected_induce_of_mem_components {H : Hypergraph V} {C : Set V}
    (hC : C ∈ H.components) : (H.induce C).IsConnected := by
  rw [Hypergraph.isConnected_def, induce_vertexSet_eq_of_mem_components hC]
  refine ⟨H.nonempty_of_mem_components hC, fun u hu v hv ↦ ?_⟩
  obtain ⟨w₀, hw₀, rfl⟩ := hC
  have hw₀C : H.componentOf w₀ ∈ H.components := H.componentOf_mem_components hw₀
  have huv : H.VertReachable u v :=
    (Hypergraph.mem_componentOf_iff.mp hu).symm.trans (Hypergraph.mem_componentOf_iff.mp hv)
  have key : ∀ {x y : V}, Relation.ReflTransGen H.Adj x y → x ∈ H.componentOf w₀ →
      y ∈ H.componentOf w₀ ∧ (H.induce (H.componentOf w₀)).VertReachable x y := by
    intro x y hr hx
    induction hr with
    | refl =>
      refine ⟨hx, Hypergraph.VertReachable.refl ?_⟩
      rw [induce_vertexSet_eq_of_mem_components hw₀C]
      exact hx
    | @tail z w _ hadj ih =>
      obtain ⟨hz, hxz⟩ := ih
      obtain ⟨e, he, hze, hwe⟩ := hadj
      have hsub : e ⊆ H.componentOf w₀ :=
        subset_of_mem_components_of_inter_nonempty hw₀C he hze hz
      have heC : e ∈ E(H.induce (H.componentOf w₀)) := ⟨he, hsub⟩
      exact ⟨hsub hwe, hxz.trans (Hypergraph.VertReachable.of_mem_edgeSet heC hze hwe)⟩
  exact (key huv.2.2 hu).2

private lemma one_le_size_induce_of_mem_components {H : Hypergraph V} [H.HasNoIsolated]
    (hV : V(H).Finite) {C : Set V} (hC : C ∈ H.components) :
    1 ≤ (H.induce C).size := by
  obtain ⟨x, hxC⟩ := H.nonempty_of_mem_components hC
  obtain ⟨e, he, hxe⟩ := Hypergraph.HasNoIsolated.exists_mem_edgeSet
    (H.subset_vertexSet_of_mem_components hC hxC)
  have heC : e ∈ E(H.induce C) := ⟨he, subset_of_mem_components_of_inter_nonempty hC he hxe hxC⟩
  have hVC : V(H.induce C).Finite := hV.subset (H.isSubhypergraph_induce C).1
  rw [Hypergraph.size_def]
  exact (Set.ncard_pos ((H.induce C).finite_edgeSet_of_finite_vertexSet hVC)).mpr ⟨e, heC⟩

private lemma isBipartiteWRT_induce_of_mem_components {H : Hypergraph V} [H.HasNoIsolated]
    {X Y C : Set V} (hbip : IsBipartiteWRT H X Y) (hC : C ∈ H.components) :
    IsBipartiteWRT (H.induce C) (X ∩ C) (Y ∩ C) := by
  obtain ⟨x₀, hx₀C⟩ := H.nonempty_of_mem_components hC
  obtain ⟨e₀, he₀, hx₀e⟩ := Hypergraph.HasNoIsolated.exists_mem_edgeSet
    (H.subset_vertexSet_of_mem_components hC hx₀C)
  have he₀C : e₀ ⊆ C := subset_of_mem_components_of_inter_nonempty hC he₀ hx₀e hx₀C
  obtain ⟨a, hae₀, haX⟩ := (hbip.2.2.2.2 e₀ he₀).1
  obtain ⟨b, hbe₀, hbY⟩ := (hbip.2.2.2.2 e₀ he₀).2
  refine ⟨⟨a, haX, he₀C hae₀⟩, ⟨b, hbY, he₀C hbe₀⟩,
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ Set.disjoint_left.mp hbip.2.2.1 h₁.1 h₂.1, ?_, ?_⟩
  · rw [← Set.union_inter_distrib_right, hbip.2.2.2.1, Hypergraph.induce_vertexSet]
  · rintro e ⟨he, heC⟩
    obtain ⟨u, hue, huX⟩ := (hbip.2.2.2.2 e he).1
    obtain ⟨v, hve, hvY⟩ := (hbip.2.2.2.2 e he).2
    exact ⟨⟨u, hue, huX, heC hue⟩, ⟨v, hve, hvY, heC hve⟩⟩

private lemma hAdj_induce_iff_of_mem_components {H : Hypergraph V} {C : Set V}
    (hC : C ∈ H.components) {u z : V} (huC : u ∈ C) :
    HAdj (H.induce C) u z ↔ HAdj H u z := by
  constructor
  · rintro ⟨hne, e, ⟨he, _⟩, hue, hze⟩
    exact ⟨hne, e, he, hue, hze⟩
  · rintro ⟨hne, e, he, hue, hze⟩
    exact ⟨hne, e, ⟨he, subset_of_mem_components_of_inter_nonempty hC he hue huC⟩, hue, hze⟩

private lemma crossSideNeighbors_induce_eq_of_mem_components {H : Hypergraph V} {X Y C : Set V}
    (hC : C ∈ H.components) {x y : V} (hxC : x ∈ C) (hyC : y ∈ C) :
    crossSideNeighbors (H.induce C) (X ∩ C) (Y ∩ C) x y = crossSideNeighbors H X Y x y := by
  ext z
  simp only [mem_crossSideNeighbors_iff, Set.mem_inter_iff]
  rw [hAdj_induce_iff_of_mem_components hC hxC, hAdj_induce_iff_of_mem_components hC hyC]
  constructor
  · rintro (⟨hxz, ⟨hzY, _⟩, hzy⟩ | ⟨hyz, ⟨hzX, _⟩, hzx⟩)
    · exact Or.inl ⟨hxz, hzY, hzy⟩
    · exact Or.inr ⟨hyz, hzX, hzx⟩
  · rintro (⟨hxz, hzY, hzy⟩ | ⟨hyz, hzX, hzx⟩)
    · obtain ⟨e, he, hxe, hze⟩ := hxz.2
      exact Or.inl ⟨hxz, ⟨hzY, subset_of_mem_components_of_inter_nonempty hC he hxe hxC hze⟩, hzy⟩
    · obtain ⟨e, he, hye, hze⟩ := hyz.2
      exact Or.inr ⟨hyz, ⟨hzX, subset_of_mem_components_of_inter_nonempty hC he hye hyC hze⟩, hzx⟩

private lemma sum_order_induce_components {H : Hypergraph V} (hV : V(H).Finite) :
    ∑ C ∈ (H.finite_components hV).toFinset, (H.induce C).order = H.order := by
  classical
  let K := (H.finite_components hV).toFinset
  let vPart : Set V → Finset V := fun C ↦ hV.toFinset.filter (· ∈ C)
  have hv_card : ∀ C ∈ K, (vPart C).card = (H.induce C).order := fun C _ ↦ by
    have hVC : V(H.induce C).Finite := hV.subset (H.isSubhypergraph_induce C).1
    have hfeq : vPart C = hVC.toFinset := by
      ext x
      simp [vPart]
    rw [hfeq, ← Set.ncard_eq_toFinset_card _ hVC, Hypergraph.order_def]
  have hbi : K.biUnion vPart = hV.toFinset := by
    ext x
    simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Finset.mem_filter, K, vPart]
    constructor
    · rintro ⟨_, _, hxV, _⟩
      exact hxV
    · intro hxV
      exact ⟨H.componentOf x, H.componentOf_mem_components hxV, hxV, H.mem_componentOf_self hxV⟩
  have hdisj : (K : Set (Set V)).PairwiseDisjoint vPart := fun C₁ h₁ C₂ h₂ hne ↦ by
    have hC₁ : C₁ ∈ H.components := (Set.Finite.mem_toFinset _).mp h₁
    have hC₂ : C₂ ∈ H.components := (Set.Finite.mem_toFinset _).mp h₂
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp (H.pairwiseDisjoint_components hC₁ hC₂ hne)
        (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  rw [← Finset.sum_congr rfl hv_card, ← Finset.card_biUnion hdisj, hbi,
    ← Set.ncard_eq_toFinset_card _ hV, Hypergraph.order_def]

private lemma sum_size_induce_components {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) :
    ∑ C ∈ (H.finite_components hV).toFinset, (H.induce C).size = H.size := by
  classical
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  let K := (H.finite_components hV).toFinset
  let ePart : Set V → Finset (Set V) := fun C ↦ hE.toFinset.filter (· ⊆ C)
  have he_card : ∀ C ∈ K, (ePart C).card = (H.induce C).size := fun C _ ↦ by
    have hVC : V(H.induce C).Finite := hV.subset (H.isSubhypergraph_induce C).1
    have hEC : E(H.induce C).Finite := (H.induce C).finite_edgeSet_of_finite_vertexSet hVC
    have hfeq : ePart C = hEC.toFinset := by
      ext e
      simp [ePart]
    rw [hfeq, ← Set.ncard_eq_toFinset_card _ hEC, Hypergraph.size_def]
  have hbi : K.biUnion ePart = hE.toFinset := by
    ext e
    simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Finset.mem_filter, K, ePart]
    constructor
    · rintro ⟨_, _, heE, _⟩
      exact heE
    · intro heE
      obtain ⟨x, hxe⟩ := hne e heE
      have hxV : x ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet heE hxe
      exact ⟨H.componentOf x, H.componentOf_mem_components hxV, heE,
        H.subset_componentOf_of_mem_edgeSet heE hxe⟩
  have hdisj : (K : Set (Set V)).PairwiseDisjoint ePart := fun C₁ h₁ C₂ h₂ hneC ↦ by
    have hC₁ : C₁ ∈ H.components := (Set.Finite.mem_toFinset _).mp h₁
    have hC₂ : C₂ ∈ H.components := (Set.Finite.mem_toFinset _).mp h₂
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    have heE : e ∈ E(H) := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp he₁).1
    obtain ⟨x, hxe⟩ := hne e heE
    exact Set.disjoint_left.mp (H.pairwiseDisjoint_components hC₁ hC₂ hneC)
      ((Finset.mem_filter.mp he₁).2 hxe) ((Finset.mem_filter.mp he₂).2 hxe)
  rw [← Finset.sum_congr rfl he_card, ← Finset.card_biUnion hdisj, hbi,
    ← Set.ncard_eq_toFinset_card _ hE, Hypergraph.size_def]

/-- For a finite `r`-uniform hypergraph (`3 ≤ r`) without isolated vertices and with at least one
hyperedge (`1 ≤ H.size`), `0 < |E(H)| (r - 1) - |V(H)| / 2`. -/
theorem size_mul_sub_one_sub_half_order_pos {H : Hypergraph V} {r : ℕ} [H.HasNoIsolated]
    (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 3 ≤ r) (hsz : 1 ≤ H.size) :
    0 < (H.size : ℝ) * ((r : ℝ) - 1) - (H.order : ℝ) / 2 := by
  have hdeg_pos : ∀ v ∈ hV.toFinset, 1 ≤ H.degree v := fun v hv ↦ by
    have hvV : v ∈ V(H) := (Set.Finite.mem_toFinset hV).mp hv
    have hne0 : H.degree v ≠ 0 := by
      rw [ne_eq, H.degree_eq_zero_iff_isIsolated (H.finite_incEdges hV v)]
      exact Hypergraph.HasNoIsolated.forall_not_isIsolated v hvV
    omega
  have horder_le : H.order ≤ r * H.size := by
    calc
      H.order = hV.toFinset.card := Set.ncard_eq_toFinset_card _ hV
      _ = ∑ _ ∈ hV.toFinset, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ v ∈ hV.toFinset, H.degree v := Finset.sum_le_sum hdeg_pos
      _ = r * H.size := hu.sum_degree_eq_mul_size hV
  have ho_real : (H.order : ℝ) ≤ (r : ℝ) * (H.size : ℝ) := by exact_mod_cast horder_le
  have hm_real : (1 : ℝ) ≤ (H.size : ℝ) := by exact_mod_cast hsz
  have hr_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  nlinarith

/-- **Combinatorial inequality for cut hypergraphs (existential form).** Let `H` be a finite
`r`-uniform linear hypergraph (`3 ≤ r`) without isolated vertices. If `H` is bipartite with respect
to `(X, Y)` and is not a bipartite star with respect to `(X, Y)`, then there exist `x ∈ X` and
`y ∈ Y` with `HAdj H x y` such that
`|S_{xy}^{\mathcal{H}}| < (|E(H)| + 1)(r - 1) - |V(H)| / 2 - 1`. -/
theorem exists_crossSideNeighbors_lt {V : Type*} {H : Hypergraph V} {r : ℕ} {X Y : Set V}
    [H.HasNoIsolated] (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 3 ≤ r)
    (hlin : H.IsLinear) (hbip : IsBipartiteWRT H X Y)
    (hnstar : ¬ IsBipartiteStarWRT H X Y) :
    ∃ x ∈ X, ∃ y ∈ Y, HAdj H x y ∧
      ((crossSideNeighbors H X Y x y).ncard : ℝ) <
        ((H.size : ℝ) + 1) * ((r : ℝ) - 1) - (H.order : ℝ) / 2 - 1 := by
  by_cases hc : H.IsConnected
  · exact exists_crossSideNeighbors_lt_of_isConnected hV hu hr hlin hc hbip hnstar
  · classical
    let K := (H.finite_components hV).toFinset
    have hVne : V(H).Nonempty := hbip.2.2.2.1 ▸ hbip.1.inl
    have hKne : K.Nonempty := by
      obtain ⟨u₀, hu₀⟩ := hVne
      exact ⟨H.componentOf u₀,
        (Set.Finite.mem_toFinset _).mpr (H.componentOf_mem_components hu₀)⟩
    have hk_card : K.card = H.componentCount := by
      rw [Hypergraph.componentCount_def, Set.ncard_eq_toFinset_card _ (H.finite_components hV)]
    have hk2 : 2 ≤ K.card := by
      have hne1 : H.componentCount ≠ 1 :=
        mt H.isConnected_iff_componentCount_eq_one.mpr hc
      have hpos : 1 ≤ K.card := Finset.Nonempty.card_pos hKne
      omega
    have hsum_order : ∑ C ∈ K, ((H.induce C).order : ℝ) = (H.order : ℝ) := by
      exact_mod_cast sum_order_induce_components hV
    have hsum_size : ∑ C ∈ K, ((H.induce C).size : ℝ) = (H.size : ℝ) := by
      exact_mod_cast sum_size_induce_components hV (hu.hasNonemptyEdges (by omega))
    by_cases hall_star : ∀ C ∈ K, IsBipartiteStarWRT (H.induce C) (X ∩ C) (Y ∩ C)
    · obtain ⟨C₀, hC₀K, hmin⟩ := Finset.exists_min_image K (fun C ↦ (H.induce C).size) hKne
      have hC₀ : C₀ ∈ H.components := (Set.Finite.mem_toFinset _).mp hC₀K
      let _ : (H.induce C₀).HasNoIsolated := hasNoIsolated_induce_of_mem_components hC₀
      have hVC₀ : V(H.induce C₀).Finite := hV.subset (H.isSubhypergraph_induce C₀).1
      have huC₀ : (H.induce C₀).IsUniform r := fun e he ↦ hu e he.1
      have hlinC₀ : (H.induce C₀).IsLinear := (H.isSubhypergraph_induce C₀).isLinear hlin
      obtain ⟨x, hxXC₀, y, hyYC₀, hadj₀, hScard₀⟩ :=
        (hall_star C₀ hC₀K).exists_crossSideNeighbors_eq hVC₀ huC₀ hlinC₀
      have hScard : (crossSideNeighbors H X Y x y).ncard = (H.induce C₀).size * (r - 1) - 1 := by
        rw [← crossSideNeighbors_induce_eq_of_mem_components hC₀ hxXC₀.2 hyYC₀.2, hScard₀]
      have hm₀_pos : 1 ≤ (H.induce C₀).size := one_le_size_induce_of_mem_components hV hC₀
      have hm₀_prod : 1 ≤ (H.induce C₀).size * (r - 1) := by
        have : 2 ≤ r - 1 := by omega
        nlinarith
      have hS_real : ((crossSideNeighbors H X Y x y).ncard : ℝ) =
          ((H.induce C₀).size : ℝ) * ((r : ℝ) - 1) - 1 := by
        rw [hScard, Nat.cast_sub hm₀_prod, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r),
          Nat.cast_one]
      have horder_C : ∀ C ∈ K, (H.induce C).order = 1 + (H.induce C).size * (r - 1) :=
        fun C hCK ↦ by
          have hC : C ∈ H.components := (Set.Finite.mem_toFinset _).mp hCK
          let _ : (H.induce C).HasNoIsolated := hasNoIsolated_induce_of_mem_components hC
          exact (hall_star C hCK).order_eq_one_add_size_mul
            (hV.subset (H.isSubhypergraph_induce C).1)
            (fun e he ↦ hu e he.1)
            ((H.isSubhypergraph_induce C).isLinear hlin)
      have horder_total : H.order = K.card + H.size * (r - 1) := by
        have hones : ∑ _ ∈ K, (1 : ℕ) = K.card := by
          simp only [Finset.sum_const, smul_eq_mul, mul_one]
        rw [← sum_order_induce_components hV, Finset.sum_congr rfl horder_C,
          Finset.sum_add_distrib, hones, ← Finset.sum_mul,
          sum_size_induce_components hV (hu.hasNonemptyEdges (by omega))]
      have horder_real : (H.order : ℝ) = (K.card : ℝ) + (H.size : ℝ) * ((r : ℝ) - 1) := by
        rw [horder_total, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r),
          Nat.cast_one]
      have hsize_ge_nat : K.card * (H.induce C₀).size ≤ H.size := by
        calc
          K.card * (H.induce C₀).size
            = ∑ _ ∈ K, (H.induce C₀).size := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ C ∈ K, (H.induce C).size := Finset.sum_le_sum hmin
          _ = H.size := sum_size_induce_components hV (hu.hasNonemptyEdges (by omega))
      have hsize_ge : (K.card : ℝ) * ((H.induce C₀).size : ℝ) ≤ (H.size : ℝ) := by
        exact_mod_cast hsize_ge_nat
      have hk_real : (2 : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hk2
      have hm₀_real : (1 : ℝ) ≤ ((H.induce C₀).size : ℝ) := by exact_mod_cast hm₀_pos
      have hr_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hS_nonneg : (0 : ℝ) ≤ ((crossSideNeighbors H X Y x y).ncard : ℝ) :=
        Nat.cast_nonneg _
      have hmul1 : (K.card : ℝ) * ((H.induce C₀).size : ℝ) * ((r : ℝ) - 1) ≤
          (H.size : ℝ) * ((r : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hsize_ge (by linarith)
      have hmul2 : 2 * ((crossSideNeighbors H X Y x y).ncard : ℝ) ≤
          (K.card : ℝ) * ((crossSideNeighbors H X Y x y).ncard : ℝ) :=
        mul_le_mul_of_nonneg_right hk_real hS_nonneg
      have hexpand : (K.card : ℝ) * ((crossSideNeighbors H X Y x y).ncard : ℝ) =
          (K.card : ℝ) * ((H.induce C₀).size : ℝ) * ((r : ℝ) - 1) - (K.card : ℝ) := by
        rw [hS_real]
        ring
      refine ⟨x, hxXC₀.1, y, hyYC₀.1,
        (hAdj_induce_iff_of_mem_components hC₀ hxXC₀.2).mp hadj₀, ?_⟩
      linarith
    · push Not at hall_star
      obtain ⟨C₁, hC₁K, hnstar₁⟩ := hall_star
      have hC₁ : C₁ ∈ H.components := (Set.Finite.mem_toFinset _).mp hC₁K
      let _ : (H.induce C₁).HasNoIsolated := hasNoIsolated_induce_of_mem_components hC₁
      have hVC₁ : V(H.induce C₁).Finite := hV.subset (H.isSubhypergraph_induce C₁).1
      have huC₁ : (H.induce C₁).IsUniform r := fun e he ↦ hu e he.1
      have hlinC₁ : (H.induce C₁).IsLinear := (H.isSubhypergraph_induce C₁).isLinear hlin
      have hcC₁ : (H.induce C₁).IsConnected := isConnected_induce_of_mem_components hC₁
      have hbipC₁ : IsBipartiteWRT (H.induce C₁) (X ∩ C₁) (Y ∩ C₁) :=
        isBipartiteWRT_induce_of_mem_components hbip hC₁
      obtain ⟨x, hxXC₁, y, hyYC₁, hadj₁, hlt₁⟩ :=
        exists_crossSideNeighbors_lt_of_isConnected hVC₁ huC₁ hr hlinC₁ hcC₁ hbipC₁ hnstar₁
      rw [crossSideNeighbors_induce_eq_of_mem_components hC₁ hxXC₁.2 hyYC₁.2] at hlt₁
      have hrest_nonneg : 0 ≤ ∑ C ∈ K.erase C₁,
          (((H.induce C).size : ℝ) * ((r : ℝ) - 1) - ((H.induce C).order : ℝ) / 2) :=
        Finset.sum_nonneg fun C hCE ↦ by
          have hC : C ∈ H.components :=
            (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hCE)
          let _ : (H.induce C).HasNoIsolated := hasNoIsolated_induce_of_mem_components hC
          exact (size_mul_sub_one_sub_half_order_pos
            (hV.subset (H.isSubhypergraph_induce C).1)
            (fun e he ↦ hu e he.1) hr
            (one_le_size_induce_of_mem_components hV hC)).le
      have hsplit_size : ((H.induce C₁).size : ℝ) + ∑ C ∈ K.erase C₁, ((H.induce C).size : ℝ) =
          (H.size : ℝ) := by
        rw [Finset.add_sum_erase K (fun C ↦ ((H.induce C).size : ℝ)) hC₁K, hsum_size]
      have hsplit_order : ((H.induce C₁).order : ℝ) + ∑ C ∈ K.erase C₁, ((H.induce C).order : ℝ) =
          (H.order : ℝ) := by
        rw [Finset.add_sum_erase K (fun C ↦ ((H.induce C).order : ℝ)) hC₁K, hsum_order]
      have hrest_eq : ∑ C ∈ K.erase C₁,
          (((H.induce C).size : ℝ) * ((r : ℝ) - 1) - ((H.induce C).order : ℝ) / 2) =
          ((H.size : ℝ) - ((H.induce C₁).size : ℝ)) * ((r : ℝ) - 1) -
            ((H.order : ℝ) - ((H.induce C₁).order : ℝ)) / 2 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
        have hs : ∑ C ∈ K.erase C₁, ((H.induce C).size : ℝ) =
            (H.size : ℝ) - ((H.induce C₁).size : ℝ) := by linarith
        have ho : ∑ C ∈ K.erase C₁, ((H.induce C).order : ℝ) =
            (H.order : ℝ) - ((H.induce C₁).order : ℝ) := by linarith
        rw [hs, ho]
      refine ⟨x, hxXC₁.1, y, hyYC₁.1,
        (hAdj_induce_iff_of_mem_components hC₁ hxXC₁.2).mp hadj₁, ?_⟩
      linarith

/-- In any isolated-free hypergraph `H` that is bipartite with respect to `(X, Y)`, the set of
cross-side neighbor cardinalities `{|S_{xy}^{\mathcal{H}}| : x ∈ X, y ∈ Y, HAdj H x y}` is
nonempty. -/
theorem nonempty_crossSideNeighbors_ncard_set {V : Type*} {H : Hypergraph V} {X Y : Set V}
    [H.HasNoIsolated] (hbip : IsBipartiteWRT H X Y) :
    {k : ℕ | ∃ x ∈ X, ∃ y ∈ Y, HAdj H x y ∧
      (crossSideNeighbors H X Y x y).ncard = k}.Nonempty := by
  obtain ⟨x, hxX⟩ := hbip.1
  have hxV : x ∈ V(H) := hbip.2.2.2.1 ▸ Or.inl hxX
  obtain ⟨e, he, hxe⟩ := Hypergraph.HasNoIsolated.exists_mem_edgeSet hxV
  obtain ⟨y, hye, hyY⟩ := (hbip.2.2.2.2 e he).2
  have hne : x ≠ y := fun h ↦ Set.disjoint_left.mp hbip.2.2.1 hxX (h ▸ hyY)
  exact ⟨(crossSideNeighbors H X Y x y).ncard, x, hxX, y, hyY, ⟨hne, e, he, hxe, hye⟩, rfl⟩

/-- Attainment of the minimum cross-side neighbor cardinality in an isolated-free bipartite
hypergraph. -/
theorem sInf_crossSideNeighbors_mem {V : Type*} {H : Hypergraph V} {X Y : Set V}
    [H.HasNoIsolated] (hbip : IsBipartiteWRT H X Y) :
    ∃ x ∈ X, ∃ y ∈ Y, HAdj H x y ∧
      (crossSideNeighbors H X Y x y).ncard =
        sInf {k : ℕ | ∃ x ∈ X, ∃ y ∈ Y, HAdj H x y ∧
          (crossSideNeighbors H X Y x y).ncard = k} :=
  Nat.sInf_mem (nonempty_crossSideNeighbors_ncard_set hbip)

/-- **Combinatorial inequality for cut hypergraphs (minimum form).** Let `H` be a finite
`r`-uniform linear hypergraph (`3 ≤ r`) without isolated vertices. If `H` is bipartite with respect
to `(X, Y)` and is not a bipartite star with respect to `(X, Y)`, then the minimum of
`|S_{xy}^{\mathcal{H}}|` over all `x ∈ X`, `y ∈ Y` with `HAdj H x y` is strictly less than
`(|E(H)| + 1)(r - 1) - |V(H)| / 2 - 1`. -/
theorem sInf_crossSideNeighbors_lt {V : Type*} {H : Hypergraph V} {r : ℕ} {X Y : Set V}
    [H.HasNoIsolated] (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 3 ≤ r)
    (hlin : H.IsLinear) (hbip : IsBipartiteWRT H X Y)
    (hnstar : ¬ IsBipartiteStarWRT H X Y) :
    ((sInf {k : ℕ | ∃ x ∈ X, ∃ y ∈ Y, HAdj H x y ∧
        (crossSideNeighbors H X Y x y).ncard = k} : ℕ) : ℝ) <
      ((H.size : ℝ) + 1) * ((r : ℝ) - 1) - (H.order : ℝ) / 2 - 1 := by
  obtain ⟨x, hx, y, hy, hadj, hlt⟩ :=
    exists_crossSideNeighbors_lt hV hu hr hlin hbip hnstar
  have hle : sInf {k : ℕ | ∃ x ∈ X, ∃ y ∈ Y, HAdj H x y ∧
      (crossSideNeighbors H X Y x y).ncard = k} ≤ (crossSideNeighbors H X Y x y).ncard :=
    Nat.sInf_le ⟨x, hx, y, hy, hadj, rfl⟩
  exact lt_of_le_of_lt (by exact_mod_cast hle) hlt

end ComponentDecompositionAndMainTheorem

section NonVacuityWitness

/-- Concrete connected `3`-uniform linear isolated-free hypergraph on `Fin 5` that is bipartite and
not a bipartite star, witnessing joint satisfiability of all hypotheses of
`exists_crossSideNeighbors_lt` and `sInf_crossSideNeighbors_lt`. -/
theorem exists_uniform_three_nonStar_bipartite_witness :
    ∃ (H : Hypergraph (Fin 5)) (X Y : Set (Fin 5)),
      H.HasNoIsolated ∧ V(H).Finite ∧ H.IsUniform 3 ∧ H.IsLinear ∧ H.IsConnected ∧
        IsBipartiteWRT H X Y ∧ ¬ IsBipartiteStarWRT H X Y ∧
        ((sInf {k : ℕ | ∃ x ∈ X, ∃ y ∈ Y, HAdj H x y ∧
            (crossSideNeighbors H X Y x y).ncard = k} : ℕ) : ℝ) <
          ((H.size : ℝ) + 1) * ((3 : ℝ) - 1) - (H.order : ℝ) / 2 - 1 := by
  let H : Hypergraph (Fin 5) :=
    { vertexSet := Set.univ
      edgeSet := {{0, 1, 2}, {0, 3, 4}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let X : Set (Fin 5) := {0, 1}
  let Y : Set (Fin 5) := {2, 3, 4}
  have hnoIso : H.HasNoIsolated := by
    rw [Hypergraph.hasNoIsolated_def]
    intro x _ hiso
    fin_cases x
    · exact hiso {0, 1, 2} (Or.inl rfl) (by simp)
    · exact hiso {0, 1, 2} (Or.inl rfl) (by simp)
    · exact hiso {0, 1, 2} (Or.inl rfl) (by simp)
    · exact hiso {0, 3, 4} (Or.inr rfl) (by simp)
    · exact hiso {0, 3, 4} (Or.inr rfl) (by simp)
  have hV : V(H).Finite := Set.toFinite _
  have hu : H.IsUniform 3 := by
    rintro e (rfl | rfl)
    · refine ⟨Set.toFinite _, ?_⟩
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
    · refine ⟨Set.toFinite _, ?_⟩
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  have hlin : H.IsLinear := by
    rw [Hypergraph.isLinear_def]
    intro e₁ he₁ e₂ he₂ hne a ha b hb
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
    · exact (hne rfl).elim
    · fin_cases a <;> fin_cases b <;> simp_all
    · fin_cases a <;> fin_cases b <;> simp_all
    · exact (hne rfl).elim
  have hc : H.IsConnected := by
    refine ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
    have h0x : ∀ z : Fin 5, H.VertReachable 0 z := fun z ↦ by
      fin_cases z
      · exact Hypergraph.VertReachable.refl (Set.mem_univ 0)
      · exact Hypergraph.VertReachable.of_mem_edgeSet (H := H) (Or.inl rfl) (by simp) (by simp)
      · exact Hypergraph.VertReachable.of_mem_edgeSet (H := H) (Or.inl rfl) (by simp) (by simp)
      · exact Hypergraph.VertReachable.of_mem_edgeSet (H := H) (Or.inr rfl) (by simp) (by simp)
      · exact Hypergraph.VertReachable.of_mem_edgeSet (H := H) (Or.inr rfl) (by simp) (by simp)
    exact (h0x u).symm.trans (h0x v)
  have hbip : IsBipartiteWRT H X Y := by
    refine ⟨⟨0, by simp [X]⟩, ⟨2, by simp [Y]⟩, ?_, ?_, ?_⟩
    · refine Set.disjoint_left.mpr fun z hzX hzY ↦ ?_
      fin_cases z <;> simp_all [X, Y]
    · ext z
      fin_cases z <;> simp [H, X, Y]
    · rintro e (rfl | rfl)
      · exact ⟨⟨0, by simp, by simp [X]⟩, ⟨2, by simp, by simp [Y]⟩⟩
      · exact ⟨⟨0, by simp, by simp [X]⟩, ⟨3, by simp, by simp [Y]⟩⟩
  have hnstar : ¬ IsBipartiteStarWRT H X Y := by
    rintro ⟨_, hXsub | hYsub⟩
    · have h01 : (0 : Fin 5) = 1 := hXsub (by simp [X]) (by simp [X])
      exact absurd h01 (by decide)
    · have h23 : (2 : Fin 5) = 3 := hYsub (by simp [Y]) (by simp [Y])
      exact absurd h23 (by decide)
  exact ⟨H, X, Y, hnoIso, hV, hu, hlin, hc, hbip, hnstar,
    @sInf_crossSideNeighbors_lt _ H 3 X Y hnoIso hV hu (le_refl 3) hlin hbip hnstar⟩

end NonVacuityWitness

end Papers.arxiv_2608_06029
