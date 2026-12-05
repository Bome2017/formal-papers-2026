module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nika Salia, Casey Tompkins, "A note on the
   extremal number of Berge-$C_4$", arXiv:2606.07126 (v1), https://arxiv.org/abs/2606.07126.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07126.PathsAndCycles

/-!
# Path Counting Lemmas and the Upper Bound on $P + Q$

This module formalizes Lemmas 2–6 and the upper bound `\eqref{eq:upperPQ}` from Section 2 of
N. Salia and C. Tompkins, *"A note on the extremal number of Berge-$C_4$"* (`arXiv:2606.07126v1`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_07126.card_filter_threePath_nonEdge_le_two`,
  `Papers.arxiv_2606_07126.card_goodPaths_endpoints_eq_le_two`:
  at most two non-hyperedge $3$-vertex paths (hence at most two good paths) with any prescribed
  pair of endpoints.
- `Papers.arxiv_2606_07126.exists_edge_subset_fourCycle`,
  `Papers.arxiv_2606_07126.card_rareFourCycles_le_six_mul`:
  every $4$-cycle in $G$ contains a hyperedge of $H$, and there are at most $6m$ rare $4$-cycles.
- `Papers.arxiv_2606_07126.card_nonGoodPaths_le_twenty_one_mul`:
  there are at most $21m$ non-good $3$-vertex paths in $G$.
- `Papers.arxiv_2606_07126.card_goodPaths_endpoints_eq_le_one_of_mem_crossBlockEndpointPairs`:
  every endpoint pair of a cross-block path has at most one good path in $G$.
- `Papers.arxiv_2606_07126.crossBlockPathCount_le_crossBlockEndpointCard_add_twelve_mul`:
  $D \ge Q - 12m$ (equivalently $Q \le D + 12m$).
- `Papers.arxiv_2606_07126.card_goodPaths_add_crossBlockEndpointCard_le`,
  `Papers.arxiv_2606_07126.pathCount_add_crossBlockPathCount_le`:
  Equation `\eqref{eq:upperPQ}`, $P + Q \le n^2 + 33m$.

## Source correspondence

- `main.tex` (`arXiv:2606.07126v1`):
  - Lines 148–157 (Lemma `\ref{lem:two-paths}`):
    `card_filter_threePath_nonEdge_le_two`, `card_goodPaths_endpoints_eq_le_two`.
  - Lines 159–172 (Lemma `\ref{lem:rare}`):
    `exists_edge_subset_fourCycle`, `card_rareFourCycles_le_six_mul`.
  - Lines 174–180 (Lemma `\ref{lem:nongood}`):
    `card_nonGoodPaths_le_twenty_one_mul`.
  - Lines 184–211 (Lemma `\ref{lem:cross-one}`):
    `card_goodPaths_endpoints_eq_le_one_of_mem_crossBlockEndpointPairs`.
  - Lines 215–226 (Lemma `\ref{lem:DQ}`):
    `crossBlockPathCount_le_crossBlockEndpointCard_add_twelve_mul`.
  - Lines 233–240 (Equation `\eqref{eq:upperPQ}`):
    `card_goodPaths_add_crossBlockEndpointCard_le`, `pathCount_add_crossBlockPathCount_le`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph TauCeti
open TauCeti.UniformHypergraph

namespace Papers.arxiv_2606_07126

/-! ### Private helpers -/

section Helpers

private lemma false_of_bergeC4 {V : Type*} {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4))
    {v₁ v₂ v₃ v₄ : V}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    {e₁ e₂ e₃ e₄ : Finset V}
    (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₃ : e₃ ∈ H.edges) (he₄ : e₄ ∈ H.edges)
    (he12 : e₁ ≠ e₂) (he13 : e₁ ≠ e₃) (he14 : e₁ ≠ e₄)
    (he23 : e₂ ≠ e₃) (he24 : e₂ ≠ e₄) (he34 : e₃ ≠ e₄)
    (hv1_1 : v₁ ∈ e₁) (hv2_1 : v₂ ∈ e₁) (hv2_2 : v₂ ∈ e₂) (hv3_2 : v₃ ∈ e₂)
    (hv3_3 : v₃ ∈ e₃) (hv4_3 : v₄ ∈ e₃) (hv4_4 : v₄ ∈ e₄) (hv1_4 : v₁ ∈ e₄) : False :=
  (isBergeFree_iff.mp hfree) (containsBerge_cycleGraph_four_iff.mpr
    ⟨v₁, v₂, v₃, v₄, e₁, e₂, e₃, e₄,
      h12, h13, h14, h23, h24, h34,
      he₁, he₂, he₃, he₄,
      he12, he13, he14, he23, he24, he34,
      hv1_1, hv2_1, hv2_2, hv3_2, hv3_3, hv4_3, hv4_4, hv1_4⟩)

private lemma edge_ne_of_four_distinct {V : Type*} {H : UniformHypergraph 3 V}
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ H.edges)
    {w₁ w₂ w₃ w₄ : V}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄)
    (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄) (h34 : w₃ ≠ w₄)
    (h1a : w₁ ∈ e₁) (h2a : w₂ ∈ e₁) (h3b : w₃ ∈ e₂) (h4b : w₄ ∈ e₂) :
    e₁ ≠ e₂ := by
  rintro rfl
  classical
  have hsub : ({w₁, w₂, w₃, w₄} : Finset V) ⊆ e₁ := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : #({w₁, w₂, w₃, w₄} : Finset V) = 4 := by
    rw [card_insert_of_notMem (by simp [h12, h13, h14]),
      card_insert_of_notMem (by simp [h23, h24]), card_pair h34]
  have hle : 4 ≤ #e₁ := hcard4 ▸ card_le_card hsub
  rw [H.edge_card e₁ he₁] at hle
  omega

private lemma exists_good_choice_of_three {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {a b v₁ v₂ v₃ : V} (hab : a ≠ b)
    (hv1a : v₁ ≠ a) (hv1b : v₁ ≠ b)
    (hv2a : v₂ ≠ a) (hv2b : v₂ ≠ b)
    (hv3a : v₃ ≠ a) (hv3b : v₃ ≠ b)
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    {e₁ e₂ e₃ f₁ f₂ f₃ : Finset V}
    (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₃ : e₃ ∈ H.edges)
    (hf₁ : f₁ ∈ H.edges) (hf₂ : f₂ ∈ H.edges) (hf₃ : f₃ ∈ H.edges)
    (ha1 : a ∈ e₁) (hv1e1 : v₁ ∈ e₁) (ha2 : a ∈ e₂) (hv2e2 : v₂ ∈ e₂)
    (ha3 : a ∈ e₃) (hv3e3 : v₃ ∈ e₃)
    (hb1 : b ∈ f₁) (hv1f1 : v₁ ∈ f₁) (hb2 : b ∈ f₂) (hv2f2 : v₂ ∈ f₂)
    (hb3 : b ∈ f₃) (hv3f3 : v₃ ∈ f₃)
    (hne1 : ({a, b, v₁} : Finset V) ∉ H.edges)
    (hne2 : ({a, b, v₂} : Finset V) ∉ H.edges)
    (hne3 : ({a, b, v₃} : Finset V) ∉ H.edges)
    (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4)) : False := by
  have he_ne_f : ∀ {i j : Finset V} {u : V}, i ∈ H.edges → j ∈ H.edges →
      u ≠ a → u ≠ b → a ∈ i → u ∈ i → b ∈ j → u ∈ j →
      ({a, b, u} : Finset V) ∉ H.edges → i ≠ j := by
    rintro i j u hi _ hua hub hai hui hbj huj hnot rfl
    have hsub : ({a, b, u} : Finset V) ⊆ i := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hc3 : #({a, b, u} : Finset V) = 3 := by
      rw [card_insert_of_notMem (by simp [hab, hua.symm]), card_pair hub.symm]
    have hEq : ({a, b, u} : Finset V) = i :=
      eq_of_subset_of_card_le hsub (by rw [H.edge_card i hi, hc3])
    exact hnot (hEq.symm ▸ hi)
  have h11 := he_ne_f he₁ hf₁ hv1a hv1b ha1 hv1e1 hb1 hv1f1 hne1
  have h22 := he_ne_f he₂ hf₂ hv2a hv2b ha2 hv2e2 hb2 hv2f2 hne2
  have h33 := he_ne_f he₃ hf₃ hv3a hv3b ha3 hv3e3 hb3 hv3f3 hne3
  have h12' := edge_ne_of_four_distinct he₁ hv1a.symm hv2a.symm hab hv12 hv1b hv2b
    ha1 hv1e1 hv2f2 hb2
  have h13' := edge_ne_of_four_distinct he₁ hv1a.symm hv3a.symm hab hv13 hv1b hv3b
    ha1 hv1e1 hv3f3 hb3
  have h21' := edge_ne_of_four_distinct he₂ hv2a.symm hv1a.symm hab hv12.symm hv2b hv1b
    ha2 hv2e2 hv1f1 hb1
  have h23' := edge_ne_of_four_distinct he₂ hv2a.symm hv3a.symm hab hv23 hv2b hv3b
    ha2 hv2e2 hv3f3 hb3
  have h31' := edge_ne_of_four_distinct he₃ hv3a.symm hv1a.symm hab hv13.symm hv3b hv1b
    ha3 hv3e3 hv1f1 hb1
  have h32' := edge_ne_of_four_distinct he₃ hv3a.symm hv2a.symm hab hv23.symm hv3b hv2b
    ha3 hv3e3 hv2f2 hb2
  have hnot_all_e : ¬ (e₁ = e₂ ∧ e₁ = e₃) := by
    rintro ⟨rfl, rfl⟩
    exact edge_ne_of_four_distinct he₁ hv1a.symm hv2a.symm hv3a.symm hv12 hv13 hv23
      ha1 hv1e1 hv2e2 hv3e3 rfl
  have hnot_all_f : ¬ (f₁ = f₂ ∧ f₁ = f₃) := by
    rintro ⟨rfl, rfl⟩
    exact edge_ne_of_four_distinct hf₁ hv1b.symm hv2b.symm hv3b.symm hv12 hv13 hv23
      hb1 hv1f1 hv2f2 hv3f3 rfl
  by_cases h12e : e₁ = e₂
  · have h31e : e₃ ≠ e₁ := fun h ↦ hnot_all_e ⟨h12e, h.symm⟩
    have h32e : e₃ ≠ e₂ := fun h ↦ h31e (h.trans h12e.symm)
    by_cases h31f : f₃ = f₁
    · have h32f : f₃ ≠ f₂ := fun h ↦ hnot_all_f ⟨h31f.symm.trans h, h31f.symm⟩
      exact false_of_bergeC4 hfree hv3a.symm hab hv2a.symm hv3b hv23.symm hv2b.symm
        he₃ hf₃ hf₂ he₂ h33 h32' h32e h32f h23'.symm h22.symm
        ha3 hv3e3 hv3f3 hb3 hb2 hv2f2 hv2e2 ha2
    · exact false_of_bergeC4 hfree hv3a.symm hab hv1a.symm hv3b hv13.symm hv1b.symm
        he₃ hf₃ hf₁ he₁ h33 h31' h31e h31f h13'.symm h11.symm
        ha3 hv3e3 hv3f3 hb3 hb1 hv1f1 hv1e1 ha1
  · by_cases h13e : e₁ = e₃
    · have h21e : e₂ ≠ e₁ := fun h ↦ h12e h.symm
      have h23e : e₂ ≠ e₃ := fun h ↦ h12e (h13e.trans h.symm)
      by_cases h21f : f₂ = f₁
      · have h23f : f₂ ≠ f₃ := fun h ↦ hnot_all_f ⟨h21f.symm, h21f.symm.trans h⟩
        exact false_of_bergeC4 hfree hv2a.symm hab hv3a.symm hv2b hv23 hv3b.symm
          he₂ hf₂ hf₃ he₃ h22 h23' h23e h23f h32'.symm h33.symm
          ha2 hv2e2 hv2f2 hb2 hb3 hv3f3 hv3e3 ha3
      · exact false_of_bergeC4 hfree hv2a.symm hab hv1a.symm hv2b hv12.symm hv1b.symm
          he₂ hf₂ hf₁ he₁ h22 h21' h21e h21f h12'.symm h11.symm
          ha2 hv2e2 hv2f2 hb2 hb1 hv1f1 hv1e1 ha1
    · by_cases h12f : f₁ = f₂
      · have h13f : f₁ ≠ f₃ := fun h ↦ hnot_all_f ⟨h12f, h⟩
        exact false_of_bergeC4 hfree hv1a.symm hab hv3a.symm hv1b hv13 hv3b.symm
          he₁ hf₁ hf₃ he₃ h11 h13' h13e h13f h31'.symm h33.symm
          ha1 hv1e1 hv1f1 hb1 hb3 hv3f3 hv3e3 ha3
      · exact false_of_bergeC4 hfree hv1a.symm hab hv2a.symm hv1b hv12 hv2b.symm
          he₁ hf₁ hf₂ he₂ h11 h12' h12e h12f h21'.symm h22.symm
          ha1 hv1e1 hv1f1 hb1 hb2 hv2f2 hv2e2 ha2

end Helpers

/-! ### Lemma 2 (`lem:two-paths`, `main.tex` lines 148–157) -/

section TwoPaths

/-- **Lemma 2** (`\ref{lem:two-paths}`): for any two distinct vertices `a ≠ b`, the number of
vertices `v ∉ {a, b}` such that `avb` is a path in $G = \partial H$ and `{a, b, v} ∉ H.edges` is
at most `2`. -/
theorem card_filter_threePath_nonEdge_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4))
    {a b : V} (hab : a ≠ b) :
    #((univ : Finset V).filter fun v ↦
      v ≠ a ∧ v ≠ b ∧ H.primalGraph.Adj a v ∧ H.primalGraph.Adj b v ∧
        ({a, b, v} : Finset V) ∉ H.edges) ≤ 2 := by
  by_contra hgt
  have hlt : 2 < #((univ : Finset V).filter fun v ↦
      v ≠ a ∧ v ≠ b ∧ H.primalGraph.Adj a v ∧ H.primalGraph.Adj b v ∧
        ({a, b, v} : Finset V) ∉ H.edges) := by omega
  rcases Finset.two_lt_card.mp hlt with ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, h12, h13, h23⟩
  rcases (mem_filter.mp hv₁).2 with ⟨hv1a, hv1b, ha1, hb1, hne1⟩
  rcases (mem_filter.mp hv₂).2 with ⟨hv2a, hv2b, ha2, hb2, hne2⟩
  rcases (mem_filter.mp hv₃).2 with ⟨hv3a, hv3b, ha3, hb3, hne3⟩
  rcases primalGraph_adj.mp ha1 with ⟨_, e₁, he₁, hae₁, hv1e₁⟩
  rcases primalGraph_adj.mp ha2 with ⟨_, e₂, he₂, hae₂, hv2e₂⟩
  rcases primalGraph_adj.mp ha3 with ⟨_, e₃, he₃, hae₃, hv3e₃⟩
  rcases primalGraph_adj.mp hb1 with ⟨_, f₁, hf₁, hbf₁, hv1f₁⟩
  rcases primalGraph_adj.mp hb2 with ⟨_, f₂, hf₂, hbf₂, hv2f₂⟩
  rcases primalGraph_adj.mp hb3 with ⟨_, f₃, hf₃, hbf₃, hv3f₃⟩
  exact exists_good_choice_of_three hab hv1a hv1b hv2a hv2b hv3a hv3b h12 h13 h23
    he₁ he₂ he₃ hf₁ hf₂ hf₃ hae₁ hv1e₁ hae₂ hv2e₂ hae₃ hv3e₃
    hbf₁ hv1f₁ hbf₂ hv2f₂ hbf₃ hv3f₃ hne1 hne2 hne3 hfree

/-- **Lemma 2 corollary** (`\ref{lem:two-paths}`): there are at most `2` good $3$-vertex paths with
any prescribed endpoint pair `ep`. -/
theorem card_goodPaths_endpoints_eq_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4))
    (ep : Finset V) :
    #((goodPaths H).filter fun p ↦ p.endpoints = ep) ≤ 2 := by
  by_cases hep2 : #ep = 2
  · rcases card_eq_two.mp hep2 with ⟨a, b, hab, rfl⟩
    let S : Finset V := (univ : Finset V).filter fun v ↦
      v ≠ a ∧ v ≠ b ∧ H.primalGraph.Adj a v ∧ H.primalGraph.Adj b v ∧
        ({a, b, v} : Finset V) ∉ H.edges
    have hle : #((goodPaths H).filter fun p ↦ p.endpoints = {a, b}) ≤ #S := by
      refine card_le_card_of_injOn ThreePath.mid ?_ ?_
      · intro p hp
        rcases mem_filter.mp hp with ⟨hpg, hep_eq⟩
        have hgood : p.IsGood := mem_goodPaths_iff.mp hpg
        have hmid_not : p.mid ∉ p.endpoints := p.mid_notMem_endpoints
        have hma : p.mid ≠ a := fun h ↦ hmid_not (by rw [hep_eq, h]; simp)
        have hmb : p.mid ≠ b := fun h ↦ hmid_not (by rw [hep_eq, h]; simp)
        have hadj_a : H.primalGraph.Adj a p.mid :=
          (p.adj_endpoints a (hep_eq ▸ mem_insert_self a {b})).symm
        have hadj_b : H.primalGraph.Adj b p.mid :=
          (p.adj_endpoints b (hep_eq ▸ mem_insert_of_mem (mem_singleton_self b))).symm
        have hverts_eq : ({a, b, p.mid} : Finset V) = p.verts := by
          rw [ThreePath.verts_def, hep_eq]
          ext z; simp only [mem_insert, mem_singleton]; tauto
        have hnot_edge : ({a, b, p.mid} : Finset V) ∉ H.edges := by
          rw [hverts_eq]; exact (ThreePath.isGood_iff.mp hgood).1
        exact mem_filter.mpr ⟨mem_univ _, hma, hmb, hadj_a, hadj_b, hnot_edge⟩
      · intro p₁ hp₁ p₂ hp₂ hmid_eq
        rcases mem_filter.mp hp₁ with ⟨_, hep₁⟩
        rcases mem_filter.mp hp₂ with ⟨_, hep₂⟩
        exact ThreePath.ext hmid_eq (hep₁.trans hep₂.symm)
    exact hle.trans (card_filter_threePath_nonEdge_le_two hfree hab)
  · have hemp : (goodPaths H).filter (fun p ↦ p.endpoints = ep) = ∅ := by
      ext p
      simp only [mem_filter, notMem_empty, iff_false]
      rintro ⟨_, rfl⟩
      exact hep2 p.card_endpoints
    rw [hemp, card_empty]
    exact Nat.zero_le 2

end TwoPaths

/-! ### Lemma 3 (`lem:rare`, `main.tex` lines 159–172) -/

section RareCycles

/-- Every $4$-cycle `C` in $G = \partial H$ contains at least one hyperedge `e ∈ H.edges` inside
`C.verts` (otherwise its four shadow edges yield a Berge-$C_4$). -/
theorem exists_edge_subset_fourCycle {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4))
    (C : FourCycle H) :
    ∃ e ∈ H.edges, e ⊆ C.verts := by
  by_contra hnone
  push Not at hnone
  rcases C.exists_vertices with ⟨x₁, x₂, x₃, x₄, h12, h13, h14, h23, h24, h34,
    ha12, ha23, ha34, ha41, hC_eq⟩
  rcases primalGraph_adj.mp ha12 with ⟨_, e₁, he₁, hx1_1, hx2_1⟩
  rcases primalGraph_adj.mp ha23 with ⟨_, e₂, he₂, hx2_2, hx3_2⟩
  rcases primalGraph_adj.mp ha34 with ⟨_, e₃, he₃, hx3_3, hx4_3⟩
  rcases primalGraph_adj.mp ha41 with ⟨_, e₄, he₄, hx4_4, hx1_4⟩
  have hC_verts : C.verts = {x₁, x₂, x₃, x₄} := by
    rw [hC_eq, FourCycle.ofVertices_verts]
  have ne_adj : ∀ {e f : Finset V} {u v w : V},
      e ∈ H.edges → u ≠ v → u ≠ w → v ≠ w →
      u ∈ e → v ∈ e → v ∈ f → w ∈ f →
      u ∈ C.verts → v ∈ C.verts → w ∈ C.verts → e ≠ f := by
    rintro e f u v w he huv huw hvw hue hve hvf hwf huC hvC hwC rfl
    have hsub : ({u, v, w} : Finset V) ⊆ e := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hc3 : #({u, v, w} : Finset V) = 3 := by
      rw [card_insert_of_notMem (by simp [huv, huw]), card_pair hvw]
    have hEq : ({u, v, w} : Finset V) = e :=
      eq_of_subset_of_card_le hsub (by rw [H.edge_card e he, hc3])
    have he_sub : e ⊆ C.verts := by
      rw [← hEq]
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    exact hnone e he he_sub
  have hx1C : x₁ ∈ C.verts := hC_verts ▸ by simp
  have hx2C : x₂ ∈ C.verts := hC_verts ▸ by simp
  have hx3C : x₃ ∈ C.verts := hC_verts ▸ by simp
  have hx4C : x₄ ∈ C.verts := hC_verts ▸ by simp
  have he12 : e₁ ≠ e₂ := ne_adj he₁ h12 h13 h23 hx1_1 hx2_1 hx2_2 hx3_2 hx1C hx2C hx3C
  have he23 : e₂ ≠ e₃ := ne_adj he₂ h23 h24 h34 hx2_2 hx3_2 hx3_3 hx4_3 hx2C hx3C hx4C
  have he34 : e₃ ≠ e₄ := ne_adj he₃ h34 h13.symm h14.symm hx3_3 hx4_3 hx4_4 hx1_4 hx3C hx4C hx1C
  have he14 : e₁ ≠ e₄ := (ne_adj he₄ h14.symm h24.symm h12 hx4_4 hx1_4 hx1_1 hx2_1
    hx4C hx1C hx2C).symm
  have he13 : e₁ ≠ e₃ := edge_ne_of_four_distinct he₁ h12 h13 h14 h23 h24 h34
    hx1_1 hx2_1 hx3_3 hx4_3
  have he24 : e₂ ≠ e₄ := edge_ne_of_four_distinct he₂ h23 h24 h12.symm h34 h13.symm h14.symm
    hx2_2 hx3_2 hx4_4 hx1_4
  exact false_of_bergeC4 hfree h12 h13 h14 h23 h24 h34
    he₁ he₂ he₃ he₄ he12 he13 he14 he23 he24 he34
    hx1_1 hx2_1 hx2_2 hx3_2 hx3_3 hx4_3 hx4_4 hx1_4

/-- **Lemma 3** (`\ref{lem:rare}`): there are at most `6m` rare $4$-cycles in $G = \partial H$. -/
theorem card_rareFourCycles_le_six_mul {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4)) :
    #(rareFourCycles H) ≤ 6 * #H.edges := by
  classical
  let fiber : Finset V → Finset V → Finset (FourCycle H) := fun e d ↦
    (rareFourCycles H).filter fun C ↦ e ⊆ C.verts ∧ d ∈ C.diagonals
  have hcover : rareFourCycles H ⊆
      H.edges.biUnion fun e ↦ (e.powersetCard 2).biUnion fun d ↦ fiber e d := by
    intro C hC
    rcases exists_edge_subset_fourCycle hfree C with ⟨e, he, he_sub⟩
    rcases card_eq_two.mp C.card_diagonals with ⟨d₁, d₂, hne, hd_eq⟩
    have hd₁_in : d₁ ∈ C.diagonals := hd_eq ▸ mem_insert_self d₁ {d₂}
    have hd₂_in : d₂ ∈ C.diagonals := hd_eq ▸ mem_insert_of_mem (mem_singleton_self d₂)
    have hd₁_card : #d₁ = 2 := C.card_mem_diagonals d₁ hd₁_in
    have hd₂_card : #d₂ = 2 := C.card_mem_diagonals d₂ hd₂_in
    have hverts_eq : C.verts = d₁ ∪ d₂ := by
      simp [FourCycle.verts_def, hd_eq, biUnion_insert, singleton_biUnion]
    have he_split : e = (e ∩ d₁) ∪ (e ∩ d₂) := by
      ext v; simp only [mem_union, mem_inter]
      exact ⟨fun hv ↦ by
        rcases mem_union.mp (hverts_eq ▸ he_sub hv) with hv1 | hv2
        · exact Or.inl ⟨hv, hv1⟩
        · exact Or.inr ⟨hv, hv2⟩, by rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv⟩
    have hdisj_ed : Disjoint (e ∩ d₁) (e ∩ d₂) :=
      (C.disjoint_diagonals d₁ hd₁_in d₂ hd₂_in hne).mono inter_subset_right inter_subset_right
    have hcard_sum : #(e ∩ d₁) + #(e ∩ d₂) = 3 := by
      rw [← card_union_of_disjoint hdisj_ed, ← he_split, H.edge_card e he]
    have htwo : 2 ≤ #(e ∩ d₁) ∨ 2 ≤ #(e ∩ d₂) := by omega
    rw [mem_biUnion]
    refine ⟨e, he, mem_biUnion.mpr ?_⟩
    rcases htwo with h1 | h2
    · have hsub1 : d₁ ⊆ e :=
        (eq_of_subset_of_card_le inter_subset_right (by rw [hd₁_card]; exact h1)) ▸
          inter_subset_left
      exact ⟨d₁, mem_powersetCard.mpr ⟨hsub1, hd₁_card⟩, mem_filter.mpr ⟨hC, he_sub, hd₁_in⟩⟩
    · have hsub2 : d₂ ⊆ e :=
        (eq_of_subset_of_card_le inter_subset_right (by rw [hd₂_card]; exact h2)) ▸
          inter_subset_left
      exact ⟨d₂, mem_powersetCard.mpr ⟨hsub2, hd₂_card⟩, mem_filter.mpr ⟨hC, he_sub, hd₂_in⟩⟩
  have hfiber_le : ∀ e ∈ H.edges, ∀ d ∈ e.powersetCard 2, #(fiber e d) ≤ 2 := by
    intro e he d hd
    rcases mem_powersetCard.mp hd with ⟨hd_sub, hd_card⟩
    rcases card_eq_two.mp hd_card with ⟨a, b, hab, rfl⟩
    have hae : a ∈ e := hd_sub (mem_insert_self a {b})
    have hbe : b ∈ e := hd_sub (mem_insert_of_mem (mem_singleton_self b))
    have hc_card : #(e \ {a, b}) = 1 := by
      rw [card_sdiff_of_subset hd_sub, H.edge_card e he, card_pair hab]
    rcases card_eq_one.mp hc_card with ⟨c, hc_eq⟩
    have hc_mem : c ∈ e \ {a, b} := hc_eq ▸ mem_singleton_self c
    have hce : c ∈ e := (mem_sdiff.mp hc_mem).1
    have hc_not_ab : c ∉ ({a, b} : Finset V) := (mem_sdiff.mp hc_mem).2
    have hca : c ≠ a := fun h ↦ hc_not_ab (by rw [h]; simp)
    have hcb : c ≠ b := fun h ↦ hc_not_ab (by rw [h]; simp)
    have he_eq : e = {a, b, c} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [card_insert_of_notMem (by simp [hab, hca.symm]), card_pair hcb.symm, H.edge_card e he]
    let S : Finset V := (univ : Finset V).filter fun v ↦
      v ≠ a ∧ v ≠ b ∧ H.primalGraph.Adj a v ∧ H.primalGraph.Adj b v ∧
        ({a, b, v} : Finset V) ∉ H.edges
    have hC_sub_S : ∀ C ∈ fiber e {a, b}, ∃ z ∈ S, C.diagonals = {{a, b}, {c, z}} := by
      intro C hCf
      rcases mem_filter.mp hCf with ⟨hCrare, he_sub, hd_in⟩
      have hCrare' : C.IsRare := mem_rareFourCycles_iff.mp hCrare
      rcases card_eq_two.mp C.card_diagonals with ⟨d₁, d₂, hne, hd_eq⟩
      have hd_or : ({a, b} : Finset V) = d₁ ∨ ({a, b} : Finset V) = d₂ := by
        simpa [hd_eq] using hd_in
      have haux : ∀ q : Finset V, C.diagonals = {{a, b}, q} → ({a, b} : Finset V) ≠ q →
          ∃ z ∈ S, C.diagonals = {{a, b}, {c, z}} := by
        intro q hC_eq hne_q
        have hq_in : q ∈ C.diagonals := hC_eq ▸ mem_insert_of_mem (mem_singleton_self q)
        have hcq : c ∈ q := by
          have hc_verts : c ∈ C.verts := he_sub hce
          rcases FourCycle.mem_verts_iff.mp hc_verts with ⟨d, hd', hcd⟩
          rw [hC_eq] at hd'
          rcases mem_insert.mp hd' with rfl | hd'
          · exact absurd hcd hc_not_ab
          · rwa [mem_singleton.mp hd'] at hcd
        have hz_card : #(q.erase c) = 1 := by
          rw [card_erase_of_mem hcq, C.card_mem_diagonals q hq_in]
        rcases card_eq_one.mp hz_card with ⟨z, hz_eq⟩
        have hz_mem : z ∈ q.erase c := hz_eq ▸ mem_singleton_self z
        have hzc : z ≠ c := (mem_erase.mp hz_mem).1
        have hzq : z ∈ q := (mem_erase.mp hz_mem).2
        have hq_eq : q = {c, z} := by
          ext w
          simp only [mem_insert, mem_singleton]
          constructor
          · intro hw
            by_cases hwc : w = c
            · exact Or.inl hwc
            · exact Or.inr (mem_singleton.mp (hz_eq ▸ mem_erase.mpr ⟨hwc, hw⟩))
          · rintro (rfl | rfl)
            · exact hcq
            · exact hzq
        have hdisj_q : Disjoint ({a, b} : Finset V) q :=
          C.disjoint_diagonals {a, b} hd_in q hq_in hne_q
        have hza : z ≠ a := fun h ↦ Finset.disjoint_left.mp hdisj_q (h ▸ mem_insert_self _ _) hzq
        have hzb : z ≠ b := fun h ↦
          Finset.disjoint_left.mp hdisj_q (h ▸ mem_insert_of_mem (mem_singleton_self _)) hzq
        have hadj_az : H.primalGraph.Adj a z :=
          C.adj_across {a, b} hd_in q hq_in hne_q a (mem_insert_self _ _) z hzq
        have hadj_bz : H.primalGraph.Adj b z :=
          C.adj_across {a, b} hd_in q hq_in hne_q b (mem_insert_of_mem (mem_singleton_self _)) z hzq
        have hnot_abz : ({a, b, z} : Finset V) ∉ H.edges := by
          intro habz
          have habz_sub : ({a, b, z} : Finset V) ⊆ C.verts := by
            intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact he_sub hae
            · exact he_sub hbe
            · exact FourCycle.mem_verts_iff.mpr ⟨q, hq_in, hzq⟩
          have he_ind : e ∈ (H.induce C.verts).edges := mem_induce_edges_iff.mpr ⟨he, he_sub⟩
          have habz_ind : ({a, b, z} : Finset V) ∈ (H.induce C.verts).edges :=
            mem_induce_edges_iff.mpr ⟨habz, habz_sub⟩
          have hne_ez : e ≠ {a, b, z} := fun h ↦ by
            have hzc' : z ∈ e := h ▸ (by simp)
            rw [he_eq] at hzc'
            simp [hza, hzb, hzc] at hzc'
          have hsub_ab_e : ({a, b} : Finset V) ⊆ e := hd_sub
          have hsub_ab_z : ({a, b} : Finset V) ⊆ {a, b, z} := by
            intro w hw
            rcases mem_insert.mp hw with rfl | hw
            · exact mem_insert_self _ _
            · rw [mem_singleton.mp hw]; exact mem_insert_of_mem (mem_insert_self _ _)
          exact (FourCycle.isRare_iff.mp hCrare')
            ⟨{a, b}, hd_in, e, he_ind, {a, b, z}, habz_ind, hne_ez, hsub_ab_e, hsub_ab_z⟩
        refine ⟨z, mem_filter.mpr ⟨mem_univ _, hza, hzb, hadj_az, hadj_bz, hnot_abz⟩, ?_⟩
        rw [hC_eq, hq_eq]
      rcases hd_or with rfl | rfl
      · exact haux d₂ hd_eq hne
      · exact haux d₁ (hd_eq.trans (pair_comm d₁ {a, b})) hne.symm
    let toVert : FourCycle H → V := fun C ↦
      if hC : C ∈ fiber e {a, b} then (hC_sub_S C hC).choose else c
    have hcard_le : #(fiber e {a, b}) ≤ #S := by
      refine card_le_card_of_injOn toVert ?_ ?_
      · intro C hC
        dsimp only [toVert]
        split_ifs with h
        · exact (hC_sub_S C h).choose_spec.1
        · exact absurd hC h
      · intro C₁ hC₁ C₂ hC₂ hEq
        dsimp only [toVert] at hEq
        split_ifs at hEq with h₁ h₂
        · have h1 := (hC_sub_S C₁ h₁).choose_spec.2
          have h2 := (hC_sub_S C₂ h₂).choose_spec.2
          rw [hEq] at h1
          exact FourCycle.ext (h1.trans h2.symm)
        · exact absurd hC₂ h₂
        · exact absurd hC₁ h₁
        · exact absurd hC₁ h₁
    exact hcard_le.trans (card_filter_threePath_nonEdge_le_two hfree hab)
  calc #(rareFourCycles H)
      ≤ #(H.edges.biUnion fun e ↦ (e.powersetCard 2).biUnion fun d ↦ fiber e d) :=
        card_le_card hcover
    _ ≤ ∑ e ∈ H.edges, #((e.powersetCard 2).biUnion fun d ↦ fiber e d) := card_biUnion_le
    _ ≤ ∑ e ∈ H.edges, ∑ d ∈ e.powersetCard 2, #(fiber e d) :=
        sum_le_sum fun _ _ ↦ card_biUnion_le
    _ ≤ ∑ e ∈ H.edges, ∑ _d ∈ e.powersetCard 2, 2 :=
        sum_le_sum fun e he ↦ sum_le_sum fun d hd ↦ hfiber_le e he d hd
    _ = ∑ e ∈ H.edges, 6 := sum_congr rfl fun e he ↦ by
        rw [sum_const, card_powersetCard, H.edge_card e he, smul_eq_mul]; decide
    _ = 6 * #H.edges := by rw [sum_const, smul_eq_mul, mul_comm]

end RareCycles

/-! ### Lemma 4 (`lem:nongood`, `main.tex` lines 174–180) -/

section NonGoodPaths

/-- **Lemma 4** (`\ref{lem:nongood}`): there are at most `21m` non-good $3$-vertex paths in
$G = \partial H$. -/
theorem card_nonGoodPaths_le_twenty_one_mul {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4)) :
    #(nonGoodPaths H) ≤ 21 * #H.edges := by
  classical
  let S₁ := (nonGoodPaths H).filter fun p ↦ p.verts ∈ H.edges
  let S₂ := (nonGoodPaths H).filter fun p ↦ p.verts ∉ H.edges
  have hpart : #(nonGoodPaths H) = #S₁ + #S₂ := by
    rw [← Finset.card_filter_add_card_filter_not (s := nonGoodPaths H)
      (p := fun p ↦ p.verts ∈ H.edges)]
  have hS1_sub : S₁ ⊆ H.edges.biUnion fun e ↦ S₁.filter fun p ↦ p.verts = e := by
    intro p hp
    exact mem_biUnion.mpr ⟨p.verts, (mem_filter.mp hp).2, mem_filter.mpr ⟨hp, rfl⟩⟩
  have hS1_fiber : ∀ e ∈ H.edges, #(S₁.filter fun p ↦ p.verts = e) ≤ 3 := by
    intro e he
    have hle : #(S₁.filter fun p ↦ p.verts = e) ≤ #e := by
      refine card_le_card_of_injOn ThreePath.mid ?_ ?_
      · intro p hp
        rw [← (mem_filter.mp hp).2]
        exact ThreePath.mem_verts_iff.mpr (Or.inl rfl)
      · intro p₁ hp₁ p₂ hp₂ hmid_eq
        have hv1 : p₁.verts = e := (mem_filter.mp hp₁).2
        have hv2 : p₂.verts = e := (mem_filter.mp hp₂).2
        have hep_eq : ∀ p : ThreePath H, p.endpoints = p.verts.erase p.mid := fun p ↦ by
          rw [ThreePath.verts_def, erase_insert p.mid_notMem_endpoints]
        exact ThreePath.ext hmid_eq (by rw [hep_eq p₁, hep_eq p₂, hv1, hv2, hmid_eq])
    exact hle.trans_eq (H.edge_card e he)
  have hS1_le : #S₁ ≤ 3 * #H.edges := by
    calc #S₁
        ≤ #(H.edges.biUnion fun e ↦ S₁.filter fun p ↦ p.verts = e) := card_le_card hS1_sub
      _ ≤ ∑ e ∈ H.edges, #(S₁.filter fun p ↦ p.verts = e) := card_biUnion_le
      _ ≤ ∑ _e ∈ H.edges, 3 := sum_le_sum hS1_fiber
      _ = 3 * #H.edges := by rw [sum_const, smul_eq_mul, mul_comm]
  have hS2_sub : S₂ ⊆ (rareFourCycles H).biUnion fun C ↦
      S₂.filter fun p ↦ p.endpoints ∈ C.diagonals ∧ p.mid ∈ C.verts := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hp_ng, hp_ne⟩
    have hnot : ¬ p.IsGood := mem_nonGoodPaths_iff.mp hp_ng
    rw [ThreePath.isGood_iff] at hnot
    push Not at hnot
    rcases hnot hp_ne with ⟨C, hrare, hep, hmid⟩
    exact mem_biUnion.mpr ⟨C, mem_rareFourCycles_iff.mpr hrare,
      mem_filter.mpr ⟨hp, hep, hmid⟩⟩
  have hS2_fiber : ∀ C ∈ rareFourCycles H,
      #(S₂.filter fun p ↦ p.endpoints ∈ C.diagonals ∧ p.mid ∈ C.verts) ≤ 3 := by
    intro C _
    rcases exists_edge_subset_fourCycle hfree C with ⟨e, he, he_sub⟩
    rcases card_eq_two.mp C.card_diagonals with ⟨d₁, d₂, hne, hd_eq⟩
    have hd₁_in : d₁ ∈ C.diagonals := hd_eq ▸ mem_insert_self d₁ {d₂}
    have hd₂_in : d₂ ∈ C.diagonals := hd_eq ▸ mem_insert_of_mem (mem_singleton_self d₂)
    have hverts_eq : C.verts = d₁ ∪ d₂ := by
      simp [FourCycle.verts_def, hd_eq, biUnion_insert, singleton_biUnion]
    have hdisj_d : Disjoint d₁ d₂ := C.disjoint_diagonals d₁ hd₁_in d₂ hd₂_in hne
    have hsplit : e = (e ∩ d₁) ∪ (e ∩ d₂) := by
      ext v; simp only [mem_union, mem_inter]
      exact ⟨fun hv ↦ by
        rcases mem_union.mp (hverts_eq ▸ he_sub hv) with h1 | h2
        · exact Or.inl ⟨hv, h1⟩
        · exact Or.inr ⟨hv, h2⟩, by rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv⟩
    have hsum3 : #(e ∩ d₁) + #(e ∩ d₂) = 3 := by
      rw [← card_union_of_disjoint (hdisj_d.mono inter_subset_right inter_subset_right),
        ← hsplit, H.edge_card e he]
    have haux_diag : ∀ d_e d_o : Finset V,
        C.diagonals = {d_e, d_o} → d_e ≠ d_o → d_e ⊆ e →
        #(S₂.filter fun p ↦ p.endpoints ∈ C.diagonals ∧ p.mid ∈ C.verts) ≤ 3 := by
      intro d_e d_o hC_eq hne_do hde_sub
      have hde_in : d_e ∈ C.diagonals := hC_eq ▸ mem_insert_self _ _
      have hdo_in : d_o ∈ C.diagonals := hC_eq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hve_card : #(e \ d_e) = 1 := by
        rw [card_sdiff_of_subset hde_sub, H.edge_card e he, C.card_mem_diagonals d_e hde_in]
      rcases card_eq_one.mp hve_card with ⟨v_e, hve_eq⟩
      have hve_mem : v_e ∈ e \ d_e := hve_eq ▸ mem_singleton_self v_e
      have hve_e : v_e ∈ e := (mem_sdiff.mp hve_mem).1
      have hve_not_de : v_e ∉ d_e := (mem_sdiff.mp hve_mem).2
      have hve_C : v_e ∈ C.verts := he_sub hve_e
      have he_ins : insert v_e d_e = e := by
        refine eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hve_e, hde_sub⟩) ?_
        rw [card_insert_of_notMem hve_not_de, C.card_mem_diagonals d_e hde_in, H.edge_card e he]
      have hle_erase : #(S₂.filter fun p ↦ p.endpoints ∈ C.diagonals ∧ p.mid ∈ C.verts) ≤
          #(C.verts.erase v_e) := by
        refine card_le_card_of_injOn ThreePath.mid ?_ ?_
        · intro p hp
          rcases mem_filter.mp hp with ⟨hp2, hep, hmid⟩
          refine mem_erase.mpr ⟨?_, hmid⟩
          intro hmv
          have hep_eq : p.endpoints = d_e := by
            rw [hC_eq] at hep
            rcases mem_insert.mp hep with h1 | h2
            · exact h1
            · have hep_do : p.endpoints = d_o := mem_singleton.mp h2
              have hv_do : v_e ∈ d_o := by
                have hv_mem : v_e ∈ d_e ∪ d_o := by
                  simpa [FourCycle.verts_def, hC_eq, biUnion_insert, singleton_biUnion] using hve_C
                exact (mem_union.mp hv_mem).resolve_left hve_not_de
              exact absurd (hep_do ▸ hmv ▸ hv_do) p.mid_notMem_endpoints
          have hp_verts_e : p.verts = e := by
            rw [ThreePath.verts_def, hmv, hep_eq, he_ins]
          exact (mem_filter.mp hp2).2 (hp_verts_e.symm ▸ he)
        · intro p₁ hp₁ p₂ hp₂ hmid_eq
          rcases mem_filter.mp hp₁ with ⟨_, hep₁, hmid₁⟩
          rcases mem_filter.mp hp₂ with ⟨_, hep₂, hmid₂⟩
          have hep_of_mid : ∀ p : ThreePath H,
              p.endpoints ∈ C.diagonals → p.mid ∈ C.verts →
              p.endpoints = if p.mid ∈ d_e then d_o else d_e := by
            intro p hep hmid
            rw [hC_eq] at hep
            have hmid_u : p.mid ∈ d_e ∪ d_o := by
              simpa [FourCycle.verts_def, hC_eq, biUnion_insert, singleton_biUnion] using hmid
            split_ifs with hmd
            · rcases mem_insert.mp hep with h1 | h2
              · exact absurd (h1 ▸ hmd) p.mid_notMem_endpoints
              · exact mem_singleton.mp h2
            · rcases mem_insert.mp hep with h1 | h2
              · exact h1
              · have hep_do : p.endpoints = d_o := mem_singleton.mp h2
                exact absurd (hep_do ▸ (mem_union.mp hmid_u).resolve_left hmd)
                  p.mid_notMem_endpoints
          exact ThreePath.ext hmid_eq (by
            rw [hep_of_mid p₁ hep₁ hmid₁, hep_of_mid p₂ hep₂ hmid₂, hmid_eq])
      calc #(S₂.filter fun p ↦ p.endpoints ∈ C.diagonals ∧ p.mid ∈ C.verts)
          ≤ #(C.verts.erase v_e) := hle_erase
        _ = 3 := by rw [card_erase_of_mem hve_C, C.card_verts]
    by_cases h1 : 2 ≤ #(e ∩ d₁)
    · have hd1_sub : d₁ ⊆ e :=
        (eq_of_subset_of_card_le inter_subset_right
          (by rw [C.card_mem_diagonals d₁ hd₁_in]; exact h1)) ▸ inter_subset_left
      exact haux_diag d₁ d₂ hd_eq hne hd1_sub
    · have h2 : 2 ≤ #(e ∩ d₂) := by omega
      have hd2_sub : d₂ ⊆ e :=
        (eq_of_subset_of_card_le inter_subset_right
          (by rw [C.card_mem_diagonals d₂ hd₂_in]; exact h2)) ▸ inter_subset_left
      exact haux_diag d₂ d₁ (hd_eq.trans (pair_comm d₁ d₂)) hne.symm hd2_sub
  have hS2_le : #S₂ ≤ 18 * #H.edges := by
    calc #S₂
        ≤ #((rareFourCycles H).biUnion fun C ↦
            S₂.filter fun p ↦ p.endpoints ∈ C.diagonals ∧ p.mid ∈ C.verts) :=
          card_le_card hS2_sub
      _ ≤ ∑ C ∈ rareFourCycles H,
            #(S₂.filter fun p ↦ p.endpoints ∈ C.diagonals ∧ p.mid ∈ C.verts) := card_biUnion_le
      _ ≤ ∑ _C ∈ rareFourCycles H, 3 := sum_le_sum hS2_fiber
      _ = 3 * #(rareFourCycles H) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * (6 * #H.edges) := Nat.mul_le_mul_left 3 (card_rareFourCycles_le_six_mul hfree)
      _ = 18 * #H.edges := by ring
  omega

end NonGoodPaths

/-! ### Lemma 5 (`lem:cross-one`, `main.tex` lines 184–211) -/

section CrossBlockOneGood

private lemma crossBlock_contra_of_eq {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {p q : ThreePath H} (hp : p.IsGood)
    {B₁ B₂ : Block H} (hBne : B₁ ≠ B₂)
    {x y : V} (hxy : x ≠ y)
    (hep_q : q.endpoints = {x, y}) (hep_p : p.endpoints = {x, y})
    (huv_ne : p.mid ≠ q.mid)
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ B₁.edges) (he₂ : e₂ ∈ B₂.edges)
    (hx_e1 : x ∈ e₁) (hv_e1 : q.mid ∈ e₁)
    (hy_e2 : y ∈ e₂) (hv_e2 : q.mid ∈ e₂)
    (hu_e1 : p.mid ∈ e₁) : False := by
  classical
  have hum_not_q : p.mid ∉ q.verts := by
    rw [ThreePath.mem_verts_iff, not_or, hep_q]
    refine ⟨huv_ne, fun hmem ↦ p.mid_notMem_endpoints (hep_p ▸ hmem)⟩
  have hadj_q_u : ∀ w ∈ q.endpoints, H.primalGraph.Adj p.mid w := by
    intro w hw
    exact p.adj_endpoints w (hep_p ▸ hep_q ▸ hw)
  let C := FourCycle.ofPathAndVert q p.mid hum_not_q hadj_q_u
  have hC_rare : C.IsRare := by
    rw [FourCycle.isRare_iff]
    rintro ⟨d, hd, g₁, hg₁, g₂, hg₂, hg_ne, hdg₁, hdg₂⟩
    rw [FourCycle.ofPathAndVert_diagonals] at hd
    rw [mem_induce_edges_iff, FourCycle.ofPathAndVert_verts] at hg₁ hg₂
    have hCv : insert p.mid q.verts = {x, y, q.mid, p.mid} := by
      rw [ThreePath.verts_def, hep_q]
      ext w; simp only [mem_insert, mem_singleton]; tauto
    rcases mem_insert.mp hd with rfl | hd
    · have hsub_or : ∀ g : Finset V, g ∈ H.edges → g ⊆ {x, y, q.mid, p.mid} →
          q.endpoints ⊆ g → g = {x, y, q.mid} ∨ g = {x, y, p.mid} := by
        intro g hg_edge hg_sub hdg
        have hxq_not : q.mid ∉ ({x, y} : Finset V) := hep_q ▸ q.mid_notMem_endpoints
        have hxp_not : p.mid ∉ ({x, y} : Finset V) := hep_p ▸ p.mid_notMem_endpoints
        have hg_mem_or : q.mid ∈ g ∨ p.mid ∈ g := by
          by_contra hnone
          rw [not_or] at hnone
          have hg2 : g ⊆ {x, y} := by
            intro w hw
            have hw4 := hg_sub hw
            simp only [mem_insert, mem_singleton] at hw4
            rcases hw4 with rfl | rfl | rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton_self _)
            · exact absurd hw hnone.1
            · exact absurd hw hnone.2
          have h3 : 3 ≤ 2 := by
            calc 3 = #g := (H.edge_card g hg_edge).symm
              _ ≤ #({x, y} : Finset V) := card_le_card hg2
              _ = 2 := card_pair hxy
          omega
        rcases hg_mem_or with hqg | hpg
        · have hx_qm : x ≠ q.mid := fun h ↦ hxq_not (by rw [← h]; exact mem_insert_self _ _)
          have hy_qm : y ≠ q.mid := fun h ↦
            hxq_not (by rw [← h]; exact mem_insert_of_mem (mem_singleton_self _))
          left
          refine (eq_of_subset_of_card_le ?_ ?_).symm
          · intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact hdg (hep_q ▸ mem_insert_self _ _)
            · exact hdg (hep_q ▸ mem_insert_of_mem (mem_singleton_self _))
            · exact hqg
          · rw [card_insert_of_notMem (by simp [hxy, hx_qm]), card_pair hy_qm,
              H.edge_card g hg_edge]
        · have hx_pm : x ≠ p.mid := fun h ↦ hxp_not (by rw [← h]; exact mem_insert_self _ _)
          have hy_pm : y ≠ p.mid := fun h ↦
            hxp_not (by rw [← h]; exact mem_insert_of_mem (mem_singleton_self _))
          right
          refine (eq_of_subset_of_card_le ?_ ?_).symm
          · intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact hdg (hep_q ▸ mem_insert_self _ _)
            · exact hdg (hep_q ▸ mem_insert_of_mem (mem_singleton_self _))
            · exact hpg
          · rw [card_insert_of_notMem (by simp [hxy, hx_pm]), card_pair hy_pm,
              H.edge_card g hg_edge]
      have hg1_or := hsub_or g₁ hg₁.1 (hCv ▸ hg₁.2) hdg₁
      have hg2_or := hsub_or g₂ hg₂.1 (hCv ▸ hg₂.2) hdg₂
      have hp_verts_eq : p.verts = {x, y, p.mid} := by
        rw [ThreePath.verts_def, hep_p]
        ext w; simp only [mem_insert, mem_singleton]; tauto
      have hp_not_edge : ({x, y, p.mid} : Finset V) ∉ H.edges := by
        rw [← hp_verts_eq]; exact (ThreePath.isGood_iff.mp hp).1
      rcases hg1_or with rfl | rfl <;> rcases hg2_or with rfl | rfl
      · exact hg_ne rfl
      · exact hp_not_edge hg₂.1
      · exact hp_not_edge hg₁.1
      · exact hp_not_edge hg₁.1
    · rw [mem_singleton.mp hd] at hdg₁ hdg₂
      have hsub_or : ∀ g : Finset V, g ∈ H.edges → g ⊆ {x, y, q.mid, p.mid} →
          ({q.mid, p.mid} : Finset V) ⊆ g → g = {q.mid, p.mid, x} ∨ g = {q.mid, p.mid, y} := by
        intro g hg_edge hg_sub hdg
        have hx_not : x ∉ ({q.mid, p.mid} : Finset V) := by
          intro hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact q.mid_notMem_endpoints (hep_q ▸ mem_insert_self _ _)
          · exact p.mid_notMem_endpoints (hep_p ▸ mem_insert_self _ _)
        have hy_not : y ∉ ({q.mid, p.mid} : Finset V) := by
          intro hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact q.mid_notMem_endpoints (hep_q ▸ mem_insert_of_mem (mem_singleton_self _))
          · exact p.mid_notMem_endpoints (hep_p ▸ mem_insert_of_mem (mem_singleton_self _))
        have hg_mem_or : x ∈ g ∨ y ∈ g := by
          by_contra hnone
          rw [not_or] at hnone
          have hg2 : g ⊆ {q.mid, p.mid} := by
            intro w hw
            have hw4 := hg_sub hw
            simp only [mem_insert, mem_singleton] at hw4
            rcases hw4 with rfl | rfl | rfl | rfl
            · exact absurd hw hnone.1
            · exact absurd hw hnone.2
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton_self _)
          have h3 : 3 ≤ 2 := by
            calc 3 = #g := (H.edge_card g hg_edge).symm
              _ ≤ #({q.mid, p.mid} : Finset V) := card_le_card hg2
              _ = 2 := card_pair huv_ne.symm
          omega
        rcases hg_mem_or with hxg | hyg
        · have hqx : q.mid ≠ x := fun h ↦ hx_not (by rw [← h]; exact mem_insert_self _ _)
          have hpx : p.mid ≠ x := fun h ↦
            hx_not (by rw [← h]; exact mem_insert_of_mem (mem_singleton_self _))
          left
          refine (eq_of_subset_of_card_le ?_ ?_).symm
          · intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact hdg (mem_insert_self _ _)
            · exact hdg (mem_insert_of_mem (mem_singleton_self _))
            · exact hxg
          · rw [card_insert_of_notMem (by simp [huv_ne.symm, hqx]), card_pair hpx,
              H.edge_card g hg_edge]
        · have hqy : q.mid ≠ y := fun h ↦ hy_not (by rw [← h]; exact mem_insert_self _ _)
          have hpy : p.mid ≠ y := fun h ↦
            hy_not (by rw [← h]; exact mem_insert_of_mem (mem_singleton_self _))
          right
          refine (eq_of_subset_of_card_le ?_ ?_).symm
          · intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact hdg (mem_insert_self _ _)
            · exact hdg (mem_insert_of_mem (mem_singleton_self _))
            · exact hyg
          · rw [card_insert_of_notMem (by simp [huv_ne.symm, hqy]), card_pair hpy,
              H.edge_card g hg_edge]
      have hg1_or := hsub_or g₁ hg₁.1 (hCv ▸ hg₁.2) hdg₁
      have hg2_or := hsub_or g₂ hg₂.1 (hCv ▸ hg₂.2) hdg₂
      have hy_e_mem : ({q.mid, p.mid, y} : Finset V) ∈ H.edges := by
        rcases hg1_or with rfl | rfl <;> rcases hg2_or with rfl | rfl
        · exact absurd rfl hg_ne
        · exact hg₂.1
        · exact hg₁.1
        · exact hg₁.1
      have hB1_eq : B₁ = blockOf H hy_e_mem := block_eq_of_pair_subset he₁
        (self_mem_blockOf_edges hy_e_mem) huv_ne.symm hv_e1 hu_e1
        (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
      have hy_ne_q : q.mid ≠ y := fun h ↦
        q.mid_notMem_endpoints (hep_q ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hB2_eq : blockOf H hy_e_mem = B₂ := block_eq_of_pair_subset
        (self_mem_blockOf_edges hy_e_mem) he₂ hy_ne_q
        (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        hv_e2 hy_e2
      exact hBne (hB1_eq.trans hB2_eq)
  have hnot : ¬ p.IsGood := by
    rw [ThreePath.isGood_iff]
    intro hgood
    apply hgood.2
    refine ⟨C, hC_rare, ?_, ?_⟩
    · simp [C, hep_p, hep_q]
    · exact FourCycle.mem_verts_iff.mpr ⟨{q.mid, p.mid},
        by simp [C], mem_insert_of_mem (mem_singleton_self _)⟩
  exact hnot hp

private lemma mid_eq_of_isGood_of_isCrossBlock {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4))
    {p q : ThreePath H} (hp : p.IsGood) (hq : q.IsCrossBlock)
    (hep : p.endpoints = q.endpoints) :
    p.mid = q.mid := by
  classical
  by_contra huv
  rcases ThreePath.isCrossBlock_iff.mp hq with
    ⟨B₁, B₂, hBne, x, hxq, y, hyq, hxy, hadj₁, hadj₂⟩
  have hep_q : q.endpoints = {x, y} :=
    (eq_of_subset_of_card_le
      (fun z hz ↦ by
        rcases mem_insert.mp hz with rfl | hz
        · exact hxq
        · exact mem_singleton.mp hz ▸ hyq)
      (by rw [card_pair hxy, q.card_endpoints])).symm
  have hep_p : p.endpoints = {x, y} := hep.trans hep_q
  rcases Block.shadowGraph_adj.mp hadj₁ with ⟨_, e₁, he₁, hv_e1, hx_e1⟩
  rcases Block.shadowGraph_adj.mp hadj₂ with ⟨_, e₂, he₂, hv_e2, hy_e2⟩
  rcases primalGraph_adj.mp (p.adj_endpoints x (hep_p ▸ mem_insert_self x {y})) with
    ⟨_, h₁, hh₁, hu_h1, hx_h1⟩
  rcases primalGraph_adj.mp
      (p.adj_endpoints y (hep_p ▸ mem_insert_of_mem (mem_singleton_self y))) with
    ⟨_, h₂, hh₂, hu_h2, hy_h2⟩
  have hh_ne : h₁ ≠ h₂ := by
    rintro rfl
    have hsub : ({x, y, p.mid} : Finset V) ⊆ h₁ := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hxp : x ≠ p.mid := fun h ↦ p.mid_notMem_endpoints (hep_p ▸ h ▸ mem_insert_self _ _)
    have hyp : y ≠ p.mid := fun h ↦
      p.mid_notMem_endpoints (hep_p ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hc3 : #({x, y, p.mid} : Finset V) = 3 := by
      rw [card_insert_of_notMem (by simp [hxy, hxp]), card_pair hyp]
    have hEq : ({x, y, p.mid} : Finset V) = h₁ :=
      eq_of_subset_of_card_le hsub (by rw [H.edge_card h₁ hh₁, hc3])
    have hp_verts : p.verts = h₁ := by
      rw [ThreePath.verts_def, hep_p, ← hEq]
      ext z; simp only [mem_insert, mem_singleton]; tauto
    exact (ThreePath.isGood_iff.mp hp).1 (hp_verts.symm ▸ hh₁)
  have he_ne : e₁ ≠ e₂ := fun hEq ↦ hBne (Block.eq_of_mem_edges he₁ (hEq ▸ he₂))
  have hxp : x ≠ p.mid := fun h ↦ p.mid_notMem_endpoints (hep_p ▸ h ▸ mem_insert_self _ _)
  have hyp : y ≠ p.mid := fun h ↦
    p.mid_notMem_endpoints (hep_p ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hxq_ne : x ≠ q.mid := fun h ↦ q.mid_notMem_endpoints (hep_q ▸ h ▸ mem_insert_self _ _)
  have hyq_ne : y ≠ q.mid := fun h ↦
    q.mid_notMem_endpoints (hep_q ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hh1_ne_e2 : h₁ ≠ e₂ := edge_ne_of_four_distinct hh₁ hxp hxy hxq_ne hyp.symm huv hyq_ne
    hx_h1 hu_h1 hy_e2 hv_e2
  have hh2_ne_e1 : h₂ ≠ e₁ := edge_ne_of_four_distinct hh₂ hyp hxy.symm hyq_ne hxp.symm huv hxq_ne
    hy_h2 hu_h2 hx_e1 hv_e1
  by_cases hhe1 : h₁ = e₁
  · exact crossBlock_contra_of_eq hp hBne hxy hep_q hep_p huv he₁ he₂ hx_e1 hv_e1 hy_e2 hv_e2
      (hhe1 ▸ hu_h1)
  · by_cases hhe2 : h₂ = e₂
    · exact crossBlock_contra_of_eq hp hBne.symm hxy.symm
        (hep_q.trans (pair_comm x y)) (hep_p.trans (pair_comm x y)) huv
        he₂ he₁ hy_e2 hv_e2 hx_e1 hv_e1 (hhe2 ▸ hu_h2)
    · exact false_of_bergeC4 hfree hxq_ne hxy hxp hyq_ne.symm (Ne.symm huv) hyp
        (B₁.edges_subset he₁) (B₂.edges_subset he₂) hh₂ hh₁
        he_ne hh2_ne_e1.symm (Ne.symm hhe1) (Ne.symm hhe2) hh1_ne_e2.symm hh_ne.symm
        hx_e1 hv_e1 hv_e2 hy_e2 hy_h2 hu_h2 hu_h1 hx_h1

/-- **Lemma 5** (`\ref{lem:cross-one}`): if `ep ∈ crossBlockEndpointPairs H`, there is at most `1`
good $3$-vertex path in $G = \partial H$ with endpoints `ep`. -/
theorem card_goodPaths_endpoints_eq_le_one_of_mem_crossBlockEndpointPairs {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4))
    {ep : Finset V} (hep : ep ∈ crossBlockEndpointPairs H) :
    #((goodPaths H).filter fun p ↦ p.endpoints = ep) ≤ 1 := by
  rcases mem_crossBlockEndpointPairs_iff.mp hep with ⟨q, hq, hq_ep⟩
  rw [Finset.card_le_one]
  intro p₁ hp₁ p₂ hp₂
  rcases mem_filter.mp hp₁ with ⟨hp₁_g, hep₁⟩
  rcases mem_filter.mp hp₂ with ⟨hp₂_g, hep₂⟩
  have hm₁ : p₁.mid = q.mid :=
    mid_eq_of_isGood_of_isCrossBlock hfree (mem_goodPaths_iff.mp hp₁_g) hq (hep₁.trans hq_ep.symm)
  have hm₂ : p₂.mid = q.mid :=
    mid_eq_of_isGood_of_isCrossBlock hfree (mem_goodPaths_iff.mp hp₂_g) hq (hep₂.trans hq_ep.symm)
  exact ThreePath.ext (hm₁.trans hm₂.symm) (hep₁.trans hep₂.symm)

end CrossBlockOneGood

/-! ### Lemma 6 (`lem:DQ`) and `\eqref{eq:upperPQ}` (`main.tex` lines 215–240) -/

section CrossBlockDAndUpperPQ

private lemma fourCycle_isRare_of_two_crossBlock {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {p₀ p : ThreePath H}
    (hp₀ : p₀.IsCrossBlock) (hp : p.IsCrossBlock)
    (hep : p.endpoints = p₀.endpoints) (hne_mid : p.mid ≠ p₀.mid) :
    let hw : p.mid ∉ p₀.verts := by
      rw [ThreePath.mem_verts_iff, not_or]
      exact ⟨hne_mid, fun hmem ↦ p.mid_notMem_endpoints (hep ▸ hmem)⟩
    let hadj : ∀ u ∈ p₀.endpoints, H.primalGraph.Adj p.mid u :=
      fun u hu ↦ p.adj_endpoints u (hep ▸ hu)
    (FourCycle.ofPathAndVert p₀ p.mid hw hadj).IsRare := by
  classical
  intro hw hadj
  rw [FourCycle.isRare_iff]
  rintro ⟨d, hd, g₁, hg₁, g₂, hg₂, hg_ne, hdg₁, hdg₂⟩
  rcases ThreePath.isCrossBlock_iff.mp hp₀ with
    ⟨B₁, B₂, hBne, x, hxq, y, hyq, hxy, hadj₁, hadj₂⟩
  have hep₀ : p₀.endpoints = {x, y} :=
    (eq_of_subset_of_card_le
      (fun z hz ↦ by
        rcases mem_insert.mp hz with rfl | hz
        · exact hxq
        · exact mem_singleton.mp hz ▸ hyq)
      (by rw [card_pair hxy, p₀.card_endpoints])).symm
  rcases Block.shadowGraph_adj.mp hadj₁ with ⟨_, e₁, he₁, hv_e1, hx_e1⟩
  rcases Block.shadowGraph_adj.mp hadj₂ with ⟨_, e₂, he₂, hv_e2, hy_e2⟩
  rw [FourCycle.ofPathAndVert_diagonals] at hd
  rw [mem_induce_edges_iff, FourCycle.ofPathAndVert_verts] at hg₁ hg₂
  have hCv : insert p.mid p₀.verts = {x, y, p₀.mid, p.mid} := by
    rw [ThreePath.verts_def, hep₀]
    ext w; simp only [mem_insert, mem_singleton]; tauto
  have hnot_cross : ∀ (q : ThreePath H) {Bq₁ Bq₂ : Block H}, Bq₁ ≠ Bq₂ →
      ∀ {u₁ u₂ : V}, u₁ ≠ u₂ → q.endpoints = {u₁, u₂} →
      ∀ {eq₁ eq₂ : Finset V}, eq₁ ∈ Bq₁.edges → eq₂ ∈ Bq₂.edges →
      q.mid ∈ eq₁ → u₁ ∈ eq₁ → q.mid ∈ eq₂ → u₂ ∈ eq₂ →
      ({u₁, u₂, q.mid} : Finset V) ∉ H.edges := by
    intro q Bq₁ Bq₂ hBqne u₁ u₂ _ hqep eq₁ eq₂ heq1 heq2 hqm1 hu1 hqm2 hu2 hmem
    have hqu1 : u₁ ≠ q.mid := fun h ↦ q.mid_notMem_endpoints (hqep ▸ h ▸ mem_insert_self _ _)
    have hqu2 : u₂ ≠ q.mid := fun h ↦
      q.mid_notMem_endpoints (hqep ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
    have h1 : Bq₁ = blockOf H hmem := block_eq_of_pair_subset heq1 (self_mem_blockOf_edges hmem)
      hqu1 hu1 hqm1 (mem_insert_self _ _)
      (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have h2 : blockOf H hmem = Bq₂ := block_eq_of_pair_subset (self_mem_blockOf_edges hmem) heq2
      hqu2 (mem_insert_of_mem (mem_insert_self _ _))
      (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hu2 hqm2
    exact hBqne (h1.trans h2)
  have hnot_p0 : ({x, y, p₀.mid} : Finset V) ∉ H.edges :=
    hnot_cross p₀ hBne hxy hep₀ he₁ he₂ hv_e1 hx_e1 hv_e2 hy_e2
  have hnot_p : ({x, y, p.mid} : Finset V) ∉ H.edges := by
    rcases ThreePath.isCrossBlock_iff.mp hp with
      ⟨Bp₁, Bp₂, hBpne, x', hx', y', hy', hx'y', hadj'₁, hadj'₂⟩
    have hep' : p.endpoints = {x', y'} :=
      (eq_of_subset_of_card_le
        (fun z hz ↦ by
          rcases mem_insert.mp hz with rfl | hz
          · exact hx'
          · exact mem_singleton.mp hz ▸ hy')
        (by rw [card_pair hx'y', p.card_endpoints])).symm
    rcases Block.shadowGraph_adj.mp hadj'₁ with ⟨_, ep₁, hep1, hvp1, hxp1⟩
    rcases Block.shadowGraph_adj.mp hadj'₂ with ⟨_, ep₂, hep2, hvp2, hyp2⟩
    have hset_eq : ({x, y, p.mid} : Finset V) = {x', y', p.mid} := by
      have hxy_eq : ({x, y} : Finset V) = {x', y'} := by rw [← hep₀, ← hep, hep']
      ext w; simp only [mem_insert, mem_singleton]
      have hwx := congrArg (w ∈ ·) hxy_eq
      simp only [mem_insert, mem_singleton] at hwx
      tauto
    rw [hset_eq]
    exact hnot_cross p hBpne hx'y' hep' hep1 hep2 hvp1 hxp1 hvp2 hyp2
  rcases mem_insert.mp hd with rfl | hd
  · have hsub_or : ∀ g : Finset V, g ∈ H.edges → g ⊆ {x, y, p₀.mid, p.mid} →
        p₀.endpoints ⊆ g → g = {x, y, p₀.mid} ∨ g = {x, y, p.mid} := by
      intro g hg_edge hg_sub hdg
      have hx0 : p₀.mid ∉ ({x, y} : Finset V) := hep₀ ▸ p₀.mid_notMem_endpoints
      have hxp : p.mid ∉ ({x, y} : Finset V) := hep₀ ▸ hep ▸ p.mid_notMem_endpoints
      have hg_mem_or : p₀.mid ∈ g ∨ p.mid ∈ g := by
        by_contra hnone
        rw [not_or] at hnone
        have hg2 : g ⊆ {x, y} := by
          intro w hw
          have hw4 := hg_sub hw
          simp only [mem_insert, mem_singleton] at hw4
          rcases hw4 with rfl | rfl | rfl | rfl
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_singleton_self _)
          · exact absurd hw hnone.1
          · exact absurd hw hnone.2
        have h3 : 3 ≤ 2 := by
          calc 3 = #g := (H.edge_card g hg_edge).symm
            _ ≤ #({x, y} : Finset V) := card_le_card hg2
            _ = 2 := card_pair hxy
        omega
      rcases hg_mem_or with hq0 | hp1
      · have hx_p0 : x ≠ p₀.mid := fun h ↦ hx0 (by rw [← h]; exact mem_insert_self _ _)
        have hy_p0 : y ≠ p₀.mid := fun h ↦
          hx0 (by rw [← h]; exact mem_insert_of_mem (mem_singleton_self _))
        left
        refine (eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact hdg (hep₀ ▸ mem_insert_self _ _)
          · exact hdg (hep₀ ▸ mem_insert_of_mem (mem_singleton_self _))
          · exact hq0
        · rw [card_insert_of_notMem (by simp [hxy, hx_p0]), card_pair hy_p0, H.edge_card g hg_edge]
      · have hx_p : x ≠ p.mid := fun h ↦ hxp (by rw [← h]; exact mem_insert_self _ _)
        have hy_p : y ≠ p.mid := fun h ↦
          hxp (by rw [← h]; exact mem_insert_of_mem (mem_singleton_self _))
        right
        refine (eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact hdg (hep₀ ▸ mem_insert_self _ _)
          · exact hdg (hep₀ ▸ mem_insert_of_mem (mem_singleton_self _))
          · exact hp1
        · rw [card_insert_of_notMem (by simp [hxy, hx_p]), card_pair hy_p, H.edge_card g hg_edge]
    rcases hsub_or g₁ hg₁.1 (hCv ▸ hg₁.2) hdg₁ with rfl | rfl <;>
      rcases hsub_or g₂ hg₂.1 (hCv ▸ hg₂.2) hdg₂ with rfl | rfl
    · exact hg_ne rfl
    · exact hnot_p hg₂.1
    · exact hnot_p hg₁.1
    · exact hnot_p hg₁.1
  · rw [mem_singleton.mp hd] at hdg₁ hdg₂
    have hsub_or : ∀ g : Finset V, g ∈ H.edges → g ⊆ {x, y, p₀.mid, p.mid} →
        ({p₀.mid, p.mid} : Finset V) ⊆ g →
        g = {p₀.mid, p.mid, x} ∨ g = {p₀.mid, p.mid, y} := by
      intro g hg_edge hg_sub hdg
      have hx_not : x ∉ ({p₀.mid, p.mid} : Finset V) := by
        intro hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact p₀.mid_notMem_endpoints (hep₀ ▸ mem_insert_self _ _)
        · exact p.mid_notMem_endpoints (hep ▸ hep₀ ▸ mem_insert_self _ _)
      have hy_not : y ∉ ({p₀.mid, p.mid} : Finset V) := by
        intro hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact p₀.mid_notMem_endpoints (hep₀ ▸ mem_insert_of_mem (mem_singleton_self _))
        · exact p.mid_notMem_endpoints (hep ▸ hep₀ ▸ mem_insert_of_mem (mem_singleton_self _))
      have hg_mem_or : x ∈ g ∨ y ∈ g := by
        by_contra hnone
        rw [not_or] at hnone
        have hg2 : g ⊆ {p₀.mid, p.mid} := by
          intro w hw
          have hw4 := hg_sub hw
          simp only [mem_insert, mem_singleton] at hw4
          rcases hw4 with rfl | rfl | rfl | rfl
          · exact absurd hw hnone.1
          · exact absurd hw hnone.2
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_singleton_self _)
        have h3 : 3 ≤ 2 := by
          calc 3 = #g := (H.edge_card g hg_edge).symm
            _ ≤ #({p₀.mid, p.mid} : Finset V) := card_le_card hg2
            _ = 2 := card_pair hne_mid.symm
        omega
      rcases hg_mem_or with hxg | hyg
      · have hp0x : p₀.mid ≠ x := fun h ↦ hx_not (by rw [← h]; exact mem_insert_self _ _)
        have hpx : p.mid ≠ x := fun h ↦
          hx_not (by rw [← h]; exact mem_insert_of_mem (mem_singleton_self _))
        left
        refine (eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact hdg (mem_insert_self _ _)
          · exact hdg (mem_insert_of_mem (mem_singleton_self _))
          · exact hxg
        · rw [card_insert_of_notMem (by simp [hne_mid.symm, hp0x]), card_pair hpx,
            H.edge_card g hg_edge]
      · have hp0y : p₀.mid ≠ y := fun h ↦ hy_not (by rw [← h]; exact mem_insert_self _ _)
        have hpy : p.mid ≠ y := fun h ↦
          hy_not (by rw [← h]; exact mem_insert_of_mem (mem_singleton_self _))
        right
        refine (eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact hdg (mem_insert_self _ _)
          · exact hdg (mem_insert_of_mem (mem_singleton_self _))
          · exact hyg
        · rw [card_insert_of_notMem (by simp [hne_mid.symm, hp0y]), card_pair hpy,
            H.edge_card g hg_edge]
    have hx_e_mem : ({p₀.mid, p.mid, x} : Finset V) ∈ H.edges := by
      rcases hsub_or g₁ hg₁.1 (hCv ▸ hg₁.2) hdg₁ with rfl | rfl <;>
        rcases hsub_or g₂ hg₂.1 (hCv ▸ hg₂.2) hdg₂ with rfl | rfl
      · exact absurd rfl hg_ne
      · exact hg₁.1
      · exact hg₂.1
      · exact absurd rfl hg_ne
    have hy_e_mem : ({p₀.mid, p.mid, y} : Finset V) ∈ H.edges := by
      rcases hsub_or g₁ hg₁.1 (hCv ▸ hg₁.2) hdg₁ with rfl | rfl <;>
        rcases hsub_or g₂ hg₂.1 (hCv ▸ hg₂.2) hdg₂ with rfl | rfl
      · exact absurd rfl hg_ne
      · exact hg₂.1
      · exact hg₁.1
      · exact absurd rfl hg_ne
    have hxq : p₀.mid ≠ x := fun h ↦
      p₀.mid_notMem_endpoints (hep₀ ▸ h ▸ mem_insert_self _ _)
    have hyq' : p₀.mid ≠ y := fun h ↦
      p₀.mid_notMem_endpoints (hep₀ ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hB1_eq : B₁ = blockOf H hx_e_mem := block_eq_of_pair_subset he₁
      (self_mem_blockOf_edges hx_e_mem) hxq hv_e1 hx_e1
      (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hBx_y : blockOf H hx_e_mem = blockOf H hy_e_mem := block_eq_of_pair_subset
      (self_mem_blockOf_edges hx_e_mem) (self_mem_blockOf_edges hy_e_mem) hne_mid.symm
      (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
      (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
    have hB2_eq : blockOf H hy_e_mem = B₂ := block_eq_of_pair_subset
      (self_mem_blockOf_edges hy_e_mem) he₂ hyq'
      (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      hv_e2 hy_e2
    exact hBne (hB1_eq.trans (hBx_y.trans hB2_eq))

/-- **Lemma 6** (`\ref{lem:DQ}`): $D \ge Q - 12m$ (equivalently $Q \le D + 12m$). -/
theorem crossBlockPathCount_le_crossBlockEndpointCard_add_twelve_mul {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4)) :
    crossBlockPathCount H ≤ crossBlockEndpointCard H + 12 * #H.edges := by
  classical
  let rep : ∀ ep ∈ crossBlockEndpointPairs H, ThreePath H := fun ep hep ↦
    (mem_crossBlockEndpointPairs_iff.mp hep).choose
  have hrep_cb : ∀ ep hep, (rep ep hep).IsCrossBlock := fun ep hep ↦
    (mem_crossBlockEndpointPairs_iff.mp hep).choose_spec.1
  have hrep_ep : ∀ ep hep, (rep ep hep).endpoints = ep := fun ep hep ↦
    (mem_crossBlockEndpointPairs_iff.mp hep).choose_spec.2
  let R : Finset (ThreePath H) :=
    (crossBlockEndpointPairs H).attach.image fun ep ↦ rep ep.1 ep.2
  have hR_sub : R ⊆ crossBlockPaths H := by
    intro p hp
    rcases mem_image.mp hp with ⟨⟨ep, hep⟩, _, rfl⟩
    exact mem_crossBlockPaths_iff.mpr (hrep_cb ep hep)
  have hR_card : #R = crossBlockEndpointCard H := by
    dsimp only [R]
    rw [crossBlockEndpointCard_def, card_image_of_injective]
    · exact card_attach
    · intro ⟨ep₁, hep₁⟩ ⟨ep₂, hep₂⟩ hEq
      dsimp only at hEq
      have h12 : ep₁ = ep₂ := by
        rw [← hrep_ep ep₁ hep₁, ← hrep_ep ep₂ hep₂, hEq]
      exact Subtype.ext h12
  let extra := crossBlockPaths H \ R
  have hsplit : #(crossBlockPaths H) = #R + #extra := by
    dsimp only [extra]
    rw [← card_sdiff_add_card_inter (crossBlockPaths H) R, inter_eq_right.mpr hR_sub, add_comm]
  have hextra_prop : ∀ p ∈ extra, ∃ C ∈ rareFourCycles H,
      ∃ hep : p.endpoints ∈ crossBlockEndpointPairs H,
        C.diagonals = {p.endpoints, {(rep p.endpoints hep).mid, p.mid}} := by
    intro p hp
    have hpcb : p.IsCrossBlock := mem_crossBlockPaths_iff.mp (mem_sdiff.mp hp).1
    have hp_not_R : p ∉ R := (mem_sdiff.mp hp).2
    have hep : p.endpoints ∈ crossBlockEndpointPairs H :=
      mem_crossBlockEndpointPairs_iff.mpr ⟨p, hpcb, rfl⟩
    let p₀ := rep p.endpoints hep
    have hp₀_cb : p₀.IsCrossBlock := hrep_cb p.endpoints hep
    have hp₀_ep : p₀.endpoints = p.endpoints := hrep_ep p.endpoints hep
    have hne : p₀ ≠ p :=
      fun h ↦ hp_not_R (h ▸ mem_image.mpr ⟨⟨p.endpoints, hep⟩, mem_attach _ _, rfl⟩)
    have hne_mid : p.mid ≠ p₀.mid := by
      intro hmid
      exact hne (ThreePath.ext hmid.symm hp₀_ep)
    have hw : p.mid ∉ p₀.verts := by
      rw [ThreePath.mem_verts_iff, not_or]
      exact ⟨hne_mid, fun hmem ↦ p.mid_notMem_endpoints (hp₀_ep ▸ hmem)⟩
    have hadj : ∀ u ∈ p₀.endpoints, H.primalGraph.Adj p.mid u :=
      fun u hu ↦ p.adj_endpoints u (hp₀_ep ▸ hu)
    let C := FourCycle.ofPathAndVert p₀ p.mid hw hadj
    have hCrare : C.IsRare := fourCycle_isRare_of_two_crossBlock hp₀_cb hpcb hp₀_ep.symm hne_mid
    exact ⟨C, mem_rareFourCycles_iff.mpr hCrare, hep, by simp [C, p₀, hp₀_ep]⟩
  have hrep_eq : ∀ {ep₁ ep₂ : Finset V} (h₁ : ep₁ ∈ crossBlockEndpointPairs H)
      (h₂ : ep₂ ∈ crossBlockEndpointPairs H), ep₁ = ep₂ → rep ep₁ h₁ = rep ep₂ h₂ := by
    rintro ep _ h₁ h₂ rfl
    rfl
  let fiber : FourCycle H → Finset (ThreePath H) := fun C ↦
    extra.filter fun p ↦ ∃ hep : p.endpoints ∈ crossBlockEndpointPairs H,
      C.diagonals = {p.endpoints, {(rep p.endpoints hep).mid, p.mid}}
  have hcover : extra ⊆ (rareFourCycles H).biUnion fiber := by
    intro p hp
    rcases hextra_prop p hp with ⟨C, hCrare, hep, hCeq⟩
    exact mem_biUnion.mpr ⟨C, hCrare, mem_filter.mpr ⟨hp, hep, hCeq⟩⟩
  have hfiber_le : ∀ C ∈ rareFourCycles H, #(fiber C) ≤ 2 := by
    intro C _
    rw [← C.card_diagonals]
    refine card_le_card_of_injOn ThreePath.endpoints ?_ ?_
    · intro p hp
      rcases mem_filter.mp hp with ⟨_, _, hCeq⟩
      exact hCeq ▸ mem_insert_self _ _
    · intro p₁ hp₁ p₂ hp₂ hEp
      rcases mem_filter.mp hp₁ with ⟨hp₁_ex, hep₁, hC₁⟩
      rcases mem_filter.mp hp₂ with ⟨hp₂_ex, hep₂, hC₂⟩
      let m₀ := (rep p₁.endpoints hep₁).mid
      have hm₀_eq : (rep p₂.endpoints hep₂).mid = m₀ :=
        congrArg ThreePath.mid (hrep_eq hep₁ hep₂ hEp).symm
      have hC₂' : C.diagonals = {p₁.endpoints, {m₀, p₂.mid}} := by
        rw [hC₂, hEp, hm₀_eq]
      have hdiag_mem : ({m₀, p₁.mid} : Finset V) ∈ C.diagonals :=
        hC₁ ▸ mem_insert_of_mem (mem_singleton_self _)
      rw [hC₂'] at hdiag_mem
      have hdiag_eq : ({m₀, p₁.mid} : Finset V) = {m₀, p₂.mid} := by
        rcases mem_insert.mp hdiag_mem with hEq | hEq
        · exfalso
          have hm₀_in : m₀ ∈ p₁.endpoints := hEq ▸ mem_insert_self _ _
          have hnot := (rep p₁.endpoints hep₁).mid_notMem_endpoints
          rw [hrep_ep p₁.endpoints hep₁] at hnot
          exact hnot hm₀_in
        · exact mem_singleton.mp hEq
      have hp₁_mem : p₁.mid ∈ ({m₀, p₂.mid} : Finset V) :=
        hdiag_eq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hmid_eq : p₁.mid = p₂.mid := by
        rcases mem_insert.mp hp₁_mem with hEq | hEq
        · exfalso
          have hp₁_R : p₁ ∈ R := by
            refine mem_image.mpr ⟨⟨p₁.endpoints, hep₁⟩, mem_attach _ _, ?_⟩
            exact ThreePath.ext hEq.symm (hrep_ep p₁.endpoints hep₁)
          exact (mem_sdiff.mp hp₁_ex).2 hp₁_R
        · exact mem_singleton.mp hEq
      exact ThreePath.ext hmid_eq hEp
  have hextra_le : #extra ≤ 12 * #H.edges := by
    calc #extra
        ≤ #((rareFourCycles H).biUnion fiber) := card_le_card hcover
      _ ≤ ∑ C ∈ rareFourCycles H, #(fiber C) := card_biUnion_le
      _ ≤ ∑ _C ∈ rareFourCycles H, 2 := sum_le_sum hfiber_le
      _ = 2 * #(rareFourCycles H) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * (6 * #H.edges) := Nat.mul_le_mul_left 2 (card_rareFourCycles_le_six_mul hfree)
      _ = 12 * #H.edges := by ring
  rw [← card_crossBlockPaths_eq_crossBlockPathCount, hsplit, hR_card]
  exact Nat.add_le_add_left hextra_le _

/-- Upper bound combining Lemmas 2 and 5: the number of good paths plus $D$ is at most
$2 \binom{n}{2}$. -/
theorem card_goodPaths_add_crossBlockEndpointCard_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4)) :
    #(goodPaths H) + crossBlockEndpointCard H ≤ 2 * (Fintype.card V).choose 2 := by
  classical
  let pairs : Finset (Finset V) := (univ : Finset V).powersetCard 2
  let fiber : Finset V → Finset (ThreePath H) := fun ep ↦
    (goodPaths H).filter fun p ↦ p.endpoints = ep
  have hpart : goodPaths H = pairs.biUnion fiber := by
    ext p
    simp only [mem_biUnion, mem_filter, pairs, fiber, mem_powersetCard, subset_univ, true_and]
    exact ⟨fun hp ↦ ⟨p.endpoints, p.card_endpoints, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩
  have hdisj : (pairs : Set (Finset V)).PairwiseDisjoint fiber := by
    intro ep₁ _ ep₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    exact (mem_filter.mp hp₁).2.symm.trans (mem_filter.mp hp₂).2
  have hgood_sum : #(goodPaths H) = ∑ ep ∈ pairs, #(fiber ep) := by
    rw [hpart, card_biUnion hdisj]
  have hD_sub : crossBlockEndpointPairs H ⊆ pairs := crossBlockEndpointPairs_subset_powersetCard H
  have hsum_split : ∑ ep ∈ pairs, #(fiber ep) =
      (∑ ep ∈ crossBlockEndpointPairs H, #(fiber ep)) +
      (∑ ep ∈ pairs \ crossBlockEndpointPairs H, #(fiber ep)) := by
    rw [← sum_sdiff hD_sub, add_comm]
  rw [hgood_sum, hsum_split, crossBlockEndpointCard_def]
  have h1 : #(crossBlockEndpointPairs H) + ∑ ep ∈ crossBlockEndpointPairs H, #(fiber ep) ≤
      2 * #(crossBlockEndpointPairs H) := by
    calc #(crossBlockEndpointPairs H) + ∑ ep ∈ crossBlockEndpointPairs H, #(fiber ep)
        = ∑ ep ∈ crossBlockEndpointPairs H, (1 + #(fiber ep)) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ _ep ∈ crossBlockEndpointPairs H, 2 := sum_le_sum fun ep hep ↦ by
          have := card_goodPaths_endpoints_eq_le_one_of_mem_crossBlockEndpointPairs hfree hep
          dsimp only [fiber]
          omega
      _ = 2 * #(crossBlockEndpointPairs H) := by rw [sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ ep ∈ pairs \ crossBlockEndpointPairs H, #(fiber ep) ≤
      2 * #(pairs \ crossBlockEndpointPairs H) := by
    calc ∑ ep ∈ pairs \ crossBlockEndpointPairs H, #(fiber ep)
        ≤ ∑ _ep ∈ pairs \ crossBlockEndpointPairs H, 2 := sum_le_sum fun ep _ ↦
          card_goodPaths_endpoints_eq_le_two hfree ep
      _ = 2 * #(pairs \ crossBlockEndpointPairs H) := by rw [sum_const, smul_eq_mul, mul_comm]
  have hcard_pairs : #pairs = (Fintype.card V).choose 2 := by
    rw [← card_univ, card_powersetCard]
  calc (∑ ep ∈ crossBlockEndpointPairs H, #(fiber ep) +
          ∑ ep ∈ pairs \ crossBlockEndpointPairs H, #(fiber ep)) +
          #(crossBlockEndpointPairs H)
      = (#(crossBlockEndpointPairs H) + ∑ ep ∈ crossBlockEndpointPairs H, #(fiber ep)) +
          ∑ ep ∈ pairs \ crossBlockEndpointPairs H, #(fiber ep) := by ring
    _ ≤ 2 * #(crossBlockEndpointPairs H) + 2 * #(pairs \ crossBlockEndpointPairs H) :=
        Nat.add_le_add h1 h2
    _ = 2 * (#(crossBlockEndpointPairs H) + #(pairs \ crossBlockEndpointPairs H)) := by ring
    _ = 2 * #pairs := by
        rw [add_comm #(crossBlockEndpointPairs H), card_sdiff_add_card_eq_card hD_sub]
    _ = 2 * (Fintype.card V).choose 2 := by rw [hcard_pairs]

/-- **Equation `\eqref{eq:upperPQ}`**: $P + Q \le n^2 + 33m$ for every Berge-$C_4$-free
`3`-uniform hypergraph on `n` vertices with `m` hyperedges. -/
theorem pathCount_add_crossBlockPathCount_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4)) :
    pathCount H + crossBlockPathCount H ≤ (Fintype.card V) ^ 2 + 33 * #H.edges := by
  have hpart := card_goodPaths_add_card_nonGoodPaths H
  have hng := card_nonGoodPaths_le_twenty_one_mul hfree
  have hgoodD := card_goodPaths_add_crossBlockEndpointCard_le hfree
  have hDQ := crossBlockPathCount_le_crossBlockEndpointCard_add_twelve_mul hfree
  have hchoose : 2 * (Fintype.card V).choose 2 ≤ (Fintype.card V) ^ 2 := by
    rw [Nat.choose_two_right, pow_two]
    have hdiv : 2 * (Fintype.card V * (Fintype.card V - 1) / 2) ≤
        Fintype.card V * (Fintype.card V - 1) :=
      Nat.mul_div_le _ 2
    exact hdiv.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  omega

end CrossBlockDAndUpperPQ

end Papers.arxiv_2606_07126
