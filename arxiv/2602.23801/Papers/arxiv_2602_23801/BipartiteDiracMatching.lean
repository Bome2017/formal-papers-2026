module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2602_23801.ColoringDefs
public import Papers.arxiv_2602_23801.ForestDefs

import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bipartite Dirac Matchings, Leftover Color Bounds, and Matching Completion

Foundational bipartite matching machinery for Section 3 of `arXiv:2602.23801v1` (*Colour diversity
in spanning structures under Dirac-type conditions* by Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
Wang, and Zhifei Yan): submatching extraction and cardinality bounds, Dirac's theorem for balanced
bipartite graphs, leftover-color neighborhood bounds for color-maximal near-perfect matchings, and
the greedy edge-swap matching-completion lemma.

## Main declarations

- **Submatching and cardinality API**: `submatchingOfEdgeSet`,
  `isMatching_verts_ncard_eq_two_mul_edgeSet`,
  `isMatching_edgeSet_ncard_le_of_isBalancedBipartite`, `exists_submatching_ncard_eq`,
  `exists_submatching_drop_one_colorCount_gt`.
- **Dirac matching existence**: `exists_isPerfectMatching_of_isBalancedBipartite_dirac`,
  `exists_isMatching_ncard_eq_of_isBalancedBipartite_dirac`.
- **Leftover-color bounds**: `bipartiteMatchingLeftoverColors`, `bipartiteMatchingUncovered`,
  `IsMaxColorMatching`, `coloredNeighbors_leftover_subset_verts`,
  `le_ncard_coloredNeighbors_leftover`.
- **Matching completion**: `exists_isPerfectMatching_inter_card_ge_nat`,
  `exists_isPerfectMatching_inter_card_ge_of_dirac`, `exists_isPerfectMatching_inter_card_ge`.

## Source correspondence

- Section 3.1 (`\label{prop:matching}`, `\label{eq:|N_{C_0}(v, V(M))|}`):
  `exists_isPerfectMatching_of_isBalancedBipartite_dirac`,
  `exists_isMatching_ncard_eq_of_isBalancedBipartite_dirac`,
  `coloredNeighbors_leftover_subset_verts`, `le_ncard_coloredNeighbors_leftover`.
- Section 3.2 (matching-completion lemma):
  `exists_isPerfectMatching_inter_card_ge_of_dirac`, `exists_isPerfectMatching_inter_card_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

/-! ### 1. Submatching Extraction and Matching Cardinality API -/

section Submatching
variable {V α : Type*} {G : SimpleGraph V}

/-- The submatching obtained by restricting `M` to the edges lying in `E` and their endpoints. -/
def submatchingOfEdgeSet (M : G.Subgraph) (E : Set (Sym2 V)) : G.Subgraph where
  verts := {v | ∃ w, s(v, w) ∈ M.edgeSet ∩ E}
  Adj u v := s(u, v) ∈ M.edgeSet ∩ E
  adj_sub h := M.adj_sub h.1
  edge_vert h := ⟨_, h⟩
  symm.symm _ _ h := by simpa [Sym2.eq_swap] using h

lemma submatchingOfEdgeSet_def (M : G.Subgraph) (E : Set (Sym2 V)) :
    submatchingOfEdgeSet M E = {
      verts := {v | ∃ w, s(v, w) ∈ M.edgeSet ∩ E}, Adj := fun u v ↦ s(u, v) ∈ M.edgeSet ∩ E,
      adj_sub := fun h ↦ M.adj_sub h.1, edge_vert := fun h ↦ ⟨_, h⟩,
      symm := ⟨fun _ _ h ↦ by simpa [Sym2.eq_swap] using h⟩ } := (rfl)

@[simp] theorem mem_submatchingOfEdgeSet_verts {M : G.Subgraph} {E : Set (Sym2 V)} {v : V} :
    v ∈ (submatchingOfEdgeSet M E).verts ↔ ∃ w, s(v, w) ∈ M.edgeSet ∩ E := Iff.rfl

@[simp, grind =] theorem submatchingOfEdgeSet_adj {M : G.Subgraph} {E : Set (Sym2 V)} {u v : V} :
    (submatchingOfEdgeSet M E).Adj u v ↔ s(u, v) ∈ M.edgeSet ∩ E := Iff.rfl

@[simp] theorem submatchingOfEdgeSet_edgeSet (M : G.Subgraph) (E : Set (Sym2 V)) :
    (submatchingOfEdgeSet M E).edgeSet = M.edgeSet ∩ E := by ext e; induction e using Sym2.ind; rfl

theorem submatchingOfEdgeSet_edgeSet_of_subset {M : G.Subgraph} {E : Set (Sym2 V)}
    (hE : E ⊆ M.edgeSet) : (submatchingOfEdgeSet M E).edgeSet = E := by
  rw [submatchingOfEdgeSet_edgeSet, Set.inter_eq_right.mpr hE]

theorem submatchingOfEdgeSet_le (M : G.Subgraph) (E : Set (Sym2 V)) :
    submatchingOfEdgeSet M E ≤ M := ⟨fun _ ⟨_, hw⟩ ↦ M.edge_vert hw.1, fun _ _ h ↦ h.1⟩

theorem submatchingOfEdgeSet_verts_eq_biUnion (M : G.Subgraph) (E : Set (Sym2 V)) :
    (submatchingOfEdgeSet M E).verts = ⋃ e ∈ M.edgeSet ∩ E, (e : Set V) := by
  ext v; constructor
  · rintro ⟨w, hw⟩; exact Set.mem_iUnion₂.mpr ⟨s(v, w), hw, Sym2.mem_mk_left v w⟩
  · intro hv; obtain ⟨e, he, hve⟩ := Set.mem_iUnion₂.mp hv
    induction e using Sym2.ind with | h a b =>
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    exacts [⟨b, he⟩, ⟨a, by simpa [Sym2.eq_swap] using he⟩]

theorem isMatching_submatchingOfEdgeSet {M : G.Subgraph} (hM : M.IsMatching)
    (E : Set (Sym2 V)) : (submatchingOfEdgeSet M E).IsMatching := by
  intro v ⟨w, hw⟩; have h₁ : M.Adj v w := hw.1
  exact ⟨w, hw, fun w' hw' ↦ hM.eq_of_adj_left (show M.Adj v w' from hw'.1) h₁⟩

theorem verts_submatchingOfEdgeSet_sdiff {M : G.Subgraph} (hM : M.IsMatching) {E : Set (Sym2 V)}
    (hE : E ⊆ M.edgeSet) :
    (submatchingOfEdgeSet M (M.edgeSet \ E)).verts = M.verts \ ⋃ e ∈ E, (e : Set V) := by
  ext v; constructor
  · rintro ⟨w, hwM, hwE⟩; refine ⟨M.edge_vert hwM, fun hvU ↦ ?_⟩
    obtain ⟨e, he, hve⟩ := Set.mem_iUnion₂.mp hvU
    induction e using Sym2.ind with | h a b =>
    have heM : M.Adj a b := Subgraph.mem_edgeSet.mp (hE he)
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · obtain rfl := hM.eq_of_adj_left hwM heM; exact hwE.2 he
    · obtain rfl := hM.eq_of_adj_left hwM heM.symm; rw [Sym2.eq_swap] at hwE; exact hwE.2 he
  · rintro ⟨hvM, hvU⟩; obtain ⟨w, hw, _⟩ := hM hvM
    exact ⟨w, hw, hw, fun hwE ↦ hvU (Set.mem_iUnion₂.mpr ⟨s(v, w), hwE, Sym2.mem_mk_left v w⟩)⟩

theorem disjoint_verts_submatchingOfEdgeSet_sdiff {M H : G.Subgraph} (hM : M.IsMatching)
    (hH : H.IsMatching) (hHM : H ≤ M) :
    Disjoint H.verts (submatchingOfEdgeSet M (M.edgeSet \ H.edgeSet)).verts := by
  rw [verts_submatchingOfEdgeSet_sdiff hM (Subgraph.edgeSet_mono hHM), Set.disjoint_left]
  intro v hvH hvS; obtain ⟨w, hw, _⟩ := hH hvH
  exact hvS.2 (Set.mem_iUnion₂.mpr ⟨s(v, w), hw, Sym2.mem_mk_left v w⟩)

theorem isMatching_sup_of_disjoint_verts {M₁ M₂ : G.Subgraph} (h₁ : M₁.IsMatching)
    (h₂ : M₂.IsMatching) (hDisj : Disjoint M₁.verts M₂.verts) : (M₁ ⊔ M₂).IsMatching :=
  h₁.sup h₂ (hDisj.mono M₁.support_subset_verts M₂.support_subset_verts)

theorem disjoint_edgeSet_of_disjoint_verts {H₁ H₂ : G.Subgraph}
    (hDisj : Disjoint H₁.verts H₂.verts) : Disjoint H₁.edgeSet H₂.edgeSet := by
  rw [Set.disjoint_left]; intro e he₁ he₂; induction e using Sym2.ind
  exact Set.disjoint_left.mp hDisj (H₁.edge_vert he₁) (H₂.edge_vert he₂)

theorem edgeSet_ncard_sup_of_disjoint_verts [Finite V] {H₁ H₂ : G.Subgraph}
    (hDisj : Disjoint H₁.verts H₂.verts) :
    (H₁ ⊔ H₂).edgeSet.ncard = H₁.edgeSet.ncard + H₂.edgeSet.ncard := by
  rw [Subgraph.edgeSet_sup]
  exact Set.ncard_union_eq (disjoint_edgeSet_of_disjoint_verts hDisj) (Set.toFinite _)
    (Set.toFinite _)

/-- For any matching `M` on a finite graph, `M.verts.ncard = 2 * M.edgeSet.ncard`. -/
theorem isMatching_verts_ncard_eq_two_mul_edgeSet [Finite V] {M : G.Subgraph} (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  let E := (Set.toFinite M.edgeSet).toFinset
  have hVerts : M.verts = (E.biUnion Sym2.toFinset : Set V) := by
    ext v; simp only [E, Finset.coe_biUnion, Set.Finite.coe_toFinset, Set.mem_iUnion,
      Finset.mem_coe, Sym2.mem_toFinset]
    refine ⟨fun hv ↦ let ⟨w, hw, _⟩ := hM hv; ⟨s(v, w), hw, Sym2.mem_mk_left v w⟩, ?_⟩
    rintro ⟨e, he, hve⟩; induction e using Sym2.ind with | h a b =>
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    exacts [M.edge_vert he, M.edge_vert (Subgraph.mem_edgeSet.mp he).symm]
  have hDisj : (E : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, Finset.disjoint_left]; intro v hv₁ hv₂
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at he₁ he₂
    induction e₁ using Sym2.ind with | h a₁ b₁ =>
    induction e₂ using Sym2.ind with | h a₂ b₂ =>
    have h₁ : M.Adj a₁ b₁ := he₁; have h₂ : M.Adj a₂ b₂ := he₂
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
    exacts [hne (by rw [hM.eq_of_adj_left h₁ h₂]),
      hne (by rw [hM.eq_of_adj_left h₁ h₂.symm, Sym2.eq_swap]),
      hne (by rw [hM.eq_of_adj_left h₁.symm h₂, Sym2.eq_swap]),
      hne (by rw [hM.eq_of_adj_left h₁.symm h₂.symm])]
  have hTwo : ∀ e ∈ E, e.toFinset.card = 2 := fun e he ↦ Sym2.card_toFinset_of_not_isDiag e
    (G.not_isDiag_of_mem_edgeSet (M.edgeSet_subset ((Set.Finite.mem_toFinset _).mp he)))
  rw [hVerts, Set.ncard_coe_finset, Finset.card_biUnion hDisj, Finset.sum_congr rfl hTwo,
    Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, mul_comm]

/-- For a matching `M` in a bipartite graph with bipartition `(X, Y)`, the intersections
`M.verts ∩ X` and `M.verts ∩ Y` both have cardinality `M.edgeSet.ncard`. -/
theorem isMatching_ncard_inter_eq_edgeSet {M : G.Subgraph} (hM : M.IsMatching)
    {X Y : Set V} (hBip : G.IsBipartiteWith X Y) :
    (M.verts ∩ X).ncard = M.edgeSet.ncard ∧ (M.verts ∩ Y).ncard = M.edgeSet.ncard := by
  classical
  have aux : ∀ {A B : Set V}, G.IsBipartiteWith A B →
      (M.verts ∩ A).ncard = M.edgeSet.ncard := fun {A B} hAB ↦ by
    let f : ↥(M.verts ∩ A) → ↥M.edgeSet := fun ⟨v, hvM, _⟩ ↦
      ⟨s(v, (hM hvM).choose), (hM hvM).choose_spec.1⟩
    have hfBij : Function.Bijective f := by
      refine ⟨fun ⟨v₁, hv₁M, hv₁A⟩ ⟨v₂, hv₂M, hv₂A⟩ heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · have hSym : s(v₁, (hM hv₁M).choose) = s(v₂, (hM hv₂M).choose) := congrArg Subtype.val heq
        rw [Sym2.eq_iff] at hSym
        rcases hSym with ⟨rfl, _⟩ | ⟨rfl, hv₂Eq⟩
        · rfl
        · have hwB := hAB.mem_of_mem_adj hv₁A (M.adj_sub (hM hv₁M).choose_spec.1)
          exact False.elim (Set.disjoint_left.mp hAB.disjoint hv₂A (hv₂Eq ▸ hwB))
      · induction e using Sym2.ind with | h a b =>
        have hadj : M.Adj a b := Subgraph.mem_edgeSet.mp he
        rcases hAB.mem_of_adj (M.adj_sub hadj) with ⟨haA, _⟩ | ⟨_, hbA⟩
        · refine ⟨⟨a, M.edge_vert hadj, haA⟩, Subtype.ext ?_⟩
          dsimp [f]; rw [((hM (M.edge_vert hadj)).choose_spec.2 b hadj).symm]
        · refine ⟨⟨b, M.edge_vert hadj.symm, hbA⟩, Subtype.ext ?_⟩
          dsimp [f]; rw [((hM (M.edge_vert hadj.symm)).choose_spec.2 a hadj.symm).symm,
            Sym2.eq_swap]
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr (Equiv.ofBijective f hfBij)
  exact ⟨aux hBip, aux hBip.symm⟩

/-- Any matching in a finite balanced bipartite graph of part size `n` has at most `n` edges. -/
theorem isMatching_edgeSet_ncard_le_of_isBalancedBipartite [Finite V] {M : G.Subgraph}
    (hM : M.IsMatching) {n : ℕ} (hBal : IsBalancedBipartite G n) : M.edgeSet.ncard ≤ n := by
  obtain ⟨X, Y, _, hBip, hX, _⟩ := isBalancedBipartite_iff.mp hBal
  rw [← (isMatching_ncard_inter_eq_edgeSet hM hBip).1, ← hX]
  exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite X)

/-- Every perfect matching in a balanced bipartite graph of part size `n` has `n` edges. -/
theorem isPerfectMatching_edgeSet_ncard_eq {M : G.Subgraph} (hM : M.IsPerfectMatching)
    {n : ℕ} (hBal : IsBalancedBipartite G n) : M.edgeSet.ncard = n := by
  obtain ⟨X, Y, _, hBip, hX, _⟩ := isBalancedBipartite_iff.mp hBal
  rw [← (isMatching_ncard_inter_eq_edgeSet hM.1 hBip).1, hM.2.verts_eq_univ, Set.univ_inter, hX]

/-- A matching with `n` edges in a balanced bipartite graph of part size `n` is perfect. -/
theorem isPerfectMatching_of_isMatching_edgeSet_ncard_eq [Finite V] {M : G.Subgraph} {n : ℕ}
    (hBal : IsBalancedBipartite G n) (hM : M.IsMatching) (hCard : M.edgeSet.ncard = n) :
    M.IsPerfectMatching := by
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨hM, Subgraph.isSpanning_iff.mpr ((Set.eq_univ_iff_ncard _).mpr ?_)⟩
  rw [isMatching_verts_ncard_eq_two_mul_edgeSet hM, hCard, Nat.card_eq_fintype_card, hBal.card_eq]

/-- Any matching `M₀` with at least `k` edges contains a submatching `M ≤ M₀` with `k` edges. -/
theorem exists_submatching_ncard_eq {M₀ : G.Subgraph} (hM₀ : M₀.IsMatching) {k : ℕ}
    (hk : k ≤ M₀.edgeSet.ncard) :
    ∃ M : G.Subgraph, M ≤ M₀ ∧ M.IsMatching ∧ M.edgeSet.ncard = k := by
  obtain ⟨E, hEM, hEcard⟩ := Set.exists_subset_card_eq hk
  exact ⟨submatchingOfEdgeSet M₀ E, submatchingOfEdgeSet_le M₀ E,
    isMatching_submatchingOfEdgeSet hM₀ E,
    by rw [submatchingOfEdgeSet_edgeSet_of_subset hEM, hEcard]⟩

/-- A non-rainbow matching of size `m + 1` has a submatching of size `m` with the same color
count. -/
theorem exists_submatching_drop_one_of_not_isRainbow [Finite V] {M'' : G.Subgraph}
    (hM'' : M''.IsMatching) {χ : G.EdgeLabeling α} {m : ℕ} (hCard : M''.edgeSet.ncard = m + 1)
    (hNot : ¬ IsRainbowSubgraph M'' χ) :
    ∃ M' : G.Subgraph, M' ≤ M'' ∧ M'.IsMatching ∧ M'.edgeSet.ncard = m ∧
      subgraphColorCount M' χ = subgraphColorCount M'' χ := by
  rw [isRainbowSubgraph_iff] at hNot; push Not at hNot
  obtain ⟨e₁, e₂, he₁, he₂, hCol, hne⟩ := hNot
  let M' := submatchingOfEdgeSet M'' (M''.edgeSet \ {(e₁ : Sym2 V)})
  have hM'le : M' ≤ M'' := submatchingOfEdgeSet_le _ _
  have hM'card : M'.edgeSet.ncard = m := by
    have := Set.ncard_sdiff_singleton_add_one he₁ (Set.toFinite M''.edgeSet)
    rw [submatchingOfEdgeSet_edgeSet_of_subset Set.sdiff_subset]; omega
  have hColEq : subgraphColorSet M' χ = subgraphColorSet M'' χ := by
    refine (subgraphColorSet_mono_le χ hM'le).antisymm fun c hc ↦ ?_
    obtain ⟨e, he, rfl⟩ := mem_subgraphColorSet_iff.mp hc
    by_cases hEq : (e : Sym2 V) = (e₁ : Sym2 V)
    · refine mem_subgraphColorSet_iff.mpr ⟨e₂, ?_, (Subtype.ext hEq ▸ hCol).symm⟩
      rw [submatchingOfEdgeSet_edgeSet_of_subset Set.sdiff_subset]
      exact ⟨he₂, fun h ↦ hne (Subtype.ext h).symm⟩
    · exact mem_subgraphColorSet_iff.mpr ⟨e, by simp [M', he, hEq], rfl⟩
  exact ⟨M', hM'le, isMatching_submatchingOfEdgeSet hM'' _, hM'card,
    by simp [subgraphColorCount_def, hColEq]⟩

/-- If `M''` is a matching of size `m + 1` with strictly more colors than `M`, and
`subgraphColorCount M χ < m`, then deleting one edge from `M''` yields a matching of size `m`
that still has strictly more colors than `M`. -/
theorem exists_submatching_drop_one_colorCount_gt [Finite V] {M M'' : G.Subgraph}
    (hM'' : M''.IsMatching) {χ : G.EdgeLabeling α} {m : ℕ} (hCard : M''.edgeSet.ncard = m + 1)
    (hLtM : subgraphColorCount M χ < m) (hGt : subgraphColorCount M χ < subgraphColorCount M'' χ) :
    ∃ M' : G.Subgraph, M' ≤ M'' ∧ M'.IsMatching ∧ M'.edgeSet.ncard = m ∧
      subgraphColorCount M χ < subgraphColorCount M' χ := by
  by_cases hRain : IsRainbowSubgraph M'' χ
  · obtain ⟨M', hM'le, hM'm, hM'card⟩ := exists_submatching_ncard_eq hM'' (by omega : m ≤ _)
    have hRain' : IsRainbowSubgraph M' χ := hRain.mono (Subgraph.edgeSet_mono hM'le)
    exact ⟨M', hM'le, hM'm, hM'card, by rwa [← hM'card, ← hRain'.colorCount_eq] at hLtM⟩
  · obtain ⟨M', hM'le, hM'm, hM'card, hEq⟩ :=
      exists_submatching_drop_one_of_not_isRainbow hM'' hCard hRain
    exact ⟨M', hM'le, hM'm, hM'card, hEq ▸ hGt⟩

end Submatching

/-! ### 2. Dirac's Matching Theorem for Balanced Bipartite Graphs -/

section DiracBipartite
variable {V : Type*}

/-- **Dirac's theorem for bipartite matchings**: every finite balanced bipartite graph on `2n`
vertices with minimum degree at least `n / 2` contains a perfect matching. -/
theorem exists_isPerfectMatching_of_isBalancedBipartite_dirac [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hBal : IsBalancedBipartite G n)
    (hDeg : ∀ v : V, n ≤ 2 * G.degree v) : ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨X, Y, _, hBip, hX, hY⟩ := isBalancedBipartite_iff.mp hBal
  have hHall : ∀ S ⊆ X, S.ncard ≤ (⋃ v ∈ S, G.neighborSet v).ncard := fun S hSX ↦ by
    by_cases hEmpty : S = ∅
    · simp [hEmpty]
    · by_cases hSmall : 2 * S.ncard ≤ n + 1
      · obtain ⟨x, hxS⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
        have hLe : S.ncard ≤ G.degree x := by have := hDeg x; omega
        rw [← G.ncard_neighborSet] at hLe
        exact hLe.trans (Set.ncard_le_ncard (Set.subset_biUnion_of_mem hxS) (Set.toFinite _))
      · have hYSub : Y ⊆ ⋃ v ∈ S, G.neighborSet v := fun y hyY ↦ by
          have hDisjNot : ¬ Disjoint (G.neighborSet y) S := fun hDisj ↦ by
            have hCard1 := Set.ncard_le_ncard
              (Set.subset_sdiff.mpr ⟨isBipartiteWith_neighborSet_subset' hBip hyY, hDisj⟩)
              (Set.toFinite _)
            have hDiff := Set.ncard_sdiff_add_ncard_of_subset hSX (Set.toFinite X)
            rw [G.ncard_neighborSet] at hCard1; have := hDeg y; omega
          obtain ⟨x, hxN, hxS⟩ := Set.not_disjoint_iff.mp hDisjNot
          exact Set.mem_iUnion₂.mpr ⟨x, hxS, hxN.symm⟩
        exact (hX ▸ Set.ncard_le_ncard hSX (Set.toFinite X)).trans
          (hY ▸ Set.ncard_le_ncard hYSub (Set.toFinite _))
  obtain ⟨M, hXM, hM⟩ := G.exists_isMatching_of_forall_ncard_le hBip hHall
  refine ⟨M, hM, Subgraph.isSpanning_iff.mpr ((Set.eq_univ_iff_ncard _).mpr ?_)⟩
  have hMcard : M.edgeSet.ncard = n := by
    rw [← (isMatching_ncard_inter_eq_edgeSet hM hBip).1, Set.inter_eq_right.mpr hXM, hX]
  rw [isMatching_verts_ncard_eq_two_mul_edgeSet hM, hMcard, Nat.card_eq_fintype_card, hBal.card_eq]

/-- Any finite balanced bipartite graph of part size `n` with minimum degree at least `n / 2`
contains a matching of size `k` for every `k ≤ n`. -/
theorem exists_isMatching_ncard_eq_of_isBalancedBipartite_dirac [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n k : ℕ} (hBal : IsBalancedBipartite G n)
    (hDeg : ∀ v : V, n ≤ 2 * G.degree v) (hk : k ≤ n) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k := by
  obtain ⟨M₀, hM₀⟩ := exists_isPerfectMatching_of_isBalancedBipartite_dirac G hBal hDeg
  have ⟨M, _, hMm, hMc⟩ := exists_submatching_ncard_eq hM₀.1
    (isPerfectMatching_edgeSet_ncard_eq hM₀ hBal ▸ hk)
  exact ⟨M, hMm, hMc⟩

end DiracBipartite

/-! ### 3. Leftover Colors, Uncovered Vertices, and Max-Color Matching Bounds -/

section LeftoverBounds
variable {V α : Type*}

/-- Leftover colors `C₀ = allColorSet G χ \ subgraphColorSet M χ` not appearing in `M`. -/
def bipartiteMatchingLeftoverColors (G : SimpleGraph V) (M : G.Subgraph)
    (χ : G.EdgeLabeling α) : Set α := allColorSet G χ \ subgraphColorSet M χ

lemma bipartiteMatchingLeftoverColors_def (G : SimpleGraph V) (M : G.Subgraph)
    (χ : G.EdgeLabeling α) :
    bipartiteMatchingLeftoverColors G M χ = allColorSet G χ \ subgraphColorSet M χ := (rfl)

@[simp, grind =] theorem mem_bipartiteMatchingLeftoverColors_iff {G : SimpleGraph V}
    {M : G.Subgraph} {χ : G.EdgeLabeling α} {c : α} :
    c ∈ bipartiteMatchingLeftoverColors G M χ ↔
      c ∈ allColorSet G χ ∧ c ∉ subgraphColorSet M χ := Iff.rfl

/-- Uncovered vertices `R = V \ M.verts` outside the matching `M`. -/
def bipartiteMatchingUncovered (G : SimpleGraph V) (M : G.Subgraph) : Set V := Set.univ \ M.verts

lemma bipartiteMatchingUncovered_def (G : SimpleGraph V) (M : G.Subgraph) :
    bipartiteMatchingUncovered G M = Set.univ \ M.verts := (rfl)

@[simp, grind =] theorem mem_bipartiteMatchingUncovered_iff {G : SimpleGraph V} {M : G.Subgraph}
    {v : V} : v ∈ bipartiteMatchingUncovered G M ↔ v ∉ M.verts := by
  simp only [bipartiteMatchingUncovered_def, Set.mem_sdiff, Set.mem_univ, true_and]

theorem bipartiteMatchingUncovered_ncard_eq [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {n t : ℕ} (hBal : IsBalancedBipartite G n) (ht : t ≤ n)
    (hCard : M.edgeSet.ncard = n - t) :
    (bipartiteMatchingUncovered G M).ncard = 2 * t := by
  let _ : Fintype V := Fintype.ofFinite V
  have hSum : (bipartiteMatchingUncovered G M).ncard + M.verts.ncard = Fintype.card V := by
    rw [bipartiteMatchingUncovered_def, Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ _)
      Set.finite_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [isMatching_verts_ncard_eq_two_mul_edgeSet hM, hCard, hBal.card_eq] at hSum; omega

/-- `M` maximizes `subgraphColorCount _ χ` among matchings of size `m`. -/
def IsMaxColorMatching (G : SimpleGraph V) (χ : G.EdgeLabeling α) (m : ℕ) (M : G.Subgraph) :
    Prop := M.IsMatching ∧ M.edgeSet.ncard = m ∧
      ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard = m →
        subgraphColorCount M' χ ≤ subgraphColorCount M χ

lemma isMaxColorMatching_def (G : SimpleGraph V) (χ : G.EdgeLabeling α) (m : ℕ)
    (M : G.Subgraph) : IsMaxColorMatching G χ m M = (M.IsMatching ∧ M.edgeSet.ncard = m ∧
      ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard = m →
        subgraphColorCount M' χ ≤ subgraphColorCount M χ) := (rfl)

@[simp, grind =] theorem isMaxColorMatching_iff {G : SimpleGraph V} {χ : G.EdgeLabeling α}
    {m : ℕ} {M : G.Subgraph} :
    IsMaxColorMatching G χ m M ↔ M.IsMatching ∧ M.edgeSet.ncard = m ∧
      ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard = m →
        subgraphColorCount M' χ ≤ subgraphColorCount M χ := Iff.rfl

/-- Equation `\label{eq:N(v)inM}`: if `M` maximizes colors among `m`-edge matchings and uses
fewer than `m` colors, then for `v ∉ M.verts`, every `C₀`-neighbor of `v` lies in `M.verts`. -/
theorem coloredNeighbors_leftover_subset_verts [Finite V] {G : SimpleGraph V}
    {χ : G.EdgeLabeling α} {m : ℕ} {M : G.Subgraph} (hMax : IsMaxColorMatching G χ m M)
    (hLt : subgraphColorCount M χ < m) {v : V} (hv : v ∈ bipartiteMatchingUncovered G M) :
    coloredNeighbors G χ (bipartiteMatchingLeftoverColors G M χ) v ⊆ M.verts := by
  intro u hu; by_contra huM
  obtain ⟨hvu, hcC0⟩ := mem_coloredNeighbors_iff.mp hu
  obtain ⟨_, hcNotM⟩ := mem_bipartiteMatchingLeftoverColors_iff.mp hcC0
  have hvM : v ∉ M.verts := mem_bipartiteMatchingUncovered_iff.mp hv
  let E := G.subgraphOfAdj hvu
  have hDisj : Disjoint M.verts E.verts :=
    Set.disjoint_right.mpr fun x hx ↦ hx.elim (fun h ↦ h ▸ hvM) (fun h ↦ h ▸ huM)
  let M'' := M ⊔ E
  have hM'' : M''.IsMatching :=
    isMatching_sup_of_disjoint_verts hMax.1 (Subgraph.IsMatching.subgraphOfAdj hvu) hDisj
  have hCard : M''.edgeSet.ncard = m + 1 := by
    rw [edgeSet_ncard_sup_of_disjoint_verts hDisj, hMax.2.1, edgeSet_subgraphOfAdj,
      Set.ncard_singleton]
  have hColLt : subgraphColorCount M χ < subgraphColorCount M'' χ := by
    apply subgraphColorCount_lt_of_ssubset
    rw [Set.ssubset_iff_of_subset (subgraphColorSet_mono_le χ le_sup_left)]
    refine ⟨χ ⟨s(v, u), hvu⟩, ?_, hcNotM⟩
    rw [subgraphColorSet_sup, subgraphColorSet_subgraphOfAdj]; exact .inr rfl
  obtain ⟨M', _, hM'm, hM'card, hM'gt⟩ :=
    exists_submatching_drop_one_colorCount_gt hM'' hCard hLt hColLt
  exact absurd (hMax.2.2 M' hM'm hM'card) (not_le_of_gt hM'gt)

/-- Equation `\label{eq:|N_{C_0}(v, V(M))|}`: if `G.degree v ≥ c * n` and
`subgraphColorCount M χ ≤ c * n - 8 * t`, then `(coloredNeighbors G χ C₀ v).ncard ≥ 8 * t`. -/
theorem le_ncard_coloredNeighbors_leftover [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {χ : G.EdgeLabeling α} (hχ : G.IsProperEdgeColoring χ)
    {M : G.Subgraph} {c : ℝ} {n t : ℕ} {v : V} (hDeg : c * (n : ℝ) ≤ (G.degree v : ℝ))
    (hCol : (subgraphColorCount M χ : ℝ) ≤ c * (n : ℝ) - 8 * (t : ℝ)) :
    8 * t ≤ (coloredNeighbors G χ (bipartiteMatchingLeftoverColors G M χ) v).ncard := by
  have hBnd := ncard_neighborSet_add_inter_le hχ (finite_subgraphColorSet M χ) (fun _ h ↦ h) v
  rw [G.ncard_neighborSet, show (allColorSet G χ \ subgraphColorSet M χ) ∩ subgraphColorSet M χ =
      ∅ from by ext x; simp, Set.ncard_empty, add_zero, ← bipartiteMatchingLeftoverColors_def,
      ← subgraphColorCount_def] at hBnd
  have hLe : (G.degree v : ℝ) ≤
      ((coloredNeighbors G χ (bipartiteMatchingLeftoverColors G M χ) v).ncard : ℝ) +
      (subgraphColorCount M χ : ℝ) := by exact_mod_cast hBnd
  exact_mod_cast (by linarith : (8 * t : ℝ) ≤
    ((coloredNeighbors G χ (bipartiteMatchingLeftoverColors G M χ) v).ncard : ℝ))

end LeftoverBounds

/-! ### 4. Section 3.2 Greedy Edge-Swap Matching Completion -/

section MatchingCompletion
variable {V : Type*}

private lemma sdiff_inter_ncard_eq [Finite V] (A B : Set V) :
    (A \ B).ncard + (B ∩ A).ncard = A.ncard := by
  rw [← show A \ (B ∩ A) = A \ B from by ext x; simp]
  exact Set.ncard_sdiff_add_ncard_of_subset Set.inter_subset_right (Set.toFinite A)

private lemma exists_swap_edge_of_matching [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Set V} {n : ℕ} (hBip : G.IsBipartiteWith X Y) (hX : X.ncard = n) (hY : Y.ncard = n)
    {ε : ℝ} (hDeg : ∀ v : V, (1 / 2 + ε) * (n : ℝ) ≤ (G.degree v : ℝ))
    {M : G.Subgraph} (hM : M.IsMatching) {k : ℕ} (hk : M.edgeSet.ncard + (k + 1) = n)
    (hkEps : ((k + 1 : ℕ) : ℝ) < ε * (n : ℝ)) :
    ∃ x y a b : V, x ∈ X ∧ x ∉ M.verts ∧ y ∈ Y ∧ y ∉ M.verts ∧
      M.Adj a b ∧ a ∈ X ∧ b ∈ Y ∧ G.Adj x b ∧ G.Adj a y := by
  classical
  have ⟨hMx, hMy⟩ := isMatching_ncard_inter_eq_edgeSet hM hBip
  have hXpos : 0 < (X \ M.verts).ncard := by have := sdiff_inter_ncard_eq X M.verts; omega
  have hYdiff : (Y \ M.verts).ncard = k + 1 := by have := sdiff_inter_ncard_eq Y M.verts; omega
  obtain ⟨x, hxX, hxM⟩ := (Set.ncard_pos (Set.toFinite _)).mp hXpos
  obtain ⟨y, hyY, hyM⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (Y \ M.verts).ncard)
  let Y' := G.neighborSet x ∩ (M.verts ∩ Y)
  have hNxY : G.neighborSet x ⊆ Y := isBipartiteWith_neighborSet_subset hBip hxX
  have hY'card : (1 / 2 + ε) * (n : ℝ) - ((k + 1 : ℕ) : ℝ) ≤ (Y'.ncard : ℝ) := by
    have hSub : G.neighborSet x ⊆ Y' ∪ (Y \ M.verts) := fun z hz ↦
      if hzM : z ∈ M.verts then .inl ⟨hz, hzM, hNxY hz⟩ else .inr ⟨hNxY hz, hzM⟩
    have hBnd : G.degree x ≤ Y'.ncard + (Y \ M.verts).ncard := by
      rw [← G.ncard_neighborSet]
      exact (Set.ncard_le_ncard hSub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have hBndR : (G.degree x : ℝ) ≤ (Y'.ncard : ℝ) + ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast hYdiff ▸ hBnd
    linarith [hDeg x]
  let X' := {a ∈ M.verts ∩ X | ∃ b ∈ Y', M.Adj a b}
  have hX'eq : X'.ncard = Y'.ncard := by
    let f : ↥Y' → ↥X' := fun ⟨b, hb⟩ ↦
      let a := (hM hb.2.1).choose; have ha : M.Adj b a := (hM hb.2.1).choose_spec.1
      ⟨a, ⟨M.edge_vert ha.symm, hBip.mem_of_mem_adj' hb.2.2 (M.adj_sub ha.symm)⟩, b, hb, ha.symm⟩
    have hfBij : Function.Bijective f := by
      refine ⟨fun ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ heq ↦ Subtype.ext ?_, fun ⟨a, _, b, hbY', hab⟩ ↦ ?_⟩
      · have hEqA : (hM hb₁.2.1).choose = (hM hb₂.2.1).choose := congrArg Subtype.val heq
        exact hM.eq_of_adj_right (hM hb₁.2.1).choose_spec.1 (hEqA ▸ (hM hb₂.2.1).choose_spec.1)
      · exact ⟨⟨b, hbY'⟩, Subtype.ext ((hM hbY'.2.1).choose_spec.2 a hab.symm).symm⟩
    simpa only [Nat.card_coe_set_eq] using (Nat.card_congr (Equiv.ofBijective f hfBij)).symm
  have hInterPos : 0 < (G.neighborSet y ∩ X').ncard := by
    have hUnion : (G.neighborSet y ∪ X').ncard ≤ n := hX ▸ Set.ncard_le_ncard
      (Set.union_subset (isBipartiteWith_neighborSet_subset' hBip hyY) fun _ h ↦ h.1.2)
      (Set.toFinite X)
    have hEq :=
      Set.ncard_union_add_ncard_inter (G.neighborSet y) X' (Set.toFinite _) (Set.toFinite _)
    have h1 : ((G.neighborSet y).ncard : ℝ) + (X'.ncard : ℝ) ≤
        (n : ℝ) + ((G.neighborSet y ∩ X').ncard : ℝ) := by exact_mod_cast (by omega :
      (G.neighborSet y).ncard + X'.ncard ≤ n + (G.neighborSet y ∩ X').ncard)
    rw [G.ncard_neighborSet, hX'eq] at h1
    exact_mod_cast (by linarith [hDeg y, hkEps] : (0 : ℝ) < ((G.neighborSet y ∩ X').ncard : ℝ))
  obtain ⟨a, haNy, haX, b, hbY', hab⟩ := (Set.ncard_pos (Set.toFinite _)).mp hInterPos
  exact ⟨x, y, a, b, hxX, hxM, hyY, hyM, hab, haX.2, hbY'.2.2, hbY'.1, haNy.symm⟩

private lemma matching_completion_ind [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Set V} {n : ℕ} (hBip : G.IsBipartiteWith X Y) (hUnion : X ∪ Y = Set.univ)
    (hX : X.ncard = n) (hY : Y.ncard = n)
    {ε : ℝ} (hDeg : ∀ v : V, (1 / 2 + ε) * (n : ℝ) ≤ (G.degree v : ℝ)) :
    ∀ (k : ℕ) (M : G.Subgraph), M.IsMatching → M.edgeSet.ncard + k = n →
      ((k : ℝ) < ε * (n : ℝ)) →
      ∃ M' : G.Subgraph, M'.IsPerfectMatching ∧ M.edgeSet.ncard - k ≤ (M'.edgeSet ∩ M.edgeSet).ncard
  | 0, M, hM, hCard, _ =>
    ⟨M, isPerfectMatching_of_isMatching_edgeSet_ncard_eq
      (isBalancedBipartite_iff.mpr ⟨X, Y, hUnion, hBip, hX, hY⟩) hM (by omega), by simp⟩
  | k + 1, M, hM, hCard, hkEps => by
    obtain ⟨x, y, a, b, hxX, hxM, hyY, hyM, hab, _, _, hxb, hay⟩ :=
      exists_swap_edge_of_matching hBip hX hY hDeg hM hCard hkEps
    have hxyNe : x ≠ y := fun hEq ↦ Set.disjoint_left.mp hBip.disjoint hxX (hEq ▸ hyY)
    let M₀ := submatchingOfEdgeSet M (M.edgeSet \ {s(a, b)})
    have hM₀verts : M₀.verts = M.verts \ {a, b} := by
      rw [verts_submatchingOfEdgeSet_sdiff hM (Set.singleton_subset_iff.mpr hab)]; ext v; simp
    have hDisj₁ : Disjoint M₀.verts (G.subgraphOfAdj hxb).verts := by
      rw [hM₀verts, Set.disjoint_right]; rintro v (rfl | rfl) hv
      exacts [hxM hv.1, hv.2 (.inr rfl)]
    have hDisj₂ : Disjoint (M₀ ⊔ G.subgraphOfAdj hxb).verts (G.subgraphOfAdj hay).verts := by
      rw [Subgraph.verts_sup, subgraphOfAdj_verts, hM₀verts, Set.disjoint_right]
      rintro v (rfl | rfl) (⟨_, hna⟩ | (rfl | rfl))
      exacts [hna (.inl rfl), hxM (M.edge_vert hab), hab.ne rfl,
        hyM ‹_›, hxyNe.symm rfl, hyM (M.edge_vert hab.symm)]
    let M₁ := (M₀ ⊔ G.subgraphOfAdj hxb) ⊔ G.subgraphOfAdj hay
    have hM₁m : M₁.IsMatching := isMatching_sup_of_disjoint_verts (isMatching_sup_of_disjoint_verts
      (isMatching_submatchingOfEdgeSet hM _) (Subgraph.IsMatching.subgraphOfAdj hxb) hDisj₁)
      (Subgraph.IsMatching.subgraphOfAdj hay) hDisj₂
    have hM₀card : M₀.edgeSet.ncard + 1 = M.edgeSet.ncard := by
      rw [submatchingOfEdgeSet_edgeSet_of_subset Set.sdiff_subset,
        Set.ncard_sdiff_singleton_add_one hab (Set.toFinite _)]
    have hM₁card : M₁.edgeSet.ncard = M.edgeSet.ncard + 1 := by
      rw [edgeSet_ncard_sup_of_disjoint_verts hDisj₂, edgeSet_ncard_sup_of_disjoint_verts hDisj₁,
        edgeSet_subgraphOfAdj, edgeSet_subgraphOfAdj, Set.ncard_singleton, Set.ncard_singleton]
      omega
    obtain ⟨M', hM'p, hM'card⟩ := matching_completion_ind hBip hUnion hX hY hDeg k M₁ hM₁m
      (by omega) (lt_trans (by exact_mod_cast Nat.lt_succ_self k) hkEps)
    refine ⟨M', hM'p, ?_⟩
    have hSub : M'.edgeSet ∩ M₁.edgeSet ⊆ (M'.edgeSet ∩ M.edgeSet) ∪ {s(x, b), s(a, y)} := by
      rintro e ⟨heM', heM₁⟩
      rcases (by simpa [M₁, Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj] using heM₁ :
          e ∈ M₀.edgeSet ∪ {s(x, b)} ∪ {s(a, y)}) with (heM₀ | rfl) | rfl
      · exact .inl ⟨heM', Subgraph.edgeSet_mono (submatchingOfEdgeSet_le M _) heM₀⟩
      exacts [.inr (.inl rfl), .inr (.inr rfl)]
    have hBnd : (M'.edgeSet ∩ M₁.edgeSet).ncard ≤ (M'.edgeSet ∩ M.edgeSet).ncard + 2 :=
      (Set.ncard_le_ncard hSub (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
        (Nat.add_le_add_left ((Set.ncard_insert_le _ _).trans (by simp)) _))
    omega

/-- Natural-number form of the Section 3.2 matching-completion lemma. -/
theorem exists_isPerfectMatching_inter_card_ge_nat [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X Y : Set V} (hBip : G.IsBipartiteWith X Y) (hUnion : X ∪ Y = Set.univ)
    {n t : ℕ} (hX : X.ncard = n) (hY : Y.ncard = n) {ε : ℝ}
    (hDeg : ∀ v : V, (1 / 2 + ε) * (n : ℝ) ≤ (G.degree v : ℝ)) {M : G.Subgraph}
    (hM : M.IsMatching) (hSize : n - t ≤ M.edgeSet.ncard) (ht : (t : ℝ) < ε * (n : ℝ)) :
    ∃ M' : G.Subgraph, M'.IsPerfectMatching ∧ n - 2 * t ≤ (M'.edgeSet ∩ M.edgeSet).ncard := by
  have hLe := isMatching_edgeSet_ncard_le_of_isBalancedBipartite hM
    (isBalancedBipartite_iff.mpr ⟨X, Y, hUnion, hBip, hX, hY⟩)
  let k := n - M.edgeSet.ncard
  obtain ⟨M', hM'p, hM'c⟩ := matching_completion_ind hBip hUnion hX hY hDeg k M hM (by omega)
    (lt_of_le_of_lt (by exact_mod_cast (by omega : k ≤ t)) ht)
  exact ⟨M', hM'p, le_trans (by omega) hM'c⟩

/-- Section 3.2 matching-completion lemma (real-valued parameter `t`). -/
theorem exists_isPerfectMatching_inter_card_ge_of_dirac [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X Y : Set V} (hBip : G.IsBipartiteWith X Y) (hUnion : X ∪ Y = Set.univ)
    {n : ℕ} (hX : X.ncard = n) (hY : Y.ncard = n) {ε t : ℝ}
    (hDeg : ∀ v : V, (1 / 2 + ε) * (n : ℝ) ≤ (G.degree v : ℝ)) {M : G.Subgraph}
    (hM : M.IsMatching) (hSize : (n : ℝ) - t ≤ (M.edgeSet.ncard : ℝ))
    (ht : t < ε * (n : ℝ) / 4) :
    ∃ M' : G.Subgraph, M'.IsPerfectMatching ∧
      (n : ℝ) - 2 * t ≤ ((M'.edgeSet ∩ M.edgeSet).ncard : ℝ) := by
  have hLe := isMatching_edgeSet_ncard_le_of_isBalancedBipartite hM
    (isBalancedBipartite_iff.mpr ⟨X, Y, hUnion, hBip, hX, hY⟩)
  let k := n - M.edgeSet.ncard
  have hkLe : (k : ℝ) ≤ t := by have := Nat.cast_sub (R := ℝ) hLe; linarith
  have hkEps : (k : ℝ) < ε * (n : ℝ) := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  obtain ⟨M', hM'p, hM'c⟩ := matching_completion_ind hBip hUnion hX hY hDeg k M hM (by omega) hkEps
  refine ⟨M', hM'p, ?_⟩
  have hCast : ((n - 2 * k : ℕ) : ℝ) ≤ ((M'.edgeSet ∩ M.edgeSet).ncard : ℝ) := by exact_mod_cast
    (by omega : n - 2 * k ≤ (M'.edgeSet ∩ M.edgeSet).ncard)
  have hSub : (n : ℝ) - 2 * (k : ℝ) ≤ ((n - 2 * k : ℕ) : ℝ) := by
    cases le_total n (2 * k) with
    | inl h =>
      have hk : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h]; simp; linarith
    | inr h => rw [Nat.cast_sub h]; push_cast; linarith
  linarith

/-- Asymptotic form of the Section 3.2 matching-completion lemma (`∃ n₀`). -/
theorem exists_isPerfectMatching_inter_card_ge (ε : ℝ) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {X Y : Set V} {n : ℕ} {t : ℝ}, n₀ ≤ n → G.IsBipartiteWith X Y → X ∪ Y = Set.univ →
      X.ncard = n → Y.ncard = n → (∀ v : V, (1 / 2 + ε) * (n : ℝ) ≤ (G.degree v : ℝ)) →
      t < ε * (n : ℝ) / 4 → ∀ M : G.Subgraph, M.IsMatching →
      (n : ℝ) - t ≤ (M.edgeSet.ncard : ℝ) →
      ∃ M' : G.Subgraph, M'.IsPerfectMatching ∧
        (n : ℝ) - 2 * t ≤ ((M'.edgeSet ∩ M.edgeSet).ncard : ℝ) :=
  ⟨1, fun {_} _ G _ {_ _ _ _} _ hBip hU hX hY hDeg ht _ hM hS ↦
    exists_isPerfectMatching_inter_card_ge_of_dirac G hBip hU hX hY hDeg hM hS ht⟩

end MatchingCompletion

end Papers.arxiv_2602_23801
