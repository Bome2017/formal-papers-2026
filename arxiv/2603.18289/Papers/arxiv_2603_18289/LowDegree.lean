module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew I. Jones, Zachary Winkeler,
   "Counting Strict Gridlock on Graphs", arXiv:2603.18289, https://arxiv.org/abs/2603.18289v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18289.Defs
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Low-Degree Vertices, Edge Subdivisions, and Base-Case Recurrence

This module establishes the low-degree structural lemmas for locally-optimal $k$-colorings:
leaf and bivalent vertex color-forcing, edge-subdivision bijection and counting, the
bivalent-dense base case for both simple graphs and `NVGraph`s, and the degree-three local
recurrence.

## Main declarations

* `Papers.arxiv_2603_18289.leaf_color_eq`,
  `Papers.arxiv_2603_18289.leaf_color_eq_nv`: leaf vertices share their unique neighbor's color.
* `Papers.arxiv_2603_18289.bivalent_color_eq`,
  `Papers.arxiv_2603_18289.bivalent_adj_color_eq`,
  `Papers.arxiv_2603_18289.bivalent_color_eq_nv`,
  `Papers.arxiv_2603_18289.bivalent_adj_color_eq_nv`: bivalent vertices share their color with
  both neighbors.
* `Papers.arxiv_2603_18289.loSet_subdivideEdge_equiv`,
  `Papers.arxiv_2603_18289.loCount_subdivideEdge`,
  `Papers.arxiv_2603_18289.loCount_subdivideEdge_of_degree_eq_one`,
  `Papers.arxiv_2603_18289.NVGraph.subdivideEdge`,
  `Papers.arxiv_2603_18289.loSetNV_subdivideEdge_equiv`,
  `Papers.arxiv_2603_18289.loCountNV_subdivideEdge`,
  `Papers.arxiv_2603_18289.loCountNV_subdivideEdge_of_degree_eq_one`: edge-subdivision
  characterizations and leaf-subdivision invariance.
* `Papers.arxiv_2603_18289.bivalentNeighborCount`,
  `Papers.arxiv_2603_18289.IsBivalentDense`,
  `Papers.arxiv_2603_18289.bivalentSubgraph`,
  `Papers.arxiv_2603_18289.bivalentDense_loCount_eq_bivalentSubgraph`,
  `Papers.arxiv_2603_18289.bivalentDense_loCount_eq_pow`,
  `Papers.arxiv_2603_18289.bivalentDense_loCountNV_eq_pow`: monomial counts for bivalent-dense
  graphs and `NVGraph`s.
* `Papers.arxiv_2603_18289.subdivideTwo`,
  `Papers.arxiv_2603_18289.subdivideThree`,
  `Papers.arxiv_2603_18289.loCount_trivalent`: the trivalent vertex local recurrence.

## Source correspondence

Corresponds to Section 3.1.1 (`main.tex:180-190`), Section 3.1.2 (`main.tex:194-232`), and
Section 3.1.3 (`main.tex:236-260`) of `arXiv:2603.18289v1`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2603_18289

open SimpleGraph Finset

public section

section LeafAndBivalent

/-- A leaf vertex (degree `1`) must share the color of its unique neighbor in any locally-optimal
coloring. -/
theorem leaf_color_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] {c : V → α} (hc : IsLocallyOptimal G c)
    {v w : V} (hdeg : G.degree v = 1) (hadj : G.Adj v w) : c v = c w := by
  have hcard : (G.neighborFinset v).card = 1 := by rw [G.card_neighborFinset_eq_degree, hdeg]
  rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
  have hw_eq : w = a := by
    have hw : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hadj
    rwa [ha, Finset.mem_singleton] at hw
  have hpos : 0 < colorCount G c v (c v) := (isLocallyOptimal_iff G c |>.mp hc v).1
  rw [colorCount_def, Finset.card_pos] at hpos
  rcases hpos with ⟨u, hu⟩
  rw [Finset.mem_filter, ha, Finset.mem_singleton] at hu
  rw [← hu.2, hu.1, hw_eq]

/-- `NVGraph` variant of `leaf_color_eq`. -/
theorem leaf_color_eq_nv {V : Type*} [Fintype V] {G : NVGraph V} [DecidableRel G.voting.Adj]
    {α : Type*} [DecidableEq α] {c : V → α} (hc : IsLocallyOptimalNV G c)
    {v w : V} (hdeg : G.voting.degree v = 1) (hadj : G.voting.Adj v w) : c v = c w :=
  leaf_color_eq (isLocallyOptimalNV_iff G c |>.mp hc).1 hdeg hadj

/-- A bivalent vertex (degree `2`) must share its color with both of its distinct neighbors in
any locally-optimal coloring. -/
theorem bivalent_color_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] {c : V → α} (hc : IsLocallyOptimal G c)
    {v u w : V} (hdeg : G.degree v = 2) (huw : u ≠ w)
    (hvu : G.Adj v u) (hvw : G.Adj v w) : c u = c v ∧ c v = c w := by
  classical
  have hnbr : G.neighborFinset v = {u, w} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [mem_neighborFinset, hvu, hvw]
    · rw [Finset.card_pair huw, G.card_neighborFinset_eq_degree, hdeg]
  have hle_u : 1 ≤ colorCount G c v (c u) := by
    rw [colorCount_def, Nat.succ_le_iff, Finset.card_pos]
    exact ⟨u, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr hvu, rfl⟩⟩
  have hle_w : 1 ≤ colorCount G c v (c w) := by
    rw [colorCount_def, Nat.succ_le_iff, Finset.card_pos]
    exact ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v w).mpr hvw, rfl⟩⟩
  have hpos : 0 < colorCount G c v (c v) := (isLocallyOptimal_iff G c |>.mp hc v).1
  rw [colorCount_def, Finset.card_pos] at hpos
  rcases hpos with ⟨x, hx⟩
  rw [Finset.mem_filter, hnbr, Finset.mem_insert, Finset.mem_singleton] at hx
  have hcuw : c u = c w := by
    by_contra hne
    have hsum := colorCount_add_colorCount_ne_le_degree G c v hne
    rw [hdeg] at hsum
    rcases hx.1 with rfl | rfl
    · have hlt := (isLocallyOptimal_iff G c |>.mp hc v).2 (c w) (by rw [← hx.2]; exact Ne.symm hne)
      rw [← hx.2] at hlt; omega
    · have hlt := (isLocallyOptimal_iff G c |>.mp hc v).2 (c u) (by rw [← hx.2]; exact hne)
      rw [← hx.2] at hlt; omega
  rcases hx.1 with rfl | rfl
  · exact ⟨hx.2, hx.2.symm.trans hcuw⟩
  · exact ⟨hcuw.trans hx.2, hx.2.symm⟩

/-- Single-neighbor form of `bivalent_color_eq`: if `v` has degree `2` and is adjacent to `u`,
then `c v = c u`. -/
theorem bivalent_adj_color_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] {c : V → α} (hc : IsLocallyOptimal G c)
    {v u : V} (hdeg : G.degree v = 2) (hvu : G.Adj v u) : c v = c u := by
  have hcard : 1 < (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree, hdeg]; omega
  rcases Finset.exists_mem_ne hcard u with ⟨w, hw, hwu⟩
  exact (bivalent_color_eq hc hdeg hwu.symm hvu ((G.mem_neighborFinset v w).mp hw)).1.symm

/-- `NVGraph` variant of `bivalent_color_eq`. -/
theorem bivalent_color_eq_nv {V : Type*} [Fintype V] {G : NVGraph V} [DecidableRel G.voting.Adj]
    {α : Type*} [DecidableEq α] {c : V → α} (hc : IsLocallyOptimalNV G c)
    {v u w : V} (hdeg : G.voting.degree v = 2) (huw : u ≠ w)
    (hvu : G.voting.Adj v u) (hvw : G.voting.Adj v w) : c u = c v ∧ c v = c w :=
  bivalent_color_eq (isLocallyOptimalNV_iff G c |>.mp hc).1 hdeg huw hvu hvw

/-- `NVGraph` variant of `bivalent_adj_color_eq`. -/
theorem bivalent_adj_color_eq_nv {V : Type*} [Fintype V] {G : NVGraph V} [DecidableRel G.voting.Adj]
    {α : Type*} [DecidableEq α] {c : V → α} (hc : IsLocallyOptimalNV G c)
    {v u : V} (hdeg : G.voting.degree v = 2) (hvu : G.voting.Adj v u) : c v = c u :=
  bivalent_adj_color_eq (isLocallyOptimalNV_iff G c |>.mp hc).1 hdeg hvu

end LeafAndBivalent

section Subdivision

/-- Scoped decidability instance for adjacency in `SimpleGraph.subdivideEdge`. -/
scoped instance instDecidableRelSubdivideEdge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) :
    DecidableRel (G.subdivideEdge e).Adj :=
  fun a b ↦ match a, b with
    | Sum.inl x, Sum.inl y =>
      decidable_of_iff (G.Adj x y ∧ s(x, y) ≠ e) (subdivideEdge_adj_inl_inl G e x y).symm
    | Sum.inl x, Sum.inr p => decidable_of_iff (x ∈ e) (subdivideEdge_adj_inl_inr G e x p).symm
    | Sum.inr p, Sum.inl y => decidable_of_iff (y ∈ e) (subdivideEdge_adj_inr_inl G e p y).symm
    | Sum.inr p, Sum.inr q =>
      decidable_of_iff False ⟨False.elim, fun h ↦ subdivideEdge_adj_inr_inr G e p q h⟩

private lemma subdivideEdge_sub_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V) :
    (G.subdivideEdge s(u, w)).neighborFinset (Sum.inr ()) = {Sum.inl u, Sum.inl w} := by
  ext a; rw [mem_neighborFinset]
  cases a with
  | inl x => rw [subdivideEdge_adj_inr_inl]; simp [Sym2.mem_iff]
  | inr p => simp

private lemma subdivideEdge_sub_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} (hadj : G.Adj u w) :
    (G.subdivideEdge s(u, w)).degree (Sum.inr ()) = 2 := by
  rw [← card_neighborFinset_eq_degree, subdivideEdge_sub_neighborFinset,
    Finset.card_pair (Sum.inl_injective.ne hadj.ne)]

private lemma colorCount_subdivideEdge_inl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} (hadj : G.Adj u w)
    {α : Type*} [DecidableEq α] {c' : V ⊕ Unit → α}
    (heq_u : c' (Sum.inr ()) = c' (Sum.inl u))
    (heq_w : c' (Sum.inr ()) = c' (Sum.inl w)) (x : V) (γ : α) :
    colorCount (G.subdivideEdge s(u, w)) c' (Sum.inl x) γ =
      colorCount G (c' ∘ Sum.inl) x γ := by
  rw [colorCount_def, colorCount_def]
  let G' := G.subdivideEdge s(u, w)
  have hbij : ∀ (partner : V), (x = u ∧ partner = w) ∨ (x = w ∧ partner = u) →
      c' (Sum.inr ()) = c' (Sum.inl partner) → G.Adj x partner →
      ((G'.neighborFinset (Sum.inl x)).filter fun a ↦ c' a = γ).card =
        ((G.neighborFinset x).filter fun y ↦ c' (Sum.inl y) = γ).card := by
    intro partner hpair hcp hadj_xp
    let φ : V → V ⊕ Unit := fun y ↦ if y = partner then Sum.inr () else Sum.inl y
    refine (Finset.card_bij (fun y _ ↦ φ y) ?_ ?_ ?_).symm
    · intro y hy; rw [Finset.mem_filter, mem_neighborFinset] at hy ⊢; dsimp [φ]
      split_ifs with hyp
      · subst hyp; refine ⟨?_, by rw [hcp]; exact hy.2⟩
        rw [subdivideEdge_adj_inl_inr, Sym2.mem_iff]
        rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      · refine ⟨?_, hy.2⟩; rw [subdivideEdge_adj_inl_inl]
        refine ⟨hy.1, fun hsym ↦ ?_⟩; rw [Sym2.eq_iff] at hsym
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hyp h2
        · exact hadj_xp.ne h1
        · exact hadj_xp.ne h1
        · exact hyp h2
    · intro y₁ _ y₂ _ heq
      dsimp only [φ] at heq
      by_cases h1 : y₁ = partner <;> by_cases h2 : y₂ = partner
      · exact h1.trans h2.symm
      · simp only [h1, h2, ↓reduceIte, reduceCtorEq] at heq
      · simp only [h1, h2, ↓reduceIte, reduceCtorEq] at heq
      · simp only [h1, h2, ↓reduceIte, Sum.inl.injEq] at heq; exact heq
    · intro a ha; rw [Finset.mem_filter, mem_neighborFinset] at ha
      cases a with
      | inl y =>
        rw [subdivideEdge_adj_inl_inl] at ha
        have hy_ne : y ≠ partner := by
          rintro rfl; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ha.1.2 rfl
          · exact ha.1.2 Sym2.eq_swap
        refine ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr ha.1.1, ha.2⟩, ?_⟩
        dsimp [φ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy_ne]
      | inr p =>
        cases p
        exact ⟨partner, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x partner).mpr hadj_xp,
          by rw [← hcp]; exact ha.2⟩, by simp [φ]⟩
  by_cases hxu : x = u
  · exact hbij w (Or.inl ⟨hxu, rfl⟩) heq_w (hxu ▸ hadj)
  · by_cases hxw : x = w
    · exact hbij u (Or.inr ⟨hxw, rfl⟩) heq_u (hxw ▸ hadj.symm)
    · refine (Finset.card_bij (fun y _ ↦ Sum.inl y) ?_ ?_ ?_).symm
      · intro y hy; rw [Finset.mem_filter, mem_neighborFinset] at hy ⊢
        rw [subdivideEdge_adj_inl_inl]
        refine ⟨⟨hy.1, fun hsym ↦ ?_⟩, hy.2⟩; rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hxu h1; exact hxw h1]
      · exact fun _ _ _ _ heq ↦ Sum.inl.inj heq
      · intro a ha; rw [Finset.mem_filter, mem_neighborFinset] at ha
        cases a with
        | inl y =>
          rw [subdivideEdge_adj_inl_inl] at ha
          exact ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr ha.1.1, ha.2⟩, rfl⟩
        | inr p =>
          cases p; rw [subdivideEdge_adj_inl_inr, Sym2.mem_iff] at ha
          rcases ha.1 with h1 | h1 <;> [exact absurd h1 hxu; exact absurd h1 hxw]

/-- Characterization of local optimality on `G.subdivideEdge s(u, w)`. -/
lemma isLocallyOptimal_subdivideEdge_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} (hadj : G.Adj u w)
    {α : Type*} [DecidableEq α] (c' : V ⊕ Unit → α) :
    IsLocallyOptimal (G.subdivideEdge s(u, w)) c' ↔
      IsLocallyOptimal G (c' ∘ Sum.inl) ∧ c' (Sum.inl u) = c' (Sum.inl w) ∧
        c' (Sum.inr ()) = c' (Sum.inl u) := by
  constructor
  · intro hc'
    have hdeg_sub := subdivideEdge_sub_degree hadj
    have hadj_u : (G.subdivideEdge s(u, w)).Adj (Sum.inr ()) (Sum.inl u) :=
      (subdivideEdge_adj_inr_inl G s(u, w) () u).mpr (Sym2.mem_mk_left u w)
    have hadj_w : (G.subdivideEdge s(u, w)).Adj (Sum.inr ()) (Sum.inl w) :=
      (subdivideEdge_adj_inr_inl G s(u, w) () w).mpr (Sym2.mem_mk_right u w)
    obtain ⟨hu_eq, hw_eq⟩ := bivalent_color_eq hc' hdeg_sub (Sum.inl_injective.ne hadj.ne)
      hadj_u hadj_w
    refine ⟨?_, hu_eq.trans hw_eq, hu_eq.symm⟩
    rw [isLocallyOptimal_iff]; intro x
    have hcnt := colorCount_subdivideEdge_inl hadj hu_eq.symm hw_eq x
    have hx := (isLocallyOptimal_iff (G.subdivideEdge s(u, w)) c').mp hc' (Sum.inl x)
    simp only [hcnt] at hx; exact hx
  · rintro ⟨hc, huw, hsub⟩
    rw [isLocallyOptimal_iff]; intro a
    cases a with
    | inl x =>
      have hcnt := colorCount_subdivideEdge_inl hadj hsub (hsub.trans huw) x
      have hx := (isLocallyOptimal_iff G (c' ∘ Sum.inl)).mp hc x
      simp only [← hcnt, Function.comp_apply] at hx; exact hx
    | inr p =>
      cases p; have hnbr := subdivideEdge_sub_neighborFinset G u w
      have hcnt_self :
          colorCount (G.subdivideEdge s(u, w)) c' (Sum.inr ()) (c' (Sum.inr ())) = 2 := by
        rw [colorCount_def, hnbr, Finset.filter_true_of_mem]
        · exact Finset.card_pair (Sum.inl_injective.ne hadj.ne)
        · intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl <;> [exact hsub.symm; exact (hsub.trans huw).symm]
      refine ⟨by rw [hcnt_self]; omega, fun γ hγ ↦ ?_⟩
      have hcnt_ne : colorCount (G.subdivideEdge s(u, w)) c' (Sum.inr ()) γ = 0 := by
        rw [colorCount_def, hnbr, Finset.filter_false_of_mem, Finset.card_empty]
        intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact fun h ↦ hγ (h.symm.trans hsub.symm)
        · exact fun h ↦ hγ (h.symm.trans (hsub.trans huw).symm)
      rw [hcnt_ne, hcnt_self]; omega

/-- Equivalence between locally-optimal `k`-colorings of `G.subdivideEdge s(u, w)` and
locally-optimal `k`-colorings of `G` assigning the same color to `u` and `w`
(`thm:subdivision`). -/
def loSet_subdivideEdge_equiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} (hadj : G.Adj u w) (k : ℕ) :
    loSet (G.subdivideEdge s(u, w)) k ≃ {c : V → Fin k // c ∈ loSet G k ∧ c u = c w} where
  toFun c' := ⟨c'.1 ∘ Sum.inl, by
    have h := (isLocallyOptimal_subdivideEdge_iff hadj c'.1).mp (mem_loSet.mp c'.2)
    exact ⟨mem_loSet.mpr h.1, h.2.1⟩⟩
  invFun c := ⟨Sum.elim c.1 (fun _ ↦ c.1 u), mem_loSet.mpr
    ((isLocallyOptimal_subdivideEdge_iff hadj _).mpr ⟨mem_loSet.mp c.2.1, c.2.2, rfl⟩)⟩
  left_inv c' := Subtype.ext <| funext fun a ↦ by
    have h := (isLocallyOptimal_subdivideEdge_iff hadj c'.1).mp (mem_loSet.mp c'.2)
    cases a with | inl _ => rfl | inr p => cases p; exact h.2.2.symm
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Subdividing an edge `uw` of `G` counts the locally-optimal `k`-colorings of `G` where
`c u = c w` (`thm:subdivision`). -/
theorem loCount_subdivideEdge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} (hadj : G.Adj u w) (k : ℕ) :
    loCount (G.subdivideEdge s(u, w)) k = ((loSet G k).filter fun c ↦ c u = c w).card := by
  rw [loCount_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card,
    Nat.card_congr (loSet_subdivideEdge_equiv hadj k),
    ← Fintype.card_coe ((loSet G k).filter fun c ↦ c u = c w), ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun ⟨c, hc⟩ ↦ ⟨c, Finset.mem_filter.mpr hc⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨c, Finset.mem_filter.mp hc⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Subdividing an edge incident to a leaf (`G.degree w = 1`) preserves `loCount` identically. -/
theorem loCount_subdivideEdge_of_degree_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V}
    (hdeg : G.degree w = 1) (hadj : G.Adj v w) (k : ℕ) :
    loCount (G.subdivideEdge s(v, w)) k = loCount G k := by
  rw [loCount_subdivideEdge hadj k, loCount_def]; congr 1; ext c
  simp only [Finset.mem_filter, mem_loSet, and_iff_left_iff_imp]
  exact fun hc ↦ (leaf_color_eq hc hdeg hadj.symm).symm

/-- Elementary subdivision of a voting edge in an `NVGraph`, preserving existing non-voting
edges along `Sum.inl`. -/
abbrev NVGraph.subdivideEdge {V : Type*} (G : NVGraph V) (e : Sym2 V) : NVGraph (V ⊕ Unit) :=
  ⟨G.voting.subdivideEdge e, G.nonVoting.map Sum.inl⟩

/-- Definitional expansion of `NVGraph.subdivideEdge`. -/
lemma NVGraph.subdivideEdge_def {V : Type*} (G : NVGraph V) (e : Sym2 V) :
    G.subdivideEdge e = ⟨G.voting.subdivideEdge e, G.nonVoting.map Sum.inl⟩ := rfl

@[simp]
lemma NVGraph.subdivideEdge_voting {V : Type*} (G : NVGraph V) (e : Sym2 V) :
    (G.subdivideEdge e).voting = G.voting.subdivideEdge e := rfl

@[simp]
lemma NVGraph.subdivideEdge_nonVoting {V : Type*} (G : NVGraph V) (e : Sym2 V) :
    (G.subdivideEdge e).nonVoting = G.nonVoting.map Sum.inl := rfl

/-- Characterization of `IsLocallyOptimalNV` on `G.subdivideEdge s(u, w)`. -/
lemma isLocallyOptimalNV_subdivideEdge_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : NVGraph V} [DecidableRel G.voting.Adj] {u w : V} (hadj : G.voting.Adj u w)
    {α : Type*} [DecidableEq α] (c' : V ⊕ Unit → α) :
    IsLocallyOptimalNV (G.subdivideEdge s(u, w)) c' ↔
      IsLocallyOptimalNV G (c' ∘ Sum.inl) ∧ c' (Sum.inl u) = c' (Sum.inl w) ∧
        c' (Sum.inr ()) = c' (Sum.inl u) := by
  rw [isLocallyOptimalNV_iff, isLocallyOptimalNV_iff,
    isLocallyOptimal_subdivideEdge_iff hadj c']
  simp only [SimpleGraph.map_adj']
  constructor
  · rintro ⟨⟨h1, huw, hsub⟩, hnv⟩
    exact ⟨⟨h1, fun x y hxy ↦ hnv (Sum.inl x) (Sum.inl y)
      ⟨Sum.inl_injective.ne hxy.ne, x, y, hxy, rfl, rfl⟩⟩, huw, hsub⟩
  · rintro ⟨⟨h1, hnv⟩, huw, hsub⟩
    exact ⟨⟨h1, huw, hsub⟩, by rintro a b ⟨_, x, y, hxy, rfl, rfl⟩; exact hnv x y hxy⟩

/-- Equivalence between `loSetNV (G.subdivideEdge s(u, w)) k` and locally-optimal
`k`-colorings of `G` with `c u = c w`. -/
noncomputable def loSetNV_subdivideEdge_equiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : NVGraph V} [DecidableRel G.voting.Adj] {u w : V} (hadj : G.voting.Adj u w) (k : ℕ) :
    loSetNV (G.subdivideEdge s(u, w)) k ≃ {c : V → Fin k // c ∈ loSetNV G k ∧ c u = c w} where
  toFun c' := ⟨c'.1 ∘ Sum.inl, by
    have h := (isLocallyOptimalNV_subdivideEdge_iff hadj c'.1).mp (mem_loSetNV.mp c'.2)
    exact ⟨mem_loSetNV.mpr h.1, h.2.1⟩⟩
  invFun c := ⟨Sum.elim c.1 (fun _ ↦ c.1 u), mem_loSetNV.mpr
    ((isLocallyOptimalNV_subdivideEdge_iff hadj _).mpr ⟨mem_loSetNV.mp c.2.1, c.2.2, rfl⟩)⟩
  left_inv c' := Subtype.ext <| funext fun a ↦ by
    have h := (isLocallyOptimalNV_subdivideEdge_iff hadj c'.1).mp (mem_loSetNV.mp c'.2)
    cases a with | inl _ => rfl | inr p => cases p; exact h.2.2.symm
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

/-- `NVGraph` variant of `loCount_subdivideEdge`. -/
theorem loCountNV_subdivideEdge {V : Type*} [Fintype V] [DecidableEq V]
    {G : NVGraph V} [DecidableRel G.voting.Adj] {u w : V} (hadj : G.voting.Adj u w) (k : ℕ) :
    loCountNV (G.subdivideEdge s(u, w)) k =
      ((loSetNV G k).filter fun c ↦ c u = c w).card := by
  classical
  rw [loCountNV_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card,
    Nat.card_congr (loSetNV_subdivideEdge_equiv hadj k),
    ← Fintype.card_coe ((loSetNV G k).filter fun c ↦ c u = c w), ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun ⟨c, hc⟩ ↦ ⟨c, Finset.mem_filter.mpr hc⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨c, Finset.mem_filter.mp hc⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Subdividing a voting edge incident to a voting leaf (`G.voting.degree w = 1`) preserves
`loCountNV` identically, even in the presence of arbitrary non-voting edges. -/
theorem loCountNV_subdivideEdge_of_degree_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : NVGraph V} [DecidableRel G.voting.Adj] {v w : V}
    (hdeg : G.voting.degree w = 1) (hadj : G.voting.Adj v w) (k : ℕ) :
    loCountNV (G.subdivideEdge s(v, w)) k = loCountNV G k := by
  classical
  rw [loCountNV_subdivideEdge hadj k, loCountNV_def]; congr 1; ext c
  simp only [Finset.mem_filter, mem_loSetNV, and_iff_left_iff_imp]
  exact fun hc ↦ (leaf_color_eq_nv hc hdeg hadj.symm).symm

end Subdivision

section BaseCase

/-- Number of bivalent neighbors of `v` in `G`. -/
def bivalentNeighborCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : ℕ :=
  ((G.neighborFinset v).filter fun w ↦ G.degree w = 2).card

/-- Definitional expansion of `bivalentNeighborCount`. -/
lemma bivalentNeighborCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    bivalentNeighborCount G v = ((G.neighborFinset v).filter fun w ↦ G.degree w = 2).card := by
  unfold bivalentNeighborCount; rfl

lemma bivalentNeighborCount_le_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : bivalentNeighborCount G v ≤ G.degree v := by
  rw [bivalentNeighborCount_def, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

/-- A graph `G` is *bivalent-dense* if strictly more than half of the neighbors of every
non-bivalent vertex are bivalent. -/
def IsBivalentDense {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, G.degree v ≠ 2 → G.degree v < 2 * bivalentNeighborCount G v

/-- Definitional expansion of `IsBivalentDense`. -/
lemma isBivalentDense_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsBivalentDense G =
      (∀ v : V, G.degree v ≠ 2 → G.degree v < 2 * bivalentNeighborCount G v) := by
  unfold IsBivalentDense; rfl

@[simp]
lemma isBivalentDense_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsBivalentDense G ↔ ∀ v : V, G.degree v ≠ 2 → G.degree v < 2 * bivalentNeighborCount G v := by
  rw [isBivalentDense_def]

/-- Spanning subgraph of `G` consisting of edges incident to at least one bivalent vertex. When
`G` is bivalent-dense, every vertex has positive degree in `bivalentSubgraph G`, so it has the
same vertex set and connected components as the edge-induced subgraph `I`. -/
def bivalentSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ (G.degree u = 2 ∨ G.degree v = 2)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.1

/-- Definitional expansion of `bivalentSubgraph`. -/
lemma bivalentSubgraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    bivalentSubgraph G =
      { Adj := fun u v ↦ G.Adj u v ∧ (G.degree u = 2 ∨ G.degree v = 2)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ } := by
  unfold bivalentSubgraph; rfl

@[simp]
lemma bivalentSubgraph_adj {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : (bivalentSubgraph G).Adj u v ↔ G.Adj u v ∧ (G.degree u = 2 ∨ G.degree v = 2) := by
  rw [bivalentSubgraph_def]

instance instDecidableRelBivalentSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (bivalentSubgraph G).Adj :=
  fun u v ↦ decidable_of_iff _ (bivalentSubgraph_adj G u v).symm

lemma bivalentSubgraph_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    bivalentSubgraph G ≤ G := fun _ _ h ↦ (bivalentSubgraph_adj G _ _ |>.mp h).1

private lemma bivalentSubgraph_degree_of_degree_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : G.degree v = 2) :
    (bivalentSubgraph G).degree v = 2 := by
  rw [← card_neighborFinset_eq_degree, ← hv, ← G.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [mem_neighborFinset, hv]

private lemma bivalentSubgraph_degree_of_degree_ne_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : G.degree v ≠ 2) :
    (bivalentSubgraph G).degree v = bivalentNeighborCount G v := by
  rw [← card_neighborFinset_eq_degree, bivalentNeighborCount_def]
  congr 1; ext w; simp [mem_neighborFinset, hv]

/-- In a bivalent-dense graph, every vertex has positive degree in `bivalentSubgraph G`. -/
lemma IsBivalentDense.bivalentSubgraph_degree_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsBivalentDense G) (v : V) :
    0 < (bivalentSubgraph G).degree v := by
  by_cases hv : G.degree v = 2
  · rw [bivalentSubgraph_degree_of_degree_eq_two hv]; omega
  · rw [bivalentSubgraph_degree_of_degree_ne_two hv]
    have hmaj := (isBivalentDense_iff G).mp hG v hv; omega

/-- In a bivalent-dense graph, local optimality on `bivalentSubgraph G` holds iff `c` is constant
across every edge of `bivalentSubgraph G`. -/
lemma isLocallyOptimal_bivalentSubgraph_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsBivalentDense G)
    {α : Type*} [DecidableEq α] (c : V → α) :
    IsLocallyOptimal (bivalentSubgraph G) c ↔
      ∀ u v : V, (bivalentSubgraph G).Adj u v → c u = c v := by
  constructor
  · intro hc u v huv
    rcases (bivalentSubgraph_adj G u v).mp huv with ⟨_, hdeg | hdeg⟩
    · exact bivalent_adj_color_eq hc (bivalentSubgraph_degree_of_degree_eq_two hdeg) huv
    · exact (bivalent_adj_color_eq hc (bivalentSubgraph_degree_of_degree_eq_two hdeg)
        huv.symm).symm
  · intro hconst
    rw [isLocallyOptimal_iff]; intro v
    have hpos := hG.bivalentSubgraph_degree_pos v
    have hself : colorCount (bivalentSubgraph G) c v (c v) = (bivalentSubgraph G).degree v := by
      rw [colorCount_def, ← card_neighborFinset_eq_degree, Finset.filter_true_of_mem]
      exact fun w hw ↦ (hconst v w ((bivalentSubgraph G).mem_neighborFinset v w |>.mp hw)).symm
    refine ⟨by omega, fun γ hγ ↦ ?_⟩
    have hzero : colorCount (bivalentSubgraph G) c v γ = 0 := by
      rw [colorCount_def, Finset.filter_false_of_mem, Finset.card_empty]
      intro w hw heq
      have hvw := hconst v w ((bivalentSubgraph G).mem_neighborFinset v w |>.mp hw)
      exact hγ (heq.symm.trans hvw.symm)
    omega

/-- In a bivalent-dense graph `G`, local optimality on `G` holds iff `c` is constant across
every edge of `bivalentSubgraph G`. -/
lemma IsBivalentDense.isLocallyOptimal_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsBivalentDense G)
    {α : Type*} [DecidableEq α] (c : V → α) :
    IsLocallyOptimal G c ↔ ∀ u v : V, (bivalentSubgraph G).Adj u v → c u = c v := by
  constructor
  · intro hc u v huv
    rcases (bivalentSubgraph_adj G u v).mp huv with ⟨hadj, hdeg | hdeg⟩
    · exact bivalent_adj_color_eq hc hdeg hadj
    · exact (bivalent_adj_color_eq hc hdeg hadj.symm).symm
  · intro hconst
    refine IsLocallyOptimal.of_majority fun v ↦ ?_
    by_cases hv : G.degree v = 2
    · have hself : colorCount G c v (c v) = 2 := by
        rw [colorCount_def, ← hv, ← G.card_neighborFinset_eq_degree, Finset.filter_true_of_mem]
        intro w hw
        exact (hconst v w ((bivalentSubgraph_adj G v w).mpr
          ⟨(G.mem_neighborFinset v w).mp hw, Or.inl hv⟩)).symm
      omega
    · have hle : bivalentNeighborCount G v ≤ colorCount G c v (c v) := by
        rw [bivalentNeighborCount_def, colorCount_def]
        refine Finset.card_le_card fun w hw ↦ ?_
        rw [Finset.mem_filter, G.mem_neighborFinset] at hw ⊢
        exact ⟨hw.1, (hconst v w ((bivalentSubgraph_adj G v w).mpr ⟨hw.1, Or.inr hw.2⟩)).symm⟩
      have hmaj := (isBivalentDense_iff G).mp hG v hv; omega

/-- `NVGraph` variant of `IsBivalentDense.isLocallyOptimal_iff`. -/
lemma bivalentDense_isLocallyOptimalNV_iff {V : Type*} [Fintype V]
    {G : NVGraph V} [DecidableRel G.voting.Adj] (hG : IsBivalentDense G.voting)
    {α : Type*} [DecidableEq α] (c : V → α) :
    IsLocallyOptimalNV G c ↔
      ∀ u v : V, (bivalentSubgraph G.voting ⊔ G.nonVoting).Adj u v → c u = c v := by
  rw [isLocallyOptimalNV_iff, hG.isLocallyOptimal_iff]
  simp only [SimpleGraph.sup_adj]
  exact ⟨fun ⟨h1, h2⟩ u v huv ↦ huv.elim (h1 u v) (h2 u v),
    fun h ↦ ⟨fun u v huv ↦ h u v (Or.inl huv), fun u v huv ↦ h u v (Or.inr huv)⟩⟩

/-- For a bivalent-dense graph `G`, locally-optimal colorings of `G` and of
`bivalentSubgraph G` coincide. -/
theorem bivalentDense_isLocallyOptimal_iff_bivalentSubgraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsBivalentDense G)
    {α : Type*} [DecidableEq α] (c : V → α) :
    IsLocallyOptimal G c ↔ IsLocallyOptimal (bivalentSubgraph G) c :=
  (hG.isLocallyOptimal_iff c).trans (isLocallyOptimal_bivalentSubgraph_iff hG c).symm

/-- First equality of `thm:base-case`: $\LO_k(G) = \LO_k(I)$ for a bivalent-dense graph `G`. -/
theorem bivalentDense_loCount_eq_bivalentSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsBivalentDense G) (k : ℕ) :
    loCount G k = loCount (bivalentSubgraph G) k := by
  rw [loCount_def, loCount_def]; congr 1; ext c; rw [mem_loSet, mem_loSet]
  exact bivalentDense_isLocallyOptimal_iff_bivalentSubgraph hG c

private lemma card_constant_on_adj_eq_pow {V : Type*} [Finite V]
    (H : SimpleGraph V) (k : ℕ) (s : Finset (V → Fin k))
    (hs : ∀ c, c ∈ s ↔ ∀ u v : V, H.Adj u v → c u = c v) :
    s.card = k ^ Nat.card H.ConnectedComponent := by
  classical
  let e : {c : V → Fin k // ∀ u v : V, H.Adj u v → c u = c v} ≃
      (H.ConnectedComponent → Fin k) :=
    { toFun := fun c ↦ Quot.lift c.1 fun u v huv ↦ by
        have hrt := (H.reachable_iff_reflTransGen u v).mp huv; clear huv
        induction hrt with | refl => rfl | tail _ hadj ih => exact ih.trans (c.2 _ _ hadj)
      invFun := fun f ↦ ⟨f ∘ H.connectedComponentMk, fun u v huv ↦ by
        dsimp; rw [ConnectedComponent.connectedComponentMk_eq_of_adj huv]⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ funext (ConnectedComponent.ind fun _ ↦ rfl) }
  let : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  rw [← Fintype.card_coe s, ← Nat.card_eq_fintype_card]
  have h1 : Nat.card ↥s = Nat.card {c : V → Fin k // ∀ u v : V, H.Adj u v → c u = c v} :=
    Nat.card_congr
      { toFun := fun ⟨c, hc⟩ ↦ ⟨c, (hs c).mp hc⟩
        invFun := fun ⟨c, hc⟩ ↦ ⟨c, (hs c).mpr hc⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [h1, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Nat.card_eq_fintype_card]

/-- Second equality of `thm:base-case`: $\LO_k(G) = k^p$ where `p` is the number of connected
components of `bivalentSubgraph G`. -/
theorem bivalentDense_loCount_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsBivalentDense G) (k : ℕ) :
    loCount G k = k ^ Nat.card (bivalentSubgraph G).ConnectedComponent := by
  rw [loCount_def]
  exact card_constant_on_adj_eq_pow (bivalentSubgraph G) k (loSet G k) fun c ↦
    mem_loSet.trans (hG.isLocallyOptimal_iff c)

/-- Monomial formula for `bivalentSubgraph G` itself when `G` is bivalent-dense. -/
theorem bivalentDense_bivalentSubgraph_loCount_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsBivalentDense G) (k : ℕ) :
    loCount (bivalentSubgraph G) k = k ^ Nat.card (bivalentSubgraph G).ConnectedComponent := by
  rw [← bivalentDense_loCount_eq_bivalentSubgraph hG k]; exact bivalentDense_loCount_eq_pow hG k

/-- `NVGraph` variant of `thm:base-case`: when `G.voting` is bivalent-dense, `loCountNV G k`
equals `k` raised to the number of connected components of
`bivalentSubgraph G.voting ⊔ G.nonVoting`. -/
theorem bivalentDense_loCountNV_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    {G : NVGraph V} [DecidableRel G.voting.Adj] (hG : IsBivalentDense G.voting) (k : ℕ) :
    loCountNV G k = k ^ Nat.card (bivalentSubgraph G.voting ⊔ G.nonVoting).ConnectedComponent := by
  rw [loCountNV_def]
  exact card_constant_on_adj_eq_pow (bivalentSubgraph G.voting ⊔ G.nonVoting) k (loSetNV G k)
    fun c ↦ mem_loSetNV.trans (bivalentDense_isLocallyOptimalNV_iff hG c)

end BaseCase

section Trivalent

/-- Graph obtained from `G` by subdividing the two edges `va` and `vb`. -/
abbrev subdivideTwo {V : Type*} (G : SimpleGraph V) (v a b : V) :
    SimpleGraph ((V ⊕ Unit) ⊕ Unit) :=
  (G.subdivideEdge s(v, a)).subdivideEdge s(Sum.inl v, Sum.inl b)

/-- Definitional expansion of `subdivideTwo`. -/
lemma subdivideTwo_def {V : Type*} (G : SimpleGraph V) (v a b : V) :
    subdivideTwo G v a b = (G.subdivideEdge s(v, a)).subdivideEdge s(Sum.inl v, Sum.inl b) := rfl

/-- Graph obtained from `G` by subdividing the three edges `va`, `vb`, and `vc`. -/
abbrev subdivideThree {V : Type*} (G : SimpleGraph V) (v a b c : V) :
    SimpleGraph (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) :=
  (subdivideTwo G v a b).subdivideEdge s(Sum.inl (Sum.inl v), Sum.inl (Sum.inl c))

/-- Definitional expansion of `subdivideThree`. -/
lemma subdivideThree_def {V : Type*} (G : SimpleGraph V) (v a b c : V) :
    subdivideThree G v a b c =
      (subdivideTwo G v a b).subdivideEdge s(Sum.inl (Sum.inl v), Sum.inl (Sum.inl c)) := rfl

private lemma subdivideEdge_adj_inl_of_ne {V : Type*} {G : SimpleGraph V}
    {v a b : V} (hvb : G.Adj v b) (hab : a ≠ b) :
    (G.subdivideEdge s(v, a)).Adj (Sum.inl v) (Sum.inl b) := by
  rw [subdivideEdge_adj_inl_inl]
  refine ⟨hvb, fun hsym ↦ ?_⟩
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact hab h2.symm; exact hvb.ne h2.symm]

/-- Locally-optimal coloring count of `subdivideTwo G v a b`. -/
theorem loCount_subdivideTwo {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b) (k : ℕ) :
    loCount (subdivideTwo G v a b) k =
      ((loSet G k).filter fun col ↦ col v = col a ∧ col v = col b).card := by
  have hvb1 := subdivideEdge_adj_inl_of_ne hvb hab
  rw [loCount_subdivideEdge hvb1 k]
  refine Finset.card_bij (fun c₁ _ ↦ c₁ ∘ Sum.inl) ?_ ?_ ?_
  · intro c₁ hc₁; rw [Finset.mem_filter, mem_loSet] at hc₁ ⊢
    have h := (isLocallyOptimal_subdivideEdge_iff hva c₁).mp hc₁.1; exact ⟨h.1, h.2.1, hc₁.2⟩
  · intro c₁ hc₁ c₂ hc₂ heq; rw [Finset.mem_filter, mem_loSet] at hc₁ hc₂
    have h₁ := (isLocallyOptimal_subdivideEdge_iff hva c₁).mp hc₁.1
    have h₂ := (isLocallyOptimal_subdivideEdge_iff hva c₂).mp hc₂.1
    exact funext fun
      | .inl y => congrFun heq y
      | .inr () => h₁.2.2.trans (congrFun heq v |>.trans h₂.2.2.symm)
  · intro col hcol; rw [Finset.mem_filter, mem_loSet] at hcol
    exact ⟨Sum.elim col (fun _ ↦ col v), Finset.mem_filter.mpr
      ⟨mem_loSet.mpr ((isLocallyOptimal_subdivideEdge_iff hva _).mpr ⟨hcol.1, hcol.2.1, rfl⟩),
        hcol.2.2⟩, rfl⟩

/-- Locally-optimal coloring count of `subdivideThree G v a b c`. -/
theorem loCount_subdivideThree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b c : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (k : ℕ) :
    loCount (subdivideThree G v a b c) k =
      ((loSet G k).filter fun col ↦ col v = col a ∧ col v = col b ∧ col v = col c).card := by
  have hvc1 := subdivideEdge_adj_inl_of_ne hvc hac
  have hvc2 := subdivideEdge_adj_inl_of_ne hvc1 (Sum.inl_injective.ne hbc)
  have hvb1 := subdivideEdge_adj_inl_of_ne hvb hab
  rw [loCount_subdivideEdge hvc2 k]
  refine Finset.card_bij (fun c₂ _ ↦ c₂ ∘ Sum.inl ∘ Sum.inl) ?_ ?_ ?_
  · intro c₂ hc₂; rw [Finset.mem_filter, mem_loSet] at hc₂ ⊢
    have h₂ := (isLocallyOptimal_subdivideEdge_iff hvb1 c₂).mp hc₂.1
    have h₁ := (isLocallyOptimal_subdivideEdge_iff hva (c₂ ∘ Sum.inl)).mp h₂.1
    exact ⟨h₁.1, h₁.2.1, h₂.2.1, hc₂.2⟩
  · intro c₂ hc₂ d₂ hd₂ heq; rw [Finset.mem_filter, mem_loSet] at hc₂ hd₂
    have hc₂' := (isLocallyOptimal_subdivideEdge_iff hvb1 c₂).mp hc₂.1
    have hd₂' := (isLocallyOptimal_subdivideEdge_iff hvb1 d₂).mp hd₂.1
    have hc₁' := (isLocallyOptimal_subdivideEdge_iff hva (c₂ ∘ Sum.inl)).mp hc₂'.1
    have hd₁' := (isLocallyOptimal_subdivideEdge_iff hva (d₂ ∘ Sum.inl)).mp hd₂'.1
    exact funext fun
      | .inl (.inl z) => congrFun heq z
      | .inl (.inr ()) => hc₁'.2.2.trans (congrFun heq v |>.trans hd₁'.2.2.symm)
      | .inr () => hc₂'.2.2.trans (congrFun heq v |>.trans hd₂'.2.2.symm)
  · intro col hcol; rw [Finset.mem_filter, mem_loSet] at hcol
    let c₁ : V ⊕ Unit → Fin k := Sum.elim col (fun _ ↦ col v)
    let c₂ : (V ⊕ Unit) ⊕ Unit → Fin k := Sum.elim c₁ (fun _ ↦ col v)
    have hc₁ := (isLocallyOptimal_subdivideEdge_iff hva c₁).mpr ⟨hcol.1, hcol.2.1, rfl⟩
    exact ⟨c₂, Finset.mem_filter.mpr
      ⟨mem_loSet.mpr ((isLocallyOptimal_subdivideEdge_iff hvb1 c₂).mpr ⟨hc₁, hcol.2.2.1, rfl⟩),
        hcol.2.2.2⟩, rfl⟩

private lemma trivalent_two_neighbors_same_color {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b c : V}
    (hdeg : G.degree v = 3) (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {α : Type*} [DecidableEq α] {col : V → α} (hcol : IsLocallyOptimal G col) :
    (col v = col a ∧ col v = col b) ∨ (col v = col a ∧ col v = col c) ∨
      (col v = col b ∧ col v = col c) := by
  classical
  have hnbr : G.neighborFinset v = {a, b, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [mem_neighborFinset, hva, hvb, hvc]
    · rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc,
        G.card_neighborFinset_eq_degree, hdeg]
  have hge2 : 2 ≤ colorCount G col v (col v) := by
    by_cases hall : col a = col v ∧ col b = col v ∧ col c = col v
    · rw [colorCount_def, hnbr, Finset.filter_true_of_mem]
      · rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]; omega
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [hall]
    · have hex : ∃ x ∈ G.neighborFinset v, col x ≠ col v := by
        rw [hnbr]; by_contra hnone; push Not at hnone
        exact hall ⟨hnone a (by simp), hnone b (by simp), hnone c (by simp)⟩
      rcases hex with ⟨x, hx, hne⟩
      have h1 : 1 ≤ colorCount G col v (col x) := by
        rw [colorCount_def, Nat.succ_le_iff, Finset.card_pos]
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      have hlt := (isLocallyOptimal_iff G col |>.mp hcol v).2 (col x) hne; omega
  rw [colorCount_def, hnbr, Finset.filter_insert, Finset.filter_insert,
    Finset.filter_singleton] at hge2
  by_cases ha : col a = col v <;> by_cases hb : col b = col v <;>
    by_cases hc' : col c = col v <;> simp [ha, hb, hc'] at hge2
  · exact Or.inl ⟨ha.symm, hb.symm⟩
  · exact Or.inl ⟨ha.symm, hb.symm⟩
  · exact Or.inr (Or.inl ⟨ha.symm, hc'.symm⟩)
  · exact Or.inr (Or.inr ⟨hb.symm, hc'.symm⟩)

/-- Local recurrence at a trivalent vertex (`thm:trivalent`):
$\LO_k(G) = \LO_k(G_{ab}) + \LO_k(G_{ac}) + \LO_k(G_{bc}) - 2\LO_k(G_{abc})$. -/
theorem loCount_trivalent {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b c : V}
    (hdeg : G.degree v = 3) (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (k : ℕ) :
    (loCount G k : ℤ) =
      (loCount (subdivideTwo G v a b) k : ℤ) +
        (loCount (subdivideTwo G v a c) k : ℤ) +
        (loCount (subdivideTwo G v b c) k : ℤ) -
        2 * (loCount (subdivideThree G v a b c) k : ℤ) := by
  let S_ab := (loSet G k).filter fun col ↦ col v = col a ∧ col v = col b
  let S_ac := (loSet G k).filter fun col ↦ col v = col a ∧ col v = col c
  let S_bc := (loSet G k).filter fun col ↦ col v = col b ∧ col v = col c
  let S_abc := (loSet G k).filter fun col ↦ col v = col a ∧ col v = col b ∧ col v = col c
  have hunion : loSet G k = S_ab ∪ S_ac ∪ S_bc := by
    ext col; simp only [S_ab, S_ac, S_bc, Finset.mem_union, Finset.mem_filter, mem_loSet]
    refine ⟨fun hlo ↦ ?_, fun | .inl (.inl h) | .inl (.inr h) | .inr h => h.1⟩
    rcases trivalent_two_neighbors_same_color hdeg hva hvb hvc hab hac hbc hlo with h | h | h
    · exact Or.inl (Or.inl ⟨hlo, h⟩)
    · exact Or.inl (Or.inr ⟨hlo, h⟩)
    · exact Or.inr ⟨hlo, h⟩
  have hab_ac : S_ab ∩ S_ac = S_abc := by
    ext col; simp only [S_ab, S_ac, S_abc, Finset.mem_inter, Finset.mem_filter]; tauto
  have hab_bc : S_ab ∩ S_bc = S_abc := by
    ext col; simp only [S_ab, S_bc, S_abc, Finset.mem_inter, Finset.mem_filter]; tauto
  have hac_bc : S_ac ∩ S_bc = S_abc := by
    ext col; simp only [S_ac, S_bc, S_abc, Finset.mem_inter, Finset.mem_filter]; tauto
  have hub_bc : (S_ab ∪ S_ac) ∩ S_bc = S_abc := by
    rw [Finset.union_inter_distrib_right, hab_bc, hac_bc, Finset.union_idempotent]
  have hcard1 := Finset.card_union_add_card_inter S_ab S_ac
  have hcard2 := Finset.card_union_add_card_inter (S_ab ∪ S_ac) S_bc
  rw [hab_ac] at hcard1; rw [hub_bc, ← hunion] at hcard2
  rw [loCount_def, loCount_subdivideTwo hva hvb hab, loCount_subdivideTwo hva hvc hac,
    loCount_subdivideTwo hvb hvc hbc, loCount_subdivideThree hva hvb hvc hab hac hbc]
  change ((loSet G k).card : ℤ) =
    (S_ab.card : ℤ) + (S_ac.card : ℤ) + (S_bc.card : ℤ) - 2 * (S_abc.card : ℤ)
  omega

end Trivalent

end

end Papers.arxiv_2603_18289
