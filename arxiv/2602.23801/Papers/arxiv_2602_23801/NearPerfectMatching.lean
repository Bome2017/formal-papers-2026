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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2602_23801.BipartiteDiracMatching
public import Papers.arxiv_2602_23801.ColoringDefs
public import Papers.arxiv_2602_23801.ForestDefs
public import Papers.arxiv_2602_23801.MatchingTraceback

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Colourful Near-Perfect Matchings in Dirac Bipartite Graphs

Edge-wise `R`-degree and rainbow matching hierarchy for Section 3.1
of `arXiv:2602.23801v1` (*Colour diversity in spanning structures under Dirac-type conditions*,
Cheng, Huang, Liu, Wang, Yan). Main declarations: `edgeRCount`, `edgeRCount_def`,
`edgeRCount_mk`, `exists_matchingHierarchy_of_color_lt`. Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

variable {V α : Type*}

/-- Sum of `C`-colored `R`-neighbor counts of the two endpoints of an unordered pair `e`. -/
noncomputable def edgeRCount (G : SimpleGraph V) (χ : G.EdgeLabeling α) (C : Set α) (R : Set V)
    (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v ↦ (coloredNeighborsIn G χ C u R).ncard + (coloredNeighborsIn G χ C v R).ncard,
    fun _ _ ↦ Nat.add_comm _ _⟩ e

lemma edgeRCount_def (G : SimpleGraph V) (χ : G.EdgeLabeling α) (C : Set α) (R : Set V)
    (e : Sym2 V) : edgeRCount G χ C R e = Sym2.lift ⟨fun u v ↦ (coloredNeighborsIn G χ C u R).ncard
      + (coloredNeighborsIn G χ C v R).ncard, fun _ _ ↦ Nat.add_comm _ _⟩ e := (rfl)

@[simp] theorem edgeRCount_mk (G : SimpleGraph V) (χ : G.EdgeLabeling α) (C : Set α) (R : Set V)
    (u v : V) : edgeRCount G χ C R s(u, v) = (coloredNeighborsIn G χ C u R).ncard +
      (coloredNeighborsIn G χ C v R).ncard := (rfl)

private lemma edgeRCount_mono [Finite V] {G : SimpleGraph V} {χ : G.EdgeLabeling α}
    {C₁ C₂ : Set α} (hC : C₁ ⊆ C₂) (R : Set V) (e : Sym2 V) :
    edgeRCount G χ C₁ R e ≤ edgeRCount G χ C₂ R e := by
  induction e using Sym2.ind with | h u v =>
  exact Nat.add_le_add (Set.ncard_le_ncard (coloredNeighborsIn_mono G χ hC le_rfl u)
    (Set.toFinite _)) (Set.ncard_le_ncard (coloredNeighborsIn_mono G χ hC le_rfl v)
    (Set.toFinite _))

private lemma le_mul_sqrt_of_rpow_le {n t : ℕ} (ht : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (t : ℝ)) :
    (n : ℝ) ≤ (t : ℝ) * Real.sqrt (t : ℝ) := by
  have hPow3 := pow_le_pow_left₀ (by positivity) ht 3
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), show ((2 : ℝ) / 3) * (3 : ℕ) = (2 : ℕ) by
    norm_num, Real.rpow_natCast] at hPow3
  have hSq : (n : ℝ) ^ 2 ≤ ((t : ℝ) * Real.sqrt (t : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)]
    linarith [show (t : ℝ) ^ 3 = (t : ℝ) ^ 2 * t by ring]
  by_contra hLt; push Not at hLt; nlinarith [mul_nonneg (Nat.cast_nonneg t) (Real.sqrt_nonneg t)]

private lemma not_mem_verts_of_not_adj {G : SimpleGraph V} {H M : G.Subgraph} (hMm : M.IsMatching)
    (hHM : H ≤ M) (hHm : H.IsMatching) {x y : V} (hxyM : M.Adj x y) (hxyH : ¬ H.Adj x y) :
    x ∉ H.verts ∧ y ∉ H.verts :=
  ⟨fun hx ↦ let ⟨_, hxw, _⟩ := hHm hx; hxyH (hMm.eq_of_adj_left (hHM.2 hxw) hxyM ▸ hxw),
   fun hy ↦ let ⟨_, hyw, _⟩ := hHm hy
     hxyH (hMm.eq_of_adj_left (hHM.2 hyw) hxyM.symm ▸ hyw).symm⟩

private lemma surgery_contradict [Finite V] {G : SimpleGraph V} {χ : G.EdgeLabeling α} {m : ℕ}
    {M H₀ H₁ : G.Subgraph} (hMax : IsMaxColorMatching G χ m M) (hH₀ : H₀.IsMatching) (hH₀M : H₀ ≤ M)
    {E_extra : Set (Sym2 V)} (hSubE : E_extra ⊆ M.edgeSet) (hDisjE : Disjoint H₀.edgeSet E_extra)
    (hH₁m : H₁.IsMatching) (hH₁V : H₁.verts ⊆ bipartiteMatchingUncovered G M ∪ H₀.verts ∪
      ⋃ e ∈ E_extra, (e : Set V)) (S_drop S_gain : Finset α)
    (hKeep₀ : subgraphColorSet H₀ χ \ (S_drop : Set α) ⊆ subgraphColorSet H₁ χ)
    (hKeepE : ∀ e : G.edgeSet, (e : Sym2 V) ∈ E_extra → χ e ∈ (S_drop : Set α) ∪
      subgraphColorSet (H₁ ⊔ submatchingOfEdgeSet M (M.edgeSet \ (H₀.edgeSet ∪ E_extra))) χ)
    (hEdge : H₁.edgeSet.ncard = H₀.edgeSet.ncard + E_extra.ncard ∨ (subgraphColorCount M χ < m ∧
      H₁.edgeSet.ncard = H₀.edgeSet.ncard + E_extra.ncard + 1)) (hGain : ∀ c ∈ S_gain,
      c ∈ bipartiteMatchingLeftoverColors G M χ ∧ c ∈ subgraphColorSet H₁ χ)
    (hCardG : S_drop.card < S_gain.card) : False := by
  classical
  obtain ⟨hMm, _, hMmax⟩ := isMaxColorMatching_iff.mp hMax
  let M_rest := submatchingOfEdgeSet M (M.edgeSet \ (H₀.edgeSet ∪ E_extra))
  have hRestE : M_rest.edgeSet = M.edgeSet \ (H₀.edgeSet ∪ E_extra) :=
    submatchingOfEdgeSet_edgeSet_of_subset Set.sdiff_subset
  have hUnion := Set.union_subset (Subgraph.edgeSet_mono hH₀M) hSubE
  have hDisjV : Disjoint H₁.verts M_rest.verts := by
    rw [verts_submatchingOfEdgeSet_sdiff hMm hUnion, Set.disjoint_left]
    rintro v hv₁ ⟨_, hvU⟩; rcases hH₁V hv₁ with (hvR | hv₀) | hvE
    · exact (mem_bipartiteMatchingUncovered_iff.mp hvR) ‹_›
    · exact let ⟨w, hw, _⟩ := hH₀ hv₀; hvU (Set.mem_iUnion₂.mpr ⟨s(v, w), .inl hw, by simp⟩)
    · exact let ⟨e, he, hve⟩ := Set.mem_iUnion₂.mp hvE; hvU (Set.mem_iUnion₂.mpr ⟨e, .inr he, hve⟩)
  have hM''m : (H₁ ⊔ M_rest).IsMatching :=
    isMatching_sup_of_disjoint_verts hH₁m (isMatching_submatchingOfEdgeSet hMm _) hDisjV
  have hRestCard : M_rest.edgeSet.ncard + H₀.edgeSet.ncard + E_extra.ncard = m := by
    have hS := Set.ncard_sdiff_add_ncard_of_subset hUnion (Set.toFinite M.edgeSet)
    rw [← hRestE, Set.ncard_union_eq hDisjE (Set.toFinite _) (Set.toFinite _)] at hS; omega
  have hM''card := edgeSet_ncard_sup_of_disjoint_verts hDisjV
  have hKeep : subgraphColorSet M χ \ (S_drop : Set α) ⊆ subgraphColorSet (H₁ ⊔ M_rest) χ := by
    intro c ⟨hcM, hcN⟩; obtain ⟨e, heM, rfl⟩ := mem_subgraphColorSet_iff.mp hcM
    by_cases he₀ : (e : Sym2 V) ∈ H₀.edgeSet
    · rw [subgraphColorSet_sup]
      exact .inl (hKeep₀ ⟨mem_subgraphColorSet_iff.mpr ⟨e, he₀, rfl⟩, hcN⟩)
    · by_cases heE : (e : Sym2 V) ∈ E_extra
      · exact (hKeepE e heE).resolve_left hcN
      · rw [subgraphColorSet_sup]; exact .inr (mem_subgraphColorSet_iff.mpr
          ⟨e, hRestE.symm ▸ ⟨heM, fun h ↦ h.elim he₀ heE⟩, rfl⟩)
  have hSdiff : (subgraphColorSet M χ).ncard ≤
      (subgraphColorSet M χ \ (S_drop : Set α)).ncard + S_drop.card := by
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard (Set.subset_union_left.trans Set.sdiff_union_self.symm.subset)
      ((finite_subgraphColorSet M χ).sdiff.union (Finset.finite_toSet S_drop))).trans
      (Set.ncard_union_le _ _)
  have hDisjG : Disjoint (subgraphColorSet M χ \ (S_drop : Set α)) (S_gain : Set α) :=
    Set.disjoint_left.mpr fun c hcM hcG ↦
      (mem_bipartiteMatchingLeftoverColors_iff.mp (hGain c hcG).1).2 hcM.1
  have hLe := Set.ncard_le_ncard (Set.union_subset hKeep fun c hc ↦ subgraphColorSet_sup _ _ _ ▸
    .inl (hGain c hc).2) (finite_subgraphColorSet _ χ)
  rw [Set.ncard_union_eq hDisjG (finite_subgraphColorSet M χ).sdiff (Finset.finite_toSet _),
    Set.ncard_coe_finset] at hLe
  have hColLt : subgraphColorCount M χ < subgraphColorCount (H₁ ⊔ M_rest) χ := by
    rw [subgraphColorCount_def, subgraphColorCount_def]; omega
  rcases hEdge with hEq0 | ⟨hLt, hEq1⟩
  · exact not_le_of_gt hColLt (hMmax _ hM''m (by omega))
  · obtain ⟨M', _, hM'm, hM'c, hM'gt⟩ :=
      exists_submatching_drop_one_colorCount_gt hM''m (by omega) hLt hColLt
    exact absurd (hMmax M' hM'm hM'c) (not_le_of_gt hM'gt)

private lemma surgery_gain_one [Finite V] {G : SimpleGraph V} {χ : G.EdgeLabeling α} {m : ℕ}
    {M H₀ H₁ : G.Subgraph} (hMax : IsMaxColorMatching G χ m M) (hH₀ : H₀.IsMatching) (hH₀M : H₀ ≤ M)
    {E_extra : Set (Sym2 V)} (hSubE : E_extra ⊆ M.edgeSet) (hDisjE : Disjoint H₀.edgeSet E_extra)
    (hH₁m : H₁.IsMatching) (hH₁V : H₁.verts ⊆ bipartiteMatchingUncovered G M ∪ H₀.verts ∪
      ⋃ e ∈ E_extra, (e : Set V)) (cNew : α) (hKeep₀ : subgraphColorSet H₀ χ ⊆
      subgraphColorSet H₁ χ) (hKeepE : ∀ e : G.edgeSet, (e : Sym2 V) ∈ E_extra → χ e ∈
      subgraphColorSet (H₁ ⊔ submatchingOfEdgeSet M (M.edgeSet \ (H₀.edgeSet ∪ E_extra))) χ)
    (hEdge : H₁.edgeSet.ncard = H₀.edgeSet.ncard + E_extra.ncard ∨ (subgraphColorCount M χ < m ∧
      H₁.edgeSet.ncard = H₀.edgeSet.ncard + E_extra.ncard + 1)) (hcNew : cNew ∈
      bipartiteMatchingLeftoverColors G M χ) (hcNewIn : cNew ∈ subgraphColorSet H₁ χ) : False :=
  surgery_contradict hMax hH₀ hH₀M hSubE hDisjE hH₁m hH₁V ∅ {cNew} (by simpa using hKeep₀)
    (fun e he ↦ .inr (hKeepE e he)) hEdge (fun _ h ↦ Finset.mem_singleton.mp h ▸ ⟨hcNew, hcNewIn⟩)
    (by simp)

private lemma exists_submatching_between [Finite V] {G : SimpleGraph V} {H₀ H₁ : G.Subgraph}
    (hH₀m : H₀.IsMatching) (hH₁m : H₁.IsMatching) (hH₀₁ : H₀ ≤ H₁) {d : ℕ}
    (hd : H₀.edgeSet.ncard + d ≤ H₁.edgeSet.ncard) : ∃ H₂ : G.Subgraph,
      H₀ ≤ H₂ ∧ H₂ ≤ H₁ ∧ H₂.IsMatching ∧ H₂.edgeSet.ncard = H₀.edgeSet.ncard + d := by
  have hDiff := Set.ncard_sdiff_add_ncard_of_subset (Subgraph.edgeSet_mono hH₀₁) (Set.toFinite _)
  obtain ⟨E₀, hE₀sub, hE₀card⟩ :=
    Set.exists_subset_card_eq (by omega : d ≤ (H₁.edgeSet \ H₀.edgeSet).ncard)
  refine ⟨submatchingOfEdgeSet H₁ (H₀.edgeSet ∪ E₀), ⟨fun v hv ↦ let ⟨w, hw, _⟩ := hH₀m hv
      mem_submatchingOfEdgeSet_verts.mpr ⟨w, Subgraph.edgeSet_mono hH₀₁ hw, .inl hw⟩, fun {u v}
      huv ↦ submatchingOfEdgeSet_adj.mpr ⟨Subgraph.edgeSet_mono hH₀₁ huv, .inl huv⟩⟩,
    submatchingOfEdgeSet_le _ _, isMatching_submatchingOfEdgeSet hH₁m _, ?_⟩
  rw [submatchingOfEdgeSet_edgeSet_of_subset (Set.union_subset (Subgraph.edgeSet_mono hH₀₁)
    (hE₀sub.trans Set.sdiff_subset)), Set.ncard_union_eq (Set.disjoint_right.mpr fun _ he h₀ ↦
    (hE₀sub he).2 h₀) (Set.toFinite _) (Set.toFinite _), hE₀card]

private lemma exists_R_neighbor_avoid_color [Finite V] {G : SimpleGraph V} {χ : G.EdgeLabeling α}
    (hχ : G.IsProperEdgeColoring χ) (C : Set α) (R : Set V) (v : V)
    (hv4 : 4 ≤ (coloredNeighborsIn G χ C v R).ncard) (avoidR : Finset V) (hR : avoidR.card ≤ 2)
    (avoidC : Finset α) (hC : avoidC.card ≤ 1) : ∃ p : V,
      ∃ hvp : G.Adj v p, p ∈ R ∧ p ∉ avoidR ∧ χ ⟨s(v, p), hvp⟩ ∈ C \ (avoidC : Set α) := by
  classical
  have hB1 : (coloredNeighborsIn G χ C v R).ncard ≤ (coloredNeighborsIn G χ (C \ (avoidC : Set α))
      v R).ncard + avoidC.card := by simpa [Set.ncard_coe_finset] using
    ncard_coloredNeighborsIn_le_sdiff_add hχ C (Finset.finite_toSet avoidC) v R
  have hLe := (Set.ncard_le_ncard (fun u hu ↦ if h : u ∈ (avoidR : Set V) then .inr h else
      .inl ⟨hu, h⟩ : coloredNeighborsIn G χ (C \ (avoidC : Set α)) v R ⊆ (coloredNeighborsIn G χ (C
      \ (avoidC : Set α)) v R \ (avoidR : Set V)) ∪ (avoidR : Set V)) ((Set.toFinite _).union
      (Finset.finite_toSet avoidR))).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_coe_finset] at hLe
  obtain ⟨p, hpIn, hpNot⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega :
    0 < (coloredNeighborsIn G χ (C \ (avoidC : Set α)) v R \ (avoidR : Set V)).ncard)
  obtain ⟨hpN, hpR⟩ := mem_coloredNeighborsIn_iff.mp hpIn
  obtain ⟨hvp, hcvp⟩ := mem_coloredNeighbors_iff.mp hpN
  exact ⟨p, hvp, hpR, by simpa using hpNot, hcvp⟩

private lemma pick_colored_R_neighbor_avoid [Finite V] {G : SimpleGraph V} {χ : G.EdgeLabeling α}
    (hχ : G.IsProperEdgeColoring χ) {C : Set α} {R : Set V} {t : ℕ} (ht : 1 ≤ t) {x y : V}
    (hSum : 8 * Real.sqrt (t : ℝ) ≤ (edgeRCount G χ C R s(x, y) : ℝ)) (avoidR : Finset V)
    (hAvoid : avoidR.card ≤ 2) : ∃ a : V, a ∈ ({x, y} : Set V) ∧ ∃ p : V,
      ∃ hap : G.Adj a p, p ∈ R ∧ p ∉ avoidR ∧ χ ⟨s(a, p), hap⟩ ∈ C := by
  have hGe8 : 8 ≤ (coloredNeighborsIn G χ C x R).ncard + (coloredNeighborsIn G χ C y R).ncard := by
    rw [edgeRCount_mk] at hSum
    exact_mod_cast (by nlinarith [Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast ht :
      (1 : ℝ) ≤ t)] : (8 : ℝ) ≤ 8 * Real.sqrt (t : ℝ)).trans hSum
  obtain ⟨a, ha, ha4⟩ : ∃ a ∈ ({x, y} : Set V), 4 ≤ (coloredNeighborsIn G χ C a R).ncard :=
    if hx4 : 4 ≤ (coloredNeighborsIn G χ C x R).ncard then ⟨x, .inl rfl, hx4⟩
    else ⟨y, .inr rfl, by omega⟩
  obtain ⟨p, hap, hpR, hpN, hcp⟩ :=
    exists_R_neighbor_avoid_color hχ C R a ha4 avoidR hAvoid ∅ (by simp)
  exact ⟨a, ha, p, hap, hpR, hpN, hcp.1⟩

private lemma step_oneSideEmpty [Finite V] {G : SimpleGraph V} {χ : G.EdgeLabeling α}
    (hχ : G.IsProperEdgeColoring χ) {n t j i : ℕ} (ht : 1 ≤ t) (hji : j < i)
    (hi : (i : ℝ) < Real.sqrt (t : ℝ) / 2) {M : G.Subgraph}
    (hMax : IsMaxColorMatching G χ (n - t) M) (hLt : subgraphColorCount M χ < n - t)
    {H : ℕ → G.Subgraph} (hHier : IsMatchingHierarchy G χ (bipartiteMatchingLeftoverColors G M χ)
      (bipartiteMatchingUncovered G M) t H j) (hHM : H j ≤ M) {x y : V} (hxy : M.Adj x y)
    (hSum : 8 * Real.sqrt (t : ℝ) ≤ (edgeRCount G χ (hierarchyColorSet H χ
      (bipartiteMatchingLeftoverColors G M χ) j) (bipartiteMatchingUncovered G M) s(x, y) : ℝ)) :
    coloredNeighborsIn G χ (hierarchyColorSet H χ (bipartiteMatchingLeftoverColors G M χ) j) x
      (bipartiteMatchingUncovered G M) = ∅ ∨ coloredNeighborsIn G χ (hierarchyColorSet H χ
      (bipartiteMatchingLeftoverColors G M χ) j) y (bipartiteMatchingUncovered G M) = ∅ := by
  classical
  by_contra hNot; rw [not_or] at hNot
  have hMm := (isMaxColorMatching_iff.mp hMax).1; let R := bipartiteMatchingUncovered G M
  let C_j := hierarchyColorSet H χ (bipartiteMatchingLeftoverColors G M χ) j
  have hGe8 : 8 ≤ (coloredNeighborsIn G χ C_j x R).ncard +
      (coloredNeighborsIn G χ C_j y R).ncard := by
    rw [edgeRCount_mk] at hSum
    exact_mod_cast (by nlinarith [Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast ht :
      (1 : ℝ) ≤ t)] : (8 : ℝ) ≤ 8 * Real.sqrt (t : ℝ)).trans hSum
  have hPair : ∀ u v, M.Adj u v → (coloredNeighborsIn G χ C_j u R).Nonempty →
      4 ≤ (coloredNeighborsIn G χ C_j v R).ncard → False := by
    intro u v huvM ⟨w, hwIn⟩ hv4; obtain ⟨hwN, hwR⟩ := mem_coloredNeighborsIn_iff.mp hwIn
    obtain ⟨huw, hcuw⟩ := mem_coloredNeighbors_iff.mp hwN
    obtain ⟨z, hvz, hzR, hzw, hcvz, hcNe⟩ := exists_R_neighbor_avoid_color hχ C_j R v hv4 {w}
      (by simp) {χ ⟨s(u, w), huw⟩} (by simp)
    have hDisj : Disjoint ({u, w} : Set V) ({v, z} : Set V) := by
      rw [Set.disjoint_left]; rintro a (rfl | rfl) (rfl | rfl)
      exacts [huvM.ne rfl, (mem_bipartiteMatchingUncovered_iff.mp hzR) (M.edge_vert huvM),
        (mem_bipartiteMatchingUncovered_iff.mp hwR) (M.edge_vert huvM.symm),
        (Finset.notMem_singleton.mp hzw).symm rfl]
    have hColNe : χ ⟨s(u, w), huw⟩ ≠ χ ⟨s(v, z), hvz⟩ := Ne.symm (by simpa using hcNe)
    let cD := χ ⟨s(u, v), M.adj_sub huvM⟩
    by_cases huvH : (H j).Adj u v
    · have hSw {a b : V} (hab : G.Adj a b) : χ ⟨s(b, a), hab.symm⟩ = χ ⟨s(a, b), hab⟩ :=
        congrArg χ (Subtype.ext Sym2.eq_swap)
      obtain ⟨H'', c₁, c₂, hH''m, hV'', _, _, hCd, hcNe12, hc₁, hc₂, hSubC'', hc₁In, hc₂In⟩ :=
        claim_traceback_three hχ ht hji hi hHier huw.symm hvz.symm (fun h ↦
          (mem_bipartiteMatchingUncovered_iff.mp hwR) (hHM.1 h)) (fun h ↦
          (mem_bipartiteMatchingUncovered_iff.mp hzR) (hHM.1 h)) huvH (by simpa [Set.pair_comm]
          using hDisj) (by rw [hSw huw, hSw hvz]; exact hColNe) (hSw huw ▸ hcuw) (hSw hvz ▸ hcvz)
      refine surgery_contradict hMax (hHier.isMatching le_rfl) hHM (Set.empty_subset _)
        (Set.disjoint_empty _) hH''m ?_ {cD} {c₁, c₂} (by simpa using hSubC'') (fun _ h ↦ h.elim)
        (.inr ⟨hLt, by simp [hCd]⟩) (fun _ hc ↦ (Finset.mem_insert.mp hc).elim (· ▸ ⟨hc₁, hc₁In⟩)
        (fun h ↦ Finset.mem_singleton.mp h ▸ ⟨hc₂, hc₂In⟩)) (by simp [hcNe12])
      intro a ha; rcases hV'' ha with (h | h) | (rfl | rfl | rfl | rfl)
      exacts [.inl (.inl h), .inl (.inr h), .inl (.inl hwR), .inl (.inr ((H j).edge_vert huvH)),
        .inl (.inl hzR), .inl (.inr ((H j).edge_vert huvH.symm))]
    · obtain ⟨huH, hvH⟩ := not_mem_verts_of_not_adj hMm hHM (hHier.isMatching le_rfl) huvM huvH
      obtain ⟨H'', c₁, c₂, hH''m, hV'', _, _, hCd, hcNe12, hc₁, hc₂, hSubC'', hc₁In, hc₂In⟩ :=
        claim_traceback_two hχ ht hji hi hHier huw hvz huH (fun h ↦
          (mem_bipartiteMatchingUncovered_iff.mp hwR) (hHM.1 h)) hvH (fun h ↦
          (mem_bipartiteMatchingUncovered_iff.mp hzR) (hHM.1 h)) hDisj hColNe hcuw hcvz
      refine surgery_contradict hMax (hHier.isMatching le_rfl) hHM (Set.singleton_subset_iff.mpr
        (Subgraph.mem_edgeSet.mpr huvM)) (Set.disjoint_singleton_right.mpr huvH) hH''m ?_ {cD}
        {c₁, c₂} (by rw [Finset.coe_singleton]; exact Set.sdiff_subset.trans hSubC'')
        (fun e he ↦ .inl (Finset.mem_coe.mpr (Finset.mem_singleton.mpr (congrArg χ (Subtype.ext
        (Set.mem_singleton_iff.mp he) : e = ⟨s(u, v), M.adj_sub huvM⟩)))))
        (.inr ⟨hLt, by simp [hCd]⟩) (fun _ hc ↦ (Finset.mem_insert.mp hc).elim (· ▸ ⟨hc₁, hc₁In⟩)
        (fun h ↦ Finset.mem_singleton.mp h ▸ ⟨hc₂, hc₂In⟩)) (by simp [hcNe12])
      intro a ha; rcases hV'' ha with (h | h) | (rfl | rfl | rfl | rfl)
      exacts [.inl (.inl h), .inl (.inr h), .inr (by simp), .inl (.inl hwR), .inr (by simp),
        .inl (.inl hzR)]
  by_cases hy4 : 4 ≤ (coloredNeighborsIn G χ C_j y R).ncard
  · exact hPair x y hxy (Set.nonempty_iff_ne_empty.mpr hNot.1) hy4
  · exact hPair y x hxy.symm (Set.nonempty_iff_ne_empty.mpr hNot.2) (by omega)

private lemma double_counting_hPrime_card [Finite V] {G : SimpleGraph V} {χ : G.EdgeLabeling α}
    {n t k : ℕ} (ht : 1 ≤ t) (htn : t < n) (htPow : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (t : ℝ))
    (hBal : IsBalancedBipartite G n) {M H' : G.Subgraph} (hM : M.IsMatching)
    (hMcard : M.edgeSet.ncard = n - t) {C : Set α}
    (hLower : ∀ v ∈ bipartiteMatchingUncovered G M, Disjoint (coloredNeighbors G χ C v)
      (bipartiteMatchingUncovered G M) ∧ 4 * (k + 2) * t ≤ (coloredNeighbors G χ C v).ncard)
    (hOneSide : ∀ ⦃x y : V⦄, H'.Adj x y → coloredNeighborsIn G χ C x (bipartiteMatchingUncovered G
      M) = ∅ ∨ coloredNeighborsIn G χ C y (bipartiteMatchingUncovered G M) = ∅)
    (hMiss : ∀ e ∈ M.edgeSet \ H'.edgeSet, (edgeRCount G χ C (bipartiteMatchingUncovered G M) e :
      ℝ) < 8 * Real.sqrt (t : ℝ)) : 4 * (k + 1) * t ≤ H'.edgeSet.ncard := by
  classical
  let R := bipartiteMatchingUncovered G M; let R_fin := (Set.toFinite R).toFinset
  let M_fin := (Set.toFinite M.edgeSet).toFinset; let H'_fin := M_fin.filter (· ∈ H'.edgeSet)
  let F : V → Finset V := fun v ↦ (Set.toFinite (coloredNeighbors G χ C v)).toFinset
  let countE : Sym2 V → ℕ := fun e ↦ ∑ v ∈ R_fin, (e.toFinset.filter (· ∈ F v)).card
  have hRcard : R_fin.card = 2 * t := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact bipartiteMatchingUncovered_ncard_eq hM hBal htn.le hMcard
  have hLowerSum : R_fin.card * (4 * (k + 2) * t) ≤ ∑ e ∈ M_fin, countE e := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun v hv ↦ ?_).trans_eq Finset.sum_comm
    have hv' := hLower v ((Set.Finite.mem_toFinset _).mp hv)
    refine (by simpa [F, ← Set.ncard_coe_finset] using hv'.2 : 4 * (k + 2) * t ≤ (F v).card).trans
      ((Finset.card_le_card fun u hu ↦ ?_).trans Finset.card_biUnion_le)
    obtain ⟨w, huw, _⟩ := hM (by_contra fun h ↦ Set.disjoint_left.mp hv'.1
      ((Set.Finite.mem_toFinset _).mp hu) (mem_bipartiteMatchingUncovered_iff.mpr h))
    exact Finset.mem_biUnion.mpr ⟨s(u, w), (Set.Finite.mem_toFinset _).mpr (Subgraph.mem_edgeSet.mpr
      huw), Finset.mem_filter.mpr ⟨Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u w), hu⟩⟩
  have hCount : ∀ e : Sym2 V, countE e ≤ edgeRCount G χ C R e := fun e ↦ by
    induction e using Sym2.ind with | h x y =>
    have hIn (z : V) : (R_fin.filter (z ∈ F ·)).card = (coloredNeighborsIn G χ C z R).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp only [Finset.coe_filter, Set.mem_ofPred_eq,
        Set.Finite.mem_toFinset, R_fin, F, mem_coloredNeighborsIn_iff, mem_coloredNeighbors_iff]
      exact ⟨fun ⟨hvR, hadj, hc⟩ ↦ ⟨⟨hadj.symm, by simpa [Sym2.eq_swap] using hc⟩, hvR⟩,
        fun ⟨⟨hadj, hc⟩, hvR⟩ ↦ ⟨hvR, hadj.symm, by simpa [Sym2.eq_swap] using hc⟩⟩
    rw [edgeRCount_mk, ← hIn x, ← hIn y, Finset.card_filter, Finset.card_filter, ←
      Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ (Finset.card_le_card (fun u hu ↦ by
      rw [Finset.mem_filter, Sym2.mem_toFinset, Sym2.mem_iff] at hu; rcases hu.1 with rfl | rfl
      exacts [Finset.mem_union_left _ (by simp [hu.2]), Finset.mem_union_right _ (by simp [hu.2])]
      : s(x, y).toFinset.filter (· ∈ F v) ⊆ (if x ∈ F v then {x} else ∅) ∪ (if y ∈ F v then {y}
      else ∅))).trans ((Finset.card_union_le _ _).trans (by split_ifs <;> simp))
  have hH'term : ∀ e ∈ H'_fin, countE e ≤ R_fin.card := fun e he ↦ by
    induction e using Sym2.ind with | h x y =>
    have hLe := (hCount s(x, y)).trans_eq (edgeRCount_mk G χ C R x y)
    have hSubR (z : V) : (coloredNeighborsIn G χ C z R).ncard ≤ R_fin.card := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      exact Set.ncard_le_ncard (coloredNeighborsIn_subset_right G χ C z R) (Set.toFinite R)
    rcases hOneSide (Subgraph.mem_edgeSet.mp (Finset.mem_filter.mp he).2) with hE | hE <;>
      [rw [hE, Set.ncard_empty, zero_add] at hLe; rw [hE, Set.ncard_empty, add_zero] at hLe] <;>
      exact hLe.trans (hSubR _)
  by_contra hLt; push Not at hLt
  have hP1 : (∑ e ∈ H'_fin, (countE e : ℝ)) ≤ (H'.edgeSet.ncard : ℝ) * (2 * (t : ℝ)) := by
    have hC := Set.ncard_coe_finset H'_fin ▸ Set.ncard_le_ncard
      (fun e he ↦ ((Finset.mem_filter.mp he).2 : e ∈ H'.edgeSet)) (Set.toFinite _)
    exact_mod_cast (Finset.sum_le_sum hH'term).trans
      (by rw [Finset.sum_const, smul_eq_mul, hRcard]; exact Nat.mul_le_mul_right _ hC)
  have hP2 : (∑ e ∈ M_fin \ H'_fin, (countE e : ℝ)) < 8 * (t : ℝ) ^ 2 := by
    have hRemLt : ((M_fin \ H'_fin).card : ℝ) < (n : ℝ) := by
      exact_mod_cast lt_of_le_of_lt ((Finset.card_le_card Finset.sdiff_subset).trans_eq
        (by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hMcard])) (by omega : n - t < n)
    have htPos : 0 < 8 * Real.sqrt (t : ℝ) := by positivity
    have hSum : (∑ e ∈ M_fin \ H'_fin, (countE e : ℝ)) ≤
        8 * Real.sqrt (t : ℝ) * ((M_fin \ H'_fin).card : ℝ) :=
      (Finset.sum_le_card_nsmul _ _ _ fun e he ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
        exact (Nat.cast_le.mpr (hCount e)).trans (hMiss e ⟨(Set.Finite.mem_toFinset _).mp h1,
          fun h ↦ h2 (Finset.mem_filter.mpr ⟨h1, h⟩)⟩).le).trans_eq
        (by rw [nsmul_eq_mul, mul_comm])
    have hM := mul_le_mul_of_nonneg_left (le_mul_sqrt_of_rpow_le htPow) htPos.le
    exact lt_of_le_of_lt hSum (lt_of_lt_of_le (mul_lt_mul_of_pos_left hRemLt htPos)
      (by nlinarith [Real.sq_sqrt (Nat.cast_nonneg t)]))
  have hSL : (2 * (t : ℝ)) * (4 * ((k : ℝ) + 2) * (t : ℝ)) ≤ (∑ e ∈ H'_fin, (countE e : ℝ)) +
      (∑ e ∈ M_fin \ H'_fin, (countE e : ℝ)) := by
    exact_mod_cast (hRcard ▸ hLowerSum).trans_eq
      (by rw [← Finset.sum_sdiff (Finset.filter_subset (· ∈ H'.edgeSet) M_fin), add_comm])
  have hR : (H'.edgeSet.ncard : ℝ) + 1 ≤ 4 * (k + 1) * t := by exact_mod_cast Nat.succ_le_of_lt hLt
  nlinarith [(by exact_mod_cast ht : (1 : ℝ) ≤ t)]

private lemma step_next_rainbow [Finite V] {G : SimpleGraph V} {χ : G.EdgeLabeling α}
    (hχ : G.IsProperEdgeColoring χ) {n t k ℓ : ℕ} (ht : 1 ≤ t) (hkℓ : k + 1 ≤ ℓ)
    (hEll : (ℓ : ℝ) < Real.sqrt (t : ℝ) / 2) {M H_next : G.Subgraph}
    (hMax : IsMaxColorMatching G χ (n - t) M) {H₀ : ℕ → G.Subgraph}
    (hHier₀ : IsMatchingHierarchy G χ (bipartiteMatchingLeftoverColors G M χ)
      (bipartiteMatchingUncovered G M) t H₀ k) (hH₀le : H₀ k ≤ M) (hNext_le_M : H_next ≤ M)
    (hOne : ∀ e ∈ H_next.edgeSet, 8 * Real.sqrt (t : ℝ) ≤ (edgeRCount G χ (hierarchyColorSet H₀ χ
      (bipartiteMatchingLeftoverColors G M χ) k) (bipartiteMatchingUncovered G M) e : ℝ)) :
    IsRainbowSubgraph H_next χ := by
  classical
  by_contra hNot; rw [isRainbowSubgraph_iff] at hNot; push Not at hNot
  obtain ⟨e₁, e₂, he₁, he₂, hColEq, hne⟩ := hNot; have hMm := (isMaxColorMatching_iff.mp hMax).1
  suffices hFail : ∀ (a b : G.edgeSet), (a : Sym2 V) ∈ H_next.edgeSet → (b : Sym2 V) ∈
      H_next.edgeSet → (a : Sym2 V) ∉ (H₀ k).edgeSet → a ≠ b → χ a = χ b → False by
    by_cases h1 : (e₁ : Sym2 V) ∈ (H₀ k).edgeSet <;> by_cases h2 : (e₂ : Sym2 V) ∈ (H₀ k).edgeSet
    exacts [hne ((isRainbowSubgraph_iff.mp (hHier₀.isRainbow le_rfl)) h1 h2 hColEq),
      hFail e₂ e₁ he₂ he₁ h2 hne.symm hColEq.symm, hFail e₁ e₂ he₁ he₂ h1 hne hColEq,
      hFail e₁ e₂ he₁ he₂ h1 hne hColEq]
  rintro ⟨a, haG⟩ ⟨b, hbG⟩ haN hbN haNot0 habNe hColEq
  induction a using Sym2.ind with | h x y =>
  have hxyN : H_next.Adj x y := Subgraph.mem_edgeSet.mp haN
  by_cases hbIn0 : (b : Sym2 V) ∈ (H₀ k).edgeSet
  · obtain ⟨hx0, hy0⟩ :=
      not_mem_verts_of_not_adj hMm hH₀le (hHier₀.isMatching le_rfl) (hNext_le_M.2 hxyN) haNot0
    obtain ⟨H₁, cNew, hH₁m, hV₁, _, hCard₁, hcNew, hSubC₁, hcNewIn⟩ := claim_traceback_one hχ ht
      (Nat.lt_of_succ_le hkℓ) hEll hHier₀ haG hx0 hy0 (mem_hierarchyColorSet_iff.mpr (.inr
      (mem_subgraphColorSet_iff.mpr ⟨⟨b, hbG⟩, hbIn0, hColEq.symm⟩)))
    refine surgery_gain_one hMax (hHier₀.isMatching le_rfl) hH₀le (Set.singleton_subset_iff.mpr
      (Subgraph.mem_edgeSet.mpr (hNext_le_M.2 hxyN))) (Set.disjoint_singleton_right.mpr haNot0)
      hH₁m ?_ cNew hSubC₁ (fun e he ↦ by rw [subgraphColorSet_sup]; exact .inl (hSubC₁
      (mem_subgraphColorSet_iff.mpr ⟨⟨b, hbG⟩, hbIn0, ((congrArg χ (Subtype.ext
      (Set.mem_singleton_iff.mp he))).trans hColEq).symm⟩))) (.inl (by simp [hCard₁])) hcNew hcNewIn
    intro v hv; rcases hV₁ hv with (hvR | hv₀) | (rfl | rfl)
    exacts [.inl (.inl hvR), .inl (.inr hv₀), .inr (by simp), .inr (by simp)]
  · induction b using Sym2.ind with | h z w =>
    have hzwN : H_next.Adj z w := Subgraph.mem_edgeSet.mp hbN
    obtain ⟨p, hpZW, q, hpq, hqR, _, hcpq⟩ :=
      pick_colored_R_neighbor_avoid hχ ht (hOne s(z, w) hbN) ∅ (by simp)
    obtain ⟨hz0, hw0⟩ :=
      not_mem_verts_of_not_adj hMm hH₀le (hHier₀.isMatching le_rfl) (hNext_le_M.2 hzwN) hbIn0
    obtain ⟨H₁, cNew, hH₁m, hV₁, _, hCard₁, hcNew, hSubC₁, hcNewIn⟩ := claim_traceback_one hχ ht
      (Nat.lt_of_succ_le hkℓ) hEll hHier₀ hpq (hpZW.elim (· ▸ hz0) (· ▸ hw0)) (fun hq ↦
        (mem_bipartiteMatchingUncovered_iff.mp hqR) (hH₀le.1 hq)) hcpq
    refine surgery_gain_one hMax (hHier₀.isMatching le_rfl) hH₀le (Set.singleton_subset_iff.mpr
      (Subgraph.mem_edgeSet.mpr (hNext_le_M.2 hzwN))) (Set.disjoint_singleton_right.mpr hbIn0)
      hH₁m ?_ cNew hSubC₁ ?_ (.inl (by simp [hCard₁])) hcNew hcNewIn
    · intro v hv; rcases hV₁ hv with (hvR | hv₀) | (rfl | rfl)
      exacts [.inl (.inl hvR), .inl (.inr hv₀), .inr (Set.mem_iUnion₂.mpr ⟨s(z, w), rfl,
        by rcases hpZW with rfl | rfl <;> simp⟩), .inl (.inl hqR)]
    · intro e he; rw [subgraphColorSet_sup]; refine .inr (mem_subgraphColorSet_iff.mpr
        ⟨⟨s(x, y), haG⟩, ?_, hColEq.trans (congrArg χ (Subtype.ext
        (Set.mem_singleton_iff.mp he))).symm⟩)
      rw [submatchingOfEdgeSet_edgeSet_of_subset Set.sdiff_subset]; exact ⟨Subgraph.mem_edgeSet.mpr
        (hNext_le_M.2 hxyN), fun h ↦ h.elim haNot0 fun hEq' ↦ habNe (Subtype.ext hEq')⟩

private lemma step_next_uncovered_disjoint [Finite V] {G : SimpleGraph V} {χ : G.EdgeLabeling α}
    (hχ : G.IsProperEdgeColoring χ) {n t k ℓ : ℕ} (ht : 1 ≤ t) (hkℓ : k + 1 ≤ ℓ)
    (hEll : (ℓ : ℝ) < Real.sqrt (t : ℝ) / 2) {M H_next : G.Subgraph}
    (hMax : IsMaxColorMatching G χ (n - t) M) (hColLtNat : subgraphColorCount M χ < n - t)
    {H₀ : ℕ → G.Subgraph} (hHier₀ : IsMatchingHierarchy G χ (bipartiteMatchingLeftoverColors G M χ)
      (bipartiteMatchingUncovered G M) t H₀ k) (hH₀le : H₀ k ≤ M) (hNext_le_M : H_next ≤ M)
    (hOne : ∀ e ∈ H_next.edgeSet, 8 * Real.sqrt (t : ℝ) ≤ (edgeRCount G χ (hierarchyColorSet H₀ χ
      (bipartiteMatchingLeftoverColors G M χ) k) (bipartiteMatchingUncovered G M) e : ℝ)) :
    ∀ v ∈ bipartiteMatchingUncovered G M, Disjoint (coloredNeighbors G χ
      (bipartiteMatchingLeftoverColors G M χ ∪ subgraphColorSet H_next χ) v)
      (bipartiteMatchingUncovered G M) := by
  classical
  intro v hvR; have hMm := (isMaxColorMatching_iff.mp hMax).1
  let C₀ := bipartiteMatchingLeftoverColors G M χ; let C_k := hierarchyColorSet H₀ χ C₀ k
  rw [Set.disjoint_left]; intro z hzN hzR
  have hvNotM := mem_bipartiteMatchingUncovered_iff.mp hvR
  have hzNotM := mem_bipartiteMatchingUncovered_iff.mp hzR
  obtain ⟨hvz, hcvz⟩ := mem_coloredNeighbors_iff.mp hzN
  by_cases hcCk : χ ⟨s(v, z), hvz⟩ ∈ C_k
  · obtain ⟨H₁, cNew, hH₁m, hV₁, _, hCard₁, hcNew, hSubC₁, hcNewIn⟩ := claim_traceback_one hχ ht
      (Nat.lt_of_succ_le hkℓ) hEll hHier₀ hvz (fun h ↦ hvNotM (hH₀le.1 h))
      (fun h ↦ hzNotM (hH₀le.1 h)) hcCk
    refine surgery_gain_one hMax (hHier₀.isMatching le_rfl) hH₀le (Set.empty_subset _)
      (Set.disjoint_empty _) hH₁m ?_ cNew hSubC₁ (fun _ h ↦ False.elim h)
      (.inr ⟨hColLtNat, by simp [hCard₁]⟩) hcNew hcNewIn
    intro a ha; rcases hV₁ ha with (h | h) | (rfl | rfl)
    exacts [.inl (.inl h), .inl (.inr h), .inl (.inl hvR), .inl (.inl hzR)]
  · obtain ⟨⟨e, heG⟩, heN, heCol⟩ := mem_subgraphColorSet_iff.mp
      (hcvz.elim (fun h ↦ False.elim (hcCk (mem_hierarchyColorSet_iff.mpr (.inl h)))) id)
    induction e using Sym2.ind with | h x y =>
    have hxyN : H_next.Adj x y := Subgraph.mem_edgeSet.mp heN
    have hxyNot0 : s(x, y) ∉ (H₀ k).edgeSet := fun h ↦ hcCk (mem_hierarchyColorSet_iff.mpr (.inr
      (mem_subgraphColorSet_iff.mpr ⟨⟨s(x, y), heG⟩, h, heCol⟩)))
    obtain ⟨a, haXY, p, hap, hpR, hpAvoid, hcap⟩ :=
      pick_colored_R_neighbor_avoid hχ ht (hOne s(x, y) heN) {v, z} Finset.card_le_two
    obtain ⟨hx0, hy0⟩ :=
      not_mem_verts_of_not_adj hMm hH₀le (hHier₀.isMatching le_rfl) (hNext_le_M.2 hxyN) hxyNot0
    obtain ⟨H₁, cNew, hH₁m, hV₁, _, hCard₁, hcNew, hSubC₁, hcNewIn⟩ := claim_traceback_one_avoid hχ
      ht (Nat.lt_of_succ_le hkℓ) hEll hHier₀ hap (haXY.elim (· ▸ hx0) (· ▸ hy0)) (fun hp ↦
      (mem_bipartiteMatchingUncovered_iff.mp hpR) (hH₀le.1 hp)) hcap {v, z} Finset.card_le_two
    have hDisjVZ : Disjoint H₁.verts (G.subgraphOfAdj hvz).verts := by
      rw [subgraphOfAdj_verts, Set.disjoint_right]; rintro u (rfl | rfl) hH
      all_goals
        have huM : u ∉ M.verts := by first | exact hvNotM | exact hzNotM
        rcases hV₁ hH with (⟨_, hAv⟩ | hu₀) | (rfl | rfl)
        exacts [hAv (by simp), huM (hH₀le.1 hu₀), huM (hNext_le_M.1 (haXY.elim
          (· ▸ H_next.edge_vert hxyN) (· ▸ H_next.edge_vert hxyN.symm))), hpAvoid (by simp)]
    refine surgery_gain_one hMax (hHier₀.isMatching le_rfl) hH₀le (Set.singleton_subset_iff.mpr
      (Subgraph.mem_edgeSet.mpr (hNext_le_M.2 hxyN))) (Set.disjoint_singleton_right.mpr hxyNot0)
      (isMatching_sup_of_disjoint_verts hH₁m (Subgraph.IsMatching.subgraphOfAdj hvz) hDisjVZ)
      ?_ cNew (hSubC₁.trans (subgraphColorSet_mono_le χ le_sup_left)) (fun e' he' ↦ by
        rw [subgraphColorSet_sup, subgraphColorSet_sup]; refine .inl (.inr ?_)
        rw [subgraphColorSet_subgraphOfAdj]; exact (congrArg χ (Subtype.ext
          (Set.mem_singleton_iff.mp he'))).trans heCol) (.inr ⟨hColLtNat, by
        rw [edgeSet_ncard_sup_of_disjoint_verts hDisjVZ, edgeSet_subgraphOfAdj, Set.ncard_singleton,
          Set.ncard_singleton, hCard₁]⟩) hcNew (by rw [subgraphColorSet_sup]; exact .inl hcNewIn)
    intro u hu; rw [Subgraph.verts_sup, subgraphOfAdj_verts] at hu
    rcases hu with hu₁ | (rfl | rfl)
    · rcases hV₁ hu₁ with (⟨huR, _⟩ | hu₀) | (rfl | rfl)
      exacts [.inl (.inl huR), .inl (.inr hu₀), .inr (Set.mem_iUnion₂.mpr ⟨s(x, y), rfl,
        haXY.elim (fun h ↦ h ▸ Sym2.mem_mk_left x y) (fun h ↦ h ▸ Sym2.mem_mk_right x y)⟩),
        .inl (.inl hpR)]
    exacts [.inl (.inl hvR), .inl (.inl hzR)]

private def extendHier {G : SimpleGraph V} (H₀ : ℕ → G.Subgraph) (k : ℕ) (H_next : G.Subgraph)
    (m : ℕ) : G.Subgraph :=
  if m ≤ k then H₀ m else H_next

private lemma step_matchingHierarchy [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {χ : G.EdgeLabeling α} (hχ : G.IsProperEdgeColoring χ) {c : ℝ} {n t k ℓ : ℕ}
    (ht : 1 ≤ t) (htn : t < n) (htPow : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (t : ℝ))
    (hBal : IsBalancedBipartite G n) (hDeg : ∀ v : V, c * (n : ℝ) ≤ (G.degree v : ℝ))
    (hkℓ : k + 1 ≤ ℓ) (hEll : (ℓ : ℝ) < Real.sqrt (t : ℝ) / 2) {M : G.Subgraph}
    (hMax : IsMaxColorMatching G χ (n - t) M) (hColLt : (subgraphColorCount M χ : ℝ) ≤
      c * (n : ℝ) - 8 * (t : ℝ)) (hColLtNat : subgraphColorCount M χ < n - t)
    {H₀ : ℕ → G.Subgraph} (hHier₀ : IsMatchingHierarchy G χ
      (bipartiteMatchingLeftoverColors G M χ) (bipartiteMatchingUncovered G M) t H₀ k)
    (hH₀le : H₀ k ≤ M) : ∃ H_next : G.Subgraph, IsMatchingHierarchy G χ
      (bipartiteMatchingLeftoverColors G M χ) (bipartiteMatchingUncovered G M) t
      (extendHier H₀ k H_next) (k + 1) ∧ H_next ≤ M := by
  classical
  obtain ⟨hMm, hMcard, _⟩ := isMaxColorMatching_iff.mp hMax
  let C₀ := bipartiteMatchingLeftoverColors G M χ; let R := bipartiteMatchingUncovered G M
  let C_k := hierarchyColorSet H₀ χ C₀ k; let H' := submatchingOfEdgeSet M
    {e ∈ M.edgeSet | 8 * Real.sqrt (t : ℝ) ≤ (edgeRCount G χ C_k R e : ℝ)}
  have hH'edge (e : Sym2 V) : e ∈ H'.edgeSet ↔ e ∈ M.edgeSet ∧ 8 * Real.sqrt (t : ℝ) ≤
      (edgeRCount G χ C_k R e : ℝ) := by simp [H']
  have hH'le : H' ≤ M := submatchingOfEdgeSet_le _ _
  have hSubE : (H₀ k).edgeSet ⊆ H'.edgeSet := fun e he ↦ (hH'edge e).mpr ⟨Subgraph.edgeSet_mono
      hH₀le he, by cases k with | zero => simp [hHier₀.bot] at he | succ m =>
    induction e using Sym2.ind with | h x y =>
    have hE := (hHier₀.adj_cond le_rfl (Subgraph.mem_edgeSet.mp he)).2
    rw [← Nat.cast_add, ← edgeRCount_mk] at hE; exact hE.trans (Nat.cast_le.mpr
      (edgeRCount_mono (hHier₀.colorSet_mono (Nat.le_succ m) le_rfl) R s(x, y)))⟩
  have hH₀_le_H' : H₀ k ≤ H' := ⟨fun _ hv ↦ let ⟨_, hw, _⟩ := (hHier₀.isMatching le_rfl) hv
    H'.edge_vert (Subgraph.mem_edgeSet.mp (hSubE hw)),
    fun _ _ h ↦ Subgraph.mem_edgeSet.mp (hSubE h)⟩
  have hOneSide : ∀ ⦃x y : V⦄, H'.Adj x y → coloredNeighborsIn G χ C_k x R = ∅ ∨
      coloredNeighborsIn G χ C_k y R = ∅ := fun {x y} hxy ↦ step_oneSideEmpty hχ ht
    (Nat.lt_of_succ_le hkℓ) hEll hMax hColLtNat hHier₀ hH₀le (hH'le.2 hxy) ((hH'edge _).mp hxy).2
  have hH'card := double_counting_hPrime_card ht htn htPow hBal hMm hMcard
    (fun v hv ↦ hHier₀.uncovered_cond le_rfl hv) hOneSide fun e ⟨heM, heNot⟩ ↦
      by_contra fun hGe ↦ heNot ((hH'edge e).mpr ⟨heM, le_of_not_gt hGe⟩)
  obtain ⟨H_next, hH₀_next, hNext_H', hNext_m, hNext_card⟩ := exists_submatching_between
    (hHier₀.isMatching le_rfl) (isMatching_submatchingOfEdgeSet hMm _) hH₀_le_H' (d := 4 * t) (by
      rw [hHier₀.edgeSet_ncard le_rfl]; linarith [show 4 * k * t + 4 * t = 4 * (k + 1) * t by ring])
  have hNext_le_M : H_next ≤ M := hNext_H'.trans hH'le
  have hNext_card' : H_next.edgeSet.ncard = 4 * (k + 1) * t := by
    rw [hNext_card, hHier₀.edgeSet_ncard le_rfl]; ring
  have hOneBound : ∀ e ∈ H_next.edgeSet, 8 * Real.sqrt (t : ℝ) ≤ (edgeRCount G χ C_k R e : ℝ) :=
    fun e he ↦ ((hH'edge e).mp (Subgraph.edgeSet_mono hNext_H' he)).2
  have hNext_rain := step_next_rainbow hχ ht hkℓ hEll hMax hHier₀ hH₀le hNext_le_M hOneBound
  have hUncovDisj := step_next_uncovered_disjoint hχ ht hkℓ hEll hMax hColLtNat hHier₀ hH₀le
    hNext_le_M hOneBound
  have hExLe {m} (hm : m ≤ k) : extendHier H₀ k H_next m = H₀ m := by simp [extendHier, hm]
  have hExSucc : extendHier H₀ k H_next (k + 1) = H_next := by simp [extendHier]
  have hLift (P : ℕ → G.Subgraph → Prop) (h0 : ∀ m ≤ k, P m (H₀ m)) (h1 : P (k + 1) H_next) :
      ∀ m ≤ k + 1, P m (extendHier H₀ k H_next m) := fun m hm ↦ (Nat.lt_or_eq_of_le hm).elim
    (fun h ↦ by rw [hExLe (Nat.lt_succ_iff.mp h)]; exact h0 m (Nat.lt_succ_iff.mp h))
    (fun h ↦ by subst h; rw [hExSucc]; exact h1)
  refine ⟨H_next, ?_, hNext_le_M⟩; rw [isMatchingHierarchy_def]
  refine ⟨by rw [hExLe (Nat.zero_le k)]; exact hHier₀.bot, hLift (fun _ H ↦ H.IsMatching)
    (fun _ h ↦ hHier₀.isMatching h) hNext_m, fun m hm ↦ ?_, hLift (fun _ H ↦ Disjoint H.verts R)
    (fun _ h ↦ hHier₀.disjoint_verts h) (Set.disjoint_left.mpr fun _ hv hR ↦
      (mem_bipartiteMatchingUncovered_iff.mp hR) (hNext_le_M.1 hv)),
    hLift (fun _ H ↦ IsRainbowSubgraph H χ) (fun _ h ↦ hHier₀.isRainbow h) hNext_rain,
    hLift (fun m H ↦ H.edgeSet.ncard = 4 * m * t) (fun _ h ↦ hHier₀.edgeSet_ncard h) hNext_card',
    fun m hm x y hxy ↦ ?_, fun m hm v hv ↦ ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with h | rfl
    · rw [hExLe h.le, hExLe h]; exact hHier₀.step_le h
    · rw [hExLe le_rfl, hExSucc]; exact hH₀_next
  · rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · rw [hExLe (Nat.lt_succ_iff.mp hlt)] at hxy; simpa only [hierarchyColorSet_def,
        hExLe (Nat.sub_le_of_le_add (by omega))] using hHier₀.adj_cond (Nat.lt_succ_iff.mp hlt) hxy
    · rw [hExSucc] at hxy; rw [show hierarchyColorSet (extendHier H₀ k H_next) χ C₀ (k + 1 - 1) =
        C_k from by simp only [Nat.add_sub_cancel, hierarchyColorSet_def, hExLe le_rfl, C_k]]
      refine ⟨hOneSide (hNext_H'.2 hxy), ?_⟩
      simpa only [edgeRCount_mk, Nat.cast_add, R] using hOneBound s(x, y) hxy
  · rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · simpa only [hierarchyColorSet_def, hExLe (Nat.lt_succ_iff.mp hlt)] using
        hHier₀.uncovered_cond (Nat.lt_succ_iff.mp hlt) hv
    · rw [hierarchyColorSet_def, hExSucc]; refine ⟨hUncovDisj v hv, ?_⟩
      let B := subgraphColorSet M χ \ subgraphColorSet H_next χ
      have hIneq := ncard_neighborSet_add_inter_le hχ (finite_subgraphColorSet M χ).sdiff
        (fun c ⟨hcA, hcN⟩ ↦ if hcM : c ∈ subgraphColorSet M χ then .inr (by_contra fun h ↦ hcN
        ⟨hcM, h⟩) else .inl (mem_bipartiteMatchingLeftoverColors_iff.mpr ⟨hcA, hcM⟩) :
        allColorSet G χ \ B ⊆ C₀ ∪ subgraphColorSet H_next χ) v
      have hDiff : (B.ncard : ℝ) + ((4 * (k + 1) * t : ℕ) : ℝ) = (subgraphColorCount M χ : ℝ) := by
        exact_mod_cast (hNext_rain.colorCount_eq.trans hNext_card') ▸
          subgraphColorCount_sdiff_add (Subgraph.edgeSet_mono hNext_le_M) χ
      have hDegIneq : c * (n : ℝ) ≤ ((coloredNeighbors G χ (C₀ ∪ subgraphColorSet H_next χ)
          v).ncard : ℝ) + (B.ncard : ℝ) := (hDeg v).trans (by
        rw [← G.ncard_neighborSet]; exact_mod_cast (Nat.le_add_right _ _).trans hIneq)
      exact_mod_cast (by push_cast at hDiff ⊢; linarith : ((4 * ((k + 1) + 2) * t : ℕ) : ℝ) ≤
        ((coloredNeighbors G χ (C₀ ∪ subgraphColorSet H_next χ) v).ncard : ℝ))

/-- Key lemma `\label{lem:matchingkey}`: if a color-maximizing `(n - t)`-matching `M` has at most
`c * n - 8 * t` colors, then for any `ℓ < t^{1/2} / 2` there exists an `ℓ`-stage rainbow matching
hierarchy `H 0 ≤ ... ≤ H ℓ ≤ M` with `(H i).edgeSet.ncard = 4 * i * t`. -/
theorem exists_matchingHierarchy_of_color_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {χ : G.EdgeLabeling α} (hχ : G.IsProperEdgeColoring χ) {c : ℝ} (hc₁ : c ≤ 1) {n t ℓ : ℕ}
    (ht : 1 ≤ t) (htn : t < n) (htPow : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (t : ℝ))
    (hBal : IsBalancedBipartite G n) (hDeg : ∀ v : V, c * (n : ℝ) ≤ (G.degree v : ℝ))
    (hEll : (ℓ : ℝ) < Real.sqrt (t : ℝ) / 2) {M : G.Subgraph}
    (hMax : IsMaxColorMatching G χ (n - t) M)
    (hColLt : (subgraphColorCount M χ : ℝ) ≤ c * (n : ℝ) - 8 * (t : ℝ)) :
    ∃ H : ℕ → G.Subgraph, IsMatchingHierarchy G χ (bipartiteMatchingLeftoverColors G M χ)
      (bipartiteMatchingUncovered G M) t H ℓ ∧ H ℓ ≤ M := by
  have hColLtNat : subgraphColorCount M χ < n - t := by exact_mod_cast (by
    rw [Nat.cast_sub htn.le]; linarith [mul_le_of_le_one_left (Nat.cast_nonneg n) hc₁,
      (by exact_mod_cast ht : (1 : ℝ) ≤ t)] : (subgraphColorCount M χ : ℝ) < (n - t : ℕ))
  suffices hInd : ∀ k ≤ ℓ, ∃ H : ℕ → G.Subgraph, IsMatchingHierarchy G χ
      (bipartiteMatchingLeftoverColors G M χ) (bipartiteMatchingUncovered G M) t H k ∧ H k ≤ M from
    hInd ℓ le_rfl
  intro k; induction k with
  | zero =>
    have h0 : ∀ (P : ℕ → Prop), P 0 → ∀ m ≤ 0, P m := fun _ h _ hm ↦ (Nat.le_zero.mp hm) ▸ h
    refine fun _ ↦ ⟨fun _ ↦ ⊥, ?_, bot_le⟩; rw [isMatchingHierarchy_def]
    refine ⟨rfl, h0 _ (fun _ h ↦ False.elim h), fun _ _ ↦ by omega, h0 _ (by simp), h0 _
      (isRainbowSubgraph_bot χ), h0 _ (by simp), fun _ _ _ _ hxy ↦ by simp at hxy,
      fun _ hm v hv ↦ by
      obtain rfl := Nat.le_zero.mp hm; rw [hierarchyColorSet_zero_of_bot rfl]
      exact ⟨bipartiteMatchingUncovered_def G M ▸ Set.disjoint_sdiff_right.mono_left
        (coloredNeighbors_leftover_subset_verts hMax hColLtNat hv),
        by simpa using le_ncard_coloredNeighbors_leftover hχ (hDeg v) hColLt⟩⟩
  | succ k ih =>
    intro hk1; obtain ⟨H₀, hHier₀, hH₀le⟩ := ih (Nat.le_of_succ_le hk1)
    obtain ⟨H_next, hHier₁, _⟩ :=
      step_matchingHierarchy hχ ht htn htPow hBal hDeg hk1 hEll hMax hColLt hColLtNat hHier₀ hH₀le
    exact ⟨extendHier H₀ k H_next, hHier₁, by simp [extendHier, ‹H_next ≤ M›]⟩

end Papers.arxiv_2602_23801
