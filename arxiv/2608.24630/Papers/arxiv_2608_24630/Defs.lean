module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Bartłomiej Bosek, Yann
   Disser, Andreas Emil Feldmann, Grzegorz Gutowski, Katarzyna Kępińska, Paweł Putra, Anna
   Zych-Pawlewicz, "Online and Incremental Fractional Vertex Cover on Trees", arXiv:2608.24630,
   https://arxiv.org/abs/2608.24630, DOI: https://doi.org/10.4230/LIPIcs.ESA.2026.158. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SimpleGraph.KonigEgervary

/-!
# Core Definitions, Duality, and Rooted-Forest Infrastructure

This module defines the shared mathematical objects for `arXiv:2608.24630`
("Online and Incremental Fractional Vertex Cover on Trees", Sections 2–3):

- Fractional vertex covers (`IsFracVertexCover`), fractional matchings (`IsFracMatching`),
  and the minimum fractional vertex cover weight `optFrac`.
- Weak LP duality between fractional matchings and fractional vertex covers
  (`fracMatchingWeight_le_fracVertexCoverWeight`), and bipartite/forest integrality
  (`optFrac_eq_vertexCoverNum_of_isBipartite`, `optFrac_eq_vertexCoverNum_of_isAcyclic`) via
  `PaperLib.Combinatorics.SimpleGraph.KonigEgervary`.
- Edge presentation orders (`EdgeOrder`), prefix graphs `G_t = ord.prefixGraph t`,
  incremental/online fractional vertex cover sequences (`IsIncrementalFracVertexCover`),
  competitiveness (`IsCompetitive`), and subgraph monotonicity of best competitive ratio
  (Section 3.1, lines 427–430).
- Rooted-forest parent-child orientations (`forestDepth`, `IsForestParent`) agreeing with
  `PaperLib.Combinatorics.SimpleGraph.RootedTree` on trees.
-/

public section

namespace Papers.arxiv_2608_24630

open SimpleGraph

/-! ### Fractional Vertex Cover and Fractional Matching -/

section FractionalCover

variable {V : Type*}

/-- A fractional vertex cover of a simple graph `G` is a vertex weighting `f : V → ℝ`
with `0 ≤ f v ≤ 1` for every vertex `v` and `1 ≤ f u + f v` for every edge `{u, v}` of `G`
(Section 2, lines 213–215). -/
def IsFracVertexCover (G : SimpleGraph V) (f : V → ℝ) : Prop :=
  (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧ ∀ ⦃u v⦄, G.Adj u v → 1 ≤ f u + f v

/-- Characterization of `IsFracVertexCover`. -/
theorem isFracVertexCover_iff {G : SimpleGraph V} {f : V → ℝ} :
    IsFracVertexCover G f ↔
      (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧ ∀ ⦃u v⦄, G.Adj u v → 1 ≤ f u + f v :=
  Iff.rfl

/-- Nonnegativity of vertex weights in a fractional vertex cover. -/
theorem IsFracVertexCover.nonneg {G : SimpleGraph V} {f : V → ℝ}
    (hf : IsFracVertexCover G f) (v : V) : 0 ≤ f v :=
  (hf.1 v).1

/-- Upper bound `f v ≤ 1` on vertex weights in a fractional vertex cover. -/
theorem IsFracVertexCover.le_one {G : SimpleGraph V} {f : V → ℝ}
    (hf : IsFracVertexCover G f) (v : V) : f v ≤ 1 :=
  (hf.1 v).2

/-- Covering condition `1 ≤ f u + f v` on adjacent vertices in a fractional vertex cover. -/
theorem IsFracVertexCover.cover {G : SimpleGraph V} {f : V → ℝ}
    (hf : IsFracVertexCover G f) {u v : V} (h : G.Adj u v) : 1 ≤ f u + f v :=
  hf.2 h

/-- A fractional vertex cover of `G'` is also a fractional vertex cover of any subgraph `G ≤ G'`. -/
theorem IsFracVertexCover.anti {G G' : SimpleGraph V} {f : V → ℝ}
    (hGG' : G ≤ G') (hf : IsFracVertexCover G' f) : IsFracVertexCover G f :=
  ⟨hf.1, fun _ _ hadj ↦ hf.2 (hGG' hadj)⟩

/-- The constant-1 function is a fractional vertex cover of any simple graph. -/
theorem isFracVertexCover_const_one (G : SimpleGraph V) :
    IsFracVertexCover G (fun _ ↦ 1) :=
  ⟨fun _ ↦ ⟨by norm_num, le_rfl⟩, fun _ _ _ ↦ by norm_num⟩

/-- The indicator of an integral vertex cover `C : Finset V` is a fractional vertex cover. -/
theorem isFracVertexCover_indicator_of_isVertexCover [DecidableEq V] {G : SimpleGraph V}
    {C : Finset V} (hC : G.IsVertexCover (C : Set V)) :
    IsFracVertexCover G (fun v ↦ if v ∈ C then (1 : ℝ) else 0) := by
  refine ⟨fun v ↦ ?_, fun u v hadj ↦ ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rcases hC hadj with hu | hv
    · have hu' : u ∈ C := hu
      simp only [hu', ↓reduceIte]
      split_ifs <;> norm_num
    · have hv' : v ∈ C := hv
      simp only [hv', ↓reduceIte]
      split_ifs <;> norm_num

/-- Total weight `∑ v, f v` of a vertex weighting `f` on a finite vertex set. -/
def fracVertexCoverWeight [Fintype V] (f : V → ℝ) : ℝ :=
  ∑ v : V, f v

/-- Explicit sum formula for `fracVertexCoverWeight`. -/
theorem fracVertexCoverWeight_eq_sum [Fintype V] (f : V → ℝ) :
    fracVertexCoverWeight f = ∑ v : V, f v := by
  rfl

/-- The total weight of a fractional vertex cover is nonnegative. -/
theorem fracVertexCoverWeight_nonneg [Fintype V] {G : SimpleGraph V} {f : V → ℝ}
    (hf : IsFracVertexCover G f) : 0 ≤ fracVertexCoverWeight f :=
  Finset.sum_nonneg fun v _ ↦ hf.nonneg v

/-- The total weight of the indicator of a finset `C` equals `#C`. -/
theorem fracVertexCoverWeight_indicator [Fintype V] [DecidableEq V] (C : Finset V) :
    fracVertexCoverWeight (fun v ↦ if v ∈ C then (1 : ℝ) else 0) = (C.card : ℝ) := by
  simp [fracVertexCoverWeight]

/-- The minimum fractional vertex cover weight `OPT(G)` of a finite simple graph `G`
(Section 2, line 227). -/
noncomputable def optFrac [Fintype V] (G : SimpleGraph V) : ℝ :=
  sInf {c : ℝ | ∃ f : V → ℝ, IsFracVertexCover G f ∧ fracVertexCoverWeight f = c}

private lemma optFrac_set_nonempty [Fintype V] (G : SimpleGraph V) :
    {c : ℝ | ∃ f : V → ℝ, IsFracVertexCover G f ∧ fracVertexCoverWeight f = c}.Nonempty :=
  ⟨fracVertexCoverWeight (fun _ : V ↦ (1 : ℝ)), fun _ ↦ 1, isFracVertexCover_const_one G, rfl⟩

private lemma optFrac_set_bddBelow [Fintype V] (G : SimpleGraph V) :
    BddBelow {c : ℝ | ∃ f : V → ℝ, IsFracVertexCover G f ∧ fracVertexCoverWeight f = c} :=
  ⟨0, by rintro c ⟨f, hf, rfl⟩; exact fracVertexCoverWeight_nonneg hf⟩

/-- The minimum fractional vertex cover weight `optFrac G` is nonnegative. -/
theorem optFrac_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ optFrac G :=
  le_csInf (optFrac_set_nonempty G)
    (by rintro c ⟨f, hf, rfl⟩; exact fracVertexCoverWeight_nonneg hf)

/-- Every fractional vertex cover has weight at least `optFrac G`. -/
theorem optFrac_le_of_isFracVertexCover [Fintype V] {G : SimpleGraph V} {f : V → ℝ}
    (hf : IsFracVertexCover G f) : optFrac G ≤ fracVertexCoverWeight f :=
  csInf_le (optFrac_set_bddBelow G) ⟨f, hf, rfl⟩

/-- Characterization of lower bounds on `optFrac G`. -/
theorem le_optFrac_iff [Fintype V] {G : SimpleGraph V} {B : ℝ} :
    B ≤ optFrac G ↔ ∀ f : V → ℝ, IsFracVertexCover G f → B ≤ fracVertexCoverWeight f := by
  constructor
  · intro hB f hf
    exact hB.trans (optFrac_le_of_isFracVertexCover hf)
  · intro hB
    exact le_csInf (optFrac_set_nonempty G) (by rintro c ⟨f, hf, rfl⟩; exact hB f hf)

/-- `optFrac` is monotone with respect to graph inclusion `G ≤ G'`. -/
theorem optFrac_mono [Fintype V] {G G' : SimpleGraph V} (h : G ≤ G') :
    optFrac G ≤ optFrac G' := by
  rw [le_optFrac_iff]
  intro f hf
  exact optFrac_le_of_isFracVertexCover (hf.anti h)

/-- Every integral vertex cover `C` of `G` upper-bounds `optFrac G` by `#C`. -/
theorem optFrac_le_card_of_isVertexCover [Fintype V] {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsVertexCover (C : Set V)) : optFrac G ≤ (C.card : ℝ) := by
  classical
  have h1 := optFrac_le_of_isFracVertexCover (isFracVertexCover_indicator_of_isVertexCover hC)
  rwa [fracVertexCoverWeight_indicator] at h1

/-- If `G` has at least one edge, then `1 ≤ optFrac G`. -/
theorem one_le_optFrac_of_adj [Fintype V] {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    1 ≤ optFrac G := by
  classical
  rw [le_optFrac_iff]
  intro f hf
  have hne : u ≠ v := huv.ne
  have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hsum : ∑ x ∈ ({u, v} : Finset V), f x ≤ fracVertexCoverWeight f :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hf.nonneg x
  rw [Finset.sum_pair hne] at hsum
  exact (hf.cover huv).trans hsum

/-- If `G` has at least one edge, then `0 < optFrac G`. -/
theorem optFrac_pos_of_adj [Fintype V] {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    0 < optFrac G :=
  lt_of_lt_of_le zero_lt_one (one_le_optFrac_of_adj huv)

/-- Sum of edge weights `m e` over all edges incident to vertex `v`. -/
noncomputable def incidentEdgeWeight [Fintype V] (m : Sym2 V → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ e : Sym2 V, if v ∈ e then m e else 0

/-- Explicit sum formula for `incidentEdgeWeight` under any `DecidableEq V`. -/
theorem incidentEdgeWeight_eq_sum [Fintype V] [DecidableEq V] (m : Sym2 V → ℝ) (v : V) :
    incidentEdgeWeight m v = ∑ e : Sym2 V, if v ∈ e then m e else 0 := by
  classical
  unfold incidentEdgeWeight
  convert rfl

/-- Scaling property of `incidentEdgeWeight`. -/
theorem incidentEdgeWeight_const_mul [Fintype V] (c : ℝ) (m : Sym2 V → ℝ) (v : V) :
    incidentEdgeWeight (fun e ↦ c * m e) v = c * incidentEdgeWeight m v := by
  classical
  rw [incidentEdgeWeight_eq_sum, incidentEdgeWeight_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

/-- Total weight `∑ e, m e` of an edge weighting `m : Sym2 V → ℝ`. -/
noncomputable def fracMatchingWeight [Fintype V] (m : Sym2 V → ℝ) : ℝ := by
  classical
  exact ∑ e : Sym2 V, m e

/-- Explicit sum formula for `fracMatchingWeight`. -/
theorem fracMatchingWeight_eq_sum [Fintype V] (m : Sym2 V → ℝ) :
    fracMatchingWeight m = ∑ e : Sym2 V, m e := by
  classical
  unfold fracMatchingWeight
  convert rfl

/-- Scaling property of `fracMatchingWeight`. -/
theorem fracMatchingWeight_const_mul [Fintype V] (c : ℝ) (m : Sym2 V → ℝ) :
    fracMatchingWeight (fun e ↦ c * m e) = c * fracMatchingWeight m := by
  classical
  rw [fracMatchingWeight_eq_sum, fracMatchingWeight_eq_sum, Finset.mul_sum]

/-- A fractional matching of `G` is a nonnegative edge weighting `m : Sym2 V → ℝ` supported on
`G.edgeSet` such that the incident weight at every vertex `v` is at most `1`
(Section 2, lines 235–236). -/
def IsFracMatching [Fintype V] (G : SimpleGraph V) (m : Sym2 V → ℝ) : Prop :=
  (∀ e, 0 ≤ m e) ∧ (∀ e, e ∉ G.edgeSet → m e = 0) ∧ ∀ v, incidentEdgeWeight m v ≤ 1

/-- Characterization of `IsFracMatching`. -/
theorem isFracMatching_iff [Fintype V] {G : SimpleGraph V} {m : Sym2 V → ℝ} :
    IsFracMatching G m ↔
      (∀ e, 0 ≤ m e) ∧ (∀ e, e ∉ G.edgeSet → m e = 0) ∧ ∀ v, incidentEdgeWeight m v ≤ 1 :=
  Iff.rfl

/-- Every edge weight in a fractional matching lies in `[0, 1]`. -/
theorem IsFracMatching.le_one [Fintype V] {G : SimpleGraph V} {m : Sym2 V → ℝ}
    (hm : IsFracMatching G m) (e : Sym2 V) : m e ≤ 1 := by
  classical
  by_cases he : e ∈ G.edgeSet
  · rcases e with ⟨u, v⟩
    have hmem : u ∈ s(u, v) := Sym2.mem_mk_left u v
    have hle : (if u ∈ s(u, v) then m s(u, v) else 0) ≤ incidentEdgeWeight m u := by
      unfold incidentEdgeWeight
      convert Finset.single_le_sum (f := fun e' : Sym2 V ↦ if u ∈ e' then m e' else 0)
        (fun e' _ ↦ by split_ifs <;> [exact hm.1 e'; exact le_rfl])
        (Finset.mem_univ (s(u, v)))
    simp only [hmem, ↓reduceIte] at hle
    exact hle.trans (hm.2.2 u)
  · rw [hm.2.1 e he]
    norm_num

/-- **Weak LP duality** between fractional matchings and fractional vertex covers:
for any fractional matching `m` and fractional vertex cover `f` of `G`,
`fracMatchingWeight m ≤ fracVertexCoverWeight f` (Section 2, lines 313, 385–386). -/
theorem fracMatchingWeight_le_fracVertexCoverWeight [Fintype V] {G : SimpleGraph V}
    {m : Sym2 V → ℝ} {f : V → ℝ}
    (hm : IsFracMatching G m) (hf : IsFracVertexCover G f) :
    fracMatchingWeight m ≤ fracVertexCoverWeight f := by
  classical
  have h1 : ∀ e : Sym2 V, m e ≤ ∑ v : V, if v ∈ e then m e * f v else 0 := by
    intro e
    by_cases he : e ∈ G.edgeSet
    · rcases e with ⟨u, v⟩
      have hadj : G.Adj u v := he
      have hne : u ≠ v := hadj.ne
      have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hpair : ∑ x ∈ ({u, v} : Finset V), (if x ∈ s(u, v) then m s(u, v) * f x else 0) ≤
          ∑ x : V, (if x ∈ s(u, v) then m s(u, v) * f x else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ by
          split_ifs
          · exact mul_nonneg (hm.1 _) (hf.nonneg x)
          · exact le_rfl
      rw [Finset.sum_pair hne] at hpair
      simp only [Sym2.mem_mk_left, Sym2.mem_mk_right, ↓reduceIte] at hpair
      rw [← mul_add] at hpair
      exact (le_mul_of_one_le_right (hm.1 _) (hf.cover hadj)).trans hpair
    · rw [hm.2.1 e he]
      exact Finset.sum_nonneg fun v _ ↦ by simp
  have h2 : fracMatchingWeight m ≤
      ∑ e : Sym2 V, ∑ v : V, if v ∈ e then m e * f v else 0 := by
    unfold fracMatchingWeight
    convert Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦ h1 e
  calc
    fracMatchingWeight m
        ≤ ∑ e : Sym2 V, ∑ v : V, if v ∈ e then m e * f v else 0 := h2
    _ = ∑ v : V, ∑ e : Sym2 V, if v ∈ e then m e * f v else 0 := Finset.sum_comm
    _ = ∑ v : V, f v * incidentEdgeWeight m v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        unfold incidentEdgeWeight
        convert (Finset.mul_sum Finset.univ
          (fun e : Sym2 V ↦ if v ∈ e then m e else 0) (f v)).symm using 1
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs <;> ring
    _ ≤ ∑ v : V, f v * 1 :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hm.2.2 v) (hf.nonneg v)
    _ = fracVertexCoverWeight f := by simp [fracVertexCoverWeight]

/-- Weak duality against `optFrac G`: every fractional matching has weight at most `optFrac G`. -/
theorem fracMatchingWeight_le_optFrac [Fintype V] {G : SimpleGraph V} {m : Sym2 V → ℝ}
    (hm : IsFracMatching G m) : fracMatchingWeight m ≤ optFrac G :=
  le_optFrac_iff.mpr fun _ hf ↦ fracMatchingWeight_le_fracVertexCoverWeight hm hf

/-- Every integral matching `M : G.Subgraph` induces a fractional matching of weight
`M.edgeSet.ncard`. -/
theorem isFracMatching_of_isMatching [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) :
    let m : Sym2 V → ℝ := by classical exact fun e ↦ if e ∈ M.edgeSet then 1 else 0
    IsFracMatching G m ∧ fracMatchingWeight m = (M.edgeSet.ncard : ℝ) := by
  classical
  intro m
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro e
    dsimp only [m]
    split_ifs <;> norm_num
  · intro e he
    dsimp only [m]
    have hnot : e ∉ M.edgeSet := fun hmem ↦ he (M.edgeSet_subset hmem)
    simp only [hnot, ↓reduceIte]
  · intro v
    unfold incidentEdgeWeight
    by_cases hv : v ∈ M.verts
    · obtain ⟨w, hvw, huniq⟩ := hM hv
      have hcard : ∀ e : Sym2 V, v ∈ e → e ∈ M.edgeSet → e = s(v, w) := by
        intro e hve heM
        rcases e with ⟨a, b⟩
        have hadj : M.Adj a b := heM
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · rw [huniq b hadj]
        · rw [huniq a hadj.symm, Sym2.eq_swap]
      have hsum : (∑ e : Sym2 V, if v ∈ e then m e else 0) =
          if v ∈ s(v, w) then m s(v, w) else 0 := by
        refine Finset.sum_eq_single (s(v, w)) ?_ ?_
        · intro e _ hne
          split_ifs with hve
          · dsimp only [m]
            have hnot : e ∉ M.edgeSet := fun heM ↦ hne (hcard e hve heM)
            simp only [hnot, ↓reduceIte]
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      have hle : (∑ e : Sym2 V, if v ∈ e then m e else 0) ≤ 1 := by
        rw [hsum]
        simp only [Sym2.mem_mk_left, ↓reduceIte, m]
        split_ifs <;> norm_num
      convert hle
    · have hzero : ∀ e : Sym2 V, (if v ∈ e then m e else 0) = 0 := by
        intro e
        split_ifs with hve
        · dsimp only [m]
          have hnot : e ∉ M.edgeSet := by
            intro heM
            rcases e with ⟨a, b⟩
            have hadj : M.Adj a b := heM
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · exact hv (M.edge_vert hadj)
            · exact hv (M.edge_vert hadj.symm)
          simp only [hnot, ↓reduceIte]
        · rfl
      have hle : (∑ e : Sym2 V, if v ∈ e then m e else 0) ≤ 1 := by
        simp [hzero]
      convert hle
  · unfold fracMatchingWeight
    have hfin : (∑ e : Sym2 V, m e) =
        ((Finset.univ.filter (fun e : Sym2 V ↦ e ∈ M.edgeSet)).card : ℝ) := by
      simp [m]
    have heq_card : ((Finset.univ.filter (fun e : Sym2 V ↦ e ∈ M.edgeSet)).card : ℝ) =
        (M.edgeSet.ncard : ℝ) := by
      congr 1
      rw [← Set.ncard_coe_finset]
      congr 1
      ext e
      simp
    convert hfin.trans heq_card

/-- **Integrality on bipartite graphs** (Section 2, lines 238–239): on any finite bipartite graph,
`optFrac G` equals the integral minimum vertex cover size `G.vertexCoverNum.toNat`, and is attained
by a finite integral vertex cover `C`. -/
theorem exists_minVertexCover_and_optFrac_eq_of_isBipartite [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    ∃ C : Finset V, G.IsVertexCover (C : Set V) ∧
      (C.card : ℝ) = optFrac G ∧ C.card = G.vertexCoverNum.toNat := by
  classical
  obtain ⟨M, C, hM, hC, hcard⟩ := hG.exists_isMatching_isVertexCover_card_eq
  obtain ⟨hm, hmw⟩ := isFracMatching_of_isMatching hM
  have hle1 : optFrac G ≤ (C.card : ℝ) := optFrac_le_card_of_isVertexCover hC
  have hle2 : (C.card : ℝ) ≤ optFrac G := by
    rw [← hcard, ← hmw]
    exact fracMatchingWeight_le_optFrac hm
  have hopt : (C.card : ℝ) = optFrac G := le_antisymm hle2 hle1
  have hnum_le : G.vertexCoverNum ≤ (C.card : ℕ∞) := by
    calc
      G.vertexCoverNum ≤ (C : Set V).encard := hC.vertexCoverNum_le
      _ = (C.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard C
  have hnum_ge : (C.card : ℕ∞) ≤ G.vertexCoverNum := by
    rw [← hcard, Set.Finite.cast_ncard_eq (Set.toFinite M.edgeSet)]
    exact (hM.encard_edgeSet_le_matchingNum).trans G.matchingNum_le_vertexCoverNum
  have hnum_eq : G.vertexCoverNum = (C.card : ℕ∞) := le_antisymm hnum_le hnum_ge
  refine ⟨C, hC, hopt, ?_⟩
  rw [hnum_eq, ENat.toNat_natCast]

/-- On any finite bipartite graph `G`, `optFrac G = G.vertexCoverNum.toNat`. -/
theorem optFrac_eq_vertexCoverNum_of_isBipartite [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) : optFrac G = (G.vertexCoverNum.toNat : ℝ) := by
  obtain ⟨C, _, hopt, hnum⟩ := exists_minVertexCover_and_optFrac_eq_of_isBipartite hG
  rw [← hopt, hnum]

/-- On any finite forest (`G.IsAcyclic`), there is an integral minimum vertex cover attaining
`optFrac G = G.vertexCoverNum.toNat` (Section 2, lines 238–239). -/
theorem exists_minVertexCover_of_isAcyclic [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    ∃ C : Finset V, G.IsVertexCover (C : Set V) ∧
      (C.card : ℝ) = optFrac G ∧ C.card = G.vertexCoverNum.toNat :=
  exists_minVertexCover_and_optFrac_eq_of_isBipartite hG.isBipartite

/-- On any finite forest (`G.IsAcyclic`), `optFrac G = G.vertexCoverNum.toNat`. -/
theorem optFrac_eq_vertexCoverNum_of_isAcyclic [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    optFrac G = (G.vertexCoverNum.toNat : ℝ) :=
  optFrac_eq_vertexCoverNum_of_isBipartite hG.isBipartite

end FractionalCover

/-! ### Edge Presentation Orders, Incremental Covers, and Competitive Ratio -/

section EdgeArrival

variable {V : Type*}

/-- An edge presentation order `e_0, ..., e_{m-1}` of a simple graph `G`:
an injective enumeration of `G.edgeSet` (Section 2, line 217; Section 3, line 401). -/
@[ext]
structure EdgeOrder (G : SimpleGraph V) (m : ℕ) where
  /-- The `i`-th arriving edge (`0`-indexed, corresponding to `e_{i+1}` in `1`-indexed notation). -/
  edge : Fin m → Sym2 V
  /-- Each edge arrives at most once. -/
  injective : Function.Injective edge
  /-- Every arriving edge belongs to `G.edgeSet`. -/
  mem_edgeSet : ∀ i, edge i ∈ G.edgeSet
  /-- Every edge of `G` appears in the presentation order. -/
  surj_edgeSet : ∀ e ∈ G.edgeSet, ∃ i, edge i = e

/-- Every arriving edge in an `EdgeOrder` is non-diagonal. -/
theorem EdgeOrder.not_isDiag {G : SimpleGraph V} {m : ℕ} (ord : EdgeOrder G m) (i : Fin m) :
    ¬ (ord.edge i).IsDiag :=
  G.not_isDiag_of_mem_edgeSet (ord.mem_edgeSet i)

/-- The prefix graph `G_t = (V, {e_1, ..., e_t})` formed by the first `t` edges of `ord`
(Section 2, line 218; Section 3, line 404). -/
def EdgeOrder.prefixGraph {G : SimpleGraph V} {m : ℕ} (ord : EdgeOrder G m) (t : ℕ) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ i : Fin m, i.val < t ∧ ord.edge i = e}

/-- Membership in the edge set of `ord.prefixGraph t`. -/
theorem EdgeOrder.mem_edgeSet_prefixGraph_iff {G : SimpleGraph V} {m : ℕ}
    (ord : EdgeOrder G m) (t : ℕ) {e : Sym2 V} :
    e ∈ (ord.prefixGraph t).edgeSet ↔ ∃ i : Fin m, i.val < t ∧ ord.edge i = e := by
  rcases e with ⟨u, v⟩
  change (ord.prefixGraph t).Adj u v ↔ _
  simp only [prefixGraph, fromEdgeSet_adj, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.1, fun ⟨i, hi, he⟩ ↦ ⟨⟨i, hi, he⟩, ?_⟩⟩
  have hnd : ¬ (s(u, v)).IsDiag := by
    have he' : ord.edge i = s(u, v) := he
    rw [← he']
    exact ord.not_isDiag i
  exact Sym2.mk_isDiag_iff.not.mp hnd

/-- Adjacency in `ord.prefixGraph t`. -/
theorem EdgeOrder.prefixGraph_adj_iff {G : SimpleGraph V} {m : ℕ}
    (ord : EdgeOrder G m) (t : ℕ) {u v : V} :
    (ord.prefixGraph t).Adj u v ↔ ∃ i : Fin m, i.val < t ∧ ord.edge i = s(u, v) := by
  change s(u, v) ∈ (ord.prefixGraph t).edgeSet ↔ _
  exact ord.mem_edgeSet_prefixGraph_iff t

/-- At `t = 0`, no edges have arrived yet: `ord.prefixGraph 0 = ⊥`. -/
@[simp]
theorem EdgeOrder.prefixGraph_zero {G : SimpleGraph V} {m : ℕ} (ord : EdgeOrder G m) :
    ord.prefixGraph 0 = ⊥ := by
  ext u v
  simp [prefixGraph_adj_iff]

/-- At `t = m`, all edges of `G` have arrived: `ord.prefixGraph m = G`. -/
@[simp]
theorem EdgeOrder.prefixGraph_full {G : SimpleGraph V} {m : ℕ} (ord : EdgeOrder G m) :
    ord.prefixGraph m = G := by
  ext u v
  rw [prefixGraph_adj_iff]
  constructor
  · rintro ⟨i, _, hi⟩
    have hmem : s(u, v) ∈ G.edgeSet := hi ▸ ord.mem_edgeSet i
    exact hmem
  · intro hadj
    obtain ⟨i, hi⟩ := ord.surj_edgeSet s(u, v) hadj
    exact ⟨i, i.isLt, hi⟩

/-- Prefix graphs are monotone in the time step `t`. -/
theorem EdgeOrder.prefixGraph_mono {G : SimpleGraph V} {m : ℕ} (ord : EdgeOrder G m)
    {s t : ℕ} (hst : s ≤ t) : ord.prefixGraph s ≤ ord.prefixGraph t := by
  intro u v hadj
  rw [prefixGraph_adj_iff] at hadj ⊢
  obtain ⟨i, hi, he⟩ := hadj
  exact ⟨i, lt_of_lt_of_le hi hst, he⟩

/-- Every prefix graph is a subgraph of `G`. -/
theorem EdgeOrder.prefixGraph_le {G : SimpleGraph V} {m : ℕ} (ord : EdgeOrder G m) (t : ℕ) :
    ord.prefixGraph t ≤ G := by
  intro u v hadj
  rw [prefixGraph_adj_iff] at hadj
  obtain ⟨i, _, he⟩ := hadj
  have hmem : s(u, v) ∈ G.edgeSet := he ▸ ord.mem_edgeSet i
  exact hmem

/-- Every subgraph of an acyclic graph is acyclic. -/
theorem isAcyclic_of_le {G H : SimpleGraph V} (hHG : H ≤ G) (hG : G.IsAcyclic) : H.IsAcyclic :=
  fun _ p hp ↦ hG (p.map (SimpleGraph.Hom.ofLE hHG)) (hp.map Function.injective_id)

/-- Every prefix graph of a forest is a forest. -/
theorem EdgeOrder.isAcyclic_prefixGraph {G : SimpleGraph V} {m : ℕ} (ord : EdgeOrder G m)
    (hG : G.IsAcyclic) (t : ℕ) : (ord.prefixGraph t).IsAcyclic :=
  isAcyclic_of_le (ord.prefixGraph_le t) hG

/-- For any time step `t ≥ 1` (with `t ≤ m`), `ord.prefixGraph t` has at least one edge,
so `1 ≤ optFrac (ord.prefixGraph t)`. -/
theorem EdgeOrder.one_le_optFrac_prefixGraph [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (ord : EdgeOrder G m) {t : Fin (m + 1)} (ht : 1 ≤ t.val) :
    1 ≤ optFrac (ord.prefixGraph t.val) := by
  have hm : 0 < m := by omega
  let e0 := ord.edge ⟨0, hm⟩
  rcases h0 : e0 with ⟨u, v⟩
  have hadj : (ord.prefixGraph t.val).Adj u v := by
    rw [prefixGraph_adj_iff]
    exact ⟨⟨0, hm⟩, Nat.lt_of_lt_of_le Nat.zero_lt_one ht, h0⟩
  exact one_le_optFrac_of_adj hadj

/-- For any time step `t ≥ 1` (with `t ≤ m`), `0 < optFrac (ord.prefixGraph t)`. -/
theorem EdgeOrder.optFrac_prefixGraph_pos [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (ord : EdgeOrder G m) {t : Fin (m + 1)} (ht : 1 ≤ t.val) :
    0 < optFrac (ord.prefixGraph t.val) :=
  lt_of_lt_of_le zero_lt_one (ord.one_le_optFrac_prefixGraph ht)

/-- The unique arrival time index of an edge `e ∈ G.edgeSet`. -/
noncomputable def EdgeOrder.arrivalIndex {G : SimpleGraph V} {m : ℕ} (ord : EdgeOrder G m)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : Fin m :=
  Classical.choose (ord.surj_edgeSet e he)

/-- `ord.edge (ord.arrivalIndex he) = e`. -/
theorem EdgeOrder.edge_arrivalIndex {G : SimpleGraph V} {m : ℕ} (ord : EdgeOrder G m)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : ord.edge (ord.arrivalIndex he) = e :=
  Classical.choose_spec (ord.surj_edgeSet e he)

/-- A valid incremental fractional vertex cover sequence `f : Fin (m + 1) → V → ℝ` for
`(G, ord)` satisfies: (1) `f t` is a fractional vertex cover of `G_t` for all `t`, and
(2) `f s v ≤ f t v` whenever `s ≤ t` (Section 2, lines 221–224; Section 3, lines 403–406). -/
def IsIncrementalFracVertexCover {G : SimpleGraph V} {m : ℕ}
    (ord : EdgeOrder G m) (f : Fin (m + 1) → V → ℝ) : Prop :=
  (∀ t : Fin (m + 1), IsFracVertexCover (ord.prefixGraph t.val) (f t)) ∧
  (∀ ⦃s t : Fin (m + 1)⦄, s ≤ t → ∀ v, f s v ≤ f t v)

/-- Characterization of `IsIncrementalFracVertexCover`. -/
theorem isIncrementalFracVertexCover_iff {G : SimpleGraph V} {m : ℕ}
    {ord : EdgeOrder G m} {f : Fin (m + 1) → V → ℝ} :
    IsIncrementalFracVertexCover ord f ↔
      (∀ t : Fin (m + 1), IsFracVertexCover (ord.prefixGraph t.val) (f t)) ∧
      (∀ ⦃s t : Fin (m + 1)⦄, s ≤ t → ∀ v, f s v ≤ f t v) :=
  Iff.rfl

/-- A cover sequence is integral if every weight lies in `{0, 1}`. -/
def IsIntegralCover {m : ℕ} (f : Fin (m + 1) → V → ℝ) : Prop :=
  ∀ t v, f t v = 0 ∨ f t v = 1

/-- Characterization of `IsIntegralCover`. -/
theorem isIntegralCover_iff {m : ℕ} {f : Fin (m + 1) → V → ℝ} :
    IsIntegralCover f ↔ ∀ t v, f t v = 0 ∨ f t v = 1 :=
  Iff.rfl

/-- A cover sequence is half-integral if every weight lies in `{0, 1/2, 1}`. -/
def IsHalfIntegralCover {m : ℕ} (f : Fin (m + 1) → V → ℝ) : Prop :=
  ∀ t v, f t v = 0 ∨ f t v = 1 / 2 ∨ f t v = 1

/-- Characterization of `IsHalfIntegralCover`. -/
theorem isHalfIntegralCover_iff {m : ℕ} {f : Fin (m + 1) → V → ℝ} :
    IsHalfIntegralCover f ↔ ∀ t v, f t v = 0 ∨ f t v = 1 / 2 ∨ f t v = 1 :=
  Iff.rfl

/-- A fractional vertex cover sequence `f` is `ρ`-competitive for `(G, ord)` if
`alg_t ≤ ρ * opt_t` at every step `t ∈ {1, ..., m}` (Section 2, line 229; Section 3, line 412). -/
def IsCompetitive [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (ord : EdgeOrder G m) (f : Fin (m + 1) → V → ℝ) (ρ : ℝ) : Prop :=
  ∀ t : Fin (m + 1), 1 ≤ t.val →
    fracVertexCoverWeight (f t) ≤ ρ * optFrac (ord.prefixGraph t.val)

/-- Characterization of `IsCompetitive`. -/
theorem isCompetitive_iff [Fintype V] {G : SimpleGraph V} {m : ℕ}
    {ord : EdgeOrder G m} {f : Fin (m + 1) → V → ℝ} {ρ : ℝ} :
    IsCompetitive ord f ρ ↔
      ∀ t : Fin (m + 1), 1 ≤ t.val →
        fracVertexCoverWeight (f t) ≤ ρ * optFrac (ord.prefixGraph t.val) :=
  Iff.rfl

/-- Equivalent ratio characterization `alg_t / opt_t ≤ ρ` for all `t ∈ {1, ..., m}`. -/
theorem isCompetitive_iff_div_le [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (ord : EdgeOrder G m) (f : Fin (m + 1) → V → ℝ) (ρ : ℝ) :
    IsCompetitive ord f ρ ↔
      ∀ t : Fin (m + 1), 1 ≤ t.val →
        fracVertexCoverWeight (f t) / optFrac (ord.prefixGraph t.val) ≤ ρ := by
  constructor
  · intro h t ht
    exact (div_le_iff₀ (ord.optFrac_prefixGraph_pos ht)).mpr (h t ht)
  · intro h t ht
    exact (div_le_iff₀ (ord.optFrac_prefixGraph_pos ht)).mp (h t ht)

/-- **Subgraph embedding property** (Section 3.1, lines 427–430):
if `F ≤ F'` are finite graphs, any edge order `ord` of `F` extends to an edge order `ord'` of `F'`
that reveals all edges of `F` first; restricting any `ρ`-competitive incremental cover of
`(F', ord')` to the first `m` steps yields a `ρ`-competitive incremental cover of `(F, ord)`. -/
theorem exists_extension_edgeOrder_of_le [Finite V] {F F' : SimpleGraph V} {m : ℕ}
    (hFF' : F ≤ F') (ord : EdgeOrder F m) :
    ∃ (m' : ℕ) (hm : m ≤ m') (ord' : EdgeOrder F' m'),
      ∀ (i : Fin m), ord'.edge ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = ord.edge i := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let extra : Finset (Sym2 V) := Finset.univ.filter (fun e ↦ e ∈ F'.edgeSet ∧ e ∉ F.edgeSet)
  let k := extra.card
  let eExtra : Fin k ≃ {e : Sym2 V // e ∈ extra} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe extra)).symm
  refine ⟨m + k, Nat.le_add_right m k, ?_, ?_⟩
  · refine
      { edge := fun j ↦
          if hj : j.val < m then ord.edge ⟨j.val, hj⟩
          else (eExtra ⟨j.val - m, by omega⟩).val
        injective := ?_
        mem_edgeSet := ?_
        surj_edgeSet := ?_ }
    · intro j₁ j₂ hEq
      by_cases h1 : j₁.val < m <;> by_cases h2 : j₂.val < m
      · simp only [h1, h2, ↓reduceDIte] at hEq
        have hfin : (⟨j₁.val, h1⟩ : Fin m) = ⟨j₂.val, h2⟩ := ord.injective hEq
        exact Fin.ext (congrArg (Fin.val (n := m)) hfin)
      · simp only [h1, h2, ↓reduceDIte] at hEq
        exfalso
        have hmem := (eExtra ⟨j₂.val - m, by omega⟩).property
        simp only [extra, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem.2 (hEq ▸ ord.mem_edgeSet ⟨j₁.val, h1⟩)
      · simp only [h1, h2, ↓reduceDIte] at hEq
        exfalso
        have hmem := (eExtra ⟨j₁.val - m, by omega⟩).property
        simp only [extra, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem.2 (hEq.symm ▸ ord.mem_edgeSet ⟨j₂.val, h2⟩)
      · simp only [h1, h2, ↓reduceDIte] at hEq
        have hsub : eExtra ⟨j₁.val - m, by omega⟩ = eExtra ⟨j₂.val - m, by omega⟩ :=
          Subtype.ext hEq
        have hidx := eExtra.injective hsub
        have hval : j₁.val - m = j₂.val - m := congrArg Fin.val hidx
        exact Fin.ext (by omega)
    · intro j
      by_cases hj : j.val < m
      · simp only [hj, ↓reduceDIte]
        exact SimpleGraph.edgeSet_mono hFF' (ord.mem_edgeSet ⟨j.val, hj⟩)
      · simp only [hj, ↓reduceDIte]
        have hmem := (eExtra ⟨j.val - m, by omega⟩).property
        simp only [extra, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem.1
    · intro e he
      by_cases heF : e ∈ F.edgeSet
      · obtain ⟨i, hi⟩ := ord.surj_edgeSet e heF
        refine ⟨⟨i.val, by omega⟩, ?_⟩
        simp only [i.isLt, ↓reduceDIte, hi]
      · have hmem : e ∈ extra := by
          simp only [extra, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨he, heF⟩
        let idx := eExtra.symm ⟨e, hmem⟩
        refine ⟨⟨m + idx.val, by omega⟩, ?_⟩
        have hnot : ¬ (m + idx.val < m) := by omega
        simp only [hnot, ↓reduceDIte]
        have heq : (⟨m + idx.val - m, by omega⟩ : Fin k) = idx :=
          Fin.ext (Nat.add_sub_cancel_left m idx.val)
        rw [heq, Equiv.apply_symm_apply]
  · intro i
    simp [i.isLt]

/-- Restricting a valid `ρ`-competitive incremental cover from an extended order `ord'` on `F'`
to the prefix order `ord` on `F ≤ F'` preserves validity and `ρ`-competitiveness
(Section 3.1, lines 427–430). -/
theorem isCompetitive_restrict_of_extension [Fintype V] {F F' : SimpleGraph V}
    {m m' : ℕ} (hm : m ≤ m') (ord : EdgeOrder F m) (ord' : EdgeOrder F' m')
    (hagree : ∀ i : Fin m, ord'.edge ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = ord.edge i)
    {f' : Fin (m' + 1) → V → ℝ} {ρ : ℝ}
    (hinc : IsIncrementalFracVertexCover ord' f') (hcomp : IsCompetitive ord' f' ρ) :
    let f : Fin (m + 1) → V → ℝ := fun t ↦ f' ⟨t.val, by omega⟩
    IsIncrementalFracVertexCover ord f ∧ IsCompetitive ord f ρ := by
  have hpre : ∀ t : Fin (m + 1), ord'.prefixGraph t.val = ord.prefixGraph t.val := by
    intro t
    ext u v
    rw [ord'.prefixGraph_adj_iff, ord.prefixGraph_adj_iff]
    constructor
    · rintro ⟨i, hi, he⟩
      have him : i.val < m := lt_of_lt_of_le hi (Nat.lt_succ_iff.mp t.isLt)
      refine ⟨⟨i.val, him⟩, hi, ?_⟩
      rw [← hagree ⟨i.val, him⟩]
      exact he
    · rintro ⟨i, hi, he⟩
      exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hm⟩, hi, (hagree i).trans he⟩
  refine ⟨⟨fun t ↦ ?_, fun s t hst v ↦ ?_⟩, fun t ht ↦ ?_⟩
  · rw [← hpre t]
    exact hinc.1 ⟨t.val, by omega⟩
  · exact hinc.2 (show (⟨s.val, by omega⟩ : Fin (m' + 1)) ≤ ⟨t.val, by omega⟩ from hst) v
  · rw [← hpre t]
    exact hcomp ⟨t.val, by omega⟩ ht

end EdgeArrival

/-! ### Rooted-Forest Parent Orientation -/

section RootedForest

variable {V : Type*}

/-- Every graph has a choice of one root vertex per connected component. -/
theorem exists_forestRoots (G : SimpleGraph V) :
    ∃ roots : G.ConnectedComponent → V, ∀ C, G.connectedComponentMk (roots C) = C :=
  ⟨fun C ↦ C.nonempty_supp.some, fun C ↦ C.nonempty_supp.some_mem⟩

/-- Distance from a vertex `v` to the chosen root of its connected component in `G`. -/
noncomputable def forestDepth (G : SimpleGraph V) (roots : G.ConnectedComponent → V) (v : V) : ℕ :=
  G.dist (roots (G.connectedComponentMk v)) v

/-- In a forest `G` with component roots `roots`, `p` is the parent of `c` if `G.Adj p c` and
`c` is one step farther from its component root than `p`. -/
def IsForestParent (G : SimpleGraph V) (roots : G.ConnectedComponent → V) (p c : V) : Prop :=
  G.Adj p c ∧ forestDepth G roots c = forestDepth G roots p + 1

/-- Characterization of `IsForestParent`. -/
theorem isForestParent_iff {G : SimpleGraph V} {roots : G.ConnectedComponent → V} {p c : V} :
    IsForestParent G roots p c ↔
      G.Adj p c ∧ forestDepth G roots c = forestDepth G roots p + 1 :=
  Iff.rfl

/-- Adjacency of parent and child. -/
theorem IsForestParent.adj {G : SimpleGraph V} {roots : G.ConnectedComponent → V} {p c : V}
    (h : IsForestParent G roots p c) : G.Adj p c :=
  h.1

/-- Parent and child are distinct vertices. -/
theorem IsForestParent.ne {G : SimpleGraph V} {roots : G.ConnectedComponent → V} {p c : V}
    (h : IsForestParent G roots p c) : p ≠ c :=
  h.1.ne

/-- The parent relation in a rooted forest is asymmetric. -/
theorem IsForestParent.not_symm {G : SimpleGraph V} {roots : G.ConnectedComponent → V} {p c : V}
    (h : IsForestParent G roots p c) : ¬ IsForestParent G roots c p := by
  intro h'
  have h1 := h.2
  have h2 := h'.2
  omega

/-- Every edge of an acyclic graph is oriented from parent to child under any component rooting. -/
theorem adj_iff_isForestParent_or {G : SimpleGraph V} (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    {u v : V} :
    G.Adj u v ↔ IsForestParent G roots u v ∨ IsForestParent G roots v u := by
  constructor
  · intro hadj
    have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.sound hadj.reachable
    set r := roots (G.connectedComponentMk u)
    have hreach : G.Reachable r u := by
      exact ConnectedComponent.exact (hroots (G.connectedComponentMk u))
    rcases hG.dist_eq_dist_add_one_of_adj_of_reachable r hadj hreach with h1 | h2
    · refine Or.inr ⟨hadj.symm, ?_⟩
      simp only [forestDepth, ← hcomp]
      exact h1
    · refine Or.inl ⟨hadj, ?_⟩
      simp only [forestDepth, ← hcomp]
      exact h2
  · rintro (h | h)
    · exact h.adj
    · exact h.adj.symm

/-- Every vertex in a rooted forest has at most one parent. -/
theorem IsForestParent.unique {G : SimpleGraph V} (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    {p₁ p₂ c : V} (h1 : IsForestParent G roots p₁ c) (h2 : IsForestParent G roots p₂ c) :
    p₁ = p₂ := by
  classical
  set r := roots (G.connectedComponentMk c)
  have hcomp1 : G.connectedComponentMk p₁ = G.connectedComponentMk c :=
    ConnectedComponent.sound h1.adj.reachable
  have hcomp2 : G.connectedComponentMk p₂ = G.connectedComponentMk c :=
    ConnectedComponent.sound h2.adj.reachable
  have hreach1 : G.Reachable r p₁ := ConnectedComponent.exact ((hroots _).trans hcomp1.symm)
  have hreach2 : G.Reachable r p₂ := ConnectedComponent.exact ((hroots _).trans hcomp2.symm)
  obtain ⟨w₁₀, hw₁₀_len⟩ := hreach1.exists_walk_length_eq_dist
  obtain ⟨w₂₀, hw₂₀_len⟩ := hreach2.exists_walk_length_eq_dist
  set w₁ := w₁₀.bypass
  set w₂ := w₂₀.bypass
  have hw₁_path : w₁.IsPath := w₁₀.bypass_isPath
  have hw₂_path : w₂.IsPath := w₂₀.bypass_isPath
  have hw₁_len : w₁.length = G.dist r p₁ :=
    le_antisymm (w₁₀.length_bypass_le_length.trans hw₁₀_len.le) (G.dist_le w₁)
  have hw₂_len : w₂.length = G.dist r p₂ :=
    le_antisymm (w₂₀.length_bypass_le_length.trans hw₂₀_len.le) (G.dist_le w₂)
  have hc_not_w₁ : c ∉ w₁.support := by
    intro hmem
    have hle : G.dist r c ≤ (w₁.takeUntil c hmem).length := G.dist_le _
    have hle2 : (w₁.takeUntil c hmem).length ≤ w₁.length := Walk.length_takeUntil_le_length _ _
    have hd1 : G.dist r c = G.dist r p₁ + 1 := by
      have := h1.2
      simp only [forestDepth, hcomp1] at this
      exact this
    omega
  have hc_not_w₂ : c ∉ w₂.support := by
    intro hmem
    have hle : G.dist r c ≤ (w₂.takeUntil c hmem).length := G.dist_le _
    have hle2 : (w₂.takeUntil c hmem).length ≤ w₂.length := Walk.length_takeUntil_le_length _ _
    have hd2 : G.dist r c = G.dist r p₂ + 1 := by
      have := h2.2
      simp only [forestDepth, hcomp2] at this
      exact this
    omega
  have hp1 : (w₁.concat h1.adj).IsPath := hw₁_path.concat hc_not_w₁ h1.adj
  have hp2 : (w₂.concat h2.adj).IsPath := hw₂_path.concat hc_not_w₂ h2.adj
  have heq_path : (⟨w₁.concat h1.adj, hp1⟩ : G.Path r c) = ⟨w₂.concat h2.adj, hp2⟩ :=
    (hG.subsingleton_path r c).elim _ _
  have heq : w₁.concat h1.adj = w₂.concat h2.adj := congrArg Subtype.val heq_path
  have hrev := congrArg (fun p : G.Walk r c ↦ p.reverse.snd) heq
  simpa [Walk.reverse_concat] using hrev

/-- On a tree `T` with root `r`, `IsForestParent T (fun _ ↦ r)` coincides with `IsTree.IsChild`
from `PaperLib.Combinatorics.SimpleGraph.RootedTree`. -/
theorem isForestParent_const_iff_isChild {T : SimpleGraph V} (hT : T.IsTree) (r p c : V) :
    IsForestParent T (fun _ ↦ r) p c ↔ hT.IsChild r p c := by
  rw [hT.isChild_iff_adj_and_dist_eq]
  rfl

end RootedForest

end Papers.arxiv_2608_24630
