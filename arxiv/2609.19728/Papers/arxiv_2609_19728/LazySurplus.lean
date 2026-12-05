module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinfeng Zhu, "Paths maximize the expected
   range of graph-indexed random walks", arXiv:2609.19728, https://arxiv.org/abs/2609.19728.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2609_19728.GraphContraction
public import Papers.arxiv_2609_19728.HeightFunctions
public import Papers.arxiv_2609_19728.LazyForest

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

/-!
# Mean Zero-Edge Rank Surplus for Uniform Lazy Heights on Cyclic Graphs

This module formalizes Section 5.2 of Yinfeng Zhu, "Paths maximize the expected range of
graph-indexed random walks" (`arXiv:2609.19728`, `\label{lem:lazy-surplus}`,
`\label{eq:partial-zero}`, `\label{eq:detector}`, `\label{eq:block-ranks}`,
`\label{eq:lazy-surplus}`):

For every finite connected simple graph `G` on `d + 1` vertices containing a cycle, `2 ≤ d` and
the mean zero-edge graphic rank satisfies `\mathbb{E}[\mathrm{rk}_G(A_f)] ≥ d / 3 + 2 / (7 * d)`.
The proof treats graphs without cut vertices via two-valued counting (`\label{eq:partial-zero}`)
and `2 * d` leaf-modified spanning trees (`\label{eq:detector}`), and reduces graphs with cut
vertices by strong induction along a leaf block of the block--cut tree (`\label{eq:block-ranks}`).

## Main declarations

* `Papers.«arxiv-2609.19728».zero_le_lazy_rank_surplus`: nonnegativity of the mean rank surplus
  for all finite connected simple graphs.
* `Papers.«arxiv-2609.19728».lazy_rank_surplus`: quantitative mean rank surplus `2 / (7 * d)`
  for finite connected simple graphs containing a cycle.

## Source correspondence

* `lnr_corollary.tex`, Section 5.2 (`\label{lem:lazy-surplus}`,
  `\label{eq:partial-zero}`, `\label{eq:detector}`, `\label{eq:block-ranks}`,
  `\label{eq:lazy-surplus}`).

-/

@[expose] public section

open scoped BigOperators ENNReal

universe u

namespace Papers.arxiv_2609_19728

open Finset SimpleGraph

section RankSurplus

private lemma card_eq_of_subtype_equiv {α β : Type*} {s : Finset α} {t : Finset β}
    (e : {x : α // x ∈ s} ≃ {y : β // y ∈ t}) : s.card = t.card :=
  Finset.card_bij (fun x hx ↦ (e ⟨x, hx⟩).1) (fun x hx ↦ (e ⟨x, hx⟩).2)
    (fun _ _ _ _ h ↦ Subtype.ext_iff.mp (e.injective (Subtype.ext h)))
    (fun y hy ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2,
      Subtype.ext_iff.mp (e.apply_symm_apply ⟨y, hy⟩)⟩)

private lemma zeroEdgeSet_sub_const {V : Type*} [Fintype V]
    (G : SimpleGraph V) (f : V → ℤ) (a : ℤ) :
    zeroEdgeSet G (fun x ↦ f x - a) = zeroEdgeSet G f := by
  ext e; induction e using Sym2.inductionOn with | _ x y =>
  simp only [mk_mem_zeroEdgeSet_iff, sub_left_inj]

private lemma lazy_rank_avg_eq_of_reroot {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (o o' : V) :
    ((lazyHeights G o).card : ℝ)⁻¹ *
        ∑ f ∈ lazyHeights G o, (graphicRank V (zeroEdgeSet G f) : ℝ) =
      ((lazyHeights G o').card : ℝ)⁻¹ *
        ∑ f ∈ lazyHeights G o', (graphicRank V (zeroEdgeSet G f) : ℝ) := by
  let r := rerootLazyEquiv hG o o'
  have hcard : (lazyHeights G o).card = (lazyHeights G o').card := card_eq_of_subtype_equiv r
  have hsum : ∑ f ∈ lazyHeights G o, (graphicRank V (zeroEdgeSet G f) : ℝ) =
      ∑ f ∈ lazyHeights G o', (graphicRank V (zeroEdgeSet G f) : ℝ) :=
    Finset.sum_bij (fun f hf ↦ (r ⟨f, hf⟩).1) (fun f hf ↦ (r ⟨f, hf⟩).2)
      (fun _ _ _ _ h ↦ Subtype.ext_iff.mp (r.injective (Subtype.ext h)))
      (fun f' hf' ↦ ⟨(r.symm ⟨f', hf'⟩).1, (r.symm ⟨f', hf'⟩).2,
        Subtype.ext_iff.mp (r.apply_symm_apply ⟨f', hf'⟩)⟩)
      (fun f _ ↦ by
        change (graphicRank V (zeroEdgeSet G f) : ℝ) =
          (graphicRank V (zeroEdgeSet G (fun x ↦ f x - f o')) : ℝ)
        rw [zeroEdgeSet_sub_const])
  rw [hcard, hsum]

private lemma exists_spanning_tree_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) :
    ∃ E_T : Finset (Sym2 V), (E_T : Set (Sym2 V)) ⊆ G.edgeSet ∧
      E_T.card = Fintype.card V - 1 ∧
      ∀ A : Finset (Sym2 V), (A ∩ E_T).card ≤ graphicRank V A := by
  classical
  obtain ⟨T, hTG, hTtree⟩ := hG.exists_isTree_le
  refine ⟨T.edgeFinset, fun e he ↦ SimpleGraph.edgeSet_mono hTG (SimpleGraph.mem_edgeFinset.mp he),
    ?_, fun A ↦ ?_⟩
  · have hcard := hTtree.card_edgeFinset; omega
  · have hsub : ((A ∩ T.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ T.edgeSet := fun e he ↦
      SimpleGraph.mem_edgeFinset.mp (Finset.mem_inter.mp (Finset.mem_coe.mp he)).2
    rw [← (isAcyclic_edgeSubgraph_of_subset_edgeSet_isTree hTtree hsub).2]
    exact graphicRank_mono Finset.inter_subset_left

/-- Nonnegativity of the mean zero-edge rank surplus for any finite connected simple graph. -/
theorem zero_le_lazy_rank_surplus {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (o : V) :
    ((Fintype.card V - 1 : ℕ) : ℝ) / 3 ≤
      ((lazyHeights G o).card : ℝ)⁻¹ *
        ∑ f ∈ lazyHeights G o, (graphicRank V (zeroEdgeSet G f) : ℝ) := by
  classical
  obtain ⟨E_T, hETG, hETcard, hETrank⟩ := exists_spanning_tree_edges hG
  have hsum_le : ∑ f ∈ lazyHeights G o, (zeroEdgeSet G f ∩ E_T).card ≤
      ∑ f ∈ lazyHeights G o, graphicRank V (zeroEdgeSet G f) :=
    Finset.sum_le_sum fun f _ ↦ hETrank (zeroEdgeSet G f)
  have hswap : ∑ f ∈ lazyHeights G o, (zeroEdgeSet G f ∩ E_T).card =
      ∑ e ∈ E_T, ((lazyHeights G o).filter (fun f ↦ e ∈ zeroEdgeSet G f)).card := by
    have h1 : ∀ f, (zeroEdgeSet G f ∩ E_T).card =
        ∑ e ∈ E_T, if e ∈ zeroEdgeSet G f then 1 else 0 := fun f ↦ by
      rw [show zeroEdgeSet G f ∩ E_T = E_T.filter (fun e ↦ e ∈ zeroEdgeSet G f) from by
        ext e; simp [and_comm], Finset.card_filter]
    simp_rw [h1]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦
      (Finset.card_filter (fun f ↦ e ∈ zeroEdgeSet G f) (lazyHeights G o)).symm
  have hconst : E_T.card * (lazyHeights G o).card = ∑ _e ∈ E_T, (lazyHeights G o).card := by
    rw [Finset.sum_const, smul_eq_mul]
  have hedge_le : E_T.card * (lazyHeights G o).card ≤
      3 * ∑ e ∈ E_T, ((lazyHeights G o).filter (fun f ↦ e ∈ zeroEdgeSet G f)).card := by
    rw [hconst, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    induction e using Sym2.inductionOn with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp (hETG he)
    have hprob := lazy_zero_edge_prob hG huv o
    have hfilt : (lazyHeights G o).filter (fun f ↦ f u = f v) =
        (lazyHeights G o).filter (fun f ↦ s(u, v) ∈ zeroEdgeSet G f) := by
      ext f; simp only [Finset.mem_filter, mk_mem_zeroEdgeSet_iff, huv, true_and]
    rwa [hfilt] at hprob
  have hreal : ((Fintype.card V - 1 : ℕ) : ℝ) * ((lazyHeights G o).card : ℝ) ≤
      3 * ∑ f ∈ lazyHeights G o, (graphicRank V (zeroEdgeSet G f) : ℝ) := by
    exact_mod_cast (by rw [← hETcard]; omega :
      (Fintype.card V - 1) * (lazyHeights G o).card ≤
        3 * ∑ f ∈ lazyHeights G o, graphicRank V (zeroEdgeSet G f))
  have hposN : (0 : ℝ) < ((lazyHeights G o).card : ℝ) :=
    Nat.cast_pos.mpr (lazyHeights_nonempty hG o).card_pos
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  calc ((Fintype.card V - 1 : ℕ) : ℝ)
      = (((Fintype.card V - 1 : ℕ) : ℝ) * ((lazyHeights G o).card : ℝ)) *
          ((lazyHeights G o).card : ℝ)⁻¹ := by rw [mul_inv_cancel_right₀ hposN.ne']
    _ ≤ (3 * ∑ f ∈ lazyHeights G o, (graphicRank V (zeroEdgeSet G f) : ℝ)) *
          ((lazyHeights G o).card : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = ((lazyHeights G o).card : ℝ)⁻¹ *
          (∑ f ∈ lazyHeights G o, (graphicRank V (zeroEdgeSet G f) : ℝ)) * 3 := by ring

private lemma three_le_card_of_not_isAcyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcyc : ¬G.IsAcyclic) : 3 ≤ Fintype.card V := by
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle] at hcyc
  push Not at hcyc; obtain ⟨v, c, hc⟩ := hcyc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hcard : c.support.tail.length ≤ Fintype.card V := hc.support_nodup.length_le_card
  have htail : c.support.tail.length = c.length := by simp
  omega

private lemma three_le_card_sub_one_of_isBipartite_of_not_isAcyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hbip : G.IsBipartite)
    (hcyc : ¬G.IsAcyclic) (o : V) : 3 ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨h, hh⟩ := (standardHeights_nonempty_iff hG o).mpr hbip
  have hh_std := (mem_standardHeights_iff hG).mp hh
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle] at hcyc
  push Not at hcyc; obtain ⟨v, c, hc⟩ := hcyc
  have heven : Even c.length := (hh_std.even_iff_of_walk c).mpr (by simp)
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hlen4 : 4 ≤ c.length := by obtain ⟨k, hk⟩ := heven; omega
  have hcard : c.support.tail.length ≤ Fintype.card V := hc.support_nodup.length_le_card
  have htail : c.support.tail.length = c.length := by simp
  omega

private lemma eq_of_two_valued_standard {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (o : V) (a : ℤ) {f₁ f₂ : V → ℤ} (hf₁o : f₁ o = 0) (hf₂o : f₂ o = 0)
    (hf₁v : ∀ v, f₁ v = 0 ∨ f₁ v = a) (hf₂v : ∀ v, f₂ v = 0 ∨ f₂ v = a)
    (hf₁adj : ∀ u v, G.Adj u v → f₁ u ≠ f₁ v) (hf₂adj : ∀ u v, G.Adj u v → f₂ u ≠ f₂ v) :
    f₁ = f₂ := by
  ext v
  suffices h : ∀ u w, G.Reachable u w → f₁ u = f₂ u → f₁ w = f₂ w from
    h o v (hG o v) (hf₁o.trans hf₂o.symm)
  intro u w ⟨p⟩
  induction p with
  | nil => exact id
  | @cons x y z hxy _ ih =>
    intro hx; apply ih
    have h1 := hf₁adj x y hxy
    have h2 := hf₂adj x y hxy
    rcases hf₁v x with h1x | h1x <;> rcases hf₁v y with h1y | h1y <;>
      rcases hf₂v y with h2y | h2y <;> omega

private lemma card_standardHeights_le_pow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (o : V) :
    (standardHeights G o).card ≤ 2 ^ (Fintype.card V - 1) := by
  classical
  obtain ⟨T, hTG, hTtree⟩ := hG.exists_isTree_le
  have hTcard : T.edgeFinset.card = Fintype.card V - 1 := by
    have := hTtree.card_edgeFinset; omega
  let encode : (V → ℤ) → (T.edgeFinset → Bool) := fun f e ↦
    decide (f e.1.out.1 < f e.1.out.2)
  have hinj : Set.InjOn encode (standardHeights G o : Set (V → ℤ)) := by
    intro f₁ hf₁ f₂ hf₂ heq
    have hs₁ := (mem_standardHeights_iff hG).mp hf₁
    have hs₂ := (mem_standardHeights_iff hG).mp hf₂
    ext v
    suffices h : ∀ u w, T.Reachable u w → f₁ u = f₂ u → f₁ w = f₂ w from
      h o v (hTtree.connected o v) (hs₁.1.trans hs₂.1.symm)
    intro u w ⟨p⟩
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx; apply ih
      have hbit := congrFun heq ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr hxy⟩
      dsimp only [encode] at hbit
      obtain ⟨a, b, hab⟩ : ∃ a b : V, (s(x, y) : Sym2 V).out = (a, b) :=
        ⟨(s(x, y) : Sym2 V).out.1, (s(x, y) : Sym2 V).out.2, rfl⟩
      have hp_eq : s(a, b) = s(x, y) :=
        (congrArg (Quot.mk _) hab).symm.trans (Quot.out_eq s(x, y))
      have hp_adj : G.Adj a b := by
        rw [Sym2.eq_iff] at hp_eq
        rcases hp_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hTG hxy
        · exact (hTG hxy).symm
      have h1 := abs_eq zero_le_one |>.mp (hs₁.2 hp_adj)
      have h2 := abs_eq zero_le_one |>.mp (hs₂.2 hp_adj)
      have hbit' : decide (f₁ a < f₁ b) = decide (f₂ a < f₂ b) := by simpa [hab] using hbit
      have hp_diff : f₁ a - f₁ b = f₂ a - f₂ b := by
        by_cases hlt : f₁ a < f₁ b
        · have hlt2 : f₂ a < f₂ b := by simpa [hlt] using hbit'
          omega
        · have hlt2 : ¬(f₂ a < f₂ b) := by simpa [hlt] using hbit'
          omega
      rw [Sym2.eq_iff] at hp_eq
      rcases hp_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  calc (standardHeights G o).card ≤ Fintype.card (T.edgeFinset → Bool) :=
        Finset.card_le_card_of_injOn encode (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = 2 ^ T.edgeFinset.card := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    _ = 2 ^ (Fintype.card V - 1) := by rw [hTcard]

private lemma partial_zero_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected) (hcyc : ¬G.IsAcyclic) (o : V) :
    4 * (lazyHeights G o).card ≤
      7 * ((lazyHeights G o).filter
        (fun f ↦ zeroEdgeSet G f ≠ ∅ ∧ zeroEdgeSet G f ≠ G.edgeFinset)).card := by
  classical
  have hcard3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hcyc
  have hG_edge_ne : G.edgeFinset ≠ ∅ := by
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle] at hcyc
    push Not at hcyc; obtain ⟨v, c, hc⟩ := hcyc
    exact Finset.ne_empty_of_mem
      (SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (c.adj_snd hc.not_nil)))
  have hfull_eq : (lazyHeights G o).filter (fun f ↦ zeroEdgeSet G f = G.edgeFinset) = {0} := by
    ext f; simp only [Finset.mem_filter, Finset.mem_singleton, mem_lazyHeights_iff hG]
    constructor
    · rintro ⟨hf, hzero⟩; ext v
      have h : ∀ {u w : V}, G.Walk u w → f u = f w := by
        intro u w p
        induction p with
        | nil => rfl
        | @cons x y z hxy _ ih =>
          exact (mk_mem_zeroEdgeSet_iff.mp
            (hzero ▸ SimpleGraph.mem_edgeFinset.mpr hxy)).2.trans ih
      change f v = 0
      exact hf.1 ▸ (h (hG o v).some).symm
    · rintro rfl; refine ⟨isLazyHeight_zero G o, ?_⟩
      ext e; induction e using Sym2.inductionOn with | _ x y => simp [SimpleGraph.mem_edgeFinset]
  have hempty_eq : (lazyHeights G o).filter (fun f ↦ zeroEdgeSet G f = ∅) =
      standardHeights G o := by
    ext f
    simp only [Finset.mem_filter, mem_lazyHeights_iff hG, mem_standardHeights_iff hG,
      isLazyHeight_iff, isStandardHeight_iff]
    constructor
    · rintro ⟨⟨hfo, hflip⟩, hzero⟩; refine ⟨hfo, fun u v huv ↦ ?_⟩
      have hne : f u ≠ f v := fun heq ↦
        Finset.notMem_empty _ (hzero ▸ mk_mem_zeroEdgeSet_iff.mpr ⟨huv, heq⟩)
      have hle := abs_le.mp (hflip huv)
      exact abs_eq zero_le_one |>.mpr (by omega)
    · rintro ⟨hfo, hfstd⟩
      refine ⟨⟨hfo, fun u v huv ↦ le_of_eq (hfstd huv)⟩, ?_⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he; induction e using Sym2.inductionOn with | _ u v =>
      obtain ⟨huv, heq⟩ := mk_mem_zeroEdgeSet_iff.mp he
      have h1 := hfstd huv
      rw [heq, sub_self, abs_zero] at h1
      exact one_ne_zero h1.symm
  set S_part := (lazyHeights G o).filter
    (fun f ↦ zeroEdgeSet G f ≠ ∅ ∧ zeroEdgeSet G f ≠ G.edgeFinset)
  have hpart_union : lazyHeights G o =
      S_part ∪ ((lazyHeights G o).filter (fun f ↦ zeroEdgeSet G f = ∅) ∪
        (lazyHeights G o).filter (fun f ↦ zeroEdgeSet G f = G.edgeFinset)) := by
    ext f; simp only [S_part, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj1 : Disjoint S_part
      ((lazyHeights G o).filter (fun f ↦ zeroEdgeSet G f = ∅) ∪
        (lazyHeights G o).filter (fun f ↦ zeroEdgeSet G f = G.edgeFinset)) := by
    rw [Finset.disjoint_left]; intro f hf1 hf2
    simp only [S_part, Finset.mem_union, Finset.mem_filter] at hf1 hf2
    rcases hf2 with ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
  have hdisj2 : Disjoint ((lazyHeights G o).filter (fun f ↦ zeroEdgeSet G f = ∅))
      ((lazyHeights G o).filter (fun f ↦ zeroEdgeSet G f = G.edgeFinset)) := by
    rw [Finset.disjoint_left]; intro f hf1 hf2
    simp only [Finset.mem_filter] at hf1 hf2; exact hG_edge_ne (hf2.2.symm.trans hf1.2)
  have hcard_total : (lazyHeights G o).card = S_part.card + (standardHeights G o).card + 1 := by
    rw [hpart_union, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      hempty_eq, hfull_eq, Finset.card_singleton, add_assoc]
  let V₀ := {v : V // v ≠ o}
  have hV₀_card : Fintype.card V₀ = Fintype.card V - 1 := by
    have huniq : Unique {x : V // x = o} := ⟨⟨⟨o, rfl⟩⟩, fun a ↦ Subtype.ext a.2⟩
    rw [Fintype.card_subtype_compl (fun v : V ↦ v = o), Fintype.card_unique (α := {x : V // x = o})]
  let toTwoVal : ℤ → (V₀ → Bool) → (V → ℤ) := fun a b v ↦
    if hv : v = o then 0 else if b ⟨v, hv⟩ then a else 0
  have h_inj : ∀ a : ℤ, a ≠ 0 → Function.Injective (toTwoVal a) := by
    intro a ha b₁ b₂ heq; ext ⟨v, hv⟩
    have hv_eq := congrFun heq v
    clear heq
    dsimp only [toTwoVal] at hv_eq; rw [dite_eq_right hv, dite_eq_right hv] at hv_eq
    cases h1 : b₁ ⟨v, hv⟩ <;> cases h2 : b₂ ⟨v, hv⟩ <;>
      simp [h1, h2] at hv_eq ⊢ <;> omega
  let F_pos : Finset (V → ℤ) := (Finset.univ : Finset (V₀ → Bool)).image (toTwoVal 1)
  let F_neg : Finset (V → ℤ) := (Finset.univ : Finset (V₀ → Bool)).image (toTwoVal (-1))
  obtain ⟨p2d, hp2d⟩ : ∃ p2d : ℕ, p2d = 2 ^ (Fintype.card V - 1) := ⟨_, rfl⟩
  have hF_pos_card : F_pos.card = p2d := by
    rw [Finset.card_image_of_injective _ (h_inj 1 one_ne_zero), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, hV₀_card, hp2d]
  have hF_neg_card : F_neg.card = p2d := by
    rw [Finset.card_image_of_injective _ (h_inj (-1) (by omega)), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, hV₀_card, hp2d]
  have hF_inter : F_pos ∩ F_neg = {0} := by
    ext f; simp only [F_pos, F_neg, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨b₁, rfl⟩, ⟨b₂, hb₂⟩⟩; ext v
      by_cases hv : v = o
      · dsimp only [toTwoVal]; rw [dite_eq_left hv]; rfl
      · have hv_eq := congrFun hb₂ v
        clear hb₂
        dsimp only [toTwoVal] at hv_eq ⊢
        rw [dite_eq_right hv] at hv_eq ⊢
        rw [dite_eq_right hv] at hv_eq
        cases h1 : b₁ ⟨v, hv⟩ <;> cases h2 : b₂ ⟨v, hv⟩ <;>
          simp [h1, h2] at hv_eq ⊢
    · rintro rfl
      refine ⟨⟨fun _ ↦ false, ?_⟩, ⟨fun _ ↦ false, ?_⟩⟩ <;>
        · ext v; dsimp only [toTwoVal]; by_cases hv : v = o
          · rw [dite_eq_left hv]; rfl
          · rw [dite_eq_right hv]; rfl
  have hF_union_card : (F_pos ∪ F_neg).card = 2 * p2d - 1 := by
    have h := Finset.card_union_add_card_inter F_pos F_neg
    rw [hF_pos_card, hF_neg_card, hF_inter, Finset.card_singleton] at h
    have hpow_pos : 1 ≤ p2d := hp2d ▸ Nat.one_le_two_pow
    omega
  have hF_sub_aux : ∀ a : ℤ, |a| ≤ 1 →
      (Finset.univ : Finset (V₀ → Bool)).image (toTwoVal a) ⊆ lazyHeights G o := by
    intro a ha f hf
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hf
    rw [mem_lazyHeights_iff hG, isLazyHeight_iff]
    refine ⟨by dsimp only [toTwoVal]; rw [dite_eq_left rfl], fun u v _ ↦ ?_⟩
    have hval : ∀ z, toTwoVal a b z = 0 ∨ toTwoVal a b z = a := fun z ↦ by
      dsimp only [toTwoVal]; by_cases hz : z = o
      · rw [dite_eq_left hz]; exact Or.inl rfl
      · rw [dite_eq_right hz]; cases b ⟨z, hz⟩ <;> simp
    rcases hval u with hu | hu <;> rcases hval v with hv | hv <;> rw [hu, hv] <;>
      simp [ha]
  have hF_sub : F_pos ∪ F_neg ⊆ lazyHeights G o :=
    Finset.union_subset (hF_sub_aux 1 (by norm_num)) (hF_sub_aux (-1) (by norm_num))
  by_cases hbip : G.IsBipartite
  · have hd3 : 3 ≤ Fintype.card V - 1 :=
      three_le_card_sub_one_of_isBipartite_of_not_isAcyclic hG hbip hcyc o
    have hM : (standardHeights G o).card ≤ p2d :=
      hp2d ▸ card_standardHeights_le_pow hG o
    have h_two_std : ∀ (a : ℤ) (F_a : Finset (V → ℤ)),
        F_a = (Finset.univ : Finset (V₀ → Bool)).image (toTwoVal a) →
        (F_a ∩ standardHeights G o).card ≤ 1 := by
      intro a F_a hFa; rw [Finset.card_le_one]; intro f₁ hf₁ f₂ hf₂
      rw [hFa, Finset.mem_inter, Finset.mem_image, mem_standardHeights_iff hG] at hf₁ hf₂
      obtain ⟨⟨b₁, _, rfl⟩, hs₁⟩ := hf₁; obtain ⟨⟨b₂, _, rfl⟩, hs₂⟩ := hf₂
      refine eq_of_two_valued_standard hG o a hs₁.1 hs₂.1 ?_ ?_ ?_ ?_
      · intro v; dsimp only [toTwoVal]; by_cases hv : v = o
        · rw [dite_eq_left hv]; exact Or.inl rfl
        · rw [dite_eq_right hv]; cases b₁ ⟨v, hv⟩ <;> simp
      · intro v; dsimp only [toTwoVal]; by_cases hv : v = o
        · rw [dite_eq_left hv]; exact Or.inl rfl
        · rw [dite_eq_right hv]; cases b₂ ⟨v, hv⟩ <;> simp
      · intro u v huv heq; have h := hs₁.2 huv
        rw [heq, sub_self, abs_zero] at h; exact one_ne_zero h.symm
      · intro u v huv heq; have h := hs₂.2 huv
        rw [heq, sub_self, abs_zero] at h; exact one_ne_zero h.symm
    have hpos_std := h_two_std 1 F_pos rfl
    have hneg_std := h_two_std (-1) F_neg rfl
    have hunion_std : ((F_pos ∪ F_neg) ∩ standardHeights G o).card ≤ 2 := by
      rw [Finset.union_inter_distrib_right]; exact (Finset.card_union_le _ _).trans (by omega)
    have hsub_part : F_pos ∪ F_neg ⊆
        S_part ∪ ((F_pos ∪ F_neg) ∩ standardHeights G o ∪ {0}) := by
      intro f hf; have hf_lazy := hF_sub hf
      rw [hpart_union, hempty_eq, hfull_eq] at hf_lazy
      rcases Finset.mem_union.mp hf_lazy with h1 | h2
      · exact Finset.mem_union_left _ h1
      · rcases Finset.mem_union.mp h2 with hstd | hzero
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hf, hstd⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hzero)
    have hcard_le : (F_pos ∪ F_neg).card ≤ S_part.card + 3 := by
      have h1 := Finset.card_le_card hsub_part
      have h2 := Finset.card_union_le S_part ((F_pos ∪ F_neg) ∩ standardHeights G o ∪ {0})
      have h3 := Finset.card_union_le ((F_pos ∪ F_neg) ∩ standardHeights G o)
        ({0} : Finset (V → ℤ))
      rw [Finset.card_singleton] at h3; omega
    have h2d : 8 ≤ p2d := hp2d ▸ Nat.pow_le_pow_right (n := 2) (by norm_num) hd3
    omega
  · have hstd_empty : standardHeights G o = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf; exact hbip ((standardHeights_nonempty_iff hG o).mp ⟨f, hf⟩)
    rw [hstd_empty, Finset.card_empty, add_zero] at hcard_total
    have hle := Finset.card_le_card hF_sub
    have h2d : 4 ≤ p2d :=
      hp2d ▸ Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 2 ≤ Fintype.card V - 1)
    omega

private lemma exists_leaf_tree_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hcut : ∀ x : V, ¬G.IsCutVertex x)
    {v w : V} (hvw : G.Adj v w) :
    ∃ E_vw : Finset (Sym2 V),
      (E_vw : Set (Sym2 V)) ⊆ G.edgeSet ∧ E_vw.card = Fintype.card V - 1 ∧
      (∀ A : Finset (Sym2 V), (A ∩ E_vw).card ≤ graphicRank V A) ∧
      (∀ A : Finset (Sym2 V), s(v, w) ∉ A →
        (∃ u : V, u ≠ v ∧ (edgeSubgraph A).Reachable u v) →
        (A ∩ E_vw).card + 1 ≤ graphicRank V A) := by
  classical
  let V_compl : Set V := {x : V | x ≠ v}
  have hGv_conn : (G.induce V_compl).Connected :=
    let _ : Nonempty V_compl := ⟨⟨w, hvw.ne.symm⟩⟩
    SimpleGraph.Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      obtain ⟨p, hp⟩ := (hG a b).exists_walk_notMem_support_of_not_isCutVertex (hcut v) ha hb
      exact ⟨p.induce V_compl fun y hy hy_eq ↦ hp (hy_eq ▸ hy)⟩
  obtain ⟨T', hT'le, hT'tree⟩ := hGv_conn.exists_isTree_le
  let emb : Sym2 V_compl ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let E_rest : Finset (Sym2 V) := T'.edgeFinset.map emb
  let E_vw : Finset (Sym2 V) := insert s(v, w) E_rest
  have hE_vw_sub : (E_vw : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | he_rest
    · exact G.mem_edgeSet.mpr hvw
    · obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he_rest
      rcases Quot.exists_rep e' with ⟨⟨a, b⟩, rfl⟩
      exact G.mem_edgeSet.mpr (hT'le (SimpleGraph.mem_edgeFinset.mp he'))
  have hv_mem_only : ∀ e ∈ E_vw, v ∈ e → e = s(v, w) := by
    intro e he hve
    rcases Finset.mem_insert.mp he with rfl | he_rest
    · rfl
    · exfalso; obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he_rest
      rcases Quot.exists_rep e' with ⟨⟨a, b⟩, rfl⟩
      change v ∈ Sym2.map Subtype.val s(a, b) at hve
      rw [Sym2.map_mk, Sym2.mem_iff] at hve
      rcases hve with h | h <;> [exact a.2 h.symm; exact b.2 h.symm]
  have hsvw_not_mem : s(v, w) ∉ E_rest := fun hmem ↦ by
    obtain ⟨e', _, heq⟩ := Finset.mem_map.mp hmem
    rcases Quot.exists_rep e' with ⟨⟨a, b⟩, rfl⟩
    have hve : v ∈ emb s(a, b) := heq ▸ Sym2.mem_mk_left v w
    change v ∈ Sym2.map Subtype.val s(a, b) at hve
    rw [Sym2.map_mk, Sym2.mem_iff] at hve
    rcases hve with h | h <;> [exact a.2 h.symm; exact b.2 h.symm]
  have hV_compl_card : Fintype.card V_compl + 1 = Fintype.card V := by
    have huniq : Unique {x : V // x = v} := ⟨⟨⟨v, rfl⟩⟩, fun a ↦ Subtype.ext a.2⟩
    have hsub : Fintype.card V_compl = Fintype.card V - Fintype.card {x : V // x = v} :=
      Fintype.card_subtype_compl (fun x : V ↦ x = v)
    rw [Fintype.card_unique (α := {x : V // x = v})] at hsub
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  have hE_vw_card : E_vw.card = Fintype.card V - 1 := by
    rw [Finset.card_insert_of_notMem hsvw_not_mem, Finset.card_map]
    have hT'card := hT'tree.card_edgeFinset; omega
  have hloopless : ∀ e ∈ E_vw, ¬e.IsDiag := fun e he ↦
    G.not_isDiag_of_mem_edgeSet (hE_vw_sub he)
  have htree : (edgeSubgraph E_vw).IsTree := by
    let _ : Nonempty V := ⟨v⟩
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    refine ⟨SimpleGraph.Connected.mk fun {x y} ↦ ?_, ?_⟩
    · have hreach_w : ∀ z : V, (edgeSubgraph E_vw).Reachable z w := fun z ↦ by
        by_cases hzv : z = v
        · subst hzv
          exact ((edgeSubgraph_adj E_vw z w).mpr
            ⟨Finset.mem_insert_self s(z, w) E_rest, hvw.ne⟩).reachable
        · obtain ⟨p⟩ := hT'tree.connected ⟨z, hzv⟩ ⟨w, hvw.ne.symm⟩
          refine ⟨p.map ⟨Subtype.val, fun {a b} hab ↦ ?_⟩⟩
          rw [edgeSubgraph_adj]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab, Sym2.map_mk Subtype.val a b⟩),
            fun h ↦ hab.ne (Subtype.ext h)⟩
      exact (hreach_w x).trans (hreach_w y).symm
    · rw [edgeSet_edgeSubgraph_of_loopless hloopless, Set.ncard_coe_finset, hE_vw_card]; omega
  refine ⟨E_vw, hE_vw_sub, hE_vw_card, fun A ↦ ?_, fun A hsvw_not ⟨u, huv_ne, hreachA⟩ ↦ ?_⟩
  · have hsub : ((A ∩ E_vw : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ (edgeSubgraph E_vw).edgeSet := by
      rw [edgeSet_edgeSubgraph_of_loopless hloopless]
      exact Finset.coe_subset.mpr Finset.inter_subset_right
    rw [← (isAcyclic_edgeSubgraph_of_subset_edgeSet_isTree htree hsub).2]
    exact graphicRank_mono Finset.inter_subset_left
  · let B := A ∩ E_vw
    have hsub : ((B : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ (edgeSubgraph E_vw).edgeSet := by
      rw [edgeSet_edgeSubgraph_of_loopless hloopless]
      exact Finset.coe_subset.mpr Finset.inter_subset_right
    have hB_rank : graphicRank V B = B.card :=
      (isAcyclic_edgeSubgraph_of_subset_edgeSet_isTree htree hsub).2
    have hnreachB : ¬(edgeSubgraph B).Reachable u v := by
      rintro ⟨p⟩
      have hadj_pen := p.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne huv_ne)
      rw [edgeSubgraph_adj] at hadj_pen
      obtain ⟨hpA, hpE⟩ := Finset.mem_inter.mp hadj_pen.1
      exact hsvw_not
        ((hv_mem_only s(p.penultimate, v) hpE (Sym2.mem_mk_right p.penultimate v)) ▸ hpA)
    let φ : (edgeSubgraph B).ConnectedComponent → (edgeSubgraph A).ConnectedComponent :=
      SimpleGraph.ConnectedComponent.map
        (SimpleGraph.Hom.ofLE (edgeSubgraph_mono Finset.inter_subset_left))
    have hφ_surj : Function.Surjective φ := fun C ↦ by
      rcases C.exists_rep with ⟨x, rfl⟩; exact ⟨(edgeSubgraph B).connectedComponentMk x, rfl⟩
    let c₁ := (edgeSubgraph B).connectedComponentMk u
    let c₂ := (edgeSubgraph B).connectedComponentMk v
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hnreachB (SimpleGraph.ConnectedComponent.exact h)
    have hc_eq : φ c₁ = φ c₂ := SimpleGraph.ConnectedComponent.sound hreachA
    have hsurj_on : Set.SurjOn φ
        (Finset.univ.erase c₁ : Set (edgeSubgraph B).ConnectedComponent)
        ((Finset.univ : Finset (edgeSubgraph A).ConnectedComponent) :
          Set (edgeSubgraph A).ConnectedComponent) := by
      intro C _; obtain ⟨c, rfl⟩ := hφ_surj C
      by_cases hcc₁ : c = c₁
      · rw [hcc₁, hc_eq]
        exact ⟨c₂, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hc_ne.symm, Finset.mem_univ _⟩), rfl⟩
      · exact ⟨c, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hcc₁, Finset.mem_univ _⟩), rfl⟩
    have hcard_le := Finset.card_le_card_of_surjOn φ hsurj_on
    rw [Finset.card_univ, Finset.card_erase_of_mem (Finset.mem_univ c₁), Finset.card_univ,
      ← componentCount_def A, ← componentCount_def B] at hcard_le
    let _ : Nonempty V := ⟨v⟩
    have hposB := componentCount_pos B
    have hrankA := graphicRank_add_componentCount A
    have hrankB := graphicRank_add_componentCount B
    dsimp only [B] at hB_rank hrankB hcard_le hposB
    omega

private lemma lazy_rank_surplus_of_no_cutVertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hcyc : ¬G.IsAcyclic)
    (hcut : ∀ v : V, ¬G.IsCutVertex v) (o : V) :
    let d := Fintype.card V - 1
    2 ≤ d ∧
      (d : ℝ) / 3 + 2 / (7 * (d : ℝ)) ≤
        ((lazyHeights G o).card : ℝ)⁻¹ *
          ∑ f ∈ lazyHeights G o, (graphicRank V (zeroEdgeSet G f) : ℝ) := by
  classical
  have hcard3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hcyc
  set d := Fintype.card V - 1
  have hd2 : 2 ≤ d := by omega
  refine ⟨hd2, ?_⟩
  obtain ⟨S₀, hS₀G, hS₀tree⟩ := hG.exists_isTree_le
  have hS₀card : S₀.edgeFinset.card = d := by have := hS₀tree.card_edgeFinset; omega
  have hdart_card : Fintype.card S₀.Dart = 2 * d := by
    rw [SimpleGraph.dart_card_eq_twice_card_edges, hS₀card]
  have hex_tree : ∀ e : S₀.Dart, ∃ E_e : Finset (Sym2 V),
      (E_e : Set (Sym2 V)) ⊆ G.edgeSet ∧ E_e.card = d ∧
      (∀ A : Finset (Sym2 V), (A ∩ E_e).card ≤ graphicRank V A) ∧
      (∀ A : Finset (Sym2 V), s(e.fst, e.snd) ∉ A →
        (∃ u : V, u ≠ e.fst ∧ (edgeSubgraph A).Reachable u e.fst) →
        (A ∩ E_e).card + 1 ≤ graphicRank V A) :=
    fun e ↦ exists_leaf_tree_edges hG hcut (hS₀G e.adj)
  let E_tree : S₀.Dart → Finset (Sym2 V) := fun e ↦ Classical.choose (hex_tree e)
  have hE_spec : ∀ e : S₀.Dart,
      (E_tree e : Set (Sym2 V)) ⊆ G.edgeSet ∧ (E_tree e).card = d ∧
      (∀ A : Finset (Sym2 V), (A ∩ E_tree e).card ≤ graphicRank V A) ∧
      (∀ A : Finset (Sym2 V), s(e.fst, e.snd) ∉ A →
        (∃ u : V, u ≠ e.fst ∧ (edgeSubgraph A).Reachable u e.fst) →
        (A ∩ E_tree e).card + 1 ≤ graphicRank V A) :=
    fun e ↦ Classical.choose_spec (hex_tree e)
  have hdetector_pt : ∀ f ∈ lazyHeights G o,
      (if zeroEdgeSet G f ≠ ∅ ∧ zeroEdgeSet G f ≠ G.edgeFinset then 1 else 0) +
        ∑ e : S₀.Dart, (zeroEdgeSet G f ∩ E_tree e).card ≤
      2 * d * graphicRank V (zeroEdgeSet G f) := by
    intro f _; set A := zeroEdgeSet G f
    have hall_le : ∀ e : S₀.Dart, (A ∩ E_tree e).card ≤ graphicRank V A :=
      fun e ↦ (hE_spec e).2.2.1 A
    by_cases hpart : A ≠ ∅ ∧ A ≠ G.edgeFinset
    · rw [ite_eq_left hpart]
      obtain ⟨ed₀, hed₀⟩ := Finset.nonempty_iff_ne_empty.mpr hpart.1
      have hex_adj : ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ (edgeSubgraph A).Adj u₁ u₂ := by
        rcases Quot.exists_rep ed₀ with ⟨⟨u₁, u₂⟩, rfl⟩
        have hadjG := (mk_mem_zeroEdgeSet_iff.mp hed₀).1
        exact ⟨u₁, u₂, hadjG.ne, (edgeSubgraph_adj A u₁ u₂).mpr ⟨hed₀, hadjG.ne⟩⟩
      obtain ⟨u₁, u₂, hu12, hadjA⟩ := hex_adj
      let C : Set V := {x : V | (edgeSubgraph A).Reachable u₁ x}
      have hu₁C : u₁ ∈ C := SimpleGraph.Reachable.rfl
      have hu₂C : u₂ ∈ C := hadjA.reachable
      have hex_notC : ∃ z : V, z ∉ C := by
        by_contra hcon; push Not at hcon
        have hconst : ∀ x y : V, f x = f y := fun x y ↦ by
          obtain ⟨p⟩ := (hcon x).symm.trans (hcon y)
          induction p with
          | nil => rfl
          | @cons a b c hab _ ih =>
            rw [edgeSubgraph_adj] at hab
            exact (mk_mem_zeroEdgeSet_iff.mp hab.1).2.trans ih
        have hsubG : G.edgeFinset ⊆ A := by
          intro ed hed; rcases Quot.exists_rep ed with ⟨⟨x, y⟩, rfl⟩
          exact mk_mem_zeroEdgeSet_iff.mpr ⟨SimpleGraph.mem_edgeFinset.mp hed, hconst x y⟩
        exact hpart.2 (Finset.Subset.antisymm (zeroEdgeSet_subset G f) hsubG)
      obtain ⟨z, hzC⟩ := hex_notC
      obtain ⟨pS⟩ := hS₀tree.connected u₁ z
      obtain ⟨dart₀, -, hd_fst, hd_snd⟩ := pS.exists_boundary_dart C hu₁C hzC
      have hvw_notA : s(dart₀.fst, dart₀.snd) ∉ A := fun hy ↦
        hd_snd (hd_fst.trans ((edgeSubgraph_adj A dart₀.fst dart₀.snd).mpr
          ⟨hy, dart₀.adj.ne⟩).reachable)
      have hex_u' : ∃ u' : V, u' ≠ dart₀.fst ∧ (edgeSubgraph A).Reachable u' dart₀.fst := by
        by_cases h : u₁ = dart₀.fst
        · exact ⟨u₂, h ▸ hu12.symm, hu₂C.symm.trans hd_fst⟩
        · exact ⟨u₁, h, hd_fst⟩
      have hstrict := (hE_spec dart₀).2.2.2 A hvw_notA hex_u'
      have hrest : ∑ e ∈ Finset.univ.erase dart₀, (A ∩ E_tree e).card ≤
          (Finset.univ.erase dart₀ : Finset S₀.Dart).card * graphicRank V A := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun e _ ↦ hall_le e
      have hsplit : ∑ e : S₀.Dart, (A ∩ E_tree e).card =
          (A ∩ E_tree dart₀).card + ∑ e ∈ Finset.univ.erase dart₀, (A ∩ E_tree e).card :=
        (Finset.add_sum_erase Finset.univ (fun e ↦ (A ∩ E_tree e).card)
          (Finset.mem_univ dart₀)).symm
      have herase_card : (Finset.univ.erase dart₀ : Finset S₀.Dart).card + 1 = 2 * d := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ dart₀), Finset.card_univ, hdart_card]; omega
      rw [hsplit]; nlinarith
    · rw [ite_eq_right hpart, zero_add]
      have hsum : ∑ e : S₀.Dart, (A ∩ E_tree e).card ≤
          (Finset.univ : Finset S₀.Dart).card * graphicRank V A := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun e _ ↦ hall_le e
      rw [Finset.card_univ, hdart_card] at hsum; exact hsum
  have hsum_det : ((lazyHeights G o).filter
        (fun f ↦ zeroEdgeSet G f ≠ ∅ ∧ zeroEdgeSet G f ≠ G.edgeFinset)).card +
      ∑ e : S₀.Dart, ∑ f ∈ lazyHeights G o, (zeroEdgeSet G f ∩ E_tree e).card ≤
      2 * d * ∑ f ∈ lazyHeights G o, graphicRank V (zeroEdgeSet G f) := by
    have h1 := Finset.sum_le_sum hdetector_pt
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    rw [← Finset.card_filter, Finset.sum_comm (s := lazyHeights G o)] at h1
    exact h1
  have htree_edge_sum : ∀ e : S₀.Dart,
      d * (lazyHeights G o).card ≤
        3 * ∑ f ∈ lazyHeights G o, (zeroEdgeSet G f ∩ E_tree e).card := by
    intro e
    have hswap : ∑ f ∈ lazyHeights G o, (zeroEdgeSet G f ∩ E_tree e).card =
        ∑ ed ∈ E_tree e, ((lazyHeights G o).filter (fun f ↦ ed ∈ zeroEdgeSet G f)).card := by
      have h1 : ∀ f, (zeroEdgeSet G f ∩ E_tree e).card =
          ∑ ed ∈ E_tree e, if ed ∈ zeroEdgeSet G f then 1 else 0 := fun f ↦ by
        rw [show zeroEdgeSet G f ∩ E_tree e = (E_tree e).filter (fun ed ↦ ed ∈ zeroEdgeSet G f)
          from by ext ed; simp [and_comm], Finset.card_filter]
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ed _ ↦
        (Finset.card_filter (fun f ↦ ed ∈ zeroEdgeSet G f) (lazyHeights G o)).symm
    have hconst : (E_tree e).card * (lazyHeights G o).card =
        ∑ _ed ∈ E_tree e, (lazyHeights G o).card := by rw [Finset.sum_const, smul_eq_mul]
    rw [hswap, ← (hE_spec e).2.1, hconst, Finset.mul_sum]
    refine Finset.sum_le_sum fun ed hed ↦ ?_
    induction ed using Sym2.inductionOn with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp ((hE_spec e).1 hed)
    have hprob := lazy_zero_edge_prob hG huv o
    have hfilt : (lazyHeights G o).filter (fun f ↦ f u = f v) =
        (lazyHeights G o).filter (fun f ↦ s(u, v) ∈ zeroEdgeSet G f) := by
      ext f; simp only [Finset.mem_filter, mk_mem_zeroEdgeSet_iff, huv, true_and]
    rwa [hfilt] at hprob
  have hdart_tree_sum : 2 * d * d * (lazyHeights G o).card ≤
      3 * ∑ e : S₀.Dart, ∑ f ∈ lazyHeights G o, (zeroEdgeSet G f ∩ E_tree e).card := by
    have h1 := Finset.sum_le_sum fun e (_ : e ∈ (Finset.univ : Finset S₀.Dart)) ↦ htree_edge_sum e
    rw [Finset.sum_const, Finset.card_univ, hdart_card, smul_eq_mul, ← Finset.mul_sum] at h1
    linarith
  have hpart_zero := partial_zero_bound hG hcyc o
  set I := ((lazyHeights G o).filter
    (fun f ↦ zeroEdgeSet G f ≠ ∅ ∧ zeroEdgeSet G f ≠ G.edgeFinset)).card
  set S_e := ∑ e : S₀.Dart, ∑ f ∈ lazyHeights G o, (zeroEdgeSet G f ∩ E_tree e).card
  set S_r := ∑ f ∈ lazyHeights G o, graphicRank V (zeroEdgeSet G f)
  have hnat_final : (14 * d * d + 12) * (lazyHeights G o).card ≤ 42 * d * S_r := by
    have h1 : 12 * (lazyHeights G o).card ≤ 21 * I := by omega
    have h2 : 14 * d * d * (lazyHeights G o).card ≤ 21 * S_e :=
      calc 14 * d * d * (lazyHeights G o).card
          = 7 * (2 * d * d * (lazyHeights G o).card) := by ring
        _ ≤ 7 * (3 * S_e) := Nat.mul_le_mul_left 7 hdart_tree_sum
        _ = 21 * S_e := by ring
    have h3 : 21 * I + 21 * S_e ≤ 42 * d * S_r := by
      calc 21 * I + 21 * S_e = 21 * (I + S_e) := by ring
        _ ≤ 21 * (2 * d * S_r) := Nat.mul_le_mul_left 21 hsum_det
        _ = 42 * d * S_r := by ring
    calc (14 * d * d + 12) * (lazyHeights G o).card
        = 14 * d * d * (lazyHeights G o).card + 12 * (lazyHeights G o).card := by ring
      _ ≤ 21 * S_e + 21 * I := Nat.add_le_add h2 h1
      _ = 21 * I + 21 * S_e := by ring
      _ ≤ 42 * d * S_r := h3
  have hreal_final : ((14 : ℝ) * d * d + 12) * ((lazyHeights G o).card : ℝ) ≤
      42 * d * (S_r : ℝ) := by exact_mod_cast hnat_final
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < ((lazyHeights G o).card : ℝ) :=
    Nat.cast_pos.mpr (lazyHeights_nonempty hG o).card_pos
  have hdiv : ((14 : ℝ) * d * d + 12) / (42 * d) ≤
      ((lazyHeights G o).card : ℝ)⁻¹ * (S_r : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    calc (14 : ℝ) * d * d + 12
        = (((14 : ℝ) * d * d + 12) * ((lazyHeights G o).card : ℝ)) *
            ((lazyHeights G o).card : ℝ)⁻¹ := by rw [mul_inv_cancel_right₀ hN_pos.ne']
      _ ≤ (42 * d * (S_r : ℝ)) * ((lazyHeights G o).card : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hreal_final (by positivity)
      _ = ((lazyHeights G o).card : ℝ)⁻¹ * (S_r : ℝ) * (42 * d) := by ring
  have halg : (d : ℝ) / 3 + 2 / (7 * (d : ℝ)) = ((14 : ℝ) * d * d + 12) / (42 * d) := by
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'; field_simp; ring
  have hSr_eq : (S_r : ℝ) = ∑ f ∈ lazyHeights G o, (graphicRank V (zeroEdgeSet G f) : ℝ) := by
    simp [S_r]
  rw [halg, ← hSr_eq]; exact hdiv

private lemma exists_leaf_block_and_cutVertex {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hcut : ∃ v : V, G.IsCutVertex v) :
    ∃ (B : Set V) (c : V), G.IsBlock B ∧ G.IsCutVertex c ∧ c ∈ B ∧
      ∀ v ∈ B, G.IsCutVertex v → v = c := by
  classical
  let _ : Fintype G.BlockCutVertex := Fintype.ofFinite _
  have htree : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hG
  have hne_bc : Nonempty G.BlockCutVertex := htree.connected.nonempty
  obtain ⟨x, hxdeg⟩ := htree.isAcyclic.exists_degree_le_one
  rcases x with ⟨B, hB⟩ | ⟨v, hv⟩
  · obtain ⟨v₀, hv₀⟩ := hcut
    obtain ⟨p⟩ := htree.connected (.inl ⟨B, hB⟩) (.inr ⟨v₀, hv₀⟩)
    have hp_nil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne (by simp)
    have hpos : 0 < G.blockCutGraph.degree (.inl ⟨B, hB⟩) :=
      Finset.card_pos.mpr ⟨p.snd,
        (SimpleGraph.mem_neighborFinset G.blockCutGraph _ _).mpr (p.adj_snd hp_nil)⟩
    have hdeg1 : (G.blockCutGraph.neighborFinset (.inl ⟨B, hB⟩)).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hdeg1
    have hadj_y : G.blockCutGraph.Adj (.inl ⟨B, hB⟩) y :=
      (SimpleGraph.mem_neighborFinset G.blockCutGraph _ _).mp (hy ▸ Finset.mem_singleton_self y)
    rcases y with C | ⟨c, hc⟩
    · simp at hadj_y
    · have hcB : c ∈ B := (G.blockCutGraph_adj_block_cutVertex ⟨B, hB⟩ ⟨c, hc⟩).1 hadj_y
      refine ⟨B, c, hB, hc, hcB, fun v hvB hvcut ↦ ?_⟩
      have hv_mem : (.inr ⟨v, hvcut⟩ : G.BlockCutVertex) ∈
          G.blockCutGraph.neighborFinset (.inl ⟨B, hB⟩) :=
        (SimpleGraph.mem_neighborFinset G.blockCutGraph _ _).mpr
          ((G.blockCutGraph_adj_block_cutVertex ⟨B, hB⟩ ⟨v, hvcut⟩).2 hvB)
      rw [hy, Finset.mem_singleton] at hv_mem
      exact congrArg Subtype.val (Sum.inr.inj hv_mem)
  · exfalso
    obtain ⟨B₁, B₂, hB₁, hB₂, hne, hv1, hv2⟩ := hv.exists_isBlock_ne
    let n₁ : G.BlockCutVertex := .inl ⟨B₁, hB₁⟩
    let n₂ : G.BlockCutVertex := .inl ⟨B₂, hB₂⟩
    have hn12 : n₁ ≠ n₂ := fun h ↦ hne (congrArg Subtype.val (Sum.inl.inj h))
    have hadj1 : n₁ ∈ G.blockCutGraph.neighborFinset (.inr ⟨v, hv⟩) :=
      (SimpleGraph.mem_neighborFinset G.blockCutGraph _ _).mpr
        ((G.blockCutGraph_adj_cutVertex_block ⟨v, hv⟩ ⟨B₁, hB₁⟩).2 hv1)
    have hadj2 : n₂ ∈ G.blockCutGraph.neighborFinset (.inr ⟨v, hv⟩) :=
      (SimpleGraph.mem_neighborFinset G.blockCutGraph _ _).mpr
        ((G.blockCutGraph_adj_cutVertex_block ⟨v, hv⟩ ⟨B₂, hB₂⟩).2 hv2)
    have hsub : {n₁, n₂} ⊆ G.blockCutGraph.neighborFinset (.inr ⟨v, hv⟩) := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hadj1
      · rw [Finset.mem_singleton.mp hz]; exact hadj2
    have h2le : 2 ≤ G.blockCutGraph.degree (.inr ⟨v, hv⟩) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hn12]
      exact Finset.card_le_card hsub
    omega

private def complUnion {V : Type*} (B : Set V) (c : V) : Set V := {x : V | x ∉ B ∨ x = c}

private lemma mem_complUnion_self {V : Type*} (B : Set V) (c : V) : c ∈ complUnion B c :=
  Or.inr rfl

private lemma mem_onePointUnion_of_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} {c : V} (hB : G.IsBlock B)
    (huniq : ∀ v ∈ B, G.IsCutVertex v → v = c)
    {x y : V} (hxy : G.Adj x y) :
    (x ∈ B ∧ y ∈ B) ∨ (x ∈ complUnion B c ∧ y ∈ complUnion B c) := by
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
  · exact Or.inl ⟨hx, hy⟩
  · by_cases hxc : x = c
    · exact Or.inr ⟨Or.inr hxc, Or.inl hy⟩
    · exfalso
      obtain ⟨C, hC, hxyC⟩ := hxy.exists_isBlock_superset_pair
      have hxC : x ∈ C := hxyC (Set.mem_insert x {y})
      have hyC : y ∈ C := hxyC (Set.mem_insert_of_mem x (Set.mem_singleton y))
      have hBC : B ≠ C := fun h ↦ hy (h ▸ hyC)
      exact hxc (huniq x hx (hB.isCutVertex_of_ne hC hBC hx hxC))
  · by_cases hyc : y = c
    · exact Or.inr ⟨Or.inl hx, Or.inr hyc⟩
    · exfalso
      obtain ⟨C, hC, hxyC⟩ := hxy.exists_isBlock_superset_pair
      have hxC : x ∈ C := hxyC (Set.mem_insert x {y})
      have hyC : y ∈ C := hxyC (Set.mem_insert_of_mem x (Set.mem_singleton y))
      have hBC : B ≠ C := fun h ↦ hx (h ▸ hxC)
      exact hyc (huniq y hy (hB.isCutVertex_of_ne hC hBC hy hyC))
  · exact Or.inr ⟨Or.inl hx, Or.inl hy⟩

private lemma induce_compl_union_connected {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {B : Set V} {c : V}
    (hB : G.IsBlock B) (hc : G.IsCutVertex c)
    (huniq : ∀ v ∈ B, G.IsCutVertex v → v = c) :
    (G.induce (complUnion B c)).Connected := by
  classical
  let _ : Nonempty (complUnion B c) := ⟨⟨c, mem_complUnion_self B c⟩⟩
  refine SimpleGraph.Connected.mk fun {x y} ↦ ?_
  have hreach_c : ∀ z (hz : z ∈ complUnion B c),
      (G.induce (complUnion B c)).Reachable ⟨z, hz⟩ ⟨c, mem_complUnion_self B c⟩ := by
    intro z hz
    by_cases hzc : z = c
    · subst hzc; exact SimpleGraph.Reachable.rfl
    · have hzB : z ∉ B := hz.resolve_right hzc
      obtain ⟨p, hp⟩ := (hG z c).exists_isPath
      rw [SimpleGraph.reachable_induce_iff]
      refine ⟨p, fun w hw ↦ ?_⟩
      by_contra hw_not
      have hwB : w ∈ B := (by simpa [complUnion, not_or] using hw_not : w ∈ B ∧ w ≠ c).1
      have hwc : w ≠ c := (by simpa [complUnion, not_or] using hw_not : w ∈ B ∧ w ≠ c).2
      have hc_not_take : c ∉ (p.takeUntil w hw).support :=
        p.endpoint_notMem_support_takeUntil hp hw hwc.symm
      obtain ⟨C, hC, hzC⟩ := G.exists_isBlock_mem z
      have hCB : C ≠ B := fun h ↦ hzB (h ▸ hzC)
      have hravoid := (p.takeUntil w hw).reachableAvoiding_blockCutGraph
        ⟨C, hC⟩ ⟨B, hB⟩ hzC hwB {⟨c, hc⟩}
        (fun c' hc' hmem ↦ by
          rw [Set.mem_singleton_iff] at hc'
          subst hc'
          exact hc_not_take hmem)
      have hsingleton :
          (Sum.inr '' ({⟨c, hc⟩} : Set G.CutVertex) : Set G.BlockCutVertex) = {.inr ⟨c, hc⟩} :=
        Set.image_singleton
      rw [hsingleton, SimpleGraph.reachableAvoiding_singleton_adjHom_iff] at hravoid
      obtain ⟨q, hq⟩ := hravoid
      have hq_ne : (.inl ⟨B, hB⟩ : G.BlockCutVertex) ≠ .inl ⟨C, hC⟩ :=
        fun h ↦ hCB (congrArg Subtype.val (Sum.inl.inj h)).symm
      have hq_nil : ¬q.reverse.Nil := SimpleGraph.Walk.not_nil_of_ne hq_ne
      have hadj_snd := q.reverse.adj_snd hq_nil
      rcases h : q.reverse.snd with D | ⟨c', hc'⟩
      · rw [h] at hadj_snd; simp at hadj_snd
      · rw [h] at hadj_snd
        have hc'B : c' ∈ B :=
          (G.blockCutGraph_adj_block_cutVertex ⟨B, hB⟩ ⟨c', hc'⟩).1 hadj_snd
        have hc_rev : (.inr ⟨c, hc⟩ : G.BlockCutVertex) ∈ q.reverse.support := by
          have hsub : (⟨c', hc'⟩ : G.CutVertex) = ⟨c, hc⟩ := Subtype.ext (huniq c' hc'B hc')
          rw [← hsub, ← h]; exact q.reverse.getVert_mem_support 1
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hc_rev
        exact hq hc_rev
  exact (hreach_c x.1 x.2).trans (hreach_c y.1 y.2).symm

private lemma splitLazy_inv_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {B : Set V} {c : V}
    [DecidablePred (· ∈ B)] [Fintype B] [DecidableEq B]
    [Fintype (complUnion B c)] [DecidableEq (complUnion B c)]
    (hB : G.IsBlock B) (hcB : c ∈ B) (huniq : ∀ v ∈ B, G.IsCutVertex v → v = c)
    (hG₂ : (G.induce (complUnion B c)).Connected)
    (p : {f₁ : B → ℤ // f₁ ∈ lazyHeights (G.induce B) ⟨c, hcB⟩} ×
      {f₂ : complUnion B c → ℤ //
        f₂ ∈ lazyHeights (G.induce (complUnion B c)) ⟨c, mem_complUnion_self B c⟩}) :
    (fun x ↦ if hx : x ∈ B then p.1.1 ⟨x, hx⟩ else p.2.1 ⟨x, Or.inl hx⟩) ∈
      lazyHeights G c := by
  have hf₁ := (mem_lazyHeights_iff hB.connected).mp p.1.2
  have hf₂ := (mem_lazyHeights_iff hG₂).mp p.2.2
  rw [mem_lazyHeights_iff hG]
  refine ⟨by dsimp only; rw [dite_eq_left hcB]; exact hf₁.1, fun x y hxy ↦ ?_⟩
  dsimp only
  rcases mem_onePointUnion_of_adj hB huniq hxy with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
  · rw [dite_eq_left hx1, dite_eq_left hy1]; exact hf₁.2 hxy
  · have hval : ∀ z (hz : z ∈ complUnion B c),
        (if hz1 : z ∈ B then p.1.1 ⟨z, hz1⟩ else p.2.1 ⟨z, Or.inl hz1⟩) = p.2.1 ⟨z, hz⟩ := by
      intro z hz
      by_cases hz1 : z ∈ B
      · have hzc : z = c := hz.resolve_left (not_not.mpr hz1)
        subst hzc
        rw [dite_eq_left hz1]
        have hsub1 : (⟨z, hz1⟩ : B) = ⟨z, hcB⟩ := Subtype.ext rfl
        have hsub2 : (⟨z, hz⟩ : complUnion B z) = ⟨z, mem_complUnion_self B z⟩ := Subtype.ext rfl
        rw [congrArg p.1.1 hsub1, congrArg p.2.1 hsub2, hf₁.1, hf₂.1]
      · rw [dite_eq_right hz1]
    rw [hval x hx2, hval y hy2]; exact hf₂.2 hxy

private noncomputable def splitLazyEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {B : Set V} {c : V}
    [DecidablePred (· ∈ B)] [Fintype B] [DecidableEq B]
    [Fintype (complUnion B c)] [DecidableEq (complUnion B c)]
    (hB : G.IsBlock B) (hcB : c ∈ B) (huniq : ∀ v ∈ B, G.IsCutVertex v → v = c)
    (hG₂ : (G.induce (complUnion B c)).Connected) :
    {f : V → ℤ // f ∈ lazyHeights G c} ≃
      {f₁ : B → ℤ // f₁ ∈ lazyHeights (G.induce B) ⟨c, hcB⟩} ×
      {f₂ : complUnion B c → ℤ //
        f₂ ∈ lazyHeights (G.induce (complUnion B c)) ⟨c, mem_complUnion_self B c⟩} where
  toFun f :=
    (⟨fun x ↦ f.1 x.1, (mem_lazyHeights_iff hB.connected).mpr
      ⟨((mem_lazyHeights_iff hG).mp f.2).1,
       fun _ _ hxy ↦ ((mem_lazyHeights_iff hG).mp f.2).2 hxy⟩⟩,
     ⟨fun x ↦ f.1 x.1, (mem_lazyHeights_iff hG₂).mpr
      ⟨((mem_lazyHeights_iff hG).mp f.2).1,
       fun _ _ hxy ↦ ((mem_lazyHeights_iff hG).mp f.2).2 hxy⟩⟩)
  invFun p :=
    ⟨fun x ↦ if hx : x ∈ B then p.1.1 ⟨x, hx⟩ else p.2.1 ⟨x, Or.inl hx⟩,
     splitLazy_inv_mem hG hB hcB huniq hG₂ p⟩
  left_inv f := Subtype.ext (funext fun x ↦ by by_cases hx : x ∈ B <;> simp [hx])
  right_inv p := by
    rcases p with ⟨f₁, f₂⟩
    have hf₁ := (mem_lazyHeights_iff hB.connected).mp f₁.2
    have hf₂ := (mem_lazyHeights_iff hG₂).mp f₂.2
    refine Prod.ext (Subtype.ext (funext fun x ↦ ?_)) (Subtype.ext (funext fun x ↦ ?_))
    · dsimp only; exact dite_eq_left x.2
    · dsimp only
      by_cases hx : x.1 ∈ B
      · have hxc : x.1 = c := x.2.resolve_left (not_not.mpr hx)
        rw [dite_eq_left hx]
        have hsub1 : (⟨x.1, hx⟩ : B) = ⟨c, hcB⟩ := Subtype.ext hxc
        have hsub2 : x = ⟨c, mem_complUnion_self B c⟩ := Subtype.ext hxc
        rw [congrArg f₁.1 hsub1, congrArg f₂.1 hsub2, hf₁.1, hf₂.1]
      · exact dite_eq_right hx

private lemma card_edgeFinset_filter_sym2 {V : Type*}
    (G : SimpleGraph V) (U : Set V) [DecidablePred (· ∈ U.sym2)]
    [Fintype G.edgeSet] [Fintype (G.induce U).edgeSet] :
    (G.edgeFinset.filter (fun e ↦ e ∈ U.sym2)).card = (G.induce U).edgeFinset.card := by
  let emb : Sym2 U ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have heq : (G.induce U).edgeFinset.map emb = G.edgeFinset.filter (fun e ↦ e ∈ U.sym2) := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, SimpleGraph.mem_edgeFinset, emb,
      Function.Embedding.coeFn_mk]
    rcases Quot.exists_rep e with ⟨⟨x, y⟩, rfl⟩
    constructor
    · rintro ⟨e', he', heq'⟩
      rcases Quot.exists_rep e' with ⟨⟨a, b⟩, rfl⟩
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he'
      rw [Sym2.map_mk, Sym2.eq_iff] at heq'
      rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he', Set.mk_mem_sym2_iff.mpr ⟨a.2, b.2⟩⟩
      · exact ⟨he'.symm, Set.mk_mem_sym2_iff.mpr ⟨b.2, a.2⟩⟩
    · rintro ⟨hxy, hsym⟩
      obtain ⟨hx, hy⟩ := Set.mk_mem_sym2_iff.mp hsym
      exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, Sym2.map_mk Subtype.val ⟨x, hx⟩ ⟨y, hy⟩⟩
  rw [← heq, Finset.card_map]

private lemma lazy_rank_surplus_aux :
    ∀ (n : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V}, G.Connected → ¬G.IsAcyclic → ∀ (o : V),
      Fintype.card V = n →
      let d := Fintype.card V - 1
      2 ≤ d ∧
        (d : ℝ) / 3 + 2 / (7 * (d : ℝ)) ≤
          ((lazyHeights G o).card : ℝ)⁻¹ *
            ∑ f ∈ lazyHeights G o, (graphicRank V (zeroEdgeSet G f) : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G hG hcyc o hcard
    by_cases hcut : ∃ v : V, G.IsCutVertex v
    · classical
      obtain ⟨B, c, hB, hc, hcB, huniq⟩ := exists_leaf_block_and_cutVertex hG hcut
      let V₁ : Set V := B
      let V₂ : Set V := complUnion B c
      let G₁ := G.induce V₁
      let G₂ := G.induce V₂
      let c₁ : V₁ := ⟨c, hcB⟩
      let c₂ : V₂ := ⟨c, mem_complUnion_self B c⟩
      have hG₁ : G₁.Connected := hB.connected
      have hG₂ : G₂.Connected := induce_compl_union_connected hG hB hc huniq
      have hUnion : V₁ ∪ V₂ = Set.univ := by
        ext x; by_cases hx : x ∈ B <;> simp [V₁, V₂, complUnion, hx]
      have hInter : V₁ ∩ V₂ = {c} := by
        ext x
        exact ⟨fun ⟨hxB, h⟩ ↦ h.resolve_left (not_not.mpr hxB), fun h ↦ ⟨h ▸ hcB, Or.inr h⟩⟩
      have hV₁_ge : 2 ≤ Fintype.card V₁ := by
        obtain ⟨a, ha, b, hb, hab⟩ := hB.nontrivial_of_not_isIsolated hcB hc.not_isIsolated
        exact Fintype.one_lt_card_iff.mpr
          ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (congrArg Subtype.val h)⟩
      have hV₂_ge : 2 ≤ Fintype.card V₂ := by
        obtain ⟨B', C', hB', hC', hBC', hcB', hcC'⟩ := hc.exists_isBlock_ne
        obtain ⟨D, hD, hDB, hcD⟩ : ∃ D : Set V, G.IsBlock D ∧ D ≠ B ∧ c ∈ D := by
          by_cases h : B' = B
          · exact ⟨C', hC', h ▸ hBC'.symm, hcC'⟩
          · exact ⟨B', hB', h, hcB'⟩
        obtain ⟨u, huD, hcu⟩ := hD.exists_adj_of_ne hB hDB hcD hcB
        have huB : u ∉ B := fun huB ↦
          hcu.ne (hB.inter_subsingleton hD hDB.symm ⟨hcB, hcD⟩ ⟨huB, huD⟩)
        have hc₂_val : c₂.1 = c := rfl
        exact Fintype.one_lt_card_iff.mpr
          ⟨⟨u, Or.inl huB⟩, c₂, by
            intro h
            have hcu_eq : c = u := ((congrArg Subtype.val h).trans hc₂_val).symm
            exact huB (hcu_eq ▸ hcB)⟩
      have hcard_sum : Fintype.card V + 1 = Fintype.card V₁ + Fintype.card V₂ := by
        have hunion_fin : V₁.toFinset ∪ V₂.toFinset = Finset.univ := by
          ext x; simpa using (hUnion ▸ Set.mem_univ x : x ∈ V₁ ∪ V₂)
        have hinter_fin : V₁.toFinset ∩ V₂.toFinset = {c} := by
          ext x; simpa using (by rw [hInter] : x ∈ V₁ ∩ V₂ ↔ x ∈ ({c} : Set V))
        have hcu := Finset.card_union_add_card_inter V₁.toFinset V₂.toFinset
        rw [hunion_fin, hinter_fin, Finset.card_univ, Finset.card_singleton,
          Set.toFinset_card, Set.toFinset_card] at hcu
        exact hcu
      have hlt₁ : Fintype.card V₁ < n := by omega
      have hlt₂ : Fintype.card V₂ < n := by omega
      have hcyc_or : ¬G₁.IsAcyclic ∨ ¬G₂.IsAcyclic := by
        by_contra hnot; push Not at hnot
        obtain ⟨hacyc₁, hacyc₂⟩ := hnot
        have htree₁ : G₁.IsTree := ⟨hG₁, hacyc₁⟩
        have htree₂ : G₂.IsTree := ⟨hG₂, hacyc₂⟩
        let E₁ := G.edgeFinset.filter (fun e ↦ e ∈ V₁.sym2)
        let E₂ := G.edgeFinset.filter (fun e ↦ e ∈ V₂.sym2)
        have hE_union : G.edgeFinset = E₁ ∪ E₂ := by
          ext e
          simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          induction e using Sym2.inductionOn with | _ x y =>
          constructor
          · intro hxy
            rcases mem_onePointUnion_of_adj hB huniq hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact Or.inl ⟨hxy, Set.mk_mem_sym2_iff.mpr ⟨hx, hy⟩⟩
            · exact Or.inr ⟨hxy, Set.mk_mem_sym2_iff.mpr ⟨hx, hy⟩⟩
          · rintro (⟨hxy, _⟩ | ⟨hxy, _⟩) <;> exact hxy
        have hE_disj : Disjoint E₁ E₂ := by
          rw [Finset.disjoint_left]; intro e he1 he2
          simp only [E₁, E₂, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he1 he2
          rcases Quot.exists_rep e with ⟨⟨x, y⟩, rfl⟩
          obtain ⟨hx1, hy1⟩ := Set.mk_mem_sym2_iff.mp he1.2
          obtain ⟨hx2, hy2⟩ := Set.mk_mem_sym2_iff.mp he2.2
          have hxc : x = c := Set.mem_singleton_iff.mp (hInter ▸ Set.mem_inter hx1 hx2)
          have hyc : y = c := Set.mem_singleton_iff.mp (hInter ▸ Set.mem_inter hy1 hy2)
          have hadj : G.Adj x y := he1.1
          rw [hxc, hyc] at hadj
          exact G.loopless.irrefl c hadj
        have hG_edges : G.edgeFinset.card + 1 = Fintype.card V := by
          rw [hE_union, Finset.card_union_of_disjoint hE_disj,
            card_edgeFinset_filter_sym2 G V₁, card_edgeFinset_filter_sym2 G V₂]
          have h1 : (G.induce V₁).edgeFinset.card + 1 = Fintype.card V₁ := by
            simpa using htree₁.card_edgeFinset
          have h2 : (G.induce V₂).edgeFinset.card + 1 = Fintype.card V₂ := by
            simpa using htree₂.card_edgeFinset
          omega
        have hG_tree : G.IsTree := by
          rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq,
            Nat.card_eq_fintype_card, ← G.coe_edgeFinset, Set.ncard_coe_finset]
          exact ⟨hG, hG_edges⟩
        exact hcyc hG_tree.isAcyclic
      let e := splitLazyEquiv hG hB hcB huniq hG₂
      have hrank_split : ∀ f : V → ℤ,
          graphicRank V (zeroEdgeSet G f) =
            graphicRank V₁ (zeroEdgeSet G₁ (fun x : V₁ ↦ f x.1)) +
            graphicRank V₂ (zeroEdgeSet G₂ (fun x : V₂ ↦ f x.1)) := by
        intro f
        set A := zeroEdgeSet G f
        set A₁ := A.filter (fun ed ↦ ed ∈ V₁.sym2)
        set A₂ := A.filter (fun ed ↦ ed ∈ V₂.sym2)
        have hA_union : A = A₁ ∪ A₂ := by
          ext ed
          simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
          induction ed using Sym2.inductionOn with | _ x y =>
          constructor
          · intro hed
            rcases mem_onePointUnion_of_adj hB huniq (mk_mem_zeroEdgeSet_iff.mp hed).1 with
              ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact Or.inl ⟨hed, Set.mk_mem_sym2_iff.mpr ⟨hx, hy⟩⟩
            · exact Or.inr ⟨hed, Set.mk_mem_sym2_iff.mpr ⟨hx, hy⟩⟩
          · rintro (⟨hed, _⟩ | ⟨hed, _⟩) <;> exact hed
        have hA₁_sub : (A₁ : Set (Sym2 V)) ⊆ V₁.sym2 := fun ed hed ↦
          (Finset.mem_filter.mp (Finset.mem_coe.mp hed)).2
        have hA₂_sub : (A₂ : Set (Sym2 V)) ⊆ V₂.sym2 := fun ed hed ↦
          (Finset.mem_filter.mp (Finset.mem_coe.mp hed)).2
        have hind₁ : inducedEdgeFinset V₁ A₁ = zeroEdgeSet G₁ (fun x : V₁ ↦ f x.1) := by
          ext ed; induction ed using Sym2.inductionOn with | _ x y =>
          dsimp only [A₁, A]
          simp only [mk_mem_inducedEdgeFinset_iff, Finset.mem_filter,
            mk_mem_zeroEdgeSet_iff, Set.mk_mem_sym2_iff, x.2, y.2, and_self, and_true]
          rfl
        have hind₂ : inducedEdgeFinset V₂ A₂ = zeroEdgeSet G₂ (fun x : V₂ ↦ f x.1) := by
          ext ed; induction ed using Sym2.inductionOn with | _ x y =>
          dsimp only [A₂, A]
          simp only [mk_mem_inducedEdgeFinset_iff, Finset.mem_filter,
            mk_mem_zeroEdgeSet_iff, Set.mk_mem_sym2_iff, x.2, y.2, and_self, and_true]
          rfl
        rw [hA_union, graphicRank_onePointUnion_of_subset_sym2 V₁ V₂ c hUnion hInter A₁ A₂
          hA₁_sub hA₂_sub, hind₁, hind₂]
      let avg : ∀ {W : Type u} [Fintype W] [DecidableEq W], SimpleGraph W → W → ℝ :=
        fun H oH ↦ ((lazyHeights H oH).card : ℝ)⁻¹ *
          ∑ f ∈ lazyHeights H oH, (graphicRank _ (zeroEdgeSet H f) : ℝ)
      have havg_split : avg G c = avg G₁ c₁ + avg G₂ c₂ := by
        dsimp only [avg]
        have hcard_prod : (lazyHeights G c).card =
            (lazyHeights G₁ c₁).card * (lazyHeights G₂ c₂).card := by
          rw [← Fintype.card_coe (lazyHeights G c), Fintype.card_congr e, Fintype.card_prod,
            Fintype.card_coe, Fintype.card_coe]
        have hsum_prod : (∑ f ∈ lazyHeights G c, (graphicRank V (zeroEdgeSet G f) : ℝ)) =
            ((lazyHeights G₂ c₂).card : ℝ) *
              (∑ f₁ ∈ lazyHeights G₁ c₁, (graphicRank V₁ (zeroEdgeSet G₁ f₁) : ℝ)) +
            ((lazyHeights G₁ c₁).card : ℝ) *
              (∑ f₂ ∈ lazyHeights G₂ c₂, (graphicRank V₂ (zeroEdgeSet G₂ f₂) : ℝ)) := by
          rw [← Finset.sum_coe_sort (lazyHeights G c)]
          have heq_f : ∀ f : {f : V → ℤ // f ∈ lazyHeights G c},
              (graphicRank V (zeroEdgeSet G f.1) : ℝ) =
                (graphicRank V₁ (zeroEdgeSet G₁ (e f).1.1) : ℝ) +
                (graphicRank V₂ (zeroEdgeSet G₂ (e f).2.1) : ℝ) := fun f ↦ by
            exact_mod_cast hrank_split f.1
          simp_rw [heq_f]
          rw [Fintype.sum_equiv e _ (fun p ↦
            (graphicRank V₁ (zeroEdgeSet G₁ p.1.1) : ℝ) +
            (graphicRank V₂ (zeroEdgeSet G₂ p.2.1) : ℝ)) (fun _ ↦ rfl),
            Fintype.sum_prod_type]
          simp_rw [Finset.sum_add_distrib]
          have hleft : (∑ x : {f₁ : V₁ → ℤ // f₁ ∈ lazyHeights G₁ c₁},
              ∑ _y : {f₂ : V₂ → ℤ // f₂ ∈ lazyHeights G₂ c₂},
                (graphicRank V₁ (zeroEdgeSet G₁ x.1) : ℝ)) =
              ((lazyHeights G₂ c₂).card : ℝ) *
                (∑ f₁ ∈ lazyHeights G₁ c₁, (graphicRank V₁ (zeroEdgeSet G₁ f₁) : ℝ)) := by
            simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
            rw [← Finset.mul_sum]
            congr 1
            exact Finset.sum_coe_sort (lazyHeights G₁ c₁)
              (fun f₁ ↦ (graphicRank V₁ (zeroEdgeSet G₁ f₁) : ℝ))
          have hright : (∑ _x : {f₁ : V₁ → ℤ // f₁ ∈ lazyHeights G₁ c₁},
              ∑ y : {f₂ : V₂ → ℤ // f₂ ∈ lazyHeights G₂ c₂},
                (graphicRank V₂ (zeroEdgeSet G₂ y.1) : ℝ)) =
              ((lazyHeights G₁ c₁).card : ℝ) *
                (∑ f₂ ∈ lazyHeights G₂ c₂, (graphicRank V₂ (zeroEdgeSet G₂ f₂) : ℝ)) := by
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
            rw [← Finset.mul_sum]
            congr 1
            exact Finset.sum_coe_sort (lazyHeights G₂ c₂)
              (fun f₂ ↦ (graphicRank V₂ (zeroEdgeSet G₂ f₂) : ℝ))
          rw [hleft, hright]
        have hN₁ : ((lazyHeights G₁ c₁).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (lazyHeights_nonempty hG₁ c₁).card_pos.ne'
        have hN₂ : ((lazyHeights G₂ c₂).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (lazyHeights_nonempty hG₂ c₂).card_pos.ne'
        rw [hcard_prod, Nat.cast_mul, hsum_prod]; field_simp
      have havg_reroot : avg G o = avg G c := lazy_rank_avg_eq_of_reroot hG o c
      set d := Fintype.card V - 1
      set d₁ := Fintype.card V₁ - 1
      set d₂ := Fintype.card V₂ - 1
      have hd_sum : d = d₁ + d₂ := by omega
      have hd_cast : (d : ℝ) / 3 = (d₁ : ℝ) / 3 + (d₂ : ℝ) / 3 := by
        rw [hd_sum, Nat.cast_add]; ring
      rcases hcyc_or with hcyc₁ | hcyc₂
      · obtain ⟨hd₁2, hsurp₁⟩ := ih (Fintype.card V₁) hlt₁ hG₁ hcyc₁ c₁ rfl
        have hsurp₂ := zero_le_lazy_rank_surplus hG₂ c₂
        have hd2 : 2 ≤ d := by omega
        have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (by omega)
        have hd₁_le : (d₁ : ℝ) ≤ d := by exact_mod_cast (by omega : d₁ ≤ d)
        have hmono : (2 : ℝ) / (7 * (d : ℝ)) ≤ 2 / (7 * (d₁ : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        change 2 ≤ d ∧ (d : ℝ) / 3 + 2 / (7 * (d : ℝ)) ≤ avg G o
        exact ⟨hd2, by linarith⟩
      · obtain ⟨hd₂2, hsurp₂⟩ := ih (Fintype.card V₂) hlt₂ hG₂ hcyc₂ c₂ rfl
        have hsurp₁ := zero_le_lazy_rank_surplus hG₁ c₁
        have hd2 : 2 ≤ d := by omega
        have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (by omega)
        have hd₂_le : (d₂ : ℝ) ≤ d := by exact_mod_cast (by omega : d₂ ≤ d)
        have hmono : (2 : ℝ) / (7 * (d : ℝ)) ≤ 2 / (7 * (d₂ : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        change 2 ≤ d ∧ (d : ℝ) / 3 + 2 / (7 * (d : ℝ)) ≤ avg G o
        exact ⟨hd2, by linarith⟩
    · push Not at hcut
      exact lazy_rank_surplus_of_no_cutVertex hG hcyc hcut o

/-- Rank surplus in the uniform lazy model: for every finite connected simple graph `G` on
`d + 1` vertices containing a cycle, `2 ≤ d` and the mean zero-edge graphic rank is at least
`(d : ℝ) / 3 + 2 / (7 * (d : ℝ))`. -/
theorem lazy_rank_surplus {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hcyc : ¬G.IsAcyclic) (o : V) :
    let d := Fintype.card V - 1
    2 ≤ d ∧
      (d : ℝ) / 3 + 2 / (7 * (d : ℝ)) ≤
        ((lazyHeights G o).card : ℝ)⁻¹ *
          ∑ f ∈ lazyHeights G o, (graphicRank V (zeroEdgeSet G f) : ℝ) :=
  lazy_rank_surplus_aux (Fintype.card V) hG hcyc o rfl

end RankSurplus

end Papers.arxiv_2609_19728

end
