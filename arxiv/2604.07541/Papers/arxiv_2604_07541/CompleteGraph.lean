module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pjotr Buys, "Density of reliability roots
   of simple graphs in the unit disk", arXiv:2604.07541, https://arxiv.org/abs/2604.07541.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Reliability.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Combinatorics.Reliability.RealRoots
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Delete

/-!
# Complete-Graph Reliability and Split Reliability Asymptotics

This module formalizes Section 2 of Pjotr Buys, *Density of reliability roots of simple graphs in
the unit disk* (`arXiv:2604.07541`), in Lean with standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Conditioning on the connected component containing a distinguished vertex yields recursive
identities for both the all-terminal reliability polynomial `R(Kₙ; q)` and the two-terminal split
reliability polynomial `S(Kₙ; u, v; q)`, from which uniform convergence on compact subsets of the
open unit disk and accumulation of negative real reliability roots at `-1` follow.

## Main declarations

* `Papers.arxiv_2604_07541.reliabilityPoly_completeGraph_rec`,
  `Papers.arxiv_2604_07541.reliability_completeGraph_rec`: recursive identity for `R(Kₙ; q)`
  (`n ≥ 1`).
* `Papers.arxiv_2604_07541.splitReliabilityPoly_completeGraph_rec`,
  `Papers.arxiv_2604_07541.splitReliability_completeGraph_rec`,
  `Papers.arxiv_2604_07541.splitReliabilityPoly_completeGraph_eq`,
  `Papers.arxiv_2604_07541.splitReliability_completeGraph_eq`: recursive identity and terminal
  independence for `S(Kₙ; u, v; q)` (`n ≥ 2`).
* `Papers.arxiv_2604_07541.completeGraphSplitQuotPoly`,
  `Papers.arxiv_2604_07541.mul_completeGraphSplitQuotPoly_eq`,
  `Papers.arxiv_2604_07541.splitReliability_completeGraph_div_eq`: divisibility by `q^(n - 1)` and
  polynomial quotient for `S(Kₙ; u, v; q)` (`n ≥ 3`).
* `Papers.arxiv_2604_07541.anbnSeqA`, `Papers.arxiv_2604_07541.anbnSeqB`,
  `Papers.arxiv_2604_07541.tendsto_anbnSeqA`, `Papers.arxiv_2604_07541.tendsto_anbnSeqB`:
  binomial error sequences `aₙ, bₙ → 0` for `ρ ∈ [0, 1)`.
* `Papers.arxiv_2604_07541.tendstoUniformlyOn_completeGraph_reliability_closedBall`,
  `Papers.arxiv_2604_07541.tendstoUniformlyOn_completeGraph_reliability_compact`,
  `Papers.arxiv_2604_07541.tendstoUniformlyOn_completeGraphSplitQuotPoly_closedBall`,
  `Papers.arxiv_2604_07541.tendstoUniformlyOn_completeGraphSplitQuotPoly_compact`,
  `Papers.arxiv_2604_07541.tendstoUniformlyOn_completeGraph_splitReliability_succ_div_closedBall`,
  `Papers.arxiv_2604_07541.tendstoUniformlyOn_completeGraph_splitReliability_succ_div_compact`,
  `Papers.arxiv_2604_07541.tendstoUniformlyOn_completeGraph_splitReliability_div_closedBall`,
  `Papers.arxiv_2604_07541.tendstoUniformlyOn_completeGraph_splitReliability_div_compact`:
  uniform convergence `R(Kₙ; q) → 1` and `S(Kₙ; u, v; q) / q^(n - 1) → 2` on compact subsets of the
  open unit disk.
* `Papers.arxiv_2604_07541.exists_completeGraph_real_root_Ioo_neg_one`: accumulation of negative
  real reliability roots of `Kₙ` (`n ≡ 0, 3 mod 4`) at `-1`.

## Source correspondence

Corresponds to Section 2 of `main.tex`:

* `\label{eq:Rn-rec2}`: `reliabilityPoly_completeGraph_rec`, `reliability_completeGraph_rec`.
* `\label{eq:Sn-rec}`: `splitReliabilityPoly_completeGraph_rec`,
  `splitReliability_completeGraph_rec`.
* `\label{lem:anbn}`, `\label{eq:anbn}`: `anbnSeqA`, `anbnSeqB`, `tendsto_anbnSeqA`,
  `tendsto_anbnSeqB`.
* `\label{lem:limKn2}`: uniform and pointwise limit theorems for `R(Kₙ; q)` and
  `S(Kₙ; u, v; q) / q^(n - 1)`.
* Corollary 2.3: `exists_completeGraph_real_root_Ioo_neg_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_07541

open Polynomial Set Filter Topology Metric
open scoped Graph Graph.Reliability

section CompleteGraphCombinatorics

private def topEdgesIn {V : Type} [Fintype V] [DecidableEq V] (T : Finset V) : Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ T

private def topEdgesOut {V : Type} [Fintype V] [DecidableEq V] (T : Finset V) :
    Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∉ T

private def topEdgesCross {V : Type} [Fintype V] [DecidableEq V] (T : Finset V) :
    Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ T) ∧ ∃ y ∈ e, y ∉ T

private lemma topEdgesOut_eq_topEdgesIn_sdiff {V : Type} [Fintype V] [DecidableEq V]
    (T : Finset V) :
    topEdgesOut T = topEdgesIn (Finset.univ \ T) := by
  ext e; simp [topEdgesOut, topEdgesIn]

private lemma topEdgesIn_disjoint_topEdgesOut {V : Type} [Fintype V] [DecidableEq V]
    (T : Finset V) :
    Disjoint (topEdgesIn T) (topEdgesOut T) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with
  | _ a b =>
    simp only [topEdgesIn, topEdgesOut, Finset.mem_filter, Sym2.mem_iff] at h1 h2
    exact (h2.2 a (Or.inl rfl)) (h1.2 a (Or.inl rfl))

private lemma topEdgesIn_disjoint_topEdgesCross {V : Type} [Fintype V] [DecidableEq V]
    (T : Finset V) :
    Disjoint (topEdgesIn T) (topEdgesCross T) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [topEdgesIn, topEdgesCross, Finset.mem_filter] at h1 h2
  obtain ⟨y, hy, hyT⟩ := h2.2.2
  exact hyT (h1.2 y hy)

private lemma topEdgesOut_disjoint_topEdgesCross {V : Type} [Fintype V] [DecidableEq V]
    (T : Finset V) :
    Disjoint (topEdgesOut T) (topEdgesCross T) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [topEdgesOut, topEdgesCross, Finset.mem_filter] at h1 h2
  obtain ⟨x, hx, hxT⟩ := h2.2.1
  exact h1.2 x hx hxT

private lemma topEdges_union {V : Type} [Fintype V] [DecidableEq V] (T : Finset V) :
    topEdgesIn T ∪ topEdgesOut T ∪ topEdgesCross T = (⊤ : SimpleGraph V).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [topEdgesIn, topEdgesOut, topEdgesCross, Finset.mem_union, Finset.mem_filter,
      Sym2.mem_iff]
    refine ⟨?_, fun he ↦ ?_⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
      · exact Or.inl (Or.inl ⟨he, fun x hx ↦ by rcases hx with rfl | rfl <;> assumption⟩)
      · exact Or.inr ⟨he, ⟨a, Or.inl rfl, ha⟩, ⟨b, Or.inr rfl, hb⟩⟩
      · exact Or.inr ⟨he, ⟨b, Or.inr rfl, hb⟩, ⟨a, Or.inl rfl, ha⟩⟩
      · exact Or.inl (Or.inr ⟨he, fun x hx ↦ by rcases hx with rfl | rfl <;> assumption⟩)

private lemma card_topEdges_eq {V : Type} [Fintype V] [DecidableEq V] (T : Finset V) :
    (⊤ : SimpleGraph V).edgeFinset.card =
      (topEdgesIn T).card + (topEdgesOut T).card + (topEdgesCross T).card := by
  rw [← topEdges_union T, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · exact topEdgesIn_disjoint_topEdgesOut T
  · exact Finset.disjoint_union_left.mpr
      ⟨topEdgesIn_disjoint_topEdgesCross T, topEdgesOut_disjoint_topEdgesCross T⟩

private lemma card_topEdgesCross {V : Type} [Fintype V] [DecidableEq V] (T : Finset V) :
    (topEdgesCross T).card = T.card * (Fintype.card V - T.card) := by
  have hcard : (topEdgesCross T).card = (T ×ˢ (Finset.univ \ T)).card := by
    refine (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_product, Finset.mem_sdiff] at hp
      have hne : p.1 ≠ p.2 := fun h ↦ hp.2.2 (h ▸ hp.1)
      exact Finset.mem_filter.mpr ⟨by simp [hne], ⟨p.1, by simp, hp.1⟩, ⟨p.2, by simp, hp.2.2⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_product, Finset.mem_sdiff] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h1 h2
      · exact False.elim (hp₂.2.2 (h1 ▸ hp₁.1))
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [topEdgesCross, Finset.mem_filter, Sym2.mem_iff] at he
        obtain ⟨_, ⟨x, hx, hxT⟩, ⟨y, hy, hyT⟩⟩ := he
        refine ⟨(x, y), Finset.mem_product.mpr
          ⟨hxT, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyT⟩⟩, ?_⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        exacts [False.elim (hyT hxT), rfl, Sym2.eq_swap, False.elim (hyT hxT)]
  rw [hcard, Finset.card_product, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

private def liftEdges {V : Type} [DecidableEq V] (U : Finset V) (S' : Finset (Sym2 U)) :
    Finset (Sym2 V) :=
  S'.image (Sym2.map Subtype.val)

private lemma liftEdges_card {V : Type} [DecidableEq V] (U : Finset V) (S' : Finset (Sym2 U)) :
    (liftEdges U S').card = S'.card :=
  Finset.card_image_of_injective S' (Sym2.map.injective Subtype.val_injective)

private lemma liftEdges_injective {V : Type} [DecidableEq V] (U : Finset V) :
    Function.Injective (liftEdges U) :=
  Finset.image_injective (Sym2.map.injective Subtype.val_injective)

private lemma liftEdges_subset_topEdgesIn {V : Type} [Fintype V] [DecidableEq V] (U : Finset V)
    {S' : Finset (Sym2 U)} (hS' : S' ⊆ (⊤ : SimpleGraph U).edgeFinset) :
    liftEdges U S' ⊆ topEdgesIn U := by
  intro e he
  rw [liftEdges, Finset.mem_image] at he
  obtain ⟨e', he', rfl⟩ := he
  have he'' := hS' he'
  induction e' using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he''
    have hne : (a : V) ≠ b := fun h ↦ he'' (Subtype.ext h)
    refine Finset.mem_filter.mpr ⟨by simp [hne], fun x hx ↦ ?_⟩
    simp only [Sym2.map_mk, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> exact Subtype.coe_prop _

private lemma exists_liftEdges_eq {V : Type} [Fintype V] [DecidableEq V] (U : Finset V)
    {S₁ : Finset (Sym2 V)} (hS₁ : S₁ ⊆ topEdgesIn U) :
    ∃ S' ⊆ (⊤ : SimpleGraph U).edgeFinset, liftEdges U S' = S₁ := by
  classical
  refine ⟨(⊤ : SimpleGraph U).edgeFinset.filter (fun e' ↦ Sym2.map Subtype.val e' ∈ S₁),
    Finset.filter_subset _ _, ?_⟩
  ext e
  simp only [liftEdges, Finset.mem_image, Finset.mem_filter]
  refine ⟨fun ⟨e', ⟨_, h⟩, he⟩ ↦ he ▸ h, fun he ↦ ?_⟩
  have heIn := hS₁ he
  induction e using Sym2.ind with
  | _ a b =>
    simp only [topEdgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.top_adj, Sym2.mem_iff] at heIn
    refine ⟨s(⟨a, heIn.2 a (Or.inl rfl)⟩, ⟨b, heIn.2 b (Or.inr rfl)⟩), ⟨?_, he⟩, rfl⟩
    simp [Subtype.ext_iff, heIn.1]

private lemma card_topEdgesIn {V : Type} [Fintype V] [DecidableEq V] (U : Finset V) :
    (topEdgesIn U).card = (⊤ : SimpleGraph U).edgeFinset.card := by
  rw [← liftEdges_card U (⊤ : SimpleGraph U).edgeFinset]
  congr 1
  refine Finset.Subset.antisymm ?_ (liftEdges_subset_topEdgesIn U Subset.rfl)
  obtain ⟨S', hS', hEq⟩ := exists_liftEdges_eq U (Subset.rfl : topEdgesIn U ⊆ topEdgesIn U)
  rw [← hEq]
  exact Finset.image_subset_image hS'

private lemma reachable_fromEdgeSet_iff_of_disjoint {V : Type} [Fintype V] [DecidableEq V]
    {T : Finset V} {S : Finset (Sym2 V)} (hS : S ⊆ (⊤ : SimpleGraph V).edgeFinset)
    (hdisj : Disjoint S (topEdgesCross T)) {x y : V} (hx : x ∈ T) :
    (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable x y ↔
      y ∈ T ∧
        (SimpleGraph.fromEdgeSet ((S ∩ topEdgesIn T : Finset (Sym2 V)) : Set (Sym2 V))).Reachable
          x y := by
  constructor
  · rintro ⟨w⟩
    have hind : ∀ {a b : V} (w : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Walk a b),
        a ∈ T → b ∈ T ∧
          (SimpleGraph.fromEdgeSet
            ((S ∩ topEdgesIn T : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a b := by
      intro a b w ha
      induction w with
      | nil => exact ⟨ha, SimpleGraph.Reachable.rfl⟩
      | @cons a c b hadj _ ih =>
        rw [SimpleGraph.fromEdgeSet_adj] at hadj
        have hc : c ∈ T := by
          by_contra hcT
          exact Finset.disjoint_left.mp hdisj hadj.1
            (Finset.mem_filter.mpr ⟨hS hadj.1, ⟨a, by simp, ha⟩, ⟨c, by simp, hcT⟩⟩)
        have hin : s(a, c) ∈ S ∩ topEdgesIn T :=
          Finset.mem_inter.mpr ⟨hadj.1, Finset.mem_filter.mpr ⟨hS hadj.1, fun z hz ↦ by
            simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption⟩⟩
        have hadj' :
            (SimpleGraph.fromEdgeSet
              ((S ∩ topEdgesIn T : Finset (Sym2 V)) : Set (Sym2 V))).Adj a c := by
          rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hin, hadj.2⟩
        obtain ⟨hb, hrest⟩ := ih hc
        exact ⟨hb, hadj'.reachable.trans hrest⟩
    exact hind w hx
  · rintro ⟨_, hr⟩
    exact hr.mono (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr Finset.inter_subset_left))

private lemma reachable_liftEdges_iff {V : Type} [DecidableEq V] (U : Finset V)
    (S' : Finset (Sym2 U)) (a b : U) :
    (SimpleGraph.fromEdgeSet ((liftEdges U S' : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a.1 b.1
      ↔ (SimpleGraph.fromEdgeSet (S' : Set (Sym2 U))).Reachable a b := by
  constructor
  · rintro ⟨w⟩
    have hind : ∀ {x y : V}
        (w : (SimpleGraph.fromEdgeSet
          ((liftEdges U S' : Finset (Sym2 V)) : Set (Sym2 V))).Walk x y)
        (hx : x ∈ U) (hy : y ∈ U),
        (SimpleGraph.fromEdgeSet (S' : Set (Sym2 U))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y w hx hy
      induction w with
      | nil => exact SimpleGraph.Reachable.rfl
      | @cons x z y hadj _ ih =>
        rw [SimpleGraph.fromEdgeSet_adj] at hadj
        obtain ⟨hemem, hxz⟩ := hadj
        rw [Finset.mem_coe, liftEdges, Finset.mem_image] at hemem
        obtain ⟨e', he', heq⟩ := hemem
        induction e' using Sym2.ind with
        | _ p q =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          have hz : z ∈ U := by
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Subtype.coe_prop _
          have he'eq : s(⟨x, hx⟩, ⟨z, hz⟩) = s(p, q) := by
            rcases heq with ⟨hx1, hz1⟩ | ⟨hx1, hz1⟩
            · simp [Subtype.ext_iff, hx1, hz1]
            · rw [Sym2.eq_swap]; simp [Subtype.ext_iff, hx1, hz1]
          have hadj' : (SimpleGraph.fromEdgeSet (S' : Set (Sym2 U))).Adj ⟨x, hx⟩ ⟨z, hz⟩ := by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨he'eq ▸ he', fun h ↦ hxz (congrArg Subtype.val h)⟩
          exact hadj'.reachable.trans (ih hz hy)
    exact hind w a.2 b.2
  · rintro ⟨w⟩
    let f : SimpleGraph.fromEdgeSet (S' : Set (Sym2 U)) →g
        SimpleGraph.fromEdgeSet ((liftEdges U S' : Finset (Sym2 V)) : Set (Sym2 V)) :=
      { toFun := Subtype.val
        map_rel' := fun {p q} hpq ↦ by
          rw [SimpleGraph.fromEdgeSet_adj] at hpq ⊢
          exact ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s(p, q), hpq.1, rfl⟩),
            fun h ↦ hpq.2 (Subtype.ext h)⟩ }
    exact ⟨w.map f⟩

private noncomputable def compOf {V : Type} [Fintype V] (S : Finset (Sym2 V))
    (v₀ : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v₀ w

private lemma mem_compOf_iff {V : Type} [Fintype V] {S : Finset (Sym2 V)}
    {v₀ w : V} :
    w ∈ compOf S v₀ ↔ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v₀ w := by
  classical simp [compOf]

private lemma compOf_eq_univ_iff {V : Type} [Fintype V] {S : Finset (Sym2 V)}
    (v₀ : V) :
    compOf S v₀ = Finset.univ ↔ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Connected := by
  have : Nonempty V := ⟨v₀⟩
  refine ⟨fun h ↦ SimpleGraph.Connected.mk fun x y ↦ ?_,
    fun hc ↦ by ext w; exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ mem_compOf_iff.mpr (hc v₀ w)⟩⟩
  exact (mem_compOf_iff.mp (h ▸ Finset.mem_univ x)).symm.trans
    (mem_compOf_iff.mp (h ▸ Finset.mem_univ y))

private lemma compOf_eq_iff {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Sym2 V)}
    (hS : S ⊆ (⊤ : SimpleGraph V).edgeFinset) {v₀ : V} {T : Finset V} (hv₀ : v₀ ∈ T) :
    compOf S v₀ = T ↔
      Disjoint S (topEdgesCross T) ∧
        ∀ w : T,
          (SimpleGraph.fromEdgeSet
            ((S ∩ topEdgesIn T : Finset (Sym2 V)) : Set (Sym2 V))).Reachable v₀ w.1 := by
  constructor
  · rintro rfl
    have hdisj : Disjoint S (topEdgesCross (compOf S v₀)) := by
      rw [Finset.disjoint_left]
      intro e heS heC
      induction e using Sym2.ind with
      | _ a b =>
        simp only [topEdgesCross, Finset.mem_filter, Sym2.mem_iff] at heC
        obtain ⟨_, ⟨x, hx, hxC⟩, ⟨y, hy, hyC⟩⟩ := heC
        have hne : a ≠ b := by simpa [SimpleGraph.mem_edgeFinset] using hS heS
        have hab : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable a b := by
          have hadj : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj a b := by
            rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨heS, hne⟩
          exact hadj.reachable
        have hxy : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable x y := by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          exacts [SimpleGraph.Reachable.rfl, hab, hab.symm, SimpleGraph.Reachable.rfl]
        exact hyC (mem_compOf_iff.mpr ((mem_compOf_iff.mp hxC).trans hxy))
    exact ⟨hdisj, fun w ↦
      ((reachable_fromEdgeSet_iff_of_disjoint hS hdisj hv₀).mp (mem_compOf_iff.mp w.2)).2⟩
  · rintro ⟨hdisj, hall⟩
    ext w
    rw [mem_compOf_iff, reachable_fromEdgeSet_iff_of_disjoint hS hdisj hv₀]
    exact ⟨fun ⟨hw, _⟩ ↦ hw, fun hw ↦ ⟨hw, hall ⟨w, hw⟩⟩⟩

private lemma splitReliabilityPoly_eq_sum {V : Type} (G : SimpleGraph V) [Finite V]
    [Fintype G.edgeSet] {u v : V}
    [DecidablePred fun S : Finset (Sym2 V) ↦
      ¬ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable u v ∧
        ∀ w : V, (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable u w ∨
          (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v w] :
    G.splitReliabilityPoly u v =
      ∑ S ∈ G.edgeFinset.powerset.filter (fun S : Finset (Sym2 V) ↦
          ¬ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable u v ∧
            ∀ w : V, (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable u w ∨
              (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v w),
        (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
          (Polynomial.X : Polynomial ℤ) ^ (G.edgeFinset.card - S.card) := by
  classical
  have hE : (G.edgeFinset : Set (Sym2 V)) = E(Graph.ofSimpleGraph G) := by
    rw [SimpleGraph.coe_edgeFinset, Graph.edgeSet_ofSimpleGraph]
  rw [SimpleGraph.splitReliabilityPoly_def,
    (Graph.ofSimpleGraph G).splitReliabilityPoly_eq_sum u v hE]
  have hfilt :
      (G.edgeFinset.powerset.filter fun S : Finset (Sym2 V) ↦
          (Graph.ofSimpleGraph G).IsSplitEdgeSet u v (S : Set (Sym2 V))) =
        G.edgeFinset.powerset.filter (fun S : Finset (Sym2 V) ↦
          ¬ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable u v ∧
            ∀ w : V, (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable u w ∨
              (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v w) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, and_congr_right_iff]
    intro hS
    have hSE : (S : Set (Sym2 V)) ⊆ G.edgeSet := by
      rw [← SimpleGraph.coe_edgeFinset]; exact Finset.coe_subset.mpr hS
    have hdel : G.deleteEdges (G.edgeSet \ (S : Set (Sym2 V))) =
        SimpleGraph.fromEdgeSet (S : Set (Sym2 V)) := by
      ext x y
      simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_sdiff,
        SimpleGraph.mem_edgeSet, not_and, not_not]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 h1, h1.ne⟩, fun ⟨h1, _⟩ ↦ ⟨G.mem_edgeSet.mp (hSE h1), fun _ ↦ h1⟩⟩
    have hgr : (Graph.ofSimpleGraph G).restrict (S : Set (Sym2 V)) =
        Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))) := by
      rw [Graph.restrict_eq_deleteEdges, Graph.edgeSet_ofSimpleGraph,
        Graph.ofSimpleGraph_deleteEdges, hdel]
    rw [Graph.isSplitEdgeSet_iff_forall_reachable_or (by simp) (by simp), hgr]
    simp [Graph.edgeSet_ofSimpleGraph, hSE, SimpleGraph.reachable_ofSimpleGraph_iff]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  convert hfilt

private lemma topEdgesCross_sdiff {V : Type} [Fintype V] [DecidableEq V] (T : Finset V) :
    topEdgesCross (Finset.univ \ T) = topEdgesCross T := by
  ext e; simp [topEdgesCross]; tauto

private lemma reliabilityPoly_top_subtype_eq {V : Type} (U : Finset V) :
    (⊤ : SimpleGraph U).reliabilityPoly = (⊤ : SimpleGraph (Fin U.card)).reliabilityPoly :=
  SimpleGraph.Iso.reliabilityPoly_eq
    { toEquiv := (Fintype.equivFin U).trans (finCongr (Fintype.card_coe U))
      map_rel_iff' := by simp }

private lemma reliabilityPoly_top_sdiff_eq {V : Type} [Fintype V] [DecidableEq V] (U : Finset V) :
    (⊤ : SimpleGraph ↥(Finset.univ \ U)).reliabilityPoly =
      (⊤ : SimpleGraph (Fin (Fintype.card V - U.card))).reliabilityPoly := by
  have hcard : Fintype.card ↥(Finset.univ \ U) = Fintype.card V - U.card := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  exact SimpleGraph.Iso.reliabilityPoly_eq
    { toEquiv := (Fintype.equivFin _).trans (finCongr hcard), map_rel_iff' := by simp }

private lemma union_liftEdges_inter_in {V : Type} [Fintype V] [DecidableEq V] (T : Finset V)
    {A : Finset (Sym2 T)} {B : Finset (Sym2 ↥(Finset.univ \ T))}
    (hA : A ⊆ (⊤ : SimpleGraph T).edgeFinset)
    (hB : B ⊆ (⊤ : SimpleGraph ↥(Finset.univ \ T)).edgeFinset) :
    (liftEdges T A ∪ liftEdges (Finset.univ \ T) B) ∩ topEdgesIn T = liftEdges T A := by
  have hl1 := liftEdges_subset_topEdgesIn T hA
  have hl2 : liftEdges (Finset.univ \ T) B ⊆ topEdgesOut T := by
    rw [topEdgesOut_eq_topEdgesIn_sdiff]; exact liftEdges_subset_topEdgesIn _ hB
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hl1,
    Finset.disjoint_iff_inter_eq_empty.mp ((topEdgesIn_disjoint_topEdgesOut T).symm.mono_left hl2),
    Finset.union_empty]

private lemma union_liftEdges_inter_out {V : Type} [Fintype V] [DecidableEq V] (T : Finset V)
    {A : Finset (Sym2 T)} {B : Finset (Sym2 ↥(Finset.univ \ T))}
    (hA : A ⊆ (⊤ : SimpleGraph T).edgeFinset)
    (hB : B ⊆ (⊤ : SimpleGraph ↥(Finset.univ \ T)).edgeFinset) :
    (liftEdges T A ∪ liftEdges (Finset.univ \ T) B) ∩ topEdgesOut T =
      liftEdges (Finset.univ \ T) B := by
  have hl1 := liftEdges_subset_topEdgesIn T hA
  have hl2 : liftEdges (Finset.univ \ T) B ⊆ topEdgesOut T := by
    rw [topEdgesOut_eq_topEdgesIn_sdiff]; exact liftEdges_subset_topEdgesIn _ hB
  rw [Finset.union_inter_distrib_right,
    Finset.disjoint_iff_inter_eq_empty.mp ((topEdgesIn_disjoint_topEdgesOut T).mono_left hl1),
    Finset.empty_union, Finset.inter_eq_left.mpr hl2]

private lemma exists_liftEdges_partition {V : Type} [Fintype V] [DecidableEq V] (T : Finset V)
    {S : Finset (Sym2 V)} (hS : S ⊆ (⊤ : SimpleGraph V).edgeFinset)
    (hdisj : Disjoint S (topEdgesCross T)) :
    ∃ (S₁' : Finset (Sym2 T)) (S₂' : Finset (Sym2 ↥(Finset.univ \ T))),
      S₁' ⊆ (⊤ : SimpleGraph T).edgeFinset ∧
        S₂' ⊆ (⊤ : SimpleGraph ↥(Finset.univ \ T)).edgeFinset ∧
        liftEdges T S₁' = S ∩ topEdgesIn T ∧
        liftEdges (Finset.univ \ T) S₂' = S ∩ topEdgesOut T ∧
        liftEdges T S₁' ∪ liftEdges (Finset.univ \ T) S₂' = S := by
  obtain ⟨S₁', h1, heq1⟩ :=
    exists_liftEdges_eq T (Finset.inter_subset_right : S ∩ topEdgesIn T ⊆ topEdgesIn T)
  obtain ⟨S₂', h2, heq2⟩ :=
    exists_liftEdges_eq (Finset.univ \ T)
      (Finset.inter_subset_right : S ∩ topEdgesIn (Finset.univ \ T) ⊆ topEdgesIn (Finset.univ \ T))
  rw [← topEdgesOut_eq_topEdgesIn_sdiff] at heq2
  refine ⟨S₁', S₂', h1, h2, heq1, heq2, ?_⟩
  rw [heq1, heq2]
  ext e; simp only [Finset.mem_union, Finset.mem_inter]
  refine ⟨fun h ↦ h.elim And.left And.left, fun heS ↦ ?_⟩
  have heU := topEdges_union T ▸ hS heS; simp only [Finset.mem_union] at heU
  rcases heU with (heIn | heOut) | heCross
  · exact Or.inl ⟨heS, heIn⟩
  · exact Or.inr ⟨heS, heOut⟩
  · exact False.elim (Finset.disjoint_left.mp hdisj heS heCross)

private lemma connected_of_forall_reachable_liftEdges {V : Type} [DecidableEq V]
    (U : Finset V) (u₀ : U) {S' : Finset (Sym2 U)} {E₁ : Finset (Sym2 V)}
    (hEq : liftEdges U S' = E₁)
    (hall : ∀ w : U, (SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 V))).Reachable u₀.1 w.1) :
    (SimpleGraph.fromEdgeSet (S' : Set (Sym2 U))).Connected := by
  have : Nonempty U := ⟨u₀⟩
  have hr : ∀ w : U, (SimpleGraph.fromEdgeSet (S' : Set (Sym2 U))).Reachable u₀ w := fun w ↦ by
    rw [← reachable_liftEdges_iff U S' u₀ w, hEq]; exact hall w
  exact SimpleGraph.Connected.mk fun a b ↦ (hr a).symm.trans (hr b)

private lemma subset_and_disjoint_cross_of_liftEdges {V : Type} [Fintype V] [DecidableEq V]
    (T : Finset V) {S₁' : Finset (Sym2 T)} {S₂' : Finset (Sym2 ↥(Finset.univ \ T))}
    (h1 : S₁' ⊆ (⊤ : SimpleGraph T).edgeFinset)
    (h2 : S₂' ⊆ (⊤ : SimpleGraph ↥(Finset.univ \ T)).edgeFinset) :
    liftEdges T S₁' ∪ liftEdges (Finset.univ \ T) S₂' ⊆ (⊤ : SimpleGraph V).edgeFinset ∧
      Disjoint (liftEdges T S₁' ∪ liftEdges (Finset.univ \ T) S₂') (topEdgesCross T) := by
  have hl1 := liftEdges_subset_topEdgesIn T h1
  have hl2 : liftEdges (Finset.univ \ T) S₂' ⊆ topEdgesOut T := by
    rw [topEdgesOut_eq_topEdgesIn_sdiff]; exact liftEdges_subset_topEdgesIn _ h2
  exact ⟨Finset.union_subset (hl1.trans (Finset.filter_subset _ _))
      (hl2.trans (Finset.filter_subset _ _)),
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_left hl1
      (topEdgesIn_disjoint_topEdgesCross T),
      Finset.disjoint_of_subset_left hl2 (topEdgesOut_disjoint_topEdgesCross T)⟩⟩

private lemma sum_union_liftEdges_eq {V : Type} [Fintype V] [DecidableEq V] (T : Finset V)
    (P₁ : Finset (Finset (Sym2 T))) (P₂ : Finset (Finset (Sym2 ↥(Finset.univ \ T))))
    (hP₁ : ∀ S₁ ∈ P₁, S₁ ⊆ (⊤ : SimpleGraph T).edgeFinset)
    (hP₂ : ∀ S₂ ∈ P₂, S₂ ⊆ (⊤ : SimpleGraph ↥(Finset.univ \ T)).edgeFinset)
    {ℱ : Finset (Finset (Sym2 V))}
    (hℱ : ℱ = (P₁ ×ˢ P₂).image (fun p ↦ liftEdges T p.1 ∪ liftEdges (Finset.univ \ T) p.2)) :
    (∑ S ∈ ℱ, (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
        (Polynomial.X : Polynomial ℤ) ^ ((⊤ : SimpleGraph V).edgeFinset.card - S.card)) =
      (∑ S₁ ∈ P₁, (1 - (Polynomial.X : Polynomial ℤ)) ^ S₁.card *
          (Polynomial.X : Polynomial ℤ) ^ ((⊤ : SimpleGraph T).edgeFinset.card - S₁.card)) *
        (∑ S₂ ∈ P₂, (1 - (Polynomial.X : Polynomial ℤ)) ^ S₂.card *
          (Polynomial.X : Polynomial ℤ) ^
            ((⊤ : SimpleGraph ↥(Finset.univ \ T)).edgeFinset.card - S₂.card)) *
        (Polynomial.X : Polynomial ℤ) ^ (T.card * (Fintype.card V - T.card)) := by
  let Tc := Finset.univ \ T; let KT := (⊤ : SimpleGraph T); let KTc := (⊤ : SimpleGraph Tc)
  have hbij :
      (∑ S ∈ ℱ, (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
          (Polynomial.X : Polynomial ℤ) ^ ((⊤ : SimpleGraph V).edgeFinset.card - S.card)) =
        ∑ p ∈ P₁ ×ˢ P₂,
          (((1 - (Polynomial.X : Polynomial ℤ)) ^ p.1.card *
              (Polynomial.X : Polynomial ℤ) ^ (KT.edgeFinset.card - p.1.card)) *
            ((1 - (Polynomial.X : Polynomial ℤ)) ^ p.2.card *
              (Polynomial.X : Polynomial ℤ) ^ (KTc.edgeFinset.card - p.2.card))) *
            (Polynomial.X : Polynomial ℤ) ^ (T.card * (Fintype.card V - T.card)) := by
    rw [hℱ, Finset.sum_image]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_product] at hp
      have hA := hP₁ p.1 hp.1; have hB := hP₂ p.2 hp.2
      have hl2 : liftEdges Tc p.2 ⊆ topEdgesOut T := by
        rw [topEdgesOut_eq_topEdgesIn_sdiff]; exact liftEdges_subset_topEdgesIn Tc hB
      have hdisj := (topEdgesIn_disjoint_topEdgesOut T).mono (liftEdges_subset_topEdgesIn T hA) hl2
      have hcardU : (liftEdges T p.1 ∪ liftEdges Tc p.2).card = p.1.card + p.2.card := by
        rw [Finset.card_union_of_disjoint hdisj, liftEdges_card, liftEdges_card]
      have hle1 : p.1.card ≤ KT.edgeFinset.card := Finset.card_le_card hA
      have hle2 : p.2.card ≤ KTc.edgeFinset.card := Finset.card_le_card hB
      have hEcard : (⊤ : SimpleGraph V).edgeFinset.card =
          KT.edgeFinset.card + KTc.edgeFinset.card + T.card * (Fintype.card V - T.card) := by
        rw [card_topEdges_eq T, card_topEdgesIn T, topEdgesOut_eq_topEdgesIn_sdiff,
          card_topEdgesIn Tc, card_topEdgesCross T]
      have hsub : (⊤ : SimpleGraph V).edgeFinset.card - (p.1.card + p.2.card) =
          (KT.edgeFinset.card - p.1.card) + (KTc.edgeFinset.card - p.2.card) +
            T.card * (Fintype.card V - T.card) := by omega
      rw [hcardU, hsub, pow_add, pow_add, pow_add]; ring
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂; dsimp only at heq
      have hA1 := hP₁ p₁.1 hp₁.1; have hB1 := hP₂ p₁.2 hp₁.2
      have hA2 := hP₁ p₂.1 hp₂.1; have hB2 := hP₂ p₂.2 hp₂.2
      exact Prod.ext
        (liftEdges_injective T (by
          rw [← union_liftEdges_inter_in T hA1 hB1, heq, union_liftEdges_inter_in T hA2 hB2]))
        (liftEdges_injective Tc (by
          rw [← union_liftEdges_inter_out T hA1 hB1, heq, union_liftEdges_inter_out T hA2 hB2]))
  rw [hbij, ← Finset.sum_mul, Finset.sum_product]
  congr 1; simp_rw [← Finset.mul_sum]; rw [Finset.sum_mul]

private lemma sum_compOf_eq {V : Type} [Fintype V] [DecidableEq V] {v₀ : V} {T : Finset V}
    (hv₀ : v₀ ∈ T) :
    (∑ S ∈ (⊤ : SimpleGraph V).edgeFinset.powerset.filter (fun S : Finset (Sym2 V) ↦
        compOf S v₀ = T),
      (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
        (Polynomial.X : Polynomial ℤ) ^ ((⊤ : SimpleGraph V).edgeFinset.card - S.card)) =
      (⊤ : SimpleGraph (Fin T.card)).reliabilityPoly *
        (Polynomial.X : Polynomial ℤ) ^ (T.card * (Fintype.card V - T.card)) := by
  classical
  let Tc := Finset.univ \ T; let KT := (⊤ : SimpleGraph T); let KTc := (⊤ : SimpleGraph Tc)
  let P₁ := KT.edgeFinset.powerset.filter fun S' : Finset (Sym2 T) ↦
    (SimpleGraph.fromEdgeSet (S' : Set (Sym2 T))).Connected
  let P₂ := KTc.edgeFinset.powerset
  have hℱ :
      ((⊤ : SimpleGraph V).edgeFinset.powerset.filter (fun S : Finset (Sym2 V) ↦
          compOf S v₀ = T)) =
        (P₁ ×ˢ P₂).image (fun p ↦ liftEdges T p.1 ∪ liftEdges Tc p.2) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.mem_product, P₁, P₂]
    constructor
    · rintro ⟨hSsub, hcomp⟩
      obtain ⟨hdisj, hall⟩ := (compOf_eq_iff hSsub hv₀).mp hcomp
      obtain ⟨S₁', S₂', h1, h2, heq1, _, hU⟩ := exists_liftEdges_partition T hSsub hdisj
      exact ⟨(S₁', S₂'),
        ⟨⟨h1, connected_of_forall_reachable_liftEdges T ⟨v₀, hv₀⟩ heq1 hall⟩, h2⟩, hU⟩
    · rintro ⟨⟨S₁', S₂'⟩, ⟨⟨h1, hconn⟩, h2⟩, rfl⟩
      obtain ⟨hsub, hdisj⟩ := subset_and_disjoint_cross_of_liftEdges T h1 h2
      refine ⟨hsub, (compOf_eq_iff hsub hv₀).mpr ⟨hdisj, fun w ↦ ?_⟩⟩
      rw [union_liftEdges_inter_in T h1 h2, reachable_liftEdges_iff T S₁' ⟨v₀, hv₀⟩ w]
      exact hconn ⟨v₀, hv₀⟩ w
  have hsum := sum_union_liftEdges_eq T P₁ P₂
    (fun _ h ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp h).1)
    (fun _ h ↦ Finset.mem_powerset.mp h) hℱ
  have hP₁ : (∑ S₁ ∈ P₁, (1 - (Polynomial.X : Polynomial ℤ)) ^ S₁.card *
      (Polynomial.X : Polynomial ℤ) ^ (KT.edgeFinset.card - S₁.card)) = KT.reliabilityPoly := by
    rw [SimpleGraph.reliabilityPoly_eq_sum KT]
  have hP₂ : (∑ S₂ ∈ P₂, (1 - (Polynomial.X : Polynomial ℤ)) ^ S₂.card *
      (Polynomial.X : Polynomial ℤ) ^ (KTc.edgeFinset.card - S₂.card)) = 1 := by
    simpa [P₂] using Finset.sum_pow_mul_eq_add_pow (1 - (Polynomial.X : Polynomial ℤ))
      Polynomial.X KTc.edgeFinset
  rw [hsum, hP₁, hP₂, mul_one, reliabilityPoly_top_subtype_eq T]

private lemma sum_split_compOf_eq {V : Type} [Fintype V] [DecidableEq V] {u v : V}
    {T : Finset V} (huT : u ∈ T) (hvT : v ∉ T)
    [DecidablePred fun S : Finset (Sym2 V) ↦
      ¬ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable u v ∧
        (∀ w : V, (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable u w ∨
          (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v w) ∧
        compOf S u = T] :
    (∑ S ∈ (⊤ : SimpleGraph V).edgeFinset.powerset.filter
        (fun S : Finset (Sym2 V) ↦
          ¬ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable u v ∧
            (∀ w : V, (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable u w ∨
              (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v w) ∧
            compOf S u = T),
      (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
        (Polynomial.X : Polynomial ℤ) ^ ((⊤ : SimpleGraph V).edgeFinset.card - S.card)) =
      (⊤ : SimpleGraph (Fin T.card)).reliabilityPoly *
        (⊤ : SimpleGraph (Fin (Fintype.card V - T.card))).reliabilityPoly *
        (Polynomial.X : Polynomial ℤ) ^ (T.card * (Fintype.card V - T.card)) := by
  classical
  let Tc := Finset.univ \ T; let KT := (⊤ : SimpleGraph T); let KTc := (⊤ : SimpleGraph Tc)
  have hvTc : v ∈ Tc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvT⟩
  let P₁ := KT.edgeFinset.powerset.filter fun S' : Finset (Sym2 T) ↦
    (SimpleGraph.fromEdgeSet (S' : Set (Sym2 T))).Connected
  let P₂ := KTc.edgeFinset.powerset.filter fun S' : Finset (Sym2 Tc) ↦
    (SimpleGraph.fromEdgeSet (S' : Set (Sym2 Tc))).Connected
  have hℱ :
      ((⊤ : SimpleGraph V).edgeFinset.powerset.filter
        (fun S : Finset (Sym2 V) ↦
          ¬ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable u v ∧
            (∀ w : V, (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable u w ∨
              (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v w) ∧
            compOf S u = T)) =
        (P₁ ×ˢ P₂).image (fun p ↦ liftEdges T p.1 ∪ liftEdges Tc p.2) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.mem_product, P₁, P₂]
    constructor
    · rintro ⟨hSsub, hnuv, hallreach, hcompu⟩
      obtain ⟨hdisj, hallIn⟩ := (compOf_eq_iff hSsub huT).mp hcompu
      have hcompv : compOf S v = Tc := by
        ext w; rw [mem_compOf_iff, Finset.mem_sdiff]
        refine ⟨fun hr ↦ ⟨Finset.mem_univ _, fun hwT ↦ hnuv
          ((mem_compOf_iff.mp (hcompu.symm ▸ hwT)).trans hr.symm)⟩, fun ⟨_, hwT⟩ ↦ ?_⟩
        exact (hallreach w).resolve_left fun huw ↦ hwT (hcompu ▸ mem_compOf_iff.mpr huw)
      have hallOut := ((compOf_eq_iff hSsub hvTc).mp hcompv).2
      obtain ⟨S₁', S₂', h1, h2, heq1, heq2, hU⟩ := exists_liftEdges_partition T hSsub hdisj
      rw [topEdgesOut_eq_topEdgesIn_sdiff] at heq2
      exact ⟨(S₁', S₂'), ⟨⟨h1, connected_of_forall_reachable_liftEdges T ⟨u, huT⟩ heq1 hallIn⟩,
        ⟨h2, connected_of_forall_reachable_liftEdges Tc ⟨v, hvTc⟩ heq2 hallOut⟩⟩, hU⟩
    · rintro ⟨⟨S₁', S₂'⟩, ⟨⟨h1, hc1⟩, ⟨h2, hc2⟩⟩, rfl⟩
      obtain ⟨hsub, hdisj⟩ := subset_and_disjoint_cross_of_liftEdges T h1 h2
      have hcomp : compOf (liftEdges T S₁' ∪ liftEdges Tc S₂') u = T := by
        refine (compOf_eq_iff hsub huT).mpr ⟨hdisj, fun w ↦ ?_⟩
        rw [union_liftEdges_inter_in T h1 h2, reachable_liftEdges_iff T S₁' ⟨u, huT⟩ w]
        exact hc1 ⟨u, huT⟩ w
      have hcompv : compOf (liftEdges T S₁' ∪ liftEdges Tc S₂') v = Tc := by
        refine (compOf_eq_iff hsub hvTc).mpr ⟨by rw [topEdgesCross_sdiff]; exact hdisj, fun w ↦ ?_⟩
        have hinterOut : (liftEdges T S₁' ∪ liftEdges Tc S₂') ∩ topEdgesIn Tc = liftEdges Tc S₂' :=
          by rw [← topEdgesOut_eq_topEdgesIn_sdiff]; exact union_liftEdges_inter_out T h1 h2
        rw [hinterOut, reachable_liftEdges_iff Tc S₂' ⟨v, hvTc⟩ w]; exact hc2 ⟨v, hvTc⟩ w
      refine ⟨hsub, fun hr ↦ hvT (hcomp ▸ mem_compOf_iff.mpr hr), fun w ↦ ?_, hcomp⟩
      by_cases hwT : w ∈ T
      · left; exact mem_compOf_iff.mp (hcomp.symm ▸ hwT)
      · right; exact mem_compOf_iff.mp (hcompv.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwT⟩)
  have hsum := sum_union_liftEdges_eq T P₁ P₂
    (fun _ h ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp h).1)
    (fun _ h ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp h).1) hℱ
  have hP₁ : (∑ S₁ ∈ P₁, (1 - (Polynomial.X : Polynomial ℤ)) ^ S₁.card *
      (Polynomial.X : Polynomial ℤ) ^ (KT.edgeFinset.card - S₁.card)) = KT.reliabilityPoly := by
    rw [SimpleGraph.reliabilityPoly_eq_sum KT]
  have hP₂ : (∑ S₂ ∈ P₂, (1 - (Polynomial.X : Polynomial ℤ)) ^ S₂.card *
      (Polynomial.X : Polynomial ℤ) ^ (KTc.edgeFinset.card - S₂.card)) = KTc.reliabilityPoly := by
    rw [SimpleGraph.reliabilityPoly_eq_sum KTc]
  rw [hsum, hP₁, hP₂, reliabilityPoly_top_subtype_eq T, reliabilityPoly_top_sdiff_eq T]

private lemma card_filter_mem_subset_card_eq_choose {V : Type} [Fintype V] [DecidableEq V]
    {u : V} {U : Finset V} (huU : u ∈ U) {s : ℕ} (hs : 1 ≤ s) :
    (Finset.univ.filter fun T : Finset V ↦ u ∈ T ∧ T ⊆ U ∧ T.card = s).card =
      Nat.choose (U.erase u).card (s - 1) := by
  have hbij :
      (Finset.univ.filter fun T : Finset V ↦ u ∈ T ∧ T ⊆ U ∧ T.card = s).card =
        ((U.erase u).powersetCard (s - 1)).card := by
    refine Finset.card_bij (fun T _ ↦ T.erase u) ?_ ?_ ?_
    · intro T hT; rw [Finset.mem_filter] at hT
      rw [Finset.mem_powersetCard, Finset.card_erase_of_mem hT.2.1, hT.2.2.2]
      exact ⟨Finset.erase_subset_erase u hT.2.2.1, rfl⟩
    · intro T₁ hT₁ T₂ hT₂ heq; rw [Finset.mem_filter] at hT₁ hT₂
      rw [← Finset.insert_erase hT₁.2.1, ← Finset.insert_erase hT₂.2.1, heq]
    · intro S hS; rw [Finset.mem_powersetCard] at hS
      have huS : u ∉ S := fun h ↦ (Finset.mem_erase.mp (hS.1 h)).1 rfl
      refine ⟨insert u S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _,
        Finset.insert_subset huU (hS.1.trans (Finset.erase_subset _ _)), ?_⟩,
        Finset.erase_insert huS⟩
      rw [Finset.card_insert_of_notMem huS, hS.2]; omega
  rw [hbij, Finset.card_powersetCard]

/-- **All-Terminal Reliability Recursion for Complete Graphs** (Gilbert 1959; Buys 2026):
for every integer `n ≥ 1`,
`R(Kₙ; X) = 1 - ∑ s ∈ [1, n), C(n - 1, s - 1) * R(Kₛ; X) * X ^ (s * (n - s))`. -/
theorem reliabilityPoly_completeGraph_rec {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).reliabilityPoly =
      1 - ∑ s ∈ Finset.Ico 1 n,
        (Nat.choose (n - 1) (s - 1) : Polynomial ℤ) *
          (⊤ : SimpleGraph (Fin s)).reliabilityPoly *
          (Polynomial.X : Polynomial ℤ) ^ (s * (n - s)) := by
  classical
  let K := (⊤ : SimpleGraph (Fin n)); let v₀ : Fin n := ⟨0, hn⟩
  let 𝒯 : Finset (Finset (Fin n)) := Finset.univ.filter fun T ↦ v₀ ∈ T
  let term : Finset (Sym2 (Fin n)) → Polynomial ℤ :=
    fun S ↦ (1 - Polynomial.X) ^ S.card * Polynomial.X ^ (K.edgeFinset.card - S.card)
  have htotal : (∑ S ∈ K.edgeFinset.powerset, term S) = 1 := by
    simpa [term] using Finset.sum_pow_mul_eq_add_pow (1 - (Polynomial.X : Polynomial ℤ))
      Polynomial.X K.edgeFinset
  have hfib : (∑ S ∈ K.edgeFinset.powerset, term S) =
      ∑ T ∈ 𝒯, ∑ S ∈ K.edgeFinset.powerset.filter (fun S ↦ compOf S v₀ = T), term S := by
    refine (Finset.sum_fiberwise_of_maps_to (s := K.edgeFinset.powerset) (t := 𝒯)
      (g := fun S ↦ compOf S v₀) ?_ term).symm
    exact fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_compOf_iff.mpr .rfl⟩
  have hsplit := Finset.add_sum_erase 𝒯
    (fun T ↦ ∑ S ∈ K.edgeFinset.powerset.filter (fun S ↦ compOf S v₀ = T), term S)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  have hrel :
      (∑ S ∈ K.edgeFinset.powerset.filter (fun S ↦ compOf S v₀ = Finset.univ), term S) =
        K.reliabilityPoly := by
    rw [SimpleGraph.reliabilityPoly_eq_sum K]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, and_congr_right_iff]
    exact fun _ ↦ compOf_eq_univ_iff v₀
  have hproper :
      (∑ T ∈ 𝒯.erase Finset.univ,
          ∑ S ∈ K.edgeFinset.powerset.filter (fun S ↦ compOf S v₀ = T), term S) =
        ∑ s ∈ Finset.Ico 1 n,
          (Nat.choose (n - 1) (s - 1) : Polynomial ℤ) *
            (⊤ : SimpleGraph (Fin s)).reliabilityPoly *
            (Polynomial.X : Polynomial ℤ) ^ (s * (n - s)) := by
    have hcongr :
        (∑ T ∈ 𝒯.erase Finset.univ,
            ∑ S ∈ K.edgeFinset.powerset.filter (fun S ↦ compOf S v₀ = T), term S) =
          ∑ T ∈ 𝒯.erase Finset.univ,
            (⊤ : SimpleGraph (Fin T.card)).reliabilityPoly *
              (Polynomial.X : Polynomial ℤ) ^ (T.card * (n - T.card)) := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [Finset.mem_erase, Finset.mem_filter] at hT
      simpa only [Fintype.card_fin] using sum_compOf_eq hT.2.2
    rw [hcongr]
    have hmap : ∀ T ∈ 𝒯.erase Finset.univ, T.card ∈ Finset.Ico 1 n := by
      intro T hT; rw [Finset.mem_erase, Finset.mem_filter] at hT
      exact Finset.mem_Ico.mpr ⟨Finset.card_pos.mpr ⟨v₀, hT.2.2⟩, by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hT.1)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    have hconst :
        (∑ T ∈ (𝒯.erase Finset.univ).filter (fun T ↦ T.card = s),
            (⊤ : SimpleGraph (Fin T.card)).reliabilityPoly *
              (Polynomial.X : Polynomial ℤ) ^ (T.card * (n - T.card))) =
          ∑ _ ∈ (𝒯.erase Finset.univ).filter (fun T ↦ T.card = s),
            (⊤ : SimpleGraph (Fin s)).reliabilityPoly *
              (Polynomial.X : Polynomial ℤ) ^ (s * (n - s)) := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_; rw [Finset.mem_filter] at hT; rw [hT.2]
    have hfib_eq : (𝒯.erase Finset.univ).filter (fun T ↦ T.card = s) =
        Finset.univ.filter (fun T : Finset (Fin n) ↦
          v₀ ∈ T ∧ T ⊆ Finset.univ ∧ T.card = s) := by
      ext T; simp only [𝒯, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨_, hv⟩, hc⟩ ↦ ⟨hv, Finset.subset_univ _, hc⟩, fun ⟨hv, _, hc⟩ ↦ ⟨⟨?_, hv⟩, hc⟩⟩
      intro hU; rw [hU, Finset.card_univ, Fintype.card_fin] at hc; omega
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hfib_eq,
      card_filter_mem_subset_card_eq_choose (Finset.mem_univ v₀) hs.1,
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]; ring
  exact eq_sub_of_add_eq (by rw [← hrel, ← hproper, hsplit, ← hfib, htotal])

/-- Ring-evaluation form of `reliabilityPoly_completeGraph_rec`. -/
theorem reliability_completeGraph_rec {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R] (q : R) :
    (⊤ : SimpleGraph (Fin n)).reliability q =
      1 - ∑ s ∈ Finset.Ico 1 n,
        (Nat.choose (n - 1) (s - 1) : R) *
          (⊤ : SimpleGraph (Fin s)).reliability q * q ^ (s * (n - s)) := by
  rw [SimpleGraph.reliability_def, Graph.reliability_def, ← SimpleGraph.reliabilityPoly_def,
    reliabilityPoly_completeGraph_rec hn]
  simp only [eval₂_sub, eval₂_one, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_X, eval₂_natCast]
  simp [SimpleGraph.reliability_def, Graph.reliability_def, SimpleGraph.reliabilityPoly_def]

/-- **Split Reliability Recursion for Complete Graphs**: for distinct terminals `u ≠ v : Fin n`
(so `n ≥ 2`),
`S(Kₙ; u, v; X) = ∑ s ∈ [1, n), C(n - 2, s - 1) * R(Kₛ; X) * R(K_{n-s}; X) * X^(s*(n-s))`. -/
theorem splitReliabilityPoly_completeGraph_rec {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (⊤ : SimpleGraph (Fin n)).splitReliabilityPoly u v =
      ∑ s ∈ Finset.Ico 1 n,
        (Nat.choose (n - 2) (s - 1) : Polynomial ℤ) *
          (⊤ : SimpleGraph (Fin s)).reliabilityPoly *
          (⊤ : SimpleGraph (Fin (n - s))).reliabilityPoly *
          (Polynomial.X : Polynomial ℤ) ^ (s * (n - s)) := by
  classical
  let K := (⊤ : SimpleGraph (Fin n))
  let 𝒯 : Finset (Finset (Fin n)) := Finset.univ.filter fun T ↦ u ∈ T ∧ v ∉ T
  let P := K.edgeFinset.powerset.filter fun S : Finset (Sym2 (Fin n)) ↦
    ¬ (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).Reachable u v ∧
      ∀ w : Fin n, (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).Reachable u w ∨
        (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).Reachable v w
  let term : Finset (Sym2 (Fin n)) → Polynomial ℤ :=
    fun S ↦ (1 - Polynomial.X) ^ S.card * Polynomial.X ^ (K.edgeFinset.card - S.card)
  rw [splitReliabilityPoly_eq_sum K]
  change (∑ S ∈ P, term S) = _
  have hfib : (∑ S ∈ P, term S) =
      ∑ T ∈ 𝒯, ∑ S ∈ P.filter (fun S ↦ compOf S u = T), term S := by
    refine (Finset.sum_fiberwise_of_maps_to (s := P) (t := 𝒯) (g := fun S ↦ compOf S u)
      (fun S hS ↦ ?_) term).symm
    rw [Finset.mem_filter] at hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_compOf_iff.mpr .rfl,
      by rw [mem_compOf_iff]; exact hS.2.1⟩
  have hcongr :
      (∑ T ∈ 𝒯, ∑ S ∈ P.filter (fun S ↦ compOf S u = T), term S) =
        ∑ T ∈ 𝒯,
          (⊤ : SimpleGraph (Fin T.card)).reliabilityPoly *
            (⊤ : SimpleGraph (Fin (n - T.card))).reliabilityPoly *
            (Polynomial.X : Polynomial ℤ) ^ (T.card * (n - T.card)) := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.mem_filter] at hT
    have hfilt :
        P.filter (fun S ↦ compOf S u = T) =
          K.edgeFinset.powerset.filter fun S : Finset (Sym2 (Fin n)) ↦
            ¬ (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).Reachable u v ∧
              (∀ w : Fin n, (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).Reachable u w ∨
                (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).Reachable v w) ∧
              compOf S u = T := by
      ext S; simp only [P, Finset.mem_filter, and_assoc]
    rw [hfilt]
    have hsub := sum_split_compOf_eq hT.2.1 hT.2.2
    rw [Fintype.card_fin] at hsub; exact hsub
  rw [hfib, hcongr]
  have hmap : ∀ T ∈ 𝒯, T.card ∈ Finset.Ico 1 n := by
    intro T hT; rw [Finset.mem_filter] at hT
    have hne : T ≠ Finset.univ := fun h ↦ hT.2.2 (h.symm ▸ Finset.mem_univ v)
    exact Finset.mem_Ico.mpr ⟨Finset.card_pos.mpr ⟨u, hT.2.1⟩, by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Ico] at hs
  have hconst :
      (∑ T ∈ 𝒯.filter (fun T ↦ T.card = s),
          (⊤ : SimpleGraph (Fin T.card)).reliabilityPoly *
            (⊤ : SimpleGraph (Fin (n - T.card))).reliabilityPoly *
            (Polynomial.X : Polynomial ℤ) ^ (T.card * (n - T.card))) =
        ∑ _ ∈ 𝒯.filter (fun T ↦ T.card = s),
          (⊤ : SimpleGraph (Fin s)).reliabilityPoly *
            (⊤ : SimpleGraph (Fin (n - s))).reliabilityPoly *
            (Polynomial.X : Polynomial ℤ) ^ (s * (n - s)) := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_; rw [Finset.mem_filter] at hT; rw [hT.2]
  have hfib_eq : 𝒯.filter (fun T ↦ T.card = s) =
      Finset.univ.filter (fun T : Finset (Fin n) ↦
        u ∈ T ∧ T ⊆ Finset.univ.erase v ∧ T.card = s) := by
    ext T; simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_erase,
      Finset.subset_univ]; tauto
  have hu_mem : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩
  have hcardU : ((Finset.univ.erase v).erase u).card = n - 2 := by
    rw [Finset.card_erase_of_mem hu_mem, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]; omega
  rw [hconst, Finset.sum_const, nsmul_eq_mul, hfib_eq,
    card_filter_mem_subset_card_eq_choose hu_mem hs.1, hcardU]; ring

/-- Ring-evaluation form of `splitReliabilityPoly_completeGraph_rec`. -/
theorem splitReliability_completeGraph_rec {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    {R : Type*} [CommRing R] (q : R) :
    (⊤ : SimpleGraph (Fin n)).splitReliability u v q =
      ∑ s ∈ Finset.Ico 1 n,
        (Nat.choose (n - 2) (s - 1) : R) *
          (⊤ : SimpleGraph (Fin s)).reliability q *
          (⊤ : SimpleGraph (Fin (n - s))).reliability q *
          q ^ (s * (n - s)) := by
  rw [SimpleGraph.splitReliability_def, Graph.splitReliability_def,
    ← SimpleGraph.splitReliabilityPoly_def, splitReliabilityPoly_completeGraph_rec huv]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_X, eval₂_natCast]
  simp [SimpleGraph.reliability_def, Graph.reliability_def, SimpleGraph.reliabilityPoly_def]

/-- Terminal independence of `splitReliabilityPoly` on complete graphs. -/
theorem splitReliabilityPoly_completeGraph_eq {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    (⊤ : SimpleGraph (Fin n)).splitReliabilityPoly u₁ v₁ =
      (⊤ : SimpleGraph (Fin n)).splitReliabilityPoly u₂ v₂ := by
  rw [splitReliabilityPoly_completeGraph_rec h₁, splitReliabilityPoly_completeGraph_rec h₂]

/-- Terminal independence of `splitReliability` on complete graphs in any commutative ring. -/
theorem splitReliability_completeGraph_eq {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) {R : Type*} [CommRing R] (q : R) :
    (⊤ : SimpleGraph (Fin n)).splitReliability u₁ v₁ q =
      (⊤ : SimpleGraph (Fin n)).splitReliability u₂ v₂ q := by
  rw [SimpleGraph.splitReliability_def, Graph.splitReliability_def,
    SimpleGraph.splitReliability_def, Graph.splitReliability_def,
    ← SimpleGraph.splitReliabilityPoly_def, ← SimpleGraph.splitReliabilityPoly_def,
    splitReliabilityPoly_completeGraph_eq h₁ h₂]

/-- The polynomial quotient `S(Kₙ; u, v; X) / X^(n - 1)` for `n ≥ 3`. -/
noncomputable def completeGraphSplitQuotPoly (n : ℕ) : Polynomial ℤ :=
  2 * (⊤ : SimpleGraph (Fin (n - 1))).reliabilityPoly +
    ∑ s ∈ Finset.Ico 2 (n - 1),
      (Nat.choose (n - 2) (s - 1) : Polynomial ℤ) *
        (⊤ : SimpleGraph (Fin s)).reliabilityPoly *
        (⊤ : SimpleGraph (Fin (n - s))).reliabilityPoly *
        Polynomial.X ^ ((s - 1) * (n - s - 1))

/-- Definitional unfolding of `completeGraphSplitQuotPoly`. -/
theorem completeGraphSplitQuotPoly_def (n : ℕ) :
    completeGraphSplitQuotPoly n =
      2 * (⊤ : SimpleGraph (Fin (n - 1))).reliabilityPoly +
        ∑ s ∈ Finset.Ico 2 (n - 1),
          (Nat.choose (n - 2) (s - 1) : Polynomial ℤ) *
            (⊤ : SimpleGraph (Fin s)).reliabilityPoly *
            (⊤ : SimpleGraph (Fin (n - s))).reliabilityPoly *
            Polynomial.X ^ ((s - 1) * (n - s - 1)) := by
  rw [completeGraphSplitQuotPoly]

/-- Evaluation of `completeGraphSplitQuotPoly n` via `Polynomial.aeval` in any commutative ring.
-/
theorem completeGraphSplitQuotPoly_aeval_eq (n : ℕ) {R : Type*} [CommRing R] (q : R) :
    Polynomial.aeval q (completeGraphSplitQuotPoly n) =
      2 * (⊤ : SimpleGraph (Fin (n - 1))).reliability q +
        ∑ s ∈ Finset.Ico 2 (n - 1),
          (Nat.choose (n - 2) (s - 1) : R) *
            (⊤ : SimpleGraph (Fin s)).reliability q *
            (⊤ : SimpleGraph (Fin (n - s))).reliability q *
            q ^ ((s - 1) * (n - s - 1)) := by
  rw [completeGraphSplitQuotPoly_def]
  simp only [map_add, map_mul, map_ofNat, map_sum, map_pow, aeval_X, aeval_natCast]
  simp [SimpleGraph.reliability_def, Graph.reliability_eq_aeval, SimpleGraph.reliabilityPoly_def]

/-- Polynomial divisibility identity `X^(n - 1) * completeGraphSplitQuotPoly n = S(Kₙ; u, v; X)`
for `n ≥ 3` and `u ≠ v`. -/
theorem mul_completeGraphSplitQuotPoly_eq {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    (Polynomial.X : Polynomial ℤ) ^ (n - 1) * completeGraphSplitQuotPoly n =
      (⊤ : SimpleGraph (Fin n)).splitReliabilityPoly u v := by
  rw [splitReliabilityPoly_completeGraph_rec huv]
  have hsplit1 : Finset.Ico 1 n = insert 1 (Finset.Ico 2 n) := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hsplit2 : Finset.Ico 2 n = insert (n - 1) (Finset.Ico 2 (n - 1)) := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp)]
  have h1 : (Nat.choose (n - 2) (1 - 1) : Polynomial ℤ) *
      (⊤ : SimpleGraph (Fin 1)).reliabilityPoly * (⊤ : SimpleGraph (Fin (n - 1))).reliabilityPoly *
      (Polynomial.X : Polynomial ℤ) ^ (1 * (n - 1)) =
      (⊤ : SimpleGraph (Fin (n - 1))).reliabilityPoly *
        (Polynomial.X : Polynomial ℤ) ^ (n - 1) := by
    simp [SimpleGraph.reliabilityPoly_completeGraph_one]
  have hn1 : (Nat.choose (n - 2) (n - 1 - 1) : Polynomial ℤ) *
      (⊤ : SimpleGraph (Fin (n - 1))).reliabilityPoly *
      (⊤ : SimpleGraph (Fin (n - (n - 1)))).reliabilityPoly *
      (Polynomial.X : Polynomial ℤ) ^ ((n - 1) * (n - (n - 1))) =
      (⊤ : SimpleGraph (Fin (n - 1))).reliabilityPoly *
        (Polynomial.X : Polynomial ℤ) ^ (n - 1) := by
    rw [show n - (n - 1) = 1 by omega, show n - 1 - 1 = n - 2 by omega, Nat.choose_self,
      SimpleGraph.reliabilityPoly_completeGraph_one]; simp
  rw [h1, hn1, completeGraphSplitQuotPoly_def, mul_add, Finset.mul_sum]
  have hmid :
      (∑ s ∈ Finset.Ico 2 (n - 1), (Polynomial.X : Polynomial ℤ) ^ (n - 1) *
          ((Nat.choose (n - 2) (s - 1) : Polynomial ℤ) *
            (⊤ : SimpleGraph (Fin s)).reliabilityPoly *
            (⊤ : SimpleGraph (Fin (n - s))).reliabilityPoly *
            (Polynomial.X : Polynomial ℤ) ^ ((s - 1) * (n - s - 1)))) =
        ∑ s ∈ Finset.Ico 2 (n - 1), (Nat.choose (n - 2) (s - 1) : Polynomial ℤ) *
          (⊤ : SimpleGraph (Fin s)).reliabilityPoly *
          (⊤ : SimpleGraph (Fin (n - s))).reliabilityPoly *
          (Polynomial.X : Polynomial ℤ) ^ (s * (n - s)) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    obtain ⟨a, ha⟩ : ∃ a, s = a + 1 := ⟨s - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, n - s = b + 1 := ⟨n - s - 1, by omega⟩
    have hexp : n - 1 + (s - 1) * (n - s - 1) = s * (n - s) := by
      rw [show n - 1 = a + b + 1 by omega, show s - 1 = a by omega,
        show n - s - 1 = b by omega, hb, ha]; ring
    calc
      (Polynomial.X : Polynomial ℤ) ^ (n - 1) * ((Nat.choose (n - 2) (s - 1) : Polynomial ℤ) *
          (⊤ : SimpleGraph (Fin s)).reliabilityPoly *
          (⊤ : SimpleGraph (Fin (n - s))).reliabilityPoly *
          (Polynomial.X : Polynomial ℤ) ^ ((s - 1) * (n - s - 1)))
          = (Nat.choose (n - 2) (s - 1) : Polynomial ℤ) *
              (⊤ : SimpleGraph (Fin s)).reliabilityPoly *
              (⊤ : SimpleGraph (Fin (n - s))).reliabilityPoly *
              ((Polynomial.X : Polynomial ℤ) ^ (n - 1) *
                (Polynomial.X : Polynomial ℤ) ^ ((s - 1) * (n - s - 1))) := by ring
      _ = _ := by rw [← pow_add, hexp]
  rw [hmid]; ring

/-- Field division identity `S(Kₙ; u, v; q) / q^(n - 1) = aeval q (completeGraphSplitQuotPoly n)`
for `n ≥ 3`, `u ≠ v`, and `q ≠ 0`. -/
theorem splitReliability_completeGraph_div_eq {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} (huv : u ≠ v)
    {K : Type*} [Field K] {q : K} (hq : q ≠ 0) :
    (⊤ : SimpleGraph (Fin n)).splitReliability u v q / q ^ (n - 1) =
      Polynomial.aeval q (completeGraphSplitQuotPoly n) := by
  have hmul : q ^ (n - 1) * Polynomial.aeval q (completeGraphSplitQuotPoly n) =
      (⊤ : SimpleGraph (Fin n)).splitReliability u v q := by
    have hpoly := congrArg (Polynomial.aeval q) (mul_completeGraphSplitQuotPoly_eq hn huv)
    simpa [SimpleGraph.splitReliability_def, Graph.splitReliability_eq_aeval,
      SimpleGraph.splitReliabilityPoly_def] using hpoly
  rw [← hmul, mul_div_cancel_left₀ _ (pow_ne_zero (n - 1) hq)]

end CompleteGraphCombinatorics

section AsymptoticErrorSequences

/-- The first binomial error sequence `aₙ(ρ) = ∑_{s=1}^{n-1} C(n - 1, s - 1) ρ^{s(n - s)}`. -/
noncomputable def anbnSeqA (ρ : ℝ) (n : ℕ) : ℝ :=
  ∑ s ∈ Finset.Ico 1 n, (Nat.choose (n - 1) (s - 1) : ℝ) * ρ ^ (s * (n - s))

/-- Definitional unfolding of `anbnSeqA`. -/
theorem anbnSeqA_def (ρ : ℝ) (n : ℕ) :
    anbnSeqA ρ n =
      ∑ s ∈ Finset.Ico 1 n, (Nat.choose (n - 1) (s - 1) : ℝ) * ρ ^ (s * (n - s)) := by
  rw [anbnSeqA]

/-- The second binomial error sequence
`bₙ(ρ) = ∑_{s=2}^{n-2} C(n - 2, s - 1) ρ^{s(n - s) - (n - 1)}`. -/
noncomputable def anbnSeqB (ρ : ℝ) (n : ℕ) : ℝ :=
  ∑ s ∈ Finset.Ico 2 (n - 1), (Nat.choose (n - 2) (s - 1) : ℝ) * ρ ^ (s * (n - s) - (n - 1))

/-- Definitional unfolding of `anbnSeqB`. -/
theorem anbnSeqB_def (ρ : ℝ) (n : ℕ) :
    anbnSeqB ρ n =
      ∑ s ∈ Finset.Ico 2 (n - 1),
        (Nat.choose (n - 2) (s - 1) : ℝ) * ρ ^ (s * (n - s) - (n - 1)) := by
  rw [anbnSeqB]

/-- Nonnegativity of `anbnSeqA ρ n` for `0 ≤ ρ`. -/
theorem anbnSeqA_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) : 0 ≤ anbnSeqA ρ n := by
  rw [anbnSeqA_def]; exact Finset.sum_nonneg fun s _ ↦ by positivity

/-- Nonnegativity of `anbnSeqB ρ n` for `0 ≤ ρ`. -/
theorem anbnSeqB_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) : 0 ≤ anbnSeqB ρ n := by
  rw [anbnSeqB_def]; exact Finset.sum_nonneg fun s _ ↦ by positivity

private lemma anbnSeqB_add_two_eq (ρ : ℝ) (n : ℕ) :
    anbnSeqB ρ (n + 2) = ∑ s ∈ Finset.Ico 1 n, (Nat.choose n s : ℝ) * ρ ^ (s * (n - s)) := by
  rw [anbnSeqB_def, show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega]
  rw [← Finset.sum_Ico_add'
    (fun s ↦ (Nat.choose n (s - 1) : ℝ) * ρ ^ (s * (n + 2 - s) - (n + 1))) 1 n 1]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Ico] at hs
  have hexp : (s + 1) * (n + 2 - (s + 1)) - (n + 1) = s * (n - s) := by
    rw [show n + 2 - (s + 1) = n - s + 1 by omega]
    have hmul : (s + 1) * (n - s + 1) = s * (n - s) + s + (n - s) + 1 := by ring
    omega
  rw [show s + 1 - 1 = s by omega, hexp]

private lemma anbnSeqB_add_two_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    anbnSeqB ρ (n + 2) ≤ 2 * (Real.exp ((n : ℝ) * ρ ^ (n / 2)) - 1) := by
  rw [anbnSeqB_add_two_eq]; set k := n / 2
  have hsplit : Finset.Ico 1 n = Finset.Ico 1 (k + 1) ∪ Finset.Ico (k + 1) n := by
    ext s; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hupper :
      (∑ s ∈ Finset.Ico (k + 1) n, (Nat.choose n s : ℝ) * ρ ^ (s * (n - s))) ≤
        ∑ s ∈ Finset.Ico 1 (k + 1), (Nat.choose n s : ℝ) * ρ ^ (s * (n - s)) := by
    have hsymm :
        (∑ s ∈ Finset.Ico (k + 1) n, (Nat.choose n s : ℝ) * ρ ^ (s * (n - s))) =
          ∑ s ∈ Finset.Ico 1 (n - k), (Nat.choose n s : ℝ) * ρ ^ (s * (n - s)) := by
      refine Finset.sum_nbij' (fun s ↦ n - s) (fun s ↦ n - s)
        (fun s hs ↦ by rw [Finset.mem_Ico] at hs ⊢; omega)
        (fun s hs ↦ by rw [Finset.mem_Ico] at hs ⊢; omega)
        (fun s hs ↦ by rw [Finset.mem_Ico] at hs; omega)
        (fun s hs ↦ by rw [Finset.mem_Ico] at hs; omega)
        (fun s hs ↦ by
          rw [Finset.mem_Ico] at hs
          rw [Nat.choose_symm hs.2.le, show n - (n - s) = s by omega, mul_comm s (n - s)])
    rw [hsymm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
      (fun _ _ _ ↦ by positivity)
  have hdouble :
      (∑ s ∈ Finset.Ico 1 n, (Nat.choose n s : ℝ) * ρ ^ (s * (n - s))) ≤
        2 * ∑ s ∈ Finset.Ico 1 (k + 1), (Nat.choose n s : ℝ) * ρ ^ (s * (n - s)) := by
    rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (k + 1) n)]; linarith
  have hpow_le :
      (∑ s ∈ Finset.Ico 1 (k + 1), (Nat.choose n s : ℝ) * ρ ^ (s * (n - s))) ≤
        ∑ s ∈ Finset.Ico 1 (k + 1), (Nat.choose n s : ℝ) * (ρ ^ k) ^ s := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs; rw [← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le
      (by rw [mul_comm k s]; exact Nat.mul_le_mul_left s (by omega))) (by positivity)
  have htail :
      (∑ s ∈ Finset.Ico 1 (k + 1), (Nat.choose n s : ℝ) * (ρ ^ k) ^ s) ≤
        ∑ s ∈ Finset.Ico 1 (n + 1), (Nat.choose n s : ℝ) * (ρ ^ k) ^ s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
      (fun _ _ _ ↦ by positivity)
  have hbinom :
      (∑ s ∈ Finset.Ico 1 (n + 1), (Nat.choose n s : ℝ) * (ρ ^ k) ^ s) = (1 + ρ ^ k) ^ n - 1 := by
    have hadd := add_pow (ρ ^ k) (1 : ℝ) n; rw [add_comm (ρ ^ k) 1] at hadd
    simp only [one_pow, mul_one] at hadd
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)] at hadd
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      Nat.succ_eq_add_one] at hadd
    simp_rw [mul_comm ((ρ ^ k) ^ _) _] at hadd; linarith [hadd]
  have hexp : (1 + ρ ^ k) ^ n ≤ Real.exp ((n : ℝ) * ρ ^ k) := calc
    (1 + ρ ^ k) ^ n ≤ (Real.exp (ρ ^ k)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (ρ ^ k)) n
    _ = Real.exp ((n : ℝ) * ρ ^ k) := (Real.exp_nat_mul (ρ ^ k) n).symm
  linarith

private lemma anbnSeqA_succ_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {n : ℕ} (hn : 1 ≤ n) :
    anbnSeqA ρ (n + 1) ≤ ρ ^ n + anbnSeqB ρ (n + 2) := by
  rw [anbnSeqA_def, anbnSeqB_add_two_eq, Nat.add_sub_cancel]
  rw [← Finset.sum_Ico_add'
    (fun s ↦ (Nat.choose n (s - 1) : ℝ) * ρ ^ (s * (n + 1 - s))) 0 n 1]
  have hsplit : Finset.Ico 0 n = insert 0 (Finset.Ico 1 n) := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [zero_add, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.add_sub_cancel]
  have hle :
      (∑ s ∈ Finset.Ico 1 n, (Nat.choose n s : ℝ) * ρ ^ ((s + 1) * (n + 1 - (s + 1)))) ≤
        ∑ s ∈ Finset.Ico 1 n, (Nat.choose n s : ℝ) * ρ ^ (s * (n - s)) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs; rw [show n + 1 - (s + 1) = n - s by omega]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.mul_le_mul_right (n - s) (Nat.le_succ s)))
      (by positivity)
  linarith

/-- Convergence `bₙ(ρ) → 0` as `n → ∞` for `ρ ∈ [0, 1)`. -/
theorem tendsto_anbnSeqB {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (anbnSeqB ρ) atTop (nhds 0) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  have hdiv : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨2 * m, fun n hn ↦ by omega⟩
  have harg_lim :
      Tendsto (fun n : ℕ ↦ (2 * ((n / 2 : ℕ) : ℝ) + 1) * ρ ^ (n / 2)) atTop (nhds 0) := by
    have hcomb :
        (fun n : ℕ ↦ 2 * (((n / 2 : ℕ) : ℝ) * ρ ^ (n / 2)) + ρ ^ (n / 2)) =
          fun n : ℕ ↦ (2 * ((n / 2 : ℕ) : ℝ) + 1) * ρ ^ (n / 2) := by ext n; ring
    rw [← hcomb]
    simpa using (((tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1).comp hdiv).const_mul 2).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp hdiv)
  have harg : Tendsto (fun n : ℕ ↦ (n : ℝ) * ρ ^ (n / 2)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds harg_lim
      (fun n ↦ by positivity) (fun n ↦ ?_)
    have hn_le : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    gcongr
  have hexp_lim :
      Tendsto (fun n : ℕ ↦ 2 * (Real.exp ((n : ℝ) * ρ ^ (n / 2)) - 1)) atTop (nhds 0) := by
    have h0 : 2 * (Real.exp (0 : ℝ) - 1) = 0 := by simp
    rw [← h0]
    exact ((Real.continuous_exp.tendsto 0 |>.comp harg).sub tendsto_const_nhds).const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_lim
    (fun n ↦ anbnSeqB_nonneg hρ0 (n + 2)) (fun n ↦ anbnSeqB_add_two_le hρ0 hρ1 n)

/-- Convergence `aₙ(ρ) → 0` as `n → ∞` for `ρ ∈ [0, 1)`. -/
theorem tendsto_anbnSeqA {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (anbnSeqA ρ) atTop (nhds 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hsum : Tendsto (fun n : ℕ ↦ ρ ^ n + anbnSeqB ρ (n + 2)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).add
      ((tendsto_add_atTop_iff_nat 2).mpr (tendsto_anbnSeqB hρ0 hρ1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun n ↦ anbnSeqA_nonneg hρ0 (n + 1)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact anbnSeqA_succ_le hρ0 hρ1 hn

end AsymptoticErrorSequences

section CompleteGraphLimits

private lemma norm_completeGraph_reliability_sub_one_le_of_lt {ρ : ℝ} (M : ℝ) (hM0 : 0 ≤ M)
    {n : ℕ} (hn : 1 ≤ n) {q : ℂ} (hq : q ∈ Metric.closedBall (0 : ℂ) ρ)
    (hbound : ∀ s < n, ‖(⊤ : SimpleGraph (Fin s)).reliability q‖ ≤ M) :
    ‖(⊤ : SimpleGraph (Fin n)).reliability q - 1‖ ≤ M * anbnSeqA ρ n := by
  have hrec := reliability_completeGraph_rec hn q
  have hqnorm : ‖q‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
  have hsub : (⊤ : SimpleGraph (Fin n)).reliability q - 1 =
      -∑ s ∈ Finset.Ico 1 n,
        (Nat.choose (n - 1) (s - 1) : ℂ) *
          (⊤ : SimpleGraph (Fin s)).reliability q * q ^ (s * (n - s)) := by rw [hrec]; ring
  rw [hsub, norm_neg, anbnSeqA_def, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
  rw [Finset.mem_Ico] at hs
  have hsM := hbound s hs.2
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
  calc
    (Nat.choose (n - 1) (s - 1) : ℝ) *
        ‖(⊤ : SimpleGraph (Fin s)).reliability q‖ * ‖q‖ ^ (s * (n - s))
        ≤ (Nat.choose (n - 1) (s - 1) : ℝ) * M * ρ ^ (s * (n - s)) := by gcongr
    _ = M * ((Nat.choose (n - 1) (s - 1) : ℝ) * ρ ^ (s * (n - s))) := by ring

private lemma exists_bound_norm_completeGraph_reliability_closedBall {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ M : ℝ, 2 ≤ M ∧
      ∀ n : ℕ, ∀ q ∈ Metric.closedBall (0 : ℂ) ρ,
        ‖(⊤ : SimpleGraph (Fin n)).reliability q‖ ≤ M := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_anbnSeqA hρ0 hρ1).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hcomp := isCompact_closedBall (0 : ℂ) ρ
  have hne : (Metric.closedBall (0 : ℂ) ρ).Nonempty := Metric.nonempty_closedBall.mpr hρ0
  have hbound : ∀ k : ℕ, ∃ B : ℝ,
      ∀ q ∈ Metric.closedBall (0 : ℂ) ρ, ‖(⊤ : SimpleGraph (Fin k)).reliability q‖ ≤ B := by
    intro k
    have hcont : Continuous fun q : ℂ ↦ ‖(⊤ : SimpleGraph (Fin k)).reliability q‖ := by
      have hfn : (fun q : ℂ ↦ ‖(⊤ : SimpleGraph (Fin k)).reliability q‖) =
          fun q : ℂ ↦ ‖(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin k))).reliability q‖ :=
        funext fun q ↦ by rw [SimpleGraph.reliability_def]
      rw [hfn]; exact (Graph.continuous_reliability _).norm
    obtain ⟨q₀, _, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
    exact ⟨‖(⊤ : SimpleGraph (Fin k)).reliability q₀‖, fun _ hq ↦ hmax hq⟩
  choose B hB using hbound
  let M : ℝ := max 2 (∑ k ∈ Finset.range (N + 1), max (B k) 0)
  have hM2 : 2 ≤ M := le_max_left _ _; have hM0 : 0 ≤ M := by linarith
  refine ⟨M, hM2, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hq
    by_cases hnN : n ≤ N
    · exact (hB n q hq).trans ((le_max_left _ _).trans
        ((Finset.single_le_sum (fun _ _ ↦ le_max_right _ _)
          (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)))
    · have hdiff := norm_completeGraph_reliability_sub_one_le_of_lt M hM0 (by omega) hq
        fun s hs ↦ ih s hs q hq
      have hAn : anbnSeqA ρ n ≤ 1 / 2 := hN n (by omega)
      calc
        ‖(⊤ : SimpleGraph (Fin n)).reliability q‖
            = ‖1 + ((⊤ : SimpleGraph (Fin n)).reliability q - 1)‖ := by ring_nf
        _ ≤ ‖(1 : ℂ)‖ + ‖(⊤ : SimpleGraph (Fin n)).reliability q - 1‖ := norm_add_le _ _
        _ ≤ 1 + M * anbnSeqA ρ n := by simp only [norm_one, add_le_add_iff_left]; exact hdiff
        _ ≤ 1 + M * (1 / 2) := by gcongr
        _ ≤ M := by linarith

private lemma exists_closedBall_of_isCompact_ball {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ ρ : ℝ, ρ < 1 ∧ K ⊆ Metric.closedBall (0 : ℂ) ρ := by
  by_cases hKne : K.Nonempty
  · obtain ⟨q₀, hq₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    exact ⟨‖q₀‖, by simpa [Metric.mem_ball, dist_zero_right] using hKsub hq₀,
      fun q hq ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hmax hq⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
    exact ⟨0, one_pos, Set.empty_subset _⟩

/-- Uniform convergence `R(Kₙ; q) → 1` on any closed disk `Metric.closedBall (0 : ℂ) ρ` (`ρ < 1`).
-/
theorem tendstoUniformlyOn_completeGraph_reliability_closedBall {ρ : ℝ} (hρ : ρ < 1) :
    TendstoUniformlyOn (fun n q ↦ (⊤ : SimpleGraph (Fin n)).reliability q)
      (fun _ ↦ (1 : ℂ)) atTop (Metric.closedBall (0 : ℂ) ρ) := by
  set ρ' : ℝ := max ρ 0
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _; have hρ'1 : ρ' < 1 := max_lt hρ one_pos
  obtain ⟨M, hM2, hM⟩ := exists_bound_norm_completeGraph_reliability_closedBall hρ'0 hρ'1
  have hball : TendstoUniformlyOn (fun n q ↦ (⊤ : SimpleGraph (Fin n)).reliability q)
      (fun _ ↦ (1 : ℂ)) atTop (Metric.closedBall (0 : ℂ) ρ') := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun n ↦ M * anbnSeqA ρ' n) atTop (nhds 0) := by
      simpa using (tendsto_anbnSeqA hρ'0 hρ'1).const_mul M
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hε)] with n hn hAn q hq
    rw [dist_eq_norm, norm_sub_rev]
    exact (norm_completeGraph_reliability_sub_one_le_of_lt M (by linarith) hn hq
      fun s _ ↦ hM s q hq).trans_lt hAn
  exact hball.mono (Metric.closedBall_subset_closedBall (le_max_left _ _))

/-- Uniform convergence `R(Kₙ; q) → 1` on any compact subset `K ⊆ Metric.ball (0 : ℂ) 1`. -/
theorem tendstoUniformlyOn_completeGraph_reliability_compact {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n q ↦ (⊤ : SimpleGraph (Fin n)).reliability q)
      (fun _ ↦ (1 : ℂ)) atTop K := by
  obtain ⟨ρ, hρ, hsub⟩ := exists_closedBall_of_isCompact_ball hK hKsub
  exact (tendstoUniformlyOn_completeGraph_reliability_closedBall hρ).mono hsub

/-- Pointwise convergence `R(Kₙ; q) → 1` on `Metric.ball (0 : ℂ) 1`. -/
theorem tendsto_completeGraph_reliability {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    Tendsto (fun n ↦ (⊤ : SimpleGraph (Fin n)).reliability q) atTop (nhds 1) := by
  have hρ : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  exact (tendstoUniformlyOn_completeGraph_reliability_closedBall hρ).tendsto_at
    (by simp [Metric.mem_closedBall, dist_zero_right])

/-- Uniform convergence `completeGraphSplitQuotPoly n → 2` on `Metric.closedBall (0 : ℂ) ρ`
(`ρ < 1`). -/
theorem tendstoUniformlyOn_completeGraphSplitQuotPoly_closedBall {ρ : ℝ} (hρ : ρ < 1) :
    TendstoUniformlyOn (fun n q ↦ Polynomial.aeval q (completeGraphSplitQuotPoly n))
      (fun _ ↦ (2 : ℂ)) atTop (Metric.closedBall (0 : ℂ) ρ) := by
  set ρ' : ℝ := max ρ 0
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _; have hρ'1 : ρ' < 1 := max_lt hρ one_pos
  obtain ⟨M, hM2, hM⟩ := exists_bound_norm_completeGraph_reliability_closedBall hρ'0 hρ'1
  have hM0 : 0 ≤ M := by linarith
  have hball : TendstoUniformlyOn (fun n q ↦ Polynomial.aeval q (completeGraphSplitQuotPoly n))
      (fun _ ↦ (2 : ℂ)) atTop (Metric.closedBall (0 : ℂ) ρ') := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hA1 : Tendsto (fun n ↦ 2 * (M * anbnSeqA ρ' (n - 1))) atTop (nhds 0) := by
      simpa using (((tendsto_anbnSeqA hρ'0 hρ'1).comp
        (tendsto_sub_atTop_nat 1)).const_mul M).const_mul 2
    have hB2 : Tendsto (fun n ↦ M ^ 2 * anbnSeqB ρ' n) atTop (nhds 0) := by
      simpa using (tendsto_anbnSeqB hρ'0 hρ'1).const_mul (M ^ 2)
    have hlim : Tendsto (fun n ↦ 2 * (M * anbnSeqA ρ' (n - 1)) + M ^ 2 * anbnSeqB ρ' n)
        atTop (nhds 0) := by simpa using hA1.add hB2
    filter_upwards [eventually_ge_atTop 2, hlim.eventually (gt_mem_nhds hε)] with n hn hErr q hq
    rw [dist_eq_norm, norm_sub_rev, completeGraphSplitQuotPoly_aeval_eq]
    have hqnorm : ‖q‖ ≤ ρ' := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
    have hsub_eq :
        (2 * (⊤ : SimpleGraph (Fin (n - 1))).reliability q +
            ∑ s ∈ Finset.Ico 2 (n - 1),
              (Nat.choose (n - 2) (s - 1) : ℂ) * (⊤ : SimpleGraph (Fin s)).reliability q *
                (⊤ : SimpleGraph (Fin (n - s))).reliability q * q ^ ((s - 1) * (n - s - 1))) - 2 =
          2 * ((⊤ : SimpleGraph (Fin (n - 1))).reliability q - 1) +
            ∑ s ∈ Finset.Ico 2 (n - 1),
              (Nat.choose (n - 2) (s - 1) : ℂ) * (⊤ : SimpleGraph (Fin s)).reliability q *
                (⊤ : SimpleGraph (Fin (n - s))).reliability q *
                q ^ ((s - 1) * (n - s - 1)) := by ring
    rw [hsub_eq]
    have hfirst : ‖2 * ((⊤ : SimpleGraph (Fin (n - 1))).reliability q - 1)‖ ≤
        2 * (M * anbnSeqA ρ' (n - 1)) := by
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact mul_le_mul_of_nonneg_left (norm_completeGraph_reliability_sub_one_le_of_lt M hM0
        (by omega) hq fun s _ ↦ hM s q hq) (by norm_num)
    have hsecond :
        ‖∑ s ∈ Finset.Ico 2 (n - 1),
            (Nat.choose (n - 2) (s - 1) : ℂ) * (⊤ : SimpleGraph (Fin s)).reliability q *
              (⊤ : SimpleGraph (Fin (n - s))).reliability q *
              q ^ ((s - 1) * (n - s - 1))‖ ≤ M ^ 2 * anbnSeqB ρ' n := by
      rw [anbnSeqB_def, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
      rw [Finset.mem_Ico] at hs
      obtain ⟨a, ha⟩ : ∃ a, s = a + 1 := ⟨s - 1, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, n - s = b + 1 := ⟨n - s - 1, by omega⟩
      have hexp : (s - 1) * (n - s - 1) = s * (n - s) - (n - 1) := by
        rw [show s * (n - s) = (a + 1) * (b + 1) by rw [hb, ha],
          show n - 1 = a + b + 1 by omega, show s - 1 = a by omega, show n - s - 1 = b by omega]
        have hmul : (a + 1) * (b + 1) = a * b + (a + b + 1) := by ring
        omega
      have hs1 := hM s q hq; have hs2 := hM (n - s) q hq
      rw [hexp, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      calc
        (Nat.choose (n - 2) (s - 1) : ℝ) * ‖(⊤ : SimpleGraph (Fin s)).reliability q‖ *
            ‖(⊤ : SimpleGraph (Fin (n - s))).reliability q‖ * ‖q‖ ^ (s * (n - s) - (n - 1))
            ≤ (Nat.choose (n - 2) (s - 1) : ℝ) * M * M * ρ' ^ (s * (n - s) - (n - 1)) := by gcongr
        _ = M ^ 2 * ((Nat.choose (n - 2) (s - 1) : ℝ) * ρ' ^ (s * (n - s) - (n - 1))) := by ring
    exact ((norm_add_le _ _).trans (add_le_add hfirst hsecond)).trans_lt hErr
  exact hball.mono (Metric.closedBall_subset_closedBall (le_max_left _ _))

/-- Uniform convergence `completeGraphSplitQuotPoly n → 2` on any compact subset
`K ⊆ Metric.ball (0 : ℂ) 1`. -/
theorem tendstoUniformlyOn_completeGraphSplitQuotPoly_compact {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n q ↦ Polynomial.aeval q (completeGraphSplitQuotPoly n))
      (fun _ ↦ (2 : ℂ)) atTop K := by
  obtain ⟨ρ, hρ, hsub⟩ := exists_closedBall_of_isCompact_ball hK hKsub
  exact (tendstoUniformlyOn_completeGraphSplitQuotPoly_closedBall hρ).mono hsub

/-- Uniform convergence `S(K_{n+1}; uₙ, vₙ; q) / q^n → 2` on `Metric.closedBall (0 : ℂ) ρ \ {0}`
(`ρ < 1`). -/
theorem tendstoUniformlyOn_completeGraph_splitReliability_succ_div_closedBall {ρ : ℝ} (hρ : ρ < 1)
    (u v : ∀ n, Fin (n + 1)) (huv : ∀ᶠ n in atTop, u n ≠ v n) :
    TendstoUniformlyOn
      (fun n q ↦ (⊤ : SimpleGraph (Fin (n + 1))).splitReliability (u n) (v n) q / q ^ n)
      (fun _ ↦ (2 : ℂ)) atTop (Metric.closedBall (0 : ℂ) ρ \ {0}) := by
  have hquot :
      TendstoUniformlyOn (fun n q ↦ Polynomial.aeval q (completeGraphSplitQuotPoly (n + 1)))
        (fun _ ↦ (2 : ℂ)) atTop (Metric.closedBall (0 : ℂ) ρ \ {0}) := by
    have hbase := (tendstoUniformlyOn_completeGraphSplitQuotPoly_closedBall hρ).mono
      (Set.sdiff_subset : Metric.closedBall (0 : ℂ) ρ \ {0} ⊆ Metric.closedBall (0 : ℂ) ρ)
    rw [Metric.tendstoUniformlyOn_iff] at hbase ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hbase ε hε)
    exact eventually_atTop.mpr ⟨N, fun n hn q hq ↦ hN (n + 1) (by omega) q hq⟩
  refine hquot.congr ?_
  filter_upwards [eventually_ge_atTop 2, huv] with n hn huvn q hq
  have hq0 : q ≠ 0 := by simpa using hq.2
  simpa using (splitReliability_completeGraph_div_eq (by omega : 3 ≤ n + 1) huvn hq0).symm

/-- Uniform convergence `S(K_{n+1}; uₙ, vₙ; q) / q^n → 2` on any compact subset
`K ⊆ Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem tendstoUniformlyOn_completeGraph_splitReliability_succ_div_compact {K : Set ℂ}
    (hK : IsCompact K) (hKsub : K ⊆ Metric.ball (0 : ℂ) 1 \ {0})
    (u v : ∀ n, Fin (n + 1)) (huv : ∀ᶠ n in atTop, u n ≠ v n) :
    TendstoUniformlyOn
      (fun n q ↦ (⊤ : SimpleGraph (Fin (n + 1))).splitReliability (u n) (v n) q / q ^ n)
      (fun _ ↦ (2 : ℂ)) atTop K := by
  obtain ⟨ρ, hρ, hsub⟩ := exists_closedBall_of_isCompact_ball hK (hKsub.trans Set.sdiff_subset)
  exact (tendstoUniformlyOn_completeGraph_splitReliability_succ_div_closedBall hρ u v huv).mono
    fun q hq ↦ ⟨hsub hq, (hKsub hq).2⟩

/-- Pointwise convergence `S(K_{n+1}; uₙ, vₙ; q) / q^n → 2` on `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem tendsto_completeGraph_splitReliability_succ_div {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1)
    (hq0 : q ≠ 0) (u v : ∀ n, Fin (n + 1)) (huv : ∀ᶠ n in atTop, u n ≠ v n) :
    Tendsto (fun n ↦ (⊤ : SimpleGraph (Fin (n + 1))).splitReliability (u n) (v n) q / q ^ n)
      atTop (nhds 2) := by
  have hρ : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  exact (tendstoUniformlyOn_completeGraph_splitReliability_succ_div_closedBall
    hρ u v huv).tendsto_at ⟨by simp [Metric.mem_closedBall, dist_zero_right], hq0⟩

/-- Uniform convergence `S(Kₙ; uₙ, vₙ; q) / q^(n - 1) → 2` on `Metric.closedBall (0 : ℂ) ρ \ {0}`
(`ρ < 1`), for arbitrary terminal choices `u n hn ≠ v n hn` (`n ≥ 2`). -/
theorem tendstoUniformlyOn_completeGraph_splitReliability_div_closedBall {ρ : ℝ} (hρ : ρ < 1)
    (u v : (n : ℕ) → 2 ≤ n → Fin n) (huv : ∀ n (hn : 2 ≤ n), u n hn ≠ v n hn) :
    TendstoUniformlyOn
      (fun n q ↦
        if hn : 2 ≤ n then (⊤ : SimpleGraph (Fin n)).splitReliability (u n hn) (v n hn) q /
          q ^ (n - 1)
        else 0)
      (fun _ ↦ (2 : ℂ)) atTop (Metric.closedBall (0 : ℂ) ρ \ {0}) := by
  refine ((tendstoUniformlyOn_completeGraphSplitQuotPoly_closedBall hρ).mono Set.sdiff_subset).congr
    ?_
  filter_upwards [eventually_ge_atTop 3] with n hn q hq
  have hn2 : 2 ≤ n := by omega
  have hq0 : q ≠ 0 := by simpa using hq.2
  dsimp only; split_ifs
  exact (splitReliability_completeGraph_div_eq hn (huv n hn2) hq0).symm

/-- Uniform convergence `S(Kₙ; uₙ, vₙ; q) / q^(n - 1) → 2` on any compact subset
`K ⊆ Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem tendstoUniformlyOn_completeGraph_splitReliability_div_compact {K : Set ℂ}
    (hK : IsCompact K) (hKsub : K ⊆ Metric.ball (0 : ℂ) 1 \ {0})
    (u v : (n : ℕ) → 2 ≤ n → Fin n) (huv : ∀ n (hn : 2 ≤ n), u n hn ≠ v n hn) :
    TendstoUniformlyOn
      (fun n q ↦
        if hn : 2 ≤ n then (⊤ : SimpleGraph (Fin n)).splitReliability (u n hn) (v n hn) q /
          q ^ (n - 1)
        else 0)
      (fun _ ↦ (2 : ℂ)) atTop K := by
  obtain ⟨ρ, hρ, hsub⟩ := exists_closedBall_of_isCompact_ball hK (hKsub.trans Set.sdiff_subset)
  exact (tendstoUniformlyOn_completeGraph_splitReliability_div_closedBall hρ u v huv).mono
    fun q hq ↦ ⟨hsub hq, (hKsub hq).2⟩

end CompleteGraphLimits

section CompleteGraphRealRoots

private lemma completeGraph_connected {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact SimpleGraph.Connected.mk fun x y ↦
    if hxy : x = y then hxy ▸ SimpleGraph.Reachable.rfl else SimpleGraph.Adj.reachable hxy

private lemma completeGraph_neg_one_sign_exponent_odd {n : ℕ} (hn : 1 ≤ n)
    (hmod : n % 4 = 0 ∨ n % 4 = 3) :
    Odd ((⊤ : SimpleGraph (Fin n)).edgeFinset.card + 1 - Fintype.card (Fin n)) := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
  have hge3 : 3 ≤ n := by omega
  rcases hmod with h0 | h3
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
    have hk : 1 ≤ k := by omega
    have hdiv : 4 * k * (4 * k - 1) / 2 = 2 * (k * (4 * k - 1)) := by
      have : 4 * k * (4 * k - 1) = 2 * (2 * (k * (4 * k - 1))) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by positivity)]
    let A := k * (4 * k - 1)
    have hle : 2 * k ≤ A := by
      dsimp only [A]
      have : k * 2 ≤ k * (4 * k - 1) := Nat.mul_le_mul_left k (by omega)
      linarith
    rw [hdiv]; exact ⟨A - 2 * k, by omega⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    have hdiv : (4 * k + 3) * (4 * k + 3 - 1) / 2 = (4 * k + 3) * (2 * k + 1) := by
      have : (4 * k + 3) * (4 * k + 3 - 1) = 2 * ((4 * k + 3) * (2 * k + 1)) := by
        rw [show 4 * k + 3 - 1 = 2 * (2 * k + 1) by omega]; ring
      rw [this, Nat.mul_div_cancel_left _ (by positivity)]
    let A := 4 * k * k + 5 * k + 1
    have hmul : (4 * k + 3) * (2 * k + 1) = 2 * A + 1 := by dsimp only [A]; ring
    have hle : 2 * k + 1 ≤ A := by dsimp only [A]; nlinarith
    rw [hdiv, hmul]; exact ⟨A - (2 * k + 1), by omega⟩

/-- For every `q ∈ (-1, 0)` and every sufficiently large `n` satisfying `n ≡ 0` or `3 (mod 4)`,
`R(Kₙ; ·)` has a real root in `(-1, q)`. -/
theorem exists_completeGraph_real_root_Ioo_neg_one {q : ℝ} (hq : q ∈ Set.Ioo (-1 : ℝ) 0) :
    ∀ᶠ n in atTop, (n % 4 = 0 ∨ n % 4 = 3) →
      ∃ x ∈ Set.Ioo (-1 : ℝ) q, (⊤ : SimpleGraph (Fin n)).reliability x = 0 := by
  have hqball : (q : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨hq.1, hq.2.trans one_pos⟩
  have hlimC := tendsto_completeGraph_reliability hqball
  have hlimR : Tendsto (fun n ↦ (⊤ : SimpleGraph (Fin n)).reliability q) atTop (nhds 1) := by
    have hre : (fun n ↦ ((⊤ : SimpleGraph (Fin n)).reliability (q : ℂ)).re) =
        fun n ↦ (⊤ : SimpleGraph (Fin n)).reliability q := by
      ext n
      rw [SimpleGraph.reliability_def, Graph.reliability_ofReal, ← SimpleGraph.reliability_def,
        Complex.ofReal_re]
    rw [← hre]
    simpa only [Function.comp_def, Complex.one_re] using
      (Complex.continuous_re.tendsto 1).comp hlimC
  filter_upwards [eventually_ge_atTop 1, hlimR.eventually (lt_mem_nhds one_pos)] with n hn hpos
    hmod
  have hsign := (completeGraph_connected hn).reliability_neg_one_sign_card
  rw [(completeGraph_neg_one_sign_exponent_odd hn hmod).neg_one_pow] at hsign
  have hneg : (⊤ : SimpleGraph (Fin n)).reliability (-1 : ℝ) < 0 := by linarith
  have hcont : Continuous (fun x : ℝ ↦ (⊤ : SimpleGraph (Fin n)).reliability x) := by
    have hfn : (fun x : ℝ ↦ (⊤ : SimpleGraph (Fin n)).reliability x) =
        fun x : ℝ ↦ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).reliability x :=
      funext fun x ↦ by rw [SimpleGraph.reliability_def]
    rw [hfn]; exact Graph.continuous_reliability _
  exact intermediate_value_Ioo hq.1.le hcont.continuousOn ⟨hneg, hpos⟩

end CompleteGraphRealRoots

end Papers.arxiv_2604_07541

end
