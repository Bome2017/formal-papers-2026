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
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2609_19728.GraphContraction
public import Papers.arxiv_2609_19728.HeightFunctions

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Zero-Edge Forest Probabilities for Uniform Lazy Heights

This module formalizes Section 5.1 of Yinfeng Zhu, "Paths maximize the expected range of
graph-indexed random walks" (`arXiv:2609.19728`, `\label{lem:lazy-forest}`,
`\label{eq:lazy-edge}`, `\label{eq:lazy-forest}`):

For a finite connected simple graph `G` with adjacent vertices `u` and `v`, a locking-component
switching injection establishes log-concavity of the height-difference counts, yielding
`|lazyHeights G o| ≤ 3 * |{f ∈ lazyHeights G o | f u = f v}|`. Repeated single-edge contraction
along any forest `F ⊆ G.edgeFinset` yields
`|lazyHeights G o| ≤ 3 ^ F.card * |{f ∈ lazyHeights G o | F ⊆ zeroEdgeSet G f}|` and the
corresponding `(1 / 3) ^ F.card` lower bound for the pushforward distribution `lazyZeroSetPMF`.

## Main declarations

* `Papers.«arxiv-2609.19728».lazy_zero_edge_prob`: single-edge zero probability bound `1 / 3`.
* `Papers.«arxiv-2609.19728».pow_three_mul_card_lazy_forest_subset`: forest zero-edge counting
  bound `(lazyHeights G o).card ≤ 3 ^ F.card * |{F ⊆ zeroEdgeSet G f}|`.
* `Papers.«arxiv-2609.19728».lazyZeroSetPMF`,
  `Papers.«arxiv-2609.19728».lazyZeroSetPMF_support_subset`,
  `Papers.«arxiv-2609.19728».lazyZeroSetPMF_forest_bound`: pushforward probability mass function
  on full zero-edge sets and its `(1 / 3) ^ F.card` forest lower bound.

## Source correspondence

* `lnr_corollary.tex`, Section 5.1 (`\label{lem:lazy-forest}`,
  `\label{eq:lazy-edge}`, `\label{eq:lazy-forest}`).

-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_19728

open Finset SimpleGraph

section LazyForest

private lemma card_eq_of_subtype_equiv {α β : Type*} {s : Finset α} {t : Finset β}
    (e : {x : α // x ∈ s} ≃ {y : β // y ∈ t}) : s.card = t.card :=
  Finset.card_bij (fun x hx ↦ (e ⟨x, hx⟩).1) (fun x hx ↦ (e ⟨x, hx⟩).2)
    (fun _ _ _ _ h ↦ Subtype.ext_iff.mp (e.injective (Subtype.ext h)))
    (fun y hy ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2,
      Subtype.ext_iff.mp (e.apply_symm_apply ⟨y, hy⟩)⟩)

private lemma isLipschitzHeight_min {V : Type*} {G : SimpleGraph V} {f g : V → ℤ}
    (hf : isLipschitzHeight G f) (hg : isLipschitzHeight G g) :
    isLipschitzHeight G (fun x ↦ min (f x) (g x)) := fun x y hxy ↦ by
  obtain ⟨hf1, hf2⟩ := abs_le.mp (hf hxy); obtain ⟨hg1, hg2⟩ := abs_le.mp (hg hxy)
  rcases le_total (f x) (g x) with hx | hx <;> rcases le_total (f y) (g y) with hy | hy <;>
    simp only [min_eq_left, min_eq_right, hx, hy] <;> exact abs_le.mpr ⟨by omega, by omega⟩

private lemma isLipschitzHeight_max {V : Type*} {G : SimpleGraph V} {f g : V → ℤ}
    (hf : isLipschitzHeight G f) (hg : isLipschitzHeight G g) :
    isLipschitzHeight G (fun x ↦ max (f x) (g x)) := fun x y hxy ↦ by
  obtain ⟨hf1, hf2⟩ := abs_le.mp (hf hxy); obtain ⟨hg1, hg2⟩ := abs_le.mp (hg hxy)
  rcases le_total (f x) (g x) with hx | hx <;> rcases le_total (f y) (g y) with hy | hy <;>
    simp only [max_eq_left, max_eq_right, hx, hy] <;> exact abs_le.mpr ⟨by omega, by omega⟩

private def lockingGraph {V : Type*} (G : SimpleGraph V) (f g : V → ℤ) : SimpleGraph V where
  Adj x y :=
    G.Adj x y ∧ min (f x) (g x) < max (f x) (g x) ∧ min (f y) (g y) < max (f y) (g y) ∧
      ¬(|min (f x) (g x) - max (f y) (g y)| ≤ 1 ∧ |max (f x) (g x) - min (f y) (g y)| ≤ 1)
  symm := ⟨fun x y ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.symm, h3, h2, fun ⟨ha, hb⟩ ↦
    h4 ⟨by rwa [abs_sub_comm] at hb, by rwa [abs_sub_comm] at ha⟩⟩⟩
  loopless := ⟨fun x ⟨h1, _⟩ ↦ G.loopless.irrefl x h1⟩

private lemma lockingGraph_congr_minmax {V : Type*} (G : SimpleGraph V) {f₁ g₁ f₂ g₂ : V → ℤ}
    (hmin : ∀ x, min (f₁ x) (g₁ x) = min (f₂ x) (g₂ x))
    (hmax : ∀ x, max (f₁ x) (g₁ x) = max (f₂ x) (g₂ x)) :
    lockingGraph G f₁ g₁ = lockingGraph G f₂ g₂ := by
  ext x y; simp only [lockingGraph, hmin, hmax]

private lemma lockingGraph_lt_iff_of_adj {V : Type*} {G : SimpleGraph V} {f g : V → ℤ}
    (hf : isLipschitzHeight G f) (hg : isLipschitzHeight G g)
    {x y : V} (hadj : (lockingGraph G f g).Adj x y) :
    f x < g x ↔ f y < g y := by
  rcases hadj with ⟨hxy, hx, hy, hlock⟩
  have hfx := hf hxy; have hgx := hg hxy
  by_contra hiff
  rcases (by omega : (f x < g x ∧ g y < f y) ∨ (g x < f x ∧ f y < g y)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · apply hlock
    rw [min_eq_left h1.le, max_eq_right h1.le, min_eq_right h2.le, max_eq_left h2.le]
    exact ⟨hfx, hgx⟩
  · apply hlock
    rw [min_eq_right h1.le, max_eq_left h1.le, min_eq_left h2.le, max_eq_right h2.le]
    exact ⟨hgx, hfx⟩

private lemma lockingGraph_lt_iff_of_reachable {V : Type*} {G : SimpleGraph V} {f g : V → ℤ}
    (hf : isLipschitzHeight G f) (hg : isLipschitzHeight G g)
    {x y : V} (hreach : (lockingGraph G f g).Reachable x y) :
    f x < g x ↔ f y < g y := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | @cons a b c hab q ih => exact (lockingGraph_lt_iff_of_adj hf hg hab).trans ih

private lemma switch_boundary_abs {V : Type*} {G : SimpleGraph V} {f g : V → ℤ}
    (hf : isLipschitzHeight G f) (hg : isLipschitzHeight G g)
    {x y : V} (hxy : G.Adj x y) (hnadj : ¬(lockingGraph G f g).Adj x y) :
    |g x - f y| ≤ 1 := by
  have hmin := abs_le.mp (isLipschitzHeight_min hf hg hxy)
  have hmax := abs_le.mp (isLipschitzHeight_max hf hg hxy)
  have hfx := abs_le.mp (hf hxy); have hgx := abs_le.mp (hg hxy)
  by_cases h1 : min (f x) (g x) < max (f x) (g x)
  · by_cases h2 : min (f y) (g y) < max (f y) (g y)
    · have hlock : |min (f x) (g x) - max (f y) (g y)| ≤ 1 ∧
          |max (f x) (g x) - min (f y) (g y)| ≤ 1 := by
        by_contra hnot; exact hnadj ⟨hxy, h1, h2, hnot⟩
      obtain ⟨ha, hb⟩ := abs_le.mp hlock.1; obtain ⟨hc, hd⟩ := abs_le.mp hlock.2
      simp only [min_def, max_def] at ha hb hc hd hmin hmax
      split_ifs at ha hb hc hd hmin hmax <;> exact abs_le.mpr ⟨by omega, by omega⟩
    · have heq : f y = g y := by omega
      rw [heq]; exact hg hxy
  · have heq : f x = g x := by omega
    rw [← heq]; exact hf hxy

private lemma isLipschitzHeight_switch_left {V : Type*} {G : SimpleGraph V} {f g : V → ℤ}
    [DecidableRel (lockingGraph G f g).Reachable]
    (hf : isLipschitzHeight G f) (hg : isLipschitzHeight G g) (v : V) :
    isLipschitzHeight G (fun x ↦ if (lockingGraph G f g).Reachable v x then g x else f x) := by
  intro x y hxy
  dsimp only
  by_cases hx : (lockingGraph G f g).Reachable v x <;>
    by_cases hy : (lockingGraph G f g).Reachable v y
  · rw [ite_eq_left hx, ite_eq_left hy]; exact hg hxy
  · rw [ite_eq_left hx, ite_eq_right hy]
    exact switch_boundary_abs hf hg hxy (fun hadj ↦ hy (hx.trans hadj.reachable))
  · rw [ite_eq_right hx, ite_eq_left hy]
    have hcomm : lockingGraph G f g = lockingGraph G g f :=
      lockingGraph_congr_minmax G (fun z ↦ min_comm _ _) (fun z ↦ max_comm _ _)
    exact switch_boundary_abs hg hf hxy
      (fun hadj ↦ hx (hy.trans (hcomm ▸ hadj).symm.reachable))
  · rw [ite_eq_right hx, ite_eq_right hy]; exact hf hxy

private lemma isLipschitzHeight_switch_right {V : Type*} {G : SimpleGraph V} {f g : V → ℤ}
    [DecidableRel (lockingGraph G f g).Reachable]
    (hf : isLipschitzHeight G f) (hg : isLipschitzHeight G g) (v : V) :
    isLipschitzHeight G (fun x ↦ if (lockingGraph G f g).Reachable v x then f x else g x) := by
  classical
  have hcomm : lockingGraph G f g = lockingGraph G g f :=
    lockingGraph_congr_minmax G (fun x ↦ min_comm _ _) (fun x ↦ max_comm _ _)
  have hleft := isLipschitzHeight_switch_left hg hf v
  intro x y hxy
  dsimp only
  have h1 : ∀ z, (if (lockingGraph G f g).Reachable v z then f z else g z) =
      (if (lockingGraph G g f).Reachable v z then f z else g z) := fun z ↦ by
    simp only [hcomm]
  rw [h1 x, h1 y]
  exact hleft hxy

private noncomputable def unitShiftHeightFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) (k : ℤ) : Finset (V → ℤ) := by
  classical
  exact (Fintype.piFinset (fun _ : V ↦
    Finset.Icc (-(Fintype.card V + 1 : ℤ)) (Fintype.card V + 1))).filter
    (fun g ↦ isLipschitzHeight G g ∧ g u = 1 ∧ g v = k)

private lemma mem_unitShiftHeightFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {u v : V} {k : ℤ} {g : V → ℤ} :
    g ∈ unitShiftHeightFinset G u v k ↔ isLipschitzHeight G g ∧ g u = 1 ∧ g v = k := by
  classical
  rw [unitShiftHeightFinset, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun ⟨hg, hgu, hgv⟩ ↦ ⟨fun x ↦ Finset.mem_Icc.mpr ?_, hg, hgu, hgv⟩⟩
  have hbound := abs_le.mp (abs_le_card_of_isLazyHeight hG
    ((isLazyHeight_iff G u _).mpr ⟨by simp [hgu], isLipschitzHeight_sub_const hg 1⟩) x)
  exact ⟨by omega, by omega⟩

private lemma card_unitShiftHeightFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (u v : V) (k : ℤ) :
    (unitShiftHeightFinset G u v k).card =
      ((lazyHeights G u).filter (fun f ↦ f v = k - 1)).card := by
  classical
  refine card_eq_of_subtype_equiv
    { toFun := fun g ↦ ⟨fun x ↦ g.1 x - 1, Finset.mem_filter.mpr
        ⟨(mem_lazyHeights_iff hG).mpr
          ⟨by simp [((mem_unitShiftHeightFinset_iff hG).mp g.2).2.1],
           isLipschitzHeight_sub_const ((mem_unitShiftHeightFinset_iff hG).mp g.2).1 1⟩,
         by simp [((mem_unitShiftHeightFinset_iff hG).mp g.2).2.2]⟩⟩
      invFun := fun f ↦ ⟨fun x ↦ f.1 x + 1, (mem_unitShiftHeightFinset_iff hG).mpr
        ⟨by simpa [sub_neg_eq_add] using
           isLipschitzHeight_sub_const ((mem_lazyHeights_iff hG).mp
             (Finset.mem_filter.mp f.2).1).isLipschitzHeight (-1),
         by simp [((mem_lazyHeights_iff hG).mp (Finset.mem_filter.mp f.2).1).1],
         by simp [(Finset.mem_filter.mp f.2).2]⟩⟩
      left_inv := fun g ↦ Subtype.ext (by ext x; simp)
      right_inv := fun f ↦ Subtype.ext (by ext x; simp) }

private lemma lazyHeights_logConcave {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (u v : V) (j : ℤ) :
    ((lazyHeights G u).filter (fun f ↦ f v = j + 1)).card *
        ((lazyHeights G u).filter (fun f ↦ f v = j - 1)).card ≤
      ((lazyHeights G u).filter (fun f ↦ f v = j)).card *
        ((lazyHeights G u).filter (fun f ↦ f v = j)).card := by
  classical
  have h1 := card_unitShiftHeightFinset_eq hG u v (j + 1)
  rw [add_sub_cancel_right] at h1
  rw [← card_unitShiftHeightFinset_eq hG u v j]
  conv_rhs => arg 2; rw [← h1]
  rw [← Finset.card_product, ← Finset.card_product]
  let switch : (V → ℤ) × (V → ℤ) → (V → ℤ) × (V → ℤ) := fun p ↦
    (fun x ↦ if (lockingGraph G p.1 p.2).Reachable v x then p.2 x else p.1 x,
     fun x ↦ if (lockingGraph G p.1 p.2).Reachable v x then p.1 x else p.2 x)
  have hswitch_graph : ∀ p : (V → ℤ) × (V → ℤ),
      lockingGraph G (switch p).1 (switch p).2 = lockingGraph G p.1 p.2 := fun ⟨f, g⟩ ↦
    lockingGraph_congr_minmax G
      (fun x ↦ by by_cases hx : (lockingGraph G f g).Reachable v x <;> simp [switch, hx, min_comm])
      (fun x ↦ by by_cases hx : (lockingGraph G f g).Reachable v x <;> simp [switch, hx, max_comm])
  have hswitch_invol : ∀ p : (V → ℤ) × (V → ℤ), switch (switch p) = p := fun p ↦ by
    ext x <;> dsimp only [switch] <;> rw [hswitch_graph p] <;>
      by_cases hx : (lockingGraph G p.1 p.2).Reachable v x <;> simp [hx]
  refine Finset.card_le_card_of_injOn switch ?_
    (fun p₁ _ p₂ _ h ↦ by simpa [hswitch_invol] using congrArg switch h)
  rintro ⟨f, g⟩ hp
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp ⊢
  obtain ⟨hfS, hgS⟩ := hp
  rw [Finset.mem_filter, mem_lazyHeights_iff hG] at hfS
  rw [mem_unitShiftHeightFinset_iff hG] at hgS
  obtain ⟨⟨hfu, hf_lip⟩, hfv⟩ := hfS
  obtain ⟨hg_lip, hgu, hgv⟩ := hgS
  have hnreach : ¬(lockingGraph G f g).Reachable v u := fun hreach ↦ by
    have hiff := lockingGraph_lt_iff_of_reachable hf_lip hg_lip hreach; omega
  dsimp only [switch]
  refine ⟨(Finset.mem_filter (s := lazyHeights G u)).mpr ⟨(mem_lazyHeights_iff hG).mpr ?_, ?_⟩,
    (mem_unitShiftHeightFinset_iff hG).mpr ⟨?_, ?_, ?_⟩⟩
  · exact ⟨by dsimp only; rw [ite_eq_right hnreach, hfu],
      isLipschitzHeight_switch_left hf_lip hg_lip v⟩
  · dsimp only; rw [ite_eq_left SimpleGraph.Reachable.rfl, hgv]
  · exact isLipschitzHeight_switch_right hf_lip hg_lip v
  · rw [ite_eq_right hnreach, hgu]
  · rw [ite_eq_left SimpleGraph.Reachable.rfl, hfv]

private lemma card_lazyHeights_filter_neg_one_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    ((lazyHeights G u).filter (fun f ↦ f v = -1)).card =
      ((lazyHeights G u).filter (fun f ↦ f v = 1)).card := by
  classical
  refine card_eq_of_subtype_equiv
    { toFun := fun f ↦ ⟨-f.1, Finset.mem_filter.mpr
        ⟨(mem_lazyHeights_iff hG).mpr
          ((mem_lazyHeights_iff hG).mp (Finset.mem_filter.mp f.2).1).neg,
         by simp [(Finset.mem_filter.mp f.2).2]⟩⟩
      invFun := fun f ↦ ⟨-f.1, Finset.mem_filter.mpr
        ⟨(mem_lazyHeights_iff hG).mpr
          ((mem_lazyHeights_iff hG).mp (Finset.mem_filter.mp f.2).1).neg,
         by simp [(Finset.mem_filter.mp f.2).2]⟩⟩
      left_inv := fun f ↦ Subtype.ext (neg_neg f.1)
      right_inv := fun f ↦ Subtype.ext (neg_neg f.1) }

/-- Single-edge zero probability bound: for a finite connected simple graph `G` with adjacent
vertices `u` and `v`, at least one third of rooted lazy height functions take equal values at
`u` and `v`. -/
theorem lazy_zero_edge_prob {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {u v : V} (huv : G.Adj u v) (o : V) :
    (lazyHeights G o).card ≤ 3 * ((lazyHeights G o).filter (fun f ↦ f u = f v)).card := by
  classical
  let r := rerootLazyEquiv hG o u
  have hcard_all : (lazyHeights G o).card = (lazyHeights G u).card := card_eq_of_subtype_equiv r
  have hcard_eq : ((lazyHeights G o).filter (fun f ↦ f u = f v)).card =
      ((lazyHeights G u).filter (fun f ↦ f v = 0)).card :=
    card_eq_of_subtype_equiv
      { toFun := fun f ↦ ⟨(r ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).1,
          Finset.mem_filter.mpr ⟨(r ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).2, by
            simp [r, (Finset.mem_filter.mp f.2).2]⟩⟩
        invFun := fun f' ↦ ⟨(r.symm ⟨f'.1, (Finset.mem_filter.mp f'.2).1⟩).1,
          Finset.mem_filter.mpr ⟨(r.symm ⟨f'.1, (Finset.mem_filter.mp f'.2).1⟩).2, by
            have hu0 : f'.1 u = 0 :=
              ((mem_lazyHeights_iff hG).mp (Finset.mem_filter.mp f'.2).1).1
            simp [r, hu0, (Finset.mem_filter.mp f'.2).2]⟩⟩
        left_inv := fun _ ↦ Subtype.ext (by ext x; simp [r])
        right_inv := fun _ ↦ Subtype.ext (by ext x; simp [r]) }
  rw [hcard_all, hcard_eq]
  let c : ℤ → ℕ := fun k ↦ ((lazyHeights G u).filter (fun f ↦ f v = k)).card
  have hlc := lazyHeights_logConcave hG u v 0
  rw [zero_add, zero_sub] at hlc
  have hsym : c (-1) = c 1 := card_lazyHeights_filter_neg_one_eq_one hG u v
  change c 1 * c (-1) ≤ c 0 * c 0 at hlc
  rw [hsym] at hlc
  have hc1_le : c 1 ≤ c 0 := by nlinarith
  have hpart : (lazyHeights G u).card = c (-1) + c 0 + c 1 := by
    have h1 : lazyHeights G u = ((lazyHeights G u).filter (fun f ↦ f v = -1)) ∪
        (((lazyHeights G u).filter (fun f ↦ f v = 0)) ∪
         ((lazyHeights G u).filter (fun f ↦ f v = 1))) := by
      ext f; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hf
        have hfl := (mem_lazyHeights_iff hG).mp hf
        have hdiff := abs_le.mp (hfl.2 huv)
        have hfu : f u = 0 := hfl.1
        rcases (by omega : f v = -1 ∨ f v = 0 ∨ f v = 1) with h | h | h
        · exact Or.inl ⟨hf, h⟩
        · exact Or.inr (Or.inl ⟨hf, h⟩)
        · exact Or.inr (Or.inr ⟨hf, h⟩)
      · rintro (⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
    have hd1 : Disjoint ((lazyHeights G u).filter (fun f ↦ f v = -1))
        (((lazyHeights G u).filter (fun f ↦ f v = 0)) ∪
         ((lazyHeights G u).filter (fun f ↦ f v = 1))) := by
      rw [Finset.disjoint_left]; intro f hf1 hf2
      simp only [Finset.mem_union, Finset.mem_filter] at hf1 hf2
      rcases hf2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hd2 : Disjoint ((lazyHeights G u).filter (fun f ↦ f v = 0))
        ((lazyHeights G u).filter (fun f ↦ f v = 1)) := by
      rw [Finset.disjoint_left]; intro f hf1 hf2
      simp only [Finset.mem_filter] at hf1 hf2; omega
    rw [h1, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]; ring
  change (lazyHeights G u).card ≤ 3 * c 0
  omega

@[simp]
private lemma zeroEdgeSet_sub_const {V : Type*} [Fintype V]
    (G : SimpleGraph V) (f : V → ℤ) (a : ℤ) :
    zeroEdgeSet G (fun x ↦ f x - a) = zeroEdgeSet G f := by
  ext e; induction e using Sym2.inductionOn with | _ x y =>
  simp only [mk_mem_zeroEdgeSet_iff, sub_left_inj]

private noncomputable def contractLazyEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    {f : V → ℤ // f ∈ lazyHeights G u ∧ f u = f v} ≃
      {f' : Quot (contractEdgeSetoid u v) → ℤ //
        f' ∈ lazyHeights (contractEdgeGraph G u v) (Quot.mk (contractEdgeSetoid u v) u)} := by
  let q := Quot.mk (contractEdgeSetoid u v)
  let G' := contractEdgeGraph G u v
  have hG' : G'.Connected := contractEdgeGraph_connected hG u v
  refine
    { toFun := fun f ↦ ⟨Quot.lift f.1 (fun x y (hxy : x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) ↦
        by rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [f.2.2]), ?_⟩
      invFun := fun f' ↦ ⟨fun x ↦ f'.1 (q x), ?_⟩
      left_inv := fun f ↦ by ext x; rfl
      right_inv := fun f' ↦ by ext z; induction z using Quot.ind with | _ x => rfl }
  · have hf := (mem_lazyHeights_iff hG).mp f.2.1
    rw [mem_lazyHeights_iff hG']
    refine ⟨hf.1, fun a b hab ↦ ?_⟩
    obtain ⟨_, x, y, rfl, rfl, hxy⟩ := (contractEdgeGraph_adj G u v a b).mp hab
    exact hf.2 hxy
  · have hf' := (mem_lazyHeights_iff hG').mp f'.2
    refine ⟨(mem_lazyHeights_iff hG).mpr ⟨hf'.1, fun x y hxy ↦ ?_⟩, ?_⟩
    · by_cases hq : q x = q y
      · simp [hq]
      · exact hf'.2 ((contractEdgeGraph_adj G u v (q x) (q y)).mpr ⟨hq, x, y, rfl, rfl, hxy⟩)
    · exact congrArg f'.1 (quot_mk_contractEdgeSetoid_self u v)

/-- Forest zero-edge counting bound formulated via `G.edgeSet`. -/
theorem pow_three_mul_card_lazy_forest_subset_of_subset_edgeSet {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) (o : V)
    {F : Finset (Sym2 V)} (hFG : (F : Set (Sym2 V)) ⊆ G.edgeSet)
    (hF : (edgeSubgraph F).IsAcyclic) :
    (lazyHeights G o).card ≤
      3 ^ F.card * ((lazyHeights G o).filter (fun f ↦ F ⊆ zeroEdgeSet G f)).card := by
  classical
  suffices h : ∀ (k : ℕ) {V : Type _} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (hG : G.Connected) (o : V) (F : Finset (Sym2 V)),
      F.card = k → (F : Set (Sym2 V)) ⊆ G.edgeSet → (edgeSubgraph F).IsAcyclic →
      (lazyHeights G o).card ≤
        3 ^ k * ((lazyHeights G o).filter (fun f ↦ F ⊆ zeroEdgeSet G f)).card from
    h F.card G hG o F rfl hFG hF
  intro k; induction k with
  | zero => intro V _ _ G hG o F hk _ _; rw [Finset.card_eq_zero.mp hk]; simp
  | succ m ih =>
    intro V _ _ G hG o F hk hFG hF
    obtain ⟨e, heF⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    induction e using Sym2.inductionOn with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp (hFG heF)
    let r := rerootLazyEquiv hG o u
    have hcard_reroot : (lazyHeights G o).card = (lazyHeights G u).card :=
      card_eq_of_subtype_equiv r
    have hfilt_reroot : ((lazyHeights G o).filter (fun f ↦ F ⊆ zeroEdgeSet G f)).card =
        ((lazyHeights G u).filter (fun f ↦ F ⊆ zeroEdgeSet G f)).card :=
      card_eq_of_subtype_equiv
        { toFun := fun f ↦ ⟨(r ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).1,
            Finset.mem_filter.mpr ⟨(r ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).2, by
              change F ⊆ zeroEdgeSet G (fun x ↦ f.1 x - f.1 u)
              rw [zeroEdgeSet_sub_const]
              exact (Finset.mem_filter.mp f.2).2⟩⟩
          invFun := fun f' ↦ ⟨(r.symm ⟨f'.1, (Finset.mem_filter.mp f'.2).1⟩).1,
            Finset.mem_filter.mpr ⟨(r.symm ⟨f'.1, (Finset.mem_filter.mp f'.2).1⟩).2, by
              change F ⊆ zeroEdgeSet G (fun x ↦ f'.1 x - f'.1 o)
              rw [zeroEdgeSet_sub_const]
              exact (Finset.mem_filter.mp f'.2).2⟩⟩
          left_inv := fun _ ↦ Subtype.ext (by ext x; simp [r])
          right_inv := fun _ ↦ Subtype.ext (by ext x; simp [r]) }
    rw [hcard_reroot, hfilt_reroot]
    have hedge := lazy_zero_edge_prob hG huv u
    let q : V → Quot (contractEdgeSetoid u v) := Quot.mk (contractEdgeSetoid u v)
    let G' := contractEdgeGraph G u v
    have hG' : G'.Connected := contractEdgeGraph_connected hG u v
    let cs := contractLazyEquiv hG u v
    have hcard_cs : ((lazyHeights G u).filter (fun f ↦ f u = f v)).card =
        (lazyHeights G' (q u)).card :=
      card_eq_of_subtype_equiv
        { toFun := fun f ↦ cs ⟨f.1, Finset.mem_filter.mp f.2⟩
          invFun := fun f' ↦ ⟨(cs.symm f').1, Finset.mem_filter.mpr (cs.symm f').2⟩
          left_inv := fun _ ↦ Subtype.ext (by ext x; rfl)
          right_inv := fun _ ↦ Subtype.ext (by
            ext z; induction z using Quot.ind with | _ x => rfl) }
    obtain ⟨hcardF', hacycF'⟩ := contractEdge_isAcyclic_map
      (fun e' he' ↦ G.not_isDiag_of_mem_edgeSet (hFG he')) hF heF huv.ne
    let F' := (F.erase s(u, v)).image (Sym2.map q)
    have hF'G' : (F' : Set (Sym2 (Quot (contractEdgeSetoid u v)))) ⊆ G'.edgeSet := by
      intro e' he'
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he')
      rw [Finset.mem_erase] at he₀
      induction e₀ using Sym2.inductionOn with | _ a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp (hFG he₀.2)
      have hne_q : q a ≠ q b := fun hq ↦ by
        rcases (quot_mk_contractEdgeSetoid_eq_iff u v a b).mp hq with
          rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab.ne rfl
        · exact he₀.1 rfl
        · exact he₀.1 Sym2.eq_swap
      exact G'.mem_edgeSet.mpr ((contractEdgeGraph_adj G u v (q a) (q b)).mpr
        ⟨hne_q, a, b, rfl, rfl, hab⟩)
    have ih_res := ih G' hG' (q u) F' (by change F'.card = F.card - 1 at hcardF'; omega)
      hF'G' hacycF'
    have hfilt_le : ((lazyHeights G' (q u)).filter (fun f' ↦ F' ⊆ zeroEdgeSet G' f')).card ≤
        ((lazyHeights G u).filter (fun f ↦ F ⊆ zeroEdgeSet G f)).card := by
      refine Finset.card_le_card_of_injOn (fun f' x ↦ f' (q x)) (fun f' hf' ↦ ?_)
        (fun _ _ _ _ h ↦ by ext z; induction z using Quot.ind with | _ x => exact congrFun h x)
      obtain ⟨hf'1, hf'2⟩ := Finset.mem_filter.mp hf'
      refine Finset.mem_filter.mpr ⟨(cs.symm ⟨f', hf'1⟩).2.1, fun e₀ he₀ ↦ ?_⟩
      induction e₀ using Sym2.inductionOn with | _ a b =>
      rw [mk_mem_zeroEdgeSet_iff]
      refine ⟨G.mem_edgeSet.mp (hFG he₀), ?_⟩
      by_cases heq_uv : s(a, b) = s(u, v)
      · rw [Sym2.eq_iff] at heq_uv
        have hf_uv := (cs.symm ⟨f', hf'1⟩).2.2
        rcases heq_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hf_uv; exact hf_uv.symm]
      · have hmem' : s(q a, q b) ∈ F' :=
          Finset.mem_image.mpr ⟨s(a, b), Finset.mem_erase.mpr ⟨heq_uv, he₀⟩, Sym2.map_mk q a b⟩
        exact ((mk_mem_zeroEdgeSet_iff).mp (hf'2 hmem')).2
    have hstep : (lazyHeights G u).card ≤ 3 ^ (m + 1) *
        ((lazyHeights G' (q u)).filter (fun f' ↦ F' ⊆ zeroEdgeSet G' f')).card := by
      rw [pow_succ', mul_assoc]; exact hedge.trans (hcard_cs ▸ Nat.mul_le_mul_left 3 ih_res)
    exact hstep.trans (Nat.mul_le_mul_left _ hfilt_le)

/-- Forest zero-edge probability bound: for any forest `F ⊆ G.edgeFinset` on a finite connected
simple graph `G` and any root `o : V`, `(lazyHeights G o).card` is bounded above by
`3 ^ F.card * ((lazyHeights G o).filter (fun f ↦ F ⊆ zeroEdgeSet G f)).card`. -/
theorem pow_three_mul_card_lazy_forest_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    {F : Finset (Sym2 V)} (hFG : F ⊆ G.edgeFinset) (hF : (edgeSubgraph F).IsAcyclic) (o : V) :
    (lazyHeights G o).card ≤
      3 ^ F.card * ((lazyHeights G o).filter (fun f ↦ F ⊆ zeroEdgeSet G f)).card :=
  pow_three_mul_card_lazy_forest_subset_of_subset_edgeSet hG o
    (by simpa [← Finset.coe_subset] using hFG) hF

/-- The pushforward probability mass function of `lazyHeightPMF hG o` under `zeroEdgeSet G`. -/
noncomputable def lazyZeroSetPMF {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (o : V) : PMF (Finset (Sym2 V)) :=
  (lazyHeightPMF hG o).map (zeroEdgeSet G)

/-- Definitional characterization of `lazyZeroSetPMF`. -/
theorem lazyZeroSetPMF_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (o : V) :
    lazyZeroSetPMF hG o = (lazyHeightPMF hG o).map (zeroEdgeSet G) := rfl

/-- Pointwise evaluation of `lazyZeroSetPMF` in `ℝ≥0∞`. -/
theorem lazyZeroSetPMF_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (o : V) (A : Finset (Sym2 V)) :
    lazyZeroSetPMF hG o A =
      (((lazyHeights G o).filter (fun g ↦ zeroEdgeSet G g = A)).card : ℝ≥0∞) *
        ((lazyHeights G o).card : ℝ≥0∞)⁻¹ := by
  have htsum : lazyZeroSetPMF hG o A =
      ∑ g ∈ lazyHeights G o,
        if A = zeroEdgeSet G g then ((lazyHeights G o).card : ℝ≥0∞)⁻¹ else 0 := by
    rw [lazyZeroSetPMF_def, PMF.map_apply, tsum_eq_sum (s := lazyHeights G o)]
    · refine Finset.sum_congr rfl fun g hg ↦ ?_
      by_cases h : A = zeroEdgeSet G g
      · rw [ite_eq_left h, ite_eq_left h, lazyHeightPMF_apply, ite_eq_left hg]
      · rw [ite_eq_right h, ite_eq_right h]
    · intro g hg
      by_cases h : A = zeroEdgeSet G g
      · rw [ite_eq_left h, lazyHeightPMF_apply, ite_eq_right hg]
      · rw [ite_eq_right h]
  have hfilter : (∑ g ∈ lazyHeights G o,
        if A = zeroEdgeSet G g then ((lazyHeights G o).card : ℝ≥0∞)⁻¹ else 0) =
      ∑ _g ∈ (lazyHeights G o).filter (fun g ↦ zeroEdgeSet G g = A),
        ((lazyHeights G o).card : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun g _ ↦ by simp [eq_comm]
  exact htsum.trans (hfilter.trans (by rw [Finset.sum_const, nsmul_eq_mul]))

/-- Real-valued pointwise probability mass of `lazyZeroSetPMF`. -/
theorem lazyZeroSetPMF_toReal_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (o : V) (A : Finset (Sym2 V)) :
    (lazyZeroSetPMF hG o A).toReal =
      ((lazyHeights G o).card : ℝ)⁻¹ *
        (((lazyHeights G o).filter (fun g ↦ zeroEdgeSet G g = A)).card : ℝ) := by
  rw [lazyZeroSetPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, mul_comm]

/-- The support of `lazyZeroSetPMF hG o` is contained in `G.edgeFinset`. -/
theorem lazyZeroSetPMF_support_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected) (o : V) :
    ∀ A ∈ (lazyZeroSetPMF hG o).support, A ⊆ G.edgeFinset := by
  intro A hA
  rw [lazyZeroSetPMF_def, PMF.support_map, support_lazyHeightPMF] at hA
  obtain ⟨g, _, rfl⟩ := hA; exact zeroEdgeSet_subset G g

/-- Expectation of a function of `zeroEdgeSet G g` under `lazyZeroSetPMF hG o`. -/
theorem sum_powerset_lazyZeroSetPMF_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected) (o : V)
    (φ : Finset (Sym2 V) → ℝ) :
    ∑ A ∈ G.edgeFinset.powerset, (lazyZeroSetPMF hG o A).toReal * φ A =
      ((lazyHeights G o).card : ℝ)⁻¹ * ∑ g ∈ lazyHeights G o, φ (zeroEdgeSet G g) := by
  classical
  simp_rw [lazyZeroSetPMF_toReal_apply, mul_assoc, ← Finset.mul_sum]
  congr 1
  have hfib : ∑ A ∈ G.edgeFinset.powerset,
        (((lazyHeights G o).filter (fun g ↦ zeroEdgeSet G g = A)).card : ℝ) * φ A =
      ∑ A ∈ G.edgeFinset.powerset,
        ∑ g ∈ (lazyHeights G o).filter (fun g ↦ zeroEdgeSet G g = A), φ (zeroEdgeSet G g) := by
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hcongr : ∑ g ∈ (lazyHeights G o).filter (fun g ↦ zeroEdgeSet G g = A),
        φ (zeroEdgeSet G g) =
        ∑ _g ∈ (lazyHeights G o).filter (fun g ↦ zeroEdgeSet G g = A), φ A :=
      Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  exact Finset.sum_fiberwise_of_maps_to
    (fun g _ ↦ Finset.mem_powerset.mpr (zeroEdgeSet_subset G g)) _

/-- Forest lower bound for `lazyZeroSetPMF`: for every forest `F ⊆ G.edgeFinset`, the probability
that `F` is contained in the full zero set is at least `(1 / 3 : ℝ) ^ F.card`. -/
theorem lazyZeroSetPMF_forest_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected) (o : V)
    {F : Finset (Sym2 V)} (hFG : F ⊆ G.edgeFinset) (hF : (edgeSubgraph F).IsAcyclic) :
    (1 / 3 : ℝ) ^ F.card ≤
      ∑ A ∈ G.edgeFinset.powerset.filter (fun A ↦ F ⊆ A), (lazyZeroSetPMF hG o A).toReal := by
  classical
  have hsum := sum_powerset_lazyZeroSetPMF_mul hG o (fun A ↦ if F ⊆ A then (1 : ℝ) else 0)
  simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at hsum
  have hcard_sum : ∑ _g ∈ (lazyHeights G o).filter (fun g ↦ F ⊆ zeroEdgeSet G g), (1 : ℝ) =
      (((lazyHeights G o).filter (fun g ↦ F ⊆ zeroEdgeSet G g)).card : ℝ) := by simp
  rw [hsum, hcard_sum]
  have hboundR : ((lazyHeights G o).card : ℝ) ≤
      (3 : ℝ) ^ F.card *
        (((lazyHeights G o).filter (fun g ↦ F ⊆ zeroEdgeSet G g)).card : ℝ) := by
    exact_mod_cast pow_three_mul_card_lazy_forest_subset hG hFG hF o
  have hposN : (0 : ℝ) < ((lazyHeights G o).card : ℝ) :=
    Nat.cast_pos.mpr (lazyHeights_nonempty hG o).card_pos
  have hpos3 : (0 : ℝ) < (3 : ℝ) ^ F.card := by positivity
  rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ hpos3]
  calc (1 : ℝ)
      = ((lazyHeights G o).card : ℝ)⁻¹ * ((lazyHeights G o).card : ℝ) :=
          (inv_mul_cancel₀ hposN.ne').symm
    _ ≤ ((lazyHeights G o).card : ℝ)⁻¹ *
          ((3 : ℝ) ^ F.card *
            (((lazyHeights G o).filter (fun g ↦ F ⊆ zeroEdgeSet G g)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hboundR (by positivity)
    _ = ((lazyHeights G o).card : ℝ)⁻¹ *
          (((lazyHeights G o).filter (fun g ↦ F ⊆ zeroEdgeSet G g)).card : ℝ) *
          (3 : ℝ) ^ F.card := by ring

end LazyForest

end Papers.arxiv_2609_19728

end
