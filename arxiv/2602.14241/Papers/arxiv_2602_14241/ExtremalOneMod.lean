module

/- Source paper attribution (adapted work):
Title: On the maximum sigma-irregularity of trees with given order and maximum degree
Authors: Milan Bašić
Source: arXiv:2602.14241 (v1), https://arxiv.org/abs/2602.14241
Copyright: Copyright (c) 2026 Milan Bašić
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2602_14241.TtOneOpt

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Converse Characterization and `k = 4` Counterexample for `TT¹_opt(k)`

Formalization of the converse part of Lemma `\label{lem:TT1opt}` from Subsection 4.1 of Milan
Bašić, *On the maximum $\sigma$-irregularity of trees with given order and maximum degree*
(`main.tex`, `arXiv:2602.14241v1`), together with the
`k = 4, Δ = 4, n = 17` non-caterpillar counterexample and isomorphism-level $\sigma$-extremal
uniqueness theorems for $n = \Delta k + 1$.

## Main declarations

- **Converse characterizations**: `treePenalty_eq_zero_and_isCaterpillar_iff`,
  `treePenalty_eq_zero_iff_iso_of_le_three`.
- **`k = 4, Δ = 4, n = 17` non-caterpillar counterexample**: `TtOneOptCounterexampleVert`,
  `ttOneOptCounterexample`, `instDecidableRelTtOneOptCounterexampleAdj`,
  `isTree_ttOneOptCounterexample`, `ttOneOptCounterexample_props`,
  `not_isCaterpillar_ttOneOptCounterexample`, `isEmpty_ttOneOptCounterexample_iso`.
- **Isomorphism-level $\sigma$-extremal uniqueness for $n = \Delta k + 1$**:
  `sigmaIndex_eq_ttOneOpt_iff_iso_of_isCaterpillar`,
  `sigmaIndex_eq_ttOneOpt_iff_iso_of_le_three`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2602.14241v1`), Subsection 4.1
(lines 1423–1507):
- `\label{lem:TT1opt}` converse (lines 1431–1507): caterpillar isomorphism equivalence
  (`treePenalty_eq_zero_and_isCaterpillar_iff`), small-`k` (`1 ≤ k ≤ 3`) unrestricted isomorphism
  equivalence (`treePenalty_eq_zero_iff_iso_of_le_three`), and the `k = 4, Δ = 4, n = 17`
  non-caterpillar counterexample (`ttOneOptCounterexample`, `isEmpty_ttOneOptCounterexample_iso`).

## Mathematical notes

In `arXiv:2602.14241v1` (Subsection 4.1, `\label{lem:TT1opt}`, lines 1431–1432), the converse
asserts that every tree $T$ of order $n = \Delta k + 1$ and maximum degree $\Delta$ with $P(T) = 0$
is isomorphic to $TT^1_{\mathrm{opt}}(k)$. While true for $1 \le k \le 3$
(`treePenalty_eq_zero_iff_iso_of_le_three`) and for all caterpillars
(`treePenalty_eq_zero_and_isCaterpillar_iff`), it fails for $k \ge 4$: at $k = 4, \Delta = 4$,
$n = 17$, the tree `ttOneOptCounterexample` (built around a central degree-`4` vertex joined
via three degree-`2` vertices to three outer degree-`4` vertices, with pendant leaves
completing each degree-`4` vertex) has order `17`, maximum degree `4`, and $P(T) = 0$, yet is
not a caterpillar and is not isomorphic to $TT^1_{\mathrm{opt}}(4)$
(`ttOneOptCounterexample_props`, `not_isCaterpillar_ttOneOptCounterexample`,
`isEmpty_ttOneOptCounterexample_iso`).
-/

@[expose] public section

namespace Papers.arxiv_2602_14241

open SimpleGraph
open scoped Finset

/-! ### 1. Structural Characterization of `P(T) = 0` and Caterpillar Isomorphism -/

section TtOneOptConverse

private def leafNeighborFinset {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (v : W) : Finset W :=
  (G.neighborFinset v).filter fun w ↦ G.degree w = 1

private lemma mem_leafNeighborFinset {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (v w : W) :
    w ∈ leafNeighborFinset G v ↔ G.Adj v w ∧ G.degree w = 1 := by
  simp [leafNeighborFinset]

private structure CaterpillarSpineData {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (k : ℕ) where
  hk : 1 ≤ k
  spine : Fin (2 * k - 1) → W
  spine_inj : Function.Injective spine
  spine_not_leaf : ∀ m, G.degree (spine m) ≠ 1
  spine_adj : ∀ m₁ m₂, G.Adj (spine m₁) (spine m₂) ↔ (pathGraph (2 * k - 1)).Adj m₁ m₂
  nonleaf_range : ∀ w, G.degree w ≠ 1 → ∃ m, spine m = w
  leaf_parent : ∀ w, G.degree w = 1 →
    ∃! r : Fin k, w ∈ leafNeighborFinset G (spine ⟨2 * r.1, by omega⟩)
  leaf_adj_spine : ∀ w m, G.degree w = 1 →
    (G.Adj w (spine m) ↔
      ∃ r : Fin k, m.1 = 2 * r.1 ∧ w ∈ leafNeighborFinset G (spine ⟨2 * r.1, by omega⟩))

private noncomputable def caterpillarLeafEquiv {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    {k : ℕ} (d₁ : CaterpillarSpineData G₁ k) (d₂ : CaterpillarSpineData G₂ k)
    (hcard : ∀ r : Fin k,
      (leafNeighborFinset G₁ (d₁.spine ⟨2 * r.1, by have := d₁.hk; omega⟩)).card =
        (leafNeighborFinset G₂ (d₂.spine ⟨2 * r.1, by have := d₂.hk; omega⟩)).card)
    (r : Fin k) :
    {w : W₁ // w ∈ leafNeighborFinset G₁ (d₁.spine ⟨2 * r.1, by have := d₁.hk; omega⟩)} ≃
      {w : W₂ // w ∈ leafNeighborFinset G₂ (d₂.spine ⟨2 * r.1, by have := d₂.hk; omega⟩)} :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard r)

private lemma caterpillarLeafEquiv_congr {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    {k : ℕ} (d₁ : CaterpillarSpineData G₁ k) (d₂ : CaterpillarSpineData G₂ k)
    (le : ∀ r : Fin k,
      {w : W₁ // w ∈ leafNeighborFinset G₁ (d₁.spine ⟨2 * r.1, by have := d₁.hk; omega⟩)} ≃
        {w : W₂ // w ∈ leafNeighborFinset G₂ (d₂.spine ⟨2 * r.1, by have := d₂.hk; omega⟩)})
    {r₁ r₂ : Fin k} (hr_eq : r₁ = r₂) (w : W₁)
    (hw₁ : w ∈ leafNeighborFinset G₁ (d₁.spine ⟨2 * r₁.1, by have := d₁.hk; omega⟩))
    (hw₂ : w ∈ leafNeighborFinset G₁ (d₁.spine ⟨2 * r₂.1, by have := d₁.hk; omega⟩)) :
    (le r₁ ⟨w, hw₁⟩).1 = (le r₂ ⟨w, hw₂⟩).1 := by
  subst hr_eq
  rfl

private noncomputable def caterpillarToFun {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    {k : ℕ} (d₁ : CaterpillarSpineData G₁ k) (d₂ : CaterpillarSpineData G₂ k)
    (le : ∀ r : Fin k,
      {w : W₁ // w ∈ leafNeighborFinset G₁ (d₁.spine ⟨2 * r.1, by have := d₁.hk; omega⟩)} ≃
        {w : W₂ // w ∈ leafNeighborFinset G₂ (d₂.spine ⟨2 * r.1, by have := d₂.hk; omega⟩)})
    (w : W₁) : W₂ :=
  if hw1 : G₁.degree w = 1 then
    let r := Classical.choose (d₁.leaf_parent w hw1)
    let hr := (Classical.choose_spec (d₁.leaf_parent w hw1)).1
    (le r ⟨w, hr⟩).1
  else
    d₂.spine (Classical.choose (d₁.nonleaf_range w hw1))

private lemma caterpillarToFun_of_deg_eq_one {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    {k : ℕ} (d₁ : CaterpillarSpineData G₁ k) (d₂ : CaterpillarSpineData G₂ k)
    (le : ∀ r : Fin k,
      {w : W₁ // w ∈ leafNeighborFinset G₁ (d₁.spine ⟨2 * r.1, by have := d₁.hk; omega⟩)} ≃
        {w : W₂ // w ∈ leafNeighborFinset G₂ (d₂.spine ⟨2 * r.1, by have := d₂.hk; omega⟩)})
    {w : W₁} (hw1 : G₁.degree w = 1) :
    caterpillarToFun d₁ d₂ le w =
      (le (Classical.choose (d₁.leaf_parent w hw1))
        ⟨w, (Classical.choose_spec (d₁.leaf_parent w hw1)).1⟩).1 := by
  simp only [caterpillarToFun, hw1, ↓reduceDIte]

private lemma caterpillarToFun_of_deg_ne_one {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    {k : ℕ} (d₁ : CaterpillarSpineData G₁ k) (d₂ : CaterpillarSpineData G₂ k)
    (le : ∀ r : Fin k,
      {w : W₁ // w ∈ leafNeighborFinset G₁ (d₁.spine ⟨2 * r.1, by have := d₁.hk; omega⟩)} ≃
        {w : W₂ // w ∈ leafNeighborFinset G₂ (d₂.spine ⟨2 * r.1, by have := d₂.hk; omega⟩)})
    {w : W₁} (hw1 : G₁.degree w ≠ 1) :
    caterpillarToFun d₁ d₂ le w = d₂.spine (Classical.choose (d₁.nonleaf_range w hw1)) := by
  simp only [caterpillarToFun, hw1, ↓reduceDIte]

private lemma caterpillarToFun_deg_eq_one {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    {k : ℕ} (d₁ : CaterpillarSpineData G₁ k) (d₂ : CaterpillarSpineData G₂ k)
    (le : ∀ r : Fin k,
      {w : W₁ // w ∈ leafNeighborFinset G₁ (d₁.spine ⟨2 * r.1, by have := d₁.hk; omega⟩)} ≃
        {w : W₂ // w ∈ leafNeighborFinset G₂ (d₂.spine ⟨2 * r.1, by have := d₂.hk; omega⟩)})
    {w : W₁} (hw1 : G₁.degree w = 1) :
    G₂.degree (caterpillarToFun d₁ d₂ le w) = 1 := by
  rw [caterpillarToFun_of_deg_eq_one d₁ d₂ le hw1]
  exact ((mem_leafNeighborFinset G₂ _ _).mp
    (le (Classical.choose (d₁.leaf_parent w hw1))
      ⟨w, (Classical.choose_spec (d₁.leaf_parent w hw1)).1⟩).2).2

private lemma caterpillarToFun_deg_ne_one {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    {k : ℕ} (d₁ : CaterpillarSpineData G₁ k) (d₂ : CaterpillarSpineData G₂ k)
    (le : ∀ r : Fin k,
      {w : W₁ // w ∈ leafNeighborFinset G₁ (d₁.spine ⟨2 * r.1, by have := d₁.hk; omega⟩)} ≃
        {w : W₂ // w ∈ leafNeighborFinset G₂ (d₂.spine ⟨2 * r.1, by have := d₂.hk; omega⟩)})
    {w : W₁} (hw1 : G₁.degree w ≠ 1) :
    G₂.degree (caterpillarToFun d₁ d₂ le w) ≠ 1 := by
  rw [caterpillarToFun_of_deg_ne_one d₁ d₂ le hw1]
  exact d₂.spine_not_leaf _

private lemma caterpillarToFun_left_inv {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    {k : ℕ} (d₁ : CaterpillarSpineData G₁ k) (d₂ : CaterpillarSpineData G₂ k)
    (le : ∀ r : Fin k,
      {w : W₁ // w ∈ leafNeighborFinset G₁ (d₁.spine ⟨2 * r.1, by have := d₁.hk; omega⟩)} ≃
        {w : W₂ // w ∈ leafNeighborFinset G₂ (d₂.spine ⟨2 * r.1, by have := d₂.hk; omega⟩)})
    (w : W₁) :
    caterpillarToFun d₂ d₁ (fun r ↦ (le r).symm) (caterpillarToFun d₁ d₂ le w) = w := by
  by_cases hw1 : G₁.degree w = 1
  · have hdeg' := caterpillarToFun_deg_eq_one d₁ d₂ le hw1
    rw [caterpillarToFun_of_deg_eq_one d₂ d₁ (fun r ↦ (le r).symm) hdeg']
    set r := Classical.choose (d₁.leaf_parent w hw1)
    set hr := (Classical.choose_spec (d₁.leaf_parent w hw1)).1
    have hr_mem2 : caterpillarToFun d₁ d₂ le w ∈
        leafNeighborFinset G₂ (d₂.spine ⟨2 * r.1, by have := d₂.hk; omega⟩) := by
      rw [caterpillarToFun_of_deg_eq_one d₁ d₂ le hw1]
      exact (le r ⟨w, hr⟩).2
    have hr_eq : Classical.choose (d₂.leaf_parent (caterpillarToFun d₁ d₂ le w) hdeg') = r :=
      ((Classical.choose_spec (d₂.leaf_parent (caterpillarToFun d₁ d₂ le w) hdeg')).2
        r hr_mem2).symm
    rw [caterpillarLeafEquiv_congr d₂ d₁ (fun r ↦ (le r).symm) hr_eq _ _ hr_mem2]
    have hsub :
        (⟨caterpillarToFun d₁ d₂ le w, hr_mem2⟩ :
          {x // x ∈ leafNeighborFinset G₂ (d₂.spine ⟨2 * r.1, by have := d₂.hk; omega⟩)}) =
        le r ⟨w, hr⟩ := by
      ext
      exact caterpillarToFun_of_deg_eq_one d₁ d₂ le hw1
    rw [hsub]
    exact congrArg Subtype.val ((le r).symm_apply_apply ⟨w, hr⟩)
  · have hnot1 := caterpillarToFun_deg_ne_one d₁ d₂ le hw1
    rw [caterpillarToFun_of_deg_ne_one d₂ d₁ (fun r ↦ (le r).symm) hnot1]
    have hm1 := Classical.choose_spec (d₁.nonleaf_range w hw1)
    have hm2 := (Classical.choose_spec (d₂.nonleaf_range (caterpillarToFun d₁ d₂ le w) hnot1)).trans
      (caterpillarToFun_of_deg_ne_one d₁ d₂ le hw1)
    rw [d₂.spine_inj hm2, hm1]

private lemma reachable_eq_of_isLeaf_adj {W : Type*} {G : SimpleGraph W}
    {x y z : W} (hxy : G.Adj x y) (hx : G.IsLeaf x) (hy : G.IsLeaf y)
    (hr : G.Reachable x z) : z = x ∨ z = y := by
  obtain ⟨w⟩ := hr.symm
  clear hr
  revert hxy hx
  induction w with
  | nil => exact fun _ _ ↦ Or.inl rfl
  | @cons a b c hab _ ih =>
    intro hxy hx
    rcases ih hxy hx with rfl | rfl
    · exact Or.inr (hx.eq_of_adj hab.symm hxy)
    · exact Or.inl (hy.eq_of_adj hab.symm hxy.symm)

private lemma caterpillarToFun_map_adj {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    {k : ℕ} (d₁ : CaterpillarSpineData G₁ k) (d₂ : CaterpillarSpineData G₂ k)
    (le : ∀ r : Fin k,
      {w : W₁ // w ∈ leafNeighborFinset G₁ (d₁.spine ⟨2 * r.1, by have := d₁.hk; omega⟩)} ≃
        {w : W₂ // w ∈ leafNeighborFinset G₂ (d₂.spine ⟨2 * r.1, by have := d₂.hk; omega⟩)})
    {x y : W₁} (hxy : G₁.Adj x y) :
    G₂.Adj (caterpillarToFun d₁ d₂ le x) (caterpillarToFun d₁ d₂ le y) := by
  have hk := d₁.hk
  by_cases hx1 : G₁.degree x = 1
  · have hy1 : G₁.degree y ≠ 1 := by
      intro hy1'
      have hx_leaf : G₁.IsLeaf x := isLeaf_iff_degree_eq_one.mpr hx1
      have hy_leaf : G₁.IsLeaf y := isLeaf_iff_degree_eq_one.mpr hy1'
      obtain ⟨r, hr⟩ := d₁.leaf_parent x hx1
      have hrx : G₁.Adj x (d₁.spine ⟨2 * r.1, by omega⟩) :=
        ((mem_leafNeighborFinset G₁ _ x).mp hr.1).1.symm
      have h0_ne : G₁.degree (d₁.spine ⟨2 * r.1, by omega⟩) ≠ 1 := d₁.spine_not_leaf _
      rcases reachable_eq_of_isLeaf_adj hxy hx_leaf hy_leaf (Adj.reachable hrx) with h0 | h0
      · exact h0_ne (h0 ▸ hx1)
      · exact h0_ne (h0 ▸ hy1')
    rw [caterpillarToFun_of_deg_eq_one d₁ d₂ le hx1,
      caterpillarToFun_of_deg_ne_one d₁ d₂ le hy1]
    set m := Classical.choose (d₁.nonleaf_range y hy1)
    have hm : d₁.spine m = y := Classical.choose_spec (d₁.nonleaf_range y hy1)
    have hxm : G₁.Adj x (d₁.spine m) := hm.symm ▸ hxy
    rcases (d₁.leaf_adj_spine x m hx1).mp hxm with ⟨r, hm_eq, hr_mem⟩
    have hr_choose : Classical.choose (d₁.leaf_parent x hx1) = r :=
      ((Classical.choose_spec (d₁.leaf_parent x hx1)).2 r hr_mem).symm
    have hm_fin : m = ⟨2 * r.1, by omega⟩ := Fin.ext hm_eq
    rw [hm_fin, caterpillarLeafEquiv_congr d₁ d₂ le hr_choose _ _ hr_mem]
    exact ((mem_leafNeighborFinset G₂ _ _).mp (le r ⟨x, hr_mem⟩).2).1.symm
  · by_cases hy1 : G₁.degree y = 1
    · rw [caterpillarToFun_of_deg_ne_one d₁ d₂ le hx1,
        caterpillarToFun_of_deg_eq_one d₁ d₂ le hy1]
      set m := Classical.choose (d₁.nonleaf_range x hx1)
      have hm : d₁.spine m = x := Classical.choose_spec (d₁.nonleaf_range x hx1)
      have hym : G₁.Adj y (d₁.spine m) := hm.symm ▸ hxy.symm
      rcases (d₁.leaf_adj_spine y m hy1).mp hym with ⟨r, hm_eq, hr_mem⟩
      have hr_choose : Classical.choose (d₁.leaf_parent y hy1) = r :=
        ((Classical.choose_spec (d₁.leaf_parent y hy1)).2 r hr_mem).symm
      have hm_fin : m = ⟨2 * r.1, by omega⟩ := Fin.ext hm_eq
      rw [hm_fin, caterpillarLeafEquiv_congr d₁ d₂ le hr_choose _ _ hr_mem]
      exact ((mem_leafNeighborFinset G₂ _ _).mp (le r ⟨y, hr_mem⟩).2).1
    · rw [caterpillarToFun_of_deg_ne_one d₁ d₂ le hx1,
        caterpillarToFun_of_deg_ne_one d₁ d₂ le hy1, d₂.spine_adj, ← d₁.spine_adj]
      have hmx := Classical.choose_spec (d₁.nonleaf_range x hx1)
      have hmy := Classical.choose_spec (d₁.nonleaf_range y hy1)
      rwa [hmx, hmy]

private noncomputable def caterpillarIsoOfSpineData {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    {k : ℕ} (d₁ : CaterpillarSpineData G₁ k) (d₂ : CaterpillarSpineData G₂ k)
    (hcard : ∀ r : Fin k,
      (leafNeighborFinset G₁ (d₁.spine ⟨2 * r.1, by have := d₁.hk; omega⟩)).card =
        (leafNeighborFinset G₂ (d₂.spine ⟨2 * r.1, by have := d₂.hk; omega⟩)).card) :
    G₁ ≃g G₂ :=
  let le := caterpillarLeafEquiv d₁ d₂ hcard
  { toFun := caterpillarToFun d₁ d₂ le
    invFun := caterpillarToFun d₂ d₁ (fun r ↦ (le r).symm)
    left_inv := caterpillarToFun_left_inv d₁ d₂ le
    right_inv := caterpillarToFun_left_inv d₂ d₁ (fun r ↦ (le r).symm)
    map_rel_iff' := by
      intro x y
      refine ⟨fun h ↦ ?_, caterpillarToFun_map_adj d₁ d₂ le⟩
      change G₂.Adj (caterpillarToFun d₁ d₂ le x) (caterpillarToFun d₁ d₂ le y) at h
      have h' := caterpillarToFun_map_adj d₂ d₁ (fun r ↦ (le r).symm) h
      rwa [caterpillarToFun_left_inv d₁ d₂ le x, caterpillarToFun_left_inv d₁ d₂ le y] at h' }

private noncomputable def ttOneOptSpineData {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k) :
    CaterpillarSpineData (ttOneOpt Δ k) k where
  hk := hk
  spine := fun m ↦ .inl ⟨m.1 + 1, by have := m.2; omega⟩
  spine_inj := fun a b h ↦ Fin.ext (by
    have := congrArg Fin.val (Sum.inl.inj h)
    dsimp at this
    omega)
  spine_not_leaf := fun m ↦ by
    have hm := m.2
    by_cases hodd : (m.1 + 1) % 2 = 1
    · rw [degree_ttOneOpt_inl_odd (Δ := Δ) (by omega) k ⟨m.1 + 1, by omega⟩ hodd]
      omega
    · rw [degree_ttOneOpt_inl_even_internal Δ k ⟨m.1 + 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      omega
  spine_adj := fun m₁ m₂ ↦ by
    have hm₁ := m₁.2
    have hm₂ := m₂.2
    rw [ttOneOpt_adj_inl_inl, pathGraph_adj, pathGraph_adj]
    dsimp
    omega
  nonleaf_range := fun w hw1 ↦ by
    rcases w with i | p
    · have hi_lt := i.2
      by_cases hi0 : i.1 = 0
      · exfalso
        exact hw1 ((congrArg (fun j ↦ (ttOneOpt Δ k).degree (.inl j)) (Fin.ext hi0)).trans
          (degree_ttOneOpt_inl_zero hk Δ))
      · by_cases hik : i.1 = 2 * k
        · exfalso
          exact hw1 ((congrArg (fun j ↦ (ttOneOpt Δ k).degree (.inl j)) (Fin.ext hik)).trans
            (degree_ttOneOpt_inl_last hk Δ))
        · refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
          simp only [Sum.inl.injEq, Fin.ext_iff]
          omega
    · exact False.elim (hw1 (degree_ttOneOpt_inr Δ k p))
  leaf_parent := fun w hw1 ↦ by
    obtain ⟨v, hvw⟩ := ((ttOneOpt Δ k).degree_pos_iff_exists_adj w).mp (by omega)
    have hvΔ : (ttOneOpt Δ k).degree v = Δ := by
      rcases ttOneOpt_adj_degree_cases hΔ hk hvw with
        ⟨_, hΔ'⟩ | ⟨h1, _⟩ | ⟨_, hΔ'⟩ | ⟨h2, _⟩ <;> omega
    rcases v with i | p
    · have hi_odd : i.1 % 2 = 1 := by
        by_contra hev
        by_cases hi0 : i.1 = 0
        · have := (congrArg (fun j ↦ (ttOneOpt Δ k).degree (.inl j)) (Fin.ext hi0)).trans
            (degree_ttOneOpt_inl_zero hk Δ)
          omega
        · by_cases hik : i.1 = 2 * k
          · have := (congrArg (fun j ↦ (ttOneOpt Δ k).degree (.inl j)) (Fin.ext hik)).trans
              (degree_ttOneOpt_inl_last hk Δ)
            omega
          · have := degree_ttOneOpt_inl_even_internal Δ k i (by omega) (by omega) (by omega)
            omega
      let r₀ : Fin k := ⟨i.1 / 2, by omega⟩
      have hr₀_eq : (⟨2 * r₀.1 + 1, by omega⟩ : Fin (2 * k + 1)) = i :=
        Fin.ext (by dsimp [r₀]; omega)
      refine ⟨r₀, Finset.mem_filter.mpr
        ⟨((ttOneOpt Δ k).mem_neighborFinset _ w).mpr (hr₀_eq ▸ hvw.symm), hw1⟩,
        fun r hr ↦ ?_⟩
      have hr_adj : (ttOneOpt Δ k).Adj (.inl ⟨2 * r.1 + 1, by omega⟩) w :=
        ((ttOneOpt Δ k).mem_neighborFinset _ w).mp (Finset.mem_filter.mp hr).1
      have hw_leaf : (ttOneOpt Δ k).IsLeaf w := isLeaf_iff_degree_eq_one.mpr hw1
      have heq_v : (Sum.inl ⟨2 * r.1 + 1, by omega⟩ : TtOneOptVert Δ k) =
          .inl ⟨2 * r₀.1 + 1, by omega⟩ :=
        (hw_leaf.eq_of_adj hr_adj.symm hvw).trans (by rw [hr₀_eq])
      have := congrArg Fin.val (Sum.inl.inj heq_v)
      dsimp at this
      exact Fin.ext (by omega)
    · rw [degree_ttOneOpt_inr] at hvΔ
      omega
  leaf_adj_spine := fun w m hw1 ↦ by
    constructor
    · intro hwm
      have hm_deg : (ttOneOpt Δ k).degree (.inl ⟨m.1 + 1, by have := m.2; omega⟩) = Δ := by
        rcases ttOneOpt_adj_degree_cases hΔ hk hwm with
          ⟨_, hΔ'⟩ | ⟨h1, _⟩ | ⟨_, hΔ'⟩ | ⟨h2, _⟩ <;> omega
      have hm_odd : (m.1 + 1) % 2 = 1 := by
        by_contra hev
        have hm_lt := m.2
        have := degree_ttOneOpt_inl_even_internal Δ k ⟨m.1 + 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        omega
      let r : Fin k := ⟨m.1 / 2, by have := m.2; omega⟩
      have hr_eq : m.1 = 2 * r.1 := by dsimp [r]; omega
      refine ⟨r, hr_eq, Finset.mem_filter.mpr ⟨((ttOneOpt Δ k).mem_neighborFinset _ w).mpr ?_, hw1⟩⟩
      have hfin : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * k + 1)) = ⟨m.1 + 1, by have := m.2; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin]
      exact hwm.symm
    · rintro ⟨r, hm_eq, hr_mem⟩
      have hadj := ((ttOneOpt Δ k).mem_neighborFinset _ w).mp (Finset.mem_filter.mp hr_mem).1
      have hfin : (⟨m.1 + 1, by have := m.2; omega⟩ : Fin (2 * k + 1)) =
          ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin]
      exact hadj.symm

/-- Caterpillar characterization of `TT¹_opt(k)` (repaired converse of `\label{lem:TT1opt}` for all
`k ≥ 1`): for `4 ≤ Δ`, `1 ≤ k`, `T.IsTree`, `Fintype.card V = Δ * k + 1`, and `T.maxDegree = Δ`,
`treePenalty Δ T = 0 ∧ T.IsCaterpillar` holds if and only if `T` is isomorphic to `ttOneOpt Δ k`. -/
theorem treePenalty_eq_zero_and_isCaterpillar_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k) (hT : T.IsTree)
    (hcard : Fintype.card V = Δ * k + 1) (hmax : T.maxDegree = Δ) :
    treePenalty Δ T = 0 ∧ T.IsCaterpillar ↔ Nonempty (T ≃g ttOneOpt Δ k) := by
  classical
  have h4Δk : 4 ≤ Δ * k := Nat.mul_le_mul hΔ hk
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · rintro ⟨hpen, hcat⟩
    obtain ⟨hdeg, hadj, hnl⟩ := treePenalty_eq_zero_degree_structure hΔ hk hT hcard hmax hpen
    obtain ⟨_, _, _, _, hn2, hnΔ, _⟩ :=
      (treePenalty_eq_zero_iff_support hΔ hk hT hcard hmax).mp hpen
    obtain ⟨_, ⟨f0⟩⟩ :=
      (isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet T).mp hcat
    have hnl_card : T.leafSetᶜ.ncard = 2 * k - 1 := by
      have hset : (T.leafSetᶜ : Set V).toFinset =
          Finset.univ.filter fun v : V ↦ T.degree v = 2 ∨ T.degree v = Δ := by
        ext v
        simp only [Set.mem_toFinset, Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one,
          Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hdeg v with h1 | h2 | hΔ' <;> omega
      have hdisj : Disjoint (Finset.univ.filter fun v : V ↦ T.degree v = 2)
          (Finset.univ.filter fun v : V ↦ T.degree v = Δ) :=
        Finset.disjoint_filter.mpr fun _ _ h2 hΔ' ↦ by omega
      have hunion :
          (Finset.univ.filter fun v : V ↦ T.degree v = 2 ∨ T.degree v = Δ) =
            (Finset.univ.filter fun v : V ↦ T.degree v = 2) ∪
              (Finset.univ.filter fun v : V ↦ T.degree v = Δ) := by
        ext v
        simp [Finset.mem_filter]
      rw [Set.ncard_eq_toFinset_card', hset, hunion, Finset.card_union_of_disjoint hdisj]
      change T.degreeCount 2 + T.degreeCount Δ = 2 * k - 1
      omega
    have f : pathGraph (2 * k - 1) ≃g T.induce T.leafSetᶜ := (hnl_card ▸ f0).symm
    let s : Fin (2 * k - 1) → V := fun m ↦ (f m).1
    have hs_inj : Function.Injective s := fun a b h ↦ f.injective (Subtype.ext h)
    have hs_mem : ∀ m : Fin (2 * k - 1), T.IsNonLeaf (s m) := fun m ↦
      (isNonLeaf_iff_not_isLeaf hT.connected).mpr (f m).2
    have hs_adj : ∀ m₁ m₂ : Fin (2 * k - 1),
        T.Adj (s m₁) (s m₂) ↔ (pathGraph (2 * k - 1)).Adj m₁ m₂ := fun m₁ m₂ ↦ by
      change (T.induce T.leafSetᶜ).Adj (f m₁) (f m₂) ↔ _
      exact f.map_adj_iff
    have hs_deg_zero : T.degree (s ⟨0, by omega⟩) = Δ := by
      rcases (hnl _).mp (hs_mem ⟨0, by omega⟩) with h0_2 | h0_Δ
      · exfalso
        have h0_leaf : ∃ l : V, T.Adj (s ⟨0, by omega⟩) l ∧ T.IsLeaf l := by
          by_contra hno_leaf
          push Not at hno_leaf
          have hsub : T.neighborFinset (s ⟨0, by omega⟩) ⊆
              if hk2 : 2 ≤ k then {s ⟨1, by omega⟩} else ∅ := by
            intro w hw
            rw [mem_neighborFinset] at hw
            have hw_nl : T.IsNonLeaf w :=
              (isNonLeaf_iff_not_isLeaf hT.connected).mpr (hno_leaf w hw)
            obtain ⟨m, hm⟩ := f.surjective ⟨w, hw_nl.not_isLeaf⟩
            have hm_eq : s m = w := congrArg Subtype.val hm
            rw [← hm_eq] at hw
            have hp := (hs_adj ⟨0, by omega⟩ m).mp hw
            rw [pathGraph_adj] at hp
            dsimp at hp
            split_ifs with hk2
            · simp only [Finset.mem_singleton]
              rw [← hm_eq]
              congr 1
              ext
              dsimp
              omega
            · omega
          have hle := Finset.card_le_card hsub
          rw [card_neighborFinset_eq_degree, h0_2] at hle
          split_ifs at hle <;> simp at hle
        obtain ⟨l, h0l, hl⟩ := h0_leaf
        have hl1 : T.degree l = 1 := isLeaf_iff_degree_eq_one.mp hl
        rcases hadj _ _ h0l with ⟨_, h0Δ⟩ | ⟨h0Δ, _⟩ <;> omega
      · exact h0_Δ
    have hs_deg_parity : ∀ m : ℕ, (hm : m < 2 * k - 1) →
        (m % 2 = 0 → T.degree (s ⟨m, hm⟩) = Δ) ∧
          (m % 2 = 1 → T.degree (s ⟨m, hm⟩) = 2) := by
      intro m
      induction m with
      | zero =>
        intro hm
        exact ⟨fun _ ↦ hs_deg_zero, fun h ↦ by omega⟩
      | succ m ih =>
        intro hm
        have hm' : m < 2 * k - 1 := by omega
        have hadj_m : T.Adj (s ⟨m, hm'⟩) (s ⟨m + 1, hm⟩) :=
          (hs_adj ⟨m, hm'⟩ ⟨m + 1, hm⟩).mpr (by rw [pathGraph_adj]; dsimp; omega)
        constructor
        · intro hev
          have hprev : T.degree (s ⟨m, hm'⟩) = 2 := (ih hm').2 (by omega)
          rcases hadj _ _ hadj_m with ⟨_, hΔ'⟩ | ⟨hΔ', _⟩ <;> omega
        · intro hodd
          have hprev : T.degree (s ⟨m, hm'⟩) = Δ := (ih hm').1 (by omega)
          rcases hadj _ _ hadj_m with ⟨_, _⟩ | ⟨_, h12⟩
          · omega
          · rcases h12 with h1 | h2
            · exact absurd (isLeaf_iff_degree_eq_one.mpr h1) (hs_mem ⟨m + 1, hm⟩).not_isLeaf
            · exact h2
    have hleaf_T_uniq : ∀ w : V, T.degree w = 1 →
        ∃! r : Fin k, w ∈ leafNeighborFinset T (s ⟨2 * r.1, by have := r.2; omega⟩) := by
      intro w hw1
      obtain ⟨v, hvw⟩ := (T.degree_pos_iff_exists_adj w).mp (by omega)
      have hvΔ : T.degree v = Δ := by
        rcases hadj w v hvw with ⟨_, hΔ'⟩ | ⟨h1, _⟩ <;> omega
      obtain ⟨m, hm⟩ := f.surjective ⟨v, ((hnl v).mpr (Or.inr hvΔ)).not_isLeaf⟩
      have hm_eq : s m = v := congrArg Subtype.val hm
      have hm_even : m.1 % 2 = 0 := by
        by_contra hodd
        have := (hs_deg_parity m.1 m.2).2 (by omega)
        rw [hm_eq, hvΔ] at this
        omega
      let r₀ : Fin k := ⟨m.1 / 2, by have := m.2; omega⟩
      have hr₀_eq : s ⟨2 * r₀.1, by have := r₀.2; omega⟩ = v := by
        have : (⟨2 * r₀.1, by have := r₀.2; omega⟩ : Fin (2 * k - 1)) = m :=
          Fin.ext (by dsimp [r₀]; omega)
        rw [this, hm_eq]
      refine ⟨r₀, (mem_leafNeighborFinset T _ w).mpr ⟨hr₀_eq ▸ hvw.symm, hw1⟩, fun r hr ↦ ?_⟩
      have hr_adj : T.Adj (s ⟨2 * r.1, by have := r.2; omega⟩) w :=
        ((mem_leafNeighborFinset T _ w).mp hr).1
      have hw_leaf : T.IsLeaf w := isLeaf_iff_degree_eq_one.mpr hw1
      have heq_v : s ⟨2 * r.1, by have := r.2; omega⟩ = s ⟨2 * r₀.1, by have := r₀.2; omega⟩ :=
        (hw_leaf.eq_of_adj hr_adj.symm hvw).trans hr₀_eq.symm
      have := congrArg Fin.val (hs_inj heq_v)
      dsimp at this
      exact Fin.ext (by omega)
    let dT : CaterpillarSpineData T k := {
      hk := hk
      spine := s
      spine_inj := hs_inj
      spine_not_leaf := fun m h1 ↦ (hs_mem m).not_isLeaf (isLeaf_iff_degree_eq_one.mpr h1)
      spine_adj := hs_adj
      nonleaf_range := fun w hw1 ↦ by
        obtain ⟨m, hm⟩ := f.surjective ⟨w, by
          rw [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]
          exact hw1⟩
        exact ⟨m, congrArg Subtype.val hm⟩
      leaf_parent := hleaf_T_uniq
      leaf_adj_spine := fun w m hw1 ↦ by
        constructor
        · intro hwm
          have hmΔ : T.degree (s m) = Δ := by
            rcases hadj w (s m) hwm with ⟨_, hΔ'⟩ | ⟨h1, _⟩ <;> omega
          have hm_even : m.1 % 2 = 0 := by
            by_contra hodd
            have := (hs_deg_parity m.1 m.2).2 (by omega)
            rw [hmΔ] at this
            omega
          let r : Fin k := ⟨m.1 / 2, by have := m.2; omega⟩
          have hr_eq : m.1 = 2 * r.1 := by dsimp [r]; omega
          have hfin : (⟨2 * r.1, by have := r.2; omega⟩ : Fin (2 * k - 1)) = m :=
            Fin.ext hr_eq.symm
          refine ⟨r, hr_eq, (mem_leafNeighborFinset T _ w).mpr ⟨hfin ▸ hwm.symm, hw1⟩⟩
        · rintro ⟨r, hm_eq, hr_mem⟩
          have hadj' := ((mem_leafNeighborFinset T _ w).mp hr_mem).1
          have hfin : m = ⟨2 * r.1, by have := r.2; omega⟩ := Fin.ext hm_eq
          rw [hfin]
          exact hadj'.symm
    }
    let dOpt := ttOneOptSpineData hΔ hk
    have hleaf_card : ∀ r : Fin k,
        (leafNeighborFinset T (dT.spine ⟨2 * r.1, by have := r.2; omega⟩)).card =
          (leafNeighborFinset (ttOneOpt Δ k)
            (dOpt.spine ⟨2 * r.1, by have := r.2; omega⟩)).card := by
      intro r
      have hr_lt := r.2
      let u := s ⟨2 * r.1, by omega⟩
      have hdu : T.degree u = Δ := (hs_deg_parity (2 * r.1) (by omega)).1 (by omega)
      have hsplit_T : T.neighborFinset u =
          leafNeighborFinset T u ∪ (T.neighborFinset u).filter fun w ↦ ¬ T.degree w = 1 := by
        ext w
        simp only [mem_leafNeighborFinset, Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
        tauto
      have hdisj_T : Disjoint (leafNeighborFinset T u)
          ((T.neighborFinset u).filter fun w ↦ ¬ T.degree w = 1) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [mem_leafNeighborFinset] at hw1
        rw [Finset.mem_filter] at hw2
        exact hw2.2 hw1.2
      have hnonleaf_T :
          ((T.neighborFinset u).filter fun w ↦ ¬ T.degree w = 1) =
            (if hr0 : 0 < r.1 then {s ⟨2 * r.1 - 1, by omega⟩} else ∅) ∪
              (if hrk : r.1 + 1 < k then {s ⟨2 * r.1 + 1, by omega⟩} else ∅) := by
        ext w
        simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_union]
        constructor
        · rintro ⟨huw, hw1⟩
          obtain ⟨m, hm⟩ := f.surjective ⟨w, by
            rw [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]
            exact hw1⟩
          have hm_eq : s m = w := congrArg Subtype.val hm
          rw [← hm_eq] at huw
          have hp := (hs_adj ⟨2 * r.1, by omega⟩ m).mp huw
          rw [pathGraph_adj] at hp
          dsimp at hp
          rcases hp with hplus | hminus
          · right
            have hrk : r.1 + 1 < k := by omega
            simp only [hrk, ↓reduceDIte, Finset.mem_singleton, ← hm_eq]
            congr 1
            ext
            dsimp
            omega
          · left
            have hr0 : 0 < r.1 := by omega
            simp only [hr0, ↓reduceDIte, Finset.mem_singleton, ← hm_eq]
            congr 1
            ext
            dsimp
            omega
        · intro hmem
          rcases hmem with hleft | hright
          · split_ifs at hleft with hr0
            · rw [Finset.mem_singleton] at hleft
              subst hleft
              refine ⟨(hs_adj ⟨2 * r.1, by omega⟩ ⟨2 * r.1 - 1, by omega⟩).mpr
                (by rw [pathGraph_adj]; dsimp; omega), ?_⟩
              have := (hs_deg_parity (2 * r.1 - 1) (by omega)).2 (by omega)
              omega
            · simp at hleft
          · split_ifs at hright with hrk
            · rw [Finset.mem_singleton] at hright
              subst hright
              refine ⟨(hs_adj ⟨2 * r.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩).mpr
                (by rw [pathGraph_adj]; dsimp; omega), ?_⟩
              have := (hs_deg_parity (2 * r.1 + 1) (by omega)).2 (by omega)
              omega
            · simp at hright
      have hT_deg_sum := congrArg Finset.card hsplit_T
      rw [Finset.card_union_of_disjoint hdisj_T, card_neighborFinset_eq_degree, hdu,
        hnonleaf_T] at hT_deg_sum
      let u' : TtOneOptVert Δ k := .inl ⟨2 * r.1 + 1, by omega⟩
      have hdu' : (ttOneOpt Δ k).degree u' = Δ :=
        degree_ttOneOpt_inl_odd (Δ := Δ) (by omega) k ⟨2 * r.1 + 1, by omega⟩ (by dsimp; omega)
      have hsplit_opt : (ttOneOpt Δ k).neighborFinset u' =
          leafNeighborFinset (ttOneOpt Δ k) u' ∪
            ((ttOneOpt Δ k).neighborFinset u').filter
              fun w ↦ ¬ (ttOneOpt Δ k).degree w = 1 := by
        ext w
        simp only [mem_leafNeighborFinset, Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
        tauto
      have hdisj_opt : Disjoint (leafNeighborFinset (ttOneOpt Δ k) u')
          (((ttOneOpt Δ k).neighborFinset u').filter fun w ↦ ¬ (ttOneOpt Δ k).degree w = 1) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [mem_leafNeighborFinset] at hw1
        rw [Finset.mem_filter] at hw2
        exact hw2.2 hw1.2
      have hnonleaf_opt :
          (((ttOneOpt Δ k).neighborFinset u').filter fun w ↦ ¬ (ttOneOpt Δ k).degree w = 1) =
            (if hr0 : 0 < r.1 then {.inl ⟨2 * r.1, by omega⟩} else ∅) ∪
              (if hrk : r.1 + 1 < k then {.inl ⟨2 * r.1 + 2, by omega⟩} else ∅) := by
        ext x
        rcases x with j | p
        · have hj_lt := j.2
          simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_union]
          constructor
          · rintro ⟨hadj_j, hj1⟩
            change (pathGraph (2 * k + 1)).Adj ⟨2 * r.1 + 1, by omega⟩ j at hadj_j
            rw [pathGraph_adj] at hadj_j
            dsimp at hadj_j
            rcases hadj_j with hj_plus | hj_minus
            · right
              have hrk : r.1 + 1 < k := by
                by_contra hge
                have hj_last : j = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
                exact hj1 ((congrArg (fun a ↦ (ttOneOpt Δ k).degree (.inl a)) hj_last).trans
                  (degree_ttOneOpt_inl_last hk Δ))
              simp only [hrk, ↓reduceDIte, Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff]
              omega
            · left
              have hr0 : 0 < r.1 := by
                by_contra hge
                have hj_zero : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                exact hj1 ((congrArg (fun a ↦ (ttOneOpt Δ k).degree (.inl a)) hj_zero).trans
                  (degree_ttOneOpt_inl_zero hk Δ))
              simp only [hr0, ↓reduceDIte, Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff]
              omega
          · intro hmem
            rcases hmem with hleft | hright
            · split_ifs at hleft with hr0
              · rw [Finset.mem_singleton, Sum.inl.injEq] at hleft
                subst hleft
                constructor
                · exact pathGraph_adj.mpr (Or.inr (by dsimp))
                · rw [degree_ttOneOpt_inl_even_internal Δ k _
                    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                  omega
              · simp at hleft
            · split_ifs at hright with hrk
              · rw [Finset.mem_singleton, Sum.inl.injEq] at hright
                subst hright
                constructor
                · exact pathGraph_adj.mpr (Or.inl (by dsimp))
                · rw [degree_ttOneOpt_inl_even_internal Δ k _
                    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                  omega
              · simp at hright
        · simp only [Finset.mem_filter, degree_ttOneOpt_inr, not_true_eq_false, and_false,
            Finset.mem_union, false_iff, not_or]
          split_ifs <;> simp
      have hopt_deg_sum := congrArg Finset.card hsplit_opt
      rw [Finset.card_union_of_disjoint hdisj_opt, card_neighborFinset_eq_degree, hdu',
        hnonleaf_opt] at hopt_deg_sum
      have hnonleaf_card_eq :
          ((if hr0 : 0 < r.1 then ({s ⟨2 * r.1 - 1, by omega⟩} : Finset V) else ∅) ∪
            (if hrk : r.1 + 1 < k then {s ⟨2 * r.1 + 1, by omega⟩} else ∅)).card =
          ((if hr0 : 0 < r.1 then ({.inl ⟨2 * r.1, by omega⟩} : Finset (TtOneOptVert Δ k))
              else ∅) ∪
            (if hrk : r.1 + 1 < k then {.inl ⟨2 * r.1 + 2, by omega⟩} else ∅)).card := by
        split_ifs with hr0 hrk
        · rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
          · simp
          · rw [Finset.disjoint_singleton]
            intro h
            have := congrArg Fin.val (Sum.inl.inj h)
            dsimp at this
            omega
          · rw [Finset.disjoint_singleton]
            intro h
            have := congrArg Fin.val (hs_inj h)
            dsimp at this
            omega
        · simp
        · simp
        · simp
      change (leafNeighborFinset T u).card = (leafNeighborFinset (ttOneOpt Δ k) u').card
      omega
    exact ⟨caterpillarIsoOfSpineData dT dOpt hleaf_card⟩
  · rintro ⟨e⟩
    exact ⟨Iso.treePenalty_eq e Δ ▸ treePenalty_ttOneOpt hΔ hk,
      e.isCaterpillar_iff.mpr (isCaterpillar_ttOneOpt hΔ hk)⟩

/-- For `1 ≤ k ≤ 3` (`4 ≤ Δ`), every tree `T` of order `Δ * k + 1` with `T.maxDegree = Δ` and
`treePenalty Δ T = 0` is automatically a caterpillar, so `treePenalty Δ T = 0` holds if and
only if `T ≃g ttOneOpt Δ k`. -/
theorem treePenalty_eq_zero_iff_iso_of_le_three {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hT : T.IsTree)
    (hcard : Fintype.card V = Δ * k + 1) (hmax : T.maxDegree = Δ) :
    treePenalty Δ T = 0 ↔ Nonempty (T ≃g ttOneOpt Δ k) := by
  classical
  refine ⟨fun hpen ↦ ?_, fun ⟨e⟩ ↦ Iso.treePenalty_eq e Δ ▸ treePenalty_ttOneOpt hΔ hk1⟩
  refine (treePenalty_eq_zero_and_isCaterpillar_iff hΔ hk1 hT hcard hmax).mp ⟨hpen, ?_⟩
  obtain ⟨hdeg, hadj, hnl⟩ := treePenalty_eq_zero_degree_structure hΔ hk1 hT hcard hmax hpen
  obtain ⟨_, _, _, _, hn2, hnΔ, _⟩ :=
    (treePenalty_eq_zero_iff_support hΔ hk1 hT hcard hmax).mp hpen
  have h4Δk : 4 ≤ Δ * k := Nat.mul_le_mul hΔ hk1
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h3V : 3 ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card, hcard]
    omega
  have hspine_tree : (T.induce T.leafSetᶜ).IsTree := hT.isTree_induce_compl_leafSet h3V
  have hspine_deg : ∀ x : (T.leafSetᶜ : Set V), (T.induce T.leafSetᶜ).degree x ≤ 2 := by
    intro x
    have hx_nl : T.IsNonLeaf x.1 := (isNonLeaf_iff_not_isLeaf hT.connected).mpr x.2
    rcases (hnl x.1).mp hx_nl with hx2 | hxΔ
    · calc (T.induce T.leafSetᶜ).degree x ≤ T.degree x.1 := by
            rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
            refine Finset.card_le_card_of_injOn Subtype.val
              (fun a ha ↦ (T.mem_neighborFinset x.1 a.1).mpr
                ((T.induce T.leafSetᶜ).mem_neighborFinset x a |>.mp ha))
              (fun _ _ _ _ h ↦ Subtype.ext h)
        _ = 2 := hx2
    · have hsub : (T.induce T.leafSetᶜ).neighborFinset x ⊆
          (Finset.univ.filter fun v : V ↦ T.degree v = 2).subtype (· ∈ T.leafSetᶜ) := by
        intro y hy
        rw [Finset.mem_subtype, Finset.mem_filter]
        have hxy : T.Adj x.1 y.1 := ((T.induce T.leafSetᶜ).mem_neighborFinset x y).mp hy
        have hy_nl : T.IsNonLeaf y.1 := (isNonLeaf_iff_not_isLeaf hT.connected).mpr y.2
        rcases hadj x.1 y.1 hxy with ⟨_, h1⟩ | ⟨_, hy12⟩
        · omega
        · rcases hy12 with hy1 | hy2
          · exact absurd (isLeaf_iff_degree_eq_one.mpr hy1) hy_nl.not_isLeaf
          · exact ⟨Finset.mem_univ _, hy2⟩
      have hle := Finset.card_le_card hsub
      rw [card_neighborFinset_eq_degree, Finset.card_subtype] at hle
      have hfilt_le :
          ((Finset.univ.filter fun v : V ↦ T.degree v = 2).filter
            fun v : V ↦ v ∈ T.leafSetᶜ).card ≤ T.degreeCount 2 := by
        calc _ ≤ (Finset.univ.filter fun v : V ↦ T.degree v = 2).card :=
              Finset.card_filter_le _ _
          _ = T.degreeCount 2 := rfl
      omega
  obtain ⟨eSpine⟩ := hspine_tree.nonempty_iso_pathGraph_of_degree_le_two hspine_deg
  rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card'] at eSpine
  exact (isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet T).mpr
    ⟨hT, ⟨eSpine⟩⟩

end TtOneOptConverse

/-! ### 3. Counterexample at `k = 4, Δ = 4, n = 17` and Direct `σ`-Maximization -/

section CounterexampleAndSigmaMax

/-- Vertex type of the 17-vertex non-caterpillar counterexample (`k = 4, Δ = 4, n = 17`):
- `.inl none`: central degree-4 vertex `c₀`
- `.inl (some r)` (`r : Fin 3`): three outer degree-4 vertices `c₁, c₂, c₃`
- `.inr (.inl r)` (`r : Fin 3`): three degree-2 connector vertices `b₁, b₂, b₃`
- `.inr (.inr (.inl ()))`: single leaf attached to `c₀`
- `.inr (.inr (.inr (r, l)))` (`r : Fin 3, l : Fin 3`): three leaves attached to each `c_r`. -/
abbrev TtOneOptCounterexampleVert : Type :=
  Option (Fin 3) ⊕ Fin 3 ⊕ Unit ⊕ (Fin 3 × Fin 3)

/-- Explicit 17-vertex tree (`k = 4, Δ = 4, n = 17`) with `P(T) = 0` that is not a caterpillar
and not isomorphic to `TT¹_opt(4)`. -/
def ttOneOptCounterexample : SimpleGraph TtOneOptCounterexampleVert where
  Adj
    | .inl none, .inr (.inl _) => True
    | .inr (.inl _), .inl none => True
    | .inl none, .inr (.inr (.inl ())) => True
    | .inr (.inr (.inl ())), .inl none => True
    | .inl (some r), .inr (.inl r') => r = r'
    | .inr (.inl r'), .inl (some r) => r = r'
    | .inl (some r), .inr (.inr (.inr (r', _))) => r = r'
    | .inr (.inr (.inr (r', _))), .inl (some r) => r = r'
    | _, _ => False
  symm := ⟨fun {x y} h ↦ by
    rcases x with (_ | r) | r | _ | ⟨r, l⟩ <;> rcases y with (_ | r') | r' | _ | ⟨r', l'⟩ <;>
      exact h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with (_ | r) | r | _ | ⟨r, l⟩ <;> exact h⟩

instance instDecidableRelTtOneOptCounterexampleAdj :
    DecidableRel ttOneOptCounterexample.Adj
  | .inl none, .inr (.inl _) => isTrue trivial
  | .inr (.inl _), .inl none => isTrue trivial
  | .inl none, .inr (.inr (.inl ())) => isTrue trivial
  | .inr (.inr (.inl ())), .inl none => isTrue trivial
  | .inl (some r), .inr (.inl r') => inferInstanceAs <| Decidable (r = r')
  | .inr (.inl r'), .inl (some r) => inferInstanceAs <| Decidable (r = r')
  | .inl (some r), .inr (.inr (.inr (r', _))) => inferInstanceAs <| Decidable (r = r')
  | .inr (.inr (.inr (r', _))), .inl (some r) => inferInstanceAs <| Decidable (r = r')
  | .inl none, .inl _ => isFalse id
  | .inl none, .inr (.inr (.inr _)) => isFalse id
  | .inl (some _), .inl _ => isFalse id
  | .inl (some _), .inr (.inr (.inl _)) => isFalse id
  | .inr (.inl _), .inr (.inl _) => isFalse id
  | .inr (.inl _), .inr (.inr _) => isFalse id
  | .inr (.inr (.inl _)), .inl (some _) => isFalse id
  | .inr (.inr (.inl _)), .inr _ => isFalse id
  | .inr (.inr (.inr _)), .inl none => isFalse id
  | .inr (.inr (.inr _)), .inr _ => isFalse id

/-- `ttOneOptCounterexample` is a tree. -/
theorem isTree_ttOneOptCounterexample : ttOneOptCounterexample.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun x y ↦ ?_⟩, ?_⟩
  · have h0 : ∀ v : TtOneOptCounterexampleVert,
        ttOneOptCounterexample.Reachable (.inl none) v
      | .inl none => .refl _
      | .inr (.inl r) =>
        have h1 : ttOneOptCounterexample.Adj (.inl none) (.inr (.inl r)) := trivial
        Adj.reachable h1
      | .inr (.inr (.inl ())) =>
        have h1 : ttOneOptCounterexample.Adj (.inl none) (.inr (.inr (.inl ()))) := trivial
        Adj.reachable h1
      | .inl (some r) =>
        have h1 : ttOneOptCounterexample.Adj (.inl none) (.inr (.inl r)) := trivial
        have h2 : ttOneOptCounterexample.Adj (.inr (.inl r)) (.inl (some r)) := rfl
        (Adj.reachable h1).trans (Adj.reachable h2)
      | .inr (.inr (.inr (r, l))) =>
        have h1 : ttOneOptCounterexample.Adj (.inl none) (.inr (.inl r)) := trivial
        have h2 : ttOneOptCounterexample.Adj (.inr (.inl r)) (.inl (some r)) := rfl
        have h3 : ttOneOptCounterexample.Adj (.inl (some r)) (.inr (.inr (.inr (r, l)))) := rfl
        ((Adj.reachable h1).trans (Adj.reachable h2)).trans (Adj.reachable h3)
    exact (h0 x).symm.trans (h0 y)
  · have hedge : ttOneOptCounterexample.edgeFinset.card = 16 := by decide
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hedge]
    decide

/-- `ttOneOptCounterexample` has order `17`, maximum degree `4`, and `treePenalty 4 = 0`. -/
theorem ttOneOptCounterexample_props :
    Fintype.card TtOneOptCounterexampleVert = 4 * 4 + 1 ∧
      ttOneOptCounterexample.maxDegree = 4 ∧
      treePenalty 4 ttOneOptCounterexample = 0 := by
  refine ⟨by decide, by decide, ?_⟩
  have hsupp : ∀ i ∈ Finset.Icc 1 4, ∀ j ∈ Finset.Icc i 4,
      ¬ (i = 1 ∧ j = 4) → ¬ (i = 2 ∧ j = 4) →
        ttOneOptCounterexample.edgeDegreePairCount i j = 0 := by
    decide
  have hsig := (sigmaIndex_eq_dual_iff_of_isTree (le_rfl) isTree_ttOneOptCounterexample
    (by decide : ttOneOptCounterexample.maxDegree ≤ 4)).mpr hsupp
  rw [sigmaIndex_eq_dual_sub_treePenalty isTree_ttOneOptCounterexample
    (by decide : ttOneOptCounterexample.maxDegree ≤ 4)] at hsig
  linarith

/-- `ttOneOptCounterexample` is not a caterpillar (its central vertex `.inl none` has three
non-leaf neighbors `.inr (.inl 0)`, `.inr (.inl 1)`, `.inr (.inl 2)`). -/
theorem not_isCaterpillar_ttOneOptCounterexample : ¬ ttOneOptCounterexample.IsCaterpillar := by
  intro hcat
  have hfor := ((isCaterpillarForest_iff ttOneOptCounterexample).mp hcat.isCaterpillarForest).2
    (.inl none) (.inr (.inl 0)) (.inr (.inl 1)) (.inr (.inl 2))
    trivial trivial trivial
    ⟨.inl none, trivial, .inl (some 0), rfl, by decide⟩
    ⟨.inl none, trivial, .inl (some 1), rfl, by decide⟩
    ⟨.inl none, trivial, .inl (some 2), rfl, by decide⟩
  rcases hfor with h1 | h2 | h3
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · exact absurd h3 (by decide)

/-- `ttOneOptCounterexample` is not isomorphic to `ttOneOpt 4 4`. -/
theorem isEmpty_ttOneOptCounterexample_iso :
    IsEmpty (ttOneOptCounterexample ≃g ttOneOpt 4 4) :=
  ⟨fun e ↦ not_isCaterpillar_ttOneOptCounterexample
    (e.isCaterpillar_iff.mpr (isCaterpillar_ttOneOpt le_rfl (by decide)))⟩

/-- Caterpillar $\sigma$-extremal uniqueness for `n = Δ * k + 1`: for `4 ≤ Δ` and `1 ≤ k`, a
caterpillar tree `T` of order `Δ * k + 1` and maximum degree `Δ` attains `(ttOneOpt Δ k).sigmaIndex`
if and only if `T ≃g ttOneOpt Δ k`. -/
theorem sigmaIndex_eq_ttOneOpt_iff_iso_of_isCaterpillar {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k)
    (hcat : T.IsCaterpillar) (hcard : Fintype.card V = Δ * k + 1) (hmax : T.maxDegree = Δ) :
    T.sigmaIndex = (ttOneOpt Δ k).sigmaIndex ↔ Nonempty (T ≃g ttOneOpt Δ k) := by
  rw [sigmaIndex_eq_ttOneOpt_iff_treePenalty_eq_zero hΔ hk hcat.isTree hcard hmax,
    ← treePenalty_eq_zero_and_isCaterpillar_iff hΔ hk hcat.isTree hcard hmax]
  exact ⟨fun h ↦ ⟨h, hcat⟩, fun h ↦ h.1⟩

/-- Unrestricted $\sigma$-extremal uniqueness for `n = Δ * k + 1` when `1 ≤ k ≤ 3` (`4 ≤ Δ`):
`T.sigmaIndex = (ttOneOpt Δ k).sigmaIndex ↔ Nonempty (T ≃g ttOneOpt Δ k)`. -/
theorem sigmaIndex_eq_ttOneOpt_iff_iso_of_le_three {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hT : T.IsTree)
    (hcard : Fintype.card V = Δ * k + 1) (hmax : T.maxDegree = Δ) :
    T.sigmaIndex = (ttOneOpt Δ k).sigmaIndex ↔ Nonempty (T ≃g ttOneOpt Δ k) := by
  rw [sigmaIndex_eq_ttOneOpt_iff_treePenalty_eq_zero hΔ hk1 hT hcard hmax,
    treePenalty_eq_zero_iff_iso_of_le_three hΔ hk1 hk3 hT hcard hmax]

end CounterexampleAndSigmaMax

end Papers.arxiv_2602_14241
