module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Iľkovič, "$L_2$ Turán Problems for
   Small Tournaments and Stability", arXiv:2609.05042, https://arxiv.org/abs/2609.05042.
   Original paper copyright (c) 2026 Daniel Iľkovič, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import Papers.arxiv_2609_05042.Defs
public import Papers.arxiv_2609_05042.PaletteDefs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative $L_2$ Stability for $\vec{C}_3$-Free Digraphs and $(P_L, P_R)$-Avoiding Palettes

This module formalizes the exact extremal bounds and quantitative stability theorems for
$\vec{C}_3$-free digraphs and $(P_L, P_R)$-avoiding palettes from `arXiv:2609.05042`, proved in
standard Lean axioms:

1. **Maximum arc count in loopless $\vec{C}_3$-free digraphs**:
   every loopless $\vec{C}_3$-free digraph `D` on `k` vertices satisfies `2 * D.arcCount ≤ k ^ 2`
   (`two_mul_arcCount_le_sq_of_isFree_directedCycle_three`, real form
   `arcCount_le_sq_div_two_real`), proved by strong induction via digon deletion.
2. **Out-degree majorization, exact Abel-summation identity, and exact $\vec{C}_3$ / palette
   extrema**:
   sorting vertices in descending out-degree order (`exists_equiv_fin_antitone_outDegree`), bounding
   prefix sums $S_k \le k n - k^2 / 2$ via missing forward cuts (`prefixDeficit_nonneg`,
   `missingForwardCut_le_prefixDeficit`), deriving the exact double-summation-by-parts identity
   (`outDegreeSqSum_eq_cubic_sub_prefixDeficit`), and exploiting odd-`k` parity deficits
   (`1 / 2 ≤ D_k` for odd `k`) to prove the exact Turán bound
   `3 * outDegreeSqSum D ≤ |V| ^ 3 - |V|`
   (`three_mul_outDegreeSqSum_le_cube_sub_of_isFree_directedCycle_three`), the exact $L_2$ Turán
   value `exL2Out n (Digraph.directedCycle 3) = outDegreeSqSum (orderedDigonChain n)`
   (`exL2Out_directedCycle_three`), and the exact maximum palette density
   `P.density ≤ 1 / 3 - 1 / (3 * |C| ^ 2)` (`density_le_of_avoids_trianglePalettes`).
3. **Quantitative stability for $\vec{C}_3$-free digraphs**:
   bounding missing forward arcs via weighted cut double-counting and threshold splitting at
   $\gamma = \sqrt{2 \delta}$, bounding backward arcs against the transitive tournament, and proving
   both the explicit `8 * δ ^ (1 / 2) * n ^ 2` stability bound
   (`editDistIso_orderedDigonChain_le_of_outDegreeSqSum_ge`) and the existential $O(\delta^{1/2})
   n^2$ form (`exists_const_editDistIso_orderedDigonChain_le`).
4. **Quantitative stability for $(P_L, P_R)$-avoiding palettes and the $\delta = 0$ odd-$m$
   boundary**:
   transferring stability to `P.leftAuxDigraph` and `P.rightAuxDigraph` in asymptotic
   $O(\delta^{1/2}) m^2$ form (`exists_const_palette_stability_asymptotic`), in the explicit regime
   `1 / m ^ 2 ≤ δ` (`exists_const_palette_stability_of_inv_sq_le`), and uniformly across all
   `1 ≤ m` and `0 ≤ δ` as $O(\delta^{1/2} m^2 + m)$ (`exists_const_palette_stability_uniform`),
   together with the odd-`m` witness `digonChainPalette 3` at `δ = 0`
   (`digonChainPalette_three_leftAuxDigraph_editDistIso_eq_two`,
   `not_exists_uniform_rpow_half_bound_leftAuxDigraph`) and non-degenerate `6`-vertex / `6`-color
   intended-domain witnesses.

## Main declarations

* `Papers.arxiv_2609_05042.two_mul_arcCount_le_sq_of_isFree_directedCycle_three`,
  `Papers.arxiv_2609_05042.arcCount_le_sq_div_two_real`
* `Papers.arxiv_2609_05042.degreePrefixSum`, `Papers.arxiv_2609_05042.prefixDeficit`,
  `Papers.arxiv_2609_05042.missingForwardCut`,
  `Papers.arxiv_2609_05042.outDegreeSqSum_eq_cubic_sub_prefixDeficit`
* `Papers.arxiv_2609_05042.three_mul_outDegreeSqSum_le_cube_sub_of_isFree_directedCycle_three`,
  `Papers.arxiv_2609_05042.exL2Out_directedCycle_three`,
  `Papers.arxiv_2609_05042.three_mul_exL2Out_directedCycle_three`,
  `Papers.arxiv_2609_05042.density_le_of_avoids_trianglePalettes`
* `Papers.arxiv_2609_05042.editDistIso_orderedDigonChain_le_of_outDegreeSqSum_ge_sqrt`,
  `Papers.arxiv_2609_05042.editDistIso_orderedDigonChain_le_of_outDegreeSqSum_ge`,
  `Papers.arxiv_2609_05042.exists_const_editDistIso_orderedDigonChain_le`
* `Papers.arxiv_2609_05042.exists_const_palette_stability_asymptotic`,
  `Papers.arxiv_2609_05042.exists_const_palette_stability_of_inv_sq_le`,
  `Papers.arxiv_2609_05042.exists_const_palette_stability_uniform`,
  `Papers.arxiv_2609_05042.digonChainPalette_three_leftAuxDigraph_editDistIso_eq_two`,
  `Papers.arxiv_2609_05042.not_exists_uniform_rpow_half_bound_leftAuxDigraph`,
  `Papers.arxiv_2609_05042.not_exists_uniform_rpow_half_bound_leftAuxDigraph_pos`

## Source correspondence

* `main__5_.tex`:
  * Section 3.2, Theorem 3.4 (lines 216–220) and Section 6 (lines
    475–603): `two_mul_arcCount_le_sq_of_isFree_directedCycle_three`, `arcCount_le_sq_div_two_real`,
    `outDegreeSqSum_eq_cubic_sub_prefixDeficit`,
    `editDistIso_orderedDigonChain_le_of_outDegreeSqSum_ge`,
    `exists_const_editDistIso_orderedDigonChain_le`.
  * Section 3.2, Corollary 3.5 (lines 224–227) and Section 6 (lines
    605–614): `three_mul_outDegreeSqSum_le_cube_sub_of_isFree_directedCycle_three`,
    `exL2Out_directedCycle_three`, `density_le_of_avoids_trianglePalettes`,
    `exists_const_palette_stability_asymptotic`, `exists_const_palette_stability_of_inv_sq_le`,
    `exists_const_palette_stability_uniform`.

## Formalization Notes

In `arXiv:2609.05042`, Corollary 3.5 (lines 224–227) and its proof
(Section 6, lines 605–614) bound the edit distance of both auxiliary digraphs $G_L(P)$ and $G_R(P)$
to $\vec{F}_{m,2}$ by $O(\delta^{1/2}) m^2$. Because the degree-product bound controls the
in-degree sequence of $G_L(P)$, Theorem 3.4 applies directly to the converse $G_L(P)^{\mathrm{rev}}$
(so $G_L(P)$ lies within $O(\delta^{1/2}) m^2$ of $(\vec{F}_{m,2})^{\mathrm{rev}}$). When $m$ is
even, $(\vec{F}_{m,2})^{\mathrm{rev}} \cong \vec{F}_{m,2}$, whereas for odd $m \ge 3$ the converse
$(\vec{F}_{m,2})^{\mathrm{rev}}$ differs from $\vec{F}_{m,2}$ by up to $m - 1$ arcs: at $m = 3$ and
$\delta = 0$, `digonChainPalette 3` avoids $P_L$ and $P_R$ and attains the exact maximum density
$1/3 - 1/27$, while `editDistIso (digonChainPalette 3).leftAuxDigraph (orderedDigonChain 3) = 2`
(`not_exists_uniform_rpow_half_bound_leftAuxDigraph`). For fixed $\delta > 0$ as $m \to \infty$
(and whenever $1 / m^2 \le \delta$), the additive $O(m)$ reversal discrepancy is absorbed into
$O(\delta^{1/2}) m^2$ (`exists_const_palette_stability_asymptotic`,
`exists_const_palette_stability_of_inv_sq_le`); uniformly over all $m \ge 1$ and $\delta \ge 0$, the
sharp bound is $O(\delta^{1/2} m^2 + m)$ (`exists_const_palette_stability_uniform`).
-/

public section

open Finset Function

namespace Papers.arxiv_2609_05042

/-! ### 1. Maximum Edges in Loopless $\vec{C}_3$-Free Digraphs -/

section MaxArcsC3Free

private lemma false_of_directed_triangle {W : Type*} {G : Digraph W}
    (hloop : G.IsLoopless) (hfree : (Digraph.directedCycle 3).IsFree G)
    {x y z : W} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : False := by
  let f : Fin 3 → W := ![x, y, z]
  have hne_xy : x ≠ y := hloop.ne_of_adj hxy
  have hne_yz : y ≠ z := hloop.ne_of_adj hyz
  have hne_zx : z ≠ x := hloop.ne_of_adj hzx
  have hinj : Injective f := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  have hmap : ∀ {i j : Fin 3}, (Digraph.directedCycle 3).Adj i j → G.Adj (f i) (f j) := by
    intro i j hij; rw [Digraph.directedCycle_adj] at hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  exact (Digraph.isFree_iff.mp hfree) (Digraph.containsCopy_iff.mpr ⟨⟨⟨f, hmap⟩, hinj⟩⟩)

private lemma arcCount_induce_finset {W : Type*} (G : Digraph W) (A : Finset W) :
    (G.induce (A : Set W)).arcCount = G.arcCountBetween A A := by
  classical
  rw [(G.induce (A : Set W)).arcCount_eq_card_filter, G.arcCountBetween_eq_card_filter]
  refine Finset.card_bij (fun (p : ↥(A : Set W) × ↥(A : Set W)) _ ↦ (p.1.1, p.2.1))
    (fun p hp ↦ mem_filter.mpr ⟨mem_product.mpr ⟨mem_coe.mp p.1.2, mem_coe.mp p.2.2⟩,
      Digraph.induce_adj.mp (mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2))
    (fun q hq ↦ by
      obtain ⟨hprod, hadj⟩ := mem_filter.mp hq
      obtain ⟨h1, h2⟩ := mem_product.mp hprod
      exact ⟨(⟨q.1, h1⟩, ⟨q.2, h2⟩),
        mem_filter.mpr ⟨mem_univ _, Digraph.induce_adj.mpr hadj⟩, rfl⟩)

private lemma arcCountBetween_union_left {W : Type*} [DecidableEq W] (G : Digraph W)
    {A₁ A₂ : Finset W} (hdisj : Disjoint A₁ A₂) (B : Finset W) :
    G.arcCountBetween (A₁ ∪ A₂) B = G.arcCountBetween A₁ B + G.arcCountBetween A₂ B := by
  rw [G.arcCountBetween_eq_sum_outNeighbor, G.arcCountBetween_eq_sum_outNeighbor,
    G.arcCountBetween_eq_sum_outNeighbor, Finset.sum_union hdisj]

private lemma arcCountBetween_union_right {W : Type*} [DecidableEq W] (G : Digraph W)
    (A : Finset W) {B₁ B₂ : Finset W} (hdisj : Disjoint B₁ B₂) :
    G.arcCountBetween A (B₁ ∪ B₂) = G.arcCountBetween A B₁ + G.arcCountBetween A B₂ := by
  rw [G.arcCountBetween_eq_sum_inNeighbor, G.arcCountBetween_eq_sum_inNeighbor,
    G.arcCountBetween_eq_sum_inNeighbor, Finset.sum_union hdisj]

private lemma arcCountBetween_pair_self_le_two {W : Type*} [DecidableEq W] {G : Digraph W}
    (hloop : G.IsLoopless) {u v : W} :
    G.arcCountBetween ({u, v} : Finset W) ({u, v} : Finset W) ≤ 2 := by
  classical
  rw [G.arcCountBetween_eq_card_filter]
  have hsub : (({u, v} ×ˢ {u, v} : Finset (W × W)).filter fun p ↦ G.Adj p.1 p.2) ⊆
      {(u, v), (v, u)} := by
    intro ⟨a, b⟩ hp
    obtain ⟨hprod, hadj⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hprod
    have hab : a ≠ b := hloop.ne_of_adj hadj
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [(hab rfl).elim, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, (hab rfl).elim]
  exact (card_le_card hsub).trans card_le_two

private lemma cross_arcCount_digon_le {W : Type*} [DecidableEq W] {G : Digraph W}
    (hloop : G.IsLoopless) (hfree : (Digraph.directedCycle 3).IsFree G)
    {u v : W} (huv : G.Adj u v) (hvu : G.Adj v u) (R : Finset W) :
    G.arcCountBetween ({u, v} : Finset W) R + G.arcCountBetween R ({u, v} : Finset W) ≤
      2 * #R := by
  classical
  have hdisj : Disjoint ({u} : Finset W) {v} := Finset.disjoint_singleton.mpr (hloop.ne_of_adj huv)
  have hsing_l : ∀ {H : Digraph W} [DecidableRel H.Adj] (x : W),
      H.arcCountBetween ({x} : Finset W) R = ∑ w ∈ R, if H.Adj x w then 1 else 0 := by
    intro H _ x
    rw [H.arcCountBetween_eq_card_filter, ← Finset.card_filter]
    exact Finset.card_bij (fun p _ ↦ p.2)
      (fun p hp ↦ by
        obtain ⟨hpr, hadj⟩ := mem_filter.mp hp
        obtain ⟨hx, hw⟩ := mem_product.mp hpr
        exact mem_filter.mpr ⟨hw, mem_singleton.mp hx ▸ hadj⟩)
      (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext
        ((mem_singleton.mp (mem_product.mp (mem_filter.mp hp₁).1).1).trans
          (mem_singleton.mp (mem_product.mp (mem_filter.mp hp₂).1).1).symm) h)
      (fun w hw ↦ ⟨(x, w), mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self x,
        (mem_filter.mp hw).1⟩, (mem_filter.mp hw).2⟩, rfl⟩)
  have hsing_r : ∀ x : W, G.arcCountBetween R ({x} : Finset W) =
      ∑ w ∈ R, if G.Adj w x then 1 else 0 := fun x ↦ by
    rw [← G.arcCountBetween_reverse, hsing_l (H := G.reverse) x]; rfl
  change G.arcCountBetween ({u} ∪ {v}) R + G.arcCountBetween R ({u} ∪ {v}) ≤ 2 * #R
  rw [arcCountBetween_union_left G hdisj R, arcCountBetween_union_right G R hdisj,
    hsing_l u, hsing_l v, hsing_r u, hsing_r v]
  have hcomb :
      (∑ w ∈ R, if G.Adj u w then 1 else 0) + (∑ w ∈ R, if G.Adj v w then 1 else 0) +
        ((∑ w ∈ R, if G.Adj w u then 1 else 0) + (∑ w ∈ R, if G.Adj w v then 1 else 0)) =
      ∑ w ∈ R, ((if G.Adj u w then 1 else 0) + (if G.Adj w v then 1 else 0) +
        ((if G.Adj v w then 1 else 0) + (if G.Adj w u then 1 else 0))) := by
    simp only [Finset.sum_add_distrib]; ring
  rw [hcomb]
  refine (Finset.sum_le_sum (g := fun _ ↦ 2) fun w _ ↦ ?_).trans_eq (by simp [mul_comm])
  have h1 : ¬ (G.Adj u w ∧ G.Adj w v) := fun ⟨huw, hwv⟩ ↦
    false_of_directed_triangle hloop hfree huw hwv hvu
  have h2 : ¬ (G.Adj v w ∧ G.Adj w u) := fun ⟨hvw, hwu⟩ ↦
    false_of_directed_triangle hloop hfree hvw hwu huv
  by_cases huw : G.Adj u w <;> by_cases hwv : G.Adj w v <;>
    by_cases hvw : G.Adj v w <;> by_cases hwu : G.Adj w u <;> simp_all

/-- Every finite loopless $\vec{C}_3$-free digraph `D` on `V` has at most `|V| ^ 2 / 2` directed
arcs, expressed in exact natural-number form as `2 * D.arcCount ≤ Fintype.card V ^ 2`. -/
theorem two_mul_arcCount_le_sq_of_isFree_directedCycle_three
    {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hfree : (Digraph.directedCycle 3).IsFree D) :
    2 * D.arcCount ≤ Fintype.card V ^ 2 := by
  have key : ∀ (k : ℕ) {W : Type _} [Fintype W] (G : Digraph W),
      Fintype.card W = k → G.IsLoopless → (Digraph.directedCycle 3).IsFree G →
      2 * G.arcCount ≤ k ^ 2 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro W _ G hk hGloop hGfree
      by_cases hOr : G.IsOriented
      · have huniv : G.arcCountBetween univ univ = G.arcCount := by
          rw [G.arcCountBetween_univ_right, G.sum_outDegree_eq_arcCount]
        have hle := Digraph.two_mul_arcCountBetween_self_le hOr univ
        rw [huniv, card_univ, hk] at hle
        exact hle.trans ((Nat.mul_le_mul_left k (Nat.sub_le k 1)).trans_eq (sq k).symm)
      · classical
        rw [Digraph.isOriented_iff] at hOr
        push Not at hOr
        obtain ⟨u, v, huv, hvu⟩ := hOr
        let P : Finset W := {u, v}
        let R : Finset W := univ \ P
        have hcardP : #P = 2 := card_pair (hGloop.ne_of_adj huv)
        have hPsub : P ⊆ univ := subset_univ P
        have hk2 : 2 ≤ k := by
          have := card_le_card hPsub; rwa [hcardP, card_univ, hk] at this
        have hcardR : #R = k - 2 := by
          rw [card_sdiff, inter_eq_left.mpr hPsub, card_univ, hk, hcardP]
        have hdisj : Disjoint P R := disjoint_sdiff_self_right
        have hunion : P ∪ R = univ := union_sdiff_of_subset hPsub
        have hsplit : G.arcCount = G.arcCountBetween P P + G.arcCountBetween P R +
            G.arcCountBetween R P + G.arcCountBetween R R := by
          rw [← G.sum_outDegree_eq_arcCount, ← G.arcCountBetween_univ_right, ← hunion,
            arcCountBetween_union_left G hdisj (P ∪ R), arcCountBetween_union_right G P hdisj,
            arcCountBetween_union_right G R hdisj]; ring
        have hPP : G.arcCountBetween P P ≤ 2 := arcCountBetween_pair_self_le_two hGloop
        have hcross : G.arcCountBetween P R + G.arcCountBetween R P ≤ 2 * (k - 2) := by
          rw [← hcardR]; exact cross_arcCount_digon_le hGloop hGfree huv hvu R
        have hRR : 2 * G.arcCountBetween R R ≤ (k - 2) ^ 2 := by
          rw [← arcCount_induce_finset G R]
          exact ih (k - 2) (by omega) (G.induce (R : Set W)) ((Fintype.card_coe R).trans hcardR)
            (hGloop.induce (R : Set W)) (hGfree.anti ⟨Digraph.Copy.induce G (R : Set W)⟩)
        have hid : 2 * 2 + 2 * (2 * (k - 2)) + (k - 2) ^ 2 = k ^ 2 := by
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
          rw [show m + 2 - 2 = m by omega]; ring
        calc
          2 * G.arcCount
              = 2 * G.arcCountBetween P P + 2 * (G.arcCountBetween P R + G.arcCountBetween R P) +
                  2 * G.arcCountBetween R R := by rw [hsplit]; ring
          _ ≤ 2 * 2 + 2 * (2 * (k - 2)) + (k - 2) ^ 2 := by omega
          _ = k ^ 2 := hid
  exact key (Fintype.card V) D rfl hloop hfree

/-- Real-cast form of `two_mul_arcCount_le_sq_of_isFree_directedCycle_three`: every finite loopless
$\vec{C}_3$-free digraph `D` on `V` satisfies `(D.arcCount : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 2`. -/
theorem arcCount_le_sq_div_two_real {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hfree : (Digraph.directedCycle 3).IsFree D) :
    (D.arcCount : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
  have hnat : (2 * D.arcCount : ℝ) ≤ ((Fintype.card V ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_arcCount_le_sq_of_isFree_directedCycle_three hloop hfree
  push_cast at hnat; linarith

/-- Subset-induced form of `two_mul_arcCount_le_sq_of_isFree_directedCycle_three`: for every vertex
finset `A` in a loopless $\vec{C}_3$-free digraph `D`, `2 * D.arcCountBetween A A ≤ #A ^ 2`. -/
theorem two_mul_arcCountBetween_self_le_sq_of_isFree_directedCycle_three
    {V : Type*} {D : Digraph V}
    (hloop : D.IsLoopless) (hfree : (Digraph.directedCycle 3).IsFree D) (A : Finset V) :
    2 * D.arcCountBetween A A ≤ #A ^ 2 := by
  rw [← arcCount_induce_finset D A, ← Fintype.card_coe A]
  exact two_mul_arcCount_le_sq_of_isFree_directedCycle_three
    (hloop.induce (A : Set V)) (hfree.anti ⟨Digraph.Copy.induce D (A : Set V)⟩)

end MaxArcsC3Free

/-! ### 2. Out-Degree Majorization, Exact Abel Identity, and Exact $\vec{C}_3$ / Palette Extrema -/

section MajorizationAndExactExtrema

/-- Every finite digraph `D` on `V` (`Fintype.card V = n`) admits a vertex numbering
`σ : Fin n ≃ V` whose out-degree sequence `i ↦ D.outDegree (σ i)` is antitone (`i ≤ j →
D.outDegree (σ j) ≤ D.outDegree (σ i)`). -/
theorem exists_equiv_fin_antitone_outDegree {V : Type*} [Fintype V] {n : ℕ}
    (hn : Fintype.card V = n) (D : Digraph V) :
    ∃ σ : Fin n ≃ V, Antitone (fun i : Fin n ↦ D.outDegree (σ i)) := by
  let e₀ : Fin n ≃ V := Fintype.equivOfCardEq ((Fintype.card_fin n).trans hn.symm)
  let f : Fin n → ℕ := fun i ↦ D.outDegree (e₀ i)
  exact ⟨(Tuple.sortDesc f).trans e₀, Tuple.antitone_sortDesc f⟩

/-- Prefix sum $S_k = \sum_{i < k} x_i$ of a sequence `x : Fin n → ℕ`. -/
def degreePrefixSum {n : ℕ} (x : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), x i

/-- Definitional unfolding of `degreePrefixSum`. -/
lemma degreePrefixSum_def {n : ℕ} (x : Fin n → ℕ) (k : ℕ) :
    degreePrefixSum x k = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), x i := by rfl

@[simp] theorem degreePrefixSum_zero {n : ℕ} (x : Fin n → ℕ) :
    degreePrefixSum x 0 = 0 := by simp [degreePrefixSum_def]

theorem degreePrefixSum_self {n : ℕ} (x : Fin n → ℕ) :
    degreePrefixSum x n = ∑ i : Fin n, x i := by
  rw [degreePrefixSum_def]; congr 1; ext i; simp

/-- Structural prefix deficit $D_k = k n - k^2 / 2 - S_k$ of a sequence `x : Fin n → ℕ`. -/
noncomputable def prefixDeficit {n : ℕ} (x : Fin n → ℕ) (k : ℕ) : ℝ :=
  (k : ℝ) * (n : ℝ) - (k : ℝ) ^ 2 / 2 - (degreePrefixSum x k : ℝ)

/-- Definitional unfolding of `prefixDeficit`. -/
lemma prefixDeficit_def {n : ℕ} (x : Fin n → ℕ) (k : ℕ) :
    prefixDeficit x k =
      (k : ℝ) * (n : ℝ) - (k : ℝ) ^ 2 / 2 - (degreePrefixSum x k : ℝ) := by rfl

@[simp] theorem prefixDeficit_zero {n : ℕ} (x : Fin n → ℕ) :
    prefixDeficit x 0 = 0 := by simp [prefixDeficit_def]

/-- Number of missing forward arcs directed from `{i : Fin n | i.val < k}` to
`{i : Fin n | k ≤ i.val}` in a digraph `G` on `Fin n`. -/
noncomputable def missingForwardCut {n : ℕ} (G : Digraph (Fin n)) (k : ℕ) : ℕ := by
  classical exact
    #{p ∈ (Finset.univ.filter fun i : Fin n ↦ i.val < k) ×ˢ
        (Finset.univ.filter fun i : Fin n ↦ k ≤ i.val) | ¬ G.Adj p.1 p.2}

/-- Definitional characterization of `missingForwardCut` on decidable adjacency relations. -/
theorem missingForwardCut_eq_card_filter {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) :
    missingForwardCut G k =
      #{p ∈ (Finset.univ.filter fun i : Fin n ↦ i.val < k) ×ˢ
          (Finset.univ.filter fun i : Fin n ↦ k ≤ i.val) | ¬ G.Adj p.1 p.2} := by
  rw [missingForwardCut]; congr

@[simp] theorem missingForwardCut_self {n : ℕ} (G : Digraph (Fin n)) :
    missingForwardCut G n = 0 := by
  classical
  rw [missingForwardCut_eq_card_filter]
  have hemp : (Finset.univ.filter fun i : Fin n ↦ n ≤ i.val) = ∅ := by
    ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_le]; exact i.isLt
  simp [hemp]

private lemma card_fin_val_lt {n k : ℕ} (hk : k ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.val < k) = k := by
  have hbij : #(Finset.univ.filter fun i : Fin n ↦ i.val < k) = #(Finset.univ : Finset (Fin k)) :=
    Finset.card_bij (fun i hi ↦ ⟨i.val, (mem_filter.mp hi).2⟩) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.val, j.isLt.trans_le hk⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩)
  rw [hbij, card_univ, Fintype.card_fin]

private lemma card_fin_val_ge {n k : ℕ} (hk : k ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ k ≤ i.val) = n - k := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ i.val < k)
  have hcongr : (Finset.univ.filter fun i : Fin n ↦ ¬ i.val < k) =
      Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val) := by ext i; simp
  rw [card_fin_val_lt hk, hcongr, card_univ, Fintype.card_fin] at hpart; omega

/-- Exact natural-number prefix-sum majorization inequality for loopless $\vec{C}_3$-free digraphs
on `Fin n`: for every `k ≤ n`,
`2 * degreePrefixSum G.outDegree k + 2 * missingForwardCut G k ≤ 2 * k * n - k ^ 2`. -/
theorem two_mul_degreePrefixSum_add_missingForwardCut_le {n : ℕ} {G : Digraph (Fin n)}
    (hloop : G.IsLoopless) (hfree : (Digraph.directedCycle 3).IsFree G) {k : ℕ} (hk : k ≤ n) :
    2 * degreePrefixSum G.outDegree k + 2 * missingForwardCut G k ≤ 2 * k * n - k ^ 2 := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < k)
  let B : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val)
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ hlt hge ↦ by omega
  have hunion : A ∪ B = Finset.univ := by
    ext i
    simp only [mem_union, mem_univ, iff_true]
    exact (lt_or_ge i.val k).imp (fun h ↦ mem_filter.mpr ⟨mem_univ i, h⟩)
      (fun h ↦ mem_filter.mpr ⟨mem_univ i, h⟩)
  have hS : degreePrefixSum G.outDegree k = G.arcCountBetween A A + G.arcCountBetween A B := by
    rw [degreePrefixSum_def, ← G.arcCountBetween_univ_right A, ← hunion,
      arcCountBetween_union_right G A hdisj]
  have hAA : 2 * G.arcCountBetween A A ≤ k ^ 2 := by
    simpa [A, card_fin_val_lt hk] using
      two_mul_arcCountBetween_self_le_sq_of_isFree_directedCycle_three hloop hfree A
  have hAB : G.arcCountBetween A B + missingForwardCut G k = k * (n - k) := by
    rw [G.arcCountBetween_eq_card_filter, missingForwardCut_eq_card_filter]
    change #{p ∈ A ×ˢ B | G.Adj p.1 p.2} + #{p ∈ A ×ˢ B | ¬ G.Adj p.1 p.2} = k * (n - k)
    rw [Finset.card_filter_add_card_filter_not, card_product, card_fin_val_lt hk,
      card_fin_val_ge hk]
  have hid : k ^ 2 + 2 * (k * (n - k)) = 2 * k * n - k ^ 2 := by
    obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, by omega⟩
    rw [show k + r - k = r by omega]
    have hmul : 2 * k * (k + r) = (k ^ 2 + 2 * (k * r)) + k ^ 2 := by ring
    rw [hmul, Nat.add_sub_cancel]
  calc
    2 * degreePrefixSum G.outDegree k + 2 * missingForwardCut G k
        = 2 * G.arcCountBetween A A + 2 * (G.arcCountBetween A B + missingForwardCut G k) := by
          rw [hS]; ring
    _ ≤ k ^ 2 + 2 * (k * (n - k)) := by omega
    _ = 2 * k * n - k ^ 2 := hid

/-- In any loopless $\vec{C}_3$-free digraph `G` on `Fin n`, `(missingForwardCut G k : ℝ) ≤
prefixDeficit G.outDegree k` for all `k ≤ n`. -/
theorem missingForwardCut_le_prefixDeficit {n : ℕ} {G : Digraph (Fin n)}
    (hloop : G.IsLoopless) (hfree : (Digraph.directedCycle 3).IsFree G) {k : ℕ} (hk : k ≤ n) :
    (missingForwardCut G k : ℝ) ≤ prefixDeficit G.outDegree k := by
  have hnat := two_mul_degreePrefixSum_add_missingForwardCut_le hloop hfree hk
  have hsq_le : k ^ 2 ≤ 2 * k * n := by
    calc
      k ^ 2 = k * k := sq k
      _ ≤ k * n := Nat.mul_le_mul_left k hk
      _ ≤ 2 * (k * n) := Nat.le_mul_of_pos_left _ (by decide)
      _ = 2 * k * n := by ring
  have hreal : (2 * degreePrefixSum G.outDegree k + 2 * missingForwardCut G k : ℝ) ≤
      ((2 * k * n - k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_sub hsq_le] at hreal; push_cast at hreal; rw [prefixDeficit_def]; linarith

/-- In any loopless $\vec{C}_3$-free digraph `G` on `Fin n`, `0 ≤ prefixDeficit G.outDegree k` for
all `k ≤ n`. -/
theorem prefixDeficit_nonneg {n : ℕ} {G : Digraph (Fin n)}
    (hloop : G.IsLoopless) (hfree : (Digraph.directedCycle 3).IsFree G) {k : ℕ} (hk : k ≤ n) :
    0 ≤ prefixDeficit G.outDegree k :=
  (Nat.cast_nonneg _).trans (missingForwardCut_le_prefixDeficit hloop hfree hk)

/-- Parity sharpening of `prefixDeficit_nonneg`: for every odd `k ≤ n` (`k % 2 = 1`),
`2 * k * n - k ^ 2` is odd while `2 * S_k` is even, forcing `1 / 2 ≤ prefixDeficit G.outDegree k`.
-/
theorem half_le_prefixDeficit_of_odd {n : ℕ} {G : Digraph (Fin n)}
    (hloop : G.IsLoopless) (hfree : (Digraph.directedCycle 3).IsFree G)
    {k : ℕ} (hk : k ≤ n) (hodd : k % 2 = 1) :
    (1 / 2 : ℝ) ≤ prefixDeficit G.outDegree k := by
  have hnat := two_mul_degreePrefixSum_add_missingForwardCut_le hloop hfree hk
  let j : ℕ := k / 2
  have hkj : k = 2 * j + 1 := by omega
  let r : ℕ := n - k
  have hnr : n = k + r := by omega
  have hrhs_odd : 2 * k * n - k ^ 2 = 2 * (2 * j ^ 2 + 2 * j + k * r) + 1 := by
    have hmul : 2 * k * n = (2 * (2 * j ^ 2 + 2 * j + k * r) + 1) + k ^ 2 := by
      rw [hnr, hkj]; ring
    rw [hmul, Nat.add_sub_cancel]
  have hstrict : 2 * degreePrefixSum G.outDegree k + 1 ≤ 2 * k * n - k ^ 2 := by
    rw [hrhs_odd] at hnat ⊢; omega
  have hsq_le : k ^ 2 ≤ 2 * k * n := by omega
  have hreal : (2 * degreePrefixSum G.outDegree k + 1 : ℝ) ≤ ((2 * k * n - k ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hstrict
  rw [Nat.cast_sub hsq_le] at hreal; push_cast at hreal; rw [prefixDeficit_def]; linarith

private lemma sum_shifted_half_sq (n : ℕ) :
    (∑ i ∈ Finset.range n, ((n : ℝ) - (i : ℝ) - 1 / 2) ^ 2) =
      (n : ℝ) ^ 3 / 3 - (n : ℝ) / 12 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hshift :
        (∑ i ∈ Finset.range m, ((m + 1 : ℝ) - ((i + 1 : ℕ) : ℝ) - 1 / 2) ^ 2) =
          ∑ i ∈ Finset.range m, ((m : ℝ) - (i : ℝ) - 1 / 2) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    push_cast at hshift ⊢; rw [hshift, ih]; ring

private lemma sum_shifted_half_prefix (n k : ℕ) :
    (∑ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ) - 1 / 2)) =
      (k : ℝ) * (n : ℝ) - (k : ℝ) ^ 2 / 2 := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_mul_shifted_half_eq {n : ℕ} (hn : 1 ≤ n) (z : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, ((n : ℝ) - (i : ℝ) - 1 / 2) * z i) =
      (∑ i ∈ Finset.range (n - 1), ∑ j ∈ Finset.range (i + 1), z j) +
        (1 / 2) * (∑ j ∈ Finset.range n, z j) := by
  let y : ℕ → ℝ := fun k ↦ (n : ℝ) - (k : ℝ) - 1 / 2
  let Z : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, z j
  have hstep : ∀ i : ℕ, y i * z i = Z (i + 1) + (y (i + 1) * Z (i + 1) - y i * Z i) := fun i ↦ by
    have hy : y (i + 1) = y i - 1 := by dsimp [y]; push_cast; ring
    have hZ : Z (i + 1) = Z i + z i := Finset.sum_range_succ z i
    rw [hy, hZ]; ring
  calc
    (∑ i ∈ Finset.range n, y i * z i)
        = ∑ i ∈ Finset.range n, (Z (i + 1) + (y (i + 1) * Z (i + 1) - y i * Z i)) :=
          Finset.sum_congr rfl fun i _ ↦ hstep i
    _ = (∑ i ∈ Finset.range n, Z (i + 1)) +
          ∑ i ∈ Finset.range n, (y (i + 1) * Z (i + 1) - y i * Z i) := Finset.sum_add_distrib
    _ = (∑ i ∈ Finset.range n, Z (i + 1)) + (y n * Z n - y 0 * Z 0) := by
          rw [Finset.sum_range_sub (fun i ↦ y i * Z i) n]
    _ = (∑ i ∈ Finset.range (n - 1), Z (i + 1)) + (1 / 2) * Z n := by
          have hn' : n = n - 1 + 1 := by omega
          conv_lhs => lhs; rw [hn', Finset.sum_range_succ]
          have hZ0 : Z 0 = 0 := by simp [Z]
          have hyn : y n = -(1 / 2) := by dsimp [y]; ring
          rw [show n - 1 + 1 = n by omega, hZ0, hyn]; ring

/-- **Exact double-summation-by-parts identity** for any sequence `x : Fin n → ℕ` (`1 ≤ n`),
expressing `∑ i, (x i : ℝ) ^ 2` in terms of `prefixDeficit x k`:
$$\sum_{i < n} x_i^2 = \frac{n^3}{3} - \frac{n}{12}
  - \sum_{k=1}^{n-1} D_k (1 + x_{k-1} - x_k) - D_n \left(\frac{1}{2} + x_{n-1}\right).$$ -/
theorem sum_sq_eq_cubic_sub_prefixDeficit {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ) :
    (∑ i : Fin n, (x i : ℝ) ^ 2) =
      (n : ℝ) ^ 3 / 3 - (n : ℝ) / 12 -
        (∑ k ∈ (Finset.Ico 1 n).attach,
          prefixDeficit x k.1 *
            (1 + (x ⟨k.1 - 1, by have := (mem_Ico.mp k.2).2; omega⟩ : ℝ) -
              (x ⟨k.1, (mem_Ico.mp k.2).2⟩ : ℝ))) -
        prefixDeficit x n * (1 / 2 + (x ⟨n - 1, by omega⟩ : ℝ)) := by
  let xExt : ℕ → ℝ := fun i ↦ if h : i < n then (x ⟨i, h⟩ : ℝ) else 0
  let S : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, xExt i
  let M : ℕ → ℝ := fun k ↦ (k : ℝ) * (n : ℝ) - (k : ℝ) ^ 2 / 2
  let D : ℕ → ℝ := fun k ↦ M k - S k
  let y : ℕ → ℝ := fun k ↦ (n : ℝ) - (k : ℝ) - 1 / 2
  have hxExt_n : xExt n = 0 := by simp [xExt]
  have hS_eq : ∀ {k : ℕ}, k ≤ n → S k = (degreePrefixSum x k : ℝ) := fun {k} hk ↦ by
    rw [degreePrefixSum_def, Nat.cast_sum]
    exact (Finset.sum_bij (fun (i : Fin n) _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
      (fun i _ ↦ by simp [xExt, i.isLt])).symm
  have hD_eq : ∀ {k : ℕ}, k ≤ n → D k = prefixDeficit x k := fun hk ↦ by
    rw [prefixDeficit_def, ← hS_eq hk]
  have hlhs : (∑ i : Fin n, (x i : ℝ) ^ 2) = ∑ i ∈ Finset.range n, (xExt i) ^ 2 := by
    have hval : ∀ i : Fin n, (x i : ℝ) ^ 2 = xExt i.val ^ 2 := fun i ↦ by simp [xExt, i.isLt]
    simp_rw [hval]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ xExt j ^ 2) n
  have hab1 : (∑ i ∈ Finset.range n, (xExt i) ^ 2) =
      ∑ i ∈ Finset.range n, S (i + 1) * (xExt i - xExt (i + 1)) := by
    have hcongr : (∑ i ∈ Finset.range n, S (i + 1) * (xExt i - xExt (i + 1))) =
        ∑ i ∈ Finset.range n, ((xExt i) ^ 2 - (S (i + 1) * xExt (i + 1) - S i * xExt i)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hSi : S (i + 1) = S i + xExt i := Finset.sum_range_succ xExt i
        rw [hSi]; ring
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_range_sub (fun i ↦ S i * xExt i) n]
    have hS0 : S 0 = 0 := by simp [S]
    rw [hxExt_n, hS0]; ring
  have hab2 : (∑ i ∈ Finset.range n, M (i + 1) * (xExt i - xExt (i + 1))) =
      ∑ i ∈ Finset.range n, y i * xExt i := by
    have hcongr : (∑ i ∈ Finset.range n, M (i + 1) * (xExt i - xExt (i + 1))) =
        ∑ i ∈ Finset.range n, (y i * xExt i - (M (i + 1) * xExt (i + 1) - M i * xExt i)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hMi : M (i + 1) - M i = y i := by dsimp [M, y]; push_cast; ring
        rw [← hMi]; ring
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_range_sub (fun i ↦ M i * xExt i) n]
    have hM0 : M 0 = 0 := by simp [M]
    rw [hxExt_n, hM0]; ring
  have hyx : (∑ i ∈ Finset.range n, y i * xExt i) =
      (n : ℝ) ^ 3 / 3 - (n : ℝ) / 12 -
        (∑ i ∈ Finset.range (n - 1), D (i + 1)) - (1 / 2) * D n := by
    have h1 := sum_mul_shifted_half_eq hn xExt
    have h2 := sum_mul_shifted_half_eq hn (fun j ↦ (n : ℝ) - (j : ℝ) - 1 / 2)
    simp_rw [← sq, sum_shifted_half_prefix] at h2
    rw [sum_shifted_half_sq] at h2
    change (∑ i ∈ Finset.range n, y i * xExt i) =
      (∑ i ∈ Finset.range (n - 1), S (i + 1)) + (1 / 2) * S n at h1
    change (n : ℝ) ^ 3 / 3 - (n : ℝ) / 12 =
      (∑ i ∈ Finset.range (n - 1), M (i + 1)) + (1 / 2) * M n at h2
    have hSD : (∑ i ∈ Finset.range (n - 1), S (i + 1)) =
        (∑ i ∈ Finset.range (n - 1), M (i + 1)) - ∑ i ∈ Finset.range (n - 1), D (i + 1) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [D]; ring
    have hSn : S n = M n - D n := by dsimp [D]; ring
    linarith
  have hDsplit : (∑ i ∈ Finset.range n, D (i + 1) * (xExt i - xExt (i + 1))) =
      (∑ i ∈ Finset.range (n - 1), D (i + 1) * (xExt i - xExt (i + 1))) +
        D n * xExt (n - 1) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, Finset.sum_range_succ]
    rw [show n - 1 + 1 = n by omega, hxExt_n, sub_zero]
  have hSMD : (∑ i ∈ Finset.range n, S (i + 1) * (xExt i - xExt (i + 1))) =
      (∑ i ∈ Finset.range n, M (i + 1) * (xExt i - xExt (i + 1))) -
        ∑ i ∈ Finset.range n, D (i + 1) * (xExt i - xExt (i + 1)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [D]; ring
  have hIco :
      (∑ k ∈ (Finset.Ico 1 n).attach,
        prefixDeficit x k.1 *
          (1 + (x ⟨k.1 - 1, by have := (mem_Ico.mp k.2).2; omega⟩ : ℝ) -
            (x ⟨k.1, (mem_Ico.mp k.2).2⟩ : ℝ))) =
      (∑ i ∈ Finset.range (n - 1), D (i + 1)) +
        ∑ i ∈ Finset.range (n - 1), D (i + 1) * (xExt i - xExt (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun k _ ↦ k.1 - 1)
      (fun k _ ↦ by obtain ⟨_, h2⟩ := Finset.mem_Ico.mp k.2; exact Finset.mem_range.mpr (by omega))
      (fun k₁ _ k₂ _ h ↦ by
        have h1 := (Finset.mem_Ico.mp k₁.2).1; have h2 := (Finset.mem_Ico.mp k₂.2).1
        exact Subtype.ext (by omega))
      (fun i hi ↦ by
        have hi_lt : i < n - 1 := Finset.mem_range.mp hi
        exact ⟨⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, Finset.mem_attach _ _, rfl⟩)
      (fun k _ ↦ by
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp k.2
        have hsub : k.1 - 1 + 1 = k.1 := by omega
        have hD1 : prefixDeficit x k.1 = D (k.1 - 1 + 1) := by
          rw [hsub, ← hD_eq (le_of_lt hk2)]
        have hx0 : (x ⟨k.1 - 1, by omega⟩ : ℝ) = xExt (k.1 - 1) := by
          simp [xExt, show k.1 - 1 < n by omega]
        have hx1 : (x ⟨k.1, hk2⟩ : ℝ) = xExt (k.1 - 1 + 1) := by simp [xExt, hsub, hk2]
        rw [hD1, hx0, hx1]; ring)
  have hlast : prefixDeficit x n * (1 / 2 + (x ⟨n - 1, by omega⟩ : ℝ)) =
      (1 / 2) * D n + D n * xExt (n - 1) := by
    rw [← hD_eq le_rfl]
    have hxn1 : xExt (n - 1) = (x ⟨n - 1, by omega⟩ : ℝ) := by
      simp [xExt, show n - 1 < n by omega]
    rw [hxn1]; ring
  rw [hlhs, hab1, hSMD, hab2, hyx, hDsplit, hIco, hlast]; ring

/-- **Exact telescoping identity for `outDegreeSqSum D`**: for any finite digraph `D` on `V` and
any bijection `σ : Fin n ≃ V` (`1 ≤ n`), `(outDegreeSqSum D : ℝ)` expands via
`prefixDeficit (fun i ↦ D.outDegree (σ i))`. -/
theorem outDegreeSqSum_eq_cubic_sub_prefixDeficit {V : Type*} [Fintype V] {n : ℕ} (hn : 1 ≤ n)
    (D : Digraph V) (σ : Fin n ≃ V) :
    (outDegreeSqSum D : ℝ) =
      (n : ℝ) ^ 3 / 3 - (n : ℝ) / 12 -
        (∑ k ∈ (Finset.Ico 1 n).attach,
          prefixDeficit (fun i ↦ D.outDegree (σ i)) k.1 *
            (1 + (D.outDegree (σ ⟨k.1 - 1, by have := (mem_Ico.mp k.2).2; omega⟩) : ℝ) -
              (D.outDegree (σ ⟨k.1, (mem_Ico.mp k.2).2⟩) : ℝ))) -
        prefixDeficit (fun i ↦ D.outDegree (σ i)) n *
          (1 / 2 + (D.outDegree (σ ⟨n - 1, by omega⟩) : ℝ)) := by
  have hsum : (outDegreeSqSum D : ℝ) = ∑ i : Fin n, (D.outDegree (σ i) : ℝ) ^ 2 := by
    rw [outDegreeSqSum_def]; push_cast
    exact (σ.sum_comp (fun v ↦ (D.outDegree v : ℝ) ^ 2)).symm
  rw [hsum, sum_sq_eq_cubic_sub_prefixDeficit hn (fun i ↦ D.outDegree (σ i))]

private lemma deficit_linear_comb_le_of_antitone {n : ℕ} {G : Digraph (Fin n)} (hn : 1 ≤ n)
    (hloop : G.IsLoopless) (hfree : (Digraph.directedCycle 3).IsFree G)
    (hanti : Antitone G.outDegree) :
    (∑ k ∈ Finset.Ico 1 n, prefixDeficit G.outDegree k) +
        (1 / 2) * prefixDeficit G.outDegree n ≤
      (n : ℝ) ^ 3 / 3 - (n : ℝ) / 12 - (outDegreeSqSum G : ℝ) := by
  have hid := outDegreeSqSum_eq_cubic_sub_prefixDeficit hn G (Equiv.refl (Fin n))
  simp only [Equiv.refl_apply] at hid
  have hsum_le :
      (∑ k ∈ Finset.Ico 1 n, prefixDeficit G.outDegree k) ≤
        ∑ k ∈ (Finset.Ico 1 n).attach,
          prefixDeficit G.outDegree k.1 *
            (1 + (G.outDegree ⟨k.1 - 1, by have := (mem_Ico.mp k.2).2; omega⟩ : ℝ) -
              (G.outDegree ⟨k.1, (mem_Ico.mp k.2).2⟩ : ℝ)) := by
    rw [← Finset.sum_attach (Finset.Ico 1 n) (fun k ↦ prefixDeficit G.outDegree k)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp k.2
    have hD_nn : 0 ≤ prefixDeficit G.outDegree k.1 :=
      prefixDeficit_nonneg hloop hfree (le_of_lt hk2)
    have hdeg_le : G.outDegree ⟨k.1, hk2⟩ ≤ G.outDegree ⟨k.1 - 1, by omega⟩ :=
      hanti (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
    have hdeg_real : (G.outDegree ⟨k.1, hk2⟩ : ℝ) ≤ (G.outDegree ⟨k.1 - 1, by omega⟩ : ℝ) := by
      exact_mod_cast hdeg_le
    nlinarith
  have hlast_le : (1 / 2) * prefixDeficit G.outDegree n ≤
      prefixDeficit G.outDegree n * (1 / 2 + (G.outDegree ⟨n - 1, by omega⟩ : ℝ)) := by
    have hDn_nn : 0 ≤ prefixDeficit G.outDegree n := prefixDeficit_nonneg hloop hfree le_rfl
    have hdeg_nn : (0 : ℝ) ≤ (G.outDegree ⟨n - 1, by omega⟩ : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith

/-- **Exact $L_2$ out-degree bound for loopless $\vec{C}_3$-free digraphs**: every finite loopless
$\vec{C}_3$-free digraph `D` on `V` satisfies `3 * outDegreeSqSum D ≤ |V| ^ 3 - |V|`. -/
theorem three_mul_outDegreeSqSum_le_cube_sub_of_isFree_directedCycle_three
    {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hfree : (Digraph.directedCycle 3).IsFree D) :
    3 * outDegreeSqSum D ≤ Fintype.card V ^ 3 - Fintype.card V := by
  obtain ⟨n, hcard⟩ : ∃ n, Fintype.card V = n := ⟨Fintype.card V, rfl⟩
  rw [hcard]
  by_cases hn0 : n = 0
  · subst hn0
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    simp [outDegreeSqSum_isEmpty]
  have hn : 1 ≤ n := by omega
  obtain ⟨σ, hanti_D⟩ := exists_equiv_fin_antitone_outDegree hcard D
  let G : Digraph (Fin n) := comapEquiv σ D
  let φ : G.Iso D := isoComapEquiv σ D
  have hGloop : G.IsLoopless := (isLoopless_comapEquiv_iff σ D).mpr hloop
  have hGfree : (Digraph.directedCycle 3).IsFree G := by
    rw [Digraph.isFree_iff] at hfree ⊢; rwa [φ.containsCopy_iff_right]
  have houtG : ∀ i : Fin n, G.outDegree i = D.outDegree (σ i) := fun i ↦ by
    rw [← isoComapEquiv_apply σ D i]
    exact (φ.outDegree_eq i).symm
  have hanti : Antitone G.outDegree := fun i j hij ↦ by rw [houtG i, houtG j]; exact hanti_D hij
  have hsqG : outDegreeSqSum D = outDegreeSqSum G := (outDegreeSqSum_iso_eq φ).symm
  have hdef_le := deficit_linear_comb_le_of_antitone hn hGloop hGfree hanti
  let oddEmb : ℕ ↪ ℕ := ⟨fun j ↦ 2 * j + 1, fun a b h ↦ by dsimp at h; omega⟩
  have hsub_odd : (Finset.range (n / 2)).map oddEmb ⊆ Finset.Ico 1 n := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
    have hj_lt : j < n / 2 := Finset.mem_range.mp hj
    change 2 * j + 1 ∈ Finset.Ico 1 n
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hsum_odd : ((n / 2 : ℕ) : ℝ) / 2 ≤ ∑ k ∈ Finset.Ico 1 n, prefixDeficit G.outDegree k := by
    calc
      ((n / 2 : ℕ) : ℝ) / 2
          = ∑ _j ∈ Finset.range (n / 2), (1 / 2 : ℝ) := by simp; ring
      _ ≤ ∑ j ∈ Finset.range (n / 2), prefixDeficit G.outDegree (oddEmb j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < n / 2 := Finset.mem_range.mp hj
          change (1 / 2 : ℝ) ≤ prefixDeficit G.outDegree (2 * j + 1)
          exact half_le_prefixDeficit_of_odd hGloop hGfree (by omega) (by omega)
      _ = ∑ k ∈ (Finset.range (n / 2)).map oddEmb, prefixDeficit G.outDegree k :=
          (Finset.sum_map _ _ _).symm
      _ ≤ ∑ k ∈ Finset.Ico 1 n, prefixDeficit G.outDegree k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_odd fun k hk _ ↦
            prefixDeficit_nonneg hGloop hGfree (le_of_lt (Finset.mem_Ico.mp hk).2)
  have hquarter : (n : ℝ) / 4 ≤
      (∑ k ∈ Finset.Ico 1 n, prefixDeficit G.outDegree k) +
        (1 / 2) * prefixDeficit G.outDegree n := by
    rcases Nat.even_or_odd' n with ⟨q, hnq | hnq⟩
    · have hdiv : n / 2 = q := by omega
      have hDn_nn : 0 ≤ prefixDeficit G.outDegree n := prefixDeficit_nonneg hGloop hGfree le_rfl
      have hn_cast : (n : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hnq
      rw [hdiv] at hsum_odd; linarith
    · have hdiv : n / 2 = q := by omega
      have hDn_odd : (1 / 2 : ℝ) ≤ prefixDeficit G.outDegree n :=
        half_le_prefixDeficit_of_odd hGloop hGfree le_rfl (by omega)
      have hn_cast : (n : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hnq
      rw [hdiv] at hsum_odd; linarith
  have hreal_bound : 3 * (outDegreeSqSum D : ℝ) ≤ (n : ℝ) ^ 3 - (n : ℝ) := by
    rw [hsqG]; linarith
  have hn_le : n ≤ n ^ 3 := Nat.le_self_pow (by decide) n
  have hcast : (3 * outDegreeSqSum D : ℝ) ≤ ((n ^ 3 - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn_le]; push_cast; exact hreal_bound
  exact_mod_cast hcast

/-- Real-cast form of `three_mul_outDegreeSqSum_le_cube_sub_of_isFree_directedCycle_three`. -/
theorem outDegreeSqSum_le_cube_sub_div_three_real {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hfree : (Digraph.directedCycle 3).IsFree D) :
    (outDegreeSqSum D : ℝ) ≤ ((Fintype.card V : ℝ) ^ 3 - (Fintype.card V : ℝ)) / 3 := by
  have hn_le : Fintype.card V ≤ Fintype.card V ^ 3 := Nat.le_self_pow (by decide) _
  have hnat : (3 * outDegreeSqSum D : ℝ) ≤
      ((Fintype.card V ^ 3 - Fintype.card V : ℕ) : ℝ) := by
    exact_mod_cast three_mul_outDegreeSqSum_le_cube_sub_of_isFree_directedCycle_three hloop hfree
  rw [Nat.cast_sub hn_le] at hnat; push_cast at hnat; linarith

/-- **Exact $L_2$ Turán number of $\vec{C}_3$**: for every `n : ℕ`,
`exL2Out n (Digraph.directedCycle 3)` is achieved by `orderedDigonChain n`. -/
theorem exL2Out_directedCycle_three (n : ℕ) :
    exL2Out n (Digraph.directedCycle 3) = outDegreeSqSum (orderedDigonChain n) := by
  refine exL2Out_eq_of_isLoopless_of_isFree_of_le
    (isLoopless_orderedDigonChain n) (isFree_directedCycle_three_orderedDigonChain n) rfl ?_
  intro D hD hfree
  have h1 := three_mul_outDegreeSqSum_le_cube_sub_of_isFree_directedCycle_three hD hfree
  rw [Fintype.card_fin] at h1
  have h2 : 3 * outDegreeSqSum (orderedDigonChain n) = n ^ 3 - n := by
    rw [outDegreeSqSum_def, sum_sq_outDegree_orderedDigonChain]
  omega

/-- Closed-form polynomial evaluation `3 * exL2Out n (Digraph.directedCycle 3) = n ^ 3 - n`. -/
theorem three_mul_exL2Out_directedCycle_three (n : ℕ) :
    3 * exL2Out n (Digraph.directedCycle 3) = n ^ 3 - n := by
  rw [exL2Out_directedCycle_three, outDegreeSqSum_def, sum_sq_outDegree_orderedDigonChain]

private lemma two_mul_cube_mul_density_le_aux {C : Type*} [Fintype C] (P : Palette C) :
    2 * (Fintype.card C : ℝ) ^ 3 * P.density ≤
      (outDegreeSqSum P.leftAuxDigraph.reverse : ℝ) +
        (outDegreeSqSum P.rightAuxDigraph : ℝ) := by
  by_cases h0 : Fintype.card C = 0
  · have hlhs0 : 2 * (Fintype.card C : ℝ) ^ 3 * P.density = 0 := by rw [h0]; simp
    rw [hlhs0]; positivity
  have hpos : (0 : ℝ) < (Fintype.card C : ℝ) ^ 3 := by positivity
  have hmul : P.density * (Fintype.card C : ℝ) ^ 3 ≤
      ∑ y : C, (P.leftAuxDigraph.inDegree y : ℝ) * (P.rightAuxDigraph.outDegree y : ℝ) :=
    (le_div_iff₀ hpos).mp P.density_le_sum_inDegree_mul_outDegree
  have hsq : 2 * ∑ y : C, (P.leftAuxDigraph.inDegree y : ℝ) * (P.rightAuxDigraph.outDegree y : ℝ) ≤
      ∑ y : C, ((P.leftAuxDigraph.reverse.outDegree y : ℝ) ^ 2 +
        (P.rightAuxDigraph.outDegree y : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [P.leftAuxDigraph.outDegree_reverse]
    nlinarith [sq_nonneg
      ((P.leftAuxDigraph.inDegree y : ℝ) - (P.rightAuxDigraph.outDegree y : ℝ))]
  rw [Finset.sum_add_distrib] at hsq
  have hl : (outDegreeSqSum P.leftAuxDigraph.reverse : ℝ) =
      ∑ y : C, (P.leftAuxDigraph.reverse.outDegree y : ℝ) ^ 2 := by
    rw [outDegreeSqSum_def]; push_cast; rfl
  have hr : (outDegreeSqSum P.rightAuxDigraph : ℝ) =
      ∑ y : C, (P.rightAuxDigraph.outDegree y : ℝ) ^ 2 := by
    rw [outDegreeSqSum_def]; push_cast; rfl
  linarith

/-- **Exact maximum density of $(P_L, P_R)$-avoiding palettes**: every finite nonempty palette `P`
avoiding `leftTrianglePalette` and `rightTrianglePalette` satisfies
`P.density ≤ 1 / 3 - 1 / (3 * |C| ^ 2)` (attained by `digonChainPalette m`). -/
theorem density_le_of_avoids_trianglePalettes {C : Type*} [Fintype C] [Nonempty C]
    {P : Palette C} (hl : P.Avoids leftTrianglePalette) (hr : P.Avoids rightTrianglePalette) :
    P.density ≤ 1 / 3 - 1 / (3 * (Fintype.card C : ℝ) ^ 2) := by
  obtain ⟨hl_loop, hl_free⟩ := (avoids_leftTrianglePalette_iff P).mp hl
  obtain ⟨hr_loop, hr_free⟩ := (avoids_rightTrianglePalette_iff P).mp hr
  have hl_rev_loop : P.leftAuxDigraph.reverse.IsLoopless :=
    Digraph.isLoopless_reverse_iff.mpr hl_loop
  have hl_rev_free : (Digraph.directedCycle 3).IsFree P.leftAuxDigraph.reverse :=
    isFree_directedCycle_three_reverse_iff.mpr hl_free
  have hbound_l := outDegreeSqSum_le_cube_sub_div_three_real hl_rev_loop hl_rev_free
  have hbound_r := outDegreeSqSum_le_cube_sub_div_three_real hr_loop hr_free
  have h2 := two_mul_cube_mul_density_le_aux P
  have hm_pos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm_ne : (Fintype.card C : ℝ) ≠ 0 := hm_pos.ne'
  have hdiv : P.density ≤
      ((Fintype.card C : ℝ) ^ 3 - (Fintype.card C : ℝ)) / (3 * (Fintype.card C : ℝ) ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsimp : ((Fintype.card C : ℝ) ^ 3 - (Fintype.card C : ℝ)) /
      (3 * (Fintype.card C : ℝ) ^ 3) = 1 / 3 - 1 / (3 * (Fintype.card C : ℝ) ^ 2) := by
    field_simp [hm_ne]
  exact hdiv.trans_eq hsimp

end MajorizationAndExactExtrema

/-! ### 3. Quantitative Stability for $\vec{C}_3$-Free Digraphs -/

section DigraphStability

/-- Weighted double-counting identity for missing forward arcs on `Fin n`: summing
`p.2.val - p.1.val` over all missing forward arcs `(p.1, p.2)` (`p.1 < p.2`, `¬ G.Adj p.1 p.2`)
equals `∑ k ∈ Finset.Ico 1 n, missingForwardCut G k`. -/
theorem sum_dist_missing_forward_eq_sum_missingForwardCut {n : ℕ} (G : Digraph (Fin n))
    [DecidableRel G.Adj] :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ ¬ G.Adj p.1 p.2),
        (p.2.val - p.1.val)) =
      ∑ k ∈ Finset.Ico 1 n, missingForwardCut G k := by
  have hcut : ∀ k : ℕ, missingForwardCut G k =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ ¬ G.Adj p.1 p.2),
        if p.1.val < k ∧ k ≤ p.2.val then 1 else 0 := fun k ↦ by
    rw [missingForwardCut_eq_card_filter, Finset.sum_boole, Nat.cast_id]
    congr 1; ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_univ, true_and, Fin.lt_def]
    exact ⟨fun ⟨⟨hak, hkb⟩, hnadj⟩ ↦ ⟨⟨by omega, hnadj⟩, hak, hkb⟩,
      fun ⟨⟨_, hnadj⟩, hak, hkb⟩ ↦ ⟨⟨hak, hkb⟩, hnadj⟩⟩
  simp_rw [hcut]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hlt : p.1.val < p.2.val := Fin.lt_def.mp (mem_filter.mp hp).2.1
  have hb_lt : p.2.val < n := p.2.isLt
  rw [Finset.sum_boole, Nat.cast_id]
  have hfilt : ((Finset.Ico 1 n).filter fun k ↦ p.1.val < k ∧ k ≤ p.2.val) =
      Finset.Ico (p.1.val + 1) (p.2.val + 1) := by
    ext k; simp only [mem_filter, mem_Ico]; omega
  rw [hfilt, Nat.card_Ico]; omega

private lemma labeledEditDist_transitiveTournament_orderedDigonChain (n : ℕ) :
    labeledEditDist (transitiveTournament n) (orderedDigonChain n) = n / 2 := by
  rw [labeledEditDist_eq_card_filter]
  refine (Finset.card_bij
    (fun (j : Fin (n / 2)) _ ↦
      ((⟨2 * j.val + 1, by have := j.isLt; omega⟩ : Fin n),
        (⟨2 * j.val, by have := j.isLt; omega⟩ : Fin n)))
    (fun j _ ↦ by
      simp only [mem_filter, mem_univ, true_and, transitiveTournament_adj, orderedDigonChain_adj,
        Fin.lt_def, ne_eq, Fin.ext_iff]
      omega)
    (fun j₁ _ j₂ _ h ↦ by
      have h2 := congrArg Fin.val (Prod.mk.inj h).2
      dsimp at h2; exact Fin.ext (by omega))
    (fun ⟨u, v⟩ hp ↦ by
      have hp' := (mem_filter.mp hp).2
      simp only [transitiveTournament_adj, orderedDigonChain_adj, Fin.lt_def, ne_eq,
        Fin.ext_iff] at hp'
      have hu := u.isLt; have hv := v.isLt
      have hv_even : v.val = 2 * (v.val / 2) := by omega
      have hu_odd : u.val = 2 * (v.val / 2) + 1 := by omega
      refine ⟨⟨v.val / 2, by omega⟩, mem_univ _, ?_⟩
      exact Prod.ext (Fin.ext hu_odd.symm) (Fin.ext hv_even.symm))).symm.trans
    (by rw [card_univ, Fintype.card_fin])

private lemma labeledEditDist_orderedDigonChain_le_two_mul_missing_add_card
    {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hloop : G.IsLoopless) (hfree : (Digraph.directedCycle 3).IsFree G) :
    labeledEditDist G (orderedDigonChain n) ≤
      2 * #{p : Fin n × Fin n | p.1 < p.2 ∧ ¬ G.Adj p.1 p.2} + n := by
  let MF : Finset (Fin n × Fin n) := univ.filter fun p ↦ p.1 < p.2 ∧ ¬ G.Adj p.1 p.2
  let F : Finset (Fin n × Fin n) := univ.filter fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2
  let B : Finset (Fin n × Fin n) := univ.filter fun p ↦ p.2 < p.1 ∧ G.Adj p.1 p.2
  change labeledEditDist G (orderedDigonChain n) ≤ 2 * #MF + n
  have hTT_dist : labeledEditDist G (transitiveTournament n) = #MF + #B := by
    rw [labeledEditDist_eq_card_filter,
      ← card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1.1 h2.1)]
    congr 1; ext ⟨u, v⟩
    simp only [mem_filter, mem_union, mem_univ, true_and, transitiveTournament_adj]
    rcases lt_trichotomy u v with huv | rfl | hvu
    exacts [by simp [huv, lt_asymm huv], by simp [hloop.not_adj_self u],
      by simp [hvu, lt_asymm hvu]]
  have harc_FB : G.arcCount = #F + #B := by
    rw [G.arcCount_eq_card_filter,
      ← card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1.1 h2.1)]
    congr 1; ext ⟨u, v⟩
    simp only [mem_filter, mem_union, mem_univ, true_and]
    rcases lt_trichotomy u v with huv | rfl | hvu
    exacts [by simp [huv, lt_asymm huv], by simp [hloop.not_adj_self u],
      by simp [hvu, lt_asymm hvu]]
  have hFMF : #F + #MF = (transitiveTournament n).arcCount := by
    rw [(transitiveTournament n).arcCount_eq_card_filter,
      ← card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2)]
    congr 1; ext ⟨u, v⟩
    simp only [mem_filter, mem_union, mem_univ, true_and, transitiveTournament_adj]
    by_cases hadj : G.Adj u v <;> simp [hadj]
  have hchoose : 2 * (transitiveTournament n).arcCount = n ^ 2 - n := by
    rw [(isTournament_transitiveTournament n).arcCount_eq_choose_two, Fintype.card_fin,
      Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd,
      Nat.mul_sub_left_distrib, mul_one, sq]
  have harc_le : 2 * G.arcCount ≤ n ^ 2 := by
    simpa [Fintype.card_fin] using
      two_mul_arcCount_le_sq_of_isFree_directedCycle_three hloop hfree
  have hn_le_sq : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
  have htri := labeledEditDist_triangle G (transitiveTournament n) (orderedDigonChain n)
  rw [hTT_dist, labeledEditDist_transitiveTournament_orderedDigonChain] at htri
  omega

private lemma card_short_forward_pairs_le {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (#(Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ ((p.2.val - p.1.val : ℕ) : ℝ) < γ * (n : ℝ)) : ℝ) ≤
      γ * (n : ℝ) ^ 2 := by
  let S : Fin n → Finset (Fin n) := fun a ↦
    Finset.univ.filter fun b : Fin n ↦ a < b ∧ ((b.val - a.val : ℕ) : ℝ) < γ * (n : ℝ)
  have hcard_eq : #(Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ ((p.2.val - p.1.val : ℕ) : ℝ) < γ * (n : ℝ)) = ∑ a : Fin n, #(S a) := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun p hp ↦ by
        obtain ⟨hlt, hbd⟩ := (mem_filter.mp hp).2
        exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hlt, hbd⟩⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Sigma.mk.inj h).1 (eq_of_heq (Sigma.mk.inj h).2))
      (fun q hq ↦ by
        obtain ⟨_, hS⟩ := mem_sigma.mp hq
        obtain ⟨hlt, hbd⟩ := (mem_filter.mp hS).2
        exact ⟨(q.1, q.2), mem_filter.mpr ⟨mem_univ _, hlt, hbd⟩, rfl⟩)
  rw [hcard_eq, Nat.cast_sum]
  refine (Finset.sum_le_sum (g := fun _ ↦ γ * (n : ℝ)) fun a _ ↦ ?_).trans_eq
    (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  by_cases hne : (S a).Nonempty
  · let b₀ : Fin n := (S a).max' hne
    obtain ⟨_, hb₀_lt⟩ := (mem_filter.mp (Finset.max'_mem (S a) hne)).2
    have hinj : Set.InjOn Fin.val (S a : Set (Fin n)) := fun _ _ _ _ h ↦ Fin.ext h
    have hsub : (S a).image Fin.val ⊆ Finset.Ico (a.val + 1) (b₀.val + 1) := by
      intro k hk
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hk
      have hab : a.val < b.val := Fin.lt_def.mp (mem_filter.mp hb).2.1
      have hbb₀ : b.val ≤ b₀.val := Fin.le_iff_val_le_val.mp (Finset.le_max' (S a) b hb)
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have himg : #(S a) ≤ b₀.val - a.val := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (card_le_card hsub).trans_eq (by rw [Nat.card_Ico]; omega)
    exact (Nat.cast_le.mpr himg).trans hb₀_lt.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]; positivity

/-- **Quantitative $L_2$ stability for loopless $\vec{C}_3$-free digraphs (`Real.sqrt` form)**: if a
loopless $\vec{C}_3$-free digraph `D` on `n = Fintype.card V` vertices satisfies
`n ^ 3 / 3 - δ * n ^ 3 ≤ outDegreeSqSum D`, then
`(editDistIso D (orderedDigonChain n) : ℝ) ≤ 8 * Real.sqrt δ * n ^ 2`. -/
theorem editDistIso_orderedDigonChain_le_of_outDegreeSqSum_ge_sqrt
    {V : Type*} [Fintype V] {n : ℕ} (hn : Fintype.card V = n) {D : Digraph V} {δ : ℝ}
    (hloop : D.IsLoopless) (hfree : (Digraph.directedCycle 3).IsFree D)
    (hsum : (n : ℝ) ^ 3 / 3 - δ * (n : ℝ) ^ 3 ≤ (outDegreeSqSum D : ℝ)) :
    (editDistIso D (orderedDigonChain n) : ℝ) ≤ 8 * Real.sqrt δ * (n : ℝ) ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hle := editDistIso_le_card_sq D (orderedDigonChain 0)
    rw [hn] at hle
    simp [show editDistIso D (orderedDigonChain 0) = 0 by omega]
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hub := outDegreeSqSum_le_cube_sub_div_three_real hloop hfree
  rw [hn] at hub
  have hδ_mul : (n : ℝ) / 3 ≤ δ * (n : ℝ) ^ 3 := by linarith
  have hδ_ge : 1 / (3 * (n : ℝ) ^ 2) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hn_pos]
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_ge
  by_cases hlarge : 1 ≤ 2 * δ
  · have htriv : (editDistIso D (orderedDigonChain n) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hle := editDistIso_le_card_sq D (orderedDigonChain n)
      rw [hn] at hle; exact_mod_cast hle
    have h1_le : (1 : ℝ) ≤ 8 * Real.sqrt δ := by
      rw [← sq_le_sq₀ (by positivity) (by positivity)]
      have hsq : (8 * Real.sqrt δ) ^ 2 = 64 * (Real.sqrt δ) ^ 2 := by ring
      rw [hsq, Real.sq_sqrt hδ_pos.le]; linarith
    nlinarith [sq_nonneg (n : ℝ)]
  · push Not at hlarge
    classical
    obtain ⟨σ, hanti_D⟩ := exists_equiv_fin_antitone_outDegree hn D
    let G : Digraph (Fin n) := comapEquiv σ D
    let φ : G.Iso D := isoComapEquiv σ D
    have hGloop : G.IsLoopless := (isLoopless_comapEquiv_iff σ D).mpr hloop
    have hGfree : (Digraph.directedCycle 3).IsFree G := by
      rw [Digraph.isFree_iff] at hfree ⊢; rwa [φ.containsCopy_iff_right]
    have hanti : Antitone G.outDegree := fun i j hij ↦ by
      rw [(φ.outDegree_eq i).symm, (φ.outDegree_eq j).symm]
      change D.outDegree (isoComapEquiv σ D j) ≤ D.outDegree (isoComapEquiv σ D i)
      rw [isoComapEquiv_apply, isoComapEquiv_apply]
      exact hanti_D hij
    have hdef_le := deficit_linear_comb_le_of_antitone hn1 hGloop hGfree hanti
    have hDn_nn : 0 ≤ prefixDeficit G.outDegree n := prefixDeficit_nonneg hGloop hGfree le_rfl
    have hsum_D : (∑ k ∈ Finset.Ico 1 n, prefixDeficit G.outDegree k) ≤ δ * (n : ℝ) ^ 3 := by
      rw [outDegreeSqSum_iso_eq φ] at hdef_le; linarith
    have hweighted_missing :
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ ¬ G.Adj p.1 p.2),
            ((p.2.val - p.1.val : ℕ) : ℝ)) ≤ 2 * δ * (n : ℝ) ^ 3 := by
      have heq_real :
          (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ ¬ G.Adj p.1 p.2),
              ((p.2.val - p.1.val : ℕ) : ℝ)) =
            ∑ k ∈ Finset.Ico 1 n, (missingForwardCut G k : ℝ) := by
        exact_mod_cast sum_dist_missing_forward_eq_sum_missingForwardCut G
      rw [heq_real]
      have hle_D : (∑ k ∈ Finset.Ico 1 n, (missingForwardCut G k : ℝ)) ≤
          ∑ k ∈ Finset.Ico 1 n, prefixDeficit G.outDegree k :=
        Finset.sum_le_sum fun k hk ↦
          missingForwardCut_le_prefixDeficit hGloop hGfree (le_of_lt (Finset.mem_Ico.mp hk).2)
      linarith [pow_pos hn_pos 3]
    let γ : ℝ := Real.sqrt (2 * δ)
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by linarith)
    have hγ_sq : γ ^ 2 = 2 * δ := Real.sq_sqrt (by linarith)
    let Mset : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ ¬ G.Adj p.1 p.2)
    let Mlong : Finset (Fin n × Fin n) :=
      Mset.filter (fun p ↦ γ * (n : ℝ) ≤ ((p.2.val - p.1.val : ℕ) : ℝ))
    let Mshort : Finset (Fin n × Fin n) :=
      Mset.filter (fun p ↦ ¬ (γ * (n : ℝ) ≤ ((p.2.val - p.1.val : ℕ) : ℝ)))
    have hM_split : #Mset = #Mlong + #Mshort := (Finset.card_filter_add_card_filter_not _).symm
    have hlong_le : (#Mlong : ℝ) ≤ γ * (n : ℝ) ^ 2 := by
      have hmarkov : (γ * (n : ℝ)) * (#Mlong : ℝ) ≤ (γ * (n : ℝ)) * (γ * (n : ℝ) ^ 2) := by
        calc
          (γ * (n : ℝ)) * (#Mlong : ℝ)
              = ∑ _p ∈ Mlong, (γ * (n : ℝ)) := by simp [nsmul_eq_mul, mul_comm]
          _ ≤ ∑ p ∈ Mlong, ((p.2.val - p.1.val : ℕ) : ℝ) :=
              Finset.sum_le_sum fun p hp ↦ (mem_filter.mp hp).2
          _ ≤ ∑ p ∈ Mset, ((p.2.val - p.1.val : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
                Nat.cast_nonneg _
          _ ≤ 2 * δ * (n : ℝ) ^ 3 := hweighted_missing
          _ = (γ * (n : ℝ)) * (γ * (n : ℝ) ^ 2) := by rw [← hγ_sq]; ring
      exact le_of_mul_le_mul_left hmarkov (by positivity)
    have hshort_le : (#Mshort : ℝ) ≤ γ * (n : ℝ) ^ 2 := by
      have hsub : Mshort ⊆ Finset.univ.filter
          (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ ((p.2.val - p.1.val : ℕ) : ℝ) < γ * (n : ℝ)) :=
        fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hp).1).2.1,
          lt_of_not_ge (mem_filter.mp hp).2⟩
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans (card_short_forward_pairs_le hγ_pos.le)
    have hMF_le : (#Mset : ℝ) ≤ 2 * γ * (n : ℝ) ^ 2 := by
      have hcast : (#Mset : ℝ) = (#Mlong : ℝ) + (#Mshort : ℝ) := by exact_mod_cast hM_split
      linarith
    have hn_le_sqrt : (n : ℝ) ≤ 2 * Real.sqrt δ * (n : ℝ) ^ 2 := by
      rw [← sq_le_sq₀ (by positivity) (by positivity)]
      have hrhs_sq : (2 * Real.sqrt δ * (n : ℝ) ^ 2) ^ 2 =
          4 * (Real.sqrt δ) ^ 2 * (n : ℝ) ^ 4 := by ring
      rw [hrhs_sq, Real.sq_sqrt hδ_pos.le]
      have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (n : ℝ) ^ 2)).mp hδ_ge
      nlinarith [sq_nonneg (n : ℝ)]
    have h4γ_le : 4 * γ ≤ 6 * Real.sqrt δ := by
      have hmul : γ = Real.sqrt 2 * Real.sqrt δ := Real.sqrt_mul (by norm_num) δ
      have hsqrt2 : 4 * Real.sqrt 2 ≤ 6 := by
        rw [← sq_le_sq₀ (by positivity) (by positivity),
          show (4 * Real.sqrt 2) ^ 2 = 16 * (Real.sqrt 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hmul]; nlinarith [Real.sqrt_pos.mpr hδ_pos]
    have hedit_nat : editDistIso D (orderedDigonChain n) ≤ 2 * #Mset + n := by
      rw [editDistIso_congr φ.symm (RelIso.refl _)]
      exact (editDistIso_le_labeledEditDist G (orderedDigonChain n)).trans
        (labeledEditDist_orderedDigonChain_le_two_mul_missing_add_card hGloop hGfree)
    have hedit_real : (editDistIso D (orderedDigonChain n) : ℝ) ≤ 2 * (#Mset : ℝ) + (n : ℝ) := by
      exact_mod_cast hedit_nat
    nlinarith [sq_nonneg (n : ℝ)]

/-- **Quantitative $L_2$ stability for loopless $\vec{C}_3$-free digraphs (`δ ^ (1 / 2)` form)**:
every loopless $\vec{C}_3$-free digraph `D` on `n = Fintype.card V` vertices satisfying
`n ^ 3 / 3 - δ * n ^ 3 ≤ outDegreeSqSum D` has isomorphism edit distance at most
`8 * δ ^ (1 / 2) * n ^ 2` to `orderedDigonChain n`. -/
theorem editDistIso_orderedDigonChain_le_of_outDegreeSqSum_ge
    {V : Type*} [Fintype V] {n : ℕ} (hn : Fintype.card V = n) {D : Digraph V} {δ : ℝ}
    (hloop : D.IsLoopless) (hfree : (Digraph.directedCycle 3).IsFree D)
    (hsum : (n : ℝ) ^ 3 / 3 - δ * (n : ℝ) ^ 3 ≤ (outDegreeSqSum D : ℝ)) :
    (editDistIso D (orderedDigonChain n) : ℝ) ≤ 8 * δ ^ ((1 : ℝ) / 2) * (n : ℝ) ^ 2 := by
  rw [← Real.sqrt_eq_rpow δ]
  exact editDistIso_orderedDigonChain_le_of_outDegreeSqSum_ge_sqrt hn hloop hfree hsum

/-- **Existential $O(\delta^{1/2}) n^2$ stability theorem for loopless $\vec{C}_3$-free
digraphs**: there exists an absolute constant `C > 0` (explicitly `C = 8`) such that every loopless
$\vec{C}_3$-free digraph `D` on `n` vertices with `n ^ 3 / 3 - δ * n ^ 3 ≤ outDegreeSqSum D` has
edit distance at most `C * δ ^ (1 / 2) * n ^ 2` to `orderedDigonChain n`. -/
theorem exists_const_editDistIso_orderedDigonChain_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] (n : ℕ), Fintype.card V = n →
        ∀ (D : Digraph V) (δ : ℝ),
          D.IsLoopless →
          (Digraph.directedCycle 3).IsFree D →
          (n : ℝ) ^ 3 / 3 - δ * (n : ℝ) ^ 3 ≤ (outDegreeSqSum D : ℝ) →
          (editDistIso D (orderedDigonChain n) : ℝ) ≤
            C * δ ^ ((1 : ℝ) / 2) * (n : ℝ) ^ 2 :=
  ⟨8, by norm_num, fun _ hn _ _ hloop hfree hsum ↦
    editDistIso_orderedDigonChain_le_of_outDegreeSqSum_ge hn hloop hfree hsum⟩

end DigraphStability

/-! ### 4. Palette Stability and the $\delta = 0$ Odd-$m$ Counterexample -/

section PaletteStability

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), Real.sq_sqrt (by positivity),
    show (Real.sqrt a + Real.sqrt b) ^ 2 =
      (Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2 + 2 * (Real.sqrt a * Real.sqrt b) by ring,
    Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Explicit uniform finite-`m` stability bound (`C = 16`) for $(P_L, P_R)$-avoiding palettes:
for all `1 ≤ m = Fintype.card α` and `0 ≤ δ`, if `P` avoids `leftTrianglePalette` and
`rightTrianglePalette` with `1 / 3 - 1 / (3 * m ^ 2) - δ ≤ P.density`, then both `P.leftAuxDigraph`
and `P.rightAuxDigraph` lie within edit distance `16 * (δ ^ (1 / 2) * m ^ 2 + m)` of
`orderedDigonChain m`. -/
theorem palette_stability_uniform_explicit {α : Type*} [Fintype α] {m : ℕ} (hm1 : 1 ≤ m)
    (hm : Fintype.card α = m) {δ : ℝ} (hδ : 0 ≤ δ) {P : Palette α}
    (hl : P.Avoids leftTrianglePalette) (hr : P.Avoids rightTrianglePalette)
    (hdens : 1 / 3 - 1 / (3 * (m : ℝ) ^ 2) - δ ≤ P.density) :
    (editDistIso P.leftAuxDigraph (orderedDigonChain m) : ℝ) ≤
        16 * (δ ^ ((1 : ℝ) / 2) * (m : ℝ) ^ 2 + (m : ℝ)) ∧
      (editDistIso P.rightAuxDigraph (orderedDigonChain m) : ℝ) ≤
        16 * (δ ^ ((1 : ℝ) / 2) * (m : ℝ) ^ 2 + (m : ℝ)) := by
  obtain ⟨hl_loop, hl_free⟩ := (avoids_leftTrianglePalette_iff P).mp hl
  obtain ⟨hr_loop, hr_free⟩ := (avoids_rightTrianglePalette_iff P).mp hr
  have hl_rev_loop : P.leftAuxDigraph.reverse.IsLoopless :=
    Digraph.isLoopless_reverse_iff.mpr hl_loop
  have hl_rev_free : (Digraph.directedCycle 3).IsFree P.leftAuxDigraph.reverse :=
    isFree_directedCycle_three_reverse_iff.mpr hl_free
  have hbound_l := outDegreeSqSum_le_cube_sub_div_three_real hl_rev_loop hl_rev_free
  have hbound_r := outDegreeSqSum_le_cube_sub_div_three_real hr_loop hr_free
  have h2 := two_mul_cube_mul_density_le_aux P
  rw [hm] at hbound_l hbound_r h2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hlow_prod : 2 * ((m : ℝ) ^ 3 / 3 - (m : ℝ) / 3 - δ * (m : ℝ) ^ 3) ≤
      2 * (m : ℝ) ^ 3 * P.density := by
    have hexp : (m : ℝ) ^ 3 * (1 / 3 - 1 / (3 * (m : ℝ) ^ 2) - δ) =
        (m : ℝ) ^ 3 / 3 - (m : ℝ) / 3 - δ * (m : ℝ) ^ 3 := by field_simp [hm_ne]
    nlinarith [pow_pos hm_pos 3]
  let δ' : ℝ := 2 * δ + 1 / (3 * (m : ℝ) ^ 2)
  have hδ'_mul : δ' * (m : ℝ) ^ 3 = 2 * δ * (m : ℝ) ^ 3 + (m : ℝ) / 3 := by
    dsimp [δ']; field_simp [hm_ne]
  have hsum_r : (m : ℝ) ^ 3 / 3 - δ' * (m : ℝ) ^ 3 ≤
      (outDegreeSqSum P.rightAuxDigraph : ℝ) := by linarith
  have hsum_l : (m : ℝ) ^ 3 / 3 - δ' * (m : ℝ) ^ 3 ≤
      (outDegreeSqSum P.leftAuxDigraph.reverse : ℝ) := by linarith
  have hedit_r :=
    editDistIso_orderedDigonChain_le_of_outDegreeSqSum_ge_sqrt hm hr_loop hr_free hsum_r
  have hedit_l_rev :=
    editDistIso_orderedDigonChain_le_of_outDegreeSqSum_ge_sqrt hm hl_rev_loop hl_rev_free hsum_l
  have htri_l : editDistIso P.leftAuxDigraph (orderedDigonChain m) ≤
      editDistIso P.leftAuxDigraph.reverse (orderedDigonChain m) + m := by
    have htri := editDistIso_triangle P.leftAuxDigraph (orderedDigonChain m).reverse
      (orderedDigonChain m) (hm.trans (Fintype.card_fin m).symm) rfl
    have hrev_eq : editDistIso P.leftAuxDigraph (orderedDigonChain m).reverse =
        editDistIso P.leftAuxDigraph.reverse (orderedDigonChain m) := by
      conv_lhs => rw [← P.leftAuxDigraph.reverse_reverse, editDistIso_reverse]
    rw [hrev_eq] at htri
    exact htri.trans (Nat.add_le_add_left (editDistIso_reverse_orderedDigonChain_le m) _)
  have hedit_l : (editDistIso P.leftAuxDigraph (orderedDigonChain m) : ℝ) ≤
      8 * Real.sqrt δ' * (m : ℝ) ^ 2 + (m : ℝ) := by
    have hcast : (editDistIso P.leftAuxDigraph (orderedDigonChain m) : ℝ) ≤
        (editDistIso P.leftAuxDigraph.reverse (orderedDigonChain m) : ℝ) + (m : ℝ) := by
      exact_mod_cast htri_l
    linarith
  have hsqrt_split : Real.sqrt δ' ≤ 2 * Real.sqrt δ + 1 / (m : ℝ) := by
    have hsub := sqrt_add_le_sqrt_add_sqrt (by positivity : 0 ≤ 2 * δ)
      (by positivity : 0 ≤ 1 / (3 * (m : ℝ) ^ 2))
    have h1 : Real.sqrt (2 * δ) ≤ 2 * Real.sqrt δ := by
      rw [Real.sqrt_mul (by norm_num) δ]
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        rw [← sq_le_sq₀ (by positivity) (by positivity), Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg δ]
    have h2' : Real.sqrt (1 / (3 * (m : ℝ) ^ 2)) ≤ 1 / (m : ℝ) := by
      have hle_arg : 1 / (3 * (m : ℝ) ^ 2) ≤ (1 / (m : ℝ)) ^ 2 := by
        rw [show (1 / (m : ℝ)) ^ 2 = 1 / (m : ℝ) ^ 2 by ring]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by nlinarith [sq_nonneg (m : ℝ)])
      exact (Real.sqrt_le_sqrt hle_arg).trans_eq (Real.sqrt_sq (by positivity))
    dsimp [δ']; linarith
  have hcore : 8 * Real.sqrt δ' * (m : ℝ) ^ 2 ≤
      16 * δ ^ ((1 : ℝ) / 2) * (m : ℝ) ^ 2 + 8 * (m : ℝ) := by
    rw [← Real.sqrt_eq_rpow δ]
    have hmul : 8 * (2 * Real.sqrt δ + 1 / (m : ℝ)) * (m : ℝ) ^ 2 =
        16 * Real.sqrt δ * (m : ℝ) ^ 2 + 8 * (m : ℝ) := by field_simp [hm_ne]; ring
    nlinarith [sq_nonneg (m : ℝ)]
  exact ⟨by linarith, by linarith⟩

/-- **Uniform finite-`m` palette stability ($O(\delta^{1/2} m^2 + m)$ form)**: there exists an
absolute constant `C > 0` (`C = 16`) valid for all `1 ≤ m` and `0 ≤ δ` such that every `m`-color
palette `P` avoiding `leftTrianglePalette` and `rightTrianglePalette` with density at least
`1 / 3 - 1 / (3 * m ^ 2) - δ` has both auxiliary digraphs within edit distance
`C * (δ ^ (1 / 2) * m ^ 2 + m)` of `orderedDigonChain m`. -/
theorem exists_const_palette_stability_uniform :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [Fintype α] (m : ℕ), 1 ≤ m → Fintype.card α = m →
        ∀ {δ : ℝ}, 0 ≤ δ →
          ∀ (P : Palette α),
            P.Avoids leftTrianglePalette →
            P.Avoids rightTrianglePalette →
            1 / 3 - 1 / (3 * (m : ℝ) ^ 2) - δ ≤ P.density →
            (editDistIso P.leftAuxDigraph (orderedDigonChain m) : ℝ) ≤
                C * (δ ^ ((1 : ℝ) / 2) * (m : ℝ) ^ 2 + (m : ℝ)) ∧
              (editDistIso P.rightAuxDigraph (orderedDigonChain m) : ℝ) ≤
                C * (δ ^ ((1 : ℝ) / 2) * (m : ℝ) ^ 2 + (m : ℝ)) :=
  ⟨16, by norm_num, fun _ hm1 hm _ hδ _ hl hr hdens ↦
    palette_stability_uniform_explicit hm1 hm hδ hl hr hdens⟩

/-- Explicit `C = 32` palette stability in the non-vanishing regime `1 / m ^ 2 ≤ δ`. -/
theorem palette_stability_of_inv_sq_le_explicit {α : Type*} [Fintype α] {m : ℕ} (hm1 : 1 ≤ m)
    (hm : Fintype.card α = m) {δ : ℝ} (hδ_ge : 1 / (m : ℝ) ^ 2 ≤ δ) {P : Palette α}
    (hl : P.Avoids leftTrianglePalette) (hr : P.Avoids rightTrianglePalette)
    (hdens : 1 / 3 - 1 / (3 * (m : ℝ) ^ 2) - δ ≤ P.density) :
    (editDistIso P.leftAuxDigraph (orderedDigonChain m) : ℝ) ≤
        32 * δ ^ ((1 : ℝ) / 2) * (m : ℝ) ^ 2 ∧
      (editDistIso P.rightAuxDigraph (orderedDigonChain m) : ℝ) ≤
        32 * δ ^ ((1 : ℝ) / 2) * (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hδ_nn : 0 ≤ δ := (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ) ^ 2).trans hδ_ge
  obtain ⟨hL, hR⟩ := palette_stability_uniform_explicit hm1 hm hδ_nn hl hr hdens
  have hm_le : (m : ℝ) ≤ δ ^ ((1 : ℝ) / 2) * (m : ℝ) ^ 2 := by
    rw [← Real.sqrt_eq_rpow δ, ← sq_le_sq₀ (by positivity) (by positivity),
      show (Real.sqrt δ * (m : ℝ) ^ 2) ^ 2 = (Real.sqrt δ) ^ 2 * (m : ℝ) ^ 4 by ring,
      Real.sq_sqrt hδ_nn]
    have h1 : 1 ≤ δ * (m : ℝ) ^ 2 := (div_le_iff₀ (by positivity)).mp hδ_ge
    nlinarith [sq_nonneg (m : ℝ)]
  exact ⟨by linarith, by linarith⟩

/-- **Palette stability in the regime `1 / m ^ 2 ≤ δ`**: there exists an absolute constant `C > 0`
(`C = 32`) such that for all `1 ≤ m` and `1 / m ^ 2 ≤ δ`, every `m`-color palette avoiding
`leftTrianglePalette` and `rightTrianglePalette` with density at least
`1 / 3 - 1 / (3 * m ^ 2) - δ` has both auxiliary digraphs within edit distance
`C * δ ^ (1 / 2) * m ^ 2` of `orderedDigonChain m`. -/
theorem exists_const_palette_stability_of_inv_sq_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [Fintype α] (m : ℕ), 1 ≤ m → Fintype.card α = m →
        ∀ {δ : ℝ}, 1 / (m : ℝ) ^ 2 ≤ δ →
          ∀ (P : Palette α),
            P.Avoids leftTrianglePalette →
            P.Avoids rightTrianglePalette →
            1 / 3 - 1 / (3 * (m : ℝ) ^ 2) - δ ≤ P.density →
            (editDistIso P.leftAuxDigraph (orderedDigonChain m) : ℝ) ≤
                C * δ ^ ((1 : ℝ) / 2) * (m : ℝ) ^ 2 ∧
              (editDistIso P.rightAuxDigraph (orderedDigonChain m) : ℝ) ≤
                C * δ ^ ((1 : ℝ) / 2) * (m : ℝ) ^ 2 :=
  ⟨32, by norm_num, fun _ hm1 hm _ hδ _ hl hr hdens ↦
    palette_stability_of_inv_sq_le_explicit hm1 hm hδ hl hr hdens⟩

/-- **Asymptotic $O(\delta^{1/2}) m^2$ palette stability**: there exists an absolute constant
`C > 0` (`C = 32`) such that for every `δ > 0`, for all sufficiently large `m`, every `m`-color
palette avoiding `leftTrianglePalette` and `rightTrianglePalette` with density at least
`1 / 3 - 1 / (3 * m ^ 2) - δ` has both auxiliary digraphs within edit distance
`C * δ ^ (1 / 2) * m ^ 2` of `orderedDigonChain m`. -/
theorem exists_const_palette_stability_asymptotic :
    ∃ C : ℝ, 0 < C ∧
      ∀ {δ : ℝ}, 0 < δ →
        ∀ᶠ m in Filter.atTop,
          ∀ {α : Type*} [Fintype α], Fintype.card α = m →
            ∀ (P : Palette α),
              P.Avoids leftTrianglePalette →
              P.Avoids rightTrianglePalette →
              1 / 3 - 1 / (3 * (m : ℝ) ^ 2) - δ ≤ P.density →
              (editDistIso P.leftAuxDigraph (orderedDigonChain m) : ℝ) ≤
                  C * δ ^ ((1 : ℝ) / 2) * (m : ℝ) ^ 2 ∧
                (editDistIso P.rightAuxDigraph (orderedDigonChain m) : ℝ) ≤
                  C * δ ^ ((1 : ℝ) / 2) * (m : ℝ) ^ 2 := by
  refine ⟨32, by norm_num, fun {δ} hδ ↦ ?_⟩
  refine Filter.eventually_atTop.mpr ⟨max 1 ⌈1 / δ⌉₊, fun m hm _ _ hcard P hl hr hdens ↦ ?_⟩
  have hm1 : 1 ≤ m := le_of_max_le_left hm
  have hm_ceil : ⌈1 / δ⌉₊ ≤ m := le_of_max_le_right hm
  have hm_real1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have h1_div_le : 1 / δ ≤ (m : ℝ) ^ 2 := by
    calc
      1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil (1 / δ)
      _ ≤ (m : ℝ) := by exact_mod_cast hm_ceil
      _ ≤ (m : ℝ) ^ 2 := by nlinarith
  have hinv_le : 1 / (m : ℝ) ^ 2 ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hδ).mp h1_div_le]
  exact palette_stability_of_inv_sq_le_explicit hm1 hcard hinv_le hl hr hdens

/-- At `m = 3`, the left auxiliary digraph of `digonChainPalette 3` equals
`(orderedDigonChain 3).reverse`. -/
theorem digonChainPalette_three_leftAuxDigraph_eq :
    (digonChainPalette 3).leftAuxDigraph = (orderedDigonChain 3).reverse := by
  ext x y
  rw [Palette.leftAuxDigraph_adj, Digraph.reverse_adj]
  simp only [mem_digonChainPalette_admissible_iff]
  fin_cases x <;> fin_cases y <;> decide

/-- Explicit `m = 3`, `δ = 0` counterexample witness: `digonChainPalette 3` avoids
`leftTrianglePalette` and `rightTrianglePalette` and attains the exact maximum density
`1 / 3 - 1 / (3 * 3 ^ 2)`, yet `editDistIso (digonChainPalette 3).leftAuxDigraph
(orderedDigonChain 3) = 2`. -/
theorem digonChainPalette_three_leftAuxDigraph_editDistIso_eq_two :
    1 ≤ (3 : ℕ) ∧
      (digonChainPalette 3).Avoids leftTrianglePalette ∧
      (digonChainPalette 3).Avoids rightTrianglePalette ∧
      (digonChainPalette 3).density = 1 / 3 - 1 / (3 * (3 : ℝ) ^ 2) ∧
      editDistIso (digonChainPalette 3).leftAuxDigraph (orderedDigonChain 3) = 2 := by
  refine ⟨by decide, avoids_leftTrianglePalette_digonChainPalette 3,
    avoids_rightTrianglePalette_digonChainPalette 3, density_digonChainPalette (by decide), ?_⟩
  rw [digonChainPalette_three_leftAuxDigraph_eq, editDistIso_reverse_orderedDigonChain_three]

/-- **Impossibility of a uniform pure `C * δ ^ (1 / 2) * m ^ 2` bound at `δ = 0` for odd `m`**: no
constant `C : ℝ` can bound `editDistIso P.leftAuxDigraph (orderedDigonChain m)` by
`C * δ ^ (1 / 2) * m ^ 2` uniformly over all `1 ≤ m` and `0 ≤ δ`, witnessed by `m = 3`, `δ = 0`,
and `P = digonChainPalette 3`. -/
theorem not_exists_uniform_rpow_half_bound_leftAuxDigraph :
    ¬ ∃ C : ℝ, ∀ (m : ℕ), 1 ≤ m → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (P : Palette (Fin m)),
        P.Avoids leftTrianglePalette →
        P.Avoids rightTrianglePalette →
        1 / 3 - 1 / (3 * (m : ℝ) ^ 2) - δ ≤ P.density →
        (editDistIso P.leftAuxDigraph (orderedDigonChain m) : ℝ) ≤
          C * δ ^ ((1 : ℝ) / 2) * (m : ℝ) ^ 2 := by
  rintro ⟨C, hC⟩
  obtain ⟨h1, hl, hr, hdens, hedit⟩ := digonChainPalette_three_leftAuxDigraph_editDistIso_eq_two
  have h := hC 3 h1 0 le_rfl (digonChainPalette 3) hl hr (by rw [hdens]; linarith)
  rw [hedit, Real.zero_rpow (by norm_num)] at h
  norm_num at h

/-- **Impossibility of a uniform pure `C * δ ^ (1 / 2) * m ^ 2` bound even for `0 < δ`**: no
constant `C : ℝ` can bound `editDistIso P.leftAuxDigraph (orderedDigonChain m)` by
`C * δ ^ (1 / 2) * m ^ 2` uniformly over all `1 ≤ m` and `0 < δ` (without requiring `m` large
relative to `δ⁻¹`), witnessed by `m = 3`, `P = digonChainPalette 3`, and small `δ > 0`. -/
theorem not_exists_uniform_rpow_half_bound_leftAuxDigraph_pos :
    ¬ ∃ C : ℝ, ∀ (m : ℕ), 1 ≤ m → ∀ (δ : ℝ), 0 < δ →
      ∀ (P : Palette (Fin m)),
        P.Avoids leftTrianglePalette →
        P.Avoids rightTrianglePalette →
        1 / 3 - 1 / (3 * (m : ℝ) ^ 2) - δ ≤ P.density →
        (editDistIso P.leftAuxDigraph (orderedDigonChain m) : ℝ) ≤
          C * δ ^ ((1 : ℝ) / 2) * (m : ℝ) ^ 2 := by
  rintro ⟨C, hC⟩
  obtain ⟨h1, hl, hr, hdens, hedit⟩ := digonChainPalette_three_leftAuxDigraph_editDistIso_eq_two
  let M : ℝ := max C 1
  have hM : 1 ≤ M := le_max_right C 1
  let δ : ℝ := 1 / (81 * M ^ 2)
  have hδ : 0 < δ := by positivity
  have h := hC 3 h1 δ hδ (digonChainPalette 3) hl hr (by rw [hdens]; linarith)
  rw [hedit, ← Real.sqrt_eq_rpow] at h
  have hsqrt : Real.sqrt δ = 1 / (9 * M) := by
    rw [show δ = (1 / (9 * M)) ^ 2 by dsimp [δ]; ring, Real.sqrt_sq (by positivity)]
  rw [hsqrt] at h
  have h1' : C * (1 / (9 * M)) * ((3 : ℕ) : ℝ) ^ 2 = C / M := by
    push_cast
    have hM0 : M ≠ 0 := by linarith
    field_simp
    norm_num
  have h2 : C / M ≤ 1 := (div_le_one (by linarith)).mpr (le_max_left C 1)
  rw [h1'] at h
  norm_num at h
  linarith

end PaletteStability

/-! ### 5. Non-Degenerate Intended-Domain Witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate `6`-vertex / `6`-color witnesses at `δ = 1 / 10` (`0 < δ < 1 / 2`,
`1 / 6 ^ 2 ≤ δ`), jointly inhabiting all hypotheses of both the $\vec{C}_3$-free digraph stability
theorem (with both extremal `orderedDigonChain 6` and non-extremal `transitiveTournament 6` having
positive edit distance) and all three forms of palette stability (`digonChainPalette 6`). -/
theorem exists_six_vertex_stability_witnesses :
    let δ : ℝ := 1 / 10
    0 < δ ∧ δ < 1 / 2 ∧ 1 / (6 : ℝ) ^ 2 ≤ δ ∧
      (orderedDigonChain 6).IsLoopless ∧
      (Digraph.directedCycle 3).IsFree (orderedDigonChain 6) ∧
      (6 : ℝ) ^ 3 / 3 - δ * (6 : ℝ) ^ 3 ≤ (outDegreeSqSum (orderedDigonChain 6) : ℝ) ∧
      (transitiveTournament 6).IsLoopless ∧
      (Digraph.directedCycle 3).IsFree (transitiveTournament 6) ∧
      (6 : ℝ) ^ 3 / 3 - δ * (6 : ℝ) ^ 3 ≤ (outDegreeSqSum (transitiveTournament 6) : ℝ) ∧
      0 < editDistIso (transitiveTournament 6) (orderedDigonChain 6) ∧
      (digonChainPalette 6).Avoids leftTrianglePalette ∧
      (digonChainPalette 6).Avoids rightTrianglePalette ∧
      1 / 3 - 1 / (3 * (6 : ℝ) ^ 2) - δ ≤ (digonChainPalette 6).density := by
  have hsub : transitiveTournament 6 ≤ orderedDigonChain 6 := fun u v huv ↦ by
    rw [transitiveTournament_adj, Fin.lt_def] at huv
    rw [orderedDigonChain_adj]
    exact ⟨fun heq ↦ by rw [heq] at huv; omega, by omega⟩
  have hTT_free : (Digraph.directedCycle 3).IsFree (transitiveTournament 6) :=
    (isFree_directedCycle_three_orderedDigonChain 6).anti (Digraph.ContainsCopy.of_le hsub)
  have hF_sq : outDegreeSqSum (orderedDigonChain 6) = 70 := by
    have h3 := sum_sq_outDegree_orderedDigonChain 6
    rw [← outDegreeSqSum_def] at h3; omega
  have hTT_sq : outDegreeSqSum (transitiveTournament 6) = 55 := by
    rw [outDegreeSqSum_def]; simp_rw [Digraph.outDegree_eq_card_filter]; decide
  have hTT_edit_pos : 0 < editDistIso (transitiveTournament 6) (orderedDigonChain 6) := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    obtain ⟨φ⟩ := (editDistIso_eq_zero_iff_nonempty_iso rfl).mp h0
    have harc := φ.arcCount_eq
    rw [arcCount_orderedDigonChain, (isTournament_transitiveTournament 6).arcCount_eq_choose_two,
      Fintype.card_fin] at harc
    revert harc; decide
  have hP_dens := density_digonChainPalette (m := 6) (by decide)
  exact ⟨by norm_num, by norm_num, by norm_num,
    isLoopless_orderedDigonChain 6, isFree_directedCycle_three_orderedDigonChain 6,
    by rw [hF_sq]; norm_num,
    isLoopless_transitiveTournament 6, hTT_free, by rw [hTT_sq]; norm_num, hTT_edit_pos,
    avoids_leftTrianglePalette_digonChainPalette 6,
    avoids_rightTrianglePalette_digonChainPalette 6,
    by rw [hP_dens]; norm_num⟩

end NonVacuityWitnesses

end Papers.arxiv_2609_05042
