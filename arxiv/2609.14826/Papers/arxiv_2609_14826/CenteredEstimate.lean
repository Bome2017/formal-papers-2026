module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mubin Shaikh, "Variance of random greedy
   independent sets in triangle-free graphs", arXiv:2609.14826,
   https://arxiv.org/abs/2609.14826. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2609_14826.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Centered First-Choice Estimate for Triangle-Free Graphs

Formalization of the centered first-choice estimate from Mubin Shaikh,
*"Variance of random greedy independent sets in triangle-free graphs"* (`arXiv:2609.14826v1`),
under standard Lean axioms:

- First-choice bias recurrence decomposing $n b_x(G)$ into neighbor residual mean differences and
  second-order residual biases on $U = V(G) \setminus N_G[x]$.
- Neighbor residual mean difference bound under triangle-freeness:
  $\lvert \mu(R_u) - \mu(R_x) \rvert \le d_G(u) + d_G(x) - 2$ for $u \in N_G(x)$.
- Triangle-free double-counting identity for $\sum_{u \in U} d_{R_u}(x)$ in both $\mathbb{N}$ and
  $\mathbb{R}$.
- Sharp centered first-choice bound $\lvert b_x(G) \rvert \le c_n d_G(x)$ for triangle-free graphs
  of order $n \ge 2$, together with the singleton identity $b_x(G) = 0$.
- Uniform-vertex variance identity $\mathrm{Var}_u(a_u(G)) = \frac{1}{n}\sum_u b_u(G)^2$ and
  between-group variance bound $\frac{1}{n}\sum_u b_u(G)^2 \le \frac{c_n^2}{n}\sum_u d_G(u)^2$.

## Main declarations

- `Papers.arxiv_2609_14826.greedyIndepMean_residualGraph_eq_add_firstChoiceBias`,
  `Papers.arxiv_2609_14826.sum_greedyIndepMean_residualVerts_eq`,
  `Papers.arxiv_2609_14826.mul_firstChoiceBias_eq_sum_neighbor_add_sum_residual`: first-choice
  bias recurrence.
- `Papers.arxiv_2609_14826.abs_greedyIndepMean_residualGraph_sub_le_of_cliqueFree`:
  triangle-free neighbor residual mean bound.
- `Papers.arxiv_2609_14826.sum_degree_residualGraph_add_eq`,
  `Papers.arxiv_2609_14826.sum_degree_residualGraph_eq`: residual degree double-count identity.
- `Papers.arxiv_2609_14826.firstChoiceBias_of_subsingleton`: singleton identity $b_x(G) = 0$.
- `Papers.arxiv_2609_14826.firstChoiceBias_abs_le_coeffSeq_mul_degree`: sharp centered
  first-choice bias bound.
- `Papers.arxiv_2609_14826.variance_firstChoiceMean_eq`,
  `Papers.arxiv_2609_14826.sum_firstChoiceBias_sq_le`,
  `Papers.arxiv_2609_14826.avg_firstChoiceBias_sq_le`,
  `Papers.arxiv_2609_14826.variance_firstChoiceMean_le`: uniform-vertex variance identity and
  squared first-choice bias bounds.

## Source correspondence

Source file: `variance-triangle-free-graphs.tex`
(`arXiv:2609.14826v1`):
- ,  (lines 112--117):
  `firstChoiceBias_abs_le_coeffSeq_mul_degree`, `firstChoiceBias_of_subsingleton`.
-  (lines 118--121): `variance_firstChoiceMean_eq`,
  `sum_firstChoiceBias_sq_le`, `avg_firstChoiceBias_sq_le`, `variance_firstChoiceMean_le`.
-  and lines 132--145:
  `greedyIndepMean_residualGraph_eq_add_firstChoiceBias`, `sum_greedyIndepMean_residualVerts_eq`,
  `mul_firstChoiceBias_eq_sum_neighbor_add_sum_residual`,
  `abs_greedyIndepMean_residualGraph_sub_le_of_cliqueFree`.
-  (lines 146--151): `sum_degree_residualGraph_add_eq`,
  `sum_degree_residualGraph_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14826

open Finset SimpleGraph
open scoped symmDiff

/-- Decidable adjacency on `G.residualGraph u` induced from `[DecidableRel G.Adj]`. -/
scoped instance instDecidableRelResidualGraphAdj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : DecidableRel (G.residualGraph u).Adj :=
  fun a b ↦ decidable_of_iff' (G.Adj a.1 b.1) residualGraph_adj

/-! ### First-Choice Bias Recurrence -/

private lemma sum_eq_sum_neighborFinset_add_sum_residualVerts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (f : V → ℝ) (hx : f x = 0) :
    ∑ u : V, f u = ∑ u ∈ G.neighborFinset x, f u + ∑ u : G.residualVerts x, f u.1 := by
  classical
  let s₁ : Finset V := G.neighborFinset x
  let s₂ : Finset V := Finset.univ.filter (· ∈ G.residualVerts x)
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun u hu1 hu2 ↦
    (Finset.mem_filter.mp hu2).2.2 ((G.mem_neighborFinset x u).mp hu1)
  have hcompl : Finset.univ.erase x = s₁ ∪ s₂ := by
    ext u
    dsimp only [s₁, s₂]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      mem_neighborFinset, Finset.mem_filter, mem_residualVerts_iff]
    by_cases h : G.Adj x u
    · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ (G.ne_of_adj h).symm⟩
    · simp [h]
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ x), hx, zero_add, hcompl,
    Finset.sum_union hdisj]
  refine congrArg (_ + ·) ?_
  rw [← Finset.sum_coe_sort]
  refine Fintype.sum_equiv
    { toFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
      invFun := fun u ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, u.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

/-- For `u` in `G.residualVerts x`, commuting residual subgraphs decomposes
`(G.residualGraph u.1).greedyIndepMean` into `firstChoiceMean (G.residualGraph x) u` plus the
residual bias at `x`. -/
theorem greedyIndepMean_residualGraph_eq_add_firstChoiceBias {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x : V) (u : G.residualVerts x) :
    (G.residualGraph u.1).greedyIndepMean =
      firstChoiceMean (G.residualGraph x) u +
        firstChoiceBias (G.residualGraph u.1)
          ⟨x, ne_comm.mp u.2.1, fun h ↦ u.2.2 h.symm⟩ := by
  have hiso : ((G.residualGraph x).residualGraph u).greedyIndepMean =
      ((G.residualGraph u.1).residualGraph
        ⟨x, ne_comm.mp u.2.1, fun h ↦ u.2.2 h.symm⟩).greedyIndepMean :=
    (G.residualGraphCommIso x u).greedyIndepMean_eq
  rw [firstChoiceMean_eq, firstChoiceBias_eq, firstChoiceMean_eq, hiso]
  ring

/-- Summing residual greedy independent set means over `u : G.residualVerts x` yields
`|V(R_x)| * (G.residualGraph x).greedyIndepMean` plus the sum of residual biases at `x`. -/
theorem sum_greedyIndepMean_residualVerts_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x : V) :
    ∑ u : G.residualVerts x, (G.residualGraph u.1).greedyIndepMean =
      (Fintype.card (G.residualVerts x) : ℝ) * (G.residualGraph x).greedyIndepMean +
        ∑ u : G.residualVerts x,
          firstChoiceBias (G.residualGraph u.1)
            ⟨x, ne_comm.mp u.2.1, fun h ↦ u.2.2 h.symm⟩ := by
  have hpt : ∀ u : G.residualVerts x,
      (G.residualGraph u.1).greedyIndepMean =
        firstChoiceMean (G.residualGraph x) u +
          firstChoiceBias (G.residualGraph u.1)
            ⟨x, ne_comm.mp u.2.1, fun h ↦ u.2.2 h.symm⟩ :=
    fun u ↦ greedyIndepMean_residualGraph_eq_add_firstChoiceBias G x u
  simp_rw [hpt, Finset.sum_add_distrib]
  rcases isEmpty_or_nonempty (G.residualVerts x) with hempty | hne
  · simp
  · have havg := greedyIndepMean_eq_avg_firstChoiceMean (G.residualGraph x)
    have hcard_ne : (Fintype.card (G.residualVerts x) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum : ∑ u : G.residualVerts x, firstChoiceMean (G.residualGraph x) u =
        (Fintype.card (G.residualVerts x) : ℝ) * (G.residualGraph x).greedyIndepMean := by
      rw [havg, ← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul]
    rw [hsum]

/-- Centered first-choice bias recurrence decomposing `Fintype.card V * firstChoiceBias G x` into
neighbor residual mean differences and second-order residual biases over `G.residualVerts x`. -/
theorem mul_firstChoiceBias_eq_sum_neighbor_add_sum_residual {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (Fintype.card V : ℝ) * firstChoiceBias G x =
      ∑ u ∈ G.neighborFinset x,
        ((G.residualGraph u).greedyIndepMean - (G.residualGraph x).greedyIndepMean) +
        ∑ u : G.residualVerts x,
          firstChoiceBias (G.residualGraph u.1)
            ⟨x, ne_comm.mp u.2.1, fun h ↦ u.2.2 h.symm⟩ := by
  have hexpand : (Fintype.card V : ℝ) * firstChoiceBias G x =
      ∑ u : V, ((G.residualGraph u).greedyIndepMean - (G.residualGraph x).greedyIndepMean) := by
    have hzero := sum_firstChoiceBias_eq_zero G
    simp only [firstChoiceBias_eq, firstChoiceMean_eq, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      at hzero ⊢
    linarith
  rw [hexpand, sum_eq_sum_neighborFinset_add_sum_residualVerts G x
    (fun u ↦ (G.residualGraph u).greedyIndepMean - (G.residualGraph x).greedyIndepMean)
    (sub_self _)]
  refine congrArg (_ + ·) ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sum_greedyIndepMean_residualVerts_eq G x]
  ring

/-! ### Triangle-Free Neighbor Residual Difference and Degree Count -/

private lemma not_adj_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) :
    ¬G.Adj b c := by
  classical
  exact fun hbc ↦ hfree {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private lemma greedyIndepMean_residualGraph_eq_induce {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) (s : Finset V) (hs : ∀ v, v ∈ s ↔ v ∈ G.residualVerts u) :
    (G.residualGraph u).greedyIndepMean = (G.induce (s : Set V)).greedyIndepMean := by
  let e : G.residualGraph u ≃g G.induce (s : Set V) :=
    { toFun := fun v ↦ ⟨v.1, Finset.mem_coe.mpr ((hs v.1).mpr v.2)⟩
      invFun := fun v ↦ ⟨v.1, (hs v.1).mp (Finset.mem_coe.mp v.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact e.greedyIndepMean_eq

/-- In a triangle-free finite simple graph `G`, for every `u ∈ G.neighborFinset x`, the difference
between the residual greedy independent set means at `u` and `x` is at most
`G.degree u + G.degree x - 2`. -/
theorem abs_greedyIndepMean_residualGraph_sub_le_of_cliqueFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : G.CliqueFree 3)
    {x u : V} (hu : u ∈ G.neighborFinset x) :
    |(G.residualGraph u).greedyIndepMean - (G.residualGraph x).greedyIndepMean| ≤
      (G.degree u : ℝ) + (G.degree x : ℝ) - 2 := by
  classical
  have hadj : G.Adj x u := (G.mem_neighborFinset x u).mp hu
  let A : Finset V := Finset.univ.filter (· ∈ G.residualVerts u)
  let B : Finset V := Finset.univ.filter (· ∈ G.residualVerts x)
  have hA : ∀ v, v ∈ A ↔ v ∈ G.residualVerts u := fun v ↦ by
    simp [A]
  have hB : ∀ v, v ∈ B ↔ v ∈ G.residualVerts x := fun v ↦ by
    simp [B]
  rw [greedyIndepMean_residualGraph_eq_induce G u A hA,
    greedyIndepMean_residualGraph_eq_induce G x B hB]
  refine (abs_greedyIndepMean_induce_sub_le G A B).trans ?_
  have hAB : A \ B = (G.neighborFinset x).erase u := by
    ext v
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_residualVerts_iff, Finset.mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨⟨hvu, huv⟩, hv⟩
      refine ⟨hvu, ?_⟩
      by_cases hvx : v = x
      · exact False.elim (huv (hvx ▸ hadj.symm))
      · by_contra hxv
        exact hv ⟨hvx, hxv⟩
    · rintro ⟨hvu, hxv⟩
      refine ⟨⟨hvu, not_adj_of_cliqueFree_three hfree hadj hxv⟩, fun h ↦ h.2 hxv⟩
  have hBA : B \ A = (G.neighborFinset u).erase x := by
    ext v
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_residualVerts_iff, Finset.mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨⟨hvx, hxv⟩, hv⟩
      refine ⟨hvx, ?_⟩
      by_cases hvu : v = u
      · exact False.elim (hxv (hvu ▸ hadj))
      · by_contra huv
        exact hv ⟨hvu, huv⟩
    · rintro ⟨hvx, huv⟩
      refine ⟨⟨hvx, not_adj_of_cliqueFree_three hfree hadj.symm huv⟩, fun h ↦ h.2 huv⟩
  have hdisj : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
    (Finset.mem_sdiff.mp hv2).2 (Finset.mem_sdiff.mp hv1).1
  have hcard_AB : (A \ B).card = G.degree x - 1 := by
    rw [hAB, Finset.card_erase_of_mem hu, G.card_neighborFinset_eq_degree]
  have hcard_BA : (B \ A).card = G.degree u - 1 := by
    rw [hBA, Finset.card_erase_of_mem ((G.mem_neighborFinset u x).mpr hadj.symm),
      G.card_neighborFinset_eq_degree]
  have hdx : 1 ≤ G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, hu⟩
  have hdu : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨x, (G.mem_neighborFinset u x).mpr hadj.symm⟩
  have hsymm : (A ∆ B).card = (G.degree x - 1) + (G.degree u - 1) := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj, hcard_AB, hcard_BA]
  rw [hsymm, Nat.cast_add, Nat.cast_sub hdx, Nat.cast_sub hdu]
  norm_num
  linarith

private lemma card_residualVerts_eq_of_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    Fintype.card (G.residualVerts x) = Fintype.card V - G.degree x - 1 := by
  classical
  exact (Fintype.card_congr (Equiv.refl _)).trans (G.card_residualVerts_eq x)

private lemma degree_add_one_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) : G.degree x + 1 ≤ Fintype.card V := by
  classical
  have hsub : insert x (G.neighborFinset x) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
    G.card_neighborFinset_eq_degree, Finset.card_univ] at hcard
  exact hcard

/-- Natural-number double-counting identity for the sum of residual degrees of `x` across
`u : G.residualVerts x` in a triangle-free finite simple graph. -/
theorem sum_degree_residualGraph_add_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hfree : G.CliqueFree 3) (x : V) :
    ∑ u : G.residualVerts x,
        (G.residualGraph u.1).degree ⟨x, ne_comm.mp u.2.1, fun h ↦ u.2.2 h.symm⟩ +
      ∑ w ∈ G.neighborFinset x, (G.degree w - 1) =
      (Fintype.card V - G.degree x - 1) * G.degree x := by
  classical
  have hdeg_u : ∀ u : G.residualVerts x,
      (G.residualGraph u.1).degree ⟨x, ne_comm.mp u.2.1, fun h ↦ u.2.2 h.symm⟩ =
        ((G.neighborFinset x).filter (· ∈ G.residualVerts u.1)).card := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset, residualGraph_adj] at hw
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x w.1).mpr hw, w.2⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro w hw
      obtain ⟨hwx, hwu⟩ := Finset.mem_filter.mp hw
      refine ⟨⟨w, hwu⟩, ?_, rfl⟩
      rw [mem_neighborFinset, residualGraph_adj]
      exact (G.mem_neighborFinset x w).mp hwx
  have hcomp_u : ∀ u : G.residualVerts x,
      ((G.neighborFinset x).filter (· ∈ G.residualVerts u.1)).card +
        ((G.neighborFinset x).filter (fun w ↦ G.Adj w u.1)).card = G.degree x := by
    intro u
    have hfilt : (G.neighborFinset x).filter (· ∉ G.residualVerts u.1) =
        (G.neighborFinset x).filter (fun w ↦ G.Adj w u.1) := by
      ext w
      simp only [Finset.mem_filter, mem_neighborFinset, mem_residualVerts_iff, not_and, not_not]
      refine ⟨fun ⟨hxw, himp⟩ ↦ ⟨hxw, ?_⟩, fun ⟨hxw, hwu⟩ ↦ ⟨hxw, fun _ ↦ hwu.symm⟩⟩
      have hwu : w ≠ u.1 := fun heq ↦ u.2.2 (heq ▸ hxw)
      exact (himp hwu).symm
    rw [← hfilt, Finset.card_filter_add_card_filter_not, G.card_neighborFinset_eq_degree]
  have hswap : ∑ u : G.residualVerts x, ((G.neighborFinset x).filter (fun w ↦ G.Adj w u.1)).card =
      ∑ w ∈ G.neighborFinset x,
        (Finset.univ.filter (fun u : G.residualVerts x ↦ G.Adj w u.1)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hdeg_w : ∀ w ∈ G.neighborFinset x,
      (Finset.univ.filter (fun u : G.residualVerts x ↦ G.Adj w u.1)).card = G.degree w - 1 := by
    intro w hw
    have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp hw
    rw [← G.card_neighborFinset_eq_degree,
      ← Finset.card_erase_of_mem ((G.mem_neighborFinset w x).mpr hxw.symm)]
    refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
    · intro u hu
      have hwu : G.Adj w u.1 := (Finset.mem_filter.mp hu).2
      exact Finset.mem_erase.mpr ⟨u.2.1, (G.mem_neighborFinset w u.1).mpr hwu⟩
    · intro u₁ _ u₂ _ h
      exact Subtype.ext h
    · intro v hv
      obtain ⟨hvx, hvw⟩ := Finset.mem_erase.mp hv
      have hvw' : G.Adj w v := (G.mem_neighborFinset w v).mp hvw
      have hxv : ¬G.Adj x v := not_adj_of_cliqueFree_three hfree hxw.symm hvw'
      exact ⟨⟨v, hvx, hxv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw'⟩, rfl⟩
  have hsum_u : ∑ u : G.residualVerts x,
      (G.residualGraph u.1).degree ⟨x, ne_comm.mp u.2.1, fun h ↦ u.2.2 h.symm⟩ +
      ∑ u : G.residualVerts x, ((G.neighborFinset x).filter (fun w ↦ G.Adj w u.1)).card =
      Fintype.card (G.residualVerts x) * G.degree x := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ u : G.residualVerts x,
        (G.residualGraph u.1).degree ⟨x, ne_comm.mp u.2.1, fun h ↦ u.2.2 h.symm⟩ +
          ((G.neighborFinset x).filter (fun w ↦ G.Adj w u.1)).card = G.degree x := fun u ↦ by
      rw [hdeg_u u, hcomp_u u]
    simp only [hpt, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have htot : ∑ u : G.residualVerts x, ((G.neighborFinset x).filter (fun w ↦ G.Adj w u.1)).card =
      ∑ w ∈ G.neighborFinset x, (G.degree w - 1) := by
    rw [hswap]
    exact Finset.sum_congr rfl hdeg_w
  rw [htot, card_residualVerts_eq_of_adj] at hsum_u
  exact hsum_u

/-- Real-valued residual degree count over `G.residualVerts x` for a triangle-free finite simple
graph. -/
theorem sum_degree_residualGraph_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hfree : G.CliqueFree 3) (x : V) :
    ∑ u : G.residualVerts x,
        ((G.residualGraph u.1).degree ⟨x, ne_comm.mp u.2.1, fun h ↦ u.2.2 h.symm⟩ : ℝ) =
      ((Fintype.card V : ℝ) - (G.degree x : ℝ) - 1) * (G.degree x : ℝ) -
        ∑ w ∈ G.neighborFinset x, ((G.degree w : ℝ) - 1) := by
  have hnat := congrArg (Nat.cast (R := ℝ)) (sum_degree_residualGraph_add_eq G hfree x)
  have hcard_le : G.degree x + 1 ≤ Fintype.card V := degree_add_one_le_card G x
  have hcast_card : ((Fintype.card V - G.degree x - 1 : ℕ) : ℝ) =
      (Fintype.card V : ℝ) - (G.degree x : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have hcast_sum : ((∑ w ∈ G.neighborFinset x, (G.degree w - 1) : ℕ) : ℝ) =
      ∑ w ∈ G.neighborFinset x, ((G.degree w : ℝ) - 1) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hdw : 1 ≤ G.degree w := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨x, (G.mem_neighborFinset w x).mpr
        ((G.mem_neighborFinset x w).mp hw).symm⟩
    rw [Nat.cast_sub hdw, Nat.cast_one]
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, hcast_sum, hcast_card] at hnat
  linarith

/-! ### Centered First-Choice Estimate and Between-Group Variance -/

/-- On any graph with at most one vertex, `firstChoiceBias G x = 0`. -/
theorem firstChoiceBias_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) (x : V) : firstChoiceBias G x = 0 := by
  rw [firstChoiceBias_eq, firstChoiceMean_eq, G.greedyIndepMean_of_subsingleton,
    Fintype.card_eq_one_iff.mpr ⟨x, fun y ↦ Subsingleton.elim y x⟩]
  have : IsEmpty (G.residualVerts x) :=
    ⟨fun ⟨v, hv⟩ ↦ hv.1 (Subsingleton.elim v x)⟩
  rw [(G.residualGraph x).greedyIndepMean_of_isEmpty]
  norm_num

/-- For any triangle-free finite simple graph `G` on `2 ≤ Fintype.card V` vertices and every
vertex `x : V`, `|firstChoiceBias G x| ≤ coeffSeq (Fintype.card V) * G.degree x`. -/
theorem firstChoiceBias_abs_le_coeffSeq_mul_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : G.CliqueFree 3)
    (hn : 2 ≤ Fintype.card V) (x : V) :
    |firstChoiceBias G x| ≤ coeffSeq (Fintype.card V) * (G.degree x : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V)
  have hrec := mul_firstChoiceBias_eq_sum_neighbor_add_sum_residual G x
  have h1 : |∑ u ∈ G.neighborFinset x,
      ((G.residualGraph u).greedyIndepMean - (G.residualGraph x).greedyIndepMean)| ≤
      ∑ u ∈ G.neighborFinset x, ((G.degree u : ℝ) + (G.degree x : ℝ) - 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun u hu ↦
        abs_greedyIndepMean_residualGraph_sub_le_of_cliqueFree G hfree hu)
  have h2 : |∑ u : G.residualVerts x,
      firstChoiceBias (G.residualGraph u.1)
        ⟨x, ne_comm.mp u.2.1, fun h ↦ u.2.2 h.symm⟩| ≤
      ∑ u : G.residualVerts x,
        ((G.residualGraph u.1).degree ⟨x, ne_comm.mp u.2.1, fun h ↦ u.2.2 h.symm⟩ : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun u _ ↦ abs_firstChoiceBias_le_degree (G.residualGraph u.1) _)
  rw [sum_degree_residualGraph_eq G hfree x] at h2
  have hsum1 : ∑ u ∈ G.neighborFinset x, ((G.degree u : ℝ) + (G.degree x : ℝ) - 2) =
      (∑ u ∈ G.neighborFinset x, (G.degree u : ℝ)) +
        (G.degree x : ℝ) * ((G.degree x : ℝ) - 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    ring
  have hsum2 : ∑ w ∈ G.neighborFinset x, ((G.degree w : ℝ) - 1) =
      (∑ w ∈ G.neighborFinset x, (G.degree w : ℝ)) - (G.degree x : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
      nsmul_eq_mul, mul_one]
  have hmul : (Fintype.card V : ℝ) * |firstChoiceBias G x| ≤
      (G.degree x : ℝ) * ((Fintype.card V : ℝ) - 2) := by
    have htri : |(Fintype.card V : ℝ) * firstChoiceBias G x| ≤
        |∑ u ∈ G.neighborFinset x,
          ((G.residualGraph u).greedyIndepMean - (G.residualGraph x).greedyIndepMean)| +
        |∑ u : G.residualVerts x,
          firstChoiceBias (G.residualGraph u.1)
            ⟨x, ne_comm.mp u.2.1, fun h ↦ u.2.2 h.symm⟩| := by
      rw [hrec]
      exact abs_add_le _ _
    rw [abs_mul, abs_of_pos hn_pos] at htri
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hn_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hdiv
  rw [coeffSeq_of_two_le hn, div_eq_inv_mul]
  linarith

/-- Variance of `firstChoiceMean G` with respect to a uniformly random vertex `u ∈ V` equals the
uniform average of `firstChoiceBias G u ^ 2`. -/
theorem variance_firstChoiceMean_eq {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    let _ : MeasurableSpace V := ⊤
    ProbabilityTheory.variance (firstChoiceMean G)
      (ProbabilityTheory.uniformOn (Set.univ : Set V)) =
      (Fintype.card V : ℝ)⁻¹ * ∑ u : V, firstChoiceBias G u ^ 2 := by
  dsimp only
  let _ : MeasurableSpace V := ⊤
  rw [ProbabilityTheory.variance_eq_integral (Measurable.of_discrete).aemeasurable,
    TauCeti.Probability.integral_uniformOn_univ, TauCeti.Probability.integral_uniformOn_univ,
    smul_eq_mul, smul_eq_mul, ← greedyIndepMean_eq_avg_firstChoiceMean G]
  refine congrArg _ (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [firstChoiceBias_eq, sub_sq_comm]

/-- Cleared-denominator sum bound on squared first-choice biases for any finite triangle-free
simple graph `G`. -/
theorem sum_firstChoiceBias_sq_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hfree : G.CliqueFree 3) :
    ∑ u : V, firstChoiceBias G u ^ 2 ≤
      coeffSeq (Fintype.card V) ^ 2 * ∑ u : V, (G.degree u : ℝ) ^ 2 := by
  by_cases hn : Fintype.card V ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn
    have hzero : ∑ u : V, firstChoiceBias G u ^ 2 = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by
        rw [firstChoiceBias_of_subsingleton G u, zero_pow two_ne_zero]
    rw [hzero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hn2 : 2 ≤ Fintype.card V := by omega
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have habs : |firstChoiceBias G u| ≤ coeffSeq (Fintype.card V) * (G.degree u : ℝ) :=
      firstChoiceBias_abs_le_coeffSeq_mul_degree G hfree hn2 u
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, mul_pow] at hsq
    exact hsq

/-- For every nonempty finite triangle-free simple graph `G`, the average squared first-choice
bias is at most `coeffSeq (Fintype.card V) ^ 2` times the average squared vertex degree. -/
theorem avg_firstChoiceBias_sq_le {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hfree : G.CliqueFree 3) :
    (Fintype.card V : ℝ)⁻¹ * ∑ u : V, firstChoiceBias G u ^ 2 ≤
      coeffSeq (Fintype.card V) ^ 2 *
        ((Fintype.card V : ℝ)⁻¹ * ∑ u : V, (G.degree u : ℝ) ^ 2) := by
  have hinv_pos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sum_firstChoiceBias_sq_le G hfree) hinv_pos.le

/-- Uniform-vertex variance bound for `firstChoiceMean G` on any nonempty finite triangle-free
simple graph `G`. -/
theorem variance_firstChoiceMean_le {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hfree : G.CliqueFree 3) :
    let _ : MeasurableSpace V := ⊤
    ProbabilityTheory.variance (firstChoiceMean G)
      (ProbabilityTheory.uniformOn (Set.univ : Set V)) ≤
      coeffSeq (Fintype.card V) ^ 2 *
        ((Fintype.card V : ℝ)⁻¹ * ∑ u : V, (G.degree u : ℝ) ^ 2) := by
  dsimp only
  rw [variance_firstChoiceMean_eq G]
  exact avg_firstChoiceBias_sq_le G hfree

end Papers.arxiv_2609_14826

end
