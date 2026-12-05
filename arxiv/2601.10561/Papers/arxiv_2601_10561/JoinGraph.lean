module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Andoyo, "(a,b)-Fibonacci-Legendre
   Cordial Graphs and k-Pisano-Legendre Primes", arXiv:2601.10561,
   https://arxiv.org/abs/2601.10561, DOI: https://doi.org/10.62072/acm.2026.09011. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Papers.arxiv_2601_10561.CoronaGraphs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Join with Disjoint Unions: Edge-Imbalance Identity and Simple-Graph Obstruction

This module formalizes the join construction in Section 3 (Theorem 3.6) of J. D. Andoyo,
*`(a,b)`-Fibonacci-Legendre Cordial Graphs and `k`-Pisano-Legendre Primes* (`arXiv:2601.10561v1`),
under standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers:

- The explicit vertex bijection `joinDisjointUnionLabelEquiv` on
  `G.join (SimpleGraph.disjointUnion G_fam)` and its exact induced edge-label difference
  `e(0) - e(1) = |E(G)| - (k + 1)(m + (π_p(0, b) - 1)^2)`, covering both `p ≡ ±1 (mod 8)` and
  `m = 0`, instantiated on `K_{29} + 29 P_{29}` modulo `p = 31` (`e(0) - e(1) = -463`).
- Complete simple-graph analysis explaining why no simple graph realizes the cordial join conclusion
  under the hypotheses of Theorem 3.6:
  1. When `¬ (p : ℤ) ∣ b`, `π_p(0, b) = π_p(0, 1)` is even and at least `4`, so `k` is even
     (`k ≠ -1`); for `k ≥ 0` the required size `(k + 1)(m + r^2) + ε ≥ r^2 - 1` strictly exceeds
     `r.choose 2`, while for `k ≤ -2` it is negative
     (`not_exists_simpleGraph_join_size_of_not_dvd`).
  2. When `(p : ℤ) ∣ b` (e.g. `b = 7`, `p = 7 ≡ -1 (mod 8)`, `k = -1`, `m = 0`, `ε = 0`, with
     `(0, 7) ≠ (0, 0)`), `π_p(0, b) = 1` and `r = 0`, so all order and size hypotheses hold on
     `⊥ : SimpleGraph (Fin 0)` yet the order-`0` join graph is disconnected and therefore not a
     `(0, b)`-FLC graph (`counterexample_join_disjointUnion_dvd_not_connected`,
     `not_exists_join_disjointUnion_cordial_witness`).

## Main declarations

- `Papers.arxiv_2601_10561.joinDisjointUnionLabelEquiv`: explicit vertex bijection on
  `V ⊕ Σ j : Fin r, W j`.
- `Papers.arxiv_2601_10561.edgeLabelCount_join_disjointUnion_sub`,
  `Papers.arxiv_2601_10561.exists_edgeLabelCount_join_disjointUnion_sub`,
  `Papers.arxiv_2601_10561.edgeLabelCount_join_disjointUnion_sub_thirty_one`: exact edge-label
  imbalance formula and concrete modulo-`31` evaluation.
- `Papers.arxiv_2601_10561.not_exists_simpleGraph_join_size_of_not_dvd`,
  `Papers.arxiv_2601_10561.counterexample_join_disjointUnion_dvd_not_connected`,
  `Papers.arxiv_2601_10561.not_exists_join_disjointUnion_cordial_witness`: simple-graph size
  obstruction, `p ∣ b` counterexample, and complete non-realizability theorem.

## Source correspondence

Source file: `_a,b_-Fibonacci-Legendre_Cordial_Graphs.tex`
(`arXiv:2601.10561v1`), Section 3, Theorem 3.6 (`\label{thm6}`, L833–877):
- Vertex bijection (L839–844): `joinDisjointUnionLabelEquiv`.
- Edge-label difference derivation (L846–875): `edgeLabelCount_join_disjointUnion_sub`,
  `exists_edgeLabelCount_join_disjointUnion_sub`,
  `edgeLabelCount_join_disjointUnion_sub_thirty_one`.
- Simple-graph size obstruction and `p ∣ b` counterexample (L833–836):
  `not_exists_simpleGraph_join_size_of_not_dvd`,
  `counterexample_join_disjointUnion_dvd_not_connected`,
  `not_exists_join_disjointUnion_cordial_witness`.
-/

public section

namespace Papers.arxiv_2601_10561

/-! ### 1. Join and Disjoint-Union Edge-Filter Decompositions -/

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma sym2_map_mk {α β : Type*} (g : α → β) (x y : α) :
    Sym2.map g s(x, y) = s(g x, g y) :=
  rfl

private lemma join_card_and_edgeLabelCount {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (a b : ℤ) (p : ℕ) [Fact p.Prime] (f : V ⊕ W → ℕ) :
    (G.join H).edgeFinset.card =
        G.edgeFinset.card + H.edgeFinset.card + Fintype.card V * Fintype.card W ∧
      edgeLabelCount (G.join H) a b p f 1 =
        edgeLabelCount G a b p (fun u ↦ f (Sum.inl u)) 1 +
          edgeLabelCount H a b p (fun w ↦ f (Sum.inr w)) 1 +
          (((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset W)).filter
            fun uw ↦ inducedEdgeLabel a b p f s(Sum.inl uw.1, Sum.inr uw.2) = 1).card := by
  have hgen : ∀ (Q : Sym2 (V ⊕ W) → Prop) [DecidablePred Q],
      ((G.join H).edgeFinset.filter Q).card =
        (G.edgeFinset.filter fun e ↦ Q (Sym2.map Sum.inl e)).card +
          (H.edgeFinset.filter fun e ↦ Q (Sym2.map Sum.inr e)).card +
          (((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset W)).filter
            fun uw ↦ Q s(Sum.inl uw.1, Sum.inr uw.2)).card := fun Q _ ↦ by
    have h2 := two_mul_card_edgeFinset_filter (G.join H) Q
    rw [card_filter_sum_prod_symm (fun x y ↦ (G.join H).Adj x y ∧ Q s(x, y))
      (fun x y ↦ by rw [(G.join H).adj_comm, Sym2.eq_swap])] at h2
    have hL :
        ((Finset.univ : Finset (V × V)).filter
            fun uv ↦ G.Adj uv.1 uv.2 ∧ Q s(.inl uv.1, .inl uv.2)).card =
          2 * (G.edgeFinset.filter fun e ↦ Q (Sym2.map Sum.inl e)).card := by
      rw [two_mul_card_edgeFinset_filter]
      congr 1
    have hR :
        ((Finset.univ : Finset (W × W)).filter
            fun wz ↦ H.Adj wz.1 wz.2 ∧ Q s(.inr wz.1, .inr wz.2)).card =
          2 * (H.edgeFinset.filter fun e ↦ Q (Sym2.map Sum.inr e)).card := by
      rw [two_mul_card_edgeFinset_filter]
      congr 1
    have hC :
        ((Finset.univ : Finset (V × W)).filter
            fun uw ↦ (G.join H).Adj (.inl uw.1) (.inr uw.2) ∧ Q s(.inl uw.1, .inr uw.2)) =
          ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset W)).filter
            fun uw ↦ Q s(Sum.inl uw.1, Sum.inr uw.2) := by
      ext ⟨u, w⟩; simp
    simp only [SimpleGraph.join_adj_inl, SimpleGraph.join_adj_inr] at h2
    rw [hL, hR, hC] at h2; omega
  refine ⟨?_, ?_⟩
  · simpa only [Finset.filter_true_of_mem (fun _ _ ↦ trivial), Finset.card_product,
      Finset.card_univ] using hgen (fun _ ↦ True)
  · rw [edgeLabelCount_eq_filter_card, hgen]
    simp only [inducedEdgeLabel_map, Function.comp_def, ← edgeLabelCount_eq_filter_card]

private lemma disjointUnion_card_and_edgeLabelCount {ι : Type*} [Fintype ι]
    {W : ι → Type*} [∀ j, Fintype (W j)]
    (G_fam : ∀ j, SimpleGraph (W j)) [∀ j, DecidableRel (G_fam j).Adj]
    [DecidableRel (SimpleGraph.disjointUnion G_fam).Adj]
    (a b : ℤ) (p : ℕ) [Fact p.Prime] (g : (Σ j, W j) → ℕ) :
    (SimpleGraph.disjointUnion G_fam).edgeFinset.card = ∑ j : ι, (G_fam j).edgeFinset.card ∧
      edgeLabelCount (SimpleGraph.disjointUnion G_fam) a b p g 1 =
        ∑ j : ι, edgeLabelCount (G_fam j) a b p (fun w ↦ g ⟨j, w⟩) 1 := by
  classical
  have hgen : ∀ (Q : Sym2 (Σ j, W j) → Prop) [DecidablePred Q],
      ((SimpleGraph.disjointUnion G_fam).edgeFinset.filter Q).card =
        ∑ j : ι, ((G_fam j).edgeFinset.filter fun e ↦ Q (Sym2.map (Sigma.mk j) e)).card :=
    fun Q _ ↦ by
      have h2 := two_mul_card_edgeFinset_filter (SimpleGraph.disjointUnion G_fam) Q
      have hsum :
          ((Finset.univ : Finset ((Σ j, W j) × (Σ j, W j))).filter
              fun xy ↦ (SimpleGraph.disjointUnion G_fam).Adj xy.1 xy.2 ∧ Q s(xy.1, xy.2)).card =
            2 * ∑ j : ι,
              ((G_fam j).edgeFinset.filter fun e ↦ Q (Sym2.map (Sigma.mk j) e)).card := by
        rw [Finset.mul_sum]
        simp_rw [two_mul_card_edgeFinset_filter (G_fam _)]
        simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        · refine Finset.sum_congr rfl fun v _ ↦
            ite_congr (by simp [SimpleGraph.disjointUnion_adj]) (fun _ ↦ rfl) (fun _ ↦ rfl)
        · exact Finset.sum_eq_zero fun v _ ↦ by simp [SimpleGraph.disjointUnion_adj, hji.symm]
      rw [hsum] at h2; omega
  refine ⟨?_, ?_⟩
  · simpa only [Finset.filter_true_of_mem (fun _ _ ↦ trivial)] using hgen (fun _ ↦ True)
  · rw [edgeLabelCount_eq_filter_card, hgen]
    simp only [inducedEdgeLabel_map, Function.comp_def, ← edgeLabelCount_eq_filter_card]

/-! ### 2. Explicit Join Bijection and Exact Edge-Label Difference -/

/-- Canonical vertex bijection on `V ⊕ (Σ j : Fin r, W j)` (where `r = Int.pisanoHoradam 0 b p - 1`
and `|V| = |W j| = r`), mapping `Sum.inl v` to `(eV v).val * π` and `Sum.inr ⟨j, w⟩` to
`(j.val + 1) + (eW j w).val * π`. -/
noncomputable def joinDisjointUnionLabelEquiv {V : Type*} [Fintype V] (b : ℤ) (p : ℕ)
    [Fact p.Prime] {r : ℕ} (hr : r = Int.pisanoHoradam 0 b p - 1)
    {W : Fin r → Type*} [∀ j, Fintype (W j)]
    (eV : V ≃ Fin r) (eW : ∀ j, W j ≃ Fin r) :
    (V ⊕ Σ j : Fin r, W j) ≃ Fin (Fintype.card (V ⊕ Σ j : Fin r, W j)) :=
  let π := Int.pisanoHoradam 0 b p
  have hπ : 0 < π := Int.pisanoHoradam_pos 0 b (Fact.out : p.Prime).pos
  let eSigma : (Σ j : Fin r, W j) ≃ Fin (π - 1) × Fin r :=
    ((Equiv.sigmaCongrRight eW).trans (Equiv.sigmaEquivProd (Fin r) (Fin r))).trans
      ((finCongr hr).prodCongr (Equiv.refl (Fin r)))
  have hcard : Fintype.card (V ⊕ Σ j : Fin r, W j) = r * π := by
    have hV : Fintype.card V = r := by simpa using Fintype.card_congr eV
    have hS : Fintype.card (Σ j : Fin r, W j) = (π - 1) * r := by
      simpa using Fintype.card_congr eSigma
    rw [Fintype.card_sum, hV, hS, ← hr]
    calc r + r * r = r * (1 + r) := by ring
      _ = r * π := by congr 1; omega
  ((eV.sumCongr (eSigma.trans (Equiv.prodComm (Fin (π - 1)) (Fin r)))).trans
    (blockRemEquiv r π hπ)).trans (finCongr hcard.symm)

@[simp]
lemma joinDisjointUnionLabelEquiv_val_inl {V : Type*} [Fintype V] (b : ℤ) (p : ℕ)
    [Fact p.Prime] {r : ℕ} (hr : r = Int.pisanoHoradam 0 b p - 1)
    {W : Fin r → Type*} [∀ j, Fintype (W j)]
    (eV : V ≃ Fin r) (eW : ∀ j, W j ≃ Fin r) (v : V) :
    (joinDisjointUnionLabelEquiv b p hr eV eW (Sum.inl v)).val =
      (eV v).val * Int.pisanoHoradam 0 b p := by
  simp [joinDisjointUnionLabelEquiv]

@[simp]
lemma joinDisjointUnionLabelEquiv_val_inr {V : Type*} [Fintype V] (b : ℤ) (p : ℕ)
    [Fact p.Prime] {r : ℕ} (hr : r = Int.pisanoHoradam 0 b p - 1)
    {W : Fin r → Type*} [∀ j, Fintype (W j)]
    (eV : V ≃ Fin r) (eW : ∀ j, W j ≃ Fin r) (j : Fin r) (w : W j) :
    (joinDisjointUnionLabelEquiv b p hr eV eW (Sum.inr ⟨j, w⟩)).val =
      (j.val + 1) + (eW j w).val * Int.pisanoHoradam 0 b p := by
  simp [joinDisjointUnionLabelEquiv]

/-- Exact edge-label difference for the join graph `G.join (SimpleGraph.disjointUnion G_fam)` under
`joinDisjointUnionLabelEquiv`: for any `k`-Pisano-Legendre prime `p` relative to `(0, b)` satisfying
`p ≡ ±1 (mod 8)` or `m = 0`, where `G` has order `r = π_p(0, b) - 1` and each `G_fam j` has order
`r` and size `m`, `e(0) - e(1) = |E(G)| - (k + 1)(m + r^2)`. -/
theorem edgeLabelCount_join_disjointUnion_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    (b k : ℤ) (p m : ℕ) [Fact p.Prime] {r : ℕ} (hr : r = Int.pisanoHoradam 0 b p - 1)
    {W : Fin r → Type*} [∀ j, Fintype (W j)]
    (G_fam : ∀ j, SimpleGraph (W j))
    (eV : V ≃ Fin r) (eW : ∀ j, W j ≃ Fin r)
    (hpl : IsPisanoLegendrePrime 0 b p k)
    (hH_size : ∀ j, (G_fam j).edgeSet.ncard = m)
    (hmod : ((p : ℤ) ≡ 1 [ZMOD 8] ∨ (p : ℤ) ≡ -1 [ZMOD 8]) ∨ m = 0) :
    (edgeLabelCount (G.join (SimpleGraph.disjointUnion G_fam)) 0 b p
        (fun x ↦ (joinDisjointUnionLabelEquiv b p hr eV eW x).val) 0 : ℤ) -
      (edgeLabelCount (G.join (SimpleGraph.disjointUnion G_fam)) 0 b p
        (fun x ↦ (joinDisjointUnionLabelEquiv b p hr eV eW x).val) 1 : ℤ) =
      (G.edgeSet.ncard : ℤ) - (k + 1) * ((m : ℤ) + (r : ℤ) ^ 2) := by
  classical
  let π := Int.pisanoHoradam 0 b p
  have hπ : 0 < π := Int.pisanoHoradam_pos 0 b hpl.prime.pos
  let f := fun x ↦ (joinDisjointUnionLabelEquiv b p hr eV eW x).val
  have hsum01 := edgeLabelCount_zero_add_one
    (G.join (SimpleGraph.disjointUnion G_fam)) 0 b hpl.ne_two f
  obtain ⟨hjoin_card, hjoin_cnt⟩ := join_card_and_edgeLabelCount
    G (SimpleGraph.disjointUnion G_fam) 0 b p f
  obtain ⟨hdu_card, hdu_cnt⟩ := disjointUnion_card_and_edgeLabelCount
    G_fam 0 b p (fun x ↦ f (Sum.inr x))
  have hVcard : Fintype.card V = r := by simpa using Fintype.card_congr eV
  have hWcard : ∀ j : Fin r, Fintype.card (W j) = r := fun j ↦ by
    simpa using Fintype.card_congr (eW j)
  have hScard : Fintype.card (Σ j : Fin r, W j) = r * r := by simp [hWcard]
  have hshift_r :
      ((Finset.univ : Finset (Fin r)).filter
          fun j ↦ legendreSym p (abFib 0 b (j.val + 1)) = 1).card =
        (pisanoLegendreSet 0 b p 1).card := hr ▸ card_filter_fin_pred_shift_one b p
  have hleft0 : edgeLabelCount G 0 b p (fun u ↦ f (Sum.inl u)) 1 = 0 := by
    rw [funext fun u ↦ joinDisjointUnionLabelEquiv_val_inl b p hr eV eW u]
    exact edgeLabelCount_mul_period_eq_zero G b hpl.ne_two (fun u ↦ (eV u).val)
  have hright_cnt :
      (∑ j : Fin r, edgeLabelCount (G_fam j) 0 b p (fun w ↦ f (Sum.inr ⟨j, w⟩)) 1) =
        m * (pisanoLegendreSet 0 b p 1).card := by
    have heach : ∀ j : Fin r,
        edgeLabelCount (G_fam j) 0 b p (fun w ↦ f (Sum.inr ⟨j, w⟩)) 1 =
          if legendreSym p (abFib 0 b (j.val + 1)) = 1 then m else 0 := fun j ↦ by
      rw [funext fun w ↦ joinDisjointUnionLabelEquiv_val_inr b p hr eV eW j w]
      exact edgeLabelCount_const_shift (G_fam j) b hpl.ne_two (fun w ↦ (eW j w).val)
        (hH_size j) hmod
    simp only [heach, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm m, hshift_r]
  have hcross_cnt :
      (((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset (Σ j : Fin r, W j))).filter
          fun uw ↦ inducedEdgeLabel 0 b p f s(Sum.inl uw.1, Sum.inr uw.2) = 1).card =
        r * r * (pisanoLegendreSet 0 b p 1).card := by
    have hbij :
        (((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset (Σ j : Fin r, W j))).filter
            fun uw ↦ inducedEdgeLabel 0 b p f s(Sum.inl uw.1, Sum.inr uw.2) = 1).card =
          ((Finset.univ : Finset V) ×ˢ
            ((Finset.univ : Finset (Σ j : Fin r, W j)).filter
              fun x ↦ legendreSym p (abFib 0 b (x.1.val + 1)) = 1)).card := by
      congr 1; ext ⟨u, ⟨j, w⟩⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        inducedEdgeLabel_eq_one_iff 0 b hpl.ne_two, edgeWeightSum_mk, f,
        joinDisjointUnionLabelEquiv_val_inl, joinDisjointUnionLabelEquiv_val_inr,
        legendreSym_abFib_mul_add_shift]
    have hsigma :
        ((Finset.univ : Finset (Σ j : Fin r, W j)).filter
            fun x ↦ legendreSym p (abFib 0 b (x.1.val + 1)) = 1).card =
          r * (pisanoLegendreSet 0 b p 1).card := by
      rw [Finset.card_filter, Fintype.sum_sigma]
      have hinner : ∀ j : Fin r,
          (∑ _w : W j, if legendreSym p (abFib 0 b (j.val + 1)) = 1 then 1 else 0) =
            if legendreSym p (abFib 0 b (j.val + 1)) = 1 then r else 0 := fun j ↦ by
        split_ifs
        · simp [hWcard j]
        · simp
      simp only [hinner, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm r, hshift_r]
    rw [hbij, Finset.card_product, Finset.card_univ, hVcard, hsigma, mul_assoc]
  have hdu_card' : (SimpleGraph.disjointUnion G_fam).edgeFinset.card = r * m := by
    rw [hdu_card]
    simp [fun j ↦ (ncard_edgeSet_eq_card_edgeFinset (G_fam j)).symm.trans (hH_size j)]
  have htot :
      (edgeLabelCount (G.join (SimpleGraph.disjointUnion G_fam)) 0 b p f 0 : ℤ) -
        (edgeLabelCount (G.join (SimpleGraph.disjointUnion G_fam)) 0 b p f 1 : ℤ) =
      ((G.join (SimpleGraph.disjointUnion G_fam)).edgeFinset.card : ℤ) -
        2 * (edgeLabelCount (G.join (SimpleGraph.disjointUnion G_fam)) 0 b p f 1 : ℤ) := by omega
  have htwo := two_mul_card_pisanoLegendreSet_one hpl
  rw [htot, hjoin_card, hdu_card', hVcard, hScard, hjoin_cnt, hleft0, hdu_cnt, hright_cnt,
    hcross_cnt, zero_add, ncard_edgeSet_eq_card_edgeFinset]
  push_cast
  rw [show (r : ℤ) = (π : ℤ) - 1 from hr ▸ Nat.cast_sub hπ]
  linear_combination -((m : ℤ) + ((π : ℤ) - 1) ^ 2) * htwo

/-- Cardinality-binder form of `edgeLabelCount_join_disjointUnion_sub`: for `G` of order
`r = Int.pisanoHoradam 0 b p - 1` and a family `G_fam` of `r` graphs each of order `r` and size `m`,
there exists a vertex bijection realizing `e(0) - e(1) = |E(G)| - (k + 1)(m + r^2)`. -/
theorem exists_edgeLabelCount_join_disjointUnion_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    (b k : ℤ) (p m : ℕ) [Fact p.Prime]
    {W : Fin (Int.pisanoHoradam 0 b p - 1) → Type*} [∀ j, Fintype (W j)]
    (G_fam : ∀ j, SimpleGraph (W j))
    (hpl : IsPisanoLegendrePrime 0 b p k)
    (hV : Fintype.card V = Int.pisanoHoradam 0 b p - 1)
    (hW : ∀ j, Fintype.card (W j) = Int.pisanoHoradam 0 b p - 1)
    (hH_size : ∀ j, (G_fam j).edgeSet.ncard = m)
    (hmod : ((p : ℤ) ≡ 1 [ZMOD 8] ∨ (p : ℤ) ≡ -1 [ZMOD 8]) ∨ m = 0) :
    ∃ f : (V ⊕ Σ j, W j) ≃ Fin (Fintype.card (V ⊕ Σ j, W j)),
      (edgeLabelCount (G.join (SimpleGraph.disjointUnion G_fam)) 0 b p
          (fun x ↦ (f x).val) 0 : ℤ) -
        (edgeLabelCount (G.join (SimpleGraph.disjointUnion G_fam)) 0 b p
          (fun x ↦ (f x).val) 1 : ℤ) =
        (G.edgeSet.ncard : ℤ) -
          (k + 1) * ((m : ℤ) + (Int.pisanoHoradam 0 b p - 1 : ℤ) ^ 2) := by
  refine ⟨joinDisjointUnionLabelEquiv b p rfl (Fintype.equivFinOfCardEq hV)
    (fun j ↦ Fintype.equivFinOfCardEq (hW j)), ?_⟩
  have hsub := edgeLabelCount_join_disjointUnion_sub G b k p m rfl G_fam
    (Fintype.equivFinOfCardEq hV) (fun j ↦ Fintype.equivFinOfCardEq (hW j)) hpl hH_size hmod
  rwa [Nat.cast_sub (Int.pisanoHoradam_pos 0 b hpl.prime.pos), Nat.cast_one] at hsub

local instance instFactPrimeThirtyOne : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- Non-degenerate concrete instantiation of `edgeLabelCount_join_disjointUnion_sub` at `b = 1`,
`p = 31` (`0`-Pisano-Legendre prime with `31 ≡ -1 (mod 8)` and `r = 29`), `G = K_{29}` (`406`
edges), and `29` copies of `pathGraph 29` (`m = 28` edges each), yielding exact edge-label
difference `406 - (0 + 1)(28 + 29^2) = -463`. -/
theorem edgeLabelCount_join_disjointUnion_sub_thirty_one :
    (edgeLabelCount
        ((⊤ : SimpleGraph (Fin 29)).join
          (SimpleGraph.disjointUnion (fun _ : Fin 29 ↦ SimpleGraph.pathGraph 29))) 0 1 31
        (fun x ↦
          (joinDisjointUnionLabelEquiv 1 31 (by rw [pisanoHoradam_zero_one_thirty_one])
            (Equiv.refl (Fin 29)) (fun _ ↦ Equiv.refl (Fin 29)) x).val) 0 : ℤ) -
      (edgeLabelCount
        ((⊤ : SimpleGraph (Fin 29)).join
          (SimpleGraph.disjointUnion (fun _ : Fin 29 ↦ SimpleGraph.pathGraph 29))) 0 1 31
        (fun x ↦
          (joinDisjointUnionLabelEquiv 1 31 (by rw [pisanoHoradam_zero_one_thirty_one])
            (Equiv.refl (Fin 29)) (fun _ ↦ Equiv.refl (Fin 29)) x).val) 1 : ℤ) =
      -463 := by
  have hpath : ∀ _ : Fin 29, (SimpleGraph.pathGraph 29).edgeSet.ncard = 28 := fun _ ↦ by
    rw [ncard_edgeSet_eq_card_edgeFinset, ← Fintype.card_fin 28, ← Finset.card_univ]
    refine (Finset.card_bij (fun i : Fin 28 ↦ fun _ ↦ s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩))
      (fun i _ ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun e he ↦ ?_)).symm
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
      exact Or.inl rfl
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (Fin.mk.inj h1)
      · have := Fin.mk.inj h1; have := Fin.mk.inj h2; omega
    · induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
      rcases he with huv | hvu
      · exact ⟨⟨u.val, by omega⟩, Finset.mem_univ _, Sym2.eq_iff.mpr (Or.inl ⟨rfl, Fin.ext huv⟩)⟩
      · exact ⟨⟨v.val, by omega⟩, Finset.mem_univ _, Sym2.eq_iff.mpr (Or.inr ⟨rfl, Fin.ext hvu⟩)⟩
  have htop : ((⊤ : SimpleGraph (Fin 29)).edgeSet.ncard : ℤ) = 406 := by
    rw [ncard_edgeSet_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  have hsub := edgeLabelCount_join_disjointUnion_sub
    (⊤ : SimpleGraph (Fin 29)) 1 0 31 28 (by rw [pisanoHoradam_zero_one_thirty_one])
    (fun _ ↦ SimpleGraph.pathGraph 29) (Equiv.refl (Fin 29)) (fun _ ↦ Equiv.refl (Fin 29))
    isPisanoLegendrePrime_zero_one_thirty_one hpath (Or.inl (Or.inr (by decide)))
  rw [htop] at hsub; norm_num at hsub; exact hsub

/-! ### 3. Simple-Graph Size Obstruction and `p ∣ b` Counterexample -/

/-- Simple-graph size obstruction (for every integer `k : ℤ`, without even requiring `-1 ≤ k`):
whenever `¬ (p : ℤ) ∣ b` and `p` is a `k`-Pisano-Legendre prime relative to `(0, b)`, `k` is even,
so no simple graph `G` on `r = Int.pisanoHoradam 0 b p - 1` vertices can have size
`(k + 1)(m + r^2) + ε` for `ε ∈ {-1, 0, 1}` (exceeding `r.choose 2` when `0 ≤ k` and negative when
`k ≤ -2`). -/
theorem not_exists_simpleGraph_join_size_of_not_dvd {V : Type*} [Fintype V] (b k ε : ℤ) (p m : ℕ)
    (hpl : IsPisanoLegendrePrime 0 b p k) (hb : ¬ (p : ℤ) ∣ b)
    (hε : ε ∈ ({-1, 0, 1} : Set ℤ)) (hV : Fintype.card V = Int.pisanoHoradam 0 b p - 1) :
    ¬ ∃ G : SimpleGraph V,
      (G.edgeSet.ncard : ℤ) =
        (k + 1) * ((m : ℤ) + (Int.pisanoHoradam 0 b p - 1 : ℤ) ^ 2) + ε := by
  classical
  rintro ⟨G, hsize⟩
  have : Fact p.Prime := ⟨hpl.prime⟩
  obtain ⟨⟨t, ht⟩, hπ4⟩ := four_le_and_even_pisanoHoradam_of_not_dvd hpl hb
  set r := Int.pisanoHoradam 0 b p - 1
  have hr3 : 3 ≤ r := by omega
  have htwo := two_mul_card_pisanoLegendreSet_one hpl
  have hk_even : (Int.pisanoHoradam 0 b p : ℤ) = (t : ℤ) + (t : ℤ) := by exact_mod_cast ht
  have hk_dichot : 0 ≤ k ∨ k ≤ -2 := by omega
  rw [← show (r : ℤ) = (Int.pisanoHoradam 0 b p : ℤ) - 1 by
    rw [Nat.cast_sub (by omega : 1 ≤ Int.pisanoHoradam 0 b p), Nat.cast_one]] at hsize
  have hr_ge : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr3
  rcases hk_dichot with hk0 | hkn
  · have hmax_nat : G.edgeSet.ncard ≤ r * (r - 1) := by
      rw [ncard_edgeSet_eq_card_edgeFinset]
      exact le_trans SimpleGraph.card_edgeFinset_le_card_choose_two
        (by rw [hV, Nat.choose_two_right]; exact Nat.div_le_self _ 2)
    have hmax : (G.edgeSet.ncard : ℤ) ≤ (r : ℤ) * ((r : ℤ) - 1) := by
      have hsub : ((r * (r - 1) : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)]; simp
      exact hsub ▸ Int.ofNat_le.mpr hmax_nat
    have hε_ge : -1 ≤ ε := by rcases hε with rfl | rfl | rfl <;> omega
    have hrhs_ge : (r : ℤ) ^ 2 - 1 ≤ (k + 1) * ((m : ℤ) + (r : ℤ) ^ 2) + ε := by
      have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ k + 1)
        (by positivity : (0 : ℤ) ≤ (m : ℤ) + (r : ℤ) ^ 2)
      linarith
    nlinarith
  · have hε_le : ε ≤ 1 := by rcases hε with rfl | rfl | rfl <;> omega
    have hnonneg : (0 : ℤ) ≤ (G.edgeSet.ncard : ℤ) := Nat.cast_nonneg _
    have hrhs_neg : (k + 1) * ((m : ℤ) + (r : ℤ) ^ 2) + ε ≤ -((r : ℤ) ^ 2) + 1 := by
      have := mul_le_mul_of_nonneg_right (by omega : k + 1 ≤ -1)
        (by positivity : (0 : ℤ) ≤ (m : ℤ) + (r : ℤ) ^ 2)
      linarith
    nlinarith

/-- Degenerate `p ∣ b` counterexample (`b = 7`, `(0, 7) ≠ (0, 0)`, `p = 7 ≡ -1 (mod 8)`,
`k = -1 ≥ -1`, `m = 0`, `ε = 0`): `7` is a `(-1)`-Pisano-Legendre prime relative to `(0, 7)` with
`π_7(0, 7) = 1`, so `r = 0`, all order and size hypotheses hold on `⊥ : SimpleGraph (Fin 0)`, yet
the resulting order-`0` join graph is disconnected and therefore is not a `(0, 7)`-FLC graph
modulo `7`. -/
theorem counterexample_join_disjointUnion_dvd_not_connected :
    ((0 : ℤ), (7 : ℤ)) ≠ (0, 0) ∧
      IsPisanoLegendrePrime 0 7 7 (-1) ∧
      (7 : ℤ) ≡ -1 [ZMOD 8] ∧
      Int.pisanoHoradam 0 7 7 = 1 ∧
      (((⊥ : SimpleGraph (Fin 0)).edgeSet.ncard : ℤ) =
        (-1 + 1) * ((0 : ℤ) + (Int.pisanoHoradam 0 7 7 - 1 : ℤ) ^ 2) + 0) ∧
      ¬ ((⊥ : SimpleGraph (Fin 0)).join
          (SimpleGraph.disjointUnion (fun _ : Fin 0 ↦ (⊥ : SimpleGraph (Fin 0))))).Connected ∧
      ¬ IsFibLegendreCordialGraph
          ((⊥ : SimpleGraph (Fin 0)).join
            (SimpleGraph.disjointUnion (fun _ : Fin 0 ↦ (⊥ : SimpleGraph (Fin 0))))) 0 7 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpi : Int.pisanoHoradam 0 7 7 = 1 := by
    have hdvd : Int.pisanoHoradam 0 7 7 ∣ 1 := by
      rw [Int.pisanoHoradam_dvd_iff_periodic 0 7 (by decide), Int.periodic_zmod_horadam_iff]
      decide
    exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hdvd)
      (Int.pisanoHoradam_pos 0 7 (by decide))
  have hpl : IsPisanoLegendrePrime 0 7 7 (-1) := by
    rw [isPisanoLegendrePrime_iff_of_prime]
    refine ⟨by decide, ?_⟩
    rw [pisanoLegendreIndex_apply]; simp only [pisanoLegendreSet_eq, hpi]; decide +revert
  have hnot_conn :
      ¬ ((⊥ : SimpleGraph (Fin 0)).join
          (SimpleGraph.disjointUnion (fun _ : Fin 0 ↦ (⊥ : SimpleGraph (Fin 0))))).Connected :=
    fun hconn ↦ by
      rcases hconn.nonempty with ⟨i | ⟨j, _⟩⟩
      · exact Fin.elim0 i
      · exact Fin.elim0 j
  refine ⟨by decide, hpl, by decide, hpi, ?_, hnot_conn,
    fun hflc ↦ hnot_conn ((isFibLegendreCordialGraph_iff _ 0 7 7).mp hflc).1⟩
  rw [hpi, ncard_edgeSet_eq_card_edgeFinset]; decide

private lemma pisanoHoradam_zero_b_eq_one_of_dvd {b : ℤ} {p : ℕ} (hp : 0 < p)
    (hdvd : (p : ℤ) ∣ b) : Int.pisanoHoradam 0 b p = 1 := by
  have hb0 : (b : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hdvd
  have hper1 :
      Function.Periodic
        (fun n ↦ ((LinearRecurrence.horadam (0 : ℤ) b 1 1 n : ℤ) : ZMod p)) 1 := by
    rw [Int.periodic_zmod_horadam_iff]
    simp [LinearRecurrence.horadam_add_two, hb0]
  have hdvd1 : Int.pisanoHoradam 0 b p ∣ 1 :=
    (Int.pisanoHoradam_dvd_iff_periodic 0 b hp).mpr hper1
  exact Nat.le_antisymm (Nat.le_of_dvd Nat.one_pos hdvd1) (Int.pisanoHoradam_pos 0 b hp)

/-- Complete non-realizability theorem across both `p ∤ b` and `p ∣ b`: no finite simple graph `G`
of order `Int.pisanoHoradam 0 b p - 1` and size `(k + 1)(m + (π_p(0, b) - 1)^2) + ε`
(`ε ∈ {-1, 0, 1}`) makes `G.join (SimpleGraph.disjointUnion G_fam)` a `(0, b)`-FLC graph modulo a
`k`-Pisano-Legendre prime `p`. -/
theorem not_exists_join_disjointUnion_cordial_witness {V : Type*} [Fintype V] (b k ε : ℤ)
    (p m : ℕ) {W : Fin (Int.pisanoHoradam 0 b p - 1) → Type*} [∀ j, Fintype (W j)]
    (G_fam : ∀ j, SimpleGraph (W j))
    (hpl : IsPisanoLegendrePrime 0 b p k)
    (hε : ε ∈ ({-1, 0, 1} : Set ℤ))
    (hV : Fintype.card V = Int.pisanoHoradam 0 b p - 1)
    (G : SimpleGraph V)
    (hsize : (G.edgeSet.ncard : ℤ) =
      (k + 1) * ((m : ℤ) + (Int.pisanoHoradam 0 b p - 1 : ℤ) ^ 2) + ε) :
    ¬ IsFibLegendreCordialGraph (G.join (SimpleGraph.disjointUnion G_fam)) 0 b p := by
  by_cases hb : (p : ℤ) ∣ b
  · intro hflc
    have hπ1 : Int.pisanoHoradam 0 b p = 1 := pisanoHoradam_zero_b_eq_one_of_dvd hpl.prime.pos hb
    have hV0 : Fintype.card V = 0 := by omega
    have hconn := (isFibLegendreCordialGraph_iff _ 0 b p).mp hflc |>.1
    rcases hconn.nonempty with ⟨v | ⟨j, _⟩⟩
    · exact (Fintype.card_eq_zero_iff.mp hV0).false v
    · exact Nat.not_lt_zero j.val (by simpa [hπ1] using j.isLt)
  · exact False.elim
      (not_exists_simpleGraph_join_size_of_not_dvd b k ε p m hpl hb hε hV ⟨G, hsize⟩)

end Papers.arxiv_2601_10561
