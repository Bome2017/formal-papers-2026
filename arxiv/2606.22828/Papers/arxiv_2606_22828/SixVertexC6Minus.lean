module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22828.AppendixGraphLemmas
public import Papers.arxiv_2606_22828.SixVertexStructure

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turán Density and Stability for $C_6^{4-}$ via Six-Vertex Complement-Pair Graphs

This module formalizes Section 3.3 and Appendix A of Chen–Hou–Liu–Zhang–Zhao (`arXiv:2606.22828`),
proving in Lean with standard axioms:

1. **Bridge from $C_6^{4-}$-freeness to $P_6$-freeness**: on every $6$-vertex subset `S` of a
   $C_6^{4-}$-free $4$-graph `H`, the complement-pair graph
   `complementPairGraph (H.induceSubtype S)` has no Hamilton path, satisfies `2 * M(S) ≤ 3 * m(S)`,
   and satisfies `1 ≤ 3 * m(S) - 2 * M(S)` whenever `H.induceSubtype S` is not isomorphic to any of
   `sixGraphQ 0 .. sixGraphQ 3`.
2. **Six-vertex quadratic average `sixSetQuad`**: equivalence with the sum of `ξ_S(p) * ξ_S(q)`
   over unordered pairs of disjoint pairs in `S`, the exact local slack identity
   `1 / 2 - m(S) / 15 - sixSetQuad H S = (3 * m(S) - 2 * M(S)) / 45`, the global double-counting
   identity over `S ∈ univ.powersetCard 6`, and the uniform `- (1 / 90) * n ^ 5` lower bound.
3. **Turán density, six-vertex sparse count, and stability for $C_6^{4-}$**:
   `singleTuranDensity (tightCycleMinus 4 6 _) = 1 / 2`, asymptotic vanishing of all
   non-odd-bipartite $6$-vertex induced types in near-extremal $C_6^{4-}$-free $4$-graphs, and
   edit-distance stability to complete odd-bipartite $4$-graphs.

## Main declarations

- `Papers.arxiv_2606_22828.not_hasHamiltonPath_complementPairGraph_induceSubtype`,
  `Papers.arxiv_2606_22828.two_mul_disjointEdgePairs_le_of_tightCycleMinus_six_free`,
  `Papers.arxiv_2606_22828.one_le_slack_of_tightCycleMinus_six_free`: $P_6$-freeness and strict
  positive slack of non-odd-bipartite $6$-subsets in $C_6^{4-}$-free $4$-graphs.
- `Papers.arxiv_2606_22828.sixSetQuad`,
  `Papers.arxiv_2606_22828.sixSetQuad_eq_sum_disjoint_pairs`,
  `Papers.arxiv_2606_22828.one_half_sub_div_fifteen_sub_sixSetQuad`,
  `Papers.arxiv_2606_22828.mul_90_sum_sixSetQuad_eq`,
  `Papers.arxiv_2606_22828.mul_180_sum_sixSetQuad_eq`,
  `Papers.arxiv_2606_22828.neg_div_90_mul_pow_five_le_sum_sixSetQuad`,
  `Papers.arxiv_2606_22828.exists_nonneg_le_sum_sixSetQuad`: six-vertex quadratic average and
  local/global identities.
- `Papers.arxiv_2606_22828.singleTuranDensity_tightCycleMinus_six_le_one_half`,
  `Papers.arxiv_2606_22828.singleTuranDensity_tightCycleMinus_six`,
  `Papers.arxiv_2606_22828.indCount_six_le_of_tightCycleMinus_six_free`,
  `Papers.arxiv_2606_22828.stability_tightCycleMinus_six`: Turán density and stability of
  $C_6^{4-}$.

## Source correspondence

All labels below refer to `main.tex`:

- `\label{PROP:appendix-C6minus-upper}` (`\label{EQ:appendix-density-average}`, L1718–1779):
  `not_hasHamiltonPath_complementPairGraph_induceSubtype`,
  `two_mul_disjointEdgePairs_le_of_tightCycleMinus_six_free`, `sixSetQuad`,
  `sixSetQuad_eq_sum_disjoint_pairs`, `one_half_sub_div_fifteen_sub_sixSetQuad`,
  `mul_90_sum_sixSetQuad_eq`, `mul_180_sum_sixSetQuad_eq`,
  `neg_div_90_mul_pow_five_le_sum_sixSetQuad`, `exists_nonneg_le_sum_sixSetQuad`,
  `singleTuranDensity_tightCycleMinus_six_le_one_half`.
- `\label{LEM:density_C6minus}` (L898–901): `singleTuranDensity_tightCycleMinus_six`.
- `\label{LEM:no_6vertex_C6minus}` (L898–926): `one_le_slack_of_tightCycleMinus_six_free`,
  `indCount_six_le_of_tightCycleMinus_six_free`.
- `\label{THM:stabi_C6minus}` (L473–475, L928–935): `stability_tightCycleMinus_six`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2606_22828

open TauCeti TauCeti.UniformHypergraph

/-! ### 1. Bridge from $C_6^{4-}$-freeness to $P_6$-freeness and local slack -/

private lemma exists_consec_compl_of_mem_tightCycleMinus_six
    {e : Finset (Fin 6)} (he : e ∈ (tightCycleMinus 4 6 (by decide)).edges) :
    ∃ i : Fin 5,
      e.map (Equiv.addRight (2 : Fin 6)).toEmbedding =
        univ \ {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩} := by
  rcases (mem_tightCycleMinus_edges_iff.mp he).2 with ⟨hne, he_cyc⟩
  rcases (mem_tightCycle_edges_iff (by decide)).mp he_cyc with ⟨j, rfl⟩
  have hne' : j ≠ 5 := fun hj ↦ hne (congrArg _ hj)
  clear he he_cyc hne
  rw [cyclicArcFinset_def]
  revert j hne'; decide

/-- In any $C_6^{4-}$-free $4$-uniform hypergraph `H`, the complement-pair simple graph on every
$6$-element vertex subset `S` has no Hamilton path. -/
theorem not_hasHamiltonPath_complementPairGraph_induceSubtype {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 4 V} (hfree : ¬ (tightCycleMinus 4 6 (by decide)).Embeds H)
    {S : Finset V} (hS : #S = 6) :
    ¬ ∃ (u v : S) (p : (complementPairGraph (H.induceSubtype S)).Walk u v), p.IsHamiltonian := by
  intro hham
  have hcardS : Fintype.card S = 6 := by rw [Fintype.card_coe]; exact hS
  rcases (exists_isHamiltonian_walk_iff_equiv_fin (by omega)).mp hham with ⟨φ₀, hφ₀⟩
  let ψ : Fin 6 ≃ S := (finCongr hcardS.symm).trans φ₀
  have hadj_ψ : ∀ i : Fin 5,
      (complementPairGraph (H.induceSubtype S)).Adj
        (ψ ⟨i.1, by omega⟩) (ψ ⟨i.1 + 1, by omega⟩) := fun i ↦ by
    dsimp only [ψ, Equiv.trans_apply, finCongr_apply, Fin.cast_mk]
    exact hφ₀ i.1 (by omega)
  let σ : Fin 6 ≃ Fin 6 := Equiv.addRight (2 : Fin 6)
  let f : Fin 6 → V := fun x ↦ (ψ (σ x)).1
  have hf_inj : Function.Injective f :=
    Subtype.val_injective.comp (ψ.injective.comp σ.injective)
  refine hfree (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hf_inj, isHom_iff.mpr fun e he ↦ ?_⟩⟩)
  rcases exists_consec_compl_of_mem_tightCycleMinus_six he with ⟨i, he_map⟩
  let a : Fin 6 := ⟨i.1, by omega⟩
  let b : Fin 6 := ⟨i.1 + 1, by omega⟩
  have hmem_ind : univ \ {ψ a, ψ b} ∈ (H.induceSubtype S).edges :=
    (complementPairGraph_adj.mp (hadj_ψ i)).2
  have hmap_ψ : (e.map σ.toEmbedding).map ψ.toEmbedding = univ \ {ψ a, ψ b} := by
    rw [he_map]
    ext s
    simp only [mem_map, Equiv.coe_toEmbedding, mem_sdiff, mem_univ, mem_insert, mem_singleton,
      true_and, not_or]
    refine ⟨?_, fun ⟨hsa, hsb⟩ ↦ ⟨ψ.symm s,
      ⟨fun hEq ↦ hsa ((ψ.apply_symm_apply s).symm.trans (congrArg ψ hEq)),
       fun hEq ↦ hsb ((ψ.apply_symm_apply s).symm.trans (congrArg ψ hEq))⟩,
      ψ.apply_symm_apply s⟩⟩
    rintro ⟨u, ⟨hua, hub⟩, rfl⟩
    exact ⟨ψ.injective.ne hua, ψ.injective.ne hub⟩
  rw [← hmap_ψ, mem_edges_induceSubtype_iff] at hmem_ind
  have himg_eq : ((e.map σ.toEmbedding).map ψ.toEmbedding).map (Function.Embedding.subtype _) =
      e.image f := by
    ext v
    simp only [mem_map, Function.Embedding.coe_subtype, Equiv.coe_toEmbedding, Subtype.exists,
      mem_image, f]
    constructor
    · rintro ⟨w, _, ⟨_, ⟨x, hx, rfl⟩, hψ⟩, rfl⟩
      exact ⟨x, hx, congrArg Subtype.val hψ⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (ψ (σ x)).2, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  rwa [himg_eq] at hmem_ind

/-- For every $6$-element vertex subset `S` of a $C_6^{4-}$-free $4$-graph `H`, the complement-pair
graph `G_S = complementPairGraph (H.induceSubtype S)` satisfies `2 * M(S) ≤ 3 * m(S)`. -/
theorem two_mul_disjointEdgePairs_le_of_tightCycleMinus_six_free {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 4 V} (hfree : ¬ (tightCycleMinus 4 6 (by decide)).Embeds H)
    {S : Finset V} (hS : #S = 6) :
    2 * disjointEdgePairs (complementPairGraph (H.induceSubtype S)) ≤
      3 * #(complementPairGraph (H.induceSubtype S)).edgeFinset :=
  two_mul_disjointEdgePairs_le_three_mul_card_edgeFinset
    (complementPairGraph (H.induceSubtype S))
    (by rw [Fintype.card_coe]; exact hS)
    (not_hasHamiltonPath_complementPairGraph_induceSubtype hfree hS)

/-- If `H` is $C_6^{4-}$-free, `#S = 6`, and `H.induceSubtype S` is not isomorphic to any of the
complete odd-bipartite types `sixGraphQ 0 .. sixGraphQ 3`, then the integer slack
`3 * m(S) - 2 * M(S)` is at least `1`. -/
theorem one_le_slack_of_tightCycleMinus_six_free {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 4 V} (hfree : ¬ (tightCycleMinus 4 6 (by decide)).Embeds H)
    {S : Finset V} (hS : #S = 6)
    (hnot : ∀ i : Fin 4, ¬ (H.induceSubtype S).IsIso (sixGraphQ ⟨i.1, by omega⟩)) :
    1 ≤ 3 * #(complementPairGraph (H.induceSubtype S)).edgeFinset -
      2 * disjointEdgePairs (complementPairGraph (H.induceSubtype S)) := by
  let GS := complementPairGraph (H.induceSubtype S)
  have hcardS : Fintype.card S = 6 := by rw [Fintype.card_coe]; exact hS
  have hnoP6 : ¬ ∃ (u v : S) (p : GS.Walk u v), p.IsHamiltonian :=
    not_hasHamiltonPath_complementPairGraph_induceSubtype hfree hS
  have hle : 2 * disjointEdgePairs GS ≤ 3 * #GS.edgeFinset :=
    two_mul_disjointEdgePairs_le_three_mul_card_edgeFinset GS hcardS hnoP6
  have hne : 2 * disjointEdgePairs GS ≠ 3 * #GS.edgeFinset := fun heq ↦ by
    obtain ⟨χ, hχ⟩ := parityLabeling_of_two_mul_disjointEdgePairs_eq GS hcardS hnoP6 heq
    rw [complementPairHypergraph_complementPairGraph (H.induceSubtype S) hcardS] at hχ
    have hodd : IsCompleteOddBipartite (H.induceSubtype S) :=
      isCompleteOddBipartite_iff_parityLabeling.mpr ⟨χ, hχ⟩
    rcases (isCompleteOddBipartite_iff_isIso_sixGraphQ hcardS).mp hodd with ⟨i, hiso⟩
    exact hnot i hiso
  change 1 ≤ 3 * #GS.edgeFinset - 2 * disjointEdgePairs GS
  omega

/-! ### 2. Six-vertex quadratic average `sixSetQuad` and local/global identities -/

/-- Six-vertex quadratic quantity $Q(S) = (45 - 12 m(S) + 4 M(S)) / 90$ associated to a subset `S`
of a $4$-uniform hypergraph `H`, where `m(S)` and `M(S)` are the edge count and disjoint-edge-pair
count of `complementPairGraph (H.induceSubtype S)`. -/
noncomputable def sixSetQuad {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 4 V) (S : Finset V) : ℝ :=
  (45 - 12 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) +
    4 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ)) / 90

/-- Definitional unfolding of `sixSetQuad H S`. -/
lemma sixSetQuad_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 4 V) (S : Finset V) :
    sixSetQuad H S =
      (45 - 12 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) +
        4 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ)) / 90 := by rfl

/-- Exact local slack identity relating `1 / 2 - m(S) / 15 - sixSetQuad H S` to
`(3 * m(S) - 2 * M(S)) / 45`. -/
theorem one_half_sub_div_fifteen_sub_sixSetQuad {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 4 V) (S : Finset V) :
    1 / 2 - (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) / 15 - sixSetQuad H S =
      (3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) -
        2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ)) / 45 := by
  rw [sixSetQuad_def]; ring

private lemma sum_ordered_disjoint_eq_two_mul_sum_unordered {V : Type*} [DecidableEq V]
    (X : Finset (Finset V)) (hne : ∀ p ∈ X, p.Nonempty) (w : Finset V → ℝ) :
    (∑ p ∈ X, ∑ q ∈ X.filter (Disjoint p ·), w p * w q) =
      2 * ∑ U ∈ (X.powersetCard 2).filter
          (fun U ↦ ∀ p ∈ U, ∀ q ∈ U, p ≠ q → Disjoint p q), ∏ p ∈ U, w p := by
  let USet := (X.powersetCard 2).filter fun U ↦ ∀ p ∈ U, ∀ q ∈ U, p ≠ q → Disjoint p q
  let OSet := (X ×ˢ X).filter fun pq ↦ Disjoint pq.1 pq.2
  have hOSet_sum : (∑ p ∈ X, ∑ q ∈ X.filter (Disjoint p ·), w p * w q) =
      ∑ pq ∈ OSet, w pq.1 * w pq.2 := by
    simp only [OSet, sum_filter, sum_product]
  have hmaps : ∀ pq ∈ OSet, ({pq.1, pq.2} : Finset (Finset V)) ∈ USet := by
    intro pq hpq
    rcases mem_filter.mp hpq with ⟨hpqX, hdisj⟩
    rcases mem_product.mp hpqX with ⟨hp1, hp2⟩
    have hne12 : pq.1 ≠ pq.2 := fun hEq ↦ by
      rw [hEq, disjoint_self] at hdisj
      exact (hne pq.2 hp2).ne_empty hdisj
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hne12⟩, ?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl | hp'
      · exact hp1
      · exact mem_singleton.mp hp' ▸ hp2
    · intro p hp q hq hpq'
      simp only [mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact absurd rfl hpq'
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hpq'
  rw [hOSet_sum, ← sum_fiberwise_of_maps_to hmaps, mul_sum]
  refine sum_congr rfl fun U hU ↦ ?_
  rcases mem_filter.mp hU with ⟨hU2, hUdisj⟩
  rcases mem_powersetCard.mp hU2 with ⟨hUsub, hUcard⟩
  rcases card_eq_two.mp hUcard with ⟨a, b, hab, rfl⟩
  have ha : a ∈ X := hUsub (by simp)
  have hb : b ∈ X := hUsub (by simp)
  have hdisj_ab : Disjoint a b := hUdisj a (by simp) b (by simp) hab
  have hfib_eq : {pq ∈ OSet | ({pq.1, pq.2} : Finset (Finset V)) = {a, b}} = {(a, b), (b, a)} := by
    ext ⟨p, q⟩
    simp only [OSet, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hpair⟩
      have hp : p ∈ ({a, b} : Finset (Finset V)) := by rw [← hpair]; simp
      have hq : q ∈ ({a, b} : Finset (Finset V)) := by rw [← hpair]; simp
      have hpq : p ≠ q := by
        rintro rfl
        have hc := congrArg Finset.card hpair
        rw [card_pair hab] at hc
        simp at hc
      simp only [mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact absurd rfl hpq
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hpq
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨⟨ha, hb⟩, hdisj_ab⟩, rfl⟩
      · exact ⟨⟨⟨hb, ha⟩, hdisj_ab.symm⟩, pair_comm _ _⟩
  have hab_prod : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
  rw [hfib_eq, sum_pair hab_prod, prod_pair hab]
  ring

private lemma filter_disjoint_powersetCard_eq {V : Type*} [DecidableEq V] {S p : Finset V}
    (hpS : p ⊆ S) (k : ℕ) :
    (S.powersetCard k).filter (Disjoint p ·) = (S \ p).powersetCard k := by
  have _ := hpS
  ext q
  simp only [mem_filter, mem_powersetCard, subset_sdiff]
  exact ⟨fun ⟨⟨hqS, hqk⟩, hd⟩ ↦ ⟨⟨hqS, hd.symm⟩, hqk⟩,
    fun ⟨⟨hqS, hd⟩, hqk⟩ ↦ ⟨⟨hqS, hqk⟩, hd.symm⟩⟩

private lemma two_mul_disjointEdgePairs_eq_card_ordered {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    2 * disjointEdgePairs G =
      #((G.edgeFinset ×ˢ G.edgeFinset).filter fun pq ↦ Disjoint pq.1.toFinset pq.2.toFinset) := by
  rw [disjointEdgePairs_def]
  let U := (G.edgeFinset.powersetCard 2).filter fun P ↦
    ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset
  let O := (G.edgeFinset ×ˢ G.edgeFinset).filter fun pq ↦ Disjoint pq.1.toFinset pq.2.toFinset
  have hpart : #O = ∑ P ∈ U, #{pq ∈ O | ({pq.1, pq.2} : Finset (Sym2 W)) = P} := by
    refine card_eq_sum_card_fiberwise fun pq hpq ↦ ?_
    rcases mem_filter.mp hpq with ⟨hpq_prod, hdisj⟩
    rcases mem_product.mp hpq_prod with ⟨hp1, hp2⟩
    have hne : pq.1 ≠ pq.2 := fun hEq ↦ by
      rw [hEq, disjoint_self] at hdisj
      exact Sym2.toFinset_ne_empty pq.2 hdisj
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hne⟩, ?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | he'
      · exact hp1
      · exact mem_singleton.mp he' ▸ hp2
    · intro e₁ he₁ e₂ he₂ h12
      simp only [mem_insert, mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact absurd rfl h12
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl h12
  have hfib : ∀ P ∈ U, #{pq ∈ O | ({pq.1, pq.2} : Finset (Sym2 W)) = P} = 2 := by
    intro P hP
    rcases mem_filter.mp hP with ⟨hP2, hPdisj⟩
    rcases mem_powersetCard.mp hP2 with ⟨hPsub, hPcard⟩
    rcases card_eq_two.mp hPcard with ⟨a, b, hab, rfl⟩
    have ha : a ∈ G.edgeFinset := hPsub (by simp)
    have hb : b ∈ G.edgeFinset := hPsub (by simp)
    have hdisj_ab : Disjoint a.toFinset b.toFinset := hPdisj a (by simp) b (by simp) hab
    have heq_set : {pq ∈ O | ({pq.1, pq.2} : Finset (Sym2 W)) = {a, b}} = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [O, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hpair⟩
        have hx : x ∈ ({a, b} : Finset (Sym2 W)) := by rw [← hpair]; simp
        have hy : y ∈ ({a, b} : Finset (Sym2 W)) := by rw [← hpair]; simp
        have hxy : x ≠ y := by
          rintro rfl
          have hc := congrArg Finset.card hpair
          rw [card_pair hab] at hc
          simp at hc
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨ha, hb⟩, hdisj_ab⟩, rfl⟩
        · exact ⟨⟨⟨hb, ha⟩, hdisj_ab.symm⟩, pair_comm _ _⟩
    rw [heq_set, card_pair fun h ↦ hab (Prod.mk.inj h).1]
  change 2 * #U = #O
  rw [hpart, sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]

/-- Ordered-pair representation of `180 * sixSetQuad H S` on a $6$-element subset `S`. -/
theorem mul_180_sixSetQuad_eq_sum_ordered {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 4 V) {S : Finset V} (hS : #S = 6) :
    180 * sixSetQuad H S =
      ∑ p ∈ S.powersetCard 2, ∑ q ∈ (S.powersetCard 2).filter (Disjoint p ·),
        (if S \ p ∈ H.edges then (-1 : ℝ) else 1) *
          (if S \ q ∈ H.edges then (-1 : ℝ) else 1) := by
  let GS := complementPairGraph (H.induceSubtype S)
  let ES : Finset (Finset V) := (S.powersetCard 2).filter fun p ↦ S \ p ∈ H.edges
  let ind (p : Finset V) : ℝ := if S \ p ∈ H.edges then 1 else 0
  let ξ (p : Finset V) : ℝ := if S \ p ∈ H.edges then -1 else 1
  have hξ_eq : ∀ p : Finset V, ξ p = 1 - 2 * ind p := fun p ↦ by
    dsimp only [ξ, ind]; split_ifs <;> ring
  -- Bijection `φe : GS.edgeFinset ↔ ES` via `e ↦ e.toFinset.map subtype`
  let φe (e : Sym2 S) : Finset V := e.toFinset.map (Function.Embedding.subtype _)
  have hφe_mk : ∀ x y : S, φe s(x, y) = {x.1, y.1} := fun x y ↦ by
    dsimp only [φe]; rw [Sym2.toFinset_mk_eq]; ext v; simp
  have hsdiff_map : ∀ x y : S,
      (univ \ ({x, y} : Finset S)).map (Function.Embedding.subtype _) = S \ {x.1, y.1} := by
    intro x y
    ext v
    simp only [mem_map, Function.Embedding.coe_subtype, Subtype.exists, mem_sdiff, mem_univ,
      mem_insert, mem_singleton, true_and, not_or]
    constructor
    · rintro ⟨a, haS, ⟨hax, hay⟩, rfl⟩
      exact ⟨haS, fun h ↦ hax (Subtype.ext h), fun h ↦ hay (Subtype.ext h)⟩
    · rintro ⟨hvS, hvx, hvy⟩
      exact ⟨v, hvS, ⟨fun h ↦ hvx (congrArg Subtype.val h),
        fun h ↦ hvy (congrArg Subtype.val h)⟩, rfl⟩
  have hφe_mem : ∀ e ∈ GS.edgeFinset, φe e ∈ ES := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rcases complementPairGraph_adj.mp (GS.mem_edgeFinset.mp he) with ⟨hxy, hmem⟩
      rw [mem_edges_induceSubtype_iff, hsdiff_map] at hmem
      have hxy_val : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      rw [hφe_mk]
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨x.2, singleton_subset_iff.mpr y.2⟩, card_pair hxy_val⟩, hmem⟩
  have hφe_inj : Set.InjOn φe GS.edgeFinset := by
    intro e₁ he₁ e₂ he₂ hEq
    have htf : e₁.toFinset = e₂.toFinset :=
      (Finset.mapEmbedding (Function.Embedding.subtype _)).injective hEq
    induction e₁ using Sym2.ind with
    | h x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | h x₂ y₂ =>
        have hne₁ : x₁ ≠ y₁ := (complementPairGraph_adj.mp (GS.mem_edgeFinset.mp he₁)).1
        rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at htf
        have hx₁ : x₁ ∈ ({x₂, y₂} : Finset S) := by rw [← htf]; simp
        have hy₁ : y₁ ∈ ({x₂, y₂} : Finset S) := by rw [← htf]; simp
        simp only [mem_insert, mem_singleton] at hx₁ hy₁
        rw [Sym2.eq_iff]
        rcases hx₁ with rfl | rfl <;> rcases hy₁ with rfl | rfl
        · exact absurd rfl hne₁
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hne₁
  have hφe_surj : ∀ p ∈ ES, ∃ e, ∃ (_ : e ∈ GS.edgeFinset), φe e = p := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hp2, hmem⟩
    rcases mem_powersetCard.mp hp2 with ⟨hpS, hp_card⟩
    rcases card_eq_two.mp hp_card with ⟨u, v, huv, rfl⟩
    let x : S := ⟨u, hpS (by simp)⟩
    let y : S := ⟨v, hpS (by simp)⟩
    have hxy : x ≠ y := fun h ↦ huv (congrArg Subtype.val h)
    refine ⟨s(x, y), GS.mem_edgeFinset.mpr (complementPairGraph_adj.mpr ⟨hxy, ?_⟩), hφe_mk x y⟩
    rw [mem_edges_induceSubtype_iff, hsdiff_map]
    exact hmem
  have hcES : #ES = #GS.edgeFinset :=
    (card_bij (fun e _ ↦ φe e) hφe_mem (fun e₁ h₁ e₂ h₂ h ↦ hφe_inj h₁ h₂ h) hφe_surj).symm
  -- Count ordered disjoint pairs in `ES`
  have hcES_disj : #((ES ×ˢ ES).filter fun pq ↦ Disjoint pq.1 pq.2) = 2 * disjointEdgePairs GS := by
    rw [two_mul_disjointEdgePairs_eq_card_ordered]
    refine (card_bij (fun pq _ ↦ (φe pq.1, φe pq.2)) ?_ ?_ ?_).symm
    · intro pq hpq
      rcases mem_filter.mp hpq with ⟨hpq_prod, hdisj⟩
      rcases mem_product.mp hpq_prod with ⟨h1, h2⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hφe_mem _ h1, hφe_mem _ h2⟩,
        disjoint_map (Function.Embedding.subtype _) |>.mpr hdisj⟩
    · intro pq₁ h₁ pq₂ h₂ hEq
      rcases mem_product.mp (mem_filter.mp h₁).1 with ⟨h11, h12⟩
      rcases mem_product.mp (mem_filter.mp h₂).1 with ⟨h21, h22⟩
      exact Prod.ext (hφe_inj h11 h21 (Prod.mk.inj hEq).1) (hφe_inj h12 h22 (Prod.mk.inj hEq).2)
    · intro uv huv
      rcases mem_filter.mp huv with ⟨huv_prod, hdisj⟩
      rcases mem_product.mp huv_prod with ⟨hu, hv⟩
      rcases hφe_surj uv.1 hu with ⟨e₁, he₁, h1⟩
      rcases hφe_surj uv.2 hv with ⟨e₂, he₂, h2⟩
      rw [← h1, ← h2] at hdisj
      exact ⟨(e₁, e₂), mem_filter.mpr ⟨mem_product.mpr ⟨he₁, he₂⟩,
        (disjoint_map (Function.Embedding.subtype _)).mp hdisj⟩, Prod.ext h1 h2⟩
  -- Evaluate the 4 pieces of the expansion `(1 - 2 * ind p) * (1 - 2 * ind q)`
  have hc_disj_p : ∀ p ∈ S.powersetCard 2, #((S.powersetCard 2).filter (Disjoint p ·)) = 6 := by
    intro p hp
    rcases mem_powersetCard.mp hp with ⟨hpS, hp2⟩
    rw [filter_disjoint_powersetCard_eq hpS 2, card_powersetCard,
      card_sdiff_of_subset hpS, hS, hp2]
    decide
  have hsum_1 : (∑ p ∈ S.powersetCard 2,
      ∑ _q ∈ (S.powersetCard 2).filter (Disjoint p ·), (1 : ℝ)) = 90 := by
    have h1 : ∀ p ∈ S.powersetCard 2,
        (∑ _q ∈ (S.powersetCard 2).filter (Disjoint p ·), (1 : ℝ)) = 6 := fun p hp ↦ by
      rw [sum_const, hc_disj_p p hp]; norm_num
    have h62 : (6 : ℕ).choose 2 = 15 := by decide
    rw [sum_congr rfl h1, sum_const, card_powersetCard, hS, h62]
    norm_num
  have hsum_ind1 : (∑ p ∈ S.powersetCard 2,
      ∑ _q ∈ (S.powersetCard 2).filter (Disjoint p ·), ind p) = 6 * (#GS.edgeFinset : ℝ) := by
    have h1 : ∀ p ∈ S.powersetCard 2,
        (∑ _q ∈ (S.powersetCard 2).filter (Disjoint p ·), ind p) = 6 * ind p := fun p hp ↦ by
      rw [sum_const, hc_disj_p p hp, nsmul_eq_mul, Nat.cast_ofNat]
    rw [sum_congr rfl h1, ← mul_sum]
    have hsum_ES : (∑ p ∈ S.powersetCard 2, ind p) = (#ES : ℝ) := by
      dsimp only [ind, ES]
      rw [← sum_filter, sum_const, nsmul_one]
    rw [hsum_ES, hcES]
  have hsum_ind2 : (∑ p ∈ S.powersetCard 2,
      ∑ q ∈ (S.powersetCard 2).filter (Disjoint p ·), ind q) = 6 * (#GS.edgeFinset : ℝ) := by
    rw [← hsum_ind1]
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ sum_congr rfl fun p _ ↦ ?_
    exact if_congr disjoint_comm rfl rfl
  have hsum_ind12 : (∑ p ∈ S.powersetCard 2,
      ∑ q ∈ (S.powersetCard 2).filter (Disjoint p ·), ind p * ind q) =
      2 * (disjointEdgePairs GS : ℝ) := by
    have heq_f : (∑ p ∈ S.powersetCard 2,
        ∑ q ∈ (S.powersetCard 2).filter (Disjoint p ·), ind p * ind q) =
        (#((ES ×ˢ ES).filter fun pq ↦ Disjoint pq.1 pq.2) : ℝ) := by
      have hprod_ind : ∀ p q : Finset V,
          ind p * ind q = if (S \ p ∈ H.edges ∧ S \ q ∈ H.edges) then 1 else 0 := fun p q ↦ by
        dsimp only [ind]; split_ifs <;> simp_all
      calc (∑ p ∈ S.powersetCard 2, ∑ q ∈ (S.powersetCard 2).filter (Disjoint p ·), ind p * ind q)
          = ∑ pq ∈ (S.powersetCard 2 ×ˢ S.powersetCard 2).filter (fun pq ↦ Disjoint pq.1 pq.2),
              (if S \ pq.1 ∈ H.edges ∧ S \ pq.2 ∈ H.edges then (1 : ℝ) else 0) := by
              simp only [sum_filter, sum_product, hprod_ind]
        _ = (#(((S.powersetCard 2 ×ˢ S.powersetCard 2).filter
              (fun pq ↦ Disjoint pq.1 pq.2)).filter
              (fun pq ↦ S \ pq.1 ∈ H.edges ∧ S \ pq.2 ∈ H.edges)) : ℝ) := by
              rw [← sum_filter, sum_const, nsmul_one]
        _ = (#((ES ×ˢ ES).filter fun pq ↦ Disjoint pq.1 pq.2) : ℝ) := by
              congr 2
              ext ⟨p, q⟩
              simp only [ES, mem_filter, mem_product]
              exact ⟨fun ⟨⟨⟨hp, hq⟩, hd⟩, hpH, hqH⟩ ↦ ⟨⟨⟨hp, hpH⟩, ⟨hq, hqH⟩⟩, hd⟩,
                fun ⟨⟨⟨hp, hpH⟩, ⟨hq, hqH⟩⟩, hd⟩ ↦ ⟨⟨⟨hp, hq⟩, hd⟩, hpH, hqH⟩⟩
    rw [heq_f, hcES_disj, Nat.cast_mul, Nat.cast_ofNat]
  -- Assemble the expansion
  have hexp : (∑ p ∈ S.powersetCard 2,
      ∑ q ∈ (S.powersetCard 2).filter (Disjoint p ·), ξ p * ξ q) =
      (∑ p ∈ S.powersetCard 2, ∑ _q ∈ (S.powersetCard 2).filter (Disjoint p ·), (1 : ℝ)) -
      2 * (∑ p ∈ S.powersetCard 2, ∑ _q ∈ (S.powersetCard 2).filter (Disjoint p ·), ind p) -
      2 * (∑ p ∈ S.powersetCard 2, ∑ q ∈ (S.powersetCard 2).filter (Disjoint p ·), ind q) +
      4 * (∑ p ∈ S.powersetCard 2, ∑ q ∈ (S.powersetCard 2).filter (Disjoint p ·),
        ind p * ind q) := by
    have hpt : ∀ p q : Finset V,
        ξ p * ξ q = 1 - 2 * ind p - 2 * ind q + 4 * (ind p * ind q) := fun p q ↦ by
      rw [hξ_eq p, hξ_eq q]; ring
    simp only [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  change 180 * sixSetQuad H S =
    ∑ p ∈ S.powersetCard 2, ∑ q ∈ (S.powersetCard 2).filter (Disjoint p ·), ξ p * ξ q
  rw [hexp, hsum_1, hsum_ind1, hsum_ind2, hsum_ind12, sixSetQuad_def]
  change 180 * ((45 - 12 * (#GS.edgeFinset : ℝ) + 4 * (disjointEdgePairs GS : ℝ)) / 90) = _
  ring

/-- Representation of `sixSetQuad H S` on a $6$-element subset `S` as `(1 / 90)` times the sum of
`ξ_S(p) * ξ_S(q)` over unordered pairs of disjoint $2$-subsets of `S`. -/
theorem sixSetQuad_eq_sum_disjoint_pairs {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 4 V) {S : Finset V} (hS : #S = 6) :
    sixSetQuad H S =
      (1 / 90 : ℝ) *
        ∑ U ∈ ((S.powersetCard 2).powersetCard 2).filter
            (fun U ↦ ∀ p ∈ U, ∀ q ∈ U, p ≠ q → Disjoint p q),
          ∏ p ∈ U, (if S \ p ∈ H.edges then (-1 : ℝ) else 1) := by
  have hne : ∀ p ∈ S.powersetCard 2, p.Nonempty := fun p hp ↦
    card_pos.mp (by rw [(mem_powersetCard.mp hp).2]; decide)
  have hord := mul_180_sixSetQuad_eq_sum_ordered H hS
  rw [sum_ordered_disjoint_eq_two_mul_sum_unordered (S.powersetCard 2) hne] at hord
  linarith

/-- Global double-counting identity (ordered form) summing `sixSetQuad H S` over all $6$-subsets `S`
of `V` via disjoint ordered pairs `(P, Q)` in `(univ \ R).powersetCard 2`. -/
theorem mul_180_sum_sixSetQuad_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) :
    180 * ∑ S ∈ (univ : Finset V).powersetCard 6, sixSetQuad H S =
      ∑ R ∈ (univ : Finset V).powersetCard 2,
        ∑ P ∈ (univ \ R).powersetCard 2,
          ∑ Q ∈ ((univ \ R).powersetCard 2).filter (Disjoint P ·),
            (if R ∪ P ∈ H.edges then (-1 : ℝ) else 1) *
              (if R ∪ Q ∈ H.edges then (-1 : ℝ) else 1) := by
  rw [mul_sum]
  have hLHS : (∑ S ∈ (univ : Finset V).powersetCard 6, 180 * sixSetQuad H S) =
      ∑ S ∈ (univ : Finset V).powersetCard 6,
        ∑ P ∈ S.powersetCard 2,
          ∑ Q ∈ (S \ P).powersetCard 2,
            (if S \ P ∈ H.edges then (-1 : ℝ) else 1) *
              (if S \ Q ∈ H.edges then (-1 : ℝ) else 1) := by
    refine sum_congr rfl fun S hS ↦ ?_
    rw [mul_180_sixSetQuad_eq_sum_ordered H (mem_powersetCard.mp hS).2]
    refine sum_congr rfl fun P hP ↦ ?_
    rw [filter_disjoint_powersetCard_eq (mem_powersetCard.mp hP).1 2]
  have hRHS : (∑ R ∈ (univ : Finset V).powersetCard 2,
        ∑ P ∈ (univ \ R).powersetCard 2,
          ∑ Q ∈ ((univ \ R).powersetCard 2).filter (Disjoint P ·),
            (if R ∪ P ∈ H.edges then (-1 : ℝ) else 1) *
              (if R ∪ Q ∈ H.edges then (-1 : ℝ) else 1)) =
      ∑ R ∈ (univ : Finset V).powersetCard 2,
        ∑ P ∈ (univ \ R).powersetCard 2,
          ∑ Q ∈ ((univ \ R) \ P).powersetCard 2,
            (if R ∪ P ∈ H.edges then (-1 : ℝ) else 1) *
              (if R ∪ Q ∈ H.edges then (-1 : ℝ) else 1) := by
    refine sum_congr rfl fun R _ ↦ sum_congr rfl fun P hP ↦ ?_
    rw [filter_disjoint_powersetCard_eq (mem_powersetCard.mp hP).1 2]
  rw [hLHS, hRHS]
  let LSet := ((univ : Finset V).powersetCard 6).sigma fun S ↦
    (S.powersetCard 2).sigma fun P ↦ (S \ P).powersetCard 2
  let RSet := ((univ : Finset V).powersetCard 2).sigma fun R ↦
    ((univ \ R).powersetCard 2).sigma fun P ↦ ((univ \ R) \ P).powersetCard 2
  have hL_sig : (∑ x ∈ LSet,
      (if x.1 \ x.2.1 ∈ H.edges then (-1 : ℝ) else 1) *
        (if x.1 \ x.2.2 ∈ H.edges then (-1 : ℝ) else 1)) =
      ∑ S ∈ (univ : Finset V).powersetCard 6,
        ∑ P ∈ S.powersetCard 2,
          ∑ Q ∈ (S \ P).powersetCard 2,
            (if S \ P ∈ H.edges then (-1 : ℝ) else 1) *
              (if S \ Q ∈ H.edges then (-1 : ℝ) else 1) := by
    simp only [LSet, sum_sigma]
  have hR_sig : (∑ y ∈ RSet,
      (if y.1 ∪ y.2.1 ∈ H.edges then (-1 : ℝ) else 1) *
        (if y.1 ∪ y.2.2 ∈ H.edges then (-1 : ℝ) else 1)) =
      ∑ R ∈ (univ : Finset V).powersetCard 2,
        ∑ P ∈ (univ \ R).powersetCard 2,
          ∑ Q ∈ ((univ \ R) \ P).powersetCard 2,
            (if R ∪ P ∈ H.edges then (-1 : ℝ) else 1) *
              (if R ∪ Q ∈ H.edges then (-1 : ℝ) else 1) := by
    simp only [RSet, sum_sigma]
  rw [← hL_sig, ← hR_sig]
  refine sum_bij'
    (fun x _ ↦ ⟨x.1 \ (x.2.1 ∪ x.2.2), x.2.1, x.2.2⟩)
    (fun y _ ↦ ⟨y.1 ∪ (y.2.1 ∪ y.2.2), y.2.1, y.2.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, P, Q⟩ hx
    rcases mem_sigma.mp hx with ⟨hS6, hPQ⟩
    rcases mem_sigma.mp hPQ with ⟨hP2, hQ2⟩
    rcases mem_powersetCard.mp hS6 with ⟨_, hcS⟩
    rcases mem_powersetCard.mp hP2 with ⟨hPS, hcP⟩
    rcases mem_powersetCard.mp hQ2 with ⟨hQSP, hcQ⟩
    have hQS : Q ⊆ S := hQSP.trans sdiff_subset
    have hdisj_PQ : Disjoint P Q := (subset_sdiff.mp hQSP).2.symm
    have hPQS : P ∪ Q ⊆ S := union_subset hPS hQS
    have hcR : #(S \ (P ∪ Q)) = 2 := by
      rw [card_sdiff_of_subset hPQS, hcS, card_union_of_disjoint hdisj_PQ, hcP, hcQ]
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcR⟩, mem_sigma.mpr ⟨?_, ?_⟩⟩
    · refine mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨subset_univ _, ?_⟩, hcP⟩
      exact disjoint_sdiff_self_right.mono_left subset_union_left
    · refine mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨subset_sdiff.mpr ⟨subset_univ _, ?_⟩,
        hdisj_PQ.symm⟩, hcQ⟩
      exact disjoint_sdiff_self_right.mono_left subset_union_right
  · rintro ⟨R, P, Q⟩ hy
    rcases mem_sigma.mp hy with ⟨hR2, hPQ⟩
    rcases mem_sigma.mp hPQ with ⟨hP2, hQ2⟩
    rcases mem_powersetCard.mp hR2 with ⟨_, hcR⟩
    rcases mem_powersetCard.mp hP2 with ⟨hPR, hcP⟩
    rcases mem_powersetCard.mp hQ2 with ⟨hQRP, hcQ⟩
    have hdisj_RP : Disjoint R P := (subset_sdiff.mp hPR).2.symm
    have hdisj_QP : Disjoint Q P := (subset_sdiff.mp hQRP).2
    have hdisj_RQ : Disjoint R Q := (subset_sdiff.mp (subset_sdiff.mp hQRP).1).2.symm
    have hdisj_R_PQ : Disjoint R (P ∪ Q) := disjoint_union_right.mpr ⟨hdisj_RP, hdisj_RQ⟩
    have hcS : #(R ∪ (P ∪ Q)) = 6 := by
      rw [card_union_of_disjoint hdisj_R_PQ, card_union_of_disjoint hdisj_QP.symm, hcR, hcP, hcQ]
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcS⟩, mem_sigma.mpr ⟨?_, ?_⟩⟩
    · exact mem_powersetCard.mpr ⟨subset_union_left.trans subset_union_right, hcP⟩
    · exact mem_powersetCard.mpr
        ⟨subset_sdiff.mpr ⟨subset_union_right.trans subset_union_right, hdisj_QP⟩, hcQ⟩
  · rintro ⟨S, P, Q⟩ hx
    rcases mem_sigma.mp hx with ⟨_, hPQ⟩
    rcases mem_sigma.mp hPQ with ⟨hP2, hQ2⟩
    have hPQS : P ∪ Q ⊆ S :=
      union_subset (mem_powersetCard.mp hP2).1 ((mem_powersetCard.mp hQ2).1.trans sdiff_subset)
    exact Sigma.ext (sdiff_union_of_subset hPQS) (heq_of_eq rfl)
  · rintro ⟨R, P, Q⟩ hy
    rcases mem_sigma.mp hy with ⟨_, hPQ⟩
    rcases mem_sigma.mp hPQ with ⟨hP2, hQ2⟩
    have hdisj_RP : Disjoint R P := (subset_sdiff.mp (mem_powersetCard.mp hP2).1).2.symm
    have hdisj_RQ : Disjoint R Q :=
      (subset_sdiff.mp (subset_sdiff.mp (mem_powersetCard.mp hQ2).1).1).2.symm
    have hdisj_R_PQ : Disjoint R (P ∪ Q) := disjoint_union_right.mpr ⟨hdisj_RP, hdisj_RQ⟩
    have hsdiff_eq : (R ∪ (P ∪ Q)) \ (P ∪ Q) = R := by
      ext z
      simp only [mem_sdiff]
      exact ⟨fun ⟨hz, hnot⟩ ↦ (mem_union.mp hz).resolve_right hnot,
        fun hzR ↦ ⟨mem_union_left _ hzR, disjoint_left.mp hdisj_R_PQ hzR⟩⟩
    exact Sigma.ext hsdiff_eq (heq_of_eq rfl)
  · rintro ⟨S, P, Q⟩ hx
    rcases mem_sigma.mp hx with ⟨_, hPQ⟩
    rcases mem_sigma.mp hPQ with ⟨hP2, hQ2⟩
    have hPS : P ⊆ S := (mem_powersetCard.mp hP2).1
    have hQSP : Q ⊆ S \ P := (mem_powersetCard.mp hQ2).1
    have hQS : Q ⊆ S := hQSP.trans sdiff_subset
    have hdisj_PQ : Disjoint P Q := (subset_sdiff.mp hQSP).2.symm
    have hSP_eq : S \ P = (S \ (P ∪ Q)) ∪ Q := by
      ext z
      simp only [mem_sdiff, mem_union, not_or]
      refine ⟨fun ⟨hzS, hzNotP⟩ ↦ ?_, ?_⟩
      · by_cases hzQ : z ∈ Q
        · exact Or.inr hzQ
        · exact Or.inl ⟨hzS, hzNotP, hzQ⟩
      · rintro (⟨hzS, hzNotP, _⟩ | hzQ)
        · exact ⟨hzS, hzNotP⟩
        · exact ⟨hQS hzQ, disjoint_right.mp hdisj_PQ hzQ⟩
    have hSQ_eq : S \ Q = (S \ (P ∪ Q)) ∪ P := by
      ext z
      simp only [mem_sdiff, mem_union, not_or]
      refine ⟨fun ⟨hzS, hzNotQ⟩ ↦ ?_, ?_⟩
      · by_cases hzP : z ∈ P
        · exact Or.inr hzP
        · exact Or.inl ⟨hzS, hzP, hzNotQ⟩
      · rintro (⟨hzS, _, hzNotQ⟩ | hzP)
        · exact ⟨hzS, hzNotQ⟩
        · exact ⟨hPS hzP, disjoint_left.mp hdisj_PQ hzP⟩
    dsimp only
    rw [hSP_eq, hSQ_eq, mul_comm]

/-- Global double-counting identity (unordered form) summing `sixSetQuad H S` over all $6$-subsets
`S` of `V` via unordered pairs `{P, Q}` of disjoint $2$-subsets of `univ \ R`. -/
theorem mul_90_sum_sixSetQuad_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) :
    90 * ∑ S ∈ (univ : Finset V).powersetCard 6, sixSetQuad H S =
      ∑ R ∈ (univ : Finset V).powersetCard 2,
        ∑ U ∈ (((univ \ R).powersetCard 2).powersetCard 2).filter
            (fun U ↦ ∀ P ∈ U, ∀ Q ∈ U, P ≠ Q → Disjoint P Q),
          ∏ P ∈ U, (if R ∪ P ∈ H.edges then (-1 : ℝ) else 1) := by
  have h180 := mul_180_sum_sixSetQuad_eq H
  have hrhs : (∑ R ∈ (univ : Finset V).powersetCard 2,
      ∑ P ∈ (univ \ R).powersetCard 2,
        ∑ Q ∈ ((univ \ R).powersetCard 2).filter (Disjoint P ·),
          (if R ∪ P ∈ H.edges then (-1 : ℝ) else 1) *
            (if R ∪ Q ∈ H.edges then (-1 : ℝ) else 1)) =
      2 * ∑ R ∈ (univ : Finset V).powersetCard 2,
        ∑ U ∈ (((univ \ R).powersetCard 2).powersetCard 2).filter
            (fun U ↦ ∀ P ∈ U, ∀ Q ∈ U, P ≠ Q → Disjoint P Q),
          ∏ P ∈ U, (if R ∪ P ∈ H.edges then (-1 : ℝ) else 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun R _ ↦ ?_
    convert sum_ordered_disjoint_eq_two_mul_sum_unordered ((univ \ R).powersetCard 2)
      (fun P hP ↦ card_pos.mp (by rw [(mem_powersetCard.mp hP).2]; decide))
      (fun P ↦ if R ∪ P ∈ H.edges then (-1 : ℝ) else 1)
  linarith

private lemma nat_choose_le_pow (a b : ℕ) : a.choose b ≤ a ^ b :=
  (Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)).trans <|
    (Nat.descFactorial_eq_factorial_mul_choose a b).symm.le.trans (Nat.descFactorial_le_pow a b)

/-- Explicit uniform lower bound `- (1 / 90) * |V| ^ 5 ≤ ∑_{S ∈ univ.powersetCard 6} sixSetQuad H S`
for every $4$-uniform hypergraph `H` on `V`. -/
theorem neg_div_90_mul_pow_five_le_sum_sixSetQuad {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) :
    - (1 / 90 : ℝ) * (Fintype.card V : ℝ) ^ 5 ≤
      ∑ S ∈ (univ : Finset V).powersetCard 6, sixSetQuad H S := by
  set n : ℕ := Fintype.card V
  have hinner : ∀ R ∈ (univ : Finset V).powersetCard 2,
      - (2 * (n : ℝ) ^ 3) ≤
        ∑ P ∈ (univ \ R).powersetCard 2,
          ∑ Q ∈ ((univ \ R).powersetCard 2).filter (Disjoint P ·),
            (if R ∪ P ∈ H.edges then (-1 : ℝ) else 1) *
              (if R ∪ Q ∈ H.edges then (-1 : ℝ) else 1) := by
    intro R _
    let XR := (univ \ R).powersetCard 2
    let η (P : Finset V) : ℝ := if R ∪ P ∈ H.edges then -1 else 1
    have hsq_nonneg : 0 ≤ (∑ P ∈ XR, η P) ^ 2 := sq_nonneg _
    rw [sq, sum_mul_sum] at hsq_nonneg
    have hsplit : (∑ P ∈ XR, ∑ Q ∈ XR, η P * η Q) =
        (∑ P ∈ XR, ∑ Q ∈ XR.filter (Disjoint P ·), η P * η Q) +
        (∑ P ∈ XR, ∑ Q ∈ XR.filter (fun Q ↦ ¬ Disjoint P Q), η P * η Q) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun P _ ↦
        (sum_filter_add_sum_filter_not XR (Disjoint P ·) (fun Q ↦ η P * η Q)).symm
    have hndisj_le : ∀ P ∈ XR,
        #(XR.filter fun Q ↦ ¬ Disjoint P Q) ≤ 2 * n := by
      intro P hP
      have hcP : #P = 2 := (mem_powersetCard.mp hP).2
      have hsub : (XR.filter fun Q ↦ ¬ Disjoint P Q) ⊆
          P.biUnion fun x ↦ (univ : Finset V).image fun y ↦ ({x, y} : Finset V) := by
        intro Q hQ
        rcases mem_filter.mp hQ with ⟨hQXR, hnd⟩
        have hcQ : #Q = 2 := (mem_powersetCard.mp hQXR).2
        rcases not_disjoint_iff.mp hnd with ⟨x, hxP, hxQ⟩
        have hc1 : #(Q.erase x) = 1 := by rw [card_erase_of_mem hxQ, hcQ]
        rcases card_eq_one.mp hc1 with ⟨y, hy⟩
        have hQ_eq : ({x, y} : Finset V) = Q := by
          rw [← hy, insert_erase hxQ]
        exact mem_biUnion.mpr ⟨x, hxP, mem_image.mpr ⟨y, mem_univ y, hQ_eq⟩⟩
      calc #(XR.filter fun Q ↦ ¬ Disjoint P Q)
          ≤ ∑ x ∈ P, #((univ : Finset V).image fun y ↦ ({x, y} : Finset V)) :=
            (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _x ∈ P, n := sum_le_sum fun _ _ ↦ card_image_le.trans_eq card_univ
        _ = 2 * n := by rw [sum_const, hcP, smul_eq_mul]
    have hη_le_one : ∀ P Q : Finset V, η P * η Q ≤ 1 := fun P Q ↦ by
      dsimp only [η]; split_ifs <;> norm_num
    have hbad_sum_le : (∑ P ∈ XR, ∑ Q ∈ XR.filter (fun Q ↦ ¬ Disjoint P Q), η P * η Q) ≤
        2 * (n : ℝ) ^ 3 := by
      have hcXR : #XR ≤ n ^ 2 := by
        dsimp only [XR]
        rw [card_powersetCard]
        have hle_n : #(univ \ R) ≤ n := (card_le_univ _).trans_eq rfl
        exact (nat_choose_le_pow #(univ \ R) 2).trans (Nat.pow_le_pow_left hle_n 2)
      calc (∑ P ∈ XR, ∑ Q ∈ XR.filter (fun Q ↦ ¬ Disjoint P Q), η P * η Q)
          ≤ ∑ P ∈ XR, ∑ _Q ∈ XR.filter (fun Q ↦ ¬ Disjoint P Q), (1 : ℝ) :=
            sum_le_sum fun P _ ↦ sum_le_sum fun Q _ ↦ hη_le_one P Q
        _ = ∑ P ∈ XR, (#(XR.filter fun Q ↦ ¬ Disjoint P Q) : ℝ) := by simp
        _ ≤ ∑ _P ∈ XR, (2 * (n : ℝ)) :=
            sum_le_sum fun P hP ↦ by exact_mod_cast hndisj_le P hP
        _ = (#XR : ℝ) * (2 * (n : ℝ)) := by simp
        _ ≤ ((n : ℝ) ^ 2) * (2 * (n : ℝ)) := by gcongr; exact_mod_cast hcXR
        _ = 2 * (n : ℝ) ^ 3 := by ring
    change - (2 * (n : ℝ) ^ 3) ≤ ∑ P ∈ XR, ∑ Q ∈ XR.filter (Disjoint P ·), η P * η Q
    linarith
  have hcR2 : #((univ : Finset V).powersetCard 2) ≤ n ^ 2 := by
    rw [card_powersetCard, card_univ]
    exact nat_choose_le_pow n 2
  have htot : - (2 * (n : ℝ) ^ 5) ≤
      180 * ∑ S ∈ (univ : Finset V).powersetCard 6, sixSetQuad H S := by
    rw [mul_180_sum_sixSetQuad_eq]
    calc - (2 * (n : ℝ) ^ 5)
        = - (((n : ℝ) ^ 2) * (2 * (n : ℝ) ^ 3)) := by ring
      _ ≤ - ((#((univ : Finset V).powersetCard 2) : ℝ) * (2 * (n : ℝ) ^ 3)) := by
          have : (#((univ : Finset V).powersetCard 2) : ℝ) * (2 * (n : ℝ) ^ 3) ≤
              ((n : ℝ) ^ 2) * (2 * (n : ℝ) ^ 3) := by gcongr; exact_mod_cast hcR2
          linarith
      _ = ∑ _R ∈ (univ : Finset V).powersetCard 2, (- (2 * (n : ℝ) ^ 3)) := by simp
      _ ≤ ∑ R ∈ (univ : Finset V).powersetCard 2,
            ∑ P ∈ (univ \ R).powersetCard 2,
              ∑ Q ∈ ((univ \ R).powersetCard 2).filter (Disjoint P ·),
                (if R ∪ P ∈ H.edges then (-1 : ℝ) else 1) *
                  (if R ∪ Q ∈ H.edges then (-1 : ℝ) else 1) := sum_le_sum hinner
  linarith

/-- Existential form of the uniform `- C * |V| ^ 5` lower bound on
`∑_{S ∈ univ.powersetCard 6} sixSetQuad H S`. -/
theorem exists_nonneg_le_sum_sixSetQuad.{u} :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 4 V),
        - C * (Fintype.card V : ℝ) ^ 5 ≤
          ∑ S ∈ (univ : Finset V).powersetCard 6, sixSetQuad H S :=
  ⟨1 / 90, by positivity, fun H ↦ neg_div_90_mul_pow_five_le_sum_sixSetQuad H⟩

/-! ### 3. Turán density and stability of $C_6^{4-}$ -/

private lemma sum_card_edges_induceSubtype_powersetCard_six {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) :
    (∑ S ∈ (univ : Finset V).powersetCard 6, #(H.induceSubtype S).edges) =
      #H.edges * (Fintype.card V - 4).choose 2 := by
  have hlhs : (∑ S ∈ (univ : Finset V).powersetCard 6, #(H.induceSubtype S).edges) =
      ∑ e ∈ H.edges, #(((univ : Finset V).powersetCard 6).filter (e ⊆ ·)) := by
    simp_rw [card_edges_induceSubtype_eq_card_filter_subset]
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [hlhs]
  have hfib : ∀ e ∈ H.edges,
      #(((univ : Finset V).powersetCard 6).filter (e ⊆ ·)) = (Fintype.card V - 4).choose 2 := by
    intro e he
    have he4 : #e = 4 := H.edge_card e he
    have hbij : #(((univ : Finset V).powersetCard 6).filter (e ⊆ ·)) =
        #((univ \ e).powersetCard 2) := by
      refine card_bij (fun S _ ↦ S \ e) ?_ ?_ ?_
      · intro S hS
        rcases mem_filter.mp hS with ⟨hS6, heS⟩
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ S) Subset.rfl,
          by rw [card_sdiff_of_subset heS, (mem_powersetCard.mp hS6).2, he4]⟩
      · intro S₁ hS₁ S₂ hS₂ hEq
        rw [← union_sdiff_of_subset (mem_filter.mp hS₁).2,
          ← union_sdiff_of_subset (mem_filter.mp hS₂).2, hEq]
      · intro R hR
        rcases mem_powersetCard.mp hR with ⟨hRe, hcR⟩
        have hdisj : Disjoint e R := (subset_sdiff.mp hRe).2.symm
        have hsdiff : (e ∪ R) \ e = R := by
          ext z; simp only [mem_sdiff, mem_union]
          exact ⟨fun ⟨hz, hne⟩ ↦ hz.resolve_left hne,
            fun hzR ↦ ⟨Or.inr hzR, disjoint_right.mp hdisj hzR⟩⟩
        exact ⟨e ∪ R, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
          by rw [card_union_of_disjoint hdisj, he4, hcR]⟩, subset_union_left⟩, hsdiff⟩
    rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ e), card_univ, he4]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul]

private lemma choose_four_mul_sub_four_choose_two (n : ℕ) :
    n.choose 4 * (n - 4).choose 2 = 15 * n.choose 6 := by
  have hd4 := Nat.descFactorial_eq_factorial_mul_choose n 4
  have hd2 := Nat.descFactorial_eq_factorial_mul_choose (n - 4) 2
  have hd6 := Nat.descFactorial_eq_factorial_mul_choose n 6
  have hf4 : (4 : ℕ).factorial = 24 := by decide
  have hf2 : (2 : ℕ).factorial = 2 := by decide
  have hf6 : (6 : ℕ).factorial = 720 := by decide
  rw [hf4] at hd4
  rw [hf2] at hd2
  rw [hf6] at hd6
  have hprod : n.descFactorial 6 = n.descFactorial 4 * (n - 4).descFactorial 2 := by
    rw [show (6 : ℕ) = 4 + 1 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ (n - 4) 1, Nat.descFactorial_one, Nat.sub_sub]
    ring
  have h48 : 48 * (n.choose 4 * (n - 4).choose 2) = 48 * (15 * n.choose 6) := by
    calc 48 * (n.choose 4 * (n - 4).choose 2)
        = (24 * n.choose 4) * (2 * (n - 4).choose 2) := by ring
      _ = n.descFactorial 4 * (n - 4).descFactorial 2 := by rw [← hd4, ← hd2]
      _ = n.descFactorial 6 := hprod.symm
      _ = 720 * n.choose 6 := hd6
      _ = 48 * (15 * n.choose 6) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 48) h48

private lemma sum_slack_le_of_tightCycleMinus_six_free {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) :
    (∑ S ∈ (univ : Finset V).powersetCard 6,
        (3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) -
          2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ))) ≤
      45 * ((1 / 2 : ℝ) * ((Fintype.card V).choose 6 : ℝ) -
        (1 / 15 : ℝ) * (#H.edges : ℝ) * ((Fintype.card V - 4).choose 2 : ℝ) +
        (1 / 90 : ℝ) * (Fintype.card V : ℝ) ^ 5) := by
  have hid : (1 / 45 : ℝ) * (∑ S ∈ (univ : Finset V).powersetCard 6,
        (3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) -
          2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ))) =
      (1 / 2 : ℝ) * ((Fintype.card V).choose 6 : ℝ) -
        (1 / 15 : ℝ) * (∑ S ∈ (univ : Finset V).powersetCard 6,
          (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ)) -
        ∑ S ∈ (univ : Finset V).powersetCard 6, sixSetQuad H S := by
    rw [mul_sum]
    have hpt : ∀ S ∈ (univ : Finset V).powersetCard 6,
        (1 / 45 : ℝ) * (3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) -
          2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ)) =
        (1 / 2 : ℝ) - (1 / 15 : ℝ) * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) -
          sixSetQuad H S := fun S _ ↦ by
      have h := (one_half_sub_div_fifteen_sub_sixSetQuad H S).symm
      linarith
    rw [sum_congr rfl hpt, sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      card_powersetCard, card_univ, nsmul_eq_mul]
    ring
  have hsum_m : (∑ S ∈ (univ : Finset V).powersetCard 6,
      (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ)) =
      (#H.edges : ℝ) * ((Fintype.card V - 4).choose 2 : ℝ) := by
    have hcongr : (∑ S ∈ (univ : Finset V).powersetCard 6,
        (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ)) =
        ∑ S ∈ (univ : Finset V).powersetCard 6, (#(H.induceSubtype S).edges : ℝ) :=
      sum_congr rfl fun S hS ↦ by
        rw [card_edgeFinset_complementPairGraph (H.induceSubtype S)
          (by rw [Fintype.card_coe]; exact (mem_powersetCard.mp hS).2)]
    rw [hcongr, ← Nat.cast_sum, sum_card_edges_induceSubtype_powersetCard_six, Nat.cast_mul]
  rw [hsum_m] at hid
  have hquad := neg_div_90_mul_pow_five_le_sum_sixSetQuad H
  linarith

/-- Upper bound `singleTuranDensity (tightCycleMinus 4 6 _) ≤ 1 / 2` proved directly via the
six-vertex quadratic average `sixSetQuad`. -/
theorem singleTuranDensity_tightCycleMinus_six_le_one_half :
    singleTuranDensity (tightCycleMinus 4 6 (by decide)) ≤ 1 / 2 := by
  let F := tightCycleMinus 4 6 (by decide)
  have hev_ch6 : ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 2 : ℝ) < ((6 : ℕ).factorial : ℝ) * (n.choose 6 : ℝ) / (n : ℝ) ^ 6 :=
    (tendsto_factorial_mul_choose_div_pow 6).eventually (lt_mem_nhds (by norm_num))
  rcases Filter.eventually_atTop.mp hev_ch6 with ⟨N₁, hN₁⟩
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      (singleTuranNumber F n : ℝ) / (n.choose 4 : ℝ) ≤ 1 / 2 + 16 / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (max 6 N₁)] with n hn
    have hn6 : 6 ≤ n := (le_max_left 6 N₁).trans hn
    have hnN₁ : N₁ ≤ n := (le_max_right 6 N₁).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hch4_pos : (0 : ℝ) < (n.choose 4 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hsub2_pos : (0 : ℝ) < ((n - 4).choose 2 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hnot_emp : ¬ F.Embeds (empty 4 (Fin n)) := fun hemb ↦ by
      rcases embeds_iff.mp hemb with ⟨g, hg⟩
      have h5 : #F.edges = 5 := card_edges_tightCycleMinus (by decide) (by decide)
      rcases card_pos.mp (by omega : 0 < #F.edges) with ⟨e, he⟩
      have himg := (isEmbed_iff.mp hg).2.image_mem he
      simp at himg
    obtain ⟨H, hH_free, hH_card⟩ := exists_not_embeds_card_edges_eq_singleTuranNumber hnot_emp
    have hslack_nonneg : 0 ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard 6,
        (3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) -
          2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ)) := by
      refine sum_nonneg fun S hS ↦ ?_
      have hle := two_mul_disjointEdgePairs_le_of_tightCycleMinus_six_free hH_free
        (mem_powersetCard.mp hS).2
      have hle_real : 2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ) ≤
          3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) := by exact_mod_cast hle
      linarith
    have hslack_le := sum_slack_le_of_tightCycleMinus_six_free H
    rw [Fintype.card_fin, hH_card] at hslack_le
    have hch_id : (n.choose 4 : ℝ) * ((n - 4).choose 2 : ℝ) = 15 * (n.choose 6 : ℝ) := by
      exact_mod_cast choose_four_mul_sub_four_choose_two n
    have hineq1 : (singleTuranNumber F n : ℝ) * ((n - 4).choose 2 : ℝ) ≤
        (1 / 2 : ℝ) * ((n.choose 4 : ℝ) * ((n - 4).choose 2 : ℝ)) +
          (1 / 6 : ℝ) * (n : ℝ) ^ 5 := by
      linarith
    have hdiv1 : (singleTuranNumber F n : ℝ) / (n.choose 4 : ℝ) ≤
        1 / 2 + ((1 / 6 : ℝ) * (n : ℝ) ^ 5) / (15 * (n.choose 6 : ℝ)) := by
      rw [← hch_id]
      rw [div_le_iff₀ hch4_pos]
      calc (singleTuranNumber F n : ℝ)
          = ((singleTuranNumber F n : ℝ) * ((n - 4).choose 2 : ℝ)) /
              ((n - 4).choose 2 : ℝ) := by
            field_simp [hsub2_pos.ne']
        _ ≤ ((1 / 2 : ℝ) * ((n.choose 4 : ℝ) * ((n - 4).choose 2 : ℝ)) +
              (1 / 6 : ℝ) * (n : ℝ) ^ 5) / ((n - 4).choose 2 : ℝ) := by gcongr
        _ = (1 / 2 + ((1 / 6 : ℝ) * (n : ℝ) ^ 5) /
              ((n.choose 4 : ℝ) * ((n - 4).choose 2 : ℝ))) * (n.choose 4 : ℝ) := by
            field_simp [hch4_pos.ne', hsub2_pos.ne']
    have h720_nat : (6 : ℕ).factorial = 720 := by decide
    have h720 : ((6 : ℕ).factorial : ℝ) = 720 := by exact_mod_cast h720_nat
    have hch6_ge : (n : ℝ) ^ 6 ≤ 1440 * (n.choose 6 : ℝ) := by
      have hlt := hN₁ n hnN₁
      rw [h720, lt_div_iff₀ (pow_pos hn_pos 6)] at hlt
      linarith
    have hch6_pos : (0 : ℝ) < (n.choose 6 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hn6)
    have herr_le : ((1 / 6 : ℝ) * (n : ℝ) ^ 5) / (15 * (n.choose 6 : ℝ)) ≤ 16 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      calc (1 / 6 : ℝ) * (n : ℝ) ^ 5 * (n : ℝ)
          = (1 / 6 : ℝ) * (n : ℝ) ^ 6 := by ring
        _ ≤ (1 / 6 : ℝ) * (1440 * (n.choose 6 : ℝ)) := by gcongr
        _ = 16 * (15 * (n.choose 6 : ℝ)) := by ring
    linarith
  have htend_rhs : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + 16 / (n : ℝ)) Filter.atTop
      (nhds (1 / 2)) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := (16 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  exact le_of_tendsto_of_tendsto (tendsto_singleTuranNumber_div_choose F) htend_rhs hbound

/-- The Turán density of $C_6^{4-}$ is `1 / 2`. -/
theorem singleTuranDensity_tightCycleMinus_six :
    singleTuranDensity (tightCycleMinus 4 6 (by decide)) = 1 / 2 :=
  le_antisymm singleTuranDensity_tightCycleMinus_six_le_one_half
    (one_half_le_singleTuranDensity_tightCycleMinus (k := 1) (by decide))

/-- For every `0 < γ`, there exist `0 < ε` and `N₀` such that in any $C_6^{4-}$-free $4$-graph `H`
on `Fintype.card V ≥ N₀` vertices with `(#H.edges : ℝ) ≥ (1 / 2 - ε) * (Fintype.card V).choose 4`,
every $6$-vertex $4$-graph `Q` not isomorphic to any of `sixGraphQ 0 .. sixGraphQ 3` satisfies
`(indCount Q H : ℝ) ≤ γ * |V| ^ 6`. -/
theorem indCount_six_le_of_tightCycleMinus_six_free.{u} {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 4 V),
        N₀ ≤ Fintype.card V →
        ¬ (tightCycleMinus 4 6 (by decide)).Embeds H →
        (1 / 2 - ε) * ((Fintype.card V).choose 4 : ℝ) ≤ (#H.edges : ℝ) →
        ∀ Q : UniformHypergraph 4 (Fin 6),
          (∀ i : Fin 4, ¬ Q.IsIso (sixGraphQ ⟨i.1, by omega⟩)) →
          (indCount Q H : ℝ) ≤ γ * (Fintype.card V : ℝ) ^ 6 := by
  classical
  let ε : ℝ := γ / 90
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let N₀ : ℕ := max 6 (⌈1 / γ⌉₊ + 1)
  refine ⟨ε, hε, N₀, fun {V} _ _ H hV hfree hdense Q hQ ↦ ?_⟩
  set n : ℕ := Fintype.card V
  have hn6 : 6 ≤ n := (le_max_left 6 _).trans hV
  have hn_ceil : ⌈1 / γ⌉₊ + 1 ≤ n := (le_max_right 6 _).trans hV
  let Copies : Finset (Finset V) :=
    ((univ : Finset V).powersetCard 6).filter fun S ↦ (H.induceSubtype S).IsIso Q
  have hCopies_card : #Copies = indCount Q H := by
    rw [indCount_def, Fintype.card_fin]
  have hslack_ge_one : ∀ S ∈ Copies,
      (1 : ℝ) ≤ 3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) -
        2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ) := by
    intro S hS
    rcases mem_filter.mp hS with ⟨hS6, hiso⟩
    have hnot_S : ∀ i : Fin 4, ¬ (H.induceSubtype S).IsIso (sixGraphQ ⟨i.1, by omega⟩) :=
      fun i hi ↦ hQ i (hiso.symm.trans hi)
    have h1 := one_le_slack_of_tightCycleMinus_six_free hfree (mem_powersetCard.mp hS6).2 hnot_S
    have hle := two_mul_disjointEdgePairs_le_of_tightCycleMinus_six_free hfree
      (mem_powersetCard.mp hS6).2
    have h1_int : (1 : ℤ) ≤ 3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℤ) -
        2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℤ) := by omega
    exact_mod_cast h1_int
  have hslack_nonneg : ∀ S ∈ (univ : Finset V).powersetCard 6,
      0 ≤ 3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) -
        2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ) := by
    intro S hS
    have hle := two_mul_disjointEdgePairs_le_of_tightCycleMinus_six_free hfree
      (mem_powersetCard.mp hS).2
    have hle_real : 2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ) ≤
        3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) := by exact_mod_cast hle
    linarith
  have hind_le_slack : (indCount Q H : ℝ) ≤
      ∑ S ∈ (univ : Finset V).powersetCard 6,
        (3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) -
          2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ)) := by
    calc (indCount Q H : ℝ)
        = ∑ _S ∈ Copies, (1 : ℝ) := by simp [hCopies_card]
      _ ≤ ∑ S ∈ Copies,
            (3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) -
              2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ)) :=
          sum_le_sum hslack_ge_one
      _ ≤ ∑ S ∈ (univ : Finset V).powersetCard 6,
            (3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) -
              2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S hS _ ↦ hslack_nonneg S hS
  have hslack_upper := sum_slack_le_of_tightCycleMinus_six_free H
  have hch_id : (n.choose 4 : ℝ) * ((n - 4).choose 2 : ℝ) = 15 * (n.choose 6 : ℝ) := by
    exact_mod_cast choose_four_mul_sub_four_choose_two n
  have hmul_dense : (1 / 2 - ε) * (15 * (n.choose 6 : ℝ)) ≤
      (#H.edges : ℝ) * ((n - 4).choose 2 : ℝ) := by
    rw [← hch_id, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdense (Nat.cast_nonneg _)
  have hch6_le_pow : (n.choose 6 : ℝ) ≤ (n : ℝ) ^ 6 := by exact_mod_cast nat_choose_le_pow n 6
  have h1_le_γn : (1 : ℝ) ≤ γ * (n : ℝ) := by
    have hceil : 1 / γ ≤ (n : ℝ) :=
      (Nat.le_ceil (1 / γ)).trans (by exact_mod_cast (Nat.le_succ _).trans hn_ceil)
    exact (div_le_iff₀' hγ).mp hceil
  have hpow5_le : (1 / 2 : ℝ) * (n : ℝ) ^ 5 ≤ (γ / 2) * (n : ℝ) ^ 6 := by
    calc (1 / 2 : ℝ) * (n : ℝ) ^ 5
        = (1 / 2 : ℝ) * (1 * (n : ℝ) ^ 5) := by ring
      _ ≤ (1 / 2 : ℝ) * ((γ * (n : ℝ)) * (n : ℝ) ^ 5) := by gcongr
      _ = (γ / 2) * (n : ℝ) ^ 6 := by ring
  have heps_le : 45 * ε * (n.choose 6 : ℝ) ≤ (γ / 2) * (n : ℝ) ^ 6 := by
    dsimp only [ε]
    calc 45 * (γ / 90) * (n.choose 6 : ℝ)
        = (γ / 2) * (n.choose 6 : ℝ) := by ring
      _ ≤ (γ / 2) * (n : ℝ) ^ 6 := by gcongr
  change (indCount Q H : ℝ) ≤ γ * (n : ℝ) ^ 6
  change (∑ S ∈ (univ : Finset V).powersetCard 6, _) ≤
    45 * ((1 / 2 : ℝ) * (n.choose 6 : ℝ) -
      (1 / 15 : ℝ) * (#H.edges : ℝ) * ((n - 4).choose 2 : ℝ) +
      (1 / 90 : ℝ) * (n : ℝ) ^ 5) at hslack_upper
  linarith

/-- Edit-distance stability for $C_6^{4-}$: for every `0 < δ`, there exist `0 < ε` and `N₀` such
that every $C_6^{4-}$-free $4$-graph `H` on `Fintype.card V ≥ N₀` vertices with at least
`(1 / 2 - ε) * (Fintype.card V).choose 4` edges is within edit distance `δ * |V| ^ 4` of a complete
odd-bipartite $4$-graph `G`. -/
theorem stability_tightCycleMinus_six.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 4 V),
        N₀ ≤ Fintype.card V →
        ¬ (tightCycleMinus 4 6 (by decide)).Embeds H →
        (1 / 2 - ε) * ((Fintype.card V).choose 4 : ℝ) ≤ (#H.edges : ℝ) →
        ∃ G : UniformHypergraph 4 V,
          IsCompleteOddBipartite G ∧ (H.editDist G : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 4 := by
  let ℱ : Set (UniformHypergraph 4 (Fin 6)) :=
    {Q | ∀ i : Fin 4, ¬ Q.IsIso (sixGraphQ ⟨i.1, by omega⟩)}
  obtain ⟨γ, hγ, N₁, hrem⟩ := induced_removal_fin_set.{u} (by decide : 2 ≤ 4) hδ ℱ
  obtain ⟨ε, hε, N₂, hsparse⟩ := indCount_six_le_of_tightCycleMinus_six_free.{u} hγ
  refine ⟨ε, hε, max 6 (max N₁ N₂), fun {V} _ _ H hV hfree hdense ↦ ?_⟩
  have hn6 : 6 ≤ Fintype.card V := (le_max_left 6 _).trans hV
  have hnN₁ : N₁ ≤ Fintype.card V := (le_max_left N₁ N₂).trans ((le_max_right 6 _).trans hV)
  have hnN₂ : N₂ ≤ Fintype.card V := (le_max_right N₁ N₂).trans ((le_max_right 6 _).trans hV)
  obtain ⟨G, hedit, hG_free⟩ := hrem H hnN₁ fun Q hQ ↦ hsparse H hnN₂ hfree hdense Q hQ
  have hG_four : ∀ S : Finset V, #S = 6 →
      ∃ i : Fin 4, (G.induceSubtype S).IsIso (sixGraphQ ⟨i.1, by omega⟩) := by
    intro S hS6
    let eS : S ≃ Fin 6 :=
      (Fintype.equivFin S).trans (finCongr (by rw [Fintype.card_coe]; exact hS6))
    let QS : UniformHypergraph 4 (Fin 6) := (G.induceSubtype S).mapEquiv eS
    have hiso_QS : (G.induceSubtype S).IsIso QS :=
      isIso_iff.mpr ⟨(G.induceSubtype S).isoMapEquiv eS⟩
    have hnot_ℱ : ¬ ∀ i : Fin 4, ¬ QS.IsIso (sixGraphQ ⟨i.1, by omega⟩) := fun hmem ↦
      (indCount_eq_zero_iff.mp (hG_free QS hmem)) S (by rw [Fintype.card_fin, hS6]) hiso_QS
    push Not at hnot_ℱ
    rcases hnot_ℱ with ⟨i, hi⟩
    exact ⟨i, hiso_QS.trans hi⟩
  exact ⟨G, isCompleteOddBipartite_of_six_vertex_types hn6 hG_four, hedit⟩

end Papers.arxiv_2606_22828
