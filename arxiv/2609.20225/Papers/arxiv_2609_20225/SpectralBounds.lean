module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongtao Li, Lele Liu, and Bo Ning, "The spectral Erdős book theorem: sharp bounds and stability",
arXiv:2609.20225, https://arxiv.org/abs/2609.20225. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_20225.PerronCounting
public import Papers.arxiv_2609_20225.TightCore

import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum

/-!
# Spectral Book Bounds, Equality Characterizations, and Spectral Khadžiivanov Theorem

Formalization of the main spectral book bounds and equality characterizations of Yongtao Li, Lele
Liu, and Bo Ning, *The spectral Erdős book theorem: sharp bounds and stability*
(`arXiv:2609.20225`), establishing the edge-spectral book bounds and their equality
characterizations, the refined Bollobás–Nikiforov spectral triangle bound, the vertex-spectral
Erdős book theorem (confirming the Zhai–Lin conjecture) and fixed-order Edwards / Khadžiivanov
spectral bounds with equality characterizations, and the spectral Khadžiivanov theorem.

## Main declarations

- **Edge-spectral book bound and equality**:
  - `SimpleGraph.SpectralBook.bookSize_ge_edgeSpectral_of_not_iso_completeBipartite_posDegree`
  - `SimpleGraph.SpectralBook.bookSize_ge_edgeSpectral`
  - `SimpleGraph.SpectralBook.bookSize_eq_edgeSpectral_iff_posDegree`
  - `SimpleGraph.SpectralBook.bookSize_eq_edgeSpectral_iff`
- **Dense edge-spectral book bound and equality**:
  - `SimpleGraph.SpectralBook.IsRegularCompleteMultipartite`,
    `SimpleGraph.SpectralBook.isRegularCompleteMultipartite_def`,
    `SimpleGraph.SpectralBook.isRegularCompleteMultipartite_iff`,
    `SimpleGraph.SpectralBook.Iso.isRegularCompleteMultipartite_iff`,
    `SimpleGraph.SpectralBook.isRegularCompleteMultipartite_iff_exists_iso_completeEquipartiteGraph`
  - `SimpleGraph.SpectralBook.bookSize_ge_two_lambda`
  - `SimpleGraph.SpectralBook.bookSize_eq_two_lambda_iff_posDegree`
  - `SimpleGraph.SpectralBook.bookSize_eq_two_lambda_iff`
- **Refined Bollobás–Nikiforov triangle bound**:
  - `SimpleGraph.SpectralBook.three_mul_card_cliqueFinset_three_ge_refined`
  - `SimpleGraph.SpectralBook.three_mul_card_cliqueFinset_three_eq_refined_iff_posDegree`
  - `SimpleGraph.SpectralBook.three_mul_card_cliqueFinset_three_eq_refined_iff`
- **Vertex-spectral book bounds and equality**:
  - `SimpleGraph.SpectralBook.bookSize_ge_third_adjSpectralRadius`
  - `SimpleGraph.SpectralBook.bookSize_ge_floor_sixth_add_one`
  - `SimpleGraph.SpectralBook.bookSize_eq_third_adjSpectralRadius_iff`
  - `SimpleGraph.SpectralBook.adjSpectralRadius_eq_of_bookSize_eq_third`
  - `SimpleGraph.SpectralBook.bookSize_ge_fixedOrder`
  - `SimpleGraph.SpectralBook.bookSize_eq_two_lambda_sub_card_iff`
  - `SimpleGraph.SpectralBook.bookSize_eq_lambda_sub_third_card_iff`
- **Spectral Khadžiivanov theorem**:
  - `SimpleGraph.SpectralBook.adjSpectralRadius_turanGraph_ge`
  - `SimpleGraph.SpectralBook.spectral_khadziivanov`

## Source correspondence

Corresponds to `Sharp_spectral_booksize-9-16.tex`:
- Section 1 & Section 2.2: `bookSize_ge_edgeSpectral_of_not_iso_completeBipartite_posDegree`,
  `bookSize_ge_edgeSpectral`, `bookSize_eq_edgeSpectral_iff_posDegree`,
  `bookSize_eq_edgeSpectral_iff`, `IsRegularCompleteMultipartite`, `bookSize_ge_two_lambda`,
  `bookSize_eq_two_lambda_iff_posDegree`, `bookSize_eq_two_lambda_iff`.
- Section 1.4 & Section 2.3:
  `three_mul_card_cliqueFinset_three_ge_refined`,
  `three_mul_card_cliqueFinset_three_eq_refined_iff_posDegree`,
  `three_mul_card_cliqueFinset_three_eq_refined_iff`.
- Section 1.1–1.2, Section 2.4 & Section 3.1:
  `bookSize_ge_third_adjSpectralRadius`, `bookSize_ge_floor_sixth_add_one`,
  `bookSize_eq_third_adjSpectralRadius_iff`, `adjSpectralRadius_eq_of_bookSize_eq_third`,
  `bookSize_ge_fixedOrder`, `bookSize_eq_two_lambda_sub_card_iff`,
  `bookSize_eq_lambda_sub_third_card_iff`.
- Section 5.2:
  `adjSpectralRadius_turanGraph_ge`, `spectral_khadziivanov`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace SimpleGraph.SpectralBook

/-! ### 1. Structural & Induced-Subgraph Helpers -/

section Helpers

private noncomputable def isoOfInduceUniv {V : Type*} (G : SimpleGraph V) {S : Set V}
    (hS : S = Set.univ) : G.induce S ≃g G where
  toFun u := u.1
  invFun v := ⟨v, hS.symm ▸ Set.mem_univ v⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private noncomputable def isoInduceOfSetEq {V : Type*} (G : SimpleGraph V) {S T : Set V}
    (hST : S = T) : G.induce S ≃g G.induce T where
  toFun u := ⟨u.1, hST ▸ u.2⟩
  invFun u := ⟨u.1, hST.symm ▸ u.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

private lemma posDegree_eq_univ_of_degree_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, 0 < G.degree v) :
    {v : V | 0 < G.degree v} = Set.univ :=
  Set.ext fun v ↦ ⟨fun _ ↦ Set.mem_univ v, fun _ ↦ hdeg v⟩

private lemma adjSpectralRadius_pos_of_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) :
    0 < G.adjSpectralRadius := by
  linarith [G.one_le_adjSpectralRadius_of_card_edgeFinset_pos hm]

private lemma one_le_edgeFinset_of_adjSpectralRadius_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hρ : 0 < G.adjSpectralRadius) :
    1 ≤ #G.edgeFinset := by
  by_contra h0
  have hez : #G.edgeFinset = 0 := by omega
  have hbot : G = ⊥ := by
    ext u v; simp only [bot_adj, iff_false]; intro huv
    have hmem : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr huv
    rw [Finset.card_eq_zero.mp hez] at hmem; exact Finset.notMem_empty _ hmem
  have hmat : G.adjMatrix ℝ = 0 := by ext i j; simp [adjMatrix_apply, hbot]
  rw [adjSpectralRadius_def, hmat, Matrix.realSpectralRadius_zero] at hρ
  exact lt_irrefl 0 hρ

private lemma subset_posDegree_of_supp_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : G.ConnectedComponent}
    (hc_conn : (G.induce c.supp).Connected) (hmc : 1 ≤ #(G.induce c.supp).edgeFinset) :
    c.supp ⊆ {v : V | 0 < G.degree v} := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp hmc
  induction e using Sym2.ind with
  | _ a b =>
    have hab : (G.induce c.supp).Adj a b := (G.induce c.supp).mem_edgeFinset.mp he
    intro v hv
    by_cases hva : v = a.1
    · exact hva ▸ (G.degree_pos_iff_exists_adj a.1).mpr ⟨b.1, hab⟩
    · obtain ⟨p⟩ := hc_conn ⟨v, hv⟩ a
      have hp_nil : ¬ p.Nil := fun hnil ↦ hva (congrArg Subtype.val hnil.eq)
      exact (G.degree_pos_iff_exists_adj v).mpr ⟨p.snd.1, p.adj_snd hp_nil⟩

private lemma supp_eq_posDegree_of_card_edgeFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : G.ConnectedComponent}
    (hc_conn : (G.induce c.supp).Connected) (hm : 1 ≤ #G.edgeFinset)
    (heq : #(G.induce c.supp).edgeFinset = #G.edgeFinset) :
    c.supp = {v : V | 0 < G.degree v} := by
  refine Set.Subset.antisymm (subset_posDegree_of_supp_edge hc_conn (heq.symm ▸ hm)) fun v hv ↦ ?_
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp hv
  by_contra hvc
  let f : (G.induce c.supp).edgeSet ↪ G.edgeSet := (Embedding.induce c.supp).mapEdgeSet
  have hcard : Fintype.card (G.induce c.supp).edgeSet = Fintype.card G.edgeSet := by
    rwa [← edgeFinset_card, ← edgeFinset_card]
  have hsurj := (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩ |>.2
  obtain ⟨⟨e', _⟩, hfe⟩ := hsurj ⟨s(v, w), hvw⟩
  induction e' using Sym2.ind with
  | _ x y =>
    rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp hfe) with ⟨rfl, _⟩ | ⟨_, hy⟩
    · exact hvc x.2
    · exact hvc (hy ▸ y.2)

private lemma connected_of_card_edgeFinset_component_eq_of_degree_pos {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {c : G.ConnectedComponent}
    (hc_conn : (G.induce c.supp).Connected) (hm : 1 ≤ #G.edgeFinset)
    (heq : #(G.induce c.supp).edgeFinset = #G.edgeFinset) (hdeg : ∀ v, 0 < G.degree v) :
    G.Connected :=
  (isoOfInduceUniv G ((supp_eq_posDegree_of_card_edgeFinset_eq hc_conn hm heq).trans
    (posDegree_eq_univ_of_degree_pos hdeg))).connected_iff.mp hc_conn

private lemma completeMultipartite_of_outsideEdges_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ}
    (hx_pos : ∀ v, 0 < x v) (hS0 : weightedOutsideEdges G x = 0) :
    G.IsCompleteMultipartite := by
  have hs_zero : ∀ v : V, outsideEdgeCount G v = 0 := fun v ↦ by
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦
      mul_nonneg (hx_pos w).le (Nat.cast_nonneg _))).mp
      (by simpa [weightedOutsideEdges_def] using hS0)
    have hv := (mul_eq_zero.mp (hsum v (Finset.mem_univ v))).resolve_left (hx_pos v).ne'
    exact_mod_cast hv
  rw [isCompleteMultipartite_iff_forall]
  intro u v w huv hvw huw
  exact ((outsideEdgeCount_eq_zero_iff G v).mp (hs_zero v) u w huw).elim
    (fun hvu ↦ huv hvu.symm) hvw

private lemma sq_le_of_sqrt_le {m : ℕ} {r : ℝ} (h : Real.sqrt (m : ℝ) ≤ r) :
    (m : ℝ) ≤ r ^ 2 := by
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) h
  rwa [Real.mul_self_sqrt (Nat.cast_nonneg _), ← sq] at hsq

end Helpers

/-! ### 2. Edge-Spectral Book Bound and Equality (`thm:edge-spectral-intro`, `prop:equality-edge`)
-/

section EdgeSpectral

private lemma bookSize_ge_edgeSpectral_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hm : 1 ≤ #G.edgeFinset)
    (hle : (#G.edgeFinset : ℝ) ≤ G.adjSpectralRadius ^ 2) (hnbip : ¬ G.IsCompleteBipartite) :
    G.adjSpectralRadius - 2 * (#G.edgeFinset : ℝ) / (3 * G.adjSpectralRadius) ≤
      (G.bookSize : ℝ) := by
  obtain ⟨x, hx_pos, hx_sum, hx_eig⟩ := Connected.exists_pos_l1Unit_eigenvector hconn
  have hx_nn : ∀ v, 0 ≤ x v := fun v ↦ (hx_pos v).le
  have hT_pos := weightedTriangles_pos_of_card_edgeFinset_le_sq hm hle hnbip hx_pos hx_sum hx_eig
  have hβ_pos : (0 : ℝ) < (G.bookSize : ℝ) := by
    exact_mod_cast one_le_bookSize_of_not_cliqueFree_three
      (not_cliqueFree_three_of_weightedTriangles_pos hT_pos)
  have hρ_pos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos_of_edge hm
  have hBN := spectral_bollobas_nikiforov G hx_nn hx_sum hx_eig
  have hβδ_nn := mul_nonneg hβ_pos.le (sub_nonneg.mpr hle)
  have h3β_nn : 0 ≤ 3 * (G.bookSize : ℝ) - G.adjSpectralRadius := by
    by_contra! hlt; linarith [mul_neg_of_neg_of_pos hlt hT_pos]
  have hT_up := weightedTriangles_le_half_bookSize_mul_adjSpectralRadius G hx_nn hx_sum hx_eig
  have hchain := hBN.trans (mul_le_mul_of_nonneg_left hT_up h3β_nn)
  have hcancel : 2 * (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ)) ≤
      G.adjSpectralRadius * (3 * (G.bookSize : ℝ) - G.adjSpectralRadius) := by nlinarith
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith

/-- **Edge-spectral book bound** (isolated-vertex-insensitive form): if `G` has `m ≥ 1` edges,
`√m ≤ λ(G)`, and the subgraph of `G` induced by its positive-degree vertices is not complete
bipartite, then `bk(G) ≥ λ(G) - 2m / (3λ(G))`. -/
theorem bookSize_ge_edgeSpectral_of_not_iso_completeBipartite_posDegree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset)
    (hρ : Real.sqrt (#G.edgeFinset : ℝ) ≤ G.adjSpectralRadius)
    (hnot : ¬ (G.induce {v : V | 0 < G.degree v}).IsCompleteBipartite) :
    G.adjSpectralRadius - 2 * (#G.edgeFinset : ℝ) / (3 * G.adjSpectralRadius) ≤
      (G.bookSize : ℝ) := by
  obtain ⟨e₀, _⟩ := Finset.card_pos.mp hm
  have : Nonempty V := by induction e₀ using Sym2.ind with | _ u _ => exact ⟨u⟩
  obtain ⟨c, hc_conn, hc_ρ, hc_m, hc_bk, _⟩ := exists_connectedComponent_adjSpectralRadius_eq G
  have hρ_pos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos_of_edge hm
  have hm_sq : (#G.edgeFinset : ℝ) ≤ G.adjSpectralRadius ^ 2 := sq_le_of_sqrt_le hρ
  have hc_m_pos : 1 ≤ #(G.induce c.supp).edgeFinset :=
    one_le_edgeFinset_of_adjSpectralRadius_pos (hc_ρ.symm ▸ hρ_pos)
  have hc_le_sq : (#(G.induce c.supp).edgeFinset : ℝ) ≤ (G.induce c.supp).adjSpectralRadius ^ 2 :=
    (Nat.cast_le.mpr hc_m).trans (hc_ρ.symm ▸ hm_sq)
  have hc_nbip : ¬ (G.induce c.supp).IsCompleteBipartite := fun hcb ↦ by
    have hsq_eq := hcb.adjSpectralRadius_sq_eq_card_edgeFinset
    rw [hc_ρ] at hsq_eq
    have hm_le_r : (#(G.induce c.supp).edgeFinset : ℝ) ≤ (#G.edgeFinset : ℝ) :=
      Nat.cast_le.mpr hc_m
    have hm_eq_r : (#(G.induce c.supp).edgeFinset : ℝ) = (#G.edgeFinset : ℝ) := by linarith
    have hm_eq : #(G.induce c.supp).edgeFinset = #G.edgeFinset := Nat.cast_injective hm_eq_r
    exact hnot ((isoInduceOfSetEq G (supp_eq_posDegree_of_card_edgeFinset_eq
      hc_conn hm hm_eq)).isCompleteBipartite_iff.mp hcb)
  have hbound := bookSize_ge_edgeSpectral_connected hc_conn hc_m_pos hc_le_sq hc_nbip
  rw [hc_ρ] at hbound
  have hdiv_le : 2 * (#(G.induce c.supp).edgeFinset : ℝ) / (3 * G.adjSpectralRadius) ≤
      2 * (#G.edgeFinset : ℝ) / (3 * G.adjSpectralRadius) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc_m) (by norm_num)) (by positivity)
  linarith [show ((G.induce c.supp).bookSize : ℝ) ≤ (G.bookSize : ℝ) from Nat.cast_le.mpr hc_bk]

/-- **Edge-spectral book theorem**: if `G` has `m ≥ 1` edges, no isolated vertices
(`∀ v, 0 < G.degree v`), `√m ≤ λ(G)`, and is not complete bipartite, then
`bk(G) ≥ λ(G) - 2m / (3λ(G))`. -/
theorem bookSize_ge_edgeSpectral {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) (hdeg : ∀ v, 0 < G.degree v)
    (hρ : Real.sqrt (#G.edgeFinset : ℝ) ≤ G.adjSpectralRadius) (hnot : ¬ G.IsCompleteBipartite) :
    G.adjSpectralRadius - 2 * (#G.edgeFinset : ℝ) / (3 * G.adjSpectralRadius) ≤
      (G.bookSize : ℝ) :=
  bookSize_ge_edgeSpectral_of_not_iso_completeBipartite_posDegree G hm hρ fun hcb ↦ hnot
    ((isoOfInduceUniv G (posDegree_eq_univ_of_degree_pos hdeg)).isCompleteBipartite_iff.mp hcb)

private lemma local_charging_pointwise_iff_cliqueFree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ v : V, ∀ K ∈ G.cliqueFinset 3, v ∉ K →
      #(K ∩ G.neighborFinset v) = 1 ∨ #(K ∩ G.neighborFinset v) = 2) ↔
      G.CliqueFree 4 ∧ ∀ v : V, (G.induce {w : V | w ≠ v ∧ ¬ G.Adj v w}).CliqueFree 3 := by
  constructor
  · intro h
    refine ⟨fun Q hQ ↦ ?_, fun v T hT ↦ ?_⟩
    · obtain ⟨v, hvQ⟩ := Finset.card_pos.mp (by rw [hQ.card_eq]; omega)
      let K := Q.erase v
      have hK3 : K ∈ G.cliqueFinset 3 := mem_cliqueFinset_iff.mpr
        ⟨hQ.isClique.subset (Finset.erase_subset v Q),
          by rw [Finset.card_erase_of_mem hvQ, hQ.card_eq]⟩
      have hsub : K ⊆ G.neighborFinset v := fun w hw ↦ (G.mem_neighborFinset v w).mpr
        (hQ.isClique hvQ (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm)
      have hcard : #(K ∩ G.neighborFinset v) = 3 := by
        rw [Finset.inter_eq_left.mpr hsub, (mem_cliqueFinset_iff.mp hK3).card_eq]
      rcases h v K hK3 (Finset.notMem_erase v Q) with h1 | h2 <;> omega
    · let K : Finset V := T.map (.subtype _)
      have hK3 : K ∈ G.cliqueFinset 3 :=
        mem_cliqueFinset_iff.mpr ((isNClique_induce_iff _ T 3).mp hT)
      have hvK : v ∉ K := fun hv ↦ by obtain ⟨u, _, huv⟩ := Finset.mem_map.mp hv; exact u.2.1 huv
      have hemp : K ∩ G.neighborFinset v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        obtain ⟨hwK, hwN⟩ := Finset.mem_inter.mp hw
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hwK
        exact u.2.2 ((G.mem_neighborFinset v u.1).mp hwN)
      have hcard : #(K ∩ G.neighborFinset v) = 0 := by rw [hemp, Finset.card_empty]
      rcases h v K hK3 hvK with h1 | h2 <;> omega
  · rintro ⟨hcf4, hcf3_out⟩ v K hK hvK
    have hKcl := mem_cliqueFinset_iff.mp hK
    have hle3 : #(K ∩ G.neighborFinset v) ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq hKcl.card_eq
    have hne0 : #(K ∩ G.neighborFinset v) ≠ 0 := fun h0 ↦ by
      have hemp := Finset.card_eq_zero.mp h0
      have hK_out : ∀ w ∈ K, w ∈ {w : V | w ≠ v ∧ ¬ G.Adj v w} := fun w hw ↦
        ⟨fun hwv ↦ hvK (hwv ▸ hw), fun hvw ↦ Finset.notMem_empty w
          (hemp ▸ Finset.mem_inter.mpr ⟨hw, (G.mem_neighborFinset v w).mpr hvw⟩)⟩
      let T : Finset {w : V | w ≠ v ∧ ¬ G.Adj v w} := K.subtype _
      have hmap : T.map (.subtype _) = K := by
        rw [Finset.subtype_map, Finset.filter_eq_self.mpr hK_out]
      exact hcf3_out v T ((isNClique_induce_iff _ T 3).mpr (hmap.symm ▸ hKcl))
    have hne3 : #(K ∩ G.neighborFinset v) ≠ 3 := fun h3 ↦ by
      have heq := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_left : K ∩ G.neighborFinset v ⊆ K) (by rw [h3, hKcl.card_eq])
      have hsub : K ⊆ G.neighborFinset v := heq ▸ Finset.inter_subset_right
      exact hcf4 (insert v K) (isNClique_insert_of_adj hKcl fun w hw ↦
        (G.mem_neighborFinset v w).mp (hsub hw))
    omega

/-- **Equality characterization above the Nosal threshold**: for a finite simple graph `G` with
`m ≥ 1` edges, no isolated vertices (`∀ v, 0 < G.degree v`), and `m < λ(G)^2`, equality
`bk(G) = λ(G) - 2m / (3λ(G))` holds if and only if `G` is connected, `K₄`-free, every edge of `G`
lies in exactly `bk(G)` triangles, and `G - N[v]` is triangle-free for every vertex `v`. -/
theorem bookSize_eq_edgeSpectral_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) (hdeg : ∀ v, 0 < G.degree v)
    (hρ : (#G.edgeFinset : ℝ) < G.adjSpectralRadius ^ 2) :
    (G.bookSize : ℝ) = G.adjSpectralRadius - 2 * (#G.edgeFinset : ℝ) / (3 * G.adjSpectralRadius) ↔
      G.Connected ∧ G.CliqueFree 4 ∧ (∀ u v, G.Adj u v → edgeTriangleCount G u v = G.bookSize) ∧
        ∀ v : V, (G.induce {w : V | w ≠ v ∧ ¬ G.Adj v w}).CliqueFree 3 := by
  have hρ_pos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos_of_edge hm
  have hnbip : ¬ G.IsCompleteBipartite := fun hcb ↦
    hρ.ne hcb.adjSpectralRadius_sq_eq_card_edgeFinset.symm
  constructor
  · intro heq
    obtain ⟨e₀, _⟩ := Finset.card_pos.mp hm
    have : Nonempty V := by induction e₀ using Sym2.ind with | _ u _ => exact ⟨u⟩
    have hconn : G.Connected := by
      obtain ⟨c, hc_conn, hc_ρ, hc_m, hc_bk, _⟩ := exists_connectedComponent_adjSpectralRadius_eq G
      have hc_lt_sq : (#(G.induce c.supp).edgeFinset : ℝ) <
          (G.induce c.supp).adjSpectralRadius ^ 2 :=
        (Nat.cast_le.mpr hc_m).trans_lt (hc_ρ.symm ▸ hρ)
      have hc_nbip : ¬ (G.induce c.supp).IsCompleteBipartite := fun hcb ↦
        hc_lt_sq.ne hcb.adjSpectralRadius_sq_eq_card_edgeFinset.symm
      have hc_m_pos := one_le_edgeFinset_of_adjSpectralRadius_pos (hc_ρ.symm ▸ hρ_pos)
      have hbound := bookSize_ge_edgeSpectral_connected hc_conn hc_m_pos hc_lt_sq.le hc_nbip
      rw [hc_ρ] at hbound
      have hbk_le : ((G.induce c.supp).bookSize : ℝ) ≤ (G.bookSize : ℝ) := Nat.cast_le.mpr hc_bk
      have hm_eq_real : (#(G.induce c.supp).edgeFinset : ℝ) = (#G.edgeFinset : ℝ) := by
        have hdiv_le : 2 * (#(G.induce c.supp).edgeFinset : ℝ) / (3 * G.adjSpectralRadius) ≤
            2 * (#G.edgeFinset : ℝ) / (3 * G.adjSpectralRadius) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc_m) (by norm_num)) (by positivity)
        have hdiv_eq : 2 * (#(G.induce c.supp).edgeFinset : ℝ) / (3 * G.adjSpectralRadius) =
            2 * (#G.edgeFinset : ℝ) / (3 * G.adjSpectralRadius) := by linarith
        have h3ρ_ne : (3 * G.adjSpectralRadius : ℝ) ≠ 0 := by positivity
        linarith [(div_left_inj₀ h3ρ_ne).mp hdiv_eq]
      exact connected_of_card_edgeFinset_component_eq_of_degree_pos hc_conn hm
        (Nat.cast_injective hm_eq_real) hdeg
    obtain ⟨x, hx_pos, hx_sum, hx_eig⟩ := Connected.exists_pos_l1Unit_eigenvector hconn
    have hx_nn : ∀ v, 0 ≤ x v := fun v ↦ (hx_pos v).le
    have hT_pos :=
      weightedTriangles_pos_of_card_edgeFinset_le_sq hm hρ.le hnbip hx_pos hx_sum hx_eig
    have hβ_pos : (0 : ℝ) < (G.bookSize : ℝ) := by
      exact_mod_cast one_le_bookSize_of_not_cliqueFree_three
        (not_cliqueFree_three_of_weightedTriangles_pos hT_pos)
    have hBN := spectral_bollobas_nikiforov G hx_nn hx_sum hx_eig
    have h3β_pos : 0 < 3 * (G.bookSize : ℝ) - G.adjSpectralRadius := by
      have hβδ_pos := mul_pos hβ_pos (sub_pos.mpr hρ)
      by_contra! hle0; linarith [mul_nonpos_of_nonpos_of_nonneg hle0 hT_pos.le]
    have hT_up := weightedTriangles_le_half_bookSize_mul_adjSpectralRadius G hx_nn hx_sum hx_eig
    have h2δ_eq : 2 * (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ)) =
        G.adjSpectralRadius * (3 * (G.bookSize : ℝ) - G.adjSpectralRadius) := by
      have hmul := congrArg (· * (3 * G.adjSpectralRadius)) heq
      have h3ρ_ne : (3 * G.adjSpectralRadius : ℝ) ≠ 0 := by positivity
      linarith [div_mul_cancel₀ (2 * (#G.edgeFinset : ℝ)) h3ρ_ne]
    have hend_eq : (G.bookSize : ℝ) * (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ)) =
        (3 * (G.bookSize : ℝ) - G.adjSpectralRadius) *
          ((G.bookSize : ℝ) * G.adjSpectralRadius / 2) := by nlinarith
    have hT_eq : weightedTriangles G x = (G.bookSize : ℝ) * G.adjSpectralRadius / 2 :=
      mul_left_cancel₀ h3β_pos.ne' (by linarith [mul_le_mul_of_nonneg_left hT_up h3β_pos.le])
    have hTS := weightedTriangles_sub_weightedOutsideEdges G hx_sum hx_eig
    have hrho_eq : G.adjSpectralRadius * weightedTriangles G x =
        (G.bookSize : ℝ) * (2 * weightedTriangles G x + weightedOutsideEdges G x) := by
      have hBN_eq : (G.bookSize : ℝ) * (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ)) =
          (3 * (G.bookSize : ℝ) - G.adjSpectralRadius) * weightedTriangles G x := by
        rw [hT_eq, ← hend_eq]
      linear_combination hBN_eq + (G.bookSize : ℝ) * hTS
    have hedge_eq := (weightedTriangles_eq_half_bookSize_mul_adjSpectralRadius_iff
      G hx_pos hx_sum hx_eig).mp hT_eq
    have hlocal_eq := (adjSpectralRadius_mul_weightedTriangles_eq_iff G hx_pos hx_eig).mp hrho_eq
    obtain ⟨hcf4, hcf3_out⟩ := (local_charging_pointwise_iff_cliqueFree G).mp
      fun v ↦ (hlocal_eq v).1
    exact ⟨hconn, hcf4, hedge_eq, hcf3_out⟩
  · rintro ⟨hconn, hcf4, hedge_eq, hcf3_out⟩
    obtain ⟨x, hx_pos, hx_sum, hx_eig⟩ := Connected.exists_pos_l1Unit_eigenvector hconn
    have hT_pos :=
      weightedTriangles_pos_of_card_edgeFinset_le_sq hm hρ.le hnbip hx_pos hx_sum hx_eig
    have hβ_pos : (0 : ℝ) < (G.bookSize : ℝ) := by
      exact_mod_cast one_le_bookSize_of_not_cliqueFree_three
        (not_cliqueFree_three_of_weightedTriangles_pos hT_pos)
    have hT_eq := (weightedTriangles_eq_half_bookSize_mul_adjSpectralRadius_iff
      G hx_pos hx_sum hx_eig).mpr hedge_eq
    have hpt := (local_charging_pointwise_iff_cliqueFree G).mpr ⟨hcf4, hcf3_out⟩
    have hrho_eq := (adjSpectralRadius_mul_weightedTriangles_eq_iff G hx_pos hx_eig).mpr fun v ↦
      ⟨hpt v, fun a _ b _ hab ↦ hedge_eq a b hab, fun a b _ _ _ _ hab ↦ hedge_eq a b hab⟩
    have hTS := weightedTriangles_sub_weightedOutsideEdges G hx_sum hx_eig
    have hBN_eq : (3 * (G.bookSize : ℝ) - G.adjSpectralRadius) * weightedTriangles G x =
        (G.bookSize : ℝ) * (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ)) := by
      linear_combination -hrho_eq + (G.bookSize : ℝ) * hTS
    rw [hT_eq] at hBN_eq
    have h2δ_eq : 2 * (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ)) =
        G.adjSpectralRadius * (3 * (G.bookSize : ℝ) - G.adjSpectralRadius) := by nlinarith
    have h3ρ_ne : (3 * G.adjSpectralRadius : ℝ) ≠ 0 := by positivity
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff h3ρ_ne]
    linarith

/-- **Edge-spectral equality characterization** (isolated-vertex-insensitive form): for any
finite simple graph `G` with `m ≥ 1` edges and `m < λ(G)^2`, equality
`bk(G) = λ(G) - 2m / (3λ(G))` holds if and only if the positive-degree induced subgraph
`H = G.induce {v | 0 < G.degree v}` is connected, `K₄`-free, has every edge in `bk(H)` triangles,
and satisfies `(H - N_H[v]).CliqueFree 3` for every `v`. -/
theorem bookSize_eq_edgeSpectral_iff_posDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset)
    (hρ : (#G.edgeFinset : ℝ) < G.adjSpectralRadius ^ 2) :
    let H := G.induce {v : V | 0 < G.degree v}
    (G.bookSize : ℝ) = G.adjSpectralRadius - 2 * (#G.edgeFinset : ℝ) / (3 * G.adjSpectralRadius) ↔
      H.Connected ∧ H.CliqueFree 4 ∧ (∀ u v, H.Adj u v → edgeTriangleCount H u v = H.bookSize) ∧
        ∀ v, (H.induce {w | w ≠ v ∧ ¬ H.Adj v w}).CliqueFree 3 := by
  intro H
  have hmH : 1 ≤ #H.edgeFinset := by rwa [card_edgeFinset_induce_posDegree_eq]
  have hρH : (#H.edgeFinset : ℝ) < H.adjSpectralRadius ^ 2 := by
    rwa [card_edgeFinset_induce_posDegree_eq, adjSpectralRadius_induce_posDegree_eq]
  rw [← bookSize_induce_posDegree_eq G, ← adjSpectralRadius_induce_posDegree_eq G,
    ← card_edgeFinset_induce_posDegree_eq G]
  exact bookSize_eq_edgeSpectral_iff H hmH (degree_induce_posDegree_pos G) hρH

end EdgeSpectral

/-! ### 3. Dense Edge-Spectral Book Bound (`thm:two-lambda`) -/

section TwoLambda

/-- A simple graph `G` is **regular complete multipartite** if it is both regular and complete
multipartite. -/
def IsRegularCompleteMultipartite {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : Prop :=
  G.IsRegular ∧ G.IsCompleteMultipartite

/-- Definitional unfolding of `IsRegularCompleteMultipartite`. -/
theorem isRegularCompleteMultipartite_def {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    IsRegularCompleteMultipartite G ↔ G.IsRegular ∧ G.IsCompleteMultipartite :=
  Iff.rfl

/-- Simp unfolding of `IsRegularCompleteMultipartite`. -/
@[simp, grind =]
theorem isRegularCompleteMultipartite_iff {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    IsRegularCompleteMultipartite G ↔ G.IsRegular ∧ G.IsCompleteMultipartite :=
  Iff.rfl

/-- Graph isomorphisms preserve `IsRegularCompleteMultipartite`. -/
theorem Iso.isRegularCompleteMultipartite_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    IsRegularCompleteMultipartite G ↔ IsRegularCompleteMultipartite H :=
  ⟨fun ⟨hr, hm⟩ ↦ ⟨e.isRegular_iff.mp hr, e.isCompleteMultipartite_iff.mp hm⟩,
    fun ⟨hr, hm⟩ ↦ ⟨e.isRegular_iff.mpr hr, e.isCompleteMultipartite_iff.mpr hm⟩⟩

/-- On a finite simple graph with `1 ≤ #G.edgeFinset`, `IsRegularCompleteMultipartite G` holds if
and only if `G` is isomorphic to `completeEquipartiteGraph r t` for some `2 ≤ r` and `1 ≤ t`
(equivalently, `r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r)`). -/
theorem isRegularCompleteMultipartite_iff_exists_iso_completeEquipartiteGraph {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) :
    IsRegularCompleteMultipartite G ↔
      ∃ r t : ℕ, 2 ≤ r ∧ 1 ≤ t ∧ Nonempty (G ≃g completeEquipartiteGraph r t) := by
  obtain ⟨e₀, _⟩ := Finset.card_pos.mp hm
  have : Nonempty V := by induction e₀ using Sym2.ind with | _ u _ => exact ⟨u⟩
  constructor
  · rintro ⟨hreg, hcm⟩
    obtain ⟨r, p, hp, ⟨e⟩⟩ :=
      (isCompleteMultipartite_iff_exists_iso_completeMultipartiteGraphFin G).mp hcm
    have hr2 : 2 ≤ r := by
      obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hm
      induction e₁ using Sym2.ind with
      | _ u v =>
        have hne : (e u).1 ≠ (e v).1 := e.map_rel_iff.mpr (mem_edgeFinset.mp he₁)
        have hu_lt := (e u).1.isLt
        by_contra hlt; exact hne (Fin.ext (by omega))
    have h1 := (dvd_card_and_iso_turanGraph_iff_isRegular_and_completeMultipartite G
      (by omega : 1 ≤ r)).mpr ⟨hreg, p, hp, ⟨e⟩⟩
    obtain ⟨t, ht, hiso⟩ :=
      (dvd_card_and_iso_turanGraph_iff_iso_completeEquipartiteGraph G r).mp h1
    exact ⟨r, t, hr2, ht, hiso⟩
  · rintro ⟨r, t, _, ht, ⟨e⟩⟩
    refine ⟨e.isRegular_iff.mpr (isRegularOfDegree_completeEquipartiteGraph r t).isRegular, ?_⟩
    exact (isCompleteMultipartite_iff_exists_iso_completeMultipartiteGraphFin G).mpr
      ⟨r, fun _ ↦ t, fun _ ↦ ht, ⟨e.trans completeEquipartiteGraph.completeMultipartiteGraph⟩⟩

private lemma bookSize_completeEquipartiteGraph {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) :
    (completeEquipartiteGraph r t).bookSize = (r - 2) * t := by
  let H := completeEquipartiteGraph r t
  have hcodeg : ∀ x y : Fin r × Fin t, H.Adj x y →
      #(H.neighborFinset x ∩ H.neighborFinset y) = (r - 2) * t := fun x y hxy ↦ by
    have hij : x.1 ≠ y.1 := hxy
    have hinter : H.neighborFinset x ∩ H.neighborFinset y =
        ((Finset.univ.erase x.1).erase y.1) ×ˢ (Finset.univ : Finset (Fin t)) := by
      ext z; simp only [H, mem_inter, mem_neighborFinset, completeEquipartiteGraph_adj,
        mem_product, mem_erase, mem_univ, and_true, ne_comm]; tauto
    rw [hinter, Finset.card_product, Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ y.1⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x.1), Finset.card_univ, Fintype.card_fin,
      Finset.card_univ, Fintype.card_fin]
    congr 1
  refine le_antisymm
    (bookSize_def H ▸ Finset.sup_le fun p hp ↦ (hcodeg p.1 p.2 (mem_filter.mp hp).2).le) ?_
  let u : Fin r × Fin t := (⟨0, by omega⟩, ⟨0, ht⟩)
  let v : Fin r × Fin t := (⟨1, by omega⟩, ⟨0, ht⟩)
  have huv : H.Adj u v := by simp [H, u, v]
  exact (hcodeg u v huv).symm.trans_le (card_inter_neighborFinset_le_bookSize huv)

private lemma bookSize_ge_two_lambda_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hm : 1 ≤ #G.edgeFinset) :
    2 * G.adjSpectralRadius - 2 * (#G.edgeFinset : ℝ) / G.adjSpectralRadius ≤
      (G.bookSize : ℝ) := by
  obtain ⟨x, hx_pos, hx_sum, hx_eig⟩ := Connected.exists_pos_l1Unit_eigenvector hconn
  have hx_nn : ∀ v, 0 ≤ x v := fun v ↦ (hx_pos v).le
  have hρ_pos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos_of_edge hm
  have hTS := weightedTriangles_sub_weightedOutsideEdges G hx_sum hx_eig
  have hS_nn := weightedOutsideEdges_nonneg G hx_nn
  have hT_up := weightedTriangles_le_half_bookSize_mul_adjSpectralRadius G hx_nn hx_sum hx_eig
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hρ_pos]
  nlinarith

/-- **Dense edge-spectral book bound**: every finite simple graph `G` with `m ≥ 1` edges satisfies
`bk(G) ≥ 2 * λ(G) - 2m / λ(G)`. -/
theorem bookSize_ge_two_lambda {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) :
    2 * G.adjSpectralRadius - 2 * (#G.edgeFinset : ℝ) / G.adjSpectralRadius ≤
      (G.bookSize : ℝ) := by
  obtain ⟨e₀, _⟩ := Finset.card_pos.mp hm
  have : Nonempty V := by induction e₀ using Sym2.ind with | _ u _ => exact ⟨u⟩
  obtain ⟨c, hc_conn, hc_ρ, hc_m, hc_bk, _⟩ := exists_connectedComponent_adjSpectralRadius_eq G
  have hρ_pos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos_of_edge hm
  have hc_m_pos := one_le_edgeFinset_of_adjSpectralRadius_pos (hc_ρ.symm ▸ hρ_pos)
  have hbound := bookSize_ge_two_lambda_connected hc_conn hc_m_pos
  rw [hc_ρ] at hbound
  have hdiv_le : 2 * (#(G.induce c.supp).edgeFinset : ℝ) / G.adjSpectralRadius ≤
      2 * (#G.edgeFinset : ℝ) / G.adjSpectralRadius :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc_m) (by norm_num)) hρ_pos.le
  linarith [show ((G.induce c.supp).bookSize : ℝ) ≤ (G.bookSize : ℝ) from Nat.cast_le.mpr hc_bk]

private lemma isCompleteBipartite_or_regularMultipartite_of_equal_codeg {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset)
    (hcm : G.IsCompleteMultipartite)
    (hedge_eq : ∀ u v : V, G.Adj u v → edgeTriangleCount G u v = G.bookSize) :
    G.IsCompleteBipartite ∨ IsRegularCompleteMultipartite G := by
  obtain ⟨r, p, hp, ⟨e⟩⟩ :=
    (isCompleteMultipartite_iff_exists_iso_completeMultipartiteGraphFin G).mp hcm
  have hr2 : 2 ≤ r := by
    obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hm
    induction e₁ using Sym2.ind with | _ u v =>
      have hne : (e u).1 ≠ (e v).1 := e.map_rel_iff.mpr (mem_edgeFinset.mp he₁)
      have hu_lt := (e u).1.isLt
      by_contra hlt; exact hne (Fin.ext (by omega))
  rcases eq_or_lt_of_le hr2 with rfl | hr3
  · left
    let A : Set V := {v : V | (e v).1 = 0}; let B : Set V := {v : V | (e v).1 = 1}
    refine ⟨A, B, ⟨e.symm ⟨0, ⟨0, hp 0⟩⟩, by simp [A]⟩, ⟨e.symm ⟨1, ⟨0, hp 1⟩⟩, by simp [B]⟩,
      Set.disjoint_left.mpr (fun v hvA hvB ↦ by simp [A, B] at hvA hvB; omega),
      Set.ext (fun v ↦ by
        simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_ofPred_eq]
        have hlt := (e v).1.isLt
        rcases (by omega : (e v).1.1 = 0 ∨ (e v).1.1 = 1) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)),
      fun u v ↦ ?_⟩
    rw [← e.map_rel_iff, completeMultipartiteGraphFin_adj]
    have hu := (e u).1.isLt; have hv := (e v).1.isLt
    simp only [A, B, Set.mem_ofPred_eq, Fin.ext_iff]; omega
  · right
    refine ⟨?_, hcm⟩
    let H := completeMultipartiteGraphFin p
    have hcodegH : ∀ (i j : Fin r), i ≠ j →
        (∑ k : Fin r, p k) - p i - p j = G.bookSize := fun i j hij ↦ by
      let xi : Σ k : Fin r, Fin (p k) := ⟨i, ⟨0, hp i⟩⟩
      let xj : Σ k : Fin r, Fin (p k) := ⟨j, ⟨0, hp j⟩⟩
      have hadjG : G.Adj (e.symm xi) (e.symm xj) := e.symm.map_rel_iff.mpr hij
      have hcntG := hedge_eq (e.symm xi) (e.symm xj) hadjG
      have hiso_cnt : edgeTriangleCount G (e.symm xi) (e.symm xj) =
          #(H.neighborFinset xi ∩ H.neighborFinset xj) := by
        rw [edgeTriangleCount_def]
        refine Finset.card_nbij e
          (fun z hz ↦ by
            obtain ⟨hz1, hz2⟩ := mem_inter.mp (mem_coe.mp hz)
            rw [mem_neighborFinset] at hz1 hz2
            exact mem_coe.mpr (mem_inter.mpr
              ⟨(mem_neighborFinset _ _ _).mpr
                (by rw [← e.apply_symm_apply xi]; exact e.map_rel_iff.mpr hz1),
               (mem_neighborFinset _ _ _).mpr
                (by rw [← e.apply_symm_apply xj]; exact e.map_rel_iff.mpr hz2)⟩))
          (fun _ _ _ _ h ↦ e.injective h)
          (fun z hz ↦ by
            obtain ⟨hz1, hz2⟩ := mem_inter.mp (mem_coe.mp hz)
            rw [mem_neighborFinset] at hz1 hz2
            exact ⟨e.symm z, mem_coe.mpr (mem_inter.mpr
              ⟨(mem_neighborFinset _ _ _).mpr (e.symm.map_rel_iff.mpr hz1),
                (mem_neighborFinset _ _ _).mpr (e.symm.map_rel_iff.mpr hz2)⟩),
              e.apply_symm_apply z⟩)
      have hH_inter : H.neighborFinset xi ∩ H.neighborFinset xj =
          ((Finset.univ.erase i).erase j).sigma (fun _ ↦ Finset.univ) := by
        ext z; simp only [H, neighborFinset_completeMultipartiteGraphFin, mem_inter, mem_sigma,
          mem_erase, mem_univ, and_true, xi, xj]; tauto
      rw [← hcntG, hiso_cnt, hH_inter, Finset.card_sigma]
      simp only [Finset.card_univ, Fintype.card_fin]
      have hs1 := Finset.sum_erase_add (Finset.univ : Finset (Fin r)) p (Finset.mem_univ i)
      have hs2 := Finset.sum_erase_add (Finset.univ.erase i) p
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
      omega
    have hp_const : ∀ i j : Fin r, p i = p j := fun i j ↦ by
      by_cases hij : i = j; · rw [hij]
      let k : Fin r :=
        if i.1 ≠ 0 ∧ j.1 ≠ 0 then ⟨0, by omega⟩
        else if i.1 ≠ 1 ∧ j.1 ≠ 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
      have hki : k ≠ i := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only [k] at hv
        split_ifs at hv <;> dsimp only at hv <;> omega
      have hkj : k ≠ j := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only [k] at hv
        split_ifs at hv <;> dsimp only at hv <;> omega
      have he1 := hcodegH k i hki; have he2 := hcodegH k j hkj
      have hle1 : p k + p i ≤ ∑ m : Fin r, p m := by
        have := Finset.sum_erase_add (Finset.univ : Finset (Fin r)) p (Finset.mem_univ k)
        have := Finset.sum_erase_add (Finset.univ.erase k) p
          (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩); omega
      have hle2 : p k + p j ≤ ∑ m : Fin r, p m := by
        have := Finset.sum_erase_add (Finset.univ : Finset (Fin r)) p (Finset.mem_univ k)
        have := Finset.sum_erase_add (Finset.univ.erase k) p
          (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩); omega
      omega
    exact e.isRegular_iff.mpr ⟨(∑ k : Fin r, p k) - p ⟨0, by omega⟩, fun x ↦ by
      rw [degree_completeMultipartiteGraphFin, hp_const x.1 ⟨0, by omega⟩]⟩

/-- **Dense edge-spectral equality characterization**: for a finite simple graph `G` with
`m ≥ 1` edges and no isolated vertices (`∀ v, 0 < G.degree v`), equality
`bk(G) = 2 * λ(G) - 2m / λ(G)` holds if and only if `G` is complete bipartite or regular complete
multipartite. -/
theorem bookSize_eq_two_lambda_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) (hdeg : ∀ v, 0 < G.degree v) :
    (G.bookSize : ℝ) = 2 * G.adjSpectralRadius - 2 * (#G.edgeFinset : ℝ) / G.adjSpectralRadius ↔
      G.IsCompleteBipartite ∨ IsRegularCompleteMultipartite G := by
  have hρ_pos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos_of_edge hm
  constructor
  · intro heq
    obtain ⟨e₀, _⟩ := Finset.card_pos.mp hm
    have : Nonempty V := by induction e₀ using Sym2.ind with | _ u _ => exact ⟨u⟩
    have hconn : G.Connected := by
      obtain ⟨c, hc_conn, hc_ρ, hc_m, hc_bk, _⟩ := exists_connectedComponent_adjSpectralRadius_eq G
      have hc_m_pos := one_le_edgeFinset_of_adjSpectralRadius_pos (hc_ρ.symm ▸ hρ_pos)
      have hbound := bookSize_ge_two_lambda_connected hc_conn hc_m_pos
      rw [hc_ρ] at hbound
      have hbk_le : ((G.induce c.supp).bookSize : ℝ) ≤ (G.bookSize : ℝ) := Nat.cast_le.mpr hc_bk
      have hm_eq_real : (#(G.induce c.supp).edgeFinset : ℝ) = (#G.edgeFinset : ℝ) := by
        have hdiv_le : 2 * (#(G.induce c.supp).edgeFinset : ℝ) / G.adjSpectralRadius ≤
            2 * (#G.edgeFinset : ℝ) / G.adjSpectralRadius :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc_m) (by norm_num)) hρ_pos.le
        have hdiv_eq : 2 * (#(G.induce c.supp).edgeFinset : ℝ) / G.adjSpectralRadius =
            2 * (#G.edgeFinset : ℝ) / G.adjSpectralRadius := by linarith
        linarith [(div_left_inj₀ hρ_pos.ne').mp hdiv_eq]
      exact connected_of_card_edgeFinset_component_eq_of_degree_pos hc_conn hm
        (Nat.cast_injective hm_eq_real) hdeg
    obtain ⟨x, hx_pos, hx_sum, hx_eig⟩ := Connected.exists_pos_l1Unit_eigenvector hconn
    have hx_nn : ∀ v, 0 ≤ x v := fun v ↦ (hx_pos v).le
    have hTS := weightedTriangles_sub_weightedOutsideEdges G hx_sum hx_eig
    have hS_nn := weightedOutsideEdges_nonneg G hx_nn
    have hT_up := weightedTriangles_le_half_bookSize_mul_adjSpectralRadius G hx_nn hx_sum hx_eig
    have hδ_eq : G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ) =
        (G.bookSize : ℝ) * G.adjSpectralRadius / 2 := by
      have hmul := congrArg (· * G.adjSpectralRadius) heq
      nlinarith [div_mul_cancel₀ (2 * (#G.edgeFinset : ℝ)) hρ_pos.ne']
    have hcm := completeMultipartite_of_outsideEdges_eq_zero hx_pos (by linarith)
    have hedge_eq := (weightedTriangles_eq_half_bookSize_mul_adjSpectralRadius_iff
      G hx_pos hx_sum hx_eig).mp (by linarith)
    exact isCompleteBipartite_or_regularMultipartite_of_equal_codeg hm hcm hedge_eq
  · rintro (hcb | hrcm)
    · have hbk0 : G.bookSize = 0 := by
        rw [bookSize_def]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun p hp ↦ ?_)
        have hemp : G.neighborFinset p.1 ∩ G.neighborFinset p.2 = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
            obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
            rw [mem_neighborFinset] at hw1 hw2
            exact hcb.cliqueFree_three {p.1, p.2, w}
              (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hp).2, hw1, hw2⟩)
        rw [hemp, Finset.card_empty]
      rw [hbk0, Nat.cast_zero, eq_comm, sub_eq_zero, eq_div_iff hρ_pos.ne',
        ← hcb.adjSpectralRadius_sq_eq_card_edgeFinset]; ring
    · obtain ⟨r, t, hr, ht, ⟨e⟩⟩ :=
        (isRegularCompleteMultipartite_iff_exists_iso_completeEquipartiteGraph hm).mp hrcm
      have : Nonempty V := ⟨e.symm (⟨0, by omega⟩, ⟨0, ht⟩)⟩
      have hdvd_iso :=
        (dvd_card_and_iso_turanGraph_iff_iso_completeEquipartiteGraph G r).mpr ⟨t, ht, ⟨e⟩⟩
      have hcard : Fintype.card V = r * t := by simpa using e.card_eq
      have hbk := (e.bookSize_eq).trans (bookSize_completeEquipartiteGraph hr ht)
      have hρ_eq := adjSpectralRadius_eq_of_dvd_card_of_iso_turanGraph (by omega)
        hdvd_iso.1 hdvd_iso.2
      have h2m_eq := two_mul_card_edgeFinset_eq_of_dvd_card_of_iso_turanGraph (by omega)
        hdvd_iso.1 hdvd_iso.2
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      rw [hbk, Nat.cast_mul, Nat.cast_sub hr, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq',
        div_eq_iff hρ_pos.ne', h2m_eq, hρ_eq, hcard, Nat.cast_mul]
      field_simp [hr_pos.ne']; ring

/-- **Dense edge-spectral equality characterization** (isolated-vertex-insensitive form): for any
finite simple graph `G` with `m ≥ 1` edges, equality `bk(G) = 2 * λ(G) - 2m / λ(G)` holds if and
only if the positive-degree induced subgraph `G.induce {v | 0 < G.degree v}` is complete bipartite
or regular complete multipartite. -/
theorem bookSize_eq_two_lambda_iff_posDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) :
    let H := G.induce {v : V | 0 < G.degree v}
    (G.bookSize : ℝ) = 2 * G.adjSpectralRadius - 2 * (#G.edgeFinset : ℝ) / G.adjSpectralRadius ↔
      H.IsCompleteBipartite ∨ IsRegularCompleteMultipartite H := by
  intro H
  have hmH : 1 ≤ #H.edgeFinset := by rwa [card_edgeFinset_induce_posDegree_eq]
  rw [← bookSize_induce_posDegree_eq G, ← adjSpectralRadius_induce_posDegree_eq G,
    ← card_edgeFinset_induce_posDegree_eq G]
  exact bookSize_eq_two_lambda_iff H hmH (degree_induce_posDegree_pos G)

end TwoLambda

/-! ### 4. Refined Bollobás–Nikiforov Spectral Triangle Bound (`thm:BN-refined`) -/

section RefinedBollobasNikiforov

private lemma eig_entry_le_inv_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_sum : ∑ v : V, x v = 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (v : V) :
    (G.adjSpectralRadius + 1) * x v ≤ 1 := by
  classical
  have hrow : G.adjSpectralRadius * x v = ∑ u ∈ G.neighborFinset v, x u := by
    simpa [adjMatrix_mulVec_apply] using (congrFun hx_eig v).symm
  have hnot_mem : v ∉ G.neighborFinset v := fun hv ↦ G.loopless.irrefl v
    ((G.mem_neighborFinset v v).mp hv)
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun u hu ↦
    Finset.mem_erase.mpr ⟨fun huv ↦ hnot_mem (huv ▸ hu), Finset.mem_univ u⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hx_nn u
  linarith [(Finset.sum_erase_add Finset.univ x (Finset.mem_univ v)).trans hx_sum]

private lemma weightedTriangles_le_three_div_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ}
    (hxu : ∀ v : V, x v ≤ 1 / (G.adjSpectralRadius + 1)) :
    weightedTriangles G x ≤
      3 * (1 / (G.adjSpectralRadius + 1)) * (#(G.cliqueFinset 3) : ℝ) := by
  rw [weightedTriangles_eq_sum_cliqueFinset_three]
  calc ∑ K ∈ G.cliqueFinset 3, ∑ v ∈ K, x v
      ≤ ∑ _K ∈ G.cliqueFinset 3, (3 * (1 / (G.adjSpectralRadius + 1))) :=
        Finset.sum_le_sum fun K hK ↦
          (Finset.sum_le_sum fun v _ ↦ hxu v).trans_eq (by
            rw [Finset.sum_const, (mem_cliqueFinset_iff.mp hK).card_eq, nsmul_eq_mul,
              Nat.cast_ofNat])
    _ = 3 * (1 / (G.adjSpectralRadius + 1)) * (#(G.cliqueFinset 3) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma three_mul_triangles_ge_refined_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (1 / 3 : ℝ) * (G.adjSpectralRadius + 1) * (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ)) ≤
      (#(G.cliqueFinset 3) : ℝ) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨x, hx_pos, hx_sum, hx_eig⟩ := Connected.exists_pos_l1Unit_eigenvector hconn
  have hx_nn : ∀ v, 0 ≤ x v := fun v ↦ (hx_pos v).le
  have h1_pos : 0 < G.adjSpectralRadius + 1 := by linarith [G.adjSpectralRadius_nonneg]
  have hTS := weightedTriangles_sub_weightedOutsideEdges G hx_sum hx_eig
  have hS_nn := weightedOutsideEdges_nonneg G hx_nn
  have hT_ge : G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ) ≤ weightedTriangles G x := by linarith
  have hxu : ∀ v : V, x v ≤ 1 / (G.adjSpectralRadius + 1) := fun v ↦
    (le_div_iff₀ h1_pos).mpr (by linarith [eig_entry_le_inv_add_one hx_nn hx_sum hx_eig v])
  have hmul := mul_le_mul_of_nonneg_left
    (hT_ge.trans (weightedTriangles_le_three_div_add_one hxu)) h1_pos.le
  have hsimp : (G.adjSpectralRadius + 1) *
      (3 * (1 / (G.adjSpectralRadius + 1)) * (#(G.cliqueFinset 3) : ℝ)) =
      3 * (#(G.cliqueFinset 3) : ℝ) := by field_simp [h1_pos.ne']
  rw [hsimp] at hmul; linarith

/-- **Refined Bollobás–Nikiforov spectral triangle bound**: every finite simple graph `G` with
`m ≥ 1` edges satisfies `t(G) ≥ (1 / 3) * (λ(G) + 1) * (λ(G)^2 - m)`. -/
theorem three_mul_card_cliqueFinset_three_ge_refined {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) :
    (1 / 3 : ℝ) * (G.adjSpectralRadius + 1) * (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ)) ≤
      (#(G.cliqueFinset 3) : ℝ) := by
  obtain ⟨e₀, _⟩ := Finset.card_pos.mp hm
  have : Nonempty V := by induction e₀ using Sym2.ind with | _ u _ => exact ⟨u⟩
  obtain ⟨c, hc_conn, hc_ρ, hc_m, _, hc_t⟩ := exists_connectedComponent_adjSpectralRadius_eq G
  have hρ_nn : 0 ≤ G.adjSpectralRadius := G.adjSpectralRadius_nonneg
  have hbound := three_mul_triangles_ge_refined_connected hc_conn
  rw [hc_ρ] at hbound
  have h1 : (1 / 3 : ℝ) * (G.adjSpectralRadius + 1) *
      (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ)) ≤
      (1 / 3 : ℝ) * (G.adjSpectralRadius + 1) *
      (G.adjSpectralRadius ^ 2 - (#(G.induce c.supp).edgeFinset : ℝ)) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr hc_m) _) (by positivity)
  linarith [show (#((G.induce c.supp).cliqueFinset 3) : ℝ) ≤ (#(G.cliqueFinset 3) : ℝ) from
    Nat.cast_le.mpr hc_t]

private lemma eq_top_of_refined_eq_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (ht_pos : 0 < #(G.cliqueFinset 3))
    (heq : (#(G.cliqueFinset 3) : ℝ) =
      (1 / 3 : ℝ) * (G.adjSpectralRadius + 1) * (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ))) :
    G = ⊤ := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨x, hx_pos, hx_sum, hx_eig⟩ := Connected.exists_pos_l1Unit_eigenvector hconn
  have hx_nn : ∀ v, 0 ≤ x v := fun v ↦ (hx_pos v).le
  have h1_pos : 0 < G.adjSpectralRadius + 1 := by linarith [G.adjSpectralRadius_nonneg]
  have hTS := weightedTriangles_sub_weightedOutsideEdges G hx_sum hx_eig
  have hS_nn := weightedOutsideEdges_nonneg G hx_nn
  have hxu : ∀ v : V, x v ≤ 1 / (G.adjSpectralRadius + 1) := fun v ↦
    (le_div_iff₀ h1_pos).mpr (by linarith [eig_entry_le_inv_add_one hx_nn hx_sum hx_eig v])
  have hT_le := weightedTriangles_le_three_div_add_one hxu
  have hrhs_eq : 3 * (1 / (G.adjSpectralRadius + 1)) * (#(G.cliqueFinset 3) : ℝ) =
      G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ) := by rw [heq]; field_simp [h1_pos.ne']
  have hcm := completeMultipartite_of_outsideEdges_eq_zero hx_pos (by linarith)
  have hT_eq : weightedTriangles G x =
      3 * (1 / (G.adjSpectralRadius + 1)) * (#(G.cliqueFinset 3) : ℝ) := by linarith
  obtain ⟨K₀, hK₀⟩ := Finset.card_pos.mp ht_pos
  have hx_K_eq : ∀ K ∈ G.cliqueFinset 3, ∀ v ∈ K, x v = 1 / (G.adjSpectralRadius + 1) := by
    intro K hK v hv
    have hsum_eq : ∑ K' ∈ G.cliqueFinset 3, ∑ w ∈ K', x w =
        ∑ K' ∈ G.cliqueFinset 3, ∑ _w ∈ K', (1 / (G.adjSpectralRadius + 1)) := by
      rw [← weightedTriangles_eq_sum_cliqueFinset_three, hT_eq]
      have hcongr : ∑ K' ∈ G.cliqueFinset 3, ∑ _w ∈ K', (1 / (G.adjSpectralRadius + 1)) =
          ∑ _K' ∈ G.cliqueFinset 3, (3 * (1 / (G.adjSpectralRadius + 1))) :=
        Finset.sum_congr rfl fun K' hK' ↦ by
          rw [Finset.sum_const, (mem_cliqueFinset_iff.mp hK').card_eq, nsmul_eq_mul,
            Nat.cast_ofNat]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hK_sum := (Finset.sum_eq_sum_iff_of_le (fun K' _ ↦
      Finset.sum_le_sum fun w _ ↦ hxu w)).mp hsum_eq K hK
    exact (Finset.sum_eq_sum_iff_of_le (fun w _ ↦ hxu w)).mp hK_sum v hv
  have hall_in_tri : ∀ z : V, ∃ K ∈ G.cliqueFinset 3, z ∈ K := by
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hK₀)
    intro z
    by_cases hza : G.Adj z a
    · by_cases hzb : G.Adj z b
      · exact ⟨{z, a, b}, mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hza, hzb, hab⟩),
          by simp⟩
      · have hzc : G.Adj z c := by
          by_contra hnzc; exact hcm.trans b z c (fun h ↦ hzb h.symm) hnzc hbc
        exact ⟨{z, a, c}, mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hza, hzc, hac⟩),
          by simp⟩
    · have hzb : G.Adj z b := by
        by_contra hnzb; exact hcm.trans a z b (fun h ↦ hza h.symm) hnzb hab
      have hzc : G.Adj z c := by
        by_contra hnzc; exact hcm.trans a z c (fun h ↦ hza h.symm) hnzc hac
      exact ⟨{z, b, c}, mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hzb, hzc, hbc⟩),
        by simp⟩
  have hx_all : ∀ z : V, x z = 1 / (G.adjSpectralRadius + 1) := fun z ↦
    let ⟨K, hK, hzK⟩ := hall_in_tri z; hx_K_eq K hK z hzK
  ext u v; simp only [top_adj]; refine ⟨G.ne_of_adj, fun huv ↦ ?_⟩
  by_contra hnot_adj
  have hrow : G.adjSpectralRadius * x u = ∑ w ∈ G.neighborFinset u, x w := by
    simpa [adjMatrix_mulVec_apply] using (congrFun hx_eig u).symm
  have hu_not : u ∉ G.neighborFinset u := fun h ↦ G.loopless.irrefl u
    ((G.mem_neighborFinset u u).mp h)
  have hv_not_nbr : v ∉ G.neighborFinset u := fun h ↦ hnot_adj ((G.mem_neighborFinset u v).mp h)
  have hsub : G.neighborFinset u ⊆ (Finset.univ.erase u).erase v := fun w hw ↦
    Finset.mem_erase.mpr ⟨fun hwv ↦ hv_not_nbr (hwv ▸ hw),
      Finset.mem_erase.mpr ⟨fun hwu ↦ hu_not (hwu ▸ hw), Finset.mem_univ w⟩⟩
  have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ ↦ hx_nn w
  have her1 := Finset.sum_erase_add (Finset.univ.erase u) x
    (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
  have her2 := Finset.sum_erase_add Finset.univ x (Finset.mem_univ u)
  have hm1 : (G.adjSpectralRadius + 1) * x u = 1 := by rw [hx_all u]; field_simp [h1_pos.ne']
  linarith [hx_pos v]

/-- **Equality characterization in the refined Bollobás–Nikiforov bound** under no isolated
vertices (`∀ v, 0 < G.degree v`): for `1 ≤ #G.edgeFinset`, equality
`t(G) = (1 / 3) * (λ(G) + 1) * (λ(G)^2 - m)` holds if and only if `G = ⊤` (`G` is a complete
graph) or `G.IsCompleteBipartite`. -/
theorem three_mul_card_cliqueFinset_three_eq_refined_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset)
    (hdeg : ∀ v, 0 < G.degree v) :
    (#(G.cliqueFinset 3) : ℝ) =
        (1 / 3 : ℝ) * (G.adjSpectralRadius + 1) *
          (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ)) ↔
      G = ⊤ ∨ G.IsCompleteBipartite := by
  obtain ⟨e₀, _⟩ := Finset.card_pos.mp hm
  have : Nonempty V := by induction e₀ using Sym2.ind with | _ u _ => exact ⟨u⟩
  have hρ_pos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos_of_edge hm
  constructor
  · intro heq
    obtain ⟨c, hc_conn, hc_ρ, hc_m, _, hc_t⟩ := exists_connectedComponent_adjSpectralRadius_eq G
    have hbound := three_mul_triangles_ge_refined_connected hc_conn
    rw [hc_ρ] at hbound
    have h1 : (1 / 3 : ℝ) * (G.adjSpectralRadius + 1) *
        (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ)) ≤
        (1 / 3 : ℝ) * (G.adjSpectralRadius + 1) *
        (G.adjSpectralRadius ^ 2 - (#(G.induce c.supp).edgeFinset : ℝ)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr hc_m) _) (by positivity)
    have ht_le : (#((G.induce c.supp).cliqueFinset 3) : ℝ) ≤ (#(G.cliqueFinset 3) : ℝ) :=
      Nat.cast_le.mpr hc_t
    have hm_eq_real : (#(G.induce c.supp).edgeFinset : ℝ) = (#G.edgeFinset : ℝ) := by
      have hc_pos : (0 : ℝ) < (1 / 3 : ℝ) * (G.adjSpectralRadius + 1) := by positivity
      linarith [mul_left_cancel₀ hc_pos.ne' (by linarith :
        (1 / 3 : ℝ) * (G.adjSpectralRadius + 1) *
          (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ)) =
        (1 / 3 : ℝ) * (G.adjSpectralRadius + 1) *
          (G.adjSpectralRadius ^ 2 - (#(G.induce c.supp).edgeFinset : ℝ)))]
    have hconn := connected_of_card_edgeFinset_component_eq_of_degree_pos hc_conn hm
      (Nat.cast_injective hm_eq_real) hdeg
    rcases Nat.eq_zero_or_pos #(G.cliqueFinset 3) with ht0 | ht_pos
    · right
      have hcf3 : G.CliqueFree 3 := G.cliqueFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp ht0)
      rw [ht0, Nat.cast_zero] at heq
      have hc_pos : (0 : ℝ) < (1 / 3 : ℝ) * (G.adjSpectralRadius + 1) := by positivity
      have h0 := (mul_eq_zero.mp heq.symm).resolve_left hc_pos.ne'
      exact (hcf3.adjSpectralRadius_sq_eq_card_edgeFinset_iff_isCompleteBipartite hm hdeg).mp
        (by linarith)
    · exact Or.inl (eq_top_of_refined_eq_connected G hconn ht_pos heq)
  · rintro (rfl | hcb)
    · have hc2 : 2 ≤ Fintype.card V := by
        obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hm
        induction e₁ using Sym2.ind with
        | _ u v =>
          have hadj : s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet := mem_edgeFinset.mp he₁
          exact Fintype.one_lt_card_iff.mpr ⟨u, v, hadj⟩
      have hρ_top : (⊤ : SimpleGraph V).adjSpectralRadius = (Fintype.card V : ℝ) - 1 :=
        adjSpectralRadius_top
      have hm_top : (#(⊤ : SimpleGraph V).edgeFinset : ℝ) =
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
        have hce : #(⊤ : SimpleGraph V).edgeFinset = (Fintype.card V).choose 2 := by
          convert card_edgeFinset_top_eq_card_choose_two (V := V)
        rw [hce, Nat.choose_two_right]
        have hmul := Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd
        have hreal : (2 : ℝ) * (((Fintype.card V * (Fintype.card V - 1)) / 2 : ℕ) : ℝ) =
            (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
          simpa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V)] using
            congrArg (Nat.cast (R := ℝ)) hmul
        linarith
      have ht_top : (#((⊤ : SimpleGraph V).cliqueFinset 3) : ℝ) =
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) / 6 := by
        have hbij : #((⊤ : SimpleGraph V).cliqueFinset 3) = (Fintype.card V).choose 3 := by
          rw [← Finset.card_univ, ← Finset.card_powersetCard]; congr 1; ext K
          simp only [mem_cliqueFinset_iff, mem_powersetCard_univ, isNClique_iff,
            and_iff_right_iff_imp]; intro _ x _ y _ hxy; exact hxy
        rw [hbij]
        rcases eq_or_lt_of_le hc2 with hc_eq2 | hc_gt2
        · rw [← hc_eq2]; norm_num
        · have h6 : 6 * (Fintype.card V).choose 3 =
              Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) := by
            have hdesc := Nat.descFactorial_eq_factorial_mul_choose (Fintype.card V) 3
            simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
              Nat.factorial_succ, Nat.factorial_zero, Nat.sub_zero] at hdesc
            calc 6 * (Fintype.card V).choose 3
                = (2 + 1) * ((1 + 1) * (0 + 1)) * (Fintype.card V).choose 3 := by ring
              _ = (Fintype.card V - 2) * ((Fintype.card V - 1) * Fintype.card V) := hdesc.symm
              _ = Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) := by ring
          have hreal : (6 : ℝ) * (((Fintype.card V).choose 3 : ℕ) : ℝ) =
              (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
                ((Fintype.card V : ℝ) - 2) := by
            simpa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V),
              Nat.cast_sub (by omega : 2 ≤ Fintype.card V)] using congrArg (Nat.cast (R := ℝ)) h6
          linarith
      rw [hρ_top, hm_top, ht_top]; ring
    · have ht0 := Finset.card_eq_zero.mpr (G.cliqueFinset_eq_empty_iff.mpr hcb.cliqueFree_three)
      rw [ht0, Nat.cast_zero, hcb.adjSpectralRadius_sq_eq_card_edgeFinset, sub_self, mul_zero]

/-- **Refined Bollobás–Nikiforov equality characterization** (isolated-vertex-insensitive form):
for any finite simple graph `G` with `m ≥ 1` edges, equality
`t(G) = (1 / 3) * (λ(G) + 1) * (λ(G)^2 - m)` holds if and only if the positive-degree induced
subgraph `H = G.induce {v | 0 < G.degree v}` is a complete graph (`H = ⊤`) or complete bipartite.
-/
theorem three_mul_card_cliqueFinset_three_eq_refined_iff_posDegree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) :
    let H := G.induce {v : V | 0 < G.degree v}
    (#(G.cliqueFinset 3) : ℝ) =
        (1 / 3 : ℝ) * (G.adjSpectralRadius + 1) *
          (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ)) ↔
      H = ⊤ ∨ H.IsCompleteBipartite := by
  intro H
  have hmH : 1 ≤ #H.edgeFinset := by rwa [card_edgeFinset_induce_posDegree_eq]
  rw [← card_cliqueFinset_three_induce_posDegree_eq G, ← adjSpectralRadius_induce_posDegree_eq G,
    ← card_edgeFinset_induce_posDegree_eq G]
  exact three_mul_card_cliqueFinset_three_eq_refined_iff H hmH (degree_induce_posDegree_pos G)

end RefinedBollobasNikiforov

/-! ### 5. Vertex-Spectral Book Theorems and Equality Characterizations -/

section VertexSpectral

private lemma nonempty_iso_turanGraph_two_of_cliqueFree_of_turanNumber_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (hm : Fintype.card V ^ 2 / 4 ≤ #G.edgeFinset) :
    Nonempty (G ≃g turanGraph (Fintype.card V) 2) :=
  (isTuranMaximal_iff_nonempty_iso_turanGraph zero_lt_two).mp
    ⟨hcf, fun H _ hH ↦ hH.card_edgeFinset_le.trans (by rwa [turanNumber_two])⟩

private lemma three_le_card_of_not_iso_turanGraph_two_of_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnot : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) 2))
    (hρ : (turanGraph (Fintype.card V) 2).adjSpectralRadius ≤ G.adjSpectralRadius) :
    3 ≤ Fintype.card V := by
  by_contra hlt
  have hle2 : Fintype.card V ≤ 2 := by omega
  apply hnot
  rcases (by omega : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2) with
    hc | hc | hc
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hc
    exact hc ▸ ⟨{ Fintype.equivFinOfCardEq hc with map_rel_iff' := fun {a} ↦ isEmptyElim a }⟩
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine hc ▸ ⟨{ Fintype.equivFinOfCardEq hc with map_rel_iff' := fun {a b} ↦ ?_ }⟩
    obtain rfl : a = b := Subsingleton.elim a b; simp
  · have hρ2 : (turanGraph 2 2).adjSpectralRadius ≤ G.adjSpectralRadius := hc ▸ hρ
    rw [adjSpectralRadius_turanGraph_two] at hρ2
    have hρ_pos : 0 < G.adjSpectralRadius := by
      linarith [show Real.sqrt ((2 ^ 2 / 4 : ℕ) : ℝ) = 1 by norm_num]
    have hm1 := one_le_edgeFinset_of_adjSpectralRadius_pos hρ_pos
    have hcf : G.CliqueFree 3 := cliqueFree_of_card_lt (by omega)
    exact nonempty_iso_turanGraph_two_of_cliqueFree_of_turanNumber_le hcf (by rw [hc]; omega)

private lemma edge_pos_and_not_posDegree_completeBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnot : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) 2))
    (hρ : (turanGraph (Fintype.card V) 2).adjSpectralRadius ≤ G.adjSpectralRadius) :
    3 ≤ Fintype.card V ∧ 0 < G.adjSpectralRadius ∧ 1 ≤ #G.edgeFinset ∧
      ¬ (G.induce {v : V | 0 < G.degree v}).IsCompleteBipartite := by
  classical
  have hc3 : 3 ≤ Fintype.card V := three_le_card_of_not_iso_turanGraph_two_of_le hnot hρ
  have htur_ge1 : (1 : ℝ) ≤ (turanGraph (Fintype.card V) 2).adjSpectralRadius := by
    rw [adjSpectralRadius_turanGraph_two]
    have hnat : 1 ≤ Fintype.card V ^ 2 / 4 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by nlinarith)
    have h1 : (1 : ℝ) ≤ ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
    exact Real.sqrt_one ▸ Real.sqrt_le_sqrt h1
  have hρ_pos : 0 < G.adjSpectralRadius := by linarith
  have hm1 : 1 ≤ #G.edgeFinset := one_le_edgeFinset_of_adjSpectralRadius_pos hρ_pos
  refine ⟨hc3, hρ_pos, hm1, fun hcb ↦ hnot ?_⟩
  have ht0 : #(G.cliqueFinset 3) = 0 := by
    rw [← card_cliqueFinset_three_induce_posDegree_eq G]
    exact Finset.card_eq_zero.mpr ((G.induce _).cliqueFinset_eq_empty_iff.mpr hcb.cliqueFree_three)
  have hcfG : G.CliqueFree 3 := G.cliqueFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp ht0)
  have hsq : G.adjSpectralRadius ^ 2 = (#G.edgeFinset : ℝ) := by
    rw [← adjSpectralRadius_induce_posDegree_eq G, ← card_edgeFinset_induce_posDegree_eq G]
    exact hcb.adjSpectralRadius_sq_eq_card_edgeFinset
  have hle_real : ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) ≤ (#G.edgeFinset : ℝ) := by
    rw [← hsq, ← adjSpectralRadius_turanGraph_two_sq]
    exact sq_le_sq' (by linarith [adjSpectralRadius_nonneg (turanGraph (Fintype.card V) 2)]) hρ
  exact nonempty_iso_turanGraph_two_of_cliqueFree_of_turanNumber_le hcfG (Nat.cast_le.mp hle_real)

private lemma lt_half_and_div_six_lt_bookSize_of_lt_sqrt_edge {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hρ : (turanGraph (Fintype.card V) 2).adjSpectralRadius ≤ G.adjSpectralRadius)
    (hρ_pos : 0 < G.adjSpectralRadius)
    (hlt : G.adjSpectralRadius < Real.sqrt (#G.edgeFinset : ℝ)) :
    G.adjSpectralRadius < (Fintype.card V : ℝ) / 2 ∧
      (Fintype.card V : ℝ) / 6 < (G.bookSize : ℝ) := by
  have hsq_lt : G.adjSpectralRadius ^ 2 < (#G.edgeFinset : ℝ) := by
    have hmul := mul_self_lt_mul_self G.adjSpectralRadius_nonneg hlt
    rwa [Real.mul_self_sqrt (Nat.cast_nonneg _), ← sq] at hmul
  have htur_sq : ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) ≤ G.adjSpectralRadius ^ 2 := by
    rw [← adjSpectralRadius_turanGraph_two_sq]
    exact sq_le_sq' (by linarith [adjSpectralRadius_nonneg (turanGraph (Fintype.card V) 2)]) hρ
  have hm_gt_nat : Fintype.card V ^ 2 / 4 < #G.edgeFinset :=
    Nat.cast_lt.mp (htur_sq.trans_lt hsq_lt)
  have hnat := card_lt_six_mul_bookSize_of_sq_lt_four_mul_card_edgeFinset G (by omega)
  have hbk_gt : (Fintype.card V : ℝ) / 6 < (G.bookSize : ℝ) := by
    linarith [show (Fintype.card V : ℝ) < 6 * (G.bookSize : ℝ) by exact_mod_cast hnat]
  exact ⟨by nlinarith [two_mul_card_edgeFinset_le_card_mul_adjSpectralRadius G], hbk_gt⟩

/-- **Spectral Erdős book theorem (vertex-spectral bound)**: every `n`-vertex graph `G` not
isomorphic to `T_{n,2}` with `λ(G) ≥ λ(T_{n,2})` satisfies `bk(G) ≥ λ(G) / 3`. -/
theorem bookSize_ge_third_adjSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnot : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) 2))
    (hρ : (turanGraph (Fintype.card V) 2).adjSpectralRadius ≤ G.adjSpectralRadius) :
    G.adjSpectralRadius / 3 ≤ (G.bookSize : ℝ) := by
  obtain ⟨_, hρ_pos, hm1, hnbip⟩ := edge_pos_and_not_posDegree_completeBipartite hnot hρ
  rcases le_or_gt (Real.sqrt (#G.edgeFinset : ℝ)) G.adjSpectralRadius with hge | hlt
  · have hbound := bookSize_ge_edgeSpectral_of_not_iso_completeBipartite_posDegree G hm1 hge hnbip
    have hm_le := sq_le_of_sqrt_le hge
    have hdiv : 2 * (#G.edgeFinset : ℝ) / (3 * G.adjSpectralRadius) ≤
        2 * G.adjSpectralRadius / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  · obtain ⟨hρ_lt, hbk_gt⟩ := lt_half_and_div_six_lt_bookSize_of_lt_sqrt_edge hρ hρ_pos hlt
    linarith

/-- **Spectral Erdős book theorem (strict integer bound)**: every `n`-vertex graph `G` with
`λ(G) > λ(T_{n,2})` satisfies `bk(G) ≥ ⌊n / 6⌋ + 1`. -/
theorem bookSize_ge_floor_sixth_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hρ : (turanGraph (Fintype.card V) 2).adjSpectralRadius < G.adjSpectralRadius) :
    Fintype.card V / 6 + 1 ≤ G.bookSize := by
  have hnot : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) 2) := fun ⟨e⟩ ↦
    hρ.ne' e.adjSpectralRadius_eq
  have hbk := bookSize_ge_third_adjSpectralRadius G hnot hρ.le
  set q := Fintype.card V / 6
  have h9q2 : 9 * q ^ 2 ≤ Fintype.card V ^ 2 / 4 := by
    have h6q : 6 * q ≤ Fintype.card V := Nat.mul_div_le (Fintype.card V) 6
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by nlinarith)
  have h3q_le : 3 * (q : ℝ) ≤ (turanGraph (Fintype.card V) 2).adjSpectralRadius := by
    rw [adjSpectralRadius_turanGraph_two]
    have hsq : (3 * (q : ℝ)) ^ 2 ≤ ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) := by
      have : ((9 * q ^ 2 : ℕ) : ℝ) ≤ ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) := Nat.cast_le.mpr h9q2
      push_cast at this; linarith
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  exact Nat.succ_le_of_lt (Nat.cast_lt.mp (by linarith : (q : ℝ) < (G.bookSize : ℝ)))

/-- **Equality characterization for the vertex-spectral Erdős book theorem**: for an `n`-vertex
graph `G` not isomorphic to `T_{n,2}` with `λ(G) ≥ λ(T_{n,2})`, equality `bk(G) = λ(G) / 3` holds
if and only if `G` is tight (`IsTight G`). -/
theorem bookSize_eq_third_adjSpectralRadius_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnot : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) 2))
    (hρ : (turanGraph (Fintype.card V) 2).adjSpectralRadius ≤ G.adjSpectralRadius) :
    (G.bookSize : ℝ) = G.adjSpectralRadius / 3 ↔ IsTight G := by
  constructor
  · intro heq
    obtain ⟨hc3, hρ_pos, hm1, hnbip⟩ := edge_pos_and_not_posDegree_completeBipartite hnot hρ
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hge : Real.sqrt (#G.edgeFinset : ℝ) ≤ G.adjSpectralRadius := by
      by_contra! hlt
      obtain ⟨hρ_lt, hbk_gt⟩ := lt_half_and_div_six_lt_bookSize_of_lt_sqrt_edge hρ hρ_pos hlt
      linarith
    have hbound := bookSize_ge_edgeSpectral_of_not_iso_completeBipartite_posDegree G hm1 hge hnbip
    have hm_le_sq := sq_le_of_sqrt_le hge
    have hsq_le_m : G.adjSpectralRadius ^ 2 ≤ (#G.edgeFinset : ℝ) := by
      have hdiv : 2 * G.adjSpectralRadius / 3 ≤
          2 * (#G.edgeFinset : ℝ) / (3 * G.adjSpectralRadius) := by linarith
      rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hdiv; nlinarith
    have hsq_eq_m : G.adjSpectralRadius ^ 2 = (#G.edgeFinset : ℝ) :=
      le_antisymm hsq_le_m hm_le_sq
    have havg := two_mul_card_edgeFinset_le_card_mul_adjSpectralRadius G
    have hm_le_tur : (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 4 := by nlinarith
    have htur_le_m : ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) ≤ (#G.edgeFinset : ℝ) := by
      rw [← hsq_eq_m, ← adjSpectralRadius_turanGraph_two_sq]
      exact sq_le_sq' (by linarith [adjSpectralRadius_nonneg (turanGraph (Fintype.card V) 2)]) hρ
    have hm_nat_eq : #G.edgeFinset = Fintype.card V ^ 2 / 4 := by
      have h1 : Fintype.card V ^ 2 / 4 ≤ #G.edgeFinset := Nat.cast_le.mp htur_le_m
      have h2 : 4 * #G.edgeFinset ≤ Fintype.card V ^ 2 := by
        exact_mod_cast (by linarith : (4 : ℝ) * (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2)
      omega
    have htri : ¬ G.CliqueFree 3 := fun hcf ↦
      hnot (nonempty_iso_turanGraph_two_of_cliqueFree_of_turanNumber_le hcf hm_nat_eq.ge)
    have hbk1 := one_le_bookSize_of_not_cliqueFree_three htri
    have h9bk : 9 * G.bookSize ^ 2 = Fintype.card V ^ 2 / 4 := by
      exact_mod_cast (show (9 : ℝ) * (G.bookSize : ℝ) ^ 2 = ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) by
        rw [← hm_nat_eq, ← hsq_eq_m, heq]; ring)
    obtain ⟨k, hk⟩ : Even (Fintype.card V) := by
      rcases Nat.even_or_odd (Fintype.card V) with h | ⟨k, hk⟩; · exact h
      exfalso
      have hdiv : Fintype.card V ^ 2 / 4 = k * (k + 1) := by
        rw [hk, show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]; omega
      have hsq_nat : Fintype.card V ^ 2 = (6 * G.bookSize) ^ 2 + 1 := by rw [hk]; nlinarith
      have hlt_n : 6 * G.bookSize < Fintype.card V := by nlinarith
      nlinarith
    have hm_k2 : #G.edgeFinset = k ^ 2 := by
      rw [hm_nat_eq, hk, show (k + k) ^ 2 = 4 * k ^ 2 by ring]; omega
    have hρ_k : G.adjSpectralRadius = (k : ℝ) := by
      have hsq_k : G.adjSpectralRadius ^ 2 = (k : ℝ) ^ 2 := by rw [hsq_eq_m, hm_k2]; push_cast; ring
      nlinarith [G.adjSpectralRadius_nonneg]
    have h2m_eq : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * G.adjSpectralRadius := by
      rw [hm_k2, hk, hρ_k]; push_cast; ring
    obtain ⟨d, hd⟩ := (two_mul_card_edgeFinset_eq_card_mul_adjSpectralRadius_iff_isRegular G).mp
      h2m_eq
    have hd_nat : d = k := Nat.cast_injective (by rw [← hd.adjSpectralRadius_eq, hρ_k])
    have hreg_half : ∀ v : V, 2 * G.degree v = Fintype.card V := fun v ↦ by
      rw [hd v, hd_nat, hk]; omega
    have h6bk : 6 * G.bookSize = Fintype.card V := by
      exact_mod_cast (show (6 : ℝ) * (G.bookSize : ℝ) = (Fintype.card V : ℝ) by
        rw [heq, hρ_k, hk]; push_cast; ring)
    exact (six_mul_bookSize_eq_card_iff_isTight hreg_half htri).mp h6bk
  · intro htight
    have h6bk := (six_mul_bookSize_eq_card_iff_isTight htight.1 htight.2.1).mpr htight
    rw [htight.adjSpectralRadius_eq]
    linarith [show (6 : ℝ) * (G.bookSize : ℝ) = (Fintype.card V : ℝ) by exact_mod_cast h6bk]

/-- Spectral radius equality consequence: for an `n`-vertex graph `G` not isomorphic to `T_{n,2}`
with `λ(G) ≥ λ(T_{n,2})`, equality `bk(G) = λ(G) / 3` forces `λ(G) = λ(T_{n,2})`. -/
theorem adjSpectralRadius_eq_of_bookSize_eq_third {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnot : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) 2))
    (hρ : (turanGraph (Fintype.card V) 2).adjSpectralRadius ≤ G.adjSpectralRadius)
    (heq : (G.bookSize : ℝ) = G.adjSpectralRadius / 3) :
    G.adjSpectralRadius = (turanGraph (Fintype.card V) 2).adjSpectralRadius := by
  have htight := (bookSize_eq_third_adjSpectralRadius_iff G hnot hρ).mp heq
  obtain ⟨k, hk⟩ := htight.six_dvd_card
  rw [htight.adjSpectralRadius_eq, adjSpectralRadius_turanGraph_two, hk]
  have hdiv : (6 * k) ^ 2 / 4 = (3 * k) ^ 2 := by
    rw [show (6 * k) ^ 2 = 4 * (3 * k) ^ 2 by ring]; exact Nat.mul_div_right _ (by decide)
  rw [hdiv]; push_cast; rw [Real.sqrt_sq (by positivity)]; ring

/-- **Fixed-order spectral book theorem**: every `n`-vertex graph `G` not isomorphic to `T_{n,2}`
with `λ(G) ≥ λ(T_{n,2})` satisfies `bk(G) ≥ max (λ(G) - n / 3) (2 * λ(G) - n)`. -/
theorem bookSize_ge_fixedOrder {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hnot : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) 2))
    (hρ : (turanGraph (Fintype.card V) 2).adjSpectralRadius ≤ G.adjSpectralRadius) :
    max (G.adjSpectralRadius - (Fintype.card V : ℝ) / 3)
        (2 * G.adjSpectralRadius - (Fintype.card V : ℝ)) ≤ (G.bookSize : ℝ) := by
  obtain ⟨_, hρ_pos, hm1, hnbip⟩ := edge_pos_and_not_posDegree_completeBipartite hnot hρ
  have havg := two_mul_card_edgeFinset_le_card_mul_adjSpectralRadius G
  refine max_le ?_ ?_
  · rcases le_or_gt (Real.sqrt (#G.edgeFinset : ℝ)) G.adjSpectralRadius with hge | hlt
    · have hbound :=
        bookSize_ge_edgeSpectral_of_not_iso_completeBipartite_posDegree G hm1 hge hnbip
      have hdiv : 2 * (#G.edgeFinset : ℝ) / (3 * G.adjSpectralRadius) ≤
          (Fintype.card V : ℝ) / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    · obtain ⟨hρ_lt, hbk_gt⟩ := lt_half_and_div_six_lt_bookSize_of_lt_sqrt_edge hρ hρ_pos hlt
      linarith
  · linarith [bookSize_ge_two_lambda G hm1,
      (div_le_iff₀ hρ_pos).mpr (by linarith : 2 * (#G.edgeFinset : ℝ) ≤
        (Fintype.card V : ℝ) * G.adjSpectralRadius)]

/-- **Equality characterization for the dense fixed-order bound**: for an `n`-vertex graph `G` not
isomorphic to `T_{n,2}` with `λ(G) ≥ λ(T_{n,2})`, equality `bk(G) = 2 * λ(G) - n` holds if and
only if `G ≃g turanGraph n r` for some `r ≥ 3` with `r ∣ n`. -/
theorem bookSize_eq_two_lambda_sub_card_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnot : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) 2))
    (hρ : (turanGraph (Fintype.card V) 2).adjSpectralRadius ≤ G.adjSpectralRadius) :
    (G.bookSize : ℝ) = 2 * G.adjSpectralRadius - (Fintype.card V : ℝ) ↔
      ∃ r : ℕ, 3 ≤ r ∧ r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  obtain ⟨hc3, hρ_pos, hm1, _⟩ := edge_pos_and_not_posDegree_completeBipartite hnot hρ
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro heq
    have hbound := bookSize_ge_two_lambda G hm1
    have havg := two_mul_card_edgeFinset_le_card_mul_adjSpectralRadius G
    have hdiv_le : 2 * (#G.edgeFinset : ℝ) / G.adjSpectralRadius ≤ (Fintype.card V : ℝ) :=
      (div_le_iff₀ hρ_pos).mpr (by linarith)
    have h2m_eq : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * G.adjSpectralRadius :=
      (div_eq_iff hρ_pos.ne').mp (by linarith)
    obtain ⟨d, hd⟩ := (two_mul_card_edgeFinset_eq_card_mul_adjSpectralRadius_iff_isRegular G).mp
      h2m_eq
    have hd_pos : 0 < d := Nat.cast_pos.mp (by rwa [← hd.adjSpectralRadius_eq])
    have hdisj := (bookSize_eq_two_lambda_iff G hm1 (fun v ↦ hd v ▸ hd_pos)).mp (by linarith)
    have hrcm : IsRegularCompleteMultipartite G :=
      hdisj.elim (fun hcb ↦ ⟨⟨d, hd⟩, hcb.isCompleteMultipartite⟩) id
    obtain ⟨r, t, hr2, ht, ⟨e⟩⟩ :=
      (isRegularCompleteMultipartite_iff_exists_iso_completeEquipartiteGraph hm1).mp hrcm
    have hdvd_iso :=
      (dvd_card_and_iso_turanGraph_iff_iso_completeEquipartiteGraph G r).mpr ⟨t, ht, ⟨e⟩⟩
    exact ⟨r, (eq_or_lt_of_le hr2).elim (fun h ↦ absurd (h ▸ hdvd_iso.2) hnot) id, hdvd_iso⟩
  · rintro ⟨r, hr3, hdvd, hiso⟩
    obtain ⟨t, ht, ⟨e⟩⟩ :=
      (dvd_card_and_iso_turanGraph_iff_iso_completeEquipartiteGraph G r).mp ⟨hdvd, hiso⟩
    have hcard : Fintype.card V = r * t := by simpa using e.card_eq
    have hbk := (e.bookSize_eq).trans (bookSize_completeEquipartiteGraph (by omega) ht)
    have hρ_eq := adjSpectralRadius_eq_of_dvd_card_of_iso_turanGraph (by omega) hdvd hiso
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    rw [hbk, hρ_eq, hcard, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_mul]
    field_simp [hr_pos.ne']; ring

private lemma connected_of_isRegularOfDegree_gt_half {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : (Fintype.card V : ℝ) / 2 < (d : ℝ)) :
    G.Connected := by
  classical
  refine ⟨fun u v ↦ ?_⟩
  by_contra hnr
  let S : Finset V := insert u (G.neighborFinset u)
  let T : Finset V := insert v (G.neighborFinset v)
  have hu_not : u ∉ G.neighborFinset u := fun h ↦ G.loopless.irrefl u
    ((G.mem_neighborFinset u u).mp h)
  have hv_not : v ∉ G.neighborFinset v := fun h ↦ G.loopless.irrefl v
    ((G.mem_neighborFinset v v).mp h)
  have hS_card : #S = d + 1 := by
    rw [Finset.card_insert_of_notMem hu_not, G.card_neighborFinset_eq_degree, hreg u]
  have hT_card : #T = d + 1 := by
    rw [Finset.card_insert_of_notMem hv_not, G.card_neighborFinset_eq_degree, hreg v]
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun w hwS hwT ↦ by
    have hruw : G.Reachable u w := (Finset.mem_insert.mp hwS).elim
      (fun h ↦ h ▸ Reachable.refl w) fun hw ↦ ((G.mem_neighborFinset u w).mp hw).reachable
    have hrwv : G.Reachable w v := (Finset.mem_insert.mp hwT).elim
      (fun h ↦ h ▸ Reachable.refl w) fun hw ↦ ((G.mem_neighborFinset v w).mp hw).symm.reachable
    exact hnr (hruw.trans hrwv)
  have hle : #(S ∪ T) ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hS_card, hT_card] at hle
  have hreal : ((d + 1 + (d + 1) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hle
  push_cast at hreal; linarith

/-- **Equality characterization for the sparse fixed-order bound**: for an `n`-vertex graph `G` not
isomorphic to `T_{n,2}` with `λ(G) ≥ λ(T_{n,2})`, equality `bk(G) = λ(G) - n / 3` holds if and
only if `G` is `d`-regular for some `d ≥ n / 2` and either `2 * d = n` and `G` is tight, or
`d > n / 2` and `G` is `K₄`-free with every edge in `bk(G)` triangles and `G - N[v]` triangle-free
for every vertex `v`. -/
theorem bookSize_eq_lambda_sub_third_card_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnot : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) 2))
    (hρ : (turanGraph (Fintype.card V) 2).adjSpectralRadius ≤ G.adjSpectralRadius) :
    (G.bookSize : ℝ) = G.adjSpectralRadius - (Fintype.card V : ℝ) / 3 ↔
      ∃ d : ℕ, (Fintype.card V : ℝ) / 2 ≤ d ∧ G.IsRegularOfDegree d ∧
        ((2 * d = Fintype.card V ∧ IsTight G) ∨
          ((Fintype.card V : ℝ) / 2 < d ∧ G.CliqueFree 4 ∧
            (∀ u v, G.Adj u v → edgeTriangleCount G u v = G.bookSize) ∧
            ∀ v, (G.induce {w : V | w ≠ v ∧ ¬ G.Adj v w}).CliqueFree 3)) := by
  obtain ⟨hc3, hρ_pos, hm1, hnbip⟩ := edge_pos_and_not_posDegree_completeBipartite hnot hρ
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro heq
    have hge : Real.sqrt (#G.edgeFinset : ℝ) ≤ G.adjSpectralRadius := by
      by_contra! hlt
      obtain ⟨hρ_lt, hbk_gt⟩ := lt_half_and_div_six_lt_bookSize_of_lt_sqrt_edge hρ hρ_pos hlt
      linarith
    have hbound := bookSize_ge_edgeSpectral_of_not_iso_completeBipartite_posDegree G hm1 hge hnbip
    have havg := two_mul_card_edgeFinset_le_card_mul_adjSpectralRadius G
    have hdiv_le : 2 * (#G.edgeFinset : ℝ) / (3 * G.adjSpectralRadius) ≤
        (Fintype.card V : ℝ) / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hdiv_eq : 2 * (#G.edgeFinset : ℝ) / (3 * G.adjSpectralRadius) =
        (Fintype.card V : ℝ) / 3 := by linarith
    have h2m_eq : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * G.adjSpectralRadius := by
      rw [div_eq_div_iff (by positivity) (by norm_num)] at hdiv_eq; linarith
    obtain ⟨d, hd⟩ := (two_mul_card_edgeFinset_eq_card_mul_adjSpectralRadius_iff_isRegular G).mp
      h2m_eq
    have hρ_d : G.adjSpectralRadius = (d : ℝ) := hd.adjSpectralRadius_eq
    have hd_pos : (0 : ℝ) < (d : ℝ) := hρ_d ▸ hρ_pos
    have hdeg_pos : ∀ v, 0 < G.degree v := fun v ↦ hd v ▸ Nat.cast_pos.mp hd_pos
    have hm_le_sq := sq_le_of_sqrt_le hge
    have hd_ge_half : (Fintype.card V : ℝ) / 2 ≤ (d : ℝ) := by
      rw [hρ_d] at h2m_eq hm_le_sq; nlinarith
    refine ⟨d, hd_ge_half, hd, ?_⟩
    rcases eq_or_lt_of_le hd_ge_half with hd_eq | hd_gt
    · left
      have h2d : 2 * d = Fintype.card V := by
        exact_mod_cast (by linarith : (2 : ℝ) * (d : ℝ) = (Fintype.card V : ℝ))
      exact ⟨h2d, (bookSize_eq_third_adjSpectralRadius_iff G hnot hρ).mp
        (by rw [heq, hρ_d]; linarith)⟩
    · right
      have hm_lt_sq : (#G.edgeFinset : ℝ) < G.adjSpectralRadius ^ 2 := by
        rw [hρ_d] at h2m_eq ⊢; nlinarith
      obtain ⟨_, hcf4, hedge_eq, hcf3_out⟩ :=
        (bookSize_eq_edgeSpectral_iff G hm1 hdeg_pos hm_lt_sq).mp (by linarith)
      exact ⟨hd_gt, hcf4, hedge_eq, hcf3_out⟩
  · rintro ⟨d, _, hd, ⟨_, htight⟩ | ⟨hd_gt, hcf4, hedge_eq, hcf3_out⟩⟩
    · have h6bk := (six_mul_bookSize_eq_card_iff_isTight htight.1 htight.2.1).mpr htight
      rw [htight.adjSpectralRadius_eq]
      linarith [show (6 : ℝ) * (G.bookSize : ℝ) = (Fintype.card V : ℝ) by exact_mod_cast h6bk]
    · have hconn := connected_of_isRegularOfDegree_gt_half hd hd_gt
      have hρ_d : G.adjSpectralRadius = (d : ℝ) := hd.adjSpectralRadius_eq
      have hd_pos : (0 : ℝ) < (d : ℝ) := hρ_d ▸ hρ_pos
      have hdeg_pos : ∀ v, 0 < G.degree v := fun v ↦ hd v ▸ Nat.cast_pos.mp hd_pos
      have h2m_eq : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
        exact_mod_cast (show 2 * #G.edgeFinset = Fintype.card V * d by
          rw [← G.sum_degrees_eq_twice_card_edges, Finset.sum_congr rfl fun v _ ↦ hd v,
            Finset.sum_const, Finset.card_univ, smul_eq_mul])
      have hm_lt_sq : (#G.edgeFinset : ℝ) < G.adjSpectralRadius ^ 2 := by rw [hρ_d]; nlinarith
      have hbk_edge := (bookSize_eq_edgeSpectral_iff G hm1 hdeg_pos hm_lt_sq).mpr
        ⟨hconn, hcf4, hedge_eq, hcf3_out⟩
      have hdiv_eq : 2 * (#G.edgeFinset : ℝ) / (3 * G.adjSpectralRadius) =
          (Fintype.card V : ℝ) / 3 := by rw [h2m_eq, hρ_d]; field_simp [hd_pos.ne']
      linarith

end VertexSpectral

/-! ### 6. Spectral Khadžiivanov Theorem (`eq:lambda-Turan`, `thm:main-3`) -/

section SpectralKhadziivanov

/-- **Lower bound on the spectral radius of `turanGraph n r`**: for `2 ≤ r` and `1 ≤ n`,
`(r - 1) / r * n - r / (4 * n) ≤ (turanGraph n r).adjSpectralRadius`. -/
theorem adjSpectralRadius_turanGraph_ge {n r : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ((r : ℝ) - 1) / (r : ℝ) * (n : ℝ) - (r : ℝ) / (4 * (n : ℝ)) ≤
      (turanGraph n r).adjSpectralRadius := by
  set s := n % r; set q := n / r
  have hr_pos : 0 < r := by omega
  have hr1 : 1 ≤ r := by omega
  have hs2_le_n2 : s ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.mod_le n r) 2
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self (r : ℤ)
  have h_dvd : 2 * r ∣ (n ^ 2 - s ^ 2) * (r - 1) := by
    apply Int.ofNat_dvd.mp
    push_cast [hs2_le_n2, hr1]
    refine ⟨q * s * ((r : ℤ) - 1) + q ^ 2 * k, ?_⟩
    have hnq : (n : ℤ) = (r : ℤ) * q + s := by exact_mod_cast (Nat.div_add_mod n r).symm
    rw [hnq]; linear_combination (q : ℤ) ^ 2 * (r : ℤ) * hk
  have h_choose : 2 * s.choose 2 = s * (s - 1) :=
    Nat.choose_two_right s ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
  have h_card_nat : 2 * r * #(turanGraph n r).edgeFinset =
      (n ^ 2 - s ^ 2) * (r - 1) + r * (s * (s - 1)) := by
    change 2 * r * turanNumber n r = _
    rw [turanNumber_eq, mul_add, Nat.mul_div_cancel' h_dvd,
      show 2 * r * s.choose 2 = r * (2 * s.choose 2) by ring, h_choose]
  have h_pred_cast : ((s * (s - 1) : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by cases s <;> simp
  have h_card_real : 2 * (r : ℝ) * (#(turanGraph n r).edgeFinset : ℝ) =
      ((r : ℝ) - 1) * (n : ℝ) ^ 2 - (s : ℝ) * ((r : ℝ) - (s : ℝ)) := by
    have h1 := congrArg (Nat.cast (R := ℝ)) h_card_nat
    push_cast [hs2_le_n2, hr1, h_pred_cast] at h1; linarith
  have hs_bound : (s : ℝ) * ((r : ℝ) - (s : ℝ)) ≤ (r : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg (2 * (s : ℝ) - (r : ℝ))]
  have havg := two_mul_card_edgeFinset_le_card_mul_adjSpectralRadius (turanGraph n r)
  rw [Fintype.card_fin] at havg
  have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprod : ((r : ℝ) - 1) * (n : ℝ) ^ 2 - (r : ℝ) ^ 2 / 4 ≤
      (r : ℝ) * (n : ℝ) * (turanGraph n r).adjSpectralRadius := by
    linarith [mul_le_mul_of_nonneg_left havg hr_rpos.le]
  have hlhs_eq : ((r : ℝ) - 1) / (r : ℝ) * (n : ℝ) - (r : ℝ) / (4 * (n : ℝ)) =
      (((r : ℝ) - 1) * (n : ℝ) ^ 2 - (r : ℝ) ^ 2 / 4) / ((r : ℝ) * (n : ℝ)) := by
    field_simp [hr_rpos.ne', hn_rpos.ne']
  rw [hlhs_eq, div_le_iff₀ (by positivity)]
  linarith

/-- **Spectral Khadžiivanov theorem**: for `2 ≤ r` and an `n`-vertex graph `G` with
`n > r^2 / (2 * gcd(2, r))` and `λ(G) ≥ λ(T_{n,r})`, we have `bk(G) ≥ ((r - 2) / r) * n`. -/
theorem spectral_khadziivanov {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hn : (r : ℝ) ^ 2 / (2 * (Nat.gcd 2 r : ℝ)) < (Fintype.card V : ℝ))
    (hρ : (turanGraph (Fintype.card V) r).adjSpectralRadius ≤ G.adjSpectralRadius) :
    ((r : ℝ) - 2) / (r : ℝ) * (Fintype.card V : ℝ) ≤ (G.bookSize : ℝ) := by
  set n := Fintype.card V; set g := Nat.gcd 2 r
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r zero_lt_two
  have hg_le2 : g ≤ 2 := Nat.gcd_le_left r zero_lt_two
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hg_rpos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    have hge1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 / (2 * (g : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [show (2 : ℝ) ≤ r by exact_mod_cast hr, show (g : ℝ) ≤ 2 by exact_mod_cast hg_le2]
    linarith
  have hn2 : 2 ≤ n := by
    have h1n : 1 < n := by exact_mod_cast hn_gt1
    omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_contra! hlt
  have hlt_mul : (r : ℝ) * (G.bookSize : ℝ) < ((r : ℝ) - 2) * (n : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left hlt hr_rpos
    have h2 : (r : ℝ) * (((r : ℝ) - 2) / (r : ℝ) * (n : ℝ)) = ((r : ℝ) - 2) * (n : ℝ) := by
      field_simp [hr_rpos.ne']
    linarith
  have hlt_nat : r * G.bookSize < (r - 2) * n := by
    have hcast : ((r * G.bookSize : ℕ) : ℝ) < (((r - 2) * n : ℕ) : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_sub hr] using hlt_mul
    exact Nat.cast_lt.mp hcast
  have hgr2 : g ∣ r - 2 := Nat.dvd_sub (Nat.gcd_dvd_right 2 r) (Nat.gcd_dvd_left 2 r)
  have hle_diff : g ≤ (r - 2) * n - r * G.bookSize := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt_nat)
    (Nat.dvd_sub (dvd_mul_of_dvd_left hgr2 n) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right 2 r) _))
  have hbk_real_le : (r : ℝ) * (G.bookSize : ℝ) + (g : ℝ) ≤ ((r : ℝ) - 2) * (n : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr] using
      Nat.cast_le (α := ℝ).mpr (by omega : r * G.bookSize + g ≤ (r - 2) * n)
  have htur_edge : 1 ≤ #(turanGraph n r).edgeFinset := by
    let u₀ : Fin n := ⟨0, by omega⟩; let u₁ : Fin n := ⟨1, by omega⟩
    have hadj : (turanGraph n r).Adj u₀ u₁ := by
      rw [turanGraph_adj]; change 0 % r ≠ 1 % r
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hr]; omega
    exact Finset.card_pos.mpr ⟨s(u₀, u₁), mem_edgeFinset.mpr hadj⟩
  have hρ_pos : 0 < G.adjSpectralRadius := (adjSpectralRadius_pos_of_edge htur_edge).trans_le hρ
  have hm1 := one_le_edgeFinset_of_adjSpectralRadius_pos hρ_pos
  have htwo := bookSize_ge_two_lambda G hm1
  have havg := two_mul_card_edgeFinset_le_card_mul_adjSpectralRadius G
  have h2ρ_le : 2 * G.adjSpectralRadius - (n : ℝ) ≤ (G.bookSize : ℝ) := by
    linarith [(div_le_iff₀ hρ_pos).mpr (by linarith : 2 * (#G.edgeFinset : ℝ) ≤
      (n : ℝ) * G.adjSpectralRadius)]
  have hρ_upper : G.adjSpectralRadius ≤
      ((r : ℝ) - 1) / (r : ℝ) * (n : ℝ) - (g : ℝ) / (2 * (r : ℝ)) := by
    have hrhs_eq : ((r : ℝ) - 1) / (r : ℝ) * (n : ℝ) - (g : ℝ) / (2 * (r : ℝ)) =
        (2 * ((r : ℝ) - 1) * (n : ℝ) - (g : ℝ)) / (2 * (r : ℝ)) := by field_simp [hr_rpos.ne']
    rw [hrhs_eq, le_div_iff₀ (by positivity)]
    nlinarith
  have htur_lower := adjSpectralRadius_turanGraph_ge hr (by omega : 1 ≤ n)
  have hgap : (r : ℝ) / (4 * (n : ℝ)) < (g : ℝ) / (2 * (r : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hn
    nlinarith
  linarith

end SpectralKhadziivanov

end SimpleGraph.SpectralBook
