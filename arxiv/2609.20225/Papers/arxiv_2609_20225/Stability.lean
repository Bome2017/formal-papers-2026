module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongtao Li, Lele Liu, and Bo Ning, "The spectral Erdős book theorem: sharp bounds and stability",
arXiv:2609.20225, https://arxiv.org/abs/2609.20225. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_20225.Appendix
public import Papers.arxiv_2609_20225.BipartiteCompletion

import Papers.arxiv_2609_20225.PerronCounting

/-!
# Spectral Stability Theorems for the Erdős Book Theorem (`arXiv:2609.20225`, Section 4)

Formalization of the vertex-spectral and edge-spectral stability theorems for the spectral Erdős
book theorem from Section 4 of Yongtao Li, Lele Liu, and Bo Ning, *The spectral Erdős book theorem:
sharp bounds and stability* (`arXiv:2609.20225`):

1. **Direct spectral Bollobás–Nikiforov stability** (`thm:direct`):
   `spectral_book_or_induced_bipartite`.
2. **Vertex-spectral edit-distance stability** (`thm:edit-distance`):
   `vertex_spectral_book_stability_explicit`, `vertex_spectral_book_stability`.
3. **Weighted cut lemma** (`lem:weighted-cut`):
   `exists_vertex_cut_edges_le_of_three_mul_bookSize_lt`.
4. **Edge-spectral edit-distance stability** (`thm:edge-spectral-stability`):
   `edge_spectral_book_stability_explicit`, `edge_spectral_book_stability`.

## Main declarations

- `SimpleGraph.SpectralBook.spectral_book_or_induced_bipartite`
- `SimpleGraph.SpectralBook.vertex_spectral_book_stability_explicit`
- `SimpleGraph.SpectralBook.vertex_spectral_book_stability`
- `SimpleGraph.SpectralBook.exists_vertex_cut_edges_le_of_three_mul_bookSize_lt`
- `SimpleGraph.SpectralBook.edge_spectral_book_stability_explicit`
- `SimpleGraph.SpectralBook.edge_spectral_book_stability`

## Source correspondence

Corresponds to `Sharp_spectral_booksize-9-16.tex`:
- `\label{thm:direct}` (lines 2161–2244): `spectral_book_or_induced_bipartite`.
- `\label{thm:edit-distance}` (lines 618–627, 2251–2323):
  `vertex_spectral_book_stability_explicit`, `vertex_spectral_book_stability`.
- `\label{lem:weighted-cut}` (lines 2443–2504):
  `exists_vertex_cut_edges_le_of_three_mul_bookSize_lt`.
- `\label{thm:edge-spectral-stability}` (lines 653–666, 2509–2639):
  `edge_spectral_book_stability_explicit`, `edge_spectral_book_stability`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace SimpleGraph.SpectralBook

/-! ### 1. Direct Spectral Bollobás–Nikiforov Stability (`thm:direct`) -/

section DirectSpectralStability

private lemma card_edgeFinset_pos_of_adjSpectralRadius_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hρ : 0 < G.adjSpectralRadius) :
    1 ≤ #G.edgeFinset := by
  by_contra hlt
  have h0 : #G.edgeFinset = 0 := by omega
  have hbot : G = ⊥ := edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp h0)
  subst hbot
  exact lt_irrefl 0 (adjSpectralRadius_bot (V := V) ▸ hρ)

private lemma not_isCompleteBipartite_component_of_posDegree {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : ∀ v : V, 0 < H.degree v)
    (hnbip : ¬ H.IsCompleteBipartite)
    {c : H.ConnectedComponent}
    (hm_eq : #(H.induce c.supp).edgeFinset = #H.edgeFinset) :
    ¬ (H.induce c.supp).IsCompleteBipartite := by
  intro hcb
  let img : Finset (Sym2 V) := (H.induce c.supp).edgeFinset.image (Sym2.map Subtype.val)
  have himg_sub : img ⊆ H.edgeFinset := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with | _ u w =>
    have hadj : H.Adj u.1 w.1 := mem_edgeFinset.mp he'
    exact mem_edgeFinset.mpr hadj
  have himg_card : #img = #H.edgeFinset := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective), hm_eq]
  have himg_eq : img = H.edgeFinset :=
    Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
  have hsupp_univ : ∀ v : V, v ∈ c.supp := by
    intro v
    obtain ⟨w, hvw⟩ := (H.degree_pos_iff_exists_adj v).mp (hdeg v)
    have hmem : s(v, w) ∈ img := himg_eq.symm ▸ mem_edgeFinset.mpr hvw
    obtain ⟨e', _, he'⟩ := Finset.mem_image.mp hmem
    induction e' using Sym2.ind with | _ a b =>
    rcases Sym2.eq_iff.mp he' with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact a.2
    · exact b.2
  let iso : H.induce c.supp ≃g H := {
    toFun := Subtype.val
    invFun := fun v ↦ ⟨v, hsupp_univ v⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := Iff.rfl }
  exact hnbip (iso.isCompleteBipartite_iff.mp hcb)

private lemma bookSize_ge_third_adjSpectralRadius_of_posDegree {V : Type*} [Fintype V]
    [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : ∀ v : V, 0 < H.degree v)
    (hρ_pos : 0 < H.adjSpectralRadius)
    (hle : (#H.edgeFinset : ℝ) ≤ H.adjSpectralRadius ^ 2)
    (hnbip : ¬ H.IsCompleteBipartite) :
    H.adjSpectralRadius / 3 ≤ (H.bookSize : ℝ) := by
  have hm_pos : 1 ≤ #H.edgeFinset := card_edgeFinset_pos_of_adjSpectralRadius_pos hρ_pos
  have hne : Nonempty V := by
    obtain ⟨e, _⟩ := Finset.card_pos.mp hm_pos
    induction e using Sym2.ind with | _ a _ => exact ⟨a⟩
  obtain ⟨c, hconn, hspec, hmedge, hbk, _⟩ := exists_connectedComponent_adjSpectralRadius_eq H
  let H' := H.induce c.supp
  have hρ'_pos : 0 < H'.adjSpectralRadius := hspec.symm ▸ hρ_pos
  have hm'_pos : 1 ≤ #H'.edgeFinset := card_edgeFinset_pos_of_adjSpectralRadius_pos hρ'_pos
  have hle' : (#H'.edgeFinset : ℝ) ≤ H'.adjSpectralRadius ^ 2 := by
    rw [hspec]
    exact le_trans (by exact_mod_cast hmedge) hle
  have hnbip' : ¬ H'.IsCompleteBipartite := by
    intro hcb
    have hsq : H'.adjSpectralRadius ^ 2 = (#H'.edgeFinset : ℝ) :=
      hcb.adjSpectralRadius_sq_eq_card_edgeFinset
    have hmeq_real : (#H'.edgeFinset : ℝ) = (#H.edgeFinset : ℝ) := by
      have h1 : (#H'.edgeFinset : ℝ) ≤ (#H.edgeFinset : ℝ) := by exact_mod_cast hmedge
      have h2 : (#H.edgeFinset : ℝ) ≤ H'.adjSpectralRadius ^ 2 := by rw [hspec]; exact hle
      linarith
    have hmeq : #H'.edgeFinset = #H.edgeFinset := by exact_mod_cast hmeq_real
    exact not_isCompleteBipartite_component_of_posDegree hdeg hnbip hmeq hcb
  obtain ⟨x, hx_pos, hx_sum, hx_eig⟩ := Connected.exists_pos_l1Unit_eigenvector hconn
  have hT_pos : 0 < weightedTriangles H' x :=
    weightedTriangles_pos_of_card_edgeFinset_le_sq hm'_pos hle' hnbip' hx_pos hx_sum hx_eig
  have hBN := spectral_bollobas_nikiforov H' (fun v ↦ (hx_pos v).le) hx_sum hx_eig
  have hlhs_nn : 0 ≤ (H'.bookSize : ℝ) * (H'.adjSpectralRadius ^ 2 - (#H'.edgeFinset : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hle')
  have h3_nn : 0 ≤ 3 * (H'.bookSize : ℝ) - H'.adjSpectralRadius := by nlinarith
  have hbk_real : (H'.bookSize : ℝ) ≤ (H.bookSize : ℝ) := by exact_mod_cast hbk
  linarith [hspec]

private lemma card_edgeFinset_eq_mul_of_isCompleteBipartite {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {A B : Finset V}
    (hdisj : Disjoint A B)
    (hadj : ∀ u v : V, H.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    #H.edgeFinset = #A * #B := by
  classical
  have heq : H = completeBipartiteOn A B := by
    ext u v
    rw [hadj u v, completeBipartiteOn_adj_of_disjoint hdisj]
  subst heq
  exact card_edgeFinset_completeBipartiteOn_of_disjoint hdisj

private lemma induced_bipartite_of_posDegree_completeBipartite {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α c : ℝ}
    (hα0 : 0 < α) (hc_pos : 0 < c) (hc3 : c ^ 3 = α) (hc_lt : c < 1 / 46)
    (hρ2 : (1 / 4 - α) * (Fintype.card V : ℝ) ^ 2 ≤ G.adjSpectralRadius ^ 2)
    (hHcb : (G.induce {v : V | 0 < G.degree v}).IsCompleteBipartite)
    (hH_ρ : (G.induce {v : V | 0 < G.degree v}).adjSpectralRadius = G.adjSpectralRadius) :
    ∃ S : Finset V,
      (G.induce (S : Set V)).IsBipartite ∧
      (S.card : ℝ) ≥ (1 - c) * (Fintype.card V : ℝ) ∧
      ((G.induce (S : Set V)).minDegree : ℝ) ≥
        (1 / 2 - 4 * c) * (Fintype.card V : ℝ) := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  let S : Finset V := Finset.univ.filter fun v ↦ 0 < G.degree v
  have hS_coe : (S : Set V) = {v : V | 0 < G.degree v} := by
    ext v; simp [S]
  let H : SimpleGraph {v : V | 0 < G.degree v} := G.induce {v : V | 0 < G.degree v}
  obtain ⟨A, B, hAB_disj, hAB_union, hA_ne, hB_ne, hAB_adj⟩ :=
    (isCompleteBipartite_iff_exists_finset H).mp hHcb
  have hcard_S : #S = #A + #B := by
    have h1 : #S = Fintype.card {v : V | 0 < G.degree v} := by
      dsimp only [S]
      exact (Fintype.card_of_subtype (Finset.univ.filter fun v ↦ 0 < G.degree v)
        (fun v ↦ by simp)).symm
    rw [h1, ← Finset.card_univ, ← hAB_union, Finset.card_union_of_disjoint hAB_disj]
  have hS_le_n : (#A : ℝ) + (#B : ℝ) ≤ n := by
    have h1 : #A + #B ≤ Fintype.card V := hcard_S ▸ Finset.card_le_univ S
    have h1R : ((#A + #B : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h1
    simpa [n] using h1R
  have hAB_mul : (#A : ℝ) * (#B : ℝ) = G.adjSpectralRadius ^ 2 := by
    have h1 : #H.edgeFinset = #A * #B :=
      card_edgeFinset_eq_mul_of_isCompleteBipartite hAB_disj hAB_adj
    have h2 : H.adjSpectralRadius ^ 2 = (#H.edgeFinset : ℝ) :=
      hHcb.adjSpectralRadius_sq_eq_card_edgeFinset
    rw [hH_ρ, h1, Nat.cast_mul] at h2
    exact h2.symm
  have hAB_ge : (1 / 4 - α) * n ^ 2 ≤ (#A : ℝ) * (#B : ℝ) := hAB_mul.symm ▸ hρ2
  have hS_card_ge : (1 - c) * n ≤ (#S : ℝ) := by
    have hsum_sq : (1 - 4 * α) * n ^ 2 ≤ ((#A : ℝ) + (#B : ℝ)) ^ 2 := by
      have hdiff_nn : 0 ≤ ((#A : ℝ) - (#B : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    have h14_sq : ((1 - 4 * α) * n) ^ 2 ≤ (1 - 4 * α) * n ^ 2 := by
      have hfact : (1 - 4 * α) * n ^ 2 - ((1 - 4 * α) * n) ^ 2 =
          4 * α * (1 - 4 * α) * n ^ 2 := by ring
      have hc4 : 4 * α < 1 := by
        have : c ^ 3 < 1 / 4 := by
          have : c ^ 3 < (1 / 46 : ℝ) ^ 3 := pow_lt_pow_left₀ hc_lt hc_pos.le (by norm_num)
          linarith [show (1 / 46 : ℝ) ^ 3 < 1 / 4 by norm_num]
        linarith
      have hpos : 0 ≤ 4 * α * (1 - 4 * α) * n ^ 2 := by positivity
      linarith
    have hsum_ge : (1 - 4 * α) * n ≤ (#A : ℝ) + (#B : ℝ) := by
      have hnn : 0 ≤ (#A : ℝ) + (#B : ℝ) := by positivity
      nlinarith [h14_sq.trans hsum_sq]
    have h4α_le : 4 * α ≤ c := by
      have h4c2 : 4 * c ^ 2 ≤ 1 := by nlinarith
      nlinarith [hc3]
    have hScast : (#S : ℝ) = (#A : ℝ) + (#B : ℝ) := by exact_mod_cast hcard_S
    rw [hScast]
    nlinarith
  have hpart_ge : ∀ x y : ℝ, 0 ≤ x → x + y ≤ n → (1 / 4 - α) * n ^ 2 ≤ x * y →
      (1 / 2 - 4 * c) * n ≤ x := by
    intro x y hx_nn hxy hprod
    have h1 : x * y ≤ x * (n - x) := mul_le_mul_of_nonneg_left (by linarith) hx_nn
    have h2 : (x - n / 2) ^ 2 ≤ α * n ^ 2 := by
      have hid : (x - n / 2) ^ 2 = n ^ 2 / 4 - x * (n - x) := by ring
      linarith
    have hα_le : α ≤ 16 * c ^ 2 := by
      have hc2_nn : 0 ≤ c ^ 2 := sq_nonneg c
      have hc_le16 : c ≤ 16 := by linarith
      calc α = c ^ 3 := hc3.symm
        _ = c * c ^ 2 := by ring
        _ ≤ 16 * c ^ 2 := mul_le_mul_of_nonneg_right hc_le16 hc2_nn
    have hsq : (x - n / 2) ^ 2 ≤ (4 * c * n) ^ 2 := by
      have hn2_nn : 0 ≤ n ^ 2 := sq_nonneg n
      have h3 : α * n ^ 2 ≤ 16 * c ^ 2 * n ^ 2 := mul_le_mul_of_nonneg_right hα_le hn2_nn
      have h4 : 16 * c ^ 2 * n ^ 2 = (4 * c * n) ^ 2 := by ring
      linarith
    have hbound : 0 ≤ 4 * c * n := by positivity
    have habs := abs_le_of_sq_le_sq' hsq hbound
    linarith [habs.1]
  have hA_ge : (1 / 2 - 4 * c) * n ≤ (#A : ℝ) :=
    hpart_ge (#A : ℝ) (#B : ℝ) (Nat.cast_nonneg _) hS_le_n hAB_ge
  have hB_ge : (1 / 2 - 4 * c) * n ≤ (#B : ℝ) :=
    hpart_ge (#B : ℝ) (#A : ℝ) (Nat.cast_nonneg _) (by linarith) (by linarith)
  let iso : G.induce (S : Set V) ≃g H := {
    toFun := fun u ↦ ⟨u.1, hS_coe ▸ u.2⟩
    invFun := fun u ↦ ⟨u.1, hS_coe.symm ▸ u.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := Iff.rfl }
  have hSbip : (G.induce (S : Set V)).IsBipartite :=
    (iso.isCompleteBipartite_iff.mpr hHcb).isBipartite
  have hS_ne : Nonempty (S : Set V) := by
    obtain ⟨a, _⟩ := hA_ne
    exact ⟨⟨a.1, hS_coe.symm ▸ a.2⟩⟩
  obtain ⟨v, hv⟩ := (G.induce (S : Set V)).exists_minimal_degree_vertex
  have hdeg_v : (G.induce (S : Set V)).degree v = H.degree (iso v) :=
    (iso.degree_eq v).symm
  have hHdeg_mem : H.degree (iso v) = #B ∨ H.degree (iso v) = #A := by
    rcases Finset.mem_union.mp (hAB_union ▸ Finset.mem_univ (iso v)) with hvA | hvB
    · left
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext w
      rw [mem_neighborFinset, hAB_adj]
      have hvB : iso v ∉ B := Finset.disjoint_left.mp hAB_disj hvA
      simp [hvA, hvB]
    · right
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext w
      rw [mem_neighborFinset, hAB_adj]
      have hvA : iso v ∉ A := Finset.disjoint_right.mp hAB_disj hvB
      simp [hvA, hvB]
  have hmin_ge : (1 / 2 - 4 * c) * n ≤ ((G.induce (S : Set V)).minDegree : ℝ) := by
    rw [hv, hdeg_v]
    rcases hHdeg_mem with hB_eq | hA_eq
    · rw [hB_eq]; exact hB_ge
    · rw [hA_eq]; exact hA_ge
  exact ⟨S, hSbip, hS_card_ge, hmin_ge⟩

/-- **Direct spectral Bollobás–Nikiforov stability**: for `0 < α < 10⁻⁵`, every `n`-vertex graph `G`
with `G.adjSpectralRadius ≥ (1 / 2 - α) * n` either has book size strictly larger than
`(1 / 6 - 2 * α^(1/3)) * n`, or contains an induced bipartite subgraph `H` on at least
`(1 - α^(1/3)) * n` vertices with minimum degree at least `(1 / 2 - 4 * α^(1/3)) * n`. -/
theorem spectral_book_or_induced_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < (10 : ℝ) ^ (-5 : ℤ))
    (hρ : (1 / 2 - α) * (Fintype.card V : ℝ) ≤ G.adjSpectralRadius) :
    (G.bookSize : ℝ) > (1 / 6 - 2 * α ^ ((1 : ℝ) / 3)) * (Fintype.card V : ℝ) ∨
      ∃ S : Finset V,
        (G.induce (S : Set V)).IsBipartite ∧
        (S.card : ℝ) ≥ (1 - α ^ ((1 : ℝ) / 3)) * (Fintype.card V : ℝ) ∧
        ((G.induce (S : Set V)).minDegree : ℝ) ≥
          (1 / 2 - 4 * α ^ ((1 : ℝ) / 3)) * (Fintype.card V : ℝ) := by
  set c : ℝ := α ^ ((1 : ℝ) / 3)
  by_cases hn0 : Fintype.card V = 0
  · refine Or.inr ⟨∅, ?_, ?_, ?_⟩
    · have hempty : IsEmpty ((∅ : Finset V) : Set V) := ⟨fun x ↦ Finset.notMem_empty x.1 x.2⟩
      exact ⟨⟨isEmptyElim, fun {u} ↦ isEmptyElim u⟩⟩
    · simp [hn0]
    · simp [hn0]
  have hn_pos : 0 < Fintype.card V := Nat.pos_of_ne_zero hn0
  set n : ℝ := (Fintype.card V : ℝ)
  have hnR_pos : 0 < n := Nat.cast_pos.mpr hn_pos
  have hα_lt : α < 1 / 100000 := by
    have hpow : (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 := by norm_num
    rw [hpow] at hα1
    exact hα1
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hα0 _
  have hc3 : c ^ 3 = α := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα0.le]
    norm_num
  have hc_lt : c < 1 / 46 := by
    by_contra hc_ge
    push Not at hc_ge
    have hpow3 : (1 / 46 : ℝ) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by norm_num) hc_ge 3
    rw [hc3] at hpow3
    linarith
  have hρ_pos : 0 < G.adjSpectralRadius := by
    have h1 : 0 < (1 / 2 - α) * n := mul_pos (by linarith) hnR_pos
    linarith
  have hρ2 : (1 / 4 - α) * n ^ 2 ≤ G.adjSpectralRadius ^ 2 := by
    have h1 : ((1 / 2 - α) * n) ^ 2 ≤ G.adjSpectralRadius ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hnR_pos.le) hρ 2
    have h2 : (1 / 4 - α) * n ^ 2 ≤ ((1 / 2 - α) * n) ^ 2 := by
      have hα2 : 0 ≤ α ^ 2 * n ^ 2 := by positivity
      linarith [show ((1 / 2 - α) * n) ^ 2 = (1 / 4 - α) * n ^ 2 + α ^ 2 * n ^ 2 by ring]
    exact h2.trans h1
  by_cases hm : G.adjSpectralRadius ^ 2 < (#G.edgeFinset : ℝ)
  · exact bollobas_nikiforov_book_stability G hα0 hα1 (by linarith)
  push Not at hm
  let H : SimpleGraph {v : V | 0 < G.degree v} := G.induce {v : V | 0 < G.degree v}
  have hH_ρ : H.adjSpectralRadius = G.adjSpectralRadius :=
    adjSpectralRadius_induce_posDegree_eq G
  have hH_m : #H.edgeFinset = #G.edgeFinset :=
    card_edgeFinset_induce_posDegree_eq G
  have hH_bk : H.bookSize = G.bookSize :=
    bookSize_induce_posDegree_eq G
  have hH_deg : ∀ v : {v : V | 0 < G.degree v}, 0 < H.degree v :=
    degree_induce_posDegree_pos G
  by_cases hHcb : H.IsCompleteBipartite
  · exact Or.inr
      (induced_bipartite_of_posDegree_completeBipartite G hα0 hc_pos hc3 hc_lt hρ2 hHcb hH_ρ)
  · left
    have hH_ρ_pos : 0 < H.adjSpectralRadius := hH_ρ.symm ▸ hρ_pos
    have hH_le : (#H.edgeFinset : ℝ) ≤ H.adjSpectralRadius ^ 2 := by
      rw [hH_m, hH_ρ]; exact hm
    have hbk_ge : H.adjSpectralRadius / 3 ≤ (H.bookSize : ℝ) :=
      bookSize_ge_third_adjSpectralRadius_of_posDegree hH_deg hH_ρ_pos hH_le hHcb
    rw [hH_ρ, hH_bk] at hbk_ge
    have hα_lt_6c : α < 6 * c := by
      have hc2_lt : c ^ 2 < 6 := by nlinarith
      calc α = c ^ 2 * c := by rw [← hc3]; ring
        _ < 6 * c := mul_lt_mul_of_pos_right hc2_lt hc_pos
    have h1 : (1 / 6 - 2 * c) * n < (1 / 2 - α) * n / 3 := by
      have hdiff : (1 / 2 - α) * n / 3 - (1 / 6 - 2 * c) * n = ((6 * c - α) / 3) * n := by ring
      have hpos : 0 < ((6 * c - α) / 3) * n := mul_pos (by linarith) hnR_pos
      linarith
    have h2 : (1 / 2 - α) * n / 3 ≤ G.adjSpectralRadius / 3 := by linarith
    exact h1.trans_le (h2.trans hbk_ge)

end DirectSpectralStability

/-! ### 2. Vertex-Spectral Edit-Distance Stability (`thm:edit-distance`) -/

section VertexSpectralStability

private lemma exists_balanced_bipartition_of_parts {V : Type*} [Fintype V] [DecidableEq V]
    {X Y : Finset V} {θ : ℝ} (hθ : 0 ≤ θ)
    (hXY : Disjoint X Y)
    (hX_ge : (1 / 2 - 4 * θ) * (Fintype.card V : ℝ) ≤ (#X : ℝ))
    (hX_le : (#X : ℝ) ≤ (1 / 2 + 4 * θ) * (Fintype.card V : ℝ)) :
    ∃ X' Y' : Finset V,
      Disjoint X' Y' ∧ X' ∪ Y' = Finset.univ ∧
      #X' = Fintype.card V / 2 ∧ #Y' = (Fintype.card V + 1) / 2 ∧
      ((#(X \ X') + #(Y \ Y') : ℕ) : ℝ) ≤ 8 * θ * (Fintype.card V : ℝ) := by
  set nNat := Fintype.card V
  set n : ℝ := (nNat : ℝ)
  set p := nNat / 2
  have hp_le : p ≤ nNat := Nat.div_le_self nNat 2
  have hY'_card : ∀ X' : Finset V, #X' = p → #(Finset.univ \ X') = (nNat + 1) / 2 := fun X' hX' ↦ by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X'), Finset.card_univ, hX']
    omega
  by_cases hXp : p ≤ #X
  · obtain ⟨X', hX'sub, hX'card⟩ := Finset.exists_subset_card_eq hXp
    let Y' := Finset.univ \ X'
    have hdisj' : Disjoint X' Y' := Finset.disjoint_sdiff
    have hunion' : X' ∪ Y' = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ X')
    have hYsub : Y ⊆ Y' := by
      intro y hy
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyX' ↦
        Finset.disjoint_right.mp hXY hy (hX'sub hyX')⟩
    have hYsdiff : Y \ Y' = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hYsub
    have hXsdiff : #(X \ X') = #X - p := by
      rw [Finset.card_sdiff_of_subset hX'sub, hX'card]
    have hp_ge : (n - 1) / 2 ≤ (p : ℝ) := by
      have h2p : nNat ≤ 2 * p + 1 := by omega
      have h2pR : (nNat : ℝ) ≤ ((2 * p + 1 : ℕ) : ℝ) := by exact_mod_cast h2p
      push_cast at h2pR
      dsimp only [n]
      linarith
    have hdiff_le : ((#X - p : ℕ) : ℝ) ≤ 8 * θ * n := by
      have hsub_real : ((#X - p : ℕ) : ℝ) = (#X : ℝ) - (p : ℝ) := Nat.cast_sub hXp
      by_cases hhalf : (1 / 2 : ℝ) ≤ 4 * θ * n
      · linarith
      · push Not at hhalf
        have hlt1 : ((#X - p : ℕ) : ℝ) < 1 := by linarith
        have h0 : #X - p = 0 := by
          have : #X - p < 1 := by exact_mod_cast hlt1
          omega
        rw [h0, Nat.cast_zero]
        positivity
    refine ⟨X', Y', hdisj', hunion', hX'card, hY'_card X' hX'card, ?_⟩
    rw [hYsdiff, Finset.card_empty, add_zero, hXsdiff]
    exact hdiff_le
  · push Not at hXp
    have hcompl_ge : p - #X ≤ #(Finset.univ \ X) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ]
      omega
    obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq hcompl_ge
    have hXZ_disj : Disjoint X Z :=
      Finset.disjoint_sdiff.mono_right hZsub
    let X' := X ∪ Z
    let Y' := Finset.univ \ X'
    have hX'card : #X' = p := by
      rw [Finset.card_union_of_disjoint hXZ_disj, hZcard]
      omega
    have hdisj' : Disjoint X' Y' := Finset.disjoint_sdiff
    have hunion' : X' ∪ Y' = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ X')
    have hXsdiff : X \ X' = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left
    have hYsdiff_sub : Y \ Y' ⊆ Z := by
      intro y hy
      rw [Finset.mem_sdiff] at hy
      have hyX' : y ∈ X' := by
        by_contra hnot
        exact hy.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hnot⟩)
      exact (Finset.mem_union.mp hyX').resolve_left (Finset.disjoint_right.mp hXY hy.1)
    have hYsdiff_le : #(Y \ Y') ≤ p - #X := (Finset.card_le_card hYsdiff_sub).trans hZcard.le
    have hp_le_half : (p : ℝ) ≤ n / 2 := by
      have h2p : 2 * p ≤ nNat := by omega
      have h2pR : ((2 * p : ℕ) : ℝ) ≤ (nNat : ℝ) := by exact_mod_cast h2p
      push_cast at h2pR
      dsimp only [n]
      linarith
    have hdiff_le : (#(Y \ Y') : ℝ) ≤ 8 * θ * n := by
      have h1 : (#(Y \ Y') : ℝ) ≤ ((p - #X : ℕ) : ℝ) := by exact_mod_cast hYsdiff_le
      have h2 : ((p - #X : ℕ) : ℝ) = (p : ℝ) - (#X : ℝ) := Nat.cast_sub hXp.le
      have hnn : 0 ≤ θ * n := by positivity
      linarith
    refine ⟨X', Y', hdisj', hunion', hX'card, hY'_card X' hX'card, ?_⟩
    rw [hXsdiff, Finset.card_empty, zero_add]
    exact hdiff_le

private lemma edgeEditDist_completeBipartiteOn_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S X Y X' Y' : Finset V} {θ : ℝ}
    (hXY_union : X ∪ Y = S)
    (hX_indep : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) (hY_indep : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v)
    (hXY'_disj : Disjoint X' Y') (hXY'_union : X' ∪ Y' = Finset.univ)
    (hX'_card : #X' = Fintype.card V / 2) (hY'_card : #Y' = (Fintype.card V + 1) / 2)
    (hR_le : (#(Finset.univ \ S) : ℝ) ≤ θ * (Fintype.card V : ℝ))
    (hdiff_le : ((#(X \ X') + #(Y \ Y') : ℕ) : ℝ) ≤ 8 * θ * (Fintype.card V : ℝ))
    (hM_le : (#((X ×ˢ Y).filter fun p ↦ ¬ G.Adj p.1 p.2) : ℝ) ≤
      8 * θ * (Fintype.card V : ℝ) ^ 2) :
    ∃ K : SimpleGraph V, ∃ _ : DecidableRel K.Adj,
      Nonempty (K ≃g turanGraph (Fintype.card V) 2) ∧
      (edgeEditDist G K : ℝ) ≤ 17 * θ * (Fintype.card V : ℝ) ^ 2 := by
  set nNat := Fintype.card V
  set n : ℝ := (nNat : ℝ)
  let R : Finset V := Finset.univ \ S
  let M : Finset (V × V) := (X ×ˢ Y).filter fun p ↦ ¬ G.Adj p.1 p.2
  let B : Finset V := R ∪ (X \ X') ∪ (Y \ Y')
  have hB_le : (#B : ℝ) ≤ 9 * θ * n := by
    have h1 : #B ≤ #R + (#(X \ X') + #(Y \ Y')) := by
      calc #B ≤ #(R ∪ (X \ X')) + #(Y \ Y') := Finset.card_union_le _ _
        _ ≤ (#R + #(X \ X')) + #(Y \ Y') := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ = #R + (#(X \ X') + #(Y \ Y')) := Nat.add_assoc _ _ _
    have h1R : (#B : ℝ) ≤ (#R : ℝ) + ((#(X \ X') + #(Y \ Y') : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  let K : SimpleGraph V := completeBipartiteOn X' Y'
  refine ⟨K, inferInstance,
    iso_turanGraph_two_of_completeBipartiteOn hXY'_disj hXY'_union hX'_card hY'_card, ?_⟩
  let D : Finset (Sym2 V) := symmDiff G.edgeFinset K.edgeFinset
  let E₁ : Finset (Sym2 V) := D.filter fun e ↦ ∃ w ∈ B, w ∈ e
  let E₂ : Finset (Sym2 V) := D.filter fun e ↦ ¬ ∃ w ∈ B, w ∈ e
  have hD_split : edgeEditDist G K = #E₁ + #E₂ := by
    rw [edgeEditDist_def]
    exact (Finset.card_filter_add_card_filter_not (s := D) (fun e ↦ ∃ w ∈ B, w ∈ e)).symm
  have hE₁_le : #E₁ ≤ #B * nNat := by
    have hsub : E₁ ⊆ (B ×ˢ (Finset.univ : Finset V)).image fun p ↦ s(p.1, p.2) := by
      intro e he; obtain ⟨_, w, hwB, hwe⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with | _ u v =>
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact Finset.mem_image.mpr ⟨(w, v), Finset.mem_product.mpr ⟨hwB, Finset.mem_univ v⟩, rfl⟩
      · exact Finset.mem_image.mpr
          ⟨(w, u), Finset.mem_product.mpr ⟨hwB, Finset.mem_univ u⟩, Sym2.eq_swap⟩
    calc #E₁ ≤ #((B ×ˢ (Finset.univ : Finset V)).image fun p ↦ s(p.1, p.2)) :=
          Finset.card_le_card hsub
      _ ≤ #(B ×ˢ (Finset.univ : Finset V)) := Finset.card_image_le
      _ = #B * nNat := by rw [Finset.card_product, Finset.card_univ]
  have hE₂_le : #E₂ ≤ #M := by
    have hsub : E₂ ⊆ M.image fun p ↦ s(p.1, p.2) := by
      intro e he; obtain ⟨heD, hnoB⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with | _ u v =>
      have hu_notB : u ∉ B := fun huB ↦ hnoB ⟨u, huB, Sym2.mem_mk_left u v⟩
      have hv_notB : v ∉ B := fun hvB ↦ hnoB ⟨v, hvB, Sym2.mem_mk_right u v⟩
      have huS : u ∈ S := by
        by_contra huS'
        exact hu_notB (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS'⟩)))
      have hvS : v ∈ S := by
        by_contra hvS'
        exact hv_notB (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS'⟩)))
      have hmemX' : ∀ z, z ∉ B → z ∈ X → z ∈ X' := fun z hzB hzX ↦ by
        by_contra hzX'
        exact hzB (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨hzX, hzX'⟩)))
      have hmemY' : ∀ z, z ∉ B → z ∈ Y → z ∈ Y' := fun z hzB hzY ↦ by
        by_contra hzY'
        exact hzB (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzY, hzY'⟩))
      rw [Finset.mem_symmDiff, mem_edgeFinset, mem_edgeFinset, mem_edgeSet, mem_edgeSet] at heD
      rcases Finset.mem_union.mp (hXY_union.symm ▸ huS) with huX | huY <;>
        rcases Finset.mem_union.mp (hXY_union.symm ▸ hvS) with hvX | hvY
      · exfalso
        have hnoG : ¬ G.Adj u v := hX_indep u huX v hvX
        have hnoK : ¬ K.Adj u v := by
          rw [completeBipartiteOn_adj_of_disjoint hXY'_disj]
          rintro (⟨_, hvY'⟩ | ⟨huY', _⟩)
          · exact Finset.disjoint_left.mp hXY'_disj (hmemX' v hv_notB hvX) hvY'
          · exact Finset.disjoint_left.mp hXY'_disj (hmemX' u hu_notB huX) huY'
        exact heD.elim (fun h ↦ hnoG h.1) (fun h ↦ hnoK h.1)
      · have hK : K.Adj u v :=
          (completeBipartiteOn_adj_of_disjoint hXY'_disj).mpr
            (Or.inl ⟨hmemX' u hu_notB huX, hmemY' v hv_notB hvY⟩)
        have hnoG : ¬ G.Adj u v := heD.elim (fun h ↦ absurd hK h.2) (fun h ↦ h.2)
        exact Finset.mem_image.mpr
          ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huX, hvY⟩, hnoG⟩, rfl⟩
      · have hK : K.Adj u v :=
          (completeBipartiteOn_adj_of_disjoint hXY'_disj).mpr
            (Or.inr ⟨hmemY' u hu_notB huY, hmemX' v hv_notB hvX⟩)
        have hnoG : ¬ G.Adj v u := fun h ↦
          heD.elim (fun h' ↦ h'.2 hK) (fun h' ↦ h'.2 h.symm)
        exact Finset.mem_image.mpr
          ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvX, huY⟩, hnoG⟩, Sym2.eq_swap⟩
      · exfalso
        have hnoG : ¬ G.Adj u v := hY_indep u huY v hvY
        have hnoK : ¬ K.Adj u v := by
          rw [completeBipartiteOn_adj_of_disjoint hXY'_disj]
          rintro (⟨huX', _⟩ | ⟨_, hvX'⟩)
          · exact Finset.disjoint_left.mp hXY'_disj huX' (hmemY' u hu_notB huY)
          · exact Finset.disjoint_left.mp hXY'_disj hvX' (hmemY' v hv_notB hvY)
        exact heD.elim (fun h ↦ hnoG h.1) (fun h ↦ hnoK h.1)
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hE₁_real : (#E₁ : ℝ) ≤ 9 * θ * n ^ 2 := by
    have h1 : (#E₁ : ℝ) ≤ (#B : ℝ) * (nNat : ℝ) := by exact_mod_cast hE₁_le
    change (#E₁ : ℝ) ≤ (#B : ℝ) * n at h1
    nlinarith [hB_le, (Nat.cast_nonneg nNat : 0 ≤ n)]
  have hE₂_real : (#E₂ : ℝ) ≤ 8 * θ * n ^ 2 :=
    le_trans (by exact_mod_cast hE₂_le) hM_le
  have hdist_real : (edgeEditDist G K : ℝ) = (#E₁ : ℝ) + (#E₂ : ℝ) := by exact_mod_cast hD_split
  linarith

private lemma edgeEditDist_le_of_induced_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {θ : ℝ} (hθ : 0 ≤ θ)
    (hSbip : (G.induce (S : Set V)).IsBipartite)
    (hScard : (1 - θ) * (Fintype.card V : ℝ) ≤ (#S : ℝ))
    (hSdeg : (1 / 2 - 4 * θ) * (Fintype.card V : ℝ) ≤ ((G.induce (S : Set V)).minDegree : ℝ))
    (h100 : θ ≤ 1 / 100) :
    ∃ K : SimpleGraph V, ∃ _ : DecidableRel K.Adj,
      Nonempty (K ≃g turanGraph (Fintype.card V) 2) ∧
      (edgeEditDist G K : ℝ) ≤ 17 * θ * (Fintype.card V : ℝ) ^ 2 := by
  by_cases hn0 : Fintype.card V = 0
  · refine ⟨⊥, inferInstance, ?_, ?_⟩
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
      exact ⟨{ toEquiv := Fintype.equivFinOfCardEq rfl, map_rel_iff' := fun {a} ↦ isEmptyElim a }⟩
    · have he : IsEmpty (Sym2 V) :=
        ⟨fun e ↦ e.ind (fun a _ ↦ (Fintype.card_eq_zero_iff.mp hn0).false a)⟩
      rw [edgeEditDist_def, Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)]
      simp [hn0]
  have hn_pos : 0 < Fintype.card V := Nat.pos_of_ne_zero hn0
  set nNat := Fintype.card V
  set n : ℝ := (nNat : ℝ)
  have hnR_pos : 0 < n := Nat.cast_pos.mpr hn_pos
  obtain ⟨c⟩ := hSbip
  let X : Finset V := S.filter fun v ↦ if hv : v ∈ S then c ⟨v, hv⟩ = 0 else False
  let Y : Finset V := S.filter fun v ↦ if hv : v ∈ S then c ⟨v, hv⟩ = 1 else False
  have hX_sub : X ⊆ S := Finset.filter_subset _ _
  have hY_sub : Y ⊆ S := Finset.filter_subset _ _
  have hmem_X : ∀ {v : V} (hv : v ∈ S), v ∈ X ↔ c ⟨v, hv⟩ = 0 := fun hv ↦ by simp [X, hv]
  have hmem_Y : ∀ {v : V} (hv : v ∈ S), v ∈ Y ↔ c ⟨v, hv⟩ = 1 := fun hv ↦ by simp [Y, hv]
  have hXY_disj : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro v hvX hvY
    have hvS : v ∈ S := hX_sub hvX
    have h0 : c ⟨v, hvS⟩ = 0 := (hmem_X hvS).mp hvX
    have h1 : c ⟨v, hvS⟩ = 1 := (hmem_Y hvS).mp hvY
    omega
  have hXY_union : X ∪ Y = S := by
    ext v; simp only [Finset.mem_union]
    refine ⟨fun h ↦ h.elim (fun hx ↦ hX_sub hx) (fun hy ↦ hY_sub hy), fun hvS ↦ ?_⟩
    rw [hmem_X hvS, hmem_Y hvS]; omega
  have hX_indep : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v := fun u hu v hv huv ↦
    c.valid (show (G.induce (S : Set V)).Adj ⟨u, hX_sub hu⟩ ⟨v, hX_sub hv⟩ from huv)
      (((hmem_X (hX_sub hu)).mp hu).trans ((hmem_X (hX_sub hv)).mp hv).symm)
  have hY_indep : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v := fun u hu v hv huv ↦
    c.valid (show (G.induce (S : Set V)).Adj ⟨u, hY_sub hu⟩ ⟨v, hY_sub hv⟩ from huv)
      (((hmem_Y (hY_sub hu)).mp hu).trans ((hmem_Y (hY_sub hv)).mp hv).symm)
  have hdeg_in_S : ∀ u ∈ S, (1 / 2 - 4 * θ) * n ≤ (#(G.neighborFinset u ∩ S) : ℝ) := fun u hu ↦ by
    have hmin_le : (G.induce (S : Set V)).minDegree ≤ (G.induce (S : Set V)).degree ⟨u, hu⟩ :=
      (G.induce (S : Set V)).minDegree_le_degree ⟨u, hu⟩
    have hdeg_eq : (G.induce (S : Set V)).degree ⟨u, hu⟩ = #(G.neighborFinset u ∩ S) :=
      SimpleGraph.degree_induce_eq G S ⟨u, hu⟩
    have hmin_leR : ((G.induce (S : Set V)).minDegree : ℝ) ≤
        (#(G.neighborFinset u ∩ S) : ℝ) := by rw [← hdeg_eq]; exact_mod_cast hmin_le
    exact hSdeg.trans hmin_leR
  have hX_nbr_eq : ∀ x ∈ X, G.neighborFinset x ∩ S = G.neighborFinset x ∩ Y := by
    intro x hx; ext w; simp only [Finset.mem_inter, mem_neighborFinset]
    refine ⟨fun ⟨hxw, hwS⟩ ↦ ⟨hxw, ?_⟩, fun ⟨hxw, hwY⟩ ↦ ⟨hxw, hY_sub hwY⟩⟩
    rcases Finset.mem_union.mp (hXY_union.symm ▸ hwS) with hwX | hwY
    · exact absurd hxw (hX_indep x hx w hwX)
    · exact hwY
  have hY_nbr_eq : ∀ y ∈ Y, G.neighborFinset y ∩ S = G.neighborFinset y ∩ X := by
    intro y hy; ext w; simp only [Finset.mem_inter, mem_neighborFinset]
    refine ⟨fun ⟨hyw, hwS⟩ ↦ ⟨hyw, ?_⟩, fun ⟨hyw, hwX⟩ ↦ ⟨hyw, hX_sub hwX⟩⟩
    rcases Finset.mem_union.mp (hXY_union.symm ▸ hwS) with hwX | hwY
    · exact hwX
    · exact absurd hyw (hY_indep y hy w hwY)
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast (by nlinarith : (0 : ℝ) < (#S : ℝ))
  have hX_ge_of_Y : Y.Nonempty → (1 / 2 - 4 * θ) * n ≤ (#X : ℝ) := fun ⟨y, hy⟩ ↦ by
    have h1 : (1 / 2 - 4 * θ) * n ≤ (#(G.neighborFinset y ∩ X) : ℝ) := by
      rw [← hY_nbr_eq y hy]; exact hdeg_in_S y (hY_sub hy)
    have h2 : (#(G.neighborFinset y ∩ X) : ℝ) ≤ (#X : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
    exact h1.trans h2
  have hY_ge_of_X : X.Nonempty → (1 / 2 - 4 * θ) * n ≤ (#Y : ℝ) := fun ⟨x, hx⟩ ↦ by
    have h1 : (1 / 2 - 4 * θ) * n ≤ (#(G.neighborFinset x ∩ Y) : ℝ) := by
      rw [← hX_nbr_eq x hx]; exact hdeg_in_S x (hX_sub hx)
    have h2 : (#(G.neighborFinset x ∩ Y) : ℝ) ≤ (#Y : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
    exact h1.trans h2
  have hXY_ge : (1 / 2 - 4 * θ) * n ≤ (#X : ℝ) ∧ (1 / 2 - 4 * θ) * n ≤ (#Y : ℝ) := by
    obtain ⟨u, huS⟩ := hS_ne
    rcases Finset.mem_union.mp (hXY_union.symm ▸ huS) with huX | huY
    · have hY_ge := hY_ge_of_X ⟨u, huX⟩
      have hY_ne : Y.Nonempty := by
        rw [← Finset.card_pos]; exact_mod_cast (by nlinarith : (0 : ℝ) < (#Y : ℝ))
      exact ⟨hX_ge_of_Y hY_ne, hY_ge⟩
    · have hX_ge := hX_ge_of_Y ⟨u, huY⟩
      have hX_ne : X.Nonempty := by
        rw [← Finset.card_pos]; exact_mod_cast (by nlinarith : (0 : ℝ) < (#X : ℝ))
      exact ⟨hX_ge, hY_ge_of_X hX_ne⟩
  have hXY_sum_le : (#X : ℝ) + (#Y : ℝ) ≤ n := by
    have h1 : #X + #Y = #S := by rw [← Finset.card_union_of_disjoint hXY_disj, hXY_union]
    have h2 : #X + #Y ≤ nNat := h1.trans_le (Finset.card_le_univ S)
    simpa [n] using (Nat.cast_le (α := ℝ).mpr h2)
  have hX_le : (#X : ℝ) ≤ (1 / 2 + 4 * θ) * n := by linarith [hXY_ge.2]
  have hM_le : (#((X ×ˢ Y).filter fun p ↦ ¬ G.Adj p.1 p.2) : ℝ) ≤ 8 * θ * n ^ 2 := by
    have hM_sum : #((X ×ˢ Y).filter fun p ↦ ¬ G.Adj p.1 p.2) =
        ∑ x ∈ X, #(Y \ G.neighborFinset x) := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsub : Y \ G.neighborFinset x = Y.filter (fun y ↦ ¬ G.Adj x y) := by
        ext y; simp [mem_neighborFinset]
      rw [hsub, Finset.card_filter]
    have hrow : ∀ x ∈ X, (#(Y \ G.neighborFinset x) : ℝ) ≤ 8 * θ * n := fun x hx ↦ by
      have hcard_eq : #(Y \ G.neighborFinset x) + #(G.neighborFinset x ∩ Y) = #Y := by
        rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter]
      have hcard_real : (#(Y \ G.neighborFinset x) : ℝ) +
          (#(G.neighborFinset x ∩ Y) : ℝ) = (#Y : ℝ) := by exact_mod_cast hcard_eq
      have hdeg_x : (1 / 2 - 4 * θ) * n ≤ (#(G.neighborFinset x ∩ Y) : ℝ) := by
        rw [← hX_nbr_eq x hx]; exact hdeg_in_S x (hX_sub hx)
      linarith [hXY_ge.1]
    have hsum_le : (#((X ×ˢ Y).filter fun p ↦ ¬ G.Adj p.1 p.2) : ℝ) ≤
        (#X : ℝ) * (8 * θ * n) := by
      rw [hM_sum, Nat.cast_sum]
      calc ∑ x ∈ X, (#(Y \ G.neighborFinset x) : ℝ)
          ≤ ∑ _x ∈ X, (8 * θ * n) := Finset.sum_le_sum hrow
        _ = (#X : ℝ) * (8 * θ * n) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hX_le_n : (#X : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_univ X)
    have h8_nn : 0 ≤ 8 * θ * n := by positivity
    calc (#((X ×ˢ Y).filter fun p ↦ ¬ G.Adj p.1 p.2) : ℝ)
        ≤ (#X : ℝ) * (8 * θ * n) := hsum_le
      _ ≤ n * (8 * θ * n) := mul_le_mul_of_nonneg_right hX_le_n h8_nn
      _ = 8 * θ * n ^ 2 := by ring
  obtain ⟨X', Y', hXY'_disj, hXY'_union, hX'_card, hY'_card, hdiff_le⟩ :=
    exists_balanced_bipartition_of_parts hθ hXY_disj hXY_ge.1 hX_le
  have hR_le : (#(Finset.univ \ S) : ℝ) ≤ θ * n := by
    have hRS : #(Finset.univ \ S) + #S = nNat := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
    have hRS_real : ((#(Finset.univ \ S) + #S : ℕ) : ℝ) = (nNat : ℝ) := by exact_mod_cast hRS
    push_cast at hRS_real; linarith
  exact edgeEditDist_completeBipartiteOn_le G hXY_union hX_indep hY_indep
    hXY'_disj hXY'_union hX'_card hY'_card hR_le hdiff_le hM_le

/-- **Explicit vertex-spectral stability**: for every `ε > 0`, taking
`δ = min (10⁻⁶) ((ε / 17)^3)`, any `n`-vertex graph `G` with `G.adjSpectralRadius ≥ (1 / 2 - δ) * n`
either satisfies `(G.bookSize : ℝ) ≥ (1 / 6 - ε) * n`, or admits a graph `K ≃g turanGraph n 2`
within edge edit distance `ε * n ^ 2` of `G`. -/
theorem vertex_spectral_book_stability_explicit {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε)
    (hρ : (1 / 2 - min ((10 : ℝ) ^ (-6 : ℤ)) ((ε / 17) ^ 3)) * (Fintype.card V : ℝ) ≤
      G.adjSpectralRadius) :
    (1 / 6 - ε) * (Fintype.card V : ℝ) ≤ (G.bookSize : ℝ) ∨
      ∃ K : SimpleGraph V, ∃ _ : DecidableRel K.Adj,
        Nonempty (K ≃g turanGraph (Fintype.card V) 2) ∧
        (edgeEditDist G K : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  by_cases hn0 : Fintype.card V = 0
  · left; simp [hn0]
  have hn_pos : 0 < Fintype.card V := Nat.pos_of_ne_zero hn0
  set n : ℝ := (Fintype.card V : ℝ)
  have hnR_pos : 0 < n := Nat.cast_pos.mpr hn_pos
  set δ : ℝ := min ((10 : ℝ) ^ (-6 : ℤ)) ((ε / 17) ^ 3)
  set θ : ℝ := δ ^ ((1 : ℝ) / 3)
  have h10_6 : (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 := by norm_num
  have h10_5 : (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 := by norm_num
  have hδ0 : 0 < δ := lt_min (by rw [h10_6]; norm_num) (by positivity)
  have hδ_le_10_6 : δ ≤ 1 / 1000000 := (min_le_left _ _).trans_eq h10_6
  have hδ_le_eps : δ ≤ (ε / 17) ^ 3 := min_le_right _ _
  have hδ1 : δ < (10 : ℝ) ^ (-5 : ℤ) := by rw [h10_5]; linarith
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hδ0 _
  have hθ3 : θ ^ 3 = δ := by
    dsimp only [θ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]; norm_num
  have hθ_le_eps : θ ≤ ε / 17 := by
    by_contra hgt; push Not at hgt
    have hpow : (ε / 17) ^ 3 < θ ^ 3 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    linarith [hθ3, hδ_le_eps]
  have hθ_le_100 : θ ≤ 1 / 100 := by
    by_contra hgt; push Not at hgt
    have hpow : (1 / 100 : ℝ) ^ 3 < θ ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    have h100 : (1 / 100 : ℝ) ^ 3 = 1 / 1000000 := by norm_num
    linarith [hθ3, hδ_le_10_6, h100]
  rcases spectral_book_or_induced_bipartite G hδ0 hδ1 hρ with hbk | ⟨S, hSbip, hScard, hSdeg⟩
  · left
    have h2θ : 2 * θ ≤ ε := by linarith
    nlinarith
  · right
    obtain ⟨K, instK, hiso, hdist⟩ :=
      edgeEditDist_le_of_induced_bipartite G hθ_pos.le hSbip hScard hSdeg hθ_le_100
    refine ⟨K, instK, hiso, hdist.trans ?_⟩
    have h17θ : 17 * θ ≤ ε := by linarith
    have hn2_nn : 0 ≤ n ^ 2 := sq_nonneg n
    nlinarith

/-- **Vertex-spectral stability theorem**: for every `ε > 0`, there exists `δ > 0` such that
every `n`-vertex graph `G` with `G.adjSpectralRadius ≥ (1 / 2 - δ) * n` either satisfies
`(G.bookSize : ℝ) ≥ (1 / 6 - ε) * n`, or admits a graph `K ≃g turanGraph n 2` within edge edit
distance `ε * n ^ 2` of `G`. -/
theorem vertex_spectral_book_stability.{u} :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (1 / 2 - δ) * (Fintype.card V : ℝ) ≤ G.adjSpectralRadius →
          (1 / 6 - ε) * (Fintype.card V : ℝ) ≤ (G.bookSize : ℝ) ∨
            ∃ K : SimpleGraph V, ∃ _ : DecidableRel K.Adj,
              Nonempty (K ≃g turanGraph (Fintype.card V) 2) ∧
              (edgeEditDist G K : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  intro ε hε
  refine ⟨min ((10 : ℝ) ^ (-6 : ℤ)) ((ε / 17) ^ 3), lt_min (by norm_num) (by positivity), ?_⟩
  intro V _ _ G _ hρ
  exact vertex_spectral_book_stability_explicit G hε hρ

end VertexSpectralStability

/-! ### 3. Weighted Cut Lemma (`lem:weighted-cut`) -/

section WeightedCut

private lemma card_edgeFinset_induce_congr {V : Type*} {G : SimpleGraph V}
    {s t : Set V} [h1 : Fintype (G.induce s).edgeSet] [h2 : Fintype (G.induce t).edgeSet]
    (h : s = t) : #(G.induce s).edgeFinset = #(G.induce t).edgeFinset := by
  subst h
  rw [Subsingleton.elim h1 h2]

/-- **Weighted cut lemma**: if `H` is a connected finite simple graph with
`3 * H.bookSize < H.adjSpectralRadius`, then `#H.edgeFinset ≥ H.adjSpectralRadius ^ 2` and there
exists a vertex `v` whose neighborhood cut leaves at most
`(#H.edgeFinset - H.adjSpectralRadius ^ 2) * (1 + 2 * bk / (λ - 3 * bk))` internal edges. -/
theorem exists_vertex_cut_edges_le_of_three_mul_bookSize_lt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected)
    (hbk : 3 * (H.bookSize : ℝ) < H.adjSpectralRadius) :
    (#H.edgeFinset : ℝ) ≥ H.adjSpectralRadius ^ 2 ∧
      ∃ v : V,
        (#(H.induce (H.neighborSet v)).edgeFinset : ℝ) +
          (#(H.induce {w : V | w ∉ H.neighborSet v}).edgeFinset : ℝ) ≤
        ((#H.edgeFinset : ℝ) - H.adjSpectralRadius ^ 2) *
          (1 + 2 * (H.bookSize : ℝ) / (H.adjSpectralRadius - 3 * (H.bookSize : ℝ))) := by
  obtain ⟨x, hx_pos, hx_sum, hx_eig⟩ := Connected.exists_pos_l1Unit_eigenvector hconn
  set T : ℝ := weightedTriangles H x
  set S : ℝ := weightedOutsideEdges H x
  set ρ : ℝ := H.adjSpectralRadius
  set β : ℝ := (H.bookSize : ℝ)
  set h : ℝ := (#H.edgeFinset : ℝ)
  have hx_nn : ∀ v : V, 0 ≤ x v := fun v ↦ (hx_pos v).le
  have hT_nn : 0 ≤ T := weightedTriangles_nonneg H hx_nn
  have hS_nn : 0 ≤ S := weightedOutsideEdges_nonneg H hx_nn
  have hTS : T - S = ρ ^ 2 - h := weightedTriangles_sub_weightedOutsideEdges H hx_sum hx_eig
  have hBN : β * (ρ ^ 2 - h) ≤ (3 * β - ρ) * T :=
    spectral_bollobas_nikiforov H hx_nn hx_sum hx_eig
  have hT_ineq : (ρ - 3 * β) * T ≤ β * (h - ρ ^ 2) := by linarith
  have hdenom_pos : 0 < ρ - 3 * β := by linarith
  have hh_ge : ρ ^ 2 ≤ h := by
    rcases Nat.eq_zero_or_pos H.bookSize with hbk0 | hbk_pos
    · have htv0 : ∀ v : V, vertexTriangleCount H v = 0 := fun v ↦ by
        have h2 := two_mul_vertexTriangleCount_eq_sum_edgeTriangleCount H v
        have hle : ∑ u ∈ H.neighborFinset v, edgeTriangleCount H u v ≤
            ∑ _u ∈ H.neighborFinset v, H.bookSize :=
          Finset.sum_le_sum fun u hu ↦
            edgeTriangleCount_le_bookSize ((H.mem_neighborFinset v u).mp hu).symm
        rw [hbk0, Finset.sum_const_zero] at hle
        omega
      have hT0 : T = 0 := by
        dsimp only [T, weightedTriangles_def]
        exact Finset.sum_eq_zero fun v _ ↦ by simp [htv0 v]
      linarith
    · have hβ_pos : 0 < β := Nat.cast_pos.mpr hbk_pos
      have h0 : 0 ≤ (ρ - 3 * β) * T := mul_nonneg hdenom_pos.le hT_nn
      nlinarith
  have hT_le : T ≤ β * (h - ρ ^ 2) / (ρ - 3 * β) := (le_div_iff₀ hdenom_pos).mpr (by linarith)
  set R : ℝ := (h - ρ ^ 2) * (1 + 2 * β / (ρ - 3 * β))
  have hTS_le : T + S ≤ R := by
    have hS_eq : S = T + (h - ρ ^ 2) := by linarith
    have hR_eq : R = (h - ρ ^ 2) + 2 * (β * (h - ρ ^ 2) / (ρ - 3 * β)) := by
      dsimp only [R]; ring
    linarith
  have hsum_le : ∑ v : V, x v * ((vertexTriangleCount H v : ℝ) + (outsideEdgeCount H v : ℝ)) ≤
      ∑ v : V, x v * R := by
    have hlhs : ∑ v : V, x v * ((vertexTriangleCount H v : ℝ) + (outsideEdgeCount H v : ℝ)) =
        T + S := by
      simp only [mul_add, Finset.sum_add_distrib, T, S, weightedTriangles_def,
        weightedOutsideEdges_def]
    have hrhs : ∑ v : V, x v * R = R := by
      rw [← Finset.sum_mul, hx_sum, one_mul]
    rw [hlhs, hrhs]
    exact hTS_le
  have : Nonempty V := hconn.nonempty
  have hex : ∃ v : V, (vertexTriangleCount H v : ℝ) + (outsideEdgeCount H v : ℝ) ≤ R := by
    by_contra! hgt
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ ↦
      mul_lt_mul_of_pos_left (hgt v) (hx_pos v))
    linarith
  obtain ⟨v, hv⟩ := hex
  refine ⟨hh_ge, v, ?_⟩
  have htv : vertexTriangleCount H v = #(H.induce (H.neighborSet v)).edgeFinset := rfl
  have hsv : outsideEdgeCount H v = #(H.induce {w : V | w ∉ H.neighborSet v}).edgeFinset := by
    rw [outsideEdgeCount_eq_card_edgeFinset_induce_not_adj]
    exact card_edgeFinset_induce_congr rfl
  rw [htv, hsv] at hv
  exact hv

end WeightedCut

/-! ### 4. Edge-Spectral Stability (`thm:edge-spectral-stability`) -/

section EdgeSpectralStability

private def crossCutGraph {V : Type*} (G : SimpleGraph V) (A B : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))
  symm := ⟨fun _ _ ⟨hadj, h⟩ ↦
    ⟨hadj.symm, h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩⟩
  loopless := ⟨fun x ⟨h, _⟩ ↦ G.loopless.irrefl x h⟩

private instance instDecidableRelCrossCutGraphAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    DecidableRel (crossCutGraph G A B).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x y ∧ ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))))

private lemma card_sdiff_cut_subgraph_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.ConnectedComponent) (v : c.supp) :
    #(G.edgeFinset \
        (crossCutGraph G (G.neighborFinset v.1) (Finset.univ \ G.neighborFinset v.1)).edgeFinset) =
      (#G.edgeFinset - #(G.induce c.supp).edgeFinset) +
        #((G.induce c.supp).induce ((G.induce c.supp).neighborSet v)).edgeFinset +
        #((G.induce c.supp).induce
          {w : c.supp | w ∉ (G.induce c.supp).neighborSet v}).edgeFinset := by
  let H := G.induce c.supp
  let A₀ : Finset V := G.neighborFinset v.1
  let B₀ : Finset V := Finset.univ \ A₀
  let F : SimpleGraph V := crossCutGraph G A₀ B₀
  let E_H : Finset (Sym2 V) := H.edgeFinset.image (Sym2.map Subtype.val)
  have hE_H_sub : E_H ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with | _ a b =>
    have hadj : G.Adj a.1 b.1 := mem_edgeFinset.mp he'
    exact mem_edgeFinset.mpr hadj
  have hE_H_card : #E_H = #H.edgeFinset :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hmem_E_H : ∀ x y : V, G.Adj x y → (s(x, y) ∈ E_H ↔ x ∈ c.supp ∧ y ∈ c.supp) := by
    intro x y hxy
    constructor
    · intro hmem
      obtain ⟨e', _, he'⟩ := Finset.mem_image.mp hmem
      induction e' using Sym2.ind with | _ a b =>
      rcases Sym2.eq_iff.mp he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a.2, b.2⟩
      · exact ⟨b.2, a.2⟩
    · rintro ⟨hx, hy⟩
      exact Finset.mem_image.mpr ⟨s(⟨x, hx⟩, ⟨y, hy⟩), mem_edgeFinset.mpr hxy, rfl⟩
  let E_out : Finset (Sym2 V) := G.edgeFinset \ E_H
  let fA : H.neighborSet v → V := fun u ↦ u.1.1
  let fB : {w : c.supp | w ∉ H.neighborSet v} → V := fun u ↦ u.1.1
  have hfA_inj : Function.Injective fA := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hfB_inj : Function.Injective fB := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  let E_A : Finset (Sym2 V) := (H.induce (H.neighborSet v)).edgeFinset.image (Sym2.map fA)
  let E_B : Finset (Sym2 V) :=
    (H.induce {w : c.supp | w ∉ H.neighborSet v}).edgeFinset.image (Sym2.map fB)
  have hA₀_sub_c : ∀ z : V, z ∈ A₀ → z ∈ c.supp := fun z hz ↦
    c.mem_supp_of_adj_mem_supp v.2 ((G.mem_neighborFinset v.1 z).mp hz)
  have hE_A_sub_H : E_A ⊆ E_H := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with | _ a b =>
    have hab : H.Adj a.1 b.1 := mem_edgeFinset.mp he'
    exact Finset.mem_image.mpr ⟨s(a.1, b.1), mem_edgeFinset.mpr hab, rfl⟩
  have hE_B_sub_H : E_B ⊆ E_H := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with | _ a b =>
    have hab : H.Adj a.1 b.1 := mem_edgeFinset.mp he'
    exact Finset.mem_image.mpr ⟨s(a.1, b.1), mem_edgeFinset.mpr hab, rfl⟩
  have hdisj_AB : Disjoint E_A E_B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp heA
    obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp heB
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    rcases Sym2.eq_iff.mp heq.symm with ⟨h1, _⟩ | ⟨h1, _⟩
    · change a₁.1.1 = a₂.1.1 at h1
      have ha1 : G.Adj v.1 a₁.1.1 := a₁.2
      exact a₂.2 (show G.Adj v.1 a₂.1.1 from h1 ▸ ha1)
    · change a₁.1.1 = b₂.1.1 at h1
      have ha1 : G.Adj v.1 a₁.1.1 := a₁.2
      exact b₂.2 (show G.Adj v.1 b₂.1.1 from h1 ▸ ha1)
  have hdisj_out_A : Disjoint E_out E_A :=
    Finset.disjoint_sdiff.symm.mono_right hE_A_sub_H
  have hdisj_out_B : Disjoint E_out E_B :=
    Finset.disjoint_sdiff.symm.mono_right hE_B_sub_H
  have hdisj_outA_B : Disjoint (E_out ∪ E_A) E_B :=
    Finset.disjoint_union_left.mpr ⟨hdisj_out_B, hdisj_AB⟩
  have heq_sdiff : G.edgeFinset \ F.edgeFinset = E_out ∪ E_A ∪ E_B := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Finset.mem_sdiff, Finset.mem_union, mem_edgeFinset, mem_edgeSet]
    constructor
    · rintro ⟨hxy, hnotF⟩
      by_cases hEH : s(x, y) ∈ E_H
      · obtain ⟨hx, hy⟩ := (hmem_E_H x y hxy).mp hEH
        have hsame : (x ∈ A₀ ∧ y ∈ A₀) ∨ (x ∉ A₀ ∧ y ∉ A₀) := by
          by_cases hxA : x ∈ A₀ <;> by_cases hyA : y ∈ A₀
          · exact Or.inl ⟨hxA, hyA⟩
          · exact absurd ⟨hxy, Or.inl ⟨hxA, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyA⟩⟩⟩ hnotF
          · exact absurd ⟨hxy, Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩, hyA⟩⟩ hnotF
          · exact Or.inr ⟨hxA, hyA⟩
        rcases hsame with ⟨hxA, hyA⟩ | ⟨hxA, hyA⟩
        · left; right
          have hx' : (⟨x, hx⟩ : c.supp) ∈ H.neighborSet v := (G.mem_neighborFinset v.1 x).mp hxA
          have hy' : (⟨y, hy⟩ : c.supp) ∈ H.neighborSet v := (G.mem_neighborFinset v.1 y).mp hyA
          exact Finset.mem_image.mpr
            ⟨s(⟨⟨x, hx⟩, hx'⟩, ⟨⟨y, hy⟩, hy'⟩), mem_edgeFinset.mpr hxy, rfl⟩
        · right
          have hx' : (⟨x, hx⟩ : c.supp) ∉ H.neighborSet v :=
            fun h ↦ hxA ((G.mem_neighborFinset v.1 x).mpr h)
          have hy' : (⟨y, hy⟩ : c.supp) ∉ H.neighborSet v :=
            fun h ↦ hyA ((G.mem_neighborFinset v.1 y).mpr h)
          exact Finset.mem_image.mpr
            ⟨s(⟨⟨x, hx⟩, hx'⟩, ⟨⟨y, hy⟩, hy'⟩), mem_edgeFinset.mpr hxy, rfl⟩
      · left; left
        exact Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hxy, hEH⟩
    · rintro ((hout | hA) | hB)
      · obtain ⟨hG, hnotH⟩ := Finset.mem_sdiff.mp hout
        have hxy : G.Adj x y := mem_edgeFinset.mp hG
        refine ⟨hxy, fun hF ↦ ?_⟩
        rcases hF.2 with ⟨hxA, _⟩ | ⟨_, hyA⟩
        · have hx : x ∈ c.supp := hA₀_sub_c x hxA
          exact hnotH ((hmem_E_H x y hxy).mpr ⟨hx, c.mem_supp_of_adj_mem_supp hx hxy⟩)
        · have hy : y ∈ c.supp := hA₀_sub_c y hyA
          exact hnotH ((hmem_E_H x y hxy).mpr ⟨c.mem_supp_of_adj_mem_supp hy hxy.symm, hy⟩)
      · obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hA
        induction e' using Sym2.ind with | _ a b =>
        have hab : G.Adj a.1.1 b.1.1 := mem_edgeFinset.mp he'
        have haA : a.1.1 ∈ A₀ := (G.mem_neighborFinset v.1 a.1.1).mpr a.2
        have hbA : b.1.1 ∈ A₀ := (G.mem_neighborFinset v.1 b.1.1).mpr b.2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨hab, fun hF ↦ hF.2.elim (fun h ↦ (Finset.mem_sdiff.mp h.2).2 hbA)
            (fun h ↦ (Finset.mem_sdiff.mp h.1).2 haA)⟩
        · refine ⟨hab.symm, fun hF ↦ hF.2.elim (fun h ↦ (Finset.mem_sdiff.mp h.2).2 haA)
            (fun h ↦ (Finset.mem_sdiff.mp h.1).2 hbA)⟩
      · obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hB
        induction e' using Sym2.ind with | _ a b =>
        have hab : G.Adj a.1.1 b.1.1 := mem_edgeFinset.mp he'
        have haA : a.1.1 ∉ A₀ := fun h ↦ a.2 ((G.mem_neighborFinset v.1 a.1.1).mp h)
        have hbA : b.1.1 ∉ A₀ := fun h ↦ b.2 ((G.mem_neighborFinset v.1 b.1.1).mp h)
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨hab, fun hF ↦ hF.2.elim (fun h ↦ haA h.1) (fun h ↦ hbA h.2)⟩
        · refine ⟨hab.symm, fun hF ↦ hF.2.elim (fun h ↦ hbA h.1) (fun h ↦ haA h.2)⟩
  rw [heq_sdiff, Finset.card_union_of_disjoint hdisj_outA_B,
    Finset.card_union_of_disjoint hdisj_out_A,
    Finset.card_sdiff_of_subset hE_H_sub, hE_H_card,
    Finset.card_image_of_injective _ (Sym2.map.injective hfA_inj),
    Finset.card_image_of_injective _ (Sym2.map.injective hfB_inj)]

private lemma exists_bipartite_subgraph_small_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε)
    (hm : 1 ≤ #G.edgeFinset)
    (hρ : (1 - (min ε (1 / 6)) ^ 3 / 1000) * Real.sqrt (#G.edgeFinset : ℝ) ≤
      G.adjSpectralRadius)
    (hbk : (G.bookSize : ℝ) < (1 / 3 - ε) * Real.sqrt (#G.edgeFinset : ℝ)) :
    ∃ F : SimpleGraph V, ∃ _ : DecidableRel F.Adj,
      F ≤ G ∧ F.IsBipartite ∧
        (#(G.edgeFinset \ F.edgeFinset) : ℝ) <
          ((min ε (1 / 6)) ^ 2 / 1000) * (#G.edgeFinset : ℝ) ∧
        G.adjSpectralRadius ≤ Real.sqrt (#G.edgeFinset : ℝ) := by
  set γ : ℝ := min ε (1 / 6)
  set δ : ℝ := γ ^ 3 / 1000
  set η : ℝ := γ ^ 2 / 1000
  set m : ℝ := (#G.edgeFinset : ℝ)
  set ρ : ℝ := G.adjSpectralRadius
  set β : ℝ := (G.bookSize : ℝ)
  have hγ_pos : 0 < γ := lt_min hε (by norm_num)
  have hγ_le_eps : γ ≤ ε := min_le_left _ _
  have hγ_le_sixth : γ ≤ 1 / 6 := min_le_right _ _
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_γ : δ < γ := by
    have hγ2 : γ ^ 2 ≤ 1 / 36 := by nlinarith
    dsimp only [δ]; nlinarith
  have hm_pos : 0 < m := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsm_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
  have hβ_lt : β < (1 / 3 - γ) * Real.sqrt m :=
    hbk.trans_le (mul_le_mul_of_nonneg_right (by linarith) hsm_pos.le)
  have : Nonempty V := by
    obtain ⟨e, _⟩ := Finset.card_pos.mp hm
    induction e using Sym2.ind with | _ a _ => exact ⟨a⟩
  obtain ⟨c, hH_conn, hH_ρ, hH_m_le, hH_bk_le, _⟩ :=
    exists_connectedComponent_adjSpectralRadius_eq G
  let H := G.induce c.supp
  set h : ℝ := (#H.edgeFinset : ℝ)
  set βH : ℝ := (H.bookSize : ℝ)
  have hβH_le : βH ≤ β := Nat.cast_le.mpr hH_bk_le
  have hh_le_m : h ≤ m := Nat.cast_le.mpr hH_m_le
  have hρ_pos : 0 < ρ := by
    have h1 : 0 < 1 - δ := by linarith
    exact lt_of_lt_of_le (mul_pos h1 hsm_pos) hρ
  have hgap_gt : 2 * γ * Real.sqrt m < ρ - 3 * β := by nlinarith
  have h3βH_lt : 3 * βH < H.adjSpectralRadius := by
    rw [hH_ρ]
    have : 0 < 2 * γ * Real.sqrt m := by positivity
    linarith
  obtain ⟨hh_ge_ρ2, v, hv_cut⟩ :=
    exists_vertex_cut_edges_le_of_three_mul_bookSize_lt H hH_conn h3βH_lt
  rw [hH_ρ] at hh_ge_ρ2 hv_cut
  have hρ_le_sm : ρ ≤ Real.sqrt m := Real.le_sqrt_of_sq_le (hh_ge_ρ2.trans hh_le_m)
  have hm_sub_ρ2_lt : m - ρ ^ 2 < 2 * δ * m := by
    have h1 : ((1 - δ) * Real.sqrt m) ^ 2 ≤ ρ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hsm_pos.le) hρ 2
    have h2 : ((1 - δ) * Real.sqrt m) ^ 2 = (1 - δ) ^ 2 * m := by rw [mul_pow, hsm_sq]
    have h3 : 0 < δ ^ 2 * m := by positivity
    nlinarith
  let A₀ : Finset V := G.neighborFinset v.1
  let B₀ : Finset V := Finset.univ \ A₀
  let F : SimpleGraph V := crossCutGraph G A₀ B₀
  have hFG : F ≤ G := fun _ _ hF ↦ hF.1
  have hF_bip : F.IsBipartite := by
    refine ⟨⟨fun x ↦ if x ∈ A₀ then 0 else 1, fun {x y} hF ↦ ?_⟩⟩
    rcases hF.2 with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
    · have hyA : y ∉ A₀ := (Finset.mem_sdiff.mp hyB).2
      simp [hxA, hyA]
    · have hxA : x ∉ A₀ := (Finset.mem_sdiff.mp hxB).2
      simp [hxA, hyA]
  set q : ℝ := (#(G.edgeFinset \ F.edgeFinset) : ℝ)
  have hq_eq : q = (m - h) + ((#(H.induce (H.neighborSet v)).edgeFinset : ℝ) +
      (#(H.induce {w : c.supp | w ∉ H.neighborSet v}).edgeFinset : ℝ)) := by
    have hnat := card_sdiff_cut_subgraph_eq G c v
    have hreal : q = ((#G.edgeFinset - #H.edgeFinset : ℕ) : ℝ) +
        (#(H.induce (H.neighborSet v)).edgeFinset : ℝ) +
        (#(H.induce {w : c.supp | w ∉ H.neighborSet v}).edgeFinset : ℝ) := by
      dsimp only [q, F, A₀, B₀, H]
      exact_mod_cast hnat
    rw [Nat.cast_sub hH_m_le] at hreal
    linarith
  have hfactor_ge1 : 1 ≤ 1 + 2 * βH / (ρ - 3 * βH) := by
    have hpos : 0 < ρ - 3 * βH := by linarith
    have hnn : 0 ≤ 2 * βH / (ρ - 3 * βH) := div_nonneg (by positivity) hpos.le
    linarith
  have hfactor_lt : 1 + 2 * βH / (ρ - 3 * βH) < 1 / (2 * γ) := by
    have hdH : 0 < ρ - 3 * βH := by linarith
    have hd : 0 < ρ - 3 * β := lt_trans (by positivity) hgap_gt
    have hmono : 2 * βH / (ρ - 3 * βH) ≤ 2 * β / (ρ - 3 * β) := by
      rw [div_le_div_iff₀ hdH hd]
      have hdiff : 2 * β * (ρ - 3 * βH) - 2 * βH * (ρ - 3 * β) = 2 * ρ * (β - βH) := by ring
      have hnn : 0 ≤ 2 * ρ * (β - βH) := mul_nonneg (by positivity) (sub_nonneg.mpr hβH_le)
      linarith
    have hstep : 2 * β / (ρ - 3 * β) < 1 / (3 * γ) := by
      rw [div_lt_div_iff₀ hd (by positivity)]
      have hβ_third : 2 * β < (2 / 3) * Real.sqrt m := by
        have : 0 < γ * Real.sqrt m := by positivity
        linarith
      have h1 : 2 * β * (3 * γ) < ((2 / 3) * Real.sqrt m) * (3 * γ) :=
        mul_lt_mul_of_pos_right hβ_third (by positivity)
      have h2 : ((2 / 3) * Real.sqrt m) * (3 * γ) = 2 * γ * Real.sqrt m := by ring
      linarith
    have hfinal : 1 + 1 / (3 * γ) ≤ 1 / (2 * γ) := by
      have h6γ : 0 < 6 * γ := by positivity
      have hmul : (1 + 1 / (3 * γ)) * (6 * γ) ≤ (1 / (2 * γ)) * (6 * γ) := by
        have h1 : (1 + 1 / (3 * γ)) * (6 * γ) = 6 * γ + 2 := by field_simp; ring
        have h2 : (1 / (2 * γ)) * (6 * γ) = 3 := by field_simp; ring
        linarith
      exact le_of_mul_le_mul_right hmul h6γ
    linarith
  have hq_lt : q < η * m := by
    have hq_le : q ≤ (m - ρ ^ 2) * (1 + 2 * βH / (ρ - 3 * βH)) := by
      have hmh_nn : 0 ≤ m - h := sub_nonneg.mpr hh_le_m
      have h1 : m - h ≤ (m - h) * (1 + 2 * βH / (ρ - 3 * βH)) :=
        le_mul_of_one_le_right hmh_nn hfactor_ge1
      have hsum : (m - h) * (1 + 2 * βH / (ρ - 3 * βH)) +
          (h - ρ ^ 2) * (1 + 2 * βH / (ρ - 3 * βH)) =
          (m - ρ ^ 2) * (1 + 2 * βH / (ρ - 3 * βH)) := by ring
      linarith [hq_eq, hv_cut]
    have hprod_lt : (m - ρ ^ 2) * (1 + 2 * βH / (ρ - 3 * βH)) <
        (2 * δ * m) * (1 / (2 * γ)) := by
      have hpos2 : 0 < 1 + 2 * βH / (ρ - 3 * βH) := by linarith
      have h1 : (m - ρ ^ 2) * (1 + 2 * βH / (ρ - 3 * βH)) <
          (2 * δ * m) * (1 + 2 * βH / (ρ - 3 * βH)) :=
        mul_lt_mul_of_pos_right hm_sub_ρ2_lt hpos2
      have h2 : (2 * δ * m) * (1 + 2 * βH / (ρ - 3 * βH)) <
          (2 * δ * m) * (1 / (2 * γ)) :=
        mul_lt_mul_of_pos_left hfactor_lt (by positivity)
      exact h1.trans h2
    have heta_eq : (2 * δ * m) * (1 / (2 * γ)) = η * m := by
      dsimp only [δ, η]; have hγ_ne : γ ≠ 0 := hγ_pos.ne'; field_simp
    linarith
  exact ⟨F, inferInstance, hFG, hF_bip, hq_lt, hρ_le_sm⟩

/-- **Explicit edge-spectral stability**: for every `ε > 0`, with `γ = min ε (1 / 6)` and
`δ = γ ^ 3 / 1000`, any finite simple graph `G` with `m ≥ 1` edges and
`G.adjSpectralRadius ≥ (1 - δ) * √m` either satisfies `G.bookSize ≥ (1 / 3 - ε) * √m`, or admits
disjoint sets `A, B : Finset V` with `edgeEditDist G (completeBipartiteOn A B) ≤ ε * m`. -/
theorem edge_spectral_book_stability_explicit {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε)
    (hm : 1 ≤ #G.edgeFinset)
    (hρ : (1 - (min ε (1 / 6)) ^ 3 / 1000) * Real.sqrt (#G.edgeFinset : ℝ) ≤
      G.adjSpectralRadius) :
    (1 / 3 - ε) * Real.sqrt (#G.edgeFinset : ℝ) ≤ (G.bookSize : ℝ) ∨
      ∃ A B : Finset V, Disjoint A B ∧
        (edgeEditDist G (completeBipartiteOn A B) : ℝ) ≤ ε * (#G.edgeFinset : ℝ) := by
  by_cases hbk_ge : (1 / 3 - ε) * Real.sqrt (#G.edgeFinset : ℝ) ≤ (G.bookSize : ℝ)
  · exact Or.inl hbk_ge
  push Not at hbk_ge
  right
  set γ : ℝ := min ε (1 / 6)
  set δ : ℝ := γ ^ 3 / 1000
  set η : ℝ := γ ^ 2 / 1000
  set m : ℝ := (#G.edgeFinset : ℝ)
  set ρ : ℝ := G.adjSpectralRadius
  have hγ_pos : 0 < γ := lt_min hε (by norm_num)
  have hγ_le_eps : γ ≤ ε := min_le_left _ _
  have hγ_le_sixth : γ ≤ 1 / 6 := min_le_right _ _
  have hδ_pos : 0 < δ := by positivity
  have hη_pos : 0 < η := by positivity
  have hm_pos : 0 < m := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsm_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
  obtain ⟨F, _, hFG, hF_bip, hq_lt, hρ_le_sm⟩ :=
    exists_bipartite_subgraph_small_sdiff G hε hm hρ hbk_ge
  set q : ℝ := (#(G.edgeFinset \ F.edgeFinset) : ℝ)
  change q < η * m at hq_lt
  set ℓ : ℝ := (#F.edgeFinset : ℝ)
  set ρF : ℝ := F.adjSpectralRadius
  have hq_nn : 0 ≤ q := Nat.cast_nonneg _
  have hℓ_eq : ℓ = m - q := by
    have hsub : F.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hFG
    have hnat : #(G.edgeFinset \ F.edgeFinset) + #F.edgeFinset = #G.edgeFinset :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hreal : ((#(G.edgeFinset \ F.edgeFinset) + #F.edgeFinset : ℕ) : ℝ) =
        (#G.edgeFinset : ℝ) := by exact_mod_cast hnat
    push_cast at hreal
    change q + ℓ = m at hreal
    linarith
  have hpert : ρ - ρF ≤ Real.sqrt (2 * q) :=
    adjSpectralRadius_sub_le_sqrt_two_mul_card_sdiff hFG
  have hsqrt2q_lt : Real.sqrt (2 * q) < Real.sqrt (2 * η) * Real.sqrt m := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith [mul_lt_mul_of_pos_left hq_lt two_pos])
  have h6s_le : 6 * Real.sqrt (2 * η) ≤ (3 / 10) * γ := by
    have hsq : (6 * Real.sqrt (2 * η)) ^ 2 ≤ ((3 / 10) * γ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      dsimp only [η]
      have hγ2_nn : 0 ≤ γ ^ 2 := sq_nonneg γ
      have hdiff : ((3 / 10) * γ) ^ 2 - 6 ^ 2 * (2 * (γ ^ 2 / 1000)) =
          (9 / 500) * γ ^ 2 := by ring
      linarith
    have hnn2 : 0 ≤ (3 / 10) * γ := by positivity
    exact (abs_le_of_sq_le_sq' hsq hnn2).2
  have hδ_lt : δ < γ := by
    have hγ2 : γ ^ 2 ≤ 1 / 36 := by nlinarith
    dsimp only [δ]; nlinarith
  have hρ_sub_pos : 0 < ρ - Real.sqrt (2 * q) := by
    have hsum_lt1 : δ + Real.sqrt (2 * η) < 1 := by linarith
    have hpos : 0 < (1 - δ - Real.sqrt (2 * η)) * Real.sqrt m := mul_pos (by linarith) hsm_pos
    have h1 : (1 - δ - Real.sqrt (2 * η)) * Real.sqrt m =
        (1 - δ) * Real.sqrt m - Real.sqrt (2 * η) * Real.sqrt m := by ring
    linarith
  have hdef_lt : ℓ - ρF ^ 2 < (2 * δ + 2 * Real.sqrt (2 * η)) * m := by
    have hsq_le : (ρ - Real.sqrt (2 * q)) ^ 2 ≤ ρF ^ 2 :=
      pow_le_pow_left₀ hρ_sub_pos.le (by linarith) 2
    have hexp : (ρ - Real.sqrt (2 * q)) ^ 2 = ρ ^ 2 - 2 * ρ * Real.sqrt (2 * q) + 2 * q := by
      have h := Real.sq_sqrt (show 0 ≤ 2 * q by positivity)
      have hid : (ρ - Real.sqrt (2 * q)) ^ 2 =
          ρ ^ 2 - 2 * ρ * Real.sqrt (2 * q) + Real.sqrt (2 * q) ^ 2 := by ring
      linarith
    have hm_sub_ρ2_lt : m - ρ ^ 2 < 2 * δ * m := by
      have h1 : ((1 - δ) * Real.sqrt m) ^ 2 ≤ ρ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) hsm_pos.le) hρ 2
      have h2 : ((1 - δ) * Real.sqrt m) ^ 2 = (1 - δ) ^ 2 * m := by rw [mul_pow, hsm_sq]
      have h3 : 0 < δ ^ 2 * m := by positivity
      nlinarith
    have hmul_le : 2 * ρ * Real.sqrt (2 * q) ≤ 2 * Real.sqrt m * Real.sqrt (2 * q) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have hmul_lt : 2 * Real.sqrt m * Real.sqrt (2 * q) < 2 * Real.sqrt (2 * η) * m := by
      have h1 := mul_lt_mul_of_pos_left hsqrt2q_lt (show 0 < 2 * Real.sqrt m by positivity)
      have h2 : 2 * Real.sqrt m * (Real.sqrt (2 * η) * Real.sqrt m) =
          2 * Real.sqrt (2 * η) * (Real.sqrt m ^ 2) := by ring
      rw [h2, hsm_sq] at h1
      exact h1
    have hsum : (2 * δ + 2 * Real.sqrt (2 * η)) * m =
        2 * δ * m + 2 * Real.sqrt (2 * η) * m := by ring
    linarith
  obtain ⟨A, B, hAB_disj, hF_dist⟩ := bipartite_completion hF_bip
  refine ⟨A, B, hAB_disj, ?_⟩
  have htri : (edgeEditDist G (completeBipartiteOn A B) : ℝ) ≤
      (edgeEditDist G F : ℝ) + (edgeEditDist F (completeBipartiteOn A B) : ℝ) := by
    exact_mod_cast edgeEditDist_triangle G F (completeBipartiteOn A B)
  have hGF : (edgeEditDist G F : ℝ) = q := by
    rw [edgeEditDist_comm, edgeEditDist_eq_card_sdiff_of_le hFG]
  have hη6δ : η + 6 * δ ≤ (1 / 10) * γ := by
    dsimp only [η, δ]
    have hγ2 : γ ^ 2 ≤ (1 / 6) * γ := by
      calc γ ^ 2 = γ * γ := sq γ
        _ ≤ (1 / 6) * γ := mul_le_mul_of_nonneg_right hγ_le_sixth hγ_pos.le
    have hγ3 : γ ^ 3 ≤ (1 / 36) * γ := by
      calc γ ^ 3 = γ * γ ^ 2 := by ring
        _ ≤ (1 / 6) * ((1 / 6) * γ) :=
          mul_le_mul hγ_le_sixth hγ2 (sq_nonneg γ) (by norm_num)
        _ = (1 / 36) * γ := by ring
    linarith
  have hcoeff : η + 6 * δ + 6 * Real.sqrt (2 * η) ≤ ε := by linarith
  have htotal_lt : (edgeEditDist G (completeBipartiteOn A B) : ℝ) <
      (η + 6 * δ + 6 * Real.sqrt (2 * η)) * m := by
    have h1 : (η + 6 * δ + 6 * Real.sqrt (2 * η)) * m =
        η * m + 3 * ((2 * δ + 2 * Real.sqrt (2 * η)) * m) := by ring
    linarith
  exact htotal_lt.le.trans (mul_le_mul_of_nonneg_right hcoeff hm_pos.le)

/-- **Edge-spectral stability theorem**: for every `ε > 0`, there exists `δ > 0` such that every
finite simple graph `G` with `m ≥ 1` edges and `G.adjSpectralRadius ≥ (1 - δ) * √m` either
satisfies `G.bookSize ≥ (1 / 3 - ε) * √m`, or admits disjoint vertex sets `A, B : Finset V` with
`edgeEditDist G (completeBipartiteOn A B) ≤ ε * m`. -/
theorem edge_spectral_book_stability.{u} :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        1 ≤ #G.edgeFinset →
        (1 - δ) * Real.sqrt (#G.edgeFinset : ℝ) ≤ G.adjSpectralRadius →
          (1 / 3 - ε) * Real.sqrt (#G.edgeFinset : ℝ) ≤ (G.bookSize : ℝ) ∨
            ∃ A B : Finset V, Disjoint A B ∧
              (edgeEditDist G (completeBipartiteOn A B) : ℝ) ≤ ε * (#G.edgeFinset : ℝ) := by
  intro ε hε
  refine ⟨(min ε (1 / 6)) ^ 3 / 1000, by positivity, ?_⟩
  intro V _ _ G _ hm hρ
  exact edge_spectral_book_stability_explicit G hε hm hρ

end EdgeSpectralStability

end SimpleGraph.SpectralBook
