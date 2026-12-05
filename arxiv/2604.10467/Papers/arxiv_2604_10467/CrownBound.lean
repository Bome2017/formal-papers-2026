module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, "An Upper Bound on the Linear
   Turán Number of $k$-Crowns", arXiv:2604.10467, https://arxiv.org/abs/2604.10467. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10467.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Upper Bound and Localized Refinement for $k$-Crowns (`arXiv:2604.10467`)

This module proves the main results of Section 3 of `arXiv:2604.10467` (uniformly for all
`2 ≤ r`, `1 ≤ k ≤ r`, covering both the genuine crown regime `3 ≤ k ≤ r` and the Section 4
extension `k ∈ {1, 2}`):

1. **Greedy crown embedding**: `exists_crownWithBase_of_degree_ge`.
2. **Sorted edge-degree bound**: `exists_sorted_edge_order`,
   `exists_degree_le_of_not_isCrownWithBase`, `exists_degree_le_of_not_embeds`.
3. **Weighted local refinement**: `sum_inv_crownBaseOrder_le`.
4. **Main upper bound**: `card_edges_le_crown_bound`,
   `card_edges_mul_le_crown_bound`, `linearExtremalNumber_crown_le_of_attains`,
   `linearExtremalNumber_crown_le`, and `linearExtremalNumber_crown_le_pure_n`.

## Main declarations

- `Papers.arxiv_2604_10467.not_embeds_crownHypergraph_empty`
- `Papers.arxiv_2604_10467.exists_crownWithBase_of_degree_ge`
- `Papers.arxiv_2604_10467.exists_sorted_edge_order`,
  `Papers.arxiv_2604_10467.exists_degree_le_of_not_isCrownWithBase`,
  `Papers.arxiv_2604_10467.exists_degree_le_of_not_embeds`
- `Papers.arxiv_2604_10467.sum_inv_crownBaseOrder_le`
- `Papers.arxiv_2604_10467.card_edges_le_crown_bound`,
  `Papers.arxiv_2604_10467.card_edges_mul_le_crown_bound`,
  `Papers.arxiv_2604_10467.linearExtremalNumber_crown_le`,
  `Papers.arxiv_2604_10467.linearExtremalNumber_crown_le_pure_n`

## Source correspondence

- `main.tex`:
  - Section 3 Lemma 1 (`\label{lem1}`, `main.tex:134-151`):
    `exists_crownWithBase_of_degree_ge`.
  - Section 3 Lemma 2 (`\label{lem2}`, `main.tex:153-162`):
    `exists_sorted_edge_order`, `exists_degree_le_of_not_isCrownWithBase`,
    `exists_degree_le_of_not_embeds`.
  - Section 3 Equations `(2)-(5)` (`main.tex:178-200`):
    `le_sum_edge_lowDegIndicator_div_degree`, `sum_edge_lowDegIndicator_div_degree_le`.
  - Section 3 Proposition (`\label{weighted}`, `main.tex:219-253`):
    `sum_inv_crownBaseOrder_le`.
  - Section 2 & 3 Theorem (`\label{main}`, `main.tex:91-95, 201-208, 255-257`):
    `card_edges_le_crown_bound`, `card_edges_mul_le_crown_bound`,
    `linearExtremalNumber_crown_le_of_attains`, `linearExtremalNumber_crown_le`,
    `linearExtremalNumber_crown_le_pure_n`.

## Formalization Notes

None in this module.
-/

public section

open Finset TauCeti UniformHypergraph

namespace Papers.arxiv_2604_10467

section EmptyAndLemmas

/-- The `k`-crown `C_{1,k}^r` (`2 ≤ r`, `k ≤ r`) never embeds into the empty hypergraph. -/
theorem not_embeds_crownHypergraph_empty {r k : ℕ} (hr : 2 ≤ r) (hk : k ≤ r)
    (V : Type*) [DecidableEq V] :
    ¬ (crownHypergraph r k hr hk).Embeds (empty r V) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  have hmem : (crownBaseEdge r k).image f ∈ (empty r V).edges :=
    (isEmbed_iff.mp hf).2.image_mem ((mem_edges_crownHypergraph_iff hr hk).mpr (Or.inl rfl))
  simp [edges_empty] at hmem

/-- Let `G` be a linear `r`-uniform hypergraph (`2 ≤ r`, `k ≤ r`). If an edge `e ∈ G.edges` contains
`k` distinct vertices `v i` (`i : Fin k`) satisfying `i.1 * (r - 1) + 2 ≤ G.degree (v i)` for all
`i : Fin k`, then `G` contains a copy of `C_{1,k}^r` with `e` as its base edge. -/
theorem exists_crownWithBase_of_degree_ge {V : Type*} [DecidableEq V] {r k : ℕ}
    (hr : 2 ≤ r) (hk : k ≤ r) {G : UniformHypergraph r V} (hG : G.IsLinear)
    {e : Finset V} (he : e ∈ G.edges) (v : Fin k ↪ V) (hv : ∀ i, v i ∈ e)
    (hdeg : ∀ i : Fin k, i.1 * (r - 1) + 2 ≤ G.degree (v i)) :
    IsCrownWithBase G e k := by
  have hind : ∀ t : ℕ, (ht : t ≤ k) →
      ∃ g : Fin t → Finset V,
        (∀ j : Fin t, g j ∈ G.edges ∧ g j ≠ e ∧ v (Fin.castLE ht j) ∈ g j) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (g j₁) (g j₂)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
    | succ t ih =>
      intro ht_succ
      have ht : t ≤ k := by omega
      obtain ⟨g₀, hg₀_mem, hg₀_disj⟩ := ih ht
      let i₀ : Fin k := ⟨t, ht_succ⟩
      let w : V := v i₀
      let A : Finset (Finset V) := (G.incEdges w).erase e
      have he_inc : e ∈ G.incEdges w := mem_incEdges_iff.mpr ⟨he, hv i₀⟩
      have hA_card : t * (r - 1) + 1 ≤ #A := by
        have hd := hdeg i₀
        dsimp only [i₀] at hd
        rw [degree_def] at hd
        change t * (r - 1) + 2 ≤ #(G.incEdges w) at hd
        rw [card_erase_of_mem he_inc]
        omega
      let bad : Fin t → Finset (Finset V) := fun j ↦ A.filter (fun f ↦ ¬ Disjoint f (g₀ j))
      have hbad_card : ∀ j : Fin t, #(bad j) ≤ r - 1 := fun j ↦ by
        let u : V := v (Fin.castLE ht j)
        have hu_mem : u ∈ g₀ j := (hg₀_mem j).2.2
        have hu_e : u ∈ e := hv _
        have hw_e : w ∈ e := hv i₀
        have huw : u ≠ w := by
          intro hEq
          have hfin := Fin.ext_iff.mp (v.injective hEq)
          dsimp only [Fin.val_castLE, i₀] at hfin
          omega
        have hw_not_gj : w ∉ g₀ j := by
          intro hwg
          exact (hg₀_mem j).2.1
            (hG.eq_of_pair_subset (hg₀_mem j).1 he huw hu_mem hwg hu_e hw_e)
        have hsub : bad j ⊆ ((g₀ j).erase u).biUnion (fun x ↦ A.filter (x ∈ ·)) := by
          intro f hf
          rcases mem_filter.mp hf with ⟨hfA, hnd⟩
          obtain ⟨x, hx⟩ := not_disjoint_iff_nonempty_inter.mp hnd
          rcases mem_inter.mp hx with ⟨hxf, hxg⟩
          have hf_inc : f ∈ G.incEdges w := mem_of_mem_erase hfA
          have hf_ne : f ≠ e := (mem_erase.mp hfA).1
          have hxu : x ≠ u := by
            intro hEq
            subst hEq
            exact hf_ne (hG.eq_of_pair_subset (mem_incEdges_iff.mp hf_inc).1 he huw
              hxf (mem_incEdges_iff.mp hf_inc).2 hu_e hw_e)
          exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxu, hxg⟩, mem_filter.mpr ⟨hfA, hxf⟩⟩
        have hpt : ∀ x ∈ (g₀ j).erase u, #(A.filter (x ∈ ·)) ≤ 1 := by
          intro x hx
          have hxg : x ∈ g₀ j := mem_of_mem_erase hx
          have hxw : x ≠ w := fun hEq ↦ hw_not_gj (hEq ▸ hxg)
          refine card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦ ?_
          have hf₁A := mem_of_mem_erase (mem_filter.mp hf₁).1
          have hf₂A := mem_of_mem_erase (mem_filter.mp hf₂).1
          exact hG.eq_of_pair_subset (mem_incEdges_iff.mp hf₁A).1 (mem_incEdges_iff.mp hf₂A).1
            hxw (mem_filter.mp hf₁).2 (mem_incEdges_iff.mp hf₁A).2
            (mem_filter.mp hf₂).2 (mem_incEdges_iff.mp hf₂A).2
        calc #(bad j)
            ≤ #(((g₀ j).erase u).biUnion (fun x ↦ A.filter (x ∈ ·))) := card_le_card hsub
          _ ≤ ∑ x ∈ (g₀ j).erase u, #(A.filter (x ∈ ·)) := card_biUnion_le
          _ ≤ ∑ _x ∈ (g₀ j).erase u, 1 := sum_le_sum hpt
          _ = #((g₀ j).erase u) := by rw [sum_const, smul_eq_mul, mul_one]
          _ = r - 1 := by rw [card_erase_of_mem hu_mem, G.edge_card _ (hg₀_mem j).1]
      let allBad : Finset (Finset V) := univ.biUnion bad
      have hallBad_card : #allBad ≤ t * (r - 1) := by
        calc #allBad
            ≤ ∑ j : Fin t, #(bad j) := card_biUnion_le
          _ ≤ ∑ _j : Fin t, (r - 1) := sum_le_sum fun j _ ↦ hbad_card j
          _ = t * (r - 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have hpos : 0 < #(A \ allBad) := by
        have hsdiff := card_sdiff_add_card_inter A allBad
        have hinter : #(A ∩ allBad) ≤ #allBad := card_le_card inter_subset_right
        omega
      obtain ⟨f, hf⟩ := card_pos.mp hpos
      rcases mem_sdiff.mp hf with ⟨hfA, hfn_bad⟩
      have hf_ne : f ≠ e := (mem_erase.mp hfA).1
      have hf_inc := mem_incEdges_iff.mp (mem_of_mem_erase hfA)
      have hf_disj : ∀ j : Fin t, Disjoint f (g₀ j) := by
        intro j
        by_contra hnd
        exact hfn_bad (mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨hfA, hnd⟩⟩)
      let g : Fin (t + 1) → Finset V := fun j ↦
        if hj : j.1 < t then g₀ ⟨j.1, hj⟩ else f
      refine ⟨g, fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩
      · by_cases hj : j.1 < t
        · simp only [g, hj, ↓reduceDIte]
          refine ⟨(hg₀_mem ⟨j.1, hj⟩).1, (hg₀_mem ⟨j.1, hj⟩).2.1, ?_⟩
          have hcast : Fin.castLE ht_succ j = Fin.castLE ht ⟨j.1, hj⟩ := Fin.ext rfl
          rw [hcast]
          exact (hg₀_mem ⟨j.1, hj⟩).2.2
        · have hj_eq : j.1 = t := by omega
          simp only [g, hj, ↓reduceDIte]
          refine ⟨hf_inc.1, hf_ne, ?_⟩
          have hcast : Fin.castLE ht_succ j = i₀ := Fin.ext hj_eq
          rw [hcast]
          exact hf_inc.2
      · dsimp only
        by_cases h₁ : j₁.1 < t <;> by_cases h₂ : j₂.1 < t
        · simp only [g, h₁, h₂, ↓reduceDIte]
          exact hg₀_disj (Fin.ne_of_val_ne (by dsimp only; exact Fin.val_ne_of_ne hne))
        · simp only [g, h₁, h₂, ↓reduceDIte]
          exact (hf_disj ⟨j₁.1, h₁⟩).symm
        · simp only [g, h₁, h₂, ↓reduceDIte]
          exact hf_disj ⟨j₂.1, h₂⟩
        · exact absurd (Fin.ext (by omega : j₁.1 = j₂.1)) hne
  obtain ⟨g, hg_mem, hg_disj⟩ := hind k le_rfl
  exact (isCrownWithBase_iff_of_isLinear hr hk hG).mpr ⟨he, v, g, hv, hg_mem, hg_disj⟩

/-- Every edge `e ∈ H.edges` of an `r`-uniform hypergraph can be ordered as `u : Fin r ↪ V`
with non-increasing vertex degrees `H.degree (u 0) ≥ H.degree (u 1) ≥ ... ≥ H.degree (u (r-1))`. -/
theorem exists_sorted_edge_order {V : Type*} [DecidableEq V] {r : ℕ}
    {H : UniformHypergraph r V} {e : Finset V} (he : e ∈ H.edges) :
    ∃ u : Fin r ↪ V,
      (∀ j : Fin r, u j ∈ e) ∧
      univ.image u = e ∧
      Antitone (fun j : Fin r ↦ H.degree (u j)) := by
  have hcard : Fintype.card (Fin r) = Fintype.card ↥e := by
    rw [Fintype.card_fin, Fintype.card_coe, H.edge_card e he]
  let φ : Fin r ≃ ↥e := Fintype.equivOfCardEq hcard
  let d : Fin r → ℕ := fun j ↦ H.degree (φ j).1
  let σ : Equiv.Perm (Fin r) := Tuple.sortDesc d
  let u : Fin r ↪ V :=
    ⟨fun j ↦ (φ (σ j)).1, fun _ _ hEq ↦ σ.injective (φ.injective (Subtype.ext hEq))⟩
  refine ⟨u, fun j ↦ (φ (σ j)).2, ?_, Tuple.antitone_sortDesc d⟩
  refine eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · rcases mem_image.mp hx with ⟨j, _, rfl⟩
    exact (φ (σ j)).2
  · rw [card_image_of_injective _ u.injective, card_univ, Fintype.card_fin, H.edge_card e he]

/-- If `e` is not the base edge of any copy of `C_{1,t}^r` (`2 ≤ r`, `t ≤ r`) in the linear
hypergraph `G`, then for any enumeration `u : Fin r ↪ V` of `e`, there exists `i : Fin t` with
`G.degree (u (Fin.castLE ht i)) ≤ (t - 1 - i.1) * (r - 1) + 1`. -/
theorem exists_degree_le_of_not_isCrownWithBase {V : Type*} [DecidableEq V] {r t : ℕ}
    (hr : 2 ≤ r) (ht : t ≤ r) {G : UniformHypergraph r V} (hG : G.IsLinear)
    {e : Finset V} (he : e ∈ G.edges) (hnot : ¬ IsCrownWithBase G e t)
    (u : Fin r ↪ V) (hu : ∀ j : Fin r, u j ∈ e) :
    ∃ i : Fin t, G.degree (u (Fin.castLE ht i)) ≤ (t - 1 - i.1) * (r - 1) + 1 := by
  by_contra hall
  push Not at hall
  let v : Fin t ↪ V :=
    ⟨fun j ↦ u (Fin.castLE ht (Fin.rev j)),
      fun j₁ j₂ hEq ↦ Fin.rev_injective (Fin.castLE_injective ht (u.injective hEq))⟩
  have hv : ∀ j : Fin t, v j ∈ e := fun j ↦ hu _
  have hdeg : ∀ j : Fin t, j.1 * (r - 1) + 2 ≤ G.degree (v j) := fun j ↦ by
    have hlt := hall (Fin.rev j)
    have hrev : t - 1 - (Fin.rev j).1 = j.1 := by
      simp only [Fin.val_rev]
      omega
    dsimp only [v]
    rw [← hrev]
    exact Nat.succ_le_of_lt hlt
  exact hnot (exists_crownWithBase_of_degree_ge hr ht hG he v hv hdeg)

/-- In a `C_{1,k}^r`-free linear `r`-uniform hypergraph `H` (`2 ≤ r`, `k ≤ r`), for any edge
`e ∈ H.edges` and any enumeration `u : Fin r ↪ V` of `e`, there exists `i : Fin k` such that
`H.degree (u (Fin.castLE hk i)) ≤ (k - 1 - i.1) * (r - 1) + 1`. -/
theorem exists_degree_le_of_not_embeds {V : Type*} [DecidableEq V] {r k : ℕ}
    (hr : 2 ≤ r) (hk : k ≤ r) {H : UniformHypergraph r V} (hH : H.IsLinear)
    (hfree : ¬ (crownHypergraph r k hr hk).Embeds H)
    {e : Finset V} (he : e ∈ H.edges) (u : Fin r ↪ V) (hu : ∀ j : Fin r, u j ∈ e) :
    ∃ i : Fin k, H.degree (u (Fin.castLE hk i)) ≤ (k - 1 - i.1) * (r - 1) + 1 :=
  exists_degree_le_of_not_isCrownWithBase hr hk hH he
    (fun hbase ↦ hfree (hbase.embeds hr hk)) u hu

end EmptyAndLemmas

section DoubleCountingAndBounds

private lemma crown_rational_ineq {r t : ℕ} (hr : 2 ≤ r) (ht1 : 1 ≤ t) (ht : t ≤ r)
    (i : Fin t) :
    (r : ℝ) / (((t - 1) * (r - 1) + 1 : ℕ) : ℝ) ≤
      ((r - i.1 : ℕ) : ℝ) / (((t - 1 - i.1) * (r - 1) + 1 : ℕ) : ℝ) := by
  have hd0 : (0 : ℝ) < (((t - 1) * (r - 1) + 1 : ℕ) : ℝ) := by positivity
  have hd1 : (0 : ℝ) < (((t - 1 - i.1) * (r - 1) + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hd0 hd1]
  have hi_le_t1 : i.1 ≤ t - 1 := by omega
  have hi_le_r : i.1 ≤ r := by omega
  have h1 : (r : ℤ) * (((t - 1 - i.1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) + 1) ≤
      ((r - i.1 : ℕ) : ℤ) * (((t - 1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) + 1) := by
    zify [hr, ht1, ht, hi_le_t1, hi_le_r, show 1 ≤ r by omega]
    have hdiff :
        (r - i.1 : ℤ) * ((t - 1 : ℤ) * (r - 1 : ℤ) + 1) -
          (r : ℤ) * ((t - 1 - i.1 : ℤ) * (r - 1 : ℤ) + 1) =
        (i.1 : ℤ) * ((r : ℤ) * (r - t : ℤ) + (t : ℤ) - 2) := by ring
    have hrZ : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    have htZ : (t : ℤ) ≤ (r : ℤ) := by exact_mod_cast ht
    have hnonneg : 0 ≤ (i.1 : ℤ) * ((r : ℤ) * (r - t : ℤ) + (t : ℤ) - 2) := by
      have hfac : 0 ≤ (r : ℤ) * (r - t : ℤ) + (t : ℤ) - 2 := by
        rcases eq_or_lt_of_le ht1 with rfl | ht2
        · nlinarith
        · have ht2Z : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht2
          nlinarith
      nlinarith
    linarith
  exact_mod_cast h1

private lemma edge_sum_ge_of_not_isCrownWithBase {V : Type*} [DecidableEq V] {r k t : ℕ}
    (hr : 2 ≤ r) (ht1 : 1 ≤ t) (htk : t ≤ k) (hk : k ≤ r)
    {H : UniformHypergraph r V} (hH : H.IsLinear)
    {e : Finset V} (he : e ∈ H.edges) (hnot : ¬ IsCrownWithBase H e t) :
    (r : ℝ) / (((t - 1) * (r - 1) + 1 : ℕ) : ℝ) ≤
      ∑ v ∈ e, lowDegIndicator H ((k - 1) * (r - 1) + 2) v / (H.degree v : ℝ) := by
  let d : ℕ := (k - 1) * (r - 1) + 2
  obtain ⟨u, hu_mem, hu_img, hu_anti⟩ := exists_sorted_edge_order he
  obtain ⟨i, hi_deg⟩ :=
    exists_degree_le_of_not_isCrownWithBase hr (htk.trans hk) hH he hnot u hu_mem
  have hterm_ge : ∀ j : Fin r, i.1 ≤ j.1 →
      (1 : ℝ) / (((t - 1 - i.1) * (r - 1) + 1 : ℕ) : ℝ) ≤
        lowDegIndicator H d (u j) / (H.degree (u j) : ℝ) := fun j hj ↦ by
    have hij : Fin.castLE (htk.trans hk) i ≤ j := hj
    have hj_deg : H.degree (u j) ≤ (t - 1 - i.1) * (r - 1) + 1 :=
      (hu_anti hij).trans hi_deg
    have hj_lt_d : H.degree (u j) < d := by
      have hmul : (t - 1 - i.1) * (r - 1) ≤ (k - 1) * (r - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only [d]
      omega
    have hj_pos : 0 < H.degree (u j) := by
      rw [degree_def]
      exact card_pos.mpr ⟨e, mem_incEdges_iff.mpr ⟨he, hu_mem j⟩⟩
    rw [lowDegIndicator_of_lt hj_lt_d, one_div, one_div]
    refine inv_anti₀ (by positivity) ?_
    exact_mod_cast hj_deg
  let S : Finset (Fin r) := univ.filter (fun j : Fin r ↦ i.1 ≤ j.1)
  have hS_card : #S = r - i.1 := by
    have hbij : #S = #(Finset.range (r - i.1)) := by
      refine card_bij (fun j _ ↦ j.1 - i.1) ?_ ?_ ?_
      · intro j hj
        rw [mem_filter] at hj
        rw [mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ hEq
        rw [mem_filter] at hj₁ hj₂
        exact Fin.ext (by omega)
      · intro m hm
        rw [mem_range] at hm
        exact ⟨⟨m + i.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
    rw [hbij, card_range]
  have hsum_eq :
      ∑ v ∈ e, lowDegIndicator H d v / (H.degree v : ℝ) =
        ∑ j : Fin r, lowDegIndicator H d (u j) / (H.degree (u j) : ℝ) := by
    rw [← hu_img, sum_image (fun _ _ _ _ h ↦ u.injective h)]
  have hsum_nonneg : ∀ j : Fin r,
      0 ≤ lowDegIndicator H d (u j) / (H.degree (u j) : ℝ) := fun j ↦
    div_nonneg (lowDegIndicator_nonneg H d (u j)) (Nat.cast_nonneg _)
  calc (r : ℝ) / (((t - 1) * (r - 1) + 1 : ℕ) : ℝ)
      ≤ ((r - i.1 : ℕ) : ℝ) / (((t - 1 - i.1) * (r - 1) + 1 : ℕ) : ℝ) :=
          crown_rational_ineq hr ht1 (htk.trans hk) i
    _ = ∑ _j ∈ S, (1 : ℝ) / (((t - 1 - i.1) * (r - 1) + 1 : ℕ) : ℝ) := by
          rw [sum_const, hS_card, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ j ∈ S, lowDegIndicator H d (u j) / (H.degree (u j) : ℝ) :=
          sum_le_sum fun j hj ↦ hterm_ge j (mem_filter.mp hj).2
    _ ≤ ∑ j : Fin r, lowDegIndicator H d (u j) / (H.degree (u j) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ S) fun j _ _ ↦ hsum_nonneg j
    _ = ∑ v ∈ e, lowDegIndicator H d v / (H.degree v : ℝ) := hsum_eq.symm

/-- Edge-wise lower bound on `∑ v ∈ e, lowDegIndicator H d v / H.degree v` for `C_{1,k}^r`-free
linear `r`-uniform hypergraphs (`2 ≤ r`, `1 ≤ k ≤ r`), where `d = (k - 1) * (r - 1) + 2`. -/
theorem le_sum_edge_lowDegIndicator_div_degree {V : Type*} [DecidableEq V] {r k : ℕ}
    (hr : 2 ≤ r) (hk1 : 1 ≤ k) (hk : k ≤ r) {H : UniformHypergraph r V} (hH : H.IsLinear)
    (hfree : ¬ (crownHypergraph r k hr hk).Embeds H) {e : Finset V} (he : e ∈ H.edges) :
    (r : ℝ) / (((k - 1) * (r - 1) + 1 : ℕ) : ℝ) ≤
      ∑ v ∈ e, lowDegIndicator H ((k - 1) * (r - 1) + 2) v / (H.degree v : ℝ) :=
  edge_sum_ge_of_not_isCrownWithBase hr hk1 le_rfl hk hH he
    (fun hbase ↦ hfree (hbase.embeds hr hk))

/-- Double-counting upper bound on `∑ e ∈ H.edges, ∑ v ∈ e, lowDegIndicator H d v / H.degree v`,
safely handling isolated vertices (`H.degree v = 0`). -/
theorem sum_edge_lowDegIndicator_div_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (H : UniformHypergraph r V) (d : ℕ) :
    ∑ e ∈ H.edges, ∑ v ∈ e, lowDegIndicator H d v / (H.degree v : ℝ) ≤
      ((Fintype.card V - highDegCount H d : ℕ) : ℝ) := by
  have hswap :
      ∑ e ∈ H.edges, ∑ v ∈ e, lowDegIndicator H d v / (H.degree v : ℝ) =
        ∑ v : V, (H.degree v : ℝ) * (lowDegIndicator H d v / (H.degree v : ℝ)) := by
    calc ∑ e ∈ H.edges, ∑ v ∈ e, lowDegIndicator H d v / (H.degree v : ℝ)
        = ∑ e ∈ H.edges, ∑ v : V,
            if v ∈ e then lowDegIndicator H d v / (H.degree v : ℝ) else 0 := by
              refine sum_congr rfl fun e _ ↦ ?_
              rw [sum_ite_mem, univ_inter]
      _ = ∑ v : V, ∑ e ∈ H.edges,
            if v ∈ e then lowDegIndicator H d v / (H.degree v : ℝ) else 0 := sum_comm
      _ = ∑ v : V, ∑ _e ∈ H.incEdges v, lowDegIndicator H d v / (H.degree v : ℝ) := by
            refine sum_congr rfl fun v _ ↦ ?_
            rw [incEdges_def, sum_filter]
      _ = ∑ v : V, (H.degree v : ℝ) * (lowDegIndicator H d v / (H.degree v : ℝ)) := by
            refine sum_congr rfl fun v _ ↦ ?_
            rw [sum_const, ← degree_def, nsmul_eq_mul]
  rw [hswap, ← sum_lowDegIndicator_eq_card_sub_highDegCount H d]
  refine sum_le_sum fun v _ ↦ ?_
  by_cases hv : H.degree v = 0
  · simp [hv, lowDegIndicator_nonneg]
  · have hpos : (H.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv
    rw [mul_div_cancel₀ _ hpos]

/-- Weighted localized refinement of the linear Turán bound for `C_{1,k}^r`-free linear
`r`-uniform hypergraphs (`2 ≤ r`, `1 ≤ k ≤ r`). -/
theorem sum_inv_crownBaseOrder_le {V : Type*} [Fintype V] [DecidableEq V] {r k : ℕ}
    (hr : 2 ≤ r) (hk1 : 1 ≤ k) (hk : k ≤ r) {H : UniformHypergraph r V} (hH : H.IsLinear)
    (hfree : ¬ (crownHypergraph r k hr hk).Embeds H) :
    ∑ e ∈ H.edges, (1 : ℝ) / ((crownBaseOrder H e * (r - 1) + 1 : ℕ) : ℝ) ≤
      ((Fintype.card V - highDegCount H ((k - 1) * (r - 1) + 2) : ℕ) : ℝ) / (r : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  let d : ℕ := ((m + 1) - 1) * (r - 1) + 2
  have hweighted_sum :
      (r : ℝ) * ∑ e ∈ H.edges, (1 : ℝ) / ((crownBaseOrder H e * (r - 1) + 1 : ℕ) : ℝ) ≤
        ∑ e ∈ H.edges, ∑ v ∈ e, lowDegIndicator H d v / (H.degree v : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun e he ↦ ?_
    let t : ℕ := crownBaseOrder H e + 1
    have ht1 : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
    have htk : t ≤ m + 1 := Nat.succ_le_of_lt (crownBaseOrder_lt_of_not_embeds hr hk hfree he)
    have hnot : ¬ IsCrownWithBase H e t :=
      not_isCrownWithBase_of_crownBaseOrder_lt (Nat.lt_succ_self (crownBaseOrder H e))
        (htk.trans hk)
    have hstep := edge_sum_ge_of_not_isCrownWithBase hr ht1 htk hk hH he hnot
    have hsub : t - 1 = crownBaseOrder H e := Nat.add_sub_cancel _ 1
    rwa [hsub, ← mul_one_div] at hstep
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  rw [le_div_iff₀ hrpos, mul_comm]
  exact hweighted_sum.trans (sum_edge_lowDegIndicator_div_degree_le H d)

/-- Every `C_{1,k}^r`-free linear `r`-uniform hypergraph `H` (`2 ≤ r`, `1 ≤ k ≤ r`) on `V`
satisfies `#H.edges ≤ ((k - 1) * (r - 1) + 1) * (|V| - s) / r`, where
`s = highDegCount H ((k - 1) * (r - 1) + 2)`. -/
theorem card_edges_le_crown_bound {V : Type*} [Fintype V] [DecidableEq V] {r k : ℕ}
    (hr : 2 ≤ r) (hk1 : 1 ≤ k) (hk : k ≤ r) {H : UniformHypergraph r V} (hH : H.IsLinear)
    (hfree : ¬ (crownHypergraph r k hr hk).Embeds H) :
    (#H.edges : ℝ) ≤
      (((k - 1) * (r - 1) + 1 : ℕ) : ℝ) *
        ((Fintype.card V - highDegCount H ((k - 1) * (r - 1) + 2) : ℕ) : ℝ) / (r : ℝ) := by
  have hsum := sum_inv_crownBaseOrder_le hr hk1 hk hH hfree
  have hle :
      (#H.edges : ℝ) / (((k - 1) * (r - 1) + 1 : ℕ) : ℝ) ≤
        ∑ e ∈ H.edges, (1 : ℝ) / ((crownBaseOrder H e * (r - 1) + 1 : ℕ) : ℝ) := by
    calc (#H.edges : ℝ) / (((k - 1) * (r - 1) + 1 : ℕ) : ℝ)
        = ∑ _e ∈ H.edges, (1 : ℝ) / (((k - 1) * (r - 1) + 1 : ℕ) : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ e ∈ H.edges, (1 : ℝ) / ((crownBaseOrder H e * (r - 1) + 1 : ℕ) : ℝ) := by
            refine sum_le_sum fun e he ↦ ?_
            have hke : crownBaseOrder H e ≤ k - 1 :=
              Nat.le_pred_of_lt (crownBaseOrder_lt_of_not_embeds hr hk hfree he)
            rw [one_div, one_div]
            refine inv_anti₀ (by positivity) ?_
            exact_mod_cast Nat.succ_le_succ (Nat.mul_le_mul_right (r - 1) hke)
  have hcombined := hle.trans hsum
  have hcpos : (0 : ℝ) < (((k - 1) * (r - 1) + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hcpos] at hcombined
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  calc (#H.edges : ℝ)
      ≤ ((Fintype.card V - highDegCount H ((k - 1) * (r - 1) + 2) : ℕ) : ℝ) / (r : ℝ) *
          (((k - 1) * (r - 1) + 1 : ℕ) : ℝ) := hcombined
    _ = (((k - 1) * (r - 1) + 1 : ℕ) : ℝ) *
          ((Fintype.card V - highDegCount H ((k - 1) * (r - 1) + 2) : ℕ) : ℝ) / (r : ℝ) := by
          ring

/-- Natural-number cleared-denominator form of `card_edges_le_crown_bound`. -/
theorem card_edges_mul_le_crown_bound {V : Type*} [Fintype V] [DecidableEq V] {r k : ℕ}
    (hr : 2 ≤ r) (hk1 : 1 ≤ k) (hk : k ≤ r) {H : UniformHypergraph r V} (hH : H.IsLinear)
    (hfree : ¬ (crownHypergraph r k hr hk).Embeds H) :
    r * #H.edges ≤
      ((k - 1) * (r - 1) + 1) * (Fintype.card V - highDegCount H ((k - 1) * (r - 1) + 2)) := by
  have hreal := card_edges_le_crown_bound hr hk1 hk hH hfree
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  rw [le_div_iff₀ hrpos, mul_comm] at hreal
  exact_mod_cast hreal

/-- Extremal-witness upper bound: any extremal `C_{1,k}^r`-free linear `r`-uniform hypergraph `H`
on `Fin n` attaining `linearExtremalNumber` (`2 ≤ r`, `1 ≤ k ≤ r`) satisfies
`ex_r^{lin}(n, C_{1,k}^r) ≤ ((k - 1) * (r - 1) + 1) * (n - s) / r` with
`s = highDegCount H ((k - 1) * (r - 1) + 2)`. -/
theorem linearExtremalNumber_crown_le_of_attains {r k n : ℕ}
    (hr : 2 ≤ r) (hk1 : 1 ≤ k) (hk : k ≤ r)
    {H : UniformHypergraph r (Fin n)} (hH : H.IsLinear)
    (hfree : ¬ (crownHypergraph r k hr hk).Embeds H)
    (hatt : #H.edges = linearExtremalNumber (crownHypergraph r k hr hk) n) :
    (linearExtremalNumber (crownHypergraph r k hr hk) n : ℝ) ≤
      (((k - 1) * (r - 1) + 1 : ℕ) : ℝ) *
        ((n - highDegCount H ((k - 1) * (r - 1) + 2) : ℕ) : ℝ) / (r : ℝ) := by
  rw [← hatt]
  simpa only [Fintype.card_fin] using card_edges_le_crown_bound hr hk1 hk hH hfree

/-- For `2 ≤ r` and `1 ≤ k ≤ r`, there exists an extremal `C_{1,k}^r`-free linear `r`-uniform
hypergraph `H` on `Fin n` attaining `linearExtremalNumber (crownHypergraph r k hr hk) n`, and for
`s = highDegCount H ((k - 1) * (r - 1) + 2)`,
`ex_r^{lin}(n, C_{1,k}^r) ≤ ((k - 1) * (r - 1) + 1) * (n - s) / r`. -/
theorem linearExtremalNumber_crown_le {r k : ℕ} (hr : 2 ≤ r) (hk1 : 1 ≤ k) (hk : k ≤ r)
    (n : ℕ) :
    ∃ H : UniformHypergraph r (Fin n),
      H.IsLinear ∧ ¬ (crownHypergraph r k hr hk).Embeds H ∧
      #H.edges = linearExtremalNumber (crownHypergraph r k hr hk) n ∧
      (linearExtremalNumber (crownHypergraph r k hr hk) n : ℝ) ≤
        (((k - 1) * (r - 1) + 1 : ℕ) : ℝ) *
          ((n - highDegCount H ((k - 1) * (r - 1) + 2) : ℕ) : ℝ) / (r : ℝ) := by
  obtain ⟨H, hH, hfree, hatt⟩ := exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber
    (not_embeds_crownHypergraph_empty hr hk (Fin n))
  exact ⟨H, hH, hfree, hatt, linearExtremalNumber_crown_le_of_attains hr hk1 hk hH hfree hatt⟩

/-- Pure-`n` corollary of `linearExtremalNumber_crown_le` dropping the nonnegative high-degree
correction `s ≥ 0`. -/
theorem linearExtremalNumber_crown_le_pure_n {r k : ℕ} (hr : 2 ≤ r) (hk1 : 1 ≤ k) (hk : k ≤ r)
    (n : ℕ) :
    (linearExtremalNumber (crownHypergraph r k hr hk) n : ℝ) ≤
      (((k - 1) * (r - 1) + 1 : ℕ) : ℝ) * (n : ℝ) / (r : ℝ) := by
  obtain ⟨H, _, _, _, hle⟩ := linearExtremalNumber_crown_le hr hk1 hk n
  have hsub : ((n - highDegCount H ((k - 1) * (r - 1) + 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.sub_le n _
  have hc : (0 : ℝ) ≤ (((k - 1) * (r - 1) + 1 : ℕ) : ℝ) := by positivity
  have hrpos : (0 : ℝ) ≤ (r : ℝ) := by positivity
  exact hle.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub hc) hrpos)

end DoubleCountingAndBounds

end Papers.arxiv_2604_10467
