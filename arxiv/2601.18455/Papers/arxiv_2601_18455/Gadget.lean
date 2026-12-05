module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Tianying Xie,
   "Saturation numbers for $3$-uniform Berge-$K_4$", arXiv:2601.18455,
   https://arxiv.org/abs/2601.18455. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18455.Deciders
public import PaperLib.Combinatorics.Hypergraph.TightPath

import Mathlib.Tactic.FinCases

/-!
# Gadget $\mathcal{T}$ Saturation Lemmas and Extremal Upper-Bound Constructions

This module proves the saturation properties of the $2$-edge attachment gadget $\mathcal{T}$,
constructs the odd-order and even-order Berge-$K_4$-saturated $3$-uniform hypergraph families
establishing $\mathrm{sat}_3(n, \mathrm{Berge}\text{-}K_4) \le n$ for all $n \ge 5$, determines
$\mathrm{sat}_3(5, \mathrm{Berge}\text{-}K_4) = 5$ and
$\mathrm{sat}_3(6, \mathrm{Berge}\text{-}K_4) = 5$, and proves degree-$2$ twin cancellation for
`addTCopies` (`arXiv:2601.18455v1`), all under standard Lean axioms.

## Main declarations

- **Gadget $\mathcal{T}$ saturation**: `canAddT_mem_incNeighbors`, `isBergeFree_addTCopies`,
  `canAddT_addTCopies`, `canAddT_addTCopies_nat`, `not_isBergeSaturated_addTTwoPairs`.
- **Extremal constructions & upper bounds**: `oddBaseHypergraph`, `oddExtremalHypergraph`,
  `evenBaseHypergraph`, `evenExtremalHypergraph`, `orderSixBaseHypergraph`,
  `bergeSaturationNumber_five_eq_five`, `bergeSaturationNumber_six_eq_five`,
  `bergeSaturationNumber_le_self`.
- **Degree-$2$ twin cancellation**: `IsDegTwoTwinVertex`, `HasDegTwoTwin`, `decideHasDegTwoTwin`,
  `isDegTwoTwinVertex_iso_iff`, `addTCopiesBaseIso`, `addTCopies_isIso_imp_base_isIso`,
  `addTCopies_isIso_imp_card_eq_and_base_isIso`.

## Source correspondence

- `saturation_numbers_for_Berge_K4-260126.tex`, Section 2 (`ref:Claim u v adjacent`,
  `Lemma: Add T`, `Construction: odd n`, `Construction: even n`), Theorem 1.1 (`mainthm`), and
  Appendix A (`Table: Extremal hypergraphs`).
-/

public section

namespace Papers.arxiv_2601_18455

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Core-partner degree helpers and gadget $\mathcal{T}$ adjacency -/

section GadgetSaturation

variable {V : Type*}

private lemma ne_of_mem_notMem {α : Type*} {s t : Finset α} {x : α} (hx : x ∈ s) (hnot : x ∉ t) :
    s ≠ t := fun h ↦ hnot (h ▸ hx)

private lemma three_le_degree_of_three_edges [DecidableEq V] {H : UniformHypergraph 3 V} {z : V}
    {e₁ e₂ e₃ : H.edges} (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (hz₁ : z ∈ e₁.1) (hz₂ : z ∈ e₂.1) (hz₃ : z ∈ e₃.1) : 3 ≤ H.degree z := by
  have hsub : ({e₁.1, e₂.1, e₃.1} : Finset (Finset V)) ⊆ H.incEdges z := fun e he ↦ by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact mem_incEdges_iff.mpr ⟨Subtype.property _, ‹_›⟩
  have hcard : #({e₁.1, e₂.1, e₃.1} : Finset (Finset V)) = 3 := by
    rw [card_insert_of_notMem (by simp [Subtype.val_injective.ne h₁₂,
      Subtype.val_injective.ne h₁₃]), card_pair (Subtype.val_injective.ne h₂₃)]
  rw [degree_def]; exact hcard.symm.trans_le (card_le_card hsub)

private lemma not_three_ne_in_pair {α : Type*} {e₁ e₂ e₃ f₁ f₂ : α} (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) (m₁ : e₁ = f₁ ∨ e₁ = f₂) (m₂ : e₂ = f₁ ∨ e₂ = f₂)
    (m₃ : e₃ = f₁ ∨ e₃ = f₂) : False := by
  rcases m₁ with rfl | rfl <;> rcases m₂ with rfl | rfl <;> rcases m₃ with rfl | rfl <;>
    contradiction

private lemma mem_inl_uv_of_deg_ge_three_of_adj_inr [DecidableEq V] {H : UniformHypergraph 3 V}
    {u v : V} (huv : u ≠ v) {j : Fin 2} {z : V ⊕ Fin 2} (hdeg : 3 ≤ (addT H u v huv).degree z)
    {e : Finset (V ⊕ Fin 2)} (he : e ∈ (addT H u v huv).edges) (hj : Sum.inr j ∈ e) (hz : z ∈ e) :
    z = Sum.inl u ∨ z = Sum.inl v := by
  rcases (mem_addT_edges_iff huv).mp he with ⟨_, _, rfl⟩ | hEq
  · simp at hj
  · have hno (k : Fin 2) : z ≠ Sum.inr k := by rintro rfl; rw [degree_addT_inr] at hdeg; omega
    rcases hEq with rfl | rfl <;> simp only [mem_insert, mem_singleton] at hz
    · exact Or.inl (hz.resolve_right fun h ↦ h.elim (hno 0) (hno 1))
    · exact Or.inr (hz.resolve_right fun h ↦ h.elim (hno 0) (hno 1))

private lemma not_isGoodPair_addT_inl_inr [DecidableEq V] {H : UniformHypergraph 3 V}
    {u v w : V} (huv : u ≠ v) (hw : w = u ∨ w = v) (j : Fin 2) :
    ¬ IsGoodPair (addT H u v huv) (Sum.inl w) (Sum.inr j) := fun hg ↦ by
  rcases isGoodPair_iff_explicit.mp hg with
    ⟨_, x, y, hxu, _, hyu, _, hxy, e₁₃, e₁₄, e₂₃, e₂₄, e₃₄,
      _, d₂, _, d₄, _, d₆, d₇, _, d₉, d₁₀, _, m₂, _, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀⟩
  have hx_uv := mem_inl_uv_of_deg_ge_three_of_adj_inr huv
    (three_le_degree_of_three_edges d₂ d₄ d₉ m₂ m₆ m₉) e₂₃.2 m₅ m₆
  have hy_uv := mem_inl_uv_of_deg_ge_three_of_adj_inr huv
    (three_le_degree_of_three_edges d₆ d₇ d₁₀ m₄ m₈ m₁₀) e₂₄.2 m₇ m₈
  rcases hw with rfl | rfl
  · exact hxy ((hx_uv.resolve_left hxu).trans (hy_uv.resolve_left hyu).symm)
  · exact hxy ((hx_uv.resolve_right hxu).trans (hy_uv.resolve_right hyu).symm)

private lemma not_isGoodPair_addT_inr_inr [DecidableEq V] {H : UniformHypergraph 3 V}
    {u v : V} (huv : u ≠ v) : ¬ IsGoodPair (addT H u v huv) (Sum.inr 0) (Sum.inr 1) := fun hg ↦ by
  rcases isGoodPair_iff_explicit.mp hg with
    ⟨_, _, _, _, _, _, _, _, e₁₃, e₁₄, e₂₃, _, _,
      d₁, d₂, _, _, d₅, _, _, _, _, _, m₁, _, m₃, _, m₅, _, _, _, _, _⟩
  have htwo {e : Finset (V ⊕ Fin 2)} (he : e ∈ (addT H u v huv).edges)
      (hj : ∃ j : Fin 2, Sum.inr j ∈ e) :
      e = {Sum.inl u, Sum.inr 0, Sum.inr 1} ∨ e = {Sum.inl v, Sum.inr 0, Sum.inr 1} := by
    rcases hj with ⟨j, hj⟩; rcases (mem_addT_edges_iff huv).mp he with ⟨_, _, rfl⟩ | hEq
    · simp at hj
    · exact hEq
  exact not_three_ne_in_pair (Subtype.val_injective.ne d₁) (Subtype.val_injective.ne d₂)
    (Subtype.val_injective.ne d₅) (htwo e₁₃.2 ⟨0, m₁⟩) (htwo e₁₄.2 ⟨0, m₃⟩) (htwo e₂₃.2 ⟨1, m₅⟩)

/-- If $\mathcal{T}$ can be added to `H` on `(u, v)`, then `v ∈ incNeighbors H u`. -/
theorem canAddT_mem_incNeighbors [DecidableEq V] {H : UniformHypergraph 3 V} {u v : V}
    (h : CanAddT H u v) : v ∈ incNeighbors H u := by
  have huv : u ≠ v := h.ne
  have hsat : (addT H u v huv).IsBergeSaturated bergeK4Graph := (canAddT_iff.mp h).2
  have hnot₁ : ({Sum.inl u, Sum.inl v, Sum.inr 0} : Finset (V ⊕ Fin 2)) ∉
      (addT H u v huv).edges := by
    rw [mem_addT_edges_iff]; rintro (⟨_, _, hEq⟩ | hEq | hEq)
    · exact ne_of_mem_notMem (x := Sum.inr 0) (by simp) (by simp) hEq.symm
    all_goals exact ne_of_mem_notMem (x := Sum.inr 1) (by simp) (by simp) hEq.symm
  have hgood_uv : IsGoodPair (addT H u v huv) (Sum.inl u) (Sum.inl v) := by
    rcases exists_isGoodPair_of_notMem_saturated hsat (Sum.inl_injective.ne huv)
        Sum.inl_ne_inr Sum.inl_ne_inr hnot₁ with hg | hg | hg
    · exact hg
    · exact absurd hg (not_isGoodPair_addT_inl_inr huv (Or.inr rfl) 0)
    · exact absurd hg (not_isGoodPair_addT_inl_inr huv (Or.inl rfl) 0)
  obtain ⟨x₀, hx₀u, hx₀v⟩ : ∃ x₀ : V, x₀ ≠ u ∧ x₀ ≠ v := by
    rcases isGoodPair_iff_explicit.mp hgood_uv with
      ⟨_, x, _, hxu, hxv, _, _, _, e₁₃, _, e₂₃, _, e₃₄,
        _, d₂, _, d₄, _, _, _, _, d₉, _, _, m₂, _, _, _, m₆, _, _, m₉, _⟩
    have hdx := three_le_degree_of_three_edges d₂ d₄ d₉ m₂ m₆ m₉
    rcases x with x₀ | j
    · exact ⟨x₀, fun hEq ↦ hxu (congrArg Sum.inl hEq), fun hEq ↦ hxv (congrArg Sum.inl hEq)⟩
    · rw [degree_addT_inr] at hdx; omega
  have hnot₂ : ({Sum.inr 0, Sum.inr 1, Sum.inl x₀} : Finset (V ⊕ Fin 2)) ∉
      (addT H u v huv).edges := by
    rw [mem_addT_edges_iff]; rintro (⟨_, _, hEq⟩ | hEq | hEq)
    · exact ne_of_mem_notMem (x := Sum.inr 0) (by simp) (by simp) hEq.symm
    · exact ne_of_mem_notMem (x := Sum.inl x₀) (by simp) (by simp [hx₀u]) hEq
    · exact ne_of_mem_notMem (x := Sum.inl x₀) (by simp) (by simp [hx₀v]) hEq
  obtain ⟨j, hgood_jx⟩ : ∃ j : Fin 2, IsGoodPair (addT H u v huv) (Sum.inr j) (Sum.inl x₀) := by
    rcases exists_isGoodPair_of_notMem_saturated hsat (Sum.inr_injective.ne (by decide))
        Sum.inr_ne_inl Sum.inr_ne_inl hnot₂ with hg | hg | hg
    · exact absurd hg (not_isGoodPair_addT_inr_inr huv)
    · exact ⟨1, hg⟩
    · exact ⟨0, hg⟩
  rcases isGoodPair_iff_explicit.mp hgood_jx with
    ⟨_, p, q, _, _, _, _, hpq, e₁₃, e₁₄, e₂₃, e₂₄, e₃₄,
      _, d₂, _, d₄, _, d₆, d₇, _, d₉, d₁₀, m₁, m₂, m₃, m₄, _, m₆, _, m₈, m₉, m₁₀⟩
  have hp_uv := mem_inl_uv_of_deg_ge_three_of_adj_inr huv
    (three_le_degree_of_three_edges d₂ d₄ d₉ m₂ m₆ m₉) e₁₃.2 m₁ m₂
  have hq_uv := mem_inl_uv_of_deg_ge_three_of_adj_inr huv
    (three_le_degree_of_three_edges d₆ d₇ d₁₀ m₄ m₈ m₁₀) e₁₄.2 m₃ m₄
  have huv_mem : Sum.inl u ∈ e₃₄.1 ∧ Sum.inl v ∈ e₃₄.1 := by
    rcases hp_uv with rfl | rfl <;> rcases hq_uv with rfl | rfl <;>
      first | exact absurd rfl hpq | exact ⟨m₉, m₁₀⟩ | exact ⟨m₁₀, m₉⟩
  rcases (mem_addT_edges_iff huv).mp e₃₄.2 with ⟨e₀, he₀, hEq⟩ | hEq | hEq
  · rw [← hEq] at huv_mem
    exact mem_incNeighbors_iff.mpr ⟨huv.symm, e₀, he₀,
      by simpa using huv_mem.1, by simpa using huv_mem.2⟩
  · exact absurd hEq (ne_of_mem_notMem huv_mem.2 (by simp [huv.symm]))
  · exact absurd hEq (ne_of_mem_notMem huv_mem.1 (by simp [huv]))

/-- If `H` is Berge-$K_4$-free, attaching `k` copies of $\mathcal{T}$ preserves
Berge-$K_4$-freeness. -/
theorem isBergeFree_addTCopies [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) {u v : V} (huv : u ≠ v) (k : ℕ) :
    (addTCopies H u v huv k).IsBergeFree bergeK4Graph := by
  rw [isBergeFree_iff, containsBerge_iff]; rintro ⟨b⟩
  have hex3 : ∀ m : Fin 4, ∃ p₁ p₂ p₃ : bergeK4Graph.edgeSet,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ m ∈ p₁.1 ∧ m ∈ p₂.1 ∧ m ∈ p₃.1 := by decide
  have hinl (m : Fin 4) : ∃ w : V, b.toVert m = Sum.inl w := by
    rcases hex3 m with ⟨p₁, p₂, p₃, h12, h13, h23, hm1, hm2, hm3⟩
    have hd := three_le_degree_of_three_edges (b.toEdge.injective.ne h12)
      (b.toEdge.injective.ne h13) (b.toEdge.injective.ne h23)
      (b.mem_toEdge p₁ hm1) (b.mem_toEdge p₂ hm2) (b.mem_toEdge p₃ hm3)
    rcases hx : b.toVert m with w | ⟨i, j⟩ <;>
      [exact ⟨w, rfl⟩; (rw [hx, degree_addTCopies_inr] at hd; omega)]
  choose fv hfv using hinl
  have hfv_inj : Function.Injective fv := fun m₁ m₂ hEq ↦
    b.toVert.injective (by rw [hfv m₁, hfv m₂, hEq])
  have hedge_in_H (p : bergeK4Graph.edgeSet) :
      ∃ e₀ ∈ H.edges, e₀.map Function.Embedding.inl = (b.toEdge p).1 := by
    rcases p with ⟨p, hp⟩; refine Sym2.ind (fun m₁ m₂ hm ↦ ?_) p hp
    have hw_ne : fv m₁ ≠ fv m₂ := hfv_inj.ne (bergeK4Graph.mem_edgeSet.mp hm)
    have hm₁ := hfv m₁ ▸ b.mem_toEdge ⟨s(m₁, m₂), hm⟩ (Sym2.mem_mk_left _ _)
    have hm₂ := hfv m₂ ▸ b.mem_toEdge ⟨s(m₁, m₂), hm⟩ (Sym2.mem_mk_right _ _)
    rcases (mem_addTCopies_edges_iff huv k).mp (b.toEdge ⟨s(m₁, m₂), hm⟩).2 with
      ⟨e₀, he₀, hEq⟩ | ⟨i, hEq⟩
    · exact ⟨e₀, he₀, hEq⟩
    · rcases hEq with hEq | hEq <;> rw [hEq] at hm₁ hm₂ <;>
        simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hm₁ hm₂ <;>
        exact absurd (hm₁.trans hm₂.symm) hw_ne
  choose fe hfe_mem hfe_eq using hedge_in_H
  exact (isBergeFree_iff.mp hfree) (containsBerge_iff.mpr
    ⟨{ toVert := ⟨fv, hfv_inj⟩
       toEdge := ⟨fun p ↦ ⟨fe p, hfe_mem p⟩, fun p₁ p₂ hEq ↦ b.toEdge.injective
         (Subtype.ext ((hfe_eq p₁).symm.trans
           ((congrArg (Finset.map Function.Embedding.inl ∘ Subtype.val) hEq).trans (hfe_eq p₂))))⟩
       mem_toEdge := fun p m hm ↦ by
         have hin := b.mem_toEdge p hm
         rw [hfv m, ← hfe_eq p] at hin
         exact (Finset.mem_map' Function.Embedding.inl).mp hin }⟩)

private lemma isGoodPair_map_emb {U W : Type*} {H₁ : UniformHypergraph 3 U}
    {H₂ : UniformHypergraph 3 W} (ψ : U ↪ W) (he : ∀ e ∈ H₁.edges, e.map ψ ∈ H₂.edges)
    {a b : U} (hg : IsGoodPair H₁ a b) : IsGoodPair H₂ (ψ a) (ψ b) := by
  rcases isGoodPair_iff.mp hg with ⟨bM, ha, hb⟩
  exact isGoodPair_iff.mpr
    ⟨{ toVert := bM.toVert.trans ψ
       toEdge := ⟨fun p ↦ ⟨(bM.toEdge p).1.map ψ, he _ (bM.toEdge p).2⟩, fun _ _ hEq ↦
         bM.toEdge.injective (Subtype.ext (Finset.map_injective ψ (Subtype.mk.inj hEq)))⟩
       mem_toEdge := fun p _ hw ↦ mem_map.mpr ⟨bM.toVert _, bM.mem_toEdge p hw, rfl⟩ },
     by simp [ha], by simp [hb]⟩

private lemma isGoodPair_of_mem_triple_symm [DecidableEq V] {H : UniformHypergraph 3 V}
    {a b c x y : V} (hx : x ∈ ({a, b, c} : Finset V)) (hy : y ∈ ({a, b, c} : Finset V))
    (hg : IsGoodPair H x y) : IsGoodPair H a b ∨ IsGoodPair H b c ∨ IsGoodPair H a c := by
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
    | exact absurd rfl hg.ne | exact Or.inl hg | exact Or.inl hg.symm
    | exact Or.inr (Or.inl hg) | exact Or.inr (Or.inl hg.symm)
    | exact Or.inr (Or.inr hg) | exact Or.inr (Or.inr hg.symm)

/-- If $\mathcal{T}$ can be added on `(u, v)` in a Berge-$K_4$-saturated `3`-graph `H`, then for
every `1 ≤ k`, `addTCopies H u v h.ne k` is Berge-$K_4$-saturated. -/
theorem canAddT_addTCopies [DecidableEq V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) {u v : V} (h : CanAddT H u v) {k : ℕ}
    (hk : 1 ≤ k) : (addTCopies H u v h.ne k).IsBergeSaturated bergeK4Graph := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk; induction m with
  | zero => exact (addTCopiesOneIso H h.ne).isBergeSaturated_iff.mpr (canAddT_iff.mp h).2
  | succ m ih =>
    let k' := m + 1
    rw [isBergeSaturated_bergeK4Graph_iff]
    refine ⟨isBergeFree_addTCopies (isBergeSaturated_iff.mp hsat).1 h.ne (k' + 1),
      fun a b c hab hbc hac hnot ↦ ?_⟩
    by_cases hex : ∃ i₀ : Fin (k' + 1),
        Sum.inr (i₀, (0 : Fin 2)) ∉ ({a, b, c} : Finset _) ∧
        Sum.inr (i₀, (1 : Fin 2)) ∉ ({a, b, c} : Finset _)
    · rcases hex with ⟨i₀, hi₀0, hi₀1⟩
      let ψ : (V ⊕ Fin k' × Fin 2) ↪ (V ⊕ Fin (k' + 1) × Fin 2) :=
        ⟨Sum.map id (Prod.map i₀.succAbove id), Function.Injective.sumMap Function.injective_id
          (Fin.succAbove_right_injective.prodMap Function.injective_id)⟩
      have hψ_edges : ∀ e ∈ (addTCopies H u v h.ne k').edges,
          e.map ψ ∈ (addTCopies H u v h.ne (k' + 1)).edges := fun e he ↦ by
        rw [mem_addTCopies_edges_iff] at he ⊢
        rcases he with ⟨e₀, he₀, rfl⟩ | ⟨i, rfl | rfl⟩
        · exact Or.inl ⟨e₀, he₀, by ext (_ | _) <;> simp [ψ]⟩
        · exact Or.inr ⟨i₀.succAbove i, Or.inl (by ext (_ | _) <;> simp [ψ])⟩
        · exact Or.inr ⟨i₀.succAbove i, Or.inr (by ext (_ | _) <;> simp [ψ])⟩
      have hpre : ∀ z ∈ ({a, b, c} : Finset _), ∃ z' : V ⊕ Fin k' × Fin 2, ψ z' = z := by
        rintro (w | ⟨i, j⟩) hz
        · exact ⟨Sum.inl w, rfl⟩
        · have hii₀ : i ≠ i₀ := by rintro rfl; fin_cases j <;> [exact hi₀0 hz; exact hi₀1 hz]
          rcases Fin.exists_succAbove_eq hii₀ with ⟨i', rfl⟩; exact ⟨Sum.inr (i', j), rfl⟩
      rcases hpre a (by simp), hpre b (by simp), hpre c (by simp) with
        ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩
      have hnot' : ({a', b', c'} : Finset _) ∉ (addTCopies H u v h.ne k').edges := fun hmem ↦
        hnot ((show ({a', b', c'} : Finset _).map ψ = {ψ a', ψ b', ψ c'} by ext z; simp) ▸
          hψ_edges _ hmem)
      rcases exists_isGoodPair_of_notMem_saturated ih (fun hEq ↦ hab (congrArg ψ hEq))
          (fun hEq ↦ hbc (congrArg ψ hEq)) (fun hEq ↦ hac (congrArg ψ hEq)) hnot' with
        hg | hg | hg
      · exact Or.inl (isGoodPair_map_emb ψ hψ_edges hg)
      · exact Or.inr (Or.inl (isGoodPair_map_emb ψ hψ_edges hg))
      · exact Or.inr (Or.inr (isGoodPair_map_emb ψ hψ_edges hg))
    · push Not at hex
      have h_hit (i : Fin (k' + 1)) : ∃ j : Fin 2, Sum.inr (i, j) ∈ ({a, b, c} : Finset _) :=
        if h0 : Sum.inr (i, (0 : Fin 2)) ∈ ({a, b, c} : Finset _) then ⟨0, h0⟩ else ⟨1, hex i h0⟩
      let i₁ : Fin (k' + 1) := ⟨0, by omega⟩
      let i₂ : Fin (k' + 1) := ⟨1, by omega⟩
      have hi₁₂ : i₁ ≠ i₂ := fun hEq ↦ by simpa [i₁, i₂] using congrArg Fin.val hEq
      rcases h_hit i₁, h_hit i₂ with ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩
      rcases mem_incNeighbors_iff.mp (canAddT_mem_incNeighbors h) with ⟨_, e₀, he₀, hu₀, hv₀⟩
      let G := addTCopies H u v h.ne (k' + 1)
      let f₁₃ : G.edges := ⟨{Sum.inl u, Sum.inr (i₁, 0), Sum.inr (i₁, 1)},
        (mem_addTCopies_edges_iff h.ne _).mpr (Or.inr ⟨i₁, Or.inl rfl⟩)⟩
      let f₁₄ : G.edges := ⟨{Sum.inl v, Sum.inr (i₁, 0), Sum.inr (i₁, 1)},
        (mem_addTCopies_edges_iff h.ne _).mpr (Or.inr ⟨i₁, Or.inr rfl⟩)⟩
      let f₂₃ : G.edges := ⟨{Sum.inl u, Sum.inr (i₂, 0), Sum.inr (i₂, 1)},
        (mem_addTCopies_edges_iff h.ne _).mpr (Or.inr ⟨i₂, Or.inl rfl⟩)⟩
      let f₂₄ : G.edges := ⟨{Sum.inl v, Sum.inr (i₂, 0), Sum.inr (i₂, 1)},
        (mem_addTCopies_edges_iff h.ne _).mpr (Or.inr ⟨i₂, Or.inr rfl⟩)⟩
      let f₃₄ : G.edges := ⟨e₀.map Function.Embedding.inl,
        (mem_addTCopies_edges_iff h.ne _).mpr (Or.inl ⟨e₀, he₀, rfl⟩)⟩
      have hd_uv (g₁ g₂ : G.edges) (i : Fin (k' + 1))
          (hg₁ : g₁.1 = {Sum.inl u, Sum.inr (i, 0), Sum.inr (i, 1)})
          (hg₂ : g₂.1 = {Sum.inl v, Sum.inr (i, 0), Sum.inr (i, 1)}) : g₁ ≠ g₂ :=
        fun hEq ↦ ne_of_mem_notMem (x := Sum.inl u) (by simp) (by simp [h.ne])
          (hg₁.symm.trans ((congrArg Subtype.val hEq).trans hg₂))
      have hd_i {g₁ g₂ : G.edges} (hm : Sum.inr (i₁, (0 : Fin 2)) ∈ g₁.1)
          (hcases : g₂ = f₂₃ ∨ g₂ = f₂₄) : g₁ ≠ g₂ := fun hEq ↦ by
        rw [hEq] at hm; rcases hcases with rfl | rfl <;> simp [f₂₃, f₂₄, hi₁₂] at hm
      have hd_H {g : G.edges} : (∃ p, Sum.inr p ∈ g.1) → g ≠ f₃₄ := by
        rintro ⟨p, hp⟩ hEq; rw [hEq] at hp; simp [f₃₄] at hp
      have hmem_j (i : Fin (k' + 1)) (j : Fin 2) (w : V) : Sum.inr (i, j) ∈
          ({Sum.inl w, Sum.inr (i, 0), Sum.inr (i, 1)} : Finset (V ⊕ Fin (k' + 1) × Fin 2)) := by
        fin_cases j <;> simp
      exact isGoodPair_of_mem_triple_symm hj₁ hj₂ (isGoodPair_iff_explicit.mpr
        ⟨fun hEq ↦ hi₁₂ (congrArg Prod.fst (Sum.inr.inj hEq)),
          Sum.inl u, Sum.inl v, Sum.inl_ne_inr, Sum.inl_ne_inr,
          Sum.inl_ne_inr, Sum.inl_ne_inr, Sum.inl_injective.ne h.ne,
          f₁₃, f₁₄, f₂₃, f₂₄, f₃₄,
          hd_uv f₁₃ f₁₄ i₁ rfl rfl, hd_i (by simp [f₁₃]) (Or.inl rfl),
          hd_i (by simp [f₁₃]) (Or.inr rfl), hd_H ⟨(i₁, 0), by simp [f₁₃]⟩,
          hd_i (by simp [f₁₄]) (Or.inl rfl), hd_i (by simp [f₁₄]) (Or.inr rfl),
          hd_H ⟨(i₁, 0), by simp [f₁₄]⟩, hd_uv f₂₃ f₂₄ i₂ rfl rfl,
          hd_H ⟨(i₂, 0), by simp [f₂₃]⟩, hd_H ⟨(i₂, 0), by simp [f₂₄]⟩,
          hmem_j i₁ j₁ u, by simp [f₁₃], hmem_j i₁ j₁ v, by simp [f₁₄],
          hmem_j i₂ j₂ u, by simp [f₂₃], hmem_j i₂ j₂ v, by simp [f₂₄],
          mem_map.mpr ⟨u, hu₀, rfl⟩, mem_map.mpr ⟨v, hv₀, rfl⟩⟩)

/-- Natural-number version of `canAddT_addTCopies` valid for all `k : ℕ` (including `k = 0`). -/
theorem canAddT_addTCopies_nat [DecidableEq V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) {u v : V} (h : CanAddT H u v) (k : ℕ) :
    (addTCopies H u v h.ne k).IsBergeSaturated bergeK4Graph := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (addTCopiesZeroIso H h.ne).isBergeSaturated_iff.mpr hsat
  · exact canAddT_addTCopies hsat h hk

/-- Attaching two copies of $\mathcal{T}$ simultaneously on two distinct unordered vertex pairs
`s(u₁, v₁) ≠ s(u₂, v₂)` never yields a Berge-$K_4$-saturated `3`-graph. -/
theorem not_isBergeSaturated_addTTwoPairs [DecidableEq V] (H : UniformHypergraph 3 V)
    {u₁ v₁ u₂ v₂ : V} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    ¬ (addTTwoPairs H u₁ v₁ u₂ v₂ h₁ h₂).IsBergeSaturated bergeK4Graph := fun hsat ↦ by
  let G := addTTwoPairs H u₁ v₁ u₂ v₂ h₁ h₂
  let a₁ : V ⊕ Fin 2 × Fin 2 := Sum.inr (0, 0)
  let a₂ : V ⊕ Fin 2 × Fin 2 := Sum.inr (0, 1)
  let a₃ : V ⊕ Fin 2 × Fin 2 := Sum.inr (1, 0)
  have hnot : ({a₁, a₂, a₃} : Finset (V ⊕ Fin 2 × Fin 2)) ∉ G.edges := by
    rw [mem_addTTwoPairs_edges_iff]; rintro (⟨_, _, hEq⟩ | hEq | hEq | hEq | hEq)
    · exact ne_of_mem_notMem (x := a₁) (by simp [a₁]) (by simp [a₁]) hEq.symm
    · exact ne_of_mem_notMem (x := a₃) (by simp [a₃]) (by simp [a₃]) hEq
    · exact ne_of_mem_notMem (x := a₃) (by simp [a₃]) (by simp [a₃]) hEq
    all_goals exact ne_of_mem_notMem (x := a₁) (by simp [a₁]) (by simp [a₁]) hEq
  have hno_00_01 : ¬ IsGoodPair G a₁ a₂ := fun hg ↦ by
    rcases isGoodPair_iff_explicit.mp hg with
      ⟨_, _, _, _, _, _, _, _, e₁₃, e₁₄, e₂₃, _, _,
        d₁, d₂, _, _, d₅, _, _, _, _, _, m₁, _, m₃, _, m₅, _, _, _, _, _⟩
    have htwo {e : Finset (V ⊕ Fin 2 × Fin 2)} (he : e ∈ G.edges)
        (hj : ∃ j : Fin 2, Sum.inr ((0 : Fin 2), j) ∈ e) :
        e = {Sum.inl u₁, Sum.inr (0, 0), Sum.inr (0, 1)} ∨
          e = {Sum.inl v₁, Sum.inr (0, 0), Sum.inr (0, 1)} := by
      rcases hj with ⟨j, hj⟩
      rcases (mem_addTTwoPairs_edges_iff h₁ h₂).mp he with ⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl | (fin_cases j <;> simp at hj)
    exact not_three_ne_in_pair (Subtype.val_injective.ne d₁) (Subtype.val_injective.ne d₂)
      (Subtype.val_injective.ne d₅) (htwo e₁₃.2 ⟨0, m₁⟩) (htwo e₁₄.2 ⟨0, m₃⟩) (htwo e₂₃.2 ⟨1, m₅⟩)
  have hno_cross (j : Fin 2) : ¬ IsGoodPair G (Sum.inr (0, j)) a₃ := fun hg ↦ by
    rcases isGoodPair_iff_explicit.mp hg with
      ⟨_, x, y, _, _, _, _, hxy, e₁₃, e₁₄, e₂₃, e₂₄, e₃₄,
        _, d₂, _, d₄, _, d₆, d₇, _, d₉, d₁₀, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀⟩
    have hin_both {z : V ⊕ Fin 2 × Fin 2} (hdz : 3 ≤ G.degree z)
        (h₀ : ∃ e ∈ G.edges, Sum.inr ((0 : Fin 2), j) ∈ e ∧ z ∈ e)
        (h₁' : ∃ e ∈ G.edges, a₃ ∈ e ∧ z ∈ e) :
        ∃ w : V, z = Sum.inl w ∧ (w = u₁ ∨ w = v₁) ∧ (w = u₂ ∨ w = v₂) := by
      rcases z with w | ⟨i', j'⟩
      · rcases h₀, h₁' with ⟨⟨f₀, hf₀, hj₀, hzf₀⟩, ⟨f₁, hf₁, hj₁, hzf₁⟩⟩
        refine ⟨w, rfl, ?_, ?_⟩
        · rcases (mem_addTTwoPairs_edges_iff h₁ h₂).mp hf₀ with
            ⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl <;>
            first | exact Or.inl (by simpa using hzf₀) | exact Or.inr (by simpa using hzf₀)
                  | (fin_cases j <;> simp at hj₀)
        · rcases (mem_addTTwoPairs_edges_iff h₁ h₂).mp hf₁ with
            ⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl <;>
            first | exact Or.inl (by simpa using hzf₁) | exact Or.inr (by simpa using hzf₁)
                  | simp [a₃] at hj₁
      · rw [degree_addTTwoPairs_inr] at hdz; omega
    rcases hin_both (three_le_degree_of_three_edges d₂ d₄ d₉ m₂ m₆ m₉)
      ⟨e₁₃.1, e₁₃.2, m₁, m₂⟩ ⟨e₂₃.1, e₂₃.2, m₅, m₆⟩ with ⟨wx, rfl, hwx₁, hwx₂⟩
    rcases hin_both (three_le_degree_of_three_edges d₆ d₇ d₁₀ m₄ m₈ m₁₀)
      ⟨e₁₄.1, e₁₄.2, m₃, m₄⟩ ⟨e₂₄.1, e₂₄.2, m₇, m₈⟩ with ⟨wy, rfl, hwy₁, hwy₂⟩
    have hwxy : wx ≠ wy := fun hEq ↦ hxy (congrArg Sum.inl hEq)
    have hsym {p q : V} (hx : wx = p ∨ wx = q) (hy : wy = p ∨ wy = q) : s(wx, wy) = s(p, q) := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hwxy | rfl | exact Sym2.eq_swap
    exact hne ((hsym hwx₁ hwy₁).symm.trans (hsym hwx₂ hwy₂))
  rcases exists_isGoodPair_of_notMem_saturated hsat
      (Sum.inr_injective.ne (by decide)) (Sum.inr_injective.ne (by decide))
      (Sum.inr_injective.ne (by decide)) hnot with hg | hg | hg
  · exact hno_00_01 hg
  · exact hno_cross 1 hg
  · exact hno_cross 0 hg

end GadgetSaturation

/-! ### Odd and even extremal families and upper bounds -/

section UpperBoundConstructions

/-- The odd-order base hypergraph $C_5^{(3)}$ on `Fin 5`. -/
def oddBaseHypergraph : UniformHypergraph 3 (Fin 5) := tightCycle 3 5 (by decide)

/-- Definitional unfolding of `oddBaseHypergraph`. -/
lemma oddBaseHypergraph_def : oddBaseHypergraph = tightCycle 3 5 (by decide) := by rfl

private lemma oddBaseHypergraph_eq_triples : oddBaseHypergraph =
    mkHypergraphFromTriples [(0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 0), (4, 0, 1)]
      (by decide) := by
  have harc (i : Fin 5) : cyclicArcFinset 5 3 i =
      {i, ⟨(i.1 + 1) % 5, by omega⟩, ⟨(i.1 + 2) % 5, by omega⟩} := by
    ext x; simp only [mem_cyclicArcFinset_iff, mem_insert, mem_singleton, Fin.ext_iff]
    refine ⟨fun ⟨j, hj, hx⟩ ↦ by omega, fun h ↦ ?_⟩
    rcases h with h | h | h <;>
      [exact ⟨0, by decide, by omega⟩; exact ⟨1, by decide, h.symm⟩; exact ⟨2, by decide, h.symm⟩]
  ext e; rw [oddBaseHypergraph_def, mem_tightCycle_edges_iff, mem_mkHypergraphFromTriples_edges_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨t, ht, hEq⟩ ↦ ?_⟩
  · rw [hi, harc i]; fin_cases i <;>
      first | exact ⟨(0, 1, 2), by decide, rfl⟩ | exact ⟨(1, 2, 3), by decide, rfl⟩
            | exact ⟨(2, 3, 4), by decide, rfl⟩ | exact ⟨(3, 4, 0), by decide, rfl⟩
            | exact ⟨(4, 0, 1), by decide, rfl⟩
  · subst hEq; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, (harc _).symm⟩

/-- `oddBaseHypergraph` has `5` hyperedges. -/
@[simp] theorem card_edges_oddBaseHypergraph : #oddBaseHypergraph.edges = 5 := by
  rw [oddBaseHypergraph_def]; exact card_edges_tightCycle (by decide) (by decide)

/-- `oddBaseHypergraph` is Berge-$K_4$-saturated. -/
theorem oddBaseHypergraph_isBergeSaturated : oddBaseHypergraph.IsBergeSaturated bergeK4Graph := by
  rw [oddBaseHypergraph_eq_triples, ← decideBergeK4Saturated_eq_true_iff]; decide

/-- The gadget $\mathcal{T}$ can be added to `oddBaseHypergraph` on `(0, 1)`. -/
theorem oddBaseHypergraph_canAddT : CanAddT oddBaseHypergraph 0 1 := by
  rw [oddBaseHypergraph_eq_triples, ← decideCanAddT_eq_true_iff]; decide

/-- Canonical vertex equivalence `Fin a ⊕ Fin k × Fin 2 ≃ Fin n` when `a + k * 2 = n`. -/
def gadgetFinEquiv (a k n : ℕ) (h : a + k * 2 = n) : Fin a ⊕ Fin k × Fin 2 ≃ Fin n :=
  ((Equiv.sumCongr (Equiv.refl (Fin a)) finProdFinEquiv).trans finSumFinEquiv).trans (finCongr h)

/-- Odd-order extremal Berge-$K_4$-saturated `3`-graph on `Fin n` (`5 ≤ n`, `Odd n`) obtained by
attaching `(n - 5) / 2` copies of $\mathcal{T}$ on `(0, 1)` to `oddBaseHypergraph`. -/
def oddExtremalHypergraph (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) : UniformHypergraph 3 (Fin n) :=
  (addTCopies oddBaseHypergraph 0 1 (by decide) ((n - 5) / 2)).mapEquiv
    (gadgetFinEquiv 5 ((n - 5) / 2) n (by obtain ⟨m, rfl⟩ := hodd; omega))

/-- Definitional unfolding of `oddExtremalHypergraph`. -/
lemma oddExtremalHypergraph_def (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) :
    oddExtremalHypergraph n hn hodd =
      (addTCopies oddBaseHypergraph 0 1 (by decide) ((n - 5) / 2)).mapEquiv
        (gadgetFinEquiv 5 ((n - 5) / 2) n (by obtain ⟨m, rfl⟩ := hodd; omega)) := by rfl

/-- For every odd `n ≥ 5`, `oddExtremalHypergraph n hn hodd` is Berge-$K_4$-saturated. -/
theorem oddExtremalHypergraph_isBergeSaturated (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) :
    (oddExtremalHypergraph n hn hodd).IsBergeSaturated bergeK4Graph := by
  rw [oddExtremalHypergraph_def]; exact ((isoMapEquiv _ _).isBergeSaturated_iff).mp
    (canAddT_addTCopies_nat oddBaseHypergraph_isBergeSaturated oddBaseHypergraph_canAddT _)

/-- For every odd `n ≥ 5`, `oddExtremalHypergraph n hn hodd` has `n` hyperedges. -/
@[simp] theorem card_edges_oddExtremalHypergraph (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) :
    #(oddExtremalHypergraph n hn hodd).edges = n := by
  rw [oddExtremalHypergraph_def, card_edges_mapEquiv, card_edges_addTCopies,
    card_edges_oddBaseHypergraph]; obtain ⟨m, rfl⟩ := hodd; omega

/-- The even-order base hypergraph on `Fin 6` with `6` hyperedges. -/
def evenBaseHypergraph : UniformHypergraph 3 (Fin 6) := mkHypergraphFromTriples
  [(0, 1, 2), (0, 2, 3), (0, 2, 4), (0, 1, 3), (0, 3, 5), (1, 4, 5)] (by decide)

/-- Definitional unfolding of `evenBaseHypergraph`. -/
lemma evenBaseHypergraph_def : evenBaseHypergraph = mkHypergraphFromTriples
    [(0, 1, 2), (0, 2, 3), (0, 2, 4), (0, 1, 3), (0, 3, 5), (1, 4, 5)] (by decide) := by rfl

/-- `evenBaseHypergraph` has `6` hyperedges. -/
@[simp] theorem card_edges_evenBaseHypergraph : #evenBaseHypergraph.edges = 6 := by
  rw [evenBaseHypergraph_def]; exact card_edges_mkHypergraphFromTriples (by decide)

/-- `evenBaseHypergraph` is Berge-$K_4$-saturated. -/
theorem evenBaseHypergraph_isBergeSaturated : evenBaseHypergraph.IsBergeSaturated bergeK4Graph := by
  rw [evenBaseHypergraph_def, ← decideBergeK4Saturated_eq_true_iff]; decide

/-- The gadget $\mathcal{T}$ can be added to `evenBaseHypergraph` on `(0, 1)`. -/
theorem evenBaseHypergraph_canAddT : CanAddT evenBaseHypergraph 0 1 := by
  rw [evenBaseHypergraph_def, ← decideCanAddT_eq_true_iff]; decide

/-- Even-order extremal Berge-$K_4$-saturated `3`-graph on `Fin n` (`8 ≤ n`, `Even n`) obtained
by attaching `(n - 6) / 2` copies of $\mathcal{T}$ on `(0, 1)` to `evenBaseHypergraph`. -/
def evenExtremalHypergraph (n : ℕ) (hn : 8 ≤ n) (heven : Even n) : UniformHypergraph 3 (Fin n) :=
  (addTCopies evenBaseHypergraph 0 1 (by decide) ((n - 6) / 2)).mapEquiv
    (gadgetFinEquiv 6 ((n - 6) / 2) n (by obtain ⟨m, rfl⟩ := heven; omega))

/-- Definitional unfolding of `evenExtremalHypergraph`. -/
lemma evenExtremalHypergraph_def (n : ℕ) (hn : 8 ≤ n) (heven : Even n) :
    evenExtremalHypergraph n hn heven =
      (addTCopies evenBaseHypergraph 0 1 (by decide) ((n - 6) / 2)).mapEquiv
        (gadgetFinEquiv 6 ((n - 6) / 2) n (by obtain ⟨m, rfl⟩ := heven; omega)) := by rfl

/-- For every even `n ≥ 8`, `evenExtremalHypergraph n hn heven` is Berge-$K_4$-saturated. -/
theorem evenExtremalHypergraph_isBergeSaturated (n : ℕ) (hn : 8 ≤ n) (heven : Even n) :
    (evenExtremalHypergraph n hn heven).IsBergeSaturated bergeK4Graph := by
  rw [evenExtremalHypergraph_def]; exact ((isoMapEquiv _ _).isBergeSaturated_iff).mp
    (canAddT_addTCopies_nat evenBaseHypergraph_isBergeSaturated evenBaseHypergraph_canAddT _)

/-- For every even `n ≥ 8`, `evenExtremalHypergraph n hn heven` has `n` hyperedges. -/
@[simp] theorem card_edges_evenExtremalHypergraph (n : ℕ) (hn : 8 ≤ n) (heven : Even n) :
    #(evenExtremalHypergraph n hn heven).edges = n := by
  rw [evenExtremalHypergraph_def, card_edges_mapEquiv, card_edges_addTCopies,
    card_edges_evenBaseHypergraph]; obtain ⟨m, rfl⟩ := heven; omega

/-- The unique `5`-edge Berge-$K_4$-saturated `3`-graph on `Fin 6` (up to isomorphism). -/
def orderSixBaseHypergraph : UniformHypergraph 3 (Fin 6) :=
  mkHypergraphFromTriples [(0, 1, 2), (0, 1, 3), (0, 2, 4), (1, 3, 4), (2, 3, 4)] (by decide)

/-- Definitional unfolding of `orderSixBaseHypergraph`. -/
lemma orderSixBaseHypergraph_def : orderSixBaseHypergraph = mkHypergraphFromTriples
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (1, 3, 4), (2, 3, 4)] (by decide) := by rfl

/-- `orderSixBaseHypergraph` has `5` hyperedges. -/
@[simp] theorem card_edges_orderSixBaseHypergraph : #orderSixBaseHypergraph.edges = 5 := by
  rw [orderSixBaseHypergraph_def]; exact card_edges_mkHypergraphFromTriples (by decide)

/-- `orderSixBaseHypergraph` is Berge-$K_4$-saturated. -/
theorem orderSixBaseHypergraph_isBergeSaturated :
    orderSixBaseHypergraph.IsBergeSaturated bergeK4Graph := by
  rw [orderSixBaseHypergraph_def, ← decideBergeK4Saturated_eq_true_iff]; decide

/-- Exact saturation number $\mathrm{sat}_3(5, \mathrm{Berge}\text{-}K_4) = 5$. -/
theorem bergeSaturationNumber_five_eq_five : bergeSaturationNumber 3 5 bergeK4Graph = 5 :=
  le_antisymm ((bergeSaturationNumber_le_of_isBergeSaturated
    oddBaseHypergraph_isBergeSaturated).trans_eq card_edges_oddBaseHypergraph)
    (five_le_bergeSaturationNumber (by decide))

/-- Exact saturation number $\mathrm{sat}_3(6, \mathrm{Berge}\text{-}K_4) = 5$. -/
theorem bergeSaturationNumber_six_eq_five : bergeSaturationNumber 3 6 bergeK4Graph = 5 :=
  le_antisymm ((bergeSaturationNumber_le_of_isBergeSaturated
    orderSixBaseHypergraph_isBergeSaturated).trans_eq card_edges_orderSixBaseHypergraph)
    (five_le_bergeSaturationNumber (by decide))

/-- Upper bound $\mathrm{sat}_3(n, \mathrm{Berge}\text{-}K_4) \le n$ for every `n ≥ 5`. -/
theorem bergeSaturationNumber_le_self {n : ℕ} (hn : 5 ≤ n) :
    bergeSaturationNumber 3 n bergeK4Graph ≤ n := by
  rcases Nat.even_or_odd n with heven | hodd
  · by_cases h6 : n = 6
    · subst h6; rw [bergeSaturationNumber_six_eq_five]; decide
    · have h8 : 8 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
      exact (bergeSaturationNumber_le_of_isBergeSaturated
        (evenExtremalHypergraph_isBergeSaturated n h8 heven)).trans_eq
        (card_edges_evenExtremalHypergraph n h8 heven)
  · exact (bergeSaturationNumber_le_of_isBergeSaturated
      (oddExtremalHypergraph_isBergeSaturated n hn hodd)).trans_eq
      (card_edges_oddExtremalHypergraph n hn hodd)

end UpperBoundConstructions

/-! ### Degree-2 twin vertices and `addTCopies` base cancellation -/

section TwinCancellation

/-- A vertex `x` of `H` is a **degree-`2` twin vertex** if `H.degree x = 2` and some `y ≠ x` of
degree `2` satisfies `H.incEdges x = H.incEdges y`. -/
def IsDegTwoTwinVertex {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (x : V) : Prop :=
  H.degree x = 2 ∧ ∃ y : V, y ≠ x ∧ H.degree y = 2 ∧ H.incEdges x = H.incEdges y

/-- Definitional unfolding of `IsDegTwoTwinVertex`. -/
lemma isDegTwoTwinVertex_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (x : V) :
    IsDegTwoTwinVertex H x =
      (H.degree x = 2 ∧ ∃ y : V, y ≠ x ∧ H.degree y = 2 ∧ H.incEdges x = H.incEdges y) := by rfl

/-- Logical characterization of `IsDegTwoTwinVertex`. -/
@[grind =] lemma isDegTwoTwinVertex_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {x : V} : IsDegTwoTwinVertex H x ↔
      H.degree x = 2 ∧ ∃ y : V, y ≠ x ∧ H.degree y = 2 ∧ H.incEdges x = H.incEdges y := by rfl

/-- A `3`-graph `H` has a degree-`2` twin pair if some vertex satisfies `IsDegTwoTwinVertex`. -/
def HasDegTwoTwin {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) : Prop :=
  ∃ x : V, IsDegTwoTwinVertex H x

/-- Definitional unfolding of `HasDegTwoTwin`. -/
lemma hasDegTwoTwin_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) :
    HasDegTwoTwin H = ∃ x : V, IsDegTwoTwinVertex H x := by rfl

/-- Logical characterization of `HasDegTwoTwin`. -/
@[grind =] lemma hasDegTwoTwin_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} :
    HasDegTwoTwin H ↔ ∃ x : V, IsDegTwoTwinVertex H x := by rfl

/-- Computable check for `HasDegTwoTwin` on `UniformHypergraph 3 (Fin n)`. -/
@[expose] def decideHasDegTwoTwin {n : ℕ} (H : UniformHypergraph 3 (Fin n)) : Bool :=
  let inc (x : Fin n) := (edgeList H).filter (x ∈ ·)
  let deg2 := (List.finRange n).filter fun x ↦ decide ((inc x).length = 2)
  deg2.any fun x ↦ deg2.any fun y ↦ decide (y ≠ x ∧ inc x = inc y)

/-- `decideHasDegTwoTwin H = true` iff `HasDegTwoTwin H`. -/
theorem decideHasDegTwoTwin_eq_true_iff {n : ℕ} {H : UniformHypergraph 3 (Fin n)} :
    decideHasDegTwoTwin H = true ↔ HasDegTwoTwin H := by
  dsimp only [decideHasDegTwoTwin]
  have hlen (x : Fin n) : ((edgeList H).filter (x ∈ ·)).length = H.degree x := by
    have hset : ((edgeList H).filter (x ∈ ·)).toFinset = H.incEdges x := by
      ext e; simp [mem_incEdges_iff]
    rw [degree_def, ← hset, List.toFinset_card_of_nodup ((edgeList_nodup H).filter _)]
  have heq (x y : Fin n) : (edgeList H).filter (x ∈ ·) = (edgeList H).filter (y ∈ ·) ↔
      H.incEdges x = H.incEdges y :=
    ⟨fun h ↦ by ext e; simpa [mem_incEdges_iff] using congrArg (e ∈ ·) h,
     fun h ↦ List.filter_congr fun e he ↦ by
       simp only [decide_eq_decide]
       simpa [mem_incEdges_iff, mem_edgeList_iff.mp he] using congrArg (e ∈ ·) h⟩
  simp only [List.any_eq_true, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    hlen, heq, hasDegTwoTwin_iff, isDegTwoTwinVertex_iff]
  exact exists_congr fun _ ↦ ⟨fun ⟨hx, y, hy, hyx, hinc⟩ ↦ ⟨hx, y, hyx, hy, hinc⟩,
    fun ⟨hx, y, hyx, hy, hinc⟩ ↦ ⟨hx, y, hy, hyx, hinc⟩⟩

/-- `decideHasDegTwoTwin H = false` iff `¬ HasDegTwoTwin H`. -/
theorem decideHasDegTwoTwin_eq_false_iff {n : ℕ} {H : UniformHypergraph 3 (Fin n)} :
    decideHasDegTwoTwin H = false ↔ ¬ HasDegTwoTwin H := by
  rw [← decideHasDegTwoTwin_eq_true_iff]; cases decideHasDegTwoTwin H <;> simp

/-- `oddBaseHypergraph` has no degree-`2` twin vertices. -/
theorem not_hasDegTwoTwin_oddBaseHypergraph : ¬ HasDegTwoTwin oddBaseHypergraph := by
  rw [oddBaseHypergraph_eq_triples, ← decideHasDegTwoTwin_eq_false_iff]; decide

/-- `evenBaseHypergraph` has no degree-`2` twin vertices. -/
theorem not_hasDegTwoTwin_evenBaseHypergraph : ¬ HasDegTwoTwin evenBaseHypergraph := by
  rw [evenBaseHypergraph_def, ← decideHasDegTwoTwin_eq_false_iff]; decide

private lemma isDegTwoTwinVertex_map_iso {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {H₁ : UniformHypergraph 3 V₁} {H₂ : UniformHypergraph 3 V₂} (eH : H₁.Iso H₂)
    {x : V₁} (hx : IsDegTwoTwinVertex H₁ x) : IsDegTwoTwinVertex H₂ (eH x) := by
  rcases isDegTwoTwinVertex_iff.mp hx with ⟨hdx, y, hyx, hdy, hinc⟩
  refine isDegTwoTwinVertex_iff.mpr ⟨(eH.degree_eq x).trans hdx, eH y,
    (EquivLike.injective eH).ne hyx, (eH.degree_eq y).trans hdy, ?_⟩
  have hmem (z : V₁) (f : Finset V₂) :
      f ∈ H₂.incEdges (eH z) ↔ f.map eH.symm.toEquiv.toEmbedding ∈ H₁.incEdges z := by
    simp only [mem_incEdges_iff, eH.symm.map_mem_edges_iff, mem_map]
    refine and_congr Iff.rfl ⟨fun hz ↦ ⟨eH z, hz, ?_⟩, fun ⟨w, hw, hwEq⟩ ↦ ?_⟩
    · dsimp; rw [Iso.symm_toEquiv, ← Iso.coe_toEquiv eH, Equiv.symm_apply_apply]
    · have h1 := congrArg eH.toEquiv hwEq; dsimp at h1
      rw [Iso.symm_toEquiv, Equiv.apply_symm_apply, Iso.coe_toEquiv] at h1; exact h1 ▸ hw
  ext f; rw [hmem x f, hmem y f, hinc]

/-- Hypergraph isomorphisms preserve `IsDegTwoTwinVertex`. -/
theorem isDegTwoTwinVertex_iso_iff {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {H₁ : UniformHypergraph 3 V₁} {H₂ : UniformHypergraph 3 V₂} (eH : H₁.Iso H₂) {x : V₁} :
    IsDegTwoTwinVertex H₁ x ↔ IsDegTwoTwinVertex H₂ (eH x) :=
  ⟨isDegTwoTwinVertex_map_iso eH, fun h ↦ by
    have h' := isDegTwoTwinVertex_map_iso eH.symm h
    rwa [← Iso.coe_toEquiv eH.symm, Iso.symm_toEquiv, ← Iso.coe_toEquiv eH,
      Equiv.symm_apply_apply] at h'⟩

/-- Hypergraph isomorphisms preserve `HasDegTwoTwin`. -/
theorem hasDegTwoTwin_iso_iff {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {H₁ : UniformHypergraph 3 V₁} {H₂ : UniformHypergraph 3 V₂} (eH : H₁.Iso H₂) :
    HasDegTwoTwin H₁ ↔ HasDegTwoTwin H₂ := by
  rw [hasDegTwoTwin_iff, hasDegTwoTwin_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨eH x, (isDegTwoTwinVertex_iso_iff eH).mp hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨eH.symm y, (isDegTwoTwinVertex_iso_iff eH.symm).mp hy⟩⟩

private lemma map_inl_mem_addTCopies_edges_iff {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u v : V} (huv : u ≠ v) (k : ℕ) (f : Finset V) :
    f.map Function.Embedding.inl ∈ (addTCopies H u v huv k).edges ↔ f ∈ H.edges := by
  rw [mem_addTCopies_edges_iff]; refine ⟨?_, fun hf ↦ Or.inl ⟨f, hf, rfl⟩⟩
  rintro (⟨e₀, he₀, hEq⟩ | ⟨i, hEq | hEq⟩)
  · exact (Finset.map_injective Function.Embedding.inl hEq) ▸ he₀
  all_goals exact absurd hEq (ne_of_mem_notMem (x := Sum.inr (i, 0)) (by simp) (by simp)).symm

/-- Every attached leaf `Sum.inr p` of `addTCopies H u v huv k` is a degree-`2` twin vertex. -/
lemma isDegTwoTwinVertex_addTCopies_inr {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    {u v : V} (huv : u ≠ v) (k : ℕ) (p : Fin k × Fin 2) :
    IsDegTwoTwinVertex (addTCopies H u v huv k) (Sum.inr p) := by
  rcases p with ⟨i, j⟩; rw [isDegTwoTwinVertex_iff]
  refine ⟨degree_addTCopies_inr H huv k i j, Sum.inr (i, 1 - j),
    fun hEq ↦ by fin_cases j <;> simp at hEq, degree_addTCopies_inr H huv k i (1 - j), ?_⟩
  have hinc (l : Fin 2) : (addTCopies H u v huv k).incEdges (Sum.inr (i, l)) =
      {{Sum.inl u, Sum.inr (i, 0), Sum.inr (i, 1)},
       {Sum.inl v, Sum.inr (i, 0), Sum.inr (i, 1)}} := by
    ext e; simp only [mem_incEdges_iff, mem_addTCopies_edges_iff, mem_insert, mem_singleton]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨⟨_, _, rfl⟩ | ⟨i', rfl | rfl⟩, hm⟩
      · simp at hm
      · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
          false_or] at hm
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Or.inl rfl
      · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
          false_or] at hm
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Or.inr rfl
    · rcases h with rfl | rfl <;>
        [exact ⟨Or.inr ⟨i, Or.inl rfl⟩, by fin_cases l <;> simp⟩;
         exact ⟨Or.inr ⟨i, Or.inr rfl⟩, by fin_cases l <;> simp⟩]
  rw [hinc j, hinc (1 - j)]

/-- When `H` has no degree-`2` twins, `u` and `v` have degree at least `2` in `H`, and `1 ≤ k`,
no base vertex `Sum.inl w` is a degree-`2` twin in `addTCopies H u v huv k`. -/
lemma not_isDegTwoTwinVertex_addTCopies_inl {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u v : V} (huv : u ≠ v) {k : ℕ}
    (ht : ¬ HasDegTwoTwin H) (hu : 2 ≤ H.degree u) (hv : 2 ≤ H.degree v) (hk : 1 ≤ k)
    (w : V) : ¬ IsDegTwoTwinVertex (addTCopies H u v huv k) (Sum.inl w) := fun htwin ↦ by
  rcases isDegTwoTwinVertex_iff.mp htwin with ⟨hdegw, y, hyw, hdegy, hinc⟩
  have hwu : w ≠ u := by rintro rfl; rw [degree_addTCopies_inl_left] at hdegw; omega
  have hwv : w ≠ v := by rintro rfl; rw [degree_addTCopies_inl_right] at hdegw; omega
  have hdegw_H : H.degree w = 2 := by rwa [degree_addTCopies_inl_of_ne H huv hwu hwv k] at hdegw
  rcases y with w' | ⟨i, j⟩
  · have hw'u : w' ≠ u := by rintro rfl; rw [degree_addTCopies_inl_left] at hdegy; omega
    have hw'v : w' ≠ v := by rintro rfl; rw [degree_addTCopies_inl_right] at hdegy; omega
    have hinc_H : H.incEdges w = H.incEdges w' := by
      ext e; simp only [mem_incEdges_iff, ← map_inl_mem_addTCopies_edges_iff huv k e]
      simpa [mem_incEdges_iff] using congrArg (e.map Function.Embedding.inl ∈ ·) hinc
    exact ht (hasDegTwoTwin_iff.mpr ⟨w, isDegTwoTwinVertex_iff.mpr
      ⟨hdegw_H, w', fun hEq ↦ hyw (congrArg Sum.inl hEq),
        by rwa [degree_addTCopies_inl_of_ne H huv hw'u hw'v k] at hdegy, hinc_H⟩⟩)
  · have hm : ({Sum.inl u, Sum.inr (i, 0), Sum.inr (i, 1)} : Finset (V ⊕ Fin k × Fin 2)) ∈
        (addTCopies H u v huv k).incEdges (Sum.inl w) := by
      rw [hinc, mem_incEdges_iff]
      exact ⟨(mem_addTCopies_edges_iff huv k).mpr (Or.inr ⟨i, Or.inl rfl⟩),
        by fin_cases j <;> simp⟩
    have hwu' := (mem_incEdges_iff.mp hm).2; simp [hwu] at hwu'

private def extractInl {α β : Type*} :
    (s : α ⊕ β) → (∀ b : β, s ≠ Sum.inr b) → {a : α // Sum.inl a = s}
  | Sum.inl a, _ => ⟨a, rfl⟩
  | Sum.inr b, h => False.elim (h b rfl)

/-- Restriction of an isomorphism between `addTCopies` hypergraphs (`1 ≤ k₁`, `1 ≤ k₂`) to an
isomorphism `H₁.Iso H₂` between their degree-`2`-twin-free base hypergraphs. -/
def addTCopiesBaseIso {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {H₁ : UniformHypergraph 3 V₁} {H₂ : UniformHypergraph 3 V₂}
    {u₁ v₁ : V₁} {u₂ v₂ : V₂} {h₁ : u₁ ≠ v₁} {h₂ : u₂ ≠ v₂} {k₁ k₂ : ℕ}
    (ht₁ : ¬ HasDegTwoTwin H₁) (ht₂ : ¬ HasDegTwoTwin H₂)
    (hu₁ : 2 ≤ H₁.degree u₁) (hv₁ : 2 ≤ H₁.degree v₁)
    (hu₂ : 2 ≤ H₂.degree u₂) (hv₂ : 2 ≤ H₂.degree v₂) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (eG : (addTCopies H₁ u₁ v₁ h₁ k₁).Iso (addTCopies H₂ u₂ v₂ h₂ k₂)) : H₁.Iso H₂ :=
  let f (w₁ : V₁) := extractInl (eG (Sum.inl w₁)) fun p₂ hEq ↦
    not_isDegTwoTwinVertex_addTCopies_inl h₁ ht₁ hu₁ hv₁ hk₁ w₁
      ((isDegTwoTwinVertex_iso_iff eG).mpr (hEq ▸ isDegTwoTwinVertex_addTCopies_inr H₂ h₂ k₂ p₂))
  let g (w₂ : V₂) := extractInl (eG.symm (Sum.inl w₂)) fun p₁ hEq ↦
    not_isDegTwoTwinVertex_addTCopies_inl h₂ ht₂ hu₂ hv₂ hk₂ w₂
      ((isDegTwoTwinVertex_iso_iff eG.symm).mpr
        (hEq ▸ isDegTwoTwinVertex_addTCopies_inr H₁ h₁ k₁ p₁))
  let ψ : V₁ ≃ V₂ :=
    { toFun := fun w₁ ↦ (f w₁).1
      invFun := fun w₂ ↦ (g w₂).1
      left_inv := fun w₁ ↦ Sum.inl_injective (by
        rw [(g _).2, (f w₁).2, ← Iso.coe_toEquiv eG.symm, Iso.symm_toEquiv,
          ← Iso.coe_toEquiv eG, Equiv.symm_apply_apply])
      right_inv := fun w₂ ↦ Sum.inl_injective (by
        rw [(f _).2, (g w₂).2, ← Iso.coe_toEquiv eG, ← Iso.coe_toEquiv eG.symm,
          Iso.symm_toEquiv, Equiv.apply_symm_apply]) }
  { toEquiv := ψ
    mem_edges_iff := fun e _ ↦ by
      have hcomm : (e.map Function.Embedding.inl).map eG.toEquiv.toEmbedding =
          (e.map ψ.toEmbedding).map Function.Embedding.inl := by
        ext z; simp only [mem_map, Function.Embedding.inl_apply, Equiv.coe_toEmbedding,
          Iso.coe_toEquiv]
        exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hEq⟩ ↦ ⟨ψ w, ⟨w, hw, rfl⟩, (f w).2.trans hEq⟩,
          fun ⟨_, ⟨w, hw, rfl⟩, hEq⟩ ↦ ⟨Sum.inl w, ⟨w, hw, rfl⟩, (f w).2.symm.trans hEq⟩⟩
      rw [← map_inl_mem_addTCopies_edges_iff h₁ k₁ e, ← eG.map_mem_edges_iff, hcomm,
        map_inl_mem_addTCopies_edges_iff h₂ k₂] }

/-- Degree-`2` twin cancellation: if `H₁` and `H₂` have no degree-`2` twins, their attachment
vertices have degree at least `2`, and `1 ≤ k`, then isomorphic `k`-copy attachments force
`H₁.IsIso H₂`. -/
theorem addTCopies_isIso_imp_base_isIso {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {H₁ : UniformHypergraph 3 V₁} {H₂ : UniformHypergraph 3 V₂}
    {u₁ v₁ : V₁} {u₂ v₂ : V₂} {h₁ : u₁ ≠ v₁} {h₂ : u₂ ≠ v₂} {k : ℕ}
    (ht₁ : ¬ HasDegTwoTwin H₁) (ht₂ : ¬ HasDegTwoTwin H₂)
    (hu₁ : 2 ≤ H₁.degree u₁) (hv₁ : 2 ≤ H₁.degree v₁)
    (hu₂ : 2 ≤ H₂.degree u₂) (hv₂ : 2 ≤ H₂.degree v₂) (hk : 1 ≤ k)
    (hiso : (addTCopies H₁ u₁ v₁ h₁ k).IsIso (addTCopies H₂ u₂ v₂ h₂ k)) : H₁.IsIso H₂ := by
  rcases isIso_iff.mp hiso with ⟨eG⟩
  exact isIso_iff.mpr ⟨addTCopiesBaseIso ht₁ ht₂ hu₁ hv₁ hu₂ hv₂ hk hk eG⟩

/-- Natural-number version of `addTCopies_isIso_imp_base_isIso` valid for all `k : ℕ`. -/
theorem addTCopies_isIso_imp_base_isIso_nat {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {H₁ : UniformHypergraph 3 V₁} {H₂ : UniformHypergraph 3 V₂}
    {u₁ v₁ : V₁} {u₂ v₂ : V₂} {h₁ : u₁ ≠ v₁} {h₂ : u₂ ≠ v₂} {k : ℕ}
    (ht₁ : ¬ HasDegTwoTwin H₁) (ht₂ : ¬ HasDegTwoTwin H₂)
    (hu₁ : 2 ≤ H₁.degree u₁) (hv₁ : 2 ≤ H₁.degree v₁)
    (hu₂ : 2 ≤ H₂.degree u₂) (hv₂ : 2 ≤ H₂.degree v₂)
    (hiso : (addTCopies H₁ u₁ v₁ h₁ k).IsIso (addTCopies H₂ u₂ v₂ h₂ k)) : H₁.IsIso H₂ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases isIso_iff.mp hiso with ⟨eG⟩
    exact isIso_iff.mpr
      ⟨((addTCopiesZeroIso H₁ h₁).symm.trans eG).trans (addTCopiesZeroIso H₂ h₂)⟩
  · exact addTCopies_isIso_imp_base_isIso ht₁ ht₂ hu₁ hv₁ hu₂ hv₂ hk hiso

/-- General multi-copy cancellation for finite base vertex types: when `k₁, k₂ ≥ 1` and both base
hypergraphs are degree-`2`-twin-free with attachment degrees at least `2`, any isomorphism between
`addTCopies H₁ u₁ v₁ h₁ k₁` and `addTCopies H₂ u₂ v₂ h₂ k₂` forces `Fintype.card V₁ =
Fintype.card V₂`, `k₁ = k₂`, and `H₁.IsIso H₂`. -/
theorem addTCopies_isIso_imp_card_eq_and_base_isIso {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {H₁ : UniformHypergraph 3 V₁} {H₂ : UniformHypergraph 3 V₂}
    {u₁ v₁ : V₁} {u₂ v₂ : V₂} {h₁ : u₁ ≠ v₁} {h₂ : u₂ ≠ v₂} {k₁ k₂ : ℕ}
    (ht₁ : ¬ HasDegTwoTwin H₁) (ht₂ : ¬ HasDegTwoTwin H₂)
    (hu₁ : 2 ≤ H₁.degree u₁) (hv₁ : 2 ≤ H₁.degree v₁)
    (hu₂ : 2 ≤ H₂.degree u₂) (hv₂ : 2 ≤ H₂.degree v₂) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hiso : (addTCopies H₁ u₁ v₁ h₁ k₁).IsIso (addTCopies H₂ u₂ v₂ h₂ k₂)) :
    Fintype.card V₁ = Fintype.card V₂ ∧ k₁ = k₂ ∧ H₁.IsIso H₂ := by
  rcases isIso_iff.mp hiso with ⟨eG⟩
  let eBase := addTCopiesBaseIso ht₁ ht₂ hu₁ hv₁ hu₂ hv₂ hk₁ hk₂ eG
  have hcardG := Fintype.card_congr eG.toEquiv
  have hcardV := Fintype.card_congr eBase.toEquiv
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcardG
  exact ⟨hcardV, by omega, isIso_iff.mpr ⟨eBase⟩⟩

end TwinCancellation

end Papers.arxiv_2601_18455
