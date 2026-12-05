module

/- Source paper attribution (adapted work):
   Author: Chunqiu Fang (Chun-Qiu Fang).
   Title: "On the Exact Turán Number of $F^-_{4,3}$", arXiv:2609.29903 (v1, 2026-09-24),
   https://arxiv.org/abs/2609.29903v1.
   Copyright © 2026 Chunqiu Fang, retained under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   Legal code & Section 5 disclaimer of warranties:
   https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint; the
   original work is provided without warranties, and this adaptation does not imply author
   endorsement. -/

public import Papers.arxiv_2609_29903.BipartiteBounds
public import Papers.arxiv_2609_29903.ForbiddenGraphs

/-!
# Non-Two-Colorability, Complete Four-Set Link Bounds, and Five-Clique Pair Extensions

This module establishes the two-colorability obstructions for the Frankl–Huang–Rödl hypergraphs
and $F^-_{4,3}$, the weighted link-multigraph bound around a complete four-set, and the codegree
bound for external pairs with eight-edge links into a complete five-set (`arXiv:2609.29903v1`):

1. **Non-two-colorability and bipartite freeness**: neither `fhrGraph1` nor `fhrGraph2` (nor
   `f43Minus`) is two-colorable, so the balanced complete bipartite `3`-graph `balancedBipartite3 n`
   is both `fhrFamily`-free and `f43Minus`-free for every `n`.
2. **Complete four-set link-weight bound**: for any complete `4`-element set `S` in an
   `f43Minus`-free `3`-graph `H` and any vertex subset `U` disjoint from `S`, the total core weight
   over pairs in `U` is at most `gammaBound (#U)`, giving
   `#(H.sliceEdges S 1) ≤ gammaBound (n - 4)`.
3. **Pair extension bound into a complete five-set**: if `X` is a complete `5`-element set in an
   `f43Minus`-free `3`-graph `H` and `u ≠ v` outside `X` both satisfy `#(H.linkEdges · X) = 8`,
   then `H.coreWeight X {u, v} ≤ 3`.

## Main declarations

- `TauCeti.UniformHypergraph.not_isTwoColorable3_fhrGraph1`,
  `TauCeti.UniformHypergraph.not_isTwoColorable3_fhrGraph2`,
  `TauCeti.UniformHypergraph.not_isTwoColorable3_f43Minus`,
  `TauCeti.UniformHypergraph.isFree_fhrFamily_balancedBipartite3`,
  `TauCeti.UniformHypergraph.not_embeds_f43Minus_balancedBipartite3`
- `TauCeti.UniformHypergraph.sum_coreWeight_le_gammaBound`,
  `TauCeti.UniformHypergraph.sum_coreWeight_le_gammaBound_of_card`,
  `TauCeti.UniformHypergraph.card_sliceEdges_one_le_gammaBound`
- `TauCeti.UniformHypergraph.coreWeight_pair_le_three_of_isCompleteSet_five`

## Source correspondence

All labels below refer to `arXiv:2609.29903v1` (`The_Exact_Turan_Number_of_F43.tex`):

- `\label{sec:introduction}`: `not_isTwoColorable3_fhrGraph1`, `not_isTwoColorable3_fhrGraph2`,
  `not_isTwoColorable3_f43Minus`, `isFree_fhrFamily_balancedBipartite3`,
  `not_embeds_f43Minus_balancedBipartite3`.
- `\label{lem:link}`: `sum_coreWeight_le_gammaBound`, `sum_coreWeight_le_gammaBound_of_card`,
  `card_sliceEdges_one_le_gammaBound`.
- `\label{lem:K5-pair}`: `coreWeight_pair_le_three_of_isCompleteSet_five`.

## Formalization Notes

None.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Non-two-colorability of $R_1$, $R_2$, and $F^-_{4,3}$ and freeness of $B_n$ -/

section NonTwoColorableAndBipartiteFreeness

private lemma core_subset_mem_f43_edges {e : Finset (Fin 7)}
    (hsub : e ⊆ {0, 1, 2, 3}) (he : #e = 3) : e ∈ f43.edges := by
  have hfilt : e.filter (fun i : Fin 7 ↦ i.val < 4) = e :=
    filter_true_of_mem fun i hi ↦ by
      have hi' := hsub hi
      simp only [mem_insert, mem_singleton] at hi'
      rcases hi' with rfl | rfl | rfl | rfl <;> decide
  exact mem_f43_edges_iff.mpr ⟨he, Or.inl (by rw [hfilt, he])⟩

private lemma core_outer_triple_mem_f43_edges {u x y : Fin 7}
    (hu : u.val < 4) (hx : 4 ≤ x.val) (hy : 4 ≤ y.val) (hxy : x ≠ y) :
    {u, x, y} ∈ f43.edges := by
  have hux : u ≠ x := fun h ↦ by subst h; omega
  have huy : u ≠ y := fun h ↦ by subst h; omega
  have hecard : #({u, x, y} : Finset (Fin 7)) = 3 := by
    rw [card_insert_of_notMem (by simp [hux, huy]), card_pair hxy]
  have hfilt : ({u, x, y} : Finset (Fin 7)).filter (fun i : Fin 7 ↦ i.val < 4) = {u} := by
    ext i
    simp only [mem_filter, mem_insert, mem_singleton]
    refine ⟨?_, fun hi ↦ ⟨Or.inl hi, hi ▸ hu⟩⟩
    rintro ⟨rfl | rfl | rfl, hilt⟩
    · rfl
    · omega
    · omega
  exact mem_f43_edges_iff.mpr ⟨hecard, Or.inr (by rw [hfilt, card_singleton])⟩

private lemma not_isTwoColorable3_of_core_and_outer_missing_le_one
    {H : UniformHypergraph 3 (Fin 7)}
    (hcore : ∀ e : Finset (Fin 7), e ⊆ {0, 1, 2, 3} → #e = 3 → e ∈ H.edges)
    (houter : ∀ x y : Fin 7, 4 ≤ x.val → 4 ≤ y.val → x ≠ y →
      ∃ u₀ : Fin 7, ∀ u : Fin 7, u.val < 4 → u ≠ u₀ → {u, x, y} ∈ H.edges) :
    ¬ H.IsTwoColorable3 := by
  intro hcol
  rcases isTwoColorable3_iff.mp hcol with ⟨c, hc⟩
  let S : Finset (Fin 7) := {0, 1, 2, 3}
  let O : Finset (Fin 7) := {4, 5, 6}
  have hScard : #S = 4 := by decide
  have hOcard : #O = 3 := by decide
  have hex_b : ∃ b : Bool, 2 ≤ #(O.filter fun v ↦ c v = b) := by
    have hpart := card_filter_add_card_filter_not (s := O) (p := fun v ↦ c v = true)
    have hfalse : O.filter (fun v ↦ ¬ c v = true) = O.filter (fun v ↦ c v = false) := by
      ext v; cases c v <;> simp
    rw [hfalse, hOcard] at hpart
    rcases (by omega : 2 ≤ #(O.filter fun v ↦ c v = true) ∨
      2 ≤ #(O.filter fun v ↦ c v = false)) with ht | hf
    · exact ⟨true, ht⟩
    · exact ⟨false, hf⟩
  rcases hex_b with ⟨b, hbO⟩
  rcases exists_subset_card_eq hbO with ⟨P, hPO, hPcard⟩
  rcases card_eq_two.mp hPcard with ⟨x, y, hxy, rfl⟩
  have hxO := mem_filter.mp (hPO (mem_insert_self x {y}))
  have hyO := mem_filter.mp (hPO (mem_insert_of_mem (mem_singleton_self y)))
  have hx4 : 4 ≤ x.val := by
    have hx' := hxO.1; simp only [O, mem_insert, mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl <;> decide
  have hy4 : 4 ≤ y.val := by
    have hy' := hyO.1; simp only [O, mem_insert, mem_singleton] at hy'
    rcases hy' with rfl | rfl | rfl <;> decide
  let Sb := S.filter fun u ↦ c u = b
  let Snb := S.filter fun u ↦ c u = !b
  have hS_part : #Sb + #Snb = 4 := by
    have hnot : Snb = S.filter (fun u ↦ ¬ c u = b) := by
      ext u; cases c u <;> cases b <;> simp [Snb]
    rw [hnot, card_filter_add_card_filter_not, hScard]
  have hSnb_le : #Snb ≤ 2 := by
    by_contra hlt
    rcases exists_subset_card_eq (by omega : 3 ≤ #Snb) with ⟨e, heSnb, he3⟩
    have heH : e ∈ H.edges := hcore e (heSnb.trans (filter_subset _ S)) he3
    rcases hc e heH with ⟨p, hp, q, hq, hne⟩
    exact hne (((mem_filter.mp (heSnb hp)).2).trans ((mem_filter.mp (heSnb hq)).2).symm)
  rcases houter x y hx4 hy4 hxy with ⟨u₀, hu₀⟩
  have herase_pos : 0 < #(Sb.erase u₀) := by
    by_cases hmem : u₀ ∈ Sb
    · rw [card_erase_of_mem hmem]; omega
    · rw [erase_eq_of_notMem hmem]; omega
  rcases card_pos.mp herase_pos with ⟨u, hu_er⟩
  have huSb := mem_filter.mp (mem_of_mem_erase hu_er)
  have hult : u.val < 4 := by
    have hu' := huSb.1; simp only [S, mem_insert, mem_singleton] at hu'
    rcases hu' with rfl | rfl | rfl | rfl <;> decide
  have he : {u, x, y} ∈ H.edges := hu₀ u hult (ne_of_mem_erase hu_er)
  rcases hc {u, x, y} he with ⟨p, hp, q, hq, hne⟩
  have hcol_eq : ∀ w ∈ ({u, x, y} : Finset (Fin 7)), c w = b := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact huSb.2
    · exact hxO.2
    · exact hyO.2
  exact hne ((hcol_eq p hp).trans (hcol_eq q hq).symm)

private lemma notMem_core_outer_of_notMem_pair {u x y z : Fin 7}
    (hu : u.val < 4) (hz : 4 ≤ z.val) (hzP : z ∉ ({x, y} : Finset (Fin 7))) :
    z ∉ ({u, x, y} : Finset (Fin 7)) := by
  intro hmem
  rcases mem_insert.mp hmem with rfl | hxy
  · omega
  · exact hzP hxy

private lemma notMem_core_outer_of_lt_four {u u₀ x y : Fin 7}
    (hu₀ : u₀.val < 4) (hx : 4 ≤ x.val) (hy : 4 ≤ y.val) (hne : u ≠ u₀) :
    u₀ ∉ ({u, x, y} : Finset (Fin 7)) := by
  simp only [mem_insert, mem_singleton]
  rintro (rfl | rfl | rfl)
  · exact hne rfl
  · omega
  · omega

/-- The first `13`-edge Frankl–Huang–Rödl `3`-uniform hypergraph `fhrGraph1` is not
two-colorable. -/
theorem not_isTwoColorable3_fhrGraph1 : ¬ fhrGraph1.IsTwoColorable3 := by
  refine not_isTwoColorable3_of_core_and_outer_missing_le_one (fun e hsub he ↦ ?_)
    (fun x y hx hy hxy ↦ ?_)
  · have hnot6 : (6 : Fin 7) ∉ e := fun h6 ↦ absurd (hsub h6) (by decide)
    have hnot5 : (5 : Fin 7) ∉ e := fun h5 ↦ absurd (hsub h5) (by decide)
    exact mem_fhrGraph1_edges_iff.mpr ⟨fun hEq ↦ hnot6 (hEq ▸ by simp),
      fun hEq ↦ hnot6 (hEq ▸ by simp), fun hEq ↦ hnot5 (hEq ▸ by simp),
      core_subset_mem_f43_edges hsub he⟩
  · by_cases h6 : (6 : Fin 7) ∈ ({x, y} : Finset (Fin 7))
    · by_cases h4 : (4 : Fin 7) ∈ ({x, y} : Finset (Fin 7))
      · have hPeq : ({4, 6} : Finset (Fin 7)) = {x, y} :=
          eq_of_subset_of_card_le (insert_subset h4 (singleton_subset_iff.mpr h6))
            (by rw [card_pair hxy]; decide)
        have hnot5 : (5 : Fin 7) ∉ ({x, y} : Finset (Fin 7)) := by rw [← hPeq]; decide
        refine ⟨1, fun u hu hne ↦ mem_fhrGraph1_edges_iff.mpr ⟨?_, ?_, ?_,
          core_outer_triple_mem_f43_edges hu hx hy hxy⟩⟩
        · exact fun hEq ↦ notMem_core_outer_of_notMem_pair hu (by decide) hnot5 (hEq ▸ by simp)
        · exact fun hEq ↦ notMem_core_outer_of_lt_four (by decide) hx hy hne (hEq ▸ by simp)
        · exact fun hEq ↦ notMem_core_outer_of_notMem_pair hu (by decide) hnot5 (hEq ▸ by simp)
      · refine ⟨2, fun u hu hne ↦ mem_fhrGraph1_edges_iff.mpr ⟨?_, ?_, ?_,
          core_outer_triple_mem_f43_edges hu hx hy hxy⟩⟩
        · exact fun hEq ↦ notMem_core_outer_of_lt_four (by decide) hx hy hne (hEq ▸ by simp)
        · exact fun hEq ↦ notMem_core_outer_of_notMem_pair hu (by decide) h4 (hEq ▸ by simp)
        · exact fun hEq ↦ notMem_core_outer_of_notMem_pair hu (by decide) h4 (hEq ▸ by simp)
    · refine ⟨0, fun u hu hne ↦ mem_fhrGraph1_edges_iff.mpr ⟨?_, ?_, ?_,
        core_outer_triple_mem_f43_edges hu hx hy hxy⟩⟩
      · exact fun hEq ↦ notMem_core_outer_of_notMem_pair hu (by decide) h6 (hEq ▸ by simp)
      · exact fun hEq ↦ notMem_core_outer_of_notMem_pair hu (by decide) h6 (hEq ▸ by simp)
      · exact fun hEq ↦ notMem_core_outer_of_lt_four (by decide) hx hy hne (hEq ▸ by simp)

/-- The second `13`-edge Frankl–Huang–Rödl `3`-uniform hypergraph `fhrGraph2` is not
two-colorable. -/
theorem not_isTwoColorable3_fhrGraph2 : ¬ fhrGraph2.IsTwoColorable3 := by
  refine not_isTwoColorable3_of_core_and_outer_missing_le_one (fun e hsub he ↦ ?_)
    (fun x y hx hy hxy ↦ ?_)
  · have hnot6 : (6 : Fin 7) ∉ e := fun h6 ↦ absurd (hsub h6) (by decide)
    have hnot5 : (5 : Fin 7) ∉ e := fun h5 ↦ absurd (hsub h5) (by decide)
    exact mem_fhrGraph2_edges_iff.mpr ⟨fun hEq ↦ hnot6 (hEq ▸ by simp),
      fun hEq ↦ hnot6 (hEq ▸ by simp), fun hEq ↦ hnot5 (hEq ▸ by simp),
      core_subset_mem_f43_edges hsub he⟩
  · by_cases h6 : (6 : Fin 7) ∈ ({x, y} : Finset (Fin 7))
    · by_cases h4 : (4 : Fin 7) ∈ ({x, y} : Finset (Fin 7))
      · have hPeq : ({4, 6} : Finset (Fin 7)) = {x, y} :=
          eq_of_subset_of_card_le (insert_subset h4 (singleton_subset_iff.mpr h6))
            (by rw [card_pair hxy]; decide)
        have hnot5 : (5 : Fin 7) ∉ ({x, y} : Finset (Fin 7)) := by rw [← hPeq]; decide
        refine ⟨0, fun u hu hne ↦ mem_fhrGraph2_edges_iff.mpr ⟨?_, ?_, ?_,
          core_outer_triple_mem_f43_edges hu hx hy hxy⟩⟩
        · exact fun hEq ↦ notMem_core_outer_of_notMem_pair hu (by decide) hnot5 (hEq ▸ by simp)
        · exact fun hEq ↦ notMem_core_outer_of_lt_four (by decide) hx hy hne (hEq ▸ by simp)
        · exact fun hEq ↦ notMem_core_outer_of_notMem_pair hu (by decide) hnot5 (hEq ▸ by simp)
      · refine ⟨2, fun u hu hne ↦ mem_fhrGraph2_edges_iff.mpr ⟨?_, ?_, ?_,
          core_outer_triple_mem_f43_edges hu hx hy hxy⟩⟩
        · exact fun hEq ↦ notMem_core_outer_of_lt_four (by decide) hx hy hne (hEq ▸ by simp)
        · exact fun hEq ↦ notMem_core_outer_of_notMem_pair hu (by decide) h4 (hEq ▸ by simp)
        · exact fun hEq ↦ notMem_core_outer_of_notMem_pair hu (by decide) h4 (hEq ▸ by simp)
    · refine ⟨0, fun u hu hne ↦ mem_fhrGraph2_edges_iff.mpr ⟨?_, ?_, ?_,
        core_outer_triple_mem_f43_edges hu hx hy hxy⟩⟩
      · exact fun hEq ↦ notMem_core_outer_of_notMem_pair hu (by decide) h6 (hEq ▸ by simp)
      · exact fun hEq ↦ notMem_core_outer_of_notMem_pair hu (by decide) h6 (hEq ▸ by simp)
      · exact fun hEq ↦ notMem_core_outer_of_lt_four (by decide) hx hy hne (hEq ▸ by simp)

/-- The `15`-edge forbidden `3`-uniform hypergraph `f43Minus` is not two-colorable. -/
theorem not_isTwoColorable3_f43Minus : ¬ f43Minus.IsTwoColorable3 := fun h ↦
  not_isTwoColorable3_fhrGraph1 (h.of_embeds fhrGraph1_embeds_f43Minus)

/-- For every `n`, the balanced complete bipartite `3`-uniform hypergraph `balancedBipartite3 n` is
`fhrFamily`-free. -/
theorem isFree_fhrFamily_balancedBipartite3 (n : ℕ) :
    (balancedBipartite3 n).IsFree fhrFamily :=
  isFree_fhrFamily_iff.mpr
    ⟨fun h ↦ not_isTwoColorable3_fhrGraph1 ((isTwoColorable3_balancedBipartite3 n).of_embeds h),
      fun h ↦ not_isTwoColorable3_fhrGraph2 ((isTwoColorable3_balancedBipartite3 n).of_embeds h)⟩

/-- For every `n`, `f43Minus` does not embed into `balancedBipartite3 n`. -/
theorem not_embeds_f43Minus_balancedBipartite3 (n : ℕ) :
    ¬ f43Minus.Embeds (balancedBipartite3 n) :=
  not_embeds_f43Minus_of_isFree_fhrFamily (isFree_fhrFamily_balancedBipartite3 n)

end NonTwoColorableAndBipartiteFreeness

/-! ### Complete four-set link-weight bound -/

section CompleteFourSetLinks

private lemma pair_right_injective {V : Type*} [DecidableEq V] (v : V) :
    Function.Injective (fun z : V ↦ ({v, z} : Finset V)) := by
  intro z₁ z₂ hEq
  change ({v, z₁} : Finset V) = {v, z₂} at hEq
  have hz₁ : z₁ ∈ ({v, z₂} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self z₁)
  rcases mem_insert.mp hz₁ with rfl | hz₁'
  · have hz₂ : z₂ ∈ ({z₁, z₁} : Finset V) :=
      hEq.symm ▸ mem_insert_of_mem (mem_singleton_self z₂)
    exact (by simpa using hz₂ : z₂ = z₁).symm
  · exact mem_singleton.mp hz₁'

private lemma sum_powersetCard_two_insert {V : Type*} [DecidableEq V]
    {A : Finset V} {v : V} (hv : v ∉ A) (f : Finset V → ℕ) :
    ∑ P ∈ (insert v A).powersetCard 2, f P =
      ∑ P ∈ A.powersetCard 2, f P + ∑ z ∈ A, f {v, z} := by
  let E₂ : Finset (Finset V) := A.image fun z ↦ ({v, z} : Finset V)
  have hunion : (insert v A).powersetCard 2 = A.powersetCard 2 ∪ E₂ := by
    ext P
    simp only [E₂, mem_union, mem_powersetCard, mem_image]
    refine ⟨fun ⟨hPsub, hP2⟩ ↦ ?_, ?_⟩
    · by_cases hvP : v ∈ P
      · have hcard1 : #(P.erase v) = 1 := by rw [card_erase_of_mem hvP, hP2]
        rcases card_eq_one.mp hcard1 with ⟨z, hzEq⟩
        have hz_er : z ∈ P.erase v := hzEq ▸ mem_singleton_self z
        have hzA : z ∈ A :=
          (mem_insert.mp (hPsub (mem_of_mem_erase hz_er))).resolve_left (ne_of_mem_erase hz_er)
        exact Or.inr ⟨z, hzA, by rw [← hzEq, insert_erase hvP]⟩
      · exact Or.inl ⟨fun x hx ↦ (mem_insert.mp (hPsub hx)).resolve_left fun hxv ↦ hvP (hxv ▸ hx),
          hP2⟩
    · rintro (⟨hPA, hP2⟩ | ⟨z, hzA, rfl⟩)
      · exact ⟨hPA.trans (subset_insert v A), hP2⟩
      · exact ⟨insert_subset (mem_insert_self v A)
          (singleton_subset_iff.mpr (mem_insert_of_mem hzA)),
          card_pair fun hEq ↦ hv (hEq ▸ hzA)⟩
  have hdisj : Disjoint (A.powersetCard 2) E₂ := by
    refine disjoint_left.mpr fun P hP₁ hP₂ ↦ ?_
    rcases mem_image.mp hP₂ with ⟨z, _, rfl⟩
    exact hv ((mem_powersetCard.mp hP₁).1 (mem_insert_self v {z}))
  rw [hunion, sum_union hdisj, sum_image fun z₁ _ z₂ _ hEq ↦ pair_right_injective v hEq]

/-- In an `f43Minus`-free `3`-uniform hypergraph `H`, if `S` is a complete `4`-element vertex set
and `U` is disjoint from `S`, then the sum of `H.coreWeight S P` over all `2`-element subsets
`P ⊆ U` is at most `gammaBound (#U)`. -/
theorem sum_coreWeight_le_gammaBound {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S U : Finset V}
    (hfree : ¬ f43Minus.Embeds H) (hS : #S = 4) (hcomp : H.IsCompleteSet S)
    (hdisj : Disjoint S U) :
    ∑ P ∈ U.powersetCard 2, H.coreWeight S P ≤ gammaBound (#U) := by
  suffices hmain : ∀ m : ℕ, ∀ U : Finset V, Disjoint S U → #U = m →
      ∑ P ∈ U.powersetCard 2, H.coreWeight S P ≤ gammaBound m from
    hmain (#U) U hdisj rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U hdisjU hUm
    by_cases hall : ∀ P ∈ U.powersetCard 2, H.coreWeight S P ≤ 3
    · calc ∑ P ∈ U.powersetCard 2, H.coreWeight S P
          ≤ ∑ _P ∈ U.powersetCard 2, 3 := sum_le_sum hall
        _ = 3 * m.choose 2 := by rw [sum_const, card_powersetCard, hUm, smul_eq_mul, mul_comm]
        _ ≤ gammaBound m := by rw [gammaBound_def]; omega
    · push Not at hall
      rcases hall with ⟨P₀, hP₀mem, hP₀gt⟩
      rcases mem_powersetCard.mp hP₀mem with ⟨hP₀U, hP₀card⟩
      have hP₀le : H.coreWeight S P₀ ≤ 4 := (H.coreWeight_le_card S P₀).trans_eq hS
      have hP₀eq : H.coreWeight S P₀ = 4 := by omega
      have hm2 : 2 ≤ m := hUm ▸ (hP₀card ▸ card_le_card hP₀U)
      rcases card_eq_two.mp hP₀card with ⟨x, y, hxy, rfl⟩
      have hxU : x ∈ U := hP₀U (mem_insert_self x {y})
      have hyU : y ∈ U := hP₀U (mem_insert_of_mem (mem_singleton_self y))
      let U' : Finset V := (U.erase x).erase y
      have hy_er : y ∈ U.erase x := mem_erase.mpr ⟨hxy.symm, hyU⟩
      have hyU' : y ∉ U' := notMem_erase y (U.erase x)
      have hins_y : insert y U' = U.erase x := insert_erase hy_er
      have hx_er : x ∉ insert y U' := by rw [hins_y]; exact notMem_erase x U
      have hins_x : insert x (insert y U') = U := by rw [hins_y, insert_erase hxU]
      have hU'sub : U' ⊆ U := (erase_subset y (U.erase x)).trans (erase_subset x U)
      have hU'card : #U' = m - 2 := by
        rw [card_erase_of_mem hy_er, card_erase_of_mem hxU, hUm]; omega
      have hih : ∑ P ∈ U'.powersetCard 2, H.coreWeight S P ≤ gammaBound (m - 2) :=
        ih (m - 2) (by omega) U' (hdisjU.mono_right hU'sub) hU'card
      have hpair_le : ∀ z ∈ U', H.coreWeight S {x, z} + H.coreWeight S {y, z} ≤ 6 := by
        intro z hz
        have hzU : z ∈ U := hU'sub hz
        have hyz : y ≠ z := (ne_of_mem_erase hz).symm
        have hxz : x ≠ z := (ne_of_mem_erase (mem_of_mem_erase hz)).symm
        have h10 := coreWeight_triple_le_ten_of_not_embeds_f43Minus hfree hS hcomp
          (disjoint_right.mp hdisjU hxU) (disjoint_right.mp hdisjU hyU)
          (disjoint_right.mp hdisjU hzU) hxy hxz hyz
        omega
      have hsum_z : ∑ z ∈ U', (H.coreWeight S {x, z} + H.coreWeight S {y, z}) ≤ 6 * (m - 2) :=
        calc ∑ z ∈ U', (H.coreWeight S {x, z} + H.coreWeight S {y, z})
            ≤ ∑ _z ∈ U', 6 := sum_le_sum hpair_le
          _ = 6 * (m - 2) := by rw [sum_const, hU'card, smul_eq_mul, mul_comm]
      have hdecomp : ∑ P ∈ U.powersetCard 2, H.coreWeight S P =
          ∑ P ∈ U'.powersetCard 2, H.coreWeight S P + H.coreWeight S {x, y} +
            ∑ z ∈ U', (H.coreWeight S {x, z} + H.coreWeight S {y, z}) := by
        rw [← hins_x, sum_powersetCard_two_insert hx_er, sum_powersetCard_two_insert hyU',
          sum_insert hyU', sum_add_distrib]
        omega
      have hg2 := gammaBound_add_two (m - 2)
      rw [show m - 2 + 2 = m by omega] at hg2
      omega

/-- Cardinality-indexed form of `sum_coreWeight_le_gammaBound` when `#U = m`. -/
theorem sum_coreWeight_le_gammaBound_of_card {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S U : Finset V} {m : ℕ}
    (hfree : ¬ f43Minus.Embeds H) (hS : #S = 4) (hcomp : H.IsCompleteSet S)
    (hdisj : Disjoint S U) (hU : #U = m) :
    ∑ P ∈ U.powersetCard 2, H.coreWeight S P ≤ gammaBound m :=
  hU ▸ sum_coreWeight_le_gammaBound hfree hS hcomp hdisj

/-- In an `f43Minus`-free `3`-uniform hypergraph `H` on a finite vertex type `V`, any complete
`4`-element vertex set `S` satisfies `#(H.sliceEdges S 1) ≤ gammaBound (Fintype.card V - 4)`. -/
theorem card_sliceEdges_one_le_gammaBound {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V}
    (hfree : ¬ f43Minus.Embeds H) (hS : #S = 4) (hcomp : H.IsCompleteSet S) :
    #(H.sliceEdges S 1) ≤ gammaBound (Fintype.card V - 4) := by
  rw [← H.sum_coreWeight_compl_eq_card_sliceEdges_one S]
  refine sum_coreWeight_le_gammaBound_of_card hfree hS hcomp disjoint_sdiff_self_right ?_
  rw [card_sdiff_of_subset (subset_univ S), card_univ, hS]

end CompleteFourSetLinks

/-! ### Pair extension bound into a complete five-set -/

section FiveCliquePairExtension

variable {V : Type*} [DecidableEq V]

private lemma triple_rotate_right (a b c : V) :
    ({a, b, c} : Finset V) = {c, a, b} := by
  ext z; simp only [mem_insert, mem_singleton]; tauto

private def missingLinkPairs (H : UniformHypergraph 3 V) (w : V) (X : Finset V) :
    Finset (Finset V) :=
  X.powersetCard 2 \ H.linkEdges w X

private def missingLinkDeg (H : UniformHypergraph 3 V) (w : V) (X : Finset V) (z : V) : ℕ :=
  #((missingLinkPairs H w X).filter (z ∈ ·))

private lemma card_missingLinkPairs_of_card_five {H : UniformHypergraph 3 V} {X : Finset V}
    {w : V} (hX : #X = 5) (hl : #(H.linkEdges w X) = 8) :
    #(missingLinkPairs H w X) = 2 := by
  rw [missingLinkPairs, card_sdiff_of_subset (H.linkEdges_subset_powersetCard_two w X),
    card_powersetCard, hX, hl]
  decide

private lemma mem_edges_insert_iff_notMem_missingLinkPairs {H : UniformHypergraph 3 V}
    {X P : Finset V} {w : V} (hP : P ∈ X.powersetCard 2) :
    insert w P ∈ H.edges ↔ P ∉ missingLinkPairs H w X := by
  rcases mem_powersetCard.mp hP with ⟨hPX, hP2⟩
  simp only [missingLinkPairs, mem_sdiff, hP, true_and, not_not, mem_linkEdges_iff, hPX, hP2]

private lemma sum_missingLinkDeg_eq (H : UniformHypergraph 3 V) (w : V) (X : Finset V) :
    ∑ z ∈ X, missingLinkDeg H w X z = 2 * #(missingLinkPairs H w X) := by
  simp only [missingLinkDeg]
  calc ∑ z ∈ X, #((missingLinkPairs H w X).filter (z ∈ ·))
      = ∑ z ∈ X, ∑ P ∈ missingLinkPairs H w X, if z ∈ P then 1 else 0 := by
        refine sum_congr rfl fun z _ ↦ ?_
        rw [card_filter]
    _ = ∑ P ∈ missingLinkPairs H w X, ∑ z ∈ X, if z ∈ P then 1 else 0 := sum_comm
    _ = ∑ P ∈ missingLinkPairs H w X, 2 := by
        refine sum_congr rfl fun P hP ↦ ?_
        rcases mem_powersetCard.mp (sdiff_subset hP) with ⟨hPX, hP2⟩
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hPX, hP2]
    _ = 2 * #(missingLinkPairs H w X) := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma card_filter_pair_mem_missingLinkPairs (H : UniformHypergraph 3 V)
    (X : Finset V) (w z : V) :
    #((X.erase z).filter fun x ↦ ({x, z} : Finset V) ∈ missingLinkPairs H w X) =
      missingLinkDeg H w X z := by
  refine card_bij (fun x _ ↦ ({x, z} : Finset V)) (fun x hx ↦ ?_)
    (fun x₁ _ x₂ _ hEq ↦ ?_) (fun P hP ↦ ?_)
  · exact mem_filter.mpr ⟨(mem_filter.mp hx).2, mem_insert_of_mem (mem_singleton_self z)⟩
  · rw [pair_comm x₁ z, pair_comm x₂ z] at hEq
    exact pair_right_injective z hEq
  · rcases mem_filter.mp hP with ⟨hPM, hzP⟩
    rcases mem_powersetCard.mp (sdiff_subset hPM) with ⟨hPX, hP2⟩
    have hcard1 : #(P.erase z) = 1 := by rw [card_erase_of_mem hzP, hP2]
    rcases card_eq_one.mp hcard1 with ⟨x, hxEq⟩
    have hx_er : x ∈ P.erase z := hxEq ▸ mem_singleton_self x
    have hxXz : x ∈ X.erase z :=
      mem_erase.mpr ⟨ne_of_mem_erase hx_er, hPX (mem_of_mem_erase hx_er)⟩
    have hPeq : ({x, z} : Finset V) = P := by
      rw [pair_comm x z, show ({z, x} : Finset V) = insert z {x} from rfl, ← hxEq,
        insert_erase hzP]
    exact ⟨x, mem_filter.mpr ⟨hxXz, hPeq ▸ hPM⟩, hPeq⟩

private lemma coreWeight_erase_pair_add_missingLinkDeg {H : UniformHypergraph 3 V} {X : Finset V}
    {w z : V} (hz : z ∈ X) :
    H.coreWeight (X.erase z) {z, w} + missingLinkDeg H w X z = #(X.erase z) := by
  rw [coreWeight_def, ← card_filter_pair_mem_missingLinkPairs H X w z]
  have hfilt : (X.erase z).filter (fun x ↦ insert x {z, w} ∈ H.edges) =
      (X.erase z).filter (fun x ↦ ¬ ({x, z} : Finset V) ∈ missingLinkPairs H w X) := by
    refine filter_congr fun x hx ↦ ?_
    have hxX : x ∈ X := mem_of_mem_erase hx
    have hxz : x ≠ z := ne_of_mem_erase hx
    have hP : ({x, z} : Finset V) ∈ X.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset hxX (singleton_subset_iff.mpr hz), card_pair hxz⟩
    rw [show (insert x {z, w} : Finset V) = insert w {x, z} from triple_rotate_right x z w,
      mem_edges_insert_iff_notMem_missingLinkPairs hP]
  rw [hfilt, add_comm, card_filter_add_card_filter_not]

private lemma eight_add_card_erase_le_ten_add_deg {H : UniformHypergraph 3 V} {X : Finset V}
    {u v z : V} (hfree : ¬ f43Minus.Embeds H) (hX : #X = 5) (hcomp : H.IsCompleteSet X)
    (hu : u ∉ X) (hv : v ∉ X) (huv : u ≠ v) (hz : z ∈ X) :
    8 + #((X.filter fun x ↦ insert x {u, v} ∈ H.edges).erase z) ≤
      10 + missingLinkDeg H u X z + missingLinkDeg H v X z := by
  have hS₀card : #(X.erase z) = 4 := by rw [card_erase_of_mem hz, hX]
  have hS₀comp : H.IsCompleteSet (X.erase z) := hcomp.mono (erase_subset z X)
  have h10 := coreWeight_triple_le_ten_of_not_embeds_f43Minus hfree hS₀card hS₀comp
    (notMem_erase z X) (fun h ↦ hu (mem_of_mem_erase h)) (fun h ↦ hv (mem_of_mem_erase h))
    (fun h ↦ hu (h ▸ hz)) (fun h ↦ hv (h ▸ hz)) huv
  have hwu := coreWeight_erase_pair_add_missingLinkDeg (H := H) (w := u) hz
  have hwv := coreWeight_erase_pair_add_missingLinkDeg (H := H) (w := v) hz
  have hwuv : H.coreWeight (X.erase z) {u, v} =
      #((X.filter fun x ↦ insert x {u, v} ∈ H.edges).erase z) := by
    rw [coreWeight_def]; congr 1; ext x
    simp only [mem_filter, mem_erase, and_assoc]
  rw [hS₀card] at hwu hwv
  omega

private lemma missingLinkDeg_pair_add_disjoint_le {H : UniformHypergraph 3 V} {X : Finset V}
    {w x y : V} (hxy : x ≠ y) (hnotM : ({x, y} : Finset V) ∉ missingLinkPairs H w X) :
    missingLinkDeg H w X x + missingLinkDeg H w X y +
        #(missingLinkPairs H w X ∩ ((X.erase x).erase y).powersetCard 2) ≤
      #(missingLinkPairs H w X) := by
  let M := missingLinkPairs H w X
  let Mx := M.filter (x ∈ ·)
  let My := M.filter (y ∈ ·)
  let Mr := M ∩ ((X.erase x).erase y).powersetCard 2
  have hdisj_xy : Disjoint Mx My := by
    refine disjoint_left.mpr fun P hPx hPy ↦ hnotM ?_
    have hPM : P ∈ M := (mem_filter.mp hPx).1
    have hP2 : #P = 2 := (mem_powersetCard.mp (sdiff_subset hPM)).2
    have hEq : ({x, y} : Finset V) = P :=
      eq_of_subset_of_card_le
        (insert_subset (mem_filter.mp hPx).2 (singleton_subset_iff.mpr (mem_filter.mp hPy).2))
        (by rw [card_pair hxy, hP2])
    exact hEq ▸ hPM
  have hdisj_xyr : Disjoint (Mx ∪ My) Mr := by
    refine disjoint_left.mpr fun P hPxy hPr ↦ ?_
    have hPsub := (mem_powersetCard.mp (mem_inter.mp hPr).2).1
    rcases mem_union.mp hPxy with hPx | hPy
    · exact notMem_erase x X (mem_of_mem_erase (hPsub (mem_filter.mp hPx).2))
    · exact notMem_erase y (X.erase x) (hPsub (mem_filter.mp hPy).2)
  have hsub : (Mx ∪ My) ∪ Mr ⊆ M :=
    union_subset (union_subset (filter_subset _ M) (filter_subset _ M)) inter_subset_left
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj_xyr, card_union_of_disjoint hdisj_xy] at hcard
  exact hcard

private lemma isCompleteSet_pair_ext_core {H : UniformHypergraph 3 V} {X : Finset V}
    {u v x y : V} (hu : u ∉ X) (hv : v ∉ X) (huv : u ≠ v) (hxX : x ∈ X) (hyX : y ∈ X)
    (hxy : x ≠ y) (hxC : insert x {u, v} ∈ H.edges) (hyC : insert y {u, v} ∈ H.edges)
    (hnotMu : ({x, y} : Finset V) ∉ missingLinkPairs H u X)
    (hnotMv : ({x, y} : Finset V) ∉ missingLinkPairs H v X) :
    H.IsCompleteSet {u, v, x, y} := by
  let S₂ : Finset V := {u, v, x, y}
  have hS₂card : #S₂ = 4 := by
    rw [card_insert_of_notMem (by simp [huv, show u ≠ x from fun h ↦ hu (h ▸ hxX),
        show u ≠ y from fun h ↦ hu (h ▸ hyX)]),
      card_insert_of_notMem (by simp [show v ≠ x from fun h ↦ hv (h ▸ hxX),
        show v ≠ y from fun h ↦ hv (h ▸ hyX)]),
      card_pair hxy]
  have hxyP : ({x, y} : Finset V) ∈ X.powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset hxX (singleton_subset_iff.mpr hyX), card_pair hxy⟩
  refine isCompleteSet_iff.mpr fun e he ↦ ?_
  rcases mem_powersetCard.mp he with ⟨heS₂, he3⟩
  have hsdiff : #(S₂ \ e) = 1 := by rw [card_sdiff_of_subset heS₂, hS₂card, he3]
  rcases card_eq_one.mp hsdiff with ⟨w, hwEq⟩
  have hwmem : w ∈ S₂ ∧ w ∉ e := mem_sdiff.mp (hwEq ▸ mem_singleton_self w)
  have he_eq : e = S₂.erase w := by
    ext z; simp only [mem_erase]
    refine ⟨fun hz ↦ ⟨fun hzw ↦ hwmem.2 (hzw ▸ hz), heS₂ hz⟩, fun ⟨hzw, hzS⟩ ↦ ?_⟩
    by_contra hnot
    exact hzw (mem_singleton.mp (hwEq ▸ mem_sdiff.mpr ⟨hzS, hnot⟩))
  have hwS₂ := hwmem.1
  simp only [S₂, mem_insert, mem_singleton] at hwS₂
  rcases hwS₂ with rfl | rfl | rfl | rfl
  · have hEq : S₂.erase w = insert v {x, y} := by
      ext z; simp only [S₂, mem_erase, mem_insert, mem_singleton]
      refine ⟨fun ⟨hzu, hz⟩ ↦ hz.resolve_left hzu, fun hz ↦ ⟨?_, Or.inr hz⟩⟩
      rintro rfl
      rcases hz with rfl | rfl | rfl
      · exact huv rfl
      · exact hu hxX
      · exact hu hyX
    rw [he_eq, hEq]; exact (mem_edges_insert_iff_notMem_missingLinkPairs hxyP).mpr hnotMv
  · have hEq : S₂.erase w = insert u {x, y} := by
      ext z; simp only [S₂, mem_erase, mem_insert, mem_singleton]
      refine ⟨fun ⟨hzv, hz⟩ ↦ ?_, fun hz ↦ ⟨?_, ?_⟩⟩
      · rcases hz with rfl | rfl | hz'
        · exact Or.inl rfl
        · exact absurd rfl hzv
        · exact Or.inr hz'
      · rintro rfl
        rcases hz with rfl | rfl | rfl
        · exact huv.symm rfl
        · exact hv hxX
        · exact hv hyX
      · rcases hz with rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hz')
    rw [he_eq, hEq]; exact (mem_edges_insert_iff_notMem_missingLinkPairs hxyP).mpr hnotMu
  · have hEq : S₂.erase w = insert y {u, v} := by
      ext z; simp only [S₂, mem_erase, mem_insert, mem_singleton]
      refine ⟨fun ⟨hzx, hz⟩ ↦ ?_, fun hz ↦ ⟨?_, ?_⟩⟩
      · rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hzx
        · exact Or.inl rfl
      · rintro rfl
        rcases hz with rfl | rfl | rfl
        · exact hxy.symm rfl
        · exact hu hxX
        · exact hv hxX
      · rcases hz with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    rw [he_eq, hEq]; exact hyC
  · have hEq : S₂.erase w = insert x {u, v} := by
      ext z; simp only [S₂, mem_erase, mem_insert, mem_singleton]
      refine ⟨fun ⟨hzy, hz⟩ ↦ ?_, fun hz ↦ ⟨?_, ?_⟩⟩
      · rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
        · exact absurd rfl hzy
      · rintro rfl
        rcases hz with rfl | rfl | rfl
        · exact hxy rfl
        · exact hu hyX
        · exact hv hyX
      · rcases hz with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    rw [he_eq, hEq]; exact hxC

private lemma not_two_le_deg_of_mem_coreExt {H : UniformHypergraph 3 V} {X : Finset V}
    {u v q x : V} (hfree : ¬ f43Minus.Embeds H) (hX : #X = 5) (hcomp : H.IsCompleteSet X)
    (hu : u ∉ X) (hv : v ∉ X) (huv : u ≠ v)
    (hMu : #(missingLinkPairs H u X) = 2) (hMv : #(missingLinkPairs H v X) = 2)
    (hqX : q ∈ X) (hdq : 2 ≤ missingLinkDeg H u X q + missingLinkDeg H v X q)
    (hdegC : ∀ z ∈ X.erase q, 1 ≤ missingLinkDeg H u X z + missingLinkDeg H v X z)
    (hC_edges : ∀ z ∈ X.erase q, insert z {u, v} ∈ H.edges)
    (hxC : x ∈ X.erase q) (hdx : 2 ≤ missingLinkDeg H u X x + missingLinkDeg H v X x) :
    False := by
  let C := X.erase q
  have hCcard : #C = 4 := by rw [card_erase_of_mem hqX, hX]
  let Iu := (missingLinkPairs H u X).filter (· ⊆ C)
  let Iv := (missingLinkPairs H v X).filter (· ⊆ C)
  have hIu_le : missingLinkDeg H u X q + #Iu ≤ 2 := by
    have hdisj : Disjoint ((missingLinkPairs H u X).filter (q ∈ ·)) Iu :=
      disjoint_left.mpr fun P hPq hPC ↦
        notMem_erase q X ((mem_filter.mp hPC).2 (mem_filter.mp hPq).2)
    have hle := card_le_card
      (union_subset (filter_subset (q ∈ ·) (missingLinkPairs H u X))
        (filter_subset (· ⊆ C) (missingLinkPairs H u X)))
    rw [card_union_of_disjoint hdisj, hMu] at hle
    exact hle
  have hIv_le : missingLinkDeg H v X q + #Iv ≤ 2 := by
    have hdisj : Disjoint ((missingLinkPairs H v X).filter (q ∈ ·)) Iv :=
      disjoint_left.mpr fun P hPq hPC ↦
        notMem_erase q X ((mem_filter.mp hPC).2 (mem_filter.mp hPq).2)
    have hle := card_le_card
      (union_subset (filter_subset (q ∈ ·) (missingLinkPairs H v X))
        (filter_subset (· ⊆ C) (missingLinkPairs H v X)))
    rw [card_union_of_disjoint hdisj, hMv] at hle
    exact hle
  have hIunion_le : #(Iu ∪ Iv) ≤ 2 := by
    have hle := card_union_le Iu Iv; omega
  let E_x := (C.erase x).image fun y ↦ ({x, y} : Finset V)
  have hE_x_card : #E_x = 3 := by
    rw [card_image_of_injective _ (pair_right_injective x), card_erase_of_mem hxC, hCcard]
  have hnot_sub : ¬ E_x ⊆ Iu ∪ Iv := fun hsub ↦ by
    have hle := (card_le_card hsub).trans hIunion_le; omega
  rcases not_subset.mp hnot_sub with ⟨P₀, hP₀E, hP₀not⟩
  rcases mem_image.mp hP₀E with ⟨y, hyCx, rfl⟩
  have hyC : y ∈ C := mem_of_mem_erase hyCx
  have hxy : x ≠ y := (ne_of_mem_erase hyCx).symm
  have hxyC_sub : ({x, y} : Finset V) ⊆ C := insert_subset hxC (singleton_subset_iff.mpr hyC)
  have hnotMu : ({x, y} : Finset V) ∉ missingLinkPairs H u X := fun hmem ↦
    hP₀not (mem_union_left Iv (mem_filter.mpr ⟨hmem, hxyC_sub⟩))
  have hnotMv : ({x, y} : Finset V) ∉ missingLinkPairs H v X := fun hmem ↦
    hP₀not (mem_union_right Iu (mem_filter.mpr ⟨hmem, hxyC_sub⟩))
  have hxX : x ∈ X := mem_of_mem_erase hxC
  have hyX : y ∈ X := mem_of_mem_erase hyC
  let S₂ : Finset V := {u, v, x, y}
  let T₂ : Finset V := (X.erase x).erase y
  have hS₂card : #S₂ = 4 := by
    rw [card_insert_of_notMem (by simp [huv, show u ≠ x from fun h ↦ hu (h ▸ hxX),
        show u ≠ y from fun h ↦ hu (h ▸ hyX)]),
      card_insert_of_notMem (by simp [show v ≠ x from fun h ↦ hv (h ▸ hxX),
        show v ≠ y from fun h ↦ hv (h ▸ hyX)]),
      card_pair hxy]
  have hT₂card : #T₂ = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyX⟩), card_erase_of_mem hxX, hX]
  have hT₂subX : T₂ ⊆ X := (erase_subset y (X.erase x)).trans (erase_subset x X)
  have hdisj₂ : Disjoint S₂ T₂ := by
    refine disjoint_right.mpr fun w hw hS₂w ↦ ?_
    simp only [S₂, mem_insert, mem_singleton] at hS₂w
    rcases hS₂w with hwu | hwv | hwx | hwy
    · exact hu (hwu ▸ hT₂subX hw)
    · exact hv (hwv ▸ hT₂subX hw)
    · exact ne_of_mem_erase (mem_of_mem_erase hw) hwx
    · exact ne_of_mem_erase hw hwy
  have hcomp₂ : H.IsCompleteSet S₂ :=
    isCompleteSet_pair_ext_core hu hv huv hxX hyX hxy (hC_edges x hxC) (hC_edges y hyC)
      hnotMu hnotMv
  have hcw_eq : ∀ P ∈ T₂.powersetCard 2,
      H.coreWeight S₂ P + (if P ∈ missingLinkPairs H u X then 1 else 0) +
        (if P ∈ missingLinkPairs H v X then 1 else 0) = 4 := by
    intro P hP
    rcases mem_powersetCard.mp hP with ⟨hPT₂, hP2⟩
    have hPX : P ∈ X.powersetCard 2 := mem_powersetCard.mpr ⟨hPT₂.trans hT₂subX, hP2⟩
    have hxnotP : x ∉ P := fun h ↦ notMem_erase x X (mem_of_mem_erase (hPT₂ h))
    have hynotP : y ∉ P := fun h ↦ notMem_erase y (X.erase x) (hPT₂ h)
    have hx_edge : insert x P ∈ H.edges :=
      hcomp.mem_edges (insert_subset hxX (hPT₂.trans hT₂subX))
        (by rw [card_insert_of_notMem hxnotP, hP2])
    have hy_edge : insert y P ∈ H.edges :=
      hcomp.mem_edges (insert_subset hyX (hPT₂.trans hT₂subX))
        (by rw [card_insert_of_notMem hynotP, hP2])
    have hu_not : u ∉ ({v, x, y} : Finset V) := by
      simp [huv, show u ≠ x from fun h ↦ hu (h ▸ hxX), show u ≠ y from fun h ↦ hu (h ▸ hyX)]
    have hv_not : v ∉ ({x, y} : Finset V) := by
      simp [show v ≠ x from fun h ↦ hv (h ▸ hxX), show v ≠ y from fun h ↦ hv (h ▸ hyX)]
    have hfilt_xy : ({x, y} : Finset V).filter (fun w ↦ insert w P ∈ H.edges) = {x, y} := by
      refine filter_true_of_mem fun w hw ↦ ?_
      rcases mem_insert.mp hw with hwx | hwy
      · exact hwx ▸ hx_edge
      · exact (mem_singleton.mp hwy) ▸ hy_edge
    have hu_iff : insert u P ∈ H.edges ↔ P ∉ missingLinkPairs H u X :=
      mem_edges_insert_iff_notMem_missingLinkPairs hPX
    have hv_iff : insert v P ∈ H.edges ↔ P ∉ missingLinkPairs H v X :=
      mem_edges_insert_iff_notMem_missingLinkPairs hPX
    rw [coreWeight_def, show S₂ = insert u (insert v {x, y}) from rfl, filter_insert,
      filter_insert, hfilt_xy]
    simp only [hu_iff, hv_iff]
    by_cases hPu : P ∈ missingLinkPairs H u X <;> by_cases hPv : P ∈ missingLinkPairs H v X
    · simp only [hPu, hPv, not_true_eq_false, ↓reduceIte, card_pair hxy]
    · simp only [hPu, hPv, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      rw [card_insert_of_notMem hv_not, card_pair hxy]
    · simp only [hPu, hPv, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      rw [card_insert_of_notMem (fun h ↦ hu_not (mem_insert_of_mem h)), card_pair hxy]
    · simp only [hPu, hPv, not_false_eq_true, ↓reduceIte]
      rw [card_insert_of_notMem hu_not, card_insert_of_notMem hv_not, card_pair hxy]
  have hsum_eq : (∑ P ∈ T₂.powersetCard 2, H.coreWeight S₂ P) +
      #(missingLinkPairs H u X ∩ T₂.powersetCard 2) +
      #(missingLinkPairs H v X ∩ T₂.powersetCard 2) = 12 := by
    have h1 : ∑ P ∈ T₂.powersetCard 2,
        (H.coreWeight S₂ P + (if P ∈ missingLinkPairs H u X then 1 else 0) +
          (if P ∈ missingLinkPairs H v X then 1 else 0)) = 12 := by
      rw [sum_congr rfl fun P hP ↦ hcw_eq P hP, sum_const, card_powersetCard, hT₂card, smul_eq_mul]
      decide
    have hru : ∑ P ∈ T₂.powersetCard 2, (if P ∈ missingLinkPairs H u X then 1 else 0) =
        #(missingLinkPairs H u X ∩ T₂.powersetCard 2) := by
      rw [← card_filter, filter_mem_eq_inter, inter_comm]
    have hrv : ∑ P ∈ T₂.powersetCard 2, (if P ∈ missingLinkPairs H v X then 1 else 0) =
        #(missingLinkPairs H v X ∩ T₂.powersetCard 2) := by
      rw [← card_filter, filter_mem_eq_inter, inter_comm]
    rw [sum_add_distrib, sum_add_distrib, hru, hrv] at h1
    exact h1
  have hlu_rem := missingLinkDeg_pair_add_disjoint_le (H := H) (X := X) (w := u) hxy hnotMu
  have hlv_rem := missingLinkDeg_pair_add_disjoint_le (H := H) (X := X) (w := v) hxy hnotMv
  rw [hMu] at hlu_rem
  rw [hMv] at hlv_rem
  dsimp only [T₂] at hsum_eq
  have hdy : 1 ≤ missingLinkDeg H u X y + missingLinkDeg H v X y := hdegC y hyC
  have hle10 := sum_coreWeight_le_ten_of_not_embeds_f43Minus hfree hS₂card hT₂card hdisj₂ hcomp₂
  dsimp only [T₂] at hle10
  omega

private lemma missingLinkPairs_eq_image_of_deg_eq_card {H : UniformHypergraph 3 V}
    {X : Finset V} {w q : V}
    (hdeg : missingLinkDeg H w X q = #(missingLinkPairs H w X)) :
    #((X.erase q).filter fun z ↦ ({q, z} : Finset V) ∈ missingLinkPairs H w X) =
        #(missingLinkPairs H w X) ∧
      missingLinkPairs H w X =
        ((X.erase q).filter fun z ↦ ({q, z} : Finset V) ∈ missingLinkPairs H w X).image
          fun z ↦ ({q, z} : Finset V) := by
  let A := (X.erase q).filter fun z ↦ ({q, z} : Finset V) ∈ missingLinkPairs H w X
  have hAeq : A = (X.erase q).filter fun z ↦ ({z, q} : Finset V) ∈ missingLinkPairs H w X := by
    refine filter_congr fun z _ ↦ ?_; rw [pair_comm q z]
  have hAcard : #A = #(missingLinkPairs H w X) := by
    rw [hAeq, card_filter_pair_mem_missingLinkPairs H X w q, hdeg]
  have himg_sub : (A.image fun z ↦ ({q, z} : Finset V)) ⊆ missingLinkPairs H w X := by
    intro P hP
    rcases mem_image.mp hP with ⟨z, hzA, rfl⟩
    exact (mem_filter.mp hzA).2
  have himg_card : #(A.image fun z ↦ ({q, z} : Finset V)) = #(missingLinkPairs H w X) := by
    rw [card_image_of_injective _ (pair_right_injective q), hAcard]
  exact ⟨hAcard, (eq_of_subset_of_card_le himg_sub himg_card.ge).symm⟩

private lemma not_star_missingLinkPairs {H : UniformHypergraph 3 V} {X : Finset V}
    {u v q : V} (hfree : ¬ f43Minus.Embeds H) (hcomp : H.IsCompleteSet X)
    (hu : u ∉ X) (hv : v ∉ X) (huv : u ≠ v) (hqX : q ∈ X)
    (hMu : #(missingLinkPairs H u X) = 2) (hMv : #(missingLinkPairs H v X) = 2)
    (hC_edges : ∀ z ∈ X.erase q, insert z {u, v} ∈ H.edges)
    (hdegC_eq1 : ∀ z ∈ X.erase q, missingLinkDeg H u X z + missingLinkDeg H v X z = 1)
    (hdu2 : missingLinkDeg H u X q = #(missingLinkPairs H u X))
    (hdv2 : missingLinkDeg H v X q = #(missingLinkPairs H v X)) :
    False := by
  rcases missingLinkPairs_eq_image_of_deg_eq_card hdu2 with ⟨hAu_card, hMu_img⟩
  rcases missingLinkPairs_eq_image_of_deg_eq_card hdv2 with ⟨hAv_card, hMv_img⟩
  let Au := (X.erase q).filter fun z ↦ ({q, z} : Finset V) ∈ missingLinkPairs H u X
  let Av := (X.erase q).filter fun z ↦ ({q, z} : Finset V) ∈ missingLinkPairs H v X
  rw [hMu] at hAu_card; rw [hMv] at hAv_card
  have hdisj_AuAv : Disjoint Au Av := by
    refine disjoint_left.mpr fun w hwAu hwAv ↦ ?_
    have hwXq : w ∈ X.erase q := (mem_filter.mp hwAu).1
    have h1u : 1 ≤ missingLinkDeg H u X w := card_pos.mpr
      ⟨{q, w}, mem_filter.mpr ⟨(mem_filter.mp hwAu).2, mem_insert_of_mem (mem_singleton_self w)⟩⟩
    have h1v : 1 ≤ missingLinkDeg H v X w := card_pos.mpr
      ⟨{q, w}, mem_filter.mpr ⟨(mem_filter.mp hwAv).2, mem_insert_of_mem (mem_singleton_self w)⟩⟩
    have hd1 := hdegC_eq1 w hwXq
    omega
  let S₃ : Finset V := insert v (insert q Au)
  let T₃ : Finset V := insert u Av
  have hqAu_sub : insert q Au ⊆ X :=
    insert_subset hqX ((filter_subset _ (X.erase q)).trans (erase_subset q X))
  have hAv_sub : Av ⊆ X := (filter_subset _ (X.erase q)).trans (erase_subset q X)
  have hq_not_Au : q ∉ Au := fun h ↦ notMem_erase q X (mem_filter.mp h).1
  have hq_not_Av : q ∉ Av := fun h ↦ notMem_erase q X (mem_filter.mp h).1
  have hv_not_qAu : v ∉ insert q Au := fun h ↦ hv (hqAu_sub h)
  have hu_not_Av : u ∉ Av := fun h ↦ hu (hAv_sub h)
  have hS₃card : #S₃ = 4 := by
    rw [card_insert_of_notMem hv_not_qAu, card_insert_of_notMem hq_not_Au, hAu_card]
  have hT₃card : #T₃ = 3 := by rw [card_insert_of_notMem hu_not_Av, hAv_card]
  have hdisj_qAu_Av : Disjoint (insert q Au) Av :=
    disjoint_insert_left.mpr ⟨hq_not_Av, hdisj_AuAv⟩
  have hdisj₃ : Disjoint S₃ T₃ := by
    refine disjoint_insert_left.mpr ⟨?_, disjoint_insert_right.mpr ⟨fun h ↦ hu (hqAu_sub h),
      hdisj_qAu_Av⟩⟩
    simp only [T₃, mem_insert]
    rintro (rfl | hvAv)
    · exact huv rfl
    · exact hv (hAv_sub hvAv)
  have hcomp₃ : H.IsCompleteSet S₃ := by
    refine isCompleteSet_iff.mpr fun e he ↦ ?_
    rcases mem_powersetCard.mp he with ⟨heS₃, he3⟩
    by_cases hve : v ∈ e
    · let P := e.erase v
      have hPsub : P ⊆ insert q Au := fun z hz ↦
        (mem_insert.mp (heS₃ (mem_of_mem_erase hz))).resolve_left (ne_of_mem_erase hz)
      have hP2 : #P = 2 := by rw [card_erase_of_mem hve, he3]
      have hPX : P ∈ X.powersetCard 2 := mem_powersetCard.mpr ⟨hPsub.trans hqAu_sub, hP2⟩
      have hPnotMv : P ∉ missingLinkPairs H v X := by
        rw [hMv_img]; intro hmem
        rcases mem_image.mp hmem with ⟨z, hzAv, hEq⟩
        exact disjoint_right.mp hdisj_qAu_Av hzAv
          (hPsub (hEq ▸ mem_insert_of_mem (mem_singleton_self z)))
      rw [← insert_erase hve]
      exact (mem_edges_insert_iff_notMem_missingLinkPairs hPX).mpr hPnotMv
    · exact hcomp.mem_edges
        (fun z hz ↦ hqAu_sub ((mem_insert.mp (heS₃ hz)).resolve_left fun hzv ↦ hve (hzv ▸ hz)))
        he3
  have hall_ext : ∀ P ∈ T₃.powersetCard 2, H.coreWeight S₃ P = 4 := by
    intro P hP
    rcases mem_powersetCard.mp hP with ⟨hPT₃, hP2⟩
    have hfilt_eq : S₃.filter (fun w ↦ insert w P ∈ H.edges) = S₃ := by
      refine filter_true_of_mem fun w hwS₃ ↦ ?_
      by_cases huP : u ∈ P
      · have hcard1 : #(P.erase u) = 1 := by rw [card_erase_of_mem huP, hP2]
        rcases card_eq_one.mp hcard1 with ⟨y, hyEq⟩
        have hy_er : y ∈ P.erase u := hyEq ▸ mem_singleton_self y
        have hyAv : y ∈ Av :=
          (mem_insert.mp (hPT₃ (mem_of_mem_erase hy_er))).resolve_left (ne_of_mem_erase hy_er)
        have hPeq : P = {u, y} := by
          rw [show ({u, y} : Finset V) = insert u {y} from rfl, ← hyEq, insert_erase huP]
        rw [hPeq]
        rcases mem_insert.mp hwS₃ with rfl | hwqAu
        · rw [show (insert w {u, y} : Finset V) = insert y {u, w} by
            ext z; simp only [mem_insert, mem_singleton]; tauto]
          exact hC_edges y (mem_filter.mp hyAv).1
        · have hwX : w ∈ X := hqAu_sub hwqAu
          have hyX : y ∈ X := hAv_sub hyAv
          have hwy : w ≠ y := fun hEq ↦ disjoint_left.mp hdisj_qAu_Av hwqAu (hEq ▸ hyAv)
          have hwyP : ({w, y} : Finset V) ∈ X.powersetCard 2 :=
            mem_powersetCard.mpr ⟨insert_subset hwX (singleton_subset_iff.mpr hyX), card_pair hwy⟩
          have hnotMu : ({w, y} : Finset V) ∉ missingLinkPairs H u X := by
            rw [hMu_img]; intro hmem
            rcases mem_image.mp hmem with ⟨z, hzAu, hEq⟩
            have hy_mem : y ∈ ({q, z} : Finset V) :=
              hEq ▸ mem_insert_of_mem (mem_singleton_self y)
            rcases mem_insert.mp hy_mem with rfl | hyz
            · exact hq_not_Av hyAv
            · exact disjoint_left.mp hdisj_AuAv hzAu (mem_singleton.mp hyz ▸ hyAv)
          rw [show (insert w {u, y} : Finset V) = insert u {w, y} by
            ext z; simp only [mem_insert, mem_singleton]; tauto]
          exact (mem_edges_insert_iff_notMem_missingLinkPairs hwyP).mpr hnotMu
      · have hPAv : P ⊆ Av := fun z hz ↦
          (mem_insert.mp (hPT₃ hz)).resolve_left fun hzu ↦ huP (hzu ▸ hz)
        have hPX : P ∈ X.powersetCard 2 := mem_powersetCard.mpr ⟨hPAv.trans hAv_sub, hP2⟩
        rcases mem_insert.mp hwS₃ with hwv | hwqAu
        · have hnotMv : P ∉ missingLinkPairs H v X := by
            rw [hMv_img]; intro hmem
            rcases mem_image.mp hmem with ⟨z, _, hEq⟩
            exact hq_not_Av (hPAv (hEq ▸ mem_insert_self q {z}))
          rw [hwv]
          exact (mem_edges_insert_iff_notMem_missingLinkPairs hPX).mpr hnotMv
        · have hwnotP : w ∉ P := fun hwP ↦ disjoint_left.mp hdisj_qAu_Av hwqAu (hPAv hwP)
          exact hcomp.mem_edges (insert_subset (hqAu_sub hwqAu) (hPAv.trans hAv_sub))
            (by rw [card_insert_of_notMem hwnotP, hP2])
    rw [coreWeight_def, hfilt_eq, hS₃card]
  have hsum12 : ∑ P ∈ T₃.powersetCard 2, H.coreWeight S₃ P = 12 := by
    rw [sum_congr rfl hall_ext, sum_const, card_powersetCard, hT₃card, smul_eq_mul]; decide
  have hle10 := sum_coreWeight_le_ten_of_not_embeds_f43Minus hfree hS₃card hT₃card hdisj₃ hcomp₃
  omega

/-- In an `f43Minus`-free `3`-uniform hypergraph `H`, if `X` is a complete `5`-element vertex set
and `u, v ∉ X` are distinct vertices satisfying `#(H.linkEdges u X) = 8` and
`#(H.linkEdges v X) = 8`, then `H.coreWeight X {u, v} ≤ 3`. -/
theorem coreWeight_pair_le_three_of_isCompleteSet_five {H : UniformHypergraph 3 V}
    {X : Finset V} {u v : V}
    (hfree : ¬ f43Minus.Embeds H) (hX : #X = 5) (hcomp : H.IsCompleteSet X)
    (hu : u ∉ X) (hv : v ∉ X) (huv : u ≠ v)
    (hlu : #(H.linkEdges u X) = 8) (hlv : #(H.linkEdges v X) = 8) :
    H.coreWeight X {u, v} ≤ 3 := by
  by_contra hgt
  let C := X.filter fun x ↦ insert x {u, v} ∈ H.edges
  have hC_ge4 : 4 ≤ #C := by rw [← coreWeight_def]; omega
  have hMu : #(missingLinkPairs H u X) = 2 := card_missingLinkPairs_of_card_five hX hlu
  have hMv : #(missingLinkPairs H v X) = 2 := card_missingLinkPairs_of_card_five hX hlv
  have hsum_deg : ∑ z ∈ X, (missingLinkDeg H u X z + missingLinkDeg H v X z) = 8 := by
    rw [sum_add_distrib, sum_missingLinkDeg_eq, sum_missingLinkDeg_eq, hMu, hMv]
  have hC_lt5 : #C < 5 := by
    by_contra hge5
    have hCeqX : C = X := eq_of_subset_of_card_le (filter_subset _ X) (by omega)
    have hdeg2 : ∀ z ∈ X, 2 ≤ missingLinkDeg H u X z + missingLinkDeg H v X z := by
      intro z hz
      have hloc := eight_add_card_erase_le_ten_add_deg hfree hX hcomp hu hv huv hz
      have hCz : #(C.erase z) = 4 := by rw [hCeqX, card_erase_of_mem hz, hX]
      change 8 + #(C.erase z) ≤ _ at hloc
      omega
    have h10 : 10 ≤ ∑ z ∈ X, (missingLinkDeg H u X z + missingLinkDeg H v X z) :=
      calc 10 = ∑ _z ∈ X, 2 := by rw [sum_const, hX, smul_eq_mul]
        _ ≤ ∑ z ∈ X, (missingLinkDeg H u X z + missingLinkDeg H v X z) := sum_le_sum hdeg2
    omega
  have hCcard : #C = 4 := by omega
  have hsdiff1 : #(X \ C) = 1 := by rw [card_sdiff_of_subset (filter_subset _ X), hX, hCcard]
  rcases card_eq_one.mp hsdiff1 with ⟨q, hqEq⟩
  have hqmem : q ∈ X ∧ q ∉ C := mem_sdiff.mp (hqEq ▸ mem_singleton_self q)
  have hC_eq_erase : C = X.erase q := by
    ext z; simp only [mem_erase]
    refine ⟨fun hzC ↦ ⟨fun hzq ↦ hqmem.2 (hzq ▸ hzC), (filter_subset _ X) hzC⟩,
      fun ⟨hzq, hzX⟩ ↦ ?_⟩
    by_contra hnotC
    exact hzq (mem_singleton.mp (hqEq ▸ mem_sdiff.mpr ⟨hzX, hnotC⟩))
  have hdq_ge2 : 2 ≤ missingLinkDeg H u X q + missingLinkDeg H v X q := by
    have hloc := eight_add_card_erase_le_ten_add_deg hfree hX hcomp hu hv huv hqmem.1
    change 8 + #(C.erase q) ≤ _ at hloc
    rw [erase_eq_of_notMem hqmem.2, hCcard] at hloc
    omega
  have hdegC_ge1 : ∀ z ∈ X.erase q, 1 ≤ missingLinkDeg H u X z + missingLinkDeg H v X z := by
    intro z hz
    have hzC : z ∈ C := hC_eq_erase ▸ hz
    have hloc := eight_add_card_erase_le_ten_add_deg hfree hX hcomp hu hv huv
      (mem_of_mem_erase hz)
    change 8 + #(C.erase z) ≤ _ at hloc
    rw [card_erase_of_mem hzC, hCcard] at hloc
    omega
  have hC_edges : ∀ z ∈ X.erase q, insert z {u, v} ∈ H.edges := by
    intro z hz
    have hzC : z ∈ C := by rwa [hC_eq_erase]
    exact (mem_filter.mp hzC).2
  have hdegC_eq1 : ∀ z ∈ X.erase q, missingLinkDeg H u X z + missingLinkDeg H v X z = 1 := by
    intro z hz
    have hge1 := hdegC_ge1 z hz
    have hle1 : missingLinkDeg H u X z + missingLinkDeg H v X z ≤ 1 := by
      by_contra hgt1
      exact not_two_le_deg_of_mem_coreExt hfree hX hcomp hu hv huv hMu hMv hqmem.1 hdq_ge2
        hdegC_ge1 hC_edges hz (by omega)
    omega
  have hdq_eq4 : missingLinkDeg H u X q + missingLinkDeg H v X q = 4 := by
    rw [← add_sum_erase X _ hqmem.1, sum_congr rfl hdegC_eq1, sum_const,
      card_erase_of_mem hqmem.1, hX, smul_eq_mul] at hsum_deg
    omega
  have hdu_le2 : missingLinkDeg H u X q ≤ 2 := (card_filter_le _ _).trans_eq hMu
  have hdv_le2 : missingLinkDeg H v X q ≤ 2 := (card_filter_le _ _).trans_eq hMv
  exact not_star_missingLinkPairs hfree hcomp hu hv huv hqmem.1 hMu hMv hC_edges hdegC_eq1
    (by omega) (by omega)

end FiveCliquePairExtension

end TauCeti.UniformHypergraph
