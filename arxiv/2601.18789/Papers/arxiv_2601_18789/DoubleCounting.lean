module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Agnijo Banerjee and Lawrence Hollom,
"Uniformly balanced $H$-factors in multicoloured complete graphs", arXiv:2601.18789 (v1),
https://arxiv.org/abs/2601.18789. Original paper copyright (c) 2026 Agnijo Banerjee and
Lawrence Hollom, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2601_18789.SwapWeights

/-!
# Edge-Swap Incidence Double-Counting (`arXiv:2601.18789v1`)

This module formalizes the exact edge-swap incidence double-counting identities and resulting
average inner-product inequalities from Section 3.3 of
Agnijo Banerjee and Lawrence Hollom, *Uniformly balanced $H$-factors in multicoloured complete
graphs* (`arXiv:2601.18789v1`). All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_18789.distinctCompPairs`,
  `Papers.arxiv_2601_18789.distinctCompPairs_def`,
  `Papers.arxiv_2601_18789.mem_distinctCompPairs_iff`:
  the finset of ordered vertex pairs `(u, v) : V × V` lying in distinct connected components of
  a subgraph `F`.
- `Papers.arxiv_2601_18789.sum_swap_removed_edgeWeight_eq`:
  summing removed swap edge inner products over all distinct-component ordered pairs `(u, v)`
  counts every edge of a $K_r$-factor `F` on `n * r` vertices `4 * r * (n - 1)` times.
- `Papers.arxiv_2601_18789.sum_swap_added_edgeWeight_eq`:
  summing added swap edge inner products over all distinct-component ordered pairs `(u, v)`
  counts every non-factor edge of the complete graph `4 * (r - 1)` times.
- `Papers.arxiv_2601_18789.edge_incidence_double_count_linear_ineq`,
  `Papers.arxiv_2601_18789.edge_incidence_double_count_ineq`,
  `Papers.arxiv_2601_18789.edge_incidence_double_count_ineq_of_swapVec`:
  when every distinct-component vertex swap has non-positive inner product along `v'`,
  `((r : ℝ) * (n - 1) + (r - 1)) * ⟪w, v'⟫ ≤ (r - 1) * ⟪w_⊤, v'⟫`, hence
  `⟪w, v'⟫ ≤ (α / n) * ‖v'‖` whenever `‖w_⊤‖ ≤ α`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.18789v1`), Section 3.3
(, lines 581–596):
- Lines 585–589: `sum_swap_removed_edgeWeight_eq`, `sum_swap_added_edgeWeight_eq`,
  `edge_incidence_double_count_linear_ineq`.
- Lines 590–596: `edge_incidence_double_count_ineq`,
  `edge_incidence_double_count_ineq_of_swapVec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_18789

open SimpleGraph
open scoped InnerProductSpace

section DistinctCompPairs

/-- The finset of ordered vertex pairs `(u, v) : V × V` lying in distinct connected components of
`F`. -/
noncomputable def distinctCompPairs {V : Type*} [Fintype V] (F : SimpleGraph V) :
    Finset (V × V) := by
  classical
  exact ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
    fun uv ↦ ¬ F.Reachable uv.1 uv.2

/-- Definitional expansion of `distinctCompPairs`. -/
theorem distinctCompPairs_def {V : Type*} [Fintype V] (F : SimpleGraph V) :
    distinctCompPairs F = by
      classical
      exact ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
        fun uv ↦ ¬ F.Reachable uv.1 uv.2 := by
  rfl

/-- Membership characterization for `distinctCompPairs`. -/
@[simp, grind =]
theorem mem_distinctCompPairs_iff {V : Type*} [Fintype V] {F : SimpleGraph V} {uv : V × V} :
    uv ∈ distinctCompPairs F ↔ ¬ F.Reachable uv.1 uv.2 := by
  classical simp [distinctCompPairs_def]

end DistinctCompPairs

section SwapEdgeHelpers

variable {V : Type*} [DecidableEq V]

private lemma mem_erase_image_of_swap_adj {r : ℕ}
    {F : SimpleGraph V} {S : Finset ((⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V))}
    (hpair : (S : Set ((⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V))).Pairwise
      (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)))
    (hF : F = ⨆ f ∈ S, (⊤ : SimpleGraph (Fin r)).map f.toEmbedding)
    {fa fb : (⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V)} (hfbS : fb ∈ S)
    {ta tb : Fin r} (hab : fa ta ≠ fb tb) {v : V}
    (hnotR : ¬ F.Reachable (fa ta) v)
    (hadj : F.Adj (Equiv.swap (fa ta) v (fa ta)) (Equiv.swap (fa ta) v (fb tb))) :
    v ∈ (Finset.univ.erase tb).image fb := by
  obtain ⟨hne', f, hfS, ⟨t₁, hft₁⟩, ⟨t₂, hft₂⟩⟩ := (adj_iff_of_top_hFactor_witness hF).mp hadj
  have hswap_a : Equiv.swap (fa ta) v (fa ta) = v := Equiv.swap_apply_left _ _
  have hvb : v ≠ fb tb := fun h ↦ by
    subst h
    rw [hswap_a] at hft₁
    rw [Equiv.swap_apply_right] at hft₂
    exact hnotR (((adj_iff_of_top_hFactor_witness hF).mpr
      ⟨hab, f, hfS, ⟨t₂, hft₂⟩, ⟨t₁, hft₁⟩⟩).reachable)
  have hswap_b : Equiv.swap (fa ta) v (fb tb) = fb tb :=
    Equiv.swap_apply_of_ne_of_ne hab.symm hvb.symm
  rw [hswap_a] at hft₁ hne'
  rw [hswap_b] at hft₂ hne'
  have hfb_eq : f = fb := by
    by_contra hne; exact Set.disjoint_left.mp (hpair hfS hfbS hne) ⟨t₂, hft₂⟩ ⟨tb, rfl⟩
  subst hfb_eq
  refine Finset.mem_image.mpr ⟨t₁, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩, hft₁⟩
  subst h
  exact hne' hft₁.symm

private lemma swap_adj_of_mem_erase_image {r : ℕ}
    {F : SimpleGraph V} {S : Finset ((⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V))}
    (hpair : (S : Set ((⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V))).Pairwise
      (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)))
    (hcov : ∀ x : V, ∃ f ∈ S, x ∈ Set.range f)
    (hF : F = ⨆ f ∈ S, (⊤ : SimpleGraph (Fin r)).map f.toEmbedding)
    {fa fb : (⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V)}
    (hfaS : fa ∈ S) (hfbS : fb ∈ S) (hfafb : fa ≠ fb)
    {ta tb : Fin r} (hab : fa ta ≠ fb tb) {v : V}
    (hv : v ∈ (Finset.univ.erase tb).image fb) :
    ¬ F.Reachable (fa ta) v ∧
      F.Adj (Equiv.swap (fa ta) v (fa ta)) (Equiv.swap (fa ta) v (fb tb)) := by
  obtain ⟨tw, htw, rfl⟩ := Finset.mem_image.mp hv
  have hwb : fb tw ≠ fb tb := fb.injective.ne (Finset.mem_erase.mp htw).1
  have hswap_a : Equiv.swap (fa ta) (fb tw) (fa ta) = fb tw := Equiv.swap_apply_left _ _
  have hswap_b : Equiv.swap (fa ta) (fb tw) (fb tb) = fb tb :=
    Equiv.swap_apply_of_ne_of_ne hab.symm hwb.symm
  refine ⟨?_, ?_⟩
  · rw [reachable_iff_of_top_hFactor_witness hpair hcov hF]
    rintro ⟨f, hf, hua, hwf⟩
    have hffa : f = fa := by
      by_contra hne; exact Set.disjoint_left.mp (hpair hf hfaS hne) hua ⟨ta, rfl⟩
    subst hffa
    exact Set.disjoint_left.mp (hpair hfaS hfbS hfafb) hwf ⟨tw, rfl⟩
  · rw [hswap_a, hswap_b, adj_iff_of_top_hFactor_witness hF]
    exact ⟨hwb, fb, hfbS, ⟨tw, rfl⟩, ⟨tb, rfl⟩⟩

end SwapEdgeHelpers

section DoubleCounting

variable {V E : Type*} [Fintype V] [DecidableEq V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem card_ordered_pairs_removing_edge {n r : ℕ}
    {F : SimpleGraph V} {S : Finset ((⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V))}
    (hpair : (S : Set ((⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V))).Pairwise
      (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)))
    (hcov : ∀ x : V, ∃ f ∈ S, x ∈ Set.range f)
    (hF : F = ⨆ f ∈ S, (⊤ : SimpleGraph (Fin r)).map f.toEmbedding)
    (hScard : S.card = n) [Fintype F.edgeSet]
    {e : Sym2 V} (he : e ∈ F.edgeFinset) :
    ((distinctCompPairs F).filter fun uv ↦ e ∈ removedSwapEdges F uv.1 uv.2).card =
      4 * r * (n - 1) := by
  classical
  induction e using Sym2.ind with | _ a b
  rw [mem_edgeFinset, mem_edgeSet, adj_iff_of_top_hFactor_witness hF] at he
  obtain ⟨hab, f₀, hf₀S, ⟨ta, rfl⟩, ⟨tb, rfl⟩⟩ := he
  let comp : V → ((⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V)) :=
    fun x ↦ Classical.choose (hcov x)
  have hcomp_mem : ∀ x : V, comp x ∈ S ∧ x ∈ Set.range (comp x) :=
    fun x ↦ Classical.choose_spec (hcov x)
  have hcomp_eq : ∀ x (f : (⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V)),
      f ∈ S → x ∈ Set.range f → f = comp x := by
    intro x f hf hx
    by_contra hne
    exact Set.disjoint_left.mp (hpair hf (hcomp_mem x).1 hne) hx (hcomp_mem x).2
  let outer : Finset V := Finset.univ.filter fun w ↦ comp w ≠ f₀
  have houter_card : outer.card = (n - 1) * r := by
    have hset : outer = Finset.univ \ Finset.univ.image f₀ := by
      ext w
      simp only [outer, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · intro hw ⟨t, hft⟩
        subst hft
        exact hw (hcomp_eq (f₀ t) f₀ hf₀S ⟨t, rfl⟩).symm
      · intro hnot hc
        obtain ⟨t, ht⟩ := hc ▸ (hcomp_mem w).2
        exact hnot ⟨t, ht⟩
    have hcard_img : (Finset.univ.image f₀).card = r := by
      rw [Finset.card_image_of_injective _ (show Function.Injective f₀ from f₀.injective),
        Finset.card_fin]
    have hVcard : Fintype.card V = n * r := by
      have hmul := card_mul_card_eq_of_hFactor_witness hpair hcov
      simpa [hScard] using hmul.symm
    rw [hset, Finset.card_sdiff, Finset.inter_univ, hcard_img, Finset.card_univ, hVcard,
      ← Nat.sub_one_mul]
  let P₁ : Finset (V × V) := ({f₀ ta, f₀ tb} : Finset V) ×ˢ outer
  let P₂ : Finset (V × V) := outer ×ˢ ({f₀ ta, f₀ tb} : Finset V)
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ hu hv
    dsimp only [P₁, P₂] at hu hv
    rw [Finset.mem_product] at hu hv
    have hu_comp : comp u = f₀ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu.1 with rfl | rfl
      · exact (hcomp_eq _ _ hf₀S ⟨ta, rfl⟩).symm
      · exact (hcomp_eq _ _ hf₀S ⟨tb, rfl⟩).symm
    exact (Finset.mem_filter.mp hv.1).2 hu_comp
  have hfilt : (distinctCompPairs F).filter
      (fun uv ↦ s(f₀ ta, f₀ tb) ∈ removedSwapEdges F uv.1 uv.2) = P₁ ∪ P₂ := by
    ext ⟨u, v⟩
    dsimp only [P₁, P₂]
    rw [Finset.mem_filter, mem_distinctCompPairs_iff, Finset.mem_union, Finset.mem_product,
      Finset.mem_product]
    simp only [mem_removedSwapEdges_iff, mem_edgeSet, adj_iff_of_top_hFactor_witness hF,
      reachable_iff_of_top_hFactor_witness hpair hcov hF, not_exists, not_and,
      Finset.mem_insert, Finset.mem_singleton, outer, Finset.mem_filter, Finset.mem_univ, true_and,
      Sym2.mem_iff]
    constructor
    · rintro ⟨hnotR, _, hu | hv⟩
      · left
        refine ⟨hu, fun hc ↦ ?_⟩
        have hu_mem : u ∈ Set.range f₀ := by rcases hu with rfl | rfl <;> exact ⟨_, rfl⟩
        exact hnotR f₀ hf₀S hu_mem (hc ▸ (hcomp_mem v).2)
      · right
        refine ⟨fun hc ↦ ?_, hv⟩
        have hv_mem : v ∈ Set.range f₀ := by rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩
        exact hnotR f₀ hf₀S (hc ▸ (hcomp_mem u).2) hv_mem
    · rintro (⟨hu, hcomp_v⟩ | ⟨hcomp_u, hv⟩)
      · refine ⟨fun f hf hu_f hv_f ↦ ?_, ⟨hab, f₀, hf₀S, ⟨ta, rfl⟩, ⟨tb, rfl⟩⟩, Or.inl hu⟩
        have hu_f₀ : u ∈ Set.range f₀ := by rcases hu with rfl | rfl <;> exact ⟨_, rfl⟩
        have hfeq : f = f₀ := by
          by_contra hne; exact Set.disjoint_left.mp (hpair hf hf₀S hne) hu_f hu_f₀
        exact hcomp_v ((hcomp_eq v f hf hv_f).symm.trans hfeq)
      · refine ⟨fun f hf hu_f hv_f ↦ ?_, ⟨hab, f₀, hf₀S, ⟨ta, rfl⟩, ⟨tb, rfl⟩⟩, Or.inr hv⟩
        have hv_f₀ : v ∈ Set.range f₀ := by rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩
        have hfeq : f = f₀ := by
          by_contra hne; exact Set.disjoint_left.mp (hpair hf hf₀S hne) hv_f hv_f₀
        exact hcomp_u ((hcomp_eq u f hf hu_f).symm.trans hfeq)
  rw [hfilt, Finset.card_union_of_disjoint hdisj]
  dsimp only [P₁, P₂]
  rw [Finset.card_product, Finset.card_product, Finset.card_pair hab, houter_card]
  ring

private theorem card_ordered_pairs_adding_edge {r : ℕ}
    {F : SimpleGraph V} {S : Finset ((⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V))}
    (hpair : (S : Set ((⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V))).Pairwise
      (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)))
    (hcov : ∀ x : V, ∃ f ∈ S, x ∈ Set.range f)
    (hF : F = ⨆ f ∈ S, (⊤ : SimpleGraph (Fin r)).map f.toEmbedding)
    [Fintype F.edgeSet] [Fintype (⊤ : SimpleGraph V).edgeSet]
    {e : Sym2 V} (he_top : e ∈ (⊤ : SimpleGraph V).edgeFinset) (heF : e ∉ F.edgeFinset) :
    ((distinctCompPairs F).filter fun uv ↦ e ∈ addedSwapEdges F uv.1 uv.2).card =
      4 * (r - 1) := by
  classical
  induction e using Sym2.ind with | _ a b
  have hab : a ≠ b := by
    rw [mem_edgeFinset, mem_edgeSet, top_adj] at he_top
    exact he_top
  obtain ⟨fa, hfaS, ta, rfl⟩ := hcov a
  obtain ⟨fb, hfbS, tb, rfl⟩ := hcov b
  have hfafb : fa ≠ fb := fun heq ↦ by
    subst heq
    exact heF (mem_edgeFinset.mpr ((adj_iff_of_top_hFactor_witness hF).mpr
      ⟨hab, fa, hfaS, ⟨ta, rfl⟩, ⟨tb, rfl⟩⟩))
  let Ra : Finset V := (Finset.univ.erase ta).image fa
  let Rb : Finset V := (Finset.univ.erase tb).image fb
  have hmem_fa : ∀ t, fa t ∉ Rb := fun t h ↦ by
    obtain ⟨t₂, -, ht₂⟩ := Finset.mem_image.mp h
    exact Set.disjoint_left.mp (hpair hfaS hfbS hfafb) ⟨t, rfl⟩ ⟨t₂, ht₂⟩
  have hmem_fb : ∀ t, fb t ∉ Ra := fun t h ↦ by
    obtain ⟨t₁, -, ht₁⟩ := Finset.mem_image.mp h
    exact Set.disjoint_left.mp (hpair hfaS hfbS hfafb) ⟨t₁, ht₁⟩ ⟨t, rfl⟩
  let P₁ : Finset (V × V) := ({fa ta} : Finset V) ×ˢ Rb
  let P₂ : Finset (V × V) := Rb ×ˢ ({fa ta} : Finset V)
  let P₃ : Finset (V × V) := ({fb tb} : Finset V) ×ˢ Ra
  let P₄ : Finset (V × V) := Ra ×ˢ ({fb tb} : Finset V)
  have hfilt : (distinctCompPairs F).filter
      (fun uv ↦ s(fa ta, fb tb) ∈ addedSwapEdges F uv.1 uv.2) =
      ((P₁ ∪ P₂) ∪ (P₃ ∪ P₄)) := by
    ext ⟨u, v⟩
    dsimp only [P₁, P₂, P₃, P₄]
    rw [Finset.mem_filter, mem_distinctCompPairs_iff, mem_addedSwapEdges_iff, mem_edgeSet,
      swapFactor_adj]
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Sym2.mem_iff]
    constructor
    · rintro ⟨hnotR, hadj, (rfl | rfl) | (rfl | rfl)⟩
      · exact Or.inl (Or.inl ⟨rfl, mem_erase_image_of_swap_adj hpair hF hfbS hab hnotR hadj⟩)
      · exact Or.inr (Or.inl ⟨rfl,
          mem_erase_image_of_swap_adj hpair hF hfaS hab.symm hnotR hadj.symm⟩)
      · rw [Equiv.swap_comm] at hadj
        exact Or.inl (Or.inr
          ⟨mem_erase_image_of_swap_adj hpair hF hfbS hab (fun h ↦ hnotR h.symm) hadj, rfl⟩)
      · rw [Equiv.swap_comm] at hadj
        exact Or.inr (Or.inr
          ⟨mem_erase_image_of_swap_adj hpair hF hfaS hab.symm (fun h ↦ hnotR h.symm) hadj.symm,
            rfl⟩)
    · rintro ((⟨rfl, hv⟩ | ⟨hu, rfl⟩) | (⟨rfl, hv⟩ | ⟨hu, rfl⟩))
      · obtain ⟨hnotR, hadj⟩ :=
          swap_adj_of_mem_erase_image hpair hcov hF hfaS hfbS hfafb hab hv
        exact ⟨hnotR, hadj, Or.inl (Or.inl rfl)⟩
      · obtain ⟨hnotR, hadj⟩ :=
          swap_adj_of_mem_erase_image hpair hcov hF hfaS hfbS hfafb hab hu
        rw [Equiv.swap_comm]
        exact ⟨fun h ↦ hnotR h.symm, hadj, Or.inr (Or.inl rfl)⟩
      · obtain ⟨hnotR, hadj⟩ :=
          swap_adj_of_mem_erase_image hpair hcov hF hfbS hfaS hfafb.symm hab.symm hv
        exact ⟨hnotR, hadj.symm, Or.inl (Or.inr rfl)⟩
      · obtain ⟨hnotR, hadj⟩ :=
          swap_adj_of_mem_erase_image hpair hcov hF hfbS hfaS hfafb.symm hab.symm hu
        rw [Equiv.swap_comm]
        exact ⟨fun h ↦ hnotR h.symm, hadj.symm, Or.inr (Or.inr rfl)⟩
  have hdisj12 : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ hu hv
    dsimp only [P₁, P₂] at hu hv
    rw [Finset.mem_product, Finset.mem_singleton] at hu hv
    exact hmem_fa ta (hu.1 ▸ hv.1)
  have hdisj34 : Disjoint P₃ P₄ := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ hu hv
    dsimp only [P₃, P₄] at hu hv
    rw [Finset.mem_product, Finset.mem_singleton] at hu hv
    exact hmem_fb tb (hu.1 ▸ hv.1)
  have hnot_Ra : fa ta ∉ Ra := by
    dsimp only [Ra]
    intro h
    obtain ⟨t, ht, hft⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp ht).1 (fa.injective hft)
  have hdisj12_34 : Disjoint (P₁ ∪ P₂) (P₃ ∪ P₄) := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h12 h34
    dsimp only [P₁, P₂] at h12; dsimp only [P₃, P₄] at h34
    rw [Finset.mem_union] at h12 h34
    rcases h12 with h1 | h2 <;> rcases h34 with h3 | h4
    · rw [Finset.mem_product, Finset.mem_singleton] at h1 h3
      exact hab (h1.1.symm.trans h3.1)
    · rw [Finset.mem_product, Finset.mem_singleton] at h1 h4
      exact hnot_Ra (h1.1 ▸ h4.1)
    · rw [Finset.mem_product, Finset.mem_singleton] at h2 h3
      exact hnot_Ra (h2.2 ▸ h3.2)
    · rw [Finset.mem_product, Finset.mem_singleton] at h2 h4
      exact hab (h2.2.symm.trans h4.2)
  have hRa_card : Ra.card = r - 1 := by
    dsimp only [Ra]
    rw [Finset.card_image_of_injective _ (show Function.Injective fa from fa.injective),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hRb_card : Rb.card = r - 1 := by
    dsimp only [Rb]
    rw [Finset.card_image_of_injective _ (show Function.Injective fb from fb.injective),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  rw [hfilt, Finset.card_union_of_disjoint hdisj12_34, Finset.card_union_of_disjoint hdisj12,
    Finset.card_union_of_disjoint hdisj34]
  dsimp only [P₁, P₂, P₃, P₄]
  simp only [Finset.card_product, Finset.card_singleton, hRa_card, hRb_card]
  ring

/-- Double-counting sum of removed swap edge inner products over all distinct-component ordered
pairs `(u, v)` of a $K_r$-factor `F` on `n * r` vertices:
each edge of `F` is removed `4 * r * (n - 1)` times. -/
theorem sum_swap_removed_edgeWeight_eq {n r : ℕ} (c : TopEdgeLabeling V E)
    {F : SimpleGraph V} (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)))
    (hV : Fintype.card V = n * r) (v' : E) :
    ∑ uv ∈ distinctCompPairs F,
        ∑ e ∈ removedSwapEdges F uv.1 uv.2, ⟪edgeColorOrZero c e, v'⟫_ℝ =
      (4 * r * (n - 1) : ℕ) * ⟪factorSumVec c F, v'⟫_ℝ := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by simpa using hV)
    have hP : distinctCompPairs F = ∅ := Finset.eq_empty_of_isEmpty _
    simp [hP]
  · obtain ⟨S, hpair, hcov', hFeq⟩ := hF.exists_finset_copies
    have hcov : ∀ x : V, ∃ f ∈ S, x ∈ Set.range f := fun x ↦ (hcov' x).exists
    have hScard : S.card = n := by
      have hmul := card_mul_card_eq_of_hFactor_witness hpair hcov
      rw [Fintype.card_fin, hV] at hmul
      exact Nat.eq_of_mul_eq_mul_right hr_pos hmul
    have hswap_sum :
        ∑ uv ∈ distinctCompPairs F,
            ∑ e ∈ removedSwapEdges F uv.1 uv.2, ⟪edgeColorOrZero c e, v'⟫_ℝ =
          ∑ e ∈ F.edgeFinset,
            ∑ _uv ∈ (distinctCompPairs F).filter (fun uv ↦ e ∈ removedSwapEdges F uv.1 uv.2),
              ⟪edgeColorOrZero c e, v'⟫_ℝ := by
      have h1 : ∀ uv ∈ distinctCompPairs F,
          ∑ e ∈ removedSwapEdges F uv.1 uv.2, ⟪edgeColorOrZero c e, v'⟫_ℝ =
            ∑ e ∈ F.edgeFinset,
              (if e ∈ removedSwapEdges F uv.1 uv.2 then ⟪edgeColorOrZero c e, v'⟫_ℝ else 0) := by
        intro uv _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext e
        simp only [Finset.mem_filter, mem_edgeFinset, mem_removedSwapEdges_iff]
        tauto
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
    have hinner_eq : ∀ e ∈ F.edgeFinset,
        ∑ _uv ∈ (distinctCompPairs F).filter (fun uv ↦ e ∈ removedSwapEdges F uv.1 uv.2),
          ⟪edgeColorOrZero c e, v'⟫_ℝ =
        (4 * r * (n - 1) : ℕ) * ⟪edgeColorOrZero c e, v'⟫_ℝ := fun e he ↦ by
      rw [Finset.sum_const, card_ordered_pairs_removing_edge hpair hcov hFeq hScard he,
        nsmul_eq_mul]
    rw [hswap_sum, Finset.sum_congr rfl hinner_eq, ← Finset.mul_sum, sum_inner_edgeFinset,
      factorSumVec_eq_sum]

/-- Double-counting sum of added swap edge inner products over all distinct-component ordered
pairs `(u, v)` of a $K_r$-factor `F` of `⊤`:
each non-factor edge of `⊤` is added `4 * (r - 1)` times. -/
theorem sum_swap_added_edgeWeight_eq {r : ℕ} (c : TopEdgeLabeling V E)
    {F : SimpleGraph V} (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)))
    (v' : E) :
    ∑ uv ∈ distinctCompPairs F,
        ∑ e ∈ addedSwapEdges F uv.1 uv.2, ⟪edgeColorOrZero c e, v'⟫_ℝ =
      (4 * (r - 1) : ℕ) *
        (⟪factorSumVec c (⊤ : SimpleGraph V), v'⟫_ℝ - ⟪factorSumVec c F, v'⟫_ℝ) := by
  classical
  obtain ⟨S, hpair, hcov', hFeq⟩ := hF.exists_finset_copies
  have hcov : ∀ x : V, ∃ f ∈ S, x ∈ Set.range f := fun x ↦ (hcov' x).exists
  have hsub : ∀ uv ∈ distinctCompPairs F, addedSwapEdges F uv.1 uv.2 ⊆
      (⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset := by
    intro uv huv e he
    have hnotR : ¬ F.Reachable uv.1 uv.2 := mem_distinctCompPairs_iff.mp huv
    have he' := mem_addedSwapEdges_iff.mp he
    refine Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr (edgeSet_mono le_top he'.1), fun heF ↦ ?_⟩
    have he_r1 : e ∈ removedSwapEdges F uv.1 uv.2 :=
      mem_removedSwapEdges_iff.mpr ⟨mem_edgeFinset.mp heF, he'.2⟩
    exact Finset.disjoint_left.mp (disjoint_removedSwapEdges_addedSwapEdges hnotR) he_r1 he
  have hswap_sum :
      ∑ uv ∈ distinctCompPairs F,
          ∑ e ∈ addedSwapEdges F uv.1 uv.2, ⟪edgeColorOrZero c e, v'⟫_ℝ =
        ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset,
          ∑ _uv ∈ (distinctCompPairs F).filter (fun uv ↦ e ∈ addedSwapEdges F uv.1 uv.2),
            ⟪edgeColorOrZero c e, v'⟫_ℝ := by
    have h1 : ∀ uv ∈ distinctCompPairs F,
        ∑ e ∈ addedSwapEdges F uv.1 uv.2, ⟪edgeColorOrZero c e, v'⟫_ℝ =
          ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset,
            (if e ∈ addedSwapEdges F uv.1 uv.2 then ⟪edgeColorOrZero c e, v'⟫_ℝ else 0) := by
      intro uv huv
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨hsub uv huv h, h⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
  have hinner_eq : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset,
      ∑ _uv ∈ (distinctCompPairs F).filter (fun uv ↦ e ∈ addedSwapEdges F uv.1 uv.2),
        ⟪edgeColorOrZero c e, v'⟫_ℝ =
      (4 * (r - 1) : ℕ) * ⟪edgeColorOrZero c e, v'⟫_ℝ := fun e he ↦ by
    obtain ⟨he_top, heF⟩ := Finset.mem_sdiff.mp he
    rw [Finset.sum_const, card_ordered_pairs_adding_edge hpair hcov hFeq he_top heF, nsmul_eq_mul]
  have hF_sub : F.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (edgeSet_mono le_top (mem_edgeFinset.mp he))
  have hsplit : ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset, ⟪edgeColorOrZero c e, v'⟫_ℝ =
      ⟪factorSumVec c (⊤ : SimpleGraph V), v'⟫_ℝ - ⟪factorSumVec c F, v'⟫_ℝ := by
    have hs := Finset.sum_sdiff (f := fun e ↦ ⟪edgeColorOrZero c e, v'⟫_ℝ) hF_sub
    rw [sum_inner_edgeFinset c F.edgeFinset,
      sum_inner_edgeFinset c (⊤ : SimpleGraph V).edgeFinset,
      ← factorSumVec_eq_sum c F, ← factorSumVec_eq_sum c (⊤ : SimpleGraph V)] at hs
    linarith
  rw [hswap_sum, Finset.sum_congr rfl hinner_eq, ← Finset.mul_sum, hsplit]

/-- Linear double-counting inequality: if `1 ≤ n`, `1 ≤ r`, `F` is a $K_r$-factor on `n * r`
vertices, and every distinct-component pair `(u, v)` satisfies
`∑_{e ∈ E₁} ⟪c(e), v'⟫ ≤ ∑_{e ∈ E₂} ⟪c(e), v'⟫`, then
`((r : ℝ) * (n - 1) + (r - 1)) * ⟪w, v'⟫ ≤ (r - 1) * ⟪w_⊤, v'⟫`. -/
theorem edge_incidence_double_count_linear_ineq {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (c : TopEdgeLabeling V E)
    {F : SimpleGraph V} (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)))
    (hV : Fintype.card V = n * r) (v' : E)
    (hnotswap : ∀ u v : V, ¬ F.Reachable u v →
      ∑ e ∈ removedSwapEdges F u v, ⟪edgeColorOrZero c e, v'⟫_ℝ ≤
        ∑ e ∈ addedSwapEdges F u v, ⟪edgeColorOrZero c e, v'⟫_ℝ) :
    ((r : ℝ) * ((n : ℝ) - 1) + ((r : ℝ) - 1)) * ⟪factorSumVec c F, v'⟫_ℝ ≤
      ((r : ℝ) - 1) * ⟪factorSumVec c (⊤ : SimpleGraph V), v'⟫_ℝ := by
  have hsum_le :
      ∑ uv ∈ distinctCompPairs F,
          ∑ e ∈ removedSwapEdges F uv.1 uv.2, ⟪edgeColorOrZero c e, v'⟫_ℝ ≤
        ∑ uv ∈ distinctCompPairs F,
          ∑ e ∈ addedSwapEdges F uv.1 uv.2, ⟪edgeColorOrZero c e, v'⟫_ℝ :=
    Finset.sum_le_sum fun uv huv ↦ hnotswap uv.1 uv.2 (mem_distinctCompPairs_iff.mp huv)
  rw [sum_swap_removed_edgeWeight_eq c hF hV v', sum_swap_added_edgeWeight_eq c hF v'] at hsum_le
  have hcast1 : ((4 * r * (n - 1) : ℕ) : ℝ) = 4 * (r : ℝ) * ((n : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn, Nat.cast_one]
  have hcast2 : ((4 * (r - 1) : ℕ) : ℝ) = 4 * ((r : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hr, Nat.cast_one]
  rw [hcast1, hcast2] at hsum_le
  linarith

/-- Averaging / double-counting inequality: if `1 ≤ n`, `2 ≤ r`, `F` is a $K_r$-factor on
`n * r` vertices, `‖factorSumVec c ⊤‖ ≤ α`, and every distinct-component pair `(u, v)` satisfies
`∑_{e ∈ E₁} ⟪c(e), v'⟫ ≤ ∑_{e ∈ E₂} ⟪c(e), v'⟫`, then `⟪factorSumVec c F, v'⟫ ≤ (α / n) * ‖v'‖`. -/
theorem edge_incidence_double_count_ineq {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r)
    (c : TopEdgeLabeling V E) {α : ℝ}
    (hK : ‖factorSumVec c (⊤ : SimpleGraph V)‖ ≤ α)
    {F : SimpleGraph V} (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)))
    (hV : Fintype.card V = n * r) (v' : E)
    (hnotswap : ∀ u v : V, ¬ F.Reachable u v →
      ∑ e ∈ removedSwapEdges F u v, ⟪edgeColorOrZero c e, v'⟫_ℝ ≤
        ∑ e ∈ addedSwapEdges F u v, ⟪edgeColorOrZero c e, v'⟫_ℝ) :
    ⟪factorSumVec c F, v'⟫_ℝ ≤ (α / (n : ℝ)) * ‖v'‖ := by
  have hr1 : 1 ≤ r := by omega
  have hlin := edge_incidence_double_count_linear_ineq hn hr1 c hF hV v' hnotswap
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < (r : ℝ) * (n : ℝ) - 1 := by nlinarith
  have hn_pos : (0 : ℝ) < n := by linarith
  have hdiv : ⟪factorSumVec c F, v'⟫_ℝ ≤
      (((r : ℝ) - 1) / ((r : ℝ) * (n : ℝ) - 1)) *
        ⟪factorSumVec c (⊤ : SimpleGraph V), v'⟫_ℝ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith
  have hcs : ⟪factorSumVec c (⊤ : SimpleGraph V), v'⟫_ℝ ≤ α * ‖v'‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg v'))
  have hcoef_nn : 0 ≤ ((r : ℝ) - 1) / ((r : ℝ) * (n : ℝ) - 1) :=
    div_nonneg (by linarith) hden_pos.le
  have hcoef_le : ((r : ℝ) - 1) / ((r : ℝ) * (n : ℝ) - 1) ≤ 1 / (n : ℝ) := by
    rw [div_le_div_iff₀ hden_pos hn_pos]
    linarith
  have hrhs_nn : 0 ≤ α * ‖v'‖ := mul_nonneg ((norm_nonneg _).trans hK) (norm_nonneg v')
  calc
    ⟪factorSumVec c F, v'⟫_ℝ
        ≤ (((r : ℝ) - 1) / ((r : ℝ) * (n : ℝ) - 1)) *
            ⟪factorSumVec c (⊤ : SimpleGraph V), v'⟫_ℝ := hdiv
    _ ≤ (((r : ℝ) - 1) / ((r : ℝ) * (n : ℝ) - 1)) * (α * ‖v'‖) :=
        mul_le_mul_of_nonneg_left hcs hcoef_nn
    _ ≤ (1 / (n : ℝ)) * (α * ‖v'‖) := mul_le_mul_of_nonneg_right hcoef_le hrhs_nn
    _ = (α / (n : ℝ)) * ‖v'‖ := by ring

/-- Swap-vector form of `edge_incidence_double_count_ineq`: if every distinct-component pair
`(u, v)` satisfies `⟪swapVec s (swapDiffOfVertices col F u v), v'⟫_ℝ ≤ 0`, then
`⟪factorSumVec c F, v'⟫_ℝ ≤ (α / n) * ‖v'‖`. -/
theorem edge_incidence_double_count_ineq_of_swapVec {k n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r)
    (c : TopEdgeLabeling V E) (col : Sym2 V → Fin k) (s : Fin k → E)
    (hcol : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, edgeColorOrZero c e = s (col e))
    {α : ℝ} (hK : ‖factorSumVec c (⊤ : SimpleGraph V)‖ ≤ α)
    {F : SimpleGraph V} (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)))
    (hV : Fintype.card V = n * r) (v' : E)
    (hnotswap : ∀ u v : V, ¬ F.Reachable u v →
      ⟪swapVec s (swapDiffOfVertices col F u v), v'⟫_ℝ ≤ 0) :
    ⟪factorSumVec c F, v'⟫_ℝ ≤ (α / (n : ℝ)) * ‖v'‖ := by
  refine edge_incidence_double_count_ineq hn hr c hK hF hV v' fun u v huv ↦ ?_
  have h := hnotswap u v huv
  rw [swapVec_swapDiffOfVertices c col s hcol F u v, inner_sub_left,
    ← sum_inner_edgeFinset, ← sum_inner_edgeFinset] at h
  linarith

end DoubleCounting

end Papers.arxiv_2601_18789
