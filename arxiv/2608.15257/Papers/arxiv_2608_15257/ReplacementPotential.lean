module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Wu, Yong Lu, "A Proof of the
   Chen--Raspaud Conjecture", arXiv:2608.15257, https://arxiv.org/abs/2608.15257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_15257/README.md.
-/

public import Papers.arxiv_2608_15257.CoreBookkeeping

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Star, Triangle, and Triangle--Star Replacement Bounds

This module proves the link-counting and cyclomatic bounds for star and triangle--star link graphs
and deduces the odd-girth preservation, maximum-average-degree bound, `(2k + 1 : k)`-colorability,
and old-vertex compatible coloring consequences for Choi's star replacement,
Choi's triangular replacement, and the triangle--star extension from Sections 2 and 4 of Qi Wu
and Yong Lu,
*A Proof of the Chen--Raspaud Conjecture* (`arXiv:2608.15257`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `star_link_card_le`, `triangle_star_link_bound`: link-graph cyclomatic potential bounds.
- `replacementGraph_maxAverageDegree_lt_of_star`, `choi_star_replacement`: Choi's star replacement.
- `replacementGraph_maxAverageDegree_lt_of_triangle_star`, `triangle_star_replacement`:
  triangle--star extension.
- `choi_triangular_replacement`: Choi's triangular replacement.
- `nonempty_hom_kneserGraph_induce_compl_removedVerts_of_star`,
  `nonempty_hom_kneserGraph_induce_compl_removedVerts_of_triangle_star`: old-vertex compatible
  colorings extracted from star and triangle--star replacements.

## Source correspondence

Corresponds to `A_Proof_of_the_Chen__Raspaud_Conjecture.tex`:
- Section 2 (, , ,
  lines 257--365): star, triangle, and triangle--star replacement theorems.
- Section 4 (, lines 718--742): old-vertex compatible colorings.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15257

open SimpleGraph

/-! ### 4. Star, Triangle, and Triangle--Star Replacements -/

section StarAndTriangleStar

private lemma linkDeg_sum_nonneg {d : ℕ} {Λ : SimpleGraph (Fin d)}
    (E : Finset (LinkIdx Λ)) (t : Fin d → ℕ) :
    0 ≤ ∑ i ∈ linkEnds E, ((linkDeg E i : ℤ) - 1) * (t i : ℤ) :=
  Finset.sum_nonneg fun i hi ↦ by
    have hd := one_le_linkDeg_of_mem_linkEnds hi
    exact mul_nonneg (by omega) (Nat.cast_nonneg _)

private lemma two_le_linkDeg_of_mem_pair {d : ℕ} {Λ : SimpleGraph (Fin d)}
    {E : Finset (LinkIdx Λ)} {ℓ₁ ℓ₂ : LinkIdx Λ} {i : Fin d}
    (h1 : ℓ₁ ∈ E) (h2 : ℓ₂ ∈ E) (hne : ℓ₁ ≠ ℓ₂)
    (hi1 : i = ℓ₁.1.1 ∨ i = ℓ₁.1.2) (hi2 : i = ℓ₂.1.1 ∨ i = ℓ₂.1.2) :
    2 ≤ linkDeg E i := by
  rw [linkDeg_def, ← Finset.card_pair hne]
  refine Finset.card_le_card fun ℓ hℓ ↦ ?_
  rw [Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with rfl | rfl
  · exact Finset.mem_filter.mpr ⟨h1, hi1⟩
  · exact Finset.mem_filter.mpr ⟨h2, hi2⟩

private lemma star_subset_card_le {d : ℕ} {Λ : SimpleGraph (Fin d)}
    {E : Finset (LinkIdx Λ)} (hE : E.Nonempty) {c : Fin d}
    (hstar : ∀ ℓ ∈ E, ℓ.1.1 = c ∨ ℓ.1.2 = c) :
    E.card + 1 ≤ (linkEnds E).card := by
  let otherEnd : LinkIdx Λ → Fin d := fun ℓ ↦ if ℓ.1.1 = c then ℓ.1.2 else ℓ.1.1
  have hother_ne : ∀ ℓ ∈ E, otherEnd ℓ ≠ c := fun ℓ hℓ ↦ by
    have hlt := ℓ.2.1; dsimp [otherEnd]
    split_ifs with h1
    · exact h1 ▸ hlt.ne'
    · rcases hstar ℓ hℓ with h1' | h2
      · exact absurd h1' h1
      · exact fun h ↦ hlt.ne (h.trans h2.symm)
  have hother_mem : ∀ ℓ ∈ E, otherEnd ℓ ∈ (linkEnds E).erase c := fun ℓ hℓ ↦
    Finset.mem_erase.mpr ⟨hother_ne ℓ hℓ, mem_linkEnds.mpr
      ⟨ℓ, hℓ, by dsimp [otherEnd]; split_ifs <;> simp⟩⟩
  have hother_inj : (E : Set (LinkIdx Λ)).InjOn otherEnd := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    have hlt1 := ℓ₁.2.1; have hlt2 := ℓ₂.2.1
    apply Subtype.ext; dsimp [otherEnd] at heq
    rcases hstar ℓ₁ hℓ₁ with h1a | h1b <;> rcases hstar ℓ₂ hℓ₂ with h2a | h2b
    · simp only [h1a, h2a, ↓reduceIte] at heq; exact Prod.ext (h1a.trans h2a.symm) heq
    · have h2a_ne : ℓ₂.1.1 ≠ c := h2b ▸ hlt2.ne
      simp only [h1a, h2a_ne, ↓reduceIte] at heq
      exfalso; have h1_lt : c < ℓ₁.1.2 := h1a ▸ hlt1
      have h2_lt : ℓ₁.1.2 < c := heq ▸ (h2b ▸ hlt2)
      exact lt_asymm h1_lt h2_lt
    · have h1a_ne : ℓ₁.1.1 ≠ c := h1b ▸ hlt1.ne
      simp only [h1a_ne, h2a, ↓reduceIte] at heq
      exfalso; have h1_lt : ℓ₁.1.1 < c := h1b ▸ hlt1
      have h2_lt : c < ℓ₁.1.1 := heq ▸ (h2a ▸ hlt2)
      exact lt_asymm h1_lt h2_lt
    · have h1a_ne : ℓ₁.1.1 ≠ c := h1b ▸ hlt1.ne
      have h2a_ne : ℓ₂.1.1 ≠ c := h2b ▸ hlt2.ne
      simp only [h1a_ne, h2a_ne, ↓reduceIte] at heq
      exact Prod.ext heq (h1b.trans h2b.symm)
  obtain ⟨ℓ₀, hℓ₀⟩ := hE
  have hc_mem : c ∈ linkEnds E := mem_linkEnds.mpr
    ⟨ℓ₀, hℓ₀, (hstar ℓ₀ hℓ₀).elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)⟩
  have hcard_le := Finset.card_le_card_of_injOn otherEnd hother_mem hother_inj
  rw [Finset.card_erase_of_mem hc_mem] at hcard_le
  have hc_pos : 1 ≤ (linkEnds E).card := Finset.card_pos.mpr ⟨c, hc_mem⟩
  omega

/-- **Star link-counting inequality**: in any star link graph `Λ` with center `c`, every nonempty
subset `E_surv` of links satisfies `E_surv.card + 1 ≤ (linkEnds E_surv).card`. -/
theorem star_link_card_le {d : ℕ} {Λ : SimpleGraph (Fin d)}
    (hstar : ∃ c : Fin d, ∀ u w, Λ.Adj u w → u = c ∨ w = c)
    {E_surv : Finset (LinkIdx Λ)} (hE : E_surv.Nonempty) :
    E_surv.card + 1 ≤ (linkEnds E_surv).card := by
  obtain ⟨c, hc⟩ := hstar
  exact star_subset_card_le hE fun ℓ _ ↦ hc ℓ.1.1 ℓ.1.2 ℓ.2.2

/-- **Triangle--star link-graph inequality**: for pairwise distinct `i₁, i₂, i₃` with all edges of
`Λ` incident to `i₁` or equal to `s(i₂, i₃)` and `2 * k + 1 < t i₁ + t i₂ + t i₃`, the
link-potential difference is nonnegative for every nonempty `E_surv`. -/
theorem triangle_star_link_bound {d : ℕ} {Λ : SimpleGraph (Fin d)}
    {i₁ i₂ i₃ : Fin d} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hΛ : ∀ u w, Λ.Adj u w → u = i₁ ∨ w = i₁ ∨ s(u, w) = s(i₂, i₃))
    {k : ℕ} {t : Fin d → ℕ} (ht_sum : 2 * k + 1 < t i₁ + t i₂ + t i₃)
    {E_surv : Finset (LinkIdx Λ)} (hE : E_surv.Nonempty) :
    0 ≤ ∑ i ∈ linkEnds E_surv, ((linkDeg E_surv i : ℤ) - 1) * (t i : ℤ) -
      (2 * (k : ℤ) + 1) * ((E_surv.card : ℤ) - ((linkEnds E_surv).card : ℤ) + 1) := by
  have hk0 : (0 : ℤ) ≤ 2 * (k : ℤ) + 1 := by positivity
  by_cases hbase : ∃ ℓ₂₃ ∈ E_surv, s(ℓ₂₃.1.1, ℓ₂₃.1.2) = s(i₂, i₃)
  · obtain ⟨ℓ₂₃, hℓ₂₃_mem, hℓ₂₃_eq⟩ := hbase
    let E' := E_surv.erase ℓ₂₃
    have hE_card : E_surv.card = E'.card + 1 := (Finset.card_erase_add_one hℓ₂₃_mem).symm
    have hE'_star : ∀ ℓ ∈ E', ℓ.1.1 = i₁ ∨ ℓ.1.2 = i₁ := fun ℓ hℓ ↦ by
      rcases hΛ ℓ.1.1 ℓ.1.2 ℓ.2.2 with h | h | hpair
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have heq_sym : s(ℓ.1.1, ℓ.1.2) = s(ℓ₂₃.1.1, ℓ₂₃.1.2) := hpair.trans hℓ₂₃_eq.symm
        rw [Sym2.eq_iff] at heq_sym
        rcases heq_sym with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact (Finset.mem_erase.mp hℓ).1 (Subtype.ext (Prod.ext ha hb))
        · have h1 := ℓ.2.1; have h2 := ℓ₂₃.2.1; rw [ha, hb] at h1; exact lt_asymm h1 h2
    have hi₂_inc : i₂ = ℓ₂₃.1.1 ∨ i₂ = ℓ₂₃.1.2 := by
      have h : i₂ ∈ s(ℓ₂₃.1.1, ℓ₂₃.1.2) := hℓ₂₃_eq ▸ Sym2.mem_mk_left i₂ i₃
      rwa [Sym2.mem_iff] at h
    have hi₃_inc : i₃ = ℓ₂₃.1.1 ∨ i₃ = ℓ₂₃.1.2 := by
      have h : i₃ ∈ s(ℓ₂₃.1.1, ℓ₂₃.1.2) := hℓ₂₃_eq ▸ Sym2.mem_mk_right i₂ i₃
      rwa [Sym2.mem_iff] at h
    have hi₂_mem : i₂ ∈ linkEnds E_surv := mem_linkEnds.mpr ⟨ℓ₂₃, hℓ₂₃_mem, hi₂_inc⟩
    have hi₃_mem : i₃ ∈ linkEnds E_surv := mem_linkEnds.mpr ⟨ℓ₂₃, hℓ₂₃_mem, hi₃_inc⟩
    rcases E'.eq_empty_or_nonempty with hE'_empty | hE'_ne
    · have hE_c : E_surv.card = 1 := by rw [hE_card, hE'_empty, Finset.card_empty]
      have hV_eq : linkEnds E_surv = {i₂, i₃} := by
        ext i; rw [mem_linkEnds, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨ℓ, hℓ, hinc⟩
          have hℓ_eq : ℓ = ℓ₂₃ := by
            by_contra hne
            exact Finset.notMem_empty ℓ (hE'_empty ▸ Finset.mem_erase.mpr ⟨hne, hℓ⟩)
          subst hℓ_eq
          have hm : i ∈ s(ℓ.1.1, ℓ.1.2) := Sym2.mem_iff.mpr hinc
          rwa [hℓ₂₃_eq, Sym2.mem_iff] at hm
        · rintro (rfl | rfl)
          · exact ⟨ℓ₂₃, hℓ₂₃_mem, hi₂_inc⟩
          · exact ⟨ℓ₂₃, hℓ₂₃_mem, hi₃_inc⟩
      have hdiff0 : (E_surv.card : ℤ) - ((linkEnds E_surv).card : ℤ) + 1 = 0 := by
        rw [hE_c, hV_eq, Finset.card_pair h23]; norm_num
      rw [hdiff0, mul_zero, sub_zero]; exact linkDeg_sum_nonneg E_surv t
    · have hstar' := star_subset_card_le hE'_ne hE'_star
      have hV'_sub : linkEnds E' ⊆ linkEnds E_surv := fun i hi ↦ by
        obtain ⟨ℓ, hℓ, hinc⟩ := mem_linkEnds.mp hi
        exact mem_linkEnds.mpr ⟨ℓ, Finset.mem_of_mem_erase hℓ, hinc⟩
      by_cases hboth : i₂ ∈ linkEnds E' ∧ i₃ ∈ linkEnds E'
      · have hV'_le : (linkEnds E').card ≤ (linkEnds E_surv).card := Finset.card_le_card hV'_sub
        have hEV_le : (E_surv.card : ℤ) - ((linkEnds E_surv).card : ℤ) + 1 ≤ 1 := by omega
        have hrhs_le : (2 * (k : ℤ) + 1) *
            ((E_surv.card : ℤ) - ((linkEnds E_surv).card : ℤ) + 1) ≤ 2 * (k : ℤ) + 1 := by
          nlinarith
        obtain ⟨ℓ₁₂, hℓ₁₂_mem, hℓ₁₂_inc⟩ := mem_linkEnds.mp hboth.1
        obtain ⟨ℓ₁₃, hℓ₁₃_mem, hℓ₁₃_inc⟩ := mem_linkEnds.mp hboth.2
        have hℓ₁₂_i₁ := (hE'_star ℓ₁₂ hℓ₁₂_mem).elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)
        have hℓ₁₃_i₁ := (hE'_star ℓ₁₃ hℓ₁₃_mem).elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)
        have hℓ₁₂_ne_ℓ₁₃ : ℓ₁₂ ≠ ℓ₁₃ := by
          intro h; subst h
          rcases hℓ₁₂_inc with h2_eq | h2_eq <;> rcases hℓ₁₃_inc with h3_eq | h3_eq
          · exact h23 (h2_eq.trans h3_eq.symm)
          · rcases hℓ₁₂_i₁ with h1_eq | h1_eq
            · exact h12 (h1_eq.trans h2_eq.symm)
            · exact h13 (h1_eq.trans h3_eq.symm)
          · rcases hℓ₁₂_i₁ with h1_eq | h1_eq
            · exact h13 (h1_eq.trans h3_eq.symm)
            · exact h12 (h1_eq.trans h2_eq.symm)
          · exact h23 (h2_eq.trans h3_eq.symm)
        have hdeg₁ := two_le_linkDeg_of_mem_pair (Finset.mem_of_mem_erase hℓ₁₂_mem)
          (Finset.mem_of_mem_erase hℓ₁₃_mem) hℓ₁₂_ne_ℓ₁₃ hℓ₁₂_i₁ hℓ₁₃_i₁
        have hdeg₂ := two_le_linkDeg_of_mem_pair (Finset.mem_of_mem_erase hℓ₁₂_mem)
          hℓ₂₃_mem (Finset.mem_erase.mp hℓ₁₂_mem).1 hℓ₁₂_inc hi₂_inc
        have hdeg₃ := two_le_linkDeg_of_mem_pair (Finset.mem_of_mem_erase hℓ₁₃_mem)
          hℓ₂₃_mem (Finset.mem_erase.mp hℓ₁₃_mem).1 hℓ₁₃_inc hi₃_inc
        have hi₁_mem : i₁ ∈ linkEnds E_surv :=
          mem_linkEnds.mpr ⟨ℓ₁₂, Finset.mem_of_mem_erase hℓ₁₂_mem, hℓ₁₂_i₁⟩
        have hT_sub : ({i₁, i₂, i₃} : Finset (Fin d)) ⊆ linkEnds E_surv := fun i hi ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> assumption
        have hsum_ge_T : ∑ i ∈ ({i₁, i₂, i₃} : Finset (Fin d)),
              ((linkDeg E_surv i : ℤ) - 1) * (t i : ℤ) ≤
            ∑ i ∈ linkEnds E_surv, ((linkDeg E_surv i : ℤ) - 1) * (t i : ℤ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun i hi _ ↦
            mul_nonneg (by have := one_le_linkDeg_of_mem_linkEnds hi; omega) (Nat.cast_nonneg _)
        have hi1_not : i₁ ∉ ({i₂, i₃} : Finset (Fin d)) := by simp [h12, h13]
        have hi2_not : i₂ ∉ ({i₃} : Finset (Fin d)) := by simp [h23]
        rw [Finset.sum_insert hi1_not, Finset.sum_insert hi2_not, Finset.sum_singleton] at hsum_ge_T
        have h1 : (t i₁ : ℤ) ≤ ((linkDeg E_surv i₁ : ℤ) - 1) * (t i₁ : ℤ) := by nlinarith
        have h2 : (t i₂ : ℤ) ≤ ((linkDeg E_surv i₂ : ℤ) - 1) * (t i₂ : ℤ) := by nlinarith
        have h3 : (t i₃ : ℤ) ≤ ((linkDeg E_surv i₃ : ℤ) - 1) * (t i₃ : ℤ) := by nlinarith
        have ht_int : 2 * (k : ℤ) + 1 ≤ (t i₁ : ℤ) + (t i₂ : ℤ) + (t i₃ : ℤ) := by omega
        linarith
      · have hex_out : ∃ x ∈ linkEnds E_surv, x ∉ linkEnds E' :=
          if h2' : i₂ ∈ linkEnds E' then ⟨i₃, hi₃_mem, fun h ↦ hboth ⟨h2', h⟩⟩
          else ⟨i₂, hi₂_mem, h2'⟩
        obtain ⟨x, hx_surv, hx_not⟩ := hex_out
        have hV_lt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hV'_sub, fun h ↦ hx_not (h ▸ hx_surv)⟩)
        have hEV_le : (E_surv.card : ℤ) - ((linkEnds E_surv).card : ℤ) + 1 ≤ 0 := by omega
        have hprod_le := mul_nonpos_of_nonneg_of_nonpos hk0 hEV_le
        have hs0 := linkDeg_sum_nonneg E_surv t; linarith
  · push Not at hbase
    have hcard := star_subset_card_le hE fun ℓ hℓ ↦
      (hΛ ℓ.1.1 ℓ.1.2 ℓ.2.2).elim Or.inl fun h ↦ h.elim Or.inr fun hp ↦
        False.elim (hbase ℓ hℓ hp)
    have hEV_le : (E_surv.card : ℤ) - ((linkEnds E_surv).card : ℤ) + 1 ≤ 0 := by omega
    have hprod_le := mul_nonpos_of_nonneg_of_nonpos hk0 hEV_le
    have hs0 := linkDeg_sum_nonneg E_surv t; linarith

private lemma replacementGraph_maxAverageDegree_lt_of_link_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hmad : G.maxAverageDegree < 2 + 1 / (k : ℝ))
    (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d))
    (hbound : ∀ E_surv : Finset (LinkIdx Λ), E_surv.Nonempty →
      0 ≤ ∑ i ∈ linkEnds E_surv, ((linkDeg E_surv i : ℤ) - 1) *
          (incidentLen hconn hmin hthree hnocyc hv (idx i) : ℤ) -
        (2 * (k : ℤ) + 1) * ((E_surv.card : ℤ) - ((linkEnds E_surv).card : ℤ) + 1)) :
    (replacementGraph hconn hmin hthree hnocyc hv idx Λ).maxAverageDegree < 2 + 1 / (k : ℝ) := by
  classical
  let R := replacementGraph hconn hmin hthree hnocyc hv idx Λ
  rw [maxAverageDegree_lt_iff_forall_subgraph_one_le_graphPotential R hk]
  intro S hS F _ hFR
  rcases exists_core_of_le_induce_replacementGraph hconn hmin hthree hnocyc hv idx k
      S.card S rfl hS F hFR with h1 | hcore
  · exact h1
  · obtain ⟨S_K, hS_K_ne, _, F_K, instF_K, hF_KR, hpot_le, hdeg2⟩ := hcore
    let E_surv := survivingLinks hconn hmin hthree hnocyc hv idx S_K
    rcases E_surv.eq_empty_or_nonempty with hE_empty | hE_ne
    · exact (one_le_graphPotential_of_survivingLinks_empty hconn hmin hthree hnocyc hv idx hk hmad
        hS_K_ne hF_KR hE_empty).trans hpot_le
    · obtain ⟨V_H, hV_H_ne, H, instH, hHG, hdiff⟩ :=
        graphPotential_core_sub_restored_eq hconn hmin hthree hnocyc hv idx Λ k hF_KR hdeg2
      have hH_ge : 1 ≤ graphPotential H k :=
        one_le_graphPotential_of_le_induce_of_maxAverageDegree_lt hk hmad hV_H_ne hHG
      have hnonneg := hbound E_surv hE_ne
      change graphPotential F_K k - graphPotential H k = _ at hdiff
      have hKF : graphPotential H k ≤ graphPotential F_K k := by
        dsimp only [E_surv] at hnonneg
        linarith
      exact hH_ge.trans (hKF.trans hpot_le)

/-- **Star replacement MAD bound**: for any star link graph `Λ` on `Fin d`,
`(replacementGraph ... Λ).maxAverageDegree < 2 + 1 / k` whenever `G.maxAverageDegree < 2 + 1 / k`.
-/
theorem replacementGraph_maxAverageDegree_lt_of_star {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hmad : G.maxAverageDegree < 2 + 1 / (k : ℝ))
    (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d))
    (hstar : ∃ c : Fin d, ∀ u w, Λ.Adj u w → u = c ∨ w = c) :
    (replacementGraph hconn hmin hthree hnocyc hv idx Λ).maxAverageDegree < 2 + 1 / (k : ℝ) := by
  refine replacementGraph_maxAverageDegree_lt_of_link_bound hk hmad hconn hmin hthree hnocyc hv idx
    Λ fun E_surv hE ↦ ?_
  have hcard := star_link_card_le hstar hE
  have hs0 := linkDeg_sum_nonneg E_surv fun i ↦ incidentLen hconn hmin hthree hnocyc hv (idx i)
  have hEV_le : (E_surv.card : ℤ) - ((linkEnds E_surv).card : ℤ) + 1 ≤ 0 := by omega
  have hprod_le := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℤ) ≤ 2 * (k : ℤ) + 1) hEV_le
  linarith

/-- **Choi's star replacement**: replacing `v` and its incident strong
maximal threads via a star link graph preserves odd girth, preserves `mad < 2 + 1 / k`, and yields
a `(2k + 1 : k)`-colorable graph. -/
theorem choi_star_replacement {V : Type*} [Fintype V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hopt : IsFourStageOptimalCounterexample k G₀)
    (hconn : G₀.Connected) (hmin : ∀ w, 2 ≤ G₀.degree w)
    (hthree : ∃ w, 3 ≤ G₀.degree w) (hnocyc : ¬ HasPendentCycle G₀)
    {v : V} (hv : 3 ≤ G₀.degree v) {d : ℕ} (idx : Fin d ≃ G₀.neighborFinset v)
    (Λ : SimpleGraph (Fin d))
    (hstar : ∃ c : Fin d, ∀ u w, Λ.Adj u w → u = c ∨ w = c) :
    G₀.eoddGirth ≤ (replacementGraph hconn hmin hthree hnocyc hv idx Λ).eoddGirth ∧
      (replacementGraph hconn hmin hthree hnocyc hv idx Λ).maxAverageDegree < 2 + 1 / (k : ℝ) ∧
      Nonempty (replacementGraph hconn hmin hthree hnocyc hv idx Λ →g
        kneserGraph (Fin (2 * k + 1)) k) := by
  let R := replacementGraph hconn hmin hthree hnocyc hv idx Λ
  have hce := (isCRCounterexample_iff.mp (isFourStageOptimalCounterexample_iff.mp hopt).1)
  have hog := eoddGirth_le_replacementGraph hconn hmin hthree hnocyc hv idx Λ
  have hmad := replacementGraph_maxAverageDegree_lt_of_star hk hce.2.1 hconn hmin hthree hnocyc
    hv idx Λ hstar
  refine ⟨hog, hmad, nonempty_hom_kneserGraph_of_threePlusCount_lt hopt R (hce.1.trans hog) hmad ?_⟩
  simpa only [threePlusCount_eq_card_filter] using
    card_threePlus_replacementGraph_lt hconn hmin hthree hnocyc hv idx Λ

/-- **Triangle--star replacement MAD bound**: if `i₁, i₂, i₃` are pairwise distinct, every edge of
`Λ` is incident to `i₁` or is `s(i₂, i₃)`, and `2 * k + 1 < t i₁ + t i₂ + t i₃`, then
`(replacementGraph ... Λ).maxAverageDegree < 2 + 1 / k`. -/
theorem replacementGraph_maxAverageDegree_lt_of_triangle_star {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hmad : G.maxAverageDegree < 2 + 1 / (k : ℝ))
    (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) {i₁ i₂ i₃ : Fin d}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hΛ : ∀ u w, Λ.Adj u w → u = i₁ ∨ w = i₁ ∨ s(u, w) = s(i₂, i₃))
    (ht_sum : 2 * k + 1 <
      incidentLen hconn hmin hthree hnocyc hv (idx i₁) +
        incidentLen hconn hmin hthree hnocyc hv (idx i₂) +
        incidentLen hconn hmin hthree hnocyc hv (idx i₃)) :
    (replacementGraph hconn hmin hthree hnocyc hv idx Λ).maxAverageDegree < 2 + 1 / (k : ℝ) :=
  replacementGraph_maxAverageDegree_lt_of_link_bound hk hmad hconn hmin hthree hnocyc hv idx Λ
    fun _ hE ↦ triangle_star_link_bound h12 h13 h23 hΛ ht_sum hE

/-- **Triangle--star extension**: replacing `v` and its incident
strong maximal threads via a triangle--star link graph with `2 * k + 1 < t i₁ + t i₂ + t i₃`
preserves odd girth, preserves `mad < 2 + 1 / k`, and yields a `(2k + 1 : k)`-colorable graph. -/
theorem triangle_star_replacement {V : Type*} [Fintype V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hopt : IsFourStageOptimalCounterexample k G₀)
    (hconn : G₀.Connected) (hmin : ∀ w, 2 ≤ G₀.degree w)
    (hthree : ∃ w, 3 ≤ G₀.degree w) (hnocyc : ¬ HasPendentCycle G₀)
    {v : V} (hv : 3 ≤ G₀.degree v) {d : ℕ} (idx : Fin d ≃ G₀.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) {i₁ i₂ i₃ : Fin d}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hΛ : ∀ u w, Λ.Adj u w → u = i₁ ∨ w = i₁ ∨ s(u, w) = s(i₂, i₃))
    (ht_sum : 2 * k + 1 <
      incidentLen hconn hmin hthree hnocyc hv (idx i₁) +
        incidentLen hconn hmin hthree hnocyc hv (idx i₂) +
        incidentLen hconn hmin hthree hnocyc hv (idx i₃)) :
    G₀.eoddGirth ≤ (replacementGraph hconn hmin hthree hnocyc hv idx Λ).eoddGirth ∧
      (replacementGraph hconn hmin hthree hnocyc hv idx Λ).maxAverageDegree < 2 + 1 / (k : ℝ) ∧
      Nonempty (replacementGraph hconn hmin hthree hnocyc hv idx Λ →g
        kneserGraph (Fin (2 * k + 1)) k) := by
  let R := replacementGraph hconn hmin hthree hnocyc hv idx Λ
  have hce := (isCRCounterexample_iff.mp (isFourStageOptimalCounterexample_iff.mp hopt).1)
  have hog := eoddGirth_le_replacementGraph hconn hmin hthree hnocyc hv idx Λ
  have hmad := replacementGraph_maxAverageDegree_lt_of_triangle_star hk hce.2.1 hconn hmin hthree
    hnocyc hv idx Λ h12 h13 h23 hΛ ht_sum
  refine ⟨hog, hmad, nonempty_hom_kneserGraph_of_threePlusCount_lt hopt R (hce.1.trans hog) hmad ?_⟩
  simpa only [threePlusCount_eq_card_filter] using
    card_threePlus_replacementGraph_lt hconn hmin hthree hnocyc hv idx Λ

/-- **Choi's triangular replacement**: at a degree-`3` vertex `v` with
`2 * k + 1 < t 0 + t 1 + t 2`, replacing `v` by the triangle `⊤ : SimpleGraph (Fin 3)` of fresh
links preserves odd girth, preserves `mad < 2 + 1 / k`, and yields a `(2k + 1 : k)`-colorable
graph. -/
theorem choi_triangular_replacement {V : Type*} [Fintype V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hopt : IsFourStageOptimalCounterexample k G₀)
    (hconn : G₀.Connected) (hmin : ∀ w, 2 ≤ G₀.degree w)
    (hthree : ∃ w, 3 ≤ G₀.degree w) (hnocyc : ¬ HasPendentCycle G₀)
    {v : V} (hv : 3 ≤ G₀.degree v) (idx : Fin 3 ≃ G₀.neighborFinset v)
    (ht_sum : 2 * k + 1 <
      incidentLen hconn hmin hthree hnocyc hv (idx 0) +
        incidentLen hconn hmin hthree hnocyc hv (idx 1) +
        incidentLen hconn hmin hthree hnocyc hv (idx 2)) :
    G₀.eoddGirth ≤
        (replacementGraph hconn hmin hthree hnocyc hv idx (⊤ : SimpleGraph (Fin 3))).eoddGirth ∧
      (replacementGraph hconn hmin hthree hnocyc hv idx
        (⊤ : SimpleGraph (Fin 3))).maxAverageDegree < 2 + 1 / (k : ℝ) ∧
      Nonempty (replacementGraph hconn hmin hthree hnocyc hv idx (⊤ : SimpleGraph (Fin 3)) →g
        kneserGraph (Fin (2 * k + 1)) k) := by
  refine triangle_star_replacement hk hopt hconn hmin hthree hnocyc hv idx ⊤
    (by decide) (by decide) (by decide) ?_ ht_sum
  intro u w hadj
  fin_cases u <;> fin_cases w <;> simp_all

private lemma oldEnd_hom_isThreadCompatible {V : Type*} [Fintype V] {G₀ : SimpleGraph V}
    [DecidableRel G₀.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hconn : G₀.Connected) (hmin : ∀ w, 2 ≤ G₀.degree w)
    (hthree : ∃ w, 3 ≤ G₀.degree w) (hnocyc : ¬ HasPendentCycle G₀)
    {v : V} (hv : 3 ≤ G₀.degree v) {d : ℕ} (idx : Fin d ≃ G₀.neighborFinset v)
    (Λ : SimpleGraph (Fin d))
    (c : replacementGraph hconn hmin hthree hnocyc hv idx Λ →g kneserGraph (Fin (2 * k + 1)) k) :
    ∃ c_old : G₀.induce {w : V | w ∉ removedVerts hconn hmin hthree hnocyc hv} →g
        kneserGraph (Fin (2 * k + 1)) k,
      ∀ i j : Fin d, Λ.Adj i j →
        IsThreadCompatible k
          (incidentLen hconn hmin hthree hnocyc hv (idx i) +
            incidentLen hconn hmin hthree hnocyc hv (idx j))
          (c_old (oldEnd hconn hmin hthree hnocyc hv idx i))
          (c_old (oldEnd hconn hmin hthree hnocyc hv idx j)) :=
  ⟨{ toFun := fun x ↦ c (Sum.inl x)
     map_rel' := fun {a b} hab ↦ c.map_rel
       ((replacementGraph_adj_inl_inl hconn hmin hthree hnocyc hv idx Λ a b).mpr hab) },
    fun _ _ hij ↦ replacementGraph_hom_isThreadCompatible hconn hmin hthree hnocyc hv idx hk c hij⟩

/-- Restricting a `(2k + 1 : k)`-coloring of the star replacement graph to the retained old
vertices yields an old-vertex coloring compatible along every edge of the star `Λ`. -/
theorem nonempty_hom_kneserGraph_induce_compl_removedVerts_of_star {V : Type*} [Fintype V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hopt : IsFourStageOptimalCounterexample k G₀)
    (hconn : G₀.Connected) (hmin : ∀ w, 2 ≤ G₀.degree w)
    (hthree : ∃ w, 3 ≤ G₀.degree w) (hnocyc : ¬ HasPendentCycle G₀)
    {v : V} (hv : 3 ≤ G₀.degree v) {d : ℕ} (idx : Fin d ≃ G₀.neighborFinset v)
    (Λ : SimpleGraph (Fin d))
    (hstar : ∃ c : Fin d, ∀ u w, Λ.Adj u w → u = c ∨ w = c) :
    ∃ c_old : G₀.induce {w : V | w ∉ removedVerts hconn hmin hthree hnocyc hv} →g
        kneserGraph (Fin (2 * k + 1)) k,
      ∀ i j : Fin d, Λ.Adj i j →
        IsThreadCompatible k
          (incidentLen hconn hmin hthree hnocyc hv (idx i) +
            incidentLen hconn hmin hthree hnocyc hv (idx j))
          (c_old (oldEnd hconn hmin hthree hnocyc hv idx i))
          (c_old (oldEnd hconn hmin hthree hnocyc hv idx j)) :=
  let ⟨c⟩ := (choi_star_replacement hk hopt hconn hmin hthree hnocyc hv idx Λ hstar).2.2
  oldEnd_hom_isThreadCompatible hk hconn hmin hthree hnocyc hv idx Λ c

/-- Restricting a `(2k + 1 : k)`-coloring of the triangle--star replacement graph to the retained
old vertices yields an old-vertex coloring compatible along every edge of `Λ`. -/
theorem nonempty_hom_kneserGraph_induce_compl_removedVerts_of_triangle_star {V : Type*} [Fintype V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hopt : IsFourStageOptimalCounterexample k G₀)
    (hconn : G₀.Connected) (hmin : ∀ w, 2 ≤ G₀.degree w)
    (hthree : ∃ w, 3 ≤ G₀.degree w) (hnocyc : ¬ HasPendentCycle G₀)
    {v : V} (hv : 3 ≤ G₀.degree v) {d : ℕ} (idx : Fin d ≃ G₀.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) {i₁ i₂ i₃ : Fin d}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hΛ : ∀ u w, Λ.Adj u w → u = i₁ ∨ w = i₁ ∨ s(u, w) = s(i₂, i₃))
    (ht_sum : 2 * k + 1 <
      incidentLen hconn hmin hthree hnocyc hv (idx i₁) +
        incidentLen hconn hmin hthree hnocyc hv (idx i₂) +
        incidentLen hconn hmin hthree hnocyc hv (idx i₃)) :
    ∃ c_old : G₀.induce {w : V | w ∉ removedVerts hconn hmin hthree hnocyc hv} →g
        kneserGraph (Fin (2 * k + 1)) k,
      ∀ i j : Fin d, Λ.Adj i j →
        IsThreadCompatible k
          (incidentLen hconn hmin hthree hnocyc hv (idx i) +
            incidentLen hconn hmin hthree hnocyc hv (idx j))
          (c_old (oldEnd hconn hmin hthree hnocyc hv idx i))
          (c_old (oldEnd hconn hmin hthree hnocyc hv idx j)) :=
  let ⟨c⟩ :=
    (triangle_star_replacement hk hopt hconn hmin hthree hnocyc hv idx Λ h12 h13 h23 hΛ ht_sum).2.2
  oldEnd_hom_isThreadCompatible hk hconn hmin hthree hnocyc hv idx Λ c

end StarAndTriangleStar

end Papers.arxiv_2608_15257
