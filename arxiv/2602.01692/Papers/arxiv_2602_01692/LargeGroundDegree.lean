module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Huang, Rui Rao, "On the $\ell$-th
   largest degree of an intersecting family", arXiv:2602.01692,
   https://arxiv.org/abs/2602.01692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01692.UniformDegree

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Simultaneous Shifting, Cross-Intersecting Bounds, and the Frankl–Wang Extremal Family

This module formalizes the first half of Section 4 (and the accompanying Section 1–2 shifting
remark) of `arXiv:2602.01692` under standard Lean axioms: simultaneous $\ell$-shifted and
antitone-degree reduction, prefix-set degrees and $t$-cross-intersecting cardinality bounds, the
disjoint prefix-set degree dichotomy and large-degree intersecting prefix family (with a sharp
repaired boundary hypothesis and explicit counterexample), and the Frankl–Wang generalized
Hilton–Milner extremal family.

## Main declarations

- `Papers.arxiv_2602_01692.exists_isLShifted_and_antitone`: simultaneous $\ell$-shifted and
  antitone-degree reduction for `k`-uniform `t`-intersecting families.
- `Papers.arxiv_2602_01692.prefixSetDegree`,
  `Papers.arxiv_2602_01692.card_le_of_isTCrossIntersecting`,
  `Papers.arxiv_2602_01692.card_le_choose_of_isTCrossIntersecting`: prefix-set degrees and the
  cross-intersecting cardinality bound for `3 * max a b < n`.
- `Papers.arxiv_2602_01692.prefixSetDegree_le_or_le_of_disjoint`,
  `Papers.arxiv_2602_01692.largeDegreePrefixFamily`,
  `Papers.arxiv_2602_01692.intersecting_largeDegreePrefixFamily`,
  `Papers.arxiv_2602_01692.counterexample_largeDegreePrefixFamily`: disjoint prefix-set degree
  dichotomy, large-degree intersecting prefix family under `ℓ ≤ k + (ℓ - 1) / 2`, and counterexample
  for `2 * k ≤ ℓ`.
- `Papers.arxiv_2602_01692.franklWangExtremalFamily`,
  `Papers.arxiv_2602_01692.nthLargestDegree_franklWangExtremalFamily`,
  `Papers.arxiv_2602_01692.nthLargestDegree_franklWangExtremalFamily_of_mem_Icc`: Frankl–Wang
  generalized Hilton–Milner extremal family attaining $\binom{n-2}{k-2} + \binom{n-\ell-1}{k-\ell}$
  on degrees $2, \dots, \ell + 1$.

## Source correspondence

From `main.tex` (`arXiv:2602.01692`):

- Section 2 remark (lines 355–356): `exists_isLShifted_and_antitone`.
-  (lines 562–578): `prefixSetDegree`,
  `card_le_of_isTCrossIntersecting`, `card_le_choose_of_isTCrossIntersecting`.
-  (lines 582–602):
  `prefixSetDegree_le_or_le_of_disjoint`.
-  (lines 604–628): `largeDegreePrefixFamily`,
  `intersecting_largeDegreePrefixFamily`, `intersecting_largeDegreePrefixFamily_of_lt_two_mul`,
  `counterexample_largeDegreePrefixFamily`.
-  (lines 148–156): `franklWangExtremalFamily`,
  `franklWangExtremalFamily_eq_hiltonMilnerExample`, `sized_franklWangExtremalFamily`,
  `intersecting_franklWangExtremalFamily`, `nthLargestDegree_franklWangExtremalFamily`,
  `nthLargestDegree_franklWangExtremalFamily_of_mem_Icc`.

## Formalization notes

-  (`arXiv:2602.01692`, Section 4, lines 604–628): the
  corollary states that for $m = \lfloor (\ell - 1) / 2 \rfloor$ and $n \ge 4k + \ell$, the
  family $\mathcal{G} = \{S \subseteq [\ell] \mid |S| \le m,\, d_S(\mathcal{F}) \ge 2^{k-m}
  \binom{n - k - \ell + m}{k - \ell + m}\}$ is intersecting without assuming
  $\ell \le k + \lfloor (\ell - 1) / 2 \rfloor$ (equivalently $0 \le k - \ell + m$). Whenever
  $k \ge 2$, $\ell \ge 2k$, and $n \ge 4k + \ell$, we have $k - \ell + m < 0$ so the binomial
  threshold vanishes, and the $k$-uniform $1$-star `oneStarFamily n k ⟨0, _⟩` satisfies every
  standing and local hypothesis while admitting disjoint singletons `{1}` and `{2}` (as well as
  $\emptyset$) in $\mathcal{G}$ (formalized in `counterexample_largeDegreePrefixFamily`). Adding
  the boundary condition $\ell \le k + \lfloor (\ell - 1) / 2 \rfloor$ yields the sharp repaired
  statement `intersecting_largeDegreePrefixFamily` (and
  `intersecting_largeDegreePrefixFamily_of_lt_two_mul` for $\ell < 2k$); both downstream
  applications use $\ell' = k + 2$ with $k \ge 54$ and $\ell' = \ell + 1$ with $\ell \ge 10$ and
  $\ell \le k + 1$, where the condition holds.
-/

public section

open Finset
open scoped FinsetFamily

namespace Papers.arxiv_2602_01692

/-! ### 1. Simultaneous $\ell$-shifted and antitone-degree reduction -/

section SimultaneousShiftedAntitone

private lemma sum_finset_le_sum_finInitialSegment_of_antitone {n ℓ : ℕ} {g : Fin n → ℕ}
    (hg : Antitone g) {T : Finset (Fin n)} (hT : #T = #(finInitialSegment n ℓ)) :
    ∑ j ∈ T, g j ≤ ∑ i ∈ finInitialSegment n ℓ, g i := by
  set P := finInitialSegment n ℓ
  have hcard_eq : #(T \ P) = #(P \ T) := by
    have h1 : #(T \ P) + #(T ∩ P) = #T := card_sdiff_add_card_inter T P
    have h2 : #(P \ T) + #(P ∩ T) = #P := card_sdiff_add_card_inter P T
    rw [inter_comm P T] at h2
    omega
  have hsum_diff : ∑ j ∈ T \ P, g j ≤ ∑ i ∈ P \ T, g i := by
    by_cases hne : (P \ T).Nonempty
    · have hTne : (T \ P).Nonempty := card_pos.mp (hcard_eq ▸ card_pos.mpr hne)
      set m : ℕ := ((P \ T).image g).min' (hne.image g)
      have hm_le : ∀ i ∈ P \ T, m ≤ g i := fun i hi ↦
        min'_le ((P \ T).image g) (g i) (mem_image_of_mem g hi)
      have hle_m : ∀ j ∈ T \ P, g j ≤ m := by
        intro j hj
        obtain ⟨i₀, hi₀, hi₀_eq⟩ := mem_image.mp (min'_mem ((P \ T).image g) (hne.image g))
        have hi₀P : i₀.val < ℓ := mem_finInitialSegment.mp (mem_sdiff.mp hi₀).1
        have hjP : ℓ ≤ j.val := not_lt.mp (mt mem_finInitialSegment.mpr (mem_sdiff.mp hj).2)
        have hret : g j ≤ g i₀ := hg (by omega : i₀ ≤ j)
        exact hret.trans_eq hi₀_eq
      calc
        ∑ j ∈ T \ P, g j ≤ ∑ _j ∈ T \ P, m := sum_le_sum hle_m
        _ = #(T \ P) * m := by rw [sum_const, smul_eq_mul]
        _ = #(P \ T) * m := by rw [hcard_eq]
        _ = ∑ _i ∈ P \ T, m := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ P \ T, g i := sum_le_sum hm_le
    · rw [not_nonempty_iff_eq_empty] at hne
      have hTe : T \ P = ∅ := card_eq_zero.mp (hcard_eq.trans (by simp [hne]))
      simp [hne, hTe]
  have h1 : ∑ j ∈ T, g j = ∑ j ∈ T \ P, g j + ∑ x ∈ T ∩ P, g x := by
    rw [← sum_union (disjoint_sdiff_self_left.mono_right inter_subset_right), sdiff_union_inter]
  have h2 : ∑ i ∈ P, g i = ∑ i ∈ P \ T, g i + ∑ x ∈ P ∩ T, g x := by
    rw [← sum_union (disjoint_sdiff_self_left.mono_right inter_subset_right), sdiff_union_inter]
  rw [inter_comm P T] at h2
  omega

private lemma sum_prefix_elemDegree_le_mul_choose {n k ℓ : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hsz : (𝒜 : Set (Finset (Fin n))).Sized k) :
    ∑ i ∈ finInitialSegment n ℓ, elemDegree 𝒜 i ≤ ℓ * n.choose k := by
  have hle : ∀ i ∈ finInitialSegment n ℓ, elemDegree 𝒜 i ≤ n.choose k := fun i _ ↦ by
    have hcard : #𝒜 ≤ n.choose k := by
      simpa [Fintype.card_fin] using hsz.card_le
    exact (elemDegree_le_card 𝒜 i).trans hcard
  calc
    ∑ i ∈ finInitialSegment n ℓ, elemDegree 𝒜 i
        ≤ ∑ _i ∈ finInitialSegment n ℓ, n.choose k := sum_le_sum hle
    _ = #(finInitialSegment n ℓ) * n.choose k := by rw [sum_const, smul_eq_mul]
    _ ≤ ℓ * n.choose k := Nat.mul_le_mul_right _
        ((card_finInitialSegment n ℓ).trans_le (min_le_right n ℓ))

private lemma sized_map_finsetCongr {n k : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hsz : (𝒜 : Set (Finset (Fin n))).Sized k) (σ : Equiv.Perm (Fin n)) :
    ((𝒜.map σ.finsetCongr.toEmbedding : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))).Sized k := by
  intro B hB
  rcases mem_map.mp (mem_coe.mp hB) with ⟨A, hA, rfl⟩
  simpa [Equiv.finsetCongr_apply] using hsz hA

private lemma isTIntersecting_map_finsetCongr {n t : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (ht : (𝒜 : Set (Finset (Fin n))).IsTIntersecting t) (σ : Equiv.Perm (Fin n)) :
    ((𝒜.map σ.finsetCongr.toEmbedding : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))).IsTIntersecting t := by
  intro B₁ hB₁ B₂ hB₂
  rcases mem_map.mp (mem_coe.mp hB₁) with ⟨A₁, hA₁, rfl⟩
  rcases mem_map.mp (mem_coe.mp hB₂) with ⟨A₂, hA₂, rfl⟩
  have hinter : (σ.finsetCongr A₁ ∩ σ.finsetCongr A₂) = (A₁ ∩ A₂).map σ.toEmbedding := by
    ext x
    simp [Equiv.finsetCongr_apply]
  rw [Equiv.toEmbedding_apply, Equiv.toEmbedding_apply, hinter, card_map]
  exact ht hA₁ hA₂

/-- **Simultaneous $\ell$-Shifted and Antitone-Degree Reduction**: every `k`-uniform
`t`-intersecting family `ℱ` on `Fin n` can be transformed into an `ℓ`-shifted `k`-uniform
`t`-intersecting family `ℱ'` of the same cardinality whose element degrees `elemDegree ℱ'` are
antitone on `Fin n` and satisfy `nthLargestDegree ℱ ℓ ≤ nthLargestDegree ℱ' ℓ`. -/
theorem exists_isLShifted_and_antitone {n k t ℓ : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (ht : (ℱ : Set (Finset (Fin n))).IsTIntersecting t) :
    ∃ ℱ' : Finset (Finset (Fin n)),
      IsLShifted ℓ ℱ' ∧
        (ℱ' : Set (Finset (Fin n))).Sized k ∧
        (ℱ' : Set (Finset (Fin n))).IsTIntersecting t ∧
        #ℱ' = #ℱ ∧
        Antitone (elemDegree ℱ') ∧
        nthLargestDegree ℱ ℓ ≤ nthLargestDegree ℱ' ℓ := by
  suffices hiter : ∀ (d : ℕ) (𝒜 : Finset (Finset (Fin n))),
      ℓ * n.choose k - ∑ i ∈ finInitialSegment n ℓ, elemDegree 𝒜 i = d →
      (𝒜 : Set (Finset (Fin n))).Sized k →
      (𝒜 : Set (Finset (Fin n))).IsTIntersecting t →
      Antitone (elemDegree 𝒜) →
      ∃ ℱ' : Finset (Finset (Fin n)),
        IsLShifted ℓ ℱ' ∧
          (ℱ' : Set (Finset (Fin n))).Sized k ∧
          (ℱ' : Set (Finset (Fin n))).IsTIntersecting t ∧
          #ℱ' = #𝒜 ∧
          Antitone (elemDegree ℱ') ∧
          nthLargestDegree 𝒜 ℓ ≤ nthLargestDegree ℱ' ℓ by
    obtain ⟨σ, hant⟩ := exists_perm_antitone_elemDegree ℱ
    set ℱ₀ := ℱ.map σ.finsetCongr.toEmbedding
    obtain ⟨ℱ', hsh', hsz', ht', hcard', hant', hnth'⟩ :=
      hiter _ ℱ₀ rfl (sized_map_finsetCongr hsz σ) (isTIntersecting_map_finsetCongr ht σ) hant
    rw [card_map] at hcard'
    rw [nthLargestDegree_map_equiv] at hnth'
    exact ⟨ℱ', hsh', hsz', ht', hcard', hant', hnth'⟩
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro 𝒜 hd h𝒜sz h𝒜t h𝒜ant
    by_cases hsh : IsLShifted ℓ 𝒜
    · exact ⟨𝒜, hsh, h𝒜sz, h𝒜t, rfl, h𝒜ant, le_rfl⟩
    · rw [isLShifted_iff] at hsh
      push Not at hsh
      obtain ⟨i₀, j₀, hi₀, hj₀, hne⟩ := hsh
      have hij : i₀ ≠ j₀ := fun h ↦ hi₀ (h ▸ hj₀)
      set P := finInitialSegment n ℓ
      set 𝒜₁ := shiftFamily 𝒜 i₀ j₀
      have h𝒜₁sz : (𝒜₁ : Set (Finset (Fin n))).Sized k := by
        change ((shiftFamily 𝒜 i₀ j₀ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Sized k
        rw [shiftFamily_eq_coordShift]
        exact h𝒜sz.coordShift
      have h𝒜₁t : (𝒜₁ : Set (Finset (Fin n))).IsTIntersecting t :=
        isTIntersecting_shiftFamily hij h𝒜t
      have hlt_j₀ : elemDegree 𝒜 j₀ < elemDegree 𝒜₁ j₀ :=
        elemDegree_lt_elemDegree_shiftFamily_right_of_ne hne
      have hle_P : ∀ x ∈ P, elemDegree 𝒜 x ≤ elemDegree 𝒜₁ x := fun x hx ↦ by
        have hxi₀ : x ≠ i₀ := fun h ↦ hi₀ (h ▸ hx)
        by_cases hxj₀ : x = j₀
        · subst hxj₀; exact hlt_j₀.le
        · exact (elemDegree_shiftFamily_of_ne 𝒜 hxi₀ hxj₀).symm.le
      have hsum_lt : ∑ x ∈ P, elemDegree 𝒜 x < ∑ x ∈ P, elemDegree 𝒜₁ x :=
        sum_lt_sum hle_P ⟨j₀, hj₀, hlt_j₀⟩
      have hnth₁ : nthLargestDegree 𝒜 ℓ ≤ nthLargestDegree 𝒜₁ ℓ := by
        by_cases hℓ : 1 ≤ ℓ ∧ ℓ ≤ n
        · rw [nthLargestDegree_eq_of_antitone h𝒜ant hℓ.1 hℓ.2,
            le_nthLargestDegree_iff_le_card_filter hℓ.1 hℓ.2]
          have hsub : P ⊆
              ({x ∈ univ | elemDegree 𝒜 ⟨ℓ - 1, by omega⟩ ≤ elemDegree 𝒜₁ x} :
                Finset (Fin n)) := by
            intro x hx
            have hilt : x.val < ℓ := mem_finInitialSegment.mp hx
            exact mem_filter.mpr
              ⟨mem_univ x, (h𝒜ant (Nat.le_sub_one_of_lt hilt)).trans (hle_P x hx)⟩
          exact (card_finInitialSegment_of_le hℓ.2).symm.trans_le (card_le_card hsub)
        · rw [nthLargestDegree_def, dite_eq_right_iff.mpr fun h ↦ (hℓ h).elim]
          exact Nat.zero_le _
      obtain ⟨σ, h𝒜₂ant⟩ := exists_perm_antitone_elemDegree 𝒜₁
      set 𝒜₂ := 𝒜₁.map σ.finsetCongr.toEmbedding
      have hsum_𝒜₁_le : ∑ x ∈ P, elemDegree 𝒜₁ x ≤ ∑ y ∈ P, elemDegree 𝒜₂ y := by
        have heq_map : ∑ x ∈ P, elemDegree 𝒜₁ x = ∑ y ∈ P.map σ.toEmbedding, elemDegree 𝒜₂ y := by
          rw [sum_map]
          refine sum_congr rfl fun x _ ↦ ?_
          exact (elemDegree_map_equiv 𝒜₁ σ x).symm
        rw [heq_map]
        exact sum_finset_le_sum_finInitialSegment_of_antitone h𝒜₂ant (by rw [card_map])
      have hbound₂ : ∑ y ∈ P, elemDegree 𝒜₂ y ≤ ℓ * n.choose k :=
        sum_prefix_elemDegree_le_mul_choose (sized_map_finsetCongr h𝒜₁sz σ)
      have hd_lt : ℓ * n.choose k - ∑ y ∈ P, elemDegree 𝒜₂ y < d := by
        rw [← hd]
        have h1 : ∑ x ∈ P, elemDegree 𝒜 x < ∑ y ∈ P, elemDegree 𝒜₂ y :=
          hsum_lt.trans_le hsum_𝒜₁_le
        omega
      obtain ⟨ℱ', hsh', hsz', ht', hcard', hant', hnth'⟩ :=
        ih _ hd_lt 𝒜₂ rfl (sized_map_finsetCongr h𝒜₁sz σ) (isTIntersecting_map_finsetCongr h𝒜₁t σ)
          h𝒜₂ant
      have hcard₁ : #𝒜₂ = #𝒜 := by
        rw [card_map, card_shiftFamily]
      have hnth₂ : nthLargestDegree 𝒜 ℓ ≤ nthLargestDegree 𝒜₂ ℓ := by
        rw [nthLargestDegree_map_equiv]
        exact hnth₁
      exact ⟨ℱ', hsh', hsz', ht', hcard'.trans hcard₁, hant', hnth₂.trans hnth'⟩

end SimultaneousShiftedAntitone

/-! ### 2. Prefix-set degrees and cross-intersecting family size bounds -/

section PrefixSetDegreeAndCrossIntersecting

/-- The prefix-set degree $d_S(\mathcal{F}) = |\{A \in \mathcal{F} \mid A \cap [\ell] = S\}|$
counting members of $\mathcal{F}$ whose prefix intersection with `finInitialSegment n ℓ` equals
`S`. -/
@[expose]
def prefixSetDegree {n : ℕ} (ℓ : ℕ) (ℱ : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℕ :=
  #{A ∈ ℱ | A ∩ finInitialSegment n ℓ = S}

/-- Definitional unfolding of `prefixSetDegree`. -/
theorem prefixSetDegree_def {n : ℕ} (ℓ : ℕ) (ℱ : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    prefixSetDegree ℓ ℱ S = #{A ∈ ℱ | A ∩ finInitialSegment n ℓ = S} := rfl

@[simp]
theorem prefixSetDegree_empty {n : ℕ} (ℓ : ℕ) (S : Finset (Fin n)) :
    prefixSetDegree ℓ (∅ : Finset (Finset (Fin n))) S = 0 := by
  simp [prefixSetDegree_def]

/-- `prefixSetDegree ℓ ℱ S` vanishes whenever `S` is not a subset of `finInitialSegment n ℓ`. -/
theorem prefixSetDegree_eq_zero_of_not_subset {n ℓ : ℕ} (ℱ : Finset (Finset (Fin n)))
    {S : Finset (Fin n)} (hS : ¬ S ⊆ finInitialSegment n ℓ) :
    prefixSetDegree ℓ ℱ S = 0 := by
  rw [prefixSetDegree_def, card_eq_zero, filter_eq_empty_iff]
  intro A _ hAP
  exact hS (hAP ▸ inter_subset_right)

/-- Fiber bound for `prefixSetDegree`: if `ℓ ≤ n` and `ℱ` is `k`-uniform, then
`prefixSetDegree ℓ ℱ S ≤ (n - ℓ).choose (k - #S)`. -/
theorem prefixSetDegree_le_choose {n k ℓ : ℕ} (hℓn : ℓ ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k) (S : Finset (Fin n)) :
    prefixSetDegree ℓ ℱ S ≤ (n - ℓ).choose (k - #S) :=
  card_filter_inter_finInitialSegment_le hℓn hsz S

/-- Positivity of `prefixSetDegree ℓ ℱ S` characterizes membership in `prefixTrace ℓ ℱ`. -/
theorem prefixSetDegree_pos_iff_mem_prefixTrace {n ℓ : ℕ} {ℱ : Finset (Finset (Fin n))}
    {S : Finset (Fin n)} :
    0 < prefixSetDegree ℓ ℱ S ↔ S ∈ prefixTrace ℓ ℱ := by
  rw [prefixSetDegree_def, card_pos, mem_prefixTrace]
  simp [Finset.Nonempty]

/-- Decomposition of `elemDegree ℱ i` across prefix traces `S ∈ prefixTrace ℓ ℱ` containing `i`
when `i ∈ finInitialSegment n ℓ`. -/
theorem elemDegree_eq_sum_prefixSetDegree {n ℓ : ℕ} (ℱ : Finset (Finset (Fin n))) {i : Fin n}
    (hi : i ∈ finInitialSegment n ℓ) :
    elemDegree ℱ i = ∑ S ∈ (prefixTrace ℓ ℱ).filter (i ∈ ·), prefixSetDegree ℓ ℱ S := by
  set P := finInitialSegment n ℓ
  rw [elemDegree_def]
  have hpart : {A ∈ ℱ | i ∈ A} =
      ((prefixTrace ℓ ℱ).filter (i ∈ ·)).biUnion (fun S ↦ {A ∈ ℱ | A ∩ P = S}) := by
    ext A
    simp only [mem_filter, mem_biUnion, mem_prefixTrace]
    constructor
    · rintro ⟨hA, hiA⟩
      exact ⟨A ∩ P, ⟨⟨A, hA, rfl⟩, mem_inter.mpr ⟨hiA, hi⟩⟩, hA, rfl⟩
    · rintro ⟨S, ⟨_, hiS⟩, hA, rfl⟩
      exact ⟨hA, (mem_inter.mp hiS).1⟩
  have hdisj : (((prefixTrace ℓ ℱ).filter (i ∈ ·) : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))).PairwiseDisjoint (fun S ↦ {A ∈ ℱ | A ∩ P = S}) := by
    intro S₁ _ S₂ _ hne
    refine disjoint_left.mpr fun A hA₁ hA₂ ↦ hne ?_
    exact (mem_filter.mp hA₁).2.symm.trans (mem_filter.mp hA₂).2
  rw [hpart, card_biUnion hdisj]
  rfl

/-- Decomposition of `elemDegree ℱ i` over all prefix subsets `S ∈ (finInitialSegment n ℓ).powerset`
containing `i` when `i ∈ finInitialSegment n ℓ`. -/
theorem elemDegree_eq_sum_powerset_prefixSetDegree {n ℓ : ℕ} (ℱ : Finset (Finset (Fin n)))
    {i : Fin n} (hi : i ∈ finInitialSegment n ℓ) :
    elemDegree ℱ i =
      ∑ S ∈ (finInitialSegment n ℓ).powerset.filter (i ∈ ·), prefixSetDegree ℓ ℱ S := by
  rw [elemDegree_eq_sum_prefixSetDegree ℱ hi]
  have hsub : (prefixTrace ℓ ℱ).filter (i ∈ ·) ⊆
      (finInitialSegment n ℓ).powerset.filter (i ∈ ·) := by
    intro S hS
    rcases mem_filter.mp hS with ⟨hSpt, hiS⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_finInitialSegment_of_mem_prefixTrace hSpt), hiS⟩
  refine sum_subset hsub fun S hS hSnot ↦ ?_
  by_contra hne
  exact hSnot (mem_filter.mpr ⟨prefixSetDegree_pos_iff_mem_prefixTrace.mp
    (Nat.pos_of_ne_zero hne), (mem_filter.mp hS).2⟩)

/-- Monotonicity of `N.choose r` in `r` for `2 * r₂ ≤ N`. -/
lemma choose_le_choose_of_two_mul_le {N r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (hN : 2 * r₂ ≤ N) :
    N.choose r₁ ≤ N.choose r₂ := by
  induction hr with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hprev : N.choose r₁ ≤ N.choose m := ih (by omega)
    have hstep_eq := Nat.choose_succ_right_eq N m
    have hle : N.choose m * (m + 1) ≤ N.choose (m + 1) * (m + 1) := by
      rw [hstep_eq]
      exact Nat.mul_le_mul_left _ (by omega)
    exact hprev.trans (Nat.le_of_mul_le_mul_right hle (Nat.succ_pos m))

private lemma card_le_choose_left_of_isTCrossIntersecting {n a b t : ℕ} (hn : 3 * max a b < n)
    {𝒜 ℬ : Finset (Finset (Fin n))} (h𝒜sz : (𝒜 : Set (Finset (Fin n))).Sized a)
    (hℬsz : (ℬ : Set (Finset (Fin n))).Sized b) (hℬne : ℬ.Nonempty)
    (hcross : IsTCrossIntersecting t (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n)))) :
    #𝒜 ≤ 2 ^ b * (n - b).choose (a - t) := by
  obtain ⟨B₀, hB₀⟩ := hℬne
  have hB₀_card : #B₀ = b := hℬsz hB₀
  have hsub : 𝒜 ⊆ (B₀.powerset.filter fun I ↦ t ≤ #I ∧ #I ≤ a).biUnion
      (fun I ↦ {A ∈ 𝒜 | A ∩ B₀ = I}) := by
    intro A hA
    refine mem_biUnion.mpr ⟨A ∩ B₀, mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_, ?_⟩,
      mem_filter.mpr ⟨hA, rfl⟩⟩
    · exact hcross hA hB₀
    · exact (card_le_card inter_subset_left).trans_eq (h𝒜sz hA)
  have hfib : ∀ I ∈ B₀.powerset.filter (fun I ↦ t ≤ #I ∧ #I ≤ a),
      #{A ∈ 𝒜 | A ∩ B₀ = I} ≤ (n - b).choose (a - t) := by
    intro I hI
    rcases mem_filter.mp hI with ⟨_, htI, hIa⟩
    have hrem : #(univ \ B₀) = n - b := by
      rw [card_sdiff_of_subset (subset_univ B₀), card_univ, Fintype.card_fin, hB₀_card]
    have hfib_le : #{A ∈ 𝒜 | A ∩ B₀ = I} ≤ (n - b).choose (a - #I) := by
      rw [← hrem, ← card_powersetCard (a - #I) (univ \ B₀)]
      refine card_le_card_of_injOn (fun A ↦ A \ B₀) ?_ ?_
      · intro A hA
        rcases mem_filter.mp (mem_coe.mp hA) with ⟨hA𝒜, hAB⟩
        refine mem_coe.mpr (mem_powersetCard.mpr ?_)
        refine ⟨sdiff_subset_sdiff (subset_univ A) Subset.rfl, ?_⟩
        dsimp only
        have hsp := card_inter_add_card_sdiff A B₀
        rw [hAB, h𝒜sz hA𝒜] at hsp
        omega
      · intro A₁ hA₁ A₂ hA₂ heq
        dsimp only at heq
        rcases mem_filter.mp (mem_coe.mp hA₁) with ⟨_, hAB₁⟩
        rcases mem_filter.mp (mem_coe.mp hA₂) with ⟨_, hAB₂⟩
        rw [← sdiff_union_inter A₁ B₀, ← sdiff_union_inter A₂ B₀, hAB₁, hAB₂, heq]
    refine hfib_le.trans (choose_le_choose_of_two_mul_le (by omega) ?_)
    have hmax1 : a ≤ max a b := le_max_left a b
    have hmax2 : b ≤ max a b := le_max_right a b
    omega
  calc
    #𝒜 ≤ #((B₀.powerset.filter fun I ↦ t ≤ #I ∧ #I ≤ a).biUnion
          (fun I ↦ {A ∈ 𝒜 | A ∩ B₀ = I})) := card_le_card hsub
    _ ≤ ∑ I ∈ B₀.powerset.filter (fun I ↦ t ≤ #I ∧ #I ≤ a), #{A ∈ 𝒜 | A ∩ B₀ = I} :=
          card_biUnion_le
    _ ≤ ∑ _I ∈ B₀.powerset.filter (fun I ↦ t ≤ #I ∧ #I ≤ a), (n - b).choose (a - t) :=
          sum_le_sum hfib
    _ = #(B₀.powerset.filter fun I ↦ t ≤ #I ∧ #I ≤ a) * (n - b).choose (a - t) := by
          rw [sum_const, smul_eq_mul]
    _ ≤ #B₀.powerset * (n - b).choose (a - t) :=
          Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
    _ = 2 ^ b * (n - b).choose (a - t) := by rw [card_powerset, hB₀_card]

/-- **Cross-Intersecting Family Size Bound (`Nat.choose` Form)**: if `3 * max a b < n` and
`𝒜, ℬ` are nonempty `a`- and `b`-uniform `t`-cross-intersecting families on `Fin n`, then
`#𝒜 ≤ 2 ^ b * (n - b).choose (a - t)` and `#ℬ ≤ 2 ^ a * (n - a).choose (b - t)`. -/
theorem card_le_choose_of_isTCrossIntersecting {n a b t : ℕ} (hn : 3 * max a b < n)
    {𝒜 ℬ : Finset (Finset (Fin n))} (h𝒜sz : (𝒜 : Set (Finset (Fin n))).Sized a)
    (hℬsz : (ℬ : Set (Finset (Fin n))).Sized b) (h𝒜ne : 𝒜.Nonempty) (hℬne : ℬ.Nonempty)
    (hcross : IsTCrossIntersecting t (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n)))) :
    #𝒜 ≤ 2 ^ b * (n - b).choose (a - t) ∧ #ℬ ≤ 2 ^ a * (n - a).choose (b - t) := by
  have hcross' : IsTCrossIntersecting t (ℬ : Set (Finset (Fin n))) (𝒜 : Set (Finset (Fin n))) :=
    fun _B hB _A hA ↦ by simpa [inter_comm] using hcross hA hB
  exact ⟨card_le_choose_left_of_isTCrossIntersecting hn h𝒜sz hℬsz hℬne hcross,
    card_le_choose_left_of_isTCrossIntersecting (by rwa [max_comm]) hℬsz h𝒜sz h𝒜ne hcross'⟩

/-- **Cross-Intersecting Family Size Bound (`binom` Form)**: if `3 * max a b < n` and `𝒜, ℬ` are
nonempty `a`- and `b`-uniform `t`-cross-intersecting families on `Fin n`, then
`#𝒜 ≤ 2 ^ b * binom (n - b) ((a : ℤ) - (t : ℤ))` and
`#ℬ ≤ 2 ^ a * binom (n - a) ((b : ℤ) - (t : ℤ))`. -/
theorem card_le_of_isTCrossIntersecting {n a b t : ℕ} (hn : 3 * max a b < n)
    {𝒜 ℬ : Finset (Finset (Fin n))} (h𝒜sz : (𝒜 : Set (Finset (Fin n))).Sized a)
    (hℬsz : (ℬ : Set (Finset (Fin n))).Sized b) (h𝒜ne : 𝒜.Nonempty) (hℬne : ℬ.Nonempty)
    (hcross : IsTCrossIntersecting t (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n)))) :
    #𝒜 ≤ 2 ^ b * binom (n - b) ((a : ℤ) - (t : ℤ)) ∧
      #ℬ ≤ 2 ^ a * binom (n - a) ((b : ℤ) - (t : ℤ)) := by
  obtain ⟨A₀, hA₀⟩ := h𝒜ne
  obtain ⟨B₀, hB₀⟩ := hℬne
  have hta : t ≤ a :=
    (hcross hA₀ hB₀).trans ((card_le_card inter_subset_left).trans_eq (h𝒜sz hA₀))
  have htb : t ≤ b :=
    (hcross hA₀ hB₀).trans ((card_le_card inter_subset_right).trans_eq (hℬsz hB₀))
  rw [binom_sub_nat_of_le hta, binom_sub_nat_of_le htb]
  exact card_le_choose_of_isTCrossIntersecting hn h𝒜sz hℬsz ⟨A₀, hA₀⟩ ⟨B₀, hB₀⟩ hcross

end PrefixSetDegreeAndCrossIntersecting

/-! ### 3. Disjoint prefix-set degree dichotomy and large-degree prefix family -/

section LargeDegreePrefixFamily

private def tailEmb (n ℓ : ℕ) (hℓn : ℓ ≤ n) : Fin (n - ℓ) ↪ Fin n where
  toFun y := ⟨ℓ + y.val, by omega⟩
  inj' a b hab := Fin.ext (by
    have hval := congrArg Fin.val hab
    dsimp only at hval
    omega)

private def pullTail (n ℓ : ℕ) (hℓn : ℓ ≤ n) (A : Finset (Fin n)) : Finset (Fin (n - ℓ)) :=
  univ.filter fun y ↦ tailEmb n ℓ hℓn y ∈ A

private lemma map_pullTail_eq {n ℓ : ℕ} (hℓn : ℓ ≤ n) (A : Finset (Fin n)) :
    (pullTail n ℓ hℓn A).map (tailEmb n ℓ hℓn) = A \ finInitialSegment n ℓ := by
  ext x
  simp only [pullTail, mem_map, mem_filter, mem_univ, true_and, mem_sdiff, mem_finInitialSegment]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨hy, not_lt.mpr ?_⟩
    change ℓ ≤ ℓ + y.val
    omega
  · rintro ⟨hxA, hxlt⟩
    have hxge : ℓ ≤ x.val := not_lt.mp hxlt
    refine ⟨⟨x.val - ℓ, by omega⟩, ?_, Fin.ext (by
      change ℓ + (x.val - ℓ) = x.val
      omega)⟩
    have heq : tailEmb n ℓ hℓn ⟨x.val - ℓ, by omega⟩ = x :=
      Fin.ext (by change ℓ + (x.val - ℓ) = x.val; omega)
    rwa [heq]

private lemma pullTail_injOn_fiber {n ℓ : ℕ} (hℓn : ℓ ≤ n) (ℱ : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) :
    Set.InjOn (pullTail n ℓ hℓn)
      (({A ∈ ℱ | A ∩ finInitialSegment n ℓ = S} : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))) := by
  intro A₁ hA₁ A₂ hA₂ heq
  have h1 := (mem_filter.mp (mem_coe.mp hA₁)).2
  have h2 := (mem_filter.mp (mem_coe.mp hA₂)).2
  have hsdiff : A₁ \ finInitialSegment n ℓ = A₂ \ finInitialSegment n ℓ := by
    rw [← map_pullTail_eq hℓn A₁, ← map_pullTail_eq hℓn A₂, heq]
  rw [← sdiff_union_inter A₁ (finInitialSegment n ℓ),
    ← sdiff_union_inter A₂ (finInitialSegment n ℓ), h1, h2, hsdiff]

/-- **Disjoint Prefix-Set Degree Dichotomy**: for an `ℓ`-shifted `k`-uniform intersecting family
`ℱ` on `Fin n` with `4 * k + ℓ ≤ n` and disjoint prefix subsets `S₁, S₂ ⊆ finInitialSegment n ℓ`,
at least one of `prefixSetDegree ℓ ℱ S₁` or `prefixSetDegree ℓ ℱ S₂` satisfies the
cross-intersecting degree bound. -/
theorem prefixSetDegree_le_or_le_of_disjoint {n k ℓ : ℕ} (hn : 4 * k + ℓ ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsh : IsLShifted ℓ ℱ)
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    {S₁ S₂ : Finset (Fin n)} (hS₁ : S₁ ⊆ finInitialSegment n ℓ)
    (hS₂ : S₂ ⊆ finInitialSegment n ℓ) (hdisj : Disjoint S₁ S₂) :
    prefixSetDegree ℓ ℱ S₁ ≤
        2 ^ (k - #S₂) * binom (n - ℓ - k + #S₂) ((k : ℤ) - (ℓ : ℤ) + (#S₂ : ℤ) - 1) ∨
      prefixSetDegree ℓ ℱ S₂ ≤
        2 ^ (k - #S₁) * binom (n - ℓ - k + #S₁) ((k : ℤ) - (ℓ : ℤ) + (#S₁ : ℤ) - 1) := by
  by_cases h1 : prefixSetDegree ℓ ℱ S₁ = 0
  · exact Or.inl (h1 ▸ Nat.zero_le _)
  · by_cases h2 : prefixSetDegree ℓ ℱ S₂ = 0
    · exact Or.inr (h2 ▸ Nat.zero_le _)
    · set P := finInitialSegment n ℓ
      set ℱ₁ := {A ∈ ℱ | A ∩ P = S₁}
      set ℱ₂ := {A ∈ ℱ | A ∩ P = S₂}
      have hℓn : ℓ ≤ n := by omega
      have hℱ₁_ne : ℱ₁.Nonempty := card_pos.mp (Nat.pos_of_ne_zero h1)
      have hℱ₂_ne : ℱ₂.Nonempty := card_pos.mp (Nat.pos_of_ne_zero h2)
      obtain ⟨A₀, hA₀⟩ := hℱ₁_ne
      obtain ⟨B₀, hB₀⟩ := hℱ₂_ne
      have hA₀ℱ : A₀ ∈ ℱ := (mem_filter.mp hA₀).1
      have hk1 : 1 ≤ k := by
        have hAne : A₀.Nonempty := nonempty_iff_ne_empty.mpr (hint.ne_bot hA₀ℱ)
        have hpos : 0 < #A₀ := card_pos.mpr hAne
        rw [hsz hA₀ℱ] at hpos
        exact hpos
      have hS₁k : #S₁ ≤ k := by
        rw [← (mem_filter.mp hA₀).2]
        exact (card_le_card inter_subset_left).trans_eq (hsz hA₀ℱ)
      have hS₂k : #S₂ ≤ k := by
        rw [← (mem_filter.mp hB₀).2]
        exact (card_le_card inter_subset_left).trans_eq (hsz (mem_filter.mp hB₀).1)
      have hS₁S₂ : #S₁ + #S₂ ≤ ℓ := by
        rw [← card_union_of_disjoint hdisj]
        exact (card_le_card (union_subset hS₁ hS₂)).trans_eq (card_finInitialSegment_of_le hℓn)
      set a := k - #S₁
      set b := k - #S₂
      set t := ℓ + 1 - #S₁ - #S₂
      set 𝒜 : Finset (Finset (Fin (n - ℓ))) := ℱ₁.image (pullTail n ℓ hℓn)
      set ℬ : Finset (Finset (Fin (n - ℓ))) := ℱ₂.image (pullTail n ℓ hℓn)
      have h𝒜card : #𝒜 = prefixSetDegree ℓ ℱ S₁ := by
        rw [prefixSetDegree_def]
        exact card_image_of_injOn (pullTail_injOn_fiber hℓn ℱ S₁)
      have h𝒜sz : (𝒜 : Set (Finset (Fin (n - ℓ)))).Sized a := by
        intro X hX
        rcases mem_image.mp (mem_coe.mp hX) with ⟨A, hA, rfl⟩
        rcases mem_filter.mp hA with ⟨hAℱ, hAP⟩
        have hsp := card_inter_add_card_sdiff A P
        rw [hAP, hsz hAℱ, ← map_pullTail_eq hℓn A, card_map] at hsp
        omega
      have hℬsz : (ℬ : Set (Finset (Fin (n - ℓ)))).Sized b := by
        intro Y hY
        rcases mem_image.mp (mem_coe.mp hY) with ⟨B, hB, rfl⟩
        rcases mem_filter.mp hB with ⟨hBℱ, hBP⟩
        have hsp := card_inter_add_card_sdiff B P
        rw [hBP, hsz hBℱ, ← map_pullTail_eq hℓn B, card_map] at hsp
        omega
      have hcross : IsTCrossIntersecting t (𝒜 : Set (Finset (Fin (n - ℓ))))
          (ℬ : Set (Finset (Fin (n - ℓ)))) := by
        intro X hX Y hY
        rcases mem_image.mp (mem_coe.mp hX) with ⟨A, hA, rfl⟩
        rcases mem_image.mp (mem_coe.mp hY) with ⟨B, hB, rfl⟩
        rcases mem_filter.mp hA with ⟨hAℱ, hAP⟩
        rcases mem_filter.mp hB with ⟨hBℱ, hBP⟩
        have hABP : A ∩ B ∩ P = ∅ := by
          ext x
          simp only [mem_inter, notMem_empty, iff_false]
          rintro ⟨⟨hxA, hxB⟩, hxP⟩
          exact disjoint_left.mp hdisj (hAP ▸ mem_inter.mpr ⟨hxA, hxP⟩)
            (hBP ▸ mem_inter.mpr ⟨hxB, hxP⟩)
        have hlow := le_card_inter_add_of_disjoint_prefix hsh hint hAℱ hBℱ hABP
        have hinter_eq : (A \ P) ∩ (B \ P) = A ∩ B := by
          ext x
          have hnot := Finset.ext_iff.mp hABP x
          simp only [mem_inter, mem_sdiff, notMem_empty, iff_false] at hnot ⊢
          tauto
        have hmap_inter : ((pullTail n ℓ hℓn A) ∩ (pullTail n ℓ hℓn B)).map (tailEmb n ℓ hℓn) =
            (A \ P) ∩ (B \ P) := by
          rw [map_inter, map_pullTail_eq, map_pullTail_eq]
        have hcard_inter : #(pullTail n ℓ hℓn A ∩ pullTail n ℓ hℓn B) = #(A ∩ B) := by
          rw [← card_map (tailEmb n ℓ hℓn), hmap_inter, hinter_eq]
        rw [hAP, hBP] at hlow
        omega
      have h𝒜ne' : 𝒜.Nonempty := ⟨_, mem_image_of_mem _ hA₀⟩
      have hℬne' : ℬ.Nonempty := ⟨_, mem_image_of_mem _ hB₀⟩
      have hbound := (card_le_of_isTCrossIntersecting (by omega : 3 * max a b < n - ℓ)
        h𝒜sz hℬsz h𝒜ne' hℬne' hcross).1
      rw [h𝒜card] at hbound
      have hn_eq : (n - ℓ) - b = n - ℓ - k + #S₂ := by omega
      have hr_eq : (a : ℤ) - (t : ℤ) = (k : ℤ) - (ℓ : ℤ) + (#S₂ : ℤ) - 1 := by omega
      rw [hn_eq, hr_eq] at hbound
      exact Or.inl hbound

/-- The family $\mathcal{G} = \{S \subseteq [\ell] \mid |S| \le m,\, d_S(\mathcal{F}) \ge
2^{k-m} \binom{n - k - \ell + m}{k - \ell + m}\}$ where $m = \lfloor (\ell - 1) / 2 \rfloor$. -/
@[expose]
def largeDegreePrefixFamily {n : ℕ} (k ℓ : ℕ) (ℱ : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  (finInitialSegment n ℓ).powerset.filter fun S ↦
    #S ≤ (ℓ - 1) / 2 ∧
      2 ^ (k - (ℓ - 1) / 2) *
          binom (n - k - ℓ + (ℓ - 1) / 2) ((k : ℤ) - (ℓ : ℤ) + (((ℓ - 1) / 2 : ℕ) : ℤ)) ≤
        prefixSetDegree ℓ ℱ S

/-- Definitional unfolding of `largeDegreePrefixFamily`. -/
theorem largeDegreePrefixFamily_def {n : ℕ} (k ℓ : ℕ) (ℱ : Finset (Finset (Fin n))) :
    largeDegreePrefixFamily k ℓ ℱ =
      (finInitialSegment n ℓ).powerset.filter fun S ↦
        #S ≤ (ℓ - 1) / 2 ∧
          2 ^ (k - (ℓ - 1) / 2) *
              binom (n - k - ℓ + (ℓ - 1) / 2)
                ((k : ℤ) - (ℓ : ℤ) + (((ℓ - 1) / 2 : ℕ) : ℤ)) ≤
            prefixSetDegree ℓ ℱ S := rfl

@[simp, grind =]
theorem mem_largeDegreePrefixFamily {n k ℓ : ℕ} {ℱ : Finset (Finset (Fin n))}
    {S : Finset (Fin n)} :
    S ∈ largeDegreePrefixFamily k ℓ ℱ ↔
      S ⊆ finInitialSegment n ℓ ∧ #S ≤ (ℓ - 1) / 2 ∧
        2 ^ (k - (ℓ - 1) / 2) *
            binom (n - k - ℓ + (ℓ - 1) / 2) ((k : ℤ) - (ℓ : ℤ) + (((ℓ - 1) / 2 : ℕ) : ℤ)) ≤
          prefixSetDegree ℓ ℱ S := by
  simp [largeDegreePrefixFamily_def]

private lemma binom_threshold_mono_step {n k ℓ j : ℕ} (hn : 4 * k + ℓ ≤ n) (hj : j + 1 ≤ k) :
    2 ^ (k - j) * binom (n - k - ℓ + j) ((k : ℤ) - (ℓ : ℤ) + (j : ℤ) - 1) ≤
      2 ^ (k - (j + 1)) *
        binom (n - k - ℓ + (j + 1)) ((k : ℤ) - (ℓ : ℤ) + ((j + 1 : ℕ) : ℤ) - 1) := by
  by_cases hr : (k : ℤ) - (ℓ : ℤ) + (j : ℤ) - 1 < 0
  · rw [binom_of_neg hr, mul_zero]
    exact Nat.zero_le _
  · set r := ((k : ℤ) - (ℓ : ℤ) + (j : ℤ) - 1).toNat
    set N := n - k - ℓ + j
    have hr_cast : (k : ℤ) - (ℓ : ℤ) + (j : ℤ) - 1 = (r : ℤ) := by omega
    have hr1_cast : (k : ℤ) - (ℓ : ℤ) + ((j + 1 : ℕ) : ℤ) - 1 = ((r + 1 : ℕ) : ℤ) := by omega
    have hN_eq : n - k - ℓ + (j + 1) = N + 1 := by omega
    have hpow : 2 ^ (k - j) = 2 ^ (k - (j + 1)) * 2 := by
      rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ]
    rw [hr_cast, hr1_cast, hN_eq, binom_natCast, binom_natCast, hpow, mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have habs := Nat.add_one_mul_choose_eq N r
    have h2r : 2 * (r + 1) ≤ N + 1 := by omega
    have hmul : (r + 1) * (2 * N.choose r) ≤ (r + 1) * (N + 1).choose (r + 1) := by
      calc
        (r + 1) * (2 * N.choose r) = (2 * (r + 1)) * N.choose r := by ring
        _ ≤ (N + 1) * N.choose r := Nat.mul_le_mul_right _ h2r
        _ = (N + 1).choose (r + 1) * (r + 1) := habs
        _ = (r + 1) * (N + 1).choose (r + 1) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos r)

private lemma binom_threshold_mono {n k ℓ j m : ℕ} (hn : 4 * k + ℓ ≤ n) (hjm : j ≤ m)
    (hm : m ≤ k) :
    2 ^ (k - j) * binom (n - k - ℓ + j) ((k : ℤ) - (ℓ : ℤ) + (j : ℤ) - 1) ≤
      2 ^ (k - m) * binom (n - k - ℓ + m) ((k : ℤ) - (ℓ : ℤ) + (m : ℤ) - 1) := by
  induction hjm with
  | refl => exact le_rfl
  | @step m' _ ih =>
    exact (ih (by omega)).trans (binom_threshold_mono_step hn (by omega))

private lemma binom_threshold_lt_binom {n k ℓ m : ℕ} (hn : 4 * k + ℓ ≤ n) (hℓ : ℓ ≤ k + m)
    (hmℓ : 2 * m ≤ ℓ) :
    2 ^ (k - m) * binom (n - k - ℓ + m) ((k : ℤ) - (ℓ : ℤ) + (m : ℤ) - 1) <
      2 ^ (k - m) * binom (n - k - ℓ + m) ((k : ℤ) - (ℓ : ℤ) + (m : ℤ)) := by
  refine Nat.mul_lt_mul_of_pos_left ?_ (pow_pos (by omega) _)
  set N := n - k - ℓ + m
  set r := ((k : ℤ) - (ℓ : ℤ) + (m : ℤ)).toNat
  have hr_cast : (k : ℤ) - (ℓ : ℤ) + (m : ℤ) = (r : ℤ) := by omega
  rw [hr_cast]
  rcases r with _ | r
  · rw [show ((0 : ℕ) : ℤ) - 1 = -1 by rfl, binom_of_neg (by omega),
      show ((0 : ℕ) : ℤ) = (0 : ℤ) by rfl, binom_zero_right]
    exact Nat.zero_lt_one
  · have hr1_cast : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
    rw [hr1_cast, binom_natCast, binom_natCast]
    have hrN : r ≤ N := by omega
    have hstep := Nat.choose_succ_right_eq N r
    have hpos : 0 < N.choose r := Nat.choose_pos hrN
    have hgt : r + 1 < N - r := by omega
    have hmul : (r + 1) * N.choose r < (r + 1) * N.choose (r + 1) := by
      calc
        (r + 1) * N.choose r < (N - r) * N.choose r := Nat.mul_lt_mul_of_pos_right hgt hpos
        _ = N.choose r * (N - r) := by ring
        _ = N.choose (r + 1) * (r + 1) := hstep.symm
        _ = (r + 1) * N.choose (r + 1) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Large-Degree Prefix Family Is Intersecting** (sharp repaired form): if `4 * k + ℓ ≤ n`,
`ℓ ≤ k + (ℓ - 1) / 2`, and `ℱ` is an `ℓ`-shifted `k`-uniform intersecting family on `Fin n`, then
`largeDegreePrefixFamily k ℓ ℱ` is intersecting. -/
theorem intersecting_largeDegreePrefixFamily {n k ℓ : ℕ} (hn : 4 * k + ℓ ≤ n)
    (hℓ : ℓ ≤ k + (ℓ - 1) / 2) {ℱ : Finset (Finset (Fin n))} (hsh : IsLShifted ℓ ℱ)
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting) :
    ((largeDegreePrefixFamily k ℓ ℱ : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))).Intersecting := by
  intro S₁ hS₁ S₂ hS₂ hdisj
  rcases mem_largeDegreePrefixFamily.mp (mem_coe.mp hS₁) with ⟨hS₁P, hS₁m, hS₁deg⟩
  rcases mem_largeDegreePrefixFamily.mp (mem_coe.mp hS₂) with ⟨hS₂P, hS₂m, hS₂deg⟩
  set m := (ℓ - 1) / 2
  have hmℓ : 2 * m ≤ ℓ := by omega
  have hmk : m ≤ k := by omega
  have hneq : n - ℓ - k + #S₂ = n - k - ℓ + #S₂ := by omega
  have hneq' : n - ℓ - k + #S₁ = n - k - ℓ + #S₁ := by omega
  rcases prefixSetDegree_le_or_le_of_disjoint hn hsh hsz hint hS₁P hS₂P hdisj with hle₁ | hle₂
  · rw [hneq] at hle₁
    have hmono := binom_threshold_mono hn hS₂m hmk
    have hlt := binom_threshold_lt_binom hn hℓ hmℓ
    omega
  · rw [hneq'] at hle₂
    have hmono := binom_threshold_mono hn hS₁m hmk
    have hlt := binom_threshold_lt_binom hn hℓ hmℓ
    omega

/-- **Large-Degree Prefix Family Is Intersecting** (range `1 ≤ ℓ` and `ℓ < 2 * k`): convenience
specialization of `intersecting_largeDegreePrefixFamily`. -/
theorem intersecting_largeDegreePrefixFamily_of_lt_two_mul {n k ℓ : ℕ} (hn : 4 * k + ℓ ≤ n)
    (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ < 2 * k) {ℱ : Finset (Finset (Fin n))} (hsh : IsLShifted ℓ ℱ)
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting) :
    ((largeDegreePrefixFamily k ℓ ℱ : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))).Intersecting :=
  intersecting_largeDegreePrefixFamily hn (by omega) hsh hsz hint

/-- **Counterexample to the Unconstrained Large-Degree Prefix Family Corollary**: for every
`2 ≤ k`, `2 * k ≤ ℓ`, and `4 * k + ℓ ≤ n`, the `k`-uniform `1`-star `oneStarFamily n k ⟨0, _⟩`
is `ℓ`-shifted, `k`-uniform, intersecting, and nonempty, yet `largeDegreePrefixFamily k ℓ ℱ`
contains the disjoint singletons `{⟨1, _⟩}` and `{⟨2, _⟩}` (because `(k : ℤ) - ℓ + (ℓ - 1) / 2 < 0`
makes the binomial threshold vanish). -/
theorem counterexample_largeDegreePrefixFamily {n k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 2 * k ≤ ℓ)
    (hn : 4 * k + ℓ ≤ n) :
    let c : Fin n := ⟨0, by omega⟩
    let ℱ := oneStarFamily n k c
    IsLShifted ℓ ℱ ∧
      (ℱ : Set (Finset (Fin n))).Sized k ∧
      (ℱ : Set (Finset (Fin n))).Intersecting ∧
      ℱ.Nonempty ∧
      ¬ ((largeDegreePrefixFamily k ℓ ℱ : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))).Intersecting := by
  intro c ℱ
  have hsh : IsLShifted ℓ ℱ := by
    intro i j hi hj
    rw [shiftFamily_def]
    ext B
    simp only [mem_image]
    constructor
    · rintro ⟨A, hA, rfl⟩
      rw [mem_oneStarFamily] at hA ⊢
      rcases hA with ⟨hAk, hcA⟩
      rw [shiftSet_def]
      split_ifs with hcond
      · have hic : i ≠ c := fun h ↦ hi (h ▸ mem_finInitialSegment.mpr (by
          change (0 : ℕ) < ℓ; omega))
        refine ⟨?_, ?_⟩
        · rw [card_insert_of_notMem (mt mem_of_mem_erase hcond.2.1),
            card_erase_of_mem hcond.1, hAk]
          omega
        · exact mem_insert_of_mem (mem_erase.mpr ⟨hic.symm, hcA⟩)
      · exact ⟨hAk, hcA⟩
    · intro hB
      rw [mem_oneStarFamily] at hB
      rcases hB with ⟨hBk, hcB⟩
      refine ⟨B, mem_oneStarFamily.mpr ⟨hBk, hcB⟩, ?_⟩
      rw [shiftSet_def, ite_eq_right_iff]
      rintro ⟨hiB, hjB, hnot⟩
      exfalso
      apply hnot
      have hic : i ≠ c := fun h ↦ hi (h ▸ mem_finInitialSegment.mpr (by
        change (0 : ℕ) < ℓ; omega))
      rw [mem_oneStarFamily]
      refine ⟨?_, mem_insert_of_mem (mem_erase.mpr ⟨hic.symm, hcB⟩)⟩
      rw [card_insert_of_notMem (mt mem_of_mem_erase hjB), card_erase_of_mem hiB, hBk]
      omega
  have hne : ℱ.Nonempty := by
    refine ⟨finInitialSegment n k, mem_oneStarFamily.mpr ⟨?_, ?_⟩⟩
    · exact card_finInitialSegment_of_le (by omega)
    · rw [mem_finInitialSegment]
      change 0 < k
      omega
  refine ⟨hsh, sized_oneStarFamily n k c, intersecting_oneStarFamily n k c, hne, ?_⟩
  intro hint
  have hm_ge : 1 ≤ (ℓ - 1) / 2 := by omega
  have hneg : (k : ℤ) - (ℓ : ℤ) + (((ℓ - 1) / 2 : ℕ) : ℤ) < 0 := by omega
  set S₁ : Finset (Fin n) := {⟨1, by omega⟩}
  set S₂ : Finset (Fin n) := {⟨2, by omega⟩}
  have hS₁mem : S₁ ∈ largeDegreePrefixFamily k ℓ ℱ := by
    rw [mem_largeDegreePrefixFamily, binom_of_neg hneg, mul_zero]
    refine ⟨?_, ?_, Nat.zero_le _⟩
    · intro x hx
      rw [mem_singleton.mp hx, mem_finInitialSegment]
      change 1 < ℓ
      omega
    · rw [card_singleton]
      exact hm_ge
  have hS₂mem : S₂ ∈ largeDegreePrefixFamily k ℓ ℱ := by
    rw [mem_largeDegreePrefixFamily, binom_of_neg hneg, mul_zero]
    refine ⟨?_, ?_, Nat.zero_le _⟩
    · intro x hx
      rw [mem_singleton.mp hx, mem_finInitialSegment]
      change 2 < ℓ
      omega
    · rw [card_singleton]
      exact hm_ge
  have hdisj : Disjoint S₁ S₂ := by
    rw [disjoint_singleton]
    intro h
    have hval := congrArg Fin.val h
    change 1 = 2 at hval
    omega
  exact hint hS₁mem hS₂mem hdisj

end LargeDegreePrefixFamily

/-! ### 4. Frankl–Wang generalized Hilton–Milner extremal family -/

section FranklWangExtremalFamily

/-- The Frankl–Wang generalized Hilton–Milner $k$-uniform intersecting family on `Fin n` (for
`1 ≤ n`), consisting of all $k$-subsets of `Fin n` that either contain `0` and meet
$E = \{1, \dots, \ell\} = [\ell + 1] \setminus \{0\}$, or contain $E$; totalized to `∅` when
`n = 0`. -/
@[expose] def franklWangExtremalFamily (n k ℓ : ℕ) : Finset (Finset (Fin n)) :=
  if hn : 1 ≤ n then
    let c : Fin n := ⟨0, hn⟩
    let E : Finset (Fin n) := (finInitialSegment n (ℓ + 1)).erase c
    ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
      (c ∈ A ∧ ¬ Disjoint A E) ∨ E ⊆ A
  else ∅

/-- Definitional unfolding of `franklWangExtremalFamily`. -/
theorem franklWangExtremalFamily_def (n k ℓ : ℕ) :
    franklWangExtremalFamily n k ℓ =
      if hn : 1 ≤ n then
        let c : Fin n := ⟨0, hn⟩
        let E : Finset (Fin n) := (finInitialSegment n (ℓ + 1)).erase c
        ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
          (c ∈ A ∧ ¬ Disjoint A E) ∨ E ⊆ A
      else ∅ := rfl

@[simp]
theorem franklWangExtremalFamily_zero_left (k ℓ : ℕ) :
    franklWangExtremalFamily 0 k ℓ = ∅ := by
  simp [franklWangExtremalFamily_def]

/-- At `ℓ = k` (when `k + 1 ≤ n`), `franklWangExtremalFamily n k k` coincides with
`hiltonMilnerExample n k`. -/
theorem franklWangExtremalFamily_eq_hiltonMilnerExample {n k : ℕ} (hn : k + 1 ≤ n) :
    franklWangExtremalFamily n k k = hiltonMilnerExample n k := by
  have hn1 : 1 ≤ n := by omega
  set c : Fin n := ⟨0, hn1⟩
  set E : Finset (Fin n) := (finInitialSegment n (k + 1)).erase c
  have hE_card : #E = k := by
    rw [card_erase_of_mem (mem_finInitialSegment.mpr (Nat.zero_lt_succ k)),
      card_finInitialSegment_of_le hn]
    omega
  rw [franklWangExtremalFamily_def, dite_eq_left hn1,
    hiltonMilnerExample_eq_hiltonMilnerFamily hn, hiltonMilnerFamily_def, hE_card]
  ext A
  simp only [mem_filter, mem_powersetCard_univ, mem_insert]
  constructor
  · rintro ⟨hAk, (hcA | hEA)⟩
    · exact Or.inr ⟨hAk, hcA⟩
    · exact Or.inl (eq_of_subset_of_card_le hEA (by rw [hAk, hE_card])).symm
  · rintro (rfl | ⟨hAk, hcA⟩)
    · exact ⟨hE_card, Or.inr Subset.rfl⟩
    · exact ⟨hAk, Or.inl hcA⟩

/-- Every `franklWangExtremalFamily n k ℓ` is `k`-uniform (`Set.Sized k`). -/
theorem sized_franklWangExtremalFamily (n k ℓ : ℕ) :
    ((franklWangExtremalFamily n k ℓ : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))).Sized k := by
  rw [franklWangExtremalFamily_def]
  split_ifs
  · intro A hA
    exact mem_powersetCard_univ.mp (mem_filter.mp (mem_coe.mp hA)).1
  · intro A hA
    simp at hA

/-- When `1 ≤ ℓ` and `ℓ + 1 ≤ n`, `franklWangExtremalFamily n k ℓ` is intersecting
(`Set.Intersecting`). -/
theorem intersecting_franklWangExtremalFamily {n k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : ℓ + 1 ≤ n) :
    ((franklWangExtremalFamily n k ℓ : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))).Intersecting := by
  have hn1 : 1 ≤ n := by omega
  rw [franklWangExtremalFamily_def, dite_eq_left hn1]
  set c : Fin n := ⟨0, hn1⟩
  set E : Finset (Fin n) := (finInitialSegment n (ℓ + 1)).erase c
  have hE_ne : E.Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_finInitialSegment.mpr (Nat.zero_lt_succ ℓ)),
      card_finInitialSegment_of_le hn]
    omega
  intro A hA B hB
  rcases (mem_filter.mp (mem_coe.mp hA)).2 with ⟨hcA, hAE⟩ | hEA <;>
    rcases (mem_filter.mp (mem_coe.mp hB)).2 with ⟨hcB, hBE⟩ | hEB
  · exact not_disjoint_iff.mpr ⟨c, hcA, hcB⟩
  · exact fun hd ↦ hAE (hd.mono_right hEB)
  · exact fun hd ↦ hBE (hd.symm.mono_right hEA)
  · obtain ⟨x, hx⟩ := hE_ne
    exact not_disjoint_iff.mpr ⟨x, hEA hx, hEB hx⟩

private lemma elemDegree_franklWangExtremalFamily_of_mem_erase {n k ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hℓk : ℓ ≤ k) (hn : ℓ + 1 ≤ n) {x : Fin n}
    (hx : x ∈ (finInitialSegment n (ℓ + 1)).erase ⟨0, by omega⟩) :
    elemDegree (franklWangExtremalFamily n k ℓ) x =
      (n - 2).choose (k - 2) + (n - ℓ - 1).choose (k - ℓ) := by
  have hn1 : 1 ≤ n := by omega
  set c : Fin n := ⟨0, hn1⟩
  set E : Finset (Fin n) := (finInitialSegment n (ℓ + 1)).erase c
  have hxc : x ≠ c := (mem_erase.mp hx).1
  have hxE : x ∈ E := hx
  have hcE : c ∉ E := notMem_erase c _
  have hE_card : #E = ℓ := by
    rw [card_erase_of_mem (mem_finInitialSegment.mpr (Nat.zero_lt_succ ℓ)),
      card_finInitialSegment_of_le hn]
    omega
  rw [elemDegree_def, franklWangExtremalFamily_def, dite_eq_left hn1]
  set 𝒮₁ := ((univ : Finset (Fin n)).powersetCard k).filter ({c, x} ⊆ ·)
  set 𝒮₂ := ((univ.erase c : Finset (Fin n)).powersetCard k).filter (E ⊆ ·)
  have hpart :
      {A ∈ ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
        (c ∈ A ∧ ¬ Disjoint A E) ∨ E ⊆ A | x ∈ A} = 𝒮₁ ∪ 𝒮₂ := by
    ext A
    simp only [𝒮₁, 𝒮₂, mem_filter, mem_union, mem_powersetCard, subset_univ, true_and,
      insert_subset_iff, singleton_subset_iff]
    constructor
    · rintro ⟨⟨hAk, (⟨hcA, _⟩ | hEA)⟩, hxA⟩
      · exact Or.inl ⟨hAk, hcA, hxA⟩
      · by_cases hcA : c ∈ A
        · exact Or.inl ⟨hAk, hcA, hxA⟩
        · exact Or.inr ⟨⟨subset_erase.mpr ⟨subset_univ A, hcA⟩, hAk⟩, hEA⟩
    · rintro (⟨hAk, hcA, hxA⟩ | ⟨⟨hAc, hAk⟩, hEA⟩)
      · exact ⟨⟨hAk, Or.inl ⟨hcA, not_disjoint_iff.mpr ⟨x, hxA, hxE⟩⟩⟩, hxA⟩
      · exact ⟨⟨hAk, Or.inr hEA⟩, hEA hxE⟩
  have hdisj : Disjoint 𝒮₁ 𝒮₂ := by
    rw [disjoint_left]
    intro A hA₁ hA₂
    have hcA : c ∈ A := (insert_subset_iff.mp (mem_filter.mp hA₁).2).1
    have hAc : A ⊆ univ.erase c := (mem_powersetCard.mp (mem_filter.mp hA₂).1).1
    exact (mem_erase.mp (hAc hcA)).1 rfl
  have hcard₁ : #𝒮₁ = (n - 2).choose (k - 2) := by
    rw [Johnson.card_powersetCard_filter_subset (subset_univ {c, x}) k,
      card_pair hxc.symm, card_univ, Fintype.card_fin, ite_eq_left (by omega : 2 ≤ k)]
  have hcard₂ : #𝒮₂ = (n - ℓ - 1).choose (k - ℓ) := by
    have hEU : E ⊆ univ.erase c := subset_erase.mpr ⟨subset_univ E, hcE⟩
    rw [Johnson.card_powersetCard_filter_subset hEU k, hE_card, card_erase_of_mem (mem_univ c),
      card_univ, Fintype.card_fin, ite_eq_left hℓk, show n - 1 - ℓ = n - ℓ - 1 by omega]
  rw [hpart, card_union_of_disjoint hdisj, hcard₁, hcard₂]

private lemma elemDegree_franklWangExtremalFamily_le_of_notMem {n k ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hℓk : ℓ ≤ k) (hn : ℓ + 1 ≤ n) {z : Fin n} (hz : z ∉ finInitialSegment n (ℓ + 1)) :
    elemDegree (franklWangExtremalFamily n k ℓ) z ≤
      (n - 2).choose (k - 2) + (n - ℓ - 1).choose (k - ℓ) := by
  have hn1 : 1 ≤ n := by omega
  set c : Fin n := ⟨0, hn1⟩
  set P := finInitialSegment n (ℓ + 1)
  set E := P.erase c
  have hcP : c ∈ P := mem_finInitialSegment.mpr (Nat.zero_lt_succ ℓ)
  have hzc : z ≠ c := fun h ↦ hz (h ▸ hcP)
  have hzE : z ∉ E := fun h ↦ hz (mem_of_mem_erase h)
  have hcE : c ∉ E := notMem_erase c P
  have hE_card : #E = ℓ := by
    rw [card_erase_of_mem hcP, card_finInitialSegment_of_le hn]
    omega
  rw [elemDegree_def, franklWangExtremalFamily_def, dite_eq_left hn1]
  set 𝒮₁ := ((univ : Finset (Fin n)).powersetCard k).filter ({c, z} ⊆ ·)
  set 𝒮₂ := ((univ.erase c : Finset (Fin n)).powersetCard k).filter (insert z E ⊆ ·)
  have hsub :
      {A ∈ ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
        (c ∈ A ∧ ¬ Disjoint A E) ∨ E ⊆ A | z ∈ A} ⊆ 𝒮₁ ∪ 𝒮₂ := by
    intro A hA
    rcases mem_filter.mp hA with ⟨hAf, hzA⟩
    rcases mem_filter.mp hAf with ⟨hAk, (⟨hcA, _⟩ | hEA)⟩
    · exact mem_union_left _ (mem_filter.mpr
        ⟨hAk, insert_subset_iff.mpr ⟨hcA, singleton_subset_iff.mpr hzA⟩⟩)
    · by_cases hcA : c ∈ A
      · exact mem_union_left _ (mem_filter.mpr
          ⟨hAk, insert_subset_iff.mpr ⟨hcA, singleton_subset_iff.mpr hzA⟩⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨subset_erase.mpr ⟨subset_univ A, hcA⟩, mem_powersetCard_univ.mp hAk⟩,
          insert_subset_iff.mpr ⟨hzA, hEA⟩⟩)
  have hcard₁ : #𝒮₁ = (n - 2).choose (k - 2) := by
    rw [Johnson.card_powersetCard_filter_subset (subset_univ {c, z}) k,
      card_pair hzc.symm, card_univ, Fintype.card_fin, ite_eq_left (by omega : 2 ≤ k)]
  have hcard₂ : #𝒮₂ ≤ (n - ℓ - 1).choose (k - ℓ) := by
    have hzEU : insert z E ⊆ univ.erase c :=
      insert_subset_iff.mpr ⟨mem_erase.mpr ⟨hzc, mem_univ z⟩, subset_erase.mpr ⟨subset_univ E, hcE⟩⟩
    rw [Johnson.card_powersetCard_filter_subset hzEU k, card_insert_of_notMem hzE, hE_card,
      card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin]
    split_ifs with hℓ1
    · have hzn : ℓ + 2 ≤ n := by
        have hzge : ℓ + 1 ≤ z.val := not_lt.mp (mt mem_finInitialSegment.mpr hz)
        have hzlt : z.val < n := z.isLt
        omega
      rw [show n - 1 - (ℓ + 1) = n - ℓ - 2 by omega, show k - (ℓ + 1) = k - ℓ - 1 by omega]
      have hp := Nat.choose_succ_succ (n - ℓ - 2) (k - ℓ - 1)
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - ℓ - 2 + 1 = n - ℓ - 1 by omega,
        show k - ℓ - 1 + 1 = k - ℓ by omega] at hp
      exact le_trans (Nat.le_add_right _ _) hp.symm.le
    · exact Nat.zero_le _
  exact (card_le_card hsub).trans ((card_union_le 𝒮₁ 𝒮₂).trans (Nat.add_le_add hcard₁.le hcard₂))

private lemma choose_sub_le_choose_sub_three {n k ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hn : ℓ + 1 ≤ n) :
    (n - ℓ - 1).choose (k - ℓ) ≤ (n - 3).choose (k - 2) := by
  by_cases hkn : k ≤ n - 1
  · set d := n - k - 1
    have h1 : n - ℓ - 1 = d + (k - ℓ) := by omega
    have h2 : n - 3 = d + (k - 2) := by omega
    rw [h1, h2]
    have hmono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → (d + r₁).choose r₁ ≤ (d + r₂).choose r₂ := by
      intro r₁ r₂ hr
      induction hr with
      | refl => exact le_rfl
      | step _ ih =>
        rw [Nat.add_succ, Nat.choose_succ_succ]
        exact ih.trans (Nat.le_add_right _ _)
    exact hmono (k - ℓ) (k - 2) (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private lemma choose_add_choose_le_elemDegree_franklWangExtremalFamily_zero {n k ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓk : ℓ ≤ k) (hn : ℓ + 1 ≤ n) :
    (n - 2).choose (k - 2) + (n - ℓ - 1).choose (k - ℓ) ≤
      elemDegree (franklWangExtremalFamily n k ℓ) ⟨0, by omega⟩ := by
  have hn1 : 1 ≤ n := by omega
  set c : Fin n := ⟨0, hn1⟩
  set P := finInitialSegment n (ℓ + 1)
  set E := P.erase c
  set x₀ : Fin n := ⟨1, by omega⟩
  set y₀ : Fin n := ⟨2, by omega⟩
  have hx₀c : x₀ ≠ c := fun h ↦ by have hval := congrArg Fin.val h; change 1 = 0 at hval; omega
  have hy₀c : y₀ ≠ c := fun h ↦ by have hval := congrArg Fin.val h; change 2 = 0 at hval; omega
  have hx₀y₀ : x₀ ≠ y₀ := fun h ↦ by have hval := congrArg Fin.val h; change 1 = 2 at hval; omega
  have hx₀E : x₀ ∈ E := mem_erase.mpr ⟨hx₀c, mem_finInitialSegment.mpr (by
    change 1 < ℓ + 1; omega)⟩
  have hy₀E : y₀ ∈ E := mem_erase.mpr ⟨hy₀c, mem_finInitialSegment.mpr (by
    change 2 < ℓ + 1; omega)⟩
  rw [elemDegree_def, franklWangExtremalFamily_def, dite_eq_left hn1]
  set 𝒮₁ := ((univ : Finset (Fin n)).powersetCard k).filter ({c, x₀} ⊆ ·)
  set 𝒮₂ := ((univ.erase x₀ : Finset (Fin n)).powersetCard k).filter ({c, y₀} ⊆ ·)
  have hdisj : Disjoint 𝒮₁ 𝒮₂ := by
    rw [disjoint_left]
    intro A hA₁ hA₂
    have hx₀A : x₀ ∈ A := (insert_subset_iff.mp (mem_filter.mp hA₁).2).2 (mem_singleton_self x₀)
    have hAx₀ : A ⊆ univ.erase x₀ := (mem_powersetCard.mp (mem_filter.mp hA₂).1).1
    exact (mem_erase.mp (hAx₀ hx₀A)).1 rfl
  have hsub : 𝒮₁ ∪ 𝒮₂ ⊆
      {A ∈ ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
        (c ∈ A ∧ ¬ Disjoint A E) ∨ E ⊆ A | c ∈ A} := by
    intro A hA
    rcases mem_union.mp hA with hA₁ | hA₂
    · rcases mem_filter.mp hA₁ with ⟨hAk, hcx⟩
      rcases insert_subset_iff.mp hcx with ⟨hcA, hxA⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hAk,
        Or.inl ⟨hcA, not_disjoint_iff.mpr ⟨x₀, singleton_subset_iff.mp hxA, hx₀E⟩⟩⟩, hcA⟩
    · rcases mem_filter.mp hA₂ with ⟨hAk, hcy⟩
      rcases insert_subset_iff.mp hcy with ⟨hcA, hyA⟩
      have hAk' : A ∈ (univ : Finset (Fin n)).powersetCard k :=
        mem_powersetCard_univ.mpr (mem_powersetCard.mp hAk).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hAk',
        Or.inl ⟨hcA, not_disjoint_iff.mpr ⟨y₀, singleton_subset_iff.mp hyA, hy₀E⟩⟩⟩, hcA⟩
  have hcard₁ : #𝒮₁ = (n - 2).choose (k - 2) := by
    rw [Johnson.card_powersetCard_filter_subset (subset_univ {c, x₀}) k,
      card_pair hx₀c.symm, card_univ, Fintype.card_fin, ite_eq_left (by omega : 2 ≤ k)]
  have hcard₂ : #𝒮₂ = (n - 3).choose (k - 2) := by
    have hcyU : ({c, y₀} : Finset (Fin n)) ⊆ univ.erase x₀ :=
      insert_subset_iff.mpr ⟨mem_erase.mpr ⟨hx₀c.symm, mem_univ c⟩,
        singleton_subset_iff.mpr (mem_erase.mpr ⟨hx₀y₀.symm, mem_univ y₀⟩)⟩
    rw [Johnson.card_powersetCard_filter_subset hcyU k, card_pair hy₀c.symm,
      card_erase_of_mem (mem_univ x₀), card_univ, Fintype.card_fin,
      ite_eq_left (by omega : 2 ≤ k), show n - 1 - 2 = n - 3 by omega]
  have hle3 : (n - ℓ - 1).choose (k - ℓ) ≤ (n - 3).choose (k - 2) :=
    choose_sub_le_choose_sub_three hℓ hℓk hn
  calc
    (n - 2).choose (k - 2) + (n - ℓ - 1).choose (k - ℓ)
        ≤ #𝒮₁ + #𝒮₂ := by omega
    _ = #(𝒮₁ ∪ 𝒮₂) := (card_union_of_disjoint hdisj).symm
    _ ≤ #{A ∈ ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
          (c ∈ A ∧ ¬ Disjoint A E) ∨ E ⊆ A | c ∈ A} := card_le_card hsub

/-- **Degrees $2$ through $\ell + 1$ of the Frankl–Wang Extremal Family**: for `2 ≤ ℓ`, `ℓ ≤ k`,
`ℓ + 1 ≤ n`, and every `j` with `2 ≤ j ≤ ℓ + 1`, `nthLargestDegree` of
`franklWangExtremalFamily n k ℓ` at `j` equals
`(n - 2).choose (k - 2) + (n - ℓ - 1).choose (k - ℓ)`. -/
theorem nthLargestDegree_franklWangExtremalFamily_of_mem_Icc {n k ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hℓk : ℓ ≤ k) (hn : ℓ + 1 ≤ n) {j : ℕ} (hj1 : 2 ≤ j) (hj2 : j ≤ ℓ + 1) :
    nthLargestDegree (franklWangExtremalFamily n k ℓ) j =
      (n - 2).choose (k - 2) + (n - ℓ - 1).choose (k - ℓ) := by
  set M := (n - 2).choose (k - 2) + (n - ℓ - 1).choose (k - ℓ)
  set c : Fin n := ⟨0, by omega⟩
  set P := finInitialSegment n (ℓ + 1)
  have hcenter_ge : M ≤ elemDegree (franklWangExtremalFamily n k ℓ) c :=
    choose_add_choose_le_elemDegree_franklWangExtremalFamily_zero hℓ hℓk hn
  apply le_antisymm
  · rw [nthLargestDegree_le_iff_card_filter_lt (by omega : 1 ≤ j) (hj2.trans hn)]
    have hsub :
        ({x ∈ univ | M < elemDegree (franklWangExtremalFamily n k ℓ) x} : Finset (Fin n)) ⊆
          {c} := by
      intro x hx
      rw [mem_singleton]
      by_contra hxc
      have hx_gt := (mem_filter.mp hx).2
      by_cases hxP : x ∈ P
      · have hxE : x ∈ P.erase c := mem_erase.mpr ⟨hxc, hxP⟩
        exact hx_gt.ne' (elemDegree_franklWangExtremalFamily_of_mem_erase hℓ hℓk hn hxE)
      · have hle := elemDegree_franklWangExtremalFamily_le_of_notMem hℓ hℓk hn hxP
        omega
    exact (card_le_card hsub).trans_lt (by rw [card_singleton]; omega)
  · rw [le_nthLargestDegree_iff_le_card_filter (by omega : 1 ≤ j) (hj2.trans hn)]
    have hsub :
        P ⊆ {x ∈ (univ : Finset (Fin n)) | M ≤ elemDegree (franklWangExtremalFamily n k ℓ) x} := by
      intro x hxP
      refine mem_filter.mpr ⟨mem_univ x, ?_⟩
      by_cases hxc : x = c
      · subst hxc
        exact hcenter_ge
      · exact (elemDegree_franklWangExtremalFamily_of_mem_erase hℓ hℓk hn
          (mem_erase.mpr ⟨hxc, hxP⟩)).ge
    calc
      j ≤ ℓ + 1 := hj2
      _ = #P := (card_finInitialSegment_of_le (n := n) hn).symm
      _ ≤ #{x ∈ (univ : Finset (Fin n)) |
            M ≤ elemDegree (franklWangExtremalFamily n k ℓ) x} := card_le_card hsub

/-- **($\ell+1$)-th Largest Degree of the Frankl–Wang Extremal Family**: for `2 ≤ ℓ`, `ℓ ≤ k`, and
`ℓ + 1 ≤ n`, `nthLargestDegree` of `franklWangExtremalFamily n k ℓ` at `ℓ + 1` equals
`(n - 2).choose (k - 2) + (n - ℓ - 1).choose (k - ℓ)`. -/
theorem nthLargestDegree_franklWangExtremalFamily {n k ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hn : ℓ + 1 ≤ n) :
    nthLargestDegree (franklWangExtremalFamily n k ℓ) (ℓ + 1) =
      (n - 2).choose (k - 2) + (n - ℓ - 1).choose (k - ℓ) :=
  nthLargestDegree_franklWangExtremalFamily_of_mem_Icc hℓ hℓk hn (by omega) le_rfl

end FranklWangExtremalFamily

end Papers.arxiv_2602_01692
