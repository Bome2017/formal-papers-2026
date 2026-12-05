module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Chen, Kang-Yu Wang, Yi-ning Wang,
   "Two-colored generalized Frobenius partitions and minimal-excludant sums over bipartitions",
   arXiv:2606.19696, https://arxiv.org/abs/2606.19696. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Papers.arxiv_2606_19696.DurfeeRect

import PaperLib.Combinatorics.Young.BetaSet
import Mathlib.Data.Int.Interval

/-!
# The Frobenius-Partition Side: Two-Colored Decomposition and Bipartition Sums

This module formalizes Theorem 3.2 from Section 3.1 of *Two-colored generalized Frobenius
partitions and minimal-excludant sums over bipartitions* (`arXiv:2606.19696`):

- Splitting a `(2, a)`-colored generalized Frobenius partition into color-`0` and color-`1`
  one-color subarrays with length differences `d` and `a - 1 - d`, and merging them back in
  lexicographic order.
- Applying the one-color Durfee-rectangle identity (`cpsi_one_eq_pInt`) to both colors to obtain
  `cpsi_two_int_eq_finsum_p2Int`, specializing to:
  - `cpsi_two_zero_eq_finsum_p2Int`: `cψ_{2, 0}(n) = ∑_{d ∈ ℤ} p_2(n - d(d+1))`, and
  - `cpsi_two_one_eq_finsum_p2Int`: `cψ_{2, 1}(n) = ∑_{d ∈ ℤ} p_2(n - d^2)`.

## Main declarations
- `cpsi_two_int_eq_finsum_p2Int`
- `cpsi_two_zero_eq_finsum_p2Int`
- `cpsi_two_one_eq_finsum_p2Int`

## Source correspondence
Compiled source: `cpsi2_mex2_paper_revised_v14.tex`
(`arXiv:2606.19696`).
- `\label{thm.cpsi.p2}`: `cpsi_two_zero_eq_finsum_p2Int`, `cpsi_two_one_eq_finsum_p2Int`.

## Formalization Notes
None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2606_19696

/-! ### Color-0 / color-1 splitting and lexicographic merging -/

private def splitColor (c : Fin 2) (S : Finset (ℕ × Fin 2)) : Finset (ℕ × Fin 1) :=
  (S.filter fun x ↦ x.2 = c).image fun x ↦ (x.1, (0 : Fin 1))

private def mergeColors (S₀ S₁ : Finset (ℕ × Fin 1)) : Finset (ℕ × Fin 2) :=
  (S₀.image fun x ↦ (x.1, (0 : Fin 2))) ∪ (S₁.image fun x ↦ (x.1, (1 : Fin 2)))

private theorem splitColor_disjoint (S₀ S₁ : Finset (ℕ × Fin 1)) :
    Disjoint (S₀.image fun x ↦ (x.1, (0 : Fin 2))) (S₁.image fun x ↦ (x.1, (1 : Fin 2))) := by
  rw [Finset.disjoint_left]
  intro x hx0 hx1
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx0
  obtain ⟨b, _, h⟩ := Finset.mem_image.mp hx1
  have h2 : (1 : Fin 2) = 0 := (Prod.mk.inj h).2
  exact absurd h2 (by decide)

private theorem card_splitColor (c : Fin 2) (S : Finset (ℕ × Fin 2)) :
    (splitColor c S).card = (S.filter fun x ↦ x.2 = c).card := by
  refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
  exact Prod.ext (Prod.mk.inj hxy).1
    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

private theorem sum_splitColor (c : Fin 2) (S : Finset (ℕ × Fin 2)) :
    ∑ x ∈ splitColor c S, x.1 = ∑ x ∈ S.filter (fun x ↦ x.2 = c), x.1 := by
  refine Finset.sum_image fun x hx y hy hxy ↦ ?_
  exact Prod.ext (Prod.mk.inj hxy).1
    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

private theorem card_splitColor_add (S : Finset (ℕ × Fin 2)) :
    (splitColor 0 S).card + (splitColor 1 S).card = S.card := by
  rw [card_splitColor, card_splitColor]
  have h1 : S.filter (fun x ↦ x.2 = (1 : Fin 2)) = S.filter (fun x ↦ ¬ x.2 = (0 : Fin 2)) := by
    ext ⟨m, c⟩; simp only [Finset.mem_filter]; fin_cases c <;> simp
  rw [h1, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have hone : ∀ x ∈ S, (if x.2 = (0 : Fin 2) then 1 else 0) +
      (if ¬ x.2 = (0 : Fin 2) then 1 else 0) = 1 := fun x _ ↦ by
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]

private theorem sum_splitColor_add (S : Finset (ℕ × Fin 2)) :
    (∑ x ∈ splitColor 0 S, x.1) + (∑ x ∈ splitColor 1 S, x.1) = ∑ x ∈ S, x.1 := by
  rw [sum_splitColor, sum_splitColor]
  have h1 : S.filter (fun x ↦ x.2 = (1 : Fin 2)) = S.filter (fun x ↦ ¬ x.2 = (0 : Fin 2)) := by
    ext ⟨m, c⟩; simp only [Finset.mem_filter]; fin_cases c <;> simp
  rw [h1, Finset.sum_filter_add_sum_filter_not]

private theorem mergeColors_splitColor (S : Finset (ℕ × Fin 2)) :
    mergeColors (splitColor 0 S) (splitColor 1 S) = S := by
  ext ⟨m, c⟩
  simp only [mergeColors, splitColor, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  fin_cases c
  · constructor
    · rintro (⟨⟨a, e⟩, ⟨⟨x, d⟩, ⟨hxS, hd⟩, hxa⟩, ham⟩ | ⟨⟨a, e⟩, _, ham⟩)
      · have h1 : a = m := (Prod.mk.inj ham).1
        have h2 : x = a := (Prod.mk.inj hxa).1
        dsimp only at hd; subst h1; subst h2; subst hd; exact hxS
      · exact absurd (Prod.mk.inj ham).2 (by decide)
    · intro hmem
      exact Or.inl ⟨(m, 0), ⟨(m, 0), ⟨hmem, rfl⟩, rfl⟩, rfl⟩
  · constructor
    · rintro (⟨⟨a, e⟩, _, ham⟩ | ⟨⟨a, e⟩, ⟨⟨x, d⟩, ⟨hxS, hd⟩, hxa⟩, ham⟩)
      · exact absurd (Prod.mk.inj ham).2 (by decide)
      · have h1 : a = m := (Prod.mk.inj ham).1
        have h2 : x = a := (Prod.mk.inj hxa).1
        dsimp only at hd; subst h1; subst h2; subst hd; exact hxS
    · intro hmem
      exact Or.inr ⟨(m, 0), ⟨(m, 1), ⟨hmem, rfl⟩, rfl⟩, rfl⟩

private theorem splitColor_zero_mergeColors (S₀ S₁ : Finset (ℕ × Fin 1)) :
    splitColor 0 (mergeColors S₀ S₁) = S₀ := by
  ext ⟨m, c⟩
  fin_cases c
  simp only [splitColor, mergeColors, Finset.mem_image, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨⟨x, d⟩, ⟨hmem, hd0⟩, hxm⟩
    have hx : x = m := (Prod.mk.inj hxm).1
    dsimp only at hd0; subst hx; subst hd0
    rcases hmem with ⟨⟨a, e⟩, ha, hae⟩ | ⟨⟨a, e⟩, _, hae⟩
    · have hax : a = x := (Prod.mk.inj hae).1
      have he : e = 0 := Subsingleton.elim e 0
      subst hax; subst he; exact ha
    · exact absurd (Prod.mk.inj hae).2 (by decide)
  · intro hm
    exact ⟨(m, 0), ⟨Or.inl ⟨(m, 0), hm, rfl⟩, rfl⟩, rfl⟩

private theorem splitColor_one_mergeColors (S₀ S₁ : Finset (ℕ × Fin 1)) :
    splitColor 1 (mergeColors S₀ S₁) = S₁ := by
  ext ⟨m, c⟩
  fin_cases c
  simp only [splitColor, mergeColors, Finset.mem_image, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨⟨x, d⟩, ⟨hmem, hd1⟩, hxm⟩
    have hx : x = m := (Prod.mk.inj hxm).1
    dsimp only at hd1; subst hx; subst hd1
    rcases hmem with ⟨⟨a, e⟩, _, hae⟩ | ⟨⟨a, e⟩, ha, hae⟩
    · exact absurd (Prod.mk.inj hae).2 (by decide)
    · have hax : a = x := (Prod.mk.inj hae).1
      have he : e = 0 := Subsingleton.elim e 0
      subst hax; subst he; exact ha
  · intro hm
    exact ⟨(m, 1), ⟨Or.inr ⟨(m, 0), hm, rfl⟩, rfl⟩, rfl⟩

private theorem card_mergeColors (S₀ S₁ : Finset (ℕ × Fin 1)) :
    (mergeColors S₀ S₁).card = S₀.card + S₁.card := by
  rw [mergeColors, Finset.card_union_of_disjoint (splitColor_disjoint S₀ S₁)]
  have h0 : (S₀.image fun x ↦ (x.1, (0 : Fin 2))).card = S₀.card :=
    Finset.card_image_of_injOn fun x _ y _ h ↦ Prod.ext (Prod.mk.inj h).1 (Subsingleton.elim _ _)
  have h1 : (S₁.image fun x ↦ (x.1, (1 : Fin 2))).card = S₁.card :=
    Finset.card_image_of_injOn fun x _ y _ h ↦ Prod.ext (Prod.mk.inj h).1 (Subsingleton.elim _ _)
  rw [h0, h1]

private theorem sum_mergeColors (S₀ S₁ : Finset (ℕ × Fin 1)) :
    ∑ x ∈ mergeColors S₀ S₁, x.1 = (∑ x ∈ S₀, x.1) + ∑ x ∈ S₁, x.1 := by
  rw [mergeColors, Finset.sum_union (splitColor_disjoint S₀ S₁)]
  have h0 : ∑ x ∈ S₀.image (fun x ↦ (x.1, (0 : Fin 2))), x.1 = ∑ x ∈ S₀, x.1 :=
    Finset.sum_image fun x _ y _ h ↦ Prod.ext (Prod.mk.inj h).1 (Subsingleton.elim _ _)
  have h1 : ∑ x ∈ S₁.image (fun x ↦ (x.1, (1 : Fin 2))), x.1 = ∑ x ∈ S₁, x.1 :=
    Finset.sum_image fun x _ y _ h ↦ Prod.ext (Prod.mk.inj h).1 (Subsingleton.elim _ _)
  rw [h0, h1]

private theorem twoColor_colorDiff_bound {n : ℕ} {a : ℤ}
    {S₀ B₀ : Finset (ℕ × Fin 1)}
    (hwt : S₀.card + (∑ x ∈ S₀, x.1) + ∑ y ∈ B₀, y.1 ≤ n) :
    -((n + a.natAbs + 2 : ℕ) : ℤ) ≤ (S₀.card : ℤ) - (B₀.card : ℤ) ∧
      (S₀.card : ℤ) - (B₀.card : ℤ) ≤ ((n + a.natAbs + 2 : ℕ) : ℤ) := by
  set d : ℤ := (S₀.card : ℤ) - (B₀.card : ℤ)
  let A := S₀.image Prod.fst
  let B := B₀.image Prod.fst
  have hA : A.card = S₀.card := Finset.card_image_of_injOn fun x _ z _ hxz ↦
    Prod.ext hxz (Subsingleton.elim _ _)
  have hB : B.card = B₀.card := Finset.card_image_of_injOn fun x _ z _ hxz ↦
    Prod.ext hxz (Subsingleton.elim _ _)
  have hsA : ∑ x ∈ A, x = ∑ x ∈ S₀, x.1 :=
    Finset.sum_image fun x _ z _ hxz ↦ Prod.ext hxz (Subsingleton.elim _ _)
  have hsB : ∑ x ∈ B, x = ∑ x ∈ B₀, x.1 :=
    Finset.sum_image fun x _ z _ hxz ↦ Prod.ext hxz (Subsingleton.elim _ _)
  have hZ := weight_eq_durfeeRect_add_tri (r := A.card) (s := B.card) (y := d)
    (by rw [hA, hB]) (YoungDiagram.ofBetaSet A).card (YoungDiagram.ofBetaSet B).card
  rw [← sum_eq_card_ofBetaSet_add_choose_two A, ← sum_eq_card_ofBetaSet_add_choose_two B,
    hA, hsA, hsB] at hZ
  have htri : d * (d + 1) / 2 ≤ (n : ℤ) := by omega
  have hprod : d * (d + 1) ≤ 2 * (n : ℤ) := by
    have := two_mul_tri_int d; omega
  have hcast : ((n + a.natAbs + 2 : ℕ) : ℤ) = (n : ℤ) + (a.natAbs : ℤ) + 2 := by omega
  rw [hcast]
  constructor
  · nlinarith
  · nlinarith

private theorem sum_pInt_mul_pInt_eq_p2Int (n : ℕ) (t₀ t₁ : ℤ) (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) :
    ∑ k : Fin (n + 1), pInt ((k.1 : ℤ) - t₀) * pInt (((n - k.1 : ℕ) : ℤ) - t₁) =
      p2Int ((n : ℤ) - t₀ - t₁) := by
  by_cases hle : t₀ + t₁ ≤ (n : ℤ)
  · set a : ℕ := t₀.toNat
    set b : ℕ := t₁.toNat
    have ha : (a : ℤ) = t₀ := Int.toNat_of_nonneg ht₀
    have hb : (b : ℤ) = t₁ := Int.toNat_of_nonneg ht₁
    have hab : a + b ≤ n := by omega
    set M : ℕ := n - a - b
    have hM : ((n : ℤ) - t₀ - t₁).toNat = M := by omega
    rw [p2Int_of_nonneg (by omega), hM, p2_eq_sum_card_partition]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ pInt ((k : ℤ) - t₀) * pInt (((n - k : ℕ) : ℤ) - t₁)),
      Fin.sum_univ_eq_sum_range (fun k ↦ Fintype.card k.Partition * Fintype.card (M - k).Partition)]
    have hfilter : ∑ k ∈ Finset.range (n + 1),
        pInt ((k : ℤ) - t₀) * pInt (((n - k : ℕ) : ℤ) - t₁) =
        ∑ k ∈ Finset.Icc a (n - b),
          pInt ((k : ℤ) - t₀) * pInt (((n - k : ℕ) : ℤ) - t₁) := by
      refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (by
        have := Finset.mem_Icc.mp hk; omega)) fun k hk hnot ↦ ?_).symm
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc] at hnot
      by_cases hka : k < a
      · rw [pInt_of_neg (m := (k : ℤ) - t₀) (by omega), zero_mul]
      · rw [pInt_of_neg (m := ((n - k : ℕ) : ℤ) - t₁) (by omega), mul_zero]
    rw [hfilter]
    refine Finset.sum_bij (fun k _ ↦ k - a) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have h1 : (k : ℤ) - t₀ = ((k - a : ℕ) : ℤ) := by omega
      have h2 : ((n - k : ℕ) : ℤ) - t₁ = ((M - (k - a) : ℕ) : ℤ) := by omega
      rw [h1, h2, pInt_ofNat, pInt_ofNat]
  · rw [p2Int_of_neg (by omega)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk_le : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
    by_cases hk : (k.1 : ℤ) < t₀
    · rw [pInt_of_neg (m := (k.1 : ℤ) - t₀) (by omega), zero_mul]
    · rw [pInt_of_neg (m := ((n - k.1 : ℕ) : ℤ) - t₁) (by omega), mul_zero]

private abbrev OneColorPair (d : ℤ) (k : ℕ) :=
  {p : Finset (ℕ × Fin 1) × Finset (ℕ × Fin 1) //
    (p.1.card : ℚ) - (p.2.card : ℚ) = ((1 : ℚ) / 2 + (d : ℚ)) - (1 : ℚ) / 2 ∧
    p.1.card + (∑ x ∈ p.1, x.1) + ∑ y ∈ p.2, y.1 = k}

private theorem sigma_oneColorPair_ext {a : ℤ} {n : ℕ} {S : Finset ℤ}
    {x y : Σ d : S, Σ k : Fin (n + 1), OneColorPair d.1 k.1 × OneColorPair (a - 1 - d.1) (n - k.1)}
    (hd : x.1 = y.1) (hk : x.2.1 = y.2.1)
    (hp0 : x.2.2.1.1 = y.2.2.1.1) (hp1 : x.2.2.2.1 = y.2.2.2.1) : x = y := by
  rcases x with ⟨dx, kx, p0x, p1x⟩
  rcases y with ⟨dy, ky, p0y, p1y⟩
  dsimp only at hd hk hp0 hp1
  subst hd; subst hk
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
    (Prod.ext (Subtype.ext hp0) (Subtype.ext hp1)))))

/-- General integer-parameter two-colored Frobenius partition identity obtained by splitting into
color `0` (length difference `d`) and color `1` (length difference `a - 1 - d`). -/
theorem cpsi_two_int_eq_finsum_p2Int (a : ℤ) (n : ℕ) :
    cpsi 2 (a : ℚ) n =
      ∑ᶠ d : ℤ, p2Int ((n : ℤ) - d * (d + 1) / 2 - (a - 1 - d) * (a - d) / 2) := by
  set B : ℕ := n + a.natAbs + 2
  set S : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hsupp : Function.support (fun d : ℤ ↦
      p2Int ((n : ℤ) - d * (d + 1) / 2 - (a - 1 - d) * (a - d) / 2)) ⊆ (S : Set ℤ) := by
    intro d hd
    rw [Function.mem_support] at hd
    have hnn : 0 ≤ (n : ℤ) - d * (d + 1) / 2 - (a - 1 - d) * (a - d) / 2 := by
      by_contra hlt
      exact hd (p2Int_of_neg (lt_of_not_ge hlt))
    have ht1 : 0 ≤ (a - 1 - d) * (a - d) / 2 := by
      simpa [show a - 1 - d + 1 = a - d by ring] using tri_int_nonneg (a - 1 - d)
    have htri : d * (d + 1) / 2 ≤ (n : ℤ) := by omega
    have hprod : d * (d + 1) ≤ 2 * (n : ℤ) := by
      have := two_mul_tri_int d; omega
    have hB : (B : ℤ) = (n : ℤ) + (a.natAbs : ℤ) + 2 := by omega
    exact Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  let eFinsetSplit :
      {p : Finset (ℕ × Fin 2) × Finset (ℕ × Fin 2) //
        (p.1.card : ℚ) - (p.2.card : ℚ) = (a : ℚ) - (2 : ℚ) / 2 ∧
        p.1.card + (∑ x ∈ p.1, x.1) + ∑ y ∈ p.2, y.1 = n} ≃
        Σ d : S, Σ k : Fin (n + 1),
          OneColorPair d.1 k.1 × OneColorPair (a - 1 - d.1) (n - k.1) :=
    { toFun := fun p ↦ by
        set T₀ := splitColor 0 p.1.1
        set T₁ := splitColor 1 p.1.1
        set B₀ := splitColor 0 p.1.2
        set B₁ := splitColor 1 p.1.2
        set d : ℤ := (T₀.card : ℤ) - (B₀.card : ℤ)
        set k : ℕ := T₀.card + (∑ x ∈ T₀, x.1) + ∑ y ∈ B₀, y.1
        have hwt_sum : k + (T₁.card + (∑ x ∈ T₁, x.1) + ∑ y ∈ B₁, y.1) = n := by
          have h1 : T₀.card + T₁.card = p.1.1.card := card_splitColor_add p.1.1
          have h2 : (∑ x ∈ T₀, x.1) + ∑ x ∈ T₁, x.1 = ∑ x ∈ p.1.1, x.1 := sum_splitColor_add p.1.1
          have h3 : (∑ y ∈ B₀, y.1) + ∑ y ∈ B₁, y.1 = ∑ y ∈ p.1.2, y.1 := sum_splitColor_add p.1.2
          have h4 := p.2.2
          omega
        have hk : k < n + 1 := by omega
        have hdS : d ∈ S := Finset.mem_Icc.mpr
          (twoColor_colorDiff_bound (n := n) (a := a) (by omega))
        have hdiff_all : (p.1.1.card : ℤ) - (p.1.2.card : ℤ) = a - 1 := by
          have hq := p.2.1
          have hq' : (p.1.1.card : ℚ) - (p.1.2.card : ℚ) = ((a - 1 : ℤ) : ℚ) := by
            push_cast; linarith
          exact_mod_cast hq'
        have hd1 : (T₁.card : ℤ) - (B₁.card : ℤ) = a - 1 - d := by
          have h1 : T₀.card + T₁.card = p.1.1.card := card_splitColor_add p.1.1
          have h2 : B₀.card + B₁.card = p.1.2.card := card_splitColor_add p.1.2
          omega
        refine ⟨⟨d, hdS⟩, ⟨k, hk⟩,
          ⟨(T₀, B₀), by
            have hq : (T₀.card : ℚ) - (B₀.card : ℚ) = (d : ℚ) := by
              change (T₀.card : ℚ) - (B₀.card : ℚ) = (((T₀.card : ℤ) - (B₀.card : ℤ) : ℤ) : ℚ)
              push_cast; rfl
            linarith, rfl⟩,
          ⟨(T₁, B₁), by
            have hq : (T₁.card : ℚ) - (B₁.card : ℚ) = ((a - 1 - d : ℤ) : ℚ) := by
              exact_mod_cast hd1
            push_cast at hq ⊢; linarith, by
            change T₁.card + (∑ x ∈ T₁, x.1) + ∑ y ∈ B₁, y.1 = n - k
            omega⟩⟩
      invFun := fun ⟨d, k, p₀, p₁⟩ ↦
        ⟨(mergeColors p₀.1.1 p₁.1.1, mergeColors p₀.1.2 p₁.1.2), by
          rw [card_mergeColors, card_mergeColors]
          have h0 := p₀.2.1
          have h1 := p₁.2.1
          push_cast at h0 h1 ⊢
          linarith, by
          rw [card_mergeColors, sum_mergeColors, sum_mergeColors]
          have h0 := p₀.2.2
          have h1 := p₁.2.2
          have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
          omega⟩
      left_inv := fun p ↦ Subtype.ext
        (Prod.ext (mergeColors_splitColor p.1.1) (mergeColors_splitColor p.1.2))
      right_inv := fun ⟨⟨d, hd⟩, ⟨k, hk⟩, p₀, p₁⟩ ↦ by
        refine sigma_oneColorPair_ext ?_ ?_ ?_ ?_
        · refine Subtype.ext ?_
          dsimp only
          rw [splitColor_zero_mergeColors, splitColor_zero_mergeColors]
          have hq := p₀.2.1
          have hq' : (p₀.1.1.card : ℚ) - (p₀.1.2.card : ℚ) = (d : ℚ) := by linarith
          exact_mod_cast hq'
        · refine Fin.ext ?_
          dsimp only
          rw [splitColor_zero_mergeColors, splitColor_zero_mergeColors]
          exact p₀.2.2
        · dsimp only
          exact Prod.ext (splitColor_zero_mergeColors _ _) (splitColor_zero_mergeColors _ _)
        · dsimp only
          exact Prod.ext (splitColor_one_mergeColors _ _) (splitColor_one_mergeColors _ _) }
  let eSplit :
      ColoredFrobeniusPartition 2 (a : ℚ) n ≃
        Σ d : S, Σ k : Fin (n + 1),
          ColoredFrobeniusPartition 1 ((1 : ℚ) / 2 + (d.1 : ℚ)) k.1 ×
          ColoredFrobeniusPartition 1 ((1 : ℚ) / 2 + ((a - 1 - d.1 : ℤ) : ℚ)) (n - k.1) :=
    (ColoredFrobeniusPartition.equivFinsetPair 2 (a : ℚ) n).trans <|
      eFinsetSplit.trans <|
        Equiv.sigmaCongrRight fun d ↦ Equiv.sigmaCongrRight fun k ↦
          Equiv.prodCongr
            (ColoredFrobeniusPartition.equivFinsetPair 1 ((1 : ℚ) / 2 + (d.1 : ℚ)) k.1).symm
            (ColoredFrobeniusPartition.equivFinsetPair 1
              ((1 : ℚ) / 2 + ((a - 1 - d.1 : ℤ) : ℚ)) (n - k.1)).symm
  rw [cpsi_def, Fintype.card_congr eSplit, Fintype.card_sigma,
    Finset.sum_coe_sort S fun d : ℤ ↦ Fintype.card (Σ k : Fin (n + 1),
      ColoredFrobeniusPartition 1 ((1 : ℚ) / 2 + (d : ℚ)) k.1 ×
      ColoredFrobeniusPartition 1 ((1 : ℚ) / 2 + ((a - 1 - d : ℤ) : ℚ)) (n - k.1))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Fintype.card_sigma]
  have hinner : ∑ k : Fin (n + 1),
      Fintype.card (ColoredFrobeniusPartition 1 ((1 : ℚ) / 2 + (d : ℚ)) k.1 ×
        ColoredFrobeniusPartition 1 ((1 : ℚ) / 2 + ((a - 1 - d : ℤ) : ℚ)) (n - k.1)) =
      ∑ k : Fin (n + 1),
        pInt ((k.1 : ℤ) - d * (d + 1) / 2) *
          pInt (((n - k.1 : ℕ) : ℤ) - (a - 1 - d) * (a - d) / 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.card_prod, ← cpsi_def, ← cpsi_def, cpsi_one_eq_pInt, cpsi_one_eq_pInt]
    have hadd : a - 1 - d + 1 = a - d := by ring
    rw [hadd]
  rw [hinner]
  exact sum_pInt_mul_pInt_eq_p2Int n (d * (d + 1) / 2) ((a - 1 - d) * (a - d) / 2)
    (tri_int_nonneg d)
    (by simpa [show a - 1 - d + 1 = a - d by ring] using tri_int_nonneg (a - 1 - d))

/-- **Two-colored Frobenius partition identity for `a = 0`**:
for all `n ≥ 0`, `cψ_{2, 0}(n) = ∑_{d ∈ ℤ} p_2(n - d(d + 1))`. -/
theorem cpsi_two_zero_eq_finsum_p2Int (n : ℕ) :
    cpsi 2 0 n = ∑ᶠ d : ℤ, p2Int ((n : ℤ) - d * (d + 1)) := by
  have h := cpsi_two_int_eq_finsum_p2Int 0 n
  push_cast at h
  rw [h]
  refine finsum_congr fun d ↦ congrArg p2Int ?_
  have h1 := two_mul_tri_int d
  have h4 : (-1 - d) * (0 - d) / 2 = d * (d + 1) / 2 := by
    have : (-1 - d) * (0 - d) = d * (d + 1) := by ring
    rw [this]
  rw [h4]
  omega

/-- **Two-colored Frobenius partition identity for `a = 1`**:
for all `n ≥ 0`, `cψ_{2, 1}(n) = ∑_{d ∈ ℤ} p_2(n - d^2)`. -/
theorem cpsi_two_one_eq_finsum_p2Int (n : ℕ) :
    cpsi 2 1 n = ∑ᶠ d : ℤ, p2Int ((n : ℤ) - d ^ 2) := by
  have h := cpsi_two_int_eq_finsum_p2Int 1 n
  push_cast at h
  rw [h]
  refine finsum_congr fun d ↦ congrArg p2Int ?_
  have h1 := two_mul_tri_int d
  have h2 := two_mul_tri_int (-d)
  have h3 : (0 - d) * (1 - d) = (-d) * (-d + 1) := by ring
  rw [h3]
  have h4 : d * (d + 1) + (-d) * (-d + 1) = 2 * d ^ 2 := by ring
  omega

end Papers.arxiv_2606_19696
