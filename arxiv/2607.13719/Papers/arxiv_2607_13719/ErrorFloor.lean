module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sisi Miao, Laurent Schmalen,
   "Low-Complexity Soft-Aided Error-and-Erasure Decoding for Generalized Product Codes",
   arXiv:2607.13719 (v1), https://arxiv.org/abs/2607.13719v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13719.StallPatterns

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Stall-Pattern Enumeration and Error-Floor Union Bounds

This module formalizes the combinatorial stall-pattern enumerator $M_{K,L}^l$ and the
miscorrection-free and miscorrection-adjusted error-floor union bounds from Sections VI-B1, VI-B2,
and VI-C of Sisi Miao and Laurent Schmalen, *Low-Complexity Soft-Aided Error-and-Erasure Decoding
for Generalized Product Codes* (`arXiv:2607.13719v1`), under standard Lean axioms:

1. **Exact Grid Stall-Pattern Enumerator $M_{K,L}^l$ (`stallPatternCountGrid`)**:
   - Exact count of error-only stall patterns of size $l$ on $K$ fixed rows and $L$ fixed columns,
     vanishing outside $[(t + 1)\max\{K, L\}, K L]$, uniqueness at $(t + 1, t + 1, (t + 1)^2)$, and
     strict positivity at the minimum size $l = \max\{K, L\}(t + 1)$
     (`stallPatternCountGrid_minStallPatternSize_pos`).
   - **First-principles combinatorial bridge (`card_stallPatterns_with_involved_eq`)**: proves that
     the number of error-only stall patterns in $\mathrm{Fin}\,n \times \mathrm{Fin}\,n$ of size $l$
     involving $K$ rows and $L$ columns equals $\binom{n}{K}\binom{n}{L} M_{K,L}^l$.
2. **Miscorrection-Free and Miscorrection-Adjusted Union Bounds (Eqs. (4) and (5), Figure 6
`\label{fig:floor255codeUB}`)**:
   - Parameter-free per-grid and accumulated union bounds (`gridUnionBound`, `ibddGridUnionBound`,
     `eaeGridUnionBound`, `ibddMiscorrectionGridUnionBound`, `totalGridUnionBound`,
     `totalIbddUnionBound`, `totalEaeUnionBound`).
   - Exact sum-over-stall-patterns identities (`gridUnionBound_eq_sum_stallPatterns`,
     `totalGridUnionBound_eq_sum_stallPatterns`).
   - $\mathsf{T} = 0$ reduction to iBDD (`eaeGridUnionBound_zero`, `totalEaeUnionBound_zero`),
     monotonicity, and strict decrease (`StrictAnti`) in the erasure threshold $\mathsf{T}$
     (`strictAnti_eaeGridUnionBound`, `strictAnti_eaeGridUnionBound_min`,
     `strictAnti_totalEaeUnionBound`).

## Main declarations

- `Papers.arxiv_2607_13719.stallPatternCountGrid`,
  `Papers.arxiv_2607_13719.stallPatternCountGrid_minStallPatternSize_pos`,
  `Papers.arxiv_2607_13719.card_stallPatterns_with_involved_eq`.
- `Papers.arxiv_2607_13719.gridUnionBound`,
  `Papers.arxiv_2607_13719.gridUnionBound_eq_sum_stallPatterns`,
  `Papers.arxiv_2607_13719.ibddGridUnionBound`,
  `Papers.arxiv_2607_13719.eaeGridUnionBound`,
  `Papers.arxiv_2607_13719.ibddMiscorrectionGridUnionBound`,
  `Papers.arxiv_2607_13719.totalGridUnionBound`,
  `Papers.arxiv_2607_13719.totalIbddUnionBound`,
  `Papers.arxiv_2607_13719.totalEaeUnionBound`,
  `Papers.arxiv_2607_13719.eaeGridUnionBound_zero`,
  `Papers.arxiv_2607_13719.totalEaeUnionBound_zero`,
  `Papers.arxiv_2607_13719.strictAnti_eaeGridUnionBound`,
  `Papers.arxiv_2607_13719.strictAnti_eaeGridUnionBound_min`,
  `Papers.arxiv_2607_13719.strictAnti_totalEaeUnionBound`.

## Source correspondence

- `content.tex`:
  - Section VI-B1 (Eq. (4) `\label{eq:iBDDfloor}`, lines 601–613)
  - Section VI-B2 (Eq. (5) `\label{eq:EaEfloor}`, Figure 6 `\label{fig:floor255codeUB}`,
    lines 655–660 and 734–742)
  - Section VI-C (Error floor with miscorrections, lines 745–754)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_13719

open Finset Set

section UnionBounds

/-- Exact combinatorial count $M_{K,L}^l$ of error-only stall patterns of size $l$ arranged within
$K$ fixed rows and $L$ fixed columns, where every one of the $K$ rows and every one of the $L$
columns contains at least $t + 1$ errors. -/
def stallPatternCountGrid (t K L l : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin K × Fin L) ↦
    S.card = l ∧
      (∀ i : Fin K, t + 1 ≤ (rowSlice S i).card) ∧
      (∀ j : Fin L, t + 1 ≤ (colSlice S j).card)).card

/-- Defining equation for `stallPatternCountGrid`. -/
theorem stallPatternCountGrid_def (t K L l : ℕ) :
    stallPatternCountGrid t K L l =
      (Finset.univ.filter fun S : Finset (Fin K × Fin L) ↦
        S.card = l ∧
          (∀ i : Fin K, t + 1 ≤ (rowSlice S i).card) ∧
          (∀ j : Fin L, t + 1 ≤ (colSlice S j).card)).card := rfl

/-- If $l > K L$, no stall pattern of size $l$ fits inside a $K \times L$ grid, so
$M_{K,L}^l = 0$. -/
theorem stallPatternCountGrid_eq_zero_of_gt {t K L l : ℕ} (hgt : K * L < l) :
    stallPatternCountGrid t K L l = 0 := by
  rw [stallPatternCountGrid_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _
  rintro ⟨rfl, -, -⟩
  have hle : S.card ≤ K * L := by
    simpa using Finset.card_le_univ S
  omega

/-- If $l < \max\{K, L\} \cdot (t + 1)$, no full-grid stall pattern of size $l$ exists on a
$K \times L$ grid, so $M_{K,L}^l = 0$. -/
theorem stallPatternCountGrid_eq_zero_of_lt {t K L l : ℕ}
    (hlt : l < max K L * (t + 1)) :
    stallPatternCountGrid t K L l = 0 := by
  rw [stallPatternCountGrid_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _
  rintro ⟨rfl, hrow, hcol⟩
  have hK : K * (t + 1) ≤ S.card := by
    rw [card_eq_sum_card_rowSlice]
    calc
      K * (t + 1) = ∑ _i : Fin K, (t + 1) := by simp
      _ ≤ ∑ i : Fin K, (rowSlice S i).card := Finset.sum_le_sum fun i _ ↦ hrow i
  have hL : L * (t + 1) ≤ S.card := by
    rw [card_eq_sum_card_colSlice]
    calc
      L * (t + 1) = ∑ _j : Fin L, (t + 1) := by simp
      _ ≤ ∑ j : Fin L, (colSlice S j).card := Finset.sum_le_sum fun j _ ↦ hcol j
  rcases le_total K L with h | h
  · rw [max_eq_right h] at hlt; omega
  · rw [max_eq_left h] at hlt; omega

/-- On a minimum $(t + 1) \times (t + 1)$ grid with $l = (t + 1)^2$, the unique error-only stall
pattern is the full grid $\mathrm{Fin}(t + 1) \times \mathrm{Fin}(t + 1)$, so
$M_{t+1, t+1}^{(t+1)^2} = 1$. -/
theorem stallPatternCountGrid_min_eq_one (t : ℕ) :
    stallPatternCountGrid t (t + 1) (t + 1) ((t + 1) ^ 2) = 1 := by
  rw [stallPatternCountGrid_def]
  have hfilter :
      (Finset.univ.filter fun S : Finset (Fin (t + 1) × Fin (t + 1)) ↦
        S.card = (t + 1) ^ 2 ∧
          (∀ i : Fin (t + 1), t + 1 ≤ (rowSlice S i).card) ∧
          (∀ j : Fin (t + 1), t + 1 ≤ (colSlice S j).card)) = {Finset.univ} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hcard, -, -⟩
      apply Finset.eq_univ_of_card
      simpa [sq] using hcard
    · rintro rfl
      refine ⟨by simp [sq], fun i ↦ ?_, fun j ↦ ?_⟩ <;> simp [rowSlice_def, colSlice_def]
  rw [hfilter, Finset.card_singleton]

/-- Whenever $t + 1 \le K$ and $t + 1 \le L$, at least one full-grid error-only stall pattern of
minimum size $\max\{K, L\} \cdot (t + 1)$ exists on `Fin K × Fin L`, so
$M_{K,L}^{\max\{K,L\}(t+1)} > 0$. -/
theorem stallPatternCountGrid_minStallPatternSize_pos {t K L : ℕ}
    (hK : t + 1 ≤ K) (hL : t + 1 ≤ L) :
    0 < stallPatternCountGrid t K L (minStallPatternSize t K L) := by
  obtain ⟨S₀, hcard, hrow, hcol⟩ := exists_fullGrid_stallPattern hK hL
  rw [stallPatternCountGrid_def, Finset.card_pos]
  exact ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hcard, hrow, hcol⟩⟩

/-- Fiber bijection: for fixed row set $R \subseteq \mathrm{Fin}\,n$ of cardinality $K$ and column
set $C \subseteq \mathrm{Fin}\,n$ of cardinality $L$, the number of error-only stall patterns of
size $l$ with involved rows $R$ and involved columns $C$ equals `stallPatternCountGrid t K L l`. -/
private lemma card_stallPatterns_with_fixed_rows_cols {t n K L l : ℕ}
    {R C : Finset (Fin n)} (hR : R.card = K) (hC : C.card = L) :
    (Finset.univ.filter fun S : Finset (Fin n × Fin n) ↦
      S.card = l ∧ IsErrorOnlyStallPattern t S ∧
        involvedRows S = R ∧ involvedCols S = C).card =
      stallPatternCountGrid t K L l := by
  classical
  let eR : Fin K ≃ ↥R := Fintype.equivOfCardEq (by simp [hR])
  let eC : Fin L ≃ ↥C := Fintype.equivOfCardEq (by simp [hC])
  let embR : Fin K ↪ Fin n := ⟨fun i ↦ (eR i).1, fun i₁ i₂ h ↦ eR.injective (Subtype.ext h)⟩
  let embC : Fin L ↪ Fin n := ⟨fun j ↦ (eC j).1, fun j₁ j₂ h ↦ eC.injective (Subtype.ext h)⟩
  let emb : Fin K × Fin L ↪ Fin n × Fin n := embR.prodMap embC
  have hemb_apply (p : Fin K × Fin L) : emb p = ((eR p.1).1, (eC p.2).1) := rfl
  have hrow_map (S₀ : Finset (Fin K × Fin L)) (i : Fin K) :
      rowSlice (S₀.map emb) (eR i).1 = (rowSlice S₀ i).map embC := by
    ext c
    simp only [mem_rowSlice_iff, Finset.mem_map, Prod.exists]
    constructor
    · rintro ⟨i', j', hp, hij⟩
      have hi' : (eR i').1 = (eR i).1 := (Prod.mk.inj hij).1
      have hj' : embC j' = c := (Prod.mk.inj hij).2
      obtain rfl : i' = i := eR.injective (Subtype.ext hi')
      exact ⟨j', hp, hj'⟩
    · rintro ⟨j', hp, rfl⟩
      exact ⟨i, j', hp, rfl⟩
  have hcol_map (S₀ : Finset (Fin K × Fin L)) (j : Fin L) :
      colSlice (S₀.map emb) (eC j).1 = (colSlice S₀ j).map embR := by
    ext r
    simp only [mem_colSlice_iff, Finset.mem_map, Prod.exists]
    constructor
    · rintro ⟨i', j', hp, hij⟩
      have hi' : embR i' = r := (Prod.mk.inj hij).1
      have hj' : (eC j').1 = (eC j).1 := (Prod.mk.inj hij).2
      obtain rfl : j' = j := eC.injective (Subtype.ext hj')
      exact ⟨i', hp, hi'⟩
    · rintro ⟨i', hp, rfl⟩
      exact ⟨i', j, hp, rfl⟩
  rw [stallPatternCountGrid_def]
  symm
  refine Finset.card_bij (fun S₀ _ ↦ S₀.map emb) ?_ ?_ ?_
  · intro S₀ hS₀
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₀ ⊢
    rcases hS₀ with ⟨hcard₀, hrow₀, hcol₀⟩
    have hinvR : involvedRows (S₀.map emb) = R := by
      ext r
      rw [mem_involvedRows_iff]
      constructor
      · rintro ⟨c, hrc⟩
        rw [mem_rowSlice_iff, Finset.mem_map] at hrc
        rcases hrc with ⟨⟨i, j⟩, _, hp⟩
        have hr : r = (eR i).1 := (Prod.mk.inj hp).1.symm
        exact hr ▸ (eR i).2
      · intro hr
        let i : Fin K := eR.symm ⟨r, hr⟩
        have hi_eq : (eR i).1 = r := congrArg Subtype.val (eR.apply_symm_apply ⟨r, hr⟩)
        rw [← hi_eq, hrow_map S₀ i, Finset.map_nonempty, ← Finset.card_pos]
        exact Nat.lt_of_lt_of_le (Nat.succ_pos t) (hrow₀ i)
    have hinvC : involvedCols (S₀.map emb) = C := by
      ext c
      rw [mem_involvedCols_iff]
      constructor
      · rintro ⟨r, hrc⟩
        rw [mem_colSlice_iff, Finset.mem_map] at hrc
        rcases hrc with ⟨⟨i, j⟩, _, hp⟩
        have hc : c = (eC j).1 := (Prod.mk.inj hp).2.symm
        exact hc ▸ (eC j).2
      · intro hc
        let j : Fin L := eC.symm ⟨c, hc⟩
        have hj_eq : (eC j).1 = c := congrArg Subtype.val (eC.apply_symm_apply ⟨c, hc⟩)
        rw [← hj_eq, hcol_map S₀ j, Finset.map_nonempty, ← Finset.card_pos]
        exact Nat.lt_of_lt_of_le (Nat.succ_pos t) (hcol₀ j)
    refine ⟨by simpa using hcard₀, ⟨fun r hr ↦ ?_, fun c hc ↦ ?_⟩, hinvR, hinvC⟩
    · rw [hinvR] at hr
      let i : Fin K := eR.symm ⟨r, hr⟩
      have hi_eq : (eR i).1 = r := congrArg Subtype.val (eR.apply_symm_apply ⟨r, hr⟩)
      rw [← hi_eq, hrow_map S₀ i, Finset.card_map]
      exact hrow₀ i
    · rw [hinvC] at hc
      let j : Fin L := eC.symm ⟨c, hc⟩
      have hj_eq : (eC j).1 = c := congrArg Subtype.val (eC.apply_symm_apply ⟨c, hc⟩)
      rw [← hj_eq, hcol_map S₀ j, Finset.card_map]
      exact hcol₀ j
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective emb h
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases hS with ⟨hcardS, hstallS, hinvRS, hinvCS⟩
    let S₀ : Finset (Fin K × Fin L) := Finset.univ.filter fun p ↦ emb p ∈ S
    have hmap_eq : S₀.map emb = S := by
      ext ⟨r, c⟩
      simp only [Finset.mem_map, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, hp, hpeq⟩
        exact hpeq ▸ hp
      · intro hrc
        have hsub := subset_involvedRows_product_involvedCols S hrc
        rw [hinvRS, hinvCS, Finset.mem_product] at hsub
        have heq : emb (eR.symm ⟨r, hsub.1⟩, eC.symm ⟨c, hsub.2⟩) = (r, c) := by
          rw [hemb_apply]
          exact Prod.ext
            (congrArg Subtype.val (eR.apply_symm_apply ⟨r, hsub.1⟩))
            (congrArg Subtype.val (eC.apply_symm_apply ⟨c, hsub.2⟩))
        exact ⟨(eR.symm ⟨r, hsub.1⟩, eC.symm ⟨c, hsub.2⟩), heq.symm ▸ hrc, heq⟩
    refine ⟨S₀, ?_, hmap_eq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · have := congrArg Finset.card hmap_eq
      rwa [Finset.card_map, hcardS] at this
    · have hr : (eR i).1 ∈ involvedRows S := hinvRS ▸ (eR i).2
      have hge := hstallS.1 (eR i).1 hr
      rw [← hmap_eq, hrow_map S₀ i, Finset.card_map] at hge
      exact hge
    · have hc : (eC j).1 ∈ involvedCols S := hinvCS ▸ (eC j).2
      have hge := hstallS.2 (eC j).1 hc
      rw [← hmap_eq, hcol_map S₀ j, Finset.card_map] at hge
      exact hge

/-- **Exact combinatorial stall-pattern counting bridge**: the number of error-only stall patterns
$\mathcal{S} \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,n$ of cardinality $l$ involving $K$
rows and $L$ columns equals $\binom{n}{K} \binom{n}{L} M_{K,L}^l$. -/
theorem card_stallPatterns_with_involved_eq (t n K L l : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n × Fin n) ↦
      S.card = l ∧ IsErrorOnlyStallPattern t S ∧
        (involvedRows S).card = K ∧ (involvedCols S).card = L).card =
      n.choose K * n.choose L * stallPatternCountGrid t K L l := by
  let ℱ : Finset (Finset (Fin n × Fin n)) :=
    Finset.univ.filter fun S ↦
      S.card = l ∧ IsErrorOnlyStallPattern t S ∧
        (involvedRows S).card = K ∧ (involvedCols S).card = L
  let 𝒢 : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powersetCard K ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard L
  have hmaps : ∀ S ∈ ℱ, (involvedRows S, involvedCols S) ∈ 𝒢 := by
    intro S hS
    simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp [𝒢, Finset.mem_powersetCard, hS.2.2.1, hS.2.2.2]
  rw [show (Finset.univ.filter fun S : Finset (Fin n × Fin n) ↦
      S.card = l ∧ IsErrorOnlyStallPattern t S ∧
        (involvedRows S).card = K ∧ (involvedCols S).card = L) = ℱ from rfl]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber (p : Finset (Fin n) × Finset (Fin n)) (hp : p ∈ 𝒢) :
      (ℱ.filter fun S ↦ (involvedRows S, involvedCols S) = p).card =
        stallPatternCountGrid t K L l := by
    rcases p with ⟨R, C⟩
    simp only [𝒢, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
    have hfeq :
        (ℱ.filter fun S ↦ (involvedRows S, involvedCols S) = (R, C)) =
          Finset.univ.filter fun S : Finset (Fin n × Fin n) ↦
            S.card = l ∧ IsErrorOnlyStallPattern t S ∧
              involvedRows S = R ∧ involvedCols S = C := by
      ext S
      simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hl, hS, -, -⟩, rfl, rfl⟩
        exact ⟨hl, hS, rfl, rfl⟩
      · rintro ⟨hl, hS, rfl, rfl⟩
        exact ⟨⟨hl, hS, hp.1, hp.2⟩, rfl, rfl⟩
    rw [hfeq]
    exact card_stallPatterns_with_fixed_rows_cols hp.1 hp.2
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  simp [𝒢, Finset.card_product, Finset.card_powersetCard]

/-- Parameter-free union-bound BER contribution
$\sum_{l = (t+1)\max\{K,L\}}^{KL} \binom{n}{K}\binom{n}{L}\frac{l}{n^2} M_{K,L}^l p^l$
of error-only stall patterns involving $K$ rows and $L$ columns at per-bit error probability $p$. -/
noncomputable def gridUnionBound (t n K L : ℕ) (p : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc ((t + 1) * max K L) (K * L),
    (n.choose K : ℝ) * (n.choose L : ℝ) * ((l : ℝ) / ((n : ℝ) ^ 2)) *
      (stallPatternCountGrid t K L l : ℝ) * (p ^ l)

/-- Defining equation for `gridUnionBound`. -/
theorem gridUnionBound_def (t n K L : ℕ) (p : ℝ) :
    gridUnionBound t n K L p =
      ∑ l ∈ Finset.Icc ((t + 1) * max K L) (K * L),
        (n.choose K : ℝ) * (n.choose L : ℝ) * ((l : ℝ) / ((n : ℝ) ^ 2)) *
          (stallPatternCountGrid t K L l : ℝ) * (p ^ l) :=
  rfl

/-- **Exact sum-over-stall-patterns representation of `gridUnionBound`**: `gridUnionBound t n K L p`
equals the sum of $\frac{|\mathcal{S}|}{n^2} p^{|\mathcal{S}|}$ over all error-only stall patterns
$\mathcal{S} \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,n$ involving $K$ rows and $L$
columns. -/
theorem gridUnionBound_eq_sum_stallPatterns (t n K L : ℕ) (p : ℝ) :
    gridUnionBound t n K L p =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n × Fin n) ↦
          IsErrorOnlyStallPattern t S ∧
            (involvedRows S).card = K ∧ (involvedCols S).card = L),
        ((S.card : ℝ) / ((n : ℝ) ^ 2)) * (p ^ S.card) := by
  let 𝒮 : Finset (Finset (Fin n × Fin n)) :=
    Finset.univ.filter fun S ↦
      IsErrorOnlyStallPattern t S ∧ (involvedRows S).card = K ∧ (involvedCols S).card = L
  rw [show (Finset.univ.filter (fun S : Finset (Fin n × Fin n) ↦
      IsErrorOnlyStallPattern t S ∧
        (involvedRows S).card = K ∧ (involvedCols S).card = L)) = 𝒮 from rfl]
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · rw [gridUnionBound_def]
      have hIcc : Finset.Icc ((t + 1) * max 0 0) (0 * 0) = {0} := by simp
      rw [hIcc, Finset.sum_singleton]
      have hzero : ∀ S ∈ 𝒮, ((S.card : ℝ) / ((n : ℝ) ^ 2)) * (p ^ S.card) = 0 := by
        intro S hS
        simp only [𝒮, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hR : involvedRows S = ∅ := Finset.card_eq_zero.mp hS.2.1
        have hsub := subset_involvedRows_product_involvedCols S
        rw [hR, Finset.empty_product, Finset.subset_empty] at hsub
        simp [hsub]
      rw [Finset.sum_eq_zero hzero]
      simp
    · rw [gridUnionBound_def]
      have hIcc : Finset.Icc ((t + 1) * max 0 L) (0 * L) = ∅ := by
        rw [Finset.Icc_eq_empty_iff]
        have : 1 ≤ (t + 1) * max 0 L := Nat.mul_pos (Nat.succ_pos t) (by omega)
        omega
      have h𝒮 : 𝒮 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        simp only [𝒮, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hR : involvedRows S = ∅ := Finset.card_eq_zero.mp hS.2.1
        have hsub := subset_involvedRows_product_involvedCols S
        rw [hR, Finset.empty_product, Finset.subset_empty] at hsub
        subst hsub
        have hC : involvedCols (∅ : Finset (Fin n × Fin n)) = ∅ := by
          ext j; simp [mem_involvedCols_iff, colSlice_def]
        have hL0 : L = 0 := by simpa [hC] using hS.2.2.symm
        omega
      rw [hIcc, h𝒮]
      simp
  · rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · rw [gridUnionBound_def]
      have hIcc : Finset.Icc ((t + 1) * max K 0) (K * 0) = ∅ := by
        rw [Finset.Icc_eq_empty_iff]
        have : 1 ≤ (t + 1) * max K 0 := Nat.mul_pos (Nat.succ_pos t) (by omega)
        omega
      have h𝒮 : 𝒮 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        simp only [𝒮, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hC : involvedCols S = ∅ := Finset.card_eq_zero.mp hS.2.2
        have hsub := subset_involvedRows_product_involvedCols S
        rw [hC, Finset.product_empty, Finset.subset_empty] at hsub
        subst hsub
        have hR : involvedRows (∅ : Finset (Fin n × Fin n)) = ∅ := by
          ext i; simp [mem_involvedRows_iff, rowSlice_def]
        have hK0 : K = 0 := by simpa [hR] using hS.2.1.symm
        omega
      rw [hIcc, h𝒮]
      simp
    · let ℐ : Finset ℕ := Finset.Icc ((t + 1) * max K L) (K * L)
      have hmaps : ∀ S ∈ 𝒮, S.card ∈ ℐ := by
        intro S hS
        simp only [𝒮, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hge := card_ge_minStallPatternSize_of_isErrorOnlyStallPattern hS.1
        rw [minStallPatternSize_def, hS.2.1, hS.2.2, Nat.mul_comm] at hge
        have hle := card_le_card_involvedRows_mul_card_involvedCols S
        rw [hS.2.1, hS.2.2] at hle
        exact Finset.mem_Icc.mpr ⟨hge, hle⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, gridUnionBound_def]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hfeq :
          (𝒮.filter fun S ↦ S.card = l) =
            Finset.univ.filter fun S : Finset (Fin n × Fin n) ↦
              S.card = l ∧ IsErrorOnlyStallPattern t S ∧
                (involvedRows S).card = K ∧ (involvedCols S).card = L := by
        ext S
        simp only [𝒮, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hconst :
          ∑ S ∈ 𝒮.filter (fun S ↦ S.card = l), ((S.card : ℝ) / ((n : ℝ) ^ 2)) * (p ^ S.card) =
            ∑ _S ∈ 𝒮.filter (fun S ↦ S.card = l), ((l : ℝ) / ((n : ℝ) ^ 2)) * (p ^ l) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hl : S.card = l := (Finset.mem_filter.mp hS).2
        simp [hl]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hfeq, card_stallPatterns_with_involved_eq]
      push_cast
      ring

/-- **iBDD error-floor union bound** for a $K \times L$ stall-pattern grid, evaluated at the BSC
crossover probability $\delta(\sigma) = Q(1 / \sigma)$. -/
noncomputable def ibddGridUnionBound (t n K L : ℕ) (σ : ℝ) : ℝ :=
  gridUnionBound t n K L (bscCrossoverProb σ)

/-- Defining equation for `ibddGridUnionBound`. -/
theorem ibddGridUnionBound_def (t n K L : ℕ) (σ : ℝ) :
    ibddGridUnionBound t n K L σ = gridUnionBound t n K L (bscCrossoverProb σ) := rfl

/-- **Miscorrection-free ideal-iEaED error-floor union bound** for a $K \times L$ stall-pattern
grid, evaluated at the EaE channel error probability $\delta_{\mathrm{c}}(\mathsf{T}, \sigma) =
Q((\mathsf{T} + 1) / \sigma)$. -/
noncomputable def eaeGridUnionBound (t n K L : ℕ) (T σ : ℝ) : ℝ :=
  gridUnionBound t n K L (eaeErrorProb T σ)

/-- Defining equation for `eaeGridUnionBound`. -/
theorem eaeGridUnionBound_def (t n K L : ℕ) (T σ : ℝ) :
    eaeGridUnionBound t n K L T σ = gridUnionBound t n K L (eaeErrorProb T σ) := rfl

/-- Miscorrection-adjusted iBDD union bound obtained by replacing the BSC crossover probability
$\delta$ with $\delta + \zeta$, where $\zeta$ denotes the per-bit miscorrection probability. -/
noncomputable def ibddMiscorrectionGridUnionBound (t n K L : ℕ) (δ ζ : ℝ) : ℝ :=
  gridUnionBound t n K L (δ + ζ)

/-- Defining equation for `ibddMiscorrectionGridUnionBound`. -/
theorem ibddMiscorrectionGridUnionBound_def (t n K L : ℕ) (δ ζ : ℝ) :
    ibddMiscorrectionGridUnionBound t n K L δ ζ = gridUnionBound t n K L (δ + ζ) := rfl

/-- Accumulated error-floor union bound summed over grid dimensions $t + 1 \le K, L \le
K_{\max}$. -/
noncomputable def totalGridUnionBound (t n Kmax : ℕ) (p : ℝ) : ℝ :=
  ∑ K ∈ Finset.Icc (t + 1) Kmax, ∑ L ∈ Finset.Icc (t + 1) Kmax, gridUnionBound t n K L p

/-- Defining equation for `totalGridUnionBound`. -/
theorem totalGridUnionBound_def (t n Kmax : ℕ) (p : ℝ) :
    totalGridUnionBound t n Kmax p =
      ∑ K ∈ Finset.Icc (t + 1) Kmax, ∑ L ∈ Finset.Icc (t + 1) Kmax, gridUnionBound t n K L p :=
  rfl

/-- Accumulated iBDD error-floor union bound over $t + 1 \le K, L \le K_{\max}$. -/
noncomputable def totalIbddUnionBound (t n Kmax : ℕ) (σ : ℝ) : ℝ :=
  totalGridUnionBound t n Kmax (bscCrossoverProb σ)

/-- Defining equation for `totalIbddUnionBound`. -/
theorem totalIbddUnionBound_def (t n Kmax : ℕ) (σ : ℝ) :
    totalIbddUnionBound t n Kmax σ = totalGridUnionBound t n Kmax (bscCrossoverProb σ) := rfl

/-- Accumulated miscorrection-free ideal-iEaED error-floor union bound over
$t + 1 \le K, L \le K_{\max}$. -/
noncomputable def totalEaeUnionBound (t n Kmax : ℕ) (T σ : ℝ) : ℝ :=
  totalGridUnionBound t n Kmax (eaeErrorProb T σ)

/-- Defining equation for `totalEaeUnionBound`. -/
theorem totalEaeUnionBound_def (t n Kmax : ℕ) (T σ : ℝ) :
    totalEaeUnionBound t n Kmax T σ = totalGridUnionBound t n Kmax (eaeErrorProb T σ) := rfl

/-- **Exact sum-over-stall-patterns representation of `totalGridUnionBound`**: accumulating
`gridUnionBound` over $t + 1 \le K, L \le K_{\max}$ equals summing $\frac{|\mathcal{S}|}{n^2}
p^{|\mathcal{S}|}$ over all nonempty error-only stall patterns $\mathcal{S} \subseteq
\mathrm{Fin}\,n \times \mathrm{Fin}\,n$ with at most $K_{\max}$ involved rows and at most $K_{\max}$
involved columns. -/
theorem totalGridUnionBound_eq_sum_stallPatterns (t n Kmax : ℕ) (p : ℝ) :
    totalGridUnionBound t n Kmax p =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n × Fin n) ↦
          S.Nonempty ∧ IsErrorOnlyStallPattern t S ∧
            (involvedRows S).card ≤ Kmax ∧ (involvedCols S).card ≤ Kmax),
        ((S.card : ℝ) / ((n : ℝ) ^ 2)) * (p ^ S.card) := by
  let 𝒯 : Finset (Finset (Fin n × Fin n)) :=
    Finset.univ.filter fun S ↦
      S.Nonempty ∧ IsErrorOnlyStallPattern t S ∧
        (involvedRows S).card ≤ Kmax ∧ (involvedCols S).card ≤ Kmax
  let ℐ : Finset (ℕ × ℕ) := Finset.Icc (t + 1) Kmax ×ˢ Finset.Icc (t + 1) Kmax
  have hmaps : ∀ S ∈ 𝒯, ((involvedRows S).card, (involvedCols S).card) ∈ ℐ := by
    intro S hS
    simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hgeR, hgeC⟩ := involvedRows_and_involvedCols_ge_of_nonempty hS.2.1 hS.1
    simp [ℐ, hgeR, hgeC, hS.2.2.1, hS.2.2.2]
  rw [show (Finset.univ.filter (fun S : Finset (Fin n × Fin n) ↦
      S.Nonempty ∧ IsErrorOnlyStallPattern t S ∧
        (involvedRows S).card ≤ Kmax ∧ (involvedCols S).card ≤ Kmax)) = 𝒯 from rfl]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, totalGridUnionBound_def, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun ⟨K, L⟩ hKL ↦ ?_
  simp only [ℐ, Finset.mem_product, Finset.mem_Icc] at hKL
  rw [gridUnionBound_eq_sum_stallPatterns]
  congr 1
  ext S
  simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨hS, rfl, rfl⟩
    have hRne : (involvedRows S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hRne
    obtain ⟨j, hj⟩ := mem_involvedRows_iff.mp hi
    exact ⟨⟨⟨(i, j), mem_rowSlice_iff.mp hj⟩, hS, hKL.1.2, hKL.2.2⟩, rfl, rfl⟩
  · rintro ⟨⟨_, hS, _, _⟩, rfl, rfl⟩
    exact ⟨hS, rfl, rfl⟩

/-- At erasure threshold $\mathsf{T} = 0$, the per-grid ideal-iEaED union bound reduces identically
to the iBDD union bound. -/
@[simp, grind =]
theorem eaeGridUnionBound_zero (t n K L : ℕ) (σ : ℝ) :
    eaeGridUnionBound t n K L 0 σ = ibddGridUnionBound t n K L σ := by
  rw [eaeGridUnionBound_def, ibddGridUnionBound_def, eaeErrorProb_zero]

/-- At erasure threshold $\mathsf{T} = 0$, the accumulated ideal-iEaED union bound reduces
identically to the accumulated iBDD union bound. -/
@[simp, grind =]
theorem totalEaeUnionBound_zero (t n Kmax : ℕ) (σ : ℝ) :
    totalEaeUnionBound t n Kmax 0 σ = totalIbddUnionBound t n Kmax σ := by
  rw [totalEaeUnionBound_def, totalIbddUnionBound_def, eaeErrorProb_zero]

/-- At zero miscorrection offset $\zeta = 0$ and $\delta = \mathrm{bscCrossoverProb}\,\sigma$, the
miscorrection-adjusted bound reduces to `ibddGridUnionBound`. -/
@[simp, grind =]
theorem ibddMiscorrectionGridUnionBound_zero_right (t n K L : ℕ) (σ : ℝ) :
    ibddMiscorrectionGridUnionBound t n K L (bscCrossoverProb σ) 0 =
      ibddGridUnionBound t n K L σ := by
  rw [ibddMiscorrectionGridUnionBound_def, add_zero, ibddGridUnionBound_def]

/-- For $p \ge 0$, the per-grid union bound is nonnegative. -/
theorem gridUnionBound_nonneg (t n K L : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ gridUnionBound t n K L p := by
  rw [gridUnionBound_def]
  refine Finset.sum_nonneg fun l _ ↦ ?_
  positivity

/-- For $p \ge 0$, the accumulated union bound is nonnegative. -/
theorem totalGridUnionBound_nonneg (t n Kmax : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ totalGridUnionBound t n Kmax p := by
  rw [totalGridUnionBound_def]
  exact Finset.sum_nonneg fun K _ ↦ Finset.sum_nonneg fun L _ ↦ gridUnionBound_nonneg t n K L hp

/-- `gridUnionBound t n K L` is monotonically nondecreasing in the error probability $p \in
[0, \infty)$. -/
theorem monotoneOn_gridUnionBound (t n K L : ℕ) :
    MonotoneOn (gridUnionBound t n K L) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ _ hle
  rw [gridUnionBound_def, gridUnionBound_def]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hcoeff :
      0 ≤ (n.choose K : ℝ) * (n.choose L : ℝ) * ((l : ℝ) / ((n : ℝ) ^ 2)) *
        (stallPatternCountGrid t K L l : ℝ) := by
    positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp₁ hle l) hcoeff

/-- `totalGridUnionBound t n Kmax` is monotonically nondecreasing in $p \in [0, \infty)$. -/
theorem monotoneOn_totalGridUnionBound (t n Kmax : ℕ) :
    MonotoneOn (totalGridUnionBound t n Kmax) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ hp₂ hle
  rw [totalGridUnionBound_def, totalGridUnionBound_def]
  exact Finset.sum_le_sum fun K _ ↦ Finset.sum_le_sum fun L _ ↦
    monotoneOn_gridUnionBound t n K L hp₁ hp₂ hle

/-- Whenever $t + 1 \le K \le n$ and $t + 1 \le L \le n$, `gridUnionBound t n K L` is strictly
increasing on $[0, \infty)$ because the minimum-size term $l = (t + 1)\max\{K, L\}$ has strictly
positive combinatorial multiplicity. -/
theorem strictMonoOn_gridUnionBound {t n K L : ℕ}
    (hK : t + 1 ≤ K) (hKn : K ≤ n) (hL : t + 1 ≤ L) (hLn : L ≤ n) :
    StrictMonoOn (gridUnionBound t n K L) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ _ hlt
  rw [gridUnionBound_def, gridUnionBound_def]
  let l₀ : ℕ := (t + 1) * max K L
  have hl₀_mem : l₀ ∈ Finset.Icc ((t + 1) * max K L) (K * L) := by
    refine Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩
    dsimp only [l₀]
    rcases le_total K L with hKL | hLK
    · rw [max_eq_right hKL]
      exact Nat.mul_le_mul_right L hK
    · rw [max_eq_left hLK, Nat.mul_comm]
      exact Nat.mul_le_mul_left K hL
  refine Finset.sum_lt_sum (fun l _ ↦ ?_) ⟨l₀, hl₀_mem, ?_⟩
  · have hcoeff :
        0 ≤ (n.choose K : ℝ) * (n.choose L : ℝ) * ((l : ℝ) / ((n : ℝ) ^ 2)) *
          (stallPatternCountGrid t K L l : ℝ) := by
      positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp₁ hlt.le l) hcoeff
  · have hchooseK : (0 : ℝ) < (n.choose K : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hKn)
    have hchooseL : (0 : ℝ) < (n.choose L : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hLn)
    have hl₀_pos : 0 < l₀ := Nat.mul_pos (Nat.succ_pos t) (by omega)
    have hn_pos : 0 < n := by omega
    have hM_pos : 0 < stallPatternCountGrid t K L l₀ := by
      have heq : l₀ = minStallPatternSize t K L := by
        dsimp only [l₀]
        rw [minStallPatternSize_def, Nat.mul_comm]
      rw [heq]
      exact stallPatternCountGrid_minStallPatternSize_pos hK hL
    have hcoeff_pos :
        0 < (n.choose K : ℝ) * (n.choose L : ℝ) * ((l₀ : ℝ) / ((n : ℝ) ^ 2)) *
          (stallPatternCountGrid t K L l₀ : ℝ) := by
      have hM_cast : (0 : ℝ) < (stallPatternCountGrid t K L l₀ : ℝ) := Nat.cast_pos.mpr hM_pos
      have hl₀_cast : (0 : ℝ) < (l₀ : ℝ) := Nat.cast_pos.mpr hl₀_pos
      have hn_cast : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      positivity
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hp₁ (by omega)) hcoeff_pos

/-- Whenever $t + 1 \le n$ and $t + 1 \le K_{\max}$, `totalGridUnionBound t n Kmax` is strictly
increasing on $[0, \infty)$. -/
theorem strictMonoOn_totalGridUnionBound {t n Kmax : ℕ}
    (hn : t + 1 ≤ n) (hKmax : t + 1 ≤ Kmax) :
    StrictMonoOn (totalGridUnionBound t n Kmax) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  rw [totalGridUnionBound_def, totalGridUnionBound_def]
  have hmem : t + 1 ∈ Finset.Icc (t + 1) Kmax := Finset.mem_Icc.mpr ⟨le_rfl, hKmax⟩
  refine Finset.sum_lt_sum (fun K _ ↦ Finset.sum_le_sum fun L _ ↦
      monotoneOn_gridUnionBound t n K L hp₁ hp₂ hlt.le) ⟨t + 1, hmem, ?_⟩
  refine Finset.sum_lt_sum (fun L _ ↦ monotoneOn_gridUnionBound t n (t + 1) L hp₁ hp₂ hlt.le)
    ⟨t + 1, hmem, strictMonoOn_gridUnionBound le_rfl hn le_rfl hn hp₁ hp₂ hlt⟩

/-- For fixed noise standard deviation $\sigma > 0$, `eaeGridUnionBound t n K L T σ` is
monotonically nonincreasing in the erasure threshold $\mathsf{T}$. -/
theorem antitone_eaeGridUnionBound (t n K L : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Antitone fun T ↦ eaeGridUnionBound t n K L T σ := by
  intro T₁ T₂ hle
  dsimp only
  rw [eaeGridUnionBound_def, eaeGridUnionBound_def]
  exact monotoneOn_gridUnionBound t n K L
    (eaeErrorProb_nonneg T₂ σ) (eaeErrorProb_nonneg T₁ σ)
    ((strictAnti_eaeErrorProb hσ).antitone hle)

/-- For fixed noise standard deviation $\sigma > 0$, `totalEaeUnionBound t n Kmax T σ` is
monotonically nonincreasing in the erasure threshold $\mathsf{T}$. -/
theorem antitone_totalEaeUnionBound (t n Kmax : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Antitone fun T ↦ totalEaeUnionBound t n Kmax T σ := by
  intro T₁ T₂ hle
  dsimp only
  rw [totalEaeUnionBound_def, totalEaeUnionBound_def]
  exact monotoneOn_totalGridUnionBound t n Kmax
    (eaeErrorProb_nonneg T₂ σ) (eaeErrorProb_nonneg T₁ σ)
    ((strictAnti_eaeErrorProb hσ).antitone hle)

/-- **Strict decrease of the per-grid ideal-iEaED union bound with erasure threshold $\mathsf{T}$**:
whenever $t + 1 \le K \le n$, $t + 1 \le L \le n$, and $\sigma > 0$, increasing $\mathsf{T}$
strictly lowers `eaeGridUnionBound t n K L T σ`. -/
theorem strictAnti_eaeGridUnionBound {t n K L : ℕ}
    (hK : t + 1 ≤ K) (hKn : K ≤ n) (hL : t + 1 ≤ L) (hLn : L ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    StrictAnti fun T ↦ eaeGridUnionBound t n K L T σ := by
  intro T₁ T₂ hlt
  dsimp only
  rw [eaeGridUnionBound_def, eaeGridUnionBound_def]
  exact strictMonoOn_gridUnionBound hK hKn hL hLn
    (eaeErrorProb_nonneg T₂ σ) (eaeErrorProb_nonneg T₁ σ)
    (strictAnti_eaeErrorProb hσ hlt)

/-- **Strict decrease of the minimum-stall-pattern ideal-iEaED union bound**: when $t + 1 \le n$
and $\sigma > 0$, `eaeGridUnionBound t n (t + 1) (t + 1) T σ` is strictly decreasing in
$\mathsf{T}$. -/
theorem strictAnti_eaeGridUnionBound_min {t n : ℕ} (hn : t + 1 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    StrictAnti fun T ↦ eaeGridUnionBound t n (t + 1) (t + 1) T σ :=
  strictAnti_eaeGridUnionBound le_rfl hn le_rfl hn hσ

/-- **Strict decrease of the accumulated ideal-iEaED union bound**: when $t + 1 \le n$,
$t + 1 \le K_{\max}$, and $\sigma > 0$, `totalEaeUnionBound t n Kmax T σ` is strictly decreasing in
the erasure threshold $\mathsf{T}$. -/
theorem strictAnti_totalEaeUnionBound {t n Kmax : ℕ}
    (hn : t + 1 ≤ n) (hKmax : t + 1 ≤ Kmax) {σ : ℝ} (hσ : 0 < σ) :
    StrictAnti fun T ↦ totalEaeUnionBound t n Kmax T σ := by
  intro T₁ T₂ hlt
  dsimp only
  rw [totalEaeUnionBound_def, totalEaeUnionBound_def]
  exact strictMonoOn_totalGridUnionBound hn hKmax
    (eaeErrorProb_nonneg T₂ σ) (eaeErrorProb_nonneg T₁ σ)
    (strictAnti_eaeErrorProb hσ hlt)

/-- Adding a positive per-bit miscorrection probability $\zeta > 0$ to $\delta = Q(1 / \sigma)$
strictly increases the iBDD union bound whenever $t + 1 \le K, L \le n$. -/
theorem ibddGridUnionBound_lt_ibddMiscorrectionGridUnionBound
    {t n K L : ℕ} (hK : t + 1 ≤ K) (hKn : K ≤ n) (hL : t + 1 ≤ L) (hLn : L ≤ n)
    (σ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ibddGridUnionBound t n K L σ <
      ibddMiscorrectionGridUnionBound t n K L (bscCrossoverProb σ) ζ := by
  rw [ibddGridUnionBound_def, ibddMiscorrectionGridUnionBound_def]
  have hδ : 0 ≤ bscCrossoverProb σ := (bscCrossoverProb_pos σ).le
  have hδζ : 0 ≤ bscCrossoverProb σ + ζ := by linarith
  exact strictMonoOn_gridUnionBound hK hKn hL hLn hδ hδζ (by linarith)

end UnionBounds

end Papers.arxiv_2607_13719
