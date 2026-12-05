module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Salo, Ingrid Vukusic, Charlie Wilson,
   "Avoiding abelian squares with three colours in the continuous setting", arXiv:2610.28376,
   https://arxiv.org/abs/2610.28376. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28376.SquareAreas

/-!
# Induction-Step Containment for Unmodified Square Areas

This module formalizes the unmodified-interval splitting lemma for square areas of types
$\mathrm{a}_{X,Y,Z}$, $\mathrm{b}^{\mathrm{left}}_{X,Y,Z}$, and
$\mathrm{b}^{\mathrm{right}}_{X,Y,Z}$, showing that any abelian square of a nearby colouring $h$
inside $I \pm \varepsilon$ must lie in one of three smaller intervals, together with a unified
`SquareArea` wrapper under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.28376».lem_no_mod_typeA`: containment lemma for an unmodified
  type-$\mathrm{a}$ square area.
- `Papers.«arxiv-2610.28376».lem_no_mod_typeBl`: containment lemma for an unmodified
  type-$\mathrm{b}^{\mathrm{left}}$ square area.
- `Papers.«arxiv-2610.28376».lem_no_mod_typeBr`: containment lemma for an unmodified
  type-$\mathrm{b}^{\mathrm{right}}$ square area.
- `Papers.«arxiv-2610.28376».lem_no_mod`: unified `SquareArea` containment wrapper dispatching on
  `I.kind`.

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Subsection 4.5 ("Intervals that
  are not modified", `lem:no-mod`, `eq:no-mod`).

-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set
open scoped ENNReal

/-- Induction-step containment lemma for an unmodified type-$\mathrm{a}_{X,Y,Z}$ square area: if
$I = [x, y]$ is a type-$\mathrm{a}$ square area for $g$ with margin
$0 < \varepsilon \le (y - x)/100$, $0 \le \varepsilon' < \varepsilon$, and
$d_{\mathbb{R}}(h, g) \le \varepsilon'$, then every abelian square $U \subseteq I \pm \varepsilon$
of $h$ is contained in $[x - \varepsilon, x + \varepsilon']$, $I \pm \varepsilon'$, or
$[y - \varepsilon', y + \varepsilon]$. -/
theorem lem_no_mod_typeA {g h : ℝ → Colour} {x y ε ε' : ℝ} {X Y Z : Colour} {U : Set ℝ}
    (hg : NullMeasurable g volume) (hh : NullMeasurable h volume)
    (hA : IsTypeAWit g x y ε X Y Z) (hε_le : ε ≤ (y - x) / 100)
    (hε'_nonneg : 0 ≤ ε') (hε'_lt : ε' < ε)
    (hdist : distReal h g ≤ ENNReal.ofReal ε')
    (hU_sub : U ⊆ expandIcc (Icc x y) ε) (hU_sq : IsAbelianSquare h U) :
    U ⊆ Icc (x - ε) (x + ε') ∨
      U ⊆ expandIcc (Icc x y) ε' ∨
      U ⊆ Icc (y - ε') (y + ε) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hn1, hn2, hn3⟩
  obtain ⟨m, l, hl, rfl, _⟩ := hU_sq.exists_mid_len
  have hperm := hA.isColourPerm
  rw [isColourPerm_iff] at hperm
  rcases hperm with ⟨hXY, hYZ, hXZ⟩
  have hxy : x < y := hA.lt
  rw [expandIcc_Icc hxy.le ε] at hU_sub
  rw [expandIcc_Icc hxy.le ε'] at hn2
  have hml_ge : x - ε ≤ m - l := (hU_sub ⟨le_rfl, by linarith⟩).1
  have hmpl_le : m + l ≤ y + ε := (hU_sub ⟨by linarith, le_rfl⟩).2
  have hcontra : ∀ W : Colour, ε' < |colourLeft W (Icc (m - l) (m + l)) g -
      colourRight W (Icc (m - l) (m + l)) g| → False := fun W himb ↦
    not_isAbelianSquare_of_distReal_imbalance hh hg hε'_nonneg hdist himb hU_sq
  by_cases hm1 : m ≤ x
  · have hm_gt : x + ε' < m + l := by
      by_contra hle; exact hn1 (Icc_subset_Icc hml_ge (not_lt.mp hle))
    have hL : colourLeft Y (Icc (m - l) (m + l)) g = 0 := by
      refine colourLeft_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
      rw [hA.eq_X ⟨hml_ge.trans ht.1, ht.2.trans_le hm1⟩]
      exact hXY
    have hR : ε' < colourRight Y (Icc (m - l) (m + l)) g := by
      let b := min (m + l) y
      have hxb : x + ε' < b := lt_min hm_gt (by linarith [hA.eps_pos])
      have hle := le_colourRight_of_Ico hm1 (min_le_left _ _) (by linarith)
        (g := g) (W := Y) fun t ht ↦ hA.eq_Y ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
      linarith
    exact hcontra Y
      (by rw [hL, zero_sub, abs_neg, abs_of_nonneg (colourRight_nonneg _ _ _)]; exact hR)
  · push Not at hm1
    by_cases hm2 : m ≤ y
    · by_cases h2a : m - l < x - ε'
      · have hL : ε' < colourLeft X (Icc (m - l) (m + l)) g := by
          have hle := le_colourLeft_of_Ico (a := m - l) (b := x) le_rfl hm1.le (by linarith)
            (g := g) (W := X) fun t ht ↦ hA.eq_X ⟨hml_ge.trans ht.1, ht.2⟩
          linarith
        have hR : colourRight X (Icc (m - l) (m + l)) g = 0 := by
          refine colourRight_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
          have htx : x ≤ t := hm1.le.trans ht.1
          have hty : t < y + ε := ht.2.trans_le hmpl_le
          rcases lt_or_ge t y with hty' | hyt
          · rw [hA.eq_Y ⟨htx, hty'⟩]; exact hXY.symm
          · rw [hA.eq_Z ⟨hyt, hty⟩]; exact hXZ.symm
        exact hcontra X
          (by rw [hR, sub_zero, abs_of_nonneg (colourLeft_nonneg _ _ _)]; exact hL)
      · push Not at h2a
        have h2b : y + ε' < m + l := by
          by_contra hle; exact hn2 (Icc_subset_Icc h2a (not_lt.mp hle))
        have hL : colourLeft Z (Icc (m - l) (m + l)) g = 0 := by
          refine colourLeft_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
          rcases lt_or_ge t x with htx | hxt
          · rw [hA.eq_X ⟨hml_ge.trans ht.1, htx⟩]; exact hXZ
          · rw [hA.eq_Y ⟨hxt, ht.2.trans_le hm2⟩]; exact hYZ
        have hR : ε' < colourRight Z (Icc (m - l) (m + l)) g := by
          have hle := le_colourRight_of_Ico (a := y) (b := m + l) hm2 le_rfl (by linarith)
            (g := g) (W := Z) fun t ht ↦ hA.eq_Z ⟨ht.1, ht.2.trans_le hmpl_le⟩
          linarith
        exact hcontra Z
          (by rw [hL, zero_sub, abs_neg, abs_of_nonneg (colourRight_nonneg _ _ _)]; exact hR)
    · push Not at hm2
      have hm3 : m - l < y - ε' := by
        by_contra hge; exact hn3 (Icc_subset_Icc (not_lt.mp hge) hmpl_le)
      have hR : colourRight Y (Icc (m - l) (m + l)) g = 0 := by
        refine colourRight_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
        rw [hA.eq_Z ⟨hm2.le.trans ht.1, ht.2.trans_le hmpl_le⟩]
        exact hYZ.symm
      have hL : ε' < colourLeft Y (Icc (m - l) (m + l)) g := by
        let a := max (m - l) x
        have ha_le : a ≤ y := max_le (by linarith) hxy.le
        have hle := le_colourLeft_of_Ico (a := a) (b := y) (le_max_left _ _) hm2.le ha_le
          (g := g) (W := Y) fun t ht ↦ hA.eq_Y ⟨(le_max_right _ _).trans ht.1, ht.2⟩
        have hlt : ε' < y - a := by
          rcases le_total (m - l) x with hca | hca
          · rw [show a = x from max_eq_right hca]; linarith [hA.eps_pos]
          · rw [show a = m - l from max_eq_left hca]; linarith
        linarith
      exact hcontra Y
        (by rw [hR, sub_zero, abs_of_nonneg (colourLeft_nonneg _ _ _)]; exact hL)

/-- Induction-step containment lemma for an unmodified type-$\mathrm{b}^{\mathrm{left}}_{X,Y,Z}$
square area: if $I = [x, y]$ is a type-$\mathrm{b}^{\mathrm{left}}$ square area for $g$ with inner
offset $r$, margin $0 < \varepsilon \le \min\{r, (y - r) - (x + r)\}/100$,
$0 \le \varepsilon' < \varepsilon$, and $d_{\mathbb{R}}(h, g) \le \varepsilon'$, then every
abelian square $U \subseteq I \pm \varepsilon$ of $h$ is contained in
$[x - \varepsilon, x + \varepsilon']$, $I \pm \varepsilon'$, or
$[y - r - \varepsilon', y + \varepsilon]$. -/
theorem lem_no_mod_typeBl {g h : ℝ → Colour} {x y ε r ε' : ℝ} {X Y Z : Colour} {U : Set ℝ}
    (hg : NullMeasurable g volume) (hh : NullMeasurable h volume)
    (hB : IsTypeBlWit g x y ε r X Y Z)
    (hε_le : ε ≤ min r ((y - r) - (x + r)) / 100)
    (hε'_nonneg : 0 ≤ ε') (hε'_lt : ε' < ε)
    (hdist : distReal h g ≤ ENNReal.ofReal ε')
    (hU_sub : U ⊆ expandIcc (Icc x y) ε) (hU_sq : IsAbelianSquare h U) :
    U ⊆ Icc (x - ε) (x + ε') ∨
      U ⊆ expandIcc (Icc x y) ε' ∨
      U ⊆ Icc (y - r - ε') (y + ε) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hn1, hn2, hn3⟩
  obtain ⟨m, l, hl, rfl, _⟩ := hU_sq.exists_mid_len
  have hperm := hB.isColourPerm
  rw [isColourPerm_iff] at hperm
  rcases hperm with ⟨hXY, hYZ, hXZ⟩
  have hxy : x < y := hB.lt
  rw [expandIcc_Icc hxy.le ε] at hU_sub
  rw [expandIcc_Icc hxy.le ε'] at hn2
  have hml_ge : x - ε ≤ m - l := (hU_sub ⟨le_rfl, by linarith⟩).1
  have hmpl_le : m + l ≤ y + ε := (hU_sub ⟨by linarith, le_rfl⟩).2
  have hε_r : ε ≤ r / 100 := by linarith [min_le_left r ((y - r) - (x + r))]
  have hε_uv : ε ≤ ((y - r) - (x + r)) / 100 := by
    linarith [min_le_right r ((y - r) - (x + r))]
  have hcontra : ∀ W : Colour, ε' < |colourLeft W (Icc (m - l) (m + l)) g -
      colourRight W (Icc (m - l) (m + l)) g| → False := fun W himb ↦
    not_isAbelianSquare_of_distReal_imbalance hh hg hε'_nonneg hdist himb hU_sq
  by_cases hm1 : m ≤ x
  · have hm_gt : x + ε' < m + l := by
      by_contra hle; exact hn1 (Icc_subset_Icc hml_ge (not_lt.mp hle))
    have hL : colourLeft Y (Icc (m - l) (m + l)) g = 0 := by
      refine colourLeft_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
      rw [hB.eq_X ⟨hml_ge.trans ht.1, ht.2.trans_le hm1⟩]
      exact hXY
    have hR : ε' < colourRight Y (Icc (m - l) (m + l)) g := by
      let b := min (m + l) (x + r)
      have hxb : x + ε' < b := lt_min hm_gt (by linarith [hB.eps_pos])
      have hle := le_colourRight_of_Ico hm1 (min_le_left _ _) (by linarith)
        (g := g) (W := Y) fun t ht ↦ hB.eq_Y_left ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
      linarith
    exact hcontra Y
      (by rw [hL, zero_sub, abs_neg, abs_of_nonneg (colourRight_nonneg _ _ _)]; exact hR)
  · push Not at hm1
    by_cases hm2 : m ≤ y - r
    · by_cases h2a : m - l < x - ε'
      · have hL : ε' < colourLeft X (Icc (m - l) (m + l)) g := by
          have hle := le_colourLeft_of_Ico (a := m - l) (b := x) le_rfl hm1.le (by linarith)
            (g := g) (W := X) fun t ht ↦ hB.eq_X ⟨hml_ge.trans ht.1, ht.2⟩
          linarith
        have hR : colourRight X (Icc (m - l) (m + l)) g = 0 := by
          refine colourRight_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
          have htx : x ≤ t := hm1.le.trans ht.1
          have hty : t < y + ε := ht.2.trans_le hmpl_le
          rcases lt_or_ge t (x + r) with htu | hut
          · rw [hB.eq_Y_left ⟨htx, htu⟩]; exact hXY.symm
          · rcases lt_or_ge t (y - r) with htv | hvt
            · rw [hB.eq_Z ⟨hut, htv⟩]; exact hXZ.symm
            · rw [hB.eq_Y_right ⟨hvt, hty⟩]; exact hXY.symm
        exact hcontra X
          (by rw [hR, sub_zero, abs_of_nonneg (colourLeft_nonneg _ _ _)]; exact hL)
      · push Not at h2a
        have h2b : y + ε' < m + l := by
          by_contra hle; exact hn2 (Icc_subset_Icc h2a (not_lt.mp hle))
        have hR : r + ε' < colourRight Y (Icc (m - l) (m + l)) g := by
          have hle := le_colourRight_of_Ico (a := y - r) (b := m + l) hm2 le_rfl
            (by linarith [hB.r_pos]) (g := g) (W := Y) fun t ht ↦
            hB.eq_Y_right ⟨ht.1, ht.2.trans_le hmpl_le⟩
          linarith
        have hL : colourLeft Y (Icc (m - l) (m + l)) g ≤ r := by
          have hle : colourLeft Y (Icc (m - l) (m + l)) g ≤ (x + r) - x := by
            refine colourLeft_le_of_Ico hl.le (by linarith [hB.r_pos]) fun t ht hgt ↦ ⟨?_, ?_⟩
            · by_contra htx
              rw [hB.eq_X ⟨hml_ge.trans ht.1, not_le.mp htx⟩] at hgt
              exact hXY hgt
            · by_contra htu
              rw [hB.eq_Z ⟨not_lt.mp htu, ht.2.trans_le hm2⟩] at hgt
              exact hYZ.symm hgt
          linarith
        have himb : ε' < colourRight Y (Icc (m - l) (m + l)) g -
            colourLeft Y (Icc (m - l) (m + l)) g := by linarith
        exact hcontra Y (lt_of_lt_of_le himb (by rw [abs_sub_comm]; exact le_abs_self _))
    · push Not at hm2
      have hm3 : m - l < y - r - ε' := by
        by_contra hge; exact hn3 (Icc_subset_Icc (not_lt.mp hge) hmpl_le)
      have hR : colourRight Z (Icc (m - l) (m + l)) g = 0 := by
        refine colourRight_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
        rw [hB.eq_Y_right ⟨hm2.le.trans ht.1, ht.2.trans_le hmpl_le⟩]
        exact hYZ
      have hL : ε' < colourLeft Z (Icc (m - l) (m + l)) g := by
        let a := max (m - l) (x + r)
        have ha_le : a ≤ y - r := max_le (by linarith) hB.u_lt_v.le
        have hle := le_colourLeft_of_Ico (a := a) (b := y - r) (le_max_left _ _) hm2.le ha_le
          (g := g) (W := Z) fun t ht ↦ hB.eq_Z ⟨(le_max_right _ _).trans ht.1, ht.2⟩
        have hlt : ε' < (y - r) - a := by
          rcases le_total (m - l) (x + r) with hca | hca
          · rw [show a = x + r from max_eq_right hca]; linarith [hB.eps_pos]
          · rw [show a = m - l from max_eq_left hca]; linarith
        linarith
      exact hcontra Z
        (by rw [hR, sub_zero, abs_of_nonneg (colourLeft_nonneg _ _ _)]; exact hL)

/-- Induction-step containment lemma for an unmodified type-$\mathrm{b}^{\mathrm{right}}_{X,Y,Z}$
square area: if $I = [x, y]$ is a type-$\mathrm{b}^{\mathrm{right}}$ square area for $g$ with
inner offset $r$, margin $0 < \varepsilon \le \min\{r, (y - r) - (x + r)\}/100$,
$0 \le \varepsilon' < \varepsilon$, and $d_{\mathbb{R}}(h, g) \le \varepsilon'$, then every
abelian square $U \subseteq I \pm \varepsilon$ of $h$ is contained in
$[x - \varepsilon, x + r + \varepsilon']$, $I \pm \varepsilon'$, or
$[y - \varepsilon', y + \varepsilon]$. -/
theorem lem_no_mod_typeBr {g h : ℝ → Colour} {x y ε r ε' : ℝ} {X Y Z : Colour} {U : Set ℝ}
    (hg : NullMeasurable g volume) (hh : NullMeasurable h volume)
    (hB : IsTypeBrWit g x y ε r X Y Z)
    (hε_le : ε ≤ min r ((y - r) - (x + r)) / 100)
    (hε'_nonneg : 0 ≤ ε') (hε'_lt : ε' < ε)
    (hdist : distReal h g ≤ ENNReal.ofReal ε')
    (hU_sub : U ⊆ expandIcc (Icc x y) ε) (hU_sq : IsAbelianSquare h U) :
    U ⊆ Icc (x - ε) (x + r + ε') ∨
      U ⊆ expandIcc (Icc x y) ε' ∨
      U ⊆ Icc (y - ε') (y + ε) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hn1, hn2, hn3⟩
  obtain ⟨m, l, hl, rfl, _⟩ := hU_sq.exists_mid_len
  have hperm := hB.isColourPerm
  rw [isColourPerm_iff] at hperm
  rcases hperm with ⟨hXY, hYZ, hXZ⟩
  have hxy : x < y := hB.lt
  rw [expandIcc_Icc hxy.le ε] at hU_sub
  rw [expandIcc_Icc hxy.le ε'] at hn2
  have hml_ge : x - ε ≤ m - l := (hU_sub ⟨le_rfl, by linarith⟩).1
  have hmpl_le : m + l ≤ y + ε := (hU_sub ⟨by linarith, le_rfl⟩).2
  have hε_r : ε ≤ r / 100 := by linarith [min_le_left r ((y - r) - (x + r))]
  have hε_uv : ε ≤ ((y - r) - (x + r)) / 100 := by
    linarith [min_le_right r ((y - r) - (x + r))]
  have hcontra : ∀ W : Colour, ε' < |colourLeft W (Icc (m - l) (m + l)) g -
      colourRight W (Icc (m - l) (m + l)) g| → False := fun W himb ↦
    not_isAbelianSquare_of_distReal_imbalance hh hg hε'_nonneg hdist himb hU_sq
  by_cases hm1 : m ≤ x + r
  · have hm_gt : x + r + ε' < m + l := by
      by_contra hle; exact hn1 (Icc_subset_Icc hml_ge (not_lt.mp hle))
    have hL : colourLeft Z (Icc (m - l) (m + l)) g = 0 := by
      refine colourLeft_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
      rw [hB.eq_Y_left ⟨hml_ge.trans ht.1, ht.2.trans_le hm1⟩]
      exact hYZ
    have hR : ε' < colourRight Z (Icc (m - l) (m + l)) g := by
      let b := min (m + l) (y - r)
      have hub : x + r + ε' < b := lt_min hm_gt (by linarith [hB.eps_pos])
      have hle := le_colourRight_of_Ico hm1 (min_le_left _ _) (by linarith)
        (g := g) (W := Z) fun t ht ↦ hB.eq_Z ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
      linarith
    exact hcontra Z
      (by rw [hL, zero_sub, abs_neg, abs_of_nonneg (colourRight_nonneg _ _ _)]; exact hR)
  · push Not at hm1
    by_cases hm2 : m ≤ y
    · by_cases h2a : y + ε' < m + l
      · have hR : ε' < colourRight X (Icc (m - l) (m + l)) g := by
          have hle := le_colourRight_of_Ico (a := y) (b := m + l) hm2 le_rfl (by linarith)
            (g := g) (W := X) fun t ht ↦ hB.eq_X ⟨ht.1, ht.2.trans_le hmpl_le⟩
          linarith
        have hL : colourLeft X (Icc (m - l) (m + l)) g = 0 := by
          refine colourLeft_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
          have htx : x - ε ≤ t := hml_ge.trans ht.1
          have hty : t < y := ht.2.trans_le hm2
          rcases lt_or_ge t (x + r) with htu | hut
          · rw [hB.eq_Y_left ⟨htx, htu⟩]; exact hXY.symm
          · rcases lt_or_ge t (y - r) with htv | hvt
            · rw [hB.eq_Z ⟨hut, htv⟩]; exact hXZ.symm
            · rw [hB.eq_Y_right ⟨hvt, hty⟩]; exact hXY.symm
        exact hcontra X
          (by rw [hL, zero_sub, abs_neg, abs_of_nonneg (colourRight_nonneg _ _ _)]; exact hR)
      · push Not at h2a
        have h2b : m - l < x - ε' := by
          by_contra hge; exact hn2 (Icc_subset_Icc (not_lt.mp hge) h2a)
        have hL : r + ε' < colourLeft Y (Icc (m - l) (m + l)) g := by
          have hle := le_colourLeft_of_Ico (a := m - l) (b := x + r) le_rfl hm1.le
            (by linarith [hB.r_pos]) (g := g) (W := Y) fun t ht ↦
            hB.eq_Y_left ⟨hml_ge.trans ht.1, ht.2⟩
          linarith
        have hR : colourRight Y (Icc (m - l) (m + l)) g ≤ r := by
          have hle : colourRight Y (Icc (m - l) (m + l)) g ≤ y - (y - r) := by
            refine colourRight_le_of_Ico hl.le (by linarith [hB.r_pos]) fun t ht hgt ↦ ⟨?_, ?_⟩
            · by_contra htv
              rw [hB.eq_Z ⟨hm1.le.trans ht.1, not_le.mp htv⟩] at hgt
              exact hYZ.symm hgt
            · by_contra hty
              rw [hB.eq_X ⟨not_lt.mp hty, ht.2.trans_le hmpl_le⟩] at hgt
              exact hXY hgt
          linarith
        have himb : ε' < colourLeft Y (Icc (m - l) (m + l)) g -
            colourRight Y (Icc (m - l) (m + l)) g := by linarith
        exact hcontra Y (lt_of_lt_of_le himb (le_abs_self _))
    · push Not at hm2
      have hm3 : m - l < y - ε' := by
        by_contra hge; exact hn3 (Icc_subset_Icc (not_lt.mp hge) hmpl_le)
      have hR : colourRight Y (Icc (m - l) (m + l)) g = 0 := by
        refine colourRight_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
        rw [hB.eq_X ⟨hm2.le.trans ht.1, ht.2.trans_le hmpl_le⟩]
        exact hXY
      have hL : ε' < colourLeft Y (Icc (m - l) (m + l)) g := by
        let a := max (m - l) (y - r)
        have ha_le : a ≤ y := max_le (by linarith) (by linarith [hB.r_pos])
        have hle := le_colourLeft_of_Ico (a := a) (b := y) (le_max_left _ _) hm2.le ha_le
          (g := g) (W := Y) fun t ht ↦ hB.eq_Y_right ⟨(le_max_right _ _).trans ht.1, ht.2⟩
        have hlt : ε' < y - a := by
          rcases le_total (m - l) (y - r) with hca | hca
          · rw [show a = y - r from max_eq_right hca]; linarith [hB.eps_pos]
          · rw [show a = m - l from max_eq_left hca]; linarith
        linarith
      exact hcontra Y
        (by rw [hR, sub_zero, abs_of_nonneg (colourLeft_nonneg _ _ _)]; exact hL)

/-- Unified induction-step containment lemma for an unmodified `SquareArea`: dispatching on
`I.kind`, any abelian square $U \subseteq I \pm \varepsilon$ of a Lebesgue measurable colouring
$h$ with $d_{\mathbb{R}}(h, g) \le \varepsilon' < \varepsilon$ is contained in one of the three
type-matched sub-intervals. -/
theorem lem_no_mod {I : SquareArea} {g h : ℝ → Colour} {ε ε' : ℝ} {U : Set ℝ}
    (hg : NullMeasurable g volume) (hh : NullMeasurable h volume)
    (hI : I.ValidWit g ε)
    (hε_le : match I.kind with
      | .typeA => ε ≤ I.length / 100
      | .typeBl r => ε ≤ min r ((I.y - r) - (I.x + r)) / 100
      | .typeBr r => ε ≤ min r ((I.y - r) - (I.x + r)) / 100)
    (hε'_nonneg : 0 ≤ ε') (hε'_lt : ε' < ε)
    (hdist : distReal h g ≤ ENNReal.ofReal ε')
    (hU_sub : U ⊆ expandIcc I.set ε) (hU_sq : IsAbelianSquare h U) :
    match I.kind with
    | .typeA =>
        U ⊆ Icc (I.x - ε) (I.x + ε') ∨
          U ⊆ expandIcc I.set ε' ∨
          U ⊆ Icc (I.y - ε') (I.y + ε)
    | .typeBl r =>
        U ⊆ Icc (I.x - ε) (I.x + ε') ∨
          U ⊆ expandIcc I.set ε' ∨
          U ⊆ Icc (I.y - r - ε') (I.y + ε)
    | .typeBr r =>
        U ⊆ Icc (I.x - ε) (I.x + r + ε') ∨
          U ⊆ expandIcc I.set ε' ∨
          U ⊆ Icc (I.y - ε') (I.y + ε) := by
  cases hk : I.kind with
  | typeA =>
    rw [SquareArea.validWit_def, hk] at hI
    simp only [hk] at hε_le ⊢
    rw [SquareArea.length_eq] at hε_le
    rw [SquareArea.set_eq] at hU_sub ⊢
    exact lem_no_mod_typeA hg hh hI hε_le hε'_nonneg hε'_lt hdist hU_sub hU_sq
  | typeBl r =>
    rw [SquareArea.validWit_def, hk] at hI
    simp only [hk] at hε_le ⊢
    rw [SquareArea.set_eq] at hU_sub ⊢
    exact lem_no_mod_typeBl hg hh hI hε_le hε'_nonneg hε'_lt hdist hU_sub hU_sq
  | typeBr r =>
    rw [SquareArea.validWit_def, hk] at hI
    simp only [hk] at hε_le ⊢
    rw [SquareArea.set_eq] at hU_sub ⊢
    exact lem_no_mod_typeBr hg hh hI hε_le hε'_nonneg hε'_lt hdist hU_sub hU_sq

end Papers.arxiv_2610_28376
