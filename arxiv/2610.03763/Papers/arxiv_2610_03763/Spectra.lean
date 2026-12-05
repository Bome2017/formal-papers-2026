module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Arc-disjoint Hamiltonian
   paths in Cayley digraphs with a normal difference subgroup", arXiv:2610.03763 (v1),
   https://arxiv.org/abs/2610.03763v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03763.SectorLength
public import Papers.arxiv_2610_03763.Confinement
public import Papers.arxiv_2610_03763.Exceptional

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of Distances Between Hamiltonian Cut Spectra

This module combines the sector-filling and length bounds of normalized cut spectra (`SectorLength`)
with the abstract confinement theorem (`Confinement`) to classify all pairwise distances between
Hamiltonian cut spectra `cutSpectrum q A` and `cutSpectrum q C` on `ZMod q` (`arXiv:2610.03763v1`).
From this spectral classification we deduce the exact spectral-distance characterization of the
exceptional return-residue set `exceptionalSet q B`, the quadratic-monomial invariance
characterization of the odd central coefficient, and the multi-spectrum joint cut defect API
together with the `q = 20` pairwise-intersecting triple witness `[4, 6, 10]`.

## Main declarations

* `Papers.arxiv_2610_03763.two_mul_add_one_eq_zero_iff_central`:
  algebraic characterization `2 * D + 1 = 0 ↔ Odd q ∧ D = ((q - 1) / 2 : ℕ)`.
* `Papers.arxiv_2610_03763.setDist_cutSpectrum_central`,
  `Papers.arxiv_2610_03763.odd_and_eq_central_of_two_le_setDist`,
  `Papers.arxiv_2610_03763.setDist_cutSpectrum_of_even`,
  `Papers.arxiv_2610_03763.nonempty_inter_cutSpectrum_iff_of_even`,
  `Papers.arxiv_2610_03763.setDist_cutSpectrum_eq_zero_of_odd_ne_central`,
  `Papers.arxiv_2610_03763.nonempty_inter_cutSpectrum_of_odd_ne_central`,
  `Papers.arxiv_2610_03763.setDist_cutSpectrum_neg_sub_one_le_one`,
  `Papers.arxiv_2610_03763.exists_cutSpectrum_natDist_le_one_neg_sub_one`:
  complete pairwise distance classification for Hamiltonian cut spectra.
* `Papers.arxiv_2610_03763.mem_exceptionalSet_iff_one_lt_setDist`,
  `Papers.arxiv_2610_03763.notMem_exceptionalSet_iff_setDist_le_one`,
  `Papers.arxiv_2610_03763.exceptionalSet_eq_filter_setDist`:
  equivalence between `u ∈ exceptionalSet q B` and `1 < setDist (cutSpectrum q u)
  (cutSpectrum q (u - B))`.
* `Papers.arxiv_2610_03763.mem_stepLattice_vecLen_two_iff`,
  `Papers.arxiv_2610_03763.pow_val_mul_pow_succ_val_eq_one_iff`:
  characterizations of the odd central coefficient via length-two positive step-lattice vectors and
  degree-two mixed monomial invariance under a primitive `q`-th root of unity.
* `Papers.arxiv_2610_03763.jointCutDefect`,
  `Papers.arxiv_2610_03763.jointCutDefect_eq_zero_iff`,
  `Papers.arxiv_2610_03763.jointCutDefect_pair`,
  `Papers.arxiv_2610_03763.cutSpectrum_20_4`,
  `Papers.arxiv_2610_03763.cutSpectrum_20_6`,
  `Papers.arxiv_2610_03763.cutSpectrum_20_10`,
  `Papers.arxiv_2610_03763.pairwise_inter_20_4_6_10`,
  `Papers.arxiv_2610_03763.jointCutDefect_20_4_6_10`,
  `Papers.arxiv_2610_03763.cutProfile_20_4_6_10_at_13`:
  joint cut defect `\kappa(D_1, \ldots, D_m)` and the `q = 20` triple-spectrum Helly failure.

## Source correspondence

`main.tex` (`arXiv:2610.03763v1`):
* `\label{thm:spectra}`,
  `\label{eq:divisor-sum}` (and Section 4.3 proof): `setDist_cutSpectrum_central`,
  `odd_and_eq_central_of_two_le_setDist`, `setDist_cutSpectrum_of_even`,
  `nonempty_inter_cutSpectrum_iff_of_even`, `setDist_cutSpectrum_eq_zero_of_odd_ne_central`,
  `nonempty_inter_cutSpectrum_of_odd_ne_central`, `setDist_cutSpectrum_neg_sub_one_le_one`,
  `exists_cutSpectrum_natDist_le_one_neg_sub_one` (with degenerate distances exported in
  `CutBasics.setDist_cutSpectrum_zero` and `CutBasics.setDist_cutSpectrum_neg_one`).
* `\label{prop:failure}`, `\label{eq:failure-identity}`: `mem_exceptionalSet_iff_one_lt_setDist`,
  `notMem_exceptionalSet_iff_setDist_le_one`, `exceptionalSet_eq_filter_setDist`.
* Section 6.2 (the exceptional quadratic relation): `two_mul_add_one_eq_zero_iff_central`,
  `mem_stepLattice_vecLen_two_iff`, `pow_val_mul_pow_succ_val_eq_one_iff`.
* Section 6.4 (joint cut defect and several spectra): `jointCutDefect`, `jointCutDefect_def`,
  `jointCutDefect_le_sum`, `exists_mem_Icc_eq_jointCutDefect`, `jointCutDefect_eq_zero_iff`,
  `jointCutDefect_pair`, `cutSpectrum_20_4`, `cutSpectrum_20_6`, `cutSpectrum_20_10`,
  `pairwise_inter_20_4_6_10`, `jointCutDefect_20_4_6_10`, `cutProfile_20_4_6_10_at_13`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2610_03763

/-! ### Section 1: Spectral Distance Classification -/

section SpectralDistance

private lemma setDist_pair_bounds {a b : ℕ} {B : Finset ℕ} (hB : B.Nonempty)
    (hlo : ∀ x ∈ B, a ≤ x) (hhi : ∀ x ∈ B, x ≤ b) :
    setDist {a, b} B = min (B.min' hB - a) (b - B.max' hB) := by
  have hA : ({a, b} : Finset ℕ).Nonempty := insert_nonempty a {b}
  rw [setDist_eq_iff hA hB]
  refine ⟨fun x hx y hy ↦ ?_, ?_⟩
  · rcases mem_insert.mp hx with rfl | hx'
    · rw [natDist_of_le (hlo y hy)]
      exact (min_le_left _ _).trans (Nat.sub_le_sub_right (min'_le B y hy) x)
    · rw [mem_singleton.mp hx', natDist_of_ge (hhi y hy)]
      exact (min_le_right _ _).trans (Nat.sub_le_sub_left (le_max' B y hy) b)
  · rcases le_total (B.min' hB - a) (b - B.max' hB) with hle | hge
    · exact ⟨a, mem_insert_self a {b}, B.min' hB, min'_mem B hB,
        (natDist_of_le (hlo _ (min'_mem B hB))).trans (min_eq_left hle).symm⟩
    · exact ⟨b, mem_insert_of_mem (mem_singleton_self b), B.max' hB, max'_mem B hB,
        (natDist_of_ge (hhi _ (max'_mem B hB))).trans (min_eq_right hge).symm⟩

/-- Distance from the odd central cut spectrum `cutSpectrum q ((q - 1) / 2)` to an arbitrary cut
spectrum `cutSpectrum q D` equals `min (Nat.gcd q D.val) (Nat.gcd q (D + 1).val) - 1`. -/
theorem setDist_cutSpectrum_central {q : ℕ} [NeZero q] (hq : 3 ≤ q) (hqodd : Odd q)
    (D : ZMod q) :
    setDist (cutSpectrum q (((q - 1) / 2 : ℕ) : ZMod q)) (cutSpectrum q D) =
      min (Nat.gcd q D.val) (Nat.gcd q (D + 1).val) - 1 := by
  have hB : (cutSpectrum q D).Nonempty := nonempty_cutSpectrum q D
  have hqpos : 0 < q := by omega
  have hd0_pos : 1 ≤ Nat.gcd q D.val := Nat.gcd_pos_of_pos_left D.val hqpos
  have hd0_le : Nat.gcd q D.val ≤ q := Nat.le_of_dvd hqpos (Nat.gcd_dvd_left q D.val)
  have hd1_pos : 1 ≤ Nat.gcd q (D + 1).val := Nat.gcd_pos_of_pos_left (D + 1).val hqpos
  rw [cutSpectrum_central hq hqodd,
    setDist_pair_bounds hB (fun s hs ↦ (mem_cutSpectrum_iff.mp hs).1)
      (fun s hs ↦ (mem_cutSpectrum_iff.mp hs).2.1),
    min_cutSpectrum, max_cutSpectrum]
  omega

/-- A residue `D : ZMod q` satisfies `2 * D + 1 = 0` if and only if `q` is odd and `D` is the
central residue `((q - 1) / 2 : ℕ)`. -/
theorem two_mul_add_one_eq_zero_iff_central {q : ℕ} [NeZero q] (D : ZMod q) :
    2 * D + 1 = 0 ↔ Odd q ∧ D = (((q - 1) / 2 : ℕ) : ZMod q) := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  constructor
  · intro h
    have hcast : ((2 * D.val + 1 : ℕ) : ZMod q) = 0 := by
      simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using h
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ q).mp hcast
    have hval_lt : D.val < q := ZMod.val_lt D
    have hk1 : k = 1 := by nlinarith
    subst hk1
    rw [mul_one] at hk
    refine ⟨⟨D.val, hk.symm⟩, ?_⟩
    have hdiv : (q - 1) / 2 = D.val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]
  · rintro ⟨⟨m, rfl⟩, rfl⟩
    have hm : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hm]
    have hself : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
    push_cast at hself
    exact hself

private lemma min_max_image_cutSpectrum {q : ℕ} [NeZero q] (hq : 3 ≤ q) {D : ZMod q}
    (hD0 : D ≠ 0) (hD1 : D ≠ -1) :
    let S := (cutSpectrum q D).image (· - 1)
    let hne : S.Nonempty := (nonempty_cutSpectrum q D).image (· - 1)
    S.min' hne = Nat.gcd q (D + 1).val - 1 ∧ S.max' hne = q - Nat.gcd q D.val := by
  intro S hne
  have hrw := rayWeights_cutSpectrum_eq hq hD0 hD1
  have hqpos : 0 < q := by omega
  have hd0_pos : 1 ≤ Nat.gcd q D.val := Nat.gcd_pos_of_pos_left D.val hqpos
  have hd0_le : Nat.gcd q D.val ≤ q := Nat.le_of_dvd hqpos (Nat.gcd_dvd_left q D.val)
  have hL := hrw.2.2.2.1
  have hR := hrw.2.2.2.2.1
  rw [leftWeight_of_nonempty hne] at hL
  rw [rightWeight_of_nonempty hne] at hR
  have hmax_le : S.max' hne ≤ q - 1 := hrw.1.le_bound (max'_mem S hne)
  exact ⟨hL, by omega⟩

private lemma two_mul_gcd_le_of_ne_zero {q : ℕ} [NeZero q] {x : ZMod q} (hx : x ≠ 0) :
    2 * Nat.gcd q x.val ≤ q := by
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx ((ZMod.val_eq_zero x).mp h)
  have hxlt : x.val < q := ZMod.val_lt x
  have hgle : Nat.gcd q x.val ≤ x.val := Nat.gcd_le_right q hxpos
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left q x.val
  have hk2 : 2 ≤ k := by
    by_contra! hk1
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> omega
  nlinarith

private lemma coprime_gcd_val_add_one {q : ℕ} [NeZero q] (hq : 3 ≤ q) {D : ZMod q}
    (hD0 : D ≠ 0) (hD1 : D ≠ -1) :
    Nat.Coprime (Nat.gcd q D.val) (Nat.gcd q (D + 1).val) := by
  set c₀ := Nat.gcd q D.val
  set d := Nat.gcd q (D + 1).val
  have hval1 : (D + 1).val = D.val + 1 := (gcd_add_gcd_lt_of_ne hq hD0 hD1).1
  have hdvd0 : Nat.gcd c₀ d ∣ D.val :=
    dvd_trans (Nat.gcd_dvd_left c₀ d) (Nat.gcd_dvd_right q D.val)
  have hdvd1 : Nat.gcd c₀ d ∣ D.val + 1 := by
    rw [← hval1]
    exact dvd_trans (Nat.gcd_dvd_right c₀ d) (Nat.gcd_dvd_right q (D + 1).val)
  exact Nat.dvd_one.mp ((Nat.dvd_add_right hdvd0).mp hdvd1)

private lemma odd_and_eq_central_of_confined_gap {q δ : ℕ} [NeZero q] (hq : 3 ≤ q)
    {A C : ZMod q} (hA0 : A ≠ 0) (hA1 : A ≠ -1) (hC0 : C ≠ 0) (hC1 : C ≠ -1) (hδ : 2 ≤ δ)
    (hconf : ∃ x y,
      x ∈ (cutSpectrum q A).image (· - 1) ∧
      y ∈ (cutSpectrum q A).image (· - 1) ∧
      x < y ∧
      (∀ z ∈ (cutSpectrum q A).image (· - 1), z ≤ x ∨ y ≤ z) ∧
      x + δ ≤ ((cutSpectrum q C).image (· - 1)).min'
        ((nonempty_cutSpectrum q C).image (· - 1)) ∧
      ((cutSpectrum q C).image (· - 1)).max'
        ((nonempty_cutSpectrum q C).image (· - 1)) + δ ≤ y) :
    Odd q ∧ A = (((q - 1) / 2 : ℕ) : ZMod q) := by
  rcases hconf with ⟨x, y, hx, hy, hxy, hconsec, hxmin, hymax⟩
  set S := (cutSpectrum q A).image (· - 1)
  set T := (cutSpectrum q C).image (· - 1)
  have hSne : S.Nonempty := (nonempty_cutSpectrum q A).image (· - 1)
  have hTne : T.Nonempty := (nonempty_cutSpectrum q C).image (· - 1)
  obtain ⟨hSmin, hSmax⟩ := min_max_image_cutSpectrum hq hA0 hA1
  obtain ⟨hTmin, hTmax⟩ := min_max_image_cutSpectrum hq hC0 hC1
  have hrw := rayWeights_cutSpectrum_eq hq hA0 hA1
  obtain ⟨i, hi_len, _, _, hy_eq⟩ := hrw.1.exists_halfLength_of_consecutive hx hy hxy hconsec
  have hi_g : i < (gapHalfLengths S).length := by
    rw [gapHalfLengths_length, ← Finset.length_sort (s := S) (r := (· ≤ ·))]
    exact Nat.lt_sub_of_add_lt hi_len
  set H := (gapHalfLengths S)[i]'hi_g
  have hH_mem : H ∈ (internalPrimitiveRays q A).map (rayMultiplicity q) :=
    hrw.2.2.1 ▸ List.getElem_mem hi_g
  obtain ⟨U, hU, hU_mul⟩ := List.mem_map.mp hH_mem
  set a := Nat.gcd q A.val
  set b := Nat.gcd q (A + 1).val
  set c₀ := Nat.gcd q C.val
  set d := Nat.gcd q (C + 1).val
  have hqpos : 0 < q := by omega
  have ha1 : 1 ≤ a := Nat.gcd_pos_of_pos_left A.val hqpos
  have hb1 : 1 ≤ b := Nat.gcd_pos_of_pos_left (A + 1).val hqpos
  have hc1 : 1 ≤ c₀ := Nat.gcd_pos_of_pos_left C.val hqpos
  have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left (C + 1).val hqpos
  have ha_le : a ≤ q := Nat.le_of_dvd hqpos (Nat.gcd_dvd_left q A.val)
  have hc_le : c₀ ≤ q := Nat.le_of_dvd hqpos (Nat.gcd_dvd_left q C.val)
  have hx_lo : b - 1 ≤ x := hSmin ▸ min'_le S x hx
  have hy_hi : y ≤ q - a := hSmax ▸ le_max' S y hy
  rw [hTmin] at hxmin
  rw [hTmax] at hymax
  have hd3 : 3 ≤ d := by omega
  have hc3 : 3 ≤ c₀ := by omega
  have hgap_width : q + 2 * δ + 1 ≤ 2 * H + c₀ + d := by omega
  have hcd_dvd : c₀ * d ∣ q :=
    (coprime_gcd_val_add_one hq hC0 hC1).mul_dvd_of_dvd_of_dvd
      (Nat.gcd_dvd_left q C.val) (Nat.gcd_dvd_left q (C + 1).val)
  have hcd_le : c₀ * d ≤ q := Nat.le_of_dvd hqpos hcd_dvd
  have hsum_cd : 3 * (c₀ + d) ≤ q + 9 := by
    have hmul_sub : (c₀ - 3) * (d - 3) + 3 * (c₀ + d) = c₀ * d + 9 := by
      zify [hc3, hd3]
      ring
    omega
  have h3H : q + 3 ≤ 3 * H := by omega
  obtain ⟨hUx, hUy, _, hUprim⟩ := mem_internalPrimitiveRays_iff.mp hU
  have hH_bound : H * (U.1 + U.2).toNat ≤ q - 1 := by
    rw [← hU_mul, rayMultiplicity_def]
    exact Nat.div_mul_le_self (q - 1) _
  have hlen_lt3 : (U.1 + U.2).toNat < 3 := by
    by_contra! hge3
    have hmul3 : 3 * H ≤ H * (U.1 + U.2).toNat := by nlinarith
    omega
  have hU11 : U = (1, 1) := by
    ext <;> omega
  have hmem11 : ((1 : ℤ), (1 : ℤ)) ∈ stepLattice q A := hU11 ▸ hUprim.1
  have h2A1 : 2 * A + 1 = 0 := by
    have hlat := mem_stepLattice_iff.mp hmem11
    simpa [two_mul, add_assoc] using hlat
  exact (two_mul_add_one_eq_zero_iff_central A).mp h2A1

/-- Confinement forces the odd central coefficient: if `3 ≤ q`, `A, C ∉ {0, -1}`, and
`2 ≤ setDist (cutSpectrum q A) (cutSpectrum q C)`, then `q` is odd and at least one of `A` or `C`
equals `((q - 1) / 2 : ℕ)`. -/
theorem odd_and_eq_central_of_two_le_setDist {q : ℕ} [NeZero q] (hq : 3 ≤ q) {A C : ZMod q}
    (hA0 : A ≠ 0) (hA1 : A ≠ -1) (hC0 : C ≠ 0) (hC1 : C ≠ -1)
    (hdist : 2 ≤ setDist (cutSpectrum q A) (cutSpectrum q C)) :
    Odd q ∧ (A = (((q - 1) / 2 : ℕ) : ZMod q) ∨ C = (((q - 1) / 2 : ℕ) : ZMod q)) := by
  set S := (cutSpectrum q A).image (· - 1)
  set T := (cutSpectrum q C).image (· - 1)
  set δ := setDist (cutSpectrum q A) (cutSpectrum q C)
  have hS := isSectorFilled_cutSpectrum hq hA0 hA1
  have hT := isSectorFilled_cutSpectrum hq hC0 hC1
  have hLS := hasLengthBound_cutSpectrum hq hA0 hA1
  have hLT := hasLengthBound_cutSpectrum hq hC0 hC1
  obtain ⟨hSmin, hSmax⟩ := min_max_image_cutSpectrum hq hA0 hA1
  obtain ⟨hTmin, hTmax⟩ := min_max_image_cutSpectrum hq hC0 hC1
  have ha2 : 2 * Nat.gcd q A.val ≤ q := two_mul_gcd_le_of_ne_zero hA0
  have hb2 : 2 * Nat.gcd q (A + 1).val ≤ q :=
    two_mul_gcd_le_of_ne_zero (fun h ↦ hA1 (eq_neg_of_add_eq_zero_left h))
  have hc2 : 2 * Nat.gcd q C.val ≤ q := two_mul_gcd_le_of_ne_zero hC0
  have hd2 : 2 * Nat.gcd q (C + 1).val ≤ q :=
    two_mul_gcd_le_of_ne_zero (fun h ↦ hC1 (eq_neg_of_add_eq_zero_left h))
  have hoverlap : max (S.min' hS.nonempty) (T.min' hT.nonempty) ≤
      min (S.max' hS.nonempty) (T.max' hT.nonempty) := by
    rw [show S.min' hS.nonempty = Nat.gcd q (A + 1).val - 1 from hSmin,
      show S.max' hS.nonempty = q - Nat.gcd q A.val from hSmax,
      show T.min' hT.nonempty = Nat.gcd q (C + 1).val - 1 from hTmin,
      show T.max' hT.nonempty = q - Nat.gcd q C.val from hTmax]
    omega
  have hsep : ∀ s ∈ S, ∀ t ∈ T, δ ≤ Int.natAbs ((s : ℤ) - (t : ℤ)) := by
    intro s hs t ht
    obtain ⟨a', ha', rfl⟩ := mem_image.mp hs
    obtain ⟨c', hc', rfl⟩ := mem_image.mp ht
    have ha1 := (mem_cutSpectrum_iff.mp ha').1
    have hc1 := (mem_cutSpectrum_iff.mp hc').1
    have hsub : ((a' - 1 : ℕ) : ℤ) - ((c' - 1 : ℕ) : ℤ) = (a' : ℤ) - (c' : ℤ) := by omega
    rw [hsub, ← natDist_def]
    exact setDist_le_natDist ha' hc'
  rcases confinement_of_isSectorFilled_of_hasLengthBound hS hT hLS hLT hoverlap hsep hdist with
      hST | hTS
  · obtain ⟨hqodd, hAeq⟩ := odd_and_eq_central_of_confined_gap hq hA0 hA1 hC0 hC1 hdist hST
    exact ⟨hqodd, .inl hAeq⟩
  · obtain ⟨hqodd, hCeq⟩ := odd_and_eq_central_of_confined_gap hq hC0 hC1 hA0 hA1 hdist hTS
    exact ⟨hqodd, .inr hCeq⟩

private lemma mod_two_mem_cutSpectrum_of_even {q : ℕ} [NeZero q] (hqeven : Even q)
    {D : ZMod q} {s : ℕ} (hs : s ∈ cutSpectrum q D) : s % 2 = (D.val + 1) % 2 := by
  have hpar := mod_two_eq_of_mem_cutSpectrum hs
  obtain ⟨m, hqm⟩ := hqeven
  have h2q : 2 ∣ q := ⟨m, by omega⟩
  have hgcd_par : Nat.gcd q (D + 1).val % 2 = (D + 1).val % 2 := by
    rcases Nat.mod_two_eq_zero_or_one (D + 1).val with h0 | h1
    · have h2d : 2 ∣ Nat.gcd q (D + 1).val :=
        Nat.dvd_gcd h2q (Nat.dvd_of_mod_eq_zero h0)
      exact (Nat.mod_eq_zero_of_dvd h2d).trans h0.symm
    · by_contra hne
      have h0 : Nat.gcd q (D + 1).val % 2 = 0 := by omega
      have h2v : 2 ∣ (D + 1).val :=
        dvd_trans (Nat.dvd_of_mod_eq_zero h0) (Nat.gcd_dvd_right q (D + 1).val)
      have := Nat.mod_eq_zero_of_dvd h2v
      omega
  have hval_par : (D + 1).val % 2 = (D.val + 1) % 2 := by
    have hlt : D.val < q := ZMod.val_lt D
    by_cases hlt1 : D.val + 1 < q
    · have hcast : ((D.val + 1 : ℕ) : ZMod q) = D + 1 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [← hcast, ZMod.val_natCast_of_lt hlt1]
    · have heq : D.val + 1 = q := by omega
      have hD1 : D + 1 = 0 := by
        calc
          D + 1 = ((D.val + 1 : ℕ) : ZMod q) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
          _ = (q : ZMod q) := by rw [heq]
          _ = 0 := ZMod.natCast_self q
      rw [hD1, ZMod.val_zero, heq]
      omega
  rw [hpar, hgcd_par, hval_par]

/-- Distance between nondegenerate Hamiltonian cut spectra for even `q ≥ 3`: the spectral distance
is `0` when `A.val` and `C.val` have equal parity, and `1` otherwise. -/
theorem setDist_cutSpectrum_of_even {q : ℕ} [NeZero q] (hq : 3 ≤ q) (hqeven : Even q)
    {A C : ZMod q} (hA0 : A ≠ 0) (hA1 : A ≠ -1) (hC0 : C ≠ 0) (hC1 : C ≠ -1) :
    setDist (cutSpectrum q A) (cutSpectrum q C) = if A.val % 2 = C.val % 2 then 0 else 1 := by
  have hno : ¬ Odd q := Nat.not_odd_iff_even.mpr hqeven
  have hle1 : setDist (cutSpectrum q A) (cutSpectrum q C) ≤ 1 := by
    by_contra! hgt
    exact hno (odd_and_eq_central_of_two_le_setDist hq hA0 hA1 hC0 hC1 hgt).1
  obtain ⟨s, hs, v, hv, hEq⟩ :=
    exists_mem_natDist_eq_setDist (nonempty_cutSpectrum q A) (nonempty_cutSpectrum q C)
  have hs_par := mod_two_mem_cutSpectrum_of_even hqeven hs
  have hv_par := mod_two_mem_cutSpectrum_of_even hqeven hv
  rw [← hEq, natDist_def] at hle1 ⊢
  split_ifs with hpar <;> omega

/-- For even `q ≥ 3` and nondegenerate coefficients `A, C ∉ {0, -1}`, the cut spectra
`cutSpectrum q A` and `cutSpectrum q C` intersect if and only if `A.val % 2 = C.val % 2`. -/
theorem nonempty_inter_cutSpectrum_iff_of_even {q : ℕ} [NeZero q] (hq : 3 ≤ q) (hqeven : Even q)
    {A C : ZMod q} (hA0 : A ≠ 0) (hA1 : A ≠ -1) (hC0 : C ≠ 0) (hC1 : C ≠ -1) :
    (cutSpectrum q A ∩ cutSpectrum q C).Nonempty ↔ A.val % 2 = C.val % 2 := by
  rw [← setDist_eq_zero_iff (nonempty_cutSpectrum q A) (nonempty_cutSpectrum q C),
    setDist_cutSpectrum_of_even hq hqeven hA0 hA1 hC0 hC1]
  split_ifs with h <;> simp [h]

private lemma mod_two_mem_cutSpectrum_of_odd {q : ℕ} [NeZero q] (hqodd : Odd q)
    {D : ZMod q} {s : ℕ} (hs : s ∈ cutSpectrum q D) : s % 2 = 1 := by
  rw [mod_two_eq_of_mem_cutSpectrum hs]
  have hd_odd : Odd (Nat.gcd q (D + 1).val) :=
    Odd.of_dvd_nat hqodd (Nat.gcd_dvd_left q (D + 1).val)
  exact Nat.odd_iff.mp hd_odd

/-- For odd `q ≥ 3` and nondegenerate coefficients `A, C ∉ {0, -1}` neither of which equals the
central residue `((q - 1) / 2 : ℕ)`, the spectral distance is `0`. -/
theorem setDist_cutSpectrum_eq_zero_of_odd_ne_central {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (hqodd : Odd q) {A C : ZMod q} (hA0 : A ≠ 0) (hA1 : A ≠ -1) (hC0 : C ≠ 0) (hC1 : C ≠ -1)
    (hAc : A ≠ (((q - 1) / 2 : ℕ) : ZMod q)) (hCc : C ≠ (((q - 1) / 2 : ℕ) : ZMod q)) :
    setDist (cutSpectrum q A) (cutSpectrum q C) = 0 := by
  have hle1 : setDist (cutSpectrum q A) (cutSpectrum q C) ≤ 1 := by
    by_contra! hgt
    rcases (odd_and_eq_central_of_two_le_setDist hq hA0 hA1 hC0 hC1 hgt).2 with h | h
    · exact hAc h
    · exact hCc h
  obtain ⟨s, hs, v, hv, hEq⟩ :=
    exists_mem_natDist_eq_setDist (nonempty_cutSpectrum q A) (nonempty_cutSpectrum q C)
  have hs_odd := mod_two_mem_cutSpectrum_of_odd hqodd hs
  have hv_odd := mod_two_mem_cutSpectrum_of_odd hqodd hv
  rw [← hEq, natDist_def] at hle1 ⊢
  omega

/-- For odd `q ≥ 3` and nondegenerate coefficients `A, C ∉ {0, -1}` neither of which equals the
central residue `((q - 1) / 2 : ℕ)`, `cutSpectrum q A` and `cutSpectrum q C` intersect. -/
theorem nonempty_inter_cutSpectrum_of_odd_ne_central {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (hqodd : Odd q) {A C : ZMod q} (hA0 : A ≠ 0) (hA1 : A ≠ -1) (hC0 : C ≠ 0) (hC1 : C ≠ -1)
    (hAc : A ≠ (((q - 1) / 2 : ℕ) : ZMod q)) (hCc : C ≠ (((q - 1) / 2 : ℕ) : ZMod q)) :
    (cutSpectrum q A ∩ cutSpectrum q C).Nonempty :=
  (setDist_eq_zero_iff (nonempty_cutSpectrum q A) (nonempty_cutSpectrum q C)).mp
    (setDist_cutSpectrum_eq_zero_of_odd_ne_central hq hqodd hA0 hA1 hC0 hC1 hAc hCc)

/-- Cut-reflection distance bound: for `3 ≤ q` and any nondegenerate residue `t ∉ {0, -1}`,
`setDist (cutSpectrum q t) (cutSpectrum q (-t - 1)) ≤ 1`. -/
theorem setDist_cutSpectrum_neg_sub_one_le_one {q : ℕ} [NeZero q] (hq : 3 ≤ q) {t : ZMod q}
    (ht0 : t ≠ 0) (ht1 : t ≠ -1) :
    setDist (cutSpectrum q t) (cutSpectrum q (-t - 1)) ≤ 1 := by
  have hnt0 : -t - 1 ≠ 0 := fun h ↦ ht1 (by
    calc
      t = -(-t - 1) - 1 := by ring
      _ = -0 - 1 := by rw [h]
      _ = -1 := by ring)
  have hnt1 : -t - 1 ≠ -1 := fun h ↦ ht0 (by
    calc
      t = -(-t - 1) - 1 := by ring
      _ = -(-1) - 1 := by rw [h]
      _ = 0 := by ring)
  by_contra! hgt
  obtain ⟨hqodd, hcent⟩ := odd_and_eq_central_of_two_le_setDist hq ht0 ht1 hnt0 hnt1 hgt
  set c : ZMod q := (((q - 1) / 2 : ℕ) : ZMod q)
  have h2c : 2 * c + 1 = 0 := (two_mul_add_one_eq_zero_iff_central c).mpr ⟨hqodd, rfl⟩
  have hneg_c : -c - 1 = c := by
    calc
      -c - 1 = (2 * c + 1) + (-c - 1) := by rw [h2c, zero_add]
      _ = c := by ring
  have hteq : -t - 1 = t := by
    rcases hcent with rfl | h
    · exact hneg_c
    · have ht_c : t = c := by
        calc
          t = -(-t - 1) - 1 := by ring
          _ = -c - 1 := by rw [h]
          _ = c := hneg_c
      rw [h, ht_c]
  obtain ⟨s, hs⟩ := nonempty_cutSpectrum q t
  have h0 : setDist (cutSpectrum q t) (cutSpectrum q (-t - 1)) ≤ 0 := by
    rw [hteq]
    simpa only [natDist_self] using setDist_le_natDist hs hs
  omega

/-- For `3 ≤ q` and any nondegenerate residue `t ∉ {0, -1}`, there exist cuts
`s ∈ cutSpectrum q t` and `v ∈ cutSpectrum q (-t - 1)` at distance at most `1`. -/
theorem exists_cutSpectrum_natDist_le_one_neg_sub_one {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {t : ZMod q} (ht0 : t ≠ 0) (ht1 : t ≠ -1) :
    ∃ s ∈ cutSpectrum q t, ∃ v ∈ cutSpectrum q (-t - 1), natDist s v ≤ 1 := by
  obtain ⟨s, hs, v, hv, hEq⟩ :=
    exists_mem_natDist_eq_setDist (nonempty_cutSpectrum q t) (nonempty_cutSpectrum q (-t - 1))
  exact ⟨s, hs, v, hv, hEq.trans_le (setDist_cutSpectrum_neg_sub_one_le_one hq ht0 ht1)⟩

end SpectralDistance

/-! ### Section 2: Exceptional Residue Characterization -/

section ExceptionalCharacterization

private lemma gcd_two_mul_val_of_odd {q : ℕ} [NeZero q] (hqodd : Odd q) (x : ZMod q) :
    Nat.gcd q (2 * x).val = Nat.gcd q x.val := by
  have h1 : Nat.gcd q (2 * x).val = Int.gcd q (2 * (x.val : ℤ)) :=
    gcd_val_eq_int_gcd (by simp)
  have h2 : Nat.gcd q x.val = Int.gcd q (x.val : ℤ) :=
    gcd_val_eq_int_gcd (by simp)
  rw [h1, h2]
  norm_cast
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left q (2 * x.val)) ?_
    have hd_odd : Odd (Nat.gcd q (2 * x.val)) :=
      Odd.of_dvd_nat hqodd (Nat.gcd_dvd_left q (2 * x.val))
    exact (Nat.coprime_two_right.mpr hd_odd).dvd_of_dvd_mul_left (Nat.gcd_dvd_right q (2 * x.val))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left q x.val)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right q x.val) 2)

private lemma two_lt_gcd_iff_one_lt_of_odd {q : ℕ} (hqodd : Odd q) (n : ℕ) :
    2 < Nat.gcd q n ↔ 1 < Nat.gcd q n := by
  refine ⟨fun h ↦ by omega, fun h ↦ ?_⟩
  have hd_odd : Odd (Nat.gcd q n) := Odd.of_dvd_nat hqodd (Nat.gcd_dvd_left q n)
  have hpar := Nat.odd_iff.mp hd_odd
  omega

private lemma central_sub_gcds_of_odd {q : ℕ} [NeZero q] (hqodd : Odd q) (B : ZMod q) :
    let c : ZMod q := (((q - 1) / 2 : ℕ) : ZMod q)
    Nat.gcd q (c - B).val = Nat.gcd q (2 * B + 1).val ∧
      Nat.gcd q (c - B + 1).val = Nat.gcd q (2 * B - 1).val ∧
      Nat.gcd q (B + c).val = Nat.gcd q (2 * B - 1).val ∧
      Nat.gcd q (B + c + 1).val = Nat.gcd q (2 * B + 1).val := by
  intro c
  have h2c : 2 * c + 1 = 0 := (two_mul_add_one_eq_zero_iff_central c).mpr ⟨hqodd, rfl⟩
  have e1 : 2 * (c - B) = -(2 * B + 1) := by
    calc
      2 * (c - B) = (2 * c + 1) - (2 * B + 1) := by ring
      _ = -(2 * B + 1) := by rw [h2c, zero_sub]
  have e2 : 2 * (c - B + 1) = -(2 * B - 1) := by
    calc
      2 * (c - B + 1) = (2 * c + 1) - (2 * B - 1) := by ring
      _ = -(2 * B - 1) := by rw [h2c, zero_sub]
  have e3 : 2 * (B + c) = 2 * B - 1 := by
    calc
      2 * (B + c) = 2 * B - 1 + (2 * c + 1) := by ring
      _ = 2 * B - 1 := by rw [h2c, add_zero]
  have e4 : 2 * (B + c + 1) = 2 * B + 1 := by
    calc
      2 * (B + c + 1) = 2 * B + 1 + (2 * c + 1) := by ring
      _ = 2 * B + 1 := by rw [h2c, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← gcd_two_mul_val_of_odd hqodd (c - B), e1, gcd_neg_val]
  · rw [← gcd_two_mul_val_of_odd hqodd (c - B + 1), e2, gcd_neg_val]
  · rw [← gcd_two_mul_val_of_odd hqodd (B + c), e3]
  · rw [← gcd_two_mul_val_of_odd hqodd (B + c + 1), e4]

/-- Exact spectral-distance characterization of exceptional return residues: for `2 ≤ q` and
`B, u : ZMod q`, `u ∈ exceptionalSet q B` if and only if
`1 < setDist (cutSpectrum q u) (cutSpectrum q (u - B))`. -/
theorem mem_exceptionalSet_iff_one_lt_setDist {q : ℕ} [NeZero q] (hq : 2 ≤ q) (B u : ZMod q) :
    u ∈ exceptionalSet q B ↔ 1 < setDist (cutSpectrum q u) (cutSpectrum q (u - B)) := by
  rcases eq_or_lt_of_le hq with rfl | hq3
  · rw [exceptionalSet_two]
    simp only [notMem_empty, false_iff, not_lt]
    obtain ⟨s, hs, v, hv, hEq⟩ :=
      exists_mem_natDist_eq_setDist (nonempty_cutSpectrum 2 u) (nonempty_cutSpectrum 2 (u - B))
    obtain ⟨hs1, hs2, _⟩ := mem_cutSpectrum_iff.mp hs
    obtain ⟨hv1, hv2, _⟩ := mem_cutSpectrum_iff.mp hv
    rw [← hEq, natDist_def]
    omega
  · set c : ZMod q := (((q - 1) / 2 : ℕ) : ZMod q)
    constructor
    · intro hu
      rw [mem_exceptionalSet_iff] at hu
      rcases hu with ⟨hg, rfl | rfl⟩ | ⟨hg, rfl | rfl⟩ | ⟨hqodd, hg1, hg2, rfl | rfl⟩
      · rw [zero_sub, setDist_cutSpectrum_zero, show (-B + 1 : ZMod q) = -(B - 1) by ring,
          gcd_neg_val]
        omega
      · rw [show (B - 1 - B : ZMod q) = -1 by ring, setDist_comm, setDist_cutSpectrum_neg_one]
        omega
      · rw [setDist_cutSpectrum_neg_one, show (-1 - B : ZMod q) = -(B + 1) by ring, gcd_neg_val]
        omega
      · rw [sub_self, setDist_comm, setDist_cutSpectrum_zero]
        omega
      · obtain ⟨hc1, hc2, _, _⟩ := central_sub_gcds_of_odd hqodd B
        have hg1' : 2 < Nat.gcd q (2 * B - 1).val := (two_lt_gcd_iff_one_lt_of_odd hqodd _).mpr hg1
        have hg2' : 2 < Nat.gcd q (2 * B + 1).val := (two_lt_gcd_iff_one_lt_of_odd hqodd _).mpr hg2
        rw [setDist_cutSpectrum_central hq3 hqodd (c - B), hc1, hc2]
        omega
      · obtain ⟨_, _, hc3, hc4⟩ := central_sub_gcds_of_odd hqodd B
        have hg1' : 2 < Nat.gcd q (2 * B - 1).val := (two_lt_gcd_iff_one_lt_of_odd hqodd _).mpr hg1
        have hg2' : 2 < Nat.gcd q (2 * B + 1).val := (two_lt_gcd_iff_one_lt_of_odd hqodd _).mpr hg2
        rw [show B + c - B = c by ring, setDist_comm,
          setDist_cutSpectrum_central hq3 hqodd (B + c), hc3, hc4]
        omega
    · intro hdist
      rw [mem_exceptionalSet_iff]
      by_cases hu0 : u = 0
      · subst hu0
        rw [zero_sub, setDist_cutSpectrum_zero, show (-B + 1 : ZMod q) = -(B - 1) by ring,
          gcd_neg_val] at hdist
        exact .inl ⟨by omega, .inl rfl⟩
      · by_cases hu1 : u = -1
        · subst hu1
          rw [setDist_cutSpectrum_neg_one, show (-1 - B : ZMod q) = -(B + 1) by ring,
            gcd_neg_val] at hdist
          exact .inr (.inl ⟨by omega, .inl rfl⟩)
        · by_cases huB0 : u - B = 0
          · have huB : u = B := sub_eq_zero.mp huB0
            subst huB
            rw [sub_self, setDist_comm, setDist_cutSpectrum_zero] at hdist
            exact .inr (.inl ⟨by omega, .inr rfl⟩)
          · by_cases huB1 : u - B = -1
            · have huBm1 : u = B - 1 := by
                calc
                  u = (u - B) + B := by ring
                  _ = -1 + B := by rw [huB1]
                  _ = B - 1 := by ring
              subst huBm1
              rw [show (B - 1 - B : ZMod q) = -1 by ring, setDist_comm,
                setDist_cutSpectrum_neg_one] at hdist
              exact .inl ⟨by omega, .inr rfl⟩
            · obtain ⟨hqodd, hcent⟩ :=
                odd_and_eq_central_of_two_le_setDist hq3 hu0 hu1 huB0 huB1 hdist
              obtain ⟨hc1, hc2, hc3, hc4⟩ := central_sub_gcds_of_odd hqodd B
              rcases hcent with rfl | huBc
              · rw [setDist_cutSpectrum_central hq3 hqodd (c - B), hc1, hc2] at hdist
                exact .inr (.inr ⟨hqodd, by omega, by omega, .inl rfl⟩)
              · have hu_eq : u = B + c := by
                  calc
                    u = B + (u - B) := by ring
                    _ = B + c := by rw [huBc]
                subst hu_eq
                rw [show B + c - B = c by ring, setDist_comm,
                  setDist_cutSpectrum_central hq3 hqodd (B + c), hc3, hc4] at hdist
                exact .inr (.inr ⟨hqodd, by omega, by omega, .inr rfl⟩)

/-- Complementary form: for `2 ≤ q` and `B, u : ZMod q`, `u ∉ exceptionalSet q B` if and only if
`setDist (cutSpectrum q u) (cutSpectrum q (u - B)) ≤ 1`. -/
theorem notMem_exceptionalSet_iff_setDist_le_one {q : ℕ} [NeZero q] (hq : 2 ≤ q) (B u : ZMod q) :
    u ∉ exceptionalSet q B ↔ setDist (cutSpectrum q u) (cutSpectrum q (u - B)) ≤ 1 := by
  rw [mem_exceptionalSet_iff_one_lt_setDist hq B u, not_lt]

/-- Finset identity: for `2 ≤ q`, `exceptionalSet q B` is the set of residues `u : ZMod q` whose
associated cut spectra `cutSpectrum q u` and `cutSpectrum q (u - B)` have distance strictly greater
than `1`. -/
theorem exceptionalSet_eq_filter_setDist {q : ℕ} [NeZero q] (hq : 2 ≤ q) (B : ZMod q) :
    exceptionalSet q B =
      Finset.univ.filter fun u ↦ 1 < setDist (cutSpectrum q u) (cutSpectrum q (u - B)) := by
  ext u
  simp [mem_exceptionalSet_iff_one_lt_setDist hq B u]

end ExceptionalCharacterization

/-! ### Section 3: The Exceptional Quadratic Relation -/

section QuadraticRelation

/-- Among strictly positive integer pairs `(x, y)` of total length `vecLen (x, y) = 2`, membership
in `stepLattice q D` holds if and only if `(x, y) = (1, 1)`, `q` is odd, and `D` is the central
residue `((q - 1) / 2 : ℕ)`. -/
theorem mem_stepLattice_vecLen_two_iff {q : ℕ} [NeZero q] (D : ZMod q) (x y : ℤ) :
    (x, y) ∈ stepLattice q D ∧ 0 < x ∧ 0 < y ∧ vecLen (x, y) = 2 ↔
      (x, y) = (1, 1) ∧ Odd q ∧ D = (((q - 1) / 2 : ℕ) : ZMod q) := by
  rw [vecLen_def]
  constructor
  · rintro ⟨hmem, hx, hy, hlen⟩
    have hx1 : x = 1 := by omega
    have hy1 : y = 1 := by omega
    subst hx1 hy1
    have h2D1 : 2 * D + 1 = 0 := by
      have hlat := mem_stepLattice_iff.mp hmem
      simpa [two_mul, add_assoc] using hlat
    exact ⟨rfl, (two_mul_add_one_eq_zero_iff_central D).mp h2D1⟩
  · rintro ⟨hxy, hqodd, hD⟩
    injection hxy with hx1 hy1
    subst hx1 hy1
    have h2D1 : 2 * D + 1 = 0 := (two_mul_add_one_eq_zero_iff_central D).mpr ⟨hqodd, hD⟩
    refine ⟨?_, by omega, by omega, by omega⟩
    rw [mem_stepLattice_iff]
    calc
      ((1 : ℤ) : ZMod q) * D + ((1 : ℤ) : ZMod q) * (D + 1) = 2 * D + 1 := by
        push_cast; ring
      _ = 0 := h2D1

/-- Quadratic monomial invariance: for an element `ζ` of exact multiplicative order `q` in a monoid
`M`, the mixed degree-two weight `ζ ^ D.val * ζ ^ (D + 1).val` equals `1` if and only if `q` is odd
and `D` is the central residue `((q - 1) / 2 : ℕ)`. -/
theorem pow_val_mul_pow_succ_val_eq_one_iff {M : Type*} [Monoid M] {ζ : M} {q : ℕ} [NeZero q]
    (hord : orderOf ζ = q) (D : ZMod q) :
    ζ ^ D.val * ζ ^ (D + 1).val = 1 ↔ Odd q ∧ D = (((q - 1) / 2 : ℕ) : ZMod q) := by
  rw [← pow_add, ← orderOf_dvd_iff_pow_eq_one, hord]
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) with hq1 | hq2
  · subst hq1
    simp [Subsingleton.elim D 0]
  · by_cases hD1 : D = -1
    · subst hD1
      have hval_neg1 : (-1 : ZMod q).val = q - 1 := by
        have hcast : ((q - 1 : ℕ) : ZMod q) = -1 := by
          apply eq_neg_of_add_eq_zero_left
          have h1 : (((q - 1) + 1 : ℕ) : ZMod q) = 0 := by
            rw [Nat.sub_add_cancel (by omega), ZMod.natCast_self]
          simpa only [Nat.cast_add, Nat.cast_one] using h1
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      rw [hval_neg1, neg_add_cancel, ZMod.val_zero, add_zero]
      have hndvd : ¬ (q ∣ q - 1) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      refine iff_of_false hndvd ?_
      rintro ⟨hqodd, hEq⟩
      have hq3 : 3 ≤ q := by
        obtain ⟨m, rfl⟩ := hqodd
        omega
      have hc_val : (((q - 1) / 2 : ℕ) : ZMod q).val = (q - 1) / 2 :=
        ZMod.val_natCast_of_lt (by omega)
      have hv := congrArg ZMod.val hEq
      rw [hval_neg1, hc_val] at hv
      omega
    · have hlt : D.val + 1 < q := by
        have hlt_q : D.val < q := ZMod.val_lt D
        by_contra! hge
        have heq : D.val + 1 = q := by omega
        apply hD1
        apply eq_neg_of_add_eq_zero_left
        calc
          D + 1 = ((D.val + 1 : ℕ) : ZMod q) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
          _ = (q : ZMod q) := by rw [heq]
          _ = 0 := ZMod.natCast_self q
      have hval1 : (D + 1).val = D.val + 1 := by
        have hcast : ((D.val + 1 : ℕ) : ZMod q) = D + 1 := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [← hcast, ZMod.val_natCast_of_lt hlt]
      rw [hval1, show D.val + (D.val + 1) = 2 * D.val + 1 by ring,
        ← ZMod.natCast_eq_zero_iff]
      have hcast2 : ((2 * D.val + 1 : ℕ) : ZMod q) = 2 * D + 1 := by
        simp [Nat.cast_add, Nat.cast_mul]
      rw [hcast2, two_mul_add_one_eq_zero_iff_central]

end QuadraticRelation

/-! ### Section 4: Joint Cut Defect for Multiple Spectra -/

section JointCutDefect

/-- The joint cut defect `\kappa(D_1, \ldots, D_m) = \min_{1 \le s \le q} \sum_{i=1}^m j_{D_i}(s)`,
measuring the minimum total number of closed components across a family of residues at a common
cut `1 ≤ s ≤ q`. -/
noncomputable def jointCutDefect (q : ℕ) [NeZero q] (Ds : List (ZMod q)) : ℕ :=
  ((Finset.Icc 1 q).image fun s ↦ (Ds.map fun D ↦ cutProfile q D s).sum).min'
    ((Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))).image _)

/-- Definitional unfolding of `jointCutDefect`. -/
theorem jointCutDefect_def (q : ℕ) [NeZero q] (Ds : List (ZMod q)) :
    jointCutDefect q Ds =
      ((Finset.Icc 1 q).image fun s ↦ (Ds.map fun D ↦ cutProfile q D s).sum).min'
        ((Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))).image _) := by
  rfl

/-- For every cut `1 ≤ s ≤ q`, `jointCutDefect q Ds` is bounded above by the total closed-component
count at `s`. -/
theorem jointCutDefect_le_sum {q : ℕ} [NeZero q] (Ds : List (ZMod q)) {s : ℕ}
    (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    jointCutDefect q Ds ≤ (Ds.map fun D ↦ cutProfile q D s).sum := by
  rw [jointCutDefect_def]
  exact min'_le _ _ (mem_image_of_mem _ (mem_Icc.mpr ⟨hs1, hsq⟩))

/-- There exists a common cut `s ∈ Finset.Icc 1 q` attaining `jointCutDefect q Ds`. -/
theorem exists_mem_Icc_eq_jointCutDefect (q : ℕ) [NeZero q] (Ds : List (ZMod q)) :
    ∃ s ∈ Finset.Icc 1 q, (Ds.map fun D ↦ cutProfile q D s).sum = jointCutDefect q Ds := by
  rw [jointCutDefect_def]
  exact mem_image.mp (min'_mem _ _)

/-- Distance-sum formulation of `jointCutDefect`: each profile term `cutProfile q D s` on
`1 ≤ s ≤ q` equals `setDist (cutSpectrum q D) {s}`. -/
theorem jointCutDefect_eq_min_sum_setDist (q : ℕ) [NeZero q] (Ds : List (ZMod q)) :
    jointCutDefect q Ds =
      ((Finset.Icc 1 q).image fun s ↦ (Ds.map fun D ↦ setDist (cutSpectrum q D) {s}).sum).min'
        ((Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))).image _) := by
  have hEq :
      ((Finset.Icc 1 q).image fun s ↦ (Ds.map fun D ↦ cutProfile q D s).sum) =
        (Finset.Icc 1 q).image fun s ↦ (Ds.map fun D ↦ setDist (cutSpectrum q D) {s}).sum := by
    refine Finset.image_congr fun s hs ↦ ?_
    obtain ⟨hs1, hsq⟩ := mem_Icc.mp hs
    congr 1
    exact List.map_congr_left fun D _ ↦ cutProfile_eq_setDist D hs1 hsq
  simp only [jointCutDefect_def, hEq]

/-- `jointCutDefect q Ds = 0` if and only if all spectra `cutSpectrum q D` for `D ∈ Ds` share a
common Hamiltonian cut `s ∈ Finset.Icc 1 q`. -/
theorem jointCutDefect_eq_zero_iff {q : ℕ} [NeZero q] (Ds : List (ZMod q)) :
    jointCutDefect q Ds = 0 ↔ ∃ s ∈ Finset.Icc 1 q, ∀ D ∈ Ds, s ∈ cutSpectrum q D := by
  constructor
  · intro h0
    obtain ⟨s, hs, hsum⟩ := exists_mem_Icc_eq_jointCutDefect q Ds
    obtain ⟨hs1, hsq⟩ := mem_Icc.mp hs
    rw [h0, List.sum_eq_zero_iff] at hsum
    refine ⟨s, hs, fun D hD ↦ mem_cutSpectrum_iff_cutProfile_eq_zero.mpr ⟨hs1, hsq, ?_⟩⟩
    exact hsum (cutProfile q D s) (List.mem_map_of_mem hD)
  · rintro ⟨s, hs, hall⟩
    obtain ⟨hs1, hsq⟩ := mem_Icc.mp hs
    have hsum0 : (Ds.map fun D ↦ cutProfile q D s).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro x hx
      obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hx
      exact (mem_cutSpectrum_iff_cutProfile_eq_zero.mp (hall D hD)).2.2
    have hle := jointCutDefect_le_sum Ds hs1 hsq
    omega

/-- For two residues `[A, C]`, the joint cut defect `jointCutDefect q [A, C]` coincides with the
spectral distance `setDist (cutSpectrum q A) (cutSpectrum q C)`. -/
theorem jointCutDefect_pair {q : ℕ} [NeZero q] (A C : ZMod q) :
    jointCutDefect q [A, C] = setDist (cutSpectrum q A) (cutSpectrum q C) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, c, hc, hEq⟩ :=
      exists_mem_natDist_eq_setDist (nonempty_cutSpectrum q A) (nonempty_cutSpectrum q C)
    obtain ⟨ha1, haq, ha_prof⟩ := mem_cutSpectrum_iff_cutProfile_eq_zero.mp ha
    have hle := jointCutDefect_le_sum [A, C] ha1 haq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ha_prof,
      zero_add, cutProfile_eq_setDist C ha1 haq] at hle
    have hca : setDist (cutSpectrum q C) {a} ≤ natDist c a :=
      setDist_le_natDist hc (mem_singleton_self a)
    rw [natDist_comm, hEq] at hca
    exact hle.trans hca
  · obtain ⟨s, hs, hsum⟩ := exists_mem_Icc_eq_jointCutDefect q [A, C]
    obtain ⟨hs1, hsq⟩ := mem_Icc.mp hs
    rw [← hsum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      cutProfile_eq_setDist A hs1 hsq, cutProfile_eq_setDist C hs1 hsq]
    obtain ⟨a, ha, _, hsA, hda⟩ :=
      exists_mem_natDist_eq_setDist (nonempty_cutSpectrum q A) (singleton_nonempty s)
    obtain ⟨c, hc, _, hsC, hdc⟩ :=
      exists_mem_natDist_eq_setDist (nonempty_cutSpectrum q C) (singleton_nonempty s)
    rw [mem_singleton.mp hsA] at hda
    rw [mem_singleton.mp hsC] at hdc
    rw [← hda, ← hdc, natDist_comm c s]
    exact (setDist_le_natDist ha hc).trans (natDist_triangle a s c)

private def cutStepNat (q d s z : ℕ) : ℕ :=
  if z = 0 then (d + s) % q
  else if z < s then (z + d) % q
  else (z + d + 1) % q

private def cutOrbitList (q d s : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, z => z :: cutOrbitList q d s k (cutStepNat q d s z)

private lemma val_cutClosure_eq_cutStepNat {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ}
    (hs1 : 1 ≤ s) (hsq : s ≤ q) (z : ZMod q) :
    (cutClosure q D s z).val = cutStepNat q D.val s z.val := by
  by_cases hz : z = 0
  · subst hz
    rw [cutClosure_zero D hs1 hsq, ZMod.val_zero]
    have hcast : ((D.val + s : ℕ) : ZMod q) = D + (s : ZMod q) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [← hcast, ZMod.val_natCast, cutStepNat]
    simp
  · have hz_val : z.val ≠ 0 := fun h ↦ hz ((ZMod.val_eq_zero z).mp h)
    have hcm := cutMap_eq_some_cutClosure D hs1 hsq hz
    by_cases hlt : z.val < s
    · rw [cutMap_of_ne_zero_of_val_lt hz hlt] at hcm
      have hEq : cutClosure q D s z = ((z.val + D.val : ℕ) : ZMod q) := by
        rw [Option.some.inj hcm.symm, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hEq, ZMod.val_natCast, cutStepNat, ite_eq_right hz_val, ite_eq_left hlt]
    · rw [cutMap_of_ne_zero_of_le_val hz (Nat.not_lt.mp hlt)] at hcm
      have hEq : cutClosure q D s z = ((z.val + D.val + 1 : ℕ) : ZMod q) := by
        rw [Option.some.inj hcm.symm, Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, Nat.cast_one]
      rw [hEq, ZMod.val_natCast, cutStepNat, ite_eq_right hz_val, ite_eq_right hlt]

private lemma cutOrbitList_eq_map {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ}
    (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    ∀ (n : ℕ) (z : ZMod q),
      cutOrbitList q D.val s n z.val =
        ((List.range n).map fun k ↦ ((cutClosure q D s)^[k]) z).map ZMod.val
  | 0, _ => rfl
  | k + 1, z => by
    rw [cutOrbitList, ← val_cutClosure_eq_cutStepNat D hs1 hsq z,
      cutOrbitList_eq_map D hs1 hsq k (cutClosure q D s z), List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.iterate_zero, id_eq]
    rfl

private lemma cutSpectrum_eq_filter_nodup {q : ℕ} [NeZero q] (D : ZMod q) :
    cutSpectrum q D =
      (Finset.Icc 1 q).filter fun s ↦ (cutOrbitList q D.val s q 0).Nodup := by
  ext s
  rw [mem_cutSpectrum_iff_orbitCount_eq_one, mem_filter]
  refine and_congr_right fun hs ↦ ?_
  obtain ⟨hs1, hsq⟩ := mem_Icc.mp hs
  set Q := cutClosure q D s
  have horb_eq : cutOrbitList q D.val s q 0 =
      ((List.range q).map fun k ↦ (Q^[k]) 0).map ZMod.val := by
    simpa [ZMod.val_zero] using cutOrbitList_eq_map D hs1 hsq q 0
  rw [horb_eq, List.nodup_map_iff (ZMod.val_injective q),
    List.nodup_map_iff_inj_on List.nodup_range]
  constructor
  · intro horb a ha b hb hab
    rw [List.mem_range] at ha hb
    have hall : ∀ x y : ZMod q, Q.SameCycle x y := TauCeti.orbitCount_le_one_iff.mp horb.le
    have hper : Function.minimalPeriod Q 0 = q := by
      rw [Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle Q (hall 0),
        Nat.card_eq_fintype_card, ZMod.card]
    exact Function.iterate_injOn_Iio_minimalPeriod (by rwa [hper]) (by rwa [hper]) hab
  · intro hinj
    have hinj' : (Finset.range q : Set ℕ).InjOn (fun k ↦ (Q^[k]) 0) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      exact hinj a (List.mem_range.mpr ha) b (List.mem_range.mpr hb) hab
    have hcard : ((Finset.range q).image fun k ↦ (Q^[k]) 0).card = q := by
      rw [Finset.card_image_of_injOn hinj', Finset.card_range]
    have huniv : ((Finset.range q).image fun k ↦ (Q^[k]) 0) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, ZMod.card, hcard])
    have h0 : ∀ x : ZMod q, Q.SameCycle 0 x := by
      intro x
      have hx : x ∈ (Finset.range q).image fun k ↦ (Q^[k]) 0 := by rw [huniv]; exact mem_univ x
      obtain ⟨k, _, hk⟩ := mem_image.mp hx
      refine ⟨(k : ℤ), ?_⟩
      rwa [zpow_natCast, Equiv.Perm.coe_pow]
    exact TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦ (h0 x).symm.trans (h0 y)

/-- Explicit Hamiltonian cut spectrum `cutSpectrum 20 4 = {5, 7, 9, 13, 15, 17}`. -/
theorem cutSpectrum_20_4 :
    cutSpectrum 20 (4 : ZMod 20) = ({5, 7, 9, 13, 15, 17} : Finset ℕ) := by
  rw [cutSpectrum_eq_filter_nodup]
  change ((Finset.Icc 1 20).filter fun s ↦ (cutOrbitList 20 4 s 20 0).Nodup) =
    ({5, 7, 9, 13, 15, 17} : Finset ℕ)
  decide

/-- Explicit Hamiltonian cut spectrum `cutSpectrum 20 6 = {1, 13, 15, 17, 19}`. -/
theorem cutSpectrum_20_6 :
    cutSpectrum 20 (6 : ZMod 20) = ({1, 13, 15, 17, 19} : Finset ℕ) := by
  rw [cutSpectrum_eq_filter_nodup]
  change ((Finset.Icc 1 20).filter fun s ↦ (cutOrbitList 20 6 s 20 0).Nodup) =
    ({1, 13, 15, 17, 19} : Finset ℕ)
  decide

/-- Explicit Hamiltonian cut spectrum `cutSpectrum 20 10 = {1, 3, 5, 7, 9, 11}`. -/
theorem cutSpectrum_20_10 :
    cutSpectrum 20 (10 : ZMod 20) = ({1, 3, 5, 7, 9, 11} : Finset ℕ) := by
  rw [cutSpectrum_eq_filter_nodup]
  change ((Finset.Icc 1 20).filter fun s ↦ (cutOrbitList 20 10 s 20 0).Nodup) =
    ({1, 3, 5, 7, 9, 11} : Finset ℕ)
  decide

/-- The three cut spectra `cutSpectrum 20 4`, `cutSpectrum 20 6`, and `cutSpectrum 20 10`
intersect pairwise, while their triple intersection is empty. -/
theorem pairwise_inter_20_4_6_10 :
    (cutSpectrum 20 (4 : ZMod 20) ∩ cutSpectrum 20 (6 : ZMod 20)).Nonempty ∧
      (cutSpectrum 20 (4 : ZMod 20) ∩ cutSpectrum 20 (10 : ZMod 20)).Nonempty ∧
      (cutSpectrum 20 (6 : ZMod 20) ∩ cutSpectrum 20 (10 : ZMod 20)).Nonempty ∧
      cutSpectrum 20 (4 : ZMod 20) ∩ cutSpectrum 20 (6 : ZMod 20) ∩
        cutSpectrum 20 (10 : ZMod 20) = ∅ := by
  rw [cutSpectrum_20_4, cutSpectrum_20_6, cutSpectrum_20_10]
  decide

/-- The joint cut defect of `[4, 6, 10]` modulo `20` equals `2`. -/
theorem jointCutDefect_20_4_6_10 :
    jointCutDefect 20 ([4, 6, 10] : List (ZMod 20)) = 2 := by
  rw [jointCutDefect_eq_min_sum_setDist]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    cutSpectrum_20_4, cutSpectrum_20_6, cutSpectrum_20_10]
  decide

/-- At `s = 13`, the closed-component counts of `4`, `6`, and `10` modulo `20` are `(0, 0, 2)`,
attaining `jointCutDefect 20 [4, 6, 10] = 2`. -/
theorem cutProfile_20_4_6_10_at_13 :
    cutProfile 20 (4 : ZMod 20) 13 = 0 ∧
      cutProfile 20 (6 : ZMod 20) 13 = 0 ∧
      cutProfile 20 (10 : ZMod 20) 13 = 2 := by
  rw [cutProfile_eq_setDist (4 : ZMod 20) (by omega) (by omega),
    cutProfile_eq_setDist (6 : ZMod 20) (by omega) (by omega),
    cutProfile_eq_setDist (10 : ZMod 20) (by omega) (by omega),
    cutSpectrum_20_4, cutSpectrum_20_6, cutSpectrum_20_10]
  decide

end JointCutDefect

end Papers.arxiv_2610_03763
