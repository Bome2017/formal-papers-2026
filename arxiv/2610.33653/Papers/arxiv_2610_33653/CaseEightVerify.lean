module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javaheri, "A new arrangement
   inequality (revised and extended version)", arXiv:2610.33653 (v1),
   https://arxiv.org/abs/2610.33653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2610_33653.BernsteinCert
public import Papers.arxiv_2610_33653.CaseEightBoxes
public import Papers.arxiv_2610_33653.CaseEightEngine
public import Papers.arxiv_2610_33653.CaseEightShapes
public import Papers.arxiv_2610_33653.CaseSevenShapes
public import Papers.arxiv_2610_33653.CaseEightSpec
public import Papers.arxiv_2610_33653.Defs
public import Papers.arxiv_2610_33653.SpectralUpper

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Rational Verification of `N(1, 1) = 8` and Symmetric Proof for `n = 7`

This module formalizes Section 5.3, Theorem 1.1 (`\label{thm:N11}`), and Remark 5.3
(`\label{rem:n7}`) of Mohammad Javaheri, "A new arrangement inequality (revised and extended
version)" (`arXiv:2610.33653v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using exact `ℚ` Bernstein certification via `decide`.

## Main declarations

- `Papers.«arxiv-2610.33653».phi8_nonneg_of_propertyC`,
  `Papers.«arxiv-2610.33653».phi8_eq_zero_imp_const_of_propertyC`: nonnegativity and equality
  characterization of `phi8` under property `(𝒞)` via all 44 canonical shapes.
- `Papers.«arxiv-2610.33653».holdsFor_one_one_eight`,
  `Papers.«arxiv-2610.33653».holdsFor_one_one_iff`,
  `Papers.«arxiv-2610.33653».thresholdN_one_one_eq_eight`,
  `Papers.«arxiv-2610.33653».thm_N11_eq_iff`: Theorem 1.1 (`N(1, 1) = 8` and equality
  characterization at `n = 8`).
- `Papers.«arxiv-2610.33653».cos_two_pi_div_seven_lt`,
  `Papers.«arxiv-2610.33653».lem_spectral_symm_seven`,
  `Papers.«arxiv-2610.33653».holdsFor_seven_symmetric`,
  `Papers.«arxiv-2610.33653».holdsFor_seven_of_symm`: Remark 5.3 symmetric proof for `n = 7`.

## Source correspondence

From `arrangement_revised.tex` (`arXiv:2610.33653v1`):
- Section 1 (`\label{thm:N11}`): `holdsFor_one_one_eight`, `holdsFor_one_one_iff`,
  `thresholdN_one_one_eq_eight`, `thm_N11_eq_iff`.
- Section 5.3: `phi8_nonneg_of_propertyC`, `phi8_eq_zero_imp_const_of_propertyC`.
- Section 5.3 (`\label{rem:n7}`): `cos_two_pi_div_seven_lt`, `lem_spectral_symm_seven`,
  `holdsFor_seven_symmetric`, `holdsFor_seven_of_symm`.

-/

@[expose] public section

namespace Papers.arxiv_2610_33653

/-! ### 4. Reduction of Property `(𝒞)` to the 44 Shapes and Theorem 1.1 -/

private lemma param_D {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    ∃ r p : ℝ, 0 < r ∧ p ∈ Set.Icc (-1 : ℝ) 1 ∧ p ≠ 0 ∧ u = r * (1 + p) ∧ v = r * (1 - p) := by
  refine ⟨(u + v) / 2, (u - v) / (u + v), by positivity, ?_, ?_, ?_, ?_⟩
  · rw [Set.mem_Icc, le_div_iff₀ (by positivity), div_le_one (by positivity)]
    constructor <;> linarith
  · exact div_ne_zero (sub_ne_zero.mpr huv) (by positivity)
  · field_simp; ring
  · field_simp; ring

private lemma phi8_propertyC_cases (y : Fin 8 → ℝ) (hy : ∀ i, 0 ≤ y i) (hC : SatisfiesPropertyC y) :
    0 ≤ phi8 y ∧ (phi8 y = 0 → ∀ i j : Fin 8, y i = y j) := by
  let sE : Fin 4 → ℝ := fun k ↦ Real.sqrt (y ⟨2 * k.val, by omega⟩)
  let sO : Fin 4 → ℝ := fun k ↦ Real.sqrt (y ⟨2 * k.val + 1, by omega⟩)
  have hsE_nn : ∀ k, 0 ≤ sE k := fun k ↦ Real.sqrt_nonneg _
  have hsO_nn : ∀ k, 0 ≤ sO k := fun k ↦ Real.sqrt_nonneg _
  have hsE_two : ∃ a b : ℝ, ∀ k : Fin 4, 0 < sE k → sE k = a ∨ sE k = b := by
    rcases hC.1 with ⟨a, b, hab⟩
    refine ⟨Real.sqrt a, Real.sqrt b, fun k hk ↦ ?_⟩
    have hypos : 0 < y ⟨2 * k.val, by omega⟩ := by
      by_contra h0; push Not at h0
      simp [sE, le_antisymm h0 (hy _)] at hk
    rcases hab ⟨2 * k.val, by omega⟩ ⟨k.val, two_mul k.val⟩ hypos with h | h
    · exact Or.inl (by simp [sE, h])
    · exact Or.inr (by simp [sE, h])
  have hsO_two : ∃ c d : ℝ, ∀ k : Fin 4, 0 < sO k → sO k = c ∨ sO k = d := by
    rcases hC.2.1 with ⟨c, d, hcd⟩
    refine ⟨Real.sqrt c, Real.sqrt d, fun k hk ↦ ?_⟩
    have hypos : 0 < y ⟨2 * k.val + 1, by omega⟩ := by
      by_contra h0; push Not at h0
      simp [sO, le_antisymm h0 (hy _)] at hk
    rcases hcd ⟨2 * k.val + 1, by omega⟩ ⟨k.val, rfl⟩ hypos with h | h
    · exact Or.inl (by simp [sO, h])
    · exact Or.inr (by simp [sO, h])
  obtain ⟨shE, σE, hσE⟩ := classify_fin4_tuple sE hsE_nn hsE_two
  obtain ⟨shO, σO, hσO⟩ := classify_fin4_tuple sO hsO_nn hsO_two
  let y' : Fin 8 → ℝ := y ∘ ((oddPerm σO).trans (evenPerm σE))
  have hphi_eq : phi8 y' = phi8 y := phi8_perm_even_odd y σE σO
  have hy'_eq : y' = mkVec8Sq shE.toVec shO.toVec := by
    ext i
    simp only [y', Function.comp_apply, Equiv.coe_trans, mkVec8Sq_def, mkVec8_def]
    by_cases hev : Even i.val
    · simp only [hev, ↓reduceIte, oddPerm_fix_even σO i hev, evenPerm_even σE i hev]
      have hsq := Real.sq_sqrt (hy ⟨2 * (σE ⟨i.val / 2, by omega⟩).val, by omega⟩)
      have hs := hσE ⟨i.val / 2, by omega⟩
      dsimp only [sE] at hs
      rw [← hsq, hs]
    · have hodd : Odd i.val := Nat.not_even_iff_odd.mp hev
      simp only [hev, ↓reduceIte, oddPerm_odd σO i hodd,
        evenPerm_fix_odd σE ⟨2 * (σO ⟨i.val / 2, by omega⟩).val + 1, by omega⟩
          ⟨(σO ⟨i.val / 2, by omega⟩).val, rfl⟩]
      have hsq := Real.sq_sqrt (hy ⟨2 * (σO ⟨i.val / 2, by omega⟩).val + 1, by omega⟩)
      have hs := hσO ⟨i.val / 2, by omega⟩
      dsimp only [sO] at hs
      rw [← hsq, hs]
  have hconst_of_y' : (∀ i j : Fin 8, y' i = y' j) → ∀ i j : Fin 8, y i = y j := by
    intro hc i j
    let π := (oddPerm σO).trans (evenPerm σE)
    have hi := hc (π.symm i) (π.symm j)
    simpa [y', π] using hi
  have hZ_left : ∀ (sh : TupleShape),
      0 ≤ phi8 (mkVec8Sq (shapeS 0 0) sh.toVec) ∧
        (phi8 (mkVec8Sq (shapeS 0 0) sh.toVec) = 0 →
          ∀ i j : Fin 8, mkVec8Sq (shapeS 0 0) sh.toVec i = mkVec8Sq (shapeS 0 0) sh.toVec j) := by
    intro sh
    cases sh with
    | Z =>
        refine ⟨by simp [TupleShape.toVec_Z, mkVec8Sq_def, mkVec8_def, shapeS_def, phi8_def,
          sumPow32_8_def,
          sumEven8_def, sumOdd8_def],
          fun _ i j ↦ by simp [TupleShape.toVec_Z, mkVec8Sq_def, mkVec8_def, shapeS_def]⟩
    | S b u hb1 hb4 hu =>
        have hsc : mkVec8Sq (shapeS 0 0) (shapeS b u) =
            fun i ↦ u ^ 2 * mkVec8Sq (shapeS 0 0) (shapeS b 1) i := by
          ext i; simp only [mkVec8Sq_def, mkVec8_def, shapeS_def]; split_ifs <;> ring
        have hpos : 0 < phi8 (mkVec8Sq (shapeS 0 0) (shapeS b u)) := by
          rw [hsc, phi8_smul_sq hu.le]
          exact mul_pos (pow_pos hu 6) (zs_pos hb1 hb4)
        exact ⟨hpos.le, fun h0 ↦ absurd h0 hpos.ne'⟩
    | D b c u v hb hc1 hbc hu hv huv =>
        obtain ⟨r, p, hr, hp, _, hu_eq, hv_eq⟩ := param_D hu hv huv
        have hsc : mkVec8Sq (shapeS 0 0) (shapeD b c u v) =
            fun i ↦ r ^ 2 * mkVec8Sq (shapeS 0 0) (shapeD b c (1 + p) (1 - p)) i := by
          ext i; simp only [mkVec8Sq_def, mkVec8_def, shapeS_def, shapeD_def]
          rw [hu_eq, hv_eq]; split_ifs <;> ring
        have hpos : 0 < phi8 (mkVec8Sq (shapeS 0 0) (shapeD b c u v)) := by
          rw [hsc, phi8_smul_sq hr.le]
          refine mul_pos (pow_pos hr 6) ?_
          have hb4 : b ≤ 4 := by omega
          interval_cases b <;> interval_cases c <;> try omega
          · exact zd_pos_1_1 hp
          · exact zd_pos_2_1 hp
          · exact zd_pos_2_2 hp
          · exact zd_pos_3_1 hp
        exact ⟨hpos.le, fun h0 ↦ absurd h0 hpos.ne'⟩
  have hDS : ∀ (b c : ℕ) (u v : ℝ) (hb : c ≤ b) (hc1 : 1 ≤ c) (hbc : b + c ≤ 4)
      (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) (d0 : ℕ) (w : ℝ) (hd1 : 1 ≤ d0) (hd4 : d0 ≤ 4)
      (hw : 0 < w),
      0 < phi8 (mkVec8Sq (shapeD b c u v) (shapeS d0 w)) := by
    intro b c u v hb hc1 hbc hu hv huv d0 w hd1 hd4 hw
    obtain ⟨r, p, hr, hp, hp0, hu_eq, hv_eq⟩ := param_D hu hv huv
    set t := w / r
    have ht : 0 ≤ t := div_nonneg hw.le hr.le
    have hw_eq : w = r * t := (mul_div_cancel₀ w hr.ne').symm
    have hsc : mkVec8Sq (shapeD b c u v) (shapeS d0 w) =
        fun i ↦ r ^ 2 * mkVec8Sq (shapeD b c (1 + p) (1 - p)) (shapeS d0 t) i := by
      ext i; simp only [mkVec8Sq_def, mkVec8_def, shapeD_def, shapeS_def]
      rw [hu_eq, hv_eq, hw_eq]; split_ifs <;> ring
    rw [hsc, phi8_smul_sq hr.le]
    refine mul_pos (pow_pos hr 6) ?_
    have hb4 : b ≤ 4 := by omega
    interval_cases d0 <;> interval_cases b <;> interval_cases c <;> try omega
    · exact sd_pos_1_1_1 hp ht
    · exact sd_pos_1_2_1 hp ht
    · exact sd_pos_1_2_2 hp ht
    · exact sd_pos_1_3_1 hp ht
    · exact sd_pos_2_1_1 hp ht
    · exact sd_pos_2_2_1 hp ht
    · exact sd_pos_2_2_2 hp ht
    · exact sd_pos_2_3_1 hp ht
    · exact sd_pos_3_1_1 hp ht
    · exact sd_pos_3_2_1 hp ht
    · exact sd_pos_3_2_2 hp ht
    · exact sd_pos_3_3_1 hp ht
    · exact sd_pos_4_1_1 hp ht
    · exact sd_pos_4_2_1 hp ht
    · exact sd_pos_4_2_2 hp ht (Or.inl hp0)
    · exact sd_pos_4_3_1 hp ht (Or.inl hp0)
  have hSS_ordered : ∀ (b c : ℕ) (u v : ℝ) (hbc : b ≤ c) (hb1 : 1 ≤ b) (hc4 : c ≤ 4)
      (hu : 0 < u) (hv : 0 < v),
      0 ≤ phi8 (mkVec8Sq (shapeS b u) (shapeS c v)) ∧
        (phi8 (mkVec8Sq (shapeS b u) (shapeS c v)) = 0 →
          ∀ i j : Fin 8,
            mkVec8Sq (shapeS b u) (shapeS c v) i = mkVec8Sq (shapeS b u) (shapeS c v) j) := by
    intro b c u v hbc hb1 hc4 hu hv
    set t := v / u
    have ht : 0 ≤ t := div_nonneg hv.le hu.le
    have hv_eq : v = u * t := (mul_div_cancel₀ v hu.ne').symm
    have hsc : mkVec8Sq (shapeS b u) (shapeS c v) =
        fun i ↦ u ^ 2 * mkVec8Sq (shapeS b 1) (shapeS c t) i := by
      ext i; simp only [mkVec8Sq_def, mkVec8_def, shapeS_def]; rw [hv_eq]; split_ifs <;> ring
    rw [hsc, phi8_smul_sq hu.le]
    by_cases h44 : b = 4 ∧ c = 4
    · rcases h44 with ⟨rfl, rfl⟩
      refine ⟨mul_nonneg (pow_nonneg hu.le 6) (ss_four_four_nonneg ht), fun h0 i j ↦ ?_⟩
      have ht1 : t = 1 := ss_four_four_eq_zero_imp ht
        ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero 6 hu.ne'))
      simp [mkVec8Sq_def, mkVec8_def, shapeS_def, ht1]
    · have hpos : 0 < phi8 (mkVec8Sq (shapeS b 1) (shapeS c t)) := by
        have hb4 : b ≤ 4 := by omega
        interval_cases b <;> interval_cases c <;> try omega
        · exact ss_pos_1_1 ht
        · exact ss_pos_1_2 ht
        · exact ss_pos_1_3 ht
        · exact ss_pos_1_4 ht
        · exact ss_pos_2_2 ht
        · exact ss_pos_2_3 ht
        · exact ss_pos_2_4 ht
        · exact ss_pos_3_3 ht
        · exact ss_pos_3_4 ht
      have hpos' : 0 < u ^ 6 * phi8 (mkVec8Sq (shapeS b 1) (shapeS c t)) :=
        mul_pos (pow_pos hu 6) hpos
      exact ⟨hpos'.le, fun h0 ↦ absurd h0 hpos'.ne'⟩
  have hDD_ordered : ∀ (b c d0 e0 : ℕ) (u1 v1 u2 v2 : ℝ)
      (hlex : b < d0 ∨ (b = d0 ∧ c ≤ e0))
      (hb : c ≤ b) (hc1 : 1 ≤ c) (hbc : b + c ≤ 4)
      (hd : e0 ≤ d0) (he1 : 1 ≤ e0) (hde : d0 + e0 ≤ 4)
      (hu1 : 0 < u1) (hv1 : 0 < v1) (huv1 : u1 ≠ v1)
      (hu2 : 0 < u2) (hv2 : 0 < v2) (huv2 : u2 ≠ v2)
      (hsum_eq : u1 + v1 = u2 + v2),
      0 < phi8 (mkVec8Sq (shapeD b c u1 v1) (shapeD d0 e0 u2 v2)) := by
    intro b c d0 e0 u1 v1 u2 v2 hlex hb hc1 hbc hd he1 hde hu1 hv1 huv1 hu2 hv2 huv2 hsum_eq
    obtain ⟨r1, p, hr1, hp, hp0, hu1_eq, hv1_eq⟩ := param_D hu1 hv1 huv1
    obtain ⟨r2, q, _, hq, _, hu2_eq, hv2_eq⟩ := param_D hu2 hv2 huv2
    have hr12 : r1 = r2 := by linarith
    rw [← hr12] at hu2_eq hv2_eq
    have hsc : mkVec8Sq (shapeD b c u1 v1) (shapeD d0 e0 u2 v2) =
        fun i ↦ r1 ^ 2 *
          mkVec8Sq (shapeD b c (1 + p) (1 - p)) (shapeD d0 e0 (1 + q) (1 - q)) i := by
      ext i; simp only [mkVec8Sq_def, mkVec8_def, shapeD_def]; rw [hu1_eq, hv1_eq, hu2_eq, hv2_eq]
      split_ifs <;> ring
    rw [hsc, phi8_smul_sq hr1.le]
    refine mul_pos (pow_pos hr1 6) ?_
    have hb4 : b ≤ 4 := by omega
    have hd4 : d0 ≤ 4 := by omega
    interval_cases b <;> interval_cases c <;> interval_cases d0 <;> interval_cases e0 <;> try omega
    · exact dd_pos_1_1_1_1 hp hq
    · exact dd_pos_1_1_2_1 hp hq
    · exact dd_pos_1_1_2_2 hp hq
    · exact dd_pos_1_1_3_1 hp hq
    · exact dd_pos_2_1_2_1 hp hq
    · exact dd_pos_2_1_2_2 hp hq
    · exact dd_pos_2_1_3_1 hp hq
    · exact dd_pos_2_2_2_2 hp hq (Or.inl hp0)
    · exact dd_pos_2_2_3_1 hp hq (Or.inl hp0)
    · exact dd_pos_3_1_3_1 hp hq (Or.inl hp0)
  have hswap : ∀ se so : Fin 4 → ℝ,
      phi8 (mkVec8Sq se so) = phi8 (mkVec8Sq so se) := by
    intro se so
    have hev0 : Even (0 : ℕ) := by decide
    have hev2 : Even (2 : ℕ) := by decide
    have hev4 : Even (4 : ℕ) := by decide
    have hev6 : Even (6 : ℕ) := by decide
    have hodd1 : ¬ Even (1 : ℕ) := by decide
    have hodd3 : ¬ Even (3 : ℕ) := by decide
    have hodd5 : ¬ Even (5 : ℕ) := by decide
    have hodd7 : ¬ Even (7 : ℕ) := by decide
    have hE : ∀ a b : Fin 4 → ℝ, sumEven8 (mkVec8Sq a b) = ∑ k : Fin 4, a k ^ 2 := by
      intro a b
      simp only [sumEven8_def, mkVec8Sq_def, mkVec8_def, Fin.sum_univ_four,
        Fin.val_zero, Fin.val_two]
      norm_num [hev0, hev2, hev4, hev6]
    have hO : ∀ a b : Fin 4 → ℝ, sumOdd8 (mkVec8Sq a b) = ∑ k : Fin 4, b k ^ 2 := by
      intro a b
      simp only [sumOdd8_def, mkVec8Sq_def, mkVec8_def, Fin.sum_univ_four,
        Fin.val_one]
      norm_num [hodd1, hodd3, hodd5, hodd7]
    have hQ : ∀ a b : Fin 4 → ℝ,
        sumSq8 (mkVec8Sq a b) = ∑ k : Fin 4, a k ^ 4 + ∑ k : Fin 4, b k ^ 4 := by
      intro a b
      simp only [sumSq8_def, mkVec8Sq_def, mkVec8_def, Fin.sum_univ_eight, Fin.sum_univ_four,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num [hev0, hev2, hev4, hev6, hodd1, hodd3, hodd5, hodd7]
      ring
    have hS : ∀ a b : Fin 4 → ℝ,
        ∑ i : Fin 8, mkVec8Sq a b i = ∑ k : Fin 4, a k ^ 2 + ∑ k : Fin 4, b k ^ 2 := by
      intro a b
      rw [sum_fin8_eq_sumEven8_add_sumOdd8, hE, hO]
    have hP : ∀ a b : Fin 4 → ℝ, sumPow32_8 (mkVec8Sq a b) =
        ∑ k : Fin 4, (a k ^ 2) ^ (3 / 2 : ℝ) + ∑ k : Fin 4, (b k ^ 2) ^ (3 / 2 : ℝ) := by
      intro a b
      rw [sumPow32_8_def, Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
      change (a 0 ^ 2) ^ (3 / 2 : ℝ) + (b 0 ^ 2) ^ (3 / 2 : ℝ) +
          (a 1 ^ 2) ^ (3 / 2 : ℝ) + (b 1 ^ 2) ^ (3 / 2 : ℝ) +
          (a 2 ^ 2) ^ (3 / 2 : ℝ) + (b 2 ^ 2) ^ (3 / 2 : ℝ) +
          (a 3 ^ 2) ^ (3 / 2 : ℝ) + (b 3 ^ 2) ^ (3 / 2 : ℝ) =
        (a 0 ^ 2) ^ (3 / 2 : ℝ) + (a 1 ^ 2) ^ (3 / 2 : ℝ) +
          (a 2 ^ 2) ^ (3 / 2 : ℝ) + (a 3 ^ 2) ^ (3 / 2 : ℝ) +
          ((b 0 ^ 2) ^ (3 / 2 : ℝ) + (b 1 ^ 2) ^ (3 / 2 : ℝ) +
            (b 2 ^ 2) ^ (3 / 2 : ℝ) + (b 3 ^ 2) ^ (3 / 2 : ℝ))
      ring
    rw [phi8_def, phi8_def, hP se so, hP so se, hS se so, hS so se,
      hQ se so, hQ so se, hE se so, hE so se, hO se so, hO so se]
    ring
  rw [← hphi_eq, hy'_eq]
  cases shE with
  | Z =>
      obtain ⟨h1, h2⟩ := hZ_left shO
      exact ⟨h1, fun h0 ↦ hconst_of_y' (hy'_eq ▸ h2 h0)⟩
  | S b u hb1 hb4 hu =>
      cases shO with
      | Z =>
          obtain ⟨h1, h2⟩ := hZ_left (.S b u hb1 hb4 hu)
          rw [TupleShape.toVec_S] at h1 h2
          refine ⟨by rw [hswap]; exact h1, fun h0 ↦ hconst_of_y' ?_⟩
          rw [hy'_eq]; intro i j
          have hc := h2 (by rwa [hswap] at h0) (cycNext i) (cycNext j)
          have hshift : ∀ k : Fin 8, mkVec8Sq (shapeS 0 0) (shapeS b u) (cycNext k) =
              mkVec8Sq (shapeS b u) (shapeS 0 0) k := fun k ↦ by
            have hev0 : Even (0 : ℕ) := by decide
            have hev2 : Even (2 : ℕ) := by decide
            have hev4 : Even (4 : ℕ) := by decide
            have hev6 : Even (6 : ℕ) := by decide
            have hodd1 : ¬ Even (1 : ℕ) := by decide
            have hodd3 : ¬ Even (3 : ℕ) := by decide
            have hodd5 : ¬ Even (5 : ℕ) := by decide
            have hodd7 : ¬ Even (7 : ℕ) := by decide
            fin_cases k <;>
              (simp only [mkVec8Sq_def, mkVec8_def, shapeS_def, cycNext_val,
                hev0, hev2, hev4, hev6, hodd1, hodd3, hodd5, hodd7, ↓reduceIte]; norm_num)
          rwa [hshift i, hshift j] at hc
      | S c v hc1 hc4 hv =>
          by_cases hbc : b ≤ c
          · obtain ⟨h1, h2⟩ := hSS_ordered b c u v hbc hb1 hc4 hu hv
            exact ⟨h1, fun h0 ↦ hconst_of_y' (hy'_eq ▸ h2 h0)⟩
          · push Not at hbc
            obtain ⟨h1, h2⟩ := hSS_ordered c b v u hbc.le hc1 hb4 hv hu
            refine ⟨by rw [hswap]; exact h1, fun h0 ↦ hconst_of_y' ?_⟩
            rw [hy'_eq]
            have hall_eq := h2 (by rwa [hswap] at h0)
            let pairFlip : Fin 8 → Fin 8 := fun k ↦
              ⟨if k.val % 2 = 0 then k.val + 1 else k.val - 1, by split_ifs <;> omega⟩
            have hflip : ∀ k : Fin 8, mkVec8Sq (shapeS c v) (shapeS b u) (pairFlip k) =
                mkVec8Sq (shapeS b u) (shapeS c v) k := fun k ↦ by
              have hev0 : Even (0 : ℕ) := by decide
              have hev2 : Even (2 : ℕ) := by decide
              have hev4 : Even (4 : ℕ) := by decide
              have hev6 : Even (6 : ℕ) := by decide
              have hodd1 : ¬ Even (1 : ℕ) := by decide
              have hodd3 : ¬ Even (3 : ℕ) := by decide
              have hodd5 : ¬ Even (5 : ℕ) := by decide
              have hodd7 : ¬ Even (7 : ℕ) := by decide
              fin_cases k <;>
                simp [pairFlip, mkVec8Sq_def, mkVec8_def, shapeS_def,
                  hev0, hev2, hev4, hev6, hodd1, hodd3, hodd5, hodd7]
            intro i j
            simp only [TupleShape.toVec_S]
            rw [← hflip i, ← hflip j]
            exact hall_eq (pairFlip i) (pairFlip j)
      | D d0 e0 w1 w2 hd he1 hde hw1 hw2 hw12 =>
          have hpos := hDS d0 e0 w1 w2 hd he1 hde hw1 hw2 hw12 b u hb1 hb4 hu
          rw [TupleShape.toVec_S, TupleShape.toVec_D, hswap]
          exact ⟨hpos.le, fun h0 ↦ absurd h0 hpos.ne'⟩
  | D b c u1 v1 hb hc1 hbc hu1 hv1 huv1 =>
      cases shO with
      | Z =>
          obtain ⟨h1, h2⟩ := hZ_left (.D b c u1 v1 hb hc1 hbc hu1 hv1 huv1)
          rw [TupleShape.toVec_D, hswap]
          exact ⟨h1, fun h0 ↦ absurd h0 (by
            intro hz0
            have hc := h2 hz0 ⟨0, by omega⟩ ⟨1, by omega⟩
            have hev0 : Even (0 : ℕ) := by decide
            have hodd1 : ¬ Even (1 : ℕ) := by decide
            simp only [mkVec8Sq_def, mkVec8_def, shapeS_def, TupleShape.toVec_D, hev0, hodd1,
              ↓reduceIte] at hc
            rw [shapeD_def] at hc
            simp only [show (1 : ℕ) / 2 < b by omega, ↓reduceIte] at hc
            norm_num at hc
            nlinarith)⟩
      | S d0 w hd1 hd4 hw =>
          have hpos := hDS b c u1 v1 hb hc1 hbc hu1 hv1 huv1 d0 w hd1 hd4 hw
          exact ⟨hpos.le, fun h0 ↦ absurd h0 hpos.ne'⟩
      | D d0 e0 u2 v2 hd he1 hde hu2 hv2 huv2 =>
          have hsum_eq : u1 + v1 = u2 + v2 := by
            let ke1 := σE ⟨0, by omega⟩
            let ke2 := σE ⟨b, by omega⟩
            let ko1 := σO ⟨0, by omega⟩
            let ko2 := σO ⟨d0, by omega⟩
            have hke1 : sE ke1 = u1 := by
              rw [hσE ⟨0, by omega⟩]; simp [shapeD_def, show 0 < b by omega]
            have hke2 : sE ke2 = v1 := by
              rw [hσE ⟨b, by omega⟩]; simp [shapeD_def, show b < b + c by omega]
            have hko1 : sO ko1 = u2 := by
              rw [hσO ⟨0, by omega⟩]; simp [shapeD_def, show 0 < d0 by omega]
            have hko2 : sO ko2 = v2 := by
              rw [hσO ⟨d0, by omega⟩]; simp [shapeD_def, show d0 < d0 + e0 by omega]
            have hy_ke1 : y ⟨2 * ke1.val, by omega⟩ = u1 ^ 2 := by
              have hsq := Real.sq_sqrt (hy ⟨2 * ke1.val, by omega⟩)
              change sE ke1 ^ 2 = _ at hsq; rw [hke1] at hsq; exact hsq.symm
            have hy_ke2 : y ⟨2 * ke2.val, by omega⟩ = v1 ^ 2 := by
              have hsq := Real.sq_sqrt (hy ⟨2 * ke2.val, by omega⟩)
              change sE ke2 ^ 2 = _ at hsq; rw [hke2] at hsq; exact hsq.symm
            have hy_ko1 : y ⟨2 * ko1.val + 1, by omega⟩ = u2 ^ 2 := by
              have hsq := Real.sq_sqrt (hy ⟨2 * ko1.val + 1, by omega⟩)
              change sO ko1 ^ 2 = _ at hsq; rw [hko1] at hsq; exact hsq.symm
            have hy_ko2 : y ⟨2 * ko2.val + 1, by omega⟩ = v2 ^ 2 := by
              have hsq := Real.sq_sqrt (hy ⟨2 * ko2.val + 1, by omega⟩)
              change sO ko2 ^ 2 = _ at hsq; rw [hko2] at hsq; exact hsq.symm
            have hrel := hC.2.2 (u1 ^ 2) (v1 ^ 2) (u2 ^ 2) (v2 ^ 2)
              (fun h ↦ huv1 (by nlinarith)) (fun h ↦ huv2 (by nlinarith))
              ⟨⟨2 * ke1.val, by omega⟩, ⟨ke1.val, by simp [two_mul]⟩,
                hy_ke1 ▸ sq_pos_of_pos hu1, hy_ke1⟩
              ⟨⟨2 * ke2.val, by omega⟩, ⟨ke2.val, by simp [two_mul]⟩,
                hy_ke2 ▸ sq_pos_of_pos hv1, hy_ke2⟩
              ⟨⟨2 * ko1.val + 1, by omega⟩, ⟨ko1.val, rfl⟩,
                hy_ko1 ▸ sq_pos_of_pos hu2, hy_ko1⟩
              ⟨⟨2 * ko2.val + 1, by omega⟩, ⟨ko2.val, rfl⟩,
                hy_ko2 ▸ sq_pos_of_pos hv2, hy_ko2⟩
            rw [Real.sqrt_sq hu1.le, Real.sqrt_sq hv1.le, Real.sqrt_sq hu2.le, Real.sqrt_sq hv2.le]
              at hrel
            exact hrel
          by_cases hlex : b < d0 ∨ (b = d0 ∧ c ≤ e0)
          · have hpos := hDD_ordered b c d0 e0 u1 v1 u2 v2 hlex hb hc1 hbc hd he1 hde
              hu1 hv1 huv1 hu2 hv2 huv2 hsum_eq
            exact ⟨hpos.le, fun h0 ↦ absurd h0 hpos.ne'⟩
          · have hlex' : d0 < b ∨ (d0 = b ∧ e0 ≤ c) := by omega
            have hpos := hDD_ordered d0 e0 b c u2 v2 u1 v1 hlex' hd he1 hde hb hc1 hbc
              hu2 hv2 huv2 hu1 hv1 huv1 hsum_eq.symm
            rw [TupleShape.toVec_D, TupleShape.toVec_D, hswap]
            exact ⟨hpos.le, fun h0 ↦ absurd h0 hpos.ne'⟩

/-- Nonnegativity of `phi8` on all nonnegative 8-tuples satisfying property `(𝒞)`. -/
theorem phi8_nonneg_of_propertyC (y : Fin 8 → ℝ) (hy : ∀ i, 0 ≤ y i) (hC : SatisfiesPropertyC y) :
    0 ≤ phi8 y :=
  (phi8_propertyC_cases y hy hC).1

/-- Equality characterization for `phi8` under property `(𝒞)`: `phi8 y = 0` implies `y` is
constant. -/
theorem phi8_eq_zero_imp_const_of_propertyC (y : Fin 8 → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hC : SatisfiesPropertyC y) (h0 : phi8 y = 0) : ∀ i j : Fin 8, y i = y j :=
  (phi8_propertyC_cases y hy hC).2 h0

/-- The cyclic arrangement inequality at `(a, b) = (1, 1)` holds for `n = 8`. -/
theorem holdsFor_one_one_eight : HoldsFor 1 1 8 :=
  holdsFor_eight_of_phi8_nonneg (lem_lagrange_nonneg phi8_nonneg_of_propertyC)

/-- Complete characterization for `(a, b) = (1, 1)`: `HoldsFor 1 1 n ↔ n ≤ 8`. -/
theorem holdsFor_one_one_iff (n : ℕ) : HoldsFor 1 1 n ↔ n ≤ 8 :=
  ⟨fun h ↦ by by_contra hgt; push Not at hgt; exact not_holdsFor_one_one_of_nine_le hgt h,
   fun hle ↦ holdsFor_of_le zero_le_one zero_le_one hle holdsFor_one_one_eight⟩

/-- Theorem 1.1 (`\label{thm:N11}`): `N(1, 1) = 8`. -/
theorem thresholdN_one_one_eq_eight : thresholdN 1 1 = 8 :=
  le_antisymm thresholdN_one_one_le_eight (natCast_le_thresholdN_of_holdsFor holdsFor_one_one_eight)

/-- Theorem 1.1 (`\label{thm:N11}`), equality case at `n = 8`: equality holds in the cyclic
arrangement inequality for `x : Fin 8 → ℝ` (`x ≥ 0`) if and only if all entries are equal. -/
theorem thm_N11_eq_iff (x : Fin 8 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i : Fin 8, x i) * cyclicSum 1 1 x = (∑ i : Fin 8, x i ^ exponentC 1 1) ^ 2 ↔
      ∀ i j : Fin 8, x i = x j := by
  refine ⟨eq_const_of_cyclicSum_one_one_eq_of_phi8
    (lem_lagrange_nonneg phi8_nonneg_of_propertyC)
    (lem_lagrange_eq phi8_nonneg_of_propertyC phi8_eq_zero_imp_const_of_propertyC) x hx, ?_⟩
  intro hconst
  have hexp : exponentC 1 1 = (3 / 2 : ℝ) := by rw [exponentC_def]; norm_num
  set u := x 0
  have hu : 0 ≤ u := hx 0
  have hx_eq : ∀ i : Fin 8, x i = u := fun i ↦ hconst i 0
  have hS : ∑ i : Fin 8, x i = 8 * u := by
    simp only [hx_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hC : cyclicSum 1 1 x = 8 * u ^ 2 := by
    simp only [cyclicSum_def, hx_eq, Real.rpow_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  have hP : ∑ i : Fin 8, x i ^ exponentC 1 1 = 8 * u ^ (3 / 2 : ℝ) := by
    simp only [hexp, hx_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hu3 : (u ^ (3 / 2 : ℝ)) ^ 2 = u ^ 3 := by
    rw [← Real.rpow_natCast (u ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hu]
    norm_num
  rw [hS, hC, hP, mul_pow, hu3]; ring

/-! ### 5. Remark 5.3: Symmetric Spectral Proof for `n = 7` -/

/-- Exact algebraic bound `cos (2π / 7) < 5 / 8` from the minimal cubic
`8 c^3 + 4 c^2 - 4 c - 1 = 0`. -/
theorem cos_two_pi_div_seven_lt : Real.cos (2 * Real.pi / 7) < 5 / 8 := by
  set θ := 2 * Real.pi / 7
  set c := Real.cos θ
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt_pi : θ < Real.pi := by dsimp [θ]; linarith [Real.pi_pos]
  have hc_lt_one : c < 1 := by
    simpa [c] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ_lt_pi.le hθ_pos
  have h43 : Real.cos (4 * θ) = Real.cos (3 * θ) := by
    rw [show 4 * θ = 2 * Real.pi - 3 * θ by dsimp [θ]; ring, Real.cos_two_pi_sub]
  have hcos3 : Real.cos (3 * θ) = 4 * c ^ 3 - 3 * c := Real.cos_three_mul θ
  have hcos4 : Real.cos (4 * θ) = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]
    dsimp [c]; ring
  have hpoly4 : (c - 1) * (8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1) = 0 := by
    have hdiff : Real.cos (4 * θ) - Real.cos (3 * θ) = 0 := sub_eq_zero.mpr h43
    calc
      (c - 1) * (8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1) =
          (8 * c ^ 4 - 8 * c ^ 2 + 1) - (4 * c ^ 3 - 3 * c) := by ring
      _ = Real.cos (4 * θ) - Real.cos (3 * θ) := by rw [← hcos4, ← hcos3]
      _ = 0 := hdiff
  have hcubic : 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 = 0 :=
    (mul_eq_zero.mp hpoly4).resolve_left (sub_ne_zero.mpr hc_lt_one.ne)
  by_contra hge; push Not at hge
  have hfac : 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 =
      (c - 5 / 8) * (8 * c ^ 2 + 9 * c + 13 / 8) + 1 / 64 := by ring
  have hpos : 0 < (c - 5 / 8) * (8 * c ^ 2 + 9 * c + 13 / 8) + 1 / 64 := by nlinarith
  linarith

/-- Symmetric spectral upper bound for `n = 7` (Remark 5.3):
`∑ x_i x_{i+1} ≤ (5 / 8) ∑ x_i^2 + (3 / 56) (∑ x_i)^2`. -/
theorem lem_spectral_symm_seven (x : Fin 7 → ℝ) :
    ∑ i : Fin 7, x i * x (cycNext i) ≤
      (5 / 8 : ℝ) * (∑ i : Fin 7, x i ^ 2) + (3 / 56 : ℝ) * (∑ i : Fin 7, x i) ^ 2 := by
  set S := ∑ i : Fin 7, x i
  set m := S / 7
  let w : Fin 7 → ℝ := fun i ↦ x i - m
  have hm7 : 7 * m = S := mul_div_cancel₀ S (by norm_num)
  have hw_sum : ∑ i : Fin 7, w i = 0 := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  have hw_next_sum : ∑ i : Fin 7, w (cycNext i) = 0 := (sum_cycNext w).trans hw_sum
  have hx_sq : ∑ i : Fin 7, x i ^ 2 = (∑ i : Fin 7, w i ^ 2) + 7 * m ^ 2 := by
    have h1 : ∀ i : Fin 7, x i ^ 2 = w i ^ 2 + 2 * m * w i + m ^ 2 := fun i ↦ by dsimp [w]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    simp [hw_sum]
  have hx_shift : ∑ i : Fin 7, x i * x (cycNext i) =
      (∑ i : Fin 7, w i * w (cycNext i)) + 7 * m ^ 2 := by
    have h1 : ∀ i : Fin 7, x i * x (cycNext i) =
        w i * w (cycNext i) + m * w i + m * w (cycNext i) + m ^ 2 := fun i ↦ by dsimp [w]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    simp [hw_sum, hw_next_sum]
  have hspec := (sum_mul_shift_le_cos (by norm_num : 2 ≤ 7) w hw_sum).trans
    (mul_le_mul_of_nonneg_right cos_two_pi_div_seven_lt.le
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)))
  rw [hx_shift, hx_sq, ← hm7]
  linarith

/-- Remark 5.3 (`\label{rem:n7}`): the symmetric spectral upper bound implies the cyclic
arrangement inequality at `(a, b) = (1, 1)` for `n = 7`. -/
theorem holdsFor_seven_symmetric (x : Fin 7 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i : Fin 7, x i) *
      ((5 / 8 : ℝ) * (∑ i : Fin 7, x i ^ 2) + (3 / 56 : ℝ) * (∑ i : Fin 7, x i) ^ 2) ≤
      (∑ i : Fin 7, x i ^ (3 / 2 : ℝ)) ^ 2 := by
  obtain ⟨y, hy0, hS, hP, hQ, a, b, hab⟩ := exists_at_most_two_pos_of_max_sumSq x hx
  have hS_nn : 0 ≤ ∑ i : Fin 7, x i := Finset.sum_nonneg fun i _ ↦ hx i
  have hphi_le : phi7 y ≤ phi7 x := by
    simp only [phi7_def]
    rw [hS, hP]
    nlinarith
  suffices hphi_y : 0 ≤ phi7 y by
    have hphi_x : 0 ≤ phi7 x := le_trans hphi_y hphi_le
    simp only [phi7_def] at hphi_x
    linarith
  let s : Fin 7 → ℝ := fun k ↦ Real.sqrt (y k)
  have hs_nn : ∀ k, 0 ≤ s k := fun k ↦ Real.sqrt_nonneg _
  have hphi_perm : ∀ σ : Equiv.Perm (Fin 7), phi7 (y ∘ σ) = phi7 y := fun σ ↦ by
    simp only [phi7_def, Function.comp_apply]
    rw [Equiv.sum_comp σ (fun k ↦ y k ^ (3 / 2 : ℝ)), Equiv.sum_comp σ y,
      Equiv.sum_comp σ (fun k ↦ y k ^ 2)]
  have hphi_smul : ∀ {r : ℝ} (hr : 0 ≤ r) {z : Fin 7 → ℝ} (hz : ∀ k, 0 ≤ z k),
      phi7 (fun k ↦ r ^ 2 * z k) = r ^ 6 * phi7 z := by
    intro r hr z hz
    have h1 : (∑ k : Fin 7, (r ^ 2 * z k) ^ (3 / 2 : ℝ)) =
        r ^ 3 * ∑ k : Fin 7, z k ^ (3 / 2 : ℝ) := by
      have hterm : ∀ k : Fin 7, (r ^ 2 * z k) ^ (3 / 2 : ℝ) = r ^ 3 * z k ^ (3 / 2 : ℝ) :=
        fun k ↦ by
        rw [Real.mul_rpow (sq_nonneg r) (hz k), sq_rpow_three_halves hr]
      simp_rw [hterm, ← Finset.mul_sum]
    have h2 : (∑ k : Fin 7, r ^ 2 * z k) = r ^ 2 * ∑ k : Fin 7, z k := (Finset.mul_sum _ _ _).symm
    have h3 : (∑ k : Fin 7, (r ^ 2 * z k) ^ 2) = r ^ 4 * ∑ k : Fin 7, z k ^ 2 := by
      have hterm : ∀ k : Fin 7, (r ^ 2 * z k) ^ 2 = r ^ 4 * z k ^ 2 := fun k ↦ by ring
      simp_rw [hterm, ← Finset.mul_sum]
    simp only [phi7_def]
    rw [h1, h2, h3]
    ring
  classical
  by_cases hz : ∀ k : Fin 7, s k = 0
  · have hyz : ∀ k : Fin 7, y k = 0 := fun k ↦ by
      have := Real.sq_sqrt (hy0 k); dsimp [s] at hz; rw [hz k] at this; linarith
    simp [phi7_def, hyz]
  · push Not at hz
    obtain ⟨k0, hk0_ne⟩ := hz
    have hk0_pos : 0 < s k0 := lt_of_le_of_ne (hs_nn k0) (Ne.symm hk0_ne)
    have hs_two : ∀ k : Fin 7, s k = 0 ∨ s k = Real.sqrt a ∨ s k = Real.sqrt b := fun k ↦ by
      rcases eq_or_lt_of_le (hy0 k) with hk0 | hkpos
      · exact Or.inl (by simp [s, ← hk0])
      · rcases hab k hkpos with h | h
        · exact Or.inr (Or.inl (by simp [s, h]))
        · exact Or.inr (Or.inr (by simp [s, h]))
    by_cases hone : ∃ u : ℝ, 0 < u ∧ ∀ k : Fin 7, s k = 0 ∨ s k = u
    · rcases hone with ⟨u, hu, hall⟩
      let S₁ : Finset (Fin 7) := Finset.univ.filter (fun k ↦ s k = u)
      obtain ⟨σ, hσ⟩ := exists_perm_fin_subset S₁
      have hb1 : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨k0, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hall k0).resolve_left hk0_pos.ne'⟩⟩
      have hb7 : S₁.card ≤ 7 := le_trans (Finset.card_le_univ S₁) (by simp)
      have hy_sc : y ∘ σ = fun k ↦ u ^ 2 * n7Vec S₁.card 0 0 k := by
        ext k
        have hsq := Real.sq_sqrt (hy0 (σ k))
        simp only [Function.comp_apply, n7Vec_def]
        split_ifs with hk1 hk2
        · have heq := (Finset.mem_filter.mp ((hσ k).mpr hk1)).2
          dsimp [s] at heq; rw [← hsq, heq]; ring
        · omega
        · have hnot : σ k ∉ S₁ := fun h ↦ hk1 ((hσ k).mp h)
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          have heq := (hall (σ k)).resolve_right hnot
          dsimp [s] at heq; rw [← hsq, heq]; ring
      have hvec_nn : ∀ k : Fin 7, 0 ≤ n7Vec S₁.card 0 0 k := fun k ↦ by
        simp only [n7Vec_def]; split_ifs <;> norm_num
      rw [← hphi_perm σ, hy_sc, hphi_smul hu.le hvec_nn]
      refine mul_nonneg (pow_nonneg hu.le 6) ?_
      have hval : ∀ m : ℕ, 1 ≤ m → m ≤ 7 → 0 ≤ phi7 (n7Vec m 0 0) := by
        intro m hm1 hm7
        interval_cases m <;>
          (simp only [phi7_def, n7Vec_def, Fin.sum_univ_seven]; norm_num)
      exact hval S₁.card hb1 hb7
    · set u := Real.sqrt a; set v := Real.sqrt b
      have hu : 0 < u := by
        by_contra hu0; apply hone
        refine ⟨v, ?_, fun k ↦ ?_⟩
        · rcases hs_two k0 with h | h | h <;> linarith
        · rcases hs_two k with h | h | h
          · exact Or.inl h
          · exact Or.inl (le_antisymm (by linarith) (hs_nn k))
          · exact Or.inr h
      have hv : 0 < v := by
        by_contra hv0; apply hone
        refine ⟨u, hu, fun k ↦ ?_⟩
        rcases hs_two k with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inl (le_antisymm (by linarith) (hs_nn k))
      have huv : u ≠ v := fun h ↦ hone ⟨u, hu, fun k ↦ by simpa [h] using hs_two k⟩
      let S₁ : Finset (Fin 7) := Finset.univ.filter (fun k ↦ s k = u)
      let S₂ : Finset (Fin 7) := Finset.univ.filter (fun k ↦ s k = v)
      have hdisj : Disjoint S₁ S₂ :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ huv (h1.symm.trans h2)
      have hb1 : 1 ≤ S₁.card := Finset.card_pos.mpr (by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hone; refine ⟨v, hv, fun k ↦ (hs_two k).imp_right fun h ↦ ?_⟩
        rcases h with ha | hb'
        · have : k ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
          simp [hemp] at this
        · exact hb')
      have hc1 : 1 ≤ S₂.card := Finset.card_pos.mpr (by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hone; refine ⟨u, hu, fun k ↦ (hs_two k).imp_right fun h ↦ ?_⟩
        rcases h with ha | hb'
        · exact ha
        · have : k ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩
          simp [hemp] at this)
      have hbc7 : S₁.card + S₂.card ≤ 7 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact le_trans (Finset.card_le_univ _) (by simp)
      obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_fin_two_sets S₁ S₂ hdisj
      set t := v / u
      have ht : 0 ≤ t := div_nonneg hv.le hu.le
      have hv_eq : v = u * t := (mul_div_cancel₀ v hu.ne').symm
      have hy_sc : y ∘ σ = fun k ↦ u ^ 2 * n7Vec S₁.card S₂.card t k := by
        ext k
        have hsq := Real.sq_sqrt (hy0 (σ k))
        simp only [Function.comp_apply, n7Vec_def]
        split_ifs with hk1 hk2
        · have heq := (Finset.mem_filter.mp ((hσ1 k).mpr hk1)).2
          dsimp [s] at heq; rw [← hsq, heq]; ring
        · have heq := (Finset.mem_filter.mp ((hσ2 k).mpr ⟨by omega, hk2⟩)).2
          dsimp [s] at heq; rw [← hsq, heq, hv_eq]; ring
        · have h1 : σ k ∉ S₁ := fun h ↦ hk1 ((hσ1 k).mp h)
          have h2 : σ k ∉ S₂ := fun h ↦ hk2 ((hσ2 k).mp h).2
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rcases hs_two (σ k) with h0 | ha | hb'
          · dsimp [s] at h0; rw [← hsq, h0]; ring
          · exact absurd ha h1
          · exact absurd hb' h2
      have hvec_nn : ∀ k : Fin 7, 0 ≤ n7Vec S₁.card S₂.card t k := fun k ↦ by
        simp only [n7Vec_def]; split_ifs <;> positivity
      rw [← hphi_perm σ, hy_sc, hphi_smul hu.le hvec_nn]
      refine mul_nonneg (pow_nonneg hu.le 6) ?_
      set b0 := S₁.card; set c0 := S₂.card
      have hb0_lo : 1 ≤ b0 := hb1; have hb0_hi : b0 ≤ 7 := by omega
      have hc0_lo : 1 ≤ c0 := hc1; have hc0_hi : c0 ≤ 7 := by omega
      interval_cases b0 <;> interval_cases c0 <;> try omega
      · exact n7_nonneg_1_1 ht
      · exact n7_nonneg_1_2 ht
      · exact n7_nonneg_1_3 ht
      · exact n7_nonneg_1_4 ht
      · exact n7_nonneg_1_5 ht
      · exact n7_nonneg_1_6 ht
      · exact n7_nonneg_2_1 ht
      · exact n7_nonneg_2_2 ht
      · exact n7_nonneg_2_3 ht
      · exact n7_nonneg_2_4 ht
      · exact n7_nonneg_2_5 ht
      · exact n7_nonneg_3_1 ht
      · exact n7_nonneg_3_2 ht
      · exact n7_nonneg_3_3 ht
      · exact n7_nonneg_3_4 ht
      · exact n7_nonneg_4_1 ht
      · exact n7_nonneg_4_2 ht
      · exact n7_nonneg_4_3 ht
      · exact n7_nonneg_5_1 ht
      · exact n7_nonneg_5_2 ht
      · exact n7_nonneg_6_1 ht

/-- Corollary of Remark 5.3: `HoldsFor 1 1 7` follows directly from the symmetric spectral
estimate. -/
theorem holdsFor_seven_of_symm : HoldsFor 1 1 7 := by
  rw [holdsFor_def]
  intro x hx
  have hexp : exponentC 1 1 = (3 / 2 : ℝ) := by rw [exponentC_def]; norm_num
  have hS : 0 ≤ ∑ i : Fin 7, x i := Finset.sum_nonneg fun i _ ↦ hx i
  have hcyc : cyclicSum 1 1 x = ∑ i : Fin 7, x i * x (cycNext i) := by simp [cyclicSum_def]
  rw [hexp, hcyc]
  exact (mul_le_mul_of_nonneg_left (lem_spectral_symm_seven x) hS).trans
    (holdsFor_seven_symmetric x hx)

end Papers.arxiv_2610_33653

