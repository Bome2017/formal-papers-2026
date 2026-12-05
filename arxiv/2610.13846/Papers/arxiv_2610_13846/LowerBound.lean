module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Drnovšek, Damjana Kokol Bukovšek,
   Nik Stopar, "On diagonal sections of Markov products of copulas", arXiv:2610.13846,
   https://arxiv.org/abs/2610.13846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.MarkovProduct
public import Papers.arxiv_2610_13846.Properties

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-!
# Diagonal Lower Bound for Copulas in the Range of $\Psi$ (Part 1)

This module formalizes the first part of Section 5 (`\label{sec:lower}`,
`Diagonal_sections_of_Markov_products.tex:513-648`) of `arXiv:2610.13846` (*On diagonal sections
of Markov products of copulas* by Roman Drnovšek, Damjana Kokol Bukovšek, and Nik Stopar):

1. The constrained diagonal lower bound `lowerDiagBound a d u` together with its branch evaluation
   and transition-point identities.
2. Proposition `\ref{prop:spodnja1}` (`diagSection_ge_of_mem_right`), establishing the quadratic
   lower bound for `C = Ψ(C₁)` on `[a, a*]` via `3 × 3` checkerboard positive semidefiniteness.
3. Proposition `\ref{prop:spodnja2}` (`diagSection_ge_of_mem_left`), establishing the quadratic
   lower bound on `[a**, a]` via survival duality (`psi_survival`).
4. Proposition `\ref{prop:real_spodnja1}` (`exists_checkerboard_psi_lower_right_of_lt`,
   `exists_checkerboard_psi_lower_right_eq`, and `exists_checkerboard_psi_lower_right`),
   constructing a checkerboard copula `A = Ψ(A₁)` attaining the lower bound on `[a, 1]`.

## Main declarations

* `Papers.arxiv_2610_13846.lowerDiagBound`, `Papers.arxiv_2610_13846.lowerDiagBound_def`,
  `Papers.arxiv_2610_13846.lowerDiagBound_apply`,
  `Papers.arxiv_2610_13846.lowerDiagBound_of_le_left`,
  `Papers.arxiv_2610_13846.lowerDiagBound_of_mem_left`,
  `Papers.arxiv_2610_13846.lowerDiagBound_of_mem_right`,
  `Papers.arxiv_2610_13846.lowerDiagBound_of_ge_right`,
  `Papers.arxiv_2610_13846.lowerDiagBound_self`,
  `Papers.arxiv_2610_13846.lowerDiagBound_left_at_starStar`,
  `Papers.arxiv_2610_13846.lowerDiagBound_right_at_star`: constrained diagonal lower bound and
  branch evaluation API.
* `Papers.arxiv_2610_13846.div_sub_sq_eq_star_div`,
  `Papers.arxiv_2610_13846.add_one_sub_two_mul_div_eq_starStar_div`: coefficient identities for
  the transition points `a* = d / a` and `a** = (a - d) / (1 - a)`.
* `Papers.arxiv_2610_13846.diagSection_ge_of_mem_right`: Proposition `\ref{prop:spodnja1}`.
* `Papers.arxiv_2610_13846.diagSection_ge_of_mem_left`: Proposition `\ref{prop:spodnja2}`.
* `Papers.arxiv_2610_13846.exists_checkerboard_psi_lower_right_of_lt`,
  `Papers.arxiv_2610_13846.exists_checkerboard_psi_lower_right_eq`,
  `Papers.arxiv_2610_13846.exists_checkerboard_psi_lower_right`: Proposition
  `\ref{prop:real_spodnja1}`.

## Source correspondence

* Lower bound function (`Diagonal_sections_of_Markov_products.tex:695-700`): `lowerDiagBound` and
  branch lemmas.
* Proposition `\ref{prop:spodnja1}` (`Diagonal_sections_of_Markov_products.tex:519-550`):
  `diagSection_ge_of_mem_right`, `div_sub_sq_eq_star_div`.
* Proposition `\ref{prop:spodnja2}` (`Diagonal_sections_of_Markov_products.tex:554-571`):
  `diagSection_ge_of_mem_left`, `add_one_sub_two_mul_div_eq_starStar_div`.
* Proposition `\ref{prop:real_spodnja1}` (`Diagonal_sections_of_Markov_products.tex:575-647`):
  `exists_checkerboard_psi_lower_right_of_lt`, `exists_checkerboard_psi_lower_right_eq`,
  `exists_checkerboard_psi_lower_right`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2610_13846

/-! ### 1. The Constrained Lower Bound Function `lowerDiagBound` -/

section LowerDiagBound

/-- The constrained diagonal lower bound function on `[0, 1]` for a copula `C = Ψ(C₁)`
satisfying `C(a, a) = d`, with transition points `a** = (a - d) / (1 - a)` and `a* = d / a`. -/
def lowerDiagBound (a d u : ℝ) : ℝ :=
  if (a - d) / (1 - a) ≤ u ∧ u ≤ a then
    (d + 1 - 2 * a) / (d - a ^ 2) * (u - a) ^ 2 + 2 * (u - a) + d
  else if a ≤ u ∧ u ≤ d / a then
    d / (d - a ^ 2) * (u - a) ^ 2 + d
  else u ^ 2

/-- Unapplied definitional unfolding of `lowerDiagBound`. -/
theorem lowerDiagBound_def :
    lowerDiagBound = fun a d u ↦
      if (a - d) / (1 - a) ≤ u ∧ u ≤ a then
        (d + 1 - 2 * a) / (d - a ^ 2) * (u - a) ^ 2 + 2 * (u - a) + d
      else if a ≤ u ∧ u ≤ d / a then
        d / (d - a ^ 2) * (u - a) ^ 2 + d
      else u ^ 2 :=
  (rfl)

/-- Pointwise definitional unfolding of `lowerDiagBound`. -/
theorem lowerDiagBound_apply (a d u : ℝ) :
    lowerDiagBound a d u =
      if (a - d) / (1 - a) ≤ u ∧ u ≤ a then
        (d + 1 - 2 * a) / (d - a ^ 2) * (u - a) ^ 2 + 2 * (u - a) + d
      else if a ≤ u ∧ u ≤ d / a then
        d / (d - a ^ 2) * (u - a) ^ 2 + d
      else u ^ 2 :=
  (rfl)

private lemma starStar_le_self {a d : ℝ} (ha1 : a < 1) (hd : a ^ 2 ≤ d) :
    (a - d) / (1 - a) ≤ a := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  rw [div_le_iff₀ h1a]
  nlinarith

private lemma self_le_star {a d : ℝ} (ha0 : 0 < a) (hd : a ^ 2 ≤ d) : a ≤ d / a := by
  rw [le_div_iff₀ ha0]
  nlinarith

/-- Evaluation of `lowerDiagBound` to the left of `a** = (a - d) / (1 - a)`. -/
theorem lowerDiagBound_of_le_left {a d u : ℝ} (ha1 : a < 1) (hd : a ^ 2 ≤ d)
    (hu : u < (a - d) / (1 - a)) : lowerDiagBound a d u = u ^ 2 := by
  have hle : u < a := hu.trans_le (starStar_le_self ha1 hd)
  rw [lowerDiagBound_apply]
  split_ifs with hleft hright
  · exact absurd hleft.1 hu.not_ge
  · exact absurd hright.1 hle.not_ge
  · rfl

/-- Evaluation of `lowerDiagBound` on the left quadratic piece `[a**, a]`. -/
theorem lowerDiagBound_of_mem_left {a d u : ℝ} (h1 : (a - d) / (1 - a) ≤ u) (h2 : u ≤ a) :
    lowerDiagBound a d u =
      (d + 1 - 2 * a) / (d - a ^ 2) * (u - a) ^ 2 + 2 * (u - a) + d := by
  rw [lowerDiagBound_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h

/-- Evaluation of `lowerDiagBound` on the right quadratic piece `[a, a*]`. -/
theorem lowerDiagBound_of_mem_right {a d u : ℝ} (h1 : a ≤ u) (h2 : u ≤ d / a) :
    lowerDiagBound a d u = d / (d - a ^ 2) * (u - a) ^ 2 + d := by
  rw [lowerDiagBound_apply]
  split_ifs with hleft hright
  · have hua : u = a := le_antisymm hleft.2 h1
    subst hua
    ring
  · rfl
  · exact absurd ⟨h1, h2⟩ hright

/-- Evaluation of `lowerDiagBound` to the right of `a* = d / a`. -/
theorem lowerDiagBound_of_ge_right {a d u : ℝ} (ha0 : 0 < a) (hd : a ^ 2 ≤ d)
    (hu : d / a < u) : lowerDiagBound a d u = u ^ 2 := by
  have hgt : a < u := (self_le_star ha0 hd).trans_lt hu
  rw [lowerDiagBound_apply]
  split_ifs with hleft hright
  · exact absurd hleft.2 hgt.not_ge
  · exact absurd hright.2 hu.not_ge
  · rfl

/-- Evaluation of `lowerDiagBound` at the pinned diagonal point `u = a`. -/
theorem lowerDiagBound_self {a d : ℝ} (ha1 : a < 1) (hd : a ^ 2 ≤ d) :
    lowerDiagBound a d a = d := by
  rw [lowerDiagBound_of_mem_left (starStar_le_self ha1 hd) le_rfl]
  ring

/-- Continuity / tangency value of `lowerDiagBound` at the lower transition point `a**`. -/
theorem lowerDiagBound_left_at_starStar {a d : ℝ} (ha1 : a < 1) (hd : a ^ 2 < d) :
    lowerDiagBound a d ((a - d) / (1 - a)) = ((a - d) / (1 - a)) ^ 2 := by
  rw [lowerDiagBound_of_mem_left le_rfl (starStar_le_self ha1 hd.le)]
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.ne'
  have hda : d - a ^ 2 ≠ 0 := sub_ne_zero.mpr hd.ne'
  field_simp [h1a, hda]
  ring

/-- Continuity / tangency value of `lowerDiagBound` at the upper transition point `a*`. -/
theorem lowerDiagBound_right_at_star {a d : ℝ} (ha0 : 0 < a) (hd : a ^ 2 < d) :
    lowerDiagBound a d (d / a) = (d / a) ^ 2 := by
  rw [lowerDiagBound_of_mem_right (self_le_star ha0 hd.le) le_rfl]
  have ha_ne : a ≠ 0 := ha0.ne'
  have hda : d - a ^ 2 ≠ 0 := sub_ne_zero.mpr hd.ne'
  field_simp [ha_ne, hda]
  ring

/-- Algebraic reformulation of the right-branch quadratic coefficient in terms of `a* = d / a`. -/
theorem div_sub_sq_eq_star_div {a d : ℝ} (ha0 : a ≠ 0) (hd : d ≠ a ^ 2) :
    d / (d - a ^ 2) = (d / a) / (d / a - a) := by
  have hda : d - a ^ 2 ≠ 0 := sub_ne_zero.mpr hd
  have hstar : d / a - a ≠ 0 := by
    rw [div_sub' ha0, ← sq]
    exact div_ne_zero hda ha0
  field_simp [ha0, hda, hstar]

/-- Algebraic reformulation of the left-branch quadratic coefficient in terms of
`a** = (a - d) / (1 - a)`. -/
theorem add_one_sub_two_mul_div_eq_starStar_div {a d : ℝ} (ha1 : a ≠ 1) (hd : d ≠ a ^ 2) :
    (d + 1 - 2 * a) / (d - a ^ 2) =
      (1 - (a - d) / (1 - a)) / (a - (a - d) / (1 - a)) := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hda : d - a ^ 2 ≠ 0 := sub_ne_zero.mpr hd
  have hden_eq : a - (a - d) / (1 - a) = (d - a ^ 2) / (1 - a) := by
    field_simp [h1a]
    ring
  rw [hden_eq]
  field_simp [h1a, hda]
  ring

end LowerDiagBound

/-! ### 2. Lower Bounds on `[a, a*]` and `[a**, a]` (`\ref{prop:spodnja1}`, `\ref{prop:spodnja2}`)
-/

section LowerBoundInequalities

/-- **Proposition `\ref{prop:spodnja1}`**: if `C = Ψ(C₁)` for some copula `C₁`, `a ∈ (0, 1)`, and
`d = C(a, a) > a²`, then for every `u ∈ [a, d / a]` we have
`C(u, u) ≥ d / (d - a²) * (u - a)² + d`. -/
theorem diagSection_ge_of_mem_right {C C₁ : Copula} (hC : C = C₁.psi) {a : unitInterval}
    (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1) (hd : (a : ℝ) ^ 2 < C a a) {u : unitInterval}
    (hua : (a : ℝ) ≤ u) (hu_star : (u : ℝ) ≤ C a a / (a : ℝ)) :
    C a a / (C a a - (a : ℝ) ^ 2) * ((u : ℝ) - a) ^ 2 + C a a ≤ C u u := by
  rcases eq_or_lt_of_le hua with hua_eq | hua_lt
  · have hu_eq : u = a := Subtype.ext hua_eq.symm
    subst hu_eq
    simp
  rcases eq_or_lt_of_le (unitInterval.le_one u) with hu1 | hu1
  · have hu_eq : u = 1 := Subtype.ext hu1
    subst hu_eq
    have hCa_le : C a a ≤ a := C.le_left a a
    have h1_le : (1 : ℝ) ≤ C a a / a := by simpa using hu_star
    have hCa_ge : (a : ℝ) ≤ C a a := by
      simpa only [one_mul] using (le_div_iff₀ ha0).mp h1_le
    have hCa : C a a = a := le_antisymm hCa_le hCa_ge
    rw [hCa, Icc.coe_one, C.one_one]
    have ha_ne : (a : ℝ) ≠ 0 := ha0.ne'
    have h1a_ne : 1 - (a : ℝ) ≠ 0 := sub_ne_zero.mpr ha1.ne'
    have hsub_ne : (a : ℝ) - (a : ℝ) ^ 2 ≠ 0 := by
      rw [show (a : ℝ) - (a : ℝ) ^ 2 = (a : ℝ) * (1 - a) by ring]
      exact mul_ne_zero ha_ne h1a_ne
    refine le_of_eq ?_
    field_simp [ha_ne, hsub_ne]
    ring
  · have hau : a < u := Subtype.coe_lt_coe.mp hua_lt
    let Q : StrictUnitPartition 3 := StrictUnitPartition.three a u ha0 hau hu1
    let A : Copula :=
      checkerboardExtend Q Q (fun i j ↦ C (Q.pts i) (Q.pts j)) (IsDiscreteCopula.of_copula Q Q C)
    obtain ⟨D₁, hA⟩ := checkerboardExtend_mem_range_psi hC Q
    have hS_psd : (valMatrix A Q Q).PosSemidef := valMatrix_posSemidef_of_eq_psi Q hA
    have hdet : 0 ≤ (valMatrix A Q Q).det := hS_psd.det_nonneg
    have hpts1 : Q.pts 1 = a := by simp [Q]
    have hpts2 : Q.pts 2 = u := by simp [Q]
    have hpts3 : Q.pts (Fin.last 3) = 1 := Q.pts_last_eq
    have hC_symm : C.IsSymmetric := by
      rw [hC]
      exact Copula.isSymmetric_psi C₁
    have hS_entry (p q : Fin 3) : valMatrix A Q Q p q = C (Q.pts p.succ) (Q.pts q.succ) := by
      rw [valMatrix_apply]
      exact checkerboardExtend_pts Q Q (fun i j ↦ C (Q.pts i) (Q.pts j))
        (IsDiscreteCopula.of_copula Q Q C) p.succ q.succ
    have h00 : valMatrix A Q Q 0 0 = C a a := by
      rw [hS_entry]; change C (Q.pts 1) (Q.pts 1) = C a a; rw [hpts1]
    have h01 : valMatrix A Q Q 0 1 = C a u := by
      rw [hS_entry]; change C (Q.pts 1) (Q.pts 2) = C a u; rw [hpts1, hpts2]
    have h02 : valMatrix A Q Q 0 2 = a := by
      rw [hS_entry]; change C (Q.pts 1) (Q.pts (Fin.last 3)) = a; rw [hpts1, hpts3, C.one_right]
    have h10 : valMatrix A Q Q 1 0 = C a u := by
      rw [hS_entry]; change C (Q.pts 2) (Q.pts 1) = C a u
      rw [hpts1, hpts2, (Copula.isSymmetric_iff.mp hC_symm) u a]
    have h11 : valMatrix A Q Q 1 1 = C u u := by
      rw [hS_entry]; change C (Q.pts 2) (Q.pts 2) = C u u; rw [hpts2]
    have h12 : valMatrix A Q Q 1 2 = u := by
      rw [hS_entry]; change C (Q.pts 2) (Q.pts (Fin.last 3)) = u; rw [hpts2, hpts3, C.one_right]
    have h20 : valMatrix A Q Q 2 0 = a := by
      rw [hS_entry]; change C (Q.pts (Fin.last 3)) (Q.pts 1) = a; rw [hpts1, hpts3, C.one_left]
    have h21 : valMatrix A Q Q 2 1 = u := by
      rw [hS_entry]; change C (Q.pts (Fin.last 3)) (Q.pts 2) = u; rw [hpts2, hpts3, C.one_left]
    have h22 : valMatrix A Q Q 2 2 = 1 := by
      rw [hS_entry]; change C (Q.pts (Fin.last 3)) (Q.pts (Fin.last 3)) = 1
      rw [hpts3, C.one_one]
    rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22] at hdet
    set d : ℝ := C a a
    set x : ℝ := C a u
    set y : ℝ := C u u
    have hx_ge : d ≤ x := C.mono_right a hua
    have hdu : (a : ℝ) * u ≤ d := by
      have h := (le_div_iff₀ ha0).mp hu_star
      linarith
    have hquad : 0 ≤ (x + d - 2 * (a : ℝ) * u) * (x - d) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hx_ge)
    have hcomb :
        (y - d) * (d - (a : ℝ) ^ 2) - d * ((u : ℝ) - a) ^ 2 =
          (d * y * 1 - d * u * u - x * x * 1 + x * u * a + a * x * u - a * y * a) +
            (x + d - 2 * (a : ℝ) * u) * (x - d) := by
      ring
    have hmul_le : d * ((u : ℝ) - a) ^ 2 ≤ (y - d) * (d - (a : ℝ) ^ 2) := by
      linarith
    have hda_pos : 0 < d - (a : ℝ) ^ 2 := sub_pos.mpr hd
    have hdiv : d * ((u : ℝ) - a) ^ 2 / (d - (a : ℝ) ^ 2) ≤ y - d :=
      (div_le_iff₀ hda_pos).mpr hmul_le
    linarith [show d / (d - (a : ℝ) ^ 2) * ((u : ℝ) - a) ^ 2 =
      d * ((u : ℝ) - a) ^ 2 / (d - (a : ℝ) ^ 2) by ring]

/-- **Proposition `\ref{prop:spodnja2}`**: if `C = Ψ(C₁)` for some copula `C₁`, `a ∈ (0, 1)`, and
`d = C(a, a) > a²`, then for every `u ∈ [(a - d) / (1 - a), a]` we have
`C(u, u) ≥ (d + 1 - 2a) / (d - a²) * (u - a)² + 2(u - a) + d`. -/
theorem diagSection_ge_of_mem_left {C C₁ : Copula} (hC : C = C₁.psi) {a : unitInterval}
    (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1) (hd : (a : ℝ) ^ 2 < C a a) {u : unitInterval}
    (hu_ss : ((a : ℝ) - C a a) / (1 - a) ≤ u) (hua : (u : ℝ) ≤ a) :
    (C a a + 1 - 2 * (a : ℝ)) / (C a a - (a : ℝ) ^ 2) * ((u : ℝ) - a) ^ 2 +
        2 * ((u : ℝ) - a) + C a a ≤ C u u := by
  have hC_surv : C.survival = C₁.survival.psi := by
    rw [hC, psi_survival]
  let aHat : unitInterval := unitInterval.symm a
  let uHat : unitInterval := unitInterval.symm u
  have haHat0 : 0 < (aHat : ℝ) := by
    rw [unitInterval.coe_symm_eq]
    exact sub_pos.mpr ha1
  have haHat1 : (aHat : ℝ) < 1 := by
    rw [unitInterval.coe_symm_eq]
    linarith
  have h_surv_aa : C.survival aHat aHat = 1 - 2 * (a : ℝ) + C a a := by
    simp only [aHat, Copula.survival_apply, unitInterval.coe_symm_eq, unitInterval.symm_symm]
    ring
  have hd_hat : (aHat : ℝ) ^ 2 < C.survival aHat aHat := by
    rw [h_surv_aa, unitInterval.coe_symm_eq]
    have hsq : (1 - (a : ℝ)) ^ 2 = 1 - 2 * a + a ^ 2 := by ring
    linarith
  have huHat_ge : (aHat : ℝ) ≤ uHat := by
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    linarith
  have huHat_star : (uHat : ℝ) ≤ C.survival aHat aHat / (aHat : ℝ) := by
    rw [h_surv_aa, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    have h1a : 0 < 1 - (a : ℝ) := sub_pos.mpr ha1
    rw [le_div_iff₀ h1a]
    have hss : (a : ℝ) - C a a ≤ u * (1 - a) := (div_le_iff₀ h1a).mp hu_ss
    nlinarith
  have hbound := diagSection_ge_of_mem_right hC_surv haHat0 haHat1 hd_hat huHat_ge huHat_star
  have h_surv_uu : C.survival uHat uHat = 1 - 2 * (u : ℝ) + C u u := by
    simp only [uHat, Copula.survival_apply, unitInterval.coe_symm_eq, unitInterval.symm_symm]
    ring
  have hden : C.survival aHat aHat - (aHat : ℝ) ^ 2 = C a a - (a : ℝ) ^ 2 := by
    rw [h_surv_aa, unitInterval.coe_symm_eq]
    ring
  have hdiff : ((uHat : ℝ) - aHat) ^ 2 = ((u : ℝ) - a) ^ 2 := by
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    ring
  rw [hden, h_surv_aa, h_surv_uu, hdiff] at hbound
  have hnum : 1 - 2 * (a : ℝ) + C a a = C a a + 1 - 2 * a := by ring
  rw [hnum] at hbound
  linarith

end LowerBoundInequalities

/-! ### 3. Sharpness on `[a, 1]` (`\ref{prop:real_spodnja1}`) -/

section RealizabilityRight

private lemma checkerboard_diag_eq_sum_density {n : ℕ} {A : Copula} {Q : StrictUnitPartition n}
    (hA : IsCheckerboardOn A Q Q) (u : unitInterval) :
    A u u = ∑ i : Fin n, ∑ j : Fin n,
      densityMatrix A Q Q i j *
        (Q.pieceLen i * (Q.cellCov i u : ℝ)) * (Q.pieceLen j * (Q.cellCov j u : ℝ)) := by
  rw [hA.apply_eq_sum u u]
  have hM := massMatrix_eq_diagPieceMat_mul_densityMatrix_mul_diagPieceMat hA
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij := congrFun₂ hM i j
  rw [massMatrix_apply, diagPieceMat_def, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  rw [hij]
  ring

/-- **Proposition `\ref{prop:real_spodnja1}` (`d < a` case)**: for `a ∈ (0, 1]` and
`a² < d < a` (which implies `a < 1`), with `a* = d / a ∈ (a, 1)`, there exist a `3`-piece
symmetric checkerboard copula `A` on `Q × Q` with grid points `{0, a, a*, 1}` and a checkerboard
copula `A₁` on `P × Q` such that `A = Ψ(A₁)` and `A(u, u)` attains the `3`-piece lower bound on
`[0, a]`, `[a, a*]`, and `[a*, 1]`. -/
theorem exists_checkerboard_psi_lower_right_of_lt {a : unitInterval} (ha0 : 0 < (a : ℝ))
    {d : ℝ} (hd_gt : (a : ℝ) ^ 2 < d) (hd_lt : d < a) :
    ∃ (Q : StrictUnitPartition 3) (m : ℕ) (P : StrictUnitPartition m) (A A₁ : Copula),
      (Q.pts 1 : ℝ) = a ∧ (Q.pts 2 : ℝ) = d / a ∧
      IsCheckerboardOn A Q Q ∧ IsCheckerboardOn A₁ P Q ∧ A = A₁.psi ∧
        (∀ u : unitInterval, (u : ℝ) ≤ a → A u u = d / (a : ℝ) ^ 2 * (u : ℝ) ^ 2) ∧
        (∀ u : unitInterval, (a : ℝ) ≤ u → (u : ℝ) ≤ d / a →
          A u u = d / (d - (a : ℝ) ^ 2) * ((u : ℝ) - a) ^ 2 + d) ∧
        (∀ u : unitInterval, d / a ≤ (u : ℝ) → A u u = (u : ℝ) ^ 2) := by
  have hda_pos : 0 < d - (a : ℝ) ^ 2 := sub_pos.mpr hd_gt
  have hd_pos : 0 < d := lt_of_le_of_lt (sq_nonneg _) hd_gt
  have ha_lt_star : (a : ℝ) < d / a := by
    rw [lt_div_iff₀ ha0]
    nlinarith [hd_gt]
  have hstar_lt_one : d / (a : ℝ) < 1 := (div_lt_one ha0).mpr hd_lt
  let aStar : unitInterval :=
    ⟨d / a, (ha0.trans ha_lt_star).le, hstar_lt_one.le⟩
  have hab : a < aStar := Subtype.coe_lt_coe.mp ha_lt_star
  let Q : StrictUnitPartition 3 := StrictUnitPartition.three a aStar ha0 hab hstar_lt_one
  have hpts1 : Q.pts 1 = a := by simp [Q]
  have hpts2 : Q.pts 2 = aStar := by simp [Q]
  have hlen0 : Q.pieceLen 0 = (a : ℝ) := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts 1 : ℝ) - Q.pts 0 = a
    rw [hpts1, Q.pts_zero_eq, Icc.coe_zero, sub_zero]
  have hlen1 : Q.pieceLen 1 = d / (a : ℝ) - a := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts 2 : ℝ) - Q.pts 1 = d / a - a
    rw [hpts1, hpts2]
  have hlen2 : Q.pieceLen 2 = 1 - d / (a : ℝ) := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts (Fin.last 3) : ℝ) - Q.pts 2 = 1 - d / a
    rw [Q.pts_last_eq, hpts2, Icc.coe_one]
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    !![d / (a : ℝ) ^ 2, 0, 1; 0, d / (d - (a : ℝ) ^ 2), 1; 1, 1, 1]
  have hG_nn (i j : Fin 3) : 0 ≤ G i j := by
    fin_cases i <;> fin_cases j
    · exact div_nonneg hd_pos.le (sq_nonneg _)
    · exact le_rfl
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg hd_pos.le hda_pos.le
    · exact zero_le_one
    · exact zero_le_one
    · exact zero_le_one
    · exact zero_le_one
  have hG_row : G *ᵥ pieceVec Q = onesVec 3 := by
    ext i
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, onesVec_apply]
    simp only [pieceVec_apply, hlen0, hlen1, hlen2]
    fin_cases i <;> simp [G]
    · field_simp [ha0.ne']
      ring
    · field_simp [ha0.ne', hda_pos.ne']
      ring
  have hG_symm : Gᵀ = G := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G]
  have hG_col : Gᵀ *ᵥ pieceVec Q = onesVec 3 := by
    rw [hG_symm, hG_row]
  obtain ⟨A, hA, hGA⟩ := (isDensityMatrix_iff Q Q G).mpr ⟨hG_nn, hG_row, hG_col⟩
  let V : Matrix (Fin 3) (Fin 2) ℝ :=
    !![Real.sqrt d / (a : ℝ), 0;
      0, Real.sqrt (d / (d - (a : ℝ) ^ 2));
      (a : ℝ) / Real.sqrt d, Real.sqrt ((d - (a : ℝ) ^ 2) / d)]
  have hV_nn (i : Fin 3) (k : Fin 2) : 0 ≤ V i k := by
    fin_cases i <;> fin_cases k
    · exact div_nonneg (Real.sqrt_nonneg _) ha0.le
    · exact le_rfl
    · exact le_rfl
    · exact Real.sqrt_nonneg _
    · exact div_nonneg ha0.le (Real.sqrt_nonneg _)
    · exact Real.sqrt_nonneg _
  have hG_eq_V : G = V * Vᵀ := by
    have hsqrt_d_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change d / (a : ℝ) ^ 2 = (Real.sqrt d / a) * (Real.sqrt d / a) + 0 * 0
      rw [mul_zero, add_zero, div_mul_div_comm, Real.mul_self_sqrt hd_pos.le, sq]
    · change (0 : ℝ) = (Real.sqrt d / a) * 0 + 0 * Real.sqrt (d / (d - (a : ℝ) ^ 2))
      ring
    · change (1 : ℝ) = (Real.sqrt d / a) * (a / Real.sqrt d) +
        0 * Real.sqrt ((d - (a : ℝ) ^ 2) / d)
      rw [zero_mul, add_zero]
      field_simp [ha0.ne', hsqrt_d_ne]
    · change (0 : ℝ) = 0 * (Real.sqrt d / a) + Real.sqrt (d / (d - (a : ℝ) ^ 2)) * 0
      ring
    · change d / (d - (a : ℝ) ^ 2) = 0 * 0 +
        Real.sqrt (d / (d - (a : ℝ) ^ 2)) * Real.sqrt (d / (d - (a : ℝ) ^ 2))
      rw [mul_zero, zero_add, Real.mul_self_sqrt (div_nonneg hd_pos.le hda_pos.le)]
    · change (1 : ℝ) = 0 * ((a : ℝ) / Real.sqrt d) +
        Real.sqrt (d / (d - (a : ℝ) ^ 2)) * Real.sqrt ((d - (a : ℝ) ^ 2) / d)
      rw [zero_mul, zero_add, ← Real.sqrt_mul (div_nonneg hd_pos.le hda_pos.le)]
      have hprod : d / (d - (a : ℝ) ^ 2) * ((d - (a : ℝ) ^ 2) / d) = 1 := by
        field_simp [hd_pos.ne', hda_pos.ne']
      rw [hprod, Real.sqrt_one]
    · change (1 : ℝ) = ((a : ℝ) / Real.sqrt d) * (Real.sqrt d / a) +
        Real.sqrt ((d - (a : ℝ) ^ 2) / d) * 0
      rw [mul_zero, add_zero]
      field_simp [ha0.ne', hsqrt_d_ne]
    · change (1 : ℝ) = ((a : ℝ) / Real.sqrt d) * 0 +
        Real.sqrt ((d - (a : ℝ) ^ 2) / d) * Real.sqrt (d / (d - (a : ℝ) ^ 2))
      rw [mul_zero, zero_add, ← Real.sqrt_mul (div_nonneg hda_pos.le hd_pos.le)]
      have hprod : (d - (a : ℝ) ^ 2) / d * (d / (d - (a : ℝ) ^ 2)) = 1 := by
        field_simp [hd_pos.ne', hda_pos.ne']
      rw [hprod, Real.sqrt_one]
    · change (1 : ℝ) = ((a : ℝ) / Real.sqrt d) * ((a : ℝ) / Real.sqrt d) +
        Real.sqrt ((d - (a : ℝ) ^ 2) / d) * Real.sqrt ((d - (a : ℝ) ^ 2) / d)
      rw [div_mul_div_comm, Real.mul_self_sqrt hd_pos.le,
        Real.mul_self_sqrt (div_nonneg hda_pos.le hd_pos.le)]
      field_simp [hd_pos.ne']
      ring
  have hG_cp : (densityMatrix A Q Q).IsCompletelyPositiveMatrix := by
    rw [hGA, Matrix.isCompletelyPositiveMatrix_iff]
    exact ⟨2, V, hV_nn, hG_eq_V⟩
  obtain ⟨m, P, A₁, hA₁, hA_psi⟩ :=
    exists_checkerboard_psi_of_isCompletelyPositiveMatrix hA hG_cp
  refine ⟨Q, m, P, A, A₁, congrArg Subtype.val hpts1, congrArg Subtype.val hpts2, hA, hA₁,
    hA_psi, fun u hu ↦ ?_, fun u hu1 hu2 ↦ ?_, fun u hu ↦ ?_⟩
  · have hu_le1 : u ≤ Q.pts 1 := by rw [hpts1]; exact hu
    have hc0 : Q.pieceLen 0 * (Q.cellCov 0 u : ℝ) = (u : ℝ) := by
      have h0 : Q.pts (0 : Fin 3).castSucc ≤ u := by
        change Q.pts 0 ≤ u; rw [Q.pts_zero_eq]; exact unitInterval.nonneg'
      rw [Q.coe_cellCov_of_mem_Icc 0 h0 hu_le1, mul_div_cancel₀ _ (Q.pieceLen_ne_zero 0)]
      change (u : ℝ) - (Q.pts 0 : ℝ) = u
      rw [Q.pts_zero_eq, Icc.coe_zero, sub_zero]
    have hc1 : Q.pieceLen 1 * (Q.cellCov 1 u : ℝ) = 0 := by
      rw [Q.cellCov_of_le 1 hu_le1, Icc.coe_zero, mul_zero]
    have hc2 : Q.pieceLen 2 * (Q.cellCov 2 u : ℝ) = 0 := by
      rw [Q.cellCov_of_le 2 (hu_le1.trans (Q.mono (by decide : (1 : Fin 4) ≤ 2))),
        Icc.coe_zero, mul_zero]
    rw [checkerboard_diag_eq_sum_density hA u, hGA]
    simp_rw [Fin.sum_univ_three]
    rw [hc0, hc1, hc2]
    simp [G]
    ring
  · have hu_ge1 : Q.pts 1 ≤ u := by rw [hpts1]; exact hu1
    have hu_le2 : u ≤ Q.pts 2 := by rw [hpts2]; exact hu2
    have hc0 : Q.pieceLen 0 * (Q.cellCov 0 u : ℝ) = (a : ℝ) := by
      rw [Q.cellCov_of_ge 0 hu_ge1, Icc.coe_one, mul_one, hlen0]
    have hc1 : Q.pieceLen 1 * (Q.cellCov 1 u : ℝ) = (u : ℝ) - a := by
      rw [Q.coe_cellCov_of_mem_Icc 1 hu_ge1 hu_le2, mul_div_cancel₀ _ (Q.pieceLen_ne_zero 1)]
      change (u : ℝ) - (Q.pts 1 : ℝ) = u - a
      rw [hpts1]
    have hc2 : Q.pieceLen 2 * (Q.cellCov 2 u : ℝ) = 0 := by
      rw [Q.cellCov_of_le 2 hu_le2, Icc.coe_zero, mul_zero]
    rw [checkerboard_diag_eq_sum_density hA u, hGA]
    simp_rw [Fin.sum_univ_three]
    rw [hc0, hc1, hc2]
    simp [G]
    field_simp [ha0.ne']
    ring
  · have hu_ge2 : Q.pts 2 ≤ u := by rw [hpts2]; exact hu
    have hc0 : Q.pieceLen 0 * (Q.cellCov 0 u : ℝ) = (a : ℝ) := by
      rw [Q.cellCov_of_ge 0 ((Q.mono (by decide : (1 : Fin 4) ≤ 2)).trans hu_ge2),
        Icc.coe_one, mul_one, hlen0]
    have hc1 : Q.pieceLen 1 * (Q.cellCov 1 u : ℝ) = d / (a : ℝ) - a := by
      rw [Q.cellCov_of_ge 1 hu_ge2, Icc.coe_one, mul_one, hlen1]
    have hc2 : Q.pieceLen 2 * (Q.cellCov 2 u : ℝ) = (u : ℝ) - d / a := by
      have h3 : u ≤ Q.pts (2 : Fin 3).succ := by
        change u ≤ Q.pts (Fin.last 3); rw [Q.pts_last_eq]; exact unitInterval.le_one'
      rw [Q.coe_cellCov_of_mem_Icc 2 hu_ge2 h3, mul_div_cancel₀ _ (Q.pieceLen_ne_zero 2)]
      change (u : ℝ) - (Q.pts 2 : ℝ) = u - d / a
      rw [hpts2]
    rw [checkerboard_diag_eq_sum_density hA u, hGA]
    simp_rw [Fin.sum_univ_three]
    rw [hc0, hc1, hc2]
    simp [G]
    field_simp [ha0.ne', hda_pos.ne']
    ring

/-- **Proposition `\ref{prop:real_spodnja1}` (`d = a` case)**: for `a ∈ (0, 1)`, with `2`-piece
partition `Q = StrictUnitPartition.two a ha0 ha1` (`{0, a, 1}`), there exist a symmetric
checkerboard copula `A` on `Q × Q` and a checkerboard copula `A₁` on `P × Q` such that
`A = Ψ(A₁)` and `A(u, u)` equals `(1 / a) u²` on `[0, a]` and `(1 / (1 - a))(u - a)² + a` on
`[a, 1]`. -/
theorem exists_checkerboard_psi_lower_right_eq {a : unitInterval} (ha0 : 0 < (a : ℝ))
    (ha1 : (a : ℝ) < 1) :
    ∃ (m : ℕ) (P : StrictUnitPartition m) (A A₁ : Copula),
      IsCheckerboardOn A (StrictUnitPartition.two a ha0 ha1)
        (StrictUnitPartition.two a ha0 ha1) ∧
        IsCheckerboardOn A₁ P (StrictUnitPartition.two a ha0 ha1) ∧ A = A₁.psi ∧
        (∀ u : unitInterval, (u : ℝ) ≤ a → A u u = 1 / (a : ℝ) * (u : ℝ) ^ 2) ∧
        (∀ u : unitInterval, (a : ℝ) ≤ u →
          A u u = 1 / (1 - (a : ℝ)) * ((u : ℝ) - a) ^ 2 + a) := by
  let Q : StrictUnitPartition 2 := StrictUnitPartition.two a ha0 ha1
  have hpts1 : Q.pts 1 = a := by simp [Q]
  have hlen0 : Q.pieceLen 0 = (a : ℝ) := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts 1 : ℝ) - Q.pts 0 = a
    rw [hpts1, Q.pts_zero_eq, Icc.coe_zero, sub_zero]
  have hlen1 : Q.pieceLen 1 = 1 - (a : ℝ) := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts (Fin.last 2) : ℝ) - Q.pts 1 = 1 - a
    rw [Q.pts_last_eq, hpts1, Icc.coe_one]
  have h1a_pos : 0 < 1 - (a : ℝ) := sub_pos.mpr ha1
  let diag : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / (a : ℝ) else 1 / (1 - (a : ℝ))
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal diag
  have hdiag_nn (i : Fin 2) : 0 ≤ diag i := by
    fin_cases i <;> dsimp only [diag] <;> split_ifs <;> positivity
  have hG_nn (i j : Fin 2) : 0 ≤ G i j := by
    fin_cases i <;> fin_cases j <;> simp only [G, Matrix.diagonal_apply, diag] <;>
      split_ifs <;> positivity
  have hG_row : G *ᵥ pieceVec Q = onesVec 2 := by
    ext i
    rw [show G = Matrix.diagonal diag from rfl, Matrix.mulVec_diagonal,
      pieceVec_apply, onesVec_apply]
    fin_cases i
    · change (1 / (a : ℝ)) * Q.pieceLen 0 = 1
      rw [hlen0]
      exact one_div_mul_cancel ha0.ne'
    · change (1 / (1 - (a : ℝ))) * Q.pieceLen 1 = 1
      rw [hlen1]
      exact one_div_mul_cancel h1a_pos.ne'
  have hG_col : Gᵀ *ᵥ pieceVec Q = onesVec 2 := by
    rw [show Gᵀ = G from Matrix.diagonal_transpose diag, hG_row]
  obtain ⟨A, hA, hGA⟩ := (isDensityMatrix_iff Q Q G).mpr ⟨hG_nn, hG_row, hG_col⟩
  have hG_cp : (densityMatrix A Q Q).IsCompletelyPositiveMatrix := by
    rw [hGA]
    exact Matrix.isCompletelyPositiveMatrix_diagonal hdiag_nn
  obtain ⟨m, P, A₁, hA₁, hA_psi⟩ :=
    exists_checkerboard_psi_of_isCompletelyPositiveMatrix hA hG_cp
  refine ⟨m, P, A, A₁, hA, hA₁, hA_psi, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hu_le1 : u ≤ Q.pts 1 := by rw [hpts1]; exact hu
    have hc0 : Q.pieceLen 0 * (Q.cellCov 0 u : ℝ) = (u : ℝ) := by
      have h0 : Q.pts (0 : Fin 2).castSucc ≤ u := by
        change Q.pts 0 ≤ u; rw [Q.pts_zero_eq]; exact unitInterval.nonneg'
      rw [Q.coe_cellCov_of_mem_Icc 0 h0 hu_le1, mul_div_cancel₀ _ (Q.pieceLen_ne_zero 0)]
      change (u : ℝ) - (Q.pts 0 : ℝ) = u
      rw [Q.pts_zero_eq, Icc.coe_zero, sub_zero]
    have hc1 : Q.pieceLen 1 * (Q.cellCov 1 u : ℝ) = 0 := by
      rw [Q.cellCov_of_le 1 hu_le1, Icc.coe_zero, mul_zero]
    rw [checkerboard_diag_eq_sum_density hA u, hGA]
    simp_rw [Fin.sum_univ_two]
    rw [hc0, hc1]
    simp [G, diag]
    ring
  · have hu_ge1 : Q.pts 1 ≤ u := by rw [hpts1]; exact hu
    have hc0 : Q.pieceLen 0 * (Q.cellCov 0 u : ℝ) = (a : ℝ) := by
      rw [Q.cellCov_of_ge 0 hu_ge1, Icc.coe_one, mul_one, hlen0]
    have hc1 : Q.pieceLen 1 * (Q.cellCov 1 u : ℝ) = (u : ℝ) - a := by
      have h2 : u ≤ Q.pts (1 : Fin 2).succ := by
        change u ≤ Q.pts (Fin.last 2); rw [Q.pts_last_eq]; exact unitInterval.le_one'
      rw [Q.coe_cellCov_of_mem_Icc 1 hu_ge1 h2, mul_div_cancel₀ _ (Q.pieceLen_ne_zero 1)]
      change (u : ℝ) - (Q.pts 1 : ℝ) = u - a
      rw [hpts1]
    rw [checkerboard_diag_eq_sum_density hA u, hGA]
    simp_rw [Fin.sum_univ_two]
    rw [hc0, hc1]
    simp [G, diag]
    field_simp [ha0.ne']
    ring

/-- **Proposition `\ref{prop:real_spodnja1}`**: for any `a ∈ (0, 1)` and `d ∈ (a², a]`, there
exist a checkerboard copula `A` on a symmetric mesh `Q × Q` and a checkerboard copula `A₁` on
`P × Q` such that `A = Ψ(A₁)` and `A(u, u)` attains `lowerDiagBound a d u` on `[a, 1]`. -/
theorem exists_checkerboard_psi_lower_right {a : unitInterval} (ha0 : 0 < (a : ℝ))
    (ha1 : (a : ℝ) < 1) {d : ℝ} (hd_gt : (a : ℝ) ^ 2 < d) (hd_le : d ≤ a) :
    ∃ (n : ℕ) (Q : StrictUnitPartition n) (m : ℕ) (P : StrictUnitPartition m) (A A₁ : Copula),
      IsCheckerboardOn A Q Q ∧ IsCheckerboardOn A₁ P Q ∧ A = A₁.psi ∧
        (∀ u : unitInterval, (u : ℝ) ≤ a → A u u = d / (a : ℝ) ^ 2 * (u : ℝ) ^ 2) ∧
        (∀ u : unitInterval, (a : ℝ) ≤ u → A u u = lowerDiagBound (a : ℝ) d u) := by
  rcases lt_or_eq_of_le hd_le with hd_lt | rfl
  · obtain ⟨Q, m, P, A, A₁, _, _, hA, hA₁, hA_psi, h0, h1, h2⟩ :=
      exists_checkerboard_psi_lower_right_of_lt ha0 hd_gt hd_lt
    refine ⟨3, Q, m, P, A, A₁, hA, hA₁, hA_psi, h0, fun u hu ↦ ?_⟩
    rcases le_or_gt (u : ℝ) (d / a) with hu_star | hu_star
    · rw [lowerDiagBound_of_mem_right hu hu_star]
      exact h1 u hu hu_star
    · rw [lowerDiagBound_of_ge_right ha0 hd_gt.le hu_star]
      exact h2 u hu_star.le
  · obtain ⟨m, P, A, A₁, hA, hA₁, hA_psi, h0, h1⟩ :=
      exists_checkerboard_psi_lower_right_eq ha0 ha1
    refine ⟨2, StrictUnitPartition.two a ha0 ha1, m, P, A, A₁, hA, hA₁, hA_psi,
      fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rw [h0 u hu]
      field_simp [ha0.ne']
    · have hu_star : (u : ℝ) ≤ (a : ℝ) / a := by
        rw [div_self ha0.ne']
        exact unitInterval.le_one u
      rw [lowerDiagBound_of_mem_right hu hu_star, h1 u hu]
      have h1a : 1 - (a : ℝ) ≠ 0 := sub_ne_zero.mpr ha1.ne'
      have hsub : (a : ℝ) - (a : ℝ) ^ 2 ≠ 0 := by
        rw [show (a : ℝ) - (a : ℝ) ^ 2 = (a : ℝ) * (1 - a) by ring]
        exact mul_ne_zero ha0.ne' h1a
      field_simp [h1a, hsub]

end RealizabilityRight

end Papers.arxiv_2610_13846
