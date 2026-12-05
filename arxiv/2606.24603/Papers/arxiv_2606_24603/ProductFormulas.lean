module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Erben, "Toeplitz Determinants and
   Admissible Correlation Intervals", arXiv:2606.24603, https://arxiv.org/abs/2606.24603.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24603.DegenerateCollapse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# SH Product Formulae and Canonical Correlation Witnesses

This module proves the initial values `D_1 = 1`, `r_{1,l} = -1`, `r_{1,u} = 1`, `Δ_1 = 2`,
`F_1 = 1 - r_1^2 = D_2`, derives the alternating determinant product identities
`D_{2m+1} = ∏_{k=1}^m F_{2k}` and `D_{2m} = ∏_{k=1}^m F_{2k-1}`, and recovers Equations (24) and
(25) of Schneider–Hartlap (2009) in both the non-degenerate regime and the general piecewise form
incorporating degenerate boundary collapse. It also certifies non-vacuity and sharpness on concrete
AR(1) and harmonic Toeplitz correlation families.

## Main declarations

* `Papers.arxiv_2606_24603.corrDet_one_eq_one`, `Papers.arxiv_2606_24603.corrMatrix_one_posDef`,
  `Papers.arxiv_2606_24603.admissibleCorrSet_one_eq_Icc`,
  `Papers.arxiv_2606_24603.lowerCorrBound_one`,
  `Papers.arxiv_2606_24603.upperCorrBound_one`, `Papers.arxiv_2606_24603.corrIntervalWidth_one`,
  `Papers.arxiv_2606_24603.corrMarginProd_one`,
  `Papers.arxiv_2606_24603.corrDet_two_eq_corrMarginProd_one`
* `Papers.arxiv_2606_24603.corrDet_two_mul_add_one_eq_mul_prod`,
  `Papers.arxiv_2606_24603.corrDet_two_mul_add_one_eq_prod`,
  `Papers.arxiv_2606_24603.corrDet_two_mul_eq_prod`
* `Papers.arxiv_2606_24603.corrIntervalWidth_two_mul_add_one`,
  `Papers.arxiv_2606_24603.corrIntervalWidth_two_mul_add_one_eq_piecewise`,
  `Papers.arxiv_2606_24603.corrIntervalWidth_two_mul`,
  `Papers.arxiv_2606_24603.corrIntervalWidth_two_mul_eq_piecewise`
* `Papers.arxiv_2606_24603.corrMatrix_ar1_posDef`,
  `Papers.arxiv_2606_24603.ar1_half_order_three_witness`,
  `Papers.arxiv_2606_24603.corrMatrix_cos_posSemidef`,
  `Papers.arxiv_2606_24603.harmonic_collapse_witness`

## Source correspondence

* Sections 1, 5, and 6 (`SH_research_note.tex`, `arXiv:2606.24603`):
  - Initial conditions `D_1 = 1`, `r_{1,l} = -1`, `r_{1,u} = 1`, `F_1 = D_2`:
    `Papers.arxiv_2606_24603.corrDet_one_eq_one`, `Papers.arxiv_2606_24603.lowerCorrBound_one`,
    `Papers.arxiv_2606_24603.upperCorrBound_one`, `Papers.arxiv_2606_24603.corrMarginProd_one`,
    `Papers.arxiv_2606_24603.corrDet_two_eq_corrMarginProd_one`
  - Product formulae for `D_{2m+1}` and `D_{2m}`:
    `Papers.arxiv_2606_24603.corrDet_two_mul_add_one_eq_mul_prod`,
    `Papers.arxiv_2606_24603.corrDet_two_mul_add_one_eq_prod`,
    `Papers.arxiv_2606_24603.corrDet_two_mul_eq_prod`
  - Equations (24) and (25) of SH (non-degenerate and degenerate-boundary piecewise forms):
    `Papers.arxiv_2606_24603.corrIntervalWidth_two_mul_add_one`,
    `Papers.arxiv_2606_24603.corrIntervalWidth_two_mul_add_one_eq_piecewise`,
    `Papers.arxiv_2606_24603.corrIntervalWidth_two_mul`,
    `Papers.arxiv_2606_24603.corrIntervalWidth_two_mul_eq_piecewise`
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2606_24603

/-! ### 1. Initial values for `n = 1` and `n = 2` -/

section BaseCases

/-- When `r 0 = 1`, `D_1 = 1`. -/
theorem corrDet_one_eq_one {r : ℕ → ℝ} (hr0 : r 0 = 1) : corrDet r 1 = 1 := by
  rw [corrDet_one, hr0]

/-- When `r 0 = 1`, `A_1` is the `1 × 1` identity matrix, hence positive definite. -/
theorem corrMatrix_one_posDef {r : ℕ → ℝ} (hr0 : r 0 = 1) : (corrMatrix r 1).PosDef := by
  have h1 : corrMatrix r 1 = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, corrMatrix_apply]
    simp [hr0]
  rw [h1]
  exact Matrix.PosDef.one

/-- When `r 0 = 1`, the first admissible set is `[-1, 1]`. -/
theorem admissibleCorrSet_one_eq_Icc {r : ℕ → ℝ} (hr0 : r 0 = 1) :
    admissibleCorrSet r 1 = Set.Icc (-1) 1 := by
  rw [admissibleCorrSet_eq_Icc_of_posDef le_rfl (corrMatrix_one_posDef hr0)]
  rw [corrDet_one_eq_one hr0, corrDet_zero, Nat.sub_self, offDiagDet_one, Function.update_self]
  norm_num

/-- When `r 0 = 1`, `r_{1,l} = -1`. -/
theorem lowerCorrBound_one {r : ℕ → ℝ} (hr0 : r 0 = 1) : lowerCorrBound r 1 = -1 := by
  rw [lowerCorrBound_def, admissibleCorrSet_one_eq_Icc hr0, csInf_Icc (by norm_num)]

/-- When `r 0 = 1`, `r_{1,u} = 1`. -/
theorem upperCorrBound_one {r : ℕ → ℝ} (hr0 : r 0 = 1) : upperCorrBound r 1 = 1 := by
  rw [upperCorrBound_def, admissibleCorrSet_one_eq_Icc hr0, csSup_Icc (by norm_num)]

/-- When `r 0 = 1`, `Δ_1 = 2`. -/
theorem corrIntervalWidth_one {r : ℕ → ℝ} (hr0 : r 0 = 1) : corrIntervalWidth r 1 = 2 := by
  rw [corrIntervalWidth_def, upperCorrBound_one hr0, lowerCorrBound_one hr0]
  norm_num

/-- When `r 0 = 1`, `F_1 = (1 - r_1)(1 + r_1) = 1 - r_1^2`. -/
theorem corrMarginProd_one {r : ℕ → ℝ} (hr0 : r 0 = 1) :
    corrMarginProd r 1 = 1 - r 1 ^ 2 := by
  rw [corrMarginProd_def, upperCorrBound_one hr0, lowerCorrBound_one hr0]
  ring

/-- When `r 0 = 1`, `D_2 = F_1`. -/
theorem corrDet_two_eq_corrMarginProd_one {r : ℕ → ℝ} (hr0 : r 0 = 1) :
    corrDet r 2 = corrMarginProd r 1 := by
  rw [corrDet_two, hr0, one_pow, corrMarginProd_one hr0]

end BaseCases

/-! ### 2. Alternating determinant products and Equations (24)–(25) of SH -/

section ProductFormulae

/-- **General odd-order determinant product.** For any `A_{2m+1}` positive semidefinite,
`D_{2m+1} = r_0 * ∏_{k=1}^m F_{2k}`. -/
theorem corrDet_two_mul_add_one_eq_mul_prod {r : ℕ → ℝ} (m : ℕ)
    (hPSD : (corrMatrix r (2 * m + 1)).PosSemidef) :
    corrDet r (2 * m + 1) = r 0 * ∏ k ∈ Finset.Icc 1 m, corrMarginProd r (2 * k) := by
  induction m with
  | zero =>
    simp [corrDet_one]
  | succ m ih =>
    have hPSD_prev : (corrMatrix r (2 * m + 1)).PosSemidef :=
      corrMatrix_posSemidef_of_le (by omega) hPSD
    have hstep := corrDet_succ_eq_mul_corrMarginProd (n := 2 * m + 2) (by omega)
      ((show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega) ▸ hPSD)
    have hsub : 2 * m + 2 - 1 = 2 * m + 1 := by omega
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, hstep, hsub, ih hPSD_prev,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), mul_assoc]
    rfl

/-- **Odd-order determinant product.** For `r 0 = 1` and `A_{2m+1}` positive semidefinite,
`D_{2m+1} = ∏_{k=1}^m F_{2k}`. -/
theorem corrDet_two_mul_add_one_eq_prod {r : ℕ → ℝ} (hr0 : r 0 = 1) (m : ℕ)
    (hPSD : (corrMatrix r (2 * m + 1)).PosSemidef) :
    corrDet r (2 * m + 1) = ∏ k ∈ Finset.Icc 1 m, corrMarginProd r (2 * k) := by
  rw [corrDet_two_mul_add_one_eq_mul_prod m hPSD, hr0, one_mul]

/-- **Even-order determinant product.** For `A_{2m}` positive semidefinite,
`D_{2m} = ∏_{k=1}^m F_{2k-1}`. -/
theorem corrDet_two_mul_eq_prod {r : ℕ → ℝ} (m : ℕ)
    (hPSD : (corrMatrix r (2 * m)).PosSemidef) :
    corrDet r (2 * m) = ∏ k ∈ Finset.Icc 1 m, corrMarginProd r (2 * k - 1) := by
  induction m with
  | zero =>
    simp [corrDet_zero]
  | succ m ih =>
    have hPSD_prev : (corrMatrix r (2 * m)).PosSemidef :=
      corrMatrix_posSemidef_of_le (by omega) hPSD
    have hstep := corrDet_succ_eq_mul_corrMarginProd (n := 2 * m + 1) (by omega)
      ((show 2 * (m + 1) = (2 * m + 1) + 1 by omega) ▸ hPSD)
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, hstep, hsub, ih hPSD_prev,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
    rfl

/-- **Equation (24) of SH (non-degenerate case).** Whenever `r 0 = 1`, `A_{2m+1}` is positive
semidefinite, and `A_{2m}` is positive definite,
`Δ_{2m+1} = 2 * (∏_{k=1}^m F_{2k}) * (∏_{k=1}^m F_{2k-1})⁻¹`. -/
theorem corrIntervalWidth_two_mul_add_one {r : ℕ → ℝ} (hr0 : r 0 = 1) (m : ℕ)
    (hPSD : (corrMatrix r (2 * m + 1)).PosSemidef)
    (hPD : (corrMatrix r (2 * m)).PosDef) :
    corrIntervalWidth r (2 * m + 1) =
      2 * (∏ k ∈ Finset.Icc 1 m, corrMarginProd r (2 * k)) *
        (∏ k ∈ Finset.Icc 1 m, corrMarginProd r (2 * k - 1))⁻¹ := by
  have hpos : 0 < corrDet r (2 * m) := corrDet_pos_of_posDef hPD
  have hw := corrIntervalWidth_eq_piecewise (n := 2 * m + 1) (by omega) hPSD
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hsub] at hw
  simp only [hpos, ↓reduceIte] at hw
  rw [corrDet_two_mul_add_one_eq_prod hr0 m hPSD,
    corrDet_two_mul_eq_prod m (corrMatrix_posSemidef_of_le (by omega) hPSD),
    div_eq_mul_inv] at hw
  exact hw

/-- **Equation (24) of SH (full piecewise degenerate-boundary form).** For `r 0 = 1` and
positive semidefinite `A_{2m+1}`, `Δ_{2m+1}` equals the SH product formula whenever the
denominator product `∏_{k=1}^m F_{2k-1}` is positive, and vanishes on the degenerate boundary. -/
theorem corrIntervalWidth_two_mul_add_one_eq_piecewise {r : ℕ → ℝ} (hr0 : r 0 = 1) (m : ℕ)
    (hPSD : (corrMatrix r (2 * m + 1)).PosSemidef) :
    corrIntervalWidth r (2 * m + 1) =
      if 0 < ∏ k ∈ Finset.Icc 1 m, corrMarginProd r (2 * k - 1) then
        2 * (∏ k ∈ Finset.Icc 1 m, corrMarginProd r (2 * k)) *
          (∏ k ∈ Finset.Icc 1 m, corrMarginProd r (2 * k - 1))⁻¹
      else 0 := by
  have hPSD_even : (corrMatrix r (2 * m)).PosSemidef := corrMatrix_posSemidef_of_le (by omega) hPSD
  have hw := corrIntervalWidth_eq_piecewise (n := 2 * m + 1) (by omega) hPSD
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hsub, corrDet_two_mul_add_one_eq_prod hr0 m hPSD,
    corrDet_two_mul_eq_prod m hPSD_even, div_eq_mul_inv] at hw
  exact hw

/-- **Equation (25) of SH (non-degenerate case).** Whenever `r 0 = 1`, `1 ≤ m`, `A_{2m}` is
positive semidefinite, and `A_{2m-1}` is positive definite,
`Δ_{2m} = 2 * (∏_{k=1}^m F_{2k-1}) * (∏_{k=1}^{m-1} F_{2k})⁻¹`. -/
theorem corrIntervalWidth_two_mul {r : ℕ → ℝ} (hr0 : r 0 = 1) {m : ℕ} (hm : 1 ≤ m)
    (hPSD : (corrMatrix r (2 * m)).PosSemidef)
    (hPD : (corrMatrix r (2 * m - 1)).PosDef) :
    corrIntervalWidth r (2 * m) =
      2 * (∏ k ∈ Finset.Icc 1 m, corrMarginProd r (2 * k - 1)) *
        (∏ k ∈ Finset.Icc 1 (m - 1), corrMarginProd r (2 * k))⁻¹ := by
  have hpos : 0 < corrDet r (2 * m - 1) := corrDet_pos_of_posDef hPD
  have hPSD_prev : (corrMatrix r (2 * m - 1)).PosSemidef :=
    corrMatrix_posSemidef_of_le (by omega) hPSD
  have hodd : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
  have hw := corrIntervalWidth_eq_piecewise (n := 2 * m) (by omega) hPSD
  simp only [hpos, ↓reduceIte] at hw
  rw [corrDet_two_mul_eq_prod m hPSD, hodd,
    corrDet_two_mul_add_one_eq_prod hr0 (m - 1) (hodd ▸ hPSD_prev),
    div_eq_mul_inv] at hw
  exact hw

/-- **Equation (25) of SH (full piecewise degenerate-boundary form).** For `r 0 = 1`, `1 ≤ m`,
and positive semidefinite `A_{2m}`, `Δ_{2m}` equals the SH product formula whenever the denominator
product `∏_{k=1}^{m-1} F_{2k}` is positive, and vanishes on the degenerate boundary. -/
theorem corrIntervalWidth_two_mul_eq_piecewise {r : ℕ → ℝ} (hr0 : r 0 = 1) {m : ℕ} (hm : 1 ≤ m)
    (hPSD : (corrMatrix r (2 * m)).PosSemidef) :
    corrIntervalWidth r (2 * m) =
      if 0 < ∏ k ∈ Finset.Icc 1 (m - 1), corrMarginProd r (2 * k) then
        2 * (∏ k ∈ Finset.Icc 1 m, corrMarginProd r (2 * k - 1)) *
          (∏ k ∈ Finset.Icc 1 (m - 1), corrMarginProd r (2 * k))⁻¹
      else 0 := by
  have hPSD_prev : (corrMatrix r (2 * m - 1)).PosSemidef :=
    corrMatrix_posSemidef_of_le (by omega) hPSD
  have hodd : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
  have hw := corrIntervalWidth_eq_piecewise (n := 2 * m) (by omega) hPSD
  rw [corrDet_two_mul_eq_prod m hPSD, hodd,
    corrDet_two_mul_add_one_eq_prod hr0 (m - 1) (hodd ▸ hPSD_prev), div_eq_mul_inv] at hw
  exact hw

end ProductFormulae

/-! ### 3. Concrete non-degenerate and degenerate correlation families -/

section Examples

private theorem ar1_quadratic_step {ρ : ℝ} (k : ℕ) (v : Fin (k + 2) → ℝ) :
    let w : Fin (k + 1) → ℝ := fun i ↦ v i.succ + if i = 0 then ρ * v 0 else 0
    star v ⬝ᵥ corrMatrix (fun n ↦ ρ ^ n) (k + 2) *ᵥ v =
      (1 - ρ ^ 2) * v 0 ^ 2 + star w ⬝ᵥ corrMatrix (fun n ↦ ρ ^ n) (k + 1) *ᵥ w := by
  intro w
  have hdiff :
      star w ⬝ᵥ corrMatrix (fun n ↦ ρ ^ n) (k + 1) *ᵥ w =
        star (v ∘ Fin.succ) ⬝ᵥ corrMatrix (fun n ↦ ρ ^ n) (k + 1) *ᵥ (v ∘ Fin.succ) +
          2 * (ρ * v 0) * ∑ j : Fin (k + 1), ρ ^ (j : ℕ) * v j.succ + (ρ * v 0) ^ 2 := by
    simp only [dotProduct, mulVec, star_trivial, Function.comp_apply, w]
    have hsplit :
        ∀ i : Fin (k + 1),
          (v i.succ + if i = 0 then ρ * v 0 else 0) *
              ∑ j : Fin (k + 1),
                corrMatrix (fun n ↦ ρ ^ n) (k + 1) i j *
                  (v j.succ + if j = 0 then ρ * v 0 else 0) =
            (v i.succ * ∑ j : Fin (k + 1), corrMatrix (fun n ↦ ρ ^ n) (k + 1) i j * v j.succ) +
              (if i = 0 then
                (ρ * v 0) * ∑ j : Fin (k + 1), corrMatrix (fun n ↦ ρ ^ n) (k + 1) 0 j * v j.succ
              else 0) +
              v i.succ * corrMatrix (fun n ↦ ρ ^ n) (k + 1) i 0 * (ρ * v 0) +
              (if i = 0 then (ρ * v 0) ^ 2 * corrMatrix (fun n ↦ ρ ^ n) (k + 1) 0 0 else 0) := by
      intro i
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      by_cases hi : i = 0 <;> simp [hi] <;> ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h0j :
        (∑ j : Fin (k + 1), corrMatrix (fun n ↦ ρ ^ n) (k + 1) 0 j * v j.succ) =
          ∑ j : Fin (k + 1), ρ ^ (j : ℕ) * v j.succ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [corrMatrix_apply_of_le _ (Fin.zero_le j), Fin.val_zero, Nat.sub_zero]
    have hi0 :
        (∑ i : Fin (k + 1), v i.succ * corrMatrix (fun n ↦ ρ ^ n) (k + 1) i 0 * (ρ * v 0)) =
          (ρ * v 0) * ∑ j : Fin (k + 1), ρ ^ (j : ℕ) * v j.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [corrMatrix_apply_of_ge _ (Fin.zero_le i), Fin.val_zero, Nat.sub_zero]
      ring
    have h00 : corrMatrix (fun n ↦ ρ ^ n) (k + 1) 0 0 = 1 := by
      rw [corrMatrix_apply_of_le _ le_rfl, Nat.sub_self, pow_zero]
    rw [h0j, hi0, h00]
    ring
  rw [hdiff]
  simp only [dotProduct, mulVec, star_trivial, Function.comp_apply]
  rw [Fin.sum_univ_succ]
  have h00_big :
      v 0 * (∑ j : Fin (k + 2), corrMatrix (fun n ↦ ρ ^ n) (k + 2) 0 j * v j) =
        v 0 ^ 2 + ρ * v 0 * ∑ j : Fin (k + 1), ρ ^ (j : ℕ) * v j.succ := by
    rw [Fin.sum_univ_succ, corrMatrix_apply_of_le _ le_rfl, Nat.sub_self, pow_zero, one_mul,
      mul_add]
    have hsum :
        v 0 * ∑ j : Fin (k + 1), corrMatrix (fun n ↦ ρ ^ n) (k + 2) 0 j.succ * v j.succ =
          ρ * v 0 * ∑ j : Fin (k + 1), ρ ^ (j : ℕ) * v j.succ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [corrMatrix_apply_of_le _ (Fin.zero_le j.succ), Fin.val_zero, Nat.sub_zero,
        Fin.val_succ, pow_succ]
      ring
    rw [hsum]
    ring
  have htail_big :
      ∑ i : Fin (k + 1), v i.succ *
          (∑ j : Fin (k + 2), corrMatrix (fun n ↦ ρ ^ n) (k + 2) i.succ j * v j) =
        (ρ * v 0 * ∑ j : Fin (k + 1), ρ ^ (j : ℕ) * v j.succ) +
          ∑ i : Fin (k + 1), v i.succ *
            ∑ j : Fin (k + 1), corrMatrix (fun n ↦ ρ ^ n) (k + 1) i j * v j.succ := by
    have hrow :
        ∀ i : Fin (k + 1),
          v i.succ * (∑ j : Fin (k + 2), corrMatrix (fun n ↦ ρ ^ n) (k + 2) i.succ j * v j) =
            ρ * v 0 * (ρ ^ (i : ℕ) * v i.succ) +
              v i.succ * ∑ j : Fin (k + 1), corrMatrix (fun n ↦ ρ ^ n) (k + 1) i j * v j.succ := by
      intro i
      rw [Fin.sum_univ_succ, corrMatrix_apply_of_ge _ (Fin.zero_le i.succ), Fin.val_zero,
        Nat.sub_zero, Fin.val_succ, pow_succ]
      have hsub :
          ∑ j : Fin (k + 1), corrMatrix (fun n ↦ ρ ^ n) (k + 2) i.succ j.succ * v j.succ =
            ∑ j : Fin (k + 1), corrMatrix (fun n ↦ ρ ^ n) (k + 1) i j * v j.succ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hm := congrFun₂ (corrMatrix_submatrix_succ (fun n ↦ ρ ^ n) (k + 1)) i j
        rw [← hm, submatrix_apply]
      rw [hsub]
      ring
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h00_big, htail_big]
  ring

/-- **AR(1) non-degenerate Toeplitz witness.** For every `|ρ| < 1` and every `N : ℕ`, the
correlation matrix `A_N` of the exponential correlation sequence `r n = ρ ^ n` is positive
definite. -/
theorem corrMatrix_ar1_posDef {ρ : ℝ} (hρ : |ρ| < 1) (N : ℕ) :
    (corrMatrix (fun n ↦ ρ ^ n) N).PosDef := by
  induction N with
  | zero =>
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (corrMatrix_isHermitian _ 0) fun v hv ↦ ?_
    exact absurd (Subsingleton.elim v 0) hv
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : corrMatrix (fun n ↦ ρ ^ n) 1 = 1 := by
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0, corrMatrix_apply]
        simp
      rw [h1]
      exact Matrix.PosDef.one
    | succ m =>
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (corrMatrix_isHermitian _ (m + 2)) fun v hv ↦ ?_
      rw [ar1_quadratic_step m v]
      have hρ2 : 0 < 1 - ρ ^ 2 := by
        have hsq : ρ ^ 2 < 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg ρ]
        linarith
      let w : Fin (m + 1) → ℝ := fun i ↦ v i.succ + if i = 0 then ρ * v 0 else 0
      by_cases hv0 : v 0 = 0
      · have hw_ne : w ≠ 0 := by
          intro hw0
          apply hv
          ext i
          refine Fin.cases hv0 (fun j ↦ ?_) i
          have hj := congrFun hw0 j
          simpa only [w, hv0, mul_zero, ite_self, add_zero, Pi.zero_apply] using hj
        have hpos := ih.dotProduct_mulVec_pos hw_ne
        have hv0_sq : (1 - ρ ^ 2) * v 0 ^ 2 = 0 := by simp [hv0]
        simpa only [hv0_sq, zero_add] using hpos
      · have hterm1 : 0 < (1 - ρ ^ 2) * v 0 ^ 2 := mul_pos hρ2 (sq_pos_of_ne_zero hv0)
        have hterm2 : 0 ≤ star w ⬝ᵥ corrMatrix (fun n ↦ ρ ^ n) (m + 1) *ᵥ w :=
          ih.posSemidef.dotProduct_mulVec_nonneg w
        linarith

/-- Non-degenerate explicit evaluation on `r n = (1 / 2 : ℝ) ^ n` at `n = 3` (`A_4.PosDef`),
demonstrating positive determinant `D_3` and SH Equation (24) at `m = 1`. -/
theorem ar1_half_order_three_witness :
    (corrMatrix (fun n ↦ (1 / 2 : ℝ) ^ n) 4).PosDef ∧
      0 < corrDet (fun n ↦ (1 / 2 : ℝ) ^ n) 3 ∧
      corrIntervalWidth (fun n ↦ (1 / 2 : ℝ) ^ n) 3 =
        2 * corrMarginProd (fun n ↦ (1 / 2 : ℝ) ^ n) 2 *
          (corrMarginProd (fun n ↦ (1 / 2 : ℝ) ^ n) 1)⁻¹ := by
  have h4 : (corrMatrix (fun n ↦ (1 / 2 : ℝ) ^ n) 4).PosDef :=
    corrMatrix_ar1_posDef (by norm_num) 4
  have h3_psd : (corrMatrix (fun n ↦ (1 / 2 : ℝ) ^ n) 3).PosSemidef :=
    (corrMatrix_posDef_of_le (by omega) h4).posSemidef
  have h2_pd : (corrMatrix (fun n ↦ (1 / 2 : ℝ) ^ n) 2).PosDef :=
    corrMatrix_posDef_of_le (by omega) h4
  have hw := corrIntervalWidth_two_mul_add_one (r := fun n ↦ (1 / 2 : ℝ) ^ n) (by norm_num) 1
    h3_psd h2_pd
  simp only [Finset.Icc_self, Finset.prod_singleton, show (2 * 1 - 1 : ℕ) = 1 by rfl,
    show (2 * 1 : ℕ) = 2 by rfl] at hw
  exact ⟨h4, corrDet_pos_of_posDef (corrMatrix_posDef_of_le (by omega) h4), hw⟩

/-- **Harmonic Toeplitz correlation witness.** For every frequency `θ : ℝ` and dimension `N : ℕ`,
the Toeplitz matrix of `r n = Real.cos (n * θ)` is a rank-two sum of Gram matrices and hence
positive semidefinite. -/
theorem corrMatrix_cos_posSemidef (θ : ℝ) (N : ℕ) :
    (corrMatrix (fun n ↦ Real.cos (n * θ)) N).PosSemidef := by
  let c : Fin N → ℝ := fun i ↦ Real.cos ((i : ℝ) * θ)
  let s : Fin N → ℝ := fun i ↦ Real.sin ((i : ℝ) * θ)
  have hmat : corrMatrix (fun n ↦ Real.cos (n * θ)) N =
      vecMulVec c (star c) + vecMulVec s (star s) := by
    ext i j
    simp only [Matrix.add_apply, vecMulVec_apply, star_trivial]
    have hcos :
        corrMatrix (fun n ↦ Real.cos (n * θ)) N i j =
          Real.cos ((i : ℝ) * θ - (j : ℝ) * θ) := by
      rcases le_total i j with hij | hji
      · rw [corrMatrix_apply_of_le _ hij, Nat.cast_sub (Fin.le_def.mp hij)]
        calc
          Real.cos (((j : ℝ) - (i : ℝ)) * θ)
            = Real.cos (-(((i : ℝ) - (j : ℝ)) * θ)) := by ring_nf
          _ = Real.cos (((i : ℝ) - (j : ℝ)) * θ) := Real.cos_neg _
          _ = Real.cos ((i : ℝ) * θ - (j : ℝ) * θ) := by rw [sub_mul]
      · rw [corrMatrix_apply_of_ge _ hji, Nat.cast_sub (Fin.le_def.mp hji), sub_mul]
    rw [hcos, Real.cos_sub]
  rw [hmat]
  exact (Matrix.posSemidef_vecMulVec_self_star c).add (Matrix.posSemidef_vecMulVec_self_star s)

/-- Non-constant rank-two harmonic witness `r n = Real.cos (n * (π / 2))`: `A_2` is positive
definite (`D_2 = 1`), singularity occurs first at `m = 3` (`D_3 = 0`), and all subsequent
intervals collapse (`Δ_3 = 0`, `Δ_4 = 0`, `F_2 = 0`). -/
theorem harmonic_collapse_witness :
    let r : ℕ → ℝ := fun n ↦ Real.cos (n * (Real.pi / 2))
    (corrMatrix r 4).PosSemidef ∧
      (corrMatrix r 2).PosDef ∧
      corrDet r 3 = 0 ∧
      corrIntervalWidth r 3 = 0 ∧
      corrIntervalWidth r 4 = 0 ∧
      corrMarginProd r 2 = 0 := by
  intro r
  have hr0 : r 0 = 1 := by simp [r]
  have hr1 : r 1 = 0 := by simp [r]
  have hr2 : r 2 = -1 := by
    simp only [r, Nat.cast_ofNat]
    have hpi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    rw [hpi, Real.cos_pi]
  have h4 : (corrMatrix r 4).PosSemidef := corrMatrix_cos_posSemidef (Real.pi / 2) 4
  have h2 : (corrMatrix r 2).PosDef := by
    have h1 : corrMatrix r 2 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [corrMatrix_apply, hr0, hr1]
    rw [h1]
    exact Matrix.PosDef.one
  let v : Fin 3 → ℝ := fun i ↦ if i = 1 then 0 else 1
  have hv0 : v 0 ≠ 0 := by simp [v]
  have hv : corrMatrix r 3 *ᵥ v = 0 := by
    ext i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_three, corrMatrix_apply, v, hr0, hr1, hr2]
  have h3_not_pd : ¬ (corrMatrix r 3).PosDef := fun hpd ↦ by
    have hv_zero : v = 0 := hpd.mulVec_injective (by rw [hv, mulVec_zero])
    exact hv0 (congrFun hv_zero 0)
  have h3_psd : (corrMatrix r 3).PosSemidef := corrMatrix_posSemidef_of_le (by omega) h4
  have hd3 : corrDet r 3 = 0 := by
    by_contra hne
    exact h3_not_pd (h3_psd.posDef_iff_det_ne_zero.mpr (by simpa [corrDet_def] using hne))
  have hw3 : corrIntervalWidth r 3 = 0 := corrIntervalWidth_eq_zero_of_not_posDef h3_psd h3_not_pd
  have hw4 : corrIntervalWidth r 4 = 0 :=
    corrIntervalWidth_eq_zero_of_det_pred_eq_zero (by omega) h4 hd3
  have hF2 : corrMarginProd r 2 = 0 := by
    have h1' : corrDet r 1 = 1 := corrDet_one_eq_one hr0
    have hstep := corrDet_succ_eq_mul_corrMarginProd (r := r) (n := 2) (by omega) h3_psd
    rw [hd3, show 2 - 1 = 1 by rfl, h1', one_mul] at hstep
    exact hstep.symm
  exact ⟨h4, h2, hd3, hw3, hw4, hF2⟩

end Examples

end Papers.arxiv_2606_24603
