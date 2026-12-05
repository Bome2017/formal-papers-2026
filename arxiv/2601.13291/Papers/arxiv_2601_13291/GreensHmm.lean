/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13291.GreensGmProps
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Green's Function $H_{m,M}$ for Problem `(tot1)`: Explicit Formulas and Analytical Properties

Formalizes Section 4.2 of Cabada–Cambeses-Franco (`arXiv:2601.13291v1`) under standard Lean
axioms:
* Explicit small-period formulas `\eqref{htpequeño}` and `\eqref{casosencillo}` for $T \in (0, 1]$
  and coupling-matrix determinant characterization.
* All eight analytical properties of $H_{m,M}$ in Proposition `\ref{carah}` (both the non-resonant
  invertible-matrix regime and the small-period $m = 0, M \neq 0, T \in (0, 1]$ regime).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval Matrix

namespace Papers.arxiv_2601_13291

/-! ### Section 1: Explicit formulas for `T ∈ (0, 1]` -/

/-- Indicator function of the cell `{r ∈ ℝ | piecewiseArgInt r = j}`. -/
def cellInd (j : ℤ) (r : ℝ) : ℝ :=
  if piecewiseArgInt r = j then 1 else 0

/-- Evaluation formula for `cellInd`. -/
@[simp]
theorem cellInd_apply (j : ℤ) (r : ℝ) :
    cellInd j r = if piecewiseArgInt r = j then 1 else 0 := by rw [cellInd]

/-- Integral of `greensGm T m t r` over the `j`-th piecewise-constant cell in `[-T, T]`. -/
def cellGmInt (T m : ℝ) (j : ℤ) (t : ℝ) : ℝ :=
  ∫ r in (-T)..T, greensGm T m t r * cellInd j r

/-- Unfolding formula for `cellGmInt`. -/
theorem cellGmInt_def (T m : ℝ) (j : ℤ) (t : ℝ) :
    cellGmInt T m j t = ∫ r in (-T)..T, greensGm T m t r * cellInd j r := by rw [cellGmInt]

/-- `cellGmInt` written with an `if`-`then`-`else` integrand. -/
theorem cellGmInt_eq_ite (T m : ℝ) (j : ℤ) (t : ℝ) :
    cellGmInt T m j t =
      ∫ r in (-T)..T, if piecewiseArgInt r = j then greensGm T m t r else 0 := by
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [cellInd_apply]; split_ifs <;> ring

private lemma zero_mem_jumpIndices {T : ℝ} (hT : 0 < T) : (0 : ℤ) ∈ jumpIndices T := by
  rw [mem_jumpIndices_iff]
  exact ⟨by linarith [Int.floor_nonneg.mpr hT.le], Int.floor_nonneg.mpr hT.le⟩

/-- Every jump index `j ∈ jumpIndices T` casts to a point of `symInterval T = [-T, T]`. -/
theorem jumpIndices_cast_mem_symInterval {T : ℝ} (hT : 0 < T) (j : jumpIndices T) :
    (j : ℝ) ∈ symInterval T := by
  have hj := mem_jumpIndices_iff.mp j.2
  have h1 : -(⌊T⌋ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
  have h2 : (j : ℝ) ≤ (⌊T⌋ : ℝ) := by exact_mod_cast hj.2
  have _ := hT
  exact mem_symInterval_iff.mpr ⟨by linarith [Int.floor_le T], by linarith [Int.floor_le T]⟩

private lemma intervalIntegral_piecewiseArgInt_eq_of_le_one {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (f : ℝ → ℝ) (j : ℤ) :
    (∫ r in (-T)..T, if piecewiseArgInt r = j then f r else 0) =
      if j = 0 then ∫ r in (-T)..T, f r else 0 := by
  have hae : ∀ᵐ r ∂volume, r ∈ Ι (-T) T →
      (if piecewiseArgInt r = j then f r else 0) = if j = 0 then f r else 0 := by
    have hne : ∀ᵐ r ∂volume, r ≠ T := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with r hrT hr
    rw [uIoc_of_le (by linarith)] at hr
    have hr_lt : r < T := lt_of_le_of_ne hr.2 hrT
    rw [piecewiseArgInt_abs_lt_one (abs_lt.mpr ⟨by linarith [hr.1], by linarith⟩)]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  rw [intervalIntegral.integral_congr_ae hae]
  split_ifs with hj
  · rfl
  · simp

private lemma cellGmInt_eq_of_le_one {T m : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (j : ℤ) (t : ℝ) :
    cellGmInt T m j t = if j = 0 then ∫ r in (-T)..T, greensGm T m t r else 0 := by
  rw [cellGmInt_eq_ite]
  exact intervalIntegral_piecewiseArgInt_eq_of_le_one hT hT1 _ j

private lemma greensMatrix_eq_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (l j : jumpIndices T) :
    greensMatrix T m M l j =
      (if l = j then 1 else 0) +
        if (j : ℤ) = 0 then M * ∫ r in (-T)..T, greensGm T m (l : ℝ) r else 0 := by
  rw [greensMatrix_def, ← cellGmInt_eq_ite, cellGmInt_eq_of_le_one hT hT1]
  split_ifs <;> ring

private lemma det_eq_diag_of_off_diag_zero {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A : Matrix ι ι ℝ) (j₀ : ι) (hcol : ∀ l j : ι, j ≠ j₀ → A l j = if l = j then 1 else 0) :
    A.det = A j₀ j₀ := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hprod : ∏ j ∈ Finset.univ.erase j₀, A j j = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rw [hcol j j (Finset.ne_of_mem_erase hj), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [hprod, mul_one]
  · intro σ _ hσ
    have hex : ∃ j : ι, j ≠ j₀ ∧ σ j ≠ j := by
      by_contra hall; push Not at hall; apply hσ; ext x
      by_cases hx : x = j₀
      · by_contra hne; exact hne (σ.injective (hall (σ x) (hx ▸ hne)))
      · exact hall x hx
    obtain ⟨j, hj0, hσj⟩ := hex
    have hzero : A (σ j) j = 0 := by
      rw [hcol (σ j) j hj0, ite_eq_right_iff.mpr (fun h ↦ absurd h hσj)]
    have hp : ∏ i : ι, A (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hzero
    rw [hp, smul_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Determinant of the coupling matrix `A` for `T ∈ (0, 1]`: `det A = 1 + M / m`. -/
theorem greensMatrix_det_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : IsNonResonantSimp T m) :
    (greensMatrix T m M).det = 1 + M / m := by
  let j₀ : jumpIndices T := ⟨0, zero_mem_jumpIndices hT⟩
  have hcol : ∀ l j : jumpIndices T, j ≠ j₀ →
      greensMatrix T m M l j = if l = j then 1 else 0 := by
    intro l j hj
    have hj0 : (j : ℤ) ≠ 0 := fun h ↦ hj (Subtype.ext h)
    rw [greensMatrix_eq_of_le_one hT hT1, ite_eq_right_iff.mpr (fun h ↦ absurd h hj0), add_zero]
  rw [det_eq_diag_of_off_diag_zero (greensMatrix T m M) j₀ hcol, greensMatrix_eq_of_le_one hT hT1]
  have h0_mem : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩
  simp only [j₀, ↓reduceIte, Int.cast_zero, integral_greensGm_eq_inv hT hm 0 h0_mem]
  ring

/-- For `T ∈ (0, 1]` and non-resonant `m`, `greensMatrix T m M` has invertible determinant iff
`m + M ≠ 0`. -/
theorem greensMatrix_isUnit_det_iff_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : IsNonResonantSimp T m) :
    IsUnit (greensMatrix T m M).det ↔ m + M ≠ 0 := by
  rw [greensMatrix_det_of_le_one hT hT1 hm, isUnit_iff_ne_zero]
  have hm_ne : m ≠ 0 := hm.ne_zero
  have heq : 1 + M / m = (m + M) / m := by field_simp [hm_ne]
  rw [heq]
  exact div_ne_zero_iff.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, hm_ne⟩⟩

private lemma greensMatrix_inv_row_zero_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hdet : IsUnit (greensMatrix T m M).det) (j : jumpIndices T) :
    (greensMatrix T m M)⁻¹ ⟨0, zero_mem_jumpIndices hT⟩ j =
      if (j : ℤ) = 0 then
        (greensMatrix T m M ⟨0, zero_mem_jumpIndices hT⟩ ⟨0, zero_mem_jumpIndices hT⟩)⁻¹
      else 0 := by
  let j₀ : jumpIndices T := ⟨0, zero_mem_jumpIndices hT⟩
  let A := greensMatrix T m M
  have hmul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hcol : ∀ l k : jumpIndices T, k ≠ j₀ → A l k = if l = k then 1 else 0 := by
    intro l k hk
    have hk0 : (k : ℤ) ≠ 0 := fun h ↦ hk (Subtype.ext h)
    dsimp only [A]
    rw [greensMatrix_eq_of_le_one hT hT1, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), add_zero]
  have hrow_ne : ∀ k : jumpIndices T, k ≠ j₀ → A⁻¹ j₀ k = 0 := by
    intro k hk
    have hentry := congr_fun (congr_fun hmul j₀) k
    rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hk.symm)]
      at hentry
    have hsum : ∑ l : jumpIndices T, A⁻¹ j₀ l * A l k = A⁻¹ j₀ k := by
      rw [Finset.sum_eq_single k]
      · simp [hcol k k hk]
      · intro l _ hlk; simp [hcol l k hk, hlk]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    linarith
  by_cases hj : j = j₀
  · subst hj
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (rfl : (j₀ : ℤ) = 0) h)]
    have hentry := congr_fun (congr_fun hmul j₀) j₀
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hentry
    have hsum : ∑ l : jumpIndices T, A⁻¹ j₀ l * A l j₀ = A⁻¹ j₀ j₀ * A j₀ j₀ := by
      rw [Finset.sum_eq_single j₀]
      · intro l _ hlj; rw [hrow_ne l hlj, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hsum] at hentry
    exact (inv_eq_of_mul_eq_one_left hentry).symm
  · have hj0 : (j : ℤ) ≠ 0 := fun h ↦ hj (Subtype.ext h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]
    exact hrow_ne j hj

/-- Explicit small-period representation `\eqref{htpequeño}` (`L626`) of `greensHmmExplicit`
for `T ∈ (0, 1]`. -/
theorem greensHmmExplicit_eq_htpequeno_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : IsNonResonantSimp T m) (hmM : m + M ≠ 0) (t s : ℝ) :
    greensHmmExplicit T m M t s =
      greensGm T m t s -
        M * ((∫ r in (-T)..T, greensGm T m t r) /
          (1 + M * ∫ r in (-T)..T, greensGm T m 0 r)) * greensGm T m 0 s := by
  have hdet : IsUnit (greensMatrix T m M).det :=
    (greensMatrix_isUnit_det_iff_of_le_one hT hT1 hm).mpr hmM
  let j₀ : jumpIndices T := ⟨0, zero_mem_jumpIndices hT⟩
  rw [greensHmmExplicit_def]
  have hinner : ∀ j : jumpIndices T,
      (∑ i : jumpIndices T, greensGm T m (j : ℝ) s * (greensMatrix T m M)⁻¹ i j *
        ∫ r in (-T)..T, if piecewiseArgInt r = (i : ℤ) then greensGm T m t r else 0) =
      greensGm T m (j : ℝ) s * (greensMatrix T m M)⁻¹ j₀ j *
        ∫ r in (-T)..T, greensGm T m t r := by
    intro j
    rw [Finset.sum_eq_single j₀]
    · rw [← cellGmInt_eq_ite, cellGmInt_eq_of_le_one hT hT1]; simp [j₀]
    · intro i _ hi
      have hi0 : (i : ℤ) ≠ 0 := fun h ↦ hi (Subtype.ext h)
      rw [← cellGmInt_eq_ite, cellGmInt_eq_of_le_one hT hT1,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi0), mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  simp_rw [hinner]
  rw [Finset.sum_eq_single j₀]
  · rw [greensMatrix_inv_row_zero_of_le_one hT hT1 hdet j₀]
    have hdiag : greensMatrix T m M j₀ j₀ = 1 + M * ∫ r in (-T)..T, greensGm T m 0 r := by
      rw [greensMatrix_eq_of_le_one hT hT1]; simp [j₀]
    simp only [j₀, Int.cast_zero, ↓reduceIte, hdiag, div_eq_mul_inv]; ring
  · intro j _ hj
    have hj0 : (j : ℤ) ≠ 0 := fun h ↦ hj (Subtype.ext h)
    rw [greensMatrix_inv_row_zero_of_le_one hT hT1 hdet j,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]; ring
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Simplified small-period formula `\eqref{casosencillo}` (`L631`) for `H_{m,M}(t, s)` when
`T ∈ (0, 1]`, `m` is non-resonant, and `m + M ≠ 0`. -/
theorem greensHmm_eq_casosencillo_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : IsNonResonantSimp T m) (hmM : m + M ≠ 0) {t : ℝ} (ht : t ∈ symInterval T) (s : ℝ) :
    greensHmm T m M t s = greensGm T m t s - (M / (m + M)) * greensGm T m 0 s := by
  have hdet : IsUnit (greensMatrix T m M).det :=
    (greensMatrix_isUnit_det_iff_of_le_one hT hT1 hm).mpr hmM
  rw [greensHmm_of_nonResonant hm hdet,
    greensHmmExplicit_eq_htpequeno_of_le_one hT hT1 hm hmM t s]
  have h0_mem : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩
  rw [integral_greensGm_eq_inv hT hm t ht, integral_greensGm_eq_inv hT hm 0 h0_mem]
  have hm_ne : m ≠ 0 := hm.ne_zero
  congr 1; field_simp [hm_ne, hmM]

/-! ### Section 2: Analytical properties of `H_{m,M}` (Proposition `\ref{carah}`, L648–679) -/

private lemma measurable_cellInd (j : ℤ) : Measurable (cellInd j) :=
  Measurable.ite (measurable_piecewiseArgInt (measurableSet_singleton j))
    measurable_const measurable_const

/-- Each cell indicator `cellInd j` is integrable on `symInterval T = [-T, T]`. -/
theorem integrableOn_cellInd (T : ℝ) (j : ℤ) : IntegrableOn (cellInd j) (symInterval T) := by
  rw [symInterval_def]
  refine IntegrableOn.of_bound measure_Icc_lt_top (measurable_cellInd j).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r _
  rw [cellInd_apply]; split_ifs <;> norm_num

private def gmDerivTLocal (T m t s : ℝ) : ℝ :=
  if t < s then
    greensGmSmoothDerivT T m t s -
      (Real.cos (Real.sqrt |m| * (t - s)) + Real.cosh (Real.sqrt |m| * (t - s))) / 2
  else greensGmSmoothDerivT T m t s

private lemma gmDerivTLocal_eq_deriv {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {t s : ℝ} (hts : t ≠ s) :
    gmDerivTLocal T m t s = deriv (fun x ↦ greensGm T m x s) t := by
  rcases lt_or_gt_of_ne hts with hlt | hgt
  · rw [gmDerivTLocal, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      greensGm_deriv_t_eq_smooth_sub_of_lt hT hm hlt]
  · rw [gmDerivTLocal, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
      greensGm_deriv_t_eq_smooth_of_gt hT hm hgt]

private lemma gmDerivTLocal_measurable (T m : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ gmDerivTLocal T m p.1 p.2) := by
  have h1 := (continuous_greensGmSmoothDerivT T m).measurable
  have h2 : Continuous (fun p : ℝ × ℝ ↦
      (Real.cos (Real.sqrt |m| * (p.1 - p.2)) +
        Real.cosh (Real.sqrt |m| * (p.1 - p.2))) / 2) := by fun_prop
  exact Measurable.ite (isOpen_lt continuous_fst continuous_snd).measurableSet
    (h1.sub h2.measurable) h1

private lemma gmDerivTLocal_exists_bound (T m a b c d : ℝ) :
    ∃ C : ℝ, ∀ r ∈ Icc a b, ∀ s ∈ Icc c d, ‖gmDerivTLocal T m r s‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((continuous_greensGmSmoothDerivT T m).continuousOn (s := Icc a b ×ˢ Icc c d))
  have hc2 : Continuous (fun p : ℝ × ℝ ↦
      (Real.cos (Real.sqrt |m| * (p.1 - p.2)) +
        Real.cosh (Real.sqrt |m| * (p.1 - p.2))) / 2) := by fun_prop
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hc2.continuousOn (s := Icc a b ×ˢ Icc c d))
  refine ⟨max C₁ 0 + max C₂ 0, fun r hr s hs ↦ ?_⟩
  have h1 : ‖greensGmSmoothDerivT T m r s‖ ≤ max C₁ 0 :=
    (hC₁ (r, s) ⟨hr, hs⟩).trans (le_max_left C₁ (0 : ℝ))
  have h2 : ‖(Real.cos (Real.sqrt |m| * (r - s)) +
      Real.cosh (Real.sqrt |m| * (r - s))) / 2‖ ≤ max C₂ 0 :=
    (hC₂ (r, s) ⟨hr, hs⟩).trans (le_max_left C₂ (0 : ℝ))
  dsimp only [gmDerivTLocal]
  split_ifs
  · exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  · exact h1.trans (le_add_of_nonneg_right (le_max_right C₂ (0 : ℝ)))

private lemma continuous_integral_gmDerivTLocal_mul {T m : ℝ} (hT : 0 < T)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) :
    Continuous (fun t ↦ ∫ r in (-T)..T, gmDerivTLocal T m t r * σ r) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨C, hC⟩ := gmDerivTLocal_exists_bound T m (t₀ - 1) (t₀ + 1) (-T) T
  have hσ_int : IntervalIntegrable σ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]; exact hσ
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun r ↦ max C 0 * ‖σ r‖) ?_ ?_ (hσ_int.norm.const_mul _) ?_
  · refine Eventually.of_forall fun t ↦ ?_
    have hmeas : Measurable (fun r ↦ gmDerivTLocal T m t r) :=
      (gmDerivTLocal_measurable T m).comp (measurable_const.prodMk measurable_id)
    rw [uIoc_of_le (by linarith)]
    exact hmeas.aestronglyMeasurable.mul hσ_int.1.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)]
      with t ht
    refine Eventually.of_forall fun r hr ↦ ?_
    rw [uIoc_of_le (by linarith)] at hr
    have hbd : ‖gmDerivTLocal T m t r‖ ≤ max C 0 :=
      (hC t ⟨ht.1.le, ht.2.le⟩ r ⟨hr.1.le, hr.2⟩).trans (le_max_left C (0 : ℝ))
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
  · have hne : ∀ᵐ r ∂volume, r ≠ t₀ := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with r hrt _
    have hc : ContinuousAt (fun t ↦ gmDerivTLocal T m t r) t₀ := by
      rcases lt_or_gt_of_ne hrt with hlt | hgt
      · refine ((continuous_greensGmSmoothDerivT T m).comp
          (continuous_id.prodMk (continuous_const (y := r)))).continuousAt.congr ?_
        filter_upwards [Ioi_mem_nhds hlt] with t ht
        dsimp only [gmDerivTLocal]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mem_Ioi.mp ht).le)).symm
      · have hc2 : Continuous (fun t : ℝ ↦ greensGmSmoothDerivT T m t r -
            (Real.cos (Real.sqrt |m| * (t - r)) + Real.cosh (Real.sqrt |m| * (t - r))) / 2) :=
          ((continuous_greensGmSmoothDerivT T m).comp
            (continuous_id.prodMk (continuous_const (y := r)))).sub (by fun_prop)
        refine hc2.continuousAt.congr ?_
        filter_upwards [Iio_mem_nhds hgt] with t ht
        dsimp only [gmDerivTLocal]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iio.mp ht) h).symm
    exact hc.mul continuousAt_const

private lemma intervalIntegral_gmDerivTLocal {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (a b s : ℝ) :
    ∫ r in a..b, gmDerivTLocal T m r s = greensGm T m b s - greensGm T m a s := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (le_of_not_ge hab), neg_sub]
  let G : ℝ → ℝ := fun r ↦ greensGm T m r s
  have hG_cont : Continuous G :=
    (greensGm_continuous T m).comp (continuous_id.prodMk continuous_const)
  have hG_deriv : ∀ r : ℝ, r ≠ s → HasDerivAt G (gmDerivTLocal T m r s) r := by
    intro r hrs; rw [gmDerivTLocal_eq_deriv hT hm hrs]; exact greensGm_hasDerivAt_t hT hm hrs
  have hint_sub : ∀ x y : ℝ, x ≤ y →
      IntervalIntegrable (fun r ↦ gmDerivTLocal T m r s) volume x y :=
    fun x y hxy ↦ by
      obtain ⟨C, hC⟩ := gmDerivTLocal_exists_bound T m x y s s
      have hmeas : Measurable (fun r ↦ gmDerivTLocal T m r s) :=
        (gmDerivTLocal_measurable T m).comp (measurable_id.prodMk measurable_const)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
      refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable C ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hC r (Ioc_subset_Icc_self hr) s ⟨le_rfl, le_rfl⟩
  by_cases hs : s ∈ Ioo a b
  · have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hG_cont.continuousOn
      (fun r hr ↦ hG_deriv r hr.2.ne) (hint_sub a s hs.1.le)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2.le hG_cont.continuousOn
      (fun r hr ↦ hG_deriv r hr.1.ne') (hint_sub s b hs.2.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sub a s hs.1.le)
      (hint_sub s b hs.2.le), h1, h2]; ring
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hG_cont.continuousOn
      (fun r hr ↦ hG_deriv r (fun h ↦ hs (h ▸ hr))) (hint_sub a b hab)

private lemma integral_greensGm_mul_sub_local {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) (a b : ℝ) :
    (∫ s in (-T)..T, greensGm T m b s * σ s) - (∫ s in (-T)..T, greensGm T m a s * σ s) =
      ∫ r in a..b, ∫ s in (-T)..T, gmDerivTLocal T m r s * σ s := by
  have hσ_int : IntervalIntegrable σ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]; exact hσ
  have hint_fn : ∀ x : ℝ, IntervalIntegrable (fun s ↦ greensGm T m x s * σ s) volume (-T) T :=
    fun x ↦ hσ_int.continuousOn_mul
      ((greensGm_continuous T m).comp (continuous_const.prodMk continuous_id)).continuousOn
  rw [← intervalIntegral.integral_sub (hint_fn b) (hint_fn a)]
  have hsub : ∀ s : ℝ, greensGm T m b s * σ s - greensGm T m a s * σ s =
      ∫ r in a..b, gmDerivTLocal T m r s * σ s := fun s ↦ by
    rw [← sub_mul, ← intervalIntegral_gmDerivTLocal hT hm a b s,
      ← intervalIntegral.integral_mul_const]
  simp_rw [hsub]
  obtain ⟨C, hC⟩ := gmDerivTLocal_exists_bound T m (min a b) (max a b) (-T) T
  have hprod : IntegrableOn (Function.uncurry (fun r s ↦ gmDerivTLocal T m r s * σ s))
      (uIoc a b ×ˢ uIoc (-T) T) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hσ_uIoc : IntegrableOn σ (uIoc (-T) T) := by
      rw [uIoc_of_le (by linarith)]
      exact hσ.mono_set (by rw [symInterval_def]; exact Ioc_subset_Icc_self)
    have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hm_prod : AEStronglyMeasurable
        (Function.uncurry (fun r s ↦ gmDerivTLocal T m r s * σ s))
        ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc (-T) T))) :=
      (gmDerivTLocal_measurable T m).aestronglyMeasurable.mul
        hσ_uIoc.aestronglyMeasurable.comp_snd
    refine ((hσ_uIoc.norm.const_mul (max C 0)).comp_snd _).mono' hm_prod ?_
    have hmem_prod : ∀ᵐ p ∂((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc (-T) T))),
        p ∈ uIoc a b ×ˢ uIoc (-T) T := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)
    filter_upwards [hmem_prod] with p hp
    have hr : p.1 ∈ Icc (min a b) (max a b) := Ioc_subset_Icc_self hp.1
    have hs : p.2 ∈ Icc (-T) T := by
      have hp2 := hp.2; rw [uIoc_of_le (by linarith)] at hp2; exact Ioc_subset_Icc_self hp2
    rw [Function.uncurry, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC p.1 hr p.2 hs).trans (le_max_left C 0)) (norm_nonneg _)
  exact (intervalIntegral_intervalIntegral_swap hprod).symm

private lemma integral_greensGm_mul_hasDerivAt_all {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ r in (-T)..T, greensGm T m x r * σ r)
      (∫ r in (-T)..T, gmDerivTLocal T m t r * σ r) t := by
  let v : ℝ → ℝ := fun x ↦ ∫ r in (-T)..T, greensGm T m x r * σ r
  let w : ℝ → ℝ := fun r ↦ ∫ s in (-T)..T, gmDerivTLocal T m r s * σ s
  have hw_cont : Continuous w := continuous_integral_gmDerivTLocal_mul hT hσ
  have hfun : v = fun x ↦ v 0 + ∫ r in (0 : ℝ)..x, w r := by
    ext x; have hsub := integral_greensGm_mul_sub_local hT hm hσ 0 x
    dsimp only [v, w] at hsub ⊢; linarith
  have hd : HasDerivAt (fun x ↦ v 0 + ∫ r in (0 : ℝ)..x, w r) (w t) t :=
    (hw_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (v 0)
  rwa [← hfun] at hd

/-- For every `σ ∈ L¹([-T, T])`, the Green's integral `t ↦ ∫_{-T}^T G_m(t, r) σ(r) dr` is
differentiable everywhere on `ℝ`. -/
theorem differentiableAt_integral_greensGm_mul {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) (t : ℝ) :
    DifferentiableAt ℝ (fun x ↦ ∫ r in (-T)..T, greensGm T m x r * σ r) t :=
  (integral_greensGm_mul_hasDerivAt_all hT hm hσ t).differentiableAt

private lemma cellGmInt_hasDerivAt {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (j : ℤ) (t : ℝ) :
    HasDerivAt (cellGmInt T m j) (∫ r in (-T)..T, gmDerivTLocal T m t r * cellInd j r) t :=
  integral_greensGm_mul_hasDerivAt_all hT hm (integrableOn_cellInd T j) t

/-- Each cell Green's integral `cellGmInt T m j` is differentiable everywhere on `ℝ`. -/
theorem differentiableAt_cellGmInt {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (j : ℤ) (t : ℝ) :
    DifferentiableAt ℝ (cellGmInt T m j) t :=
  (cellGmInt_hasDerivAt hT hm j t).differentiableAt

private lemma cellGmInt_continuous {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) (j : ℤ) :
    Continuous (cellGmInt T m j) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (cellGmInt_hasDerivAt hT hm j t).differentiableAt.continuousAt

private lemma cellGmInt_continuous_deriv {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (j : ℤ) :
    Continuous (deriv (cellGmInt T m j)) := by
  have hderiv_eq : deriv (cellGmInt T m j) =
      fun t ↦ ∫ r in (-T)..T, gmDerivTLocal T m t r * cellInd j r :=
    funext fun t ↦ (cellGmInt_hasDerivAt hT hm j t).deriv
  rw [hderiv_eq]
  exact continuous_integral_gmDerivTLocal_mul hT (integrableOn_cellInd T j)

private lemma cellInd_continuousAt_of_not_jump_ne_zero {T t : ℝ} (ht : t ∈ Ioo (-T) T)
    (hnot : t ∉ jumpPoints T \ {0}) (j : ℤ) :
    ContinuousAt (cellInd j) t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · refine (continuousAt_const (y := if (0 : ℤ) = j then (1 : ℝ) else 0)).congr ?_
    filter_upwards [Ioo_mem_nhds (by linarith : (-1 : ℝ) < 0) (by linarith : (0 : ℝ) < 1)] with r hr
    rw [cellInd_apply, piecewiseArgInt_abs_lt_one (abs_lt.mpr hr)]
  · have ht_not_int : t ∉ Set.range (Int.cast : ℤ → ℝ) := by
      rintro ⟨k, rfl⟩
      have hk_mem : (k : ℝ) ∈ jumpPoints T := by
        rw [jumpPoints_def]; refine ⟨k, ?_, rfl⟩; rw [Finset.mem_coe, mem_jumpIndices_iff]
        exact ⟨by have : -k ≤ ⌊T⌋ := Int.le_floor.mpr (by push_cast; linarith [ht.1]); omega,
          Int.le_floor.mpr ht.2.le⟩
      exact hnot ⟨hk_mem, ht0⟩
    have hlt : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) fun h ↦ ht_not_int ⟨⌊t⌋, h⟩
    have hgt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    refine (continuousAt_const (y := cellInd j t)).congr ?_
    filter_upwards [Ioo_mem_nhds hlt hgt] with r hr
    have hpi : piecewiseArgInt r = piecewiseArgInt t := by
      rcases lt_trichotomy t 0 with h0 | rfl | h0
      · have ht_le : (⌊t⌋ : ℝ) + 1 ≤ 0 := by
          have : ⌊t⌋ < 0 := Int.floor_lt.mpr (by simpa using h0)
          have : ⌊t⌋ + 1 ≤ 0 := by omega
          exact_mod_cast this
        rw [piecewiseArgInt_of_nonpos (hr.2.le.trans ht_le), piecewiseArgInt_of_nonpos h0.le]
        have hfl_r : ⌊-r⌋ = -(⌊t⌋ + 1) := by
          refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith [hr.1, hr.2]
        have hfl_t : ⌊-t⌋ = -(⌊t⌋ + 1) := by
          refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith [hlt, hgt]
        rw [hfl_r, hfl_t]
      · exact False.elim (ht0 rfl)
      · have ht_ge : (0 : ℝ) ≤ (⌊t⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr h0.le
        rw [piecewiseArgInt_of_nonneg (ht_ge.trans hr.1.le), piecewiseArgInt_of_nonneg h0.le,
          Int.floor_eq_iff.mpr ⟨hr.1.le, hr.2⟩]
    rw [cellInd_apply, cellInd_apply, hpi]

private lemma cellGmInt_hasDerivAt_deriv {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {t : ℝ} (ht : t ∈ Ioo (-T) T) (hnot : t ∉ jumpPoints T \ {0}) (j : ℤ) :
    HasDerivAt (deriv (cellGmInt T m j)) (cellInd j t - m * cellGmInt T m j (-t)) t := by
  have hsol : IsLinearSolW21 T m 0 (cellInd j) (cellGmInt T m j) :=
    isLinearSolW21_integral_greensGm hT hm (integrableOn_cellInd T j)
  rw [isLinearSolW21_iff, isW21On_iff] at hsol
  let ψ : ℝ → ℝ := fun r ↦ cellInd j r - m * cellGmInt T m j (-r)
  have hψ_meas : Measurable ψ :=
    (measurable_cellInd j).sub
      (measurable_const.mul ((cellGmInt_continuous hT hm j).measurable.comp measurable_neg))
  have hψ_int : IntervalIntegrable ψ volume (-T) T := by
    have h1 : IntervalIntegrable (cellInd j) volume (-T) T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
      exact integrableOn_cellInd T j
    exact h1.sub ((continuous_const.mul ((cellGmInt_continuous hT hm j).comp
      continuous_neg)).intervalIntegrable (-T) T)
  have hderiv_eq : ∀ x ∈ symInterval T,
      deriv (cellGmInt T m j) x = deriv (cellGmInt T m j) (-T) + ∫ r in (-T)..x, ψ r := by
    intro x hx; rw [mem_symInterval_iff] at hx
    have hac := hsol.1.2.mono (by
      rw [uIcc_of_le hx.1, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right hx.2)
    have hint := hac.integral_deriv_eq_sub
    have hae : ∀ᵐ r ∂volume, r ∈ Ι (-T) x → deriv (deriv (cellGmInt T m j)) r = ψ r := by
      have hae' := (ae_restrict_iff' (by rw [symInterval_def]; exact measurableSet_Icc)).mp hsol.2.1
      filter_upwards [hae'] with r hr hmem
      rw [uIoc_of_le hx.1] at hmem
      simpa [ψ] using (hr (mem_symInterval_iff.mpr ⟨hmem.1.le, hmem.2.trans hx.2⟩)).deriv
    rw [intervalIntegral.integral_congr_ae hae] at hint; linarith
  have hψ_cont : ContinuousAt ψ t :=
    (cellInd_continuousAt_of_not_jump_ne_zero ht hnot j).sub
      (continuousAt_const.mul ((cellGmInt_continuous hT hm j).continuousAt.comp continuousAt_neg))
  have hint_deriv : HasDerivAt (fun x ↦ deriv (cellGmInt T m j) (-T) + ∫ r in (-T)..x, ψ r)
      (ψ t) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_of_tendsto_ae_right
      (hψ_int.mono_set (by
        rw [uIcc_of_le ht.1.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right ht.2.le))
      hψ_meas.aestronglyMeasurable.stronglyMeasurableAtFilter
      (hψ_cont.tendsto.mono_left inf_le_left)
    exact h1.const_add (deriv (cellGmInt T m j) (-T))
  refine hint_deriv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact hderiv_eq x (mem_symInterval_iff.mpr ⟨hx.1.le, hx.2.le⟩)

private lemma cellGmInt_neg (T m : ℝ) (j : ℤ) (t : ℝ) :
    cellGmInt T m j (-t) = cellGmInt T m (-j) t := by
  rw [cellGmInt_def, cellGmInt_def]
  have hc := intervalIntegral.integral_comp_neg (a := -T) (b := T)
    (fun r ↦ greensGm T m (-t) r * cellInd j r)
  rw [neg_neg] at hc; rw [← hc]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [greensGm_neg_neg, cellInd_apply, cellInd_apply, piecewiseArgInt_neg]
  by_cases h : piecewiseArgInt r = -j
  · simp [h]
  · have h' : -piecewiseArgInt r ≠ j := by omega
    simp [h, h']

private lemma cellGmInt_eq_zero_of_abs_eq_T {T m : ℝ} (hT : 0 < T) {j : ℤ}
    (hj : (j : ℝ) = T ∨ (j : ℝ) = -T) (t : ℝ) :
    cellGmInt T m j t = 0 := by
  rw [cellGmInt_eq_ite]
  have hae : ∀ᵐ r ∂volume, r ∈ Ι (-T) T →
      (if piecewiseArgInt r = j then greensGm T m t r else 0) = 0 := by
    have hne : ∀ᵐ r ∂volume, r ≠ T := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with r hrT hr
    rw [uIoc_of_le (by linarith)] at hr
    have hr_lt : r < T := lt_of_le_of_ne hr.2 hrT
    have hnot : piecewiseArgInt r ≠ j := by
      intro heq
      have hcast : (piecewiseArgInt r : ℝ) = (j : ℝ) := by exact_mod_cast heq
      rcases le_total 0 r with h0 | h0
      · rw [piecewiseArgInt_of_nonneg h0] at hcast
        have hfl0 : (0 : ℝ) ≤ (⌊r⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr h0
        have hflr : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
        rcases hj with hT_eq | hnegT_eq <;> linarith
      · rw [piecewiseArgInt_of_nonpos h0, Int.cast_neg] at hcast
        have hfl0 : (0 : ℝ) ≤ (⌊-r⌋ : ℝ) := by
          exact_mod_cast Int.floor_nonneg.mpr (neg_nonneg.mpr h0)
        have hflr : (⌊-r⌋ : ℝ) ≤ -r := Int.floor_le (-r)
        rcases hj with hT_eq | hnegT_eq <;> linarith [hr.1]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]

private lemma greensMatrix_inv_col_eq_single_of_cell_zero {T m M : ℝ}
    (hdet : IsUnit (greensMatrix T m M).det) {j : jumpIndices T}
    (hzero : ∀ t : ℝ, cellGmInt T m (j : ℤ) t = 0) (i : jumpIndices T) :
    (greensMatrix T m M)⁻¹ i j = if i = j then 1 else 0 := by
  let A := greensMatrix T m M
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hcol : ∀ l : jumpIndices T, A l j = if l = j then 1 else 0 := by
    intro l; dsimp only [A]; rw [greensMatrix_def, ← cellGmInt_eq_ite, hzero, mul_zero, add_zero]
  have hdiff : ∀ l : jumpIndices T,
      (∑ k : jumpIndices T, A l k * (A⁻¹ k j - if k = j then 1 else 0)) = 0 := by
    intro l
    have he := congr_fun (congr_fun hmul l) j
    rw [Matrix.mul_apply, Matrix.one_apply] at he
    simp_rw [mul_sub, Finset.sum_sub_distrib, he]
    have hrhs : (∑ k : jumpIndices T, A l k * if k = j then (1 : ℝ) else 0) =
        if l = j then 1 else 0 := by
      rw [Finset.sum_eq_single j]
      · simp [hcol l]
      · intro k _ hkj; simp [hkj]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hrhs, sub_self]
  let v : jumpIndices T → ℝ := fun k ↦ A⁻¹ k j - if k = j then 1 else 0
  have hv0 : A *ᵥ v = 0 := by ext l; exact hdiff l
  have hv_eq : v = 0 := by
    calc
      v = (1 : Matrix (jumpIndices T) (jumpIndices T) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (A⁻¹ * A) *ᵥ v := by rw [Matrix.nonsing_inv_mul A hdet]
      _ = A⁻¹ *ᵥ (A *ᵥ v) := (Matrix.mulVec_mulVec v A⁻¹ A).symm
      _ = 0 := by rw [hv0, Matrix.mulVec_zero]
  have hvi := congr_fun hv_eq i; rw [Pi.zero_apply] at hvi; dsimp only [v] at hvi; linarith

private def negIdx (T : ℝ) (k : jumpIndices T) : jumpIndices T :=
  ⟨-(k : ℤ), mem_jumpIndices_iff.mpr
    ⟨by linarith [(mem_jumpIndices_iff.mp k.2).2],
     by linarith [(mem_jumpIndices_iff.mp k.2).1]⟩⟩

private lemma greensMatrix_neg {T m M : ℝ} (l j : jumpIndices T) :
    greensMatrix T m M (negIdx T l) (negIdx T j) = greensMatrix T m M l j := by
  have heq : negIdx T l = negIdx T j ↔ l = j :=
    ⟨fun h ↦ Subtype.ext (neg_inj.mp (congr_arg Subtype.val h)), fun h ↦ by subst h; rfl⟩
  rw [greensMatrix_def, greensMatrix_def, ← cellGmInt_eq_ite, ← cellGmInt_eq_ite]
  simp only [heq]
  dsimp only [negIdx]
  rw [Int.cast_neg, cellGmInt_neg, neg_neg]

private lemma greensMatrix_inv_neg {T m M : ℝ} (hdet : IsUnit (greensMatrix T m M).det)
    (i j : jumpIndices T) :
    (greensMatrix T m M)⁻¹ (negIdx T i) (negIdx T j) = (greensMatrix T m M)⁻¹ i j := by
  let negE : jumpIndices T ≃ jumpIndices T :=
    { toFun := negIdx T, invFun := negIdx T,
      left_inv := fun k ↦ Subtype.ext (neg_neg _),
      right_inv := fun k ↦ Subtype.ext (neg_neg _) }
  let A := greensMatrix T m M
  let B : Matrix (jumpIndices T) (jumpIndices T) ℝ := fun a b ↦ A⁻¹ (negE a) (negE b)
  have hAB : A * B = 1 := by
    ext l k; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ r : jumpIndices T, A l r * B r k =
        ∑ r : jumpIndices T, A (negE l) (negE r) * A⁻¹ (negE r) (negE k) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change greensMatrix T m M l r * A⁻¹ (negIdx T r) (negIdx T k) =
        greensMatrix T m M (negIdx T l) (negIdx T r) * A⁻¹ (negIdx T r) (negIdx T k)
      rw [greensMatrix_neg l r]
    rw [hsum, Equiv.sum_comp negE (fun r ↦ A (negE l) r * A⁻¹ r (negE k)),
      ← Matrix.mul_apply, Matrix.mul_nonsing_inv A hdet, Matrix.one_apply]
    simp [negE.injective.eq_iff]
  have hB : B = A⁻¹ := by
    calc
      B = 1 * B := (Matrix.one_mul B).symm
      _ = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul A hdet]
      _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ := by rw [hAB, Matrix.mul_one]
  exact congr_fun (congr_fun hB i) j

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private def corrTerm (T m M t s : ℝ) : ℝ :=
  M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
    greensGm T m (j : ℝ) s * (greensMatrix T m M)⁻¹ i j * cellGmInt T m (i : ℤ) t

private lemma greensHmmExplicit_eq_sub_corr (T m M t s : ℝ) :
    greensHmmExplicit T m M t s = greensGm T m t s - corrTerm T m M t s := by
  rw [greensHmmExplicit_def, corrTerm]; simp_rw [← cellGmInt_eq_ite]

private lemma corrTerm_continuous {T m M : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) :
    Continuous (fun p : ℝ × ℝ ↦ corrTerm T m M p.1 p.2) := by
  refine continuous_const.mul (continuous_finset_sum_real _ fun j _ ↦
    continuous_finset_sum_real _ fun i _ ↦ ?_)
  exact (((greensGm_continuous T m).comp (continuous_const.prodMk continuous_snd)).mul
    continuous_const).mul ((cellGmInt_continuous hT hm (i : ℤ)).comp continuous_fst)

private lemma corrTerm_hasDerivAt_t {T m M : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (t s : ℝ) :
    HasDerivAt (fun x ↦ corrTerm T m M x s)
      (M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
        greensGm T m (j : ℝ) s * (greensMatrix T m M)⁻¹ i j *
          deriv (cellGmInt T m (i : ℤ)) t) t := by
  refine HasDerivAt.const_mul M (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun i _ ↦ ?_)
  exact ((cellGmInt_hasDerivAt hT hm (i : ℤ) t).const_mul _).congr_deriv
    (by rw [(cellGmInt_hasDerivAt hT hm (i : ℤ) t).deriv])

private lemma greensHmmExplicit_hasDerivAt_t {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun x ↦ greensHmmExplicit T m M x s)
      (deriv (fun x ↦ greensGm T m x s) t -
        M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
          greensGm T m (j : ℝ) s * (greensMatrix T m M)⁻¹ i j *
            deriv (cellGmInt T m (i : ℤ)) t) t := by
  have hfun : (fun x ↦ greensHmmExplicit T m M x s) =
      fun x ↦ greensGm T m x s - corrTerm T m M x s :=
    funext fun x ↦ greensHmmExplicit_eq_sub_corr T m M x s
  rw [hfun]
  exact (greensGm_hasDerivAt_t hT hm hts).fun_sub (corrTerm_hasDerivAt_t (M := M) hT hm t s)

private lemma corrTerm_hasDerivAt_t_deriv {T m M : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {t : ℝ} (ht : t ∈ Ioo (-T) T) (htD : t ∉ jumpPoints T \ {0}) (s : ℝ) :
    HasDerivAt (fun τ ↦ deriv (fun x ↦ corrTerm T m M x s) τ)
      (M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
        greensGm T m (j : ℝ) s * (greensMatrix T m M)⁻¹ i j *
          (cellInd (i : ℤ) t - m * cellGmInt T m (i : ℤ) (-t))) t := by
  have hfun : (fun τ ↦ deriv (fun x ↦ corrTerm T m M x s) τ) = fun τ ↦
      M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
        greensGm T m (j : ℝ) s * (greensMatrix T m M)⁻¹ i j *
          deriv (cellGmInt T m (i : ℤ)) τ :=
    funext fun τ ↦ (corrTerm_hasDerivAt_t hT hm τ s).deriv
  rw [hfun]
  exact HasDerivAt.const_mul M (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun i _ ↦
    (cellGmInt_hasDerivAt_deriv hT hm ht htD (i : ℤ)).const_mul _)

private lemma greensHmmExplicit_hasDerivAt_t_deriv {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {t s : ℝ} (ht : t ∈ Ioo (-T) T) (hts : t ≠ s)
    (htD : t ∉ jumpPoints T \ {0}) :
    HasDerivAt (fun τ ↦ deriv (fun x ↦ greensHmmExplicit T m M x s) τ)
      (-m * greensGm T m (-t) s -
        M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
          greensGm T m (j : ℝ) s * (greensMatrix T m M)⁻¹ i j *
            (cellInd (i : ℤ) t - m * cellGmInt T m (i : ℤ) (-t))) t := by
  have hd := (greensGm_secondDeriv_t_add_mul_neg hT hm hts).fun_sub
    (corrTerm_hasDerivAt_t_deriv (M := M) hT hm ht htD s)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hts] with τ hτ
  rw [(greensHmmExplicit_hasDerivAt_t hT hm hτ).deriv,
    (corrTerm_hasDerivAt_t (M := M) hT hm τ s).deriv]

private lemma not_mem_jumpPointsWith_imp {T t s : ℝ} (hT : 0 < T) (hs : s ∉ jumpPointsWith T t) :
    s ≠ t ∧ s ≠ -t ∧ s ≠ 0 ∧ ∀ j : jumpIndices T, s ≠ (j : ℝ) := by
  rw [jumpPointsWith_def, jumpPoints_def] at hs
  exact ⟨fun h ↦ hs (Or.inr (Or.inl h)), fun h ↦ hs (Or.inr (Or.inr h)),
    fun h ↦ hs (Or.inl ⟨0, zero_mem_jumpIndices hT, by simp [h]⟩),
    fun j h ↦ hs (Or.inl ⟨j, j.2, h.symm⟩)⟩

private lemma corrTerm_hasDerivAt_s {T m M : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (t : ℝ) {s : ℝ} (hsD : ∀ j : jumpIndices T, s ≠ (j : ℝ)) :
    HasDerivAt (fun y ↦ corrTerm T m M t y)
      (M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
        deriv (fun y ↦ greensGm T m (j : ℝ) y) s * (greensMatrix T m M)⁻¹ i j *
          cellGmInt T m (i : ℤ) t) s := by
  refine HasDerivAt.const_mul M (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun i _ ↦ ?_)
  exact (((greensGm_hasDerivAt_s hT hm (hsD j).symm).mul_const _).mul_const _)

private lemma corrTerm_hasDerivAt_s_deriv {T m M : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (t : ℝ) {s : ℝ} (hsD : ∀ j : jumpIndices T, s ≠ (j : ℝ)) :
    HasDerivAt (fun σ ↦ deriv (fun y ↦ corrTerm T m M t y) σ)
      (-m * corrTerm T m M t (-s)) s := by
  have h2 : HasDerivAt
      (fun σ ↦ M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
        deriv (fun y ↦ greensGm T m (j : ℝ) y) σ * (greensMatrix T m M)⁻¹ i j *
          cellGmInt T m (i : ℤ) t)
      (-m * corrTerm T m M t (-s)) s := by
    refine (HasDerivAt.const_mul M (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun i _ ↦
      ((greensGm_secondDeriv_s_add_mul_neg hT hm (hsD j)).mul_const
        ((greensMatrix T m M)⁻¹ i j)).mul_const (cellGmInt T m (i : ℤ) t))).congr_deriv ?_
    dsimp only [corrTerm]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  refine h2.congr_of_eventuallyEq ?_
  have hopen : {σ : ℝ | ∀ j : jumpIndices T, σ ≠ (j : ℝ)} ∈ 𝓝 s := by
    rw [show {σ : ℝ | ∀ j : jumpIndices T, σ ≠ (j : ℝ)} =
        ⋂ j : jumpIndices T, {σ : ℝ | σ ≠ (j : ℝ)} by ext; simp]
    exact Filter.iInter_mem.mpr fun j ↦ isOpen_ne.mem_nhds (hsD j)
  filter_upwards [hopen] with σ hσD
  exact (corrTerm_hasDerivAt_s hT hm t hσD).deriv

private lemma greensHmmExplicit_hasDerivAt_s_deriv {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {t s : ℝ} (hst : s ≠ t)
    (hsD : ∀ j : jumpIndices T, s ≠ (j : ℝ)) :
    HasDerivAt (fun σ ↦ deriv (fun y ↦ greensHmmExplicit T m M t y) σ)
      (-m * greensHmmExplicit T m M t (-s)) s := by
  have hsub : HasDerivAt
      (fun σ ↦ deriv (fun y ↦ greensGm T m t y) σ - deriv (fun y ↦ corrTerm T m M t y) σ)
      (-m * greensHmmExplicit T m M t (-s)) s :=
    ((greensGm_secondDeriv_s_add_mul_neg hT hm hst).fun_sub
      (corrTerm_hasDerivAt_s_deriv (M := M) hT hm t hsD)).congr_deriv
      (by rw [greensHmmExplicit_eq_sub_corr]; ring)
  refine hsub.congr_of_eventuallyEq ?_
  have hopen : {σ : ℝ | σ ≠ t ∧ ∀ j : jumpIndices T, σ ≠ (j : ℝ)} ∈ 𝓝 s := by
    rw [ofPred_and]
    refine Filter.inter_mem (isOpen_ne.mem_nhds hst) ?_
    rw [show {σ : ℝ | ∀ j : jumpIndices T, σ ≠ (j : ℝ)} =
        ⋂ j : jumpIndices T, {σ : ℝ | σ ≠ (j : ℝ)} by ext; simp]
    exact Filter.iInter_mem.mpr fun j ↦ isOpen_ne.mem_nhds (hsD j)
  filter_upwards [hopen] with σ ⟨hσt, hσD⟩
  have hfun : (fun y ↦ greensHmmExplicit T m M t y) =
      fun y ↦ greensGm T m t y - corrTerm T m M t y :=
    funext fun y ↦ greensHmmExplicit_eq_sub_corr T m M t y
  rw [hfun, ((greensGm_hasDerivAt_s hT hm hσt.symm).fun_sub
    (corrTerm_hasDerivAt_s (M := M) hT hm t hσD)).deriv,
    (corrTerm_hasDerivAt_s (M := M) hT hm t hσD).deriv]

-- Small-period `m = 0` (`greensHmmZeroSmall`) calculus helpers:

private lemma greensHmmZeroSmall_continuous (T M : ℝ) :
    Continuous (Function.uncurry (greensHmmZeroSmall T M)) := by
  have heq : Function.uncurry (greensHmmZeroSmall T M) = fun p : ℝ × ℝ ↦
      1 / (2 * M * T) + max (p.1 - p.2) 0 - max (-p.2) 0 -
        (p.1 ^ 2 + 2 * p.1 * T) / (4 * T) + (p.1 * p.2) / (2 * T) := by
    ext ⟨t, s⟩; dsimp only [Function.uncurry]; rw [greensHmmZeroSmall_def]
    have h1 : (if s < t then t - s else 0) = max (t - s) 0 := by
      rcases lt_or_ge s t with h | h
      · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h'), max_eq_left (by linarith)]
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' (not_lt.mpr h)), max_eq_right (by linarith)]
    have h2 : (if s < 0 then -s else 0) = max (-s) 0 := by
      rcases lt_or_ge s 0 with h | h
      · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h'), max_eq_left (by linarith)]
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' (not_lt.mpr h)), max_eq_right (by linarith)]
    rw [h1, h2]
  rw [heq]; fun_prop

private lemma greensHmmZeroSmall_hasDerivAt_t (T M : ℝ) {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun x ↦ greensHmmZeroSmall T M x s)
      ((if s < t then 1 else 0) - (2 * t + 2 * T) / (4 * T) + s / (2 * T)) t := by
  have hpoly : HasDerivAt
      (fun x ↦ 1 / (2 * M * T) - (if s < 0 then -s else 0) -
        (x ^ 2 + 2 * x * T) / (4 * T) + (x * s) / (2 * T))
      (-(2 * t + 2 * T) / (4 * T) + s / (2 * T)) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + 2 * x * T) / (4 * T))
        ((2 * t + 2 * T) / (4 * T)) t := by
      have ha : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 2 * x * T) (2 * t + 2 * T) t :=
        ((hasDerivAt_pow 2 t).fun_add
          (((hasDerivAt_id t).const_mul 2).mul_const T)).congr_deriv (by ring)
      exact ha.div_const (4 * T)
    have h2 : HasDerivAt (fun x : ℝ ↦ (x * s) / (2 * T)) (s / (2 * T)) t :=
      (((hasDerivAt_id t).mul_const s).div_const (2 * T)).congr_deriv (by ring)
    exact (((hasDerivAt_const t _).fun_sub h1).fun_add h2).congr_deriv (by ring)
  have hfun : (fun x ↦ greensHmmZeroSmall T M x s) = fun x ↦
      (if s < x then x - s else 0) +
        (1 / (2 * M * T) - (if s < 0 then -s else 0) -
          (x ^ 2 + 2 * x * T) / (4 * T) + (x * s) / (2 * T)) := by
    ext x; rw [greensHmmZeroSmall_def]; ring
  rw [hfun]
  rcases lt_or_gt_of_ne hts with hlt | hgt
  · have hite : HasDerivAt (fun x ↦ if s < x then x - s else 0) 0 t :=
      (hasDerivAt_const t 0).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hlt] with x hx
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mem_Iio.mp hx).le))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le)]
    exact (hite.fun_add hpoly).congr_deriv (by ring)
  · have hite : HasDerivAt (fun x ↦ if s < x then x - s else 0) 1 t :=
      ((hasDerivAt_id t).sub_const s).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hx) h)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
    exact (hite.fun_add hpoly).congr_deriv (by ring)

private lemma greensHmmZeroSmall_hasDerivAt_t_deriv (T M : ℝ) {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun τ ↦ deriv (fun x ↦ greensHmmZeroSmall T M x s) τ) (-1 / (2 * T)) t := by
  have hlin : HasDerivAt
      (fun τ : ℝ ↦ (if s < t then (1 : ℝ) else 0) - (2 * τ + 2 * T) / (4 * T) + s / (2 * T))
      (-1 / (2 * T)) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (2 * τ + 2 * T) / (4 * T)) (2 / (4 * T)) t :=
      ((((hasDerivAt_id t).const_mul 2).add_const (2 * T)).div_const (4 * T)).congr_deriv (by ring)
    exact (((hasDerivAt_const t _).fun_sub h1).add_const (s / (2 * T))).congr_deriv (by ring)
  rcases lt_or_gt_of_ne hts with hlt | hgt
  · refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with τ hτ
    have hτ' : τ < s := mem_Iio.mp hτ
    rw [(greensHmmZeroSmall_hasDerivAt_t T M hτ'.ne).deriv,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hτ'.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hlt.le))]
  · refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with τ hτ
    have hτ' : s < τ := mem_Ioi.mp hτ
    rw [(greensHmmZeroSmall_hasDerivAt_t T M hτ'.ne').deriv,
      ite_eq_left_iff.mpr (fun h ↦ absurd hτ' h), ite_eq_left_iff.mpr (fun h ↦ absurd hgt h)]

private lemma greensHmmZeroSmall_hasDerivAt_s (T M : ℝ) {t s : ℝ} (hst : s ≠ t) (hs0 : s ≠ 0) :
    HasDerivAt (fun y ↦ greensHmmZeroSmall T M t y)
      ((if s < t then -1 else 0) + (if s < 0 then 1 else 0) + t / (2 * T)) s := by
  have hlin : HasDerivAt
      (fun y : ℝ ↦ 1 / (2 * M * T) - (t ^ 2 + 2 * t * T) / (4 * T) + (t * y) / (2 * T))
      (t / (2 * T)) s :=
    ((((hasDerivAt_id s).const_mul t).div_const (2 * T)).const_add
      (1 / (2 * M * T) - (t ^ 2 + 2 * t * T) / (4 * T))).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun y ↦ if y < t then t - y else 0) (if s < t then -1 else 0) s := by
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
      refine (((hasDerivAt_const s t).fun_sub (hasDerivAt_id s)).congr_deriv
        (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iio.mp hy) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hgt.le))]
      refine (hasDerivAt_const s 0).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mem_Ioi.mp hy).le)
  have hd2 : HasDerivAt (fun y ↦ if y < 0 then -y else 0) (if s < 0 then -1 else 0) s := by
    rcases lt_or_gt_of_ne hs0 with hlt | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
      refine (hasDerivAt_neg s).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iio.mp hy) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hgt.le))]
      refine (hasDerivAt_const s 0).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mem_Ioi.mp hy).le)
  have hfun : (fun y ↦ greensHmmZeroSmall T M t y) = fun y ↦
      ((if y < t then t - y else 0) - (if y < 0 then -y else 0)) +
        (1 / (2 * M * T) - (t ^ 2 + 2 * t * T) / (4 * T) + (t * y) / (2 * T)) := by
    ext y; rw [greensHmmZeroSmall_def]; ring
  rw [hfun]
  exact ((hd1.fun_sub hd2).fun_add hlin).congr_deriv (by split_ifs <;> ring)

private lemma greensHmmZeroSmall_hasDerivAt_s_deriv (T M : ℝ) {t s : ℝ} (hst : s ≠ t)
    (hs0 : s ≠ 0) :
    HasDerivAt (fun σ ↦ deriv (fun y ↦ greensHmmZeroSmall T M t y) σ) 0 s := by
  let c : ℝ := (if s < t then (-1 : ℝ) else 0) + (if s < 0 then 1 else 0) + t / (2 * T)
  refine (hasDerivAt_const s c).congr_of_eventuallyEq ?_
  have hi1 : {σ : ℝ | (if σ < t then (-1 : ℝ) else 0) = if s < t then -1 else 0} ∈ 𝓝 s := by
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · filter_upwards [Iio_mem_nhds hlt] with σ hσ
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (mem_Iio.mp hσ) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    · filter_upwards [Ioi_mem_nhds hgt] with σ hσ
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (mem_Ioi.mp hσ).le)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hgt.le))]
  have hi2 : {σ : ℝ | (if σ < 0 then (1 : ℝ) else 0) = if s < 0 then 1 else 0} ∈ 𝓝 s := by
    rcases lt_or_gt_of_ne hs0 with hlt | hgt
    · filter_upwards [Iio_mem_nhds hlt] with σ hσ
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (mem_Iio.mp hσ) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    · filter_upwards [Ioi_mem_nhds hgt] with σ hσ
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (mem_Ioi.mp hσ).le)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hgt.le))]
  filter_upwards [isOpen_ne.mem_nhds hst, isOpen_ne.mem_nhds hs0, hi1, hi2] with σ hσt hσ0 h1 h2
  rw [(greensHmmZeroSmall_hasDerivAt_s T M hσt hσ0).deriv, h1, h2]

/-! #### Proposition `\ref{carah}` Items (1)–(8) for `greensHmm` -/

/-- Proposition `\ref{carah}` (1): `H_{m,M}` is jointly continuous on `I × I` (non-resonant). -/
theorem greensHmm_continuousOn_of_nonResonant {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) (hdet : IsUnit (greensMatrix T m M).det) :
    ContinuousOn (Function.uncurry (greensHmm T m M)) (symInterval T ×ˢ symInterval T) := by
  rw [greensHmm_of_nonResonant hm hdet]
  have heq : Function.uncurry (greensHmmExplicit T m M) =
      fun p : ℝ × ℝ ↦ greensGm T m p.1 p.2 - corrTerm T m M p.1 p.2 :=
    funext fun p ↦ greensHmmExplicit_eq_sub_corr T m M p.1 p.2
  rw [heq]; exact (greensGm_continuousOn T m).sub (corrTerm_continuous hT hm).continuousOn

/-- Proposition `\ref{carah}` (1): `H_{0,M}` is jointly continuous on `I × I`
(`m = 0, M ≠ 0, T ∈ (0, 1]`). -/
theorem greensHmm_continuousOn_of_zero_small {T m M : ℝ} (hm0 : m = 0) (hM : M ≠ 0)
    (hT0 : 0 < T) (hT1 : T ≤ 1) :
    ContinuousOn (Function.uncurry (greensHmm T m M)) (symInterval T ×ˢ symInterval T) := by
  rw [greensHmm_of_zero_small hm0 hM hT0 hT1]
  exact (greensHmmZeroSmall_continuous T M).continuousOn

/-- Proposition `\ref{carah}` (1): `t ↦ H_{m,M}(t, s)` is differentiable for `t ≠ s`
(non-resonant case). -/
theorem greensHmm_hasDerivAt_t_of_nonResonant {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) (hdet : IsUnit (greensMatrix T m M).det)
    {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun x ↦ greensHmm T m M x s) (deriv (fun x ↦ greensHmm T m M x s) t) t := by
  rw [greensHmm_of_nonResonant hm hdet]
  have hd := greensHmmExplicit_hasDerivAt_t (M := M) hT hm hts
  rwa [hd.deriv]

/-- Proposition `\ref{carah}` (1): `t ↦ H_{0,M}(t, s)` is differentiable for `t ≠ s`
(`m = 0, M ≠ 0, T ∈ (0, 1]`). -/
theorem greensHmm_hasDerivAt_t_of_zero_small {T m M : ℝ} (hm0 : m = 0) (hM : M ≠ 0)
    (hT0 : 0 < T) (hT1 : T ≤ 1) {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun x ↦ greensHmm T m M x s) (deriv (fun x ↦ greensHmm T m M x s) t) t := by
  rw [greensHmm_of_zero_small hm0 hM hT0 hT1]
  have hd := greensHmmZeroSmall_hasDerivAt_t T M hts; rwa [hd.deriv]

/-- Proposition `\ref{carah}` (1): `∂_t H_{m,M}` is continuous off the diagonal `t = s`
(non-resonant case). -/
theorem greensHmm_deriv_t_continuousOn_off_diag_of_nonResonant {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) (hdet : IsUnit (greensMatrix T m M).det) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x ↦ greensHmm T m M x p.2) p.1)
      {p ∈ symInterval T ×ˢ symInterval T | p.1 ≠ p.2} := by
  rw [greensHmm_of_nonResonant hm hdet]
  have hc2 : Continuous (fun p : ℝ × ℝ ↦ M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
      greensGm T m (j : ℝ) p.2 * (greensMatrix T m M)⁻¹ i j *
        deriv (cellGmInt T m (i : ℤ)) p.1) := by
    refine continuous_const.mul (continuous_finset_sum_real _ fun j _ ↦
      continuous_finset_sum_real _ fun i _ ↦ ?_)
    exact (((greensGm_continuous T m).comp (continuous_const.prodMk continuous_snd)).mul
      continuous_const).mul ((cellGmInt_continuous_deriv hT hm (i : ℤ)).comp continuous_fst)
  refine ((greensGm_deriv_t_continuousOn_off_diag hT hm).sub hc2.continuousOn).congr fun p hp ↦ ?_
  exact (greensHmmExplicit_hasDerivAt_t (M := M) hT hm hp.2).deriv

/-- Proposition `\ref{carah}` (1): `∂_t H_{0,M}` is continuous off the diagonal `t = s`
(`m = 0, M ≠ 0, T ∈ (0, 1]`). -/
theorem greensHmm_deriv_t_continuousOn_off_diag_of_zero_small {T m M : ℝ} (hm0 : m = 0)
    (hM : M ≠ 0) (hT0 : 0 < T) (hT1 : T ≤ 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x ↦ greensHmm T m M x p.2) p.1)
      {p ∈ symInterval T ×ˢ symInterval T | p.1 ≠ p.2} := by
  rw [greensHmm_of_zero_small hm0 hM hT0 hT1]
  intro p hp
  have hts : p.1 ≠ p.2 := hp.2
  have hc : ContinuousAt (fun q : ℝ × ℝ ↦ (if q.2 < q.1 then (1 : ℝ) else 0) -
      (2 * q.1 + 2 * T) / (4 * T) + q.2 / (2 * T)) p := by
    rcases lt_or_gt_of_ne hts with hlt | hgt
    · have hc0 : Continuous (fun q : ℝ × ℝ ↦ (0 : ℝ) -
          (2 * q.1 + 2 * T) / (4 * T) + q.2 / (2 * T)) := by fun_prop
      refine hc0.continuousAt.congr ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hlt] with q hq
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (le_of_lt hq)))]
    · have hc1 : Continuous (fun q : ℝ × ℝ ↦ (1 : ℝ) -
          (2 * q.1 + 2 * T) / (4 * T) + q.2 / (2 * T)) := by fun_prop
      refine hc1.continuousAt.congr ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds hgt] with q hq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]
  refine (hc.congr ?_).continuousWithinAt
  filter_upwards [(isOpen_ne.preimage (continuous_fst.sub continuous_snd)).mem_nhds
    (sub_ne_zero.mpr hts)] with q hq
  exact (greensHmmZeroSmall_hasDerivAt_t T M (sub_ne_zero.mp hq)).deriv.symm

/-- Proposition `\ref{carah}` (1): `t ↦ ∂_t H_{m,M}(t, s)` is differentiable for
`t ∈ (-T, T) \ (D \ {0})` with `t ≠ s` (non-resonant case). -/
theorem greensHmm_hasDerivAt_t_deriv_of_nonResonant {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) (hdet : IsUnit (greensMatrix T m M).det)
    {t s : ℝ} (ht : t ∈ Ioo (-T) T) (hts : t ≠ s) (htD : t ∉ jumpPoints T \ {0}) :
    HasDerivAt (fun τ ↦ deriv (fun x ↦ greensHmm T m M x s) τ)
      (deriv (fun τ ↦ deriv (fun x ↦ greensHmm T m M x s) τ) t) t := by
  rw [greensHmm_of_nonResonant hm hdet]
  have hd := greensHmmExplicit_hasDerivAt_t_deriv (M := M) hT hm ht hts htD
  rwa [hd.deriv]

/-- Proposition `\ref{carah}` (1): `t ↦ ∂_t H_{0,M}(t, s)` is differentiable for `t ≠ s`
(`m = 0, M ≠ 0, T ∈ (0, 1]`). -/
theorem greensHmm_hasDerivAt_t_deriv_of_zero_small {T m M : ℝ} (hm0 : m = 0) (hM : M ≠ 0)
    (hT0 : 0 < T) (hT1 : T ≤ 1) {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun τ ↦ deriv (fun x ↦ greensHmm T m M x s) τ)
      (deriv (fun τ ↦ deriv (fun x ↦ greensHmm T m M x s) τ) t) t := by
  rw [greensHmm_of_zero_small hm0 hM hT0 hT1]
  have hd := greensHmmZeroSmall_hasDerivAt_t_deriv T M hts; rwa [hd.deriv]

/-- Proposition `\ref{carah}` (1): `∂_t² H_{0,M}` is continuous off the diagonal `t = s`
(`m = 0, M ≠ 0, T ∈ (0, 1]`). -/
theorem greensHmm_secondDeriv_t_continuousOn_off_diag_of_zero_small {T m M : ℝ} (hm0 : m = 0)
    (hM : M ≠ 0) (hT0 : 0 < T) (hT1 : T ≤ 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ deriv (fun x ↦ greensHmm T m M x p.2) τ) p.1)
      {p ∈ symInterval T ×ˢ symInterval T | p.1 ≠ p.2} := by
  rw [greensHmm_of_zero_small hm0 hM hT0 hT1]
  exact (continuousOn_const (c := (-1 / (2 * T)))).congr fun p hp ↦
    (greensHmmZeroSmall_hasDerivAt_t_deriv T M hp.2).deriv

/-- Proposition `\ref{carah}` (2): `s ↦ H_{m,M}(t, s)` is differentiable for `s ∉ D_t`
(non-resonant case). -/
theorem greensHmm_hasDerivAt_s_of_nonResonant {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) (hdet : IsUnit (greensMatrix T m M).det)
    {t s : ℝ} (hs : s ∉ jumpPointsWith T t) :
    HasDerivAt (fun y ↦ greensHmm T m M t y) (deriv (fun y ↦ greensHmm T m M t y) s) s := by
  rw [greensHmm_of_nonResonant hm hdet]
  obtain ⟨hst, _, _, hsD⟩ := not_mem_jumpPointsWith_imp hT hs
  have hfun : (fun y ↦ greensHmmExplicit T m M t y) =
      fun y ↦ greensGm T m t y - corrTerm T m M t y :=
    funext fun y ↦ greensHmmExplicit_eq_sub_corr T m M t y
  rw [hfun]
  have hd := (greensGm_hasDerivAt_s hT hm hst.symm).fun_sub
    (corrTerm_hasDerivAt_s (M := M) hT hm t hsD)
  rwa [hd.deriv]

/-- Proposition `\ref{carah}` (2): `s ↦ H_{0,M}(t, s)` is differentiable for `s ∉ D_t`
(`m = 0, M ≠ 0, T ∈ (0, 1]`). -/
theorem greensHmm_hasDerivAt_s_of_zero_small {T m M : ℝ} (hm0 : m = 0) (hM : M ≠ 0)
    (hT0 : 0 < T) (hT1 : T ≤ 1) {t s : ℝ} (hs : s ∉ jumpPointsWith T t) :
    HasDerivAt (fun y ↦ greensHmm T m M t y) (deriv (fun y ↦ greensHmm T m M t y) s) s := by
  rw [greensHmm_of_zero_small hm0 hM hT0 hT1]
  obtain ⟨hst, _, hs0, _⟩ := not_mem_jumpPointsWith_imp hT0 hs
  have hd := greensHmmZeroSmall_hasDerivAt_s T M hst hs0; rwa [hd.deriv]

/-- Proposition `\ref{carah}` (2): `∂_s² H_{m,M}` is continuous on
`{(t, s) ∈ I × I | s ∉ D_t}` (non-resonant case). -/
theorem greensHmm_secondDeriv_s_continuousOn_off_diag_of_nonResonant {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) (hdet : IsUnit (greensMatrix T m M).det) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun σ ↦ deriv (fun y ↦ greensHmm T m M p.1 y) σ) p.2)
      {p ∈ symInterval T ×ˢ symInterval T | p.2 ∉ jumpPointsWith T p.1} := by
  rw [greensHmm_of_nonResonant hm hdet]
  have hc : Continuous (fun p : ℝ × ℝ ↦ -m * greensHmmExplicit T m M p.1 (-p.2)) := by
    have heq : ∀ p : ℝ × ℝ, greensHmmExplicit T m M p.1 (-p.2) =
        greensGm T m p.1 (-p.2) - corrTerm T m M p.1 (-p.2) :=
      fun p ↦ greensHmmExplicit_eq_sub_corr T m M p.1 (-p.2)
    simp_rw [heq]
    exact continuous_const.mul (((greensGm_continuous T m).comp
      (continuous_fst.prodMk continuous_snd.neg)).sub
      ((corrTerm_continuous hT hm).comp (continuous_fst.prodMk continuous_snd.neg)))
  refine hc.continuousOn.congr fun p hp ↦ ?_
  obtain ⟨hst, _, _, hsD⟩ := not_mem_jumpPointsWith_imp hT hp.2
  exact (greensHmmExplicit_hasDerivAt_s_deriv (M := M) hT hm hst hsD).deriv

/-- Proposition `\ref{carah}` (2): `∂_s² H_{0,M}` is continuous on
`{(t, s) ∈ I × I | s ∉ D_t}` (`m = 0, M ≠ 0, T ∈ (0, 1]`). -/
theorem greensHmm_secondDeriv_s_continuousOn_off_diag_of_zero_small {T m M : ℝ} (hm0 : m = 0)
    (hM : M ≠ 0) (hT0 : 0 < T) (hT1 : T ≤ 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun σ ↦ deriv (fun y ↦ greensHmm T m M p.1 y) σ) p.2)
      {p ∈ symInterval T ×ˢ symInterval T | p.2 ∉ jumpPointsWith T p.1} := by
  rw [greensHmm_of_zero_small hm0 hM hT0 hT1]
  refine (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ ?_
  obtain ⟨hst, _, hs0, _⟩ := not_mem_jumpPointsWith_imp hT0 hp.2
  exact (greensHmmZeroSmall_hasDerivAt_s_deriv T M hst hs0).deriv

/-- Proposition `\ref{carah}` (3): second-order differential equation in `t` for `H_{m,M}`
(non-resonant case). -/
theorem greensHmm_secondDeriv_t_pde_of_nonResonant {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) (hdet : IsUnit (greensMatrix T m M).det)
    {t s : ℝ} (ht : t ∈ Ioo (-T) T) (hts : t ≠ s) (htD : t ∉ jumpPoints T \ {0}) :
    deriv (fun τ ↦ deriv (fun x ↦ greensHmm T m M x s) τ) t +
      m * greensHmm T m M (-t) s + M * greensHmm T m M (piecewiseArg t) s = 0 := by
  rw [greensHmm_of_nonResonant hm hdet,
    (greensHmmExplicit_hasDerivAt_t_deriv (M := M) hT hm ht hts htD).deriv]
  let k : jumpIndices T :=
    ⟨piecewiseArgInt t, piecewiseArgInt_mem_jumpIndices
      (mem_symInterval_iff.mpr ⟨ht.1.le, ht.2.le⟩)⟩
  have hHk : greensHmmExplicit T m M (k : ℝ) s =
      ∑ j : jumpIndices T, greensGm T m (j : ℝ) s * (greensMatrix T m M)⁻¹ k j := by
    rw [greensHmmExplicit_eq_sub_corr]; dsimp only [corrTerm]
    have hM_cell : ∀ i : jumpIndices T,
        M * cellGmInt T m (i : ℤ) (k : ℝ) = greensMatrix T m M k i - if k = i then 1 else 0 := by
      intro i; rw [greensMatrix_def, ← cellGmInt_eq_ite]; ring
    have hsum : (M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
        greensGm T m (j : ℝ) s * (greensMatrix T m M)⁻¹ i j * cellGmInt T m (i : ℤ) (k : ℝ)) =
        ∑ j : jumpIndices T, greensGm T m (j : ℝ) s *
          ∑ i : jumpIndices T, (greensMatrix T m M k i - if k = i then 1 else 0) *
            (greensMatrix T m M)⁻¹ i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        M * (greensGm T m (j : ℝ) s * (greensMatrix T m M)⁻¹ i j *
            cellGmInt T m (i : ℤ) (k : ℝ)) =
            greensGm T m (j : ℝ) s * ((M * cellGmInt T m (i : ℤ) (k : ℝ)) *
              (greensMatrix T m M)⁻¹ i j) := by ring
        _ = _ := by rw [hM_cell i]
    rw [hsum]
    have hinner_id : ∀ j : jumpIndices T,
        (∑ i : jumpIndices T, (greensMatrix T m M k i - if k = i then 1 else 0) *
          (greensMatrix T m M)⁻¹ i j) =
        (if k = j then 1 else 0) - (greensMatrix T m M)⁻¹ k j := by
      intro j; simp_rw [sub_mul, Finset.sum_sub_distrib]
      have h1 := congr_fun (congr_fun (Matrix.mul_nonsing_inv (greensMatrix T m M) hdet) k) j
      rw [Matrix.mul_apply, Matrix.one_apply] at h1; rw [h1]
      congr 1; rw [Finset.sum_eq_single k]; · simp
      · intro i _ hik; simp [Ne.symm hik]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    simp_rw [hinner_id, mul_sub, Finset.sum_sub_distrib]
    have hG_sum : (∑ j : jumpIndices T, greensGm T m (j : ℝ) s * if k = j then (1 : ℝ) else 0) =
        greensGm T m (k : ℝ) s := by
      rw [Finset.sum_eq_single k]; · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hG_sum]; ring
  have hsum_cell : (∑ j : jumpIndices T, ∑ i : jumpIndices T,
      greensGm T m (j : ℝ) s * (greensMatrix T m M)⁻¹ i j * cellInd (i : ℤ) t) =
      greensHmmExplicit T m M (k : ℝ) s := by
    rw [hHk]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp [cellInd_apply, k]
    · intro i _ hik
      have hne : piecewiseArgInt t ≠ (i : ℤ) := fun h ↦ hik (Subtype.ext h.symm)
      simp [cellInd_apply, hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hsum_m : (∑ j : jumpIndices T, ∑ i : jumpIndices T,
      greensGm T m (j : ℝ) s * (greensMatrix T m M)⁻¹ i j * (m * cellGmInt T m (i : ℤ) (-t))) =
      m * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
        greensGm T m (j : ℝ) s * (greensMatrix T m M)⁻¹ i j * cellGmInt T m (i : ℤ) (-t) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [piecewiseArg_def, show (piecewiseArgInt t : ℝ) = (k : ℝ) from rfl,
    greensHmmExplicit_eq_sub_corr T m M (-t) s]
  dsimp only [corrTerm]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsum_cell, hsum_m]
  ring

/-- Proposition `\ref{carah}` (3): second-order differential equation in `t` for `H_{0,M}`
(`m = 0, M ≠ 0, T ∈ (0, 1]`). -/
theorem greensHmm_secondDeriv_t_pde_of_zero_small {T m M : ℝ} (hm0 : m = 0) (hM : M ≠ 0)
    (hT0 : 0 < T) (hT1 : T ≤ 1) {t s : ℝ} (ht : t ∈ Ioo (-T) T) (hts : t ≠ s) :
    deriv (fun τ ↦ deriv (fun x ↦ greensHmm T m M x s) τ) t +
      m * greensHmm T m M (-t) s + M * greensHmm T m M (piecewiseArg t) s = 0 := by
  rw [greensHmm_of_zero_small hm0 hM hT0 hT1,
    (greensHmmZeroSmall_hasDerivAt_t_deriv T M hts).deriv, hm0, zero_mul, add_zero,
    piecewiseArg_Ioo_neg_one_one ⟨by linarith [ht.1], by linarith [ht.2]⟩, greensHmmZeroSmall_def]
  split_ifs <;> (field_simp [hM, hT0.ne']; ring)

/-- Proposition `\ref{carah}` (4): diagonal unit derivative jump for `H_{m,M}` at `t`
(non-resonant case). -/
theorem greensHmm_deriv_t_diag_jump_of_nonResonant {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) (hdet : IsUnit (greensMatrix T m M).det) (t : ℝ) :
    ∃ lMinus lPlus : ℝ,
      Tendsto (fun τ ↦ deriv (fun x ↦ greensHmm T m M x t) τ) (𝓝[<] t) (𝓝 lMinus) ∧
      Tendsto (fun σ ↦ deriv (fun x ↦ greensHmm T m M x σ) t) (𝓝[>] t) (𝓝 lMinus) ∧
      Tendsto (fun σ ↦ deriv (fun x ↦ greensHmm T m M x σ) t) (𝓝[<] t) (𝓝 lPlus) ∧
      Tendsto (fun τ ↦ deriv (fun x ↦ greensHmm T m M x t) τ) (𝓝[>] t) (𝓝 lPlus) ∧
      lPlus - lMinus = 1 := by
  rw [greensHmm_of_nonResonant hm hdet]
  let corr : ℝ → ℝ → ℝ := fun x y ↦
    M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
      greensGm T m (j : ℝ) y * (greensMatrix T m M)⁻¹ i j * deriv (cellGmInt T m (i : ℤ)) x
  have hcorr_cont : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2) := by
    refine continuous_const.mul (continuous_finset_sum_real _ fun j _ ↦
      continuous_finset_sum_real _ fun i _ ↦ ?_)
    exact (((greensGm_continuous T m).comp (continuous_const.prodMk continuous_snd)).mul
      continuous_const).mul ((cellGmInt_continuous_deriv hT hm (i : ℤ)).comp continuous_fst)
  have hdiff : ∀ x y : ℝ, x ≠ y →
      deriv (fun z ↦ greensHmmExplicit T m M z y) x =
        deriv (fun z ↦ greensGm T m z y) x - corr x y := fun x y hxy ↦
    (greensHmmExplicit_hasDerivAt_t (M := M) hT hm hxy).deriv
  refine ⟨greensGmSmoothDerivT T m t t - 1 - corr t t,
    greensGmSmoothDerivT T m t t - corr t t, ?_, ?_, ?_, ?_, by ring⟩
  · refine ((greensGm_deriv_t_tendsto_left hT hm t).sub
      ((hcorr_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hdiff τ t (mem_Iio.mp hτ).ne).symm
  · refine ((greensGm_deriv_t_snd_tendsto_right hT hm t).sub
      ((hcorr_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (hdiff t σ (mem_Ioi.mp hσ).ne).symm
  · refine ((greensGm_deriv_t_snd_tendsto_left hT hm t).sub
      ((hcorr_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (hdiff t σ (mem_Iio.mp hσ).ne').symm
  · refine ((greensGm_deriv_t_tendsto_right hT hm t).sub
      ((hcorr_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hdiff τ t (mem_Ioi.mp hτ).ne').symm

/-- Proposition `\ref{carah}` (4): diagonal unit derivative jump for `H_{0,M}` at `t`
(`m = 0, M ≠ 0, T ∈ (0, 1]`). -/
theorem greensHmm_deriv_t_diag_jump_of_zero_small {T m M : ℝ} (hm0 : m = 0) (hM : M ≠ 0)
    (hT0 : 0 < T) (hT1 : T ≤ 1) (t : ℝ) :
    ∃ lMinus lPlus : ℝ,
      Tendsto (fun τ ↦ deriv (fun x ↦ greensHmm T m M x t) τ) (𝓝[<] t) (𝓝 lMinus) ∧
      Tendsto (fun σ ↦ deriv (fun x ↦ greensHmm T m M x σ) t) (𝓝[>] t) (𝓝 lMinus) ∧
      Tendsto (fun σ ↦ deriv (fun x ↦ greensHmm T m M x σ) t) (𝓝[<] t) (𝓝 lPlus) ∧
      Tendsto (fun τ ↦ deriv (fun x ↦ greensHmm T m M x t) τ) (𝓝[>] t) (𝓝 lPlus) ∧
      lPlus - lMinus = 1 := by
  rw [greensHmm_of_zero_small hm0 hM hT0 hT1]
  have hval0 : (0 : ℝ) - (2 * t + 2 * T) / (4 * T) + t / (2 * T) = -1 / 2 := by
    field_simp [hT0.ne']; ring
  have hval1 : (1 : ℝ) - (2 * t + 2 * T) / (4 * T) + t / (2 * T) = 1 / 2 := by
    field_simp [hT0.ne']; ring
  refine ⟨-1 / 2, 1 / 2, ?_, ?_, ?_, ?_, by norm_num⟩
  · have hc : Continuous (fun τ : ℝ ↦ (0 : ℝ) - (2 * τ + 2 * T) / (4 * T) + t / (2 * T)) := by
      fun_prop
    refine (hval0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [(greensHmmZeroSmall_hasDerivAt_t T M (mem_Iio.mp hτ).ne).deriv,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (mem_Iio.mp hτ).le))]
  · have hc : Continuous (fun σ : ℝ ↦ (0 : ℝ) - (2 * t + 2 * T) / (4 * T) + σ / (2 * T)) := by
      fun_prop
    refine (hval0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [(greensHmmZeroSmall_hasDerivAt_t T M (mem_Ioi.mp hσ).ne).deriv,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (mem_Ioi.mp hσ).le))]
  · have hc : Continuous (fun σ : ℝ ↦ (1 : ℝ) - (2 * t + 2 * T) / (4 * T) + σ / (2 * T)) := by
      fun_prop
    refine (hval1 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [(greensHmmZeroSmall_hasDerivAt_t T M (mem_Iio.mp hσ).ne').deriv,
      ite_eq_left_iff.mpr (fun h ↦ absurd (mem_Iio.mp hσ) h)]
  · have hc : Continuous (fun τ : ℝ ↦ (1 : ℝ) - (2 * τ + 2 * T) / (4 * T) + t / (2 * T)) := by
      fun_prop
    refine (hval1 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [(greensHmmZeroSmall_hasDerivAt_t T M (mem_Ioi.mp hτ).ne').deriv,
      ite_eq_left_iff.mpr (fun h ↦ absurd (mem_Ioi.mp hτ) h)]

/-- Proposition `\ref{carah}` (5): periodic boundary conditions in `t` for `H_{m,M}`
(non-resonant case). -/
theorem greensHmm_periodic_t_of_nonResonant {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) (hdet : IsUnit (greensMatrix T m M).det)
    {s : ℝ} (hs : s ∈ Ioo (-T) T) :
    greensHmm T m M T s = greensHmm T m M (-T) s ∧
      deriv (fun x ↦ greensHmm T m M x s) T = deriv (fun x ↦ greensHmm T m M x s) (-T) := by
  rw [greensHmm_of_nonResonant hm hdet]
  refine ⟨?_, ?_⟩
  · rw [greensHmmExplicit_eq_sub_corr, greensHmmExplicit_eq_sub_corr,
      greensGm_periodic_t hT s (mem_symInterval_iff.mpr ⟨hs.1.le, hs.2.le⟩)]
    dsimp only [corrTerm]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hbc : cellGmInt T m (i : ℤ) T = cellGmInt T m (i : ℤ) (-T) :=
      (isLinearSolW21_iff.mp (isLinearSolW21_integral_greensGm hT hm
        (integrableOn_cellInd T (i : ℤ)))).2.2.1
    rw [hbc]
  · rw [(greensHmmExplicit_hasDerivAt_t (M := M) hT hm hs.2.ne').deriv,
      (greensHmmExplicit_hasDerivAt_t (M := M) hT hm hs.1.ne).deriv,
      greensGm_deriv_t_periodic hT hm s hs]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hbc : deriv (cellGmInt T m (i : ℤ)) (-T) = deriv (cellGmInt T m (i : ℤ)) T :=
      (isLinearSolW21_iff.mp (isLinearSolW21_integral_greensGm hT hm
        (integrableOn_cellInd T (i : ℤ)))).2.2.2
    rw [hbc]

/-- Proposition `\ref{carah}` (5): periodic boundary conditions in `t` for `H_{0,M}`
(`m = 0, M ≠ 0, T ∈ (0, 1]`). -/
theorem greensHmm_periodic_t_of_zero_small {T m M : ℝ} (hm0 : m = 0) (hM : M ≠ 0)
    (hT0 : 0 < T) (hT1 : T ≤ 1) {s : ℝ} (hs : s ∈ Ioo (-T) T) :
    greensHmm T m M T s = greensHmm T m M (-T) s ∧
      deriv (fun x ↦ greensHmm T m M x s) T = deriv (fun x ↦ greensHmm T m M x s) (-T) := by
  rw [greensHmm_of_zero_small hm0 hM hT0 hT1]
  refine ⟨?_, ?_⟩
  · rw [greensHmmZeroSmall_def, greensHmmZeroSmall_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hs.2 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hs.1.le))]
    field_simp [hT0.ne']; ring
  · rw [(greensHmmZeroSmall_hasDerivAt_t T M hs.2.ne').deriv,
      (greensHmmZeroSmall_hasDerivAt_t T M hs.1.ne).deriv,
      ite_eq_left_iff.mpr (fun h ↦ absurd hs.2 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hs.1.le))]
    field_simp [hT0.ne']; ring

/-- Proposition `\ref{carah}` (6): periodic boundary conditions in `s` for `H_{m,M}`
(non-resonant case). -/
theorem greensHmm_periodic_s_of_nonResonant {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) (hdet : IsUnit (greensMatrix T m M).det)
    {t : ℝ} (ht : t ∈ Ioo (-T) T) :
    greensHmm T m M t T = greensHmm T m M t (-T) ∧
      deriv (fun y ↦ greensHmm T m M t y) T = deriv (fun y ↦ greensHmm T m M t y) (-T) := by
  rw [greensHmm_of_nonResonant hm hdet]
  refine ⟨?_, ?_⟩
  · rw [greensHmmExplicit_eq_sub_corr, greensHmmExplicit_eq_sub_corr,
      greensGm_periodic_s hT t (mem_symInterval_iff.mpr ⟨ht.1.le, ht.2.le⟩)]
    dsimp only [corrTerm]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [greensGm_periodic_s hT (j : ℝ) (jumpIndices_cast_mem_symInterval hT j)]
  · have hsplit : ∀ s : ℝ, s ≠ t → s ∉ Ioo (-T) T →
        deriv (fun y ↦ greensHmmExplicit T m M t y) s =
          deriv (fun y ↦ greensGm T m t y) s -
            M * ∑ j ∈ Finset.univ.filter (fun j : jumpIndices T ↦ (j : ℝ) ∈ Ioo (-T) T),
              ∑ i : jumpIndices T,
                deriv (fun y ↦ greensGm T m (j : ℝ) y) s * (greensMatrix T m M)⁻¹ i j *
                  cellGmInt T m (i : ℤ) t := by
      intro s hst hs_out
      have hfun : (fun y ↦ greensHmmExplicit T m M t y) = fun y ↦
          greensGm T m t y -
            M * ∑ j ∈ Finset.univ.filter (fun j : jumpIndices T ↦ (j : ℝ) ∈ Ioo (-T) T),
              ∑ i : jumpIndices T,
                greensGm T m (j : ℝ) y * (greensMatrix T m M)⁻¹ i j *
                  cellGmInt T m (i : ℤ) t := by
        ext y; rw [greensHmmExplicit_eq_sub_corr]; dsimp only [corrTerm]; congr 2
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : jumpIndices T ↦ (j : ℝ) ∈ Ioo (-T) T)]
        have hbd_zero : (∑ j ∈ Finset.univ.filter
            (fun j : jumpIndices T ↦ ¬ (j : ℝ) ∈ Ioo (-T) T),
            ∑ i : jumpIndices T,
              greensGm T m (j : ℝ) y * (greensMatrix T m M)⁻¹ i j *
                cellGmInt T m (i : ℤ) t) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hmem := mem_symInterval_iff.mp (jumpIndices_cast_mem_symInterval hT j)
          have hnot : ¬ (-T < (j : ℝ) ∧ (j : ℝ) < T) := (Finset.mem_filter.mp hj).2
          have habs : (j : ℝ) = T ∨ (j : ℝ) = -T := by
            by_cases h1 : -T < (j : ℝ)
            · left; exact le_antisymm hmem.2 (not_lt.mp fun hlt ↦ hnot ⟨h1, hlt⟩)
            · right; exact le_antisymm (not_lt.mp h1) hmem.1
          have hcell0 := cellGmInt_eq_zero_of_abs_eq_T (m := m) hT habs
          rw [Finset.sum_eq_single j]
          · rw [hcell0 t, mul_zero]
          · intro i _ hij
            rw [greensMatrix_inv_col_eq_single_of_cell_zero hdet hcell0 i,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hij), mul_zero, zero_mul]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [hbd_zero, add_zero]
      rw [hfun]
      have hd2 : HasDerivAt
          (fun y ↦ M * ∑ j ∈ Finset.univ.filter (fun j : jumpIndices T ↦ (j : ℝ) ∈ Ioo (-T) T),
            ∑ i : jumpIndices T,
              greensGm T m (j : ℝ) y * (greensMatrix T m M)⁻¹ i j * cellGmInt T m (i : ℤ) t)
          (M * ∑ j ∈ Finset.univ.filter (fun j : jumpIndices T ↦ (j : ℝ) ∈ Ioo (-T) T),
            ∑ i : jumpIndices T,
              deriv (fun y ↦ greensGm T m (j : ℝ) y) s * (greensMatrix T m M)⁻¹ i j *
                cellGmInt T m (i : ℤ) t) s := by
        refine HasDerivAt.const_mul M (HasDerivAt.fun_sum fun j hj ↦
          HasDerivAt.fun_sum fun i _ ↦ ?_)
        have hjs : (j : ℝ) ≠ s := fun heq ↦ hs_out (heq ▸ (Finset.mem_filter.mp hj).2)
        exact (((greensGm_hasDerivAt_s hT hm hjs).mul_const _).mul_const _)
      exact ((greensGm_hasDerivAt_s hT hm hst.symm).fun_sub hd2).deriv
    rw [hsplit T ht.2.ne' (fun h ↦ lt_irrefl T h.2),
      hsplit (-T) ht.1.ne (fun h ↦ lt_irrefl (-T) h.1), greensGm_deriv_s_periodic hT hm t ht]
    congr 2; refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [greensGm_deriv_s_periodic hT hm (j : ℝ) (Finset.mem_filter.mp hj).2]

/-- Proposition `\ref{carah}` (6): periodic boundary conditions in `s` for `H_{0,M}`
(`m = 0, M ≠ 0, T ∈ (0, 1]`). -/
theorem greensHmm_periodic_s_of_zero_small {T m M : ℝ} (hm0 : m = 0) (hM : M ≠ 0)
    (hT0 : 0 < T) (hT1 : T ≤ 1) {t : ℝ} (ht : t ∈ Ioo (-T) T) :
    greensHmm T m M t T = greensHmm T m M t (-T) ∧
      deriv (fun y ↦ greensHmm T m M t y) T = deriv (fun y ↦ greensHmm T m M t y) (-T) := by
  rw [greensHmm_of_zero_small hm0 hM hT0 hT1]
  refine ⟨?_, ?_⟩
  · rw [greensHmmZeroSmall_def, greensHmmZeroSmall_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht.2.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hT0.le)),
      ite_eq_left_iff.mpr (fun h ↦ absurd ht.1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : -T < 0) h)]
    field_simp [hT0.ne']; ring
  · rw [(greensHmmZeroSmall_hasDerivAt_s T M ht.2.ne' hT0.ne').deriv,
      (greensHmmZeroSmall_hasDerivAt_s T M ht.1.ne (by linarith)).deriv,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht.2.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hT0.le)),
      ite_eq_left_iff.mpr (fun h ↦ absurd ht.1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : -T < 0) h)]
    ring

/-- Proposition `\ref{carah}` (7): reflection symmetry `H_{m,M}(-t, -s) = H_{m,M}(t, s)`
(non-resonant case). -/
theorem greensHmm_neg_neg_of_nonResonant {T m M : ℝ}
    (hm : IsNonResonantSimp T m) (hdet : IsUnit (greensMatrix T m M).det) (t s : ℝ) :
    greensHmm T m M (-t) (-s) = greensHmm T m M t s := by
  rw [greensHmm_of_nonResonant hm hdet, greensHmmExplicit_eq_sub_corr,
    greensHmmExplicit_eq_sub_corr, greensGm_neg_neg]
  dsimp only [corrTerm]; congr 2
  let negE : jumpIndices T ≃ jumpIndices T :=
    { toFun := negIdx T, invFun := negIdx T,
      left_inv := fun k ↦ Subtype.ext (neg_neg _),
      right_inv := fun k ↦ Subtype.ext (neg_neg _) }
  rw [← Equiv.sum_comp negE]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Equiv.sum_comp negE]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [negE, Equiv.coe_fn_mk]
  rw [greensMatrix_inv_neg hdet i j]
  dsimp only [negIdx]
  rw [Int.cast_neg, greensGm_neg_neg, cellGmInt_neg, neg_neg]

/-- Proposition `\ref{carah}` (7): reflection symmetry `H_{0,M}(-t, -s) = H_{0,M}(t, s)`
(`m = 0, M ≠ 0, T ∈ (0, 1]`). -/
theorem greensHmm_neg_neg_of_zero_small {T m M : ℝ} (hm0 : m = 0) (hM : M ≠ 0)
    (hT0 : 0 < T) (hT1 : T ≤ 1) (t s : ℝ) :
    greensHmm T m M (-t) (-s) = greensHmm T m M t s := by
  rw [greensHmm_of_zero_small hm0 hM hT0 hT1, greensHmmZeroSmall_def, greensHmmZeroSmall_def]
  have h1 : (if -s < -t then -t - -s else (0 : ℝ)) - (if s < t then t - s else 0) = s - t := by
    rcases lt_trichotomy t s with hts | rfl | hst
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (neg_lt_neg hts) h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hts.le))]; ring
    · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (neg_le_neg hst.le))),
        ite_eq_left_iff.mpr (fun h ↦ absurd hst h)]; ring
  have h2 : (if -s < 0 then - -s else (0 : ℝ)) - (if s < 0 then -s else 0) = s := by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (by linarith))),
        ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]; ring
    · simp
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : -s < 0) h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hs.le))]; ring
  have hpoly : ((-t) ^ 2 + 2 * -t * T) / (4 * T) - (t ^ 2 + 2 * t * T) / (4 * T) = -t := by
    field_simp; ring
  linarith [show (-t * -s) / (2 * T) - (t * s) / (2 * T) = 0 by ring]

/-- Proposition `\ref{carah}` (8): adjoint PDE `∂_s² H_{m,M}(t, s) + m H_{m,M}(t, -s) = 0` for
`s ∉ D_t` (non-resonant case). -/
theorem greensHmm_secondDeriv_s_pde_of_nonResonant {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) (hdet : IsUnit (greensMatrix T m M).det)
    {t s : ℝ} (hs : s ∉ jumpPointsWith T t) :
    deriv (fun σ ↦ deriv (fun y ↦ greensHmm T m M t y) σ) s + m * greensHmm T m M t (-s) = 0 := by
  rw [greensHmm_of_nonResonant hm hdet]
  obtain ⟨hst, _, _, hsD⟩ := not_mem_jumpPointsWith_imp hT hs
  rw [(greensHmmExplicit_hasDerivAt_s_deriv (M := M) hT hm hst hsD).deriv]; ring

/-- Proposition `\ref{carah}` (8): adjoint PDE `∂_s² H_{0,M}(t, s) + 0 * H_{0,M}(t, -s) = 0` for
`s ∉ D_t` (`m = 0, M ≠ 0, T ∈ (0, 1]`). -/
theorem greensHmm_secondDeriv_s_pde_of_zero_small {T m M : ℝ} (hm0 : m = 0) (hM : M ≠ 0)
    (hT0 : 0 < T) (hT1 : T ≤ 1) {t s : ℝ} (hs : s ∉ jumpPointsWith T t) :
    deriv (fun σ ↦ deriv (fun y ↦ greensHmm T m M t y) σ) s + m * greensHmm T m M t (-s) = 0 := by
  rw [greensHmm_of_zero_small hm0 hM hT0 hT1]
  obtain ⟨hst, _, hs0, _⟩ := not_mem_jumpPointsWith_imp hT0 hs
  rw [(greensHmmZeroSmall_hasDerivAt_s_deriv T M hst hs0).deriv, hm0]; ring

end Papers.arxiv_2601_13291
