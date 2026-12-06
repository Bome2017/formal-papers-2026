module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, John Gómez, Jorge Mateu,
   Ronny Vallejos, "Effective Sample Size for Functional Spatial Data", arXiv:2601.20812 (v1),
   https://arxiv.org/abs/2601.20812. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Functional Boxplot Discrepancy Measures

Formalization of the five functional boxplot subsampling stability measures (and associated median
absolute discrepancy band half-width) from Section 4 (`sec:data`, Table 1 `tab:summary` and
Figure `fig:median_error`) of:

- Alfredo Alegría, John Gómez, Jorge Mateu, and Ronny Vallejos,
  *Effective Sample Size for Functional Spatial Data*, `arXiv:2601.20812v1` (2026).

## Main declarations (in `Papers.arxiv_2601_20812`)

- `medianL2Discrepancy` (MD-L2, MSE form) and `medianRmsDiscrepancy` (MD-L2, Table 1 RMSE form):
  mean squared and root mean squared discrepancies between functional medians, with nonnegativity,
  self-vanishing, symmetry, zero characterization, and triangle inequality (for the RMSE form).
- `medianSupDiscrepancy` (MD-Sup): maximum pointwise discrepancy between functional medians, with
  nonnegativity, self-vanishing, symmetry, zero characterization, and triangle inequality.
- `centralRegionWidthMeanDiscrepancy` (CRD-Mean) and `centralRegionWidthSupDiscrepancy` (CRD-Sup):
  mean and maximum discrepancies between widths of 50% central regions.
- `centralInclusionProportion` (CIP) and `inCentralRegionBand`: proportion of subsample curves
  lying within the 50% central region envelope, with `[0, 1]` bounds, monotonicity, `0`/`1`
  characterizations, and concrete `Fin 2` witness `centralInclusionProportion_finTwo_half`.
- `medianAbsDiscrepancy` (MAD band half-width) and $L^1$--$L^2$--$L^\infty$ comparison inequalities
  linking MAD, MD-L2 (both MSE and RMSE scales), and MD-Sup.

## Source correspondence (`main.tex`, lines 632–676)

- Section 4: `medianL2Discrepancy`, `medianRmsDiscrepancy`,
  `medianSupDiscrepancy`, `centralRegionWidthMeanDiscrepancy`, `centralRegionWidthSupDiscrepancy`,
  `centralInclusionProportion`, `inCentralRegionBand`, `medianAbsDiscrepancy`, and inequality
  hierarchy.

## Formalization Notes

- `main.tex:632` introduces MD-L2 in prose as `"the mean squared distance between medians (MD-L2)"`,
  whereas Table 1 (`main.tex:649-656`) reports MD-L2 values on the same $10^{-7}$ scale as MAD
  and MD-Sup (e.g., Avg MD-L2 $= 2.37 \times 10^{-7}$ alongside Avg MAD $= 2.11 \times 10^{-7}$ and
  Avg MD-Sup $= 4.16 \times 10^{-7}$), corresponding to the root mean squared distance
  $\sqrt{\mathrm{MSE}}$. We preserve `medianL2Discrepancy` as the literal MSE formula matching
  `main.tex:632` and also formalize `medianRmsDiscrepancy := Real.sqrt (medianL2Discrepancy ...)`
  matching Table 1 (`main.tex:649-656`), proving `medianAbsDiscrepancy ≤ medianRmsDiscrepancy ≤
  medianSupDiscrepancy`.
-/

public section

namespace Papers.arxiv_2601_20812

/-! ### Functional Boxplot Comparison Discrepancy Measures -/

section FunctionalBoxplotMetrics

/-- Mean squared discrepancy between functional medians (MD-L2, literal MSE prose in
`main.tex:632`),
$\frac{1}{m} \sum_{t=0}^{m-1} (M_{\mathrm{full}}(t) - M_{\mathrm{sub}}(t))^2$. -/
noncomputable def medianL2Discrepancy {m : ℕ} (medFull medSub : Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ t : Fin m, (medFull t - medSub t) ^ 2

lemma medianL2Discrepancy_def {m : ℕ} (medFull medSub : Fin m → ℝ) :
    medianL2Discrepancy medFull medSub =
      (m : ℝ)⁻¹ * ∑ t : Fin m, (medFull t - medSub t) ^ 2 := by rfl

@[grind =]
lemma medianL2Discrepancy_apply {m : ℕ} (medFull medSub : Fin m → ℝ) :
    medianL2Discrepancy medFull medSub =
      (m : ℝ)⁻¹ * ∑ t : Fin m, (medFull t - medSub t) ^ 2 := by rfl

/-- Root mean squared discrepancy between functional medians (MD-L2 on the RMSE scale reported in
Table 1, `main.tex:649-656`),
$\left(\frac{1}{m} \sum_{t=0}^{m-1} (M_{\mathrm{full}}(t) - M_{\mathrm{sub}}(t))^2\right)^{1/2}$. -/
noncomputable def medianRmsDiscrepancy {m : ℕ} (medFull medSub : Fin m → ℝ) : ℝ :=
  Real.sqrt (medianL2Discrepancy medFull medSub)

lemma medianRmsDiscrepancy_def {m : ℕ} (medFull medSub : Fin m → ℝ) :
    medianRmsDiscrepancy medFull medSub = Real.sqrt (medianL2Discrepancy medFull medSub) := by rfl

@[grind =]
lemma medianRmsDiscrepancy_apply {m : ℕ} (medFull medSub : Fin m → ℝ) :
    medianRmsDiscrepancy medFull medSub = Real.sqrt (medianL2Discrepancy medFull medSub) := by rfl

/-- Maximum pointwise discrepancy between functional medians (MD-Sup),
$\max_{0 \le t < m} |M_{\mathrm{full}}(t) - M_{\mathrm{sub}}(t)|$, for a nonempty grid `0 < m`. -/
noncomputable def medianSupDiscrepancy {m : ℕ} (hm : 0 < m) (medFull medSub : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun t ↦ |medFull t - medSub t|

lemma medianSupDiscrepancy_def {m : ℕ} (hm : 0 < m) (medFull medSub : Fin m → ℝ) :
    medianSupDiscrepancy hm medFull medSub =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun t ↦ |medFull t - medSub t| := by rfl

@[grind =]
lemma medianSupDiscrepancy_apply {m : ℕ} (hm : 0 < m) (medFull medSub : Fin m → ℝ) :
    medianSupDiscrepancy hm medFull medSub =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun t ↦ |medFull t - medSub t| := by rfl

/-- Mean discrepancy in the width of the 50% central region (CRD-Mean),
$\frac{1}{m} \sum_{t=0}^{m-1} |W_{\mathrm{full}}(t) - W_{\mathrm{sub}}(t)|$. -/
noncomputable def centralRegionWidthMeanDiscrepancy {m : ℕ}
    (widthFull widthSub : Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ t : Fin m, |widthFull t - widthSub t|

lemma centralRegionWidthMeanDiscrepancy_def {m : ℕ} (widthFull widthSub : Fin m → ℝ) :
    centralRegionWidthMeanDiscrepancy widthFull widthSub =
      (m : ℝ)⁻¹ * ∑ t : Fin m, |widthFull t - widthSub t| := by rfl

@[grind =]
lemma centralRegionWidthMeanDiscrepancy_apply {m : ℕ} (widthFull widthSub : Fin m → ℝ) :
    centralRegionWidthMeanDiscrepancy widthFull widthSub =
      (m : ℝ)⁻¹ * ∑ t : Fin m, |widthFull t - widthSub t| := by rfl

/-- Maximum pointwise discrepancy in the width of the 50% central region (CRD-Sup),
$\max_{0 \le t < m} |W_{\mathrm{full}}(t) - W_{\mathrm{sub}}(t)|$, for `0 < m`. -/
noncomputable def centralRegionWidthSupDiscrepancy {m : ℕ} (hm : 0 < m)
    (widthFull widthSub : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun t ↦ |widthFull t - widthSub t|

lemma centralRegionWidthSupDiscrepancy_def {m : ℕ} (hm : 0 < m)
    (widthFull widthSub : Fin m → ℝ) :
    centralRegionWidthSupDiscrepancy hm widthFull widthSub =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun t ↦ |widthFull t - widthSub t| := by rfl

@[grind =]
lemma centralRegionWidthSupDiscrepancy_apply {m : ℕ} (hm : 0 < m)
    (widthFull widthSub : Fin m → ℝ) :
    centralRegionWidthSupDiscrepancy hm widthFull widthSub =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun t ↦ |widthFull t - widthSub t| := by rfl

/-- Central inclusion proportion (CIP): fraction of curves in a subsample of size `k` that satisfy
`inCentralRegion`. -/
noncomputable def centralInclusionProportion {k : ℕ} (inCentralRegion : Fin k → Prop)
    [DecidablePred inCentralRegion] : ℝ :=
  (k : ℝ)⁻¹ * ((Finset.univ.filter inCentralRegion).card : ℝ)

lemma centralInclusionProportion_def {k : ℕ} (inCentralRegion : Fin k → Prop)
    [DecidablePred inCentralRegion] :
    centralInclusionProportion inCentralRegion =
      (k : ℝ)⁻¹ * ((Finset.univ.filter inCentralRegion).card : ℝ) := by rfl

@[grind =]
lemma centralInclusionProportion_apply {k : ℕ} (inCentralRegion : Fin k → Prop)
    [DecidablePred inCentralRegion] :
    centralInclusionProportion inCentralRegion =
      (k : ℝ)⁻¹ * ((Finset.univ.filter inCentralRegion).card : ℝ) := by rfl

/-- Pointwise containment of a discretized curve `curve` within the 50% central region envelope
`[lower t, upper t]` across all grid levels `t : Fin m`. -/
@[expose]
def inCentralRegionBand {m : ℕ} (lower upper curve : Fin m → ℝ) : Prop :=
  ∀ t : Fin m, lower t ≤ curve t ∧ curve t ≤ upper t

lemma inCentralRegionBand_def {m : ℕ} (lower upper curve : Fin m → ℝ) :
    inCentralRegionBand lower upper curve ↔
      ∀ t : Fin m, lower t ≤ curve t ∧ curve t ≤ upper t := by rfl

/-- Mean absolute discrepancy between functional medians (MAD band half-width),
$\frac{1}{m} \sum_{t=0}^{m-1} |M_{\mathrm{full}}(t) - M_{\mathrm{sub}}(t)|$. -/
noncomputable def medianAbsDiscrepancy {m : ℕ} (medFull medSub : Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ t : Fin m, |medFull t - medSub t|

lemma medianAbsDiscrepancy_def {m : ℕ} (medFull medSub : Fin m → ℝ) :
    medianAbsDiscrepancy medFull medSub =
      (m : ℝ)⁻¹ * ∑ t : Fin m, |medFull t - medSub t| := by rfl

@[grind =]
lemma medianAbsDiscrepancy_apply {m : ℕ} (medFull medSub : Fin m → ℝ) :
    medianAbsDiscrepancy medFull medSub =
      (m : ℝ)⁻¹ * ∑ t : Fin m, |medFull t - medSub t| := by rfl

/-- Nonnegativity of `medianL2Discrepancy`. -/
theorem medianL2Discrepancy_nonneg {m : ℕ} (medFull medSub : Fin m → ℝ) :
    0 ≤ medianL2Discrepancy medFull medSub :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Self-vanishing of `medianL2Discrepancy`. -/
@[simp]
theorem medianL2Discrepancy_self {m : ℕ} (medFull : Fin m → ℝ) :
    medianL2Discrepancy medFull medFull = 0 := by
  rw [medianL2Discrepancy_apply]
  simp

/-- Symmetry of `medianL2Discrepancy`. -/
theorem medianL2Discrepancy_symm {m : ℕ} (medFull medSub : Fin m → ℝ) :
    medianL2Discrepancy medFull medSub = medianL2Discrepancy medSub medFull := by
  simp only [medianL2Discrepancy_apply]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- `medianL2Discrepancy` vanishes if and only if the two median curves agree at every grid
level. -/
theorem medianL2Discrepancy_eq_zero_iff {m : ℕ} (medFull medSub : Fin m → ℝ) :
    medianL2Discrepancy medFull medSub = 0 ↔ ∀ t : Fin m, medFull t = medSub t := by
  by_cases hm : m = 0
  · subst hm
    simp [medianL2Discrepancy_apply]
  · have hpos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
    rw [medianL2Discrepancy_apply, mul_eq_zero, or_iff_right hpos.ne',
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
    simp [sub_eq_zero]

/-- Pointwise domination by `medianSupDiscrepancy`. -/
theorem abs_sub_le_medianSupDiscrepancy {m : ℕ} (hm : 0 < m) (medFull medSub : Fin m → ℝ)
    (t : Fin m) : |medFull t - medSub t| ≤ medianSupDiscrepancy hm medFull medSub :=
  Finset.le_sup' (fun s : Fin m ↦ |medFull s - medSub s|) (Finset.mem_univ t)

/-- Nonnegativity of `medianSupDiscrepancy`. -/
theorem medianSupDiscrepancy_nonneg {m : ℕ} (hm : 0 < m) (medFull medSub : Fin m → ℝ) :
    0 ≤ medianSupDiscrepancy hm medFull medSub :=
  le_trans (abs_nonneg _) (abs_sub_le_medianSupDiscrepancy hm medFull medSub ⟨0, hm⟩)

/-- Self-vanishing of `medianSupDiscrepancy`. -/
@[simp]
theorem medianSupDiscrepancy_self {m : ℕ} (hm : 0 < m) (medFull : Fin m → ℝ) :
    medianSupDiscrepancy hm medFull medFull = 0 := by
  rw [medianSupDiscrepancy_apply]
  simp only [sub_self, abs_zero]
  exact Finset.sup'_const _ (0 : ℝ)

/-- Symmetry of `medianSupDiscrepancy`. -/
theorem medianSupDiscrepancy_symm {m : ℕ} (hm : 0 < m) (medFull medSub : Fin m → ℝ) :
    medianSupDiscrepancy hm medFull medSub = medianSupDiscrepancy hm medSub medFull := by
  simp only [medianSupDiscrepancy_apply]
  congr 1
  ext t
  exact abs_sub_comm _ _

/-- `medianSupDiscrepancy` vanishes if and only if the two median curves agree at every grid
level. -/
theorem medianSupDiscrepancy_eq_zero_iff {m : ℕ} (hm : 0 < m) (medFull medSub : Fin m → ℝ) :
    medianSupDiscrepancy hm medFull medSub = 0 ↔ ∀ t : Fin m, medFull t = medSub t := by
  constructor
  · intro hzero t
    have hle : |medFull t - medSub t| ≤ 0 :=
      hzero ▸ abs_sub_le_medianSupDiscrepancy hm medFull medSub t
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  · intro heq
    refine le_antisymm ?_ (medianSupDiscrepancy_nonneg hm medFull medSub)
    exact Finset.sup'_le _ _ fun t _ ↦ by simp [heq t]

/-- Triangle inequality for `medianSupDiscrepancy`. -/
theorem medianSupDiscrepancy_triangle {m : ℕ} (hm : 0 < m) (f g h : Fin m → ℝ) :
    medianSupDiscrepancy hm f h ≤
      medianSupDiscrepancy hm f g + medianSupDiscrepancy hm g h := by
  refine Finset.sup'_le _ _ fun t _ ↦ ?_
  calc
    |f t - h t| ≤ |f t - g t| + |g t - h t| := abs_sub_le _ _ _
    _ ≤ medianSupDiscrepancy hm f g + medianSupDiscrepancy hm g h :=
      add_le_add (abs_sub_le_medianSupDiscrepancy hm f g t)
        (abs_sub_le_medianSupDiscrepancy hm g h t)

/-- Nonnegativity of `medianAbsDiscrepancy`. -/
theorem medianAbsDiscrepancy_nonneg {m : ℕ} (medFull medSub : Fin m → ℝ) :
    0 ≤ medianAbsDiscrepancy medFull medSub :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Self-vanishing of `medianAbsDiscrepancy`. -/
@[simp]
theorem medianAbsDiscrepancy_self {m : ℕ} (medFull : Fin m → ℝ) :
    medianAbsDiscrepancy medFull medFull = 0 := by
  rw [medianAbsDiscrepancy_apply]
  simp

/-- Symmetry of `medianAbsDiscrepancy`. -/
theorem medianAbsDiscrepancy_symm {m : ℕ} (medFull medSub : Fin m → ℝ) :
    medianAbsDiscrepancy medFull medSub = medianAbsDiscrepancy medSub medFull := by
  simp only [medianAbsDiscrepancy_apply]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ abs_sub_comm _ _

/-- `medianAbsDiscrepancy` vanishes if and only if the two median curves agree at every grid
level. -/
theorem medianAbsDiscrepancy_eq_zero_iff {m : ℕ} (medFull medSub : Fin m → ℝ) :
    medianAbsDiscrepancy medFull medSub = 0 ↔ ∀ t : Fin m, medFull t = medSub t := by
  by_cases hm : m = 0
  · subst hm
    simp [medianAbsDiscrepancy_apply]
  · have hpos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
    rw [medianAbsDiscrepancy_apply, mul_eq_zero, or_iff_right hpos.ne',
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
    simp [sub_eq_zero]

/-- Triangle inequality for `medianAbsDiscrepancy`. -/
theorem medianAbsDiscrepancy_triangle {m : ℕ} (f g h : Fin m → ℝ) :
    medianAbsDiscrepancy f h ≤ medianAbsDiscrepancy f g + medianAbsDiscrepancy g h := by
  simp only [medianAbsDiscrepancy_apply, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg m))
  exact Finset.sum_le_sum fun t _ ↦ abs_sub_le _ _ _

/-- Dominance of MD-L2 by the square of MD-Sup:
$\mathrm{MD\text{-}L2} \le (\mathrm{MD\text{-}Sup})^2$. -/
theorem medianL2Discrepancy_le_sq_medianSupDiscrepancy {m : ℕ} (hm : 0 < m)
    (medFull medSub : Fin m → ℝ) :
    medianL2Discrepancy medFull medSub ≤ (medianSupDiscrepancy hm medFull medSub) ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [medianL2Discrepancy_apply]
  have hsum :
      ∑ t : Fin m, (medFull t - medSub t) ^ 2 ≤
        (m : ℝ) * (medianSupDiscrepancy hm medFull medSub) ^ 2 := by
    calc
      ∑ t : Fin m, (medFull t - medSub t) ^ 2
          = ∑ t : Fin m, |medFull t - medSub t| ^ 2 := by simp only [sq_abs]
      _ ≤ ∑ _ : Fin m, (medianSupDiscrepancy hm medFull medSub) ^ 2 :=
          Finset.sum_le_sum fun t _ ↦
            pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_medianSupDiscrepancy hm medFull medSub t) 2
      _ = (m : ℝ) * (medianSupDiscrepancy hm medFull medSub) ^ 2 := by
          simp
  calc
    (m : ℝ)⁻¹ * ∑ t : Fin m, (medFull t - medSub t) ^ 2
        ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (medianSupDiscrepancy hm medFull medSub) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg m))
    _ = (medianSupDiscrepancy hm medFull medSub) ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]

/-- Dominance of MAD by MD-Sup:
$\mathrm{MAD} \le \mathrm{MD\text{-}Sup}$. -/
theorem medianAbsDiscrepancy_le_sup {m : ℕ} (hm : 0 < m) (medFull medSub : Fin m → ℝ) :
    medianAbsDiscrepancy medFull medSub ≤ medianSupDiscrepancy hm medFull medSub := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [medianAbsDiscrepancy_apply]
  have hsum :
      ∑ t : Fin m, |medFull t - medSub t| ≤
        (m : ℝ) * medianSupDiscrepancy hm medFull medSub := by
    calc
      ∑ t : Fin m, |medFull t - medSub t|
          ≤ ∑ _ : Fin m, medianSupDiscrepancy hm medFull medSub :=
            Finset.sum_le_sum fun t _ ↦ abs_sub_le_medianSupDiscrepancy hm medFull medSub t
      _ = (m : ℝ) * medianSupDiscrepancy hm medFull medSub := by simp
  calc
    (m : ℝ)⁻¹ * ∑ t : Fin m, |medFull t - medSub t|
        ≤ (m : ℝ)⁻¹ * ((m : ℝ) * medianSupDiscrepancy hm medFull medSub) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg m))
    _ = medianSupDiscrepancy hm medFull medSub := by
          rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]

/-- Cauchy--Schwarz bound linking MAD and MD-L2:
$\mathrm{MAD}^2 \le \mathrm{MD\text{-}L2}$. -/
theorem sq_medianAbsDiscrepancy_le_L2 {m : ℕ} (medFull medSub : Fin m → ℝ) :
    (medianAbsDiscrepancy medFull medSub) ^ 2 ≤ medianL2Discrepancy medFull medSub := by
  rw [medianAbsDiscrepancy_apply, medianL2Discrepancy_apply, mul_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun t ↦ |medFull t - medSub t|) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcs
  calc
    ((m : ℝ)⁻¹) ^ 2 * (∑ t : Fin m, |medFull t - medSub t|) ^ 2
        ≤ ((m : ℝ)⁻¹) ^ 2 * ((∑ t : Fin m, (medFull t - medSub t) ^ 2) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (m : ℝ)⁻¹ * ∑ t : Fin m, (medFull t - medSub t) ^ 2 := by
          by_cases hm : m = 0
          · subst hm
            simp
          · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
            field_simp

/-- Hölder-type interpolation
$\mathrm{MD\text{-}L2} \le \mathrm{MAD} \cdot \mathrm{MD\text{-}Sup}$. -/
theorem medianL2Discrepancy_le_medianAbsDiscrepancy_mul_sup {m : ℕ} (hm : 0 < m)
    (medFull medSub : Fin m → ℝ) :
    medianL2Discrepancy medFull medSub ≤
      medianAbsDiscrepancy medFull medSub * medianSupDiscrepancy hm medFull medSub := by
  rw [medianL2Discrepancy_apply, medianAbsDiscrepancy_apply, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg m))
  refine Finset.sum_le_sum fun t _ ↦ ?_
  calc
    (medFull t - medSub t) ^ 2 = |medFull t - medSub t| * |medFull t - medSub t| := by
      rw [← sq, sq_abs]
    _ ≤ |medFull t - medSub t| * medianSupDiscrepancy hm medFull medSub :=
      mul_le_mul_of_nonneg_left (abs_sub_le_medianSupDiscrepancy hm medFull medSub t)
        (abs_nonneg _)

/-- Nonnegativity of `medianRmsDiscrepancy`. -/
theorem medianRmsDiscrepancy_nonneg {m : ℕ} (medFull medSub : Fin m → ℝ) :
    0 ≤ medianRmsDiscrepancy medFull medSub :=
  Real.sqrt_nonneg _

/-- Self-vanishing of `medianRmsDiscrepancy`. -/
@[simp]
theorem medianRmsDiscrepancy_self {m : ℕ} (medFull : Fin m → ℝ) :
    medianRmsDiscrepancy medFull medFull = 0 := by
  rw [medianRmsDiscrepancy_apply, medianL2Discrepancy_self, Real.sqrt_zero]

/-- Symmetry of `medianRmsDiscrepancy`. -/
theorem medianRmsDiscrepancy_symm {m : ℕ} (medFull medSub : Fin m → ℝ) :
    medianRmsDiscrepancy medFull medSub = medianRmsDiscrepancy medSub medFull := by
  rw [medianRmsDiscrepancy_apply, medianL2Discrepancy_symm, medianRmsDiscrepancy_apply]

/-- `medianRmsDiscrepancy` vanishes if and only if the two median curves agree at every grid
level. -/
theorem medianRmsDiscrepancy_eq_zero_iff {m : ℕ} (medFull medSub : Fin m → ℝ) :
    medianRmsDiscrepancy medFull medSub = 0 ↔ ∀ t : Fin m, medFull t = medSub t := by
  rw [medianRmsDiscrepancy_apply, Real.sqrt_eq_zero (medianL2Discrepancy_nonneg medFull medSub),
    medianL2Discrepancy_eq_zero_iff]

/-- Squaring `medianRmsDiscrepancy` recovers `medianL2Discrepancy`. -/
theorem sq_medianRmsDiscrepancy {m : ℕ} (medFull medSub : Fin m → ℝ) :
    (medianRmsDiscrepancy medFull medSub) ^ 2 = medianL2Discrepancy medFull medSub :=
  Real.sq_sqrt (medianL2Discrepancy_nonneg medFull medSub)

/-- Dominance of MAD by the RMSE scale of MD-L2:
$\mathrm{MAD} \le \mathrm{MD\text{-}L2}_{\mathrm{RMS}}$. -/
theorem medianAbsDiscrepancy_le_rms {m : ℕ} (medFull medSub : Fin m → ℝ) :
    medianAbsDiscrepancy medFull medSub ≤ medianRmsDiscrepancy medFull medSub :=
  Real.le_sqrt_of_sq_le (sq_medianAbsDiscrepancy_le_L2 medFull medSub)

/-- Dominance of the RMSE scale of MD-L2 by MD-Sup:
$\mathrm{MD\text{-}L2}_{\mathrm{RMS}} \le \mathrm{MD\text{-}Sup}$. -/
theorem medianRmsDiscrepancy_le_sup {m : ℕ} (hm : 0 < m) (medFull medSub : Fin m → ℝ) :
    medianRmsDiscrepancy medFull medSub ≤ medianSupDiscrepancy hm medFull medSub :=
  (Real.sqrt_le_iff.mpr
    ⟨medianSupDiscrepancy_nonneg hm medFull medSub,
      medianL2Discrepancy_le_sq_medianSupDiscrepancy hm medFull medSub⟩)

/-- Triangle inequality for `medianRmsDiscrepancy`. -/
theorem medianRmsDiscrepancy_triangle {m : ℕ} (f g h : Fin m → ℝ) :
    medianRmsDiscrepancy f h ≤ medianRmsDiscrepancy f g + medianRmsDiscrepancy g h := by
  refine Real.sqrt_le_iff.mpr
    ⟨add_nonneg (medianRmsDiscrepancy_nonneg f g) (medianRmsDiscrepancy_nonneg g h), ?_⟩
  rw [add_sq, sq_medianRmsDiscrepancy, sq_medianRmsDiscrepancy]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun t ↦ f t - g t) (fun t ↦ g t - h t)
  have hcross :
      (m : ℝ)⁻¹ * ∑ t : Fin m, (f t - g t) * (g t - h t) ≤
        medianRmsDiscrepancy f g * medianRmsDiscrepancy g h := by
    rw [medianRmsDiscrepancy_apply, medianRmsDiscrepancy_apply, medianL2Discrepancy_apply,
      medianL2Discrepancy_apply, ← Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow]
    calc
      ((m : ℝ)⁻¹) ^ 2 * (∑ t : Fin m, (f t - g t) * (g t - h t)) ^ 2
          ≤ ((m : ℝ)⁻¹) ^ 2 *
              ((∑ t : Fin m, (f t - g t) ^ 2) * ∑ t : Fin m, (g t - h t) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((m : ℝ)⁻¹ * ∑ t : Fin m, (f t - g t) ^ 2) *
            ((m : ℝ)⁻¹ * ∑ t : Fin m, (g t - h t) ^ 2) := by ring
  have hexp :
      medianL2Discrepancy f h =
        medianL2Discrepancy f g + 2 * ((m : ℝ)⁻¹ * ∑ t : Fin m, (f t - g t) * (g t - h t)) +
          medianL2Discrepancy g h := by
    simp only [medianL2Discrepancy_apply]
    have hsum :
        ∑ t : Fin m, (f t - h t) ^ 2 =
          (∑ t : Fin m, (f t - g t) ^ 2) + 2 * (∑ t : Fin m, (f t - g t) * (g t - h t)) +
            ∑ t : Fin m, (g t - h t) ^ 2 := by
      simp_rw [show ∀ t : Fin m, (f t - h t) ^ 2 =
          (f t - g t) ^ 2 + 2 * ((f t - g t) * (g t - h t)) + (g t - h t) ^ 2 from
        fun t ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]
    ring
  linarith

/-- Upper bound characterization for `medianSupDiscrepancy`. -/
theorem medianSupDiscrepancy_le_iff {m : ℕ} (hm : 0 < m) (medFull medSub : Fin m → ℝ)
    (c : ℝ) :
    medianSupDiscrepancy hm medFull medSub ≤ c ↔
      ∀ t : Fin m, |medFull t - medSub t| ≤ c := by
  constructor
  · intro h t
    exact le_trans (abs_sub_le_medianSupDiscrepancy hm medFull medSub t) h
  · intro h
    exact Finset.sup'_le _ _ fun t _ ↦ h t

/-- Reverse cardinality bound $\mathrm{MD\text{-}Sup} \le m \cdot \mathrm{MAD}$. -/
theorem medianSupDiscrepancy_le_mul_medianAbsDiscrepancy {m : ℕ} (hm : 0 < m)
    (medFull medSub : Fin m → ℝ) :
    medianSupDiscrepancy hm medFull medSub ≤
      (m : ℝ) * medianAbsDiscrepancy medFull medSub := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [medianSupDiscrepancy_le_iff]
  intro t
  rw [medianAbsDiscrepancy_apply, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
  exact Finset.single_le_sum (fun s _ ↦ abs_nonneg (medFull s - medSub s)) (Finset.mem_univ t)

/-- Exact identity between `centralRegionWidthMeanDiscrepancy` and `medianAbsDiscrepancy`. -/
theorem centralRegionWidthMeanDiscrepancy_eq_medianAbsDiscrepancy {m : ℕ}
    (widthFull widthSub : Fin m → ℝ) :
    centralRegionWidthMeanDiscrepancy widthFull widthSub =
      medianAbsDiscrepancy widthFull widthSub := by rfl

/-- Exact identity between `centralRegionWidthSupDiscrepancy` and `medianSupDiscrepancy`. -/
theorem centralRegionWidthSupDiscrepancy_eq_medianSupDiscrepancy {m : ℕ} (hm : 0 < m)
    (widthFull widthSub : Fin m → ℝ) :
    centralRegionWidthSupDiscrepancy hm widthFull widthSub =
      medianSupDiscrepancy hm widthFull widthSub := by rfl

/-- Nonnegativity of `centralRegionWidthMeanDiscrepancy`. -/
theorem centralRegionWidthMeanDiscrepancy_nonneg {m : ℕ} (widthFull widthSub : Fin m → ℝ) :
    0 ≤ centralRegionWidthMeanDiscrepancy widthFull widthSub :=
  medianAbsDiscrepancy_nonneg widthFull widthSub

/-- Self-vanishing of `centralRegionWidthMeanDiscrepancy`. -/
@[simp]
theorem centralRegionWidthMeanDiscrepancy_self {m : ℕ} (widthFull : Fin m → ℝ) :
    centralRegionWidthMeanDiscrepancy widthFull widthFull = 0 :=
  medianAbsDiscrepancy_self widthFull

/-- Symmetry of `centralRegionWidthMeanDiscrepancy`. -/
theorem centralRegionWidthMeanDiscrepancy_symm {m : ℕ} (widthFull widthSub : Fin m → ℝ) :
    centralRegionWidthMeanDiscrepancy widthFull widthSub =
      centralRegionWidthMeanDiscrepancy widthSub widthFull :=
  medianAbsDiscrepancy_symm widthFull widthSub

/-- `centralRegionWidthMeanDiscrepancy` vanishes if and only if the two central region width
profiles agree at every grid level. -/
theorem centralRegionWidthMeanDiscrepancy_eq_zero_iff {m : ℕ} (widthFull widthSub : Fin m → ℝ) :
    centralRegionWidthMeanDiscrepancy widthFull widthSub = 0 ↔
      ∀ t : Fin m, widthFull t = widthSub t :=
  medianAbsDiscrepancy_eq_zero_iff widthFull widthSub

/-- Pointwise domination by `centralRegionWidthSupDiscrepancy`. -/
theorem abs_sub_le_centralRegionWidthSupDiscrepancy {m : ℕ} (hm : 0 < m)
    (widthFull widthSub : Fin m → ℝ) (t : Fin m) :
    |widthFull t - widthSub t| ≤ centralRegionWidthSupDiscrepancy hm widthFull widthSub :=
  abs_sub_le_medianSupDiscrepancy hm widthFull widthSub t

/-- Nonnegativity of `centralRegionWidthSupDiscrepancy`. -/
theorem centralRegionWidthSupDiscrepancy_nonneg {m : ℕ} (hm : 0 < m)
    (widthFull widthSub : Fin m → ℝ) :
    0 ≤ centralRegionWidthSupDiscrepancy hm widthFull widthSub :=
  medianSupDiscrepancy_nonneg hm widthFull widthSub

/-- Self-vanishing of `centralRegionWidthSupDiscrepancy`. -/
@[simp]
theorem centralRegionWidthSupDiscrepancy_self {m : ℕ} (hm : 0 < m) (widthFull : Fin m → ℝ) :
    centralRegionWidthSupDiscrepancy hm widthFull widthFull = 0 :=
  medianSupDiscrepancy_self hm widthFull

/-- Symmetry of `centralRegionWidthSupDiscrepancy`. -/
theorem centralRegionWidthSupDiscrepancy_symm {m : ℕ} (hm : 0 < m)
    (widthFull widthSub : Fin m → ℝ) :
    centralRegionWidthSupDiscrepancy hm widthFull widthSub =
      centralRegionWidthSupDiscrepancy hm widthSub widthFull :=
  medianSupDiscrepancy_symm hm widthFull widthSub

/-- `centralRegionWidthSupDiscrepancy` vanishes if and only if the two central region width
profiles agree at every grid level. -/
theorem centralRegionWidthSupDiscrepancy_eq_zero_iff {m : ℕ} (hm : 0 < m)
    (widthFull widthSub : Fin m → ℝ) :
    centralRegionWidthSupDiscrepancy hm widthFull widthSub = 0 ↔
      ∀ t : Fin m, widthFull t = widthSub t :=
  medianSupDiscrepancy_eq_zero_iff hm widthFull widthSub

/-- Dominance of CRD-Mean by CRD-Sup:
$\mathrm{CRD\text{-}Mean} \le \mathrm{CRD\text{-}Sup}$. -/
theorem centralRegionWidthMeanDiscrepancy_le_sup {m : ℕ} (hm : 0 < m)
    (widthFull widthSub : Fin m → ℝ) :
    centralRegionWidthMeanDiscrepancy widthFull widthSub ≤
      centralRegionWidthSupDiscrepancy hm widthFull widthSub :=
  medianAbsDiscrepancy_le_sup hm widthFull widthSub

/-- Nonnegativity of the central inclusion proportion (`0 ≤ CIP`). -/
theorem centralInclusionProportion_nonneg {k : ℕ} (inCentralRegion : Fin k → Prop)
    [DecidablePred inCentralRegion] :
    0 ≤ centralInclusionProportion inCentralRegion :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg _)

/-- Upper unit bound for the central inclusion proportion (`CIP ≤ 1`). -/
theorem centralInclusionProportion_le_one {k : ℕ} (inCentralRegion : Fin k → Prop)
    [DecidablePred inCentralRegion] :
    centralInclusionProportion inCentralRegion ≤ 1 := by
  rw [centralInclusionProportion_apply]
  have hcard : ((Finset.univ.filter inCentralRegion).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin k)) inCentralRegion).trans_eq
      (Finset.card_fin k)
  exact inv_mul_le_one_of_le₀ hcard (Nat.cast_nonneg k)

/-- Combined `[0, 1]` range bounds for the central inclusion proportion. -/
theorem centralInclusionProportion_bounds {k : ℕ} (inCentralRegion : Fin k → Prop)
    [DecidablePred inCentralRegion] :
    0 ≤ centralInclusionProportion inCentralRegion ∧
      centralInclusionProportion inCentralRegion ≤ 1 :=
  ⟨centralInclusionProportion_nonneg inCentralRegion,
    centralInclusionProportion_le_one inCentralRegion⟩

/-- Monotonicity of `centralInclusionProportion` with respect to pointwise inclusion of central
region predicates. -/
theorem centralInclusionProportion_mono {k : ℕ} {P Q : Fin k → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ i : Fin k, P i → Q i) :
    centralInclusionProportion P ≤ centralInclusionProportion Q := by
  simp only [centralInclusionProportion_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg k))
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right Finset.univ fun i _ ↦ hPQ i)

/-- If all curves in a nonempty subsample lie inside the central region, `CIP = 1`. -/
theorem centralInclusionProportion_univ {k : ℕ} (hk : 0 < k) :
    centralInclusionProportion (fun _ ↦ True : Fin k → Prop) = 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp [centralInclusionProportion_apply, inv_mul_cancel₀ hk_ne]

/-- If no curves lie inside the central region, `CIP = 0`. -/
@[simp]
theorem centralInclusionProportion_false (k : ℕ) :
    centralInclusionProportion (fun _ ↦ False : Fin k → Prop) = 0 := by
  simp [centralInclusionProportion_apply]

/-- For a nonempty subsample, `CIP = 0` if and only if no subsample curve lies in the central
region. -/
theorem centralInclusionProportion_eq_zero_iff {k : ℕ} (hk : 0 < k)
    (inCentralRegion : Fin k → Prop) [DecidablePred inCentralRegion] :
    centralInclusionProportion inCentralRegion = 0 ↔ ∀ i : Fin k, ¬inCentralRegion i := by
  have hpos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hk)
  rw [centralInclusionProportion_apply, mul_eq_zero, or_iff_right hpos.ne', Nat.cast_eq_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- For a nonempty subsample, `CIP = 1` if and only if every subsample curve lies in the central
region. -/
theorem centralInclusionProportion_eq_one_iff {k : ℕ} (hk : 0 < k)
    (inCentralRegion : Fin k → Prop) [DecidablePred inCentralRegion] :
    centralInclusionProportion inCentralRegion = 1 ↔ ∀ i : Fin k, inCentralRegion i := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [centralInclusionProportion_apply, ← inv_mul_cancel₀ hk_ne,
    mul_right_inj' (inv_ne_zero hk_ne), Nat.cast_inj]
  constructor
  · intro hcard
    have hsub : Finset.univ.filter inCentralRegion = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa using hcard.ge)
    intro i
    have hi : i ∈ Finset.univ.filter inCentralRegion := hsub.symm ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  · intro hall
    have hsub : Finset.univ.filter inCentralRegion = Finset.univ :=
      Finset.filter_eq_self.mpr fun i _ ↦ hall i
    rw [hsub, Finset.card_univ, Fintype.card_fin]

/-- Pointwise separation between two curves lying inside the 50% central region band
`[lower, upper]` is bounded by the band width `upper t - lower t`. -/
theorem abs_sub_le_width_of_inCentralRegionBand {m : ℕ} {lower upper f g : Fin m → ℝ}
    (hf : inCentralRegionBand lower upper f) (hg : inCentralRegionBand lower upper g)
    (t : Fin m) : |f t - g t| ≤ upper t - lower t := by
  obtain ⟨hf_lo, hf_hi⟩ := hf t
  obtain ⟨hg_lo, hg_hi⟩ := hg t
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Concrete benchmark witness on `Fin 2`: when one of two curves lies inside the band `[-1, 1]`
and the other lies outside, the central inclusion proportion is `1 / 2`. -/
theorem centralInclusionProportion_finTwo_half
    [DecidablePred (fun i : Fin 2 ↦
      inCentralRegionBand (m := 2) (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))
        (![fun _ ↦ (0 : ℝ), fun _ ↦ (2 : ℝ)] i))] :
    centralInclusionProportion
      (fun i : Fin 2 ↦ inCentralRegionBand (m := 2) (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))
        (![fun _ ↦ (0 : ℝ), fun _ ↦ (2 : ℝ)] i)) = 1 / 2 := by
  have h0 : inCentralRegionBand (m := 2) (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ (0 : ℝ)) :=
    fun _ ↦ ⟨by norm_num, by norm_num⟩
  have h1 : ¬ inCentralRegionBand (m := 2) (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ (2 : ℝ)) := by
    intro h
    have hle := (h 0).2
    norm_num at hle
  have hfilter :
      Finset.univ.filter (fun i : Fin 2 ↦
        inCentralRegionBand (m := 2) (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))
          (![fun _ ↦ (0 : ℝ), fun _ ↦ (2 : ℝ)] i)) = {0} := by
    rw [Finset.ext_iff, Fin.forall_fin_two]
    simp [h0, h1]
  rw [centralInclusionProportion_apply, hfilter, Finset.card_singleton]
  norm_num

end FunctionalBoxplotMetrics

end Papers.arxiv_2601_20812
