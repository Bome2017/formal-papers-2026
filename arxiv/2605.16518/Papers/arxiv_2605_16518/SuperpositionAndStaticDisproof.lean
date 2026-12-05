module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Cañas, Daniel A. Bonilla, J.
   Bernal, A. Martín-Ruiz, "Exact classical emergence from high-energy quantum superpositions",
   arXiv:2605.16518 (v1), https://arxiv.org/abs/2605.16518, DOI:
   https://doi.org/10.1016/j.physleta.2026.131810. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16518.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2605_16518.EquiprobableSuperposition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Static Superpositions and Case-2 Refutations (`arxiv-2605.16518`, Sec. 5)

Formalization of Section 5 of Cañas–Bonilla–Bernal–Martín-Ruiz (`arXiv:2605.16518v1`): exact
closed form of the manuscript's static equiprobable superposition density (Eq. 578 and
Eq. 595–603), pointwise convergence of `paperSuperpositionPDF` to `1 / L` via cancelling errors
alongside its Case-2 refutations (`paperSuperpositionSignedInner → -1 < 0` and
`∫₀^L paperSuperpositionPDF dx → 3 ≠ 1`), and the unit-normalized repaired Fejér density
`correctedSuperpositionPDF` together with its pointwise and local-average collapse to `0 ≠ 1 / L`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2605_16518

open Real Filter Topology MeasureTheory intervalIntegral

/-! ### Section 5: Static Probability Density Identities and Case-2 Refutations (Eq. 578,
  595–603) -/

/-- Exact identity between `paperQPDNosum` (Eq. 578) and `paperSuperpositionPDF` (Eq. 595–603)
on `(0, L)`. -/
theorem paperQPDNosum_eq_paperSuperpositionPDF {L x : ℝ} (hL : 0 < L) (hx : x ∈ Set.Ioo 0 L)
    (Delta : ℕ) :
    paperQPDNosum L Delta x = paperSuperpositionPDF L Delta x := by
  have hsin_ne : Real.sin (Real.pi * x / (2 * L)) ≠ 0 := (sin_half_angle_pos hL hx).ne'
  rw [paperQPDNosum_def, paperSuperpositionPDF_def, classicalDensity_of_mem_Ioo hx.1 hx.2,
    heaviside_box_eq_one hx.1 hx.2, one_div]
  have hsum :
      ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
          ((2 * (Delta : ℝ) - (alpha : ℝ) + 1) * iswOffDiagAsympLimitPaper L alpha x) =
        (2 / L) * fejerCosineSum (2 * Delta) (Real.pi * x / L) := by
    rw [fejerCosineSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun alpha _ ↦ ?_
    rw [iswOffDiagAsympLimitPaper_def, mul_assoc _ (heaviside x),
      heaviside_box_eq_one hx.1 hx.2, mul_one]
    push_cast
    ring
  rw [hsum]
  have hfejer := fejerCosineSum_eq (y := Real.pi * x / L)
    (by simpa [show Real.pi * x / L / 2 = Real.pi * x / (2 * L) by ring] using hsin_ne)
    (2 * Delta)
  have hinner_eq :
      L⁻¹ + (2 / (2 * (Delta : ℝ) + 1)) * ((2 / L) * fejerCosineSum (2 * Delta) (Real.pi * x / L)) =
        L⁻¹ * paperSuperpositionSignedInner L Delta x := by
    rw [hfejer, paperSuperpositionSignedInner_def]
    have hdiv2 : Real.pi * x / L / 2 = Real.pi * x / (2 * L) := by ring
    have harg1 : (((2 * Delta : ℕ) : ℝ) + 1) * (Real.pi * x / L) =
        Real.pi * (2 * (Delta : ℝ) + 1) * x / L := by push_cast; ring
    rw [hdiv2, harg1]
    have hden : (2 * (Delta : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hL.ne', hsin_ne, hden]
    ring
  rw [hinner_eq, abs_mul, abs_of_pos (inv_pos.mpr hL)]

/-- Fejér-kernel representation `2 K_Δ - 1` of `paperSuperpositionSignedInner` on `(0, L)`. -/
theorem paperSuperpositionSignedInner_eq {L x : ℝ} (hL : 0 < L) (hx : x ∈ Set.Ioo 0 L)
    (Delta : ℕ) :
    paperSuperpositionSignedInner L Delta x =
      -1 + 2 * ((Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L) /
        Real.sin (Real.pi * x / (2 * L))) ^ 2 / (2 * (Delta : ℝ) + 1)) := by
  have hsin_ne : Real.sin (Real.pi * x / (2 * L)) ≠ 0 := (sin_half_angle_pos hL hx).ne'
  have hfejer := fejerKernel_identity (y := Real.pi * x / L)
    (by simpa [show Real.pi * x / L / 2 = Real.pi * x / (2 * L) by ring] using hsin_ne) Delta
  have harg : (((Delta : ℝ) + 1 / 2) * (Real.pi * x / L)) =
      ((Delta : ℝ) + 1 / 2) * Real.pi * x / L := by ring
  have hdiv2 : Real.pi * x / L / 2 = Real.pi * x / (2 * L) := by ring
  rw [harg, hdiv2] at hfejer
  rw [← hfejer, fejerCosineSum_eq (y := Real.pi * x / L) (by rw [hdiv2]; exact hsin_ne) (2 * Delta),
    paperSuperpositionSignedInner_def, hdiv2]
  have harg2 : (((2 * Delta : ℕ) : ℝ) + 1) * (Real.pi * x / L) =
      Real.pi * (2 * (Delta : ℝ) + 1) * x / L := by push_cast; ring
  rw [harg2]
  have hden : (2 * (Delta : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hsin_ne, hden]
  ring

private lemma tendsto_fejerKernel_zero {L x : ℝ} (hL : 0 < L) (hx : x ∈ Set.Ioo 0 L) :
    Tendsto
      (fun Delta : ℕ ↦
        (Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L) /
          Real.sin (Real.pi * x / (2 * L))) ^ 2 / (2 * (Delta : ℝ) + 1))
      atTop (𝓝 0) := by
  have hsin_pos : 0 < Real.sin (Real.pi * x / (2 * L)) := sin_half_angle_pos hL hx
  have hbound :
      Tendsto
        (fun Delta : ℕ ↦
          (1 / Real.sin (Real.pi * x / (2 * L)) ^ 2) / (2 * (Delta : ℝ) + 1))
        atTop (𝓝 0) := by
    have hden : Tendsto (fun Delta : ℕ ↦ 2 * (Delta : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden
  refine squeeze_zero ?_ ?_ hbound
  · intro Delta
    positivity
  · intro Delta
    have hsq :
        (Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L) /
          Real.sin (Real.pi * x / (2 * L))) ^ 2 ≤
          1 / Real.sin (Real.pi * x / (2 * L)) ^ 2 := by
      rw [div_pow, one_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : |Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L)| ≤ 1 := Real.abs_sin_le_one _
      nlinarith [sq_abs (Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L)),
        abs_nonneg (Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L))]
    exact div_le_div_of_nonneg_right hsq (by positivity)

/-- Disproof of positivity inside `|·|` in Eq. (578) and Eq. (595)-(603): the signed inner
expression converges pointwise to `-1` (so the signed density converges to `-1 / L < 0`). -/
theorem tendsto_paperSuperpositionSignedInner_neg_one {L x : ℝ} (hL : 0 < L)
    (hx : x ∈ Set.Ioo 0 L) :
    Tendsto (fun Delta : ℕ ↦ paperSuperpositionSignedInner L Delta x) atTop (𝓝 (-1)) := by
  have hcongr :
      (fun Delta : ℕ ↦ paperSuperpositionSignedInner L Delta x) =
        fun Delta : ℕ ↦
          -1 + 2 * ((Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L) /
            Real.sin (Real.pi * x / (2 * L))) ^ 2 / (2 * (Delta : ℝ) + 1)) := by
    funext Delta
    exact paperSuperpositionSignedInner_eq hL hx Delta
  rw [hcongr]
  simpa using tendsto_const_nhds.add ((tendsto_fejerKernel_zero hL hx).const_mul 2)

/-- For every `x ∈ (0, L)`, `paperSuperpositionSignedInner L Delta x` is eventually strictly
negative, refuting nonnegativity of the signed density inside `|·|` in Eq. (578) and (599). -/
theorem paperSuperpositionSignedInner_eventually_neg {L x : ℝ} (hL : 0 < L)
    (hx : x ∈ Set.Ioo 0 L) :
    ∀ᶠ Delta : ℕ in atTop, paperSuperpositionSignedInner L Delta x < 0 :=
  (tendsto_paperSuperpositionSignedInner_neg_one hL hx).eventually (Iio_mem_nhds (by norm_num))

/-- Pointwise convergence of `paperSuperpositionPDF L Delta x` to `classicalDensity L x = 1 / L`
on `(0, L)` as `Delta → ∞`.

Mathematically, Eq. (595)–(603) reaches `1 / L` pointwise on `(0, L)` solely through two
cancelling errors: the spurious factor of `2` in the asymptotic interference envelope Eq. (511)
causes the signed inner density to converge to `2 K_Δ(x) - 1 → -1` rather than `K_Δ(x) → 0`,
and the unphysical absolute value `|·|` turns `-1` into `|-1| = 1` at the cost of violating
probability conservation (`∫₀^L paperSuperpositionPDF L Delta x dx → 3 ≠ 1`). -/
theorem tendsto_paperSuperpositionPDF_classicalDensity {L x : ℝ} (hL : 0 < L)
    (hx : x ∈ Set.Ioo 0 L) :
    Tendsto (fun Delta : ℕ ↦ paperSuperpositionPDF L Delta x) atTop (𝓝 (classicalDensity L x)) := by
  have hrew :
      (fun Delta : ℕ ↦ paperSuperpositionPDF L Delta x) =
        fun Delta : ℕ ↦ (1 / L) * |paperSuperpositionSignedInner L Delta x| := by
    funext Delta
    rw [paperSuperpositionPDF_def, heaviside_box_eq_one hx.1 hx.2, one_div]
  rw [hrew, classicalDensity_of_mem_Ioo hx.1 hx.2]
  have habs :
      Tendsto (fun Delta : ℕ ↦ |paperSuperpositionSignedInner L Delta x|) atTop (𝓝 |-1|) :=
    (continuous_abs.tendsto (-1)).comp (tendsto_paperSuperpositionSignedInner_neg_one hL hx)
  rw [abs_neg, abs_one] at habs
  simpa using habs.const_mul (1 / L)

/-- Closed form of `correctedSuperpositionPDF` on `(0, L)` as the normalized Fejér kernel. -/
theorem correctedSuperpositionPDF_eq {L x : ℝ} (hL : 0 < L) (hx : x ∈ Set.Ioo 0 L) (Delta : ℕ) :
    correctedSuperpositionPDF L Delta x =
      (1 / (L * (2 * (Delta : ℝ) + 1))) *
        (Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L) /
          Real.sin (Real.pi * x / (2 * L))) ^ 2 := by
  have hsin_ne : Real.sin (Real.pi * x / (2 * L)) ≠ 0 := (sin_half_angle_pos hL hx).ne'
  rw [correctedSuperpositionPDF_def, classicalDensity_of_mem_Ioo hx.1 hx.2]
  have hsum :
      ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
          ((2 * (Delta : ℝ) - (alpha : ℝ) + 1) * iswOffDiagAsympLimitTrue L alpha x) =
        (1 / L) * fejerCosineSum (2 * Delta) (Real.pi * x / L) := by
    rw [fejerCosineSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun alpha _ ↦ ?_
    rw [iswOffDiagAsympLimitTrue_def, mul_assoc _ (heaviside x),
      heaviside_box_eq_one hx.1 hx.2, mul_one]
    push_cast
    ring
  rw [hsum]
  have hfejer := fejerKernel_identity (y := Real.pi * x / L)
    (by simpa [show Real.pi * x / L / 2 = Real.pi * x / (2 * L) by ring] using hsin_ne) Delta
  have harg : (((Delta : ℝ) + 1 / 2) * (Real.pi * x / L)) =
      ((Delta : ℝ) + 1 / 2) * Real.pi * x / L := by ring
  have hdiv2 : Real.pi * x / L / 2 = Real.pi * x / (2 * L) := by ring
  rw [harg, hdiv2] at hfejer
  calc 1 / L + (2 / (2 * (Delta : ℝ) +
    1)) * ((1 / L) * fejerCosineSum (2 * Delta) (Real.pi * x / L))
      = (1 / L) * (1 + (2 / (2 * (Delta : ℝ) +
        1)) * fejerCosineSum (2 * Delta) (Real.pi * x / L)) := by
        ring
    _ = (1 / L) * ((Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L) /
          Real.sin (Real.pi * x / (2 * L))) ^ 2 / (2 * (Delta : ℝ) + 1)) := by
        rw [hfejer]
    _ = (1 / (L * (2 * (Delta : ℝ) + 1))) *
          (Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L) /
            Real.sin (Real.pi * x / (2 * L))) ^ 2 := by
        simp only [div_eq_mul_inv, mul_inv]
        ring

/-- Nonnegativity of `correctedSuperpositionPDF L Delta x` for all `x : ℝ` when `0 < L`. -/
theorem correctedSuperpositionPDF_nonneg {L : ℝ} (hL : 0 < L) (Delta : ℕ) (x : ℝ) :
    0 ≤ correctedSuperpositionPDF L Delta x := by
  by_cases hx : x ∈ Set.Ioo 0 L
  · rw [correctedSuperpositionPDF_eq hL hx Delta]
    positivity
  · have hout : x ≤ 0 ∨ L ≤ x := by
      rcases le_or_gt x 0 with hx0 | hx0
      · exact Or.inl hx0
      · exact Or.inr (not_lt.mp fun hxL ↦ hx ⟨hx0, hxL⟩)
    rw [correctedSuperpositionPDF_def, classicalDensity_def, mul_assoc,
      heaviside_box_eq_zero_of_le hout, mul_zero, zero_add]
    have hzero :
        ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
            ((2 * (Delta : ℝ) - (alpha : ℝ) + 1) * iswOffDiagAsympLimitTrue L alpha x) = 0 := by
      refine Finset.sum_eq_zero fun alpha _ ↦ ?_
      rw [iswOffDiagAsympLimitTrue_def, mul_assoc _ (heaviside x),
        heaviside_box_eq_zero_of_le hout, mul_zero, mul_zero]
    rw [hzero, mul_zero]

/-- Unit normalization `∫₀^L correctedSuperpositionPDF L Delta x dx = 1` for all `Delta : ℕ`. -/
theorem correctedSuperpositionPDF_integral_eq_one {L : ℝ} (hL : 0 < L) (Delta : ℕ) :
    ∫ x in (0 : ℝ)..L, correctedSuperpositionPDF L Delta x = 1 := by
  let smooth : ℝ → ℝ := fun x ↦
    1 / L + (2 / (2 * (Delta : ℝ) + 1)) *
      ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
        (2 * (Delta : ℝ) - (alpha : ℝ) + 1) * ((1 / L) * Real.cos (Real.pi * (alpha : ℝ) * x / L))
  have hcongr :
      ∫ x in (0 : ℝ)..L, correctedSuperpositionPDF L Delta x =
        ∫ x in (0 : ℝ)..L, smooth x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)),
      compl_mem_ae_iff.2 (measure_singleton L)] with x hx0 hxL hmem
    rw [Set.uIoc_of_le hL.le] at hmem
    have hx_pos : 0 < x := lt_of_le_of_ne' hmem.1.le (by simpa using hx0)
    have hx_lt : x < L := lt_of_le_of_ne hmem.2 (by simpa using hxL)
    rw [correctedSuperpositionPDF_def, classicalDensity_of_mem_Ioo hx_pos hx_lt]
    dsimp only [smooth]
    congr 2
    refine Finset.sum_congr rfl fun alpha _ ↦ ?_
    rw [iswOffDiagAsympLimitTrue_def, mul_assoc _ (heaviside x),
      heaviside_box_eq_one hx_pos hx_lt, mul_one]
  have hint_term : ∀ alpha : ℕ,
      IntervalIntegrable
        (fun x ↦ (2 * (Delta : ℝ) - (alpha : ℝ) + 1) *
          ((1 / L) * Real.cos (Real.pi * (alpha : ℝ) * x / L)))
        volume 0 L :=
    fun alpha ↦ (by fun_prop : Continuous _).intervalIntegrable 0 L
  have hsum_int :
      IntervalIntegrable
        (fun x ↦ (2 / (2 * (Delta : ℝ) + 1)) * ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
          (2 * (Delta : ℝ) - (alpha : ℝ) + 1) *
            ((1 / L) * Real.cos (Real.pi * (alpha : ℝ) * x / L)))
        volume 0 L :=
    (intervalIntegrable_finset_sum _ fun alpha _ ↦ hint_term alpha).const_mul _
  rw [hcongr]
  dsimp only [smooth]
  rw [intervalIntegral.integral_add intervalIntegrable_const hsum_int,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one_div_cancel hL.ne',
    intervalIntegral.integral_const_mul,
    intervalIntegral_finset_sum _ fun alpha _ ↦ hint_term alpha]
  have hzero :
      ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
        ∫ x in (0 : ℝ)..L,
          (2 * (Delta : ℝ) - (alpha : ℝ) + 1) *
            ((1 / L) * Real.cos (Real.pi * (alpha : ℝ) * x / L)) = 0 := by
    refine Finset.sum_eq_zero fun alpha ha ↦ ?_
    rw [Finset.mem_Icc] at ha
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hcos : ∫ x in (0 : ℝ)..L, Real.cos (Real.pi * (alpha : ℝ) * x / L) = 0 := by
      have hrew :
          ∫ x in (0 : ℝ)..L, Real.cos (Real.pi * (alpha : ℝ) * x / L) =
            ∫ x in (0 : ℝ)..L, Real.cos ((alpha : ℝ) * Real.pi * x / L) :=
        intervalIntegral.integral_congr fun x _ ↦ by ring_nf
      rw [hrew, integral_cos_nat_mul_pi_div_eq_zero hL ha.1]
    rw [hcos, mul_zero, mul_zero]
  rw [hzero, mul_zero, add_zero]

private lemma abs_sub_one_eq_add_one_sub_two_min (t : ℝ) :
    |t - 1| = t + 1 - 2 * min t 1 := by
  cases le_total t 1 with
  | inl h =>
    rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
    ring
  | inr h =>
    rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
    ring

/-- Case-2 refutation of unit normalization for Eq. (595)-(603):
`∫₀^L paperSuperpositionPDF L Delta x dx → 3 ≠ 1` as `Delta → ∞`. -/
theorem tendsto_paperSuperpositionPDF_integral_three {L : ℝ} (hL : 0 < L) :
    Tendsto (fun Delta : ℕ ↦ ∫ x in (0 : ℝ)..L, paperSuperpositionPDF L Delta x) atTop (𝓝 3) := by
  let K : ℕ → ℝ → ℝ := fun Delta x ↦
    (Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L) /
      Real.sin (Real.pi * x / (2 * L))) ^ 2 / (2 * (Delta : ℝ) + 1)
  let tail : ℕ → ℝ → ℝ := fun Delta x ↦ (2 / L) * min (2 * K Delta x) 1
  have hK_meas : ∀ Delta : ℕ, Measurable (K Delta) := by
    intro Delta
    dsimp only [K]
    fun_prop
  have htail_meas : ∀ Delta : ℕ, Measurable (tail Delta) := by
    intro Delta
    dsimp only [tail]
    exact ((hK_meas Delta).const_mul 2 |>.min measurable_const).const_mul (2 / L)
  have htail_bound : ∀ (Delta : ℕ) (x : ℝ), ‖tail Delta x‖ ≤ 2 / L := by
    intro Delta x
    have hK_nonneg : 0 ≤ K Delta x := by dsimp [K]; positivity
    have hmin_nonneg : 0 ≤ min (2 * K Delta x) 1 := le_min (by linarith) zero_le_one
    have hmin_le : min (2 * K Delta x) 1 ≤ 1 := min_le_right _ _
    dsimp only [tail]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hmin_nonneg)]
    nlinarith [div_pos (two_pos : (0 : ℝ) < 2) hL]
  have hbound_int : Integrable (fun _ : ℝ ↦ 2 / L) (volume.restrict (Set.Ioc 0 L)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have htail_int : ∀ Delta : ℕ, IntervalIntegrable (tail Delta) volume 0 L := by
    intro Delta
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact hbound_int.mono' (htail_meas Delta).aestronglyMeasurable
      (Eventually.of_forall (htail_bound Delta))
  have htail_lim :
      ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 L)),
        Tendsto (fun Delta : ℕ ↦ tail Delta x) atTop (𝓝 0) := by
    have hmem : ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 L)), x ∈ Set.Ioc (0 : ℝ) L :=
      ae_restrict_mem measurableSet_Ioc
    have hneL : ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 L)), x ≠ L :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton L))
    filter_upwards [hmem, hneL] with x hx hneL
    have hx_oo : x ∈ Set.Ioo 0 L := ⟨hx.1, lt_of_le_of_ne hx.2 hneL⟩
    have hK_lim : Tendsto (fun Delta : ℕ ↦ K Delta x) atTop (𝓝 0) :=
      tendsto_fejerKernel_zero hL hx_oo
    have hmin_lim : Tendsto (fun Delta : ℕ ↦ min (2 * K Delta x) 1) atTop (𝓝 (min (2 * 0) 1)) :=
      (hK_lim.const_mul 2).min tendsto_const_nhds
    simpa [tail, mul_zero, min_eq_left zero_le_one] using hmin_lim.const_mul (2 / L)
  have htail_tendsto :
      Tendsto (fun Delta : ℕ ↦ ∫ x in (0 : ℝ)..L, tail Delta x) atTop (𝓝 0) := by
    have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ 2 / L)
      (fun Delta ↦ (htail_meas Delta).aestronglyMeasurable) hbound_int
      (fun Delta ↦ Eventually.of_forall (htail_bound Delta)) htail_lim
    simp only [MeasureTheory.integral_zero] at hdom
    refine hdom.congr fun Delta ↦ ?_
    rw [intervalIntegral.integral_of_le hL.le]
  have hcorr_int : ∀ Delta : ℕ,
    IntervalIntegrable (correctedSuperpositionPDF L Delta) volume 0 L := by
    intro Delta
    have hcongr_int :
        IntervalIntegrable
          (fun x ↦ (1 / (2 * (Delta : ℝ) + 1)) * (2 * (Delta : ℝ) + 1) * 0 +
            (1 / L + (2 / (2 * (Delta : ℝ) + 1)) *
              ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
                (2 * (Delta : ℝ) - (alpha : ℝ) + 1) *
                  ((1 / L) * Real.cos (Real.pi * (alpha : ℝ) * x / L))))
          volume 0 L := by
      exact (by fun_prop : Continuous _).intervalIntegrable 0 L
    refine hcongr_int.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff'
      (by simp [Set.uIoc_of_le hL.le] : MeasurableSet (Set.uIoc 0 L))]
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)),
      compl_mem_ae_iff.2 (measure_singleton L)] with x hx0 hxL hmem
    rw [Set.uIoc_of_le hL.le] at hmem
    have hx_pos : 0 < x := lt_of_le_of_ne' hmem.1.le (by simpa using hx0)
    have hx_lt : x < L := lt_of_le_of_ne hmem.2 (by simpa using hxL)
    rw [correctedSuperpositionPDF_def, classicalDensity_of_mem_Ioo hx_pos hx_lt, mul_zero, zero_add]
    congr 2
    refine Finset.sum_congr rfl fun alpha _ ↦ ?_
    rw [iswOffDiagAsympLimitTrue_def, mul_assoc _ (heaviside x),
      heaviside_box_eq_one hx_pos hx_lt, mul_one]
  have hid : ∀ Delta : ℕ,
      ∫ x in (0 : ℝ)..L, paperSuperpositionPDF L Delta x =
        3 - ∫ x in (0 : ℝ)..L, tail Delta x := by
    intro Delta
    have hcongr :
        ∫ x in (0 : ℝ)..L, paperSuperpositionPDF L Delta x =
          ∫ x in (0 : ℝ)..L,
            (2 * correctedSuperpositionPDF L Delta x + 1 / L - tail Delta x) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)),
        compl_mem_ae_iff.2 (measure_singleton L)] with x hx0 hxL hmem
      rw [Set.uIoc_of_le hL.le] at hmem
      have hx_pos : 0 < x := lt_of_le_of_ne' hmem.1.le (by simpa using hx0)
      have hx_lt : x < L := lt_of_le_of_ne hmem.2 (by simpa using hxL)
      have hx_oo : x ∈ Set.Ioo 0 L := ⟨hx_pos, hx_lt⟩
      rw [paperSuperpositionPDF_def, heaviside_box_eq_one hx_pos hx_lt, one_div,
        paperSuperpositionSignedInner_eq hL hx_oo Delta,
        correctedSuperpositionPDF_eq hL hx_oo Delta]
      have hK_eq : K Delta x =
          (Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L) /
            Real.sin (Real.pi * x / (2 * L))) ^ 2 / (2 * (Delta : ℝ) + 1) := rfl
      rw [← hK_eq, show -1 + 2 * K Delta x = 2 * K Delta x - 1 by ring,
        abs_sub_one_eq_add_one_sub_two_min]
      dsimp only [tail]
      rw [hK_eq]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    have h12 :
        IntervalIntegrable (fun x ↦ 2 * correctedSuperpositionPDF L Delta x + 1 / L) volume 0 L :=
      ((hcorr_int Delta).const_mul 2).add intervalIntegrable_const
    rw [hcongr, intervalIntegral.integral_sub h12 (htail_int Delta),
      intervalIntegral.integral_add ((hcorr_int Delta).const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, correctedSuperpositionPDF_integral_eq_one hL Delta,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one_div_cancel hL.ne']
    ring
  simp_rw [hid]
  simpa using tendsto_const_nhds.sub htail_tendsto

/-- Explicit Case-2 negation: `paperSuperpositionPDF` does not preserve unit integral as
`Delta → ∞`, since its integral converges to `3 ≠ 1`. -/
theorem not_tendsto_paperSuperpositionPDF_unit_integral {L : ℝ} (hL : 0 < L) :
    ¬ Tendsto (fun Delta : ℕ ↦ ∫ x in (0 : ℝ)..L, paperSuperpositionPDF L Delta x) atTop (𝓝 1) := by
  intro h
  have h3 : (3 : ℝ) = 1 :=
    tendsto_nhds_unique (tendsto_paperSuperpositionPDF_integral_three hL) h
  norm_num at h3

/-- Explicit Case-2 negation: without the unphysical absolute value `|·|` in Eq. (578),
`paperQPDNosum` fails to converge to `classicalDensity L x` on `(0, L)`, converging instead to
`-1 / L < 0`. -/
theorem not_tendsto_paperQPDNosum_without_abs_classicalDensity {L x : ℝ} (hL : 0 < L)
    (hx : x ∈ Set.Ioo 0 L) :
    ¬ Tendsto
        (fun Delta : ℕ ↦
          classicalDensity L x +
            (2 / (2 * (Delta : ℝ) + 1)) *
              ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
                ((2 * (Delta : ℝ) - (alpha : ℝ) + 1) * iswOffDiagAsympLimitPaper L alpha x))
        atTop (𝓝 (classicalDensity L x)) := by
  have hsin_ne : Real.sin (Real.pi * x / (2 * L)) ≠ 0 := (sin_half_angle_pos hL hx).ne'
  have hrew :
      (fun Delta : ℕ ↦
        classicalDensity L x +
          (2 / (2 * (Delta : ℝ) + 1)) *
            ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
              ((2 * (Delta : ℝ) - (alpha : ℝ) + 1) * iswOffDiagAsympLimitPaper L alpha x)) =
        fun Delta : ℕ ↦ (1 / L) * paperSuperpositionSignedInner L Delta x := by
    funext Delta
    rw [classicalDensity_of_mem_Ioo hx.1 hx.2, one_div]
    have hsum :
        ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
            ((2 * (Delta : ℝ) - (alpha : ℝ) + 1) * iswOffDiagAsympLimitPaper L alpha x) =
          (2 / L) * fejerCosineSum (2 * Delta) (Real.pi * x / L) := by
      rw [fejerCosineSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun alpha _ ↦ ?_
      rw [iswOffDiagAsympLimitPaper_def, mul_assoc _ (heaviside x),
        heaviside_box_eq_one hx.1 hx.2, mul_one]
      push_cast
      ring
    rw [hsum]
    have hfejer := fejerCosineSum_eq (y := Real.pi * x / L)
      (by simpa [show Real.pi * x / L / 2 = Real.pi * x / (2 * L) by ring] using hsin_ne)
      (2 * Delta)
    rw [hfejer, paperSuperpositionSignedInner_def]
    have hdiv2 : Real.pi * x / L / 2 = Real.pi * x / (2 * L) := by ring
    have harg1 : (((2 * Delta : ℕ) : ℝ) + 1) * (Real.pi * x / L) =
        Real.pi * (2 * (Delta : ℝ) + 1) * x / L := by push_cast; ring
    rw [hdiv2, harg1]
    have hden : (2 * (Delta : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hL.ne', hsin_ne, hden]
    ring
  intro h
  rw [hrew] at h
  have hlim :
      Tendsto (fun Delta : ℕ ↦ (1 / L) * paperSuperpositionSignedInner L Delta x) atTop
        (𝓝 ((1 / L) * (-1))) :=
    (tendsto_paperSuperpositionSignedInner_neg_one hL hx).const_mul (1 / L)
  have heq : (1 / L) * (-1) = classicalDensity L x := tendsto_nhds_unique hlim h
  rw [classicalDensity_of_mem_Ioo hx.1 hx.2] at heq
  linarith [one_div_pos.mpr hL]

/-- For every `x ∈ (0, L)`, `correctedSuperpositionPDF L Delta x → 0 ≠ 1 / L` as `Delta → ∞`. -/
theorem tendsto_correctedSuperpositionPDF_zero {L x : ℝ} (hL : 0 < L) (hx : x ∈ Set.Ioo 0 L) :
    Tendsto (fun Delta : ℕ ↦ correctedSuperpositionPDF L Delta x) atTop (𝓝 0) := by
  have hcongr :
      (fun Delta : ℕ ↦ correctedSuperpositionPDF L Delta x) =
        fun Delta : ℕ ↦
          (1 / L) * ((Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L) /
            Real.sin (Real.pi * x / (2 * L))) ^ 2 / (2 * (Delta : ℝ) + 1)) := by
    funext Delta
    rw [correctedSuperpositionPDF_eq hL hx Delta]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hcongr]
  simpa using (tendsto_fejerKernel_zero hL hx).const_mul (1 / L)

/-- Main Case-2 refutation: `correctedSuperpositionPDF` does not converge to `classicalDensity`. -/
theorem not_tendsto_correctedSuperpositionPDF_classicalDensity {L x : ℝ} (hL : 0 < L)
    (hx : x ∈ Set.Ioo 0 L) :
    ¬ Tendsto (fun Delta : ℕ ↦ correctedSuperpositionPDF L Delta x) atTop
        (𝓝 (classicalDensity L x)) := by
  intro h
  have h0 : (0 : ℝ) = classicalDensity L x :=
    tendsto_nhds_unique (tendsto_correctedSuperpositionPDF_zero hL hx) h
  rw [classicalDensity_of_mem_Ioo hx.1 hx.2] at h0
  exact (one_div_pos.mpr hL).ne h0

/-- Pointwise `O(1 / (L * (2Δ + 1)))` upper bound on `(equiprobSuperposition L n Delta x) ^ 2`
on `(0, L)` for all `Delta < n`. -/
theorem equiprobSuperposition_sq_le {L x : ℝ} (hL : 0 < L) (hx : x ∈ Set.Ioo 0 L)
    {n Delta : ℕ} (hn : Delta < n) :
    (equiprobSuperposition L n Delta x) ^ 2 ≤
      2 / (L * (2 * (Delta : ℝ) + 1) * Real.sin (Real.pi * x / (2 * L)) ^ 2) := by
  rw [equiprobSuperposition_eq_closed_form hL hx hn]
  have hsin_pos : 0 < Real.sin (Real.pi * x / (2 * L)) := sin_half_angle_pos hL hx
  have hsqrt_sq : Real.sqrt (2 / (L * (2 * (Delta : ℝ) + 1))) ^ 2 =
      2 / (L * (2 * (Delta : ℝ) + 1)) :=
    Real.sq_sqrt (by positivity)
  have hs1 : Real.sin ((n : ℝ) * Real.pi * x / L) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq ((n : ℝ) * Real.pi * x / L),
      sq_nonneg (Real.cos ((n : ℝ) * Real.pi * x / L))]
  have hs2 : Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (((Delta : ℝ) + 1 / 2) * Real.pi * x / L),
      sq_nonneg (Real.cos (((Delta : ℝ) + 1 / 2) * Real.pi * x / L))]
  rw [div_pow, mul_pow, mul_pow, hsqrt_sq]
  have hnum :
      2 / (L * (2 * (Delta : ℝ) + 1)) * Real.sin ((n : ℝ) * Real.pi * x / L) ^ 2 *
          Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L) ^ 2 ≤
        2 / (L * (2 * (Delta : ℝ) + 1)) := by
    have h1 :
        2 / (L * (2 * (Delta : ℝ) + 1)) * Real.sin ((n : ℝ) * Real.pi * x / L) ^ 2 ≤
          2 / (L * (2 * (Delta : ℝ) + 1)) :=
      mul_le_of_le_one_right (by positivity) hs1
    exact (mul_le_of_le_one_right (by positivity) hs2).trans h1
  calc (2 / (L * (2 * (Delta : ℝ) + 1)) * Real.sin ((n : ℝ) * Real.pi * x / L) ^ 2 *
          Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L) ^ 2) /
          Real.sin (Real.pi * x / (2 * L)) ^ 2
      ≤ (2 / (L * (2 * (Delta : ℝ) + 1))) / Real.sin (Real.pi * x / (2 * L)) ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = 2 / (L * (2 * (Delta : ℝ) + 1) * Real.sin (Real.pi * x / (2 * L)) ^ 2) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring

/-- Pointwise collapse to `0 ≠ 1 / L` for any sequence `n Delta > Delta`. -/
theorem tendsto_equiprobSuperposition_sq_zero {L x : ℝ} (hL : 0 < L) (hx : x ∈ Set.Ioo 0 L)
    (n : ℕ → ℕ) (hn : ∀ Delta : ℕ, Delta < n Delta) :
    Tendsto (fun Delta : ℕ ↦ (equiprobSuperposition L (n Delta) Delta x) ^ 2) atTop (𝓝 0) := by
  have hsin_pos : 0 < Real.sin (Real.pi * x / (2 * L)) := sin_half_angle_pos hL hx
  have hbound :
      Tendsto
        (fun Delta : ℕ ↦
          2 / (L * (2 * (Delta : ℝ) + 1) * Real.sin (Real.pi * x / (2 * L)) ^ 2))
        atTop (𝓝 0) := by
    have hden :
        Tendsto (fun Delta : ℕ ↦ L * (2 * (Delta : ℝ) + 1) * Real.sin (Real.pi * x / (2 * L)) ^ 2)
          atTop atTop := by
      have h1 : Tendsto (fun Delta : ℕ ↦ 2 * (Delta : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
      exact (h1.const_mul_atTop hL).atTop_mul_const (sq_pos_of_pos hsin_pos)
    exact tendsto_const_nhds.div_atTop hden
  refine squeeze_zero (fun Delta ↦ sq_nonneg _) ?_ hbound
  intro Delta
  exact equiprobSuperposition_sq_le hL hx (hn Delta)

private lemma integral_cos_nat_mul_pi_div_abs_le {L a b : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) :
    |∫ y in a..b, Real.cos ((k : ℝ) * Real.pi * y / L)| ≤ 2 * L / ((k : ℝ) * Real.pi) := by
  have hc : (k : ℝ) * Real.pi / L ≠ 0 := by positivity
  have hc_pos : 0 < (k : ℝ) * Real.pi / L := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_left Real.cos (a := a) (b := b) hc
  have hrew :
      ∫ y in a..b, Real.cos ((k : ℝ) * Real.pi * y / L) =
        ∫ y in a..b, Real.cos (((k : ℝ) * Real.pi / L) * y) :=
    intervalIntegral.integral_congr fun y _ ↦ by ring_nf
  rw [hrew, hcomp, smul_eq_mul, integral_cos, abs_mul, abs_inv, abs_of_pos hc_pos]
  have hsin :
      |Real.sin (((k : ℝ) * Real.pi / L) * b) - Real.sin (((k : ℝ) * Real.pi / L) * a)| ≤ 2 := by
    calc |Real.sin (((k : ℝ) * Real.pi / L) * b) - Real.sin (((k : ℝ) * Real.pi / L) * a)|
        ≤ |Real.sin (((k : ℝ) * Real.pi / L) * b)| +
            |Real.sin (((k : ℝ) * Real.pi / L) * a)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  calc ((k : ℝ) * Real.pi / L)⁻¹ *
          |Real.sin (((k : ℝ) * Real.pi / L) * b) - Real.sin (((k : ℝ) * Real.pi / L) * a)|
      ≤ ((k : ℝ) * Real.pi / L)⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left hsin (inv_nonneg.mpr hc_pos.le)
    _ = 2 * L / ((k : ℝ) * Real.pi) := by field_simp [hL.ne']

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- For fixed `Delta`, the `n → ∞` local spatial average of `|Ψ(y)|²` over `[x - eps, x + eps]`
contained in `[0, L]` converges to
`(1 / (2 * eps)) * ∫_{x-eps}^{x+eps} correctedSuperpositionPDF L Delta y dy`. -/
theorem tendsto_equiprobSuperposition_sq_localAverage {L eps x : ℝ} (hL : 0 < L) (heps : 0 < eps)
    (hx0 : 0 ≤ x - eps) (hxL : x + eps ≤ L) (Delta : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (1 / (2 * eps)) * ∫ y in (x - eps)..(x + eps), (equiprobSuperposition L n Delta y) ^ 2)
      atTop
      (𝓝 ((1 / (2 * eps)) *
        ∫ y in (x - eps)..(x + eps), correctedSuperpositionPDF L Delta y)) := by
  have hle : x - eps ≤ x + eps := by linarith
  have hcongr_corr :
      ∫ y in (x - eps)..(x + eps), correctedSuperpositionPDF L Delta y =
        ∫ y in (x - eps)..(x + eps),
          ((1 / (2 * (Delta : ℝ) + 1)) *
            (∑ j ∈ Finset.range (2 * Delta + 1), (1 / L : ℝ) +
              2 * ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
                ∑ j ∈ Finset.range (2 * Delta + 1 - alpha),
                  (1 / L) * Real.cos ((alpha : ℝ) * Real.pi * y / L))) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)),
      compl_mem_ae_iff.2 (measure_singleton L)] with y hy0 hyL hmem
    rw [Set.uIoc_of_le hle] at hmem
    have hy_pos : 0 < y := lt_of_le_of_ne' (hx0.trans hmem.1.le) (by simpa using hy0)
    have hy_lt : y < L := lt_of_le_of_ne (hmem.2.trans hxL) (by simpa using hyL)
    rw [correctedSuperpositionPDF_def, classicalDensity_of_mem_Ioo hy_pos hy_lt]
    have hdiag_const : ∑ _j ∈ Finset.range (2 * Delta + 1), (1 / L : ℝ) =
        (2 * (Delta : ℝ) + 1) * (1 / L) := by
      simp [nsmul_eq_mul]
    have hoff_const :
        ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
            ∑ _j ∈ Finset.range (2 * Delta + 1 - alpha),
              (1 / L) * Real.cos ((alpha : ℝ) * Real.pi * y / L) =
          ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
            (2 * (Delta : ℝ) - (alpha : ℝ) + 1) * iswOffDiagAsympLimitTrue L alpha y := by
      refine Finset.sum_congr rfl fun alpha ha ↦ ?_
      rw [Finset.mem_Icc] at ha
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        iswOffDiagAsympLimitTrue_def, mul_assoc _ (heaviside y),
        heaviside_box_eq_one hy_pos hy_lt, mul_one]
      have hsub : ((2 * Delta + 1 - alpha : ℕ) : ℝ) = 2 * (Delta : ℝ) - (alpha : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega : alpha ≤ 2 * Delta + 1)]; push_cast; ring
      rw [hsub]
      ring
    rw [hdiag_const, hoff_const, mul_add]
    have hden : (2 * (Delta : ℝ) + 1) ≠ 0 := by positivity
    congr 1
    · field_simp [hden]
    · ring
  have hcongr_sup : ∀ n : ℕ,
      (∫ y in (x - eps)..(x + eps), (equiprobSuperposition L n Delta y) ^ 2) -
        ∫ y in (x - eps)..(x + eps), correctedSuperpositionPDF L Delta y =
          (1 / (2 * (Delta : ℝ) + 1)) *
            (-(∑ j ∈ Finset.range (2 * Delta + 1),
                (1 / L) * ∫ y in (x - eps)..(x + eps),
                  Real.cos (((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * y / L)) -
              2 * ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
                ∑ j ∈ Finset.range (2 * Delta + 1 - alpha),
                  (1 / L) * ∫ y in (x - eps)..(x + eps),
                    Real.cos (((2 * (n - Delta + j) + alpha : ℕ) : ℝ) * Real.pi * y / L)) := by
    intro n
    have hint_diag : ∀ j : ℕ, IntervalIntegrable
        (fun y ↦ (1 / L) * Real.cos (((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * y / L))
        volume (x - eps) (x + eps) :=
      fun j ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint_off1 : ∀ alpha : ℕ, IntervalIntegrable
        (fun y ↦ (1 / L) * Real.cos ((alpha : ℝ) * Real.pi * y / L))
        volume (x - eps) (x + eps) :=
      fun alpha ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint_off2 : ∀ alpha j : ℕ, IntervalIntegrable
        (fun y ↦ (1 / L) * Real.cos (((2 * (n - Delta + j) + alpha : ℕ) : ℝ) * Real.pi * y / L))
        volume (x - eps) (x + eps) :=
      fun alpha j ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
    have h1 :
        ∫ y in (x - eps)..(x + eps), (equiprobSuperposition L n Delta y) ^ 2 =
          (1 / (2 * (Delta : ℝ) + 1)) *
            ((∑ j ∈ Finset.range (2 * Delta + 1),
                ∫ y in (x - eps)..(x + eps),
                  ((1 / L : ℝ) - (1 / L) *
                    Real.cos (((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * y / L))) +
              2 * ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
                ∑ j ∈ Finset.range (2 * Delta + 1 - alpha),
                  ∫ y in (x - eps)..(x + eps),
                    ((1 / L) * Real.cos ((alpha : ℝ) * Real.pi * y / L) -
                      (1 / L) * Real.cos
                        (((2 * (n - Delta + j) + alpha : ℕ) : ℝ) * Real.pi * y / L))) := by
      have hcongr_lhs :
          ∫ y in (x - eps)..(x + eps), (equiprobSuperposition L n Delta y) ^ 2 =
            ∫ y in (x - eps)..(x + eps),
              (1 / (2 * (Delta : ℝ) + 1)) *
                (∑ j ∈ Finset.range (2 * Delta + 1),
                    ((1 / L : ℝ) - (1 / L) *
                      Real.cos (((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * y / L)) +
                  2 * ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
                    ∑ j ∈ Finset.range (2 * Delta + 1 - alpha),
                      ((1 / L) * Real.cos ((alpha : ℝ) * Real.pi * y / L) -
                        (1 / L) * Real.cos
                          (((2 * (n - Delta + j) + alpha : ℕ) : ℝ) * Real.pi * y / L))) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)),
          compl_mem_ae_iff.2 (measure_singleton L)] with y hy0 hyL hmem
        rw [Set.uIoc_of_le hle] at hmem
        have hy_pos : 0 < y := lt_of_le_of_ne' (hx0.trans hmem.1.le) (by simpa using hy0)
        have hy_lt : y < L := lt_of_le_of_ne (hmem.2.trans hxL) (by simpa using hyL)
        rw [equiprobSuperposition_sq_expand]
        congr 1
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [iswDiagonalQPD_def, iswEigenfn_of_mem_Ioo hy_pos hy_lt (n - Delta + j), mul_pow,
            Real.sq_sqrt (by positivity : 0 ≤ 2 / L)]
          have hcos := Real.cos_two_mul (((n - Delta + j : ℕ) : ℝ) * Real.pi * y / L)
          have hsq := Real.sin_sq_add_cos_sq (((n - Delta + j : ℕ) : ℝ) * Real.pi * y / L)
          have harg : 2 * (((n - Delta + j : ℕ) : ℝ) * Real.pi * y / L) =
              ((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * y / L := by push_cast; ring
          rw [harg] at hcos
          have hsin : Real.sin (((n - Delta + j : ℕ) : ℝ) * Real.pi * y / L) ^ 2 =
              (1 - Real.cos (((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * y / L)) / 2 := by
            linarith
          rw [hsin]
          ring
        · congr 1
          refine Finset.sum_congr rfl fun alpha _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [iswOffDiagQPD_def, iswEigenfn_of_mem_Ioo hy_pos hy_lt (n - Delta + j),
            iswEigenfn_of_mem_Ioo hy_pos hy_lt (n - Delta + j + alpha)]
          have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
            Real.mul_self_sqrt (by positivity)
          have hprod := Real.two_mul_sin_mul_sin
            (((n - Delta + j + alpha : ℕ) : ℝ) * Real.pi * y / L)
            (((n - Delta + j : ℕ) : ℝ) * Real.pi * y / L)
          have hsub : (((n - Delta + j + alpha : ℕ) : ℝ) * Real.pi * y / L) -
              (((n - Delta + j : ℕ) : ℝ) * Real.pi * y / L) =
              (alpha : ℝ) * Real.pi * y / L := by push_cast; ring
          have hadd : (((n - Delta + j + alpha : ℕ) : ℝ) * Real.pi * y / L) +
              (((n - Delta + j : ℕ) : ℝ) * Real.pi * y / L) =
              ((2 * (n - Delta + j) + alpha : ℕ) : ℝ) * Real.pi * y / L := by push_cast; ring
          rw [hsub, hadd] at hprod
          calc Real.sqrt (2 / L) * Real.sin (((n - Delta + j : ℕ) : ℝ) * Real.pi * y / L) *
                (Real.sqrt (2 / L) *
                  Real.sin (((n - Delta + j + alpha : ℕ) : ℝ) * Real.pi * y / L))
              = (1 / L) * (2 * Real.sin (((n - Delta + j + alpha : ℕ) : ℝ) * Real.pi * y / L) *
                  Real.sin (((n - Delta + j : ℕ) : ℝ) * Real.pi * y / L)) := by
                rw [mul_mul_mul_comm, hsq]; ring
            _ = _ := by rw [hprod]; ring
      rw [hcongr_lhs, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          (intervalIntegrable_finset_sum _ fun j _ ↦ intervalIntegrable_const.sub (hint_diag j))
          ((intervalIntegrable_finset_sum _ fun alpha _ ↦
            intervalIntegrable_finset_sum _ fun j _ ↦
              (hint_off1 alpha).sub (hint_off2 alpha j)).const_mul 2),
        intervalIntegral_finset_sum _ fun j _ ↦ intervalIntegrable_const.sub (hint_diag j),
        intervalIntegral.integral_const_mul,
        intervalIntegral_finset_sum _ fun alpha _ ↦
          intervalIntegrable_finset_sum _ fun j _ ↦ (hint_off1 alpha).sub (hint_off2 alpha j)]
      congr 3
      refine Finset.sum_congr rfl fun alpha _ ↦ ?_
      exact intervalIntegral_finset_sum _ fun j _ ↦ (hint_off1 alpha).sub (hint_off2 alpha j)
    have h2 :
        ∫ y in (x - eps)..(x + eps), correctedSuperpositionPDF L Delta y =
          (1 / (2 * (Delta : ℝ) + 1)) *
            ((∑ _j ∈ Finset.range (2 * Delta + 1), ∫ _y in (x - eps)..(x + eps), (1 / L : ℝ)) +
              2 * ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
                ∑ _j ∈ Finset.range (2 * Delta + 1 - alpha),
                  ∫ y in (x - eps)..(x + eps),
                    (1 / L) * Real.cos ((alpha : ℝ) * Real.pi * y / L)) := by
      rw [hcongr_corr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          (intervalIntegrable_finset_sum _ fun _ _ ↦ intervalIntegrable_const)
          ((intervalIntegrable_finset_sum _ fun alpha _ ↦
            intervalIntegrable_finset_sum _ fun _ _ ↦ hint_off1 alpha).const_mul 2),
        intervalIntegral_finset_sum _ fun _ _ ↦ intervalIntegrable_const,
        intervalIntegral.integral_const_mul,
        intervalIntegral_finset_sum _ fun alpha _ ↦
          intervalIntegrable_finset_sum _ fun _ _ ↦ hint_off1 alpha]
      congr 3
      refine Finset.sum_congr rfl fun alpha _ ↦ ?_
      exact intervalIntegral_finset_sum _ fun _ _ ↦ hint_off1 alpha
    rw [h1, h2]
    have hs1 :
        ∑ j ∈ Finset.range (2 * Delta + 1),
            ∫ y in (x - eps)..(x + eps),
              ((1 / L : ℝ) - (1 / L) *
                Real.cos (((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * y / L)) =
          (∑ _j ∈ Finset.range (2 * Delta + 1), ∫ _y in (x - eps)..(x + eps), (1 / L : ℝ)) -
            ∑ j ∈ Finset.range (2 * Delta + 1),
              (1 / L) * ∫ y in (x - eps)..(x + eps),
                Real.cos (((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * y / L) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_diag j),
        intervalIntegral.integral_const_mul]
    have hs2 :
        ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
            ∑ j ∈ Finset.range (2 * Delta + 1 - alpha),
              ∫ y in (x - eps)..(x + eps),
                ((1 / L) * Real.cos ((alpha : ℝ) * Real.pi * y / L) -
                  (1 / L) * Real.cos
                    (((2 * (n - Delta + j) + alpha : ℕ) : ℝ) * Real.pi * y / L)) =
          (∑ alpha ∈ Finset.Icc 1 (2 * Delta),
              ∑ _j ∈ Finset.range (2 * Delta + 1 - alpha),
                ∫ y in (x - eps)..(x + eps), (1 / L) * Real.cos ((alpha : ℝ) * Real.pi * y / L)) -
            ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
              ∑ j ∈ Finset.range (2 * Delta + 1 - alpha),
                (1 / L) * ∫ y in (x - eps)..(x + eps),
                  Real.cos (((2 * (n - Delta + j) + alpha : ℕ) : ℝ) * Real.pi * y / L) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun alpha _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_sub (hint_off1 alpha) (hint_off2 alpha j),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hs1, hs2]
    ring
  have hcos_zero : ∀ j c : ℕ,
      Tendsto
        (fun n : ℕ ↦
          ∫ y in (x - eps)..(x + eps),
            Real.cos (((2 * (n - Delta + j) + c : ℕ) : ℝ) * Real.pi * y / L))
        atTop (𝓝 0) := by
    intro j c
    have hbound :
        Tendsto (fun n : ℕ ↦ 2 * L / (((2 * (n - Delta) : ℕ) : ℝ) * Real.pi)) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ ((2 * (n - Delta) : ℕ) : ℝ) * Real.pi) atTop atTop := by
        have hnat : Tendsto (fun n : ℕ ↦ 2 * (n - Delta)) atTop atTop := by
          rw [tendsto_atTop_atTop]
          intro B
          refine ⟨Delta + B, fun n hn ↦ by omega⟩
        exact (tendsto_natCast_atTop_atTop.comp hnat).atTop_mul_const Real.pi_pos
      exact tendsto_const_nhds.div_atTop hden
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hbound)
    · exact Eventually.of_forall fun _ ↦ norm_nonneg _
    · filter_upwards [eventually_ge_atTop (Delta + 1)] with n hn
      rw [sub_zero, Real.norm_eq_abs]
      have hk : 1 ≤ 2 * (n - Delta + j) + c := by omega
      have hpos : 0 < 2 * (n - Delta) := by omega
      refine (integral_cos_nat_mul_pi_div_abs_le hL hk).trans ?_
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      refine mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le
      exact_mod_cast (by omega : 2 * (n - Delta) ≤ 2 * (n - Delta + j) + c)
  have hdiff_zero :
      Tendsto
        (fun n : ℕ ↦
          (1 / (2 * eps)) * (∫ y in (x - eps)..(x + eps), (equiprobSuperposition L n Delta y) ^ 2) -
            (1 / (2 * eps)) *
              ∫ y in (x - eps)..(x + eps), correctedSuperpositionPDF L Delta y)
        atTop (𝓝 0) := by
    have hrew :
        (fun n : ℕ ↦
          (1 / (2 * eps)) * (∫ y in (x - eps)..(x + eps), (equiprobSuperposition L n Delta y) ^ 2) -
            (1 / (2 * eps)) *
              ∫ y in (x - eps)..(x + eps), correctedSuperpositionPDF L Delta y) =
          fun n : ℕ ↦
            (1 / (2 * eps)) * ((1 / (2 * (Delta : ℝ) + 1)) *
              (-(∑ j ∈ Finset.range (2 * Delta + 1),
                  (1 / L) * ∫ y in (x - eps)..(x + eps),
                    Real.cos (((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * y / L)) -
                2 * ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
                  ∑ j ∈ Finset.range (2 * Delta + 1 - alpha),
                    (1 / L) * ∫ y in (x - eps)..(x + eps),
                      Real.cos (((2 * (n - Delta + j) + alpha : ℕ) : ℝ) * Real.pi * y / L))) := by
      funext n
      rw [← mul_sub, hcongr_sup n]
    rw [hrew]
    have hs1 :
        Tendsto
          (fun n : ℕ ↦
            ∑ j ∈ Finset.range (2 * Delta + 1),
              (1 / L) * ∫ y in (x - eps)..(x + eps),
                Real.cos (((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * y / L))
          atTop (𝓝 0) :=
      tendsto_finset_sum_zero (Finset.range (2 * Delta + 1)) _ fun j _ ↦
        by simpa using (hcos_zero j 0).const_mul (1 / L)
    have hs2 :
        Tendsto
          (fun n : ℕ ↦
            ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
              ∑ j ∈ Finset.range (2 * Delta + 1 - alpha),
                (1 / L) * ∫ y in (x - eps)..(x + eps),
                  Real.cos (((2 * (n - Delta + j) + alpha : ℕ) : ℝ) * Real.pi * y / L))
          atTop (𝓝 0) :=
      tendsto_finset_sum_zero (Finset.Icc 1 (2 * Delta)) _ fun alpha _ ↦
        tendsto_finset_sum_zero (Finset.range (2 * Delta + 1 - alpha)) _ fun j _ ↦
          by simpa using (hcos_zero j alpha).const_mul (1 / L)
    simpa using ((hs1.neg.sub (hs2.const_mul 2)).const_mul _).const_mul (1 / (2 * eps))
  simpa using hdiff_zero.add_const
    ((1 / (2 * eps)) * ∫ y in (x - eps)..(x + eps), correctedSuperpositionPDF L Delta y)

/-- On any interior subinterval `[x - eps, x + eps] ⊆ (0, L]` with `0 < x - eps`, the local
spatial average of `correctedSuperpositionPDF` collapses to `0 ≠ 1 / L` as `Delta → ∞`. -/
theorem tendsto_correctedSuperpositionPDF_localAverage_zero {L eps x : ℝ} (hL : 0 < L)
    (heps : 0 < eps) (hx0 : 0 < x - eps) (hxL : x + eps ≤ L) :
    Tendsto
      (fun Delta : ℕ ↦
        (1 / (2 * eps)) * ∫ y in (x - eps)..(x + eps), correctedSuperpositionPDF L Delta y)
      atTop (𝓝 0) := by
  have hle : x - eps ≤ x + eps := by linarith
  have hs_pos : 0 < Real.sin (Real.pi * (x - eps) / (2 * L)) :=
    sin_half_angle_pos hL ⟨hx0, by linarith⟩
  have hunif :
      ∀ (Delta : ℕ) {y : ℝ}, y ∈ Set.Icc (x - eps) (x + eps) →
        correctedSuperpositionPDF L Delta y ≤
          1 / (L * (2 * (Delta : ℝ) + 1) * Real.sin (Real.pi * (x - eps) / (2 * L)) ^ 2) := by
    intro Delta y hy
    by_cases hyL : y < L
    · have hy_oo : y ∈ Set.Ioo 0 L := ⟨lt_of_lt_of_le hx0 hy.1, hyL⟩
      rw [correctedSuperpositionPDF_eq hL hy_oo Delta]
      have hnum : Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * y / L) ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq (((Delta : ℝ) + 1 / 2) * Real.pi * y / L),
          sq_nonneg (Real.cos (((Delta : ℝ) + 1 / 2) * Real.pi * y / L))]
      have hsin_le :
          Real.sin (Real.pi * (x - eps) / (2 * L)) ≤ Real.sin (Real.pi * y / (2 * L)) := by
        refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
        · have hpos : 0 < Real.pi * (x - eps) / (2 * L) := by positivity
          linarith [Real.pi_pos]
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos, hyL]
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hy.1 Real.pi_pos.le) (by positivity)
      have hden_le :
          Real.sin (Real.pi * (x - eps) / (2 * L)) ^ 2 ≤ Real.sin (Real.pi * y / (2 * L)) ^ 2 :=
        pow_le_pow_left₀ hs_pos.le hsin_le 2
      have hquot :
          (Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * y / L) /
            Real.sin (Real.pi * y / (2 * L))) ^ 2 ≤
            1 / Real.sin (Real.pi * (x - eps) / (2 * L)) ^ 2 := by
        rw [div_pow]
        exact div_le_div₀ zero_le_one hnum (sq_pos_of_pos hs_pos) hden_le
      calc (1 / (L * (2 * (Delta : ℝ) + 1))) *
              (Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * y / L) /
                Real.sin (Real.pi * y / (2 * L))) ^ 2
          ≤ (1 / (L * (2 * (Delta : ℝ) + 1))) *
              (1 / Real.sin (Real.pi * (x - eps) / (2 * L)) ^ 2) :=
            mul_le_mul_of_nonneg_left hquot (by positivity)
        _ = 1 / (L * (2 * (Delta : ℝ) + 1) * Real.sin (Real.pi * (x - eps) / (2 * L)) ^ 2) := by
            simp only [div_eq_mul_inv, mul_inv]
            ring
    · have hout : y ≤ 0 ∨ L ≤ y := Or.inr (not_lt.mp hyL)
      rw [correctedSuperpositionPDF_def, classicalDensity_def, mul_assoc,
        heaviside_box_eq_zero_of_le hout, mul_zero, zero_add]
      have hzero :
          ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
              ((2 * (Delta : ℝ) - (alpha : ℝ) + 1) * iswOffDiagAsympLimitTrue L alpha y) = 0 := by
        refine Finset.sum_eq_zero fun alpha _ ↦ ?_
        rw [iswOffDiagAsympLimitTrue_def, mul_assoc _ (heaviside y),
          heaviside_box_eq_zero_of_le hout, mul_zero, mul_zero]
      rw [hzero, mul_zero]
      positivity
  have hint_corr : ∀ Delta : ℕ,
      IntervalIntegrable (correctedSuperpositionPDF L Delta) volume (x - eps) (x + eps) := by
    intro Delta
    have hcont :
        IntervalIntegrable
          (fun y ↦ 1 / L + (2 / (2 * (Delta : ℝ) + 1)) *
            ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
              (2 * (Delta : ℝ) - (alpha : ℝ) + 1) *
                ((1 / L) * Real.cos (Real.pi * (alpha : ℝ) * y / L)))
          volume (x - eps) (x + eps) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    refine hcont.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff'
      (by simp [Set.uIoc_of_le hle] : MeasurableSet (Set.uIoc (x - eps) (x + eps)))]
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton L)] with y hyL hmem
    rw [Set.uIoc_of_le hle] at hmem
    have hy_pos : 0 < y := hx0.trans hmem.1
    have hy_lt : y < L := lt_of_le_of_ne (hmem.2.trans hxL) (by simpa using hyL)
    rw [correctedSuperpositionPDF_def, classicalDensity_of_mem_Ioo hy_pos hy_lt]
    congr 2
    refine Finset.sum_congr rfl fun alpha _ ↦ ?_
    rw [iswOffDiagAsympLimitTrue_def, mul_assoc _ (heaviside y),
      heaviside_box_eq_one hy_pos hy_lt, mul_one]
  have hbound :
      Tendsto
        (fun Delta : ℕ ↦
          1 / (L * (2 * (Delta : ℝ) + 1) * Real.sin (Real.pi * (x - eps) / (2 * L)) ^ 2))
        atTop (𝓝 0) := by
    have hden :
        Tendsto
          (fun Delta : ℕ ↦ L * (2 * (Delta : ℝ) + 1) * Real.sin (Real.pi * (x - eps) / (2 * L)) ^ 2)
          atTop atTop := by
      have h1 : Tendsto (fun Delta : ℕ ↦ 2 * (Delta : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
      exact (h1.const_mul_atTop hL).atTop_mul_const (sq_pos_of_pos hs_pos)
    exact tendsto_const_nhds.div_atTop hden
  refine squeeze_zero ?_ ?_ hbound
  · intro Delta
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg hle fun y _ ↦ correctedSuperpositionPDF_nonneg hL Delta y
  · intro Delta
    have hmono := intervalIntegral.integral_mono_on hle (hint_corr Delta) intervalIntegrable_const
      fun y hy ↦ hunif Delta hy
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show x + eps - (x - eps) = 2 * eps by ring] at hmono
    calc (1 / (2 * eps)) * ∫ y in (x - eps)..(x + eps), correctedSuperpositionPDF L Delta y
        ≤ (1 / (2 * eps)) * ((2 * eps) *
            (1 / (L * (2 * (Delta : ℝ) + 1) * Real.sin (Real.pi * (x - eps) / (2 * L)) ^ 2))) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = 1 / (L * (2 * (Delta : ℝ) + 1) * Real.sin (Real.pi * (x - eps) / (2 * L)) ^ 2) := by
          field_simp [heps.ne']

/-! ### Non-Vacuity Witness on `BoxParams.canonical` -/

/-- Joint non-vacuity witness on `BoxParams.canonical`: all standing hypotheses of Sections 4 and 5
hold simultaneously, and `paperSuperpositionSignedInner` is already negative at `Delta = 1`. -/
theorem equiprobSuperposition_nonvacuity :
    0 < BoxParams.canonical.L ∧
      0 < BoxParams.canonical.m ∧
      0 < BoxParams.canonical.hbar ∧
      0 < BoxParams.canonical.vcl ∧
      (1 / 2 : ℝ) ∈ Set.Ioo 0 BoxParams.canonical.L ∧
      (1 : ℕ) < 2 ∧
      (0 : ℝ) < 1 / 4 ∧
      0 < (1 / 2 : ℝ) - 1 / 4 ∧
      (1 / 2 : ℝ) + 1 / 4 ≤ BoxParams.canonical.L ∧
      paperSuperpositionSignedInner BoxParams.canonical.L 1 (1 / 2) < 0 ∧
      ∫ x in (0 : ℝ)..BoxParams.canonical.L,
        (equiprobSuperposition BoxParams.canonical.L 2 1 x) ^ 2 = 1 ∧
      ∫ x in (0 : ℝ)..BoxParams.canonical.L,
        correctedSuperpositionPDF BoxParams.canonical.L 1 x = 1 := by
  refine ⟨BoxParams.canonical.hL, BoxParams.canonical.hm, BoxParams.canonical.hhbar,
    BoxParams.canonical.hvcl, ?_, by decide, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · simp [Set.mem_Ioo]; norm_num
  · simp; norm_num
  · rw [BoxParams.canonical_L, paperSuperpositionSignedInner_def]
    have hcos1 : Real.cos (Real.pi * (1 / 2) / 1) = 0 := by
      rw [show Real.pi * (1 / 2) / 1 = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hcos2 : Real.cos (Real.pi * (2 * (1 : ℕ) + 1) * (1 / 2) / 1) = 0 := by
      have harg : Real.pi * (2 * ((1 : ℕ) : ℝ) + 1) * (1 / 2) / 1 = 3 * (Real.pi / 2) := by
        push_cast; ring
      rw [harg, show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    rw [hcos1, hcos2]
    norm_num
  · exact equiprobSuperposition_integral_sq_eq_one BoxParams.canonical.hL (by decide : (1 : ℕ) < 2)
  · exact correctedSuperpositionPDF_integral_eq_one BoxParams.canonical.hL 1

end Papers.arxiv_2605_16518
