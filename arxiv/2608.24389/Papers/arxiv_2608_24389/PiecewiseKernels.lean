module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, Antoni
   Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389v1,
   https://arxiv.org/abs/2608.24389v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, and Antoni
Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389 (2026),
https://arxiv.org/abs/2608.24389. Original paper copyright (c) 2026 Krzysztof Bogdan, Bartłomiej
Dyda, and Antoni Szczukiewicz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2608.24389/README.md.
-/

public import Papers.arxiv_2608_24389.Constants
public import Papers.arxiv_2608_24389.GammaBeta
public import Papers.arxiv_2608_24389.Preliminaries

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Piecewise Homogeneous Kernels and the Servadei–Valdinoci Form

Formalization of the four-region piecewise homogeneous kernel family `\nu_\alpha^{(\mathbf{a})}`,
the explicit critical constant formulas of Proposition 5.3 (`proposition: constants nu^a`), and the
Servadei–Valdinoci kernel, quadratic form, positivity interval, symmetric constant, and `\alpha = 1`
sign behavior from Section 5 of Bogdan, Dyda, and Szczukiewicz (*Critical fractional Hardy
inequalities*, `arXiv:2608.24389`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2608.24389»`:

- **Piecewise homogeneous kernel family**: `piecewiseNuAlpha`, `piecewiseNuAlpha_def`,
  `piecewiseNuAlpha_one_of_pos`, `piecewiseNuAlpha_neg_one_of_neg`, `piecewiseNuAlpha_one_neg`,
  `piecewiseNuAlpha_one_neg_of_le_one`, `piecewiseNuAlpha_one_neg_of_one_lt`,
  `piecewiseNuAlpha_neg_one_pos`, `piecewiseNuAlpha_neg_one_pos_of_lt_one`,
  `piecewiseNuAlpha_neg_one_pos_of_one_le`, `isHomogKernel_piecewiseNuAlpha`,
  `isIrreducibleKernel_piecewiseNuAlpha_iff`, `gammaPlus_piecewiseNuAlpha`, and
  `gammaMinus_piecewiseNuAlpha`.
- **Proposition 5.3 (`proposition: constants nu^a`)**: `integral_Ioi_piecewiseNuAlpha_one_neg`,
  `integral_Ioi_piecewiseNuAlpha_neg_one_pos`,
  `integral_Ioi_rpow_mid_mul_piecewiseNuAlpha_one_neg`,
  `integral_Ioi_rpow_mid_mul_piecewiseNuAlpha_neg_one_pos`, `constPlus_piecewiseNuAlpha_mid`, and
  `constMinus_piecewiseNuAlpha_mid`.
- **Servadei–Valdinoci kernel, form, and constants (Section 5.2)**: `servadeiValdinociKernel`,
  `isHomogKernel_servadeiValdinociKernel`, `isIrreducibleKernel_servadeiValdinociKernel`,
  `servadeiValdinociRegion`, `servadeiValdinociForm`, `quadDirichletForm_servadeiValdinociKernel`,
  `svConstPlus`, `svConstMinus`, `svConstPlus_eq`, `svConstMinus_eq`, `svPosInterval`,
  `svConst_pos_iff_mem_svPosInterval`, `mul_beta_mid_lt_inv_sin_of_ne_one`,
  `svPosInterval_eq_empty_iff`, `svSymConst`, `svBalancedParam`, `svBalancedParam_pos`,
  `svConstPlus_svBalancedParam_eq`, `svConstMinus_svBalancedParam_eq`, `svSymConst_pos_of_ne_one`,
  `svBalancedParam_mem_svPosInterval`, `svSymConst_one`, `svConstPlus_one_one`,
  `svConstMinus_one_one`, and `svConst_one_mul_neg`.

## Source correspondence

- `cHi-3-arXiv.tex` (`arXiv:2608.24389`):
  - Section 5 (`\label{sec:Example}`, Figure `\label{f.apm}`, lines 1359–1394):
    `piecewiseNuAlpha`, region evaluations, `isHomogKernel_piecewiseNuAlpha`,
    `isIrreducibleKernel_piecewiseNuAlpha_iff`.
  - Section 5.1 (Proposition `\label{proposition: constants nu^a}`, lines 1496–1525):
    `gammaPlus_piecewiseNuAlpha`, `gammaMinus_piecewiseNuAlpha`,
    `constPlus_piecewiseNuAlpha_mid`, `constMinus_piecewiseNuAlpha_mid`.
  - Section 5.2 (`\label{ss.SV}`, `\eqref{e.SVf2}`, Corollary, `\eqref{e.sSV}`, lines 1527–1578):
    `servadeiValdinociKernel`, `servadeiValdinociForm`,
    `quadDirichletForm_servadeiValdinociKernel`, `svConstPlus`, `svConstMinus`, `svConstPlus_eq`,
    `svConstMinus_eq`, `svPosInterval`, `svConst_pos_iff_mem_svPosInterval`,
    `svPosInterval_eq_empty_iff`, `svSymConst`, `svBalancedParam`, `svSymConst_pos_of_ne_one`,
    `svConstPlus_one_one`, `svConstMinus_one_one`, `svConst_one_mul_neg`.
-/

@[expose] public section

namespace Papers.arxiv_2608_24389

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Piecewise homogeneous kernel `\nu_\alpha^{(\mathbf{a})}` -/

/-- Four-region piecewise homogeneous kernel scaling `nuAlpha α` by `aPos` on `[0, ∞)²`, `aNeg` on
`(-∞, 0]²`, `aPM` when `x, y` have opposite signs and the positive coordinate dominates in
absolute value, and `aMP` otherwise. -/
noncomputable def piecewiseNuAlpha (α aPos aNeg aPM aMP x y : ℝ) : ℝ≥0∞ :=
  nuAlpha α x y *
    ENNReal.ofReal
      (if 0 ≤ x ∧ 0 ≤ y then aPos
       else if x ≤ 0 ∧ y ≤ 0 then aNeg
       else if |max x y| = max |x| |y| then aPM
       else aMP)

/-- Defining formula for `piecewiseNuAlpha`. -/
theorem piecewiseNuAlpha_def (α aPos aNeg aPM aMP x y : ℝ) :
    piecewiseNuAlpha α aPos aNeg aPM aMP x y =
      nuAlpha α x y *
        ENNReal.ofReal
          (if 0 ≤ x ∧ 0 ≤ y then aPos
           else if x ≤ 0 ∧ y ≤ 0 then aNeg
           else if |max x y| = max |x| |y| then aPM
           else aMP) := rfl

/-- Evaluation of `piecewiseNuAlpha` on `(1, t)` for `0 < t`. -/
theorem piecewiseNuAlpha_one_of_pos (α aPos aNeg aPM aMP : ℝ) {t : ℝ} (ht : 0 < t) :
    piecewiseNuAlpha α aPos aNeg aPM aMP 1 t = ENNReal.ofReal aPos * nuAlpha α 1 t := by
  rw [piecewiseNuAlpha_def, ite_eq_left ⟨zero_le_one, ht.le⟩, mul_comm]

/-- Evaluation of `piecewiseNuAlpha` on `(-1, -t)` for `0 < t`. -/
theorem piecewiseNuAlpha_neg_one_of_neg (α aPos aNeg aPM aMP : ℝ) {t : ℝ} (ht : 0 < t) :
    piecewiseNuAlpha α aPos aNeg aPM aMP (-1) (-t) =
      ENNReal.ofReal aNeg * nuAlpha α (-1) (-t) := by
  rw [piecewiseNuAlpha_def, ite_eq_right (by norm_num),
    ite_eq_left ⟨by norm_num, neg_nonpos.mpr ht.le⟩, mul_comm]

/-- Evaluation of `piecewiseNuAlpha` on `(1, -t)` for `0 < t`. -/
theorem piecewiseNuAlpha_one_neg (α aPos aNeg aPM aMP : ℝ) {t : ℝ} (ht : 0 < t) :
    piecewiseNuAlpha α aPos aNeg aPM aMP 1 (-t) =
      ENNReal.ofReal (if t ≤ 1 then aPM else aMP) * nuAlpha α 1 (-t) := by
  rw [piecewiseNuAlpha_def, mul_comm]
  congr 2
  rw [ite_eq_right (by intro h; linarith [h.2]), ite_eq_right (by intro h; linarith [h.1])]
  have hmax1 : |max (1 : ℝ) (-t)| = 1 := by rw [max_eq_left (by linarith), abs_one]
  have hmax2 : max |(1 : ℝ)| |-t| = max 1 t := by rw [abs_one, abs_neg, abs_of_pos ht]
  have hiff : (1 : ℝ) = max 1 t ↔ t ≤ 1 :=
    ⟨fun h ↦ (le_max_right 1 t).trans_eq h.symm, fun h ↦ (max_eq_left h).symm⟩
  rw [hmax1, hmax2]; simp [hiff]

/-- Evaluation of `piecewiseNuAlpha` on `(1, -t)` for `0 < t ≤ 1`. -/
theorem piecewiseNuAlpha_one_neg_of_le_one (α aPos aNeg aPM aMP : ℝ) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    piecewiseNuAlpha α aPos aNeg aPM aMP 1 (-t) = ENNReal.ofReal aPM * nuAlpha α 1 (-t) := by
  rw [piecewiseNuAlpha_one_neg _ _ _ _ _ ht0, ite_eq_left ht1]

/-- Evaluation of `piecewiseNuAlpha` on `(1, -t)` for `1 < t`. -/
theorem piecewiseNuAlpha_one_neg_of_one_lt (α aPos aNeg aPM aMP : ℝ) {t : ℝ} (ht1 : 1 < t) :
    piecewiseNuAlpha α aPos aNeg aPM aMP 1 (-t) = ENNReal.ofReal aMP * nuAlpha α 1 (-t) := by
  rw [piecewiseNuAlpha_one_neg _ _ _ _ _ (zero_lt_one.trans ht1), ite_eq_right (not_le_of_gt ht1)]

/-- Evaluation of `piecewiseNuAlpha` on `(-1, t)` for `0 < t`. -/
theorem piecewiseNuAlpha_neg_one_pos (α aPos aNeg aPM aMP : ℝ) {t : ℝ} (ht : 0 < t) :
    piecewiseNuAlpha α aPos aNeg aPM aMP (-1) t =
      ENNReal.ofReal (if 1 ≤ t then aPM else aMP) * nuAlpha α (-1) t := by
  rw [piecewiseNuAlpha_def, mul_comm]
  congr 2
  rw [ite_eq_right (by intro h; linarith [h.1]), ite_eq_right (by intro h; linarith [h.2])]
  have hmax1 : |max (-1 : ℝ) t| = t := by rw [max_eq_right (by linarith), abs_of_pos ht]
  have hmax2 : max |(-1 : ℝ)| |t| = max 1 t := by rw [abs_neg, abs_one, abs_of_pos ht]
  have hiff : t = max 1 t ↔ 1 ≤ t :=
    ⟨fun h ↦ (le_max_left 1 t).trans_eq h.symm, fun h ↦ (max_eq_right h).symm⟩
  rw [hmax1, hmax2]; simp [hiff]

/-- Evaluation of `piecewiseNuAlpha` on `(-1, t)` for `0 < t < 1`. -/
theorem piecewiseNuAlpha_neg_one_pos_of_lt_one (α aPos aNeg aPM aMP : ℝ) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) :
    piecewiseNuAlpha α aPos aNeg aPM aMP (-1) t = ENNReal.ofReal aMP * nuAlpha α (-1) t := by
  rw [piecewiseNuAlpha_neg_one_pos _ _ _ _ _ ht0, ite_eq_right (not_le_of_gt ht1)]

/-- Evaluation of `piecewiseNuAlpha` on `(-1, t)` for `1 ≤ t`. -/
theorem piecewiseNuAlpha_neg_one_pos_of_one_le (α aPos aNeg aPM aMP : ℝ) {t : ℝ} (ht1 : 1 ≤ t) :
    piecewiseNuAlpha α aPos aNeg aPM aMP (-1) t = ENNReal.ofReal aPM * nuAlpha α (-1) t := by
  rw [piecewiseNuAlpha_neg_one_pos _ _ _ _ _ (zero_lt_one.trans_le ht1), ite_eq_left ht1]

/-- For nonnegative coefficients `(aPos, aNeg, aPM, aMP)`, `piecewiseNuAlpha` belongs to
`K_\alpha`. -/
theorem isHomogKernel_piecewiseNuAlpha {α aPos aNeg aPM aMP : ℝ} (hPos : 0 ≤ aPos)
    (hNeg : 0 ≤ aNeg) (hPM : 0 ≤ aPM) (hMP : 0 ≤ aMP) :
    IsHomogKernel α (piecewiseNuAlpha α aPos aNeg aPM aMP) where
  measurable := by
    have hEq : MeasurableSet {p : ℝ × ℝ | |max p.1 p.2| = max |p.1| |p.2|} :=
      measurableSet_eq_fun (continuous_abs.comp (continuous_fst.max continuous_snd)).measurable
        ((continuous_abs.comp continuous_fst).max (continuous_abs.comp continuous_snd)).measurable
    have hcoeff : Measurable (fun p : ℝ × ℝ ↦
        if 0 ≤ p.1 ∧ 0 ≤ p.2 then aPos
        else if p.1 ≤ 0 ∧ p.2 ≤ 0 then aNeg
        else if |max p.1 p.2| = max |p.1| |p.2| then aPM
        else aMP) :=
      Measurable.ite (measurableSet_Ici.prod measurableSet_Ici) measurable_const
        (Measurable.ite (measurableSet_Iic.prod measurableSet_Iic) measurable_const
          (Measurable.ite hEq measurable_const measurable_const))
    exact (measurable_nuAlpha α).mul (ENNReal.measurable_ofReal.comp hcoeff)
  symm x y := by
    simp only [piecewiseNuAlpha_def, nuAlpha_symm α x y, and_comm, max_comm]
  homog {r} hr x y := by
    simp only [piecewiseNuAlpha_def, nuAlpha_homog α hr x y, mul_assoc]
    congr 2
    have hnonneg : ∀ z : ℝ, 0 ≤ r * z ↔ 0 ≤ z := fun _ ↦ mul_nonneg_iff_of_pos_left hr
    have hnonpos : ∀ z : ℝ, r * z ≤ 0 ↔ z ≤ 0 := fun z ↦ by
      simpa using mul_nonneg_iff_of_pos_left hr (b := -z)
    have hmax : |max (r * x) (r * y)| = max |r * x| |r * y| ↔ |max x y| = max |x| |y| := by
      rw [← mul_max_of_nonneg x y hr.le, abs_mul, abs_mul, abs_mul, abs_of_pos hr,
        ← mul_max_of_nonneg |x| |y| hr.le]
      exact mul_right_inj' hr.ne'
    simp only [hnonneg, hnonpos, hmax]
  bound_nu := by
    refine ⟨aPos + aNeg + aPM + aMP + 1, by linarith, fun x y ↦ ?_⟩
    rw [piecewiseNuAlpha_def, mul_comm]
    have hle : (if 0 ≤ x ∧ 0 ≤ y then aPos else if x ≤ 0 ∧ y ≤ 0 then aNeg
        else if |max x y| = max |x| |y| then aPM else aMP) ≤ aPos + aNeg + aPM + aMP + 1 := by
      split_ifs <;> linarith
    gcongr

/-- `piecewiseNuAlpha` is irreducible if and only if at least one cross-sign coefficient (`aPM` or
`aMP`) is strictly positive. -/
theorem isIrreducibleKernel_piecewiseNuAlpha_iff {α aPos aNeg aPM aMP : ℝ} :
    IsIrreducibleKernel α (piecewiseNuAlpha α aPos aNeg aPM aMP) ↔ 0 < aPM ∨ 0 < aMP := by
  rw [isIrreducibleKernel_iff, isReducibleKernel_iff, ae_restrict_iff' measurableSet_Ioi]
  constructor
  · intro hirr
    by_contra h
    push Not at h
    refine hirr (ae_of_all _ fun t ht ↦ ?_)
    rw [piecewiseNuAlpha_neg_one_pos _ _ _ _ _ ht]
    split_ifs <;> simp [ENNReal.ofReal_eq_zero.mpr h.1, ENNReal.ofReal_eq_zero.mpr h.2]
  · intro hpos hae
    have hnu_ne : ∀ {t : ℝ}, 0 < t → nuAlpha α (-1) t ≠ 0 := fun {t} ht ↦ by
      rw [nuAlpha_of_ne α (by linarith)]
      exact (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos (abs_pos.mpr (by linarith : (-1 : ℝ) - t ≠ 0)) _)).ne'
    have hnull : volume {t : ℝ | ¬ (t ∈ Ioi (0 : ℝ) →
        piecewiseNuAlpha α aPos aNeg aPM aMP (-1) t = 0)} = 0 := ae_iff.mp hae
    rcases hpos with hPM | hMP
    · have hsub : Ioi (1 : ℝ) ⊆ {t : ℝ | ¬ (t ∈ Ioi (0 : ℝ) →
          piecewiseNuAlpha α aPos aNeg aPM aMP (-1) t = 0)} := fun t ht h0 ↦ by
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hval := h0 ht0
        rw [piecewiseNuAlpha_neg_one_pos_of_one_le _ _ _ _ _ ht.le] at hval
        exact mul_ne_zero (ENNReal.ofReal_pos.mpr hPM).ne' (hnu_ne ht0) hval
      have hvol : volume (Ioi (1 : ℝ)) = 0 :=
        le_antisymm ((measure_mono hsub).trans hnull.le) bot_le
      simp [Real.volume_Ioi] at hvol
    · have hsub : Ioo (0 : ℝ) 1 ⊆ {t : ℝ | ¬ (t ∈ Ioi (0 : ℝ) →
          piecewiseNuAlpha α aPos aNeg aPM aMP (-1) t = 0)} := fun t ht h0 ↦ by
        have hval := h0 ht.1
        rw [piecewiseNuAlpha_neg_one_pos_of_lt_one _ _ _ _ _ ht.1 ht.2] at hval
        exact mul_ne_zero (ENNReal.ofReal_pos.mpr hMP).ne' (hnu_ne ht.1) hval
      have hvol : volume (Ioo (0 : ℝ) 1) = 0 :=
        le_antisymm ((measure_mono hsub).trans hnull.le) bot_le
      simp [Real.volume_Ioo] at hvol

/-- Positive-side `\gamma_+` for `piecewiseNuAlpha`: equals `aPos * (-gammaConst α ρ)`. -/
theorem gammaPlus_piecewiseNuAlpha {α aPos aNeg aPM aMP ρ : ℝ} (hPos : 0 ≤ aPos) :
    gammaPlus α (piecewiseNuAlpha α aPos aNeg aPM aMP) ρ = aPos * (-gammaConst α ρ) := by
  rw [gammaPlus_def, neg_gammaConst_eq_integral, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [piecewiseNuAlpha_one_of_pos _ _ _ _ _ ht.1, nuAlpha_of_ne α ht.2.ne',
    abs_of_pos h1t, ENNReal.toReal_mul, ENNReal.toReal_ofReal hPos,
    ENNReal.toReal_ofReal (Real.rpow_nonneg h1t.le _)]
  ring

/-- Negative-side `\gamma_-` for `piecewiseNuAlpha`: equals `aNeg * (-gammaConst α ρ)`. -/
theorem gammaMinus_piecewiseNuAlpha {α aPos aNeg aPM aMP ρ : ℝ} (hNeg : 0 ≤ aNeg) :
    gammaMinus α (piecewiseNuAlpha α aPos aNeg aPM aMP) ρ = aNeg * (-gammaConst α ρ) := by
  rw [gammaMinus_def, neg_gammaConst_eq_integral, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [piecewiseNuAlpha_neg_one_of_neg _ _ _ _ _ ht.1, nuAlpha_neg, nuAlpha_of_ne α ht.2.ne',
    abs_of_pos h1t, ENNReal.toReal_mul, ENNReal.toReal_ofReal hNeg,
    ENNReal.toReal_ofReal (Real.rpow_nonneg h1t.le _)]
  ring

/-! ### Proposition 5.3 (`proposition: constants nu^a`) -/

private lemma integral_Ioi_one_one_add_rpow_neg {α : ℝ} (hα₀ : 0 < α) :
    ∫ t in Ioi (1 : ℝ), (1 + t) ^ (-α - 1) = 1 / (α * 2 ^ α) := by
  have himg : (fun t : ℝ ↦ 1 + t) '' Ioi (1 : ℝ) = Ioi (2 : ℝ) := by
    ext u
    refine ⟨fun ⟨t, ht, h⟩ ↦ mem_Ioi.mpr (by rw [← h]; linarith [mem_Ioi.mp ht]),
      fun hu ↦ ⟨u - 1, mem_Ioi.mpr (by linarith [mem_Ioi.mp hu]), by ring⟩⟩
  have hderiv : ∀ t ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ 1 + x) 1 (Ioi 1) t :=
    fun t _ ↦ ((hasDerivAt_id t).const_add 1).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ 1 + t) (Ioi (1 : ℝ)) := fun _ _ _ _ h ↦ add_left_cancel h
  have hshift : ∫ u in Ioi (2 : ℝ), u ^ (-α - 1) = ∫ t in Ioi (1 : ℝ), (1 + t) ^ (-α - 1) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    simp
  rw [← hshift, integral_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) two_pos,
    show -α - 1 + 1 = -α by ring, Real.rpow_neg two_pos.le]
  field_simp [hα₀.ne', (Real.rpow_pos_of_pos two_pos α).ne']

private lemma integral_Ioc_one_add_rpow_neg {α : ℝ} (hα₀ : 0 < α) :
    ∫ t in Ioc (0 : ℝ) 1, (1 + t) ^ (-α - 1) = 1 / α - 1 / (α * 2 ^ α) := by
  have hint := integrableOn_Ioi_one_add_rpow_neg hα₀
  have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one, integral_Ioi_one_add_rpow_neg hα₀,
    integral_Ioi_one_one_add_rpow_neg hα₀] at hsplit
  linarith

private lemma integral_Ioo_rpow_mid_eq_Ioi_one {α : ℝ} :
    ∫ t in Ioo (0 : ℝ) 1, t ^ ((α - 1) / 2) * (1 + t) ^ (-α - 1) =
      ∫ u in Ioi (1 : ℝ), u ^ ((α - 1) / 2) * (1 + u) ^ (-α - 1) := by
  have himg : (fun u : ℝ ↦ u⁻¹) '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext t
    refine ⟨?_, fun ht ↦ ⟨t⁻¹, (one_lt_inv₀ ht.1).mpr ht.2, inv_inv t⟩⟩
    rintro ⟨u, hu, rfl⟩
    exact ⟨inv_pos.mpr (zero_lt_one.trans hu), inv_lt_one_of_one_lt₀ hu⟩
  have hderiv : ∀ u ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(u ^ 2)⁻¹) (Ioi 1) u :=
    fun u hu ↦ (hasDerivAt_inv (zero_lt_one.trans hu).ne').hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ u⁻¹) (Ioi (1 : ℝ)) := fun _ _ _ _ h ↦ inv_injective h
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := zero_lt_one.trans hu
  have h1u : 1 + u⁻¹ = (1 + u) * u⁻¹ := by field_simp [hu0.ne']; ring
  simp only [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0))]
  rw [h1u, Real.mul_rpow (by linarith) (inv_pos.mpr hu0).le, Real.inv_rpow hu0.le,
    Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le, ← Real.rpow_neg hu0.le,
    show (u ^ 2)⁻¹ = u ^ (-2 : ℝ) by
      rw [Real.rpow_neg hu0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  have hexp : u ^ (-2 : ℝ) * u ^ (-((α - 1) / 2)) * u ^ (-(-α - 1)) = u ^ ((α - 1) / 2) := by
    rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; congr 1; ring
  linear_combination (1 + u) ^ (-α - 1) * hexp

private lemma integral_Ioc_and_Ioi_rpow_mid {α : ℝ} (hα₀ : 0 < α) :
    ∫ t in Ioc (0 : ℝ) 1, t ^ ((α - 1) / 2) * (1 + t) ^ (-α - 1) =
        ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2) / 2 ∧
      ∫ t in Ioi (1 : ℝ), t ^ ((α - 1) / 2) * (1 + t) ^ (-α - 1) =
        ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2) / 2 := by
  have hint := integrableOn_Ioi_rpow_mul_one_add_rpow_neg (α := α) (ρ := (α - 1) / 2)
    (by linarith) (by linarith)
  have htot := integral_Ioi_rpow_mul_one_add_rpow_neg (α := α) (ρ := (α - 1) / 2)
    (by linarith) (by linarith)
  rw [show (α - 1) / 2 + 1 = (α + 1) / 2 by ring,
    show α - (α - 1) / 2 = (α + 1) / 2 by ring] at htot
  have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one, htot] at hsplit
  have heq : ∫ t in Ioc (0 : ℝ) 1, t ^ ((α - 1) / 2) * (1 + t) ^ (-α - 1) =
      ∫ t in Ioi (1 : ℝ), t ^ ((α - 1) / 2) * (1 + t) ^ (-α - 1) := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioo_rpow_mid_eq_Ioi_one]
  constructor <;> linarith

private lemma piecewiseNuAlpha_one_neg_toReal {α aPos aNeg aPM aMP t : ℝ} (hPM : 0 ≤ aPM)
    (hMP : 0 ≤ aMP) (ht : 0 < t) :
    (piecewiseNuAlpha α aPos aNeg aPM aMP 1 (-t)).toReal =
      (if t ≤ 1 then aPM else aMP) * (1 + t) ^ (-α - 1) := by
  rw [piecewiseNuAlpha_one_neg _ _ _ _ _ ht, nuAlpha_of_ne α (by linarith), sub_neg_eq_add,
    abs_of_pos (by linarith : (0 : ℝ) < 1 + t), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by split_ifs <;> assumption),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)]

private lemma piecewiseNuAlpha_neg_one_pos_toReal {α aPos aNeg aPM aMP t : ℝ} (hPM : 0 ≤ aPM)
    (hMP : 0 ≤ aMP) (ht : 0 < t) :
    (piecewiseNuAlpha α aPos aNeg aPM aMP (-1) t).toReal =
      (if 1 ≤ t then aPM else aMP) * (1 + t) ^ (-α - 1) := by
  have h1t : |-1 - t| = 1 + t := by
    rw [show (-1 : ℝ) - t = -(1 + t) by ring, abs_neg, abs_of_pos (by linarith)]
  rw [piecewiseNuAlpha_neg_one_pos _ _ _ _ _ ht, nuAlpha_of_ne α (by linarith), h1t,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by split_ifs <;> assumption),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)]

private lemma integral_Ioi_mul_piecewiseNuAlpha_one_neg {α aPos aNeg aPM aMP : ℝ}
    (hPM : 0 ≤ aPM) (hMP : 0 ≤ aMP) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun t ↦ g t * (1 + t) ^ (-α - 1)) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), g t * (piecewiseNuAlpha α aPos aNeg aPM aMP 1 (-t)).toReal =
      aPM * (∫ t in Ioc (0 : ℝ) 1, g t * (1 + t) ^ (-α - 1)) +
        aMP * (∫ t in Ioi (1 : ℝ), g t * (1 + t) ^ (-α - 1)) := by
  have heq1 : EqOn (fun t ↦ aPM * (g t * (1 + t) ^ (-α - 1)))
      (fun t ↦ g t * (piecewiseNuAlpha α aPos aNeg aPM aMP 1 (-t)).toReal) (Ioc (0 : ℝ) 1) :=
    fun t ht ↦ by
      dsimp only
      rw [piecewiseNuAlpha_one_neg_toReal hPM hMP ht.1, ite_eq_left ht.2]; ring
  have heq2 : EqOn (fun t ↦ aMP * (g t * (1 + t) ^ (-α - 1)))
      (fun t ↦ g t * (piecewiseNuAlpha α aPos aNeg aPM aMP 1 (-t)).toReal) (Ioi (1 : ℝ)) :=
    fun t ht ↦ by
      dsimp only
      rw [piecewiseNuAlpha_one_neg_toReal hPM hMP (zero_lt_one.trans ht),
        ite_eq_right (not_le_of_gt ht)]; ring
  have h1 := IntegrableOn.congr_fun ((hg.mono_set Ioc_subset_Ioi_self).const_mul aPM) heq1
    measurableSet_Ioc
  have h2 := IntegrableOn.congr_fun ((hg.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul aMP) heq2
    measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2,
    ← integral_const_mul, ← integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioc heq1.symm,
    setIntegral_congr_fun measurableSet_Ioi heq2.symm]

private lemma integral_Ioi_mul_piecewiseNuAlpha_neg_one_pos {α aPos aNeg aPM aMP : ℝ}
    (hPM : 0 ≤ aPM) (hMP : 0 ≤ aMP) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun t ↦ g t * (1 + t) ^ (-α - 1)) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), g t * (piecewiseNuAlpha α aPos aNeg aPM aMP (-1) t).toReal =
      aMP * (∫ t in Ioc (0 : ℝ) 1, g t * (1 + t) ^ (-α - 1)) +
        aPM * (∫ t in Ioi (1 : ℝ), g t * (1 + t) ^ (-α - 1)) := by
  have heq1 : EqOn (fun t ↦ aMP * (g t * (1 + t) ^ (-α - 1)))
      (fun t ↦ g t * (piecewiseNuAlpha α aPos aNeg aPM aMP (-1) t).toReal) (Ioo (0 : ℝ) 1) :=
    fun t ht ↦ by
      dsimp only
      rw [piecewiseNuAlpha_neg_one_pos_toReal hPM hMP ht.1, ite_eq_right (not_le_of_gt ht.2)]; ring
  have heq2 : EqOn (fun t ↦ aPM * (g t * (1 + t) ^ (-α - 1)))
      (fun t ↦ g t * (piecewiseNuAlpha α aPos aNeg aPM aMP (-1) t).toReal) (Ici (1 : ℝ)) :=
    fun t ht ↦ by
      dsimp only
      rw [piecewiseNuAlpha_neg_one_pos_toReal hPM hMP (zero_lt_one.trans_le ht),
        ite_eq_left (mem_Ici.mp ht)]; ring
  have h1 := IntegrableOn.congr_fun ((hg.mono_set Ioo_subset_Ioi_self).const_mul aMP) heq1
    measurableSet_Ioo
  have h2 := IntegrableOn.congr_fun ((hg.mono_set (Ici_subset_Ioi.mpr zero_lt_one)).const_mul aPM)
    heq2 measurableSet_Ici
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_one, setIntegral_union hdisj measurableSet_Ici h1 h2,
    integral_Ioc_eq_integral_Ioo, ← integral_Ici_eq_integral_Ioi,
    ← integral_const_mul, ← integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioo heq1.symm,
    setIntegral_congr_fun measurableSet_Ici heq2.symm]

/-- For `0 < α` and `0 ≤ aPM, aMP`,
`∫ t in Ioi 0, (piecewiseNuAlpha α aPos aNeg aPM aMP 1 (-t)).toReal =`
`aPM / α + (aMP - aPM) / (α * 2 ^ α)`. -/
theorem integral_Ioi_piecewiseNuAlpha_one_neg {α aPos aNeg aPM aMP : ℝ} (hα₀ : 0 < α)
    (hPM : 0 ≤ aPM) (hMP : 0 ≤ aMP) :
    ∫ t in Ioi (0 : ℝ), (piecewiseNuAlpha α aPos aNeg aPM aMP 1 (-t)).toReal =
      aPM / α + (aMP - aPM) / (α * 2 ^ α) := by
  have h := integral_Ioi_mul_piecewiseNuAlpha_one_neg (α := α) (aPos := aPos) (aNeg := aNeg)
    hPM hMP (g := fun _ ↦ 1) (by simpa using integrableOn_Ioi_one_add_rpow_neg hα₀)
  simp only [one_mul] at h
  rw [h, integral_Ioc_one_add_rpow_neg hα₀, integral_Ioi_one_one_add_rpow_neg hα₀]; ring

/-- For `0 < α` and `0 ≤ aPM, aMP`,
`∫ t in Ioi 0, (piecewiseNuAlpha α aPos aNeg aPM aMP (-1) t).toReal =`
`aMP / α + (aPM - aMP) / (α * 2 ^ α)`. -/
theorem integral_Ioi_piecewiseNuAlpha_neg_one_pos {α aPos aNeg aPM aMP : ℝ} (hα₀ : 0 < α)
    (hPM : 0 ≤ aPM) (hMP : 0 ≤ aMP) :
    ∫ t in Ioi (0 : ℝ), (piecewiseNuAlpha α aPos aNeg aPM aMP (-1) t).toReal =
      aMP / α + (aPM - aMP) / (α * 2 ^ α) := by
  have h := integral_Ioi_mul_piecewiseNuAlpha_neg_one_pos (α := α) (aPos := aPos) (aNeg := aNeg)
    hPM hMP (g := fun _ ↦ 1) (by simpa using integrableOn_Ioi_one_add_rpow_neg hα₀)
  simp only [one_mul] at h
  rw [h, integral_Ioc_one_add_rpow_neg hα₀, integral_Ioi_one_one_add_rpow_neg hα₀]; ring

/-- For `0 < α` and `0 ≤ aPM, aMP`,
`∫ t in Ioi 0, t ^ ((α - 1) / 2) * (piecewiseNuAlpha α aPos aNeg aPM aMP 1 (-t)).toReal =`
`(aPM + aMP) / 2 * beta ((α + 1) / 2) ((α + 1) / 2)`. -/
theorem integral_Ioi_rpow_mid_mul_piecewiseNuAlpha_one_neg {α aPos aNeg aPM aMP : ℝ} (hα₀ : 0 < α)
    (hPM : 0 ≤ aPM) (hMP : 0 ≤ aMP) :
    ∫ t in Ioi (0 : ℝ),
        t ^ ((α - 1) / 2) * (piecewiseNuAlpha α aPos aNeg aPM aMP 1 (-t)).toReal =
      (aPM + aMP) / 2 * ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2) := by
  have h := integral_Ioi_mul_piecewiseNuAlpha_one_neg (α := α) (aPos := aPos) (aNeg := aNeg)
    hPM hMP (g := fun t ↦ t ^ ((α - 1) / 2))
    (integrableOn_Ioi_rpow_mul_one_add_rpow_neg (by linarith) (by linarith))
  obtain ⟨hmid1, hmid2⟩ := integral_Ioc_and_Ioi_rpow_mid hα₀
  rw [h, hmid1, hmid2]; ring

/-- For `0 < α` and `0 ≤ aPM, aMP`,
`∫ t in Ioi 0, t ^ ((α - 1) / 2) * (piecewiseNuAlpha α aPos aNeg aPM aMP (-1) t).toReal =`
`(aPM + aMP) / 2 * beta ((α + 1) / 2) ((α + 1) / 2)`. -/
theorem integral_Ioi_rpow_mid_mul_piecewiseNuAlpha_neg_one_pos {α aPos aNeg aPM aMP : ℝ}
    (hα₀ : 0 < α) (hPM : 0 ≤ aPM) (hMP : 0 ≤ aMP) :
    ∫ t in Ioi (0 : ℝ),
        t ^ ((α - 1) / 2) * (piecewiseNuAlpha α aPos aNeg aPM aMP (-1) t).toReal =
      (aPM + aMP) / 2 * ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2) := by
  have h := integral_Ioi_mul_piecewiseNuAlpha_neg_one_pos (α := α) (aPos := aPos) (aNeg := aNeg)
    hPM hMP (g := fun t ↦ t ^ ((α - 1) / 2))
    (integrableOn_Ioi_rpow_mul_one_add_rpow_neg (by linarith) (by linarith))
  obtain ⟨hmid1, hmid2⟩ := integral_Ioc_and_Ioi_rpow_mid hα₀
  rw [h, hmid1, hmid2]; ring

/-- Explicit formula for `constPlus α (piecewiseNuAlpha α aPos aNeg aPM aMP) r ((α - 1) / 2)`
when `0 < α < 2`, `0 ≤ aPos, aPM, aMP`, and `r : ℝ`. -/
theorem constPlus_piecewiseNuAlpha_mid {α aPos aNeg aPM aMP r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hPos : 0 ≤ aPos) (hPM : 0 ≤ aPM) (hMP : 0 ≤ aMP) :
    constPlus α (piecewiseNuAlpha α aPos aNeg aPM aMP) r ((α - 1) / 2) =
      ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2) *
          (aPos / Real.sin (Real.pi * α / 2) - r * ((aPM + aMP) / 2)) +
        (aPM - aPos) / α + (aMP - aPM) / (α * 2 ^ α) := by
  rw [constPlus_def, gammaPlus_piecewiseNuAlpha hPos, neg_gammaConst_mid_eq hα₀ hα₂,
    integral_Ioi_piecewiseNuAlpha_one_neg hα₀ hPM hMP,
    integral_Ioi_rpow_mid_mul_piecewiseNuAlpha_one_neg hα₀ hPM hMP]
  ring

/-- Explicit formula for `constMinus α (piecewiseNuAlpha α aPos aNeg aPM aMP) r ((α - 1) / 2)`
when `0 < α < 2`, `0 ≤ aNeg, aPM, aMP`, and `r : ℝ`. -/
theorem constMinus_piecewiseNuAlpha_mid {α aPos aNeg aPM aMP r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hNeg : 0 ≤ aNeg) (hPM : 0 ≤ aPM) (hMP : 0 ≤ aMP) :
    constMinus α (piecewiseNuAlpha α aPos aNeg aPM aMP) r ((α - 1) / 2) =
      ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2) *
          (aNeg / Real.sin (Real.pi * α / 2) - r⁻¹ * ((aPM + aMP) / 2)) +
        (aMP - aNeg) / α + (aPM - aMP) / (α * 2 ^ α) := by
  rw [constMinus_def, gammaMinus_piecewiseNuAlpha hNeg, neg_gammaConst_mid_eq hα₀ hα₂,
    integral_Ioi_piecewiseNuAlpha_neg_one_pos hα₀ hPM hMP,
    integral_Ioi_rpow_mid_mul_piecewiseNuAlpha_neg_one_pos hα₀ hPM hMP]
  ring

/-! ### Section 5.2: Servadei–Valdinoci kernel, form, and constants -/

/-- The Servadei–Valdinoci homogeneous kernel
`piecewiseNuAlpha α (fracLapConst α) 0 (fracLapConst α) (fracLapConst α)`. -/
noncomputable def servadeiValdinociKernel (α : ℝ) : ℝ → ℝ → ℝ≥0∞ :=
  piecewiseNuAlpha α (fracLapConst α) 0 (fracLapConst α) (fracLapConst α)

/-- Defining formula for `servadeiValdinociKernel`. -/
theorem servadeiValdinociKernel_def (α : ℝ) :
    servadeiValdinociKernel α =
      piecewiseNuAlpha α (fracLapConst α) 0 (fracLapConst α) (fracLapConst α) := rfl

/-- For `0 < α < 2`, `servadeiValdinociKernel α` belongs to `K_\alpha`. -/
theorem isHomogKernel_servadeiValdinociKernel {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    IsHomogKernel α (servadeiValdinociKernel α) :=
  have hA : 0 ≤ fracLapConst α := (fracLapConst_pos hα₀ hα₂).le
  isHomogKernel_piecewiseNuAlpha hA le_rfl hA hA

/-- For `0 < α < 2`, `servadeiValdinociKernel α` is irreducible. -/
theorem isIrreducibleKernel_servadeiValdinociKernel {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    IsIrreducibleKernel α (servadeiValdinociKernel α) :=
  isIrreducibleKernel_piecewiseNuAlpha_iff.mpr (Or.inl (fracLapConst_pos hα₀ hα₂))

/-- The open half-space union `U := {(x, y) ∈ ℝ² | 0 < x ∨ 0 < y}` serving as the integration
domain of `servadeiValdinociForm`. -/
def servadeiValdinociRegion : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2}

/-- Membership characterization for `servadeiValdinociRegion`. -/
theorem mem_servadeiValdinociRegion_iff {p : ℝ × ℝ} :
    p ∈ servadeiValdinociRegion ↔ 0 < p.1 ∨ 0 < p.2 := Iff.rfl

/-- The Servadei–Valdinoci quadratic form
`2⁻¹ * ENNReal.ofReal (fracLapConst α) * ∫⁻ p in servadeiValdinociRegion, ...`. -/
noncomputable def servadeiValdinociForm (α : ℝ) (u : ℝ → ℝ) : ℝ≥0∞ :=
  2⁻¹ * ENNReal.ofReal (fracLapConst α) *
    ∫⁻ p in servadeiValdinociRegion, ENNReal.ofReal ((u p.1 - u p.2) ^ 2) * nuAlpha α p.1 p.2

/-- Defining formula for `servadeiValdinociForm`. -/
theorem servadeiValdinociForm_def (α : ℝ) (u : ℝ → ℝ) :
    servadeiValdinociForm α u =
      2⁻¹ * ENNReal.ofReal (fracLapConst α) *
        ∫⁻ p in servadeiValdinociRegion,
          ENNReal.ofReal ((u p.1 - u p.2) ^ 2) * nuAlpha α p.1 p.2 := rfl

/-- For `0 < α < 2` and measurable `u : ℝ → ℝ`, `quadDirichletForm (servadeiValdinociKernel α) u`
equals `servadeiValdinociForm α u`. -/
theorem quadDirichletForm_servadeiValdinociKernel {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    {u : ℝ → ℝ} (hu : Measurable u) :
    quadDirichletForm (servadeiValdinociKernel α) u = servadeiValdinociForm α u := by
  have hk_meas : Measurable (Function.uncurry (servadeiValdinociKernel α)) :=
    (isHomogKernel_servadeiValdinociKernel hα₀ hα₂).measurable
  have hsq_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((u p.1 - u p.2) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (((hu.comp measurable_fst).sub (hu.comp measurable_snd)).pow_const 2)
  have hf_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal ((u p.1 - u p.2) ^ 2) * servadeiValdinociKernel α p.1 p.2) :=
    hsq_meas.mul hk_meas
  have hU_meas : MeasurableSet servadeiValdinociRegion :=
    ((isOpen_lt continuous_const continuous_fst).union
      (isOpen_lt continuous_const continuous_snd)).measurableSet
  have hg_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal ((u p.1 - u p.2) ^ 2) * nuAlpha α p.1 p.2) :=
    hsq_meas.mul (measurable_nuAlpha α)
  rw [quadDirichletForm_eq, servadeiValdinociForm_def, mul_assoc]
  congr 1
  have hprod : ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal ((u x - u y) ^ 2) * servadeiValdinociKernel α x y =
      ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal ((u p.1 - u p.2) ^ 2) * servadeiValdinociKernel α p.1 p.2 := by
    rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ hf_meas.aemeasurable]
  rw [hprod, ← lintegral_const_mul _ hg_meas, ← lintegral_indicator hU_meas]
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : p ∈ servadeiValdinociRegion
  · rw [indicator_of_mem hp, servadeiValdinociKernel_def, piecewiseNuAlpha_def]
    have hnot : ¬ (p.1 ≤ 0 ∧ p.2 ≤ 0) := fun ⟨h1, h2⟩ ↦
      (mem_servadeiValdinociRegion_iff.mp hp).elim (fun h ↦ by linarith) (fun h ↦ by linarith)
    by_cases hpos : 0 ≤ p.1 ∧ 0 ≤ p.2
    · rw [ite_eq_left hpos]; ring
    · rw [ite_eq_right hpos, ite_eq_right hnot, ite_self]; ring
  · rw [indicator_of_notMem hp, servadeiValdinociKernel_def, piecewiseNuAlpha_def]
    have hle : p.1 ≤ 0 ∧ p.2 ≤ 0 := by
      rw [mem_servadeiValdinociRegion_iff, not_or, not_lt, not_lt] at hp; exact hp
    by_cases hpos : 0 ≤ p.1 ∧ 0 ≤ p.2
    · have hp1 : p.1 = 0 := le_antisymm hle.1 hpos.1
      have hp2 : p.2 = 0 := le_antisymm hle.2 hpos.2
      simp [hp1, hp2]
    · rw [ite_eq_right hpos, ite_eq_left hle, ENNReal.ofReal_zero, mul_zero, mul_zero]

/-- Positive-side critical Servadei–Valdinoci Hardy constant `Z_+(\alpha, r)`. -/
noncomputable def svConstPlus (α r : ℝ) : ℝ :=
  constPlus α (servadeiValdinociKernel α) r ((α - 1) / 2)

/-- Defining formula for `svConstPlus`. -/
theorem svConstPlus_def (α r : ℝ) :
    svConstPlus α r = constPlus α (servadeiValdinociKernel α) r ((α - 1) / 2) := rfl

/-- Negative-side critical Servadei–Valdinoci Hardy constant `Z_-(\alpha, r)`. -/
noncomputable def svConstMinus (α r : ℝ) : ℝ :=
  constMinus α (servadeiValdinociKernel α) r ((α - 1) / 2)

/-- Defining formula for `svConstMinus`. -/
theorem svConstMinus_def (α r : ℝ) :
    svConstMinus α r = constMinus α (servadeiValdinociKernel α) r ((α - 1) / 2) := rfl

/-- Explicit evaluation of `svConstPlus α r` for `0 < α < 2` and `r : ℝ`:
`svConstPlus α r = fracLapConst α * beta ((α + 1) / 2) ((α + 1) / 2) * ((sin (π * α / 2))⁻¹ - r)`.
-/
theorem svConstPlus_eq {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (r : ℝ) :
    svConstPlus α r =
      fracLapConst α * ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2) *
        ((Real.sin (Real.pi * α / 2))⁻¹ - r) := by
  have hA : 0 ≤ fracLapConst α := (fracLapConst_pos hα₀ hα₂).le
  rw [svConstPlus_def, servadeiValdinociKernel_def,
    constPlus_piecewiseNuAlpha_mid hα₀ hα₂ hA hA hA]
  ring

/-- Explicit evaluation of `svConstMinus α r` for `0 < α < 2` and `r : ℝ`:
`svConstMinus α r = fracLapConst α * (α⁻¹ - r⁻¹ * beta ((α + 1) / 2) ((α + 1) / 2))`. -/
theorem svConstMinus_eq {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (r : ℝ) :
    svConstMinus α r =
      fracLapConst α * (α⁻¹ - r⁻¹ * ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2)) := by
  have hA : 0 ≤ fracLapConst α := (fracLapConst_pos hα₀ hα₂).le
  rw [svConstMinus_def, servadeiValdinociKernel_def,
    constMinus_piecewiseNuAlpha_mid hα₀ hα₂ le_rfl hA hA]
  ring

/-- The positivity interval
`U(\alpha) := (\alpha B((\alpha + 1)/2, (\alpha + 1)/2), (\sin(\pi\alpha/2))^{-1})`. -/
noncomputable def svPosInterval (α : ℝ) : Set ℝ :=
  Ioo (α * ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2)) (Real.sin (Real.pi * α / 2))⁻¹

/-- Defining formula for `svPosInterval`. -/
theorem svPosInterval_def (α : ℝ) :
    svPosInterval α =
      Ioo (α * ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2))
        (Real.sin (Real.pi * α / 2))⁻¹ := rfl

/-- For `0 < α < 2` and `0 < r`, both `svConstPlus α r` and `svConstMinus α r` are strictly
positive if and only if `r ∈ svPosInterval α`. -/
theorem svConst_pos_iff_mem_svPosInterval {α r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 < r) :
    (0 < svConstPlus α r ∧ 0 < svConstMinus α r) ↔ r ∈ svPosInterval α := by
  have hA : 0 < fracLapConst α := fracLapConst_pos hα₀ hα₂
  have hb : 0 < ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2) :=
    ProbabilityTheory.beta_pos (by linarith) (by linarith)
  rw [svConstPlus_eq hα₀ hα₂, svConstMinus_eq hα₀ hα₂, svPosInterval_def, mem_Ioo,
    mul_pos_iff_of_pos_left (mul_pos hA hb), mul_pos_iff_of_pos_left hA, sub_pos, sub_pos,
    and_comm]
  refine and_congr_left fun _ ↦ ?_
  rw [inv_mul_eq_div, div_lt_iff₀ hr, mul_comm α⁻¹ r, ← div_eq_mul_inv, lt_div_iff₀ hα₀, mul_comm]

/-- For `\alpha \in (0, 2) \setminus \{1\}`, the lower endpoint of `svPosInterval α` is strictly
smaller than the upper endpoint:
`\alpha B((\alpha + 1)/2, (\alpha + 1)/2) < (\sin(\pi\alpha/2))⁻¹`. -/
theorem mul_beta_mid_lt_inv_sin_of_ne_one {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hα₁ : α ≠ 1) :
    α * ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2) < (Real.sin (Real.pi * α / 2))⁻¹ := by
  let b := ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2)
  let s := Real.sin (Real.pi * α / 2)
  let r₁ := s⁻¹
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hr₁ : 0 < r₁ := inv_pos.mpr hs
  have hgam_pos : 0 < -gammaConst α ((α - 1) / 2) := by
    rw [neg_gammaConst_eq_integral]
    have hint : IntegrableOn (fun t : ℝ ↦
        (1 - t ^ ((α - 1) / 2)) * (1 - t ^ (α - 1 - (α - 1) / 2)) * (1 - t) ^ (-α - 1))
        (Ioo (0 : ℝ) 1) := by
      refine (integrableOn_gammaConst hα₀ hα₂ (by linarith : -1 < (α - 1) / 2)
        (by linarith : (α - 1) / 2 < α)).neg.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      rw [Pi.neg_apply, ← neg_div,
        show -((t ^ ((α - 1) / 2) - 1) * (1 - t ^ (α - 1 - (α - 1) / 2))) =
          (1 - t ^ ((α - 1) / 2)) * (1 - t ^ (α - 1 - (α - 1) / 2)) by ring,
        div_eq_mul_inv, ← Real.rpow_neg h1t.le, show -(α + 1) = -α - 1 by ring]
    have hpos : ∀ t ∈ Ioo (0 : ℝ) 1,
        0 < (1 - t ^ ((α - 1) / 2)) * (1 - t ^ (α - 1 - (α - 1) / 2)) * (1 - t) ^ (-α - 1) := by
      intro t ht
      rw [show α - 1 - (α - 1) / 2 = (α - 1) / 2 by ring, ← sq]
      have hne : t ^ ((α - 1) / 2) ≠ 1 := by
        rcases lt_or_gt_of_ne hα₁ with hlt | hgt
        · exact (Real.one_lt_rpow_of_pos_of_lt_one_of_neg ht.1 ht.2 (by linarith)).ne'
        · exact (Real.rpow_lt_one ht.1.le ht.2 (by linarith)).ne
      exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))
        (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ (hpos t ht).le)) hint]
    have hsupp : Ioo (0 : ℝ) 1 ⊆ Function.support (fun t : ℝ ↦
        (1 - t ^ ((α - 1) / 2)) * (1 - t ^ (α - 1 - (α - 1) / 2)) * (1 - t) ^ (-α - 1)) ∩
        Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨(hpos t ht).ne', ht⟩
    calc (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) 1) := by simp [Real.volume_Ioo]
      _ ≤ volume _ := measure_mono hsupp
  have hI2_nonneg : 0 ≤ ∫ t in Ioi (0 : ℝ), (1 - r₁ * t ^ ((α - 1) / 2)) ^ 2 * (1 + t) ^ (-α - 1) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)
  have hint0 := integrableOn_Ioi_one_add_rpow_neg hα₀
  have hint1 : IntegrableOn (fun t : ℝ ↦ (2 * r₁) * (t ^ ((α - 1) / 2) * (1 + t) ^ (-α - 1)))
      (Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_rpow_mul_one_add_rpow_neg (α := α) (ρ := (α - 1) / 2)
      (by linarith) (by linarith)).const_mul (2 * r₁)
  have hint2 : IntegrableOn (fun t : ℝ ↦ r₁ ^ 2 * (t ^ (α - 1) * (1 + t) ^ (-α - 1)))
      (Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_rpow_mul_one_add_rpow_neg (α := α) (ρ := α - 1)
      (by linarith) (by linarith)).const_mul (r₁ ^ 2)
  have hint01 : IntegrableOn
      (fun t : ℝ ↦ (1 + t) ^ (-α - 1) - (2 * r₁) * (t ^ ((α - 1) / 2) * (1 + t) ^ (-α - 1)))
      (Ioi (0 : ℝ)) := hint0.sub hint1
  have hbeta_one : ProbabilityTheory.beta α 1 = 1 / α := by
    rw [ProbabilityTheory.beta, Real.Gamma_one, mul_one, Real.Gamma_add_one hα₀.ne']
    field_simp [hα₀.ne', (Real.Gamma_pos_of_pos hα₀).ne']
  have hI2_eq : ∫ t in Ioi (0 : ℝ), (1 - r₁ * t ^ ((α - 1) / 2)) ^ 2 * (1 + t) ^ (-α - 1) =
      1 / α - 2 * r₁ * b + r₁ ^ 2 * (1 / α) := by
    have hcongr : ∫ t in Ioi (0 : ℝ), (1 - r₁ * t ^ ((α - 1) / 2)) ^ 2 * (1 + t) ^ (-α - 1) =
        ∫ t in Ioi (0 : ℝ), ((1 + t) ^ (-α - 1) -
          (2 * r₁) * (t ^ ((α - 1) / 2) * (1 + t) ^ (-α - 1)) +
          r₁ ^ 2 * (t ^ (α - 1) * (1 + t) ^ (-α - 1))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have hsq : (t ^ ((α - 1) / 2)) ^ 2 = t ^ (α - 1) := by
        rw [← Real.rpow_mul_natCast (mem_Ioi.mp ht).le, Nat.cast_ofNat,
          div_mul_cancel₀ _ two_ne_zero]
      linear_combination (r₁ ^ 2 * (1 + t) ^ (-α - 1)) * hsq
    have hmid_int := integral_Ioi_rpow_mul_one_add_rpow_neg (α := α) (ρ := (α - 1) / 2)
      (by linarith) (by linarith)
    have htop_int := integral_Ioi_rpow_mul_one_add_rpow_neg (α := α) (ρ := α - 1)
      (by linarith) (by linarith)
    rw [hcongr, integral_add hint01 hint2, integral_sub hint0 hint1, integral_const_mul,
      integral_const_mul, integral_Ioi_one_add_rpow_neg hα₀, hmid_int, htop_int,
      show (α - 1) / 2 + 1 = (α + 1) / 2 by ring, show α - (α - 1) / 2 = (α + 1) / 2 by ring,
      show α - 1 + 1 = α by ring, show α - (α - 1) = 1 by ring, hbeta_one]
  have hsum_pos : 0 < (-gammaConst α ((α - 1) / 2)) +
      ∫ t in Ioi (0 : ℝ), (1 - r₁ * t ^ ((α - 1) / 2)) ^ 2 * (1 + t) ^ (-α - 1) :=
    add_pos_of_pos_of_nonneg hgam_pos hI2_nonneg
  rw [neg_gammaConst_mid_eq hα₀ hα₂, hI2_eq] at hsum_pos
  have hsimp : b / s - 1 / α + (1 / α - 2 * r₁ * b + r₁ ^ 2 * (1 / α)) =
      r₁ * (r₁ - α * b) / α := by
    dsimp only [r₁]; field_simp [hs.ne', hα₀.ne']; ring
  change 0 < b / s - 1 / α + (1 / α - 2 * r₁ * b + r₁ ^ 2 * (1 / α)) at hsum_pos
  rw [hsimp, div_pos_iff_of_pos_right hα₀, mul_pos_iff_of_pos_left hr₁, sub_pos] at hsum_pos
  exact hsum_pos

private lemma beta_one_one : ProbabilityTheory.beta ((1 + 1) / 2 : ℝ) ((1 + 1) / 2) = 1 := by
  rw [show ((1 + 1) / 2 : ℝ) = 1 by norm_num, ProbabilityTheory.beta, Real.Gamma_one,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
  norm_num

/-- For `0 < α < 2`, `svPosInterval α` is empty if and only if `α = 1`. -/
theorem svPosInterval_eq_empty_iff {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    svPosInterval α = ∅ ↔ α = 1 := by
  constructor
  · intro hempty
    by_contra hα₁
    have hne : (svPosInterval α).Nonempty :=
      nonempty_Ioo.mpr (mul_beta_mid_lt_inv_sin_of_ne_one hα₀ hα₂ hα₁)
    exact hne.ne_empty hempty
  · rintro rfl
    rw [svPosInterval_def, beta_one_one, one_mul, mul_one, Real.sin_pi_div_two, inv_one, Ioo_self]

/-- The symmetric critical Servadei–Valdinoci Hardy constant `D(α)` obtained by balancing
`svConstPlus α r` and `svConstMinus α r`. -/
noncomputable def svSymConst (α : ℝ) : ℝ :=
  let b := ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2)
  2⁻¹ * fracLapConst α * b *
    ((Real.sin (Real.pi * α / 2))⁻¹ + (α * b)⁻¹ -
      Real.sqrt (4 + ((Real.sin (Real.pi * α / 2))⁻¹ - (α * b)⁻¹) ^ 2))

/-- Defining formula for `svSymConst`. -/
theorem svSymConst_def (α : ℝ) :
    svSymConst α =
      let b := ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2)
      2⁻¹ * fracLapConst α * b *
        ((Real.sin (Real.pi * α / 2))⁻¹ + (α * b)⁻¹ -
          Real.sqrt (4 + ((Real.sin (Real.pi * α / 2))⁻¹ - (α * b)⁻¹) ^ 2)) := rfl

/-- The explicit balancing parameter `r_0(\alpha)` realizing `Z_+(\alpha, r_0) = Z_-(\alpha, r_0)
= D(\alpha)`. -/
noncomputable def svBalancedParam (α : ℝ) : ℝ :=
  let b := ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2)
  let t := ((Real.sin (Real.pi * α / 2))⁻¹ - (α * b)⁻¹) / 2
  t + Real.sqrt (1 + t ^ 2)

/-- Defining formula for `svBalancedParam`. -/
theorem svBalancedParam_def (α : ℝ) :
    svBalancedParam α =
      let b := ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2)
      let t := ((Real.sin (Real.pi * α / 2))⁻¹ - (α * b)⁻¹) / 2
      t + Real.sqrt (1 + t ^ 2) := rfl

/-- The balancing parameter `svBalancedParam α` is strictly positive for every `α : ℝ`. -/
theorem svBalancedParam_pos (α : ℝ) : 0 < svBalancedParam α := by
  rw [svBalancedParam_def]; dsimp only
  set t := ((Real.sin (Real.pi * α / 2))⁻¹ -
    (α * ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2))⁻¹) / 2
  have hlt : |t| < Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  linarith [neg_le_abs t]

private lemma two_mul_sqrt_one_add_sq_half (x : ℝ) :
    2 * Real.sqrt (1 + (x / 2) ^ 2) = Real.sqrt (4 + x ^ 2) := by
  have h4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  calc 2 * Real.sqrt (1 + (x / 2) ^ 2)
      = Real.sqrt 4 * Real.sqrt (1 + (x / 2) ^ 2) := by rw [h4]
    _ = Real.sqrt (4 * (1 + (x / 2) ^ 2)) :=
        (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (1 + (x / 2) ^ 2)).symm
    _ = Real.sqrt (4 + x ^ 2) := by congr 1; ring

/-- At `r = svBalancedParam α`, the positive-side constant `Z_+(\alpha, r_0)` equals
`D(\alpha)`. -/
theorem svConstPlus_svBalancedParam_eq {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    svConstPlus α (svBalancedParam α) = svSymConst α := by
  rw [svConstPlus_eq hα₀ hα₂, svBalancedParam_def, svSymConst_def]
  dsimp only
  set u := (Real.sin (Real.pi * α / 2))⁻¹
  set b := ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2)
  set v := (α * b)⁻¹
  have hsqrt := two_mul_sqrt_one_add_sq_half (u - v)
  linear_combination -(2⁻¹ * fracLapConst α * b) * hsqrt

/-- At `r = svBalancedParam α`, the negative-side constant `Z_-(\alpha, r_0)` equals
`D(\alpha)`. -/
theorem svConstMinus_svBalancedParam_eq {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    svConstMinus α (svBalancedParam α) = svSymConst α := by
  have hb : 0 < ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2) :=
    ProbabilityTheory.beta_pos (by linarith) (by linarith)
  rw [svConstMinus_eq hα₀ hα₂, svBalancedParam_def, svSymConst_def]
  dsimp only
  set u := (Real.sin (Real.pi * α / 2))⁻¹
  set b := ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2)
  set v := (α * b)⁻¹
  set t := (u - v) / 2
  have hinv : (t + Real.sqrt (1 + t ^ 2))⁻¹ = Real.sqrt (1 + t ^ 2) - t := by
    refine inv_eq_of_mul_eq_one_right ?_
    have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have hα_inv : α⁻¹ = b * v := by dsimp only [v]; field_simp [hα₀.ne', hb.ne']
  have hsqrt : 2 * Real.sqrt (1 + t ^ 2) = Real.sqrt (4 + (u - v) ^ 2) :=
    two_mul_sqrt_one_add_sq_half (u - v)
  rw [hinv, hα_inv]
  linear_combination -(2⁻¹ * fracLapConst α * b) * hsqrt

/-- For `\alpha \in (0, 2) \setminus \{1\}`, the symmetric Servadei–Valdinoci Hardy constant
`D(\alpha)` is strictly positive. -/
theorem svSymConst_pos_of_ne_one {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hα₁ : α ≠ 1) :
    0 < svSymConst α := by
  have hA : 0 < fracLapConst α := fracLapConst_pos hα₀ hα₂
  have hb : 0 < ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2) :=
    ProbabilityTheory.beta_pos (by linarith) (by linarith)
  have hs : 0 < Real.sin (Real.pi * α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [svSymConst_def]
  dsimp only
  set u := (Real.sin (Real.pi * α / 2))⁻¹
  set b := ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2)
  set v := (α * b)⁻¹
  have hu : 0 < u := inv_pos.mpr hs
  have hv : 0 < v := inv_pos.mpr (mul_pos hα₀ hb)
  have huv : 1 < u * v := by
    have hlt := mul_beta_mid_lt_inv_sin_of_ne_one hα₀ hα₂ hα₁
    change α * b < u at hlt
    rw [show u * v = u / (α * b) by dsimp only [v]; rw [div_eq_mul_inv]]
    exact (one_lt_div (mul_pos hα₀ hb)).mpr hlt
  have hdiff : 0 < u + v - Real.sqrt (4 + (u - v) ^ 2) := by
    rw [sub_pos, Real.sqrt_lt' (add_pos hu hv)]
    nlinarith
  exact mul_pos (mul_pos (mul_pos (by norm_num) hA) hb) hdiff

/-- For `\alpha \in (0, 2) \setminus \{1\}`, `svBalancedParam α` lies in the positivity interval
`svPosInterval α`. -/
theorem svBalancedParam_mem_svPosInterval {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hα₁ : α ≠ 1) :
    svBalancedParam α ∈ svPosInterval α := by
  rw [← svConst_pos_iff_mem_svPosInterval hα₀ hα₂ (svBalancedParam_pos α),
    svConstPlus_svBalancedParam_eq hα₀ hα₂, svConstMinus_svBalancedParam_eq hα₀ hα₂]
  have hD := svSymConst_pos_of_ne_one hα₀ hα₂ hα₁
  exact ⟨hD, hD⟩

/-- At `\alpha = 1`, `svSymConst 1 = 0`. -/
theorem svSymConst_one : svSymConst 1 = 0 := by
  rw [svSymConst_def]; dsimp only
  rw [beta_one_one, mul_one, mul_one, Real.sin_pi_div_two, inv_one, one_mul, inv_one, sub_self,
    zero_pow two_ne_zero, add_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  ring

/-- At `α = 1` and `r = 1`, `svConstPlus 1 1 = 0`. -/
theorem svConstPlus_one_one : svConstPlus 1 1 = 0 := by
  rw [svConstPlus_eq zero_lt_one one_lt_two, beta_one_one, mul_one, mul_one,
    Real.sin_pi_div_two, inv_one, sub_self, mul_zero]

/-- At `α = 1` and `r = 1`, `svConstMinus 1 1 = 0`. -/
theorem svConstMinus_one_one : svConstMinus 1 1 = 0 := by
  rw [svConstMinus_eq zero_lt_one one_lt_two, beta_one_one, inv_one, one_mul, sub_self, mul_zero]

/-- At `α = 1`, for every `r > 0` with `r ≠ 1`, `svConstPlus 1 r` and `svConstMinus 1 r` are
nonzero and have opposite signs (`svConstPlus 1 r * svConstMinus 1 r < 0`). -/
theorem svConst_one_mul_neg {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    svConstPlus 1 r ≠ 0 ∧ svConstMinus 1 r ≠ 0 ∧ svConstPlus 1 r * svConstMinus 1 r < 0 := by
  have hA : 0 < fracLapConst 1 := fracLapConst_pos zero_lt_one one_lt_two
  have hplus : svConstPlus 1 r = fracLapConst 1 * (1 - r) := by
    rw [svConstPlus_eq zero_lt_one one_lt_two, beta_one_one, mul_one, mul_one,
      Real.sin_pi_div_two, inv_one]
  have hminus : svConstMinus 1 r = fracLapConst 1 * (1 - r⁻¹) := by
    rw [svConstMinus_eq zero_lt_one one_lt_two, beta_one_one, inv_one, mul_one]
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
  have h1ri : 1 - r⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hr1).symm
  rw [hplus, hminus]
  refine ⟨mul_ne_zero hA.ne' h1r, mul_ne_zero hA.ne' h1ri, ?_⟩
  have hprod : fracLapConst 1 * (1 - r) * (fracLapConst 1 * (1 - r⁻¹)) =
      -(fracLapConst 1 ^ 2 * ((1 - r) ^ 2 / r)) := by
    field_simp [hr.ne']; ring
  rw [hprod]
  exact neg_neg_of_pos (mul_pos (sq_pos_of_pos hA) (div_pos (sq_pos_of_ne_zero h1r) hr))

end Papers.arxiv_2608_24389
