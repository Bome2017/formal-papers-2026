module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Čolović, Xinyu Gao, "Boundedness of
   Bilinear Bessel Potentials", arXiv:2603.15962, https://arxiv.org/abs/2603.15962. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.LorentzConvolution
public import Papers.arxiv_2603_15962.Defs

import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Lorentz Distribution Formulas, O'Neil Convolution, and Bessel Kernel Bounds

Section 2 preliminaries from Ana Čolović and Xinyu Gao, *Notes on Bilinear Bessel Potentials*
(`arXiv:2603.15962v1`):

1. **Lorentz distribution-function representation** (Section 2.1):
   exact identity expressing `eLorentzNorm f p q μ` via the distribution function
   `d_f(λ) = μ {x | λ < ‖f x‖}` for both `q = ∞` (`eLorentzNorm_top_right_eq_distr`) and
   `0 < p, q < ∞` (`eLorentzNorm_eq_distr_lintegral`).
2. **O'Neil's Lorentz convolution inequality and constant sharpness** (Section 2.1):
   boundedness and Lorentz space membership of `f ⋆ g` from `L^{p, α₁} × L^{q, α₂}` into
   `L^{r, α}` when `1 < p, q, r < ∞`, `1 / r + 1 = 1 / p + 1 / q`, and
   `1 / α ≤ 1 / α₁ + 1 / α₂` (`oneil_lorentz_convolution`, `memLorentz_convolution_oneil`),
   paired with the explicit witness on `EuclideanSpace ℝ (Fin 1)` refuting the fixed factor `3 r`
   under the decreasing-rearrangement functional (`exists_three_mul_r_lt_eLorentzNorm_conv_eucl1`).
3. **Bessel kernel pointwise and Lorentz integrability bounds** (Section 2.2): Riesz and
exponential pointwise upper bounds, `L^r`
   membership for `1 ≤ r < d / (d - s)`, and `L^{d / (d - s), ∞}` membership
   (`besselKernel_pointwise_and_lorentz`).

## Main declarations

* `Papers.arxiv_2603_15962.eLorentzNorm_top_right_eq_distr`,
  `Papers.arxiv_2603_15962.eLorentzNorm_eq_distr_lintegral`.
* `Papers.arxiv_2603_15962.oneil_lorentz_convolution`,
  `Papers.arxiv_2603_15962.memLorentz_convolution_oneil`,
  `Papers.arxiv_2603_15962.exists_three_mul_r_lt_eLorentzNorm_conv_eucl1`.
* `Papers.arxiv_2603_15962.besselKernel_pointwise_and_lorentz`.

## Source correspondence

* `arxiv-version_1_.tex` (`arXiv:2603.15962v1`):
  * Section 2.1, `\label{eq:distr-def-lorentz}`:
    `eLorentzNorm_top_right_eq_distr`, `eLorentzNorm_eq_distr_lintegral`.
  * Section 2.1, O'Neil's inequality (lines 189–196):
    `oneil_lorentz_convolution`, `memLorentz_convolution_oneil`.
  * Section 2.2, `\label{lem:bessel-kernel-Lr}`:
    `besselKernel_pointwise_and_lorentz`.

## Formalization Notes

* Section 2.1 (lines 189–196) states O'Neil's convolution inequality with the explicit factor
  `3 r` under the decreasing-rearrangement functional `‖·‖_{L^{p,q}}` of Section 2.1
  (lines 151–172); see `README.md#formalization-notes` and
  `exists_three_mul_r_lt_eLorentzNorm_conv_eucl1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15962

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Convolution ENNReal NNReal Real

section Preliminaries

/-- **Distribution-function formula for weak `L^p` (`q = ∞`, Section 2.1):**
for `0 < p < ∞`, `eLorentzNorm f p ∞ μ = ⨆ lam ∈ Ioi 0, ENNReal.ofReal lam * d_f(lam)^{1/p}`. -/
theorem eLorentzNorm_top_right_eq_distr {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (μ : Measure α) :
    eLorentzNorm f p ∞ μ =
      ⨆ lam ∈ Ioi (0 : ℝ),
        ENNReal.ofReal lam * μ {x | ENNReal.ofReal lam < ‖f x‖ₑ} ^ (p⁻¹).toReal :=
  eLorentzNorm_top_right_eq_iSup_meas_lt f hp0 hptop μ

/-- **Distribution-function formula for `L^{p,q}` (`0 < p, q < ∞`):**
`eLorentzNorm f p q μ = (ofReal p * ∫⁻ lam in Ioi 0, (d_f(lam)^{1/p} * lam)^q * lam⁻¹) ^ (1/q)`.
-/
theorem eLorentzNorm_eq_distr_lintegral {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    (μ : Measure α) :
    eLorentzNorm f p q μ =
      (ENNReal.ofReal p.toReal *
        ∫⁻ lam in Ioi (0 : ℝ),
          (μ {x | ENNReal.ofReal lam < ‖f x‖ₑ} ^ (p⁻¹).toReal * ENNReal.ofReal lam) ^ q.toReal *
            (ENNReal.ofReal lam)⁻¹) ^ (q⁻¹).toReal := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hqp : 0 < q.toReal / p.toReal := div_pos hq hp
  set fstar : ℝ → ℝ≥0∞ := μ.decreasingRearrangement (‖f ·‖ₑ)
  set df : ℝ → ℝ≥0∞ := fun lam ↦ μ {x | ENNReal.ofReal lam < ‖f x‖ₑ}
  have hfstar_meas : Measurable fstar := μ.measurable_decreasingRearrangement _
  have hdf_anti : Antitone df := fun a b hab ↦
    measure_mono fun x hx ↦ (ENNReal.ofReal_le_ofReal hab).trans_lt hx
  have hdf_meas : Measurable df := hdf_anti.measurable
  set K : ℝ × ℝ → ℝ≥0∞ := fun z ↦
    (ENNReal.ofReal z.1 ^ (p⁻¹).toReal) ^ q.toReal * (ENNReal.ofReal z.1)⁻¹ *
      (ENNReal.ofReal q.toReal * ENNReal.ofReal z.2 ^ (q.toReal - 1)) *
      {z : ℝ × ℝ | ENNReal.ofReal z.2 < fstar z.1}.indicator 1 z
  have hK_meas : Measurable K := by
    have hset : MeasurableSet {z : ℝ × ℝ | ENNReal.ofReal z.2 < fstar z.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        (hfstar_meas.comp measurable_fst)
    have h1m : Measurable (fun z : ℝ × ℝ ↦
        (ENNReal.ofReal z.1 ^ (p⁻¹).toReal) ^ q.toReal * (ENNReal.ofReal z.1)⁻¹) :=
      (((ENNReal.measurable_ofReal.comp measurable_fst).pow_const _).pow_const _).mul
        ((ENNReal.measurable_ofReal.comp measurable_fst).inv)
    have h2m : Measurable (fun z : ℝ × ℝ ↦
        ENNReal.ofReal q.toReal * ENNReal.ofReal z.2 ^ (q.toReal - 1)) :=
      measurable_const.mul ((ENNReal.measurable_ofReal.comp measurable_snd).pow_const _)
    exact (h1m.mul h2m).mul (measurable_const.indicator hset)
  have hlhs_swap :
      (∫⁻ s in Ioi (0 : ℝ), (ENNReal.ofReal s ^ (p⁻¹).toReal * fstar s) ^ q.toReal *
        (ENNReal.ofReal s)⁻¹) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ lam in Ioi (0 : ℝ), K (s, lam) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (_ : 0 < s) ↦ ?_
    have h1 : ∀ lam : ℝ, K (s, lam) =
        ((ENNReal.ofReal s ^ (p⁻¹).toReal) ^ q.toReal * (ENNReal.ofReal s)⁻¹) *
          (ENNReal.ofReal q.toReal * ENNReal.ofReal lam ^ (q.toReal - 1) *
            {lam : ℝ | ENNReal.ofReal lam < fstar s}.indicator 1 lam) := fun lam ↦ by
      simp only [K, indicator_apply, mem_ofPred_eq, Pi.one_apply]
      split_ifs <;> simp [mul_assoc]
    simp_rw [h1]
    rw [lintegral_const_mul _ (by
      have hset1 : MeasurableSet {lam : ℝ | ENNReal.ofReal lam < fstar s} :=
        measurableSet_lt ENNReal.measurable_ofReal measurable_const
      exact (measurable_const.mul (ENNReal.measurable_ofReal.pow_const _)).mul
        (measurable_const.indicator hset1))]
    have hinner : ∫⁻ lam in Ioi (0 : ℝ),
        ENNReal.ofReal q.toReal * ENNReal.ofReal lam ^ (q.toReal - 1) *
          {lam : ℝ | ENNReal.ofReal lam < fstar s}.indicator 1 lam = fstar s ^ q.toReal := by
      rcases eq_or_ne (fstar s) 0 with hfs0 | hfs0
      · simp [hfs0, ENNReal.zero_rpow_of_pos hq]
      rcases eq_or_ne (fstar s) ⊤ with hfstop | hfstop
      · have heq_top : ∫⁻ lam in Ioi (0 : ℝ),
            ENNReal.ofReal q.toReal * ENNReal.ofReal lam ^ (q.toReal - 1) *
              {lam : ℝ | ENNReal.ofReal lam < fstar s}.indicator 1 lam =
            ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal q.toReal * ENNReal.ofReal lam ^ (q.toReal - 1) :=
          setLIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ by simp [hfstop]
        rw [heq_top, hfstop, ENNReal.top_rpow_of_pos hq]
        refine eq_top_iff.mpr (ENNReal.le_of_forall_pos_nnreal_lt fun r _ _ ↦ ?_)
        set R : ℝ := ((r : ℝ) + 1) ^ (q.toReal⁻¹)
        have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
        have hR_pow : R ^ q.toReal = (r : ℝ) + 1 :=
          Real.rpow_inv_rpow (by positivity) hq.ne'
        have hlt_R : (r : ℝ≥0∞) < ENNReal.ofReal (R ^ q.toReal) := by
          rw [hR_pow, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          linarith
        refine (hlt_R.trans_le ?_).le
        have hmeas_pow : Measurable (fun lam : ℝ ↦ ENNReal.ofReal (lam ^ (q.toReal - 1))) :=
          ENNReal.measurable_ofReal.comp (by fun_prop)
        calc ENNReal.ofReal (R ^ q.toReal)
            = ENNReal.ofReal q.toReal *
                ∫⁻ lam in Ioo (0 : ℝ) R, ENNReal.ofReal (lam ^ (q.toReal - 1)) := by
              rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hR.le,
                sub_add_cancel, ← ENNReal.ofReal_mul hq.le, mul_div_cancel₀ _ hq.ne']
          _ = ∫⁻ lam in Ioo (0 : ℝ) R,
                ENNReal.ofReal q.toReal * ENNReal.ofReal lam ^ (q.toReal - 1) := by
              rw [← lintegral_const_mul _ hmeas_pow]
              refine setLIntegral_congr_fun measurableSet_Ioo fun lam hlam ↦ ?_
              rw [ENNReal.ofReal_rpow_of_pos hlam.1]
          _ ≤ ∫⁻ lam in Ioi (0 : ℝ),
                ENNReal.ofReal q.toReal * ENNReal.ofReal lam ^ (q.toReal - 1) :=
              lintegral_mono_set Ioo_subset_Ioi_self
      · have hpos : 0 < (fstar s).toReal := ENNReal.toReal_pos hfs0 hfstop
        have hset_eq : (Ioi (0 : ℝ)) ∩ {lam : ℝ | ENNReal.ofReal lam < fstar s} =
            Ioo (0 : ℝ) (fstar s).toReal := by
          ext lam; simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioo]
          constructor
          · rintro ⟨hl0, hlt⟩
            rw [← ENNReal.ofReal_toReal hfstop, ENNReal.ofReal_lt_ofReal_iff hpos] at hlt
            exact ⟨hl0, hlt⟩
          · rintro ⟨hl0, hlt⟩
            rw [← ENNReal.ofReal_toReal hfstop, ENNReal.ofReal_lt_ofReal_iff hpos]
            exact ⟨hl0, hlt⟩
        have hrew : ∫⁻ lam in Ioi (0 : ℝ),
            ENNReal.ofReal q.toReal * ENNReal.ofReal lam ^ (q.toReal - 1) *
              {lam : ℝ | ENNReal.ofReal lam < fstar s}.indicator 1 lam =
            ENNReal.ofReal q.toReal * ∫⁻ lam in Ioo (0 : ℝ) (fstar s).toReal,
              ENNReal.ofReal (lam ^ (q.toReal - 1)) := by
          have hmeas_pow : Measurable (fun lam : ℝ ↦ ENNReal.ofReal (lam ^ (q.toReal - 1))) :=
            ENNReal.measurable_ofReal.comp (by fun_prop)
          have hsub : ∫⁻ lam in Ioi (0 : ℝ),
              {lam : ℝ | ENNReal.ofReal lam < fstar s}.indicator
                (fun lam ↦ ENNReal.ofReal q.toReal * ENNReal.ofReal lam ^ (q.toReal - 1)) lam =
              ENNReal.ofReal q.toReal * ∫⁻ lam in Ioo (0 : ℝ) (fstar s).toReal,
                ENNReal.ofReal (lam ^ (q.toReal - 1)) := by
            rw [lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
              Measure.restrict_restrict
                (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
              inter_comm, hset_eq,
              setLIntegral_congr_fun measurableSet_Ioo fun lam hlam ↦ by
                rw [ENNReal.ofReal_rpow_of_pos hlam.1],
              lintegral_const_mul _ hmeas_pow]
          refine (setLIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_).trans hsub
          by_cases hlt : ENNReal.ofReal lam < fstar s <;> simp [hlt]
        rw [hrew, TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hpos.le,
          sub_add_cancel, ← ENNReal.ofReal_mul hq.le, mul_div_cancel₀ _ hq.ne',
          ← ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_toReal hfstop]
    rw [hinner, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    ring
  have hrhs_swap :
      (ENNReal.ofReal p.toReal *
        ∫⁻ lam in Ioi (0 : ℝ), (df lam ^ (p⁻¹).toReal * ENNReal.ofReal lam) ^ q.toReal *
          (ENNReal.ofReal lam)⁻¹) =
      ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), K (s, lam) := by
    rw [← lintegral_const_mul _ (by
      exact ((((hdf_meas.pow_const _).mul ENNReal.measurable_ofReal).pow_const _).mul
        ENNReal.measurable_ofReal.inv))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun lam (hlam : 0 < lam) ↦ ?_
    have hlam_pos : 0 < ENNReal.ofReal lam := ENNReal.ofReal_pos.2 hlam
    have hlam_ne : ENNReal.ofReal lam ≠ 0 := hlam_pos.ne'
    have h2 : ∀ s : ℝ, K (s, lam) =
        (ENNReal.ofReal q.toReal * ENNReal.ofReal lam ^ (q.toReal - 1)) *
          ((ENNReal.ofReal s ^ (p⁻¹).toReal) ^ q.toReal * (ENNReal.ofReal s)⁻¹ *
            {s : ℝ | ENNReal.ofReal s < df lam}.indicator 1 s) := fun s ↦ by
      have hiff : ENNReal.ofReal lam < fstar s ↔ ENNReal.ofReal s < df lam :=
        μ.lt_decreasingRearrangement_iff
      by_cases hlt : ENNReal.ofReal lam < fstar s
      · have hlt' : ENNReal.ofReal s < df lam := hiff.mp hlt
        simp [K, hlt, hlt', mul_assoc, mul_left_comm, mul_comm]
      · have hlt' : ¬ ENNReal.ofReal s < df lam := mt hiff.mpr hlt
        simp [K, hlt, hlt']
    simp_rw [h2]
    rw [lintegral_const_mul _ (by
      have hset2 : MeasurableSet {s : ℝ | ENNReal.ofReal s < df lam} :=
        measurableSet_lt ENNReal.measurable_ofReal measurable_const
      exact (((ENNReal.measurable_ofReal.pow_const _).pow_const _).mul
        ENNReal.measurable_ofReal.inv).mul (measurable_const.indicator hset2))]
    have hinner2 : ∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal s ^ (p⁻¹).toReal) ^ q.toReal * (ENNReal.ofReal s)⁻¹ *
          {s : ℝ | ENNReal.ofReal s < df lam}.indicator 1 s =
        ENNReal.ofReal (p.toReal / q.toReal) * df lam ^ (q.toReal / p.toReal) := by
      have hexp : ∀ s : ℝ, 0 < s →
          (ENNReal.ofReal s ^ (p⁻¹).toReal) ^ q.toReal * (ENNReal.ofReal s)⁻¹ =
            ENNReal.ofReal (s ^ (q.toReal / p.toReal - 1)) := fun s hs ↦ by
        rw [← ENNReal.rpow_mul, ENNReal.toReal_inv, inv_mul_eq_div,
          ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_inv_of_pos hs,
          ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv, ← Real.rpow_sub_one hs.ne']
      rcases eq_or_ne (df lam) 0 with hdf0 | hdf0
      · simp [hdf0, ENNReal.zero_rpow_of_pos hqp]
      rcases eq_or_ne (df lam) ⊤ with hdftop | hdftop
      · have heq_top : ∫⁻ s in Ioi (0 : ℝ),
            (ENNReal.ofReal s ^ (p⁻¹).toReal) ^ q.toReal * (ENNReal.ofReal s)⁻¹ *
              {s : ℝ | ENNReal.ofReal s < df lam}.indicator 1 s =
            ∫⁻ s in Ioi (0 : ℝ),
              (ENNReal.ofReal s ^ (p⁻¹).toReal) ^ q.toReal * (ENNReal.ofReal s)⁻¹ :=
          setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp [hdftop]
        rw [heq_top, hdftop, ENNReal.top_rpow_of_pos hqp,
          ENNReal.mul_top (ENNReal.ofReal_pos.2 (div_pos hp hq)).ne']
        refine eq_top_iff.mpr (ENNReal.le_of_forall_pos_nnreal_lt fun r _ _ ↦ ?_)
        set R : ℝ := ((r : ℝ) * (q.toReal / p.toReal) + 1) ^ (q.toReal / p.toReal)⁻¹
        have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
        have hR_pow : R ^ (q.toReal / p.toReal) = (r : ℝ) * (q.toReal / p.toReal) + 1 :=
          Real.rpow_inv_rpow (by positivity) hqp.ne'
        have hlt_R : (r : ℝ≥0∞) <
            ENNReal.ofReal (R ^ (q.toReal / p.toReal) / (q.toReal / p.toReal)) := by
          rw [hR_pow, add_div, mul_div_cancel_right₀ _ hqp.ne', ← ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          linarith [div_pos one_pos hqp]
        refine (hlt_R.trans_le ?_).le
        calc ENNReal.ofReal (R ^ (q.toReal / p.toReal) / (q.toReal / p.toReal))
            = ∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal (s ^ (q.toReal / p.toReal - 1)) := by
              rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hR.le, sub_add_cancel]
          _ = ∫⁻ s in Ioo (0 : ℝ) R,
                (ENNReal.ofReal s ^ (p⁻¹).toReal) ^ q.toReal * (ENNReal.ofReal s)⁻¹ :=
              setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (hexp s hs.1).symm
          _ ≤ ∫⁻ s in Ioi (0 : ℝ),
                (ENNReal.ofReal s ^ (p⁻¹).toReal) ^ q.toReal * (ENNReal.ofReal s)⁻¹ :=
              lintegral_mono_set Ioo_subset_Ioi_self
      · have hpos : 0 < (df lam).toReal := ENNReal.toReal_pos hdf0 hdftop
        have hset_eq : (Ioi (0 : ℝ)) ∩ {s : ℝ | ENNReal.ofReal s < df lam} =
            Ioo (0 : ℝ) (df lam).toReal := by
          ext s; simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioo]
          constructor
          · rintro ⟨hs0, hlt⟩
            rw [← ENNReal.ofReal_toReal hdftop, ENNReal.ofReal_lt_ofReal_iff hpos] at hlt
            exact ⟨hs0, hlt⟩
          · rintro ⟨hs0, hlt⟩
            rw [← ENNReal.ofReal_toReal hdftop, ENNReal.ofReal_lt_ofReal_iff hpos]
            exact ⟨hs0, hlt⟩
        have hrew : ∫⁻ s in Ioi (0 : ℝ),
            (ENNReal.ofReal s ^ (p⁻¹).toReal) ^ q.toReal * (ENNReal.ofReal s)⁻¹ *
              {s : ℝ | ENNReal.ofReal s < df lam}.indicator 1 s =
            ENNReal.ofReal (p.toReal / q.toReal) * df lam ^ (q.toReal / p.toReal) := by
          have hsub : ∫⁻ s in Ioi (0 : ℝ),
              {s : ℝ | ENNReal.ofReal s < df lam}.indicator
                (fun s ↦ (ENNReal.ofReal s ^ (p⁻¹).toReal) ^ q.toReal * (ENNReal.ofReal s)⁻¹) s =
              ∫⁻ s in Ioo (0 : ℝ) (df lam).toReal,
                ENNReal.ofReal (s ^ (q.toReal / p.toReal - 1)) := by
            rw [lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
              Measure.restrict_restrict
                (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
              inter_comm, hset_eq]
            exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hexp s hs.1
          rw [(setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
                by_cases hlt : ENNReal.ofReal s < df lam <;> simp [hlt]).trans hsub,
            TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hpos.le, sub_add_cancel,
            ENNReal.ofReal_div_of_pos hqp, div_eq_mul_inv,
            ← ENNReal.ofReal_inv_of_pos hqp, inv_div,
            ← ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_toReal hdftop, mul_comm]
        exact hrew
    rw [hinner2, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, ENNReal.toReal_inv,
      inv_mul_eq_div]
    have hcoeff2 : ENNReal.ofReal q.toReal * ENNReal.ofReal (p.toReal / q.toReal) =
        ENNReal.ofReal p.toReal := by
      rw [← ENNReal.ofReal_mul hq.le, mul_div_cancel₀ _ hq.ne']
    have hlam_pow : ENNReal.ofReal lam ^ (q.toReal - 1) =
        ENNReal.ofReal lam ^ q.toReal * (ENNReal.ofReal lam)⁻¹ := by
      rw [sub_eq_add_neg, ENNReal.rpow_add q.toReal (-1) hlam_ne ENNReal.ofReal_ne_top,
        ENNReal.rpow_neg_one]
    rw [hlam_pow]
    calc ENNReal.ofReal p.toReal *
          ((df lam ^ (q.toReal / p.toReal) * ENNReal.ofReal lam ^ q.toReal) *
            (ENNReal.ofReal lam)⁻¹)
        = (ENNReal.ofReal q.toReal * ENNReal.ofReal (p.toReal / q.toReal)) *
            (df lam ^ (q.toReal / p.toReal) *
              (ENNReal.ofReal lam ^ q.toReal * (ENNReal.ofReal lam)⁻¹)) := by
          rw [hcoeff2]; ring
      _ = ENNReal.ofReal q.toReal * (ENNReal.ofReal lam ^ q.toReal * (ENNReal.ofReal lam)⁻¹) *
            (ENNReal.ofReal (p.toReal / q.toReal) * df lam ^ (q.toReal / p.toReal)) := by ring
  rw [eLorentzNorm_eq_lintegral_rpow f hp0 hq0 hqtop μ, hlhs_swap,
    lintegral_lintegral_swap hK_meas.aemeasurable, ← hrhs_swap]

/-- **O'Neil's convolution inequality in Lorentz spaces (Section 2.1):**
for `1 < p, q, r < ∞` and `0 < α₁, α₂, α ≤ ∞` with `1 / p + 1 / q = 1 / r + 1` and
`1 / α ≤ 1 / α₁ + 1 / α₂`, convolution maps `L^{p, α₁}(E) × L^{q, α₂}(E) → L^{r, α}(E)`
boundedly. -/
theorem oneil_lorentz_convolution {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E]
    (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {p q r α₁ α₂ α : ℝ≥0∞} (hp1 : 1 < p) (hq1 : 1 < q)
    (hr1 : 1 < r) (hrtop : r ≠ ∞)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1)
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hα_rel : α⁻¹ ≤ α₁⁻¹ + α₂⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g : E → ℝ),
      AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
      eLorentzNorm (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) r α μ ≤
        ENNReal.ofReal C * eLorentzNorm f p α₁ μ * eLorentzNorm g q α₂ μ := by
  obtain ⟨C, hCtop, hC⟩ := exists_eLorentzNorm_convolution_le (𝕜 := ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
    hp1 hq1 hr1 hrtop hpqr hα₁ hα₂ hα_rel (μ := μ)
  refine ⟨max C.toReal 1, zero_lt_one.trans_le (le_max_right _ _), fun f g hf hg ↦ ?_⟩
  refine (hC f g hf hg).trans ?_
  have hle : C * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤
      ENNReal.ofReal (max C.toReal 1) := by
    have hL_norm : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg x)) fun y ↦ by
          simp [Real.norm_eq_abs, mul_comm]
    have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hL_norm
    calc C * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ
        ≤ C * 1 := mul_le_mul' le_rfl hL
      _ = C := mul_one C
      _ ≤ ENNReal.ofReal (max C.toReal 1) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hCtop]
          exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  exact mul_le_mul' (mul_le_mul' hle le_rfl) le_rfl

/-- **Lorentz space membership for O'Neil's convolution inequality (Section 2.1):**
under the O'Neil exponent conditions, `MemLorentz f p α₁ μ` and `MemLorentz g q α₂ μ` imply
`MemLorentz (f ⋆[lsmul ℝ ℝ, μ] g) r α μ`. -/
theorem memLorentz_convolution_oneil {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E]
    (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {p q r α₁ α₂ α : ℝ≥0∞} (hp1 : 1 < p) (hq1 : 1 < q)
    (hr1 : 1 < r) (hrtop : r ≠ ∞)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1)
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hα_rel : α⁻¹ ≤ α₁⁻¹ + α₂⁻¹)
    {f g : E → ℝ} (hf : MemLorentz f p α₁ μ) (hg : MemLorentz g q α₂ μ) :
    MemLorentz (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) r α μ :=
  memLorentz_convolution_of_memLorentz (𝕜 := ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
    hp1 hq1 hr1 hrtop hpqr hα₁ hα₂ hα_rel hf hg

/-- **Counterexample on `EuclideanSpace ℝ (Fin 1)` to the fixed factor `3 r` in O'Neil's
inequality under the decreasing-rearrangement functional:** at `p = 101 / 100`, `q = 2`,
`r = 202 / 99` (`p⁻¹ + q⁻¹ = r⁻¹ + 1`) and `α₁ = α₂ = α = ∞`, there exist
`f, g : EuclideanSpace ℝ (Fin 1) → ℝ` in `L^{p, ∞}` and `L^{q, ∞}` such that
`ofReal (3 * r) * ‖f‖_{L^{p, ∞}} * ‖g‖_{L^{q, ∞}} < ‖f ⋆ g‖_{L^{r, ∞}}`. -/
theorem exists_three_mul_r_lt_eLorentzNorm_conv_eucl1 :
    let p : ℝ≥0∞ := 101 / 100
    let q : ℝ≥0∞ := 2
    let r : ℝ≥0∞ := 202 / 99
    ∃ f g : EuclideanSpace ℝ (Fin 1) → ℝ,
      MemLorentz f p ∞ volume ∧ MemLorentz g q ∞ volume ∧
        ENNReal.ofReal (3 * r.toReal) * eLorentzNorm f p ∞ volume * eLorentzNorm g q ∞ volume <
          eLorentzNorm (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) r ∞ volume := by
  intro p q r
  obtain ⟨f₀, g₀, hf₀, hg₀, hlt⟩ := exists_three_mul_r_lt_eLorentzNorm_convolution
  let eLin : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ WithLp.toLp 2 (fun _ ↦ c)
      left_inv := fun x ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    eLin.isometryOfInner fun x y ↦ by simp [eLin, PiLp.inner_apply]; rfl
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have heq_norm : ∀ (h : ℝ → ℝ) (u v : ℝ≥0∞),
      eLorentzNorm (h ∘ e) u v volume = eLorentzNorm h u v volume := fun h u v ↦
    (equimeasurableENorm_iff.mpr fun c ↦
      hmp.measure_preimage_emb e.toHomeomorph.measurableEmbedding
        {y | c < ‖h y‖ₑ}).eLorentzNorm_eq u v
  rw [memLorentz_iff] at hf₀ hg₀
  refine ⟨f₀ ∘ e, g₀ ∘ e, ?_, ?_, ?_⟩
  · rw [memLorentz_iff, heq_norm]
    exact ⟨hf₀.1.comp_measurePreserving hmp, hf₀.2⟩
  · rw [memLorentz_iff, heq_norm]
    exact ⟨hg₀.1.comp_measurePreserving hmp, hg₀.2⟩
  · have hconv_eq : (f₀ ∘ e) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g₀ ∘ e) =
        ((f₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g₀) ∘ e) := by
      ext x
      rw [convolution_lsmul, Function.comp_apply, convolution_lsmul]
      simp_rw [smul_eq_mul, Function.comp_apply]
      rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [map_sub])
    rw [heq_norm, heq_norm, hconv_eq, heq_norm]
    exact hlt

/-- **Pointwise and Lorentz integrability bounds for the Bessel kernel (Section 2.2):** for `0 <
s < dim E`, there exist `C, c > 0` such that
1. `G_s(x) ≤ C ‖x‖^{s - d}` for `x ≠ 0` (`0 < ‖x‖ ≤ 1`),
2. `G_s(x) ≤ C exp(-c ‖x‖)` for `‖x‖ ≥ 1`,
3. `G_s ∈ L^r(E)` for every `1 ≤ r < d / (d - s)`, and
4. `G_s ∈ L^{d / (d - s), ∞}(E)`. -/
theorem besselKernel_pointwise_and_lorentz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ)) :
    (∃ C > 0, ∃ c > 0,
      (∀ x : E, x ≠ 0 → ‖x‖ ≤ 1 →
        besselKernel s x ≤ C * ‖x‖ ^ (s - (Module.finrank ℝ E : ℝ))) ∧
      (∀ x : E, 1 ≤ ‖x‖ → besselKernel s x ≤ C * Real.exp (-c * ‖x‖))) ∧
    (∀ {r : ℝ≥0∞}, 1 ≤ r → r ≠ ∞ →
      r.toReal < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s) →
      MemLp (besselKernel s : E → ℝ) r volume) ∧
    MemLorentz (besselKernel s : E → ℝ)
      (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s))) ∞ volume := by
  refine ⟨?_,
    fun hr1 hrtop hrlt ↦ memLp_besselKernel_of_lt hs hsd hr1 hrtop hrlt,
    memLorentz_besselKernel_weak hs hsd⟩
  obtain ⟨C₁, hC₁, hriesz⟩ := exists_besselKernel_le_riesz (E := E) hs hsd
  obtain ⟨C₂, hC₂, hexp⟩ := exists_besselKernel_le_exp (E := E) hs
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), 1 / 2, by positivity, ?_, ?_⟩
  · intro x hx _
    exact (hriesz x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg x) _))
  · intro x hx
    have heq : -(1 / 2 : ℝ) * ‖x‖ = -‖x‖ / 2 := by ring
    rw [heq]
    exact (hexp x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end Preliminaries

end Papers.arxiv_2603_15962
