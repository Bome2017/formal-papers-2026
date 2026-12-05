module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushlendra Pandey, Nithin V Sabu, Abhishek
   K. Gupta, "Modeling and Analysis of Sensing Assisted UAV Networks for Urban Vehicular
   Communications", arXiv:2606.28940 (v1), https://arxiv.org/abs/2606.28940. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_28940/README.md.
-/

public import Papers.arxiv_2606_28940.CommunicationAnalysis

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Discrepancy Witnesses and Urban Blockage Benchmark Verification

This module contains the compiled-source discrepancy counterexamples and Table III urban vehicular
benchmark verifications of `arXiv:2606.28940v1`:

1. **Theorem 5 vs. Appendix E**: pointwise and integrated
   separation between `condCoverageProbGivenDist` / `kthVehicleCoverageProb` (which normalize by
   $P_{\mathrm{t}} G_{\mathrm{c}}$) and the unscaled display formulas
   `condCoverageProbGivenDistDisplay` / `kthVehicleCoverageProbDisplay` whenever
   $P_{\mathrm{t}} G_{\mathrm{c}} \ne 1$, including on the Table III Dense Urban benchmark
   parameters.
2. **Theorem 2 vs. eq. `\label{eq:Pd_cond}`**: strict inequality `criticalSlantDist ≠
   criticalSlantDistNorm` whenever $\bar{\sigma} \ne 1$.
3. **Corollary 6.2 & Section II.G vs. Definition 7**: strict inequality `nearestVehicleCDF <
   uavActivationProb` between single-sector nearest-vehicle detection ($0 < \gamma < \pi$) and
   full-scan disk activation ($\gamma = 2\pi$).
4. **Table III**: verification across Suburban $(4.88, 0.43)$,
   Urban $(12.08, 0.11)$, Dense Urban $(9.61, 0.16)$, and High-rise Urban $(27.23, 0.08)$, plus
   consistent-kilometer Dense Urban verification proving $H < d_{\mathrm{s}}$,
   $r_{\mathrm{L}} < r_{\mathrm{s}}^{\mathrm{snr}}$, and strict separation between
   `reliableSensingDistSup (condDetectionProb ...) 0.5` and `maxReliableSensingRadius`.

## Main declarations

- `Papers.arxiv_2606_28940.condCoverageProbGivenDist_ne_display_witness`,
  `Papers.arxiv_2606_28940.nearestVehicleCDF_lt_uavActivationProb`,
  `Papers.arxiv_2606_28940.uavActivationProb_pos`,
  `Papers.arxiv_2606_28940.kthVehicleCoverageProb_ne_display_table3`,
  `Papers.arxiv_2606_28940.criticalSlantDist_ne_criticalSlantDistNorm_of_ne_one`:
  compiled-source discrepancy witnesses.
- `Papers.arxiv_2606_28940.table3_params_valid`,
  `Papers.arxiv_2606_28940.table3_consistent_km_valid`,
  `Papers.arxiv_2606_28940.table3_all_environments_valid`:
  Table III benchmark verification across all four urban blockage environments.

## Source correspondence

- `uav_isac_f.tex` (`arXiv:2606.28940v1`):
  Section II.G (line 643), Theorem 2 (lines 798–809), Table III (`\label{tab:detection_params}`,
  lines 985–1014), Theorem 5 (`\label{CP}`, lines 1055–1067), Corollary 6.2 (line 1105),
  Appendix B (`\label{proofthm2}`, lines 1807–1858), and Appendix E (`\label{proof}`,
  lines 1964–1999).

## Formalization notes

See `Papers/arxiv_2606_28940/README.md#formalization-notes` (items 1–3 and 5).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28940

/-! ### Discrepancy Counterexamples -/

/-- For a single deterministic LoS interferer at slant distance $d > 0$ with Rayleigh fading MGF
$L(s) = (1 + s P_{\mathrm{t}} G_{\mathrm{c}} d^{-\alpha} e^{-\kappa_f d})^{-1}$, evaluating at the
power-normalized argument $s_1 = \tau_{\mathrm{c}} d^\alpha e^{\kappa_f d} / (P_{\mathrm{t}}
G_{\mathrm{c}})$ gives $(1 + \tau_{\mathrm{c}})^{-1}$ whereas the unscaled argument
$s_2 = \tau_{\mathrm{c}} d^\alpha e^{\kappa_f d}$ gives
$(1 + P_{\mathrm{t}} G_{\mathrm{c}} \tau_{\mathrm{c}})^{-1}$, which are strictly unequal whenever
$P_{\mathrm{t}} G_{\mathrm{c}} \ne 1$ and $\tau_{\mathrm{c}} > 0$. -/
theorem condCoverageProbGivenDist_ne_display_witness
    {Pt Gc d α κf τc : ℝ} (hPt : 0 < Pt) (hGc : 0 < Gc) (hPtGc : Pt * Gc ≠ 1)
    (hd : 0 < d) (hτc : 0 < τc) :
    let L : ℝ → ℝ := fun s ↦ 1 / (1 + s * Pt * Gc * d ^ (-α) * Real.exp (-κf * d))
    let sAppE : ℝ := (τc * d ^ α * Real.exp (κf * d)) / (Pt * Gc)
    let sDisp : ℝ := τc * d ^ α * Real.exp (κf * d)
    L sAppE = 1 / (1 + τc) ∧
      L sDisp = 1 / (1 + Pt * Gc * τc) ∧
      L sAppE ≠ L sDisp := by
  dsimp only
  have hPtGc_pos : 0 < Pt * Gc := mul_pos hPt hGc
  have hd_cancel : d ^ α * d ^ (-α) = 1 := by
    rw [← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero]
  have hexp_cancel : Real.exp (κf * d) * Real.exp (-κf * d) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have h1 : (τc * d ^ α * Real.exp (κf * d)) / (Pt * Gc) * Pt * Gc *
      d ^ (-α) * Real.exp (-κf * d) = τc := by
    calc (τc * d ^ α * Real.exp (κf * d)) / (Pt * Gc) * Pt * Gc *
          d ^ (-α) * Real.exp (-κf * d)
        = ((τc * d ^ α * Real.exp (κf * d)) / (Pt * Gc) * (Pt * Gc)) *
          d ^ (-α) * Real.exp (-κf * d) := by ring
      _ = τc * (d ^ α * d ^ (-α)) * (Real.exp (κf * d) * Real.exp (-κf * d)) := by
          rw [div_mul_cancel₀ _ hPtGc_pos.ne']; ring
      _ = τc := by rw [hd_cancel, hexp_cancel, mul_one, mul_one]
  have h2 : (τc * d ^ α * Real.exp (κf * d)) * Pt * Gc *
      d ^ (-α) * Real.exp (-κf * d) = Pt * Gc * τc := by
    calc (τc * d ^ α * Real.exp (κf * d)) * Pt * Gc * d ^ (-α) * Real.exp (-κf * d)
        = Pt * Gc * τc * (d ^ α * d ^ (-α)) * (Real.exp (κf * d) * Real.exp (-κf * d)) := by ring
      _ = Pt * Gc * τc := by rw [hd_cancel, hexp_cancel, mul_one, mul_one]
  refine ⟨by rw [h1], by rw [h2], ?_⟩
  rw [h1, h2]
  intro heq
  rw [div_eq_div_iff (by linarith) (by positivity), one_mul, one_mul, add_right_inj] at heq
  exact hPtGc (mul_right_cancel₀ hτc.ne' (by linarith : Pt * Gc * τc = 1 * τc))

/-- Whenever $a \ge 0$, $0 < \gamma < \pi$, and $r_{\mathrm{s}}, \lambda_\ell, \lambda > 0$, the
single-sector nearest-vehicle detection probability `nearestVehicleCDF`
($1 - p_0(r_{\mathrm{s}})$) is strictly smaller than the full-scan UAV activation probability
`uavActivationProb` ($1 - \mathrm{p_{idle}}$). -/
theorem nearestVehicleCDF_lt_uavActivationProb
    {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 < rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 < lamL) (hlamV : 0 < lamV) :
    nearestVehicleCDF a b H γ lamL lamV rs < uavActivationProb a b H lamL lamV rs := by
  rw [nearestVehicleCDF_def, uavActivationProb_def, uavIdleProb_eq_omniVehiclePGF_zero,
    omniVehiclePGF_def]
  suffices hlt : omniPGFExponent a b H rs lamL lamV 0 <
      sectorZeroCumulant a b H γ lamL lamV rs by
    linarith [Real.exp_lt_exp.mpr hlt]
  have hsin_pos : 0 < Real.sin (γ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let Lh : ℝ := rs * Real.sin (γ / 2)
  have hLh0 : 0 ≤ Lh := mul_nonneg hrs.le hsin_pos.le
  have hLh_le : Lh ≤ rs := mul_le_of_le_one_right hrs.le (Real.sin_le_one (γ / 2))
  let fOmni : ℝ → ℝ := fun ρ ↦ Real.exp (-omniChordIntensity a b H rs lamV ρ) - 1
  let fHoriz : ℝ → ℝ := fun ρ ↦ Real.exp (-horizChordIntensity a b H rs γ lamV ρ) - 1
  let fVert : ℝ → ℝ := fun ρ ↦ Real.exp (-vertChordIntensity a b H rs γ lamV ρ) - 1
  have hfOmni_int : IntervalIntegrable fOmni volume 0 rs := by
    simpa [fOmni, zero_sub, mul_neg_one] using
      (intervalIntegrable_exp_omniChordIntensity ha b H hrs.le hlamV.le 0).sub
        intervalIntegrable_const
  have hfOmni_0Lh : IntervalIntegrable fOmni volume 0 Lh := hfOmni_int.mono_set
    (by rw [uIcc_of_le hrs.le, uIcc_of_le hLh0]; exact Icc_subset_Icc_right hLh_le)
  have hfOmni_Lhrs : IntervalIntegrable fOmni volume Lh rs := hfOmni_int.mono_set
    (by rw [uIcc_of_le hrs.le, uIcc_of_le hLh_le]; exact Icc_subset_Icc_left hLh0)
  have hfHoriz_int : IntervalIntegrable fHoriz volume 0 Lh := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hLh0]
    have hm : Measurable fHoriz :=
      (Real.continuous_exp.measurable.comp
        (measurable_horizChordIntensity a b H rs γ lamV).neg).sub measurable_const
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc fun ρ hρ ↦ ?_)
    have hnn := horizChordIntensity_nonneg ha b H hrs.le hγ0 hγπ
      (by rw [abs_of_nonneg hρ.1]; exact hρ.2) hlamV.le
    have hle1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn)
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith [Real.exp_pos (-horizChordIntensity a b H rs γ lamV ρ)]
  have hfVert_int : IntervalIntegrable fVert volume 0 rs := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hrs.le]
    have hm : Measurable fVert :=
      (Real.continuous_exp.measurable.comp
        (measurable_vertChordIntensity a b H rs γ lamV).neg).sub measurable_const
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc fun ρ hρ ↦ ?_)
    have hnn := vertChordIntensity_nonneg ha b H rs hγ0 hγπ hρ.1 hlamV.le
    have hle1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn)
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith [Real.exp_pos (-vertChordIntensity a b H rs γ lamV ρ)]
  have hI_vert : (∫ ρ in (0 : ℝ)..rs, fOmni ρ) ≤ ∫ ρ in (0 : ℝ)..rs, fVert ρ := by
    refine intervalIntegral.integral_mono_on hrs.le hfOmni_int hfVert_int fun ρ hρ ↦ ?_
    dsimp [fOmni, fVert]
    suffices hle : vertChordIntensity a b H rs γ lamV ρ ≤ omniChordIntensity a b H rs lamV ρ by
      linarith [Real.exp_le_exp.mpr (neg_le_neg hle)]
    let v₀ := vertChordHalfLength rs γ ρ
    let b₀ := √(rs ^ 2 - ρ ^ 2)
    have htan : 0 < Real.tan (γ / 2) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
    have hv₀_nn : 0 ≤ v₀ := by
      dsimp [v₀]; rw [vertChordHalfLength_def]
      exact le_min (Real.sqrt_nonneg _) (mul_nonneg hρ.1 htan.le)
    have hv₀_le : v₀ ≤ b₀ := by
      dsimp [v₀, b₀]; rw [vertChordHalfLength_def]; exact min_le_left _ _
    let g : ℝ → ℝ := fun y ↦ lamV * losProb a b (√(y ^ 2 + ρ ^ 2)) H
    have hg_int (u w : ℝ) : IntervalIntegrable g volume u w :=
      intervalIntegrable_lamV_mul_losProb ha b H lamV ρ u w
    have hsplit : (∫ y in (-b₀)..b₀, g y) =
        (∫ y in (-b₀)..(-v₀), g y) + (∫ y in (-v₀)..v₀, g y) + (∫ y in v₀..b₀, g y) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hg_int (-b₀) (-v₀)).trans (hg_int (-v₀) v₀)) (hg_int v₀ b₀),
        ← intervalIntegral.integral_add_adjacent_intervals (hg_int (-b₀) (-v₀)) (hg_int (-v₀) v₀)]
    have hl : 0 ≤ ∫ y in (-b₀)..(-v₀), g y := intervalIntegral.integral_nonneg (by linarith)
      fun y _ ↦ mul_nonneg hlamV.le (losProb_pos ha b _ H).le
    have hr : 0 ≤ ∫ y in v₀..b₀, g y := intervalIntegral.integral_nonneg hv₀_le
      fun y _ ↦ mul_nonneg hlamV.le (losProb_pos ha b _ H).le
    have hm_eq : (∫ y in (-v₀)..v₀, g y) = vertChordIntensity a b H rs γ lamV ρ := by
      rw [vertChordIntensity_def]
      exact intervalIntegral.integral_congr fun y _ ↦ by simp [g, add_comm]
    rw [← intervalIntegral_diskChord_eq_omniChordIntensity ha b H rs lamV ρ]
    change vertChordIntensity a b H rs γ lamV ρ ≤ ∫ y in (-b₀)..b₀, g y
    linarith
  have hI_horiz : (∫ ρ in (0 : ℝ)..rs, fOmni ρ) ≤ ∫ ρ in (0 : ℝ)..Lh, fHoriz ρ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hfOmni_0Lh hfOmni_Lhrs]
    have htail_nonpos : (∫ ρ in Lh..rs, fOmni ρ) ≤ 0 := by
      have hneg : fOmni = fun ρ ↦ -(1 - Real.exp (-omniChordIntensity a b H rs lamV ρ)) := by
        ext ρ; dsimp [fOmni]; ring
      rw [hneg, intervalIntegral.integral_neg]
      have hpos : 0 ≤ ∫ ρ in Lh..rs, (1 - Real.exp (-omniChordIntensity a b H rs lamV ρ)) :=
        intervalIntegral.integral_nonneg hLh_le fun ρ _ ↦ sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (omniChordIntensity_nonneg ha b H rs hlamV.le ρ)))
      linarith
    have hhead_le : (∫ ρ in (0 : ℝ)..Lh, fOmni ρ) ≤ ∫ ρ in (0 : ℝ)..Lh, fHoriz ρ := by
      refine intervalIntegral.integral_mono_on hLh0 hfOmni_0Lh hfHoriz_int fun ρ hρ ↦ ?_
      dsimp [fOmni, fHoriz]
      suffices hle : horizChordIntensity a b H rs γ lamV ρ ≤ omniChordIntensity a b H rs lamV ρ by
        linarith [Real.exp_le_exp.mpr (neg_le_neg hle)]
      let a₀ := |ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2))
      let b₀ := √(rs ^ 2 - ρ ^ 2)
      have ha₀_nn : 0 ≤ a₀ := mul_nonneg (abs_nonneg ρ)
        (div_nonneg (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le hsin_pos.le)
      let g : ℝ → ℝ := fun x ↦ lamV * losProb a b (√(x ^ 2 + ρ ^ 2)) H
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_lamV_mul_losProb ha b H lamV ρ 0 a₀)
        (intervalIntegrable_lamV_mul_losProb ha b H lamV ρ a₀ b₀)
      have h0a : 0 ≤ ∫ x in (0 : ℝ)..a₀, g x := intervalIntegral.integral_nonneg ha₀_nn
        fun x _ ↦ mul_nonneg hlamV.le (losProb_pos ha b _ H).le
      have hab : 0 ≤ horizChordIntensity a b H rs γ lamV ρ :=
        horizChordIntensity_nonneg ha b H hrs.le hγ0 hγπ
          (by rw [abs_of_nonneg hρ.1]; exact hρ.2) hlamV.le
      have hab_eq : (∫ x in a₀..b₀, g x) = horizChordIntensity a b H rs γ lamV ρ :=
        (horizChordIntensity_def a b H rs γ lamV ρ).symm
      rw [omniChordIntensity_def]
      change horizChordIntensity a b H rs γ lamV ρ ≤ 2 * ∫ x in (0 : ℝ)..b₀, g x
      rw [← hsplit, hab_eq]
      linarith
    linarith
  have hcum_neg : sectorZeroCumulant a b H γ lamL lamV rs < 0 :=
    sectorZeroCumulant_neg ha b H hrs hγ0 hγπ hlamL hlamV
  rw [omniPGFExponent_eq_integral_sub_one ha b H hrs.le lamL hlamV.le 0]
  simp only [zero_sub, mul_neg_one]
  rw [sectorZeroCumulant_eq_integral] at hcum_neg ⊢
  change 4 * lamL * (∫ ρ in (0 : ℝ)..rs, fOmni ρ) <
    lamL * (2 * (∫ ρ in (0 : ℝ)..Lh, fHoriz ρ) + ∫ ρ in (0 : ℝ)..rs, fVert ρ)
  change lamL * (2 * (∫ ρ in (0 : ℝ)..Lh, fHoriz ρ) + ∫ ρ in (0 : ℝ)..rs, fVert ρ) < 0 at hcum_neg
  have hsum_neg : 2 * (∫ ρ in (0 : ℝ)..Lh, fHoriz ρ) + ∫ ρ in (0 : ℝ)..rs, fVert ρ < 0 := by
    nlinarith
  have hIo_neg : (∫ ρ in (0 : ℝ)..rs, fOmni ρ) < 0 := by linarith
  nlinarith

/-- Strict positivity $0 < \mathrm{p_a}$ of the full-scan UAV activation probability whenever
$a \ge 0$ and $r_{\mathrm{s}}, \lambda_\ell, \lambda > 0$. -/
theorem uavActivationProb_pos {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {lamL lamV rs : ℝ}
    (hrs : 0 < rs) (hlamL : 0 < lamL) (hlamV : 0 < lamV) :
    0 < uavActivationProb a b H lamL lamV rs := by
  have hpi : 0 < Real.pi := Real.pi_pos
  exact (nearestVehicleCDF_pos ha b H hrs (by positivity : 0 < Real.pi / 2) (by linarith)
    hlamL hlamV).trans
    (nearestVehicleCDF_lt_uavActivationProb ha b H hrs (by positivity) (by linarith) hlamL hlamV)

/-- On the Dense Urban vehicular benchmark parameters $(a, b) = (9.61, 0.16)$, $H = 100$,
$\gamma = \pi / 6$ (so $G_{\mathrm{c}} = 4 \ne 1$), $\lambda_\ell = 2$, $\lambda = 30$,
$\lambda_u = 5$, $P_{\mathrm{t}} = 1$, $\alpha = 2.2$, $\kappa_f = 3.45$, $N_0 = 10^{-9}$,
$r_{\mathrm{s}} = 500$, and $\tau_{\mathrm{c}} = 1$, `condCoverageProbGivenDistDisplay` is
strictly smaller than `condCoverageProbGivenDist` at every $r \ge 0$, and the integrated
nearest-vehicle coverage probabilities `kthVehicleCoverageProb` and
`kthVehicleCoverageProbDisplay` are strictly unequal. -/
theorem kthVehicleCoverageProb_ne_display_table3 :
    let pa := uavActivationProb 9.61 0.16 100 2 30 500
    let Gc := mainLobeGain (Real.pi / 6)
    (∀ r : ℝ, 0 ≤ r →
      condCoverageProbGivenDistDisplay 9.61 0.16 100 (Real.pi / 6) 5 pa 1 Gc 2.2 3.45 (1e-9) 1 r <
        condCoverageProbGivenDist 9.61 0.16 100 (Real.pi / 6) 5 pa 1 Gc 2.2 3.45 (1e-9) 1 r) ∧
      kthVehicleCoverageProb 9.61 0.16 100 (Real.pi / 6) 2 30 5 pa 1 Gc 2.2 3.45 (1e-9) 1 500 1 ≠
        kthVehicleCoverageProbDisplay 9.61 0.16 100 (Real.pi / 6) 2 30 5 pa 1 Gc 2.2 3.45 (1e-9)
          1 500 1 := by
  dsimp only
  let pa := uavActivationProb 9.61 0.16 100 2 30 500
  let Gc := mainLobeGain (Real.pi / 6)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hγ0 : 0 < Real.pi / 6 := by positivity
  have hγπ : Real.pi / 6 < Real.pi := by linarith
  have hGc_eq : Gc = 4 := by dsimp [Gc]; rw [mainLobeGain_def]; field_simp [hpi.ne']; ring
  have hGc_pos : 0 < Gc := by linarith
  have hpa_pos : 0 < pa :=
    uavActivationProb_pos (by norm_num) 0.16 100 (by norm_num) (by norm_num) (by norm_num)
  have hpt : ∀ r : ℝ, 0 ≤ r →
      condCoverageProbGivenDistDisplay 9.61 0.16 100 (Real.pi / 6) 5 pa 1 Gc 2.2 3.45 (1e-9) 1 r <
        condCoverageProbGivenDist 9.61 0.16 100 (Real.pi / 6) 5 pa 1 Gc 2.2 3.45 (1e-9) 1 r := by
    intro r hr
    rw [condCoverageProbGivenDistDisplay_def, condCoverageProbGivenDist_def, hGc_eq]
    have hd : 0 < slantDist r 100 := slantDist_pos_of_pos_right r (by norm_num)
    have hdα : 0 < slantDist r 100 ^ (2.2 : ℝ) := Real.rpow_pos_of_pos hd _
    set s₂ := 1 * slantDist r 100 ^ (2.2 : ℝ) * Real.exp (3.45 * slantDist r 100)
    have hs₂_pos : 0 < s₂ := by dsimp [s₂]; positivity
    have hs_lt : s₂ / (1 * 4) < s₂ := by linarith
    have hanti := strictAntiOn_interferenceLaplaceTransform (a := 9.61) (by norm_num) 0.16
      (H := 100) (γ := Real.pi / 6) (lamU := 5) (pa := pa) (Pt := 1) (Gy := 4) (α := 2.2)
      (κf := 3.45) (rk := r) (by norm_num) hγ0 (by norm_num) hpa_pos (by norm_num)
      (by norm_num) hr (Or.inl (by norm_num)) (mem_Ici.mpr (by positivity))
      (mem_Ici.mpr hs₂_pos.le) hs_lt
    exact mul_lt_mul_of_pos_left hanti (Real.exp_pos _)
  refine ⟨hpt, ?_⟩
  let g₁ := condCoverageProbGivenDist 9.61 0.16 100 (Real.pi / 6) 5 pa 1 Gc 2.2 3.45 (1e-9) 1
  let g₂ := condCoverageProbGivenDistDisplay 9.61 0.16 100 (Real.pi / 6) 5 pa 1 Gc 2.2 3.45
    (1e-9) 1
  let pdf := nthNearestVehiclePDF 9.61 0.16 100 (Real.pi / 6) 2 30 1
  have hg₁_int : IntervalIntegrable (fun r ↦ g₁ r * pdf r) volume 0 500 :=
    intervalIntegrable_condCoverageProb_mul_pdf (by norm_num) 0.16 2.2 3.45 (by norm_num) hγ0
      hγπ (by norm_num) (by norm_num) (by norm_num) hpa_pos.le (by norm_num) hGc_pos
      (by norm_num) (by norm_num) 1 (by norm_num)
  have hg₂_int : IntervalIntegrable (fun r ↦ g₂ r * pdf r) volume 0 500 :=
    intervalIntegrable_mul_nthNearestVehiclePDF (by norm_num) 0.16 (by norm_num) hγ0 hγπ
      (by norm_num) (by norm_num) 1 (by norm_num)
      (measurable_condCoverageProbGivenDistDisplay 9.61 0.16 100 (Real.pi / 6) 5 pa 1 Gc
        2.2 3.45 (1e-9) 1)
      (C := 1) fun r hr ↦ by
        have hg₁_le : g₁ r ≤ 1 := (condCoverageProbGivenDist_mem_Ioc (by norm_num) 0.16 2.2 3.45
          (by norm_num) hγ0.le (by norm_num) hpa_pos.le (by norm_num) hGc_pos
          (by norm_num) (by norm_num) hr.1).2
        have hg₂_pos : 0 < g₂ r := by
          dsimp [g₂]; rw [condCoverageProbGivenDistDisplay_def, interferenceLaplaceTransform_def]
          exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
        rw [abs_of_pos hg₂_pos]
        exact (hpt r hr.1).le.trans hg₁_le
  have hpdf_int : IntervalIntegrable pdf volume 0 500 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 500)).mpr
      (integrableOn_nthNearestVehiclePDF_Ioc (by norm_num) 0.16 (by norm_num) hγ0 hγπ
        (by norm_num) (by norm_num) 1 500)
  have hcdf_pos : 0 < nthNearestVehicleCDF 9.61 0.16 100 (Real.pi / 6) 2 30 1 500 :=
    nthNearestVehicleCDF_pos (by norm_num) 0.16 100 (by norm_num) hγ0 hγπ
      (by norm_num) (by norm_num) 1
  have hpdf_int_pos : 0 < ∫ r in (0 : ℝ)..500, pdf r := by
    dsimp [pdf]
    rw [integral_nthNearestVehiclePDF_eq_cdf (by norm_num) 0.16 (le_refl 1) (by norm_num)
      hγ0 hγπ (by norm_num) (by norm_num) (by norm_num)]
    exact hcdf_pos
  have hpdf_nn : 0 ≤ᵐ[volume.restrict (uIoc (0 : ℝ) 500)] pdf := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 500)]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
      nthNearestVehiclePDF_nonneg (a := 9.61) (by norm_num) 0.16 (H := 100) (by norm_num)
        hγ0 hγπ (lamL := 2) (by norm_num) (lamV := 30) (by norm_num) 1 hr.1
  have hsupp_pdf : 0 < volume (Function.support pdf ∩ Ioc 0 500) :=
    ((intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hpdf_nn hpdf_int).mp hpdf_int_pos).2
  let diffFn : ℝ → ℝ := fun r ↦ g₁ r * pdf r - g₂ r * pdf r
  have hdiff_nn : 0 ≤ᵐ[volume.restrict (uIoc (0 : ℝ) 500)] diffFn := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 500)]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
    have h1 : 0 < g₁ r - g₂ r := sub_pos.mpr (hpt r hr.1.le)
    have h2 : 0 ≤ pdf r := nthNearestVehiclePDF_nonneg (a := 9.61) (by norm_num) 0.16
      (H := 100) (by norm_num) hγ0 hγπ (lamL := 2) (by norm_num) (lamV := 30) (by norm_num)
      1 hr.1
    dsimp [diffFn]; nlinarith
  have hsupp_eq : Function.support diffFn ∩ Ioc 0 500 = Function.support pdf ∩ Ioc 0 500 := by
    ext r; simp only [mem_inter_iff, Function.mem_support, mem_Ioc, diffFn]
    refine ⟨fun ⟨hne, hr⟩ ↦ ⟨fun hp0 ↦ hne (by simp [hp0]), hr⟩, fun ⟨hp_ne, hr⟩ ↦ ⟨?_, hr⟩⟩
    rw [← sub_mul]; exact mul_ne_zero (sub_ne_zero.mpr (hpt r hr.1.le).ne') hp_ne
  have hdiff_pos : 0 < ∫ r in (0 : ℝ)..500, diffFn r :=
    (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hdiff_nn (hg₁_int.sub hg₂_int)).mpr
      ⟨by norm_num, hsupp_eq.symm ▸ hsupp_pdf⟩
  rw [intervalIntegral.integral_sub hg₁_int hg₂_int] at hdiff_pos
  rw [kthVehicleCoverageProb_def, kthVehicleCoverageProbDisplay_def]
  intro heq
  have hmul_lt :
      (1 / nthNearestVehicleCDF 9.61 0.16 100 (Real.pi / 6) 2 30 1 500) *
          (∫ r in (0 : ℝ)..500, g₂ r * pdf r) <
        (1 / nthNearestVehicleCDF 9.61 0.16 100 (Real.pi / 6) 2 30 1 500) *
          (∫ r in (0 : ℝ)..500, g₁ r * pdf r) :=
    mul_lt_mul_of_pos_left (sub_pos.mp hdiff_pos) (one_div_pos.mpr hcdf_pos)
  exact hmul_lt.ne' heq

/-- Whenever $\bar{\sigma} > 0$ and $\bar{\sigma} \ne 1$ under positive physical parameters,
nonzero wavelength $\lambda_{\mathrm{c}} \ne 0$, and $\delta \in (0, 1)$, the critical slant
distance `criticalSlantDist` is strictly unequal to `criticalSlantDistNorm` (which sets
$\bar{\sigma} = 1$). -/
theorem criticalSlantDist_ne_criticalSlantDistNorm_of_ne_one
    {Pt γ lamC σBar α κf N0 τs δ : ℝ}
    (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0) (hσ : 0 < σBar) (hσ1 : σBar ≠ 1)
    (hα : 0 < α) (hκf : 0 < κf) (hN0 : 0 < N0) (hτs : 0 < τs)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    criticalSlantDist Pt γ lamC σBar α κf N0 τs δ ≠
      criticalSlantDistNorm Pt γ lamC α κf N0 τs δ := by
  have hnorm_eq : criticalSlantDistNorm Pt γ lamC α κf N0 τs δ =
      criticalSlantDist Pt γ lamC 1 α κf N0 τs δ := by
    rw [criticalSlantDistNorm_def, criticalSlantDist_def, snrCapacityConst_def, mul_one]
  rw [hnorm_eq, criticalSlantDist_def, criticalSlantDist_def]
  set C₁ := snrCapacityConst Pt γ lamC σBar N0 τs δ
  set C₂ := snrCapacityConst Pt γ lamC 1 N0 τs δ
  have hC₁_pos : 0 < C₁ := snrCapacityConst_pos hPt hγ hlamC hσ hN0 hτs hδ0 hδ1
  have hC₂_pos : 0 < C₂ := snrCapacityConst_pos hPt hγ hlamC one_pos hN0 hτs hδ0 hδ1
  have hC_rel : C₁ = C₂ * σBar := by dsimp [C₁, C₂]; simp only [snrCapacityConst_def]; ring
  have hC_ne : C₁ ≠ C₂ := fun h ↦ hσ1 <| mul_left_cancel₀ hC₂_pos.ne' (by linarith)
  have hrpow_ne : C₁ ^ (1 / (2 * α)) ≠ C₂ ^ (1 / (2 * α)) := fun hp ↦ by
    have h1 := congrArg (fun z : ℝ ↦ z ^ (2 * α)) hp
    rw [← Real.rpow_mul hC₁_pos.le, ← Real.rpow_mul hC₂_pos.le,
      one_div_mul_cancel (by positivity), Real.rpow_one, Real.rpow_one] at h1
    exact hC_ne h1
  set u₁ := (κf / α) * C₁ ^ (1 / (2 * α))
  set u₂ := (κf / α) * C₂ ^ (1 / (2 * α))
  have hu₁_pos : 0 < u₁ := mul_pos (div_pos hκf hα) (Real.rpow_pos_of_pos hC₁_pos _)
  have hu₂_pos : 0 < u₂ := mul_pos (div_pos hκf hα) (Real.rpow_pos_of_pos hC₂_pos _)
  have hu_ne : u₁ ≠ u₂ := fun hu ↦ hrpow_ne (mul_left_cancel₀ (div_pos hκf hα).ne' hu)
  intro heq
  have hw_eq : Real.lambertW u₁ = Real.lambertW u₂ := mul_left_cancel₀ (div_pos hα hκf).ne' heq
  have hdom₁ : u₁ ∈ Ici (-Real.exp (-1)) := mem_Ici.mpr (by linarith [Real.exp_pos (-1)])
  have hdom₂ : u₂ ∈ Ici (-Real.exp (-1)) := mem_Ici.mpr (by linarith [Real.exp_pos (-1)])
  exact hu_ne (Real.lambertW_strictMonoOn.injOn hdom₁ hdom₂ hw_eq)

/-! ### Urban Blockage Benchmark Verification -/

private lemma table3_env_props {a b rk s : ℝ} (ha0 : 0 < a) (ha90 : a < 90)
    (hrk : 0 ≤ rk) (hs : 0 ≤ s) :
    0 < blockageRadius a 100 ∧
      (0 < uavActivationProb a b 100 2 30 500 ∧ uavActivationProb a b 100 2 30 500 < 1) ∧
      (0 < nthNearestVehicleCDF a b 100 (Real.pi / 6) 2 30 1 500 ∧
        nthNearestVehicleCDF a b 100 (Real.pi / 6) 2 30 1 500 < 1) ∧
      (0 < interferenceLaplaceTransform a b 100 (Real.pi / 6) 5
          (uavActivationProb a b 100 2 30 500) 1 4 2.2 3.45 rk s ∧
        interferenceLaplaceTransform a b 100 (Real.pi / 6) 5
          (uavActivationProb a b 100 2 30 500) 1 4 2.2 3.45 rk s ≤ 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrL : 0 < blockageRadius a 100 := by
    rw [blockageRadius_def]
    have hang0 : 0 < Real.pi * a / 180 := by positivity
    have hang_lt : Real.pi * a / 180 < Real.pi / 2 := by
      calc Real.pi * a / 180 < Real.pi * 90 / 180 := by gcongr
        _ = Real.pi / 2 := by ring
    have htan : 0 < Real.tan (Real.pi * a / 180) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hang0 hang_lt
    positivity
  have hpa_pos : 0 < uavActivationProb a b 100 2 30 500 :=
    uavActivationProb_pos ha0.le b 100 (by norm_num) (by norm_num) (by norm_num)
  have hpa_lt1 : uavActivationProb a b 100 2 30 500 < 1 :=
    (uavActivationProb_mem_Ico ha0.le b 100 (by norm_num) (by norm_num) (by norm_num)).2
  have hcdf_pos : 0 < nthNearestVehicleCDF a b 100 (Real.pi / 6) 2 30 1 500 :=
    nthNearestVehicleCDF_pos ha0.le b 100 (by norm_num) (by positivity) (by linarith)
      (by norm_num) (by norm_num) 1
  have hcdf_lt1 : nthNearestVehicleCDF a b 100 (Real.pi / 6) 2 30 1 500 < 1 :=
    nthNearestVehicleCDF_lt_one ha0.le b 100 (le_refl 1) (by norm_num) (by positivity)
      (by linarith) (by norm_num) (by norm_num)
  have hlap := interferenceLaplaceTransform_mem_Ioc (a := a) (b := b) (H := 100)
    (γ := Real.pi / 6) (lamU := 5) (pa := uavActivationProb a b 100 2 30 500) (Pt := 1)
    (Gy := 4) (α := 2.2) (κf := 3.45) ha0.le (by norm_num) (by positivity) (by norm_num)
    hpa_pos.le (by norm_num) (by norm_num) hrk hs
  exact ⟨hrL, ⟨hpa_pos, hpa_lt1⟩, ⟨hcdf_pos, hcdf_lt1⟩, hlap⟩

/-- Concrete Dense Urban $(a, b) = (9.61, 0.16)$ vehicular parameter verification for all
nonnegative distances and Laplace parameters $r, r_k, s \ge 0$: exact main-lobe gain
$G_{\mathrm{s}}(\pi / 6) = 4$, positive blockage cutoff radius and critical slant distance,
positive detection probability bounded above by $\frac{1}{12} p_{\mathsf{L}}(r, 100)$, LoS
monotonicity $p_{\mathsf{L}}(r, 100) \le p_{\mathsf{L}}(0, 100)$, improper integrability of
`interferenceLaplaceIntegrand` on $[r_k, \infty)$, and interference Laplace transform in $(0, 1]$.
-/
theorem table3_params_valid {r rk s : ℝ} (hr : 0 ≤ r) (hrk : 0 ≤ rk) (hs : 0 ≤ s) :
    mainLobeGain (Real.pi / 6) = 4 ∧
      0 < blockageRadius 9.61 100 ∧
      0 < criticalSlantDist 1 (Real.pi / 6) 0.005 1 2.2 3.45 (1e-9) 1 0.5 ∧
      0 < detectionProb 9.61 0.16 100 1 (Real.pi / 6) 0.005 1 2.2 3.45 (1e-9) 1 r ∧
      detectionProb 9.61 0.16 100 1 (Real.pi / 6) 0.005 1 2.2 3.45 (1e-9) 1 r ≤
        (1 / 12) * losProb 9.61 0.16 r 100 ∧
      losProb 9.61 0.16 r 100 ≤ losProb 9.61 0.16 0 100 ∧
      IntegrableOn (interferenceLaplaceIntegrand 9.61 0.16 100 1 4 2.2 3.45 s) (Ici rk) volume ∧
      0 < interferenceLaplaceTransform 9.61 0.16 100 (Real.pi / 6) 5
        (uavActivationProb 9.61 0.16 100 2 30 500) 1 4 2.2 3.45 rk s ∧
      interferenceLaplaceTransform 9.61 0.16 100 (Real.pi / 6) 5
        (uavActivationProb 9.61 0.16 100 2 30 500) 1 4 2.2 3.45 rk s ≤ 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgain : mainLobeGain (Real.pi / 6) = 4 := by
    rw [mainLobeGain_def]; field_simp [hpi.ne']; ring
  have hrL : 0 < blockageRadius 9.61 100 :=
    (table3_env_props (b := 0.16) (by norm_num) (by norm_num) le_rfl le_rfl).1
  have hds : 0 < criticalSlantDist 1 (Real.pi / 6) 0.005 1 2.2 3.45 (1e-9) 1 0.5 :=
    criticalSlantDist_pos (by norm_num) (by positivity) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpd_pos : 0 < detectionProb 9.61 0.16 100 1 (Real.pi / 6) 0.005 1 2.2 3.45 (1e-9) 1 r := by
    rw [detectionProb_def, condDetectionProb_def, snrCondDetectionProb_def]
    have hlos : 0 < losProb 9.61 0.16 r 100 := losProb_pos (by norm_num) 0.16 r 100
    positivity
  have hpd_le : detectionProb 9.61 0.16 100 1 (Real.pi / 6) 0.005 1 2.2 3.45 (1e-9) 1 r ≤
      (1 / 12) * losProb 9.61 0.16 r 100 := by
    have hceil := (detectionProb_le_los_ceiling (a := 9.61) (b := 0.16) (H := 100) (Pt := 1)
      (γ := Real.pi / 6) (lamC := 0.005) (σBar := 1) (α := 2.2) (κf := 3.45) (N0 := 1e-9)
      (τs := 1) (r := r) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).2
    have hfrac : (Real.pi / 6) / (2 * Real.pi) = 1 / 12 := by field_simp [hpi.ne']; ring
    rwa [hfrac] at hceil
  have hlos_mono : losProb 9.61 0.16 r 100 ≤ losProb 9.61 0.16 0 100 :=
    antitoneOn_losProb_Ici (by norm_num) (by norm_num) (by norm_num)
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr
  have hint_lap :
      IntegrableOn (interferenceLaplaceIntegrand 9.61 0.16 100 1 4 2.2 3.45 s) (Ici rk) volume :=
    integrableOn_interferenceLaplaceIntegrand (a := 9.61) (by norm_num) 0.16 (H := 100)
      (Pt := 1) (Gy := 4) (α := 2.2) (κf := 3.45) (by norm_num) (by norm_num) (by norm_num)
      hrk hs (Or.inl (by norm_num))
  have hlap := (table3_env_props (a := 9.61) (b := 0.16) (by norm_num) (by norm_num) hrk hs).2.2.2
  exact ⟨hgain, hrL, hds, hpd_pos, hpd_le, hlos_mono, hint_lap, hlap⟩

/-- Consistent-kilometer Dense Urban $(a, b) = (9.61, 0.16)$ validation with
$H = 0.1\;\mathrm{km}$ ($100\;\mathrm{m}$), $\lambda_c = 5 \times 10^{-3}$, and
$\kappa_f = 3.45\;\mathrm{Np/km}$: verifies $H < d_{\mathrm{s}}$, positive SNR and blockage radii
with $r_{\mathrm{L}} < r_{\mathrm{s}}^{\mathrm{snr}}$, and strict separation between the smooth
finite-$b$ supremum `reliableSensingDistSup (condDetectionProb ...) 0.5` and
`maxReliableSensingRadius`. -/
theorem table3_consistent_km_valid :
    let ds := criticalSlantDist 1 (Real.pi / 6) 0.005 1 2.2 3.45 (1e-9) 1 0.5
    let rsSnr := snrSensingRadius ds 0.1
    let rL := blockageRadius 9.61 0.1
    (0.1 : ℝ) < ds ∧
      0 < rsSnr ∧
      0 < rL ∧
      rL < rsSnr ∧
      maxReliableSensingRadius rsSnr rL = rL ∧
      reliableSensingDistSup
          (condDetectionProb 9.61 0.16 0.1 1 (Real.pi / 6) 0.005 1 2.2 3.45 (1e-9) 1) 0.5 <
        maxReliableSensingRadius rsSnr rL := by
  dsimp only
  set C := snrCapacityConst 1 (Real.pi / 6) 0.005 1 (1e-9) 1 0.5
  set ds := criticalSlantDist 1 (Real.pi / 6) 0.005 1 2.2 3.45 (1e-9) 1 0.5
  set rsSnr := snrSensingRadius ds 0.1
  set rL := blockageRadius 9.61 0.1
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d4]
  have hpi_gt : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hlog2 : (0.693 : ℝ) < -Real.log 0.5 := by
    rw [show (0.5 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    linarith [Real.log_two_gt_d9]
  have hgain4 : mainLobeGain (Real.pi / 6) = 4 := by
    rw [mainLobeGain_def]; field_simp [hpi0.ne']; ring
  have hC_ge_100 : (100 : ℝ) ≤ C := by
    have h4pi : (4 * Real.pi) ^ 3 ≤ (4 * (3.15 : ℝ)) ^ 3 := by gcongr
    have hnum_ge : (0.693 : ℝ) * (1 * (4 : ℝ) ^ 2 * ((0.005 : ℝ) ^ 2) * 1) ≤
        (-Real.log 0.5) * (1 * mainLobeGain (Real.pi / 6) ^ 2 * ((0.005 : ℝ) ^ 2) * 1) := by
      rw [hgain4]; gcongr
    have hden_le : (1 : ℝ) * (4 * Real.pi) ^ 3 * (1e-9 : ℝ) ≤
        1 * (4 * (3.15 : ℝ)) ^ 3 * (1e-9 : ℝ) := by gcongr
    have hC_def : C =
        ((-Real.log 0.5) * (1 * mainLobeGain (Real.pi / 6) ^ 2 * ((0.005 : ℝ) ^ 2) * 1)) /
          (1 * (4 * Real.pi) ^ 3 * (1e-9 : ℝ)) := by
      dsimp only [C]; rw [snrCapacityConst_def]; ring
    calc (100 : ℝ) ≤ ((0.693 : ℝ) * (1 * (4 : ℝ) ^ 2 * ((0.005 : ℝ) ^ 2) * 1)) /
          (1 * (4 * (3.15 : ℝ)) ^ 3 * (1e-9 : ℝ)) := by norm_num
      _ ≤ ((-Real.log 0.5) * (1 * mainLobeGain (Real.pi / 6) ^ 2 * ((0.005 : ℝ) ^ 2) * 1)) /
          (1 * (4 * (3.15 : ℝ)) ^ 3 * (1e-9 : ℝ)) :=
          div_le_div_of_nonneg_right hnum_ge (by positivity)
      _ ≤ C := by
          rw [hC_def]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  have h07_le_C : (0.7 : ℝ) ^ (2 * (2.2 : ℝ)) * Real.exp (2 * 3.45 * 0.7) ≤ C := by
    have hpow : (0.7 : ℝ) ^ (2 * (2.2 : ℝ)) ≤ (0.7 : ℝ) ^ (4 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have hexp_le : Real.exp (2 * 3.45 * (0.7 : ℝ)) ≤ Real.exp 5 := by
      apply Real.exp_le_exp.mpr; norm_num
    have hexp1 : Real.exp 1 ≤ (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hexp5 : Real.exp (5 : ℝ) ≤ (2.72 : ℝ) ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp1 5
    have hpow4 : (0.7 : ℝ) ^ (4 : ℝ) = (0.7 : ℝ) ^ (4 : ℕ) := by norm_cast
    have hnum_lt : (0.7 : ℝ) ^ (4 : ℕ) * (2.72 : ℝ) ^ 5 ≤ (100 : ℝ) := by norm_num
    calc (0.7 : ℝ) ^ (2 * (2.2 : ℝ)) * Real.exp (2 * 3.45 * 0.7)
        ≤ (0.7 : ℝ) ^ (4 : ℕ) * (2.72 : ℝ) ^ 5 := by
          rw [← hpow4]
          exact mul_le_mul hpow (hexp_le.trans hexp5) (Real.exp_pos _).le (by positivity)
      _ ≤ 100 := hnum_lt
      _ ≤ C := hC_ge_100
  have hds_ge_07 : (0.7 : ℝ) ≤ ds := by
    have hiff := exp_neg_rcsThreshold_ge_iff_le_criticalSlantDist
      (Pt := 1) (γ := Real.pi / 6) (lamC := 0.005) (σBar := 1) (α := 2.2) (κf := 3.45)
      (N0 := 1e-9) (τs := 1) (δ := 0.5) (d := 0.7)
      (by norm_num) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine hiff.mp ?_
    have hC_pos : 0 < C := by linarith
    have hneg_log : Real.log 0.5 = -(-Real.log 0.5) := by ring
    rw [← Real.log_le_iff_le_exp (by norm_num)]
    calc Real.log 0.5 = -(-Real.log 0.5) := hneg_log
      _ ≤ -((0.7 : ℝ) ^ (2 * (2.2 : ℝ)) * Real.exp (2 * 3.45 * 0.7) / C * (-Real.log 0.5)) := by
          have hrat : (0.7 : ℝ) ^ (2 * (2.2 : ℝ)) * Real.exp (2 * 3.45 * 0.7) / C ≤ 1 :=
            (div_le_one hC_pos).mpr h07_le_C
          nlinarith [mul_le_of_le_one_left (by linarith : 0 ≤ -Real.log 0.5) hrat]
      _ = -rcsThreshold 1 (Real.pi / 6) 0.005 2.2 3.45 (1e-9) 1 0.7 / 1 := by
          rw [div_one, rcsThreshold_def, hgain4]
          have hC_eq : C =
              (-Real.log 0.5 * (1 * (4 : ℝ) ^ 2 * (0.005) ^ 2 * 1)) /
                (1 * (4 * Real.pi) ^ 3 * (1e-9)) := by
            dsimp only [C]; rw [snrCapacityConst_def, hgain4]; ring
          rw [hC_eq]
          field_simp [hpi0.ne', (by linarith : 0 < -Real.log 0.5)]
  have hH_lt_ds : (0.1 : ℝ) < ds := by linarith
  have hrsSnr_pos : 0 < rsSnr := by
    dsimp only [rsSnr]; rw [snrSensingRadius_def, Real.sqrt_pos]
    nlinarith
  have hrsSnr_gt : (0.68 : ℝ) < rsSnr := by
    dsimp only [rsSnr]; rw [snrSensingRadius_def, Real.lt_sqrt (by norm_num)]
    nlinarith
  have hang0 : 0 < Real.pi * 9.61 / 180 := by positivity
  have hang_lt : Real.pi * 9.61 / 180 < Real.pi / 2 := by
    calc Real.pi * 9.61 / 180 < Real.pi * 90 / 180 := by gcongr; norm_num
      _ = Real.pi / 2 := by ring
  have htan_gt : (0.16 : ℝ) < Real.tan (Real.pi * 9.61 / 180) := by
    have htan_le := Real.le_tan hang0.le hang_lt
    have hang_gt : (0.16 : ℝ) < Real.pi * 9.61 / 180 := by nlinarith
    exact hang_gt.trans_le htan_le
  have hrL_pos : 0 < rL := by
    dsimp only [rL]; rw [blockageRadius_def]; exact div_pos (by norm_num) (by linarith)
  have hrL_lt : rL < 0.68 := by
    dsimp only [rL]; rw [blockageRadius_def, div_lt_iff₀ (by linarith)]
    linarith
  have hrL_lt_rsSnr : rL < rsSnr := hrL_lt.trans hrsSnr_gt
  have hmax_eq : maxReliableSensingRadius rsSnr rL = rL :=
    (maxReliableSensingRadius_regime_dichotomy rsSnr rL).1 hrL_lt_rsSnr.le
  have hsep := (reliableSensingDistSup_condDetectionProb_lt_maxReliableSensingRadius
    (a := 9.61) (b := 0.16) (H := 0.1) (Pt := 1) (γ := Real.pi / 6) (lamC := 0.005)
    (σBar := 1) (α := 2.2) (κf := 3.45) (N0 := 1e-9) (τs := 1) (δ := 0.5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hrL_lt_rsSnr.le).1
  exact ⟨hH_lt_ds, hrsSnr_pos, hrL_pos, hrL_lt_rsSnr, hmax_eq, hsep⟩

/-- Joint verification across all four urban blockage environments — Suburban $(4.88, 0.43)$,
Urban $(12.08, 0.11)$, Dense Urban $(9.61, 0.16)$, and High-rise Urban $(27.23, 0.08)$ — of
positive blockage cutoff radius, interior activation probability in $(0, 1)$, interior
nearest-vehicle detection CDF in $(0, 1)$, and interference Laplace transform in $(0, 1]$ for all
$r_k, s \ge 0$. -/
theorem table3_all_environments_valid {rk s : ℝ} (hrk : 0 ≤ rk) (hs : 0 ≤ s) :
    ∀ env ∈ ([(4.88, 0.43), (12.08, 0.11), (9.61, 0.16), (27.23, 0.08)] : List (ℝ × ℝ)),
      0 < blockageRadius env.1 100 ∧
        (0 < uavActivationProb env.1 env.2 100 2 30 500 ∧
          uavActivationProb env.1 env.2 100 2 30 500 < 1) ∧
        (0 < nthNearestVehicleCDF env.1 env.2 100 (Real.pi / 6) 2 30 1 500 ∧
          nthNearestVehicleCDF env.1 env.2 100 (Real.pi / 6) 2 30 1 500 < 1) ∧
        (0 < interferenceLaplaceTransform env.1 env.2 100 (Real.pi / 6) 5
            (uavActivationProb env.1 env.2 100 2 30 500) 1 4 2.2 3.45 rk s ∧
          interferenceLaplaceTransform env.1 env.2 100 (Real.pi / 6) 5
            (uavActivationProb env.1 env.2 100 2 30 500) 1 4 2.2 3.45 rk s ≤ 1) := by
  intro env henv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at henv
  rcases henv with rfl | rfl | rfl | rfl <;>
    exact table3_env_props (by norm_num) (by norm_num) hrk hs

end Papers.arxiv_2606_28940
