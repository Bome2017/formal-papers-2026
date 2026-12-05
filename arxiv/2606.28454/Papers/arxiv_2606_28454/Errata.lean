module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marouan Mizmizi, Sanzhar Yergaliev, "From
   Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight Near-Field MIMO",
   arXiv:2606.28454 (v1), https://arxiv.org/abs/2606.28454. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28454.Landscape
public import Papers.arxiv_2606_28454.Rotations

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Verified Counterexamples for Compiled Source Discrepancies

This module provides compiling Lean 4 counterexamples on genuine physical link carriers
(`LinearApertureLink` and `TiltedApertureLink`) for the two discrepancies recorded in
`README.md#formalization-notes` for `arXiv:2606.28454v1`:

1. **Lemma 2 (`lem:dof`, `main.tex:1147-1152`)**: the outer 3-dB-loss inequality stated for
   unrestricted `|ε| ≥ 16 / (π ν_+)` omits the `(1 + ε) ^ 2` denominator of the exact detuned
   discriminant `omegaDet_detuned_confocal`. For every symmetric physical link (`L_t = L_r`,
   instantiated concretely on the 30 GHz symmetric link `symmetricLink30GHz`), sending `ε → +∞`
   drives the detuned con-focusing pair `(A(ε), B(ε))` toward the conjugate confocal (steering)
   point `(-π NF, -π NF)`, so `detunedConfocalGain L ε → confocusingGain (fresnelNumber L)`
   (0 dB loss). The repaired statement is `lemma_dof_outer_repaired` in `Landscape.lean`.

2. **Proposition 2(b) (`prop:roll`(b), `main.tex:1313-1317`)**: the unqualified clause
   "`gfoc - gff` has no zero" for `φ ∈ (0, π / 2]` fails both:
   - as a function of `NFe > 0` for every fixed `φ ∈ (0, π / 4)` and `ρ > 0`
     (`counterexample_prop_roll_fixed_roll`), and
   - as a function of `φ ∈ (0, π / 2]` for every fixed `ρ > 0` and sufficiently large `NFe`
     (`counterexample_prop_roll_fixed_NFe`).
   The repaired statement with the sharp asymptotic threshold `φ_c → π / 4` is
   `proposition_roll_part_b` in `Rotations.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2606_28454

/-! ### Part 1: Erratum 1 — Outer 3-dB-Loss Threshold of Lemma 2 (`lem:dof`) -/

private lemma continuous_continuousGain_curvatures (NF : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ continuousGain NF p.1 p.2 0 0 := by
  have h1 : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
      Complex.exp (Complex.I *
        ((residualPhaseWithOffset NF q.1.1.1 q.1.1.2 0 0 q.1.2 q.2 : ℝ) : ℂ)) := by
    simp_rw [residualPhaseWithOffset_zero, residualPhase_def]
    fun_prop
  have h2 : Continuous fun q : (ℝ × ℝ) × ℝ ↦ ∫ v in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (Complex.I *
        ((residualPhaseWithOffset NF q.1.1 q.1.2 0 0 q.2 v : ℝ) : ℂ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 (-1 / 2) (1 / 2)
  exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2
    (-1 / 2) (1 / 2)).norm.pow 2).congr fun _ ↦ rfl

/-- For any symmetric physical link (`L.txApertureLen = L.rxApertureLen`), sending the positive
range-overestimation error `ε → +∞` drives the detuned con-focusing pair toward the conjugate
confocal point `(-π NF, -π NF)`, so its gain converges back to `confocusingGain (fresnelNumber L)`
(0 dB loss). -/
theorem tendsto_detunedConfocalGain_atTop (L : LinearApertureLink)
    (hsym : L.txApertureLen = L.rxApertureLen) :
    Tendsto (detunedConfocalGain L) atTop (𝓝 (confocusingGain (fresnelNumber L))) := by
  set NF := fresnelNumber L
  have htx : txFresnelNumber L = NF := by
    dsimp only [NF]; rw [txFresnelNumber_def, fresnelNumber_def, hsym]; ring
  have hrx : rxFresnelNumber L = NF := by
    dsimp only [NF]; rw [rxFresnelNumber_def, fresnelNumber_def, hsym]; ring
  have hρ : apertureRatio L = 1 := by
    rw [apertureRatio_def, hsym, div_self L.rxApertureLen_pos.ne']
  have hrt : confocalTxDist L = L.distance / 2 := by
    rw [confocalTxDist_def, hρ]; norm_num
  have hrr : confocalRxDist L = L.distance / 2 := by
    rw [confocalRxDist_def, hρ]; norm_num
  have hA_eq : ∀ᶠ ε : ℝ in atTop,
      curvatureA L (confocalTxDist L * (1 + ε)) = Real.pi * NF * (2 / (1 + ε) - 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    rw [curvatureA_def, htx, hrt]
    have hD := L.distance_ne_zero
    have h1ε : (1 + ε : ℝ) ≠ 0 := by linarith
    field_simp [hD, h1ε]
  have hB_eq : ∀ᶠ ε : ℝ in atTop,
      curvatureB L (confocalRxDist L * (1 + ε)) = Real.pi * NF * (2 / (1 + ε) - 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    rw [curvatureB_def, hrx, hrr]
    have hD := L.distance_ne_zero
    have h1ε : (1 + ε : ℝ) ≠ 0 := by linarith
    field_simp [hD, h1ε]
  have hlim_curv : Tendsto (fun ε : ℝ ↦ Real.pi * NF * (2 / (1 + ε) - 1))
      atTop (𝓝 (-Real.pi * NF)) := by
    have hinv : Tendsto (fun ε : ℝ ↦ (2 : ℝ) / (1 + ε)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    have hsub : Tendsto (fun ε : ℝ ↦ (2 : ℝ) / (1 + ε) - 1) atTop (𝓝 (0 - 1)) :=
      hinv.sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [sub_zero, mul_neg, mul_one] using hsub.const_mul (Real.pi * NF)
  have hA_lim : Tendsto (fun ε : ℝ ↦ curvatureA L (confocalTxDist L * (1 + ε)))
      atTop (𝓝 (-Real.pi * NF)) := hlim_curv.congr' (hA_eq.mono fun _ h ↦ h.symm)
  have hB_lim : Tendsto (fun ε : ℝ ↦ curvatureB L (confocalRxDist L * (1 + ε)))
      atTop (𝓝 (-Real.pi * NF)) := hlim_curv.congr' (hB_eq.mono fun _ h ↦ h.symm)
  have hpair := hA_lim.prodMk_nhds hB_lim
  have hcomp :=
    ((continuous_continuousGain_curvatures NF).tendsto (-Real.pi * NF, -Real.pi * NF)).comp hpair
  have hval : continuousGain NF (-Real.pi * NF) (-Real.pi * NF) 0 0 = confocusingGain NF := by
    rw [confocusingGain_def, show (-Real.pi * NF) = -(Real.pi * NF) by ring]
    simpa using (continuousGain_neg NF (Real.pi * NF) (Real.pi * NF) 0 0).symm
  rw [hval] at hcomp
  exact hcomp.congr fun ε ↦ by simp [detunedConfocalGain_def, NF]

/-- Refutation of the unqualified outer threshold `|ε| ≥ 16 / (π ν_+) ⇒ G(ε) ≤ (1 / 2) G(0)`
of Lemma 2 (`lem:dof`, `main.tex:1151-1152`) on every symmetric physical link with
`10 ≤ fresnelNumber L`: for every target fraction `c < 1` (in particular `c = 1 / 2`, 3 dB),
there exist arbitrarily large positive range errors `ε` satisfying `|ε| ≥ 16 / (π ν_+)` for which
`detunedConfocalGain L ε > c * confocusingGain (fresnelNumber L)`. -/
theorem counterexample_lemma_dof_symmetric (L : LinearApertureLink)
    (hsym : L.txApertureLen = L.rxApertureLen) (hNF : 10 ≤ fresnelNumber L)
    {c : ℝ} (hc : c < 1) :
    ∃ ε > 0, 16 / (Real.pi * nuPlus L) ≤ |ε| ∧
      c * confocusingGain (fresnelNumber L) < detunedConfocalGain L ε := by
  set NF := fresnelNumber L
  have hNF_pos : 0 < NF := by linarith
  have hG_pos : 0 < confocusingGain NF := by
    have hsharp := (abs_le.mp (theorem_confocus_part_i_sharp (by linarith : (1 : ℝ) ≤ NF))).1
    have hsq : 3 < Real.sqrt NF := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have h8 : 8 / (Real.pi * Real.sqrt NF) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    have hmul : 0 < NF * confocusingGain NF := by linarith
    exact pos_of_mul_pos_right hmul hNF_pos.le
  have hlt : c * confocusingGain NF < confocusingGain NF := by nlinarith
  have hev := (tendsto_detunedConfocalGain_atTop L hsym).eventually (Ioi_mem_nhds hlt)
  obtain ⟨ε, hε_ge, hε_gt⟩ :=
    ((eventually_ge_atTop (max 1 (16 / (Real.pi * nuPlus L)))).and hev).exists
  have hε_pos : 0 < ε := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hε_ge)
  exact ⟨ε, hε_pos, ((le_max_right _ _).trans hε_ge).trans_eq (abs_of_pos hε_pos).symm, hε_gt⟩

/-- Symmetric 30 GHz near-field link (`L_t = L_r = 0.5 m`, `D = 2 m`, `λ = 0.01 m`, `NF = 12.5`)
satisfying the standing paraxial assumptions (`(L_t + L_r) / D = 0.5`). -/
def symmetricLink30GHz : LinearApertureLink where
  txApertureLen := 1 / 2
  rxApertureLen := 1 / 2
  distance := 2
  wavelength := 1 / 100
  txApertureLen_pos := by norm_num
  rxApertureLen_pos := by norm_num
  distance_pos := by norm_num
  wavelength_pos := by norm_num

/-- Concrete counterexample to the unqualified outer threshold of Lemma 2 (`lem:dof`) on the
30 GHz symmetric near-field link `symmetricLink30GHz` (`L_t = L_r = 0.5 m`, `D = 2 m`,
`λ = 0.01 m`, `NF = 12.5`). -/
theorem counterexample_lemma_dof_30GHz :
    ∃ ε > 0, 16 / (Real.pi * nuPlus symmetricLink30GHz) ≤ |ε| ∧
      (1 / 2 : ℝ) * confocusingGain (fresnelNumber symmetricLink30GHz) <
        detunedConfocalGain symmetricLink30GHz ε :=
  counterexample_lemma_dof_symmetric symmetricLink30GHz rfl
    (by rw [fresnelNumber_def]; dsimp [symmetricLink30GHz]; norm_num) (by norm_num)

/-! ### Part 2: Erratum 2 — Unqualified "No Zero" Clause of Proposition 2(b) (`prop:roll`(b)) -/

/-- Counterexample to the unqualified clause "`gfoc - gff` has no zero" of Proposition 2(b)
(`prop:roll`(b), `main.tex:1315-1317`) viewed as a function of `NFe > 0` at fixed roll
`φ ∈ (0, π / 4)`: for every `φ ∈ (0, π / 4)` and every `ρ > 0`, there is a genuine 3D
`TiltedApertureLink` with zero elevation tilts, roll angle `φ`, and projected aperture ratio `ρ`
at which `rolledFocusingGain = rolledSteeringGain`. -/
theorem counterexample_prop_roll_fixed_roll {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ : φ ∈ Ioo 0 (Real.pi / 4)) :
    ∃ T : TiltedApertureLink,
      T.txTilt = 0 ∧ T.rxTilt = 0 ∧ T.rollAngle = φ ∧
      ∃ (ht : 0 < Real.cos T.txTilt) (hr : 0 < Real.cos T.rxTilt),
        apertureRatio (projectedLink T ht hr) = ρ ∧
        0 < fresnelNumber (projectedLink T ht hr) ∧
        rolledFocusingGain (fresnelNumber (projectedLink T ht hr)) T.rollAngle =
          rolledSteeringGain (txFresnelNumber (projectedLink T ht hr))
            (rxFresnelNumber (projectedLink T ht hr))
            (fresnelNumber (projectedLink T ht hr)) T.rollAngle := by
  obtain ⟨NFe, hNFe_pos, hzero⟩ := exists_zero_rolledFocusing_sub_rolledSteering hρ hφ
  let L : LinearApertureLink :=
    { txApertureLen := 1
      rxApertureLen := ρ
      distance := 100 * ρ / NFe
      wavelength := 1 / 100
      txApertureLen_pos := one_pos
      rxApertureLen_pos := hρ
      distance_pos := by positivity
      wavelength_pos := by norm_num }
  let T : TiltedApertureLink :=
    TiltedApertureLink.ofAngles L 0 0 φ (by norm_num) (by norm_num)
  have ht : 0 < Real.cos T.txTilt := by simp [T]
  have hr : 0 < Real.cos T.rxTilt := by simp [T]
  have hρ_eq : apertureRatio (projectedLink T ht hr) = ρ := by
    rw [apertureRatio_projectedLink]; simp [T, L, apertureRatio_def]
  have hNF_eq : fresnelNumber (projectedLink T ht hr) = NFe := by
    rw [fresnelNumber_projectedLink]; simp [T, L, fresnelNumber_def]
    field_simp [hρ.ne', hNFe_pos.ne']
  have hNt_eq : txFresnelNumber (projectedLink T ht hr) = NFe / ρ := by
    rw [txFresnelNumber_eq_div_ratio, hNF_eq, hρ_eq]
  have hNr_eq : rxFresnelNumber (projectedLink T ht hr) = NFe * ρ := by
    rw [rxFresnelNumber_eq_mul_ratio, hNF_eq, hρ_eq]
  refine ⟨T, rfl, rfl, rfl, ht, hr, hρ_eq, hNF_eq ▸ hNFe_pos, ?_⟩
  simpa [T, hNF_eq, hNt_eq, hNr_eq] using hzero

private lemma continuous_rolledSteeringGain_roll (NFe ρ : ℝ) :
    Continuous (fun φ : ℝ ↦ rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ) := by
  have h1 : Continuous fun p : (ℝ × ℝ) × ℝ ↦
      Complex.exp (Complex.I * ((residualPhaseWithOffset (NFe * Real.cos p.1.1)
        (-Real.pi * (NFe / ρ)) (-Real.pi * (NFe * ρ)) 0 0 p.1.2 p.2 : ℝ) : ℂ)) := by
    simp_rw [residualPhaseWithOffset_zero, residualPhase_def]
    fun_prop
  have h2 : Continuous fun p : ℝ × ℝ ↦ ∫ v in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (Complex.I * ((residualPhaseWithOffset (NFe * Real.cos p.1)
        (-Real.pi * (NFe / ρ)) (-Real.pi * (NFe * ρ)) 0 0 p.2 v : ℝ) : ℂ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 (-1 / 2) (1 / 2)
  exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2
    (-1 / 2) (1 / 2)).norm.pow 2).congr fun _ ↦ rfl

/-- Counterexample to the unqualified clause "`gfoc - gff` has no zero" of Proposition 2(b)
(`prop:roll`(b), `main.tex:1315-1317`) viewed as a function of `φ ∈ (0, π / 2]` at fixed large
`NFe`: for every `ρ > 0`, there is a threshold `NFe₀ > 0` such that for every `NFe ≥ NFe₀` there
exists a genuine 3D `TiltedApertureLink` with roll angle `φ ∈ (0, π / 2)`, projected Fresnel number
`NFe`, and projected aperture ratio `ρ` where `rolledFocusingGain = rolledSteeringGain`. -/
theorem counterexample_prop_roll_fixed_NFe {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ NFe₀ > 0, ∀ NFe ≥ NFe₀,
      ∃ T : TiltedApertureLink,
        T.txTilt = 0 ∧ T.rxTilt = 0 ∧ T.rollAngle ∈ Ioo 0 (Real.pi / 2) ∧
        ∃ (ht : 0 < Real.cos T.txTilt) (hr : 0 < Real.cos T.rxTilt),
          apertureRatio (projectedLink T ht hr) = ρ ∧
          fresnelNumber (projectedLink T ht hr) = NFe ∧
          rolledFocusingGain NFe T.rollAngle =
            rolledSteeringGain (txFresnelNumber (projectedLink T ht hr))
              (rxFresnelNumber (projectedLink T ht hr)) NFe T.rollAngle := by
  have hφ6 : Real.pi / 6 ∈ Ioo (0 : ℝ) (Real.pi / 4) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (rolledFocusingGain_lt_rolledSteeringGain_eventually hρ hφ6)
  refine ⟨max 1 N₀, lt_of_lt_of_le one_pos (le_max_left _ _), fun NFe hNFe ↦ ?_⟩
  have hNFe_pos : 0 < NFe := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hNFe)
  have hlo : rolledFocusingGain NFe (Real.pi / 6) <
      rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe (Real.pi / 6) :=
    hN₀ NFe ((le_max_right _ _).trans hNFe)
  have hhi : rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe (Real.pi / 2) <
      rolledFocusingGain NFe (Real.pi / 2) :=
    rolledSteeringGain_lt_rolledFocusingGain_pi_div_two hρ hNFe_pos
  let g : ℝ → ℝ := fun φ ↦
    rolledFocusingGain NFe φ - rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ
  have hg_cont : Continuous g :=
    (((continuous_focusingAmp.comp (continuous_const.mul Real.continuous_cos)).pow 2).congr
      fun φ ↦ by rw [rolledFocusingGain_eq_focusingGain, focusingGain_def]; rfl).sub
      (continuous_rolledSteeringGain_roll NFe ρ)
  obtain ⟨φ, hφ_mem, hφ_zero⟩ := intermediate_value_Icc
    (by linarith [Real.pi_pos] : Real.pi / 6 ≤ Real.pi / 2) hg_cont.continuousOn
    (⟨by dsimp only [g]; linarith, by dsimp only [g]; linarith⟩ :
      (0 : ℝ) ∈ Icc (g (Real.pi / 6)) (g (Real.pi / 2)))
  have hφ_ne_hi : φ ≠ Real.pi / 2 := by
    intro heq; subst heq; dsimp only [g] at hφ_zero; linarith
  have hφ_ioo : φ ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨lt_of_lt_of_le (by positivity) hφ_mem.1, lt_of_le_of_ne hφ_mem.2 hφ_ne_hi⟩
  let L : LinearApertureLink :=
    { txApertureLen := 1
      rxApertureLen := ρ
      distance := 100 * ρ / NFe
      wavelength := 1 / 100
      txApertureLen_pos := one_pos
      rxApertureLen_pos := hρ
      distance_pos := by positivity
      wavelength_pos := by norm_num }
  let T : TiltedApertureLink :=
    TiltedApertureLink.ofAngles L 0 0 φ (by norm_num) (by norm_num)
  have ht : 0 < Real.cos T.txTilt := by simp [T]
  have hr : 0 < Real.cos T.rxTilt := by simp [T]
  have hρ_eq : apertureRatio (projectedLink T ht hr) = ρ := by
    rw [apertureRatio_projectedLink]; simp [T, L, apertureRatio_def]
  have hNF_eq : fresnelNumber (projectedLink T ht hr) = NFe := by
    rw [fresnelNumber_projectedLink]; simp [T, L, fresnelNumber_def]
    field_simp [hρ.ne', hNFe_pos.ne']
  have hNt_eq : txFresnelNumber (projectedLink T ht hr) = NFe / ρ := by
    rw [txFresnelNumber_eq_div_ratio, hNF_eq, hρ_eq]
  have hNr_eq : rxFresnelNumber (projectedLink T ht hr) = NFe * ρ := by
    rw [rxFresnelNumber_eq_mul_ratio, hNF_eq, hρ_eq]
  refine ⟨T, rfl, rfl, hφ_ioo, ht, hr, hρ_eq, hNF_eq, ?_⟩
  simpa [T, hNt_eq, hNr_eq] using sub_eq_zero.mp hφ_zero

end Papers.arxiv_2606_28454

end
