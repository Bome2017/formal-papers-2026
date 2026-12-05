module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul C. W. Davies, Damien A. Easson,
   "Resonant delay in a stationary quantum clock: Lifting the threshold mask", arXiv:2606.02718
   (v1), https://arxiv.org/abs/2606.02718v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2606_02718.SquareWell

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Square-Well Transmission Resonances and Quantitative Threshold Masking

Analysis of transmission resonances, local Lorentzian profiles for the stationary and
threshold-subtracted Peres clocks and the interior dwell time, width comparisons, and
quantitative near-threshold masking for the attractive square well `V(x) = -V₀` on `(0, a)`:

1. Exact transmission probability `swTransProb` and resonance energies `Eₙ = n² π² / a² - V₀`
   where `q(Eₙ) a = n π` and `T(Eₙ) = 1`.
2. Smoothness on `(0, ∞)` and local Lorentzian expansion of `τ_P`, `τ_sub`, and continuous phase
   branches `δ_P(E) = δₙ + arctan(Hₙ (E - Eₙ)) + O((E - Eₙ)²)` near `Eₙ > 0`.
3. Dwell-time Lorentzian comparison, peak equality `τ_{D,n}^{max} = τ_{sub,n}^{max} = Hₙ`,
   width ratio `Δₙ / Γₙ = (2 Eₙ + V₀) / V₀`, and threshold limit `Δₙ / Γₙ → 1` as `Eₙ → 0⁺`.
4. Quantitative threshold masking under `κ a = n π - ε` (`ε → 0⁺`), proved in both the
   fixed-`V₀` (`a(ε) = (n π - ε) / κ`) and fixed-`a` (`κ(ε) = (n π - ε) / a`) conventions:
   `Eₙ ~ 2 κ ε / a`, peak height `~ c₁ ε^{-1/2}`, threshold background `~ c₂ ε^{-3/2}`, and
   masking ratio `~ (n π / 4) ε`.
5. Non-vacuity witness at `V₀ = 1`, `a = 3`, `n = 1`.

## Main declarations

* `Papers.arxiv_2606_02718.swTransProb_eq`, `Papers.arxiv_2606_02718.swTransProb_le_one`,
  `Papers.arxiv_2606_02718.swTransProb_resonanceEnergy_eq_one`: exact transmission probability
  and unit transmission at `Eₙ`.
* `Papers.arxiv_2606_02718.swPeresClock_lorentz_isBigO`,
  `Papers.arxiv_2606_02718.swSubtractedClock_lorentz_isBigO`,
  `Papers.arxiv_2606_02718.subPeresClock_squareWell_lorentz_isBigO`,
  `Papers.arxiv_2606_02718.swTransFactor_phaseBranch_arctan_isBigO`: local Lorentzian and
  arctangent phase expansions.
* `Papers.arxiv_2606_02718.swDwellTime_lorentz_isBigO`,
  `Papers.arxiv_2606_02718.swDwellWidth_div_swResonanceWidth`,
  `Papers.arxiv_2606_02718.tendsto_swDwellWidth_div_swResonanceWidth`: dwell-time width ratios
  and threshold convergence.
* `Papers.arxiv_2606_02718.swMaskingRatio_nearThreshold_isEquivalent`,
  `Papers.arxiv_2606_02718.swMaskingRatio_nearThreshold_fixedWidth_isEquivalent`,
  `Papers.arxiv_2606_02718.squareWell_resonance_witness`: quantitative threshold masking in both
  parameterizations and non-vacuity witness.

## Source correspondence

* `main.tex` (`arXiv:2606.02718v1`):
  Section `\ref{sec:resonances}` (`\eqref{eq:T-exact}`--`\eqref{eq:masking}`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_02718

open Asymptotics Complex Filter MeasureTheory Set Topology

public section

private lemma swKappa_pos {V₀ : ℝ} (hV₀ : 0 < V₀) : 0 < swKappa V₀ := by
  rw [swKappa_apply]; exact Real.sqrt_pos.mpr hV₀

private lemma swKappa_sq {V₀ : ℝ} (hV₀ : 0 ≤ V₀) : swKappa V₀ ^ 2 = V₀ := by
  rw [swKappa_apply, Real.sq_sqrt hV₀]

private lemma swWaveK_pos {E : ℝ} (hE : 0 < E) : 0 < swWaveK E := by
  rw [swWaveK_apply]; exact Real.sqrt_pos.mpr hE

private lemma swWaveQ_pos {V₀ E : ℝ} (h : 0 < E + V₀) : 0 < swWaveQ V₀ E := by
  rw [swWaveQ_apply]; exact Real.sqrt_pos.mpr h

private lemma swWaveQ_sq {V₀ E : ℝ} (h : 0 ≤ E + V₀) : swWaveQ V₀ E ^ 2 = E + V₀ := by
  rw [swWaveQ_apply, Real.sq_sqrt h]

private lemma swTransFactor_eq_inv {V₀ a E : ℝ} (hV₀ : 0 < V₀) (hE : 0 < E) :
    let k : ℝ := swWaveK E
    let q : ℝ := swWaveQ V₀ E
    let A : ℝ := Real.cos (q * a)
    let B : ℝ := (k ^ 2 + q ^ 2) / (2 * k * q) * Real.sin (q * a)
    swTransFactor V₀ a E = ((A : ℂ) - I * (B : ℂ))⁻¹ ∧ (A : ℂ) - I * (B : ℂ) ≠ 0 := by
  intro k q A B
  have hk_pos : 0 < k := swWaveK_pos hE
  have hq_pos : 0 < q := swWaveQ_pos (by positivity)
  have heq : swTransFactor V₀ a E = ((A : ℂ) - I * (B : ℂ))⁻¹ := by
    rw [swTransFactor_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp [A, B, k, q]; push_cast; ring
  have hne : (A : ℂ) - I * (B : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      zero_re, zero_im] at hre him
    have hre' : A = 0 := by linarith
    have him' : B = 0 := by linarith
    have hsin0 : Real.sin (q * a) = 0 :=
      (mul_eq_zero.mp him').resolve_left (by positivity : (k ^ 2 + q ^ 2) / (2 * k * q) ≠ 0)
    have h1 := Real.sin_sq_add_cos_sq (q * a)
    rw [hsin0] at h1; dsimp [A] at hre'; rw [hre'] at h1; norm_num at h1
  exact ⟨heq, hne⟩

/-! ### 1. Exact Transmission Probability and Resonance Energies -/

/-- Exact square-well transmission probability `T(E) = 1 / (1 + V₀² / (4 E (E + V₀)) sin²(q a))`
for `V₀ > 0` and `E > 0`. -/
theorem swTransProb_eq {V₀ a E : ℝ} (hV₀ : 0 < V₀) (hE : 0 < E) :
    swTransProb V₀ a E =
      1 / (1 + V₀ ^ 2 / (4 * E * (E + V₀)) * Real.sin (swWaveQ V₀ E * a) ^ 2) := by
  let k := swWaveK E
  let q := swWaveQ V₀ E
  have hk_pos : 0 < k := swWaveK_pos hE
  have hq_pos : 0 < q := swWaveQ_pos (by positivity)
  have hk2 : k ^ 2 = E := by dsimp only [k]; rw [swWaveK_apply, Real.sq_sqrt hE.le]
  have hq2 : q ^ 2 = E + V₀ := swWaveQ_sq (by positivity)
  have hexp_norm : ‖exp (-I * (k : ℂ) * (a : ℂ))‖ = 1 := by
    rw [show -I * (k : ℂ) * (a : ℂ) = ((-(k * a) : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have htf_sq : ‖swTransFactor V₀ a E‖ ^ 2 =
      (4 * k ^ 2 * q ^ 2) / (4 * k ^ 2 * q ^ 2 + (q ^ 2 - k ^ 2) ^ 2 * Real.sin (q * a) ^ 2) := by
    rw [(swTransFactor_eq_inv hV₀ hE).1, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, mul_zero, one_mul, sub_zero, zero_add]
    have hsc : Real.cos (q * a) ^ 2 = 1 - Real.sin (q * a) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (q * a)]
    have hden : Real.cos (q * a) * Real.cos (q * a) +
        (0 - (k ^ 2 + q ^ 2) / (2 * k * q) * Real.sin (q * a)) *
          (0 - (k ^ 2 + q ^ 2) / (2 * k * q) * Real.sin (q * a)) =
        (4 * k ^ 2 * q ^ 2 + (q ^ 2 - k ^ 2) ^ 2 * Real.sin (q * a) ^ 2) /
          (4 * k ^ 2 * q ^ 2) := by
      rw [← sq, hsc]; field_simp [hk_pos.ne', hq_pos.ne']; ring
    rw [show swWaveK E = k from rfl, show swWaveQ V₀ E = q from rfl]
    rw [hden, inv_div]
  rw [swTransProb_apply, swTransAmp_apply, norm_mul, hexp_norm, one_mul, htf_sq, hk2, hq2]
  dsimp only [q]
  have hpos_den :
      4 * E * (E + V₀) + V₀ ^ 2 * Real.sin (swWaveQ V₀ E * a) ^ 2 ≠ 0 := by positivity
  field_simp [hE.ne', (by positivity : E + V₀ ≠ 0), hpos_den]
  ring

/-- Unit-boundedness `T(E) ≤ 1` of the square-well transmission probability for `V₀ > 0`,
`E > 0`. -/
theorem swTransProb_le_one {V₀ a E : ℝ} (hV₀ : 0 < V₀) (hE : 0 < E) :
    swTransProb V₀ a E ≤ 1 := by
  rw [swTransProb_eq hV₀ hE]
  have hden : 1 ≤ 1 + V₀ ^ 2 / (4 * E * (E + V₀)) * Real.sin (swWaveQ V₀ E * a) ^ 2 := by
    have hnn : 0 ≤ V₀ ^ 2 / (4 * E * (E + V₀)) * Real.sin (swWaveQ V₀ E * a) ^ 2 := by positivity
    linarith
  exact div_le_one_of_le₀ hden (by positivity)

/-- Unit transmission characterization `T(E) = 1 ↔ sin(q a) = 0` for `V₀ > 0` and `E > 0`. -/
theorem swTransProb_eq_one_iff {V₀ a E : ℝ} (hV₀ : 0 < V₀) (hE : 0 < E) :
    swTransProb V₀ a E = 1 ↔ Real.sin (swWaveQ V₀ E * a) = 0 := by
  rw [swTransProb_eq hV₀ hE]
  have hc_pos : 0 < V₀ ^ 2 / (4 * E * (E + V₀)) := by positivity
  have hden_pos : 0 < 1 + V₀ ^ 2 / (4 * E * (E + V₀)) * Real.sin (swWaveQ V₀ E * a) ^ 2 := by
    positivity
  rw [one_div, inv_eq_one, add_eq_left, mul_eq_zero, sq_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_left hc_pos.ne', fun h ↦ Or.inr h⟩

/-- At any positive resonance energy `Eₙ = n² π² / a² - V₀ > 0`, the interior wavenumber satisfies
`q(Eₙ) a = n π` and `T(Eₙ) = 1`. -/
theorem swTransProb_resonanceEnergy_eq_one {V₀ a : ℝ} {n : ℕ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hE : 0 < swResonanceEnergy V₀ a n) :
    swWaveQ V₀ (swResonanceEnergy V₀ a n) * a = (n : ℝ) * Real.pi ∧
      swTransProb V₀ a (swResonanceEnergy V₀ a n) = 1 := by
  have hq : swWaveQ V₀ (swResonanceEnergy V₀ a n) * a = (n : ℝ) * Real.pi := by
    rw [swWaveQ_apply, swResonanceEnergy_def]
    have hadd : (n : ℝ) ^ 2 * Real.pi ^ 2 / a ^ 2 - V₀ + V₀ =
        ((n : ℝ) * Real.pi / a) ^ 2 := by ring
    rw [hadd, Real.sqrt_sq (by positivity), div_mul_cancel₀ _ ha.ne']
  refine ⟨hq, (swTransProb_eq_one_iff hV₀ hE).mpr ?_⟩
  rw [hq, Real.sin_nat_mul_pi]

/-! ### 2. Local Lorentzian Profile and Phase-Branch Expansion for `τ_P` and `τ_sub` -/

/-- Exact width-height relation `Γₙ = 2 / Hₙ` and positivity of `Hₙ` and `Γₙ` for
`V₀, a, Eₙ > 0`. -/
theorem swResonanceWidth_eq_two_div_height {V₀ a Eₙ : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hE : 0 < Eₙ) :
    swResonanceWidth V₀ a Eₙ = 2 / swResonanceHeight V₀ a Eₙ ∧
      0 < swResonanceHeight V₀ a Eₙ ∧ 0 < swResonanceWidth V₀ a Eₙ := by
  have hs : 0 < Real.sqrt Eₙ := Real.sqrt_pos.mpr hE
  have hH_pos : 0 < swResonanceHeight V₀ a Eₙ := by rw [swResonanceHeight_def]; positivity
  have hW_pos : 0 < swResonanceWidth V₀ a Eₙ := by rw [swResonanceWidth_def]; positivity
  refine ⟨?_, hH_pos, hW_pos⟩
  rw [swResonanceWidth_def, swResonanceHeight_def]
  field_simp [hs.ne', ha.ne', (by positivity : Eₙ + V₀ ≠ 0), (by positivity : 2 * Eₙ + V₀ ≠ 0)]
  ring

/-- Algebraic equivalence between the peak-height and FWHM forms of the Breit--Wigner Lorentzian
whenever `H > 0` and `Γ = 2 / H`. -/
theorem swLorentzian_eq_width_form {H Γ E Eₙ : ℝ} (hH : 0 < H) (hΓ : Γ = 2 / H) :
    H / (1 + H ^ 2 * (E - Eₙ) ^ 2) = (Γ / 2) / ((E - Eₙ) ^ 2 + (Γ / 2) ^ 2) := by
  rw [hΓ]
  field_simp [hH.ne']
  ring

/-- Exact resonance evaluation `τ_P(Eₙ) = Hₙ` at any positive transmission resonance energy
`Eₙ > 0`. -/
theorem swPeresClock_at_resonance {V₀ a : ℝ} {n : ℕ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hE : 0 < swResonanceEnergy V₀ a n) :
    swPeresClock V₀ a (swResonanceEnergy V₀ a n) =
      swResonanceHeight V₀ a (swResonanceEnergy V₀ a n) := by
  set Eₙ := swResonanceEnergy V₀ a n
  have hqa := (swTransProb_resonanceEnergy_eq_one hV₀ ha hE).1
  have hsin1 : Real.sin (swWaveQ V₀ Eₙ * a) = 0 := by rw [hqa, Real.sin_nat_mul_pi]
  have hsin2 : Real.sin (2 * swWaveQ V₀ Eₙ * a) = 0 := by
    rw [show 2 * swWaveQ V₀ Eₙ * a = ((2 * n : ℕ) : ℝ) * Real.pi by
      push_cast; linarith [hqa], Real.sin_nat_mul_pi]
  have hk_pos : 0 < swWaveK Eₙ := swWaveK_pos hE
  have hq_pos : 0 < swWaveQ V₀ Eₙ := swWaveQ_pos (by positivity)
  have hk2 : swWaveK Eₙ ^ 2 = Eₙ := by rw [swWaveK_apply, Real.sq_sqrt hE.le]
  have hq2 : swWaveQ V₀ Eₙ ^ 2 = Eₙ + V₀ := swWaveQ_sq (by positivity)
  rw [swPeresClock_eq hV₀ hE, hsin1, hsin2, zero_pow two_ne_zero, mul_zero, mul_zero, sub_zero,
    add_zero, swResonanceHeight_def, swWaveK_apply]
  field_simp [hk_pos.ne', hq_pos.ne', (by positivity : Real.sqrt Eₙ ≠ 0)]
  rw [← swWaveK_apply, hk2, hq2]; ring

/-- Smoothness (`C^∞`, in fact real-analytic `ContDiffOn ℝ ⊤`) of the stationary Peres clock
`τ_P(E)` on `(0, ∞)` for `V₀ > 0`. -/
theorem contDiffOn_swPeresClock {V₀ a : ℝ} (hV₀ : 0 < V₀) :
    ContDiffOn ℝ ⊤ (swPeresClock V₀ a) (Ioi 0) := by
  have hk_cd : ContDiffOn ℝ ⊤ Real.sqrt (Ioi 0) :=
    contDiffOn_id.sqrt fun _ hx ↦ hx.ne'
  have hq_cd : ContDiffOn ℝ ⊤ (swWaveQ V₀) (Ioi 0) := by
    refine ((contDiffOn_id.add (contDiffOn_const (c := V₀))).sqrt
      fun E (hE : E ∈ Ioi 0) ↦ ?_).congr fun E _ ↦ swWaveQ_apply V₀ E
    have hEp : 0 < E := hE
    dsimp; positivity
  have hnum_cd : ContDiffOn ℝ ⊤ (fun E : ℝ ↦
      a * E * swWaveQ V₀ E * (2 * E + V₀) -
        (1 / 2 : ℝ) * V₀ ^ 2 * Real.sin (2 * swWaveQ V₀ E * a)) (Ioi 0) := by
    have h1 : ContDiffOn ℝ ⊤ (fun E : ℝ ↦ a * E * swWaveQ V₀ E * (2 * E + V₀)) (Ioi 0) :=
      (((contDiffOn_const.mul contDiffOn_id).mul hq_cd).mul
        ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const))
    have h2 : ContDiffOn ℝ ⊤ (fun E : ℝ ↦ (1 / 2 : ℝ) * V₀ ^ 2 *
        Real.sin (2 * swWaveQ V₀ E * a)) (Ioi 0) :=
      contDiffOn_const.mul (((contDiffOn_const.mul hq_cd).mul contDiffOn_const).sin)
    exact h1.sub h2
  have hden_cd : ContDiffOn ℝ ⊤ (fun E : ℝ ↦
      Real.sqrt E * swWaveQ V₀ E *
        (4 * E * swWaveQ V₀ E ^ 2 + V₀ ^ 2 * Real.sin (swWaveQ V₀ E * a) ^ 2)) (Ioi 0) := by
    have h1 : ContDiffOn ℝ ⊤ (fun E : ℝ ↦ 4 * E * swWaveQ V₀ E ^ 2) (Ioi 0) :=
      (contDiffOn_const.mul contDiffOn_id).mul (hq_cd.pow 2)
    have h2 : ContDiffOn ℝ ⊤ (fun E : ℝ ↦ V₀ ^ 2 * Real.sin (swWaveQ V₀ E * a) ^ 2) (Ioi 0) :=
      contDiffOn_const.mul (((hq_cd.mul contDiffOn_const).sin).pow 2)
    exact (hk_cd.mul hq_cd).mul (h1.add h2)
  have hden_ne : ∀ E ∈ Ioi (0 : ℝ),
      Real.sqrt E * swWaveQ V₀ E *
        (4 * E * swWaveQ V₀ E ^ 2 + V₀ ^ 2 * Real.sin (swWaveQ V₀ E * a) ^ 2) ≠ 0 := by
    intro E (hE : 0 < E)
    have hq_pos : 0 < swWaveQ V₀ E := swWaveQ_pos (by positivity)
    positivity
  refine (hnum_cd.div hden_cd hden_ne).congr fun E (hE : 0 < E) ↦ ?_
  have hq2 : swWaveQ V₀ E ^ 2 = E + V₀ := swWaveQ_sq (by positivity)
  rw [swPeresClock_eq hV₀ hE, swWaveK_apply, Real.sq_sqrt hE.le, hq2, Pi.div_apply]
  rw [show E + (E + V₀) = 2 * E + V₀ by ring, show E + V₀ - E = V₀ by ring, hq2]

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `swSubtractedClock V₀ a` on `(0, ∞)` for `V₀ > 0`
(representing the generic subtracted clock `τ_sub` whenever `sin(κ a) ≠ 0`). -/
theorem contDiffOn_swSubtractedClock {V₀ a : ℝ} (hV₀ : 0 < V₀) :
    ContDiffOn ℝ ⊤ (swSubtractedClock V₀ a) (Ioi 0) := by
  have hsub_cd : ContDiffOn ℝ ⊤ (fun E : ℝ ↦ swThresholdCoeff V₀ a / Real.sqrt E) (Ioi 0) :=
    contDiffOn_const.div (contDiffOn_id.sqrt fun _ hx ↦ hx.ne')
      fun _ (hx : 0 < _) ↦ (Real.sqrt_pos.mpr hx).ne'
  refine ((contDiffOn_swPeresClock (a := a) hV₀).sub hsub_cd).congr fun E _ ↦ ?_
  exact swSubtractedClock_apply V₀ a E

private lemma contDiff_lorentzian (Hₙ Eₙ : ℝ) :
    ContDiff ℝ ⊤ (fun E : ℝ ↦ Hₙ / (1 + Hₙ ^ 2 * (E - Eₙ) ^ 2)) := by
  refine contDiff_const.div ?_ fun E ↦ ?_
  · exact contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
  · positivity

/-- Smoothness (`ContDiffOn ℝ ⊤`) on `(0, ∞)` of the non-resonant background
`τ_P(E) - Hₙ / (1 + Hₙ² (E - Eₙ)²)` around any `Eₙ, Hₙ`. -/
theorem contDiffOn_swPeresClock_sub_lorentzian {V₀ a Eₙ Hₙ : ℝ} (hV₀ : 0 < V₀) :
    ContDiffOn ℝ ⊤ (fun E : ℝ ↦ swPeresClock V₀ a E - Hₙ / (1 + Hₙ ^ 2 * (E - Eₙ) ^ 2))
      (Ioi 0) :=
  (contDiffOn_swPeresClock hV₀).sub (contDiff_lorentzian Hₙ Eₙ).contDiffOn

/-- Smoothness (`ContDiffOn ℝ ⊤`) on `(0, ∞)` of the subtracted-clock non-resonant background
`swSubtractedClock V₀ a E - Hₙ / (1 + Hₙ² (E - Eₙ)²)` for `V₀ > 0`. -/
theorem contDiffOn_swSubtractedClock_sub_lorentzian {V₀ a Eₙ Hₙ : ℝ} (hV₀ : 0 < V₀) :
    ContDiffOn ℝ ⊤ (fun E : ℝ ↦ swSubtractedClock V₀ a E - Hₙ / (1 + Hₙ ^ 2 * (E - Eₙ) ^ 2))
      (Ioi 0) :=
  (contDiffOn_swSubtractedClock hV₀).sub (contDiff_lorentzian Hₙ Eₙ).contDiffOn

/-- Local Lorentzian expansion of `τ_P(E)` near a positive resonance `Eₙ > 0`:
`τ_P(E) - Hₙ / (1 + Hₙ² (E - Eₙ)²) = O(E - Eₙ)` as `E → Eₙ`. -/
theorem swPeresClock_lorentz_isBigO {V₀ a : ℝ} {n : ℕ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hE : 0 < swResonanceEnergy V₀ a n) :
    let Eₙ := swResonanceEnergy V₀ a n
    let Hₙ := swResonanceHeight V₀ a Eₙ
    (fun E ↦ swPeresClock V₀ a E - Hₙ / (1 + Hₙ ^ 2 * (E - Eₙ) ^ 2)) =O[𝓝 Eₙ]
      (fun E ↦ E - Eₙ) := by
  intro Eₙ Hₙ
  let f : ℝ → ℝ := fun E ↦ swPeresClock V₀ a E - Hₙ / (1 + Hₙ ^ 2 * (E - Eₙ) ^ 2)
  have hf_diff : DifferentiableAt ℝ f Eₙ :=
    ((contDiffOn_swPeresClock_sub_lorentzian (Eₙ := Eₙ) (Hₙ := Hₙ) hV₀).contDiffAt
      (isOpen_Ioi.mem_nhds hE)).differentiableAt (by simp)
  have hf_zero : f Eₙ = 0 := by
    dsimp only [f]
    rw [swPeresClock_at_resonance hV₀ ha hE]
    dsimp only [Hₙ, Eₙ]
    simp
  have hO := hf_diff.hasDerivAt.isBigO_sub
  simpa only [hf_zero, sub_zero] using hO

/-- Width-form local Lorentzian expansion of `τ_P(E)` near a positive resonance `Eₙ > 0`:
`τ_P(E) - (Γₙ / 2) / ((E - Eₙ)² + (Γₙ / 2)²) = O(E - Eₙ)` as `E → Eₙ`. -/
theorem swPeresClock_width_isBigO {V₀ a : ℝ} {n : ℕ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hE : 0 < swResonanceEnergy V₀ a n) :
    let Eₙ := swResonanceEnergy V₀ a n
    let Γₙ := swResonanceWidth V₀ a Eₙ
    (fun E ↦ swPeresClock V₀ a E - (Γₙ / 2) / ((E - Eₙ) ^ 2 + (Γₙ / 2) ^ 2)) =O[𝓝 Eₙ]
      (fun E ↦ E - Eₙ) := by
  intro Eₙ Γₙ
  obtain ⟨hΓ, hH_pos, _⟩ := swResonanceWidth_eq_two_div_height hV₀ ha hE
  refine (swPeresClock_lorentz_isBigO hV₀ ha hE).congr' (Eventually.of_forall fun E ↦ ?_)
    EventuallyEq.rfl
  dsimp only; dsimp only [Eₙ, Γₙ]
  rw [swLorentzian_eq_width_form hH_pos hΓ]

/-- Local Lorentzian expansion of `swSubtractedClock V₀ a E` near a positive resonance `Eₙ > 0`
with smooth background value `-C_thr / √Eₙ`. -/
theorem swSubtractedClock_lorentz_isBigO {V₀ a : ℝ} {n : ℕ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hE : 0 < swResonanceEnergy V₀ a n) :
    let Eₙ := swResonanceEnergy V₀ a n
    let Hₙ := swResonanceHeight V₀ a Eₙ
    (fun E ↦ swSubtractedClock V₀ a E -
      (Hₙ / (1 + Hₙ ^ 2 * (E - Eₙ) ^ 2) - swThresholdCoeff V₀ a / Real.sqrt Eₙ)) =O[𝓝 Eₙ]
      (fun E ↦ E - Eₙ) := by
  intro Eₙ Hₙ
  let f : ℝ → ℝ := fun E ↦
    swSubtractedClock V₀ a E -
      (Hₙ / (1 + Hₙ ^ 2 * (E - Eₙ) ^ 2) - swThresholdCoeff V₀ a / Real.sqrt Eₙ)
  have hf_diff : DifferentiableAt ℝ f Eₙ := by
    have hbg := ((contDiffOn_swSubtractedClock_sub_lorentzian (a := a) (Eₙ := Eₙ) (Hₙ := Hₙ)
      hV₀).contDiffAt (isOpen_Ioi.mem_nhds hE)).differentiableAt (by simp)
    have hbg2 := hbg.add (differentiableAt_const (swThresholdCoeff V₀ a / Real.sqrt Eₙ))
    refine hbg2.congr_of_eventuallyEq (Eventually.of_forall fun E ↦ ?_)
    rw [Pi.add_apply]; dsimp only [f]; ring
  have hf_zero : f Eₙ = 0 := by
    dsimp only [f]
    rw [swSubtractedClock_apply, swPeresClock_at_resonance hV₀ ha hE]
    dsimp only [Hₙ, Eₙ]
    simp
  have hO := hf_diff.hasDerivAt.isBigO_sub
  simpa only [hf_zero, sub_zero] using hO

/-- Width-form local Lorentzian expansion of `swSubtractedClock V₀ a E` near `Eₙ > 0`. -/
theorem swSubtractedClock_width_isBigO {V₀ a : ℝ} {n : ℕ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hE : 0 < swResonanceEnergy V₀ a n) :
    let Eₙ := swResonanceEnergy V₀ a n
    let Γₙ := swResonanceWidth V₀ a Eₙ
    (fun E ↦ swSubtractedClock V₀ a E -
      ((Γₙ / 2) / ((E - Eₙ) ^ 2 + (Γₙ / 2) ^ 2) - swThresholdCoeff V₀ a / Real.sqrt Eₙ))
      =O[𝓝 Eₙ] (fun E ↦ E - Eₙ) := by
  intro Eₙ Γₙ
  obtain ⟨hΓ, hH_pos, _⟩ := swResonanceWidth_eq_two_div_height hV₀ ha hE
  refine (swSubtractedClock_lorentz_isBigO hV₀ ha hE).congr'
    (Eventually.of_forall fun E ↦ ?_) EventuallyEq.rfl
  dsimp only; dsimp only [Eₙ, Γₙ]
  rw [swLorentzian_eq_width_form hH_pos hΓ]

/-- Canonical Lorentzian expansion of `subPeresClock a (squareWellPotential V₀ a)` near a
positive resonance `Eₙ > 0` in the generic sector `sin(κ a) ≠ 0` (`eq:tausub-Lorentz`). -/
theorem subPeresClock_squareWell_lorentz_isBigO {V₀ a : ℝ} {n : ℕ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hsin : Real.sin (swKappa V₀ * a) ≠ 0) (hE : 0 < swResonanceEnergy V₀ a n) :
    let Eₙ := swResonanceEnergy V₀ a n
    let Hₙ := swResonanceHeight V₀ a Eₙ
    (fun E ↦ subPeresClock a (squareWellPotential V₀ a) E -
      (Hₙ / (1 + Hₙ ^ 2 * (E - Eₙ) ^ 2) +
        thrLength a (squareWellPotential V₀ a) / Real.sqrt Eₙ))
      =O[𝓝 Eₙ] (fun E ↦ E - Eₙ) := by
  intro Eₙ Hₙ
  refine (swSubtractedClock_lorentz_isBigO hV₀ ha hE).congr' ?_ EventuallyEq.rfl
  filter_upwards [isOpen_Ioi.mem_nhds hE] with E (hEp : 0 < E)
  rw [subPeresClock_squareWell hV₀ ha hEp hsin, thrLength_squareWell hV₀ ha hsin]
  dsimp only [Eₙ, Hₙ]; ring

/-- Canonical width-form Lorentzian expansion of `subPeresClock a (squareWellPotential V₀ a)`
near a positive resonance `Eₙ > 0` in the generic sector `sin(κ a) ≠ 0`. -/
theorem subPeresClock_squareWell_width_isBigO {V₀ a : ℝ} {n : ℕ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hsin : Real.sin (swKappa V₀ * a) ≠ 0) (hE : 0 < swResonanceEnergy V₀ a n) :
    let Eₙ := swResonanceEnergy V₀ a n
    let Γₙ := swResonanceWidth V₀ a Eₙ
    (fun E ↦ subPeresClock a (squareWellPotential V₀ a) E -
      ((Γₙ / 2) / ((E - Eₙ) ^ 2 + (Γₙ / 2) ^ 2) +
        thrLength a (squareWellPotential V₀ a) / Real.sqrt Eₙ))
      =O[𝓝 Eₙ] (fun E ↦ E - Eₙ) := by
  intro Eₙ Γₙ
  obtain ⟨hΓ, hH_pos, _⟩ := swResonanceWidth_eq_two_div_height hV₀ ha hE
  refine (subPeresClock_squareWell_lorentz_isBigO hV₀ ha hsin hE).congr'
    (Eventually.of_forall fun E ↦ ?_) EventuallyEq.rfl
  dsimp only; dsimp only [Eₙ, Γₙ]
  rw [swLorentzian_eq_width_form hH_pos hΓ]

/-- Existence of a `C¹` global continuous phase branch of `swTransFactor V₀ a` on `(0, ∞)`
whose derivative is `swPeresClock V₀ a`. -/
theorem exists_isPhaseBranch_swTransFactor {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a) :
    ∃ δ : ℝ → ℝ, IsPhaseBranch (swTransFactor V₀ a) δ (Ioi 0) ∧
      ∀ E > 0, HasDerivAt δ (swPeresClock V₀ a E) E := by
  obtain ⟨δ, hbr, hd⟩ :=
    exists_isPhaseBranch_transFactor (isCompactPotential_squareWell V₀ ha.le)
  obtain ⟨hbr1, hbr2⟩ := isPhaseBranch_iff.mp hbr
  refine ⟨δ, isPhaseBranch_iff.mpr ⟨hbr1, fun E (hE : 0 < E) ↦ ?_⟩, fun E hE ↦ ?_⟩
  · rw [← transFactor_squareWell hV₀ ha hE]; exact hbr2 E hE
  · rw [← peresClock_squareWell hV₀ ha hE]; exact hd E hE

/-- Local arctangent phase expansion near a positive resonance `Eₙ > 0`: for any continuous phase
branch `δ` of `swTransFactor V₀ a` on `(0, ∞)`,
`δ(E) - (δ(Eₙ) + arctan(Hₙ (E - Eₙ))) = O((E - Eₙ)²)` as `E → Eₙ`. -/
theorem swTransFactor_phaseBranch_arctan_isBigO {V₀ a : ℝ} {n : ℕ} {δ : ℝ → ℝ}
    (hV₀ : 0 < V₀) (ha : 0 < a) (hE : 0 < swResonanceEnergy V₀ a n)
    (hbr : IsPhaseBranch (swTransFactor V₀ a) δ (Ioi 0)) :
    let Eₙ := swResonanceEnergy V₀ a n
    let Hₙ := swResonanceHeight V₀ a Eₙ
    (fun E ↦ δ E - (δ Eₙ + Real.arctan (Hₙ * (E - Eₙ)))) =O[𝓝 Eₙ]
      (fun E ↦ (E - Eₙ) ^ 2) := by
  intro Eₙ Hₙ
  have hV := isCompactPotential_squareWell V₀ ha.le
  have hδ_deriv : ∀ E ∈ Ioi (0 : ℝ), HasDerivAt δ (swPeresClock V₀ a E) E := by
    intro E (hEp : 0 < E)
    obtain ⟨w', hw', _⟩ := hasDerivAt_transFactor_sqrt hV hEp
    have hev : (fun e : ℝ ↦ transFactor a (squareWellPotential V₀ a) (Real.sqrt e)) =ᶠ[𝓝 E]
        swTransFactor V₀ a := by
      filter_upwards [isOpen_Ioi.mem_nhds hEp] with e he
      exact transFactor_squareWell hV₀ ha he
    have hsw : HasDerivAt (swTransFactor V₀ a) w' E := hw'.congr_of_eventuallyEq hev.symm
    have hw0 : swTransFactor V₀ a E ≠ 0 := by
      rw [← transFactor_squareWell hV₀ ha hEp, transFactor_apply]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
        (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hEp)))
        (scattDenom_ne_zero hV (Real.sqrt_ne_zero'.mpr hEp))
    have hpd := hbr.hasDerivAt_phaseDeriv (isOpen_Ioi.mem_nhds hEp) hsw hw0
    rwa [← swPeresClock_apply] at hpd
  let φ : ℝ → ℝ := fun E ↦ δ E - (δ Eₙ + Real.arctan (Hₙ * (E - Eₙ)))
  let g : ℝ → ℝ := fun E ↦ swPeresClock V₀ a E - Hₙ / (1 + Hₙ ^ 2 * (E - Eₙ) ^ 2)
  have hφ_deriv : ∀ E ∈ Ioi (0 : ℝ), HasDerivAt φ (g E) E := by
    intro E hEp
    have hlin : HasDerivAt (fun t : ℝ ↦ Hₙ * (t - Eₙ)) Hₙ E := by
      simpa using ((hasDerivAt_id E).sub_const Eₙ).const_mul Hₙ
    have harc : HasDerivAt (fun t : ℝ ↦ δ Eₙ + Real.arctan (Hₙ * (t - Eₙ)))
        (Hₙ / (1 + Hₙ ^ 2 * (E - Eₙ) ^ 2)) E := by
      have h1 := ((Real.hasDerivAt_arctan (Hₙ * (E - Eₙ))).comp E hlin).const_add (δ Eₙ)
      refine h1.congr_deriv ?_
      rw [mul_pow, one_div_mul_eq_div]
    exact (hδ_deriv E hEp).sub harc
  obtain ⟨C, _, hC⟩ := (swPeresClock_lorentz_isBigO hV₀ ha hE).exists_nonneg
  have hC' := hC.bound
  rw [Metric.eventually_nhds_iff] at hC'
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hC'
  let r : ℝ := min r₀ Eₙ
  have hr_pos : 0 < r := lt_min hr₀_pos hE
  refine IsBigO.of_bound C ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨r, hr_pos, fun E hEr ↦ ?_⟩
  have hsub_in : ∀ t ∈ Icc (min Eₙ E) (max Eₙ E),
      t ∈ Metric.ball Eₙ r ∧ t ∈ Ioi (0 : ℝ) ∧ |t - Eₙ| ≤ |E - Eₙ| := by
    intro t ht
    have hle : |t - Eₙ| ≤ |E - Eₙ| := by
      rw [abs_le]
      rcases le_total Eₙ E with h | h
      · rw [min_eq_left h, max_eq_right h] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr h)]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · rw [min_eq_right h, max_eq_left h] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr h)]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hball : t ∈ Metric.ball Eₙ r := by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [Real.dist_eq] at hEr
      exact hle.trans_lt hEr
    have hpos : t ∈ Ioi (0 : ℝ) := by
      rw [Metric.mem_ball, Real.dist_eq] at hball
      have : Eₙ - r < t := by linarith [neg_abs_le (t - Eₙ)]
      exact lt_of_le_of_lt (by linarith [min_le_right r₀ Eₙ]) this
    exact ⟨hball, hpos, hle⟩
  have hdiff_on : ∀ t ∈ Icc (min Eₙ E) (max Eₙ E), DifferentiableAt ℝ φ t := fun t ht ↦
    (hφ_deriv t (hsub_in t ht).2.1).differentiableAt
  have hbd_on : ∀ t ∈ Icc (min Eₙ E) (max Eₙ E), ‖deriv φ t‖ ≤ C * |E - Eₙ| := by
    intro t ht
    obtain ⟨hball, hpos, hle⟩ := hsub_in t ht
    rw [(hφ_deriv t hpos).deriv]
    have ht0 : dist t Eₙ < r₀ := (Metric.mem_ball.mp hball).trans_le (min_le_left r₀ Eₙ)
    have hgt : ‖g t‖ ≤ C * ‖t - Eₙ‖ := hr₀ ht0
    simp only [Real.norm_eq_abs] at hgt ⊢
    exact hgt.trans (by gcongr)
  have hmvt := (convex_Icc (min Eₙ E) (max Eₙ E)).norm_image_sub_le_of_norm_deriv_le hdiff_on
    hbd_on ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  have hφ_zero : φ Eₙ = 0 := by simp [φ]
  simp only [hφ_zero, zero_sub, norm_neg, Real.norm_eq_abs] at hmvt
  rw [abs_sub_comm Eₙ E] at hmvt
  simp only [Real.norm_eq_abs, abs_sq]
  exact hmvt.trans_eq (by rw [mul_assoc, ← sq, sq_abs])

/-! ### 3. Dwell-Time Resonance Comparison -/

/-- Exact dwell-time peak evaluation `τ_D(Eₙ) = Hₙ = τ_{sub,n}^{max}` at any positive resonance
energy `Eₙ > 0`. -/
theorem swDwellTime_at_resonance {V₀ a : ℝ} {n : ℕ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hE : 0 < swResonanceEnergy V₀ a n) :
    swDwellTime V₀ a (swResonanceEnergy V₀ a n) =
      swResonanceHeight V₀ a (swResonanceEnergy V₀ a n) := by
  set Eₙ := swResonanceEnergy V₀ a n
  have hqa := (swTransProb_resonanceEnergy_eq_one hV₀ ha hE).1
  have hsin1 : Real.sin (swWaveQ V₀ Eₙ * a) = 0 := by rw [hqa, Real.sin_nat_mul_pi]
  have hsin2 : Real.sin (2 * swWaveQ V₀ Eₙ * a) = 0 := by
    rw [show 2 * swWaveQ V₀ Eₙ * a = ((2 * n : ℕ) : ℝ) * Real.pi by
      push_cast; linarith [hqa], Real.sin_nat_mul_pi]
  have hk_pos : 0 < swWaveK Eₙ := swWaveK_pos hE
  have hq_pos : 0 < swWaveQ V₀ Eₙ := swWaveQ_pos (by positivity)
  have hk2 : swWaveK Eₙ ^ 2 = Eₙ := by rw [swWaveK_apply, Real.sq_sqrt hE.le]
  have hq2 : swWaveQ V₀ Eₙ ^ 2 = Eₙ + V₀ := swWaveQ_sq (by positivity)
  rw [swDwellTime_eq hV₀ hE, hsin1, hsin2, zero_pow two_ne_zero, mul_zero, mul_zero, add_zero,
    add_zero, swResonanceHeight_def, swWaveK_apply]
  field_simp [hk_pos.ne', hq_pos.ne', (by positivity : Real.sqrt Eₙ ≠ 0)]
  rw [← swWaveK_apply, hk2, hq2]; ring

/-- Smoothness (`ContDiffOn ℝ ⊤`) of the square-well dwell time `τ_D(E)` on `(0, ∞)`. -/
theorem contDiffOn_swDwellTime {V₀ a : ℝ} (hV₀ : 0 < V₀) :
    ContDiffOn ℝ ⊤ (swDwellTime V₀ a) (Ioi 0) := by
  have hk_cd : ContDiffOn ℝ ⊤ Real.sqrt (Ioi 0) :=
    contDiffOn_id.sqrt fun _ hx ↦ hx.ne'
  have hq_cd : ContDiffOn ℝ ⊤ (swWaveQ V₀) (Ioi 0) := by
    refine ((contDiffOn_id.add (contDiffOn_const (c := V₀))).sqrt
      fun E (hE : E ∈ Ioi 0) ↦ ?_).congr fun E _ ↦ swWaveQ_apply V₀ E
    have hEp : 0 < E := hE
    dsimp; positivity
  have hq_ne : ∀ E ∈ Ioi (0 : ℝ), swWaveQ V₀ E ≠ 0 := fun E (hE : 0 < E) ↦
    (swWaveQ_pos (by positivity)).ne'
  have hnum_cd : ContDiffOn ℝ ⊤ (fun E : ℝ ↦
      Real.sqrt E * (2 * a * (2 * E + V₀) +
        (V₀ / swWaveQ V₀ E) * Real.sin (2 * swWaveQ V₀ E * a))) (Ioi 0) := by
    have h1 : ContDiffOn ℝ ⊤ (fun E : ℝ ↦ 2 * a * (2 * E + V₀)) (Ioi 0) :=
      contDiffOn_const.mul ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const)
    have h2 : ContDiffOn ℝ ⊤ (fun E : ℝ ↦
        (V₀ / swWaveQ V₀ E) * Real.sin (2 * swWaveQ V₀ E * a)) (Ioi 0) :=
      (contDiffOn_const.div hq_cd hq_ne).mul
        (((contDiffOn_const.mul hq_cd).mul contDiffOn_const).sin)
    exact hk_cd.mul (h1.add h2)
  have hden_cd : ContDiffOn ℝ ⊤ (fun E : ℝ ↦
      2 * (4 * E * swWaveQ V₀ E ^ 2 + V₀ ^ 2 * Real.sin (swWaveQ V₀ E * a) ^ 2)) (Ioi 0) := by
    have h1 : ContDiffOn ℝ ⊤ (fun E : ℝ ↦ 4 * E * swWaveQ V₀ E ^ 2) (Ioi 0) :=
      (contDiffOn_const.mul contDiffOn_id).mul (hq_cd.pow 2)
    have h2 : ContDiffOn ℝ ⊤ (fun E : ℝ ↦ V₀ ^ 2 * Real.sin (swWaveQ V₀ E * a) ^ 2) (Ioi 0) :=
      contDiffOn_const.mul (((hq_cd.mul contDiffOn_const).sin).pow 2)
    exact contDiffOn_const.mul (h1.add h2)
  have hden_ne : ∀ E ∈ Ioi (0 : ℝ),
      2 * (4 * E * swWaveQ V₀ E ^ 2 + V₀ ^ 2 * Real.sin (swWaveQ V₀ E * a) ^ 2) ≠ 0 := by
    intro E (hE : 0 < E)
    have hq_pos : 0 < swWaveQ V₀ E := swWaveQ_pos (by positivity)
    positivity
  refine (hnum_cd.div hden_cd hden_ne).congr fun E (hE : 0 < E) ↦ ?_
  have hq2 : swWaveQ V₀ E ^ 2 = E + V₀ := swWaveQ_sq (by positivity)
  rw [swDwellTime_eq hV₀ hE, swWaveK_apply, Real.sq_sqrt hE.le, hq2, Pi.div_apply]
  rw [show E + (E + V₀) = 2 * E + V₀ by ring, show E + V₀ - E = V₀ by ring, hq2]

private lemma contDiff_dwellLorentzian (Δₙ Hₙ Eₙ : ℝ) :
    ContDiff ℝ ⊤ (fun E : ℝ ↦ Hₙ / (1 + ((E - Eₙ) / (Δₙ / 2)) ^ 2)) := by
  refine contDiff_const.div ?_ fun E ↦ ?_
  · exact contDiff_const.add
      ((((contDiff_id.sub contDiff_const).div_const (Δₙ / 2))).pow 2)
  · positivity

/-- Smoothness (`ContDiffOn ℝ ⊤`) on `(0, ∞)` of the dwell-time non-resonant background
`τ_D(E) - Hₙ / (1 + ((E - Eₙ) / (Δₙ / 2))²)` for `V₀ > 0`. -/
theorem contDiffOn_swDwellTime_sub_lorentzian {V₀ a Eₙ Hₙ Δₙ : ℝ} (hV₀ : 0 < V₀) :
    ContDiffOn ℝ ⊤ (fun E : ℝ ↦ swDwellTime V₀ a E - Hₙ / (1 + ((E - Eₙ) / (Δₙ / 2)) ^ 2))
      (Ioi 0) :=
  (contDiffOn_swDwellTime hV₀).sub (contDiff_dwellLorentzian Δₙ Hₙ Eₙ).contDiffOn

/-- Local Lorentzian expansion of the dwell time `τ_D(E)` near a positive resonance `Eₙ > 0`:
`τ_D(E) - Hₙ / (1 + ((E - Eₙ) / (Δₙ / 2))²) = O(E - Eₙ)` as `E → Eₙ`. -/
theorem swDwellTime_lorentz_isBigO {V₀ a : ℝ} {n : ℕ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hE : 0 < swResonanceEnergy V₀ a n) :
    let Eₙ := swResonanceEnergy V₀ a n
    let Hₙ := swResonanceHeight V₀ a Eₙ
    let Δₙ := swDwellWidth V₀ a Eₙ
    (fun E ↦ swDwellTime V₀ a E - Hₙ / (1 + ((E - Eₙ) / (Δₙ / 2)) ^ 2)) =O[𝓝 Eₙ]
      (fun E ↦ E - Eₙ) := by
  intro Eₙ Hₙ Δₙ
  let f : ℝ → ℝ := fun E ↦ swDwellTime V₀ a E - Hₙ / (1 + ((E - Eₙ) / (Δₙ / 2)) ^ 2)
  have hf_diff : DifferentiableAt ℝ f Eₙ :=
    ((contDiffOn_swDwellTime_sub_lorentzian (Eₙ := Eₙ) (Hₙ := Hₙ) (Δₙ := Δₙ) hV₀).contDiffAt
      (isOpen_Ioi.mem_nhds hE)).differentiableAt (by simp)
  have hf_zero : f Eₙ = 0 := by
    dsimp only [f]
    rw [swDwellTime_at_resonance hV₀ ha hE]
    dsimp only [Hₙ, Eₙ]
    simp
  have hO := hf_diff.hasDerivAt.isBigO_sub
  simpa only [hf_zero, sub_zero] using hO

/-- Exact dwell-to-clock width ratio `Δₙ / Γₙ = (2 Eₙ + V₀) / V₀` for `V₀, a, Eₙ > 0`. -/
theorem swDwellWidth_div_swResonanceWidth {V₀ a Eₙ : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hE : 0 < Eₙ) :
    swDwellWidth V₀ a Eₙ / swResonanceWidth V₀ a Eₙ = (2 * Eₙ + V₀) / V₀ := by
  have hs : 0 < Real.sqrt Eₙ := Real.sqrt_pos.mpr hE
  rw [swDwellWidth_def, swResonanceWidth_def]
  field_simp [hs.ne', ha.ne', hV₀.ne', (by positivity : Eₙ + V₀ ≠ 0),
    (by positivity : 2 * Eₙ + V₀ ≠ 0)]

/-- Near-threshold width convergence `Δₙ / Γₙ → 1` as `Eₙ → 0⁺`. -/
theorem tendsto_swDwellWidth_div_swResonanceWidth {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a) :
    Tendsto (fun Eₙ : ℝ ↦ swDwellWidth V₀ a Eₙ / swResonanceWidth V₀ a Eₙ)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hlim : Tendsto (fun Eₙ : ℝ ↦ (2 * Eₙ + V₀) / V₀) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont : Continuous (fun Eₙ : ℝ ↦ (2 * Eₙ + V₀) / V₀) := by continuity
    have h0 : (2 * (0 : ℝ) + V₀) / V₀ = 1 := by field_simp [hV₀.ne']; ring
    rw [← h0]
    exact (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Eₙ (hEₙ : 0 < Eₙ)
  exact (swDwellWidth_div_swResonanceWidth hV₀ ha hEₙ).symm

/-! ### 4. Quantitative Threshold Masking -/

private lemma tendsto_isEquivalent_const {l : Filter ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : Tendsto f l (𝓝 c)) (hc : c ≠ 0) : f ~[l] (fun _ ↦ c) := by
  rw [isEquivalent_iff_tendsto_one (Eventually.of_forall fun _ ↦ hc)]
  have ht := hf.div_const c
  rw [div_self hc] at ht
  exact ht.congr fun x ↦ (Pi.div_apply f (fun _ ↦ c) x).symm

private lemma isEquivalent_sqrt {l : Filter ℝ} {f g : ℝ → ℝ}
    (h : f ~[l] g) (hf : ∀ᶠ x in l, 0 ≤ f x) (hg : ∀ᶠ x in l, 0 < g x) :
    (fun x ↦ Real.sqrt (f x)) ~[l] (fun x ↦ Real.sqrt (g x)) := by
  rw [isEquivalent_iff_tendsto_one]
  · have hdiv := (isEquivalent_iff_tendsto_one (hg.mono fun _ hx ↦ hx.ne')).mp h
    have hsqrt : Tendsto (fun x ↦ Real.sqrt (f x / g x)) l (𝓝 (Real.sqrt 1)) :=
      (Real.continuous_sqrt.continuousAt).tendsto.comp
        (hdiv.congr fun x ↦ Pi.div_apply f g x)
    rw [Real.sqrt_one] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [hf, hg] with x hfx _
    rw [Pi.div_apply, Real.sqrt_div hfx]
  · filter_upwards [hg] with x hgx
    exact (Real.sqrt_pos.mpr hgx).ne'

private lemma isEquivalent_sin_nhdsGT_zero : Real.sin ~[𝓝[>] (0 : ℝ)] id := by
  have hid : ∀ᶠ x in 𝓝[>] (0 : ℝ), id x ≠ 0 :=
    Filter.Eventually.mono self_mem_nhdsWithin fun _ (hx : 0 < _) ↦ hx.ne'
  rw [isEquivalent_iff_tendsto_one hid]
  have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  rw [Real.cos_zero] at hd
  have hd' : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[>] 0) (𝓝 1) := by
    refine (hd.mono_left (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := ({0} : Set ℝ)ᶜ)
      fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)).congr' ?_
    filter_upwards with x
    rw [zero_add, Real.sin_zero, sub_zero, smul_eq_mul, mul_comm, div_eq_mul_inv]
  exact hd'.congr fun x ↦ (Pi.div_apply Real.sin id x).symm

private lemma abs_cot_nat_mul_pi_sub_isEquivalent (n : ℕ) :
    (fun ε : ℝ ↦ |Real.cot ((n : ℝ) * Real.pi - ε)|) ~[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ 1 / ε) := by
  have hcos_lim : Tendsto Real.cos (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [Real.cos_zero] using
      (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  have hcos : Real.cos ~[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    tendsto_isEquivalent_const hcos_lim one_ne_zero
  have hcot := hcos.div isEquivalent_sin_nhdsGT_zero
  refine (hcot.congr_left ?_).congr_right
    (Eventually.of_forall fun ε ↦ by rw [Pi.div_apply, id_eq])
  filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε
  have hsin_pos : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε.1 (hε.2.trans (half_lt_self Real.pi_pos))
  have hcos_pos : 0 < Real.cos ε :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hε.1], hε.2⟩
  rw [Pi.div_apply, Real.cot_eq_cos_div_sin, Real.cos_nat_mul_pi_sub,
    Real.sin_nat_mul_pi_sub, abs_div, abs_neg, abs_mul, abs_mul,
    show |((-1 : ℝ) ^ n)| = 1 by rw [abs_pow, abs_neg, abs_one, one_pow],
    one_mul, one_mul, abs_of_pos hcos_pos, abs_of_pos hsin_pos]

/-- Positivity and non-half-bound genericness of the near-threshold parameterization
`a(ε) = (n π - ε) / κ` for fixed `V₀ > 0`, `n ≥ 1`, and `0 < ε < π`. -/
theorem swResonanceEnergy_nearThreshold_pos {V₀ : ℝ} {n : ℕ} (hV₀ : 0 < V₀) (hn : 1 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε < Real.pi) :
    let a : ℝ := ((n : ℝ) * Real.pi - ε) / swKappa V₀
    0 < a ∧ 0 < swResonanceEnergy V₀ a n ∧ swKappa V₀ * a = (n : ℝ) * Real.pi - ε ∧
      Real.sin (swKappa V₀ * a) ≠ 0 := by
  intro a
  have hκ_pos : 0 < swKappa V₀ := swKappa_pos hV₀
  have hκ_sq : swKappa V₀ ^ 2 = V₀ := swKappa_sq hV₀.le
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hεn : ε < (n : ℝ) * Real.pi := hεπ.trans_le (le_mul_of_one_le_left Real.pi_pos.le hn_pos)
  have ha_pos : 0 < a := div_pos (sub_pos.mpr hεn) hκ_pos
  have hκa : swKappa V₀ * a = (n : ℝ) * Real.pi - ε := mul_div_cancel₀ _ hκ_pos.ne'
  have hE_eq : swResonanceEnergy V₀ a n =
      V₀ * (ε * (2 * (n : ℝ) * Real.pi - ε)) / ((n : ℝ) * Real.pi - ε) ^ 2 := by
    rw [swResonanceEnergy_def]
    dsimp only [a]
    rw [div_pow, hκ_sq]
    have hsub_ne : (n : ℝ) * Real.pi - ε ≠ 0 := (sub_pos.mpr hεn).ne'
    field_simp [hsub_ne]; ring
  have hE_pos : 0 < swResonanceEnergy V₀ a n := by
    rw [hE_eq]
    have h2n : 0 < 2 * (n : ℝ) * Real.pi - ε := by linarith
    positivity
  have hsin_ne : Real.sin (swKappa V₀ * a) ≠ 0 := by
    rw [hκa, Real.sin_nat_mul_pi_sub, neg_ne_zero]
    exact mul_ne_zero (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))
      (Real.sin_pos_of_pos_of_lt_pi hε0 hεπ).ne'
  exact ⟨ha_pos, hE_pos, hκa, hsin_ne⟩

/-- Near-threshold resonance energy scaling `Eₙ(ε) ~ 2 V₀ ε / (n π) ~ 2 κ ε / a(ε)` as `ε → 0⁺`
for fixed `V₀ > 0`, `n ≥ 1`, and `a(ε) = (n π - ε) / κ`. -/
theorem swResonanceEnergy_nearThreshold_isEquivalent {V₀ : ℝ} {n : ℕ} (hV₀ : 0 < V₀)
    (hn : 1 ≤ n) :
    let a : ℝ → ℝ := fun ε ↦ ((n : ℝ) * Real.pi - ε) / swKappa V₀
    let Eₙ : ℝ → ℝ := fun ε ↦ swResonanceEnergy V₀ (a ε) n
    Eₙ ~[𝓝[>] (0 : ℝ)] (fun ε ↦ 2 * V₀ * ε / ((n : ℝ) * Real.pi)) ∧
      Eₙ ~[𝓝[>] (0 : ℝ)] (fun ε ↦ 2 * swKappa V₀ * ε / a ε) := by
  intro a Eₙ
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnπ_pos : 0 < (n : ℝ) * Real.pi := mul_pos (by linarith) Real.pi_pos
  have hκ_pos : 0 < swKappa V₀ := swKappa_pos hV₀
  have hκ_sq : swKappa V₀ ^ 2 = V₀ := swKappa_sq hV₀.le
  have hc_lim : Tendsto (fun ε : ℝ ↦ (2 * (n : ℝ) * Real.pi - ε) / ((n : ℝ) * Real.pi - ε) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 / ((n : ℝ) * Real.pi))) := by
    have hcont : ContinuousAt
        (fun ε : ℝ ↦ (2 * (n : ℝ) * Real.pi - ε) / ((n : ℝ) * Real.pi - ε) ^ 2) 0 :=
      (continuousAt_const.sub continuousAt_id).div
        ((continuousAt_const.sub continuousAt_id).pow 2) (by simp [hnπ_pos.ne'])
    have h0 : (2 * (n : ℝ) * Real.pi - 0) / ((n : ℝ) * Real.pi - 0) ^ 2 =
        2 / ((n : ℝ) * Real.pi) := by
      field_simp [hnπ_pos.ne']; ring
    rw [← h0]
    exact hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hc_equiv := tendsto_isEquivalent_const hc_lim (by positivity : 2 / ((n : ℝ) * Real.pi) ≠ 0)
  have hE1 : Eₙ ~[𝓝[>] (0 : ℝ)] (fun ε ↦ 2 * V₀ * ε / ((n : ℝ) * Real.pi)) := by
    have hmul :=
      (IsEquivalent.refl (u := fun ε : ℝ ↦ V₀ * ε) (l := 𝓝[>] (0 : ℝ))).mul hc_equiv
    refine (hmul.congr_left ?_).congr_right (Eventually.of_forall fun ε ↦ ?_)
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
      have hεn : ε < (n : ℝ) * Real.pi :=
        hε.2.trans_le (le_mul_of_one_le_left Real.pi_pos.le hn_pos)
      dsimp only [Eₙ, a]
      rw [Pi.mul_apply, swResonanceEnergy_def, div_pow, hκ_sq]
      field_simp [(sub_pos.mpr hεn).ne']; ring
    · rw [Pi.mul_apply]; ring
  have hka : (fun ε : ℝ ↦ 2 * swKappa V₀ * ε / a ε) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ 2 * V₀ * ε / ((n : ℝ) * Real.pi)) := by
    have hinv_lim : Tendsto (fun ε : ℝ ↦ 1 / ((n : ℝ) * Real.pi - ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / ((n : ℝ) * Real.pi))) := by
      have h0 : 1 / ((n : ℝ) * Real.pi - (0 : ℝ)) = 1 / ((n : ℝ) * Real.pi) := by simp
      rw [← h0]
      exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (by simp [hnπ_pos.ne'])).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hinv : (fun ε : ℝ ↦ 1 / ((n : ℝ) * Real.pi - ε)) ~[𝓝[>] (0 : ℝ)]
        (fun _ ↦ 1 / ((n : ℝ) * Real.pi)) :=
      tendsto_isEquivalent_const hinv_lim (by positivity)
    have hmul :=
      (IsEquivalent.refl (u := fun ε : ℝ ↦ 2 * V₀ * ε) (l := 𝓝[>] (0 : ℝ))).mul hinv
    refine (hmul.congr_left (Eventually.of_forall fun ε ↦ ?_)).congr_right
      (Eventually.of_forall fun ε ↦ ?_)
    · dsimp only [a]; rw [Pi.mul_apply]; field_simp [hκ_pos.ne']; rw [hκ_sq]; ring
    · rw [Pi.mul_apply]; ring
  exact ⟨hE1, hE1.trans hka.symm⟩

/-- Near-threshold peak height scaling
`Hₙ(ε) ~ (n π)^{3/2} / (4 V₀ √2 √ε)` (and `=Θ(ε^{-1/2})`) as `ε → 0⁺`. -/
theorem swResonanceHeight_nearThreshold_isEquivalent {V₀ : ℝ} {n : ℕ} (hV₀ : 0 < V₀)
    (hn : 1 ≤ n) :
    let a : ℝ → ℝ := fun ε ↦ ((n : ℝ) * Real.pi - ε) / swKappa V₀
    let Eₙ : ℝ → ℝ := fun ε ↦ swResonanceEnergy V₀ (a ε) n
    (fun ε ↦ swResonanceHeight V₀ (a ε) (Eₙ ε)) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ((n : ℝ) * Real.pi) ^ (3 / 2 : ℝ) / (4 * V₀ * Real.sqrt 2 * Real.sqrt ε)) ∧
      (fun ε ↦ swResonanceHeight V₀ (a ε) (Eₙ ε)) =Θ[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε ^ (-(1 / 2 : ℝ))) := by
  intro a Eₙ
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnπ_pos : 0 < (n : ℝ) * Real.pi := mul_pos (by linarith) Real.pi_pos
  have hκ_pos : 0 < swKappa V₀ := swKappa_pos hV₀
  have hκ_sq : swKappa V₀ ^ 2 = V₀ := swKappa_sq hV₀.le
  have hE_eq := (swResonanceEnergy_nearThreshold_isEquivalent hV₀ hn).1
  have hE_lim : Tendsto Eₙ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ 2 * V₀ * ε / ((n : ℝ) * Real.pi))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun ε : ℝ ↦ 2 * V₀ * ε / ((n : ℝ) * Real.pi)) := by continuity
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    exact hE_eq.symm.tendsto_nhds h0
  have ha_lim : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℝ) * Real.pi / swKappa V₀)) := by
    have h0 : ((n : ℝ) * Real.pi - (0 : ℝ)) / swKappa V₀ =
        (n : ℝ) * Real.pi / swKappa V₀ := by simp
    rw [← h0]
    exact ((continuousAt_const.sub continuousAt_id).div_const
      (swKappa V₀)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have ha_eq : a ~[𝓝[>] (0 : ℝ)] (fun _ ↦ (n : ℝ) * Real.pi / swKappa V₀) :=
    tendsto_isEquivalent_const ha_lim (by positivity)
  have h2EV : (fun ε ↦ 2 * Eₙ ε + V₀) ~[𝓝[>] (0 : ℝ)] (fun _ ↦ V₀) :=
    tendsto_isEquivalent_const
      (by simpa using (hE_lim.const_mul 2).add_const V₀) hV₀.ne'
  have hEV : (fun ε ↦ Eₙ ε + V₀) ~[𝓝[>] (0 : ℝ)] (fun _ ↦ V₀) :=
    tendsto_isEquivalent_const (by simpa using hE_lim.add_const V₀) hV₀.ne'
  have hsqrtE : (fun ε ↦ Real.sqrt (Eₙ ε)) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ Real.sqrt (2 * V₀ * ε / ((n : ℝ) * Real.pi))) :=
    isEquivalent_sqrt hE_eq
      (by
        filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
        exact (swResonanceEnergy_nearThreshold_pos hV₀ hn hε.1 hε.2).2.1.le)
      (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by positivity)
  have hH := ((ha_eq.mul h2EV).div
    (((IsEquivalent.refl (u := fun _ : ℝ ↦ (4 : ℝ))
      (l := 𝓝[>] (0 : ℝ))).mul hsqrtE).mul hEV))
  have hH_target : (fun ε ↦ swResonanceHeight V₀ (a ε) (Eₙ ε)) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ((n : ℝ) * Real.pi) ^ (3 / 2 : ℝ) /
        (4 * V₀ * Real.sqrt 2 * Real.sqrt ε)) := by
    refine (hH.congr_left (Eventually.of_forall fun ε ↦ ?_)).congr_right ?_
    · rw [Pi.div_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, swResonanceHeight_def]
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hsplit : Real.sqrt (2 * V₀ * ε / ((n : ℝ) * Real.pi)) =
          Real.sqrt 2 * swKappa V₀ * Real.sqrt ε / Real.sqrt ((n : ℝ) * Real.pi) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), swKappa_apply]
      have h32 : ((n : ℝ) * Real.pi) ^ (3 / 2 : ℝ) =
          ((n : ℝ) * Real.pi) * Real.sqrt ((n : ℝ) * Real.pi) := by
        rw [Real.sqrt_eq_rpow,
          ← Real.rpow_one_add' hnπ_pos.le (by norm_num : (1 + 1 / 2 : ℝ) ≠ 0)]
        norm_num
      rw [Pi.div_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, hsplit, h32]
      field_simp [hκ_pos.ne', hnπ_pos.ne', (Real.sqrt_pos.mpr hnπ_pos).ne',
        (Real.sqrt_pos.mpr hε).ne', Real.sqrt_ne_zero'.mpr zero_lt_two]
      ring_nf; rw [hκ_sq]
  refine ⟨hH_target, ?_⟩
  have hθ : (fun ε : ℝ ↦ ((n : ℝ) * Real.pi) ^ (3 / 2 : ℝ) /
      (4 * V₀ * Real.sqrt 2 * Real.sqrt ε)) =Θ[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (-(1 / 2 : ℝ))) := by
    let c : ℝ := ((n : ℝ) * Real.pi) ^ (3 / 2 : ℝ) / (4 * V₀ * Real.sqrt 2)
    have hc : c ≠ 0 := by positivity
    have heq : (fun ε : ℝ ↦ ((n : ℝ) * Real.pi) ^ (3 / 2 : ℝ) /
        (4 * V₀ * Real.sqrt 2 * Real.sqrt ε)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε ↦ c * ε ^ (-(1 / 2 : ℝ))) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow]
      dsimp only [c]; ring
    have hθ0 := (isTheta_const_mul_left hc (f := fun ε : ℝ ↦ ε ^ (-(1 / 2 : ℝ)))
      (l := 𝓝[>] 0)).mpr (isTheta_refl _ _)
    exact ⟨hθ0.1.congr' heq.symm EventuallyEq.rfl, hθ0.2.congr' EventuallyEq.rfl heq.symm⟩
  exact hH_target.isTheta.trans hθ

/-- Near-threshold background scaling
`|C_thr(ε) / √Eₙ(ε)| ~ (n π)^{1/2} / (V₀ √2 ε^{3/2})` (and `=Θ(ε^{-3/2})`) as `ε → 0⁺`. -/
theorem swThresholdBackground_nearThreshold_isEquivalent {V₀ : ℝ} {n : ℕ} (hV₀ : 0 < V₀)
    (hn : 1 ≤ n) :
    let a : ℝ → ℝ := fun ε ↦ ((n : ℝ) * Real.pi - ε) / swKappa V₀
    let Eₙ : ℝ → ℝ := fun ε ↦ swResonanceEnergy V₀ (a ε) n
    (fun ε ↦ |swThresholdCoeff V₀ (a ε) / Real.sqrt (Eₙ ε)|) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ((n : ℝ) * Real.pi) ^ (1 / 2 : ℝ) / (V₀ * Real.sqrt 2 * ε ^ (3 / 2 : ℝ))) ∧
      (fun ε ↦ |swThresholdCoeff V₀ (a ε) / Real.sqrt (Eₙ ε)|) =Θ[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε ^ (-(3 / 2 : ℝ))) := by
  intro a Eₙ
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnπ_pos : 0 < (n : ℝ) * Real.pi := mul_pos (by linarith) Real.pi_pos
  have hκ_pos : 0 < swKappa V₀ := swKappa_pos hV₀
  have hκ_sq : swKappa V₀ ^ 2 = V₀ := swKappa_sq hV₀.le
  have hE_eq := (swResonanceEnergy_nearThreshold_isEquivalent hV₀ hn).1
  have hsqrtE : (fun ε ↦ Real.sqrt (Eₙ ε)) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ Real.sqrt (2 * V₀ * ε / ((n : ℝ) * Real.pi))) :=
    isEquivalent_sqrt hE_eq
      (by
        filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
        exact (swResonanceEnergy_nearThreshold_pos hV₀ hn hε.1 hε.2).2.1.le)
      (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by positivity)
  have hC_eq : (fun ε ↦ |swThresholdCoeff V₀ (a ε)|) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ 1 / (swKappa V₀ * ε)) := by
    have hq := (abs_cot_nat_mul_pi_sub_isEquivalent n).div
      (IsEquivalent.refl (u := fun _ ↦ swKappa V₀) (l := 𝓝[>] (0 : ℝ)))
    refine (hq.congr_left ?_).congr_right (Eventually.of_forall fun ε ↦ ?_)
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
      have hκa := (swResonanceEnergy_nearThreshold_pos hV₀ hn hε.1 hε.2).2.2.1
      dsimp only [a] at hκa ⊢
      rw [Pi.div_apply, swThresholdCoeff_def, hκa, abs_div, abs_neg, abs_of_pos hκ_pos]
    · rw [Pi.div_apply]; ring
  have hbg := hC_eq.div hsqrtE
  have hbg_target : (fun ε ↦ |swThresholdCoeff V₀ (a ε) / Real.sqrt (Eₙ ε)|) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ((n : ℝ) * Real.pi) ^ (1 / 2 : ℝ) / (V₀ * Real.sqrt 2 * ε ^ (3 / 2 : ℝ))) := by
    refine (hbg.congr_left ?_).congr_right ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      rw [Pi.div_apply, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hsplit : Real.sqrt (2 * V₀ * ε / ((n : ℝ) * Real.pi)) =
          Real.sqrt 2 * swKappa V₀ * Real.sqrt ε / Real.sqrt ((n : ℝ) * Real.pi) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), swKappa_apply]
      have h32 : ε ^ (3 / 2 : ℝ) = ε * Real.sqrt ε := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hε.le (by norm_num : (1 + 1 / 2 : ℝ) ≠ 0)]
        norm_num
      rw [Pi.div_apply, hsplit, h32, ← Real.sqrt_eq_rpow]
      field_simp [hκ_pos.ne', hε.ne', (Real.sqrt_pos.mpr hε).ne',
        Real.sqrt_ne_zero'.mpr zero_lt_two]
      ring_nf; rw [hκ_sq]
  refine ⟨hbg_target, ?_⟩
  have hθ : (fun ε : ℝ ↦ ((n : ℝ) * Real.pi) ^ (1 / 2 : ℝ) /
      (V₀ * Real.sqrt 2 * ε ^ (3 / 2 : ℝ))) =Θ[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (-(3 / 2 : ℝ))) := by
    let c : ℝ := ((n : ℝ) * Real.pi) ^ (1 / 2 : ℝ) / (V₀ * Real.sqrt 2)
    have hc : c ≠ 0 := by positivity
    have heq : (fun ε : ℝ ↦ ((n : ℝ) * Real.pi) ^ (1 / 2 : ℝ) /
        (V₀ * Real.sqrt 2 * ε ^ (3 / 2 : ℝ))) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε ↦ c * ε ^ (-(3 / 2 : ℝ))) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [Real.rpow_neg hε.le]; dsimp only [c]; ring
    have hθ0 := (isTheta_const_mul_left hc (f := fun ε : ℝ ↦ ε ^ (-(3 / 2 : ℝ)))
      (l := 𝓝[>] 0)).mpr (isTheta_refl _ _)
    exact ⟨hθ0.1.congr' heq.symm EventuallyEq.rfl, hθ0.2.congr' EventuallyEq.rfl heq.symm⟩
  exact hbg_target.isTheta.trans hθ

/-- Quantitative threshold masking ratio `Hₙ(ε) / |C_thr(ε) / √Eₙ(ε)| ~ (n π / 4) ε` (hence
`=Θ(ε)` and `=O(ε)`) as `ε → 0⁺`, for both peak height `τ_{sub,n}^{max}` and dwell peak
`τ_{D,n}^{max}`. -/
theorem swMaskingRatio_nearThreshold_isEquivalent {V₀ : ℝ} {n : ℕ} (hV₀ : 0 < V₀) (hn : 1 ≤ n) :
    let a : ℝ → ℝ := fun ε ↦ ((n : ℝ) * Real.pi - ε) / swKappa V₀
    let Eₙ : ℝ → ℝ := fun ε ↦ swResonanceEnergy V₀ (a ε) n
    (fun ε ↦ swResonanceHeight V₀ (a ε) (Eₙ ε) /
        |swThresholdCoeff V₀ (a ε) / Real.sqrt (Eₙ ε)|) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ((n : ℝ) * Real.pi / 4) * ε) ∧
      (fun ε ↦ swResonanceHeight V₀ (a ε) (Eₙ ε) /
        |swThresholdCoeff V₀ (a ε) / Real.sqrt (Eₙ ε)|) =Θ[𝓝[>] (0 : ℝ)] id ∧
      (∀ ε ∈ Ioo (0 : ℝ) Real.pi,
        swDwellTime V₀ (a ε) (Eₙ ε) = swResonanceHeight V₀ (a ε) (Eₙ ε) ∧
          swPeresClock V₀ (a ε) (Eₙ ε) = swResonanceHeight V₀ (a ε) (Eₙ ε)) := by
  intro a Eₙ
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnπ_pos : 0 < (n : ℝ) * Real.pi := mul_pos (by linarith) Real.pi_pos
  have hH := (swResonanceHeight_nearThreshold_isEquivalent hV₀ hn).1
  have hB := (swThresholdBackground_nearThreshold_isEquivalent hV₀ hn).1
  have hrat : (fun ε ↦ swResonanceHeight V₀ (a ε) (Eₙ ε) /
      |swThresholdCoeff V₀ (a ε) / Real.sqrt (Eₙ ε)|) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ((n : ℝ) * Real.pi / 4) * ε) := by
    refine ((hH.div hB).congr_left
      (Eventually.of_forall fun ε ↦ Pi.div_apply _ _ ε)).congr_right ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h32 : ((n : ℝ) * Real.pi) ^ (3 / 2 : ℝ) =
        ((n : ℝ) * Real.pi) * ((n : ℝ) * Real.pi) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hnπ_pos.le (by norm_num : (1 + 1 / 2 : ℝ) ≠ 0)]
      norm_num
    have hε32 : ε ^ (3 / 2 : ℝ) = ε * Real.sqrt ε := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hε.le (by norm_num : (1 + 1 / 2 : ℝ) ≠ 0)]
      norm_num
    rw [Pi.div_apply, h32, hε32]
    field_simp [(Real.rpow_pos_of_pos hnπ_pos _).ne', (Real.sqrt_pos.mpr hε).ne',
      hV₀.ne', Real.sqrt_ne_zero'.mpr zero_lt_two]
  have hθ : (fun ε ↦ swResonanceHeight V₀ (a ε) (Eₙ ε) /
      |swThresholdCoeff V₀ (a ε) / Real.sqrt (Eₙ ε)|) =Θ[𝓝[>] (0 : ℝ)] id :=
    hrat.isTheta.trans
      ((isTheta_const_mul_left (by positivity : (n : ℝ) * Real.pi / 4 ≠ 0)
        (f := id) (l := 𝓝[>] 0)).mpr (isTheta_refl _ _))
  refine ⟨hrat, hθ, fun ε hε ↦ ?_⟩
  obtain ⟨ha_pos, hE_pos, _, _⟩ := swResonanceEnergy_nearThreshold_pos hV₀ hn hε.1 hε.2
  exact ⟨swDwellTime_at_resonance hV₀ ha_pos hE_pos,
    swPeresClock_at_resonance hV₀ ha_pos hE_pos⟩

/-- Fixed-width (`a > 0`) positivity and genericness under `κ(ε) = (n π - ε) / a`,
`V₀(ε) = κ(ε)²`, for `n ≥ 1` and `0 < ε < π`. -/
theorem swResonanceEnergy_nearThreshold_fixedWidth_pos {a : ℝ} {n : ℕ} (ha : 0 < a) (hn : 1 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε < Real.pi) :
    let κ : ℝ := ((n : ℝ) * Real.pi - ε) / a
    let V₀ : ℝ := κ ^ 2
    0 < κ ∧ 0 < V₀ ∧ 0 < swResonanceEnergy V₀ a n ∧ swKappa V₀ * a = (n : ℝ) * Real.pi - ε ∧
      Real.sin (swKappa V₀ * a) ≠ 0 := by
  intro κ V₀
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hεn : ε < (n : ℝ) * Real.pi := hεπ.trans_le (le_mul_of_one_le_left Real.pi_pos.le hn_pos)
  have hκ_pos : 0 < κ := div_pos (sub_pos.mpr hεn) ha
  have hV₀_pos : 0 < V₀ := sq_pos_of_pos hκ_pos
  have hκ_eq : swKappa V₀ = κ := by rw [swKappa_apply, Real.sqrt_sq hκ_pos.le]
  have hκa : swKappa V₀ * a = (n : ℝ) * Real.pi - ε := by
    rw [hκ_eq]; exact div_mul_cancel₀ _ ha.ne'
  have hE_eq : swResonanceEnergy V₀ a n = ε * (2 * (n : ℝ) * Real.pi - ε) / a ^ 2 := by
    rw [swResonanceEnergy_def]; dsimp only [V₀, κ]; ring
  have hE_pos : 0 < swResonanceEnergy V₀ a n := by
    rw [hE_eq]
    have h2n : 0 < 2 * (n : ℝ) * Real.pi - ε := by linarith
    positivity
  have hsin_ne : Real.sin (swKappa V₀ * a) ≠ 0 := by
    rw [hκa, Real.sin_nat_mul_pi_sub, neg_ne_zero]
    exact mul_ne_zero (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))
      (Real.sin_pos_of_pos_of_lt_pi hε0 hεπ).ne'
  exact ⟨hκ_pos, hV₀_pos, hE_pos, hκa, hsin_ne⟩

/-- Dual fixed-width (`a > 0`) near-threshold resonance energy scaling
`Eₙ(ε) ~ 2 n π ε / a² ~ 2 κ(ε) ε / a` as `ε → 0⁺`. -/
theorem swResonanceEnergy_nearThreshold_fixedWidth_isEquivalent {a : ℝ} {n : ℕ} (ha : 0 < a)
    (hn : 1 ≤ n) :
    let κ : ℝ → ℝ := fun ε ↦ ((n : ℝ) * Real.pi - ε) / a
    let V₀ : ℝ → ℝ := fun ε ↦ κ ε ^ 2
    let Eₙ : ℝ → ℝ := fun ε ↦ swResonanceEnergy (V₀ ε) a n
    Eₙ ~[𝓝[>] (0 : ℝ)] (fun ε ↦ 2 * (n : ℝ) * Real.pi / a ^ 2 * ε) ∧
      Eₙ ~[𝓝[>] (0 : ℝ)] (fun ε ↦ 2 * κ ε * ε / a) := by
  intro κ V₀ Eₙ
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnπ_pos : 0 < (n : ℝ) * Real.pi := mul_pos (by linarith) Real.pi_pos
  have h1_lim : Tendsto (fun ε : ℝ ↦ (2 * (n : ℝ) * Real.pi - ε) / a ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (n : ℝ) * Real.pi / a ^ 2)) := by
    have h0 : (2 * (n : ℝ) * Real.pi - (0 : ℝ)) / a ^ 2 =
        2 * (n : ℝ) * Real.pi / a ^ 2 := by simp
    rw [← h0]
    exact ((continuousAt_const.sub continuousAt_id).div_const
      (a ^ 2)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h1 : (fun ε : ℝ ↦ (2 * (n : ℝ) * Real.pi - ε) / a ^ 2) ~[𝓝[>] (0 : ℝ)]
      (fun _ ↦ 2 * (n : ℝ) * Real.pi / a ^ 2) :=
    tendsto_isEquivalent_const h1_lim (by positivity)
  have hE1 : Eₙ ~[𝓝[>] (0 : ℝ)] (fun ε ↦ 2 * (n : ℝ) * Real.pi / a ^ 2 * ε) := by
    refine ((h1.mul (IsEquivalent.refl (u := id) (l := 𝓝[>] (0 : ℝ)))).congr_left
      (Eventually.of_forall fun ε ↦ ?_)).congr_right
      (Eventually.of_forall fun ε ↦ by rw [Pi.mul_apply, id_eq])
    dsimp only [Eₙ, V₀, κ]
    rw [Pi.mul_apply, id_eq, swResonanceEnergy_def]; ring
  have h2_lim : Tendsto (fun ε : ℝ ↦ 2 * κ ε / a)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (n : ℝ) * Real.pi / a ^ 2)) := by
    have h0 : 2 * (((n : ℝ) * Real.pi - (0 : ℝ)) / a) / a =
        2 * (n : ℝ) * Real.pi / a ^ 2 := by simp; ring
    rw [← h0]
    exact ((((continuousAt_const.sub continuousAt_id).div_const a).const_mul
      2).div_const a).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h2 : (fun ε : ℝ ↦ 2 * κ ε / a) ~[𝓝[>] (0 : ℝ)]
      (fun _ ↦ 2 * (n : ℝ) * Real.pi / a ^ 2) :=
    tendsto_isEquivalent_const h2_lim (by positivity)
  have hka : (fun ε ↦ 2 * κ ε * ε / a) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ 2 * (n : ℝ) * Real.pi / a ^ 2 * ε) :=
    ((h2.mul (IsEquivalent.refl (u := id) (l := 𝓝[>] (0 : ℝ)))).congr_left
      (Eventually.of_forall fun ε ↦ by rw [Pi.mul_apply, id_eq]; ring)).congr_right
      (Eventually.of_forall fun ε ↦ by rw [Pi.mul_apply, id_eq])
  exact ⟨hE1, hE1.trans hka.symm⟩

/-- Dual fixed-width (`a > 0`) near-threshold peak height scaling
`Hₙ(ε) ~ a² / (4 √(2 n π) √ε)` as `ε → 0⁺`. -/
theorem swResonanceHeight_nearThreshold_fixedWidth_isEquivalent {a : ℝ} {n : ℕ} (ha : 0 < a)
    (hn : 1 ≤ n) :
    let κ : ℝ → ℝ := fun ε ↦ ((n : ℝ) * Real.pi - ε) / a
    let V₀ : ℝ → ℝ := fun ε ↦ κ ε ^ 2
    let Eₙ : ℝ → ℝ := fun ε ↦ swResonanceEnergy (V₀ ε) a n
    (fun ε ↦ swResonanceHeight (V₀ ε) a (Eₙ ε)) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ a ^ 2 / (4 * Real.sqrt (2 * (n : ℝ) * Real.pi) * Real.sqrt ε)) := by
  intro κ V₀ Eₙ
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnπ_pos : 0 < (n : ℝ) * Real.pi := mul_pos (by linarith) Real.pi_pos
  have hE_eq := (swResonanceEnergy_nearThreshold_fixedWidth_isEquivalent ha hn).1
  have hE_lim : Tendsto Eₙ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ 2 * (n : ℝ) * Real.pi / a ^ 2 * ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun ε : ℝ ↦ 2 * (n : ℝ) * Real.pi / a ^ 2 * ε) := by continuity
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    exact hE_eq.symm.tendsto_nhds h0
  have hV_lim : Tendsto V₀ (𝓝[>] (0 : ℝ)) (𝓝 (((n : ℝ) * Real.pi / a) ^ 2)) := by
    have hcont : Continuous V₀ := by dsimp [V₀, κ]; continuity
    simpa [V₀, κ] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have h2EV : (fun ε ↦ 2 * Eₙ ε + V₀ ε) ~[𝓝[>] (0 : ℝ)]
      (fun _ ↦ ((n : ℝ) * Real.pi / a) ^ 2) :=
    tendsto_isEquivalent_const (by simpa using (hE_lim.const_mul 2).add hV_lim) (by positivity)
  have hEV : (fun ε ↦ Eₙ ε + V₀ ε) ~[𝓝[>] (0 : ℝ)]
      (fun _ ↦ ((n : ℝ) * Real.pi / a) ^ 2) :=
    tendsto_isEquivalent_const (by simpa using hE_lim.add hV_lim) (by positivity)
  have hsqrtE : (fun ε ↦ Real.sqrt (Eₙ ε)) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ Real.sqrt (2 * (n : ℝ) * Real.pi / a ^ 2 * ε)) :=
    isEquivalent_sqrt hE_eq
      (by
        filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
        exact (swResonanceEnergy_nearThreshold_fixedWidth_pos ha hn hε.1 hε.2).2.2.1.le)
      (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by positivity)
  have hH := (((IsEquivalent.refl (u := fun _ : ℝ ↦ a) (l := 𝓝[>] (0 : ℝ))).mul h2EV).div
    (((IsEquivalent.refl (u := fun _ : ℝ ↦ (4 : ℝ))
      (l := 𝓝[>] (0 : ℝ))).mul hsqrtE).mul hEV))
  refine (hH.congr_left (Eventually.of_forall fun ε ↦ ?_)).congr_right ?_
  · rw [Pi.div_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, swResonanceHeight_def]
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsplit : Real.sqrt (2 * (n : ℝ) * Real.pi / a ^ 2 * ε) =
        Real.sqrt (2 * (n : ℝ) * Real.pi) * Real.sqrt ε / a := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]; ring
    rw [Pi.div_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, hsplit]
    field_simp [ha.ne', hnπ_pos.ne', (Real.sqrt_pos.mpr (by positivity :
      0 < 2 * (n : ℝ) * Real.pi)).ne', (Real.sqrt_pos.mpr hε).ne']

/-- Dual fixed-width (`a > 0`) near-threshold background scaling
`|C_thr(ε) / √Eₙ(ε)| ~ a² / (√2 (n π)^{3/2} ε^{3/2})` as `ε → 0⁺`. -/
theorem swThresholdBackground_nearThreshold_fixedWidth_isEquivalent {a : ℝ} {n : ℕ} (ha : 0 < a)
    (hn : 1 ≤ n) :
    let κ : ℝ → ℝ := fun ε ↦ ((n : ℝ) * Real.pi - ε) / a
    let V₀ : ℝ → ℝ := fun ε ↦ κ ε ^ 2
    let Eₙ : ℝ → ℝ := fun ε ↦ swResonanceEnergy (V₀ ε) a n
    (fun ε ↦ |swThresholdCoeff (V₀ ε) a / Real.sqrt (Eₙ ε)|) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ a ^ 2 / (Real.sqrt 2 * ((n : ℝ) * Real.pi) ^ (3 / 2 : ℝ) * ε ^ (3 / 2 : ℝ))) := by
  intro κ V₀ Eₙ
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnπ_pos : 0 < (n : ℝ) * Real.pi := mul_pos (by linarith) Real.pi_pos
  have hE_eq := (swResonanceEnergy_nearThreshold_fixedWidth_isEquivalent ha hn).1
  have hsqrtE : (fun ε ↦ Real.sqrt (Eₙ ε)) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ Real.sqrt (2 * (n : ℝ) * Real.pi / a ^ 2 * ε)) :=
    isEquivalent_sqrt hE_eq
      (by
        filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
        exact (swResonanceEnergy_nearThreshold_fixedWidth_pos ha hn hε.1 hε.2).2.2.1.le)
      (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by positivity)
  have hκ_lim_tendsto : Tendsto κ (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℝ) * Real.pi / a)) := by
    have h0 : ((n : ℝ) * Real.pi - (0 : ℝ)) / a = (n : ℝ) * Real.pi / a := by simp
    rw [← h0]
    exact ((continuousAt_const.sub continuousAt_id).div_const a).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hκ_lim : κ ~[𝓝[>] (0 : ℝ)] (fun _ ↦ (n : ℝ) * Real.pi / a) :=
    tendsto_isEquivalent_const hκ_lim_tendsto (by positivity)
  have hC_eq : (fun ε ↦ |swThresholdCoeff (V₀ ε) a|) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ a / ((n : ℝ) * Real.pi * ε)) := by
    refine (((abs_cot_nat_mul_pi_sub_isEquivalent n).div hκ_lim).congr_left ?_).congr_right ?_
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
      obtain ⟨hκ_pos, _, _, hκa, _⟩ :=
        swResonanceEnergy_nearThreshold_fixedWidth_pos ha hn hε.1 hε.2
      have hκ_eq : swKappa (V₀ ε) = κ ε := by
        dsimp only [V₀]; rw [swKappa_apply, Real.sqrt_sq hκ_pos.le]
      rw [Pi.div_apply, swThresholdCoeff_def, hκa, hκ_eq, abs_div, abs_neg, abs_of_pos hκ_pos]
    · filter_upwards with ε
      simp only [Pi.div_apply, div_eq_mul_inv, mul_inv, inv_inv]; ring
  refine ((hC_eq.div hsqrtE).congr_left ?_).congr_right ?_
  · filter_upwards with ε
    rw [Pi.div_apply, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsplit : Real.sqrt (2 * (n : ℝ) * Real.pi / a ^ 2 * ε) =
        Real.sqrt 2 * Real.sqrt ((n : ℝ) * Real.pi) * Real.sqrt ε / a := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq ha.le,
        mul_assoc (2 : ℝ) (n : ℝ) Real.pi, Real.sqrt_mul zero_le_two]
      ring
    have h32n : ((n : ℝ) * Real.pi) ^ (3 / 2 : ℝ) =
        ((n : ℝ) * Real.pi) * Real.sqrt ((n : ℝ) * Real.pi) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hnπ_pos.le (by norm_num : (1 + 1 / 2 : ℝ) ≠ 0)]
      norm_num
    have h32e : ε ^ (3 / 2 : ℝ) = ε * Real.sqrt ε := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hε.le (by norm_num : (1 + 1 / 2 : ℝ) ≠ 0)]
      norm_num
    rw [Pi.div_apply, hsplit, h32n, h32e]
    field_simp [ha.ne', hnπ_pos.ne', hε.ne', (Real.sqrt_pos.mpr hnπ_pos).ne',
      (Real.sqrt_pos.mpr hε).ne', Real.sqrt_ne_zero'.mpr zero_lt_two]

/-- Dual fixed-width (`a > 0`) quantitative threshold masking ratio
`Hₙ(ε) / |C_thr(ε) / √Eₙ(ε)| ~ (n π / 4) ε` (hence `=Θ(ε)`) as `ε → 0⁺`. -/
theorem swMaskingRatio_nearThreshold_fixedWidth_isEquivalent {a : ℝ} {n : ℕ} (ha : 0 < a)
    (hn : 1 ≤ n) :
    let κ : ℝ → ℝ := fun ε ↦ ((n : ℝ) * Real.pi - ε) / a
    let V₀ : ℝ → ℝ := fun ε ↦ κ ε ^ 2
    let Eₙ : ℝ → ℝ := fun ε ↦ swResonanceEnergy (V₀ ε) a n
    (fun ε ↦ swResonanceHeight (V₀ ε) a (Eₙ ε) /
        |swThresholdCoeff (V₀ ε) a / Real.sqrt (Eₙ ε)|) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ((n : ℝ) * Real.pi / 4) * ε) ∧
      (fun ε ↦ swResonanceHeight (V₀ ε) a (Eₙ ε) /
        |swThresholdCoeff (V₀ ε) a / Real.sqrt (Eₙ ε)|) =Θ[𝓝[>] (0 : ℝ)] id := by
  intro κ V₀ Eₙ
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnπ_pos : 0 < (n : ℝ) * Real.pi := mul_pos (by linarith) Real.pi_pos
  have hH := swResonanceHeight_nearThreshold_fixedWidth_isEquivalent ha hn
  have hB := swThresholdBackground_nearThreshold_fixedWidth_isEquivalent ha hn
  have hrat : (fun ε ↦ swResonanceHeight (V₀ ε) a (Eₙ ε) /
      |swThresholdCoeff (V₀ ε) a / Real.sqrt (Eₙ ε)|) ~[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ((n : ℝ) * Real.pi / 4) * ε) := by
    refine ((hH.div hB).congr_left
      (Eventually.of_forall fun ε ↦ Pi.div_apply _ _ ε)).congr_right ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsplit : Real.sqrt (2 * (n : ℝ) * Real.pi) =
        Real.sqrt 2 * ((n : ℝ) * Real.pi) ^ (1 / 2 : ℝ) := by
      rw [mul_assoc, Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow ((n : ℝ) * Real.pi)]
    have h32n : ((n : ℝ) * Real.pi) ^ (3 / 2 : ℝ) =
        ((n : ℝ) * Real.pi) * ((n : ℝ) * Real.pi) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hnπ_pos.le (by norm_num : (1 + 1 / 2 : ℝ) ≠ 0)]
      norm_num
    have h32e : ε ^ (3 / 2 : ℝ) = ε * Real.sqrt ε := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hε.le (by norm_num : (1 + 1 / 2 : ℝ) ≠ 0)]
      norm_num
    rw [Pi.div_apply, hsplit, h32n, h32e]
    field_simp [ha.ne', (Real.rpow_pos_of_pos hnπ_pos _).ne', (Real.sqrt_pos.mpr hε).ne',
      Real.sqrt_ne_zero'.mpr zero_lt_two]
  have hθ : (fun ε ↦ swResonanceHeight (V₀ ε) a (Eₙ ε) /
      |swThresholdCoeff (V₀ ε) a / Real.sqrt (Eₙ ε)|) =Θ[𝓝[>] (0 : ℝ)] id :=
    hrat.isTheta.trans
      ((isTheta_const_mul_left (by positivity : (n : ℝ) * Real.pi / 4 ≠ 0)
        (f := id) (l := 𝓝[>] 0)).mpr (isTheta_refl _ _))
  exact ⟨hrat, hθ⟩

/-! ### 5. Non-Vacuity Witness -/

/-- Non-vacuity witness at `V₀ = 1`, `a = 3`, `n = 1`: generic non-half-bound square well
(`sin(κ a) = sin 3 ≠ 0`) admitting a positive transmission resonance `E₁ = π² / 9 - 1 > 0`. -/
theorem squareWell_resonance_witness :
    0 < (1 : ℝ) ∧ 0 < (3 : ℝ) ∧ Real.sin (swKappa 1 * 3) ≠ 0 ∧
      0 < swResonanceEnergy 1 3 1 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  refine ⟨one_pos, by norm_num, ?_, ?_⟩
  · rw [swKappa_apply, Real.sqrt_one, one_mul]
    exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num) hpi).ne'
  · rw [swResonanceEnergy_def]
    norm_num
    nlinarith [hpi]

end

end Papers.arxiv_2606_02718
