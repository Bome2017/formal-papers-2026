module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Emmanuel N. Saridakis, Tapan Saha, Subenoy Chakraborty, "Accelerating scaling solutions from
   dark matter particle creation", arXiv:2604.21770 (v2), https://arxiv.org/abs/2604.21770, DOI:
   https://doi.org/10.1016/j.physletb.2026.140483. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21770.Extended4DDefs
public import Papers.arxiv_2604_21770.StabilityTools

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Four-Dimensional Extended FLRW Chain-Rule Derivations and Early Epochs

Formalizes the 4D FLRW chain-rule derivations and the standard radiation-to-baryon cosmological
sequence from Section 3 of Halder et al. (`arXiv:2604.21770v2`), lines 538–540, 655, 715, 776,
857, and 928:

* **Exact FLRW chain-rule derivations**: `omega_sum4D_eq_one`, `decelerationParam4D_eq_of_flrw`,
  `hasDerivAt_xzybyr_of_flrw`, `vf4D_eq_smul_generalSystem4D`, and `qNorm4D_interactionE_F`.
* **Standard cosmological sequence**: pure radiation epoch `pt4D_rad` (`q = 1`), pure baryon
  epoch `pt4D_baryon` (`q = 1 / 2`), exact radiation-to-baryon heteroclinic transition
  `isGlobalForwardODESol_radToBaryon`, and instability of both early epochs across all six
  models (`not_isLyapunovStable_vf4D_rad_baryon`, `radiation_baryon_epochs_models_A_to_F`).

## Main declarations

* `omega_sum4D_eq_one`, `decelerationParam4D_eq_of_flrw`, `hasDerivAt_xzybyr_of_flrw`,
  `vf4D_eq_smul_generalSystem4D`, `qNorm4D_interactionE_F`
* `pt4D_rad`, `pt4D_baryon`, `pt4D_rad_mem_physicalDomain4D`, `pt4D_baryon_mem_physicalDomain4D`,
  `decelerationParam4D_pt4D_rad`, `decelerationParam4D_pt4D_baryon`
* `isGlobalForwardODESol_radToBaryon`, `not_isLyapunovStable_vf4D_rad_baryon`,
  `radiation_baryon_epochs_models_A_to_F`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 3 baryon+radiation remarks (lines 538–540, 655, 715, 776, 857, 928).

## Formalization notes

None in the 4D FLRW derivations and early-epoch instability results.
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

private lemma hubble_eq_of_z4D {H₀ H z : ℝ} (hz0 : z ≠ 0) (hz : z = H₀ / (H₀ + H)) :
    H = H₀ * (1 - z) / z := by
  have hz_sum : H₀ + H ≠ 0 := fun h ↦ by rw [h, div_zero] at hz; exact hz0 hz
  have : z * (H₀ + H) = H₀ := (eq_div_iff hz_sum).mp hz
  field_simp [hz0]; linarith

/-- Flat 4D Friedmann constraint `Ω_dm + Ω_f + Ω_b + Ω_r = 1`. -/
theorem omega_sum4D_eq_one {κ H ρdm ρf ρb ρr : ℝ} (hH : H ≠ 0)
    (hF1 : H ^ 2 = (κ ^ 2 / 3) * (ρdm + ρf + ρb + ρr)) :
    κ ^ 2 * ρdm / (3 * H ^ 2) + κ ^ 2 * ρf / (3 * H ^ 2) +
      κ ^ 2 * ρb / (3 * H ^ 2) + κ ^ 2 * ρr / (3 * H ^ 2) = 1 := by
  have hsq : H ^ 2 ≠ 0 := pow_ne_zero 2 hH
  have : κ ^ 2 * (ρdm + ρf + ρb + ρr) = 3 * H ^ 2 := by linarith
  calc κ ^ 2 * ρdm / (3 * H ^ 2) + κ ^ 2 * ρf / (3 * H ^ 2) +
        κ ^ 2 * ρb / (3 * H ^ 2) + κ ^ 2 * ρr / (3 * H ^ 2)
      = (κ ^ 2 * (ρdm + ρf + ρb + ρr)) / (3 * H ^ 2) := by ring
    _ = (3 * H ^ 2) / (3 * H ^ 2) := by rw [this]
    _ = 1 := div_self (by positivity)

/-- Exact derivation of `decelerationParam4D` from the 4D FLRW Friedmann equations with
pressureless baryons (`p_b = 0`) and radiation (`p_r = ρ_r / 3`). -/
theorem decelerationParam4D_eq_of_flrw {κ H₀ H Hdot ρdm ρf ρb ρr w α x z yb yr : ℝ}
    (hH₀ : H₀ ≠ 0) (hH : H ≠ 0) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hF1 : H ^ 2 = (κ ^ 2 / 3) * (ρdm + ρf + ρb + ρr))
    (hF2 : 2 * Hdot + 3 * H ^ 2 =
      -κ ^ 2 * (creationPressure (α * H₀) H ρdm + w * ρf + ρr / 3))
    (hx : x = κ ^ 2 * ρdm / (3 * H ^ 2))
    (hz : z = H₀ / (H₀ + H))
    (hyb : yb = κ ^ 2 * ρb / (3 * H ^ 2))
    (hyr : yr = κ ^ 2 * ρr / (3 * H ^ 2)) :
    -1 - Hdot / H ^ 2 = decelerationParam4D w α ((x, z), (yb, yr)) := by
  have hH_eq : H = H₀ * (1 - z) / z := hubble_eq_of_z4D hz0 hz
  have hdm : κ ^ 2 * ρdm = 3 * H ^ 2 * x := by rw [hx]; field_simp [hH]
  have hb : κ ^ 2 * ρb = 3 * H ^ 2 * yb := by rw [hyb]; field_simp [hH]
  have hr : κ ^ 2 * ρr = 3 * H ^ 2 * yr := by rw [hyr]; field_simp [hH]
  have hf : κ ^ 2 * ρf = 3 * H ^ 2 * (1 - x - yb - yr) := by linarith
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hpc : κ ^ 2 * creationPressure (α * H₀) H ρdm = -(α * z / (1 - z)) * H ^ 2 * x := by
    rw [creationPressure_apply]
    calc κ ^ 2 * (-(α * H₀ / (3 * H)) * ρdm)
        = -(α * H₀ / (3 * H)) * (κ ^ 2 * ρdm) := by ring
      _ = -(α * H₀ / (3 * H)) * (3 * H ^ 2 * x) := by rw [hdm]
      _ = -(α * z / (1 - z)) * H ^ 2 * x := by rw [hH_eq]; field_simp [hH₀, hz0, h1z]
  have hwf : κ ^ 2 * (w * ρf) = w * (3 * H ^ 2 * (1 - x - yb - yr)) := by rw [← hf]; ring
  have hwr : κ ^ 2 * (ρr / 3) = H ^ 2 * yr := by linarith
  have heq : 2 * Hdot + 3 * H ^ 2 =
      -(-(α * z / (1 - z)) * H ^ 2 * x + w * (3 * H ^ 2 * (1 - x - yb - yr)) +
        H ^ 2 * yr) := by
    rw [← hpc, ← hwf, ← hwr]; linarith
  have h2 : 2 * Hdot =
      -H ^ 2 * (3 + 3 * w * (1 - x - yb - yr) + yr - α * x * z / (1 - z)) := by
    field_simp [h1z] at heq ⊢; linarith
  have h3 : 2 * Hdot / H ^ 2 =
      -(3 + 3 * w * (1 - x - yb - yr) + yr - α * x * z / (1 - z)) := by
    rw [h2]; field_simp [hH]
  rw [decelerationParam4D_apply, omegaF4D_apply]
  field_simp [hH, h1z] at h3 ⊢; linarith

/-- Exact 4D FLRW chain-rule derivation of `generalSystem4D`: under the 4D Friedmann equations,
coupled DM/second-fluid equations, and independent conservation laws for baryons
(`ρb' + 3 H ρb = 0`) and radiation (`ρr' + 4 H ρr = 0`), the cosmic-time derivative of
`(x, z, y_b, y_r)` equals `H • generalSystem4D w α (κ² Q / (3 H³)) (x, z, y_b, y_r)`. -/
theorem hasDerivAt_xzybyr_of_flrw {H ρdm ρf ρb ρr Q : ℝ → ℝ}
    {t Hdot ρdmdot ρbdot ρrdot κ H₀ w α : ℝ}
    (hH₀ : H₀ ≠ 0) (hHt : H t ≠ 0) (hsum : H₀ + H t ≠ 0)
    (hH_deriv : HasDerivAt H Hdot t) (hdm_deriv : HasDerivAt ρdm ρdmdot t)
    (hb_deriv : HasDerivAt ρb ρbdot t) (hr_deriv : HasDerivAt ρr ρrdot t)
    (hF1 : (H t) ^ 2 = (κ ^ 2 / 3) * (ρdm t + ρf t + ρb t + ρr t))
    (hF2 : 2 * Hdot + 3 * (H t) ^ 2 =
      -κ ^ 2 * (creationPressure (α * H₀) (H t) (ρdm t) + w * ρf t + ρr t / 3))
    (hcont : ρdmdot + 3 * H t * (1 - α * H₀ / (3 * H t)) * ρdm t = -Q t)
    (hb_cons : ρbdot + 3 * H t * ρb t = 0)
    (hr_cons : ρrdot + 4 * H t * ρr t = 0) :
    HasDerivAt
      (fun s ↦ ((κ ^ 2 * ρdm s / (3 * (H s) ^ 2), H₀ / (H₀ + H s)),
        (κ ^ 2 * ρb s / (3 * (H s) ^ 2), κ ^ 2 * ρr s / (3 * (H s) ^ 2))))
      (H t • generalSystem4D w α (κ ^ 2 * Q t / (3 * (H t) ^ 3))
        ((κ ^ 2 * ρdm t / (3 * (H t) ^ 2), H₀ / (H₀ + H t)),
         (κ ^ 2 * ρb t / (3 * (H t) ^ 2), κ ^ 2 * ρr t / (3 * (H t) ^ 2)))) t := by
  let x₀ : ℝ := κ ^ 2 * ρdm t / (3 * (H t) ^ 2)
  let z₀ : ℝ := H₀ / (H₀ + H t)
  let yb₀ : ℝ := κ ^ 2 * ρb t / (3 * (H t) ^ 2)
  let yr₀ : ℝ := κ ^ 2 * ρr t / (3 * (H t) ^ 2)
  let qN : ℝ := κ ^ 2 * Q t / (3 * (H t) ^ 3)
  let q₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((x₀, z₀), (yb₀, yr₀))
  have hz0 : z₀ ≠ 0 := div_ne_zero hH₀ hsum
  have hz1 : z₀ ≠ 1 := fun h ↦ by
    have : H₀ = H₀ + H t := (div_eq_one_iff_eq hsum).mp h
    exact hHt (by linarith)
  have h1z : 1 - z₀ ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hq : -1 - Hdot / (H t) ^ 2 = decelerationParam4D w α q₀ :=
    decelerationParam4D_eq_of_flrw hH₀ hHt hz0 hz1 hF1 hF2 rfl rfl rfl rfl
  have hHdot : Hdot = -(1 + decelerationParam4D w α q₀) * (H t) ^ 2 := by
    have hH2 : (H t) ^ 2 ≠ 0 := pow_ne_zero 2 hHt
    field_simp [hH2] at hq; linarith
  have hH_eq : H t = H₀ * (1 - z₀) / z₀ := hubble_eq_of_z4D hz0 rfl
  have hα : α * H₀ = α * H t * z₀ / (1 - z₀) := by
    rw [hH_eq]; field_simp [hH₀, hz0, h1z]
  have hx_eq : κ ^ 2 * ρdm t = 3 * (H t) ^ 2 * x₀ := by dsimp [x₀]; field_simp [hHt]
  have hyb_eq : κ ^ 2 * ρb t = 3 * (H t) ^ 2 * yb₀ := by dsimp [yb₀]; field_simp [hHt]
  have hyr_eq : κ ^ 2 * ρr t = 3 * (H t) ^ 2 * yr₀ := by dsimp [yr₀]; field_simp [hHt]
  have hQ_eq : κ ^ 2 * Q t = 3 * (H t) ^ 3 * qN := by dsimp [qN]; field_simp [hHt]
  have hdm_dot : ρdmdot = -Q t - 3 * H t * ρdm t + α * H₀ * ρdm t := by
    have hmul : 3 * H t * (1 - α * H₀ / (3 * H t)) * ρdm t =
        3 * H t * ρdm t - α * H₀ * ρdm t := by field_simp [hHt]
    linarith
  have hx_deriv : HasDerivAt (fun s ↦ κ ^ 2 * ρdm s / (3 * (H s) ^ 2))
      (H t * (generalSystem4D w α qN q₀).1.1) t := by
    have hdiv := (hdm_deriv.const_mul (κ ^ 2)).div ((hH_deriv.pow 2).const_mul (3 : ℝ))
      (by positivity : 3 * (H t) ^ 2 ≠ 0)
    refine hdiv.congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, generalSystem4D_apply,
      decelerationParam4D_apply, omegaF4D_apply] at hHdot ⊢
    rw [hdm_dot, hHdot]
    calc (κ ^ 2 * (-Q t - 3 * H t * ρdm t + α * H₀ * ρdm t) * (3 * (H t) ^ 2) -
          κ ^ 2 * ρdm t * (3 * (2 * H t * (-(1 + (1 + 3 * w * (1 - x₀ - yb₀ - yr₀) + yr₀ -
            α * x₀ * z₀ / (1 - z₀)) / 2) * (H t) ^ 2)))) / (3 * (H t) ^ 2) ^ 2
        = ((3 * (H t) ^ 2) * (-(κ ^ 2 * Q t) - 3 * H t * (κ ^ 2 * ρdm t) +
            (α * H₀) * (κ ^ 2 * ρdm t)) -
            (κ ^ 2 * ρdm t) * (3 * (2 * H t * (-(1 + (1 + 3 * w * (1 - x₀ - yb₀ - yr₀) + yr₀ -
              α * x₀ * z₀ / (1 - z₀)) / 2) * (H t) ^ 2)))) / (3 * (H t) ^ 2) ^ 2 := by ring
      _ = H t * (-qN + x₀ * (3 * w * (1 - x₀ - yb₀ - yr₀) + yr₀ +
            α * (1 - x₀) * z₀ / (1 - z₀))) := by
          rw [hQ_eq, hx_eq, hα]; field_simp [hHt, h1z]; ring
  have hz_deriv : HasDerivAt (fun s ↦ H₀ / (H₀ + H s))
      (H t * (generalSystem4D w α qN q₀).1.2) t := by
    have hdiv := (hasDerivAt_const t H₀).div (hH_deriv.const_add H₀) hsum
    refine hdiv.congr_deriv ?_
    have hz_mul : H₀ * H t / (H₀ + H t) ^ 2 = z₀ * (1 - z₀) := by
      dsimp [z₀]; field_simp [hsum]; ring
    simp only [generalSystem4D_apply, decelerationParam4D_apply, omegaF4D_apply] at hHdot ⊢
    rw [hHdot]
    calc (0 * (H₀ + H t) - H₀ * (-(1 + (1 + 3 * w * (1 - x₀ - yb₀ - yr₀) + yr₀ -
            α * x₀ * z₀ / (1 - z₀)) / 2) * (H t) ^ 2)) / (H₀ + H t) ^ 2
        = H t * ((H₀ * H t / (H₀ + H t) ^ 2) *
            (1 + (1 + 3 * w * (1 - x₀ - yb₀ - yr₀) + yr₀ -
              α * x₀ * z₀ / (1 - z₀)) / 2)) := by ring
      _ = H t * (z₀ * (1 - z₀) *
            (1 + (1 + 3 * w * (1 - x₀ - yb₀ - yr₀) + yr₀ - α * x₀ * z₀ / (1 - z₀)) / 2)) := by
          rw [hz_mul]
      _ = H t * (3 / 2 * z₀ * ((1 + w * (1 - x₀ - yb₀ - yr₀) + yr₀ / 3) * (1 - z₀) -
            α * x₀ * z₀ / 3)) := by field_simp [h1z]; ring
  have hyb_deriv : HasDerivAt (fun s ↦ κ ^ 2 * ρb s / (3 * (H s) ^ 2))
      (H t * (generalSystem4D w α qN q₀).2.1) t := by
    have hdiv := (hb_deriv.const_mul (κ ^ 2)).div ((hH_deriv.pow 2).const_mul (3 : ℝ))
      (by positivity : 3 * (H t) ^ 2 ≠ 0)
    refine hdiv.congr_deriv ?_
    have hbd : ρbdot = -3 * H t * ρb t := by linarith
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, generalSystem4D_apply,
      decelerationParam4D_apply, omegaF4D_apply] at hHdot ⊢
    rw [hbd, hHdot]
    calc (κ ^ 2 * (-3 * H t * ρb t) * (3 * (H t) ^ 2) -
          κ ^ 2 * ρb t * (3 * (2 * H t * (-(1 + (1 + 3 * w * (1 - x₀ - yb₀ - yr₀) + yr₀ -
            α * x₀ * z₀ / (1 - z₀)) / 2) * (H t) ^ 2)))) / (3 * (H t) ^ 2) ^ 2
        = ((3 * (H t) ^ 2) * (-3 * H t * (κ ^ 2 * ρb t)) -
            (κ ^ 2 * ρb t) * (3 * (2 * H t * (-(1 + (1 + 3 * w * (1 - x₀ - yb₀ - yr₀) + yr₀ -
              α * x₀ * z₀ / (1 - z₀)) / 2) * (H t) ^ 2)))) / (3 * (H t) ^ 2) ^ 2 := by ring
      _ = H t * (yb₀ * (3 * w * (1 - x₀ - yb₀ - yr₀) + yr₀ - α * x₀ * z₀ / (1 - z₀))) := by
          rw [hyb_eq]; field_simp [hHt, h1z]; ring
  have hyr_deriv : HasDerivAt (fun s ↦ κ ^ 2 * ρr s / (3 * (H s) ^ 2))
      (H t * (generalSystem4D w α qN q₀).2.2) t := by
    have hdiv := (hr_deriv.const_mul (κ ^ 2)).div ((hH_deriv.pow 2).const_mul (3 : ℝ))
      (by positivity : 3 * (H t) ^ 2 ≠ 0)
    refine hdiv.congr_deriv ?_
    have hrd : ρrdot = -4 * H t * ρr t := by linarith
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, generalSystem4D_apply,
      decelerationParam4D_apply, omegaF4D_apply] at hHdot ⊢
    rw [hrd, hHdot]
    calc (κ ^ 2 * (-4 * H t * ρr t) * (3 * (H t) ^ 2) -
          κ ^ 2 * ρr t * (3 * (2 * H t * (-(1 + (1 + 3 * w * (1 - x₀ - yb₀ - yr₀) + yr₀ -
            α * x₀ * z₀ / (1 - z₀)) / 2) * (H t) ^ 2)))) / (3 * (H t) ^ 2) ^ 2
        = ((3 * (H t) ^ 2) * (-4 * H t * (κ ^ 2 * ρr t)) -
            (κ ^ 2 * ρr t) * (3 * (2 * H t * (-(1 + (1 + 3 * w * (1 - x₀ - yb₀ - yr₀) + yr₀ -
              α * x₀ * z₀ / (1 - z₀)) / 2) * (H t) ^ 2)))) / (3 * (H t) ^ 2) ^ 2 := by ring
      _ = H t * (yr₀ * (3 * w * (1 - x₀ - yb₀ - yr₀) + (yr₀ - 1) -
            α * x₀ * z₀ / (1 - z₀))) := by
          rw [hyr_eq]; field_simp [hHt, h1z]; ring
  exact ((hx_deriv.prodMk hz_deriv).prodMk (hyb_deriv.prodMk hyr_deriv)).congr_deriv (by
    change ((H t * (generalSystem4D w α qN q₀).1.1, H t * (generalSystem4D w α qN q₀).1.2),
        (H t * (generalSystem4D w α qN q₀).2.1, H t * (generalSystem4D w α qN q₀).2.2)) =
      H t • generalSystem4D w α qN q₀
    ext <;> simp [smul_eq_mul])

/-- Exact 4D regularization identity `vf4D = (1 - z) • generalSystem4D` off `z = 1`. -/
theorem vf4D_eq_smul_generalSystem4D {w α : ℝ} {qReg : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    {q : (ℝ × ℝ) × (ℝ × ℝ)} (hz : q.1.2 ≠ 1) :
    vf4D w α qReg q = (1 - q.1.2) • generalSystem4D w α (qReg q / (1 - q.1.2)) q := by
  have h1z : 1 - q.1.2 ≠ 0 := sub_ne_zero.mpr hz.symm
  ext <;> simp [vf4D_apply, generalSystem4D_apply, regZ4D_apply, smul_eq_mul] <;>
    field_simp [h1z]

/-- Normalized 4D interaction rates `κ² Q / (3 H³)` for Models E and F. -/
theorem qNorm4D_interactionE_F {κ H₀ H ρdm ρf δ ν x z yb yr : ℝ}
    (hH₀ : H₀ ≠ 0) (hH : H ≠ 0) (hκ : κ ≠ 0) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hx : x = κ ^ 2 * ρdm / (3 * H ^ 2))
    (hΩ : 1 - x - yb - yr = κ ^ 2 * ρf / (3 * H ^ 2))
    (hz : z = H₀ / (H₀ + H)) (hsum : x + (1 - x - yb - yr) ≠ 0) :
    κ ^ 2 * interactionE δ H ρdm ρf / (3 * H ^ 3) =
      δ * (x * (1 - x - yb - yr) / (x + (1 - x - yb - yr))) ∧
    κ ^ 2 * interactionF (ν * H₀) ρdm ρf / (3 * H ^ 3) =
      ν * (z / (1 - z)) * (x * (1 - x - yb - yr) / (x + (1 - x - yb - yr))) := by
  have hH_eq : H = H₀ * (1 - z) / z := hubble_eq_of_z4D hz0 hz
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  have h1 : κ ^ 2 * ρdm = 3 * H ^ 2 * x := by rw [hx]; field_simp [hH]
  have h2 : κ ^ 2 * ρf = 3 * H ^ 2 * (1 - x - yb - yr) := by rw [hΩ]; field_simp [hH]
  have hρdm : ρdm = 3 * H ^ 2 * x / κ ^ 2 := by rw [← h1]; field_simp [hκ2]
  have hρf : ρf = 3 * H ^ 2 * (1 - x - yb - yr) / κ ^ 2 := by rw [← h2]; field_simp [hκ2]
  have hadd : 3 * H ^ 2 * x / κ ^ 2 + 3 * H ^ 2 * (1 - x - yb - yr) / κ ^ 2 =
      3 * H ^ 2 * (x + (1 - x - yb - yr)) / κ ^ 2 := by ring
  rw [interactionE_apply, interactionF_apply, hρdm, hρf, hadd]
  refine ⟨?_, ?_⟩
  · field_simp [hH, hκ2, hsum]
  · rw [hH_eq]; field_simp [hH₀, hH, hκ2, hz0, h1z, hsum]

/-- Pure radiation-dominated epoch equilibrium `((0, 0), (0, 1))` (`Ω_r = 1`, `q = 1`). -/
def pt4D_rad : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 0), (0, 1))
/-- Pure baryon-dominated epoch equilibrium `((0, 0), (1, 0))` (`Ω_b = 1`, `q = 1 / 2`). -/
def pt4D_baryon : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 0), (1, 0))

theorem pt4D_rad_def : pt4D_rad = ((0, 0), (0, 1)) := by rfl
@[simp, grind =] theorem pt4D_rad_apply : pt4D_rad = ((0, 0), (0, 1)) := by rfl
theorem pt4D_baryon_def : pt4D_baryon = ((0, 0), (1, 0)) := by rfl
@[simp, grind =] theorem pt4D_baryon_apply : pt4D_baryon = ((0, 0), (1, 0)) := by rfl

theorem pt4D_rad_mem_physicalDomain4D : pt4D_rad ∈ physicalDomain4D := by
  simp [mem_physicalDomain4D_iff]

theorem pt4D_baryon_mem_physicalDomain4D : pt4D_baryon ∈ physicalDomain4D := by
  simp [mem_physicalDomain4D_iff]

theorem decelerationParam4D_pt4D_rad (w α : ℝ) :
    decelerationParam4D w α pt4D_rad = 1 := by
  simp [decelerationParam4D_apply, omegaF4D_apply]

theorem decelerationParam4D_pt4D_baryon (w α : ℝ) :
    decelerationParam4D w α pt4D_baryon = 1 / 2 := by
  simp [decelerationParam4D_apply, omegaF4D_apply]

/-- Explicit exact global heteroclinic solution connecting the radiation-dominated epoch
`((0, 0), (0, 1))` (`t → -∞`) to the decelerating baryon-dominated epoch `((0, 0), (1, 0))`
(`t → +∞`) for all six 4D interacting matter-creation models (`vf4D_A` through `vf4D_F`). -/
theorem isGlobalForwardODESol_radToBaryon {w α : ℝ} {qReg : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hqReg : ∀ yb ∈ Icc (0 : ℝ) 1, qReg ((0, 0), (yb, 1 - yb)) = 0) :
    let γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun t ↦ ((0, 0), (1 - 1 / (1 + Real.exp t), 1 / (1 + Real.exp t)))
    (∀ t : ℝ, HasDerivAt γ (vf4D w α qReg (γ t)) t) ∧
    (∀ t : ℝ, γ t ∈ physicalDomain4D) ∧
    Tendsto γ atBot (𝓝 pt4D_rad) ∧
    Tendsto γ atTop (𝓝 pt4D_baryon) := by
  intro γ
  have h1exp : ∀ t : ℝ, 0 < 1 + Real.exp t := fun t ↦ by positivity
  have hyb_mem : ∀ t : ℝ, 1 - 1 / (1 + Real.exp t) ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    have hpos : 0 < 1 / (1 + Real.exp t) := div_pos zero_lt_one (h1exp t)
    have hle : 1 / (1 + Real.exp t) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Real.exp_pos t]) (h1exp t).le
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · have hder : HasDerivAt (fun s ↦ 1 / (1 + Real.exp s))
        (-Real.exp t / (1 + Real.exp t) ^ 2) t := by
      have hd := (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id' t).exp.const_add 1)
        (h1exp t).ne'
      refine hd.congr_deriv ?_
      simp [neg_div]
    have hcomp : HasDerivAt γ
        (((0, 0), (Real.exp t / (1 + Real.exp t) ^ 2, -Real.exp t / (1 + Real.exp t) ^ 2))) t :=
      ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_const t (0 : ℝ))).prodMk
        ((((hasDerivAt_const t (1 : ℝ)).sub hder).congr_deriv (by ring)).prodMk hder)
    refine hcomp.congr_deriv ?_
    have hq0 := hqReg (1 - 1 / (1 + Real.exp t)) (hyb_mem t)
    have h1m : 1 - (1 - 1 / (1 + Real.exp t)) = 1 / (1 + Real.exp t) := by ring
    rw [h1m] at hq0
    have hom : omegaF4D (γ t) = 0 := by simp [γ, omegaF4D_apply]
    ext
    · simp only [γ, vf4D_apply, hq0, hom]; ring
    · simp only [γ, vf4D_apply, regZ4D_apply]; ring
    · simp only [γ, vf4D_apply, hom]; field_simp [(h1exp t).ne']; ring
    · simp only [γ, vf4D_apply, hom]; field_simp [(h1exp t).ne']; ring
  · rw [mem_physicalDomain4D_iff]
    refine ⟨le_rfl, (hyb_mem t).1, (div_pos zero_lt_one (h1exp t)).le, ?_, ⟨le_rfl, zero_le_one⟩⟩
    · dsimp [γ]; linarith
  · have hlim_exp : Tendsto Real.exp atBot (𝓝 0) := Real.tendsto_exp_atBot
    have hlim_r : Tendsto (fun t ↦ 1 / (1 + Real.exp t)) atBot (𝓝 1) := by
      have hc := (tendsto_const_nhds (x := (1 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hlim_exp) (by norm_num)
      simpa [Pi.div_def] using hc
    have hlim_b : Tendsto (fun t ↦ 1 - 1 / (1 + Real.exp t)) atBot (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_r
    simp only [pt4D_rad_apply, nhds_prod_eq]
    exact ((tendsto_const_nhds (x := (0 : ℝ))).prodMk
      (tendsto_const_nhds (x := (0 : ℝ)))).prodMk (hlim_b.prodMk hlim_r)
  · have hlim_den : Tendsto (fun t ↦ 1 + Real.exp t) atTop atTop :=
      tendsto_atTop.mpr fun b ↦
        (tendsto_atTop.mp Real.tendsto_exp_atTop (b - 1)).mono fun _ ht ↦ by linarith
    have hlim_inv : Tendsto (fun t ↦ (1 + Real.exp t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlim_den
    have hlim_r : Tendsto (fun t ↦ 1 / (1 + Real.exp t)) atTop (𝓝 0) := by
      simpa [one_div] using hlim_inv
    have hlim_b : Tendsto (fun t ↦ 1 - 1 / (1 + Real.exp t)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_r
    simp only [pt4D_baryon_apply, nhds_prod_eq]
    exact ((tendsto_const_nhds (x := (0 : ℝ))).prodMk
      (tendsto_const_nhds (x := (0 : ℝ)))).prodMk (hlim_b.prodMk hlim_r)

private lemma exists_escape_1d_z_poly (c : ℝ) (hc : 0 < c) {z₀ : ℝ}
    (hz₀ : z₀ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ z : ℝ → ℝ, ODE.IsGlobalForwardODESol (fun s ↦ c * s * (1 - s) ^ 2) univ z₀ z ∧
      (∀ t ≥ 0, z t ∈ Icc 0 1) ∧ ∃ t ≥ 0, 1 / 2 ≤ z t := by
  let f : ℝ → ℝ := fun s ↦ c * s * (1 - s) ^ 2
  have hf_lip : LocallyLipschitzOn univ f :=
    (show ContDiff ℝ 1 f by dsimp [f]; fun_prop).locallyLipschitz.locallyLipschitzOn
  have htrap : ∀ T ≥ 0, ∀ z : ℝ → ℝ, ODE.IsLocalForwardODESol f univ z₀ T z →
      ∀ t ∈ Icc 0 T, z t ∈ Icc 0 1 := fun T hT z hz ↦ by
    have hz_d : ∀ s ∈ Icc 0 T, HasDerivWithinAt z (f (z s)) (Icc 0 T) s :=
      fun s hs ↦ hz.hasDerivWithinAt hs
    have h0 : ∀ t ∈ Icc 0 T, 0 ≤ z t := nonneg_of_hasDerivWithinAt_mul_factor
      (g := fun s ↦ c * (1 - z s) ^ 2)
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).comp_continuousOn
        hz.continuousOn)
      (fun s hs ↦ (hz_d s hs).congr_deriv (by dsimp [f]; ring))
      (hz.apply_zero ▸ hz₀.1.le)
    have h1 : ∀ t ∈ Icc 0 T, z t ≤ 1 := fun t ht ↦ by
      let g1 : ℝ → ℝ := fun r ↦ -(c * r * (1 - r))
      have hg1_cont : ContinuousOn (fun s ↦ g1 (z s)) (Icc 0 T) :=
        (show Continuous g1 by dsimp [g1]; fun_prop).comp_continuousOn hz.continuousOn
      have hsub := nonneg_of_hasDerivWithinAt_mul_factor (u := fun s ↦ 1 - z s)
        (g := fun s ↦ g1 (z s)) hg1_cont
        (fun s hs ↦ ((hasDerivWithinAt_const s (Icc 0 T) (1 : ℝ)).sub
          (hz_d s hs)).congr_deriv (by dsimp [f, g1]; ring))
        (by rw [hz.apply_zero]; linarith [hz₀.2]) t ht
      linarith
    exact fun t ht ↦ ⟨h0 t ht, h1 t ht⟩
  obtain ⟨z, hz_glob, hz_mem, _⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ hf_lip isCompact_Icc (subset_univ _) ⟨hz₀.1.le, by linarith [hz₀.2]⟩ htrap
  refine ⟨z, hz_glob, fun t ht ↦ hz_mem t ht, ?_⟩
  by_contra hlt_all
  push Not at hlt_all
  let lam : ℝ := c / 4
  have hlam : 0 < lam := by positivity
  obtain ⟨T, hT_pos, hT_big⟩ : ∃ T ≥ (0 : ℝ), 1 / 2 ≤ z₀ * Real.exp (lam * T) := by
    have hlim : Tendsto (fun t : ℝ ↦ z₀ * Real.exp (lam * t)) atTop atTop :=
      Tendsto.const_mul_atTop hz₀.1 (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlam))
    obtain ⟨T, hT⟩ := (tendsto_atTop.mp hlim (1 / 2)).exists_forall_of_atTop
    exact ⟨max 0 T, le_max_left _ _, hT (max 0 T) (le_max_right _ _)⟩
  have hmono : MonotoneOn (fun s ↦ Real.exp (-lam * s) * z s) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (f' := fun s ↦ Real.exp (-lam * s) * (f (z s) - lam * z s))
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hz_glob.continuousOn.mono Icc_subset_Ici_self))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      have hs_ge : 0 ≤ s := hs.1.le
      have hexp : HasDerivWithinAt (fun r ↦ Real.exp (-lam * r))
          (Real.exp (-lam * s) * (-lam * 1)) (interior (Icc 0 T)) s :=
        ((Real.hasDerivAt_exp (-lam * s)).comp s
          ((hasDerivAt_id' s).const_mul (-lam))).hasDerivWithinAt
      have hz_d : HasDerivWithinAt z (f (z s)) (interior (Icc 0 T)) s :=
        (hz_glob.hasDerivWithinAt hs_ge).mono (interior_subset.trans Icc_subset_Ici_self)
      exact (hexp.mul hz_d).congr_deriv (by ring)
    · rw [interior_Icc] at hs
      have hs_ge : 0 ≤ s := hs.1.le
      have hzs : 0 ≤ z s := (hz_mem s hs_ge).1
      have hzb : z s < 1 / 2 := hlt_all s hs_ge
      have h1z : (1 / 4 : ℝ) ≤ (1 - z s) ^ 2 := by nlinarith
      have hdiff : 0 ≤ f (z s) - lam * z s := by
        dsimp [f, lam]; nlinarith [mul_le_mul_of_nonneg_left h1z (mul_nonneg hc.le hzs)]
      exact mul_nonneg (Real.exp_pos _).le hdiff
  have hle : z₀ ≤ Real.exp (-lam * T) * z T := by
    have := hmono ⟨le_rfl, hT_pos⟩ ⟨hT_pos, le_rfl⟩ hT_pos
    simpa [hz_glob.apply_zero] using this
  have hexp_mul : z₀ * Real.exp (lam * T) ≤ z T := by
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (lam * T)).le
    have hcan : Real.exp (-lam * T) * z T * Real.exp (lam * T) = z T := by
      rw [mul_right_comm, ← Real.exp_add]; simp
    linarith
  linarith [hlt_all T hT_pos]

/-- Neither the radiation epoch `((0, 0), (0, 1))` nor the baryon epoch `((0, 0), (1, 0))` is
Lyapunov stable in the 4D extended system `vf4D` for any of the six interaction models. -/
theorem not_isLyapunovStable_vf4D_rad_baryon {w α : ℝ} {qReg : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hq_rad : ∀ z : ℝ, qReg ((0, z), (0, 1)) = 0)
    (hq_bar : ∀ z : ℝ, qReg ((0, z), (1, 0)) = 0) :
    ¬ ODE.IsLyapunovStable (vf4D w α qReg) pt4D_rad ∧
    ¬ ODE.IsLyapunovStable (vf4D w α qReg) pt4D_baryon := by
  have hinstab : ∀ (y0 : ℝ × ℝ) (c : ℝ), 0 < c →
      (∀ z : ℝ, qReg ((0, z), y0) = 0) →
      (∀ z : ℝ, vf4D w α qReg ((0, z), y0) = ((0, c * z * (1 - z) ^ 2), (0, 0))) →
      ¬ ODE.IsLyapunovStable (vf4D w α qReg) ((0, 0), y0) := by
    intro y0 c hc _ hvf hstab
    obtain ⟨δ, hδ, hstab'⟩ := hstab.norm_lt_of_global (by norm_num : (0 : ℝ) < 1 / 2)
    let z₀ : ℝ := min (δ / 2) (1 / 4)
    have hz₀ : z₀ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨lt_min (half_pos hδ) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩
    obtain ⟨z, hz_glob, _, t, ht, hzt⟩ := exists_escape_1d_z_poly c hc hz₀
    let x : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun s ↦ ((0, z s), y0)
    have hx_glob : ODE.IsGlobalForwardODESol (vf4D w α qReg) univ (x 0) x := by
      refine ⟨rfl, fun _ _ ↦ trivial, fun s hs ↦ ?_⟩
      have hd1 : HasDerivWithinAt (fun r ↦ ((0 : ℝ), z r))
          ((0 : ℝ), c * z s * (1 - z s) ^ 2) (Ici 0) s :=
        (hasDerivWithinAt_const s (Ici 0) (0 : ℝ)).prodMk (hz_glob.hasDerivWithinAt hs)
      have hd2 : HasDerivWithinAt x (((0 : ℝ), c * z s * (1 - z s) ^ 2), ((0 : ℝ), 0))
          (Ici 0) s :=
        hd1.prodMk (hasDerivWithinAt_const s (Ici 0) y0)
      rwa [← hvf (z s)] at hd2
    have hx0 : ‖x 0 - ((0, 0), y0)‖ < δ := by
      have hnorm : ‖x 0 - ((0, 0), y0)‖ = z₀ := by
        change max (max |(0 : ℝ) - 0| |z 0 - 0|) ‖y0 - y0‖ = z₀
        rw [hz_glob.apply_zero, sub_self, abs_zero, sub_zero, abs_of_pos hz₀.1,
          sub_self, norm_zero, max_eq_right hz₀.1.le, max_eq_left hz₀.1.le]
      rw [hnorm]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hxt := hstab' x hx_glob hx0 t ht
    have hle : z t ≤ ‖x t - ((0, 0), y0)‖ := by
      have h1 : |z t - 0| ≤ max |(0 : ℝ) - 0| |z t - 0| := le_max_right _ _
      have h2 : max |(0 : ℝ) - 0| |z t - 0| ≤
          max (max |(0 : ℝ) - 0| |z t - 0|) ‖y0 - y0‖ := le_max_left _ _
      exact (le_abs_self (z t)).trans (by simp [x])
    linarith
  refine ⟨hinstab (0, 1) 2 (by norm_num) hq_rad (fun z ↦ ?_),
      hinstab (1, 0) (3 / 2) (by norm_num) hq_bar (fun z ↦ ?_)⟩
  · ext <;> simp [vf4D_apply, regZ4D_apply, omegaF4D_apply, hq_rad z]; ring
  · ext <;> simp [vf4D_apply, regZ4D_apply, omegaF4D_apply, hq_bar z]; ring

/-- All six 4D extended vector fields `vf4D_A` through `vf4D_F` vanish at `pt4D_rad` and
`pt4D_baryon`, admit the exact radiation-to-baryon heteroclinic transition, and fail Lyapunov
stability at both `pt4D_rad` and `pt4D_baryon`. -/
theorem radiation_baryon_epochs_models_A_to_F (w α p : ℝ) :
    (∀ yb ∈ Icc (0 : ℝ) 1, qReg4D_A p ((0, 0), (yb, 1 - yb)) = 0) ∧
    (∀ yb ∈ Icc (0 : ℝ) 1, qReg4D_B p ((0, 0), (yb, 1 - yb)) = 0) ∧
    (∀ yb ∈ Icc (0 : ℝ) 1, qReg4D_C p ((0, 0), (yb, 1 - yb)) = 0) ∧
    (∀ yb ∈ Icc (0 : ℝ) 1, qReg4D_D p ((0, 0), (yb, 1 - yb)) = 0) ∧
    (∀ yb ∈ Icc (0 : ℝ) 1, qReg4D_E p ((0, 0), (yb, 1 - yb)) = 0) ∧
    (∀ yb ∈ Icc (0 : ℝ) 1, qReg4D_F p ((0, 0), (yb, 1 - yb)) = 0) ∧
    (¬ ODE.IsLyapunovStable (vf4D_A w α p) pt4D_rad ∧
      ¬ ODE.IsLyapunovStable (vf4D_A w α p) pt4D_baryon) ∧
    (¬ ODE.IsLyapunovStable (vf4D_B w α p) pt4D_rad ∧
      ¬ ODE.IsLyapunovStable (vf4D_B w α p) pt4D_baryon) ∧
    (¬ ODE.IsLyapunovStable (vf4D_C w α p) pt4D_rad ∧
      ¬ ODE.IsLyapunovStable (vf4D_C w α p) pt4D_baryon) ∧
    (¬ ODE.IsLyapunovStable (vf4D_D w α p) pt4D_rad ∧
      ¬ ODE.IsLyapunovStable (vf4D_D w α p) pt4D_baryon) ∧
    (¬ ODE.IsLyapunovStable (vf4D_E w α p) pt4D_rad ∧
      ¬ ODE.IsLyapunovStable (vf4D_E w α p) pt4D_baryon) ∧
    (¬ ODE.IsLyapunovStable (vf4D_F w α p) pt4D_rad ∧
      ¬ ODE.IsLyapunovStable (vf4D_F w α p) pt4D_baryon) := by
  have hA : ∀ yb ∈ Icc (0 : ℝ) 1, qReg4D_A p ((0, 0), (yb, 1 - yb)) = 0 :=
    fun _ _ ↦ by simp [qReg4D_A_apply]
  have hB : ∀ yb ∈ Icc (0 : ℝ) 1, qReg4D_B p ((0, 0), (yb, 1 - yb)) = 0 :=
    fun _ _ ↦ by simp [qReg4D_B_apply]
  have hC : ∀ yb ∈ Icc (0 : ℝ) 1, qReg4D_C p ((0, 0), (yb, 1 - yb)) = 0 :=
    fun _ _ ↦ by simp [qReg4D_C_apply, omegaF4D_apply]
  have hD : ∀ yb ∈ Icc (0 : ℝ) 1, qReg4D_D p ((0, 0), (yb, 1 - yb)) = 0 :=
    fun _ _ ↦ by simp [qReg4D_D_apply, omegaF4D_apply]
  have hE : ∀ yb ∈ Icc (0 : ℝ) 1, qReg4D_E p ((0, 0), (yb, 1 - yb)) = 0 :=
    fun _ _ ↦ by simp [qReg4D_E_apply, omegaF4D_apply]
  have hF : ∀ yb ∈ Icc (0 : ℝ) 1, qReg4D_F p ((0, 0), (yb, 1 - yb)) = 0 :=
    fun _ _ ↦ by simp [qReg4D_F_apply, omegaF4D_apply]
  rw [show vf4D_A w α p = vf4D w α (qReg4D_A p) from funext (vf4D_A_apply w α p),
    show vf4D_B w α p = vf4D w α (qReg4D_B p) from funext (vf4D_B_apply w α p),
    show vf4D_C w α p = vf4D w α (qReg4D_C p) from funext (vf4D_C_apply w α p),
    show vf4D_D w α p = vf4D w α (qReg4D_D p) from funext (vf4D_D_apply w α p),
    show vf4D_E w α p = vf4D w α (qReg4D_E p) from funext (vf4D_E_apply w α p),
    show vf4D_F w α p = vf4D w α (qReg4D_F p) from funext (vf4D_F_apply w α p)]
  refine ⟨hA, hB, hC, hD, hE, hF,
    not_isLyapunovStable_vf4D_rad_baryon (fun _ ↦ by simp) (fun _ ↦ by simp),
    not_isLyapunovStable_vf4D_rad_baryon (fun _ ↦ by simp) (fun _ ↦ by simp),
    not_isLyapunovStable_vf4D_rad_baryon (fun _ ↦ by simp [omegaF4D_apply])
      (fun _ ↦ by simp [omegaF4D_apply]),
    not_isLyapunovStable_vf4D_rad_baryon (fun _ ↦ by simp [omegaF4D_apply])
      (fun _ ↦ by simp [omegaF4D_apply]),
    not_isLyapunovStable_vf4D_rad_baryon (fun _ ↦ by simp [omegaF4D_apply])
      (fun _ ↦ by simp [omegaF4D_apply]),
    not_isLyapunovStable_vf4D_rad_baryon (fun _ ↦ by simp [omegaF4D_apply])
      (fun _ ↦ by simp [omegaF4D_apply])⟩

end Papers.arxiv_2604_21770
