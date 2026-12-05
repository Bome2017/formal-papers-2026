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

public import Papers.arxiv_2604_21770.StabilityTools

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# FLRW Field Equations, Autonomous Reduction, Regularization, and Cosmological Parameters

Formalizes Section 2 and the general dynamical-systems setup of
Section 3 of Halder et al. (`arXiv:2604.21770v2`):

* Friedmann constraint `x + Ω_f = 1`, negative creation pressure `creationPressure_neg`,
  conservation decomposition `\label{coupled}`,
  and effective EoS parameters expressed in `(x, z)`.
* Exact derivation of `decelerationParam` (`q = -1 - Hdot / H^2`) and the unregularized
  autonomous ODE (`\label{main-aut-1x}`–`\label{main-aut-1z}`) by `HasDerivAt` chain rule.
* Characterizations of `q`: de Sitter identity `regZ = 0 ↔ q = -1` on `z ∉ {0, 1}`, boundary
  formula at `z = 0`, divergence `q → -∞` at `(x₀, 1)` for `x₀ > 0, α > 0`, and rigorous
  indeterminacy of `q` at `(0, 1)`.
* Normalized interaction terms `κ² Q / (3 H³)` for prescriptions `interactionA`–`interactionF`,
  scaling identities `vfM = (1 - z) • generalSystem`, chain-rule time reparametrization
  between `N` and regularized time `τ` (`dN/dτ = 1 - z`), and `C¹` / locally Lipschitz
  regularity of `vfA` through `vfF`.

## Main declarations

* `creationPressure_neg`, `total_conservation_of_coupled`, `coupled_iff_mod_coupled`,
  `mod_coupled_iff_final_coupled`, `omega_sum_eq_one`
* `decelerationParam_eq_of_friedmann`, `hasDerivAt_xz_of_flrw`
* `effectiveEosDm_in_vars`, `effectiveEosF_in_vars`
* `regZ_eq_zero_iff_decelerationParam_eq_neg_one`, `decelerationParam_z_zero`,
  `tendsto_decelerationParam_at_one_pos`, `decelerationParam_indeterminate_at_zero_one`,
  `not_tendsto_decelerationParam_at_zero_one`
* `qNorm_interactionA` .. `qNorm_interactionF`
* `vfA_eq_smul_generalSystem` .. `vfF_eq_smul_generalSystem`, `hasDerivAt_reparam_generalSystem_vf`,
  `time_rescaling_factor_ne_one`, `contDiff_vfA` .. `contDiff_vfF`,
  `locallyLipschitzOn_vfA` .. `locallyLipschitzOn_vfF`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 2 (lines 204–349), Sec. 3 (lines 356–430), and figure captions of Figs. 2, 4, 6
  (lines 512–514, 599–606, 864–868).

## Formalization notes

- Figs. 2, 4, 6 captions refer to `N` as the independent variable of the regularized equations
  `\label{rg-aut-1x}`–`\label{rg-aut-1z}`, `\label{rg-aut-2x}`–`\label{rg-aut-2z}`,
  `\label{rg-aut-5x}`–`\label{rg-aut-5z}`, whereas `N` solves `generalSystem` and the
  regularized system uses rescaled time `τ` with `dN/dτ = 1 - z ≠ 1` on `z ∈ (0, 1)`.

## Non-vacuity

All hypotheses on FLRW densities, Hubble rates, and parameters are jointly satisfied for
standard positive `(κ, H₀, H, ρdm, ρf, w, α)` (explicit witnesses in `Comparison.lean`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2604_21770

/-! ### 1. Friedmann Equations, Conservation Laws, and Effective Equations of State -/

/-- Positive particle creation rate `Ψ > 0`, expansion rate `H > 0`, and positive dark-matter
density `ρdm > 0` yield negative creation pressure `p_c < 0`. -/
theorem creationPressure_neg {Ψ H ρdm : ℝ} (hΨ : 0 < Ψ) (hH : 0 < H) (hρ : 0 < ρdm) :
    creationPressure Ψ H ρdm < 0 := by
  rw [creationPressure_apply, neg_mul, neg_lt_zero]
  exact mul_pos (div_pos hΨ (by linarith)) hρ

/-- Adding the coupled conservation equations recovers total energy
conservation `ρdot_dm + ρdot_f + 3 H (ρ_dm + ρ_f + p_c + p_f) = 0`. -/
theorem total_conservation_of_coupled {H ρdm ρf ρdot_dm ρdot_f pc pf Q : ℝ}
    (h1 : ρdot_dm + 3 * H * (ρdm + pc) = -Q)
    (h2 : ρdot_f + 3 * H * (ρf + pf) = Q) :
    ρdot_dm + ρdot_f + 3 * H * (ρdm + ρf + pc + pf) = 0 := by
  linarith

/-- Substitution of `p_c` and `p_f = w ρ_f` identifies `\label{coupled}` with
`\label{mod-coupled}` when `H ≠ 0`. -/
theorem coupled_iff_mod_coupled {Ψ w H ρdm ρf ρdot_dm ρdot_f Q : ℝ} (hH : H ≠ 0) :
    (ρdot_dm + 3 * H * (ρdm + creationPressure Ψ H ρdm) = -Q ∧
      ρdot_f + 3 * H * (ρf + w * ρf) = Q) ↔
    (ρdot_dm + 3 * H * (1 - Ψ / (3 * H)) * ρdm = -Q ∧
      ρdot_f + 3 * H * (1 + w) * ρf = Q) := by
  simp only [creationPressure_apply]
  have h1 : 3 * H * (ρdm + -(Ψ / (3 * H)) * ρdm) = 3 * H * (1 - Ψ / (3 * H)) * ρdm := by
    field_simp [hH]; ring
  have h2 : 3 * H * (ρf + w * ρf) = 3 * H * (1 + w) * ρf := by ring
  rw [h1, h2]

/-- Rewriting `\label{mod-coupled}` in terms of `effectiveEosDm` and `effectiveEosF` yields
`\label{final-coupled}` when `H ≠ 0`, `ρ_dm ≠ 0`, and `ρ_f ≠ 0`. -/
theorem mod_coupled_iff_final_coupled {Ψ w H ρdm ρf ρdot_dm ρdot_f Q : ℝ}
    (hH : H ≠ 0) (hdm : ρdm ≠ 0) (hf : ρf ≠ 0) :
    (ρdot_dm + 3 * H * (1 - Ψ / (3 * H)) * ρdm = -Q ∧
      ρdot_f + 3 * H * (1 + w) * ρf = Q) ↔
    (ρdot_dm + 3 * H * (1 + effectiveEosDm Q Ψ H ρdm) * ρdm = 0 ∧
      ρdot_f + 3 * H * (1 + effectiveEosF w Q H ρf) * ρf = 0) := by
  simp only [effectiveEosDm_apply, effectiveEosF_apply]
  have h1 : 3 * H * (1 + (Q / (3 * H * ρdm) - Ψ / (3 * H))) * ρdm =
      3 * H * (1 - Ψ / (3 * H)) * ρdm + Q := by
    field_simp [hH, hdm]; ring
  have h2 : 3 * H * (1 + (w - Q / (3 * H * ρf))) * ρf =
      3 * H * (1 + w) * ρf - Q := by
    field_simp [hH, hf]; ring
  rw [h1, h2]
  constructor <;> intro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Flat Friedmann equation `\label{Friedmann-1}` yields `Ω_dm + Ω_f = 1` whenever `H ≠ 0`. -/
theorem omega_sum_eq_one {κ H ρdm ρf : ℝ} (hH : H ≠ 0)
    (hF1 : H ^ 2 = (κ ^ 2 / 3) * (ρdm + ρf)) :
    κ ^ 2 * ρdm / (3 * H ^ 2) + κ ^ 2 * ρf / (3 * H ^ 2) = 1 := by
  have hsq : H ^ 2 ≠ 0 := pow_ne_zero 2 hH
  have : κ ^ 2 * (ρdm + ρf) = 3 * H ^ 2 := by linarith
  calc κ ^ 2 * ρdm / (3 * H ^ 2) + κ ^ 2 * ρf / (3 * H ^ 2)
      = (κ ^ 2 * (ρdm + ρf)) / (3 * H ^ 2) := by ring
    _ = (3 * H ^ 2) / (3 * H ^ 2) := by rw [this]
    _ = 1 := div_self (by positivity)

private lemma hubble_eq_of_z {H₀ H z : ℝ} (hz0 : z ≠ 0) (hz : z = H₀ / (H₀ + H)) :
    H = H₀ * (1 - z) / z := by
  have hz_sum : H₀ + H ≠ 0 := fun h ↦ by rw [h, div_zero] at hz; exact hz0 hz
  have : z * (H₀ + H) = H₀ := (eq_div_iff hz_sum).mp hz
  field_simp [hz0]; linarith

/-- Expression for `w_dm^{eff}` in `(x, z)` coordinates when `H = H₀ (1 - z) / z`,
`ρ_dm = 3 H² x / κ²`, and `Ψ = α H₀`. -/
theorem effectiveEosDm_in_vars {κ H₀ H ρdm Q α x z : ℝ}
    (hH₀ : H₀ ≠ 0) (hH : H ≠ 0) (hx : x ≠ 0) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hxz : x = κ ^ 2 * ρdm / (3 * H ^ 2)) (hzH : z = H₀ / (H₀ + H)) :
    effectiveEosDm Q (α * H₀) H ρdm =
      (κ ^ 2 * Q / (3 * H ^ 3)) / (3 * x) - α * z / (3 * (1 - z)) := by
  have hH_eq : H = H₀ * (1 - z) / z := hubble_eq_of_z hz0 hzH
  have hκ_ne : κ ^ 2 * ρdm ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at hxz; exact hx hxz
  have hκ : κ ≠ 0 := fun hk ↦ by simp [hk] at hκ_ne
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  have hρ_ne : ρdm ≠ 0 := right_ne_zero_of_mul hκ_ne
  have hρ : κ ^ 2 * ρdm = 3 * H ^ 2 * x := by rw [hxz]; field_simp [hH]
  rw [effectiveEosDm_apply]
  have hterm1 : Q / (3 * H * ρdm) = (κ ^ 2 * Q / (3 * H ^ 3)) / (3 * x) := by
    calc Q / (3 * H * ρdm)
        = (κ ^ 2 * Q) / (3 * H * (κ ^ 2 * ρdm)) := by field_simp [hκ2, hH, hρ_ne]
      _ = (κ ^ 2 * Q) / (3 * H * (3 * H ^ 2 * x)) := by rw [hρ]
      _ = (κ ^ 2 * Q / (3 * H ^ 3)) / (3 * x) := by field_simp [hH, hx]
  have hterm2 : α * H₀ / (3 * H) = α * z / (3 * (1 - z)) := by
    rw [hH_eq]
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    field_simp [hH₀, hz0, h1z]
  rw [hterm1, hterm2]

/-- Expression for `w_f^{eff}` in `(x, z)` coordinates using `Ω_f = 1 - x`. -/
theorem effectiveEosF_in_vars {w κ H ρf Q x : ℝ} (hH : H ≠ 0) (hx1 : x ≠ 1) (hκ : κ ≠ 0)
    (hΩ : 1 - x = κ ^ 2 * ρf / (3 * H ^ 2)) :
    effectiveEosF w Q H ρf = w - (κ ^ 2 * Q / (3 * H ^ 3)) / (3 * (1 - x)) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  have hρf : ρf ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, zero_div] at hΩ; exact h1x hΩ
  have h3ρ : κ ^ 2 * ρf = 3 * H ^ 2 * (1 - x) := by rw [hΩ]; field_simp [hH]
  rw [effectiveEosF_apply]
  congr 1
  calc Q / (3 * H * ρf)
      = (κ ^ 2 * Q) / (3 * H * (κ ^ 2 * ρf)) := by field_simp [hκ2, hH, hρf]
    _ = (κ ^ 2 * Q) / (3 * H * (3 * H ^ 2 * (1 - x))) := by rw [h3ρ]
    _ = (κ ^ 2 * Q / (3 * H ^ 3)) / (3 * (1 - x)) := by field_simp [hH, h1x]

/-! ### 2. Derivation of `q` and the Autonomous ODE System -/

/-- Exact derivation of `q = -1 - Hdot / H^2 = decelerationParam w α x z` from the two
Friedmann equations `\label{Friedmann-1}`–`\label{Friedmann-2}`. -/
theorem decelerationParam_eq_of_friedmann {κ H₀ H Hdot ρdm ρf w α x z : ℝ}
    (hH₀ : H₀ ≠ 0) (hH : H ≠ 0) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hF1 : H ^ 2 = (κ ^ 2 / 3) * (ρdm + ρf))
    (hF2 : 2 * Hdot + 3 * H ^ 2 = -κ ^ 2 * (creationPressure (α * H₀) H ρdm + w * ρf))
    (hx : x = κ ^ 2 * ρdm / (3 * H ^ 2)) (hz : z = H₀ / (H₀ + H)) :
    -1 - Hdot / H ^ 2 = decelerationParam w α x z := by
  have hH_eq : H = H₀ * (1 - z) / z := hubble_eq_of_z hz0 hz
  have hdm : κ ^ 2 * ρdm = 3 * H ^ 2 * x := by rw [hx]; field_simp [hH]
  have hf : κ ^ 2 * ρf = 3 * H ^ 2 * (1 - x) := by linarith
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hpc : κ ^ 2 * creationPressure (α * H₀) H ρdm = -(α * z / (1 - z)) * H ^ 2 * x := by
    rw [creationPressure_apply]
    calc κ ^ 2 * (-(α * H₀ / (3 * H)) * ρdm)
        = -(α * H₀ / (3 * H)) * (κ ^ 2 * ρdm) := by ring
      _ = -(α * H₀ / (3 * H)) * (3 * H ^ 2 * x) := by rw [hdm]
      _ = -(α * z / (1 - z)) * H ^ 2 * x := by
          rw [hH_eq]; field_simp [hH₀, hz0, h1z]
  have h2 : 2 * Hdot = -H ^ 2 * (3 + 3 * w * (1 - x) - α * x * z / (1 - z)) := by
    have hwf : κ ^ 2 * (w * ρf) = w * (3 * H ^ 2 * (1 - x)) := by rw [← hf]; ring
    have heq : 2 * Hdot + 3 * H ^ 2 =
        -(-(α * z / (1 - z)) * H ^ 2 * x + w * (3 * H ^ 2 * (1 - x))) := by
      rw [← hpc, ← hwf]; linarith
    field_simp [h1z] at heq ⊢; linarith
  rw [decelerationParam_apply]
  have h3 : 2 * Hdot / H ^ 2 = -(3 + 3 * w * (1 - x) - α * x * z / (1 - z)) := by
    rw [h2]; field_simp [hH]
  field_simp [hH, h1z] at h3 ⊢
  linarith

/-- Exact FLRW chain-rule derivation of the unregularized autonomous ODE system
`\label{main-aut-1x}`–`\label{main-aut-1z}`: if `H`, `ρdm`, `ρf` satisfy Friedmann's
equations and `\label{mod-coupled}` with respect to cosmic time `t`, then
`d/dt (x, z) = H • generalSystem w α (κ² Q / (3 H³)) (x, z)` (so `d/dN = (1/H) d/dt` gives
`generalSystem`). -/
theorem hasDerivAt_xz_of_flrw {H ρdm ρf Q : ℝ → ℝ} {t Hdot ρdmdot : ℝ}
    {κ H₀ w α : ℝ} (hH₀ : H₀ ≠ 0) (hHt : H t ≠ 0) (hsum : H₀ + H t ≠ 0)
    (hH_deriv : HasDerivAt H Hdot t) (hdm_deriv : HasDerivAt ρdm ρdmdot t)
    (hF1 : (H t) ^ 2 = (κ ^ 2 / 3) * (ρdm t + ρf t))
    (hF2 : 2 * Hdot + 3 * (H t) ^ 2 =
      -κ ^ 2 * (creationPressure (α * H₀) (H t) (ρdm t) + w * ρf t))
    (hcont : ρdmdot + 3 * H t * (1 - α * H₀ / (3 * H t)) * ρdm t = -Q t) :
    HasDerivAt (fun s ↦ (κ ^ 2 * ρdm s / (3 * (H s) ^ 2), H₀ / (H₀ + H s)))
      (H t • generalSystem w α (κ ^ 2 * Q t / (3 * (H t) ^ 3))
        (κ ^ 2 * ρdm t / (3 * (H t) ^ 2), H₀ / (H₀ + H t))) t := by
  let x₀ : ℝ := κ ^ 2 * ρdm t / (3 * (H t) ^ 2)
  let z₀ : ℝ := H₀ / (H₀ + H t)
  let qN : ℝ := κ ^ 2 * Q t / (3 * (H t) ^ 3)
  have hz0 : z₀ ≠ 0 := div_ne_zero hH₀ hsum
  have hz1 : z₀ ≠ 1 := fun h ↦ by
    have : H₀ = H₀ + H t := (div_eq_one_iff_eq hsum).mp h
    exact hHt (by linarith)
  have h1z : 1 - z₀ ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hq : -1 - Hdot / (H t) ^ 2 = decelerationParam w α x₀ z₀ :=
    decelerationParam_eq_of_friedmann hH₀ hHt hz0 hz1 hF1 hF2 rfl rfl
  have hHdot : Hdot = -(1 + decelerationParam w α x₀ z₀) * (H t) ^ 2 := by
    have hH2 : (H t) ^ 2 ≠ 0 := pow_ne_zero 2 hHt
    field_simp [hH2] at hq
    linarith
  have hH_eq : H t = H₀ * (1 - z₀) / z₀ := by
    have : z₀ * (H₀ + H t) = H₀ := (eq_div_iff hsum).mp rfl
    field_simp [hz0]; linarith
  have hdm_dot : ρdmdot = -Q t - 3 * H t * ρdm t + α * H₀ * ρdm t := by
    have hmul : 3 * H t * (1 - α * H₀ / (3 * H t)) * ρdm t =
        3 * H t * ρdm t - α * H₀ * ρdm t := by
      field_simp [hHt]
    linarith
  have hx_deriv : HasDerivAt (fun s ↦ κ ^ 2 * ρdm s / (3 * (H s) ^ 2))
      (H t * (generalSystem w α qN (x₀, z₀)).1) t := by
    have hdiv := (hdm_deriv.const_mul (κ ^ 2)).div ((hH_deriv.pow 2).const_mul (3 : ℝ))
      (by positivity : 3 * (H t) ^ 2 ≠ 0)
    refine hdiv.congr_deriv ?_
    have hα : α * H₀ = α * H t * z₀ / (1 - z₀) := by
      rw [hH_eq]; field_simp [hH₀, hz0, h1z]
    have hx_eq : κ ^ 2 * ρdm t = 3 * (H t) ^ 2 * x₀ := by dsimp [x₀]; field_simp [hHt]
    have hQ_eq : κ ^ 2 * Q t = 3 * (H t) ^ 3 * qN := by dsimp [qN]; field_simp [hHt]
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, generalSystem_apply,
      decelerationParam_apply] at hHdot ⊢
    rw [hdm_dot, hHdot]
    calc (κ ^ 2 * (-Q t - 3 * H t * ρdm t + α * H₀ * ρdm t) * (3 * (H t) ^ 2) -
          κ ^ 2 * ρdm t * (3 * (2 * H t * (-(1 + (1 + 3 * w * (1 - x₀) -
            α * x₀ * z₀ / (1 - z₀)) / 2) * (H t) ^ 2)))) / (3 * (H t) ^ 2) ^ 2
        = ((3 * (H t) ^ 2) * (-(κ ^ 2 * Q t) - 3 * H t * (κ ^ 2 * ρdm t) +
            (α * H₀) * (κ ^ 2 * ρdm t)) -
            (κ ^ 2 * ρdm t) * (3 * (2 * H t * (-(1 + (1 + 3 * w * (1 - x₀) -
              α * x₀ * z₀ / (1 - z₀)) / 2) * (H t) ^ 2)))) / (3 * (H t) ^ 2) ^ 2 := by ring
      _ = H t * (-qN + x₀ * (1 - x₀) * (3 * w + α * z₀ / (1 - z₀))) := by
          rw [hQ_eq, hx_eq, hα]; field_simp [hHt, h1z]; ring
  have hz_deriv : HasDerivAt (fun s ↦ H₀ / (H₀ + H s))
      (H t * (generalSystem w α qN (x₀, z₀)).2) t := by
    have hdiv := (hasDerivAt_const t H₀).div (hH_deriv.const_add H₀) hsum
    refine hdiv.congr_deriv ?_
    have hz_mul : H₀ * H t / (H₀ + H t) ^ 2 = z₀ * (1 - z₀) := by
      dsimp [z₀]; field_simp [hsum]; ring
    simp only [generalSystem_apply, decelerationParam_apply] at hHdot ⊢
    rw [hHdot]
    calc (0 * (H₀ + H t) - H₀ * (-(1 + (1 + 3 * w * (1 - x₀) -
            α * x₀ * z₀ / (1 - z₀)) / 2) * (H t) ^ 2)) / (H₀ + H t) ^ 2
        = H t * ((H₀ * H t / (H₀ + H t) ^ 2) *
            (1 + (1 + 3 * w * (1 - x₀) - α * x₀ * z₀ / (1 - z₀)) / 2)) := by ring
      _ = H t * (z₀ * (1 - z₀) *
            (1 + (1 + 3 * w * (1 - x₀) - α * x₀ * z₀ / (1 - z₀)) / 2)) := by rw [hz_mul]
      _ = H t * (3 / 2 * z₀ * ((1 + w * (1 - x₀)) * (1 - z₀) - α * x₀ * z₀ / 3)) := by
          field_simp [h1z]; ring
  exact HasDerivAt.congr_deriv (hx_deriv.prodMk hz_deriv) (by
    change (H t * (generalSystem w α qN (x₀, z₀)).1,
        H t * (generalSystem w α qN (x₀, z₀)).2) =
      H t • generalSystem w α qN (x₀, z₀)
    ext <;> simp [smul_eq_mul])

/-! ### 3. Deceleration Parameter Properties and `(0, 1)` Indeterminacy -/

/-- Whenever `z ≠ 0` and `z ≠ 1`, the interior nullcline `regZ w α (x, z) = 0` is equivalent
to exact de Sitter acceleration `decelerationParam w α x z = -1`. -/
theorem regZ_eq_zero_iff_decelerationParam_eq_neg_one {w α x z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    regZ w α (x, z) = 0 ↔ decelerationParam w α x z = -1 := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  rw [regZ_apply, decelerationParam_apply]
  have hpre : (3 / 2) * z * (1 - z) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hz0) h1z
  rw [mul_eq_zero, or_iff_right hpre]
  constructor <;> intro h
  · field_simp [h1z]; linarith
  · have hmul := (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mp h
    field_simp [h1z] at hmul
    linarith

/-- On the early-time boundary `z = 0`, `q = (1 + 3 w (1 - x)) / 2`. -/
theorem decelerationParam_z_zero (w α x : ℝ) :
    decelerationParam w α x 0 = (1 + 3 * w * (1 - x)) / 2 := by
  simp [decelerationParam_apply]

/-- At any boundary state `(x₀, 1)` with `x₀ > 0` and `α > 0`, `q → -∞` along `{p | p.2 < 1}`
(justifying `q → -∞` at `A₂`, `B₃`, `C₂`, `D₂`, `E₃`, `F₃`, and `F₆` for `x_c > 0`). -/
theorem tendsto_decelerationParam_at_one_pos {w α x₀ : ℝ} (hα : 0 < α) (hx₀ : 0 < x₀) :
    Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.2 < 1}] (x₀, 1)) atBot := by
  rw [tendsto_atBot]
  intro M
  let C : ℝ := α * x₀ / 8
  let B : ℝ := (1 + 3 * |w| * (|1 - x₀| + x₀ / 2)) / 2
  let R : ℝ := max 1 (B - M)
  have hC : 0 < C := by positivity
  let δ : ℝ := min (x₀ / 2) (min (1 / 2) (C / R))
  have hδ : 0 < δ := lt_min (half_pos hx₀) (lt_min (by norm_num) (div_pos hC (by positivity)))
  refine Filter.mem_of_superset (inter_mem_nhdsWithin {p : ℝ × ℝ | p.2 < 1}
    (Metric.ball_mem_nhds (x₀, 1) hδ)) fun p ⟨hp2_lt1, hp_ball⟩ ↦ ?_
  have hp2_lt1' : p.2 < 1 := hp2_lt1
  have hn : max |p.1 - x₀| |p.2 - 1| < δ := by
    simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hp_ball
  have hp1_gt : x₀ / 2 < p.1 := by
    have : |p.1 - x₀| < x₀ / 2 := ((le_max_left _ _).trans_lt hn).trans_le (min_le_left _ _)
    linarith [(abs_lt.mp this).1]
  have hp1_bd : |1 - p.1| ≤ |1 - x₀| + x₀ / 2 := by
    have hlt : |p.1 - x₀| < x₀ / 2 := ((le_max_left _ _).trans_lt hn).trans_le (min_le_left _ _)
    have hdiff : 1 - p.1 = (1 - x₀) + (x₀ - p.1) := by ring
    calc |1 - p.1| = |(1 - x₀) + (x₀ - p.1)| := by rw [hdiff]
      _ ≤ |1 - x₀| + |x₀ - p.1| := abs_add_le _ _
      _ = |1 - x₀| + |p.1 - x₀| := by rw [abs_sub_comm x₀ p.1]
      _ ≤ |1 - x₀| + x₀ / 2 := by linarith
  have hp2_gt : 1 / 2 < p.2 := by
    have : |p.2 - 1| < 1 / 2 :=
      ((le_max_right _ _).trans_lt hn).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith [(abs_lt.mp this).1]
  have h1z_pos : 0 < 1 - p.2 := sub_pos.mpr hp2_lt1'
  have h1z_lt : 1 - p.2 < C / R := by
    have hlt : |p.2 - 1| < C / R :=
      ((le_max_right _ _).trans_lt hn).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_sub_comm, abs_of_pos h1z_pos] at hlt
    exact hlt
  have hnum : α * x₀ / 8 < α * p.1 * p.2 / 2 := by
    have hp1_pos : 0 < p.1 := by linarith
    have h1 : α * (x₀ / 2) < α * p.1 := mul_lt_mul_of_pos_left hp1_gt hα
    have h2 : α * p.1 * (1 / 2) < α * p.1 * p.2 :=
      mul_lt_mul_of_pos_left hp2_gt (mul_pos hα hp1_pos)
    linarith
  have hdiv : R < (α * p.1 * p.2 / 2) / (1 - p.2) := by
    have hR : 0 < R := by positivity
    have h1 : R * (1 - p.2) < C := (lt_div_iff₀' hR).mp h1z_lt
    rw [lt_div_iff₀ h1z_pos]
    dsimp [C] at h1
    linarith
  have hB : (1 + 3 * w * (1 - p.1)) / 2 ≤ B := by
    have h1 : w * (1 - p.1) ≤ |w| * |1 - p.1| := by
      calc w * (1 - p.1) ≤ |w * (1 - p.1)| := le_abs_self _
        _ = |w| * |1 - p.1| := abs_mul w (1 - p.1)
    have h2 : |w| * |1 - p.1| ≤ |w| * (|1 - x₀| + x₀ / 2) :=
      mul_le_mul_of_nonneg_left hp1_bd (abs_nonneg w)
    dsimp [B]; linarith
  have hq : decelerationParam w α p.1 p.2 =
      (1 + 3 * w * (1 - p.1)) / 2 - (α * p.1 * p.2 / 2) / (1 - p.2) := by
    rw [decelerationParam_apply]; ring
  change decelerationParam w α p.1 p.2 ≤ M
  rw [hq]
  have : B - M ≤ R := le_max_right _ _
  linarith

/-- Along `{p | p.2 < 1}`, `decelerationParam w α` is undetermined at `(0, 1)` whenever `α > 0`:
approaching along `(0, 1 - t)` gives `(1 + 3 w) / 2`, along `(min 1 (c * t), 1 - t)` (`c > 0`)
gives `(1 + 3 w - α c) / 2`, and along `(t, 1 - t^2)` gives `-∞`. -/
theorem decelerationParam_indeterminate_at_zero_one {w α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ decelerationParam w α 0 (1 - t)) (𝓝[>] 0) (𝓝 ((1 + 3 * w) / 2)) ∧
    (∀ c > (0 : ℝ), Tendsto (fun t : ℝ ↦ decelerationParam w α (min 1 (c * t)) (1 - t))
      (𝓝[>] 0) (𝓝 ((1 + 3 * w - α * c) / 2))) ∧
    Tendsto (fun t : ℝ ↦ decelerationParam w α t (1 - t ^ 2)) (𝓝[>] 0) atBot := by
  refine ⟨?_, fun c hc ↦ ?_, ?_⟩
  · have heq : (fun t : ℝ ↦ decelerationParam w α 0 (1 - t)) = fun _ ↦ (1 + 3 * w) / 2 := by
      ext t; simp [decelerationParam_apply]
    rw [heq]; exact tendsto_const_nhds
  · have hlin : Tendsto (fun t : ℝ ↦ (1 + 3 * w * (1 - c * t) - α * c * (1 - t)) / 2)
        (𝓝[>] 0) (𝓝 ((1 + 3 * w - α * c) / 2)) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ (1 + 3 * w * (1 - c * t) - α * c * (1 - t)) / 2) 0 :=
        Continuous.continuousAt (by fun_prop)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlin.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (inv_pos.mpr hc))] with t ht
    have hct_le : c * t ≤ 1 := (mul_le_mul_of_nonneg_left
      (ht.2.trans_le (min_le_right _ _)).le hc.le).trans (by rw [mul_inv_cancel₀ hc.ne'])
    rw [min_eq_right hct_le, decelerationParam_apply]
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1t : 1 - (1 - t) = t := by ring
    rw [h1t]
    field_simp [ht0]
  · rw [tendsto_atBot]
    intro M
    let B : ℝ := (1 + 3 * |w|) / 2
    let R : ℝ := max 1 (B - M)
    let δ : ℝ := min (1 / 2) ((3 * α / 8) / R)
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by positivity) (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_half : t < 1 / 2 := ht.2.trans_le (min_le_left _ _)
    have ht_R : t < (3 * α / 8) / R := ht.2.trans_le (min_le_right _ _)
    have h1t2 : 3 / 4 < 1 - t ^ 2 := by nlinarith
    have hnum : 3 * α / 8 < α * (1 - t ^ 2) / 2 := by nlinarith
    have hR : 0 < R := by positivity
    have hdiv : R < (α * (1 - t ^ 2) / 2) / t := by
      rw [lt_div_iff₀ ht_pos]
      have : R * t < 3 * α / 8 := (lt_div_iff₀' hR).mp ht_R
      linarith
    have h1t_bd : |1 - t| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hB : (1 + 3 * w * (1 - t)) / 2 ≤ B := by
      have : w * (1 - t) ≤ |w| * |1 - t| := by rw [← abs_mul]; exact le_abs_self _
      have : |w| * |1 - t| ≤ |w| := by nlinarith [abs_nonneg w]
      dsimp [B]; linarith
    rw [decelerationParam_apply]
    have hsimp : (1 + 3 * w * (1 - t) - α * t * (1 - t ^ 2) / (1 - (1 - t ^ 2))) / 2 =
        (1 + 3 * w * (1 - t)) / 2 - (α * (1 - t ^ 2) / 2) / t := by
      have ht2 : 1 - (1 - t ^ 2) = t ^ 2 := by ring
      rw [ht2]
      field_simp [ht_pos.ne']
    rw [hsimp]
    have : B - M ≤ R := le_max_right _ _
    linarith

/-- Even restricted to the strict interior `Ioo 0 1 ×ˢ Ioo 0 1`, `decelerationParam w α` has no
finite limit at `(0, 1)` when `α > 0`. -/
theorem not_tendsto_decelerationParam_at_zero_one {w α : ℝ} (hα : 0 < α) (L : ℝ) :
    ¬ Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 1)) (𝓝 L) := by
  intro hlim
  have h1 : Tendsto (fun t : ℝ ↦ (t ^ 2, 1 - t)) (𝓝[>] (0 : ℝ))
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ (t ^ 2, 1 - t)) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      refine ⟨⟨sq_pos_of_pos ht.1, by nlinarith [ht.1, ht.2]⟩, ?_⟩
      dsimp only
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h2 : Tendsto (fun t : ℝ ↦ (t, 1 - t)) (𝓝[>] (0 : ℝ))
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ (t, 1 - t)) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      refine ⟨ht, ?_⟩
      dsimp only
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hlim1 : Tendsto (fun t : ℝ ↦ decelerationParam w α (t ^ 2) (1 - t)) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 + 3 * w) / 2)) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (1 + 3 * w * (1 - t ^ 2) - α * t * (1 - t)) / 2) 0 :=
      Continuous.continuousAt (by fun_prop)
    have ht0 : Tendsto (fun t : ℝ ↦ (1 + 3 * w * (1 - t ^ 2) - α * t * (1 - t)) / 2)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 + 3 * w) / 2)) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ht0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [decelerationParam_apply]
    have h1t : 1 - (1 - t) = t := by ring
    rw [h1t]
    field_simp [ht.1.ne']
  have hlim2 : Tendsto (fun t : ℝ ↦ decelerationParam w α t (1 - t)) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 + 3 * w - α) / 2)) := by
    have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        decelerationParam w α (min 1 (1 * t)) (1 - t) = decelerationParam w α t (1 - t) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [one_mul, min_eq_right ht.2.le]
    simpa only [mul_one] using ((decelerationParam_indeterminate_at_zero_one hα).2.1 1
      zero_lt_one).congr' heq
  have hL1 : L = (1 + 3 * w) / 2 := tendsto_nhds_unique (hlim.comp h1) hlim1
  have hL2 : L = (1 + 3 * w - α) / 2 := tendsto_nhds_unique (hlim.comp h2) hlim2
  linarith

/-! ### 4. Normalized Interactions, `(1 - z)` Regularization, and Regularity -/

/-- Dimensionless interaction rate `κ² Q / (3 H³)` for Model A (`Q = μ H ρ_dm`). -/
theorem qNorm_interactionA {κ H ρdm μ x : ℝ} (hx : x = κ ^ 2 * ρdm / (3 * H ^ 2)) (hH : H ≠ 0) :
    κ ^ 2 * interactionA μ H ρdm / (3 * H ^ 3) = μ * x := by
  rw [interactionA_apply, hx]; field_simp [hH]

/-- Dimensionless interaction rate `κ² Q / (3 H³)` for Model B (`Q = Γ ρ_dm`, `Γ = β H₀`). -/
theorem qNorm_interactionB {κ H₀ H ρdm β x z : ℝ} (hH₀ : H₀ ≠ 0)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hx : x = κ ^ 2 * ρdm / (3 * H ^ 2)) (hz : z = H₀ / (H₀ + H)) :
    κ ^ 2 * interactionB (β * H₀) ρdm / (3 * H ^ 3) = β * x * z / (1 - z) := by
  have hH_eq : H = H₀ * (1 - z) / z := hubble_eq_of_z hz0 hz
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  rw [interactionB_apply, hx, hH_eq]
  field_simp [hH₀, hz0, h1z]

/-- Dimensionless interaction rate `κ² Q / (3 H³)` for Model C (`Q = ξ H ρ_f`). -/
theorem qNorm_interactionC {κ H ρf ξ x : ℝ} (hΩ : 1 - x = κ ^ 2 * ρf / (3 * H ^ 2))
    (hH : H ≠ 0) :
    κ ^ 2 * interactionC ξ H ρf / (3 * H ^ 3) = ξ * (1 - x) := by
  have : κ ^ 2 * ρf = 3 * H ^ 2 * (1 - x) := by rw [hΩ]; field_simp [hH]
  rw [interactionC_apply]
  calc κ ^ 2 * (ξ * H * ρf) / (3 * H ^ 3)
      = ξ * H * (κ ^ 2 * ρf) / (3 * H ^ 3) := by ring
    _ = ξ * H * (3 * H ^ 2 * (1 - x)) / (3 * H ^ 3) := by rw [this]
    _ = ξ * (1 - x) := by field_simp [hH]

/-- Dimensionless interaction rate `κ² Q / (3 H³)` for Model D (`Q = Γ̃ ρ_f`, `Γ̃ = γ H₀`). -/
theorem qNorm_interactionD {κ H₀ H ρf γ x z : ℝ} (hH₀ : H₀ ≠ 0) (hH : H ≠ 0)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hΩ : 1 - x = κ ^ 2 * ρf / (3 * H ^ 2)) (hz : z = H₀ / (H₀ + H)) :
    κ ^ 2 * interactionD (γ * H₀) ρf / (3 * H ^ 3) = γ * (1 - x) * z / (1 - z) := by
  have hH_eq : H = H₀ * (1 - z) / z := hubble_eq_of_z hz0 hz
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hρ : κ ^ 2 * ρf = 3 * H ^ 2 * (1 - x) := by rw [hΩ]; field_simp [hH]
  rw [interactionD_apply]
  calc κ ^ 2 * (γ * H₀ * ρf) / (3 * H ^ 3)
      = γ * H₀ * (κ ^ 2 * ρf) / (3 * H ^ 3) := by ring
    _ = γ * H₀ * (3 * H ^ 2 * (1 - x)) / (3 * H ^ 3) := by rw [hρ]
    _ = γ * (1 - x) * z / (1 - z) := by rw [hH_eq]; field_simp [hH₀, hz0, h1z]

/-- Dimensionless interaction rate `κ² Q / (3 H³)` for Model E
(`Q = δ H ρ_dm ρ_f / (ρ_dm + ρ_f)`). -/
theorem qNorm_interactionE {κ H ρdm ρf δ x : ℝ} (hH : H ≠ 0) (hκ : κ ≠ 0)
    (hx : x = κ ^ 2 * ρdm / (3 * H ^ 2)) (hΩ : 1 - x = κ ^ 2 * ρf / (3 * H ^ 2)) :
    κ ^ 2 * interactionE δ H ρdm ρf / (3 * H ^ 3) = δ * x * (1 - x) := by
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  have h1 : κ ^ 2 * ρdm = 3 * H ^ 2 * x := by rw [hx]; field_simp [hH]
  have h2 : κ ^ 2 * ρf = 3 * H ^ 2 * (1 - x) := by rw [hΩ]; field_simp [hH]
  have hρdm : ρdm = 3 * H ^ 2 * x / κ ^ 2 := by rw [← h1]; field_simp [hκ2]
  have hρf : ρf = 3 * H ^ 2 * (1 - x) / κ ^ 2 := by rw [← h2]; field_simp [hκ2]
  have hadd : 3 * H ^ 2 * x / κ ^ 2 + 3 * H ^ 2 * (1 - x) / κ ^ 2 = 3 * H ^ 2 / κ ^ 2 := by ring
  rw [interactionE_apply, hρdm, hρf, hadd]
  field_simp [hH, hκ2]

/-- Dimensionless interaction rate `κ² Q / (3 H³)` for Model F
(`Q = Γ̄ ρ_dm ρ_f / (ρ_dm + ρ_f)`, `Γ̄ = ν H₀`). -/
theorem qNorm_interactionF {κ H₀ H ρdm ρf ν x z : ℝ} (hH₀ : H₀ ≠ 0) (hH : H ≠ 0)
    (hκ : κ ≠ 0) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hx : x = κ ^ 2 * ρdm / (3 * H ^ 2)) (hΩ : 1 - x = κ ^ 2 * ρf / (3 * H ^ 2))
    (hz : z = H₀ / (H₀ + H)) :
    κ ^ 2 * interactionF (ν * H₀) ρdm ρf / (3 * H ^ 3) = ν * x * (1 - x) * z / (1 - z) := by
  have hH_eq : H = H₀ * (1 - z) / z := hubble_eq_of_z hz0 hz
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  have h1 : κ ^ 2 * ρdm = 3 * H ^ 2 * x := by rw [hx]; field_simp [hH]
  have h2 : κ ^ 2 * ρf = 3 * H ^ 2 * (1 - x) := by rw [hΩ]; field_simp [hH]
  have hρdm : ρdm = 3 * H ^ 2 * x / κ ^ 2 := by rw [← h1]; field_simp [hκ2]
  have hρf : ρf = 3 * H ^ 2 * (1 - x) / κ ^ 2 := by rw [← h2]; field_simp [hκ2]
  have hadd : 3 * H ^ 2 * x / κ ^ 2 + 3 * H ^ 2 * (1 - x) / κ ^ 2 = 3 * H ^ 2 / κ ^ 2 := by ring
  rw [interactionF_apply, hρdm, hρf, hadd]
  have h3 : κ ^ 2 * (ν * H₀ * (3 * H ^ 2 * x / κ ^ 2 * (3 * H ^ 2 * (1 - x) / κ ^ 2) /
      (3 * H ^ 2 / κ ^ 2))) / (3 * H ^ 3) = ν * H₀ * x * (1 - x) / H := by
    field_simp [hH, hκ2]
  rw [h3, hH_eq]
  field_simp [hH₀, hz0, h1z]

/-- Model A regularization identity: `vfA = (1 - z) • generalSystem` off `z = 1`. -/
theorem vfA_eq_smul_generalSystem {w α μ : ℝ} {p : ℝ × ℝ} (hz : p.2 ≠ 1) :
    vfA w α μ p = (1 - p.2) • generalSystem w α (μ * p.1) p := by
  have h1z : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hz.symm
  ext <;> simp [vfA_apply, generalSystem_apply, smul_eq_mul] <;> field_simp [h1z]

/-- Model B regularization identity: `vfB = (1 - z) • generalSystem` off `z = 1`. -/
theorem vfB_eq_smul_generalSystem {w α β : ℝ} {p : ℝ × ℝ} (hz : p.2 ≠ 1) :
    vfB w α β p = (1 - p.2) • generalSystem w α (β * p.1 * p.2 / (1 - p.2)) p := by
  have h1z : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hz.symm
  ext <;> simp [vfB_apply, generalSystem_apply, smul_eq_mul] <;> field_simp [h1z]

/-- Model C regularization identity: `vfC = (1 - z) • generalSystem` off `z = 1`. -/
theorem vfC_eq_smul_generalSystem {w α ξ : ℝ} {p : ℝ × ℝ} (hz : p.2 ≠ 1) :
    vfC w α ξ p = (1 - p.2) • generalSystem w α (ξ * (1 - p.1)) p := by
  have h1z : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hz.symm
  ext <;> simp [vfC_apply, generalSystem_apply, smul_eq_mul] <;> field_simp [h1z]; ring

/-- Model D regularization identity: `vfD = (1 - z) • generalSystem` off `z = 1`. -/
theorem vfD_eq_smul_generalSystem {w α γ : ℝ} {p : ℝ × ℝ} (hz : p.2 ≠ 1) :
    vfD w α γ p = (1 - p.2) • generalSystem w α (γ * (1 - p.1) * p.2 / (1 - p.2)) p := by
  have h1z : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hz.symm
  ext <;> simp [vfD_apply, generalSystem_apply, smul_eq_mul] <;> field_simp [h1z]

/-- Model E regularization identity: `vfE = (1 - z) • generalSystem` off `z = 1`. -/
theorem vfE_eq_smul_generalSystem {w α δ : ℝ} {p : ℝ × ℝ} (hz : p.2 ≠ 1) :
    vfE w α δ p = (1 - p.2) • generalSystem w α (δ * p.1 * (1 - p.1)) p := by
  have h1z : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hz.symm
  ext <;> simp [vfE_apply, generalSystem_apply, smul_eq_mul] <;> field_simp [h1z]; ring

/-- Model F regularization identity: `vfF = (1 - z) • generalSystem` off `z = 1`. -/
theorem vfF_eq_smul_generalSystem {w α ν : ℝ} {p : ℝ × ℝ} (hz : p.2 ≠ 1) :
    vfF w α ν p = (1 - p.2) • generalSystem w α (ν * p.1 * (1 - p.1) * p.2 / (1 - p.2)) p := by
  have h1z : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hz.symm
  ext <;> simp [vfF_apply, generalSystem_apply, smul_eq_mul] <;> field_simp [h1z]; ring

/-- Time-reparametrization equivalence between unregularized `N`-time ODEs (`F`) and `(1 - z)`
regularized `τ`-time ODEs (`vf = (1 - z) • F`): under `dN/dτ = 1 - z`, `solN ∘ N_of_tau` solves
`vf`, and conversely under `dτ/dN = 1 / (1 - z)`, `solTau ∘ tau_of_N` solves `F`. -/
theorem hasDerivAt_reparam_generalSystem_vf {F vf : ℝ × ℝ → ℝ × ℝ}
    (hreg : ∀ p : ℝ × ℝ, p.2 ≠ 1 → vf p = (1 - p.2) • F p) :
    (∀ {solN : ℝ → ℝ × ℝ} {N_of_tau : ℝ → ℝ} {τ₀ : ℝ},
      HasDerivAt solN (F (solN (N_of_tau τ₀))) (N_of_tau τ₀) →
      HasDerivAt N_of_tau (1 - (solN (N_of_tau τ₀)).2) τ₀ →
      (solN (N_of_tau τ₀)).2 ≠ 1 →
      HasDerivAt (solN ∘ N_of_tau) (vf (solN (N_of_tau τ₀))) τ₀) ∧
    (∀ {solTau : ℝ → ℝ × ℝ} {tau_of_N : ℝ → ℝ} {N₀ : ℝ},
      HasDerivAt solTau (vf (solTau (tau_of_N N₀))) (tau_of_N N₀) →
      HasDerivAt tau_of_N (1 / (1 - (solTau (tau_of_N N₀)).2)) N₀ →
      (solTau (tau_of_N N₀)).2 ≠ 1 →
      HasDerivAt (solTau ∘ tau_of_N) (F (solTau (tau_of_N N₀))) N₀) := by
  constructor
  · intro solN N_of_tau τ₀ h1 h2 hz
    have hc := h1.scomp τ₀ h2
    simpa [hreg _ hz, Function.comp_def] using hc
  · intro solTau tau_of_N N₀ h1 h2 hz
    have hc := h1.scomp N₀ h2
    have h1z : 1 - (solTau (tau_of_N N₀)).2 ≠ 0 := sub_ne_zero.mpr hz.symm
    have hsimp : (1 / (1 - (solTau (tau_of_N N₀)).2)) • vf (solTau (tau_of_N N₀)) =
        F (solTau (tau_of_N N₀)) := by
      rw [hreg _ hz, smul_smul, one_div_mul_cancel h1z, one_smul]
    simpa only [Function.comp_def, hsimp] using hc

/-- Non-unit regularization speed: for any `p ∈ physicalDomain` with `0 < p.2`, the time-rescaling
factor `1 - p.2 = dN/dτ` satisfies `1 - p.2 ≠ 1` (relevant to Figs. 2, 4, 6 captions). -/
theorem time_rescaling_factor_ne_one {p : ℝ × ℝ} (hp : 0 < p.2) : 1 - p.2 ≠ 1 := by linarith

/-- `vfA` is `C¹` on `ℝ × ℝ`. -/
theorem contDiff_vfA (w α μ : ℝ) : ContDiff ℝ 1 (vfA w α μ) := by
  have heq : vfA w α μ = fun p ↦ (-μ * p.1 * (1 - p.2) +
      p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2), regZ w α p) := by
    ext p <;> simp [vfA_apply]
  rw [heq]; exact ContDiff.prodMk (by fun_prop) (contDiff_regZ w α)

/-- `vfB` is `C¹` on `ℝ × ℝ`. -/
theorem contDiff_vfB (w α β : ℝ) : ContDiff ℝ 1 (vfB w α β) := by
  have heq : vfB w α β = fun p ↦ (-β * p.1 * p.2 +
      p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2), regZ w α p) := by
    ext p <;> simp [vfB_apply]
  rw [heq]; exact ContDiff.prodMk (by fun_prop) (contDiff_regZ w α)

/-- `vfC` is `C¹` on `ℝ × ℝ`. -/
theorem contDiff_vfC (w α ξ : ℝ) : ContDiff ℝ 1 (vfC w α ξ) := by
  have heq : vfC w α ξ = fun p ↦ ((1 - p.1) *
      (-ξ * (1 - p.2) + 3 * w * p.1 * (1 - p.2) + α * p.1 * p.2), regZ w α p) := by
    ext p <;> simp [vfC_apply]
  rw [heq]; exact ContDiff.prodMk (by fun_prop) (contDiff_regZ w α)

/-- `vfD` is `C¹` on `ℝ × ℝ`. -/
theorem contDiff_vfD (w α γ : ℝ) : ContDiff ℝ 1 (vfD w α γ) := by
  have heq : vfD w α γ = fun p ↦ (-γ * (1 - p.1) * p.2 +
      p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2), regZ w α p) := by
    ext p <;> simp [vfD_apply]
  rw [heq]; exact ContDiff.prodMk (by fun_prop) (contDiff_regZ w α)

/-- `vfE` is `C¹` on `ℝ × ℝ`. -/
theorem contDiff_vfE (w α δ : ℝ) : ContDiff ℝ 1 (vfE w α δ) := by
  have heq : vfE w α δ = fun p ↦ (p.1 * (1 - p.1) *
      (-δ * (1 - p.2) + 3 * w * (1 - p.2) + α * p.2), regZ w α p) := by
    ext p <;> simp [vfE_apply]
  rw [heq]; exact ContDiff.prodMk (by fun_prop) (contDiff_regZ w α)

/-- `vfF` is `C¹` on `ℝ × ℝ`. -/
theorem contDiff_vfF (w α ν : ℝ) : ContDiff ℝ 1 (vfF w α ν) := by
  have heq : vfF w α ν = fun p ↦ (p.1 * (1 - p.1) *
      (-ν * p.2 + 3 * w * (1 - p.2) + α * p.2), regZ w α p) := by
    ext p <;> simp [vfF_apply]
  rw [heq]; exact ContDiff.prodMk (by fun_prop) (contDiff_regZ w α)

/-- `vfA` is locally Lipschitz on `univ`. -/
theorem locallyLipschitzOn_vfA (w α μ : ℝ) : LocallyLipschitzOn univ (vfA w α μ) :=
  locallyLipschitzOn_of_contDiff (contDiff_vfA w α μ)

/-- `vfB` is locally Lipschitz on `univ`. -/
theorem locallyLipschitzOn_vfB (w α β : ℝ) : LocallyLipschitzOn univ (vfB w α β) :=
  locallyLipschitzOn_of_contDiff (contDiff_vfB w α β)

/-- `vfC` is locally Lipschitz on `univ`. -/
theorem locallyLipschitzOn_vfC (w α ξ : ℝ) : LocallyLipschitzOn univ (vfC w α ξ) :=
  locallyLipschitzOn_of_contDiff (contDiff_vfC w α ξ)

/-- `vfD` is locally Lipschitz on `univ`. -/
theorem locallyLipschitzOn_vfD (w α γ : ℝ) : LocallyLipschitzOn univ (vfD w α γ) :=
  locallyLipschitzOn_of_contDiff (contDiff_vfD w α γ)

/-- `vfE` is locally Lipschitz on `univ`. -/
theorem locallyLipschitzOn_vfE (w α δ : ℝ) : LocallyLipschitzOn univ (vfE w α δ) :=
  locallyLipschitzOn_of_contDiff (contDiff_vfE w α δ)

/-- `vfF` is locally Lipschitz on `univ`. -/
theorem locallyLipschitzOn_vfF (w α ν : ℝ) : LocallyLipschitzOn univ (vfF w α ν) :=
  locallyLipschitzOn_of_contDiff (contDiff_vfF w α ν)

end Papers.arxiv_2604_21770
