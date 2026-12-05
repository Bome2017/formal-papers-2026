module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Ricketson, Jingwei Hu, "An explicit,
   energy-conserving particle-in-cell scheme for relativistic plasmas", arXiv:2605.18542 (v1),
   https://arxiv.org/abs/2605.18542v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2605_18542.Defs
public import Papers.arxiv_2605_18542.Optimization

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Non-Relativistic Limit ($c \to \infty$) of the Energy-Conserving Relativistic PIC Scheme

This module proves the exact algebraic ratios and asymptotic limits as $c \to \infty$
($\mathbf{v}/c \to 0$) establishing that the relativistic kinetic energy and the relativistic
correction factor $\Gamma^n$ of Ricketson and Hu (`arXiv:2605.18542v1`, Section 2.1 and
Section 3.2) reduce to their classical non-relativistic counterparts.

## Main declarations

- `relDelta_div_gamma_sq_sub_one`: Exact identity
  $\delta / ((\gamma^\dagger)^2 - 1) =
  \langle \mathbf{v}^* - \frac{\mathbf{u}^\dagger + \mathbf{u}^n}{\gamma^\dagger + \gamma^n},
  \frac{\mathbf{u}^\dagger - \mathbf{u}^n}{\|\mathbf{u}^\dagger\|^2} \rangle$.
- `relDelta_sq_div_gamma_sq_sub_one`: Exact identity
  $\delta^2 / ((\gamma^\dagger)^2 - 1) =
  \frac{1}{\|\mathbf{u}^\dagger\|^2 c^2}
  \langle \mathbf{v}^* - \frac{\mathbf{u}^\dagger + \mathbf{u}^n}{\gamma^\dagger + \gamma^n},
  \mathbf{u}^\dagger - \mathbf{u}^n \rangle^2$.
- `tendsto_lorentzFactor_velToProper`: $\gamma(\mathbf{u}(c, \mathbf{v})) \to 1$ as
  $c \to \infty$.
- `tendsto_velToProper`: Proper velocity $\mathbf{u}(c, \mathbf{v}) \to \mathbf{v}$ as
  $c \to \infty$.
- `tendsto_relKineticEnergy`: Relativistic specific kinetic energy
  $c^2 (\gamma(\mathbf{u}(c, \mathbf{v})) - 1) \to \frac{1}{2} \|\mathbf{v}\|^2$ as
  $c \to \infty$.
- `tendsto_relDelta_div_gamma_sq_sub_one`: Limit of $\delta / ((\gamma^\dagger)^2 - 1)$ as
  $c \to \infty$.
- `tendsto_relDelta_sq_div_gamma_sq_sub_one`: Vanishing of $\delta^2 / ((\gamma^\dagger)^2 - 1)$
  as $c \to \infty$.
- `tendsto_relGammaFactor_classical`: Main limit theorem showing
  $\Gamma^n \to \Gamma_{\mathrm{classical}}^n$ as $c \to \infty$.

## Source correspondence

- `main.tex`, Section 2.1 (`eq:relenergy` non-relativistic kinetic
  energy limit), Section 2.5 (`eq:classical_gamma`), and Section 3.2 (`Reproducing the
  non-relativistic case`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_18542

open scoped RealInnerProductSpace Topology
open Filter

public section

/-- Exact algebraic ratio for $\delta / ((\gamma^\dagger)^2 - 1)$ in terms of proper
velocities (`main.tex`, Section 3.2). -/
theorem relDelta_div_gamma_sq_sub_one {c : ℝ} (hc : c ≠ 0) {un ustar udag : Vec3}
    (hudag : udag ≠ 0) :
    relDelta c un ustar udag / (lorentzFactor c udag ^ 2 - 1) =
      ⟪properToVel c ustar - (lorentzFactor c udag + lorentzFactor c un)⁻¹ • (udag + un),
        (‖udag‖ ^ 2)⁻¹ • (udag - un)⟫ := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hnorm2 : ‖udag‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hudag)
  have hγ : lorentzFactor c udag ^ 2 - 1 = ‖udag‖ ^ 2 / c ^ 2 := by
    rw [sq_lorentzFactor]; ring
  rw [relDelta_def, hγ, inner_smul_right, inner_smul_right]
  field_simp [hc2, hnorm2]

/-- Exact algebraic ratio for $\delta^2 / ((\gamma^\dagger)^2 - 1)$ showing explicit $c^{-2}$
suppression (`main.tex`, Section 3.2). -/
theorem relDelta_sq_div_gamma_sq_sub_one {c : ℝ} (hc : c ≠ 0) {un ustar udag : Vec3}
    (hudag : udag ≠ 0) :
    relDelta c un ustar udag ^ 2 / (lorentzFactor c udag ^ 2 - 1) =
      (‖udag‖ ^ 2 * c ^ 2)⁻¹ *
        ⟪properToVel c ustar - (lorentzFactor c udag + lorentzFactor c un)⁻¹ • (udag + un),
          udag - un⟫ ^ 2 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hnorm2 : ‖udag‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hudag)
  have hγ : lorentzFactor c udag ^ 2 - 1 = ‖udag‖ ^ 2 / c ^ 2 := by
    rw [sq_lorentzFactor]; ring
  rw [relDelta_def, hγ, inner_smul_right]
  field_simp [hc2, hnorm2]

private lemma tendsto_const_div_sq_atTop (a : ℝ) :
    Tendsto (fun c : ℝ ↦ a / c ^ 2) atTop (nhds 0) := by
  have hpow : Tendsto (fun c : ℝ ↦ c ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  have hinv : Tendsto (fun c : ℝ ↦ (c ^ 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hpow
  simpa [div_eq_mul_inv] using hinv.const_mul a

private lemma tendsto_sqrt_one_sub_norm_sq_div_sq (v : Vec3) :
    Tendsto (fun c : ℝ ↦ Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2)) atTop (nhds 1) := by
  have h0 : Tendsto (fun c : ℝ ↦ 1 - ‖v‖ ^ 2 / c ^ 2) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_sq_atTop (‖v‖ ^ 2))
  rw [sub_zero] at h0
  simpa using h0.sqrt

/-- In the non-relativistic limit $c \to \infty$, the Lorentz factor of $\mathbf{u}(c, \mathbf{v})$
converges to $1$. -/
theorem tendsto_lorentzFactor_velToProper (v : Vec3) :
    Tendsto (fun c : ℝ ↦ lorentzFactor c (velToProper c v)) atTop (nhds 1) := by
  have hev : ∀ᶠ c : ℝ in atTop,
      lorentzFactor c (velToProper c v) = (Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2))⁻¹ := by
    filter_upwards [eventually_gt_atTop (max ‖v‖ 0)] with c hc
    have hcpos : 0 < c := lt_of_le_of_lt (le_max_right _ _) hc
    have hvlt : ‖v‖ < c := lt_of_le_of_lt (le_max_left _ _) hc
    exact lorentzFactor_velToProper hcpos hvlt
  rw [tendsto_congr' hev]
  simpa using (tendsto_sqrt_one_sub_norm_sq_div_sq v).inv₀ one_ne_zero

/-- In the non-relativistic limit $c \to \infty$, the proper velocity
$\mathbf{u}(c, \mathbf{v}) = \mathbf{v} / \sqrt{1 - \|\mathbf{v}\|^2 / c^2}$ converges to
$\mathbf{v}$. -/
theorem tendsto_velToProper (v : Vec3) :
    Tendsto (fun c : ℝ ↦ velToProper c v) atTop (nhds v) := by
  have hinv : Tendsto (fun c : ℝ ↦ (Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2))⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_sqrt_one_sub_norm_sq_div_sq v).inv₀ one_ne_zero
  have hsmul : Tendsto (fun c : ℝ ↦ (Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2))⁻¹ • v)
      atTop (nhds ((1 : ℝ) • v)) :=
    hinv.smul_const v
  rw [one_smul] at hsmul
  simpa [velToProper_def] using hsmul

/-- Non-relativistic kinetic energy limit (`main.tex`, Section 2.1):
$c^2 (\gamma(\mathbf{u}(c, \mathbf{v})) - 1) \to \frac{1}{2} \|\mathbf{v}\|^2$ as $c \to \infty$. -/
theorem tendsto_relKineticEnergy (v : Vec3) :
    Tendsto (fun c : ℝ ↦ c ^ 2 * (lorentzFactor c (velToProper c v) - 1))
      atTop (nhds ((1 / 2 : ℝ) * ‖v‖ ^ 2)) := by
  have hev : ∀ᶠ c : ℝ in atTop,
      c ^ 2 * (lorentzFactor c (velToProper c v) - 1) =
        ‖velToProper c v‖ ^ 2 / (lorentzFactor c (velToProper c v) + 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    exact c_sq_mul_lorentzFactor_sub_one (ne_of_gt hc) (velToProper c v)
  rw [tendsto_congr' hev]
  have hnum : Tendsto (fun c : ℝ ↦ ‖velToProper c v‖ ^ 2) atTop (nhds (‖v‖ ^ 2)) :=
    (tendsto_velToProper v).norm.pow 2
  have hden : Tendsto (fun c : ℝ ↦ lorentzFactor c (velToProper c v) + 1)
      atTop (nhds (1 + 1)) :=
    (tendsto_lorentzFactor_velToProper v).add tendsto_const_nhds
  have hdiv : Tendsto
      (fun c : ℝ ↦ ‖velToProper c v‖ ^ 2 / (lorentzFactor c (velToProper c v) + 1))
      atTop (nhds (‖v‖ ^ 2 / (1 + 1))) :=
    hnum.div hden (by norm_num)
  have hlim : ‖v‖ ^ 2 / (1 + 1) = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by ring
  rwa [hlim] at hdiv

private lemma velToProper_ne_zero {c : ℝ} (hc : 0 < c) {v : Vec3} (hv : ‖v‖ < c)
    (hv0 : v ≠ 0) : velToProper c v ≠ 0 := by
  rw [velToProper_def]
  have hsub : 0 < 1 - ‖v‖ ^ 2 / c ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hc)]
    nlinarith [norm_nonneg v]
  exact smul_ne_zero (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hsub))) hv0

private lemma tendsto_relLinearCombo (vn vstar vdag : Vec3) :
    Tendsto
      (fun c : ℝ ↦
        properToVel c (velToProper c vstar) -
          (lorentzFactor c (velToProper c vdag) + lorentzFactor c (velToProper c vn))⁻¹ •
            (velToProper c vdag + velToProper c vn))
      atTop (nhds (vstar - ((1 : ℝ) / 2) • (vdag + vn))) := by
  have hev : ∀ᶠ c : ℝ in atTop,
      properToVel c (velToProper c vstar) -
          (lorentzFactor c (velToProper c vdag) + lorentzFactor c (velToProper c vn))⁻¹ •
            (velToProper c vdag + velToProper c vn) =
        vstar -
          (lorentzFactor c (velToProper c vdag) + lorentzFactor c (velToProper c vn))⁻¹ •
            (velToProper c vdag + velToProper c vn) := by
    filter_upwards [eventually_gt_atTop (max ‖vstar‖ 0)] with c hc
    have hcpos : 0 < c := lt_of_le_of_lt (le_max_right _ _) hc
    have hvlt : ‖vstar‖ < c := lt_of_le_of_lt (le_max_left _ _) hc
    rw [properToVel_velToProper hcpos hvlt]
  rw [tendsto_congr' hev]
  have hγsum : Tendsto
      (fun c : ℝ ↦
        (lorentzFactor c (velToProper c vdag) + lorentzFactor c (velToProper c vn))⁻¹)
      atTop (nhds ((1 + 1)⁻¹)) :=
    ((tendsto_lorentzFactor_velToProper vdag).add
      (tendsto_lorentzFactor_velToProper vn)).inv₀ (by norm_num)
  have husum : Tendsto (fun c : ℝ ↦ velToProper c vdag + velToProper c vn)
      atTop (nhds (vdag + vn)) :=
    (tendsto_velToProper vdag).add (tendsto_velToProper vn)
  have hhalf : ((1 + 1 : ℝ)⁻¹) = (1 : ℝ) / 2 := by norm_num
  simpa [hhalf] using (tendsto_const_nhds (x := vstar)).sub (hγsum.smul husum)

/-- Non-relativistic limit of $\delta / ((\gamma^\dagger)^2 - 1)$ (`main.tex`, Section 3.2). -/
theorem tendsto_relDelta_div_gamma_sq_sub_one (vn vstar vdag : Vec3) (hvdag : vdag ≠ 0) :
    Tendsto
      (fun c : ℝ ↦
        relDelta c (velToProper c vn) (velToProper c vstar) (velToProper c vdag) /
          (lorentzFactor c (velToProper c vdag) ^ 2 - 1))
      atTop
      (nhds (⟪vstar - ((1 : ℝ) / 2) • (vdag + vn), vdag - vn⟫ / ‖vdag‖ ^ 2)) := by
  have hev : ∀ᶠ c : ℝ in atTop,
      relDelta c (velToProper c vn) (velToProper c vstar) (velToProper c vdag) /
          (lorentzFactor c (velToProper c vdag) ^ 2 - 1) =
        ⟪properToVel c (velToProper c vstar) -
            (lorentzFactor c (velToProper c vdag) + lorentzFactor c (velToProper c vn))⁻¹ •
              (velToProper c vdag + velToProper c vn),
          (‖velToProper c vdag‖ ^ 2)⁻¹ • (velToProper c vdag - velToProper c vn)⟫ := by
    filter_upwards [eventually_gt_atTop (max ‖vdag‖ 0)] with c hc
    have hcpos : 0 < c := lt_of_le_of_lt (le_max_right _ _) hc
    have hvlt : ‖vdag‖ < c := lt_of_le_of_lt (le_max_left _ _) hc
    exact relDelta_div_gamma_sq_sub_one (ne_of_gt hcpos)
      (velToProper_ne_zero hcpos hvlt hvdag)
  rw [tendsto_congr' hev]
  have hnorm2 : Tendsto (fun c : ℝ ↦ (‖velToProper c vdag‖ ^ 2)⁻¹)
      atTop (nhds ((‖vdag‖ ^ 2)⁻¹)) :=
    ((tendsto_velToProper vdag).norm.pow 2).inv₀
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hvdag))
  have hudiff : Tendsto (fun c : ℝ ↦ velToProper c vdag - velToProper c vn)
      atTop (nhds (vdag - vn)) :=
    (tendsto_velToProper vdag).sub (tendsto_velToProper vn)
  have hinner : Tendsto
      (fun c : ℝ ↦
        ⟪properToVel c (velToProper c vstar) -
            (lorentzFactor c (velToProper c vdag) + lorentzFactor c (velToProper c vn))⁻¹ •
              (velToProper c vdag + velToProper c vn),
          (‖velToProper c vdag‖ ^ 2)⁻¹ • (velToProper c vdag - velToProper c vn)⟫)
      atTop
      (nhds ⟪vstar - ((1 : ℝ) / 2) • (vdag + vn), (‖vdag‖ ^ 2)⁻¹ • (vdag - vn)⟫) :=
    (tendsto_relLinearCombo vn vstar vdag).inner (hnorm2.smul hudiff)
  have hrew : ⟪vstar - ((1 : ℝ) / 2) • (vdag + vn), (‖vdag‖ ^ 2)⁻¹ • (vdag - vn)⟫ =
      ⟪vstar - ((1 : ℝ) / 2) • (vdag + vn), vdag - vn⟫ / ‖vdag‖ ^ 2 := by
    rw [inner_smul_right]; ring
  rwa [hrew] at hinner

/-- Non-relativistic vanishing of $\delta^2 / ((\gamma^\dagger)^2 - 1)$ (`main.tex`,
Section 3.2). -/
theorem tendsto_relDelta_sq_div_gamma_sq_sub_one (vn vstar vdag : Vec3) (hvdag : vdag ≠ 0) :
    Tendsto
      (fun c : ℝ ↦
        relDelta c (velToProper c vn) (velToProper c vstar) (velToProper c vdag) ^ 2 /
          (lorentzFactor c (velToProper c vdag) ^ 2 - 1))
      atTop (nhds 0) := by
  have hev : ∀ᶠ c : ℝ in atTop,
      relDelta c (velToProper c vn) (velToProper c vstar) (velToProper c vdag) ^ 2 /
          (lorentzFactor c (velToProper c vdag) ^ 2 - 1) =
        (‖velToProper c vdag‖ ^ 2 * c ^ 2)⁻¹ *
          ⟪properToVel c (velToProper c vstar) -
              (lorentzFactor c (velToProper c vdag) + lorentzFactor c (velToProper c vn))⁻¹ •
                (velToProper c vdag + velToProper c vn),
            velToProper c vdag - velToProper c vn⟫ ^ 2 := by
    filter_upwards [eventually_gt_atTop (max ‖vdag‖ 0)] with c hc
    have hcpos : 0 < c := lt_of_le_of_lt (le_max_right _ _) hc
    have hvlt : ‖vdag‖ < c := lt_of_le_of_lt (le_max_left _ _) hc
    exact relDelta_sq_div_gamma_sq_sub_one (ne_of_gt hcpos)
      (velToProper_ne_zero hcpos hvlt hvdag)
  rw [tendsto_congr' hev]
  have hnorm2 : Tendsto (fun c : ℝ ↦ ‖velToProper c vdag‖ ^ 2) atTop (nhds (‖vdag‖ ^ 2)) :=
    (tendsto_velToProper vdag).norm.pow 2
  have hc2 : Tendsto (fun c : ℝ ↦ c ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  have hprod : Tendsto (fun c : ℝ ↦ ‖velToProper c vdag‖ ^ 2 * c ^ 2) atTop atTop :=
    hnorm2.pos_mul_atTop (sq_pos_of_pos (norm_pos_iff.mpr hvdag)) hc2
  have hinv : Tendsto (fun c : ℝ ↦ (‖velToProper c vdag‖ ^ 2 * c ^ 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hprod
  have hinner2 : Tendsto
      (fun c : ℝ ↦
        ⟪properToVel c (velToProper c vstar) -
            (lorentzFactor c (velToProper c vdag) + lorentzFactor c (velToProper c vn))⁻¹ •
              (velToProper c vdag + velToProper c vn),
          velToProper c vdag - velToProper c vn⟫ ^ 2)
      atTop (nhds (⟪vstar - ((1 : ℝ) / 2) • (vdag + vn), vdag - vn⟫ ^ 2)) :=
    ((tendsto_relLinearCombo vn vstar vdag).inner
      ((tendsto_velToProper vdag).sub (tendsto_velToProper vn))).pow 2
  simpa using hinv.mul hinner2

private lemma relGammaFactor_eq_sqrt_delta {c : ℝ} (hc : 0 < c) {un ustar udag : Vec3}
    (hudag : udag ≠ 0) :
    relGammaFactor c un ustar udag =
      Real.sqrt (1 +
        2 * (relDelta c un ustar udag / (lorentzFactor c udag ^ 2 - 1)) *
          lorentzFactor c udag +
        relDelta c un ustar udag ^ 2 / (lorentzFactor c udag ^ 2 - 1)) := by
  rw [relGammaFactor_eq_alt hc hudag, relGammaFactorAlt_def]
  congr 1
  ring

/-- Main non-relativistic limit theorem (`main.tex`, Section 3.2): as $c \to \infty$
($\mathbf{v}/c \to 0$), the relativistic velocity correction factor $\Gamma^n$ converges to the
classical non-relativistic correction factor $\Gamma_{\mathrm{classical}}^n$. -/
theorem tendsto_relGammaFactor_classical (vn vstar vdag : Vec3) (hvdag : vdag ≠ 0) :
    Tendsto
      (fun c : ℝ ↦
        relGammaFactor c (velToProper c vn) (velToProper c vstar) (velToProper c vdag))
      atTop (nhds (classicalGammaFactor vn vstar vdag)) := by
  have hev : ∀ᶠ c : ℝ in atTop,
      relGammaFactor c (velToProper c vn) (velToProper c vstar) (velToProper c vdag) =
        Real.sqrt (1 +
          2 *
            (relDelta c (velToProper c vn) (velToProper c vstar) (velToProper c vdag) /
              (lorentzFactor c (velToProper c vdag) ^ 2 - 1)) *
            lorentzFactor c (velToProper c vdag) +
          relDelta c (velToProper c vn) (velToProper c vstar) (velToProper c vdag) ^ 2 /
            (lorentzFactor c (velToProper c vdag) ^ 2 - 1)) := by
    filter_upwards [eventually_gt_atTop (max ‖vdag‖ 0)] with c hc
    have hcpos : 0 < c := lt_of_le_of_lt (le_max_right _ _) hc
    have hvlt : ‖vdag‖ < c := lt_of_le_of_lt (le_max_left _ _) hc
    exact relGammaFactor_eq_sqrt_delta hcpos (velToProper_ne_zero hcpos hvlt hvdag)
  rw [tendsto_congr' hev]
  have h1 := tendsto_relDelta_div_gamma_sq_sub_one vn vstar vdag hvdag
  have h2 := tendsto_lorentzFactor_velToProper vdag
  have h3 := tendsto_relDelta_sq_div_gamma_sq_sub_one vn vstar vdag hvdag
  have hrad : Tendsto
      (fun c : ℝ ↦
        1 +
          2 *
            (relDelta c (velToProper c vn) (velToProper c vstar) (velToProper c vdag) /
              (lorentzFactor c (velToProper c vdag) ^ 2 - 1)) *
            lorentzFactor c (velToProper c vdag) +
          relDelta c (velToProper c vn) (velToProper c vstar) (velToProper c vdag) ^ 2 /
            (lorentzFactor c (velToProper c vdag) ^ 2 - 1))
      atTop
      (nhds (1 + 2 * (⟪vstar - ((1 : ℝ) / 2) • (vdag + vn), vdag - vn⟫ / ‖vdag‖ ^ 2) * 1 +
        0)) :=
    ((tendsto_const_nhds.add ((h1.const_mul 2).mul h2)).add h3)
  have hrad_simp :
      1 + 2 * (⟪vstar - ((1 : ℝ) / 2) • (vdag + vn), vdag - vn⟫ / ‖vdag‖ ^ 2) * 1 + 0 =
        1 + 2 * ⟪vstar - ((1 : ℝ) / 2) • (vdag + vn), vdag - vn⟫ / ‖vdag‖ ^ 2 := by
    ring
  rw [hrad_simp] at hrad
  rw [classicalGammaFactor_def]
  exact hrad.sqrt

end

end Papers.arxiv_2605_18542
