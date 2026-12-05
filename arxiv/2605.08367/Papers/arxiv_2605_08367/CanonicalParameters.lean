module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Maksimović, Velichka Milousheva,
   "Canonical parameters on marginally trapped surfaces in the Minkowski 4-space",
   arXiv:2605.08367 (v1), https://arxiv.org/abs/2605.08367. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08367.BasicSystem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Canonical Principal Parameters on Marginally Trapped Surfaces

This module formalizes Section 3 (lines 216–402) of Miroslav Maksimović and Velichka Milousheva,
*"Canonical parameters on marginally trapped surfaces in the Minkowski 4-space"*
(`arXiv:2605.08367v1`), under standard Lean axioms on top of
`Papers.arxiv_2605_08367.BasicSystem`:

1. Logarithmic expressions for $\beta_1, \beta_2$ (`\eqref{eq:beta}`) and the linear system
   (`\eqref{eq:mainsystem}`, `\eqref{eq:mainsystemb}`) for $(\ln \sqrt{E})_v$ and
   $(\ln \sqrt{G})_u$.
2. Standalone definitions and smoothness of $\phi_1, \phi_2, \phi_3, \phi_4$
   (`\eqref{eq:functions}`), together with the solved metric-derivative systems
   (`\eqref{eq:3.3-v2}`) on marginally trapped surfaces of general type.
3. Canonical integrands `canonAlpha`, `canonBeta`, independence of the integrating-factor products
   (Lemma 3.1), scaling functions `canonPhi`, `canonPsi`
   (`\eqref{eq:phi-psi}`), and `IsCanonicalPrincipalParamOn` (Definition 3.2).
4. General separated smooth reparametrization laws (`f' ≠ 0, g' ≠ 0`) for principal parameters,
   general type, metric scales, `canonAlpha`/`canonBeta`, `\eqref{eq:3.6}`, and
   `canonPhi`/`canonPsi`.
5. Local existence of canonical principal parameters
   (`exists_canonicalPrincipalParam_of_isPrincipalParamOn`, Theorem 3.2).

## Main declarations

- `Papers.arxiv_2605_08367.IsPrincipalParamOn.geomBeta1_eq_inv_sqrt_mul_log`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.geomBeta2_eq_inv_sqrt_mul_log`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.mainSystem_eq1`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.mainSystem_eq2`
- `Papers.arxiv_2605_08367.phi1`..`phi4`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.partialV_log_sqrt_firstFundE_eq`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.partialU_log_sqrt_firstFundG_eq`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.partialV_sqrt_firstFundE_eq_phi`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.partialU_sqrt_firstFundG_eq_phi`
- `Papers.arxiv_2605_08367.canonAlpha`, `Papers.arxiv_2605_08367.canonBeta`,
  `Papers.arxiv_2605_08367.lemma_constantFunctions_E`,
  `Papers.arxiv_2605_08367.lemma_constantFunctions_G`,
  `Papers.arxiv_2605_08367.canonPhi`, `Papers.arxiv_2605_08367.canonPsi`,
  `Papers.arxiv_2605_08367.IsCanonicalPrincipalParamOn`
- `Papers.arxiv_2605_08367.IsSmoothDiffeoOn1D`,
  `Papers.arxiv_2605_08367.isPrincipalParamOn_reparam`,
  `Papers.arxiv_2605_08367.isGeneralTypeOn_reparam`,
  `Papers.arxiv_2605_08367.canonPhi_reparam`, `Papers.arxiv_2605_08367.canonPsi_reparam`,
  `Papers.arxiv_2605_08367.exists_canonicalPrincipalParam_of_isPrincipalParamOn`

## Source correspondence

- `canpmts.tex`, Section 3 (lines 216–402):
  - `\eqref{eq:beta}` (lines 219–231): `geomBeta1_eq_inv_sqrt_mul_log`,
    `geomBeta2_eq_inv_sqrt_mul_log`
  - `\eqref{eq:mainsystem}`–`\eqref{eq:mainsystemb}` (lines 233–241):
    `mainSystem_eq1`, `mainSystem_eq2`
  - `\eqref{eq:3.3-v2}` and `\eqref{eq:functions}` (lines 242–273): `phi1`–`phi4`,
    `partialV_sqrt_firstFundE_eq_phi`, `partialU_sqrt_firstFundG_eq_phi`,
    `partialV_log_sqrt_firstFundE_eq`, `partialU_log_sqrt_firstFundG_eq`
  - Lemma 3.1 `\label{lemma:ConstantFunctions}` (lines 286–289): `lemma_constantFunctions_E`,
    `lemma_constantFunctions_G`
  - `\eqref{eq:phi-psi}` and Definition 3.2 `\label{D:def-can}` (lines 292–312): `canonPhi`,
    `canonPsi`, `IsCanonicalPrincipalParamOn`
  - `\eqref{eq:3.6}` and Theorem 3.2 `\label{eq:ExistenceCanonicalParameters}` (lines 318–402):
    `exp_integral_reparam_E`, `canonPhi_reparam`, `canonPsi_reparam`,
    `exists_canonicalPrincipalParam_of_isPrincipalParamOn`

## Formalization Notes

None in Section 3 (lines 216–402).
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2605_08367

section BetaAndMainSystem

private lemma partialU_log_abs_geomMu {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU (fun q ↦ Real.log |geomMu z q|) p = partialU (geomMu z) p / geomMu z p := by
  simp only [Real.log_abs]
  exact partialU_log (differentiableAt_sliceU_of_contDiffOn
    hz.isMarginallyTrappedOn.contDiffOn_geomMu hz.isSpacelikeSurfaceOn.isOpen hp)
    (hz.geomMu_ne_zero hp)

private lemma partialV_log_abs_geomMu {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (fun q ↦ Real.log |geomMu z q|) p = partialV (geomMu z) p / geomMu z p := by
  simp only [Real.log_abs]
  exact partialV_log (differentiableAt_sliceV_of_contDiffOn
    hz.isMarginallyTrappedOn.contDiffOn_geomMu hz.isSpacelikeSurfaceOn.isOpen hp)
    (hz.geomMu_ne_zero hp)

/-- Logarithmic formula
$\beta_1 = (\sqrt{E})^{-1}(\ln|\mu|)_u + 2(\sqrt{E})^{-1}(\ln\sqrt{G})_u$ (`\eqref{eq:beta}`). -/
theorem IsPrincipalParamOn.geomBeta1_eq_inv_sqrt_mul_log {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    geomBeta1 z p =
      (Real.sqrt (firstFundE z p))⁻¹ * partialU (fun q ↦ Real.log |geomMu z q|) p +
        2 * (Real.sqrt (firstFundE z p))⁻¹ *
          partialU (fun q ↦ Real.log (Real.sqrt (firstFundG z q))) p := by
  have hsys := (satisfiesBasicSystemOn_of_isPrincipalParamOn hz p hp).1
  rw [hz.geomGamma2_eq_neg_inv_sqrt_mul_partialU_log_sqrt hp] at hsys
  have hmu := hz.geomMu_ne_zero hp
  have hEs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundE_pos hp)).ne'
  rw [partialU_log_abs_geomMu hz hp]
  apply mul_left_cancel₀ hmu
  have h1 : geomMu z p * geomBeta1 z p = partialU (geomMu z) p / Real.sqrt (firstFundE z p) +
      2 * geomMu z p * (Real.sqrt (firstFundE z p))⁻¹ *
        partialU (fun q ↦ Real.log (Real.sqrt (firstFundG z q))) p := by linarith
  rw [h1]; field_simp [hmu, hEs]

/-- Logarithmic formula
$\beta_2 = (\sqrt{G})^{-1}(\ln|\mu|)_v + 2(\sqrt{G})^{-1}(\ln\sqrt{E})_v$ (`\eqref{eq:beta}`). -/
theorem IsPrincipalParamOn.geomBeta2_eq_inv_sqrt_mul_log {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    geomBeta2 z p =
      (Real.sqrt (firstFundG z p))⁻¹ * partialV (fun q ↦ Real.log |geomMu z q|) p +
        2 * (Real.sqrt (firstFundG z p))⁻¹ *
          partialV (fun q ↦ Real.log (Real.sqrt (firstFundE z q))) p := by
  have hsys := (satisfiesBasicSystemOn_of_isPrincipalParamOn hz p hp).2.1
  rw [hz.geomGamma1_eq_neg_inv_sqrt_mul_partialV_log_sqrt hp] at hsys
  have hmu := hz.geomMu_ne_zero hp
  have hGs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundG_pos hp)).ne'
  rw [partialV_log_abs_geomMu hz hp]
  apply mul_left_cancel₀ hmu
  have h1 : geomMu z p * geomBeta2 z p = partialV (geomMu z) p / Real.sqrt (firstFundG z p) +
      2 * geomMu z p * (Real.sqrt (firstFundG z p))⁻¹ *
        partialV (fun q ↦ Real.log (Real.sqrt (firstFundE z q))) p := by linarith
  rw [h1]; field_simp [hmu, hGs]

/-- First equation of the linear system (`\eqref{eq:mainsystem}`) for $(\ln \sqrt{E})_v$ and
$(\ln \sqrt{G})_u$ under principal parameters. -/
theorem IsPrincipalParamOn.mainSystem_eq1 {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    2 * (2 * geomNu z p + 1) *
        (partialV (fun q ↦ Real.log (Real.sqrt (firstFundE z q))) p /
          Real.sqrt (firstFundG z p)) -
      4 * geomLambda z p *
        (partialU (fun q ↦ Real.log (Real.sqrt (firstFundG z q))) p /
          Real.sqrt (firstFundE z p)) =
      partialU (geomLambda z) p / Real.sqrt (firstFundE z p) -
        partialV (geomNu z) p / Real.sqrt (firstFundG z p) +
        geomLambda z p * partialU (fun q ↦ Real.log |geomMu z q|) p /
          Real.sqrt (firstFundE z p) -
        (1 + geomNu z p) * partialV (fun q ↦ Real.log |geomMu z q|) p /
          Real.sqrt (firstFundG z p) := by
  have h4 := (satisfiesBasicSystemOn_of_isPrincipalParamOn hz p hp).2.2.2.1
  rw [hz.geomGamma1_eq_neg_inv_sqrt_mul_partialV_log_sqrt hp,
    hz.geomGamma2_eq_neg_inv_sqrt_mul_partialU_log_sqrt hp,
    hz.geomBeta1_eq_inv_sqrt_mul_log hp, hz.geomBeta2_eq_inv_sqrt_mul_log hp] at h4
  have hEs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundE_pos hp)).ne'
  have hGs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundG_pos hp)).ne'
  field_simp [hEs, hGs] at h4 ⊢; linarith

/-- Second equation of the linear system (`\eqref{eq:mainsystemb}`) for $(\ln \sqrt{E})_v$ and
$(\ln \sqrt{G})_u$ under principal parameters. -/
theorem IsPrincipalParamOn.mainSystem_eq2 {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    -4 * geomLambda z p *
        (partialV (fun q ↦ Real.log (Real.sqrt (firstFundE z q))) p /
          Real.sqrt (firstFundG z p)) -
      2 * (2 * geomNu z p - 1) *
        (partialU (fun q ↦ Real.log (Real.sqrt (firstFundG z q))) p /
          Real.sqrt (firstFundE z p)) =
      partialU (geomNu z) p / Real.sqrt (firstFundE z p) +
        partialV (geomLambda z) p / Real.sqrt (firstFundG z p) -
        (1 - geomNu z p) * partialU (fun q ↦ Real.log |geomMu z q|) p /
          Real.sqrt (firstFundE z p) +
        geomLambda z p * partialV (fun q ↦ Real.log |geomMu z q|) p /
          Real.sqrt (firstFundG z p) := by
  have h5 := (satisfiesBasicSystemOn_of_isPrincipalParamOn hz p hp).2.2.2.2.1
  rw [hz.geomGamma1_eq_neg_inv_sqrt_mul_partialV_log_sqrt hp,
    hz.geomGamma2_eq_neg_inv_sqrt_mul_partialU_log_sqrt hp,
    hz.geomBeta1_eq_inv_sqrt_mul_log hp, hz.geomBeta2_eq_inv_sqrt_mul_log hp] at h5
  have hEs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundE_pos hp)).ne'
  have hGs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundG_pos hp)).ne'
  field_simp [hEs, hGs] at h5 ⊢; linarith

end BetaAndMainSystem

section PhiFunctionsAndSystem

/-- First coefficient function $\phi_1(\nu, \lambda, \mu)$ of `\eqref{eq:functions}`. -/
noncomputable def phi1 (ν lam μ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(μ p * partialV (fun q ↦ lam q ^ 2 + ν q ^ 2 - ν q) p +
      (2 * (lam p ^ 2 + ν p ^ 2) + ν p - 1) * partialV μ p) /
    (2 * μ p * (4 * ν p ^ 2 + 4 * lam p ^ 2 - 1))
/-- Second coefficient function $\phi_2(\nu, \lambda, \mu)$ of `\eqref{eq:functions}`. -/
noncomputable def phi2 (ν lam μ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 * μ p * (partialU lam p * ν p - lam p * partialU ν p) +
      lam p * partialU μ p - partialU lam p * μ p) /
    (2 * μ p * (4 * ν p ^ 2 + 4 * lam p ^ 2 - 1))
/-- Third coefficient function $\phi_3(\nu, \lambda, \mu)$ of `\eqref{eq:functions}`. -/
noncomputable def phi3 (ν lam μ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 * μ p * (lam p * partialV ν p - partialV lam p * ν p) +
      lam p * partialV μ p - partialV lam p * μ p) /
    (2 * μ p * (4 * ν p ^ 2 + 4 * lam p ^ 2 - 1))
/-- Fourth coefficient function $\phi_4(\nu, \lambda, \mu)$ of `\eqref{eq:functions}`. -/
noncomputable def phi4 (ν lam μ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(μ p * partialU (fun q ↦ lam q ^ 2 + ν q ^ 2 + ν q) p +
      (2 * (lam p ^ 2 + ν p ^ 2) - ν p - 1) * partialU μ p) /
    (2 * μ p * (4 * ν p ^ 2 + 4 * lam p ^ 2 - 1))

/-- Definitional unfolding of `phi1`. -/
theorem phi1_def (ν lam μ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    phi1 ν lam μ p =
      -(μ p * partialV (fun q ↦ lam q ^ 2 + ν q ^ 2 - ν q) p +
          (2 * (lam p ^ 2 + ν p ^ 2) + ν p - 1) * partialV μ p) /
        (2 * μ p * (4 * ν p ^ 2 + 4 * lam p ^ 2 - 1)) := by rfl
/-- Definitional unfolding of `phi2`. -/
theorem phi2_def (ν lam μ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    phi2 ν lam μ p =
      (2 * μ p * (partialU lam p * ν p - lam p * partialU ν p) +
          lam p * partialU μ p - partialU lam p * μ p) /
        (2 * μ p * (4 * ν p ^ 2 + 4 * lam p ^ 2 - 1)) := by rfl
/-- Definitional unfolding of `phi3`. -/
theorem phi3_def (ν lam μ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    phi3 ν lam μ p =
      (2 * μ p * (lam p * partialV ν p - partialV lam p * ν p) +
          lam p * partialV μ p - partialV lam p * μ p) /
        (2 * μ p * (4 * ν p ^ 2 + 4 * lam p ^ 2 - 1)) := by rfl
/-- Definitional unfolding of `phi4`. -/
theorem phi4_def (ν lam μ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    phi4 ν lam μ p =
      -(μ p * partialU (fun q ↦ lam q ^ 2 + ν q ^ 2 + ν q) p +
          (2 * (lam p ^ 2 + ν p ^ 2) - ν p - 1) * partialU μ p) /
        (2 * μ p * (4 * ν p ^ 2 + 4 * lam p ^ 2 - 1)) := by rfl

private lemma contDiffOn_phi_denom {ν lam μ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hν : ContDiffOn ℝ ∞ ν D) (hlam : ContDiffOn ℝ ∞ lam D) (hμ : ContDiffOn ℝ ∞ μ D) :
    ContDiffOn ℝ ∞ (fun p ↦ 2 * μ p * (4 * ν p ^ 2 + 4 * lam p ^ 2 - 1)) D :=
  ((contDiffOn_const (c := (2 : ℝ))).mul hμ).mul
    ((((contDiffOn_const (c := (4 : ℝ))).mul (hν.pow 2)).add
      ((contDiffOn_const (c := (4 : ℝ))).mul (hlam.pow 2))).sub contDiffOn_const)

private lemma phi_denom_ne_zero {ν lam μ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hμ : μ p ≠ 0) (hden : 4 * ν p ^ 2 + 4 * lam p ^ 2 - 1 ≠ 0) :
    2 * μ p * (4 * ν p ^ 2 + 4 * lam p ^ 2 - 1) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero hμ) hden

/-- Smoothness of `phi1 ν lam μ` on an open domain `D` where `μ ≠ 0` and
$4\nu^2 + 4\lambda^2 - 1 \neq 0$. -/
theorem contDiffOn_phi1 {ν lam μ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hν : ContDiffOn ℝ ∞ ν D) (hlam : ContDiffOn ℝ ∞ lam D) (hμ : ContDiffOn ℝ ∞ μ D)
    (hμ_ne : ∀ p ∈ D, μ p ≠ 0) (hden : ∀ p ∈ D, 4 * ν p ^ 2 + 4 * lam p ^ 2 - 1 ≠ 0) :
    ContDiffOn ℝ ∞ (phi1 ν lam μ) D :=
  (((hμ.mul (ContDiffOn.partialV (((hlam.pow 2).add (hν.pow 2)).sub hν) hD)).add
    (((((contDiffOn_const (c := (2 : ℝ))).mul ((hlam.pow 2).add (hν.pow 2))).add hν).sub
      contDiffOn_const).mul (ContDiffOn.partialV hμ hD))).neg.div
    (contDiffOn_phi_denom hν hlam hμ)
    fun p hp ↦ phi_denom_ne_zero (hμ_ne p hp) (hden p hp)).congr fun _ _ ↦ by rfl

/-- Smoothness of `phi2 ν lam μ` on an open domain `D` where `μ ≠ 0` and
$4\nu^2 + 4\lambda^2 - 1 \neq 0$. -/
theorem contDiffOn_phi2 {ν lam μ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hν : ContDiffOn ℝ ∞ ν D) (hlam : ContDiffOn ℝ ∞ lam D) (hμ : ContDiffOn ℝ ∞ μ D)
    (hμ_ne : ∀ p ∈ D, μ p ≠ 0) (hden : ∀ p ∈ D, 4 * ν p ^ 2 + 4 * lam p ^ 2 - 1 ≠ 0) :
    ContDiffOn ℝ ∞ (phi2 ν lam μ) D :=
  ((((((contDiffOn_const (c := (2 : ℝ))).mul hμ).mul
    (((ContDiffOn.partialU hlam hD).mul hν).sub (hlam.mul (ContDiffOn.partialU hν hD)))).add
    (hlam.mul (ContDiffOn.partialU hμ hD))).sub ((ContDiffOn.partialU hlam hD).mul hμ)).div
    (contDiffOn_phi_denom hν hlam hμ)
    fun p hp ↦ phi_denom_ne_zero (hμ_ne p hp) (hden p hp)).congr fun _ _ ↦ by rfl

/-- Smoothness of `phi3 ν lam μ` on an open domain `D` where `μ ≠ 0` and
$4\nu^2 + 4\lambda^2 - 1 \neq 0$. -/
theorem contDiffOn_phi3 {ν lam μ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hν : ContDiffOn ℝ ∞ ν D) (hlam : ContDiffOn ℝ ∞ lam D) (hμ : ContDiffOn ℝ ∞ μ D)
    (hμ_ne : ∀ p ∈ D, μ p ≠ 0) (hden : ∀ p ∈ D, 4 * ν p ^ 2 + 4 * lam p ^ 2 - 1 ≠ 0) :
    ContDiffOn ℝ ∞ (phi3 ν lam μ) D :=
  ((((((contDiffOn_const (c := (2 : ℝ))).mul hμ).mul
    ((hlam.mul (ContDiffOn.partialV hν hD)).sub ((ContDiffOn.partialV hlam hD).mul hν))).add
    (hlam.mul (ContDiffOn.partialV hμ hD))).sub ((ContDiffOn.partialV hlam hD).mul hμ)).div
    (contDiffOn_phi_denom hν hlam hμ)
    fun p hp ↦ phi_denom_ne_zero (hμ_ne p hp) (hden p hp)).congr fun _ _ ↦ by rfl

/-- Smoothness of `phi4 ν lam μ` on an open domain `D` where `μ ≠ 0` and
$4\nu^2 + 4\lambda^2 - 1 \neq 0$. -/
theorem contDiffOn_phi4 {ν lam μ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hν : ContDiffOn ℝ ∞ ν D) (hlam : ContDiffOn ℝ ∞ lam D) (hμ : ContDiffOn ℝ ∞ μ D)
    (hμ_ne : ∀ p ∈ D, μ p ≠ 0) (hden : ∀ p ∈ D, 4 * ν p ^ 2 + 4 * lam p ^ 2 - 1 ≠ 0) :
    ContDiffOn ℝ ∞ (phi4 ν lam μ) D :=
  (((hμ.mul (ContDiffOn.partialU (((hlam.pow 2).add (hν.pow 2)).add hν) hD)).add
    (((((contDiffOn_const (c := (2 : ℝ))).mul ((hlam.pow 2).add (hν.pow 2))).sub hν).sub
      contDiffOn_const).mul (ContDiffOn.partialU hμ hD))).neg.div
    (contDiffOn_phi_denom hν hlam hμ)
    fun p hp ↦ phi_denom_ne_zero (hμ_ne p hp) (hden p hp)).congr fun _ _ ↦ by rfl

private lemma partialV_sq_add_sq_sub {ν lam : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hν : ContDiffOn ℝ ∞ ν D) (hlam : ContDiffOn ℝ ∞ lam D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (fun q ↦ lam q ^ 2 + ν q ^ 2 - ν q) p =
      2 * lam p * partialV lam p + 2 * ν p * partialV ν p - partialV ν p := by
  have hd := (((hasDerivAt_partialV_of_contDiffOn hlam hD hp).pow 2).add
    ((hasDerivAt_partialV_of_contDiffOn hν hD hp).pow 2)).sub
    (hasDerivAt_partialV_of_contDiffOn hν hD hp)
  have hEq := HasDerivAt.partialV_eq (f := fun q ↦ lam q ^ 2 + ν q ^ 2 - ν q) hd
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hEq
  linarith

private lemma partialU_sq_add_sq_add {ν lam : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hν : ContDiffOn ℝ ∞ ν D) (hlam : ContDiffOn ℝ ∞ lam D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU (fun q ↦ lam q ^ 2 + ν q ^ 2 + ν q) p =
      2 * lam p * partialU lam p + 2 * ν p * partialU ν p + partialU ν p := by
  have hd := (((hasDerivAt_partialU_of_contDiffOn hlam hD hp).pow 2).add
    ((hasDerivAt_partialU_of_contDiffOn hν hD hp).pow 2)).add
    (hasDerivAt_partialU_of_contDiffOn hν hD hp)
  have hEq := HasDerivAt.partialU_eq (f := fun q ↦ lam q ^ 2 + ν q ^ 2 + ν q) hd
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hEq
  linarith

private lemma mainSystem_cleared {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    let X := partialV (fun q ↦ Real.log (Real.sqrt (firstFundE z q))) p
    let Y := partialU (fun q ↦ Real.log (Real.sqrt (firstFundG z q))) p
    let sE := Real.sqrt (firstFundE z p); let sG := Real.sqrt (firstFundG z p)
    let ν := geomNu z p; let lam := geomLambda z p; let μ := geomMu z p
    ((2 * (2 * ν + 1) * X * sE - 4 * lam * Y * sG) * μ =
      (partialU (geomLambda z) p * sG - partialV (geomNu z) p * sE) * μ +
        lam * partialU (geomMu z) p * sG - (1 + ν) * partialV (geomMu z) p * sE) ∧
    ((-4 * lam * X * sE - 2 * (2 * ν - 1) * Y * sG) * μ =
      (partialU (geomNu z) p * sG + partialV (geomLambda z) p * sE) * μ -
        (1 - ν) * partialU (geomMu z) p * sG + lam * partialV (geomMu z) p * sE) := by
  have h1 := hz.mainSystem_eq1 hp; have h2 := hz.mainSystem_eq2 hp
  rw [partialU_log_abs_geomMu hz hp, partialV_log_abs_geomMu hz hp] at h1 h2
  have hmu := hz.geomMu_ne_zero hp
  have hEs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundE_pos hp)).ne'
  have hGs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundG_pos hp)).ne'
  constructor
  · field_simp [hmu, hEs, hGs] at h1; linarith
  · field_simp [hmu, hEs, hGs] at h2; linarith

private lemma add_div_mul_div_mul_cancel {A B d sE sG : ℝ} (hd : d ≠ 0) (hsE : sE ≠ 0) :
    (A / d + B / d * (sG / sE)) * (d * sE) = A * sE + B * sG := by
  field_simp [hd, hsE]

private lemma div_mul_div_add_div_mul_cancel {A B d sE sG : ℝ} (hd : d ≠ 0) (hsG : sG ≠ 0) :
    (A / d * (sE / sG) + B / d) * (d * sG) = A * sE + B * sG := by
  field_simp [hd, hsG]

/-- Logarithmic metric equation $(\ln \sqrt{E})_v = \phi_1 + \phi_2 \sqrt{G} / \sqrt{E}$
(`\eqref{eq:3.3-v2}`) on a marginally trapped surface of general type in principal parameters. -/
theorem IsPrincipalParamOn.partialV_log_sqrt_firstFundE_eq {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (fun q ↦ Real.log (Real.sqrt (firstFundE z q))) p =
      phi1 (geomNu z) (geomLambda z) (geomMu z) p +
        phi2 (geomNu z) (geomLambda z) (geomMu z) p *
          (Real.sqrt (firstFundG z p) / Real.sqrt (firstFundE z p)) := by
  obtain ⟨h1, h2⟩ := mainSystem_cleared hz hp
  have hden := (hz.isGeneralTypeOn_iff_four_mul.mp hgen) p hp
  have hmu := hz.geomMu_ne_zero hp
  have hEs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundE_pos hp)).ne'
  have hd : 2 * geomMu z p * (4 * geomNu z p ^ 2 + 4 * geomLambda z p ^ 2 - 1) ≠ 0 :=
    phi_denom_ne_zero hmu hden
  have hphi_v := partialV_sq_add_sq_sub hz.isSpacelikeSurfaceOn.isOpen
    hz.isMarginallyTrappedOn.contDiffOn_geomNu hz.isMarginallyTrappedOn.contDiffOn_geomLambda hp
  rw [phi1_def, phi2_def, hphi_v]
  apply mul_right_cancel₀ (mul_ne_zero hd hEs)
  rw [add_div_mul_div_mul_cancel hd hEs]
  linear_combination (2 * geomNu z p - 1) * h1 - 2 * geomLambda z p * h2

/-- Logarithmic metric equation $(\ln \sqrt{G})_u = \phi_3 \sqrt{E} / \sqrt{G} + \phi_4$
(`\eqref{eq:3.3-v2}`) on a marginally trapped surface of general type in principal parameters. -/
theorem IsPrincipalParamOn.partialU_log_sqrt_firstFundG_eq {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU (fun q ↦ Real.log (Real.sqrt (firstFundG z q))) p =
      phi3 (geomNu z) (geomLambda z) (geomMu z) p *
          (Real.sqrt (firstFundE z p) / Real.sqrt (firstFundG z p)) +
        phi4 (geomNu z) (geomLambda z) (geomMu z) p := by
  obtain ⟨h1, h2⟩ := mainSystem_cleared hz hp
  have hden := (hz.isGeneralTypeOn_iff_four_mul.mp hgen) p hp
  have hmu := hz.geomMu_ne_zero hp
  have hGs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundG_pos hp)).ne'
  have hd : 2 * geomMu z p * (4 * geomNu z p ^ 2 + 4 * geomLambda z p ^ 2 - 1) ≠ 0 :=
    phi_denom_ne_zero hmu hden
  have hphi_u := partialU_sq_add_sq_add hz.isSpacelikeSurfaceOn.isOpen
    hz.isMarginallyTrappedOn.contDiffOn_geomNu hz.isMarginallyTrappedOn.contDiffOn_geomLambda hp
  rw [phi3_def, phi4_def, hphi_u]
  apply mul_right_cancel₀ (mul_ne_zero hd hGs)
  rw [div_mul_div_add_div_mul_cancel hd hGs]
  linear_combination -2 * geomLambda z p * h1 - (2 * geomNu z p + 1) * h2

/-- Metric derivative equation $(\sqrt{E})_v = \phi_1 \sqrt{E} + \phi_2 \sqrt{G}$ on a marginally
trapped surface of general type in principal parameters. -/
theorem IsPrincipalParamOn.partialV_sqrt_firstFundE_eq_phi {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (fun q ↦ Real.sqrt (firstFundE z q)) p =
      phi1 (geomNu z) (geomLambda z) (geomMu z) p * Real.sqrt (firstFundE z p) +
        phi2 (geomNu z) (geomLambda z) (geomMu z) p * Real.sqrt (firstFundG z p) := by
  have hS := hz.isSpacelikeSurfaceOn
  have hEs := (Real.sqrt_pos.mpr (hS.firstFundE_pos hp)).ne'
  have hlog := hz.partialV_log_sqrt_firstFundE_eq hgen hp
  rw [partialV_log (differentiableAt_sliceV_of_contDiffOn hS.contDiffOn_sqrt_firstFundE
    hS.isOpen hp) hEs] at hlog
  field_simp [hEs] at hlog ⊢; linarith

/-- Metric derivative equation $(\sqrt{G})_u = \phi_3 \sqrt{E} + \phi_4 \sqrt{G}$ on a marginally
trapped surface of general type in principal parameters. -/
theorem IsPrincipalParamOn.partialU_sqrt_firstFundG_eq_phi {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU (fun q ↦ Real.sqrt (firstFundG z q)) p =
      phi3 (geomNu z) (geomLambda z) (geomMu z) p * Real.sqrt (firstFundE z p) +
        phi4 (geomNu z) (geomLambda z) (geomMu z) p * Real.sqrt (firstFundG z p) := by
  have hS := hz.isSpacelikeSurfaceOn
  have hGs := (Real.sqrt_pos.mpr (hS.firstFundG_pos hp)).ne'
  have hlog := hz.partialU_log_sqrt_firstFundG_eq hgen hp
  rw [partialU_log (differentiableAt_sliceU_of_contDiffOn hS.contDiffOn_sqrt_firstFundG
    hS.isOpen hp) hGs] at hlog
  field_simp [hGs] at hlog ⊢; linarith

end PhiFunctionsAndSystem

section ConstantFunctionsAndCanonicalDefs

/-- First canonical integrand $\alpha = \phi_1 + \phi_2 \sqrt{G}/\sqrt{E}$. -/
noncomputable def canonAlpha (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ :=
  phi1 (geomNu z) (geomLambda z) (geomMu z) p +
    phi2 (geomNu z) (geomLambda z) (geomMu z) p *
      (Real.sqrt (firstFundG z p) / Real.sqrt (firstFundE z p))
/-- Second canonical integrand $\beta = \phi_3 \sqrt{E}/\sqrt{G} + \phi_4$. -/
noncomputable def canonBeta (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ :=
  phi3 (geomNu z) (geomLambda z) (geomMu z) p *
      (Real.sqrt (firstFundE z p) / Real.sqrt (firstFundG z p)) +
    phi4 (geomNu z) (geomLambda z) (geomMu z) p

/-- Definitional unfolding of `canonAlpha`. -/
theorem canonAlpha_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    canonAlpha z p =
      phi1 (geomNu z) (geomLambda z) (geomMu z) p +
        phi2 (geomNu z) (geomLambda z) (geomMu z) p *
          (Real.sqrt (firstFundG z p) / Real.sqrt (firstFundE z p)) := by rfl
/-- Definitional unfolding of `canonBeta`. -/
theorem canonBeta_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    canonBeta z p =
      phi3 (geomNu z) (geomLambda z) (geomMu z) p *
          (Real.sqrt (firstFundE z p) / Real.sqrt (firstFundG z p)) +
        phi4 (geomNu z) (geomLambda z) (geomMu z) p := by rfl

/-- Smoothness of `canonAlpha z` on `D` for a general-type surface in principal parameters. -/
theorem contDiffOn_canonAlpha {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D) :
    ContDiffOn ℝ ∞ (canonAlpha z) D := by
  have hS := hz.isSpacelikeSurfaceOn; have hM := hz.isMarginallyTrappedOn
  have hden := hz.isGeneralTypeOn_iff_four_mul.mp hgen
  exact ((contDiffOn_phi1 hS.isOpen hM.contDiffOn_geomNu hM.contDiffOn_geomLambda
      hM.contDiffOn_geomMu (fun _ hp ↦ hz.geomMu_ne_zero hp) hden).add
    ((contDiffOn_phi2 hS.isOpen hM.contDiffOn_geomNu hM.contDiffOn_geomLambda
      hM.contDiffOn_geomMu (fun _ hp ↦ hz.geomMu_ne_zero hp) hden).mul
      (hS.contDiffOn_sqrt_firstFundG.div hS.contDiffOn_sqrt_firstFundE
        fun _ hp ↦ (Real.sqrt_pos.mpr (hS.firstFundE_pos hp)).ne'))).congr fun _ _ ↦ by rfl

/-- Smoothness of `canonBeta z` on `D` for a general-type surface in principal parameters. -/
theorem contDiffOn_canonBeta {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D) :
    ContDiffOn ℝ ∞ (canonBeta z) D := by
  have hS := hz.isSpacelikeSurfaceOn; have hM := hz.isMarginallyTrappedOn
  have hden := hz.isGeneralTypeOn_iff_four_mul.mp hgen
  exact (((contDiffOn_phi3 hS.isOpen hM.contDiffOn_geomNu hM.contDiffOn_geomLambda
      hM.contDiffOn_geomMu (fun _ hp ↦ hz.geomMu_ne_zero hp) hden).mul
      (hS.contDiffOn_sqrt_firstFundE.div hS.contDiffOn_sqrt_firstFundG
        fun _ hp ↦ (Real.sqrt_pos.mpr (hS.firstFundG_pos hp)).ne')).add
    (contDiffOn_phi4 hS.isOpen hM.contDiffOn_geomNu hM.contDiffOn_geomLambda
      hM.contDiffOn_geomMu (fun _ hp ↦ hz.geomMu_ne_zero hp) hden)).congr fun _ _ ↦ by rfl

private lemma hasDerivAt_intervalIntegral_of_contDiffOn {h : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hh : ContDiffOn ℝ ∞ h I)
    {a x : ℝ} (ha : a ∈ I) (hx : x ∈ I) :
    HasDerivAt (fun t ↦ ∫ s in a..t, h s) (h x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hh.continuousOn.mono (hI_conv.ordConnected.uIcc_subset ha hx)).intervalIntegrable)
    (hh.continuousOn.stronglyMeasurableAtFilter hI_open x hx)
    (hh.continuousOn.continuousAt (hI_open.mem_nhds hx))

private lemma contDiffOn_intervalIntegral_of_contDiffOn {h : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hh : ContDiffOn ℝ ∞ h I)
    {a : ℝ} (ha : a ∈ I) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ s in a..t, h s) I :=
  (contDiffOn_infty_iff_deriv_of_isOpen hI_open).mpr
    ⟨fun _ hx ↦ (hasDerivAt_intervalIntegral_of_contDiffOn hI_open hI_conv hh ha
        hx).differentiableAt.differentiableWithinAt,
      hh.congr fun _ hx ↦
        (hasDerivAt_intervalIntegral_of_contDiffOn hI_open hI_conv hh ha hx).deriv⟩

/-- Lemma 3.1 (first part): on `I ×ˢ J ⊆ D` with open convex
`J`, the product $\sqrt{E(u, v)} \exp(-\int_{v_0}^v \alpha(u, t)\,dt)$ equals $\sqrt{E(u, v_0)}$. -/
theorem lemma_constantFunctions_E {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {I J : Set ℝ} (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hsub : I ×ˢ J ⊆ D)
    {u v₀ v : ℝ} (hu : u ∈ I) (hv₀ : v₀ ∈ J) (hv : v ∈ J) :
    Real.sqrt (firstFundE z (u, v)) *
        Real.exp (-(∫ t in v₀..v, canonAlpha z (u, t))) =
      Real.sqrt (firstFundE z (u, v₀)) := by
  have hS := hz.isSpacelikeSurfaceOn
  have hslice : ContDiffOn ℝ ∞ (fun t ↦ canonAlpha z (u, t)) J :=
    (contDiffOn_canonAlpha hz hgen).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun t ht ↦ hsub ⟨hu, ht⟩)
  let F : ℝ → ℝ := fun t ↦
    Real.sqrt (firstFundE z (u, t)) * Real.exp (-(∫ s in v₀..t, canonAlpha z (u, s)))
  have hderiv : ∀ t ∈ J, HasDerivAt F 0 t := by
    intro t ht
    have hpt : (u, t) ∈ D := hsub ⟨hu, ht⟩
    have hdE := hasDerivAt_partialV_of_contDiffOn hS.contDiffOn_sqrt_firstFundE hS.isOpen hpt
    have hdExp := ((hasDerivAt_intervalIntegral_of_contDiffOn hJ_open hJ_conv hslice hv₀
      ht).neg).exp
    have hEq : partialV (fun q ↦ Real.sqrt (firstFundE z q)) (u, t) =
        Real.sqrt (firstFundE z (u, t)) * canonAlpha z (u, t) := by
      have hEs := (Real.sqrt_pos.mpr (hS.firstFundE_pos hpt)).ne'
      rw [hz.partialV_sqrt_firstFundE_eq_phi hgen hpt, canonAlpha_def]; field_simp [hEs]
    have h0 : partialV (fun q ↦ Real.sqrt (firstFundE z q)) (u, t) *
        Real.exp (-(∫ r in v₀..t, canonAlpha z (u, r))) +
        Real.sqrt (firstFundE z (u, t)) *
          (Real.exp (-(∫ r in v₀..t, canonAlpha z (u, r))) * -canonAlpha z (u, t)) = 0 := by
      rw [hEq]; ring
    exact h0 ▸ hdE.mul hdExp
  have hconst := hJ_open.is_const_of_deriv_eq_zero hJ_conv.isPreconnected
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv) hv hv₀
  dsimp only [F] at hconst
  rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hconst
  exact hconst

/-- Lemma 3.1 (second part): on `I ×ˢ J ⊆ D` with open convex
`I`, the product $\sqrt{G(u, v)} \exp(-\int_{u_0}^u \beta(s, v)\,ds)$ equals $\sqrt{G(u_0, v)}$. -/
theorem lemma_constantFunctions_G {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {I J : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hsub : I ×ˢ J ⊆ D)
    {u₀ u v : ℝ} (hu₀ : u₀ ∈ I) (hu : u ∈ I) (hv : v ∈ J) :
    Real.sqrt (firstFundG z (u, v)) *
        Real.exp (-(∫ s in u₀..u, canonBeta z (s, v))) =
      Real.sqrt (firstFundG z (u₀, v)) := by
  have hS := hz.isSpacelikeSurfaceOn
  have hslice : ContDiffOn ℝ ∞ (fun s ↦ canonBeta z (s, v)) I :=
    (contDiffOn_canonBeta hz hgen).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ hsub ⟨hs, hv⟩)
  let G : ℝ → ℝ := fun s ↦
    Real.sqrt (firstFundG z (s, v)) * Real.exp (-(∫ r in u₀..s, canonBeta z (r, v)))
  have hderiv : ∀ s ∈ I, HasDerivAt G 0 s := by
    intro s hs
    have hpt : (s, v) ∈ D := hsub ⟨hs, hv⟩
    have hdG := hasDerivAt_partialU_of_contDiffOn hS.contDiffOn_sqrt_firstFundG hS.isOpen hpt
    have hdExp := ((hasDerivAt_intervalIntegral_of_contDiffOn hI_open hI_conv hslice hu₀
      hs).neg).exp
    have hEq : partialU (fun q ↦ Real.sqrt (firstFundG z q)) (s, v) =
        Real.sqrt (firstFundG z (s, v)) * canonBeta z (s, v) := by
      have hGs := (Real.sqrt_pos.mpr (hS.firstFundG_pos hpt)).ne'
      rw [hz.partialU_sqrt_firstFundG_eq_phi hgen hpt, canonBeta_def]; field_simp [hGs]
    have h0 : partialU (fun q ↦ Real.sqrt (firstFundG z q)) (s, v) *
        Real.exp (-(∫ r in u₀..s, canonBeta z (r, v))) +
        Real.sqrt (firstFundG z (s, v)) *
          (Real.exp (-(∫ r in u₀..s, canonBeta z (r, v))) * -canonBeta z (s, v)) = 0 := by
      rw [hEq]; ring
    exact h0 ▸ hdG.mul hdExp
  have hconst := hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
    (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hderiv s hs).deriv) hu hu₀
  dsimp only [G] at hconst
  rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hconst
  exact hconst

/-- First canonical scaling function $\varphi(u)$ of `\eqref{eq:phi-psi}`. -/
noncomputable def canonPhi (z : ℝ × ℝ → Minkowski31) (p₀ : ℝ × ℝ) (c₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (firstFundE z p) *
    Real.exp (-(∫ t in p₀.2..p.2, canonAlpha z (p.1, t)) -
      (∫ s in p₀.1..p.1, canonBeta z (s, p₀.2)) + c₁)
/-- Second canonical scaling function $\psi(v)$ of `\eqref{eq:phi-psi}`. -/
noncomputable def canonPsi (z : ℝ × ℝ → Minkowski31) (p₀ : ℝ × ℝ) (c₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (firstFundG z p) *
    Real.exp (-(∫ s in p₀.1..p.1, canonBeta z (s, p.2)) -
      (∫ t in p₀.2..p.2, canonAlpha z (p₀.1, t)) + c₂)

/-- Definitional unfolding of `canonPhi`. -/
theorem canonPhi_def (z : ℝ × ℝ → Minkowski31) (p₀ : ℝ × ℝ) (c₁ : ℝ) (p : ℝ × ℝ) :
    canonPhi z p₀ c₁ p =
      Real.sqrt (firstFundE z p) *
        Real.exp (-(∫ t in p₀.2..p.2, canonAlpha z (p.1, t)) -
          (∫ s in p₀.1..p.1, canonBeta z (s, p₀.2)) + c₁) := by rfl
/-- Definitional unfolding of `canonPsi`. -/
theorem canonPsi_def (z : ℝ × ℝ → Minkowski31) (p₀ : ℝ × ℝ) (c₂ : ℝ) (p : ℝ × ℝ) :
    canonPsi z p₀ c₂ p =
      Real.sqrt (firstFundG z p) *
        Real.exp (-(∫ s in p₀.1..p.1, canonBeta z (s, p.2)) -
          (∫ t in p₀.2..p.2, canonAlpha z (p₀.1, t)) + c₂) := by rfl

/-- Independence of `canonPhi z p₀ c₁ (u, v)` from `v` on `I ×ˢ J ⊆ D`. -/
theorem canonPhi_indep_v {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {I J : Set ℝ} (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hsub : I ×ˢ J ⊆ D)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) (c₁ : ℝ) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ J) :
    canonPhi z p₀ c₁ (u, v) = canonPhi z p₀ c₁ (u, p₀.2) := by
  have hE := lemma_constantFunctions_E hz hgen hJ_open hJ_conv hsub hu hp₀.2 hv
  rw [canonPhi_def, canonPhi_def]
  simp only [intervalIntegral.integral_same, neg_zero, zero_sub]
  have hexp : Real.exp (-(∫ t in p₀.2..v, canonAlpha z (u, t)) -
      (∫ s in p₀.1..u, canonBeta z (s, p₀.2)) + c₁) =
      Real.exp (-(∫ t in p₀.2..v, canonAlpha z (u, t))) *
        Real.exp (-(∫ s in p₀.1..u, canonBeta z (s, p₀.2)) + c₁) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp, ← mul_assoc, hE]

/-- Independence of `canonPsi z p₀ c₂ (u, v)` from `u` on `I ×ˢ J ⊆ D`. -/
theorem canonPsi_indep_u {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {I J : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hsub : I ×ˢ J ⊆ D)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) (c₂ : ℝ) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ J) :
    canonPsi z p₀ c₂ (u, v) = canonPsi z p₀ c₂ (p₀.1, v) := by
  have hG := lemma_constantFunctions_G hz hgen hI_open hI_conv hsub hp₀.1 hu hv
  rw [canonPsi_def, canonPsi_def]
  simp only [intervalIntegral.integral_same, neg_zero, zero_sub]
  have hexp : Real.exp (-(∫ s in p₀.1..u, canonBeta z (s, v)) -
      (∫ t in p₀.2..v, canonAlpha z (p₀.1, t)) + c₂) =
      Real.exp (-(∫ s in p₀.1..u, canonBeta z (s, v))) *
        Real.exp (-(∫ t in p₀.2..v, canonAlpha z (p₀.1, t)) + c₂) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp, ← mul_assoc, hG]

/-- Strict positivity of `canonPhi z p₀ c₁ p` at every point `p ∈ D` of a spacelike surface. -/
theorem canonPhi_pos {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) (p₀ : ℝ × ℝ) (c₁ : ℝ) {p : ℝ × ℝ} (hp : p ∈ D) :
    0 < canonPhi z p₀ c₁ p :=
  mul_pos (Real.sqrt_pos.mpr (hz.firstFundE_pos hp)) (Real.exp_pos _)

/-- Strict positivity of `canonPsi z p₀ c₂ p` at every point `p ∈ D` of a spacelike surface. -/
theorem canonPsi_pos {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) (p₀ : ℝ × ℝ) (c₂ : ℝ) {p : ℝ × ℝ} (hp : p ∈ D) :
    0 < canonPsi z p₀ c₂ p :=
  mul_pos (Real.sqrt_pos.mpr (hz.firstFundG_pos hp)) (Real.exp_pos _)

/-- Smoothness of the horizontal slice `u ↦ canonPhi z p₀ c₁ (u, p₀.2)` on `I`. -/
theorem contDiffOn_canonPhi_slice {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {I J : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hsub : I ×ˢ J ⊆ D)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) (c₁ : ℝ) :
    ContDiffOn ℝ ∞ (fun u ↦ canonPhi z p₀ c₁ (u, p₀.2)) I := by
  have hE := hz.isSpacelikeSurfaceOn.contDiffOn_sqrt_firstFundE.comp
    (contDiffOn_id.prodMk contDiffOn_const) (fun u hu ↦ hsub ⟨hu, hp₀.2⟩)
  have hbeta := (contDiffOn_canonBeta hz hgen).comp
    (contDiffOn_id.prodMk contDiffOn_const) (fun u hu ↦ hsub ⟨hu, hp₀.2⟩)
  have hexp := ((contDiffOn_intervalIntegral_of_contDiffOn hI_open hI_conv hbeta
    hp₀.1).neg.add (contDiffOn_const (c := c₁))).exp
  exact (hE.mul hexp).congr fun u _ ↦ by simp [canonPhi_def]

/-- Smoothness of the vertical slice `v ↦ canonPsi z p₀ c₂ (p₀.1, v)` on `J`. -/
theorem contDiffOn_canonPsi_slice {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {I J : Set ℝ} (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hsub : I ×ˢ J ⊆ D)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) (c₂ : ℝ) :
    ContDiffOn ℝ ∞ (fun v ↦ canonPsi z p₀ c₂ (p₀.1, v)) J := by
  have hG := hz.isSpacelikeSurfaceOn.contDiffOn_sqrt_firstFundG.comp
    (contDiffOn_const.prodMk contDiffOn_id) (fun v hv ↦ hsub ⟨hp₀.1, hv⟩)
  have halpha := (contDiffOn_canonAlpha hz hgen).comp
    (contDiffOn_const.prodMk contDiffOn_id) (fun v hv ↦ hsub ⟨hp₀.1, hv⟩)
  have hexp := ((contDiffOn_intervalIntegral_of_contDiffOn hJ_open hJ_conv halpha
    hp₀.2).neg.add (contDiffOn_const (c := c₂))).exp
  exact (hG.mul hexp).congr fun v _ ↦ by simp [canonPsi_def]

/-- Definition 3.2: canonical principal parameters on `D` with basepoint
`p₀ ∈ D` and constants `c₁, c₂`. -/
def IsCanonicalPrincipalParamOn (z : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ))
    (p₀ : ℝ × ℝ) (c₁ c₂ : ℝ) : Prop :=
  IsPrincipalParamOn z D ∧ IsGeneralTypeOn z D ∧ p₀ ∈ D ∧
    ∀ p ∈ D, canonPhi z p₀ c₁ p = 1 ∧ canonPsi z p₀ c₂ p = 1

/-- Definitional unfolding of `IsCanonicalPrincipalParamOn`. -/
theorem isCanonicalPrincipalParamOn_def (z : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ))
    (p₀ : ℝ × ℝ) (c₁ c₂ : ℝ) :
    IsCanonicalPrincipalParamOn z D p₀ c₁ c₂ =
      (IsPrincipalParamOn z D ∧ IsGeneralTypeOn z D ∧ p₀ ∈ D ∧
        ∀ p ∈ D, canonPhi z p₀ c₁ p = 1 ∧ canonPsi z p₀ c₂ p = 1) := by rfl

@[simp, grind =] theorem isCanonicalPrincipalParamOn_iff {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ} {c₁ c₂ : ℝ} :
    IsCanonicalPrincipalParamOn z D p₀ c₁ c₂ ↔
      IsPrincipalParamOn z D ∧ IsGeneralTypeOn z D ∧ p₀ ∈ D ∧
        ∀ p ∈ D, canonPhi z p₀ c₁ p = 1 ∧ canonPsi z p₀ c₂ p = 1 := by exact Iff.rfl

/-- Domain restriction of `IsCanonicalPrincipalParamOn` to an open subset `D' ⊆ D` containing
`p₀`. -/
theorem IsCanonicalPrincipalParamOn.mono {z : ℝ × ℝ → Minkowski31} {D D' : Set (ℝ × ℝ)}
    {p₀ : ℝ × ℝ} {c₁ c₂ : ℝ} (h : IsCanonicalPrincipalParamOn z D p₀ c₁ c₂)
    (hD' : IsOpen D') (hsub : D' ⊆ D) (hp₀ : p₀ ∈ D') :
    IsCanonicalPrincipalParamOn z D' p₀ c₁ c₂ := by
  have hp' := h.1.mono hD' hsub
  refine ⟨hp', ?_, hp₀, fun p hp ↦ h.2.2.2 p (hsub hp)⟩
  rw [isGeneralTypeOn_iff]
  exact ⟨hp'.isMarginallyTrappedOn, fun p hp ↦ (isGeneralTypeOn_iff.mp h.2.1).2 p (hsub hp)⟩

end ConstantFunctionsAndCanonicalDefs

section SeparatedReparametrization

/-- A pair `(f, fInv)` of mutually inverse smooth ($C^\infty$) maps between open subsets `I` and
`Ibar` of `ℝ`. -/
def IsSmoothDiffeoOn1D (f fInv : ℝ → ℝ) (I Ibar : Set ℝ) : Prop :=
  IsOpen I ∧ IsOpen Ibar ∧ ContDiffOn ℝ ∞ f I ∧ ContDiffOn ℝ ∞ fInv Ibar ∧
    Set.MapsTo f I Ibar ∧ Set.MapsTo fInv Ibar I ∧
    (∀ u ∈ I, fInv (f u) = u) ∧ (∀ u ∈ Ibar, f (fInv u) = u)

/-- Definitional unfolding of `IsSmoothDiffeoOn1D`. -/
theorem isSmoothDiffeoOn1D_def (f fInv : ℝ → ℝ) (I Ibar : Set ℝ) :
    IsSmoothDiffeoOn1D f fInv I Ibar =
      (IsOpen I ∧ IsOpen Ibar ∧ ContDiffOn ℝ ∞ f I ∧ ContDiffOn ℝ ∞ fInv Ibar ∧
        Set.MapsTo f I Ibar ∧ Set.MapsTo fInv Ibar I ∧
        (∀ u ∈ I, fInv (f u) = u) ∧ (∀ u ∈ Ibar, f (fInv u) = u)) := by rfl

@[simp, grind =] theorem isSmoothDiffeoOn1D_iff {f fInv : ℝ → ℝ} {I Ibar : Set ℝ} :
    IsSmoothDiffeoOn1D f fInv I Ibar ↔
      IsOpen I ∧ IsOpen Ibar ∧ ContDiffOn ℝ ∞ f I ∧ ContDiffOn ℝ ∞ fInv Ibar ∧
        Set.MapsTo f I Ibar ∧ Set.MapsTo fInv Ibar I ∧
        (∀ u ∈ I, fInv (f u) = u) ∧ (∀ u ∈ Ibar, f (fInv u) = u) := by exact Iff.rfl

/-- Symmetry of `IsSmoothDiffeoOn1D`. -/
theorem IsSmoothDiffeoOn1D.symm {f fInv : ℝ → ℝ} {I Ibar : Set ℝ}
    (h : IsSmoothDiffeoOn1D f fInv I Ibar) : IsSmoothDiffeoOn1D fInv f Ibar I :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.2.2.1⟩

/-- Inverse-derivative identity `deriv fInv (f u) * deriv f u = 1` on `I`. -/
theorem IsSmoothDiffeoOn1D.deriv_inv_mul_deriv {f fInv : ℝ → ℝ} {I Ibar : Set ℝ}
    (h : IsSmoothDiffeoOn1D f fInv I Ibar) {u : ℝ} (hu : u ∈ I) :
    deriv fInv (f u) * deriv f u = 1 := by
  have hdf := ((h.2.2.1.contDiffAt (h.1.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
  have hdfInv := ((h.2.2.2.1.contDiffAt (h.2.1.mem_nhds (h.2.2.2.2.1 hu))).differentiableAt
    (by simp)).hasDerivAt
  have hev : fInv ∘ f =ᶠ[𝓝 u] id := by
    filter_upwards [h.1.mem_nhds hu] with x hx using h.2.2.2.2.2.2.1 x hx
  exact (hdfInv.comp u hdf).unique ((hasDerivAt_id u).congr_of_eventuallyEq hev)

/-- Nonvanishing of `deriv f u` on `I` for a 1D smooth diffeomorphism. -/
theorem IsSmoothDiffeoOn1D.deriv_ne_zero {f fInv : ℝ → ℝ} {I Ibar : Set ℝ}
    (h : IsSmoothDiffeoOn1D f fInv I Ibar) {u : ℝ} (hu : u ∈ I) : deriv f u ≠ 0 := fun h0 ↦ by
  have h1 := h.deriv_inv_mul_deriv hu; rw [h0, mul_zero] at h1; exact zero_ne_one h1

/-- Reciprocal derivative formula `deriv fInv (f u) = (deriv f u)⁻¹`. -/
theorem IsSmoothDiffeoOn1D.deriv_inv {f fInv : ℝ → ℝ} {I Ibar : Set ℝ}
    (h : IsSmoothDiffeoOn1D f fInv I Ibar) {u : ℝ} (hu : u ∈ I) :
    deriv fInv (f u) = (deriv f u)⁻¹ := by
  have h1 := h.deriv_inv_mul_deriv hu; have hne := h.deriv_ne_zero hu
  field_simp [hne]; linarith

private lemma partialU_reparam {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : ℝ × ℝ → F} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hW : ContDiffOn ℝ ∞ W D)
    {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hsub : I ×ˢ J ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Ibar ×ˢ Jbar) :
    partialU (fun r ↦ W (fInv r.1, gInv r.2)) q =
      deriv fInv q.1 • partialU W (fInv q.1, gInv q.2) := by
  have hp : (fInv q.1, gInv q.2) ∈ D := hsub ⟨hf.2.2.2.2.2.1 hq.1, hg.2.2.2.2.2.1 hq.2⟩
  have hdW := hasDerivAt_partialU_of_contDiffOn hW hD hp
  have hdf := ((hf.2.2.2.1.contDiffAt (hf.2.1.mem_nhds hq.1)).differentiableAt (by simp)).hasDerivAt
  exact HasDerivAt.partialU_eq (hdW.scomp q.1 hdf)

private lemma partialV_reparam {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : ℝ × ℝ → F} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hW : ContDiffOn ℝ ∞ W D)
    {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hsub : I ×ˢ J ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Ibar ×ˢ Jbar) :
    partialV (fun r ↦ W (fInv r.1, gInv r.2)) q =
      deriv gInv q.2 • partialV W (fInv q.1, gInv q.2) := by
  have hp : (fInv q.1, gInv q.2) ∈ D := hsub ⟨hf.2.2.2.2.2.1 hq.1, hg.2.2.2.2.2.1 hq.2⟩
  have hdW := hasDerivAt_partialV_of_contDiffOn hW hD hp
  have hdg := ((hg.2.2.2.1.contDiffAt (hg.2.1.mem_nhds hq.2)).differentiableAt (by simp)).hasDerivAt
  exact HasDerivAt.partialV_eq (hdW.scomp q.2 hdg)

private lemma firstFund_reparam {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hsub : I ×ˢ J ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Ibar ×ˢ Jbar) :
    let z' : ℝ × ℝ → Minkowski31 := fun r ↦ z (fInv r.1, gInv r.2)
    let p := (fInv q.1, gInv q.2)
    firstFundE z' q = deriv fInv q.1 ^ 2 * firstFundE z p ∧
    firstFundF z' q = deriv fInv q.1 * deriv gInv q.2 * firstFundF z p ∧
    firstFundG z' q = deriv gInv q.2 ^ 2 * firstFundG z p ∧
    firstFundDisc z' q = deriv fInv q.1 ^ 2 * deriv gInv q.2 ^ 2 * firstFundDisc z p := by
  have hU := partialU_reparam hz.isOpen hz.contDiffOn hf hg hsub hq
  have hV := partialV_reparam hz.isOpen hz.contDiffOn hf hg hsub hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [firstFundE_def, firstFundE_def, hU, minkowski31Inner_smul_left,
      minkowski31Inner_smul_right]; ring
  · rw [firstFundF_def, firstFundF_def, hU, hV, minkowski31Inner_smul_left,
      minkowski31Inner_smul_right]; ring
  · rw [firstFundG_def, firstFundG_def, hV, minkowski31Inner_smul_left,
      minkowski31Inner_smul_right]; ring
  · rw [firstFundDisc_def, firstFundDisc_def, firstFundE_def, firstFundF_def, firstFundG_def,
      firstFundE_def, firstFundF_def, firstFundG_def, hU, hV, minkowski31Inner_smul_left,
      minkowski31Inner_smul_right, minkowski31Inner_smul_left, minkowski31Inner_smul_right,
      minkowski31Inner_smul_left, minkowski31Inner_smul_right]; ring

private lemma normalProj_reparam {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hsub : I ×ˢ J ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Ibar ×ˢ Jbar) (w : Minkowski31) :
    normalProj (fun r ↦ z (fInv r.1, gInv r.2)) q w = normalProj z (fInv q.1, gInv q.2) w := by
  set p := (fInv q.1, gInv q.2); set a := deriv fInv q.1; set b := deriv gInv q.2
  have hp : p ∈ D := hsub ⟨hf.2.2.2.2.2.1 hq.1, hg.2.2.2.2.2.1 hq.2⟩
  have hU := partialU_reparam hz.isOpen hz.contDiffOn hf hg hsub hq
  have hV := partialV_reparam hz.isOpen hz.contDiffOn hf hg hsub hq
  have hFF := firstFund_reparam hz hf hg hsub hq
  have ha : a ≠ 0 := hf.symm.deriv_ne_zero hq.1; have hb : b ≠ 0 := hg.symm.deriv_ne_zero hq.2
  have hΔ := hz.firstFundDisc_ne_zero hp
  rw [normalProj_apply, normalProj_apply, tangentProj_apply, tangentProj_apply,
    hFF.1, hFF.2.1, hFF.2.2.1, hFF.2.2.2, hU, hV, minkowski31Inner_smul_right,
    minkowski31Inner_smul_right, smul_smul, smul_smul]
  have hc1 : (b ^ 2 * firstFundG z p * (a * minkowski31Inner w (partialU z p)) -
      a * b * firstFundF z p * (b * minkowski31Inner w (partialV z p))) /
      (a ^ 2 * b ^ 2 * firstFundDisc z p) * a =
      (firstFundG z p * minkowski31Inner w (partialU z p) -
      firstFundF z p * minkowski31Inner w (partialV z p)) / firstFundDisc z p := by
    field_simp [ha, hb, hΔ]
  have hc2 : (-(a * b * firstFundF z p) * (a * minkowski31Inner w (partialU z p)) +
      a ^ 2 * firstFundE z p * (b * minkowski31Inner w (partialV z p))) /
      (a ^ 2 * b ^ 2 * firstFundDisc z p) * b =
      (-firstFundF z p * minkowski31Inner w (partialU z p) +
      firstFundE z p * minkowski31Inner w (partialV z p)) / firstFundDisc z p := by
    field_simp [ha, hb, hΔ]
  rw [hc1, hc2]

private lemma secondFundForm_reparam {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hsub : I ×ˢ J ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Ibar ×ˢ Jbar) :
    let z' : ℝ × ℝ → Minkowski31 := fun r ↦ z (fInv r.1, gInv r.2)
    let p := (fInv q.1, gInv q.2)
    secondFundForm z' q (1, 0) (1, 0) =
      deriv fInv q.1 ^ 2 • secondFundForm z p (1, 0) (1, 0) ∧
    secondFundForm z' q (1, 0) (0, 1) =
      (deriv fInv q.1 * deriv gInv q.2) • secondFundForm z p (1, 0) (0, 1) ∧
    secondFundForm z' q (0, 1) (0, 1) =
      deriv gInv q.2 ^ 2 • secondFundForm z p (0, 1) (0, 1) := by
  set p := (fInv q.1, gInv q.2)
  have hp : p ∈ D := hsub ⟨hf.2.2.2.2.2.1 hq.1, hg.2.2.2.2.2.1 hq.2⟩
  have hΔ := hz.firstFundDisc_ne_zero hp; have hopen := hf.2.1.prod hg.2.1
  have hevU : partialU (fun r ↦ z (fInv r.1, gInv r.2)) =ᶠ[𝓝 q]
      fun r ↦ deriv fInv r.1 • partialU z (fInv r.1, gInv r.2) := by
    filter_upwards [hopen.mem_nhds hq] with r hr
    exact partialU_reparam hz.isOpen hz.contDiffOn hf hg hsub hr
  have hevV : partialV (fun r ↦ z (fInv r.1, gInv r.2)) =ᶠ[𝓝 q]
      fun r ↦ deriv gInv r.2 • partialV z (fInv r.1, gInv r.2) := by
    filter_upwards [hopen.mem_nhds hq] with r hr
    exact partialV_reparam hz.isOpen hz.contDiffOn hf hg hsub hr
  have hcd_df := ((contDiffOn_infty_iff_deriv_of_isOpen hf.2.1).mp hf.2.2.2.1).2
  have hcd_dg := ((contDiffOn_infty_iff_deriv_of_isOpen hg.2.1).mp hg.2.2.2.1).2
  have hcd_map : ContDiffOn ℝ ∞ (fun r : ℝ × ℝ ↦ (fInv r.1, gInv r.2)) (Ibar ×ˢ Jbar) :=
    (hf.2.2.2.1.comp contDiffOn_fst fun r (hr : r ∈ Ibar ×ˢ Jbar) ↦ hr.1).prodMk
      (hg.2.2.2.1.comp contDiffOn_snd fun r (hr : r ∈ Ibar ×ˢ Jbar) ↦ hr.2)
  have hmaps : Set.MapsTo (fun r : ℝ × ℝ ↦ (fInv r.1, gInv r.2)) (Ibar ×ˢ Jbar) D :=
    fun r hr ↦ hsub ⟨hf.2.2.2.2.2.1 hr.1, hg.2.2.2.2.2.1 hr.2⟩
  have hcd_zU : ContDiffOn ℝ ∞ (fun r ↦ partialU z (fInv r.1, gInv r.2)) (Ibar ×ˢ Jbar) :=
    hz.contDiffOn_partialU.comp hcd_map hmaps
  have hcd_zV : ContDiffOn ℝ ∞ (fun r ↦ partialV z (fInv r.1, gInv r.2)) (Ibar ×ˢ Jbar) :=
    hz.contDiffOn_partialV.comp hcd_map hmaps
  have hUU : partialU (partialU (fun r ↦ z (fInv r.1, gInv r.2))) q =
      deriv (deriv fInv) q.1 • partialU z p + deriv fInv q.1 ^ 2 • partialU (partialU z) p := by
    rw [EventuallyEq.partialU_eq hevU,
      partialU_smul (g := fun r ↦ deriv fInv r.1) (W := fun r ↦ partialU z (fInv r.1, gInv r.2))
        ((hcd_df.contDiffAt (hf.2.1.mem_nhds hq.1)).differentiableAt (by simp))
        (differentiableAt_sliceU_of_contDiffOn hcd_zU hopen hq),
      partialU_reparam hz.isOpen hz.contDiffOn_partialU hf hg hsub hq, smul_smul, ← sq]; rfl
  have hUV : partialU (partialV (fun r ↦ z (fInv r.1, gInv r.2))) q =
      (deriv fInv q.1 * deriv gInv q.2) • partialU (partialV z) p := by
    have hdg0 : partialU (fun r : ℝ × ℝ ↦ deriv gInv r.2) q = 0 :=
      HasDerivAt.partialU_eq (f := fun r : ℝ × ℝ ↦ deriv gInv r.2)
        (hasDerivAt_const q.1 (deriv gInv q.2))
    rw [EventuallyEq.partialU_eq hevV,
      partialU_smul (g := fun r ↦ deriv gInv r.2) (W := fun r ↦ partialV z (fInv r.1, gInv r.2))
        (differentiableAt_const (deriv gInv q.2))
        (differentiableAt_sliceU_of_contDiffOn hcd_zV hopen hq),
      hdg0, zero_smul, zero_add,
      partialU_reparam hz.isOpen hz.contDiffOn_partialV hf hg hsub hq, smul_smul, mul_comm]
  have hVV : partialV (partialV (fun r ↦ z (fInv r.1, gInv r.2))) q =
      deriv (deriv gInv) q.2 • partialV z p + deriv gInv q.2 ^ 2 • partialV (partialV z) p := by
    rw [EventuallyEq.partialV_eq hevV,
      partialV_smul (g := fun r ↦ deriv gInv r.2) (W := fun r ↦ partialV z (fInv r.1, gInv r.2))
        ((hcd_dg.contDiffAt (hg.2.1.mem_nhds hq.2)).differentiableAt (by simp))
        (differentiableAt_sliceV_of_contDiffOn hcd_zV hopen hq),
      partialV_reparam hz.isOpen hz.contDiffOn_partialV hf hg hsub hq, smul_smul, ← sq]; rfl
  have hnU : normalProj z p (partialU z p) = 0 := normalProj_eq_zero_of_mem_tangentSubspace hΔ
    (by simpa [tangentEmbed_def] using tangentEmbed_mem_tangentSubspace z p (1, 0))
  have hnV : normalProj z p (partialV z p) = 0 := normalProj_eq_zero_of_mem_tangentSubspace hΔ
    (by simpa [tangentEmbed_def] using tangentEmbed_mem_tangentSubspace z p (0, 1))
  refine ⟨?_, ?_, ?_⟩
  · simp only [secondFundForm_def, mul_one, mul_zero, add_zero, zero_smul, one_smul]
    rw [normalProj_reparam hz hf hg hsub hq, hUU, map_add, map_smul, map_smul, hnU, smul_zero,
      zero_add]
  · simp only [secondFundForm_def, mul_one, mul_zero, add_zero, zero_add, zero_smul, one_smul]
    rw [normalProj_reparam hz hf hg hsub hq, hUV, map_smul]
  · simp only [secondFundForm_def, mul_one, mul_zero, zero_add, zero_smul, one_smul]
    rw [normalProj_reparam hz hf hg hsub hq, hVV, map_add, map_smul, map_smul, hnV, smul_zero,
      zero_add]

private lemma meanCurvatureVec_reparam {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hsub : I ×ˢ J ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Ibar ×ˢ Jbar) :
    meanCurvatureVec (fun r ↦ z (fInv r.1, gInv r.2)) q =
      meanCurvatureVec z (fInv q.1, gInv q.2) := by
  have hp : (fInv q.1, gInv q.2) ∈ D := hsub ⟨hf.2.2.2.2.2.1 hq.1, hg.2.2.2.2.2.1 hq.2⟩
  have hFF := firstFund_reparam hz hf hg hsub hq
  have hSF := secondFundForm_reparam hz hf hg hsub hq
  have ha := hf.symm.deriv_ne_zero hq.1; have hb := hg.symm.deriv_ne_zero hq.2
  have hΔ := hz.firstFundDisc_ne_zero hp
  rw [meanCurvatureVec_def, meanCurvatureVec_def, hFF.1, hFF.2.1, hFF.2.2.1, hFF.2.2.2,
    hSF.1, hSF.2.1, hSF.2.2]
  ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  field_simp [ha, hb, hΔ]

/-- A separated smooth reparametrization preserves `IsPrincipalParamOn`. -/
theorem isPrincipalParamOn_reparam {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hsub : I ×ˢ J ⊆ D) :
    IsPrincipalParamOn (fun q ↦ z (fInv q.1, gInv q.2)) (Ibar ×ˢ Jbar) := by
  have hS := hz.isSpacelikeSurfaceOn
  have hcd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ z (fInv q.1, gInv q.2)) (Ibar ×ˢ Jbar) :=
    hS.contDiffOn.comp
      ((hf.2.2.2.1.comp contDiffOn_fst fun q (hq : q ∈ Ibar ×ˢ Jbar) ↦ hq.1).prodMk
        (hg.2.2.2.1.comp contDiffOn_snd fun q (hq : q ∈ Ibar ×ˢ Jbar) ↦ hq.2))
      (fun q hq ↦ hsub ⟨hf.2.2.2.2.2.1 hq.1, hg.2.2.2.2.2.1 hq.2⟩)
  have hS' : IsSpacelikeSurfaceOn (fun q ↦ z (fInv q.1, gInv q.2)) (Ibar ×ˢ Jbar) := by
    refine ⟨hf.2.1.prod hg.2.1, hcd, fun q hq ↦ ?_⟩
    have hp : (fInv q.1, gInv q.2) ∈ D := hsub ⟨hf.2.2.2.2.2.1 hq.1, hg.2.2.2.2.2.1 hq.2⟩
    have hFF := firstFund_reparam hS hf hg hsub hq
    exact ⟨hFF.1.symm ▸ mul_pos (sq_pos_of_ne_zero (hf.symm.deriv_ne_zero hq.1))
        (hS.firstFundE_pos hp),
      hFF.2.2.2.symm ▸ mul_pos (mul_pos (sq_pos_of_ne_zero (hf.symm.deriv_ne_zero hq.1))
        (sq_pos_of_ne_zero (hg.symm.deriv_ne_zero hq.2))) (hS.firstFundDisc_pos hp)⟩
  refine ⟨⟨hS', fun q hq ↦ ?_⟩, fun q hq ↦ ?_⟩
  · rw [meanCurvatureVec_reparam hS hf hg hsub hq]
    exact hz.isMarginallyTrappedOn.2 _ (hsub ⟨hf.2.2.2.2.2.1 hq.1, hg.2.2.2.2.2.1 hq.2⟩)
  · have hp : (fInv q.1, gInv q.2) ∈ D := hsub ⟨hf.2.2.2.2.2.1 hq.1, hg.2.2.2.2.2.1 hq.2⟩
    have hFF := firstFund_reparam hS hf hg hsub hq
    have hSF := secondFundForm_reparam hS hf hg hsub hq
    have hH := meanCurvatureVec_reparam hS hf hg hsub hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hFF.2.1, (hz.2 _ hp).1, mul_zero]
    · rw [hSF.1, hH, minkowski31Inner_smul_left, (hz.2 _ hp).2.1, mul_zero]
    · rw [hSF.2.2, hH, minkowski31Inner_smul_left, (hz.2 _ hp).2.2.1, mul_zero]
    · rw [hSF.2.1, hH, minkowski31Inner_smul_left]
      exact mul_ne_zero (mul_ne_zero (hf.symm.deriv_ne_zero hq.1) (hg.symm.deriv_ne_zero hq.2))
        (hz.2 _ hp).2.2.2

/-- A separated smooth reparametrization preserves `IsGeneralTypeOn`. -/
theorem isGeneralTypeOn_reparam {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hsub : I ×ˢ J ⊆ D) :
    IsGeneralTypeOn (fun q ↦ z (fInv q.1, gInv q.2)) (Ibar ×ˢ Jbar) := by
  set z' : ℝ × ℝ → Minkowski31 := fun q ↦ z (fInv q.1, gInv q.2)
  have hz' := isPrincipalParamOn_reparam hz hf hg hsub
  rw [hz'.isGeneralTypeOn_iff_four_mul]; intro q hq
  set p := (fInv q.1, gInv q.2); set a := deriv fInv q.1; set b := deriv gInv q.2
  have hS := hz.isSpacelikeSurfaceOn
  have hp : p ∈ D := hsub ⟨hf.2.2.2.2.2.1 hq.1, hg.2.2.2.2.2.1 hq.2⟩
  have hFF := firstFund_reparam hS hf hg hsub hq
  have hSF := secondFundForm_reparam hS hf hg hsub hq
  have hN2 : geomN2 z' q = geomN2 z p := by
    rw [geomN2_def, geomN2_def, conjugateNullNormal_def, conjugateNullNormal_def,
      meanCurvatureVec_reparam hS hf hg hsub hq, normalProj_reparam hS hf hg hsub hq]
  have hc := hz.secondFundForm_components hp; have hc' := hz'.secondFundForm_components hq
  have hg_gram := hz.frame_gram hp; have hg'_gram := hz'.frame_gram hq
  have ha := hf.symm.deriv_ne_zero hq.1; have hb := hg.symm.deriv_ne_zero hq.2
  have hE_ne := hS.firstFundE_ne_zero hp; have hG_ne := hS.firstFundG_ne_zero hp
  have hnu : geomNu z' q = geomNu z p := by
    have h1 := congr_arg (minkowski31Inner · (geomN2 z' q)) hSF.1
    rw [hc'.1, hN2, hc.1, hFF.1, minkowski31Inner_smul_left, minkowski31Inner_smul_left,
      minkowski31Inner_smul_left, ← hN2, hg'_gram.2.2.2.2.2.1, hN2, hg_gram.2.2.2.2.2.1] at h1
    have h2 : (a ^ 2 * firstFundE z p) * (1 + geomNu z' q) =
        (a ^ 2 * firstFundE z p) * (1 + geomNu z p) := by linarith
    have h3 := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) hE_ne) h2; linarith
  have hlam2 : geomLambda z' q ^ 2 = geomLambda z p ^ 2 := by
    have h1 := congr_arg (minkowski31Inner · (geomN2 z' q)) hSF.2.1
    rw [hc'.2.1, hN2, hc.2.1, minkowski31Inner_smul_left, minkowski31Inner_add_left,
      minkowski31Inner_smul_left, minkowski31Inner_smul_left, ← hN2, hg'_gram.2.2.2.2.2.1,
      hg'_gram.2.2.2.2.1, hN2, minkowski31Inner_smul_left, minkowski31Inner_smul_left,
      minkowski31Inner_add_left, minkowski31Inner_smul_left, minkowski31Inner_smul_left,
      hg_gram.2.2.2.2.2.1, hg_gram.2.2.2.2.1] at h1
    have hsq := congr_arg (· ^ 2) h1
    have hE' : Real.sqrt (firstFundE z' q) ^ 2 = a ^ 2 * firstFundE z p := by
      rw [Real.sq_sqrt (hz'.isSpacelikeSurfaceOn.firstFundE_pos hq).le, hFF.1]
    have hG' : Real.sqrt (firstFundG z' q) ^ 2 = b ^ 2 * firstFundG z p := by
      rw [Real.sq_sqrt (hz'.isSpacelikeSurfaceOn.firstFundG_pos hq).le, hFF.2.2.1]
    have hE := Real.sq_sqrt (hS.firstFundE_pos hp).le
    have hG := Real.sq_sqrt (hS.firstFundG_pos hp).le
    have h2 : (a ^ 2 * b ^ 2 * firstFundE z p * firstFundG z p) * geomLambda z' q ^ 2 =
        (a ^ 2 * b ^ 2 * firstFundE z p * firstFundG z p) * geomLambda z p ^ 2 := by
      calc _ = Real.sqrt (firstFundE z' q) ^ 2 * Real.sqrt (firstFundG z' q) ^ 2 *
            geomLambda z' q ^ 2 := by rw [hE', hG']; ring
        _ = (Real.sqrt (firstFundE z' q) * Real.sqrt (firstFundG z' q) *
            (geomLambda z' q * -1 + geomMu z' q * 0)) ^ 2 := by ring
        _ = (a * b * (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p) *
            (geomLambda z p * -1 + geomMu z p * 0))) ^ 2 := hsq
        _ = a ^ 2 * b ^ 2 * Real.sqrt (firstFundE z p) ^ 2 * Real.sqrt (firstFundG z p) ^ 2 *
            geomLambda z p ^ 2 := by ring
        _ = _ := by rw [hE, hG]
    exact mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)) hE_ne) hG_ne) h2
  rw [hnu, hlam2]; exact (hz.isGeneralTypeOn_iff_four_mul.mp hgen) p hp

/-- Metric scale law $\sqrt{E(u, v)} = \sqrt{\bar{E}(f(u), g(v))} |f'(u)|$. -/
theorem sqrt_firstFundE_reparam {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hsub : I ×ˢ J ⊆ D) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ J) :
    Real.sqrt (firstFundE z (u, v)) =
      Real.sqrt (firstFundE (fun q ↦ z (fInv q.1, gInv q.2)) (f u, g v)) * |deriv f u| := by
  have hFF := (firstFund_reparam hz hf hg hsub
    (⟨hf.2.2.2.2.1 hu, hg.2.2.2.2.1 hv⟩ : (f u, g v) ∈ Ibar ×ˢ Jbar)).1
  rw [hf.2.2.2.2.2.2.1 u hu, hg.2.2.2.2.2.2.1 v hv, hf.deriv_inv hu] at hFF
  have hE : firstFundE z (u, v) =
      firstFundE (fun q ↦ z (fInv q.1, gInv q.2)) (f u, g v) * deriv f u ^ 2 := by
    rw [hFF]; field_simp [hf.deriv_ne_zero hu]
  rw [hE, Real.sqrt_mul (by
    rw [hFF]; exact mul_nonneg (sq_nonneg _) (hz.firstFundE_pos (hsub ⟨hu, hv⟩)).le),
    Real.sqrt_sq_eq_abs]

/-- Metric scale law $\sqrt{G(u, v)} = \sqrt{\bar{G}(f(u), g(v))} |g'(v)|$. -/
theorem sqrt_firstFundG_reparam {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hsub : I ×ˢ J ⊆ D) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ J) :
    Real.sqrt (firstFundG z (u, v)) =
      Real.sqrt (firstFundG (fun q ↦ z (fInv q.1, gInv q.2)) (f u, g v)) * |deriv g v| := by
  have hFF := (firstFund_reparam hz hf hg hsub
    (⟨hf.2.2.2.2.1 hu, hg.2.2.2.2.1 hv⟩ : (f u, g v) ∈ Ibar ×ˢ Jbar)).2.2.1
  rw [hf.2.2.2.2.2.2.1 u hu, hg.2.2.2.2.2.2.1 v hv, hg.deriv_inv hv] at hFF
  have hG : firstFundG z (u, v) =
      firstFundG (fun q ↦ z (fInv q.1, gInv q.2)) (f u, g v) * deriv g v ^ 2 := by
    rw [hFF]; field_simp [hg.deriv_ne_zero hv]
  rw [hG, Real.sqrt_mul (by
    rw [hFF]; exact mul_nonneg (sq_nonneg _) (hz.firstFundG_pos (hsub ⟨hu, hv⟩)).le),
    Real.sqrt_sq_eq_abs]

/-- Transformation law $\alpha(u, v) = \bar{\alpha}(f(u), g(v)) g'(v)$ for `canonAlpha`. -/
theorem canonAlpha_reparam {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hsub : I ×ˢ J ⊆ D) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ J) :
    canonAlpha z (u, v) =
      canonAlpha (fun q ↦ z (fInv q.1, gInv q.2)) (f u, g v) * deriv g v := by
  set z' : ℝ × ℝ → Minkowski31 := fun q ↦ z (fInv q.1, gInv q.2)
  have hz' := isPrincipalParamOn_reparam hz hf hg hsub
  have hgen' := isGeneralTypeOn_reparam hz hgen hf hg hsub
  have hq : (f u, g v) ∈ Ibar ×ˢ Jbar := ⟨hf.2.2.2.2.1 hu, hg.2.2.2.2.1 hv⟩
  rw [canonAlpha_def, canonAlpha_def, ← hz.partialV_log_sqrt_firstFundE_eq hgen (hsub ⟨hu, hv⟩),
    ← hz'.partialV_log_sqrt_firstFundE_eq hgen' hq]
  have hS' := hz'.isSpacelikeSurfaceOn
  have hne := (Real.sqrt_pos.mpr (hS'.firstFundE_pos hq)).ne'
  have hd_log : HasDerivAt (fun t ↦ Real.log (Real.sqrt (firstFundE z' (f u, t))))
      (partialV (fun q ↦ Real.log (Real.sqrt (firstFundE z' q))) (f u, g v)) (g v) := by
    rw [partialV_log (differentiableAt_sliceV_of_contDiffOn hS'.contDiffOn_sqrt_firstFundE
      hS'.isOpen hq) hne, ← inv_mul_eq_div]
    exact (Real.hasDerivAt_log hne).comp (g v)
      (hasDerivAt_partialV_of_contDiffOn hS'.contDiffOn_sqrt_firstFundE hS'.isOpen hq)
  have hdg := ((hg.2.2.1.contDiffAt (hg.1.mem_nhds hv)).differentiableAt (by simp)).hasDerivAt
  have hev : (fun t ↦ Real.log (Real.sqrt (firstFundE z (u, t)))) =ᶠ[𝓝 v]
      fun t ↦ Real.log (Real.sqrt (firstFundE z' (f u, g t))) + Real.log |deriv f u| := by
    filter_upwards [hg.1.mem_nhds hv] with t ht
    rw [sqrt_firstFundE_reparam hz.isSpacelikeSurfaceOn hf hg hsub hu ht,
      Real.log_mul (Real.sqrt_pos.mpr (hS'.firstFundE_pos ⟨hf.2.2.2.2.1 hu, hg.2.2.2.2.1 ht⟩)).ne'
        (abs_ne_zero.mpr (hf.deriv_ne_zero hu))]
  exact HasDerivAt.partialV_eq (((hd_log.comp v hdg).add_const _).congr_of_eventuallyEq hev)

/-- Transformation law $\beta(u, v) = \bar{\beta}(f(u), g(v)) f'(u)$ for `canonBeta`. -/
theorem canonBeta_reparam {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hsub : I ×ˢ J ⊆ D) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ J) :
    canonBeta z (u, v) =
      canonBeta (fun q ↦ z (fInv q.1, gInv q.2)) (f u, g v) * deriv f u := by
  set z' : ℝ × ℝ → Minkowski31 := fun q ↦ z (fInv q.1, gInv q.2)
  have hz' := isPrincipalParamOn_reparam hz hf hg hsub
  have hgen' := isGeneralTypeOn_reparam hz hgen hf hg hsub
  have hq : (f u, g v) ∈ Ibar ×ˢ Jbar := ⟨hf.2.2.2.2.1 hu, hg.2.2.2.2.1 hv⟩
  rw [canonBeta_def, canonBeta_def, ← hz.partialU_log_sqrt_firstFundG_eq hgen (hsub ⟨hu, hv⟩),
    ← hz'.partialU_log_sqrt_firstFundG_eq hgen' hq]
  have hS' := hz'.isSpacelikeSurfaceOn
  have hne := (Real.sqrt_pos.mpr (hS'.firstFundG_pos hq)).ne'
  have hd_log : HasDerivAt (fun s ↦ Real.log (Real.sqrt (firstFundG z' (s, g v))))
      (partialU (fun q ↦ Real.log (Real.sqrt (firstFundG z' q))) (f u, g v)) (f u) := by
    rw [partialU_log (differentiableAt_sliceU_of_contDiffOn hS'.contDiffOn_sqrt_firstFundG
      hS'.isOpen hq) hne, ← inv_mul_eq_div]
    exact (Real.hasDerivAt_log hne).comp (f u)
      (hasDerivAt_partialU_of_contDiffOn hS'.contDiffOn_sqrt_firstFundG hS'.isOpen hq)
  have hdf := ((hf.2.2.1.contDiffAt (hf.1.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
  have hev : (fun s ↦ Real.log (Real.sqrt (firstFundG z (s, v)))) =ᶠ[𝓝 u]
      fun s ↦ Real.log (Real.sqrt (firstFundG z' (f s, g v))) + Real.log |deriv g v| := by
    filter_upwards [hf.1.mem_nhds hu] with s hs
    rw [sqrt_firstFundG_reparam hz.isSpacelikeSurfaceOn hf hg hsub hs hv,
      Real.log_mul (Real.sqrt_pos.mpr (hS'.firstFundG_pos ⟨hf.2.2.2.2.1 hs, hg.2.2.2.2.1 hv⟩)).ne'
        (abs_ne_zero.mpr (hg.deriv_ne_zero hv))]
  exact HasDerivAt.partialU_eq (((hd_log.comp u hdf).add_const _).congr_of_eventuallyEq hev)

private lemma integral_canonAlpha_reparam {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hJ_conv : Convex ℝ J) (hsub : I ×ˢ J ⊆ D) {u v₀ v : ℝ}
    (hu : u ∈ I) (hv₀ : v₀ ∈ J) (hv : v ∈ J) :
    ∫ t in v₀..v, canonAlpha z (u, t) =
      ∫ t in g v₀..g v, canonAlpha (fun q ↦ z (fInv q.1, gInv q.2)) (f u, t) := by
  set z' : ℝ × ℝ → Minkowski31 := fun q ↦ z (fInv q.1, gInv q.2)
  have hz' := isPrincipalParamOn_reparam hz hf hg hsub
  have hgen' := isGeneralTypeOn_reparam hz hgen hf hg hsub
  have huIcc : Set.uIcc v₀ v ⊆ J := hJ_conv.ordConnected.uIcc_subset hv₀ hv
  rw [intervalIntegral.integral_congr (fun t ht ↦ canonAlpha_reparam hz hgen hf hg hsub hu
    (huIcc ht))]
  exact intervalIntegral.integral_comp_mul_deriv' (g := fun t ↦ canonAlpha z' (f u, t))
    (fun t ht ↦ ((hg.2.2.1.contDiffAt (hg.1.mem_nhds (huIcc ht))).differentiableAt
      (by simp)).hasDerivAt)
    (((contDiffOn_infty_iff_deriv_of_isOpen hg.1).mp hg.2.2.1).2.continuousOn.mono huIcc)
    (((contDiffOn_canonAlpha hz' hgen').continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun t ht ↦ ⟨hf.2.2.2.2.1 hu, ht⟩)).mono
      (Set.image_subset_iff.mpr fun t ht ↦ hg.2.2.2.2.1 (huIcc ht)))

private lemma integral_canonBeta_reparam {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hI_conv : Convex ℝ I) (hsub : I ×ˢ J ⊆ D) {u₀ u v : ℝ}
    (hu₀ : u₀ ∈ I) (hu : u ∈ I) (hv : v ∈ J) :
    ∫ s in u₀..u, canonBeta z (s, v) =
      ∫ s in f u₀..f u, canonBeta (fun q ↦ z (fInv q.1, gInv q.2)) (s, g v) := by
  set z' : ℝ × ℝ → Minkowski31 := fun q ↦ z (fInv q.1, gInv q.2)
  have hz' := isPrincipalParamOn_reparam hz hf hg hsub
  have hgen' := isGeneralTypeOn_reparam hz hgen hf hg hsub
  have huIcc : Set.uIcc u₀ u ⊆ I := hI_conv.ordConnected.uIcc_subset hu₀ hu
  rw [intervalIntegral.integral_congr (fun s hs ↦ canonBeta_reparam hz hgen hf hg hsub
    (huIcc hs) hv)]
  exact intervalIntegral.integral_comp_mul_deriv' (g := fun s ↦ canonBeta z' (s, g v))
    (fun s hs ↦ ((hf.2.2.1.contDiffAt (hf.1.mem_nhds (huIcc hs))).differentiableAt
      (by simp)).hasDerivAt)
    (((contDiffOn_infty_iff_deriv_of_isOpen hf.1).mp hf.2.2.1).2.continuousOn.mono huIcc)
    (((contDiffOn_canonBeta hz' hgen').continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ ⟨hs, hg.2.2.2.2.1 hv⟩)).mono
      (Set.image_subset_iff.mpr fun s hs ↦ hf.2.2.2.2.1 (huIcc hs)))

/-- Integral transformation identity (`\eqref{eq:3.6}`) for the exponent of `canonPhi`. -/
theorem exp_integral_reparam_E {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J) (hsub : I ×ˢ J ⊆ D)
    {u₀ u v₀ v : ℝ} (hu₀ : u₀ ∈ I) (hu : u ∈ I) (hv₀ : v₀ ∈ J) (hv : v ∈ J) :
    Real.exp ((∫ t in v₀..v, canonAlpha z (u, t)) + (∫ s in u₀..u, canonBeta z (s, v₀))) =
      Real.exp ((∫ t in g v₀..g v, canonAlpha (fun q ↦ z (fInv q.1, gInv q.2)) (f u, t)) +
        (∫ s in f u₀..f u, canonBeta (fun q ↦ z (fInv q.1, gInv q.2)) (s, g v₀))) := by
  rw [integral_canonAlpha_reparam hz hgen hf hg hJ_conv hsub hu hv₀ hv,
    integral_canonBeta_reparam hz hgen hf hg hI_conv hsub hu₀ hu hv₀]

/-- Integral transformation identity for the exponent of `canonPsi`. -/
theorem exp_integral_reparam_G {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J) (hsub : I ×ˢ J ⊆ D)
    {u₀ u v₀ v : ℝ} (hu₀ : u₀ ∈ I) (hu : u ∈ I) (hv₀ : v₀ ∈ J) (hv : v ∈ J) :
    Real.exp ((∫ s in u₀..u, canonBeta z (s, v)) + (∫ t in v₀..v, canonAlpha z (u₀, t))) =
      Real.exp ((∫ s in f u₀..f u, canonBeta (fun q ↦ z (fInv q.1, gInv q.2)) (s, g v)) +
        (∫ t in g v₀..g v, canonAlpha (fun q ↦ z (fInv q.1, gInv q.2)) (f u₀, t))) := by
  rw [integral_canonBeta_reparam hz hgen hf hg hI_conv hsub hu₀ hu hv,
    integral_canonAlpha_reparam hz hgen hf hg hJ_conv hsub hu₀ hv₀ hv]

/-- Reparametrization law $\bar{\varphi}(f(u), g(v)) = \varphi(u, v) / |f'(u)|$. -/
theorem canonPhi_reparam {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J) (hsub : I ×ˢ J ⊆ D)
    {u₀ u v₀ v : ℝ} (hu₀ : u₀ ∈ I) (hu : u ∈ I) (hv₀ : v₀ ∈ J) (hv : v ∈ J) (c₁ : ℝ) :
    canonPhi (fun q ↦ z (fInv q.1, gInv q.2)) (f u₀, g v₀) c₁ (f u, g v) =
      canonPhi z (u₀, v₀) c₁ (u, v) / |deriv f u| := by
  rw [canonPhi_def, canonPhi_def,
    sqrt_firstFundE_reparam hz.isSpacelikeSurfaceOn hf hg hsub hu hv,
    integral_canonAlpha_reparam hz hgen hf hg hJ_conv hsub hu hv₀ hv,
    integral_canonBeta_reparam hz hgen hf hg hI_conv hsub hu₀ hu hv₀]
  field_simp [abs_ne_zero.mpr (hf.deriv_ne_zero hu)]

/-- Reparametrization law $\bar{\psi}(f(u), g(v)) = \psi(u, v) / |g'(v)|$. -/
theorem canonPsi_reparam {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar)
    (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J) (hsub : I ×ˢ J ⊆ D)
    {u₀ u v₀ v : ℝ} (hu₀ : u₀ ∈ I) (hu : u ∈ I) (hv₀ : v₀ ∈ J) (hv : v ∈ J) (c₂ : ℝ) :
    canonPsi (fun q ↦ z (fInv q.1, gInv q.2)) (f u₀, g v₀) c₂ (f u, g v) =
      canonPsi z (u₀, v₀) c₂ (u, v) / |deriv g v| := by
  rw [canonPsi_def, canonPsi_def,
    sqrt_firstFundG_reparam hz.isSpacelikeSurfaceOn hf hg hsub hu hv,
    integral_canonBeta_reparam hz hgen hf hg hI_conv hsub hu₀ hu hv,
    integral_canonAlpha_reparam hz hgen hf hg hJ_conv hsub hu₀ hv₀ hv]
  field_simp [abs_ne_zero.mpr (hg.deriv_ne_zero hv)]

end SeparatedReparametrization

section ExistenceTheorem

private lemma smoothDiffeoOn1D_of_deriv_pos {I : Set ℝ} {f : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hf : ContDiffOn ℝ ∞ f I)
    (hf' : ∀ u ∈ I, 0 < deriv f u) :
    IsOpen (f '' I) ∧ Convex ℝ (f '' I) ∧
      IsSmoothDiffeoOn1D f (Function.invFunOn f I) I (f '' I) := by
  have hinj : Set.InjOn f I :=
    (strictMonoOn_of_deriv_pos hI_conv hf.continuousOn fun u hu ↦ hf' u (interior_subset hu)).injOn
  let fInv : ℝ → ℝ := Function.invFunOn f I
  have hleft : ∀ u ∈ I, fInv (f u) = u := fun u hu ↦ hinj.leftInvOn_invFunOn hu
  have hloc : ∀ u ∈ I, f '' I ∈ 𝓝 (f u) ∧ ContDiffAt ℝ ∞ fInv (f u) := by
    intro u hu
    have hcdAt : ContDiffAt ℝ ∞ f u := hf.contDiffAt (hI_open.mem_nhds hu)
    let L : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f u) (hf' u hu).ne')
    have hfd : HasFDerivAt f (L : ℝ →L[ℝ] ℝ) u := by
      have hd := (hcdAt.differentiableAt (by simp)).hasDerivAt.hasFDerivAt
      convert hd using 1; ext; simp [L]
    let e := hcdAt.toOpenPartialHomeomorph f hfd (by simp)
    have hnhds : f '' I ∈ 𝓝 (f u) := by
      simpa [e, ContDiffAt.toOpenPartialHomeomorph_coe] using
        e.image_mem_nhds (hcdAt.mem_toOpenPartialHomeomorph_source hfd (by simp))
          (hI_open.mem_nhds hu)
    have hinv_cd : ContDiffAt ℝ ∞ e.symm (f u) := hcdAt.to_localInverse hfd (by simp)
    have hev : fInv =ᶠ[𝓝 (f u)] e.symm := by
      have h1 :=
        e.open_target.mem_nhds (hcdAt.image_mem_toOpenPartialHomeomorph_target hfd (by simp))
      have h2 := hinv_cd.continuousAt.preimage_mem_nhds
        ((hcdAt.localInverse_apply_image hfd (by simp)).symm ▸ hI_open.mem_nhds hu)
      filter_upwards [Filter.inter_mem h1 h2] with y ⟨hy_tgt, hy_I⟩
      have hfy : f (e.symm y) = y := by
        simpa [e, ContDiffAt.toOpenPartialHomeomorph_coe] using e.right_inv hy_tgt
      calc fInv y = fInv (f (e.symm y)) := by rw [hfy]
        _ = e.symm y := hleft _ hy_I
    exact ⟨hnhds, hinv_cd.congr_of_eventuallyEq hev⟩
  have hopen_img : IsOpen (f '' I) := by
    rw [isOpen_iff_mem_nhds]; rintro _ ⟨u, hu, rfl⟩; exact (hloc u hu).1
  have hcd_inv : ContDiffOn ℝ ∞ fInv (f '' I) := by
    rintro _ ⟨u, hu, rfl⟩; exact (hloc u hu).2.contDiffWithinAt
  exact ⟨hopen_img,
    Real.convex_iff_isPreconnected.mpr (hI_conv.isPreconnected.image f hf.continuousOn),
    hI_open, hopen_img, hf, hcd_inv,
    Set.mapsTo_image f I, fun _ hy ↦ Function.invFunOn_mem hy,
    hleft, fun _ hy ↦ Function.invFunOn_eq hy⟩

/-- Theorem 3.2: every marginally trapped surface of
general type given in principal parameters locally admits canonical principal parameters via the
explicit separated change of variables `\eqref{eq:defCanonParam1}`. -/
theorem exists_canonicalPrincipalParam_of_isPrincipalParamOn
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D) (c₁ c₂ : ℝ) :
    ∃ (I J Ibar Jbar : Set ℝ) (U Uinv V Vinv : ℝ → ℝ),
      IsOpen I ∧ Convex ℝ I ∧ IsOpen J ∧ Convex ℝ J ∧ p₀ ∈ I ×ˢ J ∧ I ×ˢ J ⊆ D ∧
      IsOpen Ibar ∧ Convex ℝ Ibar ∧ IsOpen Jbar ∧ Convex ℝ Jbar ∧ p₀ ∈ Ibar ×ˢ Jbar ∧
      IsSmoothDiffeoOn1D U Uinv I Ibar ∧ IsSmoothDiffeoOn1D V Vinv J Jbar ∧
      (∀ u ∈ I, U u = (∫ s in p₀.1..u, canonPhi z p₀ c₁ (s, p₀.2)) + p₀.1) ∧
      (∀ v ∈ J, V v = (∫ t in p₀.2..v, canonPsi z p₀ c₂ (p₀.1, t)) + p₀.2) ∧
      U p₀.1 = p₀.1 ∧ V p₀.2 = p₀.2 ∧
      IsCanonicalPrincipalParamOn (fun q ↦ z (Uinv q.1, Vinv q.2)) (Ibar ×ˢ Jbar) p₀ c₁ c₂ := by
  have hS := hz.isSpacelikeSurfaceOn
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hS.isOpen p₀ hp₀
  let I : Set ℝ := Set.Ioo (p₀.1 - r) (p₀.1 + r); let J : Set ℝ := Set.Ioo (p₀.2 - r) (p₀.2 + r)
  have hI_open : IsOpen I := isOpen_Ioo; have hJ_open : IsOpen J := isOpen_Ioo
  have hI_conv : Convex ℝ I := convex_Ioo _ _; have hJ_conv : Convex ℝ J := convex_Ioo _ _
  have hp₀_IJ : p₀ ∈ I ×ˢ J := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub : I ×ˢ J ⊆ D := fun ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ ↦ hr_sub <| by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  let U : ℝ → ℝ := fun u ↦ (∫ s in p₀.1..u, canonPhi z p₀ c₁ (s, p₀.2)) + p₀.1
  let V : ℝ → ℝ := fun v ↦ (∫ t in p₀.2..v, canonPsi z p₀ c₂ (p₀.1, t)) + p₀.2
  have hU0 : U p₀.1 = p₀.1 := by simp [U]
  have hV0 : V p₀.2 = p₀.2 := by simp [V]
  have hphi_cd := contDiffOn_canonPhi_slice hz hgen hI_open hI_conv hsub hp₀_IJ c₁
  have hpsi_cd := contDiffOn_canonPsi_slice hz hgen hJ_open hJ_conv hsub hp₀_IJ c₂
  have hU_cd : ContDiffOn ℝ ∞ U I :=
    (contDiffOn_intervalIntegral_of_contDiffOn hI_open hI_conv hphi_cd hp₀_IJ.1).add
      contDiffOn_const
  have hV_cd : ContDiffOn ℝ ∞ V J :=
    (contDiffOn_intervalIntegral_of_contDiffOn hJ_open hJ_conv hpsi_cd hp₀_IJ.2).add
      contDiffOn_const
  have hU_deriv : ∀ u ∈ I, deriv U u = canonPhi z p₀ c₁ (u, p₀.2) := fun u hu ↦
    ((hasDerivAt_intervalIntegral_of_contDiffOn hI_open hI_conv hphi_cd hp₀_IJ.1 hu).add_const
      p₀.1).deriv
  have hV_deriv : ∀ v ∈ J, deriv V v = canonPsi z p₀ c₂ (p₀.1, v) := fun v hv ↦
    ((hasDerivAt_intervalIntegral_of_contDiffOn hJ_open hJ_conv hpsi_cd hp₀_IJ.2 hv).add_const
      p₀.2).deriv
  have hU_pos : ∀ u ∈ I, 0 < deriv U u := fun u hu ↦
    (hU_deriv u hu).symm ▸ canonPhi_pos hS p₀ c₁ (hsub ⟨hu, hp₀_IJ.2⟩)
  have hV_pos : ∀ v ∈ J, 0 < deriv V v := fun v hv ↦
    (hV_deriv v hv).symm ▸ canonPsi_pos hS p₀ c₂ (hsub ⟨hp₀_IJ.1, hv⟩)
  obtain ⟨hIbar_open, hIbar_conv, hU_diffeo⟩ :=
    smoothDiffeoOn1D_of_deriv_pos (f := U) hI_open hI_conv hU_cd hU_pos
  obtain ⟨hJbar_open, hJbar_conv, hV_diffeo⟩ :=
    smoothDiffeoOn1D_of_deriv_pos (f := V) hJ_open hJ_conv hV_cd hV_pos
  refine ⟨I, J, U '' I, V '' J, U, Function.invFunOn U I, V, Function.invFunOn V J,
    hI_open, hI_conv, hJ_open, hJ_conv, hp₀_IJ, hsub,
    hIbar_open, hIbar_conv, hJbar_open, hJbar_conv,
    ⟨⟨p₀.1, hp₀_IJ.1, hU0⟩, ⟨p₀.2, hp₀_IJ.2, hV0⟩⟩,
    hU_diffeo, hV_diffeo, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hU0, hV0,
    isPrincipalParamOn_reparam hz hU_diffeo hV_diffeo hsub,
    isGeneralTypeOn_reparam hz hgen hU_diffeo hV_diffeo hsub,
    ⟨⟨p₀.1, hp₀_IJ.1, hU0⟩, ⟨p₀.2, hp₀_IJ.2, hV0⟩⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨hu', hv'⟩
  set u := Function.invFunOn U I u'; set v := Function.invFunOn V J v'
  have hu : u ∈ I := hU_diffeo.2.2.2.2.2.1 hu'; have hv : v ∈ J := hV_diffeo.2.2.2.2.2.1 hv'
  have hUu : U u = u' := hU_diffeo.2.2.2.2.2.2.2 u' hu'
  have hVv : V v = v' := hV_diffeo.2.2.2.2.2.2.2 v' hv'
  have hPhi := canonPhi_reparam hz hgen hU_diffeo hV_diffeo hI_conv hJ_conv hsub
    hp₀_IJ.1 hu hp₀_IJ.2 hv c₁
  have hPsi := canonPsi_reparam hz hgen hU_diffeo hV_diffeo hI_conv hJ_conv hsub
    hp₀_IJ.1 hu hp₀_IJ.2 hv c₂
  rw [hU0, hV0, hUu, hVv] at hPhi hPsi
  exact ⟨by rw [hPhi, canonPhi_indep_v hz hgen hJ_open hJ_conv hsub hp₀_IJ c₁ hu hv,
      abs_of_pos (hU_pos u hu), hU_deriv u hu,
      div_self (canonPhi_pos hS p₀ c₁ (hsub (Set.mk_mem_prod hu hp₀_IJ.2))).ne'],
    by rw [hPsi, canonPsi_indep_u hz hgen hI_open hI_conv hsub hp₀_IJ c₂ hu hv,
      abs_of_pos (hV_pos v hv), hV_deriv v hv,
      div_self (canonPsi_pos hS p₀ c₂ (hsub (Set.mk_mem_prod hp₀_IJ.1 hv))).ne']⟩

end ExistenceTheorem

end Papers.arxiv_2605_08367
