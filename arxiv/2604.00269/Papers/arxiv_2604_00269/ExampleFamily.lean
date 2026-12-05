/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iason Efraimidis, Rodrigo Hernández,
   "Harmonic mappings, univalence criteria and a theorem of Lehtinen", arXiv:2604.00269,
   https://arxiv.org/abs/2604.00269, DOI: https://doi.org/10.1007/s41478-026-01157-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00269.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Conformal.Schwarzian

/-!
# Hyperbolic Derivative Identities and the Extremal Family $f_\alpha = h_\alpha +
\overline{g_\alpha}$

This module establishes basic modulus and germ-invariance properties of the hyperbolic derivative
$\omega^*$, affine postcomposition invariance of the harmonic order operator $A_f$, and the
analyticity, harmonicity, derivatives, dilatation, sense-preservation, local univalence,
pre-Schwarzian, harmonic Schwarzian, and $\alpha = 1$ specializations of the Wang--Liu--Rasila--Sun
extremal family $f_\alpha = h_\alpha + \overline{g_\alpha}$ on `Metric.ball (0 : ℂ) 1` from
I. Efraimidis and R. Hernández, *"Harmonic mappings, univalence criteria and a theorem of
Lehtinen"* (`arXiv:2604.00269v2`).

## Main declarations

* `Papers.arxiv_2604_00269.norm_hyperbolicDeriv`,
  `Papers.arxiv_2604_00269.norm_hyperbolicDeriv_of_mem_ball`,
  `Papers.arxiv_2604_00269.hyperbolicDeriv_congr`: modulus formulas and local germ invariance for
  the hyperbolic derivative $\omega^*$.
* `Papers.arxiv_2604_00269.harmonicOrder_planarRealLinear_comp`,
  `Papers.arxiv_2604_00269.harmonicOrder_add_const_mul_conj`: affine postcomposition invariance
  of the harmonic order operator $A_f$.
* `Papers.arxiv_2604_00269.analyticOnNhd_exampleH`,
  `Papers.arxiv_2604_00269.analyticOnNhd_exampleG`,
  `Papers.arxiv_2604_00269.harmonicOnNhd_exampleF`,
  `Papers.arxiv_2604_00269.deriv_exampleH`, `Papers.arxiv_2604_00269.deriv_exampleG`,
  `Papers.arxiv_2604_00269.harmonicDilatation_exampleF`,
  `Papers.arxiv_2604_00269.isSensePreservingOn_exampleF`,
  `Papers.arxiv_2604_00269.isLocallyUnivalentOn_exampleF`,
  `Papers.arxiv_2604_00269.logDeriv_deriv_exampleH`,
  `Papers.arxiv_2604_00269.schwarzian_exampleH`,
  `Papers.arxiv_2604_00269.harmonicSchwarzian_exampleF`: analytical properties and Schwarzian
  derivatives of the extremal family $f_\alpha = h_\alpha + \overline{g_\alpha}$.
* `Papers.arxiv_2604_00269.exampleH_one`, `Papers.arxiv_2604_00269.exampleG_one`,
  `Papers.arxiv_2604_00269.exampleF_one`,
  `Papers.arxiv_2604_00269.exampleH_one_sub_exampleG_one`,
  `Papers.arxiv_2604_00269.harmonicDilatation_exampleF_one`: explicit formulas at $\alpha = 1$.

## Source correspondence

* Section 2 (L168--179): `one_sub_mem_slitPlane`, `analyticOnNhd_exampleH`,
  `analyticOnNhd_exampleG`, `harmonicOnNhd_exampleF`, `deriv_exampleH`, `deriv_exampleH_ne_zero`,
  `deriv_exampleG`, `harmonicDilatation_exampleF`, `isSensePreservingOn_exampleF`,
  `isLocallyUnivalentOn_exampleF`, `logDeriv_deriv_exampleH`, `schwarzian_exampleH`,
  `harmonicSchwarzian_exampleF`.
* Section 3 (L226--231): `exampleH_one`, `exampleG_one`, `exampleF_one`,
  `exampleH_one_sub_exampleG_one`, `harmonicDilatation_exampleF_one`.
* Section 4 (L247--258): `norm_hyperbolicDeriv`, `norm_hyperbolicDeriv_of_mem_ball`,
  `hyperbolicDeriv_congr`, `harmonicOrder_planarRealLinear_comp`,
  `harmonicOrder_add_const_mul_conj`.
-/

public section

namespace Papers.arxiv_2604_00269

open Complex Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate

/-! ### Hyperbolic derivative and harmonic order invariance lemmas -/

section HarmonicOrderLemmas

/-- Modulus formula for `hyperbolicDeriv` on the unit disc. -/
theorem norm_hyperbolicDeriv (ω : ℂ → ℂ) (z : ℂ) :
    ‖hyperbolicDeriv ω z‖ =
      |1 - ‖z‖ ^ 2| * ‖deriv ω z‖ / |1 - ‖ω z‖ ^ 2| := by
  simp only [hyperbolicDeriv_apply, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Modulus formula for `hyperbolicDeriv` when `z, ω z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_hyperbolicDeriv_of_mem_ball {ω : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hωz : ω z ∈ ball (0 : ℂ) 1) :
    ‖hyperbolicDeriv ω z‖ = (1 - ‖z‖ ^ 2) * ‖deriv ω z‖ / (1 - ‖ω z‖ ^ 2) := by
  rw [norm_hyperbolicDeriv, abs_of_pos (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]),
    abs_of_pos (by nlinarith [mem_ball_zero_iff.mp hωz, norm_nonneg (ω z)])]

/-- Germ invariance of `hyperbolicDeriv`. -/
theorem hyperbolicDeriv_congr {ω₁ ω₂ : ℂ → ℂ} {z : ℂ} (h : ω₁ =ᶠ[𝓝 z] ω₂) :
    hyperbolicDeriv ω₁ z = hyperbolicDeriv ω₂ z := by
  rw [hyperbolicDeriv_apply, hyperbolicDeriv_apply, h.deriv_eq, h.eq_of_nhds]

/-- Affine postcomposition invariance of the harmonic order operator `harmonicOrder` for
`w ↦ α * w + β * conj w` with `‖α‖^2 - ‖β‖^2 ≠ 0`. -/
theorem harmonicOrder_planarRealLinear_comp {α β : ℂ} (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 ≠ 0)
    (f : ℂ → ℂ) (z : ℂ) :
    harmonicOrder (fun w ↦ Complex.planarRealLinear α β (f w)) z = harmonicOrder f z := by
  rw [harmonicOrder_apply, Complex.harmonicPreSchwarzian_planarRealLinear_comp h,
    harmonicOrder_apply]

/-- Affine postcomposition invariance of `harmonicOrder` under `f + a * conj f` (`‖a‖ ≠ 1`). -/
theorem harmonicOrder_add_const_mul_conj {a : ℂ} (ha : ‖a‖ ≠ 1) (f : ℂ → ℂ) (z : ℂ) :
    harmonicOrder (fun w ↦ f w + a * conj (f w)) z = harmonicOrder f z := by
  rw [harmonicOrder_apply, Complex.harmonicPreSchwarzian_add_const_mul_conj ha,
    harmonicOrder_apply]

end HarmonicOrderLemmas

/-! ### Analytical properties of the extremal family $f_\alpha = h_\alpha + \overline{g_\alpha}$ -/

section ExplicitExampleAnalysis

/-- On `Metric.ball (0 : ℂ) 1`, `1 - z` lies in the open right half-plane and hence in
`Complex.slitPlane`. -/
theorem one_sub_mem_slitPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- Analyticity of `exampleH α` on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_exampleH (α : ℝ) : AnalyticOnNhd ℂ (exampleH α) (ball (0 : ℂ) 1) := by
  intro z hz
  have hslit : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane hz
  have hsub : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w) z := analyticAt_const.sub analyticAt_id
  have hcpow : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w) ^ (α : ℂ)) z :=
    AnalyticAt.cpow hsub analyticAt_const hslit
  have hfn : (fun w : ℂ ↦ (1 - (1 - w) ^ (α : ℂ)) * (α : ℂ)⁻¹) = exampleH α := by
    ext w; rw [exampleH_apply, div_eq_mul_inv]
  rw [← hfn]
  exact (analyticAt_const.sub hcpow).mul analyticAt_const

/-- Analyticity of `exampleG α` on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_exampleG (α : ℝ) : AnalyticOnNhd ℂ (exampleG α) (ball (0 : ℂ) 1) := by
  intro z hz
  have hslit : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane hz
  have hsub : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w) z := analyticAt_const.sub analyticAt_id
  have hcpow : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w) ^ (α : ℂ)) z :=
    AnalyticAt.cpow hsub analyticAt_const hslit
  have hlin : AnalyticAt ℂ (fun w : ℂ ↦ 1 + (α : ℂ) * w) z :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hfn :
      (fun w : ℂ ↦ (1 - (1 + (α : ℂ) * w) * (1 - w) ^ (α : ℂ)) * ((α : ℂ) * (1 + (α : ℂ)))⁻¹) =
        exampleG α := by
    ext w; rw [exampleG_apply, div_eq_mul_inv]
  rw [← hfn]
  exact (analyticAt_const.sub (hlin.mul hcpow)).mul analyticAt_const

/-- Harmonicity of `exampleF α` on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_exampleF (α : ℝ) : HarmonicOnNhd (exampleF α) (ball (0 : ℂ) 1) := by
  rw [exampleF_def]
  exact Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
    (analyticOnNhd_exampleH α) (analyticOnNhd_exampleG α)

/-- Derivative formula $h_\alpha'(z) = (1 - z)^{\alpha - 1}$ for $\alpha \neq 0$ on
`Metric.ball (0 : ℂ) 1`. -/
theorem deriv_exampleH {α : ℝ} (hα : α ≠ 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (exampleH α) z = (1 - z) ^ ((α : ℂ) - 1) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hslit : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane hz
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z :=
    ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).congr_deriv (by ring)
  have hcpow : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ (α : ℂ))
      ((α : ℂ) * (1 - z) ^ ((α : ℂ) - 1) * (-1)) z :=
    hsub.cpow_const hslit
  have hh : HasDerivAt (fun w : ℂ ↦ (1 - (1 - w) ^ (α : ℂ)) / (α : ℂ))
      ((0 - ((α : ℂ) * (1 - z) ^ ((α : ℂ) - 1) * (-1))) / (α : ℂ)) z :=
    ((hasDerivAt_const z (1 : ℂ)).sub hcpow).div_const (α : ℂ)
  rw [exampleH_def, hh.deriv]
  field_simp [hαc]
  ring

/-- Nonvanishing of $h_\alpha'(z)$ on `Metric.ball (0 : ℂ) 1` for $\alpha \neq 0$. -/
theorem deriv_exampleH_ne_zero {α : ℝ} (hα : α ≠ 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (exampleH α) z ≠ 0 := by
  rw [deriv_exampleH hα hz]
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz)))

/-- Derivative formula $g_\alpha'(z) = z (1 - z)^{\alpha - 1}$ for $\alpha \neq 0$, $\alpha \neq -1$
on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_exampleG {α : ℝ} (hα : α ≠ 0) (hα1 : 1 + α ≠ 0) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (exampleG α) z = z * (1 - z) ^ ((α : ℂ) - 1) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have h1αc : 1 + (α : ℂ) ≠ 0 := by
    simpa only [← Complex.ofReal_one, ← Complex.ofReal_add] using Complex.ofReal_ne_zero.mpr hα1
  have hden : (α : ℂ) * (1 + (α : ℂ)) ≠ 0 := mul_ne_zero hαc h1αc
  have hslit : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane hz
  have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z :=
    ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).congr_deriv (by ring)
  have hcpow : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ (α : ℂ))
      ((α : ℂ) * (1 - z) ^ ((α : ℂ) - 1) * (-1)) z :=
    hsub.cpow_const hslit
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 + (α : ℂ) * w) (α : ℂ) z :=
    ((hasDerivAt_const z (1 : ℂ)).add ((hasDerivAt_id z).const_mul (α : ℂ))).congr_deriv (by ring)
  have hprod := hlin.mul hcpow
  have hg :
      HasDerivAt (fun w : ℂ ↦ (1 - (1 + (α : ℂ) * w) * (1 - w) ^ (α : ℂ)) /
          ((α : ℂ) * (1 + (α : ℂ))))
        ((0 - ((α : ℂ) * (1 - z) ^ (α : ℂ) +
          (1 + (α : ℂ) * z) * ((α : ℂ) * (1 - z) ^ ((α : ℂ) - 1) * (-1)))) /
          ((α : ℂ) * (1 + (α : ℂ)))) z :=
    ((hasDerivAt_const z (1 : ℂ)).sub hprod).div_const _
  rw [exampleG_def, hg.deriv]
  have hpow_rel : (1 - z) ^ (α : ℂ) = (1 - z) * (1 - z) ^ ((α : ℂ) - 1) := by
    conv_lhs => rw [show (α : ℂ) = 1 + ((α : ℂ) - 1) by ring, Complex.cpow_add _ _ hne,
      Complex.cpow_one]
  rw [hpow_rel]
  field_simp [hαc, h1αc, hden]
  ring

/-- The dilatation of $f_\alpha$ on `Metric.ball (0 : ℂ) 1` is $\omega_\alpha(z) = z$. -/
theorem harmonicDilatation_exampleF {α : ℝ} (hα : α ≠ 0) (hα1 : 1 + α ≠ 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.harmonicDilatation (exampleF α) z = z := by
  have hh := ((analyticOnNhd_exampleH α) z hz).differentiableAt
  have hg := ((analyticOnNhd_exampleG α) z hz).differentiableAt
  rw [exampleF_def α, Complex.harmonicDilatation_add_conj hh hg,
    deriv_exampleG hα hα1 hz, deriv_exampleH hα hz]
  have hne : (1 - z) ^ ((α : ℂ) - 1) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz)))
  field_simp [hne]

/-- For $\alpha > 0$, `exampleF α` is sense-preserving on `Metric.ball (0 : ℂ) 1`. -/
theorem isSensePreservingOn_exampleF {α : ℝ} (hα : 0 < α) :
    Complex.IsSensePreservingOn (exampleF α) (ball (0 : ℂ) 1) := by
  have hα0 : α ≠ 0 := hα.ne'
  have h1α : 1 + α ≠ 0 := by linarith
  rw [exampleF_def α, Complex.isSensePreservingOn_add_conj_iff
    (fun z hz ↦ ((analyticOnNhd_exampleH α) z hz).differentiableAt)
    (fun z hz ↦ ((analyticOnNhd_exampleG α) z hz).differentiableAt)]
  intro z hz
  rw [deriv_exampleG hα0 h1α hz, deriv_exampleH hα0 hz, norm_mul]
  have hpos : 0 < ‖(1 - z) ^ ((α : ℂ) - 1)‖ := by
    rw [norm_pos_iff]
    exact Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz)))
  calc
    ‖z‖ * ‖(1 - z) ^ ((α : ℂ) - 1)‖ < 1 * ‖(1 - z) ^ ((α : ℂ) - 1)‖ :=
      mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hz) hpos
    _ = ‖(1 - z) ^ ((α : ℂ) - 1)‖ := one_mul _

/-- For $\alpha > 0$, `exampleF α` is locally univalent on `Metric.ball (0 : ℂ) 1`. -/
theorem isLocallyUnivalentOn_exampleF {α : ℝ} (hα : 0 < α) :
    Complex.IsLocallyUnivalentOn (exampleF α) (ball (0 : ℂ) 1) := by
  rw [Complex.isLocallyUnivalentOn_iff_forall_complexJacobian_ne_zero (harmonicOnNhd_exampleF α)]
  have hsp :=
    Complex.isSensePreservingOn_iff_complexJacobian_pos.mp (isSensePreservingOn_exampleF hα)
  exact fun z hz ↦ (hsp z hz).ne'

/-- Pre-Schwarzian derivative $P h_\alpha(z) = \frac{1 - \alpha}{1 - z}$ on
`Metric.ball (0 : ℂ) 1`. -/
theorem logDeriv_deriv_exampleH {α : ℝ} (hα : α ≠ 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    logDeriv (deriv (exampleH α)) z = (1 - (α : ℂ)) / (1 - z) := by
  have hslit : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane hz
  have h1z : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hev : deriv (exampleH α) =ᶠ[𝓝 z] fun w ↦ (1 - w) ^ ((α : ℂ) - 1) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact deriv_exampleH hα hw
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z :=
    ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).congr_deriv (by ring)
  have hd_cpow : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ ((α : ℂ) - 1))
      (((α : ℂ) - 1) * (1 - z) ^ ((α : ℂ) - 1 - 1) * (-1)) z :=
    hsub.cpow_const hslit
  have hd_eq : deriv (deriv (exampleH α)) z =
      ((α : ℂ) - 1) * (1 - z) ^ ((α : ℂ) - 1 - 1) * (-1) := by
    rw [hev.deriv_eq, hd_cpow.deriv]
  rw [logDeriv_apply, hd_eq, deriv_exampleH hα hz]
  have hpow_rel : (1 - z) ^ ((α : ℂ) - 1) = (1 - z) * (1 - z) ^ ((α : ℂ) - 1 - 1) := by
    conv_lhs => rw [show (α : ℂ) - 1 = 1 + ((α : ℂ) - 1 - 1) by ring, Complex.cpow_add _ _ h1z,
      Complex.cpow_one]
  have hne2 : (1 - z) ^ ((α : ℂ) - 1 - 1) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h1z)
  rw [hpow_rel]
  field_simp [h1z, hne2]
  ring

/-- Schwarzian derivative $S h_\alpha(z) = \frac{1 - \alpha^2}{2(1 - z)^2}$ on
`Metric.ball (0 : ℂ) 1`. -/
theorem schwarzian_exampleH {α : ℝ} (hα : α ≠ 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    TauCeti.schwarzian (exampleH α) z = (1 - (α : ℂ) ^ 2) / (2 * (1 - z) ^ 2) := by
  have hh_an : AnalyticAt ℂ (exampleH α) z := analyticOnNhd_exampleH α z hz
  have hdh_ne : deriv (exampleH α) z ≠ 0 := deriv_exampleH_ne_zero hα hz
  rw [TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hh_an hdh_ne, logDeriv_deriv_exampleH hα hz]
  have hev : logDeriv (deriv (exampleH α)) =ᶠ[𝓝 z] fun w ↦ (1 - (α : ℂ)) * (1 - w)⁻¹ := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [logDeriv_deriv_exampleH hα hw, div_eq_mul_inv]
  have h1z : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz)
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z :=
    ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).congr_deriv (by ring)
  have hinv := (hasDerivAt_inv h1z).comp z hsub
  have hd : HasDerivAt (fun w : ℂ ↦ (1 - (α : ℂ)) * (1 - w)⁻¹)
      ((1 - (α : ℂ)) * (-((1 - z) ^ 2)⁻¹ * (-1))) z :=
    hinv.const_mul (1 - (α : ℂ))
  rw [hev.deriv_eq, hd.deriv]
  field_simp [h1z]
  ring

/-- Exact harmonic Schwarzian evaluation on `Metric.ball (0 : ℂ) 1`:
$S_{f_\alpha}(z) = \frac{1 - \alpha^2}{2(1-z)^2} + \frac{(1-\alpha)\bar z}{(1-|z|^2)(1-z)}
  - \frac{3\bar z^2}{2(1-|z|^2)^2}$. -/
theorem harmonicSchwarzian_exampleF {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.harmonicSchwarzian (exampleF α) z =
      (1 - (α : ℂ) ^ 2) / (2 * (1 - z) ^ 2) +
        (1 - (α : ℂ)) * conj z / (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - z)) -
        (3 / 2 : ℂ) * (conj z / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by
  have hα0 : α ≠ 0 := hα.ne'
  have h1α : 1 + α ≠ 0 := by linarith
  have hev_f : exampleF α =ᶠ[𝓝 z] fun w ↦ exampleH α w + conj (exampleG α w) :=
    Filter.Eventually.of_forall (fun w ↦ exampleF_apply α w)
  have hω_lt : ‖deriv (exampleG α) z / deriv (exampleH α) z‖ < 1 := by
    have heq := harmonicDilatation_exampleF hα0 h1α hz
    rw [show exampleF α = fun w ↦ exampleH α w + conj (exampleG α w) from exampleF_def α,
      Complex.harmonicDilatation_add_conj ((analyticOnNhd_exampleH α) z hz).differentiableAt
        ((analyticOnNhd_exampleG α) z hz).differentiableAt] at heq
    rw [heq]
    exact mem_ball_zero_iff.mp hz
  have hS := Complex.harmonicSchwarzian_add_conj_eq hev_f (analyticOnNhd_exampleH α z hz)
    (analyticOnNhd_exampleG α z hz) (deriv_exampleH_ne_zero hα0 hz) hω_lt
  dsimp only at hS
  have hev_ω : (fun w ↦ deriv (exampleG α) w / deriv (exampleH α) w) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have heq := harmonicDilatation_exampleF hα0 h1α hw
    rw [show exampleF α = fun u ↦ exampleH α u + conj (exampleG α u) from exampleF_def α,
      Complex.harmonicDilatation_add_conj ((analyticOnNhd_exampleH α) w hw).differentiableAt
        ((analyticOnNhd_exampleG α) w hw).differentiableAt] at heq
    exact heq
  have hωz : deriv (exampleG α) z / deriv (exampleH α) z = z := hev_ω.eq_of_nhds
  have hdω : deriv (fun w ↦ deriv (exampleG α) w / deriv (exampleH α) w) z = 1 := by
    rw [hev_ω.deriv_eq]; simp
  have hd2ω : iteratedDeriv 2 (fun w ↦ deriv (exampleG α) w / deriv (exampleH α) w) z = 0 := by
    rw [hev_ω.iteratedDeriv_eq 2]; simp [iteratedDeriv_succ']
  rw [hS, hωz, hdω, hd2ω, schwarzian_exampleH hα0 hz, logDeriv_deriv_exampleH hα0 hz]
  have h1z : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz)
  have hz1 : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hz1c : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz1
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, mul_one, sub_zero,
    one_mul]
  field_simp [h1z, hz1c]

/-- Specialization $h_1(z) = z$ of the analytic part of the extremal family at $\alpha = 1$. -/
@[simp]
theorem exampleH_one (z : ℂ) : exampleH 1 z = z := by
  simp [exampleH_apply]

/-- Specialization $g_1(z) = z^2 / 2$ of the co-analytic part of the extremal family at
$\alpha = 1$. -/
@[simp]
theorem exampleG_one (z : ℂ) : exampleG 1 z = z ^ 2 / 2 := by
  simp only [exampleG_apply, Complex.ofReal_one, Complex.cpow_one]
  ring

/-- Specialization $f_1(z) = z + \frac{1}{2}\overline{z^2}$ of the extremal family at
$\alpha = 1$. -/
@[simp]
theorem exampleF_one (z : ℂ) : exampleF 1 z = z + (1 / 2 : ℂ) * conj (z ^ 2) := by
  simp only [exampleF_apply, exampleH_one, exampleG_one, map_div₀, map_ofNat]
  ring

/-- Horizontal shear identity $h_1(z) - g_1(z) = z - z^2 / 2$ for the extremal map $f_1$. -/
theorem exampleH_one_sub_exampleG_one (z : ℂ) :
    exampleH 1 z - exampleG 1 z = z - z ^ 2 / 2 := by
  simp only [exampleH_one, exampleG_one]

/-- The dilatation of $f_1$ on `Metric.ball (0 : ℂ) 1` is the identity $\omega_1(z) = z$. -/
theorem harmonicDilatation_exampleF_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.harmonicDilatation (exampleF 1) z = z :=
  harmonicDilatation_exampleF one_ne_zero (by norm_num) hz

end ExplicitExampleAnalysis

end Papers.arxiv_2604_00269
