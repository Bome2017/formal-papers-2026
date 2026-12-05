module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hennessy, Nikola Popović, Zak
   Sattar, "A minimal model for rate-induced tipping to extinction", arXiv:2610.12319 (v1),
   https://arxiv.org/abs/2610.12319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_12319.FoldedSaddleSeparatrix

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Monotonicity, Continuity, and Second-Order Asymptotics of `phiCross`

Establishes strict monotonicity and continuity of the folded-saddle separatrix crossing height
`\phi_{\mathrm{cross}}(a, r)` on `[0, r_{\mathrm{sep}}(a)]`, together with its second-order
`r \to 0^+` expansion `\phi_{\mathrm{cross}}(a, r) = (2 - a)^{-1} + \frac{2}{(1 - a)(2 - a)} r
- \frac{4}{(1 - a)^2} r^2 + O(r^3)` via linear barrier squeezing in `(u, \phi)` coordinates.

## Main declarations

- `Papers.arxiv_2610_12319.phiCrossApprox2`: quadratic approximation in `r` to
  `\phi_{\mathrm{cross}}(a, r)`.
- `Papers.arxiv_2610_12319.sepRHS_strictAnti_phi`, `sepRHS_strictMono_r`: exact directional
  monotonicity of `sepRHS a r u \phi` in `\phi` and `r`.
- `Papers.arxiv_2610_12319.sepPhi_lt_of_lt`, `phiCross_strictMono`: strict monotonicity of
  `r \mapsto \mathrm{sepPhi}(a, r, u)` and `r \mapsto \phi_{\mathrm{cross}}(a, r)`.
- `Papers.arxiv_2610_12319.phiCross_sub_approx2_bound`, `phiCross_asymptotic2`,
  `phiCross_asymptotic`: `O(r^3)` and `O(r^2)` asymptotics of `\phi_{\mathrm{cross}}(a, r)`.
- `Papers.arxiv_2610_12319.phiCross_continuousOn`: continuity of `\phi_{\mathrm{cross}}(a, \cdot)`
  on `[0, r_{\mathrm{sep}}(a)]`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.12319v1`), Section 5
and Appendix A.6.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2610_12319

/-! ### 1. Quadratic Crossing Approximation and Monotonicity of `sepRHS` -/

section StructuralMonotonicity

/-- Second-order Taylor approximation in `r` to the separatrix crossing height
`\phi_{\mathrm{cross}}(a, r)`. -/
noncomputable def phiCrossApprox2 (a r : ℝ) : ℝ :=
  (2 - a)⁻¹ + 2 / ((1 - a) * (2 - a)) * r - 4 / (1 - a) ^ 2 * r ^ 2

theorem phiCrossApprox2_def (a r : ℝ) :
    phiCrossApprox2 a r =
      (2 - a)⁻¹ + 2 / ((1 - a) * (2 - a)) * r - 4 / (1 - a) ^ 2 * r ^ 2 := (rfl)

private lemma fsQuad_factor {a r u : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r)
    (hr : r ≤ fsRateBound a) :
    (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a =
      (1 + 2 * r) * (u - fsUMinus a r) * (u - fsUPlus a r) := by
  have hdisc : 0 ≤ fsDisc a r := (lt_trans (by positivity) (fsDisc_lower_bound ha0 ha1 hr0 hr)).le
  have hden : 1 + 2 * r ≠ 0 := by positivity
  have hsum : fsUMinus a r + fsUPlus a r = (1 + a * (1 + r)) / (1 + 2 * r) := by
    rw [fsUMinus_def, fsUPlus_def]; field_simp [hden]; ring
  have hprod : fsUMinus a r * fsUPlus a r = a / (1 + 2 * r) := by
    rw [fsUMinus_def, fsUPlus_def, div_mul_div_comm]
    rw [show (1 + a * (1 + r) - √(fsDisc a r)) * (1 + a * (1 + r) + √(fsDisc a r)) =
        (1 + a * (1 + r)) ^ 2 - √(fsDisc a r) ^ 2 by ring, Real.sq_sqrt hdisc, fsDisc_def]
    field_simp [hden]; ring
  rw [show (1 + 2 * r) * (u - fsUMinus a r) * (u - fsUPlus a r) =
      (1 + 2 * r) * (u ^ 2 - (fsUMinus a r + fsUPlus a r) * u + fsUMinus a r * fsUPlus a r)
    by ring, hsum, hprod]
  field_simp [hden]

private lemma sepDen_uniform_lower_bound {a r u₁ u φ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr0 : 0 < r) (hr : r ≤ sepRateBound a) (hu1 : fsUPlus a r < u₁) (hu_lo : u₁ ≤ u)
    (hu_hi : u ≤ 1) (hinv : (2 * u - a)⁻¹ < φ) :
    (u₁ - a) * ((1 + 2 * r) * (u₁ - fsUMinus a r) * (u₁ - fsUPlus a r) / 2) ≤
      sepDen a r u φ := by
  have hr_fs := hr.trans sepRateBound_le_fsRateBound
  have hbd := fsUPlus_bounds ha0 ha1 hr0 hr_fs
  have humin := fsUMinus_inadmissible ha0 ha1 hr0 hr_fs
  have h2u_pos : 0 < 2 * u - a := by linarith [hbd.1]
  have hpu : (2 * u - a)⁻¹ * u ≤ φ * u := by gcongr; linarith [hbd.2.2.1]
  have hmono : (1 - (2 * u - a)⁻¹ * u) * (u - 1) + r * u ≤ (1 - φ * u) * (u - 1) + r * u := by
    nlinarith [hu_hi]
  have hfold_eq : (2 * u - a) * ((1 - (2 * u - a)⁻¹ * u) * (u - 1) + r * u) =
      (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a := by
    linear_combination -u * (u - 1) * (mul_inv_cancel₀ h2u_pos.ne')
  have hfac_ge : (1 + 2 * r) * (u₁ - fsUMinus a r) * (u₁ - fsUPlus a r) ≤
      (1 + 2 * r) * (u - fsUMinus a r) * (u - fsUPlus a r) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by linarith) (by linarith) (mul_nonneg (by positivity) (by linarith [humin.2.1, hbd.1]))
  have hnum_nn : 0 ≤ (1 + 2 * r) * (u₁ - fsUMinus a r) * (u₁ - fsUPlus a r) := by
    have : 0 < u₁ - fsUMinus a r := by linarith [humin.2.1, hbd.1]
    positivity
  have hdiv := div_le_div₀ (hnum_nn.trans hfac_ge) hfac_ge h2u_pos (by linarith : 2 * u - a ≤ 2)
  rw [← fsQuad_factor (u := u) ha0 ha1 hr0.le hr_fs, ← hfold_eq,
    mul_div_cancel_left₀ _ h2u_pos.ne'] at hdiv
  rw [sepDen_def]
  exact mul_le_mul (by linarith) (hdiv.trans hmono) (by positivity) (by linarith [hbd.2.2.1])

/-- Exact monotonicity of `sepRHS` in `\phi`: for fixed `(a, r, u)`, `sepRHS a r u \phi` is
strictly decreasing in `\phi` on `sepDomain a r`. -/
theorem sepRHS_strictAnti_phi {a r u φ₁ φ₂ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) (hz₁ : (u, φ₁) ∈ sepDomain a r)
    (hz₂ : (u, φ₂) ∈ sepDomain a r) (hφ : φ₁ < φ₂) :
    sepRHS a r u φ₂ < sepRHS a r u φ₁ := by
  have hp₁ := sepDomain_mem_properties ha0 ha1 hr0 hr hz₁
  have hp₂ := sepDomain_mem_properties ha0 ha1 hr0 hr hz₂
  have hr_fs := hr.trans sepRateBound_le_fsRateBound
  have hpoly : 0 < (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a := by
    rw [fsQuad_factor ha0 ha1 hr0.le hr_fs]
    have := (fsUMinus_inadmissible ha0 ha1 hr0 hr_fs).2.1
    have := (fsUPlus_bounds ha0 ha1 hr0 hr_fs).1
    have := (mem_sepDomain_iff.mp hz₁).1
    exact mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  rw [sepRHS_def, sepRHS_def, div_lt_div_iff₀ hp₂.2.2.2.2.2.1 hp₁.2.2.2.2.2.1]
  have hid : r * (1 + a * φ₁ - 2 * φ₁ * u) * sepDen a r u φ₂ -
        r * (1 + a * φ₂ - 2 * φ₂ * u) * sepDen a r u φ₁ =
      r * (u - a) * (φ₂ - φ₁) * ((1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a) := by
    rw [sepDen_def, sepDen_def]; ring
  have hpos : 0 < r * (u - a) * (φ₂ - φ₁) * ((1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a) :=
    mul_pos (mul_pos (mul_pos hr0 hp₁.2.2.2.1) (sub_pos.mpr hφ)) hpoly
  linarith

/-- Exact monotonicity of `sepRHS` in `r`: for `u < 1` inside both domains, `sepRHS a r u \phi`
is strictly increasing in `r`. -/
theorem sepRHS_strictMono_r {a r₁ r₂ u φ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ sepRateBound a) (hu1 : u < 1)
    (hz₁ : (u, φ) ∈ sepDomain a r₁) (hz₂ : (u, φ) ∈ sepDomain a r₂) :
    sepRHS a r₁ u φ < sepRHS a r₂ u φ := by
  have hp₁ := sepDomain_mem_properties ha0 ha1 hr0 (hr₁₂.le.trans hr₂) hz₁
  have hp₂ := sepDomain_mem_properties ha0 ha1 (hr0.trans hr₁₂) hr₂ hz₂
  have h1φu : 0 < 1 - φ * u := by nlinarith [(mem_sepDomain_iff.mp hz₁).2.2.2, hp₁.2.2.2.1]
  have hN_neg : 1 + a * φ - 2 * φ * u < 0 := by linarith [(mem_sepDomain_iff.mp hz₁).2.2.1]
  rw [sepRHS_def, sepRHS_def, div_lt_div_iff₀ hp₁.2.2.2.2.2.1 hp₂.2.2.2.2.2.1]
  have hid : r₂ * (1 + a * φ - 2 * φ * u) * sepDen a r₁ u φ -
        r₁ * (1 + a * φ - 2 * φ * u) * sepDen a r₂ u φ =
      -(1 + a * φ - 2 * φ * u) * (u - a) * (r₂ - r₁) * (1 - φ * u) * (1 - u) := by
    rw [sepDen_def, sepDen_def]; ring
  have hpos : 0 < -(1 + a * φ - 2 * φ * u) * (u - a) * (r₂ - r₁) * (1 - φ * u) * (1 - u) :=
    mul_pos (mul_pos (mul_pos (mul_pos (neg_pos.mpr hN_neg) hp₁.2.2.2.1)
      (sub_pos.mpr hr₁₂)) h1φu) (sub_pos.mpr hu1)
  linarith

end StructuralMonotonicity

/-! ### 2. Strict Monotonicity of `sepPhi` and `phiCross` in `r` -/

section CrossingMonotonicity

private lemma sepRHS_one_eq {a r φ : ℝ} (ha1 : a < 1) (hr0 : r ≠ 0) :
    sepRHS a r 1 φ = (1 + a * φ - 2 * φ) / (1 - a) := by
  rw [sepRHS_def, sepDen_def]; field_simp [hr0, sub_ne_zero.mpr ha1.ne']; ring

private lemma sepRHS_sub_phi_le {a r u φ₁ φ₂ D₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) (hz₁ : (u, φ₁) ∈ sepDomain a r)
    (hz₂ : (u, φ₂) ∈ sepDomain a r) (hφ : φ₁ ≤ φ₂) (hu1 : u ≤ 1)
    (hD₀ : 0 < D₀) (hD₁ : D₀ ≤ sepDen a r u φ₁) (hD₂ : D₀ ≤ sepDen a r u φ₂) :
    sepRHS a r u φ₁ - sepRHS a r u φ₂ ≤ 4 * r / D₀ ^ 2 * (φ₂ - φ₁) := by
  have hp₁ := sepDomain_mem_properties ha0 ha1 hr0 hr hz₁
  have hp₂ := sepDomain_mem_properties ha0 ha1 hr0 hr hz₂
  have hr_fs := hr.trans sepRateBound_le_fsRateBound
  have hr_lt1 : r < 1 := by rw [sepRateBound_def] at hr; nlinarith [sq_nonneg (1 - a)]
  have hpoly_nn : 0 ≤ (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a := by
    rw [fsQuad_factor ha0 ha1 hr0.le hr_fs]
    have := (fsUMinus_inadmissible ha0 ha1 hr0 hr_fs).2.1
    have := (fsUPlus_bounds ha0 ha1 hr0 hr_fs).1; have := (mem_sepDomain_iff.mp hz₁).1
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  have hpoly_le : (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a ≤ 4 := by
    have : 0 < u := by linarith [hp₁.2.2.2.1]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + a * (1 + r)) this.le]
  have hid : sepRHS a r u φ₁ - sepRHS a r u φ₂ =
      r * (u - a) * (φ₂ - φ₁) * ((1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a) /
        (sepDen a r u φ₁ * sepDen a r u φ₂) := by
    rw [sepRHS_def, sepRHS_def]; field_simp [hp₁.2.2.2.2.2.1.ne', hp₂.2.2.2.2.2.1.ne']
    rw [sepDen_def, sepDen_def]; ring
  have h1 := mul_le_mul (by linarith : u - a ≤ 1) hpoly_le hpoly_nn zero_le_one
  have hnum := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ r * (φ₂ - φ₁))
  rw [hid]
  calc _ ≤ 4 * r * (φ₂ - φ₁) / (sepDen a r u φ₁ * sepDen a r u φ₂) :=
        div_le_div_of_nonneg_right (by linarith) (mul_pos hp₁.2.2.2.2.2.1 hp₂.2.2.2.2.2.1).le
    _ ≤ 4 * r * (φ₂ - φ₁) / D₀ ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr hφ))
          (sq_pos_of_pos hD₀) (by nlinarith)
    _ = 4 * r / D₀ ^ 2 * (φ₂ - φ₁) := by ring

private lemma sepRHS_sub_r_lb {a r₁ r₂ u φ c₁ c₂ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ sepRateBound a) (hu1 : u < 1)
    (hz₁ : (u, φ) ∈ sepDomain a r₁) (hz₂ : (u, φ) ∈ sepDomain a r₂)
    (hc₁₀ : 0 ≤ c₁) (hc₁ : c₁ ≤ -(1 + a * φ - 2 * φ * u))
    (hc₂₀ : 0 ≤ c₂) (hc₂ : c₂ ≤ 1 - φ * u) :
    c₁ * (r₂ - r₁) * c₂ * (1 - u) / (r₁ * r₂) ≤ sepRHS a r₂ u φ - sepRHS a r₁ u φ := by
  have hr₂_pos : 0 < r₂ := hr₁.trans hr₁₂
  have hp₁ := sepDomain_mem_properties ha0 ha1 hr₁ (hr₁₂.le.trans hr₂) hz₁
  have hp₂ := sepDomain_mem_properties ha0 ha1 hr₂_pos hr₂ hz₂
  have hxa := hp₁.2.2.2.1
  have hφ_pos := hp₁.2.2.1
  have hφ_lt1 : φ < 1 := (mem_sepDomain_iff.mp hz₁).2.2.2
  have hG₁ : 0 < (1 - φ * u) * (u - 1) + r₁ * u := by
    have h := hp₁.2.2.2.2.2.1; rw [sepDen_def] at h; exact pos_of_mul_pos_right h hxa.le
  have hG₂ : 0 < (1 - φ * u) * (u - 1) + r₂ * u := by
    have h := hp₂.2.2.2.2.2.1; rw [sepDen_def] at h; exact pos_of_mul_pos_right h hxa.le
  have h1φu : 0 < 1 - φ * u := by nlinarith
  have hden_pos : 0 < (u - a) * ((1 - φ * u) * (u - 1) + r₁ * u) *
      ((1 - φ * u) * (u - 1) + r₂ * u) := by positivity
  have hden_ub : (u - a) * ((1 - φ * u) * (u - 1) + r₁ * u) *
      ((1 - φ * u) * (u - 1) + r₂ * u) ≤ r₁ * r₂ := by
    have hG₁_le : (1 - φ * u) * (u - 1) + r₁ * u ≤ r₁ := by nlinarith
    have hG₂_le : (1 - φ * u) * (u - 1) + r₂ * u ≤ r₂ := by nlinarith
    calc _ ≤ 1 * r₁ * r₂ := by gcongr; linarith
      _ = r₁ * r₂ := by ring
  rw [show sepRHS a r₂ u φ - sepRHS a r₁ u φ =
      -(1 + a * φ - 2 * φ * u) * (r₂ - r₁) * (1 - φ * u) * (1 - u) /
        ((u - a) * ((1 - φ * u) * (u - 1) + r₁ * u) *
          ((1 - φ * u) * (u - 1) + r₂ * u)) by
    rw [sepRHS_def, sepRHS_def, sepDen_def, sepDen_def]
    have h1 : (u - a) * ((1 - φ * u) * (u - 1) + r₁ * u) ≠ 0 := by positivity
    have h2 : (u - a) * ((1 - φ * u) * (u - 1) + r₂ * u) ≠ 0 := by positivity
    rw [div_sub_div _ _ h2 h1, div_eq_div_iff (mul_ne_zero h2 h1) hden_pos.ne']
    ring]
  have h1u_nn : 0 ≤ 1 - u := (sub_pos.mpr hu1).le
  have hr12_nn : 0 ≤ r₂ - r₁ := (sub_pos.mpr hr₁₂).le
  have hN_nn : 0 ≤ -(1 + a * φ - 2 * φ * u) := hc₁₀.trans hc₁
  calc c₁ * (r₂ - r₁) * c₂ * (1 - u) / (r₁ * r₂)
      ≤ -(1 + a * φ - 2 * φ * u) * (r₂ - r₁) * (1 - φ * u) * (1 - u) / (r₁ * r₂) := by gcongr
    _ ≤ _ := by gcongr

private lemma sepPhi_lt_Ico {a r₁ r₂ u : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ sepRateBound a) (hu : u ∈ Ico (fsUPlus a r₁) 1) :
    sepPhi a r₁ u < sepPhi a r₂ u := by
  have hr₁ : r₁ ≤ sepRateBound a := hr₁₂.le.trans hr₂
  have hr₂_pos : 0 < r₂ := hr0.trans hr₁₂
  have hr₁_fs := hr₁.trans sepRateBound_le_fsRateBound
  have hbd₁ := fsUPlus_bounds ha0 ha1 hr0 hr₁_fs
  obtain ⟨hs₁_sing, _, hs₁_Ioc⟩ := isSeparatrixGraph_iff.mp (sepPhi_spec ha0 ha1 hr0 hr₁)
  obtain ⟨_, _, hs₂_Ioc⟩ := isSeparatrixGraph_iff.mp (sepPhi_spec ha0 ha1 hr₂_pos hr₂)
  set u₁ := fsUPlus a r₁
  have hu₂_lt_u₁ : fsUPlus a r₂ < u₁ :=
    fsUPlus_strictAnti ha0 ha1 ⟨hr0.le, hr₁_fs⟩
      ⟨hr₂_pos.le, hr₂.trans sepRateBound_le_fsRateBound⟩ hr₁₂
  have h0_lt : sepPhi a r₁ u₁ < sepPhi a r₂ u₁ := by
    rw [sepPhi_at_fsUPlus ha0 ha1 hr0 hr₁, fsPhiPlus_def]
    exact (sepDomain_mem_properties ha0 ha1 hr₂_pos hr₂
      (hs₂_Ioc u₁ ⟨hu₂_lt_u₁, by linarith [hbd₁.2.1]⟩).1).2.1
  let w : ℝ → ℝ := fun t ↦ sepPhi a r₁ (u₁ + t) - sepPhi a r₂ (u₁ + t)
  let w' : ℝ → ℝ := fun t ↦
    if t = 0 then fsVecMinusSnd a r₁ - sepRHS a r₂ u₁ (sepPhi a r₂ u₁)
    else sepRHS a r₁ (u₁ + t) (sepPhi a r₁ (u₁ + t)) -
      sepRHS a r₂ (u₁ + t) (sepPhi a r₂ (u₁ + t))
  have hw_Ico : ∀ t ∈ Ico 0 (1 - u₁), w t < 0 := by
    refine ODE.lt_of_hasDerivWithinAt_neg_of_ge (y' := w') (T := 1 - u₁) (B := 0) ?_
      (by simpa [w] using sub_neg.mpr h0_lt) ?_
    · intro s hs
      have hsub : HasDerivAt (fun t : ℝ ↦ u₁ + t) 1 s := by
        simpa using (hasDerivAt_const s u₁).fun_add (hasDerivAt_id s)
      have hd2 := (hs₂_Ioc (u₁ + s) ⟨by linarith [hs.1, hu₂_lt_u₁], by linarith [hs.2]⟩).2
      have hd1 : HasDerivAt (sepPhi a r₁)
          (if s = 0 then fsVecMinusSnd a r₁
            else sepRHS a r₁ (u₁ + s) (sepPhi a r₁ (u₁ + s))) (u₁ + s) := by
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · simpa only [↓reduceIte, add_zero] using
            (hs₁_sing.contDiffAt.differentiableAt one_ne_zero).hasDerivAt.congr_deriv
              hs₁_sing.deriv
        · simpa only [hs_pos.ne', ↓reduceIte] using
            (hs₁_Ioc (u₁ + s) ⟨by linarith, by linarith [hs.2]⟩).2
      refine ((hd1.comp s hsub).sub (hd2.comp s hsub)).hasDerivWithinAt.congr_deriv ?_
      split_ifs with h0 <;> simp [w', h0]
    · intro s hs hge
      have hs_pos : 0 < s := by
        rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · exfalso; dsimp [w] at hge; rw [add_zero] at hge; linarith
        · exact hgt
      set x := u₁ + s
      have hm1 := (hs₁_Ioc x ⟨by linarith, by linarith [hs.2]⟩).1
      have hm2 := (hs₂_Ioc x ⟨by linarith [hu₂_lt_u₁], by linarith [hs.2]⟩).1
      have hm21 : (x, sepPhi a r₂ x) ∈ sepDomain a r₁ := by
        rw [mem_sepDomain_iff] at hm2 ⊢; exact ⟨by linarith, by linarith [hs.2], hm2.2.2⟩
      have hφ_le : sepPhi a r₂ x ≤ sepPhi a r₁ x := by dsimp [w] at hge; linarith
      have hle_rhs : sepRHS a r₁ x (sepPhi a r₁ x) ≤ sepRHS a r₁ x (sepPhi a r₂ x) := by
        rcases hφ_le.eq_or_lt with heq | hlt
        · rw [heq]
        · exact (sepRHS_strictAnti_phi ha0 ha1 hr0 hr₁ hm21 hm1 hlt).le
      have hlt_r := sepRHS_strictMono_r ha0 ha1 hr0 hr₁₂ hr₂ (by linarith [hs.2]) hm21 hm2
      dsimp [w']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs_pos.ne']; linarith
  have hwx := hw_Ico (u - u₁) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  dsimp [w] at hwx; rw [add_sub_cancel] at hwx; linarith

private lemma sepPhi_lt_one_of_Ico {a r₁ r₂ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ sepRateBound a)
    (hw_Ico : ∀ u ∈ Ico (fsUPlus a r₁) 1, sepPhi a r₁ u < sepPhi a r₂ u) :
    sepPhi a r₁ 1 < sepPhi a r₂ 1 := by
  have hr₁ : r₁ ≤ sepRateBound a := hr₁₂.le.trans hr₂
  have hr₂_pos : 0 < r₂ := hr0.trans hr₁₂
  have hr₁_fs := hr₁.trans sepRateBound_le_fsRateBound
  have hbd₁ := fsUPlus_bounds ha0 ha1 hr0 hr₁_fs
  have hbd₂ := fsUPlus_bounds ha0 ha1 hr₂_pos (hr₂.trans sepRateBound_le_fsRateBound)
  obtain ⟨_, _, hs₁_Ioc⟩ := isSeparatrixGraph_iff.mp (sepPhi_spec ha0 ha1 hr0 hr₁)
  obtain ⟨_, _, hs₂_Ioc⟩ := isSeparatrixGraph_iff.mp (sepPhi_spec ha0 ha1 hr₂_pos hr₂)
  set u₁ := fsUPlus a r₁
  have hu₂_lt_u₁ : fsUPlus a r₂ < u₁ :=
    fsUPlus_strictAnti ha0 ha1 ⟨hr0.le, hr₁_fs⟩
      ⟨hr₂_pos.le, hr₂.trans sepRateBound_le_fsRateBound⟩ hr₁₂
  have hle_1 : sepPhi a r₁ 1 ≤ sepPhi a r₂ 1 := by
    refine le_of_tendsto_of_tendsto
      ((hs₁_Ioc 1 ⟨hbd₁.2.1, by linarith⟩).2.continuousAt.continuousWithinAt (s := Iio 1))
      ((hs₂_Ioc 1 ⟨hbd₂.2.1, by linarith⟩).2.continuousAt.continuousWithinAt (s := Iio 1)) ?_
    filter_upwards [Ioo_mem_nhdsLT hbd₁.2.1] with x hx
    exact (hw_Ico x ⟨hx.1.le, hx.2⟩).le
  rcases hle_1.lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  set φ₀ := sepPhi a r₂ 1
  have hφ₀_min : phiMin a < φ₀ := by
    have hbd := (phiCross_bounds ha0 ha1 hr₂_pos hr₂).1
    rwa [phiCross_eq_sepPhi hr₂_pos.ne'] at hbd
  have hc₁ : 0 < (φ₀ * (2 - a) - 1) / 2 := by
    rw [phiMin_def, inv_lt_iff_one_lt_mul₀ (by linarith)] at hφ₀_min; linarith
  have hφ₀_pos : 0 < φ₀ := (lt_trans (by norm_num) (phiMin_mem_Ioo ha0 ha1).1).trans hφ₀_min
  let u' := max ((u₁ + 1) / 2) (1 - ((φ₀ * (2 - a) - 1) / 2) / (2 * φ₀))
  have hu'_gt : u₁ < u' := lt_of_lt_of_le (by linarith [hbd₁.2.1]) (le_max_left _ _)
  have hu'_lt1 : u' < 1 :=
    max_lt (by linarith [hbd₁.2.1]) (sub_lt_self 1 (div_pos hc₁ (by positivity)))
  have h1u'_lt1 : sepPhi a r₂ u' < 1 :=
    (mem_sepDomain_iff.mp (hs₂_Ioc u' ⟨hu₂_lt_u₁.trans hu'_gt, by linarith⟩).1).2.2.2
  set c₀ := ((φ₀ * (2 - a) - 1) / 2) * (r₂ - r₁) * (1 - sepPhi a r₂ u') / (r₁ * r₂)
  have hc₀ : 0 < c₀ := by positivity
  set D₀ := (u' - a) * ((1 + 2 * r₁) * (u' - fsUMinus a r₁) * (u' - fsUPlus a r₁) / 2)
  have humin₁ := (fsUMinus_inadmissible ha0 ha1 hr0 hr₁_fs).2.1
  have hD₀ : 0 < D₀ := by
    have : 0 < u' - a := by linarith [hbd₁.2.2.1]
    have : 0 < u' - fsUMinus a r₁ := by linarith [hbd₁.1]
    have : 0 < u' - fsUPlus a r₁ := by linarith
    positivity
  set L := 4 * r₁ / D₀ ^ 2
  have hL : 0 < L := by positivity
  have hg_hd1 : HasDerivAt (fun x ↦ sepPhi a r₁ x - sepPhi a r₂ x) 0 1 := by
    have h1 := (hs₁_Ioc 1 ⟨hbd₁.2.1, by linarith⟩).2
    have h2 := (hs₂_Ioc 1 ⟨hbd₂.2.1, by linarith⟩).2
    rw [sepRHS_one_eq ha1 hr0.ne', heq] at h1; rw [sepRHS_one_eq ha1 hr₂_pos.ne'] at h2
    exact (h1.sub h2).congr_deriv (sub_self _)
  have htend_slope : Tendsto (fun x ↦ -(sepPhi a r₁ x - sepPhi a r₂ x) / (1 - x))
      (𝓝[<] 1) (𝓝 0) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hg_hd1).mono_left
      (nhdsWithin_mono 1 fun x (hx : x ∈ Iio 1) ↦ ne_of_lt hx)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hu'_lt1] with x hx
    rw [slope_def_field, show sepPhi a r₁ 1 - sepPhi a r₂ 1 = 0 by linarith, sub_zero]
    field_simp [(by linarith [hx.2] : x - 1 ≠ 0), (by linarith [hx.2] : 1 - x ≠ 0)]; ring
  obtain ⟨u₃, hu₃_lt1, hslope_bd⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (htend_slope.eventually (Iio_mem_nhds (div_pos hc₀ (by linarith : 0 < 2 * L))))
  let u₄ := max u' u₃
  have hu₄_lt1 : u₄ < 1 := max_lt hu'_lt1 hu₃_lt1
  have hu₄_gt : u₁ < u₄ := hu'_gt.trans_le (le_max_left _ _)
  have hg_hd : ∀ x ∈ Ico u' 1, HasDerivAt (fun t ↦ sepPhi a r₁ t - sepPhi a r₂ t)
      (sepRHS a r₁ x (sepPhi a r₁ x) - sepRHS a r₂ x (sepPhi a r₂ x)) x := fun x hx ↦
    (hs₁_Ioc x ⟨hu'_gt.trans_le hx.1, by linarith [hx.2]⟩).2.sub
      (hs₂_Ioc x ⟨hu₂_lt_u₁.trans (hu'_gt.trans_le hx.1), by linarith [hx.2]⟩).2
  have hg_anti : AntitoneOn (fun x ↦ sepPhi a r₁ x - sepPhi a r₂ x) (Icc u₄ 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u₄ 1)
      (f' := fun x ↦ sepRHS a r₁ x (sepPhi a r₁ x) - sepRHS a r₂ x (sepPhi a r₂ x)) ?_ ?_ ?_
    · exact fun x hx ↦ by
        rcases hx.2.lt_or_eq with hlt | rfl
        · exact (hg_hd x ⟨(le_max_left _ _).trans hx.1, hlt⟩).continuousAt.continuousWithinAt
        · exact hg_hd1.continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (hg_hd x ⟨(le_max_left _ _).trans hx.1.le, hx.2⟩).hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hx_u' : u' < x := (le_max_left _ _).trans_lt hx.1
      have hx1 : x ∈ Ioc u₁ (1 + r₁ / 4) := ⟨hu'_gt.trans hx_u', by linarith [hx.2]⟩
      have hm1 := (hs₁_Ioc x hx1).1
      have hm2 := (hs₂_Ioc x ⟨hu₂_lt_u₁.trans hx1.1, by linarith [hx.2]⟩).1
      have hm21 : (x, sepPhi a r₂ x) ∈ sepDomain a r₁ := by
        rw [mem_sepDomain_iff] at hm2 ⊢; exact ⟨hx1.1, by linarith [hx.2], hm2.2.2⟩
      have hwx : sepPhi a r₁ x < sepPhi a r₂ x := hw_Ico x ⟨hx1.1.le, hx.2⟩
      have hpiece1 : sepRHS a r₁ x (sepPhi a r₁ x) - sepRHS a r₁ x (sepPhi a r₂ x) ≤
          L * -(sepPhi a r₁ x - sepPhi a r₂ x) := by
        have hD1 := sepDen_uniform_lower_bound ha0 ha1 hr0 hr₁ hu'_gt hx_u'.le hx.2.le
          (sepDomain_mem_properties ha0 ha1 hr0 hr₁ hm1).2.1
        have hD2 := sepDen_uniform_lower_bound ha0 ha1 hr0 hr₁ hu'_gt hx_u'.le hx.2.le
          (sepDomain_mem_properties ha0 ha1 hr0 hr₁ hm21).2.1
        have hle := sepRHS_sub_phi_le ha0 ha1 hr0 hr₁ hm1 hm21 hwx.le hx.2.le hD₀ hD1 hD2
        linarith
      have hφ2_gt := sepPhi_strictAntiOn ha0 ha1 hr₂_pos hr₂
        ⟨hu₂_lt_u₁.le.trans hx1.1.le, by linarith [hx.2]⟩ ⟨hbd₂.2.1.le, by linarith⟩ hx.2
      have hφ2_lt := sepPhi_strictAntiOn ha0 ha1 hr₂_pos hr₂
        ⟨hu₂_lt_u₁.le.trans hu'_gt.le, by linarith [hu'_lt1]⟩
        ⟨hu₂_lt_u₁.le.trans hx1.1.le, by linarith [hx.2]⟩ hx_u'
      have hN_lb : (φ₀ * (2 - a) - 1) / 2 < -(1 + a * sepPhi a r₂ x - 2 * sepPhi a r₂ x * x) := by
        have h1 : 1 - x < ((φ₀ * (2 - a) - 1) / 2) / (2 * φ₀) := by
          have := le_max_right ((u₁ + 1) / 2) (1 - ((φ₀ * (2 - a) - 1) / 2) / (2 * φ₀))
          linarith [hx_u']
        rw [lt_div_iff₀ (by positivity), mul_comm] at h1
        have := mul_lt_mul_of_pos_right hφ2_gt (sepDomain_mem_properties ha0 ha1 hr₂_pos hr₂ hm2).1
        linarith
      have hφ2_pos := (sepDomain_mem_properties ha0 ha1 hr₂_pos hr₂ hm2).2.2.1
      have h1φx : 1 - sepPhi a r₂ u' < 1 - sepPhi a r₂ x * x := by nlinarith [hx.2, hbd₁.2.2.1]
      have hpiece2 := sepRHS_sub_r_lb ha0 ha1 hr0 hr₁₂ hr₂ hx.2 hm21 hm2 hc₁.le hN_lb.le
        (sub_pos.mpr h1u'_lt1).le h1φx.le
      have hslope_x := (div_lt_iff₀ (sub_pos.mpr hx.2)).mp
        (hslope_bd ⟨(le_max_right _ _).trans_lt hx.1, hx.2⟩)
      have hg_bd : L * -(sepPhi a r₁ x - sepPhi a r₂ x) < c₀ / 2 * (1 - x) :=
        (mul_lt_mul_of_pos_left hslope_x hL).trans_eq (by field_simp [hL.ne'])
      rw [show (φ₀ * (2 - a) - 1) / 2 * (r₂ - r₁) * (1 - sepPhi a r₂ u') * (1 - x) / (r₁ * r₂) =
          c₀ * (1 - x) by dsimp [c₀]; ring] at hpiece2
      rw [show c₀ / 2 * (1 - x) = c₀ * (1 - x) / 2 by ring] at hg_bd
      have hc1x : 0 < c₀ * (1 - x) := mul_pos hc₀ (sub_pos.mpr hx.2)
      linarith
  have hmid := hw_Ico ((u₄ + 1) / 2) ⟨by linarith, by linarith⟩
  have hanti_le : sepPhi a r₁ 1 - sepPhi a r₂ 1 ≤
      sepPhi a r₁ ((u₄ + 1) / 2) - sepPhi a r₂ ((u₄ + 1) / 2) :=
    hg_anti ⟨by linarith, by linarith⟩ ⟨hu₄_lt1.le, le_rfl⟩ (by linarith)
  linarith

/-- Strict monotonicity of the separatrix graph `u \mapsto \mathrm{sepPhi}(a, r, u)` with respect
to the ramping rate `r` on `[u^*(a, r_1), 1]`. -/
theorem sepPhi_lt_of_lt {a r₁ r₂ u : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ sepRateBound a) (hu : u ∈ Icc (fsUPlus a r₁) 1) :
    sepPhi a r₁ u < sepPhi a r₂ u := by
  have hIco : ∀ v ∈ Ico (fsUPlus a r₁) 1, sepPhi a r₁ v < sepPhi a r₂ v := fun v hv ↦
    sepPhi_lt_Ico ha0 ha1 hr0 hr₁₂ hr₂ hv
  rcases hu.2.lt_or_eq with hlt | rfl
  · exact hIco u ⟨hu.1, hlt⟩
  · exact sepPhi_lt_one_of_Ico ha0 ha1 hr0 hr₁₂ hr₂ hIco

/-- Strict monotonicity of the separatrix crossing value `r \mapsto \phi_{\mathrm{cross}}(a, r)`
on `[0, r_{\mathrm{sep}}(a)]`. -/
theorem phiCross_strictMono {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    StrictMonoOn (phiCross a) (Icc 0 (sepRateBound a)) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  have hr₂_pos : 0 < r₂ := hr₁.1.trans_lt hr₁₂
  rcases eq_or_lt_of_le hr₁.1 with rfl | hr₁_pos
  · rw [phiCross_zero]; exact (phiCross_bounds ha0 ha1 hr₂_pos hr₂.2).1
  · rw [phiCross_eq_sepPhi hr₁_pos.ne', phiCross_eq_sepPhi hr₂_pos.ne']
    have hbd₁ := fsUPlus_bounds ha0 ha1 hr₁_pos (hr₁.2.trans sepRateBound_le_fsRateBound)
    exact sepPhi_lt_of_lt ha0 ha1 hr₁_pos hr₁₂ hr₂.2 ⟨hbd₁.2.1.le, le_rfl⟩

end CrossingMonotonicity

/-! ### 3. Second-Order `r \to 0^+` Asymptotics of `phiCross` -/

section CrossingAsymptotics

private noncomputable def sepBarrier (a r M u : ℝ) : ℝ :=
  fsPhiPlus a r + (-2 / (1 - a) ^ 2 * r + M * r ^ 2) * (u - fsUPlus a r)

private lemma sepBarrier_identities {a r M u : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) :
    let u_star := fsUPlus a r
    let φ_star := fsPhiPlus a r
    let m := -2 / (1 - a) ^ 2 * r + M * r ^ 2
    let ψ := sepBarrier a r M u
    ψ * (2 * u - a) - 1 =
      (u - u_star) * (2 * φ_star + (2 * u_star - a) * m + 2 * m * (u - u_star)) ∧
    1 + a * ψ - 2 * ψ * u =
      -(u - u_star) * (2 * φ_star + (2 * u_star - a) * m + 2 * m * (u - u_star)) ∧
    (1 - ψ * u) * (u - 1) + r * u =
      (u - u_star) * ((1 - a) * φ_star + r - φ_star * (u - u_star) - m * u * (u - 1)) := by
  intro u_star φ_star m ψ
  have hr_fs := hr.trans sepRateBound_le_fsRateBound
  have hdisc : 0 ≤ fsDisc a r :=
    (lt_trans (by positivity) (fsDisc_lower_bound ha0 ha1 hr0.le hr_fs)).le
  have hbd := fsUPlus_bounds ha0 ha1 hr0 hr_fs
  have hzero := fsPoint_zero hr0.le hdisc (by linarith [hbd.1])
  have hfold : 1 + a * φ_star - 2 * φ_star * u_star = 0 := by
    have h2 := congrArg Prod.snd hzero
    simp only [fsPoint_def, desingVecField_apply, Prod.snd_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left (by linarith)
  have hfs0 : (1 - φ_star * u_star) * (u_star - 1) + r * u_star = 0 := by
    have h1 := congrArg Prod.fst hzero
    simp only [fsPoint_def, desingVecField_apply, Prod.fst_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by linarith [hbd.2.2.1])
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [ψ, sepBarrier, m, φ_star, u_star]
  · linear_combination -hfold
  · linear_combination hfold
  · linear_combination hfs0 + (u - u_star) * hfold

private lemma fsPhiPlus_sub_phiMin_bound {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r)
    (hr : r ≤ fsRateBound a) :
    |fsPhiPlus a r - (2 - a)⁻¹| ≤
      (2 / ((1 - a) * (2 - a)) + 2 / (1 - a) ^ 3 + 180 / (1 - a) ^ 6) * r := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1; have h2a : 0 < 2 - a := by linarith
  have hr1 : r ≤ 1 := by rw [fsRateBound_def] at hr; nlinarith [sq_nonneg (1 - a)]
  have h1 : |fsPhiPlus a r - fsPhiPlusApprox2 a r| ≤ 180 / (1 - a) ^ 6 * r :=
    (fsPhiPlus_sub_approx2_bound ha0 ha1 hr0 hr).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg r]) (by positivity))
  have h2 : |2 / ((1 - a) * (2 - a)) * r + 2 * a / (1 - a) ^ 3 * r ^ 2| ≤
      (2 / ((1 - a) * (2 - a)) + 2 / (1 - a) ^ 3) * r := by
    rw [abs_of_nonneg (by positivity)]
    have hr2 : r ^ 2 ≤ r := by nlinarith
    have : 2 * a / (1 - a) ^ 3 * r ^ 2 ≤ 2 * 1 / (1 - a) ^ 3 * r := by gcongr
    linarith
  rw [show fsPhiPlus a r - (2 - a)⁻¹ = (fsPhiPlus a r - fsPhiPlusApprox2 a r) +
      (2 / ((1 - a) * (2 - a)) * r + 2 * a / (1 - a) ^ 3 * r ^ 2) by
    rw [fsPhiPlusApprox2_def]; ring]
  exact (abs_add_le _ _).trans (by linarith)

private lemma sepBarrier_bounds {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ M > 0, ∃ r₀ > 0, r₀ ≤ sepRateBound a ∧
      (∀ r ∈ Ioo 0 r₀,
        -2 / (1 - a) ^ 2 * r - M * r ^ 2 < fsVecMinusSnd a r ∧
        fsVecMinusSnd a r < -2 / (1 - a) ^ 2 * r + M * r ^ 2) ∧
      (∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioc (fsUPlus a r) 1,
        (u, sepBarrier a r M u) ∈ sepDomain a r ∧
        (u, sepBarrier a r (-M) u) ∈ sepDomain a r ∧
        sepRHS a r u (sepBarrier a r M u) < -2 / (1 - a) ^ 2 * r + M * r ^ 2 ∧
        -2 / (1 - a) ^ 2 * r - M * r ^ 2 < sepRHS a r u (sepBarrier a r (-M) u)) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1; have h2a : 0 < 2 - a := by linarith
  have h1m : 0 < 1 - (2 - a)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  set c : ℝ := (1 - a) ^ 2 / (4 * (2 - a)); have hc : 0 < c := by positivity
  set Kφ : ℝ := 2 / ((1 - a) * (2 - a)) + 2 / (1 - a) ^ 3 + 180 / (1 - a) ^ 6
  set KD : ℝ := Kφ + 1 + 8 / (1 - a) + 2 / (1 - a) ^ 2
  set K₀ : ℝ := 2 * Kφ + 4 / (1 - a) ^ 2 + 2 * KD / (1 - a) ^ 2
  obtain ⟨Cv_raw, hCv_ev⟩ := Asymptotics.isBigO_iff.mp (fsVecMinusSnd_asymptotic ha0 ha1)
  obtain ⟨rv, hrv_pos, hrv_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hCv_ev
  let M : ℝ := max (max Cv_raw 0 + 1) ((K₀ + 1) / c)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hMC : K₀ < M * c := by
    have := (div_le_iff₀ hc).mp (le_max_right (max Cv_raw 0 + 1) ((K₀ + 1) / c)); linarith
  let r₀ : ℝ := min (sepRateBound a) (min rv (min 1 (min (c / KD)
    (min (c / (2 + 2 / (1 - a) ^ 2)) (min (c / M)
      (min (1 / (4 * (2 / (1 - a) ^ 2 + M)))
        ((1 - (2 - a)⁻¹) / (2 * (Kφ + 4 / (1 - a))))))))))
  have hr₀_pos : 0 < r₀ := by
    simp only [r₀, lt_min_iff]
    exact ⟨sepRateBound_pos ha1, hrv_pos, one_pos, by positivity, by positivity, by positivity,
      by positivity, by positivity⟩
  refine ⟨M, hM_pos, r₀, hr₀_pos, min_le_left _ _, fun r hr ↦ ?_, fun r hr u hu ↦ ?_⟩
  · have hrv : |fsVecMinusSnd a r - (-2 / (1 - a) ^ 2 * r)| ≤ Cv_raw * r ^ 2 := by
      simpa [Real.norm_eq_abs] using hrv_sub ⟨hr.1, (lt_min_iff.mp (lt_min_iff.mp hr.2).2).1⟩
    have hCM : Cv_raw < M :=
      (le_max_left _ 0).trans_lt (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    have hlt := hrv.trans_lt (mul_lt_mul_of_pos_right hCM (sq_pos_of_pos hr.1))
    exact ⟨by linarith [abs_lt.mp hlt], by linarith [abs_lt.mp hlt]⟩
  obtain ⟨hr_sep, _, hr_1, hr_KD, hr_cm, hr_M, hr_m1, hr_phi⟩ :
      r < sepRateBound a ∧ r < rv ∧ r < 1 ∧ r < c / KD ∧ r < c / (2 + 2 / (1 - a) ^ 2) ∧
      r < c / M ∧ r < 1 / (4 * (2 / (1 - a) ^ 2 + M)) ∧
      r < (1 - (2 - a)⁻¹) / (2 * (Kφ + 4 / (1 - a))) := by simpa only [r₀, lt_min_iff] using hr.2
  have hr_pos : 0 < r := hr.1
  have hr_fs := hr_sep.le.trans sepRateBound_le_fsRateBound
  have hbd := fsUPlus_bounds ha0 ha1 hr_pos hr_fs
  have h1u_bd := fsUPlus_one_sub_bounds ha0 ha1 hr_pos.le hr_fs
  have hφ_bd := fsPhiPlus_sub_phiMin_bound ha0 ha1 hr_pos.le hr_fs
  set u_star := fsUPlus a r; set φ_star := fsPhiPlus a r; set m₀ := -2 / (1 - a) ^ 2 * r
  have hua : 0 < u - a := by linarith [hbd.2.2.1, hu.1]
  have hu_pos : 0 < u := by linarith
  have hdu_nn : 0 ≤ u - u_star := by linarith [hu.1]
  have hdu_bd : u - u_star ≤ 4 / (1 - a) * r := by linarith [hu.2, h1u_bd.2]
  have hm₀_abs : |m₀| = 2 / (1 - a) ^ 2 * r := by
    dsimp [m₀]; rw [abs_mul, abs_div, abs_neg, abs_of_pos two_pos,
      abs_of_pos (sq_pos_of_pos h1a), abs_of_pos hr_pos]
  have hua1 : |u - a| ≤ 1 := by rw [abs_of_pos hua]; linarith [hu.2]
  have hu1 : |u| ≤ 1 := by rw [abs_of_pos hu_pos]; linarith [hu.2]
  have h1u1 : |u - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.2]
  have hbox : |(u - a) * u * (u - 1)| ≤ 1 := by
    calc |(u - a) * u * (u - 1)| = |u - a| * |u| * |u - 1| := by simp [abs_mul]
      _ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  set D₀ := (u - a) * ((1 - a) * φ_star + r - φ_star * (u - u_star) - m₀ * u * (u - 1))
  set N₀ := -r * (2 * φ_star + (2 * u_star - a) * m₀ + 2 * m₀ * (u - u_star))
  have hD₀_err : |D₀ - 4 * c| ≤ KD * r := by
    have hφ_pos : 0 < φ_star :=
      (lt_trans (by norm_num) (phiMin_mem_Ioo ha0 ha1).1).trans hbd.2.2.2.1
    have ht1 : |(1 - a) * (φ_star - (2 - a)⁻¹)| ≤ Kφ * r := by
      rw [abs_mul, abs_of_pos h1a]; calc _ ≤ 1 * (Kφ * r) := by gcongr; linarith
        _ = Kφ * r := one_mul _
    have ht2 : |φ_star * (u - u_star)| ≤ 4 / (1 - a) * r := by
      rw [abs_mul, abs_of_pos hφ_pos, abs_of_nonneg hdu_nn]
      calc _ ≤ 1 * (4 / (1 - a) * r) := by gcongr; exact hbd.2.2.2.2.le
        _ = 4 / (1 - a) * r := one_mul _
    have ht3 : |m₀ * u * (u - 1)| ≤ 2 / (1 - a) ^ 2 * r := by
      calc |m₀ * u * (u - 1)| = |m₀| * |u| * |u - 1| := by simp [abs_mul]
        _ ≤ 2 / (1 - a) ^ 2 * r * 1 * 1 := by rw [hm₀_abs]; gcongr
        _ = 2 / (1 - a) ^ 2 * r := by ring
    have hmid : |(1 - a) * (φ_star - (2 - a)⁻¹) + r - φ_star * (u - u_star) -
        m₀ * u * (u - 1)| ≤ (Kφ + 1 + 4 / (1 - a) + 2 / (1 - a) ^ 2) * r := by
      have ha1 := abs_sub ((1 - a) * (φ_star - (2 - a)⁻¹) + r - φ_star * (u - u_star))
        (m₀ * u * (u - 1))
      have ha2 := abs_sub ((1 - a) * (φ_star - (2 - a)⁻¹) + r) (φ_star * (u - u_star))
      have ha3 := abs_add_le ((1 - a) * (φ_star - (2 - a)⁻¹)) r
      rw [abs_of_pos hr_pos] at ha3; linarith
    have hua_le1 : u - a ≤ 1 := by linarith [hu.2]
    have h1 : |(u - a) * ((1 - a) * (φ_star - (2 - a)⁻¹) + r - φ_star * (u - u_star) -
        m₀ * u * (u - 1))| ≤ (Kφ + 1 + 4 / (1 - a) + 2 / (1 - a) ^ 2) * r := by
      rw [abs_mul, abs_of_pos hua]
      exact (mul_le_mul hua_le1 hmid (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : |(1 - u) * ((1 - a) / (2 - a))| ≤ 4 / (1 - a) * r := by
      rw [abs_mul, abs_of_nonneg (by linarith [hu.2]), abs_of_pos (div_pos h1a h2a)]
      have h1u : 1 - u ≤ 4 / (1 - a) * r := by linarith [hu.1, h1u_bd.2]
      have hrat : (1 - a) / (2 - a) ≤ 1 := div_le_one_of_le₀ (by linarith) h2a.le
      exact (mul_le_mul h1u hrat (div_pos h1a h2a).le (by positivity)).trans_eq (mul_one _)
    rw [show D₀ - 4 * c = (u - a) * ((1 - a) * (φ_star - (2 - a)⁻¹) + r -
        φ_star * (u - u_star) - m₀ * u * (u - 1)) - (1 - u) * ((1 - a) / (2 - a)) by
      dsimp [D₀, c]; field_simp [h2a.ne']; ring]
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [KD]; ring))
  have hD₀_ge : 3 * c ≤ D₀ := by
    have : r * KD < c := (lt_div_iff₀ (by positivity)).mp hr_KD
    linarith [(abs_le.mp hD₀_err).1]
  have h2u_abs : |2 * u - a| ≤ 2 := by rw [abs_of_pos (by linarith [hbd.1, hu.1])]; linarith [hu.2]
  have hN₀_err : |N₀ - m₀ * D₀| ≤ K₀ * r ^ 2 := by
    have h1 : |-2 * (φ_star - (2 - a)⁻¹) * r| ≤ 2 * Kφ * r ^ 2 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hr_pos]
      calc _ ≤ 2 * (Kφ * r) * r := by gcongr
        _ = 2 * Kφ * r ^ 2 := by ring
    have h2 : |r * (2 * u - a) * m₀| ≤ 4 / (1 - a) ^ 2 * r ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hr_pos, hm₀_abs]
      calc _ ≤ r * 2 * (2 / (1 - a) ^ 2 * r) := by gcongr
        _ = 4 / (1 - a) ^ 2 * r ^ 2 := by ring
    have h3 : |m₀ * (D₀ - 4 * c)| ≤ 2 * KD / (1 - a) ^ 2 * r ^ 2 := by
      rw [abs_mul, hm₀_abs]
      exact (mul_le_mul_of_nonneg_left hD₀_err (by positivity)).trans_eq (by ring)
    have ha1 := abs_sub (-2 * (φ_star - (2 - a)⁻¹) * r - r * (2 * u - a) * m₀) (m₀ * (D₀ - 4 * c))
    have ha2 := abs_sub (-2 * (φ_star - (2 - a)⁻¹) * r) (r * (2 * u - a) * m₀)
    rw [show N₀ - m₀ * D₀ = -2 * (φ_star - (2 - a)⁻¹) * r - r * (2 * u - a) * m₀ -
        m₀ * (D₀ - 4 * c) by dsimp [N₀, m₀, c]; field_simp [h1a.ne', h2a.ne']; ring]
    dsimp [K₀]; linarith
  have hCM_err : |r * (2 * u - a) - m₀ * (u - a) * u * (u - 1)| ≤ c := by
    have h1 : |r * (2 * u - a)| ≤ 2 * r := by
      rw [abs_mul, abs_of_pos hr_pos]; calc _ ≤ r * 2 := by gcongr
        _ = 2 * r := by ring
    have h2 : |m₀ * (u - a) * u * (u - 1)| ≤ 2 / (1 - a) ^ 2 * r := by
      rw [show m₀ * (u - a) * u * (u - 1) = m₀ * ((u - a) * u * (u - 1)) by ring, abs_mul, hm₀_abs]
      exact mul_le_of_le_one_right (by positivity) hbox
    have : r * (2 + 2 / (1 - a) ^ 2) < c := (lt_div_iff₀ (by positivity)).mp hr_cm
    exact (abs_sub _ _).trans (by linarith)
  have hMr2_le : M * r ^ 2 ≤ c := by
    have : r * M < c := (lt_div_iff₀ hM_pos).mp hr_M
    calc M * r ^ 2 = (r * M) * r := by ring
      _ ≤ c * 1 := mul_le_mul this.le hr_1.le hr_pos.le hc.le
      _ = c := mul_one _
  have hstep : ∀ sgn : ℝ, |sgn| = M → (u, sepBarrier a r sgn u) ∈ sepDomain a r ∧
      sgn * (sepRHS a r u (sepBarrier a r sgn u) - (m₀ + sgn * r ^ 2)) < 0 := by
    intro sgn hsgn
    have hm_bd4 : |m₀ + sgn * r ^ 2| ≤ 1 / 4 := by
      have hr2 : r * r ≤ 1 * r := mul_le_mul_of_nonneg_right hr_1.le hr_pos.le
      have hm_abs : |m₀ + sgn * r ^ 2| ≤ (2 / (1 - a) ^ 2 + M) * r := by
        calc |m₀ + sgn * r ^ 2| ≤ |m₀| + |sgn * r ^ 2| := abs_add_le _ _
          _ = 2 / (1 - a) ^ 2 * r + M * (r * r) := by
              rw [hm₀_abs, abs_mul, abs_of_nonneg (sq_nonneg r), hsgn]; ring
          _ ≤ 2 / (1 - a) ^ 2 * r + M * (1 * r) := by gcongr
          _ = (2 / (1 - a) ^ 2 + M) * r := by ring
      have : r * (4 * (2 / (1 - a) ^ 2 + M)) < 1 := (lt_div_iff₀ (by positivity)).mp hr_m1
      linarith
    obtain ⟨hfold_id, hN_id, hG_id⟩ :=
      sepBarrier_identities ha0 ha1 hr_pos hr_sep.le (M := sgn) (u := u)
    have hslope_pos : 0 < 2 * φ_star + (2 * u_star - a) * (m₀ + sgn * r ^ 2) +
        2 * (m₀ + sgn * r ^ 2) * (u - u_star) := by
      have h2φ : 1 < 2 * φ_star := by linarith [(phiMin_mem_Ioo ha0 ha1).1, hbd.2.2.2.1]
      have hprod : |(2 * u - a) * (m₀ + sgn * r ^ 2)| ≤ 1 / 2 := by
        rw [abs_mul]; exact (mul_le_mul h2u_abs hm_bd4 (abs_nonneg _) zero_le_two).trans_eq
          (by norm_num)
      rw [show 2 * φ_star + (2 * u_star - a) * (m₀ + sgn * r ^ 2) +
          2 * (m₀ + sgn * r ^ 2) * (u - u_star) =
        2 * φ_star + (2 * u - a) * (m₀ + sgn * r ^ 2) by ring]
      linarith [(abs_le.mp hprod).1]
    have hψ_lt1 : sepBarrier a r sgn u < 1 := by
      have hm_u : |(m₀ + sgn * r ^ 2) * (u - u_star)| ≤ 4 / (1 - a) * r := by
        rw [abs_mul, abs_of_nonneg hdu_nn]
        exact (mul_le_mul hm_bd4 hdu_bd hdu_nn (by norm_num)).trans
          (by linarith [div_nonneg hr_pos.le h1a.le])
      have hdiff : |sepBarrier a r sgn u - (2 - a)⁻¹| ≤ (Kφ + 4 / (1 - a)) * r := by
        rw [show sepBarrier a r sgn u - (2 - a)⁻¹ =
            (φ_star - (2 - a)⁻¹) + (m₀ + sgn * r ^ 2) * (u - u_star) by
          dsimp [sepBarrier, m₀]; ring]
        exact (abs_add_le _ _).trans (by linarith)
      have : r * (2 * (Kφ + 4 / (1 - a))) < 1 - (2 - a)⁻¹ := (lt_div_iff₀ (by positivity)).mp hr_phi
      linarith [(abs_le.mp hdiff).2]
    have hmem : (u, sepBarrier a r sgn u) ∈ sepDomain a r := by
      rw [mem_sepDomain_iff]; refine ⟨hu.1, by linarith [hu.2, hr_pos], ?_, hψ_lt1⟩
      rw [← sub_pos, hfold_id]; exact mul_pos (sub_pos.mpr hu.1) hslope_pos
    set D₁ := (u - a) * ((1 - a) * φ_star + r - φ_star * (u - u_star) -
      (m₀ + sgn * r ^ 2) * u * (u - 1))
    set N₁ := -r * (2 * φ_star + (2 * u_star - a) * (m₀ + sgn * r ^ 2) +
      2 * (m₀ + sgn * r ^ 2) * (u - u_star))
    have hD₁_pos : 2 * c ≤ D₁ := by
      have hrem : |sgn * r ^ 2 * ((u - a) * u * (u - 1))| ≤ c := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r), hsgn]
        exact (mul_le_of_le_one_right (by positivity) hbox).trans hMr2_le
      rw [show D₁ = D₀ - sgn * r ^ 2 * ((u - a) * u * (u - 1)) by dsimp [D₁, D₀]; ring]
      linarith [(abs_le.mp hrem).2]
    have hrhs_eq : sepRHS a r u (sepBarrier a r sgn u) = N₁ / D₁ := by
      have hD1_eq : sepDen a r u (sepBarrier a r sgn u) = (u - u_star) * D₁ := by
        rw [sepDen_def, hG_id]; dsimp [D₁, m₀]; ring
      rw [sepRHS_def, hN_id, hD1_eq, show r * (-(u - u_star) * (2 * φ_star +
          (2 * u_star - a) * (-2 / (1 - a) ^ 2 * r + sgn * r ^ 2) +
          2 * (-2 / (1 - a) ^ 2 * r + sgn * r ^ 2) * (u - u_star))) = (u - u_star) * N₁ by
        dsimp [N₁, m₀]; ring]
      exact mul_div_mul_left _ _ (sub_pos.mpr hu.1).ne'
    have hM_gap : sgn * (N₁ - (m₀ + sgn * r ^ 2) * D₁) < 0 := by
      have hsgn_sq : sgn ^ 2 = M ^ 2 := by rw [← sq_abs, hsgn]
      have hN₀_term : |sgn * (N₀ - m₀ * D₀)| ≤ M * K₀ * r ^ 2 := by
        rw [abs_mul, hsgn]; exact (mul_le_mul_of_nonneg_left hN₀_err hM_pos.le).trans_eq (by ring)
      have hmid_term : M ^ 2 * r ^ 2 * (2 * c) ≤
          sgn ^ 2 * r ^ 2 * (D₀ + r * (2 * u - a) - m₀ * (u - a) * u * (u - 1)) := by
        rw [hsgn_sq]; exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hCM_err).1])
          (by positivity)
      have hsq_term : |sgn * (sgn ^ 2 * r ^ 4 * (u - a) * u * (u - 1))| ≤ M ^ 2 * c * r ^ 2 := by
        rw [show sgn * (sgn ^ 2 * r ^ 4 * (u - a) * u * (u - 1)) =
          (sgn * sgn ^ 2 * r ^ 4) * ((u - a) * u * (u - 1)) by ring, abs_mul]
        calc _ ≤ |sgn * sgn ^ 2 * r ^ 4| * 1 := mul_le_mul_of_nonneg_left hbox (abs_nonneg _)
          _ = M ^ 2 * (M * r ^ 2) * r ^ 2 := by
              rw [mul_one, abs_mul, abs_mul, hsgn, abs_of_nonneg (sq_nonneg sgn), hsgn_sq,
                abs_of_nonneg (pow_nonneg hr_pos.le 4)]; ring
          _ ≤ M ^ 2 * c * r ^ 2 := by gcongr
      have hneg : M * (K₀ - M * c) * r ^ 2 < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hM_pos (sub_neg.mpr hMC))
          (sq_pos_of_pos hr_pos)
      rw [show sgn * (N₁ - (m₀ + sgn * r ^ 2) * D₁) = sgn * (N₀ - m₀ * D₀) -
          sgn ^ 2 * r ^ 2 * (D₀ + r * (2 * u - a) - m₀ * (u - a) * u * (u - 1)) +
          sgn * (sgn ^ 2 * r ^ 4 * (u - a) * u * (u - 1)) by dsimp [N₁, D₁, N₀, D₀]; ring]
      linarith [(abs_le.mp hN₀_term).2, (abs_le.mp hsq_term).2]
    have hD1_pos' : 0 < D₁ := by linarith
    refine ⟨hmem, ?_⟩
    rw [hrhs_eq, show sgn * (N₁ / D₁ - (m₀ + sgn * r ^ 2)) =
      (sgn * (N₁ - (m₀ + sgn * r ^ 2) * D₁)) / D₁ by field_simp [hD1_pos'.ne']]
    exact div_neg_of_neg_of_pos hM_gap hD1_pos'
  obtain ⟨hm_pos, hlt_pos⟩ := hstep M (abs_of_pos hM_pos)
  obtain ⟨hm_neg, hlt_neg⟩ := hstep (-M) (by rw [abs_neg, abs_of_pos hM_pos])
  refine ⟨hm_pos, hm_neg, ?_, ?_⟩
  · have h1 := neg_of_mul_neg_right hlt_pos hM_pos.le; dsimp [m₀] at h1; linarith
  · have h2 : 0 < sepRHS a r u (sepBarrier a r (-M) u) - (m₀ + (-M) * r ^ 2) := by
      rcases mul_neg_iff.mp hlt_neg with ⟨_, hB⟩ | ⟨_, hB⟩ <;> [linarith; exact hB]
    dsimp [m₀] at h2; linarith

/-- Quantitative `O(r^3)` error bound for `phiCross a r - phiCrossApprox2 a r` on `[0, r_0)`. -/
theorem phiCross_sub_approx2_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ r₀ > 0, r₀ ≤ sepRateBound a ∧
      ∃ C > 0, ∀ r ∈ Ico 0 r₀, |phiCross a r - phiCrossApprox2 a r| ≤ C * r ^ 3 := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1; have h2a : 0 < 2 - a := by linarith
  obtain ⟨M, hM_pos, r₀, hr₀_pos, hr₀_sep, hvec, hbar⟩ := sepBarrier_bounds ha0 ha1
  let r₁ := min r₀ 1
  let C : ℝ := 4 * M / (1 - a) + 180 / (1 - a) ^ 6 + 42 / (1 - a) ^ 7 + 8 / (1 - a) ^ 5
  refine ⟨r₁, lt_min hr₀_pos one_pos, (min_le_left _ _).trans hr₀_sep, C, by positivity,
    fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · rw [phiCross_zero, phiCrossApprox2_def, phiMin_def]; simp
  have hr_r₀ : r ∈ Ioo 0 r₀ := ⟨hr_pos, hr.2.trans_le (min_le_left _ _)⟩
  have hr_1 : r ≤ 1 := (hr.2.trans_le (min_le_right _ _)).le
  have hr_sep : r ≤ sepRateBound a := hr_r₀.2.le.trans hr₀_sep
  have hr_fs := hr_sep.trans sepRateBound_le_fsRateBound
  have hbd := fsUPlus_bounds ha0 ha1 hr_pos hr_fs
  obtain ⟨hs_sing, _, hs_Ioc⟩ := isSeparatrixGraph_iff.mp (sepPhi_spec ha0 ha1 hr_pos hr_sep)
  set u_star := fsUPlus a r; set φ_star := fsPhiPlus a r
  let m : ℝ → ℝ := fun sgn ↦ -2 / (1 - a) ^ 2 * r + sgn * r ^ 2
  have hφ_hd : HasDerivAt (sepPhi a r) (fsVecMinusSnd a r) u_star :=
    (hs_sing.contDiffAt.differentiableAt one_ne_zero).hasDerivAt.congr_deriv hs_sing.deriv
  have hbar_hd : ∀ sgn x : ℝ, HasDerivAt (sepBarrier a r sgn) (m sgn) x := fun sgn x ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ φ_star + m sgn * (u - u_star)) (m sgn) x := by
      simpa using (((hasDerivAt_id x).sub_const u_star).const_mul (m sgn)).const_add φ_star
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by dsimp [sepBarrier, m])
  have hslope_pos : Tendsto (slope (fun u ↦ sepPhi a r u - sepBarrier a r M u) u_star)
      (𝓝[>] u_star) (𝓝 (fsVecMinusSnd a r - m M)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hφ_hd.sub (hbar_hd M u_star))).mono_left
      (nhdsWithin_mono u_star fun _ (hx : _ ∈ Ioi u_star) ↦ ne_of_gt hx)
  have hslope_neg : Tendsto (slope (fun u ↦ sepBarrier a r (-M) u - sepPhi a r u) u_star)
      (𝓝[>] u_star) (𝓝 (m (-M) - fsVecMinusSnd a r)) :=
    (hasDerivAt_iff_tendsto_slope.mp ((hbar_hd (-M) u_star).sub hφ_hd)).mono_left
      (nhdsWithin_mono u_star fun _ (hx : _ ∈ Ioi u_star) ↦ ne_of_gt hx)
  have hv := hvec r hr_r₀
  have hlt_neg : m (-M) - fsVecMinusSnd a r < 0 := by dsimp [m]; linarith [hv.1]
  obtain ⟨u₀, hu₀_ev1, hu₀_ev2, hu₀_Ioo⟩ :=
    ((hslope_pos.eventually (Iio_mem_nhds (sub_neg.mpr hv.2))).and
      ((hslope_neg.eventually (Iio_mem_nhds hlt_neg)).and (Ioo_mem_nhdsGT hbd.2.1))).exists
  have h0_lt : sepBarrier a r (-M) u₀ < sepPhi a r u₀ ∧ sepPhi a r u₀ < sepBarrier a r M u₀ := by
    have hu_pos : 0 < u₀ - u_star := sub_pos.mpr hu₀_Ioo.1
    have hbar_at : ∀ sgn, sepBarrier a r sgn u_star = φ_star := fun sgn ↦ by
      dsimp [sepBarrier]; ring
    rw [slope_def_field, hs_sing.eval, hbar_at M, sub_self, sub_zero,
      div_lt_iff₀ hu_pos, zero_mul] at hu₀_ev1
    rw [slope_def_field, hs_sing.eval, hbar_at (-M), sub_self, sub_zero,
      div_lt_iff₀ hu_pos, zero_mul] at hu₀_ev2
    exact ⟨by linarith, by linarith⟩
  have hsub_hd : ∀ s, HasDerivAt (fun t : ℝ ↦ u₀ + t) 1 s := fun s ↦ by
    simpa using (hasDerivAt_const s u₀).fun_add (hasDerivAt_id s)
  have hupper : ∀ t ∈ Ico 0 (1 - u₀), sepPhi a r (u₀ + t) - sepBarrier a r M (u₀ + t) < 0 := by
    refine ODE.lt_of_hasDerivWithinAt_neg_of_ge
      (y' := fun t ↦ sepRHS a r (u₀ + t) (sepPhi a r (u₀ + t)) - m M) (T := 1 - u₀) (B := 0) ?_
      (by simpa using sub_neg.mpr h0_lt.2) ?_
    · intro s hs_mem
      have hd1 := (hs_Ioc (u₀ + s) ⟨by linarith [hs_mem.1, hu₀_Ioo.1],
        by linarith [hs_mem.2]⟩).2.comp s (hsub_hd s)
      exact ((hd1.sub ((hbar_hd M (u₀ + s)).comp s (hsub_hd s))).congr_deriv
        (by ring)).hasDerivWithinAt
    · intro s hs_mem hge
      set x := u₀ + s
      have hx_Ioc : x ∈ Ioc u_star 1 := ⟨by linarith [hs_mem.1, hu₀_Ioo.1], by linarith [hs_mem.2]⟩
      obtain ⟨hbar_mem, -, hbar_rhs, -⟩ := hbar r hr_r₀ x hx_Ioc
      have hle_φ : sepBarrier a r M x ≤ sepPhi a r x := by linarith
      have hle_rhs : sepRHS a r x (sepPhi a r x) ≤ sepRHS a r x (sepBarrier a r M x) := by
        rcases hle_φ.eq_or_lt with heq | hlt
        · rw [heq]
        · exact (sepRHS_strictAnti_phi ha0 ha1 hr_pos hr_sep hbar_mem
            (hs_Ioc x ⟨hx_Ioc.1, by linarith [hx_Ioc.2]⟩).1 hlt).le
      dsimp [m] at hle_rhs ⊢; linarith
  have hlower : ∀ t ∈ Ico 0 (1 - u₀), sepBarrier a r (-M) (u₀ + t) - sepPhi a r (u₀ + t) < 0 := by
    refine ODE.lt_of_hasDerivWithinAt_neg_of_ge
      (y' := fun t ↦ m (-M) - sepRHS a r (u₀ + t) (sepPhi a r (u₀ + t))) (T := 1 - u₀) (B := 0) ?_
      (by simpa using sub_neg.mpr h0_lt.1) ?_
    · intro s hs_mem
      have hd2 := (hs_Ioc (u₀ + s) ⟨by linarith [hs_mem.1, hu₀_Ioo.1],
        by linarith [hs_mem.2]⟩).2.comp s (hsub_hd s)
      exact ((((hbar_hd (-M) (u₀ + s)).comp s (hsub_hd s)).sub hd2).congr_deriv
        (by ring)).hasDerivWithinAt
    · intro s hs_mem hge
      set x := u₀ + s
      have hx_Ioc : x ∈ Ioc u_star 1 := ⟨by linarith [hs_mem.1, hu₀_Ioo.1], by linarith [hs_mem.2]⟩
      obtain ⟨-, hbar_mem, -, hbar_rhs⟩ := hbar r hr_r₀ x hx_Ioc
      have hle_φ : sepPhi a r x ≤ sepBarrier a r (-M) x := by linarith
      have hle_rhs : sepRHS a r x (sepBarrier a r (-M) x) ≤ sepRHS a r x (sepPhi a r x) := by
        rcases hle_φ.eq_or_lt with heq | hlt
        · rw [heq]
        · exact (sepRHS_strictAnti_phi ha0 ha1 hr_pos hr_sep
            (hs_Ioc x ⟨hx_Ioc.1, by linarith [hx_Ioc.2]⟩).1 hbar_mem hlt).le
      dsimp [m] at hle_rhs ⊢; linarith
  have ht_sep : Tendsto (sepPhi a r) (𝓝[<] 1) (𝓝 (sepPhi a r 1)) :=
    (hs_Ioc 1 ⟨hbd.2.1, by linarith⟩).2.continuousAt.continuousWithinAt
  have h1_le : sepPhi a r 1 ≤ sepBarrier a r M 1 := by
    refine le_of_tendsto_of_tendsto ht_sep (hbar_hd M 1).continuousAt.continuousWithinAt ?_
    filter_upwards [Ioo_mem_nhdsLT hu₀_Ioo.2] with x hx
    have hx_lt := hupper (x - u₀) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [add_sub_cancel] at hx_lt; linarith
  have h1_ge : sepBarrier a r (-M) 1 ≤ sepPhi a r 1 := by
    refine le_of_tendsto_of_tendsto (hbar_hd (-M) 1).continuousAt.continuousWithinAt ht_sep ?_
    filter_upwards [Ioo_mem_nhdsLT hu₀_Ioo.2] with x hx
    have hx_lt := hlower (x - u₀) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [add_sub_cancel] at hx_lt; linarith
  rw [← phiCross_eq_sepPhi hr_pos.ne'] at h1_le h1_ge
  have h1u_bd := fsUPlus_one_sub_bounds ha0 ha1 hr_pos.le hr_fs
  set e1 := phiCross a r - (φ_star - 2 / (1 - a) ^ 2 * r * (1 - u_star))
  set e2 := φ_star - fsPhiPlusApprox2 a r
  set e3 := 2 / (1 - a) ^ 2 * r * (u_star - fsUPlusApprox2 a r)
  set e4 := 2 * (2 - a) * (2 - 4 * a + a ^ 2) / (1 - a) ^ 5 * r ^ 3
  have hcross_err : |e1| ≤ 4 * M / (1 - a) * r ^ 3 := by
    have hM_eq : ∀ s, sepBarrier a r s 1 =
        φ_star - 2 / (1 - a) ^ 2 * r * (1 - u_star) + s * r ^ 2 * (1 - u_star) :=
      fun s ↦ by dsimp [sepBarrier]; ring
    rw [hM_eq M] at h1_le; rw [hM_eq (-M)] at h1_ge
    have h1 : |e1| ≤ M * r ^ 2 * (1 - u_star) := by
      dsimp [e1]; rw [abs_le]; constructor <;> linarith
    exact (h1.trans (mul_le_mul_of_nonneg_left h1u_bd.2 (by positivity))).trans_eq (by ring)
  have hpoly_eq : fsPhiPlusApprox2 a r - 2 / (1 - a) ^ 2 * r * (1 - fsUPlusApprox2 a r) -
        phiCrossApprox2 a r = e4 := by
    dsimp [e4]; rw [fsPhiPlusApprox2_def, fsUPlusApprox2_def, phiCrossApprox2_def]
    field_simp [h1a.ne', h2a.ne']; ring
  have hpoly_bd : |e4| ≤ 8 / (1 - a) ^ 5 * r ^ 3 := by
    have hq_abs : |2 - 4 * a + a ^ 2| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a - 1)]
    have h2a_abs : |2 - a| ≤ 2 := by rw [abs_of_pos h2a]; linarith
    dsimp [e4]; rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos (pow_pos h1a 5), abs_of_nonneg (pow_nonneg hr_pos.le 3)]
    calc _ ≤ 2 * 2 * 2 / (1 - a) ^ 5 * r ^ 3 := by gcongr
      _ = 8 / (1 - a) ^ 5 * r ^ 3 := by ring
  have hu_err_scaled : |e3| ≤ 42 / (1 - a) ^ 7 * r ^ 3 := by
    dsimp [e3]; rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 2 / (1 - a) ^ 2 * r * (21 / (1 - a) ^ 5 * r ^ 3) :=
          mul_le_mul_of_nonneg_left (fsUPlus_sub_approx2_bound ha0 ha1 hr_pos.le hr_fs)
            (by positivity)
      _ = 42 / (1 - a) ^ 7 * r * r ^ 3 := by field_simp [h1a.ne']; ring
      _ ≤ 42 / (1 - a) ^ 7 * 1 * r ^ 3 := by gcongr
      _ = 42 / (1 - a) ^ 7 * r ^ 3 := by ring
  have hphi_err := fsPhiPlus_sub_approx2_bound ha0 ha1 hr_pos.le hr_fs
  rw [show phiCross a r - phiCrossApprox2 a r = e1 + (e2 + e3 + e4) by
    dsimp [e1, e2, e3]; rw [← hpoly_eq]; ring]
  have h234 : |e2 + e3 + e4| ≤ |e2| + |e3| + |e4| :=
    (abs_add_le (e2 + e3) e4).trans (add_le_add (abs_add_le e2 e3) le_rfl)
  have h1234 : |e1 + (e2 + e3 + e4)| ≤ |e1| + (|e2| + |e3| + |e4|) :=
    (abs_add_le e1 (e2 + e3 + e4)).trans (add_le_add le_rfl h234)
  dsimp [C]; linarith

/-- Second-order `r \to 0^+` asymptotic expansion of `\phi_{\mathrm{cross}}(a, r)`:
`\phi_{\mathrm{cross}}(a, r) - \phi_{\mathrm{cross}, 2}(a, r) = O(r^3)`. -/
theorem phiCross_asymptotic2 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (fun r ↦ phiCross a r - phiCrossApprox2 a r) =O[𝓝[>] 0] (fun r ↦ r ^ 3) := by
  obtain ⟨r₀, hr₀, _, C, _, hbd⟩ := phiCross_sub_approx2_bound ha0 ha1
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hr.1 3)]
  exact hbd r ⟨hr.1.le, hr.2⟩

/-- First-order `r \to 0^+` asymptotic expansion of `\phi_{\mathrm{cross}}(a, r)`:
`\phi_{\mathrm{cross}}(a, r) = \phi_{\min}(a) + \frac{2}{(1 - a)(2 - a)} r + O(r^2)`. -/
theorem phiCross_asymptotic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (fun r ↦ phiCross a r - (phiMin a + 2 / ((1 - a) * (2 - a)) * r)) =O[𝓝[>] 0]
      (fun r ↦ r ^ 2) := by
  have hquad : (fun r : ℝ ↦ -(4 / (1 - a) ^ 2 * r ^ 2)) =O[𝓝[>] 0] (fun r ↦ r ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨|4 / (1 - a) ^ 2|, Eventually.of_forall fun r ↦ ?_⟩
    simp only [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg r)]; exact le_rfl
  have hr3 : (fun r : ℝ ↦ r ^ 3) =O[𝓝[>] 0] (fun r ↦ r ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    simp only [Real.norm_eq_abs, one_mul, abs_of_pos (pow_pos hr.1 3),
      abs_of_pos (pow_pos hr.1 2)]
    nlinarith [sq_nonneg r, hr.2]
  refine ((phiCross_asymptotic2 ha0 ha1).trans hr3 |>.add hquad).congr'
    (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [phiCrossApprox2_def, phiMin_def]; ring

end CrossingAsymptotics

/-! ### 4. Continuity of `phiCross` on `[0, r_{\mathrm{sep}}(a)]` -/

section CrossingContinuity

private lemma sepRHS_sub_r_le {a r₁ r₂ u φ D₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (h1 : r₁ ≤ sepRateBound a) (h2 : r₂ ≤ sepRateBound a)
    (hz₁ : (u, φ) ∈ sepDomain a r₁) (hz₂ : (u, φ) ∈ sepDomain a r₂) (hu1 : u ≤ 1)
    (hD₀ : 0 < D₀) (hD₁ : D₀ ≤ sepDen a r₁ u φ) (hD₂ : D₀ ≤ sepDen a r₂ u φ) :
    |sepRHS a r₁ u φ - sepRHS a r₂ u φ| ≤ 4 / D₀ ^ 2 * |r₁ - r₂| := by
  have hp₁ := sepDomain_mem_properties ha0 ha1 hr₁ h1 hz₁
  have hp₂ := sepDomain_mem_properties ha0 ha1 hr₂ h2 hz₂
  have hφ_pos : 0 < φ := hp₁.2.2.1; have hφ_lt1 : φ < 1 := (mem_sepDomain_iff.mp hz₁).2.2.2
  have hu_pos : 0 < u := by linarith [hp₁.2.2.2.1]
  have h1u_le1 : |u - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h1φu_abs : |1 - φ * u| ≤ 1 := by rw [abs_of_nonneg (by nlinarith)]; nlinarith
  have hN_abs : |1 + a * φ - 2 * φ * u| ≤ 4 := by rw [abs_le]; constructor <;> nlinarith
  rw [show sepRHS a r₁ u φ - sepRHS a r₂ u φ =
      (r₁ - r₂) * (1 + a * φ - 2 * φ * u) * (1 - φ * u) * (u - 1) * (u - a) /
        (sepDen a r₁ u φ * sepDen a r₂ u φ) by
    rw [sepRHS_def, sepRHS_def]; field_simp [hp₁.2.2.2.2.2.1.ne', hp₂.2.2.2.2.2.1.ne']
    rw [sepDen_def, sepDen_def]; ring]
  rw [abs_div, abs_of_pos (mul_pos hp₁.2.2.2.2.2.1 hp₂.2.2.2.2.2.1)]
  simp only [abs_mul, abs_of_pos hp₁.2.2.2.1]
  have hua_nn : 0 ≤ u - a := hp₁.2.2.2.1.le
  have hua_le1 : u - a ≤ 1 := by linarith
  have hnum : |r₁ - r₂| * |1 + a * φ - 2 * φ * u| * |1 - φ * u| * |u - 1| * (u - a) ≤
      4 * |r₁ - r₂| :=
    calc _ ≤ |r₁ - r₂| * 4 * 1 * 1 * 1 := by gcongr
      _ = 4 * |r₁ - r₂| := by ring
  calc _ ≤ 4 * |r₁ - r₂| / (sepDen a r₁ u φ * sepDen a r₂ u φ) :=
        div_le_div_of_nonneg_right hnum (mul_pos hp₁.2.2.2.2.2.1 hp₂.2.2.2.2.2.1).le
    _ ≤ 4 * |r₁ - r₂| / D₀ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hD₀) (by nlinarith)
    _ = 4 / D₀ ^ 2 * |r₁ - r₂| := by ring

private lemma sepPhi_sub_le_at_one {a r₁ r₂ u₁ D₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr₁_pos : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ sepRateBound a)
    (hu₁_gt : fsUPlus a r₁ < u₁) (hu₁_lt : u₁ < 1) (hD₀ : 0 < D₀)
    (hD₁ : ∀ {u φ}, u ∈ Icc u₁ 1 → (u, φ) ∈ sepDomain a r₁ → D₀ ≤ sepDen a r₁ u φ)
    (hD₂ : ∀ {u φ}, u ∈ Icc u₁ 1 → (u, φ) ∈ sepDomain a r₂ → D₀ ≤ sepDen a r₂ u φ) :
    sepPhi a r₂ 1 - sepPhi a r₁ 1 ≤ (sepPhi a r₂ u₁ - sepPhi a r₁ u₁) + 4 / D₀ ^ 2 * (r₂ - r₁) := by
  have hr₁ : r₁ ≤ sepRateBound a := hr₁₂.le.trans hr₂
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁₂
  have hr₁_fs := hr₁.trans sepRateBound_le_fsRateBound
  have hbd₁ := fsUPlus_bounds ha0 ha1 hr₁_pos hr₁_fs
  have hu₂_gt : fsUPlus a r₂ < u₁ :=
    (fsUPlus_strictAnti ha0 ha1 ⟨hr₁_pos.le, hr₁_fs⟩
      ⟨hr₂_pos.le, hr₂.trans sepRateBound_le_fsRateBound⟩ hr₁₂).trans hu₁_gt
  obtain ⟨_, _, hs₁_Ioc⟩ := isSeparatrixGraph_iff.mp (sepPhi_spec ha0 ha1 hr₁_pos hr₁)
  obtain ⟨_, _, hs₂_Ioc⟩ := isSeparatrixGraph_iff.mp (sepPhi_spec ha0 ha1 hr₂_pos hr₂)
  let h : ℝ → ℝ := fun u ↦ sepPhi a r₂ u - sepPhi a r₁ u
  have hcont : ContinuousOn h (Icc u₁ 1) := fun u hu ↦
    ((hs₂_Ioc u ⟨hu₂_gt.trans_le hu.1, by linarith [hu.2]⟩).2.continuousAt.sub
      (hs₁_Ioc u ⟨hu₁_gt.trans_le hu.1,
        by linarith [hu.2]⟩).2.continuousAt).continuousWithinAt
  have hderiv : ∀ u ∈ Ioo u₁ 1, HasDerivAt h
      (sepRHS a r₂ u (sepPhi a r₂ u) - sepRHS a r₁ u (sepPhi a r₁ u)) u := fun u hu ↦
    (hs₂_Ioc u ⟨hu₂_gt.trans hu.1, by linarith [hu.2]⟩).2.sub
      (hs₁_Ioc u ⟨hu₁_gt.trans hu.1, by linarith [hu.2]⟩).2
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope h _ hu₁_lt hcont hderiv
  have hc_Icc : c ∈ Icc u₁ 1 := Ioo_subset_Icc_self hc_mem
  have hmc1 := (hs₁_Ioc c ⟨hu₁_gt.trans hc_mem.1, by linarith [hc_mem.2]⟩).1
  have hmc2 := (hs₂_Ioc c ⟨hu₂_gt.trans hc_mem.1, by linarith [hc_mem.2]⟩).1
  have hmc1_in2 : (c, sepPhi a r₁ c) ∈ sepDomain a r₂ := by
    rw [mem_sepDomain_iff] at hmc1 ⊢
    exact ⟨hu₂_gt.trans hc_mem.1, by linarith [hc_mem.2], hmc1.2.2⟩
  have hφ_lt := sepPhi_lt_of_lt ha0 ha1 hr₁_pos hr₁₂ hr₂ ⟨hu₁_gt.le.trans hc_Icc.1, hc_Icc.2⟩
  have hp1 : sepRHS a r₂ c (sepPhi a r₂ c) - sepRHS a r₂ c (sepPhi a r₁ c) < 0 :=
    sub_neg.mpr (sepRHS_strictAnti_phi ha0 ha1 hr₂_pos hr₂ hmc1_in2 hmc2 hφ_lt)
  have hp2 := sepRHS_sub_r_le ha0 ha1 hr₂_pos hr₁_pos hr₂ hr₁ hmc1_in2 hmc1 hc_Icc.2 hD₀
    (hD₂ hc_Icc hmc1_in2) (hD₁ hc_Icc hmc1)
  rw [abs_of_pos (sub_pos.mpr hr₁₂)] at hp2
  have hslope_le : sepRHS a r₂ c (sepPhi a r₂ c) - sepRHS a r₁ c (sepPhi a r₁ c) ≤
      4 / D₀ ^ 2 * (r₂ - r₁) := by linarith [(abs_le.mp hp2).2]
  have heq : h 1 - h u₁ =
      (sepRHS a r₂ c (sepPhi a r₂ c) - sepRHS a r₁ c (sepPhi a r₁ c)) * (1 - u₁) := by
    rw [hc_eq]; field_simp [(sub_pos.mpr hu₁_lt).ne']
  have hnn : 0 ≤ 4 / D₀ ^ 2 * (r₂ - r₁) := mul_nonneg (by positivity) (sub_nonneg.mpr hr₁₂.le)
  have h1u_le : (sepRHS a r₂ c (sepPhi a r₂ c) - sepRHS a r₁ c (sepPhi a r₁ c)) * (1 - u₁) ≤
      4 / D₀ ^ 2 * (r₂ - r₁) :=
    (mul_le_mul hslope_le (by linarith [hu₁_gt, hbd₁.2.2.1])
      (sub_nonneg.mpr hu₁_lt.le) hnn).trans_eq (mul_one _)
  dsimp [h] at heq; linarith

/-- Continuity of the separatrix crossing value `r \mapsto \phi_{\mathrm{cross}}(a, r)` on
`[0, r_{\mathrm{sep}}(a)]`. -/
theorem phiCross_continuousOn {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ContinuousOn (phiCross a) (Icc 0 (sepRateBound a)) := by
  intro r₀ hr₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  rcases eq_or_lt_of_le hr₀.1 with rfl | hr₀_pos
  · have h1a : 0 < 1 - a := sub_pos.mpr ha1; have h2a : 0 < 2 - a := by linarith
    obtain ⟨r₁, hr₁_pos, _, C, hC_pos, hbd⟩ := phiCross_sub_approx2_bound ha0 ha1
    set K : ℝ := C + 2 / ((1 - a) * (2 - a)) + 4 / (1 - a) ^ 2
    have hK_pos : 0 < K := by positivity
    refine ⟨min r₁ (min 1 (ε / K)), lt_min hr₁_pos (lt_min one_pos (div_pos hε hK_pos)),
      fun r hr_mem hr_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_mem.1] at hr_dist
    rw [Real.dist_eq]
    obtain ⟨hr_r1, hr_1, hr_K⟩ : r < r₁ ∧ r < 1 ∧ r < ε / K := by
      simpa only [lt_min_iff] using hr_dist
    have hr0_le : 0 ≤ r := hr_mem.1
    have hr2_le : r ^ 2 ≤ r := by nlinarith [hr_1, hr0_le]
    have hr3_le : r ^ 3 ≤ r := by nlinarith [hr2_le, hr0_le]
    have h1 : |phiCross a r - phiCrossApprox2 a r| ≤ C * r :=
      (hbd r ⟨hr0_le, hr_r1⟩).trans (mul_le_mul_of_nonneg_left hr3_le hC_pos.le)
    have h2 : |phiCrossApprox2 a r - phiCross a 0| ≤
        (2 / ((1 - a) * (2 - a)) + 4 / (1 - a) ^ 2) * r := by
      rw [phiCross_zero, phiCrossApprox2_def, phiMin_def,
        show (2 - a)⁻¹ + 2 / ((1 - a) * (2 - a)) * r - 4 / (1 - a) ^ 2 * r ^ 2 - (2 - a)⁻¹ =
          2 / ((1 - a) * (2 - a)) * r - 4 / (1 - a) ^ 2 * r ^ 2 by ring]
      calc |2 / ((1 - a) * (2 - a)) * r - 4 / (1 - a) ^ 2 * r ^ 2|
          ≤ |2 / ((1 - a) * (2 - a)) * r| + |4 / (1 - a) ^ 2 * r ^ 2| := abs_sub _ _
        _ = 2 / ((1 - a) * (2 - a)) * r + 4 / (1 - a) ^ 2 * r ^ 2 := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ 2 / ((1 - a) * (2 - a)) * r + 4 / (1 - a) ^ 2 * r := by gcongr
        _ = (2 / ((1 - a) * (2 - a)) + 4 / (1 - a) ^ 2) * r := by ring
    have hKr : K * r < ε :=
      (mul_lt_mul_of_pos_left hr_K hK_pos).trans_eq (mul_div_cancel₀ _ hK_pos.ne')
    have htri := abs_sub_le (phiCross a r) (phiCrossApprox2 a r) (phiCross a 0)
    dsimp [K] at hKr; linarith
  set η := ε / 2; have η_pos : 0 < η := half_pos hε
  have hr₀_fs : r₀ ≤ fsRateBound a := hr₀.2.trans sepRateBound_le_fsRateBound
  have hbd₀ := fsUPlus_bounds ha0 ha1 hr₀_pos hr₀_fs
  obtain ⟨hs₀_sing, _, _⟩ := isSeparatrixGraph_iff.mp (sepPhi_spec ha0 ha1 hr₀_pos hr₀.2)
  have htend_φ : Tendsto (sepPhi a r₀) (𝓝[>] (fsUPlus a r₀)) (𝓝 (fsPhiPlus a r₀)) := by
    simpa only [hs₀_sing.eval] using
      hs₀_sing.contDiffAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend_inv : Tendsto (fun u : ℝ ↦ (2 * u - a)⁻¹) (𝓝[>] (fsUPlus a r₀))
      (𝓝 (fsPhiPlus a r₀)) := by
    rw [fsPhiPlus_def]
    exact (ContinuousAt.inv₀ (by fun_prop) (by linarith [hbd₀.1])).tendsto.mono_left
      nhdsWithin_le_nhds
  obtain ⟨u₁, hu₁_φ, hu₁_inv, hu₁_Ioo⟩ :=
    ((htend_φ.eventually (Metric.ball_mem_nhds (fsPhiPlus a r₀)
      (div_pos η_pos (by norm_num : (0 : ℝ) < 3)))).and
      ((htend_inv.eventually (Metric.ball_mem_nhds (fsPhiPlus a r₀)
        (div_pos η_pos (by norm_num : (0 : ℝ) < 3)))).and
        (Ioo_mem_nhdsGT hbd₀.2.1))).exists
  let u₂ : ℝ := (fsUPlus a r₀ + u₁) / 2
  have hu₂_gt : fsUPlus a r₀ < u₂ := by dsimp [u₂]; linarith [hu₁_Ioo.1]
  have hu₂_lt : u₂ < u₁ := by dsimp [u₂]; linarith [hu₁_Ioo.1]
  set D₀ := (u₁ - a) * ((u₁ - (1 + a) / 2) * (u₁ - u₂) / 2)
  have hD₀_pos : 0 < D₀ := by
    have : 0 < u₁ - a := by linarith [hbd₀.2.2.1, hu₁_Ioo.1]
    have : 0 < u₁ - (1 + a) / 2 := by linarith [hbd₀.1, hu₁_Ioo.1]
    have : 0 < u₁ - u₂ := by linarith
    positivity
  set M := 4 / D₀ ^ 2; have hM_pos : 0 < M := by positivity
  have hr₀_fs_mem : r₀ ∈ Icc 0 (fsRateBound a) := ⟨hr₀_pos.le, hr₀_fs⟩
  obtain ⟨δu, hδu_pos, hδu⟩ := Metric.continuousWithinAt_iff.mp
    (fsUPlus_continuousOn ha0 ha1 r₀ hr₀_fs_mem) (u₂ - fsUPlus a r₀) (sub_pos.mpr hu₂_gt)
  obtain ⟨δφ, hδφ_pos, hδφ⟩ := Metric.continuousWithinAt_iff.mp
    (fsPhiPlus_continuousOn ha0 ha1 r₀ hr₀_fs_mem) (η / 3) (div_pos η_pos (by norm_num))
  refine ⟨min (r₀ / 2) (min δu (min δφ (η / (3 * M)))),
    lt_min (half_pos hr₀_pos) (lt_min hδu_pos (lt_min hδφ_pos (div_pos η_pos (by positivity)))),
    fun r hr_mem hr_dist ↦ ?_⟩
  rw [Real.dist_eq] at hr_dist ⊢
  obtain ⟨hr_r₀2, hr_δu, hr_δφ, hr_M_bd⟩ :
      |r - r₀| < r₀ / 2 ∧ |r - r₀| < δu ∧ |r - r₀| < δφ ∧ |r - r₀| < η / (3 * M) := by
    simpa only [lt_min_iff] using hr_dist
  have hr_pos : 0 < r := by linarith [(abs_lt.mp hr_r₀2).1]
  have hr_fs : r ≤ fsRateBound a := hr_mem.2.trans sepRateBound_le_fsRateBound
  have hr_u₂ : fsUPlus a r < u₂ := by
    have h := hδu ⟨hr_mem.1, hr_fs⟩ (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
  have hr_φ : |fsPhiPlus a r - fsPhiPlus a r₀| < η / 3 := by
    have h := hδφ ⟨hr_mem.1, hr_fs⟩ (by rwa [Real.dist_eq])
    rwa [Real.dist_eq] at h
  have hr_M : M * |r - r₀| < η / 3 :=
    (mul_lt_mul_of_pos_left hr_M_bd hM_pos).trans_eq (by field_simp [hM_pos.ne'])
  have hden_lb : ∀ {r' u φ : ℝ}, 0 < r' → r' ≤ sepRateBound a → fsUPlus a r' < u₂ →
      u ∈ Icc u₁ 1 → (u, φ) ∈ sepDomain a r' → D₀ ≤ sepDen a r' u φ := by
    intro r' u φ hr'_pos hr' hu_lt hu_mem hz
    have humin :=
      (fsUMinus_inadmissible ha0 ha1 hr'_pos (hr'.trans sepRateBound_le_fsRateBound)).2.1
    have hinv := (sepDomain_mem_properties ha0 ha1 hr'_pos hr' hz).2.1
    have hlb := sepDen_uniform_lower_bound ha0 ha1 hr'_pos hr' (hu_lt.trans hu₂_lt) hu_mem.1
      hu_mem.2 hinv
    refine le_trans ?_ hlb
    have hua : 0 ≤ u₁ - a := by linarith [hbd₀.2.2.1, hu₁_Ioo.1]
    have hp1 : 0 ≤ u₁ - (1 + a) / 2 := by linarith [hbd₀.1, hu₁_Ioo.1]
    have hp2 : 0 ≤ u₁ - u₂ := by linarith
    have h1 : u₁ - (1 + a) / 2 ≤ (1 + 2 * r') * (u₁ - fsUMinus a r') := by
      have : 1 * (u₁ - (1 + a) / 2) ≤ (1 + 2 * r') * (u₁ - fsUMinus a r') := by gcongr; linarith
      linarith
    have hprod : (u₁ - (1 + a) / 2) * (u₁ - u₂) ≤
        (1 + 2 * r') * (u₁ - fsUMinus a r') * (u₁ - fsUPlus a r') := by gcongr; linarith
    dsimp [D₀]; gcongr
  obtain ⟨_, _, hs_Ioc⟩ := isSeparatrixGraph_iff.mp (sepPhi_spec ha0 ha1 hr_pos hr_mem.2)
  rcases lt_trichotomy r r₀ with hlt | rfl | hgt
  · have hsub := sepPhi_sub_le_at_one ha0 ha1 hr_pos hlt hr₀.2 (hr_u₂.trans hu₂_lt) hu₁_Ioo.2
      hD₀_pos (hden_lb hr_pos hr_mem.2 hr_u₂) (hden_lb hr₀_pos hr₀.2 hu₂_gt)
    have hφ_lt := sepPhi_lt_of_lt (u := 1) ha0 ha1 hr_pos hlt hr₀.2
      ⟨(hr_u₂.trans hu₂_lt).trans hu₁_Ioo.2 |>.le, le_rfl⟩
    have hinv_lt := (sepDomain_mem_properties ha0 ha1 hr_pos hr_mem.2
      (hs_Ioc u₁ ⟨hr_u₂.trans hu₂_lt, by linarith [hu₁_Ioo.2]⟩).1).2.1
    have hφ₀_lt : sepPhi a r₀ u₁ < fsPhiPlus a r₀ := by
      rw [← sepPhi_at_fsUPlus ha0 ha1 hr₀_pos hr₀.2]
      exact sepPhi_strictAntiOn ha0 ha1 hr₀_pos hr₀.2 ⟨le_rfl, by linarith [hbd₀.2.1]⟩
        ⟨hu₁_Ioo.1.le, by linarith [hu₁_Ioo.2]⟩ hu₁_Ioo.1
    rw [Real.dist_eq] at hu₁_inv
    rw [phiCross_eq_sepPhi hr_pos.ne', phiCross_eq_sepPhi hr₀_pos.ne',
      abs_of_neg (sub_neg.mpr hφ_lt), neg_sub]
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hr_M
    dsimp [M] at hr_M; linarith [(abs_lt.mp hu₁_inv).1, show η = ε / 2 from rfl]
  · simp [hε]
  · have hsub := sepPhi_sub_le_at_one ha0 ha1 hr₀_pos hgt hr_mem.2 hu₁_Ioo.1 hu₁_Ioo.2
      hD₀_pos (hden_lb hr₀_pos hr₀.2 hu₂_gt) (hden_lb hr_pos hr_mem.2 hr_u₂)
    have hφ_lt := sepPhi_lt_of_lt (u := 1) ha0 ha1 hr₀_pos hgt hr_mem.2
      ⟨(hu₁_Ioo.1.trans hu₁_Ioo.2).le, le_rfl⟩
    have hbd := fsUPlus_bounds ha0 ha1 hr_pos hr_fs
    have hφ_lt_plus : sepPhi a r u₁ < fsPhiPlus a r := by
      rw [← sepPhi_at_fsUPlus ha0 ha1 hr_pos hr_mem.2]
      exact sepPhi_strictAntiOn ha0 ha1 hr_pos hr_mem.2 ⟨le_rfl, by linarith [hbd.2.1]⟩
        ⟨(hr_u₂.trans hu₂_lt).le, by linarith [hu₁_Ioo.2]⟩ (hr_u₂.trans hu₂_lt)
    rw [Real.dist_eq] at hu₁_φ
    rw [phiCross_eq_sepPhi hr_pos.ne', phiCross_eq_sepPhi hr₀_pos.ne',
      abs_of_pos (sub_pos.mpr hφ_lt)]
    rw [abs_of_pos (sub_pos.mpr hgt)] at hr_M
    dsimp [M] at hr_M
    linarith [(abs_lt.mp hu₁_φ).1, (abs_lt.mp hr_φ).2, show η = ε / 2 from rfl]

end CrossingContinuity

end Papers.arxiv_2610_12319
