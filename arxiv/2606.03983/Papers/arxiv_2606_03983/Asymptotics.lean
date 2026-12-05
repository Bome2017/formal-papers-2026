module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Pino Carmona, "Cylindrical
   generalized Ricci solitons in three dimensions", arXiv:2606.03983,
   https://arxiv.org/abs/2606.03983. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_03983.ExplicitProfiles

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Geometry, Curvature Decay, and Non-Isometry of Cylindrical Solitons

This module formalizes Section 5 (`Asymptotic geometry and curvature decay`), `Corollary 1.2`,
and `Remark 5.3` of Miguel Pino Carmona,
*Cylindrical generalized Ricci solitons in three dimensions* (`arXiv:2606.03983`):

1. **Cylindrical geometric invariants**: Unit-height principal orbit area `S(t) = 2π φ(t) ψ(t)`,
   warped-product sectional curvatures `K_{tθ} = -φ''/φ`, `K_{tz} = -ψ''/ψ`,
   `K_{θz} = -φ'ψ'/(φψ)`, scalar curvature `s^g = 2(K_{tθ} + K_{tz} + K_{θz})`, and flux norm
   squared `|H|_g² = k² e^{2f}`.
2. **Power-law decay for `C = 0` (`Section 5.1`, `Corollary 1.2(i)`)**: Exact rational formulas
   (`\eqref{eq:sectionalcurvaturesC0}`), logarithmic slice volume growth
   `∫₀ᵀ S(t) dt = (4π / k²) ln(1 + (kT/2)²) ~ (8π / k²) ln T`, mixed sectional curvatures with
   `K_{tz} > 0` for `t < √2/k` and `K_{tz} < 0` for `t > √2/k`, `t → ∞` limits
   `S(t) t → 8π/k²`, `|H|_g² t⁴ → 16/k²`, `K_{tθ} t⁴ → 12/k²`, `K_{tz} t² → -2`,
   `K_{θz} t⁴ → 4/k²`, `s^g t² → -4`, smooth extension `s^g(0) = (5/2) k²` at the origin, and the
   flat limit `(φ_k, ψ_k, f_k) → (t, 1, 0)` as `k → 0`.
3. **Exponential convergence for `C > 0` (`Section 5.2`, `Corollary 1.2(ii)`)**: Finite asymptotic
   cylinder radii `φ_∞ = 2 / √(C + k²)`, `ψ_∞ = √C / √(C + k²)`, orbit area
   `S_∞ = 4π √C / (C + k²)`, `O(e^{-√C t})` exponential convergence of `φ, ψ`, sectional curvatures,
   and scalar curvature, `O(e^{-2√C t})` decay of `|H|_g²`, origin scalar curvature limit
   `s^g(0) = C + (5/2) k²`, and `C → 0⁺` limits `ψ_∞ → 0`, `φ_∞ → 2 / k`.
4. **Pairwise non-isometry (`Remark 5.3` / `\label{rem:nonisometric}`)**: Incompatibility of `C = 0`
   and `C > 0` curvature asymptotics, and injectivity of the parameter map `(k, C) ↦ (s^g(0),
   ψ_∞ / φ_∞)` on `k > 0, C ≥ 0`.

## Formalization Notes

- `Remark 5.2` (`main.tex`, lines 1084–1086) asserts that as `C → 0⁺`, `φ_∞ ∼ 2 / √C` (blowing
  up) and `ψ_∞ → 1`. For any fixed `k > 0`, `φ_∞(k, C) = 2 / √(C + k²) → 2 / k` and
  `ψ_∞(k, C) = √C / √(C + k²) → 0` as `C → 0⁺`; see `not_tendsto_asymptotic_radii_remark_five_two`
  and `README.md#formalization-notes`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace Papers.arxiv_2606_03983

/-! ### 1. Cylindrical Geometric Invariants -/

/-- Principal orbit area per unit axial length `S(t) = 2π φ(t) ψ(t)` (`Section 5.1`). -/
def orbitSliceArea (φ ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * Real.pi * φ t * ψ t

theorem orbitSliceArea_def (φ ψ : ℝ → ℝ) (t : ℝ) :
    orbitSliceArea φ ψ t = 2 * Real.pi * φ t * ψ t := rfl

/-- Radial-angular sectional curvature `K_{tθ}(t) = -φ''(t) / φ(t)` (`Section 5.1`). -/
def secCurvTTheta (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(iteratedDeriv 2 φ t) / φ t

theorem secCurvTTheta_def (φ : ℝ → ℝ) (t : ℝ) :
    secCurvTTheta φ t = -(iteratedDeriv 2 φ t) / φ t := rfl

/-- Radial-axial sectional curvature `K_{tz}(t) = -ψ''(t) / ψ(t)` (`Section 5.1`). -/
def secCurvTZ (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(iteratedDeriv 2 ψ t) / ψ t

theorem secCurvTZ_def (ψ : ℝ → ℝ) (t : ℝ) :
    secCurvTZ ψ t = -(iteratedDeriv 2 ψ t) / ψ t := rfl

/-- Angular-axial sectional curvature `K_{θz}(t) = -φ'(t) ψ'(t) / (φ(t) ψ(t))`
(`Section 5.1`). -/
def secCurvThetaZ (φ ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(deriv φ t * deriv ψ t) / (φ t * ψ t)

theorem secCurvThetaZ_def (φ ψ : ℝ → ℝ) (t : ℝ) :
    secCurvThetaZ φ ψ t = -(deriv φ t * deriv ψ t) / (φ t * ψ t) := rfl

/-- Scalar curvature `s^g(t) = 2 (K_{tθ}(t) + K_{tz}(t) + K_{θz}(t))` (`Section 5.1`). -/
def cylScalarCurvature (φ ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * (secCurvTTheta φ t + secCurvTZ ψ t + secCurvThetaZ φ ψ t)

theorem cylScalarCurvature_def (φ ψ : ℝ → ℝ) (t : ℝ) :
    cylScalarCurvature φ ψ t = 2 * (secCurvTTheta φ t + secCurvTZ ψ t + secCurvThetaZ φ ψ t) := rfl

/-- Squared norm of the `3`-form flux `|H|_g²(t) = k² e^{2 f(t)}` (`Section 5.1`). -/
def fluxNormSq (k : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  k ^ 2 * Real.exp (2 * f t)

theorem fluxNormSq_def (k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    fluxNormSq k f t = k ^ 2 * Real.exp (2 * f t) := rfl

/-- Scalar curvature at the `z`-axis origin `s^g(0) = C + (5/2) k²` (`Remark 5.3`). -/
def scalarCurvatureAtZero (k C : ℝ) : ℝ :=
  C + (5 / 2) * k ^ 2

theorem scalarCurvatureAtZero_def (k C : ℝ) :
    scalarCurvatureAtZero k C = C + (5 / 2) * k ^ 2 := rfl

/-- Smooth extension of the `C = 0` scalar curvature across `t = 0`. -/
def cylScalarCurvatureZeroExt (k t : ℝ) : ℝ :=
  (k ^ 2 / 2) * (5 - 2 * (k * t / 2) ^ 2) / (1 + (k * t / 2) ^ 2) ^ 2

theorem cylScalarCurvatureZeroExt_def (k t : ℝ) :
    cylScalarCurvatureZeroExt k t =
      (k ^ 2 / 2) * (5 - 2 * (k * t / 2) ^ 2) / (1 + (k * t / 2) ^ 2) ^ 2 := rfl

private lemma iteratedDeriv_two_eq (g : ℝ → ℝ) :
    iteratedDeriv 2 g = deriv (deriv g) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma pos_quad (x : ℝ) : 0 < 1 + x ^ 2 := by
  positivity

/-! ### 2. Case `C = 0`: Exact Formulas and Power-Law Decay (`Section 5.1`, `Corollary 1.2(i)`) -/

/-- Exact principal orbit unit-height area `S(t) = 2π t / (1 + (kt/2)²)` for `C = 0`
(`Section 5.1`). -/
theorem orbitSliceArea_phiZero_psiZero (k t : ℝ) :
    orbitSliceArea (phiZero k) (psiZero k) t =
      2 * Real.pi * t / (1 + (k * t / 2) ^ 2) := by
  simp only [orbitSliceArea, phiZero_apply, psiZero_apply]
  have hpos : 0 < 1 + (k * t / 2) ^ 2 := pos_quad _
  have hne : Real.sqrt (1 + (k * t / 2) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Exact slice volume `∫₀ᵀ S(t) dt = (4π / k²) ln(1 + (kT/2)²)` for `C = 0` and `k ≠ 0`
(`Section 5.1`). -/
theorem integral_orbitSliceArea_phiZero_psiZero {k : ℝ} (hk : k ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, orbitSliceArea (phiZero k) (psiZero k) t =
      (4 * Real.pi / k ^ 2) * Real.log (1 + (k * T / 2) ^ 2) := by
  let F : ℝ → ℝ := fun t ↦ (4 * Real.pi / k ^ 2) * Real.log (1 + (k * t / 2) ^ 2)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt F (orbitSliceArea (phiZero k) (psiZero k) t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ k * s / 2) (k / 2) t := by
      simpa using ((hasDerivAt_id t).const_mul k).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 + (k * s / 2) ^ 2) (2 * (k * t / 2) ^ 1 * (k / 2)) t :=
      (h1.pow 2).const_add 1
    have hlog := (h2.log (pos_quad _).ne').const_mul (4 * Real.pi / k ^ 2)
    refine hlog.congr_deriv ?_
    rw [orbitSliceArea_phiZero_psiZero]
    have hne : 1 + (k * t / 2) ^ 2 ≠ 0 := (pos_quad _).ne'
    field_simp [hk, hne]
    ring
  have hint : IntervalIntegrable (orbitSliceArea (phiZero k) (psiZero k)) volume 0 T := by
    have hcont : Continuous (orbitSliceArea (phiZero k) (psiZero k)) := by
      have heq : orbitSliceArea (phiZero k) (psiZero k) =
          fun t ↦ 2 * Real.pi * t / (1 + (k * t / 2) ^ 2) :=
        funext (orbitSliceArea_phiZero_psiZero k)
      rw [heq]
      exact (continuous_const.mul continuous_id).div (by fun_prop) fun t ↦ (pos_quad _).ne'
    exact hcont.intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

/-- Exact flux norm squared `|H|_g²(t) = k² / (1 + (kt/2)²)²` for `C = 0` (`Section 5.1`). -/
theorem fluxNormSq_fZero (k t : ℝ) :
    fluxNormSq k (fZero k) t = k ^ 2 / (1 + (k * t / 2) ^ 2) ^ 2 := by
  have hpos : 0 < 1 + (k * t / 2) ^ 2 := pos_quad _
  simp only [fluxNormSq, fZero_apply]
  have hexp : Real.exp (2 * -Real.log (1 + (k * t / 2) ^ 2)) =
      (1 + (k * t / 2) ^ 2)⁻¹ ^ 2 := by
    rw [show 2 * -Real.log (1 + (k * t / 2) ^ 2) =
        (2 : ℕ) * Real.log ((1 + (k * t / 2) ^ 2)⁻¹) by rw [Real.log_inv]; norm_num,
      Real.exp_nat_mul, Real.exp_log (inv_pos.mpr hpos)]
  rw [hexp, inv_pow, ← div_eq_mul_inv]

/-- Exact sectional curvature `K_{tθ}(t) = (3k²/4) / (1 + (kt/2)²)²` for `C = 0` and `t ≠ 0`
(`\eqref{eq:sectionalcurvaturesC0}`). -/
theorem secCurvTTheta_phiZero (k : ℝ) {t : ℝ} (ht : t ≠ 0) :
    secCurvTTheta (phiZero k) t = (3 * k ^ 2 / 4) / (1 + (k * t / 2) ^ 2) ^ 2 := by
  rw [secCurvTTheta, iteratedDeriv_two_eq, (hasDerivAt_deriv_phiZero k t).deriv, phiZero_apply]
  have hpos : 0 < 1 + (k * t / 2) ^ 2 := pos_quad _
  have hne : Real.sqrt (1 + (k * t / 2) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [ht, hne]
  have hsq : Real.sqrt ((2 ^ 2 + k ^ 2 * t ^ 2) / 2 ^ 2) ^ 2 =
      (2 ^ 2 + k ^ 2 * t ^ 2) / 2 ^ 2 := Real.sq_sqrt (by positivity)
  rw [show Real.sqrt ((2 ^ 2 + k ^ 2 * t ^ 2) / 2 ^ 2) ^ 4 =
      (Real.sqrt ((2 ^ 2 + k ^ 2 * t ^ 2) / 2 ^ 2) ^ 2) ^ 2 by ring, hsq]
  ring

/-- Exact sectional curvature `K_{tz}(t) = (k²/4)(1 - 2(kt/2)²) / (1 + (kt/2)²)²` for `C = 0`
(`\eqref{eq:sectionalcurvaturesC0}`). -/
theorem secCurvTZ_psiZero (k t : ℝ) :
    secCurvTZ (psiZero k) t =
      (k ^ 2 / 4) * (1 - 2 * (k * t / 2) ^ 2) / (1 + (k * t / 2) ^ 2) ^ 2 := by
  rw [secCurvTZ, iteratedDeriv_two_eq, (hasDerivAt_deriv_psiZero k t).deriv, psiZero_apply]
  have hpos : 0 < 1 + (k * t / 2) ^ 2 := pos_quad _
  have hne : Real.sqrt (1 + (k * t / 2) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  have hsq : Real.sqrt ((2 ^ 2 + k ^ 2 * t ^ 2) / 2 ^ 2) ^ 2 =
      (2 ^ 2 + k ^ 2 * t ^ 2) / 2 ^ 2 := Real.sq_sqrt (by positivity)
  rw [show Real.sqrt ((2 ^ 2 + k ^ 2 * t ^ 2) / 2 ^ 2) ^ 4 =
      (Real.sqrt ((2 ^ 2 + k ^ 2 * t ^ 2) / 2 ^ 2) ^ 2) ^ 2 by ring, hsq]
  ring

/-- Exact sectional curvature `K_{θz}(t) = (k²/4) / (1 + (kt/2)²)²` for `C = 0` and `t ≠ 0`
(`\eqref{eq:sectionalcurvaturesC0}`). -/
theorem secCurvThetaZ_phiZero_psiZero (k : ℝ) {t : ℝ} (ht : t ≠ 0) :
    secCurvThetaZ (phiZero k) (psiZero k) t = (k ^ 2 / 4) / (1 + (k * t / 2) ^ 2) ^ 2 := by
  rw [secCurvThetaZ, (hasDerivAt_phiZero k t).deriv, (hasDerivAt_psiZero k t).deriv,
    phiZero_apply, psiZero_apply]
  have hpos : 0 < 1 + (k * t / 2) ^ 2 := pos_quad _
  have hne : Real.sqrt (1 + (k * t / 2) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [ht, hne]
  have hsq : Real.sqrt ((2 ^ 2 + k ^ 2 * t ^ 2) / 2 ^ 2) ^ 2 =
      (2 ^ 2 + k ^ 2 * t ^ 2) / 2 ^ 2 := Real.sq_sqrt (by positivity)
  rw [show Real.sqrt ((2 ^ 2 + k ^ 2 * t ^ 2) / 2 ^ 2) ^ 4 =
      (Real.sqrt ((2 ^ 2 + k ^ 2 * t ^ 2) / 2 ^ 2) ^ 2) ^ 2 by ring, hsq]
  ring

/-- Exact scalar curvature `s^g(t) = (k²/2)(5 - 2(kt/2)²) / (1 + (kt/2)²)²` for `C = 0` and `t ≠ 0`
(`Section 5.1`). -/
theorem cylScalarCurvature_phiZero_psiZero (k : ℝ) {t : ℝ} (ht : t ≠ 0) :
    cylScalarCurvature (phiZero k) (psiZero k) t = cylScalarCurvatureZeroExt k t := by
  rw [cylScalarCurvature, secCurvTTheta_phiZero k ht, secCurvTZ_psiZero k t,
    secCurvThetaZ_phiZero_psiZero k ht, cylScalarCurvatureZeroExt]
  ring

/-- Positivity of `K_{tθ}` and `K_{θz}` and sign-change threshold `t = √2 / k` of `K_{tz}` in the
`C = 0` regime (`Section 5.1`). -/
theorem sectionalCurvatures_zero_C_signs {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    0 < secCurvTTheta (phiZero k) t ∧
      0 < secCurvThetaZ (phiZero k) (psiZero k) t ∧
      (0 < secCurvTZ (psiZero k) t ↔ t < Real.sqrt 2 / k) ∧
      (secCurvTZ (psiZero k) t < 0 ↔ Real.sqrt 2 / k < t) := by
  have hden : 0 < (1 + (k * t / 2) ^ 2) ^ 2 := pow_pos (pos_quad _) 2
  have hk2 : 0 < k ^ 2 / 4 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [secCurvTTheta_phiZero k ht.ne']; positivity
  · rw [secCurvThetaZ_phiZero_psiZero k ht.ne']; positivity
  · rw [secCurvTZ_psiZero k t, div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hk2,
      sub_pos]
    constructor
    · intro hlt
      rw [lt_div_iff₀ hk, mul_comm]
      have hsq : (k * t) ^ 2 < Real.sqrt 2 ^ 2 := by
        rw [Real.sq_sqrt zero_le_two]
        linarith
      nlinarith [Real.sqrt_pos.mpr zero_lt_two]
    · intro hlt
      have hkt : k * t < Real.sqrt 2 := by
        rw [lt_div_iff₀ hk] at hlt
        linarith [mul_comm t k]
      have hsq : (k * t) ^ 2 < Real.sqrt 2 ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_pos.mpr zero_lt_two, mul_pos hk ht]) hkt
      rw [Real.sq_sqrt zero_le_two] at hsq
      linarith
  · rw [secCurvTZ_psiZero k t, div_neg_iff]
    constructor
    · rintro (⟨_, hden_neg⟩ | ⟨hnum, _⟩)
      · exfalso; linarith
      · have hsub : 1 - 2 * (k * t / 2) ^ 2 < 0 := neg_of_mul_neg_right hnum hk2.le
        rw [div_lt_iff₀ hk, mul_comm]
        have hsq : Real.sqrt 2 ^ 2 < (k * t) ^ 2 := by
          rw [Real.sq_sqrt zero_le_two]; linarith
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    · intro hlt
      right
      refine ⟨?_, hden⟩
      have hkt : Real.sqrt 2 < k * t := by
        rw [div_lt_iff₀ hk] at hlt
        linarith [mul_comm t k]
      have hsq : Real.sqrt 2 ^ 2 < (k * t) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_pos.mpr zero_lt_two]) hkt
      rw [Real.sq_sqrt zero_le_two] at hsq
      have hsub : 1 - 2 * (k * t / 2) ^ 2 < 0 := by linarith
      nlinarith

private lemma tendsto_inv_sq_atTop :
    Tendsto (fun t : ℝ ↦ (t⁻¹) ^ 2) atTop (𝓝 0) := by
  simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)

/-- `S(t) * t → 8π / k²` as `t → +∞` in the `C = 0` case (`Section 5.1`, `Corollary 1.2(i)`). -/
theorem tendsto_orbitSliceArea_phiZero_mul_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t ↦ orbitSliceArea (phiZero k) (psiZero k) t * t) atTop
      (𝓝 (8 * Real.pi / k ^ 2)) := by
  have hlim : Tendsto (fun t : ℝ ↦ (2 * Real.pi) / ((t⁻¹) ^ 2 + (k / 2) ^ 2)) atTop
      (𝓝 ((2 * Real.pi) / (0 + (k / 2) ^ 2))) :=
    tendsto_const_nhds.div (tendsto_inv_sq_atTop.add tendsto_const_nhds) (by positivity)
  have hrw : (2 * Real.pi) / (0 + (k / 2) ^ 2) = 8 * Real.pi / k ^ 2 := by
    field_simp [hk.ne']
    ring
  rw [hrw] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [orbitSliceArea_phiZero_psiZero]
  have hpos : 0 < 1 + (k * t / 2) ^ 2 := pos_quad _
  field_simp [ht.ne', hpos.ne']

/-- `(∫₀ᵀ S(t) dt) / ln T → 8π / k²` as `T → +∞` in the `C = 0` case (`Section 5.1`). -/
theorem tendsto_integral_orbitSliceArea_phiZero_div_log_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (fun T ↦ (∫ t in (0 : ℝ)..T, orbitSliceArea (phiZero k) (psiZero k) t) / Real.log T)
      atTop (𝓝 (8 * Real.pi / k ^ 2)) := by
  have hlog_atTop : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hrem : Tendsto (fun T : ℝ ↦ Real.log ((T⁻¹) ^ 2 + (k / 2) ^ 2) / Real.log T)
      atTop (𝓝 0) := by
    have hnum : Tendsto (fun T : ℝ ↦ Real.log ((T⁻¹) ^ 2 + (k / 2) ^ 2)) atTop
        (𝓝 (Real.log (0 + (k / 2) ^ 2))) :=
      (Real.continuousAt_log (by positivity : (0 : ℝ) + (k / 2) ^ 2 ≠ 0)).tendsto.comp
        (tendsto_inv_sq_atTop.add tendsto_const_nhds)
    exact hnum.div_atTop hlog_atTop
  have hlim : Tendsto (fun T : ℝ ↦
      (4 * Real.pi / k ^ 2) * (2 + Real.log ((T⁻¹) ^ 2 + (k / 2) ^ 2) / Real.log T))
      atTop (𝓝 ((4 * Real.pi / k ^ 2) * (2 + 0))) :=
    (tendsto_const_nhds.add hrem).const_mul _
  have hrw : (4 * Real.pi / k ^ 2) * (2 + 0) = 8 * Real.pi / k ^ 2 := by ring
  rw [hrw] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  have hT_pos : 0 < T := zero_lt_one.trans hT
  have hlog_ne : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  rw [integral_orbitSliceArea_phiZero_psiZero hk.ne' T]
  have hfac : 1 + (k * T / 2) ^ 2 = T ^ 2 * ((T⁻¹) ^ 2 + (k / 2) ^ 2) := by
    field_simp [hT_pos.ne']
  rw [hfac, Real.log_mul (pow_ne_zero 2 hT_pos.ne') (by positivity), Real.log_pow]
  push_cast
  field_simp [hlog_ne]

/-- `|H|_g²(t) * t⁴ → 16 / k²` as `t → +∞` in the `C = 0` case (`Section 5.1`). -/
theorem tendsto_fluxNormSq_fZero_mul_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t ↦ fluxNormSq k (fZero k) t * t ^ 4) atTop (𝓝 (16 / k ^ 2)) := by
  have hlim : Tendsto (fun t : ℝ ↦ k ^ 2 / ((t⁻¹) ^ 2 + (k / 2) ^ 2) ^ 2) atTop
      (𝓝 (k ^ 2 / (0 + (k / 2) ^ 2) ^ 2)) :=
    tendsto_const_nhds.div ((tendsto_inv_sq_atTop.add tendsto_const_nhds).pow 2) (by positivity)
  have hrw : k ^ 2 / (0 + (k / 2) ^ 2) ^ 2 = 16 / k ^ 2 := by
    field_simp [hk.ne']
    ring
  rw [hrw] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [fluxNormSq_fZero]
  have hpos : 0 < 1 + (k * t / 2) ^ 2 := pos_quad _
  field_simp [ht.ne', hpos.ne']

/-- `K_{tθ}(t) * t⁴ → 12 / k²` as `t → +∞` in the `C = 0` case (`Section 5.1`). -/
theorem tendsto_secCurvTTheta_phiZero_mul_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t ↦ secCurvTTheta (phiZero k) t * t ^ 4) atTop (𝓝 (12 / k ^ 2)) := by
  have hlim : Tendsto (fun t : ℝ ↦ (3 * k ^ 2 / 4) / ((t⁻¹) ^ 2 + (k / 2) ^ 2) ^ 2) atTop
      (𝓝 ((3 * k ^ 2 / 4) / (0 + (k / 2) ^ 2) ^ 2)) :=
    tendsto_const_nhds.div ((tendsto_inv_sq_atTop.add tendsto_const_nhds).pow 2) (by positivity)
  have hrw : (3 * k ^ 2 / 4) / (0 + (k / 2) ^ 2) ^ 2 = 12 / k ^ 2 := by
    field_simp [hk.ne']
    ring
  rw [hrw] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [secCurvTTheta_phiZero k ht.ne']
  have hpos : 0 < 1 + (k * t / 2) ^ 2 := pos_quad _
  field_simp [ht.ne', hpos.ne']

/-- `K_{tz}(t) * t² → -2` as `t → +∞` in the `C = 0` case (`Section 5.1`). -/
theorem tendsto_secCurvTZ_psiZero_mul_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t ↦ secCurvTZ (psiZero k) t * t ^ 2) atTop (𝓝 (-2)) := by
  have hlim : Tendsto
      (fun t : ℝ ↦ (k ^ 2 / 4) * ((t⁻¹) ^ 2 - 2 * (k / 2) ^ 2) / ((t⁻¹) ^ 2 + (k / 2) ^ 2) ^ 2)
      atTop (𝓝 ((k ^ 2 / 4) * (0 - 2 * (k / 2) ^ 2) / (0 + (k / 2) ^ 2) ^ 2)) :=
    ((tendsto_inv_sq_atTop.sub tendsto_const_nhds).const_mul _).div
      ((tendsto_inv_sq_atTop.add tendsto_const_nhds).pow 2) (by positivity)
  have hrw : (k ^ 2 / 4) * (0 - 2 * (k / 2) ^ 2) / (0 + (k / 2) ^ 2) ^ 2 = -2 := by
    field_simp [hk.ne']
    ring
  rw [hrw] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [secCurvTZ_psiZero]
  have hpos : 0 < 1 + (k * t / 2) ^ 2 := pos_quad _
  field_simp [ht.ne', hpos.ne']

/-- `K_{θz}(t) * t⁴ → 4 / k²` as `t → +∞` in the `C = 0` case (`Section 5.1`). -/
theorem tendsto_secCurvThetaZ_phiZero_mul_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t ↦ secCurvThetaZ (phiZero k) (psiZero k) t * t ^ 4) atTop (𝓝 (4 / k ^ 2)) := by
  have hlim : Tendsto (fun t : ℝ ↦ (k ^ 2 / 4) / ((t⁻¹) ^ 2 + (k / 2) ^ 2) ^ 2) atTop
      (𝓝 ((k ^ 2 / 4) / (0 + (k / 2) ^ 2) ^ 2)) :=
    tendsto_const_nhds.div ((tendsto_inv_sq_atTop.add tendsto_const_nhds).pow 2) (by positivity)
  have hrw : (k ^ 2 / 4) / (0 + (k / 2) ^ 2) ^ 2 = 4 / k ^ 2 := by
    field_simp [hk.ne']
    ring
  rw [hrw] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [secCurvThetaZ_phiZero_psiZero k ht.ne']
  have hpos : 0 < 1 + (k * t / 2) ^ 2 := pos_quad _
  field_simp [ht.ne', hpos.ne']

/-- `s^g(t) * t² → -4` as `t → +∞` in the `C = 0` case (`Section 5.1`, `Corollary 1.2(i)`). -/
theorem tendsto_cylScalarCurvature_phiZero_mul_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t ↦ cylScalarCurvature (phiZero k) (psiZero k) t * t ^ 2) atTop (𝓝 (-4)) := by
  have hlim : Tendsto
      (fun t : ℝ ↦ (k ^ 2 / 2) * (5 * (t⁻¹) ^ 2 - 2 * (k / 2) ^ 2) /
        ((t⁻¹) ^ 2 + (k / 2) ^ 2) ^ 2)
      atTop (𝓝 ((k ^ 2 / 2) * (5 * 0 - 2 * (k / 2) ^ 2) / (0 + (k / 2) ^ 2) ^ 2)) :=
    (((tendsto_inv_sq_atTop.const_mul 5).sub tendsto_const_nhds).const_mul _).div
      ((tendsto_inv_sq_atTop.add tendsto_const_nhds).pow 2) (by positivity)
  have hrw : (k ^ 2 / 2) * (5 * 0 - 2 * (k / 2) ^ 2) / (0 + (k / 2) ^ 2) ^ 2 = -4 := by
    field_simp [hk.ne']
    ring
  rw [hrw] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [cylScalarCurvature_phiZero_psiZero k ht.ne', cylScalarCurvatureZeroExt]
  have hpos : 0 < 1 + (k * t / 2) ^ 2 := pos_quad _
  field_simp [ht.ne', hpos.ne']

/-- Smoothness and origin value `s^g(0) = (5/2) k²` of the `C = 0` scalar curvature extension
(`Section 5.1`, `Remark 5.3`). -/
theorem contDiff_cylScalarCurvatureZeroExt (k : ℝ) :
    ContDiff ℝ ∞ (cylScalarCurvatureZeroExt k) := by
  unfold cylScalarCurvatureZeroExt
  have hq : ContDiff ℝ ∞ (fun t : ℝ ↦ 1 + (k * t / 2) ^ 2) :=
    contDiff_const.add (((contDiff_const.mul contDiff_id).div_const 2).pow 2)
  have hnum : ContDiff ℝ ∞ (fun t : ℝ ↦ (k ^ 2 / 2) * (5 - 2 * (k * t / 2) ^ 2)) :=
    contDiff_const.mul (contDiff_const.sub (contDiff_const.mul
      (((contDiff_const.mul contDiff_id).div_const 2).pow 2)))
  exact hnum.div (hq.pow 2) fun t ↦ pow_ne_zero 2 (pos_quad (k * t / 2)).ne'

@[simp]
theorem cylScalarCurvatureZeroExt_at_zero (k : ℝ) :
    cylScalarCurvatureZeroExt k 0 = scalarCurvatureAtZero k 0 := by
  simp only [cylScalarCurvatureZeroExt, scalarCurvatureAtZero]
  ring

/-- As `t → 0` (`t ≠ 0`), the `C = 0` scalar curvature tends to `s^g(0) = (5/2) k²`. -/
theorem tendsto_cylScalarCurvature_phiZero_nhdsNE_zero (k : ℝ) :
    Tendsto (cylScalarCurvature (phiZero k) (psiZero k)) (𝓝[≠] 0)
      (𝓝 (scalarCurvatureAtZero k 0)) := by
  have hcont : Tendsto (cylScalarCurvatureZeroExt k) (𝓝[≠] 0)
      (𝓝 (cylScalarCurvatureZeroExt k 0)) :=
    (contDiff_cylScalarCurvatureZeroExt k).continuous.continuousWithinAt
  rw [cylScalarCurvatureZeroExt_at_zero] at hcont
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  exact (cylScalarCurvature_phiZero_psiZero k ht).symm

/-- Flat limit `(φ_k(t), ψ_k(t), f_k(t)) → (t, 1, 0)` as `k → 0` in the `C = 0` regime
(`Section 5.1`). -/
theorem tendsto_zero_C_profiles_at_zero_k (t : ℝ) :
    Tendsto (fun k : ℝ ↦ (phiZero k t, psiZero k t, fZero k t)) (𝓝 0) (𝓝 (t, 1, 0)) := by
  have hbase : Tendsto (fun k : ℝ ↦ 1 + (k * t / 2) ^ 2) (𝓝 0) (𝓝 1) := by
    have hcont : Continuous (fun s : ℝ ↦ 1 + (s * t / 2) ^ 2) := by fun_prop
    have h0 := hcont.tendsto 0
    simpa using h0
  have hsqrt : Tendsto (fun k : ℝ ↦ Real.sqrt (1 + (k * t / 2) ^ 2)) (𝓝 0) (𝓝 1) := by
    have h0 := (Real.continuous_sqrt.tendsto 1).comp hbase
    rw [Real.sqrt_one] at h0
    exact h0
  have hphi : Tendsto (fun k : ℝ ↦ phiZero k t) (𝓝 0) (𝓝 t) := by
    have h0 := (tendsto_const_nhds (x := t)).div hsqrt one_ne_zero
    rw [div_one] at h0
    exact h0
  have hpsi : Tendsto (fun k : ℝ ↦ psiZero k t) (𝓝 0) (𝓝 1) := by
    have h0 := (tendsto_const_nhds (x := (1 : ℝ))).div hsqrt one_ne_zero
    rw [div_one] at h0
    exact h0
  have hf : Tendsto (fun k : ℝ ↦ fZero k t) (𝓝 0) (𝓝 0) := by
    have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hbase).neg
    rw [Real.log_one, neg_zero] at hlog
    exact hlog
  exact hphi.prodMk_nhds (hpsi.prodMk_nhds hf)

/-! ### 3. Case `C > 0`: Asymptotic Cylinder and Exponential Decay (`Section 5.2`) -/

/-- Asymptotic radial circle radius `φ_∞ = 2 / √(C + k²)` for `C > 0` (`Section 5.2`). -/
def phiInf (k C : ℝ) : ℝ :=
  2 / Real.sqrt (C + k ^ 2)

theorem phiInf_def (k C : ℝ) : phiInf k C = 2 / Real.sqrt (C + k ^ 2) := rfl

/-- Asymptotic axial scaling factor `ψ_∞ = √C / √(C + k²)` for `C > 0` (`Section 5.2`). -/
def psiInf (k C : ℝ) : ℝ :=
  Real.sqrt C / Real.sqrt (C + k ^ 2)

theorem psiInf_def (k C : ℝ) : psiInf k C = Real.sqrt C / Real.sqrt (C + k ^ 2) := rfl

/-- Asymptotic unit-height orbit area `S_∞ = 4π √C / (C + k²)` for `C > 0` (`Section 5.2`). -/
def orbitSliceAreaInf (k C : ℝ) : ℝ :=
  4 * Real.pi * Real.sqrt C / (C + k ^ 2)

theorem orbitSliceAreaInf_def (k C : ℝ) :
    orbitSliceAreaInf k C = 4 * Real.pi * Real.sqrt C / (C + k ^ 2) := rfl

theorem orbitSliceAreaInf_eq_two_pi_mul {k C : ℝ} (hC : 0 < C) :
    orbitSliceAreaInf k C = 2 * Real.pi * phiInf k C * psiInf k C := by
  simp only [orbitSliceAreaInf, phiInf, psiInf]
  have hpos : 0 < C + k ^ 2 := by positivity
  have hne : Real.sqrt (C + k ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  rw [Real.sq_sqrt hpos.le]
  ring

private lemma one_sub_tanh_bounds (u : ℝ) :
    0 ≤ 1 - Real.tanh u ∧ 1 - Real.tanh u ≤ 2 * Real.exp (-2 * u) := by
  have hle1 : Real.tanh u ≤ 1 := (Real.tanh_lt_one u).le
  refine ⟨by linarith, ?_⟩
  rw [Real.tanh_eq]
  have hpos1 : 0 < Real.exp u + Real.exp (-u) := by positivity
  rw [one_sub_div hpos1.ne']
  have hnum : Real.exp u + Real.exp (-u) - (Real.exp u - Real.exp (-u)) = 2 * Real.exp (-u) := by
    ring
  rw [hnum, div_le_iff₀ hpos1]
  have hexp_mul : Real.exp (-2 * u) * Real.exp u = Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnonneg : 0 ≤ 2 * Real.exp (-2 * u) * Real.exp (-u) := by positivity
  nlinarith

private lemma one_sub_tanh_sq_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 1 - Real.tanh u ^ 2 ∧ 1 - Real.tanh u ^ 2 ≤ 4 * Real.exp (-2 * u) := by
  obtain ⟨_h0, h1⟩ := one_sub_tanh_bounds u
  have hsum_nn : 0 ≤ 1 + Real.tanh u := by
    have := Real.tanh_nonneg hu
    linarith
  have hsum_le : 1 + Real.tanh u ≤ 2 := by
    have := (Real.tanh_lt_one u).le
    linarith
  have hfac : 1 - Real.tanh u ^ 2 = (1 - Real.tanh u) * (1 + Real.tanh u) := by ring
  refine ⟨by rw [hfac]; positivity, ?_⟩
  rw [hfac]
  calc (1 - Real.tanh u) * (1 + Real.tanh u)
      ≤ (2 * Real.exp (-2 * u)) * 2 := mul_le_mul h1 hsum_le hsum_nn (by positivity)
    _ = 4 * Real.exp (-2 * u) := by ring

private lemma tendsto_tanh_scaled_atTop {C : ℝ} (hC : 0 < C) :
    Tendsto (fun t : ℝ ↦ Real.tanh (Real.sqrt C * t / 2)) atTop (𝓝 1) := by
  have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * (Real.sqrt C * t / 2))) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hsqC)).congr fun t ↦ by
      simp only [Function.comp_apply, id_eq]
      congr 1
      ring
  have hexp2 : Tendsto (fun t : ℝ ↦ 2 * Real.exp (-2 * (Real.sqrt C * t / 2))) atTop (𝓝 0) := by
    have h := hexp0.const_mul 2
    rw [mul_zero] at h
    exact h
  have hsqueeze : Tendsto (fun t : ℝ ↦ 1 - Real.tanh (Real.sqrt C * t / 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp2 ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      exact (one_sub_tanh_bounds _).1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      exact (one_sub_tanh_bounds _).2
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hsqueeze
  rw [sub_zero] at hsub
  exact hsub.congr fun t ↦ by ring

/-- `φ(t) → φ_∞ = 2 / √(C + k²)` as `t → +∞` for `C > 0` (`Section 5.2`). -/
theorem tendsto_phiPos_atTop (k : ℝ) {C : ℝ} (hC : 0 < C) :
    Tendsto (phiPos k C) atTop (𝓝 (phiInf k C)) := by
  have ht := tendsto_tanh_scaled_atTop hC
  have hden : Tendsto (fun t ↦ Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2))
      atTop (𝓝 (Real.sqrt (1 + (k ^ 2 / C) * 1 ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp
      (tendsto_const_nhds.add ((ht.pow 2).const_mul (k ^ 2 / C)))
  have hlim : Tendsto (phiPos k C) atTop
      (𝓝 ((2 / Real.sqrt C) * (1 / Real.sqrt (1 + (k ^ 2 / C) * 1 ^ 2)))) :=
    (ht.div hden (by positivity)).const_mul (2 / Real.sqrt C)
  have hrw : (2 / Real.sqrt C) * (1 / Real.sqrt (1 + (k ^ 2 / C) * 1 ^ 2)) = phiInf k C := by
    have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
    have hpos : 0 < C + k ^ 2 := by positivity
    have h1 : 1 + (k ^ 2 / C) * 1 ^ 2 = (C + k ^ 2) / C := by field_simp [hC.ne']
    rw [h1, Real.sqrt_div hpos.le, phiInf]
    field_simp [hsqC.ne', (Real.sqrt_pos.mpr hpos).ne']
  rwa [hrw] at hlim

/-- `ψ(t) → ψ_∞ = √C / √(C + k²)` as `t → +∞` for `C > 0` (`Section 5.2`). -/
theorem tendsto_psiPos_atTop (k : ℝ) {C : ℝ} (hC : 0 < C) :
    Tendsto (psiPos k C) atTop (𝓝 (psiInf k C)) := by
  have ht := tendsto_tanh_scaled_atTop hC
  have hden : Tendsto (fun t ↦ Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2))
      atTop (𝓝 (Real.sqrt (1 + (k ^ 2 / C) * 1 ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp
      (tendsto_const_nhds.add ((ht.pow 2).const_mul (k ^ 2 / C)))
  have hlim : Tendsto (psiPos k C) atTop (𝓝 (1 / Real.sqrt (1 + (k ^ 2 / C) * 1 ^ 2))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div hden (by positivity)
  have hrw : 1 / Real.sqrt (1 + (k ^ 2 / C) * 1 ^ 2) = psiInf k C := by
    have hpos : 0 < C + k ^ 2 := by positivity
    have h1 : 1 + (k ^ 2 / C) * 1 ^ 2 = (C + k ^ 2) / C := by field_simp [hC.ne']
    rw [h1, Real.sqrt_div hpos.le, psiInf, one_div_div]
  rwa [hrw] at hlim

/-- `S(t) → S_∞ = 4π √C / (C + k²)` as `t → +∞` for `C > 0` (`Section 5.2`, `Corollary 1.2(ii)`). -/
theorem tendsto_orbitSliceArea_pos_C_atTop (k : ℝ) {C : ℝ} (hC : 0 < C) :
    Tendsto (orbitSliceArea (phiPos k C) (psiPos k C)) atTop (𝓝 (orbitSliceAreaInf k C)) := by
  rw [orbitSliceAreaInf_eq_two_pi_mul hC]
  exact ((tendsto_phiPos_atTop k hC).const_mul (2 * Real.pi)).mul (tendsto_psiPos_atTop k hC)

/-- Exponential convergence `ψ(t) - ψ_∞ = O(e^{-√C t})` as `t → +∞` (`Section 5.2`). -/
theorem isBigO_psiPos_sub_psiInf (k : ℝ) {C : ℝ} (hC : 0 < C) :
    (fun t ↦ psiPos k C t - psiInf k C) =O[atTop] (fun t ↦ Real.exp (-Real.sqrt C * t)) := by
  rw [isBigO_iff]
  refine ⟨4 * (k ^ 2 / C), ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hpos : 0 < C + k ^ 2 := by positivity
  set w := Real.tanh (Real.sqrt C * t / 2)
  set D := 1 + (k ^ 2 / C) * w ^ 2
  have hD_ge : 1 ≤ D := by dsimp only [D]; linarith [show 0 ≤ (k ^ 2 / C) * w ^ 2 by positivity]
  have hD_pos : 0 < D := by linarith
  set Dinf := 1 + k ^ 2 / C
  have hDinf_ge : 1 ≤ Dinf := by dsimp only [Dinf]; linarith [show 0 ≤ k ^ 2 / C by positivity]
  have hpsiInf_eq : psiInf k C = 1 / Real.sqrt Dinf := by
    have h1 : Dinf = (C + k ^ 2) / C := by dsimp only [Dinf]; field_simp [hC.ne']
    rw [h1, Real.sqrt_div hpos.le, psiInf, one_div_div]
  rw [psiPos_apply, hpsiInf_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hdiff : 1 / Real.sqrt D - 1 / Real.sqrt Dinf =
      (Dinf - D) / (Real.sqrt D * Real.sqrt Dinf * (Real.sqrt D + Real.sqrt Dinf)) := by
    have h1 : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    have h2 : Real.sqrt Dinf ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have h3 : Real.sqrt D + Real.sqrt Dinf ≠ 0 := by positivity
    field_simp [h1, h2, h3]
    have hsq1 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
    have hsq2 : Real.sqrt Dinf ^ 2 = Dinf := Real.sq_sqrt (by linarith)
    nlinarith
  have hD_sub : Dinf - D = (k ^ 2 / C) * (1 - w ^ 2) := by
    dsimp only [Dinf, D]; ring
  obtain ⟨_, hw1⟩ := one_sub_tanh_sq_bounds (show 0 ≤ Real.sqrt C * t / 2 by positivity)
  have hexp_eq : Real.exp (-2 * (Real.sqrt C * t / 2)) = Real.exp (-Real.sqrt C * t) := by
    congr 1; ring
  rw [hexp_eq] at hw1
  rw [hdiff, hD_sub]
  have hden_ge : 2 ≤ Real.sqrt D * Real.sqrt Dinf * (Real.sqrt D + Real.sqrt Dinf) := by
    have h1 : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr hD_ge
    have h2 : 1 ≤ Real.sqrt Dinf := Real.one_le_sqrt.mpr hDinf_ge
    have h12 : 1 ≤ Real.sqrt D * Real.sqrt Dinf := one_le_mul_of_one_le_of_one_le h1 h2
    nlinarith
  have hnum_nn : 0 ≤ (k ^ 2 / C) * (1 - w ^ 2) := by positivity
  rw [abs_of_nonneg (div_nonneg hnum_nn (by linarith))]
  calc (k ^ 2 / C) * (1 - w ^ 2) / (Real.sqrt D * Real.sqrt Dinf * (Real.sqrt D + Real.sqrt Dinf))
      ≤ (k ^ 2 / C) * (1 - w ^ 2) / 1 :=
        div_le_div_of_nonneg_left hnum_nn zero_lt_one (by linarith)
    _ = (k ^ 2 / C) * (1 - w ^ 2) := div_one _
    _ ≤ (k ^ 2 / C) * (4 * Real.exp (-Real.sqrt C * t)) :=
        mul_le_mul_of_nonneg_left hw1 (by positivity)
    _ = 4 * (k ^ 2 / C) * Real.exp (-Real.sqrt C * t) := by ring

/-- Exponential convergence `φ(t) - φ_∞ = O(e^{-√C t})` as `t → +∞` (`Section 5.2`). -/
theorem isBigO_phiPos_sub_phiInf (k : ℝ) {C : ℝ} (hC : 0 < C) :
    (fun t ↦ phiPos k C t - phiInf k C) =O[atTop] (fun t ↦ Real.exp (-Real.sqrt C * t)) := by
  have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hphi_split : ∀ t : ℝ, phiPos k C t - phiInf k C =
      (2 / Real.sqrt C) * (Real.tanh (Real.sqrt C * t / 2) - 1) * psiPos k C t +
        (2 / Real.sqrt C) * (psiPos k C t - psiInf k C) := by
    intro t
    have h1 :
        phiPos k C t = (2 / Real.sqrt C) * Real.tanh (Real.sqrt C * t / 2) * psiPos k C t := by
      simp only [phiPos_apply, psiPos_apply]; ring
    have h2 : phiInf k C = (2 / Real.sqrt C) * psiInf k C := by
      simp only [phiInf, psiInf]; field_simp [hsqC.ne']
    rw [h1, h2]; ring
  have hterm1 : (fun t ↦ (2 / Real.sqrt C) * (Real.tanh (Real.sqrt C * t / 2) - 1) * psiPos k C t)
      =O[atTop] (fun t ↦ Real.exp (-Real.sqrt C * t)) := by
    rw [isBigO_iff]
    refine ⟨(2 / Real.sqrt C) * 2, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    obtain ⟨hw0, hw1⟩ := one_sub_tanh_bounds _
    have hexp_eq : Real.exp (-2 * (Real.sqrt C * t / 2)) = Real.exp (-Real.sqrt C * t) := by
      congr 1; ring
    rw [hexp_eq] at hw1
    have hpsi_pos : 0 < psiPos k C t := by
      simpa [explicitPsi_of_ne_zero hC.ne'] using explicitPsi_pos hC.le k t
    have hpsi_le : psiPos k C t ≤ 1 := by
      rw [psiPos_apply]
      have hge : 1 ≤ Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) :=
        Real.one_le_sqrt.mpr
          (by linarith [show 0 ≤ (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2 by positivity])
      exact div_le_one_of_le₀ hge (Real.sqrt_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 2 / Real.sqrt C), abs_of_pos hpsi_pos,
      abs_sub_comm, abs_of_nonneg hw0]
    calc (2 / Real.sqrt C) * (1 - Real.tanh (Real.sqrt C * t / 2)) * psiPos k C t
        ≤ (2 / Real.sqrt C) * (1 - Real.tanh (Real.sqrt C * t / 2)) * 1 :=
          mul_le_mul_of_nonneg_left hpsi_le (by positivity)
      _ = (2 / Real.sqrt C) * (1 - Real.tanh (Real.sqrt C * t / 2)) := mul_one _
      _ ≤ (2 / Real.sqrt C) * (2 * Real.exp (-Real.sqrt C * t)) :=
          mul_le_mul_of_nonneg_left hw1 (by positivity)
      _ = (2 / Real.sqrt C) * 2 * Real.exp (-Real.sqrt C * t) := by ring
  have hterm2 := (isBigO_psiPos_sub_psiInf k hC).const_mul_left (2 / Real.sqrt C)
  exact (hterm1.add hterm2).congr'
    (Eventually.of_forall fun t ↦ (hphi_split t).symm) EventuallyEq.rfl

/-- Exponential decay `|H|_g²(t) = O(e^{-2√C t})` as `t → +∞` (`Section 5.2`). -/
theorem isBigO_fluxNormSq_fPos {k C : ℝ} (hk : 0 < k) (hC : 0 < C) :
    fluxNormSq k (fPos k C) =O[atTop] (fun t ↦ Real.exp (-2 * Real.sqrt C * t)) := by
  rw [isBigO_iff]
  refine ⟨16 * k ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  set w := Real.tanh (Real.sqrt C * t / 2)
  set D := 1 + (k ^ 2 / C) * w ^ 2
  have hD_ge : 1 ≤ D := by dsimp only [D]; linarith [show 0 ≤ (k ^ 2 / C) * w ^ 2 by positivity]
  obtain ⟨hw0, hw1⟩ := one_sub_tanh_sq_bounds (show 0 ≤ Real.sqrt C * t / 2 by positivity)
  have hexp_eq : Real.exp (-2 * (Real.sqrt C * t / 2)) = Real.exp (-Real.sqrt C * t) := by
    congr 1; ring
  rw [hexp_eq] at hw1
  have harg_eq :
      (1 / 2) * (1 - C / k ^ 2) +
        (1 / 2) * (1 + C / k ^ 2) * ((1 - (k ^ 2 / C) * w ^ 2) / D) =
      (1 - w ^ 2) / D := by
    have hD_ne : D ≠ 0 := by linarith
    dsimp only [D] at hD_ne ⊢
    field_simp [hk.ne', hC.ne', hD_ne]
    ring
  have hflux_eq : fluxNormSq k (fPos k C) t = k ^ 2 * ((1 - w ^ 2) / D) ^ 2 := by
    rw [fluxNormSq, fPos_apply]
    change k ^ 2 * Real.exp (2 * Real.log ((1 / 2) * (1 - C / k ^ 2) +
      (1 / 2) * (1 + C / k ^ 2) * ((1 - (k ^ 2 / C) * w ^ 2) / D))) = _
    rw [harg_eq]
    have hnum_pos : 0 < 1 - w ^ 2 := by
      have := Real.tanh_sq_lt_one (Real.sqrt C * t / 2)
      dsimp only [w]; linarith
    rw [show 2 * Real.log ((1 - w ^ 2) / D) = (2 : ℕ) * Real.log ((1 - w ^ 2) / D) by norm_num,
      Real.exp_nat_mul, Real.exp_log (div_pos hnum_pos (by linarith))]
  rw [hflux_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by positivity)]
  have hfrac_le : (1 - w ^ 2) / D ≤ 1 - w ^ 2 := div_le_self hw0 hD_ge
  have hsq_le : ((1 - w ^ 2) / D) ^ 2 ≤ (4 * Real.exp (-Real.sqrt C * t)) ^ 2 :=
    sq_le_sq' (by linarith [div_nonneg hw0 (show 0 ≤ D by linarith)]) (hfrac_le.trans hw1)
  have hexp2 : Real.exp (-Real.sqrt C * t) ^ 2 = Real.exp (-2 * Real.sqrt C * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc k ^ 2 * ((1 - w ^ 2) / D) ^ 2
      ≤ k ^ 2 * (4 * Real.exp (-Real.sqrt C * t)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (sq_nonneg k)
    _ = 16 * k ^ 2 * Real.exp (-2 * Real.sqrt C * t) := by
        rw [mul_pow, hexp2]; ring

/-! ### 4. Exact Derivatives and Curvature Decay in the `C > 0` Regime -/

private lemma one_div_cosh_sq_eq (x : ℝ) :
    1 / Real.cosh x ^ 2 = 1 - Real.tanh x ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  field_simp [hc]
  linarith [Real.cosh_sq_sub_sinh_sq x]

private lemma hasDerivAt_tanh_scaled (C t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.tanh (Real.sqrt C * s / 2))
      ((Real.sqrt C / 2) * (1 - Real.tanh (Real.sqrt C * t / 2) ^ 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sqrt C * s / 2) (Real.sqrt C / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (Real.sqrt C)).div_const 2
  have h2 := (Real.hasDerivAt_tanh (Real.sqrt C * t / 2)).comp t h1
  rw [one_div_cosh_sq_eq] at h2
  change HasDerivAt (fun s : ℝ ↦ Real.tanh (Real.sqrt C * s / 2))
    ((1 - Real.tanh (Real.sqrt C * t / 2) ^ 2) * (Real.sqrt C / 2)) t at h2
  convert h2 using 1
  ring

private lemma hasDerivAt_denom_pos_C {C : ℝ} (hC : 0 < C) (k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * s / 2) ^ 2)
      ((k ^ 2 / Real.sqrt C) * Real.tanh (Real.sqrt C * t / 2) *
        (1 - Real.tanh (Real.sqrt C * t / 2) ^ 2)) t := by
  have h1 := ((hasDerivAt_tanh_scaled C t).pow 2).const_mul (k ^ 2 / C) |>.const_add 1
  refine h1.congr_deriv ?_
  have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hCsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hC.ne', hsqC.ne']
  rw [hCsq]

private lemma posC_denom_props {C : ℝ} (hC : 0 < C) (k t : ℝ) :
    0 < 1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2 ∧
      Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) ≠ 0 ∧
      Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) ^ 2 =
        1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2 := by
  have hnn : 0 ≤ (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2 := by positivity
  have hpos : 0 < 1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2 := by linarith
  exact ⟨hpos, (Real.sqrt_pos.mpr hpos).ne', Real.sq_sqrt hpos.le⟩

private lemma posC_sqrt_identities {C : ℝ} (hC : 0 < C) (k t : ℝ) :
    0 < Real.sqrt C ∧ Real.sqrt C ^ 2 = C ∧
      Real.sqrt ((C + Real.tanh (Real.sqrt C * t / 2) ^ 2 * k ^ 2) / C) ^ 2 =
        (C + Real.tanh (Real.sqrt C * t / 2) ^ 2 * k ^ 2) / C :=
  ⟨Real.sqrt_pos.mpr hC, Real.sq_sqrt hC.le, Real.sq_sqrt (by positivity)⟩

private lemma hasDerivAt_phiPos_exact {C : ℝ} (hC : 0 < C) (k t : ℝ) :
    HasDerivAt (phiPos k C)
      ((1 - Real.tanh (Real.sqrt C * t / 2) ^ 2) /
        Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) ^ 3) t := by
  obtain ⟨hD_pos, hS_ne, _⟩ := posC_denom_props hC k t
  have h1 := hasDerivAt_tanh_scaled C t
  have h2 := (hasDerivAt_denom_pos_C hC k t).sqrt hD_pos.ne'
  have hdiv := (h1.div h2 hS_ne).const_mul (2 / Real.sqrt C)
  refine hdiv.congr_deriv ?_
  obtain ⟨hsqC, hCsq, hS_sq'⟩ := posC_sqrt_identities hC k t
  field_simp [hC.ne', hsqC.ne', hS_ne]
  rw [hCsq, hS_sq']
  generalize Real.tanh (Real.sqrt C * t / 2) = w
  field_simp [hC.ne']
  ring

private lemma hasDerivAt_deriv_phiPos_exact {C : ℝ} (hC : 0 < C) (k t : ℝ) :
    HasDerivAt (deriv (phiPos k C))
      (-(Real.sqrt C / 2) * Real.tanh (Real.sqrt C * t / 2) *
          (1 - Real.tanh (Real.sqrt C * t / 2) ^ 2) *
          (2 + 3 * (k ^ 2 / C) - (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) /
        Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) ^ 5) t := by
  have heq : deriv (phiPos k C) = fun s ↦
      (1 - Real.tanh (Real.sqrt C * s / 2) ^ 2) /
        Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * s / 2) ^ 2) ^ 3 :=
    funext fun s ↦ (hasDerivAt_phiPos_exact hC k s).deriv
  rw [heq]
  obtain ⟨hD_pos, hS_ne, _⟩ := posC_denom_props hC k t
  have hnum : HasDerivAt (fun s ↦ 1 - Real.tanh (Real.sqrt C * s / 2) ^ 2)
      (-(2 * Real.tanh (Real.sqrt C * t / 2) ^ 1 *
        ((Real.sqrt C / 2) * (1 - Real.tanh (Real.sqrt C * t / 2) ^ 2)))) t :=
    ((hasDerivAt_tanh_scaled C t).pow 2).const_sub 1
  have hden := ((hasDerivAt_denom_pos_C hC k t).sqrt hD_pos.ne').pow 3
  have hdiv := hnum.div hden (pow_ne_zero 3 hS_ne)
  refine hdiv.congr_deriv ?_
  obtain ⟨hsqC, hCsq, hS_sq'⟩ := posC_sqrt_identities hC k t
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hC.ne', hsqC.ne', hS_ne]
  rw [hCsq, hS_sq']
  generalize Real.tanh (Real.sqrt C * t / 2) = w
  field_simp [hC.ne']
  ring

private lemma hasDerivAt_psiPos_exact {C : ℝ} (hC : 0 < C) (k t : ℝ) :
    HasDerivAt (psiPos k C)
      (-((k ^ 2 / C) * (Real.sqrt C / 2) * Real.tanh (Real.sqrt C * t / 2) *
          (1 - Real.tanh (Real.sqrt C * t / 2) ^ 2)) /
        Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) ^ 3) t := by
  have heq : psiPos k C = fun s ↦
      (Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * s / 2) ^ 2))⁻¹ := by
    ext s; simp [psiPos_apply]
  rw [heq]
  obtain ⟨hD_pos, hS_ne, _⟩ := posC_denom_props hC k t
  have hdiv := ((hasDerivAt_denom_pos_C hC k t).sqrt hD_pos.ne').inv hS_ne
  refine hdiv.congr_deriv ?_
  have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hCsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
  field_simp [hC.ne', hsqC.ne', hS_ne]
  rw [hCsq]
  ring

private lemma hasDerivAt_deriv_psiPos_exact {C : ℝ} (hC : 0 < C) (k t : ℝ) :
    HasDerivAt (deriv (psiPos k C))
      ((C / 4) * (k ^ 2 / C) * (1 - Real.tanh (Real.sqrt C * t / 2) ^ 2) *
          (3 * Real.tanh (Real.sqrt C * t / 2) ^ 2 - 1 +
            2 * (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) /
        Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) ^ 5) t := by
  have heq : deriv (psiPos k C) = fun s ↦
      (-((k ^ 2 / C) * (Real.sqrt C / 2) * Real.tanh (Real.sqrt C * s / 2) *
          (1 - Real.tanh (Real.sqrt C * s / 2) ^ 2))) /
        Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * s / 2) ^ 2) ^ 3 :=
    funext fun s ↦ (hasDerivAt_psiPos_exact hC k s).deriv
  rw [heq]
  obtain ⟨hD_pos, hS_ne, _⟩ := posC_denom_props hC k t
  have hw := hasDerivAt_tanh_scaled C t
  have h1mw2 : HasDerivAt (fun s ↦ 1 - Real.tanh (Real.sqrt C * s / 2) ^ 2)
      (-(2 * Real.tanh (Real.sqrt C * t / 2) ^ 1 *
        ((Real.sqrt C / 2) * (1 - Real.tanh (Real.sqrt C * t / 2) ^ 2)))) t :=
    (hw.pow 2).const_sub 1
  have hnum := ((hw.const_mul ((k ^ 2 / C) * (Real.sqrt C / 2))).mul h1mw2).neg
  have hden := ((hasDerivAt_denom_pos_C hC k t).sqrt hD_pos.ne').pow 3
  have hdiv := hnum.div hden (pow_ne_zero 3 hS_ne)
  refine hdiv.congr_deriv ?_
  obtain ⟨hsqC, hCsq, _⟩ := posC_sqrt_identities hC k t
  have hS_sq'' :
      Real.sqrt ((C + k ^ 2 * Real.tanh (Real.sqrt C * t / 2) ^ 2) / C) ^ 2 =
        (C + k ^ 2 * Real.tanh (Real.sqrt C * t / 2) ^ 2) / C :=
    Real.sq_sqrt (by positivity)
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hC.ne', hsqC.ne', hS_ne]
  rw [hCsq, hS_sq'']
  generalize Real.tanh (Real.sqrt C * t / 2) = w
  field_simp [hC.ne']
  ring

/-- Exact sectional curvatures for `C > 0` and `t > 0` (`Section 5.2`). -/
theorem sectionalCurvatures_pos_C_exact {C : ℝ} (hC : 0 < C) (k : ℝ) {t : ℝ} (ht : 0 < t) :
    secCurvTTheta (phiPos k C) t =
      (C / 4) * (1 - Real.tanh (Real.sqrt C * t / 2) ^ 2) *
        (2 + 3 * (k ^ 2 / C) - (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) /
        (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) ^ 2 ∧
    secCurvTZ (psiPos k C) t =
      -(C / 4) * (k ^ 2 / C) * (1 - Real.tanh (Real.sqrt C * t / 2) ^ 2) *
        (3 * Real.tanh (Real.sqrt C * t / 2) ^ 2 - 1 +
          2 * (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) /
        (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) ^ 2 ∧
    secCurvThetaZ (phiPos k C) (psiPos k C) t =
      (k ^ 2 / 4) * (1 - Real.tanh (Real.sqrt C * t / 2) ^ 2) ^ 2 /
        (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) ^ 2 := by
  have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hCsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
  have htanh_ne : Real.tanh (Real.sqrt C * t / 2) ≠ 0 := by
    have : 0 < Real.tanh (Real.sqrt C * t / 2) := by
      rw [← Real.tanh_zero]
      exact Real.tanh_strictMono (by positivity)
    exact this.ne'
  obtain ⟨_, hS_ne, hS_sq⟩ := posC_denom_props hC k t
  set D := 1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2
  refine ⟨?_, ?_, ?_⟩
  · rw [secCurvTTheta, iteratedDeriv_two_eq, (hasDerivAt_deriv_phiPos_exact hC k t).deriv,
      phiPos_apply]
    change _ / ((2 / Real.sqrt C) * (Real.tanh (Real.sqrt C * t / 2) / Real.sqrt D)) = _
    field_simp [hC.ne', hsqC.ne', htanh_ne, hS_ne]
    rw [hCsq]
    have hpow4 : Real.sqrt D ^ 4 = D ^ 2 := by
      rw [show Real.sqrt D ^ 4 = (Real.sqrt D ^ 2) ^ 2 by ring, hS_sq]
    have hD_rew : (C + Real.tanh (Real.sqrt C * t / 2) ^ 2 * k ^ 2) / C = D := by
      dsimp only [D]; field_simp [hC.ne']
    rw [hD_rew, show Real.sqrt D ^ 5 = Real.sqrt D ^ 4 * Real.sqrt D by ring, hpow4]
    ring
  · rw [secCurvTZ, iteratedDeriv_two_eq, (hasDerivAt_deriv_psiPos_exact hC k t).deriv,
      psiPos_apply]
    change _ / (1 / Real.sqrt D) = _
    field_simp [hC.ne', hS_ne]
    have hpow4 : Real.sqrt D ^ 4 = D ^ 2 := by
      rw [show Real.sqrt D ^ 4 = (Real.sqrt D ^ 2) ^ 2 by ring, hS_sq]
    have hD_rew : (C + k ^ 2 * Real.tanh (Real.sqrt C * t / 2) ^ 2) / C = D := by
      dsimp only [D]; field_simp [hC.ne']
    rw [hD_rew, show Real.sqrt D ^ 5 = Real.sqrt D ^ 4 * Real.sqrt D by ring, hpow4]
    ring
  · rw [secCurvThetaZ, (hasDerivAt_phiPos_exact hC k t).deriv,
      (hasDerivAt_psiPos_exact hC k t).deriv, phiPos_apply, psiPos_apply]
    change _ / (((2 / Real.sqrt C) * (Real.tanh (Real.sqrt C * t / 2) / Real.sqrt D)) *
      (1 / Real.sqrt D)) = _
    field_simp [hC.ne', hsqC.ne', htanh_ne, hS_ne]
    rw [hCsq]
    have hpow6 : Real.sqrt D ^ 6 = D ^ 3 := by
      rw [show Real.sqrt D ^ 6 = (Real.sqrt D ^ 2) ^ 3 by ring, hS_sq]
    have hD_rew : (C + Real.tanh (Real.sqrt C * t / 2) ^ 2 * k ^ 2) / C = D := by
      dsimp only [D]; field_simp [hC.ne']
    rw [hD_rew, hpow6, hS_sq]
    ring

private lemma tanh_scaled_decay_bounds {C : ℝ} (hC : 0 < C) (k t : ℝ) (ht : 0 ≤ t) :
    let w := Real.tanh (Real.sqrt C * t / 2)
    let D := 1 + (k ^ 2 / C) * w ^ 2
    1 ≤ D ∧ 0 ≤ 1 - w ^ 2 ∧ 1 - w ^ 2 ≤ 4 * Real.exp (-Real.sqrt C * t) ∧ w ^ 2 ≤ 1 := by
  intro w D
  have hD_ge : 1 ≤ D := by
    have : 0 ≤ (k ^ 2 / C) * w ^ 2 := by positivity
    dsimp only [D]
    linarith
  obtain ⟨hw0, hw1⟩ := one_sub_tanh_sq_bounds (show 0 ≤ Real.sqrt C * t / 2 by positivity)
  have hexp_eq : Real.exp (-2 * (Real.sqrt C * t / 2)) = Real.exp (-Real.sqrt C * t) := by
    congr 1; ring
  rw [hexp_eq] at hw1
  have hw_abs : |w| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [Real.neg_one_lt_tanh (Real.sqrt C * t / 2)],
      (Real.tanh_lt_one (Real.sqrt C * t / 2)).le⟩
  exact ⟨hD_ge, hw0, hw1, by nlinarith [abs_nonneg w, sq_abs w]⟩

/-- Exponential decay `K_{tθ}(t) = O(e^{-√C t})` as `t → +∞` (`Section 5.2`). -/
theorem isBigO_secCurvTTheta_phiPos (k : ℝ) {C : ℝ} (hC : 0 < C) :
    secCurvTTheta (phiPos k C) =O[atTop] (fun t ↦ Real.exp (-Real.sqrt C * t)) := by
  rw [isBigO_iff]
  refine ⟨(C / 4) * (2 + 4 * (k ^ 2 / C)) * 4, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [(sectionalCurvatures_pos_C_exact hC k ht).1]
  obtain ⟨hD_ge, hw0, hw1, hw2_le⟩ := tanh_scaled_decay_bounds hC k t ht.le
  set w := Real.tanh (Real.sqrt C * t / 2)
  set D := 1 + (k ^ 2 / C) * w ^ 2
  have hmid_nn : 0 ≤ 2 + 3 * (k ^ 2 / C) - (k ^ 2 / C) * w ^ 2 := by
    have : (k ^ 2 / C) * w ^ 2 ≤ (k ^ 2 / C) * 1 :=
      mul_le_mul_of_nonneg_left hw2_le (by positivity)
    linarith [show 0 ≤ k ^ 2 / C by positivity]
  have hmid_le : 2 + 3 * (k ^ 2 / C) - (k ^ 2 / C) * w ^ 2 ≤ 2 + 4 * (k ^ 2 / C) := by
    have : 0 ≤ (k ^ 2 / C) * w ^ 2 := by positivity
    linarith [show 0 ≤ k ^ 2 / C by positivity]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by positivity)]
  calc (C / 4) * (1 - w ^ 2) * (2 + 3 * (k ^ 2 / C) - (k ^ 2 / C) * w ^ 2) / D ^ 2
      ≤ (C / 4) * (1 - w ^ 2) * (2 + 3 * (k ^ 2 / C) - (k ^ 2 / C) * w ^ 2) / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one (by nlinarith)
    _ = (C / 4) * (1 - w ^ 2) * (2 + 3 * (k ^ 2 / C) - (k ^ 2 / C) * w ^ 2) := div_one _
    _ ≤ (C / 4) * (4 * Real.exp (-Real.sqrt C * t)) * (2 + 4 * (k ^ 2 / C)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hw1 (by positivity)) hmid_le hmid_nn
          (by positivity)
    _ = (C / 4) * (2 + 4 * (k ^ 2 / C)) * 4 * Real.exp (-Real.sqrt C * t) := by ring

/-- Exponential decay `K_{tz}(t) = O(e^{-√C t})` as `t → +∞` (`Section 5.2`). -/
theorem isBigO_secCurvTZ_psiPos (k : ℝ) {C : ℝ} (hC : 0 < C) :
    secCurvTZ (psiPos k C) =O[atTop] (fun t ↦ Real.exp (-Real.sqrt C * t)) := by
  rw [isBigO_iff]
  refine ⟨(C / 4) * (k ^ 2 / C) * (4 + 2 * (k ^ 2 / C)) * 4, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [(sectionalCurvatures_pos_C_exact hC k ht).2.1]
  obtain ⟨hD_ge, hw0, hw1, hw2_le⟩ := tanh_scaled_decay_bounds hC k t ht.le
  set w := Real.tanh (Real.sqrt C * t / 2)
  set D := 1 + (k ^ 2 / C) * w ^ 2
  have hmid_abs : |3 * w ^ 2 - 1 + 2 * (k ^ 2 / C) * w ^ 2| ≤ 4 + 2 * (k ^ 2 / C) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : 0 ≤ 3 * w ^ 2 := by positivity
      have : 0 ≤ 2 * (k ^ 2 / C) * w ^ 2 := by positivity
      linarith [show 0 ≤ k ^ 2 / C by positivity]
    · have : 3 * w ^ 2 ≤ 3 := by linarith
      have : 2 * (k ^ 2 / C) * w ^ 2 ≤ 2 * (k ^ 2 / C) * 1 :=
        mul_le_mul_of_nonneg_left hw2_le (by positivity)
      linarith
  have hfront_abs : |-(C / 4) * (k ^ 2 / C)| = (C / 4) * (k ^ 2 / C) := by
    rw [show -(C / 4) * (k ^ 2 / C) = -((C / 4) * (k ^ 2 / C)) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_div,
    abs_of_pos (show 0 < D ^ 2 by positivity), abs_mul, abs_mul, hfront_abs,
    abs_of_nonneg hw0]
  calc (C / 4) * (k ^ 2 / C) * (1 - w ^ 2) * |3 * w ^ 2 - 1 + 2 * (k ^ 2 / C) * w ^ 2| / D ^ 2
      ≤ (C / 4) * (k ^ 2 / C) * (1 - w ^ 2) * |3 * w ^ 2 - 1 + 2 * (k ^ 2 / C) * w ^ 2| / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one (by nlinarith)
    _ = (C / 4) * (k ^ 2 / C) * (1 - w ^ 2) * |3 * w ^ 2 - 1 + 2 * (k ^ 2 / C) * w ^ 2| :=
        div_one _
    _ ≤ (C / 4) * (k ^ 2 / C) * (4 * Real.exp (-Real.sqrt C * t)) * (4 + 2 * (k ^ 2 / C)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw1 (by positivity)) hmid_abs (abs_nonneg _)
          (by positivity)
    _ = (C / 4) * (k ^ 2 / C) * (4 + 2 * (k ^ 2 / C)) * 4 * Real.exp (-Real.sqrt C * t) := by
        ring

/-- Exponential decay `K_{θz}(t) = O(e^{-√C t})` as `t → +∞` (`Section 5.2`). -/
theorem isBigO_secCurvThetaZ_phiPos_psiPos (k : ℝ) {C : ℝ} (hC : 0 < C) :
    secCurvThetaZ (phiPos k C) (psiPos k C) =O[atTop] (fun t ↦ Real.exp (-Real.sqrt C * t)) := by
  rw [isBigO_iff]
  refine ⟨(k ^ 2 / 4) * 4, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [(sectionalCurvatures_pos_C_exact hC k ht).2.2]
  obtain ⟨hD_ge, hw0, hw1, _⟩ := tanh_scaled_decay_bounds hC k t ht.le
  set w := Real.tanh (Real.sqrt C * t / 2)
  set D := 1 + (k ^ 2 / C) * w ^ 2
  have hw_le_one : 1 - w ^ 2 ≤ 1 := by linarith [sq_nonneg w]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by positivity)]
  calc (k ^ 2 / 4) * (1 - w ^ 2) ^ 2 / D ^ 2
      ≤ (k ^ 2 / 4) * (1 - w ^ 2) ^ 2 / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one (by nlinarith)
    _ = (k ^ 2 / 4) * (1 - w ^ 2) * (1 - w ^ 2) := by ring
    _ ≤ (k ^ 2 / 4) * (1 - w ^ 2) * 1 := mul_le_mul_of_nonneg_left hw_le_one (by positivity)
    _ = (k ^ 2 / 4) * (1 - w ^ 2) := mul_one _
    _ ≤ (k ^ 2 / 4) * (4 * Real.exp (-Real.sqrt C * t)) :=
        mul_le_mul_of_nonneg_left hw1 (by positivity)
    _ = (k ^ 2 / 4) * 4 * Real.exp (-Real.sqrt C * t) := by ring

/-- Exponential decay `s^g(t) = O(e^{-√C t})` as `t → +∞` (`Section 5.2`, `Corollary 1.2(ii)`). -/
theorem isBigO_cylScalarCurvature_phiPos_psiPos (k : ℝ) {C : ℝ} (hC : 0 < C) :
    cylScalarCurvature (phiPos k C) (psiPos k C) =O[atTop]
      (fun t ↦ Real.exp (-Real.sqrt C * t)) :=
  (((isBigO_secCurvTTheta_phiPos k hC).add (isBigO_secCurvTZ_psiPos k hC)).add
    (isBigO_secCurvThetaZ_phiPos_psiPos k hC)).const_mul_left 2

/-- Scalar curvature limit at the `z`-axis `s^g(t) → C + (5/2) k²` as `t → 0⁺` for every
`k > 0` and `C ≥ 0` (`Remark 5.3`). -/
theorem tendsto_cylScalarCurvature_explicit_nhdsGT_zero {k C : ℝ} (hC : 0 ≤ C) :
    Tendsto (cylScalarCurvature (explicitPhi k C) (explicitPsi k C)) (𝓝[>] 0)
      (𝓝 (scalarCurvatureAtZero k C)) := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · have hφ0 : explicitPhi k 0 = phiZero k := funext (explicitPhi_zero_C k)
    have hψ0 : explicitPsi k 0 = psiZero k := funext (explicitPsi_zero_C k)
    rw [hφ0, hψ0]
    exact (tendsto_cylScalarCurvature_phiZero_nhdsNE_zero k).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  · have harg0 : Tendsto (fun t : ℝ ↦ Real.sqrt C * t / 2) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ Real.sqrt C * t / 2) (𝓝 0) (𝓝 (Real.sqrt C * 0 / 2)) :=
        ((continuous_const.mul continuous_id).div_const 2).continuousAt
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hw0 : Tendsto (fun t : ℝ ↦ Real.tanh (Real.sqrt C * t / 2)) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (Real.continuous_tanh.tendsto 0).comp harg0
      rw [Real.tanh_zero] at h0
      exact h0
    have hD1 : Tendsto (fun t : ℝ ↦ 1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2)
        (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((hw0.pow 2).const_mul (k ^ 2 / C))
    have h1 : Tendsto
        (fun t : ℝ ↦ (C / 4) * (1 - Real.tanh (Real.sqrt C * t / 2) ^ 2) *
          (2 + 3 * (k ^ 2 / C) - (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) /
          (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) ^ 2)
        (𝓝[>] 0)
        (𝓝 ((C / 4) * (1 - 0 ^ 2) * (2 + 3 * (k ^ 2 / C) - (k ^ 2 / C) * 0 ^ 2) / 1 ^ 2)) :=
      (((tendsto_const_nhds.sub (hw0.pow 2)).const_mul (C / 4)).mul
        (tendsto_const_nhds.sub ((hw0.pow 2).const_mul (k ^ 2 / C)))).div (hD1.pow 2)
        (pow_ne_zero 2 one_ne_zero)
    have h2 : Tendsto
        (fun t : ℝ ↦ -(C / 4) * (k ^ 2 / C) * (1 - Real.tanh (Real.sqrt C * t / 2) ^ 2) *
          (3 * Real.tanh (Real.sqrt C * t / 2) ^ 2 - 1 +
            2 * (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) /
          (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) ^ 2)
        (𝓝[>] 0)
        (𝓝 (-(C / 4) * (k ^ 2 / C) * (1 - 0 ^ 2) * (3 * 0 ^ 2 - 1 + 2 * (k ^ 2 / C) * 0 ^ 2) /
          1 ^ 2)) :=
      (((tendsto_const_nhds.sub (hw0.pow 2)).const_mul (-(C / 4) * (k ^ 2 / C))).mul
        (((hw0.pow 2).const_mul 3).sub tendsto_const_nhds |>.add
          ((hw0.pow 2).const_mul (2 * (k ^ 2 / C))))).div (hD1.pow 2)
        (pow_ne_zero 2 one_ne_zero)
    have h3 : Tendsto
        (fun t : ℝ ↦ (k ^ 2 / 4) * (1 - Real.tanh (Real.sqrt C * t / 2) ^ 2) ^ 2 /
          (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) ^ 2)
        (𝓝[>] 0) (𝓝 ((k ^ 2 / 4) * (1 - 0 ^ 2) ^ 2 / 1 ^ 2)) :=
      (((tendsto_const_nhds.sub (hw0.pow 2)).pow 2).const_mul (k ^ 2 / 4)).div (hD1.pow 2)
        (pow_ne_zero 2 one_ne_zero)
    have hsum := ((h1.add h2).add h3).const_mul 2
    have hrw : 2 *
        (((C / 4) * (1 - 0 ^ 2) * (2 + 3 * (k ^ 2 / C) - (k ^ 2 / C) * 0 ^ 2) / 1 ^ 2) +
          (-(C / 4) * (k ^ 2 / C) * (1 - 0 ^ 2) * (3 * 0 ^ 2 - 1 + 2 * (k ^ 2 / C) * 0 ^ 2) /
            1 ^ 2) +
          ((k ^ 2 / 4) * (1 - 0 ^ 2) ^ 2 / 1 ^ 2)) = scalarCurvatureAtZero k C := by
      rw [scalarCurvatureAtZero]
      field_simp [hCpos.ne']
      ring
    rw [hrw] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have heqφ : explicitPhi k C = phiPos k C := funext fun s ↦ explicitPhi_of_ne_zero hCpos.ne' k s
    have heqψ : explicitPsi k C = psiPos k C := funext fun s ↦ explicitPsi_of_ne_zero hCpos.ne' k s
    rw [heqφ, heqψ, cylScalarCurvature]
    obtain ⟨e1, e2, e3⟩ := sectionalCurvatures_pos_C_exact hCpos k ht
    rw [e1, e2, e3]

/-! ### 5. Continuous `C → 0⁺` Transition and Pairwise Non-Isometry (`Remarks 5.1–5.2`) -/

/-- Asymptotic cylinder ratio identity `4 (ψ_∞ / φ_∞)² = C` for `C > 0` (`Remark 5.3`). -/
theorem four_mul_psiInf_div_phiInf_sq {k C : ℝ} (hC : 0 < C) :
    4 * (psiInf k C / phiInf k C) ^ 2 = C := by
  have hpos : 0 < C + k ^ 2 := by positivity
  have hne : Real.sqrt (C + k ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [psiInf, phiInf]
  field_simp [hne]
  rw [Real.sq_sqrt hC.le]
  ring

/-- Limit behavior of the normalized asymptotic cylinder parameters as `C → 0⁺`:
`ψ_∞ = √C / √(C + k²) → 0` and `φ_∞ = 2 / √(C + k²) → 2 / k` (`Section 5.2`). -/
theorem tendsto_asymptotic_radii_nhdsGT_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (psiInf k) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (phiInf k) (𝓝[>] 0) (𝓝 (2 / k)) := by
  have hden : Tendsto (fun C : ℝ ↦ Real.sqrt (C + k ^ 2)) (𝓝[>] 0) (𝓝 k) := by
    have h0 : Tendsto (fun C : ℝ ↦ Real.sqrt (C + k ^ 2)) (𝓝 0) (𝓝 (Real.sqrt (0 + k ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp (continuous_id.add continuous_const).continuousAt
    rw [zero_add, Real.sqrt_sq hk.le] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hsqrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨?_, ?_⟩
  · have hlim := hsqrt0.div hden hk.ne'
    rw [zero_div] at hlim
    exact hlim.congr fun C ↦ rfl
  · exact (tendsto_const_nhds (x := (2 : ℝ))).div hden hk.ne'

/-- Explicit refutation of Remark 5.2 (`main.tex`, lines 1084–1086): for every fixed `k > 0`,
as `C → 0⁺`, `φ_∞(k, C) = 2 / √(C + k²)` remains bounded above by `2 / k` (never diverging to
`+∞`) and `ψ_∞(k, C) = √C / √(C + k²)` converges to `0` rather than `1`. -/
theorem not_tendsto_asymptotic_radii_remark_five_two {k : ℝ} (hk : 0 < k) :
    ¬ Tendsto (phiInf k) (𝓝[>] 0) atTop ∧ ¬ Tendsto (psiInf k) (𝓝[>] 0) (𝓝 1) := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨hpsi, hphi⟩ := tendsto_asymptotic_radii_nhdsGT_zero hk
  exact ⟨not_tendsto_atTop_of_tendsto_nhds hphi,
    fun hpsi1 ↦ zero_ne_one (tendsto_nhds_unique hpsi hpsi1)⟩

/-- In the `C > 0` regime, `s^g(t) * t² → 0` as `t → +∞` (contrasting with `s^g(t) * t² → -4` in
the `C = 0` regime, `Remark 5.3`). -/
theorem tendsto_cylScalarCurvature_pos_C_mul_sq_atTop (k : ℝ) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun t : ℝ ↦ cylScalarCurvature (phiPos k C) (psiPos k C) t * t ^ 2) atTop (𝓝 0) := by
  have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  obtain ⟨M, hM⟩ := isBigO_iff.mp (isBigO_cylScalarCurvature_phiPos_psiPos k hC)
  have hbound : Tendsto (fun t : ℝ ↦ M * (Real.exp (-Real.sqrt C * t) * t ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h2 : Tendsto (fun t : ℝ ↦ (Real.sqrt C * t) ^ 2 * Real.exp (-(Real.sqrt C * t)))
        atTop (𝓝 0) :=
      h1.comp (tendsto_id.const_mul_atTop hsqC)
    have h3 :
        Tendsto (fun t : ℝ ↦ (M / C) * ((Real.sqrt C * t) ^ 2 * Real.exp (-(Real.sqrt C * t))))
          atTop (𝓝 0) := by
      simpa using h2.const_mul (M / C)
    refine h3.congr fun t ↦ ?_
    have hCsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
    rw [mul_pow, hCsq]
    field_simp [hC.ne']
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hM] with t ht
  rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at ht
  calc ‖cylScalarCurvature (phiPos k C) (psiPos k C) t‖ * t ^ 2
      ≤ (M * Real.exp (-Real.sqrt C * t)) * t ^ 2 :=
        mul_le_mul_of_nonneg_right ht (sq_nonneg t)
    _ = M * (Real.exp (-Real.sqrt C * t) * t ^ 2) := by ring

/-- **Pairwise non-isometry parameter uniqueness (`Remark 5.3` / `\label{rem:nonisometric}`)**:
For `k₁, k₂ > 0` and `C₁, C₂ ≥ 0`, the origin scalar curvature `s^g(0) = C + (5/2) k²` together
with the asymptotic regime (`C = 0` vs `C > 0`, and the asymptotic cylinder ratio `ψ_∞ / φ_∞` when
`C > 0`) uniquely determines both `k` and `C`. -/
theorem remark_nonisometric_parameter_uniqueness {k₁ C₁ k₂ C₂ : ℝ}
    (hk₁ : 0 < k₁) (hC₁ : 0 ≤ C₁) (hk₂ : 0 < k₂) (hC₂ : 0 ≤ C₂)
    (hs0 : scalarCurvatureAtZero k₁ C₁ = scalarCurvatureAtZero k₂ C₂)
    (hasymp : (C₁ = 0 ∧ C₂ = 0) ∨
      (0 < C₁ ∧ 0 < C₂ ∧ psiInf k₁ C₁ / phiInf k₁ C₁ = psiInf k₂ C₂ / phiInf k₂ C₂)) :
    k₁ = k₂ ∧ C₁ = C₂ := by
  have hC_eq : C₁ = C₂ := by
    rcases hasymp with ⟨rfl, rfl⟩ | ⟨hC₁_pos, hC₂_pos, hratio⟩
    · rfl
    · rw [← four_mul_psiInf_div_phiInf_sq (k := k₁) hC₁_pos,
        ← four_mul_psiInf_div_phiInf_sq (k := k₂) hC₂_pos, hratio]
  have hk_sq : k₁ ^ 2 = k₂ ^ 2 := by
    simp only [scalarCurvatureAtZero, hC_eq] at hs0
    linarith
  have hk_eq : k₁ = k₂ := by nlinarith
  exact ⟨hk_eq, hC_eq⟩

/-- **Corollary 1.2**: Combined summary of the asymptotic behavior for
`C = 0` (power-law decay `S(t) ~ 8π / (k² t)`, `s^g(t) ~ -4 / t²`) and `C > 0` (exponential
convergence to a finite flat cylinder with `S(t) → 4π √C / (C + k²)` and `O(e^{-√C t})` curvature
decay). -/
theorem corollary_asymptotics {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    (C = 0 →
      Tendsto (fun t ↦ orbitSliceArea (phiZero k) (psiZero k) t * t) atTop
        (𝓝 (8 * Real.pi / k ^ 2)) ∧
      Tendsto (fun t ↦ cylScalarCurvature (phiZero k) (psiZero k) t * t ^ 2) atTop (𝓝 (-4))) ∧
    (0 < C →
      Tendsto (orbitSliceArea (phiPos k C) (psiPos k C)) atTop (𝓝 (orbitSliceAreaInf k C)) ∧
      (secCurvTTheta (phiPos k C) =O[atTop] (fun t ↦ Real.exp (-Real.sqrt C * t))) ∧
      (secCurvTZ (psiPos k C) =O[atTop] (fun t ↦ Real.exp (-Real.sqrt C * t))) ∧
      (secCurvThetaZ (phiPos k C) (psiPos k C) =O[atTop] (fun t ↦ Real.exp (-Real.sqrt C * t))) ∧
      (cylScalarCurvature (phiPos k C) (psiPos k C) =O[atTop]
        (fun t ↦ Real.exp (-Real.sqrt C * t)))) := by
  refine ⟨fun hC0 ↦ ?_, fun hCpos ↦ ?_⟩
  · subst hC0
    exact ⟨tendsto_orbitSliceArea_phiZero_mul_atTop hk,
      tendsto_cylScalarCurvature_phiZero_mul_atTop hk⟩
  · exact ⟨tendsto_orbitSliceArea_pos_C_atTop k hCpos,
      isBigO_secCurvTTheta_phiPos k hCpos,
      isBigO_secCurvTZ_psiPos k hCpos,
      isBigO_secCurvThetaZ_phiPos_psiPos k hCpos,
      isBigO_cylScalarCurvature_phiPos_psiPos k hCpos⟩

end Papers.arxiv_2606_03983
