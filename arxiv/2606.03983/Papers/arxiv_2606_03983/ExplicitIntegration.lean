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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_03983.ExplicitProfiles

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Integration of Normalized Cylindrical Generalized Ricci Solitons

This module formalizes the explicit integration of the reduced ordinary differential equations for
three-dimensional diagonal cylindrical steady gradient generalized Ricci solitons in radial
coordinates (`arXiv:2606.03983`, Section 4.1).

## Main declarations

- `orbitArea`, `warpRatio`, `tauReparam`, `invTauOf`, `yProfile`, `tauMax`, `tOfTauExplicit`:
  orbit area `A = φ ψ`, warp ratio `μ = φ / ψ`, geodesic reparametrization
  `τ(t) = ∫₀ᵗ e^{f(s)} ds`, its inverse `t(τ)`, and the explicit `τ`-domain profiles.
- `orbitArea_invTauOf`, `warpRatio_invTauOf`: explicit expressions `A(τ) = sin(k τ) / k` and
  `μ(τ) = (2 / k) tan(k τ / 2)`.
- `exp_f_invTauOf_eq_yProfile`, `yProfile_pos_of_neg_C`, `finite_radial_diameter_of_neg_C`,
  `no_global_normalized_ode_of_neg_C`, `tendsto_tOfTauExplicit_atTop`: characterization of
  `y(τ) = e^{f(t(τ))}` and radial completeness criterion `C ≥ 0`.
- `tauMax_eq_pi_div_of_zero_C`, `tauMax_mem_Ioo_of_pos_C`, `yProfile_pos_on_Ico_tauMax`,
  `f_invTauOf_eq_log_yProfile`, `integral_inv_yProfile_eq_tOfTauExplicit`,
  `invTauOf_eq_tOfTauExplicit`: explicit `f(τ)` and `t(τ)` formulas for `C ≥ 0`.
- `eq_explicit_of_isNormalizedCylindricalReducedODE`: uniqueness of normalized solutions on
  `[0, ∞)` for `k > 0, C ≥ 0`.

## Source correspondence

- `\label{sec:gradient generalized Ricci}` (Section 4.1, `arXiv:2606.03983`):
  - `\label{lemma:Atau}` -> `orbitArea_invTauOf`
  - `\label{lemma:mutau}` -> `warpRatio_invTauOf`
  - `\label{prop:dilatonconstant}` -> `exp_f_invTauOf_eq_yProfile`, `yProfile_pos_of_neg_C`,
    `finite_radial_diameter_of_neg_C`, `no_global_normalized_ode_of_neg_C`,
    `tendsto_tOfTauExplicit_atTop`
  - `\label{lemma:ftau}` -> `tauMax`, `tauMax_eq_pi_div_of_zero_C`, `tauMax_mem_Ioo_of_pos_C`,
    `yProfile_pos_on_Ico_tauMax`, `f_invTauOf_eq_log_yProfile`
  - `\label{cor:taut}` -> `tOfTauExplicit`, `integral_inv_yProfile_eq_tOfTauExplicit`,
    `invTauOf_eq_tOfTauExplicit`
  - `\label{prop:explicitphipsift}` -> `eq_explicit_of_isNormalizedCylindricalReducedODE`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_03983

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Reparametrization definitions -/

/-- Orbit area density `A(t) = φ(t) ψ(t)` (`\eqref{eq:areafunction}`). -/
def orbitArea (φ ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  φ t * ψ t

theorem orbitArea_def (φ ψ : ℝ → ℝ) (t : ℝ) : orbitArea φ ψ t = φ t * ψ t := rfl

/-- Warping ratio `μ(t) = φ(t) / ψ(t)` (`\eqref{eq:mu}`). -/
noncomputable def warpRatio (φ ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  φ t / ψ t

theorem warpRatio_def (φ ψ : ℝ → ℝ) (t : ℝ) : warpRatio φ ψ t = φ t / ψ t := rfl

/-- Reparametrized radial coordinate `τ(t) = ∫₀ᵗ e^{f(s)} ds` (`\eqref{eq:tau}`). -/
noncomputable def tauReparam (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (f s)

theorem tauReparam_def (f : ℝ → ℝ) (t : ℝ) :
    tauReparam f t = ∫ s in (0 : ℝ)..t, Real.exp (f s) := rfl

/-- Inverse reparametrization `t(τ)` of `τ(t) = ∫₀ᵗ e^{f(s)} ds`. -/
noncomputable def invTauOf (f : ℝ → ℝ) (τ : ℝ) : ℝ :=
  Function.invFun (tauReparam f) τ

theorem invTauOf_def (f : ℝ → ℝ) (τ : ℝ) :
    invTauOf f τ = Function.invFun (tauReparam f) τ := rfl

/-- Explicit `τ`-domain profile `y(τ) = e^{f(t(τ))}` (`\eqref{eq:ysolutionfinal}`). -/
noncomputable def yProfile (k C τ : ℝ) : ℝ :=
  (1 / 2) * (1 - C / k ^ 2) + (1 / 2) * (1 + C / k ^ 2) * Real.cos (k * τ)

theorem yProfile_def (k C τ : ℝ) :
    yProfile k C τ =
      (1 / 2) * (1 - C / k ^ 2) + (1 / 2) * (1 + C / k ^ 2) * Real.cos (k * τ) := rfl

/-- Maximal `τ`-coordinate `τ_max = (1 / k) arccos(-(1 - C/k²) / (1 + C/k²))`
(`\eqref{eq:tmax}`). -/
noncomputable def tauMax (k C : ℝ) : ℝ :=
  (1 / k) * Real.arccos (-((1 - C / k ^ 2) / (1 + C / k ^ 2)))

theorem tauMax_def (k C : ℝ) :
    tauMax k C = (1 / k) * Real.arccos (-((1 - C / k ^ 2) / (1 + C / k ^ 2))) := rfl

/-- Explicit radial distance `t(τ)` as a function of `τ` (`\eqref{eq:tfromtau}`). -/
noncomputable def tOfTauExplicit (k C τ : ℝ) : ℝ :=
  if C = 0 then
    (2 / k) * Real.tan (k * τ / 2)
  else
    (1 / Real.sqrt C) *
      Real.log
        ((1 + (Real.sqrt C / k) * Real.tan (k * τ / 2)) /
          (1 - (Real.sqrt C / k) * Real.tan (k * τ / 2)))

theorem tOfTauExplicit_def (k C τ : ℝ) :
    tOfTauExplicit k C τ =
      if C = 0 then
        (2 / k) * Real.tan (k * τ / 2)
      else
        (1 / Real.sqrt C) *
          Real.log
            ((1 + (Real.sqrt C / k) * Real.tan (k * τ / 2)) /
              (1 - (Real.sqrt C / k) * Real.tan (k * τ / 2))) := rfl

/-! ### Calculus of `tauReparam` and `invTauOf` -/

@[simp]
theorem tauReparam_zero (f : ℝ → ℝ) : tauReparam f 0 = 0 :=
  intervalIntegral.integral_same

theorem hasDerivAt_tauReparam {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (tauReparam f) (Real.exp (f t)) t := by
  have hexp : Continuous (fun s ↦ Real.exp (f s)) := Real.continuous_exp.comp hf
  exact intervalIntegral.integral_hasDerivAt_right (hexp.intervalIntegrable 0 t)
    (hexp.stronglyMeasurableAtFilter volume (𝓝 t)) hexp.continuousAt

theorem strictMono_tauReparam {f : ℝ → ℝ} (hf : Continuous f) :
    StrictMono (tauReparam f) :=
  strictMono_of_deriv_pos fun t ↦ (hasDerivAt_tauReparam hf t).deriv ▸ Real.exp_pos (f t)

private lemma continuous_tauReparam {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (tauReparam f) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_tauReparam hf t).continuousAt

theorem invTauOf_tauReparam {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    invTauOf f (tauReparam f t) = t :=
  Function.leftInverse_invFun (strictMono_tauReparam hf).injective t

@[simp]
theorem invTauOf_zero {f : ℝ → ℝ} (hf : Continuous f) :
    invTauOf f 0 = 0 := by
  conv_lhs => rw [← tauReparam_zero f]
  exact invTauOf_tauReparam hf 0

private lemma exists_t_of_mem_Icc_tauReparam {f : ℝ → ℝ} (hf : Continuous f)
    {T τ : ℝ} (hT : 0 < T) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ tauReparam f T) :
    ∃ t ∈ Icc (0 : ℝ) T, tauReparam f t = τ :=
  intermediate_value_Icc hT.le (continuous_tauReparam hf).continuousOn
    ⟨(tauReparam_zero f).symm ▸ hτ₀, hτ₁⟩

theorem tauReparam_invTauOf {f : ℝ → ℝ} (hf : Continuous f)
    {T τ : ℝ} (hT : 0 < T) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ tauReparam f T) :
    tauReparam f (invTauOf f τ) = τ := by
  obtain ⟨t, _, rfl⟩ := exists_t_of_mem_Icc_tauReparam hf hT hτ₀ hτ₁
  rw [invTauOf_tauReparam hf t]

theorem invTauOf_mem_Ioo {f : ℝ → ℝ} (hf : Continuous f)
    {T τ : ℝ} (hT : 0 < T) (hτ₀ : 0 < τ) (hτ₁ : τ < tauReparam f T) :
    invTauOf f τ ∈ Ioo (0 : ℝ) T := by
  obtain ⟨t, ht, rfl⟩ := exists_t_of_mem_Icc_tauReparam hf hT hτ₀.le hτ₁.le
  rw [invTauOf_tauReparam hf t]
  refine ⟨ht.1.lt_of_ne' fun h ↦ by subst h; simp at hτ₀, ?_⟩
  by_contra hge
  push Not at hge
  linarith [(strictMono_tauReparam hf).monotone hge]

private lemma continuousAt_invTauOf_of_eq {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    ContinuousAt (invTauOf f) (tauReparam f t) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hmono := strictMono_tauReparam hf
  have hlt1 : tauReparam f (t - ε / 2) < tauReparam f t := hmono (by linarith)
  have hlt2 : tauReparam f t < tauReparam f (t + ε / 2) := hmono (by linarith)
  refine ⟨min (tauReparam f t - tauReparam f (t - ε / 2))
      (tauReparam f (t + ε / 2) - tauReparam f t), lt_min (by linarith) (by linarith), ?_⟩
  intro y hy
  rw [Real.dist_eq] at hy
  have hy1 : tauReparam f (t - ε / 2) < y := by
    linarith [(abs_lt.mp (lt_of_lt_of_le hy (min_le_left _ _))).1]
  have hy2 : y < tauReparam f (t + ε / 2) := by
    linarith [(abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _))).2]
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (by linarith : t - ε / 2 ≤ t + ε / 2)
    (continuous_tauReparam hf).continuousOn ⟨hy1.le, hy2.le⟩
  rw [invTauOf_tauReparam hf s, invTauOf_tauReparam hf t, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem hasDerivAt_invTauOf {f : ℝ → ℝ} (hf : Continuous f)
    {T τ : ℝ} (hT : 0 < T) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ tauReparam f T) :
    HasDerivAt (invTauOf f) (Real.exp (-f (invTauOf f τ))) τ := by
  obtain ⟨t, _, rfl⟩ := exists_t_of_mem_Icc_tauReparam hf hT hτ₀ hτ₁
  rw [invTauOf_tauReparam hf t]
  have hmono := strictMono_tauReparam hf
  have hloc : ∀ᶠ y in 𝓝 (tauReparam f t), tauReparam f (invTauOf f y) = y := by
    filter_upwards
      [Ioo_mem_nhds (hmono (by linarith : t - 1 < t)) (hmono (by linarith : t < t + 1))]
      with y hy
    obtain ⟨s, _, rfl⟩ := intermediate_value_Icc (by linarith : t - 1 ≤ t + 1)
      (continuous_tauReparam hf).continuousOn ⟨hy.1.le, hy.2.le⟩
    rw [invTauOf_tauReparam hf s]
  have hinv := HasDerivAt.of_local_left_inverse
    (f := tauReparam f) (g := invTauOf f) (f' := Real.exp (f t)) (a := tauReparam f t)
    (continuousAt_invTauOf_of_eq hf t)
    (by rw [invTauOf_tauReparam hf t]; exact hasDerivAt_tauReparam hf t)
    (Real.exp_pos (f t)).ne' hloc
  rwa [← Real.exp_neg] at hinv

/-! ### Explicit integration of `A(τ)` and `μ(τ)` (Lemmas 4.1 & 4.2) -/

private lemma isConst_of_hasDerivAt_zero_Ico {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Ico a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt g 0 x)
    {x : ℝ} (hx₀ : a ≤ x) (hx₁ : x < b) :
    g x = g a := by
  have hconst_oo : ∀ y z, y ∈ Ioo a b → z ∈ Ioo a b → g y = g z := fun y z hy hz ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz ↦ (hd z hz).deriv)
      hy hz
  rcases eq_or_lt_of_le hx₀ with rfl | hx_pos
  · rfl
  · have htend : Tendsto g (𝓝[>] a) (𝓝 (g a)) :=
      (hcont a ⟨le_rfl, hab⟩).mono_left (nhdsWithin_le_of_mem (Ico_mem_nhdsGT hab))
    have hev : ∀ᶠ y in 𝓝[>] a, g y = g x := by
      filter_upwards [Ioo_mem_nhdsGT hab] with y hy; exact hconst_oo y x hy ⟨hx_pos, hx₁⟩
    exact (tendsto_nhds_unique (htend.congr' hev) tendsto_const_nhds).symm

private lemma differentiable_deriv_of_contDiff_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp)

private lemma k_mul_half_mem_Ioo {k B τ : ℝ} (hk : 0 < k) (hB : B ≤ Real.pi / k)
    (hτ₀ : 0 < τ) (hτ₁ : τ < B) : k * τ / 2 ∈ Ioo 0 (Real.pi / 2) := by
  have h1 : τ * k < Real.pi := (lt_div_iff₀ hk).mp (hτ₁.trans_le hB)
  exact ⟨by positivity, by linarith⟩

private lemma cos_half_ne_zero {k B τ : ℝ} (hk : 0 < k) (hB : B ≤ Real.pi / k)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ < B) : Real.cos (k * τ / 2) ≠ 0 := by
  have h1 : τ * k < Real.pi := (lt_div_iff₀ hk).mp (hτ₁.trans_le hB)
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg hk.le hτ₀],
    by linarith⟩).ne'

private lemma sin_eq_two_mul_half (x : ℝ) :
    Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
  convert Real.sin_two_mul (x / 2) using 2; ring

private lemma cos_eq_two_cos_sq_sub_one (x : ℝ) :
    Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
  convert Real.cos_two_mul (x / 2) using 2; ring

/-- **Lemma 4.1**: In terms of `τ`, the orbit area density
`A(τ) = φ(t(τ)) ψ(t(τ))` is given by `A(τ) = (1 / k) sin(k τ)` for `0 ≤ τ < τ_max ≤ π / k`. -/
theorem orbitArea_invTauOf {k C T : ℝ} {φ ψ f : ℝ → ℝ}
    (hk : 0 < k) (hT : 0 < T) (hode : IsNormalizedCylindricalReducedODEOn k C T φ ψ f) :
    (∀ {τ : ℝ}, 0 ≤ τ → τ < tauReparam f T →
      orbitArea φ ψ (invTauOf f τ) = (1 / k) * Real.sin (k * τ)) ∧
    tauReparam f T ≤ Real.pi / k := by
  have hf_cont : Continuous f := hode.smooth_f.continuous
  have hφ_diff : Differentiable ℝ φ := hode.smooth_phi.differentiable (by simp)
  have hψ_diff : Differentiable ℝ ψ := hode.smooth_psi.differentiable (by simp)
  have hf_diff : Differentiable ℝ f := hode.smooth_f.differentiable (by simp)
  have hφ'_diff : Differentiable ℝ (deriv φ) :=
    differentiable_deriv_of_contDiff_infty hode.smooth_phi
  have hψ'_diff : Differentiable ℝ (deriv ψ) :=
    differentiable_deriv_of_contDiff_infty hode.smooth_psi
  let A_t : ℝ → ℝ := fun t ↦ orbitArea φ ψ t
  let A'_t : ℝ → ℝ := fun t ↦ deriv φ t * ψ t + φ t * deriv ψ t
  have hA_t : ∀ t, HasDerivAt A_t (A'_t t) t := fun t ↦
    (hφ_diff t).hasDerivAt.mul (hψ_diff t).hasDerivAt
  have hA'_t : ∀ {t : ℝ}, 0 < t → t < T →
      HasDerivAt A'_t (deriv f t * A'_t t - k ^ 2 * Real.exp (2 * f t) * A_t t) t := by
    intro t ht₀ ht₁
    have h1 := ((hφ'_diff t).hasDerivAt.mul (hψ_diff t).hasDerivAt).add
      ((hφ_diff t).hasDerivAt.mul (hψ'_diff t).hasDerivAt)
    convert h1 using 1
    rw [hode.eq_phi_second ht₀ ht₁, hode.eq_psi_second ht₀ ht₁]
    simp only [A_t, A'_t, orbitArea]
    field_simp [(hode.phi_pos ht₀ ht₁).ne', (hode.psi_pos ht₀.le ht₁).ne']; ring
  let A_τ : ℝ → ℝ := fun τ ↦ A_t (invTauOf f τ)
  let dA_τ : ℝ → ℝ := fun τ ↦ Real.exp (-f (invTauOf f τ)) * A'_t (invTauOf f τ)
  have hdA1 : ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ tauReparam f T → HasDerivAt A_τ (dA_τ τ) τ := by
    intro τ hτ₀ hτ₁
    refine ((hA_t (invTauOf f τ)).comp τ (hasDerivAt_invTauOf hf_cont hT hτ₀ hτ₁)).congr_deriv ?_
    simp [dA_τ]; ring
  have hdA2 : ∀ {τ : ℝ}, 0 < τ → τ < tauReparam f T → HasDerivAt dA_τ (-k ^ 2 * A_τ τ) τ := by
    intro τ hτ₀ hτ₁
    have ht_mem := invTauOf_mem_Ioo hf_cont hT hτ₀ hτ₁
    have ht := hasDerivAt_invTauOf hf_cont hT hτ₀.le hτ₁.le
    have hexp : HasDerivAt (fun s ↦ Real.exp (-f (invTauOf f s)))
        (Real.exp (-f (invTauOf f τ)) * (-deriv f (invTauOf f τ) *
          Real.exp (-f (invTauOf f τ)))) τ :=
      (((hf_diff (invTauOf f τ)).hasDerivAt.neg).comp τ ht).exp
    have hA' : HasDerivAt (fun s ↦ A'_t (invTauOf f s))
        ((deriv f (invTauOf f τ) * A'_t (invTauOf f τ) -
            k ^ 2 * Real.exp (2 * f (invTauOf f τ)) * A_t (invTauOf f τ)) *
          Real.exp (-f (invTauOf f τ))) τ := (hA'_t ht_mem.1 ht_mem.2).comp τ ht
    refine (hexp.mul hA').congr_deriv ?_
    have hexp2 : Real.exp (-f (invTauOf f τ)) ^ 2 * Real.exp (2 * f (invTauOf f τ)) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
    simp only [A_τ]
    linear_combination -k ^ 2 * A_t (invTauOf f τ) * hexp2
  let E : ℝ → ℝ := fun τ ↦
    k ^ 2 * (A_τ τ - (1 / k) * Real.sin (k * τ)) ^ 2 + (dA_τ τ - Real.cos (k * τ)) ^ 2
  have hE_cont : ContinuousOn E (Ico 0 (tauReparam f T)) := by
    intro τ hτ
    have ht_cont : ContinuousAt (invTauOf f) τ :=
      (hasDerivAt_invTauOf hf_cont hT hτ.1 hτ.2.le).continuousAt
    have hA_cont : ContinuousAt A_τ τ := (hA_t (invTauOf f τ)).continuousAt.comp ht_cont
    have hdA_cont : ContinuousAt dA_τ τ :=
      ((Real.continuous_exp.comp hf_cont.neg).continuousAt.comp ht_cont).mul
        (((hφ'_diff.continuous.mul hψ_diff.continuous).add
          (hφ_diff.continuous.mul hψ'_diff.continuous)).continuousAt.comp ht_cont)
    exact ((continuousAt_const.mul ((hA_cont.sub (continuousAt_const.mul
      (Real.continuous_sin.continuousAt.comp
        (continuousAt_const.mul continuousAt_id)))).pow 2)).add
      ((hdA_cont.sub (Real.continuous_cos.continuousAt.comp
        (continuousAt_const.mul continuousAt_id))).pow 2)).continuousWithinAt
  have hE_deriv : ∀ τ ∈ Ioo 0 (tauReparam f T), HasDerivAt E 0 τ := by
    intro τ hτ
    have hsin : HasDerivAt (fun s ↦ (1 / k) * Real.sin (k * s)) (Real.cos (k * τ)) τ :=
      (((Real.hasDerivAt_sin (k * τ)).comp τ ((hasDerivAt_id τ).const_mul k)).const_mul
        (1 / k)).congr_deriv (by field_simp [hk.ne'])
    have hcos : HasDerivAt (fun s ↦ Real.cos (k * s)) (-k * Real.sin (k * τ)) τ :=
      ((Real.hasDerivAt_cos (k * τ)).comp τ ((hasDerivAt_id τ).const_mul k)).congr_deriv (by ring)
    have hsum := (((hdA1 hτ.1.le hτ.2.le).sub hsin).pow 2).const_mul (k ^ 2) |>.add
      (((hdA2 hτ.1 hτ.2).sub hcos).pow 2)
    convert hsum using 1
    simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hk.ne']; ring
  have hE0 : E 0 = 0 := by
    simp [E, A_τ, dA_τ, A_t, A'_t, orbitArea, invTauOf_zero hf_cont, hode.phi_zero,
      hode.deriv_phi_zero, hode.psi_zero, hode.deriv_psi_zero, hode.f_zero]
  have hA_eq : ∀ {τ : ℝ}, 0 ≤ τ → τ < tauReparam f T →
      orbitArea φ ψ (invTauOf f τ) = (1 / k) * Real.sin (k * τ) := by
    intro τ hτ₀ hτ₁
    have hEτ : E τ = 0 := (isConst_of_hasDerivAt_zero_Ico
      (by rw [← tauReparam_zero f]; exact strictMono_tauReparam hf_cont hT)
      hE_cont hE_deriv hτ₀ hτ₁).trans hE0
    have hdiff0 : A_τ τ - (1 / k) * Real.sin (k * τ) = 0 := by
      have hzero : k ^ 2 * (A_τ τ - (1 / k) * Real.sin (k * τ)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (A_τ τ - (1 / k) * Real.sin (k * τ)),
          sq_nonneg (dA_τ τ - Real.cos (k * τ))]
      rcases mul_eq_zero.mp hzero with hk2 | hsq
      · exact absurd (sq_eq_zero_iff.mp hk2) hk.ne'
      · exact sq_eq_zero_iff.mp hsq
    linarith
  refine ⟨@hA_eq, ?_⟩
  by_contra hgt
  push Not at hgt
  have hτ_mem : Real.pi / k ∈ Ioo 0 (tauReparam f T) := ⟨div_pos Real.pi_pos hk, hgt⟩
  have ht_mem := invTauOf_mem_Ioo hf_cont hT hτ_mem.1 hτ_mem.2
  have hA_pos : 0 < orbitArea φ ψ (invTauOf f (Real.pi / k)) :=
    mul_pos (hode.phi_pos ht_mem.1 ht_mem.2) (hode.psi_pos ht_mem.1.le ht_mem.2)
  have hA_zero := hA_eq hτ_mem.1.le hτ_mem.2
  rw [mul_div_cancel₀ _ hk.ne', Real.sin_pi, mul_zero] at hA_zero
  linarith

/-- **Lemma 4.2**: In terms of `τ`, the warping ratio
`μ(τ) = φ(t(τ)) / ψ(t(τ))` is given by `μ(τ) = (2 / k) tan(k τ / 2)` for
`0 ≤ τ < τ_max ≤ π / k`. -/
theorem warpRatio_invTauOf {k C T : ℝ} {φ ψ f : ℝ → ℝ}
    (hk : 0 < k) (hT : 0 < T) (hode : IsNormalizedCylindricalReducedODEOn k C T φ ψ f) :
    (∀ {τ : ℝ}, 0 ≤ τ → τ < tauReparam f T →
      warpRatio φ ψ (invTauOf f τ) = (2 / k) * Real.tan (k * τ / 2)) ∧
    tauReparam f T ≤ Real.pi / k := by
  obtain ⟨hA_eq, hτ_le⟩ := orbitArea_invTauOf hk hT hode
  have hf_cont : Continuous f := hode.smooth_f.continuous
  have hφ_diff : Differentiable ℝ φ := hode.smooth_phi.differentiable (by simp)
  have hψ_diff : Differentiable ℝ ψ := hode.smooth_psi.differentiable (by simp)
  have hf_diff : Differentiable ℝ f := hode.smooth_f.differentiable (by simp)
  have hφ'_diff : Differentiable ℝ (deriv φ) :=
    differentiable_deriv_of_contDiff_infty hode.smooth_phi
  have hψ'_diff : Differentiable ℝ (deriv ψ) :=
    differentiable_deriv_of_contDiff_infty hode.smooth_psi
  let W_t : ℝ → ℝ := fun t ↦ deriv φ t * ψ t - φ t * deriv ψ t
  have hW_t : ∀ {t : ℝ}, 0 < t → t < T → HasDerivAt W_t (deriv f t * W_t t) t := by
    intro t ht₀ ht₁
    have h1 := ((hφ'_diff t).hasDerivAt.mul (hψ_diff t).hasDerivAt).sub
      ((hφ_diff t).hasDerivAt.mul (hψ'_diff t).hasDerivAt)
    convert h1 using 1
    rw [hode.eq_phi_second ht₀ ht₁, hode.eq_psi_second ht₀ ht₁]
    simp only [W_t]
    field_simp [(hode.phi_pos ht₀ ht₁).ne', (hode.psi_pos ht₀.le ht₁).ne']; ring
  let Q : ℝ → ℝ := fun τ ↦ Real.exp (-f (invTauOf f τ)) * W_t (invTauOf f τ)
  have hQ_cont : ContinuousOn Q (Ico 0 (tauReparam f T)) := by
    intro τ hτ
    have ht_cont : ContinuousAt (invTauOf f) τ :=
      (hasDerivAt_invTauOf hf_cont hT hτ.1 hτ.2.le).continuousAt
    exact (((Real.continuous_exp.comp hf_cont.neg).continuousAt.comp ht_cont).mul
      (((hφ'_diff.continuous.mul hψ_diff.continuous).sub
        (hφ_diff.continuous.mul
          hψ'_diff.continuous)).continuousAt.comp ht_cont)).continuousWithinAt
  have hQ_deriv : ∀ τ ∈ Ioo 0 (tauReparam f T), HasDerivAt Q 0 τ := by
    intro τ hτ
    have ht_mem := invTauOf_mem_Ioo hf_cont hT hτ.1 hτ.2
    have ht := hasDerivAt_invTauOf hf_cont hT hτ.1.le hτ.2.le
    have hexp : HasDerivAt (fun s ↦ Real.exp (-f (invTauOf f s)))
        (Real.exp (-f (invTauOf f τ)) * (-deriv f (invTauOf f τ) *
          Real.exp (-f (invTauOf f τ)))) τ :=
      (((hf_diff (invTauOf f τ)).hasDerivAt.neg).comp τ ht).exp
    have hW : HasDerivAt (fun s ↦ W_t (invTauOf f s))
        ((deriv f (invTauOf f τ) * W_t (invTauOf f τ)) * Real.exp (-f (invTauOf f τ))) τ :=
      (hW_t ht_mem.1 ht_mem.2).comp τ ht
    exact (hexp.mul hW).congr_deriv (by ring)
  have hQ0 : Q 0 = 1 := by
    simp [Q, W_t, invTauOf_zero hf_cont, hode.phi_zero, hode.deriv_phi_zero,
      hode.psi_zero, hode.deriv_psi_zero, hode.f_zero]
  have hQ_eq : ∀ {τ : ℝ}, 0 ≤ τ → τ < tauReparam f T → Q τ = 1 := fun hτ₀ hτ₁ ↦
    (isConst_of_hasDerivAt_zero_Ico
      (by rw [← tauReparam_zero f]; exact strictMono_tauReparam hf_cont hT)
      hQ_cont hQ_deriv hτ₀ hτ₁).trans hQ0
  let μ_τ : ℝ → ℝ := fun τ ↦ warpRatio φ ψ (invTauOf f τ)
  have hμ_deriv : ∀ {τ : ℝ}, 0 < τ → τ < tauReparam f T →
      HasDerivAt μ_τ (μ_τ τ / ((1 / k) * Real.sin (k * τ))) τ := by
    intro τ hτ₀ hτ₁
    have ht_mem := invTauOf_mem_Ioo hf_cont hT hτ₀ hτ₁
    have ht := hasDerivAt_invTauOf hf_cont hT hτ₀.le hτ₁.le
    have hψ_pos := hode.psi_pos ht_mem.1.le ht_mem.2
    have hφ_pos := hode.phi_pos ht_mem.1 ht_mem.2
    have hμ_t : HasDerivAt (warpRatio φ ψ)
        (W_t (invTauOf f τ) / ψ (invTauOf f τ) ^ 2) (invTauOf f τ) := by
      unfold warpRatio
      exact ((hφ_diff (invTauOf f τ)).hasDerivAt).div ((hψ_diff (invTauOf f τ)).hasDerivAt)
        hψ_pos.ne'
    refine (hμ_t.comp τ ht).congr_deriv ?_
    have hQτ := hQ_eq hτ₀.le hτ₁
    have hAτ := hA_eq hτ₀.le hτ₁
    have hW_eq : W_t (invTauOf f τ) * Real.exp (-f (invTauOf f τ)) = 1 := by
      simpa [Q, mul_comm] using hQτ
    rw [← hAτ]; simp only [μ_τ, warpRatio, orbitArea]
    field_simp [hφ_pos.ne', hψ_pos.ne']; linarith [hW_eq]
  let R : ℝ → ℝ := fun τ ↦ μ_τ τ / Real.tan (k * τ / 2)
  have htan_pos : ∀ {τ : ℝ}, 0 < τ → τ < tauReparam f T → 0 < Real.tan (k * τ / 2) := by
    intro τ hτ₀ hτ₁
    have hkτ := k_mul_half_mem_Ioo hk hτ_le hτ₀ hτ₁
    exact Real.tan_pos_of_pos_of_lt_pi_div_two hkτ.1 hkτ.2
  have hR_deriv : ∀ τ ∈ Ioo 0 (tauReparam f T), HasDerivAt R 0 τ := by
    intro τ hτ
    have hcos_ne' := cos_half_ne_zero hk hτ_le hτ.1.le hτ.2
    have htan : HasDerivAt (fun s ↦ Real.tan (k * s / 2))
        ((k / 2) / Real.cos (k * τ / 2) ^ 2) τ := by
      have h0 := (Real.hasDerivAt_tan hcos_ne').comp τ
        (((hasDerivAt_id τ).const_mul k).div_const 2)
      refine h0.congr_deriv ?_; ring
    convert (hμ_deriv hτ.1 hτ.2).div htan (htan_pos hτ.1 hτ.2).ne' using 1
    have hsin2 := sin_eq_two_mul_half (k * τ)
    have hsin_ne : Real.sin (k * τ) ≠ 0 := by
      have ht_mem := invTauOf_mem_Ioo hf_cont hT hτ.1 hτ.2
      have hA_pos : 0 < orbitArea φ ψ (invTauOf f τ) :=
        mul_pos (hode.phi_pos ht_mem.1 ht_mem.2) (hode.psi_pos ht_mem.1.le ht_mem.2)
      have hAτ := hA_eq hτ.1.le hτ.2
      intro hs0; rw [hs0, mul_zero] at hAτ; linarith
    have hsin_half_ne : Real.sin (k * τ / 2) ≠ 0 := fun h0 ↦
      hsin_ne (by rw [hsin2, h0, mul_zero, zero_mul])
    rw [Real.tan_eq_sin_div_cos, hsin2]
    field_simp [hk.ne', hcos_ne', hsin_ne, hsin_half_ne]; ring
  have hμ_diff0 : HasDerivAt μ_τ 1 0 := by
    have ht0 := hasDerivAt_invTauOf hf_cont hT le_rfl
      (by rw [← tauReparam_zero f]; exact (strictMono_tauReparam hf_cont).monotone hT.le)
    rw [invTauOf_zero hf_cont, hode.f_zero, neg_zero, Real.exp_zero] at ht0
    have hμ0 : HasDerivAt (warpRatio φ ψ) 1 0 := by
      unfold warpRatio
      refine (((hφ_diff 0).hasDerivAt).div ((hψ_diff 0).hasDerivAt)
        (by rw [hode.psi_zero]; exact one_ne_zero)).congr_deriv ?_
      simp [hode.phi_zero, hode.deriv_phi_zero, hode.psi_zero, hode.deriv_psi_zero]
    rw [← invTauOf_zero hf_cont] at hμ0
    have hcomp0 : HasDerivAt μ_τ (1 * 1) 0 := hμ0.comp 0 ht0
    rwa [mul_one] at hcomp0
  have htan_diff0 : HasDerivAt (fun s ↦ Real.tan (k * s / 2)) (k / 2) 0 := by
    have h0 := (Real.hasDerivAt_tan (by simp)).comp 0
      (((hasDerivAt_id (0 : ℝ)).const_mul k).div_const 2)
    refine h0.congr_deriv ?_; simp
  have hR_lim : Tendsto R (𝓝[>] 0) (𝓝 (2 / k)) := by
    have h1' : Tendsto (fun τ : ℝ ↦ τ⁻¹ * μ_τ τ) (𝓝[>] 0) (𝓝 1) := by
      refine ((hasDerivAt_iff_tendsto_slope_zero.mp hμ_diff0).mono_left
        (nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ (_ : 0 < τ)
      simp [μ_τ, warpRatio, invTauOf_zero hf_cont, hode.phi_zero, smul_eq_mul]
    have h2' : Tendsto (fun τ : ℝ ↦ τ⁻¹ * Real.tan (k * τ / 2)) (𝓝[>] 0) (𝓝 (k / 2)) := by
      refine ((hasDerivAt_iff_tendsto_slope_zero.mp htan_diff0).mono_left
        (nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ (_ : 0 < τ); simp [smul_eq_mul]
    have hquot := h1'.div h2' (by positivity : k / 2 ≠ 0)
    rw [show (1 : ℝ) / (k / 2) = 2 / k by field_simp [hk.ne']] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    simp only [R, Pi.div_apply]; field_simp [hτ.ne']
  refine ⟨?_, hτ_le⟩
  intro τ hτ₀ hτ₁
  rcases eq_or_lt_of_le hτ₀ with rfl | hτ_pos
  · simp [warpRatio, invTauOf_zero hf_cont, hode.phi_zero]
  · have hτ_max_pos : 0 < tauReparam f T := by
      rw [← tauReparam_zero f]; exact strictMono_tauReparam hf_cont hT
    have hev : ∀ᶠ s in 𝓝[>] 0, R s = R τ := by
      filter_upwards [Ioo_mem_nhdsGT hτ_max_pos] with s hs
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun z hz ↦ (hR_deriv z hz).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hR_deriv z hz).deriv) hs ⟨hτ_pos, hτ₁⟩
    have hRτ : R τ = 2 / k := (tendsto_nhds_unique (hR_lim.congr' hev) tendsto_const_nhds).symm
    have htan_ne := (htan_pos hτ_pos hτ₁).ne'
    calc warpRatio φ ψ (invTauOf f τ) = R τ * Real.tan (k * τ / 2) := by
          simp only [R, μ_τ]; field_simp [htan_ne]
      _ = (2 / k) * Real.tan (k * τ / 2) := by rw [hRτ]

/-! ### Dilaton constant `C`, completeness bound (`C ≥ 0`), and `f(τ)`, `t(τ)` (Prop. 4.3–4.6) -/

private lemma phi_psi_invTauOf {k C T : ℝ} {φ ψ f : ℝ → ℝ}
    (hk : 0 < k) (hT : 0 < T) (hode : IsNormalizedCylindricalReducedODEOn k C T φ ψ f)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < tauReparam f T) :
    φ (invTauOf f τ) = (2 / k) * Real.sin (k * τ / 2) ∧
    ψ (invTauOf f τ) = Real.cos (k * τ / 2) := by
  obtain ⟨hA_eq, hτ_le⟩ := orbitArea_invTauOf hk hT hode
  obtain ⟨hμ_eq, _⟩ := warpRatio_invTauOf hk hT hode
  have hf_cont : Continuous f := hode.smooth_f.continuous
  rcases eq_or_lt_of_le hτ₀ with rfl | hτ_pos
  · simp [invTauOf_zero hf_cont, hode.phi_zero, hode.psi_zero]
  · have ht_mem := invTauOf_mem_Ioo hf_cont hT hτ_pos hτ₁
    have hφ_pos := hode.phi_pos ht_mem.1 ht_mem.2
    have hψ_pos := hode.psi_pos ht_mem.1.le ht_mem.2
    have hkτ : k * τ / 2 ∈ Ioo 0 (Real.pi / 2) := by
      refine ⟨by positivity, ?_⟩
      have : τ < Real.pi / k := lt_of_lt_of_le hτ₁ hτ_le
      have h1 : τ * k < Real.pi := (lt_div_iff₀ hk).mp (by linarith)
      linarith
    have hcos_pos : 0 < Real.cos (k * τ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hkτ.1], hkτ.2⟩
    have hsin_pos : 0 < Real.sin (k * τ / 2) :=
      Real.sin_pos_of_mem_Ioo ⟨hkτ.1, by linarith [Real.pi_pos, hkτ.2]⟩
    have hsin2 : Real.sin (k * τ) = 2 * Real.sin (k * τ / 2) * Real.cos (k * τ / 2) := by
      have := Real.sin_two_mul (k * τ / 2)
      convert this using 2
      ring
    have hφ_sq : φ (invTauOf f τ) ^ 2 = ((2 / k) * Real.sin (k * τ / 2)) ^ 2 := by
      have hA := hA_eq hτ_pos.le hτ₁
      have hμ := hμ_eq hτ_pos.le hτ₁
      simp only [orbitArea, warpRatio] at hA hμ
      have hprod : (φ (invTauOf f τ) * ψ (invTauOf f τ)) *
          (φ (invTauOf f τ) / ψ (invTauOf f τ)) = φ (invTauOf f τ) ^ 2 := by
        field_simp [hψ_pos.ne']
      rw [← hprod, hA, hμ, hsin2, Real.tan_eq_sin_div_cos]
      field_simp [hk.ne', hcos_pos.ne']
    have hφ : φ (invTauOf f τ) = (2 / k) * Real.sin (k * τ / 2) := by
      have h1 := congrArg Real.sqrt hφ_sq
      rwa [Real.sqrt_sq hφ_pos.le, Real.sqrt_sq (by positivity)] at h1
    have hψ : ψ (invTauOf f τ) = Real.cos (k * τ / 2) := by
      have hA := hA_eq hτ_pos.le hτ₁
      simp only [orbitArea] at hA
      rw [hφ, hsin2] at hA
      field_simp [hk.ne', hsin_pos.ne'] at hA ⊢
      linarith
    exact ⟨hφ, hψ⟩

/-- **Proposition 4.3, Part I**: For any normalized solution on
`[0, T)`, `y(τ) := e^{f(t(τ))}` equals `yProfile k C τ` on `[0, τ(T))`. -/
theorem exp_f_invTauOf_eq_yProfile {k C T : ℝ} {φ ψ f : ℝ → ℝ}
    (hk : 0 < k) (hT : 0 < T) (hode : IsNormalizedCylindricalReducedODEOn k C T φ ψ f)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < tauReparam f T) :
    Real.exp (f (invTauOf f τ)) = yProfile k C τ := by
  obtain ⟨_, hτ_le⟩ := orbitArea_invTauOf hk hT hode
  have hf_cont : Continuous f := hode.smooth_f.continuous
  have hφ_diff : Differentiable ℝ φ := hode.smooth_phi.differentiable (by simp)
  have hψ_diff : Differentiable ℝ ψ := hode.smooth_psi.differentiable (by simp)
  have hf_diff : Differentiable ℝ f := hode.smooth_f.differentiable (by simp)
  have hf'_diff : Differentiable ℝ (deriv f) :=
    differentiable_deriv_of_contDiff_infty hode.smooth_f
  have hτ_max_pos : 0 < tauReparam f T := by
    rw [← tauReparam_zero f]; exact strictMono_tauReparam hf_cont hT
  have hsin_pos : ∀ {s : ℝ}, 0 < s → s < tauReparam f T → 0 < Real.sin (k * s) := by
    intro s hs₀ hs₁
    have hks : k * s ∈ Ioo 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      have : s < Real.pi / k := lt_of_lt_of_le hs₁ hτ_le
      have h1 : s * k < Real.pi := (lt_div_iff₀ hk).mp (by linarith)
      linarith
    exact Real.sin_pos_of_mem_Ioo hks
  have hderiv_φ_ψ : ∀ {s : ℝ}, 0 < s → s < tauReparam f T →
      deriv φ (invTauOf f s) = Real.exp (f (invTauOf f s)) * Real.cos (k * s / 2) ∧
      deriv ψ (invTauOf f s) = -(k / 2) * Real.exp (f (invTauOf f s)) * Real.sin (k * s / 2) := by
    intro s hs₀ hs₁
    have ht := hasDerivAt_invTauOf hf_cont hT hs₀.le hs₁.le
    have hφ_eq : Set.EqOn (fun r ↦ φ (invTauOf f r))
        (fun r ↦ (2 / k) * Real.sin (k * r / 2)) (Ioo 0 (tauReparam f T)) :=
      fun r hr ↦ (phi_psi_invTauOf hk hT hode hr.1.le hr.2).1
    have hψ_eq : Set.EqOn (fun r ↦ ψ (invTauOf f r))
        (fun r ↦ Real.cos (k * r / 2)) (Ioo 0 (tauReparam f T)) :=
      fun r hr ↦ (phi_psi_invTauOf hk hT hode hr.1.le hr.2).2
    have hdφ1 : HasDerivAt (fun r ↦ φ (invTauOf f r))
        (deriv φ (invTauOf f s) * Real.exp (-f (invTauOf f s))) s :=
      ((hφ_diff (invTauOf f s)).hasDerivAt).comp s ht
    have hdφ2 : HasDerivAt (fun r ↦ (2 / k) * Real.sin (k * r / 2))
        (Real.cos (k * s / 2)) s := by
      have h0 := ((Real.hasDerivAt_sin (k * s / 2)).comp s
        (((hasDerivAt_id s).const_mul k).div_const 2)).const_mul (2 / k)
      refine h0.congr_deriv ?_
      field_simp [hk.ne']
    have hdφ := hdφ2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs₀ hs₁) fun r hr ↦ hφ_eq hr)
    have hdψ1 : HasDerivAt (fun r ↦ ψ (invTauOf f r))
        (deriv ψ (invTauOf f s) * Real.exp (-f (invTauOf f s))) s :=
      ((hψ_diff (invTauOf f s)).hasDerivAt).comp s ht
    have hdψ2 : HasDerivAt (fun r ↦ Real.cos (k * r / 2))
        (-(k / 2) * Real.sin (k * s / 2)) s := by
      have h0 := (Real.hasDerivAt_cos (k * s / 2)).comp s
        (((hasDerivAt_id s).const_mul k).div_const 2)
      refine h0.congr_deriv ?_
      ring
    have hdψ := hdψ2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs₀ hs₁) fun r hr ↦ hψ_eq hr)
    have h1 := hdφ1.unique hdφ
    have h2 := hdψ1.unique hdψ
    have hexp_ne : Real.exp (-f (invTauOf f s)) ≠ 0 := (Real.exp_pos _).ne'
    have hexp_inv : (Real.exp (-f (invTauOf f s)))⁻¹ = Real.exp (f (invTauOf f s)) := by
      rw [← Real.exp_neg, neg_neg]
    refine ⟨?_, ?_⟩
    · calc
        deriv φ (invTauOf f s) =
            (deriv φ (invTauOf f s) * Real.exp (-f (invTauOf f s))) *
              (Real.exp (-f (invTauOf f s)))⁻¹ := by field_simp [hexp_ne]
        _ = Real.cos (k * s / 2) * Real.exp (f (invTauOf f s)) := by rw [h1, hexp_inv]
        _ = Real.exp (f (invTauOf f s)) * Real.cos (k * s / 2) := by ring
    · calc
        deriv ψ (invTauOf f s) =
            (deriv ψ (invTauOf f s) * Real.exp (-f (invTauOf f s))) *
              (Real.exp (-f (invTauOf f s)))⁻¹ := by field_simp [hexp_ne]
        _ = (-(k / 2) * Real.sin (k * s / 2)) * Real.exp (f (invTauOf f s)) := by
          rw [h2, hexp_inv]
        _ = -(k / 2) * Real.exp (f (invTauOf f s)) * Real.sin (k * s / 2) := by ring
  let y : ℝ → ℝ := fun s ↦ Real.exp (f (invTauOf f s))
  let dy : ℝ → ℝ := fun s ↦ deriv f (invTauOf f s)
  have hy_deriv : ∀ {s : ℝ}, 0 ≤ s → s ≤ tauReparam f T → HasDerivAt y (dy s) s := by
    intro s hs₀ hs₁
    have ht := hasDerivAt_invTauOf hf_cont hT hs₀ hs₁
    have h := (((hf_diff (invTauOf f s)).hasDerivAt).comp s ht).exp
    refine h.congr_deriv ?_
    simp only [Function.comp_apply, dy]
    have hexp1 : Real.exp (f (invTauOf f s)) * Real.exp (-f (invTauOf f s)) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      Real.exp (f (invTauOf f s)) * (deriv f (invTauOf f s) * Real.exp (-f (invTauOf f s))) =
          deriv f (invTauOf f s) *
            (Real.exp (f (invTauOf f s)) * Real.exp (-f (invTauOf f s))) := by ring
      _ = deriv f (invTauOf f s) := by rw [hexp1, mul_one]
  have hlog_deriv_A : ∀ {s : ℝ}, 0 < s → s < tauReparam f T →
      deriv φ (invTauOf f s) / φ (invTauOf f s) + deriv ψ (invTauOf f s) / ψ (invTauOf f s) =
        y s * k * (Real.cos (k * s) / Real.sin (k * s)) := by
    intro s hs₀ hs₁
    obtain ⟨hφ_s, hψ_s⟩ := phi_psi_invTauOf hk hT hode hs₀.le hs₁
    obtain ⟨hdφ_s, hdψ_s⟩ := hderiv_φ_ψ hs₀ hs₁
    have ht_mem := invTauOf_mem_Ioo hf_cont hT hs₀ hs₁
    have hφ_ne : φ (invTauOf f s) ≠ 0 := (hode.phi_pos ht_mem.1 ht_mem.2).ne'
    have hψ_ne : ψ (invTauOf f s) ≠ 0 := (hode.psi_pos ht_mem.1.le ht_mem.2).ne'
    have hsin_half_ne : Real.sin (k * s / 2) ≠ 0 := by
      intro h0; rw [hφ_s, h0, mul_zero] at hφ_ne; exact hφ_ne rfl
    have hcos_half_ne : Real.cos (k * s / 2) ≠ 0 := by
      intro h0; rw [hψ_s, h0] at hψ_ne; exact hψ_ne rfl
    have hsin2 : Real.sin (k * s) = 2 * Real.sin (k * s / 2) * Real.cos (k * s / 2) := by
      have := Real.sin_two_mul (k * s / 2); convert this using 2; ring
    have hcos2 : Real.cos (k * s) = Real.cos (k * s / 2) ^ 2 - Real.sin (k * s / 2) ^ 2 := by
      have := Real.cos_two_mul' (k * s / 2); convert this using 2; ring
    rw [hdφ_s, hdψ_s, hφ_s, hψ_s, hsin2, hcos2]
    simp only [y]
    field_simp [hk.ne', hsin_half_ne, hcos_half_ne]
    ring
  have hf''_tau : ∀ {s : ℝ}, 0 < s → s < tauReparam f T →
      deriv (deriv f) (invTauOf f s) =
        y s * k * (Real.cos (k * s) / Real.sin (k * s)) * dy s := by
    intro s hs₀ hs₁
    have ht_mem := invTauOf_mem_Ioo hf_cont hT hs₀ hs₁
    obtain ⟨hφ_s, hψ_s⟩ := phi_psi_invTauOf hk hT hode hs₀.le hs₁
    obtain ⟨hdφ_s, hdψ_s⟩ := hderiv_φ_ψ hs₀ hs₁
    have hφ_ne : φ (invTauOf f s) ≠ 0 := (hode.phi_pos ht_mem.1 ht_mem.2).ne'
    have hψ_ne : ψ (invTauOf f s) ≠ 0 := (hode.psi_pos ht_mem.1.le ht_mem.2).ne'
    have hsin_half_ne : Real.sin (k * s / 2) ≠ 0 := by
      intro h0; rw [hφ_s, h0, mul_zero] at hφ_ne; exact hφ_ne rfl
    have hcos_half_ne : Real.cos (k * s / 2) ≠ 0 := by
      intro h0; rw [hψ_s, h0] at hψ_ne; exact hψ_ne rfl
    rw [hode.eq_f_second ht_mem.1 ht_mem.2, hlog_deriv_A hs₀ hs₁]
    have hcancel : 2 * (deriv φ (invTauOf f s) * deriv ψ (invTauOf f s) /
        (φ (invTauOf f s) * ψ (invTauOf f s))) +
        (1 / 2) * k ^ 2 * Real.exp (2 * f (invTauOf f s)) = 0 := by
      rw [hdφ_s, hdψ_s, hφ_s, hψ_s]
      have hexp2 : Real.exp (2 * f (invTauOf f s)) = Real.exp (f (invTauOf f s)) ^ 2 := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [hexp2]
      field_simp [hk.ne', hsin_half_ne, hcos_half_ne]
      ring
    simp only [dy]
    linarith [hcancel]
  have hdy_deriv : ∀ {s : ℝ}, 0 < s → s < tauReparam f T →
      HasDerivAt dy (k * (Real.cos (k * s) / Real.sin (k * s)) * dy s) s := by
    intro s hs₀ hs₁
    have ht := hasDerivAt_invTauOf hf_cont hT hs₀.le hs₁.le
    have h := ((hf'_diff (invTauOf f s)).hasDerivAt).comp s ht
    refine h.congr_deriv ?_
    rw [hf''_tau hs₀ hs₁]
    simp only [y]
    have hexp1 : Real.exp (f (invTauOf f s)) * Real.exp (-f (invTauOf f s)) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      (Real.exp (f (invTauOf f s)) * k * (Real.cos (k * s) / Real.sin (k * s)) * dy s) *
          Real.exp (-f (invTauOf f s)) =
          k * (Real.cos (k * s) / Real.sin (k * s)) * dy s *
            (Real.exp (f (invTauOf f s)) * Real.exp (-f (invTauOf f s))) := by ring
      _ = k * (Real.cos (k * s) / Real.sin (k * s)) * dy s := by rw [hexp1, mul_one]
  let W : ℝ → ℝ := fun s ↦ dy s / Real.sin (k * s)
  have hW_deriv : ∀ s ∈ Ioo 0 (tauReparam f T), HasDerivAt W 0 s := by
    intro s hs
    have hsin : HasDerivAt (fun r ↦ Real.sin (k * r)) (k * Real.cos (k * s)) s := by
      have h0 := (Real.hasDerivAt_sin (k * s)).comp s ((hasDerivAt_id s).const_mul k)
      refine h0.congr_deriv ?_
      ring
    have hsin_ne := (hsin_pos hs.1 hs.2).ne'
    have hdiv := (hdy_deriv hs.1 hs.2).div hsin hsin_ne
    refine hdiv.congr_deriv ?_
    field_simp [hsin_ne]
    ring
  have hW_diff : DifferentiableOn ℝ W (Ioo 0 (tauReparam f T)) :=
    fun s hs ↦ (hW_deriv s hs).differentiableAt.differentiableWithinAt
  have hW_eq0 : (Ioo 0 (tauReparam f T)).EqOn (deriv W) 0 :=
    fun s hs ↦ (hW_deriv s hs).deriv
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hW_diff hW_eq0
  have hdy_eq : ∀ {s : ℝ}, 0 < s → s < tauReparam f T → dy s = c * Real.sin (k * s) := by
    intro s hs₀ hs₁
    have hWs := hc s ⟨hs₀, hs₁⟩
    have hsin_ne := (hsin_pos hs₀ hs₁).ne'
    simp only [W] at hWs
    field_simp [hsin_ne] at hWs ⊢
    exact hWs
  let D : ℝ := -(c / k)
  let A : ℝ := 1 - D
  let G : ℝ → ℝ := fun s ↦ y s - (A + D * Real.cos (k * s))
  have hG_cont : ContinuousOn G (Ico 0 (tauReparam f T)) := by
    intro s hs
    have ht_cont : ContinuousAt (invTauOf f) s :=
      (hasDerivAt_invTauOf hf_cont hT hs.1 hs.2.le).continuousAt
    exact (((Real.continuous_exp.comp hf_cont).continuousAt.comp ht_cont).sub
      (continuousAt_const.add (continuousAt_const.mul
        (Real.continuous_cos.continuousAt.comp
          (continuousAt_const.mul continuousAt_id))))).continuousWithinAt
  have hG_deriv : ∀ s ∈ Ioo 0 (tauReparam f T), HasDerivAt G 0 s := by
    intro s hs
    have hcos : HasDerivAt (fun r ↦ A + D * Real.cos (k * r)) (-k * D * Real.sin (k * s)) s := by
      have h0 := (((Real.hasDerivAt_cos (k * s)).comp s
        ((hasDerivAt_id s).const_mul k)).const_mul D).const_add A
      refine h0.congr_deriv ?_
      ring
    have hsub := (hy_deriv hs.1.le hs.2.le).sub hcos
    refine hsub.congr_deriv ?_
    rw [hdy_eq hs.1 hs.2]
    simp only [D]
    field_simp [hk.ne']
    ring
  have hG0 : G 0 = 0 := by
    simp [G, y, A, invTauOf_zero hf_cont, hode.f_zero]
  have hy_AD : ∀ {s : ℝ}, 0 ≤ s → s < tauReparam f T → y s = A + D * Real.cos (k * s) := by
    intro s hs₀ hs₁
    have hGs := (isConst_of_hasDerivAt_zero_Ico hτ_max_pos hG_cont hG_deriv hs₀ hs₁).trans hG0
    simp only [G] at hGs
    linarith
  let s₀ : ℝ := tauReparam f T / 2
  have hs₀_pos : 0 < s₀ := half_pos hτ_max_pos
  have hs₀_lt : s₀ < tauReparam f T := half_lt_self hτ_max_pos
  have ht₀_mem := invTauOf_mem_Ioo hf_cont hT hs₀_pos hs₀_lt
  have hdil := hode.eq_dilaton ht₀_mem.1 ht₀_mem.2
  rw [hf''_tau hs₀_pos hs₀_lt, hlog_deriv_A hs₀_pos hs₀_lt] at hdil
  have hsin_s₀ : Real.sin (k * s₀) ≠ 0 := (hsin_pos hs₀_pos hs₀_lt).ne'
  have hys₀ : y s₀ = A + D * Real.cos (k * s₀) := hy_AD hs₀_pos.le hs₀_lt
  have hdys₀ : dy s₀ = -k * D * Real.sin (k * s₀) := by
    rw [hdy_eq hs₀_pos hs₀_lt]
    simp only [D]
    field_simp [hk.ne']
  have htrig : Real.sin (k * s₀) ^ 2 + Real.cos (k * s₀) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (k * s₀)
  have hC_rel : k ^ 2 * (D ^ 2 - A ^ 2) = C := by
    have hexp2 : Real.exp (2 * f (invTauOf f s₀)) = y s₀ ^ 2 := by
      simp only [y]; rw [← Real.exp_nat_mul]; ring_nf
    have hdil' : -y s₀ * k * (Real.cos (k * s₀) / Real.sin (k * s₀)) * dy s₀ -
        y s₀ * k * (Real.cos (k * s₀) / Real.sin (k * s₀)) * dy s₀ +
        dy s₀ ^ 2 - k ^ 2 * y s₀ ^ 2 = C := by
      rw [← hexp2]
      simpa only [dy, y, neg_mul] using hdil
    rw [hys₀, hdys₀] at hdil'
    field_simp [hsin_s₀] at hdil'
    ring_nf at hdil'
    linear_combination hdil' - k ^ 2 * D ^ 2 * htrig
  have hD_val : D = (1 / 2) * (1 + C / k ^ 2) := by
    have hA_def : A = 1 - D := rfl
    rw [hA_def] at hC_rel
    field_simp [hk.ne'] at hC_rel ⊢
    linarith
  have hA_val : A = (1 / 2) * (1 - C / k ^ 2) := by
    have hA_def : A = 1 - D := rfl
    rw [hA_def, hD_val]
    ring
  calc
    Real.exp (f (invTauOf f τ)) = y τ := rfl
    _ = A + D * Real.cos (k * τ) := hy_AD hτ₀ hτ₁
    _ = yProfile k C τ := by rw [hA_val, hD_val]; rfl

/-- **Proposition 4.3, Part II**: For `C < 0`, `yProfile k C τ`
is uniformly bounded below by `min (|C| / k²) 1 > 0` for all `τ : ℝ`. -/
theorem yProfile_pos_of_neg_C {k C : ℝ} (hk : 0 < k) (hC : C < 0) (τ : ℝ) :
    min (|C| / k ^ 2) 1 ≤ yProfile k C τ ∧ 0 < min (|C| / k ^ 2) 1 := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have habs : |C| = -C := abs_of_neg hC
  refine ⟨?_, lt_min (div_pos (abs_pos.mpr hC.ne) hk2) zero_lt_one⟩
  by_cases hle : |C| ≤ k ^ 2
  · have hcoeff : 0 ≤ (1 / 2) * (1 + C / k ^ 2) := by
      have : -C ≤ k ^ 2 := habs ▸ hle
      have : -1 ≤ C / k ^ 2 := (le_div_iff₀ hk2).mpr (by linarith)
      linarith
    have hcos : -1 ≤ Real.cos (k * τ) := Real.neg_one_le_cos (k * τ)
    have hmul : (1 / 2) * (1 + C / k ^ 2) * (-1) ≤
        (1 / 2) * (1 + C / k ^ 2) * Real.cos (k * τ) :=
      mul_le_mul_of_nonneg_left hcos hcoeff
    have hlow : min (|C| / k ^ 2) 1 ≤ -C / k ^ 2 := by
      rw [← habs]; exact min_le_left _ _
    have hid : (1 / 2) * (1 - C / k ^ 2) + (1 / 2) * (1 + C / k ^ 2) * (-1) = -C / k ^ 2 := by
      ring
    simp only [yProfile]
    linarith
  · push Not at hle
    have hcoeff : (1 / 2) * (1 + C / k ^ 2) < 0 := by
      have : k ^ 2 < -C := habs ▸ hle
      have : C / k ^ 2 < -1 := (div_lt_iff₀ hk2).mpr (by linarith)
      linarith
    have hcos : Real.cos (k * τ) ≤ 1 := Real.cos_le_one (k * τ)
    have hmul : (1 / 2) * (1 + C / k ^ 2) * 1 ≤
        (1 / 2) * (1 + C / k ^ 2) * Real.cos (k * τ) :=
      mul_le_mul_of_nonpos_left hcos hcoeff.le
    have hlow : min (|C| / k ^ 2) 1 ≤ 1 := min_le_right _ _
    have hid : (1 / 2) * (1 - C / k ^ 2) + (1 / 2) * (1 + C / k ^ 2) * 1 = 1 := by ring
    simp only [yProfile]
    linarith

/-- **Proposition 4.3, Part III**: For `C < 0`, every normalized
solution on `[0, T)` has uniformly bounded radial length `T ≤ ∫₀^{π/k} (1 / y(τ)) dτ < ∞`. -/
theorem finite_radial_diameter_of_neg_C {k C T : ℝ} {φ ψ f : ℝ → ℝ}
    (hk : 0 < k) (hC : C < 0) (hT : 0 < T)
    (hode : IsNormalizedCylindricalReducedODEOn k C T φ ψ f) :
    T ≤ ∫ τ in (0 : ℝ)..(Real.pi / k), 1 / yProfile k C τ := by
  obtain ⟨_, hτ_le⟩ := orbitArea_invTauOf hk hT hode
  have hf_cont : Continuous f := hode.smooth_f.continuous
  have hτ_max_pos : 0 < tauReparam f T := by
    rw [← tauReparam_zero f]; exact strictMono_tauReparam hf_cont hT
  have hy_pos : ∀ τ : ℝ, 0 < yProfile k C τ := fun τ ↦
    lt_of_lt_of_le (yProfile_pos_of_neg_C hk hC τ).2 (yProfile_pos_of_neg_C hk hC τ).1
  have hy_cont : Continuous (fun τ ↦ 1 / yProfile k C τ) := by
    refine continuous_const.div ?_ (fun τ ↦ (hy_pos τ).ne')
    exact continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hcont_inv : ContinuousOn (invTauOf f) (Icc 0 (tauReparam f T)) := by
    intro τ hτ
    exact (hasDerivAt_invTauOf hf_cont hT hτ.1 hτ.2).continuousAt.continuousWithinAt
  have hd_inv : ∀ τ ∈ Ioo 0 (tauReparam f T),
      HasDerivAt (invTauOf f) (1 / yProfile k C τ) τ := by
    intro τ hτ
    have h0 := hasDerivAt_invTauOf hf_cont hT hτ.1.le hτ.2.le
    convert h0 using 1
    rw [one_div, ← exp_f_invTauOf_eq_yProfile hk hT hode hτ.1.le hτ.2, ← Real.exp_neg]
  have hT_int : ∫ τ in (0 : ℝ)..(tauReparam f T), 1 / yProfile k C τ = T := by
    rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
      hτ_max_pos.le hcont_inv hd_inv (fun τ _ ↦ (one_div_pos.mpr (hy_pos τ)).le),
      invTauOf_tauReparam hf_cont T, invTauOf_zero hf_cont, sub_zero]
  rw [← hT_int]
  exact intervalIntegral.integral_mono_interval le_rfl hτ_max_pos.le hτ_le
    (Filter.Eventually.of_forall fun τ ↦ (one_div_pos.mpr (hy_pos τ)).le)
    (hy_cont.intervalIntegrable 0 (Real.pi / k))

/-- **Proposition 4.3, Part IV**: No normalized solution exists
on all of `[0, ∞)` when `C < 0`. -/
theorem no_global_normalized_ode_of_neg_C {k C : ℝ} {φ ψ f : ℝ → ℝ}
    (hk : 0 < k) (hC : C < 0) :
    ¬IsNormalizedCylindricalReducedODE k C φ ψ f := by
  intro hode
  let B := ∫ τ in (0 : ℝ)..(Real.pi / k), 1 / yProfile k C τ
  have hT : 0 < max B 0 + 1 := by positivity
  have hle := finite_radial_diameter_of_neg_C hk hC hT (hode.toOn hT)
  have : B ≤ max B 0 := le_max_left B 0
  linarith

/-- **Proposition 4.4, Part I**: For `C = 0` and `k > 0`,
`τ_max(k, 0) = π / k`. -/
theorem tauMax_eq_pi_div_of_zero_C {k : ℝ} (hk : 0 < k) :
    tauMax k 0 = Real.pi / k := by
  simp only [tauMax, zero_div, sub_zero, add_zero, div_one, Real.arccos_neg_one]
  field_simp [hk.ne']

/-- **Proposition 4.4, Part II**: For `C > 0` and `k > 0`,
`0 < τ_max(k, C) < π / k`. -/
theorem tauMax_mem_Ioo_of_pos_C {k C : ℝ} (hk : 0 < k) (hC : 0 < C) :
    tauMax k C ∈ Ioo 0 (Real.pi / k) := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have hr : 0 < C / k ^ 2 := div_pos hC hk2
  have harg_gt : -1 < -((1 - C / k ^ 2) / (1 + C / k ^ 2)) := by
    rw [← neg_div, neg_sub, lt_div_iff₀ (by linarith)]
    linarith
  have harg_lt : -((1 - C / k ^ 2) / (1 + C / k ^ 2)) < 1 := by
    rw [← neg_div, neg_sub, div_lt_iff₀ (by linarith)]
    linarith
  have harc_pos : 0 < Real.arccos (-((1 - C / k ^ 2) / (1 + C / k ^ 2))) :=
    Real.arccos_pos.mpr harg_lt
  have harc_lt : Real.arccos (-((1 - C / k ^ 2) / (1 + C / k ^ 2))) < Real.pi :=
    Real.arccos_lt_pi.mpr harg_gt
  refine ⟨mul_pos (one_div_pos.mpr hk) harc_pos, ?_⟩
  rw [tauMax, one_div_mul_eq_div]
  exact div_lt_div_of_pos_right harc_lt hk

private lemma cos_k_tauMax {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    Real.cos (k * tauMax k C) = -((1 - C / k ^ 2) / (1 + C / k ^ 2)) := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have hr : 0 ≤ C / k ^ 2 := div_nonneg hC hk2.le
  have harg_ge : -1 ≤ -((1 - C / k ^ 2) / (1 + C / k ^ 2)) := by
    rw [← neg_div, neg_sub, le_div_iff₀ (by linarith)]
    linarith
  have harg_le : -((1 - C / k ^ 2) / (1 + C / k ^ 2)) ≤ 1 := by
    rw [← neg_div, neg_sub, div_le_iff₀ (by linarith)]
    linarith
  simp only [tauMax]
  rw [← mul_assoc, mul_one_div_cancel hk.ne', one_mul, Real.cos_arccos harg_ge harg_le]

/-- **Proposition 4.4, Part III**: For `k > 0` and `C ≥ 0`,
`yProfile k C τ > 0` on `[0, τ_max(k, C))`. -/
theorem yProfile_pos_on_Ico_tauMax {k C τ : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ < tauMax k C) :
    0 < yProfile k C τ := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have hD_pos : 0 < (1 / 2) * (1 + C / k ^ 2) := by
    have : 0 ≤ C / k ^ 2 := div_nonneg hC hk2.le
    linarith
  have hτ_le_pi : tauMax k C ≤ Real.pi / k := by
    rcases eq_or_lt_of_le hC with rfl | hCpos
    · rw [tauMax_eq_pi_div_of_zero_C hk]
    · exact (tauMax_mem_Ioo_of_pos_C hk hCpos).2.le
  have hcos_gt : Real.cos (k * tauMax k C) < Real.cos (k * τ) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg hk.le hτ₀)
      (by have := (le_div_iff₀ hk).mp hτ_le_pi; linarith) (mul_lt_mul_of_pos_left hτ₁ hk)
  have hzero_at_max : yProfile k C (tauMax k C) = 0 := by
    simp only [yProfile, cos_k_tauMax hk hC]
    have hden : 1 + C / k ^ 2 ≠ 0 := by
      have : 0 ≤ C / k ^ 2 := div_nonneg hC hk2.le; linarith
    field_simp [hden]
    ring
  have hlt : yProfile k C (tauMax k C) < yProfile k C τ := by
    simp only [yProfile]
    linarith [mul_lt_mul_of_pos_left hcos_gt hD_pos]
  linarith

private lemma tan_half_k_tauMax_of_pos_C {k C : ℝ} (hk : 0 < k) (hC : 0 < C) :
    Real.tan (k * tauMax k C / 2) = k / Real.sqrt C := by
  have hτ_mem := tauMax_mem_Ioo_of_pos_C hk hC
  have hpos : 0 < k * tauMax k C / 2 := div_pos (mul_pos hk hτ_mem.1) two_pos
  have hα : k * tauMax k C / 2 ∈ Ioo 0 (Real.pi / 2) := by
    refine ⟨hpos, ?_⟩
    have h1 : tauMax k C * k < Real.pi := (lt_div_iff₀ hk).mp hτ_mem.2
    linarith
  have hcos_half_pos : 0 < Real.cos (k * tauMax k C / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα.1], hα.2⟩
  have htan_pos : 0 < Real.tan (k * tauMax k C / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hα.1 hα.2
  have hcos2 : Real.cos (k * tauMax k C) =
      2 * Real.cos (k * tauMax k C / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (k * tauMax k C / 2)
    convert this using 2
    ring
  have hpyth : Real.sin (k * tauMax k C / 2) ^ 2 + Real.cos (k * tauMax k C / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  rw [cos_k_tauMax hk hC.le] at hcos2
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk.ne'
  have hC0 : C ≠ 0 := hC.ne'
  have hden : 1 + C / k ^ 2 ≠ 0 := by positivity
  have htan_sq : Real.tan (k * tauMax k C / 2) ^ 2 = (k / Real.sqrt C) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, div_pow, Real.sq_sqrt hC.le]
    field_simp [hcos_half_pos.ne', hk2, hC0, hden] at hcos2 ⊢
    nlinarith [hpyth, sq_nonneg k, sq_nonneg (Real.cos (k * tauMax k C / 2))]
  have h1 := congrArg Real.sqrt htan_sq
  rwa [Real.sqrt_sq htan_pos.le, Real.sqrt_sq (by positivity)] at h1

private lemma scaled_tan_lt_one_of_pos_C {k C τ : ℝ} (hk : 0 < k) (hC : 0 < C)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ < tauMax k C) :
    0 ≤ (Real.sqrt C / k) * Real.tan (k * τ / 2) ∧
    (Real.sqrt C / k) * Real.tan (k * τ / 2) < 1 := by
  have hτ_mem := tauMax_mem_Ioo_of_pos_C hk hC
  have hpos_max : 0 < k * tauMax k C / 2 := div_pos (mul_pos hk hτ_mem.1) two_pos
  have hα_max : k * tauMax k C / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have h1 : tauMax k C * k < Real.pi := (lt_div_iff₀ hk).mp hτ_mem.2
    exact ⟨by linarith [Real.pi_pos, hpos_max], by linarith⟩
  have hα : k * τ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, mul_nonneg hk.le hτ₀],
      lt_trans (by linarith [mul_lt_mul_of_pos_left hτ₁ hk]) hα_max.2⟩
  have htan_lt : Real.tan (k * τ / 2) < Real.tan (k * tauMax k C / 2) :=
    Real.strictMonoOn_tan hα hα_max (by linarith [mul_lt_mul_of_pos_left hτ₁ hk])
  rw [tan_half_k_tauMax_of_pos_C hk hC] at htan_lt
  have htan_nonneg : 0 ≤ Real.tan (k * τ / 2) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) hα.2.le
  refine ⟨by positivity, ?_⟩
  calc
    (Real.sqrt C / k) * Real.tan (k * τ / 2) < (Real.sqrt C / k) * (k / Real.sqrt C) :=
      mul_lt_mul_of_pos_left htan_lt (by positivity)
    _ = 1 := by field_simp [hk.ne', (Real.sqrt_pos.mpr hC).ne']

/-- **Corollary 4.5, Part I**: For `k > 0`, `C ≥ 0`, and
`0 ≤ τ < τ_max(k, C)`, `∫₀^τ (1 / y(s)) ds = tOfTauExplicit k C τ`. -/
theorem integral_inv_yProfile_eq_tOfTauExplicit {k C τ : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ < tauMax k C) :
    ∫ s in (0 : ℝ)..τ, 1 / yProfile k C s = tOfTauExplicit k C τ := by
  have hy_pos : ∀ s ∈ Icc 0 τ, 0 < yProfile k C s := fun s hs ↦
    yProfile_pos_on_Ico_tauMax hk hC hs.1 (lt_of_le_of_lt hs.2 hτ₁)
  have hd_all : ∀ s ∈ Icc 0 τ, HasDerivAt (tOfTauExplicit k C) (1 / yProfile k C s) s := by
    intro s hs
    have hs_lt : s < tauMax k C := lt_of_le_of_lt hs.2 hτ₁
    rcases eq_or_lt_of_le hC with rfl | hCpos
    · have hτ_pi := tauMax_eq_pi_div_of_zero_C hk
      have hcos_ne : Real.cos (k * s / 2) ≠ 0 := by
        have hks : k * s / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
          have h1 : s * k < Real.pi := (lt_div_iff₀ hk).mp (by linarith [hs_lt, hτ_pi])
          exact ⟨by linarith [Real.pi_pos, mul_nonneg hk.le hs.1], by linarith⟩
        exact (Real.cos_pos_of_mem_Ioo hks).ne'
      have heq : tOfTauExplicit k 0 = fun r ↦ (2 / k) * Real.tan (k * r / 2) :=
        funext fun r ↦ by simp [tOfTauExplicit]
      rw [heq]
      have h0 := ((Real.hasDerivAt_tan hcos_ne).comp s
        (((hasDerivAt_id s).const_mul k).div_const 2)).const_mul (2 / k)
      refine h0.congr_deriv ?_
      have hcos2 : Real.cos (k * s) = 2 * Real.cos (k * s / 2) ^ 2 - 1 := by
        have := Real.cos_two_mul (k * s / 2); convert this using 2; ring
      have hden : (1 / 2) * (1 - 0 / k ^ 2) +
          (1 / 2) * (1 + 0 / k ^ 2) * (2 * Real.cos (k * s / 2) ^ 2 - 1) =
          Real.cos (k * s / 2) ^ 2 := by ring
      simp only [yProfile, hcos2, hden]
      field_simp [hk.ne', hcos_ne]
    · obtain ⟨hw0, hw1⟩ := scaled_tan_lt_one_of_pos_C hk hCpos hs.1 hs_lt
      have hτ_mem := tauMax_mem_Ioo_of_pos_C hk hCpos
      have hcos_ne : Real.cos (k * s / 2) ≠ 0 := by
        have hks : k * s / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
          have h1 : s * k < Real.pi := (lt_div_iff₀ hk).mp (lt_trans hs_lt hτ_mem.2)
          exact ⟨by linarith [Real.pi_pos, mul_nonneg hk.le hs.1], by linarith⟩
        exact (Real.cos_pos_of_mem_Ioo hks).ne'
      have heq : tOfTauExplicit k C = fun r ↦ (1 / Real.sqrt C) *
          Real.log ((1 + (Real.sqrt C / k) * Real.tan (k * r / 2)) /
            (1 - (Real.sqrt C / k) * Real.tan (k * r / 2))) :=
        funext fun r ↦ by simp [tOfTauExplicit, hCpos.ne']
      rw [heq]
      have hw_deriv : HasDerivAt (fun r ↦ (Real.sqrt C / k) * Real.tan (k * r / 2))
          ((Real.sqrt C / 2) / Real.cos (k * s / 2) ^ 2) s := by
        have h0 : HasDerivAt (fun r ↦ (Real.sqrt C / k) * Real.tan (k * r / 2))
            ((Real.sqrt C / k) * ((1 / Real.cos (k * s / 2) ^ 2) * (k * 1 / 2))) s :=
          ((Real.hasDerivAt_tan hcos_ne).comp s
            (((hasDerivAt_id s).const_mul k).div_const 2)).const_mul (Real.sqrt C / k)
        refine h0.congr_deriv ?_
        field_simp [hk.ne']
      have hnum_deriv : HasDerivAt (fun r ↦ 1 + (Real.sqrt C / k) * Real.tan (k * r / 2))
          ((Real.sqrt C / 2) / Real.cos (k * s / 2) ^ 2) s :=
        hw_deriv.const_add 1
      have hden_deriv : HasDerivAt (fun r ↦ 1 - (Real.sqrt C / k) * Real.tan (k * r / 2))
          (-((Real.sqrt C / 2) / Real.cos (k * s / 2) ^ 2)) s :=
        hw_deriv.const_sub 1
      have hq_pos : 0 < (1 + (Real.sqrt C / k) * Real.tan (k * s / 2)) /
          (1 - (Real.sqrt C / k) * Real.tan (k * s / 2)) :=
        div_pos (by linarith) (by linarith)
      have hlog := ((hnum_deriv.div hden_deriv (by linarith)).log hq_pos.ne').const_mul
        (1 / Real.sqrt C)
      refine hlog.congr_deriv ?_
      have hsqC : Real.sqrt C ^ 2 = C := Real.sq_sqrt hCpos.le
      have hcos2 : Real.cos (k * s) = 2 * Real.cos (k * s / 2) ^ 2 - 1 := by
        have := Real.cos_two_mul (k * s / 2); convert this using 2; ring
      have hpyth : Real.sin (k * s / 2) ^ 2 + Real.cos (k * s / 2) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      have hy_ne : yProfile k C s ≠ 0 := (hy_pos s hs).ne'
      have h1_ne : 1 - (Real.sqrt C / k) * Real.tan (k * s / 2) ≠ 0 := by linarith
      have h2_ne : 1 + (Real.sqrt C / k) * Real.tan (k * s / 2) ≠ 0 := by linarith
      have hnum : (Real.sqrt C / 2) / Real.cos (k * s / 2) ^ 2 *
          (1 - (Real.sqrt C / k) * Real.tan (k * s / 2)) -
          (1 + (Real.sqrt C / k) * Real.tan (k * s / 2)) *
            -((Real.sqrt C / 2) / Real.cos (k * s / 2) ^ 2) =
          Real.sqrt C / Real.cos (k * s / 2) ^ 2 := by ring
      have hden : (1 - (Real.sqrt C / k) * Real.tan (k * s / 2)) ^ 2 *
          (((fun r ↦ 1 + (Real.sqrt C / k) * Real.tan (k * r / 2)) /
            fun r ↦ 1 - (Real.sqrt C / k) * Real.tan (k * r / 2)) s) =
          1 - ((Real.sqrt C / k) * Real.tan (k * s / 2)) ^ 2 := by
        simp only [Pi.div_apply]; field_simp [h1_ne]; ring
      rw [hnum, div_div, hden]
      have hy_eq : yProfile k C s =
          Real.cos (k * s / 2) ^ 2 * (1 - ((Real.sqrt C / k) * Real.tan (k * s / 2)) ^ 2) := by
        simp only [yProfile, hcos2, Real.tan_eq_sin_div_cos, div_pow, mul_pow, hsqC]
        field_simp [hcos_ne, hk.ne']
        have hpyth_C : C * (Real.sin (k * s / 2) ^ 2 + Real.cos (k * s / 2) ^ 2) = C := by
          rw [hpyth, mul_one]
        have hpyth_k : k ^ 2 * (Real.sin (k * s / 2) ^ 2 + Real.cos (k * s / 2) ^ 2) = k ^ 2 := by
          rw [hpyth, mul_one]
        nlinarith [hpyth, hpyth_C, hpyth_k]
      rw [hy_eq]
      have h1w_ne : 1 - ((Real.sqrt C / k) * Real.tan (k * s / 2)) ^ 2 ≠ 0 := by
        nlinarith [h1_ne, h2_ne]
      field_simp [(Real.sqrt_pos.mpr hCpos).ne', hcos_ne, h1w_ne]
  have hcont : ContinuousOn (tOfTauExplicit k C) (Icc 0 τ) :=
    fun s hs ↦ (hd_all s hs).continuousAt.continuousWithinAt
  have hd : ∀ s ∈ Ioo 0 τ, HasDerivAt (tOfTauExplicit k C) (1 / yProfile k C s) s :=
    fun s hs ↦ hd_all s ⟨hs.1.le, hs.2.le⟩
  have h0 : tOfTauExplicit k C 0 = 0 := by
    by_cases hC0 : C = 0 <;> simp [tOfTauExplicit, hC0]
  rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    hτ₀ hcont hd (fun s hs ↦ (one_div_pos.mpr (hy_pos s ⟨hs.1.le, hs.2.le⟩)).le), h0, sub_zero]

/-- **Proposition 4.3, Part V**: For `k > 0` and `C ≥ 0`,
`tOfTauExplicit k C τ → +∞` as `τ → τ_max(k, C)⁻`. -/
theorem tendsto_tOfTauExplicit_atTop {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    Tendsto (tOfTauExplicit k C) (𝓝[<] (tauMax k C)) atTop := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · have hτ_pi : tauMax k 0 = Real.pi / k := tauMax_eq_pi_div_of_zero_C hk
    rw [hτ_pi]
    have heq : tOfTauExplicit k 0 = fun τ ↦ (2 / k) * Real.tan (k * τ / 2) :=
      funext fun τ ↦ by simp [tOfTauExplicit]
    rw [heq]
    have hhalf : Tendsto (fun τ : ℝ ↦ k * τ / 2) (𝓝[<] (Real.pi / k)) (𝓝[<] (Real.pi / 2)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun τ : ℝ ↦ k * τ / 2) (𝓝 (Real.pi / k))
            (𝓝 (k * (Real.pi / k) / 2)) :=
          ((tendsto_const_nhds.mul tendsto_id).div_const 2)
        have hrw : k * (Real.pi / k) / 2 = Real.pi / 2 := by field_simp [hk.ne']
        rw [hrw] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < Real.pi / k)
        have h1 : τ * k < Real.pi := (lt_div_iff₀ hk).mp hτ
        simp only [mem_Iio]
        linarith
    have htan : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := by
      have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
        simpa [Real.sin_pi_div_two] using
          (Real.continuous_sin.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
      have hcos : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · simpa [Real.cos_pi_div_two] using
            (Real.continuous_cos.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT Real.pi_div_two_pos] with α hα
          exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_div_two_pos, hα.1], hα.2⟩
      have hinv := tendsto_inv_nhdsGT_zero.comp hcos
      have hprod := hsin.pos_mul_atTop zero_lt_one hinv
      refine hprod.congr fun α ↦ ?_
      simp only [Function.comp_apply, Real.tan_eq_sin_div_cos, div_eq_mul_inv]
    exact (htan.comp hhalf).const_mul_atTop (by positivity : 0 < 2 / k)
  · have heq : tOfTauExplicit k C = fun τ ↦ (1 / Real.sqrt C) *
        Real.log ((1 + (Real.sqrt C / k) * Real.tan (k * τ / 2)) /
          (1 - (Real.sqrt C / k) * Real.tan (k * τ / 2))) :=
      funext fun τ ↦ by simp [tOfTauExplicit, hCpos.ne']
    rw [heq]
    have hτ_mem := tauMax_mem_Ioo_of_pos_C hk hCpos
    have hpos_max : 0 < k * tauMax k C / 2 := div_pos (mul_pos hk hτ_mem.1) two_pos
    have hcos_ne : Real.cos (k * tauMax k C / 2) ≠ 0 := by
      have hα : k * tauMax k C / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        have h1 : tauMax k C * k < Real.pi := (lt_div_iff₀ hk).mp hτ_mem.2
        exact ⟨by linarith [Real.pi_pos, hpos_max], by linarith⟩
      exact (Real.cos_pos_of_mem_Ioo hα).ne'
    have hw_lim : Tendsto (fun τ : ℝ ↦ (Real.sqrt C / k) * Real.tan (k * τ / 2))
        (𝓝[<] (tauMax k C)) (𝓝[<] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun τ : ℝ ↦ (Real.sqrt C / k) * Real.tan (k * τ / 2))
            (𝓝 (tauMax k C)) (𝓝 ((Real.sqrt C / k) * Real.tan (k * tauMax k C / 2))) :=
          tendsto_const_nhds.mul ((Real.continuousAt_tan.mpr hcos_ne).tendsto.comp
            ((tendsto_const_nhds.mul tendsto_id).div_const 2))
        rw [tan_half_k_tauMax_of_pos_C hk hCpos] at h0
        have hrw : (Real.sqrt C / k) * (k / Real.sqrt C) = 1 := by
          field_simp [hk.ne', (Real.sqrt_pos.mpr hCpos).ne']
        rw [hrw] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hτ_mem.1] with τ hτ
        exact (scaled_tan_lt_one_of_pos_C hk hCpos hτ.1.le hτ.2).2
    have hw_nhds : Tendsto (fun τ : ℝ ↦ (Real.sqrt C / k) * Real.tan (k * τ / 2))
        (𝓝[<] (tauMax k C)) (𝓝 1) :=
      hw_lim.mono_right nhdsWithin_le_nhds
    have hden_lim : Tendsto (fun τ : ℝ ↦ 1 - (Real.sqrt C / k) * Real.tan (k * τ / 2))
        (𝓝[<] (tauMax k C)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun τ : ℝ ↦ 1 - (Real.sqrt C / k) * Real.tan (k * τ / 2))
            (𝓝[<] (tauMax k C)) (𝓝 (1 - 1)) := tendsto_const_nhds.sub hw_nhds
        rwa [sub_self] at h0
      · filter_upwards [Ioo_mem_nhdsLT hτ_mem.1] with τ hτ
        have := (scaled_tan_lt_one_of_pos_C hk hCpos hτ.1.le hτ.2).2
        simp only [mem_Ioi]
        linarith
    have hnum_lim : Tendsto (fun τ : ℝ ↦ 1 + (Real.sqrt C / k) * Real.tan (k * τ / 2))
        (𝓝[<] (tauMax k C)) (𝓝 2) := by
      have h0 : Tendsto (fun τ : ℝ ↦ 1 + (Real.sqrt C / k) * Real.tan (k * τ / 2))
          (𝓝[<] (tauMax k C)) (𝓝 (1 + 1)) := tendsto_const_nhds.add hw_nhds
      norm_num at h0; exact h0
    have hq_lim : Tendsto
        (fun τ : ℝ ↦ (1 + (Real.sqrt C / k) * Real.tan (k * τ / 2)) /
          (1 - (Real.sqrt C / k) * Real.tan (k * τ / 2)))
        (𝓝[<] (tauMax k C)) atTop := by
      have hprod := hnum_lim.pos_mul_atTop two_pos (tendsto_inv_nhdsGT_zero.comp hden_lim)
      refine hprod.congr fun τ ↦ ?_
      simp only [Function.comp_apply, div_eq_mul_inv]
    exact (Real.tendsto_log_atTop.comp hq_lim).const_mul_atTop
      (one_div_pos.mpr (Real.sqrt_pos.mpr hCpos))

private lemma exists_T_gt_of_lt_tauMax {k C : ℝ} {φ ψ f : ℝ → ℝ}
    (hk : 0 < k) (hC : 0 ≤ C) (hode : IsNormalizedCylindricalReducedODE k C φ ψ f)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < tauMax k C) :
    ∃ T > 0, τ < tauReparam f T := by
  by_contra hall
  push Not at hall
  have hf_cont : Continuous f := hode.smooth_f.continuous
  let τ₁ := (τ + tauMax k C) / 2
  have hτ₁_lt : τ₁ < tauMax k C := by dsimp only [τ₁]; linarith
  have hτ₁_pos : 0 < τ₁ := by dsimp only [τ₁]; linarith
  have hy_cont : Continuous (yProfile k C) :=
    continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  obtain ⟨τ_min, hτ_min_mem, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hτ₁_pos.le) hy_cont.continuousOn
  let m := yProfile k C τ_min
  have hm_pos : 0 < m :=
    yProfile_pos_on_Ico_tauMax hk hC hτ_min_mem.1 (lt_of_le_of_lt hτ_min_mem.2 hτ₁_lt)
  have hexp_ge : ∀ s : ℝ, 0 ≤ s → m ≤ Real.exp (f s) := by
    intro s hs
    have hT : 0 < s + 1 := by linarith
    have hs_lt : tauReparam f s < tauReparam f (s + 1) :=
      strictMono_tauReparam hf_cont (by linarith)
    have hs_le_τ : tauReparam f s ≤ τ := le_trans hs_lt.le (hall (s + 1) hT)
    have hs_mem : tauReparam f s ∈ Icc 0 τ₁ := ⟨by
      rw [← tauReparam_zero f]; exact (strictMono_tauReparam hf_cont).monotone hs,
      by dsimp only [τ₁]; linarith [hs_le_τ, hτ₁]⟩
    have hy_eq := exp_f_invTauOf_eq_yProfile hk hT (hode.toOn hT) hs_mem.1 hs_lt
    rw [invTauOf_tauReparam hf_cont s] at hy_eq; rw [hy_eq]; exact hmin hs_mem
  let t₀ := (τ + 1) / m
  have ht₀_pos : 0 < t₀ := div_pos (by linarith) hm_pos
  have hint_ge : m * t₀ ≤ tauReparam f t₀ := by
    have h := intervalIntegral.integral_mono_on ht₀_pos.le
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      ((Real.continuous_exp.comp hf_cont).intervalIntegrable 0 t₀) (fun s hs ↦ hexp_ge s hs.1)
    simpa [tauReparam, mul_comm] using h
  have hmt₀ : m * t₀ = τ + 1 := mul_div_cancel₀ _ hm_pos.ne'
  have := hall t₀ ht₀_pos; linarith

/-- **Proposition 4.4, Part IV**: For `k > 0`, `C ≥ 0`, and
`0 ≤ τ < τ_max(k, C)`, `f(t(τ)) = log(yProfile k C τ)`. -/
theorem f_invTauOf_eq_log_yProfile {k C : ℝ} {φ ψ f : ℝ → ℝ}
    (hk : 0 < k) (hC : 0 ≤ C) (hode : IsNormalizedCylindricalReducedODE k C φ ψ f)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < tauMax k C) :
    f (invTauOf f τ) = Real.log (yProfile k C τ) := by
  obtain ⟨T, hT, hτ_lt⟩ := exists_T_gt_of_lt_tauMax hk hC hode hτ₀ hτ₁
  rw [← exp_f_invTauOf_eq_yProfile hk hT (hode.toOn hT) hτ₀ hτ_lt, Real.log_exp]

/-- **Corollary 4.5, Part II**: For `k > 0`, `C ≥ 0`, and
`0 ≤ τ < τ_max(k, C)`, `invTauOf f τ = tOfTauExplicit k C τ`. -/
theorem invTauOf_eq_tOfTauExplicit {k C : ℝ} {φ ψ f : ℝ → ℝ}
    (hk : 0 < k) (hC : 0 ≤ C) (hode : IsNormalizedCylindricalReducedODE k C φ ψ f)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < tauMax k C) :
    invTauOf f τ = tOfTauExplicit k C τ := by
  obtain ⟨T, hT, hτ_lt⟩ := exists_T_gt_of_lt_tauMax hk hC hode hτ₀ hτ₁
  have hf_cont : Continuous f := hode.smooth_f.continuous
  have hy_pos : ∀ s ∈ Icc 0 τ, 0 < yProfile k C s := fun s hs ↦
    yProfile_pos_on_Ico_tauMax hk hC hs.1 (lt_of_le_of_lt hs.2 hτ₁)
  have hcont_inv : ContinuousOn (invTauOf f) (Icc 0 τ) := fun s hs ↦
    (hasDerivAt_invTauOf hf_cont hT hs.1 (le_trans hs.2 hτ_lt.le)).continuousAt.continuousWithinAt
  have hd_inv : ∀ s ∈ Ioo 0 τ, HasDerivAt (invTauOf f) (1 / yProfile k C s) s := by
    intro s hs
    have h0 := hasDerivAt_invTauOf hf_cont hT hs.1.le (le_trans hs.2.le hτ_lt.le)
    convert h0 using 1
    rw [one_div, ← exp_f_invTauOf_eq_yProfile hk hT (hode.toOn hT) hs.1.le
      (lt_trans hs.2 hτ_lt), ← Real.exp_neg]
  rw [← integral_inv_yProfile_eq_tOfTauExplicit hk hC hτ₀ hτ₁,
    TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
      hτ₀ hcont_inv hd_inv (fun s hs ↦ (one_div_pos.mpr (hy_pos s ⟨hs.1.le, hs.2.le⟩)).le),
    invTauOf_zero hf_cont, sub_zero]

/-! ### Uniqueness of explicit solutions (Proposition 4.6) -/

private lemma exists_tau_inversion {k C t : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (ht : 0 ≤ t) :
    ∃ τ ∈ Ico 0 (tauMax k C),
      tOfTauExplicit k C τ = t ∧
      Real.tan (k * τ / 2) =
        if C = 0 then k * t / 2 else (k / Real.sqrt C) * Real.tanh (Real.sqrt C * t / 2) := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · let τ := (2 / k) * Real.arctan (k * t / 2)
    have hτ_mem : τ ∈ Ico 0 (tauMax k 0) := by
      rw [tauMax_eq_pi_div_of_zero_C hk]
      refine ⟨mul_nonneg (by positivity) (Real.arctan_nonneg.mpr (by positivity)), ?_⟩
      have h1 := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two (k * t / 2))
        (by positivity : 0 < 2 / k)
      rwa [show (2 / k) * (Real.pi / 2) = Real.pi / k by field_simp [hk.ne']] at h1
    have htan : Real.tan (k * τ / 2) = k * t / 2 := by
      rw [show k * τ / 2 = Real.arctan (k * t / 2) by simp only [τ]; field_simp [hk.ne'],
        Real.tan_arctan]
    refine ⟨τ, hτ_mem, ?_, by simp [htan]⟩
    simp only [tOfTauExplicit, ↓reduceIte, htan]; field_simp [hk.ne']
  · let w := (k / Real.sqrt C) * Real.tanh (Real.sqrt C * t / 2)
    have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hCpos
    have hw_nonneg : 0 ≤ w := mul_nonneg (by positivity) (Real.tanh_nonneg (by positivity))
    have hw_lt : w < k / Real.sqrt C := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left
        (Real.tanh_lt_one (Real.sqrt C * t / 2)) (by positivity : 0 < k / Real.sqrt C)
    let τ := (2 / k) * Real.arctan w
    have hτ_mem : τ ∈ Ico 0 (tauMax k C) := by
      refine ⟨mul_nonneg (by positivity) (Real.arctan_nonneg.mpr hw_nonneg), ?_⟩
      have harc_lt := Real.arctan_strictMono hw_lt
      rw [← tan_half_k_tauMax_of_pos_C hk hCpos] at harc_lt
      have hτm := tauMax_mem_Ioo_of_pos_C hk hCpos
      have hα := k_mul_half_mem_Ioo hk le_rfl hτm.1 hτm.2
      rw [Real.arctan_tan (by linarith [Real.pi_pos, hα.1]) hα.2] at harc_lt
      have h1 := mul_lt_mul_of_pos_left harc_lt (by positivity : 0 < 2 / k)
      rwa [show (2 / k) * (k * tauMax k C / 2) = tauMax k C by field_simp [hk.ne']] at h1
    have htan : Real.tan (k * τ / 2) = w := by
      rw [show k * τ / 2 = Real.arctan w by simp only [τ]; field_simp [hk.ne'], Real.tan_arctan]
    refine ⟨τ, hτ_mem, ?_, ?_⟩
    · simp only [tOfTauExplicit, hCpos.ne', ↓reduceIte, htan]
      have hratio : (1 + (Real.sqrt C / k) * w) / (1 - (Real.sqrt C / k) * w) =
          Real.exp (Real.sqrt C * t) := by
        rw [show (Real.sqrt C / k) * w = Real.tanh (Real.sqrt C * t / 2) by
          simp only [w]; field_simp [hk.ne', hsqC.ne'], Real.tanh_eq]
        set x := Real.sqrt C * t / 2
        have hpos1 : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
        have hpos2 : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hpos1, hpos2]
        have hexp2 : Real.exp (Real.sqrt C * t) = Real.exp x * Real.exp x := by
          rw [← Real.exp_add]; congr 1; simp [x]
        have hexp0 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
        calc Real.exp x + Real.exp (-x) + (Real.exp x - Real.exp (-x))
            = 2 * (Real.exp x * Real.exp (-x)) * Real.exp x := by rw [hexp0]; ring
          _ = (Real.exp x + Real.exp (-x) - (Real.exp x - Real.exp (-x))) *
                Real.exp (Real.sqrt C * t) := by rw [hexp2]; ring
      rw [hratio, Real.log_exp]; field_simp [hsqC.ne']
    · simp [hCpos.ne', htan, w]

/-- **Proposition 4.6, Part I (Uniqueness)**: Every normalized
solution on `[0, ∞)` with `k > 0` and `C ≥ 0` agrees with `(explicitPhi, explicitPsi, explicitF)`
for all `t ≥ 0`. -/
theorem eq_explicit_of_isNormalizedCylindricalReducedODE {k C : ℝ} {φ ψ f : ℝ → ℝ}
    (hk : 0 < k) (hC : 0 ≤ C) (hode : IsNormalizedCylindricalReducedODE k C φ ψ f)
    {t : ℝ} (ht : 0 ≤ t) :
    φ t = explicitPhi k C t ∧ ψ t = explicitPsi k C t ∧ f t = explicitF k C t := by
  obtain ⟨τ, hτ_mem, ht_eq, htan_eq⟩ := exists_tau_inversion hk hC ht
  obtain ⟨T, hT, hτ_lt⟩ := exists_T_gt_of_lt_tauMax hk hC hode hτ_mem.1 hτ_mem.2
  have hinv_eq : invTauOf f τ = t :=
    (invTauOf_eq_tOfTauExplicit hk hC hode hτ_mem.1 hτ_mem.2).trans ht_eq
  obtain ⟨hφ_τ, hψ_τ⟩ := phi_psi_invTauOf hk hT (hode.toOn hT) hτ_mem.1 hτ_lt
  have hf_τ := f_invTauOf_eq_log_yProfile hk hC hode hτ_mem.1 hτ_mem.2
  rw [hinv_eq] at hφ_τ hψ_τ hf_τ
  have hτ_le_pi : tauMax k C ≤ Real.pi / k := by
    rcases eq_or_lt_of_le hC with rfl | hCpos
    · rw [tauMax_eq_pi_div_of_zero_C hk]
    · exact (tauMax_mem_Ioo_of_pos_C hk hCpos).2.le
  have hcos_pos : 0 < Real.cos (k * τ / 2) := by
    have h1 : τ * k < Real.pi := (lt_div_iff₀ hk).mp (lt_of_lt_of_le hτ_mem.2 hτ_le_pi)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg hk.le hτ_mem.1],
      by linarith⟩
  have hpyth : Real.sin (k * τ / 2) ^ 2 + Real.cos (k * τ / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have h1_tan2 : 1 + Real.tan (k * τ / 2) ^ 2 = 1 / Real.cos (k * τ / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']; linarith
  have hcos_half : Real.cos (k * τ / 2) = 1 / Real.sqrt (1 + Real.tan (k * τ / 2) ^ 2) := by
    rw [h1_tan2, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hcos_pos.le,
      one_div_one_div]
  have hsin_half : Real.sin (k * τ / 2) =
      Real.tan (k * τ / 2) / Real.sqrt (1 + Real.tan (k * τ / 2) ^ 2) := by
    conv_rhs => rw [div_eq_mul_inv, ← one_div, ← hcos_half]
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
  have hcos2 := cos_eq_two_cos_sq_sub_one (k * τ)
  have hy_tan : yProfile k C τ =
      (1 / 2) * (1 - C / k ^ 2) + (1 / 2) * (1 + C / k ^ 2) *
        ((1 - Real.tan (k * τ / 2) ^ 2) / (1 + Real.tan (k * τ / 2) ^ 2)) := by
    simp only [yProfile, hcos2, h1_tan2]
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne', hk.ne']
    have hpyth_C : C * (Real.sin (k * τ / 2) ^ 2 + Real.cos (k * τ / 2) ^ 2) = C := by
      rw [hpyth, mul_one]
    have hpyth_k : k ^ 2 * (Real.sin (k * τ / 2) ^ 2 + Real.cos (k * τ / 2) ^ 2) = k ^ 2 := by
      rw [hpyth, mul_one]
    nlinarith [hpyth, hpyth_C, hpyth_k]
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · simp only [↓reduceIte] at htan_eq
    refine ⟨?_, ?_, ?_⟩
    · rw [hφ_τ, hsin_half, htan_eq, explicitPhi_zero_C, phiZero_apply]; field_simp [hk.ne']
    · rw [hψ_τ, hcos_half, htan_eq, explicitPsi_zero_C, psiZero_apply]
    · rw [hf_τ, hy_tan, htan_eq, explicitF_zero_C, fZero_apply]
      have hpos : 0 < 1 + (k * t / 2) ^ 2 := by positivity
      rw [show (1 / 2) * (1 - 0 / k ^ 2) + (1 / 2) * (1 + 0 / k ^ 2) *
          ((1 - (k * t / 2) ^ 2) / (1 + (k * t / 2) ^ 2)) = (1 + (k * t / 2) ^ 2)⁻¹ by
        field_simp [hpos.ne']; ring, Real.log_inv]
  · simp only [hCpos.ne', ↓reduceIte] at htan_eq
    have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hCpos
    have hCsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hCpos.le
    have htan_sq : Real.tan (k * τ / 2) ^ 2 =
        (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2 := by
      rw [htan_eq, mul_pow, div_pow, hCsq]
    refine ⟨?_, ?_, ?_⟩
    · rw [hφ_τ, hsin_half, htan_eq, mul_pow, div_pow, hCsq,
        explicitPhi_of_ne_zero hCpos.ne', phiPos_apply]
      field_simp [hk.ne', hsqC.ne']
    · rw [hψ_τ, hcos_half, htan_sq, explicitPsi_of_ne_zero hCpos.ne', psiPos_apply]
    · rw [hf_τ, hy_tan, htan_sq, explicitF_of_ne_zero hCpos.ne', fPos_apply]

end Papers.arxiv_2606_03983
