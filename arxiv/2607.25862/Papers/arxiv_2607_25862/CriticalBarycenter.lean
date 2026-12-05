module

/- Source paper attribution (adapted work):
   Title: The Winding Number at the Critical Hölder Exponent 1/3:
     Failure of Universal Fourier Summation
   Authors: Rupert L. Frank, Paata Ivanisvili
   Source: arXiv:2607.25862 (July 28, 2026), https://arxiv.org/abs/2607.25862
   Copyright © 2026 Rupert L. Frank, Paata Ivanisvili.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
     https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation & disclaimer: Adapted into Lean 4 as an AI-generated formalization,
     provided without warranties (see Section 5 of CC BY 4.0) and without
     endorsement by the original authors. -/

public import Papers.arxiv_2607_25862.CircleDegreeHolder
public import Papers.arxiv_2607_25862.Autocorrelation

import Papers.arxiv_2607_25862.SmallPhaseSynthesis
import Papers.arxiv_2607_25862.KahaneIdentity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Critical Barycentric Identity via Kahane's Cubic Function

This module formalizes Section 3 of Frank–Ivanisvili, combining the
small-phase autocorrelation synthesis theorem (`small_phase_autocorrelation_synthesis`) with
Kahane's lacunary cubic identity (`kahane_cubic_identity`) to establish the critical barycentric
identity (Proposition 3.1) and its Fourier quadratic form
consequence (Corollary 3.2).

## Main declarations

* `Papers.arxiv_2607_25862.critical_barycenter`: Proposition 3.1 (for every $r > 0$, existence
  of an $\ell^1$ sequence $(\Lambda_\ell)$, continuous degree-zero circle maps
  $h_{\ell,\tau} = e^{i\eta_{\ell,\tau}}$ with $\|\eta_{\ell,\tau}\|_{C^{0,1/3}} < r$, and
  $\kappa \neq 0$ whose averaged imaginary autocorrelation equals $\kappa \sin t$).
* `Papers.arxiv_2607_25862.barycenter_multiplier`: Corollary 3.2 (every bounded real odd
  multiplier $s : \mathbb{Z} \to \mathbb{R}$ satisfies
  $\sum_\ell \Lambda_\ell \int_{\mathbb{T}} Q_s(h_{\ell,\tau})\,\frac{d\tau}{2\pi} = \kappa s(1)$).

## Source correspondence

* `Brezis_5.6_V4.tex` (`arXiv:2607.25862`, July 28, 2026):
  * Section 3: Proposition 3.1.
  * Section 3: Corollary 3.2.
  * Section 3.3 (`\label{eq:u-rho-psi}`–`\label{eq:composition-average}`): smooth even cutoff
    $\chi$, periodic cubic $P$, phase composition $\eta_{\ell,\tau}(x) = \theta_\ell(u(x) + \tau)$,
    and Fubini translation-averaging identity.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2607_25862

/-! ### 1. Smooth Even Cutoff and Periodic Cubic Target (Section 3.3) -/

/-- Smooth even bump cutoff $\chi(s) = \mathrm{smoothTransition}(2 - (4s/\pi)^2)$ equal to $1$ on
$[-\pi/4, \pi/4]$ and vanishing for $|s| \ge \pi/2$. -/
private def barycenterCutoff (s : ℝ) : ℝ :=
  Real.smoothTransition (2 - (4 * s / Real.pi) ^ 2)

private lemma contDiff_barycenterCutoff : ContDiff ℝ (⊤ : ℕ∞) barycenterCutoff := by
  unfold barycenterCutoff
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ 2 - (4 * s / Real.pi) ^ 2) :=
    contDiff_const.sub (((contDiff_const.mul contDiff_id).div_const _).pow 2)
  exact Real.smoothTransition.contDiff.comp harg

private lemma barycenterCutoff_even (s : ℝ) : barycenterCutoff (-s) = barycenterCutoff s := by
  dsimp only [barycenterCutoff]
  congr 1
  ring

private lemma barycenterCutoff_eq_one {s : ℝ} (hs : |s| ≤ Real.pi / 4) :
    barycenterCutoff s = 1 := by
  dsimp only [barycenterCutoff]
  refine Real.smoothTransition.one_of_one_le ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : |4 * s / Real.pi| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hpi,
      div_le_one hpi]
    linarith
  have hsq : (4 * s / Real.pi) ^ 2 ≤ 1 := by
    nlinarith [sq_abs (4 * s / Real.pi), abs_nonneg (4 * s / Real.pi)]
  linarith

private lemma barycenterCutoff_eq_zero {s : ℝ} (hs : Real.pi / 2 ≤ |s|) :
    barycenterCutoff s = 0 := by
  dsimp only [barycenterCutoff]
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : 2 ≤ |4 * s / Real.pi| := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hpi,
      le_div_iff₀ hpi]
    linarith
  have hsq : 4 ≤ (4 * s / Real.pi) ^ 2 := by
    nlinarith [sq_abs (4 * s / Real.pi), abs_nonneg (4 * s / Real.pi)]
  linarith

/-- $2\pi$-periodic extension $P(s)$ of $\chi(s) s^3$ from $(-\pi, \pi]$ to $\mathbb{R}$
(`eq:P-cutoff`). -/
private def barycenterTarget (s : ℝ) : ℝ :=
  let t := toIocMod Real.two_pi_pos (-Real.pi) s
  barycenterCutoff t * t ^ 3

private lemma periodic_barycenterTarget : Function.Periodic barycenterTarget (2 * Real.pi) :=
  fun s ↦ by
    dsimp only [barycenterTarget]
    rw [toIocMod_add_right]

private lemma barycenterTarget_eq_self_of_Ioo {s : ℝ} (hs1 : -Real.pi < s) (hs2 : s < Real.pi) :
    barycenterTarget s = barycenterCutoff s * s ^ 3 := by
  dsimp only [barycenterTarget]
  have hmod : toIocMod Real.two_pi_pos (-Real.pi) s = s := by
    refine toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨hs1, ?_⟩
    linarith
  rw [hmod]

private lemma barycenterTarget_eq_zero_of_near_pi {s : ℝ}
    (hs1 : Real.pi / 2 < s) (hs2 : s < 3 * Real.pi / 2) :
    barycenterTarget s = 0 := by
  by_cases hle : s ≤ Real.pi
  · dsimp only [barycenterTarget]
    have hmod : toIocMod Real.two_pi_pos (-Real.pi) s = s := by
      refine toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨by linarith [Real.pi_pos], ?_⟩
      linarith
    rw [hmod, barycenterCutoff_eq_zero (by rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith),
      zero_mul]
  · push Not at hle
    rw [← periodic_barycenterTarget.sub_eq s]
    dsimp only [barycenterTarget]
    have hmod : toIocMod Real.two_pi_pos (-Real.pi) (s - 2 * Real.pi) = s - 2 * Real.pi := by
      refine toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨by linarith, by linarith⟩
    rw [hmod, barycenterCutoff_eq_zero
      (by rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith), zero_mul]

private lemma contDiffAt_barycenterTarget_Ioc {s : ℝ}
    (hs1 : -Real.pi < s) (hs2 : s ≤ Real.pi) :
    ContDiffAt ℝ (⊤ : ℕ∞) barycenterTarget s := by
  by_cases hlt : s < Real.pi
  · have heq : barycenterTarget =ᶠ[𝓝 s] fun x : ℝ ↦ barycenterCutoff x * x ^ 3 := by
      filter_upwards [(Ioo_mem_nhds hs1 hlt)] with x hx
      exact barycenterTarget_eq_self_of_Ioo hx.1 hx.2
    exact ((contDiff_barycenterCutoff.mul (contDiff_id.pow 3)).contDiffAt).congr_of_eventuallyEq heq
  · have heq : barycenterTarget =ᶠ[𝓝 s] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (by linarith [Real.pi_pos] : Real.pi / 2 < s)
        (by linarith [Real.pi_pos] : s < 3 * Real.pi / 2)] with x hx
      exact barycenterTarget_eq_zero_of_near_pi hx.1 hx.2
    exact contDiffAt_const.congr_of_eventuallyEq heq

private lemma contDiff_barycenterTarget : ContDiff ℝ (⊤ : ℕ∞) barycenterTarget := by
  rw [contDiff_iff_contDiffAt]
  intro s
  let k : ℤ := toIocDiv Real.two_pi_pos (-Real.pi) s
  let t : ℝ := toIocMod Real.two_pi_pos (-Real.pi) s
  have ht_mem := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) s
  have hs_eq : s = t + (k : ℝ) * (2 * Real.pi) :=
    (toIocMod_add_toIocDiv_mul Real.two_pi_pos (-Real.pi) s).symm
  have hshift : barycenterTarget = fun x : ℝ ↦ barycenterTarget (x - (k : ℝ) * (2 * Real.pi)) := by
    ext x
    have hp := (periodic_barycenterTarget.int_mul k) (x - (k : ℝ) * (2 * Real.pi))
    rw [sub_add_cancel] at hp
    exact hp
  rw [hshift]
  have hsub : s - (k : ℝ) * (2 * Real.pi) = t := by linarith
  have hcont_t : ContDiffAt ℝ (⊤ : ℕ∞) barycenterTarget t :=
    contDiffAt_barycenterTarget_Ioc ht_mem.1 (by linarith [ht_mem.2])
  rw [← hsub] at hcont_t
  exact hcont_t.comp s (contDiff_id.sub contDiff_const).contDiffAt

private lemma odd_barycenterTarget (s : ℝ) : barycenterTarget (-s) = -barycenterTarget s := by
  let k : ℤ := toIocDiv Real.two_pi_pos (-Real.pi) s
  let t : ℝ := toIocMod Real.two_pi_pos (-Real.pi) s
  have ht_mem := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) s
  have hs_eq : s = t + (k : ℝ) * (2 * Real.pi) :=
    (toIocMod_add_toIocDiv_mul Real.two_pi_pos (-Real.pi) s).symm
  have hp_pos : barycenterTarget s = barycenterTarget t := by
    rw [hs_eq]
    exact (periodic_barycenterTarget.int_mul k) t
  have hp_neg : barycenterTarget (-s) = barycenterTarget (-t) := by
    have hns : -s = -t + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
    rw [hns]
    exact (periodic_barycenterTarget.int_mul (-k)) (-t)
  rw [hp_pos, hp_neg]
  by_cases hlt : t < Real.pi
  · rw [barycenterTarget_eq_self_of_Ioo ht_mem.1 hlt,
      barycenterTarget_eq_self_of_Ioo (by linarith) (by linarith [ht_mem.1]),
      barycenterCutoff_even]
    ring
  · have ht_pi : t = Real.pi := by linarith [ht_mem.2]
    rw [ht_pi]
    have h1 : barycenterTarget Real.pi = 0 :=
      barycenterTarget_eq_zero_of_near_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have h2 : barycenterTarget (-Real.pi) = 0 := by
      have hp := periodic_barycenterTarget (-Real.pi)
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hp
      exact hp.symm.trans h1
    rw [h1, h2, neg_zero]

private lemma deriv_barycenterTarget_zero : deriv barycenterTarget 0 = 0 := by
  have heq : barycenterTarget =ᶠ[𝓝 (0 : ℝ)] fun x : ℝ ↦ x ^ 3 := by
    filter_upwards [Ioo_mem_nhds (by linarith [Real.pi_pos] : -(Real.pi / 4) < 0)
      (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 4)] with x hx
    rw [barycenterTarget_eq_self_of_Ioo (by linarith [hx.1, Real.pi_pos])
        (by linarith [hx.2, Real.pi_pos]),
      barycenterCutoff_eq_one (abs_le.mpr ⟨hx.1.le, hx.2.le⟩), one_mul]
  rw [heq.deriv_eq]
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * (0 : ℝ) ^ 2) 0 := by
    simpa using (hasDerivAt_pow 3 (0 : ℝ))
  rw [hd.deriv]
  ring

private lemma barycenterTarget_eq_cube {s : ℝ} (hs : |s| ≤ Real.pi / 4) :
    barycenterTarget s = s ^ 3 := by
  have habs := abs_le.mp hs
  rw [barycenterTarget_eq_self_of_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    barycenterCutoff_eq_one hs, one_mul]

/-! ### 2. Critical Barycenter Proposition (Proposition 3.1) -/

/-- Helper: Haar integral over $\mathbb{T} = \mathrm{AddCircle}(2\pi)$ of a $2\pi$-periodic
continuous function equals $(2\pi)^{-1} \int_0^{2\pi} g(x)\,dx$. -/
private lemma integral_haarAddCircle_eq_intervalIntegral (g : ℝ → ℝ)
    (hper : Function.Periodic g (2 * Real.pi)) (hcont : Continuous g) :
    (∫ x : Torus, liftPeriodic g hper hcont x ∂AddCircle.haarAddCircle) =
      (2 * Real.pi)⁻¹ * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), g x := by
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (liftPeriodic g hper hcont), zero_add]
  rfl

/-- Proposition 3.1 (`prop:critical-barycenter`, Critical barycenter):
For every $r > 0$, there exist real numbers $(\Lambda_\ell)_{\ell \in \mathbb{N}}$ with
$\sum_{\ell=0}^\infty |\Lambda_\ell| < \infty$, continuous real functions
$\eta_{\ell,\tau} \in C^{0,1/3}(\mathbb{T}; \mathbb{R})$ jointly continuous in $(\tau, x)$ with
$\|\eta_{\ell,\tau}\|_{C^{0,1/3}} < r$, and a nonzero constant $\kappa \neq 0$ such that
$\deg(e^{i\eta_{\ell,\tau}}) = 0$ and
$\sum_{\ell=0}^\infty \Lambda_\ell \int_{\mathbb{T}} B_{e^{i\eta_{\ell,\tau}}}(t)\,
\frac{d\tau}{2\pi} = \kappa \sin t$ for every $t \in \mathbb{R}$. -/
theorem critical_barycenter {r : ℝ} (hr : 0 < r) :
    ∃ (Λ : ℕ → ℝ) (η : ℕ → Torus → HolderSpace (1 / 3 : ℝ≥0)) (κ : ℝ),
      Summable (fun ℓ : ℕ ↦ |Λ ℓ|) ∧
      (∀ ℓ : ℕ, Continuous (fun p : Torus × Torus ↦ η ℓ p.1 p.2)) ∧
      (∀ ℓ : ℕ, ∀ τ : Torus, ‖η ℓ τ‖ < r) ∧
      κ ≠ 0 ∧
      (∀ ℓ : ℕ, ∀ τ : Torus,
        circleDeg ⟨fun x : Torus ↦ Circle.exp (η ℓ τ x), by fun_prop⟩ = 0) ∧
      (∀ t : ℝ,
        HasSum (fun ℓ : ℕ ↦
          Λ ℓ * ∫ τ : Torus,
            imagAutocorrelation
              (fun x : Torus ↦ (Circle.exp (η ℓ τ x) : ℂ)) (t : Torus)
            ∂AddCircle.haarAddCircle)
          (κ * Real.sin t)) := by
  let ρ : ℝ := (Real.pi / 8) / (‖kahaneFun.toBoundedContinuousFunction‖ + 1)
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    positivity
  let u : HolderSpace (1 / 3 : ℝ≥0) := ρ • kahaneFun
  have hu_sup : ‖u.toBoundedContinuousFunction‖ ≤ Real.pi / 8 := by
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro x
    rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
    change ‖(ρ • kahaneFun) x‖ ≤ Real.pi / 8
    rw [TauCeti.HolderSpace.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hρ_pos]
    have hx : |kahaneFun x| ≤ ‖kahaneFun.toBoundedContinuousFunction‖ := by
      simpa [Real.norm_eq_abs, TauCeti.HolderSpace.toBoundedContinuousFunction_apply] using
        kahaneFun.toBoundedContinuousFunction.norm_coe_le_norm x
    calc ρ * |kahaneFun x|
        ≤ ρ * (‖kahaneFun.toBoundedContinuousFunction‖ + 1) := by gcongr; linarith
      _ = Real.pi / 8 := by
          dsimp only [ρ]
          field_simp
  have hu_diff_bound (x y : Torus) : |u x - u y| ≤ Real.pi / 4 := by
    have hx : |u x| ≤ Real.pi / 8 := by
      simpa [Real.norm_eq_abs, TauCeti.HolderSpace.toBoundedContinuousFunction_apply] using
        (u.toBoundedContinuousFunction.norm_coe_le_norm x).trans hu_sup
    have hy : |u y| ≤ Real.pi / 8 := by
      simpa [Real.norm_eq_abs, TauCeti.HolderSpace.toBoundedContinuousFunction_apply] using
        (u.toBoundedContinuousFunction.norm_coe_le_norm y).trans hu_sup
    calc |u x - u y| ≤ |u x| + |u y| := abs_sub _ _
      _ ≤ Real.pi / 8 + Real.pi / 8 := add_le_add hx hy
      _ = Real.pi / 4 := by ring
  let δ : ℝ := r / (2 * (1 + holderSeminorm (1 / 3 : ℝ≥0) u))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hsemi := holderSeminorm_nonneg (1 / 3 : ℝ≥0) u
    positivity
  obtain ⟨Λ, θ, hθ_per, hθ_smooth, hΛ_sum, hθ_c1, hP_syn, _⟩ :=
    small_phase_autocorrelation_synthesis barycenterTarget periodic_barycenterTarget
      contDiff_barycenterTarget odd_barycenterTarget deriv_barycenterTarget_zero hδ_pos
  have hθ_b0 (ℓ : ℕ) (s : ℝ) : |θ ℓ s| ≤ δ := by
    have h := (hθ_c1 ℓ s s).le
    linarith [abs_nonneg (deriv (θ ℓ) s)]
  have hθ_b1 (ℓ : ℕ) (s : ℝ) : |deriv (θ ℓ) s| ≤ δ := by
    have h := (hθ_c1 ℓ s s).le
    linarith [abs_nonneg (θ ℓ s)]
  let τrep (τ : Torus) : ℝ := (QuotientAddGroup.mk'_surjective _ τ).choose
  let η : ℕ → Torus → HolderSpace (1 / 3 : ℝ≥0) := fun ℓ τ ↦
    holderCompPeriodic ((hθ_smooth ℓ).differentiable (by simp)) hδ_pos.le (hθ_b1 ℓ) u (τrep τ)
  have hη_eval (ℓ : ℕ) (τ x : Torus) :
      η ℓ τ x = liftPeriodic (θ ℓ) (hθ_per ℓ) (hθ_smooth ℓ).continuous
        ((u x : Torus) + τ) := by
    dsimp only [η]
    rw [holderCompPeriodic_apply]
    have hτ_eq : (τrep τ : Torus) = τ := (QuotientAddGroup.mk'_surjective _ τ).choose_spec
    have hsum : (((u x + τrep τ : ℝ)) : Torus) = (u x : Torus) + τ := by
      rw [AddCircle.coe_add, hτ_eq]
    rw [← hsum, liftPeriodic_coe]
  refine ⟨Λ, η, ρ ^ 3, hΛ_sum, ?_, ?_, pow_ne_zero 3 hρ_pos.ne', ?_, ?_⟩
  · intro ℓ
    have heq : (fun p : Torus × Torus ↦ η ℓ p.1 p.2) =
        fun p : Torus × Torus ↦
          liftPeriodic (θ ℓ) (hθ_per ℓ) (hθ_smooth ℓ).continuous ((u p.2 : Torus) + p.1) := by
      ext ⟨τ, x⟩
      exact hη_eval ℓ τ x
    rw [heq]
    exact (liftPeriodic (θ ℓ) (hθ_per ℓ) (hθ_smooth ℓ).continuous).continuous.comp
      ((AddCircle.continuous_mk' _).comp (u.continuous.comp continuous_snd) |>.add
        continuous_fst)
  · intro ℓ τ
    have hle := norm_holderCompPeriodic_le ((hθ_smooth ℓ).differentiable (by simp))
      hδ_pos.le hδ_pos.le (hθ_b0 ℓ) (hθ_b1 ℓ) u (τrep τ)
    calc ‖η ℓ τ‖ ≤ δ + δ * holderSeminorm (1 / 3 : ℝ≥0) u := hle
      _ = δ * (1 + holderSeminorm (1 / 3 : ℝ≥0) u) := by ring
      _ = r / 2 := by
          dsimp only [δ]
          have hden : 1 + holderSeminorm (1 / 3 : ℝ≥0) u ≠ 0 := by
            linarith [holderSeminorm_nonneg (1 / 3 : ℝ≥0) u]
          field_simp
      _ < r := by linarith
  · intro ℓ τ
    exact circleDeg_exp_real (holderToCMap (η ℓ τ))
  · intro t
    have havg_eq (ℓ : ℕ) :
        (∫ τ : Torus,
          imagAutocorrelation
            (fun x : Torus ↦ (Circle.exp (η ℓ τ x) : ℂ)) (t : Torus)
          ∂AddCircle.haarAddCircle) =
        ∫ x : Torus,
          imagAutocorrelation
            (circleExpPeriodic (θ ℓ) (hθ_per ℓ) (hθ_smooth ℓ).continuous)
            ((u (x + (t : Torus)) - u x : ℝ) : Torus)
          ∂AddCircle.haarAddCircle := by
      let φℓ := liftPeriodic (θ ℓ) (hθ_per ℓ) (hθ_smooth ℓ).continuous
      let G : Torus × Torus → ℂ := fun p ↦
        (Circle.exp (φℓ ((u (p.2 + (t : Torus)) : Torus) + p.1)) : ℂ) *
          starRingEnd ℂ (Circle.exp (φℓ ((u p.2 : Torus) + p.1)) : ℂ)
      have hG_cont : Continuous G := by
        dsimp only [G]
        fun_prop
      have hG_int : Integrable G (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
        hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hlhs_im :
          (∫ τ : Torus,
            imagAutocorrelation
              (fun x : Torus ↦ (Circle.exp (η ℓ τ x) : ℂ)) (t : Torus)
            ∂AddCircle.haarAddCircle) =
          Complex.imCLM (∫ τ : Torus, ∫ x : Torus, G (τ, x) ∂AddCircle.haarAddCircle
            ∂AddCircle.haarAddCircle) := by
        have hcont_inner : Continuous (fun τ : Torus ↦
            ∫ x : Torus, G (τ, x) ∂AddCircle.haarAddCircle) :=
          continuous_of_dominated (μ := AddCircle.haarAddCircle)
            (fun _ ↦ (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (fun _ ↦ ae_of_all _ fun _ ↦ by
              dsimp only [G]
              rw [norm_mul, Circle.norm_coe, starRingEnd_apply, norm_star, Circle.norm_coe,
                mul_one])
            (integrable_const (1 : ℝ))
            (ae_of_all _ fun x ↦ hG_cont.comp (continuous_id.prodMk continuous_const))
        rw [← Complex.imCLM.integral_comp_comm
          (hcont_inner.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
        dsimp only
        rw [imagAutocorrelation_def, Complex.imCLM_apply]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [G]
        rw [hη_eval ℓ τ (x + (t : Torus)), hη_eval ℓ τ x]
      have hrhs_im :
          (∫ x : Torus,
            imagAutocorrelation
              (circleExpPeriodic (θ ℓ) (hθ_per ℓ) (hθ_smooth ℓ).continuous)
              ((u (x + (t : Torus)) - u x : ℝ) : Torus)
            ∂AddCircle.haarAddCircle) =
          Complex.imCLM (∫ x : Torus, ∫ τ : Torus, G (τ, x) ∂AddCircle.haarAddCircle
            ∂AddCircle.haarAddCircle) := by
        have hcont_inner : Continuous (fun x : Torus ↦
            ∫ τ : Torus, G (τ, x) ∂AddCircle.haarAddCircle) :=
          continuous_of_dominated (μ := AddCircle.haarAddCircle)
            (fun _ ↦ (hG_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
            (fun _ ↦ ae_of_all _ fun _ ↦ by
              dsimp only [G]
              rw [norm_mul, Circle.norm_coe, starRingEnd_apply, norm_star, Circle.norm_coe,
                mul_one])
            (integrable_const (1 : ℝ))
            (ae_of_all _ fun τ ↦ hG_cont.comp (continuous_const.prodMk continuous_id))
        rw [← Complex.imCLM.integral_comp_comm
          (hcont_inner.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [imagAutocorrelation_def, Complex.imCLM_apply]
        congr 1
        have hshift := integral_sub_right_eq_self (μ := AddCircle.haarAddCircle)
          (fun τ : Torus ↦ G (τ, x)) (u x : Torus)
        rw [← hshift]
        refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
        dsimp only [G, φℓ]
        rw [circleExpPeriodic_apply, circleExpPeriodic_apply, add_sub_cancel, AddCircle.coe_sub]
        exact congrArg
          (fun z : Torus ↦ (Circle.exp (φℓ z) : ℂ) * starRingEnd ℂ (Circle.exp (φℓ τ) : ℂ))
          (by abel)
      rw [hlhs_im, hrhs_im, integral_integral_swap hG_int]
    simp_rw [havg_eq]
    have hhasSum_int :
        HasSum (fun ℓ : ℕ ↦
          ∫ x : Torus,
            Λ ℓ * imagAutocorrelation
              (circleExpPeriodic (θ ℓ) (hθ_per ℓ) (hθ_smooth ℓ).continuous)
              ((u (x + (t : Torus)) - u x : ℝ) : Torus)
            ∂AddCircle.haarAddCircle)
          (∫ x : Torus,
            barycenterTarget (u (x + (t : Torus)) - u x)
            ∂AddCircle.haarAddCircle) := by
      refine hasSum_integral_of_dominated_convergence (μ := AddCircle.haarAddCircle)
        (bound := fun ℓ _ ↦ |Λ ℓ|) ?_ ?_ (ae_of_all _ fun _ ↦ hΛ_sum) (integrable_const _) ?_
      · intro ℓ
        exact (continuous_const.mul (Complex.continuous_im.comp
          ((continuous_complexAutocorrelation
            (circleExpCMap (θ ℓ) (hθ_per ℓ) (hθ_smooth ℓ).continuous)).comp
            ((AddCircle.continuous_mk' _).comp
              ((u.continuous.comp (continuous_id.add continuous_const)).sub
                u.continuous))))).aestronglyMeasurable
      · intro ℓ
        refine ae_of_all _ fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        calc |Λ ℓ| * |imagAutocorrelation
                (circleExpPeriodic (θ ℓ) (hθ_per ℓ) (hθ_smooth ℓ).continuous)
                ((u (x + (t : Torus)) - u x : ℝ) : Torus)|
            ≤ |Λ ℓ| * 1 :=
              mul_le_mul_of_nonneg_left
                (abs_imagAutocorrelation_le_one
                  (circleExpCMap (θ ℓ) (hθ_per ℓ)
                    (hθ_smooth ℓ).continuous).continuous.aestronglyMeasurable
                  (norm_circleExpPeriodic (θ ℓ) (hθ_per ℓ) (hθ_smooth ℓ).continuous) _)
                (abs_nonneg _)
          _ = |Λ ℓ| := mul_one _
      · refine ae_of_all _ fun x ↦ ?_
        exact hP_syn (u (x + (t : Torus)) - u x)
    have hpull_lam (ℓ : ℕ) :
        (Λ ℓ * ∫ x : Torus,
          imagAutocorrelation
            (circleExpPeriodic (θ ℓ) (hθ_per ℓ) (hθ_smooth ℓ).continuous)
            ((u (x + (t : Torus)) - u x : ℝ) : Torus)
          ∂AddCircle.haarAddCircle) =
        ∫ x : Torus,
          Λ ℓ * imagAutocorrelation
            (circleExpPeriodic (θ ℓ) (hθ_per ℓ) (hθ_smooth ℓ).continuous)
            ((u (x + (t : Torus)) - u x : ℝ) : Torus)
          ∂AddCircle.haarAddCircle :=
      (integral_const_mul _ _).symm
    simp_rw [hpull_lam]
    have htarget_eq :
        (∫ x : Torus,
          barycenterTarget (u (x + (t : Torus)) - u x)
          ∂AddCircle.haarAddCircle) =
        ρ ^ 3 * Real.sin t := by
      let gCube : ℝ → ℝ := fun y ↦ (ρ * (kahaneReal (y + t) - kahaneReal y)) ^ 3
      have hgCube_per : Function.Periodic gCube (2 * Real.pi) := fun y ↦ by
        dsimp only [gCube]
        have hp1 : kahaneReal (y + 2 * Real.pi + t) = kahaneReal (y + t) := by
          rw [add_right_comm]
          exact periodic_kahaneReal (y + t)
        have hp2 : kahaneReal (y + 2 * Real.pi) = kahaneReal y := periodic_kahaneReal y
        rw [hp1, hp2]
      have hgCube_cont : Continuous gCube := by
        have hc := continuous_kahaneReal
        dsimp only [gCube]
        fun_prop
      have hcube_torus :
          (fun x : Torus ↦ barycenterTarget (u (x + (t : Torus)) - u x)) =
          liftPeriodic gCube hgCube_per hgCube_cont := by
        ext x
        induction x using QuotientAddGroup.induction_on' with
        | H y =>
          rw [liftPeriodic_coe, barycenterTarget_eq_cube (hu_diff_bound _ _)]
          dsimp only [u, gCube]
          rw [← AddCircle.coe_add, TauCeti.HolderSpace.smul_apply,
            TauCeti.HolderSpace.smul_apply, smul_eq_mul, smul_eq_mul,
            kahaneFun_coe, kahaneFun_coe]
          ring
      rw [hcube_torus, integral_haarAddCircle_eq_intervalIntegral]
      have hmul :
          (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi),
            (ρ * (kahaneReal (y + t) - kahaneReal y)) ^ 3) =
          ρ ^ 3 * ∫ y : ℝ in (0 : ℝ)..(2 * Real.pi),
            (kahaneReal (y + t) - kahaneReal y) ^ 3 := by
        have hpt : (fun y : ℝ ↦ (ρ * (kahaneReal (y + t) - kahaneReal y)) ^ 3) =
            fun y : ℝ ↦ ρ ^ 3 * (kahaneReal (y + t) - kahaneReal y) ^ 3 := by
          ext y; ring
        rw [hpt, intervalIntegral.integral_const_mul]
      rw [hmul]
      calc (2 * Real.pi)⁻¹ *
              (ρ ^ 3 * ∫ y : ℝ in (0 : ℝ)..(2 * Real.pi),
                (kahaneReal (y + t) - kahaneReal y) ^ 3)
          = ρ ^ 3 * ((2 * Real.pi)⁻¹ *
              ∫ y : ℝ in (0 : ℝ)..(2 * Real.pi),
                (kahaneReal (y + t) - kahaneReal y) ^ 3) := by ring
        _ = ρ ^ 3 * Real.sin t := by rw [kahane_cubic_identity t]
    rwa [htarget_eq] at hhasSum_int

/-! ### 3. Multiplier Evaluation Corollary (Corollary 3.2) -/

/-- Corollary 3.2 (`cor:barycenter-multiplier`):
Let $(\Lambda_\ell)$, $(\eta_{\ell,\tau})$, and $\kappa \neq 0$ satisfy the conclusion of
Proposition 3.1, and let $h_{\ell,\tau}(x) := e^{i\eta_{\ell,\tau}(x)}$. Then for every bounded
real odd sequence $s : \mathbb{Z} \to \mathbb{R}$,
$\sum_{\ell=0}^\infty \Lambda_\ell \int_{\mathbb{T}}
\mathrm{Re} Q_s(h_{\ell,\tau})\,\frac{d\tau}{2\pi} = \kappa s(1)$. -/
theorem barycenter_multiplier
    {Λ : ℕ → ℝ} {η : ℕ → Torus → HolderSpace (1 / 3 : ℝ≥0)} {κ : ℝ}
    (hΛ_sum : Summable (fun ℓ : ℕ ↦ |Λ ℓ|))
    (hη_cont : ∀ ℓ : ℕ, Continuous (fun p : Torus × Torus ↦ η ℓ p.1 p.2))
    (hbary : ∀ t : ℝ,
      HasSum (fun ℓ : ℕ ↦
        Λ ℓ * ∫ τ : Torus,
          imagAutocorrelation
            (fun x : Torus ↦ (Circle.exp (η ℓ τ x) : ℂ)) (t : Torus)
          ∂AddCircle.haarAddCircle)
        (κ * Real.sin t))
    {s : ℤ → ℝ} (hs_odd : ∀ n : ℤ, s (-n) = -s n)
    {Ms : ℝ} (hs_bdd : ∀ n : ℤ, |s n| ≤ Ms) :
    HasSum (fun ℓ : ℕ ↦
      Λ ℓ * ∫ τ : Torus,
        (quadMultiplier (fun n : ℤ ↦ (s n : ℂ))
          (fun x : Torus ↦ (Circle.exp (η ℓ τ x) : ℂ))).re
        ∂AddCircle.haarAddCircle)
      (κ * s 1) := by
  have hMs0 : 0 ≤ Ms := (abs_nonneg (s 0)).trans (hs_bdd 0)
  let hMap (ℓ : ℕ) (τ : Torus) : C(Torus, ℂ) :=
    ⟨fun x : Torus ↦ (Circle.exp (η ℓ τ x) : ℂ),
      continuous_subtype_val.comp (Circle.exp.continuous.comp (η ℓ τ).continuous)⟩
  have hB_cont (ℓ : ℕ) :
      Continuous (fun p : Torus × ℝ ↦
        imagAutocorrelation (hMap ℓ p.1) (p.2 : Torus)) := by
    let F : (Torus × ℝ) × Torus → ℂ := fun q ↦
      (Circle.exp (η ℓ q.1.1 (q.2 + (q.1.2 : Torus))) : ℂ) *
        starRingEnd ℂ (Circle.exp (η ℓ q.1.1 q.2) : ℂ)
    have hF_cont : Continuous F := by
      dsimp only [F]
      have h1 : Continuous (fun q : (Torus × ℝ) × Torus ↦ η ℓ q.1.1 (q.2 + (q.1.2 : Torus))) :=
        (hη_cont ℓ).comp (continuous_fst.comp continuous_fst |>.prodMk
          (continuous_snd.add ((AddCircle.continuous_mk' _).comp
            (continuous_snd.comp continuous_fst))))
      have h2 : Continuous (fun q : (Torus × ℝ) × Torus ↦ η ℓ q.1.1 q.2) :=
        (hη_cont ℓ).comp (continuous_fst.comp continuous_fst |>.prodMk continuous_snd)
      fun_prop
    have h_int : Continuous (fun p : Torus × ℝ ↦ ∫ x : Torus, F (p, x) ∂AddCircle.haarAddCircle) :=
      continuous_of_dominated (μ := AddCircle.haarAddCircle)
        (fun _ ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun _ ↦ ae_of_all _ fun _ ↦ by
          dsimp only [F]
          rw [norm_mul, Circle.norm_coe, starRingEnd_apply, norm_star, Circle.norm_coe, mul_one])
        (integrable_const (1 : ℝ))
        (ae_of_all _ fun x ↦ hF_cont.comp (continuous_id.prodMk continuous_const))
    have heq : (fun p : Torus × ℝ ↦ imagAutocorrelation (hMap ℓ p.1) (p.2 : Torus)) =
        fun p : Torus × ℝ ↦ (∫ x : Torus, F (p, x) ∂AddCircle.haarAddCircle).im := by
      ext ⟨τ, t⟩
      rw [imagAutocorrelation_def]
      rfl
    rw [heq]
    exact Complex.continuous_im.comp h_int
  have hB_bound (ℓ : ℕ) (τ : Torus) (t : ℝ) :
      |imagAutocorrelation (hMap ℓ τ) (t : Torus)| ≤ 1 :=
    abs_imagAutocorrelation_le_one (hMap ℓ τ).continuous.aestronglyMeasurable
      (fun x ↦ Circle.norm_coe _) (t : Torus)
  have hmode (m : ℕ) :
      HasSum (fun ℓ : ℕ ↦
        Λ ℓ * ∫ τ : Torus,
          (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
            ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)
          ∂AddCircle.haarAddCircle)
        (if m = 0 then κ else 0) := by
    have hinner_eq (ℓ : ℕ) :
        (∫ τ : Torus,
          (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
            ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)
          ∂AddCircle.haarAddCircle) =
        2 * ((2 * Real.pi)⁻¹ * ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
          (∫ τ : Torus, imagAutocorrelation (hMap ℓ τ) (t : Torus) ∂AddCircle.haarAddCircle) *
            Real.sin (((m + 1 : ℕ) : ℝ) * t)) := by
      have h1 :
          (∫ τ : Torus,
            (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
              ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)
            ∂AddCircle.haarAddCircle) =
          ∫ τ : Torus,
            (2 * ((2 * Real.pi)⁻¹ * ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
              imagAutocorrelation (hMap ℓ τ) (t : Torus) *
                Real.sin (((m + 1 : ℕ) : ℝ) * t)))
            ∂AddCircle.haarAddCircle := by
        refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
        exact (two_mul_integral_imagAutocorrelation_mul_sin (hMap ℓ τ) m).symm
      rw [h1, integral_const_mul, integral_const_mul]
      congr 2
      let G : Torus × ℝ → ℝ := fun p ↦
        imagAutocorrelation (hMap ℓ p.1) (p.2 : Torus) * Real.sin (((m + 1 : ℕ) : ℝ) * p.2)
      have hG_cont : Continuous G :=
        (hB_cont ℓ).mul (Real.continuous_sin.comp (continuous_const.mul continuous_snd))
      have hG_int : Integrable G
          (AddCircle.haarAddCircle.prod (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
        refine Integrable.of_bound hG_cont.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        calc |imagAutocorrelation (hMap ℓ p.1) (p.2 : Torus)| *
                |Real.sin (((m + 1 : ℕ) : ℝ) * p.2)|
            ≤ 1 * 1 := mul_le_mul (hB_bound ℓ p.1 p.2) (Real.abs_sin_le_one _)
              (abs_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      have hswap := MeasureTheory.integral_integral_swap (f := fun τ t ↦ G (τ, t)) hG_int
      have h1' :
          (∫ τ : Torus, (∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
            imagAutocorrelation (hMap ℓ τ) (t : Torus) *
              Real.sin (((m + 1 : ℕ) : ℝ) * t))
            ∂AddCircle.haarAddCircle) =
          ∫ τ : Torus, (∫ t : ℝ in Set.Ioc (0 : ℝ) (2 * Real.pi), G (τ, t))
            ∂AddCircle.haarAddCircle := by
        refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
        dsimp only [G]
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
      have h2' :
          (∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
            (∫ τ : Torus, imagAutocorrelation (hMap ℓ τ) (t : Torus)
              ∂AddCircle.haarAddCircle) *
              Real.sin (((m + 1 : ℕ) : ℝ) * t)) =
          ∫ t : ℝ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫ τ : Torus, G (τ, t)
            ∂AddCircle.haarAddCircle := by
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
        dsimp only [G]
        rw [integral_mul_const]
      rw [h1', h2', hswap]
    simp_rw [hinner_eq]
    have hsum_int :
        HasSum (fun ℓ : ℕ ↦
          ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Λ ℓ * ∫ τ : Torus, imagAutocorrelation (hMap ℓ τ) (t : Torus)
              ∂AddCircle.haarAddCircle) *
              Real.sin (((m + 1 : ℕ) : ℝ) * t))
          (∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
            (κ * Real.sin t) * Real.sin (((m + 1 : ℕ) : ℝ) * t)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (bound := fun ℓ _ ↦ |Λ ℓ|) ?_ ?_ (ae_of_all _ fun _ _ ↦ hΛ_sum)
        intervalIntegrable_const (ae_of_all _ fun t _ ↦ ?_)
      · intro ℓ
        have hc : Continuous (fun t : ℝ ↦
            ∫ τ : Torus, imagAutocorrelation (hMap ℓ τ) (t : Torus) ∂AddCircle.haarAddCircle) :=
          continuous_of_dominated (μ := AddCircle.haarAddCircle)
            (fun _ ↦ ((hB_cont ℓ).comp
              (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
            (fun _ ↦ ae_of_all _ fun _ ↦ by
              rw [Real.norm_eq_abs]; exact hB_bound ℓ _ _)
            (integrable_const (1 : ℝ))
            (ae_of_all _ fun τ ↦ (hB_cont ℓ).comp (continuous_const.prodMk continuous_id))
        exact ((continuous_const.mul hc).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
      · intro ℓ
        refine ae_of_all _ fun t _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hint_le :
            |∫ τ : Torus, imagAutocorrelation (hMap ℓ τ) (t : Torus) ∂AddCircle.haarAddCircle| ≤
              1 := by
          calc |∫ τ : Torus, imagAutocorrelation (hMap ℓ τ) (t : Torus) ∂AddCircle.haarAddCircle|
              = ‖∫ τ : Torus, imagAutocorrelation (hMap ℓ τ) (t : Torus)
                  ∂AddCircle.haarAddCircle‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ τ : Torus, ‖imagAutocorrelation (hMap ℓ τ) (t : Torus)‖
                  ∂AddCircle.haarAddCircle := norm_integral_le_integral_norm _
            _ ≤ ∫ _ : Torus, (1 : ℝ) ∂AddCircle.haarAddCircle :=
                  integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                    (integrable_const _) (ae_of_all _ fun τ ↦ by
                      dsimp only; rw [Real.norm_eq_abs]; exact hB_bound ℓ τ t)
            _ = 1 := by simp
        calc |Λ ℓ| *
                |∫ τ : Torus, imagAutocorrelation (hMap ℓ τ) (t : Torus)
                  ∂AddCircle.haarAddCircle| *
                |Real.sin (((m + 1 : ℕ) : ℝ) * t)|
            ≤ |Λ ℓ| * 1 * 1 := by
              gcongr
              exact Real.abs_sin_le_one _
          _ = |Λ ℓ| := by ring
      · exact (hbary t).mul_right _
    have hfactor (ℓ : ℕ) :
        (Λ ℓ * (2 * ((2 * Real.pi)⁻¹ * ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
          (∫ τ : Torus, imagAutocorrelation (hMap ℓ τ) (t : Torus) ∂AddCircle.haarAddCircle) *
            Real.sin (((m + 1 : ℕ) : ℝ) * t)))) =
        2 * ((2 * Real.pi)⁻¹ * ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
          (Λ ℓ * ∫ τ : Torus, imagAutocorrelation (hMap ℓ τ) (t : Torus)
            ∂AddCircle.haarAddCircle) *
            Real.sin (((m + 1 : ℕ) : ℝ) * t)) := by
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
      ring
    simp_rw [hfactor]
    have horth := integral_sin_mul_sin_torus 0 m
    simp only [zero_add, Nat.cast_one, one_mul] at horth
    have hrhs_val :
        2 * ((2 * Real.pi)⁻¹ * ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
          (κ * Real.sin t) * Real.sin (((m + 1 : ℕ) : ℝ) * t)) =
        if m = 0 then κ else 0 := by
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
      calc 2 * ((2 * Real.pi)⁻¹ * (κ * ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
              Real.sin t * Real.sin (((m + 1 : ℕ) : ℝ) * t)))
          = 2 * κ * ((∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
              Real.sin t * Real.sin (((m + 1 : ℕ) : ℝ) * t)) * (2 * Real.pi)⁻¹) := by ring
        _ = 2 * κ * (if 0 = m then (1 / 2 : ℝ) else 0) := by rw [horth]
        _ = if m = 0 then κ else 0 := by
            split_ifs with h1 h2
            · ring
            · omega
            · omega
            · ring
    rw [← hrhs_val]
    exact (hsum_int.mul_left (2 * Real.pi)⁻¹).mul_left 2
  have hQ_eq (ℓ : ℕ) (τ : Torus) :
      (quadMultiplier (fun n : ℤ ↦ (s n : ℂ))
        (fun x : Torus ↦ (Circle.exp (η ℓ τ x) : ℂ))).re =
      ∑' m : ℕ, s (m + 1 : ℕ) *
        (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
          ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2) := by
    have hq := quadMultiplier_real_odd hs_odd hs_bdd (hMap ℓ τ)
    exact congrArg Complex.re hq
  simp_rw [hQ_eq]
  have hfc_cont (ℓ : ℕ) (k : ℤ) :
      Continuous (fun τ : Torus ↦ fourierCoeff (hMap ℓ τ) k) := by
    refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
    refine continuousAt_of_dominated (bound := fun _ ↦ 1) ?_ ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun τ ↦ ?_
      exact ((map_continuous (fourier (-k))).aestronglyMeasurable.mul
        (hMap ℓ τ).continuous.aestronglyMeasurable)
    · refine Eventually.of_forall fun τ ↦ ae_of_all _ fun x ↦ ?_
      rw [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
      exact (Circle.norm_coe _).le
    · refine ae_of_all _ fun x ↦ ?_
      dsimp only [hMap, ContinuousMap.coe_mk]
      simp_rw [smul_eq_mul]
      have hcont_x : Continuous (fun τ : Torus ↦ η ℓ τ x) :=
        (hη_cont ℓ).comp (continuous_id.prodMk continuous_const)
      exact continuousAt_const.mul (continuous_subtype_val.continuousAt.comp
        (Circle.exp.continuous.continuousAt.comp hcont_x.continuousAt))
  have hparseval_unit (ℓ : ℕ) (τ : Torus) :
      ∑' k : ℤ, ‖fourierCoeff (hMap ℓ τ) k‖ ^ 2 = 1 := by
    let hLp : Lp ℂ 2 AddCircle.haarAddCircle :=
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (hMap ℓ τ)
    have hp := tsum_sq_fourierCoeff hLp
    have hfc (k : ℤ) : fourierCoeff hLp k = fourierCoeff (hMap ℓ τ) k :=
      fourierCoeff_toLp (hMap ℓ τ) k
    simp_rw [hfc] at hp
    rw [hp]
    have h1 : (∫ x : Torus, ‖(hMap ℓ τ) x‖ ^ 2 ∂AddCircle.haarAddCircle) = 1 := by
      simp [hMap]
    refine (integral_congr_ae ?_).trans h1
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle (hMap ℓ τ)]
      with x hx
    rw [hx]
  have hparseval_split (ℓ : ℕ) (τ : Torus) :
      (∑' m : ℕ, ‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2) +
        (∑' m : ℕ, ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2) +
        ‖fourierCoeff (hMap ℓ τ) 0‖ ^ 2 = 1 := by
    have hs := summable_norm_sq_fourierCoeff (hMap ℓ τ)
    let f : ℤ → ℝ := fun k ↦ ‖fourierCoeff (hMap ℓ τ) k‖ ^ 2
    have hpos : Summable (fun m : ℕ ↦ f (m + 1 : ℕ)) :=
      hs.comp_injective fun i j hij ↦ by omega
    have hneg : Summable (fun m : ℕ ↦ f (-(m + 1 : ℤ))) :=
      hs.comp_injective fun i j hij ↦ by omega
    have hp : ∑' k : ℤ, f k = 1 := hparseval_unit ℓ τ
    have hnat : HasSum (fun n : ℕ ↦ f (n : ℤ) + f (-(n : ℤ))) (1 + f 0) :=
      (hp ▸ hs.hasSum).nat_add_neg
    have htsum_nat : (∑' n : ℕ, (f (n : ℤ) + f (-(n : ℤ)))) = 1 + f 0 := hnat.tsum_eq
    rw [hnat.summable.tsum_eq_zero_add] at htsum_nat
    have hzero : f ((0 : ℕ) : ℤ) + f (-((0 : ℕ) : ℤ)) = f 0 + f 0 := by simp
    have htail :
        (∑' m : ℕ, (f ((m + 1 : ℕ) : ℤ) + f (-((m + 1 : ℕ) : ℤ)))) =
          (∑' m : ℕ, f (m + 1 : ℕ)) + ∑' m : ℕ, f (-(m + 1 : ℤ)) := by
      rw [← hpos.tsum_add hneg]
      refine tsum_congr fun m ↦ ?_
      push_cast
      rfl
    change (∑' m : ℕ, f (m + 1 : ℕ)) + (∑' m : ℕ, f (-(m + 1 : ℤ))) + f 0 = 1
    linarith
  have hinner_m_sum (ℓ : ℕ) (τ : Torus) :
      Summable (fun m : ℕ ↦
        |s (m + 1 : ℕ) *
          (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
            ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)|) := by
    have hs := summable_norm_sq_fourierCoeff (hMap ℓ τ)
    have hpos : Summable (fun m : ℕ ↦ ‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2) :=
      hs.comp_injective fun i j hij ↦ by omega
    have hneg : Summable (fun m : ℕ ↦ ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2) :=
      hs.comp_injective fun i j hij ↦ by omega
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun m ↦ ?_) ((hpos.add hneg).mul_left Ms)
    rw [abs_mul]
    have hdiff :
        |‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
          ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2| ≤
        ‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 +
          ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2 :=
      (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)])
    exact mul_le_mul (hs_bdd _) hdiff (abs_nonneg _) hMs0
  have hB_sum (ℓ : ℕ) (τ : Torus) :
      Summable (fun m : ℕ ↦
        Ms * (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 +
          ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)) := by
    have hs := summable_norm_sq_fourierCoeff (hMap ℓ τ)
    exact ((hs.comp_injective fun i j hij ↦ by omega).add
      (hs.comp_injective fun i j hij ↦ by omega)).mul_left Ms
  have hB_tsum_eq (ℓ : ℕ) (τ : Torus) :
      (∑' m : ℕ,
        Ms * (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 +
          ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)) =
      Ms * (1 - ‖fourierCoeff (hMap ℓ τ) 0‖ ^ 2) := by
    have hs := summable_norm_sq_fourierCoeff (hMap ℓ τ)
    have hpos : Summable (fun m : ℕ ↦ ‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2) :=
      hs.comp_injective fun i j hij ↦ by omega
    have hneg : Summable (fun m : ℕ ↦ ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2) :=
      hs.comp_injective fun i j hij ↦ by omega
    have hsub :
        (∑' m : ℕ, ‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2) +
          (∑' m : ℕ, ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2) =
        1 - ‖fourierCoeff (hMap ℓ τ) 0‖ ^ 2 := by
      linarith [hparseval_split ℓ τ]
    rw [tsum_mul_left, hpos.tsum_add hneg, hsub]
  have hB_tsum_le (ℓ : ℕ) (τ : Torus) :
      (∑' m : ℕ,
        Ms * (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 +
          ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)) ≤ Ms := by
    rw [hB_tsum_eq ℓ τ]
    have h0 : 0 ≤ ‖fourierCoeff (hMap ℓ τ) 0‖ ^ 2 := sq_nonneg _
    nlinarith
  have hB_tsum_cont (ℓ : ℕ) :
      Continuous (fun τ : Torus ↦
        ∑' m : ℕ,
          Ms * (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 +
            ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)) := by
    simp_rw [hB_tsum_eq ℓ]
    exact continuous_const.mul (continuous_const.sub ((hfc_cont ℓ 0).norm.pow 2))
  have hinner_m_bound (ℓ : ℕ) (τ : Torus) :
      (∑' m : ℕ,
        |s (m + 1 : ℕ) *
          (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
            ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)|) ≤ Ms := by
    calc (∑' m : ℕ,
            |s (m + 1 : ℕ) *
              (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
                ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)|)
        ≤ ∑' m : ℕ,
            Ms * (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 +
              ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2) := by
          refine Summable.tsum_le_tsum (fun m ↦ ?_) (hinner_m_sum ℓ τ) (hB_sum ℓ τ)
          rw [abs_mul]
          have hdiff :
              |‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
                ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2| ≤
              ‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 +
                ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2 :=
            (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)])
          exact mul_le_mul (hs_bdd _) hdiff (abs_nonneg _) hMs0
      _ ≤ Ms := hB_tsum_le ℓ τ
  have hswap_ell (ℓ : ℕ) :
      (∫ τ : Torus,
        (∑' m : ℕ, s (m + 1 : ℕ) *
          (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
            ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2))
        ∂AddCircle.haarAddCircle) =
      ∑' m : ℕ, s (m + 1 : ℕ) *
        (∫ τ : Torus,
          (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
            ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)
          ∂AddCircle.haarAddCircle) := by
    let F : ℕ → Torus → ℝ := fun m τ ↦
      s (m + 1 : ℕ) *
        (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
          ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)
    let B : ℕ → Torus → ℝ := fun m τ ↦
      Ms * (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 +
        ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)
    have hF_cont (m : ℕ) : Continuous (F m) :=
      continuous_const.mul (((hfc_cont ℓ (m + 1 : ℕ)).norm.pow 2).sub
        ((hfc_cont ℓ (-(m + 1 : ℤ))).norm.pow 2))
    have hhs := hasSum_integral_of_dominated_convergence (μ := AddCircle.haarAddCircle)
      (bound := B) (fun m ↦ (hF_cont m).aestronglyMeasurable)
      (fun m ↦ ae_of_all _ fun τ ↦ by
        dsimp only [F, B]
        rw [Real.norm_eq_abs, abs_mul]
        have hdiff :
            |‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
              ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2| ≤
            ‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 +
              ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2 :=
          (abs_sub _ _).trans_eq (by
            rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)])
        exact mul_le_mul (hs_bdd _) hdiff (abs_nonneg _) hMs0)
      (ae_of_all _ (hB_sum ℓ))
      ((hB_tsum_cont ℓ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ fun τ ↦ (hinner_m_sum ℓ τ).of_norm.hasSum)
    have hterm_eq (m : ℕ) :
        (∫ τ : Torus, F m τ ∂AddCircle.haarAddCircle) =
        s (m + 1 : ℕ) *
          (∫ τ : Torus,
            (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
              ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)
            ∂AddCircle.haarAddCircle) := by
      dsimp only [F]
      exact integral_const_mul _ _
    change (∫ τ : Torus, ∑' m : ℕ, F m τ ∂AddCircle.haarAddCircle) = _
    rw [← hhs.tsum_eq]
    exact tsum_congr hterm_eq
  simp_rw [hswap_ell]
  let G : ℕ → ℕ → ℝ := fun ℓ m ↦
    Λ ℓ * (s (m + 1 : ℕ) *
      (∫ τ : Torus,
        (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
          ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)
        ∂AddCircle.haarAddCircle))
  let Fabs : ℕ → ℕ → Torus → ℝ := fun ℓ m τ ↦
    |s (m + 1 : ℕ) *
      (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
        ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)|
  have hFabs_cont (ℓ m : ℕ) : Continuous (Fabs ℓ m) :=
    (continuous_const.mul (((hfc_cont ℓ (m + 1 : ℕ)).norm.pow 2).sub
      ((hfc_cont ℓ (-(m + 1 : ℤ))).norm.pow 2))).abs
  have hFabs_swap (ℓ : ℕ) :
      Summable (fun m : ℕ ↦ ∫ τ : Torus, Fabs ℓ m τ ∂AddCircle.haarAddCircle) ∧
      (∑' m : ℕ, ∫ τ : Torus, Fabs ℓ m τ ∂AddCircle.haarAddCircle) ≤ Ms := by
    let B : ℕ → Torus → ℝ := fun m τ ↦
      Ms * (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 +
        ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)
    have hhs := hasSum_integral_of_dominated_convergence (μ := AddCircle.haarAddCircle)
      (bound := B) (fun m ↦ (hFabs_cont ℓ m).aestronglyMeasurable)
      (fun m ↦ ae_of_all _ fun τ ↦ by
        dsimp only [Fabs, B]
        rw [Real.norm_eq_abs, abs_abs, abs_mul]
        have hdiff :
            |‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
              ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2| ≤
            ‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 +
              ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2 :=
          (abs_sub _ _).trans_eq (by
            rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)])
        exact mul_le_mul (hs_bdd _) hdiff (abs_nonneg _) hMs0)
      (ae_of_all _ (hB_sum ℓ))
      ((hB_tsum_cont ℓ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ fun τ ↦ (hinner_m_sum ℓ τ).hasSum)
    refine ⟨hhs.summable, ?_⟩
    rw [hhs.tsum_eq]
    calc (∫ τ : Torus, ∑' m : ℕ, Fabs ℓ m τ ∂AddCircle.haarAddCircle)
        ≤ ∫ τ : Torus, ∑' m : ℕ, B m τ ∂AddCircle.haarAddCircle := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)
            ((hB_tsum_cont ℓ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (ae_of_all _ fun τ ↦ Summable.tsum_le_tsum (fun m ↦ ?_)
              (hinner_m_sum ℓ τ) (hB_sum ℓ τ))
          dsimp only [Fabs, B]
          rw [abs_mul]
          have hdiff :
              |‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
                ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2| ≤
              ‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 +
                ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2 :=
            (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)])
          exact mul_le_mul (hs_bdd _) hdiff (abs_nonneg _) hMs0
      _ ≤ ∫ _ : Torus, Ms ∂AddCircle.haarAddCircle :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ tsum_nonneg fun m ↦
            mul_nonneg hMs0 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
            (integrable_const _) (ae_of_all _ (hB_tsum_le ℓ))
      _ = Ms := by simp
  have hG_bound (ℓ m : ℕ) : ‖G ℓ m‖ ≤ |Λ ℓ| * ∫ τ : Torus, Fabs ℓ m τ ∂AddCircle.haarAddCircle := by
    dsimp only [G, Fabs]
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |s (m + 1 : ℕ) *
            ∫ τ : Torus,
              (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
                ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)
              ∂AddCircle.haarAddCircle|
        = |∫ τ : Torus,
            s (m + 1 : ℕ) *
              (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
                ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)
            ∂AddCircle.haarAddCircle| := by rw [integral_const_mul]
      _ = ‖∫ τ : Torus,
            s (m + 1 : ℕ) *
              (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
                ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)
            ∂AddCircle.haarAddCircle‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ τ : Torus,
            ‖s (m + 1 : ℕ) *
              (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
                ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)‖
            ∂AddCircle.haarAddCircle := norm_integral_le_integral_norm _
      _ = ∫ τ : Torus,
            |s (m + 1 : ℕ) *
              (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
                ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)|
            ∂AddCircle.haarAddCircle :=
          integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have hG_row_sum (ℓ : ℕ) : Summable (fun m : ℕ ↦ ‖G ℓ m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hG_bound ℓ)
      ((hFabs_swap ℓ).1.mul_left |Λ ℓ|)
  have hG_outer_sum : Summable (fun ℓ : ℕ ↦ ∑' m : ℕ, ‖G ℓ m‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun ℓ ↦ ?_) (hΛ_sum.mul_right Ms)
    calc (∑' m : ℕ, ‖G ℓ m‖)
        ≤ ∑' m : ℕ, |Λ ℓ| * ∫ τ : Torus, Fabs ℓ m τ ∂AddCircle.haarAddCircle :=
          Summable.tsum_le_tsum (hG_bound ℓ) (hG_row_sum ℓ) ((hFabs_swap ℓ).1.mul_left |Λ ℓ|)
      _ = |Λ ℓ| * ∑' m : ℕ, ∫ τ : Torus, Fabs ℓ m τ ∂AddCircle.haarAddCircle := tsum_mul_left
      _ ≤ |Λ ℓ| * Ms := mul_le_mul_of_nonneg_left (hFabs_swap ℓ).2 (abs_nonneg _)
  have hG_summable : Summable (Function.uncurry G) :=
    Summable.of_norm ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨hG_row_sum, hG_outer_sum⟩)
  have hG_comm := hG_summable.tsum_comm
  have hrow_eq (ℓ : ℕ) :
      (Λ ℓ * ∑' m : ℕ, s (m + 1 : ℕ) *
        (∫ τ : Torus,
          (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
            ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)
          ∂AddCircle.haarAddCircle)) =
      ∑' m : ℕ, G ℓ m := by
    dsimp only [G]
    rw [tsum_mul_left]
  have hcol_eq (m : ℕ) :
      (∑' ℓ : ℕ, G ℓ m) = if m = 0 then κ * s 1 else 0 := by
    have h1 : (∑' ℓ : ℕ, G ℓ m) =
        s (m + 1 : ℕ) * ∑' ℓ : ℕ,
          Λ ℓ * ∫ τ : Torus,
            (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
              ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)
            ∂AddCircle.haarAddCircle := by
      have hrew : (fun ℓ : ℕ ↦ G ℓ m) =
          fun ℓ : ℕ ↦ s (m + 1 : ℕ) *
            (Λ ℓ * ∫ τ : Torus,
              (‖fourierCoeff (hMap ℓ τ) (m + 1 : ℕ)‖ ^ 2 -
                ‖fourierCoeff (hMap ℓ τ) (-(m + 1 : ℤ))‖ ^ 2)
              ∂AddCircle.haarAddCircle) := by
        ext ℓ; dsimp only [G]; ring
      rw [hrew, tsum_mul_left]
    rw [h1, (hmode m).tsum_eq]
    split_ifs with hm
    · subst hm; simp [mul_comm]
    · simp
  have htotal : (∑' ℓ : ℕ, ∑' m : ℕ, G ℓ m) = κ * s 1 := by
    rw [← hG_comm]
    simp_rw [hcol_eq, tsum_ite_eq]
  have hG_outer : Summable (fun ℓ : ℕ ↦ ∑' m : ℕ, G ℓ m) := hG_summable.prod
  simp_rw [hrow_eq]
  rw [← htotal]
  exact hG_outer.hasSum

end Papers.arxiv_2607_25862
