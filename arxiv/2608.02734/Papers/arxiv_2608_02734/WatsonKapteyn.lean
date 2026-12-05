module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Pocrnic, Danial Motlagh, "Improved
   constant factors for qubitized Hamiltonian simulation", arXiv:2608.02734,
   https://arxiv.org/abs/2608.02734. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_2608_02734.Bessel

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Debye Steepest-Descent Integral, Positivity, Watson's and Kapteyn's Inequalities

Using the shifted circle integral from `Papers.arxiv_2608_02734.Bessel`, this module deforms
the contour to the Debye steepest-descent path $u(\theta) = \mathrm{arcosh}(\cosh\alpha \cdot
\theta / \sin\theta)$ on $(0, \pi)$ via a rectangle homotopy (Fubini + FTC), establishing:

* `besselJReal_pos`: $J_k(\tau) > 0$ for all integer $k \ge 1$ and $0 < \tau < k$;
* `watson_inequality` (Eq. (25) of `arXiv:2608.02734`, Watson 1922 p. 255):
  $J_k(\tau) \le \frac{\exp(-k \mathrm{arcosh}(k / \tau) + \sqrt{k^2 - \tau^2})}
  {\sqrt{2\pi \sqrt{k^2 - \tau^2}}}$;
* `kapteyn_inequality_exp` and `kapteyn_inequality` (Eq. (5) of `arXiv:2608.02734`):
  $|J_k(\tau)| \le \left(\frac{(\tau/k) e^{\sqrt{1 - (\tau/k)^2}}}
  {1 + \sqrt{1 - (\tau/k)^2}}\right)^k$ for $0 \le \tau \le k$;
* `besselJReal_antitone`: $J_{k+1}(\tau) \le J_k(\tau)$ for $k \ge 1$ and $0 < \tau < k$.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2608_02734

/-- Steepest-descent path coordinate
$u(\theta) := \mathrm{arcosh}(\cosh\alpha \cdot \theta / \sin\theta)$
for $\theta \in (0, \pi)$ and $\alpha > 0$. -/
private noncomputable def debyeU (α θ : ℝ) : ℝ :=
  Real.arcosh (Real.cosh α * (θ / Real.sin θ))

/-- Real steepest-descent exponent $h(\theta) := \tau \sinh(u(\theta)) \cos\theta - k u(\theta)$. -/
private noncomputable def debyeH (k : ℕ) (τ α θ : ℝ) : ℝ :=
  τ * Real.sinh (debyeU α θ) * Real.cos θ - (k : ℝ) * debyeU α θ

/-- Derivative of $u(\theta)$ on $(0, \pi)$. -/
private noncomputable def debyeU' (α θ : ℝ) : ℝ :=
  Real.cosh α * ((Real.sin θ - θ * Real.cos θ) / Real.sin θ ^ 2) /
    Real.sqrt ((Real.cosh α * (θ / Real.sin θ)) ^ 2 - 1)

private theorem ae_ne_pi : ∀ᵐ θ : ℝ ∂volume, θ ≠ π := by
  rw [ae_iff]
  simp

private theorem one_lt_div_sin {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) :
    1 < θ / Real.sin θ := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [one_lt_div hsin_pos]
  exact Real.sin_lt hθ.1

private theorem cosh_lt_debyeArg {α θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) :
    Real.cosh α < Real.cosh α * (θ / Real.sin θ) := by
  have hcosh_pos : 0 < Real.cosh α := Real.cosh_pos α
  nlinarith [one_lt_div_sin hθ]

private theorem one_lt_cosh_of_pos {α : ℝ} (hα : 0 < α) : 1 < Real.cosh α := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hpos : 0 < Real.exp α := Real.exp_pos α
  have hne1 : Real.exp α ≠ 1 := fun h =>
    hα.ne' (Real.exp_injective (h.trans Real.exp_zero.symm))
  have hsq : 0 < (Real.exp α - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne1)
  field_simp
  nlinarith

private theorem one_lt_debyeArg {α θ : ℝ} (hα : 0 < α) (hθ : θ ∈ Ioo (0 : ℝ) π) :
    1 < Real.cosh α * (θ / Real.sin θ) :=
  lt_trans (one_lt_cosh_of_pos hα) (cosh_lt_debyeArg hθ)

private theorem alpha_lt_debyeU {α θ : ℝ} (hα : 0 < α) (hθ : θ ∈ Ioo (0 : ℝ) π) :
    α < debyeU α θ := by
  unfold debyeU
  conv_lhs => rw [← Real.arcosh_cosh hα.le]
  exact (Real.arcosh_lt_arcosh (Real.cosh_pos α)
    (lt_trans zero_lt_one (one_lt_debyeArg hα hθ))).mpr (cosh_lt_debyeArg hθ)

private theorem cosh_debyeU {α θ : ℝ} (hα : 0 < α) (hθ : θ ∈ Ioo (0 : ℝ) π) :
    Real.cosh (debyeU α θ) = Real.cosh α * (θ / Real.sin θ) :=
  Real.cosh_arcosh (one_lt_debyeArg hα hθ).le

private theorem sinh_debyeU {α θ : ℝ} (hα : 0 < α) (hθ : θ ∈ Ioo (0 : ℝ) π) :
    Real.sinh (debyeU α θ) = Real.sqrt ((Real.cosh α * (θ / Real.sin θ)) ^ 2 - 1) :=
  Real.sinh_arcosh (one_lt_debyeArg hα hθ).le

private theorem hasDerivAt_debyeU {α θ : ℝ} (hα : 0 < α) (hθ : θ ∈ Ioo (0 : ℝ) π) :
    HasDerivAt (debyeU α) (debyeU' α θ) θ := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hq : HasDerivAt (fun t => Real.cosh α * (t / Real.sin t))
      (Real.cosh α * ((1 * Real.sin θ - θ * Real.cos θ) / Real.sin θ ^ 2)) θ :=
    ((hasDerivAt_id θ).div (Real.hasDerivAt_sin θ) hsin_pos.ne').const_mul (Real.cosh α)
  have hcomp := (Real.hasDerivAt_arcosh (one_lt_debyeArg hα hθ)).comp θ hq
  refine hcomp.congr_deriv ?_
  unfold debyeU'
  ring

private theorem hasDerivAt_debyeH {k : ℕ} {τ α θ : ℝ} (hα : 0 < α)
    (hcosh : τ * Real.cosh α = k) (hθ : θ ∈ Ioo (0 : ℝ) π) :
    HasDerivAt (debyeH k τ α)
      (-τ * Real.sinh (debyeU α θ) * Real.sin θ * (1 + debyeU' α θ ^ 2)) θ := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hu := hasDerivAt_debyeU hα hθ
  have hsinh_u : HasDerivAt (fun t => Real.sinh (debyeU α t))
      (Real.cosh (debyeU α θ) * debyeU' α θ) θ :=
    (Real.hasDerivAt_sinh (debyeU α θ)).comp θ hu
  have h1 : HasDerivAt (fun t => τ * Real.sinh (debyeU α t) * Real.cos t)
      ((τ * (Real.cosh (debyeU α θ) * debyeU' α θ)) * Real.cos θ +
        (τ * Real.sinh (debyeU α θ)) * (-Real.sin θ)) θ :=
    (hsinh_u.const_mul τ).mul (Real.hasDerivAt_cos θ)
  have h2 : HasDerivAt (fun t => (k : ℝ) * debyeU α t) ((k : ℝ) * debyeU' α θ) θ :=
    hu.const_mul (k : ℝ)
  have hsub := h1.sub h2
  refine hsub.congr_deriv ?_
  have hsinh_eq : Real.sinh (debyeU α θ) =
      Real.sqrt ((Real.cosh α * (θ / Real.sin θ)) ^ 2 - 1) := sinh_debyeU hα hθ
  have hsinh_pos : 0 < Real.sinh (debyeU α θ) :=
    Real.sinh_pos_iff.mpr (lt_trans hα (alpha_lt_debyeU hα hθ))
  have hsqrt_ne : Real.sqrt ((Real.cosh α * (θ / Real.sin θ)) ^ 2 - 1) ≠ 0 := by
    rw [← hsinh_eq]; exact hsinh_pos.ne'
  have hkey : τ * Real.sinh (debyeU α θ) * Real.sin θ * debyeU' α θ =
      (k : ℝ) - τ * Real.cosh (debyeU α θ) * Real.cos θ := by
    rw [debyeU', hsinh_eq, cosh_debyeU hα hθ]
    have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
    have hcancel : ∀ S : ℝ, S ≠ 0 →
        τ * S * Real.sin θ *
          (Real.cosh α * ((Real.sin θ - θ * Real.cos θ) / Real.sin θ ^ 2) / S) =
        (k : ℝ) - τ * (Real.cosh α * (θ / Real.sin θ)) * Real.cos θ := by
      intro S hS
      field_simp [hS, hsin_ne]
      rw [← hcosh]
      ring
    exact hcancel _ hsqrt_ne
  have hkey' : τ * Real.cosh (debyeU α θ) * Real.cos θ - (k : ℝ) =
      -(τ * Real.sinh (debyeU α θ) * Real.sin θ * debyeU' α θ) := by linarith
  calc
    τ * (Real.cosh (debyeU α θ) * debyeU' α θ) * Real.cos θ +
        τ * Real.sinh (debyeU α θ) * -Real.sin θ - (k : ℝ) * debyeU' α θ
        = (τ * Real.cosh (debyeU α θ) * Real.cos θ - (k : ℝ)) * debyeU' α θ -
            τ * Real.sinh (debyeU α θ) * Real.sin θ := by ring
    _ = -(τ * Real.sinh (debyeU α θ) * Real.sin θ * debyeU' α θ) * debyeU' α θ -
          τ * Real.sinh (debyeU α θ) * Real.sin θ := by rw [hkey']
    _ = -τ * Real.sinh (debyeU α θ) * Real.sin θ * (1 + debyeU' α θ ^ 2) := by ring

private theorem sinh_debyeU_mul_sin_ge {α θ : ℝ} (hα : 0 < α) (hθ : θ ∈ Ioo (0 : ℝ) π) :
    Real.sinh α * θ ≤ Real.sinh (debyeU α θ) * Real.sin θ := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsinh_pos : 0 < Real.sinh (debyeU α θ) :=
    Real.sinh_pos_iff.mpr (lt_trans hα (alpha_lt_debyeU hα hθ))
  have hsinh_α_pos : 0 < Real.sinh α := Real.sinh_pos_iff.mpr hα
  have hsq : (Real.sinh α * θ) ^ 2 ≤ (Real.sinh (debyeU α θ) * Real.sin θ) ^ 2 := by
    have hcs1 : Real.sinh (debyeU α θ) ^ 2 = Real.cosh (debyeU α θ) ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (debyeU α θ)]
    have hcs2 : Real.cosh α ^ 2 - Real.sinh α ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq α
    have hcosh_u : Real.cosh (debyeU α θ) * Real.sin θ = Real.cosh α * θ := by
      rw [cosh_debyeU hα hθ]
      field_simp [hsin_pos.ne']
    have hsin_lt : Real.sin θ < θ := Real.sin_lt hθ.1
    have hsin_sq : Real.sin θ ^ 2 ≤ θ ^ 2 := by nlinarith
    calc
      (Real.sinh (debyeU α θ) * Real.sin θ) ^ 2
          = Real.sinh (debyeU α θ) ^ 2 * Real.sin θ ^ 2 := by ring
      _ = (Real.cosh (debyeU α θ) ^ 2 - 1) * Real.sin θ ^ 2 := by rw [hcs1]
      _ = (Real.cosh (debyeU α θ) * Real.sin θ) ^ 2 - Real.sin θ ^ 2 := by ring
      _ = (Real.cosh α * θ) ^ 2 - Real.sin θ ^ 2 := by rw [hcosh_u]
      _ = Real.sinh α ^ 2 * θ ^ 2 + (θ ^ 2 - Real.sin θ ^ 2) := by
            nlinarith [hcs2]
      _ ≥ (Real.sinh α * θ) ^ 2 := by nlinarith [hsin_sq]
  exact le_of_sq_le_sq hsq (by positivity)

private theorem tendsto_debyeU_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (debyeU α) (𝓝[>] (0 : ℝ)) (𝓝 α) := by
  have hsin_div : Tendsto (fun θ : ℝ => Real.sin θ / θ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have h1 := hd.tendsto_slope_zero_right
    refine h1.congr' (eventually_nhdsWithin_of_forall fun θ (_ : 0 < θ) => ?_)
    simp [div_eq_inv_mul]
  have hdiv_sin : Tendsto (fun θ : ℝ => θ / Real.sin θ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hinv := hsin_div.inv₀ one_ne_zero
    simp only [inv_one] at hinv
    refine hinv.congr' (eventually_nhdsWithin_of_forall fun θ _ => ?_)
    simp [inv_div]
  have harg : Tendsto (fun θ : ℝ => Real.cosh α * (θ / Real.sin θ))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.cosh α)) := by
    simpa [mul_one] using hdiv_sin.const_mul (Real.cosh α)
  have hcont : ContinuousAt Real.arcosh (Real.cosh α) :=
    Real.continuousOn_arcosh.continuousAt (Ici_mem_nhds (one_lt_cosh_of_pos hα))
  have hcomp := hcont.tendsto.comp harg
  rw [Real.arcosh_cosh hα.le] at hcomp
  exact hcomp

private theorem debyeH_le_quadratic {k : ℕ} {τ α θ : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (hcosh : τ * Real.cosh α = k) (hθ : θ ∈ Ioo (0 : ℝ) π) :
    debyeH k τ α θ ≤ (τ * Real.sinh α - (k : ℝ) * α) - (1 / 2) * (τ * Real.sinh α) * θ ^ 2 := by
  let D : ℝ → ℝ := fun t => debyeH k τ α t + (1 / 2) * (τ * Real.sinh α) * t ^ 2
  have hD_deriv : ∀ t ∈ Ioo (0 : ℝ) π,
      HasDerivAt D
        (-τ * Real.sinh (debyeU α t) * Real.sin t * (1 + debyeU' α t ^ 2) +
          τ * Real.sinh α * t) t := by
    intro t ht
    have h1 := hasDerivAt_debyeH hα hcosh ht
    have h2 : HasDerivAt (fun s : ℝ => (1 / 2) * (τ * Real.sinh α) * s ^ 2)
        (τ * Real.sinh α * t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul ((1 / 2) * (τ * Real.sinh α))) using 1
      ring
    exact h1.add h2
  have hD_anti : AntitoneOn D (Ioo (0 : ℝ) π) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 π) ?_ ?_ ?_
    · exact fun t ht => (hD_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht =>
        (hD_deriv t (by simpa [interior_Ioo] using ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      simp only [interior_Ioo] at ht
      rw [(hD_deriv t ht).deriv]
      have hge := sinh_debyeU_mul_sin_ge hα ht
      have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
      have hsinh_pos : 0 < Real.sinh (debyeU α t) :=
        Real.sinh_pos_iff.mpr (lt_trans hα (alpha_lt_debyeU hα ht))
      have hsq : 0 ≤ debyeU' α t ^ 2 := sq_nonneg _
      have hterm : 0 ≤ τ * Real.sinh (debyeU α t) * Real.sin t * debyeU' α t ^ 2 := by positivity
      nlinarith
  have hD_lim : Tendsto D (𝓝[>] (0 : ℝ)) (𝓝 (τ * Real.sinh α - (k : ℝ) * α)) := by
    have hu := tendsto_debyeU_zero hα
    have hcos : Tendsto Real.cos (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsinh : Tendsto (fun t => Real.sinh (debyeU α t)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.sinh α)) :=
      (Real.continuous_sinh.tendsto α).comp hu
    have hquad : Tendsto (fun t : ℝ => (1 / 2) * (τ * Real.sinh α) * t ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => (1 / 2) * (τ * Real.sinh α) * t ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using ((continuous_id.pow 2).const_mul ((1 / 2) * (τ * Real.sinh α))).tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    have hH : Tendsto (debyeH k τ α) (𝓝[>] (0 : ℝ)) (𝓝 (τ * Real.sinh α - (k : ℝ) * α)) := by
      have h := (((hsinh.const_mul τ).mul hcos).sub (hu.const_mul (k : ℝ)))
      rw [mul_one] at h
      exact h
    simpa [D, add_zero] using hH.add hquad
  have hle : D θ ≤ τ * Real.sinh α - (k : ℝ) * α := by
    refine ge_of_tendsto hD_lim ?_
    filter_upwards [Ioo_mem_nhdsGT hθ.1] with t ht
    exact hD_anti ⟨ht.1, lt_trans ht.2 hθ.2⟩ hθ ht.2.le
  dsimp only [D] at hle
  linarith

private noncomputable def debyePhase (k : ℕ) (τ : ℝ) (z : ℂ) : ℂ :=
  (τ : ℂ) * Complex.sinh z - (k : ℂ) * z

private noncomputable def debyePhase' (k : ℕ) (τ : ℝ) (z : ℂ) : ℂ :=
  (τ : ℂ) * Complex.cosh z - (k : ℂ)

private theorem hasDerivAt_debyePhase (k : ℕ) (τ : ℝ) (z : ℂ) :
    HasDerivAt (debyePhase k τ) (debyePhase' k τ z) z := by
  have h1 := (Complex.hasDerivAt_sinh z).const_mul (τ : ℂ)
  have h2 : HasDerivAt (fun y : ℂ => (k : ℂ) * y) (k : ℂ) z :=
    ((hasDerivAt_id z).const_mul (k : ℂ)).congr_deriv (mul_one _)
  exact h1.sub h2

private noncomputable def debyeW (α t θ : ℝ) : ℂ :=
  (((1 - t) * α + t * debyeU α θ : ℝ) : ℂ) + (θ : ℂ) * Complex.I

private noncomputable def debyeF (k : ℕ) (τ α t θ : ℝ) : ℂ :=
  Complex.exp (debyePhase k τ (debyeW α t θ)) *
    (debyePhase' k τ (debyeW α t θ) * ((debyeU α θ - α : ℝ) : ℂ) *
        ((t * debyeU' α θ : ℝ) + Complex.I) + (debyeU' α θ : ℂ))

private theorem hasDerivAt_debye_theta {k : ℕ} {τ α t θ : ℝ} (hα : 0 < α)
    (hθ : θ ∈ Ioo (0 : ℝ) π) :
    HasDerivAt (fun s => Complex.exp (debyePhase k τ (debyeW α t s)) *
        ((debyeU α s - α : ℝ) : ℂ)) (debyeF k τ α t θ) θ := by
  have hu := hasDerivAt_debyeU hα hθ
  have hw_re : HasDerivAt (fun s => (1 - t) * α + t * debyeU α s) (t * debyeU' α θ) θ :=
    (hu.const_mul t).const_add ((1 - t) * α)
  have h1 := hw_re.ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I θ :=
    ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).congr_deriv (one_mul _)
  have hw : HasDerivAt (fun s => debyeW α t s) (((t * debyeU' α θ : ℝ) : ℂ) + Complex.I) θ :=
    h1.add h2
  have hfw : HasDerivAt (fun s => debyePhase k τ (debyeW α t s))
      (debyePhase' k τ (debyeW α t θ) * (((t * debyeU' α θ : ℝ) : ℂ) + Complex.I)) θ :=
    (hasDerivAt_debyePhase k τ (debyeW α t θ)).comp θ hw
  have hexp : HasDerivAt (fun s => Complex.exp (debyePhase k τ (debyeW α t s)))
      (Complex.exp (debyePhase k τ (debyeW α t θ)) *
        (debyePhase' k τ (debyeW α t θ) * (((t * debyeU' α θ : ℝ) : ℂ) + Complex.I))) θ :=
    hfw.cexp
  have hdiff : HasDerivAt (fun s => ((debyeU α s - α : ℝ) : ℂ)) (debyeU' α θ : ℂ) θ :=
    (hu.sub_const α).ofReal_comp
  refine (hexp.mul hdiff).congr_deriv ?_
  unfold debyeF
  ring

private theorem hasDerivAt_debye_t (k : ℕ) (τ α t θ : ℝ) :
    HasDerivAt (fun s => Complex.exp (debyePhase k τ (debyeW α s θ)) *
        (((s * debyeU' α θ : ℝ) : ℂ) + Complex.I)) (debyeF k τ α t θ) t := by
  have h1 : HasDerivAt (fun s => (1 - s) * α) (-α) t := by
    have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (zero_sub 1)
    exact (ha.mul_const α).congr_deriv (neg_one_mul α)
  have h2 : HasDerivAt (fun s => s * debyeU α θ) (debyeU α θ) t :=
    ((hasDerivAt_id t).mul_const (debyeU α θ)).congr_deriv (one_mul _)
  have hw_re : HasDerivAt (fun s => (1 - s) * α + s * debyeU α θ) (debyeU α θ - α) t :=
    (h1.add h2).congr_deriv (by ring)
  have hw : HasDerivAt (fun s => debyeW α s θ) ((debyeU α θ - α : ℝ) : ℂ) t :=
    hw_re.ofReal_comp.add_const ((θ : ℂ) * Complex.I)
  have hfw : HasDerivAt (fun s => debyePhase k τ (debyeW α s θ))
      (debyePhase' k τ (debyeW α t θ) * ((debyeU α θ - α : ℝ) : ℂ)) t := by
    have h1 := ((Complex.hasDerivAt_sinh (debyeW α t θ)).complexToReal_fderiv.comp_hasDerivAt t
      hw).const_mul (τ : ℂ)
    have h2 := hw.const_mul (k : ℂ)
    refine (h1.sub h2).congr_deriv ?_
    simp only [debyePhase', smul_apply, one_apply_eq_self, smul_eq_mul]
    ring
  have hexp : HasDerivAt (fun s => Complex.exp (debyePhase k τ (debyeW α s θ)))
      (Complex.exp (debyePhase k τ (debyeW α t θ)) *
        (debyePhase' k τ (debyeW α t θ) * ((debyeU α θ - α : ℝ) : ℂ))) t :=
    hfw.cexp
  have hlin : HasDerivAt (fun s => ((s * debyeU' α θ : ℝ) : ℂ) + Complex.I)
      (debyeU' α θ : ℂ) t :=
    (((hasDerivAt_id t).mul_const (debyeU' α θ)).congr_deriv (one_mul _)).ofReal_comp.add_const
      Complex.I
  refine (hexp.mul hlin).congr_deriv ?_
  unfold debyeF
  ring

private theorem continuousOn_debyeU {α ε δ : ℝ} (hα : 0 < α) (hε : 0 < ε) (hδ : 0 < δ) :
    ContinuousOn (debyeU α) (Icc ε (π - δ)) :=
  fun θ hθ => (hasDerivAt_debyeU hα ⟨lt_of_lt_of_le hε hθ.1,
    lt_of_le_of_lt hθ.2 (by linarith)⟩).continuousAt.continuousWithinAt

private theorem continuousOn_debyeU' {α ε δ : ℝ} (hα : 0 < α) (hε : 0 < ε) (hδ : 0 < δ) :
    ContinuousOn (debyeU' α) (Icc ε (π - δ)) := by
  intro θ hθ
  have hθ' : θ ∈ Ioo (0 : ℝ) π :=
    ⟨lt_of_lt_of_le hε hθ.1, lt_of_le_of_lt hθ.2 (by linarith)⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2
  have harg_gt : 1 < Real.cosh α * (θ / Real.sin θ) := one_lt_debyeArg hα hθ'
  have hsqrt_pos : 0 < Real.sqrt ((Real.cosh α * (θ / Real.sin θ)) ^ 2 - 1) :=
    Real.sqrt_pos.mpr (by nlinarith)
  have hcont : ContinuousAt (debyeU' α) θ := by
    unfold debyeU'
    refine ContinuousAt.div ?_ ?_ hsqrt_pos.ne'
    · refine ContinuousAt.mul continuousAt_const ?_
      refine ContinuousAt.div ?_ (Real.continuous_sin.continuousAt.pow 2)
        (pow_ne_zero 2 hsin_pos.ne')
      exact Real.continuous_sin.continuousAt.sub
        (continuousAt_id.mul Real.continuous_cos.continuousAt)
    · refine Real.continuous_sqrt.continuousAt.comp ?_
      refine ContinuousAt.sub ?_ continuousAt_const
      refine ContinuousAt.pow ?_ 2
      exact continuousAt_const.mul
        (continuousAt_id.div Real.continuous_sin.continuousAt hsin_pos.ne')
  exact hcont.continuousWithinAt

private theorem continuousOn_debyeF {k : ℕ} {τ α ε δ : ℝ} (hα : 0 < α) (hε : 0 < ε) (hδ : 0 < δ) :
    ContinuousOn (Function.uncurry (debyeF k τ α)) (Icc (0 : ℝ) 1 ×ˢ Icc ε (π - δ)) := by
  have hu_cont := continuousOn_debyeU hα hε hδ
  have hu'_cont := continuousOn_debyeU' hα hε hδ
  have hw_cont :
      ContinuousOn (fun p : ℝ × ℝ => debyeW α p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc ε (π - δ)) := by
    dsimp only [debyeW]
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1) * α + p.1 * debyeU α p.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc ε (π - δ)) := by
      refine ContinuousOn.add ?_ ?_
      · exact ((continuous_const.sub continuous_fst).mul continuous_const).continuousOn
      · exact continuous_fst.continuousOn.mul
          (hu_cont.comp continuous_snd.continuousOn (fun p hp => hp.2))
    exact (Complex.continuous_ofReal.comp_continuousOn h1).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).continuousOn
  have hu_prod :
      ContinuousOn (fun p : ℝ × ℝ => debyeU α p.2) (Icc (0 : ℝ) 1 ×ˢ Icc ε (π - δ)) :=
    hu_cont.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hu'_prod :
      ContinuousOn (fun p : ℝ × ℝ => debyeU' α p.2) (Icc (0 : ℝ) 1 ×ˢ Icc ε (π - δ)) :=
    hu'_cont.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hf_cont : Continuous (debyePhase k τ) := by
    change Continuous (fun z : ℂ => (τ : ℂ) * Complex.sinh z - (k : ℂ) * z)
    fun_prop
  have hf'_cont : Continuous (debyePhase' k τ) := by
    change Continuous (fun z : ℂ => (τ : ℂ) * Complex.cosh z - (k : ℂ))
    fun_prop
  refine (Complex.continuous_exp.comp_continuousOn (hf_cont.comp_continuousOn hw_cont)).mul ?_
  refine ContinuousOn.add ?_ (Complex.continuous_ofReal.comp_continuousOn hu'_prod)
  refine ContinuousOn.mul ?_ ?_
  · exact (hf'_cont.comp_continuousOn hw_cont).mul
      (Complex.continuous_ofReal.comp_continuousOn (hu_prod.sub continuousOn_const))
  · exact (Complex.continuous_ofReal.comp_continuousOn
      (continuous_fst.continuousOn.mul hu'_prod)).add continuousOn_const

private theorem debye_homotopy_comb {k : ℕ} {τ α ε δ : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hδ : 0 < δ) (hεδ : ε < π - δ) :
    (∫ θ in ε..(π - δ), Complex.exp (debyePhase k τ (debyeW α 1 θ)) *
        ((debyeU' α θ : ℂ) + Complex.I)) -
      (∫ θ in ε..(π - δ), Complex.exp (debyePhase k τ (debyeW α 0 θ)) * Complex.I) =
      (∫ t in (0 : ℝ)..1, Complex.exp (debyePhase k τ (debyeW α t (π - δ))) *
          ((debyeU α (π - δ) - α : ℝ) : ℂ)) -
        (∫ t in (0 : ℝ)..1, Complex.exp (debyePhase k τ (debyeW α t ε)) *
          ((debyeU α ε - α : ℝ) : ℂ)) := by
  have hsub_Ioo : Icc ε (π - δ) ⊆ Ioo (0 : ℝ) π := fun θ hθ =>
    ⟨lt_of_lt_of_le hε hθ.1, lt_of_le_of_lt hθ.2 (by linarith)⟩
  have hu_cont := continuousOn_debyeU hα hε hδ
  have hu'_cont := continuousOn_debyeU' hα hε hδ
  have hF_cont := continuousOn_debyeF (k := k) (τ := τ) hα hε hδ
  have hF_int : Integrable (Function.uncurry (debyeF k τ α))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc ε (π - δ)))) := by
    rw [Measure.prod_restrict]
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc ε (π - δ)) := isCompact_Icc.prod isCompact_Icc
    exact (hF_cont.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hswap_ii : ∫ t in (0 : ℝ)..1, ∫ θ in ε..(π - δ), debyeF k τ α t θ =
      ∫ θ in ε..(π - δ), ∫ t in (0 : ℝ)..1, debyeF k τ α t θ := by
    simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
      intervalIntegral.integral_of_le hεδ.le]
    exact hswap
  have hinner_θ : ∀ t ∈ Icc (0 : ℝ) 1,
      ∫ θ in ε..(π - δ), debyeF k τ α t θ =
        Complex.exp (debyePhase k τ (debyeW α t (π - δ))) * ((debyeU α (π - δ) - α : ℝ) : ℂ) -
          Complex.exp (debyePhase k τ (debyeW α t ε)) * ((debyeU α ε - α : ℝ) : ℂ) := by
    intro t ht
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ => Complex.exp (debyePhase k τ (debyeW α t θ)) *
        ((debyeU α θ - α : ℝ) : ℂ)) ?_ ?_
    · intro θ hθ
      rw [uIcc_of_le hεδ.le] at hθ
      exact hasDerivAt_debye_theta hα (hsub_Ioo hθ)
    · have hpair : ContinuousOn (fun θ : ℝ => (t, θ)) (Icc ε (π - δ)) :=
        (continuous_const.prodMk continuous_id).continuousOn
      have hcomp := hF_cont.comp hpair (fun θ hθ => ⟨ht, hθ⟩)
      exact (hcomp.congr fun _ _ => rfl).intervalIntegrable_of_Icc hεδ.le
  have hinner_t : ∀ θ ∈ Icc ε (π - δ),
      ∫ t in (0 : ℝ)..1, debyeF k τ α t θ =
        Complex.exp (debyePhase k τ (debyeW α 1 θ)) * ((debyeU' α θ : ℂ) + Complex.I) -
          Complex.exp (debyePhase k τ (debyeW α 0 θ)) * Complex.I := by
    intro θ hθ
    have h01 : (0 : ℝ) ≤ 1 := by norm_num
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Complex.exp (debyePhase k τ (debyeW α t θ)) *
        (((t * debyeU' α θ : ℝ) : ℂ) + Complex.I)) ?_ ?_).trans ?_
    · intro t _
      exact hasDerivAt_debye_t k τ α t θ
    · have hpair : ContinuousOn (fun t : ℝ => (t, θ)) (Icc (0 : ℝ) 1) :=
        (continuous_id.prodMk continuous_const).continuousOn
      have hcomp := hF_cont.comp hpair (fun t ht => ⟨ht, hθ⟩)
      exact (hcomp.congr fun _ _ => rfl).intervalIntegrable_of_Icc h01
    · simp only [one_mul, zero_mul, Complex.ofReal_zero, zero_add]
  have hLHS_eq : ∫ θ in ε..(π - δ), ∫ t in (0 : ℝ)..1, debyeF k τ α t θ =
      (∫ θ in ε..(π - δ), Complex.exp (debyePhase k τ (debyeW α 1 θ)) *
          ((debyeU' α θ : ℂ) + Complex.I)) -
        (∫ θ in ε..(π - δ), Complex.exp (debyePhase k τ (debyeW α 0 θ)) * Complex.I) := by
    have hcongr : ∫ θ in ε..(π - δ), ∫ t in (0 : ℝ)..1, debyeF k τ α t θ =
        ∫ θ in ε..(π - δ), (Complex.exp (debyePhase k τ (debyeW α 1 θ)) *
            ((debyeU' α θ : ℂ) + Complex.I) -
          Complex.exp (debyePhase k τ (debyeW α 0 θ)) * Complex.I) :=
      intervalIntegral.integral_congr fun θ hθ => by
        rw [uIcc_of_le hεδ.le] at hθ
        exact hinner_t θ hθ
    rw [hcongr]
    have hcont1 :
        ContinuousOn (fun θ => Complex.exp (debyePhase k τ (debyeW α 1 θ)) *
            ((debyeU' α θ : ℂ) + Complex.I)) (Icc ε (π - δ)) := by
      have hw1 : ContinuousOn (fun θ => debyeW α 1 θ) (Icc ε (π - δ)) := by
        have heq : (fun θ => debyeW α 1 θ) = fun θ => (debyeU α θ : ℂ) + (θ : ℂ) * Complex.I := by
          funext θ; dsimp only [debyeW]; simp
        rw [heq]
        exact (Complex.continuous_ofReal.comp_continuousOn hu_cont).add
          (Complex.continuous_ofReal.mul continuous_const).continuousOn
      have hf_cont : Continuous (debyePhase k τ) := by
        change Continuous (fun z : ℂ => (τ : ℂ) * Complex.sinh z - (k : ℂ) * z)
        fun_prop
      exact (Complex.continuous_exp.comp_continuousOn (hf_cont.comp_continuousOn hw1)).mul
        ((Complex.continuous_ofReal.comp_continuousOn hu'_cont).add continuousOn_const)
    have hcont0 :
        ContinuousOn (fun θ => Complex.exp (debyePhase k τ (debyeW α 0 θ)) * Complex.I)
          (Icc ε (π - δ)) := by
      have : Continuous (fun θ => Complex.exp (debyePhase k τ (debyeW α 0 θ)) * Complex.I) := by
        dsimp only [debyePhase, debyeW]
        simp only [sub_zero, one_mul, zero_mul, add_zero]
        fun_prop
      exact this.continuousOn
    exact intervalIntegral.integral_sub
      (hcont1.intervalIntegrable_of_Icc hεδ.le) (hcont0.intervalIntegrable_of_Icc hεδ.le)
  have hRHS_eq : ∫ t in (0 : ℝ)..1, ∫ θ in ε..(π - δ), debyeF k τ α t θ =
      (∫ t in (0 : ℝ)..1, Complex.exp (debyePhase k τ (debyeW α t (π - δ))) *
          ((debyeU α (π - δ) - α : ℝ) : ℂ)) -
        (∫ t in (0 : ℝ)..1, Complex.exp (debyePhase k τ (debyeW α t ε)) *
          ((debyeU α ε - α : ℝ) : ℂ)) := by
    have h01 : (0 : ℝ) ≤ 1 := by norm_num
    have hcongr : ∫ t in (0 : ℝ)..1, ∫ θ in ε..(π - δ), debyeF k τ α t θ =
        ∫ t in (0 : ℝ)..1, (Complex.exp (debyePhase k τ (debyeW α t (π - δ))) *
            ((debyeU α (π - δ) - α : ℝ) : ℂ) -
          Complex.exp (debyePhase k τ (debyeW α t ε)) * ((debyeU α ε - α : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le h01] at ht
        exact hinner_θ t ht
    rw [hcongr]
    have hca : Continuous (fun t =>
        Complex.exp (debyePhase k τ (debyeW α t (π - δ))) * ((debyeU α (π - δ) - α : ℝ) : ℂ)) := by
      dsimp only [debyePhase, debyeW]; fun_prop
    have hcb : Continuous (fun t =>
        Complex.exp (debyePhase k τ (debyeW α t ε)) * ((debyeU α ε - α : ℝ) : ℂ)) := by
      dsimp only [debyePhase, debyeW]; fun_prop
    exact intervalIntegral.integral_sub (hca.intervalIntegrable 0 1) (hcb.intervalIntegrable 0 1)
  rw [← hLHS_eq, ← hRHS_eq, hswap_ii]

/-- Steepest-descent homotopy identity on a compact subrectangle $[\varepsilon, \pi - \delta]$. -/
private theorem debye_homotopy_step {k : ℕ} {τ α ε δ : ℝ} (hα : 0 < α)
    (hcosh : τ * Real.cosh α = k) (hε : 0 < ε) (hδ : 0 < δ) (hεδ : ε < π - δ) :
    (∫ θ in ε..(π - δ), Real.exp (debyeH k τ α θ)) -
      (∫ θ in ε..(π - δ),
        Complex.exp ((τ : ℂ) * Complex.sinh ((α : ℂ) + (θ : ℂ) * Complex.I) -
          (k : ℂ) * ((α : ℂ) + (θ : ℂ) * Complex.I))).re =
      (∫ t in (0 : ℝ)..1,
        (Complex.exp ((τ : ℂ) * Complex.sinh (((1 - t) * α + t * debyeU α (π - δ) : ℝ) +
            ((π - δ : ℝ) : ℂ) * Complex.I) -
          (k : ℂ) * ((((1 - t) * α + t * debyeU α (π - δ) : ℝ) : ℂ) +
            ((π - δ : ℝ) : ℂ) * Complex.I)) *
          ((debyeU α (π - δ) - α : ℝ) : ℂ)).im) -
      (∫ t in (0 : ℝ)..1,
        (Complex.exp ((τ : ℂ) * Complex.sinh (((1 - t) * α + t * debyeU α ε : ℝ) +
            (ε : ℂ) * Complex.I) -
          (k : ℂ) * ((((1 - t) * α + t * debyeU α ε : ℝ) : ℂ) +
            (ε : ℂ) * Complex.I)) *
          ((debyeU α ε - α : ℝ) : ℂ)).im) := by
  let f : ℂ → ℂ := debyePhase k τ
  let w : ℝ → ℝ → ℂ := debyeW α
  have hsub_Ioo : Icc ε (π - δ) ⊆ Ioo (0 : ℝ) π := fun θ hθ =>
    ⟨lt_of_lt_of_le hε hθ.1, lt_of_le_of_lt hθ.2 (by linarith)⟩
  have hu_cont := continuousOn_debyeU hα hε hδ
  have hu'_cont := continuousOn_debyeU' hα hε hδ
  have hcomb : (∫ θ in ε..(π - δ), Complex.exp (f (w 1 θ)) * ((debyeU' α θ : ℂ) + Complex.I)) -
      (∫ θ in ε..(π - δ), Complex.exp (f (w 0 θ)) * Complex.I) =
      (∫ t in (0 : ℝ)..1, Complex.exp (f (w t (π - δ))) * ((debyeU α (π - δ) - α : ℝ) : ℂ)) -
        (∫ t in (0 : ℝ)..1, Complex.exp (f (w t ε)) * ((debyeU α ε - α : ℝ) : ℂ)) :=
    debye_homotopy_comb hα hε hδ hεδ
  have him := congrArg Complex.im hcomb
  have him1 :
      (∫ θ in ε..(π - δ), Complex.exp (f (w 1 θ)) * ((debyeU' α θ : ℂ) + Complex.I)).im =
        ∫ θ in ε..(π - δ), Real.exp (debyeH k τ α θ) := by
    have hcont1 :
        ContinuousOn (fun θ => Complex.exp (f (w 1 θ)) * ((debyeU' α θ : ℂ) + Complex.I))
          (Icc ε (π - δ)) := by
      have hw1 : ContinuousOn (fun θ => w 1 θ) (Icc ε (π - δ)) := by
        have heq : (fun θ => w 1 θ) = fun θ => (debyeU α θ : ℂ) + (θ : ℂ) * Complex.I := by
          funext θ; dsimp only [w, debyeW]; simp
        rw [heq]
        exact (Complex.continuous_ofReal.comp_continuousOn hu_cont).add
          (Complex.continuous_ofReal.mul continuous_const).continuousOn
      have hf_cont : Continuous f := by
        change Continuous (fun z : ℂ => (τ : ℂ) * Complex.sinh z - (k : ℂ) * z)
        fun_prop
      exact (Complex.continuous_exp.comp_continuousOn (hf_cont.comp_continuousOn hw1)).mul
        ((Complex.continuous_ofReal.comp_continuousOn hu'_cont).add continuousOn_const)
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm
      (hcont1.intervalIntegrable_of_Icc hεδ.le)]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le hεδ.le] at hθ
    have hθ' := hsub_Ioo hθ
    have hfw1 : f (w 1 θ) = (debyeH k τ α θ : ℂ) := by
      dsimp only [f, w, debyePhase, debyeW, debyeH]
      simp only [sub_self, zero_mul, one_mul, zero_add]
      have hsinh_c : Complex.sinh ((debyeU α θ : ℂ) + (θ : ℂ) * Complex.I) =
          ((Real.sinh (debyeU α θ) * Real.cos θ : ℝ) : ℂ) +
            ((Real.cosh (debyeU α θ) * Real.sin θ : ℝ) : ℂ) * Complex.I := by
        rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
          ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.ofReal_mul, Complex.ofReal_mul]
        ring
      rw [hsinh_c]
      have him0 : τ * (Real.cosh (debyeU α θ) * Real.sin θ) - (k : ℝ) * θ = 0 := by
        have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2).ne'
        rw [cosh_debyeU hα hθ']
        field_simp [hsin_ne]
        rw [hcosh]
        ring
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one,
          Complex.natCast_re, Complex.natCast_im]
        ring
      · simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one,
          Complex.natCast_re, Complex.natCast_im, zero_mul]
        linarith
    rw [hfw1, ← Complex.ofReal_exp]
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero, zero_add]
  have him2 : (∫ θ in ε..(π - δ), Complex.exp (f (w 0 θ)) * Complex.I).im =
      (∫ θ in ε..(π - δ),
        Complex.exp ((τ : ℂ) * Complex.sinh ((α : ℂ) + (θ : ℂ) * Complex.I) -
          (k : ℂ) * ((α : ℂ) + (θ : ℂ) * Complex.I))).re := by
    have hmul : ∫ θ in ε..(π - δ), Complex.exp (f (w 0 θ)) * Complex.I =
        (∫ θ in ε..(π - δ), Complex.exp (f (w 0 θ))) * Complex.I :=
      intervalIntegral.integral_mul_const Complex.I _
    rw [hmul, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [f, w, debyePhase, debyeW]
  have him3 : (∫ t in (0 : ℝ)..1,
      Complex.exp (f (w t (π - δ))) * ((debyeU α (π - δ) - α : ℝ) : ℂ)).im =
      ∫ t in (0 : ℝ)..1,
        (Complex.exp (f (w t (π - δ))) * ((debyeU α (π - δ) - α : ℝ) : ℂ)).im := by
    have hc : Continuous (fun t =>
        Complex.exp (f (w t (π - δ))) * ((debyeU α (π - δ) - α : ℝ) : ℂ)) := by
      dsimp only [f, w, debyePhase, debyeW]; fun_prop
    simpa [Complex.imCLM_apply] using
      (Complex.imCLM.intervalIntegral_comp_comm (hc.intervalIntegrable 0 1)).symm
  have him4 : (∫ t in (0 : ℝ)..1,
      Complex.exp (f (w t ε)) * ((debyeU α ε - α : ℝ) : ℂ)).im =
      ∫ t in (0 : ℝ)..1,
        (Complex.exp (f (w t ε)) * ((debyeU α ε - α : ℝ) : ℂ)).im := by
    have hc : Continuous (fun t =>
        Complex.exp (f (w t ε)) * ((debyeU α ε - α : ℝ) : ℂ)) := by
      dsimp only [f, w, debyePhase, debyeW]; fun_prop
    simpa [Complex.imCLM_apply] using
      (Complex.imCLM.intervalIntegral_comp_comm (hc.intervalIntegrable 0 1)).symm
  simp only [Complex.sub_im] at him
  rw [him1, him2, him3, him4] at him
  exact him

private theorem arcosh_div_params {k : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτk : τ < k) :
    let α : ℝ := Real.arcosh ((k : ℝ) / τ)
    0 < α ∧ τ * Real.cosh α = k ∧ τ * Real.sinh α = Real.sqrt ((k : ℝ) ^ 2 - τ ^ 2) := by
  intro α
  have hktau_gt : 1 < (k : ℝ) / τ := (one_lt_div hτ).mpr hτk
  refine ⟨Real.arcosh_pos hktau_gt, ?_, ?_⟩
  · rw [Real.cosh_arcosh hktau_gt.le]
    field_simp [hτ.ne']
  · rw [Real.sinh_arcosh hktau_gt.le]
    have hpos : 0 ≤ (k : ℝ) ^ 2 - τ ^ 2 := by nlinarith
    have hdiv : ((k : ℝ) / τ) ^ 2 - 1 = ((k : ℝ) ^ 2 - τ ^ 2) / τ ^ 2 := by
      field_simp [hτ.ne']
    rw [hdiv, Real.sqrt_div hpos, Real.sqrt_sq hτ.le]
    field_simp [hτ.ne']

private theorem integrableOn_exp_debyeH {k : ℕ} {τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (hcosh : τ * Real.cosh α = k) :
    IntegrableOn (fun θ => Real.exp (debyeH k τ α θ)) (Ioc (0 : ℝ) π) volume := by
  have hcontOn : ContinuousOn (fun θ => Real.exp (debyeH k τ α θ)) (Ioo (0 : ℝ) π) :=
    fun θ hθ => ((hasDerivAt_debyeH hα hcosh hθ).exp).continuousAt.continuousWithinAt
  have hae : AEStronglyMeasurable (fun θ => Real.exp (debyeH k τ α θ))
      (volume.restrict (Ioc (0 : ℝ) π)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hcontOn.aestronglyMeasurable measurableSet_Ioo
  refine Integrable.mono' (integrableOn_const (C := Real.exp (τ * Real.sinh α - (k : ℝ) * α))
    (hs := measure_Ioc_lt_top.ne)) hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae ae_ne_pi] with θ hθ hne
  have hθ' : θ ∈ Ioo (0 : ℝ) π := ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hq := debyeH_le_quadratic hτ hα hcosh hθ'
  have hsinh_pos : 0 < Real.sinh α := Real.sinh_pos_iff.mpr hα
  have hnonneg : 0 ≤ (1 / 2) * (τ * Real.sinh α) * θ ^ 2 := by positivity
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Debye steepest-descent real integral representation of $J_k(\tau)$**:
for every integer $k \ge 1$ and $0 < \tau < k$, letting $\alpha = \mathrm{arcosh}(k / \tau)$,
$J_k(\tau) = \frac{1}{\pi} \int_0^\pi
\exp(\tau \sinh(u(\theta)) \cos\theta - k u(\theta))\,d\theta$. -/
private theorem besselJReal_eq_debyeIntegral {k : ℕ} {τ : ℝ} (hk : 1 ≤ k) (hτ : 0 < τ)
    (hτk : τ < k) :
    besselJReal k τ =
      π⁻¹ * ∫ θ in (0 : ℝ)..π, Real.exp (debyeH k τ (Real.arcosh ((k : ℝ) / τ)) θ) := by
  set α : ℝ := Real.arcosh ((k : ℝ) / τ)
  obtain ⟨(hα : 0 < α), (hcosh : τ * Real.cosh α = k), _⟩ := arcosh_div_params hτ hτk
  set H0 : ℝ := τ * Real.sinh α - (k : ℝ) * α
  have hH_le : ∀ θ ∈ Ioo (0 : ℝ) π, debyeH k τ α θ ≤ H0 := by
    intro θ hθ
    have hq := debyeH_le_quadratic hτ hα hcosh hθ
    have hsinh_pos : 0 < Real.sinh α := Real.sinh_pos_iff.mpr hα
    have hnonneg : 0 ≤ (1 / 2) * (τ * Real.sinh α) * θ ^ 2 := by positivity
    linarith
  have hexpH_int : IntegrableOn (fun θ => Real.exp (debyeH k τ α θ)) (Ioc (0 : ℝ) π) volume :=
    integrableOn_exp_debyeH hτ hα hcosh
  have hstep_delta : ∀ δ ∈ Ioo (0 : ℝ) (π / 4),
      (∫ θ in (0 : ℝ)..(π - δ), Real.exp (debyeH k τ α θ)) -
        (∫ θ in (0 : ℝ)..(π - δ),
          Complex.exp ((τ : ℂ) * Complex.sinh ((α : ℂ) + (θ : ℂ) * Complex.I) -
            (k : ℂ) * ((α : ℂ) + (θ : ℂ) * Complex.I))).re =
        ∫ x in α..(debyeU α (π - δ)),
          (Complex.exp ((τ : ℂ) * Complex.sinh ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I) -
            (k : ℂ) * ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I))).im := by
    intro δ hδ
    have hpd_pos : 0 < π - δ := by linarith [hδ.2, Real.pi_pos]
    have hlim1 : Tendsto (fun ε : ℝ => ∫ θ in ε..(π - δ), Real.exp (debyeH k τ α θ))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ θ in (0 : ℝ)..(π - δ), Real.exp (debyeH k τ α θ))) := by
      have hint_sub : IntegrableOn (fun θ => Real.exp (debyeH k τ α θ)) (Ioc (0 : ℝ) (π - δ)) :=
        hexpH_int.mono_set (Ioc_subset_Ioc_right (by linarith [hδ.1]))
      have h1 := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (μ := volume) (a := (0 : ℝ)) (b := π - δ) (l := 𝓝[>] (0 : ℝ))
        (F := fun ε θ => Set.indicator (Ioc ε (π - δ)) (fun t => Real.exp (debyeH k τ α t)) θ)
        (f := fun t => Real.exp (debyeH k τ α t))
        (bound := fun _ => Real.exp H0)
        (by
          filter_upwards [Ioo_mem_nhdsGT hpd_pos] with ε _
          have hmeas : AEStronglyMeasurable (fun t => Real.exp (debyeH k τ α t))
              (volume.restrict (uIoc 0 (π - δ))) := by
            rw [uIoc_of_le hpd_pos.le]
            exact hint_sub.aestronglyMeasurable
          exact hmeas.indicator measurableSet_Ioc)
        (by
          filter_upwards [Ioo_mem_nhdsGT hpd_pos] with ε _
          filter_upwards [ae_ne_pi] with θ _ hθ
          rw [uIoc_of_le hpd_pos.le] at hθ
          by_cases hm : θ ∈ Ioc ε (π - δ)
          · rw [Set.indicator_of_mem hm, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr (hH_le θ ⟨hθ.1, by linarith [hθ.2, hδ.1]⟩)
          · rw [Set.indicator_of_notMem hm, norm_zero]
            exact (Real.exp_pos _).le)
        intervalIntegrable_const
        (by
          filter_upwards with θ hθ
          rw [uIoc_of_le hpd_pos.le] at hθ
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hθ.1] with ε hε
          exact (Set.indicator_of_mem (show θ ∈ Ioc ε (π - δ) from ⟨hε.2, hθ.2⟩)
            (fun t => Real.exp (debyeH k τ α t))).symm)
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hpd_pos] with ε hε
      rw [intervalIntegral.integral_of_le hpd_pos.le, intervalIntegral.integral_of_le hε.2.le,
        MeasureTheory.integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        Ioc_inter_Ioc, max_eq_left hε.1.le, min_self]
    have hlim2 : Tendsto (fun ε : ℝ =>
        (∫ θ in ε..(π - δ),
          Complex.exp ((τ : ℂ) * Complex.sinh ((α : ℂ) + (θ : ℂ) * Complex.I) -
            (k : ℂ) * ((α : ℂ) + (θ : ℂ) * Complex.I))).re)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ θ in (0 : ℝ)..(π - δ),
          Complex.exp ((τ : ℂ) * Complex.sinh ((α : ℂ) + (θ : ℂ) * Complex.I) -
            (k : ℂ) * ((α : ℂ) + (θ : ℂ) * Complex.I))).re) := by
      let g : ℝ → ℂ := fun θ =>
        Complex.exp ((τ : ℂ) * Complex.sinh ((α : ℂ) + (θ : ℂ) * Complex.I) -
          (k : ℂ) * ((α : ℂ) + (θ : ℂ) * Complex.I))
      have hg_cont : Continuous g := by fun_prop
      have hcont_int : Continuous (fun ε : ℝ => ∫ θ in ε..(π - δ), g θ) :=
        (intervalIntegral.continuous_primitive (μ := volume)
          (fun a b => hg_cont.intervalIntegrable a b) (π - δ)).neg.congr
          fun ε => by rw [intervalIntegral.integral_symm (μ := volume)]; simp
      exact ((Complex.continuous_re.comp hcont_int).tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim_eps : Tendsto (fun ε : ℝ =>
        ∫ t in (0 : ℝ)..1,
          (Complex.exp ((τ : ℂ) * Complex.sinh (((1 - t) * α + t * debyeU α ε : ℝ) +
              (ε : ℂ) * Complex.I) -
            (k : ℂ) * ((((1 - t) * α + t * debyeU α ε : ℝ) : ℂ) +
              (ε : ℂ) * Complex.I)) *
            ((debyeU α ε - α : ℝ) : ℂ)).im)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hu_lim := tendsto_debyeU_zero hα
      have hu_sub : Tendsto (fun ε : ℝ => |debyeU α ε - α|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hsub0 : Tendsto (fun ε : ℝ => debyeU α ε - α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa [sub_self] using hu_lim.sub_const α
        have habs := (continuous_abs.tendsto (0 : ℝ)).comp hsub0
        rw [abs_zero] at habs
        exact habs
      have hu_bdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), debyeU α ε ≤ α + 1 := by
        filter_upwards [hu_lim.eventually (Iio_mem_nhds (by linarith : α < α + 1))] with ε hε
        exact hε.le
      set M : ℝ := Real.exp (τ * Real.sinh (α + 1) + (k : ℝ) * (α + 1))
      refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using hu_sub.const_mul M)
      filter_upwards [Ioo_mem_nhdsGT hpd_pos, hu_bdd] with ε hε hε_ub
      have hε_Ioo : ε ∈ Ioo (0 : ℝ) π := ⟨hε.1, by linarith [hε.2, hδ.1]⟩
      have hu_ge : α ≤ debyeU α ε := (alpha_lt_debyeU hα hε_Ioo).le
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖(Complex.exp ((τ : ℂ) * Complex.sinh (((1 - t) * α + t * debyeU α ε : ℝ) +
              (ε : ℂ) * Complex.I) -
            (k : ℂ) * ((((1 - t) * α + t * debyeU α ε : ℝ) : ℂ) +
              (ε : ℂ) * Complex.I)) *
            ((debyeU α ε - α : ℝ) : ℂ)).im‖ ≤ M * |debyeU α ε - α| := by
        intro t ht
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        set x : ℝ := (1 - t) * α + t * debyeU α ε
        have hx_lo : 0 ≤ x := by nlinarith [ht.1, ht.2]
        have hx_hi : x ≤ α + 1 := by nlinarith [ht.1, ht.2]
        have him_le : ‖(Complex.exp ((τ : ℂ) * Complex.sinh ((x : ℂ) + (ε : ℂ) * Complex.I) -
            (k : ℂ) * ((x : ℂ) + (ε : ℂ) * Complex.I)) *
            ((debyeU α ε - α : ℝ) : ℂ)).im‖ ≤
            ‖Complex.exp ((τ : ℂ) * Complex.sinh ((x : ℂ) + (ε : ℂ) * Complex.I) -
              (k : ℂ) * ((x : ℂ) + (ε : ℂ) * Complex.I))‖ * |debyeU α ε - α| := by
          calc
            ‖(_ * ((debyeU α ε - α : ℝ) : ℂ)).im‖
                ≤ ‖_ * ((debyeU α ε - α : ℝ) : ℂ)‖ := Complex.abs_im_le_norm _
            _ = ‖_‖ * ‖((debyeU α ε - α : ℝ) : ℂ)‖ := norm_mul _ _
            _ = ‖_‖ * |debyeU α ε - α| := by rw [Complex.norm_real, Real.norm_eq_abs]
        refine le_trans him_le ?_
        gcongr
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre : ((τ : ℂ) * Complex.sinh ((x : ℂ) + (ε : ℂ) * Complex.I) -
            (k : ℂ) * ((x : ℂ) + (ε : ℂ) * Complex.I)).re =
            τ * Real.sinh x * Real.cos ε - (k : ℝ) * x := by
          rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
            ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
            ← Complex.ofReal_sin]
          simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
            mul_zero, zero_mul, sub_zero, add_zero, mul_one]
          ring
        rw [hre]
        have hsinh_mono : Real.sinh x ≤ Real.sinh (α + 1) := Real.sinh_le_sinh.mpr hx_hi
        have hsinh_nn : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx_lo
        have hcos_le : Real.cos ε ≤ 1 := Real.cos_le_one ε
        have hkx : (0 : ℝ) ≤ (k : ℝ) * x := by positivity
        have h1 : τ * Real.sinh x * Real.cos ε ≤ τ * Real.sinh (α + 1) := by
          have ha : Real.sinh x * Real.cos ε ≤ Real.sinh x := by nlinarith
          nlinarith
        have h2 : (0 : ℝ) ≤ (k : ℝ) * (α + 1) := by positivity
        linarith
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) hbd
      simpa [Real.norm_eq_abs] using h1
    have hcov : ∫ t in (0 : ℝ)..1,
        (Complex.exp ((τ : ℂ) * Complex.sinh (((1 - t) * α + t * debyeU α (π - δ) : ℝ) +
            ((π - δ : ℝ) : ℂ) * Complex.I) -
          (k : ℂ) * ((((1 - t) * α + t * debyeU α (π - δ) : ℝ) : ℂ) +
            ((π - δ : ℝ) : ℂ) * Complex.I)) *
          ((debyeU α (π - δ) - α : ℝ) : ℂ)).im =
        ∫ x in α..(debyeU α (π - δ)),
          (Complex.exp ((τ : ℂ) * Complex.sinh ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I) -
            (k : ℂ) * ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I))).im := by
      let ψ : ℝ → ℝ := fun x =>
        (Complex.exp ((τ : ℂ) * Complex.sinh ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I) -
          (k : ℂ) * ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I))).im
      have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
        (f := ψ) (c := debyeU α (π - δ) - α)
        (show debyeU α (π - δ) - α ≠ 0 from
          sub_ne_zero.mpr (alpha_lt_debyeU hα ⟨hpd_pos, by linarith [hδ.1]⟩).ne') α
      have hsmul : (debyeU α (π - δ) - α) * ∫ t in (0 : ℝ)..1, ψ ((debyeU α (π - δ) - α) * t + α) =
          ∫ x in α..(debyeU α (π - δ)), ψ x := by
        have h1 : (debyeU α (π - δ) - α) * 0 + α = α := by ring
        have h2 : (debyeU α (π - δ) - α) * 1 + α = debyeU α (π - δ) := by ring
        rw [h1, h2] at hsub
        rw [hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀
          (sub_ne_zero.mpr (alpha_lt_debyeU hα ⟨hpd_pos, by linarith [hδ.1]⟩).ne'), one_mul]
      rw [← hsmul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [ψ]
      have hx_eq : (1 - t) * α + t * debyeU α (π - δ) = (debyeU α (π - δ) - α) * t + α := by ring
      rw [hx_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, mul_comm]
    have heq_ev : (fun ε : ℝ =>
        (∫ θ in ε..(π - δ), Real.exp (debyeH k τ α θ)) -
          (∫ θ in ε..(π - δ),
            Complex.exp ((τ : ℂ) * Complex.sinh ((α : ℂ) + (θ : ℂ) * Complex.I) -
              (k : ℂ) * ((α : ℂ) + (θ : ℂ) * Complex.I))).re) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε : ℝ =>
          (∫ x in α..(debyeU α (π - δ)),
            (Complex.exp ((τ : ℂ) * Complex.sinh ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I) -
              (k : ℂ) * ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I))).im) -
          (∫ t in (0 : ℝ)..1,
            (Complex.exp ((τ : ℂ) * Complex.sinh (((1 - t) * α + t * debyeU α ε : ℝ) +
                (ε : ℂ) * Complex.I) -
              (k : ℂ) * ((((1 - t) * α + t * debyeU α ε : ℝ) : ℂ) +
                (ε : ℂ) * Complex.I)) *
              ((debyeU α ε - α : ℝ) : ℂ)).im)) := by
      filter_upwards [Ioo_mem_nhdsGT hpd_pos] with ε hε
      rw [← hcov]
      exact debye_homotopy_step hα hcosh hε.1 hδ.1 hε.2
    have hlim_rhs : Tendsto (fun ε : ℝ =>
        (∫ x in α..(debyeU α (π - δ)),
          (Complex.exp ((τ : ℂ) * Complex.sinh ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I) -
            (k : ℂ) * ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I))).im) -
        (∫ t in (0 : ℝ)..1,
          (Complex.exp ((τ : ℂ) * Complex.sinh (((1 - t) * α + t * debyeU α ε : ℝ) +
              (ε : ℂ) * Complex.I) -
            (k : ℂ) * ((((1 - t) * α + t * debyeU α ε : ℝ) : ℂ) +
              (ε : ℂ) * Complex.I)) *
            ((debyeU α ε - α : ℝ) : ℂ)).im))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((∫ x in α..(debyeU α (π - δ)),
          (Complex.exp ((τ : ℂ) * Complex.sinh ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I) -
            (k : ℂ) * ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I))).im) - 0)) :=
      tendsto_const_nhds.sub hlim_eps
    rw [sub_zero] at hlim_rhs
    exact tendsto_nhds_unique (hlim1.sub hlim2) (hlim_rhs.congr' heq_ev.symm)
  have hlim_d1 : Tendsto (fun δ : ℝ => ∫ θ in (0 : ℝ)..(π - δ), Real.exp (debyeH k τ α θ))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ θ in (0 : ℝ)..π, Real.exp (debyeH k τ α θ))) := by
    have h1 := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := (0 : ℝ)) (b := π) (l := 𝓝[>] (0 : ℝ))
      (F := fun δ θ => Set.indicator (Ioc 0 (π - δ)) (fun t => Real.exp (debyeH k τ α t)) θ)
      (f := fun t => Real.exp (debyeH k τ α t))
      (bound := fun _ => Real.exp H0)
      (by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 4 by positivity)] with δ _
        have hmeas : AEStronglyMeasurable (fun t => Real.exp (debyeH k τ α t))
            (volume.restrict (uIoc 0 π)) := by
          rw [uIoc_of_le Real.pi_pos.le]
          exact hexpH_int.aestronglyMeasurable
        exact hmeas.indicator measurableSet_Ioc)
      (by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 4 by positivity)] with δ _
        filter_upwards [ae_ne_pi] with θ hne hθ
        rw [uIoc_of_le Real.pi_pos.le] at hθ
        by_cases hm : θ ∈ Ioc 0 (π - δ)
        · rw [Set.indicator_of_mem hm, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (hH_le θ ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩)
        · rw [Set.indicator_of_notMem hm, norm_zero]
          exact (Real.exp_pos _).le)
      intervalIntegrable_const
      (by
        filter_upwards [ae_ne_pi] with θ hne hθ
        rw [uIoc_of_le Real.pi_pos.le] at hθ
        have hlt : 0 < π - θ := sub_pos.mpr (lt_of_le_of_ne hθ.2 hne)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hlt] with δ hδ
        exact (Set.indicator_of_mem (show θ ∈ Ioc 0 (π - δ) from ⟨hθ.1, by linarith [hδ.2]⟩)
          (fun t => Real.exp (debyeH k τ α t))).symm)
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 4 by positivity)] with δ hδ
    have hpd : (0 : ℝ) ≤ π - δ := by linarith [hδ.2, Real.pi_pos]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le hpd,
      MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Ioc_inter_Ioc, max_self, min_eq_left (by linarith [hδ.1])]
  have hlim_d2 : Tendsto (fun δ : ℝ =>
      (∫ θ in (0 : ℝ)..(π - δ),
        Complex.exp ((τ : ℂ) * Complex.sinh ((α : ℂ) + (θ : ℂ) * Complex.I) -
          (k : ℂ) * ((α : ℂ) + (θ : ℂ) * Complex.I))).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (π * besselJReal k τ)) := by
    let g : ℝ → ℂ := fun θ =>
      Complex.exp ((τ : ℂ) * Complex.sinh ((α : ℂ) + (θ : ℂ) * Complex.I) -
        (k : ℂ) * ((α : ℂ) + (θ : ℂ) * Complex.I))
    have hg_cont : Continuous g := by fun_prop
    have hcont_int : Continuous (fun y : ℝ => (∫ θ in (0 : ℝ)..y, g θ).re) :=
      Complex.continuous_re.comp
        (intervalIntegral.continuous_primitive (fun a b => hg_cont.intervalIntegrable a b) 0)
    have hlim : Tendsto (fun δ : ℝ => (∫ θ in (0 : ℝ)..(π - δ), g θ).re)
        (𝓝 (0 : ℝ)) (𝓝 (∫ θ in (0 : ℝ)..(π - 0), g θ).re) :=
      (hcont_int.comp ((continuous_const (y := π)).sub continuous_id)).tendsto 0
    rw [sub_zero, ← pi_mul_besselJReal_eq_re_integral k τ α] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  have hlim_tail : Tendsto (fun δ : ℝ =>
      ∫ x in α..(debyeU α (π - δ)),
        (Complex.exp ((τ : ℂ) * Complex.sinh ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I) -
          (k : ℂ) * ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I))).im)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let F : ℝ → ℝ → ℝ := fun δ x =>
      Set.indicator (Ioc α (debyeU α (π - δ)))
        (fun x => (Complex.exp ((τ : ℂ) * Complex.sinh ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I) -
          (k : ℂ) * ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I))).im) x
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hbound_int : Integrable (fun x : ℝ => Real.exp (-(k : ℝ) * x))
        (volume.restrict (Ioi α)) :=
      integrableOn_exp_mul_Ioi (by linarith : -(k : ℝ) < 0) α
    have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioi α)) (l := 𝓝[>] (0 : ℝ))
      (F := F) (f := fun _ => (0 : ℝ)) (bound := fun x => Real.exp (-(k : ℝ) * x))
      (by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 4 by positivity)] with δ _
        have hc : Continuous (fun x : ℝ =>
            (Complex.exp ((τ : ℂ) * Complex.sinh ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I) -
              (k : ℂ) * ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I))).im) := by fun_prop
        exact hc.aestronglyMeasurable.indicator measurableSet_Ioc)
      (by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 4 by positivity)] with δ hδ
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        by_cases hm : x ∈ Ioc α (debyeU α (π - δ))
        · dsimp only [F]
          rw [Set.indicator_of_mem hm]
          have habs :
              ‖(Complex.exp ((τ : ℂ) * Complex.sinh ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I) -
                (k : ℂ) * ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I))).im‖ ≤
              ‖Complex.exp ((τ : ℂ) * Complex.sinh ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I) -
                (k : ℂ) * ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I))‖ :=
            Complex.abs_im_le_norm _
          refine le_trans habs ?_
          rw [Complex.norm_exp]
          refine Real.exp_le_exp.mpr ?_
          have hre : ((τ : ℂ) * Complex.sinh ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I) -
              (k : ℂ) * ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I)).re =
              -(τ * Real.sinh x * Real.cos δ) - (k : ℝ) * x := by
            rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
              ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
              ← Complex.ofReal_sin, Real.cos_pi_sub]
            simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
              mul_zero, zero_mul, sub_zero, add_zero, mul_one]
            ring
          rw [hre]
          have hcos_pos : 0 ≤ Real.cos δ :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [hδ.1, Real.pi_pos],
              by linarith [hδ.2, Real.pi_pos]⟩
          have hsinh_nn : 0 ≤ Real.sinh x :=
            Real.sinh_nonneg_iff.mpr (lt_trans hα hx).le
          have hnonneg : 0 ≤ τ * Real.sinh x * Real.cos δ := by positivity
          linarith
        · dsimp only [F]
          rw [Set.indicator_of_notMem hm, norm_zero]
          exact (Real.exp_pos _).le)
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        have hcont_im : Continuous (fun δ : ℝ =>
            (Complex.exp ((τ : ℂ) * Complex.sinh ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I) -
              (k : ℂ) * ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I))).im) := by fun_prop
        have hval0 :
            (Complex.exp ((τ : ℂ) * Complex.sinh ((x : ℂ) + ((π - 0 : ℝ) : ℂ) * Complex.I) -
              (k : ℂ) * ((x : ℂ) + ((π - 0 : ℝ) : ℂ) * Complex.I))).im = 0 := by
          rw [sub_zero, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
            ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
            ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]
          have harg : (τ : ℂ) * ((Real.sinh x : ℂ) * (-1 : ℝ) +
                (Real.cosh x : ℂ) * ((0 : ℝ) * Complex.I)) -
              (k : ℂ) * ((x : ℂ) + (π : ℂ) * Complex.I) =
              ((-(τ * Real.sinh x) - (k : ℝ) * x : ℝ) : ℂ) +
                (((-(k : ℝ) * π : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            Complex.add_im, mul_one, Complex.I_im, Complex.I_re, mul_zero, zero_add]
          have hsin0 : Real.sin (-(k : ℝ) * π) = 0 := by
            rw [neg_mul, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
          rw [hsin0, mul_zero]
        have hlim0 : Tendsto (fun δ : ℝ =>
            (Complex.exp ((τ : ℂ) * Complex.sinh ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I) -
              (k : ℂ) * ((x : ℂ) + ((π - δ : ℝ) : ℂ) * Complex.I))).im)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h := (hcont_im.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          rwa [hval0] at h
        refine squeeze_zero_norm (fun δ => ?_) (by simpa only [norm_zero] using hlim0.norm)
        dsimp only [F]
        by_cases hm : x ∈ Ioc α (debyeU α (π - δ))
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, norm_zero]
          exact norm_nonneg _)
    simp only [MeasureTheory.integral_zero] at hdom
    refine hdom.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 4 by positivity)] with δ hδ
    have hu_gt : α < debyeU α (π - δ) :=
      alpha_lt_debyeU hα ⟨by linarith [hδ.2, Real.pi_pos], by linarith [hδ.1]⟩
    dsimp only [F]
    rw [intervalIntegral.integral_of_le hu_gt.le,
      MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioi, max_self]
  have hzero : (∫ θ in (0 : ℝ)..π, Real.exp (debyeH k τ α θ)) - π * besselJReal k τ = 0 := by
    refine tendsto_nhds_unique (hlim_d1.sub hlim_d2) (hlim_tail.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 4 by positivity)] with δ hδ
    exact (hstep_delta δ hδ).symm
  have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
  rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hpi_ne]
  linarith

/-- **Positivity of $J_k(\tau)$** for integer $k \ge 1$ and $0 < \tau < k$. -/
theorem besselJReal_pos {k : ℕ} {τ : ℝ} (hk : 1 ≤ k) (hτ : 0 < τ) (hτk : τ < k) :
    0 < besselJReal k τ := by
  rw [besselJReal_eq_debyeIntegral hk hτ hτk]
  set α : ℝ := Real.arcosh ((k : ℝ) / τ)
  obtain ⟨(hα : 0 < α), (hcosh : τ * Real.cosh α = k), _⟩ := arcosh_div_params hτ hτk
  have hint : IntervalIntegrable (fun θ => Real.exp (debyeH k τ α θ)) volume 0 π :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le |>.mpr
      (integrableOn_exp_debyeH hτ hα hcosh)
  have hpos_int : 0 < ∫ θ in (0 : ℝ)..π, Real.exp (debyeH k τ α θ) := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun θ => (Real.exp_pos _).le) hint]
    refine ⟨Real.pi_pos, ?_⟩
    have hsupp : Function.support (fun θ => Real.exp (debyeH k τ α θ)) = Set.univ := by
      ext θ; simp [(Real.exp_pos _).ne']
    rw [hsupp, Set.univ_inter, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_pos.mpr Real.pi_pos
  exact mul_pos (inv_pos.mpr Real.pi_pos) hpos_int

/-- **Watson's inequality** (Watson 1922, p. 255, Eq. (9); Eq. (25) of `arXiv:2608.02734`):
for every integer $k \ge 1$ and $0 < \tau < k$,
$J_k(\tau) \le \frac{\exp(-k \mathrm{arcosh}(k / \tau) + \sqrt{k^2 - \tau^2})}
{\sqrt{2\pi \sqrt{k^2 - \tau^2}}}$. -/
theorem watson_inequality {k : ℕ} {τ : ℝ} (hk : 1 ≤ k) (hτ : 0 < τ) (hτk : τ < k) :
    besselJReal k τ ≤
      Real.exp (-(k : ℝ) * Real.arcosh ((k : ℝ) / τ) + Real.sqrt ((k : ℝ) ^ 2 - τ ^ 2)) /
        Real.sqrt (2 * π * Real.sqrt ((k : ℝ) ^ 2 - τ ^ 2)) := by
  rw [besselJReal_eq_debyeIntegral hk hτ hτk]
  set α : ℝ := Real.arcosh ((k : ℝ) / τ)
  obtain ⟨(hα : 0 < α), (hcosh : τ * Real.cosh α = k),
    (hsinh_eq : τ * Real.sinh α = Real.sqrt ((k : ℝ) ^ 2 - τ ^ 2))⟩ := arcosh_div_params hτ hτk
  set A : ℝ := Real.sqrt ((k : ℝ) ^ 2 - τ ^ 2)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by nlinarith)
  set H0 : ℝ := -(k : ℝ) * α + A
  have hH0_eq : τ * Real.sinh α - (k : ℝ) * α = H0 := by linarith [hsinh_eq]
  have hquad : ∀ θ ∈ Ioo (0 : ℝ) π,
      Real.exp (debyeH k τ α θ) ≤ Real.exp H0 * Real.exp (-(A / 2) * θ ^ 2) := by
    intro θ hθ
    have hq := debyeH_le_quadratic hτ hα hcosh hθ
    rw [hH0_eq, hsinh_eq] at hq
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hint_lhs : IntegrableOn (fun θ => Real.exp (debyeH k τ α θ)) (Ioc (0 : ℝ) π) volume :=
    integrableOn_exp_debyeH hτ hα hcosh
  have hint_gauss :
      IntegrableOn (fun θ : ℝ => Real.exp (-(A / 2) * θ ^ 2)) (Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by positivity)
  have hstep1 : ∫ θ in (0 : ℝ)..π, Real.exp (debyeH k τ α θ) ≤
      Real.exp H0 * ∫ θ in Ioi (0 : ℝ), Real.exp (-(A / 2) * θ ^ 2) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← MeasureTheory.integral_const_mul]
    have hle_Ioc : ∫ θ in Ioc (0 : ℝ) π, Real.exp (debyeH k τ α θ) ≤
        ∫ θ in Ioc (0 : ℝ) π, Real.exp H0 * Real.exp (-(A / 2) * θ ^ 2) := by
      refine MeasureTheory.setIntegral_mono_ae_restrict hint_lhs
        ((hint_gauss.mono_set Ioc_subset_Ioi_self).const_mul (Real.exp H0)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae ae_ne_pi] with θ hθ hne
      exact hquad θ ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
    have hle_Ioi : ∫ θ in Ioc (0 : ℝ) π, Real.exp H0 * Real.exp (-(A / 2) * θ ^ 2) ≤
        ∫ θ in Ioi (0 : ℝ), Real.exp H0 * Real.exp (-(A / 2) * θ ^ 2) :=
      MeasureTheory.setIntegral_mono_set (hint_gauss.const_mul (Real.exp H0))
        (ae_of_all _ fun θ => by positivity) (Eventually.of_forall Ioc_subset_Ioi_self)
    exact le_trans hle_Ioc hle_Ioi
  rw [integral_gaussian_Ioi (A / 2)] at hstep1
  have hpi_pos : 0 < π := Real.pi_pos
  calc
    π⁻¹ * ∫ θ in (0 : ℝ)..π, Real.exp (debyeH k τ α θ)
        ≤ π⁻¹ * (Real.exp H0 * (Real.sqrt (π / (A / 2)) / 2)) := by gcongr
    _ = Real.exp H0 / Real.sqrt (2 * π * A) := by
          have hsqrt : Real.sqrt (π / (A / 2)) / (2 * π) = (Real.sqrt (2 * π * A))⁻¹ := by
            have h2 : 0 < Real.sqrt (π / (A / 2)) := by positivity
            rw [div_eq_iff (by positivity : (2 * π : ℝ) ≠ 0)]
            have hsq :
                (Real.sqrt (π / (A / 2))) ^ 2 = ((Real.sqrt (2 * π * A))⁻¹ * (2 * π)) ^ 2 := by
              rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
              field_simp [hpi_pos.ne', hA_pos.ne']
            exact (sq_eq_sq₀ h2.le (by positivity)).mp hsq
          calc
            π⁻¹ * (Real.exp H0 * (Real.sqrt (π / (A / 2)) / 2))
                = Real.exp H0 * (Real.sqrt (π / (A / 2)) / (2 * π)) := by ring
            _ = Real.exp H0 / Real.sqrt (2 * π * A) := by rw [hsqrt, div_eq_mul_inv]

/-- **Kapteyn's inequality (hyperbolic form)**: for every integer $k \ge 1$ and $0 < \tau \le k$,
$\|J_k(\tau)\| \le \exp(-k \mathrm{arcosh}(k / \tau) + \sqrt{k^2 - \tau^2})$. -/
theorem kapteyn_inequality_exp {k : ℕ} {τ : ℝ} (hk : 1 ≤ k) (hτ : 0 < τ) (hτk : τ ≤ k) :
    ‖Complex.besselJ (k : ℂ) (τ : ℂ)‖ ≤
      Real.exp (-(k : ℝ) * Real.arcosh ((k : ℝ) / τ) + Real.sqrt ((k : ℝ) ^ 2 - τ ^ 2)) := by
  rcases eq_or_lt_of_le hτk with rfl | hlt
  · have hdiv : ((k : ℝ) / (k : ℝ)) = 1 := div_self hτ.ne'
    have har1 : Real.arcosh 1 = 0 := by
      rw [show (1 : ℝ) = Real.cosh 0 from Real.cosh_zero.symm, Real.arcosh_cosh le_rfl]
    rw [hdiv, har1, sub_self, Real.sqrt_zero, mul_zero, add_zero, Real.exp_zero]
    exact norm_besselJ_nat_le_one k (k : ℝ)
  · rw [← ofReal_besselJReal, Complex.norm_real, Real.norm_of_nonneg (besselJReal_pos hk hτ hlt).le]
    rw [besselJReal_eq_debyeIntegral hk hτ hlt]
    set α : ℝ := Real.arcosh ((k : ℝ) / τ)
    obtain ⟨(hα : 0 < α), (hcosh : τ * Real.cosh α = k),
      (hsinh_eq : τ * Real.sinh α = Real.sqrt ((k : ℝ) ^ 2 - τ ^ 2))⟩ := arcosh_div_params hτ hlt
    set H0 : ℝ := -(k : ℝ) * α + Real.sqrt ((k : ℝ) ^ 2 - τ ^ 2)
    have hle : ∀ θ ∈ Ioo (0 : ℝ) π, Real.exp (debyeH k τ α θ) ≤ Real.exp H0 := by
      intro θ hθ
      have hq := debyeH_le_quadratic hτ hα hcosh hθ
      have hsinh_pos : 0 < Real.sinh α := Real.sinh_pos_iff.mpr hα
      have hnonneg : 0 ≤ (1 / 2) * (τ * Real.sinh α) * θ ^ 2 := by positivity
      exact Real.exp_le_exp.mpr (by linarith [hsinh_eq])
    have hint_lhs : IntegrableOn (fun θ => Real.exp (debyeH k τ α θ)) (Ioc (0 : ℝ) π) volume :=
      integrableOn_exp_debyeH hτ hα hcosh
    have hstep : ∫ θ in (0 : ℝ)..π, Real.exp (debyeH k τ α θ) ≤ π * Real.exp H0 := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      have h1 : ∫ θ in Ioc (0 : ℝ) π, Real.exp (debyeH k τ α θ) ≤
          ∫ _ in Ioc (0 : ℝ) π, Real.exp H0 := by
        refine MeasureTheory.setIntegral_mono_ae_restrict hint_lhs
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae ae_ne_pi] with θ hθ hne
        exact hle θ ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
      simpa [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal Real.pi_pos.le, max_eq_left Real.pi_pos.le] using h1
    have hpi_pos : 0 < π := Real.pi_pos
    calc
      π⁻¹ * ∫ θ in (0 : ℝ)..π, Real.exp (debyeH k τ α θ)
          ≤ π⁻¹ * (π * Real.exp H0) := by gcongr
      _ = Real.exp H0 := by field_simp [hpi_pos.ne']

/-- **Kapteyn's inequality** (Eq. (5), `eq:kapteyn`, of `arXiv:2608.02734`):
for every integer $k \ge 1$ and $0 \le \tau \le k$,
$|J_k(\tau)| \le \left(\frac{(\tau / k) e^{\sqrt{1 - (\tau / k)^2}}}
{1 + \sqrt{1 - (\tau / k)^2}}\right)^k$. -/
theorem kapteyn_inequality {k : ℕ} {τ : ℝ} (hk : 1 ≤ k) (hτ : 0 ≤ τ) (hτk : τ ≤ k) :
    ‖Complex.besselJ (k : ℂ) (τ : ℂ)‖ ≤
      ((τ / k) * Real.exp (Real.sqrt (1 - (τ / k) ^ 2)) /
        (1 + Real.sqrt (1 - (τ / k) ^ 2))) ^ k := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Complex.besselJ_zero, hk0]
  · refine le_trans (kapteyn_inequality_exp hk hτ_pos hτk) (le_of_eq ?_)
    have hk_pos : (0 : ℝ) < k := by positivity
    have hktau_ge : 1 ≤ (k : ℝ) / τ := (one_le_div hτ_pos).mpr hτk
    have hsq_eq : (k : ℝ) * Real.sqrt (1 - (τ / k) ^ 2) = Real.sqrt ((k : ℝ) ^ 2 - τ ^ 2) := by
      have h1 : 1 - (τ / k) ^ 2 = ((k : ℝ) ^ 2 - τ ^ 2) / (k : ℝ) ^ 2 := by
        field_simp [hk_pos.ne']
      rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq hk_pos.le]
      field_simp [hk_pos.ne']
    have hexp_ar : Real.exp (Real.arcosh ((k : ℝ) / τ)) =
        (k : ℝ) / τ + Real.sqrt (((k : ℝ) / τ) ^ 2 - 1) := Real.exp_arcosh hktau_ge
    have hbase : (τ / k) * Real.exp (Real.sqrt (1 - (τ / k) ^ 2)) /
        (1 + Real.sqrt (1 - (τ / k) ^ 2)) =
        Real.exp (-Real.arcosh ((k : ℝ) / τ) + Real.sqrt (1 - (τ / k) ^ 2)) := by
      rw [Real.exp_add, Real.exp_neg, hexp_ar]
      have hdenom_eq : (k : ℝ) / τ + Real.sqrt (((k : ℝ) / τ) ^ 2 - 1) =
          ((k : ℝ) / τ) * (1 + Real.sqrt (1 - (τ / k) ^ 2)) := by
        have h2 : ((k : ℝ) / τ) ^ 2 - 1 = ((k : ℝ) / τ) ^ 2 * (1 - (τ / k) ^ 2) := by
          field_simp [hk_pos.ne', hτ_pos.ne']
        rw [h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring
      rw [hdenom_eq]
      have hpos_d : 0 < 1 + Real.sqrt (1 - (τ / k) ^ 2) := by positivity
      field_simp [hk_pos.ne', hτ_pos.ne', hpos_d.ne']
    rw [hbase, ← Real.exp_nat_mul]
    congr 1
    rw [mul_add, ← hsq_eq]
    ring

/-- **Monotonicity of the Bessel tail**: for integer $k \ge 1$ and $0 < \tau < k$,
$J_{k+1}(\tau) \le J_k(\tau)$. -/
theorem besselJReal_antitone {k : ℕ} {τ : ℝ} (hk : 1 ≤ k) (hτ : 0 < τ) (hτk : τ < k) :
    besselJReal (k + 1) τ ≤ besselJReal k τ := by
  by_contra hlt
  push Not at hlt
  have htend : Tendsto (fun n : ℕ => besselJReal n τ) atTop (𝓝 0) := by
    have h0 := (summable_norm_besselJ_nat τ).tendsto_atTop_zero
    refine squeeze_zero_norm (fun n => ?_) h0
    rw [← ofReal_besselJReal, Complex.norm_real]
  have hpos_k : 0 < besselJReal k τ := besselJReal_pos hk hτ hτk
  have hev : ∀ᶠ n : ℕ in atTop, besselJReal n τ < besselJReal k τ :=
    htend.eventually (Iio_mem_nhds hpos_k)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hne : (Finset.Icc k (max k N)).Nonempty :=
    ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.Icc k (max k N))
    (fun n => besselJReal n τ) hne
  have hmk : k ≤ m := (Finset.mem_Icc.mp hm_mem).1
  have hm_ge_k : besselJReal k τ ≤ besselJReal m τ :=
    hm_max k (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
  have hm_ne_k : m ≠ k := by
    intro hmk_eq
    have hsucc_lt : k + 1 ≤ max k N := by
      by_contra hgt
      have hNle : N ≤ k + 1 := by omega
      have h1 := hN (k + 1) hNle
      linarith
    have h2 := hm_max (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hsucc_lt⟩)
    rw [hmk_eq] at h2
    linarith
  have hm_gt_k : k < m := lt_of_le_of_ne hmk (Ne.symm hm_ne_k)
  have hm_lt_max : m < max k N := by
    by_contra hge
    have hNm : N ≤ m := by omega
    have h1 := hN m hNm
    linarith
  have hm_prev : besselJReal (m - 1) τ ≤ besselJReal m τ :=
    hm_max (m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hm_next : besselJReal (m + 1) τ ≤ besselJReal m τ :=
    hm_max (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hrec := congrArg Complex.re (Complex.two_mul_self_mul_besselJ (m : ℂ) (τ : ℂ))
  have hm1_cast : ((m : ℂ) - 1) = (((m - 1 : ℕ) : ℂ)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hm2_cast : ((m : ℂ) + 1) = (((m + 1 : ℕ) : ℂ)) := by
    push_cast; rfl
  rw [hm1_cast, hm2_cast, ← ofReal_besselJReal, ← ofReal_besselJReal, ← ofReal_besselJReal] at hrec
  have hrecR : 2 * (m : ℝ) * besselJReal m τ =
      τ * besselJReal (m - 1) τ + τ * besselJReal (m + 1) τ := by
    have h1 : (2 * (m : ℂ) * (besselJReal m τ : ℂ)).re = 2 * (m : ℝ) * besselJReal m τ := by
      have : 2 * (m : ℂ) * (besselJReal m τ : ℂ) = ((2 * (m : ℝ) * besselJReal m τ : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re]
    have h2 :
        ((τ : ℂ) * (besselJReal (m - 1) τ : ℂ) + (τ : ℂ) * (besselJReal (m + 1) τ : ℂ)).re =
        τ * besselJReal (m - 1) τ + τ * besselJReal (m + 1) τ := by
      have : (τ : ℂ) * (besselJReal (m - 1) τ : ℂ) + (τ : ℂ) * (besselJReal (m + 1) τ : ℂ) =
          ((τ * besselJReal (m - 1) τ + τ * besselJReal (m + 1) τ : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [h1, h2] at hrec
    exact hrec
  have hτ_lt_m : τ < (m : ℝ) := lt_trans hτk (by exact_mod_cast hm_gt_k)
  have hm_pos : 0 < besselJReal m τ := lt_of_lt_of_le hpos_k hm_ge_k
  nlinarith

end Papers.arxiv_2608_02734
