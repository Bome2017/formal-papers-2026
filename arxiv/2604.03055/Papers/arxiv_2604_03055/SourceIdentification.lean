module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   "Regularization operators for identifying the unknown source in the time-fractional
   convection-diffusion-reaction equation", arXiv:2604.03055 (v1),
   https://arxiv.org/abs/2604.03055, DOI: https://doi.org/10.1016/j.jco.2025.102013. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearPMap
public import Papers.arxiv_2604_03055.AppendixBounds
import PaperLib.Analysis.FractionalCalculus.Substantial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Analytical Source Identification and Hadamard Ill-Posedness

This module formalizes Sections 2.2 and 2.3 of `arXiv:2604.03055v1`, establishing the analytical
frequency-domain representation of the unknown time-dependent source (Theorem 1) and proving that
the inverse source identification problem is ill-posed in the sense of Hadamard (Theorem 2) under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2604.03055».spatial_ode_forward`,
  `Papers.«arxiv-2604.03055».spatial_ode_unique`,
  `Papers.«arxiv-2604.03055».spatial_freq_ode_unique`: forward verification and uniqueness for the
  second-order spatial boundary-value ODE on $[0, \infty)$ with homogeneous Dirichlet condition at
  $x = 0$ and boundedness at $+\infty$, together with specialization to the frequency symbols
  $z(\xi)$ and $h(\xi)$.
* `Papers.«arxiv-2604.03055».fourierIntegral_caputoTimeDeriv`: Fourier multiplier identity
  $\widehat{\partial_{0^+}^\alpha g}(\xi) = (i\xi)^\alpha \widehat{g}(\xi)$ for causal
  differentiable $L^1(\mathbb{R})$ functions of order $0 < \alpha \le 1$.
* `Papers.«arxiv-2604.03055».source_identification`: Theorem 1, proving the spatial-frequency
  solution formula $\widehat{u}(x, \xi) = \frac{1 - e^{-h(\xi) x}}{z(\xi)} \widehat{f}(\xi)$ and
  the inverse source identity $\widehat{f}(\xi) = \Lambda(\xi) \widehat{y}(\xi)$ almost everywhere
  on $\mathbb{R}$ for every classical solution of the parabolic problem in $L^2(\mathbb{R})$.
* `Papers.«arxiv-2604.03055».invSourceFreqPMap`,
  `Papers.«arxiv-2604.03055».invSourcePMap`,
  `Papers.«arxiv-2604.03055».parabolicSolution_mem_domain_invSourcePMap`,
  `Papers.«arxiv-2604.03055».invSourcePMap_parabolicSolution_eq`: canonical unbounded partial
  linear inverse operators in the frequency and time domains and their exact recovery of $f$ from
  $y$ on solutions of the parabolic problem.
* `Papers.«arxiv-2604.03055».source_identification_ill_posed`: Theorem 2, proving the $L^2$
  frequency error identity, arbitrary high-frequency amplification under arbitrarily small
  real-valued $L^2(\mathbb{R})$ perturbations, and discontinuity of the inverse operator in both
  the time and frequency domains.

## Source correspondence

* `Paper_GU_DR_17DIC2025.tex` (`arXiv:2604.03055v1`):
  * Section 2.2, Theorem 1 (`\label{teorema_Fuente_Inversa}`) and proof equations
    `\label{transpeqn2}`, `\label{transpeqn3}`, `\label{solutionu}`, `\label{illf}`
    (lines 333--436): `spatial_ode_forward`, `spatial_ode_unique`, `spatial_freq_ode_unique`,
    `fourierIntegral_caputoTimeDeriv`, `source_identification`.
  * Section 2.3, Theorem 2 (`\label{Teo_Prob_mal_Planteado}`) and error equation
    `\label{error_f_fdelta}` (lines 448--487): `invSourceFreqPMap`, `invSourcePMap`,
    `norm_fourierL2_invSourcePMap_sub`, `exists_real_perturbation_invSourcePMap_gt`,
    `not_continuous_invSourcePMap`, `not_continuous_invSourceFreqPMap`,
    `source_identification_ill_posed`.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_03055

open MeasureTheory Real Set Filter Complex
open scoped ENNReal Topology

/-! ### Spatial Second-Order Boundary-Value ODE Uniqueness -/

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  simpa [mul_comm] using HasDerivAt.cexp hlin

private lemma cpow_half_sq_local (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
  exact Complex.cpow_nat_inv_pow w two_ne_zero

private lemma isConst_of_hasDerivAt_zero_Ioi {g : ℝ → ℂ} (hg : ∀ y > 0, HasDerivAt g 0 y)
    {y : ℝ} (hy : 0 < y) : g y = g 1 := by
  refine (Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Ioi (0 : ℝ))
    (fun s hs ↦ (hg s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_)
    (mem_Ioi.mpr one_pos) (mem_Ioi.mpr hy)).symm
  rw [(hg s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hs)]
  ext; simp

private lemma re_genCharRoot_pos {ω β : ℝ} {z : ℂ} (hω : 0 < ω) (hβ : 0 < β) (hz : 0 < z.re) :
    0 < ((-(β : ℂ) + ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * z) ^ (1 / 2 : ℂ)) / (2 * (ω : ℂ))).re := by
  set Δ : ℂ := (β : ℂ) ^ 2 + 4 * (ω : ℂ) * z
  have hΔ_re : β ^ 2 < Δ.re := by
    have hre : Δ.re = β ^ 2 + 4 * ω * z.re := by simp [Δ, sq]
    rw [hre]; nlinarith
  have hΔ_pos : 0 < Δ.re := lt_trans (sq_pos_of_pos hβ) hΔ_re
  have hβ_lt : β < (Δ ^ (1 / 2 : ℂ)).re := by
    calc
      β = √(β ^ 2) := (Real.sqrt_sq hβ.le).symm
      _ < √Δ.re := Real.sqrt_lt_sqrt (sq_nonneg β) hΔ_re
      _ ≤ (Δ ^ (1 / 2 : ℂ)).re := sqrt_re_le_re_cpow_half hΔ_pos
  set S : ℂ := -(β : ℂ) + Δ ^ (1 / 2 : ℂ)
  have hdiv : S / (2 * (ω : ℂ)) = (((2 * ω)⁻¹ : ℝ) : ℂ) * S := by
    have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    push_cast; field_simp [hωC]
  rw [hdiv]
  simp only [S, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re, neg_re]
  exact mul_pos (inv_pos.mpr (by positivity)) (by linarith)

private lemma genCharRoot_quad_eq {ω : ℝ} (hω : ω ≠ 0) (β : ℝ) (z : ℂ) :
    let h : ℂ := (-(β : ℂ) + ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * z) ^ (1 / 2 : ℂ)) / (2 * (ω : ℂ))
    (ω : ℂ) * h ^ 2 + (β : ℂ) * h - z = 0 := by
  intro h
  set Δ : ℂ := (β : ℂ) ^ 2 + 4 * (ω : ℂ) * z
  have hΔ : (Δ ^ (1 / 2 : ℂ)) ^ 2 = Δ := cpow_half_sq_local Δ
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  calc
    (ω : ℂ) * h ^ 2 + (β : ℂ) * h - z
      = ((Δ ^ (1 / 2 : ℂ)) ^ 2 - (β : ℂ) ^ 2) / (4 * (ω : ℂ)) - z := by
          dsimp [h, Δ]; field_simp [hωC]; ring
    _ = 0 := by rw [hΔ]; dsimp [Δ]; field_simp [hωC]; ring

/-- Forward verification for the constant-coefficient spatial boundary-value ODE: for
$\omega, \beta > 0$ and $\mathrm{Re}(z) > 0$, the function
$U(x) = \frac{1 - e^{-h x}}{z} F$ with
$h = \frac{-\beta + \sqrt{\beta^2 + 4 \omega z}}{2 \omega}$ vanishes at $x = 0$, is uniformly
bounded on $[0, \infty)$, is twice differentiable on $\mathbb{R}$, and solves
$\omega U''(x) - \beta U'(x) - z U(x) = -F$. -/
theorem spatial_ode_forward {ω β : ℝ} {z F : ℂ} (hω : 0 < ω) (hβ : 0 < β) (hz : 0 < z.re) :
    let h : ℂ := (-(β : ℂ) + ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * z) ^ (1 / 2 : ℂ)) / (2 * (ω : ℂ))
    let U : ℝ → ℂ := fun x ↦ (1 - Complex.exp (-h * (x : ℂ))) / z * F
    U 0 = 0 ∧ (∃ C_U : ℝ, ∀ x ≥ 0, ‖U x‖ ≤ C_U) ∧
      Differentiable ℝ U ∧ Differentiable ℝ (deriv U) ∧
      ∀ x : ℝ, (ω : ℂ) * iteratedDeriv 2 U x - (β : ℂ) * deriv U x - z * U x = -F := by
  intro h U
  have hz_ne : z ≠ 0 := by intro h0; simp [h0] at hz
  have hh_pos : 0 < h.re := re_genCharRoot_pos hω hβ hz
  have hd₁ : ∀ x : ℝ, HasDerivAt U (h * Complex.exp (-h * (x : ℂ)) * (F / z)) x := by
    intro x
    have heq : U = fun y : ℝ ↦ (1 - Complex.exp (-h * (y : ℂ))) * (F / z) := by
      ext y; dsimp [U]; ring
    rw [heq]
    simpa [neg_mul] using ((hasDerivAt_cexp_const_mul (-h) x).const_sub (1 : ℂ)).mul_const (F / z)
  have hderiv₁ : deriv U = fun x : ℝ ↦ h * Complex.exp (-h * (x : ℂ)) * (F / z) :=
    funext fun x ↦ (hd₁ x).deriv
  have hd₂ : ∀ x : ℝ,
      HasDerivAt (deriv U) (-(h ^ 2) * Complex.exp (-h * (x : ℂ)) * (F / z)) x := by
    intro x; rw [hderiv₁]
    exact (((hasDerivAt_cexp_const_mul (-h) x).const_mul h).mul_const (F / z)).congr_deriv
      (by ring)
  refine ⟨by simp [U], ?_, fun x ↦ (hd₁ x).differentiableAt, fun x ↦ (hd₂ x).differentiableAt, ?_⟩
  · refine ⟨2 / ‖z‖ * ‖F‖, fun x hx ↦ ?_⟩
    have hexp_le : ‖Complex.exp (-h * (x : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre : (-h * (x : ℂ)).re ≤ 0 := by
        simp only [mul_re, neg_re, ofReal_re, neg_im, ofReal_im, mul_zero, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh_pos.le) hx
      exact Real.exp_le_one_iff.mpr hre
    dsimp [U]
    rw [norm_mul, norm_div]
    have h1 : ‖1 - Complex.exp (-h * (x : ℂ))‖ ≤ 2 := by
      linarith [norm_sub_le (1 : ℂ) (Complex.exp (-h * (x : ℂ))), norm_one (α := ℂ)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h1 (norm_nonneg z)) (norm_nonneg F)
  · intro x
    rw [iteratedDeriv_succ, iteratedDeriv_one, (hd₂ x).deriv, (hd₁ x).deriv]
    have hquad : (ω : ℂ) * h ^ 2 + (β : ℂ) * h - z = 0 := genCharRoot_quad_eq hω.ne' β z
    dsimp [U]
    have hcalc :
        (ω : ℂ) * (-(h ^ 2) * Complex.exp (-h * (x : ℂ)) * (F / z)) -
          (β : ℂ) * (h * Complex.exp (-h * (x : ℂ)) * (F / z)) -
          z * ((1 - Complex.exp (-h * (x : ℂ))) / z * F) =
        -((ω : ℂ) * h ^ 2 + (β : ℂ) * h - z) * Complex.exp (-h * (x : ℂ)) * (F / z) -
          (z / z) * F := by
      ring
    rw [hcalc, hquad, div_self hz_ne]; ring

/-- Uniqueness for the spatial second-order boundary-value ODE on $[0, \infty)$: for
$\omega, \beta > 0$ and $\mathrm{Re}(z) > 0$, any function $U : \mathbb{R} \to \mathbb{C}$
continuous from the right at $0$ with $U(0) = 0$, bounded on $[0, \infty)$, and twice
differentiable on $(0, \infty)$ solving $\omega U''(x) - \beta U'(x) - z U(x) = -F$ must equal
$\frac{1 - e^{-h x}}{z} F$ for all $x \ge 0$. -/
theorem spatial_ode_unique {ω β : ℝ} {z F : ℂ} {U : ℝ → ℂ}
    (hω : 0 < ω) (hβ : 0 < β) (hz : 0 < z.re)
    (hcont : ContinuousWithinAt U (Ici 0) 0) (hU0 : U 0 = 0)
    (hbdd : ∃ C_U : ℝ, ∀ x ≥ 0, ‖U x‖ ≤ C_U)
    (hdiff₁ : ∀ x > 0, DifferentiableAt ℝ U x)
    (hdiff₂ : ∀ x > 0, DifferentiableAt ℝ (deriv U) x)
    (hode : ∀ x > 0, (ω : ℂ) * iteratedDeriv 2 U x - (β : ℂ) * deriv U x - z * U x = -F)
    {x : ℝ} (hx : 0 ≤ x) :
    U x =
      (1 - Complex.exp (-((-(β : ℂ) + ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * z) ^ (1 / 2 : ℂ)) /
        (2 * (ω : ℂ))) * (x : ℂ))) / z * F := by
  obtain ⟨hU₀_0, ⟨C₀, hC₀⟩, hU₀_d1, hU₀_d2, hU₀_ode⟩ := spatial_ode_forward (F := F) hω hβ hz
  set Δ : ℂ := (β : ℂ) ^ 2 + 4 * (ω : ℂ) * z
  set h : ℂ := (-(β : ℂ) + Δ ^ (1 / 2 : ℂ)) / (2 * (ω : ℂ))
  set U₀ : ℝ → ℂ := fun y ↦ (1 - Complex.exp (-h * (y : ℂ))) / z * F
  change U₀ 0 = 0 at hU₀_0
  change ∀ x ≥ 0, ‖U₀ x‖ ≤ C₀ at hC₀
  change Differentiable ℝ U₀ at hU₀_d1
  change Differentiable ℝ (deriv U₀) at hU₀_d2
  change ∀ x : ℝ, (ω : ℂ) * iteratedDeriv 2 U₀ x - (β : ℂ) * deriv U₀ x - z * U₀ x = -F at hU₀_ode
  set W : ℝ → ℂ := fun y ↦ U y - U₀ y
  suffices hW : W x = 0 from sub_eq_zero.mp hW
  obtain ⟨C_U, hC_U⟩ := hbdd
  have hW0 : W 0 = 0 := by simp [W, hU0, hU₀_0]
  have hW_cont0 : ContinuousWithinAt W (Ici 0) 0 :=
    hcont.sub hU₀_d1.continuous.continuousAt.continuousWithinAt
  have hW_bdd : ∀ y ≥ 0, ‖W y‖ ≤ C_U + C₀ := fun y hy ↦
    (norm_sub_le (U y) (U₀ y)).trans (add_le_add (hC_U y hy) (hC₀ y hy))
  have hW_d1 : ∀ y > 0, DifferentiableAt ℝ W y := fun y hy ↦ (hdiff₁ y hy).sub (hU₀_d1 y)
  have hderivW : ∀ y > 0, deriv W y = deriv U y - deriv U₀ y := fun y hy ↦
    deriv_sub (hdiff₁ y hy) (hU₀_d1 y)
  have hd2W_at : ∀ y > 0, HasDerivAt (deriv W) (deriv (deriv U) y - deriv (deriv U₀) y) y := by
    intro y hy
    have heq_d : deriv W =ᶠ[𝓝 y] fun s ↦ deriv U s - deriv U₀ s :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) fun s hs ↦ hderivW s hs
    exact ((hdiff₂ y hy).hasDerivAt.sub (hU₀_d2 y).hasDerivAt).congr_of_eventuallyEq heq_d
  have hW_ode : ∀ y > 0, (ω : ℂ) * deriv (deriv W) y - (β : ℂ) * deriv W y - z * W y = 0 := by
    intro y hy
    rw [(hd2W_at y hy).deriv, hderivW y hy]
    have h1 := hode y hy
    have h2 := hU₀_ode y
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h1 h2
    dsimp [W]; linear_combination h1 - h2
  set r₁ : ℂ := -h
  set r₂ : ℂ := ((β : ℂ) + Δ ^ (1 / 2 : ℂ)) / (2 * (ω : ℂ))
  have hh_pos : 0 < h.re := re_genCharRoot_pos hω hβ hz
  have hr₁_neg : r₁.re < 0 := by simp [r₁, hh_pos]
  have hr₂_pos : 0 < r₂.re := by
    have hΔ_pos : 0 < Δ.re := by
      have hre : Δ.re = β ^ 2 + 4 * ω * z.re := by simp [Δ, sq]
      rw [hre]; positivity
    have hsqrt_nonneg : 0 ≤ (Δ ^ (1 / 2 : ℂ)).re :=
      le_trans (Real.sqrt_nonneg _) (sqrt_re_le_re_cpow_half hΔ_pos)
    have hdiv : r₂ = (((2 * ω)⁻¹ : ℝ) : ℂ) * ((β : ℂ) + Δ ^ (1 / 2 : ℂ)) := by
      have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
      dsimp [r₂]; push_cast; field_simp [hωC]
    rw [hdiv]
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re]
    exact mul_pos (inv_pos.mpr (by positivity)) (by linarith)
  have hdiff_r_ne : r₂ - r₁ ≠ 0 := by
    intro h0
    have hre0 : (r₂ - r₁).re = 0 := by simp [h0]
    simp only [sub_re] at hre0; linarith
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hsum_r : r₁ + r₂ = (β : ℂ) / (ω : ℂ) := by
    dsimp [r₁, r₂, h]; field_simp [hωC]; ring
  have hmul_r : r₁ * r₂ = -z / (ω : ℂ) := by
    have hΔ : (Δ ^ (1 / 2 : ℂ)) ^ 2 = Δ := cpow_half_sq_local Δ
    calc
      r₁ * r₂ = ((β : ℂ) ^ 2 - (Δ ^ (1 / 2 : ℂ)) ^ 2) / (4 * (ω : ℂ) ^ 2) := by
        dsimp [r₁, r₂, h]; field_simp [hωC]; ring
      _ = -z / (ω : ℂ) := by rw [hΔ]; dsimp [Δ]; field_simp [hωC]; ring
  set V : ℝ → ℂ := fun y ↦ deriv W y - r₁ * W y
  set φ : ℝ → ℂ := fun y ↦ Complex.exp (-r₂ * (y : ℂ)) * V y
  have hφ_deriv : ∀ y > 0, HasDerivAt φ 0 y := by
    intro y hy
    have hdW : HasDerivAt W (deriv W y) y := (hW_d1 y hy).hasDerivAt
    have hd2W : HasDerivAt (deriv W) (deriv (deriv W) y) y := by
      simpa [(hd2W_at y hy).deriv] using hd2W_at y hy
    have hdV : HasDerivAt V (deriv (deriv W) y - r₁ * deriv W y) y :=
      hd2W.sub (hdW.const_mul r₁)
    refine ((hasDerivAt_cexp_const_mul (-r₂) y).mul hdV).congr_deriv ?_
    have hzero : deriv (deriv W) y - r₁ * deriv W y - r₂ * V y = 0 := by
      dsimp [V]
      calc
        deriv (deriv W) y - r₁ * deriv W y - r₂ * (deriv W y - r₁ * W y)
          = deriv (deriv W) y - (r₁ + r₂) * deriv W y + r₁ * r₂ * W y := by ring
        _ = ((ω : ℂ) * deriv (deriv W) y - (β : ℂ) * deriv W y - z * W y) / (ω : ℂ) := by
            rw [hsum_r, hmul_r]; field_simp [hωC]; ring
        _ = 0 := by rw [hW_ode y hy, zero_div]
    linear_combination Complex.exp (-r₂ * (y : ℂ)) * hzero
  set c : ℂ := φ 1
  have hV_eq : ∀ y > 0, V y = c * Complex.exp (r₂ * (y : ℂ)) := by
    intro y hy
    have h1 : φ y = c := isConst_of_hasDerivAt_zero_Ioi hφ_deriv hy
    dsimp [φ] at h1
    calc
      V y = Complex.exp (r₂ * (y : ℂ)) * (Complex.exp (-r₂ * (y : ℂ)) * V y) := by
        rw [← mul_assoc, ← Complex.exp_add]; simp
      _ = c * Complex.exp (r₂ * (y : ℂ)) := by rw [h1, mul_comm]
  set a : ℂ := c / (r₂ - r₁)
  set Ψ : ℝ → ℂ := fun y ↦
    Complex.exp (-r₁ * (y : ℂ)) * W y - a * Complex.exp ((r₂ - r₁) * (y : ℂ))
  have hΨ_deriv : ∀ y > 0, HasDerivAt Ψ 0 y := by
    intro y hy
    have hd1 := (hasDerivAt_cexp_const_mul (-r₁) y).mul (hW_d1 y hy).hasDerivAt
    have hd2 := (hasDerivAt_cexp_const_mul (r₂ - r₁) y).const_mul a
    refine (hd1.sub hd2).congr_deriv ?_
    have ha : a * ((r₂ - r₁) * Complex.exp ((r₂ - r₁) * (y : ℂ))) =
        c * Complex.exp ((r₂ - r₁) * (y : ℂ)) := by
      dsimp [a]; field_simp [hdiff_r_ne]
    rw [ha]
    have hexp : Complex.exp (-r₁ * (y : ℂ)) * V y = c * Complex.exp ((r₂ - r₁) * (y : ℂ)) := by
      rw [hV_eq y hy, mul_left_comm, ← Complex.exp_add]; congr 2; ring
    dsimp [V] at hexp; linear_combination hexp
  have hΨ0_eq : Ψ 1 = Ψ 0 := by
    have hcont0 : ContinuousWithinAt Ψ (Ici 0) 0 := by
      refine (((continuous_const.mul Complex.continuous_ofReal).cexp.continuousWithinAt).mul
        hW_cont0).sub ?_
      exact (continuous_const.mul
        ((continuous_const.mul Complex.continuous_ofReal).cexp)).continuousWithinAt
    have ht1 : Tendsto Ψ (𝓝[>] 0) (𝓝 (Ψ 0)) := hcont0.mono Ioi_subset_Ici_self
    have ht2 : Tendsto Ψ (𝓝[>] 0) (𝓝 (Ψ 1)) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
        fun y hy ↦ (isConst_of_hasDerivAt_zero_Ioi hΨ_deriv hy).symm)
    exact tendsto_nhds_unique ht2 ht1
  have hW_formula : ∀ y ≥ 0,
      W y = a * (Complex.exp (r₂ * (y : ℂ)) - Complex.exp (r₁ * (y : ℂ))) := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp [hW0]
    · have hΨy : Ψ y = -a := by
        rw [isConst_of_hasDerivAt_zero_Ioi hΨ_deriv hy_pos, hΨ0_eq]; simp [Ψ, hW0]
      have hmul : Complex.exp (-r₁ * (y : ℂ)) * W y =
          a * (Complex.exp ((r₂ - r₁) * (y : ℂ)) - 1) := by
        dsimp [Ψ] at hΨy; linear_combination hΨy
      calc
        W y = Complex.exp (r₁ * (y : ℂ)) * (Complex.exp (-r₁ * (y : ℂ)) * W y) := by
          rw [← mul_assoc, ← Complex.exp_add]; simp
        _ = Complex.exp (r₁ * (y : ℂ)) * (a * (Complex.exp ((r₂ - r₁) * (y : ℂ)) - 1)) := by
          rw [hmul]
        _ = a * (Complex.exp ((r₁ + (r₂ - r₁)) * (y : ℂ)) - Complex.exp (r₁ * (y : ℂ))) := by
          rw [mul_left_comm, mul_sub, ← Complex.exp_add, mul_one, add_mul]
        _ = a * (Complex.exp (r₂ * (y : ℂ)) - Complex.exp (r₁ * (y : ℂ))) := by ring_nf
  have ha_zero : a = 0 := by
    by_contra ha_ne
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    set B_lim : ℝ := (C_U + C₀ + ‖a‖) / ‖a‖
    set y₀ : ℝ := max 0 (B_lim / r₂.re)
    have hy₀_nonneg : 0 ≤ y₀ := le_max_left _ _
    have hbound := hW_bdd y₀ hy₀_nonneg
    rw [hW_formula y₀ hy₀_nonneg] at hbound
    have hr₁_le : ‖Complex.exp (r₁ * (y₀ : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre : (r₁ * (y₀ : ℂ)).re ≤ 0 := by
        simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg hr₁_neg.le hy₀_nonneg
      exact Real.exp_le_one_iff.mpr hre
    have hr₂_eq : ‖Complex.exp (r₂ * (y₀ : ℂ))‖ = Real.exp (r₂.re * y₀) := by
      rw [Complex.norm_exp]; simp [mul_re]
    have htri : ‖a‖ * (Real.exp (r₂.re * y₀) - 1) ≤
        ‖a * (Complex.exp (r₂ * (y₀ : ℂ)) - Complex.exp (r₁ * (y₀ : ℂ)))‖ := by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
      have hsub := norm_sub_norm_le (Complex.exp (r₂ * (y₀ : ℂ))) (Complex.exp (r₁ * (y₀ : ℂ)))
      rw [hr₂_eq] at hsub; linarith
    have hexp_le : Real.exp (r₂.re * y₀) ≤ B_lim := by
      have h1 : ‖a‖ * (Real.exp (r₂.re * y₀) - 1) ≤ C_U + C₀ := htri.trans hbound
      rw [le_div_iff₀ ha_pos]; linarith
    have hexp_gt : B_lim < Real.exp (r₂.re * y₀) := by
      have hle_y : B_lim / r₂.re ≤ y₀ := le_max_right _ _
      have hmul_y : B_lim ≤ r₂.re * y₀ := by
        have := mul_le_mul_of_nonneg_left hle_y hr₂_pos.le
        rwa [mul_div_cancel₀ _ hr₂_pos.ne'] at this
      linarith [Real.add_one_le_exp (r₂.re * y₀)]
    linarith
  rw [hW_formula x hx, ha_zero, zero_mul]

/-- Frequency-domain specialization of `spatial_ode_unique` at $z = z(\xi)$ and $h = h(\xi)$:
any bounded right-continuous solution of the transformed spatial differential equation
vanishing at $x = 0$ is given by $\widehat{u}(x, \xi) = \frac{1 - e^{-h(\xi) x}}{z(\xi)} F$. -/
theorem spatial_freq_ode_unique {ω β ν α ξ : ℝ} {F : ℂ} {U : ℝ → ℂ}
    (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hcont : ContinuousWithinAt U (Ici 0) 0) (hU0 : U 0 = 0)
    (hbdd : ∃ C_U : ℝ, ∀ x ≥ 0, ‖U x‖ ≤ C_U)
    (hdiff₁ : ∀ x > 0, DifferentiableAt ℝ U x)
    (hdiff₂ : ∀ x > 0, DifferentiableAt ℝ (deriv U) x)
    (hode : ∀ x > 0,
      (ω : ℂ) * iteratedDeriv 2 U x - (β : ℂ) * deriv U x - freqZ ν α ξ * U x = -F)
    {x : ℝ} (hx : 0 ≤ x) :
    U x = (1 - Complex.exp (-charRootH ω β ν α ξ * (x : ℂ))) / freqZ ν α ξ * F := by
  rw [charRootH_def]
  exact spatial_ode_unique hω hβ (re_freqZ_pos hν hα₀ hα₁) hcont hU0 hbdd hdiff₁ hdiff₂ hode hx

/-! ### Caputo Fractional Derivative Transform Bridge -/

private lemma deriv_ofReal_comp {g : ℝ → ℝ} (hdiff : Differentiable ℝ g) (t : ℝ) :
    deriv (fun s : ℝ ↦ (g s : ℂ)) t = ((deriv g t : ℝ) : ℂ) :=
  (hdiff t).hasDerivAt.ofReal_comp.deriv

private lemma caputoSubstantialDeriv_zero_ofReal {α : ℝ} (hα : α < 1) {g : ℝ → ℝ}
    (hdiff : Differentiable ℝ g) (t : ℝ) :
    MeasureTheory.caputoSubstantialDeriv α 0 (fun s : ℝ ↦ (g s : ℂ)) t =
      ((caputoTimeDeriv α g t : ℝ) : ℂ) := by
  rw [MeasureTheory.caputoSubstantialDeriv_lam_zero, caputoTimeDeriv_of_ne_one hα.ne,
    MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def,
    MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
  set k : ℝ → ℝ := fun s ↦ ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv g s
  have hcongr : ∫ s in Ioo 0 t,
      ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv (fun τ : ℝ ↦ (g τ : ℂ)) s =
      ∫ s in Ioo 0 t, (k s : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    simp [k, deriv_ofReal_comp hdiff s, Complex.real_smul]
  rw [hcongr]
  exact integral_ofReal

private lemma oneSidedLaplace_caputoTimeDeriv_ofReal {α : ℝ} (hα₁ : α ≤ 1)
    {g : ℝ → ℝ} (hg0 : g 0 = 0) (hdiff : Differentiable ℝ g) {z : ℂ} (hz : 0 < z.re)
    (hg_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (g t : ℂ)) (Ioi 0))
    (hg'_int : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-z * (t : ℂ)) * ((deriv g t : ℝ) : ℂ)) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ ((caputoTimeDeriv α g t : ℝ) : ℂ)) z =
      z ^ (α : ℂ) * PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (g t : ℂ)) z := by
  set G : ℝ → ℂ := fun t ↦ (g t : ℂ)
  have hG_diff : ∀ t > 0, DifferentiableAt ℝ G t := fun t _ ↦
    (hdiff t).hasDerivAt.ofReal_comp.differentiableAt
  have hG0 : G 0 = 0 := by simp [G, hg0]
  have hG_tend : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) :=
    (Complex.continuous_ofReal.comp hdiff.continuous).continuousAt.continuousWithinAt
  have hG'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * deriv G t) (Ioi 0) :=
    hg'_int.congr_fun (fun t _ ↦ by dsimp only; rw [deriv_ofReal_comp hdiff t]) measurableSet_Ioi
  rcases lt_or_eq_of_le hα₁ with hlt | rfl
  · have hcongr : PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ ((caputoTimeDeriv α g t : ℝ) : ℂ)) z =
        PaleyWiener.oneSidedLaplace (MeasureTheory.caputoSubstantialDeriv α 0 G) z := by
      rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [caputoSubstantialDeriv_zero_ofReal hlt hdiff t]
    rw [hcongr, MeasureTheory.oneSidedLaplace_caputoSubstantialDeriv hlt (by simpa using hz)
      hG_diff hG_tend hg_int hG'_int, add_zero, hG0, mul_zero, sub_zero]
  · have hcongr : PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ ((caputoTimeDeriv 1 g t : ℝ) : ℂ)) z =
        PaleyWiener.oneSidedLaplace (deriv G) z := by
      rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [caputoTimeDeriv_one, deriv_ofReal_comp hdiff t]
    rw [hcongr, MeasureTheory.oneSidedLaplace_deriv_of_tendsto hG_diff
      (by rwa [hG0] at hG_tend) hg_int hG'_int, sub_zero, Complex.ofReal_one, Complex.cpow_one]

/-- Pointwise Fourier multiplier identity for the Caputo fractional derivative of order
$0 < \alpha \le 1$: for any differentiable causal function $g : \mathbb{R} \to \mathbb{R}$ with
$g, g', \partial_{0^+}^\alpha g \in L^1(\mathbb{R})$,
$\widehat{\partial_{0^+}^\alpha g}(\xi) = (i\xi)^\alpha \widehat{g}(\xi)$ for all
$\xi \in \mathbb{R}$. -/
theorem fourierIntegral_caputoTimeDeriv {α : ℝ} {g : ℝ → ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hcausal : ∀ t ≤ 0, g t = 0) (hdiff : Differentiable ℝ g)
    (hg : Integrable g volume) (hg' : Integrable (deriv g) volume)
    (hcap : Integrable (caputoTimeDeriv α g) volume) (ξ : ℝ) :
    fourierIntegral (fun t ↦ (caputoTimeDeriv α g t : ℂ)) ξ =
      (Complex.I * (ξ : ℂ)) ^ (α : ℂ) * fourierIntegral (fun t ↦ (g t : ℂ)) ξ := by
  have hInt_Ioi : ∀ h : ℝ → ℝ, (∀ t < 0, h t = 0) → Integrable h volume →
      fourierIntegral (fun t ↦ (h t : ℂ)) ξ =
        (1 / √(2 * Real.pi) : ℂ) *
          ∫ t in Ioi (0 : ℝ), Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * (h t : ℂ) := by
    intro h hh0 hhint
    rw [fourierIntegral_eq]
    congr 1
    have hintC : Integrable (fun t : ℝ ↦
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * (h t : ℂ)) volume := by
      refine (Complex.ofRealCLM.integrable_comp hhint).bdd_mul ?_
        (c := 1) (.of_forall fun t ↦ ?_)
      · exact ((continuous_const.mul Complex.continuous_ofReal).cexp).aestronglyMeasurable
      · rw [Complex.norm_exp]; simp
    have hsplit := (integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hintC).symm
    have hcompl : ∫ t in (Ioi (0 : ℝ))ᶜ,
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * (h t : ℂ) = 0 := by
      rw [compl_Ioi, integral_Iic_eq_integral_Iio]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [hh0 t ht]
    rw [hsplit, hcompl, add_zero]
  have hcap_neg : ∀ t < 0, caputoTimeDeriv α g t = 0 := by
    intro t ht
    rcases lt_or_eq_of_le hα₁ with hlt | rfl
    · rw [caputoTimeDeriv_of_ne_one hlt.ne, MeasureTheory.caputoDeriv_def,
        MeasureTheory.riemannLiouvilleIntegral_of_le ht.le]
    · rw [caputoTimeDeriv_one]
      have hev : g =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ hcausal s (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]
  rw [hInt_Ioi _ hcap_neg hcap, hInt_Ioi _ (fun t ht ↦ hcausal t ht.le) hg,
    mul_left_comm ((Complex.I * (ξ : ℂ)) ^ (α : ℂ))]
  congr 1
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℕ) + 1 : ℝ)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hre_nonpos : ∀ n, ∀ t : ℝ, 0 < t →
      (-((ε n : ℂ) + Complex.I * (ξ : ℂ)) * (t : ℂ)).re ≤ 0 := by
    intro n t ht
    have hre : (-((ε n : ℂ) + Complex.I * (ξ : ℂ)) * (t : ℂ)).re = -(ε n * t) := by
      simp [Complex.mul_re]
    rw [hre]
    linarith [mul_pos (hε_pos n) ht]
  have hLap_tend : ∀ h : ℝ → ℝ, Integrable h volume →
      Tendsto (fun n ↦ PaleyWiener.oneSidedLaplace (fun t ↦ (h t : ℂ))
        ((ε n : ℂ) + Complex.I * (ξ : ℂ))) atTop
        (𝓝 (∫ t in Ioi (0 : ℝ), Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * (h t : ℂ))) := by
    intro h hhint
    simp only [PaleyWiener.oneSidedLaplace_def]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ |h t|) ?_
      hhint.abs.integrableOn ?_ ?_
    · intro n
      exact (((continuous_const.mul Complex.continuous_ofReal).cexp).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hhint.aestronglyMeasurable.restrict)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (hre_nonpos n t ht))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hz_tend : Tendsto (fun n ↦ -((ε n : ℂ) + Complex.I * (ξ : ℂ)) * (t : ℂ)) atTop
          (𝓝 (-Complex.I * (ξ : ℂ) * (t : ℂ))) := by
        have h1 : Tendsto (fun n ↦ (ε n : ℂ)) atTop (𝓝 0) :=
          (Complex.continuous_ofReal.tendsto 0).comp hε_tend
        simpa using ((h1.add tendsto_const_nhds).neg.mul tendsto_const_nhds)
      exact (Complex.continuous_exp.tendsto _ |>.comp hz_tend).mul tendsto_const_nhds
  have hLap_int : ∀ (h : ℝ → ℝ), Integrable h volume → ∀ n,
      IntegrableOn (fun t : ℝ ↦
        Complex.exp (-((ε n : ℂ) + Complex.I * (ξ : ℂ)) * (t : ℂ)) * (h t : ℂ)) (Ioi 0) := by
    intro h hhint n
    refine (Complex.ofRealCLM.integrable_comp hhint).integrableOn.bdd_mul ?_ (c := 1) ?_
    · exact ((continuous_const.mul Complex.continuous_ofReal).cexp).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr (hre_nonpos n t ht)
  have hLap_eq : ∀ n,
      PaleyWiener.oneSidedLaplace (fun t ↦ (caputoTimeDeriv α g t : ℂ))
        ((ε n : ℂ) + Complex.I * (ξ : ℂ)) =
      ((ε n : ℂ) + Complex.I * (ξ : ℂ)) ^ (α : ℂ) *
        PaleyWiener.oneSidedLaplace (fun t ↦ (g t : ℂ)) ((ε n : ℂ) + Complex.I * (ξ : ℂ)) := by
    intro n
    have hz_pos : 0 < ((ε n : ℂ) + Complex.I * (ξ : ℂ)).re := by simp [hε_pos n]
    exact oneSidedLaplace_caputoTimeDeriv_ofReal hα₁ (hcausal 0 le_rfl) hdiff hz_pos
      (hLap_int g hg n) (hLap_int (deriv g) hg' n)
  have hpow_tend : Tendsto (fun n ↦ ((ε n : ℂ) + Complex.I * (ξ : ℂ)) ^ (α : ℂ)) atTop
      (𝓝 ((Complex.I * (ξ : ℂ)) ^ (α : ℂ))) := by
    have hcpow : ContinuousAt (fun w : ℂ ↦ w ^ (α : ℂ)) (Complex.I * (ξ : ℂ)) :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by simpa using hα₀)
    have hz_tend : Tendsto (fun n ↦ (ε n : ℂ) + Complex.I * (ξ : ℂ)) atTop
        (𝓝 (Complex.I * (ξ : ℂ))) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp hε_tend).add tendsto_const_nhds
    exact hcpow.tendsto.comp hz_tend
  exact tendsto_nhds_unique ((hLap_tend (caputoTimeDeriv α g) hcap).congr hLap_eq)
    (hpow_tend.mul (hLap_tend g hg))

/-! ### Theorem 1: Analytical Source Identification via Laplace-Fourier Regularization -/

private def halfZ (ν α : ℝ) (s : ℂ) : ℂ :=
  (ν : ℂ) + s ^ (α : ℂ)

private def halfH (ω β ν α : ℝ) (s : ℂ) : ℂ :=
  (-(β : ℂ) + ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * halfZ ν α s) ^ (1 / 2 : ℂ)) / (2 * (ω : ℂ))

private lemma re_halfZ_pos {ν α : ℝ} {s : ℂ} (hν : 0 < ν) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hs : 0 ≤ s.re) : 0 < (halfZ ν α s).re := by
  have hcpow_nonneg : 0 ≤ (s ^ (α : ℂ)).re := by
    by_cases hs0 : s = 0
    · subst hs0
      rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα₀.ne'), Complex.zero_re]
    · rw [Complex.cpow_def_of_ne_zero hs0, Complex.exp_re]
      have harg_le := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hs)
      have him : (Complex.log s * (α : ℂ)).im = s.arg * α := by
        simp [Complex.mul_im, Complex.log_im]
      rw [him]
      have hcos : 0 ≤ Real.cos (s.arg * α) := by
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
      positivity
  change 0 < ((ν : ℂ) + s ^ (α : ℂ)).re
  rw [Complex.add_re, Complex.ofReal_re]
  exact add_pos_of_pos_of_nonneg hν hcpow_nonneg

private lemma continuousAt_halfTransfer {ω ν α : ℝ} (hω : 0 < ω) (hν : 0 < ν)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (β x ξ : ℝ) :
    ContinuousAt (fun s : ℂ ↦ (1 - Complex.exp (-halfH ω β ν α s * (x : ℂ))) / halfZ ν α s)
      (Complex.I * (ξ : ℂ)) := by
  have hz_cont : ContinuousAt (halfZ ν α) (Complex.I * (ξ : ℂ)) :=
    continuousAt_const.add
      (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by simpa using hα₀))
  have hz_re : 0 < (halfZ ν α (Complex.I * (ξ : ℂ))).re :=
    re_halfZ_pos hν hα₀ hα₁ (by simp)
  have hz_ne : halfZ ν α (Complex.I * (ξ : ℂ)) ≠ 0 := by
    intro h0; rw [h0] at hz_re; simp at hz_re
  have hslit : (β : ℂ) ^ 2 + 4 * (ω : ℂ) * halfZ ν α (Complex.I * (ξ : ℂ)) ∈
      Complex.slitPlane := by
    rw [Complex.slitPlane_eq_union]; left
    change 0 < ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * halfZ ν α (Complex.I * (ξ : ℂ))).re
    have hre : ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * halfZ ν α (Complex.I * (ξ : ℂ))).re =
        β ^ 2 + 4 * ω * (halfZ ν α (Complex.I * (ξ : ℂ))).re := by simp [sq]
    rw [hre]; positivity
  have hinner : ContinuousAt (fun s : ℂ ↦ (β : ℂ) ^ 2 + 4 * (ω : ℂ) * halfZ ν α s)
      (Complex.I * (ξ : ℂ)) :=
    continuousAt_const.add (continuousAt_const.mul hz_cont)
  have hsqrt : ContinuousAt
      (fun s : ℂ ↦ ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * halfZ ν α s) ^ (1 / 2 : ℂ))
      (Complex.I * (ξ : ℂ)) :=
    ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (1 / 2 : ℂ))
      (f := fun s : ℂ ↦ (β : ℂ) ^ 2 + 4 * (ω : ℂ) * halfZ ν α s)
      (continuousAt_cpow_const hslit) hinner
  have hh_cont : ContinuousAt (halfH ω β ν α) (Complex.I * (ξ : ℂ)) :=
    (continuousAt_const.add hsqrt).div_const (2 * (ω : ℂ))
  have hexp : ContinuousAt (fun s : ℂ ↦ Complex.exp (-halfH ω β ν α s * (x : ℂ)))
      (Complex.I * (ξ : ℂ)) :=
    ContinuousAt.comp (g := Complex.exp) (f := fun s : ℂ ↦ -halfH ω β ν α s * (x : ℂ))
      Complex.continuous_exp.continuousAt (hh_cont.neg.mul continuousAt_const)
  exact (continuousAt_const.sub hexp).div hz_cont hz_ne

private lemma integrableOn_cexp_mul_of_memLp {g : ℝ → ℝ} (hg : MemLp g 2 volume)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (g t : ℂ)) (Ioi 0) := by
  have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp ((-2 * s.re) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hexp_memLp : MemLp (fun t : ℝ ↦ Real.exp (-s.re * t)) 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_two_iff_integrable_sq ?_).mpr ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · refine hexp_int.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [sq, ← Real.exp_add]; congr 1; ring
  have hprod : Integrable (fun t : ℝ ↦ Real.exp (-s.re * t) * g t) (volume.restrict (Ioi 0)) :=
    hexp_memLp.integrable_mul (hg.restrict (Ioi 0))
  refine hprod.mono ?_ (.of_forall fun t ↦ ?_)
  · exact (((continuous_const.mul Complex.continuous_ofReal).cexp).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable.restrict)
  · rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    simp [mul_re]

private lemma aestronglyMeasurable_deriv_param {g : ℝ → ℝ → ℝ} {x : ℝ}
    (hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (g y) (volume.restrict (Ioi 0)))
    (hdiff : ∀ t > 0, DifferentiableAt ℝ (fun y ↦ g y t) x) :
    AEStronglyMeasurable (fun t ↦ deriv (fun y ↦ g y t) x) (volume.restrict (Ioi 0)) := by
  obtain ⟨r, hr_pos, hr_mem⟩ := Metric.eventually_nhds_iff.mp hmeas
  set d : ℕ → ℝ := fun n ↦ (r / 2) / ((n : ℕ) + 1 : ℝ)
  have hd_pos : ∀ n, 0 < d n := fun n ↦ by dsimp [d]; positivity
  have hd_lt : ∀ n, d n < r := by
    intro n
    have hle : d n ≤ r / 2 :=
      div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hd_tend : Tendsto d atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦ (hd_pos n).ne'⟩
    simpa [d, div_eq_mul_inv] using
      (tendsto_const_nhds (x := r / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun n t ↦ (d n)⁻¹ * (g (x + d n) t - g x t)) (fun n ↦ ?_) ?_
  · have hx_mem : AEStronglyMeasurable (g x) (volume.restrict (Ioi 0)) :=
      hr_mem (by simp [hr_pos])
    have hxd_mem : AEStronglyMeasurable (g (x + d n)) (volume.restrict (Ioi 0)) := by
      refine hr_mem ?_
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (hd_pos n)]; exact hd_lt n
    exact (hxd_mem.sub hx_mem).const_mul (d n)⁻¹
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp (hdiff t ht).hasDerivAt).comp hd_tend
    exact hslope.congr fun n ↦ by simp [Function.comp_apply, smul_eq_mul]

private lemma oneSidedLaplace_parabolic_eq {α ω β ν x₀ : ℝ} {u : ℝ → ℝ → ℝ} {f y : ℝ → ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y) {s : ℂ} (hs : 0 < s.re)
    {x : ℝ} (hx : 0 ≤ x) :
    PaleyWiener.oneSidedLaplace (fun t ↦ (u x t : ℂ)) s =
      (1 - Complex.exp (-halfH ω β ν α s * (x : ℂ))) / halfZ ν α s *
        PaleyWiener.oneSidedLaplace (fun t ↦ (f t : ℂ)) s := by
  set μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  set U_s : ℝ → ℂ := fun y' ↦ PaleyWiener.oneSidedLaplace (fun t ↦ (u y' t : ℂ)) s
  set F_s : ℂ := PaleyWiener.oneSidedLaplace (fun t ↦ (f t : ℂ)) s
  obtain ⟨B, hB⟩ := hsol.bounded_nonneg
  set B' : ℝ := max B 0
  have hB'_le : ∀ y' ≥ 0, ∀ t ≥ 0, |u y' t| ≤ B' := fun y' hy' t ht ↦
    (hB y' hy' t ht).trans (le_max_left _ _)
  have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (-s.re * t)) μ₀ :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have hU_zero : U_s 0 = 0 := by
    simp only [U_s, PaleyWiener.oneSidedLaplace_def]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      simp [hsol.zero_at_zero_space t ht.le]
  have hU_cont : ContinuousWithinAt U_s (Ici 0) 0 := by
    change Tendsto U_s (𝓝[≥] 0) (𝓝 (U_s 0))
    simp only [U_s, PaleyWiener.oneSidedLaplace_def]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ B' * Real.exp (-s.re * t)) ?_ ?_ (hexp_int.const_mul B') ?_
    · filter_upwards [self_mem_nhdsWithin] with y' hy'
      exact (((continuous_const.mul Complex.continuous_ofReal).cexp).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hsol.u_memLp y' hy').aestronglyMeasurable.restrict)
    · filter_upwards [self_mem_nhdsWithin] with y' hy'
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, mul_comm B']
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left (hB'_le y' hy' t ht.le) (Real.exp_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact tendsto_const_nhds.mul
        ((Complex.continuous_ofReal.tendsto _).comp (hsol.space_cont_zero t ht.le))
  have hU_bdd : ∃ C_U : ℝ, ∀ y' ≥ 0, ‖U_s y'‖ ≤ C_U := by
    refine ⟨∫ t, B' * Real.exp (-s.re * t) ∂μ₀, fun y' hy' ↦ ?_⟩
    simp only [U_s, PaleyWiener.oneSidedLaplace_def]
    refine norm_integral_le_of_norm_le (hexp_int.const_mul B') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, mul_comm B']
    simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (hB'_le y' hy' t ht.le) (Real.exp_nonneg _)
  have hux_meas : ∀ y' > 0,
      AEStronglyMeasurable (fun t ↦ deriv (fun x' ↦ u x' t) y') μ₀ := by
    intro y' hy'
    refine aestronglyMeasurable_deriv_param ?_ (fun t ht ↦ (hsol.space_diff t ht y' hy').1)
    filter_upwards [Ioi_mem_nhds hy'] with z hz
    exact (hsol.u_memLp z hz.le).aestronglyMeasurable.restrict
  have huxx_meas : ∀ y' > 0,
      AEStronglyMeasurable (fun t ↦ deriv (deriv (fun x' ↦ u x' t)) y') μ₀ := by
    intro y' hy'
    refine aestronglyMeasurable_deriv_param ?_ (fun t ht ↦ (hsol.space_diff t ht y' hy').2)
    filter_upwards [Ioi_mem_nhds hy'] with z hz
    exact hux_meas z hz
  have hderiv1 : ∀ y' > 0,
      Integrable (fun t : ℝ ↦
        Complex.exp (-s * (t : ℂ)) * ((deriv (fun x' ↦ u x' t) y' : ℝ) : ℂ)) μ₀ ∧
      HasDerivAt U_s (∫ t,
        Complex.exp (-s * (t : ℂ)) * ((deriv (fun x' ↦ u x' t) y' : ℝ) : ℂ) ∂μ₀) y' := by
    intro y' hy'
    obtain ⟨M₁, hM₁⟩ :=
      hsol.ux_locally_bounded (y' / 2) (2 * y') (by positivity) (by linarith)
    set M₁' : ℝ := max M₁ 0
    exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z t ↦ Complex.exp (-s * (t : ℂ)) * ((u z t : ℝ) : ℂ))
      (F' := fun z t ↦ Complex.exp (-s * (t : ℂ)) * ((deriv (fun x' ↦ u x' t) z : ℝ) : ℂ))
      (x₀ := y') (s := Ioo (y' / 2) (2 * y')) (bound := fun t ↦ M₁' * Real.exp (-s.re * t))
      (Ioo_mem_nhds (by linarith) (by linarith))
      (by
        filter_upwards [Ioi_mem_nhds hy'] with z hz
        exact (((continuous_const.mul Complex.continuous_ofReal).cexp).aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (hsol.u_memLp z hz.le).aestronglyMeasurable.restrict))
      (integrableOn_cexp_mul_of_memLp (hsol.u_memLp y' hy'.le) hs)
      ((((continuous_const.mul Complex.continuous_ofReal).cexp).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hux_meas y' hy')))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, mul_comm M₁']
        simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_left ((hM₁ z hz t ht).1.trans (le_max_left _ _))
          (Real.exp_nonneg _))
      (hexp_int.const_mul M₁')
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
        have hz_pos : 0 < z := lt_trans (by positivity) hz.1
        exact ((hsol.space_diff t ht z hz_pos).1.hasDerivAt.ofReal_comp).const_mul _)
  have hderiv2 : ∀ y' > 0,
      Integrable (fun t : ℝ ↦
        Complex.exp (-s * (t : ℂ)) * ((iteratedDeriv 2 (fun x' ↦ u x' t) y' : ℝ) : ℂ)) μ₀ ∧
      HasDerivAt (deriv U_s)
        (∫ t, Complex.exp (-s * (t : ℂ)) *
          ((iteratedDeriv 2 (fun x' ↦ u x' t) y' : ℝ) : ℂ) ∂μ₀) y' := by
    intro y' hy'
    obtain ⟨M₁, hM₁⟩ :=
      hsol.ux_locally_bounded (y' / 2) (2 * y') (by positivity) (by linarith)
    set M₁' : ℝ := max M₁ 0
    have hmeas2 : AEStronglyMeasurable (fun t ↦ iteratedDeriv 2 (fun x' ↦ u x' t) y') μ₀ := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using huxx_meas y' hy'
    have hstep := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z t ↦ Complex.exp (-s * (t : ℂ)) * ((deriv (fun x' ↦ u x' t) z : ℝ) : ℂ))
      (F' := fun z t ↦
        Complex.exp (-s * (t : ℂ)) * ((iteratedDeriv 2 (fun x' ↦ u x' t) z : ℝ) : ℂ))
      (x₀ := y') (s := Ioo (y' / 2) (2 * y')) (bound := fun t ↦ M₁' * Real.exp (-s.re * t))
      (Ioo_mem_nhds (by linarith) (by linarith))
      (by
        filter_upwards [Ioi_mem_nhds hy'] with z hz
        exact (((continuous_const.mul Complex.continuous_ofReal).cexp).aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (hux_meas z hz)))
      (hderiv1 y' hy').1
      ((((continuous_const.mul Complex.continuous_ofReal).cexp).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas2))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, mul_comm M₁']
        simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_left ((hM₁ z hz t ht).2.trans (le_max_left _ _))
          (Real.exp_nonneg _))
      (hexp_int.const_mul M₁')
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
        have hz_pos : 0 < z := lt_trans (by positivity) hz.1
        have hd2 := ((hsol.space_diff t ht z hz_pos).2.hasDerivAt.ofReal_comp).const_mul
          (Complex.exp (-s * (t : ℂ)))
        have h2eq : iteratedDeriv 2 (fun x' ↦ u x' t) z =
            deriv (deriv (fun x' ↦ u x' t)) z := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rwa [← h2eq] at hd2)
    refine ⟨hstep.1, hstep.2.congr_of_eventuallyEq ?_⟩
    filter_upwards [Ioi_mem_nhds hy'] with z hz
    exact (hderiv1 z hz).2.deriv
  have hode_s : ∀ y' > 0,
      (ω : ℂ) * iteratedDeriv 2 U_s y' - (β : ℂ) * deriv U_s y' -
        halfZ ν α s * U_s y' = -F_s := by
    intro y' hy'
    have hu_lap := integrableOn_cexp_mul_of_memLp (hsol.u_memLp y' hy'.le) hs
    have hut_lap := integrableOn_cexp_mul_of_memLp (hsol.ut_memLp y' hy'.le) hs
    have hf_lap := integrableOn_cexp_mul_of_memLp hsol.f_memLp hs
    have hux_lap := (hderiv1 y' hy').1
    have huxx_lap := (hderiv2 y' hy').1
    have hcap_lap := oneSidedLaplace_caputoTimeDeriv_ofReal hα₁
      (hsol.zero_for_nonpos_time y' hy'.le 0 le_rfl) (hsol.time_diff y' hy'.le) hs hu_lap hut_lap
    have hpde_int :
        PaleyWiener.oneSidedLaplace (fun t ↦ ((caputoTimeDeriv α (u y') t : ℝ) : ℂ)) s =
          (ω : ℂ) * iteratedDeriv 2 U_s y' - (β : ℂ) * deriv U_s y' - (ν : ℂ) * U_s y' + F_s := by
      rw [PaleyWiener.oneSidedLaplace_def, iteratedDeriv_succ, iteratedDeriv_one,
        (hderiv2 y' hy').2.deriv, (hderiv1 y' hy').2.deriv]
      simp only [U_s, F_s, PaleyWiener.oneSidedLaplace_def]
      set I₁ : ℝ → ℂ := fun t ↦
        Complex.exp (-s * (t : ℂ)) * ((iteratedDeriv 2 (fun x' ↦ u x' t) y' : ℝ) : ℂ)
      set I₂ : ℝ → ℂ := fun t ↦
        Complex.exp (-s * (t : ℂ)) * ((deriv (fun x' ↦ u x' t) y' : ℝ) : ℂ)
      set I₃ : ℝ → ℂ := fun t ↦ Complex.exp (-s * (t : ℂ)) * ((u y' t : ℝ) : ℂ)
      set I₄ : ℝ → ℂ := fun t ↦ Complex.exp (-s * (t : ℂ)) * ((f t : ℝ) : ℂ)
      have h12 : Integrable (fun t ↦ (ω : ℂ) * I₁ t - (β : ℂ) * I₂ t) μ₀ :=
        (huxx_lap.const_mul (ω : ℂ)).sub (hux_lap.const_mul (β : ℂ))
      have h123 : Integrable (fun t ↦ ((ω : ℂ) * I₁ t - (β : ℂ) * I₂ t) - (ν : ℂ) * I₃ t) μ₀ :=
        h12.sub (hu_lap.const_mul (ν : ℂ))
      have hcongr_lhs : ∫ t, Complex.exp (-s * (t : ℂ)) *
          ((caputoTimeDeriv α (u y') t : ℝ) : ℂ) ∂μ₀ =
          ∫ t, (((ω : ℂ) * I₁ t - (β : ℂ) * I₂ t) - (ν : ℂ) * I₃ t + I₄ t) ∂μ₀ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        dsimp [I₁, I₂, I₃, I₄]
        rw [hsol.pde_eq y' hy' t ht]
        push_cast; ring
      change ∫ t, Complex.exp (-s * (t : ℂ)) * ((caputoTimeDeriv α (u y') t : ℝ) : ℂ) ∂μ₀ =
        (ω : ℂ) * ∫ t, I₁ t ∂μ₀ - (β : ℂ) * ∫ t, I₂ t ∂μ₀ - (ν : ℂ) * ∫ t, I₃ t ∂μ₀ +
          ∫ t, I₄ t ∂μ₀
      rw [hcongr_lhs, integral_add h123 hf_lap, integral_sub h12 (hu_lap.const_mul (ν : ℂ)),
        integral_sub (huxx_lap.const_mul (ω : ℂ)) (hux_lap.const_mul (β : ℂ)),
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hcap_lap] at hpde_int
    dsimp [halfZ, U_s] at hpde_int ⊢
    linear_combination -hpde_int
  have hz_pos : 0 < (halfZ ν α s).re := re_halfZ_pos hν hα₀ hα₁ hs.le
  exact spatial_ode_unique hω hβ hz_pos hU_cont hU_zero hU_bdd
    (fun y' hy' ↦ (hderiv1 y' hy').2.differentiableAt)
    (fun y' hy' ↦ (hderiv2 y' hy').2.differentiableAt) hode_s hx

private lemma integrable_norm_sq_of_memLp {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : MemLp g 2 volume) : Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg

private lemma exists_damped_fourierL2_approx {g : ℝ → ℝ} (hcausal : ∀ t ≤ 0, g t = 0)
    (hg : MemLp g 2 volume) :
    ∃ G : ℕ → Lp (α := ℝ) ℂ 2 volume,
      Tendsto (fun n ↦ fourierL2 (G n)) atTop (𝓝 (fourierL2 (realToComplexL2 (hg.toLp g)))) ∧
      ∀ n, (fourierL2 (G n) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦
        (1 / √(2 * Real.pi) : ℂ) * PaleyWiener.oneSidedLaplace (fun t ↦ (g t : ℂ))
          (((1 / ((n : ℕ) + 1 : ℝ) : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) := by
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℕ) + 1 : ℝ)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set g_n : ℕ → ℝ → ℂ := fun n t ↦ Complex.exp (-(ε n : ℂ) * (t : ℂ)) * (g t : ℂ)
  have hgC : MemLp (fun t : ℝ ↦ (g t : ℂ)) 2 volume :=
    Complex.ofRealCLM.lipschitzWith.comp_memLp (by simp) hg
  have hgn_int : ∀ n, Integrable (g_n n) volume := by
    intro n
    have hon : IntegrableOn (g_n n) (Ioi (0 : ℝ)) volume :=
      (integrableOn_cexp_mul_of_memLp hg (s := (ε n : ℂ)) (by simp [hε_pos n])).congr_fun
        (fun t _ ↦ rfl) measurableSet_Ioi
    rw [← integrableOn_univ]
    have hcompl : IntegrableOn (g_n n) (Ioi (0 : ℝ))ᶜ volume := by
      refine (integrableOn_zero (s := (Ioi (0 : ℝ))ᶜ)).congr_fun (fun t ht ↦ ?_)
        measurableSet_Ioi.compl
      simp [g_n, hcausal t (not_lt.mp ht)]
    have hunion := hon.union hcompl
    rwa [union_compl_self] at hunion
  have hgn_memLp : ∀ n, MemLp (g_n n) 2 volume := by
    intro n
    refine hg.mono ?_ (.of_forall fun t ↦ ?_)
    · exact (((continuous_const.mul Complex.continuous_ofReal).cexp).aestronglyMeasurable).mul
        hgC.aestronglyMeasurable
    · rcases le_or_gt t 0 with ht | ht
      · simp [g_n, hcausal t ht]
      · dsimp [g_n]
        rw [norm_mul, Complex.norm_exp, Complex.norm_real]
        have hre : (-(ε n : ℂ) * (t : ℂ)).re ≤ 0 := by
          simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
          exact neg_nonpos.mpr (mul_pos (hε_pos n) ht).le
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hre)
  refine ⟨fun n ↦ (hgn_memLp n).toLp (g_n n), ?_, ?_⟩
  · refine (fourierL2.continuous.tendsto _).comp ?_
    rw [realToComplexL2_toLp hg hgC, Metric.tendsto_atTop]
    intro r hr
    have hsq_tend : Tendsto (fun n ↦ ∫ t : ℝ, ‖g_n n t - (g t : ℂ)‖ ^ 2) atTop (𝓝 0) := by
      have hdom := tendsto_integral_of_dominated_convergence
        (F := fun n t ↦ ‖g_n n t - (g t : ℂ)‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
        (fun t ↦ ‖g t‖ ^ 2)
        (fun n ↦ (continuous_pow 2).comp_aestronglyMeasurable
          (((hgn_memLp n).aestronglyMeasurable.sub hgC.aestronglyMeasurable).norm))
        (integrable_norm_sq_of_memLp hg)
        (fun n ↦ .of_forall fun t ↦ by
          rcases le_or_gt t 0 with ht | ht
          · simp [g_n, hcausal t ht]
          · have hexp_le : Real.exp (-ε n * t) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by linarith [mul_pos (hε_pos n) ht])
            have hexp_pos : 0 ≤ Real.exp (-ε n * t) := Real.exp_nonneg _
            have hnorm_eq : ‖g_n n t - (g t : ℂ)‖ = (1 - Real.exp (-ε n * t)) * ‖g t‖ := by
              have hfactor : g_n n t - (g t : ℂ) =
                  (((Real.exp (-ε n * t) - 1 : ℝ) : ℂ)) * (g t : ℂ) := by
                dsimp [g_n]
                have hexpC : Complex.exp (-(ε n : ℂ) * (t : ℂ)) =
                    ((Real.exp (-ε n * t) : ℝ) : ℂ) := by
                  rw [Complex.ofReal_exp]; push_cast; ring_nf
                rw [hexpC]; push_cast; ring
              rw [hfactor, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                abs_sub_comm, abs_of_nonneg (by linarith)]
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hnorm_eq, mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by linarith) (by linarith)))
        (.of_forall fun t ↦ by
          have h1 : Tendsto (fun n ↦ -(ε n : ℂ) * (t : ℂ)) atTop (𝓝 0) := by
            have hc0 : Tendsto (fun n ↦ -(ε n : ℂ)) atTop (𝓝 0) := by
              simpa using ((Complex.continuous_ofReal.tendsto 0).comp hε_tend).neg
            simpa using hc0.mul (tendsto_const_nhds (x := (t : ℂ)))
          have h2 : Tendsto (fun n ↦ Complex.exp (-(ε n : ℂ) * (t : ℂ))) atTop (𝓝 1) := by
            simpa [Function.comp_def, Complex.exp_zero] using
              (Complex.continuous_exp.tendsto 0).comp h1
          have hc : Tendsto (fun n ↦ g_n n t - (g t : ℂ)) atTop (𝓝 0) := by
            simpa [g_n, one_mul, sub_self] using
              (h2.mul (tendsto_const_nhds (x := (g t : ℂ)))).sub
                (tendsto_const_nhds (x := (g t : ℂ)))
          simpa using hc.norm.pow 2)
      simpa using hdom
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsq_tend (r ^ 2) (sq_pos_of_pos hr)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hnorm_sq : ‖(hgn_memLp n).toLp (g_n n) - hgC.toLp (fun t ↦ (g t : ℂ))‖ ^ 2 =
        ∫ t : ℝ, ‖g_n n t - (g t : ℂ)‖ ^ 2 := by
      rw [norm_sq_Lp_two_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hgn_memLp n).toLp (g_n n)) (hgC.toLp (fun t ↦ (g t : ℂ))),
        (hgn_memLp n).coeFn_toLp, hgC.coeFn_toLp] with t hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    have hlt : ‖(hgn_memLp n).toLp (g_n n) - hgC.toLp (fun t ↦ (g t : ℂ))‖ ^ 2 < r ^ 2 := by
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by rw [← hnorm_sq]; positivity)] at hdist
      rwa [hnorm_sq]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le hlt
  · intro n
    filter_upwards [coeFn_fourierL2_toLp (hgn_int n) (hgn_memLp n)] with ξ hξ
    rw [hξ, fourierIntegral_eq, PaleyWiener.oneSidedLaplace_def]
    congr 1
    have hint_ξ : Integrable (fun t : ℝ ↦
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * g_n n t) volume := by
      refine (hgn_int n).bdd_mul ?_ (c := 1) (.of_forall fun t ↦ ?_)
      · exact ((continuous_const.mul Complex.continuous_ofReal).cexp).aestronglyMeasurable
      · rw [Complex.norm_exp]; simp
    have hsplit := (integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint_ξ).symm
    have hcompl : ∫ t in (Ioi (0 : ℝ))ᶜ,
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * g_n n t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        simp [g_n, hcausal t (not_lt.mp ht)]
    rw [hsplit, hcompl, add_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp [g_n, ε]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; ring

/-- Frequency-domain state and source identification: for $0 < \alpha \le 1$,
$\omega, \beta, \nu, x_0 > 0$, and any classical $L^2(\mathbb{R})$ solution $(u, f, y)$ of the
time-fractional parabolic problem, the Fourier transform of $u(x, \cdot)$ satisfies
$\widehat{u}(x, \xi) = \frac{1 - e^{-h(\xi) x}}{z(\xi)} \widehat{f}(\xi)$ almost everywhere for
every $x \ge 0$, and the unknown source satisfies
$\widehat{f}(\xi) = \Lambda(\xi) \widehat{y}(\xi)$ almost everywhere on $\mathbb{R}$. -/
theorem source_identification {α ω β ν x₀ : ℝ} {u : ℝ → ℝ → ℝ} {f y : ℝ → ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀)
    (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y) :
    (∀ x : ℝ, ∀ hx : 0 ≤ x,
      (fourierL2 (realToComplexL2 ((hsol.u_memLp x hx).toLp (u x))) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ (1 - Complex.exp (-charRootH ω β ν α ξ * (x : ℂ))) / freqZ ν α ξ *
          (fourierL2 (realToComplexL2 (hsol.f_memLp.toLp f)) : ℝ → ℂ) ξ) ∧
    ((fourierL2 (realToComplexL2 (hsol.f_memLp.toLp f)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ invSourceSymbol ω β ν x₀ α ξ *
        (fourierL2 (realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y)) : ℝ → ℂ) ξ) := by
  have hpart1 : ∀ x : ℝ, ∀ hx : 0 ≤ x,
      (fourierL2 (realToComplexL2 ((hsol.u_memLp x hx).toLp (u x))) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ (1 - Complex.exp (-charRootH ω β ν α ξ * (x : ℂ))) / freqZ ν α ξ *
          (fourierL2 (realToComplexL2 (hsol.f_memLp.toLp f)) : ℝ → ℂ) ξ := by
    intro x hx
    set uL2 := realToComplexL2 ((hsol.u_memLp x hx).toLp (u x))
    set fL2 := realToComplexL2 (hsol.f_memLp.toLp f)
    obtain ⟨U_n, hU_tend, hU_ae⟩ :=
      exists_damped_fourierL2_approx (hsol.zero_for_nonpos_time x hx) (hsol.u_memLp x hx)
    obtain ⟨F_n, hF_tend, hF_ae⟩ :=
      exists_damped_fourierL2_approx hsol.source_causal hsol.f_memLp
    obtain ⟨ns₁, hns₁_mono, hns₁_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hU_tend).exists_seq_tendsto_ae
    obtain ⟨ns₂, hns₂_mono, hns₂_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp
        (hF_tend.comp hns₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
    set m : ℕ → ℕ := ns₁ ∘ ns₂
    have hm_tend : Tendsto m atTop atTop :=
      hns₁_mono.tendsto_atTop.comp hns₂_mono.tendsto_atTop
    filter_upwards [ae_all_iff.mpr hU_ae, ae_all_iff.mpr hF_ae, hns₁_ae, hns₂_ae]
      with ξ hUξ hFξ hU_lim hF_lim
    have hU_sub : Tendsto (fun j ↦ (fourierL2 (U_n (m j)) : ℝ → ℂ) ξ) atTop
        (𝓝 ((fourierL2 uL2 : ℝ → ℂ) ξ)) :=
      hU_lim.comp hns₂_mono.tendsto_atTop
    set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℕ) + 1 : ℝ)
    have hstep_eq : ∀ j,
        (fourierL2 (U_n (m j)) : ℝ → ℂ) ξ =
          ((1 - Complex.exp (-halfH ω β ν α ((ε (m j) : ℂ) + Complex.I * (ξ : ℂ)) * (x : ℂ))) /
            halfZ ν α ((ε (m j) : ℂ) + Complex.I * (ξ : ℂ))) *
            (fourierL2 (F_n (m j)) : ℝ → ℂ) ξ := by
      intro j
      have hs_pos : 0 < ((ε (m j) : ℂ) + Complex.I * (ξ : ℂ)).re := by
        dsimp [ε]
        simp only [ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im, sub_zero,
          add_zero]
        positivity
      rw [hUξ (m j), hFξ (m j),
        oneSidedLaplace_parabolic_eq hα₀ hα₁ hω hβ hν hsol hs_pos hx]
      ring
    have hm_zero : Tendsto (fun j ↦ (ε (m j) : ℂ) + Complex.I * (ξ : ℂ)) atTop
        (𝓝 (Complex.I * (ξ : ℂ))) := by
      have h0 : Tendsto (ε ∘ m) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hm_tend
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp h0).add tendsto_const_nhds
    have hM_tend := (continuousAt_halfTransfer hω hν hα₀ hα₁ β x ξ).tendsto.comp hm_zero
    have hlim_eq := tendsto_nhds_unique (hU_sub.congr hstep_eq) (hM_tend.mul hF_lim)
    have hZ_eq : halfZ ν α (Complex.I * (ξ : ℂ)) = freqZ ν α ξ := (freqZ_def ν α ξ).symm
    have hH_eq : halfH ω β ν α (Complex.I * (ξ : ℂ)) = charRootH ω β ν α ξ := by
      rw [charRootH_def]; dsimp [halfH]; rw [hZ_eq]
    simpa [hZ_eq, hH_eq] using hlim_eq
  refine ⟨hpart1, ?_⟩
  have hy_eq : (hsol.u_memLp x₀ hx₀.le).toLp (u x₀) = (hsol.y_memLp hx₀.le).toLp y := by
    apply Lp.ext
    filter_upwards [(hsol.u_memLp x₀ hx₀.le).coeFn_toLp, (hsol.y_memLp hx₀.le).coeFn_toLp]
      with t h1 h2
    rw [h1, h2, hsol.obs_eq_all hx₀.le t]
  filter_upwards [hpart1 x₀ hx₀.le] with ξ hξ
  rw [hy_eq] at hξ
  rw [hξ, invSourceSymbol_def]
  have hz_ne := freqZ_ne_zero (ξ := ξ) hν hα₀ hα₁
  have hden_ne := one_sub_cexp_neg_charRootH_ne_zero (ξ := ξ) hω hβ hν hx₀ hα₀ hα₁
  rw [← mul_assoc, div_mul_div_cancel₀ hden_ne, div_self hz_ne, one_mul]

/-! ### Unbounded Inverse Source Operator and Theorem 2 (Hadamard Ill-Posedness) -/

/-- Canonical unbounded frequency-domain inverse source operator
$\widehat{y} \mapsto \Lambda \widehat{y}$ on its maximal $L^2(\mathbb{R})$ domain
$\{\widehat{y} \in L^2(\mathbb{R}) \mid \Lambda \widehat{y} \in L^2(\mathbb{R})\}$. -/
def invSourceFreqPMap (ω β ν x₀ α : ℝ) :
    Lp (α := ℝ) ℂ 2 volume →ₗ.[ℂ] Lp (α := ℝ) ℂ 2 volume where
  domain :=
    { carrier := {yHat | MemLp (fun ξ ↦ invSourceSymbol ω β ν x₀ α ξ * (yHat : ℝ → ℂ) ξ) 2 volume}
      zero_mem' := by
        refine MemLp.zero.ae_eq ?_
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ hξ
        rw [Pi.zero_apply, hξ, Pi.zero_apply, mul_zero]
      add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
        refine (hy₁.add hy₂).ae_eq ?_
        filter_upwards [Lp.coeFn_add y₁ y₂] with ξ hξ
        rw [Pi.add_apply, hξ, Pi.add_apply, mul_add]
      smul_mem' := fun c {y} hy ↦ by
        refine (hy.const_smul c).ae_eq ?_
        filter_upwards [Lp.coeFn_smul c y] with ξ hξ
        rw [Pi.smul_apply, hξ, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
  toFun :=
    { toFun := fun yHat ↦
        yHat.2.toLp (fun ξ ↦ invSourceSymbol ω β ν x₀ α ξ * (yHat.1 : ℝ → ℂ) ξ)
      map_add' := fun y₁ y₂ ↦ by
        apply Lp.ext
        filter_upwards [(y₁ + y₂).2.coeFn_toLp, Lp.coeFn_add (y₁.2.toLp _) (y₂.2.toLp _),
          y₁.2.coeFn_toLp, y₂.2.coeFn_toLp, Lp.coeFn_add y₁.1 y₂.1]
          with ξ hsum hadd h1 h2 hy_add
        rw [hsum, hadd, Pi.add_apply, h1, h2]
        change invSourceSymbol ω β ν x₀ α ξ * ((y₁.1 + y₂.1 : Lp ℂ 2 volume) : ℝ → ℂ) ξ = _
        rw [hy_add, Pi.add_apply, mul_add]
      map_smul' := fun c y ↦ by
        apply Lp.ext
        filter_upwards [(c • y).2.coeFn_toLp, Lp.coeFn_smul c (y.2.toLp _),
          y.2.coeFn_toLp, Lp.coeFn_smul c y.1] with ξ hsm1 hsm2 hy hcy
        rw [hsm1, RingHom.id_apply, hsm2, Pi.smul_apply, hy]
        change invSourceSymbol ω β ν x₀ α ξ * ((c • y.1 : Lp ℂ 2 volume) : ℝ → ℂ) ξ = _
        rw [hcy, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }

/-- Characterization of the maximal $L^2(\mathbb{R})$ domain of `invSourceFreqPMap`. -/
theorem mem_domain_invSourceFreqPMap_iff {ω β ν x₀ α : ℝ}
    {yHat : Lp (α := ℝ) ℂ 2 volume} :
    yHat ∈ (invSourceFreqPMap ω β ν x₀ α).domain ↔
      MemLp (fun ξ ↦ invSourceSymbol ω β ν x₀ α ξ * (yHat : ℝ → ℂ) ξ) 2 volume := by
  unfold invSourceFreqPMap; rfl

/-- Almost-everywhere evaluation of `invSourceFreqPMap` as pointwise multiplication by
`invSourceSymbol`. -/
theorem coeFn_invSourceFreqPMap (ω β ν x₀ α : ℝ)
    (yHat : (invSourceFreqPMap ω β ν x₀ α).domain) :
    (invSourceFreqPMap ω β ν x₀ α yHat : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ invSourceSymbol ω β ν x₀ α ξ * (yHat.1 : ℝ → ℂ) ξ :=
  (mem_domain_invSourceFreqPMap_iff.mp yHat.2).coeFn_toLp

/-- Canonical unbounded time-domain inverse source operator
$y \mapsto \mathcal{F}^{-1}(\Lambda \mathcal{F} y)$ on its maximal $L^2(\mathbb{R})$ domain. -/
def invSourcePMap (ω β ν x₀ α : ℝ) :
    Lp (α := ℝ) ℂ 2 volume →ₗ.[ℂ] Lp (α := ℝ) ℂ 2 volume where
  domain := (invSourceFreqPMap ω β ν x₀ α).domain.comap fourierL2.toLinearMap
  toFun :=
    { toFun := fun y ↦ fourierInvL2 (invSourceFreqPMap ω β ν x₀ α ⟨fourierL2 y.1, y.2⟩)
      map_add' := fun y₁ y₂ ↦ by
        have heq : (⟨fourierL2 (y₁ + y₂).1, (y₁ + y₂).2⟩ :
            (invSourceFreqPMap ω β ν x₀ α).domain) =
            ⟨fourierL2 y₁.1, y₁.2⟩ + ⟨fourierL2 y₂.1, y₂.2⟩ := by
          ext1; exact map_add fourierL2 y₁.1 y₂.1
        rw [heq, (invSourceFreqPMap ω β ν x₀ α).map_add, fourierInvL2.map_add]
      map_smul' := fun c y ↦ by
        have heq : (⟨fourierL2 (c • y).1, (c • y).2⟩ :
            (invSourceFreqPMap ω β ν x₀ α).domain) = c • ⟨fourierL2 y.1, y.2⟩ := by
          ext1; exact map_smul fourierL2 c y.1
        rw [heq, (invSourceFreqPMap ω β ν x₀ α).map_smul, fourierInvL2.map_smul]; rfl }

/-- Characterization of the domain of `invSourcePMap` via `fourierL2`. -/
theorem mem_domain_invSourcePMap_iff {ω β ν x₀ α : ℝ} {y : Lp (α := ℝ) ℂ 2 volume} :
    y ∈ (invSourcePMap ω β ν x₀ α).domain ↔
      fourierL2 y ∈ (invSourceFreqPMap ω β ν x₀ α).domain := by
  unfold invSourcePMap; rfl

/-- Explicit action of `invSourcePMap` via `fourierL2`, `invSourceFreqPMap`, and
`fourierInvL2`. -/
theorem invSourcePMap_apply (ω β ν x₀ α : ℝ) (y : (invSourcePMap ω β ν x₀ α).domain) :
    invSourcePMap ω β ν x₀ α y =
      fourierInvL2 (invSourceFreqPMap ω β ν x₀ α
        ⟨fourierL2 y.1, mem_domain_invSourcePMap_iff.mp y.2⟩) := by
  unfold invSourcePMap; rfl

/-- Frequency representation $\mathcal{F}(T y) = \Lambda \widehat{y}$ for every element $y$ in the
domain of `invSourcePMap`. -/
theorem fourierL2_invSourcePMap (ω β ν x₀ α : ℝ) (y : (invSourcePMap ω β ν x₀ α).domain) :
    fourierL2 (invSourcePMap ω β ν x₀ α y) =
      invSourceFreqPMap ω β ν x₀ α ⟨fourierL2 y.1, mem_domain_invSourcePMap_iff.mp y.2⟩ := by
  rw [invSourcePMap_apply, fourierL2_fourierInvL2]

/-- For every classical $L^2(\mathbb{R})$ solution $(u, f, y)$ of the parabolic problem, the exact
observation $y$ belongs to the domain of `invSourcePMap`. -/
theorem parabolicSolution_mem_domain_invSourcePMap {α ω β ν x₀ : ℝ} {u : ℝ → ℝ → ℝ}
    {f y : ℝ → ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y) :
    realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y) ∈ (invSourcePMap ω β ν x₀ α).domain := by
  rw [mem_domain_invSourcePMap_iff, mem_domain_invSourceFreqPMap_iff]
  exact (Lp.memLp (fourierL2 (realToComplexL2 (hsol.f_memLp.toLp f)))).ae_eq
    (source_identification hα₀ hα₁ hω hβ hν hx₀ hsol).2

/-- On every classical $L^2(\mathbb{R})$ solution $(u, f, y)$ of the parabolic problem,
`invSourcePMap` recovers the exact source $f$ from the interior observation $y$. -/
theorem invSourcePMap_parabolicSolution_eq {α ω β ν x₀ : ℝ} {u : ℝ → ℝ → ℝ}
    {f y : ℝ → ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y) :
    invSourcePMap ω β ν x₀ α ⟨realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y),
      parabolicSolution_mem_domain_invSourcePMap hα₀ hα₁ hω hβ hν hx₀ hsol⟩ =
      realToComplexL2 (hsol.f_memLp.toLp f) := by
  apply fourierL2.injective
  rw [fourierL2_invSourcePMap]
  apply Lp.ext
  exact (coeFn_invSourceFreqPMap ω β ν x₀ α _).trans
    (source_identification hα₀ hα₁ hω hβ hν hx₀ hsol).2.symm

/-- Frequency-domain $L^2(\mathbb{R})$ error identity:
$\|\widehat{f} - \widehat{f_\delta}\|_{L^2(\mathbb{R})} =
\|\Lambda(\widehat{y} - \widehat{y_\delta})\|_{L^2(\mathbb{R})}$. -/
theorem norm_fourierL2_invSourcePMap_sub (ω β ν x₀ α : ℝ)
    (y yδ : (invSourcePMap ω β ν x₀ α).domain) :
    ‖fourierL2 (invSourcePMap ω β ν x₀ α y) - fourierL2 (invSourcePMap ω β ν x₀ α yδ)‖ =
      ‖invSourceFreqPMap ω β ν x₀ α ⟨fourierL2 y.1 - fourierL2 yδ.1,
        (invSourceFreqPMap ω β ν x₀ α).domain.sub_mem
          (mem_domain_invSourcePMap_iff.mp y.2) (mem_domain_invSourcePMap_iff.mp yδ.2)⟩‖ := by
  rw [fourierL2_invSourcePMap, fourierL2_invSourcePMap]
  congr 1
  exact (map_sub (invSourceFreqPMap ω β ν x₀ α).toFun
    ⟨fourierL2 y.1, mem_domain_invSourcePMap_iff.mp y.2⟩
    ⟨fourierL2 yδ.1, mem_domain_invSourcePMap_iff.mp yδ.2⟩).symm

/-- High-frequency noise amplification by real-valued perturbations: for any noise bound
$\delta > 0$, any data $y$ in the domain of `invSourcePMap`, and any threshold $M \in \mathbb{R}$,
there exists a real-valued perturbation `pert` in $L^2(\mathbb{R}; \mathbb{R})$ with
$\|\text{pert}\|_{L^2} \le \delta$ such that $y + \text{pert}$ remains in the domain of
`invSourcePMap` while the reconstructed source error exceeds $M$. -/
theorem exists_real_perturbation_invSourcePMap_gt {α ω β ν x₀ δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀)
    (hδ : 0 < δ) (y : (invSourcePMap ω β ν x₀ α).domain) (M : ℝ) :
    ∃ (pert : Lp (α := ℝ) ℝ 2 volume)
      (hmem : y.1 + realToComplexL2 pert ∈ (invSourcePMap ω β ν x₀ α).domain),
      ‖pert‖ ≤ δ ∧
        M < ‖invSourcePMap ω β ν x₀ α y -
          invSourcePMap ω β ν x₀ α ⟨y.1 + realToComplexL2 pert, hmem⟩‖ := by
  set M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by dsimp [M']; positivity
  set K : ℝ := max 1 (((4 * M') / δ) ^ (1 / α))
  have hK_ge_one : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge_one
  have hK_amp : M' ≤ (K ^ α / 2) * (δ / 2) := by
    have hbase_pos : 0 < (4 * M') / δ := by positivity
    have hle : ((4 * M') / δ) ^ (1 / α) ≤ K := le_max_right _ _
    have hrpow : (4 * M') / δ ≤ K ^ α := by
      calc
        (4 * M') / δ = (((4 * M') / δ) ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hα₀.ne', Real.rpow_one]
        _ ≤ K ^ α := Real.rpow_le_rpow (by positivity) hle hα₀.le
    have hmul := mul_le_mul_of_nonneg_right hrpow (by positivity : 0 ≤ δ / 4)
    have hsimp : (4 * M') / δ * (δ / 4) = M' := by field_simp [hδ.ne']
    rw [hsimp] at hmul; linarith
  set S : Set ℝ := Ioo K (K + 1) ∪ Ioo (-(K + 1)) (-K)
  have hS_meas : MeasurableSet S := measurableSet_Ioo.union measurableSet_Ioo
  have hdisj : Disjoint (Ioo K (K + 1)) (Ioo (-(K + 1)) (-K)) := by
    refine Set.disjoint_left.mpr fun ξ h1 h2 ↦ ?_
    linarith [h1.1, h2.2]
  have hvol_pos : volume (Ioo K (K + 1)) = 1 := by
    rw [Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one]
  have hvol_neg : volume (Ioo (-(K + 1)) (-K)) = 1 := by
    rw [Real.volume_Ioo, show -K - -(K + 1) = (1 : ℝ) by ring, ENNReal.ofReal_one]
  have hvol_S : volume S = 2 := by
    rw [measure_union hdisj measurableSet_Ioo, hvol_pos, hvol_neg]; norm_num
  have hvol_lt_top : volume S < ⊤ := by rw [hvol_S]; exact ENNReal.ofNat_lt_top
  set c : ℂ := ((δ / 2 : ℝ) : ℂ)
  set gHat : ℝ → ℂ := S.indicator fun _ ↦ c
  have hgHat₁ : Integrable gHat volume :=
    (integrableOn_const (hs := hvol_lt_top.ne)).integrable_indicator hS_meas
  have hgHat₂ : MemLp gHat 2 volume :=
    memLp_indicator_const 2 hS_meas.nullMeasurableSet c (Or.inr hvol_lt_top.ne)
  set gHatL2 : Lp (α := ℝ) ℂ 2 volume := hgHat₂.toLp gHat
  have hgHat_norm : ‖gHatL2‖ ≤ δ := by
    have hsq : ‖gHatL2‖ ^ 2 ≤ δ ^ 2 := by
      rw [norm_sq_Lp_two_eq_integral]
      have hcongr : (∫ ξ : ℝ, ‖(gHatL2 : ℝ → ℂ) ξ‖ ^ 2) =
          ∫ ξ : ℝ, S.indicator (fun _ : ℝ ↦ (δ / 2) ^ 2) ξ := by
        refine integral_congr_ae ?_
        filter_upwards [hgHat₂.coeFn_toLp] with ξ hξ
        rw [hξ]
        by_cases hmemS : ξ ∈ S
        · simp [gHat, c, hmemS, Real.norm_eq_abs, abs_of_pos hδ]
        · simp [gHat, hmemS]
      rw [hcongr, integral_indicator hS_meas, setIntegral_const, smul_eq_mul, measureReal_def,
        hvol_S, ENNReal.toReal_ofNat]
      nlinarith
    exact le_of_sq_le_sq hsq hδ.le
  set ψ : Lp (α := ℝ) ℂ 2 volume := fourierInvL2 gHatL2
  have hre_mem : MemLp (fun t : ℝ ↦ ((ψ : ℝ → ℂ) t).re) 2 volume :=
    Complex.reCLM.lipschitzWith.comp_memLp (by simp) (Lp.memLp ψ)
  set pert : Lp (α := ℝ) ℝ 2 volume := hre_mem.toLp (fun t ↦ ((ψ : ℝ → ℂ) t).re)
  have him_zero : ∀ t : ℝ, (fourierAntitransformIntegral gHat t).im = 0 := by
    intro t
    rw [fourierAntitransformIntegral_eq]
    have hexp_cont : Continuous (fun ξ : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    have hexp_int : Integrable (fun ξ : ℝ ↦
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * gHat ξ) volume := by
      refine hgHat₁.bdd_mul hexp_cont.aestronglyMeasurable (c := 1) (.of_forall fun ξ ↦ ?_)
      rw [Complex.norm_exp]
      have hre : (Complex.I * (ξ : ℂ) * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
      simp [hre]
    have h_odd_int : ∫ ξ : ℝ, (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * gHat ξ).im = 0 := by
      set q : ℝ → ℝ := fun ξ ↦ (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * gHat ξ).im
      have hneg_S : ∀ ξ : ℝ, -ξ ∈ S ↔ ξ ∈ S := by
        intro ξ
        simp only [S, mem_union, mem_Ioo]
        constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · right; constructor <;> linarith
        · left; constructor <;> linarith
        · right; constructor <;> linarith
        · left; constructor <;> linarith
      have hgHat_even : ∀ ξ : ℝ, gHat (-ξ) = gHat ξ := fun ξ ↦ by
        by_cases hξ : ξ ∈ S
        · simp [gHat, hξ, (hneg_S ξ).mpr hξ]
        · have hn : -ξ ∉ S := fun hm ↦ hξ ((hneg_S ξ).mp hm)
          simp [gHat, hξ, hn]
      have hgHat_im : ∀ ξ : ℝ, (gHat ξ).im = 0 := fun ξ ↦ by
        by_cases hξ : ξ ∈ S <;> simp [gHat, c, hξ]
      have hq_eq : ∀ ξ : ℝ, q ξ = Real.sin (ξ * t) * (gHat ξ).re := by
        intro ξ
        dsimp [q]
        rw [Complex.mul_im, hgHat_im ξ, mul_zero, zero_add, Complex.exp_im]
        have hre : (Complex.I * (ξ : ℂ) * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
        have him : (Complex.I * (ξ : ℂ) * (t : ℂ)).im = ξ * t := by simp [Complex.mul_im]
        rw [hre, him, Real.exp_zero, one_mul]
      have hq_odd : ∀ ξ : ℝ, q (-ξ) = -q ξ := by
        intro ξ
        rw [hq_eq (-ξ), hq_eq ξ, hgHat_even ξ, neg_mul, Real.sin_neg, neg_mul]
      have h1 : ∫ ξ : ℝ, q (-ξ) = ∫ ξ : ℝ, q ξ := integral_neg_eq_self q volume
      have h2 : ∫ ξ : ℝ, q (-ξ) = -(∫ ξ : ℝ, q ξ) := by
        simp_rw [hq_odd]; exact integral_neg q
      linarith
    have him_comm : (∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * gHat ξ).im =
        ∫ ξ : ℝ, (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * gHat ξ).im :=
      (Complex.imCLM.integral_comp_comm hexp_int).symm
    have hpref : (1 / √(2 * Real.pi) : ℂ) = (((1 / √(2 * Real.pi)) : ℝ) : ℂ) := by simp
    rw [hpref, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      him_comm, h_odd_int, mul_zero]
  have hpert_eq : realToComplexL2 pert = ψ := by
    apply Lp.ext
    filter_upwards [coeFn_realToComplexL2 pert, hre_mem.coeFn_toLp,
      coeFn_fourierInvL2_toLp hgHat₁ hgHat₂] with t h1 h2 h3
    rw [h1, h2]
    apply Complex.ext
    · simp
    · change 0 = ((ψ : ℝ → ℂ) t).im
      rw [h3, him_zero t]
  have hgHat_dom : gHatL2 ∈ (invSourceFreqPMap ω β ν x₀ α).domain := by
    rw [mem_domain_invSourceFreqPMap_iff]
    have hcont := continuous_invSourceSymbol (x₀ := x₀) hω hβ hν hx₀ hα₀ hα₁
    obtain ⟨C_Λ, hC_Λ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-(K + 1)) (K + 1)) hcont.continuousOn
    refine (hgHat₂.const_smul (max C_Λ 0)).mono ?_ ?_
    · exact hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable gHatL2)
    · filter_upwards [hgHat₂.coeFn_toLp] with ξ hξ
      rw [hξ, Pi.smul_apply, norm_mul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (le_max_right C_Λ 0)]
      by_cases hmemS : ξ ∈ S
      · have hIcc : ξ ∈ Icc (-(K + 1)) (K + 1) := by
          rcases hmemS with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
        exact mul_le_mul_of_nonneg_right ((hC_Λ ξ hIcc).trans (le_max_left _ _)) (norm_nonneg _)
      · simp [gHat, hmemS]
  have hψ_dom : realToComplexL2 pert ∈ (invSourcePMap ω β ν x₀ α).domain := by
    rw [mem_domain_invSourcePMap_iff, hpert_eq, fourierL2_fourierInvL2]
    exact hgHat_dom
  have hsum_dom : y.1 + realToComplexL2 pert ∈ (invSourcePMap ω β ν x₀ α).domain :=
    (invSourcePMap ω β ν x₀ α).domain.add_mem y.2 hψ_dom
  refine ⟨pert, hsum_dom, ?_, ?_⟩
  · rw [← norm_realToComplexL2, hpert_eq, norm_fourierInvL2]
    exact hgHat_norm
  · have hsub_eq : invSourcePMap ω β ν x₀ α y -
        invSourcePMap ω β ν x₀ α ⟨y.1 + realToComplexL2 pert, hsum_dom⟩ =
        -invSourcePMap ω β ν x₀ α ⟨realToComplexL2 pert, hψ_dom⟩ := by
      have hadd := (invSourcePMap ω β ν x₀ α).map_add y ⟨realToComplexL2 pert, hψ_dom⟩
      change invSourcePMap ω β ν x₀ α y -
        invSourcePMap ω β ν x₀ α (y + ⟨realToComplexL2 pert, hψ_dom⟩) =
        -invSourcePMap ω β ν x₀ α ⟨realToComplexL2 pert, hψ_dom⟩
      rw [hadd]; abel
    rw [hsub_eq, norm_neg, ← norm_fourierL2, fourierL2_invSourcePMap]
    have hf_eq : (⟨fourierL2 (realToComplexL2 pert), mem_domain_invSourcePMap_iff.mp hψ_dom⟩ :
        (invSourceFreqPMap ω β ν x₀ α).domain) = ⟨gHatL2, hgHat_dom⟩ := by
      ext1; simp [hpert_eq, ψ]
    rw [hf_eq]
    have hamp_sq : M' ^ 2 ≤ ‖invSourceFreqPMap ω β ν x₀ α ⟨gHatL2, hgHat_dom⟩‖ ^ 2 := by
      rw [norm_sq_Lp_two_eq_integral]
      set outL2 := invSourceFreqPMap ω β ν x₀ α ⟨gHatL2, hgHat_dom⟩
      have hout_int : Integrable (fun ξ : ℝ ↦ ‖(outL2 : ℝ → ℂ) ξ‖ ^ 2) volume :=
        integrable_norm_sq_of_memLp (Lp.memLp outL2)
      have h_int_nonneg : 0 ≤ᵐ[volume] fun ξ : ℝ ↦ ‖(outL2 : ℝ → ℂ) ξ‖ ^ 2 :=
        .of_forall fun _ ↦ sq_nonneg _
      have h_set_le : ∫ ξ in Ioo K (K + 1), ‖(outL2 : ℝ → ℂ) ξ‖ ^ 2 ≤
          ∫ ξ : ℝ, ‖(outL2 : ℝ → ℂ) ξ‖ ^ 2 :=
        setIntegral_le_integral hout_int h_int_nonneg
      refine le_trans ?_ h_set_le
      have hvol_pos_ne : volume (Ioo K (K + 1)) ≠ ⊤ := by
        rw [hvol_pos]; exact ENNReal.one_ne_top
      have h_const_le : ∫ _ in Ioo K (K + 1), M' ^ 2 ≤
          ∫ ξ in Ioo K (K + 1), ‖(outL2 : ℝ → ℂ) ξ‖ ^ 2 := by
        refine integral_mono_ae (integrableOn_const (hs := hvol_pos_ne)) hout_int.integrableOn ?_
        filter_upwards [ae_restrict_of_ae
            (coeFn_invSourceFreqPMap ω β ν x₀ α ⟨gHatL2, hgHat_dom⟩),
          ae_restrict_of_ae hgHat₂.coeFn_toLp, ae_restrict_mem measurableSet_Ioo]
          with ξ hout hgξ hξ_mem
        rw [hout, hgξ]
        have hS_in : ξ ∈ S := Or.inl hξ_mem
        have hg_val : gHat ξ = c := by simp [gHat, hS_in]
        rw [hg_val, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < δ / 2)]
        have hξ_ge : K ≤ |ξ| := hξ_mem.1.le.trans (le_abs_self ξ)
        have hΛ_ge : K ^ α / 2 ≤ ‖invSourceSymbol ω β ν x₀ α ξ‖ := by
          calc
            K ^ α / 2 ≤ |ξ| ^ α / 2 :=
              div_le_div_of_nonneg_right (Real.rpow_le_rpow hK_pos.le hξ_ge hα₀.le)
                (by positivity)
            _ ≤ ‖invSourceSymbol ω β ν x₀ α ξ‖ :=
              half_abs_rpow_le_norm_invSourceSymbol hω hβ hν hx₀ hα₀ hα₁
        have hprod_ge : M' ≤ ‖invSourceSymbol ω β ν x₀ α ξ‖ * (δ / 2) :=
          hK_amp.trans (mul_le_mul_of_nonneg_right hΛ_ge (by positivity))
        exact pow_le_pow_left₀ hM'_pos.le hprod_ge 2
      simpa [setIntegral_const, measureReal_def, hvol_pos] using h_const_le
    have hnorm_ge : M' ≤ ‖invSourceFreqPMap ω β ν x₀ α ⟨gHatL2, hgHat_dom⟩‖ :=
      le_of_sq_le_sq hamp_sq (norm_nonneg _)
    have hM_lt : M < M' := by dsimp [M']; linarith [le_max_left M 0]
    exact lt_of_lt_of_le hM_lt hnorm_ge

/-- Discontinuity of the time-domain inverse source operator `invSourcePMap` in the $L^2$
subspace topology (Hadamard ill-posedness). -/
theorem not_continuous_invSourcePMap {α ω β ν x₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀) :
    ¬ Continuous (invSourcePMap ω β ν x₀ α) := by
  intro hcont
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : (invSourcePMap ω β ν x₀ α).domain)))
      1 one_pos
  obtain ⟨pert, hmem, hpert_le, hgt⟩ :=
    exists_real_perturbation_invSourcePMap_gt hα₀ hα₁ hω hβ hν hx₀ (half_pos hδ_pos) 0 1
  set w : (invSourcePMap ω β ν x₀ α).domain := ⟨(0 : (invSourcePMap ω β ν x₀ α).domain).1 +
    realToComplexL2 pert, hmem⟩
  have hw_dist : dist w 0 < δ := by
    rw [Subtype.dist_eq, Submodule.coe_zero, dist_zero_right]
    change ‖(0 : Lp (α := ℝ) ℂ 2 volume) + realToComplexL2 pert‖ < δ
    rw [zero_add, norm_realToComplexL2]; linarith
  have h0 : invSourcePMap ω β ν x₀ α 0 = 0 := (invSourcePMap ω β ν x₀ α).map_zero
  have hout_lt : ‖invSourcePMap ω β ν x₀ α w‖ < 1 := by
    have h := hδ_ball hw_dist; rwa [h0, dist_zero_right] at h
  have hout_gt : 1 < ‖invSourcePMap ω β ν x₀ α w‖ := by
    rwa [h0, zero_sub, norm_neg] at hgt
  linarith

/-- Discontinuity of the frequency-domain inverse source operator `invSourceFreqPMap` in the $L^2$
subspace topology. -/
theorem not_continuous_invSourceFreqPMap {α ω β ν x₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀) :
    ¬ Continuous (invSourceFreqPMap ω β ν x₀ α) := by
  intro hcont
  apply not_continuous_invSourcePMap hα₀ hα₁ hω hβ hν hx₀
  have hsub : Continuous (fun y : (invSourcePMap ω β ν x₀ α).domain ↦
      (⟨fourierL2 y.1, mem_domain_invSourcePMap_iff.mp y.2⟩ :
        (invSourceFreqPMap ω β ν x₀ α).domain)) :=
    (fourierL2.continuous.comp continuous_subtype_val).subtype_mk _
  exact (fourierInvL2.continuous.comp (hcont.comp hsub)).congr fun y ↦
    (invSourcePMap_apply ω β ν x₀ α y).symm

/-- Ill-posedness of inverse source identification in the sense of Hadamard: for
$0 < \alpha \le 1$ and $\omega, \beta, \nu, x_0 > 0$, the inverse source problem satisfies the
$L^2$ frequency error identity, admits arbitrarily large output errors under arbitrarily small
real-valued $L^2(\mathbb{R})$ measurement perturbations, and has discontinuous inverse operators in
both the time and frequency domains. -/
theorem source_identification_ill_posed {α ω β ν x₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀) :
    (∀ y yδ : (invSourcePMap ω β ν x₀ α).domain,
      ‖fourierL2 (invSourcePMap ω β ν x₀ α y) - fourierL2 (invSourcePMap ω β ν x₀ α yδ)‖ =
        ‖invSourceFreqPMap ω β ν x₀ α ⟨fourierL2 y.1 - fourierL2 yδ.1,
          (invSourceFreqPMap ω β ν x₀ α).domain.sub_mem
            (mem_domain_invSourcePMap_iff.mp y.2) (mem_domain_invSourcePMap_iff.mp yδ.2)⟩‖) ∧
    (∀ δ > 0, ∀ y : (invSourcePMap ω β ν x₀ α).domain, ∀ M : ℝ,
      ∃ (pert : Lp (α := ℝ) ℝ 2 volume)
        (hmem : y.1 + realToComplexL2 pert ∈ (invSourcePMap ω β ν x₀ α).domain),
        ‖pert‖ ≤ δ ∧
          M < ‖invSourcePMap ω β ν x₀ α y -
            invSourcePMap ω β ν x₀ α ⟨y.1 + realToComplexL2 pert, hmem⟩‖) ∧
    ¬ Continuous (invSourcePMap ω β ν x₀ α) ∧
    ¬ Continuous (invSourceFreqPMap ω β ν x₀ α) :=
  ⟨norm_fourierL2_invSourcePMap_sub ω β ν x₀ α,
    fun _ hδ y M ↦ exists_real_perturbation_invSourcePMap_gt hα₀ hα₁ hω hβ hν hx₀ hδ y M,
    not_continuous_invSourcePMap hα₀ hα₁ hω hβ hν hx₀,
    not_continuous_invSourceFreqPMap hα₀ hα₁ hω hβ hν hx₀⟩

end Papers.arxiv_2604_03055
