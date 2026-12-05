module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Akers, Ryan P. Creedon, "Sheets of
   Spectral Data of Stokes Waves in Weakly Nonlinear Models", arXiv:2603.14090,
   https://arxiv.org/abs/2603.14090. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Dispersion Models and Velocities for Weakly Nonlinear Unidirectional Waves

Formalizes Section 1 (Table 1) and Section 2.1 of Akers and Creedon
(`arXiv:2603.14090`): linear dispersion relations $\omega(k)$ for weakly nonlinear models
$u_t + L u + (u^2)_x = 0$, phase and group velocities, traveling-frame group velocities, and
concrete models (Kawahara, Whitham, Capillary–Whitham, and Akers–Milewski).
-/

@[expose] public section

namespace Papers.arxiv_2603_14090

open Filter Topology

/-- A linear dispersion relation $\omega : \mathbb{R} \to \mathbb{R}$ for a unidirectional model
$u_t + L u + (u^2)_x = 0$ with Fourier symbol $\hat{L}(k) = i \omega(k)$. Real-valuedness of
physical waves requires $\omega$ to be odd. -/
@[ext]
structure DispersionModel where
  /-- Linear dispersion relation $\omega(k)$. -/
  ω : ℝ → ℝ
  /-- Oddness condition $\omega(-k) = -\omega(k)$ ensuring real-valued evolution. -/
  odd : ∀ k : ℝ, ω (-k) = -ω k

@[simp]
theorem DispersionModel.odd_apply (M : DispersionModel) (k : ℝ) : M.ω (-k) = -M.ω k :=
  M.odd k

@[simp]
theorem DispersionModel.map_zero (M : DispersionModel) : M.ω 0 = 0 := by
  have h := M.odd 0
  simp at h
  linarith

/-- Linear phase velocity $c_p(k) = \omega(k) / k$. -/
noncomputable def phaseVel (ω : ℝ → ℝ) (k : ℝ) : ℝ :=
  ω k / k

theorem phaseVel_def (ω : ℝ → ℝ) : phaseVel ω = fun k ↦ ω k / k := rfl

@[simp]
theorem phaseVel_apply (ω : ℝ → ℝ) (k : ℝ) : phaseVel ω k = ω k / k := rfl

/-- Carrier wave phase velocity $c_0 = c_p(1) = \omega(1)$ for wavenumber $k = 1$. -/
def carrierVel (ω : ℝ → ℝ) : ℝ :=
  ω 1

@[simp]
theorem carrierVel_def (ω : ℝ → ℝ) : carrierVel ω = ω 1 := rfl

theorem phaseVel_one (ω : ℝ → ℝ) : phaseVel ω 1 = carrierVel ω := by
  simp [phaseVel, carrierVel]

/-- Linear group velocity $c_g(k) = \omega'(k)$. -/
noncomputable def groupVel (ω : ℝ → ℝ) (k : ℝ) : ℝ :=
  deriv ω k

theorem groupVel_def (ω : ℝ → ℝ) : groupVel ω = deriv ω := rfl

@[simp]
theorem groupVel_apply (ω : ℝ → ℝ) (k : ℝ) : groupVel ω k = deriv ω k := rfl

/-- Group velocity in the traveling frame moving at carrier speed $c_0 = \omega(1)$:
$\tilde{c}_g(k) = c_g(k) - c_0 = \omega'(k) - \omega(1)$. -/
noncomputable def relGroupVel (ω : ℝ → ℝ) (k : ℝ) : ℝ :=
  groupVel ω k - carrierVel ω

theorem relGroupVel_def (ω : ℝ → ℝ) : relGroupVel ω = fun k ↦ deriv ω k - ω 1 := rfl

@[simp]
theorem relGroupVel_apply (ω : ℝ → ℝ) (k : ℝ) : relGroupVel ω k = deriv ω k - ω 1 := rfl

/-- Second derivative $\omega''(k)$ of the dispersion relation. -/
noncomputable def secondDerivDisp (ω : ℝ → ℝ) (k : ℝ) : ℝ :=
  deriv (deriv ω) k

theorem secondDerivDisp_def (ω : ℝ → ℝ) : secondDerivDisp ω = deriv (deriv ω) := rfl

@[simp]
theorem secondDerivDisp_apply (ω : ℝ → ℝ) (k : ℝ) : secondDerivDisp ω k = deriv (deriv ω) k := rfl

/-- Evenness of the derivative of an odd differentiable dispersion relation:
$\omega'(-k) = \omega'(k)$. -/
theorem deriv_odd_even {ω : ℝ → ℝ} (hodd : ∀ x, ω (-x) = -ω x) {k : ℝ}
    (hdiff : DifferentiableAt ℝ ω k) :
    deriv ω (-k) = deriv ω k := by
  have hdiff_neg : DifferentiableAt ℝ ω (-k) := by
    have hfn : ω = fun x ↦ -ω (-x) := by
      ext x
      rw [hodd, neg_neg]
    rw [hfn]
    have hdiff' : DifferentiableAt ℝ ω (-(-k)) := by simpa using hdiff
    exact (hdiff'.comp (-k) (hasDerivAt_neg (-k)).differentiableAt).neg
  have hcomp : HasDerivAt (fun x ↦ ω (-x)) (deriv ω (-k) * (-1)) k :=
    HasDerivAt.comp k hdiff_neg.hasDerivAt (hasDerivAt_neg k)
  have heq : (fun x ↦ ω (-x)) = fun x ↦ -ω x := funext hodd
  have hneg : HasDerivAt (fun x ↦ -ω x) (-deriv ω k) k := hdiff.hasDerivAt.neg
  rw [heq] at hcomp
  have huniq := hcomp.unique hneg
  linarith

theorem relGroupVel_neg_of_odd {ω : ℝ → ℝ} (hodd : ∀ x, ω (-x) = -ω x) {k : ℝ}
    (hdiff : DifferentiableAt ℝ ω k) :
    relGroupVel ω (-k) = relGroupVel ω k := by
  simp only [relGroupVel_apply, deriv_odd_even hodd hdiff]

/-! ### Concrete Dispersion Models (Table 1) -/

/-- Kawahara dispersion relation $\omega(k) = a k^3 + b k^5$ (Table 1). -/
def kawaharaDispersion (a b k : ℝ) : ℝ :=
  a * k ^ 3 + b * k ^ 5

@[simp]
theorem kawaharaDispersion_apply (a b k : ℝ) :
    kawaharaDispersion a b k = a * k ^ 3 + b * k ^ 5 := rfl

theorem kawaharaDispersion_odd (a b k : ℝ) :
    kawaharaDispersion a b (-k) = -kawaharaDispersion a b k := by
  simp only [kawaharaDispersion]
  ring

/-- Kawahara dispersion model. -/
def kawaharaModel (a b : ℝ) : DispersionModel where
  ω := kawaharaDispersion a b
  odd := kawaharaDispersion_odd a b

theorem kawahara_carrierVel (a b : ℝ) :
    carrierVel (kawaharaDispersion a b) = a + b := by
  simp [carrierVel, kawaharaDispersion]

theorem kawahara_phaseVel_two (a b : ℝ) :
    phaseVel (kawaharaDispersion a b) 2 = 4 * a + 16 * b := by
  simp only [phaseVel, kawaharaDispersion]
  ring

theorem kawahara_hasDerivAt (a b k : ℝ) :
    HasDerivAt (kawaharaDispersion a b) (3 * a * k ^ 2 + 5 * b * k ^ 4) k := by
  unfold kawaharaDispersion
  have h1 : HasDerivAt (fun x : ℝ ↦ a * x ^ 3) (a * ((3 : ℕ) * k ^ (3 - 1))) k :=
    (hasDerivAt_pow 3 k).const_mul a
  have h2 : HasDerivAt (fun x : ℝ ↦ b * x ^ 5) (b * ((5 : ℕ) * k ^ (5 - 1))) k :=
    (hasDerivAt_pow 5 k).const_mul b
  convert h1.add h2 using 1
  norm_num
  ring

theorem kawahara_groupVel (a b k : ℝ) :
    groupVel (kawaharaDispersion a b) k = 3 * a * k ^ 2 + 5 * b * k ^ 4 :=
  (kawahara_hasDerivAt a b k).deriv

theorem kawahara_secondDerivDisp (a b k : ℝ) :
    secondDerivDisp (kawaharaDispersion a b) k = 6 * a * k + 20 * b * k ^ 3 := by
  have heq : deriv (kawaharaDispersion a b) = fun x ↦ 3 * a * x ^ 2 + 5 * b * x ^ 4 :=
    funext (kawahara_groupVel a b)
  rw [secondDerivDisp_apply, heq]
  have h1 : HasDerivAt (fun x : ℝ ↦ 3 * a * x ^ 2) (3 * a * ((2 : ℕ) * k ^ (2 - 1))) k :=
    (hasDerivAt_pow 2 k).const_mul (3 * a)
  have h2 : HasDerivAt (fun x : ℝ ↦ 5 * b * x ^ 4) (5 * b * ((4 : ℕ) * k ^ (4 - 1))) k :=
    (hasDerivAt_pow 4 k).const_mul (5 * b)
  convert (h1.add h2).deriv using 1
  norm_num
  ring

/-- Whitham dispersion relation $\omega(k) = k \sqrt{\tanh(k h) / k}$ (Table 1). -/
noncomputable def whithamDispersion (h k : ℝ) : ℝ :=
  k * Real.sqrt (Real.tanh (k * h) / k)

@[simp]
theorem whithamDispersion_apply (h k : ℝ) :
    whithamDispersion h k = k * Real.sqrt (Real.tanh (k * h) / k) := rfl

theorem whithamDispersion_odd (h k : ℝ) :
    whithamDispersion h (-k) = -whithamDispersion h k := by
  simp only [whithamDispersion, neg_mul, Real.tanh_neg, neg_div_neg_eq]

/-- Whitham dispersion model for depth $h$. -/
noncomputable def whithamModel (h : ℝ) : DispersionModel where
  ω := whithamDispersion h
  odd := whithamDispersion_odd h

theorem whitham_carrierVel (h : ℝ) :
    carrierVel (whithamDispersion h) = Real.sqrt (Real.tanh h) := by
  simp [carrierVel, whithamDispersion]

/-- Capillary–Whitham dispersion relation $\omega(k) = k \sqrt{(1 + \sigma k^2)\tanh(k h) / k}$
(Table 1). -/
noncomputable def capillaryWhithamDispersion (h σ k : ℝ) : ℝ :=
  k * Real.sqrt ((1 + σ * k ^ 2) * (Real.tanh (k * h) / k))

@[simp]
theorem capillaryWhithamDispersion_apply (h σ k : ℝ) :
    capillaryWhithamDispersion h σ k =
      k * Real.sqrt ((1 + σ * k ^ 2) * (Real.tanh (k * h) / k)) := rfl

theorem capillaryWhithamDispersion_odd (h σ k : ℝ) :
    capillaryWhithamDispersion h σ (-k) = -capillaryWhithamDispersion h σ k := by
  simp only [capillaryWhithamDispersion, neg_sq, neg_mul, Real.tanh_neg, neg_div_neg_eq]

/-- Capillary–Whitham dispersion model for depth $h$ and Bond number $\sigma$. -/
noncomputable def capillaryWhithamModel (h σ : ℝ) : DispersionModel where
  ω := capillaryWhithamDispersion h σ
  odd := capillaryWhithamDispersion_odd h σ

theorem capillaryWhitham_carrierVel (h σ : ℝ) :
    carrierVel (capillaryWhithamDispersion h σ) = Real.sqrt ((1 + σ) * Real.tanh h) := by
  simp [carrierVel, capillaryWhithamDispersion]

theorem capillaryWhitham_zero_eq_whitham (h : ℝ) :
    capillaryWhithamDispersion h 0 = whithamDispersion h := by
  ext k
  simp [capillaryWhithamDispersion, whithamDispersion]

/-- Akers–Milewski dispersion relation $\omega(k) = \mathrm{sgn}(k)(1 + \sigma |k|)^2$
(Table 1 and Section 4.1). -/
noncomputable def akersMilewskiDispersion (σ k : ℝ) : ℝ :=
  Real.sign k * (1 + σ * |k|) ^ 2

@[simp]
theorem akersMilewskiDispersion_apply (σ k : ℝ) :
    akersMilewskiDispersion σ k = Real.sign k * (1 + σ * |k|) ^ 2 := rfl

theorem akersMilewskiDispersion_odd (σ k : ℝ) :
    akersMilewskiDispersion σ (-k) = -akersMilewskiDispersion σ k := by
  simp only [akersMilewskiDispersion, Real.sign_neg, abs_neg]
  ring

/-- Akers–Milewski dispersion model with surface-tension parameter $\sigma$. -/
noncomputable def akersMilewskiModel (σ : ℝ) : DispersionModel where
  ω := akersMilewskiDispersion σ
  odd := akersMilewskiDispersion_odd σ

theorem akersMilewskiDispersion_of_pos {σ k : ℝ} (hk : 0 < k) :
    akersMilewskiDispersion σ k = (1 + σ * k) ^ 2 := by
  simp [akersMilewskiDispersion, Real.sign_of_pos hk, abs_of_pos hk]

theorem akersMilewskiDispersion_of_neg {σ k : ℝ} (hk : k < 0) :
    akersMilewskiDispersion σ k = -(1 - σ * k) ^ 2 := by
  simp only [akersMilewskiDispersion, Real.sign_of_neg hk, abs_of_neg hk]
  ring

theorem akersMilewski_carrierVel (σ : ℝ) :
    carrierVel (akersMilewskiDispersion σ) = (1 + σ) ^ 2 := by
  rw [carrierVel_def, akersMilewskiDispersion_of_pos zero_lt_one]
  ring

theorem akersMilewski_hasDerivAt_of_pos {σ k : ℝ} (hk : 0 < k) :
    HasDerivAt (akersMilewskiDispersion σ) (2 * σ * (1 + σ * k)) k := by
  have h_eq : akersMilewskiDispersion σ =ᶠ[𝓝 k] fun x ↦ (1 + σ * x) ^ 2 := by
    filter_upwards [eventually_gt_nhds hk] with x hx
    exact akersMilewskiDispersion_of_pos hx
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + σ * x) σ k := by
    simpa using ((hasDerivAt_id k).const_mul σ).const_add 1
  convert h1.pow 2 using 1
  ring

theorem akersMilewski_groupVel_of_pos {σ k : ℝ} (hk : 0 < k) :
    groupVel (akersMilewskiDispersion σ) k = 2 * σ * (1 + σ * k) :=
  (akersMilewski_hasDerivAt_of_pos hk).deriv

/-- For the Akers–Milewski equation with $\sigma = 1$ (Section 4.1), the traveling-frame group
velocity at the carrier wavenumber vanishes: $\tilde{c}_g(1) = \omega'(1) - \omega(1) = 0$. -/
theorem akersMilewski_relGroupVel_one_eq_zero :
    relGroupVel (akersMilewskiDispersion 1) 1 = 0 := by
  rw [relGroupVel_apply, (akersMilewski_hasDerivAt_of_pos zero_lt_one).deriv,
    akersMilewskiDispersion_of_pos zero_lt_one]
  ring

/-- Jump discontinuity of the Akers–Milewski dispersion relation at $k = 0$ (Section 1 & 4.1):
$\lim_{k \to 0^+} \omega(k) = 1$ while $\lim_{k \to 0^-} \omega(k) = -1$ and $\omega(0) = 0$. -/
theorem akersMilewski_tendsto_nhdsGT (σ : ℝ) :
    Tendsto (akersMilewskiDispersion σ) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ (1 + σ * x) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun x : ℝ ↦ (1 + σ * x) ^ 2) := by fun_prop
    have hcw : Tendsto (fun x : ℝ ↦ (1 + σ * x) ^ 2) (𝓝[>] 0) (𝓝 ((1 + σ * 0) ^ 2)) :=
      hcont.continuousWithinAt
    simpa [show (1 + σ * (0 : ℝ)) ^ 2 = 1 by ring] using hcw
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (akersMilewskiDispersion_of_pos hx).symm

theorem akersMilewski_tendsto_nhdsLT (σ : ℝ) :
    Tendsto (akersMilewskiDispersion σ) (𝓝[<] 0) (𝓝 (-1)) := by
  have h1 : Tendsto (fun x : ℝ ↦ -(1 - σ * x) ^ 2) (𝓝[<] 0) (𝓝 (-1)) := by
    have hcont : Continuous (fun x : ℝ ↦ -(1 - σ * x) ^ 2) := by fun_prop
    have hcw : Tendsto (fun x : ℝ ↦ -(1 - σ * x) ^ 2) (𝓝[<] 0) (𝓝 (-(1 - σ * 0) ^ 2)) :=
      hcont.continuousWithinAt
    simpa [show -(1 - σ * (0 : ℝ)) ^ 2 = -1 by ring] using hcw
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (akersMilewskiDispersion_of_neg hx).symm

end Papers.arxiv_2603_14090
