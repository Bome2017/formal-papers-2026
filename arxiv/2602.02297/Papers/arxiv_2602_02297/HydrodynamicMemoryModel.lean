module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicos Makris, "Spectral Analysis of
   Brownian Motion with its Rheological Analogues", arXiv:2602.02297 (v1),
   https://arxiv.org/abs/2602.02297. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Papers.arxiv_2602_02297.CorrespondencePrinciple
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Hydrodynamic Memory Model for Brownian Motion in Dense Viscous Fluids

Formalizes Eqs. (63)–(72) and Figures 10–11 of Nicos Makris, *Spectral Analysis of Brownian Motion
with its Rheological Analogues* (`arXiv:2602.02297v1`): Boussinesq–Basset memory parameters and
fractional Langevin equivalence (Eqs. 63–66); complex Widom–Hinch roots, complex complementary
error function `complexErfc` (entire analytic continuation of `TauCeti.Real.erfc`), VACF
real-valuedness, and Laplace transforms (Eqs. 67–68); dashpot–inerpot–inerter constitutive law
(`hydrodynamicMemoryStress_eq_boussinesqBasset_div`, `hydrodynamicMemoryStress_eq_caputo`),
partial-fraction bridge to `φ(ω)`, closed-form PSD, viscous limit, and melamine ratios (Eqs. 69–72).

## Formalization notes
* Fig. 11 caption (line 1412) prints `ωλ` as `ω (m_R / μ_{3/2}²)²` instead of `ω (m_R / μ_{3/2})²`.
-/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology

namespace Papers.arxiv_2602_02297

/-! ### Complex Complementary Error Function and Integrability Helpers -/

/-- Entire complementary error function on `ℂ`, defined by the segment integral
`erfc(z) = 1 - (2 / √π) ∫_{0}^{1} z exp(-(t z)²) dt`, agreeing with `TauCeti.Real.erfc` on `ℝ`
(`complexErfc_ofReal`) and satisfying `d/dz erfc(z) = -(2 / √π) exp(-z²)`
(`hasDerivAt_complexErfc`). -/
@[expose] def complexErfc (z : ℂ) : ℂ :=
  1 - (2 / Real.sqrt Real.pi : ℂ) * ∫ t in (0 : ℝ)..1, z * Complex.exp (-((t : ℂ) * z) ^ 2)

theorem complexErfc_def (z : ℂ) :
    complexErfc z =
      1 - (2 / Real.sqrt Real.pi : ℂ) *
        ∫ t in (0 : ℝ)..1, z * Complex.exp (-((t : ℂ) * z) ^ 2) := rfl

/-- Value of `complexErfc` at `0`: `erfc(0) = 1`. -/
@[simp]
theorem complexErfc_zero : complexErfc 0 = 1 := by
  simp [complexErfc_def]

/-- Restriction of `complexErfc` to `ℝ` coincides with `TauCeti.Real.erfc`. -/
theorem complexErfc_ofReal (x : ℝ) : complexErfc (x : ℂ) = (TauCeti.Real.erfc x : ℂ) := by
  rw [complexErfc_def, TauCeti.Real.erfc_def, TauCeti.Real.erf_def]
  have hreal_int :
      (∫ t in (0 : ℝ)..1, (x : ℂ) * Complex.exp (-((t : ℂ) * x) ^ 2)) =
        ((∫ t in (0 : ℝ)..1, x * Real.exp (-(t * x) ^ 2) : ℝ) : ℂ) := by
    have hpt : (fun t : ℝ ↦ (x : ℂ) * Complex.exp (-((t : ℂ) * x) ^ 2)) =
        fun t : ℝ ↦ Complex.ofRealCLM (x * Real.exp (-(t * x) ^ 2)) := by
      ext t; simp [Complex.ofReal_exp]
    rw [hpt, Complex.ofRealCLM.intervalIntegral_comp_comm
      ((by fun_prop : Continuous fun t : ℝ ↦ x * Real.exp (-(t * x) ^ 2)).intervalIntegrable 0 1)]
    rfl
  have hsub : (∫ t in (0 : ℝ)..1, x * Real.exp (-(t * x) ^ 2)) =
      ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2) := by
    by_cases hx : x = 0
    · simp [hx]
    · have h := intervalIntegral.integral_comp_mul_right (fun u : ℝ ↦ Real.exp (-u ^ 2)) hx
        (a := (0 : ℝ)) (b := 1)
      rw [zero_mul, one_mul, smul_eq_mul] at h
      rw [intervalIntegral.integral_const_mul, h, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  rw [hreal_int, hsub]
  push_cast
  rfl

/-- Schwarz reflection symmetry `erfc(conj z) = conj (erfc z)`. -/
theorem complexErfc_conj (z : ℂ) :
    complexErfc (starRingEnd ℂ z) = starRingEnd ℂ (complexErfc z) := by
  rw [complexErfc_def, complexErfc_def, map_sub, map_one, map_mul]
  have hcoeff : starRingEnd ℂ (2 / Real.sqrt Real.pi : ℂ) = (2 / Real.sqrt Real.pi : ℂ) := by
    exact_mod_cast Complex.conj_ofReal (2 / Real.sqrt Real.pi)
  have hint_cont : Continuous fun t : ℝ ↦ z * Complex.exp (-((t : ℂ) * z) ^ 2) := by fun_prop
  have hconj_int :
      starRingEnd ℂ (∫ t in (0 : ℝ)..1, z * Complex.exp (-((t : ℂ) * z) ^ 2)) =
        ∫ t in (0 : ℝ)..1,
          starRingEnd ℂ z * Complex.exp (-((t : ℂ) * starRingEnd ℂ z) ^ 2) := by
    change Complex.conjCLE.toContinuousLinearMap
      (∫ t in (0 : ℝ)..1, z * Complex.exp (-((t : ℂ) * z) ^ 2)) = _
    rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (hint_cont.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change starRingEnd ℂ (z * Complex.exp (-((t : ℂ) * z) ^ 2)) = _
    simp only [map_mul, ← Complex.exp_conj, map_neg, map_pow, Complex.conj_ofReal]
  rw [hcoeff, hconj_int]

/-- Complex derivative `d/dz erfc(z) = -(2 / √π) exp(-z²)` on `ℂ`. -/
theorem hasDerivAt_complexErfc (z : ℂ) :
    HasDerivAt complexErfc (-((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-z ^ 2))) z := by
  let F : ℂ → ℝ → ℂ := fun x t ↦ x * Complex.exp (-((t : ℂ) * x) ^ 2)
  let F' : ℂ → ℝ → ℂ := fun x t ↦
    (1 - 2 * ((t : ℂ) * x) ^ 2) * Complex.exp (-((t : ℂ) * x) ^ 2)
  let M : ℝ := (1 + 2 * (‖z‖ + 1) ^ 2) * Real.exp ((‖z‖ + 1) ^ 2)
  have hF_deriv : ∀ t : ℝ, ∀ x : ℂ, HasDerivAt (fun w ↦ F w t) (F' x t) x := fun t x ↦ by
    have harg : HasDerivAt (fun w : ℂ ↦ -((t : ℂ) * w) ^ 2)
        (-(2 * ((t : ℂ) * x) * (t : ℂ))) x := by
      have h1 : HasDerivAt (fun w : ℂ ↦ (t : ℂ) * w) (t : ℂ) x := by
        simpa using (hasDerivAt_id x).const_mul (t : ℂ)
      simpa [pow_one] using (h1.fun_pow 2).fun_neg
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-((t : ℂ) * w) ^ 2))
        (Complex.exp (-((t : ℂ) * x) ^ 2) * -(2 * ((t : ℂ) * x) * (t : ℂ))) x :=
      (Complex.hasDerivAt_exp _).comp x harg
    refine ((hasDerivAt_id x).mul hexp).congr_deriv ?_
    dsimp [F']; ring
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ∀ x ∈ Metric.ball z 1, ‖F' x t‖ ≤ M := fun t ht x hx ↦ by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hx_norm : ‖x‖ ≤ ‖z‖ + 1 := by
      have hdist : ‖x - z‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
      calc ‖x‖ = ‖(x - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ ‖z‖ + 1 := by linarith
    have htx_norm : ‖(t : ℂ) * x‖ ≤ ‖z‖ + 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)).trans (by linarith)
    have htx_sq : ‖((t : ℂ) * x) ^ 2‖ ≤ (‖z‖ + 1) ^ 2 := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) htx_norm 2
    have hlin : ‖(1 : ℂ) - 2 * ((t : ℂ) * x) ^ 2‖ ≤ 1 + 2 * (‖z‖ + 1) ^ 2 := by
      calc ‖(1 : ℂ) - 2 * ((t : ℂ) * x) ^ 2‖
          ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) * ((t : ℂ) * x) ^ 2‖ := norm_sub_le _ _
        _ = 1 + 2 * ‖((t : ℂ) * x) ^ 2‖ := by rw [norm_one, norm_mul, Complex.norm_ofNat]
        _ ≤ 1 + 2 * (‖z‖ + 1) ^ 2 := by linarith
    have hexp : ‖Complex.exp (-((t : ℂ) * x) ^ 2)‖ ≤ Real.exp ((‖z‖ + 1) ^ 2) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_neg]; exact htx_sq
    dsimp [F', M]
    rw [norm_mul]
    exact mul_le_mul hlin hexp (norm_nonneg _) (by positivity)
  have hdiff := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Metric.ball z 1) (bound := fun _ ↦ M) (F := F) (F' := F')
    (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun x ↦ (by dsimp [F]; fun_prop : Continuous (F x)).aestronglyMeasurable)
    ((by dsimp [F]; fun_prop : Continuous (F z)).intervalIntegrable 0 1)
    (by dsimp [F']; fun_prop : Continuous (F' z)).aestronglyMeasurable
    (Eventually.of_forall hbound)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ x _ ↦ hF_deriv t x)).2
  have hint_eq : (∫ t in (0 : ℝ)..1, F' z t) = Complex.exp (-z ^ 2) := by
    let g : ℝ → ℂ := fun t ↦ (t : ℂ) * Complex.exp (-((t : ℂ) * z) ^ 2)
    have hg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (F' z t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * z) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
      have harg : HasDerivAt (fun u : ℝ ↦ -((u : ℂ) * z) ^ 2) (-(2 * ((t : ℂ) * z) * z)) t := by
        simpa [pow_one] using (h1.fun_pow 2).fun_neg
      have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-((u : ℂ) * z) ^ 2))
          (Complex.exp (-((t : ℂ) * z) ^ 2) * -(2 * ((t : ℂ) * z) * z)) t := by
        simpa [Function.comp_def, smul_eq_mul, mul_comm] using
          (Complex.hasDerivAt_exp _).scomp t harg
      refine (Complex.ofRealCLM.hasDerivAt.mul hexp).congr_deriv ?_
      dsimp [F']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg
      ((by dsimp [F']; fun_prop : Continuous (F' z)).intervalIntegrable 0 1)
    simpa [g] using hftc
  rw [hint_eq] at hdiff
  have hfun : complexErfc = fun x : ℂ ↦ 1 - (2 / Real.sqrt Real.pi : ℂ) *
      ∫ t in (0 : ℝ)..1, F x t := funext fun x ↦ rfl
  rw [hfun]
  exact (hdiff.const_mul (2 / Real.sqrt Real.pi : ℂ)).const_sub (1 : ℂ)

/-- Continuity of `complexErfc` on `ℂ`. -/
theorem continuous_complexErfc : Continuous complexErfc :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_complexErfc z).continuousAt

private lemma cpow_I_mul_ofReal {ω : ℝ} (hω : 0 ≤ ω) (α : ℝ) :
    (Complex.I * (ω : ℂ)) ^ (α : ℂ) = ((ω ^ α : ℝ) : ℂ) *
      (Complex.cos (α * Real.pi / 2) + Complex.I * Complex.sin (α * Real.pi / 2)) := by
  rcases eq_or_lt_of_le hω with rfl | _
  · by_cases hα : α = 0
    · simp [hα]
    · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα), Real.zero_rpow hα]
  · rw [mul_comm Complex.I (ω : ℂ), TauCeti.ofReal_mul_cpow hω Complex.I (α : ℂ),
      ← Complex.ofReal_cpow hω α, Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I,
      show (Real.pi / 2 : ℂ) * Complex.I * (α : ℂ) =
        ((α * Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    push_cast; ring

private lemma cpow_I_mul_ofReal_half {ω : ℝ} (hω : 0 ≤ ω) :
    (Complex.I * (ω : ℂ)) ^ (1 / 2 : ℂ) = ((ω ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      (Real.cos (Real.pi / 4) + Complex.I * Real.sin (Real.pi / 4)) := by
  have h := cpow_I_mul_ofReal hω (1 / 2 : ℝ)
  rwa [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num, show (1 / 2 : ℂ) * Real.pi / 2 =
    ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h

private lemma cpow_I_mul_ofReal_half_sq (ω : ℝ) :
    ((Complex.I * (ω : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = Complex.I * (ω : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((2 : ℕ)⁻¹ : ℂ) by norm_num]
  exact Complex.cpow_nat_inv_pow (Complex.I * (ω : ℂ)) (by norm_num)

private lemma cpow_I_mul_ofReal_three_halves {ω : ℝ} (hω : ω ≠ 0) :
    (Complex.I * (ω : ℂ)) ^ (3 / 2 : ℂ) =
      Complex.I * (ω : ℂ) * (Complex.I * (ω : ℂ)) ^ (1 / 2 : ℂ) := by
  have hne : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num, Complex.cpow_add _ _ hne, Complex.cpow_one,
    mul_comm]

private lemma neg_one_cpow_half : (-1 : ℂ) ^ (1 / 2 : ℂ) = Complex.I := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one, show (Real.pi : ℂ) *
    Complex.I * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp

private lemma norm_complexErfc_sub_re_le (z : ℂ) :
    ‖complexErfc z - complexErfc (z.re : ℂ)‖ ≤
      (2 / Real.sqrt Real.pi) * |z.im| * Real.exp (z.im ^ 2 - z.re ^ 2) := by
  let γ : ℝ → ℂ := fun u ↦ (z.re : ℂ) + ((u * z.im : ℝ) : ℂ) * Complex.I
  let f : ℝ → ℂ := fun u ↦ -((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-γ u ^ 2)) *
    ((z.im : ℂ) * Complex.I)
  have hγ : ∀ u : ℝ, HasDerivAt γ ((z.im : ℂ) * Complex.I) u := fun u ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ ((x * z.im : ℝ) : ℂ)) (z.im : ℂ) u := by
      simpa [Complex.ofReal_mul] using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (z.im : ℂ)
    exact (hlin.mul_const Complex.I).const_add (z.re : ℂ)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (complexErfc ∘ γ) (f u) u := fun u _ ↦ by
    simpa [f, Function.comp_def, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
      (hasDerivAt_complexErfc (γ u)).scomp u (hγ u)
  have hcont : Continuous f := by
    dsimp [f, γ]
    exact (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)).mul continuous_const)).pow 2).neg)).neg.mul
      continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hγ0 : γ 0 = (z.re : ℂ) := by simp [γ]
  have hγ1 : γ 1 = z := by
    dsimp [γ]; simp only [one_mul]; exact Complex.re_add_im z
  rw [Function.comp_apply, Function.comp_apply, hγ0, hγ1] at hftc
  rw [← hftc]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
      ‖f u‖ ≤ (2 / Real.sqrt Real.pi) * |z.im| * Real.exp (z.im ^ 2 - z.re ^ 2) := fun u hu ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hre_le : (-γ u ^ 2).re ≤ z.im ^ 2 - z.re ^ 2 := by
      have hre : (-γ u ^ 2).re = (u * z.im) ^ 2 - z.re ^ 2 := by
        dsimp [γ]; simp [sq]
      rw [hre]
      have hu_sq : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      nlinarith [sq_nonneg z.im]
    have hnorm_c : ‖(2 / Real.sqrt Real.pi : ℂ)‖ = 2 / Real.sqrt Real.pi := by
      rw [show (2 / Real.sqrt Real.pi : ℂ) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg (by positivity)]
    dsimp [f]
    rw [norm_mul, norm_neg, norm_mul, hnorm_c, Complex.norm_exp, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one]
    calc (2 / Real.sqrt Real.pi) * Real.exp (-γ u ^ 2).re * |z.im|
        = (2 / Real.sqrt Real.pi) * |z.im| * Real.exp (-γ u ^ 2).re := by ring
      _ ≤ (2 / Real.sqrt Real.pi) * |z.im| * Real.exp (z.im ^ 2 - z.re ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_le) (by positivity)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) hbound

private lemma norm_exp_mul_erfc_sqrt_le (c : ℂ) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (-s * t) * (Complex.exp (c ^ 2 * t) * complexErfc (c * Real.sqrt t))‖ ≤
      2 * Real.exp (-(s - c.re ^ 2) * t) +
        (2 / Real.sqrt Real.pi) * |c.im| * (t ^ (1 / 2 : ℝ) * Real.exp (-s * t)) := by
  let z : ℂ := c * (Real.sqrt t : ℂ)
  have hz_re : z.re = c.re * Real.sqrt t := by simp [z]
  have hz_im : z.im = c.im * Real.sqrt t := by simp [z]
  have hexp_norm : ‖Complex.exp (-s * t) * Complex.exp (c ^ 2 * t)‖ =
      Real.exp (-(s - c.re ^ 2) * t - c.im ^ 2 * t) := by
    rw [← Complex.exp_add,
      show -(s : ℂ) * t + c ^ 2 * t = -((s : ℂ) - c ^ 2) * t by ring, Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, sq]
    ring
  have hsplit : complexErfc z = complexErfc (z.re : ℂ) + (complexErfc z - complexErfc (z.re : ℂ)) :=
    by ring
  have hreal_norm : ‖complexErfc (z.re : ℂ)‖ ≤ 2 := by
    rw [complexErfc_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (TauCeti.Real.erfc_pos _)]
    exact (TauCeti.Real.erfc_lt_two _).le
  have hdiff_norm : ‖complexErfc z - complexErfc (z.re : ℂ)‖ ≤
      (2 / Real.sqrt Real.pi) * |c.im| * t ^ (1 / 2 : ℝ) *
        Real.exp ((c.im ^ 2 - c.re ^ 2) * t) := by
    refine (norm_complexErfc_sub_re_le z).trans_eq ?_
    rw [hz_re, hz_im, abs_mul, abs_of_nonneg (Real.sqrt_nonneg t),
      mul_pow, mul_pow, Real.sq_sqrt ht, Real.sqrt_eq_rpow t]
    ring_nf
  have htri : ‖complexErfc z‖ ≤
      2 + (2 / Real.sqrt Real.pi) * |c.im| * t ^ (1 / 2 : ℝ) *
        Real.exp ((c.im ^ 2 - c.re ^ 2) * t) := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hreal_norm hdiff_norm)
  rw [← mul_assoc, norm_mul, hexp_norm]
  calc Real.exp (-(s - c.re ^ 2) * t - c.im ^ 2 * t) * ‖complexErfc z‖
      ≤ Real.exp (-(s - c.re ^ 2) * t - c.im ^ 2 * t) *
          (2 + (2 / Real.sqrt Real.pi) * |c.im| * t ^ (1 / 2 : ℝ) *
            Real.exp ((c.im ^ 2 - c.re ^ 2) * t)) :=
        mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
    _ = 2 * Real.exp (-(s - c.re ^ 2) * t - c.im ^ 2 * t) +
          (2 / Real.sqrt Real.pi) * |c.im| *
            (t ^ (1 / 2 : ℝ) *
              (Real.exp (-(s - c.re ^ 2) * t - c.im ^ 2 * t) *
                Real.exp ((c.im ^ 2 - c.re ^ 2) * t))) := by ring
    _ ≤ 2 * Real.exp (-(s - c.re ^ 2) * t) +
          (2 / Real.sqrt Real.pi) * |c.im| * (t ^ (1 / 2 : ℝ) * Real.exp (-s * t)) := by
        refine add_le_add ?_ (le_of_eq ?_)
        · exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg c.im])) (by norm_num)
        · rw [← Real.exp_add, show -(s - c.re ^ 2) * t - c.im ^ 2 * t +
            (c.im ^ 2 - c.re ^ 2) * t = -s * t by ring]

private lemma integrableOn_exp_mul_erfc_sqrt (c : ℂ) {s : ℝ} (hs : 2 * ‖c‖ ^ 2 < s) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) *
      (Complex.exp (c ^ 2 * t) * complexErfc (c * Real.sqrt t))) (Ioi 0) := by
  have hs_pos : 0 < s := by linarith [sq_nonneg ‖c‖]
  have hre_sq : c.re ^ 2 ≤ ‖c‖ ^ 2 :=
    (sq_abs c.re).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm c) 2
  have hrate : -(s - c.re ^ 2) < 0 := by linarith [sq_nonneg ‖c‖]
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * Real.exp (-s * t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1 / 2) (b := s)
      (by norm_num) zero_lt_one hs_pos
  have hcont : Continuous fun t : ℝ ↦ Complex.exp (-s * t) *
      (Complex.exp (c ^ 2 * t) * complexErfc (c * Real.sqrt t)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (continuous_complexErfc.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sqrt))))
  refine (((integrableOn_exp_mul_Ioi hrate 0).const_mul 2).add
    (hint_rpow.const_mul ((2 / Real.sqrt Real.pi) * |c.im|))).mono'
    hcont.aestronglyMeasurable ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
    norm_exp_mul_erfc_sqrt_le c s ht.le

private lemma hasDerivAt_exp_mul_erfc_sqrt (c : ℂ) {s t : ℝ} (ht : 0 < t)
    (hk_ne : -((s : ℂ) - c ^ 2) ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (Complex.exp (-((s : ℂ) - c ^ 2) * (x : ℂ)) / -((s : ℂ) - c ^ 2)) *
        complexErfc (c * (Real.sqrt x : ℂ)))
      (Complex.exp (-s * t) * (Complex.exp (c ^ 2 * t) * complexErfc (c * Real.sqrt t)) +
        (c / (Real.sqrt Real.pi * ((s : ℂ) - c ^ 2))) *
          Complex.ofRealCLM (t ^ (-1 / 2 : ℝ) * Real.exp (-s * t))) t := by
  let k : ℂ := -((s : ℂ) - c ^ 2)
  have hg : HasDerivAt (fun x : ℝ ↦ Complex.exp (k * (x : ℂ)) / k) (Complex.exp (k * (t : ℂ))) t :=
    (((Complex.hasDerivAt_exp (k * (t : ℂ))).scomp t (by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul k)).congr_deriv
      (mul_comm _ _)).div_const k |>.congr_deriv (mul_div_cancel_right₀ _ hk_ne)
  have hh : HasDerivAt (fun x : ℝ ↦ complexErfc (c * (Real.sqrt x : ℂ)))
      ((c * ((1 / (2 * Real.sqrt t) : ℝ) : ℂ)) *
        (-((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-(c * (Real.sqrt t : ℂ)) ^ 2)))) t := by
    simpa [Function.comp_def, smul_eq_mul] using
      (hasDerivAt_complexErfc (c * (Real.sqrt t : ℂ))).scomp t
        ((Real.hasDerivAt_sqrt ht.ne').ofReal_comp.const_mul c)
  refine (hg.mul hh).congr_deriv ?_
  have h1 : Complex.exp (k * (t : ℂ)) * complexErfc (c * (Real.sqrt t : ℂ)) =
      Complex.exp (-s * t) * (Complex.exp (c ^ 2 * t) * complexErfc (c * Real.sqrt t)) := by
    dsimp [k]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hexp_cancel : Complex.exp (k * (t : ℂ)) * Complex.exp (-(c * (Real.sqrt t : ℂ)) ^ 2) =
      Complex.exp (-(s : ℂ) * (t : ℂ)) := by
    dsimp [k]; rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt ht.le, ← Complex.exp_add]
    congr 1; ring
  have hrpow : (t ^ (-1 / 2 : ℝ) : ℝ) = (Real.sqrt t)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  have hsqrt_t : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have hsqrt_pi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsub_ne : (s : ℂ) - c ^ 2 ≠ 0 := fun h ↦ hk_ne (by simp [h])
  rw [h1]; congr 1
  calc (Complex.exp (k * (t : ℂ)) / k) * ((c * ((1 / (2 * Real.sqrt t) : ℝ) : ℂ)) *
        -((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-(c * (Real.sqrt t : ℂ)) ^ 2)))
      = (Complex.exp (k * (t : ℂ)) * Complex.exp (-(c * (Real.sqrt t : ℂ)) ^ 2)) *
        (c * ((1 / (2 * Real.sqrt t) : ℝ) : ℂ) * -(2 / Real.sqrt Real.pi : ℂ)) / k := by ring
    _ = _ := by rw [hexp_cancel, hrpow]; dsimp [k]; push_cast; field_simp

/-! ### 1. Boussinesq–Basset Hydrodynamic Memory Equations (Eqs. (63)–(66)) -/

/-- Mass `m_f = (4/3) π R³ ρ_f` of the fluid displaced by a sphere of radius `R` (line 1227). -/
@[expose] def displacedFluidMass (R ρf : ℝ) : ℝ := (4 / 3) * Real.pi * R ^ 3 * ρf
theorem displacedFluidMass_def (R ρf : ℝ) :
    displacedFluidMass R ρf = (4 / 3) * Real.pi * R ^ 3 * ρf := rfl

/-- Virtual (added) mass `M = m + (1/2) m_f = (4/3) π R³ (ρ_p + (1/2) ρ_f)` (line 1228). -/
@[expose] def virtualParticleMass (R ρp ρf : ℝ) : ℝ :=
  (4 / 3) * Real.pi * R ^ 3 * (ρp + (1 / 2) * ρf)
theorem virtualParticleMass_def (R ρp ρf : ℝ) :
    virtualParticleMass R ρp ρf = (4 / 3) * Real.pi * R ^ 3 * (ρp + (1 / 2) * ρf) := rfl

/-- Boussinesq–Basset hydrodynamic memory coefficient `z = 6π R² √(ρ_f η)` (line 1283). -/
@[expose] def bassetMemoryCoeff (R ρf η : ℝ) : ℝ := 6 * Real.pi * R ^ 2 * Real.sqrt (ρf * η)
theorem bassetMemoryCoeff_def (R ρf η : ℝ) :
    bassetMemoryCoeff R ρf η = 6 * Real.pi * R ^ 2 * Real.sqrt (ρf * η) := rfl

/-- Identity connecting `6 R² √(π ρ_f η) Γ(1/2)` in Eq. (64) to `z = 6π R² √(ρ_f η)` (Eq. (66)). -/
theorem boussinesqBasset_fractional_coeff (R ρf η : ℝ) :
    6 * R ^ 2 * Real.sqrt (Real.pi * ρf * η) * Real.Gamma (1 / 2) =
      bassetMemoryCoeff R ρf η := by
  rw [Real.Gamma_one_half_eq, bassetMemoryCoeff_def, mul_assoc Real.pi,
    Real.sqrt_mul Real.pi_nonneg]
  calc 6 * R ^ 2 * (Real.sqrt Real.pi * Real.sqrt (ρf * η)) * Real.sqrt Real.pi
      = 6 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * R ^ 2 * Real.sqrt (ρf * η) := by ring
    _ = 6 * Real.pi * R ^ 2 * Real.sqrt (ρf * η) := by rw [Real.mul_self_sqrt Real.pi_nonneg]

/-- Equivalence between `I_{0^+}^{1/2}[v'](t)` and `D_{0^+}^{1/2}[v](t)` for `v(0) = 0` (Eq. 65). -/
theorem riemannLiouvilleIntegral_half_deriv_eq {v : ℝ → ℝ} {b t : ℝ}
    (hv : ContDiffOn ℝ 1 v (Icc 0 b)) (ht : t ∈ Ioo 0 b) (hv0 : v 0 = 0) :
    MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (deriv v) t =
      MeasureTheory.riemannLiouvilleDeriv (1 / 2) 0 v t := by
  rw [MeasureTheory.riemannLiouvilleDeriv_eq_caputoDeriv_add (by norm_num : (1 / 2 : ℝ) < 1) hv ht,
    MeasureTheory.caputoDeriv_def, hv0]
  norm_num

/-- Equivalence between the Boussinesq–Basset integro-differential Langevin equation (Eq. (63)),
its Riemann–Liouville half-integral form (Eq. (64)), and fractional derivative form (Eq. (66)). -/
theorem boussinesqBasset_eq_fractional_langevin {m R ρp ρf η fR : ℝ}
    (hm : m = (4 / 3) * Real.pi * R ^ 3 * ρp) {v : ℝ → ℝ} {b t : ℝ}
    (hv : ContDiffOn ℝ 1 v (Icc 0 b)) (ht : t ∈ Ioo 0 b) (hv0 : v 0 = 0) :
    (m * deriv v t = -(2 / 3 * Real.pi * R ^ 3 * ρf) * deriv v t - stokesDrag R η * v t -
        6 * R ^ 2 * Real.sqrt (Real.pi * ρf * η) *
          (∫ ξ in Ioo 0 t, deriv v ξ / Real.sqrt (t - ξ)) + fR ↔
      virtualParticleMass R ρp ρf * deriv v t + stokesDrag R η * v t +
        6 * R ^ 2 * Real.sqrt (Real.pi * ρf * η) * Real.Gamma (1 / 2) *
          MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (deriv v) t = fR) ∧
    (virtualParticleMass R ρp ρf * deriv v t + stokesDrag R η * v t +
        6 * R ^ 2 * Real.sqrt (Real.pi * ρf * η) * Real.Gamma (1 / 2) *
          MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (deriv v) t = fR ↔
      virtualParticleMass R ρp ρf * deriv v t +
        bassetMemoryCoeff R ρf η * MeasureTheory.riemannLiouvilleDeriv (1 / 2) 0 v t +
        stokesDrag R η * v t = fR) := by
  have hint_eq : Real.Gamma (1 / 2) * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (deriv v) t =
      ∫ ξ in Ioo 0 t, deriv v ξ / Real.sqrt (t - ξ) := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    have hcongr : (∫ ξ in Ioo 0 t, ((t - ξ) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) • deriv v ξ) =
        (Real.Gamma (1 / 2))⁻¹ * ∫ ξ in Ioo 0 t, deriv v ξ / Real.sqrt (t - ξ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
      rw [smul_eq_mul, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
        Real.rpow_neg (sub_pos.mpr hξ.2).le, ← Real.sqrt_eq_rpow]
      ring
    have hG : Real.Gamma (1 / 2) ≠ 0 := by
      rw [Real.Gamma_one_half_eq]; exact Real.sqrt_ne_zero'.mpr Real.pi_pos
    rw [hcongr, ← mul_assoc, mul_inv_cancel₀ hG, one_mul]
  have hmass : m + (2 / 3 * Real.pi * R ^ 3 * ρf) = virtualParticleMass R ρp ρf := by
    rw [hm, virtualParticleMass_def]; ring
  refine ⟨?_, ?_⟩
  · rw [mul_assoc _ (Real.Gamma (1 / 2)), hint_eq, ← hmass]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [boussinesqBasset_fractional_coeff, riemannLiouvilleIntegral_half_deriv_eq hv ht hv0]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 2. Complex Widom–Hinch Roots, Real-Valuedness & Laplace Bridge (Eqs. (67)–(68)) -/

/-- Characteristic root `a = (z + √(z² - 4ζM)) / (2M)` in `ℂ` (Eq. (68)). -/
@[expose] def widomHinchRootA (z ζ M : ℝ) : ℂ :=
  ((z : ℂ) + (((z ^ 2 - 4 * ζ * M : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) / (2 * M)
theorem widomHinchRootA_def (z ζ M : ℝ) : widomHinchRootA z ζ M =
    ((z : ℂ) + (((z ^ 2 - 4 * ζ * M : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) / (2 * M) := rfl

/-- Second characteristic root `b = (z - √(z² - 4ζM)) / (2M)` in `ℂ` (Eq. (68)). -/
@[expose] def widomHinchRootB (z ζ M : ℝ) : ℂ :=
  ((z : ℂ) - (((z ^ 2 - 4 * ζ * M : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) / (2 * M)
theorem widomHinchRootB_def (z ζ M : ℝ) : widomHinchRootB z ζ M =
    ((z : ℂ) - (((z ^ 2 - 4 * ζ * M : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) / (2 * M) := rfl

/-- Unconditional Vieta relations `a + b = z / M` and `a b = ζ / M` when `M ≠ 0`. -/
theorem widomHinchRoots_vieta {z ζ M : ℝ} (hM : M ≠ 0) :
    widomHinchRootA z ζ M + widomHinchRootB z ζ M = (z : ℂ) / M ∧
    widomHinchRootA z ζ M * widomHinchRootB z ζ M = (ζ : ℂ) / M := by
  rw [widomHinchRootA_def, widomHinchRootB_def]
  have hM_c : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  refine ⟨by field_simp; ring, ?_⟩
  have hsq : ((((z ^ 2 - 4 * ζ * M : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 =
      ((z ^ 2 - 4 * ζ * M : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((2 : ℕ)⁻¹ : ℂ) by norm_num]
    exact Complex.cpow_nat_inv_pow _ (by norm_num)
  rw [div_mul_div_comm, ← sq_sub_sq, hsq]; push_cast; field_simp; ring

/-- Real-root regime (`4ζM ≤ z²`, i.e., `ρ_p / ρ_f ≤ 5/8`): both roots are real. -/
theorem widomHinchRoots_real_regime {z ζ M : ℝ} (hdisc : 4 * ζ * M ≤ z ^ 2) :
    widomHinchRootA z ζ M = (((z + Real.sqrt (z ^ 2 - 4 * ζ * M)) / (2 * M) : ℝ) : ℂ) ∧
    widomHinchRootB z ζ M = (((z - Real.sqrt (z ^ 2 - 4 * ζ * M)) / (2 * M) : ℝ) : ℂ) := by
  have hsqrt : (((z ^ 2 - 4 * ζ * M : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (z ^ 2 - 4 * ζ * M) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (sub_nonneg.mpr hdisc) (1 / 2 : ℝ)]; norm_num
  rw [widomHinchRootA_def, widomHinchRootB_def, hsqrt]; push_cast; exact ⟨rfl, rfl⟩

/-- Conjugate-root regime (`z² < 4ζM`): `b = conj a`, `Im(a) = √(4ζM - z²)/(2M)`, and `a ≠ b`. -/
theorem widomHinchRoots_conj_regime {z ζ M : ℝ} (hdisc : z ^ 2 < 4 * ζ * M) (hM : M ≠ 0) :
    widomHinchRootB z ζ M = starRingEnd ℂ (widomHinchRootA z ζ M) ∧
    (widomHinchRootA z ζ M).im = Real.sqrt (4 * ζ * M - z ^ 2) / (2 * M) ∧
    widomHinchRootA z ζ M ≠ widomHinchRootB z ζ M := by
  have hd_pos : 0 < 4 * ζ * M - z ^ 2 := sub_pos.mpr hdisc
  have hsqrt : (((z ^ 2 - 4 * ζ * M : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (4 * ζ * M - z ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [show ((z ^ 2 - 4 * ζ * M : ℝ) : ℂ) =
        ((4 * ζ * M - z ^ 2 : ℝ) : ℂ) * (-1 : ℂ) by push_cast; ring,
      TauCeti.ofReal_mul_cpow hd_pos.le (-1 : ℂ) (1 / 2 : ℂ), neg_one_cpow_half,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow hd_pos.le (1 / 2 : ℝ)]
    norm_num
  have ha_eq : widomHinchRootA z ζ M = ((z / (2 * M) : ℝ) : ℂ) +
      ((Real.sqrt (4 * ζ * M - z ^ 2) / (2 * M) : ℝ) : ℂ) * Complex.I := by
    rw [widomHinchRootA_def, hsqrt]; push_cast; ring
  have hb_eq : widomHinchRootB z ζ M = ((z / (2 * M) : ℝ) : ℂ) -
      ((Real.sqrt (4 * ζ * M - z ^ 2) / (2 * M) : ℝ) : ℂ) * Complex.I := by
    rw [widomHinchRootB_def, hsqrt]; push_cast; ring
  have him_a : (widomHinchRootA z ζ M).im = Real.sqrt (4 * ζ * M - z ^ 2) / (2 * M) := by
    rw [ha_eq, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
  refine ⟨?_, him_a, fun hab ↦ ?_⟩
  · rw [ha_eq, hb_eq, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  · have him_b : (widomHinchRootB z ζ M).im = -(Real.sqrt (4 * ζ * M - z ^ 2) / (2 * M)) := by
      rw [hb_eq, Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    have him_eq : (widomHinchRootA z ζ M).im = (widomHinchRootB z ζ M).im :=
      congrArg Complex.im hab
    have hzero : Real.sqrt (4 * ζ * M - z ^ 2) / (2 * M) = 0 := by linarith
    exact div_ne_zero (Real.sqrt_ne_zero'.mpr hd_pos) (mul_ne_zero (by norm_num) hM) hzero

/-- Complex Widom–Hinch velocity autocorrelation function using `complexErfc` (Eq. (67)). -/
@[expose] def widomHinchVACF (N : ℕ) (kB T M : ℝ) (a b : ℂ) (t : ℝ) : ℂ :=
  ((N * kB * T / M : ℝ) : ℂ) / (b - a) * (b * Complex.exp (b ^ 2 * t) *
    complexErfc (b * Real.sqrt t) -
      a * Complex.exp (a ^ 2 * t) * complexErfc (a * Real.sqrt t))
theorem widomHinchVACF_def (N : ℕ) (kB T M : ℝ) (a b : ℂ) (t : ℝ) :
    widomHinchVACF N kB T M a b t = ((N * kB * T / M : ℝ) : ℂ) / (b - a) *
      (b * Complex.exp (b ^ 2 * t) * complexErfc (b * Real.sqrt t) -
        a * Complex.exp (a ^ 2 * t) * complexErfc (a * Real.sqrt t)) := rfl

/-- At `t = 0`, `widomHinchVACF` equals the equipartition value `N k_B T / M`. -/
theorem widomHinchVACF_zero (N : ℕ) (kB T : ℝ) {M : ℝ} {a b : ℂ} (hM : M ≠ 0) (hab : a ≠ b) :
    widomHinchVACF N kB T M a b 0 = ((N * kB * T / M : ℝ) : ℂ) := by
  rw [widomHinchVACF_def]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Real.sqrt_zero,
    complexErfc_zero, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hM_c : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab); field_simp

/-- Real-valuedness of `widomHinchVACF` in the real-root regime (`a, b ∈ ℝ`). -/
theorem widomHinchVACF_im_eq_zero_of_real (N : ℕ) (kB T M a b t : ℝ) :
    (widomHinchVACF N kB T M (a : ℂ) (b : ℂ) t).im = 0 := by
  rw [widomHinchVACF_def]
  have hreal : ((N * kB * T / M : ℝ) : ℂ) / ((b : ℂ) - (a : ℂ)) *
      ((b : ℂ) * Complex.exp ((b : ℂ) ^ 2 * (t : ℂ)) *
          complexErfc ((b : ℂ) * (Real.sqrt t : ℂ)) -
        (a : ℂ) * Complex.exp ((a : ℂ) ^ 2 * (t : ℂ)) *
          complexErfc ((a : ℂ) * (Real.sqrt t : ℂ))) =
      (((N * kB * T / M) / (b - a) *
        (b * Real.exp (b ^ 2 * t) * TauCeti.Real.erfc (b * Real.sqrt t) -
          a * Real.exp (a ^ 2 * t) * TauCeti.Real.erfc (a * Real.sqrt t)) : ℝ) : ℂ) := by
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_exp,
      complexErfc_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_div]
  rw [hreal, Complex.ofReal_im]

/-- Real-valuedness of `widomHinchVACF` in the complex-conjugate-root regime (`b = conj a`). -/
theorem widomHinchVACF_im_eq_zero_of_conj (N : ℕ) (kB T M : ℝ) {a : ℂ} (ha : a.im ≠ 0)
    (t : ℝ) :
    (widomHinchVACF N kB T M a (starRingEnd ℂ a) t).im = 0 := by
  rw [widomHinchVACF_def]
  set u : ℂ := ((Real.sqrt t : ℝ) : ℂ)
  have hconj_w : starRingEnd ℂ (a * Complex.exp (a ^ 2 * (t : ℂ)) * complexErfc (a * u)) =
      starRingEnd ℂ a * Complex.exp ((starRingEnd ℂ a) ^ 2 * (t : ℂ)) *
        complexErfc (starRingEnd ℂ a * u) := by
    simp only [map_mul, map_pow, u, Complex.conj_ofReal, ← Complex.exp_conj, ← complexErfc_conj]
  set w : ℂ := a * Complex.exp (a ^ 2 * (t : ℂ)) * complexErfc (a * u)
  rw [← hconj_w]
  have hratio : (starRingEnd ℂ w - w) / (starRingEnd ℂ a - a) = ((w.im / a.im : ℝ) : ℂ) := by
    rw [show starRingEnd ℂ w - w = ((-2 * w.im : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp; ring,
      show starRingEnd ℂ a - a = ((-2 * a.im : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp; ring]
    have ha_ne : ((-2 * a.im : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) ha)
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast; field_simp
  rw [div_mul_eq_mul_div, mul_div_assoc, hratio, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- Unconditional real-valuedness of `widomHinchVACF` at the Widom–Hinch roots. -/
theorem widomHinchVACF_roots_im_eq_zero (N : ℕ) (kB T : ℝ) {z ζ M : ℝ} (hM : M ≠ 0)
    (t : ℝ) :
    (widomHinchVACF N kB T M (widomHinchRootA z ζ M) (widomHinchRootB z ζ M) t).im = 0 := by
  rcases le_or_gt (4 * ζ * M) (z ^ 2) with hdisc | hdisc
  · obtain ⟨ha, hb⟩ := widomHinchRoots_real_regime hdisc
    rw [ha, hb]; exact widomHinchVACF_im_eq_zero_of_real N kB T M _ _ t
  · obtain ⟨hb, him, _⟩ := widomHinchRoots_conj_regime hdisc hM
    rw [hb]
    exact widomHinchVACF_im_eq_zero_of_conj N kB T M (him ▸ div_ne_zero
      (Real.sqrt_ne_zero'.mpr (sub_pos.mpr hdisc)) (mul_ne_zero (by norm_num) hM)) t

/-- Laplace transform `∫_{0}^{∞} exp(-s t) exp(c² t) erfc(c √t) dt = 1 / (√s (√s + c))`. -/
theorem laplaceTransform_exp_mul_erfc_sqrt (c : ℂ) {s : ℝ} (hs : 2 * ‖c‖ ^ 2 < s) :
    ∫ t in Ioi (0 : ℝ),
        Complex.exp (-s * t) * (Complex.exp (c ^ 2 * t) * complexErfc (c * Real.sqrt t)) =
      1 / ((Real.sqrt s : ℂ) * ((Real.sqrt s : ℂ) + c)) := by
  have hs_pos : 0 < s := by linarith [sq_nonneg ‖c‖]
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hsqrt_s : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  have hc_lt : ‖c‖ < Real.sqrt s := Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg ‖c‖])
  have hk_ne : -((s : ℂ) - c ^ 2) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    have hle : (c ^ 2).re ≤ ‖c‖ ^ 2 := (Complex.re_le_norm (c ^ 2)).trans_eq (norm_pow c 2)
    simp only [Complex.neg_re, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [sq_nonneg ‖c‖]
  have hdecay : 0 < s - c.re ^ 2 := by
    have hre_sq : c.re ^ 2 ≤ ‖c‖ ^ 2 :=
      (sq_abs c.re).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm c) 2
    linarith [sq_nonneg ‖c‖]
  let k : ℂ := -((s : ℂ) - c ^ 2)
  let F : ℝ → ℂ := fun t ↦
    (Complex.exp (k * (t : ℂ)) / k) * complexErfc (c * (Real.sqrt t : ℂ))
  let term1 : ℝ → ℂ := fun t ↦
    Complex.exp (-s * t) * (Complex.exp (c ^ 2 * t) * complexErfc (c * Real.sqrt t))
  let term2 : ℝ → ℂ := fun t ↦ (c / (Real.sqrt Real.pi * ((s : ℂ) - c ^ 2))) *
    Complex.ofRealCLM (t ^ (-1 / 2 : ℝ) * Real.exp (-s * t))
  have hint1 : IntegrableOn term1 (Ioi 0) := integrableOn_exp_mul_erfc_sqrt c hs
  have hint_real : IntegrableOn (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ) * Real.exp (-s * t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -1 / 2) (b := s)
      (by norm_num) zero_lt_one hs_pos
  have hint2 : IntegrableOn term2 (Ioi 0) :=
    (Complex.ofRealCLM.integrable_comp hint_real).const_mul _
  have htop : Tendsto F atTop (𝓝 0) := by
    have hbound : ∀ᶠ t : ℝ in atTop, ‖F t‖ ≤ (2 / ‖k‖) * Real.exp (-(s - c.re ^ 2) * t) +
        (2 / (Real.sqrt Real.pi * ‖k‖)) * |c.im| * (t ^ (1 / 2 : ℝ) * Real.exp (-s * t)) := by
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      rw [show F t = term1 t / k by
        dsimp [F, term1]
        rw [div_mul_eq_mul_div, ← mul_assoc, ← Complex.exp_add,
          show k * (t : ℂ) = -(s : ℂ) * t + c ^ 2 * t by dsimp [k]; ring],
        norm_div, div_eq_mul_inv, mul_comm _ (‖k‖⁻¹)]
      calc ‖k‖⁻¹ * ‖term1 t‖ ≤ ‖k‖⁻¹ * (2 * Real.exp (-(s - c.re ^ 2) * t) +
            (2 / Real.sqrt Real.pi) * |c.im| * (t ^ (1 / 2 : ℝ) * Real.exp (-s * t))) :=
            mul_le_mul_of_nonneg_left (norm_exp_mul_erfc_sqrt_le c s ht)
              (inv_nonneg.mpr (norm_nonneg k))
        _ = (2 / ‖k‖) * Real.exp (-(s - c.re ^ 2) * t) +
            (2 / (Real.sqrt Real.pi * ‖k‖)) * |c.im| * (t ^ (1 / 2 : ℝ) * Real.exp (-s * t)) := by
          ring
    have ht1 : Tendsto (fun t : ℝ ↦ (2 / ‖k‖) * Real.exp (-(s - c.re ^ 2) * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hdecay) tendsto_id)).const_mul (2 / ‖k‖)
    have ht2 : Tendsto (fun t : ℝ ↦ (2 / (Real.sqrt Real.pi * ‖k‖)) * |c.im| *
        (t ^ (1 / 2 : ℝ) * Real.exp (-s * t))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2 : ℝ) s hs_pos).const_mul
        ((2 / (Real.sqrt Real.pi * ‖k‖)) * |c.im|)
    exact squeeze_zero_norm' hbound (by simpa using ht1.add ht2)
  have hcont_F : Continuous F :=
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).div_const k).mul
      (continuous_complexErfc.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sqrt)))
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    hcont_F.continuousAt.continuousWithinAt
    (fun t ht ↦ hasDerivAt_exp_mul_erfc_sqrt c ht hk_ne) (hint1.add hint2) htop
  have hF0 : F 0 = -1 / ((s : ℂ) - c ^ 2) := by
    simp only [F, k, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Real.sqrt_zero,
      complexErfc_zero, mul_one, div_neg]; ring
  have hint2_val : (∫ t in Ioi (0 : ℝ), term2 t) =
      c / ((Real.sqrt s : ℂ) * ((s : ℂ) - c ^ 2)) := by
    have hgamma : (∫ t in Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) * Real.exp (-s * t)) =
        (Real.sqrt s)⁻¹ * Real.sqrt Real.pi := by
      have hg := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -1 / 2) (b := s)
        zero_lt_one (by norm_num) hs_pos
      simp only [Real.rpow_one] at hg
      rw [hg, show -(-1 / 2 + 1 : ℝ) / 1 = -(1 / 2) by norm_num,
        show (-1 / 2 + 1 : ℝ) / 1 = 1 / 2 by norm_num, Real.rpow_neg hs_pos.le,
        ← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq]; ring
    dsimp only [term2]
    rw [integral_const_mul, Complex.ofRealCLM.integral_comp_comm hint_real, hgamma,
      Complex.ofRealCLM_apply]
    have hsqrt_pi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsub_ne : (s : ℂ) - c ^ 2 ≠ 0 := fun h ↦ hk_ne (by simp [h])
    push_cast; field_simp
  rw [integral_add hint1 hint2, hF0, hint2_val] at hftc
  have hint1_eq : (∫ t in Ioi (0 : ℝ), term1 t) =
      1 / ((s : ℂ) - c ^ 2) - c / ((Real.sqrt s : ℂ) * ((s : ℂ) - c ^ 2)) := by
    rw [eq_sub_iff_add_eq, hftc]; ring
  have hsqrt_sq : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hs_pos.le]
  have hadd_ne : (Real.sqrt s : ℂ) + c ≠ 0 := fun h0 ↦ hc_lt.ne
    (by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, Complex.norm_of_nonneg hsqrt_pos.le])
  have hdiff_ne : (Real.sqrt s : ℂ) - c ≠ 0 := fun h0 ↦ hc_lt.ne
    (by rw [(sub_eq_zero.mp h0).symm, Complex.norm_of_nonneg hsqrt_pos.le])
  change (∫ t in Ioi (0 : ℝ), term1 t) = 1 / ((Real.sqrt s : ℂ) * ((Real.sqrt s : ℂ) + c))
  rw [hint1_eq, show (s : ℂ) - c ^ 2 = ((Real.sqrt s : ℂ) - c) * ((Real.sqrt s : ℂ) + c) by
    rw [← hsqrt_sq]; ring]
  field_simp

/-- Laplace transform of `widomHinchVACF`: `ℒ{⟨v(0)v(t)⟩}(s) = N k_B T / (M s + z √s + ζ)`. -/
theorem laplaceTransform_widomHinchVACF (N : ℕ) (kB T : ℝ) {z ζ M s : ℝ}
    (hM : M ≠ 0) (hab : widomHinchRootA z ζ M ≠ widomHinchRootB z ζ M)
    (ha : 2 * ‖widomHinchRootA z ζ M‖ ^ 2 < s) (hb : 2 * ‖widomHinchRootB z ζ M‖ ^ 2 < s) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) *
        widomHinchVACF N kB T M (widomHinchRootA z ζ M) (widomHinchRootB z ζ M) t =
      ((N * kB * T : ℂ) / ((M : ℂ) * s + z * Real.sqrt s + ζ)) := by
  let a := widomHinchRootA z ζ M; let b := widomHinchRootB z ζ M
  let fa : ℝ → ℂ := fun t ↦
    Complex.exp (-s * t) * (Complex.exp (a ^ 2 * t) * complexErfc (a * Real.sqrt t))
  let fb : ℝ → ℂ := fun t ↦
    Complex.exp (-s * t) * (Complex.exp (b ^ 2 * t) * complexErfc (b * Real.sqrt t))
  have hint_a : IntegrableOn fa (Ioi 0) := integrableOn_exp_mul_erfc_sqrt a ha
  have hint_b : IntegrableOn fb (Ioi 0) := integrableOn_exp_mul_erfc_sqrt b hb
  have hcongr : (∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * widomHinchVACF N kB T M a b t) =
      (((N * kB * T / M : ℝ) : ℂ) / (b - a)) *
        (b * (∫ t in Ioi (0 : ℝ), fb t) - a * (∫ t in Ioi (0 : ℝ), fa t)) := by
    rw [← integral_const_mul b fb, ← integral_const_mul a fa,
      ← integral_sub (hint_b.const_mul b) (hint_a.const_mul a), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [widomHinchVACF_def]; dsimp [fa, fb]; ring
  rw [hcongr, laplaceTransform_exp_mul_erfc_sqrt b hb, laplaceTransform_exp_mul_erfc_sqrt a ha]
  have hs_pos : 0 < s := by linarith [sq_nonneg ‖a‖]
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hsqrt_ne : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  have ha_lt : ‖a‖ < Real.sqrt s := Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg ‖a‖])
  have hb_lt : ‖b‖ < Real.sqrt s := Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg ‖b‖])
  have ha_ne : (Real.sqrt s : ℂ) + a ≠ 0 := fun h0 ↦ ha_lt.ne
    (by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, Complex.norm_of_nonneg hsqrt_pos.le])
  have hb_ne : (Real.sqrt s : ℂ) + b ≠ 0 := fun h0 ↦ hb_lt.ne
    (by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, Complex.norm_of_nonneg hsqrt_pos.le])
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hM_c : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  obtain ⟨hsum, hprod⟩ := widomHinchRoots_vieta hM
  have hsqrt_sq : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hs_pos.le]
  have hquad : ((Real.sqrt s : ℂ) + a) * ((Real.sqrt s : ℂ) + b) =
      ((M : ℂ) * s + z * Real.sqrt s + ζ) / M := by
    calc ((Real.sqrt s : ℂ) + a) * ((Real.sqrt s : ℂ) + b)
        = (Real.sqrt s : ℂ) ^ 2 + (a + b) * (Real.sqrt s : ℂ) + a * b := by ring
      _ = ((M : ℂ) * s + z * Real.sqrt s + ζ) / M := by rw [hsqrt_sq, hsum, hprod]; field_simp
  have hden : (M : ℂ) * s + z * Real.sqrt s + ζ ≠ 0 := fun h0 ↦
    mul_ne_zero ha_ne hb_ne (by rw [hquad, h0, zero_div])
  calc (((N * kB * T / M : ℝ) : ℂ) / (b - a)) *
        (b * (1 / ((Real.sqrt s : ℂ) * ((Real.sqrt s : ℂ) + b))) -
          a * (1 / ((Real.sqrt s : ℂ) * ((Real.sqrt s : ℂ) + a))))
      = (((N * kB * T : ℂ) / M) / (b - a)) *
          ((b - a) / (((Real.sqrt s : ℂ) + a) * ((Real.sqrt s : ℂ) + b))) := by
        push_cast; field_simp; ring
    _ = ((N * kB * T : ℂ) / M) / (((M : ℂ) * s + z * Real.sqrt s + ζ) / M) := by
        rw [← hquad]; field_simp
    _ = (N * kB * T : ℂ) / ((M : ℂ) * s + z * Real.sqrt s + ζ) := by field_simp

/-! ### 3. Parallel Dashpot–Inerpot–Inerter Network, Fluidity & PSD (Eqs. (69)–(72)) -/

/-- Scott Blair inerpot parameter `μ_{3/2} = R √(ρ_f η)` (line 1295). -/
@[expose] def hydrodynamicInerpotCoeff (R ρf η : ℝ) : ℝ := R * Real.sqrt (ρf * η)
theorem hydrodynamicInerpotCoeff_def (R ρf η : ℝ) :
    hydrodynamicInerpotCoeff R ρf η = R * Real.sqrt (ρf * η) := rfl

/-- Distributed inertance `m_R = M / (6πR) = (2/9) R² ρ_f (ρ_p / ρ_f + 1/2)` (lines 1295–1296). -/
@[expose] def hydrodynamicDistributedInertance (R ρp ρf : ℝ) : ℝ :=
  (2 / 9) * R ^ 2 * ρf * (ρp / ρf + 1 / 2)
theorem hydrodynamicDistributedInertance_def (R ρp ρf : ℝ) :
    hydrodynamicDistributedInertance R ρp ρf = (2 / 9) * R ^ 2 * ρf * (ρp / ρf + 1 / 2) := rfl

/-- Agreement between `virtualParticleMass R ρp ρf / (6πR)` and distributed inertance `m_R`. -/
theorem hydrodynamicDistributedInertance_eq_div {R ρp ρf : ℝ} (hR : R ≠ 0) (hρf : ρf ≠ 0) :
    virtualParticleMass R ρp ρf / (6 * Real.pi * R) =
      hydrodynamicDistributedInertance R ρp ρf := by
  rw [virtualParticleMass_def, hydrodynamicDistributedInertance_def]
  have hpi := Real.pi_ne_zero; field_simp; ring

/-- Constitutive stress `τ(t) = η γ'(t) + μ_{3/2} (d²/dt² I_{0^+}^{1/2} γ)(t) + m_R γ''(t)`
(Eq. (69)), using the canonical order-`3/2` Riemann–Liouville fractional derivative
`D_{0^+}^{3/2} γ = d²/dt² (I_{0^+}^{1/2} γ)`. -/
@[expose] def hydrodynamicMemoryStress (η μ32 mR : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ := η * deriv γ t +
  μ32 * iteratedDeriv 2 (MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 γ) t +
  mR * deriv (deriv γ) t
theorem hydrodynamicMemoryStress_def (η μ32 mR : ℝ) (γ : ℝ → ℝ) (t : ℝ) :
    hydrodynamicMemoryStress η μ32 mR γ t = η * deriv γ t +
      μ32 * iteratedDeriv 2 (MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 γ) t +
      mR * deriv (deriv γ) t := rfl

/-- Scaling `hydrodynamicMemoryStress` by `6 π R` recovers the fractional Boussinesq–Basset
Langevin operator for `v = γ'` whenever `γ(0) = 0`. -/
theorem hydrodynamicMemoryStress_eq_boussinesqBasset_div
    {R ρp ρf η : ℝ} {γ : ℝ → ℝ} {b t : ℝ}
    (hR : R ≠ 0) (hρf : ρf ≠ 0)
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 b)) (ht : t ∈ Ioo 0 b) (hγ0 : γ 0 = 0) :
    6 * Real.pi * R *
        hydrodynamicMemoryStress η (hydrodynamicInerpotCoeff R ρf η)
          (hydrodynamicDistributedInertance R ρp ρf) γ t =
      virtualParticleMass R ρp ρf * deriv (deriv γ) t +
        bassetMemoryCoeff R ρf η * MeasureTheory.riemannLiouvilleDeriv (1 / 2) 0 (deriv γ) t +
        stokesDrag R η * deriv γ t := by
  have hev : MeasureTheory.riemannLiouvilleDeriv (1 / 2) 0 γ =ᶠ[𝓝 t]
      MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (deriv γ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact (riemannLiouvilleIntegral_half_deriv_eq hγ hx hγ0).symm
  have hrl0 : iteratedDeriv 2 (MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 γ) t =
      deriv (MeasureTheory.riemannLiouvilleDeriv (1 / 2) 0 γ) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    congr 1
    ext x
    rw [MeasureTheory.riemannLiouvilleDeriv_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hrl : iteratedDeriv 2 (MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 γ) t =
      MeasureTheory.riemannLiouvilleDeriv (1 / 2) 0 (deriv γ) t := by
    rw [hrl0, hev.deriv_eq, MeasureTheory.riemannLiouvilleDeriv_def,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rw [hydrodynamicMemoryStress_def, hrl, ← hydrodynamicDistributedInertance_eq_div hR hρf,
    hydrodynamicInerpotCoeff_def, bassetMemoryCoeff_def, stokesDrag_def]
  have hpi := Real.pi_ne_zero
  field_simp
  ring

/-- For `γ ∈ C²` with `γ(0) = 0` and `γ'(0) = 0`, the fractional term in
`hydrodynamicMemoryStress` coincides with the order-`1 / 2` integral of `γ''`. -/
theorem hydrodynamicMemoryStress_eq_caputo
    {η μ32 mR : ℝ} {γ : ℝ → ℝ} {t : ℝ}
    (hγ : ContDiff ℝ 2 γ) (ht : 0 < t) (hγ0 : γ 0 = 0) (hγ'0 : deriv γ 0 = 0) :
    hydrodynamicMemoryStress η μ32 mR γ t =
      η * deriv γ t +
        μ32 * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (iteratedDeriv 2 γ) t +
        mR * deriv (deriv γ) t := by
  have ht' : t ∈ Ioo 0 (t + 1) := ⟨ht, by linarith⟩
  have hγ1 : ContDiffOn ℝ 1 γ (Icc 0 (t + 1)) :=
    (hγ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffOn
  have hγ'1 : ContDiffOn ℝ 1 (deriv γ) (Icc 0 (t + 1)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) γ from hγ)).2.2.contDiffOn
  have hev : MeasureTheory.riemannLiouvilleDeriv (1 / 2) 0 γ =ᶠ[𝓝 t]
      MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (deriv γ) := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with x hx
    exact (riemannLiouvilleIntegral_half_deriv_eq hγ1 hx hγ0).symm
  have hrl0 : iteratedDeriv 2 (MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 γ) t =
      deriv (MeasureTheory.riemannLiouvilleDeriv (1 / 2) 0 γ) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    congr 1
    ext x
    rw [MeasureTheory.riemannLiouvilleDeriv_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hrl1 : iteratedDeriv 2 (MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 γ) t =
      MeasureTheory.riemannLiouvilleDeriv (1 / 2) 0 (deriv γ) t := by
    rw [hrl0, hev.deriv_eq, MeasureTheory.riemannLiouvilleDeriv_def,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hrl : iteratedDeriv 2 (MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 γ) t =
      MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (iteratedDeriv 2 γ) t := by
    rw [hrl1, ← riemannLiouvilleIntegral_half_deriv_eq hγ'1 ht' hγ'0]
    congr 1
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hydrodynamicMemoryStress_def, hrl]

/-- Complex dynamic modulus `𝒢(ω) = iωη + μ_{3/2} (iω)^{3/2} - m_R ω²` (Eqs. (69)–(70)). -/
@[expose] def hydrodynamicMemoryModulus (η μ32 mR ω : ℝ) : ℂ := Complex.I * ω * η +
  (μ32 : ℂ) * (Complex.I * (ω : ℂ)) ^ (3 / 2 : ℂ) - (mR : ℂ) * (ω : ℂ) ^ 2
theorem hydrodynamicMemoryModulus_def (η μ32 mR ω : ℝ) :
    hydrodynamicMemoryModulus η μ32 mR ω = Complex.I * ω * η +
      (μ32 : ℂ) * (Complex.I * (ω : ℂ)) ^ (3 / 2 : ℂ) - (mR : ℂ) * (ω : ℂ) ^ 2 := rfl

private lemma hydrodynamicMemoryFluidity_den_ne_zero {η μ32 mR ω : ℝ}
    (hη : 0 ≤ η) (hμ32 : 0 ≤ μ32) (hmR : 0 < mR) (hω : 0 < ω) :
    ((η / mR : ℝ) : ℂ) + ((μ32 / mR : ℝ) : ℂ) * (Complex.I * (ω : ℂ)) ^ (1 / 2 : ℂ) +
      Complex.I * ω ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
  rw [cpow_I_mul_ofReal_half hω.le] at hre him
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, sub_zero, mul_zero, add_zero, Complex.zero_re,
    Complex.add_im, Complex.mul_im, one_mul, zero_add, Complex.zero_im] at hre him
  have hcos : 0 ≤ Real.cos (Real.pi / 4) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : 0 ≤ Real.sin (Real.pi / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hpos : 0 < (η / mR + (μ32 / mR) * (ω ^ (1 / 2 : ℝ) * Real.cos (Real.pi / 4))) +
      ((μ32 / mR) * (ω ^ (1 / 2 : ℝ) * Real.sin (Real.pi / 4)) + ω) := by positivity
  exact hpos.ne' (by linarith)

/-- Complex dynamic fluidity `φ(ω) = iω / 𝒢(ω)` of the hydrodynamic memory network (Eq. (70)). -/
theorem hydrodynamicMemoryFluidity_eq {η μ32 mR ω : ℝ}
    (hη : 0 ≤ η) (hμ32 : 0 ≤ μ32) (hmR : 0 < mR) (hω : 0 < ω) :
    complexDynamicFluidity (hydrodynamicMemoryModulus η μ32 mR) ω =
      (1 / (mR : ℂ)) * (1 / (((η / mR : ℝ) : ℂ) +
        ((μ32 / mR : ℝ) : ℂ) * (Complex.I * (ω : ℂ)) ^ (1 / 2 : ℂ) + Complex.I * ω)) := by
  rw [complexDynamicFluidity_def, hydrodynamicMemoryModulus_def,
    cpow_I_mul_ofReal_three_halves hω.ne']
  have hmR_c : (mR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmR.ne'
  have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hI := Complex.I_ne_zero; have hden := hydrodynamicMemoryFluidity_den_ne_zero hη hμ32 hmR hω
  have hsub1 : (mR : ℂ) * ((η / mR : ℝ) : ℂ) = (η : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hmR.ne']
  have hsub2 : (mR : ℂ) * ((μ32 / mR : ℝ) : ℂ) = (μ32 : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hmR.ne']
  rw [show Complex.I * (ω : ℂ) * (η : ℂ) +
      (μ32 : ℂ) * (Complex.I * (ω : ℂ) * (Complex.I * (ω : ℂ)) ^ (1 / 2 : ℂ)) -
      (mR : ℂ) * (ω : ℂ) ^ 2 = Complex.I * (ω : ℂ) * (mR : ℂ) * (((η / mR : ℝ) : ℂ) +
        ((μ32 / mR : ℝ) : ℂ) * (Complex.I * (ω : ℂ)) ^ (1 / 2 : ℂ) + Complex.I * ω) by
    calc _ = Complex.I * (ω : ℂ) * ((mR : ℂ) * ((η / mR : ℝ) : ℂ) +
              (mR : ℂ) * ((μ32 / mR : ℝ) : ℂ) * (Complex.I * (ω : ℂ)) ^ (1 / 2 : ℂ)) +
              (mR : ℂ) * (ω : ℂ) ^ 2 * Complex.I ^ 2 := by
            rw [hsub1, hsub2, Complex.I_sq]; ring
      _ = _ := by ring]
  field_simp

/-- Partial-fraction bridge matching the Widom–Hinch fraction to `(N k_B T / (6πR)) φ(ω)`. -/
theorem widomHinchPartialFraction_eq_fluidity (N : ℕ) (kB T : ℝ) {R η μ32 mR ω : ℝ}
    (hR : 0 < R) (hη : 0 ≤ η) (hμ32 : 0 ≤ μ32) (hmR : 0 < mR) (hω : 0 < ω)
    (hdisc : (6 * Real.pi * R * μ32) ^ 2 ≠ 4 * stokesDrag R η * (6 * Real.pi * R * mR)) :
    let M := 6 * Real.pi * R * mR
    let z := 6 * Real.pi * R * μ32
    let ζ := stokesDrag R η
    let a := widomHinchRootA z ζ M
    let b := widomHinchRootB z ζ M
    let w := (Complex.I * (ω : ℂ)) ^ (1 / 2 : ℂ)
    ((N * kB * T / M : ℝ) : ℂ) / (b - a) * (b / (w * (w + b)) - a / (w * (w + a))) =
      (((N * kB * T) / (6 * Real.pi * R) : ℝ) : ℂ) *
        complexDynamicFluidity (hydrodynamicMemoryModulus η μ32 mR) ω := by
  intro M z ζ a b w
  rw [hydrodynamicMemoryFluidity_eq hη hμ32 hmR hω]
  have hpi_pos := Real.pi_pos; have hM_ne : M ≠ 0 := by positivity
  have hM_c : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_ne
  have hR_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmR_c : (mR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmR.ne'
  have hba : b - a ≠ 0 := by
    rw [show b - a = -((((z ^ 2 - 4 * ζ * M : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) / M by
        dsimp [a, b]; rw [widomHinchRootA_def, widomHinchRootB_def]; ring,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hdisc))]
    exact div_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) hM_c
  have hw_ne : w ≠ 0 := by
    dsimp [w]
    rw [Complex.cpow_def_of_ne_zero
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne'))]
    exact Complex.exp_ne_zero _
  obtain ⟨hsum, hprod⟩ := widomHinchRoots_vieta hM_ne
  have hquad : (w + a) * (w + b) =
      ((η / mR : ℝ) : ℂ) + ((μ32 / mR : ℝ) : ℂ) * w + Complex.I * ω := by
    have hsum' : a + b = ((μ32 / mR : ℝ) : ℂ) := by
      rw [show a + b = widomHinchRootA z ζ M + widomHinchRootB z ζ M from rfl, hsum]
      dsimp [z, M]; push_cast; field_simp
    have hprod' : a * b = ((η / mR : ℝ) : ℂ) := by
      rw [show a * b = widomHinchRootA z ζ M * widomHinchRootB z ζ M from rfl, hprod]
      dsimp [ζ, M]; rw [stokesDrag_def]; push_cast; field_simp
    rw [show (w + a) * (w + b) = w ^ 2 + (a + b) * w + a * b by ring,
      cpow_I_mul_ofReal_half_sq ω, hsum', hprod']; ring
  have hwa_wb_ne : (w + a) * (w + b) ≠ 0 :=
    hquad ▸ hydrodynamicMemoryFluidity_den_ne_zero hη hμ32 hmR hω
  obtain ⟨hwa_ne, hwb_ne⟩ := mul_ne_zero_iff.mp hwa_wb_ne
  calc ((N * kB * T / M : ℝ) : ℂ) / (b - a) * (b / (w * (w + b)) - a / (w * (w + a)))
      = (((N * kB * T : ℂ) / M) / (b - a)) * ((b - a) / ((w + a) * (w + b))) := by
        push_cast; field_simp; ring
    _ = (((N * kB * T) / (6 * Real.pi * R) : ℝ) : ℂ) * ((1 / (mR : ℂ)) *
          (1 / (((η / mR : ℝ) : ℂ) + ((μ32 / mR : ℝ) : ℂ) * w + Complex.I * ω))) := by
        rw [← hquad]; dsimp [M]; push_cast; field_simp

/-- Real part of the complex dynamic fluidity `φ(ω)` for hydrodynamic memory (Eq. (71)). -/
theorem hydrodynamicMemoryFluidity_re {η μ32 mR ω : ℝ}
    (hη : 0 ≤ η) (hμ32 : 0 ≤ μ32) (hmR : 0 < mR) (hω : 0 < ω) :
    (complexDynamicFluidity (hydrodynamicMemoryModulus η μ32 mR) ω).re = (1 / mR) *
      ((η / mR + (μ32 / mR) * ω ^ (1 / 2 : ℝ) * Real.cos (Real.pi / 4)) /
        ((η / mR + (μ32 / mR) * ω ^ (1 / 2 : ℝ) * Real.cos (Real.pi / 4)) ^ 2 +
          (ω + (μ32 / mR) * ω ^ (1 / 2 : ℝ) * Real.sin (Real.pi / 4)) ^ 2)) := by
  rw [hydrodynamicMemoryFluidity_eq hη hμ32 hmR hω, cpow_I_mul_ofReal_half hω.le,
    show (1 / (mR : ℂ)) = (((1 / mR : ℝ)) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  congr 1; rw [Complex.div_re]; simp [Complex.normSq_apply]; ring

/-- Dimensionless density ratio `γ = (1 / 9)(1 + 2 ρ_p / ρ_f)` (lines 1387–1388). -/
@[expose] def hydrodynamicDensityRatio (ρp ρf : ℝ) : ℝ := (1 / 9) * (1 + 2 * ρp / ρf)
theorem hydrodynamicDensityRatio_def (ρp ρf : ℝ) :
    hydrodynamicDensityRatio ρp ρf = (1 / 9) * (1 + 2 * ρp / ρf) := rfl

/-- Equivalence `η m_R / μ_{3/2}² = (1 / 9)(1 + 2 ρ_p / ρ_f) = γ` (lines 1387–1388). -/
theorem hydrodynamicDensityRatio_eq {R ρp ρf η : ℝ}
    (hR : R ≠ 0) (hρf : 0 < ρf) (hη : 0 < η) :
    (η * hydrodynamicDistributedInertance R ρp ρf) / (hydrodynamicInerpotCoeff R ρf η) ^ 2 =
      hydrodynamicDensityRatio ρp ρf := by
  rw [hydrodynamicDistributedInertance_def, hydrodynamicInerpotCoeff_def,
    hydrodynamicDensityRatio_def, mul_pow, Real.sq_sqrt (mul_nonneg hρf.le hη.le)]
  have hρf_ne := hρf.ne'; have hη_ne := hη.ne'; field_simp; ring

/-- Closed-form hydrodynamic-memory Brownian PSD in `λ = (m_R/μ_{3/2})²`, `γ = η m_R/μ_{3/2}²`. -/
theorem hydrodynamicMemoryPSD_eq (N : ℕ) (kB T : ℝ) {R η μ32 mR ω : ℝ}
    (hη : 0 < η) (hμ32 : 0 < μ32) (hmR : 0 < mR) (hω : 0 < ω) :
    brownianPSDFromFluidity N kB T R
        (complexDynamicFluidity (hydrodynamicMemoryModulus η μ32 mR)) ω =
      ((N * kB * T) / (3 * Real.pi * R)) * (mR / μ32 ^ 2) *
        (((η * mR / μ32 ^ 2) +
            (ω * (mR / μ32) ^ 2) ^ (1 / 2 : ℝ) * Real.cos (Real.pi / 4)) /
          (((η * mR / μ32 ^ 2) +
              (ω * (mR / μ32) ^ 2) ^ (1 / 2 : ℝ) * Real.cos (Real.pi / 4)) ^ 2 +
            (ω * (mR / μ32) ^ 2 +
              (ω * (mR / μ32) ^ 2) ^ (1 / 2 : ℝ) * Real.sin (Real.pi / 4)) ^ 2)) := by
  rw [brownianPSDFromFluidity_def, hydrodynamicMemoryFluidity_re hη.le hμ32.le hmR hω,
    show (ω * (mR / μ32) ^ 2) ^ (1 / 2 : ℝ) = ω ^ (1 / 2 : ℝ) * (mR / μ32) by
      rw [Real.mul_rpow hω.le (sq_nonneg _), ← Real.rpow_natCast (mR / μ32) 2,
        ← Real.rpow_mul (div_nonneg hmR.le hμ32.le)]; norm_num]
  have hμ_ne := hμ32.ne'; have hmR_ne := hmR.ne'
  have hcos : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hω_pos : 0 < ω ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hω _
  have hden1 : (η / mR + μ32 / mR * ω ^ (1 / 2 : ℝ) * Real.cos (Real.pi / 4)) ^ 2 +
      (ω + μ32 / mR * ω ^ (1 / 2 : ℝ) * Real.sin (Real.pi / 4)) ^ 2 ≠ 0 := by positivity
  have hden2 : (η * mR / μ32 ^ 2 + ω ^ (1 / 2 : ℝ) * (mR / μ32) * Real.cos (Real.pi / 4)) ^ 2 +
      (ω * (mR / μ32) ^ 2 + ω ^ (1 / 2 : ℝ) * (mR / μ32) * Real.sin (Real.pi / 4)) ^ 2 ≠ 0 := by
    positivity
  field_simp

/-- Memoryless limit (`μ_{3/2} = 0`): reduces to Newtonian viscous fluid PSD Eq. (15) / (28). -/
theorem hydrodynamicMemoryPSD_zero_memory (N : ℕ) (kB T : ℝ) {R η m ω : ℝ}
    (hR : 0 < R) (hη : 0 < η) (hm : 0 < m) (hω : 0 < ω) :
    brownianPSDFromFluidity N kB T R
        (complexDynamicFluidity (hydrodynamicMemoryModulus η 0 (distributedInertance m R))) ω =
      viscousFluidPSD N kB T R η (dissipationTime m R η) ω := by
  have hmR : 0 < distributedInertance m R := by rw [distributedInertance_def]; positivity
  rw [brownianPSDFromFluidity_def, hydrodynamicMemoryFluidity_re hη.le le_rfl hmR hω,
    viscousFluidPSD_def, distributedInertance_def, dissipationTime_def]
  have hpi := Real.pi_ne_zero; have hR_ne := hR.ne'; have hη_ne := hη.ne'
  have hm_ne := hm.ne'; have hω_ne := hω.ne'
  simp only [zero_div, zero_mul, add_zero]; field_simp

/-- Melamine in water (`ρ_p = 1570`, `ρ_f = 1000` kg/m³): `γ = 46 / 100 = 0.46` (Fig. 11). -/
theorem melamine_in_water_densityRatio : hydrodynamicDensityRatio 1570 1000 = 46 / 100 := by
  rw [hydrodynamicDensityRatio_def]; norm_num

/-- Melamine in acetone (`ρ_p = 1570`, `ρ_f = 784` kg/m³): `γ = 109 / 196 ≈ 5 / 9` (Fig. 11). -/
theorem melamine_in_acetone_densityRatio :
    hydrodynamicDensityRatio 1570 784 = 109 / 196 ∧ (1 / 9 : ℝ) * (1 + 2 * 2) = 5 / 9 := by
  rw [hydrodynamicDensityRatio_def]; norm_num

end Papers.arxiv_2602_02297
