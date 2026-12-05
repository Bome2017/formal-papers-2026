module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Hamza, "On the blow-up of
   solutions to scale-invariant wave equations with damping and mass: Beyond the positive
   discriminant restriction", arXiv:2604.06478, https://arxiv.org/abs/2604.06478. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_06478/README.md.
-/

public import PaperLib.Analysis.Wave.HelmholtzEigenfunction
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Separable Test Functions, Adjoint Wave Identities, and Ball Integral Estimates

This module constructs the separable spacetime test-function family
`ψ_d^η(x, t) = ρ_d^η(t) φ^η(x)` on `ℝ^n × (-1, ∞)` used to prove finite-time blow-up for the
scale-invariant damped wave equation with mass term and time-derivative nonlinearity regardless of
the sign of the discriminant `δ = (μ - 1)^2 - 4 ν^2`.

## Main declarations

* `Papers.arxiv_2604_06478.sphereArea`, `Papers.arxiv_2604_06478.spatialPhi`: unnormalized
  spherical Helmholtz eigenfunction `φ^η(x)` on `ℝ^n`, proved equal to
  `sphereArea n * TauCeti.sphericalHelmholtzScaled n η x`, with smoothness, positivity, bounds, and
  `Δ (spatialPhi n η) x = η ^ 2 * spatialPhi n η x`.
* `Papers.arxiv_2604_06478.temporalRho`, `Papers.arxiv_2604_06478.testPsi`: temporal factor
  `ρ_d^η(t) = (1 + t)^{d / 2} e^{-η t}` and separable test function `ψ_d^η(x, t)`, with joint
  smoothness, positivity, and exact first and second time derivatives.
* `Papers.arxiv_2604_06478.adjointWaveOp`, `Papers.arxiv_2604_06478.kernelK`,
  `Papers.arxiv_2604_06478.etaTilde`: formal adjoint wave operator `𝓛*_{μ,ν}`, residual kernel
  `𝓚_d^η(t)`, threshold `η̃(d, μ, ν) ≥ 2`, ODE/PDE adjoint identities, and `kernelK ≤ 0`.
* `Papers.arxiv_2604_06478.etaZero`, `Papers.arxiv_2604_06478.etaOne`,
  `Papers.arxiv_2604_06478.etaOnePaper`, `Papers.arxiv_2604_06478.coeffGamma`,
  `Papers.arxiv_2604_06478.coeffGamma1`, `Papers.arxiv_2604_06478.coeffLambda`,
  `Papers.arxiv_2604_06478.initConstC0`, `Papers.arxiv_2604_06478.initConstC1`: parameter
  thresholds, ODE coefficients, and initial-data test constants, with exact identities and bounds.
* `Papers.arxiv_2604_06478.exists_integral_closedBall_spatialPhi_rpow_le`,
  `Papers.arxiv_2604_06478.exists_integral_closedBall_spatialPhi_rpow_le_of_one_lt`,
  `Papers.arxiv_2604_06478.exists_integral_closedBall_testPsi_le`,
  `Papers.arxiv_2604_06478.exists_rpow_integral_closedBall_testPsi_ge`: Yordanov–Zhang closed-ball
  `L^r` estimates for `φ^η` (`r > 0` and `r > 1`) and `r = 1` power bounds for `ψ_d^η`.

## Source correspondence

* `Hamza_ARxiv1.tex` (`arXiv:2604.06478`): Section 3.1
  (`\eqref{cp}`, `\eqref{test12}`, `\eqref{test11}`, `\eqref{lmabdaK}`, Lemma 3.1
  `\label{lemtestf}`, `\eqref{r01}`–`\eqref{r2}`), Section 3.2–3.3 (`\eqref{C0fg}`, `\eqref{01}`,
  `\eqref{02}`, `\eqref{Cfg}`, `\eqref{gamma}`, `\eqref{Cfg0}`, `\eqref{eta1}`, `\eqref{gamma1}`,
  `\eqref{F1+bisb}`, `\eqref{G2+bis3}`, `\eqref{sigma1-exp}`), Lemma 3.6 (`\label{lem1}`,
  `\eqref{psi}`), and Section 4 (`\eqref{vt09}`).

## Formalization Notes

* In `\eqref{sigma1-exp}` (proof of Lemma 3.5), expanding `\eqref{F1+bisb}` into `\eqref{G2+bis3}`
  gives `- (d - 2 * μ) * (d + μ) / (8 * (1 + t) ^ 2)` in `coeffLambda` rather than
  `+ (d - 2 * μ) * (3 * d - μ - 8) / (8 * (1 + t) ^ 2)`; the lower bound `0 ≤ coeffLambda` and the
  statement of Lemma 3.5 remain valid unchanged.
* In `\eqref{eta1}` (Lemma 3.5), `etaOne` writes `|ν|` so that `2 ≤ etaOne d μ ν` holds for both
  signs of `ν` when `ν^2 > 0`, agreeing identically with `etaOnePaper` for `ν ≥ 0`.
-/

public section
noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2604_06478

/-! ### Spatial test function `φ^η` and spherical surface area -/

private instance : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
  ⟨fun ω ↦ by simpa [Subsingleton.elim (ω : EuclideanSpace ℝ (Fin 0)) 0] using
    norm_eq_of_mem_sphere ω⟩

/-- Surface area `|𝕊^{n-1}|` of the unit sphere in `ℝ^n` with respect to `volume.toSphere`. -/
def sphereArea (n : ℕ) : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ

/-- Definitional unfolding of `sphereArea`. -/
theorem sphereArea_def (n : ℕ) :
    sphereArea n = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ := by rfl

/-- Explicit Gamma-function formula for `sphereArea n` in positive dimension `1 ≤ n`. -/
theorem sphereArea_eq_gamma {n : ℕ} (hn : 1 ≤ n) :
    sphereArea n = 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  rw [sphereArea_def, measureReal_def, TauCeti.toSphere_volume_apply_univ,
    finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (div_nonneg (mul_nonneg zero_le_two
      (Real.rpow_nonneg Real.pi_pos.le _)) (Real.Gamma_pos_of_pos hn_pos).le)]

/-- In dimension `n = 0`, the unit sphere is empty and `sphereArea 0 = 0`. -/
@[simp, grind =] theorem sphereArea_zero : sphereArea 0 = 0 := by simp [sphereArea]

/-- In dimension `n = 1`, the unit `0`-sphere `{-1, 1}` has surface measure `2`. -/
@[simp, grind =] theorem sphereArea_one : sphereArea 1 = 2 := by
  rw [sphereArea_eq_gamma le_rfl]; norm_num [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have hpi : (Real.pi ^ (2⁻¹ : ℝ) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  field_simp

/-- Strict positivity of `sphereArea n` for `1 ≤ n`. -/
theorem sphereArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sphereArea n := by
  rw [sphereArea_eq_gamma hn]
  have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 2); positivity

/-- Nonnegativity of `sphereArea n` for every `n : ℕ`. -/
theorem sphereArea_nonneg (n : ℕ) : 0 ≤ sphereArea n := by
  rw [sphereArea_def]; exact measureReal_nonneg

/-- The spatial test function `φ^η : ℝ^n → ℝ`, equal to `e^{η x_0} + e^{-η x_0}` when `n = 1` and
to the unnormalized surface integral `∫_{𝕊^{n-1}} e^{η ⟪x, ω⟫} dω` when `n ≥ 2` (`0` if `n = 0`). -/
def spatialPhi (n : ℕ) (η : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : n = 1 then Real.exp (η * x ⟨0, by omega⟩) + Real.exp (-(η * x ⟨0, by omega⟩))
  else ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    Real.exp (η * ⟪x, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `spatialPhi`. -/
theorem spatialPhi_def (n : ℕ) (η : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialPhi n η x =
      if h : n = 1 then Real.exp (η * x ⟨0, by omega⟩) + Real.exp (-(η * x ⟨0, by omega⟩))
      else ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.exp (η * ⟪x, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by rfl

/-- One-dimensional formula `φ^η(x) = e^{η x_0} + e^{-η x_0}` on `ℝ^1`. -/
@[simp, grind =] theorem spatialPhi_one (η : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    spatialPhi 1 η x = Real.exp (η * x 0) + Real.exp (-(η * x 0)) := by simp [spatialPhi]

/-- Surface-integral formula `φ^η(x) = ∫_{𝕊^{n-1}} e^{η ⟪x, ω⟫} dω` for `2 ≤ n`. -/
theorem spatialPhi_of_two_le {n : ℕ} (hn : 2 ≤ n) (η : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialPhi n η x = ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Real.exp (η * ⟪x, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [spatialPhi_def]; split_ifs with h <;> [omega; rfl]

/-- Exact bridge `spatialPhi n η x = sphereArea n * TauCeti.sphericalHelmholtzScaled n η x`. -/
theorem spatialPhi_eq_sphereArea_mul_sphericalHelmholtzScaled (n : ℕ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    spatialPhi n η x = sphereArea n * TauCeti.sphericalHelmholtzScaled n η x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [spatialPhi, integral_of_isEmpty]
  rw [spatialPhi_def]; split_ifs with h1
  · subst h1
    rw [sphereArea_one, TauCeti.sphericalHelmholtzScaled_def,
      TauCeti.sphericalHelmholtz_dim_one_eq_add_exp_div_two]
    simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]; ring
  · have hpos : sphereArea n ≠ 0 := (sphereArea_pos hn).ne'
    rw [TauCeti.sphericalHelmholtzScaled_def, TauCeti.sphericalHelmholtz_eq_integral,
      ← sphereArea_def, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [real_inner_smul_left])

/-- Unified unnormalized sphere-integral representation of `spatialPhi` valid for every `n : ℕ`. -/
theorem spatialPhi_eq_sphereIntegral (n : ℕ) (η : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialPhi n η x = ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Real.exp (η * ⟪x, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [spatialPhi]
  have hpos : sphereArea n ≠ 0 := (sphereArea_pos hn).ne'
  rw [spatialPhi_eq_sphereArea_mul_sphericalHelmholtzScaled, TauCeti.sphericalHelmholtzScaled_def,
    TauCeti.sphericalHelmholtz_eq_integral, ← sphereArea_def, ← mul_assoc, mul_inv_cancel₀ hpos,
    one_mul]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [real_inner_smul_left])

/-- Value of `spatialPhi` at the origin. -/
@[simp, grind =] theorem spatialPhi_zero_right (n : ℕ) (η : ℝ) :
    spatialPhi n η 0 = sphereArea n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [spatialPhi, integral_of_isEmpty]
  rw [spatialPhi_eq_sphereArea_mul_sphericalHelmholtzScaled,
    TauCeti.sphericalHelmholtzScaled_zero_arg hn, mul_one]

/-- Strict positivity `0 < φ^η(x)` in positive dimension `1 ≤ n`. -/
theorem spatialPhi_pos {n : ℕ} (hn : 1 ≤ n) (η : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < spatialPhi n η x := by
  rw [spatialPhi_eq_sphereArea_mul_sphericalHelmholtzScaled]
  exact mul_pos (sphereArea_pos hn) (TauCeti.sphericalHelmholtzScaled_pos hn η x)

/-- Nonnegativity `0 ≤ φ^η(x)` in every dimension `n : ℕ`. -/
theorem spatialPhi_nonneg (n : ℕ) (η : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ spatialPhi n η x := by
  rw [spatialPhi_eq_sphereArea_mul_sphericalHelmholtzScaled]
  exact mul_nonneg (sphereArea_nonneg n) (TauCeti.sphericalHelmholtzScaled_nonneg n η x)

/-- Global lower bound `|𝕊^{n-1}| ≤ φ^η(x)` for `1 ≤ n`. -/
theorem sphereArea_le_spatialPhi {n : ℕ} (hn : 1 ≤ n) (η : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sphereArea n ≤ spatialPhi n η x := by
  rw [spatialPhi_eq_sphereArea_mul_sphericalHelmholtzScaled]
  exact le_mul_of_one_le_right (sphereArea_pos hn).le
    (TauCeti.one_le_sphericalHelmholtzScaled hn η x)

/-- Global exponential upper bound `φ^η(x) ≤ |𝕊^{n-1}| e^{|η| ‖x‖}`. -/
theorem spatialPhi_le_sphereArea_mul_exp_abs (n : ℕ) (η : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialPhi n η x ≤ sphereArea n * Real.exp (|η| * ‖x‖) := by
  rw [spatialPhi_eq_sphereArea_mul_sphericalHelmholtzScaled]
  exact mul_le_mul_of_nonneg_left (TauCeti.sphericalHelmholtzScaled_le_exp_abs n η x)
    (sphereArea_nonneg n)

/-- Smoothness `ContDiff ℝ k (spatialPhi n η)` of every order `k : WithTop ℕ∞`, including `⊤`. -/
theorem contDiff_spatialPhi (n : ℕ) (η : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (spatialPhi n η) := by
  rw [funext (spatialPhi_eq_sphereArea_mul_sphericalHelmholtzScaled n η)]
  exact contDiff_const.mul (TauCeti.contDiff_sphericalHelmholtzScaled n η)

/-- Continuity of `spatialPhi n η`. -/
theorem continuous_spatialPhi (n : ℕ) (η : ℝ) : Continuous (spatialPhi n η) :=
  (contDiff_spatialPhi n η (k := 0)).continuous

/-- Modified Helmholtz eigenfunction identity `Δ φ^η(x) = η^2 φ^η(x)` on `ℝ^n`. -/
theorem laplacian_spatialPhi (n : ℕ) (η : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (spatialPhi n η) x = η ^ 2 * spatialPhi n η x := by
  have hsmul : spatialPhi n η = sphereArea n • TauCeti.sphericalHelmholtzScaled n η :=
    funext (spatialPhi_eq_sphereArea_mul_sphericalHelmholtzScaled n η)
  rw [hsmul, laplacian_smul (sphereArea n)
    (TauCeti.contDiff_sphericalHelmholtzScaled n η (n := 2)).contDiffAt,
    TauCeti.laplacian_sphericalHelmholtzScaled]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-! ### Temporal factor `ρ_d^η` and separable test function `ψ_d^η` -/

/-- The temporal test factor `ρ_d^η(t) := (1 + t)^{d / 2} e^{-η t}`. -/
def temporalRho (d η t : ℝ) : ℝ := (1 + t) ^ (d / 2) * Real.exp (-η * t)

/-- Definitional unfolding of `temporalRho`. -/
theorem temporalRho_def (d η t : ℝ) :
    temporalRho d η t = (1 + t) ^ (d / 2) * Real.exp (-η * t) := by rfl

/-- The separable spacetime test function `ψ_d^η(x, t) := ρ_d^η(t) φ^η(x)`. -/
def testPsi (n : ℕ) (d η : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  temporalRho d η t * spatialPhi n η x

/-- Definitional unfolding of `testPsi`. -/
theorem testPsi_def (n : ℕ) (d η : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    testPsi n d η x t = temporalRho d η t * spatialPhi n η x := by rfl

/-- Initial value `ρ_d^η(0) = 1`. -/
@[simp, grind =] theorem temporalRho_zero (d η : ℝ) : temporalRho d η 0 = 1 := by simp [temporalRho]

/-- Initial value `ψ_d^η(x, 0) = φ^η(x)`. -/
@[simp, grind =] theorem testPsi_zero (n : ℕ) (d η : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    testPsi n d η x 0 = spatialPhi n η x := by simp [testPsi]

/-- Strict positivity of `temporalRho d η t` for `-1 < t`. -/
theorem temporalRho_pos {t : ℝ} (ht : -1 < t) (d η : ℝ) : 0 < temporalRho d η t :=
  mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)

/-- Nonnegativity of `temporalRho d η t` for `-1 ≤ t`. -/
theorem temporalRho_nonneg {t : ℝ} (ht : -1 ≤ t) (d η : ℝ) : 0 ≤ temporalRho d η t :=
  mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le

/-- Strict positivity of `testPsi n d η x t` for `1 ≤ n` and `-1 < t`. -/
theorem testPsi_pos {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : -1 < t) (d η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 < testPsi n d η x t :=
  mul_pos (temporalRho_pos ht d η) (spatialPhi_pos hn η x)

/-- Pointwise smoothness of `temporalRho d η` at any `t > -1`. -/
theorem contDiffAt_temporalRho {t : ℝ} (ht : -1 < t) (d η : ℝ) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (temporalRho d η) t :=
  ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (by dsimp only [id]; linarith)).mul
    (Real.contDiff_exp.contDiffAt.comp t (contDiffAt_const.mul contDiffAt_id))

/-- Smoothness of `temporalRho d η` on `(-1, ∞)`. -/
theorem contDiffOn_temporalRho (d η : ℝ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (temporalRho d η) (Ioi (-1)) :=
  fun _ ht ↦ (contDiffAt_temporalRho ht d η).contDiffWithinAt

/-- Joint spacetime smoothness of `(x, t) ↦ ψ_d^η(x, t)` on `{q : ℝ^n × ℝ | -1 < q.2}`. -/
theorem contDiffOn_testPsi_uncurry (n : ℕ) (d η : ℝ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ testPsi n d η q.1 q.2)
      {q | -1 < q.2} := fun q hq ↦
  (((contDiffAt_temporalRho hq d η).comp q contDiff_snd.contDiffAt).mul
    ((contDiff_spatialPhi n η).contDiffAt.comp q contDiff_fst.contDiffAt)).contDiffWithinAt

/-- Spatial smoothness of `x ↦ ψ_d^η(x, t)` for any fixed `t : ℝ`. -/
theorem contDiff_testPsi_left (n : ℕ) (d η t : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x ↦ testPsi n d η x t) := contDiff_const.mul (contDiff_spatialPhi n η)

/-- Spatial Laplacian identity `Δ_x ψ_d^η(x, t) = η^2 ψ_d^η(x, t)`. -/
theorem laplacian_testPsi (n : ℕ) (d η : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Δ (fun y ↦ testPsi n d η y t) x = η ^ 2 * testPsi n d η x t := by
  change Δ (temporalRho d η t • spatialPhi n η) x = _
  rw [laplacian_smul (temporalRho d η t) (contDiff_spatialPhi n η (k := 2)).contDiffAt,
    laplacian_spatialPhi, testPsi_def]; ring

private lemma hasDerivAt_one_add_rpow (a : ℝ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s : ℝ ↦ (1 + s) ^ a) ((a / (1 + t)) * (1 + t) ^ a) t := by
  have h1t : (0 : ℝ) < 1 + t := by linarith
  refine (((hasDerivAt_id' t).const_add (1 : ℝ)).rpow_const (p := a)
    (Or.inl h1t.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one h1t.ne']; ring

private lemma hasDerivAt_inv_one_add {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-((1 + t) ^ 2)⁻¹) t :=
  (((hasDerivAt_id' t).const_add (1 : ℝ)).fun_inv (by linarith)).congr_deriv (by ring)

/-- Exact first derivative of `temporalRho d η` for `-1 < t`. -/
theorem hasDerivAt_temporalRho {t : ℝ} (ht : -1 < t) (d η : ℝ) :
    HasDerivAt (temporalRho d η) ((d / (2 * (1 + t)) - η) * temporalRho d η t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-η * s)) (-η * Real.exp (-η * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-η)).exp
  refine ((hasDerivAt_one_add_rpow (d / 2) ht).mul hexp).congr_deriv ?_
  simp only [temporalRho, div_eq_mul_inv, mul_inv_rev]; ring

/-- `deriv` form of the first derivative of `temporalRho d η` for `-1 < t`. -/
theorem deriv_temporalRho {t : ℝ} (ht : -1 < t) (d η : ℝ) :
    deriv (temporalRho d η) t = (d / (2 * (1 + t)) - η) * temporalRho d η t :=
  (hasDerivAt_temporalRho ht d η).deriv

/-- Initial time derivative `deriv (temporalRho d η) 0 = d / 2 - η`. -/
@[simp, grind =] theorem deriv_temporalRho_zero (d η : ℝ) :
    deriv (temporalRho d η) 0 = d / 2 - η := by
  rw [deriv_temporalRho (by norm_num : (-1 : ℝ) < 0), temporalRho_zero]; ring

/-- Exact first time derivative of `testPsi n d η x` for `-1 < t`. -/
theorem hasDerivAt_testPsi (n : ℕ) (d η : ℝ) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : -1 < t) : HasDerivAt (fun s ↦ testPsi n d η x s)
      ((d / (2 * (1 + t)) - η) * testPsi n d η x t) t :=
  ((hasDerivAt_temporalRho ht d η).mul_const (spatialPhi n η x)).congr_deriv
    (by rw [testPsi_def]; ring)

/-- `deriv` form of the first time derivative of `testPsi n d η x` for `-1 < t`. -/
theorem deriv_testPsi (n : ℕ) (d η : ℝ) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : -1 < t) :
    deriv (fun s ↦ testPsi n d η x s) t = (d / (2 * (1 + t)) - η) * testPsi n d η x t :=
  (hasDerivAt_testPsi n d η x ht).deriv

/-- Initial time derivative `∂_t ψ_d^η(x, 0) = (d / 2 - η) φ^η(x)`. -/
@[simp, grind =] theorem deriv_testPsi_zero (n : ℕ) (d η : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ testPsi n d η x s) 0 = (d / 2 - η) * spatialPhi n η x := by
  rw [deriv_testPsi n d η x (by norm_num : (-1 : ℝ) < 0), testPsi_zero]; ring

/-- Exact derivative of `s ↦ (μ / (1 + s)) * temporalRho d η s` for `-1 < t`. -/
theorem hasDerivAt_mul_temporalRho_div (μ d η : ℝ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s ↦ (μ / (1 + s)) * temporalRho d η s)
      (((μ * (d - 2)) / (2 * (1 + t) ^ 2) - μ * η / (1 + t)) * temporalRho d η t) t := by
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith
  have hfac : HasDerivAt (fun s : ℝ ↦ μ / (1 + s)) (-μ / (1 + t) ^ 2) t := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv_one_add ht).const_mul μ
  exact (hfac.mul (hasDerivAt_temporalRho ht d η)).congr_deriv (by field_simp [h1t]; ring)

/-- `deriv` form of `s ↦ (μ / (1 + s)) * temporalRho d η s` for `-1 < t`. -/
theorem deriv_mul_temporalRho_div (μ d η : ℝ) {t : ℝ} (ht : -1 < t) :
    deriv (fun s ↦ (μ / (1 + s)) * temporalRho d η s) t =
      ((μ * (d - 2)) / (2 * (1 + t) ^ 2) - μ * η / (1 + t)) * temporalRho d η t :=
  (hasDerivAt_mul_temporalRho_div μ d η ht).deriv

/-- Exact derivative of `s ↦ (μ / (1 + s)) * testPsi n d η x s` for `-1 < t`. -/
theorem hasDerivAt_mul_testPsi_div (n : ℕ) (μ d η : ℝ) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : -1 < t) : HasDerivAt (fun s ↦ (μ / (1 + s)) * testPsi n d η x s)
      (((μ * (d - 2)) / (2 * (1 + t) ^ 2) - μ * η / (1 + t)) * testPsi n d η x t) t := by
  have heq : (fun s ↦ (μ / (1 + s)) * testPsi n d η x s) =
      fun s ↦ ((μ / (1 + s)) * temporalRho d η s) * spatialPhi n η x := by
    ext s; rw [testPsi_def]; ring
  rw [heq]
  exact ((hasDerivAt_mul_temporalRho_div μ d η ht).mul_const (spatialPhi n η x)).congr_deriv
    (by rw [testPsi_def]; ring)

/-- `deriv` form of `s ↦ (μ / (1 + s)) * testPsi n d η x s` for `-1 < t`. -/
theorem deriv_mul_testPsi_div (n : ℕ) (μ d η : ℝ) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : -1 < t) : deriv (fun s ↦ (μ / (1 + s)) * testPsi n d η x s) t =
      ((μ * (d - 2)) / (2 * (1 + t) ^ 2) - μ * η / (1 + t)) * testPsi n d η x t :=
  (hasDerivAt_mul_testPsi_div n μ d η x ht).deriv

/-- Exact second derivative of `temporalRho d η` for `-1 < t`. -/
theorem hasDerivAt_deriv_temporalRho (d η : ℝ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (deriv (temporalRho d η))
      (((d * (d - 2)) / (4 * (1 + t) ^ 2) - d * η / (1 + t) + η ^ 2) * temporalRho d η t) t := by
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith
  have hev : deriv (temporalRho d η) =ᶠ[𝓝 t]
      fun s ↦ (d / 2 * (1 + s)⁻¹ - η) * temporalRho d η s :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
      dsimp only; rw [deriv_temporalRho hs d η]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  rw [hev.hasDerivAt_iff]
  exact (((hasDerivAt_inv_one_add ht).const_mul (d / 2)).sub_const η |>.mul
    (hasDerivAt_temporalRho ht d η)).congr_deriv (by field_simp [h1t]; ring)

/-- `deriv` form of the second derivative of `temporalRho d η` for `-1 < t`. -/
theorem deriv_deriv_temporalRho (d η : ℝ) {t : ℝ} (ht : -1 < t) :
    deriv (deriv (temporalRho d η)) t =
      ((d * (d - 2)) / (4 * (1 + t) ^ 2) - d * η / (1 + t) + η ^ 2) * temporalRho d η t :=
  (hasDerivAt_deriv_temporalRho d η ht).deriv

/-- Exact second time derivative of `testPsi n d η x` for `-1 < t`. -/
theorem deriv_deriv_testPsi (n : ℕ) (d η : ℝ) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : -1 < t) : deriv (fun s ↦ deriv (fun τ ↦ testPsi n d η x τ) s) t =
      ((d * (d - 2)) / (4 * (1 + t) ^ 2) - d * η / (1 + t) + η ^ 2) * testPsi n d η x t := by
  have hev : (fun s ↦ deriv (fun τ ↦ testPsi n d η x τ) s) =ᶠ[𝓝 t]
      fun s ↦ deriv (temporalRho d η) s * spatialPhi n η x :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
      dsimp only; rw [deriv_testPsi n d η x hs, deriv_temporalRho hs d η, testPsi_def]; ring
  rw [hev.deriv_eq,
    ((hasDerivAt_deriv_temporalRho d η ht).mul_const (spatialPhi n η x)).deriv, testPsi_def]; ring

/-! ### Formal adjoint wave operator, residual kernel `𝓚_d^η`, and threshold `η̃` -/

/-- The formal adjoint linear wave operator `𝓛*_{μ,ν} Φ(x, t)`. -/
def adjointWaveOp {n : ℕ} (μ ν : ℝ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ deriv (fun τ ↦ Φ x τ) s) t - Δ (fun y ↦ Φ y t) x -
    deriv (fun s ↦ (μ / (1 + s)) * Φ x s) t + (ν ^ 2 / (1 + t) ^ 2) * Φ x t

/-- Definitional unfolding of `adjointWaveOp`. -/
theorem adjointWaveOp_def {n : ℕ} (μ ν : ℝ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : adjointWaveOp μ ν Φ x t =
      deriv (fun s ↦ deriv (fun τ ↦ Φ x τ) s) t - Δ (fun y ↦ Φ y t) x -
        deriv (fun s ↦ (μ / (1 + s)) * Φ x s) t + (ν ^ 2 / (1 + t) ^ 2) * Φ x t := by rfl

/-- Residual kernel `𝓚_d^η(t)` of the separable test function under `𝓛*_{μ,ν}`. -/
def kernelK (μ ν d η t : ℝ) : ℝ :=
  (4 * ν ^ 2 + (d - 2 * μ) * (d - 2)) / (4 * (1 + t) ^ 2) - η * (d - μ) / (1 + t)

/-- Definitional unfolding of `kernelK`. -/
theorem kernelK_def (μ ν d η t : ℝ) : kernelK μ ν d η t =
    (4 * ν ^ 2 + (d - 2 * μ) * (d - 2)) / (4 * (1 + t) ^ 2) - η * (d - μ) / (1 + t) := by rfl

/-- Smoothness of `kernelK μ ν d η` on `(-1, ∞)`. -/
theorem contDiffOn_kernelK (μ ν d η : ℝ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (kernelK μ ν d η) (Ioi (-1)) := by
  intro t ht; rw [mem_Ioi] at ht
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith
  have h1 : ContDiffAt ℝ k (fun s : ℝ ↦ 1 + s) t := contDiffAt_const.add contDiffAt_id
  exact ((contDiffAt_const.div (contDiffAt_const.mul (h1.pow 2)) (by positivity)).sub
    (contDiffAt_const.div h1 h1t)).contDiffWithinAt

/-- Continuity of `kernelK μ ν d η` on `[0, ∞)`. -/
theorem continuousOn_kernelK_nonneg (μ ν d η : ℝ) : ContinuousOn (kernelK μ ν d η) (Ici 0) :=
  ((contDiffOn_kernelK μ ν d η (k := 0)).continuousOn).mono fun _ ht ↦ by
    simp only [mem_Ici, mem_Ioi] at ht ⊢; linarith

/-- Threshold parameter `η̃(d, μ, ν) := max 2 ((4 ν^2 + (d - 2 μ)(d - 2)) / (4 (d - μ)))`. -/
def etaTilde (d μ ν : ℝ) : ℝ := max 2 ((4 * ν ^ 2 + (d - 2 * μ) * (d - 2)) / (4 * (d - μ)))

/-- Definitional unfolding of `etaTilde`. -/
theorem etaTilde_def (d μ ν : ℝ) :
    etaTilde d μ ν = max 2 ((4 * ν ^ 2 + (d - 2 * μ) * (d - 2)) / (4 * (d - μ))) := by rfl

/-- Lower bound `2 ≤ etaTilde d μ ν`. -/
theorem two_le_etaTilde (d μ ν : ℝ) : 2 ≤ etaTilde d μ ν := le_max_left 2 _

/-- Temporal ODE identity for `temporalRho` on `(-1, ∞)`. -/
theorem temporalRho_ode_identity (μ ν d η : ℝ) {t : ℝ} (ht : -1 < t) :
    deriv (deriv (temporalRho d η)) t - deriv (fun s ↦ (μ / (1 + s)) * temporalRho d η s) t +
        (ν ^ 2 / (1 + t) ^ 2 - η ^ 2) * temporalRho d η t =
      kernelK μ ν d η t * temporalRho d η t := by
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith
  rw [deriv_deriv_temporalRho d η ht, deriv_mul_temporalRho_div μ d η ht, kernelK_def]
  field_simp [h1t]; ring

/-- Expanded spacetime adjoint PDE identity for `testPsi` on `(-1, ∞)`. -/
theorem testPsi_adjoint_identity (n : ℕ) (μ ν d η : ℝ) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : -1 < t) : deriv (fun s ↦ deriv (fun τ ↦ testPsi n d η x τ) s) t -
        Δ (fun y ↦ testPsi n d η y t) x -
        deriv (fun s ↦ (μ / (1 + s)) * testPsi n d η x s) t +
        (ν ^ 2 / (1 + t) ^ 2) * testPsi n d η x t =
      kernelK μ ν d η t * testPsi n d η x t := by
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith
  rw [deriv_deriv_testPsi n d η x ht, laplacian_testPsi, deriv_mul_testPsi_div n μ d η x ht,
    kernelK_def]
  field_simp [h1t]; ring

/-- Operator form `𝓛*_{μ,ν} ψ_d^η(x, t) = 𝓚_d^η(t) ψ_d^η(x, t)` for `-1 < t`. -/
theorem adjointWaveOp_testPsi (n : ℕ) (μ ν d η : ℝ) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : -1 < t) : adjointWaveOp μ ν (testPsi n d η) x t = kernelK μ ν d η t * testPsi n d η x t :=
  testPsi_adjoint_identity n μ ν d η x ht

/-- Nonpositivity `kernelK μ ν d η t ≤ 0` for `μ < d`, `etaTilde d μ ν ≤ η`, and `0 ≤ t`. -/
theorem kernelK_nonpos {μ ν d η t : ℝ} (hμd : μ < d) (hη : etaTilde d μ ν ≤ η) (ht : 0 ≤ t) :
    kernelK μ ν d η t ≤ 0 := by
  have h4dm : 0 < 4 * (d - μ) := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_two ((two_le_etaTilde d μ ν).trans hη)
  have hA : 4 * ν ^ 2 + (d - 2 * μ) * (d - 2) ≤ 4 * η * (d - μ) := by
    linarith [(div_le_iff₀ h4dm).mp ((le_max_right 2 _).trans hη)]
  have hmul : 4 * η * (d - μ) ≤ (1 + t) * (4 * η * (d - μ)) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  rw [kernelK_def, sub_nonpos, div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith

/-! ### Thresholds `η_0, η_1` and ODE coefficients `γ, γ_1, λ` -/

/-- First functional positivity threshold `η_0(d, μ, ν)`. -/
def etaZero (d μ ν : ℝ) : ℝ := max (d + 2) ((4 * ν ^ 2 + (d - 2 * μ) * (d - 2)) / (4 * (d - μ)))

/-- Definitional unfolding of `etaZero`. -/
theorem etaZero_def (d μ ν : ℝ) :
    etaZero d μ ν = max (d + 2) ((4 * ν ^ 2 + (d - 2 * μ) * (d - 2)) / (4 * (d - μ))) := by rfl

/-- Unconditional lower bound `d + 2 ≤ etaZero d μ ν`. -/
theorem add_two_le_etaZero (d μ ν : ℝ) : d + 2 ≤ etaZero d μ ν := le_max_left _ _

/-- Lower bound `2 ≤ etaZero d μ ν` when `0 < μ` and `μ < d`. -/
theorem two_le_etaZero {d μ : ℝ} (hμ : 0 < μ) (hμd : μ < d) (ν : ℝ) : 2 ≤ etaZero d μ ν := by
  linarith [add_two_le_etaZero d μ ν]

/-- Monotonicity `etaTilde d μ ν ≤ etaZero d μ ν` when `0 < μ` and `μ < d`. -/
theorem etaTilde_le_etaZero {d μ : ℝ} (hμ : 0 < μ) (hμd : μ < d) (ν : ℝ) :
    etaTilde d μ ν ≤ etaZero d μ ν := max_le_max_right _ (by linarith)

/-- Literal formula for `η_1` before replacing `ν` by `|ν|`. -/
def etaOnePaper (d μ ν : ℝ) : ℝ :=
  max (2 * d + 2 * μ + 2 * ν + 2) ((4 * ν ^ 2 + (d - 2 * μ) * (d - 2)) / (4 * (d - μ)))

/-- Definitional unfolding of `etaOnePaper`. -/
theorem etaOnePaper_def (d μ ν : ℝ) : etaOnePaper d μ ν =
    max (2 * d + 2 * μ + 2 * ν + 2) ((4 * ν ^ 2 + (d - 2 * μ) * (d - 2)) / (4 * (d - μ))) := by rfl

/-- Second functional coercivity threshold `η_1(d, μ, ν)` valid for all `ν : ℝ`. -/
def etaOne (d μ ν : ℝ) : ℝ :=
  max (2 * d + 2 * μ + 2 * |ν| + 2) ((4 * ν ^ 2 + (d - 2 * μ) * (d - 2)) / (4 * (d - μ)))

/-- Definitional unfolding of `etaOne`. -/
theorem etaOne_def (d μ ν : ℝ) : etaOne d μ ν =
    max (2 * d + 2 * μ + 2 * |ν| + 2) ((4 * ν ^ 2 + (d - 2 * μ) * (d - 2)) / (4 * (d - μ))) := by
  rfl

/-- Agreement `etaOne d μ ν = etaOnePaper d μ ν` whenever `0 ≤ ν`. -/
theorem etaOne_eq_etaOnePaper_of_nonneg (d μ : ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    etaOne d μ ν = etaOnePaper d μ ν := by rw [etaOne_def, etaOnePaper_def, abs_of_nonneg hν]

/-- Lower bound `2 ≤ etaOne d μ ν` when `0 < μ` and `μ < d`. -/
theorem two_le_etaOne {d μ : ℝ} (hμ : 0 < μ) (hμd : μ < d) (ν : ℝ) : 2 ≤ etaOne d μ ν :=
  (by linarith [abs_nonneg ν] : 2 ≤ 2 * d + 2 * μ + 2 * |ν| + 2).trans (le_max_left _ _)

/-- Monotonicity `etaZero d μ ν ≤ etaOne d μ ν` when `0 < μ` and `μ < d`. -/
theorem etaZero_le_etaOne {d μ : ℝ} (hμ : 0 < μ) (hμd : μ < d) (ν : ℝ) :
    etaZero d μ ν ≤ etaOne d μ ν := max_le_max_right _ (by linarith [abs_nonneg ν])

/-- Monotonicity `etaTilde d μ ν ≤ etaOne d μ ν` when `0 < μ` and `μ < d`. -/
theorem etaTilde_le_etaOne {d μ : ℝ} (hμ : 0 < μ) (hμd : μ < d) (ν : ℝ) :
    etaTilde d μ ν ≤ etaOne d μ ν :=
  (etaTilde_le_etaZero hμ hμd ν).trans (etaZero_le_etaOne hμ hμd ν)

/-- Lower bound `2 * (d + |ν| + 1) ≤ etaOne d μ ν` for `0 ≤ μ`. -/
theorem two_mul_add_abs_add_one_le_etaOne (d : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (ν : ℝ) :
    2 * (d + |ν| + 1) ≤ etaOne d μ ν :=
  (by linarith : 2 * (d + |ν| + 1) ≤ 2 * d + 2 * μ + 2 * |ν| + 2).trans (le_max_left _ _)

/-- Lower bound `d + μ ≤ etaOne d μ ν` when `0 < μ` and `μ < d`. -/
theorem add_le_etaOne {d μ : ℝ} (hμ : 0 < μ) (hμd : μ < d) (ν : ℝ) : d + μ ≤ etaOne d μ ν :=
  (by linarith [abs_nonneg ν] : d + μ ≤ 2 * d + 2 * μ + 2 * |ν| + 2).trans (le_max_left _ _)

/-- Lower bound `d ≤ etaOne d μ ν` when `0 < μ` and `μ < d`. -/
theorem le_etaOne_of_lt {d μ : ℝ} (hμ : 0 < μ) (hμd : μ < d) (ν : ℝ) : d ≤ etaOne d μ ν := by
  linarith [add_le_etaOne hμ hμd ν]

/-- First-order ODE coefficient `γ(t) := 2 η + (μ - d) / (1 + t)`. -/
def coeffGamma (μ d η t : ℝ) : ℝ := 2 * η + (μ - d) / (1 + t)

/-- Definitional unfolding of `coeffGamma`. -/
theorem coeffGamma_def (μ d η t : ℝ) : coeffGamma μ d η t = 2 * η + (μ - d) / (1 + t) := by rfl

/-- Lower bound `η ≤ coeffGamma μ d η t` for `0 ≤ μ`, `μ ≤ d`, `d ≤ η`, and `0 ≤ t`. -/
theorem eta_le_coeffGamma {μ d η t : ℝ} (hμ : 0 ≤ μ) (hμd : μ ≤ d) (hdη : d ≤ η) (ht : 0 ≤ t) :
    η ≤ coeffGamma μ d η t := by
  have hdiv : μ - d ≤ (μ - d) / (1 + t) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  rw [coeffGamma_def]; linarith

/-- Upper bound `coeffGamma μ d η t ≤ 2 * η` for `μ ≤ d` and `-1 < t`. -/
theorem coeffGamma_le_two_mul_eta {μ d : ℝ} (hμd : μ ≤ d) (η : ℝ) {t : ℝ} (ht : -1 < t) :
    coeffGamma μ d η t ≤ 2 * η := by
  rw [coeffGamma_def]
  linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : μ - d ≤ 0) (by linarith : 0 ≤ 1 + t)]

/-- Coercive margin `η / 16 ≤ η / 4 - 3 * coeffGamma μ d η t / 32` for `μ ≤ d` and `-1 < t`. -/
theorem eta_div_sixteen_le_sub_coeffGamma {μ d : ℝ} (hμd : μ ≤ d) (η : ℝ) {t : ℝ} (ht : -1 < t) :
    η / 16 ≤ η / 4 - 3 * coeffGamma μ d η t / 32 := by
  linarith [coeffGamma_le_two_mul_eta hμd η ht]

/-- Coercive margin `3 * η / 4 ≤ η - 3 * coeffGamma μ d η t / 24` for `μ ≤ d` and `-1 < t`. -/
theorem three_mul_eta_div_four_le_sub_coeffGamma {μ d : ℝ} (hμd : μ ≤ d) (η : ℝ) {t : ℝ}
    (ht : -1 < t) : 3 * η / 4 ≤ η - 3 * coeffGamma μ d η t / 24 := by
  linarith [coeffGamma_le_two_mul_eta hμd η ht]

/-- Auxiliary coefficient `γ_1(t) := η + (2 μ - d) / (2 (1 + t))`. -/
def coeffGamma1 (μ d η t : ℝ) : ℝ := η + (2 * μ - d) / (2 * (1 + t))

/-- Definitional unfolding of `coeffGamma1`. -/
theorem coeffGamma1_def (μ d η t : ℝ) :
    coeffGamma1 μ d η t = η + (2 * μ - d) / (2 * (1 + t)) := by rfl

/-- Initial value `coeffGamma1 μ d η 0 = η + (2 μ - d) / 2`. -/
@[simp, grind =] theorem coeffGamma1_zero (μ d η : ℝ) :
    coeffGamma1 μ d η 0 = η + (2 * μ - d) / 2 := by simp [coeffGamma1]

/-- Exact derivative of `coeffGamma1 μ d η` for `-1 < t`. -/
theorem hasDerivAt_coeffGamma1 (μ d η : ℝ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (coeffGamma1 μ d η) (-(2 * μ - d) / (2 * (1 + t) ^ 2)) t := by
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith
  have heq : coeffGamma1 μ d η = fun s ↦ η + ((2 * μ - d) / 2) * (1 + s)⁻¹ := by
    ext s; simp only [coeffGamma1_def, div_eq_mul_inv, mul_inv_rev]; ring
  rw [heq]
  exact (((hasDerivAt_inv_one_add ht).const_mul ((2 * μ - d) / 2)).const_add η).congr_deriv
    (by field_simp [h1t])

/-- `deriv` form of `coeffGamma1 μ d η` for `-1 < t`. -/
theorem deriv_coeffGamma1 (μ d η : ℝ) {t : ℝ} (ht : -1 < t) :
    deriv (coeffGamma1 μ d η) t = -(2 * μ - d) / (2 * (1 + t) ^ 2) :=
  (hasDerivAt_coeffGamma1 μ d η ht).deriv

/-- Shift identity `coeffGamma1 μ d η t + (η / 2 - (μ + d) / (4 (1 + t))) = 3 * coeffGamma / 4`. -/
theorem coeffGamma1_add_eq_three_div_four_coeffGamma (μ d η t : ℝ) :
    coeffGamma1 μ d η t + (η / 2 - (μ + d) / (4 * (1 + t))) = 3 * coeffGamma μ d η t / 4 := by
  simp only [coeffGamma1_def, coeffGamma_def, div_eq_mul_inv, mul_inv_rev]; ring

/-- Lower bound `η / 4 ≤ η / 2 - (μ + d) / (4 * (1 + t))` when `0 < μ < d`, `d + μ ≤ η`, `0 ≤ t`. -/
theorem div_four_le_sigma_factor {μ d η t : ℝ} (hμ : 0 < μ) (hμd : μ < d) (hη : d + μ ≤ η)
    (ht : 0 ≤ t) : η / 4 ≤ η / 2 - (μ + d) / (4 * (1 + t)) := by
  have hdiv : (μ + d) / (4 * (1 + t)) ≤ (μ + d) / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  linarith

/-- The exact algebraic coefficient `λ(η, t)` in the shifted differential identity for `𝓖_d^η`. -/
def coeffLambda (μ ν d η t : ℝ) : ℝ :=
  η ^ 2 / 2 + (2 * d - μ) / (4 * (1 + t)) * η - ν ^ 2 / (1 + t) ^ 2 -
    (d - 2 * μ) * (d + μ) / (8 * (1 + t) ^ 2)

/-- Definitional unfolding of `coeffLambda`. -/
theorem coeffLambda_def (μ ν d η t : ℝ) : coeffLambda μ ν d η t =
    η ^ 2 / 2 + (2 * d - μ) / (4 * (1 + t)) * η - ν ^ 2 / (1 + t) ^ 2 -
      (d - 2 * μ) * (d + μ) / (8 * (1 + t) ^ 2) := by rfl

/-- The literal unsimplified expression written in the source paper's display for `λ(η, t)`. -/
def coeffLambdaPaper (μ ν d η t : ℝ) : ℝ :=
  η ^ 2 / 2 + (2 * d - μ) / (4 * (1 + t)) * η - ν ^ 2 / (1 + t) ^ 2 +
    (d - 2 * μ) * (3 * d - μ - 8) / (8 * (1 + t) ^ 2)

/-- Definitional unfolding of `coeffLambdaPaper`. -/
theorem coeffLambdaPaper_def (μ ν d η t : ℝ) : coeffLambdaPaper μ ν d η t =
    η ^ 2 / 2 + (2 * d - μ) / (4 * (1 + t)) * η - ν ^ 2 / (1 + t) ^ 2 +
      (d - 2 * μ) * (3 * d - μ - 8) / (8 * (1 + t) ^ 2) := by rfl

/-- Exact algebraic identity expressing `coeffLambda` from `coeffGamma1` and `kernelK`. -/
theorem coeffLambda_algebraic_identity (μ ν d η t : ℝ) :
    (η - d / (2 * (1 + t))) * coeffGamma1 μ d η t + (2 * μ - d) / (2 * (1 + t) ^ 2) -
        kernelK μ ν d η t - (η / 2 - (μ + d) / (4 * (1 + t))) * coeffGamma1 μ d η t =
      coeffLambda μ ν d η t := by
  simp only [coeffGamma1_def, kernelK_def, coeffLambda_def, div_eq_mul_inv, sq, mul_inv_rev]; ring

/-- Shifted ODE reorganization from `G' + γ_1 G = ...` to `G' + (3 γ / 4) G = Nonlin + λ F + Σ`. -/
theorem shifted_ode_reorganization (μ ν d η t G' G F Nonlin : ℝ)
    (h : G' + coeffGamma1 μ d η t * G = Nonlin + ((η - d / (2 * (1 + t))) * coeffGamma1 μ d η t +
      (2 * μ - d) / (2 * (1 + t) ^ 2) - kernelK μ ν d η t) * F) :
    G' + (3 * coeffGamma μ d η t / 4) * G = Nonlin + coeffLambda μ ν d η t * F +
      (η / 2 - (μ + d) / (4 * (1 + t))) * (G + coeffGamma1 μ d η t * F) := by
  have hγ := congrArg (· * G) (coeffGamma1_add_eq_three_div_four_coeffGamma μ d η t)
  have hlam := congrArg (· * F) (coeffLambda_algebraic_identity μ ν d η t)
  linarith

/-- Nonnegativity `0 ≤ coeffLambda μ ν d η t` for `0 < μ < d`, `2 * (d + |ν| + 1) ≤ η`, `0 ≤ t`. -/
theorem coeffLambda_nonneg {μ ν d η t : ℝ} (hμ : 0 < μ) (hμd : μ < d)
    (hη : 2 * (d + |ν| + 1) ≤ η) (ht : 0 ≤ t) : 0 ≤ coeffLambda μ ν d η t := by
  have hs2 : 1 ≤ (1 + t) ^ 2 := by nlinarith
  have hlin : 0 ≤ (2 * d - μ) / (4 * (1 + t)) * η :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith [abs_nonneg ν])
  have hν_bd : ν ^ 2 / (1 + t) ^ 2 ≤ ν ^ 2 := div_le_self (sq_nonneg ν) hs2
  have hd_bd : (d - 2 * μ) * (d + μ) / (8 * (1 + t) ^ 2) ≤ d ^ 2 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (d - 2 * μ) * (d + μ) ≤ d ^ 2 by nlinarith,
      le_mul_of_one_le_right (sq_nonneg d) hs2]
  have hsq : 2 * (d + |ν| + 1) ^ 2 ≤ η ^ 2 / 2 := by
    have : 0 ≤ 2 * (d + |ν| + 1) := by linarith [abs_nonneg ν]
    nlinarith
  rw [coeffLambda_def]; nlinarith [sq_abs ν, abs_nonneg ν]

/-- Nonnegativity `0 ≤ coeffLambda μ ν d η t` whenever `etaOne d μ ν ≤ η` and `0 ≤ t`. -/
theorem coeffLambda_nonneg_of_etaOne {μ ν d η t : ℝ} (hμ : 0 < μ) (hμd : μ < d)
    (hη : etaOne d μ ν ≤ η) (ht : 0 ≤ t) : 0 ≤ coeffLambda μ ν d η t :=
  coeffLambda_nonneg hμ hμd ((two_mul_add_abs_add_one_le_etaOne d hμ.le ν).trans hη) ht

/-! ### Initial-data test constants `C_0^η(f, g)` and `C_1^η(f, g)` -/

/-- The initial-data test integral `C_0^η(f, g) := ∫_{ℝ^n} (f(x) + g(x)) φ^η(x) dx`. -/
def initConstC0 {n : ℕ} (η : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x, (f x + g x) * spatialPhi n η x

/-- Definitional unfolding of `initConstC0`. -/
theorem initConstC0_def {n : ℕ} (η : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    initConstC0 η f g = ∫ x, (f x + g x) * spatialPhi n η x := by rfl

/-- The initial-data test integral
`C_1^η(f, g) := (η + (2 μ - d) / 2) ∫_{ℝ^n} f(x) φ^η(x) dx + ∫_{ℝ^n} g(x) φ^η(x) dx`. -/
def initConstC1 {n : ℕ} (μ d η : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (η + (2 * μ - d) / 2) * (∫ x, f x * spatialPhi n η x) + ∫ x, g x * spatialPhi n η x

/-- Definitional unfolding of `initConstC1`. -/
theorem initConstC1_def {n : ℕ} (μ d η : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    initConstC1 μ d η f g = (η + (2 * μ - d) / 2) * (∫ x, f x * spatialPhi n η x) +
      ∫ x, g x * spatialPhi n η x := by rfl

/-- Any function integrable on `closedBall 0 R` that vanishes a.e. outside `closedBall 0 R` is
globally integrable when multiplied by `spatialPhi n η`. -/
theorem integrable_mul_spatialPhi_of_ae_zero_outside_closedBall {n : ℕ} (η R : ℝ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hint : IntegrableOn h (closedBall 0 R))
    (hsupp : ∀ᵐ x ∂volume, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R → h x = 0) :
    Integrable (fun x ↦ h x * spatialPhi n η x) := by
  have hon : IntegrableOn (fun x ↦ h x * spatialPhi n η x) (closedBall 0 R) := by
    simpa [mul_comm] using
      hint.continuousOn_mul (continuous_spatialPhi n η).continuousOn (isCompact_closedBall 0 R)
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)]
  refine hon.union (integrableOn_zero.congr_fun_ae ?_)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_closedBall.compl]
  filter_upwards [hsupp] with x hx hmem; simp [hx hmem]

/-- Nonnegativity of `∫ x, h x * spatialPhi n η x` for a.e.-nonnegative `h`. -/
theorem integral_mul_spatialPhi_nonneg {n : ℕ} (η : ℝ) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : 0 ≤ᵐ[volume] h) : 0 ≤ ∫ x, h x * spatialPhi n η x :=
  integral_nonneg_of_ae <| hh.mono fun x hx ↦ mul_nonneg hx (spatialPhi_nonneg n η x)

/-- Strict positivity of `∫ x, h x * spatialPhi n η x` in dimension `1 ≤ n` when `0 ≤ᵐ h`,
`h * φ^η` is integrable, and `h` does not vanish almost everywhere. -/
theorem integral_mul_spatialPhi_pos {n : ℕ} (hn : 1 ≤ n) (η : ℝ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hint : Integrable (fun x ↦ h x * spatialPhi n η x))
    (hh_nn : 0 ≤ᵐ[volume] h) (hh_ne : ¬ (h =ᵐ[volume] 0)) :
    0 < ∫ x, h x * spatialPhi n η x := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (hh_nn.mono fun x hx ↦ mul_nonneg hx (spatialPhi_nonneg n η x)) hint]
  have hsupp_eq : Function.support (fun x ↦ h x * spatialPhi n η x) = Function.support h := by
    ext x; simp [(spatialPhi_pos hn η x).ne']
  rw [hsupp_eq]; by_contra hle
  have hzero : volume (Function.support h) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  exact hh_ne ((measure_eq_zero_iff_ae_notMem.mp hzero).mono fun _ hx ↦
    Function.notMem_support.mp hx)

/-- Additivity `initConstC0 η f g = ∫ f φ^η + ∫ g φ^η`. -/
theorem initConstC0_eq_add {n : ℕ} (η : ℝ) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable (fun x ↦ f x * spatialPhi n η x))
    (hg : Integrable (fun x ↦ g x * spatialPhi n η x)) :
    initConstC0 η f g = (∫ x, f x * spatialPhi n η x) + ∫ x, g x * spatialPhi n η x := by
  rw [initConstC0_def, ← integral_add hf hg]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)

/-- Exact evaluation of the weak-formulation initial boundary integral in terms of `initConstC1`. -/
theorem integral_initial_testPsi_eq_initConstC1 {n : ℕ} (μ d η : ℝ)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable (fun x ↦ f x * spatialPhi n η x))
    (hg : Integrable (fun x ↦ g x * spatialPhi n η x)) :
    (∫ x, ((μ * f x + g x) * testPsi n d η x 0 -
      f x * deriv (fun s ↦ testPsi n d η x s) 0)) = initConstC1 μ d η f g := by
  have hint_eq : (fun x ↦ (μ * f x + g x) * testPsi n d η x 0 -
      f x * deriv (fun s ↦ testPsi n d η x s) 0) =
      fun x ↦ (η + (2 * μ - d) / 2) * (f x * spatialPhi n η x) + g x * spatialPhi n η x := by
    ext x; rw [testPsi_zero, deriv_testPsi_zero]; ring
  rw [hint_eq, integral_add (hf.const_mul _) hg, integral_const_mul, initConstC1_def]

/-- Lower bound `initConstC0 η f g ≤ initConstC1 μ d η f g` when `0 ≤ μ`, `0 ≤ d`, `d + 2 ≤ η`,
and `0 ≤ᵐ f`. -/
theorem initConstC0_le_initConstC1 {n : ℕ} {μ d η : ℝ} (hμ : 0 ≤ μ) (hd : 0 ≤ d)
    (hη : d + 2 ≤ η) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable (fun x ↦ f x * spatialPhi n η x))
    (hg : Integrable (fun x ↦ g x * spatialPhi n η x)) (hf_nn : 0 ≤ᵐ[volume] f) :
    initConstC0 η f g ≤ initConstC1 μ d η f g := by
  rw [initConstC0_eq_add η hf hg, initConstC1_def]
  nlinarith [integral_mul_spatialPhi_nonneg η hf_nn, show 1 ≤ η + (2 * μ - d) / 2 by linarith]

/-- Strict positivity `0 < initConstC0 η f g` when `1 ≤ n`, `0 ≤ᵐ f`, `0 ≤ᵐ g`, and `(f, g)` do
not both vanish almost everywhere. -/
theorem initConstC0_pos {n : ℕ} (hn : 1 ≤ n) (η : ℝ) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable (fun x ↦ f x * spatialPhi n η x))
    (hg : Integrable (fun x ↦ g x * spatialPhi n η x))
    (hf_nn : 0 ≤ᵐ[volume] f) (hg_nn : 0 ≤ᵐ[volume] g)
    (hne : ¬ (f =ᵐ[volume] 0 ∧ g =ᵐ[volume] 0)) : 0 < initConstC0 η f g := by
  have hfg : Integrable (fun x ↦ (f x + g x) * spatialPhi n η x) :=
    (hf.add hg).congr (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply]; ring)
  have hnn : 0 ≤ᵐ[volume] fun x ↦ f x + g x := by
    filter_upwards [hf_nn, hg_nn] with _ hfx hgx; simp only [Pi.zero_apply] at hfx hgx ⊢; linarith
  refine integral_mul_spatialPhi_pos hn η hfg hnn fun hzero ↦ hne ⟨?_, ?_⟩ <;>
    (filter_upwards [hf_nn, hg_nn, hzero] with _ hfx hgx hsum
     simp only [Pi.zero_apply] at hfx hgx hsum ⊢; linarith)

/-! ### Yordanov–Zhang closed-ball `L^r` estimates for `φ^η` and `r = 1` bounds for `ψ_d^η` -/

/-- Local integrability of `x ↦ (spatialPhi n η x) ^ r` on any closed ball for `1 ≤ n`. -/
theorem integrableOn_spatialPhi_rpow {n : ℕ} (hn : 1 ≤ n) (η r ρ : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (spatialPhi n η x) ^ r) (closedBall 0 ρ) :=
  (((continuous_spatialPhi n η).rpow_const fun x ↦
    Or.inl (spatialPhi_pos hn η x).ne').continuousOn).integrableOn_compact
      (isCompact_closedBall 0 ρ)

/-- Local integrability of `x ↦ testPsi n d η x t` on any closed ball. -/
theorem integrableOn_testPsi (n : ℕ) (d η t ρ : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ testPsi n d η x t) (closedBall 0 ρ) :=
  (contDiff_testPsi_left n d η t (k := 0)).continuous.continuousOn.integrableOn_compact
    (isCompact_closedBall 0 ρ)

/-- Closed-ball `L^r` estimate for `spatialPhi` valid for every `r > 0`, `1 ≤ n`, `0 ≤ R`, and
`0 < η`: there exists `C > 0` such that for all `t ≥ 0`,
`∫_{|x| ≤ t + R} (φ^η(x))^r dx ≤ C e^{r η t} (1 + t)^{(n - 1)(2 - r) / 2}`. -/
theorem exists_integral_closedBall_spatialPhi_rpow_le {n : ℕ} (hn : 1 ≤ n) {R η r : ℝ}
    (hR : 0 ≤ R) (hη : 0 < η) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) (t + R), (spatialPhi n η x) ^ r ≤
        C * Real.exp (r * η * t) * (1 + t) ^ (((n : ℝ) - 1) * (2 - r) / 2) := by
  obtain ⟨C₀, hC₀, hscale⟩ :=
    TauCeti.exists_integral_closedBall_sphericalHelmholtzScaled_rpow_le_scaleInvariant hn hr
  set M : ℝ := max 1 R
  set m : ℝ := min 1 η
  set α : ℝ := ((n : ℝ) - 1) / 2 * r
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left 1 R)
  have hm_pos : 0 < m := lt_min one_pos hη
  have hα_nn : 0 ≤ α :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) zero_le_two) hr.le
  have hS_pos : 0 < sphereArea n := sphereArea_pos hn
  set C : ℝ := (sphereArea n) ^ r * C₀ * η⁻¹ * M ^ (n - 1) * m ^ (-α) * Real.exp (r * η * R)
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  have htR : 0 ≤ t + R := add_nonneg ht hR
  have h1t : 0 < 1 + t := by linarith
  have hpull : (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) (t + R), (spatialPhi n η x) ^ r) =
      (sphereArea n) ^ r * ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) (t + R),
        (TauCeti.sphericalHelmholtzScaled n η x) ^ r := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_closedBall fun x _ ↦ by
      rw [spatialPhi_eq_sphereArea_mul_sphericalHelmholtzScaled,
        Real.mul_rpow hS_pos.le (TauCeti.sphericalHelmholtzScaled_nonneg n η x)]
  have hpow_R : (t + R) ^ (n - 1) ≤ M ^ (n - 1) * (1 + t) ^ ((n : ℝ) - 1) := by
    have hle : t + R ≤ M * (1 + t) := by nlinarith [le_max_left 1 R, le_max_right 1 R]
    calc (t + R) ^ (n - 1) ≤ (M * (1 + t)) ^ (n - 1) := pow_le_pow_left₀ htR hle _
      _ = M ^ (n - 1) * (1 + t) ^ ((n : ℝ) - 1) := by
          rw [mul_pow, ← Real.rpow_natCast (1 + t) (n - 1), Nat.cast_sub hn, Nat.cast_one]
  have hpow_m : (1 + η * (t + R)) ^ (-α) ≤ m ^ (-α) * (1 + t) ^ (-α) := by
    have hle : m * (1 + t) ≤ 1 + η * (t + R) := by nlinarith [min_le_left 1 η, min_le_right 1 η]
    exact (Real.rpow_le_rpow_of_nonpos (mul_pos hm_pos h1t) hle (neg_nonpos.mpr hα_nn)).trans_eq
      (Real.mul_rpow hm_pos.le h1t.le)
  have hexp_split : Real.exp (r * η * (t + R)) = Real.exp (r * η * R) * Real.exp (r * η * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrpow_comb :
      (1 + t) ^ ((n : ℝ) - 1) * (1 + t) ^ (-α) = (1 + t) ^ (((n : ℝ) - 1) * (2 - r) / 2) := by
    rw [← Real.rpow_add h1t]; congr 1; dsimp [α]; ring
  rw [hpull]
  calc (sphereArea n) ^ r *
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) (t + R),
          (TauCeti.sphericalHelmholtzScaled n η x) ^ r
      ≤ (sphereArea n) ^ r * (C₀ * η⁻¹ * (t + R) ^ (n - 1) * (1 + η * (t + R)) ^ (-α) *
          (Real.exp (r * η * R) * Real.exp (r * η * t))) :=
        mul_le_mul_of_nonneg_left ((hscale hη htR).trans_eq
          (by rw [show -((n : ℝ) - 1) / 2 * r = -α by dsimp [α]; ring, hexp_split])) (by positivity)
    _ ≤ (sphereArea n) ^ r * (C₀ * η⁻¹ * (M ^ (n - 1) * (1 + t) ^ ((n : ℝ) - 1)) *
          (m ^ (-α) * (1 + t) ^ (-α)) * (Real.exp (r * η * R) * Real.exp (r * η * t))) := by gcongr
    _ = C * Real.exp (r * η * t) * ((1 + t) ^ ((n : ℝ) - 1) * (1 + t) ^ (-α)) := by dsimp [C]; ring
    _ = C * Real.exp (r * η * t) * (1 + t) ^ (((n : ℝ) - 1) * (2 - r) / 2) := by rw [hrpow_comb]

/-- Yordanov–Zhang closed-ball `L^r` estimate for `spatialPhi` when `1 < r`. -/
theorem exists_integral_closedBall_spatialPhi_rpow_le_of_one_lt {n : ℕ} (hn : 1 ≤ n) {R η r : ℝ}
    (hR : 0 ≤ R) (hη : 0 < η) (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) (t + R), (spatialPhi n η x) ^ r ≤
        C * Real.exp (r * η * t) * (1 + t) ^ (((n : ℝ) - 1) * (2 - r) / 2) :=
  exists_integral_closedBall_spatialPhi_rpow_le hn hR hη (zero_lt_one.trans hr)

/-- Strict positivity of `∫_{|x| ≤ ρ} testPsi n d η x t dx` when `1 ≤ n`, `-1 < t`, and `0 < ρ`. -/
theorem integral_closedBall_testPsi_pos {n : ℕ} (hn : 1 ≤ n) (d η : ℝ) {t ρ : ℝ}
    (ht : -1 < t) (hρ : 0 < ρ) :
    0 < ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, testPsi n d η x t := by
  have hfin : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) ≠ ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ).measure_lt_top.ne
  have hreal_pos : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume 0 hρ).ne' hfin
  calc 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) *
          (temporalRho d η t * sphereArea n) :=
        mul_pos hreal_pos (mul_pos (temporalRho_pos ht d η) (sphereArea_pos hn))
    _ = ∫ _ in closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
          (temporalRho d η t * sphereArea n) := by simp [smul_eq_mul]
    _ ≤ ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, testPsi n d η x t :=
        setIntegral_mono_on (integrableOn_const (hs := hfin)) (integrableOn_testPsi n d η t ρ)
          measurableSet_closedBall fun x _ ↦ by
            rw [testPsi_def]
            exact mul_le_mul_of_nonneg_left (sphereArea_le_spatialPhi hn η x)
              (temporalRho_pos ht d η).le

/-- Closed-ball `L^1` upper bound `∫_{|x| ≤ t + R} ψ_d^η(x, t) dx ≤ C (1 + t)^{(d + n - 1) / 2}`
for `1 ≤ n`, `0 ≤ R`, `0 < η`, and all `t ≥ 0`. -/
theorem exists_integral_closedBall_testPsi_le {n : ℕ} (hn : 1 ≤ n) (d : ℝ) {R η : ℝ}
    (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) (t + R), testPsi n d η x t ≤
        C * (1 + t) ^ ((d + (n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, hphi⟩ := exists_integral_closedBall_spatialPhi_rpow_le hn hR hη one_pos
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have h1t : 0 < 1 + t := by linarith
  have hpull : (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) (t + R), testPsi n d η x t) =
      temporalRho d η t * ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) (t + R),
        (spatialPhi n η x) ^ (1 : ℝ) := by simp_rw [Real.rpow_one, testPsi_def, integral_const_mul]
  rw [hpull]
  calc temporalRho d η t *
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) (t + R), (spatialPhi n η x) ^ (1 : ℝ)
      ≤ temporalRho d η t * (C * Real.exp (1 * η * t) * (1 + t) ^ (((n : ℝ) - 1) * (2 - 1) / 2)) :=
        mul_le_mul_of_nonneg_left (hphi t ht) (temporalRho_nonneg (by linarith) d η)
    _ = C * (Real.exp (-η * t) * Real.exp (η * t)) *
          ((1 + t) ^ (d / 2) * (1 + t) ^ (((n : ℝ) - 1) / 2)) := by
        rw [temporalRho_def, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, mul_one]; ring
    _ = C * (1 + t) ^ ((d + (n : ℝ) - 1) / 2) := by
        rw [← Real.exp_add, show -η * t + η * t = 0 by ring, Real.exp_zero, mul_one,
          ← Real.rpow_add h1t]
        congr 2; ring

/-- Negative-exponent lower bound `(∫_{|x| ≤ t + R} ψ_d^η(x, t) dx)^{1 - p} ≥
C' (1 + t)^{-(d + n - 1)(p - 1) / 2}` for `1 < p`, `1 ≤ n`, `0 ≤ R`, `0 < η`, and all `t ≥ 0`
with `0 < t + R`. -/
theorem exists_rpow_integral_closedBall_testPsi_ge {n : ℕ} (hn : 1 ≤ n) (d : ℝ) {R η p : ℝ}
    (hR : 0 ≤ R) (hη : 0 < η) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → 0 < t + R →
      C * (1 + t) ^ (-((d + (n : ℝ) - 1) * (p - 1) / 2)) ≤
        (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) (t + R),
          testPsi n d η x t) ^ (1 - p) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_integral_closedBall_testPsi_le hn d hR hη
  refine ⟨C₀ ^ (1 - p), Real.rpow_pos_of_pos hC₀ _, fun t ht htR ↦ ?_⟩
  have h1t : 0 < 1 + t := by linarith
  have hint_pos := integral_closedBall_testPsi_pos hn d η (by linarith) htR
  calc C₀ ^ (1 - p) * (1 + t) ^ (-((d + (n : ℝ) - 1) * (p - 1) / 2))
      = (C₀ * (1 + t) ^ ((d + (n : ℝ) - 1) / 2)) ^ (1 - p) := by
        rw [Real.mul_rpow hC₀.le (Real.rpow_nonneg h1t.le _), ← Real.rpow_mul h1t.le]; congr 2; ring
    _ ≤ (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) (t + R), testPsi n d η x t) ^ (1 - p) :=
        Real.rpow_le_rpow_of_nonpos hint_pos (hbd t ht) (by linarith)

/-! ### Non-vacuity and source-errata sharpness witnesses -/

/-- Non-vacuity witness in dimension `n = 3` at `μ = 1`, `ν = 2`, `d = 2`, `η = etaOne 2 1 2`:
the discriminant `δ = (μ - 1)^2 - 4 ν^2 = -16` is strictly negative, yet `ψ_2^η > 0`, the adjoint
PDE identity holds, `kernelK ≤ 0`, and `coeffLambda ≥ 0` on `[0, ∞)`. -/
theorem negative_discriminant_testPsi_witness :
    let μ : ℝ := 1; let ν : ℝ := 2; let d : ℝ := 2; let η : ℝ := etaOne d μ ν
    (μ - 1) ^ 2 - 4 * ν ^ 2 < 0 ∧ 2 ≤ η ∧
      (∀ t : ℝ, 0 ≤ t → kernelK μ ν d η t ≤ 0 ∧ 0 ≤ coeffLambda μ ν d η t) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), ∀ t : ℝ, 0 ≤ t → 0 < testPsi 3 d η x t ∧
        adjointWaveOp μ ν (testPsi 3 d η) x t = kernelK μ ν d η t * testPsi 3 d η x t) := by
  dsimp only
  have hμ : (0 : ℝ) < 1 := one_pos
  have hμd : (1 : ℝ) < 2 := one_lt_two
  refine ⟨by norm_num, two_le_etaOne hμ hμd 2, fun t ht ↦ ⟨?_, ?_⟩, fun x t ht ↦ ⟨?_, ?_⟩⟩
  · exact kernelK_nonpos hμd (etaTilde_le_etaOne hμ hμd 2) ht
  · exact coeffLambda_nonneg_of_etaOne hμ hμd le_rfl ht
  · exact testPsi_pos (by norm_num) (by linarith) 2 (etaOne 2 1 2) x
  · exact adjointWaveOp_testPsi 3 1 2 2 (etaOne 2 1 2) x (by linarith)

/-- Concrete discrepancy witness showing that `coeffLambda` and `coeffLambdaPaper` differ at
`μ = 1`, `ν = 1`, `d = 4`, `t = 0` for every `η : ℝ`. -/
theorem coeffLambda_ne_coeffLambdaPaper_counterexample (η : ℝ) :
    coeffLambda 1 1 4 η 0 ≠ coeffLambdaPaper 1 1 4 η 0 := by
  rw [coeffLambda_def, coeffLambdaPaper_def]; intro h; linarith

/-- Concrete witness showing that for `μ = 1 / 8 > 0`, `d = 5 / 8 > μ`, and `ν = -7 / 8`
(`ν ^ 2 = 49 / 64 > 0`), `etaOnePaper d μ ν = 7 / 4 < 2` whereas `etaOne d μ ν = 19 / 4 ≥ 2`. -/
theorem etaOnePaper_lt_two_counterexample :
    etaOnePaper (5 / 8) (1 / 8) (-7 / 8) < 2 ∧ 2 ≤ etaOne (5 / 8) (1 / 8) (-7 / 8) := by
  rw [etaOnePaper_def, etaOne_def]; norm_num

end Papers.arxiv_2604_06478
