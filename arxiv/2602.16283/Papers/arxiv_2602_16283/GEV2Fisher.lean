module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Huet, Ilaria Prosdocimi, "Orthogonal
   parametrisations of Extreme-Value distributions", arXiv:2602.16283,
   https://arxiv.org/abs/2602.16283. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16283.Preliminaries
public import Papers.arxiv_2602_16283.GammaMoments
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Fisher Information and Orthogonal Parametrisation of the Two-Parameter GEV Distribution

This module formalizes the score functions, moment-log expectation identities, Fisher information
matrix, Cox–Reid partial differential equation, and orthogonal reparametrisation theorem for the
two-parameter Generalized Extreme-Value (`GEV₂`) distribution from Nathan Huet and Ilaria
Prosdocimi, *Orthogonal parametrisations of Extreme-Value distributions* (`arXiv:2602.16283`).

## Main contents

- **Log-density and scores**: `gev2LogDensity`, `gev2ScoreSigma`, `gev2ScoreXi`, identification of
  `gev2LogDensity` with `Real.log ∘ gev2PDFReal` on the support `0 < ξ * x / σ` (covering both
  `ξ > 0, x > 0` and `ξ < 0, x < 0`), and `HasDerivAt` score derivations in `σ` and `ξ`.
- **Moment–log expectations**: `integrable_gev2_moment_log` and `gev2_moment_log_expectation`,
  proving `𝔼[(ξ * X / σ) ^ (-k / ξ) * (log (ξ * X / σ)) ^ n] = (-ξ) ^ n * Γ^{(n)}(k + 1)`
  for all `σ > 0`, `ξ ≠ 0`, `k : ℕ`, and `n ≤ 2` via one-dimensional change of variables.
- **Fisher information matrix**: `gev2FisherMatrix` and exact score-product expectation identities
  `gev2_fisher_sigma_sigma`, `gev2_fisher_sigma_xi`, `gev2_fisher_xi_xi`, together with symmetry
  and determinant formulas.
- **Orthogonal reparametrisation**: `gev2_reparam_scale_pde_iff`, `gev2_reparam_scale_orthogonal`
  for `σ̃(ρ, ξ) = C(ρ) * ξ * exp ((1 - γ) * ξ)`, and uniqueness on `(0, ∞)` and `(-∞, 0)`
  (`gev2_reparam_scale_unique_pos`, `gev2_reparam_scale_unique_neg`).

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2602_16283

open Filter MeasureTheory Real Set
open scoped Matrix Topology

public section

/-! ### `GEV₂` Log-Density, Score Functions, and Derivatives -/

/-- The log-density of the two-parameter `GEV₂(σ, ξ)` distribution on its support `0 < ξ * x / σ`,
given by `-log σ + (-1 - 1 / ξ) * log (ξ * x / σ) - (ξ * x / σ) ^ (-1 / ξ)`. -/
noncomputable def gev2LogDensity (σ ξ x : ℝ) : ℝ :=
  -Real.log σ + (-1 - 1 / ξ) * Real.log (ξ * x / σ) - (ξ * x / σ) ^ (-1 / ξ)

/-- Definitional unfolding of `gev2LogDensity`. -/
theorem gev2LogDensity_def :
    gev2LogDensity = fun σ ξ x ↦
      -Real.log σ + (-1 - 1 / ξ) * Real.log (ξ * x / σ) - (ξ * x / σ) ^ (-1 / ξ) := by
  rfl

/-- Applied evaluation formula for `gev2LogDensity`. -/
@[simp]
theorem gev2LogDensity_apply (σ ξ x : ℝ) :
    gev2LogDensity σ ξ x =
      -Real.log σ + (-1 - 1 / ξ) * Real.log (ξ * x / σ) - (ξ * x / σ) ^ (-1 / ξ) := by
  rfl

/-- The scale score `∂/∂σ log f^{GEV₂}(x; σ, ξ)` on the support `0 < ξ * x / σ`. -/
noncomputable def gev2ScoreSigma (σ ξ x : ℝ) : ℝ :=
  (1 / (ξ * σ)) * (1 - (ξ * x / σ) ^ (-1 / ξ))

/-- Definitional unfolding of `gev2ScoreSigma`. -/
theorem gev2ScoreSigma_def :
    gev2ScoreSigma = fun σ ξ x ↦ (1 / (ξ * σ)) * (1 - (ξ * x / σ) ^ (-1 / ξ)) := by
  rfl

/-- Applied evaluation formula for `gev2ScoreSigma`. -/
@[simp]
theorem gev2ScoreSigma_apply (σ ξ x : ℝ) :
    gev2ScoreSigma σ ξ x = (1 / (ξ * σ)) * (1 - (ξ * x / σ) ^ (-1 / ξ)) := by
  rfl

/-- The shape score `∂/∂ξ log f^{GEV₂}(x; σ, ξ)` on the support `0 < ξ * x / σ`. -/
noncomputable def gev2ScoreXi (σ ξ x : ℝ) : ℝ :=
  (1 / ξ ^ 2) * (Real.log (ξ * x / σ) - 1) * (1 - (ξ * x / σ) ^ (-1 / ξ)) - 1 / ξ

/-- Definitional unfolding of `gev2ScoreXi`. -/
theorem gev2ScoreXi_def :
    gev2ScoreXi = fun σ ξ x ↦
      (1 / ξ ^ 2) * (Real.log (ξ * x / σ) - 1) * (1 - (ξ * x / σ) ^ (-1 / ξ)) - 1 / ξ := by
  rfl

/-- Applied evaluation formula for `gev2ScoreXi`. -/
@[simp]
theorem gev2ScoreXi_apply (σ ξ x : ℝ) :
    gev2ScoreXi σ ξ x =
      (1 / ξ ^ 2) * (Real.log (ξ * x / σ) - 1) * (1 - (ξ * x / σ) ^ (-1 / ξ)) - 1 / ξ := by
  rfl

/-- On the open support `0 < ξ * x / σ` with `0 < σ` and `ξ ≠ 0`, `gev2LogDensity σ ξ x` equals
`Real.log (gev2PDFReal σ ξ x)`. -/
theorem gev2LogDensity_eq_log_pdf {σ ξ x : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (hx : 0 < ξ * x / σ) :
    gev2LogDensity σ ξ x = Real.log (gev2PDFReal σ ξ x) := by
  rw [gev2LogDensity_apply, gev2PDFReal_eq_of_pos hσ hξ hx]
  have h1 : (1 / σ) * (ξ * x / σ) ^ (-1 - 1 / ξ) ≠ 0 :=
    mul_ne_zero (one_div_ne_zero hσ.ne') (Real.rpow_pos_of_pos hx _).ne'
  have h2 : Real.exp (-((ξ * x / σ) ^ (-1 / ξ))) ≠ 0 := Real.exp_ne_zero _
  rw [Real.log_mul h1 h2, Real.log_mul (one_div_ne_zero hσ.ne')
    (Real.rpow_pos_of_pos hx _).ne', Real.log_div one_ne_zero hσ.ne', Real.log_one, zero_sub,
    Real.log_rpow hx, Real.log_exp]
  ring

/-- Derivative of `s ↦ gev2LogDensity s ξ x` with respect to the scale parameter `σ`. -/
theorem hasDerivAt_gev2LogDensity_sigma {σ ξ x : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (hx : 0 < ξ * x / σ) :
    HasDerivAt (fun s ↦ gev2LogDensity s ξ x) (gev2ScoreSigma σ ξ x) σ := by
  have hu : HasDerivAt (fun s ↦ ξ * x / s) (-(ξ * x) / σ ^ 2) σ := by
    have hinv := (hasDerivAt_inv hσ.ne').const_mul (ξ * x)
    convert hinv using 1
    · ext s; ring
    · ring
  have hlogσ : HasDerivAt (fun s ↦ -Real.log s) (-σ⁻¹) σ :=
    (Real.hasDerivAt_log hσ.ne').neg
  have hlog_u : HasDerivAt (fun s ↦ (-1 - 1 / ξ) * Real.log (ξ * x / s))
      ((-1 - 1 / ξ) * (-(ξ * x) / σ ^ 2 / (ξ * x / σ))) σ :=
    (hu.log hx.ne').const_mul (-1 - 1 / ξ)
  have hrpow_u : HasDerivAt (fun s ↦ (ξ * x / s) ^ (-1 / ξ))
      ((-(ξ * x) / σ ^ 2) * (-1 / ξ) * (ξ * x / σ) ^ (-1 / ξ - 1)) σ :=
    hu.rpow_const (Or.inl hx.ne')
  have hcomb := (hlogσ.add hlog_u).sub hrpow_u
  refine hcomb.congr_deriv ?_
  have hrpow_eq : (ξ * x / σ) * (ξ * x / σ) ^ (-1 / ξ - 1) = (ξ * x / σ) ^ (-1 / ξ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (ξ * x / σ)]
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hx0 : x ≠ 0 := by
    intro hxz
    simp [hxz] at hx
  rw [gev2ScoreSigma_apply]
  calc
    -σ⁻¹ + (-1 - 1 / ξ) * (-(ξ * x) / σ ^ 2 / (ξ * x / σ)) -
        (-(ξ * x) / σ ^ 2) * (-1 / ξ) * (ξ * x / σ) ^ (-1 / ξ - 1)
        = -σ⁻¹ + (-1 - 1 / ξ) * (-σ⁻¹) -
            (1 / (ξ * σ)) * ((ξ * x / σ) * (ξ * x / σ) ^ (-1 / ξ - 1)) := by
          field_simp [hσ.ne', hξ, hx0]
    _ = (1 / (ξ * σ)) * (1 - (ξ * x / σ) ^ (-1 / ξ)) := by
          rw [hrpow_eq]
          field_simp [hσ.ne', hξ]
          ring

/-- Derivative of `z ↦ gev2LogDensity σ z x` with respect to the shape parameter `ξ`. -/
theorem hasDerivAt_gev2LogDensity_xi {σ ξ x : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (hx : 0 < ξ * x / σ) :
    HasDerivAt (fun z ↦ gev2LogDensity σ z x) (gev2ScoreXi σ ξ x) ξ := by
  have hx0 : x ≠ 0 := by
    intro hxz
    simp [hxz] at hx
  have hv : HasDerivAt (fun z ↦ z * x / σ) (x / σ) ξ := by
    simpa [one_mul] using ((hasDerivAt_id ξ).mul_const x).div_const σ
  have hp : HasDerivAt (fun z ↦ -1 / z) (1 / ξ ^ 2) ξ := by
    have hinv := (hasDerivAt_inv hξ).const_mul (-1 : ℝ)
    refine hinv.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_) |>.congr_deriv ?_
    · change -1 / z = (-1 : ℝ) * z⁻¹; ring
    · ring
  have hcoeff : HasDerivAt (fun z ↦ -1 - 1 / z) (1 / ξ ^ 2) ξ := by
    have h := (hasDerivAt_const ξ (-1 : ℝ)).add hp
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_) |>.congr_deriv ?_
    · dsimp only [Pi.add_apply]; ring
    · ring
  have hlogv : HasDerivAt (fun z ↦ Real.log (z * x / σ)) ((x / σ) / (ξ * x / σ)) ξ :=
    hv.log hx.ne'
  have hprod : HasDerivAt (fun z ↦ (-1 - 1 / z) * Real.log (z * x / σ))
      ((1 / ξ ^ 2) * Real.log (ξ * x / σ) + (-1 - 1 / ξ) * ((x / σ) / (ξ * x / σ))) ξ :=
    hcoeff.mul hlogv
  have hrpow : HasDerivAt (fun z ↦ (z * x / σ) ^ (-1 / z))
      ((x / σ) * (-1 / ξ) * (ξ * x / σ) ^ (-1 / ξ - 1) +
        (1 / ξ ^ 2) * (ξ * x / σ) ^ (-1 / ξ) * Real.log (ξ * x / σ)) ξ :=
    hv.rpow hp hx
  have hcomb := ((hasDerivAt_const ξ (-Real.log σ)).add hprod).sub hrpow
  refine hcomb.congr_deriv ?_
  have hrpow_eq : (ξ * x / σ) * (ξ * x / σ) ^ (-1 / ξ - 1) = (ξ * x / σ) ^ (-1 / ξ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (ξ * x / σ)]
    rw [← Real.rpow_add hx]
    congr 1
    ring
  rw [gev2ScoreXi_apply]
  calc
    0 + ((1 / ξ ^ 2) * Real.log (ξ * x / σ) + (-1 - 1 / ξ) * ((x / σ) / (ξ * x / σ))) -
        ((x / σ) * (-1 / ξ) * (ξ * x / σ) ^ (-1 / ξ - 1) +
          (1 / ξ ^ 2) * (ξ * x / σ) ^ (-1 / ξ) * Real.log (ξ * x / σ))
        = (1 / ξ ^ 2) * Real.log (ξ * x / σ) + (-1 - 1 / ξ) * (1 / ξ) -
            (-(1 / ξ ^ 2) * ((ξ * x / σ) * (ξ * x / σ) ^ (-1 / ξ - 1)) +
              (1 / ξ ^ 2) * (ξ * x / σ) ^ (-1 / ξ) * Real.log (ξ * x / σ)) := by
          field_simp [hσ.ne', hξ, hx0]
          ring
    _ = (1 / ξ ^ 2) * (Real.log (ξ * x / σ) - 1) * (1 - (ξ * x / σ) ^ (-1 / ξ)) - 1 / ξ := by
          rw [hrpow_eq]
          ring

/-! ### `GEV₂` Moment–Log Expectation Identity -/

private lemma gev2_support_measurableSet (σ ξ : ℝ) :
    MeasurableSet {x : ℝ | 0 < ξ * x / σ} :=
  measurableSet_lt measurable_const (by fun_prop)

private lemma gev2_changeVar_image {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) :
    (fun y : ℝ ↦ (σ / ξ) * y ^ (-ξ)) '' Ioi 0 = {x : ℝ | 0 < ξ * x / σ} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy0 : 0 < y := mem_Ioi.mp hy
    change 0 < ξ * ((σ / ξ) * y ^ (-ξ)) / σ
    have heq : ξ * ((σ / ξ) * y ^ (-ξ)) / σ = y ^ (-ξ) := by
      field_simp [hσ.ne', hξ]
    rw [heq]
    exact Real.rpow_pos_of_pos hy0 (-ξ)
  · intro hx
    change 0 < ξ * x / σ at hx
    refine ⟨(ξ * x / σ) ^ (-1 / ξ), Real.rpow_pos_of_pos hx (-1 / ξ), ?_⟩
    dsimp only
    rw [← Real.rpow_mul hx.le]
    have hexp : (-1 / ξ) * (-ξ) = 1 := by field_simp [hξ]
    rw [hexp, Real.rpow_one]
    field_simp [hσ.ne', hξ]

private lemma gev2_changeVar_injOn {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) :
    InjOn (fun y : ℝ ↦ (σ / ξ) * y ^ (-ξ)) (Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ h
  have hy₁' : 0 < y₁ := mem_Ioi.mp hy₁
  have hy₂' : 0 < y₂ := mem_Ioi.mp hy₂
  have h1 : y₁ ^ (-ξ) = y₂ ^ (-ξ) := by
    have hcoeff : σ / ξ ≠ 0 := div_ne_zero hσ.ne' hξ
    exact mul_left_cancel₀ hcoeff h
  have h2 := congrArg (fun t : ℝ ↦ t ^ (-1 / ξ)) h1
  rw [← Real.rpow_mul hy₁'.le, ← Real.rpow_mul hy₂'.le] at h2
  have hexp : (-ξ) * (-1 / ξ) = 1 := by field_simp [hξ]
  rwa [hexp, Real.rpow_one, Real.rpow_one] at h2

private lemma gev2_changeVar_hasDerivWithinAt {σ ξ y : ℝ} (hξ : ξ ≠ 0) (hy : y ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun t : ℝ ↦ (σ / ξ) * t ^ (-ξ)) (-σ * y ^ (-ξ - 1)) (Ioi 0) y := by
  have hy0 : y ≠ 0 := (mem_Ioi.mp hy).ne'
  have hd := (@Real.hasDerivAt_rpow_const y (-ξ) (Or.inl hy0)).const_mul (σ / ξ)
  refine (hd.congr_deriv ?_).hasDerivWithinAt
  field_simp [hξ]

private lemma gev2_changeVar_integrand_eq {σ ξ y : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (hy : 0 < y) (k n : ℕ) :
    |-σ * y ^ (-ξ - 1)| *
        (gev2PDFReal σ ξ ((σ / ξ) * y ^ (-ξ)) *
          ((ξ * ((σ / ξ) * y ^ (-ξ)) / σ) ^ (-(k : ℝ) / ξ) *
            Real.log (ξ * ((σ / ξ) * y ^ (-ξ)) / σ) ^ n)) =
      (-ξ) ^ n * (y ^ ((k : ℝ) + 1 - 1) * Real.log y ^ n * Real.exp (-y)) := by
  have harg : ξ * ((σ / ξ) * y ^ (-ξ)) / σ = y ^ (-ξ) := by
    field_simp [hσ.ne', hξ]
  have harg_pos : 0 < y ^ (-ξ) := Real.rpow_pos_of_pos hy (-ξ)
  rw [gev2PDFReal_eq_of_pos hσ hξ (by rwa [harg]), harg]
  have hpow1 : (y ^ (-ξ)) ^ (-1 - 1 / ξ) = y ^ (ξ + 1) := by
    rw [← Real.rpow_mul hy.le]
    congr 1
    field_simp [hξ]
    ring
  have hpow2 : (y ^ (-ξ)) ^ (-1 / ξ) = y := by
    rw [← Real.rpow_mul hy.le]
    have hexp : (-ξ) * (-1 / ξ) = 1 := by field_simp [hξ]
    rw [hexp, Real.rpow_one]
  have hpowk : (y ^ (-ξ)) ^ (-(k : ℝ) / ξ) = y ^ (k : ℝ) := by
    rw [← Real.rpow_mul hy.le]
    congr 1
    field_simp [hξ]
  have hlog : Real.log (y ^ (-ξ)) = (-ξ) * Real.log y := Real.log_rpow hy (-ξ)
  have habs : |-σ * y ^ (-ξ - 1)| = σ * y ^ (-ξ - 1) := by
    rw [abs_mul, abs_neg, abs_of_pos hσ, abs_of_pos (Real.rpow_pos_of_pos hy _)]
  have hprod : y ^ (-ξ - 1) * y ^ (ξ + 1) = 1 := by
    rw [← Real.rpow_add hy]
    simp
  rw [habs, hpow1, hpow2, hpowk, hlog, mul_pow]
  calc
    σ * y ^ (-ξ - 1) *
        ((1 / σ * y ^ (ξ + 1) * Real.exp (-y)) * (y ^ (k : ℝ) * ((-ξ) ^ n * Real.log y ^ n)))
        = (σ * (1 / σ)) * (y ^ (-ξ - 1) * y ^ (ξ + 1)) *
            ((-ξ) ^ n * (y ^ (k : ℝ) * Real.log y ^ n * Real.exp (-y))) := by ring
    _ = (-ξ) ^ n * (y ^ ((k : ℝ) + 1 - 1) * Real.log y ^ n * Real.exp (-y)) := by
          rw [mul_one_div_cancel hσ.ne', hprod, add_sub_cancel_right]
          ring

/-- Under `gev2Measure σ ξ` with `0 < σ` and `ξ ≠ 0`, the support condition `0 < ξ * x / σ`
holds almost everywhere. -/
theorem ae_pos_gev2Measure {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) :
    ∀ᵐ x ∂(gev2Measure σ ξ), 0 < ξ * x / σ := by
  let S : Set ℝ := {x : ℝ | 0 < ξ * x / σ}
  have hS : MeasurableSet S := gev2_support_measurableSet σ ξ
  let _ : IsProbabilityMeasure (gev2Measure σ ξ) := gev2Measure_isProbabilityMeasure hσ ξ
  let g : ℝ → ℝ := Sᶜ.indicator (fun _ ↦ (1 : ℝ))
  have hg_nonneg : 0 ≤ᵐ[gev2Measure σ ξ] g :=
    ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hg_int : Integrable g (gev2Measure σ ξ) :=
    Integrable.indicator (integrable_const (1 : ℝ)) hS.compl
  have hg_integral : ∫ x, g x ∂(gev2Measure σ ξ) = 0 := by
    rw [integral_gev2Measure_eq]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ S
    · simp [g, hx]
    · have hle : ξ * x / σ ≤ 0 := not_lt.mp hx
      rw [gev2PDFReal_eq_zero_of_nonpos hσ hξ hle, zero_mul]
      rfl
  have hzero : g =ᵐ[gev2Measure σ ξ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp hg_integral
  filter_upwards [hzero] with x hx
  by_contra hnot
  have hx1 : g x = 1 := Set.indicator_of_mem hnot _
  rw [hx, Pi.zero_apply] at hx1
  exact zero_ne_one hx1

/-- For all `σ > 0`, `ξ ≠ 0`, and `k, n : ℕ`, the function
`x ↦ (ξ * x / σ) ^ (-(k : ℝ) / ξ) * (Real.log (ξ * x / σ)) ^ n` is integrable with respect to
`gev2Measure σ ξ`. -/
theorem integrable_gev2_moment_log {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (k n : ℕ) :
    Integrable (fun x ↦ (ξ * x / σ) ^ (-(k : ℝ) / ξ) * Real.log (ξ * x / σ) ^ n)
      (gev2Measure σ ξ) := by
  rw [integrable_gev2Measure_iff]
  let S : Set ℝ := {x : ℝ | 0 < ξ * x / σ}
  have hS : MeasurableSet S := gev2_support_measurableSet σ ξ
  let h : ℝ → ℝ := fun x ↦
    gev2PDFReal σ ξ x * ((ξ * x / σ) ^ (-(k : ℝ) / ξ) * Real.log (ξ * x / σ) ^ n)
  change Integrable h volume
  have hind : S.indicator h = h := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx]
    · rw [Set.indicator_of_notMem hx]
      have hle : ξ * x / σ ≤ 0 := not_lt.mp hx
      simp [h, gev2PDFReal_eq_zero_of_nonpos hσ hξ hle]
  rw [← hind, integrable_indicator_iff hS]
  dsimp only [S]
  rw [← gev2_changeVar_image hσ hξ]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun y hy ↦ gev2_changeVar_hasDerivWithinAt hξ hy) (gev2_changeVar_injOn hσ hξ)]
  have hgamma : IntegrableOn
      (fun y ↦ (-ξ) ^ n * (y ^ ((k : ℝ) + 1 - 1) * Real.log y ^ n * Real.exp (-y))) (Ioi 0) :=
    (integrableOn_rpow_mul_log_pow_exp_neg_Ioi n
      (by positivity : (0 : ℝ) < (k : ℝ) + 1)).const_mul ((-ξ) ^ n)
  refine hgamma.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  dsimp only [smul_eq_mul, h]
  exact (gev2_changeVar_integrand_eq hσ hξ (mem_Ioi.mp hy) k n).symm

/-- For all `σ > 0`, `ξ ≠ 0`, `k : ℕ`, and `n ≤ 2`,
`∫ x, (ξ * x / σ) ^ (-(k : ℝ) / ξ) * Real.log (ξ * x / σ) ^ n ∂(gev2Measure σ ξ) =`
`(-ξ) ^ n * iteratedDeriv n Real.Gamma (k + 1)`. -/
theorem gev2_moment_log_expectation {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (k n : ℕ)
    (hn : n ≤ 2) :
    ∫ x, (ξ * x / σ) ^ (-(k : ℝ) / ξ) * Real.log (ξ * x / σ) ^ n ∂(gev2Measure σ ξ) =
      (-ξ) ^ n * iteratedDeriv n Real.Gamma (k + 1) := by
  rw [integral_gev2Measure_eq]
  let S : Set ℝ := {x : ℝ | 0 < ξ * x / σ}
  let h : ℝ → ℝ := fun x ↦
    gev2PDFReal σ ξ x * ((ξ * x / σ) ^ (-(k : ℝ) / ξ) * Real.log (ξ * x / σ) ^ n)
  change ∫ x, h x = _
  have hcompl : ∀ x, x ∉ S → h x = 0 := fun x hx ↦ by
    have hle : ξ * x / σ ≤ 0 := not_lt.mp hx
    simp [h, gev2PDFReal_eq_zero_of_nonpos hσ hξ hle]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  dsimp only [S]
  rw [← gev2_changeVar_image hσ hξ]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y hy ↦ gev2_changeVar_hasDerivWithinAt hξ hy) (gev2_changeVar_injOn hσ hξ)]
  have hcongr :
      ∫ y in Ioi (0 : ℝ), |-σ * y ^ (-ξ - 1)| • h ((σ / ξ) * y ^ (-ξ)) =
        ∫ y in Ioi (0 : ℝ), (-ξ) ^ n * (y ^ k * Real.log y ^ n * Real.exp (-y)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    dsimp only [smul_eq_mul, h]
    rw [gev2_changeVar_integrand_eq hσ hξ (mem_Ioi.mp hy) k n, add_sub_cancel_right,
      Real.rpow_natCast]
  rw [hcongr, integral_const_mul]
  congr 1
  interval_cases n
  · rw [iteratedDeriv_zero]
    simpa using integral_Ioi_pow_mul_exp_neg k
  · rw [iteratedDeriv_one]
    simpa using integral_Ioi_pow_mul_log_mul_exp_neg k
  · exact integral_Ioi_pow_mul_log_sq_mul_exp_neg k

/-! ### `GEV₂` Fisher Information Matrix -/

/-- The `2 × 2` Fisher information matrix of `GEV₂(σ, ξ)` in coordinates `(σ, ξ)` (index `0` is
`σ`, index `1` is `ξ`). -/
noncomputable def gev2FisherMatrix (σ ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / (ξ * σ)) ^ 2,
      -(1 - Real.eulerMascheroniConstant) / (σ * ξ ^ 2) - 1 / (σ * ξ ^ 3);
     -(1 - Real.eulerMascheroniConstant) / (σ * ξ ^ 2) - 1 / (σ * ξ ^ 3),
      (1 / ξ ^ 2) * (Real.pi ^ 2 / 6 + 1 - 2 * Real.eulerMascheroniConstant +
          Real.eulerMascheroniConstant ^ 2) +
        2 * (1 - Real.eulerMascheroniConstant) / ξ ^ 3 + 1 / ξ ^ 4]

/-- Definitional unfolding of `gev2FisherMatrix`. -/
theorem gev2FisherMatrix_def :
    gev2FisherMatrix = fun σ ξ ↦
      !![(1 / (ξ * σ)) ^ 2,
          -(1 - Real.eulerMascheroniConstant) / (σ * ξ ^ 2) - 1 / (σ * ξ ^ 3);
         -(1 - Real.eulerMascheroniConstant) / (σ * ξ ^ 2) - 1 / (σ * ξ ^ 3),
          (1 / ξ ^ 2) * (Real.pi ^ 2 / 6 + 1 - 2 * Real.eulerMascheroniConstant +
              Real.eulerMascheroniConstant ^ 2) +
            2 * (1 - Real.eulerMascheroniConstant) / ξ ^ 3 + 1 / ξ ^ 4] := by
  rfl

/-- Top-left `(0, 0)` entry `i_{σσ}` of `gev2FisherMatrix`. -/
@[simp]
theorem gev2FisherMatrix_zero_zero (σ ξ : ℝ) :
    gev2FisherMatrix σ ξ 0 0 = (1 / (ξ * σ)) ^ 2 := by
  rfl

/-- Top-right `(0, 1)` entry `i_{σξ}` of `gev2FisherMatrix`. -/
@[simp]
theorem gev2FisherMatrix_zero_one (σ ξ : ℝ) :
    gev2FisherMatrix σ ξ 0 1 =
      -(1 - Real.eulerMascheroniConstant) / (σ * ξ ^ 2) - 1 / (σ * ξ ^ 3) := by
  rfl

/-- Bottom-left `(1, 0)` entry `i_{ξσ}` of `gev2FisherMatrix`. -/
@[simp]
theorem gev2FisherMatrix_one_zero (σ ξ : ℝ) :
    gev2FisherMatrix σ ξ 1 0 =
      -(1 - Real.eulerMascheroniConstant) / (σ * ξ ^ 2) - 1 / (σ * ξ ^ 3) := by
  rfl

/-- Bottom-right `(1, 1)` entry `i_{ξξ}` of `gev2FisherMatrix`. -/
@[simp]
theorem gev2FisherMatrix_one_one (σ ξ : ℝ) :
    gev2FisherMatrix σ ξ 1 1 =
      (1 / ξ ^ 2) * (Real.pi ^ 2 / 6 + 1 - 2 * Real.eulerMascheroniConstant +
          Real.eulerMascheroniConstant ^ 2) +
        2 * (1 - Real.eulerMascheroniConstant) / ξ ^ 3 + 1 / ξ ^ 4 := by
  rfl

/-- `gev2FisherMatrix σ ξ` is symmetric for all `σ, ξ : ℝ`. -/
theorem gev2FisherMatrix_isSymm (σ ξ : ℝ) : (gev2FisherMatrix σ ξ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Exact determinant formula `det (gev2FisherMatrix σ ξ) = π ^ 2 / (6 * σ ^ 2 * ξ ^ 4)`. -/
theorem gev2FisherMatrix_det {σ ξ : ℝ} (hσ : σ ≠ 0) (hξ : ξ ≠ 0) :
    (gev2FisherMatrix σ ξ).det = Real.pi ^ 2 / (6 * σ ^ 2 * ξ ^ 4) := by
  rw [Matrix.det_fin_two]
  simp only [gev2FisherMatrix_zero_zero, gev2FisherMatrix_zero_one, gev2FisherMatrix_one_zero,
    gev2FisherMatrix_one_one]
  field_simp [hσ, hξ]
  ring

private noncomputable def gev2GammaDerivVal (k n : Fin 3) : ℝ :=
  match k, n with
  | 0, 0 => 1
  | 1, 0 => 1
  | 2, 0 => 2
  | 0, 1 => -Real.eulerMascheroniConstant
  | 1, 1 => 1 - Real.eulerMascheroniConstant
  | 2, 1 => 3 - 2 * Real.eulerMascheroniConstant
  | 0, 2 => Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6
  | 1, 2 => Real.eulerMascheroniConstant ^ 2 - 2 * Real.eulerMascheroniConstant + Real.pi ^ 2 / 6
  | 2, 2 =>
      2 - 6 * Real.eulerMascheroniConstant + 2 * Real.eulerMascheroniConstant ^ 2 +
        Real.pi ^ 2 / 3

private lemma gev2_gamma_val (k : Fin 3) :
    Real.Gamma (((k : ℕ) : ℝ) + 1) = gev2GammaDerivVal k 0 := by
  fin_cases k <;> dsimp [gev2GammaDerivVal]
  · rw [Nat.cast_zero, zero_add]; exact gamma_one_val
  · rw [Nat.cast_one, one_add_one_eq_two]; exact gamma_two_val
  · norm_num [gamma_three_val]

private lemma gev2_deriv_gamma_val (k : Fin 3) :
    deriv Real.Gamma (((k : ℕ) : ℝ) + 1) = gev2GammaDerivVal k 1 := by
  fin_cases k <;> dsimp [gev2GammaDerivVal]
  · rw [Nat.cast_zero, zero_add]; exact deriv_gamma_one_val
  · rw [Nat.cast_one, one_add_one_eq_two]; exact deriv_gamma_two_val
  · norm_num; exact deriv_gamma_three_val

private lemma gev2_deriv2_gamma_val (k : Fin 3) :
    iteratedDeriv 2 Real.Gamma (((k : ℕ) : ℝ) + 1) = gev2GammaDerivVal k 2 := by
  fin_cases k <;> dsimp [gev2GammaDerivVal]
  · rw [Nat.cast_zero, zero_add]; exact iteratedDeriv2_gamma_one_val
  · rw [Nat.cast_one, one_add_one_eq_two]; exact iteratedDeriv2_gamma_two_val
  · norm_num; exact iteratedDeriv2_gamma_three_val

private lemma gev2_integral_moment_sum {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (c : Fin 3 → Fin 3 → ℝ) :
    ∫ x, (∑ k : Fin 3, ∑ n : Fin 3, c k n *
        ((ξ * x / σ) ^ (-((k : ℕ) : ℝ) / ξ) * Real.log (ξ * x / σ) ^ (n : ℕ)))
      ∂(gev2Measure σ ξ) =
      ∑ k : Fin 3, ∑ n : Fin 3, c k n * ((-ξ) ^ (n : ℕ) * gev2GammaDerivVal k n) := by
  let term : Fin 3 → Fin 3 → ℝ → ℝ := fun k n x ↦
    c k n * ((ξ * x / σ) ^ (-((k : ℕ) : ℝ) / ξ) * Real.log (ξ * x / σ) ^ (n : ℕ))
  have hint : ∀ k n : Fin 3, Integrable (term k n) (gev2Measure σ ξ) := fun k n ↦
    (integrable_gev2_moment_log hσ hξ k n).const_mul (c k n)
  have hrow_int : ∀ k : Fin 3,
      Integrable (fun x ↦ term k 0 x + term k 1 x + term k 2 x) (gev2Measure σ ξ) := fun k ↦
    ((hint k 0).add (hint k 1)).add (hint k 2)
  have hrow_eq : ∀ k : Fin 3,
      ∫ x, (term k 0 x + term k 1 x + term k 2 x) ∂(gev2Measure σ ξ) =
        ∑ n : Fin 3, c k n * ((-ξ) ^ (n : ℕ) * gev2GammaDerivVal k n) := fun k ↦ by
    have h12 : Integrable (fun x ↦ term k 0 x + term k 1 x) (gev2Measure σ ξ) :=
      (hint k 0).add (hint k 1)
    rw [show ∫ x, (term k 0 x + term k 1 x + term k 2 x) ∂(gev2Measure σ ξ) =
        ∫ x, (term k 0 x + term k 1 x) ∂(gev2Measure σ ξ) +
          ∫ x, term k 2 x ∂(gev2Measure σ ξ) from integral_add h12 (hint k 2),
      integral_add (hint k 0) (hint k 1)]
    simp only [term, integral_const_mul,
      gev2_moment_log_expectation hσ hξ k 0 (by omega),
      gev2_moment_log_expectation hσ hξ k 1 (by omega),
      gev2_moment_log_expectation hσ hξ k 2 (by omega),
      Fin.val_zero, Fin.val_one, Fin.val_two, iteratedDeriv_zero, iteratedDeriv_one,
      gev2_gamma_val k, gev2_deriv_gamma_val k, gev2_deriv2_gamma_val k, Fin.sum_univ_three]
  have houter :
      (fun x ↦ ∑ k : Fin 3, ∑ n : Fin 3, term k n x) =
        fun x ↦ (term 0 0 x + term 0 1 x + term 0 2 x) +
          (term 1 0 x + term 1 1 x + term 1 2 x) +
          (term 2 0 x + term 2 1 x + term 2 2 x) := by
    ext x
    simp only [Fin.sum_univ_three]
  have h01_int : Integrable
      (fun x ↦ (term 0 0 x + term 0 1 x + term 0 2 x) +
        (term 1 0 x + term 1 1 x + term 1 2 x)) (gev2Measure σ ξ) :=
    (hrow_int 0).add (hrow_int 1)
  change ∫ x, (∑ k : Fin 3, ∑ n : Fin 3, term k n x) ∂(gev2Measure σ ξ) = _
  rw [houter, integral_add h01_int (hrow_int 2), integral_add (hrow_int 0) (hrow_int 1),
    hrow_eq 0, hrow_eq 1, hrow_eq 2]
  simp only [Fin.sum_univ_three]

private lemma gev2_rpow_sq {σ ξ x : ℝ} (hx : 0 < ξ * x / σ) :
    ((ξ * x / σ) ^ (-1 / ξ)) ^ 2 = (ξ * x / σ) ^ (-(2 : ℝ) / ξ) := by
  rw [← Real.rpow_natCast ((ξ * x / σ) ^ (-1 / ξ)) 2, ← Real.rpow_mul hx.le]
  congr 1
  norm_num
  ring

private lemma gev2_integral_eq_moment_sum {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (f : ℝ → ℝ) (c : Fin 3 → Fin 3 → ℝ)
    (hf : ∀ x, 0 < ξ * x / σ →
      f x = ∑ k : Fin 3, ∑ n : Fin 3, c k n *
        ((ξ * x / σ) ^ (-((k : ℕ) : ℝ) / ξ) * Real.log (ξ * x / σ) ^ (n : ℕ))) :
    ∫ x, f x ∂(gev2Measure σ ξ) =
      ∑ k : Fin 3, ∑ n : Fin 3, c k n * ((-ξ) ^ (n : ℕ) * gev2GammaDerivVal k n) := by
  have hae : f =ᵐ[gev2Measure σ ξ]
      (fun x ↦ ∑ k : Fin 3, ∑ n : Fin 3, c k n *
        ((ξ * x / σ) ^ (-((k : ℕ) : ℝ) / ξ) * Real.log (ξ * x / σ) ^ (n : ℕ))) := by
    filter_upwards [ae_pos_gev2Measure hσ hξ] with x hx
    exact hf x hx
  rw [integral_congr_ae hae, gev2_integral_moment_sum hσ hξ c]

/-- The `(σ, σ)` Fisher information entry `∫ x, gev2ScoreSigma σ ξ x ^ 2 ∂(gev2Measure σ ξ)`
equals `gev2FisherMatrix σ ξ 0 0`. -/
theorem gev2_fisher_sigma_sigma {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) :
    ∫ x, gev2ScoreSigma σ ξ x ^ 2 ∂(gev2Measure σ ξ) = gev2FisherMatrix σ ξ 0 0 := by
  let c : Fin 3 → Fin 3 → ℝ := fun k n ↦
    match k, n with
    | 0, 0 => (1 / (ξ * σ)) ^ 2
    | 1, 0 => -2 * (1 / (ξ * σ)) ^ 2
    | 2, 0 => (1 / (ξ * σ)) ^ 2
    | _, _ => 0
  rw [gev2_integral_eq_moment_sum hσ hξ _ c fun x hx ↦ ?_]
  · simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      c, gev2GammaDerivVal, gev2FisherMatrix_zero_zero]
    ring
  · simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, pow_zero, mul_one, Nat.cast_one,
      pow_one, Nat.cast_ofNat, c]
    rw [gev2ScoreSigma_apply, ← gev2_rpow_sq hx]
    ring

/-- The `(σ, ξ)` Fisher cross-information entry
`∫ x, gev2ScoreSigma σ ξ x * gev2ScoreXi σ ξ x ∂(gev2Measure σ ξ)` equals
`gev2FisherMatrix σ ξ 0 1`. -/
theorem gev2_fisher_sigma_xi {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) :
    ∫ x, gev2ScoreSigma σ ξ x * gev2ScoreXi σ ξ x ∂(gev2Measure σ ξ) =
      gev2FisherMatrix σ ξ 0 1 := by
  let c : Fin 3 → Fin 3 → ℝ := fun k n ↦
    match k, n with
    | 0, 0 => -(1 + ξ) / (σ * ξ ^ 3)
    | 1, 0 => (2 + ξ) / (σ * ξ ^ 3)
    | 2, 0 => -1 / (σ * ξ ^ 3)
    | 0, 1 => 1 / (σ * ξ ^ 3)
    | 1, 1 => -2 / (σ * ξ ^ 3)
    | 2, 1 => 1 / (σ * ξ ^ 3)
    | _, _ => 0
  rw [gev2_integral_eq_moment_sum hσ hξ _ c fun x hx ↦ ?_]
  · simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      c, gev2GammaDerivVal, gev2FisherMatrix_zero_one]
    field_simp [hσ.ne', hξ]
    ring
  · simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, pow_zero, mul_one, Nat.cast_one,
      pow_one, Nat.cast_ofNat, c]
    rw [gev2ScoreSigma_apply, gev2ScoreXi_apply, ← gev2_rpow_sq hx]
    field_simp [hσ.ne', hξ]
    ring

/-- The `(ξ, ξ)` Fisher information entry `∫ x, gev2ScoreXi σ ξ x ^ 2 ∂(gev2Measure σ ξ)`
equals `gev2FisherMatrix σ ξ 1 1`. -/
theorem gev2_fisher_xi_xi {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) :
    ∫ x, gev2ScoreXi σ ξ x ^ 2 ∂(gev2Measure σ ξ) = gev2FisherMatrix σ ξ 1 1 := by
  let c : Fin 3 → Fin 3 → ℝ := fun k n ↦
    match k, n with
    | 0, 0 => (1 + ξ) ^ 2 / ξ ^ 4
    | 1, 0 => -2 * (1 + ξ) / ξ ^ 4
    | 2, 0 => 1 / ξ ^ 4
    | 0, 1 => -2 * (1 + ξ) / ξ ^ 4
    | 1, 1 => 2 * (2 + ξ) / ξ ^ 4
    | 2, 1 => -2 / ξ ^ 4
    | 0, 2 => 1 / ξ ^ 4
    | 1, 2 => -2 / ξ ^ 4
    | 2, 2 => 1 / ξ ^ 4
  rw [gev2_integral_eq_moment_sum hσ hξ _ c fun x hx ↦ ?_]
  · simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      c, gev2GammaDerivVal, gev2FisherMatrix_one_one]
    field_simp [hξ]
    ring
  · simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, pow_zero, mul_one, Nat.cast_one,
      pow_one, Nat.cast_ofNat, c]
    rw [gev2ScoreXi_apply, ← gev2_rpow_sq hx]
    field_simp [hξ]
    ring

/-! ### Orthogonal Reparametrisation of `GEV₂` -/

/-- Exact Cox–Reid partial differential equation for transforming the scale parameter `σ` while
keeping the shape parameter `ξ` as the parameter of interest:
`i_{σσ} * (∂σ̃ / ∂ξ) = -i_{σξ} ↔ ∂σ̃ / ∂ξ = σ * (1 - γ + 1 / ξ)`.
This provides the exact algebraic reduction of the Cox–Reid equation from the Fisher entries. -/
theorem gev2_reparam_scale_pde_iff {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (dσ_dξ : ℝ) :
    gev2FisherMatrix σ ξ 0 0 * dσ_dξ = -gev2FisherMatrix σ ξ 0 1 ↔
      dσ_dξ = σ * (1 - Real.eulerMascheroniConstant + 1 / ξ) := by
  simp only [gev2FisherMatrix_zero_zero, gev2FisherMatrix_zero_one]
  have h00_pos : (1 / (ξ * σ)) ^ 2 ≠ 0 := by positivity
  constructor
  · intro h
    apply mul_left_cancel₀ h00_pos
    rw [h]
    field_simp [hσ.ne', hξ]
    ring
  · intro h
    rw [h]
    field_simp [hσ.ne', hξ]
    ring

private lemma hasDerivAt_gev2OrthogonalScale_xi (c ξ : ℝ) (hξ : ξ ≠ 0) :
    HasDerivAt (fun z ↦ c * z * Real.exp ((1 - Real.eulerMascheroniConstant) * z))
      (c * ξ * Real.exp ((1 - Real.eulerMascheroniConstant) * ξ) *
        (1 - Real.eulerMascheroniConstant + 1 / ξ)) ξ := by
  have h1 : HasDerivAt (fun z : ℝ ↦ c * z) c ξ := by
    simpa [mul_one] using (hasDerivAt_id' ξ).const_mul c
  have h2 : HasDerivAt (fun z : ℝ ↦ Real.exp ((1 - Real.eulerMascheroniConstant) * z))
      ((1 - Real.eulerMascheroniConstant) *
        Real.exp ((1 - Real.eulerMascheroniConstant) * ξ)) ξ := by
    have he := ((hasDerivAt_id' ξ).const_mul (1 - Real.eulerMascheroniConstant)).exp
    refine he.congr_deriv ?_
    ring
  refine (h1.mul h2).congr_deriv ?_
  field_simp [hξ]
  ring

private lemma hasDerivAt_gev2OrthogonalScale_rho {C : ℝ → ℝ} {ρ ξ C' : ℝ}
    (hC : HasDerivAt C C' ρ) :
    HasDerivAt (fun r ↦ C r * ξ * Real.exp ((1 - Real.eulerMascheroniConstant) * ξ))
      (C' * ξ * Real.exp ((1 - Real.eulerMascheroniConstant) * ξ)) ρ := by
  have h := hC.mul_const (ξ * Real.exp ((1 - Real.eulerMascheroniConstant) * ξ))
  convert h using 1
  · ext r; ring
  · ring

/-- The reparametrisation `(ξ, ρ) ↦ (σ̃(ρ, ξ), ξ)` with
`σ̃(ρ, ξ) = C(ρ) * ξ * exp ((1 - γ) * ξ)` has nonvanishing Jacobian determinant whenever
`C'(ρ) ≠ 0` and `ξ ≠ 0`, and yields a Cox–Reid orthogonal reparametrised Fisher information matrix
`Jᵀ * gev2FisherMatrix (σ̃(ρ, ξ)) ξ * J` (where index `0` is `ξ` and index `1` is `ρ`). -/
theorem gev2_reparam_scale_orthogonal {C : ℝ → ℝ} {ρ ξ C' : ℝ}
    (hC : HasDerivAt C C' ρ) (hC' : C' ≠ 0) (hξ : ξ ≠ 0)
    (hσ : 0 < C ρ * ξ * Real.exp ((1 - Real.eulerMascheroniConstant) * ξ)) :
    let tilde_σ : ℝ → ℝ → ℝ :=
      fun r z ↦ C r * z * Real.exp ((1 - Real.eulerMascheroniConstant) * z)
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      !![deriv (fun z ↦ tilde_σ ρ z) ξ, deriv (fun r ↦ tilde_σ r ξ) ρ; 1, 0]
    IsCoxReidOrthogonalMatrix (Jᵀ * gev2FisherMatrix (tilde_σ ρ ξ) ξ * J) := by
  intro tilde_σ J
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let dσ_dξ : Fin 1 → ℝ := fun _ ↦ deriv (fun z ↦ tilde_σ ρ z) ξ
  let dσ_dρ : Matrix (Fin 1) (Fin 1) ℝ := !![deriv (fun r ↦ tilde_σ r ξ) ρ]
  have hJ : J = S * reparamJacobian dσ_dξ dσ_dρ := by
    have h10 : reparamJacobian dσ_dξ dσ_dρ 1 0 = dσ_dξ 0 :=
      reparamJacobian_succ_zero dσ_dξ dσ_dρ 0
    have h11 : reparamJacobian dσ_dξ dσ_dρ 1 1 = dσ_dρ 0 0 :=
      reparamJacobian_succ_succ dσ_dξ dσ_dρ 0 0
    have h00 : reparamJacobian dσ_dξ dσ_dρ 0 0 = 1 :=
      reparamJacobian_zero_zero dσ_dξ dσ_dρ
    have h01 : reparamJacobian dσ_dξ dσ_dρ 0 1 = 0 :=
      reparamJacobian_zero_succ dσ_dξ dσ_dρ 0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, S, dσ_dξ, dσ_dρ, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11]
  have hd_xi : deriv (fun z ↦ tilde_σ ρ z) ξ =
      tilde_σ ρ ξ * (1 - Real.eulerMascheroniConstant + 1 / ξ) :=
    (hasDerivAt_gev2OrthogonalScale_xi (C ρ) ξ hξ).deriv
  have hd_rho : deriv (fun r ↦ tilde_σ r ξ) ρ =
      C' * ξ * Real.exp ((1 - Real.eulerMascheroniConstant) * ξ) :=
    (hasDerivAt_gev2OrthogonalScale_rho (ξ := ξ) hC).deriv
  have hdet : dσ_dρ 0 0 ≠ 0 := by
    change deriv (fun r ↦ tilde_σ r ξ) ρ ≠ 0
    rw [hd_rho]
    exact mul_ne_zero (mul_ne_zero hC' hξ) (Real.exp_ne_zero _)
  have hcong :
      Jᵀ * gev2FisherMatrix (tilde_σ ρ ξ) ξ * J =
        (reparamJacobian dσ_dξ dσ_dρ)ᵀ * (Sᵀ * gev2FisherMatrix (tilde_σ ρ ξ) ξ * S) *
          reparamJacobian dσ_dξ dσ_dρ := by
    rw [hJ, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hcong, coxReid_pde_one_iff (Sᵀ * gev2FisherMatrix (tilde_σ ρ ξ) ξ * S) dσ_dξ dσ_dρ hdet]
  have h11 : (Sᵀ * gev2FisherMatrix (tilde_σ ρ ξ) ξ * S) 1 1 =
      gev2FisherMatrix (tilde_σ ρ ξ) ξ 0 0 := by
    simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (Sᵀ * gev2FisherMatrix (tilde_σ ρ ξ) ξ * S) 0 1 =
      gev2FisherMatrix (tilde_σ ρ ξ) ξ 0 1 := by
    simp [S, Matrix.mul_apply, Fin.sum_univ_two, gev2FisherMatrix_zero_one,
      gev2FisherMatrix_one_zero]
  rw [h11, h01]
  change gev2FisherMatrix (tilde_σ ρ ξ) ξ 0 0 * deriv (fun z ↦ tilde_σ ρ z) ξ =
    -gev2FisherMatrix (tilde_σ ρ ξ) ξ 0 1
  exact (gev2_reparam_scale_pde_iff hσ hξ _).mpr hd_xi

/-- The reparametrisation Jacobian in `gev2_reparam_scale_orthogonal` is invertible whenever
`C'(ρ) ≠ 0` and `ξ ≠ 0`. -/
theorem gev2_reparam_scale_jacobian_det_ne_zero {C : ℝ → ℝ} {ρ ξ C' : ℝ}
    (hC : HasDerivAt C C' ρ) (hC' : C' ≠ 0) (hξ : ξ ≠ 0) :
    let tilde_σ : ℝ → ℝ → ℝ :=
      fun r z ↦ C r * z * Real.exp ((1 - Real.eulerMascheroniConstant) * z)
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      !![deriv (fun z ↦ tilde_σ ρ z) ξ, deriv (fun r ↦ tilde_σ r ξ) ρ; 1, 0]
    J.det ≠ 0 := by
  intro tilde_σ J
  dsimp only [J]
  rw [Matrix.det_fin_two]
  have hd_rho : deriv (fun r ↦ tilde_σ r ξ) ρ =
      C' * ξ * Real.exp ((1 - Real.eulerMascheroniConstant) * ξ) :=
    (hasDerivAt_gev2OrthogonalScale_rho (ξ := ξ) hC).deriv
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_sub, neg_ne_zero, mul_one]
  rw [hd_rho]
  exact mul_ne_zero (mul_ne_zero hC' hξ) (Real.exp_ne_zero _)

private lemma gev2_reparam_scale_unique_on {D : Set ℝ} (hD_open : IsOpen D)
    (hD_conn : IsPreconnected D) (hD_ne : ∀ ξ ∈ D, ξ ≠ 0) {tilde_σ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ tilde_σ D) (hpos : ∀ ξ ∈ D, 0 < tilde_σ ξ)
    (hpde : ∀ ξ ∈ D,
      gev2FisherMatrix (tilde_σ ξ) ξ 0 0 * deriv tilde_σ ξ =
        -gev2FisherMatrix (tilde_σ ξ) ξ 0 1) :
    ∃ C : ℝ, ∀ ξ ∈ D, tilde_σ ξ = C * ξ * Real.exp ((1 - Real.eulerMascheroniConstant) * ξ) := by
  let g : ℝ → ℝ := fun ξ ↦ ξ * Real.exp ((1 - Real.eulerMascheroniConstant) * ξ)
  let q : ℝ → ℝ := fun ξ ↦ tilde_σ ξ / g ξ
  have hg_ne : ∀ ξ ∈ D, g ξ ≠ 0 := fun ξ hξ ↦
    mul_ne_zero (hD_ne ξ hξ) (Real.exp_ne_zero _)
  have hg_deriv : ∀ ξ ∈ D,
      HasDerivAt g (g ξ * (1 - Real.eulerMascheroniConstant + 1 / ξ)) ξ := fun ξ hξ ↦ by
    simpa [g, one_mul] using hasDerivAt_gev2OrthogonalScale_xi 1 ξ (hD_ne ξ hξ)
  have hq_deriv_at : ∀ ξ ∈ D, HasDerivAt q 0 ξ := fun ξ hξ ↦ by
    have hσ_diff : DifferentiableAt ℝ tilde_σ ξ := hdiff.differentiableAt (hD_open.mem_nhds hξ)
    have hq_div := hσ_diff.hasDerivAt.div (hg_deriv ξ hξ) (hg_ne ξ hξ)
    have hpde_eq : deriv tilde_σ ξ =
        tilde_σ ξ * (1 - Real.eulerMascheroniConstant + 1 / ξ) :=
      (gev2_reparam_scale_pde_iff (hpos ξ hξ) (hD_ne ξ hξ) (deriv tilde_σ ξ)).mp (hpde ξ hξ)
    refine hq_div.congr_deriv ?_
    rw [hpde_eq]
    ring
  have hq_diff : DifferentiableOn ℝ q D := fun ξ hξ ↦
    (hq_deriv_at ξ hξ).differentiableAt.differentiableWithinAt
  have hq_eq : D.EqOn (deriv q) 0 := fun ξ hξ ↦ (hq_deriv_at ξ hξ).deriv
  obtain ⟨C, hC⟩ := hD_open.exists_is_const_of_deriv_eq_zero hD_conn hq_diff hq_eq
  refine ⟨C, fun ξ hξ ↦ ?_⟩
  have hqξ : tilde_σ ξ / g ξ = C := hC ξ hξ
  calc
    tilde_σ ξ = (tilde_σ ξ / g ξ) * g ξ := (div_mul_cancel₀ (tilde_σ ξ) (hg_ne ξ hξ)).symm
    _ = C * ξ * Real.exp ((1 - Real.eulerMascheroniConstant) * ξ) := by
          rw [hqξ]
          dsimp only [g]
          ring

/-- Uniqueness of the `GEV₂` orthogonal scale reparametrisation on `ξ > 0`: every positive
function `tilde_σ` differentiable on `(0, ∞)` satisfying the Cox–Reid PDE has the form
`C * ξ * exp ((1 - γ) * ξ)` for a constant `C : ℝ`. -/
theorem gev2_reparam_scale_unique_pos {tilde_σ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ tilde_σ (Ioi 0))
    (hpos : ∀ ξ ∈ Ioi (0 : ℝ), 0 < tilde_σ ξ)
    (hpde : ∀ ξ ∈ Ioi (0 : ℝ),
      gev2FisherMatrix (tilde_σ ξ) ξ 0 0 * deriv tilde_σ ξ =
        -gev2FisherMatrix (tilde_σ ξ) ξ 0 1) :
    ∃ C : ℝ, ∀ ξ ∈ Ioi (0 : ℝ),
      tilde_σ ξ = C * ξ * Real.exp ((1 - Real.eulerMascheroniConstant) * ξ) :=
  gev2_reparam_scale_unique_on isOpen_Ioi isPreconnected_Ioi (fun _ hξ ↦ (mem_Ioi.mp hξ).ne')
    hdiff hpos hpde

/-- Uniqueness of the `GEV₂` orthogonal scale reparametrisation on `ξ < 0`: every positive
function `tilde_σ` differentiable on `(-∞, 0)` satisfying the Cox–Reid PDE has the form
`C * ξ * exp ((1 - γ) * ξ)` for a constant `C : ℝ`. -/
theorem gev2_reparam_scale_unique_neg {tilde_σ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ tilde_σ (Iio 0))
    (hpos : ∀ ξ ∈ Iio (0 : ℝ), 0 < tilde_σ ξ)
    (hpde : ∀ ξ ∈ Iio (0 : ℝ),
      gev2FisherMatrix (tilde_σ ξ) ξ 0 0 * deriv tilde_σ ξ =
        -gev2FisherMatrix (tilde_σ ξ) ξ 0 1) :
    ∃ C : ℝ, ∀ ξ ∈ Iio (0 : ℝ),
      tilde_σ ξ = C * ξ * Real.exp ((1 - Real.eulerMascheroniConstant) * ξ) :=
  gev2_reparam_scale_unique_on isOpen_Iio isPreconnected_Iio (fun _ hξ ↦ (mem_Iio.mp hξ).ne)
    hdiff hpos hpde

end

end Papers.arxiv_2602_16283
