module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.Defs
public import Papers.arxiv_2608_10612.MicroscopicObservables
public import PaperLib.Analysis.CompressibleEuler.RadialEquations

import PaperLib.Analysis.QuantitativeRectifiability.HeatKernel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Gibbs Equilibrium Closure, Maxwellian Moments, and Isotropic Virial Expectations

Formalization of the Gibbs equilibrium phase-space characterization `(1.9)`, 3D Maxwellian
moments, $O(3)$-isotropic virial closure, and bump-localized microscopic expectations from Section
1.2 (lines 230–378) of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A Modern
Exposition* (`arXiv:2608.10612`) under standard Lean axioms. Theorem 1.1 (`(1.13a)`–`(1.13c)` in
weak, strong, and internal-energy forms), the `(1.13c)` counterexample, and the monatomic
ideal-gas (`Φ = 0`, `γ = 5 / 3`) witness follow in `EulerClosureWitness.lean`.

## Main declarations

* `Papers.«arxiv-2608.10612».maxwellianVelDensity`,
  `Papers.«arxiv-2608.10612».integral_maxwellianVelDensity`,
  `Papers.«arxiv-2608.10612».integral_coord_mul_maxwellianVelDensity`,
  `Papers.«arxiv-2608.10612».integral_coord_mul_coord_maxwellianVelDensity`,
  `Papers.«arxiv-2608.10612».integral_centered_sq_maxwellianVelDensity`,
  `Papers.«arxiv-2608.10612».integral_norm_sq_mul_maxwellianVelDensity`,
  `Papers.«arxiv-2608.10612».integral_norm_sq_mul_coord_maxwellianVelDensity`:
  exact 3D Maxwellian moments.
* `Papers.«arxiv-2608.10612».integral_coord_mul_radial_eq_zero`,
  `Papers.«arxiv-2608.10612».integral_coord_sq_mul_radial`,
  `Papers.«arxiv-2608.10612».integral_virial_pairForceKernel`:
  $O(3)$ coordinate-reflection and permutation isotropy for radial and virial kernels.
* `Papers.«arxiv-2608.10612».IsGibbsPhaseMeasure`,
  `Papers.«arxiv-2608.10612».gibbs_mass_expectation`,
  `Papers.«arxiv-2608.10612».gibbs_momentum_expectation`,
  `Papers.«arxiv-2608.10612».gibbs_stress_expectation`,
  `Papers.«arxiv-2608.10612».gibbs_energy_expectation`,
  `Papers.«arxiv-2608.10612».gibbs_energyFlux_expectation`:
  Gibbs phase-space characterization `(1.9)` and bump-localized macroscopic expectations.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`, Section 1.2, lines 230–378):
  - `(1.9)` (lines 237–282): `IsGibbsPhaseMeasure` and Gibbs expectations.
-/

public section

noncomputable section

open Bornology CompressibleEuler Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. 3D Maxwellian Moments and `O(3)`-Isotropic Tensor Identities -/

/-- Normalized 3D Maxwellian velocity density `(A / π) ^ (3 / 2) * exp(-A * ‖v - ubar‖ ^ 2)`. -/
def maxwellianVelDensity (A : ℝ) (ubar v : Space3) : ℝ :=
  (A / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-A * ‖v - ubar‖ ^ 2)

theorem maxwellianVelDensity_def (A : ℝ) (ubar v : Space3) :
    maxwellianVelDensity A ubar v =
      (A / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-A * ‖v - ubar‖ ^ 2) := by rfl

theorem maxwellianVelDensity_nonneg {A : ℝ} (hA : 0 ≤ A) (ubar v : Space3) :
    0 ≤ maxwellianVelDensity A ubar v := by
  rw [maxwellianVelDensity_def]
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg hA Real.pi_pos.le) _) (Real.exp_pos _).le

theorem maxwellianVelDensity_pos {A : ℝ} (hA : 0 < A) (ubar v : Space3) :
    0 < maxwellianVelDensity A ubar v := by
  rw [maxwellianVelDensity_def]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos hA Real.pi_pos) _) (Real.exp_pos _)

theorem continuous_maxwellianVelDensity (A : ℝ) (ubar : Space3) :
    Continuous (maxwellianVelDensity A ubar) := by
  rw [show maxwellianVelDensity A ubar = fun v ↦
      (A / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-A * ‖v - ubar‖ ^ 2) from
    funext (maxwellianVelDensity_def A ubar)]
  fun_prop

private lemma continuous_space3_coord (α : Fin 3) : Continuous fun v : Space3 ↦ v α :=
  (EuclideanSpace.proj α).continuous

private lemma aesm_space3_coord (α : Fin 3) :
    AEStronglyMeasurable (fun v : Space3 ↦ v α) volume :=
  (continuous_space3_coord α).aestronglyMeasurable

private lemma maxwellianVelDensity_prefactor_mul_sqrt_pow {A : ℝ} (hA : 0 < A) :
    (A / Real.pi) ^ (3 / 2 : ℝ) * (√(Real.pi / A)) ^ 3 = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (A / Real.pi) ^ (3 / 2 : ℝ) = (√(A / Real.pi)) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (div_nonneg hA.le hpi.le)]
    congr 1; norm_num
  rw [h1, ← mul_pow, ← Real.sqrt_mul (div_nonneg hA.le hpi.le),
    show (A / Real.pi) * (Real.pi / A) = 1 from by field_simp [hA.ne', hpi.ne'],
    Real.sqrt_one, one_pow]

private lemma maxwellianVelDensity_zero_eq_prod {A : ℝ} (hA : 0 ≤ A) (w : Space3) :
    maxwellianVelDensity A 0 w =
      ∏ i : Fin 3, ((√(A / Real.pi)) * Real.exp (-A * (w i) ^ 2)) := by
  rw [maxwellianVelDensity_def, sub_zero, exp_neg_mul_norm_sq_eq_prod]
  have h1 : (A / Real.pi) ^ (3 / 2 : ℝ) = (√(A / Real.pi)) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (div_nonneg hA Real.pi_pos.le)]
    congr 1; norm_num
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private def reflectCoord (α : Fin 3) : Space3 ≃ₗᵢ[ℝ] Space3 where
  toFun ξ := WithLp.toLp 2 fun β ↦ if β = α then -ξ β else ξ β
  invFun ξ := WithLp.toLp 2 fun β ↦ if β = α then -ξ β else ξ β
  left_inv ξ := by ext β; dsimp; split_ifs <;> simp
  right_inv ξ := by ext β; dsimp; split_ifs <;> simp
  map_add' ξ η := by ext β; dsimp [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c ξ := by
    ext β; dsimp [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring
  norm_map' ξ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun β _ ↦ ?_; change ‖if β = α then -ξ β else ξ β‖ ^ 2 = _
    split_ifs <;> simp

private lemma reflectCoord_apply (α β : Fin 3) (ξ : Space3) :
    reflectCoord α ξ β = if β = α then -ξ α else ξ β := by
  dsimp [reflectCoord]; split_ifs with h <;> simp [h]

private def swapCoord (α β : Fin 3) : Space3 ≃ₗᵢ[ℝ] Space3 where
  toFun ξ := WithLp.toLp 2 fun γ ↦ ξ (Equiv.swap α β γ)
  invFun ξ := WithLp.toLp 2 fun γ ↦ ξ (Equiv.swap α β γ)
  left_inv ξ := by ext γ; simp
  right_inv ξ := by ext γ; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ξ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_equiv (Equiv.swap α β) (by simp) (fun _ _ ↦ rfl)

private lemma integral_odd_reflect {F : Space3 → ℝ} (α : Fin 3)
    (hF : ∀ ξ : Space3, F (reflectCoord α ξ) = -F ξ) : ∫ ξ : Space3, F ξ = 0 := by
  have h1 : ∫ ξ, F (reflectCoord α ξ) = ∫ ξ, F ξ :=
    (reflectCoord α).measurePreserving.integral_comp' (f := (reflectCoord α).toMeasurableEquiv) F
  have h2 : ∫ ξ, F (reflectCoord α ξ) = -∫ ξ, F ξ := by simp_rw [hF]; exact integral_neg F
  linarith

private lemma integral_odd_neg {F : Space3 → ℝ} (hF : ∀ ξ : Space3, F (-ξ) = -F ξ) :
    ∫ ξ : Space3, F ξ = 0 := by
  have h1 := integral_neg_eq_self F volume
  have h2 : ∫ ξ, F (-ξ) = -∫ ξ, F ξ := by simp_rw [hF]; exact integral_neg F
  linarith

theorem integrable_maxwellianVelDensity {A : ℝ} (hA : 0 < A) (ubar : Space3) :
    Integrable (maxwellianVelDensity A ubar) := by
  have h0 : Integrable fun w : Space3 ↦ maxwellianVelDensity A 0 w := by
    rw [show (fun w : Space3 ↦ maxwellianVelDensity A 0 w) =
        fun w ↦ (A / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-A * ‖w‖ ^ 2) from
      funext fun w ↦ by rw [maxwellianVelDensity_def, sub_zero]]
    exact (integrable_exp_neg_mul_norm_sq (n := 3) hA).const_mul _
  exact (h0.comp_sub_right ubar).congr
    (Eventually.of_forall fun _ ↦ by simp [maxwellianVelDensity_def])

private lemma norm_le_one_add_cube (v : Space3) : ‖v‖ ≤ 1 + ‖v‖ ^ 3 := by
  rcases le_total ‖v‖ 1 with hv | hv
  · linarith [pow_nonneg (norm_nonneg v) 3]
  · nlinarith [pow_nonneg (norm_nonneg v) 2]

private lemma norm_sq_le_one_add_cube (v : Space3) : ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ 3 := by
  rcases le_total ‖v‖ 1 with hv | hv
  · linarith [pow_le_one₀ (norm_nonneg v) hv (n := 2), pow_nonneg (norm_nonneg v) 3]
  · nlinarith [pow_nonneg (norm_nonneg v) 2]

private lemma abs_coord_le_norm (v : Space3) (α : Fin 3) : |v α| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v α

theorem integrable_norm_pow_mul_maxwellianVelDensity {A : ℝ} (hA : 0 < A) (ubar : Space3)
    (m : ℕ) :
    Integrable (fun v : Space3 ↦ ‖v‖ ^ m * maxwellianVelDensity A ubar v) := by
  have h0 : Integrable (fun w : Space3 ↦ ‖w‖ ^ m * maxwellianVelDensity A 0 w) := by
    rw [show (fun w : Space3 ↦ ‖w‖ ^ m * maxwellianVelDensity A 0 w) =
        fun w ↦ (A / Real.pi) ^ (3 / 2 : ℝ) * (‖w‖ ^ m * Real.exp (-A * ‖w‖ ^ 2)) from
      funext fun w ↦ by rw [maxwellianVelDensity_def, sub_zero]; ring]
    exact (integrable_norm_pow_mul_exp_neg_mul_sq (n := 3) m hA).const_mul _
  have h1 : Integrable (fun v ↦ ‖v - ubar‖ ^ m * maxwellianVelDensity A ubar v) :=
    (h0.comp_sub_right ubar).congr (Eventually.of_forall fun v ↦ by simp [maxwellianVelDensity_def])
  refine ((h1.add ((integrable_maxwellianVelDensity hA ubar).const_mul (‖ubar‖ ^ m))).const_mul
    ((2 : ℝ) ^ m)).mono' ((continuous_norm.pow m).mul (continuous_maxwellianVelDensity A ubar)
      |>.aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
  have hMnn := maxwellianVelDensity_nonneg hA.le ubar v
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg v) _) hMnn)]
  have htri : ‖v‖ ≤ 2 * max ‖v - ubar‖ ‖ubar‖ := by
    have ha := norm_add_le (v - ubar) ubar; rw [sub_add_cancel] at ha
    linarith [le_max_left ‖v - ubar‖ ‖ubar‖, le_max_right ‖v - ubar‖ ‖ubar‖]
  have hpow : ‖v‖ ^ m ≤ (2 : ℝ) ^ m * (‖v - ubar‖ ^ m + ‖ubar‖ ^ m) := by
    calc ‖v‖ ^ m ≤ (2 * max ‖v - ubar‖ ‖ubar‖) ^ m := pow_le_pow_left₀ (norm_nonneg _) htri m
      _ = (2 : ℝ) ^ m * (max ‖v - ubar‖ ‖ubar‖) ^ m := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ m * (‖v - ubar‖ ^ m + ‖ubar‖ ^ m) := mul_le_mul_of_nonneg_left (by
          rcases le_total ‖v - ubar‖ ‖ubar‖ with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg (v - ubar)) m]
          · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg ubar) m]) (by positivity)
  calc ‖v‖ ^ m * maxwellianVelDensity A ubar v
      ≤ (2 : ℝ) ^ m * (‖v - ubar‖ ^ m + ‖ubar‖ ^ m) * maxwellianVelDensity A ubar v :=
        mul_le_mul_of_nonneg_right hpow hMnn
    _ = (2 : ℝ) ^ m * (‖v - ubar‖ ^ m * maxwellianVelDensity A ubar v +
          ‖ubar‖ ^ m * maxwellianVelDensity A ubar v) := by ring

private lemma integrable_poly3_mul_maxwellianVelDensity {A : ℝ} (hA : 0 < A) (ubar : Space3)
    {f : Space3 → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ}
    (hbd : ∀ v, |f v| ≤ C * (1 + ‖v‖ ^ 3)) :
    Integrable (fun v ↦ f v * maxwellianVelDensity A ubar v) := by
  have hdom : Integrable (fun v ↦ C * (maxwellianVelDensity A ubar v +
      ‖v‖ ^ 3 * maxwellianVelDensity A ubar v)) :=
    ((integrable_maxwellianVelDensity hA ubar).add
      (integrable_norm_pow_mul_maxwellianVelDensity hA ubar 3)).const_mul C
  refine hdom.mono' (hf.mul (continuous_maxwellianVelDensity A ubar).aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  have hMnn := maxwellianVelDensity_nonneg hA.le ubar v
  calc ‖f v * maxwellianVelDensity A ubar v‖
      = |f v| * maxwellianVelDensity A ubar v := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hMnn]
    _ ≤ C * (1 + ‖v‖ ^ 3) * maxwellianVelDensity A ubar v := mul_le_mul_of_nonneg_right (hbd v) hMnn
    _ = C * (maxwellianVelDensity A ubar v + ‖v‖ ^ 3 * maxwellianVelDensity A ubar v) := by ring

private lemma integrable_coord_mul_maxwellianVelDensity {A : ℝ} (hA : 0 < A) (ubar : Space3)
    (α : Fin 3) : Integrable (fun v : Space3 ↦ v α * maxwellianVelDensity A ubar v) :=
  integrable_poly3_mul_maxwellianVelDensity hA ubar (aesm_space3_coord α) (C := 1) fun v ↦ by
    rw [one_mul]; exact (abs_coord_le_norm v α).trans (norm_le_one_add_cube v)

private lemma integrable_coord_mul_coord_maxwellianVelDensity {A : ℝ} (hA : 0 < A)
    (ubar : Space3) (α β : Fin 3) :
    Integrable (fun v : Space3 ↦ v α * v β * maxwellianVelDensity A ubar v) :=
  integrable_poly3_mul_maxwellianVelDensity hA ubar
    ((continuous_space3_coord α).mul (continuous_space3_coord β)).aestronglyMeasurable (C := 1)
    fun v ↦ by
      rw [one_mul, abs_mul]
      exact (mul_le_mul (abs_coord_le_norm v α) (abs_coord_le_norm v β) (abs_nonneg _)
        (norm_nonneg _)).trans (by simpa [sq] using norm_sq_le_one_add_cube v)

theorem integral_maxwellianVelDensity {A : ℝ} (hA : 0 < A) (ubar : Space3) :
    ∫ v : Space3, maxwellianVelDensity A ubar v = 1 := by
  rw [show (fun v : Space3 ↦ maxwellianVelDensity A ubar v) =
      fun v ↦ maxwellianVelDensity A 0 (v - ubar) from
      funext fun _ ↦ by simp [maxwellianVelDensity_def],
    integral_sub_right_eq_self (fun w ↦ maxwellianVelDensity A 0 w) ubar]
  simp_rw [maxwellianVelDensity_def, sub_zero, integral_const_mul,
    integral_exp_neg_mul_norm_sq (n := 3) A]
  exact maxwellianVelDensity_prefactor_mul_sqrt_pow hA

theorem integral_coord_mul_maxwellianVelDensity {A : ℝ} (hA : 0 < A) (ubar : Space3)
    (α : Fin 3) :
    ∫ v : Space3, v α * maxwellianVelDensity A ubar v = ubar α := by
  have hshift : ∫ v : Space3, (v α - ubar α) * maxwellianVelDensity A ubar v = 0 := by
    rw [show (fun v : Space3 ↦ (v α - ubar α) * maxwellianVelDensity A ubar v) =
        fun v ↦ (v - ubar) α * maxwellianVelDensity A 0 (v - ubar) from
        funext fun _ ↦ by simp [maxwellianVelDensity_def],
      integral_sub_right_eq_self (fun w ↦ w α * maxwellianVelDensity A 0 w) ubar]
    exact integral_odd_reflect α fun ξ ↦ by simp [reflectCoord_apply, maxwellianVelDensity_def]
  rw [show (fun v : Space3 ↦ (v α - ubar α) * maxwellianVelDensity A ubar v) =
      fun v ↦ v α * maxwellianVelDensity A ubar v - ubar α * maxwellianVelDensity A ubar v from
      funext fun _ ↦ by ring,
    integral_sub (integrable_coord_mul_maxwellianVelDensity hA ubar α)
      ((integrable_maxwellianVelDensity hA ubar).const_mul _),
    integral_const_mul, integral_maxwellianVelDensity hA ubar, mul_one] at hshift
  linarith

theorem integral_centered_sq_maxwellianVelDensity {A : ℝ} (hA : 0 < A) (ubar : Space3)
    (α β : Fin 3) :
    ∫ v : Space3, (v α - ubar α) * (v β - ubar β) * maxwellianVelDensity A ubar v =
      if α = β then 1 / (2 * A) else 0 := by
  rw [show (fun v : Space3 ↦ (v α - ubar α) * (v β - ubar β) * maxwellianVelDensity A ubar v) =
      fun v ↦ (v - ubar) α * (v - ubar) β * maxwellianVelDensity A 0 (v - ubar) from
      funext fun _ ↦ by simp [maxwellianVelDensity_def],
    integral_sub_right_eq_self (fun w ↦ w α * w β * maxwellianVelDensity A 0 w) ubar]
  by_cases hαβ : α = β
  · subst hαβ; simp only [↓reduceIte]
    rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.integral_comp']
    let g1 : ℝ → ℝ := fun x ↦ √(A / Real.pi) * Real.exp (-A * x ^ 2)
    have hsqrt : √(A / Real.pi) * √(Real.pi / A) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hA.le Real.pi_pos.le),
        show (A / Real.pi) * (Real.pi / A) = 1 from by field_simp [hA.ne', Real.pi_pos.ne'],
        Real.sqrt_one]
    have hg1_int : ∫ x : ℝ, g1 x = 1 := by
      rw [show (fun x : ℝ ↦ g1 x) = fun x ↦ √(A / Real.pi) * Real.exp (-A * x ^ 2) from rfl,
        integral_const_mul, integral_gaussian A, hsqrt]
    have hg1_sq : ∫ x : ℝ, x ^ 2 * g1 x = 1 / (2 * A) := by
      rw [show (fun x : ℝ ↦ x ^ 2 * g1 x) = fun x ↦ √(A / Real.pi) * (x ^ 2 * Real.exp (-A * x ^ 2))
        from funext fun _ ↦ by dsimp [g1]; ring, integral_const_mul,
        integral_sq_mul_exp_neg_mul_sq hA, ← mul_assoc, mul_comm (√(A / Real.pi)) _, mul_assoc,
        hsqrt, mul_one]
    have hprod : (fun y : Fin 3 → ℝ ↦
        (WithLp.toLp 2 y) α * (WithLp.toLp 2 y) α * maxwellianVelDensity A 0 (WithLp.toLp 2 y)) =
        fun y ↦ ∏ j : Fin 3, (if j = α then (y j) ^ 2 * g1 (y j) else g1 (y j)) := by
      ext y; rw [maxwellianVelDensity_zero_eq_prod hA.le (WithLp.toLp 2 y)]
      change y α * y α * ∏ j : Fin 3, g1 (y j) = _
      have hite : (∏ j ∈ Finset.univ.erase α,
          if j = α then (y j) ^ 2 * g1 (y j) else g1 (y j)) =
          ∏ j ∈ Finset.univ.erase α, g1 (y j) :=
        Finset.prod_congr rfl fun j hj ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ g1 (y j)) (Finset.mem_univ α),
        ← Finset.mul_prod_erase Finset.univ
          (fun j ↦ if j = α then (y j) ^ 2 * g1 (y j) else g1 (y j)) (Finset.mem_univ α), hite]
      simp only [↓reduceIte]; ring
    change ∫ y : Fin 3 → ℝ,
      (WithLp.toLp 2 y) α * (WithLp.toLp 2 y) α * maxwellianVelDensity A 0 (WithLp.toLp 2 y) = _
    rw [hprod, integral_fintype_prod_volume_eq_prod
      (f := fun j (x : ℝ) ↦ if j = α then x ^ 2 * g1 x else g1 x),
      ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ ∫ x : ℝ, if j = α then x ^ 2 * g1 x else g1 x) (Finset.mem_univ α)]
    simp only [↓reduceIte, hg1_sq]
    rw [Finset.prod_eq_one fun j hj ↦ by
      rw [show (fun x : ℝ ↦ if j = α then x ^ 2 * g1 x else g1 x) = g1 from
        funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj), hg1_int],
      mul_one]
  · simp only [hαβ, ↓reduceIte]
    exact integral_odd_reflect α fun ξ ↦ by
      simp [reflectCoord_apply, Ne.symm hαβ, maxwellianVelDensity_def]

theorem integral_coord_mul_coord_maxwellianVelDensity {A : ℝ} (hA : 0 < A) (ubar : Space3)
    (α β : Fin 3) :
    ∫ v : Space3, v α * v β * maxwellianVelDensity A ubar v =
      ubar α * ubar β + (if α = β then 1 / (2 * A) else 0) := by
  have hi2 := integrable_coord_mul_coord_maxwellianVelDensity hA ubar α β
  have hi1a := (integrable_coord_mul_maxwellianVelDensity hA ubar α).const_mul (ubar β)
  have hi1b := (integrable_coord_mul_maxwellianVelDensity hA ubar β).const_mul (ubar α)
  have hi0 := (integrable_maxwellianVelDensity hA ubar).const_mul (ubar α * ubar β)
  have hcent := integral_centered_sq_maxwellianVelDensity hA ubar α β
  rw [show (fun v : Space3 ↦ (v α - ubar α) * (v β - ubar β) * maxwellianVelDensity A ubar v) =
      fun v ↦ v α * v β * maxwellianVelDensity A ubar v +
        -(ubar β * (v α * maxwellianVelDensity A ubar v)) +
        -(ubar α * (v β * maxwellianVelDensity A ubar v)) +
        ubar α * ubar β * maxwellianVelDensity A ubar v from funext fun _ ↦ by ring,
    integral_add ((hi2.fun_add hi1a.fun_neg).fun_add hi1b.fun_neg) hi0,
    integral_add (hi2.fun_add hi1a.fun_neg) hi1b.fun_neg,
    integral_add hi2 hi1a.fun_neg, integral_neg, integral_neg,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_coord_mul_maxwellianVelDensity hA ubar α,
    integral_coord_mul_maxwellianVelDensity hA ubar β,
    integral_maxwellianVelDensity hA ubar] at hcent
  linarith

theorem integral_norm_sq_mul_maxwellianVelDensity {A : ℝ} (hA : 0 < A) (ubar : Space3) :
    ∫ v : Space3, (1 / 2 : ℝ) * ‖v‖ ^ 2 * maxwellianVelDensity A ubar v =
      (1 / 2 : ℝ) * ‖ubar‖ ^ 2 + 3 / (4 * A) := by
  rw [show (fun v : Space3 ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * maxwellianVelDensity A ubar v) =
      fun v ↦ (1 / 2 : ℝ) * ∑ α : Fin 3, (v α * v α * maxwellianVelDensity A ubar v) from
      funext fun v ↦ by
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]; ring,
    integral_const_mul,
    integral_finsetSum _ fun α _ ↦ integrable_coord_mul_coord_maxwellianVelDensity hA ubar α α]
  simp_rw [integral_coord_mul_coord_maxwellianVelDensity hA ubar]
  simp only [↓reduceIte, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show ∑ α : Fin 3, ubar α * ubar α = ‖ubar‖ ^ 2 by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]]
  ring

theorem integral_norm_sq_mul_coord_maxwellianVelDensity {A : ℝ} (hA : 0 < A) (ubar : Space3)
    (α : Fin 3) :
    ∫ v : Space3, (1 / 2 : ℝ) * ‖v‖ ^ 2 * v α * maxwellianVelDensity A ubar v =
      ((1 / 2 : ℝ) * ‖ubar‖ ^ 2 + 5 / (4 * A)) * ubar α := by
  rw [show (fun v : Space3 ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * v α * maxwellianVelDensity A ubar v) =
      fun v ↦ ((1 / 2 : ℝ) * ‖v - ubar‖ ^ 2 + ⟪v - ubar, ubar⟫_ℝ + (1 / 2 : ℝ) * ‖ubar‖ ^ 2) *
        ((v - ubar) α + ubar α) * maxwellianVelDensity A 0 (v - ubar) from funext fun v ↦ by
      have hnorm : ‖v‖ ^ 2 = ‖v - ubar‖ ^ 2 + 2 * ⟪v - ubar, ubar⟫_ℝ + ‖ubar‖ ^ 2 := by
        simpa [sub_add_cancel] using norm_add_sq_real (v - ubar) ubar
      have hvα : v α = (v - ubar) α + ubar α := by simp
      rw [hnorm, hvα, maxwellianVelDensity_def, maxwellianVelDensity_def, sub_zero]; ring,
    integral_sub_right_eq_self (fun w ↦
      ((1 / 2 : ℝ) * ‖w‖ ^ 2 + ⟪w, ubar⟫_ℝ + (1 / 2 : ℝ) * ‖ubar‖ ^ 2) *
        (w α + ubar α) * maxwellianVelDensity A 0 w) ubar]
  let fOdd : Space3 → ℝ := fun w ↦
    ((1 / 2 : ℝ) * ‖w‖ ^ 2 * w α + (1 / 2 : ℝ) * ‖ubar‖ ^ 2 * w α +
      ⟪w, ubar⟫_ℝ * ubar α) * maxwellianVelDensity A 0 w
  let fNorm : Space3 → ℝ := fun w ↦ ubar α * ((1 / 2 : ℝ) * ‖w‖ ^ 2 * maxwellianVelDensity A 0 w)
  let fCross : Space3 → ℝ := fun w ↦ ⟪w, ubar⟫_ℝ * w α * maxwellianVelDensity A 0 w
  let fConst : Space3 → ℝ := fun w ↦
    ((1 / 2 : ℝ) * ‖ubar‖ ^ 2 * ubar α) * maxwellianVelDensity A 0 w
  have hiOdd : Integrable fOdd := integrable_poly3_mul_maxwellianVelDensity hA 0 (by fun_prop)
    (C := 1 / 2 + (3 / 2 : ℝ) * ‖ubar‖ ^ 2) fun w ↦ by
      have h1 : |(1 / 2 : ℝ) * ‖w‖ ^ 2 * w α| ≤ (1 / 2 : ℝ) * (1 + ‖w‖ ^ 3) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (sq_nonneg _)]
        have hc := mul_le_mul_of_nonneg_left (abs_coord_le_norm w α) (sq_nonneg ‖w‖)
        nlinarith [show ‖w‖ ^ 2 * ‖w‖ = ‖w‖ ^ 3 by ring]
      have h2 : |(1 / 2 : ℝ) * ‖ubar‖ ^ 2 * w α| ≤ (1 / 2 : ℝ) * ‖ubar‖ ^ 2 * (1 + ‖w‖ ^ 3) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((abs_coord_le_norm w α).trans (norm_le_one_add_cube w))
          (by positivity)
      have h3 : |⟪w, ubar⟫_ℝ * ubar α| ≤ ‖ubar‖ ^ 2 * (1 + ‖w‖ ^ 3) := by
        rw [abs_mul]; have hin := mul_le_mul (abs_real_inner_le_norm w ubar)
          (abs_coord_le_norm ubar α) (abs_nonneg _) (by positivity)
        nlinarith [norm_le_one_add_cube w, sq_nonneg ‖ubar‖]
      linarith [abs_add_le ((1 / 2 : ℝ) * ‖w‖ ^ 2 * w α + (1 / 2 : ℝ) * ‖ubar‖ ^ 2 * w α)
        (⟪w, ubar⟫_ℝ * ubar α), abs_add_le ((1 / 2 : ℝ) * ‖w‖ ^ 2 * w α)
        ((1 / 2 : ℝ) * ‖ubar‖ ^ 2 * w α)]
  have hiNorm : Integrable fNorm :=
    ((integrable_norm_pow_mul_maxwellianVelDensity hA 0 2).const_mul
      (ubar α * (1 / 2 : ℝ))).congr (Eventually.of_forall fun _ ↦ by dsimp [fNorm]; ring)
  have hfCross : fCross = fun w ↦ ∑ β : Fin 3, ubar β * (w α * w β * maxwellianVelDensity A 0 w) :=
    funext fun w ↦ by
      dsimp [fCross]; rw [PiLp.inner_apply, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun β _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring
  have hiCross : Integrable fCross := hfCross ▸ integrable_finsetSum _ fun β _ ↦
    (integrable_coord_mul_coord_maxwellianVelDensity hA 0 α β).const_mul _
  have hiConst : Integrable fConst := (integrable_maxwellianVelDensity hA 0).const_mul _
  have h0_odd : ∫ w : Space3, fOdd w = 0 := integral_odd_neg fun w ↦ by
    dsimp [fOdd]; rw [norm_neg, inner_neg_left, maxwellianVelDensity_def, maxwellianVelDensity_def,
      sub_zero, sub_zero, norm_neg]; ring
  have h0_norm : ∫ w : Space3, fNorm w = ubar α * (3 / (4 * A)) := by
    dsimp only [fNorm]; rw [integral_const_mul, integral_norm_sq_mul_maxwellianVelDensity hA 0]
    norm_num
  have h0_cross : ∫ w : Space3, fCross w = ubar α / (2 * A) := by
    rw [hfCross, integral_finsetSum _ fun β _ ↦
      (integrable_coord_mul_coord_maxwellianVelDensity hA 0 α β).const_mul _]
    simp_rw [integral_const_mul, integral_coord_mul_coord_maxwellianVelDensity hA 0 α]
    simp [Finset.mem_univ, div_eq_mul_inv]
  have h0_const : ∫ w : Space3, fConst w = (1 / 2 : ℝ) * ‖ubar‖ ^ 2 * ubar α := by
    dsimp only [fConst]; rw [integral_const_mul, integral_maxwellianVelDensity hA 0, mul_one]
  rw [show (fun w : Space3 ↦ ((1 / 2 : ℝ) * ‖w‖ ^ 2 + ⟪w, ubar⟫_ℝ + (1 / 2 : ℝ) * ‖ubar‖ ^ 2) *
        (w α + ubar α) * maxwellianVelDensity A 0 w) =
      fun w ↦ fOdd w + fNorm w + fCross w + fConst w from funext fun _ ↦ by
      dsimp [fOdd, fNorm, fCross, fConst]; ring,
    integral_add ((hiOdd.fun_add hiNorm).fun_add hiCross) hiConst,
    integral_add (hiOdd.fun_add hiNorm) hiCross, integral_add hiOdd hiNorm,
    h0_odd, h0_norm, h0_cross, h0_const]; ring

/-- Off-diagonal $O(3)$-reflection vanishing for radial rank-2 tensor integrals. -/
theorem integral_coord_mul_radial_eq_zero {α β : Fin 3} (hαβ : α ≠ β) (H : ℝ → ℝ) :
    ∫ ξ : Space3, ξ α * ξ β * H ‖ξ‖ = 0 := by
  refine integral_odd_reflect α fun ξ ↦ ?_
  have hnorm : ‖reflectCoord α ξ‖ = ‖ξ‖ := (reflectCoord α).norm_map ξ
  rw [hnorm, reflectCoord_apply α α ξ, reflectCoord_apply α β ξ]
  simp only [↓reduceIte, hαβ.symm]; ring

/-- Diagonal $O(3)$-permutation isotropy for radial rank-2 tensor integrals. -/
theorem integral_coord_sq_mul_radial (α : Fin 3) {H : ℝ → ℝ}
    (hH : Integrable (fun ξ : Space3 ↦ ‖ξ‖ ^ 2 * H ‖ξ‖)) :
    ∫ ξ : Space3, (ξ α) ^ 2 * H ‖ξ‖ = (1 / 3 : ℝ) * ∫ ξ : Space3, ‖ξ‖ ^ 2 * H ‖ξ‖ := by
  have hi : ∀ γ : Fin 3, Integrable (fun ξ : Space3 ↦ (ξ γ) ^ 2 * H ‖ξ‖) := fun γ ↦ by
    have hdiv : (fun ξ : Space3 ↦ H ‖ξ‖) =ᵐ[volume] fun ξ ↦ (‖ξ‖ ^ 2 * H ‖ξ‖) * (‖ξ‖ ^ 2)⁻¹ := by
      filter_upwards [show ∀ᵐ ξ : Space3 ∂volume, ξ ≠ 0 from by rw [ae_iff]; simp] with ξ hξ
      field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)]
    have hmeas : AEStronglyMeasurable (fun ξ : Space3 ↦ H ‖ξ‖) volume := AEStronglyMeasurable.congr
      (hH.aestronglyMeasurable.mul ((continuous_norm.pow 2).measurable.inv.aestronglyMeasurable))
      hdiv.symm
    have hγm : AEStronglyMeasurable (fun ξ : Space3 ↦ (ξ γ) ^ 2 * H ‖ξ‖) volume :=
      ((continuous_pow 2).comp (continuous_space3_coord γ)).aestronglyMeasurable.mul hmeas
    refine hH.norm.mono' hγm (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ξ γ)),
      abs_of_nonneg (sq_nonneg ‖ξ‖)]
    have hsq : (ξ γ) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (ξ γ)) (abs_coord_le_norm ξ γ) 2
    exact mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
  have heq_perm : ∀ γ : Fin 3,
      ∫ ξ : Space3, (ξ γ) ^ 2 * H ‖ξ‖ = ∫ ξ : Space3, (ξ α) ^ 2 * H ‖ξ‖ := fun γ ↦ by
    have hcomp := (swapCoord γ α).measurePreserving.integral_comp'
      (f := (swapCoord γ α).toMeasurableEquiv) (fun ξ : Space3 ↦ (ξ α) ^ 2 * H ‖ξ‖)
    refine Eq.trans ?_ hcomp
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    have hc : (swapCoord γ α ξ) α = ξ γ := by change ξ (Equiv.swap γ α α) = ξ γ; simp
    simp only [LinearIsometryEquiv.coe_toMeasurableEquiv, (swapCoord γ α).norm_map, hc]
  have hsum : ∫ ξ : Space3, ‖ξ‖ ^ 2 * H ‖ξ‖ = 3 * ∫ ξ : Space3, (ξ α) ^ 2 * H ‖ξ‖ := by
    have heq : (fun ξ : Space3 ↦ ‖ξ‖ ^ 2 * H ‖ξ‖) = fun ξ ↦ ∑ γ : Fin 3, (ξ γ) ^ 2 * H ‖ξ‖ := by
      ext ξ; rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [heq, integral_finsetSum _ fun γ _ ↦ hi γ]; simp_rw [heq_perm]; simp
  linarith

/-- Specialization of $O(3)$ isotropy to `pairForceKernel Φ'`: the virial tensor
`-(1/2) ∫ ξ_α K_β(ξ) G(‖ξ‖) dξ` equals `-(1/6) δ_{αβ} ∫ ‖ξ‖ Φ'(‖ξ‖) G(‖ξ‖) dξ`. -/
theorem integral_virial_pairForceKernel {Φ' G : ℝ → ℝ}
    (hG : Integrable (fun ξ : Space3 ↦ ‖ξ‖ * Φ' ‖ξ‖ * G ‖ξ‖)) (α β : Fin 3) :
    -(1 / 2 : ℝ) * ∫ ξ : Space3, ξ α * pairForceKernel Φ' ξ β * G ‖ξ‖ =
      if α = β then -(1 / 6 : ℝ) * ∫ ξ : Space3, ‖ξ‖ * Φ' ‖ξ‖ * G ‖ξ‖ else 0 := by
  let H : ℝ → ℝ := fun r ↦ (Φ' r / r) * G r
  have heq : (fun ξ : Space3 ↦ ξ α * pairForceKernel Φ' ξ β * G ‖ξ‖) =
      fun ξ ↦ ξ α * ξ β * H ‖ξ‖ := by
    ext ξ; rw [pairForceKernel_def, PiLp.smul_apply, smul_eq_mul]; dsimp only [H]; ring
  have hnorm : (fun ξ : Space3 ↦ ‖ξ‖ ^ 2 * H ‖ξ‖) =
      fun ξ ↦ ‖ξ‖ * Φ' ‖ξ‖ * G ‖ξ‖ := by
    ext ξ; dsimp only [H]
    rcases eq_or_ne ‖ξ‖ 0 with hn | hn
    · simp [hn]
    · field_simp [hn]
  rw [heq]
  by_cases hαβ : α = β
  · subst hαβ; simp only [↓reduceIte]
    have hdiag := integral_coord_sq_mul_radial α (hnorm ▸ hG)
    simp_rw [← sq] at hdiag ⊢
    rw [hdiag, hnorm]
    ring
  · simp only [hαβ, ↓reduceIte, integral_coord_mul_radial_eq_zero hαβ H, mul_zero]

/-! ### 2. Gibbs Equilibrium Phase-Space Measure `(1.9)` and Macroscopic Expectations -/

/-- Gibbs equilibrium phase-space measure characterization `(1.9)` on `PhaseConfig` over an
admissible thermodynamic domain `Ω_dom` (`ρ₀ > 0`): `1`-body expectations factor through the
Maxwellian at velocity `u₀` and inverse temperature `A > 0`, `2`-body expectations through the
product Maxwellian times radial pair correlation `g₂`, and `(e₀, P_eq)` satisfy `(8.4)`–`(8.5)`.
-/
def IsGibbsPhaseMeasure (Φ Φ' : ℝ → ℝ) (P_eq : ℝ → Space3 → ℝ → ℝ)
    (ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig) (Ω_dom : ℝ × Space3 × ℝ → Prop) : Prop :=
  ∀ (ρ₀ : ℝ) (u₀ : Space3) (e₀ : ℝ), Ω_dom (ρ₀, u₀, e₀) →
    0 < ρ₀ ∧ IsProbabilityMeasure (ν_eq ρ₀ u₀ e₀) ∧
    (∀ᵐ ω ∂(ν_eq ρ₀ u₀ e₀), IsSpatiallyLocallyFinite ω) ∧
    ∃ (A : ℝ) (g₂ : ℝ → ℝ) (C_g : ℝ), 0 < A ∧ Continuous g₂ ∧ (∀ r, 0 ≤ g₂ r) ∧
      (∀ r, g₂ r ≤ C_g) ∧
      Integrable (fun ξ : Space3 ↦ Φ ‖ξ‖ * g₂ ‖ξ‖) ∧
      Integrable (fun ξ : Space3 ↦ ‖ξ‖ * Φ' ‖ξ‖ * g₂ ‖ξ‖) ∧
      (∀ (f₁ : Space3 × Space3 → ℝ) (R C : ℝ), 0 < R → 0 ≤ C → ContDiff ℝ 1 f₁ →
        (∀ q v, R ≤ ‖q‖ → f₁ (q, v) = 0) →
        (∀ q v, |f₁ (q, v)| ≤ C * (1 + ‖v‖ ^ 3)) →
        Integrable (oneBodyObs f₁) (ν_eq ρ₀ u₀ e₀) ∧
        ∫ ω, oneBodyObs f₁ ω ∂(ν_eq ρ₀ u₀ e₀) =
          ρ₀ * ∫ q : Space3, ∫ v : Space3, f₁ (q, v) * maxwellianVelDensity A u₀ v) ∧
      (∀ (f₂ : (Fin 2 → Space3 × Space3) → ℝ) (R C : ℝ), 0 < R → 0 ≤ C → ContDiff ℝ 1 f₂ →
        (∀ u : Fin 2 → Space3 × Space3, R ≤ ‖(u 0).1‖ ∨ R ≤ ‖(u 1).1‖ → f₂ u = 0) →
        (∀ u : Fin 2 → Space3 × Space3, |f₂ u| ≤ C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖)) →
        Integrable (twoBodyObs f₂) (ν_eq ρ₀ u₀ e₀) ∧
        ∫ ω, twoBodyObs f₂ ω ∂(ν_eq ρ₀ u₀ e₀) =
          (1 / 2 : ℝ) * ρ₀ ^ 2 * ∫ q₀ : Space3, ∫ q₁ : Space3, ∫ v₀ : Space3, ∫ v₁ : Space3,
            f₂ (pairTuple (q₀, v₀) (q₁, v₁)) * maxwellianVelDensity A u₀ v₀ *
              maxwellianVelDensity A u₀ v₁ * g₂ ‖q₀ - q₁‖) ∧
      e₀ = ρ₀ * ((1 / 2 : ℝ) * ‖u₀‖ ^ 2 + 3 / (4 * A)) +
        (1 / 2 : ℝ) * ρ₀ ^ 2 * ∫ ξ : Space3, Φ ‖ξ‖ * g₂ ‖ξ‖ ∧
      P_eq ρ₀ u₀ e₀ = ρ₀ / (2 * A) -
        (1 / 6 : ℝ) * ρ₀ ^ 2 * ∫ ξ : Space3, ‖ξ‖ * Φ' ‖ξ‖ * g₂ ‖ξ‖

@[simp, grind =]
theorem isGibbsPhaseMeasure_iff (Φ Φ' : ℝ → ℝ) (P_eq : ℝ → Space3 → ℝ → ℝ)
    (ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig) (Ω_dom : ℝ × Space3 × ℝ → Prop) :
    IsGibbsPhaseMeasure Φ Φ' P_eq ν_eq Ω_dom ↔
      ∀ (ρ₀ : ℝ) (u₀ : Space3) (e₀ : ℝ), Ω_dom (ρ₀, u₀, e₀) →
        0 < ρ₀ ∧ IsProbabilityMeasure (ν_eq ρ₀ u₀ e₀) ∧
        (∀ᵐ ω ∂(ν_eq ρ₀ u₀ e₀), IsSpatiallyLocallyFinite ω) ∧
        ∃ (A : ℝ) (g₂ : ℝ → ℝ) (C_g : ℝ), 0 < A ∧ Continuous g₂ ∧ (∀ r, 0 ≤ g₂ r) ∧
          (∀ r, g₂ r ≤ C_g) ∧
          Integrable (fun ξ : Space3 ↦ Φ ‖ξ‖ * g₂ ‖ξ‖) ∧
          Integrable (fun ξ : Space3 ↦ ‖ξ‖ * Φ' ‖ξ‖ * g₂ ‖ξ‖) ∧
          (∀ (f₁ : Space3 × Space3 → ℝ) (R C : ℝ), 0 < R → 0 ≤ C → ContDiff ℝ 1 f₁ →
            (∀ q v, R ≤ ‖q‖ → f₁ (q, v) = 0) →
            (∀ q v, |f₁ (q, v)| ≤ C * (1 + ‖v‖ ^ 3)) →
            Integrable (oneBodyObs f₁) (ν_eq ρ₀ u₀ e₀) ∧
            ∫ ω, oneBodyObs f₁ ω ∂(ν_eq ρ₀ u₀ e₀) =
              ρ₀ * ∫ q : Space3, ∫ v : Space3, f₁ (q, v) * maxwellianVelDensity A u₀ v) ∧
          (∀ (f₂ : (Fin 2 → Space3 × Space3) → ℝ) (R C : ℝ), 0 < R → 0 ≤ C → ContDiff ℝ 1 f₂ →
            (∀ u : Fin 2 → Space3 × Space3, R ≤ ‖(u 0).1‖ ∨ R ≤ ‖(u 1).1‖ → f₂ u = 0) →
            (∀ u : Fin 2 → Space3 × Space3, |f₂ u| ≤ C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖)) →
            Integrable (twoBodyObs f₂) (ν_eq ρ₀ u₀ e₀) ∧
            ∫ ω, twoBodyObs f₂ ω ∂(ν_eq ρ₀ u₀ e₀) =
              (1 / 2 : ℝ) * ρ₀ ^ 2 * ∫ q₀ : Space3, ∫ q₁ : Space3, ∫ v₀ : Space3, ∫ v₁ : Space3,
                f₂ (pairTuple (q₀, v₀) (q₁, v₁)) * maxwellianVelDensity A u₀ v₀ *
                  maxwellianVelDensity A u₀ v₁ * g₂ ‖q₀ - q₁‖) ∧
          e₀ = ρ₀ * ((1 / 2 : ℝ) * ‖u₀‖ ^ 2 + 3 / (4 * A)) +
            (1 / 2 : ℝ) * ρ₀ ^ 2 * ∫ ξ : Space3, Φ ‖ξ‖ * g₂ ‖ξ‖ ∧
          P_eq ρ₀ u₀ e₀ = ρ₀ / (2 * A) -
            (1 / 6 : ℝ) * ρ₀ ^ 2 * ∫ ξ : Space3, ‖ξ‖ * Φ' ‖ξ‖ * g₂ ‖ξ‖ := by rfl

private lemma contDiff_pairForceKernel' {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) : ContDiff ℝ 1 (pairForceKernel Φ') := by
  have heq : pairForceKernel Φ' = fun ξ : Space3 ↦ WithLp.toLp 2 fun α : Fin 3 ↦
      fderiv ℝ (fun y : Space3 ↦ Φ ‖y‖) ξ (EuclideanSpace.single α 1) := by
    ext ξ α; dsimp only
    rw [(hasFDerivAt_radialPairPotential hΦ ξ).fderiv, innerSL_apply_apply,
      EuclideanSpace.inner_single_right]; simp
  rw [heq]
  refine (PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 ↦ ℝ) (n := 1)).comp
    (contDiff_pi.mpr fun α ↦ ?_)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α (1 : ℝ))).contDiff.comp
    ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.2.fderiv_right (m := 1) (by norm_num))

private lemma pairForceKernel_eq_zero_of_le' {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {ξ : Space3} (hξ : R₀ ≤ ‖ξ‖) :
    pairForceKernel Φ' ξ = 0 := by
  rw [pairForceKernel_def, ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 ‖ξ‖ hξ).2,
    zero_div, zero_smul]

private lemma exists_radius_zero_outside' {E F : Type*} [NormedAddCommGroup E]
    [Zero F] {φ : E → F} (hφc : HasCompactSupport φ) :
    ∃ R > 0, ∀ x : E, R ≤ ‖x‖ → φ x = 0 := by
  obtain ⟨R₀, hR₀⟩ := hφc.isBounded.subset_ball (0 : E)
  refine ⟨max 1 R₀, by positivity, fun x hx ↦ ?_⟩
  by_contra hne
  have hmem := hR₀ (subset_tsupport φ hne)
  rw [Metric.mem_ball, dist_zero_right] at hmem; linarith [le_max_right (1 : ℝ) R₀]

private lemma exists_sup_norm_bound_of_compact {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [NormedAddCommGroup F] {f : E → F} (hf : Continuous f)
    {R : ℝ} (hsupp : ∀ x : E, R ≤ ‖x‖ → f x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖f x‖ ≤ C := by
  rcases le_total R 0 with hR | hR
  · exact ⟨0, le_rfl, fun x ↦ by rw [hsupp x (hR.trans (norm_nonneg x)), norm_zero]⟩
  · obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hR⟩ hf.norm.continuousOn
    refine ⟨‖f x₀‖, norm_nonneg _, fun x ↦ ?_⟩
    by_cases hx : ‖x‖ ≤ R
    · exact hx₀ (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx))
    · push Not at hx; rw [hsupp x hx.le, norm_zero]; exact norm_nonneg _

private lemma exists_sup_bound_of_compact {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {f : E → ℝ} (hf : Continuous f) {R : ℝ}
    (hsupp : ∀ x : E, R ≤ ‖x‖ → f x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C := by
  simpa only [Real.norm_eq_abs] using exists_sup_norm_bound_of_compact hf hsupp

private lemma integral_neg_bump {χ : Space3 → ℝ} (hχ_int : ∫ q : Space3, χ q = 1) :
    ∫ q : Space3, χ (-q) = 1 := by rw [integral_neg_eq_self χ volume, hχ_int]

private lemma contDiff_space3_coord (α : Fin 3) : ContDiff ℝ 1 (fun v : Space3 ↦ v α) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) α).contDiff

private lemma contDiff_pair_fst (i : Fin 2) :
    ContDiff ℝ 1 (fun u : Fin 2 → Space3 × Space3 ↦ (u i).1) :=
  (ContinuousLinearMap.fst ℝ Space3 Space3).contDiff.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3 × Space3) i).contDiff)

private lemma contDiff_pair_snd (i : Fin 2) :
    ContDiff ℝ 1 (fun u : Fin 2 → Space3 × Space3 ↦ (u i).2) :=
  (ContinuousLinearMap.snd ℝ Space3 Space3).contDiff.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3 × Space3) i).contDiff)

private lemma support_bump_pair {Rχ R₀ : ℝ} {χ : Space3 → ℝ}
    (hχ_supp : ∀ x : Space3, Rχ ≤ ‖x‖ → χ x = 0) {q₀ q₁ : Space3}
    (hd : ‖q₀ - q₁‖ < R₀) (hq : Rχ + R₀ ≤ ‖q₀‖ ∨ Rχ + R₀ ≤ ‖q₁‖) : χ (-q₀) = 0 := by
  refine hχ_supp _ ?_; rw [norm_neg]
  rcases hq with h0 | h1
  · linarith [norm_nonneg (q₀ - q₁)]
  · have ht := norm_add_le q₀ (q₁ - q₀); rw [add_sub_cancel, norm_sub_rev] at ht; linarith

private lemma gibbs_oneBody_bump_vel {ν : Measure PhaseConfig} {ρ₀ A : ℝ} {u₀ : Space3}
    (h1 : ∀ (f₁ : Space3 × Space3 → ℝ) (R C : ℝ), 0 < R → 0 ≤ C → ContDiff ℝ 1 f₁ →
      (∀ q v, R ≤ ‖q‖ → f₁ (q, v) = 0) → (∀ q v, |f₁ (q, v)| ≤ C * (1 + ‖v‖ ^ 3)) →
      Integrable (oneBodyObs f₁) ν ∧
        ∫ ω, oneBodyObs f₁ ω ∂ν =
          ρ₀ * ∫ q : Space3, ∫ v : Space3, f₁ (q, v) * maxwellianVelDensity A u₀ v)
    {χ ψ : Space3 → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχ_int : ∫ q : Space3, χ q = 1) (hψ : ContDiff ℝ 1 ψ) {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hψ_bd : ∀ v : Space3, |ψ v| ≤ Cv * (1 + ‖v‖ ^ 3)) :
    Integrable (oneBodyObs (fun p ↦ χ (-p.1) * ψ p.2)) ν ∧
      ∫ ω, oneBodyObs (fun p ↦ χ (-p.1) * ψ p.2) ω ∂ν =
        ρ₀ * ∫ v : Space3, ψ v * maxwellianVelDensity A u₀ v := by
  obtain ⟨Rχ, hRχ, hχ_supp⟩ := exists_radius_zero_outside' hχc
  obtain ⟨Cχ, hCχ, hχ_bd⟩ := exists_sup_bound_of_compact hχ.continuous hχ_supp
  have h1r := h1 (fun p ↦ χ (-p.1) * ψ p.2) Rχ (Cχ * Cv) hRχ (mul_nonneg hCχ hCv)
    ((hχ.comp contDiff_fst.neg).mul (hψ.comp contDiff_snd))
    (fun q _ hq ↦ by rw [hχ_supp (-q) (by simpa [norm_neg] using hq), zero_mul])
    fun q v ↦ by rw [abs_mul, mul_assoc]; exact mul_le_mul (hχ_bd (-q)) (hψ_bd v) (abs_nonneg _) hCχ
  refine ⟨h1r.1, h1r.2.trans ?_⟩
  simp_rw [show ∀ q : Space3, ∫ v : Space3, χ (-q) * ψ v * maxwellianVelDensity A u₀ v =
      χ (-q) * ∫ v : Space3, ψ v * maxwellianVelDensity A u₀ v from fun q ↦ by
    rw [show (fun v ↦ χ (-q) * ψ v * maxwellianVelDensity A u₀ v) =
        fun v ↦ χ (-q) * (ψ v * maxwellianVelDensity A u₀ v) from funext fun _ ↦ by ring,
      integral_const_mul], integral_mul_const, integral_neg_bump hχ_int, one_mul]

private lemma gibbs_twoBody_bump_vel0 {ν : Measure PhaseConfig} {ρ₀ A : ℝ} {u₀ : Space3}
    (hA : 0 < A) {g₂ : ℝ → ℝ}
    (h2 : ∀ (f₂ : (Fin 2 → Space3 × Space3) → ℝ) (R C : ℝ), 0 < R → 0 ≤ C → ContDiff ℝ 1 f₂ →
      (∀ u : Fin 2 → Space3 × Space3, R ≤ ‖(u 0).1‖ ∨ R ≤ ‖(u 1).1‖ → f₂ u = 0) →
      (∀ u : Fin 2 → Space3 × Space3, |f₂ u| ≤ C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖)) →
      Integrable (twoBodyObs f₂) ν ∧
        ∫ ω, twoBodyObs f₂ ω ∂ν =
          (1 / 2 : ℝ) * ρ₀ ^ 2 * ∫ q₀ : Space3, ∫ q₁ : Space3, ∫ v₀ : Space3, ∫ v₁ : Space3,
            f₂ (pairTuple (q₀, v₀) (q₁, v₁)) * maxwellianVelDensity A u₀ v₀ *
              maxwellianVelDensity A u₀ v₁ * g₂ ‖q₀ - q₁‖)
    {χ ψ K : Space3 → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχ_int : ∫ q : Space3, χ q = 1) (hψ : ContDiff ℝ 1 ψ)
    (hψ_bd : ∀ v : Space3, |ψ v| ≤ 1 + ‖v‖) (hK : ContDiff ℝ 1 K) {R₀ CK : ℝ} (hR₀ : 0 < R₀)
    (hCK : 0 ≤ CK) (hK_supp : ∀ ξ : Space3, R₀ ≤ ‖ξ‖ → K ξ = 0)
    (hK_bd : ∀ ξ : Space3, |K ξ| ≤ CK) :
    Integrable (twoBodyObs (fun u ↦ χ (-(u 0).1) * ψ (u 0).2 * K ((u 0).1 - (u 1).1))) ν ∧
      ∫ ω, twoBodyObs (fun u ↦ χ (-(u 0).1) * ψ (u 0).2 * K ((u 0).1 - (u 1).1)) ω ∂ν =
        (1 / 2 : ℝ) * ρ₀ ^ 2 * (∫ v : Space3, ψ v * maxwellianVelDensity A u₀ v) *
          ∫ ξ : Space3, K ξ * g₂ ‖ξ‖ := by
  obtain ⟨Rχ, hRχ, hχ_supp⟩ := exists_radius_zero_outside' hχc
  obtain ⟨Cχ, hCχ, hχ_bd⟩ := exists_sup_bound_of_compact hχ.continuous hχ_supp
  let f₂ : (Fin 2 → Space3 × Space3) → ℝ := fun u ↦
    χ (-(u 0).1) * ψ (u 0).2 * K ((u 0).1 - (u 1).1)
  have h2r := h2 f₂ (Rχ + R₀) (Cχ * CK) (by positivity) (mul_nonneg hCχ hCK)
    (((hχ.comp (contDiff_pair_fst 0).neg).mul (hψ.comp (contDiff_pair_snd 0))).mul
      (hK.comp ((contDiff_pair_fst 0).sub (contDiff_pair_fst 1))))
    (fun u hu ↦ by
      dsimp only [f₂]; by_cases hd : R₀ ≤ ‖(u 0).1 - (u 1).1‖
      · rw [hK_supp _ hd, mul_zero]
      · push Not at hd; rw [support_bump_pair hχ_supp hd hu, zero_mul, zero_mul])
    fun u ↦ by
      dsimp only [f₂]; rw [abs_mul, abs_mul]
      have hψu : |ψ (u 0).2| ≤ 1 + ‖(u 0).2‖ + ‖(u 1).2‖ :=
        (hψ_bd _).trans (by linarith [norm_nonneg (u 1).2])
      calc |χ (-(u 0).1)| * |ψ (u 0).2| * |K ((u 0).1 - (u 1).1)|
          ≤ Cχ * (1 + ‖(u 0).2‖ + ‖(u 1).2‖) * CK :=
            mul_le_mul (mul_le_mul (hχ_bd (-(u 0).1)) hψu (abs_nonneg _) hCχ)
              (hK_bd ((u 0).1 - (u 1).1)) (abs_nonneg _) (mul_nonneg hCχ (by positivity))
        _ = (Cχ * CK) * (1 + ‖(u 0).2‖ + ‖(u 1).2‖) := by ring
  refine ⟨h2r.1, h2r.2.trans ?_⟩
  simp_rw [show ∀ q₀ q₁ v₀ : Space3, ∫ v₁ : Space3,
      f₂ (pairTuple (q₀, v₀) (q₁, v₁)) * maxwellianVelDensity A u₀ v₀ *
        maxwellianVelDensity A u₀ v₁ * g₂ ‖q₀ - q₁‖ =
      (χ (-q₀) * K (q₀ - q₁) * g₂ ‖q₀ - q₁‖) * (ψ v₀ * maxwellianVelDensity A u₀ v₀) from
    fun q₀ q₁ v₀ ↦ by
      rw [show (fun v₁ ↦ f₂ (pairTuple (q₀, v₀) (q₁, v₁)) * maxwellianVelDensity A u₀ v₀ *
            maxwellianVelDensity A u₀ v₁ * g₂ ‖q₀ - q₁‖) =
          fun v₁ ↦ (χ (-q₀) * K (q₀ - q₁) * g₂ ‖q₀ - q₁‖ * (ψ v₀ * maxwellianVelDensity A u₀ v₀)) *
            maxwellianVelDensity A u₀ v₁ from funext fun _ ↦ by
            dsimp [f₂]; simp only [pairTuple_zero, pairTuple_one]; ring,
        integral_const_mul, integral_maxwellianVelDensity hA u₀, mul_one],
    integral_const_mul,
    show ∀ q₀ : Space3, ∫ q₁ : Space3, (χ (-q₀) * K (q₀ - q₁) * g₂ ‖q₀ - q₁‖) *
        ∫ v₀ : Space3, ψ v₀ * maxwellianVelDensity A u₀ v₀ =
      χ (-q₀) * ((∫ v₀ : Space3, ψ v₀ * maxwellianVelDensity A u₀ v₀) *
        ∫ ξ : Space3, K ξ * g₂ ‖ξ‖) from fun q₀ ↦ by
      rw [integral_mul_const, show (fun q₁ : Space3 ↦ χ (-q₀) * K (q₀ - q₁) * g₂ ‖q₀ - q₁‖) =
          fun q₁ ↦ χ (-q₀) * (K (q₀ - q₁) * g₂ ‖q₀ - q₁‖) from funext fun _ ↦ by ring,
        integral_const_mul, integral_sub_left_eq_self (fun ξ ↦ K ξ * g₂ ‖ξ‖) volume q₀]; ring,
    integral_mul_const, integral_neg_bump hχ_int, one_mul]; ring

private lemma potential_sup_bound {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) :
    ∃ CΦ ≥ 0, ∀ ξ : Space3, |Φ ‖ξ‖| ≤ CΦ :=
  exists_sup_bound_of_compact (isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.2.continuous
    fun ξ hξ ↦ ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 ‖ξ‖ hξ).1

private lemma pairForceKernel_sup_bound {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) :
    ∃ CK ≥ 0, ∀ ξ : Space3, ‖pairForceKernel Φ' ξ‖ ≤ CK :=
  exists_sup_norm_bound_of_compact (contDiff_pairForceKernel' hΦ).continuous
    fun _ hξ ↦ pairForceKernel_eq_zero_of_le' hΦ hξ

theorem gibbs_mass_expectation {Φ Φ' : ℝ → ℝ} {P_eq : ℝ → Space3 → ℝ → ℝ}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig} {Ω_dom : ℝ × Space3 × ℝ → Prop}
    (hGibbs : IsGibbsPhaseMeasure Φ Φ' P_eq ν_eq Ω_dom) {ρ₀ : ℝ} {u₀ : Space3} {e₀ : ℝ}
    (hΩ : Ω_dom (ρ₀, u₀, e₀)) {χ : Space3 → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) (hχ_int : ∫ q : Space3, χ q = 1) :
    ∫ ω, oneBodyObs (fun p ↦ χ (-p.1)) ω ∂(ν_eq ρ₀ u₀ e₀) = ρ₀ := by
  obtain ⟨_, _, _, A, _, _, hA, _, _, _, _, _, h1, _, _, _⟩ :=
    (isGibbsPhaseMeasure_iff Φ Φ' P_eq ν_eq Ω_dom).mp hGibbs ρ₀ u₀ e₀ hΩ
  simpa only [mul_one, one_mul, integral_maxwellianVelDensity hA u₀] using
    (gibbs_oneBody_bump_vel h1 hχ hχc hχ_int (ψ := fun _ ↦ (1 : ℝ)) contDiff_const zero_le_one
      fun v ↦ by rw [abs_one, one_mul]; linarith [pow_nonneg (norm_nonneg v) 3]).2

theorem gibbs_momentum_expectation {Φ Φ' : ℝ → ℝ} {P_eq : ℝ → Space3 → ℝ → ℝ}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig} {Ω_dom : ℝ × Space3 × ℝ → Prop}
    (hGibbs : IsGibbsPhaseMeasure Φ Φ' P_eq ν_eq Ω_dom) {ρ₀ : ℝ} {u₀ : Space3} {e₀ : ℝ}
    (hΩ : Ω_dom (ρ₀, u₀, e₀)) {χ : Space3 → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) (hχ_int : ∫ q : Space3, χ q = 1) (β : Fin 3) :
    ∫ ω, oneBodyObs (fun p ↦ χ (-p.1) * p.2 β) ω ∂(ν_eq ρ₀ u₀ e₀) = ρ₀ * u₀ β := by
  obtain ⟨_, _, _, A, _, _, hA, _, _, _, _, _, h1, _, _, _⟩ :=
    (isGibbsPhaseMeasure_iff Φ Φ' P_eq ν_eq Ω_dom).mp hGibbs ρ₀ u₀ e₀ hΩ
  have hr := (gibbs_oneBody_bump_vel h1 hχ hχc hχ_int (ψ := fun v ↦ v β)
    (contDiff_space3_coord β) zero_le_one fun v ↦ by
      rw [one_mul]; exact (abs_coord_le_norm v β).trans (norm_le_one_add_cube v)).2
  rwa [integral_coord_mul_maxwellianVelDensity hA u₀ β] at hr

theorem gibbs_stress_expectation {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {P_eq : ℝ → Space3 → ℝ → ℝ}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig} {Ω_dom : ℝ × Space3 × ℝ → Prop}
    (hGibbs : IsGibbsPhaseMeasure Φ Φ' P_eq ν_eq Ω_dom) {ρ₀ : ℝ} {u₀ : Space3} {e₀ : ℝ}
    (hΩ : Ω_dom (ρ₀, u₀, e₀)) {χ : Space3 → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) (hχ_int : ∫ q : Space3, χ q = 1) (α β : Fin 3) :
    ∫ ω, (oneBodyObs (fun p ↦ χ (-p.1) * (p.2 α * p.2 β)) ω -
      twoBodyObs (fun u ↦ χ (-(u 0).1) * ((u 0).1 α - (u 1).1 α) *
        pairForceKernel Φ' ((u 0).1 - (u 1).1) β) ω) ∂(ν_eq ρ₀ u₀ e₀) =
      ρ₀ * u₀ α * u₀ β + (if α = β then P_eq ρ₀ u₀ e₀ else 0) := by
  obtain ⟨_, _, _, A, g₂, _, hA, _, _, _, _, hΦ'g, h1, h2, _, hPeq⟩ :=
    (isGibbsPhaseMeasure_iff Φ Φ' P_eq ν_eq Ω_dom).mp hGibbs ρ₀ u₀ e₀ hΩ
  have h1r := gibbs_oneBody_bump_vel h1 hχ hχc hχ_int (ψ := fun v ↦ v α * v β)
    ((contDiff_space3_coord α).mul (contDiff_space3_coord β)) zero_le_one fun v ↦ by
      rw [one_mul, abs_mul]
      exact (mul_le_mul (abs_coord_le_norm v α) (abs_coord_le_norm v β) (abs_nonneg _)
        (norm_nonneg _)).trans (by simpa [sq] using norm_sq_le_one_add_cube v)
  have hK_c := contDiff_pairForceKernel' hΦ
  have hR₀ := (isFiniteRangeSmoothPotential_iff.mp hΦ).1
  obtain ⟨CK, hCK, hK_bd⟩ := pairForceKernel_sup_bound hΦ
  let K : Space3 → ℝ := fun ξ ↦ ξ α * pairForceKernel Φ' ξ β
  have h2r := gibbs_twoBody_bump_vel0 hA h2 hχ hχc hχ_int (ψ := fun _ ↦ (1 : ℝ)) contDiff_const
    (fun v : Space3 ↦ by rw [abs_one]; linarith [norm_nonneg v]) (K := K)
    ((contDiff_space3_coord α).mul ((contDiff_space3_coord β).comp hK_c)) hR₀
    (mul_nonneg hR₀.le hCK) (fun ξ hξ ↦ by
      dsimp only [K]; rw [pairForceKernel_eq_zero_of_le' hΦ hξ, PiLp.zero_apply, mul_zero])
    fun ξ ↦ by
      dsimp only [K]; by_cases hd : R₀ ≤ ‖ξ‖
      · rw [pairForceKernel_eq_zero_of_le' hΦ hd, PiLp.zero_apply, mul_zero, abs_zero]
        exact mul_nonneg hR₀.le hCK
      · push Not at hd; rw [abs_mul]
        exact mul_le_mul ((abs_coord_le_norm ξ α).trans hd.le)
          ((abs_coord_le_norm _ β).trans (hK_bd ξ)) (abs_nonneg _) hR₀.le
  rw [show twoBodyObs (fun u ↦ χ (-(u 0).1) * ((u 0).1 α - (u 1).1 α) *
        pairForceKernel Φ' ((u 0).1 - (u 1).1) β) =
      twoBodyObs (fun u ↦ χ (-(u 0).1) * 1 * K ((u 0).1 - (u 1).1)) from by
        ext ω; simp only [twoBodyObs_def, K, PiLp.sub_apply, mul_one, mul_assoc],
    integral_sub h1r.1 h2r.1, h1r.2, h2r.2,
    integral_coord_mul_coord_maxwellianVelDensity hA u₀ α β]
  simp only [one_mul, integral_maxwellianVelDensity hA u₀, mul_one]
  have hvir := integral_virial_pairForceKernel hΦ'g α β
  dsimp only [K]
  rw [show ρ₀ * (u₀ α * u₀ β + (if α = β then 1 / (2 * A) else 0)) -
        (1 / 2 : ℝ) * ρ₀ ^ 2 * ∫ ξ : Space3, ξ α * pairForceKernel Φ' ξ β * g₂ ‖ξ‖ =
      ρ₀ * u₀ α * u₀ β + (if α = β then ρ₀ / (2 * A) else 0) +
        ρ₀ ^ 2 * (-(1 / 2 : ℝ) * ∫ ξ : Space3, ξ α * pairForceKernel Φ' ξ β * g₂ ‖ξ‖) from by
      split_ifs <;> ring, hvir, hPeq]
  split_ifs <;> ring

theorem gibbs_energy_expectation {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {P_eq : ℝ → Space3 → ℝ → ℝ}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig} {Ω_dom : ℝ × Space3 × ℝ → Prop}
    (hGibbs : IsGibbsPhaseMeasure Φ Φ' P_eq ν_eq Ω_dom) {ρ₀ : ℝ} {u₀ : Space3} {e₀ : ℝ}
    (hΩ : Ω_dom (ρ₀, u₀, e₀)) {χ : Space3 → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) (hχ_int : ∫ q : Space3, χ q = 1) :
    ∫ ω, (oneBodyObs (fun p ↦ (1 / 2 : ℝ) * χ (-p.1) * ‖p.2‖ ^ 2) ω +
      twoBodyObs (fun u ↦ χ (-(u 0).1) * Φ ‖(u 0).1 - (u 1).1‖) ω) ∂(ν_eq ρ₀ u₀ e₀) = e₀ := by
  obtain ⟨_, _, _, A, _, _, hA, _, _, _, _, _, h1, h2, he₀, _⟩ :=
    (isGibbsPhaseMeasure_iff Φ Φ' P_eq ν_eq Ω_dom).mp hGibbs ρ₀ u₀ e₀ hΩ
  have h1r := gibbs_oneBody_bump_vel h1 hχ hχc hχ_int (ψ := fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2)
    (Cv := 1 / 2) (contDiff_const.mul (contDiff_norm_sq ℝ)) (by norm_num) fun v ↦ by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (norm_sq_le_one_add_cube v) (by norm_num)
  have hR₀ := (isFiniteRangeSmoothPotential_iff.mp hΦ).1
  have hΦ_c := (isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.2
  obtain ⟨CΦ, hCΦ, hΦ_bd⟩ := potential_sup_bound hΦ
  have h2r := gibbs_twoBody_bump_vel0 hA h2 hχ hχc hχ_int (ψ := fun _ ↦ (1 : ℝ)) contDiff_const
    (fun v : Space3 ↦ by rw [abs_one]; linarith [norm_nonneg v]) (hΦ_c.of_le (by norm_num)) hR₀ hCΦ
    (fun ξ hξ ↦ ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hξ).1) hΦ_bd
  rw [show oneBodyObs (fun p ↦ (1 / 2 : ℝ) * χ (-p.1) * ‖p.2‖ ^ 2) =
      oneBodyObs (fun p ↦ χ (-p.1) * ((1 / 2 : ℝ) * ‖p.2‖ ^ 2)) from by
        ext ω; simp only [oneBodyObs_def]; congr 1; ext p; ring,
    show twoBodyObs (fun u ↦ χ (-(u 0).1) * Φ ‖(u 0).1 - (u 1).1‖) =
      twoBodyObs (fun u ↦ χ (-(u 0).1) * 1 * Φ ‖(u 0).1 - (u 1).1‖) from by
        ext ω; simp only [twoBodyObs_def, mul_one],
    integral_add h1r.1 h2r.1, h1r.2, h2r.2, integral_norm_sq_mul_maxwellianVelDensity hA u₀,
    show ∫ v : Space3, (1 : ℝ) * maxwellianVelDensity A u₀ v = 1 by
      simpa using integral_maxwellianVelDensity hA u₀, mul_one, he₀]

private lemma integrable_coord_mul_pairForceKernel {Φ' : ℝ → ℝ} {g₂ : ℝ → ℝ}
    (hΦ'g : Integrable (fun ξ : Space3 ↦ ‖ξ‖ * Φ' ‖ξ‖ * g₂ ‖ξ‖)) (α γ : Fin 3) :
    Integrable (fun ξ : Space3 ↦ ξ α * pairForceKernel Φ' ξ γ * g₂ ‖ξ‖) := by
  refine hΦ'g.norm.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
  · have hdiv : (fun ξ : Space3 ↦ Φ' ‖ξ‖ * g₂ ‖ξ‖) =ᵐ[volume]
        fun ξ ↦ (‖ξ‖ * Φ' ‖ξ‖ * g₂ ‖ξ‖) * ‖ξ‖⁻¹ := by
      filter_upwards [show ∀ᵐ ξ : Space3 ∂volume, ξ ≠ 0 from by rw [ae_iff]; simp] with ξ hξ
      field_simp [norm_ne_zero_iff.mpr hξ]
    rw [show (fun ξ : Space3 ↦ ξ α * pairForceKernel Φ' ξ γ * g₂ ‖ξ‖) =
        fun ξ ↦ (ξ α * ξ γ * ‖ξ‖⁻¹) * (Φ' ‖ξ‖ * g₂ ‖ξ‖) from funext fun ξ ↦ by
          rw [pairForceKernel_def, PiLp.smul_apply, smul_eq_mul]; ring]
    exact (((((continuous_space3_coord α).mul (continuous_space3_coord γ)).aestronglyMeasurable
      ).mul continuous_norm.measurable.inv.aestronglyMeasurable)).mul
      (AEStronglyMeasurable.congr (hΦ'g.aestronglyMeasurable.mul
        continuous_norm.measurable.inv.aestronglyMeasurable) hdiv.symm)
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, pairForceKernel_def, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_ne ‖ξ‖ 0 with hn | hn
    · simp [hn]
    · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr fun h0 ↦ hn (by simp [h0])
      rw [show |ξ α * ((Φ' ‖ξ‖ / ‖ξ‖) * ξ γ) * g₂ ‖ξ‖| =
          (|ξ α| * |ξ γ| / ‖ξ‖) * |Φ' ‖ξ‖ * g₂ ‖ξ‖| by
        rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hpos, abs_mul]; ring]
      calc (|ξ α| * |ξ γ| / ‖ξ‖) * |Φ' ‖ξ‖ * g₂ ‖ξ‖| ≤ ‖ξ‖ * |Φ' ‖ξ‖ * g₂ ‖ξ‖| :=
            mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mpr
              (mul_le_mul (abs_coord_le_norm ξ α) (abs_coord_le_norm ξ γ) (abs_nonneg _)
                (norm_nonneg _))) (abs_nonneg _)
        _ = |‖ξ‖ * Φ' ‖ξ‖ * g₂ ‖ξ‖| := by
            conv_rhs => rw [mul_assoc ‖ξ‖, abs_mul, abs_of_nonneg (norm_nonneg ξ)]

private lemma integral_inner_add_maxwellian {A : ℝ} (hA : 0 < A) (u₀ K : Space3) :
    ∫ v₀ : Space3, (∫ v₁ : Space3, ⟪v₀ + v₁, K⟫_ℝ *
      maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁) =
      ∑ γ : Fin 3, 2 * u₀ γ * K γ := by
  have h1 : ∀ v₀ : Space3, ∫ v₁ : Space3, ⟪v₀ + v₁, K⟫_ℝ *
      maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁ =
      maxwellianVelDensity A u₀ v₀ * ∑ γ : Fin 3, K γ * (v₀ γ + u₀ γ) := fun v₀ ↦ by
    have hi : ∀ γ : Fin 3, Integrable fun v₁ : Space3 ↦ (maxwellianVelDensity A u₀ v₀ * K γ) *
        (v₀ γ * maxwellianVelDensity A u₀ v₁ + v₁ γ * maxwellianVelDensity A u₀ v₁) := fun γ ↦
      (((integrable_maxwellianVelDensity hA u₀).const_mul _).add
        (integrable_coord_mul_maxwellianVelDensity hA u₀ γ)).const_mul _
    rw [show (fun v₁ : Space3 ↦ ⟪v₀ + v₁, K⟫_ℝ * maxwellianVelDensity A u₀ v₀ *
          maxwellianVelDensity A u₀ v₁) = fun v₁ ↦ ∑ γ : Fin 3,
          (maxwellianVelDensity A u₀ v₀ * K γ) *
            (v₀ γ * maxwellianVelDensity A u₀ v₁ + v₁ γ * maxwellianVelDensity A u₀ v₁) from by
          ext v₁; rw [PiLp.inner_apply, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun γ _ ↦ by
            simp only [RCLike.inner_apply, conj_trivial, PiLp.add_apply]; ring,
      integral_finsetSum _ fun γ _ ↦ hi γ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [integral_const_mul, integral_add ((integrable_maxwellianVelDensity hA u₀).const_mul _)
        (integrable_coord_mul_maxwellianVelDensity hA u₀ γ), integral_const_mul,
      integral_maxwellianVelDensity hA u₀, integral_coord_mul_maxwellianVelDensity hA u₀ γ,
      mul_one]; ring
  simp_rw [h1]
  have hi0 : ∀ γ : Fin 3, Integrable fun v₀ : Space3 ↦ K γ * (v₀ γ * maxwellianVelDensity A u₀ v₀ +
      u₀ γ * maxwellianVelDensity A u₀ v₀) := fun γ ↦
    ((integrable_coord_mul_maxwellianVelDensity hA u₀ γ).add
      ((integrable_maxwellianVelDensity hA u₀).const_mul _)).const_mul _
  rw [show (fun v₀ : Space3 ↦ maxwellianVelDensity A u₀ v₀ * ∑ γ : Fin 3, K γ * (v₀ γ + u₀ γ)) =
      fun v₀ ↦ ∑ γ : Fin 3, K γ * (v₀ γ * maxwellianVelDensity A u₀ v₀ +
        u₀ γ * maxwellianVelDensity A u₀ v₀) from funext fun v₀ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum _ fun γ _ ↦ hi0 γ]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [integral_const_mul, integral_add (integrable_coord_mul_maxwellianVelDensity hA u₀ γ)
      ((integrable_maxwellianVelDensity hA u₀).const_mul _), integral_const_mul,
    integral_coord_mul_maxwellianVelDensity hA u₀ γ, integral_maxwellianVelDensity hA u₀,
    mul_one]; ring

theorem gibbs_energyFlux_expectation {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {P_eq : ℝ → Space3 → ℝ → ℝ}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig} {Ω_dom : ℝ × Space3 × ℝ → Prop}
    (hGibbs : IsGibbsPhaseMeasure Φ Φ' P_eq ν_eq Ω_dom) {ρ₀ : ℝ} {u₀ : Space3} {e₀ : ℝ}
    (hΩ : Ω_dom (ρ₀, u₀, e₀)) {χ : Space3 → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) (hχ_int : ∫ q : Space3, χ q = 1) (α : Fin 3) :
    ∫ ω, (oneBodyObs (fun p ↦ (1 / 2 : ℝ) * χ (-p.1) * (‖p.2‖ ^ 2 * p.2 α)) ω +
      twoBodyObs (fun u ↦ χ (-(u 0).1) * (u 0).2 α * Φ ‖(u 0).1 - (u 1).1‖) ω -
      (1 / 2 : ℝ) * twoBodyObs (fun u ↦ χ (-(u 0).1) * ((u 0).1 α - (u 1).1 α) *
        ⟪(u 0).2 + (u 1).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ) ω)
        ∂(ν_eq ρ₀ u₀ e₀) = (e₀ + P_eq ρ₀ u₀ e₀) * u₀ α := by
  obtain ⟨_, _, _, A, g₂, _, hA, _, _, _, hΦg, hΦ'g, h1, h2, he₀, hPeq⟩ :=
    (isGibbsPhaseMeasure_iff Φ Φ' P_eq ν_eq Ω_dom).mp hGibbs ρ₀ u₀ e₀ hΩ
  obtain ⟨Rχ, hRχ, hχ_supp⟩ := exists_radius_zero_outside' hχc
  obtain ⟨Cχ, hCχ, hχ_bd⟩ := exists_sup_bound_of_compact hχ.continuous hχ_supp
  have hR₀ := (isFiniteRangeSmoothPotential_iff.mp hΦ).1
  have hΦ_c := (isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.2
  have hK_c := contDiff_pairForceKernel' hΦ
  obtain ⟨CΦ, hCΦ, hΦ_bd⟩ := potential_sup_bound hΦ
  obtain ⟨CK, hCK, hK_bd⟩ := pairForceKernel_sup_bound hΦ
  have hf1_res := gibbs_oneBody_bump_vel h1 hχ hχc hχ_int
    (ψ := fun v ↦ (1 / 2 : ℝ) * (‖v‖ ^ 2 * v α)) (Cv := 1 / 2)
    (contDiff_const.mul ((contDiff_norm_sq ℝ).mul (contDiff_space3_coord α))) (by norm_num)
    fun v ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg _)]
      have hcube := mul_le_mul_of_nonneg_left (abs_coord_le_norm v α) (sq_nonneg ‖v‖)
      nlinarith [show ‖v‖ ^ 2 * ‖v‖ = ‖v‖ ^ 3 by ring]
  have hf2a_res := gibbs_twoBody_bump_vel0 hA h2 hχ hχc hχ_int (ψ := fun v ↦ v α)
    (contDiff_space3_coord α) (fun v ↦ (abs_coord_le_norm v α).trans (by linarith))
    (hΦ_c.of_le (by norm_num)) hR₀ hCΦ
    (fun ξ hξ ↦ ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hξ).1) hΦ_bd
  let f₂b : (Fin 2 → Space3 × Space3) → ℝ := fun u ↦
    χ (-(u 0).1) * ((u 0).1 α - (u 1).1 α) *
      ⟪(u 0).2 + (u 1).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ
  have hf2b_res := h2 f₂b (Rχ + R₀) (Cχ * R₀ * CK) (by positivity) (by positivity)
    (((hχ.comp (contDiff_pair_fst 0).neg).mul (((contDiff_space3_coord α).comp
      (contDiff_pair_fst 0)).sub ((contDiff_space3_coord α).comp (contDiff_pair_fst 1)))).mul
      (((contDiff_pair_snd 0).add (contDiff_pair_snd 1)).inner ℝ
        (hK_c.comp ((contDiff_pair_fst 0).sub (contDiff_pair_fst 1)))))
    (fun u hu ↦ by
      dsimp only [f₂b]; by_cases hd : R₀ ≤ ‖(u 0).1 - (u 1).1‖
      · rw [pairForceKernel_eq_zero_of_le' hΦ hd, inner_zero_right, mul_zero]
      · push Not at hd; rw [support_bump_pair hχ_supp hd hu, zero_mul, zero_mul])
    fun u ↦ by
      dsimp only [f₂b]; by_cases hd : R₀ ≤ ‖(u 0).1 - (u 1).1‖
      · rw [pairForceKernel_eq_zero_of_le' hΦ hd, inner_zero_right, mul_zero, abs_zero]
        have hnn : 0 ≤ 1 + ‖(u 0).2‖ + ‖(u 1).2‖ := by positivity
        positivity
      · push Not at hd; rw [abs_mul, abs_mul]
        have hα : |(u 0).1 α - (u 1).1 α| ≤ R₀ := by
          simpa [PiLp.sub_apply] using (abs_coord_le_norm ((u 0).1 - (u 1).1) α).trans hd.le
        have hin : |⟪(u 0).2 + (u 1).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ| ≤
            (1 + ‖(u 0).2‖ + ‖(u 1).2‖) * CK :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_add_le _ _).trans (by linarith))
            (hK_bd _) (norm_nonneg _) (by positivity))
        linarith [mul_le_mul (mul_le_mul (hχ_bd (-(u 0).1)) hα (abs_nonneg _) hCχ) hin
          (abs_nonneg _) (by positivity)]
  rw [show oneBodyObs (fun p ↦ (1 / 2 : ℝ) * χ (-p.1) * (‖p.2‖ ^ 2 * p.2 α)) =
      oneBodyObs (fun p ↦ χ (-p.1) * ((1 / 2 : ℝ) * (‖p.2‖ ^ 2 * p.2 α))) from by
        ext ω; simp only [oneBodyObs_def]; congr 1; ext p; ring]
  change ∫ ω, (oneBodyObs (fun p ↦ χ (-p.1) * ((1 / 2 : ℝ) * (‖p.2‖ ^ 2 * p.2 α))) ω +
      twoBodyObs (fun u ↦ χ (-(u 0).1) * (u 0).2 α * Φ ‖(u 0).1 - (u 1).1‖) ω) -
      (1 / 2 : ℝ) * twoBodyObs f₂b ω ∂(ν_eq ρ₀ u₀ e₀) = _
  rw [integral_sub (hf1_res.1.fun_add hf2a_res.1) (hf2b_res.1.const_mul (1 / 2 : ℝ)),
    integral_add hf1_res.1 hf2a_res.1, integral_const_mul, hf1_res.2, hf2a_res.2, hf2b_res.2,
    integral_coord_mul_maxwellianVelDensity hA u₀ α]
  have ht1 : ρ₀ * ∫ v : Space3, (1 / 2 : ℝ) * (‖v‖ ^ 2 * v α) * maxwellianVelDensity A u₀ v =
      ρ₀ * ((1 / 2 : ℝ) * ‖u₀‖ ^ 2 + 5 / (4 * A)) * u₀ α := by
    rw [show (fun v : Space3 ↦ (1 / 2 : ℝ) * (‖v‖ ^ 2 * v α) * maxwellianVelDensity A u₀ v) =
        fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * v α * maxwellianVelDensity A u₀ v from
        funext fun _ ↦ by ring,
      integral_norm_sq_mul_coord_maxwellianVelDensity hA u₀ α]; ring
  have ht2b : (1 / 2 : ℝ) * ρ₀ ^ 2 * ∫ q₀ : Space3, ∫ q₁ : Space3, ∫ v₀ : Space3,
      ∫ v₁ : Space3, f₂b (pairTuple (q₀, v₀) (q₁, v₁)) * maxwellianVelDensity A u₀ v₀ *
        maxwellianVelDensity A u₀ v₁ * g₂ ‖q₀ - q₁‖ =
      ((1 / 3 : ℝ) * ρ₀ ^ 2 * ∫ ξ : Space3, ‖ξ‖ * Φ' ‖ξ‖ * g₂ ‖ξ‖) * u₀ α := by
    have hv01 : ∀ q₀ q₁ : Space3, ∫ v₀ : Space3, ∫ v₁ : Space3,
        f₂b (pairTuple (q₀, v₀) (q₁, v₁)) * maxwellianVelDensity A u₀ v₀ *
          maxwellianVelDensity A u₀ v₁ * g₂ ‖q₀ - q₁‖ =
        ∑ γ : Fin 3, (2 * χ (-q₀) * u₀ γ) *
          ((q₀ α - q₁ α) * pairForceKernel Φ' (q₀ - q₁) γ * g₂ ‖q₀ - q₁‖) := fun q₀ q₁ ↦ by
      simp_rw [show ∀ v₀ : Space3, ∫ v₁ : Space3, f₂b (pairTuple (q₀, v₀) (q₁, v₁)) *
            maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁ * g₂ ‖q₀ - q₁‖ =
          (χ (-q₀) * (q₀ α - q₁ α) * g₂ ‖q₀ - q₁‖) * ∫ v₁ : Space3,
            ⟪v₀ + v₁, pairForceKernel Φ' (q₀ - q₁)⟫_ℝ *
              maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁ from fun v₀ ↦ by
          rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
          dsimp [f₂b]; simp only [pairTuple_zero, pairTuple_one]; ring,
        integral_const_mul, integral_inner_add_maxwellian hA u₀ _, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hq1 : ∀ q₀ : Space3, ∫ q₁ : Space3, ∑ γ : Fin 3, (2 * χ (-q₀) * u₀ γ) *
        ((q₀ α - q₁ α) * pairForceKernel Φ' (q₀ - q₁) γ * g₂ ‖q₀ - q₁‖) =
        χ (-q₀) * ∑ γ : Fin 3, (2 * u₀ γ) *
          ∫ ξ : Space3, ξ α * pairForceKernel Φ' ξ γ * g₂ ‖ξ‖ := fun q₀ ↦ by
      rw [integral_finsetSum _ fun γ _ ↦ (((integrable_coord_mul_pairForceKernel hΦ'g α γ
          ).comp_sub_left q₀).const_mul (2 * χ (-q₀) * u₀ γ)).congr
          (Eventually.of_forall fun _ ↦ by simp [PiLp.sub_apply]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [integral_const_mul, show ∫ q₁ : Space3, (q₀ α - q₁ α) *
          pairForceKernel Φ' (q₀ - q₁) γ * g₂ ‖q₀ - q₁‖ =
          ∫ ξ : Space3, ξ α * pairForceKernel Φ' ξ γ * g₂ ‖ξ‖ from by
        simpa only [PiLp.sub_apply] using integral_sub_left_eq_self
          (fun ξ : Space3 ↦ ξ α * pairForceKernel Φ' ξ γ * g₂ ‖ξ‖) volume q₀]; ring
    simp_rw [hv01, hq1, integral_mul_const, integral_neg_bump hχ_int, one_mul]
    rw [Finset.mul_sum, show (∑ γ : Fin 3, (1 / 2 : ℝ) * ρ₀ ^ 2 *
          (2 * u₀ γ * ∫ ξ : Space3, ξ α * pairForceKernel Φ' ξ γ * g₂ ‖ξ‖)) =
        ∑ γ : Fin 3, (-2 * ρ₀ ^ 2 * u₀ γ) *
          (if α = γ then -(1 / 6 : ℝ) * ∫ ξ : Space3, ‖ξ‖ * Φ' ‖ξ‖ * g₂ ‖ξ‖ else 0) from
        Finset.sum_congr rfl fun γ _ ↦ by rw [← integral_virial_pairForceKernel hΦ'g α γ]; ring]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  rw [ht1, ht2b, hPeq, he₀]; ring

end Papers.arxiv_2608_10612

