module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Rusu, Gabriela Ileana Sebe, and Dan Lascu, "Limit Theorems for $\theta$-expansions and the
Failure of the Strong Law", arXiv:2601.13296 (arXiv:2601.13296v1),
https://arxiv.org/abs/2601.13296. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2601_13296.Defs
public import PaperLib.Algebra.GeneralisedGaussKuzmin.DigitMixing
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Conjugacy, Infinite $\theta$-Expansions, and Digit Distribution

This module establishes the linear conjugacy between the $\theta$-expansion system
$([0, \theta], \gamma_\theta, T_\theta)$ and the generalised Gauss continued-fraction system
$([0, 1], \mu_m, T_m)$ for $\theta \in (0, 1]$ with $\theta^2 = 1/m$, derives measure preservation,
ergodicity, stationarity, convergence and uniqueness of infinite $\theta$-expansions, and proves
the exact digit distribution, asymptotic tail equivalence, and non-integrability of the first
digit, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_13296.thetaGaussDensity_mul_eq_inv_mul_genGaussDensity`,
  `Papers.arxiv_2601_13296.thetaGaussMap_mul`,
  `Papers.arxiv_2601_13296.iterate_thetaGaussMap_mul`,
  `Papers.arxiv_2601_13296.thetaDigit_succ_mul`,
  `Papers.arxiv_2601_13296.thetaGaussMeasure_eq_map_mul`,
  `Papers.arxiv_2601_13296.thetaMulMeasurableEquiv`,
  `Papers.arxiv_2601_13296.measurePreserving_mul_theta`,
  `Papers.arxiv_2601_13296.measurePreserving_inv_mul_theta`,
  `Papers.arxiv_2601_13296.measurableEquiv_mul_theta_measurePreserving`,
  `Papers.arxiv_2601_13296.ergodic_thetaGaussMap`,
  `Papers.arxiv_2601_13296.measurePreserving_thetaGaussMap`,
  `Papers.arxiv_2601_13296.measurePreserving_iterate_thetaGaussMap`,
  `Papers.arxiv_2601_13296.identDistrib_thetaDigit_thetaDigit_one`,
  `Papers.arxiv_2601_13296.thetaGaussMeasure_real_thetaDigit_eq_first`: exact linear conjugacy
  $y \mapsto \theta y$ between $([0, 1], \mu_m, T_m)$ and $([0, \theta], \gamma_\theta, T_\theta)$,
  measure preservation, ergodicity, and stationarity of the digit sequence.
- `Papers.arxiv_2601_13296.thetaFoldr`,
  `Papers.arxiv_2601_13296.thetaFoldr_eq_mul_genCylinderMap`,
  `Papers.arxiv_2601_13296.eq_thetaFoldr_of_iterate_ne_zero`,
  `Papers.arxiv_2601_13296.theta_expansion_unique`,
  `Papers.arxiv_2601_13296.theta_expansion_of_irrational`: finite $\theta$-expansion convergents,
  dynamical representation, convergence, and uniqueness whenever $x / \theta$ is irrational.
- `Papers.arxiv_2601_13296.thetaGaussMeasure_real_thetaDigit_eq`,
  `Papers.arxiv_2601_13296.thetaGaussMeasure_real_thetaCylinder1`,
  `Papers.arxiv_2601_13296.thetaGaussMeasure_real_thetaDigit_ge`,
  `Papers.arxiv_2601_13296.thetaGaussMeasure_real_thetaDigit_ge_univ`,
  `Papers.arxiv_2601_13296.thetaGaussMeasure_real_thetaDigit_gt`,
  `Papers.arxiv_2601_13296.thetaGaussMeasure_real_thetaDigit_gt_le`,
  `Papers.arxiv_2601_13296.thetaGaussMeasure_real_thetaDigit_ge_tendsto_one`,
  `Papers.arxiv_2601_13296.thetaGaussMeasure_real_thetaDigit_ge_isEquivalent`,
  `Papers.arxiv_2601_13296.not_integrable_thetaDigit_one`: exact cylinder and tail probabilities,
  asymptotic tail equivalence, and non-integrability of $\ell_1$.
- `Papers.arxiv_2601_13296.theta_expansion_system_witness`: non-vacuity witness at $m = 2$,
  $\theta = 1/\sqrt{2}$.

## Source correspondence

- Source paper: `RSL-2025.tex` (`arXiv:2601.13296v1`):
  - Section 1.1 (`RSL-2025.tex:70-98`): `Papers.arxiv_2601_13296.thetaFoldr`,
    `Papers.arxiv_2601_13296.theta_expansion_of_irrational`,
    `Papers.arxiv_2601_13296.theta_expansion_unique`.
  - Definition `\label{inv.measure}` (`RSL-2025.tex:102-112`):
    `Papers.arxiv_2601_13296.measurePreserving_thetaGaussMap`,
    `Papers.arxiv_2601_13296.ergodic_thetaGaussMap`.
  - Remark `\label{rem.1.6}` (`RSL-2025.tex:161-179`):
    `Papers.arxiv_2601_13296.not_integrable_thetaDigit_one`.
  - Lemma `\label{lema.2.1}` and Remark (`RSL-2025.tex:216-249`):
    `Papers.arxiv_2601_13296.thetaGaussMeasure_real_thetaDigit_ge`,
    `Papers.arxiv_2601_13296.thetaGaussMeasure_real_thetaDigit_ge_isEquivalent`.

## Formalization Notes

- In `RSL-2025.tex:82-91` (`arXiv:2601.13296v1`), the infinite $\theta$-expansion and digit lower
  bound $\ell_n(x) \ge m$ for all $n \ge 1$ are stated for every irrational $x \in (0, \theta]$.
  When $\theta = 1/\sqrt{m}$ is irrational, $x = \theta / 2 \in (0, \theta]$ is irrational yet
  $T_\theta(x) = 0$ and $\ell_2(x)$ terminates; the exact non-termination condition is
  $x / \theta \notin \mathbb{Q}$ (`Irrational (x / θ)`), as stated in
  `Papers.arxiv_2601_13296.theta_expansion_of_irrational`.
- In the proof of `\label{lema.2.1}` (`RSL-2025.tex:231`), `k > m` is a minor slip for `k ≥ m`;
  the exact formula holds for all $k \ge m$.
-/

public section

namespace Papers.arxiv_2601_13296

open Filter Function GenContFract MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Conjugacy with `genGauss*`, Measure Preservation, and Ergodicity -/

section Conjugacy

/-- Scaling identity `thetaGaussDensity θ (θ * y) = θ⁻¹ * genGaussDensity m y` when `0 < θ` and
`θ ^ 2 = 1 / m`. -/
theorem thetaGaussDensity_mul_eq_inv_mul_genGaussDensity {θ : ℝ} (hθ : 0 < θ) {m : ℕ}
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (y : ℝ) :
    thetaGaussDensity θ (θ * y) = θ⁻¹ * genGaussDensity (m : ℝ) y := by
  have hm0 : (m : ℝ) ≠ 0 := fun hm ↦
    (sq_pos_of_pos hθ).ne' (by rwa [hm, div_zero] at hθm)
  rw [thetaGaussDensity_def, genGaussDensity_eq, hθm]
  have h1 : 1 + θ * (θ * y) = ((m : ℝ) + y) / (m : ℝ) := by
    calc 1 + θ * (θ * y) = 1 + θ ^ 2 * y := by ring
      _ = 1 + (1 / (m : ℝ)) * y := by rw [hθm]
      _ = ((m : ℝ) + y) / (m : ℝ) := by field_simp [hm0]
  rw [h1]
  set L : ℝ := Real.log (1 + 1 / (m : ℝ))
  rcases eq_or_ne ((m : ℝ) + y) 0 with hmy | hmy
  · simp [hmy]
  · have hmpos : (0 : ℝ) < m := by positivity
    have hL0 : L ≠ 0 := (Real.log_pos (by linarith [one_div_pos.mpr hmpos])).ne'
    have hmθ2 : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm0]
    field_simp [hθ.ne', hm0, hmy, hL0]; nlinarith [hmθ2]

private lemma one_div_theta_mul_theta_mul {θ : ℝ} (hθ : 0 < θ) {m : ℕ}
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (z : ℝ) : 1 / (θ * (θ * z)) = (m : ℝ) / z := by
  have hm0 : (m : ℝ) ≠ 0 := fun hm ↦ (sq_pos_of_pos hθ).ne' (by rwa [hm, div_zero] at hθm)
  have hθ2 : θ ^ 2 * (m : ℝ) = 1 := by rw [hθm, one_div_mul_cancel hm0]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · field_simp [hθ.ne', hm0, hz]; linear_combination -hθ2

/-- Conjugacy identity `thetaGaussMap θ (θ * y) = θ * genGaussMap m y` for `0 < θ` and
`θ ^ 2 = 1 / m`. -/
theorem thetaGaussMap_mul {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hθm : θ ^ 2 = 1 / (m : ℝ)) (y : ℝ) :
    thetaGaussMap θ (θ * y) = θ * genGaussMap (m : ℝ) y := by
  rw [thetaGaussMap_eq_mul_fract hθ.ne', genGaussMap_def, one_div_theta_mul_theta_mul hθ hθm]

/-- Iterated conjugacy identity `(thetaGaussMap θ)^[n] (θ * y) = θ * (genGaussMap m)^[n] y`. -/
theorem iterate_thetaGaussMap_mul {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hθm : θ ^ 2 = 1 / (m : ℝ))
    (n : ℕ) (y : ℝ) :
    (thetaGaussMap θ)^[n] (θ * y) = θ * (genGaussMap (m : ℝ))^[n] y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, thetaGaussMap_mul hθ hθm]

/-- Digit conjugacy identity
`thetaDigit θ (k + 1) (θ * y) = (genGaussDigit m ((genGaussMap m)^[k] y)).toNat`. -/
theorem thetaDigit_succ_mul {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hθm : θ ^ 2 = 1 / (m : ℝ))
    (k : ℕ) (y : ℝ) :
    thetaDigit θ (k + 1) (θ * y) = (genGaussDigit (m : ℝ) ((genGaussMap (m : ℝ))^[k] y)).toNat := by
  rw [thetaDigit_succ, iterate_thetaGaussMap_mul hθ hθm, genGaussDigit_def,
    one_div_theta_mul_theta_mul hθ hθm]

/-- Pushforward characterization `thetaGaussMeasure θ = (genGaussMeasure m).map (fun y ↦ θ * y)`. -/
theorem thetaGaussMeasure_eq_map_mul {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    thetaGaussMeasure θ = (genGaussMeasure (m : ℝ)).map (fun y ↦ θ * y) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine Measure.ext fun A hA ↦ ?_
  rw [thetaGaussMeasure_apply hθ hA, Measure.map_apply (measurable_const_mul θ) hA,
    genGaussMeasure_apply hmpos (hA.preimage (measurable_const_mul θ))]
  congr 1
  let f : ℝ → ℝ := (A ∩ Set.Icc 0 θ).indicator (thetaGaussDensity θ)
  have hf_int : ∫ x in A ∩ Set.Icc 0 θ, thetaGaussDensity θ x = ∫ x, f x :=
    (integral_indicator (hA.inter measurableSet_Icc)).symm
  have hscale : ∫ y, f (θ * y) = θ⁻¹ * ∫ x, f x := by
    simpa [abs_of_pos hθ] using Measure.integral_comp_mul_left f θ
  have hmul : ∫ x, f x = ∫ y, θ * f (θ * y) := by
    rw [integral_const_mul, hscale, ← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul]
  have hind : (fun y ↦ θ * f (θ * y)) =
      (((fun y ↦ θ * y) ⁻¹' A) ∩ Set.Icc 0 1).indicator (genGaussDensity (m : ℝ)) := by
    ext y
    have hmem : θ * y ∈ A ∩ Set.Icc 0 θ ↔ y ∈ ((fun y ↦ θ * y) ⁻¹' A) ∩ Set.Icc 0 1 := by
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
      exact ⟨fun ⟨hyA, hy0, hyθ⟩ ↦ ⟨hyA, (mul_nonneg_iff_of_pos_left hθ).mp hy0,
        le_of_mul_le_mul_left (by linarith : θ * y ≤ θ * 1) hθ⟩,
        fun ⟨hyA, hy0, hy1⟩ ↦ ⟨hyA, mul_nonneg hθ.le hy0, by nlinarith⟩⟩
    by_cases hy : y ∈ ((fun y ↦ θ * y) ⁻¹' A) ∩ Set.Icc 0 1
    · have hy' : θ * y ∈ A ∩ Set.Icc 0 θ := hmem.mpr hy
      simp only [f, Set.indicator_of_mem hy', Set.indicator_of_mem hy,
        thetaGaussDensity_mul_eq_inv_mul_genGaussDensity hθ hθm y]
      rw [← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul]
    · have hy' : θ * y ∉ A ∩ Set.Icc 0 θ := fun h ↦ hy (hmem.mp h)
      simp [f, hy, hy']
  rw [hf_int, hmul, hind,
    integral_indicator ((hA.preimage (measurable_const_mul θ)).inter measurableSet_Icc)]

/-- Measurable equivalence `y ↦ θ * y` with inverse `x ↦ θ⁻¹ * x` for `θ ≠ 0`. -/
noncomputable def thetaMulMeasurableEquiv (θ : ℝ) (hθ : θ ≠ 0) : ℝ ≃ᵐ ℝ where
  toFun y := θ * y
  invFun x := θ⁻¹ * x
  left_inv y := by field_simp [hθ]
  right_inv x := by field_simp [hθ]
  measurable_toFun := measurable_const_mul θ
  measurable_invFun := measurable_const_mul θ⁻¹

@[simp, grind =]
theorem thetaMulMeasurableEquiv_apply (θ : ℝ) (hθ : θ ≠ 0) (y : ℝ) :
    thetaMulMeasurableEquiv θ hθ y = θ * y := by rfl

@[simp, grind =]
theorem thetaMulMeasurableEquiv_symm_apply (θ : ℝ) (hθ : θ ≠ 0) (x : ℝ) :
    (thetaMulMeasurableEquiv θ hθ).symm x = θ⁻¹ * x := by rfl

/-- The scaling map `y ↦ θ * y` is measure-preserving from `genGaussMeasure m` to
`thetaGaussMeasure θ`. -/
theorem measurePreserving_mul_theta {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    MeasurePreserving (fun y : ℝ ↦ θ * y) (genGaussMeasure (m : ℝ)) (thetaGaussMeasure θ) :=
  ⟨measurable_const_mul θ, (thetaGaussMeasure_eq_map_mul hθ hm hθm).symm⟩

/-- The inverse scaling map `x ↦ θ⁻¹ * x` is measure-preserving from `thetaGaussMeasure θ` to
`genGaussMeasure m`. -/
theorem measurePreserving_inv_mul_theta {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    MeasurePreserving (fun x : ℝ ↦ θ⁻¹ * x) (thetaGaussMeasure θ) (genGaussMeasure (m : ℝ)) := by
  have h1 : (thetaMulMeasurableEquiv θ hθ.ne' : ℝ → ℝ) = fun y ↦ θ * y :=
    funext (thetaMulMeasurableEquiv_apply θ hθ.ne')
  have he : MeasurePreserving (thetaMulMeasurableEquiv θ hθ.ne') (genGaussMeasure (m : ℝ))
      (thetaGaussMeasure θ) := by simpa only [h1] using measurePreserving_mul_theta hθ hm hθm
  have h2 : ((thetaMulMeasurableEquiv θ hθ.ne').symm : ℝ → ℝ) = fun x ↦ θ⁻¹ * x :=
    funext (thetaMulMeasurableEquiv_symm_apply θ hθ.ne')
  simpa only [h2] using he.symm (thetaMulMeasurableEquiv θ hθ.ne')

/-- Explicit forward and inverse `MeasurePreserving` conjugacy between `genGaussMeasure m` and
`thetaGaussMeasure θ`. -/
theorem measurableEquiv_mul_theta_measurePreserving {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    MeasurePreserving (fun y : ℝ ↦ θ * y) (genGaussMeasure (m : ℝ)) (thetaGaussMeasure θ) ∧
      MeasurePreserving (fun x : ℝ ↦ θ⁻¹ * x) (thetaGaussMeasure θ) (genGaussMeasure (m : ℝ)) :=
  ⟨measurePreserving_mul_theta hθ hm hθm, measurePreserving_inv_mul_theta hθ hm hθm⟩

/-- **Ergodicity of `thetaGaussMap θ`**: for `0 < θ`, `1 ≤ m`, and `θ ^ 2 = 1 / m`,
`thetaGaussMap θ` is ergodic with respect to `thetaGaussMeasure θ`. -/
theorem ergodic_thetaGaussMap {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    Ergodic (thetaGaussMap θ) (thetaGaussMeasure θ) :=
  (measurePreserving_mul_theta hθ hm hθm).ergodic_of_ergodic_semiconj
    (ergodic_genGaussMap hm) (measurable_thetaGaussMap θ)
    fun y ↦ (thetaGaussMap_mul hθ hθm y).symm

/-- **Invariance of `thetaGaussMeasure θ`**: `thetaGaussMap θ` preserves `thetaGaussMeasure θ`. -/
theorem measurePreserving_thetaGaussMap {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    MeasurePreserving (thetaGaussMap θ) (thetaGaussMeasure θ) (thetaGaussMeasure θ) :=
  (ergodic_thetaGaussMap hθ hm hθm).toMeasurePreserving

/-- Every iterate `(thetaGaussMap θ)^[n]` preserves `thetaGaussMeasure θ`. -/
theorem measurePreserving_iterate_thetaGaussMap {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (n : ℕ) :
    MeasurePreserving ((thetaGaussMap θ)^[n]) (thetaGaussMeasure θ) (thetaGaussMeasure θ) :=
  (measurePreserving_thetaGaussMap hθ hm hθm).iterate n

/-- Stationarity of the digits under `thetaGaussMeasure θ`: for `1 ≤ n`, `thetaDigit θ n` and
`thetaDigit θ 1` are identically distributed. -/
theorem identDistrib_thetaDigit_thetaDigit_one {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.IdentDistrib (thetaDigit θ n) (thetaDigit θ 1)
      (thetaGaussMeasure θ) (thetaGaussMeasure θ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcomp : thetaDigit θ (k + 1) = thetaDigit θ 1 ∘ (thetaGaussMap θ)^[k] :=
    funext (thetaDigit_add_one_eq_comp θ k)
  rw [hcomp]
  refine ⟨(measurable_thetaDigit θ 1).comp_aemeasurable
      ((measurePreserving_iterate_thetaGaussMap hθ hm hθm k).measurable.aemeasurable),
    (measurable_thetaDigit θ 1).aemeasurable, ?_⟩
  rw [← Measure.map_map (measurable_thetaDigit θ 1)
    ((measurePreserving_iterate_thetaGaussMap hθ hm hθm k).measurable),
    (measurePreserving_iterate_thetaGaussMap hθ hm hθm k).map_eq]

/-- Stationary event probability for `thetaDigit θ n` (`1 ≤ n`). -/
theorem thetaGaussMeasure_real_thetaDigit_eq_first {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) (S : Set ℕ) :
    (thetaGaussMeasure θ).real {x | thetaDigit θ n x ∈ S} =
      (thetaGaussMeasure θ).real {x | thetaDigit θ 1 x ∈ S} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpre : {x | thetaDigit θ (k + 1) x ∈ S} =
      (thetaGaussMap θ)^[k] ⁻¹' {x | thetaDigit θ 1 x ∈ S} := by
    ext x; simp [thetaDigit_add_one_eq_comp]
  rw [hpre]
  exact (measurePreserving_iterate_thetaGaussMap hθ hm hθm k).measureReal_preimage
    ((MeasurableSet.of_discrete (s := S)).preimage (measurable_thetaDigit θ 1)).nullMeasurableSet

end Conjugacy

/-! ### 2. Finite Convergents `thetaFoldr` and Infinite $\theta$-Expansions -/

section ThetaExpansion

/-- Finite $\theta$-continued-fraction convergent foldr map with tail `t`:
`[a 1, ..., a n]_θ(t)`. -/
noncomputable def thetaFoldr (θ : ℝ) (a : ℕ → ℕ) : ℕ → ℝ → ℝ
  | 0, t => t
  | n + 1, t => 1 / (θ * (a 1 : ℝ) + thetaFoldr θ (fun j ↦ a (j + 1)) n t)

/-- Definitional unfolding of `Papers.arxiv_2601_13296.thetaFoldr`. -/
theorem thetaFoldr_def (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    thetaFoldr θ a n t = match n with
      | 0 => t
      | k + 1 => 1 / (θ * (a 1 : ℝ) + thetaFoldr θ (fun j ↦ a (j + 1)) k t) := by
  cases n <;> rfl

@[simp, grind =]
theorem thetaFoldr_zero (θ : ℝ) (a : ℕ → ℕ) (t : ℝ) : thetaFoldr θ a 0 t = t := by rfl

/-- Successor unfolding for `thetaFoldr`. -/
theorem thetaFoldr_succ (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    thetaFoldr θ a (n + 1) t = 1 / (θ * (a 1 : ℝ) + thetaFoldr θ (fun j ↦ a (j + 1)) n t) := by
  rfl

private lemma thetaFoldr_congr {θ : ℝ} {a b : ℕ → ℕ} {n : ℕ}
    (hab : ∀ j, 1 ≤ j → j ≤ n → a j = b j) (t : ℝ) :
    thetaFoldr θ a n t = thetaFoldr θ b n t := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [thetaFoldr_succ, thetaFoldr_succ, hab 1 le_rfl (Nat.succ_pos n)]
    rw [ih (fun j h1 h2 ↦ hab (j + 1) (by omega) (by omega))]

private lemma thetaFoldr_add (θ : ℝ) (a : ℕ → ℕ) (n k : ℕ) (t : ℝ) :
    thetaFoldr θ a (n + k) t = thetaFoldr θ a n (thetaFoldr θ (fun j ↦ a (j + n)) k t) := by
  induction n generalizing a with
  | zero => simp only [Nat.zero_add, add_zero, thetaFoldr_zero]
  | succ n ih =>
    rw [Nat.add_right_comm, thetaFoldr_succ, thetaFoldr_succ, ih (fun j ↦ a (j + 1))]
    have hcongr : thetaFoldr θ (fun j ↦ a (j + n + 1)) k t =
        thetaFoldr θ (fun j ↦ a (j + (n + 1))) k t :=
      thetaFoldr_congr (fun j _ _ ↦ congrArg a (by omega)) t
    rw [hcongr]

/-- Conjugacy between `thetaFoldr` and `genCylinderMap`: for `0 < θ`, `1 ≤ m`, `θ ^ 2 = 1 / m`,
admissible digits `a j ≥ m` (`1 ≤ j ≤ n`), and `0 ≤ t`,
`thetaFoldr θ a n t = θ * genCylinderMap m a n (t / θ)`. -/
theorem thetaFoldr_eq_mul_genCylinderMap {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j)
    {t : ℝ} (ht : 0 ≤ t) :
    thetaFoldr θ a n t = θ * genCylinderMap m a n (t / θ) := by
  induction n generalizing a with
  | zero => rw [thetaFoldr_zero, genCylinderMap_zero]; field_simp [hθ.ne']
  | succ n ih =>
    let a' : ℕ → ℕ := fun j ↦ a (j + 1)
    have ha' : ∀ j, 1 ≤ j → j ≤ n → m ≤ a' j := fun j h1 h2 ↦ ha (j + 1) (by omega) (by omega)
    have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    have hmθ2 : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm0]
    have h1θ : 1 / θ = θ * (m : ℝ) := by field_simp [hθ.ne']; linarith
    rw [thetaFoldr_succ, ih ha', genCylinderMap_succ hm ha' (div_nonneg ht hθ.le),
      genGaussBranch_def]
    have hd : θ * (a 1 : ℝ) + θ * genCylinderMap m a' n (t / θ) =
        θ * ((a 1 : ℝ) + genCylinderMap m a' n (t / θ)) := by ring
    rw [hd, div_mul_eq_div_div, h1θ, mul_div_assoc']

/-- Exact finite-step dynamical representation: if `(thetaGaussMap θ)^[j] x ≠ 0` for all `j < n`
and `x ∈ (0, θ]`, then `x = thetaFoldr θ (fun j ↦ thetaDigit θ j x) n ((thetaGaussMap θ)^[n] x)`. -/
theorem eq_thetaFoldr_of_iterate_ne_zero {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hx : x ∈ Set.Ioc 0 θ)
    {n : ℕ} (hnz : ∀ j < n, (thetaGaussMap θ)^[j] x ≠ 0) :
    x = thetaFoldr θ (fun j ↦ thetaDigit θ j x) n ((thetaGaussMap θ)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hxpos : 0 < x := hx.1
    have hstep1 : x = 1 / ((thetaDigit θ 1 x : ℝ) * θ + thetaGaussMap θ x) := by
      have hθx : 0 < θ * x := mul_pos hθ hxpos
      have hfl_nn : 0 ≤ ⌊1 / (θ * x)⌋ := Int.floor_nonneg.mpr (div_nonneg zero_le_one hθx.le)
      have hdig : (thetaDigit θ 1 x : ℝ) = (⌊1 / (θ * x)⌋ : ℝ) := by
        rw [thetaDigit_one]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
      rw [hdig, thetaGaussMap_of_ne_zero hxpos.ne']
      have hsum : (⌊1 / (θ * x)⌋ : ℝ) * θ + (1 / x - θ * (⌊1 / (θ * x)⌋ : ℝ)) = 1 / x := by ring
      rw [hsum, one_div_one_div]
    rw [thetaFoldr_succ]
    have hcongr :
        thetaFoldr θ (fun j ↦ thetaDigit θ (j + 1) x) n ((thetaGaussMap θ)^[n + 1] x) =
          thetaFoldr θ (fun j ↦ thetaDigit θ j (thetaGaussMap θ x)) n
            ((thetaGaussMap θ)^[n] (thetaGaussMap θ x)) := by
      rw [Function.iterate_succ_apply]
      exact thetaFoldr_congr (fun j hj _ ↦ thetaDigit_add θ hj 1 x) _
    rw [hcongr]
    have hy : thetaGaussMap θ x =
        thetaFoldr θ (fun j ↦ thetaDigit θ j (thetaGaussMap θ x)) n
          ((thetaGaussMap θ)^[n] (thetaGaussMap θ x)) := by
      cases n with
      | zero => rfl
      | succ k =>
        have hy_ne : thetaGaussMap θ x ≠ 0 := by
          simpa only [Function.iterate_one] using hnz 1 (by omega)
        have hico := thetaGaussMap_mem_Ico hθ x
        refine ih ⟨lt_of_le_of_ne hico.1 hy_ne.symm, hico.2.le⟩ fun j hj ↦ ?_
        rw [← Function.iterate_succ_apply]; exact hnz (j + 1) (by omega)
    rw [← hy, mul_comm θ]; exact hstep1

private lemma irrational_genGaussMap {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : Irrational y) :
    Irrational (genGaussMap (m : ℝ) y) := by
  rw [genGaussMap_def, Int.fract]
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : Irrational ((m : ℝ) / y) := by
    rw [show (m : ℝ) / y = ((m : ℚ) : ℝ) * y⁻¹ by rw [Rat.cast_natCast, div_eq_mul_inv]]
    exact hy.inv.ratCast_mul hm0
  exact hmul.sub_intCast ⌊(m : ℝ) / y⌋

private lemma pow_le_genDen {m : ℕ} {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) : m ^ n ≤ genDen m a n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · rw [Nat.zero_add, pow_one, genDen_one]; exact ha 1 le_rfl le_rfl
    · have ih1 := ih (k + 1) (by omega) fun j h1 h2 ↦ ha j h1 (by omega)
      rw [genDen_add_two, pow_succ']
      exact le_trans (Nat.mul_le_mul (ha (k + 2) (by omega) le_rfl) ih1) (Nat.le_add_right _ _)

private lemma genCylinderMap_mem_Icc_of_ge {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    genCylinderMap m a n t ∈ Set.Icc 0 1 := by
  have hden := genCylinderMap_den_pos hm ha ht.1
  have hnum_nn : 0 ≤ (genNum m a n : ℝ) + t * (genNumPrev m a n : ℝ) :=
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg ht.1 (Nat.cast_nonneg _))
  have hnum_le : (genNum m a n : ℝ) + t * (genNumPrev m a n : ℝ) ≤
      (genDen m a n : ℝ) + t * (genDenPrev m a n : ℝ) := by
    rcases n with _ | k
    · simp only [genNum_zero, Nat.cast_zero, genNumPrev_zero, Nat.cast_one, mul_one, zero_add,
        genDen_zero, genDenPrev_zero, mul_zero, add_zero]
      exact ht.2
    · exact add_le_add (Nat.cast_le.mpr (genNum_le_genDen ha))
        (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (genNumPrev_le_genDenPrev (Nat.succ_pos k) ha)) ht.1)
  rw [genCylinderMap_def]
  exact ⟨div_nonneg hnum_nn hden.le, (div_le_one hden).mpr hnum_le⟩

private lemma genCylinderMap_rat (m : ℕ) (a : ℕ → ℕ) (n : ℕ) (q : ℚ) :
    ∃ r : ℚ, genCylinderMap m a n (q : ℝ) = (r : ℝ) := by
  refine ⟨((genNum m a n : ℚ) + q * (genNumPrev m a n : ℚ)) /
      ((genDen m a n : ℚ) + q * (genDenPrev m a n : ℚ)), ?_⟩
  rw [genCylinderMap_def]; push_cast; rfl

/-- Uniqueness of the $\theta$-expansion for $x / \theta$ irrational: any sequence `d` with
`d n ≥ m` for `n ≥ 1` whose convergents `thetaFoldr θ d n 0` converge to `x` agrees with
`thetaDigit θ n x` for all `n ≥ 1`. -/
theorem theta_expansion_unique {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {x : ℝ} (hx : Irrational (x / θ))
    {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ n → m ≤ d n)
    (htend : Tendsto (fun n ↦ thetaFoldr θ d n 0) atTop (𝓝 x)) :
    ∀ n, 1 ≤ n → d n = thetaDigit θ n x := by
  intro n hn
  have hda : ∀ j, 1 ≤ j → j ≤ n → m ≤ d j := fun j hj _ ↦ hd j hj
  have htend_div : Tendsto (fun k : ℕ ↦ thetaFoldr θ d (n + k) 0 / θ) atTop (𝓝 (x / θ)) := by
    have h := (htend.comp (tendsto_add_atTop_nat n)).div_const θ
    simpa only [Function.comp_def, Nat.add_comm] using h
  let I : Set ℝ := if Even n
    then Set.Icc (genCylinderMap m d n 0) (genCylinderMap m d n 1)
    else Set.Icc (genCylinderMap m d n 1) (genCylinderMap m d n 0)
  have hmem_I : ∀ k : ℕ, thetaFoldr θ d (n + k) 0 / θ ∈ I := by
    intro k
    let d' : ℕ → ℕ := fun j ↦ d (j + n)
    have hd' : ∀ j, 1 ≤ j → j ≤ k → m ≤ d' j := fun j hj _ ↦ hd (j + n) (by omega)
    let t_k : ℝ := genCylinderMap m d' k 0
    have ht_k_Icc : t_k ∈ Set.Icc (0 : ℝ) 1 :=
      genCylinderMap_mem_Icc_of_ge hm hd' ⟨le_rfl, zero_le_one⟩
    have hfold_tail : thetaFoldr θ d' k 0 = θ * t_k := by
      simpa only [t_k, zero_div] using thetaFoldr_eq_mul_genCylinderMap hθ hm hθm hd' le_rfl
    have heq : thetaFoldr θ d (n + k) 0 / θ = genCylinderMap m d n t_k := by
      rw [thetaFoldr_add, hfold_tail, thetaFoldr_eq_mul_genCylinderMap hθ hm hθm hda
        (mul_nonneg hθ.le ht_k_Icc.1)]
      field_simp [hθ.ne']
    rw [heq]; dsimp only [I]
    split_ifs with he
    · exact ⟨(strictMonoOn_genCylinderMap_of_even hm hda he).monotoneOn
        (Set.mem_Ici.mpr le_rfl) ht_k_Icc.1 ht_k_Icc.1,
        (strictMonoOn_genCylinderMap_of_even hm hda he).monotoneOn
          ht_k_Icc.1 zero_le_one ht_k_Icc.2⟩
    · have ho := Nat.not_even_iff_odd.mp he
      exact ⟨(strictAntiOn_genCylinderMap_of_odd hm hda ho).antitoneOn
        ht_k_Icc.1 zero_le_one ht_k_Icc.2,
        (strictAntiOn_genCylinderMap_of_odd hm hda ho).antitoneOn
          (Set.mem_Ici.mpr le_rfl) ht_k_Icc.1 ht_k_Icc.1⟩
  have hI_closed : IsClosed I := by dsimp only [I]; split_ifs <;> exact isClosed_Icc
  have hx_I : x / θ ∈ I := hI_closed.mem_of_tendsto htend_div (Filter.Eventually.of_forall hmem_I)
  obtain ⟨r0, hr0⟩ := genCylinderMap_rat m d n 0
  obtain ⟨r1, hr1⟩ := genCylinderMap_rat m d n 1
  have hne0 : x / θ ≠ genCylinderMap m d n 0 := by
    rw [show genCylinderMap m d n 0 = (r0 : ℝ) by simpa only [Rat.cast_zero] using hr0]
    exact hx.ne_rat r0
  have hne1 : x / θ ≠ genCylinderMap m d n 1 := by
    rw [show genCylinderMap m d n 1 = (r1 : ℝ) by simpa only [Rat.cast_one] using hr1]
    exact hx.ne_rat r1
  have hx_cyl : x / θ ∈ genCylinder m d n := by
    rw [genCylinder_eq_Ioo hm hda]; dsimp only [I] at hx_I
    by_cases he : Even n
    · simp only [he, ↓reduceIte] at hx_I ⊢
      exact ⟨lt_of_le_of_ne hx_I.1 hne0.symm, lt_of_le_of_ne hx_I.2 hne1⟩
    · simp only [he, ↓reduceIte] at hx_I ⊢
      exact ⟨lt_of_le_of_ne hx_I.1 hne1.symm, lt_of_le_of_ne hx_I.2 hne0⟩
  obtain ⟨u, hu, hu_eq⟩ := (mem_genCylinder_iff).mp hx_cyl
  have hdig := toNat_genGaussDigit_iterate_genGaussMap_genCylinderMap hm hda
    (Nat.sub_lt hn zero_lt_one) hu
  rw [Nat.sub_add_cancel hn, hu_eq] at hdig
  have hmul : thetaDigit θ n x = thetaDigit θ ((n - 1) + 1) (θ * (x / θ)) := by
    rw [Nat.sub_add_cancel hn, mul_div_cancel₀ _ hθ.ne']
  rw [hmul, thetaDigit_succ_mul hθ hθm, hdig]

/-- **Infinite $\theta$-expansion theorem**: for `0 < θ < 1`, `1 ≤ m`, `θ ^ 2 = 1 / m`,
`x ∈ (0, θ]`, and `Irrational (x / θ)`:
1. no iterate `(thetaGaussMap θ)^[n] x` vanishes and each `(thetaGaussMap θ)^[n] x / θ` is
   irrational;
2. every digit satisfies `m ≤ thetaDigit θ n x` (`n ≥ 1`);
3. the finite convergents `thetaFoldr θ (fun j ↦ thetaDigit θ j x) n 0` converge to `x`;
4. the expansion is unique among all sequences `d` with `d n ≥ m`. -/
theorem theta_expansion_of_irrational {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {x : ℝ} (hxIoc : x ∈ Set.Ioc 0 θ) (hx : Irrational (x / θ)) :
    (∀ n, (thetaGaussMap θ)^[n] x ≠ 0 ∧ Irrational ((thetaGaussMap θ)^[n] x / θ)) ∧
      (∀ n, 1 ≤ n → m ≤ thetaDigit θ n x) ∧
      Tendsto (fun n ↦ thetaFoldr θ (fun j ↦ thetaDigit θ j x) n 0) atTop (𝓝 x) ∧
      ∀ d : ℕ → ℕ, (∀ n, 1 ≤ n → m ≤ d n) →
        Tendsto (fun n ↦ thetaFoldr θ d n 0) atTop (𝓝 x) →
        ∀ n, 1 ≤ n → d n = thetaDigit θ n x := by
  have hirr_gen : ∀ n : ℕ, Irrational ((genGaussMap (m : ℝ))^[n] (x / θ)) := by
    intro n; induction n with
    | zero => simpa using hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact irrational_genGaussMap hm ih
  have hirr : ∀ n : ℕ, Irrational ((thetaGaussMap θ)^[n] x / θ) := fun n ↦ by
    have h := iterate_thetaGaussMap_mul hθ hθm n (x / θ)
    rw [mul_div_cancel₀ _ hθ.ne'] at h
    rw [h, mul_div_cancel_left₀ _ hθ.ne']
    exact hirr_gen n
  have horbit : ∀ n, (thetaGaussMap θ)^[n] x ≠ 0 ∧ Irrational ((thetaGaussMap θ)^[n] x / θ) :=
    fun n ↦ ⟨fun h0 ↦ (by simpa [h0] using hirr n : Irrational (0 : ℝ)).ne_rat 0 (by simp), hirr n⟩
  have hdig : ∀ n, 1 ≤ n → m ≤ thetaDigit θ n x := fun n hn ↦
    le_thetaDigit_of_iterate_ne_zero hθ hm hθm (Set.Ioc_subset_Icc_self hxIoc) hn (horbit (n - 1)).1
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    rw [hm1, Nat.cast_one, div_one] at hθm; nlinarith
  have htend : Tendsto (fun n ↦ thetaFoldr θ (fun j ↦ thetaDigit θ j x) n 0) atTop (𝓝 x) := by
    let a : ℕ → ℕ := fun j ↦ thetaDigit θ j x
    have ha : ∀ n j, 1 ≤ j → j ≤ n → m ≤ a j := fun _ j hj _ ↦ hdig j hj
    have hdiff : ∀ n : ℕ, |thetaFoldr θ a n 0 - x| ≤ θ * (1 / 2 : ℝ) ^ n := by
      intro n
      have hx_eq : x = thetaFoldr θ a n ((thetaGaussMap θ)^[n] x) :=
        eq_thetaFoldr_of_iterate_ne_zero hθ hxIoc fun j _ ↦ (horbit j).1
      let t_n : ℝ := (thetaGaussMap θ)^[n] x / θ
      have ht_n_mem : t_n ∈ Set.Ico (0 : ℝ) 1 := by
        cases n with
        | zero =>
          simp only [t_n, Function.iterate_zero_apply]
          refine ⟨div_nonneg hxIoc.1.le hθ.le, (div_lt_one hθ).mpr (lt_of_le_of_ne hxIoc.2 ?_)⟩
          intro heq
          exact hx.ne_rat 1 (by simp [heq, div_self hθ.ne'])
        | succ k =>
          dsimp only [t_n]; rw [Function.iterate_succ_apply']
          have hico := thetaGaussMap_mem_Ico hθ ((thetaGaussMap θ)^[k] x)
          exact ⟨div_nonneg hico.1 hθ.le, (div_lt_one hθ).mpr hico.2⟩
      have h0_eq : thetaFoldr θ a n 0 = θ * genCylinderMap m a n 0 := by
        simpa only [zero_div] using thetaFoldr_eq_mul_genCylinderMap hθ hm hθm (ha n) le_rfl
      have hmul_tn : (thetaGaussMap θ)^[n] x = θ * t_n := by
        dsimp only [t_n]; field_simp [hθ.ne']
      have htn_eq : x = θ * genCylinderMap m a n t_n := by
        rw [hx_eq, hmul_tn, thetaFoldr_eq_mul_genCylinderMap hθ hm hθm (ha n)
          (mul_nonneg hθ.le ht_n_mem.1), mul_div_cancel_left₀ _ hθ.ne']
      rw [h0_eq, htn_eq, ← mul_sub, abs_mul, abs_of_pos hθ]
      refine mul_le_mul_of_nonneg_left ?_ hθ.le
      have hden0 : (0 : ℝ) < genDen m a n := Nat.cast_pos.mpr (genDen_pos hm (ha n))
      have hdent : (0 : ℝ) < (genDen m a n : ℝ) + t_n * (genDenPrev m a n : ℝ) :=
        genCylinderMap_den_pos hm (ha n) ht_n_mem.1
      rw [genCylinderMap_sub hm (ha n) ht_n_mem.1 le_rfl, zero_sub, mul_neg, neg_div, abs_neg,
        abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos (Nat.cast_pos.mpr hm),
        abs_of_nonneg ht_n_mem.1, zero_mul, add_zero, abs_of_pos (mul_pos hden0 hdent)]
      have hq : (m : ℝ) ^ n ≤ (genDen m a n : ℝ) := by exact_mod_cast pow_le_genDen (ha n)
      have hq_2 : (2 : ℝ) ^ n ≤ (genDen m a n : ℝ) :=
        le_trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm2) n) hq
      have hden_ge : (genDen m a n : ℝ) ^ 2 ≤
          (genDen m a n : ℝ) * ((genDen m a n : ℝ) + t_n * (genDenPrev m a n : ℝ)) := by
        have htq : 0 ≤ t_n * (genDenPrev m a n : ℝ) := mul_nonneg ht_n_mem.1 (Nat.cast_nonneg _)
        nlinarith [hden0]
      calc (m : ℝ) ^ n * t_n /
              ((genDen m a n : ℝ) * ((genDen m a n : ℝ) + t_n * (genDenPrev m a n : ℝ)))
          ≤ (m : ℝ) ^ n * 1 / ((genDen m a n : ℝ) ^ 2) := by
            gcongr; exact ht_n_mem.2.le
        _ ≤ (genDen m a n : ℝ) / (genDen m a n : ℝ) ^ 2 := by gcongr; simpa using hq
        _ = 1 / (genDen m a n : ℝ) := by rw [sq, div_mul_eq_div_div, div_self hden0.ne']
        _ ≤ 1 / (2 : ℝ) ^ n := one_div_le_one_div_of_le (by positivity) hq_2
        _ = (1 / 2 : ℝ) ^ n := by rw [one_div_pow]
    rw [Metric.tendsto_atTop]; intro ε hε
    have hpow : Tendsto (fun n : ℕ ↦ θ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul θ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hθ.le (by positivity))] at hdist
    rw [Real.dist_eq]; exact (hdiff n).trans_lt hdist
  exact ⟨horbit, hdig, htend, fun d hd hdt ↦ theta_expansion_unique hθ hm hθm hx hd hdt⟩

end ThetaExpansion

/-! ### 3. Exact Digit Distribution and Divergence of Mean -/

section DigitDistribution

/-- Exact rank-1 cylinder and stationary digit probability: for `1 ≤ n` and `m ≤ i`,
`(thetaGaussMeasure θ).real {x | thetaDigit θ n x = i} =
Real.log (1 + 1 / (i * (i + 2))) / Real.log (1 + θ ^ 2)`. -/
theorem thetaGaussMeasure_real_thetaDigit_eq {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi : m ≤ i) :
    (thetaGaussMeasure θ).real {x | thetaDigit θ n x = i} =
      Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) / Real.log (1 + θ ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hi1 : 1 ≤ i := hm.trans hi
  have hpre : (fun y : ℝ ↦ θ * y) ⁻¹' {x | thetaDigit θ (k + 1) x = i} =
      {y : ℝ | (genGaussDigit (m : ℝ) ((genGaussMap (m : ℝ))^[k] y)).toNat = i} := by
    ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, thetaDigit_succ_mul hθ hθm]
  have hinter :
      {y : ℝ | (genGaussDigit (m : ℝ) ((genGaussMap (m : ℝ))^[k] y)).toNat = i} ∩ Set.Icc 0 1 =
        {y : ℝ | y ∈ Set.Icc 0 1 ∧
          genGaussDigit (m : ℝ) ((genGaussMap (m : ℝ))^[k] y) = (i : ℤ)} := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨hy, hyIcc⟩ ↦ ⟨hyIcc, by omega⟩, fun ⟨hyIcc, hy⟩ ↦ ⟨by rw [hy]; simp, hyIcc⟩⟩
  have hmeas : MeasurableSet {x : ℝ | thetaDigit θ (k + 1) x = i} :=
    (MeasurableSet.of_discrete (s := {i})).preimage (measurable_thetaDigit θ (k + 1))
  rw [← (measurePreserving_mul_theta hθ hm hθm).measureReal_preimage hmeas.nullMeasurableSet,
    hpre, ← genGaussMeasure_real_inter_Icc, hinter,
    genGaussMeasure_real_genGaussDigit_iterate_eq hm k hi, hθm]

/-- Exact cylinder measure `(thetaGaussMeasure θ).real (thetaCylinder1 θ i)` for `m ≤ i`. -/
theorem thetaGaussMeasure_real_thetaCylinder1 {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {i : ℕ} (hi : m ≤ i) :
    (thetaGaussMeasure θ).real (thetaCylinder1 θ i) =
      Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) / Real.log (1 + θ ^ 2) := by
  have hset : thetaCylinder1 θ i = {x | thetaDigit θ 1 x = i} := by
    ext x; exact (thetaDigit_one_eq_iff_mem_thetaCylinder1 hθ (hm.trans hi) x).symm
  rw [hset]; exact thetaGaussMeasure_real_thetaDigit_eq hθ hm hθm le_rfl hi

/-- **Tail distribution of the digits**: for `0 < θ`, `1 ≤ m`, `θ ^ 2 = 1 / m`, `1 ≤ n`, and
`m ≤ k`, `(thetaGaussMeasure θ).real {x ∈ Set.Icc 0 θ | k ≤ thetaDigit θ n x} =
Real.log (1 + 1 / k) / Real.log (1 + θ ^ 2)`. -/
theorem thetaGaussMeasure_real_thetaDigit_ge {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : m ≤ k) :
    (thetaGaussMeasure θ).real {x ∈ Set.Icc 0 θ | k ≤ thetaDigit θ n x} =
      Real.log (1 + 1 / (k : ℝ)) / Real.log (1 + θ ^ 2) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk1 : 1 ≤ k := hm.trans hk
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hinter : {x ∈ Set.Icc 0 θ | k ≤ thetaDigit θ n x} =
      {x | k ≤ thetaDigit θ n x} ∩ Set.Icc 0 θ := by ext x; simp [and_comm]
  rw [hinter, thetaGaussMeasure_real_inter_Icc,
    show {x | k ≤ thetaDigit θ n x} = {x | thetaDigit θ n x ∈ Set.Ici k} from rfl,
    thetaGaussMeasure_real_thetaDigit_eq_first hθ hm hθm hn (Set.Ici k)]
  have hset1 : {x | thetaDigit θ 1 x ∈ Set.Ici k} = Set.Ioc 0 (1 / (θ * (k : ℝ))) := by
    ext x; exact thetaDigit_one_ge_iff_mem_Ioc hθ hk1 x
  have hpre : (fun y : ℝ ↦ θ * y) ⁻¹' Set.Ioc 0 (1 / (θ * (k : ℝ))) =
      Set.Ioc 0 ((m : ℝ) / (k : ℝ)) := by
    ext y; simp only [Set.mem_preimage, Set.mem_Ioc]
    have hθ2 : θ ^ 2 * (m : ℝ) = 1 := by rw [hθm, one_div_mul_cancel hmpos.ne']
    constructor
    · rintro ⟨hy0, hyk⟩
      refine ⟨(mul_pos_iff_of_pos_left hθ).mp hy0, (le_div_iff₀ hkpos).mpr ?_⟩
      have h1 := (le_div_iff₀ (mul_pos hθ hkpos)).mp hyk
      nlinarith
    · rintro ⟨hy0, hyk⟩
      refine ⟨mul_pos hθ hy0, (le_div_iff₀ (mul_pos hθ hkpos)).mpr ?_⟩
      have h1 := (le_div_iff₀ hkpos).mp hyk
      nlinarith
  rw [hset1, ← (measurePreserving_mul_theta hθ hm hθm).measureReal_preimage
      measurableSet_Ioc.nullMeasurableSet,
    hpre, genGaussMeasure_real_Ioc hmpos le_rfl (div_nonneg hmpos.le hkpos.le)
      ((div_le_one hkpos).mpr (by exact_mod_cast hk)),
    genGaussCDF_zero, sub_zero, genGaussCDF_def, hθm]
  congr 2; field_simp [hmpos.ne', hkpos.ne']

/-- Unconstrained-domain version of `thetaGaussMeasure_real_thetaDigit_ge`:
`(thetaGaussMeasure θ).real {x | k ≤ thetaDigit θ n x} =
Real.log (1 + 1 / k) / Real.log (1 + θ ^ 2)`. -/
theorem thetaGaussMeasure_real_thetaDigit_ge_univ {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : m ≤ k) :
    (thetaGaussMeasure θ).real {x | k ≤ thetaDigit θ n x} =
      Real.log (1 + 1 / (k : ℝ)) / Real.log (1 + θ ^ 2) := by
  rw [← thetaGaussMeasure_real_inter_Icc, show {x | k ≤ thetaDigit θ n x} ∩ Set.Icc 0 θ =
    {x ∈ Set.Icc 0 θ | k ≤ thetaDigit θ n x} by ext x; simp [and_comm]]
  exact thetaGaussMeasure_real_thetaDigit_ge hθ hm hθm hn hk

/-- Strict-tail digit probability `(thetaGaussMeasure θ).real {x | k < thetaDigit θ n x}` for
`m ≤ k + 1`. -/
theorem thetaGaussMeasure_real_thetaDigit_gt {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : m ≤ k + 1) :
    (thetaGaussMeasure θ).real {x | k < thetaDigit θ n x} =
      Real.log (1 + 1 / ((k : ℝ) + 1)) / Real.log (1 + θ ^ 2) := by
  have heq : {x | k < thetaDigit θ n x} = {x | k + 1 ≤ thetaDigit θ n x} := rfl
  rw [heq, thetaGaussMeasure_real_thetaDigit_ge_univ hθ hm hθm hn hk, Nat.cast_add, Nat.cast_one]

/-- Upper tail bound `(thetaGaussMeasure θ).real {x | k < thetaDigit θ n x} ≤
(1 / Real.log (1 + θ ^ 2)) * (1 / k)` for `1 ≤ k` and `m ≤ k + 1`. -/
theorem thetaGaussMeasure_real_thetaDigit_gt_le {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hk : m ≤ k + 1) :
    (thetaGaussMeasure θ).real {x | k < thetaDigit θ n x} ≤
      (1 / Real.log (1 + θ ^ 2)) * (1 / (k : ℝ)) := by
  have hlog_pos : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hlog_ub : Real.log (1 + 1 / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((k : ℝ) + 1))]
  have hdiv_le : 1 / ((k : ℝ) + 1) ≤ 1 / (k : ℝ) :=
    one_div_le_one_div_of_le hkpos (by linarith)
  rw [thetaGaussMeasure_real_thetaDigit_gt hθ hm hθm hn hk, div_eq_mul_inv, mul_comm,
    one_div (Real.log (1 + θ ^ 2))]
  exact mul_le_mul_of_nonneg_left (hlog_ub.trans hdiv_le) (inv_nonneg.mpr hlog_pos.le)

/-- Quotient convergence `(thetaGaussMeasure θ).real {x ∈ [0, θ] | k ≤ thetaDigit θ 1 x} /
((1 / Real.log (1 + θ ^ 2)) * (1 / k)) → 1` as `k → ∞`. -/
theorem thetaGaussMeasure_real_thetaDigit_ge_tendsto_one {θ : ℝ} (hθ : 0 < θ) {m : ℕ}
    (hm : 1 ≤ m) (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    Tendsto
      (fun k : ℕ ↦
        (thetaGaussMeasure θ).real {x ∈ Set.Icc 0 θ | k ≤ thetaDigit θ 1 x} /
          ((1 / Real.log (1 + θ ^ 2)) * (1 / (k : ℝ))))
      atTop (𝓝 1) := by
  have hlog_pos : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  have hev : (fun k : ℕ ↦
      (thetaGaussMeasure θ).real {x ∈ Set.Icc 0 θ | k ≤ thetaDigit θ 1 x} /
        ((1 / Real.log (1 + θ ^ 2)) * (1 / (k : ℝ)))) =ᶠ[atTop]
      fun k : ℕ ↦ Real.log (1 + 1 / (k : ℝ)) / (1 / (k : ℝ)) := by
    refine eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (hm.trans hk)
    dsimp only
    rw [thetaGaussMeasure_real_thetaDigit_ge hθ hm hθm le_rfl hk]
    field_simp [hlog_pos.ne', hkpos.ne']
  rw [tendsto_congr' hev]
  have hlo : Tendsto (fun k : ℕ ↦ 1 / (1 + 1 / (k : ℝ))) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    convert (tendsto_const_nhds (x := (1 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv) (by norm_num)
    simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1k : 0 < 1 / (k : ℝ) := one_div_pos.mpr hkpos
    have hpos : 0 < 1 + 1 / (k : ℝ) := by linarith
    have hlog_lb := Real.one_sub_inv_le_log_of_pos hpos
    have hsub : 1 - (1 + 1 / (k : ℝ))⁻¹ = (1 / (k : ℝ)) / (1 + 1 / (k : ℝ)) := by
      field_simp [hpos.ne']; ring
    rw [hsub] at hlog_lb
    rw [le_div_iff₀ h1k]
    calc (1 / (1 + 1 / (k : ℝ))) * (1 / (k : ℝ)) = (1 / (k : ℝ)) / (1 + 1 / (k : ℝ)) := by ring
      _ ≤ Real.log (1 + 1 / (k : ℝ)) := hlog_lb
  · refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have h1k : 0 < 1 / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hk)
    rw [div_le_one h1k]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 1 / (k : ℝ))]

open scoped Asymptotics in
/-- **Asymptotic tail equivalence**:
`(thetaGaussMeasure θ).real {x ∈ [0, θ] | k ≤ thetaDigit θ 1 x} ~[atTop]
(1 / Real.log (1 + θ ^ 2)) * (1 / k)`. -/
theorem thetaGaussMeasure_real_thetaDigit_ge_isEquivalent {θ : ℝ} (hθ : 0 < θ) {m : ℕ}
    (hm : 1 ≤ m) (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    (fun k : ℕ ↦ (thetaGaussMeasure θ).real {x ∈ Set.Icc 0 θ | k ≤ thetaDigit θ 1 x}) ~[atTop]
      fun k : ℕ ↦ (1 / Real.log (1 + θ ^ 2)) * (1 / (k : ℝ)) := by
  have hlog_pos : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  have hnz : ∀ᶠ k : ℕ in atTop, (1 / Real.log (1 + θ ^ 2)) * (1 / (k : ℝ)) ≠ 0 :=
    eventually_atTop.mpr ⟨1, fun k hk ↦
      mul_ne_zero (one_div_ne_zero hlog_pos.ne') (one_div_ne_zero (Nat.cast_pos.mpr hk).ne')⟩
  exact (Asymptotics.isEquivalent_iff_tendsto_one hnz).mpr
    (thetaGaussMeasure_real_thetaDigit_ge_tendsto_one hθ hm hθm)

/-- **Divergence of the digit mean**: the first digit `thetaDigit θ 1` is not integrable with
respect to `thetaGaussMeasure θ`. -/
theorem not_integrable_thetaDigit_one {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    ¬ Integrable (fun x ↦ (thetaDigit θ 1 x : ℝ)) (thetaGaussMeasure θ) := by
  intro hint
  have hlog_pos : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  have h_sum_le : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, ((i + (m + 2) : ℕ) : ℝ)⁻¹ ≤
        2 * Real.log (1 + θ ^ 2) * ∫ x, (thetaDigit θ 1 x : ℝ) ∂(thetaGaussMeasure θ) := by
    intro N
    have hshift :
        ∑ i ∈ Finset.range N, ((i + (m + 2) : ℕ) : ℝ)⁻¹ =
          ∑ j ∈ Finset.Ico m (m + N), (1 / ((j : ℝ) + 2) : ℝ) := by
      rw [← Nat.Ico_zero_eq_range,
        show ∑ j ∈ Finset.Ico m (m + N), (1 / ((j : ℝ) + 2) : ℝ) =
          ∑ j ∈ Finset.Ico (0 + m) (N + m), (1 / ((j : ℝ) + 2) : ℝ) by
            simp only [zero_add, Nat.add_comm m N],
        ← Finset.sum_Ico_add' (fun j : ℕ ↦ (1 / ((j : ℝ) + 2) : ℝ)) 0 N m]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; rw [one_div]; ring_nf
    have hterm : ∀ j ∈ Finset.Ico m (m + N), (1 / ((j : ℝ) + 2) : ℝ) ≤
        2 * Real.log (1 + θ ^ 2) * ((j : ℝ) * (thetaGaussMeasure θ).real (thetaCylinder1 θ j)) := by
      intro j hj
      have hjm : m ≤ j := (Finset.mem_Ico.mp hj).1
      have hj1 : 1 ≤ j := hm.trans hjm
      have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
      let u : ℝ := 1 / ((j : ℝ) * ((j : ℝ) + 2))
      have hu_pos : 0 < u := one_div_pos.mpr (by positivity)
      have hu_le : u ≤ 1 := by
        dsimp only [u]; rw [one_div, inv_le_one₀ (by positivity)]
        nlinarith [show (1 : ℝ) ≤ j by exact_mod_cast hj1]
      have hlog_lb : u / 2 ≤ Real.log (1 + u) := by
        have h1u : 0 < 1 + u := by linarith
        have h1 := Real.one_sub_inv_le_log_of_pos h1u
        rw [show 1 - (1 + u)⁻¹ = u / (1 + u) by field_simp [h1u.ne']; ring] at h1
        exact (div_le_div_of_nonneg_left hu_pos.le h1u (by linarith)).trans h1
      rw [thetaGaussMeasure_real_thetaCylinder1 hθ hm hθm hjm]
      have hcal : 2 * Real.log (1 + θ ^ 2) *
          ((j : ℝ) * (Real.log (1 + u) / Real.log (1 + θ ^ 2))) =
          2 * (j : ℝ) * Real.log (1 + u) := by field_simp [hlog_pos.ne']
      rw [hcal]
      calc 1 / ((j : ℝ) + 2) = 2 * (j : ℝ) * (u / 2) := by
            dsimp only [u]; field_simp [hjpos.ne', show (j : ℝ) + 2 ≠ 0 by positivity]
        _ ≤ 2 * (j : ℝ) * Real.log (1 + u) := mul_le_mul_of_nonneg_left hlog_lb (by positivity)
    have hsum_cyl :
        ∑ j ∈ Finset.Ico m (m + N), (j : ℝ) * (thetaGaussMeasure θ).real (thetaCylinder1 θ j) =
          ∫ x in (⋃ j ∈ Finset.Ico m (m + N), thetaCylinder1 θ j),
            (thetaDigit θ 1 x : ℝ) ∂(thetaGaussMeasure θ) := by
      rw [integral_biUnion_finset (Finset.Ico m (m + N))
        (fun j _ ↦ measurableSet_thetaCylinder1 θ j)
        (fun i _ j _ hij ↦ pairwise_disjoint_thetaCylinder1 hθ hij)
        (fun _ _ ↦ hint.integrableOn)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := hm.trans (Finset.mem_Ico.mp hj).1
      have hcongr : Set.EqOn (fun x ↦ (thetaDigit θ 1 x : ℝ)) (fun _ ↦ (j : ℝ))
          (thetaCylinder1 θ j) := fun x hx ↦ by
        dsimp only; rw [(thetaDigit_one_eq_iff_mem_thetaCylinder1 hθ hj1 x).mpr hx]
      rw [setIntegral_congr_fun (measurableSet_thetaCylinder1 θ j) hcongr, setIntegral_const,
        smul_eq_mul, mul_comm]
    have hU_le :
        ∫ x in (⋃ j ∈ Finset.Ico m (m + N), thetaCylinder1 θ j),
          (thetaDigit θ 1 x : ℝ) ∂(thetaGaussMeasure θ) ≤
          ∫ x, (thetaDigit θ 1 x : ℝ) ∂(thetaGaussMeasure θ) :=
      setIntegral_le_integral hint (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    calc ∑ i ∈ Finset.range N, ((i + (m + 2) : ℕ) : ℝ)⁻¹
        = ∑ j ∈ Finset.Ico m (m + N), (1 / ((j : ℝ) + 2) : ℝ) := hshift
      _ ≤ ∑ j ∈ Finset.Ico m (m + N),
            2 * Real.log (1 + θ ^ 2) *
              ((j : ℝ) * (thetaGaussMeasure θ).real (thetaCylinder1 θ j)) :=
          Finset.sum_le_sum hterm
      _ = 2 * Real.log (1 + θ ^ 2) *
            ∑ j ∈ Finset.Ico m (m + N),
              (j : ℝ) * (thetaGaussMeasure θ).real (thetaCylinder1 θ j) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * Real.log (1 + θ ^ 2) * ∫ x, (thetaDigit θ 1 x : ℝ) ∂(thetaGaussMeasure θ) := by
          rw [hsum_cyl]; exact mul_le_mul_of_nonneg_left hU_le (by positivity)
  have hsumm : Summable (fun i : ℕ ↦ ((i + (m + 2) : ℕ) : ℝ)⁻¹) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) h_sum_le
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (m + 2)).mp hsumm)

end DigitDistribution

/-! ### 4. Non-Vacuity Witness -/

section Witness

/-- Concrete intended-domain witness at $m = 2$, $\theta = 1 / \sqrt{2}$: $\theta \in (0, 1)$,
$\theta^2 = 1/2$, $\gamma_\theta$ is a probability measure, $(T_\theta, \gamma_\theta)$ is ergodic,
and $\ell_1 \notin L^1(\gamma_\theta)$. -/
theorem theta_expansion_system_witness :
    let θ : ℝ := 1 / Real.sqrt 2
    0 < θ ∧ θ < 1 ∧ θ ^ 2 = 1 / (2 : ℝ) ∧ IsProbabilityMeasure (thetaGaussMeasure θ) ∧
      Ergodic (thetaGaussMap θ) (thetaGaussMeasure θ) ∧
      ¬ Integrable (fun x ↦ (thetaDigit θ 1 x : ℝ)) (thetaGaussMeasure θ) := by
  let θ : ℝ := 1 / Real.sqrt 2
  have hsqrt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hθ_pos : 0 < θ := one_div_pos.mpr (zero_lt_one.trans hsqrt)
  have hθ_lt : θ < 1 := (div_lt_one (zero_lt_one.trans hsqrt)).mpr hsqrt
  have hθm : θ ^ 2 = 1 / (2 : ℝ) := by
    dsimp only [θ]; rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  exact ⟨hθ_pos, hθ_lt, hθm, isProbabilityMeasure_thetaGaussMeasure hθ_pos,
    ergodic_thetaGaussMap hθ_pos (by decide : 1 ≤ 2) hθm,
    not_integrable_thetaDigit_one hθ_pos (by decide : 1 ≤ 2) hθm⟩

end Witness

end Papers.arxiv_2601_13296
