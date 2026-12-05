module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Diao, "Counterexamples for BFGS-type
   methods under arbitrary strong Wolfe constants", arXiv:2609.09686,
   https://arxiv.org/abs/2609.09686v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2609_09686.GlobalObjective
public import Papers.arxiv_2609_09686.LineSearch

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Heading Lock, Parameter Calibration, and Orbit Line-Search Verification

Formalization of orbital Class $\mathcal C$ direction properties and the single-step heading lock
(`\label{lem:orbit}(iii)`), the center-of-mass sweep range
(`\label{lem:admissible}(ii)`), parameter calibration, full line-search
verification and Class $\mathcal C$ trajectory induction along the discrete orbit
(`\label{lem:steps}` and Section 5.2), Zoutendijk series convergence with unit gradient norms,
gradient Lipschitz scaling, sublevel-set unboundedness, and benchmark parameter instantiation from
Rui Diao, *Counterexamples for BFGS-type methods under arbitrary strong Wolfe constants*
(`main.tex`, `arXiv:2609.09686`), proved under standard Lean axioms.

## Main declarations

- **Orbital Class $\mathcal C$, heading lock, and center-of-mass sweep**:
  `not_exists_isClassCDirection_fin1`, `isClassCDirection_stepDir_succ`, `heading_lock`,
  `heading_lock_norm`, `image_centerOfMass_Icc`.
- **Parameter calibration and counterexample objective**:
  `calibratedRatio`, `calibratedDelta`, `calibratedSplit`, `calibratedSplit_mem_Ioo`,
  `centerOfMass_calibratedSplit`, `centerOfMass_eq_calibratedRatio_iff`, `counterexampleObj`,
  `contDiff_counterexampleObj`, `bddBelow_range_counterexampleObj`,
  `lipschitzWith_gradient_counterexampleObj`, `counterexampleObj_orbitPt`,
  `gradient_counterexampleObj_orbitPt`, `norm_gradient_counterexampleObj_orbitPt`,
  `armijoRatio_counterexampleObj`, `strict_goldstein_counterexampleObj`,
  `exists_calibrated_parameters`.
- **Line-search verification and Class $\mathcal C$ trajectory reproduction**:
  `counterexampleObj_stepDir_eq_axialProfile`, `counterexampleObj_stepDir_eq_vertexQuad`,
  `inner_gradient_counterexampleObj_stepDir_pos`, `isFirstLocalMin_counterexampleObj_stepDir`,
  `not_isMinOn_counterexampleObj_stepDir`, `satisfiesGoldsteinStep_counterexampleObj`,
  `satisfiesArmijoStep_counterexampleObj`, `satisfiesStrongWolfeStep_counterexampleObj`,
  `satisfiesWeakWolfeStep_counterexampleObj`, `orbit_step_line_search`,
  `IsClassCTrajectory.eq_orbitPt_of_prescribed`, `IsClassCTrajectory.counterexampleObj_eq_orbitPt`.
- **Zoutendijk mechanism, Lipschitz scaling, sublevel unboundedness, and benchmark parameters**:
  `summable_zoutendijk_counterexampleObj`, `lipschitzConst_counterexampleObj_le`,
  `not_isBounded_sublevel_counterexampleObj`, `calibratedDelta_one_tenth_nine_tenths`,
  `calibratedRatio_one_tenth_nine_tenths`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.09686`):
- 1D impossibility remark (`line 69`): `not_exists_isClassCDirection_fin1`.
- `\label{lem:orbit}(iii)` (`lines 269–299`): `isClassCDirection_stepDir_succ`.
- `\label{lem:heading}` (`lines 303–320`): `heading_lock`, `heading_lock_norm`.
- `\label{lem:admissible}(ii)` onto sweep (`line 630`): `image_centerOfMass_Icc`.
- `\label{eq:rhodef}`, `\label{lem:armijo}`
  (`lines 1112–1157`): `calibratedRatio`, `calibratedDelta`, `calibratedSplit`,
  `calibratedSplit_mem_Ioo`, `centerOfMass_calibratedSplit`, `counterexampleObj`,
  `armijoRatio_counterexampleObj`, `strict_goldstein_counterexampleObj`,
  `exists_calibrated_parameters`.
- `\label{lem:steps}` and trajectory induction (`lines 1162–1213`):
  `counterexampleObj_stepDir_eq_axialProfile`, `counterexampleObj_stepDir_eq_vertexQuad`,
  `isFirstLocalMin_counterexampleObj_stepDir`, `not_isMinOn_counterexampleObj_stepDir`,
  `orbit_step_line_search`, `IsClassCTrajectory.counterexampleObj_eq_orbitPt`.
- Zoutendijk mechanism (`lines 65–68, 1215–1221`): `summable_zoutendijk_counterexampleObj`.
- Numerical benchmark parameters (`line 1227`): `calibratedDelta_one_tenth_nine_tenths`,
  `calibratedRatio_one_tenth_nine_tenths`.
- Gradient Lipschitz scaling and unbounded sublevel sets (`lines 1267–1276`):
  `lipschitzConst_counterexampleObj_le`, `not_isBounded_sublevel_counterexampleObj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09686

noncomputable section

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Orbital Class $\mathcal C$, Heading Lock, and Center-of-Mass Sweep -/

/-- In dimension `1`, no direction can satisfy the Class $\mathcal C$ conjugacy and strict descent
conditions when the secant difference `y` is nonzero. -/
theorem not_exists_isClassCDirection_fin1 {y gNext : EuclideanSpace ℝ (Fin 1)} (hy : y ≠ 0) :
    ¬ ∃ d : EuclideanSpace ℝ (Fin 1), IsClassCDirection y gNext d := by
  rintro ⟨d, hd⟩
  have hd_ne : d ≠ 0 := by
    intro h0
    have hdesc := hd.descent
    rw [h0, inner_zero_left] at hdesc
    exact lt_irrefl 0 hdesc
  exact not_exists_nonzero_orthogonal_fin1 hy ⟨d, hd_ne, hd.conj⟩

/-- Each next unit step `stepDir (k + 1)` of the discrete orbit satisfies the Class $\mathcal C$
conjugacy and strict descent conditions with respect to `secantDiff k` and `orbitGrad (k + 1)`. -/
theorem isClassCDirection_stepDir_succ (k : ℕ) :
    IsClassCDirection (secantDiff k) (orbitGrad (k + 1)) (stepDir (k + 1)) := by
  rw [isClassCDirection_iff]
  exact ⟨inner_stepDir_succ_secantDiff k, inner_stepDir_succ_orbitGrad_succ k⟩

/-- Single-step heading lock: if a Class $\mathcal C$ method applied to an objective `f` with
prescribed vertex gradients `gradient f (orbitPt j) = orbitGrad j` (`j ≤ k + 1`) has visited the
orbit vertices `x j = orbitPt j` (`j ≤ k + 1`) using positive multiples `d j` of `stepDir j`
(`j ≤ k`), then the `k`-th step satisfies exact orthogonality
`inner ℝ (gradient f (x (k + 1))) (d k) = 0` and the next direction `d (k + 1)` lies on the open
ray `ℝ_{>0} • stepDir (k + 1)`. -/
theorem heading_lock (k : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x d : ℕ → EuclideanSpace ℝ (Fin 2))
    (hx : ∀ j ≤ k + 1, x j = orbitPt j)
    (hg : ∀ j ≤ k + 1, gradient f (orbitPt j) = orbitGrad j)
    (hd : ∀ j ≤ k, ∃ c : ℝ, 0 < c ∧ d j = c • stepDir j)
    (hC : inner ℝ (gradient f (x (k + 1))) (d k) = 0 →
      IsClassCDirection (gradient f (x (k + 1)) - gradient f (x k))
        (gradient f (x (k + 1))) (d (k + 1))) :
    inner ℝ (gradient f (x (k + 1))) (d k) = 0 ∧
      ∃ c : ℝ, 0 < c ∧ d (k + 1) = c • stepDir (k + 1) := by
  obtain ⟨c, _, hdk⟩ := hd k le_rfl
  have hgk1 : gradient f (x (k + 1)) = orbitGrad (k + 1) := by
    rw [hx (k + 1) le_rfl, hg (k + 1) le_rfl]
  have hgk : gradient f (x k) = orbitGrad k := by
    rw [hx k (Nat.le_succ k), hg k (Nat.le_succ k)]
  have horth : inner ℝ (gradient f (x (k + 1))) (d k) = 0 := by
    rw [hgk1, hdk, real_inner_smul_right, inner_orbitGrad_succ_stepDir, mul_zero]
  refine ⟨horth, ?_⟩
  have hdir : IsClassCDirection (secantDiff k) (orbitGrad (k + 1)) (d (k + 1)) := by
    have hC' := hC horth
    rwa [hgk1, hgk, ← secantDiff_def] at hC'
  exact (conjugate_descent_ray_unique (secantDiff_ne_zero k)
    (not_orbitGrad_succ_eq_smul_secantDiff k)).2
      (stepDir (k + 1)) (d (k + 1)) (isClassCDirection_stepDir_succ k) hdir

private lemma eq_norm_smul_of_pos_smul {d : EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    (hd : ∃ c : ℝ, 0 < c ∧ d = c • stepDir k) :
    d = ‖d‖ • stepDir k ∧ 0 < ‖d‖ := by
  rcases hd with ⟨c, hc, rfl⟩
  have hn : ‖c • stepDir k‖ = c := by
    rw [norm_smul, norm_stepDir, mul_one, Real.norm_eq_abs, abs_of_pos hc]
  rw [hn]
  exact ⟨rfl, hc⟩

private lemma inv_norm_smul_eq_stepDir {d : EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    (hd : ∃ c : ℝ, 0 < c ∧ d = c • stepDir k) :
    (‖d‖⁻¹) • d = stepDir k := by
  obtain ⟨hd_eq, hpos⟩ := eq_norm_smul_of_pos_smul hd
  exact (congrArg (fun v ↦ (‖d‖⁻¹) • v) hd_eq).trans (inv_smul_smul₀ hpos.ne' (stepDir k))

/-- Norm-normalized form of `heading_lock`: every Class $\mathcal C$ method produces
`d (k + 1) = ‖d (k + 1)‖ • stepDir (k + 1)` with `0 < ‖d (k + 1)‖`. -/
theorem heading_lock_norm (k : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x d : ℕ → EuclideanSpace ℝ (Fin 2))
    (hx : ∀ j ≤ k + 1, x j = orbitPt j)
    (hg : ∀ j ≤ k + 1, gradient f (orbitPt j) = orbitGrad j)
    (hd : ∀ j ≤ k, ∃ c : ℝ, 0 < c ∧ d j = c • stepDir j)
    (hC : inner ℝ (gradient f (x (k + 1))) (d k) = 0 →
      IsClassCDirection (gradient f (x (k + 1)) - gradient f (x k))
        (gradient f (x (k + 1))) (d (k + 1))) :
    d (k + 1) = ‖d (k + 1)‖ • stepDir (k + 1) ∧ 0 < ‖d (k + 1)‖ :=
  eq_norm_smul_of_pos_smul (heading_lock k f x d hx hg hd hC).2

/-- The affine, strictly decreasing center-of-mass map `centerOfMass δ k` maps `[0, 1]`
surjectively onto `[centerOfMass δ k 1, centerOfMass δ k 0]` when `0 < δ ≤ 1 / 20`. -/
theorem image_centerOfMass_Icc {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ) :
    centerOfMass δ k '' Set.Icc (0 : ℝ) 1 =
      Set.Icc (centerOfMass δ k 1) (centerOfMass δ k 0) := by
  have hanti := (centerOfMass_strictAnti hδ0 hδ20 k).antitone
  have hlt : centerOfMass δ k 1 < centerOfMass δ k 0 :=
    centerOfMass_strictAnti hδ0 hδ20 k zero_lt_one
  ext y
  constructor
  · rintro ⟨lam, ⟨h0, h1⟩, rfl⟩
    exact ⟨hanti h1, hanti h0⟩
  · rintro ⟨hy1, hy0⟩
    have hden : 0 < centerOfMass δ k 0 - centerOfMass δ k 1 := sub_pos.mpr hlt
    refine ⟨(centerOfMass δ k 0 - y) / (centerOfMass δ k 0 - centerOfMass δ k 1),
      ⟨div_nonneg (sub_nonneg.mpr hy0) hden.le,
        (div_le_one hden).mpr (by linarith)⟩, ?_⟩
    rw [centerOfMass_affine]
    field_simp [hden.ne']
    ring

/-! ### 2. Parameter Calibration and Calibrated Counterexample Objective -/

/-- Target Armijo decrease ratio `ρ = (c₁ + c₂) / 2` centered in `(c₁, c₂)`. -/
def calibratedRatio (c₁ c₂ : ℝ) : ℝ := (c₁ + c₂) / 2

/-- Definitional unfolding of `calibratedRatio`. -/
theorem calibratedRatio_def (c₁ c₂ : ℝ) : calibratedRatio c₁ c₂ = (c₁ + c₂) / 2 := by
  rw [calibratedRatio]

/-- Strict inclusion `calibratedRatio c₁ c₂ ∈ (c₁, c₂)` whenever `c₁ < c₂`. -/
theorem calibratedRatio_mem_Ioo {c₁ c₂ : ℝ} (hc₁₂ : c₁ < c₂) :
    calibratedRatio c₁ c₂ ∈ Set.Ioo c₁ c₂ := by
  rw [calibratedRatio_def]
  exact ⟨by linarith, by linarith⟩

/-- Calibrated uniform tubular collar width `δ = min (1 / 20) (min (c₁ / 6) ((1 - c₂) / 6))`. -/
def calibratedDelta (c₁ c₂ : ℝ) : ℝ :=
  min (1 / 20) (min (c₁ / 6) ((1 - c₂) / 6))

/-- Definitional unfolding of `calibratedDelta`. -/
theorem calibratedDelta_def (c₁ c₂ : ℝ) :
    calibratedDelta c₁ c₂ = min (1 / 20) (min (c₁ / 6) ((1 - c₂) / 6)) := by
  rw [calibratedDelta]

/-- Strict positivity `0 < calibratedDelta c₁ c₂` for `0 < c₁` and `c₂ < 1`. -/
theorem calibratedDelta_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) :
    0 < calibratedDelta c₁ c₂ := by
  rw [calibratedDelta_def]
  exact lt_min (by norm_num) (lt_min (by linarith) (by linarith))

/-- Geometric admissibility bound `calibratedDelta c₁ c₂ ≤ 1 / 20`. -/
theorem calibratedDelta_le_one_div_twenty (c₁ c₂ : ℝ) :
    calibratedDelta c₁ c₂ ≤ 1 / 20 := by
  rw [calibratedDelta_def]
  exact min_le_left _ _

/-- Left calibration bound `6 * calibratedDelta c₁ c₂ ≤ c₁`. -/
theorem six_mul_calibratedDelta_le_left (c₁ c₂ : ℝ) :
    6 * calibratedDelta c₁ c₂ ≤ c₁ := by
  have h : calibratedDelta c₁ c₂ ≤ c₁ / 6 := by
    rw [calibratedDelta_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  linarith

/-- Right calibration bound `6 * calibratedDelta c₁ c₂ ≤ 1 - c₂`. -/
theorem six_mul_calibratedDelta_le_one_sub_right (c₁ c₂ : ℝ) :
    6 * calibratedDelta c₁ c₂ ≤ 1 - c₂ := by
  have h : calibratedDelta c₁ c₂ ≤ (1 - c₂) / 6 := by
    rw [calibratedDelta_def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  linarith

/-- Calibrated axial-curvature split parameter `λ_k = (r_k(0) - ρ) / (r_k(0) - r_k(1))` on
segment `k`. -/
def calibratedSplit (c₁ c₂ : ℝ) (k : ℕ) : ℝ :=
  (centerOfMass (calibratedDelta c₁ c₂) k 0 - calibratedRatio c₁ c₂) /
    (centerOfMass (calibratedDelta c₁ c₂) k 0 - centerOfMass (calibratedDelta c₁ c₂) k 1)

/-- Definitional unfolding of `calibratedSplit`. -/
theorem calibratedSplit_def (c₁ c₂ : ℝ) (k : ℕ) :
    calibratedSplit c₁ c₂ k =
      (centerOfMass (calibratedDelta c₁ c₂) k 0 - calibratedRatio c₁ c₂) /
        (centerOfMass (calibratedDelta c₁ c₂) k 0 -
          centerOfMass (calibratedDelta c₁ c₂) k 1) := by
  rw [calibratedSplit]

/-- For `0 < c₁ < c₂ < 1`, every split parameter `calibratedSplit c₁ c₂ k` lies strictly in
`(0, 1)`. -/
theorem calibratedSplit_mem_Ioo {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (k : ℕ) : calibratedSplit c₁ c₂ k ∈ Set.Ioo (0 : ℝ) 1 := by
  have hδ0 := calibratedDelta_pos hc₁ hc₂
  have hδ20 := calibratedDelta_le_one_div_twenty c₁ c₂
  have hr1 := centerOfMass_one_lt hδ0 hδ20 k
  have hr0 := centerOfMass_zero_gt hδ0 hδ20 k
  have h6L := six_mul_calibratedDelta_le_left c₁ c₂
  have h6R := six_mul_calibratedDelta_le_one_sub_right c₁ c₂
  have hρ := calibratedRatio_mem_Ioo hc₁₂
  have hden : 0 < centerOfMass (calibratedDelta c₁ c₂) k 0 -
      centerOfMass (calibratedDelta c₁ c₂) k 1 := by linarith
  rw [calibratedSplit_def]
  exact ⟨div_pos (by linarith [hρ.2]) hden, (div_lt_one hden).mpr (by linarith [hρ.1])⟩

/-- Closed-interval membership `calibratedSplit c₁ c₂ k ∈ [0, 1]` for `0 < c₁ < c₂ < 1`. -/
theorem calibratedSplit_mem_Icc {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (k : ℕ) : calibratedSplit c₁ c₂ k ∈ Set.Icc (0 : ℝ) 1 :=
  Ioo_subset_Icc_self (calibratedSplit_mem_Ioo hc₁ hc₁₂ hc₂ k)

/-- Exact center-of-mass realization `r_k(λ_k) = ρ` for `0 < c₁` and `c₂ < 1`. -/
theorem centerOfMass_calibratedSplit {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (k : ℕ) :
    centerOfMass (calibratedDelta c₁ c₂) k (calibratedSplit c₁ c₂ k) =
      calibratedRatio c₁ c₂ := by
  have hδ0 := calibratedDelta_pos hc₁ hc₂
  have hδ20 := calibratedDelta_le_one_div_twenty c₁ c₂
  have hlt := centerOfMass_strictAnti hδ0 hδ20 k zero_lt_one
  have hne : centerOfMass (calibratedDelta c₁ c₂) k 0 -
      centerOfMass (calibratedDelta c₁ c₂) k 1 ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [centerOfMass_affine, calibratedSplit_def]
  field_simp [hne]
  ring

/-- Uniqueness of the calibrated split parameter solving `r_k(lam) = ρ`. -/
theorem centerOfMass_eq_calibratedRatio_iff {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (k : ℕ) (lam : ℝ) :
    centerOfMass (calibratedDelta c₁ c₂) k lam = calibratedRatio c₁ c₂ ↔
      lam = calibratedSplit c₁ c₂ k := by
  have hδ0 := calibratedDelta_pos hc₁ hc₂
  have hδ20 := calibratedDelta_le_one_div_twenty c₁ c₂
  rw [← centerOfMass_calibratedSplit hc₁ hc₂ k]
  exact (centerOfMass_strictAnti hδ0 hδ20 k).injective.eq_iff

/-- The calibrated smooth counterexample objective function `f : ℝ² → ℝ` tailored to line-search
constants `(c₁, c₂)`. -/
def counterexampleObj (c₁ c₂ : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  globalObj (calibratedDelta c₁ c₂) (calibratedSplit c₁ c₂)

/-- Definitional unfolding of `counterexampleObj`. -/
theorem counterexampleObj_def (c₁ c₂ : ℝ) :
    counterexampleObj c₁ c₂ = globalObj (calibratedDelta c₁ c₂) (calibratedSplit c₁ c₂) := by
  rw [counterexampleObj]

/-- Smoothness (`ContDiff ℝ n`, including `(∞ : ℕ∞)`) of `counterexampleObj c₁ c₂` on `ℝ²` for
`0 < c₁` and `c₂ < 1`. -/
theorem contDiff_counterexampleObj {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) {n : ℕ∞} :
    ContDiff ℝ n (counterexampleObj c₁ c₂) := by
  rw [counterexampleObj_def]
  exact contDiff_globalObj (calibratedDelta_pos hc₁ hc₂)
    (calibratedDelta_le_one_div_twenty c₁ c₂) (calibratedSplit c₁ c₂)

/-- Global differentiability of `counterexampleObj c₁ c₂` on `ℝ²` for `0 < c₁` and `c₂ < 1`. -/
theorem differentiable_counterexampleObj {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) :
    Differentiable ℝ (counterexampleObj c₁ c₂) :=
  (contDiff_counterexampleObj hc₁ hc₂ (n := (1 : ℕ∞))).differentiable one_ne_zero

/-- Global lower boundedness of `counterexampleObj c₁ c₂` on `ℝ²` for `0 < c₁ < c₂ < 1`. -/
theorem bddBelow_range_counterexampleObj {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hc₂ : c₂ < 1) : BddBelow (Set.range (counterexampleObj c₁ c₂)) := by
  refine ⟨limitVal (calibratedDelta c₁ c₂) (calibratedSplit c₁ c₂) -
      2 * calibratedDelta c₁ c₂, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [counterexampleObj_def]
  exact limitVal_sub_le_globalObj (calibratedDelta_pos hc₁ hc₂)
    (calibratedDelta_le_one_div_twenty c₁ c₂) (calibratedSplit c₁ c₂)
    (calibratedSplit_mem_Icc hc₁ hc₁₂ hc₂) x

/-- Global Lipschitz continuity of `gradient (counterexampleObj c₁ c₂)` with constant
`globalHessConst / (calibratedDelta c₁ c₂) ^ 2` for `0 < c₁ < c₂ < 1`. -/
theorem lipschitzWith_gradient_counterexampleObj {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hc₂ : c₂ < 1) :
    LipschitzWith
      ⟨globalHessConst / (calibratedDelta c₁ c₂) ^ 2,
        div_nonneg globalHessConst_pos.le (sq_nonneg _)⟩
      (gradient (counterexampleObj c₁ c₂)) := by
  rw [counterexampleObj_def]
  exact lipschitzWith_gradient_globalObj (calibratedDelta_pos hc₁ hc₂)
    (calibratedDelta_le_one_div_twenty c₁ c₂) (calibratedSplit c₁ c₂)
    (calibratedSplit_mem_Icc hc₁ hc₁₂ hc₂)

/-- Vertex objective values `counterexampleObj c₁ c₂ (orbitPt k) = vertexVal ... k`. -/
theorem counterexampleObj_orbitPt {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (k : ℕ) :
    counterexampleObj c₁ c₂ (orbitPt k) =
      vertexVal (calibratedDelta c₁ c₂) (calibratedSplit c₁ c₂) k := by
  rw [counterexampleObj_def]
  exact globalObj_orbitPt (calibratedDelta_pos hc₁ hc₂)
    (calibratedDelta_le_one_div_twenty c₁ c₂) (calibratedSplit c₁ c₂) k

/-- Vertex gradient prescription `gradient (counterexampleObj c₁ c₂) (orbitPt k) = orbitGrad k`. -/
theorem gradient_counterexampleObj_orbitPt {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (k : ℕ) :
    gradient (counterexampleObj c₁ c₂) (orbitPt k) = orbitGrad k := by
  rw [counterexampleObj_def]
  exact gradient_globalObj_orbitPt (calibratedDelta_pos hc₁ hc₂)
    (calibratedDelta_le_one_div_twenty c₁ c₂) (calibratedSplit c₁ c₂) k

/-- Unit gradient norm `‖gradient (counterexampleObj c₁ c₂) (orbitPt k)‖ = 1` at every vertex. -/
theorem norm_gradient_counterexampleObj_orbitPt {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (k : ℕ) : ‖gradient (counterexampleObj c₁ c₂) (orbitPt k)‖ = 1 := by
  rw [gradient_counterexampleObj_orbitPt hc₁ hc₂ k, norm_orbitGrad]

/-- Every designed step from `orbitPt k` to `orbitPt (k + 1)` realizes the constant Armijo ratio
`(f(x_{k+1}) - f(x_k)) / ⟨∇f(x_k), s_k⟩ = (c₁ + c₂) / 2`. -/
theorem armijoRatio_counterexampleObj {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (k : ℕ) :
    (counterexampleObj c₁ c₂ (orbitPt (k + 1)) - counterexampleObj c₁ c₂ (orbitPt k)) /
      inner ℝ (gradient (counterexampleObj c₁ c₂) (orbitPt k)) (stepDir k) =
      calibratedRatio c₁ c₂ := by
  rw [counterexampleObj_orbitPt hc₁ hc₂ (k + 1), counterexampleObj_orbitPt hc₁ hc₂ k,
    gradient_counterexampleObj_orbitPt hc₁ hc₂ k, ← dirDeriv_def,
    armijoRatio_eq_centerOfMass (calibratedDelta_pos hc₁ hc₂)
      (calibratedDelta_le_one_div_twenty c₁ c₂) (calibratedSplit c₁ c₂) k,
    centerOfMass_calibratedSplit hc₁ hc₂ k]

/-- Both Goldstein inequalities (and in particular the Armijo inequality) hold strictly at every
orbit vertex `orbitPt k` along `stepDir k` for `0 < c₁ < c₂ < 1`. -/
theorem strict_goldstein_counterexampleObj {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hc₂ : c₂ < 1) (k : ℕ) :
    counterexampleObj c₁ c₂ (orbitPt k) +
        c₂ * inner ℝ (gradient (counterexampleObj c₁ c₂) (orbitPt k)) (stepDir k) <
      counterexampleObj c₁ c₂ (orbitPt k + stepDir k) ∧
    counterexampleObj c₁ c₂ (orbitPt k + stepDir k) <
      counterexampleObj c₁ c₂ (orbitPt k) +
        c₁ * inner ℝ (gradient (counterexampleObj c₁ c₂) (orbitPt k)) (stepDir k) := by
  rw [← orbitPt_succ k]
  have hη : inner ℝ (gradient (counterexampleObj c₁ c₂) (orbitPt k)) (stepDir k) < 0 := by
    rw [gradient_counterexampleObj_orbitPt hc₁ hc₂ k, ← dirDeriv_def]
    exact dirDeriv_neg k
  have hratio := armijoRatio_counterexampleObj hc₁ hc₂ k
  have hdiff : counterexampleObj c₁ c₂ (orbitPt (k + 1)) -
      counterexampleObj c₁ c₂ (orbitPt k) =
      calibratedRatio c₁ c₂ *
        inner ℝ (gradient (counterexampleObj c₁ c₂) (orbitPt k)) (stepDir k) := by
    exact (div_eq_iff hη.ne).mp hratio
  have hρ := calibratedRatio_mem_Ioo hc₁₂
  constructor <;> nlinarith [hρ.1, hρ.2]

/-- Existential parameter calibration statement: for any `0 < c₁ < c₂ < 1`, there exist a uniform
width `δ ∈ (0, 1 / 20]` and split parameters `lam k ∈ (0, 1)` such that every segment realizes the
Armijo ratio `(c₁ + c₂) / 2` and satisfies both Goldstein inequalities strictly. -/
theorem exists_calibrated_parameters {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hc₂ : c₂ < 1) :
    ∃ δ ≤ 1 / 20, 0 < δ ∧ ∃ lam : ℕ → ℝ, (∀ k, lam k ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ k, (vertexVal δ lam (k + 1) - vertexVal δ lam k) / dirDeriv k =
          calibratedRatio c₁ c₂ ∧
        vertexVal δ lam k + c₂ * dirDeriv k < vertexVal δ lam (k + 1) ∧
        vertexVal δ lam (k + 1) < vertexVal δ lam k + c₁ * dirDeriv k := by
  refine ⟨calibratedDelta c₁ c₂, calibratedDelta_le_one_div_twenty c₁ c₂,
    calibratedDelta_pos hc₁ hc₂, calibratedSplit c₁ c₂,
    calibratedSplit_mem_Ioo hc₁ hc₁₂ hc₂, fun k ↦ ?_⟩
  have hratio : (vertexVal (calibratedDelta c₁ c₂) (calibratedSplit c₁ c₂) (k + 1) -
      vertexVal (calibratedDelta c₁ c₂) (calibratedSplit c₁ c₂) k) / dirDeriv k =
      calibratedRatio c₁ c₂ := by
    rw [armijoRatio_eq_centerOfMass (calibratedDelta_pos hc₁ hc₂)
      (calibratedDelta_le_one_div_twenty c₁ c₂) (calibratedSplit c₁ c₂) k,
      centerOfMass_calibratedSplit hc₁ hc₂ k]
  have hstrict := strict_goldstein_counterexampleObj hc₁ hc₁₂ hc₂ k
  rw [← orbitPt_succ k, counterexampleObj_orbitPt hc₁ hc₂ k,
    counterexampleObj_orbitPt hc₁ hc₂ (k + 1), gradient_counterexampleObj_orbitPt hc₁ hc₂ k,
    ← dirDeriv_def] at hstrict
  exact ⟨hratio, hstrict⟩

/-! ### 3. Line-Search Verification Along the Orbit and Class $\mathcal C$ Reproduction -/

private lemma ray_pt_mem_segStrip {δ τ : ℝ} (hδ0 : 0 < δ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) : orbitPt k + τ • stepDir k ∈ segStrip δ k := by
  have htau : fermiTau k (orbitPt k + τ • stepDir k) = τ := by
    rw [fermiTau_def, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_stepDir, one_pow, mul_one]
  have hN : fermiN k (orbitPt k + τ • stepDir k) = 0 := by
    rw [fermiN_def, add_sub_cancel_left, real_inner_smul_left, inner_stepDir_normalDir, mul_zero]
  cases k with
  | zero =>
    rw [mem_segStrip_zero_iff, htau, hN, abs_zero]
    exact ⟨⟨by linarith [hτ.1], hτ.2⟩, hδ0⟩
  | succ m =>
    rw [mem_segStrip_succ_iff, htau, hN, abs_zero]
    exact ⟨hτ, hδ0⟩

/-- Along segment `k` (`τ ∈ [0, 1]`), `counterexampleObj c₁ c₂ (orbitPt k + τ • stepDir k)`
agrees with the 1D axial profile `axialProfile`. -/
theorem counterexampleObj_stepDir_eq_axialProfile {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    counterexampleObj c₁ c₂ (orbitPt k + τ • stepDir k) =
      axialProfile (calibratedDelta c₁ c₂) (calibratedSplit c₁ c₂) k τ := by
  have hδ0 := calibratedDelta_pos hc₁ hc₂
  have hδ20 := calibratedDelta_le_one_div_twenty c₁ c₂
  have hpoly : orbitPt k + τ • stepDir k ∈ orbitPolyline :=
    (mem_orbitPolyline_iff _).mpr ⟨k, (mem_orbitSegment_iff k _).mpr ⟨τ, hτ, rfl⟩⟩
  have htau : fermiTau k (orbitPt k + τ • stepDir k) = τ := by
    rw [fermiTau_def, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_stepDir, one_pow, mul_one]
  have hN : fermiN k (orbitPt k + τ • stepDir k) = 0 := by
    rw [fermiN_def, add_sub_cancel_left, real_inner_smul_left, inner_stepDir_normalDir, mul_zero]
  rw [counterexampleObj_def, globalObj_eq_tubeInterpolant_of_mem_orbitPolyline hδ0 hδ20 _ hpoly,
    tubeInterpolant_eq_stripExt hδ0 hδ20 _ k (ray_pt_mem_segStrip hδ0 hτ k),
    stripExt_def, htau, hN, stripTemplate_def]
  ring

private lemma ray_pt_mem_innerDisk {δ τ : ℝ} (k : ℕ)
    (hτ : τ ∈ Set.Ico (1 : ℝ) (1 + innerRadius δ)) :
    orbitPt k + τ • stepDir k ∈ Metric.ball (orbitPt (k + 1)) (innerRadius δ) := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : orbitPt k + τ • stepDir k - orbitPt (k + 1) = (τ - 1) • stepDir k := by
    rw [orbitPt_succ, sub_smul, one_smul]; abel
  rw [hsub, norm_smul, norm_stepDir, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hτ.1)]
  linarith [hτ.2]

/-- Immediately past `orbitPt (k + 1)` (`τ ∈ [1, 1 + r_∘)`), the ray enters the inner vertex disk
where `counterexampleObj c₁ c₂` coincides with the isotropic quadratic `vertexQuad (k + 1)`. -/
theorem counterexampleObj_stepDir_eq_vertexQuad {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Ico (1 : ℝ) (1 + innerRadius (calibratedDelta c₁ c₂))) :
    counterexampleObj c₁ c₂ (orbitPt k + τ • stepDir k) =
      vertexQuad (calibratedDelta c₁ c₂) (calibratedSplit c₁ c₂) (k + 1)
        (orbitPt (k + 1) + (τ - 1) • stepDir k) := by
  have hpt : orbitPt k + τ • stepDir k = orbitPt (k + 1) + (τ - 1) • stepDir k := by
    rw [orbitPt_succ, sub_smul, one_smul]; abel
  rw [counterexampleObj_def,
    globalObj_eq_vertexQuad_of_mem_innerDisk (calibratedDelta_pos hc₁ hc₂)
      (calibratedDelta_le_one_div_twenty c₁ c₂) (calibratedSplit c₁ c₂) (Nat.succ_pos k)
      (ray_pt_mem_innerDisk k hτ),
    ← hpt]

/-- Strictly past vertex `x_{k+1}` within the inner vertex disk (`τ ∈ (1, 1 + r_∘)`), the
directional derivative along `stepDir k` equals `vertexCurv (k + 1) * (τ - 1) > 0`. -/
theorem inner_gradient_counterexampleObj_stepDir_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (1 : ℝ) (1 + innerRadius (calibratedDelta c₁ c₂))) :
    inner ℝ (gradient (counterexampleObj c₁ c₂) (orbitPt k + τ • stepDir k)) (stepDir k) =
        vertexCurv (k + 1) * (τ - 1) ∧
      0 < inner ℝ (gradient (counterexampleObj c₁ c₂) (orbitPt k + τ • stepDir k)) (stepDir k) := by
  have hmem : τ ∈ Set.Ico (1 : ℝ) (1 + innerRadius (calibratedDelta c₁ c₂)) := ⟨hτ.1.le, hτ.2⟩
  have hsub : orbitPt k + τ • stepDir k - orbitPt (k + 1) = (τ - 1) • stepDir k := by
    rw [orbitPt_succ, sub_smul, one_smul]; abel
  have heq : inner ℝ (gradient (counterexampleObj c₁ c₂) (orbitPt k + τ • stepDir k))
      (stepDir k) = vertexCurv (k + 1) * (τ - 1) := by
    rw [counterexampleObj_def,
      gradient_globalObj_eq_of_mem_innerDisk (calibratedDelta_pos hc₁ hc₂)
        (calibratedDelta_le_one_div_twenty c₁ c₂) (calibratedSplit c₁ c₂) (Nat.succ_pos k)
        (ray_pt_mem_innerDisk k hmem),
      hsub, inner_add_left, inner_orbitGrad_succ_stepDir, zero_add, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_stepDir, one_pow, mul_one]
  exact ⟨heq, heq.symm ▸ mul_pos (vertexCurv_pos k) (sub_pos.mpr hτ.1)⟩

/-- Unit step size `τ = 1` is the first local minimizer of
`τ ↦ counterexampleObj c₁ c₂ (orbitPt k + τ • stepDir k)` on `[0, ∞)` for `0 < c₁ < c₂ < 1`. -/
theorem isFirstLocalMin_counterexampleObj_stepDir {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hc₂ : c₂ < 1) (k : ℕ) :
    IsFirstLocalMin (fun τ ↦ counterexampleObj c₁ c₂ (orbitPt k + τ • stepDir k)) 1 := by
  have hδ0 := calibratedDelta_pos hc₁ hc₂
  have hδ20 := calibratedDelta_le_one_div_twenty c₁ c₂
  have hr_pos : 0 < innerRadius (calibratedDelta c₁ c₂) / 2 := half_pos (innerRadius_pos hδ0)
  refine isFirstLocalMin_of_strictAntiOn_strictMonoOn zero_lt_one
    (lt_add_of_pos_right 1 hr_pos) ?_ ?_
  · intro a ha b hb hab
    dsimp only
    rw [counterexampleObj_stepDir_eq_axialProfile hc₁ hc₂ k ha,
      counterexampleObj_stepDir_eq_axialProfile hc₁ hc₂ k hb]
    exact strictAntiOn_axialProfile hδ0 hδ20 (calibratedSplit c₁ c₂)
      (calibratedSplit_mem_Icc hc₁ hc₁₂ hc₂ k) ha.2 hb.2 hab
  · have hquad : ∀ τ ∈ Set.Icc (1 : ℝ) (1 + innerRadius (calibratedDelta c₁ c₂) / 2),
        counterexampleObj c₁ c₂ (orbitPt k + τ • stepDir k) =
          vertexVal (calibratedDelta c₁ c₂) (calibratedSplit c₁ c₂) (k + 1) +
            (vertexCurv (k + 1) / 2) * (τ - 1) ^ 2 := by
      intro τ hτ
      have hmem : τ ∈ Set.Ico (1 : ℝ) (1 + innerRadius (calibratedDelta c₁ c₂)) :=
        ⟨hτ.1, by linarith [hτ.2, hr_pos]⟩
      rw [counterexampleObj_stepDir_eq_vertexQuad hc₁ hc₂ k hmem, vertexQuad_def,
        add_sub_cancel_left, real_inner_smul_right, inner_orbitGrad_succ_stepDir, mul_zero,
        add_zero, norm_smul, norm_stepDir, mul_one, Real.norm_eq_abs, sq_abs]
    intro a ha b hb hab
    dsimp only
    rw [hquad a ha, hquad b hb]
    have hsq : (a - 1) ^ 2 < (b - 1) ^ 2 :=
      pow_lt_pow_left₀ (by linarith [hab]) (sub_nonneg.mpr ha.1) two_ne_zero
    nlinarith [vertexCurv_pos k]

private lemma norm_orbitPt_le_nat (j : ℕ) : ‖orbitPt j‖ ≤ j := by
  induction j with
  | zero => simp [orbitPt_zero]
  | succ m ih =>
    rw [orbitPt_succ, Nat.cast_add, Nat.cast_one]
    exact (norm_add_le _ _).trans (by rw [norm_stepDir]; linarith)

private lemma exists_orbitPt_dist_le_two_of_mem_tubeDomain {δ : ℝ} (hδ20 : δ ≤ 1 / 20)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ tubeDomain δ) :
    ∃ m : ℕ, ‖y - orbitPt m‖ ≤ 2 := by
  rw [tubeDomain_def] at hy
  rcases hy with hyB | hyS
  · rcases Set.mem_iUnion₂.mp hyB with ⟨m, _, hym⟩
    rw [mem_vertexDisk_iff] at hym
    exact ⟨m, by linarith⟩
  · rcases Set.mem_iUnion.mp hyS with ⟨m, hym⟩
    refine ⟨m, ?_⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), norm_sq_sub_orbitPt_eq]
    cases m with
    | zero =>
      rw [mem_segStrip_zero_iff] at hym
      have h1 : |fermiTau 0 y| ≤ 1 := abs_le.mpr ⟨by linarith [hym.1.1], hym.1.2⟩
      have h2 : |fermiN 0 y| ≤ 1 := hym.2.le.trans (by linarith)
      nlinarith [sq_abs (fermiTau 0 y), sq_abs (fermiN 0 y), abs_nonneg (fermiTau 0 y),
        abs_nonneg (fermiN 0 y)]
    | succ j =>
      rw [mem_segStrip_succ_iff] at hym
      have h2 : |fermiN (j + 1) y| ≤ 1 := hym.2.le.trans (by linarith)
      nlinarith [hym.1.1, hym.1.2, sq_abs (fermiN (j + 1) y), abs_nonneg (fermiN (j + 1) y)]

private lemma sin_drift_le_inner_stepDir (k : ℕ) {m : ℕ} (hm : k + 1 ≤ m) :
    Real.sin (Real.pi / (6 * (2 : ℝ) ^ (k + 1))) ≤
      inner ℝ (stepDir m) (-orbitGrad (k + 1)) := by
  let θ₀ : ℝ := Real.pi / (6 * (2 : ℝ) ^ (k + 1))
  have hθ₀_pos : 0 < θ₀ := by positivity
  have hpow_k : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos k)
  have hθ₀_le : θ₀ ≤ Real.pi / 12 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have hgrad : -orbitGrad (k + 1) = ((-1 : ℝ) ^ k) • quarterTurn (stepDir k) := by
    rw [orbitGrad_succ, ← neg_smul, pow_succ]; ring_nf
  have hsin : inner ℝ (stepDir m) (quarterTurn (stepDir k)) =
      Real.sin (headingAngle m - headingAngle k) := by
    rw [real_inner_comm, stepDir_def k, stepDir_def m, quarterTurn_mkVec2, inner_mkVec2,
      Real.sin_sub]
    ring
  rw [hgrad, real_inner_smul_right, hsin]
  let Δ : ℝ := (-1 : ℝ) ^ k * (headingAngle m - headingAngle k)
  have hsign : (-1 : ℝ) ^ k * Real.sin (headingAngle m - headingAngle k) = Real.sin Δ := by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h1 : (-1 : ℝ) ^ (r + r) = 1 := by rw [← two_mul, pow_mul]; norm_num
      simp [Δ, h1]
    · have h1 : (-1 : ℝ) ^ (2 * r + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      dsimp only [Δ]
      rw [h1, neg_one_mul, neg_one_mul, Real.sin_neg]
  rw [hsign]
  have hΔ_bounds : θ₀ ≤ Δ ∧ Δ ≤ 3 * θ₀ := by
    have hk_term : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (k + 1) *
        (Real.pi / (3 * (2 : ℝ) ^ (k + 1)))) = -2 * θ₀ := by
      have hneg : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) = -1 := by
        rw [← pow_add]
        have hodd : Odd (k + (k + 1)) := ⟨k, by ring⟩
        exact hodd.neg_one_pow
      dsimp only [θ₀]
      linear_combination (Real.pi / (3 * (2 : ℝ) ^ (k + 1))) * hneg
    have hm_abs : |(-1 : ℝ) ^ k * ((-1 : ℝ) ^ (m + 1) *
        (Real.pi / (3 * (2 : ℝ) ^ (m + 1))))| ≤ θ₀ := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul,
        one_mul, abs_of_nonneg (by positivity)]
      have h2m : 2 * (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (m + 1) := by
        calc
          2 * (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 2) := by rw [pow_succ]; ring
          _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      dsimp only [θ₀]
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    have hΔ_eq : Δ = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (m + 1) *
        (Real.pi / (3 * (2 : ℝ) ^ (m + 1)))) -
        (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (k + 1) * (Real.pi / (3 * (2 : ℝ) ^ (k + 1)))) := by
      dsimp only [Δ]; rw [headingAngle_def m, headingAngle_def k]; ring
    rcases abs_le.mp hm_abs with ⟨hlo, hhi⟩
    rw [hΔ_eq, hk_term]
    exact ⟨by linarith, by linarith⟩
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [Real.pi_pos])
    hΔ_bounds.1

private lemma drift_orbitPt_sub_ge (k : ℕ) {m : ℕ} (hm : k + 1 ≤ m) :
    ((m - (k + 1) : ℕ) : ℝ) * Real.sin (Real.pi / (6 * (2 : ℝ) ^ (k + 1))) ≤
      inner ℝ (orbitPt m - orbitPt (k + 1)) (-orbitGrad (k + 1)) := by
  induction m with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hm with heq | hlt
    · have hkj : j = k := by omega
      subst hkj; simp
    · have hj : k + 1 ≤ j := by omega
      have hsub : orbitPt (j + 1) - orbitPt (k + 1) =
          (orbitPt j - orbitPt (k + 1)) + stepDir j := by rw [orbitPt_succ]; abel
      have hcast : ((j + 1 - (k + 1) : ℕ) : ℝ) = ((j - (k + 1) : ℕ) : ℝ) + 1 := by
        rw [show j + 1 - (k + 1) = (j - (k + 1)) + 1 by omega, Nat.cast_add, Nat.cast_one]
      rw [hsub, inner_add_left, hcast, add_one_mul]
      exact add_le_add (ih hj) (sin_drift_le_inner_stepDir k hj)

/-- Although `τ = 1` is the first local minimizer along `stepDir k`, it is not a global minimizer
on `[0, ∞)` because the search ray eventually exits the tubular neighborhood to the lower exterior
plateau `limitVal < f(x_{k+1})`. -/
theorem not_isMinOn_counterexampleObj_stepDir {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hc₂ : c₂ < 1) (k : ℕ) :
    ¬ IsMinOn (fun τ : ℝ ↦ counterexampleObj c₁ c₂ (orbitPt k + τ • stepDir k))
      (Set.Ici (0 : ℝ)) 1 := by
  have hδ0 := calibratedDelta_pos hc₁ hc₂
  have hδ20 := calibratedDelta_le_one_div_twenty c₁ c₂
  let γ : ℝ := Real.sin (Real.pi / (6 * (2 : ℝ) ^ (k + 1)))
  have hγ_pos : 0 < γ := by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos k)
    have hle : Real.pi / (6 * (2 : ℝ) ^ (k + 1)) ≤ Real.pi / 12 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  let N : ℕ := Nat.ceil (4 / γ)
  let M : ℕ := k + 1 + N
  let R : ℝ := (M : ℝ) + (k + 1 : ℝ) + 4
  let τ : ℝ := R + 1
  have hp_eq : orbitPt k + τ • stepDir k = orbitPt (k + 1) + R • stepDir k := by
    dsimp only [τ]; rw [orbitPt_succ, add_comm R 1, add_smul, one_smul, add_assoc]
  have hnotcl : orbitPt k + τ • stepDir k ∉ closure (tubeDomain (calibratedDelta c₁ c₂)) := by
    intro hcl
    obtain ⟨y, hyU, hdist⟩ := Metric.mem_closure_iff.mp hcl 1 zero_lt_one
    rw [dist_eq_norm, hp_eq] at hdist
    obtain ⟨m, hm_dist⟩ := exists_orbitPt_dist_le_two_of_mem_tubeDomain hδ20 hyU
    by_cases hmM : m ≤ M
    · have hy_bound : ‖y - orbitPt (k + 1)‖ ≤ 2 + (M : ℝ) + (k + 1 : ℝ) := by
        have h1 : ‖y - orbitPt (k + 1)‖ = ‖(y - orbitPt m) + orbitPt m - orbitPt (k + 1)‖ := by
          abel_nf
        have h2 := norm_sub_le ((y - orbitPt m) + orbitPt m) (orbitPt (k + 1))
        have h3 := norm_add_le (y - orbitPt m) (orbitPt m)
        have hm_le : ‖orbitPt m‖ ≤ (M : ℝ) :=
          (norm_orbitPt_le_nat m).trans (Nat.cast_le.mpr hmM)
        have hk_le : ‖orbitPt (k + 1)‖ ≤ (k : ℝ) + 1 := by
          simpa [Nat.cast_add] using norm_orbitPt_le_nat (k + 1)
        linarith
      have hR_pos : 0 ≤ R := by positivity
      have hR_norm : ‖R • stepDir k‖ = R := by
        rw [norm_smul, norm_stepDir, mul_one, Real.norm_eq_abs, abs_of_nonneg hR_pos]
      have hrev : ‖R • stepDir k‖ - ‖y - orbitPt (k + 1)‖ ≤
          ‖orbitPt (k + 1) + R • stepDir k - y‖ := by
        have heq : orbitPt (k + 1) + R • stepDir k - y =
            R • stepDir k - (y - orbitPt (k + 1)) := by abel
        rw [heq]
        exact norm_sub_norm_le _ _
      rw [hR_norm] at hrev
      dsimp only [R] at hrev
      linarith
    · have hm_ge : k + 1 + N ≤ m := by dsimp only [M] at hmM; omega
      have hNγ : 4 ≤ (N : ℝ) * γ := (div_le_iff₀ hγ_pos).mp (Nat.le_ceil _)
      have hdrift : 4 ≤ inner ℝ (orbitPt m - orbitPt (k + 1)) (-orbitGrad (k + 1)) := by
        have h1 := drift_orbitPt_sub_ge k (by omega : k + 1 ≤ m)
        have hNle : (N : ℝ) ≤ ((m - (k + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        exact hNγ.trans ((mul_le_mul_of_nonneg_right hNle hγ_pos.le).trans h1)
      have hy_err : -2 ≤ inner ℝ (y - orbitPt m) (-orbitGrad (k + 1)) := by
        have hcs := abs_real_inner_le_norm (y - orbitPt m) (-orbitGrad (k + 1))
        rw [norm_neg, norm_orbitGrad, mul_one] at hcs
        linarith [(abs_le.mp hcs).1]
      have hp_orth : inner ℝ (R • stepDir k) (-orbitGrad (k + 1)) = 0 := by
        rw [real_inner_smul_left, inner_neg_right, real_inner_comm, inner_orbitGrad_succ_stepDir,
          neg_zero, mul_zero]
      have hinner : 2 ≤ inner ℝ (y - (orbitPt (k + 1) + R • stepDir k)) (-orbitGrad (k + 1)) := by
        have hdecomp : y - (orbitPt (k + 1) + R • stepDir k) =
            (y - orbitPt m) + (orbitPt m - orbitPt (k + 1)) - R • stepDir k := by abel
        rw [hdecomp, inner_sub_left, inner_add_left, hp_orth]
        linarith
      have hcs := real_inner_le_norm (y - (orbitPt (k + 1) + R • stepDir k)) (-orbitGrad (k + 1))
      rw [norm_neg, norm_orbitGrad, mul_one, norm_sub_rev] at hcs
      linarith
  intro hmin
  have hτ_mem : τ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by dsimp only [τ, R]; positivity)
  have hle := hmin hτ_mem
  simp only [Set.mem_ofPred_eq] at hle
  rw [one_smul, ← orbitPt_succ k, counterexampleObj_orbitPt hc₁ hc₂ (k + 1),
    counterexampleObj_def, globalObj_eq_limitVal_of_not_mem_closure hδ0 hδ20 _ hnotcl] at hle
  linarith [limitVal_lt_vertexVal hδ0 hδ20 (calibratedSplit c₁ c₂)
    (calibratedSplit_mem_Icc hc₁ hc₁₂ hc₂) (k + 1)]

/-- Every designed step `stepDir k` from `orbitPt k` satisfies the Goldstein conditions with
parameters `(c₁, c₂)`. -/
theorem satisfiesGoldsteinStep_counterexampleObj {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hc₂ : c₂ < 1) (k : ℕ) :
    SatisfiesGoldsteinStep (counterexampleObj c₁ c₂) c₁ c₂ (orbitPt k) (stepDir k) := by
  have h := strict_goldstein_counterexampleObj hc₁ hc₁₂ hc₂ k
  exact satisfiesGoldsteinStep_iff _ _ _ _ _ |>.mpr ⟨h.1.le, h.2.le⟩

/-- Every designed step `stepDir k` from `orbitPt k` satisfies the Armijo sufficient-decrease
condition with parameter `c₁`. -/
theorem satisfiesArmijoStep_counterexampleObj {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hc₂ : c₂ < 1) (k : ℕ) :
    SatisfiesArmijoStep (counterexampleObj c₁ c₂) c₁ (orbitPt k) (stepDir k) :=
  (satisfiesGoldsteinStep_counterexampleObj hc₁ hc₁₂ hc₂ k).satisfiesArmijoStep

/-- Every designed step `stepDir k` from `orbitPt k` satisfies the strong Wolfe conditions with
parameters `(c₁, c₂)`. -/
theorem satisfiesStrongWolfeStep_counterexampleObj {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hc₂ : c₂ < 1) (k : ℕ) :
    SatisfiesStrongWolfeStep (counterexampleObj c₁ c₂) c₁ c₂ (orbitPt k) (stepDir k) := by
  have horth : inner ℝ
      (gradient (counterexampleObj c₁ c₂) (orbitPt k + stepDir k)) (stepDir k) = 0 := by
    rw [← orbitPt_succ k, gradient_counterexampleObj_orbitPt hc₁ hc₂ (k + 1),
      inner_orbitGrad_succ_stepDir]
  exact (satisfiesArmijoStep_counterexampleObj hc₁ hc₁₂ hc₂ k).satisfiesStrongWolfeStep_of_orth
    horth (hc₁.trans hc₁₂).le

/-- Every designed step `stepDir k` from `orbitPt k` satisfies the weak Wolfe conditions with
parameters `(c₁, c₂)`. -/
theorem satisfiesWeakWolfeStep_counterexampleObj {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hc₂ : c₂ < 1) (k : ℕ) :
    SatisfiesWeakWolfeStep (counterexampleObj c₁ c₂) c₁ c₂ (orbitPt k) (stepDir k) := by
  have hdesc : inner ℝ (gradient (counterexampleObj c₁ c₂) (orbitPt k)) (stepDir k) ≤ 0 := by
    rw [gradient_counterexampleObj_orbitPt hc₁ hc₂ k, ← dirDeriv_def]
    exact (dirDeriv_neg k).le
  exact (satisfiesStrongWolfeStep_counterexampleObj hc₁ hc₁₂ hc₂ k).satisfiesWeakWolfeStep hdesc

/-- Complete line-search verification along each designed segment: for `0 < c₁ < c₂ < 1`, `k ≥ 0`,
and any positive multiple `d` of `stepDir k`, the unit step `stepDir k` satisfies strong Wolfe,
weak Wolfe, Armijo, and Goldstein conditions, has unit norm, and corresponds to the first local
minimizer `t = ‖d‖⁻¹` (satisfying 1D strong Wolfe) along `t ↦ counterexampleObj c₁ c₂ (x_k + t d)`.
-/
theorem orbit_step_line_search {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (k : ℕ) {d : EuclideanSpace ℝ (Fin 2)} (hd : ∃ c : ℝ, 0 < c ∧ d = c • stepDir k) :
    SatisfiesStrongWolfeStep (counterexampleObj c₁ c₂) c₁ c₂ (orbitPt k) (stepDir k) ∧
      SatisfiesWeakWolfeStep (counterexampleObj c₁ c₂) c₁ c₂ (orbitPt k) (stepDir k) ∧
      SatisfiesArmijoStep (counterexampleObj c₁ c₂) c₁ (orbitPt k) (stepDir k) ∧
      SatisfiesGoldsteinStep (counterexampleObj c₁ c₂) c₁ c₂ (orbitPt k) (stepDir k) ∧
      ‖stepDir k‖ = 1 ∧
      (IsFirstLocalMin (fun t ↦ counterexampleObj c₁ c₂ (orbitPt k + t • d)) (‖d‖⁻¹) ∧
        (‖d‖⁻¹) • d = stepDir k) ∧
      Optimization.SatisfiesStrongWolfe
        (fun t ↦ counterexampleObj c₁ c₂ (orbitPt k + t • d)) c₁ c₂ (‖d‖⁻¹) := by
  obtain ⟨hd_eq, hnorm_pos⟩ := eq_norm_smul_of_pos_smul hd
  have hstep : (‖d‖⁻¹) • d = stepDir k := inv_norm_smul_eq_stepDir hd
  have hmin : IsFirstLocalMin (fun t ↦ counterexampleObj c₁ c₂ (orbitPt k + t • d)) (‖d‖⁻¹) :=
    isFirstLocalMin_ray_rescale (isFirstLocalMin_counterexampleObj_stepDir hc₁ hc₁₂ hc₂ k)
      hnorm_pos hd_eq
  have hdiff := differentiable_counterexampleObj hc₁ hc₂
  have hsw := satisfiesStrongWolfeStep_counterexampleObj hc₁ hc₁₂ hc₂ k
  have hray_sw : Optimization.SatisfiesStrongWolfe
      (fun t ↦ counterexampleObj c₁ c₂ (orbitPt k + t • d)) c₁ c₂ (‖d‖⁻¹) := by
    rw [satisfiesStrongWolfe_ray_iff (hdiff _) (hdiff _) (inv_pos.mpr hnorm_pos), hstep]
    exact hsw
  exact ⟨hsw, satisfiesWeakWolfeStep_counterexampleObj hc₁ hc₁₂ hc₂ k,
    satisfiesArmijoStep_counterexampleObj hc₁ hc₁₂ hc₂ k,
    satisfiesGoldsteinStep_counterexampleObj hc₁ hc₁₂ hc₂ k,
    norm_stepDir k, ⟨hmin, hstep⟩, hray_sw⟩

/-- Inductive trajectory reproduction: any `IsClassCTrajectory` starting at `orbitPt 0` on an
objective `f` with prescribed vertex gradients `gradient f (orbitPt k) = orbitGrad k` and unit
first-local-minimizer steps along `stepDir k` visits `x k = orbitPt k` with search directions
`d k ∈ ℝ_{>0} • stepDir k`, step sizes `α k = ‖d k‖⁻¹`, and unit displacements `α k • d k = s_k`.
-/
theorem IsClassCTrajectory.eq_orbitPt_of_prescribed {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin 2)} {α : ℕ → ℝ}
    (htraj : IsClassCTrajectory f (orbitPt 0) x d α)
    (hg : ∀ k, gradient f (orbitPt k) = orbitGrad k)
    (hmin : ∀ k, IsFirstLocalMin (fun τ ↦ f (orbitPt k + τ • stepDir k)) 1) :
    ∀ k, x k = orbitPt k ∧ (∃ c : ℝ, 0 < c ∧ d k = c • stepDir k) ∧
      α k = ‖d k‖⁻¹ ∧ α k • d k = stepDir k := by
  have hind : ∀ k, ∀ j ≤ k, x j = orbitPt j ∧ (∃ c : ℝ, 0 < c ∧ d j = c • stepDir j) ∧
      α j = ‖d j‖⁻¹ ∧ x (j + 1) = orbitPt (j + 1) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have hj0 : j = 0 := Nat.le_zero.mp hj
      subst hj0
      have hx0 : x 0 = orbitPt 0 := htraj.x_zero
      obtain ⟨c, hc, hd0_raw⟩ := htraj.d_zero
      have hd0 : d 0 = c • stepDir 0 := by
        rw [hd0_raw, hg 0, orbitGrad_zero_eq_neg_stepDir, neg_neg]
      obtain ⟨hd0_eq, hn0_pos⟩ := eq_norm_smul_of_pos_smul ⟨c, hc, hd0⟩
      have hmin0 : IsFirstLocalMin (fun t ↦ f (x 0 + t • d 0)) (‖d 0‖⁻¹) := by
        rw [hx0]; exact isFirstLocalMin_ray_rescale (hmin 0) hn0_pos hd0_eq
      have hα0 : α 0 = ‖d 0‖⁻¹ := (htraj.firstLocalMin 0).unique hmin0
      have hx1 : x 1 = orbitPt 1 := by
        rw [htraj.x_succ 0, hx0, hα0, inv_norm_smul_eq_stepDir ⟨c, hc, hd0⟩, orbitPt_succ 0]
      exact ⟨hx0, ⟨c, hc, hd0⟩, hα0, hx1⟩
    | succ m ih =>
      intro j hj
      rcases lt_or_eq_of_le hj with hlt | rfl
      · exact ih j (Nat.lt_succ_iff.mp hlt)
      · have hx_all : ∀ i ≤ m + 1, x i = orbitPt i := by
          intro i hi
          rcases lt_or_eq_of_le hi with hlt | rfl
          · exact (ih i (Nat.lt_succ_iff.mp hlt)).1
          · exact (ih m le_rfl).2.2.2
        have hd_prev : ∀ i ≤ m, ∃ c : ℝ, 0 < c ∧ d i = c • stepDir i :=
          fun i hi ↦ (ih i hi).2.1
        have hlock := heading_lock m f x d hx_all (fun i _ ↦ hg i) hd_prev
          (fun horth ↦ htraj.classC horth)
        have hx_m1 : x (m + 1) = orbitPt (m + 1) := hx_all (m + 1) le_rfl
        obtain ⟨hdm_eq, hnm_pos⟩ := eq_norm_smul_of_pos_smul hlock.2
        have hmin_m1 : IsFirstLocalMin (fun t ↦ f (x (m + 1) + t • d (m + 1)))
            (‖d (m + 1)‖⁻¹) := by
          rw [hx_m1]; exact isFirstLocalMin_ray_rescale (hmin (m + 1)) hnm_pos hdm_eq
        have hα_m1 : α (m + 1) = ‖d (m + 1)‖⁻¹ :=
          (htraj.firstLocalMin (m + 1)).unique hmin_m1
        have hx_m2 : x (m + 2) = orbitPt (m + 2) := by
          rw [htraj.x_succ (m + 1), hx_m1, hα_m1, inv_norm_smul_eq_stepDir hlock.2,
            orbitPt_succ (m + 1)]
        exact ⟨hx_m1, hlock.2, hα_m1, hx_m2⟩
  intro k
  obtain ⟨hxk, hdk, hαk, _⟩ := hind k k le_rfl
  refine ⟨hxk, hdk, hαk, ?_⟩
  rw [hαk]
  exact inv_norm_smul_eq_stepDir hdk

/-- Every `IsClassCTrajectory` on `counterexampleObj c₁ c₂` started at `orbitPt 0`
(`0 < c₁ < c₂ < 1`) reproduces the discrete orbit `orbitPt` with unit steps `stepDir k`. -/
theorem IsClassCTrajectory.counterexampleObj_eq_orbitPt {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) {x d : ℕ → EuclideanSpace ℝ (Fin 2)} {α : ℕ → ℝ}
    (htraj : IsClassCTrajectory (counterexampleObj c₁ c₂) (orbitPt 0) x d α) (k : ℕ) :
    x k = orbitPt k ∧ (∃ c : ℝ, 0 < c ∧ d k = c • stepDir k) ∧
      α k = ‖d k‖⁻¹ ∧ α k • d k = stepDir k :=
  htraj.eq_orbitPt_of_prescribed (gradient_counterexampleObj_orbitPt hc₁ hc₂)
    (isFirstLocalMin_counterexampleObj_stepDir hc₁ hc₁₂ hc₂) k

/-! ### 4. Zoutendijk Mechanism, Scaling, Unbounded Sublevel Sets, and Benchmark Parameters -/

/-- Along the counterexample orbit, the Zoutendijk series `∑ cos² θ_k ‖∇f(x_k)‖²` converges while
the gradient norms remain identically equal to `1` and hence do not converge to `0`. -/
theorem summable_zoutendijk_counterexampleObj {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) :
    Summable (fun k ↦
      (-inner ℝ (gradient (counterexampleObj c₁ c₂) (orbitPt k)) (stepDir k) /
        (‖gradient (counterexampleObj c₁ c₂) (orbitPt k)‖ * ‖stepDir k‖)) ^ 2 *
        ‖gradient (counterexampleObj c₁ c₂) (orbitPt k)‖ ^ 2) ∧
      (∀ k, ‖gradient (counterexampleObj c₁ c₂) (orbitPt k)‖ = 1) ∧
      ¬ Tendsto (fun k ↦ ‖gradient (counterexampleObj c₁ c₂) (orbitPt k)‖) atTop (𝓝 0) := by
  have heq : (fun k ↦
      (-inner ℝ (gradient (counterexampleObj c₁ c₂) (orbitPt k)) (stepDir k) /
        (‖gradient (counterexampleObj c₁ c₂) (orbitPt k)‖ * ‖stepDir k‖)) ^ 2 *
        ‖gradient (counterexampleObj c₁ c₂) (orbitPt k)‖ ^ 2) =
      fun k ↦ (zoutendijkCos k) ^ 2 := by
    funext k
    rw [gradient_counterexampleObj_orbitPt hc₁ hc₂ k, norm_orbitGrad, norm_stepDir,
      zoutendijkCos_def, inner_neg_left]
    ring
  refine ⟨heq ▸ summable_zoutendijkCos_sq, norm_gradient_counterexampleObj_orbitPt hc₁ hc₂, ?_⟩
  intro htend
  simp [norm_gradient_counterexampleObj_orbitPt hc₁ hc₂] at htend

/-- Boundary scaling of the gradient Lipschitz constant as `c₁ → 0⁺` or `c₂ → 1⁻`:
`globalHessConst / (calibratedDelta c₁ c₂) ^ 2` is at most
`(400 * globalHessConst) * max (c₁⁻¹ ^ 2) ((1 - c₂)⁻¹ ^ 2)`. -/
theorem lipschitzConst_counterexampleObj_le {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hc₂ : c₂ < 1) :
    globalHessConst / (calibratedDelta c₁ c₂) ^ 2 ≤
      (400 * globalHessConst) * max ((c₁⁻¹) ^ 2) (((1 - c₂)⁻¹) ^ 2) := by
  have hδ0 := calibratedDelta_pos hc₁ hc₂
  have hc₁_lt : c₁ < 1 := hc₁₂.trans hc₂
  have h1c₂_pos : 0 < 1 - c₂ := sub_pos.mpr hc₂
  have hinv_le : 1 / (calibratedDelta c₁ c₂) ^ 2 ≤
      400 * max ((c₁⁻¹) ^ 2) (((1 - c₂)⁻¹) ^ 2) := by
    rw [div_le_iff₀ (sq_pos_of_pos hδ0)]
    have hcases : calibratedDelta c₁ c₂ = 1 / 20 ∨
        calibratedDelta c₁ c₂ = c₁ / 6 ∨ calibratedDelta c₁ c₂ = (1 - c₂) / 6 := by
      rw [calibratedDelta_def]
      rcases min_choice (1 / 20 : ℝ) (min (c₁ / 6) ((1 - c₂) / 6)) with h1 | h2
      · exact Or.inl h1
      · rw [h2]; exact Or.inr (min_choice (c₁ / 6) ((1 - c₂) / 6))
    rcases hcases with hδ | hδ | hδ
    · rw [hδ]
      have h1_lt : 1 ≤ c₁⁻¹ := one_le_inv₀ hc₁ |>.mpr hc₁_lt.le
      have hsq : 1 ≤ (c₁⁻¹) ^ 2 := by nlinarith
      have hmax : 1 ≤ max ((c₁⁻¹) ^ 2) (((1 - c₂)⁻¹) ^ 2) :=
        hsq.trans (le_max_left _ _)
      linarith
    · rw [hδ]
      have hprod : (c₁⁻¹) ^ 2 * (c₁ / 6) ^ 2 = 1 / 36 := by
        field_simp [hc₁.ne']; ring
      have hmax := mul_le_mul_of_nonneg_right
        (le_max_left ((c₁⁻¹) ^ 2) (((1 - c₂)⁻¹) ^ 2)) (sq_nonneg (c₁ / 6))
      linarith
    · rw [hδ]
      have hprod : ((1 - c₂)⁻¹) ^ 2 * ((1 - c₂) / 6) ^ 2 = 1 / 36 := by
        field_simp [h1c₂_pos.ne']; ring
      have hmax := mul_le_mul_of_nonneg_right
        (le_max_right ((c₁⁻¹) ^ 2) (((1 - c₂)⁻¹) ^ 2)) (sq_nonneg ((1 - c₂) / 6))
      linarith
  calc
    globalHessConst / (calibratedDelta c₁ c₂) ^ 2
        = globalHessConst * (1 / (calibratedDelta c₁ c₂) ^ 2) := by ring
    _ ≤ globalHessConst * (400 * max ((c₁⁻¹) ^ 2) (((1 - c₂)⁻¹) ^ 2)) :=
        mul_le_mul_of_nonneg_left hinv_le globalHessConst_pos.le
    _ = (400 * globalHessConst) * max ((c₁⁻¹) ^ 2) (((1 - c₂)⁻¹) ^ 2) := by ring

/-- Unboundedness of the initial sublevel set `{x | f(x) ≤ f(x₀)}`, confirming the sharpness of
level-set boundedness in Powell's 2D convergence theorem. -/
theorem not_isBounded_sublevel_counterexampleObj {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hc₂ : c₂ < 1) :
    ¬ Bornology.IsBounded
      {x : EuclideanSpace ℝ (Fin 2) |
        counterexampleObj c₁ c₂ x ≤ counterexampleObj c₁ c₂ (orbitPt 0)} := by
  intro hbdd
  obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le).mp hbdd
  let k : ℕ := Nat.ceil (2 * (max R 0 + 1))
  have hk_mem : orbitPt k ∈ {x : EuclideanSpace ℝ (Fin 2) |
      counterexampleObj c₁ c₂ x ≤ counterexampleObj c₁ c₂ (orbitPt 0)} := by
    change counterexampleObj c₁ c₂ (orbitPt k) ≤ counterexampleObj c₁ c₂ (orbitPt 0)
    rw [counterexampleObj_orbitPt hc₁ hc₂ k, counterexampleObj_orbitPt hc₁ hc₂ 0]
    exact (vertexVal_strictAnti (calibratedDelta_pos hc₁ hc₂)
      (calibratedDelta_le_one_div_twenty c₁ c₂) (calibratedSplit c₁ c₂)
      (calibratedSplit_mem_Icc hc₁ hc₁₂ hc₂)).antitone (Nat.zero_le k)
  have hle : ‖orbitPt k‖ ≤ R := hR (orbitPt k) hk_mem
  have hge : 2 * (max R 0 + 1) ≤ (k : ℝ) := Nat.le_ceil _
  linarith [norm_orbitPt_ge k, le_max_left R 0]

/-- Benchmark collar width `calibratedDelta (1 / 10) (9 / 10) = 1 / 60`. -/
theorem calibratedDelta_one_tenth_nine_tenths :
    calibratedDelta (1 / 10) (9 / 10) = 1 / 60 := by
  rw [calibratedDelta_def]; norm_num

/-- Benchmark Armijo ratio `calibratedRatio (1 / 10) (9 / 10) = 1 / 2`. -/
theorem calibratedRatio_one_tenth_nine_tenths :
    calibratedRatio (1 / 10) (9 / 10) = 1 / 2 := by
  rw [calibratedRatio_def]; norm_num

end

end Papers.arxiv_2609_09686
