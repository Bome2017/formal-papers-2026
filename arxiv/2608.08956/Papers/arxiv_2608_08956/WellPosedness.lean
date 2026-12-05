module

/- Source paper attribution (adapted work):
   Adapted from: George Adu-Boahen, Troy Day, Michael J. Plank, and Amy Hurford,
   "Regional factors determine the feasibility of an elimination strategy",
   arXiv:2608.08956v1, https://arxiv.org/abs/2608.08956v1. Copyright (c) 2026
   George Adu-Boahen, Troy Day, Michael J. Plank, and Amy Hurford, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.NeedleVariation
public import Papers.arxiv_2608_08956.Dynamics

import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Epidemic Trajectory Global Well-Posedness, Regular Control Bridge, and Optimal-Control Existence

Smooth cutoff localization, global existence and uniqueness of piecewise-`C¹` and Carathéodory
epidemic trajectories, localized `IsRegularControlField` bridge with explicit adjoint Jacobian
formula, and existence of a measurable optimal control pair minimizing `outbreakCost` in Lean with
standard axioms for George Adu-Boahen, Troy Day, Michael J. Plank, and Amy Hurford,
*"Regional factors determine the feasibility of an elimination strategy"* (`arXiv:2608.08956v1`,
`BMB-draft.tex`).

## Main declarations

- **Smooth cutoff localization, well-posedness, and `IsRegularControlField` bridge**:
  `Papers.arxiv_2608_08956.smoothLinearCutoff`, `Papers.arxiv_2608_08956.epidemicCutoffRadius`,
  `Papers.arxiv_2608_08956.localizedEpidemicField`,
  `Papers.arxiv_2608_08956.exists_isRegularControlField_localizedEpidemicField`,
  `Papers.arxiv_2608_08956.controlTraj_localizedEpidemicField_isCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.eqOn_of_isCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.exists_isCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.exists_isEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.eqOn_of_isEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.fderiv_localizedEpidemicField_adjoint_eq`.
- **Existence of measurable optimal controls**:
  `Papers.arxiv_2608_08956.exists_measurable_optimal_control`.

## Source correspondence

Anchored to `BMB-draft.tex`:
- Section 2.1 (`\label{sec:epi}`), Section 2.2 (`\label{sec:constraints}`), and
  Section 2.3 (`\label{sec:cost}`):
  global well-posedness (`Papers.arxiv_2608_08956.exists_isEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.eqOn_of_isEpidemicTrajectory`) and measurable optimal-control existence
  (`Papers.arxiv_2608_08956.exists_measurable_optimal_control`).
-/

@[expose] public section

open Filter Function MeasureTheory Set Dynamics
open scoped Topology

namespace Papers.arxiv_2608_08956


section LocalizationAndWellPosedness

/-- Smooth $C^1$ linear cutoff `∫ s in 0..z, max 0 (min 1 (R + 1 - |s|))` equal to `z` on
`[-R, R]`, globally bounded with derivative in `[0, 1]`. -/
noncomputable def smoothLinearCutoff (R z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..z, max 0 (min 1 (R + 1 - |s|))

/-- Definitional unfolding of `Papers.arxiv_2608_08956.smoothLinearCutoff`. -/
theorem smoothLinearCutoff_def (R z : ℝ) :
    smoothLinearCutoff R z = ∫ s in (0 : ℝ)..z, max 0 (min 1 (R + 1 - |s|)) := rfl

private lemma continuous_smoothLinearCutoffIntegrand (R : ℝ) :
    Continuous (fun s : ℝ ↦ max 0 (min 1 (R + 1 - |s|))) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))

/-- Derivative of `smoothLinearCutoff R` at any `z : ℝ`. -/
theorem hasDerivAt_smoothLinearCutoff (R z : ℝ) :
    HasDerivAt (smoothLinearCutoff R) (max 0 (min 1 (R + 1 - |z|))) z := by
  have hc := continuous_smoothLinearCutoffIntegrand R
  exact (intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable 0 z)
    (hc.stronglyMeasurableAtFilter volume (𝓝 z)) hc.continuousAt).hasDerivAt

/-- `smoothLinearCutoff R` is globally `C^1` on `ℝ`. -/
theorem contDiff_smoothLinearCutoff (R : ℝ) : ContDiff ℝ 1 (smoothLinearCutoff R) := by
  refine contDiff_one_iff_deriv.mpr
    ⟨fun z ↦ (hasDerivAt_smoothLinearCutoff R z).differentiableAt, ?_⟩
  refine (continuous_smoothLinearCutoffIntegrand R).congr fun z ↦ ?_
  exact ((hasDerivAt_smoothLinearCutoff R z).deriv).symm

/-- On `[-R, R]`, `smoothLinearCutoff R z = z`. -/
theorem smoothLinearCutoff_eq_self {R z : ℝ} (hz : |z| ≤ R) :
    smoothLinearCutoff R z = z := by
  rw [smoothLinearCutoff_def]
  have hcongr : EqOn (fun s : ℝ ↦ max 0 (min 1 (R + 1 - |s|))) (fun _ ↦ 1) (uIcc 0 z) := by
    intro s hs
    have habs : |s| ≤ |z| := by
      rcases le_total 0 z with hz0 | hz0
      · rw [uIcc_of_le hz0] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg hz0]; exact hs.2
      · rw [uIcc_of_ge hz0] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos hz0]; linarith [hs.1]
    have h1 : (1 : ℝ) ≤ R + 1 - |s| := by linarith
    simp [min_eq_left h1]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, mul_one]

/-- Derivative bound `|deriv (smoothLinearCutoff R) z| ≤ 1` for all `z : ℝ`. -/
theorem abs_deriv_smoothLinearCutoff_le_one (R z : ℝ) :
    |deriv (smoothLinearCutoff R) z| ≤ 1 := by
  rw [(hasDerivAt_smoothLinearCutoff R z).deriv, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

/-- Global bound `|smoothLinearCutoff R z| ≤ 2 * (R + 1)` whenever `0 ≤ R`. -/
theorem abs_smoothLinearCutoff_le {R : ℝ} (hR : 0 ≤ R) (z : ℝ) :
    |smoothLinearCutoff R z| ≤ 2 * (R + 1) := by
  let S : Set ℝ := Icc (-(R + 1)) (R + 1)
  let g : ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hg_int : Integrable g volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hg_val : ∫ x, g x = 2 * (R + 1) := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hle : ∀ s : ℝ, max 0 (min 1 (R + 1 - |s|)) ≤ g s := fun s ↦ by
    by_cases hs : s ∈ S
    · simp [g, hs, max_le zero_le_one (min_le_left _ _)]
    · have habs : R + 1 < |s| := by
        simp only [S, mem_Icc, not_and, not_le] at hs
        rcases lt_or_ge s (-(R + 1)) with h | h
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs s)
        · exact lt_of_lt_of_le (hs h) (le_abs_self s)
      simp [g, hs, show R + 1 - |s| ≤ 0 by linarith]
  have hc := continuous_smoothLinearCutoffIntegrand R
  have hint_pos : ∀ a b : ℝ, a ≤ b →
      (∫ s in a..b, max 0 (min 1 (R + 1 - |s|))) ≤ 2 * (R + 1) := fun a b hab ↦ by
    calc (∫ s in a..b, max 0 (min 1 (R + 1 - |s|)))
      _ ≤ ∫ s in a..b, g s :=
          intervalIntegral.integral_mono_on hab (hc.intervalIntegrable a b)
            (hg_int.intervalIntegrable) fun s _ ↦ hle s
      _ = ∫ s in Ioc a b, g s := intervalIntegral.integral_of_le hab
      _ ≤ ∫ s, g s :=
          setIntegral_le_integral hg_int (Eventually.of_forall fun s ↦ Set.indicator_nonneg
            (fun _ _ ↦ zero_le_one) s)
      _ = 2 * (R + 1) := hg_val
  rcases le_total 0 z with hz0 | hz0
  · rw [smoothLinearCutoff_def,
      abs_of_nonneg (intervalIntegral.integral_nonneg hz0 fun _ _ ↦ le_max_left _ _)]
    exact hint_pos 0 z hz0
  · rw [smoothLinearCutoff_def, intervalIntegral.integral_symm, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hz0 fun _ _ ↦ le_max_left _ _)]
    exact hint_pos z 0 hz0

/-- Canonical strict state-bound radius `R` exceeding `S, I₁, I₂, U₁, U₂` along all epidemic
trajectories on `[0, T]`. -/
def epidemicCutoffRadius (S₀ I₁₀ I₂₀ θ p u₁max u₂max T : ℝ) : ℝ :=
  S₀ + I₁₀ + I₂₀ + p * θ * T + u₁max * (S₀ + I₁₀) * T + θ * u₂max * T + 1

/-- Definitional unfolding of `Papers.arxiv_2608_08956.epidemicCutoffRadius`. -/
theorem epidemicCutoffRadius_def (S₀ I₁₀ I₂₀ θ p u₁max u₂max T : ℝ) :
    epidemicCutoffRadius S₀ I₁₀ I₂₀ θ p u₁max u₂max T =
      S₀ + I₁₀ + I₂₀ + p * θ * T + u₁max * (S₀ + I₁₀) * T + θ * u₂max * T + 1 := rfl

@[simp, grind =]
theorem epidemicCutoffRadius_apply (S₀ I₁₀ I₂₀ θ p u₁max u₂max T : ℝ) :
    epidemicCutoffRadius S₀ I₁₀ I₂₀ θ p u₁max u₂max T =
      S₀ + I₁₀ + I₂₀ + p * θ * T + u₁max * (S₀ + I₁₀) * T + θ * u₂max * T + 1 := rfl

/-- Smoothly localized five-dimensional epidemic and resource vector field on
`EuclideanSpace ℝ (Fin 5)` with control box `Icc 0 u₁max × Icc 0 u₂max`, agreeing with the exact
epidemic ODEs whenever `|x 0| ≤ R`, `|x 1| ≤ R`, and `|x 2| ≤ R`. -/
noncomputable def localizedEpidemicField {u₁max u₂max : ℝ} (β μ θ p γ R : ℝ) :
    EuclideanSpace ℝ (Fin 5) × (Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max) →
      EuclideanSpace ℝ (Fin 5) := fun ⟨x, u⟩ ↦
  let s := smoothLinearCutoff R (x 0)
  let i₁ := smoothLinearCutoff R (x 1)
  let i₂ := smoothLinearCutoff R (x 2)
  !₂[susceptibleRate β s i₁ i₂,
    communityInfectedRate β μ s i₁ i₂ u.1,
    travellerInfectedRate θ p γ i₂ u.2,
    communityResourceRate i₁ u.1,
    travellerResourceRate θ u.2]

private lemma toLp_fin5_eq_sum (g₀ g₁ g₂ g₃ g₄ : ℝ) :
    (!₂[g₀, g₁, g₂, g₃, g₄] : EuclideanSpace ℝ (Fin 5)) =
      g₀ • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
      g₁ • EuclideanSpace.single (1 : Fin 5) (1 : ℝ) +
      g₂ • EuclideanSpace.single (2 : Fin 5) (1 : ℝ) +
      g₃ • EuclideanSpace.single (3 : Fin 5) (1 : ℝ) +
      g₄ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

private lemma localizedEpidemicField_eq_sum {u₁max u₂max : ℝ} (β μ θ p γ R : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (u : Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max) :
    localizedEpidemicField β μ θ p γ R (x, u) =
      susceptibleRate β (smoothLinearCutoff R (x 0))
          (smoothLinearCutoff R (x 1)) (smoothLinearCutoff R (x 2)) •
        EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
      communityInfectedRate β μ (smoothLinearCutoff R (x 0))
          (smoothLinearCutoff R (x 1)) (smoothLinearCutoff R (x 2)) u.1 •
        EuclideanSpace.single (1 : Fin 5) (1 : ℝ) +
      travellerInfectedRate θ p γ (smoothLinearCutoff R (x 2)) u.2 •
        EuclideanSpace.single (2 : Fin 5) (1 : ℝ) +
      communityResourceRate (smoothLinearCutoff R (x 1)) u.1 •
        EuclideanSpace.single (3 : Fin 5) (1 : ℝ) +
      travellerResourceRate θ u.2 • EuclideanSpace.single (4 : Fin 5) (1 : ℝ) :=
  toLp_fin5_eq_sum _ _ _ _ _

private lemma continuous_localizedEpidemicField_coord {u₁max u₂max : ℝ} (β μ θ p γ R : ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin 5) × (Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max) ↦
      localizedEpidemicField β μ θ p γ R q) := by
  have hc (i : Fin 5) :
      Continuous (fun q : EuclideanSpace ℝ (Fin 5) × (Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max) ↦
        smoothLinearCutoff R (q.1 i)) :=
    (contDiff_smoothLinearCutoff R).continuous.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst)
  have hu1 : Continuous (fun q : EuclideanSpace ℝ (Fin 5) ×
      (Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max) ↦ (q.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hu2 : Continuous (fun q : EuclideanSpace ℝ (Fin 5) ×
      (Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max) ↦ (q.2.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  rw [show localizedEpidemicField (u₁max := u₁max) (u₂max := u₂max) β μ θ p γ R =
      fun q ↦
        susceptibleRate β (smoothLinearCutoff R (q.1 0))
            (smoothLinearCutoff R (q.1 1)) (smoothLinearCutoff R (q.1 2)) •
          EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
        communityInfectedRate β μ (smoothLinearCutoff R (q.1 0))
            (smoothLinearCutoff R (q.1 1)) (smoothLinearCutoff R (q.1 2)) q.2.1 •
          EuclideanSpace.single (1 : Fin 5) (1 : ℝ) +
        travellerInfectedRate θ p γ (smoothLinearCutoff R (q.1 2)) q.2.2 •
          EuclideanSpace.single (2 : Fin 5) (1 : ℝ) +
        communityResourceRate (smoothLinearCutoff R (q.1 1)) q.2.1 •
          EuclideanSpace.single (3 : Fin 5) (1 : ℝ) +
        travellerResourceRate θ q.2.2 • EuclideanSpace.single (4 : Fin 5) (1 : ℝ) from
      funext fun ⟨x, u⟩ ↦ localizedEpidemicField_eq_sum β μ θ p γ R x u]
  simp only [susceptibleRate_apply, communityInfectedRate_apply, travellerInfectedRate_apply,
    communityResourceRate_apply, travellerResourceRate_apply]
  exact (((((continuous_const.mul (hc 0)).mul ((hc 1).add (hc 2))).smul continuous_const).add
    ((((continuous_const.mul (hc 0)).mul ((hc 1).add (hc 2))).sub
      ((continuous_const.add hu1).mul (hc 1))).smul continuous_const)).add
    (((continuous_const.mul (continuous_const.sub hu2)).sub
      (continuous_const.mul (hc 2))).smul continuous_const)).add
    ((hu1.mul (hc 1)).smul continuous_const) |>.add
    ((continuous_const.mul hu2).smul continuous_const)

private noncomputable def localizedEpidemicFieldFDeriv {u₁max u₂max : ℝ} (β μ γ R : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (u : Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  let s := smoothLinearCutoff R (x 0)
  let i₁ := smoothLinearCutoff R (x 1)
  let i₂ := smoothLinearCutoff R (x 2)
  let ds := deriv (smoothLinearCutoff R) (x 0)
  let di₁ := deriv (smoothLinearCutoff R) (x 1)
  let di₂ := deriv (smoothLinearCutoff R) (x 2)
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)
  ((-β * (i₁ + i₂) * ds) • p0 + (-β * s * di₁) • p1 + (-β * s * di₂) • p2).smulRight
      (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) +
    ((β * (i₁ + i₂) * ds) • p0 + ((β * s - (μ + u.1)) * di₁) • p1 +
      (β * s * di₂) • p2).smulRight (EuclideanSpace.single (1 : Fin 5) (1 : ℝ)) +
    ((-γ * di₂) • p2).smulRight (EuclideanSpace.single (2 : Fin 5) (1 : ℝ)) +
    (((u.1 : ℝ) * di₁) • p1).smulRight (EuclideanSpace.single (3 : Fin 5) (1 : ℝ))

private lemma hasFDerivAt_smoothLinearCutoff_proj (R : ℝ) (i : Fin 5)
    (x : EuclideanSpace ℝ (Fin 5)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ smoothLinearCutoff R (y i))
      (deriv (smoothLinearCutoff R) (x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have hd : HasDerivAt (smoothLinearCutoff R) (deriv (smoothLinearCutoff R) (x i)) (x i) :=
    (hasDerivAt_smoothLinearCutoff R (x i)).congr_deriv
      ((hasDerivAt_smoothLinearCutoff R (x i)).deriv).symm
  have hcomp := hd.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]

private lemma hasFDerivAt_localizedEpidemicField {u₁max u₂max : ℝ} (β μ θ p γ R : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (u : Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max) :
    HasFDerivAt (fun y ↦ localizedEpidemicField β μ θ p γ R (y, u))
      (localizedEpidemicFieldFDeriv β μ γ R x u) x := by
  have h0 := hasFDerivAt_smoothLinearCutoff_proj R 0 x
  have h1 := hasFDerivAt_smoothLinearCutoff_proj R 1 x
  have h2 := hasFDerivAt_smoothLinearCutoff_proj R 2 x
  have heq : (fun y ↦ localizedEpidemicField β μ θ p γ R (y, u)) =
      fun y ↦
        susceptibleRate β (smoothLinearCutoff R (y 0))
            (smoothLinearCutoff R (y 1)) (smoothLinearCutoff R (y 2)) •
          EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
        communityInfectedRate β μ (smoothLinearCutoff R (y 0))
            (smoothLinearCutoff R (y 1)) (smoothLinearCutoff R (y 2)) u.1 •
          EuclideanSpace.single (1 : Fin 5) (1 : ℝ) +
        travellerInfectedRate θ p γ (smoothLinearCutoff R (y 2)) u.2 •
          EuclideanSpace.single (2 : Fin 5) (1 : ℝ) +
        communityResourceRate (smoothLinearCutoff R (y 1)) u.1 •
          EuclideanSpace.single (3 : Fin 5) (1 : ℝ) +
        travellerResourceRate θ u.2 • EuclideanSpace.single (4 : Fin 5) (1 : ℝ) :=
    funext fun y ↦ localizedEpidemicField_eq_sum β μ θ p γ R y u
  rw [heq]
  have hf_foi : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 5) ↦
        β * smoothLinearCutoff R (y 0) *
          (smoothLinearCutoff R (y 1) + smoothLinearCutoff R (y 2)))
      (((β * (smoothLinearCutoff R (x 1) + smoothLinearCutoff R (x 2)) *
          deriv (smoothLinearCutoff R) (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)) +
        ((β * smoothLinearCutoff R (x 0) * deriv (smoothLinearCutoff R) (x 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)) +
        ((β * smoothLinearCutoff R (x 0) * deriv (smoothLinearCutoff R) (x 2)) •
          EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5))) x := by
    refine ((h0.const_mul β).mul (h1.add h2)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [Pi.add_apply, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  have hf0 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 5) ↦
        susceptibleRate β (smoothLinearCutoff R (y 0))
          (smoothLinearCutoff R (y 1)) (smoothLinearCutoff R (y 2)))
      ((-β * (smoothLinearCutoff R (x 1) + smoothLinearCutoff R (x 2)) *
          deriv (smoothLinearCutoff R) (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5) +
        (-β * smoothLinearCutoff R (x 0) * deriv (smoothLinearCutoff R) (x 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5) +
        (-β * smoothLinearCutoff R (x 0) * deriv (smoothLinearCutoff R) (x 2)) •
          EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)) x := by
    have heq0 : (fun y : EuclideanSpace ℝ (Fin 5) ↦
        susceptibleRate β (smoothLinearCutoff R (y 0))
          (smoothLinearCutoff R (y 1)) (smoothLinearCutoff R (y 2))) =
        fun y ↦ -(β * smoothLinearCutoff R (y 0) *
          (smoothLinearCutoff R (y 1) + smoothLinearCutoff R (y 2))) := by
      ext y; simp [susceptibleRate_apply]
    rw [heq0]
    refine hf_foi.neg.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [neg_apply, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring
  have hf1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 5) ↦
        communityInfectedRate β μ (smoothLinearCutoff R (y 0))
          (smoothLinearCutoff R (y 1)) (smoothLinearCutoff R (y 2)) u.1)
      ((β * (smoothLinearCutoff R (x 1) + smoothLinearCutoff R (x 2)) *
          deriv (smoothLinearCutoff R) (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5) +
        ((β * smoothLinearCutoff R (x 0) - (μ + u.1)) * deriv (smoothLinearCutoff R) (x 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5) +
        (β * smoothLinearCutoff R (x 0) * deriv (smoothLinearCutoff R) (x 2)) •
          EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)) x := by
    have heq1 : (fun y : EuclideanSpace ℝ (Fin 5) ↦
        communityInfectedRate β μ (smoothLinearCutoff R (y 0))
          (smoothLinearCutoff R (y 1)) (smoothLinearCutoff R (y 2)) u.1) =
        fun y ↦ β * smoothLinearCutoff R (y 0) *
            (smoothLinearCutoff R (y 1) + smoothLinearCutoff R (y 2)) -
          (μ + (u.1 : ℝ)) * smoothLinearCutoff R (y 1) := by
      ext y; simp [communityInfectedRate_apply]
    rw [heq1]
    refine (hf_foi.sub (h1.const_mul (μ + (u.1 : ℝ)))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [sub_apply, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring
  have hf2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 5) ↦
        travellerInfectedRate θ p γ (smoothLinearCutoff R (y 2)) u.2)
      ((-γ * deriv (smoothLinearCutoff R) (x 2)) •
        EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)) x := by
    have heq2 : (fun y : EuclideanSpace ℝ (Fin 5) ↦
        travellerInfectedRate θ p γ (smoothLinearCutoff R (y 2)) u.2) =
        fun y ↦ p * θ * (1 - (u.2 : ℝ)) - γ * smoothLinearCutoff R (y 2) := by
      ext y; simp [travellerInfectedRate_apply]
    rw [heq2]
    refine ((hasFDerivAt_const (p * θ * (1 - (u.2 : ℝ))) x).sub (h2.const_mul γ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [sub_apply, zero_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring
  have hf3 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 5) ↦
        communityResourceRate (smoothLinearCutoff R (y 1)) u.1)
      (((u.1 : ℝ) * deriv (smoothLinearCutoff R) (x 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)) x := by
    have heq3 : (fun y : EuclideanSpace ℝ (Fin 5) ↦
        communityResourceRate (smoothLinearCutoff R (y 1)) u.1) =
        fun y ↦ (u.1 : ℝ) * smoothLinearCutoff R (y 1) := by
      ext y; simp [communityResourceRate_apply]
    rw [heq3]
    refine (h1.const_mul (u.1 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring
  have hf4 : HasFDerivAt
      (fun _ : EuclideanSpace ℝ (Fin 5) ↦ travellerResourceRate θ u.2)
      (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) x :=
    hasFDerivAt_const (travellerResourceRate θ u.2) x
  have hsum := (((hf0.smul_const (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))).add
    (hf1.smul_const (EuclideanSpace.single (1 : Fin 5) (1 : ℝ)))).add
    (hf2.smul_const (EuclideanSpace.single (2 : Fin 5) (1 : ℝ)))).add
    (hf3.smul_const (EuclideanSpace.single (3 : Fin 5) (1 : ℝ))) |>.add
    (hf4.smul_const (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)))
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  dsimp only [localizedEpidemicFieldFDeriv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.zero_smulRight,
    add_zero, smul_apply, smul_eq_mul]

private lemma continuous_localizedEpidemicFieldFDeriv {u₁max u₂max : ℝ} (β μ γ R : ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin 5) × (Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max) ↦
      localizedEpidemicFieldFDeriv β μ γ R q.1 q.2) := by
  have hc (i : Fin 5) :
      Continuous (fun q : EuclideanSpace ℝ (Fin 5) × (Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max) ↦
        smoothLinearCutoff R (q.1 i)) :=
    (contDiff_smoothLinearCutoff R).continuous.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst)
  have hd_cont : Continuous (deriv (smoothLinearCutoff R)) :=
    (continuous_smoothLinearCutoffIntegrand R).congr fun z ↦
      ((hasDerivAt_smoothLinearCutoff R z).deriv).symm
  have hd (i : Fin 5) :
      Continuous (fun q : EuclideanSpace ℝ (Fin 5) × (Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max) ↦
        deriv (smoothLinearCutoff R) (q.1 i)) :=
    hd_cont.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst)
  have hu1 : Continuous (fun q : EuclideanSpace ℝ (Fin 5) ×
      (Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max) ↦ (q.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  let smulR (e : EuclideanSpace ℝ (Fin 5)) :
      (EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5)) :=
    ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5)) |>.flip e
  dsimp only [localizedEpidemicFieldFDeriv]
  exact (((smulR _).continuous.comp
    (((((continuous_const.mul ((hc 1).add (hc 2))).mul (hd 0)).smul continuous_const).add
      (((continuous_const.mul (hc 0)).mul (hd 1)).smul continuous_const)).add
      (((continuous_const.mul (hc 0)).mul (hd 2)).smul continuous_const))).add
    ((smulR _).continuous.comp
      (((((continuous_const.mul ((hc 1).add (hc 2))).mul (hd 0)).smul continuous_const).add
        ((((continuous_const.mul (hc 0)).sub (continuous_const.add hu1)).mul (hd 1)).smul
          continuous_const)).add
        (((continuous_const.mul (hc 0)).mul (hd 2)).smul continuous_const)))).add
    ((smulR _).continuous.comp (((continuous_const.mul (hd 2)).smul continuous_const))) |>.add
    ((smulR _).continuous.comp (((hu1.mul (hd 1)).smul continuous_const)))

private lemma norm_smulRight_proj_le {c : ℝ} {C : ℝ} (hc : |c| ≤ C) (i j : Fin 5) :
    ‖(c • EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single j (1 : ℝ))‖ ≤ C := by
  have he : ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := by
    rw [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 5)).1 j]
  have hp : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa only [EuclideanSpace.coe_proj, one_mul] using PiLp.norm_apply_le x i
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
  calc |c| * ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ * ‖EuclideanSpace.single j (1 : ℝ)‖
    _ ≤ C * 1 * 1 := mul_le_mul (mul_le_mul hc hp (norm_nonneg _) (abs_nonneg _ |>.trans hc))
        he (norm_nonneg _) (mul_nonneg (abs_nonneg _ |>.trans hc) zero_le_one)
    _ = C := by ring

private lemma abs_mul_le_of_le_one {a b C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ 1) :
    |a * b| ≤ C := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)).trans_eq (mul_one C)

/-- Existence of uniform state-value and state-Jacobian bounds `(M, L)` certifying
`Dynamics.IsRegularControlField` for `localizedEpidemicField β μ θ p γ R` over the compact
control box `Icc 0 u₁max × Icc 0 u₂max`. -/
theorem exists_isRegularControlField_localizedEpidemicField
    {β μ θ p γ u₁max u₂max R : ℝ} (hR : 0 ≤ R) (hu₁ : 0 ≤ u₁max) (hu₂ : 0 ≤ u₂max) :
    ∃ M L : ℝ,
      IsRegularControlField (localizedEpidemicField (u₁max := u₁max) (u₂max := u₂max) β μ θ p γ R)
        M L := by
  let B : ℝ := 2 * (R + 1)
  have hB_nn : 0 ≤ B := by positivity
  let M : ℝ := (|β| * B * (B + B)) + (|β| * B * (B + B) + (|μ| + u₁max) * B) +
    (|p * θ| * (1 + u₂max) + |γ| * B) + (u₁max * B) + (|θ| * u₂max)
  let L : ℝ := ((|β| * (B + B)) + (|β| * B) + (|β| * B)) +
    ((|β| * (B + B)) + (|β| * B + (|μ| + u₁max)) + (|β| * B)) + |γ| + u₁max
  have hfderiv_eq : ∀ x u,
      fderiv ℝ (fun y ↦ localizedEpidemicField (u₁max := u₁max) (u₂max := u₂max) β μ θ p γ R
        (y, u)) x = localizedEpidemicFieldFDeriv β μ γ R x u :=
    fun x u ↦ (hasFDerivAt_localizedEpidemicField β μ θ p γ R x u).fderiv
  have hcd : ∀ u : Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max,
      ContDiff ℝ 1 (fun x ↦ localizedEpidemicField β μ θ p γ R (x, u)) := fun u ↦ by
    refine contDiff_one_iff_fderiv.mpr ⟨fun x ↦
      (hasFDerivAt_localizedEpidemicField β μ θ p γ R x u).differentiableAt, ?_⟩
    exact (continuous_localizedEpidemicFieldFDeriv β μ γ R).comp
      (continuous_id.prodMk continuous_const) |>.congr fun x ↦ (hfderiv_eq x u).symm
  have hcfderiv : Continuous (fun q : EuclideanSpace ℝ (Fin 5) ×
      (Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max) ↦
      fderiv ℝ (fun y ↦ localizedEpidemicField β μ θ p γ R (y, q.2)) q.1) :=
    (continuous_localizedEpidemicFieldFDeriv β μ γ R).congr fun q ↦ (hfderiv_eq q.1 q.2).symm
  refine ⟨M, L, by positivity, by positivity,
    continuous_localizedEpidemicField_coord β μ θ p γ R, hcd, hcfderiv, ?_, ?_⟩
  · intro x u
    have hs := abs_smoothLinearCutoff_le hR (x 0)
    have hi₁ := abs_smoothLinearCutoff_le hR (x 1)
    have hi₂ := abs_smoothLinearCutoff_le hR (x 2)
    have hu1_abs : |(u.1 : ℝ)| ≤ u₁max := by rw [abs_of_nonneg u.1.2.1]; exact u.1.2.2
    have hu2_abs : |(u.2 : ℝ)| ≤ u₂max := by rw [abs_of_nonneg u.2.2.1]; exact u.2.2.2
    rw [localizedEpidemicField_eq_sum]
    have h0 : |susceptibleRate β (smoothLinearCutoff R (x 0))
        (smoothLinearCutoff R (x 1)) (smoothLinearCutoff R (x 2))| ≤ |β| * B * (B + B) := by
      rw [susceptibleRate_apply, abs_mul, abs_mul, abs_neg]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
        ((abs_add_le _ _).trans (add_le_add hi₁ hi₂)) (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) hB_nn)
    have h1 : |communityInfectedRate β μ (smoothLinearCutoff R (x 0))
        (smoothLinearCutoff R (x 1)) (smoothLinearCutoff R (x 2)) u.1| ≤
        |β| * B * (B + B) + (|μ| + u₁max) * B := by
      rw [communityInfectedRate_apply]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
          ((abs_add_le _ _).trans (add_le_add hi₁ hi₂)) (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) hB_nn)
      · rw [abs_mul]
        exact mul_le_mul ((abs_add_le _ _).trans (add_le_add le_rfl hu1_abs)) hi₁ (abs_nonneg _)
          (add_nonneg (abs_nonneg _) hu₁)
    have h2 : |travellerInfectedRate θ p γ (smoothLinearCutoff R (x 2)) u.2| ≤
        |p * θ| * (1 + u₂max) + |γ| * B := by
      rw [travellerInfectedRate_apply]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (by simpa using hu2_abs)) (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hi₂ (abs_nonneg _)
    have h3 : |communityResourceRate (smoothLinearCutoff R (x 1)) u.1| ≤ u₁max * B := by
      rw [communityResourceRate_apply, abs_mul]
      exact mul_le_mul hu1_abs hi₁ (abs_nonneg _) hu₁
    have h4 : |travellerResourceRate θ u.2| ≤ |θ| * u₂max := by
      rw [travellerResourceRate_apply, abs_mul]
      exact mul_le_mul_of_nonneg_left hu2_abs (abs_nonneg _)
    have hsm : ∀ (c : ℝ) (i : Fin 5), ‖c • EuclideanSpace.single i (1 : ℝ)‖ ≤ |c| := fun c i ↦ by
      rw [norm_smul, Real.norm_eq_abs,
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 5)).1 i, mul_one]
    calc ‖_‖
      _ ≤ ‖susceptibleRate β (smoothLinearCutoff R (x 0))
              (smoothLinearCutoff R (x 1)) (smoothLinearCutoff R (x 2)) •
            EuclideanSpace.single (0 : Fin 5) (1 : ℝ)‖ +
          ‖communityInfectedRate β μ (smoothLinearCutoff R (x 0))
              (smoothLinearCutoff R (x 1)) (smoothLinearCutoff R (x 2)) u.1 •
            EuclideanSpace.single (1 : Fin 5) (1 : ℝ)‖ +
          ‖travellerInfectedRate θ p γ (smoothLinearCutoff R (x 2)) u.2 •
            EuclideanSpace.single (2 : Fin 5) (1 : ℝ)‖ +
          ‖communityResourceRate (smoothLinearCutoff R (x 1)) u.1 •
            EuclideanSpace.single (3 : Fin 5) (1 : ℝ)‖ +
          ‖travellerResourceRate θ u.2 • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)‖ := by
          grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
      _ ≤ M := by
          dsimp only [M]
          have s0 := hsm (susceptibleRate β (smoothLinearCutoff R (x 0))
            (smoothLinearCutoff R (x 1)) (smoothLinearCutoff R (x 2))) 0
          have s1 := hsm (communityInfectedRate β μ (smoothLinearCutoff R (x 0))
            (smoothLinearCutoff R (x 1)) (smoothLinearCutoff R (x 2)) u.1) 1
          have s2 := hsm (travellerInfectedRate θ p γ (smoothLinearCutoff R (x 2)) u.2) 2
          have s3 := hsm (communityResourceRate (smoothLinearCutoff R (x 1)) u.1) 3
          have s4 := hsm (travellerResourceRate θ u.2) 4
          linarith
  · intro x u
    rw [hfderiv_eq x u]
    dsimp only [localizedEpidemicFieldFDeriv]
    have hs := abs_smoothLinearCutoff_le hR (x 0)
    have hi₁ := abs_smoothLinearCutoff_le hR (x 1)
    have hi₂ := abs_smoothLinearCutoff_le hR (x 2)
    have hds := abs_deriv_smoothLinearCutoff_le_one R (x 0)
    have hdi₁ := abs_deriv_smoothLinearCutoff_le_one R (x 1)
    have hdi₂ := abs_deriv_smoothLinearCutoff_le_one R (x 2)
    have hu1_abs : |(u.1 : ℝ)| ≤ u₁max := by rw [abs_of_nonneg u.1.2.1]; exact u.1.2.2
    have h_add_sr : ∀ (a b : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) (e : EuclideanSpace ℝ (Fin 5)),
        (a + b).smulRight e = a.smulRight e + b.smulRight e := fun a b e ↦ by
      ext v; simp [add_smul]
    have hsm_a : ‖((-β * (smoothLinearCutoff R (x 1) + smoothLinearCutoff R (x 2)) *
          deriv (smoothLinearCutoff R) (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5) +
          (-β * smoothLinearCutoff R (x 0) * deriv (smoothLinearCutoff R) (x 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5) +
          (-β * smoothLinearCutoff R (x 0) * deriv (smoothLinearCutoff R) (x 2)) •
            EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).smulRight
          (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))‖ ≤
        |β| * (B + B) + |β| * B + |β| * B := by
      rw [h_add_sr, h_add_sr]
      have ha1 : |-β * (smoothLinearCutoff R (x 1) + smoothLinearCutoff R (x 2))| ≤
          |β| * (B + B) := by
        rw [neg_mul, abs_neg, abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hi₁ hi₂))
          (abs_nonneg _)
      have ha2 : |-β * smoothLinearCutoff R (x 0)| ≤ |β| * B := by
        rw [neg_mul, abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      have n1 := norm_smulRight_proj_le (abs_mul_le_of_le_one ha1 hds) 0 0
      have n2 := norm_smulRight_proj_le (abs_mul_le_of_le_one ha2 hdi₁) 1 0
      have n3 := norm_smulRight_proj_le (abs_mul_le_of_le_one ha2 hdi₂) 2 0
      grw [norm_add_le, norm_add_le]; linarith
    have hsm_b : ‖((β * (smoothLinearCutoff R (x 1) + smoothLinearCutoff R (x 2)) *
          deriv (smoothLinearCutoff R) (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5) +
          ((β * smoothLinearCutoff R (x 0) - (μ + u.1)) * deriv (smoothLinearCutoff R) (x 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5) +
          (β * smoothLinearCutoff R (x 0) * deriv (smoothLinearCutoff R) (x 2)) •
            EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).smulRight
          (EuclideanSpace.single (1 : Fin 5) (1 : ℝ))‖ ≤
        |β| * (B + B) + (|β| * B + (|μ| + u₁max)) + |β| * B := by
      rw [h_add_sr, h_add_sr]
      have hb1 : |β * (smoothLinearCutoff R (x 1) + smoothLinearCutoff R (x 2))| ≤
          |β| * (B + B) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hi₁ hi₂))
          (abs_nonneg _)
      have hb2 : |β * smoothLinearCutoff R (x 0) - (μ + u.1)| ≤ |β| * B + (|μ| + u₁max) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans
          (add_le_add le_rfl hu1_abs)))
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      have hb3 : |β * smoothLinearCutoff R (x 0)| ≤ |β| * B := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      have n1 := norm_smulRight_proj_le (abs_mul_le_of_le_one hb1 hds) 0 1
      have n2 := norm_smulRight_proj_le (abs_mul_le_of_le_one hb2 hdi₁) 1 1
      have n3 := norm_smulRight_proj_le (abs_mul_le_of_le_one hb3 hdi₂) 2 1
      grw [norm_add_le, norm_add_le]; linarith
    have hsm_c : ‖((-γ * deriv (smoothLinearCutoff R) (x 2)) •
        EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).smulRight
        (EuclideanSpace.single (2 : Fin 5) (1 : ℝ))‖ ≤ |γ| :=
      norm_smulRight_proj_le (abs_mul_le_of_le_one (by rw [abs_neg]) hdi₂) 2 2
    have hsm_d : ‖(((u.1 : ℝ) * deriv (smoothLinearCutoff R) (x 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).smulRight
        (EuclideanSpace.single (3 : Fin 5) (1 : ℝ))‖ ≤ u₁max :=
      norm_smulRight_proj_le (abs_mul_le_of_le_one hu1_abs hdi₁) 1 3
    calc ‖_‖
      _ ≤ _ := by grw [norm_add_le, norm_add_le, norm_add_le]
      _ ≤ L := by dsimp only [L]; linarith

private lemma controlBox_aestronglyMeasurable {u₁max u₂max T : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁m : 0 ≤ u₁max) (hu₂m : 0 ≤ u₂max)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂) :
    ∃ u : ℝ → (Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max),
      AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), (u t).1.1 = u₁ t ∧ (u t).2.1 = u₂ t) := by
  rw [isMeasurableAdmissibleControl_iff] at hu
  rcases hu with ⟨hm₁, hm₂, hb₁, hb₂⟩
  let cl₁ : ℝ → Icc (0 : ℝ) u₁max := fun r ↦
    ⟨max 0 (min u₁max r), le_max_left _ _, max_le hu₁m (min_le_left _ _)⟩
  let cl₂ : ℝ → Icc (0 : ℝ) u₂max := fun r ↦
    ⟨max 0 (min u₂max r), le_max_left _ _, max_le hu₂m (min_le_left _ _)⟩
  have hcl₁_cont : Continuous cl₁ :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hcl₂_cont : Continuous cl₂ :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  refine ⟨fun t ↦ (cl₁ (u₁ t), cl₂ (u₂ t)),
    (hcl₁_cont.comp_aestronglyMeasurable hm₁).prodMk (hcl₂_cont.comp_aestronglyMeasurable hm₂), ?_⟩
  filter_upwards [hb₁, hb₂] with t ht₁ ht₂
  exact ⟨by dsimp [cl₁]; rw [min_eq_right ht₁.2, max_eq_right ht₁.1],
    by dsimp [cl₂]; rw [min_eq_right ht₂.2, max_eq_right ht₂.1]⟩

/-- For `R = epidemicCutoffRadius S₀ I₁₀ I₂₀ θ p u₁max u₂max T`, every controlled trajectory of
`localizedEpidemicField` starting from `!₂[S₀, I₁₀, I₂₀, 0, 0]` stays strictly inside the cutoff
region `|x t i| < R` for `i ∈ {0, 1, 2}` on `[0, T]`, and therefore defines an exact
`IsCaratheodoryEpidemicTrajectory`. -/
theorem controlTraj_localizedEpidemicField_isCaratheodoryEpidemicTrajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ M L : ℝ}
    (hT : 0 ≤ T) (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ)
    (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 ≤ u₁max) (hu₂max : u₂max ∈ Ico 0 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hf : IsRegularControlField
      (localizedEpidemicField (u₁max := u₁max) (u₂max := u₂max) β μ θ p γ
        (epidemicCutoffRadius S₀ I₁₀ I₂₀ θ p u₁max u₂max T)) M L)
    (u : EkelandControl 0 T (Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max)) :
    let R := epidemicCutoffRadius S₀ I₁₀ I₂₀ θ p u₁max u₂max T
    let x := controlTraj hf hT !₂[S₀, I₁₀, I₂₀, 0, 0] u
    (∀ t ∈ Icc 0 T, |x t 0| < R ∧ |x t 1| < R ∧ |x t 2| < R) ∧
      IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
        (fun t ↦ ((u.rep t).1 : ℝ)) (fun t ↦ ((u.rep t).2 : ℝ))
        (fun t ↦ x t 0) (fun t ↦ x t 1) (fun t ↦ x t 2) (fun t ↦ x t 3) (fun t ↦ x t 4) := by
  intro R x
  have hx_cont : ContinuousOn x (Icc 0 T) := continuousOn_controlTraj hf hT _ u
  have hx_ac : AbsolutelyContinuousOnInterval x 0 T :=
    absolutelyContinuousOnInterval_controlTraj hf hT _ u
  have hx_deriv := ae_hasDerivAt_controlTraj hf hT (!₂[S₀, I₁₀, I₂₀, 0, 0]) u
  have hcomp_ac : ∀ i : Fin 5, AbsolutelyContinuousOnInterval (fun t ↦ x t i) 0 T := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac
  have hcomp_deriv : ∀ i : Fin 5, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ x s i) (localizedEpidemicField β μ θ p γ R (x t, u.rep t) i) t :=
    fun i ↦ hx_deriv.mono fun t ht ↦
      HasFDerivAt.comp_hasDerivAt t (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt ht
  have hx0_eq : ∀ i : Fin 5,
      x 0 i = (!₂[S₀, I₁₀, I₂₀, 0, 0] : EuclideanSpace ℝ (Fin 5)) i := fun i ↦ by
    dsimp only [x]; rw [controlTraj_initial]
  have hu_adm : IsMeasurableAdmissibleControl u₁max u₂max T
      (fun t ↦ ((u.rep t).1 : ℝ)) (fun t ↦ ((u.rep t).2 : ℝ)) :=
    ⟨(continuous_subtype_val.comp continuous_fst).comp_aestronglyMeasurable
        u.aestronglyMeasurable_rep,
      (continuous_subtype_val.comp continuous_snd).comp_aestronglyMeasurable
        u.aestronglyMeasurable_rep,
      Eventually.of_forall fun t ↦ (u.rep t).1.2,
      Eventually.of_forall fun t ↦ (u.rep t).2.2⟩
  have h_traj_on : ∀ t₁ ∈ Icc 0 T,
      (∀ t ∈ Icc 0 t₁, |x t 0| ≤ R ∧ |x t 1| ≤ R ∧ |x t 2| ≤ R) →
      IsCaratheodoryEpidemicTrajectory β μ θ p γ t₁ S₀ I₁₀ I₂₀
        (fun t ↦ ((u.rep t).1 : ℝ)) (fun t ↦ ((u.rep t).2 : ℝ))
        (fun t ↦ x t 0) (fun t ↦ x t 1) (fun t ↦ x t 2) (fun t ↦ x t 3) (fun t ↦ x t 4) := by
    intro t₁ ht₁ hbd
    have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁.2
    have hsub_u : uIcc 0 t₁ ⊆ uIcc 0 T := by rwa [uIcc_of_le ht₁.1, uIcc_of_le hT]
    rw [isCaratheodoryEpidemicTrajectory_iff]
    refine ⟨by simpa using hx0_eq 0, by simpa using hx0_eq 1, by simpa using hx0_eq 2,
      by simpa using hx0_eq 3, by simpa using hx0_eq 4,
      (hcomp_ac 0).mono hsub_u, (hcomp_ac 1).mono hsub_u, (hcomp_ac 2).mono hsub_u,
      (hcomp_ac 3).mono hsub_u, (hcomp_ac 4).mono hsub_u, ?_⟩
    have hd_all := (hcomp_deriv 0).and ((hcomp_deriv 1).and
      ((hcomp_deriv 2).and ((hcomp_deriv 3).and (hcomp_deriv 4))))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hd_all,
      ae_restrict_mem measurableSet_Icc] with t ⟨hd0, hd1, hd2, hd3, hd4⟩ ht
    have ht_bd := hbd t ht
    have hc0 : smoothLinearCutoff R (x t 0) = x t 0 := smoothLinearCutoff_eq_self ht_bd.1
    have hc1 : smoothLinearCutoff R (x t 1) = x t 1 := smoothLinearCutoff_eq_self ht_bd.2.1
    have hc2 : smoothLinearCutoff R (x t 2) = x t 2 := smoothLinearCutoff_eq_self ht_bd.2.2
    have hloc (i : Fin 5) : localizedEpidemicField β μ θ p γ R (x t, u.rep t) i =
        (!₂[susceptibleRate β (x t 0) (x t 1) (x t 2),
          communityInfectedRate β μ (x t 0) (x t 1) (x t 2) (u.rep t).1,
          travellerInfectedRate θ p γ (x t 2) (u.rep t).2,
          communityResourceRate (x t 1) (u.rep t).1,
          travellerResourceRate θ (u.rep t).2] : EuclideanSpace ℝ (Fin 5)) i := by
      dsimp only [localizedEpidemicField]; rw [hc0, hc1, hc2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [hloc 0] using hd0
    · simpa [hloc 1] using hd1
    · simpa [hloc 2] using hd2
    · simpa [hloc 3] using hd3
    · simpa [hloc 4] using hd4
  have h_exit : ∀ t ∈ Icc 0 T, |x t 0| < R ∧ |x t 1| < R ∧ |x t 2| < R := by
    by_contra hnot
    push Not at hnot
    let B : Set ℝ := {t ∈ Icc 0 T | R ≤ |x t 0| ∨ R ≤ |x t 1| ∨ R ≤ |x t 2|}
    have hB_ne : B.Nonempty := by
      obtain ⟨t, ht, hbad⟩ := hnot
      refine ⟨t, ht, ?_⟩
      by_cases c0 : R ≤ |x t 0|
      · exact Or.inl c0
      · by_cases c1 : R ≤ |x t 1|
        · exact Or.inr (Or.inl c1)
        · exact Or.inr (Or.inr (hbad (not_le.mp c0) (not_le.mp c1)))
    have hB_closed : IsClosed B := by
      have hc : ∀ i : Fin 5, ContinuousOn (fun t ↦ |x t i|) (Icc 0 T) := fun i ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx_cont).abs
      have h0 : IsClosed {t ∈ Icc 0 T | R ≤ |x t 0|} :=
        (hc 0).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have h1 : IsClosed {t ∈ Icc 0 T | R ≤ |x t 1|} :=
        (hc 1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have h2 : IsClosed {t ∈ Icc 0 T | R ≤ |x t 2|} :=
        (hc 2).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hB_eq : B = {t ∈ Icc 0 T | R ≤ |x t 0|} ∪ {t ∈ Icc 0 T | R ≤ |x t 1|} ∪
          {t ∈ Icc 0 T | R ≤ |x t 2|} := by
        ext t; simp only [B, mem_union, mem_ofPred_eq]; tauto
      rw [hB_eq]; exact (h0.union h1).union h2
    have hB_bdd : BddBelow B := ⟨0, fun t ht ↦ ht.1.1⟩
    set t₁ : ℝ := sInf B
    have ht₁_mem : t₁ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    have ht₁_Icc : t₁ ∈ Icc 0 T := ht₁_mem.1
    have h0_lt_t₁ : 0 < t₁ := by
      by_contra h0
      have ht₁0 : t₁ = 0 := le_antisymm (not_lt.mp h0) ht₁_Icc.1
      have hbad0 : R ≤ |x 0 0| ∨ R ≤ |x 0 1| ∨ R ≤ |x 0 2| := ht₁0 ▸ ht₁_mem.2
      have hx00 : x 0 0 = S₀ := by simpa using hx0_eq 0
      have hx01 : x 0 1 = I₁₀ := by simpa using hx0_eq 1
      have hx02 : x 0 2 = I₂₀ := by simpa using hx0_eq 2
      rw [hx00, hx01, hx02, abs_of_pos hS₀, abs_of_pos hI₁₀, abs_of_pos hI₂₀] at hbad0
      dsimp only [R, epidemicCutoffRadius] at hbad0
      have h1 : 0 ≤ p * θ * T := mul_nonneg (mul_nonneg hp.1.le hθ.le) hT
      have h2 : 0 ≤ u₁max * (S₀ + I₁₀) * T := mul_nonneg (mul_nonneg hu₁max (by linarith)) hT
      have h3 : 0 ≤ θ * u₂max * T := mul_nonneg (mul_nonneg hθ.le hu₂max.1) hT
      rcases hbad0 with h | h | h <;> linarith
    have hlt_left : ∀ s ∈ Ico 0 t₁, |x s 0| < R ∧ |x s 1| < R ∧ |x s 2| < R := fun s hs ↦ by
      by_contra hbad
      have hsB : s ∈ B := ⟨⟨hs.1, hs.2.le.trans ht₁_Icc.2⟩, by
        by_contra hlt3; push Not at hlt3; exact hbad ⟨hlt3.1, hlt3.2.1, hlt3.2.2⟩⟩
      exact absurd (csInf_le hB_bdd hsB) (not_le_of_gt hs.2)
    have hbd_t₁ : ∀ t ∈ Icc 0 t₁, |x t 0| ≤ R ∧ |x t 1| ≤ R ∧ |x t 2| ≤ R := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have htend : ∀ i : Fin 5, Tendsto (fun s ↦ |x s i|) (𝓝[<] t₁) (𝓝 |x t₁ i|) := fun i ↦
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx_cont).abs t₁
            ht₁_Icc).tendsto.mono_left
            (nhdsWithin_le_of_mem (Icc_mem_nhdsLT_of_mem ⟨h0_lt_t₁, ht₁_Icc.2⟩))
        have hmem_ev : ∀ᶠ s in 𝓝[<] t₁, s ∈ Ico 0 t₁ := by
          filter_upwards [Ioo_mem_nhdsLT h0_lt_t₁] with s hs
          exact ⟨hs.1.le, hs.2⟩
        exact ⟨le_of_tendsto (htend 0) (hmem_ev.mono fun s hs ↦ (hlt_left s hs).1.le),
          le_of_tendsto (htend 1) (hmem_ev.mono fun s hs ↦ (hlt_left s hs).2.1.le),
          le_of_tendsto (htend 2) (hmem_ev.mono fun s hs ↦ (hlt_left s hs).2.2.le)⟩
      · have h := hlt_left t ⟨ht.1, hlt⟩; exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
    have htraj₁ := h_traj_on t₁ ht₁_Icc hbd_t₁
    have hu_adm₁ : IsMeasurableAdmissibleControl u₁max u₂max t₁
        (fun t ↦ ((u.rep t).1 : ℝ)) (fun t ↦ ((u.rep t).2 : ℝ)) := by
      have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁_Icc.2
      exact ⟨hu_adm.1.mono_measure (Measure.restrict_mono hsub le_rfl),
        hu_adm.2.1.mono_measure (Measure.restrict_mono hsub le_rfl),
        ae_restrict_of_ae_restrict_of_subset hsub hu_adm.2.2.1,
        ae_restrict_of_ae_restrict_of_subset hsub hu_adm.2.2.2⟩
    have hS_pos := susceptible_pos_of_isCaratheodoryEpidemicTrajectory htraj₁ ht₁_Icc.1 hS₀
      t₁ (right_mem_Icc.mpr ht₁_Icc.1)
    have hS_le := susceptible_le_initial_of_isCaratheodoryEpidemicTrajectory htraj₁ hu_adm₁
      ht₁_Icc.1 hβ.le hp.1.le hθ.le hu₂max.2.le hS₀ hI₁₀ hI₂₀ t₁ (right_mem_Icc.mpr ht₁_Icc.1)
    have hI₁_pos := communityInfected_pos_of_isCaratheodoryEpidemicTrajectory htraj₁ hu_adm₁
      ht₁_Icc.1 hβ.le hp.1.le hθ.le hu₂max.2.le hS₀ hI₁₀ hI₂₀ t₁ (right_mem_Icc.mpr ht₁_Icc.1)
    have hI₁_le := communityInfected_le_of_isCaratheodoryEpidemicTrajectory htraj₁ hu_adm₁
      ht₁_Icc.1 hβ.le hμ.le hp.1.le hθ.le hu₂max.2.le hS₀ hI₁₀ hI₂₀ t₁ (right_mem_Icc.mpr ht₁_Icc.1)
    have hI₂_pos := travellerInfected_pos_of_isCaratheodoryEpidemicTrajectory htraj₁ hu_adm₁
      ht₁_Icc.1 hp.1.le hθ.le hu₂max.2.le hI₂₀ t₁ (right_mem_Icc.mpr ht₁_Icc.1)
    have hI₂_le := travellerInfected_le_of_isCaratheodoryEpidemicTrajectory htraj₁ hu_adm₁
      ht₁_Icc.1 hp.1.le hθ.le hγ.le hI₂₀.le t₁ (right_mem_Icc.mpr ht₁_Icc.1)
    have hpθ : 0 ≤ p * θ := mul_nonneg hp.1.le hθ.le
    have h1 : 0 ≤ u₁max * (S₀ + I₁₀) * T := mul_nonneg (mul_nonneg hu₁max (by linarith)) hT
    have h2 : 0 ≤ θ * u₂max * T := mul_nonneg (mul_nonneg hθ.le hu₂max.1) hT
    have hpt1 : p * θ * t₁ ≤ p * θ * T := mul_le_mul_of_nonneg_left ht₁_Icc.2 hpθ
    have h0_lt : |x t₁ 0| < R := by
      rw [abs_of_pos hS_pos]; dsimp only [R, epidemicCutoffRadius]; linarith [mul_nonneg hpθ hT]
    have h1_lt : |x t₁ 1| < R := by
      rw [abs_of_pos hI₁_pos]; dsimp only [R, epidemicCutoffRadius]; linarith [mul_nonneg hpθ hT]
    have h2_lt : |x t₁ 2| < R := by
      rw [abs_of_pos hI₂_pos]; dsimp only [R, epidemicCutoffRadius]; linarith
    rcases ht₁_mem.2 with h | h | h <;> linarith
  exact ⟨h_exit, h_traj_on T (right_mem_Icc.mpr hT)
    fun t ht ↦ ⟨(h_exit t ht).1.le, (h_exit t ht).2.1.le, (h_exit t ht).2.2.le⟩⟩

private lemma epidemicCutoffRadius_nonneg {S₀ I₁₀ I₂₀ θ p u₁max u₂max T : ℝ}
    (hT : 0 ≤ T) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hu₁ : 0 ≤ u₁max) (hu₂ : 0 ≤ u₂max)
    (hS₀ : 0 ≤ S₀) (hI₁₀ : 0 ≤ I₁₀) (hI₂₀ : 0 ≤ I₂₀) :
    0 ≤ epidemicCutoffRadius S₀ I₁₀ I₂₀ θ p u₁max u₂max T := by
  dsimp only [epidemicCutoffRadius]
  have h1 : 0 ≤ p * θ * T := mul_nonneg (mul_nonneg hp hθ) hT
  have h2 : 0 ≤ u₁max * (S₀ + I₁₀) * T := mul_nonneg (mul_nonneg hu₁ (by linarith)) hT
  have h3 : 0 ≤ θ * u₂max * T := mul_nonneg (mul_nonneg hθ hu₂) hT
  linarith

/-- Uniqueness of Carathéodory epidemic trajectories on `[0, T]` (`0 ≤ T`): any two
Carathéodory solutions driven by almost-everywhere equal measurable admissible controls coincide
pointwise on `[0, T]`. -/
theorem eqOn_of_isCaratheodoryEpidemicTrajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ}
    {u₁ u₂ v₁ v₂ S I₁ I₂ U₁ U₂ S' I₁' I₂' U₁' U₂' : ℝ → ℝ}
    (hT : 0 ≤ T) (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ)
    (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 ≤ u₁max) (hu₂max : u₂max ∈ Ico 0 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hv : IsMeasurableAdmissibleControl u₁max u₂max T v₁ v₂)
    (hu_eq : u₁ =ᵐ[volume.restrict (Icc 0 T)] v₁)
    (hv_eq : u₂ =ᵐ[volume.restrict (Icc 0 T)] v₂)
    (htraj₁ : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (htraj₂ : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ v₁ v₂ S' I₁' I₂' U₁' U₂') :
    EqOn S S' (Icc 0 T) ∧ EqOn I₁ I₁' (Icc 0 T) ∧ EqOn I₂ I₂' (Icc 0 T) ∧
      EqOn U₁ U₁' (Icc 0 T) ∧ EqOn U₂ U₂' (Icc 0 T) := by
  let R := epidemicCutoffRadius S₀ I₁₀ I₂₀ θ p u₁max u₂max T
  have hR_nn := epidemicCutoffRadius_nonneg hT hp.1.le hθ.le hu₁max hu₂max.1 hS₀.le hI₁₀.le hI₂₀.le
  obtain ⟨M, L, hf⟩ := exists_isRegularControlField_localizedEpidemicField
    (β := β) (μ := μ) (θ := θ) (p := p) (γ := γ) hR_nn hu₁max hu₂max.1
  obtain ⟨u, hu_m, hu_ae⟩ := controlBox_aestronglyMeasurable hu₁max hu₂max.1 hu
  let eu : EkelandControl 0 T (Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max) := EkelandControl.mk u hu_m
  have hrep : eu.rep =ᵐ[volume.restrict (Icc 0 T)] u := EkelandControl.rep_mk_ae u hu_m
  have heu_ae : (fun t ↦ ((eu.rep t).1 : ℝ)) =ᵐ[volume.restrict (Icc 0 T)] u₁ ∧
      (fun t ↦ ((eu.rep t).2 : ℝ)) =ᵐ[volume.restrict (Icc 0 T)] u₂ :=
    ⟨(hrep.and hu_ae).mono fun _ ⟨h, ha⟩ ↦ by dsimp only; rw [h]; exact ha.1,
     (hrep.and hu_ae).mono fun _ ⟨h, ha⟩ ↦ by dsimp only; rw [h]; exact ha.2⟩
  have h_eq_traj : ∀ {w₁ w₂ Sa I₁a I₂a U₁a U₂a : ℝ → ℝ},
      IsMeasurableAdmissibleControl u₁max u₂max T w₁ w₂ →
      w₁ =ᵐ[volume.restrict (Icc 0 T)] (fun t ↦ ((eu.rep t).1 : ℝ)) →
      w₂ =ᵐ[volume.restrict (Icc 0 T)] (fun t ↦ ((eu.rep t).2 : ℝ)) →
      IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ w₁ w₂ Sa I₁a I₂a U₁a U₂a →
      EqOn (fun t ↦ (!₂[Sa t, I₁a t, I₂a t, U₁a t, U₂a t] : EuclideanSpace ℝ (Fin 5)))
        (controlTraj hf hT !₂[S₀, I₁₀, I₂₀, 0, 0] eu) (Icc 0 T) := by
    intro w₁ w₂ Sa I₁a I₂a U₁a U₂a hw hw₁_ae hw₂_ae htr
    obtain ⟨hcS, hcI₁, hcI₂, hcU₁, hcU₂, hint⟩ :=
      (isCaratheodoryEpidemicTrajectory_iff_integral hT hw).mp htr
    have hS_pos := susceptible_pos_of_isCaratheodoryEpidemicTrajectory htr hT hS₀
    have hS_le := susceptible_le_initial_of_isCaratheodoryEpidemicTrajectory htr hw hT hβ.le
      hp.1.le hθ.le hu₂max.2.le hS₀ hI₁₀ hI₂₀
    have hI₁_pos := communityInfected_pos_of_isCaratheodoryEpidemicTrajectory htr hw hT hβ.le
      hp.1.le hθ.le hu₂max.2.le hS₀ hI₁₀ hI₂₀
    have hI₁_le := communityInfected_le_of_isCaratheodoryEpidemicTrajectory htr hw hT hβ.le hμ.le
      hp.1.le hθ.le hu₂max.2.le hS₀ hI₁₀ hI₂₀
    have hI₂_pos := travellerInfected_pos_of_isCaratheodoryEpidemicTrajectory htr hw hT hp.1.le
      hθ.le hu₂max.2.le hI₂₀
    have hI₂_le := travellerInfected_le_of_isCaratheodoryEpidemicTrajectory htr hw hT hp.1.le
      hθ.le hγ.le hI₂₀.le
    let y : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ !₂[Sa t, I₁a t, I₂a t, U₁a t, U₂a t]
    have hy_cont : ContinuousOn y (Icc 0 T) :=
      (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i ↦ by
        fin_cases i <;> assumption)
    refine eqOn_controlTraj_of_eq_add_intervalIntegral hf hT hy_cont fun t ht ↦ ?_
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have h_congr : (fun s ↦ localizedEpidemicField β μ θ p γ R (y s, eu.rep s)) =ᵐ[
        volume.restrict (uIoc 0 t)]
        fun s ↦ !₂[susceptibleRate β (Sa s) (I₁a s) (I₂a s),
          communityInfectedRate β μ (Sa s) (I₁a s) (I₂a s) (w₁ s),
          travellerInfectedRate θ p γ (I₂a s) (w₂ s),
          communityResourceRate (I₁a s) (w₁ s),
          travellerResourceRate θ (w₂ s)] := by
      rw [uIoc_of_le ht.1]
      have hae1 := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hsub) hw₁_ae
      have hae2 := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hsub) hw₂_ae
      filter_upwards [hae1, hae2, ae_restrict_mem measurableSet_Ioc] with s hs1 hs2 hst
      have hs : s ∈ Icc 0 T := hsub (Ioc_subset_Icc_self hst)
      have hpθ : 0 ≤ p * θ := mul_nonneg hp.1.le hθ.le
      have h1_nn : 0 ≤ u₁max * (S₀ + I₁₀) * T := mul_nonneg (mul_nonneg hu₁max (by linarith)) hT
      have h2_nn : 0 ≤ θ * u₂max * T := mul_nonneg (mul_nonneg hθ.le hu₂max.1) hT
      have hc0 : smoothLinearCutoff R (Sa s) = Sa s := smoothLinearCutoff_eq_self (by
        rw [abs_of_pos (hS_pos s hs)]; dsimp only [R, epidemicCutoffRadius]
        linarith [hS_le s hs, mul_nonneg hpθ hT])
      have hc1 : smoothLinearCutoff R (I₁a s) = I₁a s := smoothLinearCutoff_eq_self (by
        rw [abs_of_pos (hI₁_pos s hs)]; dsimp only [R, epidemicCutoffRadius]
        linarith [hI₁_le s hs, mul_nonneg hpθ hT])
      have hc2 : smoothLinearCutoff R (I₂a s) = I₂a s := smoothLinearCutoff_eq_self (by
        rw [abs_of_pos (hI₂_pos s hs)]; dsimp only [R, epidemicCutoffRadius]
        linarith [hI₂_le s hs])
      apply PiLp.ext; intro i
      fin_cases i <;> simp [localizedEpidemicField, y, hc0, hc1, hc2, hs1, hs2]
    have hRHS_eq : ∫ s in (0 : ℝ)..t, localizedEpidemicField β μ θ p γ R (y s, eu.rep s) =
        ∫ s in (0 : ℝ)..t, !₂[susceptibleRate β (Sa s) (I₁a s) (I₂a s),
          communityInfectedRate β μ (Sa s) (I₁a s) (I₂a s) (w₁ s),
          travellerInfectedRate θ p γ (I₂a s) (w₂ s),
          communityResourceRate (I₁a s) (w₁ s),
          travellerResourceRate θ (w₂ s)] :=
      intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp h_congr)
    obtain ⟨hi0, hi1, hi2, hi3, hi4⟩ := integrableOn_epidemicRates β μ θ p γ hw hcS hcI₁ hcI₂
    have hvec_int : IntervalIntegrable (fun s ↦
        (!₂[susceptibleRate β (Sa s) (I₁a s) (I₂a s),
          communityInfectedRate β μ (Sa s) (I₁a s) (I₂a s) (w₁ s),
          travellerInfectedRate θ p γ (I₂a s) (w₂ s),
          communityResourceRate (I₁a s) (w₁ s),
          travellerResourceRate θ (w₂ s)] : EuclideanSpace ℝ (Fin 5))) volume 0 t := by
      have hm : IntegrableOn (fun s ↦
          (!₂[susceptibleRate β (Sa s) (I₁a s) (I₂a s),
            communityInfectedRate β μ (Sa s) (I₁a s) (I₂a s) (w₁ s),
            travellerInfectedRate θ p γ (I₂a s) (w₂ s),
            communityResourceRate (I₁a s) (w₁ s),
            travellerResourceRate θ (w₂ s)] : EuclideanSpace ℝ (Fin 5))) (Icc 0 T) := by
        rw [show (fun s ↦ (!₂[susceptibleRate β (Sa s) (I₁a s) (I₂a s),
            communityInfectedRate β μ (Sa s) (I₁a s) (I₂a s) (w₁ s),
            travellerInfectedRate θ p γ (I₂a s) (w₂ s),
            communityResourceRate (I₁a s) (w₁ s),
            travellerResourceRate θ (w₂ s)] : EuclideanSpace ℝ (Fin 5))) =
            fun s ↦
              susceptibleRate β (Sa s) (I₁a s) (I₂a s) • EuclideanSpace.single 0 (1 : ℝ) +
              communityInfectedRate β μ (Sa s) (I₁a s) (I₂a s) (w₁ s) •
                EuclideanSpace.single 1 (1 : ℝ) +
              travellerInfectedRate θ p γ (I₂a s) (w₂ s) • EuclideanSpace.single 2 (1 : ℝ) +
              communityResourceRate (I₁a s) (w₁ s) • EuclideanSpace.single 3 (1 : ℝ) +
              travellerResourceRate θ (w₂ s) • EuclideanSpace.single 4 (1 : ℝ) from
          funext fun s ↦ toLp_fin5_eq_sum _ _ _ _ _]
        exact (((hi0.smul_const _).add (hi1.smul_const _)).add (hi2.smul_const _)).add
          (hi3.smul_const _) |>.add (hi4.smul_const _)
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hm.mono_set hsub)
    rw [hRHS_eq]
    apply PiLp.ext; intro i
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hvec_int
    change y t i = (!₂[S₀, I₁₀, I₂₀, 0, 0] : EuclideanSpace ℝ (Fin 5)) i +
      EuclideanSpace.proj (𝕜 := ℝ) i (∫ s in (0 : ℝ)..t, _)
    rw [← hproj]
    have hco := hint t ht
    fin_cases i
    · simpa [y] using hco.1
    · simpa [y] using hco.2.1
    · simpa [y] using hco.2.2.1
    · simpa [y] using hco.2.2.2.1
    · simpa [y] using hco.2.2.2.2
  have h1 := h_eq_traj hu heu_ae.1.symm heu_ae.2.symm htraj₁
  have h2 := h_eq_traj hv (hu_eq.symm.trans heu_ae.1.symm)
    (hv_eq.symm.trans heu_ae.2.symm) htraj₂
  have hall : ∀ t ∈ Icc 0 T, ∀ i : Fin 5,
      (!₂[S t, I₁ t, I₂ t, U₁ t, U₂ t] : EuclideanSpace ℝ (Fin 5)) i =
        (!₂[S' t, I₁' t, I₂' t, U₁' t, U₂' t] : EuclideanSpace ℝ (Fin 5)) i := fun t ht i ↦ by
    have ht1 := congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z i) (h1 ht)
    have ht2 := congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z i) (h2 ht)
    exact ht1.trans ht2.symm
  exact ⟨fun t ht ↦ hall t ht 0, fun t ht ↦ hall t ht 1, fun t ht ↦ hall t ht 2,
    fun t ht ↦ hall t ht 3, fun t ht ↦ hall t ht 4⟩

/-- Global existence of a Carathéodory epidemic trajectory on `[0, T]` (`0 ≤ T`) for every
measurable admissible control pair `(u₁, u₂)`. -/
theorem exists_isCaratheodoryEpidemicTrajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ)
    (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 ≤ u₁max) (hu₂max : u₂max ∈ Ico 0 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂) :
    ∃ S I₁ I₂ U₁ U₂ : ℝ → ℝ,
      IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ := by
  let R := epidemicCutoffRadius S₀ I₁₀ I₂₀ θ p u₁max u₂max T
  have hR_nn := epidemicCutoffRadius_nonneg hT hp.1.le hθ.le hu₁max hu₂max.1 hS₀.le hI₁₀.le hI₂₀.le
  obtain ⟨M, L, hf⟩ := exists_isRegularControlField_localizedEpidemicField
    (β := β) (μ := μ) (θ := θ) (p := p) (γ := γ) hR_nn hu₁max hu₂max.1
  obtain ⟨u, hu_m, hu_ae⟩ := controlBox_aestronglyMeasurable hu₁max hu₂max.1 hu
  let eu : EkelandControl 0 T (Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max) := EkelandControl.mk u hu_m
  let x := controlTraj hf hT !₂[S₀, I₁₀, I₂₀, 0, 0] eu
  have hx := controlTraj_localizedEpidemicField_isCaratheodoryEpidemicTrajectory
    hT hβ hμ hθ hp hγ hu₁max hu₂max hS₀ hI₁₀ hI₂₀ hf eu
  have hrep : eu.rep =ᵐ[volume.restrict (Icc 0 T)] u := EkelandControl.rep_mk_ae u hu_m
  have heu₁ : (fun t ↦ ((eu.rep t).1 : ℝ)) =ᵐ[volume.restrict (Icc 0 T)] u₁ :=
    (hrep.and hu_ae).mono fun _ ⟨h, ha⟩ ↦ by dsimp only; rw [h]; exact ha.1
  have heu₂ : (fun t ↦ ((eu.rep t).2 : ℝ)) =ᵐ[volume.restrict (Icc 0 T)] u₂ :=
    (hrep.and hu_ae).mono fun _ ⟨h, ha⟩ ↦ by dsimp only; rw [h]; exact ha.2
  refine ⟨fun t ↦ x t 0, fun t ↦ x t 1, fun t ↦ x t 2, fun t ↦ x t 3, fun t ↦ x t 4, ?_⟩
  rcases (isCaratheodoryEpidemicTrajectory_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hx.2 with
    ⟨h0, h1, h2, h3, h4, ha0, ha1, ha2, ha3, ha4, hderiv⟩
  refine (isCaratheodoryEpidemicTrajectory_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨h0, h1, h2, h3, h4, ha0, ha1, ha2, ha3, ha4, ?_⟩
  filter_upwards [hderiv, heu₁, heu₂] with t ht ht1 ht2
  exact ⟨ht.1, by simpa only [← ht1] using ht.2.1, by simpa only [← ht2] using ht.2.2.1,
    by simpa only [← ht1] using ht.2.2.2.1, by simpa only [← ht2] using ht.2.2.2.2⟩

/-- Global existence of a piecewise-differentiable epidemic trajectory `IsEpidemicTrajectory` on
`[0, T]` (`0 ≤ T`) for every piecewise-continuous admissible control pair `(u₁, u₂)`. -/
theorem exists_isEpidemicTrajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ)
    (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 ≤ u₁max) (hu₂max : u₂max ∈ Ico 0 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hu : IsAdmissibleControl u₁max u₂max T u₁ u₂) :
    ∃ S I₁ I₂ U₁ U₂ : ℝ → ℝ,
      IsEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ := by
  obtain ⟨S, I₁, I₂, U₁, U₂, htraj⟩ := exists_isCaratheodoryEpidemicTrajectory hT hβ hμ hθ hp hγ
    hu₁max hu₂max hS₀ hI₁₀ hI₂₀ (hu.isMeasurableAdmissibleControl hT)
  exact ⟨S, I₁, I₂, U₁, U₂,
    (isEpidemicTrajectory_iff_isCaratheodoryEpidemicTrajectory hT hu).mpr htraj⟩

/-- Uniqueness of piecewise-differentiable epidemic trajectories `IsEpidemicTrajectory` on `[0, T]`
(`0 ≤ T`) driven by almost-everywhere equal admissible controls. -/
theorem eqOn_of_isEpidemicTrajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ}
    {u₁ u₂ v₁ v₂ S I₁ I₂ U₁ U₂ S' I₁' I₂' U₁' U₂' : ℝ → ℝ}
    (hT : 0 ≤ T) (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ)
    (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 ≤ u₁max) (hu₂max : u₂max ∈ Ico 0 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hu : IsAdmissibleControl u₁max u₂max T u₁ u₂)
    (hv : IsAdmissibleControl u₁max u₂max T v₁ v₂)
    (hu_eq : u₁ =ᵐ[volume.restrict (Icc 0 T)] v₁)
    (hv_eq : u₂ =ᵐ[volume.restrict (Icc 0 T)] v₂)
    (htraj₁ : IsEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (htraj₂ : IsEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ v₁ v₂ S' I₁' I₂' U₁' U₂') :
    EqOn S S' (Icc 0 T) ∧ EqOn I₁ I₁' (Icc 0 T) ∧ EqOn I₂ I₂' (Icc 0 T) ∧
      EqOn U₁ U₁' (Icc 0 T) ∧ EqOn U₂ U₂' (Icc 0 T) :=
  eqOn_of_isCaratheodoryEpidemicTrajectory hT hβ hμ hθ hp hγ hu₁max hu₂max hS₀ hI₁₀ hI₂₀
    (hu.isMeasurableAdmissibleControl hT) (hv.isMeasurableAdmissibleControl hT) hu_eq hv_eq
    ((isEpidemicTrajectory_iff_isCaratheodoryEpidemicTrajectory hT hu).mp htraj₁)
    ((isEpidemicTrajectory_iff_isCaratheodoryEpidemicTrajectory hT hv).mp htraj₂)

/-- Explicit coordinate formula for the adjoint state Jacobian
`(fderiv ℝ (fun y ↦ localizedEpidemicField β μ θ p γ R (y, u)) x).adjoint q` inside the
untruncated box `|x 0| < R ∧ |x 1| < R ∧ |x 2| < R`. -/
theorem fderiv_localizedEpidemicField_adjoint_eq
    {β μ θ p γ u₁max u₂max R : ℝ}
    (x q : EuclideanSpace ℝ (Fin 5)) (u : Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max)
    (hx₀ : |x 0| < R) (hx₁ : |x 1| < R) (hx₂ : |x 2| < R) :
    (fderiv ℝ (fun y ↦ localizedEpidemicField (u₁max := u₁max) (u₂max := u₂max) β μ θ p γ R
        (y, u)) x).adjoint q =
      !₂[-β * (x 1 + x 2) * (q 0 - q 1),
        -β * x 0 * (q 0 - q 1) - (μ + u.1) * q 1 + u.1 * q 3,
        -β * x 0 * (q 0 - q 1) - γ * q 2,
        0,
        0] := by
  have hc0 : smoothLinearCutoff R (x 0) = x 0 := smoothLinearCutoff_eq_self hx₀.le
  have hc1 : smoothLinearCutoff R (x 1) = x 1 := smoothLinearCutoff_eq_self hx₁.le
  have hc2 : smoothLinearCutoff R (x 2) = x 2 := smoothLinearCutoff_eq_self hx₂.le
  have hd0 : deriv (smoothLinearCutoff R) (x 0) = 1 := by
    rw [(hasDerivAt_smoothLinearCutoff R (x 0)).deriv]
    simp [show (1 : ℝ) ≤ R + 1 - |x 0| by linarith]
  have hd1 : deriv (smoothLinearCutoff R) (x 1) = 1 := by
    rw [(hasDerivAt_smoothLinearCutoff R (x 1)).deriv]
    simp [show (1 : ℝ) ≤ R + 1 - |x 1| by linarith]
  have hd2 : deriv (smoothLinearCutoff R) (x 2) = 1 := by
    rw [(hasDerivAt_smoothLinearCutoff R (x 2)).deriv]
    simp [show (1 : ℝ) ≤ R + 1 - |x 2| by linarith]
  have hfd := (hasFDerivAt_localizedEpidemicField (u₁max := u₁max) (u₂max := u₂max)
    β μ θ p γ R x u).fderiv
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hfd]
  dsimp only [localizedEpidemicFieldFDeriv]
  simp only [hc0, hc1, hc2, hd0, hd1, hd2, mul_one, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right, RCLike.conj_to_real]
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial, Fin.sum_univ_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four]
  ring

end LocalizationAndWellPosedness

/-! ### 4. Existence of measurable optimal controls -/

section OptimalControlExistence

private lemma epidemic_trajectory_to_controlAffine
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ}
    {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (hT : 0 ≤ T)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂) :
    let F₀ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) := fun x ↦
      !₂[-β * x 0 * (x 1 + x 2), β * x 0 * (x 1 + x 2) - μ * x 1, p * θ - γ * x 2, 0, 0]
    let F₁ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) := fun x ↦ !₂[0, -x 1, 0, x 1, 0]
    let F₂ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) := fun _ ↦ !₂[0, 0, -p * θ, 0, θ]
    let y : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ !₂[S t, I₁ t, I₂ t, U₁ t, U₂ t]
    let w : ℝ → (Fin 2 → ℝ) := fun t ↦ ![u₁ t, u₂ t]
    ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t,
      (F₀ (y s) + ∑ k : Fin 2, w s k • (![F₁, F₂] k) (y s)) := by
  intro F₀ F₁ F₂ y w t ht
  obtain ⟨hcS, hcI₁, hcI₂, hcU₁, hcU₂, hint⟩ :=
    (isCaratheodoryEpidemicTrajectory_iff_integral hT hu).mp htraj
  obtain ⟨hi0, hi1, hi2, hi3, hi4⟩ := integrableOn_epidemicRates β μ θ p γ hu hcS hcI₁ hcI₂
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have h_eq_integrand : ∀ s,
      F₀ (y s) + ∑ k : Fin 2, w s k • (![F₁, F₂] k) (y s) =
        susceptibleRate β (S s) (I₁ s) (I₂ s) • EuclideanSpace.single 0 (1 : ℝ) +
        communityInfectedRate β μ (S s) (I₁ s) (I₂ s) (u₁ s) • EuclideanSpace.single 1 (1 : ℝ) +
        travellerInfectedRate θ p γ (I₂ s) (u₂ s) • EuclideanSpace.single 2 (1 : ℝ) +
        communityResourceRate (I₁ s) (u₁ s) • EuclideanSpace.single 3 (1 : ℝ) +
        travellerResourceRate θ (u₂ s) • EuclideanSpace.single 4 (1 : ℝ) := fun s ↦ by
    rw [← toLp_fin5_eq_sum]; apply PiLp.ext; intro i
    fin_cases i <;> simp [F₀, F₁, F₂, y, w, Fin.sum_univ_two] <;> ring
  have hii : IntervalIntegrable (fun s ↦ F₀ (y s) + ∑ k : Fin 2, w s k • (![F₁, F₂] k) (y s))
      volume 0 t := by
    have hm : IntegrableOn (fun s ↦ F₀ (y s) + ∑ k : Fin 2, w s k • (![F₁, F₂] k) (y s))
        (Icc 0 T) := by
      rw [show (fun s ↦ F₀ (y s) + ∑ k : Fin 2, w s k • (![F₁, F₂] k) (y s)) = _ from
        funext h_eq_integrand]
      exact (((hi0.smul_const _).add (hi1.smul_const _)).add (hi2.smul_const _)).add
        (hi3.smul_const _) |>.add (hi4.smul_const _)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hm.mono_set hsub)
  apply PiLp.ext; intro i
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hii
  change (y t) i = (y 0) i + (EuclideanSpace.proj (𝕜 := ℝ) i)
    (∫ s in (0 : ℝ)..t, (F₀ (y s) + ∑ k : Fin 2, w s k • (![F₁, F₂] k) (y s)))
  rw [← hproj]
  have hproj_eq : (fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) i)
      (F₀ (y s) + ∑ k : Fin 2, w s k • (![F₁, F₂] k) (y s))) =
      fun s ↦ (!₂[susceptibleRate β (S s) (I₁ s) (I₂ s),
        communityInfectedRate β μ (S s) (I₁ s) (I₂ s) (u₁ s),
        travellerInfectedRate θ p γ (I₂ s) (u₂ s),
        communityResourceRate (I₁ s) (u₁ s),
        travellerResourceRate θ (u₂ s)] : EuclideanSpace ℝ (Fin 5)) i := by
    ext s; rw [h_eq_integrand s, ← toLp_fin5_eq_sum]; rfl
  simp only [hproj_eq]
  have hco := hint t ht
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rcases htraj with ⟨hS0, hI₁0, hI₂0, hU₁0, hU₂0, _⟩
  fin_cases i <;> [simpa [y, hS0] using hco.1; simpa [y, hI₁0] using hco.2.1;
    simpa [y, hI₂0] using hco.2.2.1; simpa [y, hU₁0] using hco.2.2.2.1;
    simpa [y, hU₂0] using hco.2.2.2.2]

/-- **Existence of a measurable optimal control pair** `(u₁*, u₂*)` minimizing `outbreakCost`
among all measurable admissible, resource-feasible Carathéodory epidemic trajectories on `[0, T]`.
-/
theorem exists_measurable_optimal_control
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ)
    (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1)
    (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    ∃ u₁Star u₂Star SStar I₁Star I₂Star U₁Star U₂Star : ℝ → ℝ,
      IsMeasurableAdmissibleControl u₁max u₂max T u₁Star u₂Star ∧
      IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
        u₁Star u₂Star SStar I₁Star I₂Star U₁Star U₂Star ∧
      IsResourceFeasible U₁max U₂max T U₁Star U₂Star ∧
      ∀ u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ,
        IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂ →
        IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
          u₁ u₂ S I₁ I₂ U₁ U₂ →
        IsResourceFeasible U₁max U₂max T U₁ U₂ →
        outbreakCost β T SStar I₁Star I₂Star ≤ outbreakCost β T S I₁ I₂ := by
  let Admissible : Set ℝ := {c | ∃ u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ,
    IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂ ∧
    IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ ∧
    IsResourceFeasible U₁max U₂max T U₁ U₂ ∧
    c = outbreakCost β T S I₁ I₂}
  have hAd_ne : Admissible.Nonempty := by
    have hum0 :=
      (isAdmissibleControl_zero hu₁max.le hu₂max.1.le).isMeasurableAdmissibleControl hT.le
    obtain ⟨S0, I₁0, I₂0, U₁0, U₂0, htraj0⟩ := exists_isCaratheodoryEpidemicTrajectory
      hT.le hβ hμ hθ hp hγ hu₁max.le ⟨hu₂max.1.le, hu₂max.2⟩ hS₀ hI₁₀ hI₂₀ hum0
    have hint := ((isCaratheodoryEpidemicTrajectory_iff_integral hT.le hum0).mp htraj0).2.2.2.2.2
      T (right_mem_Icc.mpr hT.le)
    have hU₁0_eq : U₁0 T = 0 := by rw [hint.2.2.2.1]; simp [communityResourceRate_apply]
    have hU₂0_eq : U₂0 T = 0 := by rw [hint.2.2.2.2]; simp [travellerResourceRate_apply]
    exact ⟨outbreakCost β T S0 I₁0 I₂0, 0, 0, S0, I₁0, I₂0, U₁0, U₂0, hum0, htraj0,
      ⟨by linarith, by linarith⟩, rfl⟩
  have hAd_bdd : BddBelow Admissible := by
    refine ⟨0, ?_⟩
    rintro c ⟨u₁, u₂, S, I₁, I₂, U₁, U₂, hu, htraj, _, rfl⟩
    exact (outbreakCost_pos_of_isCaratheodoryEpidemicTrajectory htraj hu hT hβ hp.1.le hθ.le
      hu₂max.2.le hS₀ hI₁₀ hI₂₀).le
  set cStar : ℝ := sInf Admissible
  have hseq : ∀ j : ℕ, ∃ u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ,
      IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂ ∧
      IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ ∧
      IsResourceFeasible U₁max U₂max T U₁ U₂ ∧
      outbreakCost β T S I₁ I₂ < cStar + 1 / ((j : ℝ) + 1) := fun j ↦ by
    obtain ⟨c, hc_mem, hc_lt⟩ :=
      Real.lt_sInf_add_pos hAd_ne (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))
    rcases hc_mem with ⟨u₁, u₂, S, I₁, I₂, U₁, U₂, hu, htraj, hfeas, rfl⟩
    exact ⟨u₁, u₂, S, I₁, I₂, U₁, U₂, hu, htraj, hfeas, hc_lt⟩
  choose u₁s u₂s Ss I₁s I₂s U₁s U₂s hus htrajs hfeass hcosts using hseq
  let U_box : Set (Fin 2 → ℝ) := Set.pi Set.univ (![Icc 0 u₁max, Icc 0 u₂max])
  have hU_comp : IsCompact U_box :=
    isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc
  have hU_conv : Convex ℝ U_box := by
    intro a ha b hb x y hx hy hxy i _
    exact (by fin_cases i <;> exact convex_Icc _ _ : Convex ℝ (![Icc 0 u₁max, Icc 0 u₂max] i))
      (ha i (mem_univ i)) (hb i (mem_univ i)) hx hy hxy
  let F₀ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) := fun x ↦
    !₂[-β * x 0 * (x 1 + x 2), β * x 0 * (x 1 + x 2) - μ * x 1, p * θ - γ * x 2, 0, 0]
  let F₁ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) := fun x ↦ !₂[0, -x 1, 0, x 1, 0]
  let F₂ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) := fun _ ↦ !₂[0, 0, -p * θ, 0, θ]
  have hF₀_cont : Continuous F₀ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    have hp0 : Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).continuous
    have hp1 : Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).continuous
    have hp2 : Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ x 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).continuous
    fin_cases i
    · exact (continuous_const.mul hp0).mul (hp1.add hp2)
    · exact ((continuous_const.mul hp0).mul (hp1.add hp2)).sub (continuous_const.mul hp1)
    · exact continuous_const.sub (continuous_const.mul hp2)
    · exact continuous_const
    · exact continuous_const
  have hF_cont : ∀ k : Fin 2, Continuous (![F₁, F₂] k) := fun k ↦ by
    fin_cases k
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      have hp1 : Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ x 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).continuous
      fin_cases i <;> [exact continuous_const; exact hp1.neg; exact continuous_const;
        exact hp1; exact continuous_const]
    · exact continuous_const
  let w_seq : ℕ → ℝ → (Fin 2 → ℝ) := fun j t ↦ ![u₁s j t, u₂s j t]
  let y_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 5) :=
    fun j t ↦ !₂[Ss j t, I₁s j t, I₂s j t, U₁s j t, U₂s j t]
  have hw_meas : ∀ j, AEStronglyMeasurable (w_seq j) (volume.restrict (Icc 0 T)) := fun j ↦ by
    let e2 : ℝ × ℝ → (Fin 2 → ℝ) := fun p ↦ ![p.1, p.2]
    have he2 : Continuous e2 := continuous_pi fun i ↦ by
      fin_cases i <;> [exact continuous_fst; exact continuous_snd]
    exact he2.comp_aestronglyMeasurable ((hus j).1.prodMk (hus j).2.1)
  have hw_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Icc 0 T), w_seq j t ∈ U_box := fun j ↦ by
    filter_upwards [(hus j).2.2.1, (hus j).2.2.2] with t ht₁ ht₂ i _
    fin_cases i <;> [exact ht₁; exact ht₂]
  let R := epidemicCutoffRadius S₀ I₁₀ I₂₀ θ p u₁max u₂max T
  have hy_bdd : ∃ R_b : ℝ, ∀ j, ∀ t ∈ Icc 0 T, ‖y_seq j t‖ ≤ R_b := by
    refine ⟨√5 * R, fun j t ht ↦ ?_⟩
    have hS_pos := susceptible_pos_of_isCaratheodoryEpidemicTrajectory (htrajs j) hT.le hS₀ t ht
    have hS_le := susceptible_le_initial_of_isCaratheodoryEpidemicTrajectory (htrajs j) (hus j)
      hT.le hβ.le hp.1.le hθ.le hu₂max.2.le hS₀ hI₁₀ hI₂₀ t ht
    have hI₁_pos := communityInfected_pos_of_isCaratheodoryEpidemicTrajectory (htrajs j) (hus j)
      hT.le hβ.le hp.1.le hθ.le hu₂max.2.le hS₀ hI₁₀ hI₂₀ t ht
    have hI₁_le := communityInfected_le_of_isCaratheodoryEpidemicTrajectory (htrajs j) (hus j)
      hT.le hβ.le hμ.le hp.1.le hθ.le hu₂max.2.le hS₀ hI₁₀ hI₂₀ t ht
    have hI₂_pos := travellerInfected_pos_of_isCaratheodoryEpidemicTrajectory (htrajs j) (hus j)
      hT.le hp.1.le hθ.le hu₂max.2.le hI₂₀ t ht
    have hI₂_le := travellerInfected_le_of_isCaratheodoryEpidemicTrajectory (htrajs j) (hus j)
      hT.le hp.1.le hθ.le hγ.le hI₂₀.le t ht
    have hU₁_nn := communityResource_nonneg (htrajs j) (hus j)
      hT.le hβ.le hp.1.le hθ.le hu₂max.2.le hS₀ hI₁₀ hI₂₀ t ht
    have hU₁_le := communityResource_le_of_isCaratheodoryEpidemicTrajectory (htrajs j) (hus j)
      hT.le hβ.le hμ.le hp.1.le hθ.le hu₁max.le hu₂max.2.le hS₀ hI₁₀ hI₂₀ t ht
    have hU₂_nn := travellerResource_nonneg (htrajs j) (hus j) hT.le hθ.le t ht
    have hU₂_le := travellerResource_le_of_isCaratheodoryEpidemicTrajectory (htrajs j) (hus j)
      hT.le hθ.le hu₂max.1.le t ht
    have hpθ : 0 ≤ p * θ := mul_nonneg hp.1.le hθ.le
    have h1 : 0 ≤ u₁max * (S₀ + I₁₀) * T := mul_nonneg (mul_nonneg hu₁max.le (by linarith)) hT.le
    have h2 : 0 ≤ θ * u₂max * T := mul_nonneg (mul_nonneg hθ.le hu₂max.1.le) hT.le
    have hR_nn := epidemicCutoffRadius_nonneg hT.le hp.1.le hθ.le hu₁max.le hu₂max.1.le
      hS₀.le hI₁₀.le hI₂₀.le
    have hcoord : ∀ i : Fin 5, ‖y_seq j t i‖ ≤ R := fun i ↦ by
      rw [Real.norm_eq_abs]
      fin_cases i
      · change |Ss j t| ≤ R; rw [abs_of_pos hS_pos]
        dsimp only [R, epidemicCutoffRadius]; linarith [mul_nonneg hpθ hT.le]
      · change |I₁s j t| ≤ R; rw [abs_of_pos hI₁_pos]
        dsimp only [R, epidemicCutoffRadius]; linarith [mul_nonneg hpθ hT.le]
      · change |I₂s j t| ≤ R; rw [abs_of_pos hI₂_pos]
        dsimp only [R, epidemicCutoffRadius]; linarith
      · change |U₁s j t| ≤ R; rw [abs_of_nonneg hU₁_nn]
        dsimp only [R, epidemicCutoffRadius]; linarith [mul_nonneg hpθ hT.le]
      · change |U₂s j t| ≤ R; rw [abs_of_nonneg hU₂_nn]
        dsimp only [R, epidemicCutoffRadius]; linarith [mul_nonneg hpθ hT.le]
    rw [EuclideanSpace.norm_eq]
    have hsq_le : ∑ i : Fin 5, ‖y_seq j t i‖ ^ 2 ≤ 5 * R ^ 2 := by
      calc ∑ i : Fin 5, ‖y_seq j t i‖ ^ 2
        _ ≤ ∑ _i : Fin 5, R ^ 2 := Finset.sum_le_sum fun i _ ↦
            sq_le_sq' (by linarith [norm_nonneg (y_seq j t i), hcoord i]) (hcoord i)
        _ = 5 * R ^ 2 := by simp
    calc √(∑ i : Fin 5, ‖y_seq j t i‖ ^ 2)
      _ ≤ √(5 * R ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = √5 * R := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hR_nn]
  have hy_eq : ∀ j, ∀ t ∈ Icc 0 T, y_seq j t = y_seq j 0 +
      ∫ s in (0 : ℝ)..t, (F₀ (y_seq j s) + ∑ k : Fin 2, w_seq j s k • (![F₁, F₂] k) (y_seq j s)) :=
    fun j t ht ↦ epidemic_trajectory_to_controlAffine hT.le (hus j) (htrajs j) t ht
  obtain ⟨φ, y_lim, u_lim, hφ_mono, hu_lim_meas, hu_lim_mem, hy_lim_ac, hy_unif, hy_lim_eq⟩ :=
    exists_subseq_tendstoUniformlyOn_controlAffine hT hU_comp hU_conv hF₀_cont hF_cont
      hw_meas hw_mem hy_bdd hy_eq
  let u₁Star : ℝ → ℝ := fun t ↦ u_lim t 0
  let u₂Star : ℝ → ℝ := fun t ↦ u_lim t 1
  let SStar : ℝ → ℝ := fun t ↦ y_lim t 0
  let I₁Star : ℝ → ℝ := fun t ↦ y_lim t 1
  let I₂Star : ℝ → ℝ := fun t ↦ y_lim t 2
  let U₁Star : ℝ → ℝ := fun t ↦ y_lim t 3
  let U₂Star : ℝ → ℝ := fun t ↦ y_lim t 4
  have huStar_adm : IsMeasurableAdmissibleControl u₁max u₂max T u₁Star u₂Star :=
    ⟨(continuous_apply (0 : Fin 2)).comp_aestronglyMeasurable hu_lim_meas,
      (continuous_apply (1 : Fin 2)).comp_aestronglyMeasurable hu_lim_meas,
      hu_lim_mem.mono fun _ ht ↦ ht 0 (mem_univ 0),
      hu_lim_mem.mono fun _ ht ↦ ht 1 (mem_univ 1)⟩
  have hy0_tend : Tendsto (fun r ↦ y_seq (φ r) 0) atTop (𝓝 (y_lim 0)) :=
    hy_unif.tendsto_at (left_mem_Icc.mpr hT.le)
  have hy0_const : ∀ r, y_seq (φ r) 0 = !₂[S₀, I₁₀, I₂₀, 0, 0] := fun r ↦ by
    rcases (isCaratheodoryEpidemicTrajectory_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
      (htrajs (φ r)) with ⟨hS0, hI₁0, hI₂0, hU₁0, hU₂0, _⟩
    apply PiLp.ext; intro i; fin_cases i <;> simp [y_seq, hS0, hI₁0, hI₂0, hU₁0, hU₂0]
  have hy_lim_0 : y_lim 0 = !₂[S₀, I₁₀, I₂₀, 0, 0] :=
    tendsto_nhds_unique hy0_tend (tendsto_const_nhds.congr fun r ↦ (hy0_const r).symm)
  have hy_lim_cont : ContinuousOn y_lim (Icc 0 T) := uIcc_of_le hT.le ▸ hy_lim_ac.continuousOn
  have hcSStar : ContinuousOn SStar (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).continuous.comp_continuousOn hy_lim_cont
  have hcI₁Star : ContinuousOn I₁Star (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).continuous.comp_continuousOn hy_lim_cont
  have hcI₂Star : ContinuousOn I₂Star (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).continuous.comp_continuousOn hy_lim_cont
  have hcU₁Star : ContinuousOn U₁Star (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).continuous.comp_continuousOn hy_lim_cont
  have hcU₂Star : ContinuousOn U₂Star (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).continuous.comp_continuousOn hy_lim_cont
  have htrajStar : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      u₁Star u₂Star SStar I₁Star I₂Star U₁Star U₂Star := by
    rw [isCaratheodoryEpidemicTrajectory_iff_integral hT.le huStar_adm]
    refine ⟨hcSStar, hcI₁Star, hcI₂Star, hcU₁Star, hcU₂Star, fun t ht ↦ ?_⟩
    obtain ⟨hi0, hi1, hi2, hi3, hi4⟩ :=
      integrableOn_epidemicRates β μ θ p γ huStar_adm hcSStar hcI₁Star hcI₂Star
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have h_eq_integrand : ∀ s,
        F₀ (y_lim s) + ∑ k : Fin 2, u_lim s k • (![F₁, F₂] k) (y_lim s) =
          susceptibleRate β (SStar s) (I₁Star s) (I₂Star s) •
            EuclideanSpace.single 0 (1 : ℝ) +
          communityInfectedRate β μ (SStar s) (I₁Star s) (I₂Star s) (u₁Star s) •
            EuclideanSpace.single 1 (1 : ℝ) +
          travellerInfectedRate θ p γ (I₂Star s) (u₂Star s) •
            EuclideanSpace.single 2 (1 : ℝ) +
          communityResourceRate (I₁Star s) (u₁Star s) • EuclideanSpace.single 3 (1 : ℝ) +
          travellerResourceRate θ (u₂Star s) • EuclideanSpace.single 4 (1 : ℝ) := fun s ↦ by
      rw [← toLp_fin5_eq_sum]; apply PiLp.ext; intro i
      fin_cases i <;> simp [F₀, F₁, F₂, SStar, I₁Star, I₂Star, u₁Star, u₂Star, Fin.sum_univ_two] <;>
        ring
    have hii : IntervalIntegrable
        (fun s ↦ F₀ (y_lim s) + ∑ k : Fin 2, u_lim s k • (![F₁, F₂] k) (y_lim s)) volume 0 t := by
      have hm : IntegrableOn
          (fun s ↦ F₀ (y_lim s) + ∑ k : Fin 2, u_lim s k • (![F₁, F₂] k) (y_lim s))
          (Icc 0 T) := by
        rw [show (fun s ↦ F₀ (y_lim s) + ∑ k : Fin 2, u_lim s k • (![F₁, F₂] k) (y_lim s)) = _ from
          funext h_eq_integrand]
        exact (((hi0.smul_const _).add (hi1.smul_const _)).add (hi2.smul_const _)).add
          (hi3.smul_const _) |>.add (hi4.smul_const _)
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hm.mono_set hsub)
    have hco : ∀ i : Fin 5, y_lim t i = y_lim 0 i + ∫ s in (0 : ℝ)..t,
        (!₂[susceptibleRate β (SStar s) (I₁Star s) (I₂Star s),
          communityInfectedRate β μ (SStar s) (I₁Star s) (I₂Star s) (u₁Star s),
          travellerInfectedRate θ p γ (I₂Star s) (u₂Star s),
          communityResourceRate (I₁Star s) (u₁Star s),
          travellerResourceRate θ (u₂Star s)] : EuclideanSpace ℝ (Fin 5)) i := fun i ↦ by
      have hp := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) (hy_lim_eq t ht)
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hii
      change (y_lim t) i = (y_lim 0) i + (EuclideanSpace.proj (𝕜 := ℝ) i)
        (∫ s in (0 : ℝ)..t, (F₀ (y_lim s) + ∑ k : Fin 2, u_lim s k • (![F₁, F₂] k) (y_lim s)))
        at hp
      rw [← hproj] at hp
      have hproj_eq : (fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) i)
          (F₀ (y_lim s) + ∑ k : Fin 2, u_lim s k • (![F₁, F₂] k) (y_lim s))) =
          fun s ↦ (!₂[susceptibleRate β (SStar s) (I₁Star s) (I₂Star s),
            communityInfectedRate β μ (SStar s) (I₁Star s) (I₂Star s) (u₁Star s),
            travellerInfectedRate θ p γ (I₂Star s) (u₂Star s),
            communityResourceRate (I₁Star s) (u₁Star s),
            travellerResourceRate θ (u₂Star s)] : EuclideanSpace ℝ (Fin 5)) i := by
        ext s; rw [h_eq_integrand s, ← toLp_fin5_eq_sum]; rfl
      simpa only [hproj_eq] using hp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [SStar, hy_lim_0] using hco 0
    · simpa [I₁Star, hy_lim_0] using hco 1
    · simpa [I₂Star, hy_lim_0] using hco 2
    · simpa [U₁Star, hy_lim_0] using hco 3
    · simpa [U₂Star, hy_lim_0] using hco 4
  have hyT_tend : Tendsto (fun r ↦ y_seq (φ r) T) atTop (𝓝 (y_lim T)) :=
    hy_unif.tendsto_at (right_mem_Icc.mpr hT.le)
  have hU₁Star_le : U₁Star T ≤ U₁max := by
    have hlim : Tendsto (fun r ↦ U₁s (φ r) T) atTop (𝓝 (U₁Star T)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).continuous.tendsto (y_lim T)).comp hyT_tend
    exact le_of_tendsto hlim (Eventually.of_forall fun r ↦ (hfeass (φ r)).1)
  have hU₂Star_le : U₂Star T ≤ U₂max := by
    have hlim : Tendsto (fun r ↦ U₂s (φ r) T) atTop (𝓝 (U₂Star T)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).continuous.tendsto (y_lim T)).comp hyT_tend
    exact le_of_tendsto hlim (Eventually.of_forall fun r ↦ (hfeass (φ r)).2)
  have hcostStar_eq : outbreakCost β T SStar I₁Star I₂Star = cStar := by
    have hcost_r : ∀ r, outbreakCost β T (Ss (φ r)) (I₁s (φ r)) (I₂s (φ r)) =
        S₀ - Ss (φ r) T := fun r ↦ outbreakCost_eq_sub_susceptible (htrajs (φ r)) hT.le
    have hcost_star : outbreakCost β T SStar I₁Star I₂Star = S₀ - SStar T :=
      outbreakCost_eq_sub_susceptible htrajStar hT.le
    have hS_lim : Tendsto (fun r ↦ S₀ - Ss (φ r) T) atTop (𝓝 (S₀ - SStar T)) :=
      tendsto_const_nhds.sub
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).continuous.tendsto (y_lim T)).comp hyT_tend)
    have h_ge : ∀ r, cStar ≤ S₀ - Ss (φ r) T := fun r ↦ by
      rw [← hcost_r r]
      exact csInf_le hAd_bdd ⟨u₁s (φ r), u₂s (φ r), Ss (φ r), I₁s (φ r), I₂s (φ r),
        U₁s (φ r), U₂s (φ r), hus (φ r), htrajs (φ r), hfeass (φ r), rfl⟩
    have h_le_eps : ∀ r, S₀ - Ss (φ r) T ≤ cStar + 1 / ((φ r : ℝ) + 1) := fun r ↦ by
      rw [← hcost_r r]; exact (hcosts (φ r)).le
    have h1_tend : Tendsto (fun r : ℕ ↦ cStar + 1 / ((φ r : ℝ) + 1)) atTop (𝓝 cStar) := by
      have ht0 : Tendsto (fun r : ℕ ↦ (1 : ℝ) / ((φ r : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      simpa only [add_zero] using (tendsto_const_nhds (x := cStar)).add ht0
    have h_le : outbreakCost β T SStar I₁Star I₂Star ≤ cStar := by
      rw [hcost_star]
      exact le_of_tendsto_of_tendsto' hS_lim h1_tend h_le_eps
    have h_ge' : cStar ≤ outbreakCost β T SStar I₁Star I₂Star := by
      rw [hcost_star]
      exact ge_of_tendsto hS_lim (Eventually.of_forall h_ge)
    linarith
  refine ⟨u₁Star, u₂Star, SStar, I₁Star, I₂Star, U₁Star, U₂Star, huStar_adm, htrajStar,
    ⟨hU₁Star_le, hU₂Star_le⟩, fun u₁ u₂ S I₁ I₂ U₁ U₂ hu htraj hfeas ↦ ?_⟩
  rw [hcostStar_eq]
  exact csInf_le hAd_bdd ⟨u₁, u₂, S, I₁, I₂, U₁, U₂, hu, htraj, hfeas, rfl⟩

end OptimalControlExistence

end Papers.arxiv_2608_08956

end
