module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanpeng Liang and Luo Luo,
   "On the Complexity of Finding Stationary Points in Stochastic (L_0, L_1)-Smooth Nonconvex
   Optimization", arXiv:2610.21692 (v1), https://arxiv.org/abs/2610.21692.
   Original paper copyright (c) 2026 Yanpeng Liang, Luo Luo (retained under license), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode (Sec. 5 disclaimer of warranties;
   provided without warranties). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import PaperLib.Optimization.FirstOrder.RelaxedSmoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Scalar Gate Functions, Tail Masking Products, and Curvature Obstructions

Scalar and coordinatewise component functions for the $(L_0, L_1)$-smooth probabilistic zero-chain
construction of Yanpeng Liang and Luo Luo, *On the Complexity of Finding Stationary Points in
Stochastic $(L_0, L_1)$-Smooth Nonconvex Optimization* (`arXiv:2610.21692v1`):

1. **Quintic gate spline `gateSpline`, shifted gate `gatePsi`, and hyperbolic component `gatePhi`**:
   piecewise quintic transition $S(u)$, $C^2$ regularity and first and second derivatives on all of
   $\mathbb{R}$, shifted gate $\psi(t) = S(2t - 1)$, and hyperbolic potential $\phi(t) = 1 +
   \tanh t$.
2. **Component regularity, range, curvature, and paired-reflection bounds**: uniform bounds on
   $\psi, \psi', \psi''$, positivity, curvature, exponential-decay, and local-slope bounds on
   $\phi$, and paired inequalities for $\psi(t) + \psi(-t)$, $\psi'(t) + \psi'(-t)$, and
   $|\psi''(t)| + |\psi''(-t)|$.
3. **Tail-masking functions `maskChi` and `maskTheta`**: $C^2$ flat-top cutoff
   $\chi(t) = 1 - S(4|t| - 1)$ with $|\chi'(t)|^2 \le 14400(1 - \chi(t)^2)$, coordinate tail
   product $\Theta_i(y) = \prod_{k \ge i} \chi(y_k)$ on `EuclideanSpace ℝ (Fin T)`, explicit
   coordinate gradient, and uniform norm bound $\|\nabla \Theta_i(y)\| \le 120$.
4. **Gaussian cumulative component obstruction**: proof that the classical smooth-optimization
   one-dimensional component $f_1(t) = -\sqrt{e} \int_{-\infty}^t \exp(-\tau^2 / 2)\,d\tau$ has
   unbounded Hessian-to-gradient ratio $|f_1''(t)| / |f_1'(t)| = |t| \to +\infty$ and therefore
   fails $(0, L_1)$-smoothness for every $L_1 \in \mathbb{R}$.

## Main declarations

- **Spline & gate functions**: `gateSpline`, `contDiff_gateSpline`,
  `hasDerivAt_gateSpline`, `hasDerivAt_deriv_gateSpline`,
  `gatePsi`, `contDiff_gatePsi`, `gatePhi`, `contDiff_gatePhi`.
- **Gate & hyperbolic properties**: `gatePsi_eq_zero_of_le_half`,
  `gatePsi_eq_one_of_one_le`, `gatePsi_mem_Icc`,
  `deriv_gatePsi_mem_Icc`, `abs_deriv_deriv_gatePsi_le`,
  `gatePhi_mem_Ioo`, `deriv_gatePhi`,
  `abs_deriv_deriv_gatePhi_le`, `deriv_gatePhi_le_four_mul_exp`,
  `deriv_gatePhi_neg`, `two_fifths_lt_deriv_gatePhi`,
  `gatePsi_gatePhi_properties`.
- **Paired gate bounds**: `gatePsi_add_neg_le_one`,
  `gatePsi_add_neg_eq_one_of_one_le_abs`,
  `deriv_gatePsi_add_neg_le_four`, `abs_deriv_deriv_gatePsi_add_neg_le`,
  `gatePsi_paired_bounds`.
- **Tail-masking functions**: `maskChi`, `contDiff_one_maskChi`,
  `sq_deriv_maskChi_le`, `maskChi_mem_Icc_and_sq_deriv_le`,
  `maskTheta`, `contDiff_one_maskTheta`,
  `gradient_maskTheta_apply`, `norm_gradient_maskTheta_le`.
- **Gaussian cumulative obstruction**: `carmonPhiPrime`, `carmonF1`,
  `tendsto_abs_deriv_deriv_div_deriv_carmonF1_atTop`,
  `norm_fderiv_gradient_le_of_isLocalL0L1Smooth_zero`,
  `not_isLocalL0L1Smooth_zero_carmonF1`.

## Source correspondence

- `\eqref{eq:gate-S}`, `\eqref{eq:S-prime}`, `\eqref{eq:S-second}`: `gateSpline`,
  `hasDerivAt_gateSpline`, `deriv_gateSpline`, `hasDerivAt_deriv_gateSpline`,
  `deriv_deriv_gateSpline`, `contDiff_gateSpline`.
- `\eqref{eq:gate-functions}`: `gatePsi`, `gatePhi`, `contDiff_gatePsi`, `contDiff_gatePhi`.
- `\label{lem:gate-properties}`: `gatePsi_eq_zero_of_le_half`, `gatePsi_eq_one_of_one_le`,
  `gatePsi_mem_Icc`, `deriv_gatePsi_mem_Icc`, `abs_deriv_deriv_gatePsi_le`, `gatePhi_mem_Ioo`,
  `deriv_gatePhi`, `abs_deriv_deriv_gatePhi_le`, `deriv_gatePhi_neg`,
  `two_fifths_lt_deriv_gatePhi`, `gatePsi_gatePhi_properties`.
- `\label{lem:gate-paired-properties}`: `gatePsi_add_neg_le_one`,
  `deriv_gatePsi_add_neg_le_four`, `abs_deriv_deriv_gatePsi_add_neg_le`, `gatePsi_paired_bounds`.
- `\label{eq:chi-flat-derivative}`: `maskChi`, `maskChi_mem_Icc`, `sq_deriv_maskChi_le`,
  `maskChi_mem_Icc_and_sq_deriv_le`.
- `\label{lem:theta-gradient}`: `maskTheta`, `gradient_maskTheta_apply`,
  `norm_gradient_maskTheta_le`.
- `\label{appendix:disscusion}`, `\eqref{eq:f1}`, `\eqref{eq:diff-f-th}`: `carmonPhiPrime`,
  `carmonF1`, `tendsto_abs_deriv_deriv_div_deriv_carmonF1_atTop`,
  `norm_fderiv_gradient_le_of_isLocalL0L1Smooth_zero`,
  `not_isLocalL0L1Smooth_zero_carmonF1`.
-/

public section

open Filter Finset MeasureTheory Optimization Set
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2610_21692

/-! ### 1. Quintic gate spline `S`, shifted gate `ψ`, and hyperbolic potential `ϕ` -/

private lemma hasDerivAt_piecewise_unit {f P P' : ℝ → ℝ}
    (hP : ∀ u, HasDerivAt P (P' u) u) (hle0 : ∀ u ≤ 0, f u = f 0) (hge1 : ∀ u ≥ 1, f u = f 1)
    (hIcc : ∀ u ∈ Icc (0 : ℝ) 1, f u = P u) (hP'0 : P' 0 = 0) (hP'1 : P' 1 = 0) (u : ℝ) :
    HasDerivAt f (if 0 < u ∧ u < 1 then P' u else 0) u := by
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' ↦ hu0.not_gt h'.1)]
    exact (hasDerivAt_const u (f 0)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hu0) fun x hx ↦ hle0 x (le_of_lt hx))
  · simp only [lt_irrefl, false_and, ↓reduceIte]
    have hleft : HasDerivWithinAt f 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (f 0)).congr (fun x hx ↦ hle0 x hx) (hle0 0 le_rfl)
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[Ici 0] (0 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
    have hp0 : HasDerivAt P 0 0 := by simpa only [hP'0] using hP 0
    have hright : HasDerivWithinAt f 0 (Ici 0) 0 :=
      hp0.hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem fun x hx ↦ hIcc x hx) (hIcc 0 ⟨le_rfl, zero_le_one⟩)
    exact (hleft.union hright).hasDerivAt (by simp [Iic_union_Ici])
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hu0, hu1⟩ h]
      exact (hP u).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hu0, hu1⟩)
          fun x hx ↦ hIcc x ⟨hx.1.le, hx.2.le⟩)
    · simp only [lt_irrefl, and_false, ↓reduceIte]
      have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[Iic 1] (1 : ℝ) :=
        mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, zero_lt_one, fun x hx ↦ ⟨hx.1.le, hx.2⟩⟩
      have hp1 : HasDerivAt P 0 1 := by simpa only [hP'1] using hP 1
      have hleft : HasDerivWithinAt f 0 (Iic 1) 1 :=
        hp1.hasDerivWithinAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem hmem fun x hx ↦ hIcc x hx) (hIcc 1 ⟨zero_le_one, le_rfl⟩)
      have hright : HasDerivWithinAt f 0 (Ici 1) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (f 1)).congr (fun x hx ↦ hge1 x hx) (hge1 1 le_rfl)
      exact (hleft.union hright).hasDerivAt (by simp [Iic_union_Ici])
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' ↦ hu1.not_gt h'.2)]
      exact (hasDerivAt_const u (f 1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu1) fun x hx ↦ hge1 x (le_of_lt hx))

private lemma continuous_ite_Ioo_zero {P : ℝ → ℝ} (hP : Continuous P)
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    Continuous (fun u : ℝ ↦ if 0 < u ∧ u < 1 then P u else 0) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hu0) fun x hx ↦
        (ite_eq_right_iff.mpr fun h ↦ False.elim ((lt_irrefl (0 : ℝ)) (h.1.trans hx))).symm)
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδP⟩ := Metric.continuousAt_iff.mp hP.continuousAt ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    simp only [lt_irrefl, false_and, ↓reduceIte]
    split_ifs
    · simpa [hP0] using hδP hx
    · simpa using hε
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · exact hP.continuousAt.congr (Filter.eventually_of_mem
        (isOpen_Ioo.mem_nhds ⟨hu0, hu1⟩) fun x hx ↦
          (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2⟩ h).symm)
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδP⟩ := Metric.continuousAt_iff.mp hP.continuousAt ε hε
      refine ⟨δ, hδ, fun x hx ↦ ?_⟩
      simp only [lt_irrefl, and_false, ↓reduceIte]
      split_ifs
      · simpa [hP1] using hδP hx
      · simpa using hε
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu1) fun x hx ↦
          (ite_eq_right_iff.mpr fun h ↦ False.elim ((lt_irrefl (1 : ℝ)) (hx.trans h.2))).symm)

/-- **Quintic gate spline** $S : \mathbb{R} \to \mathbb{R}$: $S(u) = 0$ for $u \le 0$,
$S(u) = 10 u^3 - 15 u^4 + 6 u^5$ for $0 < u < 1$, and $S(u) = 1$ for $u \ge 1$. -/
noncomputable def gateSpline (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u < 1 then 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 else 1

/-- Definitional unfolding of `gateSpline`. -/
theorem gateSpline_def (u : ℝ) :
    gateSpline u =
      (if u ≤ 0 then 0 else if u < 1 then 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 else 1) := by rfl

/-- Evaluation of `gateSpline` on `(-∞, 0]`. -/
theorem gateSpline_of_nonpos {u : ℝ} (hu : u ≤ 0) : gateSpline u = 0 := by
  simp [gateSpline_def, hu]

/-- Evaluation of `gateSpline` on `(0, 1)`. -/
theorem gateSpline_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    gateSpline u = 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 := by
  simp [gateSpline_def, not_le.mpr hu.1, hu.2]

/-- Evaluation of `gateSpline` on `[0, 1]`, including both boundary points `0` and `1`. -/
theorem gateSpline_of_mem_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    gateSpline u = 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simp [gateSpline_def]
  · rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · norm_num [gateSpline_def]
    · exact gateSpline_of_mem_Ioo ⟨hu0, hu1⟩

/-- Evaluation of `gateSpline` on `[1, ∞)`. -/
theorem gateSpline_of_one_le {u : ℝ} (hu : 1 ≤ u) : gateSpline u = 1 := by
  have h0 : ¬ u ≤ 0 := by linarith
  simp [gateSpline_def, h0, not_lt.mpr hu]

@[simp, grind =]
theorem gateSpline_zero : gateSpline 0 = 0 := gateSpline_of_nonpos le_rfl

@[simp, grind =]
theorem gateSpline_one : gateSpline 1 = 1 := gateSpline_of_one_le le_rfl

/-- Range bound $0 \le S(u) \le 1$ for all $u \in \mathbb{R}$. -/
theorem gateSpline_mem_Icc (u : ℝ) : 0 ≤ gateSpline u ∧ gateSpline u ≤ 1 := by
  rcases le_or_gt u 0 with hu0 | hu0
  · simp [gateSpline_of_nonpos hu0]
  · rcases lt_or_ge u 1 with hu1 | hu1
    · rw [gateSpline_of_mem_Ioo ⟨hu0, hu1⟩]
      have h1 : 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 =
          u ^ 3 * (3 * (1 - u) * (3 - 2 * u) + 1) := by ring
      have h2 : 1 - (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5) =
          (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) := by ring
      have hsub1 : 0 ≤ 1 - u := by linarith
      have hsub2 : 0 ≤ 3 - 2 * u := by linarith
      exact ⟨by linarith [show 0 ≤ u ^ 3 * (3 * (1 - u) * (3 - 2 * u) + 1) by positivity],
        by linarith [show 0 ≤ (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) by positivity]⟩
    · simp [gateSpline_of_one_le hu1]

/-- First derivative of `gateSpline` on all of `ℝ`. -/
theorem hasDerivAt_gateSpline (u : ℝ) :
    HasDerivAt gateSpline (if 0 < u ∧ u < 1 then 30 * u ^ 2 * (u - 1) ^ 2 else 0) u := by
  refine hasDerivAt_piecewise_unit
    (P := fun x ↦ 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5)
    (P' := fun x ↦ 30 * x ^ 2 * (x - 1) ^ 2)
    (fun x ↦ ?_) (fun x hx ↦ by rw [gateSpline_of_nonpos hx, gateSpline_zero])
    (fun x hx ↦ by rw [gateSpline_of_one_le hx, gateSpline_one])
    (fun x hx ↦ gateSpline_of_mem_Icc hx) (by norm_num) (by norm_num) u
  exact ((((hasDerivAt_pow 3 x).const_mul 10).sub ((hasDerivAt_pow 4 x).const_mul 15)).add
    ((hasDerivAt_pow 5 x).const_mul 6)).congr_deriv (by ring)

/-- Explicit formula for `deriv gateSpline`. -/
theorem deriv_gateSpline (u : ℝ) :
    deriv gateSpline u = if 0 < u ∧ u < 1 then 30 * u ^ 2 * (u - 1) ^ 2 else 0 :=
  (hasDerivAt_gateSpline u).deriv

/-- Nonnegativity $0 \le S'(u)$ on all of `ℝ`. -/
theorem deriv_gateSpline_nonneg (u : ℝ) : 0 ≤ deriv gateSpline u := by
  rw [deriv_gateSpline]
  split_ifs
  · positivity
  · exact le_rfl

/-- Second derivative of `gateSpline` on all of `ℝ`. -/
theorem hasDerivAt_deriv_gateSpline (u : ℝ) :
    HasDerivAt (deriv gateSpline)
      (if 0 < u ∧ u < 1 then 60 * u * (u - 1) * (2 * u - 1) else 0) u := by
  refine hasDerivAt_piecewise_unit
    (P := fun x ↦ 30 * x ^ 2 * (x - 1) ^ 2)
    (P' := fun x ↦ 60 * x * (x - 1) * (2 * x - 1))
    (fun x ↦ ?_)
    (fun x hx ↦ by
      have h0 : deriv gateSpline 0 = 0 := by simp [deriv_gateSpline]
      rw [h0, deriv_gateSpline, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hx.not_gt])
    (fun x hx ↦ by
      have h1 : deriv gateSpline 1 = 0 := by simp [deriv_gateSpline]
      rw [h1, deriv_gateSpline, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hx.not_gt])
    (fun x hx ↦ by
      rw [deriv_gateSpline]
      rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · simp
      · rcases eq_or_lt_of_le hx.2 with rfl | hx1 <;> simp [*])
    (by norm_num) (by norm_num) u
  rw [show (fun x : ℝ ↦ 30 * x ^ 2 * (x - 1) ^ 2) =
      fun x ↦ 30 * x ^ 2 - 60 * x ^ 3 + 30 * x ^ 4 by ext x; ring]
  exact ((((hasDerivAt_pow 2 x).const_mul 30).sub ((hasDerivAt_pow 3 x).const_mul 60)).add
    ((hasDerivAt_pow 4 x).const_mul 30)).congr_deriv (by ring)

/-- Explicit formula for `deriv (deriv gateSpline)`. -/
theorem deriv_deriv_gateSpline (u : ℝ) :
    deriv (deriv gateSpline) u =
      if 0 < u ∧ u < 1 then 60 * u * (u - 1) * (2 * u - 1) else 0 :=
  (hasDerivAt_deriv_gateSpline u).deriv

/-- Twice continuous differentiability ($C^2$) of `gateSpline` on all of `ℝ`. -/
theorem contDiff_gateSpline : ContDiff ℝ 2 gateSpline := by
  have hcont2 : Continuous (deriv (deriv gateSpline)) := by
    rw [funext deriv_deriv_gateSpline]
    exact continuous_ite_Ioo_zero (by fun_prop) (by norm_num) (by norm_num)
  have hcd1 : ContDiff ℝ 1 (deriv gateSpline) :=
    contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hasDerivAt_deriv_gateSpline u).differentiableAt, hcont2⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun u ↦ (hasDerivAt_gateSpline u).differentiableAt, by simp, hcd1⟩

/-- **Shifted quintic gate function** $\psi(t) = S(2t - 1)$. -/
noncomputable def gatePsi (t : ℝ) : ℝ := gateSpline (2 * t - 1)

/-- Definitional unfolding of `gatePsi`. -/
theorem gatePsi_def (t : ℝ) : gatePsi t = gateSpline (2 * t - 1) := by rfl

@[simp, grind =]
theorem gatePsi_zero : gatePsi 0 = 0 := gateSpline_of_nonpos (by norm_num)

/-- Twice continuous differentiability ($C^2$) of `gatePsi` on `ℝ`. -/
theorem contDiff_gatePsi : ContDiff ℝ 2 gatePsi :=
  contDiff_gateSpline.comp ((contDiff_id.const_smul (2 : ℝ)).sub contDiff_const)

/-- First derivative of `gatePsi` via `gateSpline`. -/
theorem hasDerivAt_gatePsi (t : ℝ) :
    HasDerivAt gatePsi (2 * deriv gateSpline (2 * t - 1)) t := by
  have haff : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
  have h1 := ((hasDerivAt_gateSpline (2 * t - 1)).differentiableAt.hasDerivAt).comp t haff
  exact (show HasDerivAt gatePsi (deriv gateSpline (2 * t - 1) * 2) t from h1).congr_deriv
    (mul_comm _ _)

/-- Explicit formula for `deriv gatePsi`. -/
theorem deriv_gatePsi (t : ℝ) :
    deriv gatePsi t = if 1 / 2 < t ∧ t < 1 then 60 * (2 * t - 1) ^ 2 * (2 * t - 2) ^ 2 else 0 := by
  rw [(hasDerivAt_gatePsi t).deriv, deriv_gateSpline]
  by_cases h : 1 / 2 < t ∧ t < 1
  · have hu : 0 < 2 * t - 1 ∧ 2 * t - 1 < 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [ite_eq_left_iff.mpr fun nh ↦ absurd h nh, ite_eq_left_iff.mpr fun nhu ↦ absurd hu nhu]
    ring
  · have hu : ¬ (0 < 2 * t - 1 ∧ 2 * t - 1 < 1) := fun hu' ↦
      h ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
      ite_eq_right_iff.mpr fun hu' ↦ absurd hu' hu, mul_zero]

/-- Second derivative of `gatePsi` via `gateSpline`. -/
theorem hasDerivAt_deriv_gatePsi (t : ℝ) :
    HasDerivAt (deriv gatePsi) (4 * deriv (deriv gateSpline) (2 * t - 1)) t := by
  rw [show deriv gatePsi = fun s : ℝ ↦ 2 * deriv gateSpline (2 * s - 1) from
    funext fun s ↦ (hasDerivAt_gatePsi s).deriv]
  have haff : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
  have hcomp : HasDerivAt (deriv gateSpline ∘ fun s : ℝ ↦ 2 * s - 1)
      (deriv (deriv gateSpline) (2 * t - 1) * 2) t :=
    ((hasDerivAt_deriv_gateSpline (2 * t - 1)).differentiableAt.hasDerivAt).comp t haff
  exact ((show HasDerivAt (fun s : ℝ ↦ deriv gateSpline (2 * s - 1))
    (deriv (deriv gateSpline) (2 * t - 1) * 2) t from hcomp).const_mul 2).congr_deriv (by ring)

/-- Explicit formula for `deriv (deriv gatePsi)` in terms of `deriv (deriv gateSpline)`. -/
theorem deriv_deriv_gatePsi (t : ℝ) :
    deriv (deriv gatePsi) t = 4 * deriv (deriv gateSpline) (2 * t - 1) :=
  (hasDerivAt_deriv_gatePsi t).deriv

/-- **Hyperbolic component function** $\phi(t) = 1 + \tanh t$. -/
noncomputable def gatePhi (t : ℝ) : ℝ := 1 + Real.tanh t

/-- Definitional unfolding of `gatePhi`. -/
theorem gatePhi_def (t : ℝ) : gatePhi t = 1 + Real.tanh t := by rfl

@[simp, grind =]
theorem gatePhi_zero : gatePhi 0 = 1 := by simp [gatePhi_def]

/-- Smoothness ($C^n$ for every $n$, in particular $C^2$) of `gatePhi` on `ℝ`. -/
theorem contDiff_gatePhi {n : WithTop ℕ∞} : ContDiff ℝ n gatePhi :=
  contDiff_const.add Real.contDiff_tanh

/-- First derivative of `gatePhi`: $\phi'(t) = (\cosh t)^{-2}$. -/
theorem hasDerivAt_gatePhi (t : ℝ) : HasDerivAt gatePhi ((Real.cosh t)⁻¹ ^ 2) t :=
  ((Real.hasDerivAt_tanh t).const_add 1).congr_deriv (by rw [one_div, inv_pow])

/-- Explicit formula for `deriv gatePhi`: $\phi'(t) = (\cosh t)^{-2}$. -/
theorem deriv_gatePhi (t : ℝ) : deriv gatePhi t = (Real.cosh t)⁻¹ ^ 2 :=
  (hasDerivAt_gatePhi t).deriv

/-- Second derivative of `gatePhi`: $\phi''(t) = -2 (\cosh t)^{-2} \tanh t$. -/
theorem hasDerivAt_deriv_gatePhi (t : ℝ) :
    HasDerivAt (deriv gatePhi) (-2 * (Real.cosh t)⁻¹ ^ 2 * Real.tanh t) t := by
  rw [funext deriv_gatePhi]
  exact ((Real.hasDerivAt_inv_cosh t).pow 2).congr_deriv (by ring)

/-- Explicit formula for `deriv (deriv gatePhi)`. -/
theorem deriv_deriv_gatePhi (t : ℝ) :
    deriv (deriv gatePhi) t = -2 * (Real.cosh t)⁻¹ ^ 2 * Real.tanh t :=
  (hasDerivAt_deriv_gatePhi t).deriv

/-! ### 2. Component bounds and curvature estimates -/

/-- For $t \le 1 / 2$, $\psi(t) = 0$. -/
theorem gatePsi_eq_zero_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : gatePsi t = 0 :=
  gateSpline_of_nonpos (by linarith)

/-- For $1 \le t$, $\psi(t) = 1$. -/
theorem gatePsi_eq_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : gatePsi t = 1 :=
  gateSpline_of_one_le (by linarith)

/-- For $t \le 1 / 2$, $\psi'(t) = 0$. -/
theorem deriv_gatePsi_eq_zero_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : deriv gatePsi t = 0 := by
  rw [deriv_gatePsi, ite_eq_right_iff.mpr fun h ↦ absurd h.1 ht.not_gt]

/-- For $1 \le t$, $\psi'(t) = 0$. -/
theorem deriv_gatePsi_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : deriv gatePsi t = 0 := by
  rw [deriv_gatePsi, ite_eq_right_iff.mpr fun h ↦ absurd h.2 ht.not_gt]

/-- For $t \le 1 / 2$, $\psi''(t) = 0$. -/
theorem deriv_deriv_gatePsi_eq_zero_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) :
    deriv (deriv gatePsi) t = 0 := by
  have hneg : ¬ (0 < 2 * t - 1 ∧ 2 * t - 1 < 1) := fun h ↦ (by linarith : ¬ 0 < 2 * t - 1) h.1
  rw [deriv_deriv_gatePsi, deriv_deriv_gateSpline,
    ite_eq_right_iff.mpr fun h ↦ absurd h hneg, mul_zero]

/-- For $1 \le t$, $\psi''(t) = 0$. -/
theorem deriv_deriv_gatePsi_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv (deriv gatePsi) t = 0 := by
  have hneg : ¬ (0 < 2 * t - 1 ∧ 2 * t - 1 < 1) := fun h ↦ (by linarith : ¬ 2 * t - 1 < 1) h.2
  rw [deriv_deriv_gatePsi, deriv_deriv_gateSpline,
    ite_eq_right_iff.mpr fun h ↦ absurd h hneg, mul_zero]

/-- Range bound $0 \le \psi(t) \le 1$ for all $t \in \mathbb{R}$. -/
theorem gatePsi_mem_Icc (t : ℝ) : 0 ≤ gatePsi t ∧ gatePsi t ≤ 1 :=
  gateSpline_mem_Icc (2 * t - 1)

/-- First-derivative bound $0 \le \psi'(t) \le 4$ for all $t \in \mathbb{R}$. -/
theorem deriv_gatePsi_mem_Icc (t : ℝ) : 0 ≤ deriv gatePsi t ∧ deriv gatePsi t ≤ 4 := by
  rw [(hasDerivAt_gatePsi t).deriv, deriv_gateSpline]
  split_ifs with h
  · refine ⟨by positivity, ?_⟩
    set u : ℝ := 2 * t - 1
    rw [show 2 * (30 * u ^ 2 * (u - 1) ^ 2) = 60 * (u * (1 - u)) ^ 2 by ring]
    have hprod_nn : 0 ≤ u * (1 - u) := mul_nonneg h.1.le (by linarith [h.2])
    have hprod_le : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
    nlinarith
  · simp

/-- Second-derivative bound $|\psi''(t)| \le 24$ for all $t \in \mathbb{R}$. -/
theorem abs_deriv_deriv_gatePsi_le (t : ℝ) : |deriv (deriv gatePsi) t| ≤ 24 := by
  rw [deriv_deriv_gatePsi, deriv_deriv_gateSpline]
  split_ifs with h
  · set u : ℝ := 2 * t - 1
    have hu0 : 0 ≤ u := h.1.le
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr h.2.le
    have hpoly : 1 / 108 - (u * (1 - u) * (1 - 2 * u)) ^ 2 =
        (6 * u ^ 2 - 6 * u + 1) ^ 2 * (1 + 12 * u * (1 - u)) / 108 := by ring
    have hpos : 0 ≤ (6 * u ^ 2 - 6 * u + 1) ^ 2 * (1 + 12 * u * (1 - u)) / 108 := by positivity
    have hsq : (4 * (60 * u * (u - 1) * (2 * u - 1))) ^ 2 ≤ 24 ^ 2 := by
      have hid : (4 * (60 * u * (u - 1) * (2 * u - 1))) ^ 2 =
          57600 * (u * (1 - u) * (1 - 2 * u)) ^ 2 := by ring
      linarith
    exact abs_le_of_sq_le_sq hsq (by norm_num)
  · norm_num

/-- Strict range bound $0 < \phi(t) < 2$ for all $t \in \mathbb{R}$. -/
theorem gatePhi_mem_Ioo (t : ℝ) : 0 < gatePhi t ∧ gatePhi t < 2 :=
  ⟨by linarith [Real.neg_one_lt_tanh t, gatePhi_def t],
   by linarith [Real.tanh_lt_one t, gatePhi_def t]⟩

/-- Strict positivity and unit cap $0 < \phi'(t) \le 1$ for all $t \in \mathbb{R}$. -/
theorem deriv_gatePhi_pos_and_le_one (t : ℝ) : 0 < deriv gatePhi t ∧ deriv gatePhi t ≤ 1 := by
  rw [deriv_gatePhi]
  have hinv_pos : 0 < (Real.cosh t)⁻¹ := inv_pos.mpr (Real.cosh_pos t)
  have hinv_le : (Real.cosh t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh t)
  exact ⟨pow_pos hinv_pos 2, by nlinarith⟩

/-- Strict self-bounding curvature $|\phi''(t)| < 2 \phi'(t)$ for all $t \in \mathbb{R}$. -/
theorem abs_deriv_deriv_gatePhi_lt (t : ℝ) :
    |deriv (deriv gatePhi) t| < 2 * deriv gatePhi t := by
  rw [deriv_deriv_gatePhi, deriv_gatePhi]
  have hpos : 0 < (Real.cosh t)⁻¹ ^ 2 := pow_pos (inv_pos.mpr (Real.cosh_pos t)) 2
  have htanh : |Real.tanh t| < 1 := abs_lt.mpr ⟨Real.neg_one_lt_tanh t, Real.tanh_lt_one t⟩
  rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg, abs_of_pos hpos]
  nlinarith

/-- Self-bounding curvature $|\phi''(t)| \le 2 \phi'(t)$ for all $t \in \mathbb{R}$. -/
theorem abs_deriv_deriv_gatePhi_le (t : ℝ) :
    |deriv (deriv gatePhi) t| ≤ 2 * deriv gatePhi t :=
  (abs_deriv_deriv_gatePhi_lt t).le

/-- Exponential tail bound $\phi'(t) \le 4 \exp(-2|t|)$ for all $t \in \mathbb{R}$. -/
theorem deriv_gatePhi_le_four_mul_exp (t : ℝ) :
    deriv gatePhi t ≤ 4 * Real.exp (-2 * |t|) := by
  rw [deriv_gatePhi]
  have hcosh_ge : Real.exp |t| / 2 ≤ Real.cosh t := by
    rw [← Real.cosh_abs t, Real.cosh_eq]; linarith [Real.exp_pos (-|t|)]
  have hexp_pos : 0 < Real.exp |t| := Real.exp_pos |t|
  have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
  have hsq : Real.exp (2 * |t|) / 4 ≤ Real.cosh t ^ 2 := by
    have hmul : (Real.exp |t| / 2) ^ 2 ≤ Real.cosh t ^ 2 := by nlinarith
    have hid : (Real.exp |t| / 2) ^ 2 = Real.exp (2 * |t|) / 4 := by
      rw [div_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; norm_num
    linarith
  rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos hcosh_pos 2)]
  have hexp_cancel : Real.exp (-2 * |t|) * Real.exp (2 * |t|) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  nlinarith [Real.exp_pos (-2 * |t|)]

/-- Evenness of $\phi'$: $\phi'(-t) = \phi'(t)$ for all $t \in \mathbb{R}$. -/
theorem deriv_gatePhi_neg (t : ℝ) : deriv gatePhi (-t) = deriv gatePhi t := by
  rw [deriv_gatePhi, deriv_gatePhi, Real.cosh_neg]

/-- Uniform slope lower bound $\phi'(t) > 2 / 5$ for all $t \in [-1, 1]$. -/
theorem two_fifths_lt_deriv_gatePhi {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    2 / 5 < deriv gatePhi t := by
  rw [deriv_gatePhi, ← Real.cosh_abs t]
  have habs : |t| ≤ 1 := abs_le.mpr ht
  have habs_nn : 0 ≤ |t| := abs_nonneg t
  have hcosh_le : Real.cosh |t| ≤ Real.cosh 1 := by
    rw [Real.cosh_eq |t|, Real.cosh_eq 1]
    have h1 : Real.exp |t| * Real.exp (-(1 + |t|)) = Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp 1 * Real.exp (-(1 + |t|)) = Real.exp (-|t|) := by
      rw [← Real.exp_add]; ring_nf
    have hprod_nn : 0 ≤ (Real.exp 1 - Real.exp |t|) * (1 - Real.exp (-(1 + |t|))) :=
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr habs))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    linarith
  have hcosh1_lt : Real.cosh 1 < 11 / 7 := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hinv_lt : (Real.exp 1)⁻¹ < 2 / 5 :=
      (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_gt_d9])
    linarith [Real.exp_one_lt_d9]
  have hcosh_pos : 0 < Real.cosh |t| := Real.cosh_pos |t|
  have hsq_lt : Real.cosh |t| ^ 2 < 5 / 2 := by nlinarith
  rw [inv_pow, lt_inv_comm₀ (by norm_num) (pow_pos hcosh_pos 2)]
  linarith

/-- Combined statement of the four gate and hyperbolic component bounds for `gatePsi` and
`gatePhi`. -/
theorem gatePsi_gatePhi_properties :
    ((∀ t : ℝ, t ≤ 1 / 2 → gatePsi t = 0) ∧ (∀ t : ℝ, 1 ≤ t → gatePsi t = 1)) ∧
    (∀ t : ℝ, (0 ≤ gatePsi t ∧ gatePsi t ≤ 1) ∧
      (0 ≤ deriv gatePsi t ∧ deriv gatePsi t ≤ 4) ∧ |deriv (deriv gatePsi) t| ≤ 24) ∧
    (∀ t : ℝ, (0 < gatePhi t ∧ gatePhi t < 2) ∧
      deriv gatePhi t = (Real.cosh t)⁻¹ ^ 2 ∧
      |deriv (deriv gatePhi) t| ≤ 2 * deriv gatePhi t) ∧
    ((∀ t : ℝ, deriv gatePhi (-t) = deriv gatePhi t) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, 2 / 5 < deriv gatePhi t) :=
  ⟨⟨fun _ ↦ gatePsi_eq_zero_of_le_half, fun _ ↦ gatePsi_eq_one_of_one_le⟩,
   fun t ↦ ⟨gatePsi_mem_Icc t, deriv_gatePsi_mem_Icc t, abs_deriv_deriv_gatePsi_le t⟩,
   fun t ↦ ⟨gatePhi_mem_Ioo t, deriv_gatePhi t, abs_deriv_deriv_gatePhi_le t⟩,
   ⟨deriv_gatePhi_neg, fun _ ht ↦ two_fifths_lt_deriv_gatePhi ht⟩⟩

/-! ### 3. Paired reflection inequalities -/

/-- Paired value bound $\psi(t) + \psi(-t) \le 1$ for all $t \in \mathbb{R}$. -/
theorem gatePsi_add_neg_le_one (t : ℝ) : gatePsi t + gatePsi (-t) ≤ 1 := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · rw [gatePsi_eq_zero_of_le_half ht, zero_add]; exact (gatePsi_mem_Icc (-t)).2
  · rw [gatePsi_eq_zero_of_le_half (by linarith : -t ≤ 1 / 2), add_zero]
    exact (gatePsi_mem_Icc t).2

/-- Saturation $\psi(t) + \psi(-t) = 1$ whenever $|t| \ge 1$. -/
theorem gatePsi_add_neg_eq_one_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) :
    gatePsi t + gatePsi (-t) = 1 := by
  rcases le_abs.mp ht with ht1 | ht1
  · rw [gatePsi_eq_one_of_one_le ht1, gatePsi_eq_zero_of_le_half (by linarith), add_zero]
  · rw [gatePsi_eq_zero_of_le_half (by linarith), gatePsi_eq_one_of_one_le ht1, zero_add]

/-- Paired first-derivative bound $\psi'(t) + \psi'(-t) \le 4$ for all $t \in \mathbb{R}$. -/
theorem deriv_gatePsi_add_neg_le_four (t : ℝ) :
    deriv gatePsi t + deriv gatePsi (-t) ≤ 4 := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · rw [deriv_gatePsi_eq_zero_of_le_half ht, zero_add]
    exact (deriv_gatePsi_mem_Icc (-t)).2
  · rw [deriv_gatePsi_eq_zero_of_le_half (by linarith : -t ≤ 1 / 2), add_zero]
    exact (deriv_gatePsi_mem_Icc t).2

/-- Paired second-derivative bound $|\psi''(t)| + |\psi''(-t)| \le 24$. -/
theorem abs_deriv_deriv_gatePsi_add_neg_le (t : ℝ) :
    |deriv (deriv gatePsi) t| + |deriv (deriv gatePsi) (-t)| ≤ 24 := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · rw [deriv_deriv_gatePsi_eq_zero_of_le_half ht, abs_zero, zero_add]
    exact abs_deriv_deriv_gatePsi_le (-t)
  · rw [deriv_deriv_gatePsi_eq_zero_of_le_half (by linarith : -t ≤ 1 / 2), abs_zero, add_zero]
    exact abs_deriv_deriv_gatePsi_le t

/-- Combined paired bounds on $\psi(t) + \psi(-t)$ and its first two derivatives. -/
theorem gatePsi_paired_bounds (t : ℝ) :
    gatePsi t + gatePsi (-t) ≤ 1 ∧
      deriv gatePsi t + deriv gatePsi (-t) ≤ 4 ∧
      |deriv (deriv gatePsi) t| + |deriv (deriv gatePsi) (-t)| ≤ 24 :=
  ⟨gatePsi_add_neg_le_one t, deriv_gatePsi_add_neg_le_four t,
   abs_deriv_deriv_gatePsi_add_neg_le t⟩

/-! ### 4. Masking functions `χ` and `Θ_i` -/

/-- **Flat-top cutoff function** $\chi(t) = 1 - S(4|t| - 1)$. -/
noncomputable def maskChi (t : ℝ) : ℝ := 1 - gateSpline (4 * |t| - 1)

/-- Definitional unfolding of `maskChi`. -/
theorem maskChi_def (t : ℝ) : maskChi t = 1 - gateSpline (4 * |t| - 1) := by rfl

/-- Smooth decomposition $\chi(t) = 1 - S(4t - 1) - S(-4t - 1)$ valid for all $t \in \mathbb{R}$,
avoiding the non-differentiability of $|t|$ at $t = 0$. -/
theorem maskChi_eq_sub_sub (t : ℝ) :
    maskChi t = 1 - gateSpline (4 * t - 1) - gateSpline (-4 * t - 1) := by
  rw [maskChi_def]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, gateSpline_of_nonpos (by linarith : -4 * t - 1 ≤ 0), sub_zero]
  · rw [abs_of_neg ht, show 4 * -t - 1 = -4 * t - 1 by ring,
      gateSpline_of_nonpos (by linarith : 4 * t - 1 ≤ 0), sub_zero]

/-- Flat value $\chi(t) = 1$ for $|t| \le 1 / 4$. -/
theorem maskChi_eq_one_of_abs_le_quarter {t : ℝ} (ht : |t| ≤ 1 / 4) : maskChi t = 1 := by
  rw [maskChi_def, gateSpline_of_nonpos (by linarith), sub_zero]

/-- Vanishing $\chi(t) = 0$ for $|t| \ge 1 / 2$. -/
theorem maskChi_eq_zero_of_half_le_abs {t : ℝ} (ht : 1 / 2 ≤ |t|) : maskChi t = 0 := by
  rw [maskChi_def, gateSpline_of_one_le (by linarith), sub_self]

/-- Range bound $0 \le \chi(t) \le 1$ for all $t \in \mathbb{R}$. -/
theorem maskChi_mem_Icc (t : ℝ) : 0 ≤ maskChi t ∧ maskChi t ≤ 1 := by
  obtain ⟨h0, h1⟩ := gateSpline_mem_Icc (4 * |t| - 1)
  exact ⟨by linarith [maskChi_def t], by linarith [maskChi_def t]⟩

/-- Twice continuous differentiability ($C^2$) of `maskChi` on `ℝ`. -/
theorem contDiff_maskChi : ContDiff ℝ 2 maskChi := by
  rw [funext maskChi_eq_sub_sub]
  exact (contDiff_const.sub
    (contDiff_gateSpline.comp ((contDiff_id.const_smul (4 : ℝ)).sub contDiff_const))).sub
    (contDiff_gateSpline.comp ((contDiff_id.const_smul (-4 : ℝ)).sub contDiff_const))

/-- Continuous differentiability ($C^1$) of `maskChi` on `ℝ`. -/
theorem contDiff_one_maskChi : ContDiff ℝ 1 maskChi :=
  contDiff_maskChi.of_le (by norm_num)

/-- Everywhere differentiability of `maskChi`. -/
theorem differentiable_maskChi : Differentiable ℝ maskChi :=
  contDiff_one_maskChi.differentiable one_ne_zero

/-- Explicit derivative of `maskChi` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_maskChi (t : ℝ) :
    HasDerivAt maskChi
      (-4 * deriv gateSpline (4 * t - 1) + 4 * deriv gateSpline (-4 * t - 1)) t := by
  rw [funext maskChi_eq_sub_sub]
  have ha1 : HasDerivAt (fun s : ℝ ↦ 4 * s - 1) 4 t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (4 : ℝ)).sub_const 1
  have ha2 : HasDerivAt (fun s : ℝ ↦ -4 * s - 1) (-4) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-4 : ℝ)).sub_const 1
  have hd1 : HasDerivAt (gateSpline ∘ fun s : ℝ ↦ 4 * s - 1)
      (deriv gateSpline (4 * t - 1) * 4) t :=
    ((hasDerivAt_gateSpline (4 * t - 1)).differentiableAt.hasDerivAt).comp t ha1
  have hd2 : HasDerivAt (gateSpline ∘ fun s : ℝ ↦ -4 * s - 1)
      (deriv gateSpline (-4 * t - 1) * (-4)) t :=
    ((hasDerivAt_gateSpline (-4 * t - 1)).differentiableAt.hasDerivAt).comp t ha2
  exact (((hasDerivAt_const t (1 : ℝ)).sub
    (show HasDerivAt (fun s : ℝ ↦ gateSpline (4 * s - 1)) _ t from hd1)).sub
    (show HasDerivAt (fun s : ℝ ↦ gateSpline (-4 * s - 1)) _ t from hd2)).congr_deriv (by ring)

/-- Magnitude identity $|\chi'(t)| = 4 S'(4|t| - 1)$ for all $t \in \mathbb{R}$. -/
theorem abs_deriv_maskChi (t : ℝ) :
    |deriv maskChi t| = 4 * deriv gateSpline (4 * |t| - 1) := by
  rw [(hasDerivAt_maskChi t).deriv]
  rcases le_or_gt 0 t with ht | ht
  · have hzero : deriv gateSpline (-4 * t - 1) = 0 := by
      have hneg : ¬ (0 < -4 * t - 1 ∧ -4 * t - 1 < 1) :=
        fun h ↦ (by linarith : ¬ 0 < -4 * t - 1) h.1
      rw [deriv_gateSpline, ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
    rw [abs_of_nonneg ht, hzero, mul_zero, add_zero]
    have hnn := deriv_gateSpline_nonneg (4 * t - 1)
    rw [show -4 * deriv gateSpline (4 * t - 1) = -(4 * deriv gateSpline (4 * t - 1)) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
  · have hzero : deriv gateSpline (4 * t - 1) = 0 := by
      have hneg : ¬ (0 < 4 * t - 1 ∧ 4 * t - 1 < 1) := fun h ↦ (by linarith : ¬ 0 < 4 * t - 1) h.1
      rw [deriv_gateSpline, ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
    rw [abs_of_neg ht, show 4 * -t - 1 = -4 * t - 1 by ring, hzero, mul_zero, zero_add]
    have hnn := deriv_gateSpline_nonneg (-4 * t - 1)
    exact abs_of_nonneg (by positivity)

/-- Vanishing $\chi'(t) = 0$ for $|t| \le 1 / 4$. -/
theorem deriv_maskChi_eq_zero_of_abs_le_quarter {t : ℝ} (ht : |t| ≤ 1 / 4) :
    deriv maskChi t = 0 := by
  refine abs_eq_zero.mp ?_
  have hneg : ¬ (0 < 4 * |t| - 1 ∧ 4 * |t| - 1 < 1) := fun h ↦ (by linarith : ¬ 0 < 4 * |t| - 1) h.1
  rw [abs_deriv_maskChi, deriv_gateSpline, ite_eq_right_iff.mpr fun h ↦ absurd h hneg, mul_zero]

/-- Vanishing $\chi'(t) = 0$ for $|t| \ge 1 / 2$. -/
theorem deriv_maskChi_eq_zero_of_half_le_abs {t : ℝ} (ht : 1 / 2 ≤ |t|) :
    deriv maskChi t = 0 := by
  refine abs_eq_zero.mp ?_
  have hneg : ¬ (0 < 4 * |t| - 1 ∧ 4 * |t| - 1 < 1) := fun h ↦ (by linarith : ¬ 4 * |t| - 1 < 1) h.2
  rw [abs_deriv_maskChi, deriv_gateSpline, ite_eq_right_iff.mpr fun h ↦ absurd h hneg, mul_zero]

/-- Self-bounding gradient-square inequality $(\chi'(t))^2 \le 14400 (1 - \chi(t)^2)$ for all
$t \in \mathbb{R}$. -/
theorem sq_deriv_maskChi_le (t : ℝ) :
    deriv maskChi t ^ 2 ≤ 14400 * (1 - maskChi t ^ 2) := by
  rw [← sq_abs (deriv maskChi t), abs_deriv_maskChi, deriv_gateSpline]
  split_ifs with h
  · set u : ℝ := 4 * |t| - 1
    have hu0 : 0 < u := h.1
    have hu1 : u < 1 := h.2
    have hSu_le1 : gateSpline u ≤ 1 := (gateSpline_mem_Icc u).2
    have hSu_ge_cube : u ^ 3 ≤ gateSpline u := by
      rw [gateSpline_of_mem_Ioo h]
      have hid : (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5) - u ^ 3 =
          3 * u ^ 3 * (1 - u) * (3 - 2 * u) := by ring
      have hsub1 : 0 ≤ 1 - u := by linarith
      have hsub2 : 0 ≤ 3 - 2 * u := by linarith
      have hpos : 0 ≤ 3 * u ^ 3 * (1 - u) * (3 - 2 * u) := by positivity
      linarith
    have hu_factor : u * (1 - u) ^ 4 ≤ 1 := by
      have hpow : (1 - u) ^ 4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      nlinarith
    have h1 : (4 * (30 * u ^ 2 * (u - 1) ^ 2)) ^ 2 ≤ 14400 * u ^ 3 := by
      rw [show (4 * (30 * u ^ 2 * (u - 1) ^ 2)) ^ 2 = 14400 * u ^ 3 * (u * (1 - u) ^ 4) by ring]
      exact mul_le_of_le_one_right (by positivity) hu_factor
    have h2 : u ^ 3 ≤ 1 - maskChi t ^ 2 := by
      rw [show maskChi t = 1 - gateSpline u from rfl,
        show 1 - (1 - gateSpline u) ^ 2 = gateSpline u * (2 - gateSpline u) by ring]
      nlinarith [pow_pos hu0 3]
    linarith
  · obtain ⟨hc0, hc1⟩ := maskChi_mem_Icc t
    nlinarith

/-- Combined range and squared-derivative inequality for `maskChi`. -/
theorem maskChi_mem_Icc_and_sq_deriv_le (t : ℝ) :
    (0 ≤ maskChi t ∧ maskChi t ≤ 1) ∧ deriv maskChi t ^ 2 ≤ 14400 * (1 - maskChi t ^ 2) :=
  ⟨maskChi_mem_Icc t, sq_deriv_maskChi_le t⟩

/-- **Tail-product masking function** $\Theta_i(y) = \prod_{k \ge i} \chi(y_k)$ on
`EuclideanSpace ℝ (Fin T)`. -/
noncomputable def maskTheta {T : ℕ} (i : Fin T) (y : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin T ↦ i ≤ k), maskChi (y k)

/-- Definitional unfolding of `maskTheta`. -/
theorem maskTheta_def {T : ℕ} (i : Fin T) (y : EuclideanSpace ℝ (Fin T)) :
    maskTheta i y = ∏ k ∈ Finset.univ.filter (fun k : Fin T ↦ i ≤ k), maskChi (y k) := by rfl

/-- Range bound $0 \le \Theta_i(y) \le 1$ for all $i$ and $y$. -/
theorem maskTheta_mem_Icc {T : ℕ} (i : Fin T) (y : EuclideanSpace ℝ (Fin T)) :
    0 ≤ maskTheta i y ∧ maskTheta i y ≤ 1 := by
  rw [maskTheta_def]
  exact ⟨Finset.prod_nonneg fun k _ ↦ (maskChi_mem_Icc (y k)).1,
    Finset.prod_le_one₀ (fun k _ ↦ (maskChi_mem_Icc (y k)).1)
      fun k _ ↦ (maskChi_mem_Icc (y k)).2⟩

/-- Twice continuous differentiability ($C^2$) of `maskTheta i` on `EuclideanSpace ℝ (Fin T)`. -/
theorem contDiff_maskTheta {T : ℕ} (i : Fin T) : ContDiff ℝ 2 (maskTheta i) := by
  unfold maskTheta
  exact contDiff_prod fun k _ ↦
    contDiff_maskChi.comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff

/-- Continuous differentiability ($C^1$) of `maskTheta i` on `EuclideanSpace ℝ (Fin T)`. -/
theorem contDiff_one_maskTheta {T : ℕ} (i : Fin T) : ContDiff ℝ 1 (maskTheta i) :=
  (contDiff_maskTheta i).of_le (by norm_num)

/-- Everywhere differentiability of `maskTheta i`. -/
theorem differentiable_maskTheta {T : ℕ} (i : Fin T) : Differentiable ℝ (maskTheta i) :=
  (contDiff_one_maskTheta i).differentiable one_ne_zero

/-- Explicit Fréchet derivative of `maskTheta i` at $y$. -/
theorem hasFDerivAt_maskTheta {T : ℕ} (i : Fin T) (y : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (maskTheta i)
      (∑ j ∈ Finset.univ.filter (fun k : Fin T ↦ i ≤ k),
        (∏ k ∈ (Finset.univ.filter (fun k : Fin T ↦ i ≤ k)).erase j, maskChi (y k)) •
          (deriv maskChi (y j) • EuclideanSpace.proj (𝕜 := ℝ) j)) y := by
  unfold maskTheta
  refine HasFDerivAt.finsetProd fun j _ ↦ ?_
  have hcomp : HasFDerivAt (maskChi ∘ EuclideanSpace.proj (𝕜 := ℝ) j)
      (deriv maskChi (y j) • EuclideanSpace.proj (𝕜 := ℝ) j) y :=
    (differentiable_maskChi (y j)).hasDerivAt.comp_hasFDerivAt y
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  exact hcomp

/-- Coordinate formula for `gradient (maskTheta i) y` at index $j \in \mathrm{Fin}\,T$. -/
theorem gradient_maskTheta_apply {T : ℕ} (i : Fin T) (y : EuclideanSpace ℝ (Fin T)) (j : Fin T) :
    (gradient (maskTheta i) y) j =
      if i ≤ j then
        deriv maskChi (y j) *
          ∏ k ∈ (Finset.univ.filter (fun k : Fin T ↦ i ≤ k)).erase j, maskChi (y k)
      else 0 := by
  set s : Finset (Fin T) := Finset.univ.filter (fun k : Fin T ↦ i ≤ k)
  have hcoord : (gradient (maskTheta i) y) j =
      fderiv ℝ (maskTheta i) y (EuclideanSpace.single j (1 : ℝ)) := by
    have hinner : ⟪gradient (maskTheta i) y, EuclideanSpace.single j (1 : ℝ)⟫ =
        (gradient (maskTheta i) y) j := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [← hinner]
    simpa only [InnerProductSpace.toDual_apply_apply] using
      congrArg (fun L : EuclideanSpace ℝ (Fin T) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j (1 : ℝ)))
        ((differentiable_maskTheta i y).hasGradientAt.hasFDerivAt.fderiv.symm)
  rw [hcoord, (hasFDerivAt_maskTheta i y).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hij : i ≤ j
  · have hmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩
    rw [ite_eq_left_iff.mpr fun nh ↦ absurd hij nh, Finset.sum_eq_single j]
    · simp [s, mul_comm]
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd hmem hj
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := fun h ↦ hij (h ▸ (Finset.mem_filter.mp hk).2)
    simp [hkj]

private lemma sum_one_sub_mul_prod_erase_le {α : Type*} [DecidableEq α] (s : Finset α)
    (c : α → ℝ) (hc0 : ∀ k ∈ s, 0 ≤ c k) (hc1 : ∀ k ∈ s, c k ≤ 1) :
    ∑ j ∈ s, (1 - c j) * (∏ k ∈ s.erase j, c k) ≤ 1 - ∏ k ∈ s, c k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : 0 ≤ c a := hc0 a (Finset.mem_insert_self a s)
    have ha1 : c a ≤ 1 := hc1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ k ∈ s, 0 ≤ c k := fun k hk ↦ hc0 k (Finset.mem_insert_of_mem hk)
    have hs1 : ∀ k ∈ s, c k ≤ 1 := fun k hk ↦ hc1 k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.erase_insert ha]
    have hrest : ∑ j ∈ s, (1 - c j) * (∏ k ∈ (insert a s).erase j, c k) =
        c a * ∑ j ∈ s, (1 - c j) * (∏ k ∈ s.erase j, c k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have haj : a ≠ j := fun h ↦ ha (h ▸ hj)
      have ha_erase : a ∉ s.erase j := fun hm ↦ ha (Finset.mem_of_mem_erase hm)
      rw [Finset.erase_insert_of_ne haj, Finset.prod_insert ha_erase]
      ring
    rw [hrest]
    have hP1 : ∏ k ∈ s, c k ≤ 1 := Finset.prod_le_one₀ hs0 hs1
    have hmul := mul_le_mul_of_nonneg_left (ih hs0 hs1) ha0
    have hnonneg : 0 ≤ (1 - c a) * (1 - ∏ k ∈ s, c k) := mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- Uniform gradient norm bound $\|\nabla \Theta_i(y)\| \le 120$ for all $i \in \mathrm{Fin}\,T$ and
$y \in \mathbb{R}^T$. -/
theorem norm_gradient_maskTheta_le {T : ℕ} (i : Fin T) (y : EuclideanSpace ℝ (Fin T)) :
    ‖gradient (maskTheta i) y‖ ≤ 120 := by
  set s : Finset (Fin T) := Finset.univ.filter (fun k : Fin T ↦ i ≤ k)
  set c : Fin T → ℝ := fun k ↦ maskChi (y k) ^ 2
  have hc0 : ∀ k ∈ s, 0 ≤ c k := fun k _ ↦ sq_nonneg _
  have hc1 : ∀ k ∈ s, c k ≤ 1 := fun k _ ↦ by
    obtain ⟨h0, h1⟩ := maskChi_mem_Icc (y k)
    dsimp only [c]; nlinarith
  have hsq_norm : ‖gradient (maskTheta i) y‖ ^ 2 ≤ 14400 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, gradient_maskTheta_apply]
    have hsum_eq :
        (∑ j : Fin T,
          (if i ≤ j then deriv maskChi (y j) * ∏ k ∈ s.erase j, maskChi (y k) else 0) ^ 2) =
        ∑ j ∈ s, deriv maskChi (y j) ^ 2 * ∏ k ∈ s.erase j, c k := by
      have hite_sq : ∀ j : Fin T,
          (if i ≤ j then deriv maskChi (y j) * ∏ k ∈ s.erase j, maskChi (y k) else 0) ^ 2 =
          if i ≤ j then deriv maskChi (y j) ^ 2 * ∏ k ∈ s.erase j, c k else 0 := fun j ↦ by
        split_ifs
        · rw [mul_pow, Finset.prod_pow]
        · simp
      simp_rw [hite_sq]
      rw [← Finset.sum_filter]
    rw [hsum_eq]
    calc ∑ j ∈ s, deriv maskChi (y j) ^ 2 * ∏ k ∈ s.erase j, c k
        ≤ ∑ j ∈ s, (14400 * (1 - c j)) * ∏ k ∈ s.erase j, c k :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (sq_deriv_maskChi_le (y j))
            (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      _ = 14400 * ∑ j ∈ s, (1 - c j) * ∏ k ∈ s.erase j, c k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 14400 * (1 - ∏ k ∈ s, c k) :=
          mul_le_mul_of_nonneg_left (sum_one_sub_mul_prod_erase_le s c hc0 hc1) (by positivity)
      _ ≤ 14400 := by linarith [Finset.prod_nonneg hc0]
  exact abs_le_of_sq_le_sq' (by linarith : ‖gradient (maskTheta i) y‖ ^ 2 ≤ 120 ^ 2)
    (by norm_num) |>.2

/-! ### 5. Classical Gaussian cumulative component obstruction -/

/-- Derivative profile $\Phi'(t) = \sqrt{e}\,\exp(-t^2 / 2)$ of the classical smooth-optimization
component function. -/
noncomputable def carmonPhiPrime (t : ℝ) : ℝ :=
  Real.sqrt (Real.exp 1) * Real.exp (-t ^ 2 / 2)

/-- Definitional unfolding of `carmonPhiPrime`. -/
theorem carmonPhiPrime_def (t : ℝ) :
    carmonPhiPrime t = Real.sqrt (Real.exp 1) * Real.exp (-t ^ 2 / 2) := by rfl

/-- Strict positivity $\Phi'(t) > 0$ for all $t \in \mathbb{R}$. -/
theorem carmonPhiPrime_pos (t : ℝ) : 0 < carmonPhiPrime t :=
  mul_pos (Real.sqrt_pos.mpr (Real.exp_pos 1)) (Real.exp_pos _)

/-- Global Lebesgue integrability of $\Phi'$ on $\mathbb{R}$. -/
theorem integrable_carmonPhiPrime : Integrable carmonPhiPrime volume := by
  have heq : carmonPhiPrime = fun t : ℝ ↦ Real.sqrt (Real.exp 1) * Real.exp (-(1 / 2) * t ^ 2) := by
    ext t; dsimp only [carmonPhiPrime]; ring_nf
  rw [heq]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

/-- One-dimensional classical hard-instance component
$f_1(t) = -\sqrt{e} \int_{-\infty}^t \exp(-\tau^2 / 2)\,d\tau$. -/
noncomputable def carmonF1 (t : ℝ) : ℝ :=
  -∫ τ in Iic t, carmonPhiPrime τ

/-- Definitional unfolding of `carmonF1`. -/
theorem carmonF1_def (t : ℝ) : carmonF1 t = -∫ τ in Iic t, carmonPhiPrime τ := by rfl

/-- First derivative $f_1'(t) = -\Phi'(t)$ on all of $\mathbb{R}$. -/
theorem hasDerivAt_carmonF1 (t : ℝ) : HasDerivAt carmonF1 (-carmonPhiPrime t) t := by
  have hcont : Continuous carmonPhiPrime := by unfold carmonPhiPrime; fun_prop
  rw [show carmonF1 = fun u : ℝ ↦ -((∫ τ in Iic (0 : ℝ), carmonPhiPrime τ) +
      ∫ τ in (0 : ℝ)..u, carmonPhiPrime τ) by
    ext u
    rw [carmonF1_def, ← intervalIntegral.integral_Iic_sub_Iic
      integrable_carmonPhiPrime.integrableOn integrable_carmonPhiPrime.integrableOn]
    ring]
  exact ((intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_add _).neg

/-- Explicit formula $f_1'(t) = -\Phi'(t)$. -/
theorem deriv_carmonF1 (t : ℝ) : deriv carmonF1 t = -carmonPhiPrime t :=
  (hasDerivAt_carmonF1 t).deriv

/-- Second derivative $f_1''(t) = t \Phi'(t)$ on all of $\mathbb{R}$. -/
theorem hasDerivAt_deriv_carmonF1 (t : ℝ) :
    HasDerivAt (deriv carmonF1) (t * carmonPhiPrime t) t := by
  rw [funext deriv_carmonF1]
  have hquad : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t :=
    (((hasDerivAt_pow 2 t).neg).div_const 2).congr_deriv (by ring)
  have hexp :
      HasDerivAt carmonPhiPrime (Real.sqrt (Real.exp 1) * (Real.exp (-t ^ 2 / 2) * (-t))) t :=
    hquad.exp.const_mul (Real.sqrt (Real.exp 1))
  exact hexp.neg.congr_deriv (by rw [carmonPhiPrime_def]; ring)

/-- Explicit formula $f_1''(t) = t \Phi'(t)$. -/
theorem deriv_deriv_carmonF1 (t : ℝ) : deriv (deriv carmonF1) t = t * carmonPhiPrime t :=
  (hasDerivAt_deriv_carmonF1 t).deriv

/-- Pointwise curvature-to-gradient ratio $|f_1''(t)| / |f_1'(t)| = |t|$. -/
theorem abs_deriv_deriv_div_abs_deriv_carmonF1 (t : ℝ) :
    |deriv (deriv carmonF1) t| / |deriv carmonF1 t| = |t| := by
  have hp := carmonPhiPrime_pos t
  rw [deriv_deriv_carmonF1, deriv_carmonF1, abs_mul, abs_neg, abs_of_pos hp,
    mul_div_cancel_right₀ _ hp.ne']

/-- Unbounded curvature-to-gradient ratio
$\lim_{t \to +\infty} |f_1''(t)| / |f_1'(t)| = +\infty$. -/
theorem tendsto_abs_deriv_deriv_div_deriv_carmonF1_atTop :
    Tendsto (fun t : ℝ ↦ |deriv (deriv carmonF1) t| / |deriv carmonF1 t|) atTop atTop := by
  simp_rw [abs_deriv_deriv_div_abs_deriv_carmonF1]
  exact tendsto_abs_atTop_atTop

/-- Any locally $(0, L_1)$-smooth function on a real Hilbert space $H$ whose gradient is
differentiable at $x$ satisfies the Hessian bound $\|\nabla^2 f(x)\| \le L_1 \|\nabla f(x)\|$. -/
theorem norm_fderiv_gradient_le_of_isLocalL0L1Smooth_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {L₁ : ℝ} {f : H → ℝ} (hf : IsLocalL0L1Smooth 0 L₁ f) {x : H}
    (hgrad : DifferentiableAt ℝ (gradient f) x) :
    ‖fderiv ℝ (gradient f) x‖ ≤ L₁ * ‖gradient f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hf.nonneg_right (norm_nonneg (gradient f x))) fun v ↦ ?_
  have hray : HasDerivAt (fun t : ℝ ↦ gradient f (x + t • v))
      (fderiv ℝ (gradient f) x v) 0 := by
    have hγ : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hgx : DifferentiableAt ℝ (gradient f) (x + (0 : ℝ) • v) := by simpa using hgrad
    simpa [Function.comp_def] using hgx.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hlim : Tendsto (fun t : ℝ ↦ ‖slope (fun s ↦ gradient f (x + s • v)) 0 t‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖fderiv ℝ (gradient f) x v‖) :=
    ((hasDerivAt_iff_tendsto_slope.mp hray).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).norm
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ‖slope (fun s ↦ gradient f (x + s • v)) 0 t‖ ≤ (L₁ * ‖gradient f x‖) * ‖v‖ := by
    have hrad_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), L₁ * (t * ‖v‖) ≤ 1 := by
      have hc : Continuous (fun t : ℝ ↦ L₁ * (t * ‖v‖)) := by fun_prop
      have ht00 : Tendsto (fun t : ℝ ↦ L₁ * (t * ‖v‖)) (𝓝 (0 : ℝ)) (𝓝 (L₁ * (0 * ‖v‖))) :=
        hc.continuousAt.tendsto
      simp only [zero_mul, mul_zero] at ht00
      exact ((ht00.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds zero_lt_one)).mono fun _ ht ↦ le_of_lt ht
    filter_upwards [self_mem_nhdsWithin, hrad_ev] with t ht_pos hrad
    have ht0 : (0 : ℝ) < t := ht_pos
    rw [slope_def_module, sub_zero]
    have hnorm_v : ‖x - (x + t • v)‖ = t * ‖v‖ := by
      rw [show x - (x + t • v) = -(t • v) by abel, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht0]
    have hstep := hf.norm_gradient_sub_le (hnorm_v ▸ hrad)
    rw [hnorm_v, zero_add, norm_sub_rev (gradient f x)] at hstep
    simp only [zero_smul, add_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0), inv_mul_le_iff₀ ht0]
    linarith
  exact le_of_tendsto hlim hev

/-- The classical smooth-optimization component `carmonF1` is not locally $(0, L_1)$-smooth for any
$L_1 \in \mathbb{R}$. -/
theorem not_isLocalL0L1Smooth_zero_carmonF1 (L₁ : ℝ) :
    ¬ IsLocalL0L1Smooth 0 L₁ carmonF1 := by
  intro hf
  have hgrad_eq : gradient carmonF1 = deriv carmonF1 := funext fun _ ↦ gradient_eq_deriv'
  set t : ℝ := max (L₁ + 1) 1
  have ht_gt : L₁ < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdiff_grad : DifferentiableAt ℝ (gradient carmonF1) t := by
    rw [hgrad_eq]; exact (hasDerivAt_deriv_carmonF1 t).differentiableAt
  have hbound := norm_fderiv_gradient_le_of_isLocalL0L1Smooth_zero hf hdiff_grad
  rw [hgrad_eq, ← norm_deriv_eq_norm_fderiv, deriv_deriv_carmonF1, deriv_carmonF1,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ht_pos,
    abs_of_pos (carmonPhiPrime_pos t)] at hbound
  nlinarith [carmonPhiPrime_pos t]

end Papers.arxiv_2610_21692
