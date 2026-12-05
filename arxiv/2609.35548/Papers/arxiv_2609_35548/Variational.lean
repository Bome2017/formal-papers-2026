module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Genheng Zhao, "A note on large clusters of
   $E_2$-numbers", arXiv:2609.35548, https://arxiv.org/abs/2609.35548. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Sobolev.W1p.Interval.Density
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Optimization and the One-Dimensional Variational Problem

This module formalizes the scale optimization, the sharp one-dimensional variational inequality on
$H^1(0, 1)$ and $C^1[0, 1]$, and the smooth and $C^2[0, 1]$ boundary-layer recovery of the endpoint
slope from Section 5 of Genheng Zhao, *"A note on large clusters of $E_2$-numbers"*,
`arXiv:2609.35548`.

## Main declarations

* `Papers.arxiv_2609_35548.scaleOptValue`: the optimal value of $c(1 - c(1 - S))$ over
  $c \in (0, 1]$, equal to $\frac{1}{4(1 - S)}$ for $S \le \frac{1}{2}$ and to $S$ for
  $S \ge \frac{1}{2}$.
* `Papers.arxiv_2609_35548.isGreatest_scale_quad`: exact maximization of
  $c \mapsto c(1 - c(1 - S))$ on $(0, 1]$.
* `Papers.arxiv_2609_35548.huygens_sin_tan_gt` and
  `Papers.arxiv_2609_35548.two_mul_sq_lt_mul_tan_add_sin_sq`: Huygens' inequality
  $2\sin t + \tan t > 3t$ and its quadratic consequence $t\tan t + \sin^2 t > 2t^2$ on
  $(0, \pi/2)$.
* `Papers.arxiv_2609_35548.sturmMassS` and `Papers.arxiv_2609_35548.sturmEnergyE`: the $L^2$
  mass $S(t)$ and Dirichlet energy $E(t)$ along the first trigonometric Sturm branch
  $\phi_t(x) = \sin(tx)/\sin t$.
* `Papers.arxiv_2609_35548.picone_contDiffOn`: the one-dimensional Picone inequality on
  $C^1[0, 1]$.
* `Papers.arxiv_2609_35548.sharp_variational_w1p` and
  `Papers.arxiv_2609_35548.dirichlet_neumann_poincare_w1p`: the sharp variational inequality
  $\bigl(\int_0^1 u'(x)^2\,dx\bigr)(1 - S) \ge \pi^2/16$ for $S \le 1/2$ and the
  Dirichlet--Neumann Poincaré inequality $\int_0^1 u'(x)^2\,dx \ge (\pi^2/4)S$ on the Sobolev space
  $H^1(0, 1)$.
* `Papers.arxiv_2609_35548.sharp_variational_extremizer_w1p`: attainment of the constant
  $\pi^2/16$ by $\phi(x) = \sin(\pi x / 2)$ in $H^1(0, 1)$.
* `Papers.arxiv_2609_35548.scaleOptValue_div_sq_lt`: strict upper bound $4/\pi^2$ on the optimized
  scale ratio under the simplex concentration condition $E < f'(0)^2$.
* `Papers.arxiv_2609_35548.exists_smooth_boundary_layer` and
  `Papers.arxiv_2609_35548.exists_c2_boundary_layer`: boundary-layer approximation recovering the
  sharp constant $\pi^2/16$ while maintaining $E < f'(0)^2$ and $S < 1/2$.

## Source correspondence

* Section 5.1, `\eqref{eq:c-opt}`: `scaleOptValue`, `scale_quad_le_scaleOptValue`,
  `isGreatest_scale_quad`.
* Section 5.2, `\eqref{eq:sharp-var}`, `\eqref{eq:DN}`:
  `huygens_sin_tan_gt`, `two_mul_sq_lt_mul_tan_add_sin_sq`, `sturmMassS`, `sturmEnergyE`,
  `pi_sq_div_sixteen_le_sturmEnergyE_mul_one_sub`, `picone_contDiffOn`,
  `sharp_variational_contDiffOn`, `dirichlet_neumann_poincare_contDiffOn`,
  `dirichlet_neumann_poincare_of_half_le_contDiffOn`, `sharp_variational_w1p`,
  `dirichlet_neumann_poincare_w1p`, `dirichlet_neumann_poincare_of_half_le_w1p`,
  `sharp_variational_extremizer_contDiffOn`, `sharp_variational_extremizer_w1p`,
  `scaleOptValue_div_sq_lt`.
* Section 5.3, `\label{lem:boundary}`: `exists_smooth_boundary_layer`, `exists_c2_boundary_layer`,
  `exists_smooth_scaleOptValue_div_sq_gt`, `exists_c2_scaleOptValue_div_sq_gt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35548

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal ContDiff Gradient

/-! ### Section 5.1: Optimization in the scale parameter -/

/-- The maximum over $c \in (0, 1]$ of the quadratic scale factor $c(1 - c(1 - S))$, equal to
$\frac{1}{4(1 - S)}$ when $S \le \frac{1}{2}$ and to $S$ when $S \ge \frac{1}{2}$. -/
noncomputable def scaleOptValue (S : ℝ) : ℝ :=
  if S ≤ 1 / 2 then 1 / (4 * (1 - S)) else S

/-- Defining formula for `scaleOptValue`. -/
theorem scaleOptValue_def (S : ℝ) :
    scaleOptValue S = if S ≤ 1 / 2 then 1 / (4 * (1 - S)) else S := by
  rfl

/-- Evaluation of `scaleOptValue` on the lower branch $S \le \frac{1}{2}$. -/
@[grind =]
theorem scaleOptValue_of_le {S : ℝ} (hS : S ≤ 1 / 2) :
    scaleOptValue S = 1 / (4 * (1 - S)) := by
  rw [scaleOptValue_def]
  split_ifs
  rfl

/-- Evaluation of `scaleOptValue` on the upper branch $S \ge \frac{1}{2}$. -/
@[grind =]
theorem scaleOptValue_of_ge {S : ℝ} (hS : 1 / 2 ≤ S) :
    scaleOptValue S = S := by
  rw [scaleOptValue_def]
  split_ifs with hle
  · rw [le_antisymm hle hS]
    norm_num
  · rfl

/-- At the transition point $S = \frac{1}{2}$, both branches of `scaleOptValue` agree and equal
$\frac{1}{2}$. -/
theorem scaleOptValue_half : scaleOptValue (1 / 2) = 1 / 2 :=
  scaleOptValue_of_ge le_rfl

/-- The optimized scale value `scaleOptValue S` is strictly positive for every real $S$. -/
theorem scaleOptValue_pos (S : ℝ) : 0 < scaleOptValue S := by
  rcases le_or_gt S (1 / 2) with hS | hS
  · rw [scaleOptValue_of_le hS]
    exact div_pos one_pos (by linarith)
  · rw [scaleOptValue_of_ge hS.le]
    linarith

/-- For every $c \in (0, 1]$ and $S \in \mathbb{R}$, the quadratic expression $c(1 - c(1 - S))$ is
at most `scaleOptValue S`. -/
theorem scale_quad_le_scaleOptValue {S c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) :
    c * (1 - c * (1 - S)) ≤ scaleOptValue S := by
  rcases hc with ⟨hc0, hc1⟩
  rcases le_or_gt S (1 / 2) with hS | hS
  · rw [scaleOptValue_of_le hS]
    have hpos : 0 < 4 * (1 - S) := by linarith
    have hne : 1 - S ≠ 0 := by linarith
    have hdiff :
        1 / (4 * (1 - S)) - c * (1 - c * (1 - S)) =
          (1 - 2 * c * (1 - S)) ^ 2 / (4 * (1 - S)) := by
      field_simp [hne]; ring
    linarith [hdiff ▸ div_nonneg (sq_nonneg (1 - 2 * c * (1 - S))) hpos.le]
  · rw [scaleOptValue_of_ge hS.le]
    have hdiff :
        S - c * (1 - c * (1 - S)) = (1 - c) * ((1 - c) * S + c * (2 * S - 1)) := by ring
    have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1
    have hinner : 0 ≤ (1 - c) * S + c * (2 * S - 1) := by
      have hS0 : 0 ≤ S := by linarith
      have h2S : 0 ≤ 2 * S - 1 := by linarith
      positivity
    nlinarith

/-- For every $S \in \mathbb{R}$, `scaleOptValue S` is the greatest value of
$c \mapsto c(1 - c(1 - S))$ on $(0, 1]$. -/
theorem isGreatest_scale_quad (S : ℝ) :
    IsGreatest ((fun c : ℝ ↦ c * (1 - c * (1 - S))) '' Ioc 0 1) (scaleOptValue S) := by
  refine ⟨?_, fun _ ⟨c, hc, hEq⟩ ↦ hEq ▸ scale_quad_le_scaleOptValue hc⟩
  rcases le_or_gt S (1 / 2) with hS | hS
  · refine ⟨1 / (2 * (1 - S)), ⟨div_pos one_pos (by linarith), ?_⟩, ?_⟩
    · rw [div_le_one (by linarith)]; linarith
    · rw [scaleOptValue_of_le hS]
      have hne : 1 - S ≠ 0 := by linarith
      field_simp [hne]; ring
  · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
    rw [scaleOptValue_of_ge hS.le]; ring

/-! ### Section 5.2: Huygens' inequality and the trigonometric Sturm branch -/

/-- **Huygens' inequality**: for $0 < t < \frac{\pi}{2}$, one has $3t < 2\sin t + \tan t$. -/
theorem huygens_sin_tan_gt {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi / 2) :
    3 * t < 2 * Real.sin t + Real.tan t := by
  let φ : ℝ → ℝ := fun x ↦ 2 * Real.sin x + Real.tan x - 3 * x
  have hcos_pos : ∀ x ∈ Icc 0 t, 0 < Real.cos x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
  have hderiv : ∀ x ∈ Icc 0 t,
      HasDerivAt φ ((Real.cos x - 1) ^ 2 * (2 * Real.cos x + 1) / (Real.cos x) ^ 2) x := by
    intro x hx
    have hc0 : Real.cos x ≠ 0 := (hcos_pos x hx).ne'
    have hd1 : HasDerivAt (fun y ↦ 2 * Real.sin y) (2 * Real.cos x) x := by
      simpa using (Real.hasDerivAt_sin x).const_mul 2
    have hd3 : HasDerivAt (fun y : ℝ ↦ 3 * y) 3 x := by
      simpa using (hasDerivAt_id' x).const_mul 3
    convert (hd1.add (Real.hasDerivAt_tan hc0)).sub hd3 using 1
    field_simp [hc0]; ring
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ _ ht0
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x (Ioo_subset_Icc_self hx))
  have hcpos : 0 < Real.cos ξ := hcos_pos ξ (Ioo_subset_Icc_self hξ)
  have hspos : 0 < Real.sin ξ :=
    Real.sin_pos_of_pos_of_lt_pi hξ.1 (by linarith [hξ.2, htpi])
  have hcne1 : Real.cos ξ - 1 ≠ 0 := fun hEq ↦ by
    have hsq := Real.sin_sq_add_cos_sq ξ
    rw [sub_eq_zero.mp hEq] at hsq
    exact hspos.ne' (sq_eq_zero_iff.mp (by linarith))
  have hpos_deriv : 0 < (Real.cos ξ - 1) ^ 2 * (2 * Real.cos ξ + 1) / (Real.cos ξ) ^ 2 :=
    div_pos (mul_pos (sq_pos_of_ne_zero hcne1) (by linarith)) (sq_pos_of_pos hcpos)
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0, sub_zero, sub_zero, eq_div_iff ht0.ne'] at hslope
  have hφt : 0 < φ t := hslope ▸ mul_pos hpos_deriv ht0
  dsimp [φ] at hφt
  linarith

/-- Quadratic consequence of Huygens' inequality: for $0 < t < \frac{\pi}{2}$, one has
$2t^2 < t\tan t + \sin^2 t$. -/
theorem two_mul_sq_lt_mul_tan_add_sin_sq {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi / 2) :
    2 * t ^ 2 < t * Real.tan t + (Real.sin t) ^ 2 := by
  have hid :
      t * Real.tan t + (Real.sin t) ^ 2 - 2 * t ^ 2 =
        t * (2 * Real.sin t + Real.tan t - 3 * t) + (Real.sin t - t) ^ 2 := by ring
  linarith [mul_pos ht0 (sub_pos.mpr (huygens_sin_tan_gt ht0 htpi)), sq_nonneg (Real.sin t - t)]

/-- The $L^2$ mass $S(t) = \int_0^1 \bigl(\frac{\sin(tx)}{\sin t}\bigr)^2\,dx$ along the first
trigonometric Sturm branch. -/
noncomputable def sturmMassS (t : ℝ) : ℝ :=
  (1 / 2 - Real.sin (2 * t) / (4 * t)) / (Real.sin t) ^ 2

/-- Defining formula for `sturmMassS`. -/
theorem sturmMassS_def (t : ℝ) :
    sturmMassS t = (1 / 2 - Real.sin (2 * t) / (4 * t)) / (Real.sin t) ^ 2 := by
  rfl

/-- The Dirichlet energy $E(t) = \int_0^1 \bigl(\frac{t\cos(tx)}{\sin t}\bigr)^2\,dx$ along the
first trigonometric Sturm branch. -/
noncomputable def sturmEnergyE (t : ℝ) : ℝ :=
  t ^ 2 * (1 / 2 + Real.sin (2 * t) / (4 * t)) / (Real.sin t) ^ 2

/-- Defining formula for `sturmEnergyE`. -/
theorem sturmEnergyE_def (t : ℝ) :
    sturmEnergyE t = t ^ 2 * (1 / 2 + Real.sin (2 * t) / (4 * t)) / (Real.sin t) ^ 2 := by
  rfl

/-- Algebraic relation $E(t) = t^2 S(t) + t\cot t$ along the trigonometric Sturm branch on
$(0, \frac{\pi}{2}]$. -/
theorem sturmEnergyE_eq {t : ℝ} (ht : t ∈ Ioc 0 (Real.pi / 2)) :
    sturmEnergyE t = t ^ 2 * sturmMassS t + t * (Real.cos t / Real.sin t) := by
  have ht0 : t ≠ 0 := ht.1.ne'
  have hsin : Real.sin t ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])).ne'
  rw [sturmEnergyE_def, sturmMassS_def, Real.sin_two_mul]
  field_simp [ht0, hsin]; ring

/-- At $t = \frac{\pi}{2}$, the Sturm mass equals $\frac{1}{2}$. -/
theorem sturmMassS_pi_div_two : sturmMassS (Real.pi / 2) = 1 / 2 := by
  rw [sturmMassS_def, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, Real.sin_pi_div_two]
  norm_num

/-- At $t = \frac{\pi}{2}$, the Sturm Dirichlet energy equals $\frac{\pi^2}{8}$. -/
theorem sturmEnergyE_pi_div_two : sturmEnergyE (Real.pi / 2) = Real.pi ^ 2 / 8 := by
  rw [sturmEnergyE_def, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, Real.sin_pi_div_two]
  ring

/-- `sturmMassS` is continuous on $(0, \frac{\pi}{2}]$. -/
theorem continuousOn_sturmMassS : ContinuousOn sturmMassS (Ioc 0 (Real.pi / 2)) := by
  rw [show sturmMassS = fun t ↦ (1 / 2 - Real.sin (2 * t) / (4 * t)) / (Real.sin t) ^ 2 from
    funext sturmMassS_def]
  refine ContinuousOn.div (continuousOn_const.sub (ContinuousOn.div ?_ ?_ fun t ht ↦ by
      linarith [ht.1])) ((Real.continuous_sin.pow 2).continuousOn) fun t ht ↦
    pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])).ne'
  · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  · exact (continuous_const.mul continuous_id).continuousOn

/-- `sturmEnergyE` is continuous on $(0, \frac{\pi}{2}]$. -/
theorem continuousOn_sturmEnergyE : ContinuousOn sturmEnergyE (Ioc 0 (Real.pi / 2)) := by
  rw [show sturmEnergyE =
      fun t ↦ t ^ 2 * (1 / 2 + Real.sin (2 * t) / (4 * t)) / (Real.sin t) ^ 2 from
    funext sturmEnergyE_def]
  refine ContinuousOn.div
    ((continuousOn_id.pow 2).mul (continuousOn_const.add (ContinuousOn.div ?_ ?_ fun t ht ↦ by
      linarith [ht.1]))) ((Real.continuous_sin.pow 2).continuousOn) fun t ht ↦
    pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])).ne'
  · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  · exact (continuous_const.mul continuous_id).continuousOn

private lemma sin_lt_add_fifth {x : ℝ} (hx : 0 < x) :
    Real.sin x < x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let g : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hdg : ∀ t, HasDerivAt g (-t + t ^ 3 / 6 + Real.sin t) t := fun t ↦ by
    have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1; ring
    have hp4 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (t ^ 3 / 6) t := by
      convert ((hasDerivAt_id' t).pow 4).div_const 24 using 1; ring
    convert (((hasDerivAt_const t (1 : ℝ)).sub hp2).add hp4).sub (Real.hasDerivAt_cos t) using 1
    ring
  have hg_mono : StrictMonoOn g (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t _ ↦ (hdg t).continuousAt.continuousWithinAt)
      fun t ht ↦ by rw [interior_Ici] at ht; rw [(hdg t).deriv]; linarith [Real.sin_gt_sub_cube ht]
  let h : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hdh : ∀ t, HasDerivAt h (g t) t := fun t ↦ by
    have hp3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
      convert ((hasDerivAt_id' t).pow 3).div_const 6 using 1; ring
    have hp5 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 120) (t ^ 4 / 24) t := by
      convert ((hasDerivAt_id' t).pow 5).div_const 120 using 1; ring
    exact (((hasDerivAt_id' t).sub hp3).add hp5).sub (Real.hasDerivAt_sin t)
  have hh_mono : StrictMonoOn h (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t _ ↦ (hdh t).continuousAt.continuousWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hdh t).deriv]
        have hg0 : g 0 = 0 := by simp [g]
        linarith [hg_mono self_mem_Ici ht.le ht]
  have hh0 : h 0 = 0 := by simp [h]
  have hhx : 0 < h x := by linarith [hh_mono self_mem_Ici hx.le hx]
  dsimp [h] at hhx; linarith

private lemma tendsto_sin_div_self_zero_right :
    Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  simpa [div_eq_inv_mul] using hd.tendsto_slope_zero_right

/-- As $t \to 0^+$, the Sturm mass $S(t)$ converges to $\frac{1}{3}$. -/
theorem tendsto_sturmMassS_zero_right :
    Tendsto sturmMassS (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have hcube : Tendsto (fun u : ℝ ↦ (u - Real.sin u) / u ^ 3) (𝓝[>] 0) (𝓝 (1 / 6)) := by
    have hlow_lim : Tendsto (fun u : ℝ ↦ 1 / 6 - u ^ 2 / 120) (𝓝[>] 0) (𝓝 (1 / 6)) := by
      have hc : Continuous (fun u : ℝ ↦ (1 / 6 : ℝ) - u ^ 2 / 120) := by fun_prop
      have h0 := hc.tendsto (0 : ℝ)
      simpa using h0.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      rw [le_div_iff₀ (pow_pos hu 3)]
      linarith [sin_lt_add_fifth hu,
        show (1 / 6 - u ^ 2 / 120) * u ^ 3 = u ^ 3 / 6 - u ^ 5 / 120 by ring]
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      rw [div_le_iff₀ (pow_pos hu 3)]
      linarith [Real.sin_gt_sub_cube hu, show (1 / 6 : ℝ) * u ^ 3 = u ^ 3 / 6 by ring]
  have h2t : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ ↦ (2 : ℝ) * t) := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos two_pos ht
  have hfactor1 :
      Tendsto (fun t : ℝ ↦ (2 * t - Real.sin (2 * t)) / (2 * t) ^ 3) (𝓝[>] 0) (𝓝 (1 / 6)) :=
    hcube.comp h2t
  have hfactor2 : Tendsto (fun t : ℝ ↦ 2 * (t / Real.sin t) ^ 2) (𝓝[>] 0) (𝓝 2) := by
    have htsin : Tendsto (fun t : ℝ ↦ t / Real.sin t) (𝓝[>] 0) (𝓝 1) := by
      simpa [inv_div] using tendsto_sin_div_self_zero_right.inv₀ one_ne_zero
    simpa only [one_pow, mul_one] using (htsin.pow 2).const_mul 2
  have hprod :
      Tendsto (fun t ↦ ((2 * t - Real.sin (2 * t)) / (2 * t) ^ 3) * (2 * (t / Real.sin t) ^ 2))
        (𝓝[>] 0) (𝓝 (1 / 3)) := by
    rw [show (1 / 3 : ℝ) = (1 / 6) * 2 by norm_num]
    exact hfactor1.mul hfactor2
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
  have ht0 : t ≠ 0 := ht.1.ne'
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  rw [sturmMassS_def]; field_simp [ht0, hsin]; ring

/-- On $(0, \frac{\pi}{2})$, the Sturm mass satisfies $S(t) < \frac{1}{2}$. -/
theorem sturmMassS_lt_half {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi / 2) :
    sturmMassS t < 1 / 2 := by
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htpi⟩
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have htan : t < Real.tan t := Real.lt_tan ht0 htpi
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan
  have hdiv : (Real.cos t) ^ 2 / 2 < Real.sin (2 * t) / (4 * t) := by
    rw [div_lt_div_iff₀ two_pos (by positivity), Real.sin_two_mul]; nlinarith
  rw [sturmMassS_def, div_lt_iff₀ (sq_pos_of_pos hsin)]
  linarith [Real.sin_sq_add_cos_sq t]

/-- The product $E(t)(1 - S(t))$ is strictly decreasing on $(0, \frac{\pi}{2}]$. -/
theorem strictAntiOn_sturmEnergyE_mul_one_sub_sturmMassS :
    StrictAntiOn (fun t ↦ sturmEnergyE t * (1 - sturmMassS t)) (Ioc 0 (Real.pi / 2)) := by
  let P : ℝ → ℝ := fun t ↦
    (t + Real.sin t * Real.cos t) *
      (t * ((Real.sin t) ^ 2 - (Real.cos t) ^ 2) + Real.sin t * Real.cos t) /
        (4 * (Real.sin t) ^ 4)
  have hEq : EqOn P (fun t ↦ sturmEnergyE t * (1 - sturmMassS t)) (Ioc 0 (Real.pi / 2)) := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hsin : Real.sin t ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])).ne'
    dsimp [P]
    rw [sturmEnergyE_def, sturmMassS_def, Real.sin_two_mul]
    field_simp [ht0, hsin]
    rw [Real.cos_sq' t]
    ring
  refine (strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.pi / 2)) ?_ ?_).congr hEq
  · refine ContinuousOn.div (by fun_prop)
      (continuousOn_const.mul ((Real.continuous_sin.pow 4).continuousOn)) fun t ht ↦
      mul_ne_zero four_ne_zero
        (pow_ne_zero 4 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])).ne')
  · intro t ht
    rw [interior_Ioc] at ht
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hsin : Real.sin t ≠ 0 := hsin_pos.ne'
    have hsc : (Real.sin t) ^ 2 + (Real.cos t) ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    have hdsc : HasDerivAt (fun x ↦ Real.sin x * Real.cos x)
        ((Real.cos t) ^ 2 - (Real.sin t) ^ 2) t := by
      convert (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t) using 1; ring
    have hdA : HasDerivAt (fun x ↦ x + Real.sin x * Real.cos x) (2 * (Real.cos t) ^ 2) t := by
      convert (hasDerivAt_id' t).add hdsc using 1; linarith [hsc]
    have hdDiff : HasDerivAt (fun x ↦ (Real.sin x) ^ 2 - (Real.cos x) ^ 2)
        (4 * Real.sin t * Real.cos t) t := by
      have hs2 : HasDerivAt (fun x ↦ (Real.sin x) ^ 2) (2 * Real.sin t * Real.cos t) t := by
        convert (Real.hasDerivAt_sin t).pow 2 using 1; ring
      have hc2 : HasDerivAt (fun x ↦ (Real.cos x) ^ 2) (-2 * Real.cos t * Real.sin t) t := by
        convert (Real.hasDerivAt_cos t).pow 2 using 1; ring
      convert hs2.sub hc2 using 1; ring
    have hdB :
        HasDerivAt (fun x ↦ x * ((Real.sin x) ^ 2 - (Real.cos x) ^ 2) + Real.sin x * Real.cos x)
          (4 * t * Real.sin t * Real.cos t) t := by
      convert ((hasDerivAt_id' t).mul hdDiff).add hdsc using 1; ring
    have hdN :
        HasDerivAt
          (fun x ↦ (x + Real.sin x * Real.cos x) *
            (x * ((Real.sin x) ^ 2 - (Real.cos x) ^ 2) + Real.sin x * Real.cos x))
          (2 * (Real.cos t) ^ 2 *
              (t * ((Real.sin t) ^ 2 - (Real.cos t) ^ 2) + Real.sin t * Real.cos t) +
            (t + Real.sin t * Real.cos t) * (4 * t * Real.sin t * Real.cos t)) t :=
      hdA.mul hdB
    have hdD : HasDerivAt (fun x ↦ 4 * (Real.sin x) ^ 4)
        (16 * (Real.sin t) ^ 3 * Real.cos t) t := by
      convert ((Real.hasDerivAt_sin t).pow 4).const_mul 4 using 1; ring
    have hnum_poly :
        (2 * (Real.cos t) ^ 2 *
            (t * ((Real.sin t) ^ 2 - (Real.cos t) ^ 2) + Real.sin t * Real.cos t) +
          (t + Real.sin t * Real.cos t) * (4 * t * Real.sin t * Real.cos t)) * Real.sin t -
        4 * ((t + Real.sin t * Real.cos t) *
            (t * ((Real.sin t) ^ 2 - (Real.cos t) ^ 2) + Real.sin t * Real.cos t)) * Real.cos t =
          2 * (Real.cos t) ^ 2 *
            (2 * t ^ 2 * Real.cos t - t * Real.sin t - (Real.sin t) ^ 2 * Real.cos t) := by
      linear_combination 2 * t * Real.sin t * (Real.cos t) ^ 2 * hsc
    have hdP :
        HasDerivAt P
          ((Real.cos t) ^ 2 / (2 * (Real.sin t) ^ 5) *
            (2 * t ^ 2 * Real.cos t - t * Real.sin t - (Real.sin t) ^ 2 * Real.cos t)) t := by
      convert hdN.div hdD (by positivity) using 1
      have hfactor :
          (2 * (Real.cos t) ^ 2 *
              (t * ((Real.sin t) ^ 2 - (Real.cos t) ^ 2) + Real.sin t * Real.cos t) +
            (t + Real.sin t * Real.cos t) * (4 * t * Real.sin t * Real.cos t)) *
              (4 * (Real.sin t) ^ 4) -
            (t + Real.sin t * Real.cos t) *
              (t * ((Real.sin t) ^ 2 - (Real.cos t) ^ 2) + Real.sin t * Real.cos t) *
              (16 * (Real.sin t) ^ 3 * Real.cos t) =
            4 * (Real.sin t) ^ 3 *
              ((2 * (Real.cos t) ^ 2 *
                  (t * ((Real.sin t) ^ 2 - (Real.cos t) ^ 2) + Real.sin t * Real.cos t) +
                (t + Real.sin t * Real.cos t) * (4 * t * Real.sin t * Real.cos t)) * Real.sin t -
              4 * ((t + Real.sin t * Real.cos t) *
                  (t * ((Real.sin t) ^ 2 - (Real.cos t) ^ 2) + Real.sin t * Real.cos t)) *
                Real.cos t) := by ring
      rw [hfactor, hnum_poly]
      field_simp [hsin]; ring
    rw [hdP.deriv]
    have hquad := two_mul_sq_lt_mul_tan_add_sin_sq ht.1 ht.2
    rw [Real.tan_eq_sin_div_cos] at hquad
    have hmul := mul_lt_mul_of_pos_right hquad hcos_pos
    have hrhs :
        (t * (Real.sin t / Real.cos t) + (Real.sin t) ^ 2) * Real.cos t =
          t * Real.sin t + (Real.sin t) ^ 2 * Real.cos t := by
      field_simp [hcos_pos.ne']
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- Lower bound $\frac{\pi^2}{16} \le E(t)(1 - S(t))$ along the entire trigonometric Sturm branch
$t \in (0, \frac{\pi}{2}]$. -/
theorem pi_sq_div_sixteen_le_sturmEnergyE_mul_one_sub {t : ℝ} (ht : t ∈ Ioc 0 (Real.pi / 2)) :
    Real.pi ^ 2 / 16 ≤ sturmEnergyE t * (1 - sturmMassS t) := by
  have hend :
      sturmEnergyE (Real.pi / 2) * (1 - sturmMassS (Real.pi / 2)) = Real.pi ^ 2 / 16 := by
    rw [sturmEnergyE_pi_div_two, sturmMassS_pi_div_two]; ring
  rw [← hend]
  exact strictAntiOn_sturmEnergyE_mul_one_sub_sturmMassS.antitoneOn ht
    ⟨by positivity, le_rfl⟩ ht.2

/-! ### Section 5.2: Picone's inequality and $C^1[0, 1]$ variational bounds -/

/-- **One-dimensional Picone inequality** on $C^1[0, 1]$: for $g \in C^1[0, 1]$ with $g(0) = 0$
and any $t \in (0, \frac{\pi}{2}]$,
$$t^2 \int_0^1 g(x)^2\,dx + t\cot t \cdot g(1)^2 \le \int_0^1 g'(x)^2\,dx.$$ -/
theorem picone_contDiffOn {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 1)) (hg0 : g 0 = 0)
    {t : ℝ} (ht : t ∈ Ioc 0 (Real.pi / 2)) :
    t ^ 2 * (∫ x in (0 : ℝ)..1, (g x) ^ 2) + t * (Real.cos t / Real.sin t) * (g 1) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, (derivWithin g (Icc 0 1) x) ^ 2 := by
  let g' : ℝ → ℝ := derivWithin g (Icc 0 1)
  have hg_cont : ContinuousOn g (Icc 0 1) := hg.continuousOn
  have hg'_cont : ContinuousOn g' (Icc 0 1) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hg_dwithin : ∀ x ∈ Icc 0 1, HasDerivWithinAt g (g' x) (Icc 0 1) x :=
    fun x hx ↦ (hg.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hg_deriv : ∀ x ∈ Ioo 0 1, HasDerivAt g (g' x) x :=
    fun x hx ↦ (hg_dwithin x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  let Φ : ℝ → ℝ := fun x ↦ t * (Real.cos (t * x) / Real.sin (t * x)) * (g x) ^ 2
  let Φ' : ℝ → ℝ := fun x ↦
    -t ^ 2 / (Real.sin (t * x)) ^ 2 * (g x) ^ 2 +
      2 * t * (Real.cos (t * x) / Real.sin (t * x)) * g x * g' x
  have hstep : ∀ ε ∈ Ioo (0 : ℝ) 1,
      t ^ 2 * (∫ x in ε..1, (g x) ^ 2) + Φ 1 - Φ ε ≤ ∫ x in ε..1, (g' x) ^ 2 := by
    intro ε hε
    have hsub : Icc ε 1 ⊆ Icc 0 1 := Icc_subset_Icc hε.1.le le_rfl
    have hsin_pos : ∀ x ∈ Icc ε 1, 0 < Real.sin (t * x) := fun x hx ↦
      Real.sin_pos_of_pos_of_lt_pi (mul_pos ht.1 (lt_of_lt_of_le hε.1 hx.1))
        (by linarith [mul_le_mul_of_nonneg_left hx.2 ht.1.le, ht.2, Real.pi_pos])
    have hc_cos : ContinuousOn (fun x ↦ Real.cos (t * x)) (Icc ε 1) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    have hc_sin : ContinuousOn (fun x ↦ Real.sin (t * x)) (Icc ε 1) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    have hΦ_cont : ContinuousOn Φ (Icc ε 1) :=
      (continuousOn_const.mul (hc_cos.div hc_sin fun x hx ↦ (hsin_pos x hx).ne')).mul
        ((hg_cont.mono hsub).pow 2)
    have hΦ'_cont : ContinuousOn Φ' (Icc ε 1) :=
      ((continuousOn_const.div (hc_sin.pow 2) fun x hx ↦ pow_ne_zero 2 (hsin_pos x hx).ne').mul
        ((hg_cont.mono hsub).pow 2)).add
        (((continuousOn_const.mul (hc_cos.div hc_sin fun x hx ↦ (hsin_pos x hx).ne')).mul
          (hg_cont.mono hsub)).mul (hg'_cont.mono hsub))
    have hΦ_deriv : ∀ x ∈ Ioo ε 1, HasDerivAt Φ (Φ' x) x := fun x hx ↦ by
      have hx01 : x ∈ Ioo 0 1 := ⟨lt_trans hε.1 hx.1, hx.2⟩
      have hs_ne : Real.sin (t * x) ≠ 0 := (hsin_pos x (Ioo_subset_Icc_self hx)).ne'
      have hdtx : HasDerivAt (fun y ↦ t * y) t x := by simpa using (hasDerivAt_id' x).const_mul t
      have hdcot :
          HasDerivAt (fun y ↦ t * (Real.cos (t * y) / Real.sin (t * y)))
            (-t ^ 2 / (Real.sin (t * x)) ^ 2) x := by
        convert (hdtx.cos.div hdtx.sin hs_ne).const_mul t using 1
        field_simp [hs_ne]
        linear_combination t ^ 2 * Real.sin_sq_add_cos_sq (t * x)
      have hdg2 : HasDerivAt (fun y ↦ (g y) ^ 2) (2 * g x * g' x) x := by
        convert (hg_deriv x hx01).pow 2 using 1; ring
      convert hdcot.mul hdg2 using 1
      dsimp [Φ']; ring
    have hint_Φ' : IntervalIntegrable Φ' volume ε 1 := hΦ'_cont.intervalIntegrable_of_Icc hε.2.le
    have hint_g2 : IntervalIntegrable (fun x ↦ t ^ 2 * (g x) ^ 2) volume ε 1 :=
      (continuousOn_const.mul ((hg_cont.mono hsub).pow 2)).intervalIntegrable_of_Icc hε.2.le
    have hint_g'2 : IntervalIntegrable (fun x ↦ (g' x) ^ 2) volume ε 1 :=
      ((hg'_cont.mono hsub).pow 2).intervalIntegrable_of_Icc hε.2.le
    have hftc : ∫ x in ε..1, Φ' x = Φ 1 - Φ ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le hΦ_cont hΦ_deriv hint_Φ'
    have hpt : ∀ x ∈ Icc ε 1, Φ' x + t ^ 2 * (g x) ^ 2 ≤ (g' x) ^ 2 := fun x hx ↦ by
      have hs_ne : Real.sin (t * x) ≠ 0 := (hsin_pos x hx).ne'
      have hsq_id :
          (g' x) ^ 2 - (Φ' x + t ^ 2 * (g x) ^ 2) =
            (g' x - t * (Real.cos (t * x) / Real.sin (t * x)) * g x) ^ 2 := by
        dsimp [Φ']
        field_simp [hs_ne]
        linear_combination -t ^ 2 * (g x) ^ 2 * Real.sin_sq_add_cos_sq (t * x)
      linarith [sq_nonneg (g' x - t * (Real.cos (t * x) / Real.sin (t * x)) * g x)]
    have hint_le := intervalIntegral.integral_mono_on hε.2.le (hint_Φ'.add hint_g2) hint_g'2 hpt
    rw [intervalIntegral.integral_add hint_Φ' hint_g2, hftc,
      intervalIntegral.integral_const_mul] at hint_le
    linarith
  have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have htend_int : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Icc 0 1) →
      Tendsto (fun ε ↦ ∫ x in ε..1, ψ x) (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..1, ψ x)) := by
    intro ψ hψ
    have hprim : ContinuousOn (fun ε ↦ ∫ x in (0 : ℝ)..ε, ψ x) (Icc 0 1) :=
      TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        (hψ.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (left_mem_Icc.mpr zero_le_one)
    have hprim0 : Tendsto (fun ε ↦ ∫ x in (0 : ℝ)..ε, ψ x) (𝓝[>] 0) (𝓝 0) := by
      have hc := ((hprim 0 (left_mem_Icc.mpr zero_le_one)).mono Ioo_subset_Icc_self).tendsto
      rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one, intervalIntegral.integral_same] at hc
      exact hc
    refine (by simpa using tendsto_const_nhds.sub hprim0 :
      Tendsto (fun ε ↦ (∫ x in (0 : ℝ)..1, ψ x) - ∫ x in (0 : ℝ)..ε, ψ x)
        (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..1, ψ x))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hint1 : IntervalIntegrable ψ volume 0 ε :=
      (hψ.mono (Icc_subset_Icc le_rfl hε.2.le)).intervalIntegrable_of_Icc hε.1.le
    have hint2 : IntervalIntegrable ψ volume ε 1 :=
      (hψ.mono (Icc_subset_Icc hε.1.le le_rfl)).intervalIntegrable_of_Icc hε.2.le
    linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hΦ0 : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
    have hslope_g : Tendsto (fun ε ↦ g ε / ε) (𝓝[>] 0) (𝓝 (g' 0)) := by
      have hd0 : HasDerivWithinAt g (g' 0) (Ioo 0 1) 0 :=
        (hg_dwithin 0 (left_mem_Icc.mpr zero_le_one)).mono Ioo_subset_Icc_self
      have hs := hasDerivWithinAt_iff_tendsto_slope.mp hd0
      have hdiff_eq : (Ioo (0 : ℝ) 1) \ {0} = Ioo 0 1 := by
        ext x
        simp only [Set.mem_sdiff, mem_Ioo, mem_singleton_iff, and_iff_left_iff_imp]
        exact fun hx ↦ hx.1.ne'
      rw [hdiff_eq, nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at hs
      exact hs.congr fun ε ↦ by simp [slope_def_field, hg0]
    have hg_zero : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      have hc := ((hg_cont 0 (left_mem_Icc.mpr zero_le_one)).mono Ioo_subset_Icc_self).tendsto
      rwa [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one, hg0] at hc
    have htε : Tendsto (fun ε : ℝ ↦ t * ε) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun ε : ℝ ↦ t * ε) := by fun_prop
        simpa using (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact mul_pos ht.1 hε
    have htsin : Tendsto (fun ε ↦ t * ε / Real.sin (t * ε)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def, inv_div] using
        (tendsto_sin_div_self_zero_right.comp htε).inv₀ one_ne_zero
    have htcos : Tendsto (fun ε ↦ Real.cos (t * ε)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ ↦ Real.cos (t * ε)) := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine (by simpa using ((htsin.mul htcos).mul hslope_g).mul hg_zero :
      Tendsto (fun ε ↦ (t * ε / Real.sin (t * ε)) * Real.cos (t * ε) * (g ε / ε) * g ε)
        (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hε0 : ε ≠ 0 := hε.1.ne'
    have hsin_ne : Real.sin (t * ε) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos ht.1 hε.1)
        (by linarith [mul_lt_mul_of_pos_left hε.2 ht.1, ht.2, Real.pi_pos])).ne'
    dsimp [Φ]; field_simp [hε0, hsin_ne]
  have hlhs :
      Tendsto (fun ε ↦ t ^ 2 * (∫ x in ε..1, (g x) ^ 2) + Φ 1 - Φ ε) (𝓝[>] 0)
        (𝓝 (t ^ 2 * (∫ x in (0 : ℝ)..1, (g x) ^ 2) + Φ 1 - 0)) :=
    ((tendsto_const_nhds.mul (htend_int _ (hg_cont.pow 2))).add tendsto_const_nhds).sub hΦ0
  have hrhs :
      Tendsto (fun ε ↦ ∫ x in ε..1, (g' x) ^ 2) (𝓝[>] 0)
        (𝓝 (∫ x in (0 : ℝ)..1, (derivWithin g (Icc 0 1) x) ^ 2)) :=
    htend_int _ (hg'_cont.pow 2)
  have hlim :=
    le_of_tendsto_of_tendsto hlhs hrhs (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) hstep)
  have hΦ1 : Φ 1 = t * (Real.cos t / Real.sin t) * (g 1) ^ 2 := by simp [Φ]
  linarith

/-- **Dirichlet--Neumann Poincaré inequality** on $C^1[0, 1]$: for $f \in C^1[0, 1]$ with
$f(0) = 0$,
$$\frac{\pi^2}{4} \int_0^1 f(x)^2\,dx \le \int_0^1 f'(x)^2\,dx.$$ -/
theorem dirichlet_neumann_poincare_contDiffOn {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hf0 : f 0 = 0) :
    (Real.pi ^ 2 / 4) * (∫ x in (0 : ℝ)..1, (f x) ^ 2) ≤
      ∫ x in (0 : ℝ)..1, (derivWithin f (Icc 0 1) x) ^ 2 := by
  have hpic := picone_contDiffOn hf hf0 ⟨by positivity, le_rfl⟩
  rw [Real.cos_pi_div_two] at hpic
  linarith [show (Real.pi / 2) ^ 2 = Real.pi ^ 2 / 4 by ring,
    show Real.pi / 2 * (0 / Real.sin (Real.pi / 2)) * (f 1) ^ 2 = 0 by ring]

/-- When $f \in C^1[0, 1]$ satisfies $f(0) = 0$ and $\int_0^1 f(x)^2\,dx \ge \frac{1}{2}$, the
Dirichlet--Neumann Poincaré inequality yields both $\int_0^1 f'(x)^2\,dx \ge \frac{\pi^2}{8}$ and
$\int_0^1 f'(x)^2\,dx \ge \frac{\pi^2}{4}\int_0^1 f(x)^2\,dx$. -/
theorem dirichlet_neumann_poincare_of_half_le_contDiffOn {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hf0 : f 0 = 0)
    (hS : 1 / 2 ≤ ∫ x in (0 : ℝ)..1, (f x) ^ 2) :
    Real.pi ^ 2 / 8 ≤ (∫ x in (0 : ℝ)..1, (derivWithin f (Icc 0 1) x) ^ 2) ∧
      (Real.pi ^ 2 / 4) * (∫ x in (0 : ℝ)..1, (f x) ^ 2) ≤
        ∫ x in (0 : ℝ)..1, (derivWithin f (Icc 0 1) x) ^ 2 := by
  have hdn := dirichlet_neumann_poincare_contDiffOn hf hf0
  refine ⟨?_, hdn⟩
  have hpi2 : 0 ≤ Real.pi ^ 2 / 4 := by positivity
  nlinarith

/-- **Sharp variational inequality** on $C^1[0, 1]$: for $f \in C^1[0, 1]$ with $f(0) = 0$,
$f(1) = 1$, and $S = \int_0^1 f(x)^2\,dx \le \frac{1}{2}$,
$$\frac{\pi^2}{16} \le \left(\int_0^1 f'(x)^2\,dx\right)(1 - S).$$ -/
theorem sharp_variational_contDiffOn {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hS : ∫ x in (0 : ℝ)..1, (f x) ^ 2 ≤ 1 / 2) :
    Real.pi ^ 2 / 16 ≤
      (∫ x in (0 : ℝ)..1, (derivWithin f (Icc 0 1) x) ^ 2) *
        (1 - ∫ x in (0 : ℝ)..1, (f x) ^ 2) := by
  set S : ℝ := ∫ x in (0 : ℝ)..1, (f x) ^ 2
  set E : ℝ := ∫ x in (0 : ℝ)..1, (derivWithin f (Icc 0 1) x) ^ 2
  rcases le_or_gt S (1 / 3) with hS3 | hS3
  · let f' : ℝ → ℝ := derivWithin f (Icc 0 1)
    have hf'_cont : ContinuousOn f' (Icc 0 1) :=
      hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hf_deriv : ∀ x ∈ Ioo 0 1, HasDerivAt f (f' x) x := fun x hx ↦
      ((hf.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
    have hint_f' : IntervalIntegrable f' volume 0 1 :=
      hf'_cont.intervalIntegrable_of_Icc zero_le_one
    have hint_f'2 : IntervalIntegrable (fun x ↦ (f' x) ^ 2) volume 0 1 :=
      (hf'_cont.pow 2).intervalIntegrable_of_Icc zero_le_one
    have hftc : ∫ x in (0 : ℝ)..1, f' x = 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hf.continuousOn
        hf_deriv hint_f', hf1, hf0, sub_zero]
    have h1leE : 1 ≤ E := by
      have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (f' x - 1) ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
      have hexp : (fun x ↦ (f' x - 1) ^ 2) = fun x ↦ ((f' x) ^ 2 - 2 * f' x) + 1 :=
        funext fun x ↦ by ring
      rw [hexp, intervalIntegral.integral_add (hint_f'2.sub (hint_f'.const_mul 2))
        intervalIntegrable_const, intervalIntegral.integral_sub hint_f'2 (hint_f'.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hftc] at hnn
      simp only [sub_zero, smul_eq_mul, mul_one] at hnn
      dsimp [E, f'] at hnn ⊢
      linarith
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  · have hlim := (tendsto_order.mp tendsto_sturmMassS_zero_right).2 S hS3
    rw [eventually_nhdsWithin_iff] at hlim
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hlim
    set a : ℝ := min (δ / 2) (Real.pi / 4)
    have ha_pos : 0 < a := lt_min (half_pos hδ_pos) (by positivity)
    have ha_le : a ≤ Real.pi / 2 := le_trans (min_le_right _ _) (by linarith [Real.pi_pos])
    have ha_dist : dist a 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_pos ha_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hSa : sturmMassS a < S := hδ ha_dist ha_pos
    have hmem_S : S ∈ Icc (sturmMassS a) (sturmMassS (Real.pi / 2)) := by
      rw [sturmMassS_pi_div_two]; exact ⟨hSa.le, hS⟩
    obtain ⟨t, htIcc, htS⟩ := intermediate_value_Icc ha_le
      (continuousOn_sturmMassS.mono fun x hx ↦ ⟨lt_of_lt_of_le ha_pos hx.1, hx.2⟩) hmem_S
    have htIoc : t ∈ Ioc 0 (Real.pi / 2) := ⟨lt_of_lt_of_le ha_pos htIcc.1, htIcc.2⟩
    have hpic := picone_contDiffOn hf hf0 htIoc
    rw [hf1, one_pow, mul_one] at hpic
    have hEt : sturmEnergyE t ≤ E := by
      have heq := sturmEnergyE_eq htIoc
      rw [htS] at heq
      dsimp [E, S] at hpic ⊢; linarith
    calc
      Real.pi ^ 2 / 16 ≤ sturmEnergyE t * (1 - sturmMassS t) :=
        pi_sq_div_sixteen_le_sturmEnergyE_mul_one_sub htIoc
      _ = sturmEnergyE t * (1 - S) := by rw [htS]
      _ ≤ E * (1 - S) := mul_le_mul_of_nonneg_right hEt (by linarith)

/-! ### Section 5.2: Lifting to the Sobolev space $H^1(0, 1)$ -/

private lemma w1p_smooth_bridge {w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hwv : TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo 0 1)] f) :
    (∀ t : Icc (0 : ℝ) 1, TauCeti.W1p.intervalRepresentativeL zero_lt_one w t = f t.val) ∧
      TauCeti.W1p.intervalTraceL zero_lt_one w = (f 0, f 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, (TauCeti.W1p.value w x) ^ 2) = ∫ x in (0 : ℝ)..1, (f x) ^ 2 ∧
      (∫ x in Ioo (0 : ℝ) 1, (TauCeti.W1p.gradient w x) ^ 2) =
        ∫ x in (0 : ℝ)..1, (derivWithin f (Icc 0 1) x) ^ 2 := by
  obtain ⟨w', hw'v, hw'g⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
      isOpen_univ hf.contDiffOn isCompact_Icc Ioo_subset_Icc_self (subset_univ _)
  obtain rfl : w = w' := TauCeti.W1p.ext_value (Lp.ext (hwv.trans hw'v.symm))
  let fMap : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ f t.val, hf.continuous.continuousOn.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one w = fMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one w fMap).mpr
    filter_upwards [hwv, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]; exact ht
  have hrep_apply :
      ∀ t : Icc (0 : ℝ) 1, TauCeti.W1p.intervalRepresentativeL zero_lt_one w t = f t.val :=
    fun t ↦ congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g t) hrep
  refine ⟨hrep_apply, ?_, ?_, ?_⟩
  · rw [TauCeti.W1p.intervalTraceL_apply, hrep_apply, hrep_apply]
  · rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hwv.mono fun x hx ↦ by dsimp only; rw [hx])
  · rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hw'g, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, gradient_eq_deriv', derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 hmem.2)]

private lemma w1p_sub_lift_integrals {u₀ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfv : TauCeti.W1p.value u₀ =ᵐ[volume.restrict (Ioo 0 1)] f) (z : ℝ × ℝ) :
    let g : ℝ → ℝ := fun x ↦ f x - (z.1 + (z.2 - z.1) * x)
    let v := u₀ - TauCeti.W1p.intervalLiftL (p := 2) (0 : ℝ) 1 z
    ContDiff ℝ 1 g ∧
      (∫ x in Ioo (0 : ℝ) 1, (TauCeti.W1p.value v x) ^ 2) = ∫ x in (0 : ℝ)..1, (g x) ^ 2 ∧
      (∫ x in Ioo (0 : ℝ) 1, (TauCeti.W1p.gradient v x) ^ 2) =
        ∫ x in (0 : ℝ)..1, (derivWithin g (Icc 0 1) x) ^ 2 := by
  intro g v
  have hg1 : ContDiff ℝ 1 g := hf.sub (contDiff_const.add (contDiff_const.mul contDiff_id))
  obtain ⟨hf_rep, -, -, -⟩ := w1p_smooth_bridge hf hfv
  obtain ⟨w, hwv, -⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
      isOpen_univ hg1.contDiffOn isCompact_Icc Ioo_subset_Icc_self (subset_univ _)
  obtain ⟨hw_rep, -, hw_val, hw_grad⟩ := w1p_smooth_bridge hg1 hwv
  have hw_eq_v : w = v := by
    apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
    ext t
    rw [hw_rep t]
    dsimp [v, g]
    rw [map_sub, ContinuousMap.sub_apply, hf_rep t,
      TauCeti.W1p.intervalRepresentativeL_intervalLiftL]
    ring
  rw [← hw_eq_v]
  exact ⟨hg1, hw_val, hw_grad⟩

private lemma continuous_w1p_value_sq_integral :
    Continuous (fun w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ↦
      ∫ x in Ioo (0 : ℝ) 1, (TauCeti.W1p.value w x) ^ 2) := by
  have hEq :
      (fun w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ↦
        ∫ x in Ioo (0 : ℝ) 1, (TauCeti.W1p.value w x) ^ 2) =
        fun w ↦ ‖TauCeti.W1p.valueL w‖ ^ 2 := by
    ext w
    rw [TauCeti.W1p.valueL_apply]
    exact TauCeti.W1p.integral_value_sq_eq_norm_value_sq w
  rw [hEq]
  exact ((TauCeti.W1p.valueL).continuous.norm).pow 2

private lemma continuous_w1p_gradient_sq_integral :
    Continuous (fun w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ↦
      ∫ x in Ioo (0 : ℝ) 1, (TauCeti.W1p.gradient w x) ^ 2) := by
  have hEq :
      (fun w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ↦
        ∫ x in Ioo (0 : ℝ) 1, (TauCeti.W1p.gradient w x) ^ 2) =
        fun w ↦ ‖TauCeti.W1p.gradientL w‖ ^ 2 := by
    ext w
    rw [TauCeti.W1p.gradientL_apply,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [hEq]
  exact ((TauCeti.W1p.gradientL).continuous.norm).pow 2

/-- **Dirichlet--Neumann Poincaré inequality** on $H^1(0, 1)$: for $u \in H^1(0, 1)$ with left
endpoint trace $u(0) = 0$,
$$\frac{\pi^2}{4}\int_0^1 u(x)^2\,dx \le \int_0^1 u'(x)^2\,dx.$$ -/
theorem dirichlet_neumann_poincare_w1p
    (u : TauCeti.W1p volume ⟨Ioo 0 1, isOpen_Ioo⟩ 2)
    (htrace : (TauCeti.W1p.intervalTraceL zero_lt_one u).1 = 0) :
    (Real.pi ^ 2 / 4) * (∫ x in Ioo 0 1, (TauCeti.W1p.value u x) ^ 2) ≤
      ∫ x in Ioo 0 1, (TauCeti.W1p.gradient u x) ^ 2 := by
  have hdense :=
    TauCeti.W1p.dense_contDiff_representatives_Ioo
      (a := (0 : ℝ)) (b := (1 : ℝ)) (p := 2) (by norm_num) u
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hdense
  let a : ℕ → ℝ := fun n ↦ (TauCeti.W1p.intervalTraceL zero_lt_one (seq n)).1
  let v : ℕ → TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    fun n ↦ seq n - TauCeti.W1p.intervalLiftL (p := 2) (0 : ℝ) 1 (a n, a n)
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    rw [← htrace]
    exact ((continuous_fst.comp (TauCeti.W1p.intervalTraceL zero_lt_one).continuous).tendsto u).comp
      hseq_lim
  have hv_lim : Tendsto v atTop (𝓝 u) := by
    have hlift_lim :
        Tendsto (fun n ↦ TauCeti.W1p.intervalLiftL (p := 2) (0 : ℝ) 1 (a n, a n))
          atTop (𝓝 0) := by
      have ht :
          Tendsto (fun n ↦ TauCeti.W1p.intervalLiftL (p := 2) (0 : ℝ) 1 (a n, a n))
            atTop (𝓝 (TauCeti.W1p.intervalLiftL (p := 2) (0 : ℝ) 1 (0 : ℝ × ℝ))) :=
        ((TauCeti.W1p.intervalLiftL (p := 2) (0 : ℝ) 1).continuous.tendsto (0 : ℝ × ℝ)).comp
          (ha_lim.prodMk_nhds ha_lim)
      simpa only [map_zero] using ht
    simpa [v] using hseq_lim.sub hlift_lim
  have hv_bound : ∀ n,
      (Real.pi ^ 2 / 4) * (∫ x in Ioo 0 1, (TauCeti.W1p.value (v n) x) ^ 2) ≤
        ∫ x in Ioo 0 1, (TauCeti.W1p.gradient (v n) x) ^ 2 := fun n ↦ by
    obtain ⟨f, hf, hfv⟩ := hseq_mem n
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
    obtain ⟨-, hf_tr, -, -⟩ := w1p_smooth_bridge hf1 hfv
    obtain ⟨hg1, hval, hgrad⟩ := w1p_sub_lift_integrals hf1 hfv (a n, a n)
    dsimp [v] at hval hgrad ⊢
    rw [hval, hgrad]
    refine dirichlet_neumann_poincare_contDiffOn hg1.contDiffOn ?_
    dsimp [a]; rw [hf_tr]; ring
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul ((continuous_w1p_value_sq_integral.tendsto u).comp hv_lim))
    ((continuous_w1p_gradient_sq_integral.tendsto u).comp hv_lim)
    (Eventually.of_forall hv_bound)

/-- When $u \in H^1(0, 1)$ satisfies $u(0) = 0$ and $\int_0^1 u(x)^2\,dx \ge \frac{1}{2}$, the
Dirichlet--Neumann Poincaré inequality yields both $\int_0^1 u'(x)^2\,dx \ge \frac{\pi^2}{8}$ and
$\int_0^1 u'(x)^2\,dx \ge \frac{\pi^2}{4}\int_0^1 u(x)^2\,dx$. -/
theorem dirichlet_neumann_poincare_of_half_le_w1p
    (u : TauCeti.W1p volume ⟨Ioo 0 1, isOpen_Ioo⟩ 2)
    (htrace : (TauCeti.W1p.intervalTraceL zero_lt_one u).1 = 0)
    (hS : 1 / 2 ≤ ∫ x in Ioo 0 1, (TauCeti.W1p.value u x) ^ 2) :
    Real.pi ^ 2 / 8 ≤ (∫ x in Ioo 0 1, (TauCeti.W1p.gradient u x) ^ 2) ∧
      (Real.pi ^ 2 / 4) * (∫ x in Ioo 0 1, (TauCeti.W1p.value u x) ^ 2) ≤
        ∫ x in Ioo 0 1, (TauCeti.W1p.gradient u x) ^ 2 := by
  have hdn := dirichlet_neumann_poincare_w1p u htrace
  refine ⟨?_, hdn⟩
  have hpi2 : 0 ≤ Real.pi ^ 2 / 4 := by positivity
  nlinarith

/-- **Sharp variational inequality** on $H^1(0, 1)$: for $u \in H^1(0, 1)$ with endpoint trace
$(u(0), u(1)) = (0, 1)$ and $S = \int_0^1 u(x)^2\,dx \le \frac{1}{2}$,
$$\frac{\pi^2}{16} \le \left(\int_0^1 u'(x)^2\,dx\right)(1 - S).$$ -/
theorem sharp_variational_w1p
    (u : TauCeti.W1p volume ⟨Ioo 0 1, isOpen_Ioo⟩ 2)
    (htrace : TauCeti.W1p.intervalTraceL zero_lt_one u = (0, 1))
    (hS : (∫ x in Ioo 0 1, (TauCeti.W1p.value u x) ^ 2) ≤ 1 / 2) :
    Real.pi ^ 2 / 16 ≤
      (∫ x in Ioo 0 1, (TauCeti.W1p.gradient u x) ^ 2) *
        (1 - ∫ x in Ioo 0 1, (TauCeti.W1p.value u x) ^ 2) := by
  rcases eq_or_lt_of_le hS with hEq | hlt
  · have hdn := dirichlet_neumann_poincare_w1p u (by rw [htrace])
    rw [hEq] at hdn ⊢; linarith
  · have hdense :=
      TauCeti.W1p.dense_contDiff_representatives_Ioo
        (a := (0 : ℝ)) (b := (1 : ℝ)) (p := 2) (by norm_num) u
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hdense
    let z : ℕ → ℝ × ℝ := fun n ↦ TauCeti.W1p.intervalTraceL zero_lt_one (seq n)
    let v : ℕ → TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
      fun n ↦ seq n - TauCeti.W1p.intervalLiftL (p := 2) (0 : ℝ) 1 (z n - (0, 1))
    have hz_lim : Tendsto z atTop (𝓝 (0, 1)) := by
      rw [← htrace]
      exact ((TauCeti.W1p.intervalTraceL zero_lt_one).continuous.tendsto u).comp hseq_lim
    have hv_lim : Tendsto v atTop (𝓝 u) := by
      have hsub_lim : Tendsto (fun n ↦ z n - (0, 1)) atTop (𝓝 (0 : ℝ × ℝ)) := by
        have hsub := hz_lim.sub (tendsto_const_nhds (x := ((0 : ℝ), (1 : ℝ))))
        simpa only [sub_self] using hsub
      have hlift_lim :
          Tendsto (fun n ↦ TauCeti.W1p.intervalLiftL (p := 2) (0 : ℝ) 1 (z n - (0, 1)))
            atTop (𝓝 0) := by
        have ht :
            Tendsto (fun n ↦ TauCeti.W1p.intervalLiftL (p := 2) (0 : ℝ) 1 (z n - (0, 1)))
              atTop (𝓝 (TauCeti.W1p.intervalLiftL (p := 2) (0 : ℝ) 1 (0 : ℝ × ℝ))) :=
          ((TauCeti.W1p.intervalLiftL (p := 2) (0 : ℝ) 1).continuous.tendsto (0 : ℝ × ℝ)).comp
            hsub_lim
        simpa only [map_zero] using ht
      simpa [v] using hseq_lim.sub hlift_lim
    have hS_lim := (continuous_w1p_value_sq_integral.tendsto u).comp hv_lim
    have hE_lim := (continuous_w1p_gradient_sq_integral.tendsto u).comp hv_lim
    have hev_ineq : ∀ᶠ n in atTop,
        Real.pi ^ 2 / 16 ≤
          (∫ x in Ioo 0 1, (TauCeti.W1p.gradient (v n) x) ^ 2) *
            (1 - ∫ x in Ioo 0 1, (TauCeti.W1p.value (v n) x) ^ 2) := by
      filter_upwards [(tendsto_order.mp hS_lim).2 (1 / 2) hlt] with n hn_lt
      obtain ⟨f, hf, hfv⟩ := hseq_mem n
      have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
      obtain ⟨-, hf_tr, -, -⟩ := w1p_smooth_bridge hf1 hfv
      obtain ⟨hg1, hval, hgrad⟩ := w1p_sub_lift_integrals hf1 hfv (z n - (0, 1))
      dsimp [v] at hn_lt hval hgrad ⊢
      rw [hval] at hn_lt ⊢
      rw [hgrad]
      refine sharp_variational_contDiffOn hg1.contDiffOn ?_ ?_ hn_lt.le
      · dsimp [z]; rw [hf_tr]; simp
      · dsimp [z]; rw [hf_tr]; simp
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (hE_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hS_lim)) hev_ineq

/-! ### Section 5.2: Sharpness and scale optimality -/

private lemma sturm_mode_integrals {t : ℝ} (ht : t ∈ Ioc 0 (Real.pi / 2)) :
    (∫ x in (0 : ℝ)..1, (Real.sin (t * x) / Real.sin t) ^ 2) = sturmMassS t ∧
      (∫ x in (0 : ℝ)..1, (t * Real.cos (t * x) / Real.sin t) ^ 2) = sturmEnergyE t := by
  have ht0 : t ≠ 0 := ht.1.ne'
  have hsin : Real.sin t ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])).ne'
  let F₁ : ℝ → ℝ := fun x ↦ (x / 2 - Real.sin (2 * t * x) / (4 * t)) / (Real.sin t) ^ 2
  let F₂ : ℝ → ℝ := fun x ↦
    t ^ 2 * (x / 2 + Real.sin (2 * t * x) / (4 * t)) / (Real.sin t) ^ 2
  have hd2tx : ∀ x, HasDerivAt (fun y ↦ Real.sin (2 * t * y)) (Real.cos (2 * t * x) * (2 * t)) x :=
    fun x ↦ ((hasDerivAt_id' x).const_mul (2 * t)).sin.congr_deriv (by ring)
  have hdF₁ : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F₁ ((Real.sin (t * x) / Real.sin t) ^ 2) x := by
    intro x _
    have hhalf : (Real.sin (t * x)) ^ 2 = 1 / 2 - Real.cos (2 * t * x) / 2 := by
      simpa [mul_assoc] using Real.sin_sq_eq_half_sub (t * x)
    convert (((hasDerivAt_id' x).div_const 2).sub ((hd2tx x).div_const (4 * t))).div_const
      ((Real.sin t) ^ 2) using 1
    rw [div_pow, hhalf]
    field_simp [ht0, hsin]; ring
  have hdF₂ : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F₂ ((t * Real.cos (t * x) / Real.sin t) ^ 2) x := by
    intro x _
    have hcos2 : (Real.cos (t * x)) ^ 2 = 1 / 2 + Real.cos (2 * t * x) / 2 := by
      have h1 := Real.sin_sq_add_cos_sq (t * x)
      have h2 : (Real.sin (t * x)) ^ 2 = 1 / 2 - Real.cos (2 * t * x) / 2 := by
        simpa [mul_assoc] using Real.sin_sq_eq_half_sub (t * x)
      linarith
    convert ((((hasDerivAt_id' x).div_const 2).add
      ((hd2tx x).div_const (4 * t))).const_mul (t ^ 2)).div_const ((Real.sin t) ^ 2) using 1
    rw [div_pow, mul_pow, hcos2]
    field_simp [ht0, hsin]; ring
  have hint₁ : IntervalIntegrable (fun x ↦ (Real.sin (t * x) / Real.sin t) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous (fun x ↦ (Real.sin (t * x) / Real.sin t) ^ 2)).intervalIntegrable 0 1
  have hint₂ : IntervalIntegrable (fun x ↦ (t * Real.cos (t * x) / Real.sin t) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous (fun x ↦ (t * Real.cos (t * x) / Real.sin t) ^ 2)).intervalIntegrable
      0 1
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF₁ hint₁]; simp [F₁, sturmMassS_def]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF₂ hint₂]; simp [F₂, sturmEnergyE_def]

/-- Attainment of the sharp variational constant $\frac{\pi^2}{16}$ on $C^1[0, 1]$ by the
quarter-wave extremizer $\phi(x) = \sin(\frac{\pi x}{2})$. -/
theorem sharp_variational_extremizer_contDiffOn :
    let ϕ : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x / 2)
    ContDiffOn ℝ 1 ϕ (Icc 0 1) ∧ ϕ 0 = 0 ∧ ϕ 1 = 1 ∧
      (∫ x in (0 : ℝ)..1, (ϕ x) ^ 2) = 1 / 2 ∧
      (∫ x in (0 : ℝ)..1, (derivWithin ϕ (Icc 0 1) x) ^ 2) = Real.pi ^ 2 / 8 ∧
      (∫ x in (0 : ℝ)..1, (derivWithin ϕ (Icc 0 1) x) ^ 2) *
        (1 - ∫ x in (0 : ℝ)..1, (ϕ x) ^ 2) = Real.pi ^ 2 / 16 := by
  intro ϕ
  have hϕ_smooth : ContDiff ℝ (⊤ : ℕ∞) ϕ := by dsimp [ϕ]; fun_prop
  have hϕ1 : ContDiffOn ℝ 1 ϕ (Icc 0 1) := (hϕ_smooth.of_le (by simp)).contDiffOn
  have hϕ0 : ϕ 0 = 0 := by simp [ϕ]
  have hϕ_one : ϕ 1 = 1 := by dsimp [ϕ]; rw [mul_one, Real.sin_pi_div_two]
  obtain ⟨hS_int, hE_int⟩ := sturm_mode_integrals (t := Real.pi / 2) ⟨by positivity, le_rfl⟩
  have hS_val : (∫ x in (0 : ℝ)..1, (ϕ x) ^ 2) = 1 / 2 := by
    rw [sturmMassS_pi_div_two, Real.sin_pi_div_two] at hS_int
    rw [← hS_int]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [ϕ]; ring_nf
  have hderiv_ϕ : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin ϕ (Icc 0 1) x = Real.pi / 2 * Real.cos (Real.pi * x / 2) := fun x hx ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y / 2) (Real.pi / 2) x := by
      convert ((hasDerivAt_id' x).const_mul Real.pi).div_const 2 using 1; ring
    have hd : HasDerivAt ϕ (Real.pi / 2 * Real.cos (Real.pi * x / 2)) x := by
      dsimp [ϕ]; exact hlin.sin.congr_deriv (by ring)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  have hE_val : (∫ x in (0 : ℝ)..1, (derivWithin ϕ (Icc 0 1) x) ^ 2) = Real.pi ^ 2 / 8 := by
    rw [sturmEnergyE_pi_div_two, Real.sin_pi_div_two] at hE_int
    rw [← hE_int]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [hderiv_ϕ x hx]; ring_nf
  refine ⟨hϕ1, hϕ0, hϕ_one, hS_val, hE_val, ?_⟩
  rw [hS_val, hE_val]; ring

/-- Attainment of the sharp variational constant $\frac{\pi^2}{16}$ in $H^1(0, 1)$: there exists
$u \in H^1(0, 1)$ represented by $x \mapsto \sin(\frac{\pi x}{2})$ with endpoint trace $(0, 1)$,
$\int_0^1 u^2 = \frac{1}{2}$, $\int_0^1 (u')^2 = \frac{\pi^2}{8}$, and
$\bigl(\int_0^1 (u')^2\bigr)\bigl(1 - \int_0^1 u^2\bigr) = \frac{\pi^2}{16}$. -/
theorem sharp_variational_extremizer_w1p :
    ∃ u : TauCeti.W1p volume ⟨Ioo 0 1, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ Real.sin (Real.pi * x / 2)) ∧
        TauCeti.W1p.intervalTraceL zero_lt_one u = (0, 1) ∧
        (∫ x in Ioo 0 1, (TauCeti.W1p.value u x) ^ 2) = 1 / 2 ∧
        (∫ x in Ioo 0 1, (TauCeti.W1p.gradient u x) ^ 2) = Real.pi ^ 2 / 8 ∧
        (∫ x in Ioo 0 1, (TauCeti.W1p.gradient u x) ^ 2) *
          (1 - ∫ x in Ioo 0 1, (TauCeti.W1p.value u x) ^ 2) = Real.pi ^ 2 / 16 := by
  have hϕ : ContDiff ℝ 1 (fun x ↦ Real.sin (Real.pi * x / 2)) := by fun_prop
  obtain ⟨u, huv, -⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
      isOpen_univ hϕ.contDiffOn isCompact_Icc Ioo_subset_Icc_self (subset_univ _)
  obtain ⟨-, htr, hval, hgrad⟩ := w1p_smooth_bridge hϕ huv
  obtain ⟨-, h0, h1, hS, hE, hprod⟩ := sharp_variational_extremizer_contDiffOn
  refine ⟨u, huv, ?_, by rw [hval, hS], by rw [hgrad, hE], by rw [hgrad, hval, hprod]⟩
  dsimp only at h0 h1
  rw [htr, h0, h1]

/-- Under the simplex concentration hypothesis $\int_0^1 f'(x)^2\,dx < f'(0)^2$ on $C^1[0, 1]$ with
$f(0) = 0$ and $f(1) = 1$, the optimized scale ratio satisfies
$$\frac{\mathrm{scaleOptValue}\bigl(\int_0^1 f(x)^2\,dx\bigr)}{f'(0)^2} < \frac{4}{\pi^2}.$$ -/
theorem scaleOptValue_div_sq_lt {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hE : (∫ x in (0 : ℝ)..1, (derivWithin f (Icc 0 1) x) ^ 2) <
      (derivWithin f (Icc 0 1) 0) ^ 2) :
    scaleOptValue (∫ x in (0 : ℝ)..1, (f x) ^ 2) / (derivWithin f (Icc 0 1) 0) ^ 2 <
      4 / Real.pi ^ 2 := by
  set S : ℝ := ∫ x in (0 : ℝ)..1, (f x) ^ 2
  set E : ℝ := ∫ x in (0 : ℝ)..1, (derivWithin f (Icc 0 1) x) ^ 2
  set r : ℝ := derivWithin f (Icc 0 1) 0
  have hr2_pos : 0 < r ^ 2 :=
    lt_of_le_of_lt (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _) hE
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hbound : (Real.pi ^ 2 / 4) * scaleOptValue S ≤ E := by
    rcases le_or_gt S (1 / 2) with hS | hS
    · rw [scaleOptValue_of_le hS]
      have hsharp := sharp_variational_contDiffOn hf hf0 hf1 hS
      have h1S : 0 < 1 - S := by linarith
      have heq : (Real.pi ^ 2 / 4) * (1 / (4 * (1 - S))) = Real.pi ^ 2 / 16 / (1 - S) := by
        field_simp [h1S.ne']; ring
      rw [heq, div_le_iff₀ h1S]
      exact hsharp
    · rw [scaleOptValue_of_ge hS.le]
      exact dirichlet_neumann_poincare_contDiffOn hf hf0
  rw [div_lt_div_iff₀ hr2_pos hpi2_pos]
  linarith [lt_of_le_of_lt hbound hE]

/-! ### Section 5.3: Boundary-layer recovery of the endpoint slope -/

private lemma boundaryLayer_raw_limits {t r₀ : ℝ} (ht : t ∈ Ioo 0 (Real.pi / 2)) :
    let a : ℝ := t / Real.sin t - r₀
    let h : ℝ → ℝ → ℝ :=
      fun δ x ↦ Real.sin (t * x) / Real.sin t - a * δ * (1 - Real.exp (-x / δ))
    let h' : ℝ → ℝ → ℝ :=
      fun δ x ↦ t * Real.cos (t * x) / Real.sin t - a * Real.exp (-x / δ)
    (∀ δ > 0, ∀ x, HasDerivAt (h δ) (h' δ x) x) ∧
      Tendsto (fun δ ↦ h δ 1) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun δ ↦ ∫ x in (0 : ℝ)..1, (h δ x) ^ 2) (𝓝[>] 0) (𝓝 (sturmMassS t)) ∧
      Tendsto (fun δ ↦ ∫ x in (0 : ℝ)..1, (h' δ x) ^ 2) (𝓝[>] 0) (𝓝 (sturmEnergyE t)) := by
  intro a h h'
  have htIoc : t ∈ Ioc 0 (Real.pi / 2) := ⟨ht.1, ht.2.le⟩
  have hsin_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  let φ : ℝ → ℝ := fun x ↦ Real.sin (t * x) / Real.sin t
  let φ' : ℝ → ℝ := fun x ↦ t * Real.cos (t * x) / Real.sin t
  let ψ : ℝ → ℝ → ℝ := fun δ x ↦ -a * δ * (1 - Real.exp (-x / δ))
  obtain ⟨hφ_S, hφ_E⟩ := sturm_mode_integrals htIoc
  have hh_deriv : ∀ δ > 0, ∀ x, HasDerivAt (h δ) (h' δ x) x := fun δ hδ x ↦ by
    have hdtx : HasDerivAt (fun y : ℝ ↦ t * y) t x := by simpa using (hasDerivAt_id' x).const_mul t
    have hdφ : HasDerivAt φ (φ' x) x :=
      (hdtx.sin.div_const (Real.sin t)).congr_deriv (by dsimp [φ']; ring)
    have hlin : HasDerivAt (fun y : ℝ ↦ -y / δ) (-1 / δ) x := by
      convert ((hasDerivAt_id' x).neg).div_const δ using 1
    have hdψ : HasDerivAt (ψ δ) (-a * Real.exp (-x / δ)) x := by
      dsimp [ψ]
      convert ((hasDerivAt_const x (1 : ℝ)).sub hlin.exp).const_mul (-a * δ) using 1
      field_simp [hδ.ne']; ring
    have hsum : HasDerivAt (fun y ↦ φ y + ψ δ y) (h' δ x) x :=
      (hdφ.add hdψ).congr_deriv (by dsimp [h', φ']; ring)
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp [h, φ, ψ]; ring)
  have hh1_lim : Tendsto (fun δ ↦ h δ 1) (𝓝[>] 0) (𝓝 1) := by
    have hψ1 : Tendsto (fun δ ↦ ψ δ 1) (𝓝[>] 0) (𝓝 0) := by
      have hmaj : Tendsto (fun δ : ℝ ↦ |a| * δ) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun δ : ℝ ↦ |a| * δ) := by fun_prop
        simpa using (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hexp_le : Real.exp (-1 / δ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [div_le_iff₀ hδ]; linarith)
      have hexp_pos : 0 < Real.exp (-1 / δ) := Real.exp_pos _
      have hsub_nn : 0 ≤ 1 - Real.exp (-1 / δ) := sub_nonneg.mpr hexp_le
      have hsub_le : 1 - Real.exp (-1 / δ) ≤ 1 := by linarith
      rw [Real.norm_eq_abs]
      dsimp [ψ]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hδ, abs_of_nonneg hsub_nn]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsub_le (mul_nonneg (abs_nonneg a) hδ.le)
    have hsum := (tendsto_const_nhds (x := (1 : ℝ))).add hψ1
    rw [add_zero] at hsum
    refine hsum.congr fun δ ↦ ?_
    dsimp [h, ψ]
    rw [mul_one, div_self hsin_pos.ne']
    ring
  have hSh_lim :
      Tendsto (fun δ ↦ ∫ x in (0 : ℝ)..1, (h δ x) ^ 2) (𝓝[>] 0) (𝓝 (sturmMassS t)) := by
    rw [← hφ_S]
    have hdiff_lim :
        Tendsto (fun δ ↦ (∫ x in (0 : ℝ)..1, (h δ x) ^ 2) - ∫ x in (0 : ℝ)..1, (φ x) ^ 2)
          (𝓝[>] 0) (𝓝 0) := by
      have hmaj :
          Tendsto (fun δ : ℝ ↦ |a| * δ * (2 / Real.sin t + |a| * δ)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun δ : ℝ ↦ |a| * δ * (2 / Real.sin t + |a| * δ)) := by fun_prop
        simpa using (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hint_h : IntervalIntegrable (fun x ↦ (h δ x) ^ 2) volume 0 1 :=
        (by dsimp [h]; fun_prop : Continuous (fun x ↦ (h δ x) ^ 2)).intervalIntegrable 0 1
      have hint_φ : IntervalIntegrable (fun x ↦ (φ x) ^ 2) volume 0 1 :=
        (by dsimp [φ]; fun_prop : Continuous (fun x ↦ (φ x) ^ 2)).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_sub hint_h hint_φ]
      have hbound_pt : ∀ x ∈ uIoc (0 : ℝ) 1,
          ‖(h δ x) ^ 2 - (φ x) ^ 2‖ ≤ |a| * δ * (2 / Real.sin t + |a| * δ) := fun x hx ↦ by
        rw [uIoc_of_le zero_le_one] at hx
        have hexp_le : Real.exp (-x / δ) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [div_le_iff₀ hδ]; linarith [hx.1])
        have hexp_pos : 0 < Real.exp (-x / δ) := Real.exp_pos _
        have hsub_nn : 0 ≤ 1 - Real.exp (-x / δ) := sub_nonneg.mpr hexp_le
        have hsub_le : 1 - Real.exp (-x / δ) ≤ 1 := by linarith
        have hψ_abs : |ψ δ x| ≤ |a| * δ := by
          dsimp [ψ]
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos hδ, abs_of_nonneg hsub_nn]
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hsub_le (mul_nonneg (abs_nonneg a) hδ.le)
        have hφ_abs : |φ x| ≤ 1 / Real.sin t := by
          dsimp [φ]; rw [abs_div, abs_of_pos hsin_pos]
          exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hsin_pos.le
        rw [Real.norm_eq_abs, show (h δ x) ^ 2 - (φ x) ^ 2 = ψ δ x * (2 * φ x + ψ δ x) by
          dsimp [h, φ, ψ]; ring, abs_mul]
        have htri := abs_add_le (2 * φ x) (ψ δ x)
        rw [abs_mul, abs_of_pos (two_pos (α := ℝ))] at htri
        have hsum_le : |2 * φ x + ψ δ x| ≤ 2 / Real.sin t + |a| * δ := by
          have h2 : 2 * |φ x| ≤ 2 / Real.sin t := by
            have := mul_le_mul_of_nonneg_left hφ_abs two_pos.le
            linarith [show 2 * (1 / Real.sin t) = 2 / Real.sin t by ring]
          linarith
        exact mul_le_mul hψ_abs hsum_le (abs_nonneg _) (mul_nonneg (abs_nonneg a) hδ.le)
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound_pt
    have hsum := hdiff_lim.add (tendsto_const_nhds (x := ∫ x in (0 : ℝ)..1, (φ x) ^ 2))
    rw [zero_add] at hsum
    exact hsum.congr fun δ ↦ by simp [φ]
  have hEh_lim :
      Tendsto (fun δ ↦ ∫ x in (0 : ℝ)..1, (h' δ x) ^ 2) (𝓝[>] 0) (𝓝 (sturmEnergyE t)) := by
    rw [← hφ_E]
    have hexp_int : ∀ c > (0 : ℝ),
        ∫ x in (0 : ℝ)..1, Real.exp (-c * x) = (1 - Real.exp (-c)) / c := fun c hc ↦ by
      let G : ℝ → ℝ := fun x ↦ -Real.exp (-c * x) / c
      have hdG : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt G (Real.exp (-c * x)) x := fun x _ ↦ by
        have hlin : HasDerivAt (fun y : ℝ ↦ -c * y) (-c) x := by
          simpa using (hasDerivAt_id' x).const_mul (-c)
        convert (hlin.exp.neg).div_const c using 1
        field_simp [hc.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdG
        ((by fun_prop : Continuous (fun x ↦ Real.exp (-c * x))).intervalIntegrable 0 1)]
      dsimp [G]; rw [mul_one, mul_zero, Real.exp_zero]; ring
    have hdiff_lim :
        Tendsto (fun δ ↦ (∫ x in (0 : ℝ)..1, (h' δ x) ^ 2) - ∫ x in (0 : ℝ)..1, (φ' x) ^ 2)
          (𝓝[>] 0) (𝓝 0) := by
      have hmaj :
          Tendsto (fun δ : ℝ ↦ (2 * |a| * (t / Real.sin t) + a ^ 2 / 2) * δ) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun δ : ℝ ↦ (2 * |a| * (t / Real.sin t) + a ^ 2 / 2) * δ) := by
          fun_prop
        simpa using (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hint_h' : IntervalIntegrable (fun x ↦ (h' δ x) ^ 2) volume 0 1 :=
        (by dsimp [h']; fun_prop : Continuous (fun x ↦ (h' δ x) ^ 2)).intervalIntegrable 0 1
      have hint_φ' : IntervalIntegrable (fun x ↦ (φ' x) ^ 2) volume 0 1 :=
        (by dsimp [φ']; fun_prop : Continuous (fun x ↦ (φ' x) ^ 2)).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_sub hint_h' hint_φ']
      have hint_e1 : IntervalIntegrable (fun x ↦ Real.exp (-(1 / δ) * x)) volume 0 1 :=
        (by fun_prop : Continuous (fun x ↦ Real.exp (-(1 / δ) * x))).intervalIntegrable 0 1
      have hint_e2 : IntervalIntegrable (fun x ↦ Real.exp (-(2 / δ) * x)) volume 0 1 :=
        (by fun_prop : Continuous (fun x ↦ Real.exp (-(2 / δ) * x))).intervalIntegrable 0 1
      have hpt : ∀ᵐ x ∂volume, x ∈ Ioc (0 : ℝ) 1 →
          ‖(h' δ x) ^ 2 - (φ' x) ^ 2‖ ≤
            2 * |a| * (t / Real.sin t) * Real.exp (-(1 / δ) * x) +
              a ^ 2 * Real.exp (-(2 / δ) * x) := Eventually.of_forall fun x _ ↦ by
        have hφ'_abs : |φ' x| ≤ t / Real.sin t := by
          dsimp [φ']; rw [abs_div, abs_mul, abs_of_pos ht.1, abs_of_pos hsin_pos]
          exact div_le_div_of_nonneg_right
            (mul_le_of_le_one_right ht.1.le (Real.abs_cos_le_one (t * x))) hsin_pos.le
        have hid :
            (h' δ x) ^ 2 - (φ' x) ^ 2 =
              -2 * a * φ' x * Real.exp (-(1 / δ) * x) + a ^ 2 * Real.exp (-(2 / δ) * x) := by
          dsimp [h', φ']
          have he1 : -x / δ = -(1 / δ) * x := by ring
          have he2 : (Real.exp (-(1 / δ) * x)) ^ 2 = Real.exp (-(2 / δ) * x) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [he1]; linear_combination a ^ 2 * he2
        rw [Real.norm_eq_abs, hid]
        have htri := abs_add_le (-2 * a * φ' x * Real.exp (-(1 / δ) * x))
          (a ^ 2 * Real.exp (-(2 / δ) * x))
        have ht1 :
            |-2 * a * φ' x * Real.exp (-(1 / δ) * x)| ≤
              2 * |a| * (t / Real.sin t) * Real.exp (-(1 / δ) * x) := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (two_pos (α := ℝ)),
            abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hφ'_abs (mul_nonneg two_pos.le (abs_nonneg a)))
            (Real.exp_pos _).le
        have ht2 : |a ^ 2 * Real.exp (-(2 / δ) * x)| = a ^ 2 * Real.exp (-(2 / δ) * x) :=
          abs_of_nonneg (mul_nonneg (sq_nonneg a) (Real.exp_pos _).le)
        linarith
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        hpt ((hint_e1.const_mul _).add (hint_e2.const_mul _))
      rw [intervalIntegral.integral_add (hint_e1.const_mul _) (hint_e2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hexp_int (1 / δ) (by positivity), hexp_int (2 / δ) (by positivity)] at hnorm_le
      have he1_le : (1 - Real.exp (-(1 / δ))) / (1 / δ) ≤ δ := by
        rw [show (1 - Real.exp (-(1 / δ))) / (1 / δ) = (1 - Real.exp (-(1 / δ))) * δ by
          field_simp [hδ.ne']]
        nlinarith [Real.exp_pos (-(1 / δ))]
      have he2_le : (1 - Real.exp (-(2 / δ))) / (2 / δ) ≤ δ / 2 := by
        rw [show (1 - Real.exp (-(2 / δ))) / (2 / δ) = (1 - Real.exp (-(2 / δ))) * (δ / 2) by
          field_simp [hδ.ne']]
        nlinarith [Real.exp_pos (-(2 / δ))]
      have hc1_nn : 0 ≤ 2 * |a| * (t / Real.sin t) :=
        mul_nonneg (mul_nonneg two_pos.le (abs_nonneg a)) (div_nonneg ht.1.le hsin_pos.le)
      nlinarith [sq_nonneg a]
    have hsum := hdiff_lim.add (tendsto_const_nhds (x := ∫ x in (0 : ℝ)..1, (φ' x) ^ 2))
    rw [zero_add] at hsum
    exact hsum.congr fun δ ↦ by simp [φ']
  exact ⟨hh_deriv, hh1_lim, hSh_lim, hEh_lim⟩

/-- **Smooth boundary-layer approximation**: for every $\varepsilon > 0$, there exists a smooth
function $f \in C^\infty(\mathbb{R})$ such that $f(0) = 0$, $f(1) = 1$,
$\int_0^1 f'(x)^2\,dx < f'(0)^2$, $\int_0^1 f(x)^2\,dx < \frac{1}{2}$, and
$$f'(0)^2\left(1 - \int_0^1 f(x)^2\,dx\right) < \frac{\pi^2}{16} + \varepsilon.$$ -/
theorem exists_smooth_boundary_layer {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ f 0 = 0 ∧ f 1 = 1 ∧
      (∫ x in (0 : ℝ)..1, (derivWithin f (Icc 0 1) x) ^ 2) <
        (derivWithin f (Icc 0 1) 0) ^ 2 ∧
      (∫ x in (0 : ℝ)..1, (f x) ^ 2) < 1 / 2 ∧
      (derivWithin f (Icc 0 1) 0) ^ 2 * (1 - ∫ x in (0 : ℝ)..1, (f x) ^ 2) <
        Real.pi ^ 2 / 16 + ε := by
  have hP_cont :
      ContinuousOn (fun t ↦ sturmEnergyE t * (1 - sturmMassS t)) (Ioc 0 (Real.pi / 2)) :=
    continuousOn_sturmEnergyE.mul (continuousOn_const.sub continuousOn_sturmMassS)
  have hP_end :
      sturmEnergyE (Real.pi / 2) * (1 - sturmMassS (Real.pi / 2)) = Real.pi ^ 2 / 16 := by
    rw [sturmEnergyE_pi_div_two, sturmMassS_pi_div_two]; ring
  obtain ⟨γ, hγ_pos, hγ⟩ :=
    Metric.continuousWithinAt_iff.mp (hP_cont (Real.pi / 2) ⟨by positivity, le_rfl⟩) (ε / 3)
      (by positivity)
  set m : ℝ := min (γ / 2) (Real.pi / 4)
  have hm_pos : 0 < m := lt_min (half_pos hγ_pos) (by positivity)
  have hm_le : m ≤ Real.pi / 4 := min_le_right _ _
  set t : ℝ := Real.pi / 2 - m with ht_def
  have ht0 : 0 < t := by linarith [Real.pi_pos]
  have htpi : t < Real.pi / 2 := by linarith
  have ht_dist : dist t (Real.pi / 2) < γ := by
    rw [Real.dist_eq, show t - Real.pi / 2 = -m by linarith, abs_neg, abs_of_pos hm_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hγ_pos)
  have hPt_lt : sturmEnergyE t * (1 - sturmMassS t) < Real.pi ^ 2 / 16 + ε / 3 := by
    have hdistP := hγ ⟨ht0, htpi.le⟩ ht_dist
    rw [hP_end, Real.dist_eq] at hdistP
    linarith [(abs_lt.mp hdistP).2]
  have hSt_lt : sturmMassS t < 1 / 2 := sturmMassS_lt_half ht0 htpi
  have h1St_pos : 0 < 1 - sturmMassS t := by linarith
  have hsin_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have hEt_pos : 0 < sturmEnergyE t := by
    rw [sturmEnergyE_def]
    have hs2t : 0 < Real.sin (2 * t) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    positivity
  set η : ℝ := min (ε / (3 * (1 - sturmMassS t))) 1
  have hη_pos : 0 < η := lt_min (div_pos hε (by positivity)) one_pos
  set r₀ : ℝ := Real.sqrt (sturmEnergyE t + η)
  have hr₀_sq : r₀ ^ 2 = sturmEnergyE t + η := Real.sq_sqrt (by positivity)
  have hr₀_prod : r₀ ^ 2 * (1 - sturmMassS t) < Real.pi ^ 2 / 16 + 2 * ε / 3 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (ε / (3 * (1 - sturmMassS t))) 1)
      h1St_pos.le
    have heq : ε / (3 * (1 - sturmMassS t)) * (1 - sturmMassS t) = ε / 3 := by
      field_simp [h1St_pos.ne']
    rw [hr₀_sq]; linarith
  obtain ⟨hh_deriv, hh1_lim, hSh_lim, hEh_lim⟩ :=
    boundaryLayer_raw_limits (t := t) (r₀ := r₀) ⟨ht0, htpi⟩
  let a : ℝ := t / Real.sin t - r₀
  let h : ℝ → ℝ → ℝ :=
    fun δ x ↦ Real.sin (t * x) / Real.sin t - a * δ * (1 - Real.exp (-x / δ))
  let h' : ℝ → ℝ → ℝ := fun δ x ↦ t * Real.cos (t * x) / Real.sin t - a * Real.exp (-x / δ)
  have hh1_sq_lim : Tendsto (fun δ ↦ (h δ 1) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa [h, a] using hh1_lim.pow 2
  have hSf_lim :
      Tendsto (fun δ ↦ (∫ x in (0 : ℝ)..1, (h δ x) ^ 2) / (h δ 1) ^ 2)
        (𝓝[>] 0) (𝓝 (sturmMassS t)) := by
    have hdiv := Tendsto.div hSh_lim hh1_sq_lim one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun δ ↦ by dsimp [h, a]
  have hEf_lim :
      Tendsto (fun δ ↦ (∫ x in (0 : ℝ)..1, (h' δ x) ^ 2) / (h δ 1) ^ 2)
        (𝓝[>] 0) (𝓝 (sturmEnergyE t)) := by
    have hdiv := Tendsto.div hEh_lim hh1_sq_lim one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun δ ↦ by dsimp [h, h', a]
  have hrf_lim : Tendsto (fun δ ↦ r₀ ^ 2 / (h δ 1) ^ 2) (𝓝[>] 0) (𝓝 (r₀ ^ 2)) := by
    have hdiv := (tendsto_const_nhds (x := r₀ ^ 2)).div hh1_sq_lim one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have hev1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < h δ 1 := (tendsto_order.mp hh1_lim).1 0 one_pos
  have hev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∫ x in (0 : ℝ)..1, (h' δ x) ^ 2) / (h δ 1) ^ 2 < r₀ ^ 2 / (h δ 1) ^ 2 := by
    filter_upwards [(tendsto_order.mp (hrf_lim.sub hEf_lim)).1 0 (by rw [hr₀_sq]; linarith)]
      with δ hlt
    exact sub_pos.mp hlt
  have hev3 := (tendsto_order.mp hSf_lim).2 (1 / 2) hSt_lt
  have hev4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      r₀ ^ 2 / h δ 1 ^ 2 * (1 - (∫ x in (0 : ℝ)..1, h δ x ^ 2) / h δ 1 ^ 2) <
        Real.pi ^ 2 / 16 + ε :=
    (tendsto_order.mp (hrf_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hSf_lim))).2
      (Real.pi ^ 2 / 16 + ε) (by linarith)
  have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ 0 < h δ 1 ∧
        (∫ x in (0 : ℝ)..1, (h' δ x) ^ 2) / (h δ 1) ^ 2 < r₀ ^ 2 / (h δ 1) ^ 2 ∧
        (∫ x in (0 : ℝ)..1, (h δ x) ^ 2) / (h δ 1) ^ 2 < 1 / 2 ∧
        r₀ ^ 2 / h δ 1 ^ 2 * (1 - (∫ x in (0 : ℝ)..1, h δ x ^ 2) / h δ 1 ^ 2) <
          Real.pi ^ 2 / 16 + ε := by
    filter_upwards [self_mem_nhdsWithin, hev1, hev2, hev3, hev4] with δ h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨δ, hδ_pos, hh1_pos, hE_lt, hS_lt, hprod_lt⟩ := hev.exists
  let f : ℝ → ℝ := fun x ↦ h δ x / h δ 1
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := by dsimp [f, h]; fun_prop
  have hf_deriv : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin f (Icc 0 1) x = h' δ x / h δ 1 := fun x hx ↦
    ((hh_deriv δ hδ_pos x).div_const (h δ 1)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  have hf0_deriv : derivWithin f (Icc 0 1) 0 = r₀ / h δ 1 := by
    rw [hf_deriv 0 (left_mem_Icc.mpr zero_le_one)]
    dsimp [h', a]
    rw [mul_zero, Real.cos_zero, mul_one, neg_zero, zero_div, Real.exp_zero, mul_one]; ring
  have hf_S :
      (∫ x in (0 : ℝ)..1, (f x) ^ 2) = (∫ x in (0 : ℝ)..1, (h δ x) ^ 2) / (h δ 1) ^ 2 := by
    rw [show (fun x ↦ (f x) ^ 2) = fun x ↦ ((h δ 1) ^ 2)⁻¹ * (h δ x) ^ 2 from
      funext fun x ↦ by dsimp [f]; rw [div_pow, inv_mul_eq_div],
      intervalIntegral.integral_const_mul, inv_mul_eq_div]
  have hf_E :
      (∫ x in (0 : ℝ)..1, (derivWithin f (Icc 0 1) x) ^ 2) =
        (∫ x in (0 : ℝ)..1, (h' δ x) ^ 2) / (h δ 1) ^ 2 := by
    have hcongr :
        (∫ x in (0 : ℝ)..1, (derivWithin f (Icc 0 1) x) ^ 2) =
          ∫ x in (0 : ℝ)..1, ((h δ 1) ^ 2)⁻¹ * (h' δ x) ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        rw [hf_deriv x hx, div_pow, inv_mul_eq_div]
    rw [hcongr, intervalIntegral.integral_const_mul, inv_mul_eq_div]
  refine ⟨f, hf_smooth, by simp [f, h], div_self hh1_pos.ne', ?_, ?_, ?_⟩
  · rwa [hf_E, hf0_deriv, div_pow]
  · rwa [hf_S]
  · rwa [hf0_deriv, div_pow, hf_S]

/-- **$C^2[0, 1]$ boundary-layer approximation**: for every $\varepsilon > 0$, there exists
$f \in C^2[0, 1]$ such that $f(0) = 0$, $f(1) = 1$, $\int_0^1 f'(x)^2\,dx < f'(0)^2$,
$\int_0^1 f(x)^2\,dx < \frac{1}{2}$, and
$$f'(0)^2\left(1 - \int_0^1 f(x)^2\,dx\right) < \frac{\pi^2}{16} + \varepsilon.$$ -/
theorem exists_c2_boundary_layer {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1 ∧
      (∫ x in (0 : ℝ)..1, (derivWithin f (Icc 0 1) x) ^ 2) <
        (derivWithin f (Icc 0 1) 0) ^ 2 ∧
      (∫ x in (0 : ℝ)..1, (f x) ^ 2) < 1 / 2 ∧
      (derivWithin f (Icc 0 1) 0) ^ 2 * (1 - ∫ x in (0 : ℝ)..1, (f x) ^ 2) <
        Real.pi ^ 2 / 16 + ε := by
  obtain ⟨f, hf, hf0, hf1, hE, hS, hprod⟩ := exists_smooth_boundary_layer hε
  exact ⟨f, (hf.of_le (by simp)).contDiffOn, hf0, hf1, hE, hS, hprod⟩

/-- Smooth boundary-layer recovery in scale-ratio form: for every $\delta_1 > 0$, there exists a
smooth function $f \in C^\infty(\mathbb{R})$ with $f(0) = 0$, $f(1) = 1$,
$\int_0^1 f'(x)^2\,dx < f'(0)^2$, and
$$\frac{4}{\pi^2} - \delta_1 <
  \frac{\mathrm{scaleOptValue}\bigl(\int_0^1 f(x)^2\,dx\bigr)}{f'(0)^2}.$$ -/
theorem exists_smooth_scaleOptValue_div_sq_gt {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ f 0 = 0 ∧ f 1 = 1 ∧
      (∫ x in (0 : ℝ)..1, (derivWithin f (Icc 0 1) x) ^ 2) <
        (derivWithin f (Icc 0 1) 0) ^ 2 ∧
      4 / Real.pi ^ 2 - δ₁ <
        scaleOptValue (∫ x in (0 : ℝ)..1, (f x) ^ 2) / (derivWithin f (Icc 0 1) 0) ^ 2 := by
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  set d : ℝ := min (δ₁ / 2) (2 / Real.pi ^ 2)
  have hd_pos : 0 < d := lt_min (half_pos hδ₁) (by positivity)
  have hd_lt : d < 4 / Real.pi ^ 2 :=
    lt_of_le_of_lt (min_le_right _ _) (div_lt_div_of_pos_right (by norm_num) hpi2_pos)
  have hden_pos : 0 < 4 * (4 / Real.pi ^ 2 - d) := by linarith
  set ε : ℝ := 1 / (4 * (4 / Real.pi ^ 2 - d)) - Real.pi ^ 2 / 16 with hε_def
  have hε_pos : 0 < ε := by
    rw [hε_def, sub_pos, lt_div_iff₀ hden_pos]
    have hprod : Real.pi ^ 2 / 16 * (4 * (4 / Real.pi ^ 2)) = 1 := by
      field_simp [hpi2_pos.ne']; ring
    have hpos : 0 < Real.pi ^ 2 / 4 * d := by positivity
    linarith
  obtain ⟨f, hf, hf0, hf1, hE, hS, hprod⟩ := exists_smooth_boundary_layer hε_pos
  refine ⟨f, hf, hf0, hf1, hE, ?_⟩
  rw [scaleOptValue_of_le hS.le]
  set S : ℝ := ∫ x in (0 : ℝ)..1, (f x) ^ 2
  set r : ℝ := derivWithin f (Icc 0 1) 0
  have hr2_pos : 0 < r ^ 2 :=
    lt_of_le_of_lt (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _) hE
  have h1S_pos : 0 < 1 - S := by linarith
  have hprod_eq : Real.pi ^ 2 / 16 + ε = 1 / (4 * (4 / Real.pi ^ 2 - d)) := by rw [hε_def]; ring
  rw [hprod_eq] at hprod
  have h4r1S_pos : 0 < 4 * r ^ 2 * (1 - S) := by positivity
  have hmul_lt : 4 * r ^ 2 * (1 - S) < 1 / (4 / Real.pi ^ 2 - d) := by
    have h4 := mul_lt_mul_of_pos_left hprod four_pos
    have hrhs : 4 * (1 / (4 * (4 / Real.pi ^ 2 - d))) = 1 / (4 / Real.pi ^ 2 - d) := by
      field_simp [(show 4 / Real.pi ^ 2 - d ≠ 0 by linarith)]
    linarith
  have hratio_gt : 4 / Real.pi ^ 2 - d < 1 / (4 * r ^ 2 * (1 - S)) := by
    rw [lt_div_iff₀ h4r1S_pos]
    rwa [lt_div_iff₀ (by linarith : 0 < 4 / Real.pi ^ 2 - d), mul_comm] at hmul_lt
  rw [show 1 / (4 * (1 - S)) / r ^ 2 = 1 / (4 * r ^ 2 * (1 - S)) by
    field_simp [hr2_pos.ne', h1S_pos.ne']]
  linarith [min_le_left (δ₁ / 2) (2 / Real.pi ^ 2)]

/-- $C^2[0, 1]$ boundary-layer recovery in scale-ratio form: for every $\delta_1 > 0$, there exists
$f \in C^2[0, 1]$ with $f(0) = 0$, $f(1) = 1$, $\int_0^1 f'(x)^2\,dx < f'(0)^2$, and
$$\frac{4}{\pi^2} - \delta_1 <
  \frac{\mathrm{scaleOptValue}\bigl(\int_0^1 f(x)^2\,dx\bigr)}{f'(0)^2}.$$ -/
theorem exists_c2_scaleOptValue_div_sq_gt {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1 ∧
      (∫ x in (0 : ℝ)..1, (derivWithin f (Icc 0 1) x) ^ 2) <
        (derivWithin f (Icc 0 1) 0) ^ 2 ∧
      4 / Real.pi ^ 2 - δ₁ <
        scaleOptValue (∫ x in (0 : ℝ)..1, (f x) ^ 2) / (derivWithin f (Icc 0 1) 0) ^ 2 := by
  obtain ⟨f, hf, hf0, hf1, hE, hgt⟩ := exists_smooth_scaleOptValue_div_sq_gt hδ₁
  exact ⟨f, (hf.of_le (by simp)).contDiffOn, hf0, hf1, hE, hgt⟩

end Papers.arxiv_2609_35548

end
