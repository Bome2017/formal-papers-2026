module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, "Concavity of Tsallis Entropy
   and Tsallis Entropy Power along Heat Flow", arXiv:2601.12944 (v3),
   https://arxiv.org/abs/2601.12944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12944.TimeDerivatives

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Dirichlet Energy Evolution and Second-Order Temporal Derivative

Mixed spatial-temporal differentiation of the heat flow and transformed density
$u_t = \phi_t^{1/(1+\delta)}$, justification of differentiation under the integral sign for the
Dirichlet energy $\frac{1}{2}\int_E \|\nabla u_t\|^2\,dx$, and the resulting
second-order temporal derivative of $\int_E u_t^2\,dx$ from Section 4 of Lukang Sun, *Concavity
of Tsallis Entropy and Tsallis Entropy Power along Heat
Flow* (`arXiv:2601.12944v3`), proved under standard Lean axioms, both for $\delta \in (-1, 1]$ and
for general $\delta > -1$ under doubled-time $L^2$ integrability:
- $\frac{d}{dt}\frac{1}{2}\int_E \|\nabla u_t\|^2\,dx = -\int_E (\Delta u_t)^2\,dx -
  \delta\int_E \Delta u_t \frac{\|\nabla u_t\|^2}{u_t}\,dx$
  (`hasDerivAt_half_integral_norm_grad_sq_transformedDensity`,
  `hasDerivAt_half_integral_norm_grad_sq_transformedDensity_of_integrable`);
- $\frac{d^2}{dt^2}\int_E u_t^2\,dx = 4(1 - \delta)\left(\int_E (\Delta u_t)^2\,dx +
  \delta\int_E \Delta u_t \frac{\|\nabla u_t\|^2}{u_t}\,dx\right)$
  (`hasDerivAt_deriv_integral_sq_transformedDensity`,
  `hasDerivAt_deriv_integral_sq_transformedDensity_of_integrable`).

## Main declarations

- `hasDerivAt_half_integral_norm_grad_sq_transformedDensity`,
  `hasDerivAt_half_integral_norm_grad_sq_transformedDensity_of_integrable`.
- `hasDerivAt_deriv_integral_sq_transformedDensity`,
  `hasDerivAt_deriv_integral_sq_transformedDensity_of_integrable`.

## Source correspondence

- `mm.tex`, Section 4:
  - Equation `\eqref{eq:51}`:
    `hasDerivAt_half_integral_norm_grad_sq_transformedDensity_of_integrable` and the $\delta \le 1$
    specialization `hasDerivAt_half_integral_norm_grad_sq_transformedDensity`.
  - Second-order derivative of $\int u_t^2\,dx$:
    `hasDerivAt_deriv_integral_sq_transformedDensity_of_integrable` and the $\delta \le 1$
    specialization `hasDerivAt_deriv_integral_sq_transformedDensity`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section DirichletEnergyEvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma fderiv_heatKernel_apply {s : ℝ} (hs : 0 < s) (z v : E) :
    fderiv ℝ (heatKernel s : E → ℝ) z v = heatKernel s z * (-⟪z, v⟫_ℝ / (2 * s)) := by
  set c : ℝ := (4 * π * s) ^ (-(finrank ℝ E : ℝ) / 2)
  have hinner : HasFDerivAt (fun y : E ↦ ⟪y, y⟫_ℝ) ((2 : ℝ) • innerSL ℝ z) z := by
    refine ((hasFDerivAt_id z).inner (𝕜 := ℝ) (hasFDerivAt_id z)).congr_fderiv ?_
    ext w
    simp [smul_eq_mul, real_inner_comm w z]
    ring
  have hquad : HasFDerivAt (fun y : E ↦ -‖y‖ ^ 2 / (4 * s))
      ((-(1 / (2 * s))) • innerSL ℝ z) z := by
    have heq : (fun y : E ↦ -‖y‖ ^ 2 / (4 * s)) = fun y : E ↦ (-(1 / (4 * s))) * ⟪y, y⟫_ℝ := by
      ext y
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [heq]
    convert hinner.const_mul (-(1 / (4 * s))) using 1
    ext w
    simp only [smul_apply, smul_eq_mul]
    field_simp [hs.ne']
    ring
  have hexp := ((Real.hasDerivAt_exp (-‖z‖ ^ 2 / (4 * s))).comp_hasFDerivAt z hquad).const_mul c
  have hK : (heatKernel s : E → ℝ) =
      fun y : E ↦ c * (Real.exp ∘ fun w : E ↦ -‖w‖ ^ 2 / (4 * s)) y :=
    funext fun y ↦ heatKernel_apply s y
  rw [hK, hexp.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, Function.comp_apply]
  change (c * (Real.exp (-‖z‖ ^ 2 / (4 * s)) * (-(1 / (2 * s)) * ⟪z, v⟫_ℝ))) =
    (c * (Real.exp ∘ fun w : E ↦ -‖w‖ ^ 2 / (4 * s)) z) * (-⟪z, v⟫_ℝ / (2 * s))
  dsimp only [Function.comp_apply]
  field_simp [hs.ne']

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hasDerivAt_fderiv_heatKernel {t : ℝ} (ht : 0 < t) (z v : E) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ (heatKernel s : E → ℝ) z v)
      (fderiv ℝ (Δ (heatKernel t : E → ℝ)) z v) t := by
  have hev : (fun s : ℝ ↦ fderiv ℝ (heatKernel s : E → ℝ) z v) =ᶠ[𝓝 t]
      fun s : ℝ ↦ heatKernel s z * (-⟪z, v⟫_ℝ / (2 * s)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact fderiv_heatKernel_apply hs z v
  have hrat : HasDerivAt (fun s : ℝ ↦ -⟪z, v⟫_ℝ / (2 * s)) (⟪z, v⟫_ℝ / (2 * t ^ 2)) t := by
    have heq : (fun s : ℝ ↦ -⟪z, v⟫_ℝ / (2 * s)) = fun s : ℝ ↦ (-⟪z, v⟫_ℝ / 2) * s⁻¹ := by
      ext s
      ring
    rw [heq]
    refine ((hasDerivAt_inv ht.ne').const_mul (-⟪z, v⟫_ℝ / 2)).congr_deriv ?_
    field_simp [ht.ne']
  have hd_s := ((hasDerivAt_heatKernel ht z).mul hrat).congr_of_eventuallyEq hev
  set d := (finrank ℝ E : ℝ)
  have hinner : HasFDerivAt (fun y : E ↦ ⟪y, y⟫_ℝ) ((2 : ℝ) • innerSL ℝ z) z := by
    refine ((hasFDerivAt_id z).inner (𝕜 := ℝ) (hasFDerivAt_id z)).congr_fderiv ?_
    ext w
    simp [smul_eq_mul, real_inner_comm w z]
    ring
  have hpoly : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 / (4 * t ^ 2) - d / (2 * t))
      ((1 / (2 * t ^ 2)) • innerSL ℝ z) z := by
    have heq : (fun y : E ↦ ‖y‖ ^ 2 / (4 * t ^ 2) - d / (2 * t)) =
        fun y : E ↦ (1 / (4 * t ^ 2)) * ⟪y, y⟫_ℝ - d / (2 * t) := by
      ext y
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [heq]
    refine ((hinner.const_mul (1 / (4 * t ^ 2))).sub_const (d / (2 * t))).congr_fderiv ?_
    ext w
    simp only [smul_apply, smul_eq_mul]
    field_simp [ht.ne']
    ring
  have hK_fd : HasFDerivAt (heatKernel t : E → ℝ) (fderiv ℝ (heatKernel t : E → ℝ) z) z :=
    ((contDiff_heatKernel t (k := 1)).differentiable one_ne_zero z).hasFDerivAt
  have hlap_eq : Δ (heatKernel t : E → ℝ) =
      fun y : E ↦ (‖y‖ ^ 2 / (4 * t ^ 2) - d / (2 * t)) * heatKernel t y :=
    funext fun y ↦ laplacian_heatKernel t y
  have hlap_fd := (hpoly.mul hK_fd).fderiv
  rw [hlap_eq]
  refine hd_s.congr_deriv ?_
  change Δ (heatKernel t : E → ℝ) z * (-⟪z, v⟫_ℝ / (2 * t)) +
      heatKernel t z * (⟪z, v⟫_ℝ / (2 * t ^ 2)) =
    fderiv ℝ ((fun y : E ↦ ‖y‖ ^ 2 / (4 * t ^ 2) - d / (2 * t)) * heatKernel t) z v
  rw [hlap_fd]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    fderiv_heatKernel_apply ht z v, laplacian_heatKernel]
  dsimp only [d]
  field_simp [ht.ne']

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_abs_fderiv_laplacian_heatKernel_loc_le {t : ℝ} (ht : 0 < t) :
    ∃ B > 0, ∀ s ∈ ball t (t / 2), ∀ z v : E,
      |fderiv ℝ (Δ (heatKernel s : E → ℝ)) z v| ≤ B * ‖v‖ := by
  obtain ⟨C₃, hC₃, hbd₃⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := E) 3
  set d := (finrank ℝ E : ℝ)
  set M := (4 * π * t) ^ (-d / 2)
  set b := stdOrthonormalBasis ℝ E
  refine ⟨d * C₃ * (t / 2) ^ (-(3 : ℝ) / 2) * M + 1, by positivity, fun s hs z v ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  have hs_lo : t / 2 < s := by linarith
  have hs_pos : 0 < s := by linarith
  have hK2s : heatKernel (2 * s) z ≤ M := by
    calc heatKernel (2 * s) z
        ≤ (4 * π * (2 * s)) ^ (-d / 2) := heatKernel_le (by positivity) z
      _ ≤ (4 * π * t) ^ (-d / 2) :=
          rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  have hsrpow : s ^ (-(3 : ℝ) / 2) ≤ (t / 2) ^ (-(3 : ℝ) / 2) :=
    rpow_le_rpow_of_nonpos (by positivity) hs_lo.le (by norm_num)
  have hcd3 : ContDiff ℝ 3 (heatKernel s : E → ℝ) := contDiff_heatKernel s
  have hd3_cd : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ)) :=
    hcd3.iteratedFDeriv_right (by norm_num)
  have hd3 : Differentiable ℝ (iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ)) :=
    hd3_cd.differentiable one_ne_zero
  have hlap_eq : Δ (heatKernel s : E → ℝ) =
      fun y : E ↦ ∑ j : Fin (finrank ℝ E),
        iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ) y ![b j, b j] := by
    ext y
    rw [laplacian_eq_traceL_iteratedFDeriv]
    simp [b]
  have hsum_fd : HasFDerivAt
      (fun y : E ↦ ∑ j : Fin (finrank ℝ E),
        iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ) y ![b j, b j])
      (∑ j : Fin (finrank ℝ E),
        fderiv ℝ (fun y : E ↦ iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ) y ![b j, b j]) z) z :=
    HasFDerivAt.fun_sum fun j _ ↦
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b j, b j]).differentiableAt.comp
        z (hd3 z)).hasFDerivAt
  rw [hlap_eq, hsum_fd.fderiv, sum_apply, ← Real.norm_eq_abs]
  have hterm : ∀ j : Fin (finrank ℝ E),
      ‖fderiv ℝ (fun y : E ↦ iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ) y ![b j, b j]) z v‖ ≤
        ‖iteratedFDeriv ℝ 3 (heatKernel s : E → ℝ) z‖ * ‖v‖ := by
    intro j
    have happ : (fun y : E ↦ iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ) y ![b j, b j]) =
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b j, b j]) ∘
          iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ) := rfl
    rw [happ, ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
      ![b j, b j]).hasFDerivAt.comp z (hd3 z).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
    have hle := (iteratedFDeriv ℝ 3 (heatKernel s : E → ℝ) z).le_opNorm ![v, b j, b j]
    rw [iteratedFDeriv_succ_apply_left] at hle
    have htail : Fin.tail (![v, b j, b j] : Fin 3 → E) = ![b j, b j] := by
      ext i
      fin_cases i <;> rfl
    have hhead : (![v, b j, b j] : Fin 3 → E) 0 = v := rfl
    rw [htail, hhead] at hle
    refine hle.trans ?_
    have hprod : (∏ k : Fin 3, ‖(![v, b j, b j] : Fin 3 → E) k‖) = ‖v‖ := by
      simp [Fin.prod_univ_three, b.norm_eq_one j]
    rw [hprod]
  have hK2s_nn : 0 ≤ heatKernel (2 * s) z := (heatKernel_pos (by positivity) z).le
  calc ‖∑ j : Fin (finrank ℝ E),
          fderiv ℝ (fun y : E ↦ iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ) y ![b j, b j]) z v‖
      ≤ ∑ j : Fin (finrank ℝ E),
          ‖fderiv ℝ (fun y : E ↦
            iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ) y ![b j, b j]) z v‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (finrank ℝ E), ‖iteratedFDeriv ℝ 3 (heatKernel s : E → ℝ) z‖ * ‖v‖ :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = d * ‖iteratedFDeriv ℝ 3 (heatKernel s : E → ℝ) z‖ * ‖v‖ := by simp [d, mul_assoc]
    _ ≤ d * (C₃ * s ^ (-(3 : ℝ) / 2) * heatKernel (2 * s) z) * ‖v‖ := by
        gcongr
        exact hbd₃ s hs_pos z
    _ ≤ d * (C₃ * (t / 2) ^ (-(3 : ℝ) / 2) * M) * ‖v‖ := by gcongr
    _ ≤ (d * C₃ * (t / 2) ^ (-(3 : ℝ) / 2) * M + 1) * ‖v‖ := by nlinarith [norm_nonneg v]

private lemma hasDerivAt_fderiv_heatFlow {φ₀ : E → ℝ} (hφ : Integrable φ₀ volume)
    {t : ℝ} (ht : 0 < t) (x v : E) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ (heatFlow φ₀ s) x v)
      (fderiv ℝ (Δ (heatFlow φ₀ t)) x v) t := by
  obtain ⟨B, hB_pos, hB⟩ := exists_abs_fderiv_laplacian_heatKernel_loc_le (E := E) ht
  have hball : ball t (t / 2) ∈ 𝓝 t := ball_mem_nhds t (half_pos ht)
  let F : ℝ → E → ℝ := fun s y ↦ fderiv ℝ (heatKernel s : E → ℝ) (x - y) v * φ₀ y
  let F' : ℝ → E → ℝ := fun s y ↦ fderiv ℝ (Δ (heatKernel s : E → ℝ)) (x - y) v * φ₀ y
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s ↦
      ((((contDiff_heatKernel s (k := 2)).continuous_fderiv (by norm_num)).clm_apply
        continuous_const).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hφ.aestronglyMeasurable
  obtain ⟨C₁, _, hC₁⟩ := exists_norm_iteratedFDeriv_heatKernel_le_const (E := E) ht 1
  have hint0 : Integrable (F t) volume := by
    refine Integrable.mono' (hφ.norm.const_mul (C₁ * ‖v‖)) ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact ((((contDiff_heatKernel t (k := 2)).continuous_fderiv (by norm_num)).clm_apply
        continuous_const).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hφ.aestronglyMeasurable
    · dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (φ₀ y))
      calc |fderiv ℝ (heatKernel t : E → ℝ) (x - y) v|
          ≤ ‖fderiv ℝ (heatKernel t : E → ℝ) (x - y)‖ * ‖v‖ :=
            (fderiv ℝ (heatKernel t : E → ℝ) (x - y)).le_opNorm v
        _ ≤ C₁ * ‖v‖ := by
            have h1 := hC₁ (x - y)
            rw [norm_iteratedFDeriv_one] at h1
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
  have hcd_lap_t : ContDiff ℝ 2 (Δ (heatKernel t : E → ℝ)) := by
    set b := stdOrthonormalBasis ℝ E
    have heq : Δ (heatKernel t : E → ℝ) =
        fun z : E ↦ ∑ j : Fin (finrank ℝ E),
          iteratedFDeriv ℝ 2 (heatKernel t : E → ℝ) z ![b j, b j] := by
      ext z
      rw [laplacian_eq_traceL_iteratedFDeriv]
      simp [b]
    rw [heq]
    exact ContDiff.sum fun j _ ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b j, b j]).contDiff.comp
        ((contDiff_heatKernel t (k := 4)).iteratedFDeriv_right (m := 2) (by norm_num) :
          ContDiff ℝ 2 _)
  have hmeas' : AEStronglyMeasurable (F' t) volume :=
    (((hcd_lap_t.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hφ.aestronglyMeasurable
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    hball hmeas hint0 hmeas'
    (Eventually.of_forall fun y s hs ↦ by
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB s hs (x - y) v) (abs_nonneg (φ₀ y)))
    ((hφ.norm.const_mul (B * ‖v‖)).congr (Eventually.of_forall fun y ↦ by
      simp [mul_comm]))
    (Eventually.of_forall fun y s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hs_pos : 0 < s := by linarith
      exact (hasDerivAt_fderiv_heatKernel hs_pos (x - y) v).mul_const (φ₀ y))).2
  have heq_fn : ∀ᶠ s in 𝓝 t, fderiv ℝ (heatFlow φ₀ s) x v = ∫ y : E, F s y := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [fderiv_heatFlow hφ hs x]
    obtain ⟨Cs, _, hCs⟩ := exists_norm_iteratedFDeriv_heatKernel_le_const (E := E) hs 1
    have hint_s : Integrable
        (fun y : E ↦ φ₀ y • fderiv ℝ (heatKernel s : E → ℝ) (x - y)) volume := by
      refine Integrable.mono' (hφ.norm.const_mul Cs) ?_ (Eventually.of_forall fun y ↦ ?_)
      · exact hφ.aestronglyMeasurable.smul
          (((contDiff_heatKernel s (k := 2)).continuous_fderiv (by norm_num)).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable
      · rw [norm_smul, Real.norm_eq_abs, mul_comm]
        have h1 := hCs (x - y)
        rw [norm_iteratedFDeriv_one] at h1
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    rw [ContinuousLinearMap.integral_apply hint_s v]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp [F, smul_eq_mul, mul_comm]
  have hlap_t : Δ (heatFlow φ₀ t) =
      fun z : E ↦ ∫ y : E, φ₀ y * Δ (heatKernel t : E → ℝ) (z - y) := by
    ext z
    rw [laplacian_heatFlow hφ ht z]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ mul_comm _ _)
  obtain ⟨C₂, _, hC₂⟩ := exists_norm_iteratedFDeriv_heatKernel_le_const (E := E) ht 2
  have hB_t : ∀ z : E, |Δ (heatKernel t : E → ℝ) z| ≤ (finrank ℝ E : ℝ) * C₂ := by
    intro z
    set b := stdOrthonormalBasis ℝ E
    rw [← Real.norm_eq_abs, laplacian_eq_traceL_iteratedFDeriv]
    simp only [sum_apply, ContinuousMultilinearMap.apply_apply]
    calc ‖∑ j : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 (heatKernel t : E → ℝ) z ![b j, b j]‖
        ≤ ∑ j : Fin (finrank ℝ E),
            ‖iteratedFDeriv ℝ 2 (heatKernel t : E → ℝ) z ![b j, b j]‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin (finrank ℝ E), C₂ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine ((iteratedFDeriv ℝ 2 (heatKernel t : E → ℝ) z).le_opNorm _).trans ?_
          have hprod : (∏ k : Fin 2, ‖(![b j, b j] : Fin 2 → E) k‖) = 1 := by
            simp [Fin.prod_univ_two, b.norm_eq_one j]
          rw [hprod, mul_one]
          exact hC₂ z
      _ = (finrank ℝ E : ℝ) * C₂ := by simp
  have hint_rhs : fderiv ℝ (Δ (heatFlow φ₀ t)) x v = ∫ y : E, F' t y := by
    let G_lap : E → E → ℝ := fun z y ↦ φ₀ y * Δ (heatKernel t : E → ℝ) (z - y)
    let G_lap' : E → E → E →L[ℝ] ℝ := fun z y ↦ φ₀ y • fderiv ℝ (Δ (heatKernel t : E → ℝ)) (z - y)
    have hm : ∀ z : E, AEStronglyMeasurable (G_lap z) volume := fun z ↦
      hφ.aestronglyMeasurable.mul
        (hcd_lap_t.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hi0 : Integrable (G_lap x) volume := by
      refine Integrable.mono' (hφ.norm.const_mul ((finrank ℝ E : ℝ) * C₂)) (hm x)
        (Eventually.of_forall fun y ↦ ?_)
      dsimp only [G_lap]
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB_t _) (abs_nonneg _)
    have hm' : AEStronglyMeasurable (G_lap' x) volume :=
      hφ.aestronglyMeasurable.smul
        ((hcd_lap_t.continuous_fderiv (by norm_num)).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
    have ht_ball : t ∈ ball t (t / 2) := Metric.mem_ball_self (by positivity : (0 : ℝ) < t / 2)
    have hint_g' : Integrable (G_lap' x) volume := by
      refine Integrable.mono' (hφ.norm.const_mul B) hm' (Eventually.of_forall fun y ↦ ?_)
      dsimp only [G_lap']
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      have h1 : ‖fderiv ℝ (Δ (heatKernel t : E → ℝ)) (x - y)‖ ≤ B := by
        refine ContinuousLinearMap.opNorm_le_bound _ hB_pos.le fun w ↦ ?_
        rw [Real.norm_eq_abs]
        exact hB t ht_ball (x - y) w
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hfd_int := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := G_lap) (F' := G_lap')
      univ_mem (Eventually.of_forall hm) hi0 hm'
      (Eventually.of_forall fun y z _ ↦ by
        dsimp only [G_lap']
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        have h1 : ‖fderiv ℝ (Δ (heatKernel t : E → ℝ)) (z - y)‖ ≤ B := by
          refine ContinuousLinearMap.opNorm_le_bound _ hB_pos.le fun w ↦ ?_
          rw [Real.norm_eq_abs]
          exact hB t ht_ball (z - y) w
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
      (hφ.norm.const_mul B)
      (Eventually.of_forall fun y z _ ↦ by
        dsimp only [G_lap, G_lap']
        have hsub : HasFDerivAt (fun w : E ↦ w - y) (ContinuousLinearMap.id ℝ E) z := by
          simpa [sub_eq_add_neg] using (hasFDerivAt_id (𝕜 := ℝ) z).add_const (-y)
        have hcomp := ((hcd_lap_t.differentiable (by norm_num)) (z - y)).hasFDerivAt.comp z hsub
        simpa [smul_eq_mul] using hcomp.const_mul (φ₀ y))
    rw [hlap_t, hfd_int.fderiv, ContinuousLinearMap.integral_apply hint_g' v]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp [G_lap', F', smul_eq_mul, mul_comm]
  rw [hint_rhs]
  exact key.congr_of_eventuallyEq heq_fn

private lemma hasDerivAt_fderiv_transformedDensity {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ_ne : δ ≠ -1)
    {t : ℝ} (ht : 0 < t) (x v : E) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ (transformedDensity δ φ₀ s) x v)
      (fderiv ℝ (fun z : E ↦ Δ (transformedDensity δ φ₀ t) z +
        δ * (‖∇ (transformedDensity δ φ₀ t) z‖ ^ 2 / transformedDensity δ φ₀ t z)) x v) t := by
  set r := (1 : ℝ) / (1 + δ)
  have hev_s : (fun s : ℝ ↦ fderiv ℝ (transformedDensity δ φ₀ s) x v) =ᶠ[𝓝 t]
      fun s : ℝ ↦ r * (heatFlow φ₀ s x) ^ (r - 1) * fderiv ℝ (heatFlow φ₀ s) x v := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hφ_cd : ContDiff ℝ 1 (heatFlow φ₀ s) :=
      (contDiff_heatFlow hφ.integrable hs).of_le (by norm_num)
    have hfd := fderiv_rpow_apply hφ_cd (heatFlow_pos hφ hs x) r
    change fderiv ℝ (fun y : E ↦ (heatFlow φ₀ s y) ^ r) x v = _
    exact hfd v
  have hφ_pos : 0 < heatFlow φ₀ t x := heatFlow_pos hφ ht x
  have hd_pow : HasDerivAt (fun s : ℝ ↦ r * (heatFlow φ₀ s x) ^ (r - 1))
      (r * ((r - 1) * (heatFlow φ₀ t x) ^ (r - 1 - 1) * Δ (heatFlow φ₀ t) x)) t := by
    refine (((hasDerivAt_heatFlow hφ.integrable ht x).rpow_const (p := r - 1)
      (Or.inl hφ_pos.ne')).const_mul r).congr_deriv ?_
    ring
  have hd_prod :=
    (hd_pow.mul (hasDerivAt_fderiv_heatFlow hφ.integrable ht x v)).congr_of_eventuallyEq hev_s
  have hspat : (fun z : E ↦ Δ (transformedDensity δ φ₀ t) z +
      δ * (‖∇ (transformedDensity δ φ₀ t) z‖ ^ 2 / transformedDensity δ φ₀ t z)) =
      fun z : E ↦ r * (heatFlow φ₀ t z) ^ (r - 1) * Δ (heatFlow φ₀ t) z := by
    ext z
    have h1 := hasDerivAt_transformedDensity hφ hδ_ne ht z
    have h2 : HasDerivAt (fun s : ℝ ↦ (heatFlow φ₀ s z) ^ r)
        (r * (heatFlow φ₀ t z) ^ (r - 1) * Δ (heatFlow φ₀ t) z) t :=
      ((hasDerivAt_heatFlow hφ.integrable ht z).rpow_const (p := r)
        (Or.inl (heatFlow_pos hφ ht z).ne')).congr_deriv
        (by
          rw [show r - 1 = -1 + r by ring]
          ring)
    exact h1.unique h2
  rw [hspat]
  have hφ_cd2 : ContDiff ℝ 2 (heatFlow φ₀ t) :=
    (contDiff_heatFlow hφ.integrable ht).of_le (by norm_num)
  have hφ_cd3 : ContDiff ℝ 3 (heatFlow φ₀ t) :=
    (contDiff_heatFlow hφ.integrable ht).of_le (by norm_num)
  have hlap_cd : ContDiff ℝ 1 (Δ (heatFlow φ₀ t)) := by
    set b := stdOrthonormalBasis ℝ E
    have heq : Δ (heatFlow φ₀ t) =
        fun z : E ↦ ∑ j : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 (heatFlow φ₀ t) z ![b j, b j] := by
      ext z
      rw [laplacian_eq_traceL_iteratedFDeriv]
      simp [b]
    rw [heq]
    exact ContDiff.sum fun j _ ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b j, b j]).contDiff.comp
        (hφ_cd3.iteratedFDeriv_right (m := 1) (by norm_num) : ContDiff ℝ 1 _)
  have hf1 : HasFDerivAt (fun z : E ↦ r * (heatFlow φ₀ t z) ^ (r - 1))
      ((r * ((r - 1) * (heatFlow φ₀ t x) ^ (r - 1 - 1))) • fderiv ℝ (heatFlow φ₀ t) x) x :=
    (((Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl hφ_pos.ne')).comp_hasFDerivAt x
      ((hφ_cd2.differentiable (by norm_num) x).hasFDerivAt)).const_mul r).congr_fderiv
      (by ext w; simp [smul_eq_mul, mul_assoc])
  have hf2 : HasFDerivAt (Δ (heatFlow φ₀ t)) (fderiv ℝ (Δ (heatFlow φ₀ t)) x) x :=
    (hlap_cd.differentiable one_ne_zero x).hasFDerivAt
  refine hd_prod.congr_deriv ?_
  have hfd_mul : fderiv ℝ (fun z : E ↦ r * (heatFlow φ₀ t z) ^ (r - 1) * Δ (heatFlow φ₀ t) z) x v =
      (r * ((r - 1) * (heatFlow φ₀ t x) ^ (r - 1 - 1))) * fderiv ℝ (heatFlow φ₀ t) x v *
        Δ (heatFlow φ₀ t) x +
      r * (heatFlow φ₀ t x) ^ (r - 1) * fderiv ℝ (Δ (heatFlow φ₀ t)) x v := by
    rw [(hf1.fun_mul hf2).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [hfd_mul]
  have hsub1 : r - 1 - 1 = -2 + r := by ring
  have hsub2 : r - 1 = -1 + r := by ring
  rw [hsub1, hsub2]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma abs_laplacian_le_finrank_mul_norm_iteratedFDeriv_two (f : E → ℝ) (x : E) :
    |Δ f x| ≤ (finrank ℝ E : ℝ) * ‖iteratedFDeriv ℝ 2 f x‖ := by
  set b := stdOrthonormalBasis ℝ E
  rw [← Real.norm_eq_abs, laplacian_eq_traceL_iteratedFDeriv]
  simp only [sum_apply, ContinuousMultilinearMap.apply_apply]
  calc ‖∑ j : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 f x ![b j, b j]‖
      ≤ ∑ j : Fin (finrank ℝ E), ‖iteratedFDeriv ℝ 2 f x ![b j, b j]‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (finrank ℝ E), ‖iteratedFDeriv ℝ 2 f x‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simpa [Fin.prod_univ_two, b.norm_eq_one j] using
          (iteratedFDeriv ℝ 2 f x).le_opNorm ![b j, b j]
    _ = (finrank ℝ E : ℝ) * ‖iteratedFDeriv ℝ 2 f x‖ := by simp

omit [MeasurableSpace E] [BorelSpace E] in
private lemma abs_fderiv_laplacian_le_finrank_mul_norm_iteratedFDeriv_three {f : E → ℝ}
    (hf3 : ContDiff ℝ 3 f) {x v : E} (hv : ‖v‖ = 1) :
    |fderiv ℝ (Δ f) x v| ≤ (finrank ℝ E : ℝ) * ‖iteratedFDeriv ℝ 3 f x‖ := by
  set b := stdOrthonormalBasis ℝ E
  have hd3_cd : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 f) := hf3.iteratedFDeriv_right (by norm_num)
  have hd3 : Differentiable ℝ (iteratedFDeriv ℝ 2 f) := hd3_cd.differentiable one_ne_zero
  have heq : Δ f = fun z : E ↦ ∑ j : Fin (finrank ℝ E),
      iteratedFDeriv ℝ 2 f z ![b j, b j] := by
    ext z
    rw [laplacian_eq_traceL_iteratedFDeriv]
    simp [b]
  have hsum_fd : HasFDerivAt
      (fun z : E ↦ ∑ j : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 f z ![b j, b j])
      (∑ j : Fin (finrank ℝ E),
        fderiv ℝ (fun z : E ↦ iteratedFDeriv ℝ 2 f z ![b j, b j]) x) x :=
    HasFDerivAt.fun_sum fun j _ ↦
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b j, b j]).differentiableAt.comp
        x (hd3 x)).hasFDerivAt
  rw [heq, hsum_fd.fderiv, sum_apply, ← Real.norm_eq_abs]
  calc ‖∑ j : Fin (finrank ℝ E),
          fderiv ℝ (fun z : E ↦ iteratedFDeriv ℝ 2 f z ![b j, b j]) x v‖
      ≤ ∑ j : Fin (finrank ℝ E),
          ‖fderiv ℝ (fun z : E ↦ iteratedFDeriv ℝ 2 f z ![b j, b j]) x v‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (finrank ℝ E), ‖iteratedFDeriv ℝ 3 f x‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have happ : (fun z : E ↦ iteratedFDeriv ℝ 2 f z ![b j, b j]) =
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b j, b j]) ∘
              iteratedFDeriv ℝ 2 f := rfl
        rw [happ, ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
          ![b j, b j]).hasFDerivAt.comp x (hd3 x).hasFDerivAt).fderiv,
          ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
        have hle := (iteratedFDeriv ℝ 3 f x).le_opNorm ![v, b j, b j]
        rw [iteratedFDeriv_succ_apply_left] at hle
        simpa [Fin.prod_univ_three, hv, b.norm_eq_one j] using hle
    _ = (finrank ℝ E : ℝ) * ‖iteratedFDeriv ℝ 3 f x‖ := by simp

private lemma abs_fderiv_transformedDensity_le {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ)
    {s : ℝ} (hs : 0 < s) {x v : E} (hv : ‖v‖ = 1) :
    |fderiv ℝ (transformedDensity δ φ₀ s) x v| ≤
      (1 / (1 + δ)) * (heatFlow φ₀ s x) ^ (1 / (1 + δ) - 1) *
        ‖iteratedFDeriv ℝ 1 (heatFlow φ₀ s) x‖ := by
  set r := (1 : ℝ) / (1 + δ)
  have hr_pos : 0 < r := one_div_pos.mpr (by linarith)
  set φ := heatFlow φ₀ s
  have hφ_pos : 0 < φ x := heatFlow_pos hφ hs x
  have hφ_cd1 : ContDiff ℝ 1 φ := (contDiff_heatFlow hφ.integrable hs).of_le (by norm_num)
  have hfd := fderiv_rpow_apply hφ_cd1 hφ_pos r
  change |fderiv ℝ (fun y : E ↦ (φ y) ^ r) x v| ≤ _
  rw [hfd v, abs_mul, abs_mul, abs_of_pos hr_pos, abs_of_pos (rpow_pos_of_pos hφ_pos _)]
  have hd1_v : |fderiv ℝ φ x v| ≤ ‖iteratedFDeriv ℝ 1 φ x‖ := by
    rw [norm_iteratedFDeriv_one]
    simpa [hv] using (fderiv ℝ φ x).le_opNorm v
  exact mul_le_mul_of_nonneg_left hd1_v (mul_nonneg hr_pos.le (rpow_pos_of_pos hφ_pos _).le)

private lemma abs_fderiv_transformedDensity_rhs_le {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ)
    {s : ℝ} (hs : 0 < s) {x v : E} (hv : ‖v‖ = 1) :
    |fderiv ℝ (fun z : E ↦ Δ (transformedDensity δ φ₀ s) z +
      δ * (‖∇ (transformedDensity δ φ₀ s) z‖ ^ 2 / transformedDensity δ φ₀ s z)) x v| ≤
      (1 / (1 + δ)) * |(1 : ℝ) / (1 + δ) - 1| * (finrank ℝ E : ℝ) *
        ((heatFlow φ₀ s x) ^ (1 / (1 + δ) - 2) *
          (‖iteratedFDeriv ℝ 1 (heatFlow φ₀ s) x‖ * ‖iteratedFDeriv ℝ 2 (heatFlow φ₀ s) x‖)) +
      (1 / (1 + δ)) * (finrank ℝ E : ℝ) *
        ((heatFlow φ₀ s x) ^ (1 / (1 + δ) - 1) * ‖iteratedFDeriv ℝ 3 (heatFlow φ₀ s) x‖) := by
  have hδ_ne : δ ≠ -1 := by linarith
  set r := (1 : ℝ) / (1 + δ)
  have hr_pos : 0 < r := one_div_pos.mpr (by linarith)
  set d := (finrank ℝ E : ℝ)
  set b := stdOrthonormalBasis ℝ E
  set φ := heatFlow φ₀ s
  have hφ_pos : 0 < φ x := heatFlow_pos hφ hs x
  have hφ_cd1 : ContDiff ℝ 1 φ := (contDiff_heatFlow hφ.integrable hs).of_le (by norm_num)
  have hφ_cd3 : ContDiff ℝ 3 φ := (contDiff_heatFlow hφ.integrable hs).of_le (by norm_num)
  have hspat_s : (fun z : E ↦ Δ (transformedDensity δ φ₀ s) z +
      δ * (‖∇ (transformedDensity δ φ₀ s) z‖ ^ 2 / transformedDensity δ φ₀ s z)) =
      fun z : E ↦ r * (φ z) ^ (r - 1) * Δ φ z := by
    ext z
    exact (hasDerivAt_transformedDensity hφ hδ_ne hs z).unique
      (((hasDerivAt_heatFlow hφ.integrable hs z).rpow_const (p := r)
        (Or.inl (heatFlow_pos hφ hs z).ne')).congr_deriv (by ring))
  have hlap_s_cd : ContDiff ℝ 1 (Δ φ) := by
    have heq : Δ φ = fun z : E ↦ ∑ j : Fin (finrank ℝ E),
        iteratedFDeriv ℝ 2 φ z ![b j, b j] := by
      ext z
      rw [laplacian_eq_traceL_iteratedFDeriv]
      simp [b]
    rw [heq]
    exact ContDiff.sum fun j _ ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b j, b j]).contDiff.comp
        (hφ_cd3.iteratedFDeriv_right (m := 1) (by norm_num) : ContDiff ℝ 1 _)
  have hf1 : HasFDerivAt (fun z : E ↦ r * (φ z) ^ (r - 1))
      ((r * ((r - 1) * (φ x) ^ (r - 1 - 1))) • fderiv ℝ φ x) x :=
    (((Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl hφ_pos.ne')).comp_hasFDerivAt x
      ((hφ_cd1.differentiable one_ne_zero x).hasFDerivAt)).const_mul r).congr_fderiv
      (by ext w; simp [smul_eq_mul, mul_assoc])
  have hf2 : HasFDerivAt (Δ φ) (fderiv ℝ (Δ φ) x) x :=
    (hlap_s_cd.differentiable one_ne_zero x).hasFDerivAt
  rw [hspat_s, (hf1.fun_mul hf2).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, show r - 1 - 1 = r - 2 by ring]
  have hd1_v : |fderiv ℝ φ x v| ≤ ‖iteratedFDeriv ℝ 1 φ x‖ := by
    rw [norm_iteratedFDeriv_one]
    simpa [hv] using (fderiv ℝ φ x).le_opNorm v
  have hlap_le : |Δ φ x| ≤ d * ‖iteratedFDeriv ℝ 2 φ x‖ :=
    abs_laplacian_le_finrank_mul_norm_iteratedFDeriv_two φ x
  have hdlap_le : |fderiv ℝ (Δ φ) x v| ≤ d * ‖iteratedFDeriv ℝ 3 φ x‖ :=
    abs_fderiv_laplacian_le_finrank_mul_norm_iteratedFDeriv_three hφ_cd3 hv
  have ht1 : |Δ φ x * (r * ((r - 1) * (φ x) ^ (r - 2)) * fderiv ℝ φ x v)| ≤
      r * |r - 1| * d *
        ((φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 2 φ x‖)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hr_pos,
      abs_of_pos (rpow_pos_of_pos hφ_pos _)]
    calc |Δ φ x| * (r * (|r - 1| * (φ x) ^ (r - 2)) * |fderiv ℝ φ x v|)
        ≤ (d * ‖iteratedFDeriv ℝ 2 φ x‖) *
            (r * (|r - 1| * (φ x) ^ (r - 2)) * ‖iteratedFDeriv ℝ 1 φ x‖) := by gcongr
      _ = r * |r - 1| * d *
            ((φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 2 φ x‖)) := by ring
  have ht2 : |r * (φ x) ^ (r - 1) * fderiv ℝ (Δ φ) x v| ≤
      r * d * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖) := by
    rw [abs_mul, abs_mul, abs_of_pos hr_pos, abs_of_pos (rpow_pos_of_pos hφ_pos _)]
    calc r * (φ x) ^ (r - 1) * |fderiv ℝ (Δ φ) x v|
        ≤ r * (φ x) ^ (r - 1) * (d * ‖iteratedFDeriv ℝ 3 φ x‖) := by gcongr
      _ = r * d * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖) := by ring
  calc |r * (φ x) ^ (r - 1) * fderiv ℝ (Δ φ) x v +
        Δ φ x * (r * ((r - 1) * (φ x) ^ (r - 2)) * fderiv ℝ φ x v)|
      ≤ |r * (φ x) ^ (r - 1) * fderiv ℝ (Δ φ) x v| +
          |Δ φ x * (r * ((r - 1) * (φ x) ^ (r - 2)) * fderiv ℝ φ x v)| := abs_add_le _ _
    _ ≤ r * d * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖) +
          r * |r - 1| * d *
            ((φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 2 φ x‖)) :=
        add_le_add ht2 ht1
    _ = r * |r - 1| * d *
          ((φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 2 φ x‖)) +
        r * d * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖) := by ring

private lemma exists_s_uniform_fderiv_u_mul_fderiv_rhs_dom {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ∃ H_dom : E → ℝ, Integrable H_dom volume ∧
      ∀ v : E, ‖v‖ = 1 → ∀ s ∈ ball t (t / 2), ∀ x : E,
        (fderiv ℝ (transformedDensity δ φ₀ s) x v) ^ 2 ≤ H_dom x ∧
        |fderiv ℝ (transformedDensity δ φ₀ s) x v *
          fderiv ℝ (fun z : E ↦ Δ (transformedDensity δ φ₀ s) z +
            δ * (‖∇ (transformedDensity δ φ₀ s) z‖ ^ 2 / transformedDensity δ φ₀ s z)) x v| ≤
          H_dom x := by
  have h1d_pos : 0 < 1 + δ := by linarith
  set r := (1 : ℝ) / (1 + δ)
  have _hr_pos : 0 < r := one_div_pos.mpr h1d_pos
  set d := (finrank ℝ E : ℝ)
  set α := (1 - δ) / (2 * (1 + δ))
  have _hα_nn : 0 ≤ α := div_nonneg (by linarith) (by positivity)
  set M := (4 * π * (t / 4)) ^ (-d / 2)
  have _hM_pos : 0 < M := by positivity
  set M_α := M ^ (2 * α)
  obtain ⟨G₁₂, _, hG₁₂_int, hG₁₂_bd⟩ :=
    exists_s_uniform_deriv_heatFlow_bound hφ ht (q' := 2) (m := 1)
      (by norm_num) le_rfl (by norm_num)
  obtain ⟨G₃₂, _, hG₃₂_int, hG₃₂_bd⟩ :=
    exists_s_uniform_deriv_heatFlow_bound hφ ht (q' := 2) (m := 3)
      (by norm_num) (by norm_num) le_rfl
  obtain ⟨G₁₄, hG₁₄_nn, hG₁₄_int, hG₁₄_bd⟩ :=
    exists_s_uniform_deriv_heatFlow_bound hφ ht (q' := 4) (m := 1)
      (by norm_num) le_rfl (by norm_num)
  obtain ⟨G₂₄, hG₂₄_nn, hG₂₄_int, hG₂₄_bd⟩ :=
    exists_s_uniform_deriv_heatFlow_bound hφ ht (q' := 4) (m := 2)
      (by norm_num) (by norm_num) (by norm_num)
  have hφ_pow_α : ∀ s ∈ ball t (t / 2), ∀ x : E, (heatFlow φ₀ s x) ^ (2 * α) ≤ M_α := by
    intro s hs x
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs_pos : 0 < s := by linarith
    refine rpow_le_rpow (heatFlow_nonneg hφ hs_pos x) ?_ (by positivity)
    calc heatFlow φ₀ s x
        ≤ (4 * π * s) ^ (-d / 2) := heatFlow_le hφ hs_pos x
      _ ≤ M := rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  set H_dom : E → ℝ := fun x ↦
    r ^ 2 * M_α * (G₁₂ x) ^ 2 +
      (r * |r - 1| * d) ^ 2 * M_α * ((G₁₄ x) ^ 4 + (G₂₄ x) ^ 4) +
      (r * d) ^ 2 * M_α * (G₃₂ x) ^ 2
  have hH_dom_int : Integrable H_dom volume := by
    have h12 : Integrable (fun x : E ↦ (G₁₂ x) ^ 2) volume := by
      simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hG₁₂_int
    have h32 : Integrable (fun x : E ↦ (G₃₂ x) ^ 2) volume := by
      simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hG₃₂_int
    have h14 : Integrable (fun x : E ↦ (G₁₄ x) ^ 4) volume := by
      simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hG₁₄_int
    have h24 : Integrable (fun x : E ↦ (G₂₄ x) ^ 4) volume := by
      simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hG₂₄_int
    have hfun : H_dom = (fun x : E ↦ r ^ 2 * M_α * (G₁₂ x) ^ 2) +
        ((fun x : E ↦ (r * |r - 1| * d) ^ 2 * M_α * ((G₁₄ x) ^ 4 + (G₂₄ x) ^ 4)) +
          (fun x : E ↦ (r * d) ^ 2 * M_α * (G₃₂ x) ^ 2)) :=
      funext fun x ↦ by dsimp only [H_dom, Pi.add_apply]; ring
    rw [hfun]
    exact (h12.const_mul _).add (((h14.add h24).const_mul _).add (h32.const_mul _))
  refine ⟨H_dom, hH_dom_int, fun v hv s hs x ↦ ?_⟩
  have hs' := hs
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
  have hs_pos : 0 < s := by linarith
  set φ := heatFlow φ₀ s
  have hφ_pos : 0 < φ x := heatFlow_pos hφ hs_pos x
  have hd12 := hG₁₂_bd s hs x
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hd12
  have hd32 := hG₃₂_bd s hs x
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hd32
  have hd14 := hG₁₄_bd s hs x
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hd14
  have hd24 := hG₂₄_bd s hs x
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hd24
  have hexp12 : (φ x) ^ (r - 1) * (φ x) ^ ((1 : ℝ) / 2) = (φ x) ^ α := by
    rw [← Real.rpow_add hφ_pos]
    congr 1
    dsimp only [r, α]
    field_simp [h1d_pos.ne']
    ring
  have hexp14 : (φ x) ^ (r - 2) * ((φ x) ^ ((3 : ℝ) / 4) * (φ x) ^ ((3 : ℝ) / 4)) =
      (φ x) ^ α := by
    rw [← Real.rpow_add hφ_pos, ← Real.rpow_add hφ_pos]
    congr 1
    dsimp only [r, α]
    field_simp [h1d_pos.ne']
    ring
  have hA_le : |fderiv ℝ (transformedDensity δ φ₀ s) x v| ≤ r * (φ x) ^ α * G₁₂ x := by
    calc |fderiv ℝ (transformedDensity δ φ₀ s) x v|
        ≤ r * (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 1 φ x‖ :=
          abs_fderiv_transformedDensity_le hφ hδ0 hs_pos hv
      _ ≤ r * (φ x) ^ (r - 1) * ((φ x) ^ ((1 : ℝ) / 2) * G₁₂ x) := by gcongr
      _ = r * ((φ x) ^ (r - 1) * (φ x) ^ ((1 : ℝ) / 2)) * G₁₂ x := by ring
      _ = r * (φ x) ^ α * G₁₂ x := by rw [hexp12]
  have hD12_le : (φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 2 φ x‖) ≤
      (φ x) ^ α * (G₁₄ x * G₂₄ x) := by
    have hmul : ‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 2 φ x‖ ≤
        ((φ x) ^ ((3 : ℝ) / 4) * G₁₄ x) * ((φ x) ^ ((3 : ℝ) / 4) * G₂₄ x) :=
      mul_le_mul hd14 hd24 (norm_nonneg _)
        (mul_nonneg (rpow_pos_of_pos hφ_pos _).le (hG₁₄_nn x))
    calc (φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 2 φ x‖)
        ≤ (φ x) ^ (r - 2) * (((φ x) ^ ((3 : ℝ) / 4) * G₁₄ x) *
            ((φ x) ^ ((3 : ℝ) / 4) * G₂₄ x)) :=
          mul_le_mul_of_nonneg_left hmul (rpow_pos_of_pos hφ_pos _).le
      _ = ((φ x) ^ (r - 2) * ((φ x) ^ ((3 : ℝ) / 4) * (φ x) ^ ((3 : ℝ) / 4))) *
            (G₁₄ x * G₂₄ x) := by ring
      _ = (φ x) ^ α * (G₁₄ x * G₂₄ x) := by rw [hexp14]
  have hD3_le : (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖ ≤ (φ x) ^ α * G₃₂ x := by
    calc (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖
        ≤ (φ x) ^ (r - 1) * ((φ x) ^ ((1 : ℝ) / 2) * G₃₂ x) :=
          mul_le_mul_of_nonneg_left hd32 (rpow_pos_of_pos hφ_pos _).le
      _ = ((φ x) ^ (r - 1) * (φ x) ^ ((1 : ℝ) / 2)) * G₃₂ x := by ring
      _ = (φ x) ^ α * G₃₂ x := by rw [hexp12]
  have hB_le : |fderiv ℝ (fun z : E ↦ Δ (transformedDensity δ φ₀ s) z +
      δ * (‖∇ (transformedDensity δ φ₀ s) z‖ ^ 2 / transformedDensity δ φ₀ s z)) x v| ≤
      r * |r - 1| * d * (φ x) ^ α * (G₁₄ x * G₂₄ x) + r * d * (φ x) ^ α * G₃₂ x := by
    calc |fderiv ℝ (fun z : E ↦ Δ (transformedDensity δ φ₀ s) z +
            δ * (‖∇ (transformedDensity δ φ₀ s) z‖ ^ 2 / transformedDensity δ φ₀ s z)) x v|
        ≤ r * |r - 1| * d *
              ((φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 2 φ x‖)) +
            r * d * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖) :=
          abs_fderiv_transformedDensity_rhs_le hφ hδ0 hs_pos hv
      _ ≤ r * |r - 1| * d * ((φ x) ^ α * (G₁₄ x * G₂₄ x)) + r * d * ((φ x) ^ α * G₃₂ x) := by
          gcongr
      _ = r * |r - 1| * d * (φ x) ^ α * (G₁₄ x * G₂₄ x) + r * d * (φ x) ^ α * G₃₂ x := by ring
  have hφα := hφ_pow_α s hs x
  have hpow_α : ((φ x) ^ α) ^ 2 = (φ x) ^ (2 * α) := by
    rw [← Real.rpow_natCast ((φ x) ^ α), ← Real.rpow_mul hφ_pos.le, Nat.cast_ofNat, mul_comm α 2]
  set A := |fderiv ℝ (transformedDensity δ φ₀ s) x v|
  set B := |fderiv ℝ (fun z : E ↦ Δ (transformedDensity δ φ₀ s) z +
    δ * (‖∇ (transformedDensity δ φ₀ s) z‖ ^ 2 / transformedDensity δ φ₀ s z)) x v|
  have hA2 : A ^ 2 ≤ r ^ 2 * M_α * (G₁₂ x) ^ 2 := by
    calc A ^ 2 ≤ (r * (φ x) ^ α * G₁₂ x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hA_le 2
      _ = r ^ 2 * ((φ x) ^ α) ^ 2 * (G₁₂ x) ^ 2 := by ring
      _ = r ^ 2 * (φ x) ^ (2 * α) * (G₁₂ x) ^ 2 := by rw [hpow_α]
      _ ≤ r ^ 2 * M_α * (G₁₂ x) ^ 2 := by gcongr
  have hpos_rest : 0 ≤ (r * |r - 1| * d) ^ 2 * M_α * ((G₁₄ x) ^ 4 + (G₂₄ x) ^ 4) +
      (r * d) ^ 2 * M_α * (G₃₂ x) ^ 2 := by
    refine add_nonneg (mul_nonneg (by positivity) (add_nonneg ?_ ?_)) (by positivity)
    · exact pow_nonneg (hG₁₄_nn x) 4
    · exact pow_nonneg (hG₂₄_nn x) 4
  have hA_sq_dom : (fderiv ℝ (transformedDensity δ φ₀ s) x v) ^ 2 ≤ H_dom x := by
    have h1 : (fderiv ℝ (transformedDensity δ φ₀ s) x v) ^ 2 = A ^ 2 := (sq_abs _).symm
    dsimp only [H_dom]
    linarith
  have hB2 : (1 / 2 : ℝ) * B ^ 2 ≤
      (r * |r - 1| * d) ^ 2 * M_α * ((G₁₄ x) ^ 4 + (G₂₄ x) ^ 4) +
        (r * d) ^ 2 * M_α * (G₃₂ x) ^ 2 := by
    set B₁ := r * |r - 1| * d * (φ x) ^ α * (G₁₄ x * G₂₄ x)
    set B₂ := r * d * (φ x) ^ α * G₃₂ x
    have hB_sq : B ^ 2 ≤ 2 * B₁ ^ 2 + 2 * B₂ ^ 2 := by
      have h1 : B ^ 2 ≤ (B₁ + B₂) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hB_le 2
      have h2 : 0 ≤ (B₁ - B₂) ^ 2 := sq_nonneg (B₁ - B₂)
      linarith [show (B₁ + B₂) ^ 2 + (B₁ - B₂) ^ 2 = 2 * B₁ ^ 2 + 2 * B₂ ^ 2 by ring]
    have hG14_24 : (G₁₄ x * G₂₄ x) ^ 2 ≤ (1 / 2 : ℝ) * ((G₁₄ x) ^ 4 + (G₂₄ x) ^ 4) := by
      have h2 : 0 ≤ ((G₁₄ x) ^ 2 - (G₂₄ x) ^ 2) ^ 2 := sq_nonneg ((G₁₄ x) ^ 2 - (G₂₄ x) ^ 2)
      linarith [show ((G₁₄ x) ^ 2 - (G₂₄ x) ^ 2) ^ 2 =
        (G₁₄ x) ^ 4 - 2 * (G₁₄ x * G₂₄ x) ^ 2 + (G₂₄ x) ^ 4 by ring]
    have hB1_sq : B₁ ^ 2 ≤
        (1 / 2 : ℝ) * (r * |r - 1| * d) ^ 2 * M_α * ((G₁₄ x) ^ 4 + (G₂₄ x) ^ 4) := by
      calc B₁ ^ 2
          = (r * |r - 1| * d) ^ 2 * ((φ x) ^ α) ^ 2 * (G₁₄ x * G₂₄ x) ^ 2 := by
            dsimp only [B₁]; ring
        _ = (r * |r - 1| * d) ^ 2 * (φ x) ^ (2 * α) * (G₁₄ x * G₂₄ x) ^ 2 := by rw [hpow_α]
        _ ≤ (r * |r - 1| * d) ^ 2 * M_α * ((1 / 2 : ℝ) * ((G₁₄ x) ^ 4 + (G₂₄ x) ^ 4)) := by
            gcongr
        _ = (1 / 2 : ℝ) * (r * |r - 1| * d) ^ 2 * M_α * ((G₁₄ x) ^ 4 + (G₂₄ x) ^ 4) := by ring
    have hB2_sq : B₂ ^ 2 ≤ (r * d) ^ 2 * M_α * (G₃₂ x) ^ 2 := by
      calc B₂ ^ 2 = (r * d) ^ 2 * ((φ x) ^ α) ^ 2 * (G₃₂ x) ^ 2 := by dsimp only [B₂]; ring
        _ = (r * d) ^ 2 * (φ x) ^ (2 * α) * (G₃₂ x) ^ 2 := by rw [hpow_α]
        _ ≤ (r * d) ^ 2 * M_α * (G₃₂ x) ^ 2 := by gcongr
    have hterm1 : 0 ≤ (r * |r - 1| * d) ^ 2 * M_α * ((G₁₄ x) ^ 4 + (G₂₄ x) ^ 4) := by
      refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
      · exact pow_nonneg (hG₁₄_nn x) 4
      · exact pow_nonneg (hG₂₄_nn x) 4
    linarith
  have hAB_dom : |fderiv ℝ (transformedDensity δ φ₀ s) x v *
      fderiv ℝ (fun z : E ↦ Δ (transformedDensity δ φ₀ s) z +
        δ * (‖∇ (transformedDensity δ φ₀ s) z‖ ^ 2 / transformedDensity δ φ₀ s z)) x v| ≤
      H_dom x := by
    rw [abs_mul]
    change A * B ≤ H_dom x
    have hAB : A * B ≤ (1 / 2 : ℝ) * A ^ 2 + (1 / 2 : ℝ) * B ^ 2 := by
      have hsq : 0 ≤ (A - B) ^ 2 := sq_nonneg (A - B)
      linarith [show (A - B) ^ 2 = A ^ 2 - 2 * (A * B) + B ^ 2 by ring]
    have hA_nn : 0 ≤ A ^ 2 := sq_nonneg A
    dsimp only [H_dom]
    linarith
  exact ⟨hA_sq_dom, hAB_dom⟩

private lemma exists_s_uniform_fderiv_u_mul_fderiv_rhs_dom_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ : 0 < δ)
    {t : ℝ} (ht : 0 < t) :
    ∃ C > 0, ∀ v : E, ‖v‖ = 1 → ∀ s ∈ ball t (t / 2), ∀ x : E,
      (fderiv ℝ (transformedDensity δ φ₀ s) x v) ^ 2 ≤ C * (transformedDensity δ φ₀ (2 * t) x) ^ 2 ∧
      |fderiv ℝ (transformedDensity δ φ₀ s) x v *
        fderiv ℝ (fun z : E ↦ Δ (transformedDensity δ φ₀ s) z +
          δ * (‖∇ (transformedDensity δ φ₀ s) z‖ ^ 2 / transformedDensity δ φ₀ s z)) x v| ≤
        C * (transformedDensity δ φ₀ (2 * t) x) ^ 2 := by
  have hδ0 : -1 < δ := by linarith
  have h1d_pos : 0 < 1 + δ := by linarith
  have h1d_gt : 1 < 1 + δ := by linarith
  have h2d_gt : 1 < 2 * (1 + δ) := by linarith
  set r := (1 : ℝ) / (1 + δ)
  have _hr_pos : 0 < r := one_div_pos.mpr h1d_pos
  set d := (finrank ℝ E : ℝ)
  have h2t : 0 < 2 * t := by positivity
  obtain ⟨C₁, hC₁, hbd₁⟩ :=
    exists_s_uniform_deriv_heatFlow_le_two_mul hφ ht h1d_gt (m := 1) le_rfl (by norm_num)
  obtain ⟨C₃, hC₃, hbd₃⟩ :=
    exists_s_uniform_deriv_heatFlow_le_two_mul hφ ht h1d_gt (m := 3) (by norm_num) le_rfl
  obtain ⟨C₁', hC₁', hbd₁'⟩ :=
    exists_s_uniform_deriv_heatFlow_le_two_mul hφ ht h2d_gt (m := 1) le_rfl (by norm_num)
  obtain ⟨C₂', hC₂', hbd₂'⟩ :=
    exists_s_uniform_deriv_heatFlow_le_two_mul hφ ht h2d_gt (m := 2) (by norm_num) (by norm_num)
  set K_A : ℝ := r * C₁
  set K_B : ℝ := r * |r - 1| * d * C₁' * C₂' + r * d * C₃
  set C : ℝ := max (K_A ^ 2) (K_A * K_B) + 1
  have _hK_A_nn : 0 ≤ K_A := by positivity
  have _hK_B_nn : 0 ≤ K_B := by positivity
  have hC_pos : 0 < C :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (le_max_of_le_left (sq_nonneg _)))
  refine ⟨C, hC_pos, fun v hv s hs x ↦ ?_⟩
  have hs' := hs
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
  have hs_pos : 0 < s := by linarith
  set φ := heatFlow φ₀ s
  set φ₂ := heatFlow φ₀ (2 * t)
  set u₂ := transformedDensity δ φ₀ (2 * t) x
  have hφ_pos : 0 < φ x := heatFlow_pos hφ hs_pos x
  have hφ₂_pos : 0 < φ₂ x := heatFlow_pos hφ h2t x
  have hu₂_nn : 0 ≤ u₂ := transformedDensity_nonneg hφ δ h2t x
  have hu₂_sq_nn : 0 ≤ u₂ ^ 2 := sq_nonneg u₂
  have hA_le : |fderiv ℝ (transformedDensity δ φ₀ s) x v| ≤ K_A * u₂ := by
    calc |fderiv ℝ (transformedDensity δ φ₀ s) x v|
        ≤ r * (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 1 φ x‖ :=
          abs_fderiv_transformedDensity_le hφ hδ0 hs_pos hv
      _ ≤ r * (φ x) ^ (r - 1) * (C₁ * (φ x) ^ (1 - 1 / (1 + δ)) * (φ₂ x) ^ (1 / (1 + δ))) := by
          gcongr
          exact hbd₁ s hs x
      _ = K_A * ((φ x) ^ (r - 1) * (φ x) ^ (1 - r)) * u₂ := by
          dsimp only [K_A, u₂]
          rw [transformedDensity_apply]
          dsimp only [r]
          ring
      _ = K_A * u₂ := by
          rw [← Real.rpow_add hφ_pos, show r - 1 + (1 - r) = 0 by ring, Real.rpow_zero, mul_one]
  have hD3_le : (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖ ≤ C₃ * u₂ := by
    calc (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖
        ≤ (φ x) ^ (r - 1) * (C₃ * (φ x) ^ (1 - 1 / (1 + δ)) * (φ₂ x) ^ (1 / (1 + δ))) :=
          mul_le_mul_of_nonneg_left (hbd₃ s hs x) (rpow_pos_of_pos hφ_pos _).le
      _ = C₃ * ((φ x) ^ (r - 1) * (φ x) ^ (1 - r)) * u₂ := by
          dsimp only [u₂]
          rw [transformedDensity_apply]
          dsimp only [r]
          ring
      _ = C₃ * u₂ := by
          rw [← Real.rpow_add hφ_pos, show r - 1 + (1 - r) = 0 by ring, Real.rpow_zero, mul_one]
  have hD12_prod : ‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 2 φ x‖ ≤
      (C₁' * C₂') * (φ x) ^ (2 - r) * u₂ := by
    have hmul := mul_le_mul (hbd₁' s hs x) (hbd₂' s hs x) (norm_nonneg _) (by positivity)
    have hp_φ : (φ x) ^ (1 - 1 / (2 * (1 + δ))) * (φ x) ^ (1 - 1 / (2 * (1 + δ))) =
        (φ x) ^ (2 - r) := by
      rw [← Real.rpow_add hφ_pos]
      congr 1
      dsimp only [r]
      field_simp [h1d_pos.ne']
      ring
    have hp_φ₂ : (φ₂ x) ^ (1 / (2 * (1 + δ))) * (φ₂ x) ^ (1 / (2 * (1 + δ))) = u₂ := by
      dsimp only [u₂]
      rw [transformedDensity_apply, ← Real.rpow_add hφ₂_pos]
      congr 1
      field_simp [h1d_pos.ne']
      ring
    calc ‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 2 φ x‖
        ≤ (C₁' * (φ x) ^ (1 - 1 / (2 * (1 + δ))) * (φ₂ x) ^ (1 / (2 * (1 + δ)))) *
            (C₂' * (φ x) ^ (1 - 1 / (2 * (1 + δ))) * (φ₂ x) ^ (1 / (2 * (1 + δ)))) := hmul
      _ = (C₁' * C₂') *
              ((φ x) ^ (1 - 1 / (2 * (1 + δ))) * (φ x) ^ (1 - 1 / (2 * (1 + δ)))) *
            ((φ₂ x) ^ (1 / (2 * (1 + δ))) * (φ₂ x) ^ (1 / (2 * (1 + δ)))) := by ring
      _ = (C₁' * C₂') * (φ x) ^ (2 - r) * u₂ := by rw [hp_φ, hp_φ₂]
  have hD12_le : (φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 2 φ x‖) ≤
      C₁' * C₂' * u₂ := by
    calc (φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 2 φ x‖)
        ≤ (φ x) ^ (r - 2) * ((C₁' * C₂') * (φ x) ^ (2 - r) * u₂) :=
          mul_le_mul_of_nonneg_left hD12_prod (rpow_pos_of_pos hφ_pos _).le
      _ = C₁' * C₂' * ((φ x) ^ (r - 2) * (φ x) ^ (2 - r)) * u₂ := by ring
      _ = C₁' * C₂' * u₂ := by
          rw [← Real.rpow_add hφ_pos, show r - 2 + (2 - r) = 0 by ring, Real.rpow_zero, mul_one]
  have hB_le : |fderiv ℝ (fun z : E ↦ Δ (transformedDensity δ φ₀ s) z +
      δ * (‖∇ (transformedDensity δ φ₀ s) z‖ ^ 2 / transformedDensity δ φ₀ s z)) x v| ≤
      K_B * u₂ := by
    calc |fderiv ℝ (fun z : E ↦ Δ (transformedDensity δ φ₀ s) z +
            δ * (‖∇ (transformedDensity δ φ₀ s) z‖ ^ 2 / transformedDensity δ φ₀ s z)) x v|
        ≤ r * |r - 1| * d *
              ((φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 2 φ x‖)) +
            r * d * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖) :=
          abs_fderiv_transformedDensity_rhs_le hφ hδ0 hs_pos hv
      _ ≤ r * |r - 1| * d * (C₁' * C₂' * u₂) + r * d * (C₃ * u₂) := by gcongr
      _ = K_B * u₂ := by dsimp only [K_B]; ring
  refine ⟨?_, ?_⟩
  · calc (fderiv ℝ (transformedDensity δ φ₀ s) x v) ^ 2
        = |fderiv ℝ (transformedDensity δ φ₀ s) x v| ^ 2 := (sq_abs _).symm
      _ ≤ (K_A * u₂) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hA_le 2
      _ = K_A ^ 2 * u₂ ^ 2 := by ring
      _ ≤ C * u₂ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ hu₂_sq_nn
          exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  · rw [abs_mul]
    calc |fderiv ℝ (transformedDensity δ φ₀ s) x v| *
            |fderiv ℝ (fun z : E ↦ Δ (transformedDensity δ φ₀ s) z +
              δ * (‖∇ (transformedDensity δ φ₀ s) z‖ ^ 2 / transformedDensity δ φ₀ s z)) x v|
        ≤ (K_A * u₂) * (K_B * u₂) := mul_le_mul hA_le hB_le (abs_nonneg _) (by positivity)
      _ = (K_A * K_B) * u₂ ^ 2 := by ring
      _ ≤ C * u₂ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ hu₂_sq_nn
          exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)

private lemma integrable_and_integral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x : E ↦ ∑ i ∈ s, f i x) volume ∧
      ∫ x : E, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x : E, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hfun : (fun x : E ↦ ∑ i ∈ insert a s, f i x) =
        f a + fun x : E ↦ ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact ha_int.add hint_s
    · simp only [Finset.sum_insert ha]
      rw [integral_add ha_int hint_s, heq_s]

private lemma hasDerivAt_half_integral_norm_grad_sq_of_dom {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ)
    {t : ℝ} (ht : 0 < t)
    {H_dom H₁ H₂ Hq : E → ℝ}
    (hH_dom_int : Integrable H_dom volume) (hH₁_int : Integrable H₁ volume)
    (hH₂_int : Integrable H₂ volume) (hHq_int : Integrable Hq volume)
    (hdom_bd : ∀ v : E, ‖v‖ = 1 → ∀ s ∈ ball t (t / 2), ∀ x : E,
      (fderiv ℝ (transformedDensity δ φ₀ s) x v) ^ 2 ≤ H_dom x ∧
      |fderiv ℝ (transformedDensity δ φ₀ s) x v *
        fderiv ℝ (fun z : E ↦ Δ (transformedDensity δ φ₀ s) z +
          δ * (‖∇ (transformedDensity δ φ₀ s) z‖ ^ 2 / transformedDensity δ φ₀ s z)) x v| ≤
        H_dom x)
    (hbd_sq : ∀ s ∈ ball t (t / 2), ∀ x : E,
      ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 ≤ H₁ x ∧
      (Δ (transformedDensity δ φ₀ s) x) ^ 2 ≤ H₂ x ∧
      (‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 / transformedDensity δ φ₀ s x) ^ 2 ≤ Hq x)
    (hd2_norm_sq : Integrable (fun x : E ↦
      ‖iteratedFDeriv ℝ 2 (transformedDensity δ φ₀ t) x‖ ^ (2 : ℝ)) volume) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2)
      (-(∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2) -
        δ * ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
          (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x)) t := by
  have hδ_ne : δ ≠ -1 := by linarith
  set r := (1 : ℝ) / (1 + δ)
  set b := stdOrthonormalBasis ℝ E
  have ht_ball : t ∈ ball t (t / 2) := Metric.mem_ball_self (by positivity : (0 : ℝ) < t / 2)
  have hrhs_cd : ContDiff ℝ 1 (fun z : E ↦ Δ (transformedDensity δ φ₀ t) z +
      δ * (‖∇ (transformedDensity δ φ₀ t) z‖ ^ 2 / transformedDensity δ φ₀ t z)) := by
    have hspat_t : (fun z : E ↦ Δ (transformedDensity δ φ₀ t) z +
        δ * (‖∇ (transformedDensity δ φ₀ t) z‖ ^ 2 / transformedDensity δ φ₀ t z)) =
        fun z : E ↦ r * (heatFlow φ₀ t z) ^ (r - 1) * Δ (heatFlow φ₀ t) z := by
      ext z
      exact (hasDerivAt_transformedDensity hφ hδ_ne ht z).unique
        (((hasDerivAt_heatFlow hφ.integrable ht z).rpow_const (p := r)
          (Or.inl (heatFlow_pos hφ ht z).ne')).congr_deriv (by ring))
    rw [hspat_t]
    have hφ_cd := contDiff_heatFlow hφ.integrable ht
    have hlap_cd : ContDiff ℝ 1 (Δ (heatFlow φ₀ t)) := by
      have heq : Δ (heatFlow φ₀ t) = fun z : E ↦ ∑ j : Fin (finrank ℝ E),
          iteratedFDeriv ℝ 2 (heatFlow φ₀ t) z ![b j, b j] := by
        ext z
        rw [laplacian_eq_traceL_iteratedFDeriv]
        simp [b]
      rw [heq]
      exact ContDiff.sum fun j _ ↦
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b j, b j]).contDiff.comp
          (hφ_cd.iteratedFDeriv_right (m := 1) (by norm_num) : ContDiff ℝ 1 _)
    have hφ_cd1 : ContDiff ℝ 1 (heatFlow φ₀ t) :=
      (contDiff_heatFlow hφ.integrable ht).of_le (by norm_num)
    have hpow_cd : ContDiff ℝ 1 (fun z : E ↦ (heatFlow φ₀ t z) ^ (r - 1)) :=
      hφ_cd1.rpow_const_of_ne fun z ↦ (heatFlow_pos hφ ht z).ne'
    exact (contDiff_const.mul hpow_cd).mul hlap_cd
  have hdir : ∀ v : E, ‖v‖ = 1 →
      HasDerivAt (fun s : ℝ ↦ ∫ x : E, (1 / 2 : ℝ) * (fderiv ℝ (transformedDensity δ φ₀ s) x v) ^ 2)
        (∫ x : E, fderiv ℝ (transformedDensity δ φ₀ t) x v *
          fderiv ℝ (fun z : E ↦ Δ (transformedDensity δ φ₀ t) z +
            δ * (‖∇ (transformedDensity δ φ₀ t) z‖ ^ 2 / transformedDensity δ φ₀ t z)) x v) t := by
    intro v hv
    have hball : ball t (t / 2) ∈ 𝓝 t := ball_mem_nhds t (half_pos ht)
    let F : ℝ → E → ℝ := fun s x ↦ (1 / 2 : ℝ) * (fderiv ℝ (transformedDensity δ φ₀ s) x v) ^ 2
    let F' : ℝ → E → ℝ := fun s x ↦ fderiv ℝ (transformedDensity δ φ₀ s) x v *
      fderiv ℝ (fun z : E ↦ Δ (transformedDensity δ φ₀ s) z +
        δ * (‖∇ (transformedDensity δ φ₀ s) z‖ ^ 2 / transformedDensity δ φ₀ s z)) x v
    have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
      filter_upwards [hball] with s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hu_cd := contDiff_transformedDensity hφ δ (by linarith)
      exact (continuous_const.mul (((hu_cd.continuous_fderiv (by simp)).clm_apply
        continuous_const).pow 2)).aestronglyMeasurable
    have hint_t : Integrable (F t) volume := by
      have hu_cd := contDiff_transformedDensity hφ δ ht
      refine hH_dom_int.mono' (continuous_const.mul (((hu_cd.continuous_fderiv
        (by simp)).clm_apply continuous_const).pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith [(hdom_bd v hv t ht_ball x).1,
        sq_nonneg (fderiv ℝ (transformedDensity δ φ₀ t) x v)]
    have hmeas'_t : AEStronglyMeasurable (F' t) volume := by
      have hu_cd := contDiff_transformedDensity hφ δ ht
      exact (((hu_cd.continuous_fderiv (by simp)).clm_apply continuous_const).mul
        ((hrhs_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      hball hmeas hint_t hmeas'_t
      (Eventually.of_forall fun x s hs ↦ by
        rw [Real.norm_eq_abs]
        exact (hdom_bd v hv s hs x).2)
      hH_dom_int
      (Eventually.of_forall fun x s hs ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        have hs_pos : 0 < s := by linarith
        have hd := hasDerivAt_fderiv_transformedDensity hφ hδ_ne hs_pos x v
        have hsq := (hd.pow 2).const_mul (1 / 2 : ℝ)
        convert hsq using 1
        ring)).2
  have hsum_deriv : HasDerivAt
      (fun s : ℝ ↦ ∑ i : Fin (finrank ℝ E),
        ∫ x : E, (1 / 2 : ℝ) * (fderiv ℝ (transformedDensity δ φ₀ s) x (b i)) ^ 2)
      (∑ i : Fin (finrank ℝ E), ∫ x : E, fderiv ℝ (transformedDensity δ φ₀ t) x (b i) *
        fderiv ℝ (fun z : E ↦ Δ (transformedDensity δ φ₀ t) z +
          δ * (‖∇ (transformedDensity δ φ₀ t) z‖ ^ 2 / transformedDensity δ φ₀ t z)) x (b i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ hdir (b i) (b.norm_eq_one i)
  have hev_lhs : (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ∑ i : Fin (finrank ℝ E),
        ∫ x : E, (1 / 2 : ℝ) * (fderiv ℝ (transformedDensity δ φ₀ s) x (b i)) ^ 2 := by
    filter_upwards [ball_mem_nhds t (half_pos ht)] with s hs
    have hs' := hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
    have hs_pos : 0 < s := by linarith
    have heq_f : (fun x : E ↦ ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) =
        fun x : E ↦ ∑ i : Fin (finrank ℝ E),
          (fderiv ℝ (transformedDensity δ φ₀ s) x (b i)) ^ 2 :=
      funext fun x ↦ norm_gradient_sq_eq_sum_fderiv_sq (transformedDensity δ φ₀ s) x
    rw [heq_f]
    have hu_cd := contDiff_transformedDensity hφ δ hs_pos
    have hint_i : ∀ i : Fin (finrank ℝ E),
        Integrable (fun x : E ↦ (fderiv ℝ (transformedDensity δ φ₀ s) x (b i)) ^ 2) volume := by
      intro i
      refine hH₁_int.mono' (((hu_cd.continuous_fderiv (by simp)).clm_apply
        continuous_const).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc (fderiv ℝ (transformedDensity δ φ₀ s) x (b i)) ^ 2
          ≤ ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 := by
            rw [norm_gradient_sq_eq_sum_fderiv_sq]
            exact Finset.single_le_sum
              (f := fun j : Fin (finrank ℝ E) ↦
                (fderiv ℝ (transformedDensity δ φ₀ s) x (b j)) ^ 2)
              (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        _ ≤ H₁ x := (hbd_sq s hs x).1
    rw [(integrable_and_integral_finset_sum Finset.univ fun i _ ↦ hint_i i).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_const_mul]
  set u := transformedDensity δ φ₀ t
  set g : E → ℝ := fun z : E ↦ Δ u z + δ * (‖∇ u z‖ ^ 2 / u z)
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hg_sq : Integrable (fun x : E ↦ (g x) ^ 2) volume := by
    refine ((hH₂_int.const_mul 2).add (hHq_int.const_mul (2 * δ ^ 2))).mono'
      (hrhs_cd.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    obtain ⟨_, hb2, hbq⟩ := hbd_sq t ht_ball x
    dsimp only [g]
    have h1 : (Δ u x + δ * (‖∇ u x‖ ^ 2 / u x)) ^ 2 ≤
        2 * (Δ u x) ^ 2 + 2 * (δ ^ 2 * (‖∇ u x‖ ^ 2 / u x) ^ 2) := by
      nlinarith [sq_nonneg (Δ u x - δ * (‖∇ u x‖ ^ 2 / u x))]
    have h2 : δ ^ 2 * (‖∇ u x‖ ^ 2 / u x) ^ 2 ≤ δ ^ 2 * Hq x :=
      mul_le_mul_of_nonneg_left hbq (sq_nonneg δ)
    simp only [Pi.add_apply]
    linarith
  have hd1_sq : ∀ i : Fin (finrank ℝ E),
      Integrable (fun x : E ↦ (fderiv ℝ u x (b i)) ^ 2) volume := by
    intro i
    refine hH₁_int.mono'
      (((hu_cd.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc (fderiv ℝ u x (b i)) ^ 2
        ≤ ‖∇ u x‖ ^ 2 := by
          rw [norm_gradient_sq_eq_sum_fderiv_sq]
          exact Finset.single_le_sum
            (f := fun j : Fin (finrank ℝ E) ↦ (fderiv ℝ u x (b j)) ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      _ ≤ H₁ x := (hbd_sq t ht_ball x).1
  have hd2_sq : ∀ i : Fin (finrank ℝ E),
      Integrable (fun x : E ↦ (iteratedFDeriv ℝ 2 u x ![b i, b i]) ^ 2) volume := by
    intro i
    refine hd2_norm_sq.mono'
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b i]).continuous.comp
        (hu_cd.continuous_iteratedFDeriv (m := 2)
          (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle : |iteratedFDeriv ℝ 2 u x ![b i, b i]| ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
      simpa [Fin.prod_univ_two, b.norm_eq_one i] using
        (iteratedFDeriv ℝ 2 u x).le_opNorm ![b i, b i]
    calc (iteratedFDeriv ℝ 2 u x ![b i, b i]) ^ 2
        = |iteratedFDeriv ℝ 2 u x ![b i, b i]| ^ 2 := (sq_abs _).symm
      _ ≤ ‖iteratedFDeriv ℝ 2 u x‖ ^ 2 := by gcongr
  have hsum_ibp : (∑ i : Fin (finrank ℝ E),
      ∫ x : E, fderiv ℝ u x (b i) * fderiv ℝ g x (b i)) =
      -(∫ x : E, (Δ u x) ^ 2) -
        δ * ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x) := by
    have hibp_i : ∀ i : Fin (finrank ℝ E),
        ∫ x : E, fderiv ℝ u x (b i) * fderiv ℝ g x (b i) =
          -∫ x : E, iteratedFDeriv ℝ 2 u x ![b i, b i] * g x := by
      intro i
      have hd1_diff : Differentiable ℝ (fun x : E ↦ fderiv ℝ u x (b i)) :=
        ((hu_cd.fderiv_right (by simp) : ContDiff ℝ 1 _).differentiable
          one_ne_zero).clm_apply (differentiable_const (b i))
      have hd2_eq : (fun x : E ↦ fderiv ℝ (fun z : E ↦ fderiv ℝ u z (b i)) x (b i) * g x) =
          fun x : E ↦ iteratedFDeriv ℝ 2 u x ![b i, b i] * g x := by
        ext x
        have hd2_at : DifferentiableAt ℝ (fderiv ℝ u) x :=
          ((hu_cd.fderiv_right (by simp) : ContDiff ℝ 1 _).differentiable one_ne_zero) x
        rw [fderiv_clm_apply hd2_at (differentiableAt_const (b i)), iteratedFDeriv_two_apply]
        simp
      have hfg1 : Integrable (fun x : E ↦ fderiv ℝ u x (b i) * fderiv ℝ g x (b i)) volume := by
        refine hH_dom_int.mono' ((((hu_cd.continuous_fderiv (by simp)).clm_apply
          continuous_const).mul ((hrhs_cd.continuous_fderiv one_ne_zero).clm_apply
          continuous_const))).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs]
        exact (hdom_bd (b i) (b.norm_eq_one i) t ht_ball x).2
      have hfg2 : Integrable
          (fun x : E ↦ fderiv ℝ (fun z : E ↦ fderiv ℝ u z (b i)) x (b i) * g x) volume := by
        rw [hd2_eq]
        refine ((hd2_sq i).add hg_sq).mono'
          ((((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b i]).continuous.comp
            (hu_cd.continuous_iteratedFDeriv (m := 2)
              (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).mul
            hrhs_cd.continuous)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (|iteratedFDeriv ℝ 2 u x ![b i, b i]| - |g x|),
          sq_abs (iteratedFDeriv ℝ 2 u x ![b i, b i]), sq_abs (g x)]
      have hfg3 : Integrable (fun x : E ↦ fderiv ℝ u x (b i) * g x) volume := by
        refine ((hd1_sq i).add hg_sq).mono'
          ((((hu_cd.continuous_fderiv (by simp)).clm_apply continuous_const).mul
            hrhs_cd.continuous)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (|fderiv ℝ u x (b i)| - |g x|),
          sq_abs (fderiv ℝ u x (b i)), sq_abs (g x)]
      have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := b i)
        hfg2 hfg1 hfg3 (fun x _ ↦ hd1_diff x) (fun x _ ↦ (hrhs_cd.differentiable one_ne_zero) x)
      rw [hd2_eq] at hibp
      exact hibp
    simp_rw [hibp_i]
    have hprod_int : ∀ i : Fin (finrank ℝ E),
        Integrable (fun x : E ↦ iteratedFDeriv ℝ 2 u x ![b i, b i] * g x) volume := by
      intro i
      refine ((hd2_sq i).add hg_sq).mono'
        ((((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b i]).continuous.comp
          (hu_cd.continuous_iteratedFDeriv (m := 2)
            (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).mul
          hrhs_cd.continuous)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (|iteratedFDeriv ℝ 2 u x ![b i, b i]| - |g x|),
        sq_abs (iteratedFDeriv ℝ 2 u x ![b i, b i]), sq_abs (g x)]
    rw [Finset.sum_neg_distrib,
      ← (integrable_and_integral_finset_sum Finset.univ fun i _ ↦ hprod_int i).2]
    have hsum_fn : (fun x : E ↦ ∑ i : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 u x ![b i, b i] * g x) =
        fun x : E ↦ (Δ u x) ^ 2 + δ * (Δ u x * (‖∇ u x‖ ^ 2 / u x)) := by
      ext x
      have hlap_x : ∑ i : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 u x ![b i, b i] = Δ u x := by
        rw [laplacian_eq_traceL_iteratedFDeriv]
        simp [b]
      rw [← Finset.sum_mul, hlap_x]
      dsimp only [g]
      ring
    have hlap2_int : Integrable (fun x : E ↦ (Δ u x) ^ 2) volume :=
      hH₂_int.mono' ((hu_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_laplacian.pow 2
        ).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact (hbd_sq t ht_ball x).2.1)
    have hcross_int : Integrable (fun x : E ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) volume := by
      have hgrad_cont : Continuous (∇ u) :=
        (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu_cd.continuous_fderiv (by simp))
      refine (hH₂_int.add hHq_int).mono'
        (((hu_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_laplacian.mul
          ((hgrad_cont.norm.pow 2).div
            hu_cd.continuous fun x ↦ (transformedDensity_pos hφ δ ht x).ne'))).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      obtain ⟨_, hb2, hbq⟩ := hbd_sq t ht_ball x
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (|Δ u x| - |‖∇ u x‖ ^ 2 / u x|),
        sq_abs (Δ u x), sq_abs (‖∇ u x‖ ^ 2 / u x)]
    rw [hsum_fn, integral_add hlap2_int (hcross_int.const_mul δ), integral_const_mul,
      neg_add, sub_eq_add_neg]
  rw [← hsum_ibp]
  exact hsum_deriv.congr_of_eventuallyEq hev_lhs

/-- **Equation `\eqref{eq:51}` (Dirichlet energy evolution)**: for $-1 < \delta \le 1$, $t > 0$,
and any probability density $\phi_0$,
$$\frac{d}{dt} \frac{1}{2} \int_E \|\nabla u_t(x)\|^2\,dx =
  -\int_E (\Delta u_t(x))^2\,dx -
    \delta \int_E \Delta u_t(x) \frac{\|\nabla u_t(x)\|^2}{u_t(x)}\,dx.$$ -/
theorem hasDerivAt_half_integral_norm_grad_sq_transformedDensity {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2)
      (-(∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2) -
        δ * ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
          (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x)) t := by
  obtain ⟨H_dom, hH_dom_int, hdom_bd⟩ :=
    exists_s_uniform_fderiv_u_mul_fderiv_rhs_dom hφ hδ0 hδ1 ht
  obtain ⟨_, H₁, H₂, Hq, _, hH₁_int, hH₂_int, hHq_int, hbd⟩ :=
    exists_s_uniform_transformedDensity_sq_bounds hφ hδ0 hδ1 ht
  have hd2_norm_sq : Integrable (fun x : E ↦
      ‖iteratedFDeriv ℝ 2 (transformedDensity δ φ₀ t) x‖ ^ (2 : ℝ)) volume :=
    integrable_norm_iteratedFDeriv_transformedDensity_rpow hφ hδ0 ht
      (p := 2) (by linarith : 1 + δ ≤ 2) (m := 2) (by norm_num) (by norm_num)
  exact hasDerivAt_half_integral_norm_grad_sq_of_dom hφ hδ0 ht hH_dom_int hH₁_int hH₂_int hHq_int
    hdom_bd (fun s hs x ↦ ⟨(hbd s hs x).2.1, (hbd s hs x).2.2.1, (hbd s hs x).2.2.2⟩)
    hd2_norm_sq

/-- **Equation `\eqref{eq:51}` (Dirichlet energy evolution, $L^2$ transfer version)**:
for $\delta > -1$ and $t > 0$, assuming $\delta \le 1$ or $u_{2t}^2 \in L^1(E)$,
$$\frac{d}{dt} \frac{1}{2} \int_E \|\nabla u_t(x)\|^2\,dx =
  -\int_E (\Delta u_t(x))^2\,dx -
    \delta \int_E \Delta u_t(x) \frac{\|\nabla u_t(x)\|^2}{u_t(x)}\,dx.$$ -/
theorem hasDerivAt_half_integral_norm_grad_sq_transformedDensity_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ)
    {t : ℝ} (ht : 0 < t)
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2)
      (-(∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2) -
        δ * ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
          (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x)) t := by
  rcases le_or_gt δ 1 with hδ1 | hδ_gt
  · exact hasDerivAt_half_integral_norm_grad_sq_transformedDensity hφ hδ0 hδ1 ht
  · have hint : Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume :=
      h2t.resolve_left (not_le_of_gt hδ_gt)
    have hδ_pos : 0 < δ := by linarith
    obtain ⟨C_dom, _, hdom_bd⟩ :=
      exists_s_uniform_fderiv_u_mul_fderiv_rhs_dom_of_integrable hφ hδ_pos ht
    obtain ⟨C_sq, _, hsq_bd⟩ :=
      exists_s_uniform_transformedDensity_sq_bounds_of_integrable hφ hδ_pos ht
    have hH_dom_int :
        Integrable (fun x : E ↦ C_dom * (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume :=
      hint.const_mul C_dom
    have hH_sq_int :
        Integrable (fun x : E ↦ C_sq * (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume :=
      hint.const_mul C_sq
    have hd2_norm_sq : Integrable (fun x : E ↦
        ‖iteratedFDeriv ℝ 2 (transformedDensity δ φ₀ t) x‖ ^ (2 : ℝ)) volume :=
      integrable_norm_iteratedFDeriv_transformedDensity_rpow_of_integrable hφ hδ_pos ht
        (p := 2) (by norm_num) (m := 2) (by norm_num) (by norm_num)
        (hint.congr (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]))
    exact hasDerivAt_half_integral_norm_grad_sq_of_dom hφ hδ0 ht hH_dom_int hH_sq_int hH_sq_int
      hH_sq_int hdom_bd (fun s hs x ↦ ⟨(hsq_bd s hs x).2.1, (hsq_bd s hs x).2.2.1,
        (hsq_bd s hs x).2.2.2⟩) hd2_norm_sq

/-- **Second-order temporal derivative of $\int_E u_t^2\,dx$**:
for $-1 < \delta \le 1$, $t > 0$, and any probability density $\phi_0$,
$$\frac{d^2}{dt^2} \int_E u_t(x)^2\,dx =
  4(1 - \delta)\left(\int_E (\Delta u_t(x))^2\,dx +
    \delta \int_E \Delta u_t(x) \frac{\|\nabla u_t(x)\|^2}{u_t(x)}\,dx\right).$$ -/
theorem hasDerivAt_deriv_integral_sq_transformedDensity {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ ∫ x : E, (transformedDensity δ φ₀ τ x) ^ 2) s)
      (4 * (1 - δ) * ((∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2) +
        δ * ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
          (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x))) t := by
  have hev : (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ ∫ x : E, (transformedDensity δ φ₀ τ x) ^ 2) s) =ᶠ[𝓝 t]
      fun s : ℝ ↦ -4 * (1 - δ) *
        ((1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [(hasDerivAt_integral_sq_transformedDensity hφ hδ0 hδ1 hs).deriv]
    ring
  have hd := (hasDerivAt_half_integral_norm_grad_sq_transformedDensity hφ hδ0 hδ1 ht).const_mul
    (-4 * (1 - δ))
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- **Second-order temporal derivative of $\int_E u_t^2\,dx$ ($L^2$ transfer version)**: for
$\delta > -1$ and $t > 0$, assuming $\delta \le 1$ or
$u_s^2 \in L^1(E)$ for all $s > 0$,
$$\frac{d^2}{dt^2} \int_E u_t(x)^2\,dx =
  4(1 - \delta)\left(\int_E (\Delta u_t(x))^2\,dx +
    \delta \int_E \Delta u_t(x) \frac{\|\nabla u_t(x)\|^2}{u_t(x)}\,dx\right).$$ -/
theorem hasDerivAt_deriv_integral_sq_transformedDensity_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ)
    {t : ℝ} (ht : 0 < t)
    (h_int : δ ≤ 1 ∨
      ∀ s : ℝ, 0 < s → Integrable (fun x : E ↦ (transformedDensity δ φ₀ s x) ^ 2) volume) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ ∫ x : E, (transformedDensity δ φ₀ τ x) ^ 2) s)
      (4 * (1 - δ) * ((∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2) +
        δ * ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
          (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x))) t := by
  have h2s : ∀ s : ℝ, 0 < s →
      δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * s) x) ^ 2) volume :=
    fun s hs ↦ h_int.imp id fun h ↦ h (2 * s) (by positivity)
  have hev : (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ ∫ x : E, (transformedDensity δ φ₀ τ x) ^ 2) s) =ᶠ[𝓝 t]
      fun s : ℝ ↦ -4 * (1 - δ) *
        ((1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [(hasDerivAt_integral_sq_transformedDensity_of_integrable hφ hδ0 hs (h2s s hs)).deriv]
    ring
  have hd := (hasDerivAt_half_integral_norm_grad_sq_transformedDensity_of_integrable hφ hδ0 ht
    (h2s t ht)).const_mul (-4 * (1 - δ))
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

end DirichletEnergyEvolution

end Papers.arxiv_2601_12944
