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

public import Papers.arxiv_2601_12944.IntegrationByParts

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Semigroup Law and First-Order Temporal Derivative along the Heat Flow

Heat-flow semigroup associativity, uniform local $L^p$ derivative-ratio and doubled-time
pointwise domination on balls $B(t, t/2)$, and justified differentiation under the integral sign
for the squared $L^2$ norm of $u_t = \phi_t^{1/(1+\delta)}$ from Section 2 and
Section 4 of Lukang Sun, *Concavity of Tsallis Entropy and Tsallis Entropy
Power along Heat Flow* (`arXiv:2601.12944v3`), proved under standard Lean axioms:
- $\phi_{t_1 + t_2} = p_{t_1} * \phi_{t_2}$ (`heatFlow_add`);
- Local heat-kernel and heat-flow bounds on $(t/4, 5t/4)$ and $B(t, t/2)$
  (`heatKernel_loc_le_five_quarter`, `exists_heatKernelDerivRatioBound_loc_le_poly`,
  `heatFlow_loc_le_three_half`);
- Uniform-in-$s$ $L^q$ derivative-to-density ratio, doubled-time pointwise derivative bound, and
  $L^2$ domination on $B(t, t/2)$ (`exists_s_uniform_deriv_heatFlow_bound`,
  `exists_s_uniform_deriv_heatFlow_le_two_mul`,
  `exists_s_uniform_transformedDensity_sq_bounds`,
  `exists_s_uniform_transformedDensity_sq_bounds_of_integrable`);
- $\frac{d}{dt}\frac{1}{2}\int_E u_t^2\,dx = -(1 - \delta)\int_E \|\nabla u_t\|^2\,dx$
  (`hasDerivAt_half_integral_sq_transformedDensity`,
  `hasDerivAt_half_integral_sq_transformedDensity_of_integrable`,
  `hasDerivAt_integral_sq_transformedDensity`,
  `hasDerivAt_integral_sq_transformedDensity_of_integrable`).

## Main declarations

- `heatKernel_loc_le_five_quarter`, `exists_heatKernelDerivRatioBound_loc_le_poly`.
- `heatFlow_add`, `heatFlow_loc_le_three_half`.
- `exists_s_uniform_deriv_heatFlow_bound`, `exists_s_uniform_deriv_heatFlow_le_two_mul`.
- `exists_s_uniform_transformedDensity_sq_bounds`,
  `exists_s_uniform_transformedDensity_sq_bounds_of_integrable`.
- `hasDerivAt_half_integral_sq_transformedDensity`,
  `hasDerivAt_half_integral_sq_transformedDensity_of_integrable`.
- `hasDerivAt_integral_sq_transformedDensity`,
  `hasDerivAt_integral_sq_transformedDensity_of_integrable`.

## Source correspondence

- `mm.tex`, Section 2 & Section 4:
  - First-order temporal derivative of $\frac{1}{2}\int u_t^2\,dx$:
    `hasDerivAt_half_integral_sq_transformedDensity_of_integrable`,
    `hasDerivAt_integral_sq_transformedDensity_of_integrable`, and the $\delta \le 1$
    specializations `hasDerivAt_half_integral_sq_transformedDensity`,
    `hasDerivAt_integral_sq_transformedDensity`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section HeatKernelLoc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Pointwise comparison of `heatKernel τ z` against `heatKernel (5 * t / 4) z` for
$\tau \in (t / 4, 5 t / 4)$ when $t > 0$. -/
theorem heatKernel_loc_le_five_quarter {t τ : ℝ} (ht : 0 < t)
    (hτ_lo : t / 4 < τ) (hτ_hi : τ < 5 * t / 4) (z : E) :
    heatKernel τ z ≤ 5 ^ ((finrank ℝ E : ℝ) / 2) * heatKernel (5 * t / 4) z := by
  have hτ_pos : 0 < τ := by linarith
  have _ht5 : 0 < 5 * t / 4 := by positivity
  rw [heatKernel_apply τ, heatKernel_apply (5 * t / 4)]
  set d := (finrank ℝ E : ℝ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  have hpref : (4 * π * τ) ^ (-d / 2) ≤
      5 ^ (d / 2) * (4 * π * (5 * t / 4)) ^ (-d / 2) := by
    have h1 : (4 * π * τ) ^ (-d / 2) ≤ (4 * π * (t / 4)) ^ (-d / 2) :=
      rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd_nn) (by norm_num))
    have h2 : (4 * π * (t / 4)) ^ (-d / 2) =
        5 ^ (d / 2) * (4 * π * (5 * t / 4)) ^ (-d / 2) := by
      have h5 : (4 * π * (5 * t / 4)) ^ (-d / 2) =
          5 ^ (-d / 2) * (4 * π * (t / 4)) ^ (-d / 2) := by
        rw [show 4 * π * (5 * t / 4) = 5 * (4 * π * (t / 4)) by ring,
          Real.mul_rpow (by norm_num) (by positivity)]
      rw [h5, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 5)]
      ring_nf
      simp
    exact h1.trans_eq h2
  have hexp : Real.exp (-‖z‖ ^ 2 / (4 * τ)) ≤ Real.exp (-‖z‖ ^ 2 / (4 * (5 * t / 4))) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  calc (4 * π * τ) ^ (-d / 2) * Real.exp (-‖z‖ ^ 2 / (4 * τ))
      ≤ (5 ^ (d / 2) * (4 * π * (5 * t / 4)) ^ (-d / 2)) *
          Real.exp (-‖z‖ ^ 2 / (4 * (5 * t / 4))) :=
        mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)
    _ = 5 ^ (d / 2) * ((4 * π * (5 * t / 4)) ^ (-d / 2) *
          Real.exp (-‖z‖ ^ 2 / (4 * (5 * t / 4)))) := by ring

omit [FiniteDimensional ℝ E] in
/-- Uniform-in-$\tau$ polynomial bound on `heatKernelDerivRatioBound E τ z` for
$\tau \in (t/4, 5t/4)$. -/
theorem exists_heatKernelDerivRatioBound_loc_le_poly {t : ℝ} (ht : 0 < t) :
    ∃ C > 0, ∀ τ : ℝ, t / 4 < τ → τ < 5 * t / 4 → ∀ z : E,
      heatKernelDerivRatioBound E τ z ≤ C * (1 + ‖z‖) ^ 3 := by
  have ht4 : 0 < t / 4 := by positivity
  obtain ⟨C₁, hC₁, hpoly₁⟩ := exists_heatKernelDerivRatioBound_le_poly (E := E) zero_lt_one
  set d := (finrank ℝ E : ℝ)
  set A := max 1 (√(t / 4))⁻¹
  set M_pref := max 1 ((t / 4) ^ (-(3 : ℝ) / 2))
  refine ⟨M_pref * C₁ * A ^ 3, by positivity, fun τ hτ_lo _ z ↦ ?_⟩
  have hτ_pos : 0 < τ := by linarith
  have hscale : ∀ (m : ℕ), 1 ≤ m → m ≤ 3 →
      ‖iteratedFDeriv ℝ m (heatKernel τ : E → ℝ) z‖ / heatKernel τ z ≤
        M_pref * (‖iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ) ((√τ)⁻¹ • z)‖ /
          heatKernel 1 ((√τ)⁻¹ • z)) := by
    intro m _hm1 hm3
    have hsqrt_eq : τ ^ (-1 / 2 : ℝ) = (√τ)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ_pos.le]
      ring_nf
    rw [iteratedFDeriv_heatKernel_eq_rpow_smul hτ_pos.le m z,
      heatKernel_eq_mul_heatKernel_one_smul hτ_pos.le z, hsqrt_eq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (rpow_pos_of_pos hτ_pos _)]
    have hpow_d : (√τ)⁻¹ ^ finrank ℝ E = τ ^ (-d / 2) := by
      rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ_pos.le,
        ← Real.rpow_neg hτ_pos.le]
      congr 1
      dsimp only [d]
      ring
    have hpow_m : τ ^ (-(d + m : ℝ) / 2) = τ ^ (-d / 2) * τ ^ (-(m : ℝ) / 2) := by
      rw [← Real.rpow_add hτ_pos]
      congr 1
      ring
    rw [hpow_d, hpow_m]
    have htd : τ ^ (-d / 2) ≠ 0 := (rpow_pos_of_pos hτ_pos _).ne'
    have hk1_pos : 0 < heatKernel 1 ((√τ)⁻¹ • z) := heatKernel_pos zero_lt_one _
    have heq : τ ^ (-d / 2) * τ ^ (-(m : ℝ) / 2) *
        ‖iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ) ((√τ)⁻¹ • z)‖ /
          (τ ^ (-d / 2) * heatKernel 1 ((√τ)⁻¹ • z)) =
        τ ^ (-(m : ℝ) / 2) *
          (‖iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ) ((√τ)⁻¹ • z)‖ /
            heatKernel 1 ((√τ)⁻¹ • z)) := by
      field_simp [htd, hk1_pos.ne']
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (norm_nonneg _) hk1_pos.le)
    have h1 : τ ^ (-(m : ℝ) / 2) ≤ (t / 4) ^ (-(m : ℝ) / 2) :=
      rpow_le_rpow_of_nonpos ht4 hτ_lo.le
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
    rcases le_total (t / 4) 1 with ht4_le | ht4_ge
    · have h2 : (t / 4) ^ (-(m : ℝ) / 2) ≤ (t / 4) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge ht4 ht4_le (by
          have hm_le : (m : ℝ) ≤ 3 := Nat.cast_le.mpr hm3
          linarith)
      exact h1.trans (h2.trans (le_max_right _ _))
    · have h2 : (t / 4) ^ (-(m : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ht4_ge
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
      exact h1.trans (h2.trans (le_max_left _ _))
  set w := (√τ)⁻¹ • z
  have hw_le : 1 + ‖w‖ ≤ A * (1 + ‖z‖) := by
    have hsqrt_le : (√τ)⁻¹ ≤ A :=
      (inv_anti₀ (Real.sqrt_pos.mpr ht4) (Real.sqrt_le_sqrt hτ_lo.le)).trans (le_max_right _ _)
    have h1A : 1 ≤ A := le_max_left _ _
    have hwnorm : ‖w‖ ≤ A * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hτ_pos))]
      exact mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg z)
    nlinarith
  have hQ1 := hpoly₁ w
  simp only [heatKernelDerivRatioBound_def, zero_lt_one, hτ_pos, ↓reduceIte, add_div] at hQ1 ⊢
  have hs1 := hscale 1 le_rfl (by norm_num)
  have hs2 := hscale 2 (by norm_num) (by norm_num)
  have hs3 := hscale 3 (by norm_num) le_rfl
  calc ‖iteratedFDeriv ℝ 1 (heatKernel τ : E → ℝ) z‖ / heatKernel τ z +
        ‖iteratedFDeriv ℝ 2 (heatKernel τ : E → ℝ) z‖ / heatKernel τ z +
        ‖iteratedFDeriv ℝ 3 (heatKernel τ : E → ℝ) z‖ / heatKernel τ z
      ≤ M_pref * (‖iteratedFDeriv ℝ 1 (heatKernel 1 : E → ℝ) w‖ / heatKernel 1 w +
          ‖iteratedFDeriv ℝ 2 (heatKernel 1 : E → ℝ) w‖ / heatKernel 1 w +
          ‖iteratedFDeriv ℝ 3 (heatKernel 1 : E → ℝ) w‖ / heatKernel 1 w) := by
        linarith
    _ ≤ M_pref * (C₁ * (1 + ‖w‖) ^ 3) := mul_le_mul_of_nonneg_left hQ1 (by positivity)
    _ ≤ M_pref * (C₁ * (A * (1 + ‖z‖)) ^ 3) := by
        gcongr
    _ = M_pref * C₁ * A ^ 3 * (1 + ‖z‖) ^ 3 := by ring

end HeatKernelLoc

section HeatFlowSemigroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Heat-flow semigroup identity**: for $t_1, t_2 > 0$ and integrable $\phi_0$,
$\phi_{t_1 + t_2} = p_{t_1} * \phi_{t_2}$. -/
theorem heatFlow_add {φ₀ : E → ℝ} (hφ : Integrable φ₀ volume)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (x : E) :
    heatFlow φ₀ (t₁ + t₂) x = heatFlow (heatFlow φ₀ t₂) t₁ x := by
  have hk₁ := integrable_heatKernel (E := E) ht₁
  have hk₂ := integrable_heatKernel (E := E) ht₂
  have hk₁_top : MemLp (heatKernel t₁ : E → ℝ) ⊤ volume :=
    memLp_top_of_bound hk₁.aestronglyMeasurable
      ((4 * π * t₁) ^ (-(finrank ℝ E : ℝ) / 2))
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (heatKernel_pos ht₁ y)]
        exact heatKernel_le ht₁ y)
  have hk₂_top : MemLp (heatKernel t₂ : E → ℝ) ⊤ volume :=
    memLp_top_of_bound hk₂.aestronglyMeasurable
      ((4 * π * t₂) ^ (-(finrank ℝ E : ℝ) / 2))
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (heatKernel_pos ht₂ y)]
        exact heatKernel_le ht₂ y)
  rw [heatFlow_def, ← heatKernel_convolution_heatKernel ht₁ ht₂, heatFlow_def, heatFlow_def]
  have hassoc := MeasureTheory.convolution_assoc (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun a b c ↦ by simp [smul_eq_mul, mul_assoc])
    hk₁.aestronglyMeasurable hk₂.aestronglyMeasurable hφ.aestronglyMeasurable
    (Eventually.of_forall
      (ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.lsmul ℝ ℝ)
        hk₁_top (memLp_one_iff_integrable.mpr hk₂)))
    (Eventually.of_forall
      (ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.mul ℝ ℝ)
        hk₂_top.norm (memLp_one_iff_integrable.mpr hφ.norm)))
    (ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.mul ℝ ℝ) hk₁_top.norm
      (memLp_one_iff_integrable.mpr
        (Integrable.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ)
          hk₂.norm hφ.norm)) x)
  exact hassoc

/-- Uniform-in-$s$ pointwise domination of $\phi_s(x)$ by $C \phi_{3t/2}(x)$ for
$s \in B(t, t/2)$ when $t > 0$. -/
theorem heatFlow_loc_le_three_half {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t)
    {s : ℝ} (hs : s ∈ ball t (t / 2)) (x : E) :
    heatFlow φ₀ s x ≤ 5 ^ ((finrank ℝ E : ℝ) / 2) * heatFlow φ₀ (3 * t / 2) x := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  have ht4 : 0 < t / 4 := by positivity
  have hτ_lo : t / 4 < s - t / 4 := by linarith
  have hτ_hi : s - t / 4 < 5 * t / 4 := by linarith
  have hτ_pos : 0 < s - t / 4 := by linarith
  have hs_split : s = (s - t / 4) + t / 4 := by ring
  have h32_split : 3 * t / 2 = 5 * t / 4 + t / 4 := by ring
  have hint_base : Integrable
      (fun y : E ↦ heatKernel (5 * t / 4) (x - y) * heatFlow φ₀ (t / 4) y) volume := by
    have hψ := isProbabilityDensity_heatFlow hφ ht4
    refine Integrable.mono'
      (hψ.integrable.const_mul ((4 * π * (5 * t / 4)) ^ (-(finrank ℝ E : ℝ) / 2)))
      (((contDiff_heatKernel (5 * t / 4) (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hψ.integrable.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos (by positivity) _),
      abs_of_nonneg (hψ.nonneg y)]
    exact mul_le_mul_of_nonneg_right (heatKernel_le (by positivity) _) (hψ.nonneg y)
  rw [hs_split, h32_split, heatFlow_add hφ.integrable hτ_pos ht4 x,
    heatFlow_add hφ.integrable (by positivity) ht4 x, heatFlow_apply, heatFlow_apply,
    ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ mul_nonneg
      (heatKernel_pos hτ_pos _).le (heatFlow_nonneg hφ ht4 y))
    (hint_base.const_mul (5 ^ ((finrank ℝ E : ℝ) / 2)))
    (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (heatKernel_loc_le_five_quarter ht hτ_lo hτ_hi _)
    (heatFlow_nonneg hφ ht4 y)

/-- Uniform-in-$s$ derivative-to-density ratio bound for $s \in B(t, t/2)$, $t > 0$, $q' > 1$,
and $m \in \{1, 2, 3\}$: there exists a nonnegative function $G : E \to \mathbb{R}$ with
$G^{q'} \in L^1(E)$ such that $\|\mathrm{D}^m \phi_s(x)\| \le \phi_s(x)^{1 - 1/q'} G(x)$ for all
$s \in B(t, t/2)$ and $x \in E$. -/
theorem exists_s_uniform_deriv_heatFlow_bound {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t)
    {q' : ℝ} (hq' : 1 < q') {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    ∃ G : E → ℝ, (∀ x : E, 0 ≤ G x) ∧ Integrable (fun x : E ↦ (G x) ^ q') volume ∧
      ∀ s ∈ ball t (t / 2), ∀ x : E,
        ‖iteratedFDeriv ℝ m (heatFlow φ₀ s) x‖ ≤ (heatFlow φ₀ s x) ^ (1 - 1 / q') * G x := by
  have ht4 : 0 < t / 4 := by positivity
  have ht54 : 0 < 5 * t / 4 := by positivity
  set ψ₀ := heatFlow φ₀ (t / 4)
  have hψ₀ : InformationTheory.IsProbabilityDensity ψ₀ := isProbabilityDensity_heatFlow hφ ht4
  obtain ⟨C_Q, hC_Q, hQ_loc⟩ := exists_heatKernelDerivRatioBound_loc_le_poly (E := E) ht
  set K := C_Q * 5 ^ (((finrank ℝ E : ℝ) / 2) / q')
  have hK : 0 < K := by positivity
  set G : E → ℝ := fun x ↦ K *
    (∫ y : E, (1 + ‖x - y‖) ^ (3 * q') * heatKernel (5 * t / 4) (x - y) * ψ₀ y) ^ (1 / q')
  have hq'_pos : 0 < q' := by linarith
  have hint_y_nn : ∀ x : E,
      0 ≤ ∫ y : E, (1 + ‖x - y‖) ^ (3 * q') * heatKernel (5 * t / 4) (x - y) * ψ₀ y :=
    fun x ↦ integral_nonneg fun y ↦ mul_nonneg
      (mul_nonneg (rpow_nonneg (by linarith [norm_nonneg (x - y)]) _) (heatKernel_pos ht54 _).le)
      (heatFlow_nonneg hφ ht4 y)
  have hG_nn : ∀ x : E, 0 ≤ G x := fun x ↦ mul_nonneg hK.le (rpow_nonneg (hint_y_nn x) _)
  -- Integrability of (1 + ‖z‖)^(3*q') * heatKernel (5*t/4) z
  have hker_mom : Integrable
      (fun z : E ↦ (1 + ‖z‖) ^ (3 * q') * heatKernel (5 * t / 4) z) volume := by
    have h0 := (integrable_heatKernel (E := E) ht54).const_mul ((2 : ℝ) ^ (3 * q'))
    have hr := (integrable_norm_rpow_mul_heatKernel (E := E) ht54
      (α := 3 * q') (by positivity)).const_mul ((2 : ℝ) ^ (3 * q'))
    have hcont : Continuous (fun z : E ↦ (1 + ‖z‖) ^ (3 * q') * heatKernel (5 * t / 4) z) :=
      ((continuous_const.add continuous_norm).rpow_const
        (fun z ↦ Or.inl (by simp only [Pi.add_apply]; linarith [norm_nonneg z]))).mul
        (contDiff_heatKernel (5 * t / 4) (k := 0)).continuous
    refine Integrable.mono' (h0.add hr) hcont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (rpow_nonneg (by linarith [norm_nonneg z]) _) (heatKernel_pos ht54 z).le)]
    have h1z : (1 + ‖z‖) ^ (3 * q') ≤ (2 : ℝ) ^ (3 * q') * (1 + ‖z‖ ^ (3 * q')) := by
      rcases le_total ‖z‖ 1 with hz | hz
      · calc (1 + ‖z‖) ^ (3 * q') ≤ (2 : ℝ) ^ (3 * q') :=
              rpow_le_rpow (by linarith [norm_nonneg z]) (by linarith) (by positivity)
          _ ≤ (2 : ℝ) ^ (3 * q') * (1 + ‖z‖ ^ (3 * q')) :=
              le_mul_of_one_le_right (by positivity)
                (by linarith [rpow_nonneg (norm_nonneg z) (3 * q')])
      · calc (1 + ‖z‖) ^ (3 * q') ≤ (2 * ‖z‖) ^ (3 * q') :=
              rpow_le_rpow (by linarith [norm_nonneg z]) (by linarith) (by positivity)
          _ = (2 : ℝ) ^ (3 * q') * ‖z‖ ^ (3 * q') :=
              Real.mul_rpow (by norm_num) (norm_nonneg z)
          _ ≤ (2 : ℝ) ^ (3 * q') * (1 + ‖z‖ ^ (3 * q')) := by
              gcongr
              linarith
    calc (1 + ‖z‖) ^ (3 * q') * heatKernel (5 * t / 4) z
        ≤ ((2 : ℝ) ^ (3 * q') * (1 + ‖z‖ ^ (3 * q'))) * heatKernel (5 * t / 4) z :=
          mul_le_mul_of_nonneg_right h1z (heatKernel_pos ht54 z).le
      _ = (2 : ℝ) ^ (3 * q') * heatKernel (5 * t / 4) z +
            (2 : ℝ) ^ (3 * q') * (‖z‖ ^ (3 * q') * heatKernel (5 * t / 4) z) := by ring
  -- Integrability of (G x)^q' via Young's convolution inequality
  have hGq'_int : Integrable (fun x : E ↦ (G x) ^ q') volume := by
    have hconv : Integrable
        (fun x : E ↦ ∫ y : E, (1 + ‖x - y‖) ^ (3 * q') *
          heatKernel (5 * t / 4) (x - y) * ψ₀ y) volume := by
      have hc := Integrable.integrable_convolution
        (L := ContinuousLinearMap.lsmul ℝ ℝ) hker_mom hψ₀.integrable
      refine hc.congr (Eventually.of_forall fun x ↦ ?_)
      simp only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub_left_eq_self
        (fun y : E ↦ (1 + ‖x - y‖) ^ (3 * q') * heatKernel (5 * t / 4) (x - y) * ψ₀ y) volume x]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp [sub_sub_cancel, mul_comm]
    refine (hconv.const_mul (K ^ q')).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [G]
    rw [Real.mul_rpow hK.le (rpow_nonneg (hint_y_nn x) _),
      ← Real.rpow_mul (hint_y_nn x), one_div_mul_cancel hq'_pos.ne', Real.rpow_one]
  -- Pointwise bound for each s ∈ ball t (t / 2)
  refine ⟨G, hG_nn, hGq'_int, fun s hs x ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  have hs_pos : 0 < s := by linarith
  have hτ_lo : t / 4 < s - t / 4 := by linarith
  have hτ_hi : s - t / 4 < 5 * t / 4 := by linarith
  have hτ_pos : 0 < s - t / 4 := by linarith
  set τ := s - t / 4
  have hs_eq : heatFlow φ₀ s = heatFlow ψ₀ τ := by
    ext z
    have hsplit : s = τ + t / 4 := by ring
    rw [hsplit, heatFlow_add hφ.integrable hτ_pos ht4 z]
  set p' := q' / (q' - 1)
  have hpq : Real.HolderConjugate p' q' := (Real.HolderConjugate.conjExponent hq').symm
  have h1p : 1 / p' = 1 - 1 / q' := by
    simp only [one_div]
    linarith [hpq.inv_add_inv_eq_one]
  have hlem9 := norm_iteratedFDeriv_heatFlow_div_rpow_le_integral hψ₀ hτ_pos hpq hm1 hm3 x
  rw [← hs_eq, h1p, div_le_iff₀ (rpow_pos_of_pos (heatFlow_pos hφ hs_pos x) _),
    mul_comm] at hlem9
  refine hlem9.trans (mul_le_mul_of_nonneg_left ?_
    (rpow_nonneg (heatFlow_nonneg hφ hs_pos x) _))
  dsimp only [G]
  have hint_le : ∫ y : E, (heatKernelDerivRatioBound E τ (x - y)) ^ q' *
        heatKernel τ (x - y) * ψ₀ y ≤
      (C_Q ^ q' * 5 ^ ((finrank ℝ E : ℝ) / 2)) *
        ∫ y : E, (1 + ‖x - y‖) ^ (3 * q') * heatKernel (5 * t / 4) (x - y) * ψ₀ y := by
    rw [← integral_const_mul]
    have hdom_int : Integrable (fun y : E ↦
        (C_Q ^ q' * 5 ^ ((finrank ℝ E : ℝ) / 2)) *
          ((1 + ‖x - y‖) ^ (3 * q') * heatKernel (5 * t / 4) (x - y) * ψ₀ y)) volume := by
      have hsup : ∃ M > 0, ∀ z : E, (1 + ‖z‖) ^ (3 * q') * heatKernel (5 * t / 4) z ≤ M := by
        obtain ⟨M', hM', hKM'⟩ := exists_heatKernel_one_add_norm_pow_le_heatKernel (E := E) ht54
          (by linarith : 5 * t / 4 < 7 * t / 4) (Nat.ceil (3 * q'))
        refine ⟨M' * (4 * π * (7 * t / 4)) ^ (-(finrank ℝ E : ℝ) / 2), by positivity, fun z ↦ ?_⟩
        have h1z : (1 + ‖z‖) ^ (3 * q') ≤ (1 + ‖z‖) ^ (Nat.ceil (3 * q')) := by
          rw [← Real.rpow_natCast (1 + ‖z‖)]
          exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg z))
            (Nat.le_ceil (3 * q'))
        calc (1 + ‖z‖) ^ (3 * q') * heatKernel (5 * t / 4) z
            ≤ (1 + ‖z‖) ^ (Nat.ceil (3 * q')) * heatKernel (5 * t / 4) z :=
              mul_le_mul_of_nonneg_right h1z (heatKernel_pos ht54 z).le
          _ ≤ M' * heatKernel (7 * t / 4) z := hKM' z
          _ ≤ M' * (4 * π * (7 * t / 4)) ^ (-(finrank ℝ E : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left (heatKernel_le (by positivity) z) hM'.le
      obtain ⟨M, _, hM⟩ := hsup
      refine (hψ₀.integrable.const_mul ((C_Q ^ q' * 5 ^ ((finrank ℝ E : ℝ) / 2)) * M)).mono'
        ?_ (Eventually.of_forall fun y ↦ ?_)
      · exact ((((continuous_const.add
          (continuous_const.sub continuous_id).norm).rpow_const
            (fun y ↦ Or.inl (by
              simp only [Pi.add_apply, Pi.sub_apply, id_eq]
              linarith [norm_nonneg (x - y)]))).mul
          ((contDiff_heatKernel (5 * t / 4) (k := 0)).continuous.comp
            (continuous_const.sub continuous_id))).mul
          (contDiff_heatFlow hφ.integrable ht4).continuous).const_mul _ |>.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (rpow_nonneg (by linarith [norm_nonneg (x - y)]) _)
            (heatKernel_pos ht54 _).le) (heatFlow_nonneg hφ ht4 y)))]
        calc (C_Q ^ q' * 5 ^ ((finrank ℝ E : ℝ) / 2)) *
              ((1 + ‖x - y‖) ^ (3 * q') * heatKernel (5 * t / 4) (x - y) * ψ₀ y)
            = (C_Q ^ q' * 5 ^ ((finrank ℝ E : ℝ) / 2)) *
                ((1 + ‖x - y‖) ^ (3 * q') * heatKernel (5 * t / 4) (x - y)) * ψ₀ y := by ring
          _ ≤ (C_Q ^ q' * 5 ^ ((finrank ℝ E : ℝ) / 2)) * M * ψ₀ y := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hM (x - y)) (by positivity))
                (heatFlow_nonneg hφ ht4 y)
    refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦
        mul_nonneg (mul_nonneg (rpow_nonneg (heatKernelDerivRatioBound_nonneg τ _) _)
          (heatKernel_pos hτ_pos _).le) (heatFlow_nonneg hφ ht4 y))
      hdom_int (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hQq : (heatKernelDerivRatioBound E τ (x - y)) ^ q' ≤
        C_Q ^ q' * (1 + ‖x - y‖) ^ (3 * q') := by
      calc (heatKernelDerivRatioBound E τ (x - y)) ^ q'
          ≤ (C_Q * (1 + ‖x - y‖) ^ 3) ^ q' :=
            rpow_le_rpow (heatKernelDerivRatioBound_nonneg τ _)
              (hQ_loc τ hτ_lo hτ_hi (x - y)) hq'_pos.le
        _ = C_Q ^ q' * ((1 + ‖x - y‖) ^ (3 : ℕ)) ^ q' :=
            Real.mul_rpow hC_Q.le (pow_nonneg (by linarith [norm_nonneg (x - y)]) 3)
        _ = C_Q ^ q' * (1 + ‖x - y‖) ^ (3 * q') := by
            rw [← Real.rpow_natCast (1 + ‖x - y‖),
              ← Real.rpow_mul (by linarith [norm_nonneg (x - y)]), Nat.cast_ofNat]
    have hKq := heatKernel_loc_le_five_quarter ht hτ_lo hτ_hi (x - y)
    have _h1_nn : 0 ≤ (heatKernelDerivRatioBound E τ (x - y)) ^ q' :=
      rpow_nonneg (heatKernelDerivRatioBound_nonneg τ _) _
    have h2_nn : 0 ≤ heatKernel τ (x - y) := (heatKernel_pos hτ_pos _).le
    have h3_nn : 0 ≤ C_Q ^ q' * (1 + ‖x - y‖) ^ (3 * q') :=
      mul_nonneg (rpow_nonneg hC_Q.le _) (rpow_nonneg (by linarith [norm_nonneg (x - y)]) _)
    have _h4_nn : 0 ≤ 5 ^ ((finrank ℝ E : ℝ) / 2) * heatKernel (5 * t / 4) (x - y) :=
      mul_nonneg (by positivity) (heatKernel_pos ht54 _).le
    calc (heatKernelDerivRatioBound E τ (x - y)) ^ q' * heatKernel τ (x - y) * ψ₀ y
        ≤ (C_Q ^ q' * (1 + ‖x - y‖) ^ (3 * q')) *
            (5 ^ ((finrank ℝ E : ℝ) / 2) * heatKernel (5 * t / 4) (x - y)) * ψ₀ y :=
          mul_le_mul_of_nonneg_right (mul_le_mul hQq hKq h2_nn h3_nn) (heatFlow_nonneg hφ ht4 y)
      _ = (C_Q ^ q' * 5 ^ ((finrank ℝ E : ℝ) / 2)) *
            ((1 + ‖x - y‖) ^ (3 * q') * heatKernel (5 * t / 4) (x - y) * ψ₀ y) := by ring
  calc (∫ y : E, (heatKernelDerivRatioBound E τ (x - y)) ^ q' *
          heatKernel τ (x - y) * ψ₀ y) ^ (1 / q')
      ≤ ((C_Q ^ q' * 5 ^ ((finrank ℝ E : ℝ) / 2)) *
          ∫ y : E, (1 + ‖x - y‖) ^ (3 * q') * heatKernel (5 * t / 4) (x - y) * ψ₀ y) ^ (1 / q') :=
        rpow_le_rpow (integral_nonneg fun y ↦
          mul_nonneg (mul_nonneg (rpow_nonneg (heatKernelDerivRatioBound_nonneg τ _) _)
            (heatKernel_pos hτ_pos _).le) (heatFlow_nonneg hφ ht4 y)) hint_le (by positivity)
    _ = K * (∫ y : E, (1 + ‖x - y‖) ^ (3 * q') *
          heatKernel (5 * t / 4) (x - y) * ψ₀ y) ^ (1 / q') := by
        rw [Real.mul_rpow (mul_nonneg (rpow_nonneg hC_Q.le _) (by positivity)) (hint_y_nn x),
          Real.mul_rpow (rpow_nonneg hC_Q.le _) (by positivity),
          ← Real.rpow_mul hC_Q.le, mul_one_div_cancel hq'_pos.ne', Real.rpow_one,
          ← Real.rpow_mul (by positivity)]
        dsimp only [K]
        congr 2
        field_simp

/-- Uniform-in-$s$ doubled-time derivative-to-density bound for $s \in B(t, t/2)$, $t > 0$,
$q' > 1$, and $m \in \{1, 2, 3\}$:
$\|\mathrm{D}^m \phi_s(x)\| \le C \phi_s(x)^{1 - 1/q'} \phi_{2t}(x)^{1/q'}$. -/
theorem exists_s_uniform_deriv_heatFlow_le_two_mul {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t)
    {q' : ℝ} (hq' : 1 < q') {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    ∃ C > 0, ∀ s ∈ ball t (t / 2), ∀ x : E,
      ‖iteratedFDeriv ℝ m (heatFlow φ₀ s) x‖ ≤
        C * (heatFlow φ₀ s x) ^ (1 - 1 / q') * (heatFlow φ₀ (2 * t) x) ^ (1 / q') := by
  have ht4 : 0 < t / 4 := by positivity
  have ht54 : 0 < 5 * t / 4 := by positivity
  have ht74 : 0 < 7 * t / 4 := by positivity
  have h2t : 0 < 2 * t := by positivity
  have hq'_pos : 0 < q' := by linarith
  set ψ₀ := heatFlow φ₀ (t / 4)
  have hψ₀ : InformationTheory.IsProbabilityDensity ψ₀ := isProbabilityDensity_heatFlow hφ ht4
  obtain ⟨C_Q, hC_Q, hQ_loc⟩ := exists_heatKernelDerivRatioBound_loc_le_poly (E := E) ht
  set N : ℕ := Nat.ceil (3 * q')
  obtain ⟨M, hM, hKM⟩ := exists_heatKernel_one_add_norm_pow_le_heatKernel (E := E) ht54
    (by linarith : 5 * t / 4 < 7 * t / 4) N
  set K₀ : ℝ := C_Q ^ q' * 5 ^ ((finrank ℝ E : ℝ) / 2) * M
  have hK₀ : 0 < K₀ := by positivity
  refine ⟨K₀ ^ (1 / q'), by positivity, fun s hs x ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  have hs_pos : 0 < s := by linarith
  have hτ_lo : t / 4 < s - t / 4 := by linarith
  have hτ_hi : s - t / 4 < 5 * t / 4 := by linarith
  have hτ_pos : 0 < s - t / 4 := by linarith
  set τ := s - t / 4
  have hs_eq : heatFlow φ₀ s = heatFlow ψ₀ τ := by
    ext z
    rw [show s = τ + t / 4 by ring, heatFlow_add hφ.integrable hτ_pos ht4 z]
  have h2t_eq : heatFlow φ₀ (2 * t) x = heatFlow ψ₀ (7 * t / 4) x := by
    rw [show 2 * t = 7 * t / 4 + t / 4 by ring, heatFlow_add hφ.integrable ht74 ht4 x]
  set p' := q' / (q' - 1)
  have hpq : Real.HolderConjugate p' q' := (Real.HolderConjugate.conjExponent hq').symm
  have h1p : (1 : ℝ) / p' = 1 - 1 / q' := by
    simp only [one_div]
    linarith [hpq.inv_add_inv_eq_one]
  have hlem := norm_iteratedFDeriv_heatFlow_div_rpow_le_integral hψ₀ hτ_pos hpq hm1 hm3 x
  rw [← hs_eq, h1p, div_le_iff₀ (rpow_pos_of_pos (heatFlow_pos hφ hs_pos x) _)] at hlem
  have hdom_int :
      Integrable (fun y : E ↦ K₀ * heatKernel (7 * t / 4) (x - y) * ψ₀ y) volume := by
    set M₇ := K₀ * (4 * π * (7 * t / 4)) ^ (-(finrank ℝ E : ℝ) / 2)
    refine Integrable.mono' (hψ₀.integrable.const_mul M₇) ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact ((continuous_const.mul ((contDiff_heatKernel (7 * t / 4) (k := 0)).continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
        hψ₀.integrable.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (mul_nonneg hK₀.le (heatKernel_pos ht74 _).le) (heatFlow_nonneg hφ ht4 y))]
      calc K₀ * heatKernel (7 * t / 4) (x - y) * ψ₀ y
          ≤ K₀ * (4 * π * (7 * t / 4)) ^ (-(finrank ℝ E : ℝ) / 2) * ψ₀ y :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (heatKernel_le ht74 _) hK₀.le) (heatFlow_nonneg hφ ht4 y)
        _ = M₇ * ψ₀ y := rfl
  have hint_le :
      ∫ y : E, (heatKernelDerivRatioBound E τ (x - y)) ^ q' * heatKernel τ (x - y) * ψ₀ y ≤
        K₀ * heatFlow φ₀ (2 * t) x := by
    have hpt : ∀ y : E,
        (heatKernelDerivRatioBound E τ (x - y)) ^ q' * heatKernel τ (x - y) * ψ₀ y ≤
          K₀ * heatKernel (7 * t / 4) (x - y) * ψ₀ y := fun y ↦ by
      set z := x - y
      have h1z : (1 : ℝ) ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
      have hQq : (heatKernelDerivRatioBound E τ z) ^ q' ≤ C_Q ^ q' * (1 + ‖z‖) ^ N := by
        calc (heatKernelDerivRatioBound E τ z) ^ q'
            ≤ (C_Q * (1 + ‖z‖) ^ 3) ^ q' :=
              rpow_le_rpow (heatKernelDerivRatioBound_nonneg τ z)
                (hQ_loc τ hτ_lo hτ_hi z) hq'_pos.le
          _ = C_Q ^ q' * ((1 + ‖z‖) ^ (3 : ℕ)) ^ q' :=
              Real.mul_rpow hC_Q.le (pow_nonneg (by positivity) 3)
          _ = C_Q ^ q' * (1 + ‖z‖) ^ (3 * q') := by
              rw [← Real.rpow_natCast (1 + ‖z‖), ← Real.rpow_mul (by positivity), Nat.cast_ofNat]
          _ ≤ C_Q ^ q' * (1 + ‖z‖) ^ (N : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le h1z (Nat.le_ceil (3 * q'))) (by positivity)
          _ = C_Q ^ q' * (1 + ‖z‖) ^ N := by rw [Real.rpow_natCast]
      have hKq := heatKernel_loc_le_five_quarter ht hτ_lo hτ_hi z
      have hprod : (heatKernelDerivRatioBound E τ z) ^ q' * heatKernel τ z ≤
          K₀ * heatKernel (7 * t / 4) z := by
        calc (heatKernelDerivRatioBound E τ z) ^ q' * heatKernel τ z
            ≤ (C_Q ^ q' * (1 + ‖z‖) ^ N) *
                (5 ^ ((finrank ℝ E : ℝ) / 2) * heatKernel (5 * t / 4) z) :=
              mul_le_mul hQq hKq (heatKernel_pos hτ_pos z).le (by positivity)
          _ = C_Q ^ q' * 5 ^ ((finrank ℝ E : ℝ) / 2) *
                ((1 + ‖z‖) ^ N * heatKernel (5 * t / 4) z) := by ring
          _ ≤ C_Q ^ q' * 5 ^ ((finrank ℝ E : ℝ) / 2) * (M * heatKernel (7 * t / 4) z) :=
              mul_le_mul_of_nonneg_left (hKM z) (by positivity)
          _ = K₀ * heatKernel (7 * t / 4) z := by dsimp only [K₀]; ring
      exact mul_le_mul_of_nonneg_right hprod (heatFlow_nonneg hφ ht4 y)
    have hmono := integral_mono_of_nonneg (Eventually.of_forall fun y ↦
        mul_nonneg (mul_nonneg (rpow_nonneg (heatKernelDerivRatioBound_nonneg τ _) _)
          (heatKernel_pos hτ_pos _).le) (heatFlow_nonneg hφ ht4 y))
      hdom_int (Eventually.of_forall hpt)
    have hrhs_eq : ∫ y : E, K₀ * heatKernel (7 * t / 4) (x - y) * ψ₀ y =
        K₀ * heatFlow φ₀ (2 * t) x := by
      rw [h2t_eq, heatFlow_apply, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      ring
    exact hmono.trans_eq hrhs_eq
  have hint_rpow :
      (∫ y : E, (heatKernelDerivRatioBound E τ (x - y)) ^ q' * heatKernel τ (x - y) * ψ₀ y) ^
          (1 / q') ≤
        K₀ ^ (1 / q') * (heatFlow φ₀ (2 * t) x) ^ (1 / q') := by
    calc (∫ y : E, (heatKernelDerivRatioBound E τ (x - y)) ^ q' *
            heatKernel τ (x - y) * ψ₀ y) ^ (1 / q')
        ≤ (K₀ * heatFlow φ₀ (2 * t) x) ^ (1 / q') :=
          rpow_le_rpow (integral_nonneg fun y ↦ mul_nonneg (mul_nonneg
            (rpow_nonneg (heatKernelDerivRatioBound_nonneg τ _) _) (heatKernel_pos hτ_pos _).le)
            (heatFlow_nonneg hφ ht4 y)) hint_le (by positivity)
      _ = K₀ ^ (1 / q') * (heatFlow φ₀ (2 * t) x) ^ (1 / q') :=
          Real.mul_rpow hK₀.le (heatFlow_nonneg hφ h2t x)
  calc ‖iteratedFDeriv ℝ m (heatFlow φ₀ s) x‖
      ≤ (∫ y : E, (heatKernelDerivRatioBound E τ (x - y)) ^ q' *
            heatKernel τ (x - y) * ψ₀ y) ^ (1 / q') * (heatFlow φ₀ s x) ^ (1 - 1 / q') := hlem
    _ ≤ (K₀ ^ (1 / q') * (heatFlow φ₀ (2 * t) x) ^ (1 / q')) *
          (heatFlow φ₀ s x) ^ (1 - 1 / q') :=
        mul_le_mul_of_nonneg_right hint_rpow (rpow_nonneg (heatFlow_nonneg hφ hs_pos x) _)
    _ = K₀ ^ (1 / q') * (heatFlow φ₀ s x) ^ (1 - 1 / q') *
          (heatFlow φ₀ (2 * t) x) ^ (1 / q') := by ring

end HeatFlowSemigroup

section TransformedDensityTimeDerivs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma norm_gradient_transformedDensity_eq {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ)
    {s : ℝ} (hs : 0 < s) (x : E) :
    ‖∇ (transformedDensity δ φ₀ s) x‖ =
      (1 / (1 + δ)) * (heatFlow φ₀ s x) ^ (1 / (1 + δ) - 1) *
        ‖iteratedFDeriv ℝ 1 (heatFlow φ₀ s) x‖ := by
  set r := (1 : ℝ) / (1 + δ)
  have h1d_pos : 0 < 1 + δ := by linarith
  have _hr_pos : 0 < r := one_div_pos.mpr h1d_pos
  set φ := heatFlow φ₀ s
  have hφ_pos : 0 < φ x := heatFlow_pos hφ hs x
  have hφ_cd : ContDiff ℝ 1 φ :=
    (contDiff_heatFlow hφ.integrable hs).of_le (WithTop.coe_le_coe.mpr le_top)
  have hgrad_eq : ∇ (transformedDensity δ φ₀ s) x = (r * (φ x) ^ (r - 1)) • ∇ φ x := by
    have h1 := Real.hasDerivAt_rpow_const (p := r) (Or.inl hφ_pos.ne')
    have hd := (hφ_cd.differentiable one_ne_zero) x
    have hc := h1.comp_hasFDerivAt x hd.hasFDerivAt
    change ∇ ((fun z : ℝ ↦ z ^ r) ∘ φ) x = _
    simp [gradient, hc.fderiv, map_smul]
  rw [hgrad_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    gradient, LinearIsometryEquiv.norm_map, norm_iteratedFDeriv_one]

private lemma abs_laplacian_transformedDensity_le {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ)
    {s : ℝ} (hs : 0 < s) (x : E) :
    |Δ (transformedDensity δ φ₀ s) x| ≤
      (finrank ℝ E : ℝ) *
        ((1 / (1 + δ)) * (heatFlow φ₀ s x) ^ (1 / (1 + δ) - 1) *
            ‖iteratedFDeriv ℝ 2 (heatFlow φ₀ s) x‖ +
          |(1 / (1 + δ)) * (1 / (1 + δ) - 1)| * (heatFlow φ₀ s x) ^ (1 / (1 + δ) - 2) *
            ‖iteratedFDeriv ℝ 1 (heatFlow φ₀ s) x‖ ^ 2) := by
  set r := (1 : ℝ) / (1 + δ)
  have h1d_pos : 0 < 1 + δ := by linarith
  have hr_pos : 0 < r := one_div_pos.mpr h1d_pos
  set d := (finrank ℝ E : ℝ)
  set φ := heatFlow φ₀ s
  have hφ_pos : 0 < φ x := heatFlow_pos hφ hs x
  have hφ_cd : ContDiff ℝ 2 φ :=
    (contDiff_heatFlow hφ.integrable hs).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [← Real.norm_eq_abs, laplacian_eq_traceL_iteratedFDeriv]
  simp only [sum_apply, ContinuousMultilinearMap.apply_apply]
  set b := stdOrthonormalBasis ℝ E
  calc ‖∑ i : Fin (finrank ℝ E),
        iteratedFDeriv ℝ 2 (transformedDensity δ φ₀ s) x ![b i, b i]‖
      ≤ ∑ i : Fin (finrank ℝ E),
          ‖iteratedFDeriv ℝ 2 (transformedDensity δ φ₀ s) x ![b i, b i]‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin (finrank ℝ E),
          (r * (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖ +
            |r * (r - 1)| * (φ x) ^ (r - 2) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hfun : transformedDensity δ φ₀ s = fun y : E ↦ (φ y) ^ r := rfl
        rw [hfun, iteratedFDeriv_two_rpow_apply hφ_cd hφ_pos r (b i) (b i), Real.norm_eq_abs]
        have hd2_i : |iteratedFDeriv ℝ 2 φ x ![b i, b i]| ≤ ‖iteratedFDeriv ℝ 2 φ x‖ := by
          simpa [Fin.prod_univ_two, b.norm_eq_one i] using
            (iteratedFDeriv ℝ 2 φ x).le_opNorm ![b i, b i]
        have hd1_i : |fderiv ℝ φ x (b i)| ≤ ‖iteratedFDeriv ℝ 1 φ x‖ := by
          rw [norm_iteratedFDeriv_one]
          simpa [b.norm_eq_one i] using (fderiv ℝ φ x).le_opNorm (b i)
        calc |r * (φ x) ^ (r - 1) * iteratedFDeriv ℝ 2 φ x ![b i, b i] +
              r * (r - 1) * (φ x) ^ (r - 2) * fderiv ℝ φ x (b i) * fderiv ℝ φ x (b i)|
            ≤ |r * (φ x) ^ (r - 1) * iteratedFDeriv ℝ 2 φ x ![b i, b i]| +
                |r * (r - 1) * (φ x) ^ (r - 2) * fderiv ℝ φ x (b i) * fderiv ℝ φ x (b i)| :=
              abs_add_le _ _
          _ = r * (φ x) ^ (r - 1) * |iteratedFDeriv ℝ 2 φ x ![b i, b i]| +
                |r * (r - 1)| * (φ x) ^ (r - 2) * |fderiv ℝ φ x (b i)| *
                  |fderiv ℝ φ x (b i)| := by
              simp only [abs_mul, abs_of_pos hr_pos, abs_of_pos (rpow_pos_of_pos hφ_pos _)]
          _ ≤ r * (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖ +
                |r * (r - 1)| * (φ x) ^ (r - 2) * ‖iteratedFDeriv ℝ 1 φ x‖ *
                  ‖iteratedFDeriv ℝ 1 φ x‖ := by gcongr
          _ = r * (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖ +
                |r * (r - 1)| * (φ x) ^ (r - 2) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2 := by ring
    _ = d * (r * (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖ +
          |r * (r - 1)| * (φ x) ^ (r - 2) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2) := by
        simp [d, mul_add]

/-- Uniform-in-$s$ $L^2$ domination of $u_s$, $\|\nabla u_s\|$, $\Delta u_s$, and
$\|\nabla u_s\|^2 / u_s$ for $s \in B(t, t/2)$ when $-1 < \delta \le 1$ and $t > 0$. -/
theorem exists_s_uniform_transformedDensity_sq_bounds {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ∃ H₀ H₁ H₂ Hq : E → ℝ,
      Integrable H₀ volume ∧ Integrable H₁ volume ∧ Integrable H₂ volume ∧ Integrable Hq volume ∧
      ∀ s ∈ ball t (t / 2), ∀ x : E,
        (transformedDensity δ φ₀ s x) ^ 2 ≤ H₀ x ∧
        ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 ≤ H₁ x ∧
        (Δ (transformedDensity δ φ₀ s) x) ^ 2 ≤ H₂ x ∧
        (‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 / transformedDensity δ φ₀ s x) ^ 2 ≤ Hq x := by
  set r := (1 : ℝ) / (1 + δ)
  have h1d_pos : 0 < 1 + δ := by linarith
  have ht32 : 0 < 3 * t / 2 := by positivity
  set d := (finrank ℝ E : ℝ)
  set C_φ := (5 : ℝ) ^ (d / 2)
  set M := (4 * π * (t / 4)) ^ (-d / 2)
  have _hM_pos : 0 < M := by positivity
  have hφ_sup : ∀ s ∈ ball t (t / 2), ∀ x : E, heatFlow φ₀ s x ≤ M := by
    intro s hs x
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs_pos : 0 < s := by linarith
    calc heatFlow φ₀ s x
        ≤ (4 * π * s) ^ (-d / 2) := heatFlow_le hφ hs_pos x
      _ ≤ (4 * π * (t / 4)) ^ (-d / 2) :=
          rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  have h2r_ge1 : 1 ≤ 2 * r := by
    dsimp only [r]
    rw [show 2 * ((1 : ℝ) / (1 + δ)) = 2 / (1 + δ) by ring, one_le_div h1d_pos]
    linarith
  set H₀ : E → ℝ := fun x ↦ C_φ ^ (2 * r) * (heatFlow φ₀ (3 * t / 2) x) ^ (2 * r)
  have hH₀_int : Integrable H₀ volume :=
    (integrable_heatFlow_rpow hφ ht32 h2r_ge1).const_mul _
  obtain ⟨G₁₂, _, hG₁₂_int, hG₁₂_bd⟩ :=
    exists_s_uniform_deriv_heatFlow_bound hφ ht (q' := 2) (m :=
      1) (by norm_num) le_rfl (by norm_num)
  obtain ⟨G₂₂, _, hG₂₂_int, hG₂₂_bd⟩ :=
    exists_s_uniform_deriv_heatFlow_bound hφ ht (q' := 2) (m := 2)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨G₁₄, _, hG₁₄_int, hG₁₄_bd⟩ :=
    exists_s_uniform_deriv_heatFlow_bound hφ ht (q' := 4) (m :=
      1) (by norm_num) le_rfl (by norm_num)
  set α := (1 - δ) / (2 * (1 + δ))
  have _hα_nn : 0 ≤ α := div_nonneg (by linarith) (by positivity)
  set M_α := M ^ (2 * α)
  have hexp1 : r - 1 + (1 : ℝ) / 2 = α := by
    have h1d_ne : 1 + δ ≠ 0 := h1d_pos.ne'
    dsimp only [r, α]; field_simp; ring
  have hexp2 : r - 2 + (3 : ℝ) / 4 * ((2 : ℕ) : ℝ) = α := by
    have h1d_ne : 1 + δ ≠ 0 := h1d_pos.ne'
    rw [show r - 2 + (3 : ℝ) / 4 * ((2 : ℕ) : ℝ) = r - 1 / 2 by ring]
    dsimp only [r, α]; field_simp; ring
  have h12_sq : Integrable (fun x : E ↦ (G₁₂ x) ^ 2) volume := by
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hG₁₂_int
  have h22_sq : Integrable (fun x : E ↦ (G₂₂ x) ^ 2) volume := by
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hG₂₂_int
  have h14_pow4 : Integrable (fun x : E ↦ (G₁₄ x) ^ 4) volume := by
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hG₁₄_int
  set H₁ : E → ℝ := fun x ↦ (r ^ 2 * M_α) * (G₁₂ x) ^ 2
  set Hq : E → ℝ := fun x ↦ (r ^ 4 * M_α) * (G₁₄ x) ^ 4
  set H₂ : E → ℝ := fun x ↦
    2 * d ^ 2 * r ^ 2 * M_α * (G₂₂ x) ^ 2 + 2 * d ^ 2 * (r * (r - 1)) ^ 2 * M_α * (G₁₄ x) ^ 4
  refine ⟨H₀, H₁, H₂, Hq, hH₀_int, h12_sq.const_mul _,
    (h22_sq.const_mul _).add (h14_pow4.const_mul _), h14_pow4.const_mul _, fun s hs x ↦ ?_⟩
  have hs_ball := hs
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs_ball
  have hs_pos : 0 < s := by linarith
  set φ := heatFlow φ₀ s
  have hφ_pos : 0 < φ x := heatFlow_pos hφ hs_pos x
  have hφ_pow_α : (φ x) ^ (2 * α) ≤ M_α :=
    rpow_le_rpow hφ_pos.le (hφ_sup s hs x) (by positivity)
  have hpow_α : ((φ x) ^ α) ^ 2 = (φ x) ^ (2 * α) := by
    rw [← Real.rpow_natCast ((φ x) ^ α), ← Real.rpow_mul hφ_pos.le, Nat.cast_ofNat, mul_comm α 2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transformedDensity_apply, ← Real.rpow_natCast, ← Real.rpow_mul hφ_pos.le,
      Nat.cast_ofNat, mul_comm r 2]
    calc (φ x) ^ (2 * r)
        ≤ (C_φ * heatFlow φ₀ (3 * t / 2) x) ^ (2 * r) :=
          rpow_le_rpow hφ_pos.le (heatFlow_loc_le_three_half hφ ht hs x) (by positivity)
      _ = H₀ x := Real.mul_rpow (by positivity) (heatFlow_nonneg hφ ht32 x)
  · have hd1 := hG₁₂_bd s hs x
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hd1
    have h1 : ‖∇ (transformedDensity δ φ₀ s) x‖ ≤ r * (φ x) ^ α * G₁₂ x := by
      rw [norm_gradient_transformedDensity_eq hφ hδ0 hs_pos x]
      calc r * (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 1 φ x‖
          ≤ r * (φ x) ^ (r - 1) * ((φ x) ^ ((1 : ℝ) / 2) * G₁₂ x) := by gcongr
        _ = r * ((φ x) ^ (r - 1) * (φ x) ^ ((1 : ℝ) / 2)) * G₁₂ x := by ring
        _ = r * (φ x) ^ α * G₁₂ x := by rw [← Real.rpow_add hφ_pos, hexp1]
    calc ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2
        ≤ (r * (φ x) ^ α * G₁₂ x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = r ^ 2 * (φ x) ^ (2 * α) * (G₁₂ x) ^ 2 := by rw [← hpow_α]; ring
      _ ≤ H₁ x := by dsimp only [H₁]; gcongr
  · have hd2 := hG₂₂_bd s hs x
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hd2
    have hd1 := hG₁₄_bd s hs x
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hd1
    have ht1 : r * (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖ ≤ r * (φ x) ^ α * G₂₂ x := by
      calc r * (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖
          ≤ r * (φ x) ^ (r - 1) * ((φ x) ^ ((1 : ℝ) / 2) * G₂₂ x) := by gcongr
        _ = r * ((φ x) ^ (r - 1) * (φ x) ^ ((1 : ℝ) / 2)) * G₂₂ x := by ring
        _ = r * (φ x) ^ α * G₂₂ x := by rw [← Real.rpow_add hφ_pos, hexp1]
    have ht2 : |r * (r - 1)| * (φ x) ^ (r - 2) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2 ≤
        |r * (r - 1)| * (φ x) ^ α * (G₁₄ x) ^ 2 := by
      calc |r * (r - 1)| * (φ x) ^ (r - 2) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2
          ≤ |r * (r - 1)| * (φ x) ^ (r - 2) * ((φ x) ^ ((3 : ℝ) / 4) * G₁₄ x) ^ 2 := by gcongr
        _ = |r * (r - 1)| * ((φ x) ^ (r - 2) * ((φ x) ^ ((3 : ℝ) / 4)) ^ 2) *
              (G₁₄ x) ^ 2 := by ring
        _ = |r * (r - 1)| * (φ x) ^ α * (G₁₄ x) ^ 2 := by
            rw [← Real.rpow_natCast ((φ x) ^ ((3 : ℝ) / 4)), ← Real.rpow_mul hφ_pos.le,
              ← Real.rpow_add hφ_pos, hexp2]
    have hlap_le : |Δ (transformedDensity δ φ₀ s) x| ≤
        d * r * (φ x) ^ α * G₂₂ x + d * |r * (r - 1)| * (φ x) ^ α * (G₁₄ x) ^ 2 := by
      calc |Δ (transformedDensity δ φ₀ s) x|
          ≤ d * (r * (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖ +
              |r * (r - 1)| * (φ x) ^ (r - 2) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2) :=
            abs_laplacian_transformedDensity_le hφ hδ0 hs_pos x
        _ ≤ d * (r * (φ x) ^ α * G₂₂ x + |r * (r - 1)| * (φ x) ^ α * (G₁₄ x) ^ 2) := by gcongr
        _ = d * r * (φ x) ^ α * G₂₂ x + d * |r * (r - 1)| * (φ x) ^ α * (G₁₄ x) ^ 2 := by ring
    set A := d * r * (φ x) ^ α * G₂₂ x
    set B := d * |r * (r - 1)| * (φ x) ^ α * (G₁₄ x) ^ 2
    have hAB : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - B)]
    have hA2 : A ^ 2 ≤ d ^ 2 * r ^ 2 * M_α * (G₂₂ x) ^ 2 := by
      calc A ^ 2 = d ^ 2 * r ^ 2 * (φ x) ^ (2 * α) * (G₂₂ x) ^ 2 := by
            dsimp only [A]; rw [← hpow_α]; ring
        _ ≤ d ^ 2 * r ^ 2 * M_α * (G₂₂ x) ^ 2 := by gcongr
    have hB2 : B ^ 2 ≤ d ^ 2 * (r * (r - 1)) ^ 2 * M_α * (G₁₄ x) ^ 4 := by
      calc B ^ 2 = d ^ 2 * (r * (r - 1)) ^ 2 * (φ x) ^ (2 * α) * (G₁₄ x) ^ 4 := by
            dsimp only [B]; rw [← hpow_α]; ring_nf; rw [sq_abs]; ring
        _ ≤ d ^ 2 * (r * (r - 1)) ^ 2 * M_α * (G₁₄ x) ^ 4 := by gcongr
    calc (Δ (transformedDensity δ φ₀ s) x) ^ 2
        = |Δ (transformedDensity δ φ₀ s) x| ^ 2 := (sq_abs _).symm
      _ ≤ (A + B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlap_le 2
      _ ≤ 2 * A ^ 2 + 2 * B ^ 2 := hAB
      _ ≤ H₂ x := by dsimp only [H₂]; linarith
  · have hd1 := hG₁₄_bd s hs x
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hd1
    have hquot_le : ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 / transformedDensity δ φ₀ s x ≤
        r ^ 2 * (φ x) ^ α * (G₁₄ x) ^ 2 := by
      rw [norm_gradient_transformedDensity_eq hφ hδ0 hs_pos x, transformedDensity_apply]
      have hpow_div : ((φ x) ^ (r - 1)) ^ 2 / (φ x) ^ r = (φ x) ^ (r - 2) := by
        rw [← Real.rpow_natCast ((φ x) ^ (r - 1)), ← Real.rpow_mul hφ_pos.le,
          ← Real.rpow_sub hφ_pos]
        congr 1; norm_num; ring
      calc (r * (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 1 φ x‖) ^ 2 / (φ x) ^ r
          = r ^ 2 * (((φ x) ^ (r - 1)) ^ 2 / (φ x) ^ r) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2 := by ring
        _ = r ^ 2 * (φ x) ^ (r - 2) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2 := by rw [hpow_div]
        _ ≤ r ^ 2 * (φ x) ^ (r - 2) * ((φ x) ^ ((3 : ℝ) / 4) * G₁₄ x) ^ 2 := by gcongr
        _ = r ^ 2 * ((φ x) ^ (r - 2) * ((φ x) ^ ((3 : ℝ) / 4)) ^ 2) * (G₁₄ x) ^ 2 := by ring
        _ = r ^ 2 * (φ x) ^ α * (G₁₄ x) ^ 2 := by
            rw [← Real.rpow_natCast ((φ x) ^ ((3 : ℝ) / 4)), ← Real.rpow_mul hφ_pos.le,
              ← Real.rpow_add hφ_pos, hexp2]
    calc (‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 / transformedDensity δ φ₀ s x) ^ 2
        ≤ (r ^ 2 * (φ x) ^ α * (G₁₄ x) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (transformedDensity_nonneg hφ δ hs_pos x))
            hquot_le 2
      _ = r ^ 4 * (φ x) ^ (2 * α) * (G₁₄ x) ^ 4 := by rw [← hpow_α]; ring
      _ ≤ Hq x := by dsimp only [Hq]; gcongr

/-- Uniform-in-$s$ doubled-time pointwise $L^2$ domination of $u_s$, $\|\nabla u_s\|$, $\Delta u_s$,
and $\|\nabla u_s\|^2 / u_s$ for $s \in B(t, t/2)$ when $\delta > 0$ and $t > 0$. -/
theorem exists_s_uniform_transformedDensity_sq_bounds_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ : 0 < δ)
    {t : ℝ} (ht : 0 < t) :
    ∃ C > 0, ∀ s ∈ ball t (t / 2), ∀ x : E,
      (transformedDensity δ φ₀ s x) ^ 2 ≤ C * (transformedDensity δ φ₀ (2 * t) x) ^ 2 ∧
      ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 ≤ C * (transformedDensity δ φ₀ (2 * t) x) ^ 2 ∧
      (Δ (transformedDensity δ φ₀ s) x) ^ 2 ≤ C * (transformedDensity δ φ₀ (2 * t) x) ^ 2 ∧
      (‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 / transformedDensity δ φ₀ s x) ^ 2 ≤
        C * (transformedDensity δ φ₀ (2 * t) x) ^ 2 := by
  have ht32 : 0 < 3 * t / 2 := by positivity
  have h2t : 0 < 2 * t := by positivity
  set r := (1 : ℝ) / (1 + δ)
  have hδ0 : -1 < δ := by linarith
  have h1d_pos : 0 < 1 + δ := by linarith
  have h1d_gt : 1 < 1 + δ := by linarith
  have h2d_gt : 1 < 2 * (1 + δ) := by linarith
  have hr_pos : 0 < r := one_div_pos.mpr h1d_pos
  set d := (finrank ℝ E : ℝ)
  obtain ⟨M₀, hM₀, hKM₀⟩ := exists_heatKernel_one_add_norm_pow_le_heatKernel (E := E) ht32
    (by linarith : 3 * t / 2 < 2 * t) 0
  set C_φ : ℝ := 5 ^ (d / 2) * M₀
  have hφ32_le : ∀ x : E, heatFlow φ₀ (3 * t / 2) x ≤ M₀ * heatFlow φ₀ (2 * t) x := by
    intro x
    have hint_dom : Integrable (fun y : E ↦ M₀ * heatKernel (2 * t) (x - y) * φ₀ y) volume := by
      set M₂ := M₀ * (4 * π * (2 * t)) ^ (-d / 2)
      refine Integrable.mono' (hφ.integrable.const_mul M₂) ?_ (Eventually.of_forall fun y ↦ ?_)
      · exact ((continuous_const.mul ((contDiff_heatKernel (2 * t) (k := 0)).continuous.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
          hφ.integrable.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (mul_nonneg hM₀.le (heatKernel_pos h2t _).le) (hφ.nonneg y))]
        calc M₀ * heatKernel (2 * t) (x - y) * φ₀ y
            ≤ M₀ * (4 * π * (2 * t)) ^ (-d / 2) * φ₀ y :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (heatKernel_le h2t _) hM₀.le) (hφ.nonneg y)
          _ = M₂ * φ₀ y := rfl
    have hmono := integral_mono_of_nonneg
      (Eventually.of_forall fun y ↦ mul_nonneg (heatKernel_pos ht32 _).le (hφ.nonneg y))
      hint_dom (Eventually.of_forall fun y ↦ by
        have hK := hKM₀ (x - y)
        rw [pow_zero, one_mul] at hK
        calc heatKernel (3 * t / 2) (x - y) * φ₀ y
            ≤ (M₀ * heatKernel (2 * t) (x - y)) * φ₀ y :=
              mul_le_mul_of_nonneg_right hK (hφ.nonneg y)
          _ = M₀ * heatKernel (2 * t) (x - y) * φ₀ y := by ring)
    have hrhs_eq : ∫ y : E, M₀ * heatKernel (2 * t) (x - y) * φ₀ y =
        M₀ * heatFlow φ₀ (2 * t) x := by
      rw [heatFlow_apply, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      ring
    rw [heatFlow_apply]
    exact hmono.trans_eq hrhs_eq
  obtain ⟨C₁, _hC₁, hbd₁⟩ :=
    exists_s_uniform_deriv_heatFlow_le_two_mul hφ ht h1d_gt le_rfl (by norm_num)
  obtain ⟨C₂, _hC₂, hbd₂⟩ :=
    exists_s_uniform_deriv_heatFlow_le_two_mul hφ ht h1d_gt (m := 2) (by norm_num) (by norm_num)
  obtain ⟨C₃, _hC₃, hbd₃⟩ :=
    exists_s_uniform_deriv_heatFlow_le_two_mul hφ ht h2d_gt le_rfl (by norm_num)
  set C : ℝ := max (C_φ ^ (2 * r))
    (max ((r * C₁) ^ 2)
      (max ((d * r * C₂ + d * |r * (r - 1)| * C₃ ^ 2) ^ 2) ((r ^ 2 * C₃ ^ 2) ^ 2)))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < C_φ ^ (2 * r)) (le_max_left _ _)
  refine ⟨C, hC_pos, fun s hs x ↦ ?_⟩
  have hs_ball := hs
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs_ball
  have hs_pos : 0 < s := by linarith
  set φ := heatFlow φ₀ s
  set φ₂ := heatFlow φ₀ (2 * t)
  set u₂ := transformedDensity δ φ₀ (2 * t) x
  have hφ_pos : 0 < φ x := heatFlow_pos hφ hs_pos x
  have hφ₂_nn : 0 ≤ φ₂ x := heatFlow_nonneg hφ h2t x
  have hu₂_sq_nn : 0 ≤ u₂ ^ 2 := sq_nonneg u₂
  have hφ_le_2t : φ x ≤ C_φ * φ₂ x := by
    calc φ x ≤ 5 ^ (d / 2) * heatFlow φ₀ (3 * t / 2) x := heatFlow_loc_le_three_half hφ ht hs x
      _ ≤ 5 ^ (d / 2) * (M₀ * φ₂ x) := mul_le_mul_of_nonneg_left (hφ32_le x) (by positivity)
      _ = C_φ * φ₂ x := by dsimp only [C_φ]; ring
  have hD1_u : (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 1 φ x‖ ≤ C₁ * u₂ := by
    calc (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 1 φ x‖
        ≤ (φ x) ^ (r - 1) *
            (C₁ * (φ x) ^ (1 - 1 / (1 + δ)) * (φ₂ x) ^ (1 / (1 + δ))) :=
          mul_le_mul_of_nonneg_left (hbd₁ s hs x) (rpow_nonneg hφ_pos.le _)
      _ = C₁ * ((φ x) ^ (r - 1) * (φ x) ^ (1 - r)) * u₂ := by
          dsimp only [u₂]
          rw [transformedDensity_apply]
          dsimp only [r]
          ring
      _ = C₁ * u₂ := by
          rw [← Real.rpow_add hφ_pos, show r - 1 + (1 - r) = 0 by ring, Real.rpow_zero, mul_one]
  have hD2_u : (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖ ≤ C₂ * u₂ := by
    calc (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖
        ≤ (φ x) ^ (r - 1) *
            (C₂ * (φ x) ^ (1 - 1 / (1 + δ)) * (φ₂ x) ^ (1 / (1 + δ))) :=
          mul_le_mul_of_nonneg_left (hbd₂ s hs x) (rpow_nonneg hφ_pos.le _)
      _ = C₂ * ((φ x) ^ (r - 1) * (φ x) ^ (1 - r)) * u₂ := by
          dsimp only [u₂]
          rw [transformedDensity_apply]
          dsimp only [r]
          ring
      _ = C₂ * u₂ := by
          rw [← Real.rpow_add hφ_pos, show r - 1 + (1 - r) = 0 by ring, Real.rpow_zero, mul_one]
  have hD1_sq_u : (φ x) ^ (r - 2) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2 ≤ C₃ ^ 2 * u₂ := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hbd₃ s hs x) 2
    have hp1 : ((φ x) ^ (1 - 1 / (2 * (1 + δ)))) ^ 2 = (φ x) ^ (2 - r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hφ_pos.le]
      congr 1
      dsimp only [r]
      norm_num
      ring
    have hp2 : ((φ₂ x) ^ (1 / (2 * (1 + δ)))) ^ 2 = u₂ := by
      dsimp only [u₂]
      rw [transformedDensity_apply, ← Real.rpow_natCast, ← Real.rpow_mul hφ₂_nn]
      congr 1
      norm_num
      ring
    have h3_sq : ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2 ≤ C₃ ^ 2 * (φ x) ^ (2 - r) * u₂ := by
      calc ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2
          ≤ (C₃ * (φ x) ^ (1 - 1 / (2 * (1 + δ))) * (φ₂ x) ^ (1 / (2 * (1 + δ)))) ^ 2 := hsq
        _ = C₃ ^ 2 * ((φ x) ^ (1 - 1 / (2 * (1 + δ)))) ^ 2 *
              ((φ₂ x) ^ (1 / (2 * (1 + δ)))) ^ 2 := by ring
        _ = C₃ ^ 2 * (φ x) ^ (2 - r) * u₂ := by rw [hp1, hp2]
    calc (φ x) ^ (r - 2) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2
        ≤ (φ x) ^ (r - 2) * (C₃ ^ 2 * (φ x) ^ (2 - r) * u₂) :=
          mul_le_mul_of_nonneg_left h3_sq (rpow_nonneg hφ_pos.le _)
      _ = C₃ ^ 2 * ((φ x) ^ (r - 2) * (φ x) ^ (2 - r)) * u₂ := by ring
      _ = C₃ ^ 2 * u₂ := by
          rw [← Real.rpow_add hφ_pos, show r - 2 + (2 - r) = 0 by ring, Real.rpow_zero, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hu₂_sq : u₂ ^ 2 = (φ₂ x) ^ (2 * r) := by
      dsimp only [u₂]
      rw [transformedDensity_apply, ← Real.rpow_natCast, ← Real.rpow_mul hφ₂_nn,
        Nat.cast_ofNat, mul_comm r 2]
    rw [transformedDensity_apply, ← Real.rpow_natCast, ← Real.rpow_mul hφ_pos.le,
      Nat.cast_ofNat, mul_comm r 2]
    calc (φ x) ^ (2 * r)
        ≤ (C_φ * φ₂ x) ^ (2 * r) := rpow_le_rpow hφ_pos.le hφ_le_2t (by positivity)
      _ = C_φ ^ (2 * r) * (φ₂ x) ^ (2 * r) := Real.mul_rpow (by positivity) hφ₂_nn
      _ = C_φ ^ (2 * r) * u₂ ^ 2 := by rw [hu₂_sq]
      _ ≤ C * u₂ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) hu₂_sq_nn
  · have hgrad_le : ‖∇ (transformedDensity δ φ₀ s) x‖ ≤ (r * C₁) * u₂ := by
      rw [norm_gradient_transformedDensity_eq hφ hδ0 hs_pos x]
      calc r * (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 1 φ x‖
          = r * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 1 φ x‖) := by ring
        _ ≤ r * (C₁ * u₂) := mul_le_mul_of_nonneg_left hD1_u hr_pos.le
        _ = (r * C₁) * u₂ := by ring
    calc ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2
        ≤ ((r * C₁) * u₂) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
      _ = (r * C₁) ^ 2 * u₂ ^ 2 := by ring
      _ ≤ C * u₂ ^ 2 := mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_right _ _)) hu₂_sq_nn
  · have hlap_le : |Δ (transformedDensity δ φ₀ s) x| ≤
        (d * r * C₂ + d * |r * (r - 1)| * C₃ ^ 2) * u₂ := by
      have hl := abs_laplacian_transformedDensity_le hφ hδ0 hs_pos x
      calc |Δ (transformedDensity δ φ₀ s) x|
          ≤ d * (r * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖) +
              |r * (r - 1)| * ((φ x) ^ (r - 2) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2)) := by
            simpa only [mul_assoc] using hl
        _ ≤ d * (r * (C₂ * u₂) + |r * (r - 1)| * (C₃ ^ 2 * u₂)) := by gcongr
        _ = (d * r * C₂ + d * |r * (r - 1)| * C₃ ^ 2) * u₂ := by ring
    calc (Δ (transformedDensity δ φ₀ s) x) ^ 2
        = |Δ (transformedDensity δ φ₀ s) x| ^ 2 := (sq_abs _).symm
      _ ≤ ((d * r * C₂ + d * |r * (r - 1)| * C₃ ^ 2) * u₂) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hlap_le 2
      _ = (d * r * C₂ + d * |r * (r - 1)| * C₃ ^ 2) ^ 2 * u₂ ^ 2 := by ring
      _ ≤ C * u₂ ^ 2 := mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hu₂_sq_nn
  · have hquot_le : ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 / transformedDensity δ φ₀ s x ≤
        (r ^ 2 * C₃ ^ 2) * u₂ := by
      rw [norm_gradient_transformedDensity_eq hφ hδ0 hs_pos x, transformedDensity_apply]
      have hpow_div : ((φ x) ^ (r - 1)) ^ 2 / (φ x) ^ r = (φ x) ^ (r - 2) := by
        rw [← Real.rpow_natCast ((φ x) ^ (r - 1)), ← Real.rpow_mul hφ_pos.le,
          ← Real.rpow_sub hφ_pos]
        congr 1
        norm_num
        ring
      calc (r * (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 1 φ x‖) ^ 2 / (φ x) ^ r
          = r ^ 2 * (((φ x) ^ (r - 1)) ^ 2 / (φ x) ^ r) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2 := by ring
        _ = r ^ 2 * ((φ x) ^ (r - 2) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2) := by rw [hpow_div]; ring
        _ ≤ r ^ 2 * (C₃ ^ 2 * u₂) := mul_le_mul_of_nonneg_left hD1_sq_u (by positivity)
        _ = (r ^ 2 * C₃ ^ 2) * u₂ := by ring
    calc (‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 / transformedDensity δ φ₀ s x) ^ 2
        ≤ ((r ^ 2 * C₃ ^ 2) * u₂) ^ 2 := pow_le_pow_left₀
          (div_nonneg (sq_nonneg _) (transformedDensity_nonneg hφ δ hs_pos x)) hquot_le 2
      _ = (r ^ 2 * C₃ ^ 2) ^ 2 * u₂ ^ 2 := by ring
      _ ≤ C * u₂ ^ 2 := mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hu₂_sq_nn

private lemma hasDerivAt_half_integral_sq_of_dom {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ)
    {t : ℝ} (ht : 0 < t)
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    {H₀ H₁ H₂ : E → ℝ} (hH₀ : Integrable H₀ volume) (hH₁ : Integrable H₁ volume)
    (hH₂ : Integrable H₂ volume)
    (hbd : ∀ s ∈ ball t (t / 2), ∀ x : E,
      (transformedDensity δ φ₀ s x) ^ 2 ≤ H₀ x ∧
      ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 ≤ H₁ x ∧
      (Δ (transformedDensity δ φ₀ s) x) ^ 2 ≤ H₂ x) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : E, (transformedDensity δ φ₀ s x) ^ 2)
      (-(1 - δ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2) t := by
  have hδ_ne : δ ≠ -1 := by linarith
  have hball : ball t (t / 2) ∈ 𝓝 t := ball_mem_nhds t (half_pos ht)
  let F : ℝ → E → ℝ := fun s x ↦ (1 / 2 : ℝ) * (transformedDensity δ φ₀ s x) ^ 2
  let F' : ℝ → E → ℝ := fun s x ↦
    transformedDensity δ φ₀ s x *
      (Δ (transformedDensity δ φ₀ s) x +
        δ * (‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 / transformedDensity δ φ₀ s x))
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    filter_upwards [hball] with s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact (continuous_const.mul ((contDiff_transformedDensity hφ δ
      (by linarith)).continuous.pow 2)).aestronglyMeasurable
  have hint_t : Integrable (F t) volume :=
    ((hH₀.mono' ((contDiff_transformedDensity hφ δ ht).continuous.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (hbd t (Metric.mem_ball_self (half_pos ht)) x).1)).const_mul (1 / 2 : ℝ))
  have hmeas'_t : AEStronglyMeasurable (F' t) volume := by
    have hu_cd := contDiff_transformedDensity hφ δ ht
    have hgrad_cont : Continuous (∇ (transformedDensity δ φ₀ t)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu_cd.continuous_fderiv (by simp))
    have hlap_cont : Continuous (Δ (transformedDensity δ φ₀ t)) :=
      (hu_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_laplacian
    exact (hu_cd.continuous.mul (hlap_cont.add
      (continuous_const.mul ((hgrad_cont.norm.pow 2).div
        hu_cd.continuous fun x ↦ (transformedDensity_pos hφ δ ht x).ne')))).aestronglyMeasurable
  have hdom :
      Integrable (fun x : E ↦ (1 / 2 : ℝ) * H₀ x + (1 / 2 : ℝ) * H₂ x + |δ| * H₁ x) volume :=
    ((hH₀.const_mul (1 / 2 : ℝ)).add (hH₂.const_mul (1 / 2 : ℝ))).add (hH₁.const_mul |δ|)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    hball hmeas hint_t hmeas'_t
    (Eventually.of_forall fun x s hs ↦ by
      have hs' := hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
      have hs_pos : 0 < s := by linarith
      obtain ⟨hb0, hb1, hb2⟩ := hbd s hs x
      set u := transformedDensity δ φ₀ s x
      have hu_pos : 0 < u := transformedDensity_pos hφ δ hs_pos x
      have hdiv : u * (‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 / u) =
          ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 := mul_div_cancel₀ _ hu_pos.ne'
      dsimp only [F']
      rw [mul_add, ← mul_assoc, mul_comm u δ, mul_assoc δ u _, hdiv, Real.norm_eq_abs]
      calc |u * Δ (transformedDensity δ φ₀ s) x + δ * ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2|
          ≤ |u * Δ (transformedDensity δ φ₀ s) x| + |δ * ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2| :=
            abs_add_le _ _
        _ = |u| * |Δ (transformedDensity δ φ₀ s) x| +
              |δ| * ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (‖∇ (transformedDensity δ φ₀ s) x‖))]
        _ ≤ (1 / 2 : ℝ) * (u ^ 2 + (Δ (transformedDensity δ φ₀ s) x) ^ 2) +
              |δ| * ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 := by
            have h1 : |u| * |Δ (transformedDensity δ φ₀ s) x| ≤
                (1 / 2 : ℝ) * (u ^ 2 + (Δ (transformedDensity δ φ₀ s) x) ^ 2) := by
              nlinarith [sq_nonneg (|u| - |Δ (transformedDensity δ φ₀ s) x|), sq_abs u,
                sq_abs (Δ (transformedDensity δ φ₀ s) x)]
            linarith
        _ ≤ (1 / 2 : ℝ) * H₀ x + (1 / 2 : ℝ) * H₂ x + |δ| * H₁ x := by
            have h2 : |δ| * ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2 ≤ |δ| * H₁ x :=
              mul_le_mul_of_nonneg_left hb1 (abs_nonneg δ)
            linarith)
    hdom
    (Eventually.of_forall fun x s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hs_pos : 0 < s := by linarith
      have hd := hasDerivAt_transformedDensity hφ hδ_ne hs_pos x
      have hsq := (hd.pow 2).const_mul (1 / 2 : ℝ)
      convert hsq using 1
      ring)).2
  have heq_fn : (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : E, (transformedDensity δ φ₀ s x) ^ 2) =
      fun s : ℝ ↦ ∫ x : E, F s x := by
    ext s
    simp [F, integral_const_mul]
  rw [heq_fn]
  have hint_eq : ∫ x : E, F' t x = -(1 - δ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 := by
    have hpt : F' t = fun x : E ↦
        transformedDensity δ φ₀ t x * Δ (transformedDensity δ φ₀ t) x +
          δ * ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 := by
      ext x
      dsimp only [F']
      have hu_pos := transformedDensity_pos hφ δ ht x
      rw [mul_add, ← mul_assoc, mul_comm (transformedDensity δ φ₀ t x) δ,
        mul_assoc δ (transformedDensity δ φ₀ t x) _, mul_div_cancel₀ _ hu_pos.ne']
    have ht_ball : t ∈ ball t (t / 2) := Metric.mem_ball_self (half_pos ht)
    have hu_cd := contDiff_transformedDensity hφ δ ht
    have hgrad_cont : Continuous (∇ (transformedDensity δ φ₀ t)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu_cd.continuous_fderiv (by simp))
    have hint_a : Integrable (fun x : E ↦
        transformedDensity δ φ₀ t x * Δ (transformedDensity δ φ₀ t) x) volume := by
      refine Integrable.mono' ((hH₀.const_mul (1 / 2 : ℝ)).add (hH₂.const_mul (1 / 2 : ℝ)))
        (hu_cd.continuous.mul
          (hu_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_laplacian).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      obtain ⟨hb0, _, hb2⟩ := hbd t ht_ball x
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (|transformedDensity δ φ₀ t x| - |Δ (transformedDensity δ φ₀ t) x|),
        sq_abs (transformedDensity δ φ₀ t x), sq_abs (Δ (transformedDensity δ φ₀ t) x)]
    have hint_b : Integrable (fun x : E ↦ ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2) volume :=
      hH₁.mono' (hgrad_cont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖∇ (transformedDensity δ φ₀ t) x‖))]
        exact (hbd t ht_ball x).2.1)
    rw [hpt, integral_add hint_a (hint_b.const_mul δ), integral_const_mul,
      integral_transformedDensity_mul_laplacian_of_integrable hφ hδ0 h2t ht]
    ring
  rwa [hint_eq] at key

/-- **First-order temporal derivative of $\frac{1}{2}\int_E u_t^2\,dx$**:
for $-1 < \delta \le 1$, $t > 0$, and any probability density $\phi_0$,
$$\frac{d}{dt} \frac{1}{2} \int_E u_t(x)^2\,dx = -(1 - \delta) \int_E \|\nabla u_t(x)\|^2\,dx.$$ -/
theorem hasDerivAt_half_integral_sq_transformedDensity {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : E, (transformedDensity δ φ₀ s x) ^ 2)
      (-(1 - δ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2) t := by
  obtain ⟨H₀, H₁, H₂, _, hH₀, hH₁, hH₂, _, hbd⟩ :=
    exists_s_uniform_transformedDensity_sq_bounds hφ hδ0 hδ1 ht
  exact hasDerivAt_half_integral_sq_of_dom hφ hδ0 ht (Or.inl hδ1) hH₀ hH₁ hH₂
    fun s hs x ↦ ⟨(hbd s hs x).1, (hbd s hs x).2.1, (hbd s hs x).2.2.1⟩

/-- **First-order temporal derivative of $\int_E u_t^2\,dx$**:
$\frac{d}{dt} \int_E u_t(x)^2\,dx = -2(1 - \delta) \int_E \|\nabla u_t(x)\|^2\,dx$. -/
theorem hasDerivAt_integral_sq_transformedDensity {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ∫ x : E, (transformedDensity δ φ₀ s x) ^ 2)
      (-2 * (1 - δ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2) t := by
  have h := (hasDerivAt_half_integral_sq_transformedDensity hφ hδ0 hδ1 ht).const_mul 2
  convert h using 1
  · ext s
    ring
  · ring

/-- **First-order temporal derivative of $\frac{1}{2}\int_E u_t^2\,dx$ ($L^2$ transfer
version)**: for $\delta > -1$ and $t > 0$, assuming $\delta \le 1$ or
$u_{2t}^2 \in L^1(E)$,
$$\frac{d}{dt} \frac{1}{2} \int_E u_t(x)^2\,dx = -(1 - \delta) \int_E \|\nabla u_t(x)\|^2\,dx.$$ -/
theorem hasDerivAt_half_integral_sq_transformedDensity_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ)
    {t : ℝ} (ht : 0 < t)
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : E, (transformedDensity δ φ₀ s x) ^ 2)
      (-(1 - δ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2) t := by
  rcases le_or_gt δ 1 with hδ1 | hδ_gt
  · exact hasDerivAt_half_integral_sq_transformedDensity hφ hδ0 hδ1 ht
  · have hint : Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume :=
      h2t.resolve_left (not_le_of_gt hδ_gt)
    obtain ⟨C, _, hbd⟩ :=
      exists_s_uniform_transformedDensity_sq_bounds_of_integrable hφ (δ := δ) (by linarith) ht
    have hH : Integrable (fun x : E ↦ C * (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume :=
      hint.const_mul C
    exact hasDerivAt_half_integral_sq_of_dom hφ hδ0 ht (Or.inr hint) hH hH hH
      fun s hs x ↦ ⟨(hbd s hs x).1, (hbd s hs x).2.1, (hbd s hs x).2.2.1⟩

/-- **First-order temporal derivative of $\int_E u_t^2\,dx$ ($L^2$ transfer version)**:
for $\delta > -1$ and $t > 0$, assuming $\delta \le 1$ or $u_{2t}^2 \in L^1(E)$,
$$\frac{d}{dt} \int_E u_t(x)^2\,dx = -2(1 - \delta) \int_E \|\nabla u_t(x)\|^2\,dx.$$ -/
theorem hasDerivAt_integral_sq_transformedDensity_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ)
    {t : ℝ} (ht : 0 < t)
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume) :
    HasDerivAt (fun s : ℝ ↦ ∫ x : E, (transformedDensity δ φ₀ s x) ^ 2)
      (-2 * (1 - δ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2) t := by
  have h := (hasDerivAt_half_integral_sq_transformedDensity_of_integrable hφ hδ0 ht h2t).const_mul 2
  convert h using 1
  · ext s
    ring
  · ring

end TransformedDensityTimeDerivs

end Papers.arxiv_2601_12944
