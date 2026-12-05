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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2601_12944.DirichletMonotonicity

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2601_12944.HeatFlowBochner

/-!
# Concavity of Tsallis Entropy Power along the Heat Flow (Theorems 3–4, Example 5, Remark 20)

Formalization of Definition 2, Theorem 3, Theorem 4, Example 5, Remark 20, and Section 5 of
Lukang Sun, *Concavity of Tsallis Entropy and Tsallis Entropy Power along Heat
Flow* (`arXiv:2601.12944v3`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- Fisher–Dirichlet bounds: `sq_integral_norm_grad_le_integral_sq_mul_laplacian_sq`,
  `sq_integral_norm_grad_le_dim_div_four_mul_integral_sq_mul_E`.
- Derivatives (`\eqref{eqq:81}`): `hasDerivAt_tsallisEntropyPower_heatFlow_of_one_lt`,
  `hasDerivAt_deriv_tsallisEntropyPower_heatFlow_of_one_lt`,
  `hasDerivAt_tsallisEntropyPower_heatFlow_one`,
  `hasDerivAt_deriv_tsallisEntropyPower_heatFlow_one`.
- Theorem 3: `secondDeriv_tsallisEntropyPower_nonpos_shannon`,
  `tsallisEntropyPower_concave_shannon`, `costa_entropy_power_concave`,
  `secondDeriv_tsallisEntropyPower_nonpos_one_lt_two`, `tsallisEntropyPower_concave_one_lt_two`,
  `secondDeriv_tsallisEntropyPower_nonpos_two_le_three`, `tsallisEntropyPower_concave_two_lt_three`,
  `tsallisEntropyPower_concave`.
- Theorem 4, Example 5, Remark 20 & witness:
  `secondDeriv_tsallisEntropyPower_measureHeatFlow_nonpos`,
  `tsallisEntropyPower_asymptotic_concave_measure`, `tsallisEntropyPower_asymptotic_concave`,
  `tsallisEntropyReal_heatKernel_eq`, `secondDeriv_tsallisEntropyReal_heatKernel_eq`,
  `remark20_heatKernel_convex_of_lt_sub_two_div_dim`,
  `secondDeriv_tsallisEntropyPower_heatKernel_eq`, `example5_heatKernel_small_time_nonconcave`,
  `nonVacuity_entropyPower_witness`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section FisherDirichletBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma sq_integral_mul_le_integral_sq_mul_ep {f g : E → ℝ}
    (hf2 : Integrable (fun x : E ↦ (f x) ^ 2) volume)
    (hg2 : Integrable (fun x : E ↦ (g x) ^ 2) volume)
    (hfg : Integrable (fun x : E ↦ f x * g x) volume) :
    (∫ x : E, f x * g x) ^ 2 ≤ (∫ x : E, (f x) ^ 2) * ∫ x : E, (g x) ^ 2 := by
  set α : ℝ := ∫ x : E, (f x) ^ 2; set β : ℝ := ∫ x : E, f x * g x; set γ : ℝ := ∫ x : E, (g x) ^ 2
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * α - 2 * s * β + γ := fun s ↦ by
    have hnn := integral_nonneg (μ := volume) fun x ↦ sq_nonneg (s * f x - g x)
    have hrew : ∫ x : E, (s * f x - g x) ^ 2 = s ^ 2 * α - 2 * s * β + γ := by
      have hfn : (fun x : E ↦ (s * f x - g x) ^ 2) =
          fun x ↦ (s ^ 2 * (f x) ^ 2 - 2 * s * (f x * g x)) + (g x) ^ 2 := by ext x; ring
      have h1 : Integrable (fun x : E ↦ s ^ 2 * (f x) ^ 2 - 2 * s * (f x * g x)) volume :=
        (hf2.const_mul (s ^ 2)).sub (hfg.const_mul (2 * s))
      rw [hfn, integral_add h1 hg2,
        integral_sub (hf2.const_mul (s ^ 2)) (hfg.const_mul (2 * s)),
        integral_const_mul, integral_const_mul]
    linarith
  rcases eq_or_lt_of_le (integral_nonneg fun x ↦ sq_nonneg (f x) : 0 ≤ α) with hα0 | hα_pos
  · change 0 = α at hα0
    by_cases hβ0 : β = 0
    · rw [hβ0, ← hα0]; norm_num
    · have hbad := hquad ((γ + 1) / (2 * β))
      rw [← hα0, show ((γ + 1) / (2 * β)) ^ 2 * 0 - 2 * ((γ + 1) / (2 * β)) * β + γ = -1 by
        field_simp [hβ0]; ring] at hbad; linarith
  · change 0 < α at hα_pos
    have hmul := mul_le_mul_of_nonneg_left (hquad (β / α)) hα_pos.le
    rw [show α * ((β / α) ^ 2 * α - 2 * (β / α) * β + γ) = α * γ - β ^ 2 by
      field_simp [hα_pos.ne']; ring] at hmul; linarith

private lemma integrable_mul_of_sq_ep {f g : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x : E ↦ (f x) ^ 2) volume)
    (hg2 : Integrable (fun x : E ↦ (g x) ^ 2) volume) :
    Integrable (fun x : E ↦ f x * g x) volume :=
  (hf2.add hg2).mono' (hf_meas.mul hg_meas) (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]; simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)])

private lemma integrable_transformedDensity_sq_of_le_one {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦ (transformedDensity δ φ₀ t x) ^ 2) volume :=
  (integrable_heatFlow_rpow hφ ht (by rw [le_div_iff₀ (by linarith : 0 < 1 + δ)]; linarith :
    1 ≤ 2 / (1 + δ))).congr (Eventually.of_forall fun x ↦ by
    dsimp only; rw [transformedDensity_apply, ← Real.rpow_natCast,
      ← Real.rpow_mul (heatFlow_nonneg hφ ht x), Nat.cast_ofNat]; congr 1; ring)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma iteratedFDeriv_two_log_apply_ep {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    {x : E} (hx : 0 < w x) (v₁ v₂ : E) :
    iteratedFDeriv ℝ 2 (fun y : E ↦ Real.log (w y)) x ![v₁, v₂] =
      (w x)⁻¹ * iteratedFDeriv ℝ 2 w x ![v₁, v₂] -
        ((w x) ^ 2)⁻¹ * (fderiv ℝ w x v₁ * fderiv ℝ w x v₂) := by
  have hd1 := hw.differentiable (by norm_num)
  have hd2 := (hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hfd : fderiv ℝ (fun y : E ↦ Real.log (w y)) =ᶠ[𝓝 x] fun y : E ↦ (w y)⁻¹ • fderiv ℝ w y :=
    hw.continuous.continuousAt.eventually (lt_mem_nhds hx) |>.mono fun y hy ↦
      ((Real.hasDerivAt_log hy.ne').comp_hasFDerivAt y (hd1 y).hasFDerivAt).fderiv
  have hcoef : HasFDerivAt (fun y : E ↦ (w y)⁻¹) (-(w x ^ 2)⁻¹ • fderiv ℝ w x) x :=
    (hasDerivAt_inv hx.ne').comp_hasFDerivAt x (hd1 x).hasFDerivAt
  rw [iteratedFDeriv_two_apply, hfd.fderiv_eq, fderiv_fun_smul hcoef.differentiableAt (hd2 x),
    hcoef.fderiv, iteratedFDeriv_two_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma sq_mul_laplacian_log_eq {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    (hw_pos : ∀ x : E, 0 < w x) (x : E) :
    (w x) ^ 2 * Δ (fun y : E ↦ Real.log (w y)) x = w x * Δ w x - ‖∇ w x‖ ^ 2 := by
  rw [show (fun y : E ↦ Real.log (w y)) = Real.log ∘ w from rfl,
    ContDiffAt.laplacian_comp (Real.contDiffAt_log.mpr (hw_pos x).ne') hw.contDiffAt,
    Real.deriv_log (w x), show deriv (deriv Real.log) (w x) = -((w x) ^ (-2 : ℤ)) by
      rw [show deriv Real.log = fun r : ℝ ↦ r⁻¹ from funext Real.deriv_log, deriv_inv]
      simp [zpow_neg, sq],
    zpow_neg, zpow_two]
  have hw_ne : w x ≠ 0 := (hw_pos x).ne'; field_simp; ring

/-- **Cauchy–Schwarz bound `\eqref{eq:G2-UD}` (`G^2 ≤ U D`)** along
`u_t = transformedDensity δ φ₀ t`. -/
theorem sq_integral_norm_grad_le_integral_sq_mul_laplacian_sq {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    (∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2) ^ 2 ≤
      (∫ x : E, (transformedDensity δ φ₀ t x) ^ 2) *
        ∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2 := by
  set u := transformedDensity δ φ₀ t
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hu_sq := integrable_transformedDensity_sq_of_le_one hφ hδ0 hδ1 ht
  obtain ⟨hD_int, _, _⟩ :=
    integrable_transformedDensity_bochner_terms_of_integrable hφ hδ0 (Or.inl hδ1) ht
  have huD_int := integrable_mul_of_sq_ep hu_cd.continuous.aestronglyMeasurable
    (hu_cd.of_le (by norm_num)).continuous_laplacian.aestronglyMeasurable hu_sq hD_int
  rw [show (∫ x : E, ‖∇ u x‖ ^ 2) ^ 2 = (∫ x : E, u x * Δ u x) ^ 2 by
    rw [integral_transformedDensity_mul_laplacian hφ hδ0 hδ1 ht, neg_sq]]
  exact sq_integral_mul_le_integral_sq_mul_ep hu_sq hD_int huD_int

private lemma integrable_sq_mul_hessianFrobNormSq_log {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    let u := transformedDensity δ φ₀ t
    Integrable
      (fun x : E ↦ (u x) ^ 2 * hessianFrobNormSq (fun y : E ↦ Real.log (u y)) x) volume := by
  intro u; have hu2 : ContDiff ℝ 2 u := (contDiff_transformedDensity hφ δ ht).of_le (by norm_num)
  have hu_pos : ∀ x : E, 0 < u x := transformedDensity_pos hφ δ ht
  have hhess_int :=
    integrable_hessianFrobNormSq_transformedDensity_of_integrable hφ hδ0 (Or.inl hδ1) ht
  obtain ⟨_, _, hB_int⟩ :=
    integrable_transformedDensity_bochner_terms_of_integrable hφ hδ0 (Or.inl hδ1) ht
  set b := stdOrthonormalBasis ℝ E
  refine ((hhess_int.const_mul 2).add (hB_int.const_mul 2)).mono'
    ((hu2.continuous.pow 2).mul (continuous_hessianFrobNormSq
      (hu2.log fun x ↦ (hu_pos x).ne'))).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hessianFrobNormSq_nonneg _ x))]
  have hu_ne : u x ≠ 0 := (hu_pos x).ne'
  rw [hessianFrobNormSq_def, Finset.mul_sum]
  calc ∑ i : Fin (finrank ℝ E), (u x) ^ 2 * ∑ j : Fin (finrank ℝ E),
        (iteratedFDeriv ℝ 2 (fun y : E ↦ Real.log (u y)) x ![b i, b j]) ^ 2
      = ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E), (iteratedFDeriv ℝ 2 u x ![b i, b j] -
          fderiv ℝ u x (b i) * fderiv ℝ u x (b j) / u x) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [iteratedFDeriv_two_log_apply_ep hu2 (hu_pos x)]; field_simp
    _ ≤ ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E), (2 * (iteratedFDeriv ℝ 2 u x ![b i,
          b j]) ^ 2 + 2 * ((fderiv ℝ u x (b i)) ^ 2 * (fderiv ℝ u x (b j)) ^ 2 / (u x) ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          nlinarith [sq_nonneg (iteratedFDeriv ℝ 2 u x ![b i, b j] +
            fderiv ℝ u x (b i) * fderiv ℝ u x (b j) / u x),
            show (fderiv ℝ u x (b i) * fderiv ℝ u x (b j) / u x) ^ 2 =
              (fderiv ℝ u x (b i)) ^ 2 * (fderiv ℝ u x (b j)) ^ 2 / (u x) ^ 2 by ring]
    _ = 2 * hessianFrobNormSq u x + 2 * (‖∇ u x‖ ^ 4 / (u x) ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hessianFrobNormSq_def]
        have hsum2 : (∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
            (fderiv ℝ u x (b i)) ^ 2 * (fderiv ℝ u x (b j)) ^ 2 / (u x) ^ 2) =
            ‖∇ u x‖ ^ 4 / (u x) ^ 2 := by
          simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
          dsimp only [b]; rw [← norm_gradient_sq_eq_sum_fderiv_sq u x]; ring
        rw [hsum2]

/-- **Trace–Cauchy–Schwarz bound `\eqref{eq:G2-UE}` (`G^2 ≤ (d/4) U E`)** along `u_t`. -/
theorem sq_integral_norm_grad_le_dim_div_four_mul_integral_sq_mul_E {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    (∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2) ^ 2 ≤
      ((finrank ℝ E : ℝ) / 4) * (∫ x : E, (transformedDensity δ φ₀ t x) ^ 2) *
        ((∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2) +
          ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
            (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x)) := by
  set u := transformedDensity δ φ₀ t; set d := (finrank ℝ E : ℝ)
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hu2 : ContDiff ℝ 2 u := hu_cd.of_le (by norm_num)
  have hu_pos : ∀ x : E, 0 < u x := transformedDensity_pos hφ δ ht
  have hlog_cd : ContDiff ℝ 2 (fun y : E ↦ Real.log (u y)) := hu2.log fun x ↦ (hu_pos x).ne'
  have hu_sq := integrable_transformedDensity_sq_of_le_one hφ hδ0 hδ1 ht
  obtain ⟨hD_int, _, _⟩ :=
    integrable_transformedDensity_bochner_terms_of_integrable hφ hδ0 (Or.inl hδ1) ht
  have hgrad_sq_int : Integrable (fun x : E ↦ ‖∇ u x‖ ^ 2) volume :=
    (integrable_norm_iteratedFDeriv_transformedDensity_sq hφ hδ0 (Or.inl hδ1) ht (m := 1) le_rfl
      (by norm_num)).congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [norm_iteratedFDeriv_one]; congr 1
        change ‖fderiv ℝ u x‖ = ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x)‖
        rw [LinearIsometryEquiv.norm_map])
  have huD_int := integrable_mul_of_sq_ep hu_cd.continuous.aestronglyMeasurable
    hu2.continuous_laplacian.aestronglyMeasurable hu_sq hD_int
  have hlog_hess_int := integrable_sq_mul_hessianFrobNormSq_log hφ hδ0 hδ1 ht
  set g : E → ℝ := fun x ↦ u x * Δ (fun y : E ↦ Real.log (u y)) x
  have hg_pt : ∀ x : E, (g x) ^ 2 ≤
      d * ((u x) ^ 2 * hessianFrobNormSq (fun y : E ↦ Real.log (u y)) x) := fun x ↦ by
    dsimp only [g]; rw [mul_pow, mul_left_comm d ((u x) ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (laplacian_sq_le_finrank_mul_hessianFrobNormSq (fun y : E ↦ Real.log (u y)) x) (sq_nonneg _)
  have hg_sq : Integrable (fun x : E ↦ (g x) ^ 2) volume :=
    (hlog_hess_int.const_mul d).mono'
      ((hu_cd.continuous.mul hlog_cd.continuous_laplacian).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hg_pt x)
  have hfg_rew : (fun x : E ↦ u x * g x) = fun x : E ↦ u x * Δ u x - ‖∇ u x‖ ^ 2 := by
    ext x; dsimp only [g]; rw [← mul_assoc, ← sq]; exact sq_mul_laplacian_log_eq hu2 hu_pos x
  have hcs := sq_integral_mul_le_integral_sq_mul_ep hu_sq hg_sq (hfg_rew ▸ huD_int.sub hgrad_sq_int)
  rw [hfg_rew, integral_sub huD_int hgrad_sq_int,
    integral_transformedDensity_mul_laplacian hφ hδ0 hδ1 ht] at hcs
  have hE_eq := integral_hessian_sub_gradOuter_eq hφ hδ0 hδ1 ht
  have hg2_le := (integral_mono hg_sq (hlog_hess_int.const_mul d) hg_pt).trans_eq
    (by rw [integral_const_mul, ← hE_eq.2.1, ← hE_eq.1])
  set G : ℝ := ∫ x : E, ‖∇ u x‖ ^ 2
  change (-G - G) ^ 2 ≤ (∫ x : E, u x ^ 2) * ∫ x : E, g x ^ 2 at hcs
  rw [show (-G - G) ^ 2 = 4 * G ^ 2 by ring] at hcs
  linarith [mul_le_mul_of_nonneg_left hg2_le
    (integral_nonneg (μ := volume) fun x : E ↦ sq_nonneg (u x))]

end FisherDirichletBounds

section TsallisEntropyPowerDerivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma transformedDensity_sq_eq_heatFlow_rpow_ep {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq : 1 < q) {t : ℝ}
    (ht : 0 < t) :
    (fun x : E ↦ (transformedDensity (2 / q - 1) φ₀ t x) ^ 2) =
      fun x : E ↦ (heatFlow φ₀ t x) ^ q := by
  ext x; rw [transformedDensity_apply, ← Real.rpow_natCast,
    ← Real.rpow_mul (heatFlow_nonneg hφ ht x), Nat.cast_ofNat]
  congr 1; have hq0 : q ≠ 0 := by linarith
  rw [show 1 + (2 / q - 1) = 2 / q by ring]; field_simp

private lemma hasDerivAt_tsallisEntropyPower_of_entropy (hdim : 0 < finrank ℝ E)
    {ρ : ℝ → E → ℝ} {q μ t S' : ℝ}
    (hS : HasDerivAt (fun s : ℝ ↦ tsallisEntropyReal q (ρ s)) S' t) :
    HasDerivAt (fun s : ℝ ↦ tsallisEntropyPower q μ (ρ s))
      ((μ / (finrank ℝ E : ℝ)) * S' * tsallisEntropyPower q μ (ρ t)) t := by
  rw [show (fun s : ℝ ↦ tsallisEntropyPower q μ (ρ s)) =
    fun s : ℝ ↦ Real.exp ((μ / (finrank ℝ E : ℝ)) * tsallisEntropyReal q (ρ s)) from
    funext fun s ↦ tsallisEntropyPower_of_finrank_pos hdim q μ (ρ s)]
  refine ((hS.const_mul (μ / (finrank ℝ E : ℝ))).exp).congr_deriv ?_
  rw [← tsallisEntropyPower_of_finrank_pos hdim]; ring

private lemma hasDerivAt_deriv_entropyPower_aux {N G : ℝ → ℝ} {c G' t : ℝ}
    (hN : HasDerivAt N (c * N t * G t) t)
    (hG : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * G s) G' t)
    (hev : (fun s : ℝ ↦ deriv N s) =ᶠ[𝓝 t] fun s : ℝ ↦ c * (N s * G s)) :
    HasDerivAt (fun s : ℝ ↦ deriv N s) (c * (c * N t * (G t) ^ 2 + 2 * N t * G')) t := by
  have hG2 : HasDerivAt G (2 * G') t := by
    have h := hG.const_mul 2
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by ring)).congr_deriv (by ring)
  refine (((hN.mul hG2).const_mul c).congr_of_eventuallyEq hev).congr_deriv ?_; ring

/-- **First temporal derivative of Tsallis entropy power ($q > 1$)** along `heatFlow`. -/
theorem hasDerivAt_tsallisEntropyPower_heatFlow_of_one_lt (hdim : 0 < finrank ℝ E)
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq : 1 < q)
    (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ tsallisEntropyPower q μ (heatFlow φ₀ s))
      ((4 * μ / (q * (finrank ℝ E : ℝ))) * tsallisEntropyPower q μ (heatFlow φ₀ t) *
        ∫ x : E, ‖∇ (transformedDensity (2 / q - 1) φ₀ t) x‖ ^ 2) t := by
  set δ : ℝ := 2 / q - 1
  have hd_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr hdim; have hq_pos : 0 < q := by linarith
  have hδ0 : -1 < δ := by dsimp only [δ]; linarith [show 0 < 2 / q by positivity]
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]; linarith [show 2 / q ≤ 2 by rw [div_le_iff₀ hq_pos]; linarith]
  have hS := ((hasDerivAt_const t (1 : ℝ)).sub
    (hasDerivAt_integral_sq_transformedDensity hφ hδ0 hδ1 ht)).div_const (q - 1)
  have hS' : HasDerivAt (fun s : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ s))
      ((4 / q) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2) t := by
    refine (hS.congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ by
      simp only [Pi.sub_apply]; dsimp only [δ]
      rw [tsallisEntropyReal_of_ne_one hq.ne',
        transformedDensity_sq_eq_heatFlow_rpow_ep hφ hq hs])).congr_deriv ?_
    dsimp only [δ]; field_simp [hq_pos.ne', sub_ne_zero.mpr hq.ne']; ring
  refine (hasDerivAt_tsallisEntropyPower_of_entropy hdim hS').congr_deriv ?_
  field_simp [hq_pos.ne', hd_pos.ne']

/-- **Second temporal derivative of Tsallis entropy power (`\eqref{eqq:81}`, $q > 1$)**. -/
theorem hasDerivAt_deriv_tsallisEntropyPower_heatFlow_of_one_lt (hdim : 0 < finrank ℝ E)
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq : 1 < q)
    (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyPower q μ (heatFlow φ₀ τ)) s)
      ((4 * μ * (2 / q) / (finrank ℝ E : ℝ)) * tsallisEntropyPower q μ (heatFlow φ₀ t) *
        (-((∫ x : E, (Δ (transformedDensity (2 / q - 1) φ₀ t) x) ^ 2) +
            (2 / q - 1) * ∫ x : E, Δ (transformedDensity (2 / q - 1) φ₀ t) x *
              (‖∇ (transformedDensity (2 / q - 1) φ₀ t) x‖ ^ 2 /
                transformedDensity (2 / q - 1) φ₀ t x)) +
          (μ * (2 / q) / (finrank ℝ E : ℝ)) *
            (∫ x : E, ‖∇ (transformedDensity (2 / q - 1) φ₀ t) x‖ ^ 2) ^ 2)) t := by
  set δ : ℝ := 2 / q - 1; set d : ℝ := (finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr hdim; have hq_pos : 0 < q := by linarith
  have hδ0 : -1 < δ := by dsimp only [δ]; linarith [show 0 < 2 / q by positivity]
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]; linarith [show 2 / q ≤ 2 by rw [div_le_iff₀ hq_pos]; linarith]
  refine (hasDerivAt_deriv_entropyPower_aux (c := 4 * μ / (q * d))
    (N := fun s ↦ tsallisEntropyPower q μ (heatFlow φ₀ s))
    (G := fun s ↦ ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2)
    (hasDerivAt_tsallisEntropyPower_heatFlow_of_one_lt hdim hφ hq μ ht)
    (hasDerivAt_half_integral_norm_grad_sq_transformedDensity hφ hδ0 hδ1 ht)
    (Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ by
      dsimp only; rw [(hasDerivAt_tsallisEntropyPower_heatFlow_of_one_lt hdim hφ hq μ hs).deriv]
      dsimp only [δ, d]; ring)).congr_deriv ?_
  dsimp only [δ, d]; field_simp [hq_pos.ne', hd_pos.ne']; ring

/-- **First temporal derivative of Shannon entropy power ($q = 1$)** under sharp finite-entropy
integrability $\phi_s \log \phi_s \in L^1(E)$ ($s > 0$). -/
theorem hasDerivAt_tsallisEntropyPower_heatFlow_one (hdim : 0 < finrank ℝ E)
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    (hφ_ent : ∀ s : ℝ, 0 < s →
      Integrable (fun x : E ↦ heatFlow φ₀ s x * Real.log (heatFlow φ₀ s x)) volume)
    (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ tsallisEntropyPower 1 μ (heatFlow φ₀ s))
      ((4 * μ / (finrank ℝ E : ℝ)) * tsallisEntropyPower 1 μ (heatFlow φ₀ t) *
        ∫ x : E, ‖∇ (transformedDensity 1 φ₀ t) x‖ ^ 2) t := by
  have hd_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr hdim
  have hH := hasDerivAt_shannonDiffEntropy_heatFlow hφ ht (hφ_ent (2 * t) (by positivity))
  rw [densityFisherInfo_heatFlow_eq hφ ht] at hH
  refine (hasDerivAt_tsallisEntropyPower_of_entropy hdim
    (by simpa [tsallisEntropyReal_one] using hH :
      HasDerivAt (fun s : ℝ ↦ tsallisEntropyReal 1 (heatFlow φ₀ s))
        (4 * ∫ x : E, ‖∇ (transformedDensity 1 φ₀ t) x‖ ^ 2) t)).congr_deriv ?_
  field_simp [hd_pos.ne']

/-- **Second temporal derivative of Shannon entropy power (`\eqref{eqq:81}`, $q = 1$)**. -/
theorem hasDerivAt_deriv_tsallisEntropyPower_heatFlow_one (hdim : 0 < finrank ℝ E)
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    (hφ_ent : ∀ s : ℝ, 0 < s →
      Integrable (fun x : E ↦ heatFlow φ₀ s x * Real.log (heatFlow φ₀ s x)) volume)
    (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyPower 1 μ (heatFlow φ₀ τ)) s)
      ((8 * μ / (finrank ℝ E : ℝ)) * tsallisEntropyPower 1 μ (heatFlow φ₀ t) *
        (-((∫ x : E, (Δ (transformedDensity 1 φ₀ t) x) ^ 2) +
            ∫ x : E, Δ (transformedDensity 1 φ₀ t) x *
              (‖∇ (transformedDensity 1 φ₀ t) x‖ ^ 2 / transformedDensity 1 φ₀ t x)) +
          (2 * μ / (finrank ℝ E : ℝ)) *
            (∫ x : E, ‖∇ (transformedDensity 1 φ₀ t) x‖ ^ 2) ^ 2)) t := by
  set d : ℝ := (finrank ℝ E : ℝ); have hd_pos : 0 < d := Nat.cast_pos.mpr hdim
  refine (hasDerivAt_deriv_entropyPower_aux (c := 4 * μ / d)
    (N := fun s ↦ tsallisEntropyPower 1 μ (heatFlow φ₀ s))
    (G := fun s ↦ ∫ x : E, ‖∇ (transformedDensity 1 φ₀ s) x‖ ^ 2)
    (hasDerivAt_tsallisEntropyPower_heatFlow_one hdim hφ hφ_ent μ ht)
    (hasDerivAt_half_integral_norm_grad_sq_transformedDensity
      hφ (by norm_num : (-1 : ℝ) < 1) le_rfl ht)
    (Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ by
      dsimp only; rw [(hasDerivAt_tsallisEntropyPower_heatFlow_one hdim hφ hφ_ent μ hs).deriv]
      dsimp only [d]; ring)).congr_deriv ?_
  dsimp only [d]; field_simp [hd_pos.ne']; ring

end TsallisEntropyPowerDerivatives

section TheoremThree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma concaveOn_Ioi_of_one_lt (hdim : 0 < finrank ℝ E)
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀) {q μ : ℝ} (hq : 1 < q)
    (hnonpos : ∀ t : ℝ, 0 < t →
      deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyPower q μ (heatFlow φ₀ τ)) s) t ≤ 0) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyPower q μ (heatFlow φ₀ t)) :=
  concaveOn_of_deriv2_nonpos' (convex_Ioi 0)
    (fun _ ht ↦ (hasDerivAt_tsallisEntropyPower_heatFlow_of_one_lt
      hdim hφ hq μ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht ↦ (hasDerivAt_deriv_tsallisEntropyPower_heatFlow_of_one_lt
      hdim hφ hq μ ht).differentiableAt.differentiableWithinAt) hnonpos

/-- **Theorem 3 (`\label{thmm:2}`, Shannon endpoint $q = 1$, second derivative)**: for
`0 < finrank ℝ E`, $0 < \mu \le 2$, $t > 0$, and $\phi_s \log \phi_s \in L^1(E)$ ($s > 0$). -/
theorem secondDeriv_tsallisEntropyPower_nonpos_shannon (hdim : 0 < finrank ℝ E)
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    (hφ_ent : ∀ s : ℝ, 0 < s →
      Integrable (fun x : E ↦ heatFlow φ₀ s x * Real.log (heatFlow φ₀ s x)) volume)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ2 : μ ≤ 2) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyPower 1 μ (heatFlow φ₀ τ)) s) t ≤ 0 := by
  rw [(hasDerivAt_deriv_tsallisEntropyPower_heatFlow_one hdim hφ hφ_ent μ ht).deriv]
  set d : ℝ := (finrank ℝ E : ℝ); have hd_pos : 0 < d := Nat.cast_pos.mpr hdim
  set u := transformedDensity 1 φ₀ t; set G : ℝ := ∫ x : E, ‖∇ u x‖ ^ 2
  set D : ℝ := ∫ x : E, (Δ u x) ^ 2; set A : ℝ := ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)
  have hU_eq : ∫ x : E, (u x) ^ 2 = 1 := by
    rw [show (fun x : E ↦ (u x) ^ 2) = heatFlow φ₀ t from by
      ext x; dsimp only [u]; rw [transformedDensity_apply, ← Real.rpow_natCast,
        ← Real.rpow_mul (heatFlow_nonneg hφ ht x), Nat.cast_ofNat,
        show (1 : ℝ) / (1 + 1) * 2 = 1 by norm_num, Real.rpow_one],
      integral_heatFlow hφ ht]
  have hG2 := sq_integral_norm_grad_le_dim_div_four_mul_integral_sq_mul_E
    hφ (by norm_num : (-1 : ℝ) < 1) le_rfl ht
  change G ^ 2 ≤ (d / 4) * (∫ x : E, (u x) ^ 2) * (D + A) at hG2; rw [hU_eq, mul_one] at hG2
  have hE_nn := (integral_hessian_sub_gradOuter_eq hφ (by norm_num : (-1 : ℝ) < 1) le_rfl ht).2.2
  have hmul := mul_le_mul_of_nonneg_left hG2 (by positivity : 0 ≤ 2 * μ / d)
  rw [show (2 * μ / d) * ((d / 4) * (D + A)) = (μ / 2) * (D + A) by
    field_simp [hd_pos.ne']; ring] at hmul
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_pos (by positivity) (tsallisEntropyPower_pos hdim 1 μ _)).le (by nlinarith)

/-- **Theorem 3 (`\label{thmm:2}`, Shannon endpoint $q = 1$)**: concavity of
$t \mapsto N_{1,\mu}(\phi_t)$ on $(0, \infty)$ for $0 < \mu \le 2$. -/
theorem tsallisEntropyPower_concave_shannon (hdim : 0 < finrank ℝ E)
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    (hφ_ent : ∀ s : ℝ, 0 < s →
      Integrable (fun x : E ↦ heatFlow φ₀ s x * Real.log (heatFlow φ₀ s x)) volume)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ2 : μ ≤ 2) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyPower 1 μ (heatFlow φ₀ t)) :=
  concaveOn_of_deriv2_nonpos' (convex_Ioi 0)
    (fun _ ht ↦ (hasDerivAt_tsallisEntropyPower_heatFlow_one
      hdim hφ hφ_ent μ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht ↦ (hasDerivAt_deriv_tsallisEntropyPower_heatFlow_one
      hdim hφ hφ_ent μ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht ↦ secondDeriv_tsallisEntropyPower_nonpos_shannon hdim hφ hφ_ent hμ0 hμ2 ht)

/-- **Theorem 3 (`\label{thmm:2}`, Shannon endpoint $q = 1$, second derivative, finite second
moment)**. -/
theorem secondDeriv_tsallisEntropyPower_nonpos_shannon_of_hasFiniteSecondMoment
    (hdim : 0 < finrank ℝ E) {φ₀ : E → ℝ} (hφ : InformationTheory.HasFiniteSecondMoment φ₀)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ2 : μ ≤ 2) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyPower 1 μ (heatFlow φ₀ τ)) s) t ≤ 0 :=
  secondDeriv_tsallisEntropyPower_nonpos_shannon hdim hφ.isProbabilityDensity
    (fun _ hs ↦ integrable_heatFlow_mul_log_of_hasFiniteSecondMoment hφ hs) hμ0 hμ2 ht

/-- **Theorem 3 (`\label{thmm:2}`, Shannon endpoint $q = 1$, finite second moment)**. -/
theorem tsallisEntropyPower_concave_shannon_of_hasFiniteSecondMoment
    (hdim : 0 < finrank ℝ E) {φ₀ : E → ℝ} (hφ : InformationTheory.HasFiniteSecondMoment φ₀)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ2 : μ ≤ 2) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyPower 1 μ (heatFlow φ₀ t)) :=
  tsallisEntropyPower_concave_shannon hdim hφ.isProbabilityDensity
    (fun _ hs ↦ integrable_heatFlow_mul_log_of_hasFiniteSecondMoment hφ hs) hμ0 hμ2

/-- **Costa's entropy-power concavity theorem** (`q = 1`, `μ = 2`). -/
theorem costa_entropy_power_concave (hdim : 0 < finrank ℝ E)
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    (hφ_ent : ∀ s : ℝ, 0 < s →
      Integrable (fun x : E ↦ heatFlow φ₀ s x * Real.log (heatFlow φ₀ s x)) volume) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ InformationTheory.shannonEntropyPower (heatFlow φ₀ t))
      := by
  rw [show (fun t : ℝ ↦ InformationTheory.shannonEntropyPower (heatFlow φ₀ t)) =
    fun t : ℝ ↦ tsallisEntropyPower 1 2 (heatFlow φ₀ t) from
    funext fun t ↦ (tsallisEntropyPower_one_two (heatFlow φ₀ t)).symm]
  exact tsallisEntropyPower_concave_shannon hdim hφ hφ_ent (by norm_num) le_rfl

/-- **Costa's entropy-power concavity theorem (finite second moment)**. -/
theorem costa_entropy_power_concave_of_hasFiniteSecondMoment (hdim : 0 < finrank ℝ E)
    {φ₀ : E → ℝ} (hφ : InformationTheory.HasFiniteSecondMoment φ₀) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ InformationTheory.shannonEntropyPower (heatFlow φ₀ t)) :=
  costa_entropy_power_concave hdim hφ.isProbabilityDensity
    (fun _ hs ↦ integrable_heatFlow_mul_log_of_hasFiniteSecondMoment hφ hs)

private lemma secondDeriv_tsallisEntropyPower_nonpos_one_lt_two_of_integral_le
    (hdim : 0 < finrank ℝ E) {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    {q μ : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (hμ : 0 < μ) {t : ℝ} (ht : 0 < t)
    (hUt : ∫ x : E, (heatFlow φ₀ t x) ^ q ≤
      ((finrank ℝ E : ℝ) * (q - 1) + 2 * (2 - q)) / μ) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyPower q μ (heatFlow φ₀ τ)) s) t ≤ 0 := by
  rw [(hasDerivAt_deriv_tsallisEntropyPower_heatFlow_of_one_lt hdim hφ hq1 μ ht).deriv]
  set δ : ℝ := 2 / q - 1; set d : ℝ := (finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr hdim; have hq_pos : 0 < q := by linarith
  have hδ_nn : 0 ≤ δ := by
    dsimp only [δ]; linarith [show 1 ≤ 2 / q by rw [le_div_iff₀ hq_pos]; linarith]
  have hδ0 : -1 < δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith [show 2 / q ≤ 2 by rw [div_le_iff₀ hq_pos]; linarith]
  have h1mδ : 0 < 1 - δ := by
    dsimp only [δ]; linarith [show 2 / q < 2 by rw [div_lt_iff₀ hq_pos]; linarith]
  set u := transformedDensity δ φ₀ t; set U : ℝ := ∫ x : E, (u x) ^ 2
  set G : ℝ := ∫ x : E, ‖∇ u x‖ ^ 2; set D : ℝ := ∫ x : E, (Δ u x) ^ 2
  set A : ℝ := ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)
  have hU_eq : U = ∫ x : E, (heatFlow φ₀ t x) ^ q := by
    dsimp only [U, u]; rw [transformedDensity_sq_eq_heatFlow_rpow_ep hφ hq1 ht]
  have hUD := sq_integral_norm_grad_le_integral_sq_mul_laplacian_sq hφ hδ0 hδ1 ht
  have hUE := sq_integral_norm_grad_le_dim_div_four_mul_integral_sq_mul_E hφ hδ0 hδ1 ht
  change G ^ 2 ≤ U * D at hUD; change G ^ 2 ≤ (d / 4) * U * (D + A) at hUE
  have hden_pos : 0 < d * (1 - δ) + 4 * δ := by positivity
  set θ : ℝ := d * (1 - δ) / (d * (1 - δ) + 4 * δ)
  have hcomb : G ^ 2 ≤ U * ((d / (d * (1 - δ) + 4 * δ)) * (D + δ * A)) := by
    have h1 := mul_le_mul_of_nonneg_left hUD (by positivity : 0 ≤ θ)
    have h2 := mul_le_mul_of_nonneg_left hUE
      (by linarith [show θ ≤ 1 by rw [div_le_one hden_pos]; linarith] : 0 ≤ 1 - θ)
    have _hsum := add_le_add h1 h2
    have _hlhs : θ * G ^ 2 + (1 - θ) * G ^ 2 = G ^ 2 := by ring
    have hrhs : θ * (U * D) + (1 - θ) * ((d / 4) * U * (D + A)) =
        U * ((d / (d * (1 - δ) + 4 * δ)) * (D + δ * A)) := by
      dsimp only [θ]; field_simp [hden_pos.ne']; ring
    linarith
  have hDδA_nn : 0 ≤ D + δ * A := by
    rw [show D + δ * A = (1 - δ) * D + δ * (D + A) by ring]
    exact add_nonneg (mul_nonneg h1mδ.le (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg hδ_nn (integral_hessian_sub_gradOuter_eq hφ hδ0 hδ1 ht).2.2)
  have _h1pδ : 0 < 1 + δ := by linarith
  have hfac_le : μ * (1 + δ) * U / (d * (1 - δ) + 4 * δ) ≤ 1 := by
    rw [div_le_one hden_pos, ← le_div_iff₀' (by positivity : 0 < μ * (1 + δ)), hU_eq]
    refine hUt.trans_eq ?_; dsimp only [δ]; field_simp [hq_pos.ne', hμ.ne']; ring
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ μ * (1 + δ) / d)
  rw [show (μ * (1 + δ) / d) * (U * ((d / (d * (1 - δ) + 4 * δ)) * (D + δ * A))) =
    (μ * (1 + δ) * U / (d * (1 - δ) + 4 * δ)) * (D + δ * A) by
    field_simp [hd_pos.ne', hden_pos.ne']] at hmul
  have hle1 := mul_le_of_le_one_left hDδA_nn hfac_le
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_pos (by positivity) (tsallisEntropyPower_pos hdim q μ _)).le
    (by rw [show 2 / q = 1 + δ by dsimp only [δ]; ring]; linarith)

private lemma secondDeriv_tsallisEntropyPower_nonpos_two_lt_three_of_integral_le
    (hdim : 0 < finrank ℝ E) {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    {q μ : ℝ} (hq2 : 2 ≤ q) (_hq3 : q < 3) (hμ : 0 < μ) {t : ℝ} (ht : 0 < t)
    (hUt : ∫ x : E, (heatFlow φ₀ t x) ^ q ≤ ((finrank ℝ E : ℝ) * (3 - q)) / μ) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyPower q μ (heatFlow φ₀ τ)) s) t ≤ 0 := by
  rw [(hasDerivAt_deriv_tsallisEntropyPower_heatFlow_of_one_lt hdim hφ (by linarith) μ ht).deriv]
  set δ : ℝ := 2 / q - 1; set d : ℝ := (finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr hdim; have hq_pos : 0 < q := by linarith
  have hδ_le0 : δ ≤ 0 := by
    dsimp only [δ]; linarith [show 2 / q ≤ 1 by rw [div_le_iff₀ hq_pos]; linarith]
  have hδ0 : -1 < δ := by dsimp only [δ]; linarith [show 0 < 2 / q by positivity]
  have h1pδ : 0 < 1 + δ := by linarith
  set u := transformedDensity δ φ₀ t; set U : ℝ := ∫ x : E, (u x) ^ 2
  set G : ℝ := ∫ x : E, ‖∇ u x‖ ^ 2; set D : ℝ := ∫ x : E, (Δ u x) ^ 2
  set A : ℝ := ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)
  have hU_eq : U = ∫ x : E, (heatFlow φ₀ t x) ^ q := by
    dsimp only [U, u]; rw [transformedDensity_sq_eq_heatFlow_rpow_ep hφ (by linarith) ht]
  have hUD := sq_integral_norm_grad_le_integral_sq_mul_laplacian_sq hφ hδ0 (by linarith) ht
  have hA_le := integral_laplacian_mul_norm_grad_sq_div_le hφ hδ0 (by linarith) ht
  change G ^ 2 ≤ U * D at hUD; change A ≤ 3 * D at hA_le
  have hcoeff_le : (μ * (1 + δ) / d) * U ≤ 1 + 3 * δ := by
    have hU_le : U ≤ d * (1 + 3 * δ) / (μ * (1 + δ)) := by
      rw [hU_eq]; refine hUt.trans_eq ?_; dsimp only [δ]; field_simp [hq_pos.ne', hμ.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hU_le (div_nonneg (mul_nonneg hμ.le h1pδ.le) hd_pos.le)
    rwa [show (μ * (1 + δ) / d) * (d * (1 + 3 * δ) / (μ * (1 + δ))) = 1 + 3 * δ by
      field_simp [hd_pos.ne', hμ.ne', h1pδ.ne']] at hmul
  have hneg_δA : -(δ * A) ≤ -(3 * δ * D) := by nlinarith
  have hG_term : (μ * (2 / q) / d) * G ^ 2 ≤ ((μ * (1 + δ) / d) * U) * D := by
    rw [show 2 / q = 1 + δ by dsimp only [δ]; ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left hUD (div_nonneg (mul_nonneg hμ.le h1pδ.le) hd_pos.le)
  have hD_nn : 0 ≤ D := integral_nonneg (μ := volume) fun x : E ↦ sq_nonneg (Δ u x)
  have hU_term := mul_le_mul_of_nonneg_right hcoeff_le hD_nn
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_pos (by positivity) (tsallisEntropyPower_pos hdim q μ _)).le (by linarith)

/-- **Theorem 3 (`\label{thmm:2}`, $1 < q \le 2$, second derivative)**. -/
theorem secondDeriv_tsallisEntropyPower_nonpos_one_lt_two (hdim : 0 < finrank ℝ E)
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀) {q μ : ℝ}
    (hq1 : 1 < q) (hq2 : q ≤ 2) (hμ : 0 < μ)
    (hφq : Integrable (fun x : E ↦ (φ₀ x) ^ q) volume)
    (hsmall : ∫ x : E, (φ₀ x) ^ q ≤ ((finrank ℝ E : ℝ) * (q - 1) + 2 * (2 - q)) / μ)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyPower q μ (heatFlow φ₀ τ)) s) t ≤ 0 :=
  secondDeriv_tsallisEntropyPower_nonpos_one_lt_two_of_integral_le hdim hφ hq1 hq2 hμ ht
    ((integral_heatFlow_rpow_le_initial hφ hq1.le hφq ht).trans hsmall)

/-- **Theorem 3 (`\label{thmm:2}`, $1 < q \le 2$)**: concavity of $N_{q,\mu}(\phi_t)$ on
$(0, \infty)$. -/
theorem tsallisEntropyPower_concave_one_lt_two (hdim : 0 < finrank ℝ E)
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀) {q μ : ℝ}
    (hq1 : 1 < q) (hq2 : q ≤ 2) (hμ : 0 < μ)
    (hφq : Integrable (fun x : E ↦ (φ₀ x) ^ q) volume)
    (hsmall : ∫ x : E, (φ₀ x) ^ q ≤ ((finrank ℝ E : ℝ) * (q - 1) + 2 * (2 - q)) / μ) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyPower q μ (heatFlow φ₀ t)) :=
  concaveOn_Ioi_of_one_lt hdim hφ hq1 (fun _ ht ↦
    secondDeriv_tsallisEntropyPower_nonpos_one_lt_two hdim hφ hq1 hq2 hμ hφq hsmall ht)

/-- **Theorem 3 (`\label{thmm:2}`, $2 \le q < 3$, second derivative)**. -/
theorem secondDeriv_tsallisEntropyPower_nonpos_two_le_three (hdim : 0 < finrank ℝ E)
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀) {q μ : ℝ}
    (hq2 : 2 ≤ q) (hq3 : q < 3) (hμ : 0 < μ)
    (hφq : Integrable (fun x : E ↦ (φ₀ x) ^ q) volume)
    (hsmall : ∫ x : E, (φ₀ x) ^ q ≤ ((finrank ℝ E : ℝ) * (3 - q)) / μ)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyPower q μ (heatFlow φ₀ τ)) s) t ≤ 0 :=
  secondDeriv_tsallisEntropyPower_nonpos_two_lt_three_of_integral_le hdim hφ hq2 hq3 hμ ht
    ((integral_heatFlow_rpow_le_initial hφ (by linarith) hφq ht).trans hsmall)

/-- **Theorem 3 (`\label{thmm:2}`, $2 \le q < 3$)**: concavity of $N_{q,\mu}(\phi_t)$ on
$(0, \infty)$. -/
theorem tsallisEntropyPower_concave_two_lt_three (hdim : 0 < finrank ℝ E)
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀) {q μ : ℝ}
    (hq2 : 2 ≤ q) (hq3 : q < 3) (hμ : 0 < μ)
    (hφq : Integrable (fun x : E ↦ (φ₀ x) ^ q) volume)
    (hsmall : ∫ x : E, (φ₀ x) ^ q ≤ ((finrank ℝ E : ℝ) * (3 - q)) / μ) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyPower q μ (heatFlow φ₀ t)) :=
  concaveOn_Ioi_of_one_lt hdim hφ (by linarith) (fun _ ht ↦
    secondDeriv_tsallisEntropyPower_nonpos_two_le_three hdim hφ hq2 hq3 hμ hφq hsmall ht)

/-- **Theorem 3 (`\label{thmm:2}`, unified concavity of Tsallis entropy power)** across all three
regimes ($q = 1$ with $0 < \mu \le 2$, $1 < q \le 2$, and $2 \le q < 3$). -/
theorem tsallisEntropyPower_concave (hdim : 0 < finrank ℝ E)
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀) {q μ : ℝ}
    (hq1 : 1 ≤ q) (hq3 : q < 3) (hμ0 : 0 < μ)
    (hq1_ent : q = 1 → ∀ s : ℝ, 0 < s →
      Integrable (fun x : E ↦ heatFlow φ₀ s x * Real.log (heatFlow φ₀ s x)) volume)
    (hq1_mu : q = 1 → μ ≤ 2)
    (hgt1 : 1 < q → Integrable (fun x : E ↦ (φ₀ x) ^ q) volume)
    (h12 : 1 < q → q ≤ 2 →
      ∫ x : E, (φ₀ x) ^ q ≤ ((finrank ℝ E : ℝ) * (q - 1) + 2 * (2 - q)) / μ)
    (h23 : 2 ≤ q → ∫ x : E, (φ₀ x) ^ q ≤ ((finrank ℝ E : ℝ) * (3 - q)) / μ) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyPower q μ (heatFlow φ₀ t)) := by
  rcases eq_or_lt_of_le hq1 with rfl | hq_gt
  · exact tsallisEntropyPower_concave_shannon hdim hφ (hq1_ent rfl) hμ0 (hq1_mu rfl)
  · rcases le_or_gt q 2 with hq2 | hq2
    · exact tsallisEntropyPower_concave_one_lt_two hdim hφ hq_gt hq2 hμ0 (hgt1 hq_gt)
        (h12 hq_gt hq2)
    · exact tsallisEntropyPower_concave_two_lt_three hdim hφ hq2.le hq3 hμ0 (hgt1 hq_gt)
        (h23 hq2.le)

end TheoremThree

section TheoremFour

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma heatKernelLqConst_mul_threshold_rpow {d : ℕ} (hd : 0 < d) {q μ : ℝ}
    (hq1 : 1 < q) (hq3 : q < 3) (hμ : 0 < μ) :
    heatKernelLqConst d q *
        (asymptoticEntropyPowerThreshold d q μ) ^ (-(d : ℝ) * (q - 1) / 2) =
      if q ≤ 2 then ((d : ℝ) * (q - 1) + 2 * (2 - q)) / μ else ((d : ℝ) * (3 - q)) / μ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hK_pos : 0 < heatKernelLqConst d q := heatKernelLqConst_pos d (by linarith)
  have hexp : (2 / ((d : ℝ) * (q - 1))) * (-(d : ℝ) * (q - 1) / 2) = -1 := by
    field_simp [hd_pos.ne', sub_ne_zero.mpr hq1.ne']
  split_ifs with hq2
  · have _hden : 0 < (d : ℝ) * (q - 1) + 2 * (2 - q) := by
      linarith [mul_pos hd_pos (by linarith : 0 < q - 1)]
    rw [show asymptoticEntropyPowerThreshold d q μ = (μ * heatKernelLqConst d q /
        ((d : ℝ) * (q - 1) + 2 * (2 - q))) ^ (2 / ((d : ℝ) * (q - 1))) from by
        change (if q ≤ 2 then _ else _) = _; simp only [hq2, ↓reduceIte],
      ← Real.rpow_mul (by positivity), hexp, Real.rpow_neg_one, inv_div]
    field_simp [hK_pos.ne', hμ.ne']
  · have _hden : 0 < (d : ℝ) * (3 - q) := mul_pos hd_pos (by linarith)
    rw [show asymptoticEntropyPowerThreshold d q μ = (μ * heatKernelLqConst d q /
        ((d : ℝ) * (3 - q))) ^ (2 / ((d : ℝ) * (q - 1))) from by
        change (if q ≤ 2 then _ else _) = _; simp only [hq2, ↓reduceIte],
      ← Real.rpow_mul (by positivity), hexp, Real.rpow_neg_one, inv_div]
    field_simp [hK_pos.ne', hμ.ne']

private lemma measureHeatFlow_secondDeriv_setup (hdim : 0 < finrank ℝ E)
    (ν : Measure E) [IsProbabilityMeasure ν] {q μ : ℝ} (hq1 : 1 < q) (hq3 : q < 3) (hμ : 0 < μ)
    {t : ℝ} (ht_gt : asymptoticEntropyPowerThreshold (finrank ℝ E) q μ / 2 < t) :
    let T := asymptoticEntropyPowerThreshold (finrank ℝ E) q μ
    let ψ₀ := measureHeatFlow ν (T / 2)
    InformationTheory.IsProbabilityDensity ψ₀ ∧
      HasDerivAt (fun s : ℝ ↦ tsallisEntropyPower q μ (measureHeatFlow ν s))
        (deriv (fun τ : ℝ ↦ tsallisEntropyPower q μ (heatFlow ψ₀ τ)) (t - T / 2)) t ∧
      HasDerivAt (fun s : ℝ ↦ deriv (fun r : ℝ ↦ tsallisEntropyPower q μ (measureHeatFlow ν r)) s)
        (deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyPower q μ (heatFlow ψ₀ τ)) s)
          (t - T / 2)) t := by
  intro T ψ₀
  have ht0_pos : 0 < T / 2 := half_pos (asymptoticEntropyPowerThreshold_pos hdim hq1 hq3 hμ)
  have hψ := isProbabilityDensity_measureHeatFlow ν ht0_pos
  have hd1_s : ∀ s : ℝ, T / 2 < s →
      HasDerivAt (fun r : ℝ ↦ tsallisEntropyPower q μ (measureHeatFlow ν r))
        (deriv (fun τ : ℝ ↦ tsallisEntropyPower q μ (heatFlow ψ₀ τ)) (s - T / 2)) s := fun s hs ↦ by
    have hg := hasDerivAt_tsallisEntropyPower_heatFlow_of_one_lt hdim hψ hq1 μ (sub_pos.mpr hs)
    have hsub : HasDerivAt (fun r : ℝ ↦ r - T / 2) 1 s := by
      simpa using (hasDerivAt_id' s).sub_const (T / 2)
    have hcomp : HasDerivAt (fun r : ℝ ↦ tsallisEntropyPower q μ (heatFlow ψ₀ (r - T / 2)))
        (deriv (fun τ : ℝ ↦ tsallisEntropyPower q μ (heatFlow ψ₀ τ)) (s - T / 2)) s := by
      rw [hg.deriv]
      exact (hg.comp s hsub).congr_deriv (mul_one _)
    exact hcomp.congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hs) fun r hr ↦ by
        have hfun : measureHeatFlow ν r = heatFlow ψ₀ (r - T / 2) := by
          ext x; have hadd := measureHeatFlow_add ν (sub_pos.mpr hr) ht0_pos x
          rwa [sub_add_cancel] at hadd
        dsimp only; rw [hfun])
  have hg2 := hasDerivAt_deriv_tsallisEntropyPower_heatFlow_of_one_lt
    hdim hψ hq1 μ (sub_pos.mpr ht_gt)
  have hsub2 : HasDerivAt (fun r : ℝ ↦ r - T / 2) 1 t := by
    simpa using (hasDerivAt_id' t).sub_const (T / 2)
  have hcomp2 : HasDerivAt
      (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyPower q μ (heatFlow ψ₀ τ)) (s - T / 2))
      (deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyPower q μ (heatFlow ψ₀ τ)) s)
        (t - T / 2)) t := by
    rw [hg2.deriv]
    exact (hg2.comp t hsub2).congr_deriv (mul_one _)
  exact ⟨hψ, hd1_s t ht_gt, hcomp2.congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioi_mem_nhds ht_gt) fun s hs ↦ (hd1_s s hs).deriv)⟩

/-- **Theorem 4 (`\label{thm:asymptotic-power}`, pointwise second derivative)** for
$t \ge T_{d,q,\mu}$. -/
theorem secondDeriv_tsallisEntropyPower_measureHeatFlow_nonpos (hdim : 0 < finrank ℝ E)
    (ν : Measure E) [IsProbabilityMeasure ν] {q μ : ℝ} (hq1 : 1 < q) (hq3 : q < 3)
    (hμ : 0 < μ) {t : ℝ} (ht : asymptoticEntropyPowerThreshold (finrank ℝ E) q μ ≤ t) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyPower q μ (measureHeatFlow ν τ)) s)
      t ≤ 0 := by
  set T := asymptoticEntropyPowerThreshold (finrank ℝ E) q μ; set ψ₀ := measureHeatFlow ν (T / 2)
  have hT_pos : 0 < T := asymptoticEntropyPowerThreshold_pos hdim hq1 hq3 hμ
  have ht_gt : T / 2 < t := by linarith
  have hsub_pos : 0 < t - T / 2 := sub_pos.mpr ht_gt
  obtain ⟨hψ, _, hd2⟩ := measureHeatFlow_secondDeriv_setup hdim ν hq1 hq3 hμ ht_gt; rw [hd2.deriv]
  have hLq_t : ∫ x : E, (heatFlow ψ₀ (t - T / 2) x) ^ q ≤
      heatKernelLqConst (finrank ℝ E) q * T ^ (-(finrank ℝ E : ℝ) * (q - 1) / 2) := by
    rw [show heatFlow ψ₀ (t - T / 2) = measureHeatFlow ν t from by
      ext x; have hadd := measureHeatFlow_add ν hsub_pos (half_pos hT_pos) x
      rw [sub_add_cancel] at hadd; exact hadd.symm]
    refine (integral_measureHeatFlow_rpow_le ν (by linarith) hq1.le).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hT_pos ht (by
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank ℝ E))
          (by linarith : 0 ≤ q - 1)])) (heatKernelLqConst_pos _ (by linarith)).le)
  rw [heatKernelLqConst_mul_threshold_rpow hdim hq1 hq3 hμ] at hLq_t
  rcases le_or_gt q 2 with hq2 | hq2
  · simp only [hq2, ↓reduceIte] at hLq_t
    exact secondDeriv_tsallisEntropyPower_nonpos_one_lt_two_of_integral_le
      hdim hψ hq1 hq2 hμ hsub_pos hLq_t
  · simp only [not_le_of_gt hq2, ↓reduceIte] at hLq_t
    exact secondDeriv_tsallisEntropyPower_nonpos_two_lt_three_of_integral_le
      hdim hψ hq2.le hq3 hμ hsub_pos hLq_t

/-- **Theorem 4 (`\label{thm:asymptotic-power}`, probability-measure version)** on
$[T_{d,q,\mu},\infty)$. -/
theorem tsallisEntropyPower_asymptotic_concave_measure (hdim : 0 < finrank ℝ E)
    (ν : Measure E) [IsProbabilityMeasure ν] {q μ : ℝ} (hq1 : 1 < q) (hq3 : q < 3)
    (hμ : 0 < μ) :
    ConcaveOn ℝ (Set.Ici (asymptoticEntropyPowerThreshold (finrank ℝ E) q μ))
      (fun t : ℝ ↦ tsallisEntropyPower q μ (measureHeatFlow ν t)) :=
  have hT_pos := asymptoticEntropyPowerThreshold_pos hdim hq1 hq3 hμ
  concaveOn_of_deriv2_nonpos' (convex_Ici _)
    (fun _ ht ↦ (measureHeatFlow_secondDeriv_setup hdim ν hq1 hq3 hμ
      (by linarith [Set.mem_Ici.mp ht])).2.1.differentiableAt.differentiableWithinAt)
    (fun _ ht ↦ (measureHeatFlow_secondDeriv_setup hdim ν hq1 hq3 hμ
      (by linarith [Set.mem_Ici.mp ht])).2.2.differentiableAt.differentiableWithinAt)
    (fun _ ht ↦ secondDeriv_tsallisEntropyPower_measureHeatFlow_nonpos
      hdim ν hq1 hq3 hμ (Set.mem_Ici.mp ht))

/-- **Theorem 4 (`\label{thm:asymptotic-power}`, probability-density version)** on
$[T_{d,q,\mu},\infty)$. -/
theorem tsallisEntropyPower_asymptotic_concave (hdim : 0 < finrank ℝ E)
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀) {q μ : ℝ}
    (hq1 : 1 < q) (hq3 : q < 3) (hμ : 0 < μ) :
    ConcaveOn ℝ (Set.Ici (asymptoticEntropyPowerThreshold (finrank ℝ E) q μ))
      (fun t : ℝ ↦ tsallisEntropyPower q μ (heatFlow φ₀ t)) := by
  let ν : Measure E := volume.withDensity fun y : E ↦ ENNReal.ofReal (φ₀ y)
  have : IsProbabilityMeasure ν := hφ.isProbabilityMeasure_withDensity
  rw [show (fun t : ℝ ↦ tsallisEntropyPower q μ (heatFlow φ₀ t)) =
      fun t : ℝ ↦ tsallisEntropyPower q μ (measureHeatFlow ν t) from by
    ext t; congr 1; ext x
    exact (measureHeatFlow_withDensity_ofReal hφ.nonneg hφ.integrable t x).symm]
  exact tsallisEntropyPower_asymptotic_concave_measure hdim ν hq1 hq3 hμ

end TheoremFour

section ExampleFiveAndRemarkTwenty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Tsallis entropy along the heat kernel**:
$S_q(p_t) = \frac{1 - q^{-d/2}(4\pi t)^{\frac{d}{2}(1-q)}}{q - 1}$. -/
theorem tsallisEntropyReal_heatKernel_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {t : ℝ} (ht : 0 < t) :
    tsallisEntropyReal q (TauCeti.heatKernel t : E → ℝ) =
      (1 - q ^ (-(finrank ℝ E : ℝ) / 2) *
        (4 * π * t) ^ ((finrank ℝ E : ℝ) / 2 * (1 - q))) / (q - 1) := by
  have hK : heatKernelLqConst (finrank ℝ E) q =
      q ^ (-(finrank ℝ E : ℝ) / 2) * (4 * π) ^ (-(finrank ℝ E : ℝ) * (q - 1) / 2) := rfl
  rw [tsallisEntropyReal_of_ne_one hq1, integral_heatKernel_rpow_eq ht hq0, hK,
    show -(finrank ℝ E : ℝ) * (q - 1) / 2 = (finrank ℝ E : ℝ) / 2 * (1 - q) by ring,
    mul_assoc, ← Real.mul_rpow (by positivity) ht.le]

private lemma hasDerivAt_tsallisEntropyReal_heatKernel {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ tsallisEntropyReal q (TauCeti.heatKernel s : E → ℝ))
      (((finrank ℝ E : ℝ) / 2) * heatKernelLqConst (finrank ℝ E) q *
        t ^ (-(finrank ℝ E : ℝ) * (q - 1) / 2 - 1)) t := by
  set d : ℝ := (finrank ℝ E : ℝ); set K : ℝ := heatKernelLqConst (finrank ℝ E) q
  set α : ℝ := -d * (q - 1) / 2
  have hd := (((hasDerivAt_const t (1 : ℝ)).sub
    ((Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).const_mul K))).div_const (q - 1)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ by
    rw [tsallisEntropyReal_of_ne_one hq1, integral_heatKernel_rpow_eq hs hq0]
    simp only [Pi.sub_apply]; dsimp only [α, K, d])).congr_deriv ?_
  dsimp only [α]; field_simp [sub_ne_zero.mpr hq1]; ring

private lemma hasDerivAt_deriv_tsallisEntropyReal_heatKernel {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyReal q (TauCeti.heatKernel τ : E → ℝ)) s)
      (((finrank ℝ E : ℝ) / (2 * t ^ 2)) * ((finrank ℝ E : ℝ) * (1 - q) / 2 - 1) *
        q ^ (-(finrank ℝ E : ℝ) / 2) * (4 * π * t) ^ ((finrank ℝ E : ℝ) / 2 * (1 - q))) t := by
  set d : ℝ := (finrank ℝ E : ℝ); set K : ℝ := heatKernelLqConst (finrank ℝ E) q
  set α : ℝ := -d * (q - 1) / 2
  have hrpow := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl ht.ne')).const_mul ((d / 2) * K)
  refine (hrpow.congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦
    (hasDerivAt_tsallisEntropyReal_heatKernel hq0 hq1 hs).deriv)).congr_deriv ?_
  have hpow : t ^ (α - 1 - 1) = t ^ α / t ^ 2 := by
    rw [show α - 1 - 1 = α + (-2 : ℝ) by ring, Real.rpow_add ht,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast,
      div_eq_mul_inv]
  have hK : K = q ^ (-d / 2) * (4 * π) ^ (-d * (q - 1) / 2) := rfl
  have hK_eq : K * t ^ α = q ^ (-d / 2) * (4 * π * t) ^ (d / 2 * (1 - q)) := by
    dsimp only [α]; rw [hK, show -d * (q - 1) / 2 = d / 2 * (1 - q) by ring,
      mul_assoc, ← Real.mul_rpow (by positivity) ht.le]
  rw [hpow, show (d / 2) * K * ((α - 1) * (t ^ α / t ^ 2)) =
    (d / (2 * t ^ 2)) * (α - 1) * (K * t ^ α) by ring,
    show α - 1 = d * (1 - q) / 2 - 1 by dsimp only [α]; ring, hK_eq]; ring

/-- **Remark 20 (`\label{rmk:20}`, second derivative of $S_q(p_t)$)** for $q > 0$, $q \ne 1$,
and $t > 0$. -/
theorem secondDeriv_tsallisEntropyReal_heatKernel_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyReal q (TauCeti.heatKernel τ : E → ℝ)) s)
      t = ((finrank ℝ E : ℝ) / (2 * t ^ 2)) * ((finrank ℝ E : ℝ) * (1 - q) / 2 - 1) *
        q ^ (-(finrank ℝ E : ℝ) / 2) * (4 * π * t) ^ ((finrank ℝ E : ℝ) / 2 * (1 - q)) :=
  (hasDerivAt_deriv_tsallisEntropyReal_heatKernel hq0 hq1 ht).deriv

private lemma not_concaveOn_Ioi_of_strictConvexOn {f : ℝ → ℝ} {s : Set ℝ} {b : ℝ} (hb : 0 < b)
    (hsub : Set.Ioo 0 b ⊆ s) (hsc : StrictConvexOn ℝ s f) : ¬ ConcaveOn ℝ (Set.Ioi 0) f :=
  fun hconc ↦ by
  have h1 := hsc.2 (hsub ⟨by linarith, by linarith⟩) (hsub ⟨by linarith, by linarith⟩)
    (by linarith : b / 4 ≠ 3 * b / 4) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h2 := hconc.2 (show (0 : ℝ) < b / 4 by linarith) (show (0 : ℝ) < 3 * b / 4 by linarith)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h1 h2
  rw [show (1 / 2 : ℝ) * (b / 4) + (1 / 2 : ℝ) * (3 * b / 4) = b / 2 by ring] at h1 h2; linarith

/-- **Remark 20 (`\label{rmk:20}`, sub-unit non-concavity for $0 < q < 1 - 2/d$)**: $t \mapsto
S_q(p_t)$ has positive second derivative, is strictly convex, and is not concave on $(0,\infty)$. -/
theorem remark20_heatKernel_convex_of_lt_sub_two_div_dim (hdim : 0 < finrank ℝ E)
    {q : ℝ} (hq0 : 0 < q) (hq_lt : q < 1 - 2 / (finrank ℝ E : ℝ)) :
    (∀ t : ℝ, 0 < t → 0 < deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦
        tsallisEntropyReal q (TauCeti.heatKernel τ : E → ℝ)) s) t) ∧
    StrictConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyReal q (TauCeti.heatKernel t : E → ℝ)) ∧
    ¬ ConcaveOn ℝ (Set.Ioi 0)
      (fun t : ℝ ↦ tsallisEntropyReal q (TauCeti.heatKernel t : E → ℝ)) := by
  set d : ℝ := (finrank ℝ E : ℝ); have hd_pos : 0 < d := Nat.cast_pos.mpr hdim
  have hq1 : q ≠ 1 := by linarith [show 0 < 2 / d by positivity]
  have hfac_pos : 0 < d * (1 - q) / 2 - 1 := by
    linarith [(div_lt_iff₀ hd_pos).mp (by linarith : 2 / d < 1 - q)]
  have hd2_pos : ∀ t : ℝ, 0 < t → 0 < deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦
      tsallisEntropyReal q (TauCeti.heatKernel τ : E → ℝ)) s) t := fun t ht ↦ by
    rw [secondDeriv_tsallisEntropyReal_heatKernel_eq hq0 hq1 ht]; positivity
  have hsc : StrictConvexOn ℝ (Set.Ioi 0)
      (fun t : ℝ ↦ tsallisEntropyReal q (TauCeti.heatKernel t : E → ℝ)) :=
    strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
      (fun _ ht ↦ (hasDerivAt_tsallisEntropyReal_heatKernel hq0 hq1 ht).continuousAt
        |>.continuousWithinAt) hd2_pos
  exact ⟨hd2_pos, hsc, not_concaveOn_Ioi_of_strictConvexOn (by norm_num : (0 : ℝ) < 4)
    (fun _ h ↦ h.1) hsc⟩

private lemma hasDerivAt_tsallisEntropyPower_heatKernel (hdim : 0 < finrank ℝ E)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ tsallisEntropyPower q μ (TauCeti.heatKernel s : E → ℝ))
      (((μ / 2) * heatKernelLqConst (finrank ℝ E) q) *
        t ^ (-(finrank ℝ E : ℝ) * (q - 1) / 2 - 1) *
        tsallisEntropyPower q μ (TauCeti.heatKernel t : E → ℝ)) t := by
  have hd_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr hdim
  refine (hasDerivAt_tsallisEntropyPower_of_entropy hdim
    (hasDerivAt_tsallisEntropyReal_heatKernel hq0 hq1 ht)).congr_deriv ?_
  field_simp [hd_pos.ne']

private lemma hasDerivAt_deriv_tsallisEntropyPower_heatKernel (hdim : 0 < finrank ℝ E)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    let lam := (μ / 2) * heatKernelLqConst (finrank ℝ E) q
    HasDerivAt
      (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyPower q μ (TauCeti.heatKernel τ : E → ℝ)) s)
      (lam * tsallisEntropyPower q μ (TauCeti.heatKernel t : E → ℝ) *
        t ^ (-((finrank ℝ E : ℝ) * (q - 1) / 2 + 2)) *
        (lam * t ^ (-((finrank ℝ E : ℝ) * (q - 1) / 2)) -
          ((finrank ℝ E : ℝ) * (q - 1) / 2 + 1))) t := by
  intro lam; set d : ℝ := (finrank ℝ E : ℝ); set α : ℝ := -d * (q - 1) / 2
  set N : ℝ → ℝ := fun s ↦ tsallisEntropyPower q μ (TauCeti.heatKernel s : E → ℝ)
  refine (((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl ht.ne')).mul
    (hasDerivAt_tsallisEntropyPower_heatKernel hdim hq0 hq1 μ ht)).const_mul lam
    |>.congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ by
      rw [(hasDerivAt_tsallisEntropyPower_heatKernel hdim hq0 hq1 μ hs).deriv]
      simp only [Pi.mul_apply]; dsimp only [lam, α, N, d]; ring_nf)).congr_deriv ?_
  rw [show t ^ (α - 1 - 1) = t ^ (-((d * (q - 1) / 2 + 2))) by congr 1; dsimp only [α]; ring,
    show lam * ((α - 1) * t ^ (-((d * (q - 1) / 2 + 2))) * N t +
      t ^ (α - 1) * (lam * t ^ (α - 1) * N t)) = lam * N t * ((α - 1) *
      t ^ (-((d * (q - 1) / 2 + 2))) + lam * (t ^ (α - 1) * t ^ (α - 1))) by ring,
    show t ^ (α - 1) * t ^ (α - 1) = t ^ (-((d * (q - 1) / 2 + 2))) * t ^ (-(d * (q - 1) / 2)) by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; dsimp only [α]; ring,
    show α - 1 = -(d * (q - 1) / 2 + 1) by dsimp only [α]; ring]; ring

/-- **Example 5 (`mm.tex:309-319`, second derivative of $N_{q,\mu}(p_t)$)**. -/
theorem secondDeriv_tsallisEntropyPower_heatKernel_eq (hdim : 0 < finrank ℝ E)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    let lam := (μ / 2) * heatKernelLqConst (finrank ℝ E) q
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦
        tsallisEntropyPower q μ (TauCeti.heatKernel τ : E → ℝ)) s) t =
      lam * tsallisEntropyPower q μ (TauCeti.heatKernel t : E → ℝ) *
        t ^ (-((finrank ℝ E : ℝ) * (q - 1) / 2 + 2)) *
        (lam * t ^ (-((finrank ℝ E : ℝ) * (q - 1) / 2)) -
          ((finrank ℝ E : ℝ) * (q - 1) / 2 + 1)) :=
  (hasDerivAt_deriv_tsallisEntropyPower_heatKernel hdim hq0 hq1 μ ht).deriv

/-- **Example 5 (`mm.tex:309-319`, small-time non-concavity of $N_{q,\mu}(p_t)$)**: for
`0 < finrank ℝ E`, $q > 1$, and $\mu > 0$, $N_{q,\mu}(p_t)$ is strictly convex on $(0, t_*)$ and
not concave on $(0, \infty)$. -/
theorem example5_heatKernel_small_time_nonconcave (hdim : 0 < finrank ℝ E)
    {q μ : ℝ} (hq1 : 1 < q) (hμ : 0 < μ) :
    ∃ t_star > 0,
      (∀ t : ℝ, 0 < t → t < t_star → 0 < deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦
          tsallisEntropyPower q μ (TauCeti.heatKernel τ : E → ℝ)) s) t) ∧
      (∀ t : ℝ, t_star ≤ t → deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦
          tsallisEntropyPower q μ (TauCeti.heatKernel τ : E → ℝ)) s) t ≤ 0) ∧
      StrictConvexOn ℝ (Set.Ioo 0 t_star)
        (fun t : ℝ ↦ tsallisEntropyPower q μ (TauCeti.heatKernel t : E → ℝ)) ∧
      ¬ ConcaveOn ℝ (Set.Ioi 0)
        (fun t : ℝ ↦ tsallisEntropyPower q μ (TauCeti.heatKernel t : E → ℝ)) := by
  set d : ℝ := (finrank ℝ E : ℝ); have _hd_pos : 0 < d := Nat.cast_pos.mpr hdim
  set a : ℝ := d * (q - 1) / 2; have ha_pos : 0 < a := by dsimp only [a]; positivity
  set lam : ℝ := (μ / 2) * heatKernelLqConst (finrank ℝ E) q
  have hlam_pos : 0 < lam := mul_pos (half_pos hμ) (heatKernelLqConst_pos _ (by linarith))
  set t_star : ℝ := (lam / (a + 1)) ^ (1 / a)
  have ht_star_pos : 0 < t_star := Real.rpow_pos_of_pos (div_pos hlam_pos (by linarith)) _
  have hpow_star : lam * t_star ^ (-a) = a + 1 := by
    dsimp only [t_star]; rw [← Real.rpow_mul (div_pos hlam_pos (by linarith)).le,
      show (1 / a) * (-a) = -1 by field_simp [ha_pos.ne'], Real.rpow_neg_one, inv_div]
    field_simp [hlam_pos.ne']
  have hpos_small : ∀ t : ℝ, 0 < t → t < t_star → 0 < deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦
      tsallisEntropyPower q μ (TauCeti.heatKernel τ : E → ℝ)) s) t := fun t ht0 ht_lt ↦ by
    rw [secondDeriv_tsallisEntropyPower_heatKernel_eq hdim (by linarith) hq1.ne' μ ht0]
    have hlt := Real.rpow_lt_rpow_of_neg ht0 ht_lt (neg_lt_zero.mpr ha_pos)
    have hN_pos := tsallisEntropyPower_pos hdim q μ (TauCeti.heatKernel t : E → ℝ)
    have hdiff : 0 < lam * t ^ (-a) - (a + 1) := by linarith [mul_lt_mul_of_pos_left hlt hlam_pos]
    exact mul_pos (by positivity) hdiff
  have hle_large : ∀ t : ℝ, t_star ≤ t → deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦
      tsallisEntropyPower q μ (TauCeti.heatKernel τ : E → ℝ)) s) t ≤ 0 := fun t ht_ge ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le ht_star_pos ht_ge
    rw [secondDeriv_tsallisEntropyPower_heatKernel_eq hdim (by linarith) hq1.ne' μ ht0]
    have hle := Real.rpow_le_rpow_of_nonpos ht_star_pos ht_ge (neg_nonpos.mpr ha_pos.le)
    have hN_pos := tsallisEntropyPower_pos hdim q μ (TauCeti.heatKernel t : E → ℝ)
    have hdiff : lam * t ^ (-a) - (a + 1) ≤ 0 := by
      linarith [mul_le_mul_of_nonneg_left hle hlam_pos.le]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff
  have hsc : StrictConvexOn ℝ (Set.Ioo 0 t_star)
      (fun t : ℝ ↦ tsallisEntropyPower q μ (TauCeti.heatKernel t : E → ℝ)) :=
    strictConvexOn_of_deriv2_pos' (convex_Ioo 0 t_star)
      (fun _ ht ↦ (hasDerivAt_tsallisEntropyPower_heatKernel hdim (by linarith)
        hq1.ne' μ ht.1).continuousAt.continuousWithinAt) (fun t ht ↦ hpos_small t ht.1 ht.2)
  exact ⟨t_star, ht_star_pos, hpos_small, hle_large, hsc,
    not_concaveOn_Ioi_of_strictConvexOn ht_star_pos Subset.rfl hsc⟩

end ExampleFiveAndRemarkTwenty

section NonVacuityWitness

private lemma integrable_and_le_inv_isotropicGaussian_rpow_twoDim {q : ℝ} (hq : 1 < q) :
    let φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := InformationTheory.isotropicGaussianPDF 10
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (φ₀ x) ^ q) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), (φ₀ x) ^ q ≤ q⁻¹ := by
  intro φ₀
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (φ₀ x) ^ q) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (TauCeti.heatKernel 5 x) ^ q from by
    ext x; dsimp only [φ₀]
    rw [InformationTheory.isotropicGaussianPDF_of_pos (by norm_num : (0 : ℝ) < 10),
      show (10 : ℝ) / 2 = 5 by norm_num]]
  refine ⟨integrable_heatKernel_rpow (by norm_num : (0 : ℝ) < 5) (by linarith), ?_⟩
  have hK : heatKernelLqConst (finrank ℝ (EuclideanSpace ℝ (Fin 2))) q =
      q ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) *
        (4 * π) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) * (q - 1) / 2) := rfl
  rw [integral_heatKernel_rpow_eq (by norm_num : (0 : ℝ) < 5) (by linarith), hK,
    show finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by simp]; simp only [Nat.cast_ofNat]
  rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
    show -(2 : ℝ) * (q - 1) / 2 = -(q - 1) by ring]
  have h1 : (4 * π) ^ (-(q - 1)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  have h2 : (5 : ℝ) ^ (-(q - 1)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have h12 : (4 * π) ^ (-(q - 1)) * (5 : ℝ) ^ (-(q - 1)) ≤ 1 := by
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * π) (-(q - 1)),
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) (-(q - 1))]
  nlinarith [show (0 : ℝ) ≤ q⁻¹ by positivity]

/-- **Joint non-vacuity witness**: verifies Theorems 3 and 4 and Example 5 on the wide 2D
Gaussian `isotropicGaussianPDF 10` and `Measure.dirac 0`. -/
theorem nonVacuity_entropyPower_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let φ₀ : E → ℝ := InformationTheory.isotropicGaussianPDF 10
    let ν : Measure E := Measure.dirac 0
    InformationTheory.HasFiniteSecondMoment φ₀ ∧
    φ₀ 0 ≠ φ₀ (EuclideanSpace.single 0 1) ∧
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ InformationTheory.shannonEntropyPower (heatFlow φ₀ t)) ∧
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyPower (3 / 2) 1 (heatFlow φ₀ t)) ∧
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyPower (5 / 2) 1 (heatFlow φ₀ t)) ∧
    ConcaveOn ℝ (Set.Ici (asymptoticEntropyPowerThreshold (finrank ℝ E) (3 / 2) 1))
      (fun t : ℝ ↦ tsallisEntropyPower (3 / 2) 1 (measureHeatFlow ν t)) ∧
    ¬ ConcaveOn ℝ (Set.Ioi 0)
      (fun t : ℝ ↦ tsallisEntropyPower (3 / 2) 1 (measureHeatFlow ν t)) := by
  intro E φ₀ ν
  have hdim2 : finrank ℝ E = 2 := by simp [E]
  have hdim : 0 < finrank ℝ E := by rw [hdim2]; norm_num
  have hfm := InformationTheory.hasFiniteSecondMoment_isotropicGaussianPDF (E := E) (σ := 10)
    (by norm_num)
  obtain ⟨hint32, hle32⟩ := integrable_and_le_inv_isotropicGaussian_rpow_twoDim (q :=
    3 / 2) (by norm_num)
  obtain ⟨hint52, hle52⟩ := integrable_and_le_inv_isotropicGaussian_rpow_twoDim (q :=
    5 / 2) (by norm_num)
  refine ⟨hfm, ?_, costa_entropy_power_concave_of_hasFiniteSecondMoment hdim hfm,
    tsallisEntropyPower_concave_one_lt_two hdim hfm.isProbabilityDensity (by norm_num) (by norm_num)
      zero_lt_one hint32 (by rw [hdim2]; simp only [Nat.cast_ofNat]; linarith),
    tsallisEntropyPower_concave_two_lt_three hdim hfm.isProbabilityDensity (by norm_num)
      (by norm_num) zero_lt_one hint52 (by rw [hdim2]; simp only [Nat.cast_ofNat]; linarith),
    tsallisEntropyPower_asymptotic_concave_measure hdim ν (by norm_num) (by norm_num) zero_lt_one,
    ?_⟩
  · dsimp only [φ₀]
    rw [InformationTheory.isotropicGaussianPDF_apply (by norm_num : (0 : ℝ) < 10),
      InformationTheory.isotropicGaussianPDF_apply (by norm_num : (0 : ℝ) < 10),
      show ‖(0 : E)‖ ^ 2 = 0 by simp, show ‖(EuclideanSpace.single 0 (1 : ℝ) : E)‖ ^ 2 = 1 by simp]
    intro heq; have harg := Real.exp_injective (mul_left_cancel₀
      (by positivity : (0 : ℝ) < (2 * π * 10) ^ (-(finrank ℝ E : ℝ) / 2)).ne' heq)
    norm_num at harg
  · rw [show (fun t : ℝ ↦ tsallisEntropyPower (3 / 2) 1 (measureHeatFlow ν t)) =
      fun t : ℝ ↦ tsallisEntropyPower (3 / 2) 1 (TauCeti.heatKernel t : E → ℝ) from by
      ext t; congr 1; ext x; exact measureHeatFlow_dirac_zero t x]
    obtain ⟨_, _, _, _, _, hnot⟩ :=
      example5_heatKernel_small_time_nonconcave hdim (q := 3 / 2) (μ := 1) (by norm_num) zero_lt_one
    exact hnot

end NonVacuityWitness

end Papers.arxiv_2601_12944
