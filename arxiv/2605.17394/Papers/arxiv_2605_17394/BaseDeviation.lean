module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taha El Bakkali, El Mahdi Chayti, Qiuyi Zhang,
Imane Rahali, and Omar Saadi, "Stochastic Zeroth-Order Optimization Under Heavy-Tailed Noise",
arXiv:2605.17394 (v1), https://arxiv.org/abs/2605.17394. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_17394.DirectionalClip

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Localized Deviation Bounds for the Base RSC-ZO Estimator

This module formalizes the deviation scales, empirical fluctuation bound, localized total error
bound, and tuned clipping deviation theorem for the shared-randomness scalar-clipped two-point
estimator `rscZoEstimator` from El Bakkali, Chayti, Zhang, Rahali, and Saadi (`arXiv:2605.17394v1`).

## Main declarations

* **Deviation scales**: `Papers.«arxiv-2605.17394».baseCp`, `baseCp_def`, `baseCp_pos`,
  `baseCp_nonneg`, `baseEta0`, `baseEta0_def`, `baseEta0_nonneg`, `baseEta`, `baseEta_def`,
  `baseEta0_le_baseEta`, `baseEta_nonneg`.
* **Variance reduction and empirical fluctuation**: `integral_norm_sub_integral_sq_le`,
  `empirical_fluctuation_le`.
* **Localized deviation bounds**: `localized_deviation_le`, `localized_deviation_tuned_le`.

## Source correspondence

`main.tex` (`arXiv:2605.17394v1`):
* Lines 475-478, 513-527, 1567-1581: `baseCp`, `baseEta0`, `baseEta`.
* `\label{lem:hp-shared-empirical-fluctuation}`: `integral_norm_sub_integral_sq_le`,
  `empirical_fluctuation_le`.
* `\label{cor:hp-shared-localized}`: `localized_deviation_le` (the explicit `0 < M` hypothesis
  matches the implicit `M ≥ 1` range `ℓ = 1, ..., M` in the source statement).
* `\label{thm:tuned-dev}`, `\label{cor:hp-shared-localized-tuned}`:
  `localized_deviation_tuned_le`.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti.Probability Topology PaperLib
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2605_17394

/-! ### 1. Deviation Scale Constants and Bounds -/

section DeviationScales

/-- Exponent-dependent prefactor `C_p = 120 + 2^(4 - p) / (p - 1)` in the tuned deviation
bound of Theorem `thm:tuned-dev` and Corollary `cor:hp-shared-localized-tuned`. -/
def baseCp (p : ℝ) : ℝ := 120 + 2 ^ (4 - p) / (p - 1)

/-- Definitional formula for `baseCp`. -/
theorem baseCp_def (p : ℝ) : baseCp p = 120 + 2 ^ (4 - p) / (p - 1) := by rfl

/-- Strict positivity of `baseCp p` for `1 < p`. -/
theorem baseCp_pos {p : ℝ} (hp : 1 < p) : 0 < baseCp p := by
  rw [baseCp_def]
  exact add_pos (by norm_num) (div_pos (Real.rpow_pos_of_pos zero_lt_two _) (sub_pos.mpr hp))

/-- Nonnegativity of `baseCp p` for `1 < p`. -/
theorem baseCp_nonneg {p : ℝ} (hp : 1 < p) : 0 ≤ baseCp p := (baseCp_pos hp).le

/-- Smoothed high-probability deviation radius
`η₀(M, μ, δ, T) = C_p * d * S_μ * (log(T / δ) / M)^((p - 1) / p) * √(1 + log(M / log(T / δ)))`. -/
def baseEta0 (d M : ℕ) (p L Δbar₀ σ μ δ : ℝ) (T : ℕ) : ℝ :=
  let lam := Real.log ((T : ℝ) / δ)
  baseCp p * estScale d L Δbar₀ σ μ * (lam / (M : ℝ)) ^ ((p - 1) / p) *
    Real.sqrt (1 + Real.log ((M : ℝ) / lam))

/-- Definitional formula for `baseEta0`. -/
theorem baseEta0_def (d M : ℕ) (p L Δbar₀ σ μ δ : ℝ) (T : ℕ) :
    baseEta0 d M p L Δbar₀ σ μ δ T =
      baseCp p * estScale d L Δbar₀ σ μ *
        (Real.log ((T : ℝ) / δ) / (M : ℝ)) ^ ((p - 1) / p) *
        Real.sqrt (1 + Real.log ((M : ℝ) / Real.log ((T : ℝ) / δ))) := by rfl

/-- Nonnegativity of `baseEta0` under `1 < p`, `0 ≤ L`, `0 ≤ σ`, `0 ≤ μ`, `0 < δ`, and
`δ ≤ T`. -/
theorem baseEta0_nonneg {d M : ℕ} {p L Δbar₀ σ μ δ : ℝ} {T : ℕ} (hp : 1 < p) (hL : 0 ≤ L)
    (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hδ0 : 0 < δ) (hδT : δ ≤ (T : ℝ)) :
    0 ≤ baseEta0 d M p L Δbar₀ σ μ δ T := by
  rw [baseEta0_def]
  have hS : 0 ≤ estScale d L Δbar₀ σ μ := by
    rw [estScale_def, dirScale_def]
    exact mul_nonneg (Nat.cast_nonneg d) (add_nonneg (div_nonneg
      (add_nonneg (Real.sqrt_nonneg _) hσ) (Real.sqrt_nonneg _)) (mul_nonneg hL hμ))
  have hlam : 0 ≤ Real.log ((T : ℝ) / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδT)
  exact mul_nonneg (mul_nonneg (mul_nonneg (baseCp_nonneg hp) hS)
    (Real.rpow_nonneg (div_nonneg hlam (Nat.cast_nonneg M)) _)) (Real.sqrt_nonneg _)

/-- Total high-probability gradient deviation threshold `η(M, μ, δ, T) = η₀(M, μ, δ, T) + L * μ`
combining the smoothed estimator deviation and the smoothing gradient bias. -/
def baseEta (d M : ℕ) (p L Δbar₀ σ μ δ : ℝ) (T : ℕ) : ℝ :=
  baseEta0 d M p L Δbar₀ σ μ δ T + L * μ

/-- Definitional formula for `baseEta`. -/
theorem baseEta_def (d M : ℕ) (p L Δbar₀ σ μ δ : ℝ) (T : ℕ) :
    baseEta d M p L Δbar₀ σ μ δ T = baseEta0 d M p L Δbar₀ σ μ δ T + L * μ := by rfl

/-- Comparison `baseEta0 ≤ baseEta` whenever `0 ≤ L` and `0 ≤ μ`. -/
theorem baseEta0_le_baseEta {d M : ℕ} {p L Δbar₀ σ μ δ : ℝ} {T : ℕ} (hL : 0 ≤ L) (hμ : 0 ≤ μ) :
    baseEta0 d M p L Δbar₀ σ μ δ T ≤ baseEta d M p L Δbar₀ σ μ δ T := by
  rw [baseEta_def]; exact le_add_of_nonneg_right (mul_nonneg hL hμ)

/-- Nonnegativity of `baseEta` under `1 < p`, `0 ≤ L`, `0 ≤ σ`, `0 ≤ μ`, `0 < δ`, and `δ ≤ T`. -/
theorem baseEta_nonneg {d M : ℕ} {p L Δbar₀ σ μ δ : ℝ} {T : ℕ} (hp : 1 < p) (hL : 0 ≤ L)
    (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hδ0 : 0 < δ) (hδT : δ ≤ (T : ℝ)) :
    0 ≤ baseEta d M p L Δbar₀ σ μ δ T :=
  (baseEta0_nonneg hp hL hσ hμ hδ0 hδT).trans (baseEta0_le_baseEta hL hμ)

end DeviationScales

/-! ### 2. Variance Reduction and Empirical Fluctuation -/

section EmpiricalFluctuation

/-- Centering reduces expected squared Hilbert norm on any probability space:
`∫ ‖φ q - ∫ φ ∂ν‖^2 ∂ν ≤ ∫ ‖φ q‖^2 ∂ν`. -/
theorem integral_norm_sub_integral_sq_le {α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {φ : α → E} (hφ : Integrable φ ν) (hφ_sq : Integrable (fun q ↦ ‖φ q‖ ^ 2) ν) :
    ∫ q, ‖φ q - ∫ r, φ r ∂ν‖ ^ 2 ∂ν ≤ ∫ q, ‖φ q‖ ^ 2 ∂ν := by
  let m : E := ∫ r, φ r ∂ν
  have hm_int : Integrable (fun q ↦ ⟪m, φ q⟫_ℝ) ν :=
    ((innerSL ℝ m).integrable_comp hφ)
  have hexp : (fun q ↦ ‖φ q - m‖ ^ 2) = fun q ↦ ‖φ q‖ ^ 2 - 2 * ⟪m, φ q⟫_ℝ + ‖m‖ ^ 2 := by
    ext q; rw [norm_sub_sq_real, real_inner_comm]
  have h12 : Integrable (fun q ↦ ‖φ q‖ ^ 2 - 2 * ⟪m, φ q⟫_ℝ) ν := hφ_sq.sub (hm_int.const_mul 2)
  have hlin : ∫ q, ‖φ q - m‖ ^ 2 ∂ν =
      (∫ q, ‖φ q‖ ^ 2 ∂ν) - 2 * (∫ q, ⟪m, φ q⟫_ℝ ∂ν) + ∫ _q, ‖m‖ ^ 2 ∂ν := by
    rw [hexp, integral_add h12 (integrable_const _), integral_sub hφ_sq (hm_int.const_mul 2),
      integral_const_mul]
  have hinter : ∫ q, ⟪m, φ q⟫_ℝ ∂ν = ‖m‖ ^ 2 := by
    rw [integral_inner hφ m, real_inner_self_eq_norm_sq]
  rw [hlin, hinter, integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith [sq_nonneg ‖m‖]

private lemma measurable_twoPointSample_at {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ ↦
      twoPointSample μ F x q.1 q.2) :=
  (hF.measurable_twoPointSample μ).comp (measurable_const.prodMk measurable_id)

/-- **Empirical fluctuation bound** (`lem:hp-shared-empirical-fluctuation`): for a mini-batch `b`
of i.i.d. pairs `(u_ℓ, ξ_ℓ) ~ Unif(S^{d-1}) × ℙ`, clipping threshold `τ ≥ 4 * S_μ`, and point `x`
with `f(x) - f_* ≤ 4 Δ̄₀`, the empirical fluctuation `‖g(x) - E[g(x)]‖` obeys the vector Bernstein
high-probability bound with probability at least `1 - ρ` for any `ρ ∈ (0, 1)`. -/
theorem empirical_fluctuation_le {d M : ℕ} [NeZero d] {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {ℙ : Measure Ξ}
    [IsProbabilityMeasure ℙ] {L p σ μ τ ρ : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (hbdd : BddBelow (Set.range (popObj ℙ F)))
    (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx : popObj ℙ F x - fStar (popObj ℙ F) ≤ 4 * smoothedGap (popObj ℙ F) x₀ L μ)
    (hτ : 4 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ≤ τ)
    {b : Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ}
    (hb_meas : ∀ ℓ : Fin M, AEMeasurable (fun ω ↦ b ω ℓ) P)
    (hb_indep : ProbabilityTheory.iIndepFun (fun ℓ ω ↦ b ω ℓ) P)
    (hb_law : ∀ ℓ : Fin M, P.map (fun ω ↦ b ω ℓ) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ) :
    1 - ρ ≤ P.real {ω | ‖rscZoEstimator μ τ F x (b ω) -
          ∫ ω', rscZoEstimator μ τ F x (b ω') ∂P‖ ≤
        8 * (d : ℝ) / Real.sqrt M *
            dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ^ (p / 2) *
            τ ^ (1 - p / 2) *
            Real.sqrt (1 + Real.log (τ / dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ)) *
            (1 + Real.sqrt (2 * Real.log (1 / ρ))) +
          8 * (d : ℝ) * τ / (3 * M) * Real.log (1 / ρ)} := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [rscZoEstimator_def, CharP.cast_eq_zero, div_zero, zero_smul, integral_zero,
      sub_self, norm_zero, Real.sqrt_zero, mul_zero, zero_mul, zero_add, le_refl, ofPred_true,
      probReal_univ]
    linarith [hρ.1]
  · have hS_pos : 0 < S := dirScale_pos d _ hN.sigma_pos hF.nonneg hμ.le
    have hτ_pos : 0 < τ := (mul_pos (by norm_num : (0 : ℝ) < 4) hS_pos).trans_le hτ
    have hτ0 : 0 ≤ τ := hτ_pos.le
    have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
    let ν := (uniformSphereMeasure E).prod ℙ
    let φ : Metric.sphere (0 : E) 1 × Ξ → E :=
      fun q ↦ scalarClip τ (twoPointSample μ F x q.1 q.2) • (q.1 : E)
    have hY_meas : Measurable (fun q : Metric.sphere (0 : E) 1 × Ξ ↦
        twoPointSample μ F x q.1 q.2) := measurable_twoPointSample_at hF μ x
    have hφ_meas : Measurable φ :=
      ((measurable_scalarClip τ).comp hY_meas).smul (measurable_subtype_coe.comp measurable_fst)
    have hφ_bound : ∀ q : Metric.sphere (0 : E) 1 × Ξ, ‖φ q‖ ≤ τ := fun q ↦ by
      dsimp [φ]; rw [norm_smul, norm_eq_of_mem_sphere q.1, mul_one, Real.norm_eq_abs]
      exact abs_scalarClip_le hτ0 _
    have hφ_int : Integrable φ ν :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable τ (ae_of_all _ hφ_bound)
    let m : E := ∫ q, φ q ∂ν
    have hm_norm : ‖m‖ ≤ τ := by
      calc ‖∫ q, φ q ∂ν‖ ≤ ∫ q, ‖φ q‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _q, τ ∂ν := integral_mono hφ_int.norm (integrable_const τ) hφ_bound
        _ = τ := by simp
    let c : ℝ := (d : ℝ) / (M : ℝ)
    let ψ : Metric.sphere (0 : E) 1 × Ξ → E := fun q ↦ c • (φ q - m)
    have hψ_meas : Measurable ψ := (hφ_meas.sub measurable_const).const_smul c
    let X : Fin M → Ω → E := fun ℓ ω ↦ ψ (b ω ℓ)
    have hc0 : 0 ≤ c := div_nonneg (Nat.cast_nonneg d) hM_pos.le
    have hX_indep : ProbabilityTheory.iIndepFun X P :=
      hb_indep.comp (fun _ ↦ ψ) (fun _ ↦ hψ_meas)
    have hX_meas : ∀ ℓ : Fin M, AEMeasurable (X ℓ) P := fun ℓ ↦
      hψ_meas.aemeasurable.comp_aemeasurable (hb_meas ℓ)
    have hX_mean : ∀ ℓ : Fin M, ∫ ω, X ℓ ω ∂P = 0 := fun ℓ ↦ by
      have hmap : ∫ ω, ψ (b ω ℓ) ∂P = ∫ q, ψ q ∂ν := by
        rw [← integral_map (hb_meas ℓ) hψ_meas.aestronglyMeasurable, hb_law ℓ]
      rw [hmap]; dsimp [ψ]
      rw [integral_smul, integral_sub hφ_int (integrable_const m)]
      simp [m]
    let R : ℝ := 2 * (d : ℝ) * τ / (M : ℝ)
    have hR0 : 0 ≤ R := by positivity
    have hX_bound : ∀ ℓ : Fin M, ∀ᵐ ω ∂P, ‖X ℓ ω‖ ≤ R := fun ℓ ↦ ae_of_all P fun ω ↦ by
      dsimp [X, ψ]; rw [norm_smul, Real.norm_of_nonneg hc0]
      calc c * ‖φ (b ω ℓ) - m‖
          ≤ c * (‖φ (b ω ℓ)‖ + ‖m‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hc0
        _ ≤ c * (τ + τ) := mul_le_mul_of_nonneg_left (add_le_add (hφ_bound _) hm_norm) hc0
        _ = R := by dsimp [c, R]; ring
    have hφ_sq_int : Integrable (fun q ↦ ‖φ q‖ ^ 2) ν := by
      refine Integrable.of_bound (hφ_meas.norm.pow_const 2).aestronglyMeasurable (τ ^ 2) ?_
      exact ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hφ_bound q) 2
    have hmom_sq : ∫ q, scalarClip τ (twoPointSample μ F x q.1 q.2) ^ 2 ∂ν ≤
        64 * S ^ p * τ ^ (2 - p) * (1 + Real.log (τ / S)) :=
      clipped_second_moment_le hY_meas.aemeasurable hN.p_le_two hS_pos hτ
        (fun t ht ↦ directional_total_tail_ge_le hF hbdd hN hμ hx ht)
    have hφ_sq_eq : (fun q : Metric.sphere (0 : E) 1 × Ξ ↦ ‖φ q‖ ^ 2) =
        fun q ↦ scalarClip τ (twoPointSample μ F x q.1 q.2) ^ 2 := funext fun q ↦ by
      dsimp [φ]; rw [norm_smul, norm_eq_of_mem_sphere q.1, mul_one, Real.norm_eq_abs, sq_abs]
    let V : ℝ := 64 * (d : ℝ) ^ 2 / (M : ℝ) * S ^ p * τ ^ (2 - p) * (1 + Real.log (τ / S))
    have hX_var : ∑ ℓ : Fin M, ∫ ω', ‖X ℓ ω'‖ ^ 2 ∂P ≤ V := by
      have hterm : ∀ ℓ : Fin M, ∫ ω', ‖X ℓ ω'‖ ^ 2 ∂P ≤
          c ^ 2 * (64 * S ^ p * τ ^ (2 - p) * (1 + Real.log (τ / S))) := fun ℓ ↦ by
        have hmap : ∫ ω', ‖ψ (b ω' ℓ)‖ ^ 2 ∂P = ∫ q, ‖ψ q‖ ^ 2 ∂ν := by
          rw [← integral_map (hb_meas ℓ) (hψ_meas.norm.pow_const 2).aestronglyMeasurable,
            hb_law ℓ]
        rw [show (fun ω' ↦ ‖X ℓ ω'‖ ^ 2) = fun ω' ↦ ‖ψ (b ω' ℓ)‖ ^ 2 from rfl, hmap]
        have hψ_sq : (fun q ↦ ‖ψ q‖ ^ 2) = fun q ↦ c ^ 2 * ‖φ q - m‖ ^ 2 := funext fun q ↦ by
          dsimp [ψ]; rw [norm_smul, Real.norm_of_nonneg hc0, mul_pow]
        rw [hψ_sq, integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
        exact (integral_norm_sub_integral_sq_le hφ_int hφ_sq_int).trans
          (by rw [hφ_sq_eq]; exact hmom_sq)
      calc ∑ ℓ : Fin M, ∫ ω', ‖X ℓ ω'‖ ^ 2 ∂P
          ≤ ∑ _ℓ : Fin M, c ^ 2 * (64 * S ^ p * τ ^ (2 - p) * (1 + Real.log (τ / S))) :=
            Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
        _ = (M : ℝ) * (c ^ 2 * (64 * S ^ p * τ ^ (2 - p) * (1 + Real.log (τ / S)))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = V := by dsimp [c, V]; field_simp [hM_pos.ne']
    have hbern := euclidean_vector_bernstein_proxy hX_indep hX_meas hX_mean hR0 hX_bound hX_var hρ
    have hsum_eq : ∀ ω : Ω, ∑ ℓ : Fin M, X ℓ ω =
        rscZoEstimator μ τ F x (b ω) - ∫ ω', rscZoEstimator μ τ F x (b ω') ∂P := fun ω ↦ by
      rw [integral_rscZoEstimator_eq hF hM hτ0 hb_meas hb_law x, rscZoEstimator_def]
      dsimp [X, ψ, c, m, φ, ν, E]
      simp_rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M _, smul_sub, smul_smul,
        div_mul_cancel₀ _ hM_pos.ne']
    have hsqrt_V : Real.sqrt V =
        8 * (d : ℝ) / Real.sqrt M * S ^ (p / 2) * τ ^ (1 - p / 2) *
          Real.sqrt (1 + Real.log (τ / S)) := by
      have hlog_nn : 0 ≤ 1 + Real.log (τ / S) := by
        linarith [Real.log_nonneg ((one_le_div hS_pos).mpr (by linarith : S ≤ τ))]
      have hp_half : (S ^ (p / 2)) ^ 2 = S ^ p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]; norm_num
      have hτ_half : (τ ^ (1 - p / 2)) ^ 2 = τ ^ (2 - p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0]; congr 1; ring
      have hV_sq : V = (8 * (d : ℝ) / Real.sqrt M * S ^ (p / 2) * τ ^ (1 - p / 2) *
          Real.sqrt (1 + Real.log (τ / S))) ^ 2 := by
        symm
        calc (8 * (d : ℝ) / Real.sqrt M * S ^ (p / 2) * τ ^ (1 - p / 2) *
              Real.sqrt (1 + Real.log (τ / S))) ^ 2
            = (8 * (d : ℝ) / Real.sqrt M) ^ 2 * (S ^ (p / 2)) ^ 2 * (τ ^ (1 - p / 2)) ^ 2 *
                (Real.sqrt (1 + Real.log (τ / S))) ^ 2 := by ring
          _ = V := by
            rw [hp_half, hτ_half, Real.sq_sqrt hlog_nn, div_pow, mul_pow,
              Real.sq_sqrt (Nat.cast_nonneg M)]
            dsimp [V]; ring
      rw [hV_sq, Real.sqrt_sq]
      exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
        (Nat.cast_nonneg d)) (Real.sqrt_nonneg M)) (Real.rpow_nonneg hS_pos.le _))
        (Real.rpow_nonneg hτ0 _)) (Real.sqrt_nonneg _)
    have hR_eq : 4 * R / 3 * Real.log (1 / ρ) = 8 * (d : ℝ) * τ / (3 * M) * Real.log (1 / ρ) := by
      dsimp [R]; ring
    simpa only [hsum_eq, hsqrt_V, hR_eq] using hbern

end EmpiricalFluctuation

/-! ### 3. Localized Deviation Bounds (`cor:hp-shared-localized`, `thm:tuned-dev`) -/

section LocalizedDeviation

/-- **Localized high-probability deviation bound** (`cor:hp-shared-localized`): for `M > 0`,
`0 < δ`, `0 < T`, `δ / T < 1`, `τ ≥ 4 * S_μ`, and `f(x) - f_* ≤ 4 Δ̄₀`, the estimator error
`‖g(x) - ∇ f_μ(x)‖` satisfies the combined fluctuation-plus-bias bound with probability at least
`1 - δ / T`. The explicit `0 < M` hypothesis rules out the degenerate empty-batch case `M = 0`,
where `rscZoEstimator` vanishes identically and the right-hand side loses the `‖∇ f_μ(x)‖`
term. -/
theorem localized_deviation_le {d M : ℕ} [NeZero d] {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {ℙ : Measure Ξ}
    [IsProbabilityMeasure ℙ] {L p σ μ τ δ : ℝ} {T : ℕ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (hbdd : BddBelow (Set.range (popObj ℙ F)))
    (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ) (hM : 0 < M) (hδ0 : 0 < δ) (hT0 : 0 < T)
    (hδT : δ / (T : ℝ) < 1) {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx : popObj ℙ F x - fStar (popObj ℙ F) ≤ 4 * smoothedGap (popObj ℙ F) x₀ L μ)
    (hτ : 4 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ≤ τ)
    {b : Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ}
    (hb_meas : ∀ ℓ : Fin M, AEMeasurable (fun ω ↦ b ω ℓ) P)
    (hb_indep : ProbabilityTheory.iIndepFun (fun ℓ ω ↦ b ω ℓ) P)
    (hb_law : ∀ ℓ : Fin M, P.map (fun ω ↦ b ω ℓ) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ) :
    1 - δ / (T : ℝ) ≤ P.real {ω | ‖rscZoEstimator μ τ F x (b ω) -
          gradient (Optimization.sphericalSmooth μ (popObj ℙ F)) x‖ ≤
        (8 * (d : ℝ) / Real.sqrt M *
              dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ^ (p / 2) *
              τ ^ (1 - p / 2) *
              Real.sqrt
                (1 + Real.log (τ / dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ)) *
              (1 + Real.sqrt (2 * Real.log ((T : ℝ) / δ))) +
            8 * (d : ℝ) * τ / (3 * M) * Real.log ((T : ℝ) / δ)) +
          2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) *
            dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ^ p * τ ^ (1 - p)} := by
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT0
  have hρ : δ / (T : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hδ0 hT_pos, hδT⟩
  have hfluc := empirical_fluctuation_le hF hbdd hN hμ hρ hx hτ hb_meas hb_indep hb_law
  rw [one_div_div] at hfluc
  have hbias := rscZoEstimator_bias_le hF hbdd hN hμ hM hb_meas hb_law hx hτ
  refine hfluc.trans (measureReal_mono fun ω hω ↦ ?_)
  have htri : ‖rscZoEstimator μ τ F x (b ω) -
        gradient (Optimization.sphericalSmooth μ (popObj ℙ F)) x‖ ≤
      ‖rscZoEstimator μ τ F x (b ω) - ∫ ω', rscZoEstimator μ τ F x (b ω') ∂P‖ +
        ‖(∫ ω', rscZoEstimator μ τ F x (b ω') ∂P) -
          gradient (Optimization.sphericalSmooth μ (popObj ℙ F)) x‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le
      (rscZoEstimator μ τ F x (b ω) - ∫ ω', rscZoEstimator μ τ F x (b ω') ∂P)
      ((∫ ω', rscZoEstimator μ τ F x (b ω') ∂P) -
        gradient (Optimization.sphericalSmooth μ (popObj ℙ F)) x)
  exact htri.trans (add_le_add hω hbias)

/-- **Tuned localized high-probability deviation bound** (`thm:tuned-dev` and
`cor:hp-shared-localized-tuned`): for `δ ∈ (0, 1]`, `T ≥ 3`, `M ≥ log(T / δ)`, `f(x) - f_* ≤ 4 Δ̄₀`,
and clipping threshold `τ = 8 S_μ (M / log(T / δ))^(1 / p)`, the total error
`‖g(x) - ∇ f_μ(x)‖` is at most `baseEta0 d M p L Δ̄₀ σ μ δ T` with probability at least
`1 - δ / T`. -/
theorem localized_deviation_tuned_le {d M : ℕ} [NeZero d] {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {ℙ : Measure Ξ}
    [IsProbabilityMeasure ℙ] {L p σ μ τ δ : ℝ} {T : ℕ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (hbdd : BddBelow (Set.range (popObj ℙ F)))
    (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hT : 3 ≤ T)
    (hM_ge : Real.log ((T : ℝ) / δ) ≤ (M : ℝ)) {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx : popObj ℙ F x - fStar (popObj ℙ F) ≤ 4 * smoothedGap (popObj ℙ F) x₀ L μ)
    (hτ_eq : τ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((M : ℝ) / Real.log ((T : ℝ) / δ)) ^ (1 / p))
    {b : Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ}
    (hb_meas : ∀ ℓ : Fin M, AEMeasurable (fun ω ↦ b ω ℓ) P)
    (hb_indep : ProbabilityTheory.iIndepFun (fun ℓ ω ↦ b ω ℓ) P)
    (hb_law : ∀ ℓ : Fin M, P.map (fun ω ↦ b ω ℓ) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ) :
    1 - δ / (T : ℝ) ≤ P.real {ω | ‖rscZoEstimator μ τ F x (b ω) -
          gradient (Optimization.sphericalSmooth μ (popObj ℙ F)) x‖ ≤
        baseEta0 d M p L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ δ T} := by
  let S := dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ
  let lam := Real.log ((T : ℝ) / δ)
  have hp1 : 1 < p := hN.one_lt_p
  have hp2 : p ≤ 2 := hN.p_le_two
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hS_pos : 0 < S := dirScale_pos d _ hN.sigma_pos hF.nonneg hμ.le
  have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : 0 < (T : ℝ) := by linarith
  have hT0 : 0 < T := lt_of_lt_of_le (by omega) hT
  have hδT : δ / (T : ℝ) < 1 := (div_lt_one hT_pos).mpr (by linarith)
  have h3_le_Tδ : (3 : ℝ) ≤ (T : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith
  have hlam_gt_one : 1 < lam := by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he3
      _ ≤ lam := Real.log_le_log (by norm_num) h3_le_Tδ
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt_one
  have hM_gt_one : 1 < (M : ℝ) := hlam_gt_one.trans_le hM_ge
  have hM_pos_real : 0 < (M : ℝ) := zero_lt_one.trans hM_gt_one
  have hM : 0 < M := Nat.cast_pos.mp hM_pos_real
  let u : ℝ := (M : ℝ) / lam
  have hu_ge : 1 ≤ u := (one_le_div hlam_pos).mpr hM_ge
  have hu_pos : 0 < u := zero_lt_one.trans_le hu_ge
  have hu_rpow_ge : 1 ≤ u ^ (1 / p) := Real.one_le_rpow hu_ge (by positivity)
  have hτ : 4 * S ≤ τ := by
    rw [hτ_eq]; change 4 * S ≤ 8 * S * u ^ (1 / p); nlinarith
  have hloc := localized_deviation_le hF hbdd hN hμ hM hδ0 hT0 hδT hx hτ hb_meas hb_indep hb_law
  refine hloc.trans (measureReal_mono fun ω hω ↦
    mem_ofPred_eq.mpr ((mem_ofPred_eq.mp hω).trans ?_))
  change (8 * (d : ℝ) / Real.sqrt M * S ^ (p / 2) * τ ^ (1 - p / 2) *
        Real.sqrt (1 + Real.log (τ / S)) * (1 + Real.sqrt (2 * lam)) +
      8 * (d : ℝ) * τ / (3 * M) * lam) +
    2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) * S ^ p * τ ^ (1 - p) ≤
    baseEta0 d M p L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ δ T
  rw [baseEta0_def, estScale_def]
  change (8 * (d : ℝ) / Real.sqrt M * S ^ (p / 2) * τ ^ (1 - p / 2) *
        Real.sqrt (1 + Real.log (τ / S)) * (1 + Real.sqrt (2 * lam)) +
      8 * (d : ℝ) * τ / (3 * M) * lam) +
    2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) * S ^ p * τ ^ (1 - p) ≤
    baseCp p * ((d : ℝ) * S) * (lam / (M : ℝ)) ^ ((p - 1) / p) *
      Real.sqrt (1 + Real.log u)
  have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hlog_u_nn : 0 ≤ Real.log u := Real.log_nonneg hu_ge
  have hsqrt_log_ge : 1 ≤ Real.sqrt (1 + Real.log u) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + Real.log u) := Real.sqrt_le_sqrt (by linarith)
  have hbase_nn : 0 ≤ (d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p) *
      Real.sqrt (1 + Real.log u) :=
    mul_nonneg (mul_nonneg (mul_nonneg hd_nn hS_pos.le)
      (Real.rpow_nonneg (div_nonneg hlam_pos.le hM_pos_real.le) _)) (Real.sqrt_nonneg _)
  have hu_inv : u⁻¹ = lam / (M : ℝ) := by dsimp [u]; rw [inv_div]
  have hτ' : τ = 8 * S * u ^ (1 / p) := hτ_eq
  -- Term 1: fluctuation term ≤ 98 * d * S * (lam / M)^((p - 1) / p) * sqrt(1 + log u)
  have hterm1 : 8 * (d : ℝ) / Real.sqrt M * S ^ (p / 2) * τ ^ (1 - p / 2) *
      Real.sqrt (1 + Real.log (τ / S)) * (1 + Real.sqrt (2 * lam)) ≤
      98 * ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p) * Real.sqrt (1 + Real.log u)) := by
    have hτ_pow : τ ^ (1 - p / 2) = 8 ^ (1 - p / 2) * S ^ (1 - p / 2) * u ^ (1 / p - 1 / 2) := by
      rw [hτ', Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) hS_pos.le, ← Real.rpow_mul hu_pos.le]
      congr 2; field_simp [hp0.ne']
    have hS_pow : S ^ (p / 2) * S ^ (1 - p / 2) = S := by
      rw [← Real.rpow_add hS_pos, show p / 2 + (1 - p / 2) = 1 by ring, Real.rpow_one]
    have h8_pow : (8 : ℝ) * 8 ^ (1 - p / 2) = 8 ^ (2 - p / 2) := by
      calc (8 : ℝ) * 8 ^ (1 - p / 2) = 8 ^ (1 : ℝ) * 8 ^ (1 - p / 2) := by rw [Real.rpow_one]
        _ = 8 ^ (1 + (1 - p / 2)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 8) _ _).symm
        _ = 8 ^ (2 - p / 2) := by ring_nf
    have hMlam_pow : (Real.sqrt M)⁻¹ * u ^ (1 / p - 1 / 2) * Real.sqrt lam =
        (lam / (M : ℝ)) ^ ((p - 1) / p) := by
      have hsqrt_u : (Real.sqrt M)⁻¹ * Real.sqrt lam = u ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow,
          show u = (M : ℝ) / lam from rfl, Real.sqrt_div (Nat.cast_nonneg M), inv_div,
          div_eq_inv_mul]
      calc (Real.sqrt M)⁻¹ * u ^ (1 / p - 1 / 2) * Real.sqrt lam
          = ((Real.sqrt M)⁻¹ * Real.sqrt lam) * u ^ (1 / p - 1 / 2) := by ring
        _ = u ^ (-(1 / 2 : ℝ)) * u ^ (1 / p - 1 / 2) := by rw [hsqrt_u]
        _ = u ^ (-((p - 1) / p)) := by
            rw [← Real.rpow_add hu_pos]; congr 1; field_simp [hp0.ne']; ring
        _ = (lam / (M : ℝ)) ^ ((p - 1) / p) := by
            rw [Real.rpow_neg hu_pos.le, ← Real.inv_rpow hu_pos.le, hu_inv]
    have hlam_factor : 1 + Real.sqrt (2 * lam) ≤ (1 + Real.sqrt 2) * Real.sqrt lam := by
      rw [add_mul, one_mul, Real.sqrt_mul zero_le_two]
      exact add_le_add ((Real.sqrt_one.symm).trans_le (Real.sqrt_le_sqrt hlam_gt_one.le)) le_rfl
    have hlog_factor : Real.sqrt (1 + Real.log (τ / S)) ≤
        Real.sqrt (1 + Real.log 8) * Real.sqrt (1 + Real.log u) := by
      rw [← Real.sqrt_mul (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8)])]
      refine Real.sqrt_le_sqrt ?_
      have hτS_eq : τ / S = 8 * u ^ (1 / p) := by
        rw [hτ']; field_simp [hS_pos.ne']
      have hu_rpow_le : u ^ (1 / p) ≤ u := by
        calc u ^ (1 / p) ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu_ge
              ((div_le_one hp0).mpr hp1.le)
          _ = u := Real.rpow_one u
      have hlog_le : Real.log (τ / S) ≤ Real.log 8 + Real.log u := by
        rw [hτS_eq]
        exact (Real.log_le_log (by positivity) (by gcongr)).trans_eq
          (Real.log_mul (by norm_num) hu_pos.ne')
      have hlog8_nn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      nlinarith [mul_nonneg hlog8_nn hlog_u_nn]
    have hconst_le : 8 ^ (2 - p / 2) * (1 + Real.sqrt 2) * Real.sqrt (1 + Real.log 8) ≤ 98 := by
      have h8_le : (8 : ℝ) ^ (2 - p / 2) ≤ 8 ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h8_val : (8 : ℝ) ^ (3 / 2 : ℝ) = 16 * Real.sqrt 2 := by
        calc (8 : ℝ) ^ (3 / 2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) + 1 / 2) := by norm_num
          _ = 8 ^ (1 : ℝ) * 8 ^ (1 / 2 : ℝ) := Real.rpow_add (by norm_num) _ _
          _ = 8 * Real.sqrt (2 ^ 2 * 2) := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow]; norm_num
          _ = 8 * (2 * Real.sqrt 2) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
          _ = 16 * Real.sqrt 2 := by ring
      have hsqrt2_lt : Real.sqrt 2 < 1.415 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hlog8_lt : 1 + Real.log 8 < 3.08 := by
        have h8eq : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      have h1log8_nn : 0 ≤ 1 + Real.log 8 := by
        linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8)]
      have hsqrt_log8_lt : Real.sqrt (1 + Real.log 8) < 1.76 := by
        calc Real.sqrt (1 + Real.log 8) < Real.sqrt 3.08 := Real.sqrt_lt_sqrt h1log8_nn hlog8_lt
          _ < 1.76 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hprod1 : 8 ^ (2 - p / 2) * (1 + Real.sqrt 2) ≤ 54.64 := by
        calc 8 ^ (2 - p / 2) * (1 + Real.sqrt 2)
            ≤ 16 * Real.sqrt 2 * (1 + Real.sqrt 2) := by
              rw [← h8_val]; exact mul_le_mul_of_nonneg_right h8_le (by positivity)
          _ = 16 * Real.sqrt 2 + 16 * (Real.sqrt 2) ^ 2 := by ring
          _ = 16 * Real.sqrt 2 + 32 := by rw [Real.sq_sqrt (by norm_num)]; ring
          _ ≤ 16 * 1.415 + 32 := by linarith
          _ = 54.64 := by norm_num
      calc 8 ^ (2 - p / 2) * (1 + Real.sqrt 2) * Real.sqrt (1 + Real.log 8)
          ≤ 54.64 * 1.76 := mul_le_mul hprod1 hsqrt_log8_lt.le (Real.sqrt_nonneg _) (by norm_num)
        _ ≤ 98 := by norm_num
    have hfront : 8 * (d : ℝ) / Real.sqrt M * S ^ (p / 2) * τ ^ (1 - p / 2) *
          ((1 + Real.sqrt 2) * Real.sqrt lam) =
        8 ^ (2 - p / 2) * (1 + Real.sqrt 2) *
          ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p)) := by
      calc 8 * (d : ℝ) / Real.sqrt M * S ^ (p / 2) * τ ^ (1 - p / 2) *
            ((1 + Real.sqrt 2) * Real.sqrt lam)
          = (8 * 8 ^ (1 - p / 2)) * (1 + Real.sqrt 2) * (d : ℝ) * (S ^ (p / 2) * S ^ (1 - p / 2)) *
              ((Real.sqrt M)⁻¹ * u ^ (1 / p - 1 / 2) * Real.sqrt lam) := by
            rw [hτ_pow, div_eq_mul_inv]; ring
        _ = 8 ^ (2 - p / 2) * (1 + Real.sqrt 2) *
              ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p)) := by
            rw [h8_pow, hS_pow, hMlam_pow]; ring
    have hτ_nn : 0 ≤ τ := ((mul_pos (by norm_num : (0 : ℝ) < 4) hS_pos).trans_le hτ).le
    calc 8 * (d : ℝ) / Real.sqrt M * S ^ (p / 2) * τ ^ (1 - p / 2) *
          Real.sqrt (1 + Real.log (τ / S)) * (1 + Real.sqrt (2 * lam))
        ≤ 8 * (d : ℝ) / Real.sqrt M * S ^ (p / 2) * τ ^ (1 - p / 2) *
            (Real.sqrt (1 + Real.log 8) * Real.sqrt (1 + Real.log u)) *
            ((1 + Real.sqrt 2) * Real.sqrt lam) := by
          gcongr
      _ = (8 ^ (2 - p / 2) * (1 + Real.sqrt 2) * Real.sqrt (1 + Real.log 8)) *
            ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p) * Real.sqrt (1 + Real.log u)) := by
          have := congrArg (· * Real.sqrt (1 + Real.log 8) * Real.sqrt (1 + Real.log u)) hfront
          linarith
      _ ≤ 98 * ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p) * Real.sqrt (1 + Real.log u)) :=
          mul_le_mul_of_nonneg_right hconst_le hbase_nn
  -- Term 2: linear term ≤ 22 * d * S * (lam / M)^((p - 1) / p) * sqrt(1 + log u)
  have hterm2 : 8 * (d : ℝ) * τ / (3 * M) * lam ≤
      22 * ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p) * Real.sqrt (1 + Real.log u)) := by
    have hu_pow2 : u ^ (1 / p) * (lam / (M : ℝ)) = (lam / (M : ℝ)) ^ ((p - 1) / p) := by
      rw [← hu_inv, Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le,
        ← Real.rpow_neg_one u, ← Real.rpow_add hu_pos]
      congr 1; field_simp [hp0.ne']; ring
    have heq2 : 8 * (d : ℝ) * τ / (3 * M) * lam =
        (64 / 3) * ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p)) := by
      calc 8 * (d : ℝ) * τ / (3 * M) * lam
          = (64 / 3) * ((d : ℝ) * S * (u ^ (1 / p) * (lam / (M : ℝ)))) := by
            rw [hτ']; ring
        _ = (64 / 3) * ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p)) := by rw [hu_pow2]
    rw [heq2]
    have hnn2 : 0 ≤ (d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p) :=
      mul_nonneg (mul_nonneg hd_nn hS_pos.le)
        (Real.rpow_nonneg (div_nonneg hlam_pos.le hM_pos_real.le) _)
    calc (64 / 3 : ℝ) * ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p))
        ≤ 22 * ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p)) := by gcongr; norm_num
      _ ≤ 22 * ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p) * Real.sqrt (1 + Real.log u)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hnn2 hsqrt_log_ge) (by norm_num)
  -- Term 3: clipping-bias term ≤ 2^(4-p)/(p-1) * d * S * (lam / M)^((p - 1) / p) * sqrt(1 + log u)
  have hterm3 : 2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) * S ^ p * τ ^ (1 - p) ≤
      2 ^ (4 - p) / (p - 1) *
        ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p) * Real.sqrt (1 + Real.log u)) := by
    have hτ_pow3 : τ ^ (1 - p) = 8 ^ (1 - p) * S ^ (1 - p) * (lam / (M : ℝ)) ^ ((p - 1) / p) := by
      rw [hτ', Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) hS_pos.le, ← Real.rpow_mul hu_pos.le, ← hu_inv,
        Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le]
      congr 2; ring_nf
    have hS_pow3 : S ^ p * S ^ (1 - p) = S := by
      rw [← Real.rpow_add hS_pos, show p + (1 - p) = 1 by ring, Real.rpow_one]
    have h2_pow3 : (2 : ℝ) ^ (2 * p + 1) * 8 ^ (1 - p) = 2 ^ (4 - p) := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add zero_lt_two]
      congr 1; ring
    have heq3 : 2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) * S ^ p * τ ^ (1 - p) =
        2 ^ (4 - p) / (p - 1) * ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p)) := by
      calc 2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) * S ^ p * τ ^ (1 - p)
          = (2 ^ (2 * p + 1) * 8 ^ (1 - p)) / (p - 1) * (d : ℝ) * (S ^ p * S ^ (1 - p)) *
              (lam / (M : ℝ)) ^ ((p - 1) / p) := by
            rw [hτ_pow3]; ring
        _ = 2 ^ (4 - p) / (p - 1) * ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p)) := by
            rw [h2_pow3, hS_pow3]; ring
    rw [heq3]
    have hnn3 : 0 ≤ 2 ^ (4 - p) / (p - 1) * ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p)) :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg zero_le_two _) (sub_pos.mpr hp1).le)
        (mul_nonneg (mul_nonneg hd_nn hS_pos.le)
          (Real.rpow_nonneg (div_nonneg hlam_pos.le hM_pos_real.le) _))
    calc 2 ^ (4 - p) / (p - 1) * ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p))
        ≤ 2 ^ (4 - p) / (p - 1) * ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p)) *
            Real.sqrt (1 + Real.log u) := le_mul_of_one_le_right hnn3 hsqrt_log_ge
      _ = 2 ^ (4 - p) / (p - 1) *
            ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p) * Real.sqrt (1 + Real.log u)) := by
          ring
  calc (8 * (d : ℝ) / Real.sqrt M * S ^ (p / 2) * τ ^ (1 - p / 2) *
          Real.sqrt (1 + Real.log (τ / S)) * (1 + Real.sqrt (2 * lam)) +
        8 * (d : ℝ) * τ / (3 * M) * lam) +
      2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) * S ^ p * τ ^ (1 - p)
      ≤ (98 + 22 + 2 ^ (4 - p) / (p - 1)) *
          ((d : ℝ) * S * (lam / (M : ℝ)) ^ ((p - 1) / p) * Real.sqrt (1 + Real.log u)) := by
        linarith
    _ = baseCp p * ((d : ℝ) * S) * (lam / (M : ℝ)) ^ ((p - 1) / p) *
          Real.sqrt (1 + Real.log u) := by
        rw [baseCp_def]; ring

end LocalizedDeviation

end Papers.arxiv_2605_17394
