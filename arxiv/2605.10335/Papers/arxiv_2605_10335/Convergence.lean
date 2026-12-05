module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Lu, Dengdong Fan, Shixun Zhang,
   Yonghong Tian, "PowerStep: Memory-Efficient Adaptive Optimization via $\ell_p$-Norm Steepest
   Descent", arXiv:2605.10335 (v2), https://arxiv.org/abs/2605.10335v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_10335.MomentumDescent

/-!
# Finite-Horizon Stationarity Bound, Norm Conversion, and Residual-Vanishing Corollaries

Formalizes the master stationarity inequality, the dual-to-Euclidean
norm conversion, **Theorem 1** (`theory_main.tex`), **Corollary 1** (`proofs.tex`), and
**Corollary 2** (`proofs.tex`) for
unregularized PowerStep ($\lambda = 0$) from `arXiv:2605.10335v2`, strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Norm conversion & master bound:
  `Papers.arxiv_2605_10335.norm_sq_le_gradBound_mul_lpNorm_rpow`,
  `Papers.arxiv_2605_10335.master_stationarity_bound`.
* Theorem 1:
  `Papers.arxiv_2605_10335.finite_horizon_stationarity_bound`,
  `Papers.arxiv_2605_10335.avg_expected_grad_norm_sq_le_stationarity`,
  `Papers.arxiv_2605_10335.avg_expected_grad_norm_sq_le_stationarity_uniform`,
  `Papers.arxiv_2605_10335.min_step_expected_grad_norm_sq_le_stationarity`,
  `Papers.arxiv_2605_10335.exists_step_expected_grad_norm_sq_le_stationarity`.
* Corollary 1:
  `Papers.arxiv_2605_10335.vanishing_noise_zero_rate`,
  `Papers.arxiv_2605_10335.vanishing_noise_zero_rate_min`,
  `Papers.arxiv_2605_10335.tendsto_theoryRT_zero`,
  `Papers.arxiv_2605_10335.vanishing_noise_bound_tendsto_zero`,
  `Papers.arxiv_2605_10335.vanishing_noise_tendsto_zero`.
* Corollary 2:
  `Papers.arxiv_2605_10335.HasCondRelativeNoiseBound`,
  `Papers.arxiv_2605_10335.HasCondRelativeNoiseBound.hasCondLpNoiseBound`,
  `Papers.arxiv_2605_10335.relative_noise_stationarity_bound`,
  `Papers.arxiv_2605_10335.relative_noise_stationarity_bound_sqrt`,
  `Papers.arxiv_2605_10335.relative_noise_avg_grad_norm_sq_le`,
  `Papers.arxiv_2605_10335.relative_noise_avg_grad_norm_sq_le_sqrt`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace ENNReal Topology

namespace Papers.arxiv_2605_10335

/-! ### Section 1: Norm Conversion and Master Stationarity Bound (`proofs.tex:148-159`) -/

/-- Dual-to-Euclidean squared norm conversion:
under `HasBoundedDualGrad β G gradF` and $0 < \beta \le 1$,
$\|\nabla f(\boldsymbol{\theta})\|_2^2 \le G^{1-\beta} \|\nabla f(\boldsymbol{\theta})\|_q^q$. -/
theorem norm_sq_le_gradBound_mul_lpNorm_rpow {d : ℕ} {β G : ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hG : HasBoundedDualGrad β G gradF)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖gradF θ‖ ^ 2 ≤
      G ^ (1 - β) * Convex.lpNorm (ENNReal.ofReal (1 + β)) (gradF θ) ^ (1 + β) :=
  norm_sq_le_rpow_mul_lpNorm_rpow hβ0 hβ1 (hG.lpNorm_le θ)

private theorem sum_Icc_pow_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (T : ℕ) :
    (∑ t ∈ Finset.Icc 1 T, γ ^ t) ≤ γ / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hbij : ∑ t ∈ Finset.Icc 1 T, γ ^ t = γ * ∑ k ∈ Finset.range T, γ ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun t _ ↦ t - 1)
      (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega))
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        have := Finset.mem_Icc.mp ht₁; have := Finset.mem_Icc.mp ht₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega),
        by omega⟩)
      (fun t ht ↦ by
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht1])
  have hgeom : (∑ k ∈ Finset.range T, γ ^ k) ≤ 1 / (1 - γ) := by
    rw [geom_sum_eq hγ1.ne, show (γ ^ T - 1) / (γ - 1) = (1 - γ ^ T) / (1 - γ) by
      rw [← neg_div_neg_eq]; ring_nf]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hγ0 T)) h1γ.le
  rw [hbij]
  exact (mul_le_mul_of_nonneg_left hgeom hγ0).trans_eq (by ring)

private theorem sum_driftRMSBound_le (L_p γ G σ β η : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hG : 0 ≤ G) (T : ℕ) :
    (∑ t ∈ Finset.Icc 1 T, driftRMSBound L_p γ G σ β η t) ≤
      G * γ / (1 - γ) + (T : ℝ) * (theoryD L_p γ G σ β * η) := by
  simp_rw [driftRMSBound_def]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    show T + 1 - 1 = T by omega, nsmul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (sum_Icc_pow_le hγ0 hγ1 T) hG
  linarith [show G * (γ / (1 - γ)) = G * γ / (1 - γ) by ring]

private theorem theoryRT_le_add_div_sqrt {C1 C2 : ℝ} (hC2 : 0 ≤ C2) {T : ℕ} (hT : 1 ≤ T) :
    theoryRT C1 C2 T ≤ (C1 + C2) / Real.sqrt (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_ge : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsqrt_ge : 1 ≤ Real.sqrt (T : ℝ) := by simpa using Real.sqrt_le_sqrt hT_ge
  have hsqrt_le : Real.sqrt (T : ℝ) ≤ (T : ℝ) := by
    calc Real.sqrt (T : ℝ) = 1 * Real.sqrt (T : ℝ) := (one_mul _).symm
      _ ≤ Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_ge hsqrt_pos.le
      _ = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
  have hdiv_le : C2 / (T : ℝ) ≤ C2 / Real.sqrt (T : ℝ) :=
    div_le_div_of_nonneg_left hC2 hsqrt_pos hsqrt_le
  rw [theoryRT_def, add_div]
  linarith

private theorem integral_grad_norm_sq_le_rpow_mul_lpNorm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ}
    {L_p G σ γ β : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {eta : ℕ → ℝ} {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hsm : IsDualSmooth β L_p f gradF)
    (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0) (t : ℕ) :
    ∫ ω, ‖gradF (stochTheta γ β eta grad theta0 (t - 1) ω)‖ ^ 2 ∂μ ≤
      G ^ (1 - β) * ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradF (stochTheta γ β eta grad theta0 (t - 1) ω)) ^ (1 + β) ∂μ := by
  have hlp := integrable_gradF_stochTheta_lpNorm_rpow (γ := γ) (eta := eta) (grad := grad)
    (theta0 := theta0) hβ0 hβ1 hsm hG (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs) (t - 1)
  have hmono := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hlp.const_mul (G ^ (1 - β))) (Eventually.of_forall fun ω ↦
      norm_sq_le_gradBound_mul_lpNorm_rpow hβ0 hβ1 hG _)
  rwa [integral_const_mul] at hmono

private theorem avg_grad_norm_sq_le_rpow_mul_avg_lpNorm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ}
    {L_p G σ γ β : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {eta : ℕ → ℝ} {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hsm : IsDualSmooth β L_p f gradF)
    (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0) (T : ℕ) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradF (stochTheta γ β eta grad theta0
        (t - 1) ω)‖ ^ 2 ∂μ ≤
      G ^ (1 - β) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradF (stochTheta γ β eta grad theta0 (t - 1) ω)) ^ (1 + β) ∂μ) := by
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg T))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦ integral_grad_norm_sq_le_rpow_mul_lpNorm hβ0 hβ1 hsm hG hcond t

/-- **Master stationarity bound** (`\label{eq:master-bound}`, `proofs.tex:149-153`):
for any constant step size $\eta > 0$ and horizon $T \ge 1$ under Assumptions 1–2,
$A \frac{1}{T} \sum_{t=1}^T \mathbb{E}\|\bar{\mathbf{g}}_t\|_q^q \le
\frac{\Delta_0}{\eta T} + \left(\frac{L_p M}{2} + B D\right)\eta +
\frac{B G \gamma}{h T} + K_\beta h^{-\beta} \frac{1}{T}\sum_{t=1}^T \nu_t$. -/
theorem master_stationarity_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ}
    {L_p fStar G σ γ β η : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η)
    {T : ℕ} (hT : 1 ≤ T) (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β (fun _ ↦ η) gradF grad theta0) :
    theoryA γ β * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradF (stochTheta γ β (fun _ ↦ η) grad theta0 (t - 1) ω)) ^ (1 + β) ∂μ) ≤
      (f theta0 - fStar) / (η * (T : ℝ)) +
        (L_p * theoryM γ G σ β / 2 + theoryB γ G σ β * theoryD L_p γ G σ β) * η +
        theoryB γ G σ β * G * γ / ((1 - γ) * (T : ℝ)) +
        youngConst β * (1 - γ) ^ (-β) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
            (gradNoise γ β (fun _ ↦ η) gradF grad theta0 t ω) ^ (1 + β) ∂μ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hηT_pos : 0 < η * (T : ℝ) := mul_pos hη hT_pos
  have htel := telescoped_expected_inner_le hγ0 hγ1 hβ0 hβ1 hsm hfb hG hcond T
  have halign_sum :
      theoryA γ β * ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradF (stochTheta γ β (fun _ ↦ η) grad theta0 (t - 1) ω)) ^ (1 + β) ∂μ -
        (1 - γ) * youngConst β * ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (noiseTerm γ β (fun _ ↦ η) gradF grad theta0 t ω) ^ (1 + β) ∂μ -
        theoryB γ G σ β * ∑ t ∈ Finset.Icc 1 T, driftRMSBound L_p γ G σ β η t ≤
      ∑ t ∈ Finset.Icc 1 T, ∫ ω, ⟪gradF (stochTheta γ β (fun _ ↦ η) grad theta0 (t - 1) ω),
        signedPower β (stochMomentum γ β (fun _ ↦ η) grad theta0 t ω)⟫_ℝ ∂μ := by
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using
      Finset.sum_le_sum (s := Finset.Icc 1 T) fun t ht ↦
        expected_alignment_ge hγ0 hγ1 hβ0 hβ1 hη.le hsm hG hcond (Finset.mem_Icc.mp ht).1
  have hmul := (mul_le_mul_of_nonneg_left halign_sum hη.le).trans htel
  have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hηT_pos.le)
  have hlhs_eq :
      (η * (T : ℝ))⁻¹ * (η * (theoryA γ β * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
            (gradF (stochTheta γ β (fun _ ↦ η) grad theta0 (t - 1) ω)) ^ (1 + β) ∂μ -
        (1 - γ) * youngConst β * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
            (noiseTerm γ β (fun _ ↦ η) gradF grad theta0 t ω) ^ (1 + β) ∂μ -
        theoryB γ G σ β * ∑ t ∈ Finset.Icc 1 T, driftRMSBound L_p γ G σ β η t)) =
      theoryA γ β * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
            (gradF (stochTheta γ β (fun _ ↦ η) grad theta0 (t - 1) ω)) ^ (1 + β) ∂μ) -
        (1 - γ) * youngConst β * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
            (noiseTerm γ β (fun _ ↦ η) gradF grad theta0 t ω) ^ (1 + β) ∂μ) -
        theoryB γ G σ β * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
          driftRMSBound L_p γ G σ β η t) := by
    field_simp [hη.ne', hT_pos.ne']
  have hrhs_eq :
      (η * (T : ℝ))⁻¹ * ((f theta0 - fStar) + L_p * theoryM γ G σ β / 2 * (T : ℝ) * η ^ 2) =
        (f theta0 - fStar) / (η * (T : ℝ)) + L_p * theoryM γ G σ β / 2 * η := by
    field_simp [hη.ne', hT_pos.ne']
  rw [hlhs_eq, hrhs_eq] at hdiv
  have hB_nn : 0 ≤ theoryB γ G σ β := theoryB_nonneg hγ1 hG.pos.le
  have hdrift_le :
      theoryB γ G σ β * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
          driftRMSBound L_p γ G σ β η t) ≤
        theoryB γ G σ β * theoryD L_p γ G σ β * η +
          theoryB γ G σ β * G * γ / ((1 - γ) * (T : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sum_driftRMSBound_le L_p γ G σ β η hγ0 hγ1 hG.pos.le T)
        (inv_nonneg.mpr hT_pos.le)) hB_nn
    refine h1.trans_eq ?_
    field_simp [h1γ.ne', hT_pos.ne']
    ring
  have hnoise_coeff_nn : 0 ≤ (1 - γ) * youngConst β * (T : ℝ)⁻¹ :=
    mul_nonneg (mul_nonneg h1γ.le (youngConst_pos hβ0).le) (inv_nonneg.mpr hT_pos.le)
  have hnoise_le :
      (1 - γ) * youngConst β * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
            (noiseTerm γ β (fun _ ↦ η) gradF grad theta0 t ω) ^ (1 + β) ∂μ) ≤
        youngConst β * (1 - γ) ^ (-β) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
            (gradNoise γ β (fun _ ↦ η) gradF grad theta0 t ω) ^ (1 + β) ∂μ) := by
    have hsum := sum_expected_noiseTerm_lpNorm_rpow_le hγ0 hγ1 hβ0 hβ1 hsm hcond T
    have h1 := mul_le_mul_of_nonneg_left hsum hnoise_coeff_nn
    have hpow : (1 - γ) * (1 - γ) ^ (-(1 + β)) = (1 - γ) ^ (-β) := by
      calc (1 - γ) * (1 - γ) ^ (-(1 + β))
          = (1 - γ) ^ (1 : ℝ) * (1 - γ) ^ (-(1 + β)) := by rw [Real.rpow_one]
        _ = (1 - γ) ^ (1 + -(1 + β)) := (Real.rpow_add h1γ _ _).symm
        _ = (1 - γ) ^ (-β) := by congr 1; ring
    refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
    calc
      (1 - γ) * youngConst β * (T : ℝ)⁻¹ * ((1 - γ) ^ (-(1 + β)) *
          ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
            (gradNoise γ β (fun _ ↦ η) gradF grad theta0 t ω) ^ (1 + β) ∂μ)
          = youngConst β * ((1 - γ) * (1 - γ) ^ (-(1 + β))) * ((T : ℝ)⁻¹ *
            ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
              (gradNoise γ β (fun _ ↦ η) gradF grad theta0 t ω) ^ (1 + β) ∂μ) := by ring
      _ = youngConst β * (1 - γ) ^ (-β) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
            ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
              (gradNoise γ β (fun _ ↦ η) gradF grad theta0 t ω) ^ (1 + β) ∂μ) := by
            rw [hpow]
  linarith

/-! ### Section 2: Theorem 1 — Finite-Horizon Stationarity Bound -/

/-- **Theorem 1** (`\label{thm:convergence}`,
`theory_main.tex:20-29`): under Assumptions 1–2, with constant horizon-dependent step size
$\eta = c / \sqrt{T}$ ($c > 0$, $T \ge 1$),
$\frac{1}{T} \sum_{t=1}^T \mathbb{E}\|\bar{\mathbf{g}}_t\|_q^q \le R_T +
C_\beta \frac{1}{T} \sum_{t=1}^T \nu_t$. -/
theorem finite_horizon_stationarity_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ}
    {L_p fStar G σ γ β c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c)
    {T : ℕ} (hT : 1 ≤ T) (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)) ^
          (1 + β) ∂μ ≤
      theoryRT (theoryC1 (f theta0 - fStar) c L_p γ G σ β) (theoryC2 γ G σ β) T +
        theoryCBeta β * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
            (gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 t ω) ^
              (1 + β) ∂μ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hη_pos : 0 < c / Real.sqrt (T : ℝ) := div_pos hc hsqrt_pos
  have hA_pos : 0 < theoryA γ β := theoryA_pos hγ1
  have hmaster := master_stationarity_bound hγ0 hγ1 hβ0 hβ1 hη_pos hT hsm hfb hG hcond
  have hmul := mul_le_mul_of_nonneg_left hmaster (inv_nonneg.mpr hA_pos.le)
  have hlhs :
      (theoryA γ β)⁻¹ * (theoryA γ β * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
            (gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)) ^
              (1 + β) ∂μ)) =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)) ^
            (1 + β) ∂μ := by
    rw [← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul]
  have hrhs_c1 :
      (theoryA γ β)⁻¹ * ((f theta0 - fStar) / (c / Real.sqrt (T : ℝ) * (T : ℝ)) +
          (L_p * theoryM γ G σ β / 2 + theoryB γ G σ β * theoryD L_p γ G σ β) *
            (c / Real.sqrt (T : ℝ))) =
        theoryC1 (f theta0 - fStar) c L_p γ G σ β / Real.sqrt (T : ℝ) := by
    have hdenom : c / Real.sqrt (T : ℝ) * (T : ℝ) = c * Real.sqrt (T : ℝ) := by
      rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
    rw [hdenom, theoryC1_def]
    field_simp [hc.ne', hsqrt_pos.ne']
  have hrhs_c2 :
      (theoryA γ β)⁻¹ * (theoryB γ G σ β * G * γ / ((1 - γ) * (T : ℝ))) =
        theoryC2 γ G σ β / (T : ℝ) := by
    rw [theoryC2_def]
    field_simp [hA_pos.ne', h1γ.ne', hT_pos.ne']
  have hrhs_cbeta :
      (theoryA γ β)⁻¹ * (youngConst β * (1 - γ) ^ (-β)) = theoryCBeta β := by
    have hpow_ne : (1 - γ) ^ (-β) ≠ 0 := (Real.rpow_pos_of_pos h1γ (-β)).ne'
    rw [theoryA_def, theoryCBeta_def, mul_inv, ← Real.rpow_neg zero_le_two, neg_neg]
    field_simp [hpow_ne]
  rw [hlhs] at hmul
  refine hmul.trans_eq ?_
  rw [mul_add, mul_add, hrhs_c1, hrhs_c2, ← mul_assoc, hrhs_cbeta, ← theoryRT_def]

/-- Average expected squared Euclidean gradient bound in terms of the actual noise moments
$\nu_t = \mathbb{E}\|\boldsymbol{\xi}_t\|_q^q$. -/
theorem avg_expected_grad_norm_sq_le_stationarity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ}
    {L_p fStar G σ γ β c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c)
    {T : ℕ} (hT : 1 ≤ T) (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradF (stochTheta γ β
        (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)‖ ^ 2 ∂μ ≤
      G ^ (1 - β) *
        (theoryRT (theoryC1 (f theta0 - fStar) c L_p γ G σ β) (theoryC2 γ G σ β) T +
          theoryCBeta β * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
            ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
              (gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 t ω) ^
                (1 + β) ∂μ)) := by
  exact (avg_grad_norm_sq_le_rpow_mul_avg_lpNorm hβ0 hβ1 hsm hG hcond T).trans
    (mul_le_mul_of_nonneg_left
      (finite_horizon_stationarity_bound hγ0 hγ1 hβ0 hβ1 hc hT hsm hfb hG hcond)
      (Real.rpow_nonneg hG.pos.le _))

/-- Average expected squared Euclidean gradient bound with uniform noise moment $\sigma^q$. -/
theorem avg_expected_grad_norm_sq_le_stationarity_uniform {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ}
    {L_p fStar G σ γ β c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c)
    {T : ℕ} (hT : 1 ≤ T) (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradF (stochTheta γ β
        (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)‖ ^ 2 ∂μ ≤
      G ^ (1 - β) *
        (theoryRT (theoryC1 (f theta0 - fStar) c L_p γ G σ β) (theoryC2 γ G σ β) T +
          theoryCBeta β * σ ^ (1 + β)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnoise_avg :
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 t ω) ^ (1 + β) ∂μ ≤
        σ ^ (1 + β) := by
    calc
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 t ω) ^ (1 + β) ∂μ
          ≤ (T : ℝ)⁻¹ * ∑ _t ∈ Finset.Icc 1 T, σ ^ (1 + β) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦
          hcond.integral_gradNoise_lpNorm_rpow_le (Finset.mem_Icc.mp ht).1)
          (inv_nonneg.mpr hT_pos.le)
      _ = σ ^ (1 + β) := by
        rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul,
          inv_mul_cancel_left₀ hT_pos.ne']
  have havg := avg_expected_grad_norm_sq_le_stationarity hγ0 hγ1 hβ0 hβ1 hc hT hsm hfb hG hcond
  refine havg.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hG.pos.le _))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hnoise_avg (theoryCBeta_pos hβ0).le)

private theorem inf'_le_avg_Icc {T : ℕ} (hT : 1 ≤ T) (g : ℕ → ℝ) :
    (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ g ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, g t := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : (Finset.Icc 1 T).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  have hsum : (T : ℝ) * (Finset.Icc 1 T).inf' hne g ≤ ∑ t ∈ Finset.Icc 1 T, g t := by
    calc (T : ℝ) * (Finset.Icc 1 T).inf' hne g
        = ∑ _t ∈ Finset.Icc 1 T, (Finset.Icc 1 T).inf' hne g := by
          rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.Icc 1 T, g t := Finset.sum_le_sum fun t ht ↦ Finset.inf'_le g ht
  exact (le_inv_mul_iff₀ hT_pos).mpr hsum

/-- **Theorem 1 (minimum iterate, `theory_main.tex:28`)**:
$\min_{t \le T} \mathbb{E}\|\bar{\mathbf{g}}_t\|_2^2 \le G^{1-\beta}(R_T + C_\beta \sigma^q)$. -/
theorem min_step_expected_grad_norm_sq_le_stationarity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ}
    {L_p fStar G σ γ β c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c)
    {T : ℕ} (hT : 1 ≤ T) (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0) :
    (Finset.Icc 1 T).inf' (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩) (fun t ↦
        ∫ ω, ‖gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)‖ ^
          2 ∂μ) ≤
      G ^ (1 - β) *
        (theoryRT (theoryC1 (f theta0 - fStar) c L_p γ G σ β) (theoryC2 γ G σ β) T +
          theoryCBeta β * σ ^ (1 + β)) :=
  (inf'_le_avg_Icc hT _).trans
    (avg_expected_grad_norm_sq_le_stationarity_uniform hγ0 hγ1 hβ0 hβ1 hc hT hsm hfb hG hcond)

/-- **Theorem 1 (existential iterate form)**: there exists $t \in \{1, \dots, T\}$ with
$\mathbb{E}\|\bar{\mathbf{g}}_t\|_2^2 \le G^{1-\beta}(R_T + C_\beta \sigma^q)$. -/
theorem exists_step_expected_grad_norm_sq_le_stationarity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ}
    {L_p fStar G σ γ β c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c)
    {T : ℕ} (hT : 1 ≤ T) (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0) :
    ∃ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)‖ ^
          2 ∂μ ≤
        G ^ (1 - β) *
          (theoryRT (theoryC1 (f theta0 - fStar) c L_p γ G σ β) (theoryC2 γ G σ β) T +
            theoryCBeta β * σ ^ (1 + β)) := by
  obtain ⟨t, ht, hmin⟩ := Finset.exists_mem_eq_inf'
    (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ : (Finset.Icc 1 T).Nonempty) (fun s ↦
      ∫ ω, ‖gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (s - 1) ω)‖ ^ 2 ∂μ)
  exact ⟨t, ht, hmin ▸
    min_step_expected_grad_norm_sq_le_stationarity hγ0 hγ1 hβ0 hβ1 hc hT hsm hfb hG hcond⟩

/-! ### Section 3: Corollary 1 — Deterministic and Vanishing Noise -/

/-- **Corollary 1 (Zero-noise rate, `proofs.tex:162-167`)**: when $\sigma = 0$, the average
expected squared Euclidean gradient norm satisfies the $O(T^{-1/2})$ bound. -/
theorem vanishing_noise_zero_rate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ}
    {L_p fStar G γ β c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c)
    {T : ℕ} (hT : 1 ≤ T) (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF 0 γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradF (stochTheta γ β
        (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)‖ ^ 2 ∂μ ≤
      G ^ (1 - β) * (theoryC1 (f theta0 - fStar) c L_p γ G 0 β + theoryC2 γ G 0 β) /
        Real.sqrt (T : ℝ) := by
  have havg := avg_expected_grad_norm_sq_le_stationarity_uniform hγ0 hγ1 hβ0 hβ1 hc hT hsm hfb
    hG hcond
  have hzero : (0 : ℝ) ^ (1 + β) = 0 := Real.zero_rpow (by linarith)
  have hC2 : 0 ≤ theoryC2 γ G 0 β := theoryC2_nonneg hγ0 hγ1 hG.pos.le
  have hrt := theoryRT_le_add_div_sqrt (C1 := theoryC1 (f theta0 - fStar) c L_p γ G 0 β) hC2 hT
  rw [hzero, mul_zero, add_zero] at havg
  exact havg.trans ((mul_le_mul_of_nonneg_left hrt (Real.rpow_nonneg hG.pos.le _)).trans_eq
    (mul_div_assoc _ _ _).symm)

/-- **Corollary 1 (Zero-noise rate, minimum over iterates)**: when $\sigma = 0$, the minimum
expected squared Euclidean gradient norm satisfies the $O(T^{-1/2})$ bound. -/
theorem vanishing_noise_zero_rate_min {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ}
    {L_p fStar G γ β c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c)
    {T : ℕ} (hT : 1 ≤ T) (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF 0 γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0) :
    (Finset.Icc 1 T).inf' (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩) (fun t ↦
        ∫ ω, ‖gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)‖ ^
          2 ∂μ) ≤
      G ^ (1 - β) * (theoryC1 (f theta0 - fStar) c L_p γ G 0 β + theoryC2 γ G 0 β) /
        Real.sqrt (T : ℝ) :=
  (inf'_le_avg_Icc hT _).trans
    (vanishing_noise_zero_rate hγ0 hγ1 hβ0 hβ1 hc hT hsm hfb hG hcond)

/-- The finite-horizon rate envelope $R_T = C_1 / \sqrt{T} + C_2 / T$ tends to $0$ as
$T \to \infty$. -/
theorem tendsto_theoryRT_zero (C1 C2 : ℝ) : Tendsto (theoryRT C1 C2) atTop (𝓝 0) := by
  have hfun : theoryRT C1 C2 = fun T : ℕ ↦ C1 / Real.sqrt (T : ℝ) + C2 / (T : ℝ) :=
    funext (theoryRT_def C1 C2)
  rw [hfun]
  have h1 : Tendsto (fun T : ℕ ↦ C1 / Real.sqrt (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun T : ℕ ↦ C2 / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [add_zero] using h1.add h2

/-- **Corollary 1 (Horizon envelope limit)**: if $T^{-1} \sum_{t=1}^T \bar{\nu}_t \to 0$, then
$R_T + C_\beta T^{-1} \sum_{t=1}^T \bar{\nu}_t \to 0$. -/
theorem vanishing_noise_bound_tendsto_zero (C1 C2 β : ℝ) {nuBar : ℕ → ℝ}
    (hnu : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, nuBar t) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦
        theoryRT C1 C2 T + theoryCBeta β * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, nuBar t))
      atTop (𝓝 0) := by
  simpa only [mul_zero, add_zero] using
    (tendsto_theoryRT_zero C1 C2).add (tendsto_const_nhds.mul hnu)

/-- **Corollary 1 (Vanishing-noise horizon limit, `proofs.tex:162-167`)**: for a family of
horizon-dependent runs $(\Omega_T, \mu_T, \mathcal{F}^T, \mathbf{g}^T)$ satisfying Assumptions 1–2
with uniform envelope $\sigma$ and $\nu_t^{(T)} \le \bar{\nu}_t$ where
$T^{-1} \sum_{t=1}^T \bar{\nu}_t \to 0$, the average expected squared Euclidean gradient norm
tends to $0$ as $T \to \infty$. -/
theorem vanishing_noise_tendsto_zero {Ω_T : ℕ → Type*} [∀ T, MeasurableSpace (Ω_T T)]
    (μ_T : ∀ T, Measure (Ω_T T)) [∀ T, IsProbabilityMeasure (μ_T T)]
    (mF_T : ∀ T, ℕ → MeasurableSpace (Ω_T T)) {d : ℕ} {L_p fStar G σ γ β c : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (grad_T : ∀ T, ℕ → Ω_T T → EuclideanSpace ℝ (Fin d)) {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c)
    (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF)
    (hcond : ∀ T : ℕ, 1 ≤ T → HasCondLpNoiseBound (μ_T T) (mF_T T) σ γ β
      (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF (grad_T T) theta0)
    {nuBar : ℕ → ℝ}
    (hnu_le : ∀ T t : ℕ, 1 ≤ t → t ≤ T →
      ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF (grad_T T) theta0 t ω) ^
          (1 + β) ∂(μ_T T) ≤ nuBar t)
    (hnu_tend : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, nuBar t)
      atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ))
        (grad_T T) theta0 (t - 1) ω)‖ ^ 2 ∂(μ_T T)) atTop (𝓝 0) := by
  let C1 := theoryC1 (f theta0 - fStar) c L_p γ G σ β
  let C2 := theoryC2 γ G σ β
  have hbound : Tendsto (fun T : ℕ ↦ G ^ (1 - β) *
      (theoryRT C1 C2 T + theoryCBeta β * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, nuBar t)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (vanishing_noise_bound_tendsto_zero C1 C2 β hnu_tend)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
      (Finset.sum_nonneg fun t _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  · refine eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    have havg := avg_expected_grad_norm_sq_le_stationarity hγ0 hγ1 hβ0 hβ1 hc hT hsm hfb hG
      (hcond T hT)
    have hsum_nu :
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
            (gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF (grad_T T) theta0 t ω) ^
              (1 + β) ∂(μ_T T) ≤
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, nuBar t :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦
        hnu_le T t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2)
        (inv_nonneg.mpr (Nat.cast_nonneg T))
    refine havg.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hG.pos.le _))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_nu (theoryCBeta_pos hβ0).le)

/-! ### Section 4: Corollary 2 — Relative-Noise Condition -/

section RelativeNoise

/-- **Corollary 2 (Relative-noise condition, `proofs.tex:169-171`)**:
$\mathbb{E}[\|\boldsymbol{\xi}_t\|_q^q \mid \mathcal{F}_{t-1}] \le
\rho^q \|\bar{\mathbf{g}}_t\|_q^q$ with $\rho \ge 0$. -/
def HasCondRelativeNoiseBound {Ω : Type*} [m0 : MeasurableSpace Ω] {d : ℕ} (μ : Measure Ω)
    (mF : ℕ → MeasurableSpace Ω) (ρ γ β : ℝ) (eta : ℕ → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (theta0 : EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ ρ ∧ (∀ s : ℕ, mF s ≤ m0) ∧ ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ ∧
    Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ ∧
    (μ[fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β) | mF (t - 1)] ≤ᵐ[μ]
      fun ω ↦ ρ ^ (1 + β) * Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradF (stochTheta γ β eta grad theta0 (t - 1) ω)) ^ (1 + β))

theorem hasCondRelativeNoiseBound_def {Ω : Type*} [m0 : MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (mF : ℕ → MeasurableSpace Ω) (ρ γ β : ℝ) (eta : ℕ → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (theta0 : EuclideanSpace ℝ (Fin d)) :
    HasCondRelativeNoiseBound μ mF ρ γ β eta gradF grad theta0 =
      (0 ≤ ρ ∧ (∀ s : ℕ, mF s ≤ m0) ∧ ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ ∧
        Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ ∧
        (μ[fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
            (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β) | mF (t - 1)] ≤ᵐ[μ]
          fun ω ↦ ρ ^ (1 + β) * Convex.lpNorm (ENNReal.ofReal (1 + β))
            (gradF (stochTheta γ β eta grad theta0 (t - 1) ω)) ^ (1 + β))) := by
  rfl

@[simp, grind =] theorem hasCondRelativeNoiseBound_iff {Ω : Type*} [m0 : MeasurableSpace Ω]
    {d : ℕ} {μ : Measure Ω} {mF : ℕ → MeasurableSpace Ω} {ρ γ β : ℝ} {eta : ℕ → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)} :
    HasCondRelativeNoiseBound μ mF ρ γ β eta gradF grad theta0 ↔
      0 ≤ ρ ∧ (∀ s : ℕ, mF s ≤ m0) ∧ ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ ∧
        Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ ∧
        (μ[fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
            (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β) | mF (t - 1)] ≤ᵐ[μ]
          fun ω ↦ ρ ^ (1 + β) * Convex.lpNorm (ENNReal.ofReal (1 + β))
            (gradF (stochTheta γ β eta grad theta0 (t - 1) ω)) ^ (1 + β)) := by
  rfl

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
  {mF : ℕ → MeasurableSpace Ω} {ρ γ β L_p fStar G : ℝ} {eta : ℕ → ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}

theorem HasCondRelativeNoiseBound.nonneg
    (h : HasCondRelativeNoiseBound μ mF ρ γ β eta gradF grad theta0) : 0 ≤ ρ := h.1

theorem HasCondRelativeNoiseBound.filtration_le
    (h : HasCondRelativeNoiseBound μ mF ρ γ β eta gradF grad theta0) (s : ℕ) : mF s ≤ m0 :=
  h.2.1 s

theorem HasCondRelativeNoiseBound.aestronglyMeasurable_grad
    (h : HasCondRelativeNoiseBound μ mF ρ γ β eta gradF grad theta0) {t : ℕ} (ht : 1 ≤ t) :
    AEStronglyMeasurable (grad t) μ := (h.2.2 t ht).1

theorem HasCondRelativeNoiseBound.integrable_gradNoise_lpNorm_rpow
    (h : HasCondRelativeNoiseBound μ mF ρ γ β eta gradF grad theta0) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ := (h.2.2 t ht).2.1

theorem HasCondRelativeNoiseBound.condExp_le
    (h : HasCondRelativeNoiseBound μ mF ρ γ β eta gradF grad theta0) {t : ℕ} (ht : 1 ≤ t) :
    μ[fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β) | mF (t - 1)] ≤ᵐ[μ]
      fun ω ↦ ρ ^ (1 + β) * Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradF (stochTheta γ β eta grad theta0 (t - 1) ω)) ^ (1 + β) := (h.2.2 t ht).2.2

/-- Under `HasBoundedDualGrad β G gradF`, the relative-noise condition yields a uniform
conditional $\ell_q^q$ noise bound with $\sigma = \rho G$. -/
theorem HasCondRelativeNoiseBound.hasCondLpNoiseBound
    (h : HasCondRelativeNoiseBound μ mF ρ γ β eta gradF grad theta0)
    (hβ0 : 0 < β) (hG : HasBoundedDualGrad β G gradF) :
    HasCondLpNoiseBound μ mF (ρ * G) γ β eta gradF grad theta0 := by
  refine hasCondLpNoiseBound_iff.mpr ⟨mul_nonneg h.nonneg hG.pos.le, h.filtration_le,
    fun t ht ↦ ⟨h.aestronglyMeasurable_grad ht, h.integrable_gradNoise_lpNorm_rpow ht, ?_⟩⟩
  refine (h.condExp_le ht).trans (Eventually.of_forall fun ω ↦ ?_)
  have h1β : 0 ≤ 1 + β := by linarith
  have hpow : Convex.lpNorm (ENNReal.ofReal (1 + β))
      (gradF (stochTheta γ β eta grad theta0 (t - 1) ω)) ^ (1 + β) ≤ G ^ (1 + β) :=
    Real.rpow_le_rpow (Convex.lpNorm_nonneg _ _) (hG.lpNorm_le _) h1β
  exact (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg h.nonneg _)).trans_eq
    (Real.mul_rpow h.nonneg hG.pos.le).symm

theorem HasCondRelativeNoiseBound.integral_gradNoise_lpNorm_rpow_le [IsFiniteMeasure μ]
    (h : HasCondRelativeNoiseBound μ mF ρ γ β eta gradF grad theta0)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hsm : IsDualSmooth β L_p f gradF)
    (hG : HasBoundedDualGrad β G gradF) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β) ∂μ ≤
      ρ ^ (1 + β) * ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradF (stochTheta γ β eta grad theta0 (t - 1) ω)) ^ (1 + β) ∂μ := by
  have hrhs_int := (integrable_gradF_stochTheta_lpNorm_rpow (γ := γ) (eta := eta) (grad := grad)
    (theta0 := theta0) hβ0 hβ1 hsm hG (fun _ hs ↦ h.aestronglyMeasurable_grad hs)
    (t - 1)).const_mul (ρ ^ (1 + β))
  have hmono := integral_mono_ae integrable_condExp hrhs_int (h.condExp_le ht)
  rw [integral_condExp (h.filtration_le (t - 1)), integral_const_mul] at hmono
  exact hmono

end RelativeNoise

/-- **Corollary 2 (Relative-noise stationarity bound, `proofs.tex:169-180`)**:
when $\mathbb{E}[\|\boldsymbol{\xi}_t\|_q^q \mid \mathcal{F}_{t-1}] \le
\rho^q \|\bar{\mathbf{g}}_t\|_q^q$ and $C_\beta \rho^q \le 1/2$,
$\frac{1}{T} \sum_{t=1}^T \mathbb{E}\|\bar{\mathbf{g}}_t\|_q^q \le 2 R_T$
where $R_T$ uses $\sigma = \rho G$. -/
theorem relative_noise_stationarity_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ}
    {L_p fStar G ρ γ β c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c)
    {T : ℕ} (hT : 1 ≤ T) (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF)
    (hrel : HasCondRelativeNoiseBound μ mF ρ γ β (fun _ ↦ c / Real.sqrt (T : ℝ))
      gradF grad theta0)
    (hsmall : theoryCBeta β * ρ ^ (1 + β) ≤ 1 / 2) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)) ^
          (1 + β) ∂μ ≤
      2 * theoryRT (theoryC1 (f theta0 - fStar) c L_p γ G (ρ * G) β)
        (theoryC2 γ G (ρ * G) β) T := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  let S := (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
    (gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)) ^ (1 + β) ∂μ
  have hS_nn : 0 ≤ S := mul_nonneg (inv_nonneg.mpr hT_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
      Real.rpow_nonneg (Convex.lpNorm_nonneg _ _) _)
  have hcond := hrel.hasCondLpNoiseBound hβ0 hG
  have hfh := finite_horizon_stationarity_bound hγ0 hγ1 hβ0 hβ1 hc hT hsm hfb hG hcond
  have hnoise :
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 t ω) ^ (1 + β) ∂μ ≤
        ρ ^ (1 + β) * S := by
    calc
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 t ω) ^ (1 + β) ∂μ
          ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ρ ^ (1 + β) *
            ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
              (gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)) ^
                (1 + β) ∂μ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦
          hrel.integral_gradNoise_lpNorm_rpow_le hβ0 hβ1 hsm hG (Finset.mem_Icc.mp ht).1)
          (inv_nonneg.mpr hT_pos.le)
      _ = ρ ^ (1 + β) * S := by rw [← Finset.mul_sum]; ring
  have h1 : S ≤ theoryRT (theoryC1 (f theta0 - fStar) c L_p γ G (ρ * G) β)
      (theoryC2 γ G (ρ * G) β) T + (theoryCBeta β * ρ ^ (1 + β)) * S := by
    have hmul := mul_le_mul_of_nonneg_left hnoise (theoryCBeta_pos hβ0).le
    linarith [show theoryCBeta β * (ρ ^ (1 + β) * S) = (theoryCBeta β * ρ ^ (1 + β)) * S by ring]
  have h2 : (theoryCBeta β * ρ ^ (1 + β)) * S ≤ (1 / 2) * S :=
    mul_le_mul_of_nonneg_right hsmall hS_nn
  linarith

/-- **Corollary 2 ($O(T^{-1/2})$ explicit rate)**: under the relative-noise condition with
$C_\beta \rho^q \le 1/2$,
$\frac{1}{T} \sum_{t=1}^T \mathbb{E}\|\bar{\mathbf{g}}_t\|_q^q \le 2 (C_1 + C_2) / \sqrt{T}$. -/
theorem relative_noise_stationarity_bound_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ}
    {L_p fStar G ρ γ β c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c)
    {T : ℕ} (hT : 1 ≤ T) (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF)
    (hrel : HasCondRelativeNoiseBound μ mF ρ γ β (fun _ ↦ c / Real.sqrt (T : ℝ))
      gradF grad theta0)
    (hsmall : theoryCBeta β * ρ ^ (1 + β) ≤ 1 / 2) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)) ^
          (1 + β) ∂μ ≤
      2 * (theoryC1 (f theta0 - fStar) c L_p γ G (ρ * G) β + theoryC2 γ G (ρ * G) β) /
        Real.sqrt (T : ℝ) := by
  have hC2 : 0 ≤ theoryC2 γ G (ρ * G) β := theoryC2_nonneg hγ0 hγ1 hG.pos.le
  have h1 := relative_noise_stationarity_bound hγ0 hγ1 hβ0 hβ1 hc hT hsm hfb hG hrel hsmall
  have hrt := theoryRT_le_add_div_sqrt
    (C1 := theoryC1 (f theta0 - fStar) c L_p γ G (ρ * G) β) hC2 hT
  exact h1.trans ((mul_le_mul_of_nonneg_left hrt zero_le_two).trans_eq (mul_div_assoc _ _ _).symm)

/-- **Corollary 2 (Squared Euclidean gradient rate)**: under the relative-noise condition with
$C_\beta \rho^q \le 1/2$,
$\frac{1}{T} \sum_{t=1}^T \mathbb{E}\|\bar{\mathbf{g}}_t\|_2^2 \le 2 G^{1-\beta} R_T$. -/
theorem relative_noise_avg_grad_norm_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ}
    {L_p fStar G ρ γ β c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c)
    {T : ℕ} (hT : 1 ≤ T) (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF)
    (hrel : HasCondRelativeNoiseBound μ mF ρ γ β (fun _ ↦ c / Real.sqrt (T : ℝ))
      gradF grad theta0)
    (hsmall : theoryCBeta β * ρ ^ (1 + β) ≤ 1 / 2) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradF (stochTheta γ β
        (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)‖ ^ 2 ∂μ ≤
      2 * G ^ (1 - β) *
        theoryRT (theoryC1 (f theta0 - fStar) c L_p γ G (ρ * G) β)
          (theoryC2 γ G (ρ * G) β) T := by
  have hconv := avg_grad_norm_sq_le_rpow_mul_avg_lpNorm hβ0 hβ1 hsm hG
    (hrel.hasCondLpNoiseBound hβ0 hG) T
  have hst := relative_noise_stationarity_bound hγ0 hγ1 hβ0 hβ1 hc hT hsm hfb hG hrel hsmall
  exact (hconv.trans (mul_le_mul_of_nonneg_left hst (Real.rpow_nonneg hG.pos.le _))).trans_eq
    (by ring)

/-- **Corollary 2 (Squared Euclidean gradient $O(T^{-1/2})$ rate)**:
under the relative-noise condition with $C_\beta \rho^q \le 1/2$,
$\frac{1}{T} \sum_{t=1}^T \mathbb{E}\|\bar{\mathbf{g}}_t\|_2^2 \le
2 G^{1-\beta} (C_1 + C_2) / \sqrt{T}$. -/
theorem relative_noise_avg_grad_norm_sq_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ}
    {L_p fStar G ρ γ β c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c)
    {T : ℕ} (hT : 1 ≤ T) (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF)
    (hrel : HasCondRelativeNoiseBound μ mF ρ γ β (fun _ ↦ c / Real.sqrt (T : ℝ))
      gradF grad theta0)
    (hsmall : theoryCBeta β * ρ ^ (1 + β) ≤ 1 / 2) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradF (stochTheta γ β
        (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)‖ ^ 2 ∂μ ≤
      2 * G ^ (1 - β) *
        (theoryC1 (f theta0 - fStar) c L_p γ G (ρ * G) β + theoryC2 γ G (ρ * G) β) /
        Real.sqrt (T : ℝ) := by
  have hC2 : 0 ≤ theoryC2 γ G (ρ * G) β := theoryC2_nonneg hγ0 hγ1 hG.pos.le
  have h1 := relative_noise_avg_grad_norm_sq_le hγ0 hγ1 hβ0 hβ1 hc hT hsm hfb hG hrel hsmall
  have hrt := theoryRT_le_add_div_sqrt
    (C1 := theoryC1 (f theta0 - fStar) c L_p γ G (ρ * G) β) hC2 hT
  exact h1.trans ((mul_le_mul_of_nonneg_left hrt
    (mul_nonneg zero_le_two (Real.rpow_nonneg hG.pos.le _))).trans_eq (mul_div_assoc _ _ _).symm)

end Papers.arxiv_2605_10335
