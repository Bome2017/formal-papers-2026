module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, Vitaly Volpert,
   "Solvability of a class of integro-differential equations with Laplace and bi-Laplace
   operators", arXiv:2603.07804, https://arxiv.org/abs/2603.07804v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_07804/README.md.
-/

public import Papers.arxiv_2603_07804.BiharmonicOperator
public import Papers.arxiv_2603_07804.CalculusNemytskii

/-!
# Linear Poisson Equation $[-\Delta + \Delta^2] u = f$ and Convolution Resolvent

This module formalizes the linear elliptic solvability results in Section 4 and the Fourier
convolution resolvent estimates used in Sections 2 and 3 of Vitali Vougalter and Vitaly Volpert,
*"Solvability of a class of integro-differential equations with Laplace and bi-Laplace operators"*
(`arXiv:2603.07804v1`), proved under standard Lean axioms.

## Main declarations

* `IsLinearPoissonSol`, `existsUnique_linearPoisson_sol`, `linearPoissonSol`: existence and
  uniqueness in $H^4(\mathbb{R}^d)$ ($d \ge 5$) of the solution to
  $[-\Delta + \Delta^2] u = f(x)$ for $f \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$
  (`Lemma 4.1`), together with nontriviality
  `linearPoissonSol_ne_zero` and quantitative $L^2$ and $\Delta^2$ norm bounds
  (`norm_linearPoissonSol_toLp_sq_le`; `norm_linearPoissonSol_biharmonicL2_le`).
* `tendsto_linearPoissonSol_of_tendsto_L1_L2`: solvability in the sense of sequences in
  $H^4(\mathbb{R}^d)$ under simultaneous $L^1(\mathbb{R}^d)$ and $L^2(\mathbb{R}^d)$ convergence
  $f_n \to f$ (`Lemma 4.2`).
* `convResolvent`, `norm_convResolvent_toLp_sq_le`, `norm_convResolvent_biharmonicL2_sq_le`:
  unique $H^4(\mathbb{R}^d)$ solution to $[-\Delta + \Delta^2] u = \varepsilon (\mathcal{K} * G)$
  and its optimal Fourier-splitting $L^2$ and $\Delta^2$ estimates.
-/

public section
noncomputable section

namespace Papers.arxiv_2603_07804

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform InnerProductSpace Convolution Topology

/-! ### 1. Helper lemmas for Fourier symbols and $L^2(\mathbb{R}^d)$ integral norms -/

section LinearPoissonHelpers

private lemma ae_eq_fourierStdReal_toLp {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (⇑(fourierStdL2Equiv d (Complex.ofRealCLM.compLp (hf₂.toLp f))) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fourierStdReal f := by
  have hfc₁ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ)) volume := hf₁.ofReal
  have hfc₂ : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ)) 2 volume := hf₂.ofReal
  have htoLp : Complex.ofRealCLM.compLp (hf₂.toLp f) =
      hfc₂.toLp (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ)) := by
    apply Lp.ext_iff.mpr
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hf₂.toLp f),
      hf₂.coeFn_toLp, hfc₂.coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, Complex.ofRealCLM_apply, hx2, hx3]
  rw [htoLp]
  exact ae_eq_fourierStd_of_integrable hfc₁ hfc₂

private lemma integral_norm_sq_fourierStdReal_eq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ p : EuclideanSpace ℝ (Fin d), ‖fourierStdReal f p‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin d), f x ^ 2 := by
  have h := integral_norm_sq_fourierStd_eq hf₁.ofReal hf₂.ofReal
  have hsq : ∫ x : EuclideanSpace ℝ (Fin d), ‖(f x : ℂ)‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin d), f x ^ 2 := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [sq_abs]
  simp only [fourierStdReal_def]
  exact h.trans hsq

private lemma linearPoisson_fourier_symbol_memLp {d : ℕ} (hd : 5 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
      fourierStdReal f p / ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ)
    let φ₄ : EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
      ((‖p‖ ^ 4 : ℝ) : ℂ) * ψ p
    MemLp ψ 2 volume ∧ MemLp φ₄ 2 volume ∧
      ∫ p : EuclideanSpace ℝ (Fin d), ‖ψ p‖ ^ 2 ≤
        (∫ x, |f x|) ^ 2 / (2 * Real.pi) ^ (d : ℝ) *
            (unitSphereMeasure d / ((d : ℝ) - 4)) +
          (1 / 4 : ℝ) * ∫ x, f x ^ 2 ∧
      ∫ p : EuclideanSpace ℝ (Fin d), ‖φ₄ p‖ ^ 2 ≤ ∫ x, f x ^ 2 := by
  dsimp only
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
    fourierStdReal f p / ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ)
  let φ₄ : EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
    ((‖p‖ ^ 4 : ℝ) : ℂ) * ψ p
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hd_real : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hFhat_mem : MemLp (fourierStdReal f) 2 volume :=
    (Lp.memLp (fourierStdL2Equiv d (Complex.ofRealCLM.compLp (hf₂.toLp f)))).ae_eq
      (ae_eq_fourierStdReal_toLp hf₁ hf₂)
  have hψ_meas : AEStronglyMeasurable ψ volume := by
    have hden : Continuous fun p : EuclideanSpace ℝ (Fin d) ↦
        ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ) := by fun_prop
    exact (hFhat_mem.aemeasurable.div hden.aemeasurable).aestronglyMeasurable
  have hφ₄_meas : AEStronglyMeasurable φ₄ volume := by
    have hmul : Continuous fun p : EuclideanSpace ℝ (Fin d) ↦ ((‖p‖ ^ 4 : ℝ) : ℂ) := by fun_prop
    exact hmul.aestronglyMeasurable.mul hψ_meas
  set C₁ : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * (∫ x, |f x|) ^ 2
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  have hψ_ball_pt : ∀ p : EuclideanSpace ℝ (Fin d), p ≠ 0 →
      ‖ψ p‖ ^ 2 ≤ C₁ * ‖p‖ ^ (-4 : ℝ) := by
    intro p hp
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hp4_pos : 0 < ‖p‖ ^ 4 := pow_pos hp_pos 4
    have hden_ge : ‖p‖ ^ 4 ≤ (‖p‖ ^ 2 + ‖p‖ ^ 4) ^ 2 := by
      have h1 : 0 ≤ ‖p‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ‖p‖ ^ 4 := pow_nonneg (norm_nonneg _) 4
      nlinarith [sq_nonneg (‖p‖ ^ 2)]
    have hF_bound : ‖fourierStdReal f p‖ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ x, |f x| :=
      norm_fourierStdReal_le f p
    have hF_sq : ‖fourierStdReal f p‖ ^ 2 ≤ C₁ := by
      have hsq : ‖fourierStdReal f p‖ ^ 2 ≤
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ x, |f x|) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (by positivity)]; exact hF_bound)
      have hpow : ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) := by
        rw [← Real.rpow_natCast ((2 * Real.pi) ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hpi_pos.le]
        congr 1
        push_cast
        ring
      rwa [mul_pow, hpow] at hsq
    have hψ_norm : ‖ψ p‖ ^ 2 = ‖fourierStdReal f p‖ ^ 2 / (‖p‖ ^ 2 + ‖p‖ ^ 4) ^ 2 := by
      dsimp only [ψ]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow]
    rw [hψ_norm]
    have hdiv : ‖fourierStdReal f p‖ ^ 2 / (‖p‖ ^ 2 + ‖p‖ ^ 4) ^ 2 ≤ C₁ / ‖p‖ ^ 4 :=
      div_le_div₀ (by positivity) hF_sq hp4_pos hden_ge
    have hrpow : (‖p‖ ^ 4)⁻¹ = ‖p‖ ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast ‖p‖ 4, ← Real.rpow_neg hp_pos.le]
      norm_num
    rw [div_eq_mul_inv C₁, hrpow] at hdiv
    exact hdiv
  have hint_ball_rpow : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖p‖ ^ (-4 : ℝ))
      (Metric.ball 0 1) volume := by
    have hexp_gt : (-1 : ℝ) < (d : ℝ) - 5 := by linarith
    have h1 : IntegrableOn (fun s : ℝ ↦ s ^ ((d : ℝ) - 5)) (Set.Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hexp_gt)
    have h2 : IntegrableOn (fun s : ℝ ↦ s ^ (d - 1) • s ^ (-4 : ℝ)) (Set.Ioo 0 1) := by
      refine h1.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      rw [smul_eq_mul, ← Real.rpow_natCast s (d - 1),
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, ← Real.rpow_add hs.1]
      ring_nf
    have h3 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖p - 0‖ ^ (-4 : ℝ))
        (Metric.ball 0 1) volume :=
      (TauCeti.integrableOn_fun_norm_sub_addHaar
        (E := EuclideanSpace ℝ (Fin d)) (μ := volume) (f := fun y : ℝ ↦ y ^ (-4 : ℝ))
        (c := 0) (r := 1)).mpr (by simpa [finrank_euclideanSpace_fin] using h2)
    simpa only [sub_zero] using h3
  have hψ_sq_ball : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖ψ p‖ ^ 2)
      (Metric.ball 0 1) volume := by
    refine (hint_ball_rpow.const_mul C₁).mono' (hψ_meas.norm.pow 2).restrict ?_
    have hnull : ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ ∈ ae volume :=
      compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))
    filter_upwards [ae_restrict_of_ae hnull] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hψ_ball_pt p hp
  have hψ_out_pt : ∀ p ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
      ‖ψ p‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖fourierStdReal f p‖ ^ 2 := by
    intro p hp
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hp
    have hden_ge : (1 / 2 : ℝ)⁻¹ ≤ ‖p‖ ^ 2 + ‖p‖ ^ 4 := by
      have hp2 : 1 ≤ ‖p‖ ^ 2 := one_le_pow₀ hp
      have hp4 : 1 ≤ ‖p‖ ^ 4 := one_le_pow₀ hp
      linarith
    have hψ_norm : ‖ψ p‖ = ‖fourierStdReal f p‖ / (‖p‖ ^ 2 + ‖p‖ ^ 4) := by
      dsimp only [ψ]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle1 : ‖ψ p‖ ≤ (1 / 2 : ℝ) * ‖fourierStdReal f p‖ := by
      rw [hψ_norm, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((inv_le_comm₀ (by positivity) (by norm_num)).mpr hden_ge) (norm_nonneg _)
    have hsq : ‖ψ p‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖fourierStdReal f p‖) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (by positivity)]; exact hle1)
    linarith [show ((1 / 2 : ℝ) * ‖fourierStdReal f p‖) ^ 2 =
      (1 / 4 : ℝ) * ‖fourierStdReal f p‖ ^ 2 by ring]
  have hF_sq_int :
      Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖fourierStdReal f p‖ ^ 2) volume :=
    hFhat_mem.norm.integrable_sq
  have hψ_sq_compl : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖ψ p‖ ^ 2)
      (Metric.ball 0 1)ᶜ volume := by
    refine (hF_sq_int.const_mul (1 / 4 : ℝ)).integrableOn.mono'
      (hψ_meas.norm.pow 2).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hψ_out_pt p hp
  have hψ_sq_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖ψ p‖ ^ 2) volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
    exact hψ_sq_ball.union hψ_sq_compl
  have hψ_mem : MemLp ψ 2 volume :=
    (memLp_two_iff_integrable_sq_norm hψ_meas).mpr hψ_sq_int
  have hφ₄_pt : ∀ᵐ p : EuclideanSpace ℝ (Fin d) ∂volume, ‖φ₄ p‖ ≤ ‖fourierStdReal f p‖ := by
    have hnull : ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ ∈ ae volume :=
      compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))
    filter_upwards [hnull] with p hp
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hden_pos : 0 < ‖p‖ ^ 2 + ‖p‖ ^ 4 := by positivity
    have hfrac_le : ‖p‖ ^ 4 / (‖p‖ ^ 2 + ‖p‖ ^ 4) ≤ 1 := by
      rw [div_le_one hden_pos]
      linarith [sq_nonneg ‖p‖]
    dsimp only [φ₄, ψ]
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      ← mul_div_assoc, mul_comm (‖p‖ ^ 4), mul_div_assoc]
    exact mul_le_of_le_one_right (norm_nonneg _) hfrac_le
  have hφ₄_mem : MemLp φ₄ 2 volume := hFhat_mem.norm.mono' hφ₄_meas hφ₄_pt
  have hψ_est : ∫ p : EuclideanSpace ℝ (Fin d), ‖ψ p‖ ^ 2 ≤
      (∫ x, |f x|) ^ 2 / (2 * Real.pi) ^ (d : ℝ) *
          (unitSphereMeasure d / ((d : ℝ) - 4)) +
        (1 / 4 : ℝ) * ∫ x, f x ^ 2 := by
    have hsplit : ∫ p : EuclideanSpace ℝ (Fin d), ‖ψ p‖ ^ 2 =
        (∫ p in Metric.ball 0 1, ‖ψ p‖ ^ 2) + (∫ p in (Metric.ball 0 1)ᶜ, ‖ψ p‖ ^ 2) :=
      (integral_add_compl measurableSet_ball hψ_sq_int).symm
    have h1 : ∫ p in Metric.ball 0 1, ‖ψ p‖ ^ 2 ≤
        C₁ * (unitSphereMeasure d / ((d : ℝ) - 4)) := by
      have hmono : ∫ p in Metric.ball 0 1, ‖ψ p‖ ^ 2 ≤
          ∫ p : EuclideanSpace ℝ (Fin d) in Metric.ball 0 1, C₁ * ‖p‖ ^ (-4 : ℝ) := by
        refine setIntegral_mono_ae_restrict hψ_sq_ball (hint_ball_rpow.const_mul C₁) ?_
        have hnull : ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ ∈ ae volume :=
          compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))
        filter_upwards [ae_restrict_of_ae hnull] with p hp
        exact hψ_ball_pt p hp
      rw [integral_const_mul, integral_ball_inv_norm_rpow_four hd zero_lt_one,
        Real.one_rpow, mul_one] at hmono
      exact hmono
    have h2 : ∫ p in (Metric.ball 0 1)ᶜ, ‖ψ p‖ ^ 2 ≤ (1 / 4 : ℝ) * ∫ x, f x ^ 2 := by
      have hmono : ∫ p in (Metric.ball 0 1)ᶜ, ‖ψ p‖ ^ 2 ≤
          ∫ p in (Metric.ball 0 1)ᶜ, (1 / 4 : ℝ) * ‖fourierStdReal f p‖ ^ 2 := by
        refine setIntegral_mono_ae_restrict hψ_sq_compl
          (hF_sq_int.const_mul (1 / 4 : ℝ)).integrableOn ?_
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with p hp
        exact hψ_out_pt p hp
      have huniv : ∫ p in (Metric.ball 0 1)ᶜ, (1 / 4 : ℝ) * ‖fourierStdReal f p‖ ^ 2 ≤
          ∫ p : EuclideanSpace ℝ (Fin d), (1 / 4 : ℝ) * ‖fourierStdReal f p‖ ^ 2 :=
        setIntegral_le_integral (hF_sq_int.const_mul (1 / 4 : ℝ))
          (.of_forall fun _ ↦ by positivity)
      rw [integral_const_mul (μ := volume), integral_norm_sq_fourierStdReal_eq hf₁ hf₂] at huniv
      exact hmono.trans huniv
    have hC₁_eq : C₁ * (unitSphereMeasure d / ((d : ℝ) - 4)) =
        (∫ x, |f x|) ^ 2 / (2 * Real.pi) ^ (d : ℝ) *
          (unitSphereMeasure d / ((d : ℝ) - 4)) := by
      dsimp only [C₁]
      rw [Real.rpow_neg hpi_pos.le, mul_comm ((2 * Real.pi) ^ (d : ℝ))⁻¹, ← div_eq_mul_inv]
    calc ∫ p : EuclideanSpace ℝ (Fin d), ‖ψ p‖ ^ 2
        = (∫ p in Metric.ball 0 1, ‖ψ p‖ ^ 2) +
            (∫ p in (Metric.ball 0 1)ᶜ, ‖ψ p‖ ^ 2) := hsplit
      _ ≤ C₁ * (unitSphereMeasure d / ((d : ℝ) - 4)) + (1 / 4 : ℝ) * ∫ x, f x ^ 2 :=
          add_le_add h1 h2
      _ = _ := by rw [hC₁_eq]
  have hφ₄_est : ∫ p : EuclideanSpace ℝ (Fin d), ‖φ₄ p‖ ^ 2 ≤ ∫ x, f x ^ 2 := by
    have hmono : ∫ p : EuclideanSpace ℝ (Fin d), ‖φ₄ p‖ ^ 2 ≤
        ∫ p : EuclideanSpace ℝ (Fin d), ‖fourierStdReal f p‖ ^ 2 := by
      refine integral_mono_ae hφ₄_mem.norm.integrable_sq hF_sq_int ?_
      filter_upwards [hφ₄_pt] with p hp
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (norm_nonneg _)]; exact hp)
    rwa [integral_norm_sq_fourierStdReal_eq hf₁ hf₂] at hmono
  exact ⟨hψ_mem, hφ₄_mem, hψ_est, hφ₄_est⟩

end LinearPoissonHelpers

/-! ### 2. Linear Poisson equation, Lemma 4.1, and Lemma 4.2 -/

section LinearPoissonEquation

/-- Predicate asserting that $u \in H^4(\mathbb{R}^d)$ solves the linear Poisson-type equation
$[-\Delta + \Delta^2] u = f(x)$. -/
def IsLinearPoissonSol {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : SobolevH4 d) : Prop :=
  ∃ hf₂ : MemLp f 2 volume, negLaplacianAddBiharmonicCLM d u = hf₂.toLp f

/-- Characterization of `IsLinearPoissonSol` when `hf₂ : MemLp f 2 volume` is given. -/
@[simp]
theorem isLinearPoissonSol_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₂ : MemLp f 2 volume) (u : SobolevH4 d) :
    IsLinearPoissonSol f u ↔ negLaplacianAddBiharmonicCLM d u = hf₂.toLp f := by
  constructor
  · rintro ⟨hf₂', h⟩
    have htoLp : hf₂'.toLp f = hf₂.toLp f :=
      Lp.ext_iff.mpr (hf₂'.coeFn_toLp.trans hf₂.coeFn_toLp.symm)
    exact h.trans htoLp
  · intro h
    exact ⟨hf₂, h⟩

/-- Existence and uniqueness in $H^4(\mathbb{R}^d)$ for the linear Poisson equation
$[-\Delta + \Delta^2] u = f(x)$ in dimension $d \ge 5$ (`Lemma 4.1`). -/
theorem existsUnique_linearPoisson_sol {d : ℕ} (hd : 5 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∃! u : SobolevH4 d, negLaplacianAddBiharmonicCLM d u = hf₂.toLp f := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have : NeZero d := ⟨by omega⟩
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
    fourierStdReal f p / ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ)
  let φ₄ : EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
    ((‖p‖ ^ 4 : ℝ) : ℂ) * ψ p
  obtain ⟨hψ_mem, hφ₄_mem, -, -⟩ := linearPoisson_fourier_symbol_memLp hd hf₁ hf₂
  let Ψ := hψ_mem.toLp ψ
  let Φ₄ := hφ₄_mem.toLp φ₄
  have hqmp : QuasiMeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) • p)
      volume volume :=
    Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
  have hΨ_symm : (⇑Ψ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun p ↦ star (Ψ (-p)) := by
    filter_upwards [hψ_mem.coeFn_toLp, hqmp.ae_eq_comp hψ_mem.coeFn_toLp] with p hp1 hp2
    have hp2' : Ψ (-p) = ψ (-p) := by simpa [Ψ, ψ, Function.comp_apply] using hp2
    change (⇑(hψ_mem.toLp ψ)) p = star (Ψ (-p))
    rw [hp1, hp2']
    dsimp only [ψ]
    rw [fourierStdReal_neg, norm_neg]
    simp only [div_eq_mul_inv, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
    exact congrArg (fun z ↦ z * _) (star_star (fourierStdReal f p)).symm
  have hΦ₄_ae : (⇑Φ₄ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun p ↦ ((‖p‖ ^ 4 : ℝ) : ℂ) * Ψ p := by
    filter_upwards [hφ₄_mem.coeFn_toLp, hψ_mem.coeFn_toLp] with p hp1 hp2
    rw [hp1, hp2]
  obtain ⟨u, huΨ, -⟩ := SobolevH4.exists_of_fourier hΨ_symm hΦ₄_ae
  have hu_sol : negLaplacianAddBiharmonicCLM d u = hf₂.toLp f := by
    apply ofReal_compLp_injective
    apply (fourierStdL2Equiv d).injective
    apply Lp.ext_iff.mpr
    have hnull : ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ ∈ ae volume :=
      compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))
    filter_upwards [fourier_negLaplacianAddBiharmonicCLM_ae u,
      ae_eq_fourierStdReal_toLp hf₁ hf₂, hψ_mem.coeFn_toLp, hnull] with p hp1 hp2 hp3 hp0
    change (⇑(fourierStdL2Equiv d
        (Complex.ofRealCLM.compLp (negLaplacianAddBiharmonicCLM d u)))) p =
      (⇑(fourierStdL2Equiv d (Complex.ofRealCLM.compLp (hf₂.toLp f)))) p
    rw [hp1, huΨ, hp3, hp2]
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have hsym_ne : ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show 0 < ‖p‖ ^ 2 + ‖p‖ ^ 4 by positivity).ne'
    exact mul_div_cancel₀ _ hsym_ne
  exact ⟨u, hu_sol, fun v hv ↦ negLaplacianAddBiharmonicCLM_injective d (hv.trans hu_sol.symm)⟩

/-- The unique $H^4(\mathbb{R}^d)$ solution to $[-\Delta + \Delta^2] u = f(x)$ for
$d \ge 5$ and $f \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ (`Lemma 4.1`). -/
def linearPoissonSol {d : ℕ} (hd : 5 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    SobolevH4 d :=
  (existsUnique_linearPoisson_sol hd hf₁ hf₂).choose

/-- `linearPoissonSol hd hf₁ hf₂` solves $[-\Delta + \Delta^2] u = f(x)$. -/
@[simp]
theorem negLaplacianAddBiharmonicCLM_linearPoissonSol {d : ℕ} (hd : 5 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    negLaplacianAddBiharmonicCLM d (linearPoissonSol hd hf₁ hf₂) = hf₂.toLp f :=
  (existsUnique_linearPoisson_sol hd hf₁ hf₂).choose_spec.1

/-- Uniqueness specification for `linearPoissonSol`: any $u \in H^4(\mathbb{R}^d)$ solving
$[-\Delta + \Delta^2] u = f$ equals `linearPoissonSol hd hf₁ hf₂`. -/
theorem linearPoissonSol_unique {d : ℕ} (hd : 5 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    {u : SobolevH4 d} (hu : negLaplacianAddBiharmonicCLM d u = hf₂.toLp f) :
    u = linearPoissonSol hd hf₁ hf₂ :=
  (existsUnique_linearPoisson_sol hd hf₁ hf₂).choose_spec.2 u hu

/-- Fourier representation of `linearPoissonSol`:
$\widehat{u}(p) = \widehat{f}(p) / (|p|^2 + |p|^4)$ almost everywhere. -/
theorem fourier_linearPoissonSol_ae {d : ℕ} (hd : 5 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (⇑(fourierStdL2Equiv d
        (Complex.ofRealCLM.compLp (linearPoissonSol hd hf₁ hf₂).toLp)) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun p ↦ fourierStdReal f p / ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hnull : ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ ∈ ae volume :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))
  filter_upwards [fourier_negLaplacianAddBiharmonicCLM_ae (linearPoissonSol hd hf₁ hf₂),
    ae_eq_fourierStdReal_toLp hf₁ hf₂, hnull] with p hp1 hp2 hp0
  rw [negLaplacianAddBiharmonicCLM_linearPoissonSol] at hp1
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hsym_ne : ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < ‖p‖ ^ 2 + ‖p‖ ^ 4 by positivity).ne'
  rw [← hp2, hp1, mul_div_cancel_left₀ _ hsym_ne]

/-- Nontriviality: if $f$ does not vanish almost everywhere on $\mathbb{R}^d$, then
`linearPoissonSol hd hf₁ hf₂ ≠ 0`. -/
theorem linearPoissonSol_ne_zero {d : ℕ} (hd : 5 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    linearPoissonSol hd hf₁ hf₂ ≠ 0 := by
  intro h0
  apply hf_ne
  have hL := negLaplacianAddBiharmonicCLM_linearPoissonSol hd hf₁ hf₂
  rw [h0, map_zero] at hL
  filter_upwards [hf₂.coeFn_toLp, Lp.ext_iff.mp hL.symm,
    Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x hx1 hx2 hx3
  rw [← hx1, hx2, hx3]

/-- Linearity under subtraction for `linearPoissonSol`. -/
theorem linearPoissonSol_sub {d : ℕ} (hd : 5 ≤ d)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    linearPoissonSol hd (hf₁.sub hg₁) (hf₂.sub hg₂) =
      linearPoissonSol hd hf₁ hf₂ - linearPoissonSol hd hg₁ hg₂ := by
  refine (linearPoissonSol_unique hd (hf₁.sub hg₁) (hf₂.sub hg₂) ?_).symm
  rw [map_sub, negLaplacianAddBiharmonicCLM_linearPoissonSol,
    negLaplacianAddBiharmonicCLM_linearPoissonSol]
  apply Lp.ext_iff.mpr
  filter_upwards [(hf₂.sub hg₂).coeFn_toLp,
    Lp.coeFn_sub (hf₂.toLp f) (hg₂.toLp g),
    hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, Pi.sub_apply, hx3, hx4, Pi.sub_apply]

/-- $L^2(\mathbb{R}^d)$ norm-squared bound for `linearPoissonSol`:
$\|u\|_{L^2}^2 \le \frac{\|f\|_{L^1}^2}{(2\pi)^d} \frac{|S^d|}{d - 4} +
\frac{1}{4} \|f\|_{L^2}^2$. -/
theorem norm_linearPoissonSol_toLp_sq_le {d : ℕ} (hd : 5 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ‖(linearPoissonSol hd hf₁ hf₂).toLp‖ ^ 2 ≤
      (∫ x, |f x|) ^ 2 / (2 * Real.pi) ^ (d : ℝ) *
          (unitSphereMeasure d / ((d : ℝ) - 4)) +
        (1 / 4 : ℝ) * ∫ x, f x ^ 2 := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
    fourierStdReal f p / ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ)
  obtain ⟨-, -, hψ_est, -⟩ := linearPoisson_fourier_symbol_memLp hd hf₁ hf₂
  have hnorm_eq : ‖(linearPoissonSol hd hf₁ hf₂).toLp‖ ^ 2 =
      ∫ p : EuclideanSpace ℝ (Fin d), ‖ψ p‖ ^ 2 := by
    rw [← norm_ofReal_compLp, ← (fourierStdL2Equiv d).norm_map,
      norm_sq_Lp_two_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [fourier_linearPoissonSol_ae hd hf₁ hf₂] with p hp
    rw [hp]
  rw [hnorm_eq]
  exact hψ_est

/-- Bi-Laplacian $L^2(\mathbb{R}^d)$ bound for `linearPoissonSol`:
$\|\Delta^2 u\|_{L^2(\mathbb{R}^d)} \le \|f\|_{L^2(\mathbb{R}^d)}$. -/
theorem norm_linearPoissonSol_biharmonicL2_le {d : ℕ} (hd : 5 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ‖(linearPoissonSol hd hf₁ hf₂).biharmonicL2‖ ≤ Real.sqrt (∫ x, f x ^ 2) := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
    fourierStdReal f p / ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ)
  let φ₄ : EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
    ((‖p‖ ^ 4 : ℝ) : ℂ) * ψ p
  obtain ⟨-, -, -, hφ₄_est⟩ := linearPoisson_fourier_symbol_memLp hd hf₁ hf₂
  have hsq : ‖(linearPoissonSol hd hf₁ hf₂).biharmonicL2‖ ^ 2 ≤ ∫ x, f x ^ 2 := by
    have hnorm_eq : ‖(linearPoissonSol hd hf₁ hf₂).biharmonicL2‖ ^ 2 =
        ∫ p : EuclideanSpace ℝ (Fin d), ‖φ₄ p‖ ^ 2 := by
      rw [← norm_ofReal_compLp, ← (fourierStdL2Equiv d).norm_map,
        norm_sq_Lp_two_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [(linearPoissonSol hd hf₁ hf₂).fourier_biharmonic_ae,
        fourier_linearPoissonSol_ae hd hf₁ hf₂] with p hp1 hp2
      rw [hp1, hp2]
    rw [hnorm_eq]
    exact hφ₄_est
  calc ‖(linearPoissonSol hd hf₁ hf₂).biharmonicL2‖
      = Real.sqrt (‖(linearPoissonSol hd hf₁ hf₂).biharmonicL2‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (∫ x, f x ^ 2) := Real.sqrt_le_sqrt hsq

/-- Solvability in the sense of sequences (`Lemma 4.2`): if
$d \ge 5$, $f \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ is nontrivial, and
$f_n \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ converges to $f$ in both $L^1(\mathbb{R}^d)$ and
$L^2(\mathbb{R}^d)$, then the unique solutions $u_n \in H^4(\mathbb{R}^d)$ of `(\ref{lpn})`
converge in $H^4(\mathbb{R}^d)$ to the unique solution $u \in H^4(\mathbb{R}^d)$ of `(\ref{lp})`.
-/
theorem tendsto_linearPoissonSol_of_tendsto_L1_L2 {d : ℕ} (hd : 5 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (_hf_ne : ¬ (f =ᵐ[volume] 0))
    {fₙ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hfn₁ : ∀ n, Integrable (fₙ n) volume) (hfn₂ : ∀ n, MemLp (fₙ n) 2 volume)
    (hL1 : Tendsto (fun n ↦ ∫ x, |fₙ n x - f x|) atTop (𝓝 0))
    (hL2 : Tendsto (fun n ↦ ∫ x, (fₙ n x - f x) ^ 2) atTop (𝓝 0)) :
    let u := linearPoissonSol hd hf₁ hf₂
    let uₙ := fun n ↦ linearPoissonSol hd (hfn₁ n) (hfn₂ n)
    (∀ n, negLaplacianAddBiharmonicCLM d (uₙ n) = (hfn₂ n).toLp (fₙ n)) ∧
      negLaplacianAddBiharmonicCLM d u = hf₂.toLp f ∧
      Tendsto uₙ atTop (𝓝 u) := by
  dsimp only
  refine ⟨fun n ↦ negLaplacianAddBiharmonicCLM_linearPoissonSol hd (hfn₁ n) (hfn₂ n),
    negLaplacianAddBiharmonicCLM_linearPoissonSol hd hf₁ hf₂, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tendsto : Tendsto
      (fun n ↦ ‖linearPoissonSol hd (hfn₁ n) (hfn₂ n) - linearPoissonSol hd hf₁ hf₂‖ ^ 2)
      atTop (𝓝 0) := by
    have hL1_sq : Tendsto (fun n ↦ (∫ x, |fₙ n x - f x|) ^ 2) atTop (𝓝 0) := by
      simpa using hL1.pow 2
    have h_l2_bound : Tendsto
        (fun n ↦ (∫ x, |fₙ n x - f x|) ^ 2 / (2 * Real.pi) ^ (d : ℝ) *
            (unitSphereMeasure d / ((d : ℝ) - 4)) +
          (1 / 4 : ℝ) * ∫ x, (fₙ n x - f x) ^ 2)
        atTop (𝓝 0) := by
      have h1 := (hL1_sq.div_const ((2 * Real.pi) ^ (d : ℝ))).mul_const
        (unitSphereMeasure d / ((d : ℝ) - 4))
      have h2 := hL2.const_mul (1 / 4 : ℝ)
      simpa using h1.add h2
    have h_total_bound : Tendsto
        (fun n ↦ ((∫ x, |fₙ n x - f x|) ^ 2 / (2 * Real.pi) ^ (d : ℝ) *
              (unitSphereMeasure d / ((d : ℝ) - 4)) +
            (1 / 4 : ℝ) * ∫ x, (fₙ n x - f x) ^ 2) +
          ∫ x, (fₙ n x - f x) ^ 2)
        atTop (𝓝 0) := by
      simpa using h_l2_bound.add hL2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_total_bound
      (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    rw [← linearPoissonSol_sub hd (hfn₁ n) (hfn₂ n) hf₁ hf₂, SobolevH4.norm_sq_eq]
    have hl2 := norm_linearPoissonSol_toLp_sq_le hd ((hfn₁ n).sub hf₁) ((hfn₂ n).sub hf₂)
    have hbi := norm_linearPoissonSol_biharmonicL2_le hd ((hfn₁ n).sub hf₁) ((hfn₂ n).sub hf₂)
    have hbi_sq :
        ‖(linearPoissonSol hd ((hfn₁ n).sub hf₁) ((hfn₂ n).sub hf₂)).biharmonicL2‖ ^ 2 ≤
          ∫ x, (fₙ n x - f x) ^ 2 := by
      have h := pow_le_pow_left₀
        (norm_nonneg (linearPoissonSol hd ((hfn₁ n).sub hf₁) ((hfn₂ n).sub hf₂)).biharmonicL2)
        hbi 2
      have hint_nonneg : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin d), (fₙ n x - f x) ^ 2 :=
        integral_nonneg fun x ↦ sq_nonneg (fₙ n x - f x)
      simpa only [Pi.sub_apply, Real.sq_sqrt hint_nonneg] using h
    exact add_le_add hl2 hbi_sq
  have hsqrt := hsq_tendsto.sqrt
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

end LinearPoissonEquation

/-! ### 3. Convolution resolvent $[-\Delta + \Delta^2] u = \varepsilon (\mathcal{K} * G)$ -/

section ConvolutionResolvent

/-- Right-hand side $x \mapsto \varepsilon (\mathcal{K} * G)(x)$ of the auxiliary and
perturbative equations. -/
@[expose]
def convRhs {d : ℕ} (K G : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x ↦ ε * MeasureTheory.convolution K G (ContinuousLinearMap.mul ℝ ℝ) volume x

/-- Definitional unfolding of `convRhs`. -/
theorem convRhs_def {d : ℕ} (K G : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    convRhs K G ε x =
      ε * MeasureTheory.convolution K G (ContinuousLinearMap.mul ℝ ℝ) volume x :=
  rfl

/-- Pointwise integral form of `convRhs`:
$\varepsilon (\mathcal{K} * G)(x) =
\varepsilon \int_{\mathbb{R}^d} \mathcal{K}(x - y) G(y)\,\mathrm{d}y$. -/
theorem convRhs_eq_integral {d : ℕ} (K G : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    convRhs K G ε x = ε * ∫ y : EuclideanSpace ℝ (Fin d), K (x - y) * G y := by
  rw [convRhs_def, MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  rw [← MeasureTheory.integral_sub_left_eq_self
    (fun y : EuclideanSpace ℝ (Fin d) ↦ K y * G (x - y)) volume x]
  simp only [sub_sub_cancel]

/-- Almost-everywhere congruence of `convRhs` in its second argument. -/
theorem convRhs_congr_right {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ)
    {G₁ G₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hG : G₁ =ᵐ[volume] G₂) (ε : ℝ) :
    convRhs K G₁ ε = convRhs K G₂ ε := by
  ext x
  simp only [convRhs_def]
  rw [MeasureTheory.convolution_congr (ContinuousLinearMap.mul ℝ ℝ) (ae_eq_refl K) hG]

/-- Linearity of `convRhs` under subtraction in the second argument almost everywhere. -/
theorem convRhs_sub_right {d : ℕ} {K G₁ G₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hG₁ : Integrable G₁ volume) (hG₂ : Integrable G₂ volume)
    (ε : ℝ) :
    convRhs K (fun y ↦ G₁ y - G₂ y) ε =ᵐ[volume]
      fun x ↦ convRhs K G₁ ε x - convRhs K G₂ ε x := by
  have he₁ := MeasureTheory.Integrable.ae_convolution_exists
    (L := ContinuousLinearMap.mul ℝ ℝ) hK₁ hG₁
  have he₂ := MeasureTheory.Integrable.ae_convolution_exists
    (L := ContinuousLinearMap.mul ℝ ℝ) hK₁ hG₂
  filter_upwards [he₁, he₂] with x hx₁ hx₂
  simp only [convRhs_def, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
  have hsub : (fun t ↦ K t * (G₁ (x - t) - G₂ (x - t))) =
      (fun t ↦ K t * G₁ (x - t)) - (fun t ↦ K t * G₂ (x - t)) := by
    ext t
    simp [mul_sub]
  have hint1 : Integrable (fun t ↦ K t * G₁ (x - t)) volume := hx₁
  have hint2 : Integrable (fun t ↦ K t * G₂ (x - t)) volume := hx₂
  rw [hsub, Pi.sub_def, integral_sub hint1 hint2]
  ring

/-- Integrability of `convRhs K G ε` when $\mathcal{K}, G \in L^1(\mathbb{R}^d)$. -/
theorem integrable_convRhs {d : ℕ} {K G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hG₁ : Integrable G volume) (ε : ℝ) :
    Integrable (convRhs K G ε) volume :=
  (hK₁.integrable_convolution hG₁ (L := ContinuousLinearMap.mul ℝ ℝ)).const_mul ε

/-- $L^2(\mathbb{R}^d)$ membership of `convRhs K G ε` when
$\mathcal{K} \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ and $G \in L^1(\mathbb{R}^d)$. -/
theorem memLp_convRhs_two {d : ℕ} {K G : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume) (hG₁ : Integrable G volume) (ε : ℝ) :
    MemLp (convRhs K G ε) 2 volume :=
  (memLp_convolution_two hK₂ hG₁).const_mul ε

/-- Unique $H^4(\mathbb{R}^d)$ solution to $[-\Delta + \Delta^2] u = \varepsilon (\mathcal{K} * G)$
for $d \ge 5$, $\mathcal{K} \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$, and
$G \in L^1(\mathbb{R}^d)$. -/
def convResolvent {d : ℕ} (hd : 5 ≤ d)
    {K G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume) (hG₁ : Integrable G volume)
    (ε : ℝ) : SobolevH4 d :=
  linearPoissonSol hd (integrable_convRhs hK₁ hG₁ ε) (memLp_convRhs_two hK₁ hK₂ hG₁ ε)

/-- `convResolvent` solves $[-\Delta + \Delta^2] u = \varepsilon (\mathcal{K} * G)$. -/
@[simp]
theorem negLaplacianAddBiharmonicCLM_convResolvent {d : ℕ} (hd : 5 ≤ d)
    {K G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume) (hG₁ : Integrable G volume)
    (ε : ℝ) :
    negLaplacianAddBiharmonicCLM d (convResolvent hd hK₁ hK₂ hG₁ ε) =
      (memLp_convRhs_two hK₁ hK₂ hG₁ ε).toLp (convRhs K G ε) :=
  negLaplacianAddBiharmonicCLM_linearPoissonSol hd
    (integrable_convRhs hK₁ hG₁ ε) (memLp_convRhs_two hK₁ hK₂ hG₁ ε)

/-- Any $u \in H^4(\mathbb{R}^d)$ solving $[-\Delta + \Delta^2] u = \varepsilon (\mathcal{K} * G)$
coincides with `convResolvent`. -/
theorem convResolvent_unique {d : ℕ} (hd : 5 ≤ d)
    {K G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume) (hG₁ : Integrable G volume)
    (ε : ℝ) {u : SobolevH4 d}
    (hu : negLaplacianAddBiharmonicCLM d u =
      (memLp_convRhs_two hK₁ hK₂ hG₁ ε).toLp (convRhs K G ε)) :
    u = convResolvent hd hK₁ hK₂ hG₁ ε :=
  linearPoissonSol_unique hd (integrable_convRhs hK₁ hG₁ ε)
    (memLp_convRhs_two hK₁ hK₂ hG₁ ε) hu

/-- Fourier representation of `convResolvent`:
$\widehat{u}(p) = \varepsilon (2\pi)^{d/2} \frac{\widehat{\mathcal{K}}(p) \widehat{G}(p)}
{|p|^2 + |p|^4}$ almost everywhere. -/
theorem fourier_convResolvent_ae {d : ℕ} (hd : 5 ≤ d)
    {K G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume) (hG₁ : Integrable G volume)
    (ε : ℝ) :
    (⇑(fourierStdL2Equiv d
        (Complex.ofRealCLM.compLp (convResolvent hd hK₁ hK₂ hG₁ ε).toLp)) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun p ↦ (ε : ℂ) * (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        (fourierStdReal K p * fourierStdReal G p) /
        ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ) := by
  have hconv_f : ∀ p : EuclideanSpace ℝ (Fin d),
      fourierStdReal (convRhs K G ε) p =
        (ε : ℂ) * (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          (fourierStdReal K p * fourierStdReal G p) := by
    intro p
    rw [fourierStdReal_def, fourierStd_def]
    have hint_mul : ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * ((convRhs K G ε x : ℝ) : ℂ) =
        (ε : ℂ) * ∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) *
            ((MeasureTheory.convolution K G (ContinuousLinearMap.mul ℝ ℝ) volume x : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * ((ε *
        MeasureTheory.convolution K G (ContinuousLinearMap.mul ℝ ℝ) volume x : ℝ) : ℂ) = _
      push_cast
      ring
    rw [hint_mul, ← mul_assoc, mul_comm (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) (ε : ℂ),
      mul_assoc (ε : ℂ)]
    have hft := fourierStdReal_convolution hK₁ hG₁ p
    rw [fourierStdReal_def, fourierStd_def] at hft
    rw [hft]
    ring
  filter_upwards [fourier_linearPoissonSol_ae hd
    (integrable_convRhs hK₁ hG₁ ε) (memLp_convRhs_two hK₁ hK₂ hG₁ ε)] with p hp
  exact hp.trans (congrArg (fun z ↦ z / ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ)) (hconv_f p))

/-- Optimal $L^2(\mathbb{R}^d)$ bound for
`convResolvent` obtained by combining `fourier_resolvent_split_bound` with
`Lemma 1.4` (`radialOptFn_min_val` and `radialOptFn_ge_min`). -/
theorem norm_convResolvent_toLp_sq_le {d : ℕ} (hd : 5 ≤ d)
    {K G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume)
    (hG₁ : Integrable G volume) (hG₂ : MemLp G 2 volume)
    {ε A B : ℝ} (hε : 0 ≤ ε) (hA : 0 < A) (hB : 0 < B)
    (hGA : ∫ x, |G x| ≤ A) (hGB : ∫ x, G x ^ 2 ≤ B ^ 2) :
    ‖(convResolvent hd hK₁ hK₂ hG₁ ε).toLp‖ ^ 2 ≤
      ε ^ 2 * (∫ x, |K x|) ^ 2 * B ^ 2 *
        (unitSphereMeasure d * (A / B) ^ 2 /
          (4 * (2 * Real.pi) ^ (d : ℝ) * ((d : ℝ) - 4))) ^ ((4 : ℝ) / (d : ℝ)) *
        ((d : ℝ) / ((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ))) := by
  have hd_real : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd4_pos : (0 : ℝ) < (d : ℝ) - 4 := by linarith
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hS_pos : 0 < unitSphereMeasure d := unitSphereMeasure_pos (by omega)
  let α : ℝ := unitSphereMeasure d * (A / B) ^ 2 / ((2 * Real.pi) ^ (d : ℝ) * ((d : ℝ) - 4))
  have hα_pos : 0 < α := by
    dsimp only [α]
    positivity
  set R_star : ℝ := radialOptRadius d α
  have hR_star_pos : 0 < R_star := radialOptRadius_pos hd hα_pos
  have hsplit := fourier_resolvent_split_bound hd hR_star_pos hK₁ hG₁ hG₂
  dsimp only at hsplit
  have hnorm_eq : ‖(convResolvent hd hK₁ hK₂ hG₁ ε).toLp‖ ^ 2 =
      ε ^ 2 * ((2 * Real.pi) ^ (d : ℝ) *
        ∫ p : EuclideanSpace ℝ (Fin d),
          (‖MeasureTheory.bochnerFourier (fun x ↦ (K x : ℂ)) p‖ ^ 2 *
            ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2) /
          (‖p‖ ^ 2 + ‖p‖ ^ 4) ^ 2) := by
    rw [← norm_ofReal_compLp, ← (fourierStdL2Equiv d).norm_map,
      norm_sq_Lp_two_eq_integral, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [fourier_convResolvent_ae hd hK₁ hK₂ hG₁ ε] with p hp
    rw [hp, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      div_pow, mul_pow, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
    have hpow_pi : (((2 * Real.pi) ^ ((d : ℝ) / 2)) ^ 2) = (2 * Real.pi) ^ (d : ℝ) := by
      rw [← Real.rpow_natCast ((2 * Real.pi) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hpi_pos.le]
      congr 1
      push_cast
      ring
    rw [hpow_pi, fourierStdReal_def, fourierStdReal_def]
    change ε ^ 2 * (2 * Real.pi) ^ (d : ℝ) *
        (‖MeasureTheory.bochnerFourier (fun x ↦ (K x : ℂ)) p‖ ^ 2 *
          ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2) /
        (‖p‖ ^ 2 + ‖p‖ ^ 4) ^ 2 = _
    ring
  have hG_bound :
      unitSphereMeasure d * (∫ x, |G x|) ^ 2 * R_star ^ ((d : ℝ) - 4) /
          ((2 * Real.pi) ^ (d : ℝ) * ((d : ℝ) - 4)) +
        (∫ x, G x ^ 2) / R_star ^ 4 ≤
      B ^ 2 * radialOptFn d α R_star := by
    have hGA_sq : (∫ x, |G x|) ^ 2 ≤ A ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
        abs_of_nonneg hA.le]; exact hGA)
    have hR4_pos : 0 < R_star ^ 4 := pow_pos hR_star_pos 4
    have hnum_le : unitSphereMeasure d * (∫ x, |G x|) ^ 2 * R_star ^ ((d : ℝ) - 4) ≤
        unitSphereMeasure d * A ^ 2 * R_star ^ ((d : ℝ) - 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGA_sq hS_pos.le)
        (Real.rpow_nonneg hR_star_pos.le ((d : ℝ) - 4))
    have hterm1 :
        unitSphereMeasure d * (∫ x, |G x|) ^ 2 * R_star ^ ((d : ℝ) - 4) /
            ((2 * Real.pi) ^ (d : ℝ) * ((d : ℝ) - 4)) ≤
          B ^ 2 * (α * R_star ^ ((d : ℝ) - 4)) := by
      have hle := div_le_div_of_nonneg_right hnum_le
        (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ (d : ℝ) * ((d : ℝ) - 4))
      refine hle.trans_eq ?_
      dsimp only [α]
      field_simp [hB.ne']
    have hterm2 : (∫ x, G x ^ 2) / R_star ^ 4 ≤ B ^ 2 * R_star ^ (-4 : ℝ) := by
      have hle := div_le_div_of_nonneg_right hGB hR4_pos.le
      refine hle.trans_eq ?_
      rw [div_eq_mul_inv]
      congr 1
      rw [← Real.rpow_natCast R_star 4, ← Real.rpow_neg hR_star_pos.le]
      norm_num
    rw [radialOptFn_def, mul_add]
    exact add_le_add hterm1 hterm2
  have hmin := radialOptFn_min_val hd hα_pos
  have hα_div : α / 4 =
      unitSphereMeasure d * (A / B) ^ 2 / (4 * (2 * Real.pi) ^ (d : ℝ) * ((d : ℝ) - 4)) := by
    dsimp only [α]
    rw [div_div]
    ring
  calc ‖(convResolvent hd hK₁ hK₂ hG₁ ε).toLp‖ ^ 2
      = ε ^ 2 * ((2 * Real.pi) ^ (d : ℝ) *
          ∫ p : EuclideanSpace ℝ (Fin d),
            (‖MeasureTheory.bochnerFourier (fun x ↦ (K x : ℂ)) p‖ ^ 2 *
              ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2) /
            (‖p‖ ^ 2 + ‖p‖ ^ 4) ^ 2) := hnorm_eq
    _ ≤ ε ^ 2 * ((∫ x, |K x|) ^ 2 *
          (unitSphereMeasure d * (∫ x, |G x|) ^ 2 * R_star ^ ((d : ℝ) - 4) /
              ((2 * Real.pi) ^ (d : ℝ) * ((d : ℝ) - 4)) +
            (∫ x, G x ^ 2) / R_star ^ 4)) := by gcongr
    _ ≤ ε ^ 2 * ((∫ x, |K x|) ^ 2 * (B ^ 2 * radialOptFn d α R_star)) := by gcongr
    _ = ε ^ 2 * (∫ x, |K x|) ^ 2 * B ^ 2 * radialOptFn d α R_star := by ring
    _ = ε ^ 2 * (∫ x, |K x|) ^ 2 * B ^ 2 *
          (unitSphereMeasure d * (A / B) ^ 2 /
            (4 * (2 * Real.pi) ^ (d : ℝ) * ((d : ℝ) - 4))) ^ ((4 : ℝ) / (d : ℝ)) *
          ((d : ℝ) / ((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ))) := by
        rw [hmin, hα_div]
        ring

/-- Bi-Laplacian $L^2(\mathbb{R}^d)$ bound for `convResolvent`:
$\|\Delta^2 u\|_{L^2}^2 \le \varepsilon^2 \|G\|_{L^1}^2 \|\mathcal{K}\|_{L^2}^2$. -/
theorem norm_convResolvent_biharmonicL2_sq_le {d : ℕ} (hd : 5 ≤ d)
    {K G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume) (hG₁ : Integrable G volume)
    (ε : ℝ) :
    ‖(convResolvent hd hK₁ hK₂ hG₁ ε).biharmonicL2‖ ^ 2 ≤
      ε ^ 2 * (∫ x, |G x|) ^ 2 * ∫ x, K x ^ 2 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnull : ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ ∈ ae volume :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))
  have hnorm_eq : ‖(convResolvent hd hK₁ hK₂ hG₁ ε).biharmonicL2‖ ^ 2 =
      ∫ p : EuclideanSpace ℝ (Fin d),
        ‖((‖p‖ ^ 4 : ℝ) : ℂ) *
          (fourierStdL2Equiv d
            (Complex.ofRealCLM.compLp (convResolvent hd hK₁ hK₂ hG₁ ε).toLp)) p‖ ^ 2 := by
    rw [← norm_ofReal_compLp, ← (fourierStdL2Equiv d).norm_map,
      norm_sq_Lp_two_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(convResolvent hd hK₁ hK₂ hG₁ ε).fourier_biharmonic_ae] with p hp
    rw [hp]
  have hK_sq_int :
      Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖fourierStdReal K p‖ ^ 2) volume :=
    ((Lp.memLp (fourierStdL2Equiv d (Complex.ofRealCLM.compLp (hK₂.toLp K)))).ae_eq
      (ae_eq_fourierStdReal_toLp hK₁ hK₂)).norm.integrable_sq
  have hG_bound : ∀ p : EuclideanSpace ℝ (Fin d),
      ‖fourierStdReal G p‖ ^ 2 ≤ (2 * Real.pi) ^ (-(d : ℝ)) * (∫ x, |G x|) ^ 2 := by
    intro p
    have h1 := norm_fourierStdReal_le G p
    have h2 : ‖fourierStdReal G p‖ ^ 2 ≤ ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ x, |G x|) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (by positivity)]; exact h1)
    have hpow : ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast ((2 * Real.pi) ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hpi_pos.le]
      congr 1
      push_cast
      ring
    rwa [mul_pow, hpow] at h2
  have hpt_le : ∀ᵐ p : EuclideanSpace ℝ (Fin d) ∂volume,
      ‖((‖p‖ ^ 4 : ℝ) : ℂ) *
        (fourierStdL2Equiv d
          (Complex.ofRealCLM.compLp (convResolvent hd hK₁ hK₂ hG₁ ε).toLp)) p‖ ^ 2 ≤
      (ε ^ 2 * (∫ x, |G x|) ^ 2) * ‖fourierStdReal K p‖ ^ 2 := by
    filter_upwards [fourier_convResolvent_ae hd hK₁ hK₂ hG₁ ε, hnull] with p hp hp0
    rw [hp]
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have hden_pos : 0 < ‖p‖ ^ 2 + ‖p‖ ^ 4 := by positivity
    have hfrac_le : ‖p‖ ^ 4 / (‖p‖ ^ 2 + ‖p‖ ^ 4) ≤ 1 := by
      rw [div_le_one hden_pos]
      linarith [sq_nonneg ‖p‖]
    have hfrac_sq : (‖p‖ ^ 4 / (‖p‖ ^ 2 + ‖p‖ ^ 4)) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) hfrac_le
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg hpi_pos.le _),
      Real.norm_of_nonneg (by positivity),
      ← mul_div_assoc, mul_comm (‖p‖ ^ 4), mul_div_assoc,
      mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]
    have hpow_pi : (((2 * Real.pi) ^ ((d : ℝ) / 2)) ^ 2) = (2 * Real.pi) ^ (d : ℝ) := by
      rw [← Real.rpow_natCast ((2 * Real.pi) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hpi_pos.le]
      congr 1
      push_cast
      ring
    have hcancel : (2 * Real.pi) ^ (d : ℝ) * (2 * Real.pi) ^ (-(d : ℝ)) = 1 := by
      rw [← Real.rpow_add hpi_pos, add_neg_cancel, Real.rpow_zero]
    rw [hpow_pi]
    calc ε ^ 2 * (2 * Real.pi) ^ (d : ℝ) *
          (‖fourierStdReal K p‖ ^ 2 * ‖fourierStdReal G p‖ ^ 2) *
          (‖p‖ ^ 4 / (‖p‖ ^ 2 + ‖p‖ ^ 4)) ^ 2
        ≤ ε ^ 2 * (2 * Real.pi) ^ (d : ℝ) *
            (‖fourierStdReal K p‖ ^ 2 *
              ((2 * Real.pi) ^ (-(d : ℝ)) * (∫ x, |G x|) ^ 2)) * 1 := by
          gcongr
          exact hG_bound p
      _ = (ε ^ 2 * (∫ x, |G x|) ^ 2) * ‖fourierStdReal K p‖ ^ 2 *
            ((2 * Real.pi) ^ (d : ℝ) * (2 * Real.pi) ^ (-(d : ℝ))) := by ring
      _ = (ε ^ 2 * (∫ x, |G x|) ^ 2) * ‖fourierStdReal K p‖ ^ 2 := by rw [hcancel, mul_one]
  have hint_lhs : Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦
      ‖((‖p‖ ^ 4 : ℝ) : ℂ) *
        (fourierStdL2Equiv d
          (Complex.ofRealCLM.compLp (convResolvent hd hK₁ hK₂ hG₁ ε).toLp)) p‖ ^ 2) volume := by
    have h1 := (Lp.memLp (fourierStdL2Equiv d
      (Complex.ofRealCLM.compLp (convResolvent hd hK₁ hK₂ hG₁ ε).biharmonicL2))).norm.integrable_sq
    refine h1.congr ?_
    filter_upwards [(convResolvent hd hK₁ hK₂ hG₁ ε).fourier_biharmonic_ae] with p hp
    rw [hp]
  rw [hnorm_eq]
  calc ∫ p : EuclideanSpace ℝ (Fin d),
        ‖((‖p‖ ^ 4 : ℝ) : ℂ) *
          (fourierStdL2Equiv d
            (Complex.ofRealCLM.compLp (convResolvent hd hK₁ hK₂ hG₁ ε).toLp)) p‖ ^ 2
      ≤ ∫ p : EuclideanSpace ℝ (Fin d),
          (ε ^ 2 * (∫ x, |G x|) ^ 2) * ‖fourierStdReal K p‖ ^ 2 :=
        integral_mono_ae hint_lhs (hK_sq_int.const_mul _) hpt_le
    _ = (ε ^ 2 * (∫ x, |G x|) ^ 2) * ∫ p : EuclideanSpace ℝ (Fin d), ‖fourierStdReal K p‖ ^ 2 :=
        integral_const_mul _ _
    _ = ε ^ 2 * (∫ x, |G x|) ^ 2 * ∫ x, K x ^ 2 := by
        rw [integral_norm_sq_fourierStdReal_eq hK₁ hK₂]

end ConvolutionResolvent

end Papers.arxiv_2603_07804
