module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stepan K. Zhogolev, Mikhail Y. Petrov,
   Aleksandr O. Makarenko, Mikhail Lapine, Alexey A. Shcherbakov, "Efficient calculation of
   inductive coupling for arrays of wire ring resonators", arXiv:2609.14322 (v1),
   https://arxiv.org/abs/2609.14322. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14322.Defs

import PaperLib.Analysis.RadonTransform.BesselZero
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2609_14322.FirstRecurrenceParallel

/-!
# First Atkinson--Wilcox Recurrence Term for Orthogonal Loops (Eq. 17)

Formalization of the first-order far-field Atkinson--Wilcox coefficient
$\mathcal{L}_1^{\perp}(\vartheta, \varphi)$ for two orthogonal circular wire loops (`eq:L1O`),
including the degenerate locus `orthoRho ϑ φ = 0` where both sides vanish, together with
positivity of $J_1$ on $(0, 2]$ and explicit non-vanishing witnesses for both
$\mathcal{L}_1^{\|}$ and $\mathcal{L}_1^{\perp}$.

## Main declarations

* `Papers.arxiv_2609_14322.tendsto_farField_mutualInductanceOrtho`: far-field limit proving
  $\lim_{R \to \infty} kR e^{-ikR} L_{12}^{\perp}(R, \vartheta, \varphi) =
  \mathcal{L}_1^{\perp}(\vartheta, \varphi)$ for all parameters (including `orthoRho ϑ φ = 0`).
* `Papers.arxiv_2609_14322.besselJ_one_pos_of_pos_le_two`: strict positivity $J_1(x) > 0$ on
  $(0, 2]$ via the alternating power series.
* `Papers.arxiv_2609_14322.L1Parallel_ne_zero_witness`,
  `Papers.arxiv_2609_14322.L1Ortho_ne_zero_witness`: non-vacuity witnesses confirming that
  $\mathcal{L}_1^{\|}$ and $\mathcal{L}_1^{\perp}$ are non-trivial.

## Source correspondence

* `main.tex` (`arXiv:2609.14322v1`):
  * `eq:L1O` (`main.tex:233-241`): `tendsto_farField_mutualInductanceOrtho`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_14322

open Filter MeasureTheory Complex Real
open scoped InnerProductSpace Topology

/-! ### Orthogonal-loop geometry and Eq. (17) far-field limit -/

private lemma norm_orthoOffset_le (a₁ a₂ φ₁ φ₂ : ℝ) :
    ‖euc3 (a₁ * Real.cos φ₁) (a₁ * Real.sin φ₁ + a₂ * Real.sin φ₂) (-a₂ * Real.cos φ₂)‖ ≤
      |a₁| + |a₂| := by
  have hsplit : euc3 (a₁ * Real.cos φ₁) (a₁ * Real.sin φ₁ + a₂ * Real.sin φ₂)
      (-a₂ * Real.cos φ₂) =
      euc3 (a₁ * Real.cos φ₁) (a₁ * Real.sin φ₁) 0 +
        euc3 0 (a₂ * Real.sin φ₂) (-a₂ * Real.cos φ₂) := by
    ext i; fin_cases i <;> simp
  have hn1 : ‖euc3 (a₁ * Real.cos φ₁) (a₁ * Real.sin φ₁) 0‖ = |a₁| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), norm_sq_euc3, sq_abs]
    calc
      (a₁ * Real.cos φ₁) ^ 2 + (a₁ * Real.sin φ₁) ^ 2 + 0 ^ 2
          = a₁ ^ 2 * (Real.cos φ₁ ^ 2 + Real.sin φ₁ ^ 2) := by ring
      _ = a₁ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hn2 : ‖euc3 0 (a₂ * Real.sin φ₂) (-a₂ * Real.cos φ₂)‖ = |a₂| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), norm_sq_euc3, sq_abs]
    calc
      0 ^ 2 + (a₂ * Real.sin φ₂) ^ 2 + (-a₂ * Real.cos φ₂) ^ 2
          = a₂ ^ 2 * (Real.sin φ₂ ^ 2 + Real.cos φ₂ ^ 2) := by ring
      _ = a₂ ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  calc
    ‖euc3 (a₁ * Real.cos φ₁) (a₁ * Real.sin φ₁ + a₂ * Real.sin φ₂) (-a₂ * Real.cos φ₂)‖
        ≤ ‖euc3 (a₁ * Real.cos φ₁) (a₁ * Real.sin φ₁) 0‖ +
          ‖euc3 0 (a₂ * Real.sin φ₂) (-a₂ * Real.cos φ₂)‖ := by
      rw [hsplit]; exact norm_add_le _ _
    _ = |a₁| + |a₂| := by rw [hn1, hn2]

private lemma orthoRadicand_eq_norm_sq (a₁ a₂ : ℝ) (R : Euclid3) (φ₂ φ₁ : ℝ) :
    coeffAOrtho a₁ a₂ R φ₂ + coeffBOrtho a₁ R * Real.cos φ₁ +
        coeffCOrtho a₁ a₂ R φ₂ * Real.sin φ₁ =
      ‖R + euc3 (a₁ * Real.cos φ₁) (a₁ * Real.sin φ₁ + a₂ * Real.sin φ₂)
        (-a₂ * Real.cos φ₂)‖ ^ 2 := by
  rw [coeffAOrtho_def, coeffBOrtho_def, coeffCOrtho_def, deltaB_def,
    Real.sq_sqrt (by positivity), norm_add_sq_real, norm_sq_euc3,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [euc3_apply_zero, euc3_apply_one, euc3_apply_two, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs]
  have h1 : Real.cos φ₁ ^ 2 + Real.sin φ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ₁
  have h2 : Real.cos φ₂ ^ 2 + Real.sin φ₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ₂
  linear_combination -a₁ ^ 2 * h1 - a₂ ^ 2 * h2

private lemma exists_orthoRho_angle (ϑ φ : ℝ) :
    ∃ β : ℝ, orthoRho ϑ φ * Real.cos β = -Real.cos ϑ ∧
      orthoRho ϑ φ * Real.sin β = Real.sin ϑ * Real.sin φ := by
  let z : ℂ := ⟨-Real.cos ϑ, Real.sin ϑ * Real.sin φ⟩
  refine ⟨z.arg, ?_⟩
  have hz := Complex.norm_mul_exp_arg_mul_I z
  have hnorm : ‖z‖ = orthoRho ϑ φ := by
    rw [orthoRho_def, Complex.norm_eq_sqrt_sq_add_sq, ← cos_sq_add_sin_sq_mul_sin_sq]
    congr 1
    ring
  have hexp : Complex.exp ((z.arg : ℂ) * Complex.I) =
      (Real.cos z.arg : ℂ) + (Real.sin z.arg : ℂ) * Complex.I :=
    Complex.exp_ofReal_mul_I z.arg
  rw [hnorm, hexp] at hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    mul_one, zero_mul, zero_add] at hre him
  exact ⟨hre, him⟩

private lemma integral_ortho_limit_eval (μ₀ k a₁ a₂ ϑ φ : ℝ) :
    -((μ₀ * a₁ * a₂ / (4 * Real.pi) : ℝ) : ℂ) *
        ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          (Real.cos φ₁ * Real.cos φ₂ : ℂ) * ((k : ℂ) * Complex.exp (Complex.I * (k : ℂ) *
            (⟪sphericalUnitVec ϑ φ, euc3 (a₁ * Real.cos φ₁)
              (a₁ * Real.sin φ₁ + a₂ * Real.sin φ₂) (-a₂ * Real.cos φ₂)⟫_ℝ : ℂ))) =
      L1Ortho μ₀ k a₁ a₂ ϑ φ := by
  obtain ⟨β, hβcos, hβsin⟩ := exists_orthoRho_angle ϑ φ
  have hinner_dot : ∀ φ₂ φ₁ : ℝ,
      ⟪sphericalUnitVec ϑ φ, euc3 (a₁ * Real.cos φ₁)
        (a₁ * Real.sin φ₁ + a₂ * Real.sin φ₂) (-a₂ * Real.cos φ₂)⟫_ℝ =
        a₁ * Real.sin ϑ * Real.cos (φ₁ - φ) + a₂ * orthoRho ϑ φ * Real.cos (φ₂ - β) := by
    intro φ₂ φ₁
    rw [sphericalUnitVec_def, inner_euc3, Real.cos_sub, Real.cos_sub]
    calc
      Real.sin ϑ * Real.cos φ * (a₁ * Real.cos φ₁) +
          Real.sin ϑ * Real.sin φ * (a₁ * Real.sin φ₁ + a₂ * Real.sin φ₂) +
          Real.cos ϑ * (-a₂ * Real.cos φ₂)
          = a₁ * Real.sin ϑ * (Real.cos φ₁ * Real.cos φ + Real.sin φ₁ * Real.sin φ) +
              a₂ * (Real.cos φ₂ * (-Real.cos ϑ) + Real.sin φ₂ * (Real.sin ϑ * Real.sin φ)) := by
        ring
      _ = a₁ * Real.sin ϑ * (Real.cos φ₁ * Real.cos φ + Real.sin φ₁ * Real.sin φ) +
            a₂ * (Real.cos φ₂ * (orthoRho ϑ φ * Real.cos β) +
              Real.sin φ₂ * (orthoRho ϑ φ * Real.sin β)) := by rw [hβcos, hβsin]
      _ = a₁ * Real.sin ϑ * (Real.cos φ₁ * Real.cos φ + Real.sin φ₁ * Real.sin φ) +
            a₂ * orthoRho ϑ φ * (Real.cos φ₂ * Real.cos β + Real.sin φ₂ * Real.sin β) := by ring
  have hinner_int : ∀ φ₂ : ℝ, (∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
      (Real.cos φ₁ * Real.cos φ₂ : ℂ) * ((k : ℂ) * Complex.exp (Complex.I * (k : ℂ) *
        (⟪sphericalUnitVec ϑ φ, euc3 (a₁ * Real.cos φ₁)
          (a₁ * Real.sin φ₁ + a₂ * Real.sin φ₂) (-a₂ * Real.cos φ₂)⟫_ℝ : ℂ)))) =
      ((k : ℂ) * (2 * Real.pi * Complex.I * (Real.cos φ : ℂ) *
          (Real.besselJ 1 (k * a₁ * Real.sin ϑ) : ℂ))) *
        ((Real.cos φ₂ : ℂ) * Complex.exp (Complex.I * ((k * a₂ * orthoRho ϑ φ : ℝ) : ℂ) *
          Real.cos (φ₂ - β))) := by
    intro φ₂
    let E₂ : ℂ := Complex.exp (Complex.I * ((k * a₂ * orthoRho ϑ φ : ℝ) : ℂ) *
      Real.cos (φ₂ - β))
    have hcongr : (∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos φ₁ * Real.cos φ₂ : ℂ) * ((k : ℂ) * Complex.exp (Complex.I * (k : ℂ) *
          (⟪sphericalUnitVec ϑ φ, euc3 (a₁ * Real.cos φ₁)
            (a₁ * Real.sin φ₁ + a₂ * Real.sin φ₂) (-a₂ * Real.cos φ₂)⟫_ℝ : ℂ)))) =
        ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), ((k : ℂ) * (Real.cos φ₂ : ℂ) * E₂) *
          ((Real.cos φ₁ : ℂ) * Complex.exp (Complex.I * ((k * a₁ * Real.sin ϑ : ℝ) : ℂ) *
            Real.cos (φ₁ - φ))) := by
      refine intervalIntegral.integral_congr fun φ₁ _ ↦ ?_
      rw [hinner_dot]
      have hexp : Complex.exp (Complex.I * (k : ℂ) *
          ((a₁ * Real.sin ϑ * Real.cos (φ₁ - φ) +
            a₂ * orthoRho ϑ φ * Real.cos (φ₂ - β) : ℝ) : ℂ)) =
          E₂ * Complex.exp (Complex.I * ((k * a₁ * Real.sin ϑ : ℝ) : ℂ) *
            Real.cos (φ₁ - φ)) := by
        dsimp only [E₂]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_cos_mul_cexp_cos_sub]
    dsimp only [E₂]
    ring
  simp_rw [hinner_int]
  rw [intervalIntegral.integral_const_mul, integral_cos_mul_cexp_cos_sub, L1Ortho_def]
  by_cases hρ : orthoRho ϑ φ = 0
  · simp [hρ]
  · have hcosβ : Real.cos β = -Real.cos ϑ / orthoRho ϑ φ := eq_div_of_mul_eq hρ (by linarith)
    rw [hcosβ]
    calc
      -((μ₀ * a₁ * a₂ / (4 * Real.pi) : ℝ) : ℂ) *
          ((k : ℂ) * (2 * Real.pi * Complex.I * (Real.cos φ : ℂ) *
            (Real.besselJ 1 (k * a₁ * Real.sin ϑ) : ℂ)) *
            (2 * Real.pi * Complex.I * ((-Real.cos ϑ / orthoRho ϑ φ : ℝ) : ℂ) *
              (Real.besselJ 1 (k * a₂ * orthoRho ϑ φ) : ℂ)))
          = (((μ₀ * a₁ * a₂ / (4 * Real.pi)) * k * (2 * Real.pi * Real.cos φ *
              Real.besselJ 1 (k * a₁ * Real.sin ϑ)) *
              (2 * Real.pi * (Real.cos ϑ / orthoRho ϑ φ) *
                Real.besselJ 1 (k * a₂ * orthoRho ϑ φ)) : ℝ) : ℂ) *
            (Complex.I * Complex.I) := by
          simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
            Complex.ofReal_ofNat]
          ring
      _ = ((-Real.pi * μ₀ * k * a₁ * a₂ * (Real.cos φ * Real.cos ϑ / orthoRho ϑ φ) *
            Real.besselJ 1 (k * a₁ * Real.sin ϑ) *
            Real.besselJ 1 (k * a₂ * orthoRho ϑ φ) : ℝ) : ℂ) := by
          rw [← sq, Complex.I_sq, mul_neg_one, ← Complex.ofReal_neg]
          congr 1
          field_simp [Real.pi_ne_zero, hρ]
          ring

/-- **Eq. (17) Far-Field Limit for Orthogonal Loops**:
$\lim_{R \to \infty} k R e^{-ikR} L_{12}^{\perp}(R, \vartheta, \varphi) =
\mathcal{L}_1^{\perp}(\vartheta, \varphi)$ for all $\mu_0, k, a_1, a_2, \vartheta, \varphi \in
\mathbb{R}$ (covering both `orthoRho ϑ φ > 0` and `orthoRho ϑ φ = 0`). -/
theorem tendsto_farField_mutualInductanceOrtho (μ₀ k a₁ a₂ ϑ φ : ℝ) :
    Tendsto (fun R : ℝ ↦
        ((k * R : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) *
          mutualInductanceOrtho μ₀ k a₁ a₂ (sphericalVec R ϑ φ))
      atTop (𝓝 (L1Ortho μ₀ k a₁ a₂ ϑ φ)) := by
  let u := sphericalUnitVec ϑ φ
  have hu : ‖u‖ = 1 := norm_sphericalUnitVec ϑ φ
  let M : ℝ := |a₁| + |a₂|
  have hM : 0 ≤ M := by positivity
  let Δ : ℝ → ℝ → Euclid3 := fun φ₂ φ₁ ↦
    euc3 (a₁ * Real.cos φ₁) (a₁ * Real.sin φ₁ + a₂ * Real.sin φ₂) (-a₂ * Real.cos φ₂)
  let F : ℝ → ℝ → ℝ → ℂ := fun R φ₂ φ₁ ↦
    (Real.cos φ₁ * Real.cos φ₂ : ℂ) * (((k * R : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) * helmholtzGreen k ‖R • u + Δ φ₂ φ₁‖)
  have hF_bound : ∀ {R : ℝ}, 2 * M + 1 ≤ R → ∀ φ₂ φ₁ : ℝ, ‖F R φ₂ φ₁‖ ≤ 2 * |k| := by
    intro R hR φ₂ φ₁
    dsimp only [F]
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcos : |Real.cos φ₁ * Real.cos φ₂| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (Real.abs_cos_le_one _)
    calc
      |Real.cos φ₁ * Real.cos φ₂| * ‖((k * R : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) * helmholtzGreen k ‖R • u + Δ φ₂ φ₁‖‖
          ≤ 1 * (2 * |k|) :=
        mul_le_mul hcos
          (norm_farField_helmholtz_le hu hM (norm_orthoOffset_le a₁ a₂ φ₁ φ₂) hR)
          (norm_nonneg _) zero_le_one
      _ = 2 * |k| := one_mul _
  have hF_cont : ∀ {R : ℝ}, 2 * M + 1 ≤ R → Continuous (fun p : ℝ × ℝ ↦ F R p.1 p.2) := by
    intro R hR
    have hΔ_cont : Continuous (fun p : ℝ × ℝ ↦ Δ p.1 p.2) := by
      have heq : (fun p : ℝ × ℝ ↦ Δ p.1 p.2) = fun p ↦
          (a₁ * Real.cos p.2) • euc3 1 0 0 +
            (a₁ * Real.sin p.2 + a₂ * Real.sin p.1) • euc3 0 1 0 +
            (-a₂ * Real.cos p.1) • euc3 0 0 1 := funext fun p ↦ euc3_eq_basis_sum _ _ _
      rw [heq]
      fun_prop
    have hd_cont : Continuous (fun p : ℝ × ℝ ↦ ‖R • u + Δ p.1 p.2‖) :=
      (continuous_const.add hΔ_cont).norm
    have hd_ne : ∀ p : ℝ × ℝ, (‖R • u + Δ p.1 p.2‖ : ℂ) ≠ 0 := fun p ↦
      Complex.ofReal_ne_zero.mpr
        (farField_distance_pos hu hM (norm_orthoOffset_le a₁ a₂ p.2 p.1) hR).ne'
    have hG_cont : Continuous (fun p : ℝ × ℝ ↦ helmholtzGreen k ‖R • u + Δ p.1 p.2‖) := by
      simp only [helmholtzGreen_def]
      refine Continuous.div ?_ (Complex.continuous_ofReal.comp hd_cont) hd_ne
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hd_cont))
    dsimp only [F]
    exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst))).mul
      (continuous_const.mul hG_cont)
  have hinner_lim : ∀ φ₂ : ℝ, Tendsto (fun R : ℝ ↦ ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), F R φ₂ φ₁)
      atTop (𝓝 (∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos φ₁ * Real.cos φ₂ : ℂ) * ((k : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (⟪u, Δ φ₂ φ₁⟫_ℝ : ℂ))))) := by
    intro φ₂
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 2 * |k|) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [eventually_ge_atTop (2 * M + 1)] with R hR
      exact ((hF_cont hR).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (2 * M + 1)] with R hR
      exact ae_of_all _ fun φ₁ _ ↦ hF_bound hR φ₂ φ₁
    · refine ae_of_all _ fun φ₁ _ ↦ ?_
      exact tendsto_const_nhds.mul (tendsto_farField_helmholtz hu (Δ φ₂ φ₁) k)
  have houter_lim : Tendsto (fun R : ℝ ↦
      ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), F R φ₂ φ₁)
      atTop (𝓝 (∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos φ₁ * Real.cos φ₂ : ℂ) * ((k : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (⟪u, Δ φ₂ φ₁⟫_ℝ : ℂ))))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 2 * |k| * (2 * Real.pi)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [eventually_ge_atTop (2 * M + 1)] with R hR
      have hGcont : Continuous (fun φ₂ : ℝ ↦ ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), F R φ₂ φ₁) := by
        refine intervalIntegral.continuous_of_dominated_interval
          (bound := fun _ ↦ 2 * |k|) ?_ ?_ intervalIntegrable_const ?_
        · intro φ₂
          exact ((hF_cont hR).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · intro φ₂
          exact ae_of_all _ fun φ₁ _ ↦ hF_bound hR φ₂ φ₁
        · exact ae_of_all _ fun φ₁ _ ↦ (hF_cont hR).comp (continuous_id.prodMk continuous_const)
      exact hGcont.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (2 * M + 1)] with R hR
      refine ae_of_all _ fun φ₂ _ ↦ ?_
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
        (b := 2 * Real.pi) (C := 2 * |k|) (f := F R φ₂) fun φ₁ _ ↦ hF_bound hR φ₂ φ₁
      simpa [Real.two_pi_pos.le] using hbd
    · exact ae_of_all _ fun φ₂ _ ↦ hinner_lim φ₂
  have hscaled := houter_lim.const_mul (-((μ₀ * a₁ * a₂ / (4 * Real.pi) : ℝ) : ℂ))
  rw [integral_ortho_limit_eval μ₀ k a₁ a₂ ϑ φ] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * M + 1)] with R hR
  rw [mutualInductanceOrtho_def]
  let cR : ℂ := ((k * R : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ))
  have hR_rewrite : ∀ φ₂ : ℝ, (∫ φ₁ in (0 : ℝ)..(2 * Real.pi), F R φ₂ φ₁) =
      cR * ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), ((Real.cos φ₁ * Real.cos φ₂ : ℝ) : ℂ) *
        helmholtzGreen k (Real.sqrt (coeffAOrtho a₁ a₂ (sphericalVec R ϑ φ) φ₂ +
          coeffBOrtho a₁ (sphericalVec R ϑ φ) * Real.cos φ₁ +
          coeffCOrtho a₁ a₂ (sphericalVec R ϑ φ) φ₂ * Real.sin φ₁)) := by
    intro φ₂
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ₁ _ ↦ ?_
    have hsq : Real.sqrt (coeffAOrtho a₁ a₂ (sphericalVec R ϑ φ) φ₂ +
        coeffBOrtho a₁ (sphericalVec R ϑ φ) * Real.cos φ₁ +
        coeffCOrtho a₁ a₂ (sphericalVec R ϑ φ) φ₂ * Real.sin φ₁) = ‖R • u + Δ φ₂ φ₁‖ := by
      rw [orthoRadicand_eq_norm_sq, sphericalVec_def, Real.sqrt_sq (norm_nonneg _)]
    rw [hsq]
    dsimp only [F, cR]
    push_cast
    ring
  simp_rw [hR_rewrite, intervalIntegral.integral_const_mul]
  dsimp only [cR]
  ring

/-! ### Positivity of $J_1$ on $(0, 2]$ and non-vacuity witnesses -/

/-- Strict positivity $J_1(x) > 0$ for all $x \in (0, 2]$. -/
theorem besselJ_one_pos_of_pos_le_two {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) :
    0 < Real.besselJ 1 x := by
  let f : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + 1) / (Nat.factorial j * Nat.factorial (j + 1))
  have hs := Real.hasSum_besselJ_natCast 1 x
  have hlim : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range (2 * (m + 1)), f j)
      atTop (𝓝 (Real.besselJ 1 x)) := by
    simpa only [f, Nat.cast_one, Function.comp_def] using
      hs.tendsto_sum_nat.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
  have ht0 : 0 < x / 2 := by linarith
  have ht1 : x / 2 ≤ 1 := by linarith
  have htsq : (x / 2) ^ 2 ≤ 1 := by nlinarith
  have hpair : ∀ m : ℕ, 0 ≤ f (2 * m) + f (2 * m + 1) := by
    intro m
    dsimp only [f]
    have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
    have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
    rw [h1, h2]
    have hnum_le : (x / 2) ^ (2 * (2 * m + 1) + 1) ≤ (x / 2) ^ (2 * (2 * m) + 1) := by
      rw [show 2 * (2 * m + 1) + 1 = (2 * (2 * m) + 1) + 2 by omega, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg ht0.le _) htsq
    have hden_le : (Nat.factorial (2 * m) * Nat.factorial (2 * m + 1) : ℝ) ≤
        (Nat.factorial (2 * m + 1) * Nat.factorial (2 * m + 2) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.factorial_le (by omega))
    have hden_pos : (0 : ℝ) < (Nat.factorial (2 * m) * Nat.factorial (2 * m + 1) : ℝ) := by
      positivity
    have hle : (x / 2) ^ (2 * (2 * m + 1) + 1) /
          (Nat.factorial (2 * m + 1) * Nat.factorial (2 * m + 2) : ℝ) ≤
        (x / 2) ^ (2 * (2 * m) + 1) /
          (Nat.factorial (2 * m) * Nat.factorial (2 * m + 1) : ℝ) :=
      div_le_div₀ (pow_nonneg ht0.le _) hnum_le hden_pos hden_le
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega]
    simp only [one_mul, neg_mul, neg_div]
    linarith
  have hfirst : x / 4 ≤ f 0 + f 1 := by
    dsimp only [f]
    norm_num [Nat.factorial]
    nlinarith
  have hbound : ∀ m : ℕ, x / 4 ≤ ∑ j ∈ Finset.range (2 * (m + 1)), f j := by
    intro m
    induction m with
    | zero =>
      rw [zero_add, mul_one, Finset.sum_range_succ, Finset.sum_range_one]
      exact hfirst
    | succ m ih =>
      rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      exact le_add_of_le_of_nonneg ih (hpair (m + 1))
  exact lt_of_lt_of_le (by linarith) (ge_of_tendsto hlim (Eventually.of_forall hbound))

/-- Non-vanishing witness for `L1Parallel` at unit parameters and equatorial angle `ϑ = π/2`. -/
theorem L1Parallel_ne_zero_witness : L1Parallel 1 1 1 1 (Real.pi / 2) ≠ 0 := by
  rw [L1Parallel_def]
  simp only [Real.sin_pi_div_two, mul_one]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re, Complex.zero_re] at hre
  have hJ : 0 < Real.besselJ 1 1 := besselJ_one_pos_of_pos_le_two zero_lt_one one_le_two
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith [mul_pos hpi (mul_pos hJ hJ)]

/-- Non-vanishing witness for `L1Ortho` at unit parameters, `ϑ = π/4`, `φ = 0`. -/
theorem L1Ortho_ne_zero_witness : L1Ortho 1 1 1 1 (Real.pi / 4) 0 ≠ 0 := by
  rw [L1Ortho_def]
  simp only [Real.cos_zero, Real.sin_pi_div_four, Real.cos_pi_div_four, one_mul]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re, Complex.zero_re] at hre
  have hρ : orthoRho (Real.pi / 4) 0 = Real.sqrt (1 / 2) := by
    rw [orthoRho_def, Real.cos_zero, Real.sin_pi_div_four, one_pow, one_mul]
    congr 1
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hρ] at hre
  have hs1_pos : 0 < Real.sqrt 2 / 2 := by positivity
  have hs1_le : Real.sqrt 2 / 2 ≤ 2 := by
    have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hs2_pos : 0 < Real.sqrt (1 / 2) := by positivity
  have hs2_le : Real.sqrt (1 / 2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hJ1 : 0 < Real.besselJ 1 (Real.sqrt 2 / 2) :=
    besselJ_one_pos_of_pos_le_two hs1_pos hs1_le
  have hJ2 : 0 < Real.besselJ 1 (Real.sqrt (1 / 2)) :=
    besselJ_one_pos_of_pos_le_two hs2_pos hs2_le
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 < Real.sqrt 2 / 2 / Real.sqrt (1 / 2) := div_pos hs1_pos hs2_pos
  have hprod : 0 < Real.pi * (Real.sqrt 2 / 2 / Real.sqrt (1 / 2)) *
      Real.besselJ 1 (Real.sqrt 2 / 2) * Real.besselJ 1 (Real.sqrt (1 / 2)) := by
    positivity
  linarith

end Papers.arxiv_2609_14322

end
