module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstić, Frank Allgöwer, "Event-Triggered Discrete-Time Multivariable
   Extremum Seeking Systems", arXiv:2607.25223, https://arxiv.org/abs/2607.25223. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.DiscreteAveraging
public import Papers.arxiv_2607_25223.Stability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Repaired Fixed-Period Averaging and Section V Joint Non-Vacuity Witness

Formalizes the repaired fixed-period discrete-time extremum seeking practical exponential stability
theorem via discrete-time averaging (`PaperLib.Dynamics.Flow.DiscreteAveraging`) together with
the concrete two-dimensional Section V joint non-vacuity witness (`TAC2026ROKA_v1.tex`,
`arXiv:2607.25223v1`).

## Main declarations
- Repaired periodic-scale practical exponential stability (`S_i[k] = a_i sin(ω_i k)`):
  `periodicEsField`, `periodicEsField_def`, `periodicEsField_apply`,
  `periodicEsField_eq_thetaStar`, `periodicEsField_eq_expansion`, `avgEulerOrbit_neg_mul_eq_pow`,
  `avgEulerOrbit_contraction_of_isSchurStable`,
  `periodic_thetaTilde_practical_exp_stab_of_nonAliasing`,
  `periodic_thetaTilde_practical_exp_stab`, `periodic_theta_practical_exp_stab`,
  `periodic_quadMap_practical_exp_stab`.
- Section V 2D joint non-vacuity witness: `sectionV_HStar_posDef`, `sectionV_schurStable`,
  `sectionV_lyapunov_witness`, `sectionV_joint_nonvacuity`.

## Source correspondence
- Fixed-period averaging repair of `eq:normTheta_thm1`–`eq:normY_thm1` via
  `Dynamics.eulerOrbit_infinite_horizon_of_periodic`: Section 1.
- Section V (`sec:sim_siso`): Section 2.

## Formalization Notes
`eq:S_v1` (`TAC2026ROKA_v1.tex:115`) scales the sinusoidal phase by `h k`, so the discrete dither
period diverges as `h → 0+` while `eq:T` (`line 344`) and Appendix B treat it as `h`-independent;
Section 1 formalizes the repaired fixed-period discrete dither `S_i[k] = a_i sin(ω_i k)` with
`ω_i = 2 π m_i / p` (`e = 0`).
-/

@[expose] public section

namespace Papers.arxiv_2607_25223

open scoped Matrix.Norms.L2Operator InnerProductSpace Matrix

/-! ### 1. Repaired Periodic-Scale Practical Exponential Stability
(`PaperLib.Dynamics.Flow.DiscreteAveraging`) -/

section PeriodicAveragingStability

private lemma isSymm_of_posDef_or_neg {n : ℕ} {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.PosDef ∨ (-HStar).PosDef) : HStar.IsSymm := by
  rcases hH with hp | hn
  · exact hp.isHermitian.isSymm
  · have := hn.isHermitian.isSymm
    simpa [Matrix.IsSymm] using congrArg Neg.neg this

private lemma isUnit_of_posDef_or_neg {n : ℕ} {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.PosDef ∨ (-HStar).PosDef) : IsUnit HStar :=
  hH.elim (fun hp ↦ hp.isUnit) (fun hn ↦ neg_neg HStar ▸ hn.isUnit.neg)

/-- Repaired fixed-period discrete-time gradient extremum seeking vector field
(`S_i[k] = a_i sin(ω_i k)` with unit dither-step scale and `e = 0`). -/
noncomputable def periodicEsField {n : ℕ} (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (_h : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  -Matrix.toEuclideanCLM (𝕜 := ℝ) K
    (gradEst a ω 1 (quadMap QStar HStar 0 (x + ditherVec a ω 1 (k : ℤ))) (k : ℤ))

/-- Definitional unfolding of `periodicEsField`. -/
theorem periodicEsField_def {n : ℕ} (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) :
    periodicEsField QStar HStar K a ω =
      fun (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (_ : ℝ) ↦ -Matrix.toEuclideanCLM (𝕜 := ℝ) K
        (gradEst a ω 1 (quadMap QStar HStar 0 (x + ditherVec a ω 1 (k : ℤ))) (k : ℤ)) := rfl

/-- Evaluation formula for `periodicEsField`. -/
@[simp, grind =]
theorem periodicEsField_apply {n : ℕ} (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    periodicEsField QStar HStar K a ω k x h = -Matrix.toEuclideanCLM (𝕜 := ℝ) K
      (gradEst a ω 1 (quadMap QStar HStar 0 (x + ditherVec a ω 1 (k : ℤ))) (k : ℤ)) := rfl

/-- Translation invariance of `periodicEsField` with respect to any extremum `θ*`. -/
theorem periodicEsField_eq_thetaStar {n : ℕ} (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    periodicEsField QStar HStar K a ω k x h = -Matrix.toEuclideanCLM (𝕜 := ℝ) K
      (gradEst a ω 1 (quadMap QStar HStar thetaStar
        (thetaStar + x + ditherVec a ω 1 (k : ℤ))) (k : ℤ)) := by
  have hq : quadMap QStar HStar 0 (x + ditherVec a ω 1 (k : ℤ)) =
      quadMap QStar HStar thetaStar (thetaStar + x + ditherVec a ω 1 (k : ℤ)) := by
    simp only [quadMap_apply, sub_zero]
    rw [show thetaStar + x + ditherVec a ω 1 (k : ℤ) - thetaStar =
      x + ditherVec a ω 1 (k : ℤ) by abel]
  rw [periodicEsField_apply, hq]

/-- Closed-form expansion of `periodicEsField` matching `gradEst_eq_expansion`. -/
theorem periodicEsField_eq_expansion {n : ℕ} (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.IsSymm) (K : Matrix (Fin n) (Fin n) ℝ) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (ω : Fin n → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    periodicEsField QStar HStar K a ω k x h =
      -((1 / 2 : ℝ) * (WithLp.ofLp x ⬝ᵥ HStar *ᵥ WithLp.ofLp x)) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) K (demodVec a ω 1 (k : ℤ)) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (K * (HStar + deltaHessian HStar a ω 1 (k : ℤ))) x -
        Matrix.toEuclideanCLM (𝕜 := ℝ) K (perturbationVec QStar HStar a ω 1 (k : ℤ)) := by
  have hexp := gradEst_eq_expansion QStar hH 0 x ha ω 1 (k : ℤ)
  rw [sub_zero, timeVaryingHessian_def] at hexp
  rw [periodicEsField_apply, hexp, map_add, map_add, map_smul, ← mul_apply_eq_comp, ← map_mul]
  ext i; simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Closed-form matrix-power formula for `Dynamics.avgEulerOrbit` of `x ↦ -B x`. -/
theorem avgEulerOrbit_neg_mul_eq_pow {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Dynamics.avgEulerOrbit (fun y ↦ -Matrix.toEuclideanCLM (𝕜 := ℝ) B y) ε x₀ k =
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 - ε • B) ^ k) x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Dynamics.avgEulerOrbit_succ, ih, pow_succ']
    simp only [map_mul, mul_apply_eq_comp, map_sub, map_one, map_smul, sub_apply,
      one_apply_eq_self, smul_apply, smul_neg]
    abel

/-- Uniform small-step contraction of `Dynamics.avgEulerOrbit (fun y ↦ -B y) ε x k` over all
`ε ∈ (0, h₀]` whenever `1 - h₀ B` is Schur stable. -/
theorem avgEulerOrbit_contraction_of_isSchurStable {n : ℕ} [NeZero n]
    {B : Matrix (Fin n) (Fin n) ℝ} {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hSchur : (1 - h₀ • B).IsSchurStable) :
    ∃ M_av > 0, ∃ c_av > 0,
      ∀ x : EuclideanSpace ℝ (Fin n), ∀ ε ∈ Set.Ioc (0 : ℝ) h₀, ∀ k : ℕ,
        ‖Dynamics.avgEulerOrbit (fun y ↦ -Matrix.toEuclideanCLM (𝕜 := ℝ) B y) ε x k‖ ≤
          M_av * Real.exp (-c_av * ε * (k : ℝ)) * ‖x‖ := by
  let P₀ := Matrix.steinSeries (1 - h₀ • B) 1
  have hP₀ : P₀.PosDef := hSchur.posDef_steinSeries Matrix.PosDef.one
  have hStein : Matrix.steinLinearMap (1 - h₀ • B) P₀ = 1 :=
    hSchur.steinLinearMap_steinSeries 1
  have hminP : 0 < hP₀.isHermitian.minEigenvalue := hP₀.minEigenvalue_pos
  have hmaxP : 0 < hP₀.isHermitian.maxEigenvalue :=
    hP₀.minEigenvalue_pos.trans_le hP₀.isHermitian.minEigenvalue_le_maxEigenvalue
  have h1_le_maxP : 1 ≤ hP₀.isHermitian.maxEigenvalue := by
    have := minEigenvalue_Q_le_maxEigenvalue_P hP₀ Matrix.PosDef.one hStein
    rwa [Matrix.IsHermitian.minEigenvalue_one] at this
  have hsymm_eq : Bᵀ * P₀ + P₀ * B = (1 / h₀) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      h₀ • (Bᵀ * P₀ * B) := by
    have hst : P₀ - (1 - h₀ • B)ᵀ * P₀ * (1 - h₀ • B) = 1 := by
      simpa only [Matrix.steinLinearMap_apply] using hStein
    have hexp : P₀ - (1 - h₀ • B)ᵀ * P₀ * (1 - h₀ • B) =
        h₀ • (Bᵀ * P₀ + P₀ * B) - (h₀ ^ 2) • (Bᵀ * P₀ * B) := by
      simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp] at hst
    have hsmul := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ h₀⁻¹ • M) hst
    ext i j
    have hij := congr_arg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hsmul
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply] at hij ⊢
    field_simp [hh₀.ne'] at hij ⊢
    linarith
  let c₀ : ℝ := (h₀ * hP₀.isHermitian.maxEigenvalue)⁻¹
  have hc₀_pos : 0 < c₀ := by positivity
  have hV_step : ∀ ε ∈ Set.Ioc (0 : ℝ) h₀, ∀ y : EuclideanSpace ℝ (Fin n),
      avgLyapVal P₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - ε • B) y) ≤
        (1 - c₀ * ε) * avgLyapVal P₀ y := fun ε hε y ↦ by
    have hdiff_mat : (1 - ε • B)ᵀ * P₀ * (1 - ε • B) - P₀ =
        (-ε) • (Bᵀ * P₀ + P₀ * B) + (ε ^ 2) • (Bᵀ * P₀ * B) := by
      simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hdiff_simpl : (1 - ε • B)ᵀ * P₀ * (1 - ε • B) - P₀ =
        (-(ε / h₀)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
          (-(ε * (h₀ - ε))) • (Bᵀ * P₀ * B) := by
      rw [hdiff_mat, hsymm_eq]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      field_simp [hh₀.ne']; ring
    have hlyap_diff :
        avgLyapVal P₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - ε • B) y) - avgLyapVal P₀ y =
          -(ε / h₀) * ‖y‖ ^ 2 -
            ε * (h₀ - ε) * avgLyapVal P₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) B y) := by
      rw [avgLyapVal_apply, avgLyapVal_apply, ← ContinuousLinearMap.adjoint_inner_right,
        Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
        ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul,
        ← inner_sub_right, ← sub_apply, ← map_sub, hdiff_simpl]
      simp only [map_add, map_smul, map_one, add_apply, smul_apply, one_apply_eq_self,
        inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hquadB : ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * P₀ * B) y⟫_ℝ =
          avgLyapVal P₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) B y) := by
        rw [avgLyapVal_apply, ← ContinuousLinearMap.adjoint_inner_right,
          Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
          ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul,
          Matrix.mul_assoc]
      rw [hquadB]; ring
    have hB_nn : 0 ≤ ε * (h₀ - ε) * avgLyapVal P₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) B y) :=
      mul_nonneg (mul_nonneg hε.1.le (by linarith [hε.2])) (avgLyapVal_nonneg hP₀.posSemidef _)
    have hV_up : avgLyapVal P₀ y ≤ hP₀.isHermitian.maxEigenvalue * ‖y‖ ^ 2 :=
      avgLyapVal_le_maxEigenvalue_mul_norm_sq hP₀.isHermitian y
    have hdiv_le : c₀ * ε * avgLyapVal P₀ y ≤ (ε / h₀) * ‖y‖ ^ 2 := by
      calc c₀ * ε * avgLyapVal P₀ y
          ≤ c₀ * ε * (hP₀.isHermitian.maxEigenvalue * ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hV_up (mul_nonneg hc₀_pos.le hε.1.le)
        _ = (ε / h₀) * ‖y‖ ^ 2 := by dsimp only [c₀]; field_simp [hh₀.ne', hmaxP.ne']
    linarith
  refine ⟨Real.sqrt (hP₀.isHermitian.maxEigenvalue / hP₀.isHermitian.minEigenvalue),
    by positivity, c₀ / 2, by positivity, fun x ε hε k ↦ ?_⟩
  have hcε1 : c₀ * ε ≤ 1 := by
    have h1 : ε ≤ h₀ * hP₀.isHermitian.maxEigenvalue := by nlinarith [hε.2, h1_le_maxP]
    calc c₀ * ε = ε / (h₀ * hP₀.isHermitian.maxEigenvalue) := by dsimp only [c₀]; ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr h1
  have hV_pow : avgLyapVal P₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 - ε • B) ^ k) x) ≤
      (1 - c₀ * ε) ^ k * avgLyapVal P₀ x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 - ε • B) * (1 - ε • B) ^ k) x =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - ε • B)
            (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 - ε • B) ^ k) x) := by
        simp [map_mul]
      rw [hmul]
      calc avgLyapVal P₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - ε • B)
            (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 - ε • B) ^ k) x))
          ≤ (1 - c₀ * ε) *
              avgLyapVal P₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 - ε • B) ^ k) x) :=
            hV_step ε hε _
        _ ≤ (1 - c₀ * ε) * ((1 - c₀ * ε) ^ k * avgLyapVal P₀ x) :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hcε1)
        _ = (1 - c₀ * ε) ^ (k + 1) * avgLyapVal P₀ x := by rw [pow_succ']; ring
  have hV_exp : avgLyapVal P₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 - ε • B) ^ k) x) ≤
      Real.exp (-c₀ * ε * (k : ℝ)) * (hP₀.isHermitian.maxEigenvalue * ‖x‖ ^ 2) :=
    hV_pow.trans (mul_le_mul (Dynamics.one_sub_mul_pow_le_exp_neg_mul hcε1 k)
      (avgLyapVal_le_maxEigenvalue_mul_norm_sq hP₀.isHermitian x)
      (avgLyapVal_nonneg hP₀.posSemidef x) (Real.exp_pos _).le)
  have hlow := minEigenvalue_mul_norm_sq_le_avgLyapVal hP₀.isHermitian
    (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 - ε • B) ^ k) x)
  have hnorm_sq :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 - ε • B) ^ k) x‖ ^ 2 ≤
        (Real.sqrt (hP₀.isHermitian.maxEigenvalue / hP₀.isHermitian.minEigenvalue) *
          Real.exp (-(c₀ / 2) * ε * (k : ℝ)) * ‖x‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (-(c₀ / 2) * ε * (k : ℝ)) = -c₀ * ε * (k : ℝ) by push_cast; ring]
    have hdiv := div_le_div_of_nonneg_right (hlow.trans hV_exp) hminP.le
    rw [mul_div_cancel_left₀ _ hminP.ne'] at hdiv
    exact hdiv.trans_eq (by ring)
  rw [avgEulerOrbit_neg_mul_eq_pow]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hnorm_sq

private lemma sum_range_sin_int_mul_two_pi_div {p : ℕ} (hp : p ≠ 0) (M : ℤ) :
    ∑ j ∈ Finset.range p, Real.sin ((2 * Real.pi * (M : ℝ) / (p : ℝ)) * (j : ℝ)) = 0 := by
  set θ : ℝ := 2 * Real.pi * (M : ℝ) / (p : ℝ)
  by_cases hdiv : ∃ q : ℤ, θ = q * (2 * Real.pi)
  · obtain ⟨q, hq⟩ := hdiv
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hq, show (q : ℝ) * (2 * Real.pi) * (j : ℝ) = ((2 * (q * j) : ℤ) : ℝ) * Real.pi by
      push_cast; ring]
    exact Real.sin_int_mul_pi _
  · push Not at hdiv
    have hsum := Real.sum_sin p hdiv 0
    simp only [add_zero] at hsum
    rw [hsum, show (p : ℝ) * θ / 2 = (M : ℝ) * Real.pi by
      dsimp only [θ]; field_simp [(Nat.cast_ne_zero.mpr hp)], Real.sin_int_mul_pi M]
    simp

private lemma sum_range_cos_int_mul_two_pi_div {p : ℕ} (hp : p ≠ 0) (M : ℤ)
    (hM : ∀ q : ℤ, 2 * Real.pi * (M : ℝ) / (p : ℝ) ≠ q * (2 * Real.pi)) :
    ∑ j ∈ Finset.range p, Real.cos ((2 * Real.pi * (M : ℝ) / (p : ℝ)) * (j : ℝ)) = 0 := by
  set θ : ℝ := 2 * Real.pi * (M : ℝ) / (p : ℝ)
  have hsum := Real.sum_cos p hM 0
  simp only [add_zero] at hsum
  rw [hsum, show (p : ℝ) * θ / 2 = (M : ℝ) * Real.pi by
    dsimp only [θ]; field_simp [(Nat.cast_ne_zero.mpr hp)], Real.sin_int_mul_pi M]
  simp

private lemma periodicEsField_lipschitz {n : ℕ} (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.IsSymm) (K : Matrix (Fin n) (Fin n) ℝ) (a ω : Fin n → ℝ) (r : ℝ) :
    ∃ l₁ ≥ 0, ∀ k : ℕ,
      ∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ ε : ℝ, ‖periodicEsField QStar HStar K a ω k x₁ ε -
        periodicEsField QStar HStar K a ω k x₂ ε‖ ≤ l₁ * ‖x₁ - x₂‖ := by
  set aNorm : ℝ := Real.sqrt (∑ i : Fin n, a i ^ 2)
  set mNorm : ℝ := Real.sqrt (∑ i : Fin n, (2 / a i) ^ 2)
  set l₁ : ℝ := ‖K‖ * (max (r + aNorm) 0 * ‖HStar‖ * mNorm)
  refine ⟨l₁, by positivity, fun k x₁ hx₁ x₂ hx₂ ε ↦ ?_⟩
  rw [periodicEsField_apply, periodicEsField_apply, neg_sub_neg, norm_sub_rev, ← map_sub,
    gradEst_def, gradEst_def, ← sub_smul]
  set s := ditherVec a ω 1 (k : ℤ)
  set ydiff : ℝ := quadMap QStar HStar 0 (x₁ + s) - quadMap QStar HStar 0 (x₂ + s)
  have hK_bd : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) K (ydiff • demodVec a ω 1 (k : ℤ))‖ ≤
      ‖K‖ * (|ydiff| * ‖demodVec a ω 1 (k : ℤ)‖) := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Real.norm_eq_abs ydiff, ← norm_smul]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) K).le_opNorm _
  have hsym_mul : ∀ u v : EuclideanSpace ℝ (Fin n),
      WithLp.ofLp u ⬝ᵥ HStar *ᵥ WithLp.ofLp v = WithLp.ofLp v ⬝ᵥ HStar *ᵥ WithLp.ofLp u :=
    fun u v ↦ by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]
  have hydiff : ydiff = (1 / 2 : ℝ) *
      (WithLp.ofLp ((x₁ + s) + (x₂ + s)) ⬝ᵥ HStar *ᵥ WithLp.ofLp (x₁ - x₂)) := by
    simp only [ydiff, quadMap_apply, sub_zero, WithLp.ofLp_add, WithLp.ofLp_sub,
      Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, add_dotProduct, dotProduct_sub]
    have hs1 : WithLp.ofLp x₁ ⬝ᵥ HStar *ᵥ WithLp.ofLp x₂ =
        WithLp.ofLp x₂ ⬝ᵥ HStar *ᵥ WithLp.ofLp x₁ := hsym_mul x₁ x₂
    have hs2 : WithLp.ofLp s ⬝ᵥ HStar *ᵥ WithLp.ofLp x₁ =
        WithLp.ofLp x₁ ⬝ᵥ HStar *ᵥ WithLp.ofLp s := hsym_mul s x₁
    have hs3 : WithLp.ofLp s ⬝ᵥ HStar *ᵥ WithLp.ofLp x₂ =
        WithLp.ofLp x₂ ⬝ᵥ HStar *ᵥ WithLp.ofLp s := hsym_mul s x₂
    linarith
  have hy_abs : |ydiff| ≤ (r + aNorm) * ‖HStar‖ * ‖x₁ - x₂‖ := by
    rw [hydiff, ← Matrix.inner_toEuclideanCLM, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hcs : |⟪(x₁ + s) + (x₂ + s), Matrix.toEuclideanCLM (𝕜 := ℝ) HStar (x₁ - x₂)⟫_ℝ| ≤
        ‖(x₁ + s) + (x₂ + s)‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) HStar (x₁ - x₂)‖ :=
      (Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm _ _)
    have hH_bd : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) HStar (x₁ - x₂)‖ ≤ ‖HStar‖ * ‖x₁ - x₂‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) HStar).le_opNorm _
    have hx₁_r : ‖x₁‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx₁
    have hx₂_r : ‖x₂‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx₂
    have hs_bd : ‖s‖ ≤ aNorm := norm_ditherVec_le a ω 1 (k : ℤ)
    have hsum_bd : ‖(x₁ + s) + (x₂ + s)‖ ≤ 2 * (r + aNorm) := by
      calc ‖(x₁ + s) + (x₂ + s)‖ ≤ ‖x₁ + s‖ + ‖x₂ + s‖ := norm_add_le _ _
        _ ≤ (‖x₁‖ + ‖s‖) + (‖x₂‖ + ‖s‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ ≤ 2 * (r + aNorm) := by linarith
    calc (1 / 2 : ℝ) *
          |⟪(x₁ + s) + (x₂ + s), Matrix.toEuclideanCLM (𝕜 := ℝ) HStar (x₁ - x₂)⟫_ℝ|
        ≤ (1 / 2 : ℝ) * (‖(x₁ + s) + (x₂ + s)‖ * (‖HStar‖ * ‖x₁ - x₂‖)) :=
          mul_le_mul_of_nonneg_left
            (hcs.trans (mul_le_mul_of_nonneg_left hH_bd (norm_nonneg _))) (by positivity)
      _ ≤ (1 / 2 : ℝ) * ((2 * (r + aNorm)) * (‖HStar‖ * ‖x₁ - x₂‖)) := by gcongr
      _ = (r + aNorm) * ‖HStar‖ * ‖x₁ - x₂‖ := by ring
  have hm_bd : ‖demodVec a ω 1 (k : ℤ)‖ ≤ mNorm := norm_demodVec_le a ω 1 (k : ℤ)
  have hmax : r + aNorm ≤ max (r + aNorm) 0 := le_max_left _ _
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) K (ydiff • demodVec a ω 1 (k : ℤ))‖
      ≤ ‖K‖ * (|ydiff| * ‖demodVec a ω 1 (k : ℤ)‖) := hK_bd
    _ ≤ ‖K‖ * ((max (r + aNorm) 0 * ‖HStar‖ * ‖x₁ - x₂‖) * mNorm) := by
        gcongr; exact hy_abs.trans (by gcongr)
    _ = l₁ * ‖x₁ - x₂‖ := by dsimp only [l₁]; ring

private lemma periodicEsField_periodic {n : ℕ} (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) {p : ℕ} (hp : p ≠ 0) (m : Fin n → ℤ)
    (hω_eq : ∀ i, ω i = 2 * Real.pi * (m i : ℝ) / (p : ℝ))
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    periodicEsField QStar HStar K a ω (k + p) x 0 =
      periodicEsField QStar HStar K a ω k x 0 := by
  have hsin : ∀ i, Real.sin (ω i * ((k : ℝ) + (p : ℝ))) = Real.sin (ω i * (k : ℝ)) := fun i ↦ by
    have harg : ω i * ((k : ℝ) + (p : ℝ)) = ω i * (k : ℝ) + (m i : ℤ) * (2 * Real.pi) := by
      rw [hω_eq i]; field_simp [(Nat.cast_ne_zero.mpr hp)]
    rw [harg, Real.sin_add_int_mul_two_pi]
  have hdith : ditherVec a ω 1 ((k + p : ℕ) : ℤ) = ditherVec a ω 1 (k : ℤ) := by
    ext i; simp [ditherVec_apply, hsin i]
  have hdemod : demodVec a ω 1 ((k + p : ℕ) : ℤ) = demodVec a ω 1 (k : ℤ) := by
    ext i; simp [demodVec_apply, hsin i]
  simp only [periodicEsField_apply, gradEst_def, hdith, hdemod]

private lemma periodicEsField_sum_range_eq_avg {n : ℕ} (QStar : ℝ)
    {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : HStar.IsSymm) (K : Matrix (Fin n) (Fin n) ℝ)
    {a ω : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) {p : ℕ} (hp : p ≠ 0) (m : Fin n → ℤ)
    (hω_eq : ∀ i, ω i = 2 * Real.pi * (m i : ℝ) / (p : ℝ))
    (h2 : ∀ i (q : ℤ), 2 * ω i ≠ q * (2 * Real.pi))
    (hsub : ∀ i l, l ≠ i → ∀ q : ℤ, ω i - ω l ≠ q * (2 * Real.pi))
    (hadd : ∀ i l, l ≠ i → ∀ q : ℤ, ω i + ω l ≠ q * (2 * Real.pi))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j ∈ Finset.range p,
      (periodicEsField QStar HStar K a ω j x 0 -
        (-Matrix.toEuclideanCLM (𝕜 := ℝ) (K * HStar) x)) = 0 := by
  have hdemod_sum : ∑ j ∈ Finset.range p, demodVec a ω 1 (j : ℤ) = 0 := by
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [demodVec_apply, PiLp.zero_apply]
    have hfac : ∑ j ∈ Finset.range p, 2 * Real.sin (ω i * 1 * (j : ℤ)) / a i =
        (2 / a i) * ∑ j ∈ Finset.range p,
          Real.sin ((2 * Real.pi * (m i : ℝ) / (p : ℝ)) * (j : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hω_eq i]; simp only [mul_one, Int.cast_natCast]; ring
    rw [hfac, sum_range_sin_int_mul_two_pi_div hp (m i), mul_zero]
  have hhess_sum : ∑ j ∈ Finset.range p, deltaHessian HStar a ω 1 (j : ℤ) = 0 := by
    ext i j
    simp only [Matrix.sum_apply, deltaHessian_apply, Matrix.zero_apply, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have hc1 : ∑ r ∈ Finset.range p, -HStar i j * Real.cos (2 * ω i * 1 * (r : ℤ)) = 0 := by
      rw [← Finset.mul_sum]
      have harg : ∀ r ∈ Finset.range p, Real.cos (2 * ω i * 1 * (r : ℤ)) =
          Real.cos ((2 * Real.pi * ((2 * m i : ℤ) : ℝ) / (p : ℝ)) * (r : ℝ)) := fun r _ ↦ by
        rw [hω_eq i]; push_cast; ring_nf
      rw [Finset.sum_congr rfl harg, sum_range_cos_int_mul_two_pi_div hp (2 * m i) fun q ↦ by
        have := h2 i q; rw [hω_eq i] at this
        simpa [show (2 * m i : ℤ) = 2 * (m i : ℤ) by rfl, Int.cast_mul, Int.cast_ofNat,
          mul_div_assoc, mul_left_comm] using this]
      ring
    have hc2 : ∑ r ∈ Finset.range p, ∑ l ∈ Finset.univ.erase i,
        HStar l j * (a l / a i) * Real.cos ((ω i - ω l) * 1 * (r : ℤ)) = 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [← Finset.mul_sum]
      have harg : ∀ r ∈ Finset.range p, Real.cos ((ω i - ω l) * 1 * (r : ℤ)) =
          Real.cos ((2 * Real.pi * ((m i - m l : ℤ) : ℝ) / (p : ℝ)) * (r : ℝ)) := fun r _ ↦ by
        rw [hω_eq i, hω_eq l]; push_cast; ring_nf
      rw [Finset.sum_congr rfl harg, sum_range_cos_int_mul_two_pi_div hp (m i - m l) fun q ↦ by
        have := hsub i l (Finset.ne_of_mem_erase hl) q; rw [hω_eq i, hω_eq l] at this
        convert this using 1; push_cast; ring]
      ring
    have hc3 : ∑ r ∈ Finset.range p, ∑ l ∈ Finset.univ.erase i,
        HStar l j * (a l / a i) * Real.cos ((ω i + ω l) * 1 * (r : ℤ)) = 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [← Finset.mul_sum]
      have harg : ∀ r ∈ Finset.range p, Real.cos ((ω i + ω l) * 1 * (r : ℤ)) =
          Real.cos ((2 * Real.pi * ((m i + m l : ℤ) : ℝ) / (p : ℝ)) * (r : ℝ)) := fun r _ ↦ by
        rw [hω_eq i, hω_eq l]; push_cast; ring_nf
      rw [Finset.sum_congr rfl harg, sum_range_cos_int_mul_two_pi_div hp (m i + m l) fun q ↦ by
        have := hadd i l (Finset.ne_of_mem_erase hl) q; rw [hω_eq i, hω_eq l] at this
        convert this using 1; push_cast; ring]
      ring
    rw [hc1, hc2, hc3]; ring
  have hpert_sum : ∑ j ∈ Finset.range p, perturbationVec QStar HStar a ω 1 (j : ℤ) = 0 := by
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [perturbationVec_apply, PiLp.zero_apply, Finset.sum_add_distrib]
    have hs0 : ∑ r ∈ Finset.range p, 2 * QStar / a i * Real.sin (ω i * 1 * (r : ℤ)) = 0 := by
      rw [← Finset.mul_sum]
      have harg : ∀ r ∈ Finset.range p, Real.sin (ω i * 1 * (r : ℤ)) =
          Real.sin ((2 * Real.pi * (m i : ℝ) / (p : ℝ)) * (r : ℝ)) := fun r _ ↦ by
        rw [hω_eq i]; simp only [mul_one, Int.cast_natCast]
      rw [Finset.sum_congr rfl harg, sum_range_sin_int_mul_two_pi_div hp (m i), mul_zero]
    have hcomb : ∀ (M : ℤ) (s : ℝ),
        (∀ r : ℕ, Real.sin (s * 1 * ((r : ℕ) : ℤ)) =
          Real.sin ((2 * Real.pi * (M : ℝ) / (p : ℝ)) * (r : ℝ))) →
        ∑ r ∈ Finset.range p, Real.sin (s * 1 * (r : ℤ)) = 0 := fun M s hs ↦ by
      rw [Finset.sum_congr rfl fun r _ ↦ hs r, sum_range_sin_int_mul_two_pi_div hp M]
    have hs1 : ∑ r ∈ Finset.range p, (1 / 4 : ℝ) * ∑ j, ∑ l, HStar j l * (a j * a l / a i) *
        (Real.sin ((ω i + ω j - ω l) * 1 * (r : ℤ)) +
          Real.sin ((ω i - ω j + ω l) * 1 * (r : ℤ)) -
          Real.sin ((ω i + ω j + ω l) * 1 * (r : ℤ)) -
          Real.sin ((ω i - ω j - ω l) * 1 * (r : ℤ))) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero ?_)
      intro j _; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      have ha1 := hcomb (m i + m j - m l) (ω i + ω j - ω l) fun r ↦ by
        rw [hω_eq i, hω_eq j, hω_eq l]; push_cast; ring_nf
      have ha2 := hcomb (m i - m j + m l) (ω i - ω j + ω l) fun r ↦ by
        rw [hω_eq i, hω_eq j, hω_eq l]; push_cast; ring_nf
      have ha3 := hcomb (m i + m j + m l) (ω i + ω j + ω l) fun r ↦ by
        rw [hω_eq i, hω_eq j, hω_eq l]; push_cast; ring_nf
      have ha4 := hcomb (m i - m j - m l) (ω i - ω j - ω l) fun r ↦ by
        rw [hω_eq i, hω_eq j, hω_eq l]; push_cast; ring_nf
      rw [ha1, ha2, ha3, ha4]; ring
    rw [hs0, hs1, add_zero]
  have hdiff_eq : ∀ j : ℕ,
      periodicEsField QStar HStar K a ω j x 0 -
        (-Matrix.toEuclideanCLM (𝕜 := ℝ) (K * HStar) x) =
      -((1 / 2 : ℝ) * (WithLp.ofLp x ⬝ᵥ HStar *ᵥ WithLp.ofLp x)) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) K (demodVec a ω 1 (j : ℤ)) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) K
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaHessian HStar a ω 1 (j : ℤ)) x) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) K (perturbationVec QStar HStar a ω 1 (j : ℤ)) := fun j ↦ by
    rw [periodicEsField_eq_expansion QStar hH K ha ω j x 0]
    simp only [Matrix.mul_add, map_add, add_apply, ← mul_apply_eq_comp, ← map_mul]
    abel
  rw [Finset.sum_congr rfl fun j _ ↦ hdiff_eq j]
  simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, ← map_sum]
  have hclm_sum : (∑ j ∈ Finset.range p,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaHessian HStar a ω 1 (j : ℤ))) x = 0 := by
    rw [← map_sum, hhess_sum, map_zero, zero_apply]
  have hsum_apply : ∑ j ∈ Finset.range p,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaHessian HStar a ω 1 (j : ℤ)) x = 0 := by
    simpa [sum_apply] using hclm_sum
  rw [hdemod_sum, hsum_apply, hpert_sum]
  simp

/-- Repaired fixed-period practical exponential stability of `θ̃[k]` for any discrete non-aliasing
frequencies `ω_i = 2 π m_i / p`. -/
theorem periodic_thetaTilde_practical_exp_stab_of_nonAliasing {n : ℕ} [NeZero n]
    (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : HStar.IsSymm)
    (hH_unit : IsUnit HStar) (K : Matrix (Fin n) (Fin n) ℝ)
    {a ω : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) {p : ℕ} (hp : 0 < p) (m : Fin n → ℤ)
    (hω_eq : ∀ i, ω i = 2 * Real.pi * (m i : ℝ) / (p : ℝ))
    (h2 : ∀ i (q : ℤ), 2 * ω i ≠ q * (2 * Real.pi))
    (hsub : ∀ i l, l ≠ i → ∀ q : ℤ, ω i - ω l ≠ q * (2 * Real.pi))
    (hadd : ∀ i l, l ≠ i → ∀ q : ℤ, ω i + ω l ≠ q * (2 * Real.pi))
    {h₀ : ℝ} (hh₀ : 0 < h₀) (hSchur : (1 - h₀ • (HStar * K)).IsSchurStable) :
    ∃ r₀ > 0, ∃ h₁ ∈ Set.Ioc 0 h₀, ∃ M' > 0, ∃ c' > 0, ∃ C' > 0,
      ∀ thetaTilde0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀,
        ∀ h ∈ Set.Ioc 0 h₁, ∀ k : ℕ,
          ‖Dynamics.eulerOrbit (periodicEsField QStar HStar K a ω) h thetaTilde0 k‖ ≤
            M' * Real.exp (-c' * h * (k : ℝ)) * ‖thetaTilde0‖ + C' * h := by
  have hSchur' : (1 - h₀ • (K * HStar)).IsSchurStable :=
    (isSchurStable_sub_smul_mul_iff hH_unit K h₀).mp hSchur
  obtain ⟨M_av, hM_av, c_av, hc_av, hStab⟩ :=
    avgEulerOrbit_contraction_of_isSchurStable hh₀ hSchur'
  obtain ⟨l₁, hl₁, hLip⟩ := periodicEsField_lipschitz QStar hH K a ω 1
  let fAv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ -Matrix.toEuclideanCLM (𝕜 := ℝ) (K * HStar) x
  have hLipAv : ∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖fAv x₁ - fAv x₂‖ ≤ ‖K * HStar‖ * ‖x₁ - x₂‖ := fun x₁ _ x₂ _ ↦ by
    dsimp only [fAv]
    rw [neg_sub_neg, norm_sub_rev, ← map_sub, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (K * HStar)).le_opNorm _
  have hres := Dynamics.eulerOrbit_infinite_horizon_of_periodic
    (f := periodicEsField QStar HStar K a ω)
    (f₀ := fun k x ↦ periodicEsField QStar HStar K a ω k x 0) (fAv := fAv)
    (xStar := 0) (r := 1) (ε₀ := h₀) (l₁ := l₁) (l₂ := 0) (lAv := ‖K * HStar‖) (p := p)
    (M_av := M_av) (c_av := c_av) (δ_av := 1)
    zero_lt_one hh₀ hl₁ le_rfl (norm_nonneg _) hp
    (fun k x₁ hx₁ x₂ hx₂ ε _ ↦ hLip k x₁ hx₁ x₂ hx₂ ε)
    (fun _ _ _ _ _ ↦ by simp [periodicEsField_apply]) hLipAv
    (fun k x ↦ periodicEsField_periodic QStar HStar K a ω hp.ne' m hω_eq k x)
    (fun x _ ↦ periodicEsField_sum_range_eq_avg QStar hH K ha hp.ne' m hω_eq h2 hsub hadd x)
    hM_av hc_av zero_lt_one
    (fun x _ ε hε k ↦ by simpa only [sub_zero] using hStab x ε hε k)
  simpa only [sub_zero] using hres

/-- Repaired fixed-period practical exponential stability of `θ̃[k]` under non-resonant
frequencies in `(0, π)`. -/
theorem periodic_thetaTilde_practical_exp_stab {n : ℕ} [NeZero n]
    (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : HStar.IsSymm)
    (hH_unit : IsUnit HStar) (K : Matrix (Fin n) (Fin n) ℝ)
    {a ω : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) {p : ℕ} (hp : 0 < p) (m : Fin n → ℤ)
    (hω_eq : ∀ i, ω i = 2 * Real.pi * (m i : ℝ) / (p : ℝ))
    (hω_pos : ∀ i, 0 < ω i) (hω_lt : ∀ i, ω i < Real.pi)
    (hres : IsNonResonantFreq ω) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hSchur : (1 - h₀ • (HStar * K)).IsSchurStable) :
    ∃ r₀ > 0, ∃ h₁ ∈ Set.Ioc 0 h₀, ∃ M' > 0, ∃ c' > 0, ∃ C' > 0,
      ∀ thetaTilde0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀,
        ∀ h ∈ Set.Ioc 0 h₁, ∀ k : ℕ,
          ‖Dynamics.eulerOrbit (periodicEsField QStar HStar K a ω) h thetaTilde0 k‖ ≤
            M' * Real.exp (-c' * h * (k : ℝ)) * ‖thetaTilde0‖ + C' * h := by
  obtain ⟨h2, hsub, hadd⟩ := nonAliasing_of_pos_lt_pi zero_lt_one hω_pos hres.2.1
    (fun i ↦ by simpa using hω_lt i)
  simpa only [mul_one] using periodic_thetaTilde_practical_exp_stab_of_nonAliasing
    QStar hH hH_unit K ha hp m hω_eq (fun i q ↦ by simpa [mul_one] using h2 i q)
    (fun i l hli q ↦ by simpa [mul_one] using hsub i l hli q)
    (fun i l hli q ↦ by simpa [mul_one] using hadd i l hli q) hh₀ hSchur

/-- Repaired fixed-period practical exponential stability of `θ[k] - θ*` with explicit `O(a + h)`
residual bound. -/
theorem periodic_theta_practical_exp_stab {n : ℕ} [NeZero n]
    (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : HStar.IsSymm)
    (hH_unit : IsUnit HStar) (K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n))
    {a ω : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) {p : ℕ} (hp : 0 < p) (m : Fin n → ℤ)
    (hω_eq : ∀ i, ω i = 2 * Real.pi * (m i : ℝ) / (p : ℝ))
    (hω_pos : ∀ i, 0 < ω i) (hω_lt : ∀ i, ω i < Real.pi)
    (hres : IsNonResonantFreq ω) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hSchur : (1 - h₀ • (HStar * K)).IsSchurStable) :
    ∃ r₀ > 0, ∃ h₁ ∈ Set.Ioc 0 h₀, ∃ M' > 0, ∃ c' > 0, ∃ C' > 0,
      ∀ thetaTilde0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀,
        ∀ h ∈ Set.Ioc 0 h₁, ∀ k : ℕ,
          let theta := fun j ↦ thetaStar +
            Dynamics.eulerOrbit (periodicEsField QStar HStar K a ω) h thetaTilde0 j +
            ditherVec a ω 1 (j : ℤ)
          ‖theta k - thetaStar‖ ≤
            M' * Real.exp (-c' * h * (k : ℝ)) * ‖theta 0 - thetaStar‖ +
              (C' * h + Real.sqrt (∑ i : Fin n, a i ^ 2)) := by
  obtain ⟨r₀, hr₀, h₁, hh₁, M', hM', c', hc', C', hC', hstab⟩ :=
    periodic_thetaTilde_practical_exp_stab QStar hH hH_unit K ha hp m hω_eq hω_pos hω_lt hres
      hh₀ hSchur
  refine ⟨r₀, hr₀, h₁, hh₁, M', hM', c', hc', C', hC', fun thetaTilde0 hx₀ h hh k ↦ ?_⟩
  dsimp only
  have hd0 : ditherVec a ω 1 (0 : ℤ) = 0 := by ext i; simp [ditherVec_apply]
  have hθ0 : thetaStar + Dynamics.eulerOrbit (periodicEsField QStar HStar K a ω) h thetaTilde0 0 +
      ditherVec a ω 1 ((0 : ℕ) : ℤ) - thetaStar = thetaTilde0 := by
    simp [hd0]
  rw [hθ0, show thetaStar +
      Dynamics.eulerOrbit (periodicEsField QStar HStar K a ω) h thetaTilde0 k +
      ditherVec a ω 1 (k : ℤ) - thetaStar =
      Dynamics.eulerOrbit (periodicEsField QStar HStar K a ω) h thetaTilde0 k +
        ditherVec a ω 1 (k : ℤ) by abel]
  have htri := norm_add_le
    (Dynamics.eulerOrbit (periodicEsField QStar HStar K a ω) h thetaTilde0 k)
    (ditherVec a ω 1 (k : ℤ))
  linarith [hstab thetaTilde0 hx₀ h hh k, norm_ditherVec_le a ω 1 (k : ℤ)]

/-- Repaired fixed-period practical exponential convergence of `|Q(θ[k]) - Q*|` with explicit
`O(a^2 + h^2)` residual bound when `H*` is definite. -/
theorem periodic_quadMap_practical_exp_stab {n : ℕ} [NeZero n]
    (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : HStar.PosDef ∨ (-HStar).PosDef)
    (K : Matrix (Fin n) (Fin n) ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    {a ω : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) {p : ℕ} (hp : 0 < p) (m : Fin n → ℤ)
    (hω_eq : ∀ i, ω i = 2 * Real.pi * (m i : ℝ) / (p : ℝ))
    (hω_pos : ∀ i, 0 < ω i) (hω_lt : ∀ i, ω i < Real.pi)
    (hres : IsNonResonantFreq ω) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hSchur : (1 - h₀ • (HStar * K)).IsSchurStable) :
    ∃ r₀ > 0, ∃ h₁ ∈ Set.Ioc 0 h₀, ∃ M_y > 0, ∃ c_y > 0, ∃ C_y > 0,
      ∀ thetaTilde0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀,
        ∀ h ∈ Set.Ioc 0 h₁, ∀ k : ℕ,
          let theta := fun j ↦ thetaStar +
            Dynamics.eulerOrbit (periodicEsField QStar HStar K a ω) h thetaTilde0 j +
            ditherVec a ω 1 (j : ℤ)
          |quadMap QStar HStar thetaStar (theta k) - QStar| ≤
            M_y * Real.exp (-c_y * h * (k : ℝ)) *
              |quadMap QStar HStar thetaStar (theta 0) - QStar| +
              C_y * ((∑ i : Fin n, a i ^ 2) + h ^ 2) := by
  have hHpos : (signedHessian HStar).PosDef := signedHessian_posDef hH
  have hminH : 0 < hHpos.isHermitian.minEigenvalue := hHpos.minEigenvalue_pos
  have hmaxH : 0 < hHpos.isHermitian.maxEigenvalue :=
    hHpos.minEigenvalue_pos.trans_le hHpos.isHermitian.minEigenvalue_le_maxEigenvalue
  obtain ⟨r₀, hr₀, h₁, hh₁, M', hM', c', hc', C', hC', hθ_stab⟩ :=
    periodic_theta_practical_exp_stab QStar (isSymm_of_posDef_or_neg hH)
      (isUnit_of_posDef_or_neg hH) K thetaStar ha hp m hω_eq hω_pos hω_lt hres hh₀ hSchur
  let M_y : ℝ := 2 * (hHpos.isHermitian.maxEigenvalue / hHpos.isHermitian.minEigenvalue) * M' ^ 2
  let c_y : ℝ := 2 * c'
  let C_y : ℝ := 2 * hHpos.isHermitian.maxEigenvalue * max (C' ^ 2) 1
  refine ⟨r₀, hr₀, h₁, hh₁, M_y, by positivity, c_y, by positivity, C_y, by positivity,
    fun thetaTilde0 hx₀ h hh k ↦ ?_⟩
  dsimp only
  set theta := fun j ↦ thetaStar +
    Dynamics.eulerOrbit (periodicEsField QStar HStar K a ω) h thetaTilde0 j +
    ditherVec a ω 1 (j : ℤ)
  set aNorm : ℝ := Real.sqrt (∑ i : Fin n, a i ^ 2)
  set D : ℝ := M' * Real.exp (-c' * h * (k : ℝ)) * ‖theta 0 - thetaStar‖
  set E : ℝ := C' * h + aNorm
  have hθ_bd : ‖theta k - thetaStar‖ ≤ D + E := hθ_stab thetaTilde0 hx₀ h hh k
  have hθ_sq : ‖theta k - thetaStar‖ ^ 2 ≤ 2 * D ^ 2 + 2 * E ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hθ_bd 2
    nlinarith [sq_nonneg (D - E)]
  have hE_sq : E ^ 2 ≤ 2 * max (C' ^ 2) 1 * ((∑ i : Fin n, a i ^ 2) + h ^ 2) := by
    have ha_sq : aNorm ^ 2 = ∑ i : Fin n, a i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h1 : E ^ 2 ≤ 2 * (C' * h) ^ 2 + 2 * aNorm ^ 2 := by
      dsimp only [E]; nlinarith [sq_nonneg (C' * h - aNorm)]
    have hCmax : C' ^ 2 ≤ max (C' ^ 2) 1 := le_max_left _ _
    have h1max : (1 : ℝ) ≤ max (C' ^ 2) 1 := le_max_right _ _
    calc E ^ 2 ≤ 2 * C' ^ 2 * h ^ 2 + 2 * (∑ i : Fin n, a i ^ 2) := by
          rw [ha_sq] at h1; linarith [show (C' * h) ^ 2 = C' ^ 2 * h ^ 2 by ring]
      _ ≤ 2 * max (C' ^ 2) 1 * h ^ 2 + 2 * max (C' ^ 2) 1 * (∑ i : Fin n, a i ^ 2) := by
          gcongr; linarith
      _ = 2 * max (C' ^ 2) 1 * ((∑ i : Fin n, a i ^ 2) + h ^ 2) := by ring
  have hlow0 : (1 / 2 : ℝ) * hHpos.isHermitian.minEigenvalue * ‖theta 0 - thetaStar‖ ^ 2 ≤
      |quadMap QStar HStar thetaStar (theta 0) - QStar| := by
    rw [abs_quadMap_sub_eq_signedHessian QStar hH]
    have := minEigenvalue_mul_norm_sq_le_avgLyapVal hHpos.isHermitian (theta 0 - thetaStar)
    linarith
  have hθ0_sq : ‖theta 0 - thetaStar‖ ^ 2 ≤
      (2 / hHpos.isHermitian.minEigenvalue) *
        |quadMap QStar HStar thetaStar (theta 0) - QStar| := by
    have hmul := mul_le_mul_of_nonneg_left hlow0
      (by positivity : 0 ≤ 2 / hHpos.isHermitian.minEigenvalue)
    have hid : (2 / hHpos.isHermitian.minEigenvalue) *
        (1 / 2 * hHpos.isHermitian.minEigenvalue * ‖theta 0 - thetaStar‖ ^ 2) =
        ‖theta 0 - thetaStar‖ ^ 2 := by
      field_simp [hminH.ne']
    linarith
  have hD_sq : D ^ 2 ≤ M' ^ 2 * Real.exp (-c_y * h * (k : ℝ)) *
      ((2 / hHpos.isHermitian.minEigenvalue) *
        |quadMap QStar HStar thetaStar (theta 0) - QStar|) := by
    dsimp only [D, c_y]
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-c' * h * (k : ℝ)) =
      -(2 * c') * h * (k : ℝ) by push_cast; ring]
    have hexp_nn : 0 ≤ M' ^ 2 * Real.exp (-(2 * c') * h * (k : ℝ)) := by positivity
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hθ0_sq hexp_nn
  have hupk : |quadMap QStar HStar thetaStar (theta k) - QStar| ≤
      (1 / 2 : ℝ) * hHpos.isHermitian.maxEigenvalue * ‖theta k - thetaStar‖ ^ 2 := by
    rw [abs_quadMap_sub_eq_signedHessian QStar hH]
    have := avgLyapVal_le_maxEigenvalue_mul_norm_sq hHpos.isHermitian (theta k - thetaStar)
    linarith
  calc |quadMap QStar HStar thetaStar (theta k) - QStar|
      ≤ (1 / 2 : ℝ) * hHpos.isHermitian.maxEigenvalue * (2 * D ^ 2 + 2 * E ^ 2) :=
        hupk.trans (mul_le_mul_of_nonneg_left hθ_sq (by positivity))
    _ = hHpos.isHermitian.maxEigenvalue * D ^ 2 +
          hHpos.isHermitian.maxEigenvalue * E ^ 2 := by ring
    _ ≤ hHpos.isHermitian.maxEigenvalue * (M' ^ 2 * Real.exp (-c_y * h * (k : ℝ)) *
          ((2 / hHpos.isHermitian.minEigenvalue) *
            |quadMap QStar HStar thetaStar (theta 0) - QStar|)) +
          hHpos.isHermitian.maxEigenvalue *
            (2 * max (C' ^ 2) 1 * ((∑ i : Fin n, a i ^ 2) + h ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hD_sq hmaxH.le)
          (mul_le_mul_of_nonneg_left hE_sq hmaxH.le)
    _ = M_y * Real.exp (-c_y * h * (k : ℝ)) *
          |quadMap QStar HStar thetaStar (theta 0) - QStar| +
          C_y * ((∑ i : Fin n, a i ^ 2) + h ^ 2) := by
        dsimp only [M_y, C_y]; field_simp [hminH.ne']

end PeriodicAveragingStability

/-! ### 2. Concrete 2D Section V Joint Non-Vacuity Witness -/

section SectionVWitness

private noncomputable def secVHStar : Matrix (Fin 2) (Fin 2) ℝ := !![100, 30; 30, 20]
private noncomputable def secVK : Matrix (Fin 2) (Fin 2) ℝ := (0.05 : ℝ) • 1
private noncomputable def secVU : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 10) • !![3, -1; 1, 3]
private noncomputable def secVP : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 10 : ℝ) • !![9 * (10000 / 9999 : ℝ) + (10000 / 1719 : ℝ),
    3 * ((10000 / 9999 : ℝ) - (10000 / 1719 : ℝ));
    3 * ((10000 / 9999 : ℝ) - (10000 / 1719 : ℝ)),
    (10000 / 9999 : ℝ) + 9 * (10000 / 1719 : ℝ)]

private lemma secVU_transpose_mul_self : secVUᵀ * secVU = 1 := by
  have hs : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [secVU, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.one_apply,
      Fin.sum_univ_two, Fin.isValue, smul_eq_mul, Fin.zero_eta, Fin.mk_one, one_ne_zero,
      zero_ne_one, reduceIte] <;>
    (field_simp; nlinarith)

private lemma conj_secVU_eq (d₀ d₁ : ℝ) :
    secVU * Matrix.diagonal ![d₀, d₁] * secVUᵀ =
      (1 / 10 : ℝ) • !![9 * d₀ + d₁, 3 * (d₀ - d₁); 3 * (d₀ - d₁), d₀ + 9 * d₁] := by
  have hs : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [secVU, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Fin.sum_univ_two, Fin.isValue, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      one_ne_zero, zero_ne_one, reduceIte] <;>
    (field_simp; ring_nf; rw [hs]; ring)

private lemma secVU_mul_transpose : secVU * secVUᵀ = 1 := by
  have hd : Matrix.diagonal ![(1 : ℝ), 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h := conj_secVU_eq 1 1
  rw [hd, Matrix.mul_one] at h
  rw [h]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.one_apply, Fin.isValue, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      one_ne_zero, zero_ne_one, reduceIte] <;>
    norm_num

private lemma norm_toEuclideanCLM_secVU (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) secVU x‖ = ‖x‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← mul_apply_eq_comp, ← map_mul,
    secVU_transpose_mul_self, map_one, one_apply_eq_self]

private lemma norm_toEuclideanCLM_secVU_transpose (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) secVUᵀ x‖ = ‖x‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    ← mul_apply_eq_comp, ← map_mul, secVU_mul_transpose, map_one, one_apply_eq_self]

private lemma posDef_of_conj_secVU {M : Matrix (Fin 2) (Fin 2) ℝ} {d₀ d₁ : ℝ}
    (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hM : M = secVU * Matrix.diagonal ![d₀, d₁] * secVUᵀ) :
    M.PosDef := by
  have hsymm : M.IsHermitian := by
    rw [hM, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  set y : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanCLM (𝕜 := ℝ) secVUᵀ (WithLp.toLp 2 x)
  have hy_norm : ‖y‖ = ‖WithLp.toLp 2 x‖ := norm_toEuclideanCLM_secVU_transpose (WithLp.toLp 2 x)
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx <| by
    have h0 : ‖WithLp.toLp 2 x‖ = 0 := by rw [← hy_norm, hy0, norm_zero]
    exact funext fun i ↦ congr_fun (congrArg WithLp.ofLp (norm_eq_zero.mp h0)) i
  have hy_sq : 0 < y 0 ^ 2 + y 1 ^ 2 := by
    have hnorm := norm_pos_iff.mpr hy_ne
    have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    linarith [sq_pos_of_pos hnorm]
  have hdot : star x ⬝ᵥ M *ᵥ x = d₀ * y 0 ^ 2 + d₁ * y 1 ^ 2 := by
    have h1 : star x ⬝ᵥ M *ᵥ x =
        ⟪WithLp.toLp 2 x, Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 x)⟫_ℝ := by
      rw [Matrix.inner_toEuclideanCLM]; simp only [star_trivial]
    rw [h1, hM, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.inner_toEuclideanCLM]
    change WithLp.ofLp y ⬝ᵥ Matrix.diagonal ![d₀, d₁] *ᵥ WithLp.ofLp y = _
    simp [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_two]; ring
  rw [hdot]
  by_cases h0 : y 0 = 0
  · have h1 : y 1 ≠ 0 := fun h1 ↦ by simp [h0, h1] at hy_sq
    have : 0 < y 1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith
  · have : 0 < y 0 ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (y 1)]

private lemma l2_opNorm_le_of_conj_secVU {M : Matrix (Fin 2) (Fin 2) ℝ} {d₀ d₁ : ℝ}
    (hM : M = secVU * Matrix.diagonal ![d₀, d₁] * secVUᵀ) :
    ‖M‖ ≤ max |d₀| |d₁| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hnorm_x : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![d₀, d₁])
        (Matrix.toEuclideanCLM (𝕜 := ℝ) secVUᵀ x)‖ := by
    rw [hM, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      norm_toEuclideanCLM_secVU]
  rw [hnorm_x]
  set y : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanCLM (𝕜 := ℝ) secVUᵀ x
  have hy_norm : ‖y‖ = ‖x‖ := norm_toEuclideanCLM_secVU_transpose x
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hd_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![d₀, d₁]) y‖ ^ 2 =
      d₀ ^ 2 * y 0 ^ 2 + d₁ ^ 2 * y 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 := congr_fun (Matrix.ofLp_toEuclideanCLM (Matrix.diagonal ![d₀, d₁]) y) 0
    have h1 := congr_fun (Matrix.ofLp_toEuclideanCLM (Matrix.diagonal ![d₀, d₁]) y) 1
    rw [Matrix.mulVec_diagonal] at h0 h1
    have h0' : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![d₀, d₁]) y) 0 = d₀ * y 0 := h0
    have h1' : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![d₀, d₁]) y) 1 = d₁ * y 1 := h1
    rw [h0', h1']
    ring
  have hy_sq : ‖x‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [← hy_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [hd_sq, mul_pow, hy_sq]
  have hd₀_le : d₀ ^ 2 ≤ (max |d₀| |d₁|) ^ 2 :=
    (sq_abs d₀).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have hd₁_le : d₁ ^ 2 ≤ (max |d₀| |d₁|) ^ 2 :=
    (sq_abs d₁).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

private lemma secVP_posDef : secVP.PosDef := by
  refine posDef_of_conj_secVU (d₀ := 10000 / 9999) (d₁ := 10000 / 1719)
    (by norm_num) (by norm_num) ?_
  rw [conj_secVU_eq]; rfl

private lemma secVP_stein :
    Matrix.steinLinearMap (1 - (0.18 : ℝ) • (secVHStar * secVK)) secVP = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.steinLinearMap_apply, secVHStar, secVK, secVP, Matrix.mul_apply,
      Fin.sum_univ_two] <;> norm_num

/-- Positive definiteness of the Section V Hessian `H* = !![100, 30; 30, 20]` via explicit
orthogonal diagonalization with eigenvalues `110` and `10`. -/
theorem sectionV_HStar_posDef :
    (!![(100 : ℝ), 30; 30, 20] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine posDef_of_conj_secVU (d₀ := 110) (d₁ := 10) (by norm_num) (by norm_num) ?_
  rw [conj_secVU_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Schur stability of `I_2 - 0.18 H* K` on the exact Section V parameter choice. -/
theorem sectionV_schurStable :
    (1 - (0.18 : ℝ) • (!![(100 : ℝ), 30; 30, 20] * ((0.05 : ℝ) • 1))).IsSchurStable :=
  Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨secVP, 1, secVP_posDef, Matrix.PosDef.one, secVP_stein⟩

/-- Concrete Section V Lyapunov witness: `secVP` is positive definite, solves the repaired Stein
equation for `Q = 1`, and satisfies `alphaLowerBound < 1.70`. -/
theorem sectionV_lyapunov_witness :
    let HStar : Matrix (Fin 2) (Fin 2) ℝ := !![100, 30; 30, 20]
    let K : Matrix (Fin 2) (Fin 2) ℝ := (0.05 : ℝ) • 1
    let secVP : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / 10 : ℝ) • !![9 * (10000 / 9999 : ℝ) + (10000 / 1719 : ℝ),
        3 * ((10000 / 9999 : ℝ) - (10000 / 1719 : ℝ));
        3 * ((10000 / 9999 : ℝ) - (10000 / 1719 : ℝ)),
        (10000 / 9999 : ℝ) + 9 * (10000 / 1719 : ℝ)]
    secVP.PosDef ∧
      Matrix.steinLinearMap (1 - (0.18 : ℝ) • (HStar * K)) secVP = 1 ∧
      alphaLowerBound HStar K secVP 1 (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) 0.18 < 1.70 := by
  dsimp only
  change secVP.PosDef ∧
    Matrix.steinLinearMap (1 - (0.18 : ℝ) • (secVHStar * secVK)) secVP = 1 ∧
    alphaLowerBound secVHStar secVK secVP 1 (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) 0.18 < 1.70
  refine ⟨secVP_posDef, secVP_stein, ?_⟩
  have hm1_eq : (1 - (0.18 : ℝ) • (secVHStar * secVK))ᵀ * secVP * (secVHStar * secVK) =
      secVU * Matrix.diagonal ![(550 / 9999 : ℝ), 4550 / 1719] * secVUᵀ := by
    rw [conj_secVU_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [secVHStar, secVK, secVP, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hm2_eq : secVKᵀ * secVHStarᵀ * secVP * (secVHStar * secVK) =
      secVU * Matrix.diagonal ![(302500 / 9999 : ℝ), 2500 / 1719] * secVUᵀ := by
    rw [conj_secVU_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [secVHStar, secVK, secVP, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hm1_bd : ‖(1 - (0.18 : ℝ) • (secVHStar * secVK))ᵀ * secVP * (secVHStar * secVK)‖ ≤
      (4550 / 1719 : ℝ) := by
    refine (l2_opNorm_le_of_conj_secVU hm1_eq).trans_eq ?_; norm_num
  have hm2_bd : ‖secVKᵀ * secVHStarᵀ * secVP * (secVHStar * secVK)‖ ≤ (302500 / 9999 : ℝ) := by
    refine (l2_opNorm_le_of_conj_secVU hm2_eq).trans_eq ?_; norm_num
  rw [alphaLowerBound_def, Matrix.IsHermitian.minEigenvalue_one, div_one]
  have hrad_bd :
      4 * ‖(1 - (0.18 : ℝ) • (secVHStar * secVK))ᵀ * secVP * (secVHStar * secVK)‖ ^ 2 +
        2 * 1 * ‖secVKᵀ * secVHStarᵀ * secVP * (secVHStar * secVK)‖ ≤
        4 * (4550 / 1719 : ℝ) ^ 2 + 2 * 1 * (302500 / 9999 : ℝ) := by
    gcongr
  have hsq_lt :
      ((0.18 : ℝ) * Real.sqrt (4 * ‖(1 - (0.18 : ℝ) • (secVHStar * secVK))ᵀ * secVP *
        (secVHStar * secVK)‖ ^ 2 +
        2 * 1 * ‖secVKᵀ * secVHStarᵀ * secVP * (secVHStar * secVK)‖)) ^ 2 < (1.70 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hnum : (0.18 : ℝ) ^ 2 * (4 * (4550 / 1719 : ℝ) ^ 2 + 2 * 1 * (302500 / 9999 : ℝ)) <
        (1.70 : ℝ) ^ 2 := by norm_num
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq_lt

/-- Joint non-vacuity witness on the Section V system: all hypotheses of Theorem 1 Part A (at
`h = 0.18`), Part B dwell-time (at `h = 0.01`), and repaired fixed-period practical stability (at
`ω_i = 2 π m_i / 20`, `m = ![7, 5]`) are jointly satisfied. -/
theorem sectionV_joint_nonvacuity :
    let HStar : Matrix (Fin 2) (Fin 2) ℝ := !![100, 30; 30, 20]
    let K : Matrix (Fin 2) (Fin 2) ℝ := (0.05 : ℝ) • 1
    let theta0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.5, 1]
    let ω : Fin 2 → ℝ := fun i ↦ 2 * Real.pi * ((![(7 : ℤ), 5] i : ℤ) : ℝ) / (20 : ℝ)
    (∃ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.PosDef) (hQ : Q.PosDef),
        HStar.PosDef ∧
        Matrix.steinLinearMap (1 - (0.18 : ℝ) • (HStar * K)) P = Q ∧
        alphaLowerBound HStar K P Q hQ 0.18 ≤ 1.70 ∧
        (0.8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
        decayFactor hP hQ 0.8 ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ k : ℕ, ‖avgThetaTilde HStar K 0.18 0.8 1.70 theta0 k‖ ≤
          Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
            ‖HStar‖ * ‖HStar⁻¹‖ * (decayFactor hP hQ 0.8) ^ ((k : ℝ) / 2) * ‖theta0‖) ∧
    (∃ k_l : ℕ, k_l = 0 ∧
      ((1.70 + Real.sqrt 0.8) * 0.01 * ‖HStar * K‖ < Real.sqrt 0.8) ∧
      avgTriggered HStar K 0.01 0.8 1.70 theta0 (k_l + 1) = false) ∧
    (∃ r₀ > 0, ∃ h₁ ∈ Set.Ioc (0 : ℝ) 0.18, ∃ M' > 0, ∃ c' > 0, ∃ C' > 0,
      ∀ x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀,
        ∀ h ∈ Set.Ioc 0 h₁, ∀ k : ℕ,
          ‖Dynamics.eulerOrbit (periodicEsField 100 HStar K ![0.1, 0.1] ω) h x₀ k‖ ≤
            M' * Real.exp (-c' * h * (k : ℝ)) * ‖x₀‖ + C' * h) := by
  dsimp only
  change (∃ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.PosDef) (hQ : Q.PosDef),
      secVHStar.PosDef ∧ Matrix.steinLinearMap (1 - (0.18 : ℝ) • (secVHStar * secVK)) P = Q ∧
      alphaLowerBound secVHStar secVK P Q hQ 0.18 ≤ 1.70 ∧ (0.8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      decayFactor hP hQ 0.8 ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ k : ℕ, ‖avgThetaTilde secVHStar secVK 0.18 0.8 1.70 (WithLp.toLp 2 ![0.5, 1]) k‖ ≤
        Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
          ‖secVHStar‖ * ‖secVHStar⁻¹‖ * (decayFactor hP hQ 0.8) ^ ((k : ℝ) / 2) *
          ‖WithLp.toLp 2 ![0.5, 1]‖) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · have hH : secVHStar.PosDef := sectionV_HStar_posDef
    have hσ : (0.8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hα_lb : alphaLowerBound secVHStar secVK secVP 1 Matrix.PosDef.one 0.18 < 1.70 :=
      sectionV_lyapunov_witness.2.2
    refine ⟨secVP, 1, secVP_posDef, Matrix.PosDef.one, hH, secVP_stein, hα_lb.le, hσ,
      decayFactor_mem_Ioo secVP_posDef Matrix.PosDef.one secVP_stein hσ, fun k ↦ ?_⟩
    exact avgThetaTilde_norm_exp_decay hH.isUnit secVP_posDef Matrix.PosDef.one
      (by norm_num) hσ (by norm_num) secVP_stein hα_lb.le _ k
  · have hhk_eq : secVHStar * secVK =
        secVU * Matrix.diagonal ![(5.5 : ℝ), 0.5] * secVUᵀ := by
      rw [conj_secVU_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [secVHStar, secVK, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hhk_bd : ‖secVHStar * secVK‖ ≤ (5.5 : ℝ) := by
      refine (l2_opNorm_le_of_conj_secVU hhk_eq).trans_eq ?_; norm_num
    have hsmall : (1.70 + Real.sqrt 0.8) * 0.01 * ‖secVHStar * secVK‖ < Real.sqrt 0.8 := by
      have hsq1 : (Real.sqrt 0.8) ^ 2 = 0.8 := Real.sq_sqrt (by norm_num)
      have hsq_rt : (0.89 : ℝ) < Real.sqrt 0.8 := by
        refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_; rw [hsq1]; norm_num
      have hrt_up : Real.sqrt 0.8 < 0.9 := by
        refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_; rw [hsq1]; norm_num
      nlinarith
    exact ⟨0, rfl, hsmall, avg_no_consecutive_trigger secVHStar secVK (by norm_num) (by norm_num)
      (by norm_num) hsmall (WithLp.toLp 2 ![0.5, 1]) (avgHeldGrad_zero _ _ _ _ _ _)
      sectionV_avgGradEst_zero_ne_zero⟩
  · let m : Fin 2 → ℤ := ![7, 5]
    let ω : Fin 2 → ℝ := fun i ↦ 2 * Real.pi * ((m i : ℤ) : ℝ) / (20 : ℝ)
    have hω_eq : ∀ i, ω i = 2 * Real.pi * ((m i : ℤ) : ℝ) / (20 : ℝ) := fun _ ↦ rfl
    have hω_pos : ∀ i, 0 < ω i := fun i ↦ by
      dsimp only [ω, m]
      have hm : (0 : ℝ) < ((![(7 : ℤ), 5] i : ℤ) : ℝ) := by fin_cases i <;> norm_num
      positivity [Real.pi_pos]
    have hω_lt : ∀ i, ω i < Real.pi := fun i ↦ by
      dsimp only [ω, m]
      have hm : ((![(7 : ℤ), 5] i : ℤ) : ℝ) < 10 := by fin_cases i <;> norm_num
      nlinarith [Real.pi_pos]
    have hres : IsNonResonantFreq ω := by
      have hω_probing : ω = probingFreq (2 * Real.pi / 20) ![7, 5] := by
        ext i; fin_cases i <;> simp [ω, m, probingFreq_apply] <;> ring
      rw [hω_probing]
      exact isNonResonantFreq_probingFreq (by positivity [Real.pi_pos]) ![7, 5]
        (by simpa using isNonResonantFreq_seven_five)
    have hH : secVHStar.PosDef := sectionV_HStar_posDef
    exact periodic_thetaTilde_practical_exp_stab 100 hH.isHermitian.isSymm hH.isUnit secVK
      (fun i ↦ by fin_cases i <;> norm_num) (by norm_num) m hω_eq hω_pos hω_lt hres
      (by norm_num) sectionV_schurStable

end SectionVWitness

end Papers.arxiv_2607_25223
