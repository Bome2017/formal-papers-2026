module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Idil Gözel, "Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis", arXiv:2608.07228 (v1), https://arxiv.org/abs/2608.07228. Original paper
copyright (c) 2026 Idil Gözel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_07228.Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Coupled 2×2 Continuous-Time Dynamics, ZOH Discretization, Lyapunov & CARE Bridge

This module formalizes the coupled `2 × 2` continuous-time Hurwitz/Lyapunov dynamics, augmented
zero-order-hold (ZOH) discretization, and continuous-time algebraic Riccati equation (CARE) optimal
LQR/LQG bridge for Idil Gözel, *"Learning Suffers More Than the Policy Class Under Partial
Observability: A Closed-Form Analysis"* (`arXiv:2608.07228v1`).

## Main declarations

- `openLoopMatrix`, `controlVector`, `controlMatrix`, `processNoiseMatrix`, `processNoiseCol`,
  `processNoiseCol_mul_transpose`, `coupledClosedLoopMatrix`, `coupledClosedLoopMatrix_eq_sub`,
  `isHurwitzStable_coupledClosedLoopMatrix`: open-loop and closed-loop `2 × 2` system matrices and
  Hurwitz stability via `spectrum ℂ`.
- `continuousStationaryCov`, `isSymm_continuousStationaryCov`,
  `continuous_time_stationary_lyapunov_exact`, `continuous_time_stationary_lyapunov_unique`,
  `posSemidef_continuousStationaryCov`, `continuous_time_mean_reversion_balance_of_lyapunov`,
  `continuousStationaryCov_pos`, `tendsto_continuousStationaryCov_scaling`: exact continuous-time
  stationary Lyapunov covariance, uniqueness, positive semidefiniteness, mean-reversion balance,
  and high-gain scaling limits.
- `zohAugMatrix`, `zohOpenLoopTransition`, `zohControlVector`, `hasDerivAt_zohControlVector_zero`,
  `hasDerivAt_zohControlVector_one`, `hasDerivAt_zohControlVector`,
  `zohControlVector_eq_integral`, `zohTransitionMatrix`,
  `hasDerivAt_exp_smul_mul_exp_smul_transpose`, `zohNoiseCov`, `zohNoiseCov_apply`,
  `posSemidef_zohNoiseCov`, `zohNoiseCov_lyapunov_identity`, `zohLyapunovResidual`,
  `zoh_exact_state_evolution`: augmented `3 × 3` ZOH input response, discrete-time noise
  covariance, and exact `2D` ZOH state evolution.
- `stateCostMatrix`, `isSymm_stateCostMatrix`, `posDef_singleton_controlCost`,
  `discountedOpenLoopMatrix`, `exists_isStabilizingCARE_discounted`, `exists_isStabilizingCARE`,
  `lqr_care_stageCost_identity`, `isStabilizingCARE_unique`,
  `nonvacuity_coupledContinuousAndZOH_defaultModel`: continuous-time CARE optimal LQR/LQG bridge
  and unconditional non-vacuity witness on `defaultModel`.

## Source correspondence

- `\label{sec:model}`, `\label{sec:env}`, `\eqref{eq:sde}`: `openLoopMatrix`, `controlVector`,
  `controlMatrix`, `processNoiseMatrix`, `processNoiseCol`, `coupledClosedLoopMatrix`,
  `continuousStationaryCov`, `zohOpenLoopTransition`, `zohControlVector`, `zohTransitionMatrix`,
  `zohNoiseCov`, `zohLyapunovResidual`.
- `\label{sec:algo}`, `\eqref{eq:policy}`: `exists_isStabilizingCARE_discounted`,
  `exists_isStabilizingCARE`, `lqr_care_stageCost_identity`, `isStabilizingCARE_unique`.
- `\label{sec:reduction}`, `\label{lem:reduction}`, `\eqref{eq:ar1}`: `zoh_exact_state_evolution`.
- `\label{sec:mechanism}`, `\label{lem:unitroot}`, `\eqref{eq:unitroot}`, `\label{app:proofs}`:
  `continuous_time_mean_reversion_balance_of_lyapunov`.
-/

public section

namespace Papers.arxiv_2608_07228

open Filter MeasureTheory Topology
open scoped Matrix

/-! ### Coupled 2×2 Continuous-Time Dynamics, ZOH Discretization, Lyapunov & CARE Bridge -/

section CoupledContinuousAndZOH

/-- Open-loop drift matrix `A = !![0, 1; -c, -γ]` of `\eqref{eq:sde}`. -/
@[expose] def openLoopMatrix (c γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -c, -γ]
theorem openLoopMatrix_def (c γ : ℝ) : openLoopMatrix c γ = !![0, 1; -c, -γ] := rfl
@[simp] theorem openLoopMatrix_apply (c γ : ℝ) (i j : Fin 2) :
    openLoopMatrix c γ i j = !![0, 1; -c, -γ] i j := rfl

/-- Control input column vector `B = ![1, 0]` (`\eqref{eq:sde}`). -/
@[expose] def controlVector : Fin 2 → ℝ := ![1, 0]
theorem controlVector_def : controlVector = ![1, 0] := rfl
@[simp] theorem controlVector_zero : controlVector 0 = 1 := rfl
@[simp] theorem controlVector_one : controlVector 1 = 0 := rfl

/-- Control input matrix `B = !![1; 0] : Matrix (Fin 2) (Fin 1) ℝ`. -/
@[expose] def controlMatrix : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
theorem controlMatrix_def : controlMatrix = !![1; 0] := rfl
@[simp] theorem controlMatrix_apply (i : Fin 2) (j : Fin 1) :
    controlMatrix i j = !![1; 0] i j := rfl

/-- Diffusion covariance matrix `Q_W = !![0, 0; 0, 2 Θ γ c]` of `(v, z)`. -/
@[expose] def processNoiseMatrix (Θ γ c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 0, matchedNoiseVar Θ γ c]
theorem processNoiseMatrix_def (Θ γ c : ℝ) :
    processNoiseMatrix Θ γ c = !![0, 0; 0, matchedNoiseVar Θ γ c] := rfl
@[simp] theorem processNoiseMatrix_apply (Θ γ c : ℝ) (i j : Fin 2) :
    processNoiseMatrix Θ γ c i j = !![0, 0; 0, matchedNoiseVar Θ γ c] i j := rfl

/-- Diffusion square-root column `B_W = !![0; √(2 Θ γ c)]`. -/
@[expose] noncomputable def processNoiseCol (Θ γ c : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  !![0; Real.sqrt (matchedNoiseVar Θ γ c)]
theorem processNoiseCol_def (Θ γ c : ℝ) :
    processNoiseCol Θ γ c = !![0; Real.sqrt (matchedNoiseVar Θ γ c)] := rfl
@[simp] theorem processNoiseCol_apply (Θ γ c : ℝ) (i : Fin 2) (j : Fin 1) :
    processNoiseCol Θ γ c i j = !![0; Real.sqrt (matchedNoiseVar Θ γ c)] i j := rfl

/-- When `0 ≤ 2 Θ γ c`, `B_W * B_Wᵀ = Q_W`. -/
theorem processNoiseCol_mul_transpose {Θ γ c : ℝ} (h : 0 ≤ matchedNoiseVar Θ γ c) :
    processNoiseCol Θ γ c * (processNoiseCol Θ γ c)ᵀ = processNoiseMatrix Θ γ c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Real.mul_self_sqrt h]

/-- Continuous-time closed-loop drift matrix `A_cl = !![-k, 1; -c, -γ]` under `u = -k v`. -/
@[expose] def coupledClosedLoopMatrix (c γ k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-k, 1; -c, -γ]
theorem coupledClosedLoopMatrix_def (c γ k : ℝ) :
    coupledClosedLoopMatrix c γ k = !![-k, 1; -c, -γ] := rfl
@[simp] theorem coupledClosedLoopMatrix_apply (c γ k : ℝ) (i j : Fin 2) :
    coupledClosedLoopMatrix c γ k i j = !![-k, 1; -c, -γ] i j := rfl

/-- Feedback decomposition `coupledClosedLoopMatrix c γ k = openLoopMatrix c γ - !![k, 0; 0, 0]`. -/
theorem coupledClosedLoopMatrix_eq_sub (c γ k : ℝ) :
    coupledClosedLoopMatrix c γ k = openLoopMatrix c γ - !![k, 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma re_neg_of_mem_spectrum_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace < 0) (hdet : 0 < M.det) :
    ∀ μ : ℂ, μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) → μ.re < 0 := by
  intro μ hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  have hchar : μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = 0 := by
    rw [Matrix.det_fin_two] at hμ
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.map_apply, Complex.coe_algebraMap, smul_eq_mul,
      Fin.isValue, ite_true, ite_false, Fin.zero_ne_one, one_ne_zero] at hμ
    push_cast
    linear_combination hμ
  have hre : μ.re ^ 2 - μ.im ^ 2 - M.trace * μ.re + M.det = 0 := by
    have h := congr_arg Complex.re hchar
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, sq, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re] at h
    linarith
  have him : μ.im * (2 * μ.re - M.trace) = 0 := by
    have h := congr_arg Complex.im hchar
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, sq, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im] at h
    linarith
  rcases mul_eq_zero.mp him with him0 | hre_eq
  · rw [him0] at hre
    by_contra hge
    push Not at hge
    nlinarith
  · linarith

/-- For `c, γ, k > 0`, `coupledClosedLoopMatrix c γ k` is Hurwitz stable (every complex eigenvalue
has strictly negative real part). -/
theorem isHurwitzStable_coupledClosedLoopMatrix {c γ k : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hk : 0 < k) :
    ∀ μ : ℂ, μ ∈ spectrum ℂ ((coupledClosedLoopMatrix c γ k).map (algebraMap ℝ ℂ)) →
      μ.re < 0 := by
  refine re_neg_of_mem_spectrum_fin_two ?_ ?_
  · rw [Matrix.trace_fin_two]
    simp only [coupledClosedLoopMatrix_apply, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · rw [Matrix.det_fin_two]
    simp only [coupledClosedLoopMatrix_apply, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith

/-- Closed-form stationary `2 × 2` covariance matrix `S` solving
`A_cl S + S A_clᵀ + !![ν, 0; 0, 2 Θ γ c] = 0`. -/
@[expose] noncomputable def continuousStationaryCov (c γ Θ k ν : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![((k * γ + c + γ ^ 2) * ν + 2 * Θ * γ * c) / (2 * (k + γ) * (k * γ + c)),
     (2 * Θ * γ * c * k - c * γ * ν) / (2 * (k + γ) * (k * γ + c));
     (2 * Θ * γ * c * k - c * γ * ν) / (2 * (k + γ) * (k * γ + c)),
     (c ^ 2 * ν + 2 * Θ * γ * c * (k ^ 2 + k * γ + c)) / (2 * (k + γ) * (k * γ + c))]

theorem continuousStationaryCov_def (c γ Θ k ν : ℝ) :
    continuousStationaryCov c γ Θ k ν =
      !![((k * γ + c + γ ^ 2) * ν + 2 * Θ * γ * c) / (2 * (k + γ) * (k * γ + c)),
         (2 * Θ * γ * c * k - c * γ * ν) / (2 * (k + γ) * (k * γ + c));
         (2 * Θ * γ * c * k - c * γ * ν) / (2 * (k + γ) * (k * γ + c)),
         (c ^ 2 * ν + 2 * Θ * γ * c * (k ^ 2 + k * γ + c)) / (2 * (k + γ) * (k * γ + c))] :=
  rfl

/-- Symmetry of `continuousStationaryCov c γ Θ k ν`. -/
theorem isSymm_continuousStationaryCov (c γ Θ k ν : ℝ) :
    (continuousStationaryCov c γ Θ k ν).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **Exact continuous-time stationary Lyapunov solution** for `(k + γ) * (k * γ + c) ≠ 0`. -/
theorem continuous_time_stationary_lyapunov_exact {c γ Θ k ν : ℝ}
    (hden : (k + γ) * (k * γ + c) ≠ 0) :
    coupledClosedLoopMatrix c γ k * continuousStationaryCov c γ Θ k ν +
        continuousStationaryCov c γ Θ k ν * (coupledClosedLoopMatrix c γ k)ᵀ +
        !![ν, 0; 0, matchedNoiseVar Θ γ c] = 0 := by
  have h1 : k + γ ≠ 0 := left_ne_zero_of_mul hden
  have h2 : k * γ + c ≠ 0 := right_ne_zero_of_mul hden
  have hden2 : 2 * (k + γ) * (k * γ + c) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero h1) h2
  rw [← Matrix.ext_iff]
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_,
    ?_⟩⟩ <;>
    (simp only [coupledClosedLoopMatrix, continuousStationaryCov, matchedNoiseVar_def,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.zero_apply]
     refine mul_right_cancel₀ hden2 ?_
     simp only [zero_mul, add_mul, div_mul_eq_mul_div, mul_div_assoc', div_mul_cancel₀ _ hden2]
     ring)

/-- **Uniqueness of the continuous-time stationary Lyapunov solution** for `c, γ, k > 0`. -/
theorem continuous_time_stationary_lyapunov_unique {c γ Θ k ν : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hk : 0 < k) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : coupledClosedLoopMatrix c γ k * S + S * (coupledClosedLoopMatrix c γ k)ᵀ +
      !![ν, 0; 0, matchedNoiseVar Θ γ c] = 0) :
    S = continuousStationaryCov c γ Θ k ν := by
  have hexact := continuous_time_stationary_lyapunov_exact (c := c) (γ := γ) (Θ := Θ) (k := k)
    (ν := ν) (by positivity)
  set D : Matrix (Fin 2) (Fin 2) ℝ := S - continuousStationaryCov c γ Θ k ν
  have hD : coupledClosedLoopMatrix c γ k * D + D * (coupledClosedLoopMatrix c γ k)ᵀ = 0 := by
    have hsub := congr_arg₂ (· - ·) hS hexact
    simp only [sub_self] at hsub
    calc
      coupledClosedLoopMatrix c γ k * D + D * (coupledClosedLoopMatrix c γ k)ᵀ
        = (coupledClosedLoopMatrix c γ k * S + S * (coupledClosedLoopMatrix c γ k)ᵀ +
            !![ν, 0; 0, matchedNoiseVar Θ γ c]) -
          (coupledClosedLoopMatrix c γ k * continuousStationaryCov c γ Θ k ν +
            continuousStationaryCov c γ Θ k ν * (coupledClosedLoopMatrix c γ k)ᵀ +
            !![ν, 0; 0, matchedNoiseVar Θ γ c]) := by
          simp only [D, Matrix.mul_sub, Matrix.sub_mul]
          abel
      _ = 0 := hsub
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hD
  have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hD
  have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hD
  have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hD
  simp only [coupledClosedLoopMatrix_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.zero_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
  have hsym : D 0 1 = D 1 0 := by
    have hdiff : (k + γ) * (D 0 1 - D 1 0) = 0 := by linarith
    have hkγ : k + γ ≠ 0 := by linarith
    linarith [(mul_eq_zero.mp hdiff).resolve_left hkγ]
  have hd01 : D 0 1 = k * D 0 0 := by linarith
  have hd11 : γ * D 1 1 = -(c * k * D 0 0) := by
    rw [← hsym, hd01] at h11
    linarith
  have hd00_eq : (k + γ) * (k * γ + c) * D 0 0 = 0 := by
    rw [hd01] at h01
    have hmul := congr_arg (fun x : ℝ ↦ γ * x) h01
    linear_combination -hmul + hd11
  have hd00 : D 0 0 = 0 := (mul_eq_zero.mp hd00_eq).resolve_left (by positivity)
  have hd01_0 : D 0 1 = 0 := by rw [hd01, hd00, mul_zero]
  have hd10_0 : D 1 0 = 0 := by linarith
  have hd11_0 : D 1 1 = 0 := by
    have h : γ * D 1 1 = 0 := by rw [hd11, hd00]; ring
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hγ)
  have hD0 : D = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hd00, hd01_0, hd10_0, hd11_0]
  exact sub_eq_zero.mp hD0

private lemma posSemidef_fin2_of_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : M.IsSymm) (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1)
    (hdet : 0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2) : M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hSymm, fun x ↦ ?_⟩
  have h10 : M 1 0 = M 0 1 := (hSymm.apply 1 0).symm
  have hquad : star x ⬝ᵥ (M *ᵥ x) =
      M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, h10]
    ring
  rw [hquad]
  rcases eq_or_lt_of_le h00 with h0 | hpos
  · have h01 : M 0 1 = 0 := by nlinarith [sq_nonneg (M 0 1)]
    rw [← h0, h01]
    nlinarith [sq_nonneg (x 1)]
  · have hmul : 0 ≤ M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) := by
      have hid : M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) =
          (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 := by ring
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right hmul hpos

/-- Positive semidefiniteness of `continuousStationaryCov c γ Θ k ν` for `c, γ, k > 0` and
`Θ, ν ≥ 0`. -/
theorem posSemidef_continuousStationaryCov {c γ Θ k ν : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hk : 0 < k) (hΘ : 0 ≤ Θ) (hν : 0 ≤ ν) :
    (continuousStationaryCov c γ Θ k ν).PosSemidef := by
  refine posSemidef_fin2_of_nonneg (isSymm_continuousStationaryCov c γ Θ k ν) ?_ ?_ ?_
  · simp only [continuousStationaryCov, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero]
    positivity
  · simp only [continuousStationaryCov, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    positivity
  · simp only [continuousStationaryCov, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    set d : ℝ := 2 * (k + γ) * (k * γ + c)
    have hd : 0 < d := by positivity
    have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
    have hnum :
        0 ≤ ((k * γ + c + γ ^ 2) * ν + 2 * Θ * γ * c) *
          (c ^ 2 * ν + 2 * Θ * γ * c * (k ^ 2 + k * γ + c)) -
          (2 * Θ * γ * c * k - c * γ * ν) ^ 2 := by
      have hid :
          ((k * γ + c + γ ^ 2) * ν + 2 * Θ * γ * c) *
            (c ^ 2 * ν + 2 * Θ * γ * c * (k ^ 2 + k * γ + c)) -
            (2 * Θ * γ * c * k - c * γ * ν) ^ 2 =
          c ^ 2 * (k * γ + c) * ν ^ 2 +
            (2 * Θ * γ * c) * ν *
              ((k * γ + c + γ ^ 2) * (k ^ 2 + k * γ + c) + c ^ 2 + 2 * c * γ * k) +
            (2 * Θ * γ * c) ^ 2 * (k * γ + c) := by ring
      rw [hid]
      positivity
    have hrewrite :
        ((k * γ + c + γ ^ 2) * ν + 2 * Θ * γ * c) / d *
          ((c ^ 2 * ν + 2 * Θ * γ * c * (k ^ 2 + k * γ + c)) / d) -
          ((2 * Θ * γ * c * k - c * γ * ν) / d) ^ 2 =
        (((k * γ + c + γ ^ 2) * ν + 2 * Θ * γ * c) *
          (c ^ 2 * ν + 2 * Θ * γ * c * (k ^ 2 + k * γ + c)) -
          (2 * Θ * γ * c * k - c * γ * ν) ^ 2) / d ^ 2 := by
      ring
    rw [hrewrite]
    exact div_nonneg hnum hd2.le

/-- **Continuous-time observed mean-reversion balance** `2 (S 0 1 - k S 0 0) + ν = 0`. -/
theorem continuous_time_mean_reversion_balance_of_lyapunov {c γ k ν σ₂ : ℝ}
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : S.IsSymm)
    (hS : coupledClosedLoopMatrix c γ k * S + S * (coupledClosedLoopMatrix c γ k)ᵀ +
      !![ν, 0; 0, σ₂] = 0) :
    2 * (S 0 1 - k * S 0 0) + ν = 0 := by
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hS
  have h10 : S 1 0 = S 0 1 := (hSymm.apply 1 0).symm
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    coupledClosedLoopMatrix_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply] at h00
  linarith

/-- Strict positivity of stationary variances `S 0 0 > 0` and `S 1 1 > 0`. -/
theorem continuousStationaryCov_pos {c γ Θ k ν : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hΘ : 0 < Θ) (hk : 0 < k) (hν : 0 ≤ ν) :
    0 < continuousStationaryCov c γ Θ k ν 0 0 ∧
      0 < continuousStationaryCov c γ Θ k ν 1 1 := by
  simp only [continuousStationaryCov, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨div_pos (by positivity) (by positivity), div_pos (by positivity) (by positivity)⟩

/-- **High-gain scaling limits** (`k → atTop` at `ν = 0`, `γ ≠ 0`):
`S 1 1 → Θ c`, `k * S 0 1 → Θ c`, and `k ^ 2 * S 0 0 → Θ c`. -/
theorem tendsto_continuousStationaryCov_scaling (c γ Θ : ℝ) (hγ0 : γ ≠ 0) :
    Tendsto (fun k : ℝ ↦ continuousStationaryCov c γ Θ k 0 1 1) atTop (𝓝 (Θ * c)) ∧
      Tendsto (fun k : ℝ ↦ k * continuousStationaryCov c γ Θ k 0 0 1) atTop (𝓝 (Θ * c)) ∧
      Tendsto (fun k : ℝ ↦ k ^ 2 * continuousStationaryCov c γ Θ k 0 0 0) atTop (𝓝 (Θ * c)) := by
  have ht1 : Tendsto (fun k : ℝ ↦ k⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have ht2 : Tendsto (fun k : ℝ ↦ (k ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hnum : Tendsto (fun k : ℝ ↦ Θ * γ * c * (1 + γ * k⁻¹ + c * (k ^ 2)⁻¹))
      atTop (𝓝 (Θ * γ * c * (1 + γ * 0 + c * 0))) :=
    tendsto_const_nhds.mul
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul ht1)).add (tendsto_const_nhds.mul ht2))
  have hden : Tendsto (fun k : ℝ ↦ (1 + γ * k⁻¹) * (γ + c * k⁻¹))
      atTop (𝓝 ((1 + γ * 0) * (γ + c * 0))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul ht1)).mul
      (tendsto_const_nhds.add (tendsto_const_nhds.mul ht1))
  have hden0 : (1 + γ * (0 : ℝ)) * (γ + c * 0) ≠ 0 := by simpa using hγ0
  have hlim1 : Tendsto (fun k : ℝ ↦ Θ * γ * c * (1 + γ * k⁻¹ + c * (k ^ 2)⁻¹) /
      ((1 + γ * k⁻¹) * (γ + c * k⁻¹))) atTop (𝓝 (Θ * c)) := by
    have heq : Θ * γ * c * (1 + γ * (0 : ℝ) + c * 0) / ((1 + γ * 0) * (γ + c * 0)) = Θ * c := by
      field_simp [hγ0]; ring
    exact heq ▸ hnum.div hden hden0
  have hlim2 : Tendsto (fun k : ℝ ↦ Θ * γ * c / ((1 + γ * k⁻¹) * (γ + c * k⁻¹)))
      atTop (𝓝 (Θ * c)) := by
    have heq : Θ * γ * c / ((1 + γ * (0 : ℝ)) * (γ + c * 0)) = Θ * c := by
      field_simp [hγ0]; ring
    exact heq ▸ tendsto_const_nhds.div hden hden0
  let K : ℝ := max 1 (max (|γ| + 1) (|c / γ| + 1))
  have hgood : ∀ k : ℝ, K ≤ k → k ≠ 0 ∧ k + γ ≠ 0 ∧ k * γ + c ≠ 0 := fun k hk ↦ by
    have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
    have hkγ : |γ| + 1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    have hkc : |c / γ| + 1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    have hγabs : 0 < |γ| := abs_pos.mpr hγ0
    have hk_ne : k ≠ 0 := by linarith
    have hkγ_ne : k + γ ≠ 0 := by linarith [neg_abs_le γ]
    have hkc_ne : k * γ + c ≠ 0 := by
      intro h0
      have h1 : |c / γ| < k := by linarith
      rw [abs_div, div_lt_iff₀ hγabs] at h1
      have h2 : k * |γ| = |k * γ| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < k)]
      have h3 : |k * γ| = |c| := by
        rw [show k * γ = -c by linarith, abs_neg]
      linarith
    exact ⟨hk_ne, hkγ_ne, hkc_ne⟩
  refine ⟨hlim1.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩),
    hlim2.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩),
    hlim2.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)⟩ <;>
  · obtain ⟨hk0, hkγ, hkc⟩ := hgood k hk
    simp only [continuousStationaryCov, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hk0, hkγ, hkc]
    ring

/-- Augmented `3 × 3` matrix `A_aug = !![0, 1, 1; -c, -γ, 0; 0, 0, 0]` for ZOH input response. -/
@[expose] def zohAugMatrix (c γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 1; -c, -γ, 0; 0, 0, 0]
theorem zohAugMatrix_def (c γ : ℝ) :
    zohAugMatrix c γ = !![0, 1, 1; -c, -γ, 0; 0, 0, 0] := rfl
@[simp] theorem zohAugMatrix_apply (c γ : ℝ) (i j : Fin 3) :
    zohAugMatrix c γ i j = !![0, 1, 1; -c, -γ, 0; 0, 0, 0] i j := rfl

/-- Open-loop `2 × 2` matrix exponential `Φ_0(h) = exp(h A)` over `[0, h]`. -/
@[expose] noncomputable def zohOpenLoopTransition (c γ h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  open scoped Matrix.Norms.L2Operator in NormedSpace.exp (h • openLoopMatrix c γ)
theorem zohOpenLoopTransition_def (c γ h : ℝ) :
    zohOpenLoopTransition c γ h =
      open scoped Matrix.Norms.L2Operator in NormedSpace.exp (h • openLoopMatrix c γ) := rfl
@[simp] theorem zohOpenLoopTransition_zero (c γ : ℝ) : zohOpenLoopTransition c γ 0 = 1 := by
  open scoped Matrix.Norms.L2Operator in simp [zohOpenLoopTransition_def, NormedSpace.exp_zero]

/-- Zero-order-hold control response `G(h) : Fin 2 → ℝ` from `exp(h • zohAugMatrix c γ)`. -/
@[expose] noncomputable def zohControlVector (c γ h : ℝ) : Fin 2 → ℝ :=
  open scoped Matrix.Norms.L2Operator in fun i ↦ NormedSpace.exp (h • zohAugMatrix c γ) i.castSucc 2
theorem zohControlVector_def (c γ h : ℝ) :
    zohControlVector c γ h =
      open scoped Matrix.Norms.L2Operator in
      fun i ↦ NormedSpace.exp (h • zohAugMatrix c γ) i.castSucc 2 := rfl
@[simp] theorem zohControlVector_zero (c γ : ℝ) : zohControlVector c γ 0 = 0 := by
  open scoped Matrix.Norms.L2Operator in
  ext i; fin_cases i <;> simp [zohControlVector_def, NormedSpace.exp_zero]

private lemma zohAug_bottom_row (c γ t : ℝ) :
    open scoped Matrix.Norms.L2Operator in NormedSpace.exp (t • zohAugMatrix c γ) 2 2 = 1 := by
  open scoped Matrix.Norms.L2Operator in
  let f : ℝ → ℝ := fun s ↦ NormedSpace.exp (s • zohAugMatrix c γ) 2 2
  have hderiv : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
    let : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℝ) := .restrictScalars ℚ ℝ _
    let ev22 : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
      (Matrix.entryLinearMap ℝ ℝ (2 : Fin 3) (2 : Fin 3)).toContinuousLinearMap
    refine (ev22.hasFDerivAt.comp s
      (hasDerivAt_exp_smul_const' (zohAugMatrix c γ) s).hasFDerivAt).hasDerivAt.congr_deriv ?_
    simp [ev22, Matrix.mul_apply, Fin.sum_univ_three]
  exact (is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0).trans (by simp [f, NormedSpace.exp_zero])

/-- First coordinate ODE `d/dt G(t)_0 = G(t)_1 + 1` for `zohControlVector`. -/
theorem hasDerivAt_zohControlVector_zero (c γ t : ℝ) :
    HasDerivAt (fun s ↦ zohControlVector c γ s 0) (zohControlVector c γ t 1 + 1) t := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℝ) := .restrictScalars ℚ ℝ _
  let ev02 : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ (0 : Fin 3) (2 : Fin 3)).toContinuousLinearMap
  refine (ev02.hasFDerivAt.comp t
    (hasDerivAt_exp_smul_const' (zohAugMatrix c γ) t).hasFDerivAt).hasDerivAt.congr_deriv ?_
  simp [ev02, Matrix.mul_apply, Fin.sum_univ_three, zohControlVector, zohAug_bottom_row]

/-- Second coordinate ODE `d/dt G(t)_1 = -γ G(t)_1 - c G(t)_0` for `zohControlVector`. -/
theorem hasDerivAt_zohControlVector_one (c γ t : ℝ) :
    HasDerivAt (fun s ↦ zohControlVector c γ s 1)
      (-γ * zohControlVector c γ t 1 - c * zohControlVector c γ t 0) t := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℝ) := .restrictScalars ℚ ℝ _
  let ev12 : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ (1 : Fin 3) (2 : Fin 3)).toContinuousLinearMap
  refine (ev12.hasFDerivAt.comp t
    (hasDerivAt_exp_smul_const' (zohAugMatrix c γ) t).hasFDerivAt).hasDerivAt.congr_deriv ?_
  simp [ev12, Matrix.mul_apply, Fin.sum_univ_three, zohControlVector]; ring

/-- Vector ODE `d/dt G(t) = A G(t) + B` with `G(0) = 0` for `zohControlVector`. -/
theorem hasDerivAt_zohControlVector (c γ t : ℝ) :
    HasDerivAt (zohControlVector c γ)
      (openLoopMatrix c γ *ᵥ zohControlVector c γ t + controlVector) t := by
  refine hasDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · convert hasDerivAt_zohControlVector_zero c γ t using 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · convert hasDerivAt_zohControlVector_one c γ t using 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private def piBasisCLM2 (i : Fin 2) : ℝ →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi (fun j : Fin 2 ↦ if j = i then ContinuousLinearMap.id ℝ ℝ else 0)

private lemma intervalIntegrable_mulVec_of_continuous {a b : ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {f : ℝ → Fin 2 → ℝ} (hM : Continuous M)
    (hf : ∀ j : Fin 2, IntervalIntegrable (fun s ↦ f s j) volume a b) :
    IntervalIntegrable (fun s ↦ Matrix.mulVec (M s) (f s)) volume a b := by
  have hcoord :
      ∀ i : Fin 2, IntervalIntegrable (fun s ↦ Matrix.mulVec (M s) (f s) i) volume a b := by
    intro i
    rw [show (fun s ↦ Matrix.mulVec (M s) (f s) i) = fun s ↦ M s i 0 * f s 0 + M s i 1 * f s 1
      by ext s; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
    have h0 : Continuous (fun s ↦ M s i 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).continuous.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ (Fin 2 → ℝ)) i).continuous.comp
          hM)
    have h1 : Continuous (fun s ↦ M s i 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).continuous.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ (Fin 2 → ℝ)) i).continuous.comp
          hM)
    exact ((hf 0).continuousOn_mul h0.continuousOn).add ((hf 1).continuousOn_mul h1.continuousOn)
  have hdecomp : (fun s ↦ Matrix.mulVec (M s) (f s)) =
      fun s ↦ piBasisCLM2 0 (Matrix.mulVec (M s) (f s) 0) +
        piBasisCLM2 1 (Matrix.mulVec (M s) (f s) 1) := by
    ext s i; fin_cases i <;> simp [piBasisCLM2]
  rw [hdecomp]
  wlog hle : a ≤ b
  · exact (this hM (fun j ↦ (hf j).symm) (fun i ↦ (hcoord i).symm) hdecomp
      (le_of_not_ge hle)).symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  exact ((piBasisCLM2 0).integrable_comp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hcoord 0))).add
    ((piBasisCLM2 1).integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hcoord 1)))

private lemma hasDerivAt_zohOpenLoopTransition_sub_mulVec (c γ h s : ℝ)
    {y : ℝ → Fin 2 → ℝ} {y' : Fin 2 → ℝ} (hy : HasDerivAt y y' s) :
    HasDerivAt (fun τ : ℝ ↦ zohOpenLoopTransition c γ (h - τ) *ᵥ y τ)
      (zohOpenLoopTransition c γ (h - s) *ᵥ (y' - openLoopMatrix c γ *ᵥ y s)) s := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
  have hlin : HasDerivAt (fun τ : ℝ ↦ h - τ) (-1 : ℝ) s := (hasDerivAt_id s).const_sub h
  have hexp_shift :
      HasDerivAt (fun τ : ℝ ↦ zohOpenLoopTransition c γ (h - τ))
        (-(zohOpenLoopTransition c γ (h - s) * openLoopMatrix c γ)) s := by
    refine ((hasDerivAt_exp_smul_const (openLoopMatrix c γ) (h - s)).scomp s hlin).congr_deriv ?_
    simp [zohOpenLoopTransition_def]
  have hentry : ∀ i j : Fin 2,
      HasDerivAt (fun τ : ℝ ↦ zohOpenLoopTransition c γ (h - τ) i j)
        ((-(zohOpenLoopTransition c γ (h - s) * openLoopMatrix c γ)) i j) s := fun i j ↦ by
    let ev : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    simpa [ev, Function.comp_def] using (ev.hasFDerivAt.comp s hexp_shift.hasFDerivAt).hasDerivAt
  have hy_coord : ∀ j : Fin 2, HasDerivAt (fun τ : ℝ ↦ y τ j) (y' j) s :=
    (hasDerivAt_pi.mp hy)
  rw [hasDerivAt_pi]
  intro i
  have hfun : (fun τ : ℝ ↦ (zohOpenLoopTransition c γ (h - τ) *ᵥ y τ) i) =
      fun τ : ℝ ↦ zohOpenLoopTransition c γ (h - τ) i 0 * y τ 0 +
        zohOpenLoopTransition c γ (h - τ) i 1 * y τ 1 := by
    ext τ; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hfun]
  refine (((hentry i 0).mul (hy_coord 0)).add ((hentry i 1).mul (hy_coord 1))).congr_deriv ?_
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.sub_apply,
    Fin.sum_univ_two]
  ring

/-- Integral representation `G(h) = ∫ s in 0..h, exp((h - s) A) B`. -/
theorem zohControlVector_eq_integral (c γ h : ℝ) :
    zohControlVector c γ h =
      ∫ s in (0 : ℝ)..h, zohOpenLoopTransition c γ (h - s) *ᵥ controlVector := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
  have hcont_exp : Continuous (fun s : ℝ ↦ zohOpenLoopTransition c γ s) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hderiv : ∀ s ∈ Set.uIcc 0 h,
      HasDerivAt (fun τ : ℝ ↦ zohOpenLoopTransition c γ (h - τ) *ᵥ zohControlVector c γ τ)
        (zohOpenLoopTransition c γ (h - s) *ᵥ controlVector) s := fun s _ ↦ by
    refine (hasDerivAt_zohOpenLoopTransition_sub_mulVec c γ h s
      (hasDerivAt_zohControlVector c γ s)).congr_deriv ?_
    simp only [add_sub_cancel_left]
  have hint :
      IntervalIntegrable (fun s : ℝ ↦ zohOpenLoopTransition c γ (h - s) *ᵥ controlVector)
        volume 0 h :=
    intervalIntegrable_mulVec_of_continuous
      (hcont_exp.comp (continuous_const.sub continuous_id)) fun _ ↦ intervalIntegrable_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [sub_self, sub_zero, zohOpenLoopTransition_zero, Matrix.one_mulVec,
    zohControlVector_zero, Matrix.mulVec_zero] at hftc
  exact hftc.symm

/-- Closed-loop discrete-time ZOH transition matrix `F(k, h) = Φ_0(h) - k G(h) e₀ᵀ`. -/
@[expose] noncomputable def zohTransitionMatrix (c γ k h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  zohOpenLoopTransition c γ h - k • Matrix.of (fun i j : Fin 2 ↦
    zohControlVector c γ h i * Pi.single (M := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) (1 : ℝ) j)
theorem zohTransitionMatrix_def (c γ k h : ℝ) :
    zohTransitionMatrix c γ k h =
      zohOpenLoopTransition c γ h - k • Matrix.of (fun i j : Fin 2 ↦
        zohControlVector c γ h i * Pi.single (M := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) (1 : ℝ) j) := rfl
@[simp] theorem zohTransitionMatrix_zero (c γ k : ℝ) : zohTransitionMatrix c γ k 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zohTransitionMatrix_def]

/-- Product-rule derivative of `s ↦ exp(s A) S exp(s Aᵀ)` in the `L2Operator` norm. -/
theorem hasDerivAt_exp_smul_mul_exp_smul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℝ) (t : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) * S * NormedSpace.exp (s • Aᵀ))
      (NormedSpace.exp (t • A) * (A * S + S * Aᵀ) * NormedSpace.exp (t • Aᵀ)) t := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) * S)
      (NormedSpace.exp (t • A) * A * S) t :=
    (hasDerivAt_exp_smul_const A t).mul_const S
  have h2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Aᵀ))
      (Aᵀ * NormedSpace.exp (t • Aᵀ)) t :=
    hasDerivAt_exp_smul_const' Aᵀ t
  refine (h1.mul h2).congr_deriv ?_
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- Discrete-time ZOH noise covariance `Σ_d(Θ, γ, c, h) = ∫₀^h exp(s A) Q_W exp(s Aᵀ) ds`. -/
@[expose] noncomputable def zohNoiseCov (Θ γ c h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  open scoped Matrix.Norms.L2Operator in
  ∫ v in (0 : ℝ)..h, NormedSpace.exp (v • openLoopMatrix c γ) *
    (processNoiseCol Θ γ c * (processNoiseCol Θ γ c)ᵀ) *
    NormedSpace.exp (v • (openLoopMatrix c γ)ᵀ)

theorem zohNoiseCov_def (Θ γ c h : ℝ) :
    zohNoiseCov Θ γ c h =
      open scoped Matrix.Norms.L2Operator in
      ∫ v in (0 : ℝ)..h, NormedSpace.exp (v • openLoopMatrix c γ) *
        (processNoiseCol Θ γ c * (processNoiseCol Θ γ c)ᵀ) *
        NormedSpace.exp (v • (openLoopMatrix c γ)ᵀ) := rfl

@[simp] theorem zohNoiseCov_zero (Θ γ c : ℝ) : zohNoiseCov Θ γ c 0 = 0 := by
  open scoped Matrix.Norms.L2Operator in
  simp [zohNoiseCov_def]

/-- Entrywise integral representation of `zohNoiseCov Θ γ c h`. -/
theorem zohNoiseCov_apply (Θ γ c h : ℝ) (i j : Fin 2) :
    zohNoiseCov Θ γ c h i j =
      open scoped Matrix.Norms.L2Operator in
      ∫ v in (0 : ℝ)..h, (NormedSpace.exp (v • openLoopMatrix c γ) *
        (processNoiseCol Θ γ c * (processNoiseCol Θ γ c)ᵀ) *
        NormedSpace.exp (v • (openLoopMatrix c γ)ᵀ)) i j := by
  open scoped Matrix.Norms.L2Operator in
  let A := openLoopMatrix c γ
  let B := processNoiseCol Θ γ c
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
  let ev : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have hcontA : Continuous fun v : ℝ ↦ NormedSpace.exp (v • A) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hcontAT : Continuous fun v : ℝ ↦ NormedSpace.exp (v • Aᵀ) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hint : IntervalIntegrable
      (fun v : ℝ ↦ NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ))
      volume 0 h :=
    ((hcontA.mul continuous_const).mul hcontAT).intervalIntegrable 0 h
  have hcomm := ev.intervalIntegral_comp_comm hint
  simpa [ev, zohNoiseCov_def, A, B] using hcomm.symm

/-- For `h ≥ 0`, `zohNoiseCov Θ γ c h` is positive semidefinite. -/
theorem posSemidef_zohNoiseCov (Θ γ c : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    (zohNoiseCov Θ γ c h).PosSemidef := by
  open scoped Matrix.Norms.L2Operator in
  let A := openLoopMatrix c γ
  let B := processNoiseCol Θ γ c
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
  have hcontA : Continuous fun v : ℝ ↦ NormedSpace.exp (v • A) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hcontAT : Continuous fun v : ℝ ↦ NormedSpace.exp (v • Aᵀ) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hint : IntervalIntegrable
      (fun v : ℝ ↦ NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ))
      volume 0 h :=
    ((hcontA.mul continuous_const).mul hcontAT).intervalIntegrable 0 h
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, zohNoiseCov_apply, zohNoiseCov_apply]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have hsymm :
        (NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ))ᵀ =
          NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, ← Matrix.exp_transpose, ← Matrix.exp_transpose,
        Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    exact congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) hsymm
  · let qL : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M ↦ x ⬝ᵥ (M *ᵥ x)
        map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
    let qCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ := qL.toContinuousLinearMap
    have hcomm := qCLM.intervalIntegral_comp_comm hint
    have hval : star x ⬝ᵥ (zohNoiseCov Θ γ c h *ᵥ x) =
        ∫ v in (0 : ℝ)..h,
          x ⬝ᵥ ((NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) *ᵥ x) := by
      simpa [qCLM, qL, zohNoiseCov_def, A, B, star_trivial] using hcomm.symm
    rw [hval]
    refine intervalIntegral.integral_nonneg hh fun v _ ↦ ?_
    have hexpT : (NormedSpace.exp (v • A))ᵀ = NormedSpace.exp (v • Aᵀ) := by
      rw [← Matrix.exp_transpose, Matrix.transpose_smul]
    set y : Fin 2 → ℝ := NormedSpace.exp (v • Aᵀ) *ᵥ x
    have hquad :
        x ⬝ᵥ ((NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) *ᵥ x) =
          (Bᵀ *ᵥ y) 0 ^ 2 := by
      calc
        x ⬝ᵥ ((NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) *ᵥ x)
          = x ⬝ᵥ (NormedSpace.exp (v • A) *ᵥ ((B * Bᵀ) *ᵥ y)) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = ((NormedSpace.exp (v • A))ᵀ *ᵥ x) ⬝ᵥ ((B * Bᵀ) *ᵥ y) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = y ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ y)) := by
              rw [hexpT, ← Matrix.mulVec_mulVec]
        _ = (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = (Bᵀ *ᵥ y) 0 ^ 2 := by
              simp [dotProduct, sq]
    rw [hquad]
    exact sq_nonneg _

/-- Finite-horizon continuous-to-discrete Lyapunov identity for `zohNoiseCov`. -/
theorem zohNoiseCov_lyapunov_identity {Θ γ c : ℝ} (hnoise : 0 ≤ matchedNoiseVar Θ γ c) (h : ℝ) :
    openLoopMatrix c γ * zohNoiseCov Θ γ c h + zohNoiseCov Θ γ c h * (openLoopMatrix c γ)ᵀ =
      zohOpenLoopTransition c γ h * processNoiseMatrix Θ γ c * (zohOpenLoopTransition c γ h)ᵀ -
        processNoiseMatrix Θ γ c := by
  open scoped Matrix.Norms.L2Operator in
  let A := openLoopMatrix c γ
  let B := processNoiseCol Θ γ c
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun v ↦ NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)
  have hcontA : Continuous fun v : ℝ ↦ NormedSpace.exp (v • A) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hcontAT : Continuous fun v : ℝ ↦ NormedSpace.exp (v • Aᵀ) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hcontF : Continuous F := (hcontA.mul continuous_const).mul hcontAT
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) h, HasDerivAt F (A * F t + F t * Aᵀ) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) * (B * Bᵀ))
        (A * NormedSpace.exp (t • A) * (B * Bᵀ)) t :=
      (hasDerivAt_exp_smul_const' A t).mul_const (B * Bᵀ)
    have h2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Aᵀ))
        (NormedSpace.exp (t • Aᵀ) * Aᵀ) t :=
      hasDerivAt_exp_smul_const Aᵀ t
    refine (h1.mul h2).congr_deriv ?_
    simp only [F, Matrix.mul_assoc]
  have hintL : IntervalIntegrable (fun v : ℝ ↦ A * F v) volume 0 h :=
    (continuous_const.mul hcontF).intervalIntegrable 0 h
  have hintR : IntervalIntegrable (fun v : ℝ ↦ F v * Aᵀ) volume 0 h :=
    (hcontF.mul continuous_const).intervalIntegrable 0 h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hintL.add hintR)
  rw [intervalIntegral.integral_add hintL hintR] at hftc
  let mulL : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    (LinearMap.mulLeft ℝ A).toContinuousLinearMap
  let mulR : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    (LinearMap.mulRight ℝ Aᵀ).toContinuousLinearMap
  have hcommL : (∫ v in (0 : ℝ)..h, A * F v) = A * ∫ v in (0 : ℝ)..h, F v :=
    mulL.intervalIntegral_comp_comm (hcontF.intervalIntegrable 0 h)
  have hcommR : (∫ v in (0 : ℝ)..h, F v * Aᵀ) = (∫ v in (0 : ℝ)..h, F v) * Aᵀ :=
    mulR.intervalIntegral_comp_comm (hcontF.intervalIntegrable 0 h)
  rw [hcommL, hcommR] at hftc
  have hexpT : NormedSpace.exp (h • Aᵀ) = (NormedSpace.exp (h • A))ᵀ := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose]
  have hF0 : F 0 = processNoiseMatrix Θ γ c := by
    simp [F, B, processNoiseCol_mul_transpose hnoise, NormedSpace.exp_zero]
  have hFh : F h =
      zohOpenLoopTransition c γ h * processNoiseMatrix Θ γ c * (zohOpenLoopTransition c γ h)ᵀ := by
    simp [F, A, B, zohOpenLoopTransition_def, processNoiseCol_mul_transpose hnoise, hexpT]
  rw [zohNoiseCov_def]
  simpa [hF0, hFh, A, B, F] using hftc

/-- Discrete-time stationary Lyapunov residual `S - F S Fᵀ - s_e G Gᵀ - Σ_d`. -/
@[expose] noncomputable def zohLyapunovResidual (F S : Matrix (Fin 2) (Fin 2) ℝ)
    (G : Fin 2 → ℝ) (s_e : ℝ) (Sigma_d : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  S - F * S * Fᵀ - s_e • Matrix.of (fun i j ↦ G i * G j) - Sigma_d
theorem zohLyapunovResidual_def (F S : Matrix (Fin 2) (Fin 2) ℝ)
    (G : Fin 2 → ℝ) (s_e : ℝ) (Sigma_d : Matrix (Fin 2) (Fin 2) ℝ) :
    zohLyapunovResidual F S G s_e Sigma_d =
      S - F * S * Fᵀ - s_e • Matrix.of (fun i j ↦ G i * G j) - Sigma_d := rfl

/-- **Exact 2D ZOH state-evolution formula**:
If `x'(t) = A x(t) + B u_n + w(t)` on `uIcc t₀ (t₀ + h)`, then
`x(t₀ + h) = Φ_0(h) x(t₀) + u_n • G(h) + ∫ s in 0..h, Φ_0(h - s) w(t₀ + s)`. -/
theorem zoh_exact_state_evolution {c γ t₀ h u_n : ℝ} {x w : ℝ → Fin 2 → ℝ}
    (hw : ∀ j : Fin 2, IntervalIntegrable (fun s ↦ w (t₀ + s) j) volume 0 h)
    (hx : ∀ t ∈ Set.uIcc t₀ (t₀ + h),
      HasDerivAt x (openLoopMatrix c γ *ᵥ x t + u_n • controlVector + w t) t) :
    x (t₀ + h) =
      zohOpenLoopTransition c γ h *ᵥ x t₀ + u_n • zohControlVector c γ h +
        ∫ s in (0 : ℝ)..h, zohOpenLoopTransition c γ (h - s) *ᵥ w (t₀ + s) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
  have hcont_exp : Continuous (fun s : ℝ ↦ zohOpenLoopTransition c γ s) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hderiv : ∀ s ∈ Set.uIcc 0 h,
      HasDerivAt (fun τ : ℝ ↦ zohOpenLoopTransition c γ (h - τ) *ᵥ x (t₀ + τ))
        (u_n • (zohOpenLoopTransition c γ (h - s) *ᵥ controlVector) +
          zohOpenLoopTransition c γ (h - s) *ᵥ w (t₀ + s)) s := fun s hs ↦ by
    have hmem : t₀ + s ∈ Set.uIcc t₀ (t₀ + h) := by
      rcases le_total 0 h with hh | hh
      · rw [Set.uIcc_of_le hh] at hs; rw [Set.uIcc_of_le (by linarith)]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rw [Set.uIcc_of_ge hh] at hs; rw [Set.uIcc_of_ge (by linarith)]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hshift : HasDerivAt (fun τ : ℝ ↦ t₀ + τ) 1 s := (hasDerivAt_id s).const_add t₀
    have hx_shift : HasDerivAt (fun τ : ℝ ↦ x (t₀ + τ))
        (openLoopMatrix c γ *ᵥ x (t₀ + s) + u_n • controlVector + w (t₀ + s)) s := by
      simpa [Function.comp_def] using (hx (t₀ + s) hmem).scomp s hshift
    refine (hasDerivAt_zohOpenLoopTransition_sub_mulVec c γ h s hx_shift).congr_deriv ?_
    rw [show openLoopMatrix c γ *ᵥ x (t₀ + s) + u_n • controlVector + w (t₀ + s) -
      openLoopMatrix c γ *ᵥ x (t₀ + s) = u_n • controlVector + w (t₀ + s) by abel,
      Matrix.mulVec_add, Matrix.mulVec_smul]
  have hint0 :
      IntervalIntegrable (fun s : ℝ ↦ zohOpenLoopTransition c γ (h - s) *ᵥ controlVector)
        volume 0 h :=
    intervalIntegrable_mulVec_of_continuous
      (hcont_exp.comp (continuous_const.sub continuous_id)) fun _ ↦ intervalIntegrable_const
  have hint_u :
      IntervalIntegrable (fun s : ℝ ↦ u_n • (zohOpenLoopTransition c γ (h - s) *ᵥ controlVector))
        volume 0 h :=
    hint0.smul u_n
  have hint_w :
      IntervalIntegrable (fun s : ℝ ↦ zohOpenLoopTransition c γ (h - s) *ᵥ w (t₀ + s))
        volume 0 h :=
    intervalIntegrable_mulVec_of_continuous (hcont_exp.comp (continuous_const.sub continuous_id)) hw
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_u.add hint_w)
  simp only [sub_self, sub_zero, add_zero, zohOpenLoopTransition_zero, Matrix.one_mulVec] at hftc
  rw [intervalIntegral.integral_add hint_u hint_w, intervalIntegral.integral_smul,
    ← zohControlVector_eq_integral] at hftc
  rw [sub_eq_iff_eq_add.mp hftc.symm]; abel

/-- Quadratic state cost matrix `Q = !![q, 0; 0, 0]` (`\eqref{eq:sde}`). -/
@[expose] def stateCostMatrix (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![q, 0; 0, 0]
theorem stateCostMatrix_def (q : ℝ) : stateCostMatrix q = !![q, 0; 0, 0] := rfl
@[simp] theorem stateCostMatrix_apply (q : ℝ) (i j : Fin 2) :
    stateCostMatrix q i j = !![q, 0; 0, 0] i j := rfl

/-- Symmetry of `stateCostMatrix q`. -/
theorem isSymm_stateCostMatrix (q : ℝ) : (stateCostMatrix q).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Positive definiteness of the `1 × 1` control cost matrix `!![r]` for `r > 0`. -/
theorem posDef_singleton_controlCost {r : ℝ} (hr : 0 < r) :
    (!![r] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i; fin_cases j; rfl) ?_
  intro x hx
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_fin_one, star_trivial]
  nlinarith [mul_self_pos.mpr hx0]

/-- Discount-shifted continuous-time drift matrix `A - (ρ / 2) • I`. -/
@[expose] noncomputable def discountedOpenLoopMatrix (c γ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  openLoopMatrix c γ - (ρ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
theorem discountedOpenLoopMatrix_def (c γ ρ : ℝ) :
    discountedOpenLoopMatrix c γ ρ =
      openLoopMatrix c γ - (ρ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

private noncomputable def careAuxP00 (c q r ρ u : ℝ) : ℝ :=
  (Real.sqrt (ρ ^ 2 * r ^ 2 + 4 * r * (q - 2 * c * u)) - ρ * r) / 2

private noncomputable def careAuxP11 (γ r ρ u : ℝ) : ℝ :=
  u * (2 - u / r) / (2 * γ + ρ)

private lemma posDef_fin2_of_pos_det {p00 u p11 : ℝ} (hp00 : 0 < p00)
    (hdet : 0 < p00 * p11 - u ^ 2) :
    (!![p00, u; u, p11] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) ?_
  intro x hx
  have hquad : x ⬝ᵥ ((!![p00, u; u, p11] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) =
      p00 * x 0 ^ 2 + 2 * u * x 0 * x 1 + p11 * x 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  have hid : p00 * (p00 * x 0 ^ 2 + 2 * u * x 0 * x 1 + p11 * x 1 ^ 2) =
      (p00 * x 0 + u * x 1) ^ 2 + (p00 * p11 - u ^ 2) * x 1 ^ 2 := by ring
  have hprod : 0 < p00 * (x ⬝ᵥ ((!![p00, u; u, p11] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x)) := by
    rw [hquad, hid]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i <;> assumption)
      have h1 : 0 < (p00 * x 0 + u * x 1) ^ 2 := by
        rw [hx1, mul_zero, add_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hp00) hx0)
      have h2 : (p00 * p11 - u ^ 2) * x 1 ^ 2 = 0 := by rw [hx1]; ring
      linarith
    · have h1 : 0 ≤ (p00 * x 0 + u * x 1) ^ 2 := sq_nonneg _
      have h2 : 0 < (p00 * p11 - u ^ 2) * x 1 ^ 2 := mul_pos hdet (sq_pos_of_ne_zero hx1)
      linarith
  exact pos_of_mul_pos_right hprod (le_of_lt hp00)

/-- **Existence of a positive-definite stabilizing CARE solution** for the `ρ`-discounted LQR
problem on `(A - (ρ/2)I, B, !![r], !![q, 0; 0, 0])`. -/
theorem exists_isStabilizingCARE_discounted {c γ q r ρ : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hq : 0 < q) (hr : 0 < r) (hρ : 0 ≤ ρ) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      P.PosDef ∧
      P.IsSymm ∧
      (discountedOpenLoopMatrix c γ ρ)ᵀ * P + P * discountedOpenLoopMatrix c γ ρ -
        P * controlMatrix * (!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P +
        stateCostMatrix q = 0 ∧
      ∀ μ : ℂ,
        μ ∈ spectrum ℂ
          ((discountedOpenLoopMatrix c γ ρ -
            controlMatrix * (!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P).map
              (algebraMap ℝ ℂ)) →
        μ.re < 0 := by
  set m : ℝ := min r (q / (2 * c))
  have hm_pos : 0 < m := lt_min hr (div_pos hq (by positivity))
  let φ : ℝ → ℝ := fun u ↦
    careAuxP00 c q r ρ u * (1 - u / r) - (γ + ρ) * u - c * careAuxP11 γ r ρ u
  have hφ_cont : Continuous φ := by
    have hp00_cont : Continuous (careAuxP00 c q r ρ) :=
      Continuous.div_const (Continuous.sub (Real.continuous_sqrt.comp
        (continuous_const.add (continuous_const.mul (continuous_const.sub
          (continuous_const.mul continuous_id))))) continuous_const) _
    have hp11_cont : Continuous (careAuxP11 γ r ρ) :=
      (continuous_id.mul (continuous_const.sub (continuous_id.div_const r))).div_const _
    exact ((hp00_cont.mul (continuous_const.sub (continuous_id.div_const r))).sub
      (continuous_const.mul continuous_id)).sub (continuous_const.mul hp11_cont)
  have hφ_0 : 0 < φ 0 := by
    have hsqrt_gt : ρ * r < Real.sqrt (ρ ^ 2 * r ^ 2 + 4 * r * q) := by
      rw [Real.lt_sqrt (mul_nonneg hρ (le_of_lt hr))]; nlinarith [mul_pos hr hq]
    have hp00_0 : 0 < careAuxP00 c q r ρ 0 := by
      dsimp [careAuxP00]; rw [show q - 2 * c * 0 = q by ring]; linarith
    have hφ0_eq : φ 0 = careAuxP00 c q r ρ 0 := by simp [φ, careAuxP11]
    linarith
  have hφ_m : φ m < 0 := by
    have hm_le_r : m ≤ r := min_le_left _ _
    have hterm1 : careAuxP00 c q r ρ m * (1 - m / r) = 0 := by
      rcases le_total r (q / (2 * c)) with hrm | hmq
      · have hm_eq : m = r := min_eq_left hrm
        rw [hm_eq, div_self (ne_of_gt hr), sub_self, mul_zero]
      · have hm_eq : m = q / (2 * c) := min_eq_right hmq
        have hq0 : q - 2 * c * m = 0 := by rw [hm_eq]; field_simp; ring
        have hp00_0 : careAuxP00 c q r ρ m = 0 := by
          dsimp [careAuxP00]; rw [hq0, mul_zero, add_zero]
          rw [show ρ ^ 2 * r ^ 2 = (ρ * r) ^ 2 by ring,
            Real.sqrt_sq (mul_nonneg hρ (le_of_lt hr)), sub_self, zero_div]
        rw [hp00_0, zero_mul]
    have hp11_nonneg : 0 ≤ careAuxP11 γ r ρ m := by
      dsimp [careAuxP11]
      have h2m : 0 ≤ 2 - m / r := by linarith [(div_le_one hr).mpr hm_le_r]
      positivity
    dsimp [φ]; rw [hterm1]
    linarith [mul_pos (by linarith : 0 < γ + ρ) hm_pos, mul_nonneg (le_of_lt hc) hp11_nonneg]
  obtain ⟨u, hu_mem, hu_eq⟩ :=
    intermediate_value_Ioo' (le_of_lt hm_pos) hφ_cont.continuousOn ⟨hφ_m, hφ_0⟩
  have hu_pos : 0 < u := hu_mem.1
  have hu_lt_r : u < r := lt_of_lt_of_le hu_mem.2 (min_le_left _ _)
  have hu_lt_q : u < q / (2 * c) := lt_of_lt_of_le hu_mem.2 (min_le_right _ _)
  set p00 := careAuxP00 c q r ρ u
  set p11 := careAuxP11 γ r ρ u
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![p00, u; u, p11]
  have hq_pos : 0 < q - 2 * c * u := by
    linarith [(lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * c)).mp hu_lt_q]
  have hp00_pos : 0 < p00 := by
    have hsqrt_gt : ρ * r < Real.sqrt (ρ ^ 2 * r ^ 2 + 4 * r * (q - 2 * c * u)) := by
      rw [Real.lt_sqrt (mul_nonneg hρ (le_of_lt hr))]; nlinarith [mul_pos hr hq_pos]
    dsimp [p00, careAuxP00]; linarith
  have hp00_sq : p00 ^ 2 = r * (q - 2 * c * u) - ρ * r * p00 := by
    have h2 : 2 * p00 + ρ * r = Real.sqrt (ρ ^ 2 * r ^ 2 + 4 * r * (q - 2 * c * u)) := by
      dsimp [p00, careAuxP00]; ring
    have hsq := congr_arg (fun x : ℝ ↦ x ^ 2) h2
    rw [Real.sq_sqrt (by positivity)] at hsq; nlinarith
  have h1sub_pos : 0 < 1 - u / r := sub_pos.mpr ((div_lt_one hr).mpr hu_lt_r)
  have h2sub_pos : 0 < 2 - u / r := by linarith
  have hp11_pos : 0 < p11 := by dsimp [p11, careAuxP11]; positivity
  have hp00_mul : p00 * (1 - u / r) = (γ + ρ) * u + c * p11 := by
    dsimp [φ, p00, p11] at hu_eq; linarith
  have hden_pos : 0 < 2 * γ + ρ := by positivity
  have hp11_mul : (2 * γ + ρ) * p11 = u * (2 - u / r) := by
    dsimp [p11, careAuxP11]; field_simp
  have hdet_pos : 0 < p00 * p11 - u ^ 2 := by
    have h1 : (γ + ρ) * u < p00 * (1 - u / r) := by linarith [mul_pos hc hp11_pos]
    have h2 : (γ + ρ) * u * (u * (2 - u / r)) <
        (p00 * (1 - u / r)) * ((2 * γ + ρ) * p11) := by
      rw [← hp11_mul]; exact mul_lt_mul_of_pos_right h1 (mul_pos hden_pos hp11_pos)
    have h3 : (2 * γ + ρ) * (1 - u / r) * u ^ 2 < (γ + ρ) * u * (u * (2 - u / r)) := by
      have hcmp : (2 * γ + ρ) * (1 - u / r) < (γ + ρ) * (2 - u / r) := by
        nlinarith [div_pos hu_pos hr]
      calc (2 * γ + ρ) * (1 - u / r) * u ^ 2 < (γ + ρ) * (2 - u / r) * u ^ 2 :=
            mul_lt_mul_of_pos_right hcmp (sq_pos_of_ne_zero (ne_of_gt hu_pos))
        _ = (γ + ρ) * u * (u * (2 - u / r)) := by ring
    have hlt := lt_of_mul_lt_mul_left (by linarith :
      (2 * γ + ρ) * (1 - u / r) * u ^ 2 < (2 * γ + ρ) * (1 - u / r) * (p00 * p11))
      (le_of_lt (mul_pos hden_pos h1sub_pos))
    linarith
  have hPpos : P.PosDef := posDef_fin2_of_pos_det hp00_pos hdet_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hinv00 : (!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ 0 0 = r⁻¹ := by
    have hmul : (!![r] : Matrix (Fin 1) (Fin 1) ℝ) * !![r⁻¹] = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, hr_ne]
    rw [Matrix.inv_eq_right_inv hmul]; rfl
  have hres0 :
      (discountedOpenLoopMatrix c γ ρ)ᵀ * P + P * discountedOpenLoopMatrix c γ ρ -
        P * controlMatrix * (!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P +
        stateCostMatrix q = 0 := by
    rw [← Matrix.ext_iff]
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
      simp only [discountedOpenLoopMatrix_def, openLoopMatrix_apply,
        controlMatrix_apply, stateCostMatrix_apply, P, Matrix.sub_apply, Matrix.add_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        ite_true, ite_false, Fin.zero_ne_one, one_ne_zero] <;>
      rw [hinv00]
    · have hsq' : p00 * (r⁻¹ * p00) = q - 2 * c * u - ρ * p00 := by
        have h := congr_arg (fun x : ℝ ↦ x * r⁻¹) hp00_sq; field_simp at h ⊢; linarith
      linarith
    · have h01' : p00 - p00 * (r⁻¹ * u) = (γ + ρ) * u + c * p11 := by
        field_simp at hp00_mul ⊢; linarith
      linarith
    · have h01' : p00 - u * (r⁻¹ * p00) = (γ + ρ) * u + c * p11 := by
        field_simp at hp00_mul ⊢; linarith
      linarith
    · have h11' : (2 * γ + ρ) * p11 = 2 * u - u * (r⁻¹ * u) := by
        field_simp at hp11_mul ⊢; linarith
      linarith
  have hhurw :
      ∀ μ : ℂ,
        μ ∈ spectrum ℂ
          ((discountedOpenLoopMatrix c γ ρ -
            controlMatrix * (!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P).map
              (algebraMap ℝ ℂ)) →
        μ.re < 0 := by
    have hpos_p00r : 0 < r⁻¹ * p00 := mul_pos (inv_pos.mpr hr) hp00_pos
    have hpos_1sub : 0 < 1 - r⁻¹ * u := by rw [show r⁻¹ * u = u / r by ring]; linarith
    refine re_neg_of_mem_spectrum_fin_two ?_ ?_
    · rw [Matrix.trace_fin_two]
      simp only [discountedOpenLoopMatrix_def, openLoopMatrix_apply, controlMatrix_apply, P,
        Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        ite_true, mul_one, one_mul, zero_mul, mul_zero, add_zero, sub_zero, zero_sub]
      rw [hinv00]
      linarith
    · rw [Matrix.det_fin_two]
      simp only [discountedOpenLoopMatrix_def, openLoopMatrix_apply, controlMatrix_apply, P,
        Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        ite_true, ite_false, Fin.zero_ne_one, one_ne_zero, mul_one, one_mul, zero_mul,
        mul_zero, add_zero, sub_zero, zero_sub]
      rw [hinv00]
      nlinarith
  exact ⟨P, hPpos, hPpos.isHermitian, hres0, hhurw⟩

/-- **Existence of a positive-definite stabilizing CARE solution** (`ρ = 0`). -/
theorem exists_isStabilizingCARE {c γ q r : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hq : 0 < q) (hr : 0 < r) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      P.PosDef ∧
      P.IsSymm ∧
      (openLoopMatrix c γ)ᵀ * P + P * openLoopMatrix c γ -
        P * controlMatrix * (!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P +
        stateCostMatrix q = 0 ∧
      ∀ μ : ℂ,
        μ ∈ spectrum ℂ
          ((openLoopMatrix c γ -
            controlMatrix * (!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P).map
              (algebraMap ℝ ℂ)) →
        μ.re < 0 := by
  obtain ⟨P, hPpos, hPsymm, hcare, hhurw⟩ :=
    exists_isStabilizingCARE_discounted hc hγ hq hr (le_refl (0 : ℝ))
  have hA : discountedOpenLoopMatrix c γ 0 = openLoopMatrix c γ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [discountedOpenLoopMatrix_def]
  rw [hA] at hcare hhurw
  exact ⟨P, hPpos, hPsymm, hcare, hhurw⟩

/-- **Finite-horizon continuous-time LQR completion-of-squares bridge**. -/
theorem lqr_care_stageCost_identity {c γ q r : ℝ} (hr : 0 < r)
    {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hPsymm : P.IsSymm)
    (hcare : (openLoopMatrix c γ)ᵀ * P + P * openLoopMatrix c γ -
      P * controlMatrix * (!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P +
      stateCostMatrix q = 0)
    {x : ℝ → Fin 2 → ℝ} {u : ℝ → Fin 1 → ℝ} {T : ℝ}
    (hx : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt x (openLoopMatrix c γ *ᵥ x t + controlMatrix *ᵥ u t) t)
    (hint_stage : IntervalIntegrable
      (fun t ↦ x t ⬝ᵥ (stateCostMatrix q *ᵥ x t) +
        u t ⬝ᵥ ((!![r] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u t))
      volume 0 T)
    (hint_res : IntervalIntegrable
      (fun t ↦
        (u t + ((!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P) *ᵥ x t) ⬝ᵥ
          ((!![r] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
            (u t + ((!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P) *ᵥ x t)))
      volume 0 T) :
    (∫ t in (0 : ℝ)..T,
        (x t ⬝ᵥ (stateCostMatrix q *ᵥ x t) +
          u t ⬝ᵥ ((!![r] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u t))) =
      x 0 ⬝ᵥ (P *ᵥ x 0) - x T ⬝ᵥ (P *ᵥ x T) +
        ∫ t in (0 : ℝ)..T,
          (u t + ((!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P) *ᵥ x t) ⬝ᵥ
            ((!![r] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
              (u t + ((!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P) *ᵥ x t)) := by
  let A := openLoopMatrix c γ
  let B := controlMatrix
  let R : Matrix (Fin 1) (Fin 1) ℝ := !![r]
  let Q := stateCostMatrix q
  let K : Matrix (Fin 1) (Fin 2) ℝ := R⁻¹ * Bᵀ * P
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hRinv : R⁻¹ = !![r⁻¹] := by
    have hmul : R * !![r⁻¹] = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [R, Matrix.mul_apply, hr_ne]
    exact Matrix.inv_eq_right_inv hmul
  have hR_mul_Rinv : R * R⁻¹ = 1 := by
    rw [hRinv]; ext i j; fin_cases i; fin_cases j; simp [R, Matrix.mul_apply, hr_ne]
  have hRsymm : Rᵀ = R := by ext i j; fin_cases i; fin_cases j; rfl
  have hRinvsymm : (R⁻¹)ᵀ = R⁻¹ := by rw [hRinv]; ext i j; fin_cases i; fin_cases j; rfl
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ x s ⬝ᵥ (P *ᵥ x s))
        ((u t + K *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + K *ᵥ x t)) -
          (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) t := fun t ht ↦ by
    have hxt := hx t ht
    have hcoord : ∀ i : Fin 2, HasDerivAt (fun s ↦ x s i) ((A *ᵥ x t + B *ᵥ u t) i) t :=
      hasDerivAt_pi.mp hxt
    have hfun : (fun s ↦ x s ⬝ᵥ (P *ᵥ x s)) = fun s ↦
        x s 0 * (P 0 0 * x s 0 + P 0 1 * x s 1) +
        x s 1 * (P 1 0 * x s 0 + P 1 1 * x s 1) := by
      ext s; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hV : HasDerivAt (fun s ↦ x s ⬝ᵥ (P *ᵥ x s))
        ((A *ᵥ x t + B *ᵥ u t) ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ u t))) t := by
      rw [hfun]
      have h0 : HasDerivAt (fun s ↦ P 0 0 * x s 0 + P 0 1 * x s 1)
          (P 0 0 * (A *ᵥ x t + B *ᵥ u t) 0 + P 0 1 * (A *ᵥ x t + B *ᵥ u t) 1) t :=
        ((hcoord 0).const_mul (P 0 0)).add ((hcoord 1).const_mul (P 0 1))
      have h1 : HasDerivAt (fun s ↦ P 1 0 * x s 0 + P 1 1 * x s 1)
          (P 1 0 * (A *ᵥ x t + B *ᵥ u t) 0 + P 1 1 * (A *ᵥ x t + B *ᵥ u t) 1) t :=
        ((hcoord 0).const_mul (P 1 0)).add ((hcoord 1).const_mul (P 1 1))
      refine (((hcoord 0).mul h0).add ((hcoord 1).mul h1)).congr_deriv ?_
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    refine hV.congr_deriv ?_
    have h1 : (A *ᵥ x t) ⬝ᵥ (P *ᵥ x t) = x t ⬝ᵥ ((Aᵀ * P) *ᵥ x t) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, dotProduct_comm]
    have h2 : x t ⬝ᵥ (P *ᵥ (A *ᵥ x t)) = x t ⬝ᵥ ((P * A) *ᵥ x t) := by
      rw [Matrix.mulVec_mulVec]
    have h3 : (B *ᵥ u t) ⬝ᵥ (P *ᵥ x t) = u t ⬝ᵥ ((Bᵀ * P) *ᵥ x t) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, dotProduct_comm]
    have h4 : x t ⬝ᵥ (P *ᵥ (B *ᵥ u t)) = u t ⬝ᵥ ((Bᵀ * P) *ᵥ x t) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsymm.eq,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
    have h5 : (K *ᵥ x t) ⬝ᵥ (R *ᵥ u t) = u t ⬝ᵥ ((Bᵀ * P) *ᵥ x t) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRsymm, Matrix.mulVec_mulVec,
        show R * K = Bᵀ * P by
          simp only [K, ← Matrix.mul_assoc, hR_mul_Rinv, Matrix.one_mul],
        dotProduct_comm]
    have h6 : u t ⬝ᵥ (R *ᵥ (K *ᵥ x t)) = u t ⬝ᵥ ((Bᵀ * P) *ᵥ x t) := by
      rw [Matrix.mulVec_mulVec, show R * K = Bᵀ * P by
        simp only [K, ← Matrix.mul_assoc, hR_mul_Rinv, Matrix.one_mul]]
    have h7 : (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t)) =
        x t ⬝ᵥ ((P * B * R⁻¹ * Bᵀ * P) *ᵥ x t) := by
      have hKT : Kᵀ = P * B * R⁻¹ := by
        simp only [K, Matrix.transpose_mul, hPsymm.eq, Matrix.transpose_transpose, hRinvsymm,
          Matrix.mul_assoc]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        show Kᵀ * R * K = P * B * R⁻¹ * Bᵀ * P by
          rw [Matrix.mul_assoc, hKT, show R * K = Bᵀ * P by
            simp only [K, ← Matrix.mul_assoc, hR_mul_Rinv, Matrix.one_mul]]
          simp only [Matrix.mul_assoc],
        dotProduct_comm]
    have hcare_val : x t ⬝ᵥ ((Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q) *ᵥ x t) = 0 := by
      rw [hcare, Matrix.zero_mulVec, dotProduct_zero]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add, dotProduct_add,
      dotProduct_sub, add_dotProduct] at hcare_val ⊢
    linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_res.sub hint_stage)
  rw [intervalIntegral.integral_sub hint_res hint_stage] at hftc
  linarith

private lemma exists_complex_sq_eq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  let r : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
  have hre_le : |z.re| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.im])
  have hadd_nonneg : 0 ≤ (r + z.re) / 2 := by linarith [neg_abs_le z.re]
  have hsub_nonneg : 0 ≤ (r - z.re) / 2 := by linarith [le_abs_self z.re]
  let a : ℝ := Real.sqrt ((r + z.re) / 2)
  let b : ℝ := Real.sqrt ((r - z.re) / 2)
  have ha_sq : a ^ 2 = (r + z.re) / 2 := Real.sq_sqrt hadd_nonneg
  have hb_sq : b ^ 2 = (r - z.re) / 2 := Real.sq_sqrt hsub_nonneg
  have hab : 2 * (a * b) = |z.im| := by
    have hmul : a * b = Real.sqrt ((z.im / 2) ^ 2) := by
      dsimp [a, b]
      rw [← Real.sqrt_mul hadd_nonneg]
      congr 1
      nlinarith
    rw [hmul, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  refine ⟨⟨a, if 0 ≤ z.im then b else -b⟩, ?_⟩
  apply Complex.ext
  · simp only [sq, Complex.mul_re]
    split_ifs <;> nlinarith
  · simp only [sq, Complex.mul_im]
    split_ifs with h
    · rw [abs_of_nonneg h] at hab; linarith
    · rw [abs_of_neg (not_le.mp h)] at hab; linarith

/-- **Uniqueness of the stabilizing CARE solution** when `r > 0`. -/
theorem isStabilizingCARE_unique {c γ q r : ℝ} (hr : 0 < r)
    {P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : P₁.IsSymm ∧
      (openLoopMatrix c γ)ᵀ * P₁ + P₁ * openLoopMatrix c γ -
        P₁ * controlMatrix * (!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P₁ +
        stateCostMatrix q = 0 ∧
      ∀ μ : ℂ,
        μ ∈ spectrum ℂ
          ((openLoopMatrix c γ -
            controlMatrix * (!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P₁).map
              (algebraMap ℝ ℂ)) →
        μ.re < 0)
    (h₂ : P₂.IsSymm ∧
      (openLoopMatrix c γ)ᵀ * P₂ + P₂ * openLoopMatrix c γ -
        P₂ * controlMatrix * (!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P₂ +
        stateCostMatrix q = 0 ∧
      ∀ μ : ℂ,
        μ ∈ spectrum ℂ
          ((openLoopMatrix c γ -
            controlMatrix * (!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P₂).map
              (algebraMap ℝ ℂ)) →
        μ.re < 0) :
    P₁ = P₂ := by
  let A := openLoopMatrix c γ
  let B := controlMatrix
  let R : Matrix (Fin 1) (Fin 1) ℝ := !![r]
  let Q := stateCostMatrix q
  let A₁ := A - B * R⁻¹ * Bᵀ * P₁
  let A₂ := A - B * R⁻¹ * Bᵀ * P₂
  let D := P₁ - P₂
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hRinv : R⁻¹ = !![r⁻¹] := by
    have hmul : R * !![r⁻¹] = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [R, Matrix.mul_apply, hr_ne]
    exact Matrix.inv_eq_right_inv hmul
  have hRinvsymm : (R⁻¹)ᵀ = R⁻¹ := by rw [hRinv]; ext i j; fin_cases i; fin_cases j; rfl
  have hA₁T : A₁ᵀ = Aᵀ - P₁ * B * R⁻¹ * Bᵀ := by
    simp only [A₁, Matrix.transpose_sub, Matrix.transpose_mul, h₁.1.eq, hRinvsymm,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  have hsylv : A₁ᵀ * D + D * A₂ = 0 := by
    let G : Matrix (Fin 2) (Fin 2) ℝ := B * R⁻¹ * Bᵀ
    have hsub := congr_arg₂ (· - ·) h₁.2.1 h₂.2.1
    simp only [sub_self] at hsub
    have hA₁T' : A₁ᵀ = Aᵀ - P₁ * G := by rw [hA₁T]; simp only [G, Matrix.mul_assoc]
    have hA₂' : A₂ = A - G * P₂ := by simp only [A₂, G, Matrix.mul_assoc]
    have hsub' : (Aᵀ * P₁ + P₁ * A - P₁ * G * P₁ + Q) -
        (Aᵀ * P₂ + P₂ * A - P₂ * G * P₂ + Q) = 0 := by
      simpa only [G, Matrix.mul_assoc] using hsub
    calc
      A₁ᵀ * D + D * A₂
        = (Aᵀ - P₁ * G) * (P₁ - P₂) + (P₁ - P₂) * (A - G * P₂) := by rw [hA₁T', hA₂']
      _ = (Aᵀ * P₁ + P₁ * A - P₁ * G * P₁ + Q) -
            (Aᵀ * P₂ + P₂ * A - P₂ * G * P₂ + Q) := by noncomm_ring
      _ = 0 := hsub'
  let M₁ : Matrix (Fin 2) (Fin 2) ℂ := A₁ᵀ.map (algebraMap ℝ ℂ)
  let M₂ : Matrix (Fin 2) (Fin 2) ℂ := A₂.map (algebraMap ℝ ℂ)
  let Dc : Matrix (Fin 2) (Fin 2) ℂ := D.map (algebraMap ℝ ℂ)
  have hsylv_c : Dc * M₂ = -M₁ * Dc := by
    have hmap : M₁ * Dc + Dc * M₂ = 0 := by
      have h0 := congr_arg (RingHom.mapMatrix (algebraMap ℝ ℂ)) hsylv
      simpa only [map_add, map_mul, map_zero, RingHom.mapMatrix_apply, M₁, M₂, Dc] using h0
    rw [Matrix.neg_mul]
    exact eq_neg_of_add_eq_zero_right hmap
  obtain ⟨w, hw⟩ := exists_complex_sq_eq ((A₂.trace : ℂ) ^ 2 - 4 * (A₂.det : ℂ))
  let ν₁ : ℂ := ((A₂.trace : ℂ) + w) / 2
  let ν₂ : ℂ := ((A₂.trace : ℂ) - w) / 2
  have hsum : ν₁ + ν₂ = (A₂.trace : ℂ) := by dsimp [ν₁, ν₂]; ring
  have hprod : ν₁ * ν₂ = (A₂.det : ℂ) := by
    dsimp [ν₁, ν₂]
    linear_combination -hw / 4
  have hmem_spec : ∀ ν : ℂ, ν ^ 2 - (A₂.trace : ℂ) * ν + (A₂.det : ℂ) = 0 →
      ν ∈ spectrum ℂ M₂ := fun ν hν ↦ by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    rw [Matrix.det_fin_two]
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hν
    simp only [M₂, Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.map_apply, Complex.coe_algebraMap, smul_eq_mul,
      Fin.isValue, ite_true, ite_false, Fin.zero_ne_one, one_ne_zero]
    push_cast at hν
    linear_combination hν
  have hν₁_re : ν₁.re < 0 := h₂.2.2 ν₁ (hmem_spec ν₁ (by rw [← hsum, ← hprod]; ring))
  have hν₂_re : ν₂.re < 0 := h₂.2.2 ν₂ (hmem_spec ν₂ (by rw [← hsum, ← hprod]; ring))
  have hCH_poly : M₂ * M₂ - (A₂.trace : ℂ) • M₂ +
      (A₂.det : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    ext i j
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    fin_cases i <;> fin_cases j <;>
    · simp only [M₂, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.map_apply, Matrix.zero_apply, Complex.coe_algebraMap,
        Fin.sum_univ_two, Fin.isValue, smul_eq_mul]
      push_cast
      ring
  have hCH : (M₂ - ν₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (M₂ - ν₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    calc
      (M₂ - ν₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (M₂ - ν₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        = M₂ * M₂ - (ν₁ + ν₂) • M₂ + (ν₁ * ν₂) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one, add_smul, smul_sub, ← mul_smul, mul_comm ν₂ ν₁]
            abel
      _ = M₂ * M₂ - (A₂.trace : ℂ) • M₂ + (A₂.det : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [hsum, hprod]
      _ = 0 := hCH_poly
  have hshift : ∀ ν : ℂ, Dc * (M₂ - ν • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      -(M₁ + ν • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Dc := fun ν ↦ by
    calc
      Dc * (M₂ - ν • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        = Dc * M₂ - ν • Dc := by rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      _ = -M₁ * Dc - ν • Dc := by rw [hsylv_c]
      _ = -(M₁ + ν • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Dc := by
          rw [neg_add, Matrix.add_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul,
            Matrix.one_mul, sub_eq_add_neg]
  have hprod_zero :
      (M₁ + ν₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (M₁ + ν₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Dc = 0 := by
    have h0 : Dc * ((M₂ - ν₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (M₂ - ν₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ))) = 0 := by rw [hCH, Matrix.mul_zero]
    rw [← Matrix.mul_assoc, hshift ν₁, Matrix.mul_assoc, hshift ν₂] at h0
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg] at h0
    simpa only [Matrix.mul_assoc] using h0
  have hisUnit : ∀ ν : ℂ, ν.re < 0 → IsUnit (M₁ + ν • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    intro ν hν
    by_contra hnu
    have hdet0 : (M₁ + ν • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnu
      exact hnu
    have hneg_det : ((-ν) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A₁.map (algebraMap ℝ ℂ)).det = 0 := by
      have hT : (M₁ + ν • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᵀ =
          -((-ν) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A₁.map (algebraMap ℝ ℂ)) := by
        ext i j
        by_cases hij : i = j <;> simp [M₁, Matrix.transpose_apply, hij, eq_comm]
      have hdetT : (-((-ν) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A₁.map (algebraMap ℝ ℂ))).det =
        0 := by
        rw [← hT, Matrix.det_transpose, hdet0]
      rw [Matrix.det_neg, Fintype.card_fin] at hdetT
      simpa using hdetT
    have hspec : -ν ∈ spectrum ℂ (A₁.map (algebraMap ℝ ℂ)) := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        Algebra.algebraMap_eq_smul_one]
      exact hneg_det
    have hre := h₁.2.2 (-ν) hspec
    simp only [Complex.neg_re] at hre
    linarith
  have hu1 := hisUnit ν₁ hν₁_re
  have hu2 := hisUnit ν₂ hν₂_re
  have hDc0 : Dc = 0 := by
    have h1 : (M₁ + ν₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Dc = 0 := by
      rw [Matrix.mul_assoc] at hprod_zero
      exact (hu1.mul_right_eq_zero).mp hprod_zero
    exact (hu2.mul_right_eq_zero).mp h1
  have hD0 : D = 0 := by
    ext i j
    have hij := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) hDc0
    simp only [Dc, Matrix.map_apply, Matrix.zero_apply, Complex.coe_algebraMap] at hij
    exact Complex.ofReal_injective (by simpa using hij)
  exact sub_eq_zero.mp hD0

/-- **Unconditional non-vacuity witness on `defaultModel`**:
Inhabits Hurwitz stability, positive-semidefinite continuous Lyapunov covariance `S`,
positive-semidefinite discrete ZOH noise covariance `Σ_d(h)`, and positive-definite stabilizing
CARE solutions for both `ρ`-discounted (`ρ = 1 / 20`) and undiscounted LQR on `defaultModel`. -/
theorem nonvacuity_coupledContinuousAndZOH_defaultModel :
    let m := defaultModel
    let S := continuousStationaryCov m.c m.γ m.Θ 1 m.se
    IsPositiveModel m ∧
      (∀ μ : ℂ, μ ∈ spectrum ℂ ((coupledClosedLoopMatrix m.c m.γ 1).map (algebraMap ℝ ℂ)) →
        μ.re < 0) ∧
      coupledClosedLoopMatrix m.c m.γ 1 * S +
          S * (coupledClosedLoopMatrix m.c m.γ 1)ᵀ +
          !![m.se, 0; 0, matchedNoiseVar m.Θ m.γ m.c] = 0 ∧
      S.PosSemidef ∧
      0 < S 0 0 ∧ 0 < S 1 1 ∧
      (zohNoiseCov m.Θ m.γ m.c m.h).PosSemidef ∧
      (∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        P.PosDef ∧
        P.IsSymm ∧
        (discountedOpenLoopMatrix m.c m.γ m.ρ)ᵀ * P + P * discountedOpenLoopMatrix m.c m.γ m.ρ -
          P * controlMatrix * (!![m.r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P +
          stateCostMatrix m.q = 0 ∧
        ∀ μ : ℂ,
          μ ∈ spectrum ℂ
            ((discountedOpenLoopMatrix m.c m.γ m.ρ -
              controlMatrix * (!![m.r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P).map
                (algebraMap ℝ ℂ)) →
          μ.re < 0) ∧
      (∃ P₀ : Matrix (Fin 2) (Fin 2) ℝ,
        P₀.PosDef ∧
        P₀.IsSymm ∧
        (openLoopMatrix m.c m.γ)ᵀ * P₀ + P₀ * openLoopMatrix m.c m.γ -
          P₀ * controlMatrix * (!![m.r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P₀ +
          stateCostMatrix m.q = 0 ∧
        ∀ μ : ℂ,
          μ ∈ spectrum ℂ
            ((openLoopMatrix m.c m.γ -
              controlMatrix * (!![m.r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * controlMatrixᵀ * P₀).map
                (algebraMap ℝ ℂ)) →
          μ.re < 0) := by
  have hm := isPositiveModel_defaultModel
  have hden : (1 + defaultModel.γ) * (1 * defaultModel.γ + defaultModel.c) ≠ 0 := by
    have hγ := hm.γ_pos
    have hc := hm.c_pos
    positivity
  exact ⟨hm,
    isHurwitzStable_coupledClosedLoopMatrix hm.c_pos hm.γ_pos zero_lt_one,
    continuous_time_stationary_lyapunov_exact (Θ := defaultModel.Θ) (ν := defaultModel.se) hden,
    posSemidef_continuousStationaryCov hm.c_pos hm.γ_pos zero_lt_one
      (le_of_lt hm.Θ_pos) hm.se_nonneg,
    (continuousStationaryCov_pos hm.c_pos hm.γ_pos hm.Θ_pos zero_lt_one hm.se_nonneg).1,
    (continuousStationaryCov_pos hm.c_pos hm.γ_pos hm.Θ_pos zero_lt_one hm.se_nonneg).2,
    posSemidef_zohNoiseCov defaultModel.Θ defaultModel.γ defaultModel.c (le_of_lt hm.h_pos),
    exists_isStabilizingCARE_discounted hm.c_pos hm.γ_pos hm.q_pos hm.r_pos (le_of_lt hm.ρ_pos),
    exists_isStabilizingCARE hm.c_pos hm.γ_pos hm.q_pos hm.r_pos⟩

end CoupledContinuousAndZOH

end Papers.arxiv_2608_07228

end
