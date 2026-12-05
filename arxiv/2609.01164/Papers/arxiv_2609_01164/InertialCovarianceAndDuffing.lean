module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Ditlevsen, Peter Ditlevsen, "Early
   Warning Signals Can Vanish or Amplify: Dimensionality in Complex Systems", arXiv:2609.01164,
   https://arxiv.org/abs/2609.01164. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.Cusp
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2609_01164.InertialMatrixExp

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Second-Order Langevin Covariance, Autocorrelation Limits, and Duffing Potential

Formalization of Section 3 Part II of Susanne Ditlevsen and Peter Ditlevsen, *Early Warning Signals
Can Vanish or Amplify: Dimensionality in Complex Systems* (`arXiv:2609.01164v1`,
`main.tex` lines 448–534), proved under standard Lean axioms.

## Main declarations

* **Covariance & Itô SDE**: `inertialFiniteCov`, `inertialStationaryCov`,
  `inertialStationaryCov_isSymm`, `inertialStationaryCov_posDef`, `inertialDriftMat_lyapunov`,
  `inertialDriftMat_lyapunov_unique`, `inertialFiniteCov_complex_of_vieta`,
  `inertialFiniteCov_complex`, `tendsto_inertialFiniteCov`, `inertialLinearSDE_vecCrossMoment`.
* **Variance scaling & autocorrelation limits**: `inertialPosVar`, `inertialVelVar`,
  `tendsto_inertialPosVar_nhdsWithin_zero`, `oneDPosVar_eq_eta_mul_inertialPosVar`,
  `inertialAutoCov`, `inertialAutoCov_mul_inv_eq_exp`,
  `tendsto_inertialPosAutocorr_nhdsWithin_zero`, `tendsto_inertialVelAutocorr_nhdsWithin_zero`,
  `exp_lt_inertialPosAutocorr_of_overdamped`.
* **Kramers–Duffing double-well potential**: `duffingPotential`, `duffingDrift`,
  `duffingCritLam`, `duffingAngle`, `duffingRootPlus`, `duffingRootMid`, `duffingRootMinus`,
  `duffingDrift_eq_zero_of_abs_lt`, `duffingStiffnessPlus`,
  `duffingStiffnessPlus_pos_and_stability`, `tendsto_duffingRoots_and_stiffness_at_crit`,
  `duffingPosVar2D`, `tendsto_duffingPosVar2D_atTop`, `duffing_matched_1D_2D_variance`.

## Source correspondence

* `main.tex` lines 448–462, 476–484: finite-horizon covariance
  $\Omega_\Delta$ and stationary covariance $\Omega(\lambda)$ as $\Delta \to \infty$.
* `main.tex` lines 485–517: 1D/2D stationary variance comparison and lag-$\Delta$ autocorrelation
  asymptotics for position and velocity.
* `main.tex` lines 518–534: Kramers–Duffing
  double-well potential, Vieta trigonometric equilibria, stability, coalescence at $\lambda_c$,
  and variance-matched 1D/2D comparison.

## Formalization Notes

* In `main.tex` line 486, $\mathrm{Var}(X_t^{[1D]}) = \frac{\sigma^2}{2\alpha(\lambda)}$ is equated
  to $\frac{1}{\eta}\mathrm{Var}(X_t^{[2D]})$ rather than $\eta\,\mathrm{Var}(X_t^{[2D]})$;
  `oneDPosVar_eq_eta_mul_inertialPosVar` proves the exact scaling.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_01164

open Filter MeasureTheory ProbabilityTheory Set Matrix TauCeti TauCeti.Probability
open scoped NNReal Topology Matrix

/-! ### 1. Finite-Horizon Covariance, Stationary Covariance, Lyapunov Equation, and SDE -/

section InertialCovariance

/-- Finite-horizon covariance integral
$\Omega_\Delta = \int_0^\Delta e^{(\Delta - s)A} \Sigma \Sigma^\top e^{(\Delta - s)A^\top}\,ds$. -/
def inertialFiniteCov (alpha eta sigma Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..Δ,
    (NormedSpace.exp ((Δ - s) • inertialDriftMat alpha eta) *
      (inertialNoiseVec sigma * (inertialNoiseVec sigma)ᵀ) *
      NormedSpace.exp ((Δ - s) • (inertialDriftMat alpha eta)ᵀ)) i j

theorem inertialFiniteCov_def (alpha eta sigma Δ : ℝ) : inertialFiniteCov alpha eta sigma Δ =
    Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..Δ,
      (NormedSpace.exp ((Δ - s) • inertialDriftMat alpha eta) *
        (inertialNoiseVec sigma * (inertialNoiseVec sigma)ᵀ) *
        NormedSpace.exp ((Δ - s) • (inertialDriftMat alpha eta)ᵀ)) i j := rfl

@[simp, grind =]
theorem inertialFiniteCov_apply (alpha eta sigma Δ : ℝ) (i j : Fin 2) :
    inertialFiniteCov alpha eta sigma Δ i j = ∫ s in (0 : ℝ)..Δ,
      (NormedSpace.exp ((Δ - s) • inertialDriftMat alpha eta) *
        (inertialNoiseVec sigma * (inertialNoiseVec sigma)ᵀ) *
        NormedSpace.exp ((Δ - s) • (inertialDriftMat alpha eta)ᵀ)) i j := rfl

/-- Stationary $2 \times 2$ covariance matrix
$\Omega(\alpha, \eta, \sigma) = \sigma^2 \mathrm{diag}(1/(2\eta\alpha), 1/(2\eta))$. -/
def inertialStationaryCov (alpha eta sigma : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (sigma ^ 2) • Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then 1 / (2 * eta * alpha)
    else if i = 1 ∧ j = 1 then 1 / (2 * eta)
    else 0

theorem inertialStationaryCov_def (alpha eta sigma : ℝ) :
    inertialStationaryCov alpha eta sigma =
      (sigma ^ 2) • Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then 1 / (2 * eta * alpha)
        else if i = 1 ∧ j = 1 then 1 / (2 * eta)
        else 0 := rfl

@[simp, grind =]
theorem inertialStationaryCov_apply (alpha eta sigma : ℝ) (i j : Fin 2) :
    inertialStationaryCov alpha eta sigma i j =
      sigma ^ 2 * if i = 0 ∧ j = 0 then 1 / (2 * eta * alpha)
        else if i = 1 ∧ j = 1 then 1 / (2 * eta)
        else 0 := rfl

private lemma inertialNoiseVec_mul_transpose_apply (sigma : ℝ) (i j : Fin 2) :
    (inertialNoiseVec sigma * (inertialNoiseVec sigma)ᵀ) i j =
      if i = 1 ∧ j = 1 then sigma ^ 2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, sq]

theorem inertialStationaryCov_isSymm (alpha eta sigma : ℝ) :
    (inertialStationaryCov alpha eta sigma).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem inertialStationaryCov_posDef {alpha eta sigma : ℝ}
    (halpha : 0 < alpha) (heta : 0 < eta) (hsigma : sigma ≠ 0) :
    (inertialStationaryCov alpha eta sigma).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr
    (inertialStationaryCov_isSymm alpha eta sigma), fun x hx ↦ ?_⟩
  have hc0 : 0 < sigma ^ 2 / (2 * eta * alpha) := by positivity
  have hc1 : 0 < sigma ^ 2 / (2 * eta) := by positivity
  have hquad : star x ⬝ᵥ (inertialStationaryCov alpha eta sigma *ᵥ x) =
      (sigma ^ 2 / (2 * eta * alpha)) * x 0 ^ 2 + (sigma ^ 2 / (2 * eta)) * x 1 ^ 2 := by
    simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, inertialStationaryCov_apply]
    ring
  rw [hquad]
  rcases eq_or_ne (x 0) 0 with hx0 | hx0
  · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
    rw [hx0, zero_pow two_ne_zero, mul_zero, zero_add]
    exact mul_pos hc1 (sq_pos_iff.mpr hx1)
  · have hpos0 : 0 < (sigma ^ 2 / (2 * eta * alpha)) * x 0 ^ 2 :=
      mul_pos hc0 (sq_pos_iff.mpr hx0)
    linarith [mul_nonneg hc1.le (sq_nonneg (x 1))]

/-- Continuous Lyapunov equation
$A(\alpha, \eta)\,\Omega(\alpha, \eta, \sigma) + \Omega(\alpha, \eta, \sigma)\,A(\alpha, \eta)^\top$
$+ \Sigma(\sigma)\Sigma(\sigma)^\top = 0$. -/
theorem inertialDriftMat_lyapunov {alpha eta : ℝ} (sigma : ℝ)
    (halpha : alpha ≠ 0) (heta : eta ≠ 0) :
    inertialDriftMat alpha eta * inertialStationaryCov alpha eta sigma +
      inertialStationaryCov alpha eta sigma * (inertialDriftMat alpha eta)ᵀ +
      inertialNoiseVec sigma * (inertialNoiseVec sigma)ᵀ = 0 := by
  ext i j; rw [Matrix.add_apply, Matrix.add_apply, inertialNoiseVec_mul_transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Uniqueness of the continuous Lyapunov solution for `0 < alpha` and `0 < eta`. -/
theorem inertialDriftMat_lyapunov_unique {alpha eta sigma : ℝ}
    (halpha : 0 < alpha) (heta : 0 < eta) {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : inertialDriftMat alpha eta * P + P * (inertialDriftMat alpha eta)ᵀ +
      inertialNoiseVec sigma * (inertialNoiseVec sigma)ᵀ = 0) :
    P = inertialStationaryCov alpha eta sigma := by
  have ha0 : alpha ≠ 0 := halpha.ne'; have he0 : eta ≠ 0 := heta.ne'
  have he (i j : Fin 2) : (inertialDriftMat alpha eta * P + P * (inertialDriftMat alpha eta)ᵀ) i j +
      (if i = 1 ∧ j = 1 then sigma ^ 2 else 0) = 0 := by
    rw [← inertialNoiseVec_mul_transpose_apply sigma i j, ← Matrix.add_apply, hP]; rfl
  have he00 : P 1 0 + P 0 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using he 0 0
  have he01 : P 1 1 + (-(P 0 0 * alpha) + -(P 0 1 * eta)) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using he 0 1
  have he10 : -(alpha * P 0 0) + -(eta * P 1 0) + P 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using he 1 0
  have he11 : -(alpha * P 0 1) + -(eta * P 1 1) +
      (-(P 1 0 * alpha) + -(P 1 1 * eta)) + sigma ^ 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using he 1 1
  have h11 : P 1 1 = sigma ^ 2 / (2 * eta) := by
    have h2 : 2 * eta * P 1 1 = sigma ^ 2 := by linear_combination -he11 - alpha * he00
    rw [← h2]; field_simp [he0]
  have h01 : P 0 1 = 0 := by
    have h2 : 2 * eta * P 0 1 = 0 := by linear_combination -he01 + he10 + eta * he00
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero he0)
  have h10 : P 1 0 = 0 := by linarith
  have h00_val : P 0 0 = sigma ^ 2 / (2 * eta * alpha) := by
    have h2 : alpha * P 0 0 = sigma ^ 2 / (2 * eta) := by
      linear_combination -he01 + h11 - eta * h01
    calc P 0 0 = (alpha * P 0 0) / alpha := by field_simp [ha0]
      _ = (sigma ^ 2 / (2 * eta)) / alpha := by rw [h2]
      _ = sigma ^ 2 / (2 * eta * alpha) := by ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [inertialStationaryCov_apply, h00_val, h01, h10, h11] <;> field_simp

private lemma inertialFiniteCov_eq_integral_col (alpha eta sigma Δ : ℝ) (i j : Fin 2) :
    inertialFiniteCov alpha eta sigma Δ i j = sigma ^ 2 * ∫ u in (0 : ℝ)..Δ,
      NormedSpace.exp (u • inertialDriftMat alpha eta) i 1 *
        NormedSpace.exp (u • inertialDriftMat alpha eta) j 1 := by
  have hint_pt (u : ℝ) : (NormedSpace.exp (u • inertialDriftMat alpha eta) *
      (inertialNoiseVec sigma * (inertialNoiseVec sigma)ᵀ) *
      NormedSpace.exp (u • (inertialDriftMat alpha eta)ᵀ)) i j = sigma ^ 2 *
      (NormedSpace.exp (u • inertialDriftMat alpha eta) i 1 *
        NormedSpace.exp (u • inertialDriftMat alpha eta) j 1) := by
    rw [show NormedSpace.exp (u • (inertialDriftMat alpha eta)ᵀ) =
        (NormedSpace.exp (u • inertialDriftMat alpha eta))ᵀ by
      rw [← Matrix.transpose_smul, Matrix.exp_transpose]]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, inertialNoiseVec_apply]
    simp; ring
  rw [inertialFiniteCov_apply]; simp_rw [hint_pt]
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ sigma ^ 2 *
    (NormedSpace.exp (u • inertialDriftMat alpha eta) i 1 *
      NormedSpace.exp (u • inertialDriftMat alpha eta) j 1)) Δ, sub_zero, sub_self,
    intervalIntegral.integral_const_mul]

private lemma integral_cexp_mul {z : ℂ} (hz : z ≠ 0) (Δ : ℝ) :
    ∫ u in (0 : ℝ)..Δ, Complex.exp (z * u) = (Complex.exp (z * Δ) - 1) / z := by
  have hd (u : ℝ) : HasDerivAt (fun x : ℝ ↦ Complex.exp (z * x) / z)
      (Complex.exp (z * u)) u := by
    have hlin : HasDerivAt (fun x : ℝ ↦ z * (x : ℂ)) z u := by
      simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul z
    exact (hlin.cexp.div_const z).congr_deriv (by field_simp [hz])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
    (Continuous.intervalIntegrable (by fun_prop) 0 Δ)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring

private lemma ofReal_integral_cexp_eq (f : ℝ → ℂ) (hf : Continuous f) (Δ : ℝ) :
    ((∫ u in (0 : ℝ)..Δ, (f u).re : ℝ) : ℂ) +
      Complex.I * ((∫ u in (0 : ℝ)..Δ, (f u).im : ℝ) : ℂ) =
      ∫ u in (0 : ℝ)..Δ, f u := by
  have hint : IntervalIntegrable f volume 0 Δ := hf.intervalIntegrable 0 Δ
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint
  have him := Complex.imCLM.intervalIntegral_comp_comm hint
  dsimp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  rw [← Complex.re_add_im (∫ u in (0 : ℝ)..Δ, f u), hre, him]
  ring

private lemma complex_exp_smul_map_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) (i j : Fin 2) :
    ((NormedSpace.exp (u • A) i j : ℝ) : ℂ) =
      NormedSpace.exp (u • A.map (algebraMap ℝ ℂ)) i j := by
  have hpow : ∀ k : ℕ, ∀ a b : Fin 2,
      ((((u • A) ^ k) a b : ℝ) : ℂ) = ((u • A.map (algebraMap ℝ ℂ)) ^ k) a b := by
    intro k
    induction k with
    | zero => intro a b; simp [Matrix.one_apply]; split_ifs <;> simp
    | succ k ih =>
      intro a b
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Complex.ofReal_mul, ih a l]
      simp [Complex.real_smul]
  have hs1 : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℚ) • ((u • A.map (algebraMap ℝ ℂ)) ^ k) i j))
      ((NormedSpace.exp (u • A) i j : ℝ) : ℂ) := by
    have h0 := Complex.ofRealCLM.hasSum (Matrix.exp_series_hasSum_exp_apply (u • A) i j)
    refine h0.congr_fun fun k ↦ ?_
    dsimp only [Complex.ofRealCLM_apply]
    rw [Rat.smul_def, Rat.smul_def, Complex.ofReal_mul, Complex.ofReal_ratCast, hpow k i j]
  exact hs1.unique (Matrix.exp_series_hasSum_exp_apply (u • A.map (algebraMap ℝ ℂ)) i j)

/-- Exact complex closed-form entries of `inertialFiniteCov` for distinct Vieta eigenvalues
$e_1 \neq e_2$ with $e_1 + e_2 = -\eta$ and $e_1 e_2 = \alpha$ (`main.tex` lines 452–462). -/
theorem inertialFiniteCov_complex_of_vieta {alpha eta : ℝ} (sigma : ℝ) {e₁ e₂ : ℂ}
    (hne : e₁ ≠ e₂) (hsum : e₁ + e₂ = -(eta : ℂ)) (hmul : e₁ * e₂ = (alpha : ℂ))
    (heta : eta ≠ 0) (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (Δ : ℝ) :
    (inertialFiniteCov alpha eta sigma Δ).map (algebraMap ℝ ℂ) =
      ((sigma : ℂ) ^ 2 / (e₂ - e₁) ^ 2) • Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then
            (1 / (2 * e₁)) * (Complex.exp (2 * e₁ * Δ) - 1) +
              (1 / (2 * e₂)) * (Complex.exp (2 * e₂ * Δ) - 1) +
              (2 / (eta : ℂ)) * (Complex.exp (-(eta : ℂ) * Δ) - 1)
          else
            (1 / 2 : ℂ) * (Complex.exp (2 * e₁ * Δ) - 1) +
              (1 / 2 : ℂ) * (Complex.exp (2 * e₂ * Δ) - 1) -
              (Complex.exp (-(eta : ℂ) * Δ) - 1)
        else
          if j = 0 then
            (1 / 2 : ℂ) * (Complex.exp (2 * e₁ * Δ) - 1) +
              (1 / 2 : ℂ) * (Complex.exp (2 * e₂ * Δ) - 1) -
              (Complex.exp (-(eta : ℂ) * Δ) - 1)
          else
            (e₁ / 2) * (Complex.exp (2 * e₁ * Δ) - 1) +
              (e₂ / 2) * (Complex.exp (2 * e₂ * Δ) - 1) +
              (2 * e₁ * e₂ / (eta : ℂ)) * (Complex.exp (-(eta : ℂ) * Δ) - 1) := by
  have hsub : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hetaC : (eta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heta
  have hexp_add (u : ℝ) :
      Complex.exp (e₁ * u) * Complex.exp (e₂ * u) = Complex.exp (-(eta : ℂ) * u) := by
    rw [← Complex.exp_add]; congr 1; linear_combination (u : ℂ) * hsum
  have hexp_two (e : ℂ) (u : ℝ) :
      Complex.exp (e * u) * Complex.exp (e * u) = Complex.exp (2 * e * u) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hbridge (i j : Fin 2) :
      ((inertialFiniteCov alpha eta sigma Δ i j : ℝ) : ℂ) =
        (sigma : ℂ) ^ 2 * ∫ u in (0 : ℝ)..Δ,
          NormedSpace.exp (u • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) i 1 *
            NormedSpace.exp (u • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) j 1 := by
    rw [inertialFiniteCov_eq_integral_col, Complex.ofReal_mul, Complex.ofReal_pow]
    congr 1
    let f : ℝ → ℂ := fun u ↦
      NormedSpace.exp (u • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) i 1 *
        NormedSpace.exp (u • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) j 1
    have hf_re (u : ℝ) : (f u).re =
        NormedSpace.exp (u • inertialDriftMat alpha eta) i 1 *
          NormedSpace.exp (u • inertialDriftMat alpha eta) j 1 := by
      dsimp only [f]
      rw [← complex_exp_smul_map_apply, ← complex_exp_smul_map_apply, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hf_im (u : ℝ) : (f u).im = 0 := by
      dsimp only [f]
      rw [← complex_exp_smul_map_apply, ← complex_exp_smul_map_apply, ← Complex.ofReal_mul,
        Complex.ofReal_im]
    open scoped Matrix.Norms.Operator in
    have hf_cont : Continuous f := by
      dsimp only [f]; simp_rw [← complex_exp_smul_map_apply, ← Complex.ofReal_mul]
      have hent (r : Fin 2) :
          Continuous (fun u : ℝ ↦ NormedSpace.exp (u • inertialDriftMat alpha eta) r 1) :=
        (continuous_apply 1).comp ((continuous_apply r).comp
          ((NormedSpace.exp_continuous (𝔸 := Matrix (Fin 2) (Fin 2) ℝ)).comp
            (continuous_id.smul continuous_const)))
      exact Complex.continuous_ofReal.comp ((hent i).mul (hent j))
    have htot := ofReal_integral_cexp_eq f hf_cont Δ
    simp_rw [hf_re, hf_im, intervalIntegral.integral_zero, Complex.ofReal_zero, mul_zero,
      add_zero] at htot
    exact htot
  have hcol0 (u : ℝ) :
      NormedSpace.exp (u • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) 0 1 =
        (1 / (e₂ - e₁)) * (Complex.exp (e₂ * u) - Complex.exp (e₁ * u)) := by
    rw [exp_inertialDriftMat_complex_of_vieta_apply hne hsum hmul u 0 1]; simp
  have hcol1 (u : ℝ) :
      NormedSpace.exp (u • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) 1 1 =
        (1 / (e₂ - e₁)) * (e₂ * Complex.exp (e₂ * u) - e₁ * Complex.exp (e₁ * u)) := by
    rw [exp_inertialDriftMat_complex_of_vieta_apply hne hsum hmul u 1 1]; simp
  ext i j; simp only [Matrix.map_apply, Complex.coe_algebraMap, Matrix.smul_apply, smul_eq_mul]
  rw [hbridge i j]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, ite_true,
    ite_false, show ((1 : Fin 2) = 0) = False by decide]
  · have hfn : (fun u : ℝ ↦
        NormedSpace.exp (u • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) 0 1 *
          NormedSpace.exp (u • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) 0 1) =
        fun u : ℝ ↦ (1 / ((e₂ - e₁) * (e₂ - e₁))) *
          (Complex.exp (2 * e₁ * u) + Complex.exp (2 * e₂ * u) -
            2 * Complex.exp (-(eta : ℂ) * u)) := by
      ext u; rw [hcol0]
      calc (1 / (e₂ - e₁) * (Complex.exp (e₂ * u) - Complex.exp (e₁ * u))) *
            (1 / (e₂ - e₁) * (Complex.exp (e₂ * u) - Complex.exp (e₁ * u)))
          = (1 / ((e₂ - e₁) * (e₂ - e₁))) *
              (Complex.exp (e₁ * u) * Complex.exp (e₁ * u) +
                Complex.exp (e₂ * u) * Complex.exp (e₂ * u) -
                2 * (Complex.exp (e₁ * u) * Complex.exp (e₂ * u))) := by field_simp [hsub]; ring
        _ = _ := by rw [hexp_two e₁ u, hexp_two e₂ u, hexp_add u]
    rw [hfn, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((Continuous.intervalIntegrable (by fun_prop) 0 Δ).add
          (Continuous.intervalIntegrable (by fun_prop) 0 Δ))
        (Continuous.intervalIntegrable (by fun_prop) 0 Δ),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 Δ)
        (Continuous.intervalIntegrable (by fun_prop) 0 Δ),
      intervalIntegral.integral_const_mul,
      integral_cexp_mul (mul_ne_zero two_ne_zero he₁) Δ,
      integral_cexp_mul (mul_ne_zero two_ne_zero he₂) Δ,
      integral_cexp_mul (neg_ne_zero.mpr hetaC) Δ]
    field_simp [hsub, he₁, he₂, hetaC]; ring
  · have hfn : (fun u : ℝ ↦
        NormedSpace.exp (u • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) 0 1 *
          NormedSpace.exp (u • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) 1 1) =
        fun u : ℝ ↦ (1 / ((e₂ - e₁) * (e₂ - e₁))) *
          (e₁ * Complex.exp (2 * e₁ * u) + e₂ * Complex.exp (2 * e₂ * u) +
            (eta : ℂ) * Complex.exp (-(eta : ℂ) * u)) := by
      ext u; rw [hcol0, hcol1]
      calc (1 / (e₂ - e₁) * (Complex.exp (e₂ * u) - Complex.exp (e₁ * u))) *
            (1 / (e₂ - e₁) * (e₂ * Complex.exp (e₂ * u) - e₁ * Complex.exp (e₁ * u)))
          = (1 / ((e₂ - e₁) * (e₂ - e₁))) *
              (e₁ * (Complex.exp (e₁ * u) * Complex.exp (e₁ * u)) +
                e₂ * (Complex.exp (e₂ * u) * Complex.exp (e₂ * u)) -
                (e₁ + e₂) * (Complex.exp (e₁ * u) * Complex.exp (e₂ * u))) := by
              field_simp [hsub]; ring
        _ = _ := by rw [hexp_two e₁ u, hexp_two e₂ u, hexp_add u, hsum]; ring
    rw [hfn, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((Continuous.intervalIntegrable (by fun_prop) 0 Δ).add
          (Continuous.intervalIntegrable (by fun_prop) 0 Δ))
        (Continuous.intervalIntegrable (by fun_prop) 0 Δ),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 Δ)
        (Continuous.intervalIntegrable (by fun_prop) 0 Δ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_cexp_mul (mul_ne_zero two_ne_zero he₁) Δ,
      integral_cexp_mul (mul_ne_zero two_ne_zero he₂) Δ,
      integral_cexp_mul (neg_ne_zero.mpr hetaC) Δ]
    field_simp [hsub, he₁, he₂, hetaC]; ring
  · have hfn : (fun u : ℝ ↦
        NormedSpace.exp (u • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) 1 1 *
          NormedSpace.exp (u • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) 0 1) =
        fun u : ℝ ↦ (1 / ((e₂ - e₁) * (e₂ - e₁))) *
          (e₁ * Complex.exp (2 * e₁ * u) + e₂ * Complex.exp (2 * e₂ * u) +
            (eta : ℂ) * Complex.exp (-(eta : ℂ) * u)) := by
      ext u; rw [mul_comm, hcol0, hcol1]
      calc (1 / (e₂ - e₁) * (Complex.exp (e₂ * u) - Complex.exp (e₁ * u))) *
            (1 / (e₂ - e₁) * (e₂ * Complex.exp (e₂ * u) - e₁ * Complex.exp (e₁ * u)))
          = (1 / ((e₂ - e₁) * (e₂ - e₁))) *
              (e₁ * (Complex.exp (e₁ * u) * Complex.exp (e₁ * u)) +
                e₂ * (Complex.exp (e₂ * u) * Complex.exp (e₂ * u)) -
                (e₁ + e₂) * (Complex.exp (e₁ * u) * Complex.exp (e₂ * u))) := by
              field_simp [hsub]; ring
        _ = _ := by rw [hexp_two e₁ u, hexp_two e₂ u, hexp_add u, hsum]; ring
    rw [hfn, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((Continuous.intervalIntegrable (by fun_prop) 0 Δ).add
          (Continuous.intervalIntegrable (by fun_prop) 0 Δ))
        (Continuous.intervalIntegrable (by fun_prop) 0 Δ),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 Δ)
        (Continuous.intervalIntegrable (by fun_prop) 0 Δ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_cexp_mul (mul_ne_zero two_ne_zero he₁) Δ,
      integral_cexp_mul (mul_ne_zero two_ne_zero he₂) Δ,
      integral_cexp_mul (neg_ne_zero.mpr hetaC) Δ]
    field_simp [hsub, he₁, he₂, hetaC]; ring
  · have hfn : (fun u : ℝ ↦
        NormedSpace.exp (u • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) 1 1 *
          NormedSpace.exp (u • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) 1 1) =
        fun u : ℝ ↦ (1 / ((e₂ - e₁) * (e₂ - e₁))) *
          (e₁ ^ 2 * Complex.exp (2 * e₁ * u) + e₂ ^ 2 * Complex.exp (2 * e₂ * u) -
            2 * e₁ * e₂ * Complex.exp (-(eta : ℂ) * u)) := by
      ext u; rw [hcol1]
      calc (1 / (e₂ - e₁) * (e₂ * Complex.exp (e₂ * u) - e₁ * Complex.exp (e₁ * u))) *
            (1 / (e₂ - e₁) * (e₂ * Complex.exp (e₂ * u) - e₁ * Complex.exp (e₁ * u)))
          = (1 / ((e₂ - e₁) * (e₂ - e₁))) *
              (e₁ ^ 2 * (Complex.exp (e₁ * u) * Complex.exp (e₁ * u)) +
                e₂ ^ 2 * (Complex.exp (e₂ * u) * Complex.exp (e₂ * u)) -
                2 * e₁ * e₂ * (Complex.exp (e₁ * u) * Complex.exp (e₂ * u))) := by
              field_simp [hsub]; ring
        _ = _ := by rw [hexp_two e₁ u, hexp_two e₂ u, hexp_add u]
    rw [hfn, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((Continuous.intervalIntegrable (by fun_prop) 0 Δ).add
          (Continuous.intervalIntegrable (by fun_prop) 0 Δ))
        (Continuous.intervalIntegrable (by fun_prop) 0 Δ),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 Δ)
        (Continuous.intervalIntegrable (by fun_prop) 0 Δ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_cexp_mul (mul_ne_zero two_ne_zero he₁) Δ,
      integral_cexp_mul (mul_ne_zero two_ne_zero he₂) Δ,
      integral_cexp_mul (neg_ne_zero.mpr hetaC) Δ]
    field_simp [hsub, he₁, he₂, hetaC]; ring

/-- Closed-form complex `inertialFiniteCov` on the canonical eigenvalues `e₁, e₂` whenever
`inertialDiscriminant alpha eta ≠ 0`, `0 < alpha`, and `0 < eta`. -/
theorem inertialFiniteCov_complex {alpha eta : ℝ} (sigma : ℝ)
    (hD : inertialDiscriminant alpha eta ≠ 0) (halpha : 0 < alpha) (heta : 0 < eta) (Δ : ℝ) :
    let e₁ := inertialEigenvaluePlus alpha eta; let e₂ := inertialEigenvalueMinus alpha eta
    (inertialFiniteCov alpha eta sigma Δ).map (algebraMap ℝ ℂ) =
      ((sigma : ℂ) ^ 2 / (e₂ - e₁) ^ 2) • Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then
            (1 / (2 * e₁)) * (Complex.exp (2 * e₁ * Δ) - 1) +
              (1 / (2 * e₂)) * (Complex.exp (2 * e₂ * Δ) - 1) +
              (2 / (eta : ℂ)) * (Complex.exp (-(eta : ℂ) * Δ) - 1)
          else
            (1 / 2 : ℂ) * (Complex.exp (2 * e₁ * Δ) - 1) +
              (1 / 2 : ℂ) * (Complex.exp (2 * e₂ * Δ) - 1) -
              (Complex.exp (-(eta : ℂ) * Δ) - 1)
        else
          if j = 0 then
            (1 / 2 : ℂ) * (Complex.exp (2 * e₁ * Δ) - 1) +
              (1 / 2 : ℂ) * (Complex.exp (2 * e₂ * Δ) - 1) -
              (Complex.exp (-(eta : ℂ) * Δ) - 1)
          else
            (e₁ / 2) * (Complex.exp (2 * e₁ * Δ) - 1) +
              (e₂ / 2) * (Complex.exp (2 * e₂ * Δ) - 1) +
              (2 * e₁ * e₂ / (eta : ℂ)) * (Complex.exp (-(eta : ℂ) * Δ) - 1) := by
  have hre := inertialEigenvalues_re_neg_of_pos halpha heta
  exact inertialFiniteCov_complex_of_vieta sigma (inertialEigenvaluePlus_ne_minus hD)
    (inertialEigenvaluePlus_add_minus alpha eta) (inertialEigenvaluePlus_mul_minus alpha eta)
    heta.ne' (fun h ↦ by simp [h] at hre) (fun h ↦ by simp [h] at hre) Δ

private lemma tendsto_cexp_two_mul_nhds_zero {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun Δ : ℝ ↦ Complex.exp (2 * z * Δ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_exp, show ∀ Δ : ℝ, (2 * z * (Δ : ℂ)).re = (2 * z.re) * Δ by
    intro Δ; simp [mul_assoc]]
  have h1 := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (by linarith : 2 * z.re < 0))
  simpa [Function.comp_def] using h1

private lemma tendsto_exp_neg_eta_nhds_zero {eta : ℝ} (heta : 0 < eta) :
    Tendsto (fun Δ : ℝ ↦ Real.exp (-eta * Δ)) atTop (𝓝 0) := by
  have h1 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr heta))
  simpa [Function.comp_def] using h1

private lemma integral_quad_exp_neg_eta (A B C eta Δ : ℝ) :
    ∫ u in (0 : ℝ)..Δ, ((2 * A * u + B) - eta * (A * u ^ 2 + B * u + C)) * Real.exp (-eta * u) =
      (A * Δ ^ 2 + B * Δ + C) * Real.exp (-eta * Δ) - C := by
  have hd (u : ℝ) : HasDerivAt (fun x ↦ (A * x ^ 2 + B * x + C) * Real.exp (-eta * x))
      (((2 * A * u + B) - eta * (A * u ^ 2 + B * u + C)) * Real.exp (-eta * u)) u := by
    have hp := (((hasDerivAt_pow 2 u).const_mul A).add ((hasDerivAt_id u).const_mul B)).add_const C
    dsimp only [Pi.add_apply, id_eq] at hp
    have he : HasDerivAt (fun x ↦ Real.exp (-eta * x)) (Real.exp (-eta * u) * (-eta)) u := by
      simpa using ((hasDerivAt_id u).const_mul (-eta)).exp
    exact (hp.mul he).congr_deriv (by norm_num; ring)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
    (Continuous.intervalIntegrable (by fun_prop) 0 Δ)

private lemma tendsto_pow_exp_neg_eta {eta : ℝ} (heta : 0 < eta) (k : ℕ) :
    Tendsto (fun Δ : ℝ ↦ Δ ^ k * Real.exp (-eta * Δ)) atTop (𝓝 0) := by
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop heta)).div_const (eta ^ k)
  rw [zero_div] at h1
  refine h1.congr fun Δ ↦ ?_
  dsimp only [Function.comp_def, id_eq]; rw [mul_pow, neg_mul]; field_simp [heta.ne']

/-- Convergence of `inertialFiniteCov` to `inertialStationaryCov` as $\Delta \to \infty$ for all
`0 < alpha` and `0 < eta` (`main.tex` lines 476–484). -/
theorem tendsto_inertialFiniteCov {alpha eta : ℝ} (sigma : ℝ)
    (halpha : 0 < alpha) (heta : 0 < eta) (i j : Fin 2) :
    Tendsto (fun Δ ↦ inertialFiniteCov alpha eta sigma Δ i j) atTop
      (𝓝 (inertialStationaryCov alpha eta sigma i j)) := by
  by_cases hD : inertialDiscriminant alpha eta = 0
  · have ha : alpha = eta ^ 2 / 4 := by
      have : eta ^ 2 - 4 * alpha = 0 := hD; linarith
    have he0 : eta ≠ 0 := heta.ne'
    have h00_eq (Δ : ℝ) : inertialFiniteCov alpha eta sigma Δ 0 0 =
        sigma ^ 2 * ((-1 / eta * Δ ^ 2 + (-2 / eta ^ 2) * Δ + (-2 / eta ^ 3)) *
          Real.exp (-eta * Δ) + 2 / eta ^ 3) := by
      rw [inertialFiniteCov_eq_integral_col, show (fun u ↦
          NormedSpace.exp (u • inertialDriftMat alpha eta) 0 1 *
            NormedSpace.exp (u • inertialDriftMat alpha eta) 0 1) =
          fun u ↦ u ^ 2 * Real.exp (-eta * u) by
        ext u; rw [exp_inertialDriftMat_critical_apply hD u 0 1]
        simp only [Fin.isValue, ite_true, ite_false, show ((1 : Fin 2) = 0) = False by decide]
        calc (Real.exp (-eta * u / 2) * u) * (Real.exp (-eta * u / 2) * u)
            = u ^ 2 * (Real.exp (-eta * u / 2) * Real.exp (-eta * u / 2)) := by ring
          _ = u ^ 2 * Real.exp (-eta * u) := by rw [← Real.exp_add]; congr 2; ring,
        ← show ∫ u in (0 : ℝ)..Δ, ((2 * (-1 / eta) * u + (-2 / eta ^ 2)) -
            eta * ((-1 / eta) * u ^ 2 + (-2 / eta ^ 2) * u + (-2 / eta ^ 3))) *
            Real.exp (-eta * u) = ∫ u in (0 : ℝ)..Δ, u ^ 2 * Real.exp (-eta * u) by
          congr 1; ext u; congr 1; field_simp [he0]; ring,
        integral_quad_exp_neg_eta (-1 / eta) (-2 / eta ^ 2) (-2 / eta ^ 3) eta Δ]
      ring
    have h01_eq (Δ : ℝ) : inertialFiniteCov alpha eta sigma Δ 0 1 =
        sigma ^ 2 * ((1 / 2 * Δ ^ 2 + 0 * Δ + 0) * Real.exp (-eta * Δ) - 0) := by
      rw [inertialFiniteCov_eq_integral_col, show (fun u ↦
          NormedSpace.exp (u • inertialDriftMat alpha eta) 0 1 *
            NormedSpace.exp (u • inertialDriftMat alpha eta) 1 1) =
          fun u ↦ (u - (eta / 2) * u ^ 2) * Real.exp (-eta * u) by
        ext u; rw [exp_inertialDriftMat_critical_apply hD u 0 1,
          exp_inertialDriftMat_critical_apply hD u 1 1]
        simp only [Fin.isValue, ite_true, ite_false, show ((1 : Fin 2) = 0) = False by decide]
        calc (Real.exp (-eta * u / 2) * u) * (Real.exp (-eta * u / 2) * (1 - eta / 2 * u))
            = (u - eta / 2 * u ^ 2) * (Real.exp (-eta * u / 2) * Real.exp (-eta * u / 2)) := by
              ring
          _ = (u - eta / 2 * u ^ 2) * Real.exp (-eta * u) := by rw [← Real.exp_add]; congr 2; ring,
        ← show ∫ u in (0 : ℝ)..Δ, ((2 * (1 / 2) * u + 0) -
            eta * ((1 / 2) * u ^ 2 + 0 * u + 0)) * Real.exp (-eta * u) =
            ∫ u in (0 : ℝ)..Δ, (u - (eta / 2) * u ^ 2) * Real.exp (-eta * u) by
          congr 1; ext u; ring,
        integral_quad_exp_neg_eta (1 / 2) 0 0 eta Δ]
    have h11_eq (Δ : ℝ) : inertialFiniteCov alpha eta sigma Δ 1 1 =
        sigma ^ 2 * ((-eta / 4 * Δ ^ 2 + (1 / 2) * Δ + (-1 / (2 * eta))) *
          Real.exp (-eta * Δ) + 1 / (2 * eta)) := by
      rw [inertialFiniteCov_eq_integral_col, show (fun u ↦
          NormedSpace.exp (u • inertialDriftMat alpha eta) 1 1 *
            NormedSpace.exp (u • inertialDriftMat alpha eta) 1 1) =
          fun u ↦ (1 - eta * u + (eta ^ 2 / 4) * u ^ 2) * Real.exp (-eta * u) by
        ext u; rw [exp_inertialDriftMat_critical_apply hD u 1 1]
        simp only [Fin.isValue, ite_false, show ((1 : Fin 2) = 0) = False by decide]
        calc (Real.exp (-eta * u / 2) * (1 - eta / 2 * u)) *
              (Real.exp (-eta * u / 2) * (1 - eta / 2 * u))
            = (1 - eta * u + eta ^ 2 / 4 * u ^ 2) *
                (Real.exp (-eta * u / 2) * Real.exp (-eta * u / 2)) := by ring
          _ = (1 - eta * u + eta ^ 2 / 4 * u ^ 2) * Real.exp (-eta * u) := by
              rw [← Real.exp_add]; congr 2; ring,
        ← show ∫ u in (0 : ℝ)..Δ, ((2 * (-eta / 4) * u + (1 / 2)) -
            eta * ((-eta / 4) * u ^ 2 + (1 / 2) * u + (-1 / (2 * eta)))) *
            Real.exp (-eta * u) =
            ∫ u in (0 : ℝ)..Δ, (1 - eta * u + (eta ^ 2 / 4) * u ^ 2) * Real.exp (-eta * u) by
          congr 1; ext u; congr 1; field_simp [he0]; ring,
        integral_quad_exp_neg_eta (-eta / 4) (1 / 2) (-1 / (2 * eta)) eta Δ]
      ring
    have hpoly (A B C : ℝ) :
        Tendsto (fun Δ : ℝ ↦ (A * Δ ^ 2 + B * Δ + C) * Real.exp (-eta * Δ)) atTop (𝓝 0) := by
      have h2 := (tendsto_pow_exp_neg_eta heta 2).const_mul A
      have h1 := (tendsto_pow_exp_neg_eta heta 1).const_mul B
      have h0 := (tendsto_exp_neg_eta_nhds_zero heta).const_mul C
      simpa [add_mul, mul_assoc] using (h2.add h1).add h0
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [show inertialStationaryCov alpha eta sigma 0 0 =
          sigma ^ 2 * (0 + 2 / eta ^ 3) by
        simp only [inertialStationaryCov_apply, and_self, ite_true, ha]
        congr 1; field_simp [he0]; ring]
      simp_rw [h00_eq]
      exact ((hpoly _ _ _).add tendsto_const_nhds).const_mul (sigma ^ 2)
    · rw [show inertialStationaryCov alpha eta sigma 0 1 = sigma ^ 2 * (0 - 0) by
        simp [inertialStationaryCov_apply]]
      simp_rw [h01_eq]
      exact ((hpoly (1 / 2) 0 0).sub tendsto_const_nhds).const_mul (sigma ^ 2)
    · have hsymm : (fun Δ : ℝ ↦ inertialFiniteCov alpha eta sigma Δ 1 0) =
          fun Δ : ℝ ↦ inertialFiniteCov alpha eta sigma Δ 0 1 :=
        funext fun Δ ↦ by simp_rw [inertialFiniteCov_eq_integral_col, mul_comm]
      rw [hsymm, show inertialStationaryCov alpha eta sigma 1 0 = sigma ^ 2 * (0 - 0) by
        simp [inertialStationaryCov_apply]]
      simp_rw [h01_eq]
      exact ((hpoly (1 / 2) 0 0).sub tendsto_const_nhds).const_mul (sigma ^ 2)
    · rw [show inertialStationaryCov alpha eta sigma 1 1 =
          sigma ^ 2 * (0 + 1 / (2 * eta)) by
        simp [inertialStationaryCov_apply]]
      simp_rw [h11_eq]
      exact ((hpoly _ _ _).add tendsto_const_nhds).const_mul (sigma ^ 2)
  · set e₁ := inertialEigenvaluePlus alpha eta; set e₂ := inertialEigenvalueMinus alpha eta
    have hre := inertialEigenvalues_re_neg_of_pos halpha heta
    have hne : e₁ ≠ e₂ := inertialEigenvaluePlus_ne_minus hD
    have hsub : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hsum : e₁ + e₂ = -(eta : ℂ) := inertialEigenvaluePlus_add_minus alpha eta
    have hmul : e₁ * e₂ = (alpha : ℂ) := inertialEigenvaluePlus_mul_minus alpha eta
    have he₁ : e₁ ≠ 0 := fun h ↦ by
      have h1 : (inertialEigenvaluePlus alpha eta).re < 0 := hre.1
      change e₁.re < 0 at h1; rw [h, Complex.zero_re] at h1; exact lt_irrefl 0 h1
    have he₂ : e₂ ≠ 0 := fun h ↦ by
      have h2 : (inertialEigenvalueMinus alpha eta).re < 0 := hre.2.1
      change e₂.re < 0 at h2; rw [h, Complex.zero_re] at h2; exact lt_irrefl 0 h2
    have hetaC : (eta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heta.ne'
    have halphaC : (alpha : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr halpha.ne'
    have hc1 := (tendsto_cexp_two_mul_nhds_zero hre.1).sub (tendsto_const_nhds (x := (1 : ℂ)))
    have hc2 := (tendsto_cexp_two_mul_nhds_zero hre.2.1).sub (tendsto_const_nhds (x := (1 : ℂ)))
    have hceta : Tendsto (fun Δ : ℝ ↦ Complex.exp (-(eta : ℂ) * Δ) - 1) atTop (𝓝 (-1)) := by
      have he : Tendsto (fun Δ : ℝ ↦ Complex.exp (-(eta : ℂ) * Δ)) atTop (𝓝 0) := by
        have := tendsto_cexp_two_mul_nhds_zero (z := -(eta : ℂ) / 2)
          (by simp [show (-eta / 2 : ℝ) < 0 by linarith])
        simpa [show 2 * (-(eta : ℂ) / 2) = -(eta : ℂ) by ring] using this
      simpa using he.sub tendsto_const_nhds
    have hlim_mat (i j : Fin 2) :
        Tendsto (fun Δ : ℝ ↦ ((inertialFiniteCov alpha eta sigma Δ i j : ℝ) : ℂ)) atTop
          (𝓝 (((inertialStationaryCov alpha eta sigma i j : ℝ) : ℂ))) := by
      have hEntry : (fun Δ : ℝ ↦ ((inertialFiniteCov alpha eta sigma Δ i j : ℝ) : ℂ)) =
          fun Δ : ℝ ↦ ((inertialFiniteCov alpha eta sigma Δ).map (algebraMap ℝ ℂ)) i j := by
        ext Δ; simp
      rw [hEntry]; simp_rw [inertialFiniteCov_complex sigma hD halpha heta]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          ite_true, ite_false, show ((1 : Fin 2) = 0) = False by decide]
      · rw [show ((inertialStationaryCov alpha eta sigma 0 0 : ℝ) : ℂ) =
            ((sigma : ℂ) ^ 2 / (e₂ - e₁) ^ 2) *
              ((1 / (2 * e₁)) * (0 - 1) + (1 / (2 * e₂)) * (0 - 1) +
                (2 / (eta : ℂ)) * (-1)) by
          simp only [Fin.isValue, inertialStationaryCov_apply, and_self, ↓reduceIte, one_div,
            _root_.mul_inv_rev, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
            Complex.ofReal_ofNat, zero_sub, mul_neg, mul_one]
          have hid : (e₂ - e₁) ^ 2 = (eta : ℂ) ^ 2 - 4 * (alpha : ℂ) := by
            linear_combination (e₁ + e₂ - (eta : ℂ)) * hsum - 4 * hmul
          have heta_eq : (eta : ℂ) = -(e₁ + e₂) := by linear_combination hsum
          field_simp [hsub, he₁, he₂, hetaC, halphaC]
          rw [hid, heta_eq, ← hmul]; ring]
        exact (((hc1.const_mul (1 / (2 * e₁))).add (hc2.const_mul (1 / (2 * e₂)))).add
          (hceta.const_mul (2 / (eta : ℂ)))).const_mul ((sigma : ℂ) ^ 2 / (e₂ - e₁) ^ 2)
      · rw [show ((inertialStationaryCov alpha eta sigma 0 1 : ℝ) : ℂ) =
            ((sigma : ℂ) ^ 2 / (e₂ - e₁) ^ 2) *
              ((1 / 2 : ℂ) * (0 - 1) + (1 / 2 : ℂ) * (0 - 1) - (-1)) by
          have h0 : inertialStationaryCov alpha eta sigma 0 1 = 0 := by
            simp [inertialStationaryCov_apply]
          rw [h0, Complex.ofReal_zero]; ring]
        exact (((hc1.const_mul (1 / 2 : ℂ)).add (hc2.const_mul (1 / 2 : ℂ))).sub
          hceta).const_mul ((sigma : ℂ) ^ 2 / (e₂ - e₁) ^ 2)
      · rw [show ((inertialStationaryCov alpha eta sigma 1 0 : ℝ) : ℂ) =
            ((sigma : ℂ) ^ 2 / (e₂ - e₁) ^ 2) *
              ((1 / 2 : ℂ) * (0 - 1) + (1 / 2 : ℂ) * (0 - 1) - (-1)) by
          have h0 : inertialStationaryCov alpha eta sigma 1 0 = 0 := by
            simp [inertialStationaryCov_apply]
          rw [h0, Complex.ofReal_zero]; ring]
        exact (((hc1.const_mul (1 / 2 : ℂ)).add (hc2.const_mul (1 / 2 : ℂ))).sub
          hceta).const_mul ((sigma : ℂ) ^ 2 / (e₂ - e₁) ^ 2)
      · rw [show ((inertialStationaryCov alpha eta sigma 1 1 : ℝ) : ℂ) =
            ((sigma : ℂ) ^ 2 / (e₂ - e₁) ^ 2) *
              ((e₁ / 2) * (0 - 1) + (e₂ / 2) * (0 - 1) +
                (2 * e₁ * e₂ / (eta : ℂ)) * (-1)) by
          simp only [Fin.isValue, inertialStationaryCov_apply, one_ne_zero, and_self, ↓reduceIte,
            one_div, _root_.mul_inv_rev, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
            Complex.ofReal_ofNat, zero_sub, mul_neg, mul_one]
          have hid : (e₂ - e₁) ^ 2 = (eta : ℂ) ^ 2 - 4 * (alpha : ℂ) := by
            linear_combination (e₁ + e₂ - (eta : ℂ)) * hsum - 4 * hmul
          have heta_eq : (eta : ℂ) = -(e₁ + e₂) := by linear_combination hsum
          field_simp [hsub, he₁, he₂, hetaC]
          rw [hid, heta_eq, ← hmul]; ring]
        exact (((hc1.const_mul (e₁ / 2)).add (hc2.const_mul (e₂ / 2))).add
          (hceta.const_mul (2 * e₁ * e₂ / (eta : ℂ)))).const_mul
          ((sigma : ℂ) ^ 2 / (e₂ - e₁) ^ 2)
    simpa [Function.comp_def] using
      (Complex.continuous_re.tendsto _).comp (hlim_mat i j)

private lemma setIntegral_Ioc_coe_nnvolume_real' (g : ℝ → ℝ) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hpre,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map g (Set.Ioc 0 (t : ℝ)),
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]

open scoped Matrix.Norms.Operator in
/-- Strong $L^2$ Itô SDE realization of the linearized second-order Langevin system on
`MultiWienerSpace (Fin 1)`: starting from $Y_0 = 0$, the second-moment matrix of `linearItoSDE` at
time `t` equals `inertialFiniteCov alpha eta sigma t`. -/
theorem inertialLinearSDE_vecCrossMoment (alpha eta sigma : ℝ) :
    let ℱ := multiWienerFiltration (Fin 1)
    let P := multiWienerMeasure (Fin 1)
    let W := multiWienerCoord (κ := Fin 1)
    let hW := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1)
    let σ_diff : Fin 1 → ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ _ ↦ WithLp.toLp 2 fun i ↦ inertialNoiseVec sigma i 0
    let Y := linearItoSDE ℱ W P hW (fun _ ↦ inertialDriftMat alpha eta) 0 0 σ_diff 0
    IsLinearItoSDESolution ℱ W P hW (fun _ ↦ inertialDriftMat alpha eta) 0 0 σ_diff 0 Y ∧
      ∀ t : ℝ≥0, vecCrossMoment P (Y t) (Y t) = inertialFiniteCov alpha eta sigma t := by
  intro ℱ P W hW σ_diff Y; let A := inertialDriftMat alpha eta
  have hW_cont : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hA_bdd : ∀ T : ℝ≥0, ∀ i j : Fin 2, BddAbove ((fun _ : ℝ≥0 ↦ |A i j|) '' Set.Icc 0 T) :=
    fun _ i j ↦ ⟨|A i j|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hb0 (i : Fin 2) : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  have hσ (k : Fin 1) (i : Fin 2) : BrownianIntegrable ℱ P (fun s ω ↦ (σ_diff k s ω).ofLp i) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  have hsol : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ A) 0 0 σ_diff 0 Y :=
    isLinearItoSDESolution_linearItoSDE hW hW_cont measurable_const hA_bdd hb0
      (fun _ ↦ measurable_const) (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩) hσ
      stronglyMeasurable_zero MemLp.zero
  refine ⟨hsol, fun t ↦ ?_⟩
  have hW_orth : IsCrossOrthogonalBrownian ℱ W P hW := isCrossOrthogonalBrownian_of_subsingleton
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦ vecCrossMoment P (Y r.toNNReal) (Y r.toNNReal)
  let Q : Matrix (Fin 2) (Fin 2) ℝ := inertialNoiseVec sigma * (inertialNoiseVec sigma)ᵀ
  have hM_cont : Continuous M := (hsol.isVectorMultiItoProcess.continuous_vecCrossMoment hW_cont
    hW_orth hsol.isVectorMultiItoProcess).comp continuous_real_toNNReal
  have hM_int (r : ℝ) (hr : 0 ≤ r) (i j : Fin 2) :
      M r i j = ∫ x in (0 : ℝ)..r, (A * M x + M x * Aᵀ + Q) i j := by
    have hsub := hsol.isVectorMultiItoProcess.vecCrossMoment_sub_eq hW_cont hW_orth
      hsol.isVectorMultiItoProcess r.toNNReal
    rw [vecCrossMoment_zero_left, sub_zero] at hsub
    calc M r i j = vecCrossMoment P (Y r.toNNReal) (Y r.toNNReal) i j := rfl
      _ = _ := congrFun (congrFun hsub i) j
      _ = ∫ s in Set.Ioc 0 r.toNNReal, (A * M (s : ℝ) + M (s : ℝ) * Aᵀ + Q) i j ∂nnvolume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        have hlp := hsol.memLp s
        have h1 : vecCrossMoment P (Y s) (fun ω ↦ WithLp.toLp 2 (A *ᵥ (Y s ω).ofLp)) =
            vecCrossMoment P (Y s) (Y s) * Aᵀ := by
          simpa [Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.one_mul] using
            vecCrossMoment_mulVec (1 : Matrix (Fin 2) (Fin 2) ℝ) A hlp hlp
        have h2 : vecCrossMoment P (fun ω ↦ WithLp.toLp 2 (A *ᵥ (Y s ω).ofLp)) (Y s) =
            A * vecCrossMoment P (Y s) (Y s) := by
          simpa [Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.transpose_one, Matrix.mul_one] using
            vecCrossMoment_mulVec A (1 : Matrix (Fin 2) (Fin 2) ℝ) hlp hlp
        have h3 : vecCrossMoment P (σ_diff 0 s) (σ_diff 0 s) = Q := by
          ext a b; simp [σ_diff, Q, Matrix.mul_apply, Matrix.transpose_apply]
        simp only [Pi.zero_apply, Matrix.zero_mulVec, WithLp.toLp_zero, add_zero, zero_add,
          Fin.sum_univ_one]
        rw [h1, h2, h3]; simp only [M, Real.toNNReal_coe, Matrix.add_apply]; ring
      _ = ∫ x in (0 : ℝ)..r, (A * M x + M x * Aᵀ + Q) i j := by
        rw [setIntegral_Ioc_coe_nnvolume_real' (fun x ↦ (A * M x + M x * Aᵀ + Q) i j) r.toNNReal,
          Real.coe_toNNReal r hr]
  have hM' : @Continuous ℝ (Matrix (Fin 2) (Fin 2) ℝ) _
      (Matrix.linftyOpTopologicalSpace (Fin 2) (Fin 2) ℝ) M :=
    (Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℝ).symm ▸ hM_cont
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦ A * M r + M r * Aᵀ + Q
  have hG_cont : @Continuous ℝ (Matrix (Fin 2) (Fin 2) ℝ) _
      (Matrix.linftyOpTopologicalSpace (Fin 2) (Fin 2) ℝ) G :=
    ((continuous_const.matrix_mul hM').add (hM'.matrix_mul continuous_const)).add continuous_const
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦ Matrix.of fun i j ↦ ∫ x in (0 : ℝ)..r, G x i j
  have hMF {r : ℝ} (hr : 0 ≤ r) : M r = F r := by ext i j; exact hM_int r hr i j
  let H (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    NormedSpace.exp (((t : ℝ) - s) • A) * F s * NormedSpace.exp (((t : ℝ) - s) • Aᵀ)
  have hH_deriv (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) (t : ℝ)) : HasDerivAt H
      (NormedSpace.exp (((t : ℝ) - s) • A) * Q * NormedSpace.exp (((t : ℝ) - s) • Aᵀ)) s := by
    have htop : @UniformSpace.toTopologicalSpace (Matrix (Fin 2) (Fin 2) ℝ)
        (@PseudoMetricSpace.toUniformSpace (Matrix (Fin 2) (Fin 2) ℝ)
          (@SeminormedAddCommGroup.toPseudoMetricSpace (Matrix (Fin 2) (Fin 2) ℝ)
            (@NormedAddCommGroup.toSeminormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℝ)
              Matrix.linftyOpNormedAddCommGroup))) =
        (inferInstance : TopologicalSpace (Matrix (Fin 2) (Fin 2) ℝ)) :=
      Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℝ
    have hlin : HasDerivAt (fun x : ℝ ↦ (t : ℝ) - x) (-1) s :=
      ((hasDerivAt_id s).neg.const_add (t : ℝ)).congr_of_eventuallyEq
        (.of_forall fun x ↦ (sub_eq_add_neg _ x).symm)
    have hE1 := (hasDerivAt_exp_smul_const A ((t : ℝ) - s)).scomp s hlin
    have hE2 := (hasDerivAt_exp_smul_const' Aᵀ ((t : ℝ) - s)).scomp s hlin
    have hF0' : HasDerivAt F (A * F s + F s * Aᵀ + Q) s := by
      have hsum (N : Matrix (Fin 2) (Fin 2) ℝ) :
          (∑ i : Fin 2, ∑ j : Fin 2, N i j • Matrix.single i j (1 : ℝ)) = N := by
        ext a b; simpa [smul_eq_mul, Matrix.single] using
          congrFun (congrFun (Matrix.matrix_eq_sum_single N).symm a) b
      have hF_sum : HasDerivAt
          (fun r ↦ ∑ i : Fin 2, ∑ j : Fin 2, F r i j • Matrix.single i j (1 : ℝ))
          (∑ i : Fin 2, ∑ j : Fin 2,
            (A * F s + F s * Aᵀ + Q) i j • Matrix.single i j (1 : ℝ)) s := by
        exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ by
          have hGc : Continuous (fun x ↦ G x i j) :=
            (continuous_apply j).comp ((continuous_apply i).comp hG_cont)
          exact ((intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable 0 s)
            (hGc.stronglyMeasurableAtFilter volume (𝓝 s)) hGc.continuousAt).congr_deriv
            (by simp [F, G, hMF (le_trans (le_min le_rfl t.coe_nonneg) hs.1)])).smul_const
            (Matrix.single i j (1 : ℝ))
      simpa only [funext fun r ↦ hsum (F r), hsum] using hF_sum
    cases htop
    have hmul3 : HasDerivAt H
        (((-1 : ℝ) • (NormedSpace.exp (((t : ℝ) - s) • A) * A) * F s +
            NormedSpace.exp (((t : ℝ) - s) • A) * (A * F s + F s * Aᵀ + Q)) *
          NormedSpace.exp (((t : ℝ) - s) • Aᵀ) +
        (NormedSpace.exp (((t : ℝ) - s) • A) * F s) *
          ((-1 : ℝ) • (Aᵀ * NormedSpace.exp (((t : ℝ) - s) • Aᵀ)))) s :=
      (hE1.mul hF0').mul hE2
    exact hmul3.congr_deriv (by
      simp only [neg_one_smul]; noncomm_ring)
  ext i j
  let eL : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    ⟨Matrix.entryLinearMap ℝ ℝ i j, continuous_id.matrix_elem i j⟩
  have hexp (B : Matrix (Fin 2) (Fin 2) ℝ) :
      Continuous (fun s : ℝ ↦ NormedSpace.exp (((t : ℝ) - s) • B)) :=
    (NormedSpace.exp_continuous (𝔸 := Matrix (Fin 2) (Fin 2) ℝ)).comp
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hcont_int : Continuous (fun s : ℝ ↦ (NormedSpace.exp (((t : ℝ) - s) • A) * Q *
      NormedSpace.exp (((t : ℝ) - s) • Aᵀ)) i j) := (continuous_apply j).comp
    ((continuous_apply i).comp (((hexp A).matrix_mul continuous_const).matrix_mul (hexp Aᵀ)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ eL.hasFDerivAt.comp_hasDerivAt s (hH_deriv s hs))
    (hcont_int.intervalIntegrable 0 (t : ℝ))
  have hF0 : F 0 = 0 := by ext a b; simp [F]
  have hHt : H (t : ℝ) = vecCrossMoment P (Y t) (Y t) := by
    dsimp [H]
    simp only [sub_self, zero_smul, NormedSpace.exp_zero, one_mul, mul_one]
    rw [← hMF t.coe_nonneg]; simp [M]
  have hH0 : H 0 = 0 := by dsimp [H]; rw [hF0, mul_zero, zero_mul]
  have hftc' : ∫ s in (0 : ℝ)..(t : ℝ),
      (NormedSpace.exp (((t : ℝ) - s) • A) * Q * NormedSpace.exp (((t : ℝ) - s) • Aᵀ)) i j =
      H (t : ℝ) i j - H 0 i j := by
    convert hftc using 1
    · congr 1
    · rfl
  rw [inertialFiniteCov_apply, hftc', hHt, hH0, Matrix.zero_apply, sub_zero]

end InertialCovariance

/-! ### 2. 1D/2D Variance Scaling and Lag-$\Delta$ Autocorrelation Asymptotics -/

section InertialEWS

/-- Stationary position variance $\mathrm{Var}(X_t^{[2D]}) = \sigma^2 / (2\eta\alpha)$. -/
def inertialPosVar (alpha eta sigma : ℝ) : ℝ := sigma ^ 2 / (2 * eta * alpha)
theorem inertialPosVar_def (alpha eta sigma : ℝ) :
    inertialPosVar alpha eta sigma = sigma ^ 2 / (2 * eta * alpha) := rfl

/-- Stationary velocity variance $\mathrm{Var}(V_t^{[2D]}) = \sigma^2 / (2\eta)$. -/
def inertialVelVar (eta sigma : ℝ) : ℝ := sigma ^ 2 / (2 * eta)
theorem inertialVelVar_def (eta sigma : ℝ) :
    inertialVelVar eta sigma = sigma ^ 2 / (2 * eta) := rfl

theorem inertialStationaryCov_zero_zero (alpha eta sigma : ℝ) :
    inertialStationaryCov alpha eta sigma 0 0 = inertialPosVar alpha eta sigma := by
  simp [inertialStationaryCov_apply, inertialPosVar_def, div_eq_mul_inv]

theorem inertialStationaryCov_one_one (alpha eta sigma : ℝ) :
    inertialStationaryCov alpha eta sigma 1 1 = inertialVelVar eta sigma := by
  simp [inertialStationaryCov_apply, inertialVelVar_def, div_eq_mul_inv]

/-- Position variance diverges as $\alpha \downarrow 0^+$ for `0 < eta` and `sigma ≠ 0`. -/
theorem tendsto_inertialPosVar_nhdsWithin_zero {eta sigma : ℝ}
    (heta : 0 < eta) (hsigma : sigma ≠ 0) :
    Tendsto (fun alpha ↦ inertialPosVar alpha eta sigma) (𝓝[>] (0 : ℝ)) atTop := by
  have hc : 0 < sigma ^ 2 / (2 * eta) := by positivity
  refine (tendsto_inv_nhdsGT_zero.const_mul_atTop hc).congr fun alpha ↦ ?_
  simp only [inertialPosVar_def, div_eq_mul_inv, mul_inv]; ring

/-- Exact 1D-to-2D stationary variance scaling for identical potential and noise intensity:
$\sigma^2 / (2\alpha) = \eta \cdot \mathrm{Var}(X_t^{[2D]})$ (correcting `main.tex` line 486). -/
theorem oneDPosVar_eq_eta_mul_inertialPosVar (alpha : ℝ) {eta : ℝ} (heta : eta ≠ 0) (sigma : ℝ) :
    sigma ^ 2 / (2 * alpha) = eta * inertialPosVar alpha eta sigma := by
  simp only [inertialPosVar_def]; field_simp [heta]

/-- Lag-$\Delta$ stationary autocovariance matrix $e^{\Delta A(\alpha,\eta)} \Omega$. -/
def inertialAutoCov (alpha eta sigma Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp (Δ • inertialDriftMat alpha eta) * inertialStationaryCov alpha eta sigma

theorem inertialAutoCov_def (alpha eta sigma Δ : ℝ) : inertialAutoCov alpha eta sigma Δ =
    NormedSpace.exp (Δ • inertialDriftMat alpha eta) * inertialStationaryCov alpha eta sigma := rfl

/-- Because $\Omega(\alpha, \eta, \sigma)$ is diagonal and positive definite, multiplying
`inertialAutoCov` on the right by $\Omega^{-1}$ recovers `NormedSpace.exp (Δ • A)`
(`main.tex` line 487). -/
theorem inertialAutoCov_mul_inv_eq_exp {alpha eta sigma : ℝ}
    (halpha : 0 < alpha) (heta : 0 < eta) (hsigma : sigma ≠ 0) (Δ : ℝ) :
    let Ω_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 2 * eta * alpha / sigma ^ 2
      else if i = 1 ∧ j = 1 then 2 * eta / sigma ^ 2
      else 0
    inertialAutoCov alpha eta sigma Δ * Ω_inv =
      NormedSpace.exp (Δ • inertialDriftMat alpha eta) := by
  intro Ω_inv
  have ha0 : alpha ≠ 0 := halpha.ne'; have he0 : eta ≠ 0 := heta.ne'
  have hΩ : inertialStationaryCov alpha eta sigma * Ω_inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ω_inv, Matrix.mul_apply, inertialStationaryCov_apply] <;>
      field_simp [ha0, he0, hsigma]
  rw [inertialAutoCov_def, Matrix.mul_assoc, hΩ, Matrix.mul_one]

/-- As $\alpha \downarrow 0^+$, the position lag-$\Delta$ autocorrelation $(e^{A\Delta})_{0,0}$
converges to `1` (`main.tex` line 514). -/
theorem tendsto_inertialPosAutocorr_nhdsWithin_zero {eta : ℝ} (heta : 0 < eta) (Δ : ℝ) :
    Tendsto (fun alpha ↦ NormedSpace.exp (Δ • inertialDriftMat alpha eta) 0 0)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hD_pos : 0 < eta ^ 2 := sq_pos_of_pos heta
  have hev : (fun alpha ↦ NormedSpace.exp (Δ • inertialDriftMat alpha eta) 0 0) =ᶠ[𝓝[>] (0 : ℝ)]
      fun alpha ↦ Real.exp (-eta * Δ / 2) *
        (Real.cosh (Real.sqrt (eta ^ 2 - 4 * alpha) / 2 * Δ) +
          eta / Real.sqrt (eta ^ 2 - 4 * alpha) *
            Real.sinh (Real.sqrt (eta ^ 2 - 4 * alpha) / 2 * Δ)) := by
    have hcontD : Continuous (fun alpha : ℝ ↦ eta ^ 2 - 4 * alpha) := by fun_prop
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hcontD.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (by simpa using hD_pos)))] with alpha hD
    rw [exp_inertialDriftMat_overdamped_apply hD Δ 0 0]
    simp [inertialDiscriminant_apply]
  refine Tendsto.congr' hev.symm ?_
  have hsqrt0 : Real.sqrt (eta ^ 2 - 4 * (0 : ℝ)) = eta := by
    rw [mul_zero, sub_zero, Real.sqrt_sq heta.le]
  have hcontAt : ContinuousAt (fun alpha : ℝ ↦ Real.exp (-eta * Δ / 2) *
      (Real.cosh (Real.sqrt (eta ^ 2 - 4 * alpha) / 2 * Δ) +
        eta / Real.sqrt (eta ^ 2 - 4 * alpha) *
          Real.sinh (Real.sqrt (eta ^ 2 - 4 * alpha) / 2 * Δ))) 0 :=
    continuousAt_const.mul ((Real.continuous_cosh.continuousAt.comp (by fun_prop)).add
      ((continuousAt_const.div (by fun_prop) (by rw [hsqrt0]; exact heta.ne')).mul
        (Real.continuous_sinh.continuousAt.comp (by fun_prop))))
  have hlim := hcontAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hval : Real.exp (-eta * Δ / 2) *
      (Real.cosh (Real.sqrt (eta ^ 2 - 4 * (0 : ℝ)) / 2 * Δ) +
        eta / Real.sqrt (eta ^ 2 - 4 * (0 : ℝ)) *
          Real.sinh (Real.sqrt (eta ^ 2 - 4 * (0 : ℝ)) / 2 * Δ)) = 1 := by
    rw [hsqrt0, div_self heta.ne', one_mul, Real.cosh_add_sinh, ← Real.exp_add]
    exact (congrArg Real.exp (by ring)).trans Real.exp_zero
  rwa [hval] at hlim

/-- As $\alpha \downarrow 0^+$, the velocity lag-$\Delta$ autocorrelation $(e^{A\Delta})_{1,1}$
converges to $e^{-\eta\Delta}$ and does not approach `1` for $\eta\Delta > 0$
(`main.tex` line 516). -/
theorem tendsto_inertialVelAutocorr_nhdsWithin_zero {eta : ℝ} (heta : 0 < eta) (Δ : ℝ) :
    Tendsto (fun alpha ↦ NormedSpace.exp (Δ • inertialDriftMat alpha eta) 1 1)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-eta * Δ))) := by
  have hD_pos : 0 < eta ^ 2 := sq_pos_of_pos heta
  have hev : (fun alpha ↦ NormedSpace.exp (Δ • inertialDriftMat alpha eta) 1 1) =ᶠ[𝓝[>] (0 : ℝ)]
      fun alpha ↦ Real.exp (-eta * Δ / 2) *
        (Real.cosh (Real.sqrt (eta ^ 2 - 4 * alpha) / 2 * Δ) -
          eta / Real.sqrt (eta ^ 2 - 4 * alpha) *
            Real.sinh (Real.sqrt (eta ^ 2 - 4 * alpha) / 2 * Δ)) := by
    have hcontD : Continuous (fun alpha : ℝ ↦ eta ^ 2 - 4 * alpha) := by fun_prop
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hcontD.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (by simpa using hD_pos)))] with alpha hD
    rw [exp_inertialDriftMat_overdamped_apply hD Δ 1 1]
    simp [inertialDiscriminant_apply]
  refine Tendsto.congr' hev.symm ?_
  have hsqrt0 : Real.sqrt (eta ^ 2 - 4 * (0 : ℝ)) = eta := by
    rw [mul_zero, sub_zero, Real.sqrt_sq heta.le]
  have hcontAt : ContinuousAt (fun alpha : ℝ ↦ Real.exp (-eta * Δ / 2) *
      (Real.cosh (Real.sqrt (eta ^ 2 - 4 * alpha) / 2 * Δ) -
        eta / Real.sqrt (eta ^ 2 - 4 * alpha) *
          Real.sinh (Real.sqrt (eta ^ 2 - 4 * alpha) / 2 * Δ))) 0 :=
    continuousAt_const.mul ((Real.continuous_cosh.continuousAt.comp (by fun_prop)).sub
      ((continuousAt_const.div (by fun_prop) (by rw [hsqrt0]; exact heta.ne')).mul
        (Real.continuous_sinh.continuousAt.comp (by fun_prop))))
  have hlim := hcontAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hval : Real.exp (-eta * Δ / 2) *
      (Real.cosh (Real.sqrt (eta ^ 2 - 4 * (0 : ℝ)) / 2 * Δ) -
        eta / Real.sqrt (eta ^ 2 - 4 * (0 : ℝ)) *
          Real.sinh (Real.sqrt (eta ^ 2 - 4 * (0 : ℝ)) / 2 * Δ)) = Real.exp (-eta * Δ) := by
    rw [hsqrt0, div_self heta.ne', one_mul, Real.cosh_sub_sinh, ← Real.exp_add]
    congr 1; ring
  rwa [hval] at hlim

/-- In the overdamped regime near bifurcation (`0 < alpha`, `1 + alpha < eta`,
`4 * alpha < eta ^ 2`), the 2D inertial position autocorrelation strictly exceeds the 1D white-noise
autocorrelation $e^{-\alpha\Delta}$ for all `0 < Δ` (`main.tex` line 514). -/
theorem exp_lt_inertialPosAutocorr_of_overdamped {alpha eta Δ : ℝ}
    (halpha : 0 < alpha) (heta_gt : 1 + alpha < eta) (hD_lt : 4 * alpha < eta ^ 2) (hΔ : 0 < Δ) :
    Real.exp (-alpha * Δ) < NormedSpace.exp (Δ • inertialDriftMat alpha eta) 0 0 := by
  have heta : 0 < eta := by linarith
  have hD : 0 < inertialDiscriminant alpha eta := by
    simp only [inertialDiscriminant_apply]; linarith
  set sD := Real.sqrt (inertialDiscriminant alpha eta)
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hD
  have hsD_sq : sD ^ 2 = eta ^ 2 - 4 * alpha := Real.sq_sqrt hD.le
  have hsD_lt_eta : sD < eta := by
    nlinarith [sq_nonneg (eta - sD)]
  have hsinh_pos : 0 < Real.sinh (sD / 2 * Δ) := Real.sinh_pos_iff.mpr (by positivity)
  have hgt_one : 1 < eta / sD := (one_lt_div hsD_pos).mpr hsD_lt_eta
  have hcosh_sinh : Real.exp (sD / 2 * Δ) <
      Real.cosh (sD / 2 * Δ) + (eta / sD) * Real.sinh (sD / 2 * Δ) := by
    rw [← Real.cosh_add_sinh]
    linarith [mul_lt_mul_of_pos_right hgt_one hsinh_pos]
  have hroot : -alpha < (-eta + sD) / 2 := by
    by_cases hdiff : 0 < eta - 2 * alpha
    · have hsq_lt : (eta - 2 * alpha) ^ 2 < sD ^ 2 := by rw [hsD_sq]; nlinarith
      have hlt_sD : eta - 2 * alpha < sD := by nlinarith [sq_nonneg (sD - (eta - 2 * alpha))]
      linarith
    · push Not at hdiff; linarith
  rw [exp_inertialDriftMat_overdamped_apply hD Δ 0 0]
  simp only [Fin.isValue, ite_true]
  calc Real.exp (-alpha * Δ) < Real.exp ((-eta + sD) / 2 * Δ) :=
        Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hroot hΔ)
    _ = Real.exp (-eta * Δ / 2) * Real.exp (sD / 2 * Δ) := by
        rw [← Real.exp_add]; congr 1; ring
    _ < Real.exp (-eta * Δ / 2) *
          (Real.cosh (sD / 2 * Δ) + (eta / sD) * Real.sinh (sD / 2 * Δ)) :=
        mul_lt_mul_of_pos_left hcosh_sinh (Real.exp_pos _)

end InertialEWS

/-! ### 3. Kramers–Duffing Double-Well Potential and Vieta Trigonometric Roots -/

section KramersDuffing

/-- Quartic double-well Duffing potential $U(x, \lambda) = x^4/4 - x^2/2 + \lambda x$
(`main.tex` eq. `\label{eq:Duffing}`, line 520). -/
def duffingPotential (lam x : ℝ) : ℝ := x ^ 4 / 4 - x ^ 2 / 2 + lam * x

theorem duffingPotential_def (lam : ℝ) :
    duffingPotential lam = fun x ↦ x ^ 4 / 4 - x ^ 2 / 2 + lam * x := rfl

@[simp, grind =]
theorem duffingPotential_apply (lam x : ℝ) :
    duffingPotential lam x = x ^ 4 / 4 - x ^ 2 / 2 + lam * x := rfl

/-- Bridge between `duffingPotential lam` and `Bifurcation.cuspPotential (-lam) 1`. -/
theorem duffingPotential_eq_cuspPotential (lam x : ℝ) :
    duffingPotential lam x = Bifurcation.cuspPotential (-lam) 1 x := by
  simp [duffingPotential_apply, Bifurcation.cuspPotential_apply]

/-- Deterministic velocity drift $-U'(x, \lambda) = -x^3 + x - \lambda$ of the Kramers–Duffing
oscillator (`main.tex` eq. `\label{eq:KramersSDE}`, line 526). -/
def duffingDrift (lam x : ℝ) : ℝ := -x ^ 3 + x - lam

theorem duffingDrift_def (lam : ℝ) :
    duffingDrift lam = fun x ↦ -x ^ 3 + x - lam := rfl

@[simp, grind =]
theorem duffingDrift_apply (lam x : ℝ) :
    duffingDrift lam x = -x ^ 3 + x - lam := rfl

/-- Bridge between `duffingDrift lam` and `Bifurcation.cuspNormalForm (-lam) 1`. -/
theorem duffingDrift_eq_cuspNormalForm (lam x : ℝ) :
    duffingDrift lam x = Bifurcation.cuspNormalForm (-lam) 1 x := by
  simp [duffingDrift_apply, Bifurcation.cuspNormalForm_apply]; ring

theorem hasDerivAt_duffingPotential (lam x : ℝ) :
    HasDerivAt (duffingPotential lam) (-duffingDrift lam x) x := by
  rw [duffingPotential_def, duffingDrift_apply]
  exact ((((hasDerivAt_pow 4 x).div_const 4).sub
    ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_id x).const_mul lam)).congr_deriv
    (by norm_num; ring)

theorem deriv_duffingPotential (lam x : ℝ) :
    deriv (duffingPotential lam) x = -duffingDrift lam x :=
  (hasDerivAt_duffingPotential lam x).deriv

theorem hasDerivAt_duffingDrift (lam x : ℝ) :
    HasDerivAt (duffingDrift lam) (-(3 * x ^ 2 - 1)) x := by
  rw [duffingDrift_def]
  exact (((hasDerivAt_pow 3 x).neg.add (hasDerivAt_id x)).sub_const lam).congr_deriv
    (by norm_num; ring)

theorem deriv_duffingDrift (lam x : ℝ) :
    deriv (duffingDrift lam) x = -(3 * x ^ 2 - 1) :=
  (hasDerivAt_duffingDrift lam x).deriv

/-- Critical forcing threshold $\lambda_c = 2 / \sqrt{27}$ (`main.tex` line 529). -/
def duffingCritLam : ℝ := 2 / Real.sqrt 27

theorem duffingCritLam_def : duffingCritLam = 2 / Real.sqrt 27 := rfl

theorem duffingCritLam_pos : 0 < duffingCritLam := by
  rw [duffingCritLam_def]; positivity

theorem duffingCritLam_sq : duffingCritLam ^ 2 = 4 / 27 := by
  rw [duffingCritLam_def, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27)]; norm_num

theorem three_mul_duffingCritLam_sq : (3 * duffingCritLam) ^ 2 = 4 / 3 := by
  calc (3 * duffingCritLam) ^ 2 = 9 * duffingCritLam ^ 2 := by ring
    _ = 4 / 3 := by rw [duffingCritLam_sq]; norm_num

theorem three_mul_duffingCritLam_cube : (3 * duffingCritLam) ^ 3 = 4 * duffingCritLam := by
  calc (3 * duffingCritLam) ^ 3 = (3 * duffingCritLam) ^ 2 * (3 * duffingCritLam) := by ring
    _ = (4 / 3) * (3 * duffingCritLam) := by rw [three_mul_duffingCritLam_sq]
    _ = 4 * duffingCritLam := by ring

theorem abs_lt_duffingCritLam_iff_cuspDiscriminant_pos (lam : ℝ) :
    |lam| < duffingCritLam ↔ 0 < Bifurcation.cuspDiscriminant (-lam) 1 := by
  rw [Bifurcation.cuspDiscriminant_apply, neg_sq, one_pow, mul_one]
  constructor
  · intro habs
    have hsq : lam ^ 2 < 4 / 27 := by
      rw [← sq_abs, ← duffingCritLam_sq]
      exact sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos duffingCritLam_pos]; exact habs)
    linarith
  · intro hpos
    have hsq : |lam| ^ 2 < duffingCritLam ^ 2 := by rw [sq_abs, duffingCritLam_sq]; linarith
    nlinarith [abs_nonneg lam, duffingCritLam_pos]

/-- Vieta trigonometric phase angle $\varphi(\lambda) = \arccos(-\lambda / \lambda_c)$
(`main.tex` line 529). -/
def duffingAngle (lam : ℝ) : ℝ := Real.arccos (-lam / duffingCritLam)

theorem duffingAngle_def (lam : ℝ) : duffingAngle lam = Real.arccos (-lam / duffingCritLam) := rfl

/-- Upper stable equilibrium $\mu_+(\lambda) = 3\lambda_c \cos(\varphi(\lambda)/3)$. -/
def duffingRootPlus (lam : ℝ) : ℝ := 3 * duffingCritLam * Real.cos (duffingAngle lam / 3)
theorem duffingRootPlus_def (lam : ℝ) :
    duffingRootPlus lam = 3 * duffingCritLam * Real.cos (duffingAngle lam / 3) := rfl

/-- Unstable saddle equilibrium $\mu_0(\lambda) = 3\lambda_c \cos((\varphi(\lambda) - 2\pi)/3)$. -/
def duffingRootMid (lam : ℝ) : ℝ :=
  3 * duffingCritLam * Real.cos ((duffingAngle lam - 2 * Real.pi) / 3)
theorem duffingRootMid_def (lam : ℝ) :
    duffingRootMid lam = 3 * duffingCritLam * Real.cos ((duffingAngle lam - 2 * Real.pi) / 3) := rfl

/-- Lower stable equilibrium $\mu_-(\lambda) = 3\lambda_c \cos((\varphi(\lambda) - 4\pi)/3)$. -/
def duffingRootMinus (lam : ℝ) : ℝ :=
  3 * duffingCritLam * Real.cos ((duffingAngle lam - 4 * Real.pi) / 3)
theorem duffingRootMinus_def (lam : ℝ) :
    duffingRootMinus lam =
      3 * duffingCritLam * Real.cos ((duffingAngle lam - 4 * Real.pi) / 3) := rfl

private lemma duffingAngle_mem_Ioo {lam : ℝ} (hlam : |lam| < duffingCritLam) :
    duffingAngle lam ∈ Set.Ioo 0 Real.pi := by
  have habs := abs_lt.mp hlam
  have h1 : -1 < -lam / duffingCritLam := (lt_div_iff₀ duffingCritLam_pos).mpr (by linarith)
  have h2 : -lam / duffingCritLam < 1 := (div_lt_iff₀ duffingCritLam_pos).mpr (by linarith)
  rw [duffingAngle_def]
  exact ⟨Real.arccos_pos.mpr h2, Real.arccos_lt_pi.mpr h1⟩

private lemma duffingDrift_three_mul_crit_cos_eq_zero {lam ψ : ℝ}
    (hcos : Real.cos (3 * ψ) = -lam / duffingCritLam) :
    duffingDrift lam (3 * duffingCritLam * Real.cos ψ) = 0 := by
  have htriple : Real.cos (3 * ψ) = 4 * Real.cos ψ ^ 3 - 3 * Real.cos ψ :=
    Real.cos_three_mul ψ
  have h4 : duffingCritLam * (4 * Real.cos ψ ^ 3 - 3 * Real.cos ψ) = -lam := by
    rw [← htriple, hcos, mul_div_cancel₀ _ duffingCritLam_pos.ne']
  rw [duffingDrift_apply]
  calc -(3 * duffingCritLam * Real.cos ψ) ^ 3 + 3 * duffingCritLam * Real.cos ψ - lam
      = -(3 * duffingCritLam) ^ 3 * Real.cos ψ ^ 3 + 3 * duffingCritLam * Real.cos ψ - lam := by
        ring
    _ = -(4 * duffingCritLam) * Real.cos ψ ^ 3 + 3 * duffingCritLam * Real.cos ψ - lam := by
        rw [three_mul_duffingCritLam_cube]
    _ = -(duffingCritLam * (4 * Real.cos ψ ^ 3 - 3 * Real.cos ψ)) - lam := by ring
    _ = 0 := by rw [h4]; ring

/-- For `|lam| < duffingCritLam`, the three Vieta trigonometric formulas `duffingRootMinus`,
`duffingRootMid`, and `duffingRootPlus` are strictly ordered and exhaust the equilibrium set of
`duffingDrift lam` (`main.tex` line 529). -/
theorem duffingDrift_eq_zero_of_abs_lt {lam : ℝ} (hlam : |lam| < duffingCritLam) :
    duffingDrift lam (duffingRootPlus lam) = 0 ∧
      duffingDrift lam (duffingRootMid lam) = 0 ∧
      duffingDrift lam (duffingRootMinus lam) = 0 ∧
      duffingRootMinus lam < duffingRootMid lam ∧
      duffingRootMid lam < duffingRootPlus lam ∧
      {x : ℝ | duffingDrift lam x = 0} =
        {duffingRootMinus lam, duffingRootMid lam, duffingRootPlus lam} := by
  have habs := abs_lt.mp hlam
  have hcos_φ : Real.cos (duffingAngle lam) = -lam / duffingCritLam := by
    rw [duffingAngle_def]
    exact Real.cos_arccos ((le_div_iff₀ duffingCritLam_pos).mpr (by linarith))
      ((div_le_iff₀ duffingCritLam_pos).mpr (by linarith))
  have hrp : duffingDrift lam (duffingRootPlus lam) = 0 :=
    duffingDrift_three_mul_crit_cos_eq_zero (by
      rw [show 3 * (duffingAngle lam / 3) = duffingAngle lam by ring]; exact hcos_φ)
  have hrm : duffingDrift lam (duffingRootMid lam) = 0 :=
    duffingDrift_three_mul_crit_cos_eq_zero (by
      rw [show 3 * ((duffingAngle lam - 2 * Real.pi) / 3) =
        duffingAngle lam - 2 * Real.pi by ring, Real.cos_sub_two_pi]; exact hcos_φ)
  have hrl : duffingDrift lam (duffingRootMinus lam) = 0 :=
    duffingDrift_three_mul_crit_cos_eq_zero (by
      rw [show 3 * ((duffingAngle lam - 4 * Real.pi) / 3) =
        (duffingAngle lam - 2 * Real.pi) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi, Real.cos_sub_two_pi]; exact hcos_φ)
  obtain ⟨hφ0, hφπ⟩ := duffingAngle_mem_Ioo hlam
  set a1 := duffingAngle lam / 3
  set a2 := (2 * Real.pi - duffingAngle lam) / 3
  set a3 := (2 * Real.pi + duffingAngle lam) / 3
  have ha12 : a1 < a2 := by dsimp only [a1, a2]; linarith
  have ha23 : a2 < a3 := by dsimp only [a2, a3]; linarith
  have hcos_mid : Real.cos ((duffingAngle lam - 2 * Real.pi) / 3) = Real.cos a2 := by
    rw [← Real.cos_neg]; congr 1; dsimp only [a2]; ring
  have hcos_min : Real.cos ((duffingAngle lam - 4 * Real.pi) / 3) = Real.cos a3 := by
    have hshift : (duffingAngle lam - 4 * Real.pi) / 3 = a3 - 2 * Real.pi := by
      dsimp only [a3]; ring
    rw [hshift, Real.cos_sub_two_pi]
  have hlt1 : Real.cos a3 < Real.cos a2 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by dsimp only [a2]; linarith)
      (by dsimp only [a3]; linarith) ha23
  have hlt2 : Real.cos a2 < Real.cos a1 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by dsimp only [a1]; linarith)
      (by dsimp only [a2]; linarith) ha12
  have hc_pos : 0 < 3 * duffingCritLam := mul_pos (by norm_num) duffingCritLam_pos
  have hord1 : duffingRootMinus lam < duffingRootMid lam := by
    rw [duffingRootMinus_def, duffingRootMid_def, hcos_min, hcos_mid]
    exact mul_lt_mul_of_pos_left hlt1 hc_pos
  have hord2 : duffingRootMid lam < duffingRootPlus lam := by
    rw [duffingRootMid_def, duffingRootPlus_def, hcos_mid]
    exact mul_lt_mul_of_pos_left hlt2 hc_pos
  have hset : {x : ℝ | duffingDrift lam x = 0} =
      {duffingRootMinus lam, duffingRootMid lam, duffingRootPlus lam} := by
    have hΔ := (abs_lt_duffingCritLam_iff_cuspDiscriminant_pos lam).mp hlam
    have hncard : {x : ℝ | duffingDrift lam x = 0}.ncard = 3 := by
      have heq : {x : ℝ | duffingDrift lam x = 0} =
          {x : ℝ | Bifurcation.cuspNormalForm (-lam) 1 x = 0} := by
        ext x; simp only [Set.mem_ofPred_eq, duffingDrift_eq_cuspNormalForm]
      rw [heq]; exact Bifurcation.ncard_cuspNormalForm_eq_zero_of_pos hΔ
    have hfin : {x : ℝ | duffingDrift lam x = 0}.Finite := by
      have heq : {x : ℝ | duffingDrift lam x = 0} =
          {x : ℝ | Bifurcation.cuspNormalForm (-lam) 1 x = 0} := by
        ext x; simp only [Set.mem_ofPred_eq, duffingDrift_eq_cuspNormalForm]
      rw [heq]; exact Bifurcation.finite_cuspNormalForm_eq_zero (-lam) 1
    have hsub : ({duffingRootMinus lam, duffingRootMid lam, duffingRootPlus lam} : Set ℝ) ⊆
        {x : ℝ | duffingDrift lam x = 0} := by
      intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard_sub :
        ({duffingRootMinus lam, duffingRootMid lam, duffingRootPlus lam} : Set ℝ).ncard = 3 := by
      rw [ncard_insert_of_notMem, ncard_pair hord2.ne]
      simp [hord1.ne, (hord1.trans hord2).ne]
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hncard, hcard_sub]) hfin).symm
  exact ⟨hrp, hrm, hrl, hord1, hord2, hset⟩

/-- Linearized restoring stiffness $\alpha(\lambda) = \partial_{xx} U(\mu_+(\lambda), \lambda)$
$= 3\mu_+(\lambda)^2 - 1$ (`main.tex` line 531). -/
def duffingStiffnessPlus (lam : ℝ) : ℝ := 3 * duffingRootPlus lam ^ 2 - 1

theorem duffingStiffnessPlus_def (lam : ℝ) :
    duffingStiffnessPlus lam = 3 * duffingRootPlus lam ^ 2 - 1 := rfl

/-- Positivity of $\alpha(\lambda) = 3\mu_+(\lambda)^2 - 1$ and local potential extremum
classification for `|lam| < duffingCritLam` (`main.tex` line 529). -/
theorem duffingStiffnessPlus_pos_and_stability {lam : ℝ} (hlam : |lam| < duffingCritLam) :
    0 < duffingStiffnessPlus lam ∧
      0 < 3 * duffingRootMinus lam ^ 2 - 1 ∧
      3 * duffingRootMid lam ^ 2 - 1 < 0 ∧
      IsLocalMin (duffingPotential lam) (duffingRootPlus lam) ∧
      IsLocalMin (duffingPotential lam) (duffingRootMinus lam) ∧
      IsLocalMax (duffingPotential lam) (duffingRootMid lam) := by
  obtain ⟨hφ0, hφπ⟩ := duffingAngle_mem_Ioo hlam
  obtain ⟨hrp, hrm, hrl, -⟩ := duffingDrift_eq_zero_of_abs_lt hlam
  have hcos_plus : 1 / 2 < Real.cos (duffingAngle lam / 3) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      (by linarith)
  have hcos_minus : Real.cos ((duffingAngle lam - 4 * Real.pi) / 3) < -(1 / 2) := by
    have hshift : (duffingAngle lam - 4 * Real.pi) / 3 =
        (2 * Real.pi + duffingAngle lam) / 3 - 2 * Real.pi := by ring
    rw [hshift, Real.cos_sub_two_pi, show -(1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)
  have hcos_mid_lt : Real.cos ((duffingAngle lam - 2 * Real.pi) / 3) < 1 / 2 := by
    rw [← Real.cos_neg, show -((duffingAngle lam - 2 * Real.pi) / 3) =
      (2 * Real.pi - duffingAngle lam) / 3 by ring, ← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)
  have hcos_mid_gt : -(1 / 2) < Real.cos ((duffingAngle lam - 2 * Real.pi) / 3) := by
    rw [← Real.cos_neg, show -((duffingAngle lam - 2 * Real.pi) / 3) =
      (2 * Real.pi - duffingAngle lam) / 3 by ring,
      show -(1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      (by linarith)
  have hsq_crit := three_mul_duffingCritLam_sq
  have hc_pos : 0 < 3 * duffingCritLam := mul_pos (by norm_num) duffingCritLam_pos
  have hstiff_plus : 0 < duffingStiffnessPlus lam := by
    rw [duffingStiffnessPlus_def, duffingRootPlus_def]
    have h1 : 1 / 4 < Real.cos (duffingAngle lam / 3) ^ 2 := by
      have hm : (1 / 2 : ℝ) * (1 / 2) <
          Real.cos (duffingAngle lam / 3) * Real.cos (duffingAngle lam / 3) :=
        mul_self_lt_mul_self (by norm_num) hcos_plus
      nlinarith
    calc 0 = 3 * ((4 / 3) * (1 / 4)) - 1 := by norm_num
      _ < 3 * ((3 * duffingCritLam) ^ 2 * Real.cos (duffingAngle lam / 3) ^ 2) - 1 := by
        rw [hsq_crit]; linarith
      _ = 3 * (3 * duffingCritLam * Real.cos (duffingAngle lam / 3)) ^ 2 - 1 := by ring
  have hstiff_minus : 0 < 3 * duffingRootMinus lam ^ 2 - 1 := by
    rw [duffingRootMinus_def]
    have h1 : 1 / 4 < Real.cos ((duffingAngle lam - 4 * Real.pi) / 3) ^ 2 := by
      have hm : (1 / 2 : ℝ) * (1 / 2) <
          (-Real.cos ((duffingAngle lam - 4 * Real.pi) / 3)) *
            (-Real.cos ((duffingAngle lam - 4 * Real.pi) / 3)) :=
        mul_self_lt_mul_self (by norm_num) (by linarith)
      nlinarith
    calc 0 = 3 * ((4 / 3) * (1 / 4)) - 1 := by norm_num
      _ < 3 * ((3 * duffingCritLam) ^ 2 *
          Real.cos ((duffingAngle lam - 4 * Real.pi) / 3) ^ 2) - 1 := by
        rw [hsq_crit]; linarith
      _ = 3 * (3 * duffingCritLam * Real.cos ((duffingAngle lam - 4 * Real.pi) / 3)) ^ 2 - 1 := by
        ring
  have hstiff_mid : 3 * duffingRootMid lam ^ 2 - 1 < 0 := by
    rw [duffingRootMid_def]
    have h1 : Real.cos ((duffingAngle lam - 2 * Real.pi) / 3) ^ 2 < 1 / 4 := by nlinarith
    calc 3 * (3 * duffingCritLam * Real.cos ((duffingAngle lam - 2 * Real.pi) / 3)) ^ 2 - 1
        = 3 * ((3 * duffingCritLam) ^ 2 *
            Real.cos ((duffingAngle lam - 2 * Real.pi) / 3) ^ 2) - 1 := by ring
      _ < 3 * ((4 / 3) * (1 / 4)) - 1 := by rw [hsq_crit]; linarith
      _ = 0 := by norm_num
  have hpot_eq : duffingPotential lam = Bifurcation.cuspPotential (-lam) 1 :=
    funext (duffingPotential_eq_cuspPotential lam)
  have hdrift_eq : duffingDrift lam = Bifurcation.cuspNormalForm (-lam) 1 :=
    funext (duffingDrift_eq_cuspNormalForm lam)
  have hmin_p : IsLocalMin (duffingPotential lam) (duffingRootPlus lam) := by
    rw [hpot_eq]
    exact Bifurcation.isLocalMin_cuspPotential_of_deriv_neg
      (by rwa [← hdrift_eq])
      (by rw [← hdrift_eq, deriv_duffingDrift, ← duffingStiffnessPlus_def]
          exact neg_lt_zero.mpr hstiff_plus)
  have hmin_m : IsLocalMin (duffingPotential lam) (duffingRootMinus lam) := by
    rw [hpot_eq]
    exact Bifurcation.isLocalMin_cuspPotential_of_deriv_neg
      (by rwa [← hdrift_eq]) (by rw [← hdrift_eq, deriv_duffingDrift]; linarith)
  have hmax_0 : IsLocalMax (duffingPotential lam) (duffingRootMid lam) := by
    rw [hpot_eq]
    exact Bifurcation.isLocalMax_cuspPotential_of_deriv_pos
      (by rwa [← hdrift_eq]) (by rw [← hdrift_eq, deriv_duffingDrift]; linarith)
  exact ⟨hstiff_plus, hstiff_minus, hstiff_mid, hmin_p, hmin_m, hmax_0⟩

/-- Saddle-node coalescence as $\lambda \uparrow \lambda_c^-$: $\mu_+(\lambda)$ and
$\mu_0(\lambda)$ coalesce at $3\lambda_c / 2 = 1/\sqrt{3}$, $\mu_-(\lambda) \to -3\lambda_c$,
and $\alpha(\lambda) = 3\mu_+(\lambda)^2 - 1 \to 0$ (`main.tex` lines 529–531). -/
theorem tendsto_duffingRoots_and_stiffness_at_crit :
    Tendsto duffingRootPlus (𝓝[<] duffingCritLam) (𝓝 ((3 / 2) * duffingCritLam)) ∧
      Tendsto duffingRootMid (𝓝[<] duffingCritLam) (𝓝 ((3 / 2) * duffingCritLam)) ∧
      Tendsto duffingRootMinus (𝓝[<] duffingCritLam) (𝓝 (-(3 * duffingCritLam))) ∧
      Tendsto duffingStiffnessPlus (𝓝[<] duffingCritLam) (𝓝 0) := by
  have hcont_φ : Continuous duffingAngle := by
    rw [show duffingAngle = fun lam ↦ Real.arccos (-lam / duffingCritLam) from rfl]; fun_prop
  have hφ_lim : Tendsto duffingAngle (𝓝[<] duffingCritLam) (𝓝 Real.pi) := by
    have h0 : duffingAngle duffingCritLam = Real.pi := by
      rw [duffingAngle_def, neg_div, div_self duffingCritLam_pos.ne', Real.arccos_neg_one]
    simpa [h0] using (hcont_φ.tendsto duffingCritLam).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio duffingCritLam))
  have hcos_p : Tendsto (fun lam ↦ Real.cos (duffingAngle lam / 3))
      (𝓝[<] duffingCritLam) (𝓝 (1 / 2)) := by
    simpa [Function.comp_def, Real.cos_pi_div_three] using
      (Real.continuous_cos.tendsto (Real.pi / 3)).comp (hφ_lim.div_const 3)
  have hcos_m : Tendsto (fun lam ↦ Real.cos ((duffingAngle lam - 2 * Real.pi) / 3))
      (𝓝[<] duffingCritLam) (𝓝 (1 / 2)) := by
    have harg : Tendsto (fun lam ↦ (duffingAngle lam - 2 * Real.pi) / 3)
        (𝓝[<] duffingCritLam) (𝓝 (-Real.pi / 3)) := by
      have h1 := (hφ_lim.sub (tendsto_const_nhds (x := 2 * Real.pi))).div_const 3
      rwa [show (Real.pi - 2 * Real.pi) / 3 = -Real.pi / 3 by ring] at h1
    have hval : Real.cos (-Real.pi / 3) = 1 / 2 := by
      rw [neg_div, Real.cos_neg, Real.cos_pi_div_three]
    simpa [Function.comp_def, hval] using
      (Real.continuous_cos.tendsto (-Real.pi / 3)).comp harg
  have hcos_l : Tendsto (fun lam ↦ Real.cos ((duffingAngle lam - 4 * Real.pi) / 3))
      (𝓝[<] duffingCritLam) (𝓝 (-1)) := by
    have harg : Tendsto (fun lam ↦ (duffingAngle lam - 4 * Real.pi) / 3)
        (𝓝[<] duffingCritLam) (𝓝 (-Real.pi)) := by
      have h1 := (hφ_lim.sub (tendsto_const_nhds (x := 4 * Real.pi))).div_const 3
      rwa [show (Real.pi - 4 * Real.pi) / 3 = -Real.pi by ring] at h1
    have hval : Real.cos (-Real.pi) = -1 := by rw [Real.cos_neg, Real.cos_pi]
    simpa [Function.comp_def, hval] using
      (Real.continuous_cos.tendsto (-Real.pi)).comp harg
  have hp_lim : Tendsto duffingRootPlus (𝓝[<] duffingCritLam) (𝓝 ((3 / 2) * duffingCritLam)) := by
    convert hcos_p.const_mul (3 * duffingCritLam) using 2
    · simp [duffingRootPlus_def]
    · ring
  have hm_lim : Tendsto duffingRootMid (𝓝[<] duffingCritLam) (𝓝 ((3 / 2) * duffingCritLam)) := by
    convert hcos_m.const_mul (3 * duffingCritLam) using 2
    · simp [duffingRootMid_def]
    · ring
  have hl_lim : Tendsto duffingRootMinus (𝓝[<] duffingCritLam) (𝓝 (-(3 * duffingCritLam))) := by
    convert hcos_l.const_mul (3 * duffingCritLam) using 2
    · simp [duffingRootMinus_def]
    · ring
  have hstiff_lim : Tendsto duffingStiffnessPlus (𝓝[<] duffingCritLam) (𝓝 0) := by
    have h1 := ((hp_lim.pow 2).const_mul 3).sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hval : 3 * ((3 / 2) * duffingCritLam) ^ 2 - 1 = 0 := by
      calc 3 * ((3 / 2) * duffingCritLam) ^ 2 - 1
          = (3 / 4) * (3 * duffingCritLam) ^ 2 - 1 := by ring
        _ = 0 := by rw [three_mul_duffingCritLam_sq]; norm_num
    rwa [hval] at h1
  exact ⟨hp_lim, hm_lim, hl_lim, hstiff_lim⟩

/-- Stationary position variance
$\mathrm{Var}(X_t^{[DW, 2D]}) = \sigma^2 / (2\eta(3\mu_+(\lambda)^2 - 1))$ (`main.tex` line 532). -/
def duffingPosVar2D (lam eta sigma : ℝ) : ℝ :=
  inertialPosVar (duffingStiffnessPlus lam) eta sigma

theorem duffingPosVar2D_def (lam eta sigma : ℝ) :
    duffingPosVar2D lam eta sigma = sigma ^ 2 / (2 * eta * (3 * duffingRootPlus lam ^ 2 - 1)) := rfl

/-- Divergence of $\mathrm{Var}(X_t^{[DW, 2D]})$ as $\lambda \uparrow \lambda_c^-$ (`main.tex`
line 532). -/
theorem tendsto_duffingPosVar2D_atTop {eta sigma : ℝ} (heta : 0 < eta) (hsigma : sigma ≠ 0) :
    Tendsto (fun lam ↦ duffingPosVar2D lam eta sigma) (𝓝[<] duffingCritLam) atTop := by
  have hev : Tendsto duffingStiffnessPlus (𝓝[<] duffingCritLam) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_duffingRoots_and_stiffness_at_crit.2.2.2, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_self duffingCritLam_pos)] with lam hlam
    have habs : |lam| < duffingCritLam := abs_lt.mpr ⟨hlam.1, hlam.2⟩
    exact (duffingStiffnessPlus_pos_and_stability habs).1
  exact (tendsto_inertialPosVar_nhdsWithin_zero heta hsigma).comp hev

/-- Variance-matched 1D vs 2D Duffing comparison (`main.tex` line 533): setting
$\sigma_{1D} = \sigma_{2D} / \eta$ and $\alpha_{1D} = \alpha_{2D} / \eta$ gives identical
stationary variances $\sigma_{1D}^2 / (2\alpha_{1D}) = \sigma_{2D}^2 / (2\eta\alpha_{2D})$. -/
theorem duffing_matched_1D_2D_variance (lam : ℝ) {eta : ℝ} (heta : eta ≠ 0) (sigma2D : ℝ) :
    (sigma2D / eta) ^ 2 / (2 * (duffingStiffnessPlus lam / eta)) =
      duffingPosVar2D lam eta sigma2D := by
  simp only [duffingPosVar2D_def, duffingStiffnessPlus_def]; field_simp [heta]

end KramersDuffing

end Papers.arxiv_2609_01164

end

