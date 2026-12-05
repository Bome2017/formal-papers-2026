module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raquel Bosch-Romeu, Antonio Falcó,
   osé-Antonio Rodríguez-Gallego, "Density-Matrix Spectral Embeddings for Categorical Data:
   Operator Structure and Stability", arXiv:2603.01975 (v1), https://arxiv.org/abs/2603.01975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01975.HellingerGeometry
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Probability.Concentration.BoundedMomentsMGF
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite-Sample Multinomial Concentration for the Class-Normalized Density Operator

This module formalizes Subsection 5.4 of `arXiv:2603.01975v1`: the uniform strict positivity
assumption on population class profiles, the Lipschitz-type spectral perturbation bound from
amplitude factors `Ψ` to `ρ_⋆ = (1/k) Ψ Ψᵀ`, the square-root Lipschitz bound on `[pmin / 2, 1]`,
the high-probability multinomial concentration theorem for `‖ρ̂_⋆ - ρ_⋆‖₂` via Hoeffding's
inequality (`HasSubgaussianMGF`) and a union bound over `(y, i)`, the survey-space specialization
on `surveyConcatSpace`, and a joint non-vacuity witness constructed on `Measure.pi` and
`PMF.toMeasure`.

## Main declarations

- `HasMinProfilePositivity`: uniform positivity `0 < pmin < 1` and `pmin ≤ (p y).weights i`.
- `amplitudeMatrixFromFn`, `amplitudeDensityOp`: entrywise square-root amplitude matrix and
  associated class-normalized density operator `(1/k) • (Ψ * Ψᵀ)`.
- `amplitudeDensityOp_sub_norm_le`: factor-to-operator perturbation inequality
  `‖ρ̂ - ρ‖₂ ≤ (1/k) (‖Ψ̂ - Ψ‖₂² + 2 ‖Ψ‖₂ ‖Ψ̂ - Ψ‖₂)`.
- `abs_sqrt_sub_sqrt_le`, `abs_sqrt_sub_sqrt_le_of_ge_half`, `abs_sqrt_sub_sqrt_le_on_Icc`,
  `l2_opNorm_amplitudeMatrixFromFn_sub_le`: square-root Lipschitz bounds on `[pmin / 2, 1]` and
  induced spectral-norm transfer `‖Ψ(p̂) - Ψ(p)‖₂ ≤ √(kd / (2 pmin)) * t`.
- `nMin`, `empProfile`, `empAmplitudeMatrix`, `empDensityOp`, `profileDevThreshold`,
  `amplitudePerturbRadius`, `hoeffding_empProfile_coord`, `rho_perturbation_multinomial`,
  `rho_perturbation_multinomial_supNorm`: coordinate-wise Hoeffding bound and simultaneous
  high-probability concentration of empirical profiles and `ρ̂_⋆`.
- `surveyNormalizedObs`, `surveyFreqMatrix`, `classProfile_surveyFreqMatrix_eq_empProfile`,
  `classNormDensityOp_surveyFreqMatrix_eq_empDensityOp`, `rho_perturbation_survey`: specialization
  to i.i.d. one-hot survey vectors in `surveyConcatSpace m`.
- `multinomialWitnessSurveyDims`, `multinomialWitnessProfiles`, `multinomialWitnessSampleCount`,
  `multinomialWitnessMeasure`, `multinomialWitnessSurveyObs`,
  `multinomial_witness_positivity_transfer`, `multinomial_witness_joint_nonvacuity`: concrete
  two-class, `100`-sample-per-class product probability witness on `PMF.toMeasure` and
  `Measure.pi`.

## Source correspondence

- `\label{subsec:perturbation_bound}` (`DMM_paper_v1.tex:739-966`):
  - `\label{ass:positivity_profiles}` -> `HasMinProfilePositivity`
  - `\label{lem:rho_lipschitz_in_psi}` -> `amplitudeDensityOp_sub_norm_le`
  - `\label{thm:rho_perturbation_multinomial}` -> `rho_perturbation_multinomial`,
    `rho_perturbation_multinomial_supNorm`, `rho_perturbation_survey`
  - `\label{eq:positivity_transfer_condition}` -> `profileDevThreshold` bound `≤ pmin / 2`
  - `\label{eq:uniform_profile_bound_nmin}` -> first conjunct in `rho_perturbation_multinomial`
  - `\label{eq:rho_bound_eps}`, `\label{eq:epsilon_def_nmin}` -> second conjunct with
    `amplitudePerturbRadius`.

## Formalization Notes

None (routine positivity guard `1 ≤ n y` for all `y` so `1 ≤ nMin n` replaces the minor `n_min ≥ 0`
typo in the display defining `n_min`, matching the preceding hypothesis `n_y ≥ 1`).
-/

public section

namespace Papers.arxiv_2603_01975

open scoped BigOperators Matrix Matrix.Norms.L2Operator NNReal

/-! ### 1. Strict Positivity Assumption and Amplitude Operator Definitions -/

/-- Uniform strict positivity assumption (`ass:positivity_profiles`) on population class profiles
`p : Fin k → Convexity.StdSimplex ℝ (Fin d)`: `pmin ∈ (0, 1)` and `pmin ≤ (p y).weights i`. -/
def HasMinProfilePositivity {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d))
    (pmin : ℝ) : Prop :=
  pmin ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ (y : Fin k) (i : Fin d), pmin ≤ (p y).weights i

/-- Unfolding lemma for `HasMinProfilePositivity`. -/
theorem hasMinProfilePositivity_def {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d))
    (pmin : ℝ) :
    HasMinProfilePositivity p pmin ↔
      pmin ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ (y : Fin k) (i : Fin d), pmin ≤ (p y).weights i := by rfl

/-- Expanded characterization of `HasMinProfilePositivity`. -/
@[simp, grind =]
theorem hasMinProfilePositivity_iff {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d))
    (pmin : ℝ) :
    HasMinProfilePositivity p pmin ↔
      0 < pmin ∧ pmin < 1 ∧ ∀ (y : Fin k) (i : Fin d), pmin ≤ (p y).weights i := by
  simp only [hasMinProfilePositivity_def, Set.mem_Ioo, and_assoc]

/-- Every coordinate weight of a `Convexity.StdSimplex ℝ (Fin d)` is at most `1`. -/
theorem stdSimplex_weights_le_one {d : ℕ} (p : Convexity.StdSimplex ℝ (Fin d)) (i : Fin d) :
    p.weights i ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ p.weights_nonneg j) (Finset.mem_univ i)).trans_eq
    p.total_of_fintype

/-- Entrywise square-root amplitude matrix `Ψ(p) ∈ ℝ^{d × k}` from `p : Fin k → Fin d → ℝ`. -/
noncomputable def amplitudeMatrixFromFn {d k : ℕ} (p : Fin k → Fin d → ℝ) :
    Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i y ↦ Real.sqrt (p y i)

/-- Unfolding lemma for `amplitudeMatrixFromFn`. -/
theorem amplitudeMatrixFromFn_def {d k : ℕ} (p : Fin k → Fin d → ℝ) :
    amplitudeMatrixFromFn p = Matrix.of fun i y ↦ Real.sqrt (p y i) := by rfl

/-- Entrywise evaluation of `amplitudeMatrixFromFn`. -/
@[simp, grind =]
theorem amplitudeMatrixFromFn_apply {d k : ℕ} (p : Fin k → Fin d → ℝ) (i : Fin d) (y : Fin k) :
    amplitudeMatrixFromFn p i y = Real.sqrt (p y i) := by rfl

/-- `amplitudeMatrixFromFn` agrees with `simplexAmplitudeMatrix` on simplex weights. -/
theorem amplitudeMatrixFromFn_simplex {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    amplitudeMatrixFromFn (fun y i ↦ (p y).weights i) = simplexAmplitudeMatrix p := by
  ext i y; simp

/-- Normalized second-moment density operator `(1 / k) • (Ψ * Ψᵀ)`. -/
noncomputable def amplitudeDensityOp {d k : ℕ} (Ψ : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((k : ℝ)⁻¹) • (Ψ * Ψᵀ)

/-- Unfolding lemma for `amplitudeDensityOp`. -/
theorem amplitudeDensityOp_def {d k : ℕ} (Ψ : Matrix (Fin d) (Fin k) ℝ) :
    amplitudeDensityOp Ψ = ((k : ℝ)⁻¹) • (Ψ * Ψᵀ) := by rfl

/-- Entrywise evaluation of `amplitudeDensityOp`. -/
@[simp, grind =]
theorem amplitudeDensityOp_apply {d k : ℕ} (Ψ : Matrix (Fin d) (Fin k) ℝ) (i j : Fin d) :
    amplitudeDensityOp Ψ i j = (k : ℝ)⁻¹ * ∑ y : Fin k, Ψ i y * Ψ j y := by
  simp only [amplitudeDensityOp_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply]

/-- `amplitudeDensityOp (simplexAmplitudeMatrix p)` equals `simplexDensityOp p`. -/
theorem amplitudeDensityOp_simplexAmplitudeMatrix {d k : ℕ}
    (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    amplitudeDensityOp (simplexAmplitudeMatrix p) = simplexDensityOp p := by
  rw [amplitudeDensityOp_def, simplexDensityOp_def]

/-! ### 2. Factor-to-Operator Perturbation Lemma (`lem:rho_lipschitz_in_psi`) -/

/-- Factor-to-operator spectral perturbation bound (`lem:rho_lipschitz_in_psi`):
`‖amplitudeDensityOp Ψn - amplitudeDensityOp Ψ‖ ≤ (k : ℝ)⁻¹ * (‖Ψn - Ψ‖ ^ 2 + 2 * ‖Ψ‖ * ‖Ψn - Ψ‖)`.
-/
theorem amplitudeDensityOp_sub_norm_le {d k : ℕ} (Ψ Ψn : Matrix (Fin d) (Fin k) ℝ) :
    ‖amplitudeDensityOp Ψn - amplitudeDensityOp Ψ‖ ≤
      (k : ℝ)⁻¹ * (‖Ψn - Ψ‖ ^ 2 + 2 * ‖Ψ‖ * ‖Ψn - Ψ‖) := by
  let Δ : Matrix (Fin d) (Fin k) ℝ := Ψn - Ψ
  have hΨn : Ψn = Ψ + Δ := by simp [Δ]
  have hdiff : Ψn * Ψnᵀ - Ψ * Ψᵀ = Ψ * Δᵀ + Δ * Ψᵀ + Δ * Δᵀ := by
    rw [hΨn, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]; abel
  have hnorm_t : ∀ A : Matrix (Fin d) (Fin k) ℝ, ‖Aᵀ‖ = ‖A‖ := fun A ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A
  have h1 : ‖Ψ * Δᵀ‖ ≤ ‖Ψ‖ * ‖Δ‖ := (Matrix.l2_opNorm_mul Ψ Δᵀ).trans_eq (by rw [hnorm_t Δ])
  have h2 : ‖Δ * Ψᵀ‖ ≤ ‖Ψ‖ * ‖Δ‖ :=
    (Matrix.l2_opNorm_mul Δ Ψᵀ).trans_eq (by rw [hnorm_t Ψ, mul_comm])
  have h3 : ‖Δ * Δᵀ‖ ≤ ‖Δ‖ ^ 2 :=
    (Matrix.l2_opNorm_mul Δ Δᵀ).trans_eq (by rw [hnorm_t Δ, sq])
  have hsum : ‖Ψn * Ψnᵀ - Ψ * Ψᵀ‖ ≤ ‖Δ‖ ^ 2 + 2 * ‖Ψ‖ * ‖Δ‖ := by
    rw [hdiff]
    calc ‖Ψ * Δᵀ + Δ * Ψᵀ + Δ * Δᵀ‖
        ≤ ‖Ψ * Δᵀ + Δ * Ψᵀ‖ + ‖Δ * Δᵀ‖ := norm_add_le _ _
      _ ≤ (‖Ψ * Δᵀ‖ + ‖Δ * Ψᵀ‖) + ‖Δ * Δᵀ‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖Ψ‖ * ‖Δ‖ + ‖Ψ‖ * ‖Δ‖) + ‖Δ‖ ^ 2 := add_le_add (add_le_add h1 h2) h3
      _ = ‖Δ‖ ^ 2 + 2 * ‖Ψ‖ * ‖Δ‖ := by ring
  rw [amplitudeDensityOp_def, amplitudeDensityOp_def, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg k))

/-- Specialization of `amplitudeDensityOp_sub_norm_le` to a population simplex family `p`. -/
theorem amplitudeDensityOp_sub_simplexDensityOp_norm_le {d k : ℕ}
    (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) (Ψn : Matrix (Fin d) (Fin k) ℝ) :
    ‖amplitudeDensityOp Ψn - simplexDensityOp p‖ ≤
      (k : ℝ)⁻¹ * (‖Ψn - simplexAmplitudeMatrix p‖ ^ 2 +
        2 * ‖simplexAmplitudeMatrix p‖ * ‖Ψn - simplexAmplitudeMatrix p‖) := by
  rw [← amplitudeDensityOp_simplexAmplitudeMatrix p]
  exact amplitudeDensityOp_sub_norm_le (simplexAmplitudeMatrix p) Ψn

/-! ### 3. Square-Root Lipschitz Bound on `[pmin / 2, 1]` and Amplitude Matrix Transfer -/

section FrobeniusBridge
open scoped Matrix.Norms.Frobenius

private lemma l2_opNorm_le_sqrt_sum_sq {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) :
    @Norm.norm (Matrix (Fin d) (Fin k) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A ≤
      Real.sqrt (∑ i : Fin d, ∑ y : Fin k, A i y ^ 2) := by
  refine (Matrix.l2_opNorm_le_frobeniusNorm A).trans_eq ?_
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

end FrobeniusBridge

/-- Square-root Lipschitz bound on `[c, ∞)` for `0 < c`: `|√a - √b| ≤ |a - b| / (2 * √c)`. -/
theorem abs_sqrt_sub_sqrt_le {c a b : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| / (2 * Real.sqrt c) := by
  have ha0 : 0 ≤ a := hc.le.trans ha
  have hb0 : 0 ≤ b := hc.le.trans hb
  have hsqrt_c : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsum_ge : 2 * Real.sqrt c ≤ Real.sqrt a + Real.sqrt b :=
    by linarith [Real.sqrt_le_sqrt ha, Real.sqrt_le_sqrt hb]
  have hsum_pos : 0 < Real.sqrt a + Real.sqrt b := by linarith
  have hid : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    calc (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b)
        = Real.sqrt a ^ 2 - Real.sqrt b ^ 2 := by ring
      _ = a - b := by rw [Real.sq_sqrt ha0, Real.sq_sqrt hb0]
  have habs : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hid]
  calc |Real.sqrt a - Real.sqrt b|
      = |a - b| / (Real.sqrt a + Real.sqrt b) := by
          rw [← habs, mul_div_cancel_right₀ _ hsum_pos.ne']
    _ ≤ |a - b| / (2 * Real.sqrt c) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsum_ge

/-- Square-root Lipschitz bound on `[pmin / 2, ∞)` for `0 < pmin`. -/
theorem abs_sqrt_sub_sqrt_le_of_ge_half {pmin a b : ℝ} (hpmin : 0 < pmin)
    (ha : pmin / 2 ≤ a) (hb : pmin / 2 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| / Real.sqrt (2 * pmin) := by
  have hsqrt_eq : 2 * Real.sqrt (pmin / 2) = Real.sqrt (2 * pmin) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  rw [← hsqrt_eq]
  exact abs_sqrt_sub_sqrt_le (half_pos hpmin) ha hb

/-- Exact `[pmin / 2, 1]` interval formulation of the square-root Lipschitz bound. -/
theorem abs_sqrt_sub_sqrt_le_on_Icc {pmin a b : ℝ} (hpmin : 0 < pmin)
    (ha : a ∈ Set.Icc (pmin / 2) 1) (hb : b ∈ Set.Icc (pmin / 2) 1) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| / Real.sqrt (2 * pmin) :=
  abs_sqrt_sub_sqrt_le_of_ge_half hpmin ha.1 hb.1

/-- Spectral-norm transfer from entrywise profile deviations to amplitude matrices:
if `pHat y i ≥ pmin / 2` and `|pHat y i - (p y).weights i| ≤ t` (`0 ≤ t`), then
`‖amplitudeMatrixFromFn pHat - simplexAmplitudeMatrix p‖ ≤ √(k * d / (2 * pmin)) * t`. -/
theorem l2_opNorm_amplitudeMatrixFromFn_sub_le {d k : ℕ}
    {p : Fin k → Convexity.StdSimplex ℝ (Fin d)} {pmin t : ℝ}
    (hp_pos : HasMinProfilePositivity p pmin) (pHat : Fin k → Fin d → ℝ)
    (hpHat_pos : ∀ (y : Fin k) (i : Fin d), pmin / 2 ≤ pHat y i) (ht_nonneg : 0 ≤ t)
    (hdiff : ∀ (y : Fin k) (i : Fin d), |pHat y i - (p y).weights i| ≤ t) :
    ‖amplitudeMatrixFromFn pHat - simplexAmplitudeMatrix p‖ ≤
      Real.sqrt ((k : ℝ) * (d : ℝ) / (2 * pmin)) * t := by
  have hpmin : 0 < pmin := (hasMinProfilePositivity_iff p pmin).mp hp_pos |>.1
  have hp_ge : ∀ (y : Fin k) (i : Fin d), pmin / 2 ≤ (p y).weights i := fun y i ↦
    (by linarith : pmin / 2 ≤ pmin).trans (((hasMinProfilePositivity_iff p pmin).mp hp_pos).2.2 y i)
  have hentry_sq : ∀ (i : Fin d) (y : Fin k),
      ((amplitudeMatrixFromFn pHat - simplexAmplitudeMatrix p) i y) ^ 2 ≤
        t ^ 2 / (2 * pmin) := fun i y ↦ by
    have h1 : |Real.sqrt (pHat y i) - Real.sqrt ((p y).weights i)| ≤
        t / Real.sqrt (2 * pmin) :=
      (abs_sqrt_sub_sqrt_le_of_ge_half hpmin (hpHat_pos y i) (hp_ge y i)).trans
        (div_le_div_of_nonneg_right (hdiff y i) (Real.sqrt_nonneg _))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, div_pow, Real.sq_sqrt (by positivity)] at hsq
    simpa [Matrix.sub_apply, amplitudeMatrixFromFn_apply, simplexAmplitudeMatrix_apply] using hsq
  have hsum_sq :
      ∑ i : Fin d, ∑ y : Fin k, ((amplitudeMatrixFromFn pHat - simplexAmplitudeMatrix p) i y) ^ 2 ≤
        ((k : ℝ) * (d : ℝ) / (2 * pmin)) * t ^ 2 := by
    calc ∑ i : Fin d, ∑ y : Fin k,
            ((amplitudeMatrixFromFn pHat - simplexAmplitudeMatrix p) i y) ^ 2
        ≤ ∑ _i : Fin d, ∑ _y : Fin k, (t ^ 2 / (2 * pmin)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun y _ ↦ hentry_sq i y
      _ = (d : ℝ) * ((k : ℝ) * (t ^ 2 / (2 * pmin))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((k : ℝ) * (d : ℝ) / (2 * pmin)) * t ^ 2 := by ring
  calc ‖amplitudeMatrixFromFn pHat - simplexAmplitudeMatrix p‖
      ≤ Real.sqrt (∑ i : Fin d, ∑ y : Fin k,
          ((amplitudeMatrixFromFn pHat - simplexAmplitudeMatrix p) i y) ^ 2) :=
        l2_opNorm_le_sqrt_sum_sq _
    _ ≤ Real.sqrt (((k : ℝ) * (d : ℝ) / (2 * pmin)) * t ^ 2) := Real.sqrt_le_sqrt hsum_sq
    _ = Real.sqrt ((k : ℝ) * (d : ℝ) / (2 * pmin)) * Real.sqrt (t ^ 2) :=
        Real.sqrt_mul (by positivity) _
    _ = Real.sqrt ((k : ℝ) * (d : ℝ) / (2 * pmin)) * t := by rw [Real.sqrt_sq ht_nonneg]

/-! ### 4. Multinomial Concentration (`thm:rho_perturbation_multinomial`) & Survey Corollary -/

/-- Minimum per-class sample count `n_min = min_{y : Fin k} n y` (`0` if `k = 0`). -/
def nMin {k : ℕ} (n : Fin k → ℕ) : ℕ :=
  if h : (Finset.univ : Finset (Fin k)).Nonempty then Finset.univ.inf' h n else 0

/-- Unfolding lemma for `nMin`. -/
theorem nMin_def {k : ℕ} (n : Fin k → ℕ) :
    nMin n = if h : (Finset.univ : Finset (Fin k)).Nonempty then Finset.univ.inf' h n else 0 := by
  rfl

/-- For `0 < k`, `nMin n` equals `Finset.univ.inf' ... n`. -/
theorem nMin_eq_inf' {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) :
    nMin n = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) n := by
  simp [nMin_def, Fin.pos_iff_nonempty.mp hk]

/-- For every `y : Fin k`, `nMin n ≤ n y`. -/
theorem nMin_le {k : ℕ} (n : Fin k → ℕ) (y : Fin k) : nMin n ≤ n y := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨y, Finset.mem_univ y⟩
  simp only [nMin_def, hne, ↓reduceDIte]
  exact Finset.inf'_le n (Finset.mem_univ y)

/-- If `0 < k` and `∀ y, 1 ≤ n y`, then `1 ≤ nMin n`. -/
theorem one_le_nMin {k : ℕ} (hk : 0 < k) {n : Fin k → ℕ} (hn : ∀ y : Fin k, 1 ≤ n y) :
    1 ≤ nMin n := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  simp only [nMin_def, hne, ↓reduceDIte, Finset.le_inf'_iff]
  exact fun y _ ↦ hn y

/-- For a constant sample count `n = fun _ ↦ N` and `0 < k`, `nMin n = N`. -/
theorem nMin_const {k : ℕ} (hk : 0 < k) (N : ℕ) : nMin (fun _ : Fin k ↦ N) = N := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  rw [nMin_eq_inf' hk]
  exact le_antisymm (Finset.inf'_le _ (Classical.choose_spec hne))
    (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)

/-- Empirical profile `p̂_y(i)(ω) = (n y)⁻¹ * ∑ ℓ : Fin (n y), X y ℓ ω i`. -/
noncomputable def empProfile {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*}
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ) (y : Fin k) (i : Fin d) (ω : Ω) : ℝ :=
  ((n y : ℝ)⁻¹) * ∑ ℓ : Fin (n y), X y ℓ ω i

/-- Unfolding lemma for `empProfile`. -/
theorem empProfile_def {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*}
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ) (y : Fin k) (i : Fin d) :
    empProfile X y i = fun ω ↦ ((n y : ℝ)⁻¹) * ∑ ℓ : Fin (n y), X y ℓ ω i := by rfl

/-- Entrywise evaluation of `empProfile`. -/
@[simp, grind =]
theorem empProfile_apply {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*}
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ) (y : Fin k) (i : Fin d) (ω : Ω) :
    empProfile X y i ω = ((n y : ℝ)⁻¹) * ∑ ℓ : Fin (n y), X y ℓ ω i := by rfl

/-- Empirical amplitude matrix `Ψ_n(ω) = [√p̂_1(ω) | ... | √p̂_k(ω)] ∈ ℝ^{d × k}`. -/
noncomputable def empAmplitudeMatrix {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*}
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ) (ω : Ω) : Matrix (Fin d) (Fin k) ℝ :=
  amplitudeMatrixFromFn (fun y i ↦ empProfile X y i ω)

/-- Unfolding lemma for `empAmplitudeMatrix`. -/
theorem empAmplitudeMatrix_def {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*}
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ) (ω : Ω) :
    empAmplitudeMatrix X ω = amplitudeMatrixFromFn (fun y i ↦ empProfile X y i ω) := by rfl

/-- Entrywise evaluation of `empAmplitudeMatrix`. -/
@[simp, grind =]
theorem empAmplitudeMatrix_apply {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*}
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ) (ω : Ω) (i : Fin d) (y : Fin k) :
    empAmplitudeMatrix X ω i y = Real.sqrt (empProfile X y i ω) := by
  rw [empAmplitudeMatrix_def, amplitudeMatrixFromFn_apply]

/-- Empirical class-normalized density operator `ρ̂_⋆(ω) = (1/k) • (Ψ_n(ω) * Ψ_n(ω)ᵀ)`. -/
noncomputable def empDensityOp {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*}
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  amplitudeDensityOp (empAmplitudeMatrix X ω)

/-- Unfolding lemma for `empDensityOp`. -/
theorem empDensityOp_def {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*}
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ) (ω : Ω) :
    empDensityOp X ω = amplitudeDensityOp (empAmplitudeMatrix X ω) := by rfl

/-- Entrywise evaluation of `empDensityOp`. -/
@[simp, grind =]
theorem empDensityOp_apply {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*}
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ) (ω : Ω) (i j : Fin d) :
    empDensityOp X ω i j =
      (k : ℝ)⁻¹ * ∑ y : Fin k, Real.sqrt (empProfile X y i ω) * Real.sqrt (empProfile X y j ω) := by
  rw [empDensityOp_def, amplitudeDensityOp_apply]
  simp only [empAmplitudeMatrix_apply]

/-- Uniform profile deviation threshold `√(log(4 d k / δ) / (2 n_min))`. -/
noncomputable def profileDevThreshold (d k nmin : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (Real.log (4 * (d : ℝ) * (k : ℝ) / δ) / (2 * (nmin : ℝ)))

/-- Unfolding lemma for `profileDevThreshold`. -/
theorem profileDevThreshold_def (d k nmin : ℕ) (δ : ℝ) :
    profileDevThreshold d k nmin δ =
      Real.sqrt (Real.log (4 * (d : ℝ) * (k : ℝ) / δ) / (2 * (nmin : ℝ))) := by rfl

/-- `profileDevThreshold` is always nonnegative. -/
theorem profileDevThreshold_nonneg (d k nmin : ℕ) (δ : ℝ) :
    0 ≤ profileDevThreshold d k nmin δ :=
  Real.sqrt_nonneg _

/-- Squaring `profileDevThreshold` when `0 < d`, `0 < k`, `0 < nmin`, and `0 < δ ≤ 1`. -/
theorem profileDevThreshold_sq {d k nmin : ℕ} {δ : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hn : 0 < nmin) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) :
    profileDevThreshold d k nmin δ ^ 2 =
      Real.log (4 * (d : ℝ) * (k : ℝ) / δ) / (2 * (nmin : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have harg : (1 : ℝ) ≤ 4 * (d : ℝ) * (k : ℝ) / δ := by rw [one_le_div hδ0]; nlinarith
  rw [profileDevThreshold_def, Real.sq_sqrt (div_nonneg (Real.log_nonneg harg) (by positivity))]

/-- Amplitude matrix perturbation radius `ε = √(k d log(4 d k / δ) / (4 pmin n_min))`. -/
noncomputable def amplitudePerturbRadius (d k nmin : ℕ) (pmin δ : ℝ) : ℝ :=
  Real.sqrt ((k : ℝ) * (d : ℝ) * Real.log (4 * (d : ℝ) * (k : ℝ) / δ) /
    (4 * pmin * (nmin : ℝ)))

/-- Unfolding lemma for `amplitudePerturbRadius`. -/
theorem amplitudePerturbRadius_def (d k nmin : ℕ) (pmin δ : ℝ) :
    amplitudePerturbRadius d k nmin pmin δ =
      Real.sqrt ((k : ℝ) * (d : ℝ) * Real.log (4 * (d : ℝ) * (k : ℝ) / δ) /
        (4 * pmin * (nmin : ℝ))) := by rfl

/-- Factorization `ε = √(k d / (2 pmin)) * profileDevThreshold d k nmin δ` for `0 ≤ pmin`. -/
theorem amplitudePerturbRadius_eq_mul_profileDevThreshold (d k nmin : ℕ) {pmin : ℝ}
    (hpmin : 0 ≤ pmin) (δ : ℝ) :
    amplitudePerturbRadius d k nmin pmin δ =
      Real.sqrt ((k : ℝ) * (d : ℝ) / (2 * pmin)) * profileDevThreshold d k nmin δ := by
  rw [amplitudePerturbRadius_def, profileDevThreshold_def, ← Real.sqrt_mul (by positivity)]
  congr 1; ring

private lemma hasSubgaussianMGF_empProfile_sub {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) (hn_pos : ∀ y : Fin k, 1 ≤ n y)
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ)
    (hmeas : ∀ (y : Fin k) (ℓ : Fin (n y)) (i : Fin d), AEMeasurable (fun ω ↦ X y ℓ ω i) μ)
    (hmem : ∀ (y : Fin k) (ℓ : Fin (n y)), ∀ᵐ ω ∂μ, ∀ i : Fin d, X y ℓ ω i ∈ Set.Icc (0 : ℝ) 1)
    (hindep : ∀ (y : Fin k) (i : Fin d), ProbabilityTheory.iIndepFun (fun ℓ ω ↦ X y ℓ ω i) μ)
    (hmean : ∀ (y : Fin k) (ℓ : Fin (n y)) (i : Fin d), ∫ ω, X y ℓ ω i ∂μ = (p y).weights i)
    (y : Fin k) (i : Fin d) :
    ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ empProfile X y i ω - (p y).weights i)
      (Real.toNNReal (1 / (4 * (n y : ℝ)))) μ := by
  let Z : Fin (n y) → Ω → ℝ := fun ℓ ω ↦ X y ℓ ω i - (p y).weights i
  have hZ_sg : ∀ ℓ : Fin (n y),
      ProbabilityTheory.HasSubgaussianMGF (Z ℓ) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := fun ℓ ↦ by
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hmeas y ℓ i)
      ((hmem y ℓ).mono fun ω hω ↦ hω i)
    rwa [hmean y ℓ i] at hsg
  have hZ_indep : ProbabilityTheory.iIndepFun Z μ :=
    (hindep y i).comp (fun _ r ↦ r - (p y).weights i) (fun _ ↦ measurable_id.sub measurable_const)
  have hsum := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hZ_indep
    (s := Finset.univ) (fun ℓ _ ↦ hZ_sg ℓ)
  have hfun : ∀ ω, (n y : ℝ)⁻¹ * ∑ ℓ : Fin (n y), Z ℓ ω =
      empProfile X y i ω - (p y).weights i := fun ω ↦ by
    have hn_ne : (n y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn_pos y; omega)
    simp only [Z, empProfile_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · refine (hsum.integrable_exp_mul (t * (n y : ℝ)⁻¹)).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [mul_assoc, hfun ω]
  · have hmgf_eq : ProbabilityTheory.mgf (fun ω ↦ empProfile X y i ω - (p y).weights i) μ t =
        ProbabilityTheory.mgf (fun ω ↦ ∑ ℓ : Fin (n y), Z ℓ ω) μ (t * (n y : ℝ)⁻¹) := by
      simp only [ProbabilityTheory.mgf]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [← hfun ω, mul_assoc]
    rw [hmgf_eq]
    refine (hsum.mgf_le (t * (n y : ℝ)⁻¹)).trans_eq ?_
    congr 1
    have hn_pos_real : (0 : ℝ) < (n y : ℝ) := Nat.cast_pos.mpr (by have := hn_pos y; omega)
    rw [NNReal.coe_sum, Real.coe_toNNReal _ (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, sub_zero, nnNorm_one]
    change ((n y : ℝ) * (1 / 2 : ℝ) ^ 2) * (t * (n y : ℝ)⁻¹) ^ 2 / 2 =
      1 / (4 * (n y : ℝ)) * t ^ 2 / 2
    field_simp [hn_pos_real.ne']; ring

/-- Coordinate-wise Hoeffding tail bound for `empProfile`: for `[0, 1]`-valued independent
observations in class `y` with `1 ≤ n y` and mean `(p y).weights i`,
`μ.real {ω | t ≤ |empProfile X y i ω - (p y).weights i|} ≤ 2 * exp (-2 * nMin n * t ^ 2)`. -/
theorem hoeffding_empProfile_coord {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) (hn_pos : ∀ y : Fin k, 1 ≤ n y)
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ)
    (hmeas : ∀ (y : Fin k) (ℓ : Fin (n y)) (i : Fin d), AEMeasurable (fun ω ↦ X y ℓ ω i) μ)
    (hmem : ∀ (y : Fin k) (ℓ : Fin (n y)), ∀ᵐ ω ∂μ, ∀ i : Fin d, X y ℓ ω i ∈ Set.Icc (0 : ℝ) 1)
    (hindep : ∀ (y : Fin k) (i : Fin d), ProbabilityTheory.iIndepFun (fun ℓ ω ↦ X y ℓ ω i) μ)
    (hmean : ∀ (y : Fin k) (ℓ : Fin (n y)) (i : Fin d), ∫ ω, X y ℓ ω i ∂μ = (p y).weights i)
    (y : Fin k) (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |empProfile X y i ω - (p y).weights i|} ≤
      2 * Real.exp (-2 * (nMin n : ℝ) * t ^ 2) := by
  have htail := (hasSubgaussianMGF_empProfile_sub p hn_pos X hmeas hmem hindep hmean y
    i).measureReal_abs_ge_le_two_mul_exp ht
  have hn_pos_real : (0 : ℝ) < (n y : ℝ) := Nat.cast_pos.mpr (by have := hn_pos y; omega)
  rw [Real.coe_toNNReal _ (by positivity),
    show -t ^ 2 / (2 * (1 / (4 * (n y : ℝ)))) = -2 * (n y : ℝ) * t ^ 2 by
      field_simp [hn_pos_real.ne']; ring] at htail
  have hnMin_le : (nMin n : ℝ) ≤ (n y : ℝ) := Nat.cast_le.mpr (nMin_le n y)
  have hexp_mono : Real.exp (-2 * (n y : ℝ) * t ^ 2) ≤ Real.exp (-2 * (nMin n : ℝ) * t ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
  exact htail.trans (mul_le_mul_of_nonneg_left hexp_mono zero_le_two)

/-- **High-probability perturbation bound for `‖ρ̂_⋆ - ρ_⋆‖₂`**
(`thm:rho_perturbation_multinomial`):
under `HasMinProfilePositivity p pmin`, per-class sample sizes `1 ≤ n y`, independent
`[0, 1]`-bounded coordinate observations with class means `(p y).weights i`, `δ ∈ (0, 1)`, and
`profileDevThreshold d k (nMin n) δ ≤ pmin / 2`, simultaneously with probability at least `1 - δ`
both uniform profile concentration and the spectral-norm bound on
`empDensityOp X ω - simplexDensityOp p` hold with radius
`ε = amplitudePerturbRadius d k (nMin n) pmin δ`. -/
theorem rho_perturbation_multinomial {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {p : Fin k → Convexity.StdSimplex ℝ (Fin d)} {pmin : ℝ}
    (hp_pos : HasMinProfilePositivity p pmin) (n : Fin k → ℕ) (hn_pos : ∀ y : Fin k, 1 ≤ n y)
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ)
    (hmeas : ∀ (y : Fin k) (ℓ : Fin (n y)) (i : Fin d), AEMeasurable (fun ω ↦ X y ℓ ω i) μ)
    (hmem : ∀ (y : Fin k) (ℓ : Fin (n y)), ∀ᵐ ω ∂μ, ∀ i : Fin d, X y ℓ ω i ∈ Set.Icc (0 : ℝ) 1)
    (hindep : ∀ (y : Fin k) (i : Fin d), ProbabilityTheory.iIndepFun (fun ℓ ω ↦ X y ℓ ω i) μ)
    (hmean : ∀ (y : Fin k) (ℓ : Fin (n y)) (i : Fin d), ∫ ω, X y ℓ ω i ∂μ = (p y).weights i)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (h_transfer : profileDevThreshold d k (nMin n) δ ≤ pmin / 2) :
    1 - δ ≤ μ.real {ω |
      (∀ (y : Fin k) (i : Fin d),
        |empProfile X y i ω - (p y).weights i| ≤ profileDevThreshold d k (nMin n) δ) ∧
      ‖empDensityOp X ω - simplexDensityOp p‖ ≤
        (k : ℝ)⁻¹ * (2 * ‖simplexAmplitudeMatrix p‖ *
          amplitudePerturbRadius d k (nMin n) pmin δ +
          amplitudePerturbRadius d k (nMin n) pmin δ ^ 2)} := by
  let t : ℝ := profileDevThreshold d k (nMin n) δ
  let ε : ℝ := amplitudePerturbRadius d k (nMin n) pmin δ
  let E : Set Ω := {ω | ∀ (y : Fin k) (i : Fin d), |empProfile X y i ω - (p y).weights i| ≤ t}
  let G : Set Ω := {ω |
    (∀ (y : Fin k) (i : Fin d), |empProfile X y i ω - (p y).weights i| ≤ t) ∧
    ‖empDensityOp X ω - simplexDensityOp p‖ ≤
      (k : ℝ)⁻¹ * (2 * ‖simplexAmplitudeMatrix p‖ * ε + ε ^ 2)}
  have hpmin_pos : 0 < pmin := (hasMinProfilePositivity_iff p pmin).mp hp_pos |>.1
  have ht_nn : 0 ≤ t := profileDevThreshold_nonneg d k (nMin n) δ
  have hnMin_pos : 0 < nMin n := one_le_nMin hk hn_pos
  have hE_sub_G : E ⊆ G := by
    intro ω hω
    refine ⟨hω, ?_⟩
    have hpHat_pos : ∀ (y : Fin k) (i : Fin d), pmin / 2 ≤ empProfile X y i ω := fun y i ↦ by
      have hp_ge : pmin ≤ (p y).weights i :=
        ((hasMinProfilePositivity_iff p pmin).mp hp_pos).2.2 y i
      have h1 : |empProfile X y i ω - (p y).weights i| ≤ t := hω y i
      rw [abs_sub_comm] at h1
      linarith [(abs_le.mp h1).2]
    have hpsi : ‖empAmplitudeMatrix X ω - simplexAmplitudeMatrix p‖ ≤ ε := by
      have hamp := l2_opNorm_amplitudeMatrixFromFn_sub_le hp_pos (fun y i ↦ empProfile X y i ω)
        hpHat_pos ht_nn hω
      simpa [ε, t, empAmplitudeMatrix_def,
        amplitudePerturbRadius_eq_mul_profileDevThreshold d k (nMin n) hpmin_pos.le δ] using hamp
    have hsq : ‖empAmplitudeMatrix X ω - simplexAmplitudeMatrix p‖ ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hpsi 2
    have hlin : 2 * ‖simplexAmplitudeMatrix p‖ *
        ‖empAmplitudeMatrix X ω - simplexAmplitudeMatrix p‖ ≤
        2 * ‖simplexAmplitudeMatrix p‖ * ε :=
      mul_le_mul_of_nonneg_left hpsi (by positivity)
    calc ‖empDensityOp X ω - simplexDensityOp p‖
        ≤ (k : ℝ)⁻¹ * (‖empAmplitudeMatrix X ω - simplexAmplitudeMatrix p‖ ^ 2 +
            2 * ‖simplexAmplitudeMatrix p‖ *
              ‖empAmplitudeMatrix X ω - simplexAmplitudeMatrix p‖) :=
          amplitudeDensityOp_sub_simplexDensityOp_norm_le p (empAmplitudeMatrix X ω)
      _ ≤ (k : ℝ)⁻¹ * (ε ^ 2 + 2 * ‖simplexAmplitudeMatrix p‖ * ε) :=
          mul_le_mul_of_nonneg_left (add_le_add hsq hlin) (inv_nonneg.mpr (Nat.cast_nonneg k))
      _ = (k : ℝ)⁻¹ * (2 * ‖simplexAmplitudeMatrix p‖ * ε + ε ^ 2) := by ring
  have hEc_sub : Eᶜ ⊆ ⋃ p_idx ∈ (Finset.univ : Finset (Fin k × Fin d)),
      {ω | t ≤ |empProfile X p_idx.1 p_idx.2 ω - (p p_idx.1).weights p_idx.2|} := by
    intro ω hω
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨y, i, hyi⟩ := hω
    exact Set.mem_biUnion (Finset.mem_univ (y, i)) hyi.le
  have hbad_le : μ.real Eᶜ ≤ δ := by
    have hmono := MeasureTheory.measureReal_mono hEc_sub (MeasureTheory.measure_ne_top μ _)
    have hunion := MeasureTheory.measureReal_biUnion_finset_le
      (Finset.univ : Finset (Fin k × Fin d))
      (fun q ↦ {ω | t ≤ |empProfile X q.1 q.2 ω - (p q.1).weights q.2|}) (μ := μ)
    have hsum_le : ∑ q ∈ (Finset.univ : Finset (Fin k × Fin d)),
          μ.real {ω | t ≤ |empProfile X q.1 q.2 ω - (p q.1).weights q.2|} ≤
        (k : ℝ) * (d : ℝ) * (2 * Real.exp (-2 * (nMin n : ℝ) * t ^ 2)) := by
      refine (Finset.sum_le_sum fun q _ ↦
        hoeffding_empProfile_coord p hn_pos X hmeas hmem hindep hmean q.1 q.2 ht_nn).trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have ht_sq := profileDevThreshold_sq hd hk hnMin_pos hδ.1 hδ.2.le
    have hnMin_ne : (nMin n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnMin_pos.ne'
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have harg_pos : 0 < 4 * (d : ℝ) * (k : ℝ) / δ := div_pos (by positivity) hδ.1
    have hexp_eval : Real.exp (-2 * (nMin n : ℝ) * t ^ 2) = δ / (4 * (d : ℝ) * (k : ℝ)) := by
      rw [ht_sq, show -2 * (nMin n : ℝ) *
          (Real.log (4 * (d : ℝ) * (k : ℝ) / δ) / (2 * (nMin n : ℝ))) =
          -Real.log (4 * (d : ℝ) * (k : ℝ) / δ) by field_simp [hnMin_ne],
        Real.exp_neg, Real.exp_log harg_pos, inv_div]
    have hfinal : (k : ℝ) * (d : ℝ) * (2 * (δ / (4 * (d : ℝ) * (k : ℝ)))) ≤ δ := by
      rw [show (k : ℝ) * (d : ℝ) * (2 * (δ / (4 * (d : ℝ) * (k : ℝ)))) = δ / 2 by
        field_simp [hd_pos.ne', hk_pos.ne']; ring]
      linarith [hδ.1]
    calc μ.real Eᶜ ≤ ∑ q ∈ (Finset.univ : Finset (Fin k × Fin d)),
            μ.real {ω | t ≤ |empProfile X q.1 q.2 ω - (p q.1).weights q.2|} :=
          hmono.trans hunion
      _ ≤ (k : ℝ) * (d : ℝ) * (2 * Real.exp (-2 * (nMin n : ℝ) * t ^ 2)) := hsum_le
      _ = (k : ℝ) * (d : ℝ) * (2 * (δ / (4 * (d : ℝ) * (k : ℝ)))) := by rw [hexp_eval]
      _ ≤ δ := hfinal
  have hE_null : MeasureTheory.NullMeasurableSet E μ := by
    have hEq : E = ⋂ (y : Fin k), ⋂ (i : Fin d),
        (fun ω ↦ |empProfile X y i ω - (p y).weights i|) ⁻¹' Set.Iic t := by ext ω; simp [E]
    rw [hEq]
    refine MeasureTheory.NullMeasurableSet.iInter fun y ↦
      MeasureTheory.NullMeasurableSet.iInter fun i ↦ ?_
    exact (continuous_abs.measurable.comp_aemeasurable
      (hasSubgaussianMGF_empProfile_sub p hn_pos X hmeas hmem hindep hmean y
        i).aemeasurable).nullMeasurableSet_preimage measurableSet_Iic
  have hE_prob : 1 - δ ≤ μ.real E := by
    have hc := MeasureTheory.probReal_compl_eq_one_sub₀ hE_null; linarith
  exact hE_prob.trans (MeasureTheory.measureReal_mono hE_sub_G (MeasureTheory.measure_ne_top μ G))

/-- Explicit `Finset.sup'` formulation of `rho_perturbation_multinomial` matching
`max_y ‖p̂_y - p_y‖_∞ ≤ √(log(4 d k / δ) / (2 n_min))`. -/
theorem rho_perturbation_multinomial_supNorm {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {p : Fin k → Convexity.StdSimplex ℝ (Fin d)} {pmin : ℝ}
    (hp_pos : HasMinProfilePositivity p pmin) (n : Fin k → ℕ) (hn_pos : ∀ y : Fin k, 1 ≤ n y)
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ)
    (hmeas : ∀ (y : Fin k) (ℓ : Fin (n y)) (i : Fin d), AEMeasurable (fun ω ↦ X y ℓ ω i) μ)
    (hmem : ∀ (y : Fin k) (ℓ : Fin (n y)), ∀ᵐ ω ∂μ, ∀ i : Fin d, X y ℓ ω i ∈ Set.Icc (0 : ℝ) 1)
    (hindep : ∀ (y : Fin k) (i : Fin d), ProbabilityTheory.iIndepFun (fun ℓ ω ↦ X y ℓ ω i) μ)
    (hmean : ∀ (y : Fin k) (ℓ : Fin (n y)) (i : Fin d), ∫ ω, X y ℓ ω i ∂μ = (p y).weights i)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (h_transfer : profileDevThreshold d k (nMin n) δ ≤ pmin / 2) :
    let hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
    1 - δ ≤ μ.real {ω |
      Finset.univ.sup' hne (fun y ↦ ‖fun i ↦ empProfile X y i ω - (p y).weights i‖) ≤
        profileDevThreshold d k (nMin n) δ ∧
      ‖empDensityOp X ω - simplexDensityOp p‖ ≤
        (k : ℝ)⁻¹ * (2 * ‖simplexAmplitudeMatrix p‖ *
          amplitudePerturbRadius d k (nMin n) pmin δ +
          amplitudePerturbRadius d k (nMin n) pmin δ ^ 2)} := by
  intro hne
  refine (rho_perturbation_multinomial hd hk hp_pos n hn_pos μ X hmeas hmem hindep hmean hδ
    h_transfer).trans (MeasureTheory.measureReal_mono (fun ω hω ↦ ⟨?_, hω.2⟩)
      (MeasureTheory.measure_ne_top μ _))
  rw [Finset.sup'_le_iff]
  intro y _
  rw [pi_norm_le_iff_of_nonneg (profileDevThreshold_nonneg d k (nMin n) δ)]
  intro i
  rw [Real.norm_eq_abs]
  exact hω.1 y i

/-- Block-normalized survey observation `q⁻¹ * X y ℓ ω i` dividing by question count `q`. -/
noncomputable def surveyNormalizedObs {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*} (q : ℕ)
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ) :
    (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ :=
  fun y ℓ ω i ↦ (q : ℝ)⁻¹ * X y ℓ ω i

/-- Unfolding lemma for `surveyNormalizedObs`. -/
theorem surveyNormalizedObs_def {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*} (q : ℕ)
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ) :
    surveyNormalizedObs q X = fun y ℓ ω i ↦ (q : ℝ)⁻¹ * X y ℓ ω i := by rfl

/-- Evaluation of `surveyNormalizedObs`. -/
@[simp, grind =]
theorem surveyNormalizedObs_apply {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*} (q : ℕ)
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ) (y : Fin k) (ℓ : Fin (n y)) (ω : Ω)
    (i : Fin d) :
    surveyNormalizedObs q X y ℓ ω i = (q : ℝ)⁻¹ * X y ℓ ω i := by rfl

/-- When `q = 1`, `surveyNormalizedObs 1 X` coincides with `X`. -/
@[simp]
theorem surveyNormalizedObs_one {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*}
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ) :
    surveyNormalizedObs 1 X = X := by ext y ℓ ω i; simp

/-- Class-conditional frequency matrix `F_{i,y}(ω) = ∑ ℓ, X y ℓ ω i` from survey samples `X`. -/
def surveyFreqMatrix {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*}
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ) (ω : Ω) : Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i y ↦ ∑ ℓ : Fin (n y), X y ℓ ω i

/-- Unfolding lemma for `surveyFreqMatrix`. -/
theorem surveyFreqMatrix_def {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*}
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ) (ω : Ω) :
    surveyFreqMatrix X ω = Matrix.of fun i y ↦ ∑ ℓ : Fin (n y), X y ℓ ω i := by rfl

/-- Entrywise evaluation of `surveyFreqMatrix`. -/
@[simp, grind =]
theorem surveyFreqMatrix_apply {d k : ℕ} {n : Fin k → ℕ} {Ω : Type*}
    (X : (y : Fin k) → Fin (n y) → Ω → Fin d → ℝ) (ω : Ω) (i : Fin d) (y : Fin k) :
    surveyFreqMatrix X ω i y = ∑ ℓ : Fin (n y), X y ℓ ω i := by rfl

/-- When every sample `X y ℓ ω` lies in `surveyConcatSpace m`, `classProfile` of
`surveyFreqMatrix X ω` equals `empProfile (surveyNormalizedObs q X)`. -/
theorem classProfile_surveyFreqMatrix_eq_empProfile {q k : ℕ} {m : Fin q → ℕ}
    {n : Fin k → ℕ} {Ω : Type*} (X : (y : Fin k) → Fin (n y) → Ω → Fin (surveyDim m) → ℝ)
    {ω : Ω} (hsurvey : ∀ (y : Fin k) (ℓ : Fin (n y)), X y ℓ ω ∈ surveyConcatSpace m)
    (y : Fin k) (i : Fin (surveyDim m)) :
    classProfile (surveyFreqMatrix X ω) y i = empProfile (surveyNormalizedObs q X) y i ω := by
  have hmass : classMass (surveyFreqMatrix X ω) y = (n y : ℝ) * (q : ℝ) := by
    rw [classMass_def]; simp_rw [surveyFreqMatrix_apply]; rw [Finset.sum_comm]
    simp_rw [fun ℓ : Fin (n y) ↦ sum_surveyConcatSpace (hsurvey y ℓ), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [classProfile_apply, hmass, surveyFreqMatrix_apply, empProfile_apply]
  simp_rw [surveyNormalizedObs_apply, ← Finset.mul_sum]; ring

/-- When every sample `X y ℓ ω` lies in `surveyConcatSpace m` with `0 < q` and `1 ≤ n y`,
`classNormDensityOp (surveyFreqMatrix X ω)` equals `empDensityOp (surveyNormalizedObs q X) ω`. -/
theorem classNormDensityOp_surveyFreqMatrix_eq_empDensityOp {q k : ℕ} {m : Fin q → ℕ}
    {n : Fin k → ℕ} {Ω : Type*} (hq : 0 < q) (hn_pos : ∀ y, 1 ≤ n y)
    (X : (y : Fin k) → Fin (n y) → Ω → Fin (surveyDim m) → ℝ) {ω : Ω}
    (hsurvey : ∀ (y : Fin k) (ℓ : Fin (n y)), X y ℓ ω ∈ surveyConcatSpace m) :
    classNormDensityOp (surveyFreqMatrix X ω) = empDensityOp (surveyNormalizedObs q X) ω := by
  have hF : ∀ i y, 0 ≤ surveyFreqMatrix X ω i y := fun i y ↦ by
    rw [surveyFreqMatrix_apply]
    exact Finset.sum_nonneg fun ℓ _ ↦ (surveyConcatSpace_mem_Icc (hsurvey y ℓ) i).1
  have hy_pos : ∀ y : Fin k, 0 < classMass (surveyFreqMatrix X ω) y := fun y ↦ by
    rw [classMass_def]; simp_rw [surveyFreqMatrix_apply]; rw [Finset.sum_comm]
    simp_rw [fun ℓ : Fin (n y) ↦ sum_surveyConcatSpace (hsurvey y ℓ), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr (by have := hn_pos y; omega)) (Nat.cast_pos.mpr hq)
  have hM : amplitudeProfileMatrix (surveyFreqMatrix X ω) =
      empAmplitudeMatrix (surveyNormalizedObs q X) ω := by
    ext i y
    rw [amplitudeProfileMatrix_apply, empAmplitudeMatrix_apply,
      classProfile_surveyFreqMatrix_eq_empProfile X hsurvey y i]
  rw [classNormDensityOp_eq_inv_card_smul hF hy_pos, empDensityOp_def, amplitudeDensityOp_def, hM]

/-- **Survey-space specialization** of `rho_perturbation_multinomial` for i.i.d. one-hot survey
observations `X y ℓ ω ∈ surveyConcatSpace m` with `0 < q`, `0 < surveyDim m`, `0 < k`, and
normalized population expectation `∫ ω, (q : ℝ)⁻¹ * X y ℓ ω i ∂μ = (p y).weights i`. -/
theorem rho_perturbation_survey {q k : ℕ} {m : Fin q → ℕ} (hq : 0 < q)
    (hm_pos : 0 < surveyDim m) (hk : 0 < k)
    {p : Fin k → Convexity.StdSimplex ℝ (Fin (surveyDim m))} {pmin : ℝ}
    (hp_pos : HasMinProfilePositivity p pmin) (n : Fin k → ℕ) (hn_pos : ∀ y : Fin k, 1 ≤ n y)
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (X : (y : Fin k) → Fin (n y) → Ω → Fin (surveyDim m) → ℝ)
    (hmeas : ∀ (y : Fin k) (ℓ : Fin (n y)), AEMeasurable (X y ℓ) μ)
    (hsurvey : ∀ (y : Fin k) (ℓ : Fin (n y)), ∀ᵐ ω ∂μ, X y ℓ ω ∈ surveyConcatSpace m)
    (hindep : ∀ y : Fin k, ProbabilityTheory.iIndepFun (X y) μ)
    (hmean : ∀ (y : Fin k) (ℓ : Fin (n y)) (i : Fin (surveyDim m)),
      ∫ ω, (q : ℝ)⁻¹ * X y ℓ ω i ∂μ = (p y).weights i)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (h_transfer : profileDevThreshold (surveyDim m) k (nMin n) δ ≤ pmin / 2) :
    1 - δ ≤ μ.real {ω |
      (∀ (y : Fin k) (i : Fin (surveyDim m)),
        |empProfile (surveyNormalizedObs q X) y i ω - (p y).weights i| ≤
          profileDevThreshold (surveyDim m) k (nMin n) δ) ∧
      ‖empDensityOp (surveyNormalizedObs q X) ω - simplexDensityOp p‖ ≤
        (k : ℝ)⁻¹ * (2 * ‖simplexAmplitudeMatrix p‖ *
          amplitudePerturbRadius (surveyDim m) k (nMin n) pmin δ +
          amplitudePerturbRadius (surveyDim m) k (nMin n) pmin δ ^ 2)} := by
  have hmeas' : ∀ (y : Fin k) (ℓ : Fin (n y)) (i : Fin (surveyDim m)),
      AEMeasurable (fun ω ↦ surveyNormalizedObs q X y ℓ ω i) μ := fun y ℓ i ↦
    (measurable_const.mul (measurable_pi_apply i)).comp_aemeasurable (hmeas y ℓ)
  have hmem' : ∀ (y : Fin k) (ℓ : Fin (n y)),
      ∀ᵐ ω ∂μ, ∀ i : Fin (surveyDim m), surveyNormalizedObs q X y ℓ ω i ∈ Set.Icc (0 : ℝ) 1 :=
    fun y ℓ ↦ (hsurvey y ℓ).mono fun ω hω i ↦ by
      have hi := surveyConcatSpace_mem_Icc hω i
      have hq_inv_nn : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
      have hq_inv_le : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hq)
      exact ⟨mul_nonneg hq_inv_nn hi.1,
        (mul_le_mul hq_inv_le hi.2 hi.1 zero_le_one).trans_eq (one_mul 1)⟩
  have hindep' : ∀ (y : Fin k) (i : Fin (surveyDim m)),
      ProbabilityTheory.iIndepFun (fun ℓ ω ↦ surveyNormalizedObs q X y ℓ ω i) μ := fun y i ↦
    (hindep y).comp (fun _ (v : Fin (surveyDim m) → ℝ) ↦ (q : ℝ)⁻¹ * v i)
      (fun _ ↦ measurable_const.mul (measurable_pi_apply i))
  exact rho_perturbation_multinomial hm_pos hk hp_pos n hn_pos μ (surveyNormalizedObs q X)
    hmeas' hmem' hindep' hmean hδ h_transfer

/-! ### 5. Joint Non-Vacuity Witness on `PMF.toMeasure` and `Measure.pi` -/

/-- Witness survey dimension specification: `q = 1` binary question with `2` modalities. -/
def multinomialWitnessSurveyDims : Fin 1 → ℕ := fun _ ↦ 2

/-- Unfolding lemma for `multinomialWitnessSurveyDims`. -/
theorem multinomialWitnessSurveyDims_def : multinomialWitnessSurveyDims = fun _ : Fin 1 ↦ 2 := by
  rfl

/-- Ambient dimension of `multinomialWitnessSurveyDims` equals `2`. -/
theorem surveyDim_multinomialWitnessSurveyDims : surveyDim multinomialWitnessSurveyDims = 2 := by
  simp [surveyDim_def, multinomialWitnessSurveyDims_def]

/-- Coordinate profile weights `(1/3, 2/3)` for class `0` and `(2/3, 1/3)` for class `1`. -/
noncomputable def multinomialWitnessWeights (y : Fin 2)
    (i : Fin (surveyDim multinomialWitnessSurveyDims)) : ℝ :=
  if y.1 = i.1 then (1 / 3 : ℝ) else (2 / 3 : ℝ)

/-- Unfolding lemma for `multinomialWitnessWeights`. -/
theorem multinomialWitnessWeights_def (y : Fin 2) :
    multinomialWitnessWeights y = fun i ↦ if y.1 = i.1 then (1 / 3 : ℝ) else (2 / 3 : ℝ) := by rfl

/-- Evaluation of `multinomialWitnessWeights`. -/
@[simp, grind =]
theorem multinomialWitnessWeights_apply (y : Fin 2)
    (i : Fin (surveyDim multinomialWitnessSurveyDims)) :
    multinomialWitnessWeights y i = if y.1 = i.1 then (1 / 3 : ℝ) else (2 / 3 : ℝ) := by rfl

/-- Two distinct population categorical profiles in `Convexity.StdSimplex ℝ (Fin 2)` with
minimum coordinate `1 / 3`. -/
noncomputable def multinomialWitnessProfiles (y : Fin 2) :
    Convexity.StdSimplex ℝ (Fin (surveyDim multinomialWitnessSurveyDims)) where
  weights := Finsupp.equivFunOnFinite.symm (multinomialWitnessWeights y)
  nonneg i := by
    have h : (Finsupp.equivFunOnFinite.symm (multinomialWitnessWeights y)) i =
        multinomialWitnessWeights y i := by simp
    rw [h, multinomialWitnessWeights_apply]
    split_ifs <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    have h : ∀ i : Fin (surveyDim multinomialWitnessSurveyDims),
        (Finsupp.equivFunOnFinite.symm (multinomialWitnessWeights y)) i =
          multinomialWitnessWeights y i := fun i ↦ by simp
    simp_rw [h, multinomialWitnessWeights_apply]
    let e : Fin 2 ≃ Fin (surveyDim multinomialWitnessSurveyDims) :=
      finCongr surveyDim_multinomialWitnessSurveyDims.symm
    rw [← Fintype.sum_equiv e (fun j ↦ if y.1 = (e j).1 then (1 / 3 : ℝ) else (2 / 3 : ℝ))
      (fun i ↦ if y.1 = i.1 then (1 / 3 : ℝ) else (2 / 3 : ℝ)) (fun _ ↦ rfl), Fin.sum_univ_two]
    fin_cases y <;> simp [e] <;> norm_num

/-- Evaluation of `multinomialWitnessProfiles` weights. -/
@[simp, grind =]
theorem multinomialWitnessProfiles_apply (y : Fin 2)
    (i : Fin (surveyDim multinomialWitnessSurveyDims)) :
    (multinomialWitnessProfiles y).weights i = multinomialWitnessWeights y i := by
  simp [multinomialWitnessProfiles]

/-- The two witness class profiles are genuinely distinct. -/
theorem multinomialWitnessProfiles_ne :
    multinomialWitnessProfiles 0 ≠ multinomialWitnessProfiles 1 := by
  intro h
  have h0 := congrArg
    (fun q : Convexity.StdSimplex ℝ (Fin (surveyDim multinomialWitnessSurveyDims)) ↦
      q.weights ⟨0, by rw [surveyDim_multinomialWitnessSurveyDims]; omega⟩) h
  simp only [multinomialWitnessProfiles_apply, multinomialWitnessWeights_apply] at h0
  norm_num at h0

/-- The witness profiles satisfy `HasMinProfilePositivity` with `pmin = 1 / 3`. -/
theorem multinomialWitnessProfiles_hasMinProfilePositivity :
    HasMinProfilePositivity multinomialWitnessProfiles (1 / 3) := by
  rw [hasMinProfilePositivity_iff]
  refine ⟨by norm_num, by norm_num, fun y i ↦ ?_⟩
  rw [multinomialWitnessProfiles_apply, multinomialWitnessWeights_apply]
  split_ifs <;> norm_num

/-- Sample counts `n_y = 100` for both witness classes. -/
def multinomialWitnessSampleCount : Fin 2 → ℕ := fun _ ↦ 100

/-- Unfolding lemma for `multinomialWitnessSampleCount`. -/
theorem multinomialWitnessSampleCount_def :
    multinomialWitnessSampleCount = fun _ : Fin 2 ↦ 100 := by rfl

/-- Evaluation of `multinomialWitnessSampleCount`. -/
@[simp, grind =]
theorem multinomialWitnessSampleCount_apply (y : Fin 2) :
    multinomialWitnessSampleCount y = 100 := by rfl

/-- `nMin multinomialWitnessSampleCount = 100`. -/
theorem nMin_multinomialWitnessSampleCount : nMin multinomialWitnessSampleCount = 100 :=
  nMin_const (by decide) 100

/-- Product probability measure `Measure.pi` over `(y, ℓ) : Fin 2 × Fin 100` of the single-sample
categorical measures `(pmfOfSimplex (multinomialWitnessProfiles y)).toMeasure`. -/
noncomputable def multinomialWitnessMeasure :
    MeasureTheory.Measure ((Fin 2 × Fin 100) → Fin (surveyDim multinomialWitnessSurveyDims)) :=
  MeasureTheory.Measure.pi fun yℓ ↦ (pmfOfSimplex (multinomialWitnessProfiles yℓ.1)).toMeasure

/-- Unfolding lemma for `multinomialWitnessMeasure`. -/
theorem multinomialWitnessMeasure_def :
    multinomialWitnessMeasure =
      MeasureTheory.Measure.pi (fun yℓ : Fin 2 × Fin 100 ↦
        (pmfOfSimplex (multinomialWitnessProfiles yℓ.1)).toMeasure) := by rfl

/-- `multinomialWitnessMeasure` is a probability measure. -/
theorem isProbabilityMeasure_multinomialWitnessMeasure :
    MeasureTheory.IsProbabilityMeasure multinomialWitnessMeasure := by
  rw [multinomialWitnessMeasure_def]; infer_instance

/-- One-hot survey observations `oneHot (ω (y, ℓ))` on `multinomialWitnessMeasure`. -/
def multinomialWitnessSurveyObs (y : Fin 2) (ℓ : Fin (multinomialWitnessSampleCount y))
    (ω : (Fin 2 × Fin 100) → Fin (surveyDim multinomialWitnessSurveyDims)) :
    Fin (surveyDim multinomialWitnessSurveyDims) → ℝ :=
  oneHot (ω (y, ⟨ℓ.1, by simpa [multinomialWitnessSampleCount_apply] using ℓ.2⟩))

/-- Unfolding lemma for `multinomialWitnessSurveyObs`. -/
theorem multinomialWitnessSurveyObs_def (y : Fin 2) (ℓ : Fin (multinomialWitnessSampleCount y)) :
    multinomialWitnessSurveyObs y ℓ =
      fun ω ↦ oneHot (ω (y, ⟨ℓ.1, by simpa [multinomialWitnessSampleCount_apply] using ℓ.2⟩)) := by
  rfl

/-- Entrywise evaluation of `multinomialWitnessSurveyObs`. -/
@[simp, grind =]
theorem multinomialWitnessSurveyObs_apply (y : Fin 2) (ℓ : Fin (multinomialWitnessSampleCount y))
    (ω : (Fin 2 × Fin 100) → Fin (surveyDim multinomialWitnessSurveyDims))
    (i : Fin (surveyDim multinomialWitnessSurveyDims)) :
    multinomialWitnessSurveyObs y ℓ ω i =
      oneHot (ω (y, ⟨ℓ.1, by simpa [multinomialWitnessSampleCount_apply] using ℓ.2⟩)) i := by rfl

private lemma oneHot_mem_multinomialWitnessSurveyConcatSpace
    (c : Fin (surveyDim multinomialWitnessSurveyDims)) :
    oneHot c ∈ surveyConcatSpace multinomialWitnessSurveyDims := by
  rw [mem_surveyConcatSpace_iff, isConcatSurveyVec_def]
  refine ⟨oneHot_mem_zero_one c, fun q0 ↦ ?_⟩
  rw [Subsingleton.elim q0 0]
  have hsum : (∑ x : Σ q : Fin 1, Fin (multinomialWitnessSurveyDims q),
        oneHot c (surveyIndexEquiv multinomialWitnessSurveyDims x)) = 1 := by
    rw [(surveyIndexEquiv multinomialWitnessSurveyDims).sum_comp]; exact sum_oneHot c
  rwa [Fintype.sum_sigma, Fin.sum_univ_one] at hsum

/-- Verification of `eq:positivity_transfer_condition` for
`(d = 2, k = 2, nMin = 100, pmin = 1/3, δ = 1/2)`. -/
theorem multinomial_witness_positivity_transfer :
    profileDevThreshold (surveyDim multinomialWitnessSurveyDims) 2
        (nMin multinomialWitnessSampleCount) (1 / 2) ≤
      (1 / 3 : ℝ) / 2 := by
  rw [profileDevThreshold_def, surveyDim_multinomialWitnessSurveyDims,
    nMin_multinomialWitnessSampleCount]
  have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr Real.exp_one_gt_two
  have hlog32 : Real.log (4 * (2 : ℝ) * (2 : ℝ) / (1 / 2 : ℝ)) < 5 := by
    rw [show (4 * (2 : ℝ) * (2 : ℝ) / (1 / 2 : ℝ)) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith
  have hdiv : Real.log (4 * (2 : ℝ) * (2 : ℝ) / (1 / 2 : ℝ)) / (2 * (100 : ℝ)) ≤
      ((1 / 3 : ℝ) / 2) ^ 2 := by linarith
  refine (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by norm_num))

/-- **Joint non-vacuity witness** on `PMF.toMeasure` and `Measure.pi`: `multinomialWitnessProfiles`,
`multinomialWitnessMeasure`, and `multinomialWitnessSurveyObs` satisfy every hypothesis of both
`rho_perturbation_multinomial` and `rho_perturbation_survey` with `multinomialWitnessProfiles 0 ≠
multinomialWitnessProfiles 1`, yielding the simultaneous high-probability bound with `δ = 1 / 2`. -/
theorem multinomial_witness_joint_nonvacuity :
    MeasureTheory.IsProbabilityMeasure multinomialWitnessMeasure ∧
      multinomialWitnessProfiles 0 ≠ multinomialWitnessProfiles 1 ∧
      HasMinProfilePositivity multinomialWitnessProfiles (1 / 3) ∧
      profileDevThreshold (surveyDim multinomialWitnessSurveyDims) 2
          (nMin multinomialWitnessSampleCount) (1 / 2) ≤
        (1 / 3 : ℝ) / 2 ∧
      (∀ (y : Fin 2) (ℓ : Fin (multinomialWitnessSampleCount y)),
        AEMeasurable (multinomialWitnessSurveyObs y ℓ) multinomialWitnessMeasure) ∧
      (∀ (y : Fin 2) (ℓ : Fin (multinomialWitnessSampleCount y)) (ω : _),
        multinomialWitnessSurveyObs y ℓ ω ∈ surveyConcatSpace multinomialWitnessSurveyDims) ∧
      (∀ y : Fin 2,
        ProbabilityTheory.iIndepFun (multinomialWitnessSurveyObs y) multinomialWitnessMeasure) ∧
      (∀ (y : Fin 2) (ℓ : Fin (multinomialWitnessSampleCount y))
          (i : Fin (surveyDim multinomialWitnessSurveyDims)),
        ∫ ω, ((1 : ℕ) : ℝ)⁻¹ * multinomialWitnessSurveyObs y ℓ ω i ∂multinomialWitnessMeasure =
          (multinomialWitnessProfiles y).weights i) ∧
      (1 - (1 / 2 : ℝ) ≤ multinomialWitnessMeasure.real {ω |
        (∀ (y : Fin 2) (i : Fin (surveyDim multinomialWitnessSurveyDims)),
          |empProfile multinomialWitnessSurveyObs y i ω -
              (multinomialWitnessProfiles y).weights i| ≤
            profileDevThreshold (surveyDim multinomialWitnessSurveyDims) 2
              (nMin multinomialWitnessSampleCount) (1 / 2)) ∧
        ‖empDensityOp multinomialWitnessSurveyObs ω -
            simplexDensityOp multinomialWitnessProfiles‖ ≤
          (2 : ℝ)⁻¹ * (2 * ‖simplexAmplitudeMatrix multinomialWitnessProfiles‖ *
            amplitudePerturbRadius (surveyDim multinomialWitnessSurveyDims) 2
              (nMin multinomialWitnessSampleCount) (1 / 3) (1 / 2) +
            amplitudePerturbRadius (surveyDim multinomialWitnessSurveyDims) 2
              (nMin multinomialWitnessSampleCount) (1 / 3) (1 / 2) ^ 2)}) := by
  have hprob : MeasureTheory.IsProbabilityMeasure multinomialWitnessMeasure :=
    isProbabilityMeasure_multinomialWitnessMeasure
  have hmeas : ∀ (y : Fin 2) (ℓ : Fin (multinomialWitnessSampleCount y)),
      AEMeasurable (multinomialWitnessSurveyObs y ℓ) multinomialWitnessMeasure := fun y ℓ ↦ by
    rw [multinomialWitnessSurveyObs_def]
    let idx : Fin 2 × Fin 100 :=
      (y, ⟨ℓ.1, by simpa [multinomialWitnessSampleCount_apply] using ℓ.2⟩)
    have heval :
        Measurable (fun ω : (Fin 2 × Fin 100) → Fin (surveyDim multinomialWitnessSurveyDims) ↦
          ω idx) :=
      measurable_pi_apply idx
    have honehot :
        Measurable (fun c : Fin (surveyDim multinomialWitnessSurveyDims) ↦ oneHot c) :=
      Measurable.of_discrete
    exact (honehot.comp heval).aemeasurable
  have hsurvey : ∀ (y : Fin 2) (ℓ : Fin (multinomialWitnessSampleCount y))
      (ω : (Fin 2 × Fin 100) → Fin (surveyDim multinomialWitnessSurveyDims)),
      multinomialWitnessSurveyObs y ℓ ω ∈ surveyConcatSpace multinomialWitnessSurveyDims :=
    fun _ _ _ ↦ oneHot_mem_multinomialWitnessSurveyConcatSpace _
  have hindep : ∀ y : Fin 2,
      ProbabilityTheory.iIndepFun (multinomialWitnessSurveyObs y) multinomialWitnessMeasure :=
    fun y ↦ by
      let ν : (Fin 2 × Fin 100) →
          MeasureTheory.Measure (Fin (surveyDim multinomialWitnessSurveyDims)) :=
        fun yℓ ↦ (pmfOfSimplex (multinomialWitnessProfiles yℓ.1)).toMeasure
      have hpi : ProbabilityTheory.iIndepFun
          (fun (yℓ : Fin 2 × Fin 100)
              (ω : (Fin 2 × Fin 100) → Fin (surveyDim multinomialWitnessSurveyDims)) ↦
            ω yℓ) multinomialWitnessMeasure := by
        rw [multinomialWitnessMeasure_def]
        exact ProbabilityTheory.iIndepFun_pi (μ := ν) (X := fun _ ↦ id)
          fun _ ↦ measurable_id.aemeasurable
      let inj : Fin (multinomialWitnessSampleCount y) → Fin 2 × Fin 100 :=
        fun ℓ ↦ (y, ⟨ℓ.1, by simpa [multinomialWitnessSampleCount_apply] using ℓ.2⟩)
      have hinj : Function.Injective inj := fun _ _ hab ↦
        Fin.ext (Fin.val_eq_of_eq (Prod.mk.inj hab).2)
      exact (hpi.precomp hinj).comp (fun _ c ↦ oneHot c) (fun _ ↦ Measurable.of_discrete)
  have hmean : ∀ (y : Fin 2) (ℓ : Fin (multinomialWitnessSampleCount y))
      (i : Fin (surveyDim multinomialWitnessSurveyDims)),
      ∫ ω, ((1 : ℕ) : ℝ)⁻¹ * multinomialWitnessSurveyObs y ℓ ω i ∂multinomialWitnessMeasure =
        (multinomialWitnessProfiles y).weights i := fun y ℓ i ↦ by
    simp only [Nat.cast_one, inv_one, one_mul, multinomialWitnessSurveyObs_apply]
    let idx : Fin 2 × Fin 100 :=
      (y, ⟨ℓ.1, by simpa [multinomialWitnessSampleCount_apply] using ℓ.2⟩)
    have hmap : multinomialWitnessMeasure.map (Function.eval idx) =
        (pmfOfSimplex (multinomialWitnessProfiles y)).toMeasure := by
      rw [multinomialWitnessMeasure_def]
      exact (MeasureTheory.measurePreserving_eval
        (fun yℓ : Fin 2 × Fin 100 ↦ (pmfOfSimplex (multinomialWitnessProfiles yℓ.1)).toMeasure)
        idx).map_eq
    have hint_map : ∫ ω : (Fin 2 × Fin 100) → Fin (surveyDim multinomialWitnessSurveyDims),
          (fun c ↦ oneHot c i) (Function.eval idx ω) ∂multinomialWitnessMeasure =
        ∫ c, oneHot c i ∂(pmfOfSimplex (multinomialWitnessProfiles y)).toMeasure := by
      rw [← hmap, MeasureTheory.integral_map (measurable_pi_apply idx).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    rw [show (fun ω : (Fin 2 × Fin 100) → Fin (surveyDim multinomialWitnessSurveyDims) ↦
          oneHot (ω idx) i) =
        fun ω ↦ (fun c ↦ oneHot c i) (Function.eval idx ω) from rfl,
      hint_map, MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
    have hreal : ∀ c : Fin (surveyDim multinomialWitnessSurveyDims),
        ((pmfOfSimplex (multinomialWitnessProfiles y)).toMeasure).real {c} =
          (multinomialWitnessProfiles y).weights c := fun c ↦ by
      rw [MeasureTheory.measureReal_def,
        PMF.toMeasure_apply_singleton _ c (measurableSet_singleton c),
        pmfOfSimplex_apply, ENNReal.toReal_ofReal ((multinomialWitnessProfiles y).weights_nonneg c)]
    simp_rw [hreal, smul_eq_mul, oneHot_apply, mul_ite, mul_one, mul_zero]
    simp
  have hconc := rho_perturbation_survey (m := multinomialWitnessSurveyDims) zero_lt_one
    (by rw [surveyDim_multinomialWitnessSurveyDims]; decide) zero_lt_two
    multinomialWitnessProfiles_hasMinProfilePositivity multinomialWitnessSampleCount
    (fun _ ↦ by rw [multinomialWitnessSampleCount_apply]; norm_num)
    multinomialWitnessMeasure multinomialWitnessSurveyObs hmeas
    (fun y ℓ ↦ Filter.Eventually.of_forall (hsurvey y ℓ))
    hindep hmean ⟨by norm_num, by norm_num⟩ multinomial_witness_positivity_transfer
  simp only [surveyNormalizedObs_one, Nat.cast_ofNat] at hconc
  exact ⟨hprob, multinomialWitnessProfiles_ne, multinomialWitnessProfiles_hasMinProfilePositivity,
    multinomial_witness_positivity_transfer, hmeas, hsurvey, hindep, hmean, hconc⟩

end Papers.arxiv_2603_01975
