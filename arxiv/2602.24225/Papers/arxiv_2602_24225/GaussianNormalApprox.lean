module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2602_24225.GaussianCoding
public import Papers.arxiv_2602_24225.LaplaceBerryEsseen

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Complex AWGN Information-Density Laplace Law, Variance Identities, and Normal Approximation

This module formalizes the complex additive white Gaussian noise (AWGN) information-density
analysis from Section II (`main.tex:639–686`) and Appendix C (`\label{lemma_happy_CLT_proof}`,
`main.tex:2521–2591`) of Adeel Mahmood, *"Weighted Unequal Error Protection over a Rayleigh Fading
Channel"* (`arXiv:2602.24225v2`), proved under standard Lean axioms:

1. **Per-coordinate information-density decomposition** (`awgnInfoSummand`,
   `log_awgnInfoDensity_eq`, `logb_awgnInfoDensity_eq`) and **explicit $2 \times 2$ Hermitian
   unitary diagonalization** (`awgnQuadMatrix`, `awgnUnitaryMatrix`, `awgnDiagMatrix`,
   `awgnQuadMatrix_eq_conjTranspose_mul_diag_mul`, `main.tex:2540–2565, 2576`).
2. **Exact i.i.d. centered Laplace law and moments** (`hasLaw_awgnInfoSummand`,
   `iIndepFun_awgnInfoSummand`, `integral_awgnInfoSummand_eq_zero`,
   `variance_awgnInfoSummand_eq`, `integral_abs_pow_three_awgnInfoSummand_eq`,
   `main.tex:2548–2573`).
3. **Measure-theoretic information-density variance identities** for $V_{\mathrm{tot}}(\rho)$
   (`variance_log_awgnInfoDensity_joint_eq_awgnTotalVar`, `main.tex:651, 655`) and channel
   dispersion $V(\rho)$ (`variance_log_awgnInfoDensity_channelLaw_eq`,
   `variance_log_awgnInfoDensity_channelLaw_of_norm_sq_eq`,
   `integral_variance_log_awgnInfoDensity_channelLaw_eq_awgnDispersion`, `main.tex:646, 653`).
4. **Normal-approximation upper bound** (Lemma 3, `\label{lemma_happy_CLT}`:
   `codeErr_awgn_le_normalErrorBound`, `avgRandomCodeErrProb_awgn_le_normalErrorBound`) and
   **combined finite-blocklength bound** (`\label{finitelengthupperbound}`:
   `codeErr_awgn_le_blockErrorBound`, `avgRandomCodeErrProb_awgn_le_blockErrorBound`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_24225

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

/-! ### 1. Information-density decomposition and 2×2 Hermitian diagonalization -/

/-- Per-coordinate complex AWGN information-density summand (`main.tex:2545–2546`):
`ζ_ρ(x, z) = (1 / (1 + ρ)) ‖x‖² - (ρ / (1 + ρ)) ‖z‖² + (2 / (1 + ρ)) Re(x z*)`. -/
def awgnInfoSummand (ρ : ℝ) (x z : ℂ) : ℝ :=
  (1 / (1 + ρ)) * ‖x‖ ^ 2 - (ρ / (1 + ρ)) * ‖z‖ ^ 2 + (2 / (1 + ρ)) * (x * star z).re

theorem awgnInfoSummand_def (ρ : ℝ) (x z : ℂ) :
    awgnInfoSummand ρ x z =
      (1 / (1 + ρ)) * ‖x‖ ^ 2 - (ρ / (1 + ρ)) * ‖z‖ ^ 2 + (2 / (1 + ρ)) * (x * star z).re := rfl

private lemma measurable_awgnInfoSummand (ρ : ℝ) :
    Measurable fun xz : ℂ × ℂ ↦ awgnInfoSummand ρ xz.1 xz.2 := by
  unfold awgnInfoSummand
  fun_prop

/-- Algebraic identity `-‖z‖² + ‖x + z‖² / (1 + ρ) = awgnInfoSummand ρ x z`
(`main.tex:2544–2546`). -/
theorem neg_norm_sq_add_norm_sq_div_eq_awgnInfoSummand {ρ : ℝ} (hρ : 1 + ρ ≠ 0) (x z : ℂ) :
    -‖z‖ ^ 2 + ‖x + z‖ ^ 2 / (1 + ρ) = awgnInfoSummand ρ x z := by
  rw [awgnInfoSummand_def]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  field_simp [hρ]
  ring

/-- Log-likelihood ratio decomposition in nats (`main.tex:2540–2547`): for `ρ > 0` and
`x, y : Fin n → ℂ`,
`ln (w_n(x, y) / (Pbar W)(y)) = n ln(1 + ρ) + ∑ i, awgnInfoSummand ρ (x i) (y i - x i)`. -/
theorem log_awgnInfoDensity_eq {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (x y : Fin n → ℂ) :
    Real.log (awgnChannelDensity n x y /
        outputDensity (awgnInputMeasure n ρ) (awgnChannelDensity n) y) =
      (n : ℝ) * Real.log (1 + ρ) + ∑ i : Fin n, awgnInfoSummand ρ (x i) (y i - x i) := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have hπ : (0 : ℝ) < Real.pi ^ n := by positivity
  rw [outputDensity_awgn hρ y, awgnChannelDensity_def, properComplexGaussianPDFReal_one x y,
    properComplexGaussianPDFReal_smul_one 0 y h1ρ]
  simp only [Pi.zero_apply, sub_zero]
  have hdiv : Real.exp (-∑ i : Fin n, ‖y i - x i‖ ^ 2) / Real.pi ^ n /
      (Real.exp (-(∑ i : Fin n, ‖y i‖ ^ 2) / (1 + ρ)) / (Real.pi ^ n * (1 + ρ) ^ n)) =
      (1 + ρ) ^ n * Real.exp ((-∑ i : Fin n, ‖y i - x i‖ ^ 2) +
        (∑ i : Fin n, ‖y i‖ ^ 2) / (1 + ρ)) := by
    have hexp_sub : (-∑ i : Fin n, ‖y i - x i‖ ^ 2) + (∑ i : Fin n, ‖y i‖ ^ 2) / (1 + ρ) =
        (-∑ i : Fin n, ‖y i - x i‖ ^ 2) - (-(∑ i : Fin n, ‖y i‖ ^ 2) / (1 + ρ)) := by ring
    rw [hexp_sub, Real.exp_sub]
    field_simp [hπ.ne', (pow_pos h1ρ n).ne', (Real.exp_pos _).ne']
  rw [hdiv, Real.log_mul (pow_pos h1ρ n).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
  congr 1
  rw [← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show ‖y i‖ ^ 2 = ‖x i + (y i - x i)‖ ^ 2 by rw [add_sub_cancel]]
  exact neg_norm_sq_add_norm_sq_div_eq_awgnInfoSummand h1ρ.ne' (x i) (y i - x i)

/-- Log-likelihood ratio decomposition in bits (`main.tex:2576`): for `ρ > 0` and
`x, y : Fin n → ℂ`,
`log₂ (w_n(x, y) / (Pbar W)(y)) = n C(ρ) + log₂(e) ∑ i, awgnInfoSummand ρ (x i) (y i - x i)`. -/
theorem logb_awgnInfoDensity_eq {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (x y : Fin n → ℂ) :
    Real.logb 2 (awgnChannelDensity n x y /
        outputDensity (awgnInputMeasure n ρ) (awgnChannelDensity n) y) =
      (n : ℝ) * awgnCapacity ρ +
        Real.logb 2 (Real.exp 1) * ∑ i : Fin n, awgnInfoSummand ρ (x i) (y i - x i) := by
  rw [Real.logb, log_awgnInfoDensity_eq hρ x y, awgnCapacity_def, Real.logb, Real.logb,
    Real.log_exp]
  ring

/-- Centered Laplace scale parameter `λ(ρ) = √(ρ / (1 + ρ))` (`main.tex:2557`). -/
def awgnLaplaceScale (ρ : ℝ) : ℝ :=
  Real.sqrt (ρ / (1 + ρ))

theorem awgnLaplaceScale_def (ρ : ℝ) : awgnLaplaceScale ρ = Real.sqrt (ρ / (1 + ρ)) := rfl

theorem awgnLaplaceScale_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < awgnLaplaceScale ρ :=
  Real.sqrt_pos.mpr (div_pos hρ (by linarith))

theorem awgnLaplaceScale_lt_one {ρ : ℝ} (hρ : 0 ≤ ρ) : awgnLaplaceScale ρ < 1 := by
  rw [awgnLaplaceScale_def]
  have hlt : ρ / (1 + ρ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  calc Real.sqrt (ρ / (1 + ρ)) < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_nonneg hρ (by linarith)) hlt
    _ = 1 := Real.sqrt_one

/-- Hermitian $2 \times 2$ matrix
$\mathbf{A}(\rho) = \frac{1}{1+\rho}\begin{bmatrix} \rho & \sqrt{\rho} \\
\sqrt{\rho} & -\rho \end{bmatrix}$ representing the information-density quadratic form
(`main.tex:2550–2553`). -/
def awgnQuadMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((ρ / (1 + ρ) : ℝ) : ℂ), ((Real.sqrt ρ / (1 + ρ) : ℝ) : ℂ);
     ((Real.sqrt ρ / (1 + ρ) : ℝ) : ℂ), ((-ρ / (1 + ρ) : ℝ) : ℂ)]

/-- Diagonal eigenvalue matrix $\mathbf{D}(\rho) = \mathrm{diag}(\lambda, -\lambda)$
(`main.tex:2555`). -/
def awgnDiagMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((awgnLaplaceScale ρ : ℝ) : ℂ), -((awgnLaplaceScale ρ : ℝ) : ℂ)]

/-- Explicit unitary $2 \times 2$ matrix $\mathbf{Q}(\rho)$ diagonalizing $\mathbf{A}(\rho)$
(`main.tex:2555`). -/
def awgnUnitaryMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c := Real.sqrt ((1 + awgnLaplaceScale ρ) / 2)
  let s := Real.sqrt ((1 - awgnLaplaceScale ρ) / 2)
  !![(c : ℂ), (s : ℂ); -(s : ℂ), (c : ℂ)]

theorem isHermitian_awgnQuadMatrix (ρ : ℝ) : (awgnQuadMatrix ρ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [awgnQuadMatrix, Matrix.conjTranspose_apply]

theorem conjTranspose_mul_awgnUnitaryMatrix {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (awgnUnitaryMatrix ρ)ᴴ * awgnUnitaryMatrix ρ = 1 := by
  have hlt := (awgnLaplaceScale_lt_one hρ).le
  have hnn : 0 ≤ awgnLaplaceScale ρ := Real.sqrt_nonneg _
  set c := Real.sqrt ((1 + awgnLaplaceScale ρ) / 2)
  set s := Real.sqrt ((1 - awgnLaplaceScale ρ) / 2)
  have hc_sq : c ^ 2 = (1 + awgnLaplaceScale ρ) / 2 := Real.sq_sqrt (by linarith)
  have hs_sq : s ^ 2 = (1 - awgnLaplaceScale ρ) / 2 := Real.sq_sqrt (by linarith)
  have hsum : (c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) = 1 := by
    exact_mod_cast (by linear_combination hc_sq + hs_sq : c * c + s * s = 1)
  change !![(c : ℂ), (s : ℂ); -(s : ℂ), (c : ℂ)]ᴴ * !![(c : ℂ), (s : ℂ); -(s : ℂ), (c : ℂ)] = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true, Complex.star_def, map_neg,
      Complex.conj_ofReal]
  · linear_combination hsum
  · ring
  · ring
  · linear_combination hsum

theorem awgnUnitaryMatrix_mul_conjTranspose {ρ : ℝ} (hρ : 0 ≤ ρ) :
    awgnUnitaryMatrix ρ * (awgnUnitaryMatrix ρ)ᴴ = 1 := by
  have hlt := (awgnLaplaceScale_lt_one hρ).le
  have hnn : 0 ≤ awgnLaplaceScale ρ := Real.sqrt_nonneg _
  set c := Real.sqrt ((1 + awgnLaplaceScale ρ) / 2)
  set s := Real.sqrt ((1 - awgnLaplaceScale ρ) / 2)
  have hc_sq : c ^ 2 = (1 + awgnLaplaceScale ρ) / 2 := Real.sq_sqrt (by linarith)
  have hs_sq : s ^ 2 = (1 - awgnLaplaceScale ρ) / 2 := Real.sq_sqrt (by linarith)
  have hsum : (c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) = 1 := by
    exact_mod_cast (by linear_combination hc_sq + hs_sq : c * c + s * s = 1)
  change !![(c : ℂ), (s : ℂ); -(s : ℂ), (c : ℂ)] * !![(c : ℂ), (s : ℂ); -(s : ℂ), (c : ℂ)]ᴴ = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true, Complex.star_def, map_neg,
      Complex.conj_ofReal]
  · linear_combination hsum
  · ring
  · ring
  · linear_combination hsum

/-- Spectral factorization $\mathbf{A}(\rho) = \mathbf{Q}(\rho)^H \mathbf{D}(\rho) \mathbf{Q}(\rho)$
(`main.tex:2555`). -/
theorem awgnQuadMatrix_eq_conjTranspose_mul_diag_mul {ρ : ℝ} (hρ : 0 ≤ ρ) :
    awgnQuadMatrix ρ = (awgnUnitaryMatrix ρ)ᴴ * awgnDiagMatrix ρ * awgnUnitaryMatrix ρ := by
  have h1ρ : 0 < 1 + ρ := by linarith
  set lam := awgnLaplaceScale ρ
  have hlt : lam ≤ 1 := (awgnLaplaceScale_lt_one hρ).le
  have hlam_nn : 0 ≤ lam := Real.sqrt_nonneg _
  have hlam_sq : lam ^ 2 = ρ / (1 + ρ) := Real.sq_sqrt (div_nonneg hρ h1ρ.le)
  set c := Real.sqrt ((1 + lam) / 2)
  set s := Real.sqrt ((1 - lam) / 2)
  have hc_sq : c ^ 2 = (1 + lam) / 2 := Real.sq_sqrt (by linarith)
  have hs_sq : s ^ 2 = (1 - lam) / 2 := Real.sq_sqrt (by linarith)
  have h1sub : (1 - lam ^ 2) / 4 = 1 / (4 * (1 + ρ)) := by
    rw [hlam_sq]; field_simp [h1ρ.ne']; ring
  set r1 := ρ / (1 + ρ)
  set r2 := Real.sqrt ρ / (1 + ρ)
  have hdiag : (r1 : ℂ) = (c : ℂ) * (lam : ℂ) * (c : ℂ) - (s : ℂ) * (lam : ℂ) * (s : ℂ) := by
    exact_mod_cast (by linear_combination -hlam_sq - lam * hc_sq + lam * hs_sq :
      r1 = c * lam * c - s * lam * s)
  have hcs : (r2 : ℂ) = 2 * (lam : ℂ) * (c : ℂ) * (s : ℂ) := by
    have hprod : c * s = Real.sqrt ((1 - lam ^ 2) / 4) := by
      rw [← Real.sqrt_mul (by linarith : 0 ≤ (1 + lam) / 2)]
      congr 1; ring
    have h2lcs : r2 = 2 * lam * c * s := by
      symm
      rw [show 2 * lam * c * s = 2 * lam * (c * s) by ring, hprod, h1sub]
      have hsq_eq : (2 * lam * Real.sqrt (1 / (4 * (1 + ρ)))) ^ 2 = r2 ^ 2 := by
        dsimp [r2]
        calc (2 * lam * Real.sqrt (1 / (4 * (1 + ρ)))) ^ 2
            = 4 * lam ^ 2 * (Real.sqrt (1 / (4 * (1 + ρ)))) ^ 2 := by ring
          _ = 4 * r1 * (1 / (4 * (1 + ρ))) := by
              rw [hlam_sq, Real.sq_sqrt (by positivity)]
          _ = ρ / (1 + ρ) ^ 2 := by dsimp [r1]; field_simp [h1ρ.ne']
          _ = (Real.sqrt ρ) ^ 2 / (1 + ρ) ^ 2 := by rw [Real.sq_sqrt hρ]
          _ = (Real.sqrt ρ / (1 + ρ)) ^ 2 := by rw [div_pow]
      exact (sq_eq_sq₀ (by positivity) (by dsimp [r2]; positivity)).mp hsq_eq
    exact_mod_cast h2lcs
  have hA : awgnQuadMatrix ρ = !![(r1 : ℂ), (r2 : ℂ); (r2 : ℂ), -(r1 : ℂ)] := by
    simp [awgnQuadMatrix, r1, r2, neg_div]
  rw [hA]
  change !![(r1 : ℂ), (r2 : ℂ); (r2 : ℂ), -(r1 : ℂ)] =
    !![(c : ℂ), (s : ℂ); -(s : ℂ), (c : ℂ)]ᴴ *
      Matrix.diagonal ![(lam : ℂ), -(lam : ℂ)] *
      !![(c : ℂ), (s : ℂ); -(s : ℂ), (c : ℂ)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero,
      zero_ne_one, ↓reduceIte, Complex.star_def, map_neg, Complex.conj_ofReal]
  · linear_combination hdiag
  · linear_combination hcs
  · linear_combination hcs
  · linear_combination -hdiag

/-- Quadratic-form representation
$\zeta_\rho(\sqrt{\rho}\, g_0, g_1) = \mathrm{Re}(\vec{g}^H \mathbf{A} \vec{g})$
(`main.tex:2561–2562`). -/
theorem awgnInfoSummand_sqrt_mul_eq_quadForm {ρ : ℝ} (hρ : 0 ≤ ρ) (g : Fin 2 → ℂ) :
    awgnInfoSummand ρ ((Real.sqrt ρ : ℂ) * g 0) (g 1) =
      (star g ⬝ᵥ (awgnQuadMatrix ρ *ᵥ g)).re := by
  have h1ρ : 1 + ρ ≠ 0 := by linarith
  have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ
  set r1 := ρ / (1 + ρ)
  set r2 := Real.sqrt ρ / (1 + ρ)
  have hA : awgnQuadMatrix ρ = !![(r1 : ℂ), (r2 : ℂ); (r2 : ℂ), -(r1 : ℂ)] := by
    simp [awgnQuadMatrix, r1, r2, neg_div]
  have hrhs : (star g ⬝ᵥ (awgnQuadMatrix ρ *ᵥ g)).re =
      r1 * ((g 0).re ^ 2 + (g 0).im ^ 2 - (g 1).re ^ 2 - (g 1).im ^ 2) +
        2 * r2 * ((g 0).re * (g 1).re + (g 0).im * (g 1).im) := by
    rw [hA]
    simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec]
    ring
  rw [hrhs, awgnInfoSummand_def]
  have hnorm0 : ‖(Real.sqrt ρ : ℂ) * g 0‖ ^ 2 = ρ * ((g 0).re ^ 2 + (g 0).im ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg ρ), mul_pow, hsq,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  have hnorm1 : ‖g 1‖ ^ 2 = (g 1).re ^ 2 + (g 1).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : (((Real.sqrt ρ : ℂ) * g 0) * star (g 1)).re =
      Real.sqrt ρ * ((g 0).re * (g 1).re + (g 0).im * (g 1).im) := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [hnorm0, hnorm1, hre]
  dsimp [r1, r2]
  field_simp [h1ρ]
  ring

/-- Unitary diagonalization identity (`main.tex:2562–2565`):
`ζ_ρ(√ρ g_0, g_1) = λ(ρ) (‖(Q g)_0‖² - ‖(Q g)_1‖²)`. -/
theorem awgnInfoSummand_sqrt_mul_eq_unitary_diag {ρ : ℝ} (hρ : 0 ≤ ρ) (g : Fin 2 → ℂ) :
    awgnInfoSummand ρ ((Real.sqrt ρ : ℂ) * g 0) (g 1) =
      awgnLaplaceScale ρ *
        (‖(awgnUnitaryMatrix ρ *ᵥ g) 0‖ ^ 2 - ‖(awgnUnitaryMatrix ρ *ᵥ g) 1‖ ^ 2) := by
  rw [awgnInfoSummand_sqrt_mul_eq_quadForm hρ g, awgnQuadMatrix_eq_conjTranspose_mul_diag_mul hρ]
  have hassoc : ((awgnUnitaryMatrix ρ)ᴴ * awgnDiagMatrix ρ * awgnUnitaryMatrix ρ) *ᵥ g =
      (awgnUnitaryMatrix ρ)ᴴ *ᵥ (awgnDiagMatrix ρ *ᵥ (awgnUnitaryMatrix ρ *ᵥ g)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hassoc]
  set w := awgnUnitaryMatrix ρ *ᵥ g
  have hstar : star g ⬝ᵥ ((awgnUnitaryMatrix ρ)ᴴ *ᵥ (awgnDiagMatrix ρ *ᵥ w)) =
      star w ⬝ᵥ (awgnDiagMatrix ρ *ᵥ w) := by
    simp only [w, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.conjTranspose_apply,
      Pi.star_apply, star_add, star_mul']
    ring
  rw [hstar]
  simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec, awgnDiagMatrix, Complex.sq_norm,
    Complex.normSq_apply]
  ring

/-! ### 2. Exact i.i.d. centered Laplace law and moments under `jointInputOutputMeasure` -/

/-- One-dimensional centered proper complex Gaussian measure `CN(0, c)` on `ℂ`. -/
private def stdComplexGaussian (c : ℝ) : Measure ℂ :=
  (awgnInputMeasure 1 c).map (MeasurableEquiv.funUnique (Fin 1) ℂ)

private instance isProbabilityMeasure_stdComplexGaussian (c : ℝ) :
    IsProbabilityMeasure (stdComplexGaussian c) :=
  (Measure.isProbabilityMeasure_map_iff
    (MeasurableEquiv.funUnique (Fin 1) ℂ).measurable.aemeasurable).mpr inferInstance

private lemma posDef_smul_one_local {n : ℕ} {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
  have heq : (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; simp [Complex.real_smul]
  rw [heq]
  exact (Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℂ).PosDef).smul hc

private lemma posSemidef_smul_one_local {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  have heq : (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; simp [Complex.real_smul]
  rw [heq]
  exact (Matrix.PosSemidef.one : (1 : Matrix (Fin n) (Fin n) ℂ).PosSemidef).smul hc

private lemma stdComplexGaussian_eq_withDensity {c : ℝ} (hc : 0 < c) :
    stdComplexGaussian c =
      volume.withDensity fun w : ℂ ↦ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / c) / (Real.pi * c)) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℂ
  have hmp : MeasurePreserving e (volume : Measure (Fin 1 → ℂ)) (volume : Measure ℂ) :=
    measurePreserving_funUnique (volume : Measure ℂ) (Fin 1)
  ext S hS
  rw [stdComplexGaussian, Measure.map_apply e.measurable hS, awgnInputMeasure_def,
    properComplexGaussianMeasure_eq_withDensity 0 (posDef_smul_one_local hc),
    properComplexGaussianPDF_eq_ofReal, withDensity_apply _ (hS.preimage e.measurable),
    ← lintegral_indicator (hS.preimage e.measurable)]
  let F : ℂ → ℝ≥0∞ := S.indicator fun w ↦ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / c) / (Real.pi * c))
  have hcomp : ∀ z : Fin 1 → ℂ,
      (e ⁻¹' S).indicator
        (fun z ↦ ENNReal.ofReal
          (properComplexGaussianPDFReal 0 ((c : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) z)) z =
        F (e z) := by
    intro z
    have hez : e z = z 0 := rfl
    have hpdf : properComplexGaussianPDFReal 0 ((c : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) z =
        Real.exp (-‖z 0‖ ^ 2 / c) / (Real.pi * c) := by
      rw [properComplexGaussianPDFReal_smul_one 0 z hc]
      simp
    dsimp only [F]
    by_cases hz : z ∈ e ⁻¹' S
    · have hw : e z ∈ S := hz
      rw [indicator_of_mem hz, indicator_of_mem hw, hpdf, hez]
    · have hw : e z ∉ S := hz
      rw [indicator_of_notMem hz, indicator_of_notMem hw]
  simp_rw [hcomp]
  rw [hmp.lintegral_comp_emb e.measurableEmbedding F, lintegral_indicator hS,
    withDensity_apply _ hS]

private lemma awgnInputMeasure_eq_pi {n : ℕ} {c : ℝ} (hc : 0 < c) :
    awgnInputMeasure n c = Measure.pi fun _ : Fin n ↦ stdComplexGaussian c := by
  let g : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / c) / (Real.pi * c))
  have hg_meas : Measurable g := by
    refine Measurable.ennreal_ofReal ?_
    fun_prop
  have : IsProbabilityMeasure ((volume : Measure ℂ).withDensity g) :=
    stdComplexGaussian_eq_withDensity hc ▸ inferInstance
  symm
  simp_rw [stdComplexGaussian_eq_withDensity hc]
  rw [TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℂ)) (fun _ ↦ hg_meas)]
  rw [awgnInputMeasure_def,
    properComplexGaussianMeasure_eq_withDensity 0 (posDef_smul_one_local hc),
    properComplexGaussianPDF_eq_ofReal]
  change (volume : Measure (Fin n → ℂ)).withDensity (fun z ↦ ∏ i : Fin n, g (z i)) = _
  congr 1
  ext z
  have hnn : ∀ i : Fin n, 0 ≤ Real.exp (-‖z i‖ ^ 2 / c) / (Real.pi * c) := fun _ ↦ by positivity
  dsimp only [g]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hnn i,
    properComplexGaussianPDFReal_smul_one 0 z hc]
  congr 1
  simp only [Pi.zero_apply, sub_zero, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_pow, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]

private lemma map_scale_stdComplexGaussian {ρ : ℝ} (hρ : 0 < ρ) :
    (stdComplexGaussian 1).map (fun u : ℂ ↦ (Real.sqrt ρ : ℂ) * u) = stdComplexGaussian ρ := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℂ
  let L : Matrix (Fin 1) (Fin 1) ℂ := ((Real.sqrt ρ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hcomp : ((fun u : ℂ ↦ (Real.sqrt ρ : ℂ) * u) ∘ e) =
      e ∘ (fun z : Fin 1 → ℂ ↦ L *ᵥ z + 0) := by
    ext z
    change (Real.sqrt ρ : ℂ) * z 0 = (L *ᵥ z + 0) 0
    simp [L, Matrix.smul_mulVec]
  rw [stdComplexGaussian, stdComplexGaussian,
    Measure.map_map (by fun_prop) e.measurable, hcomp,
    ← Measure.map_map e.measurable (by fun_prop), awgnInputMeasure_def, awgnInputMeasure_def]
  have h1 : ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by simp
  rw [h1, map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one L 0]
  have hcov : L * 1 * Lᴴ = (ρ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have hLH : Lᴴ = L := by
      simp only [L, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal]
    rw [Matrix.mul_one, hLH]
    dsimp only [L]
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hρ.le]
  rw [Matrix.mulVec_zero, add_zero, hcov]

private lemma map_sqrt_pair_properComplexGaussianMeasure {ρ : ℝ} (hρ : 0 < ρ) :
    (properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)).map
        (fun g : Fin 2 → ℂ ↦ ((Real.sqrt ρ : ℂ) * g 0, g 1)) =
      (stdComplexGaussian ρ).prod (stdComplexGaussian 1) := by
  have h2 : properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Measure.pi fun _ : Fin 2 ↦ stdComplexGaussian 1 := by
    have h := awgnInputMeasure_eq_pi (n := 2) one_pos
    rw [awgnInputMeasure_def] at h
    simpa using h
  let f : Fin 2 → ℂ → ℂ := ![fun u ↦ (Real.sqrt ρ : ℂ) * u, id]
  have hf_meas : ∀ i : Fin 2, AEMeasurable (f i) (stdComplexGaussian 1) := fun i ↦ by
    fin_cases i <;> dsimp [f] <;> fun_prop
  have hcomp : (fun g : Fin 2 → ℂ ↦ ((Real.sqrt ρ : ℂ) * g 0, g 1)) =
      MeasurableEquiv.finTwoArrow ∘ (fun g : Fin 2 → ℂ ↦ fun i : Fin 2 ↦ f i (g i)) := rfl
  rw [h2, hcomp, ← Measure.map_map MeasurableEquiv.finTwoArrow.measurable
    (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> dsimp [f] <;> fun_prop),
    Measure.pi_map_pi hf_meas]
  have hvec : (fun i : Fin 2 ↦ (stdComplexGaussian 1).map (f i)) =
      ![stdComplexGaussian ρ, stdComplexGaussian 1] := by
    ext i : 1
    fin_cases i
    · exact map_scale_stdComplexGaussian hρ
    · simp [f]
  rw [hvec]
  exact (measurePreserving_finTwoArrow_vec (stdComplexGaussian ρ) (stdComplexGaussian 1)).map_eq

private lemma map_norm_sq_stdComplexGaussian_one :
    (stdComplexGaussian 1).map (fun w : ℂ ↦ ‖w‖ ^ 2) = expMeasure 1 := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℂ
  have hcomp : ((fun w : ℂ ↦ ‖w‖ ^ 2) ∘ e) =
      fun z : Fin 1 → ℂ ↦ ‖z 0 - (0 : Fin 1 → ℂ) 0‖ ^ 2 := by
    ext z; simp [e]
  rw [stdComplexGaussian, Measure.map_map (by fun_prop) e.measurable, hcomp, awgnInputMeasure_def]
  have h1 : ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by simp
  rw [h1, map_norm_sq_sub_eval_properComplexGaussianMeasure 0 Matrix.PosSemidef.one 0]
  simp

private lemma map_diff_norm_sq_eq_laplaceMeasure {b : ℝ} (hb : 0 < b) :
    (properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)).map
        (fun g : Fin 2 → ℂ ↦ b * (‖g 0‖ ^ 2 - ‖g 1‖ ^ 2)) =
      laplaceMeasure 0 b := by
  let μ2 := properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have h2 : μ2 = Measure.pi fun _ : Fin 2 ↦ stdComplexGaussian 1 := by
    have h := awgnInputMeasure_eq_pi (n := 2) one_pos
    rw [awgnInputMeasure_def] at h
    simpa [μ2] using h
  let U0 : (Fin 2 → ℂ) → ℝ := fun g ↦ b * ‖g 0‖ ^ 2
  let U1 : (Fin 2 → ℂ) → ℝ := fun g ↦ (-b) * ‖g 1‖ ^ 2
  have hsum_eq : (fun g : Fin 2 → ℂ ↦ b * (‖g 0‖ ^ 2 - ‖g 1‖ ^ 2)) = U0 + U1 := by
    ext g; dsimp [U0, U1]; ring
  have hm0 : Measurable U0 := by dsimp [U0]; fun_prop
  have hm1 : Measurable U1 := by dsimp [U1]; fun_prop
  have : IsProbabilityMeasure (μ2.map (U0 + U1)) :=
    (Measure.isProbabilityMeasure_map_iff (hm0.add hm1).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (laplaceMeasure 0 b) := isProbabilityMeasure_laplaceMeasure hb 0
  rw [hsum_eq]
  apply Measure.ext_of_charFun
  ext t
  have hind : IndepFun U0 U1 μ2 := by
    rw [h2]
    let X : Fin 2 → ℂ → ℝ := ![fun w ↦ b * ‖w‖ ^ 2, fun w ↦ (-b) * ‖w‖ ^ 2]
    have hiid : iIndepFun (fun i (g : Fin 2 → ℂ) ↦ X i (g i))
        (Measure.pi fun _ : Fin 2 ↦ stdComplexGaussian 1) :=
      iIndepFun_pi fun i ↦ by fin_cases i <;> dsimp [X] <;> fun_prop
    exact hiid.indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hnsq_meas : Measurable (fun w : ℂ ↦ ‖w‖ ^ 2) := by fun_prop
  have hmap0 : μ2.map U0 = (expMeasure 1).map (b * ·) := by
    let mp0 := measurePreserving_eval (fun _ : Fin 2 ↦ stdComplexGaussian 1) 0
    have hU0_comp : U0 = (b * ·) ∘ (fun w : ℂ ↦ ‖w‖ ^ 2) ∘ Function.eval 0 := rfl
    rw [h2, hU0_comp, ← Measure.map_map (measurable_const_mul b) (hnsq_meas.comp mp0.measurable),
      ← Measure.map_map hnsq_meas mp0.measurable, mp0.map_eq, map_norm_sq_stdComplexGaussian_one]
  have hmap1 : μ2.map U1 = (expMeasure 1).map ((-b) * ·) := by
    let mp1 := measurePreserving_eval (fun _ : Fin 2 ↦ stdComplexGaussian 1) 1
    have hU1_comp : U1 = ((-b) * ·) ∘ (fun w : ℂ ↦ ‖w‖ ^ 2) ∘ Function.eval 1 := rfl
    rw [h2, hU1_comp,
      ← Measure.map_map (measurable_const_mul (-b)) (hnsq_meas.comp mp1.measurable),
      ← Measure.map_map hnsq_meas mp1.measurable, mp1.map_eq, map_norm_sq_stdComplexGaussian_one]
  rw [hind.charFun_map_add_eq_mul hm0.aemeasurable hm1.aemeasurable, Pi.mul_apply, hmap0, hmap1,
    charFun_map_mul, charFun_map_mul, charFun_expMeasure one_pos, charFun_expMeasure one_pos,
    charFun_laplaceMeasure hb 0]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_neg,
    mul_zero, zero_mul, Complex.exp_zero]
  have hd1 : (1 : ℂ) - Complex.I * ((b : ℂ) * (t : ℂ)) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hd2 : (1 : ℂ) - Complex.I * (-(b : ℂ) * (t : ℂ)) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hd3 : (1 : ℂ) + (b : ℂ) ^ 2 * (t : ℂ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + b ^ 2 * t ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  rw [div_mul_div_comm, one_mul, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3, one_mul, one_mul]
  calc 1 + (b : ℂ) ^ 2 * (t : ℂ) ^ 2
      = 1 - Complex.I ^ 2 * (b : ℂ) ^ 2 * (t : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    _ = (1 - Complex.I * ((b : ℂ) * (t : ℂ))) * (1 - Complex.I * (-(b : ℂ) * (t : ℂ))) := by ring

private lemma map_awgnInfoSummand_pair {ρ : ℝ} (hρ : 0 < ρ) :
    ((stdComplexGaussian ρ).prod (stdComplexGaussian 1)).map
        (fun xz : ℂ × ℂ ↦ awgnInfoSummand ρ xz.1 xz.2) =
      laplaceMeasure 0 (awgnLaplaceScale ρ) := by
  rw [← map_sqrt_pair_properComplexGaussianMeasure hρ,
    Measure.map_map (measurable_awgnInfoSummand ρ) (by fun_prop)]
  have hfun : ((fun xz : ℂ × ℂ ↦ awgnInfoSummand ρ xz.1 xz.2) ∘
      fun g : Fin 2 → ℂ ↦ ((Real.sqrt ρ : ℂ) * g 0, g 1)) =
      (fun w : Fin 2 → ℂ ↦ awgnLaplaceScale ρ * (‖w 0‖ ^ 2 - ‖w 1‖ ^ 2)) ∘
        (fun g : Fin 2 → ℂ ↦ awgnUnitaryMatrix ρ *ᵥ g + 0) := by
    ext g
    simp only [Function.comp_apply, add_zero]
    exact awgnInfoSummand_sqrt_mul_eq_unitary_diag hρ.le g
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one (awgnUnitaryMatrix ρ) 0,
    Matrix.mul_one, awgnUnitaryMatrix_mul_conjTranspose hρ.le, Matrix.mulVec_zero, add_zero]
  exact map_diff_norm_sq_eq_laplaceMeasure (awgnLaplaceScale_pos hρ)

private lemma map_inputNoise_jointInputOutputMeasure {n : ℕ} (Pbar : Measure (Fin n → ℂ)) :
    (jointInputOutputMeasure Pbar volume (awgnChannelDensity n)).map
        (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦ (xy.1, xy.2 - xy.1)) =
      Pbar.prod (awgnInputMeasure n 1) := by
  let subSnd : (Fin n → ℂ) × (Fin n → ℂ) → (Fin n → ℂ) × (Fin n → ℂ) :=
    fun xy ↦ (xy.1, xy.2 - xy.1)
  have hsub_meas : Measurable subSnd := by dsimp [subSnd]; fun_prop
  have h1 : ((1 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by simp
  ext S hS
  change (jointInputOutputMeasure Pbar volume (awgnChannelDensity n)).map subSnd S = _
  rw [Measure.map_apply hsub_meas hS, jointInputOutputMeasure_def,
    withDensity_apply _ (hS.preimage hsub_meas), ← lintegral_indicator (hS.preimage hsub_meas)]
  have hw_meas : Measurable (Function.uncurry (awgnChannelDensity n)) :=
    (isChannelDensity_awgnChannelDensity n).1
  have hind_meas : Measurable ((subSnd ⁻¹' S).indicator
      fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦ ENNReal.ofReal (awgnChannelDensity n xy.1 xy.2)) :=
    (hw_meas.ennreal_ofReal).indicator (hS.preimage hsub_meas)
  rw [lintegral_prod _ hind_meas.aemeasurable, Measure.prod_apply hS]
  refine lintegral_congr fun x ↦ ?_
  let g : (Fin n → ℂ) → ℝ≥0∞ :=
    (Prod.mk x ⁻¹' S).indicator fun z ↦
      ENNReal.ofReal (properComplexGaussianPDFReal 0 (1 : Matrix (Fin n) (Fin n) ℂ) z)
  have hpt : ∀ y : Fin n → ℂ,
      (subSnd ⁻¹' S).indicator
        (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦
          ENNReal.ofReal (awgnChannelDensity n xy.1 xy.2)) (x, y) = g (y - x) := by
    intro y
    have hpdf : awgnChannelDensity n x y =
        properComplexGaussianPDFReal 0 (1 : Matrix (Fin n) (Fin n) ℂ) (y - x) := by
      rw [awgnChannelDensity_def, properComplexGaussianPDFReal_one x y,
        properComplexGaussianPDFReal_one 0 (y - x)]
      simp
    dsimp only [g]
    by_cases hmem : (x, y - x) ∈ S
    · have hm1 : (x, y) ∈ subSnd ⁻¹' S := hmem
      have hm2 : y - x ∈ Prod.mk x ⁻¹' S := hmem
      rw [indicator_of_mem hm1, indicator_of_mem hm2, hpdf]
    · have hm1 : (x, y) ∉ subSnd ⁻¹' S := hmem
      have hm2 : y - x ∉ Prod.mk x ⁻¹' S := hmem
      rw [indicator_of_notMem hm1, indicator_of_notMem hm2]
  simp_rw [hpt]
  rw [lintegral_sub_right_eq_self g x]
  rw [awgnInputMeasure_def, h1,
    properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one,
    properComplexGaussianPDF_eq_ofReal, withDensity_apply _ (hS.preimage measurable_prodMk_left),
    ← lintegral_indicator (hS.preimage measurable_prodMk_left)]

/-- Joint law of the `n` per-coordinate information-density summands under
`jointInputOutputMeasure (awgnInputMeasure n ρ) volume (awgnChannelDensity n)` is the `n`-fold
product of `laplaceMeasure 0 (awgnLaplaceScale ρ)` (`main.tex:2548–2568`). -/
theorem map_awgnInfoSummandVec_eq_pi_laplace (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    (jointInputOutputMeasure (awgnInputMeasure n ρ) volume (awgnChannelDensity n)).map
        (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦
          fun i : Fin n ↦ awgnInfoSummand ρ (xy.1 i) (xy.2 i - xy.1 i)) =
      Measure.pi fun _ : Fin n ↦ laplaceMeasure 0 (awgnLaplaceScale ρ) := by
  let e := (MeasurableEquiv.arrowProdEquivProdArrow ℂ ℂ (Fin n)).symm
  have hmp_e : MeasurePreserving e
      ((Measure.pi fun _ : Fin n ↦ stdComplexGaussian ρ).prod
        (Measure.pi fun _ : Fin n ↦ stdComplexGaussian 1))
      (Measure.pi fun _ : Fin n ↦ (stdComplexGaussian ρ).prod (stdComplexGaussian 1)) :=
    (measurePreserving_arrowProdEquivProdArrow ℂ ℂ (Fin n)
      (fun _ ↦ stdComplexGaussian ρ) (fun _ ↦ stdComplexGaussian 1)).symm
  have hpair_vec :
      (jointInputOutputMeasure (awgnInputMeasure n ρ) volume (awgnChannelDensity n)).map
        (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦ fun i : Fin n ↦ (xy.1 i, xy.2 i - xy.1 i)) =
      Measure.pi fun _ : Fin n ↦ (stdComplexGaussian ρ).prod (stdComplexGaussian 1) := by
    have hcomp : (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦
        fun i : Fin n ↦ (xy.1 i, xy.2 i - xy.1 i)) =
        e ∘ (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦ (xy.1, xy.2 - xy.1)) := rfl
    rw [hcomp, ← Measure.map_map e.measurable (by fun_prop),
      map_inputNoise_jointInputOutputMeasure (awgnInputMeasure n ρ),
      awgnInputMeasure_eq_pi hρ, awgnInputMeasure_eq_pi one_pos, hmp_e.map_eq]
  have hcomp2 : (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦
      fun i : Fin n ↦ awgnInfoSummand ρ (xy.1 i) (xy.2 i - xy.1 i)) =
      (fun p : Fin n → ℂ × ℂ ↦ fun i : Fin n ↦ awgnInfoSummand ρ (p i).1 (p i).2) ∘
        (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦ fun i : Fin n ↦ (xy.1 i, xy.2 i - xy.1 i)) := rfl
  have hm_post : Measurable
      (fun p : Fin n → ℂ × ℂ ↦ fun i : Fin n ↦ awgnInfoSummand ρ (p i).1 (p i).2) := by
    rw [measurable_pi_iff]
    intro i
    unfold awgnInfoSummand
    fun_prop
  have hm_pre : Measurable
      (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦ fun i : Fin n ↦ (xy.1 i, xy.2 i - xy.1 i)) := by
    rw [measurable_pi_iff]
    intro i
    fun_prop
  rw [hcomp2, ← Measure.map_map hm_post hm_pre,
    hpair_vec, Measure.pi_map_pi fun _ ↦ (measurable_awgnInfoSummand ρ).aemeasurable]
  simp_rw [map_awgnInfoSummand_pair hρ]

/-- Each coordinate summand `awgnInfoSummand ρ (X_i) (Y_i - X_i)` has exact law
`laplaceMeasure 0 √(ρ / (1 + ρ))` under `jointInputOutputMeasure` (`main.tex:2561–2568`). -/
theorem hasLaw_awgnInfoSummand {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (i : Fin n) :
    HasLaw (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦ awgnInfoSummand ρ (xy.1 i) (xy.2 i - xy.1 i))
      (laplaceMeasure 0 (Real.sqrt (ρ / (1 + ρ))))
      (jointInputOutputMeasure (awgnInputMeasure n ρ) volume (awgnChannelDensity n)) := by
  have : IsProbabilityMeasure (laplaceMeasure 0 (awgnLaplaceScale ρ)) :=
    isProbabilityMeasure_laplaceMeasure (awgnLaplaceScale_pos hρ) 0
  have hm_coord : Measurable fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦
      awgnInfoSummand ρ (xy.1 i) (xy.2 i - xy.1 i) := by
    unfold awgnInfoSummand
    fun_prop
  have hm_vec : Measurable fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦
      fun j : Fin n ↦ awgnInfoSummand ρ (xy.1 j) (xy.2 j - xy.1 j) := by
    rw [measurable_pi_iff]
    intro j
    unfold awgnInfoSummand
    fun_prop
  refine ⟨hm_coord.aemeasurable, ?_⟩
  have hcomp : (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦ awgnInfoSummand ρ (xy.1 i) (xy.2 i - xy.1 i)) =
      Function.eval i ∘ (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦
        fun j : Fin n ↦ awgnInfoSummand ρ (xy.1 j) (xy.2 j - xy.1 j)) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) hm_vec,
    map_awgnInfoSummandVec_eq_pi_laplace n hρ,
    (measurePreserving_eval (fun _ : Fin n ↦ laplaceMeasure 0 (awgnLaplaceScale ρ)) i).map_eq,
    awgnLaplaceScale_def]

/-- Mutual independence of the `n` coordinate information-density summands under
`jointInputOutputMeasure` (`main.tex:2548`). -/
theorem iIndepFun_awgnInfoSummand (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    iIndepFun
      (fun (i : Fin n) (xy : (Fin n → ℂ) × (Fin n → ℂ)) ↦
        awgnInfoSummand ρ (xy.1 i) (xy.2 i - xy.1 i))
      (jointInputOutputMeasure (awgnInputMeasure n ρ) volume (awgnChannelDensity n)) := by
  have hw := isChannelDensity_awgnChannelDensity n
  have := isProbabilityMeasure_jointInputOutputMeasure (awgnInputMeasure n ρ) volume hw
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hasLaw_awgnInfoSummand hρ i).aemeasurable,
    map_awgnInfoSummandVec_eq_pi_laplace n hρ]
  congr 1; ext i : 1
  rw [(hasLaw_awgnInfoSummand hρ i).map_eq, awgnLaplaceScale_def]

/-- Exact mean `𝔼[ζ_i] = 0` (`main.tex:2570`). -/
theorem integral_awgnInfoSummand_eq_zero {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (i : Fin n) :
    (∫ xy, awgnInfoSummand ρ (xy.1 i) (xy.2 i - xy.1 i)
      ∂jointInputOutputMeasure (awgnInputMeasure n ρ) volume (awgnChannelDensity n)) = 0 := by
  have hlaw := hasLaw_awgnInfoSummand hρ i
  have hmap := integral_map hlaw.aemeasurable aestronglyMeasurable_id
  simp only [id_eq] at hmap
  rw [← hmap, hlaw.map_eq, ← awgnLaplaceScale_def]
  exact integral_id_laplaceMeasure (awgnLaplaceScale_pos hρ) 0

/-- Exact variance `Var(ζ_i) = 2 ρ / (1 + ρ)` (`main.tex:2571`). -/
theorem variance_awgnInfoSummand_eq {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (i : Fin n) :
    Var[fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦ awgnInfoSummand ρ (xy.1 i) (xy.2 i - xy.1 i);
      jointInputOutputMeasure (awgnInputMeasure n ρ) volume (awgnChannelDensity n)] =
      2 * ρ / (1 + ρ) := by
  have hlaw := hasLaw_awgnInfoSummand hρ i
  have hv := variance_id_laplaceMeasure (awgnLaplaceScale_pos hρ) 0
  rw [awgnLaplaceScale_def] at hv
  have hmap : Var[id; (jointInputOutputMeasure (awgnInputMeasure n ρ) volume
      (awgnChannelDensity n)).map
        (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦ awgnInfoSummand ρ (xy.1 i) (xy.2 i - xy.1 i))] =
      Var[fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦ awgnInfoSummand ρ (xy.1 i) (xy.2 i - xy.1 i);
        jointInputOutputMeasure (awgnInputMeasure n ρ) volume (awgnChannelDensity n)] :=
    variance_map aemeasurable_id hlaw.aemeasurable
  rw [hlaw.map_eq] at hmap
  rw [← hmap, hv, Real.sq_sqrt (div_nonneg hρ.le (by linarith))]
  ring

/-- Exact third absolute moment `𝔼[|ζ_i|³] = 6 (ρ / (1 + ρ))^(3 / 2)` (`main.tex:2572`). -/
theorem integral_abs_pow_three_awgnInfoSummand_eq {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (i : Fin n) :
    (∫ xy, |awgnInfoSummand ρ (xy.1 i) (xy.2 i - xy.1 i)| ^ 3
      ∂jointInputOutputMeasure (awgnInputMeasure n ρ) volume (awgnChannelDensity n)) =
      6 * (ρ / (1 + ρ)) ^ (3 / 2 : ℝ) := by
  have hlaw := hasLaw_awgnInfoSummand hρ i
  have hm3 := integral_pow_abs_sub_laplaceMeasure (awgnLaplaceScale_pos hρ) 0 3
  simp only [sub_zero, awgnLaplaceScale_def] at hm3
  have hmap : (∫ y, |y| ^ 3 ∂(jointInputOutputMeasure (awgnInputMeasure n ρ) volume
      (awgnChannelDensity n)).map
        (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦ awgnInfoSummand ρ (xy.1 i) (xy.2 i - xy.1 i))) =
      ∫ xy, |awgnInfoSummand ρ (xy.1 i) (xy.2 i - xy.1 i)| ^ 3
        ∂jointInputOutputMeasure (awgnInputMeasure n ρ) volume (awgnChannelDensity n) :=
    integral_map hlaw.aemeasurable
      (by fun_prop : Continuous fun y : ℝ ↦ |y| ^ 3).aestronglyMeasurable
  rw [hlaw.map_eq] at hmap
  rw [← hmap, hm3]
  have hr : 0 ≤ ρ / (1 + ρ) := div_nonneg hρ.le (by linarith)
  have hpow : Real.sqrt (ρ / (1 + ρ)) ^ 3 = (ρ / (1 + ρ)) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hr]
    norm_num
  rw [hpow]
  norm_num

/-! ### 3. Measure-theoretic variance identities for `V_tot(ρ)` and `V(ρ)` -/

private lemma memLp_two_id_laplaceMeasure (b : ℝ) : MemLp id 2 (laplaceMeasure 0 b) := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  simpa [sub_zero] using integrable_pow_abs_sub_laplaceMeasure (b := b) 0 2

/-- Measure-theoretic characterization of `V_tot(ρ)` (`main.tex:651, 655`): for `n ≥ 1` and `ρ > 0`,
`(log₂ e)² / n · Var_{Pbar ∘ W}[ln (W(Y | X) / (Pbar W)(Y))] = awgnTotalVar ρ`. -/
theorem variance_log_awgnInfoDensity_joint_eq_awgnTotalVar {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ((Real.logb 2 (Real.exp 1)) ^ 2 / (n : ℝ)) *
        Var[fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦
          Real.log (awgnChannelDensity n xy.1 xy.2 /
            outputDensity (awgnInputMeasure n ρ) (awgnChannelDensity n) xy.2);
          jointInputOutputMeasure (awgnInputMeasure n ρ) volume (awgnChannelDensity n)] =
      awgnTotalVar ρ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let μ := jointInputOutputMeasure (awgnInputMeasure n ρ) volume (awgnChannelDensity n)
  have hw := isChannelDensity_awgnChannelDensity n
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_jointInputOutputMeasure (awgnInputMeasure n ρ) volume hw
  let Z : Fin n → (Fin n → ℂ) × (Fin n → ℂ) → ℝ :=
    fun i xy ↦ awgnInfoSummand ρ (xy.1 i) (xy.2 i - xy.1 i)
  have hZ_lp : ∀ i : Fin n, MemLp (Z i) 2 μ := fun i ↦ by
    have hlaw := hasLaw_awgnInfoSummand hρ i
    have hm : Measurable (Z i) := by
      dsimp [Z]
      unfold awgnInfoSummand
      fun_prop
    exact (memLp_two_id_laplaceMeasure (Real.sqrt (ρ / (1 + ρ)))).comp_measurePreserving
      (hlaw.measurePreserving hm)
  have hsum_asm : AEStronglyMeasurable (fun xy ↦ ∑ i : Fin n, Z i xy) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hZ_lp i).aestronglyMeasurable
  have hlog_eq : (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦
      Real.log (awgnChannelDensity n xy.1 xy.2 /
        outputDensity (awgnInputMeasure n ρ) (awgnChannelDensity n) xy.2)) =
      fun xy ↦ (∑ i : Fin n, Z i xy) + (n : ℝ) * Real.log (1 + ρ) := by
    ext xy
    rw [log_awgnInfoDensity_eq hρ xy.1 xy.2, add_comm]
  rw [hlog_eq, variance_add_const hsum_asm]
  have hsum_pi : (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦ ∑ i : Fin n, Z i xy) =
      ∑ i : Fin n, Z i := by ext xy; simp [Finset.sum_apply]
  rw [hsum_pi, IndepFun.variance_sum (fun i _ ↦ hZ_lp i)
    (fun i _ j _ hij ↦ (iIndepFun_awgnInfoSummand n hρ).indepFun hij)]
  dsimp only [Z, μ]
  simp_rw [variance_awgnInfoSummand_eq hρ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, awgnTotalVar_def]
  field_simp [hn_pos.ne']

private lemma channelLaw_awgn_eq_map_add {n : ℕ} (x : Fin n → ℂ) :
    channelLaw volume (awgnChannelDensity n) x = (awgnInputMeasure n 1).map (x + ·) := by
  have h1 : ((1 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by simp
  ext S hS
  rw [Measure.map_apply (measurable_const_add x) hS, awgnInputMeasure_def, h1,
    properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one,
    properComplexGaussianPDF_eq_ofReal, withDensity_apply _ (hS.preimage (measurable_const_add x)),
    ← lintegral_indicator (hS.preimage (measurable_const_add x)),
    channelLaw_def, withDensity_apply _ hS, ← lintegral_indicator hS]
  let g : (Fin n → ℂ) → ℝ≥0∞ :=
    S.indicator fun y ↦ ENNReal.ofReal (awgnChannelDensity n x y)
  have hpt : ∀ z : Fin n → ℂ,
      ((x + ·) ⁻¹' S).indicator
        (fun z ↦ ENNReal.ofReal (properComplexGaussianPDFReal 0 (1 : Matrix (Fin n) (Fin n) ℂ) z))
          z = g (x + z) := by
    intro z
    have hpdf : properComplexGaussianPDFReal 0 (1 : Matrix (Fin n) (Fin n) ℂ) z =
        awgnChannelDensity n x (x + z) := by
      rw [awgnChannelDensity_def, properComplexGaussianPDFReal_one x (x + z),
        properComplexGaussianPDFReal_one 0 z]
      simp
    dsimp only [g]
    by_cases hz : x + z ∈ S
    · have hz' : z ∈ (x + ·) ⁻¹' S := hz
      rw [indicator_of_mem hz', indicator_of_mem hz, hpdf]
    · have hz' : z ∉ (x + ·) ⁻¹' S := hz
      rw [indicator_of_notMem hz', indicator_of_notMem hz]
  simp_rw [hpt]
  rw [lintegral_add_left_eq_self g x]

private lemma memLp_two_quad_gaussianReal_half (α β : ℝ) :
    MemLp (fun a : ℝ ↦ α * a ^ 2 + β * a) 2 (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  have hsq : MemLp (fun a : ℝ ↦ a ^ 2) 2 (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
    rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
    simpa [← pow_mul] using TauCeti.integrable_pow_gaussianReal 0 (1 / 2 : ℝ≥0) 4
  exact (hsq.const_mul α).add ((memLp_id_gaussianReal 2).const_mul β)

private lemma variance_quad_gaussianReal_half (α β : ℝ) :
    Var[fun a : ℝ ↦ α * a ^ 2 + β * a; gaussianReal 0 (1 / 2 : ℝ≥0)] = (α ^ 2 + β ^ 2) / 2 := by
  let γ := gaussianReal 0 (1 / 2 : ℝ≥0)
  have hlp := memLp_two_quad_gaussianReal_half α β
  rw [variance_eq_sub hlp]
  have hint_sq : Integrable (fun a : ℝ ↦ a ^ 2) γ := TauCeti.integrable_pow_gaussianReal 0 _ 2
  have hint_id : Integrable (fun a : ℝ ↦ a) γ := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 (1 / 2 : ℝ≥0) 1
  have hint_3 : Integrable (fun a : ℝ ↦ a ^ 3) γ := TauCeti.integrable_pow_gaussianReal 0 _ 3
  have hint_4 : Integrable (fun a : ℝ ↦ a ^ 4) γ := TauCeti.integrable_pow_gaussianReal 0 _ 4
  have hm1 : ∫ a, a ∂γ = 0 := integral_id_gaussianReal
  have hm2 : ∫ a, a ^ 2 ∂γ = 1 / 2 := by
    have h := integral_sq_gaussianReal 0 (1 / 2 : ℝ≥0)
    norm_num at h
    exact h
  have hm3 : ∫ a, a ^ 3 ∂γ = 0 := by
    have h := centralMoment_id_two_mul_add_one_gaussianReal 0 (1 / 2 : ℝ≥0) 1
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
      sub_zero] at h
    exact h
  have hm4 : ∫ a, a ^ 4 ∂γ = 3 / 4 := by
    have h := integral_sub_pow_four_gaussianReal 0 (1 / 2 : ℝ≥0)
    norm_num at h
    exact h
  have hmean : (∫ a, (α * a ^ 2 + β * a) ∂γ) = α / 2 := by
    rw [integral_add (hint_sq.const_mul α) (hint_id.const_mul β), integral_const_mul,
      integral_const_mul, hm2, hm1]
    ring
  have hsq_exp : (fun a : ℝ ↦ α * a ^ 2 + β * a) ^ 2 =
      fun a ↦ α ^ 2 * a ^ 4 + (2 * α * β * a ^ 3 + β ^ 2 * a ^ 2) := by
    ext a; simp only [Pi.pow_apply]; ring
  have hint_32 : Integrable (fun a : ℝ ↦ 2 * α * β * a ^ 3 + β ^ 2 * a ^ 2) γ :=
    (hint_3.const_mul (2 * α * β)).add (hint_sq.const_mul (β ^ 2))
  have hsec : (∫ a, ((fun a : ℝ ↦ α * a ^ 2 + β * a) ^ 2) a ∂γ) =
      3 / 4 * α ^ 2 + 1 / 2 * β ^ 2 := by
    rw [hsq_exp]
    dsimp only
    rw [integral_add (hint_4.const_mul (α ^ 2)) hint_32,
      integral_add (hint_3.const_mul (2 * α * β)) (hint_sq.const_mul (β ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul, hm4, hm3, hm2]
    ring
  change (∫ a, ((fun a : ℝ ↦ α * a ^ 2 + β * a) ^ 2) a ∂γ) -
      (∫ a, (α * a ^ 2 + β * a) ∂γ) ^ 2 = _
  rw [hsec, hmean]
  ring

private lemma map_re_im_stdComplexGaussian_one :
    (stdComplexGaussian 1).map (fun z : ℂ ↦ (z.re, z.im)) =
      (gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℂ
  have hcomp : ((fun z : ℂ ↦ (z.re, z.im)) ∘ e) =
      fun z : Fin 1 → ℂ ↦ ((z 0).re - ((0 : Fin 1 → ℂ) 0).re,
        (z 0).im - ((0 : Fin 1 → ℂ) 0).im) := by
    ext z <;> simp [e]
  rw [stdComplexGaussian, Measure.map_map (by fun_prop) e.measurable, hcomp, awgnInputMeasure_def]
  have h1 : ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by simp
  rw [h1, map_re_im_sub_eval_properComplexGaussianMeasure 0 Matrix.PosSemidef.one 0]
  have hhalf : (2⁻¹ : ℝ).toNNReal = (2⁻¹ : ℝ≥0) := by ext; norm_num
  simp [hhalf]

private lemma memLp_two_condCoord (ρ : ℝ) (w : ℂ) :
    MemLp (fun z : ℂ ↦ -(ρ / (1 + ρ)) * ‖z‖ ^ 2 + (2 / (1 + ρ)) * (w * star z).re) 2
      (stdComplexGaussian 1) := by
  let q : ℝ × ℝ → ℝ := fun ab ↦
    (-(ρ / (1 + ρ)) * ab.1 ^ 2 + (2 * w.re / (1 + ρ)) * ab.1) +
      (-(ρ / (1 + ρ)) * ab.2 ^ 2 + (2 * w.im / (1 + ρ)) * ab.2)
  have hq_lp : MemLp q 2
      ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))) :=
    ((memLp_two_quad_gaussianReal_half _ _).comp_fst _).add
      ((memLp_two_quad_gaussianReal_half _ _).comp_snd _)
  have hmp : MeasurePreserving (fun z : ℂ ↦ (z.re, z.im)) (stdComplexGaussian 1)
      ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))) :=
    ⟨by fun_prop, map_re_im_stdComplexGaussian_one⟩
  have hcomp : (fun z : ℂ ↦ -(ρ / (1 + ρ)) * ‖z‖ ^ 2 + (2 / (1 + ρ)) * (w * star z).re) =
      q ∘ fun z : ℂ ↦ (z.re, z.im) := by
    ext z
    simp only [q, Function.comp_apply, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hcomp]
  exact hq_lp.comp_measurePreserving hmp

private lemma variance_condCoord {ρ : ℝ} (hρ : 1 + ρ ≠ 0) (w : ℂ) :
    Var[fun z : ℂ ↦ -(ρ / (1 + ρ)) * ‖z‖ ^ 2 + (2 / (1 + ρ)) * (w * star z).re;
      stdComplexGaussian 1] = (ρ ^ 2 + 2 * ‖w‖ ^ 2) / (1 + ρ) ^ 2 := by
  let q1 : ℝ → ℝ := fun a ↦ -(ρ / (1 + ρ)) * a ^ 2 + (2 * w.re / (1 + ρ)) * a
  let q2 : ℝ → ℝ := fun b ↦ -(ρ / (1 + ρ)) * b ^ 2 + (2 * w.im / (1 + ρ)) * b
  let q : ℝ × ℝ → ℝ := fun ab ↦ q1 ab.1 + q2 ab.2
  have hmp : MeasurePreserving (fun z : ℂ ↦ (z.re, z.im)) (stdComplexGaussian 1)
      ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))) :=
    ⟨by fun_prop, map_re_im_stdComplexGaussian_one⟩
  have hq_meas : AEMeasurable q
      ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))) := by
    dsimp [q, q1, q2]; fun_prop
  have hcomp : (fun z : ℂ ↦ -(ρ / (1 + ρ)) * ‖z‖ ^ 2 + (2 / (1 + ρ)) * (w * star z).re) =
      fun z : ℂ ↦ q (z.re, z.im) := by
    ext z
    simp only [q, q1, q2, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hcomp, hmp.variance_fun_comp hq_meas]
  dsimp only [q]
  rw [variance_add_prod (memLp_two_quad_gaussianReal_half _ _)
      (memLp_two_quad_gaussianReal_half _ _),
    variance_quad_gaussianReal_half, variance_quad_gaussianReal_half, Complex.sq_norm,
    Complex.normSq_apply]
  field_simp [hρ]
  ring

/-- Exact conditional variance of the complex AWGN log-likelihood ratio given codeword `x`:
`Var_{Y ~ W(· | x)}[ln (W(Y | x) / (Pbar W)(Y))] = (n ρ² + 2 ∑ i, ‖x i‖²) / (1 + ρ)²`. -/
theorem variance_log_awgnInfoDensity_channelLaw_eq {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin n → ℂ) :
    Var[fun y : Fin n → ℂ ↦
      Real.log (awgnChannelDensity n x y /
        outputDensity (awgnInputMeasure n ρ) (awgnChannelDensity n) y);
      channelLaw volume (awgnChannelDensity n) x] =
      ((n : ℝ) * ρ ^ 2 + 2 * ∑ i : Fin n, ‖x i‖ ^ 2) / (1 + ρ) ^ 2 := by
  have h1ρ : 0 < 1 + ρ := by linarith
  let f : Fin n → ℂ → ℝ :=
    fun i z ↦ -(ρ / (1 + ρ)) * ‖z‖ ^ 2 + (2 / (1 + ρ)) * (x i * star z).re
  let L : (Fin n → ℂ) → ℝ := fun y ↦
    Real.log (awgnChannelDensity n x y /
      outputDensity (awgnInputMeasure n ρ) (awgnChannelDensity n) y)
  have hL_meas : Measurable L := by
    refine Measurable.log (Measurable.div ?_ ?_)
    · change Measurable (Function.uncurry (awgnChannelDensity n) ∘ fun y : Fin n → ℂ ↦ (x, y))
      exact (isChannelDensity_awgnChannelDensity n).1.comp (by fun_prop)
    · rw [funext (outputDensity_awgn hρ)]
      exact measurable_properComplexGaussianPDFReal 0 _
  rw [channelLaw_awgn_eq_map_add x,
    variance_map (hL_meas.aemeasurable) (measurable_const_add x).aemeasurable,
    awgnInputMeasure_eq_pi one_pos]
  have hdecomp : (L ∘ (x + ·)) = fun z : Fin n → ℂ ↦
      (∑ i : Fin n, f i (z i)) +
        ((n : ℝ) * Real.log (1 + ρ) + (1 / (1 + ρ)) * ∑ i : Fin n, ‖x i‖ ^ 2) := by
    ext z
    simp only [L, f, Function.comp_apply, log_awgnInfoDensity_eq hρ x (x + z), Pi.add_apply,
      add_sub_cancel_left, awgnInfoSummand_def]
    rw [Finset.mul_sum]
    have hsum : ∑ i : Fin n, ((1 / (1 + ρ)) * ‖x i‖ ^ 2 - (ρ / (1 + ρ)) * ‖z i‖ ^ 2 +
        (2 / (1 + ρ)) * (x i * star (z i)).re) =
        (∑ i : Fin n, (-(ρ / (1 + ρ)) * ‖z i‖ ^ 2 + (2 / (1 + ρ)) * (x i * star (z i)).re)) +
          ∑ i : Fin n, (1 / (1 + ρ)) * ‖x i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; ring
  have hsum_asm : AEStronglyMeasurable (fun z : Fin n → ℂ ↦ ∑ i : Fin n, f i (z i))
      (Measure.pi fun _ : Fin n ↦ stdComplexGaussian 1) := by
    refine Measurable.aestronglyMeasurable ?_
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    dsimp [f]; fun_prop
  rw [hdecomp, variance_add_const hsum_asm]
  have hsum_pi_eq : (fun z : Fin n → ℂ ↦ ∑ i : Fin n, f i (z i)) =
      ∑ i : Fin n, fun z : Fin n → ℂ ↦ f i (z i) := by ext z; simp [Finset.sum_apply]
  rw [hsum_pi_eq, variance_sum_pi fun i ↦ memLp_two_condCoord ρ (x i)]
  simp_rw [variance_condCoord h1ρ.ne', ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]

/-- Equal-power codeword dispersion identity (`main.tex:653`): when `∑ i, ‖x i‖² = n ρ`, scaling
the conditional information-density variance by `(log₂ e)² / n` yields `awgnDispersion ρ`. -/
theorem variance_log_awgnInfoDensity_channelLaw_of_norm_sq_eq {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ : 0 < ρ) {x : Fin n → ℂ} (hx : ∑ i : Fin n, ‖x i‖ ^ 2 = (n : ℝ) * ρ) :
    ((Real.logb 2 (Real.exp 1)) ^ 2 / (n : ℝ)) *
        Var[fun y : Fin n → ℂ ↦
          Real.log (awgnChannelDensity n x y /
            outputDensity (awgnInputMeasure n ρ) (awgnChannelDensity n) y);
          channelLaw volume (awgnChannelDensity n) x] =
      awgnDispersion ρ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1ρ : 1 + ρ ≠ 0 := by linarith
  have hρ1 : ρ + 1 ≠ 0 := by linarith
  rw [variance_log_awgnInfoDensity_channelLaw_eq hρ x, hx, awgnDispersion_def]
  field_simp [hn_pos.ne', h1ρ, hρ1]
  ring

/-- Measure-theoretic characterization of `V(ρ)` (`main.tex:646`): for `n ≥ 1` and `ρ > 0`,
`(log₂ e)² / n · 𝔼_{X ~ CN(0, ρ I_n)}[Var_{Y ~ W(· | X)}[ln (W(Y | X) / (Pbar W)(Y))]] = V(ρ)`. -/
theorem integral_variance_log_awgnInfoDensity_channelLaw_eq_awgnDispersion {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ((Real.logb 2 (Real.exp 1)) ^ 2 / (n : ℝ)) *
        (∫ x, Var[fun y : Fin n → ℂ ↦
          Real.log (awgnChannelDensity n x y /
            outputDensity (awgnInputMeasure n ρ) (awgnChannelDensity n) y);
          channelLaw volume (awgnChannelDensity n) x] ∂awgnInputMeasure n ρ) =
      awgnDispersion ρ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1ρ : 1 + ρ ≠ 0 := by linarith
  have hρ1 : ρ + 1 ≠ 0 := by linarith
  simp_rw [variance_log_awgnInfoDensity_channelLaw_eq hρ]
  have hint_norm : ∀ i : Fin n, Integrable (fun x : Fin n → ℂ ↦ ‖x i‖ ^ 2) (awgnInputMeasure n ρ) :=
    fun i ↦ by
      rw [awgnInputMeasure_def]
      simpa only [Pi.zero_apply, sub_zero] using
        integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0
          ((ρ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) i
  have hint_sum : Integrable (fun x : Fin n → ℂ ↦ ∑ i : Fin n, ‖x i‖ ^ 2) (awgnInputMeasure n ρ) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_norm i
  have hexp_norm : ∀ i : Fin n,
      (∫ x : Fin n → ℂ, ‖x i‖ ^ 2 ∂awgnInputMeasure n ρ) = ρ := fun i ↦ by
    rw [awgnInputMeasure_def]
    have h := integral_norm_sq_sub_eval_properComplexGaussianMeasure 0
      (posSemidef_smul_one_local hρ.le) i
    simpa only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Complex.ofReal_re] using h
  rw [integral_div, integral_add (integrable_const _) (hint_sum.const_mul 2), integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hint_norm i]
  simp_rw [hexp_norm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, awgnDispersion_def]
  field_simp [hn_pos.ne', h1ρ, hρ1]
  ring

/-! ### 4. Lemma 3 (normal approximation) and combined finite-blocklength bound -/

private lemma measureReal_le_one_local {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

/-- Per-message complex AWGN normal-approximation bound (`(M - 1 : ℝ) ≤ 2 ^ (n * R)`, `0 ≤ ρ`). -/
theorem codeErr_awgn_le_normalErrorBound {M n : ℕ} {R ρ : ℝ} (hρ : 0 ≤ ρ)
    (hM : ((M - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R))
    {g : (Fin M → Fin n → ℂ) → (Fin n → ℂ) → Fin M}
    (hg : IsChannelMLDecoder (awgnChannelDensity n) g) (b : Fin M) :
    (jointCodeOutMeasure M (awgnInputMeasure n ρ) volume (awgnChannelDensity n) b).real
      {cy | g cy.1 cy.2 ≠ b} ≤ normalErrorBound (n : ℝ) R ρ := by
  have hw := isChannelDensity_awgnChannelDensity n
  have := isProbabilityMeasure_jointCodeOutMeasure M (awgnInputMeasure n ρ) volume hw b
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [normalErrorBound_def]; split_ifs
    · exact measureReal_le_one_local _ _
    · exfalso; simp at *
  · rcases hρ.eq_or_lt with rfl | hρ_pos
    · rw [normalErrorBound_def]; split_ifs with h
      · exact measureReal_le_one_local _ _
      · exact absurd (Or.inr le_rfl) h
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [normalErrorBound_of_pos hn_pos hρ_pos]
      refine le_min (measureReal_le_one_local _ _) ?_
      let κ : ℝ := Real.logb 2 (n : ℝ) / (2 * (n : ℝ))
      have hshannon :=
        shannon_achievability_bound_msg hn (awgnInputMeasure n ρ) volume hw hg hM κ b
      have h2pow : (2 : ℝ) ^ (-(n : ℝ) * κ) = 1 / Real.sqrt (n : ℝ) := by
        have hexp_eq : -(n : ℝ) * κ = Real.logb 2 (n : ℝ) * (-(1 / 2 : ℝ)) := by
          dsimp [κ]; field_simp [hn_pos.ne']
        rw [hexp_eq, Real.rpow_mul zero_le_two, Real.rpow_logb two_pos (by norm_num) hn_pos,
          Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, one_div]
      let μ := jointInputOutputMeasure (awgnInputMeasure n ρ) volume (awgnChannelDensity n)
      have : IsProbabilityMeasure μ :=
        isProbabilityMeasure_jointInputOutputMeasure (awgnInputMeasure n ρ) volume hw
      have hlog2e_pos : 0 < Real.logb 2 (Real.exp 1) := by
        rw [Real.logb, Real.log_exp]
        exact div_pos one_pos (Real.log_pos (by norm_num))
      let thr : ℝ := ((n : ℝ) * (R - awgnCapacity ρ) + Real.logb 2 (n : ℝ) / 2) /
        Real.logb 2 (Real.exp 1)
      have hset_eq :
          {xy : (Fin n → ℂ) × (Fin n → ℂ) |
            (1 / (n : ℝ)) * Real.logb 2 (awgnChannelDensity n xy.1 xy.2 /
              outputDensity (awgnInputMeasure n ρ) (awgnChannelDensity n) xy.2) ≤ R + κ} =
          {xy : (Fin n → ℂ) × (Fin n → ℂ) |
            ∑ i : Fin n, awgnInfoSummand ρ (xy.1 i) (xy.2 i - xy.1 i) ≤ thr} := by
        ext xy
        simp only [mem_ofPred_eq, logb_awgnInfoDensity_eq hρ_pos xy.1 xy.2]
        rw [one_div, inv_mul_le_iff₀ hn_pos, le_div_iff₀ hlog2e_pos]
        have hnk : (n : ℝ) * (R + κ) - (n : ℝ) * awgnCapacity ρ =
            (n : ℝ) * (R - awgnCapacity ρ) + Real.logb 2 (n : ℝ) / 2 := by
          dsimp [κ]; field_simp [hn_pos.ne']; ring
        constructor <;> intro h
        · linarith
        · linarith
      have hbe := probReal_sum_le_of_iid_laplace hn (awgnLaplaceScale_pos hρ_pos)
        (iIndepFun_awgnInfoSummand n hρ_pos) (fun i ↦ hasLaw_awgnInfoSummand hρ_pos i) thr
      have harg_eq : thr / (Real.sqrt (2 * (n : ℝ)) * Real.sqrt (ρ / (1 + ρ))) =
          (Real.sqrt (n : ℝ) * (R - awgnCapacity ρ) +
            Real.logb 2 (n : ℝ) / (2 * Real.sqrt (n : ℝ))) / Real.sqrt (awgnTotalVar ρ) := by
        have hsqrt_vtot : Real.sqrt (awgnTotalVar ρ) =
            Real.logb 2 (Real.exp 1) * Real.sqrt (2 * ρ / (1 + ρ)) := by
          rw [awgnTotalVar_def, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlog2e_pos.le]
        have hsqrt_prod : Real.sqrt (2 * (n : ℝ)) * Real.sqrt (ρ / (1 + ρ)) =
            Real.sqrt (n : ℝ) * Real.sqrt (2 * ρ / (1 + ρ)) := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hn_pos.le]
          congr 1; ring
        have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hs2ρ_pos : 0 < Real.sqrt (2 * ρ / (1 + ρ)) :=
          Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
        have hthr_sn : thr =
            (Real.sqrt (n : ℝ) ^ 2 * (R - awgnCapacity ρ) + Real.logb 2 (n : ℝ) / 2) /
              Real.logb 2 (Real.exp 1) := by
          dsimp only [thr]
          rw [Real.sq_sqrt hn_pos.le]
        rw [hsqrt_vtot, hsqrt_prod, hthr_sn]
        field_simp [hlog2e_pos.ne', hsn_pos.ne', hs2ρ_pos.ne']
      refine hshannon.trans ?_
      rw [hset_eq, h2pow]
      calc μ.real {xy | ∑ i : Fin n, awgnInfoSummand ρ (xy.1 i) (xy.2 i - xy.1 i) ≤ thr} +
              1 / Real.sqrt (n : ℝ)
          ≤ (stdNormalCDF (thr / (Real.sqrt (2 * (n : ℝ)) * Real.sqrt (ρ / (1 + ρ)))) +
              1 / Real.sqrt (n : ℝ)) + 1 / Real.sqrt (n : ℝ) :=
            add_le_add_left hbe _
        _ = stdNormalCDF ((Real.sqrt (n : ℝ) * (R - awgnCapacity ρ) +
              Real.logb 2 (n : ℝ) / (2 * Real.sqrt (n : ℝ))) / Real.sqrt (awgnTotalVar ρ)) +
              2 / Real.sqrt (n : ℝ) := by
            rw [harg_eq]; ring

/-- **Lemma 3 (`\label{lemma_happy_CLT}`, `main.tex:670–676, 2578–2591`)**: Ensemble-average ML
decoding error probability of an i.i.d. `CN(0, ρ I_n)` random code of size `2 ^ m` (`R = m / n`)
over the unit-noise complex AWGN channel is bounded by `normalErrorBound (n : ℝ) R ρ`. -/
theorem avgRandomCodeErrProb_awgn_le_normalErrorBound {m n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m)}
    (hg : IsChannelMLDecoder (awgnChannelDensity n) g) :
    let R : ℝ := (m : ℝ) / (n : ℝ)
    avgRandomCodeErrProb (2 ^ m) (awgnInputMeasure n ρ) volume (awgnChannelDensity n) g ≤
      normalErrorBound (n : ℝ) R ρ := by
  intro R
  have hw := isChannelDensity_awgnChannelDensity n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [normalErrorBound_def]; split_ifs
    · exact avgRandomCodeErrProb_le_one (2 ^ m) (awgnInputMeasure 0 ρ) volume hw g
    · exfalso; simp at *
  · have hM : ((2 ^ m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans_eq ?_
      dsimp [R]
      rw [mul_div_cancel₀ _ hn_pos.ne', Real.rpow_natCast]
      push_cast; rfl
    rw [avgRandomCodeErrProb_def, one_div, inv_mul_le_iff₀ (by positivity)]
    refine (Finset.sum_le_sum fun b _ ↦ codeErr_awgn_le_normalErrorBound hρ hM hg b).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Per-message combined finite-blocklength AWGN error upper bound
(`\label{finitelengthupperbound}`, `main.tex:685`):
`≤ blockErrorBound (n : ℝ) R ρ = min E_nor E_exp`. -/
theorem codeErr_awgn_le_blockErrorBound {M n : ℕ} {R ρ : ℝ} (hρ : 0 ≤ ρ)
    (hM : ((M - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R))
    {g : (Fin M → Fin n → ℂ) → (Fin n → ℂ) → Fin M}
    (hg : IsChannelMLDecoder (awgnChannelDensity n) g) (b : Fin M) :
    (jointCodeOutMeasure M (awgnInputMeasure n ρ) volume (awgnChannelDensity n) b).real
      {cy | g cy.1 cy.2 ≠ b} ≤ blockErrorBound (n : ℝ) R ρ :=
  le_min (codeErr_awgn_le_normalErrorBound hρ hM hg b) (codeErr_awgn_le_expErrorBound hρ hM hg b)

/-- Combined finite-blocklength ensemble-average AWGN error upper bound
(`\label{finitelengthupperbound}`, `main.tex:685`): for any `m, n : ℕ` and `0 ≤ ρ` (`R = m / n`),
`avgRandomCodeErrProb (2 ^ m) (awgnInputMeasure n ρ) volume (awgnChannelDensity n) g ≤
blockErrorBound (n : ℝ) R ρ`. -/
theorem avgRandomCodeErrProb_awgn_le_blockErrorBound {m n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m)}
    (hg : IsChannelMLDecoder (awgnChannelDensity n) g) :
    let R : ℝ := (m : ℝ) / (n : ℝ)
    avgRandomCodeErrProb (2 ^ m) (awgnInputMeasure n ρ) volume (awgnChannelDensity n) g ≤
      blockErrorBound (n : ℝ) R ρ :=
  le_min (avgRandomCodeErrProb_awgn_le_normalErrorBound hρ hg)
    (avgRandomCodeErrProb_awgn_le_expErrorBound hρ hg)

end Papers.arxiv_2602_24225
