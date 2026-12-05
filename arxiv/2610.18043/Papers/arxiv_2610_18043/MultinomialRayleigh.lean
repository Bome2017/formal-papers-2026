module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, Frederik Fabricius-Bjerre,
   "How to Train Your Intercept: A Comparison of Intercept Update Strategies in Coordinate
   Descent", arXiv:2610.18043 (v1), https://arxiv.org/abs/2610.18043v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18043.Multinomial
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Multinomial Rare-Class Rayleigh Quotients, Intercept Inverse, and Absent Reference Class

Formalizes the rare-class Rayleigh-quotient eigenvalue bounds, constant-probability
Sherman–Morrison intercept Hessian inverse, empirical multinomial stationarity prevalence, absent
reference-class common-shift nonexistence of finite intercept minimizers, and concrete
non-degenerate intended-domain instantiations from Section 3.3.6 and Supplement S2 of Johan
Larsson and Frederik Fabricius-Bjerre, *"How to Train Your Intercept: A Comparison of Intercept
Update Strategies in Coordinate Descent"* (`arXiv:2610.18043v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2610_18043.freeClass_rayleighQuotient_multinomialInterceptHessian`,
  `Papers.arxiv_2610_18043.commonShift_rayleighQuotient_multinomialInterceptHessian`,
  `Papers.arxiv_2610_18043.eigenvaluesInc_zero_le_freeClass`,
  `Papers.arxiv_2610_18043.eigenvaluesInc_zero_le_refClass`,
  `Papers.arxiv_2610_18043.eigenvaluesInc_zero_curvatureRatioMatrix_le_refClass`: free-class and
  common-shift reference-class Rayleigh quotient identities, Jensen concavity upper bounds, and
  smallest-eigenvalue bounds for $H_{00}$ and $Q = L_0^{-1} H_{00}$.
- `Papers.arxiv_2610_18043.multinomialObsHessian_inv`,
  `Papers.arxiv_2610_18043.multinomialInterceptHessian_const_inv`: explicit Sherman–Morrison
  inverse $H_{00}^{-1} = \mathrm{diag}(\bar p)^{-1} + \bar p_K^{-1} \mathbf{1}_q \mathbf{1}_q^\top$
  for constant class probabilities.
- `Papers.arxiv_2610_18043.multinomialEmpiricalLoss`,
  `Papers.arxiv_2610_18043.meanFreeProb_eq_prevalence_of_stationary`,
  `Papers.arxiv_2610_18043.multinomialEmpiricalLoss_shift_lt_of_absent_refClass`,
  `Papers.arxiv_2610_18043.not_exists_isMinOn_multinomialEmpiricalLoss_of_absent_refClass`:
  intercept stationarity prevalence identity and strict decrease along positive common shifts
  $\beta_0 + \delta \mathbf{1}_q$ when the reference class is absent across all observations.
- `Papers.arxiv_2610_18043.exists_threeClass_multinomial_instantiation`,
  `Papers.arxiv_2610_18043.exists_threeClass_curvatureRatioMatrix_attenuation_instantiation`,
  `Papers.arxiv_2610_18043.exists_threeClass_inverse_and_absentRef_instantiation`,
  `Papers.arxiv_2610_18043.exists_binary_logistic_coupling_instantiation`: concrete
  non-degenerate $K = 3$ ($q = 2, n = 2$) multinomial and binary logistic GLM witnesses.

## Source correspondence

- `main.tex`, Section `sec-multinomial-main` (lines 1354–1370),
  Supplement `sec-s-multinomial` / `sec-vector-intercepts` Equations `eq-multinomial-free-rayleigh`
  (lines 2745–2749), `eq-multinomial-reference-rayleigh` (lines 2752–2756), and
  `eq-multinomial-intercept-inverse` (lines 2761–2765), empirical multinomial gradient and Hessian
  (lines 2989–2994), and Supplement `s2.2-full-imbalanceamplitude-sweep` absent reference-class
  analysis (lines 3057–3062) of `arXiv:2610.18043v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_18043

open scoped BigOperators Matrix ComplexOrder
open Real Set Finset

/-! ### Rare-class Rayleigh quotients, smallest eigenvalues, and constant-probability inverse -/

section RayleighAndInverse

variable {n q : ℕ}

/-- Observation-averaged free-class probability $\bar p_k = \frac{1}{n} \sum_{i=1}^n P_{ik}$. -/
noncomputable def meanFreeProb (P : Fin n → Fin q → ℝ) (k : Fin q) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, P i k

theorem meanFreeProb_def (P : Fin n → Fin q → ℝ) :
    meanFreeProb P = fun k ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, P i k :=
  (rfl)

@[simp]
theorem meanFreeProb_apply (P : Fin n → Fin q → ℝ) (k : Fin q) :
    meanFreeProb P k = (n : ℝ)⁻¹ * ∑ i : Fin n, P i k :=
  (rfl)

/-- Observation-averaged reference-class probability
$\bar p_K = \frac{1}{n} \sum_{i=1}^n \bigl(1 - \sum_{k=1}^q P_{ik}\bigr)$. -/
noncomputable def meanRefProb (P : Fin n → Fin q → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, obsRefProb (P i)

theorem meanRefProb_def :
    meanRefProb (n := n) (q := q) = fun P ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, obsRefProb (P i) :=
  (rfl)

@[simp]
theorem meanRefProb_apply (P : Fin n → Fin q → ℝ) :
    meanRefProb P = (n : ℝ)⁻¹ * ∑ i : Fin n, obsRefProb (P i) :=
  (rfl)

/-- On nonempty data ($n > 0$), $\bar p_K = 1 - \sum_{k=1}^q \bar p_k$. -/
theorem meanRefProb_eq_one_sub_sum (hn : 0 < n) (P : Fin n → Fin q → ℝ) :
    meanRefProb P = 1 - ∑ k : Fin q, meanFreeProb P k := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [meanRefProb_apply, obsRefProb_apply, meanFreeProb_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  field_simp [hnR]

private lemma average_mul_one_sub_le (hn : 0 < n) (a : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, a i * (1 - a i) ≤
      ((n : ℝ)⁻¹ * ∑ i : Fin n, a i) * (1 - (n : ℝ)⁻¹ * ∑ i : Fin n, a i) := by
  set μ : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, a i
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_a : ∑ i : Fin n, a i = (n : ℝ) * μ := by
    dsimp [μ]; field_simp [hnR]
  have hvar_nonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (a i - μ) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hdiff :
      μ * (1 - μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, a i * (1 - a i) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (a i - μ) ^ 2 := by
    have hexp1 : (∑ i : Fin n, (a i - μ) ^ 2) =
        (∑ i : Fin n, a i ^ 2) - 2 * μ * (∑ i : Fin n, a i) + (n : ℝ) * μ ^ 2 := by
      have hterm : ∀ i : Fin n, (a i - μ) ^ 2 = a i ^ 2 - 2 * μ * a i + μ ^ 2 := fun i ↦ by ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hexp2 : (∑ i : Fin n, a i * (1 - a i)) =
        (∑ i : Fin n, a i) - ∑ i : Fin n, a i ^ 2 := by
      have hterm : ∀ i : Fin n, a i * (1 - a i) = a i - a i ^ 2 := fun i ↦ by ring
      simp only [hterm, Finset.sum_sub_distrib]
    rw [hexp1, hexp2, hsum_a]
    field_simp [hnR]
    ring
  linarith

/-- Coordinate quadratic form identity
$e_k^\top H_{00} e_k = \frac{1}{n} \sum_{i=1}^n P_{ik}(1 - P_{ik})$ for free class $k$. -/
theorem freeClass_quadratic_multinomialInterceptHessian (P : Fin n → Fin q → ℝ) (k : Fin q) :
    Pi.single k (1 : ℝ) ⬝ᵥ (multinomialInterceptHessian P *ᵥ Pi.single k (1 : ℝ)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, P i k * (1 - P i k) := by
  have heval : Pi.single k (1 : ℝ) ⬝ᵥ (multinomialInterceptHessian P *ᵥ Pi.single k (1 : ℝ)) =
      multinomialInterceptHessian P k k := by
    simp
  rw [heval, multinomialInterceptHessian_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ multinomialObsHessian_diag (P i) k

/-- Free-class Rayleigh quotient identity
$\mathrm{rayleighQuotient}(H_{00}, e_k) = \frac{1}{n} \sum_{i=1}^n P_{ik}(1 - P_{ik})$. -/
theorem freeClass_rayleighQuotient_multinomialInterceptHessian (P : Fin n → Fin q → ℝ)
    (k : Fin q) :
    Matrix.rayleighQuotient (multinomialInterceptHessian P) (Pi.single k (1 : ℝ)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, P i k * (1 - P i k) := by
  have hnorm : Pi.single k (1 : ℝ) ⬝ᵥ Pi.single k (1 : ℝ) = 1 := by simp
  rw [Matrix.rayleighQuotient_def, hnorm, div_one,
    freeClass_quadratic_multinomialInterceptHessian]

/-- Jensen concavity bound on the free-class Rayleigh quotient:
$e_k^\top H_{00} e_k = \frac{1}{n} \sum_{i=1}^n P_{ik}(1 - P_{ik}) \le \bar p_k (1 - \bar p_k)$. -/
theorem freeClass_rayleighQuotient_le (hn : 0 < n) (P : Fin n → Fin q → ℝ) (k : Fin q) :
    Matrix.rayleighQuotient (multinomialInterceptHessian P) (Pi.single k (1 : ℝ)) ≤
      meanFreeProb P k * (1 - meanFreeProb P k) := by
  rw [freeClass_rayleighQuotient_multinomialInterceptHessian, meanFreeProb_apply]
  exact average_mul_one_sub_le hn fun i ↦ P i k

/-- The smallest eigenvalue of `multinomialInterceptHessian P` is bounded above by
$\bar p_k (1 - \bar p_k)$ for every free class $k$. -/
theorem eigenvaluesInc_zero_le_freeClass (hn : 0 < n) (P : Fin n → Fin q → ℝ) (k : Fin q) :
    have : Nonempty (Fin q) := ⟨k⟩
    (isHermitian_multinomialInterceptHessian P).eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤
      meanFreeProb P k * (1 - meanFreeProb P k) := by
  let _ : Nonempty (Fin q) := ⟨k⟩
  have hne : Pi.single (M := fun _ : Fin q ↦ ℝ) k (1 : ℝ) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 k
    simp at h1
  exact ((isHermitian_multinomialInterceptHessian P).eigenvaluesInc_zero_le_rayleighQuotient
    hne).trans (freeClass_rayleighQuotient_le hn P k)

/-- Unit common-shift vector $v = \mathbf{1}_q / \sqrt{q} \in \mathbb{R}^q$ shifting all free-class
log-odds uniformly relative to the reference class. -/
noncomputable def commonShiftUnitVec (q : ℕ) : Fin q → ℝ :=
  fun _ ↦ 1 / Real.sqrt q

theorem commonShiftUnitVec_def (q : ℕ) :
    commonShiftUnitVec q = fun _ ↦ 1 / Real.sqrt q :=
  (rfl)

@[simp]
theorem commonShiftUnitVec_apply (q : ℕ) (k : Fin q) :
    commonShiftUnitVec q k = 1 / Real.sqrt q :=
  (rfl)

/-- For $q > 0$, `commonShiftUnitVec q` has unit Euclidean norm ($v^\top v = 1$). -/
theorem dotProduct_commonShiftUnitVec_self (hq : 0 < q) :
    commonShiftUnitVec q ⬝ᵥ commonShiftUnitVec q = 1 := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  simp only [dotProduct, commonShiftUnitVec_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hsq : 1 / Real.sqrt q * (1 / Real.sqrt q) = (q : ℝ)⁻¹ := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hqR.le, one_div]
  rw [hsq, mul_inv_cancel₀ hqR.ne']

/-- For $q > 0$, `commonShiftUnitVec q` is nonzero. -/
theorem commonShiftUnitVec_ne_zero (hq : 0 < q) : commonShiftUnitVec q ≠ 0 := by
  intro h0
  have hdot := dotProduct_commonShiftUnitVec_self hq
  rw [h0, zero_dotProduct] at hdot
  norm_num at hdot

/-- Exact quadratic form identity along `commonShiftUnitVec q`:
$v^\top H_{00} v = \frac{1}{q n} \sum_{i=1}^n p_{iK}(1 - p_{iK})$ where
$p_{iK} = 1 - \sum_{k=1}^q P_{ik}$. -/
theorem commonShift_quadratic_multinomialInterceptHessian (hq : 0 < q)
    (P : Fin n → Fin q → ℝ) :
    commonShiftUnitVec q ⬝ᵥ (multinomialInterceptHessian P *ᵥ commonShiftUnitVec q) =
      ((q : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin n, obsRefProb (P i) * (1 - obsRefProb (P i)) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hobs : ∀ p : Fin q → ℝ,
      commonShiftUnitVec q ⬝ᵥ (multinomialObsHessian p *ᵥ commonShiftUnitVec q) =
        (q : ℝ)⁻¹ * (obsRefProb p * (1 - obsRefProb p)) := by
    intro p
    rw [dotProduct_multinomialObsHessian_mulVec]
    have h1 : (∑ k : Fin q, p k * (commonShiftUnitVec q k) ^ 2) =
        (q : ℝ)⁻¹ * ∑ k : Fin q, p k := by
      have hsq : (1 / Real.sqrt q) ^ 2 = (q : ℝ)⁻¹ := by
        rw [div_pow, one_pow, Real.sq_sqrt hqR.le, one_div]
      simp only [commonShiftUnitVec_apply, hsq, ← Finset.sum_mul, mul_comm]
    have h2 : (∑ k : Fin q, p k * commonShiftUnitVec q k) ^ 2 =
        (q : ℝ)⁻¹ * (∑ k : Fin q, p k) ^ 2 := by
      simp only [commonShiftUnitVec_apply, one_div, ← Finset.sum_mul, mul_pow, inv_pow,
        Real.sq_sqrt hqR.le]
      ring
    rw [h1, h2, obsRefProb_apply]
    ring
  rw [multinomialInterceptHessian_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.sum_mulVec, dotProduct_sum]
  simp only [hobs, ← Finset.mul_sum]
  ring

/-- Reference-class Rayleigh quotient identity along `commonShiftUnitVec q`:
$\mathrm{rayleighQuotient}(H_{00}, \mathbf{1}_q / \sqrt{q}) =
\frac{1}{q n} \sum_{i=1}^n p_{iK}(1 - p_{iK})$. -/
theorem commonShift_rayleighQuotient_multinomialInterceptHessian (hq : 0 < q)
    (P : Fin n → Fin q → ℝ) :
    Matrix.rayleighQuotient (multinomialInterceptHessian P) (commonShiftUnitVec q) =
      ((q : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin n, obsRefProb (P i) * (1 - obsRefProb (P i)) := by
  rw [Matrix.rayleighQuotient_def, dotProduct_commonShiftUnitVec_self hq, div_one,
    commonShift_quadratic_multinomialInterceptHessian hq]

/-- Jensen concavity upper bound on the reference-class common-shift Rayleigh quotient:
$v^\top H_{00} v \le \bar p_K (1 - \bar p_K) / q$. -/
theorem commonShift_rayleighQuotient_le (hq : 0 < q) (hn : 0 < n) (P : Fin n → Fin q → ℝ) :
    Matrix.rayleighQuotient (multinomialInterceptHessian P) (commonShiftUnitVec q) ≤
      meanRefProb P * (1 - meanRefProb P) / q := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [commonShift_rayleighQuotient_multinomialInterceptHessian hq, meanRefProb_apply, mul_inv_rev]
  have hjensen := average_mul_one_sub_le hn fun i ↦ obsRefProb (P i)
  have hmul := mul_le_mul_of_nonneg_right hjensen (inv_nonneg.mpr hqR.le)
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hmul

/-- The smallest eigenvalue of `multinomialInterceptHessian P` is bounded above by
$\bar p_K (1 - \bar p_K) / q$. -/
theorem eigenvaluesInc_zero_le_refClass (hq : 0 < q) (hn : 0 < n) (P : Fin n → Fin q → ℝ) :
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    (isHermitian_multinomialInterceptHessian P).eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤
      meanRefProb P * (1 - meanRefProb P) / q := by
  let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  exact ((isHermitian_multinomialInterceptHessian P).eigenvaluesInc_zero_le_rayleighQuotient
    (commonShiftUnitVec_ne_zero hq)).trans (commonShift_rayleighQuotient_le hq hn P)

/-- Dividing by any positive majorant $L_0 > 0$ bounds the smallest eigenvalue of
$Q = L_0^{-1} H_{00}$ by $\bar p_K (1 - \bar p_K) / (q L_0)$ (in particular
$2 \bar p_K (1 - \bar p_K) / q$ for the Böhning bound $L_0 = 1/2$). -/
theorem eigenvaluesInc_zero_curvatureRatioMatrix_le_refClass (hq : 0 < q) (hn : 0 < n)
    {L0 : ℝ} (hL0 : 0 < L0) (P : Fin n → Fin q → ℝ) :
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    have hQ : (curvatureRatioMatrix L0 (multinomialInterceptHessian P)).IsHermitian :=
      isHermitian_curvatureRatioMatrix L0 (isHermitian_multinomialInterceptHessian P)
    hQ.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤
      (meanRefProb P * (1 - meanRefProb P) / q) / L0 := by
  let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  set hQ : (curvatureRatioMatrix L0 (multinomialInterceptHessian P)).IsHermitian :=
    isHermitian_curvatureRatioMatrix L0 (isHermitian_multinomialInterceptHessian P)
  have hray : Matrix.rayleighQuotient (curvatureRatioMatrix L0 (multinomialInterceptHessian P))
      (commonShiftUnitVec q) =
      Matrix.rayleighQuotient (multinomialInterceptHessian P) (commonShiftUnitVec q) / L0 := by
    rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def, curvatureRatioMatrix_def,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
  refine (hQ.eigenvaluesInc_zero_le_rayleighQuotient (commonShiftUnitVec_ne_zero hq)).trans ?_
  rw [hray]
  exact div_le_div_of_nonneg_right (commonShift_rayleighQuotient_le hq hn P) hL0.le

/-- When observations share a common class-probability vector $\bar p$ ($n > 0$), the empirical
intercept Hessian reduces to $\mathrm{diag}(\bar p) - \bar p \bar p^\top$. -/
theorem multinomialInterceptHessian_const (hn : 0 < n) (pBar : Fin q → ℝ) :
    multinomialInterceptHessian (fun _ : Fin n ↦ pBar) =
      Matrix.diagonal pBar - Matrix.vecMulVec pBar pBar := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext k l
  simp only [multinomialInterceptHessian_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← multinomialObsHessian_def]
  field_simp [hnR]

/-- Sherman–Morrison explicit inverse of $\mathrm{diag}(\bar p) - \bar p \bar p^\top$ when
$\bar p_k > 0$ for all $k$ and $\bar p_K = 1 - \sum_{k=1}^q \bar p_k > 0$:
$(\mathrm{diag}(\bar p) - \bar p \bar p^\top)^{-1} =
\mathrm{diag}(\bar p_1^{-1}, \dots, \bar p_q^{-1})
+ \bar p_K^{-1} \mathbf{1}_q \mathbf{1}_q^\top$. -/
theorem multinomialObsHessian_inv {pBar : Fin q → ℝ} (hp : ∀ k : Fin q, 0 < pBar k)
    (hpRef : 0 < obsRefProb pBar) :
    (Matrix.diagonal pBar - Matrix.vecMulVec pBar pBar)⁻¹ =
      Matrix.diagonal (fun k ↦ (pBar k)⁻¹) +
        (obsRefProb pBar)⁻¹ • Matrix.of (fun _ _ : Fin q ↦ (1 : ℝ)) := by
  have hD : IsUnit (Matrix.diagonal pBar) := (Matrix.PosDef.diagonal hp).isUnit
  have hDinv : (Matrix.diagonal pBar)⁻¹ = Matrix.diagonal (fun k ↦ (pBar k)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext k; exact mul_inv_cancel₀ (hp k).ne'
  have hmv : (Matrix.diagonal pBar)⁻¹ *ᵥ pBar = fun _ ↦ 1 := by
    rw [hDinv]; ext k; simp [Matrix.mulVec_diagonal, (hp k).ne']
  have hvm : pBar ᵥ* (Matrix.diagonal pBar)⁻¹ = fun _ ↦ 1 := by
    rw [hDinv]; ext k; simp [Matrix.vecMul_diagonal, (hp k).ne']
  have hdot : pBar ⬝ᵥ ((Matrix.diagonal pBar)⁻¹ *ᵥ pBar) = ∑ k : Fin q, pBar k := by
    rw [hmv]; simp [dotProduct]
  have hcap : 1 + (-1 : ℝ) * (pBar ⬝ᵥ ((Matrix.diagonal pBar)⁻¹ *ᵥ pBar)) = obsRefProb pBar := by
    rw [hdot, obsRefProb_apply]
    ring
  have hd : 1 + (-1 : ℝ) * (pBar ⬝ᵥ ((Matrix.diagonal pBar)⁻¹ *ᵥ pBar)) ≠ 0 := by
    rw [hcap]; exact hpRef.ne'
  have hsub : Matrix.diagonal pBar - Matrix.vecMulVec pBar pBar =
      Matrix.diagonal pBar + (-1 : ℝ) • Matrix.vecMulVec pBar pBar := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [hsub, Matrix.sherman_morrison_inv_add_smul_vecMulVec hD (-1 : ℝ) hd, hcap, hmv, hvm, hDinv]
  ext k l
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  ring

/-- Constant-probability empirical intercept Hessian inverse: when $P_i = \bar p$ for all
observations ($n > 0$) with $\bar p_k > 0$ and $\bar p_K > 0$,
$H_{00}^{-1} = \mathrm{diag}(\bar p)^{-1} + \bar p_K^{-1} \mathbf{1}_q \mathbf{1}_q^\top$. -/
theorem multinomialInterceptHessian_const_inv (hn : 0 < n) {pBar : Fin q → ℝ}
    (hp : ∀ k : Fin q, 0 < pBar k) (hpRef : 0 < obsRefProb pBar) :
    (multinomialInterceptHessian (fun _ : Fin n ↦ pBar))⁻¹ =
      Matrix.diagonal (fun k ↦ (pBar k)⁻¹) +
        (obsRefProb pBar)⁻¹ • Matrix.of (fun _ _ : Fin q ↦ (1 : ℝ)) := by
  rw [multinomialInterceptHessian_const hn, multinomialObsHessian_inv hp hpRef]

end RayleighAndInverse

/-! ### Empirical multinomial model, stationarity prevalence, and absent reference-class shift -/

section EmpiricalMultinomialAndAbsentRefClass

variable {n p q : ℕ}

/-- Linear predictor $\eta_{ik} = \sum_{j=1}^p X_{ij} B_{jk} + \beta_{0k}$ for observation $i$ and
free class $k$ in a reference-class multinomial GLM. -/
def multinomialLinPred (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : Fin q → ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) (i : Fin n) (k : Fin q) : ℝ :=
  (∑ j : Fin p, X i j * B j k) + β₀ k

theorem multinomialLinPred_def (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : Fin q → ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) :
    multinomialLinPred X β₀ B = fun i k ↦ (∑ j : Fin p, X i j * B j k) + β₀ k :=
  (rfl)

@[simp]
theorem multinomialLinPred_apply (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : Fin q → ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) (i : Fin n) (k : Fin q) :
    multinomialLinPred X β₀ B i k = (∑ j : Fin p, X i j * B j k) + β₀ k :=
  (rfl)

/-- Observation-averaged reference-class multinomial loss
$F(\beta_0, B) = \frac{1}{n} \sum_{i=1}^n f(\eta_i; y_i)$. -/
noncomputable def multinomialEmpiricalLoss (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Fin n → Fin q → ℝ) (β₀ : Fin q → ℝ) (B : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, multinomialLoss (multinomialLinPred X β₀ B i) (Y i)

theorem multinomialEmpiricalLoss_def (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Fin n → Fin q → ℝ) :
    multinomialEmpiricalLoss X Y =
      fun β₀ B ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, multinomialLoss (multinomialLinPred X β₀ B i) (Y i) :=
  (rfl)

@[simp]
theorem multinomialEmpiricalLoss_apply (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Fin n → Fin q → ℝ) (β₀ : Fin q → ℝ) (B : Matrix (Fin p) (Fin q) ℝ) :
    multinomialEmpiricalLoss X Y β₀ B =
      (n : ℝ)⁻¹ * ∑ i : Fin n, multinomialLoss (multinomialLinPred X β₀ B i) (Y i) :=
  (rfl)

/-- Composite penalized multinomial primal objective
$P(\beta_0, B) = F(\beta_0, B) + \sum_{j=1}^p \sum_{k=1}^q g_{jk}(B_{jk})$ with an unpenalized
intercept vector $\beta_0 \in \mathbb{R}^q$. -/
def multinomialPrimalObjective (F : (Fin q → ℝ) → Matrix (Fin p) (Fin q) ℝ → ℝ)
    (g : Fin p → Fin q → ℝ → ℝ) (β₀ : Fin q → ℝ) (B : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  F β₀ B + ∑ j : Fin p, ∑ k : Fin q, g j k (B j k)

theorem multinomialPrimalObjective_def (F : (Fin q → ℝ) → Matrix (Fin p) (Fin q) ℝ → ℝ)
    (g : Fin p → Fin q → ℝ → ℝ) :
    multinomialPrimalObjective F g =
      fun β₀ B ↦ F β₀ B + ∑ j : Fin p, ∑ k : Fin q, g j k (B j k) :=
  (rfl)

@[simp]
theorem multinomialPrimalObjective_apply (F : (Fin q → ℝ) → Matrix (Fin p) (Fin q) ℝ → ℝ)
    (g : Fin p → Fin q → ℝ → ℝ) (β₀ : Fin q → ℝ) (B : Matrix (Fin p) (Fin q) ℝ) :
    multinomialPrimalObjective F g β₀ B =
      F β₀ B + ∑ j : Fin p, ∑ k : Fin q, g j k (B j k) :=
  (rfl)

/-- Intercept gradient coordinate $\partial_{\beta_{0k}} F(\beta_0, B)$ of
`multinomialEmpiricalLoss` equals $\bar p_k - \frac{1}{n} \sum_{i=1}^n Y_{ik}$. -/
theorem deriv_multinomialEmpiricalLoss_intercept (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Fin n → Fin q → ℝ) (β₀ : Fin q → ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (k : Fin q) :
    deriv (fun t ↦ multinomialEmpiricalLoss X Y (Function.update β₀ k t) B) (β₀ k) =
      meanFreeProb (fun i ↦ multinomialProb (multinomialLinPred X β₀ B i)) k -
        (n : ℝ)⁻¹ * ∑ i : Fin n, Y i k := by
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t ↦ multinomialLoss (multinomialLinPred X (Function.update β₀ k t) B i) (Y i))
        (multinomialProb (multinomialLinPred X β₀ B i) k - Y i k) (β₀ k) := by
    intro i
    set s := ∑ j : Fin p, X i j * B j k
    have hlin : HasDerivAt (fun t : ℝ ↦ s + t) 1 (β₀ k) := by
      simpa using (hasDerivAt_id (β₀ k)).const_add s
    have hupd : ∀ t : ℝ, multinomialLinPred X (Function.update β₀ k t) B i =
        Function.update (multinomialLinPred X β₀ B i) k (s + t) := by
      intro t; ext l
      by_cases hlk : l = k
      · subst hlk; simp [s]
      · simp [hlk]
    have hbase := hasDerivAt_multinomialLoss_update (multinomialLinPred X β₀ B i) (Y i) k
    have hcomp := HasDerivAt.comp (β₀ k) (by simpa [s] using hbase) hlin
    have hcongr : (fun t ↦ multinomialLoss
        (multinomialLinPred X (Function.update β₀ k t) B i) (Y i)) =
        fun t ↦ multinomialLoss
          (Function.update (multinomialLinPred X β₀ B i) k (s + t)) (Y i) := by
      ext t; rw [hupd]
    rw [hcongr]
    simpa [Function.comp_def, mul_one] using hcomp
  have hsum : HasDerivAt
      (fun t ↦ ∑ i : Fin n,
        multinomialLoss (multinomialLinPred X (Function.update β₀ k t) B i) (Y i))
      (∑ i : Fin n, (multinomialProb (multinomialLinPred X β₀ B i) k - Y i k)) (β₀ k) :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  have heq : (fun t ↦ multinomialEmpiricalLoss X Y (Function.update β₀ k t) B) =
      fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        multinomialLoss (multinomialLinPred X (Function.update β₀ k t) B i) (Y i) := by
    ext t; rfl
  rw [heq, (hsum.const_mul (n : ℝ)⁻¹).deriv, Finset.sum_sub_distrib, mul_sub, meanFreeProb_apply]

/-- At intercept stationarity ($\partial_{\beta_{0k}} F(\beta_0, B) = 0$), the average fitted
probability $\bar p_k$ equals the empirical class-$k$ prevalence
$\frac{1}{n} \sum_{i=1}^n Y_{ik}$. -/
theorem meanFreeProb_eq_prevalence_of_stationary {X : Matrix (Fin n) (Fin p) ℝ}
    {Y : Fin n → Fin q → ℝ} {β₀ : Fin q → ℝ} {B : Matrix (Fin p) (Fin q) ℝ} {k : Fin q}
    (hstat : deriv (fun t ↦ multinomialEmpiricalLoss X Y (Function.update β₀ k t) B) (β₀ k) = 0) :
    meanFreeProb (fun i ↦ multinomialProb (multinomialLinPred X β₀ B i)) k =
      (n : ℝ)⁻¹ * ∑ i : Fin n, Y i k := by
  rw [deriv_multinomialEmpiricalLoss_intercept] at hstat
  linarith

/-- Second partial derivative $\partial_{\beta_{0l}} \partial_{\beta_{0k}} F(\beta_0, B)$ of
`multinomialEmpiricalLoss` equals entry $(k, l)$ of `multinomialInterceptHessian`. -/
theorem deriv_deriv_multinomialEmpiricalLoss_intercept (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Fin n → Fin q → ℝ) (β₀ : Fin q → ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (k l : Fin q) :
    deriv (fun s ↦ deriv
        (fun t ↦ multinomialEmpiricalLoss X Y (Function.update (Function.update β₀ l s) k t) B)
        (Function.update β₀ l s k)) (β₀ l) =
      multinomialInterceptHessian (fun i ↦ multinomialProb (multinomialLinPred X β₀ B i)) k l := by
  have hinner : (fun s ↦ deriv
      (fun t ↦ multinomialEmpiricalLoss X Y (Function.update (Function.update β₀ l s) k t) B)
      (Function.update β₀ l s k)) =
      fun s ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        multinomialProb (multinomialLinPred X (Function.update β₀ l s) B i) k -
          (n : ℝ)⁻¹ * ∑ i : Fin n, Y i k := by
    ext s
    rw [deriv_multinomialEmpiricalLoss_intercept, meanFreeProb_apply]
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun s ↦ multinomialProb (multinomialLinPred X (Function.update β₀ l s) B i) k)
        (multinomialObsHessian (multinomialProb (multinomialLinPred X β₀ B i)) k l) (β₀ l) := by
    intro i
    set r := ∑ j : Fin p, X i j * B j l
    have hlin : HasDerivAt (fun s : ℝ ↦ r + s) 1 (β₀ l) := by
      simpa using (hasDerivAt_id (β₀ l)).const_add r
    have hupd : ∀ s : ℝ, multinomialLinPred X (Function.update β₀ l s) B i =
        Function.update (multinomialLinPred X β₀ B i) l (r + s) := by
      intro s; ext m
      by_cases hml : m = l
      · subst hml; simp [r]
      · simp [hml]
    have hbase := hasDerivAt_multinomialProb_update (multinomialLinPred X β₀ B i) k l
    have hcomp := HasDerivAt.comp (β₀ l) (by simpa [r] using hbase) hlin
    have hcongr : (fun s ↦ multinomialProb (multinomialLinPred X (Function.update β₀ l s) B i) k) =
        fun s ↦ multinomialProb (Function.update (multinomialLinPred X β₀ B i) l (r + s)) k := by
      ext s; rw [hupd]
    rw [hcongr, multinomialObsHessian_apply]
    simpa [Function.comp_def, mul_one] using hcomp
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : Fin n, multinomialProb (multinomialLinPred X (Function.update β₀ l s) B i) k)
      (∑ i : Fin n, multinomialObsHessian (multinomialProb (multinomialLinPred X β₀ B i)) k l)
      (β₀ l) :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  rw [hinner, multinomialInterceptHessian_apply]
  exact ((hsum.const_mul (n : ℝ)⁻¹).sub_const ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i k)).deriv

/-- Per-observation absent reference-class strict decrease: when $\sum_{k=1}^q y_k = 1$, increasing
all free-class predictors together by $\delta > 0$ strictly decreases `multinomialLoss`. -/
theorem multinomialLoss_add_const_lt_of_sum_eq_one {η y : Fin q → ℝ}
    (hy : ∑ k : Fin q, y k = 1) {δ : ℝ} (hδ : 0 < δ) :
    multinomialLoss (fun k ↦ η k + δ) y < multinomialLoss η y := by
  have hexp_sum : (∑ j : Fin q, Real.exp (η j + δ)) = Real.exp δ * ∑ j : Fin q, Real.exp (η j) := by
    simp only [Real.exp_add, mul_comm _ (Real.exp δ), ← Finset.mul_sum]
  have hmul_sum : (∑ k : Fin q, y k * (η k + δ)) = (∑ k : Fin q, y k * η k) + δ := by
    calc
      ∑ k : Fin q, y k * (η k + δ)
          = (∑ k : Fin q, y k * η k) + (∑ k : Fin q, y k) * δ := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ k : Fin q, y k * η k) + δ := by rw [hy, one_mul]
  have hsum_nonneg : 0 ≤ ∑ j : Fin q, Real.exp (η j) :=
    Finset.sum_nonneg fun j _ ↦ (Real.exp_pos (η j)).le
  have hpos3 : 0 < Real.exp (-δ) + ∑ j : Fin q, Real.exp (η j) := by
    linarith [Real.exp_pos (-δ)]
  have hlog_id : Real.log (1 + Real.exp δ * ∑ j : Fin q, Real.exp (η j)) - δ =
      Real.log (Real.exp (-δ) + ∑ j : Fin q, Real.exp (η j)) := by
    refine sub_eq_iff_eq_add.mpr ?_
    have hprod : (Real.exp (-δ) + ∑ j : Fin q, Real.exp (η j)) * Real.exp δ =
        1 + Real.exp δ * ∑ j : Fin q, Real.exp (η j) := by
      calc
        (Real.exp (-δ) + ∑ j : Fin q, Real.exp (η j)) * Real.exp δ
            = Real.exp (-δ) * Real.exp δ + Real.exp δ * ∑ j : Fin q, Real.exp (η j) := by ring
        _ = 1 + Real.exp δ * ∑ j : Fin q, Real.exp (η j) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      Real.log (1 + Real.exp δ * ∑ j : Fin q, Real.exp (η j))
          = Real.log ((Real.exp (-δ) + ∑ j : Fin q, Real.exp (η j)) * Real.exp δ) := by
            rw [hprod]
      _ = Real.log (Real.exp (-δ) + ∑ j : Fin q, Real.exp (η j)) + Real.log (Real.exp δ) :=
            Real.log_mul hpos3.ne' (Real.exp_pos δ).ne'
      _ = Real.log (Real.exp (-δ) + ∑ j : Fin q, Real.exp (η j)) + δ := by
            rw [Real.log_exp]
  have hexp_lt : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
  have hlog_lt : Real.log (Real.exp (-δ) + ∑ j : Fin q, Real.exp (η j)) <
      Real.log (1 + ∑ j : Fin q, Real.exp (η j)) :=
    Real.log_lt_log hpos3 (by linarith)
  rw [multinomialLoss_apply, multinomialLoss_apply, hexp_sum, hmul_sum]
  linarith

/-- When the reference class is absent across all $n > 0$ observations ($\sum_{k=1}^q Y_{ik} = 1$
for every $i$), increasing all free-class intercepts together via $\beta_0 + \delta \mathbf{1}_q$
($\delta > 0$) strictly decreases `multinomialEmpiricalLoss` at every finite iterate
$(\beta_0, B)$. -/
theorem multinomialEmpiricalLoss_shift_lt_of_absent_refClass (hn : 0 < n)
    {X : Matrix (Fin n) (Fin p) ℝ} {Y : Fin n → Fin q → ℝ}
    (hY : ∀ i : Fin n, ∑ k : Fin q, Y i k = 1) (β₀ : Fin q → ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    multinomialEmpiricalLoss X Y (β₀ + δ • fun _ : Fin q ↦ (1 : ℝ)) B <
      multinomialEmpiricalLoss X Y β₀ B := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hpos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  rw [multinomialEmpiricalLoss_apply, multinomialEmpiricalLoss_apply]
  refine mul_lt_mul_of_pos_left ?_ hpos
  refine Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ ?_
  have hshift : multinomialLinPred X (β₀ + δ • fun _ : Fin q ↦ (1 : ℝ)) B i =
      fun k ↦ multinomialLinPred X β₀ B i k + δ := by
    ext k
    simp [multinomialLinPred_apply, add_assoc]
  rw [hshift]
  exact multinomialLoss_add_const_lt_of_sum_eq_one (hY i) hδ

/-- Shifting all free-class intercepts together leaves the slope penalty unchanged and strictly
decreases `multinomialPrimalObjective` whenever the reference class is absent
($n > 0$, $\delta > 0$). -/
theorem multinomialPrimalObjective_shift_lt_of_absent_refClass (hn : 0 < n)
    {X : Matrix (Fin n) (Fin p) ℝ} {Y : Fin n → Fin q → ℝ}
    (hY : ∀ i : Fin n, ∑ k : Fin q, Y i k = 1) (g : Fin p → Fin q → ℝ → ℝ)
    (β₀ : Fin q → ℝ) (B : Matrix (Fin p) (Fin q) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    multinomialPrimalObjective (multinomialEmpiricalLoss X Y) g
        (β₀ + δ • fun _ : Fin q ↦ (1 : ℝ)) B <
      multinomialPrimalObjective (multinomialEmpiricalLoss X Y) g β₀ B := by
  rw [multinomialPrimalObjective_apply, multinomialPrimalObjective_apply]
  have hlt := multinomialEmpiricalLoss_shift_lt_of_absent_refClass (X := X) hn hY β₀ B hδ
  linarith

/-- When the reference class is absent across all $n > 0$ observations, no finite intercept vector
$\beta_0^\star \in \mathbb{R}^q$ minimizes $\beta_0 \mapsto F(\beta_0, B)$ (or the composite primal
objective) at any slope matrix $B$. -/
theorem not_exists_isMinOn_multinomialEmpiricalLoss_of_absent_refClass (hn : 0 < n)
    {X : Matrix (Fin n) (Fin p) ℝ} {Y : Fin n → Fin q → ℝ}
    (hY : ∀ i : Fin n, ∑ k : Fin q, Y i k = 1) (B : Matrix (Fin p) (Fin q) ℝ) :
    ¬ ∃ β₀Star : Fin q → ℝ,
      IsMinOn (fun β₀ ↦ multinomialEmpiricalLoss X Y β₀ B) Set.univ β₀Star := by
  rintro ⟨β₀Star, hmin⟩
  have hle : multinomialEmpiricalLoss X Y β₀Star B ≤
      multinomialEmpiricalLoss X Y (β₀Star + (1 : ℝ) • fun _ : Fin q ↦ (1 : ℝ)) B :=
    hmin (Set.mem_univ _)
  have hlt := multinomialEmpiricalLoss_shift_lt_of_absent_refClass (X := X) hn hY β₀Star B one_pos
  linarith

end EmpiricalMultinomialAndAbsentRefClass

/-! ### Concrete non-degenerate intended-domain instantiations -/

section ConcreteInstantiations

/-- Concrete non-degenerate three-class ($K = 3, q = 2$), two-observation ($n = 2$), one-feature
($p = 1$) multinomial logistic regression model whose softmax probability matrix $P$ has strictly
distinct observation rows $P_0 = (1/2, 1/4)$ and $P_1 = (1/3, 1/3)$, jointly satisfying positive
definiteness of $H_{00}$, the Böhning majorant $H_{00} \preceq \frac{1}{2} I_2$, strict Jensen
gaps in both the free-class and reference-class Rayleigh quotients, and smallest-eigenvalue
bounds. -/
theorem exists_threeClass_multinomial_instantiation :
    ∃ (X : Matrix (Fin 2) (Fin 1) ℝ) (β₀ : Fin 2 → ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ),
      let P : Fin 2 → Fin 2 → ℝ := fun i ↦ multinomialProb (multinomialLinPred X β₀ B i)
      P 0 ≠ P 1 ∧
      (multinomialInterceptHessian P).PosDef ∧
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - multinomialInterceptHessian P).PosSemidef ∧
      Matrix.rayleighQuotient (multinomialInterceptHessian P) (Pi.single 0 (1 : ℝ)) <
        meanFreeProb P 0 * (1 - meanFreeProb P 0) ∧
      Matrix.rayleighQuotient (multinomialInterceptHessian P) (commonShiftUnitVec 2) <
        meanRefProb P * (1 - meanRefProb P) / 2 ∧
      (isHermitian_multinomialInterceptHessian P).eigenvaluesInc ⟨0, by decide⟩ ≤
        meanRefProb P * (1 - meanRefProb P) / 2 := by
  let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let β₀ : Fin 2 → ℝ := fun _ ↦ 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ k ↦ if k = 0 then Real.log 2 else 0
  refine ⟨X, β₀, B, ?_⟩
  let P : Fin 2 → Fin 2 → ℝ := fun i ↦ multinomialProb (multinomialLinPred X β₀ B i)
  have hlin00 : multinomialLinPred X β₀ B 0 0 = Real.log 2 := by simp [X, β₀, B]
  have hlin01 : multinomialLinPred X β₀ B 0 1 = 0 := by simp [X, β₀, B]
  have hlin10 : multinomialLinPred X β₀ B 1 0 = 0 := by simp [X, β₀, B]
  have hlin11 : multinomialLinPred X β₀ B 1 1 = 0 := by simp [X, β₀, B]
  have hP00 : P 0 0 = 1 / 2 := by
    simp only [P, multinomialProb_apply, Fin.sum_univ_two, hlin00, hlin01,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_zero]; norm_num
  have hP01 : P 0 1 = 1 / 4 := by
    simp only [P, multinomialProb_apply, Fin.sum_univ_two, hlin00, hlin01,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_zero]; norm_num
  have hP10 : P 1 0 = 1 / 3 := by
    simp only [P, multinomialProb_apply, Fin.sum_univ_two, hlin10, hlin11, Real.exp_zero]; norm_num
  have hP11 : P 1 1 = 1 / 3 := by
    simp only [P, multinomialProb_apply, Fin.sum_univ_two, hlin10, hlin11, Real.exp_zero]; norm_num
  have hne : P 0 ≠ P 1 := fun heq ↦ by
    have h0 := congrFun heq 0; rw [hP00, hP10] at h0; norm_num at h0
  have hpd : (multinomialInterceptHessian P).PosDef :=
    posDef_multinomialInterceptHessian (by decide) (fun _ k ↦ multinomialProb_pos _ k)
      (fun _ ↦ sum_multinomialProb_lt_one _)
  have hmaj :
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - multinomialInterceptHessian P).PosSemidef :=
    posSemidef_half_one_sub_multinomialInterceptHessian
      (fun _ k ↦ (multinomialProb_pos _ k).le) (fun _ ↦ (sum_multinomialProb_lt_one _).le)
  have hfree_lt :
      Matrix.rayleighQuotient (multinomialInterceptHessian P) (Pi.single 0 (1 : ℝ)) <
        meanFreeProb P 0 * (1 - meanFreeProb P 0) := by
    rw [freeClass_rayleighQuotient_multinomialInterceptHessian, meanFreeProb_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, hP00, hP10]; norm_num
  have href_lt :
      Matrix.rayleighQuotient (multinomialInterceptHessian P) (commonShiftUnitVec 2) <
        meanRefProb P * (1 - meanRefProb P) / 2 := by
    rw [commonShift_rayleighQuotient_multinomialInterceptHessian (by decide), meanRefProb_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, obsRefProb_apply, obsRefProb_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, hP00, hP01, hP10, hP11]; norm_num
  exact ⟨hne, hpd, hmaj, hfree_lt, href_lt,
    eigenvaluesInc_zero_le_refClass (by decide) (by decide) P⟩

/-- Concrete three-class ($K = 3, q = 2, n = 2, p = 1$) multinomial instantiation verifying that
under the Böhning majorant $L_0 = 1/2$, every ascending eigenvalue of
$Q = (1/2)^{-1} H_{00}$ lies in $[0, 1]$, its smallest eigenvalue is strictly positive, and the
eigenmode attenuation bound
$\lambda_{\min}(Q) \le \bar p_3 (1 - \bar p_3) < 1/4$ holds strictly inside $(0, 1)$. -/
theorem exists_threeClass_curvatureRatioMatrix_attenuation_instantiation :
    ∃ (X : Matrix (Fin 2) (Fin 1) ℝ) (β₀ : Fin 2 → ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ),
      let P : Fin 2 → Fin 2 → ℝ := fun i ↦ multinomialProb (multinomialLinPred X β₀ B i)
      P 0 ≠ P 1 ∧
      (∀ i : Fin (Fintype.card (Fin 2)),
        (isHermitian_curvatureRatioMatrix (1 / 2)
          (isHermitian_multinomialInterceptHessian P)).eigenvaluesInc i ∈ Set.Icc 0 1) ∧
      0 < (isHermitian_curvatureRatioMatrix (1 / 2)
          (isHermitian_multinomialInterceptHessian P)).eigenvaluesInc ⟨0, by decide⟩ ∧
      (isHermitian_curvatureRatioMatrix (1 / 2)
          (isHermitian_multinomialInterceptHessian P)).eigenvaluesInc ⟨0, by decide⟩ ≤
        meanRefProb P * (1 - meanRefProb P) ∧
      meanRefProb P * (1 - meanRefProb P) < 1 / 4 := by
  let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let β₀ : Fin 2 → ℝ := fun _ ↦ 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ k ↦ if k = 0 then Real.log 2 else 0
  refine ⟨X, β₀, B, ?_⟩
  let P : Fin 2 → Fin 2 → ℝ := fun i ↦ multinomialProb (multinomialLinPred X β₀ B i)
  have hlin00 : multinomialLinPred X β₀ B 0 0 = Real.log 2 := by simp [X, β₀, B]
  have hlin01 : multinomialLinPred X β₀ B 0 1 = 0 := by simp [X, β₀, B]
  have hlin10 : multinomialLinPred X β₀ B 1 0 = 0 := by simp [X, β₀, B]
  have hlin11 : multinomialLinPred X β₀ B 1 1 = 0 := by simp [X, β₀, B]
  have hP00 : P 0 0 = 1 / 2 := by
    simp only [P, multinomialProb_apply, Fin.sum_univ_two, hlin00, hlin01,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_zero]; norm_num
  have hP01 : P 0 1 = 1 / 4 := by
    simp only [P, multinomialProb_apply, Fin.sum_univ_two, hlin00, hlin01,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_zero]; norm_num
  have hP10 : P 1 0 = 1 / 3 := by
    simp only [P, multinomialProb_apply, Fin.sum_univ_two, hlin10, hlin11, Real.exp_zero]; norm_num
  have hP11 : P 1 1 = 1 / 3 := by
    simp only [P, multinomialProb_apply, Fin.sum_univ_two, hlin10, hlin11, Real.exp_zero]; norm_num
  have hne : P 0 ≠ P 1 := fun heq ↦ by
    have h0 := congrFun heq 0; rw [hP00, hP10] at h0; norm_num at h0
  have hpd : (multinomialInterceptHessian P).PosDef :=
    posDef_multinomialInterceptHessian (by decide) (fun _ k ↦ multinomialProb_pos _ k)
      (fun _ ↦ sum_multinomialProb_lt_one _)
  have hmaj :
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - multinomialInterceptHessian P).PosSemidef :=
    posSemidef_half_one_sub_multinomialInterceptHessian
      (fun _ k ↦ (multinomialProb_pos _ k).le) (fun _ ↦ (sum_multinomialProb_lt_one _).le)
  have hmem : ∀ i : Fin (Fintype.card (Fin 2)),
      (isHermitian_curvatureRatioMatrix (1 / 2)
        (isHermitian_multinomialInterceptHessian P)).eigenvaluesInc i ∈ Set.Icc 0 1 :=
    fun i ↦ (eigenvaluesInc_curvatureRatioMatrix_mem_Icc hpd.posSemidef hmaj (by norm_num) i).2.2
  have hpos : 0 < (isHermitian_curvatureRatioMatrix (1 / 2)
      (isHermitian_multinomialInterceptHessian P)).eigenvaluesInc ⟨0, by decide⟩ := by
    rw [eigenvaluesInc_curvatureRatioMatrix (isHermitian_multinomialInterceptHessian P)
      (by norm_num) ⟨0, by decide⟩, Matrix.IsHermitian.eigenvaluesInc_def]
    let i0 : Fin (Fintype.card (Fin 2)) := (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2))).rev
    let r : Fin 2 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))) i0
    have heq : (isHermitian_multinomialInterceptHessian P).eigenvalues₀ i0 =
        hpd.isHermitian.eigenvalues r :=
      ((isHermitian_multinomialInterceptHessian P).eigenvalues_apply_equivOfCardEq i0).symm
    rw [heq]
    exact div_pos (hpd.eigenvalues_pos r) (by norm_num)
  have hbound : (isHermitian_curvatureRatioMatrix (1 / 2)
      (isHermitian_multinomialInterceptHessian P)).eigenvaluesInc ⟨0, by decide⟩ ≤
      meanRefProb P * (1 - meanRefProb P) := by
    have hraw := eigenvaluesInc_zero_curvatureRatioMatrix_le_refClass (q := 2) (n := 2)
      (by decide) (by decide) (L0 := 1 / 2) (by norm_num) P
    change (isHermitian_curvatureRatioMatrix (1 / 2)
        (isHermitian_multinomialInterceptHessian P)).eigenvaluesInc ⟨0, by decide⟩ ≤
      (meanRefProb P * (1 - meanRefProb P) / (2 : ℕ)) / (1 / 2) at hraw
    push_cast at hraw
    linarith
  have href_lt : meanRefProb P * (1 - meanRefProb P) < 1 / 4 := by
    rw [meanRefProb_apply, Fin.sum_univ_two, obsRefProb_apply, obsRefProb_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, hP00, hP01, hP10, hP11]
    norm_num
  exact ⟨hne, hmem, hpos, hbound, href_lt⟩

/-- Concrete non-degenerate constant-probability three-class ($K = 3, q = 2, n = 2$) instantiation
with $\bar p = (1/2, 1/3)$ and $\bar p_3 = 1/6$, verifying joint satisfiability of positive
definiteness and the explicit Sherman–Morrison inverse formula, together with an absent
reference-class response matrix $Y$ admitting no finite intercept minimizer. -/
theorem exists_threeClass_inverse_and_absentRef_instantiation :
    ∃ (pBar : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 1) ℝ) (Y : Fin 2 → Fin 2 → ℝ)
      (B : Matrix (Fin 1) (Fin 2) ℝ),
      pBar 0 ≠ pBar 1 ∧
      (multinomialInterceptHessian (fun _ : Fin 2 ↦ pBar)).PosDef ∧
      (multinomialInterceptHessian (fun _ : Fin 2 ↦ pBar))⁻¹ =
        Matrix.diagonal (fun k ↦ (pBar k)⁻¹) +
          (obsRefProb pBar)⁻¹ • Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ)) ∧
      (∀ i : Fin 2, ∀ k : Fin 2, 0 ≤ Y i k) ∧
      ¬ ∃ β₀Star : Fin 2 → ℝ,
        IsMinOn (fun β₀ ↦ multinomialEmpiricalLoss X Y β₀ B) Set.univ β₀Star := by
  let pBar : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 / 2 else 1 / 3
  let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  let Y : Fin 2 → Fin 2 → ℝ := fun i k ↦ if i = k then 1 else 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ k ↦ if k = 0 then 1 else -1
  have hp : ∀ k : Fin 2, 0 < pBar k := fun k ↦ by fin_cases k <;> norm_num [pBar]
  have hsum : ∑ k : Fin 2, pBar k < 1 := by rw [Fin.sum_univ_two]; norm_num [pBar]
  have hpRef : 0 < obsRefProb pBar := by rw [obsRefProb_apply]; linarith
  have hYsum : ∀ i : Fin 2, ∑ k : Fin 2, Y i k = 1 := fun i ↦ by fin_cases i <;> simp [Y]
  refine ⟨pBar, X, Y, B, ?_, posDef_multinomialInterceptHessian (by decide) (fun _ ↦ hp)
    (fun _ ↦ hsum), multinomialInterceptHessian_const_inv (by decide) hp hpRef, ?_,
    not_exists_isMinOn_multinomialEmpiricalLoss_of_absent_refClass (by decide) hYsum B⟩
  · intro heq; simp [pBar] at heq
  · intro i k; fin_cases i <;> fin_cases k <;> norm_num [Y]

/-- Concrete non-degenerate binary logistic GLM ($n = 2, p = 1$) instantiation verifying joint
satisfiability of positive intercept curvature $0 < H_{00} \le 1/4$, positive coordinate curvature
$H_{jj} > 0$, non-trivial normalized coupling $0 < |\rho_{0j}| < 1$, and strict Schur curvature
reduction $0 < \tilde H_{jj} < H_{jj}$. -/
theorem exists_binary_logistic_coupling_instantiation :
    ∃ (X : Matrix (Fin 2) (Fin 1) ℝ) (y : Fin 2 → ℝ) (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin 1)),
      let H00 := hessian00 (empiricalLoss binomialLoss X y) β₀ β
      let H0j := hessian0j (empiricalLoss binomialLoss X y) 0 β₀ β
      let Hjj := hessianDiag (empiricalLoss binomialLoss X y) 0 β₀ β
      0 < H00 ∧ H00 ≤ 1 / 4 ∧ 0 < Hjj ∧
      0 < |normalizedCoupling H00 H0j Hjj| ∧ |normalizedCoupling H00 H0j Hjj| < 1 ∧
      0 < schurDiag H00 H0j Hjj ∧ schurDiag H00 H0j Hjj < Hjj := by
  let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 2
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let β₀ : ℝ := 0
  let β : EuclideanSpace ℝ (Fin 1) := 0
  refine ⟨X, y, β₀, β, ?_⟩
  have hf₁ : ∀ i : Fin 2, Differentiable ℝ (fun η ↦ binomialLoss η (y i)) := fun i η ↦
    (hasDerivAt_binomialLoss η (y i)).differentiableAt
  have hf₂ : ∀ i : Fin 2,
      DifferentiableAt ℝ (deriv (fun η ↦ binomialLoss η (y i))) (linPred X β₀ β i) := fun i ↦ by
    have hfun : deriv (fun η ↦ binomialLoss η (y i)) = fun η ↦ Real.sigmoid η - y i :=
      funext fun η ↦ (hasDerivAt_binomialLoss η (y i)).deriv
    rw [hfun]; exact (Real.hasDerivAt_sigmoid _).differentiableAt.sub_const (y i)
  have hlin : ∀ i : Fin 2, linPred X β₀ β i = 0 := fun i ↦ by simp [β₀, β, linPred_apply]
  have hw : ∀ i : Fin 2, obsWeight binomialLoss (linPred X β₀ β i) (y i) = 1 / 4 := fun i ↦ by
    rw [obsWeight_binomialLoss, hlin i, Real.sigmoid_zero]; norm_num
  have hH00 : hessian00 (empiricalLoss binomialLoss X y) β₀ β = 1 / 4 := by
    rw [hessian00_empiricalLoss hf₁ hf₂, Fin.sum_univ_two, hw 0, hw 1]; norm_num
  have hH0j : hessian0j (empiricalLoss binomialLoss X y) 0 β₀ β = 3 / 8 := by
    rw [hessian0j_empiricalLoss 0 hf₁ hf₂, Fin.sum_univ_two, hw 0, hw 1]; simp [X]; norm_num
  have hHjj : hessianDiag (empiricalLoss binomialLoss X y) 0 β₀ β = 5 / 8 := by
    rw [hessianDiag_empiricalLoss 0 hf₁ hf₂, Fin.sum_univ_two, hw 0, hw 1]; simp [X]; norm_num
  dsimp only
  rw [hH00, hH0j, hHjj, normalizedCoupling_apply, schurDiag_apply]
  have hsqrt_pos : 0 < Real.sqrt (1 / 4 * (5 / 8)) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt : (3 / 8 : ℝ) < Real.sqrt (1 / 4 * (5 / 8)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num⟩
  · exact abs_pos.mpr (div_ne_zero (by norm_num) hsqrt_pos.ne')
  · rw [abs_of_pos (div_pos (by norm_num) hsqrt_pos), div_lt_one hsqrt_pos]; exact hsqrt_gt

end ConcreteInstantiations

end Papers.arxiv_2610_18043
