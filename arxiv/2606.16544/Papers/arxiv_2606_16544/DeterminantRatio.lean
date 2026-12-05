module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujin Guo, Yong Luo, Juncheng Wei,
   "Complete Classification and Nondegeneracy of $N$-Component Cubic Nonlinear Schrödinger
   System in ${\mathbb R}$", arXiv:2606.16544 (v1), https://arxiv.org/abs/2606.16544v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2606_16544.SobolevSystem

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Determinant Soliton Ratio Identity, Positivity, and Classical NLS Verification

This module formalizes under standard Lean axioms the explicit $N$-soliton determinant
formula $U^a = (U_1^a, \dots, U_N^a)$, positive definiteness of $I + M(x)$, the ratio
identity $U_i^a(x) = \sqrt{2\eta_i}\, q_i(x)$, smoothness, and pointwise classical
verification of $-u_i'' - 2(\sum_{j=1}^N u_j^2) u_i = \mu_i u_i$ on $\mathbb{R}$.

## Main declarations

* `Papers.arxiv_2606_16544.spectralRate`, `solitonMatrix`, `solitonDiagB`, `detDenom`,
  `detNumer`, `detSolProfile`, `solitonAuxVec`, `solitonQVec`.
* `posDef_one_add_solitonMatrix`, `one_le_detDenom`, `detDenom_pos`,
  `detSolProfile_eq_sqrt_mul_solitonQVec`: positivity and ratio identity.
* `contDiff_detSolProfile`, `isClassicalNLSSolution_detSolProfile`:
  smoothness and classical pointwise NLS verification on $\mathbb{R}$.

## Source correspondence

* `GLW-Classifycation-Nsystem-2026-06-14.tex`:
  Section 1.1, Section 2.1, and Section 2.2.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_16544

open Asymptotics Filter MeasureTheory Matrix Set
open scoped Topology

/-! ### Section 1: Spectral rates and determinant family definitions -/

/-- Spectral decay rate $\eta_i = \sqrt{-\mu_i}$ associated with spectral parameter $\mu_i$. -/
def spectralRate {N : ℕ} (μ : Fin N → ℝ) (i : Fin N) : ℝ := Real.sqrt (-μ i)

theorem spectralRate_def {N : ℕ} (μ : Fin N → ℝ) (i : Fin N) :
    spectralRate μ i = Real.sqrt (-μ i) := by rfl

@[simp, grind =] theorem spectralRate_apply {N : ℕ} (μ : Fin N → ℝ) (i : Fin N) :
    spectralRate μ i = Real.sqrt (-μ i) := by rfl

/-- Positivity of $\eta_i = \sqrt{-\mu_i}$ when $\mu_j < 0$. -/
theorem spectralRate_pos {N : ℕ} {μ : Fin N → ℝ} (hμ : ∀ j, μ j < 0) (i : Fin N) :
    0 < spectralRate μ i := Real.sqrt_pos.mpr (neg_pos.mpr (hμ i))

/-- Squaring identity $\eta_i^2 = -\mu_i$ when $\mu_j < 0$. -/
theorem spectralRate_sq {N : ℕ} {μ : Fin N → ℝ} (hμ : ∀ j, μ j < 0) (i : Fin N) :
    spectralRate μ i ^ 2 = -μ i := Real.sq_sqrt (neg_pos.mpr (hμ i)).le

/-- Strict antitonicity $\eta_1 > \dots > \eta_N$ when $\mu_1 < \dots < \mu_N < 0$. -/
theorem strictAnti_spectralRate {N : ℕ} {μ : Fin N → ℝ} (hμ_mono : StrictMono μ)
    (hμ_neg : ∀ i, μ i < 0) : StrictAnti (spectralRate μ) :=
  fun _ _ hij ↦ Real.sqrt_lt_sqrt (neg_pos.mpr (hμ_neg _)).le (neg_lt_neg (hμ_mono hij))

/-- Injectivity of `spectralRate μ` when $\mu_1 < \dots < \mu_N < 0$. -/
theorem injective_spectralRate {N : ℕ} {μ : Fin N → ℝ} (hμ_mono : StrictMono μ)
    (hμ_neg : ∀ i, μ i < 0) : Function.Injective (spectralRate μ) :=
  (strictAnti_spectralRate hμ_mono hμ_neg).injective

/-- Gram-Cauchy matrix $M(x)$ with entries
$\frac{a_j a_k}{2\sqrt{\eta_j \eta_k}(\eta_j + \eta_k)} e^{(\eta_j + \eta_k)x}$. -/
def solitonMatrix {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ a j * a k / (2 * Real.sqrt (spectralRate μ j * spectralRate μ k) *
    (spectralRate μ j + spectralRate μ k)) * Real.exp ((spectralRate μ j + spectralRate μ k) * x)

theorem solitonMatrix_def {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) :
    solitonMatrix μ a x = Matrix.of fun j k ↦ a j * a k / (2 * Real.sqrt (spectralRate μ j *
      spectralRate μ k) * (spectralRate μ j + spectralRate μ k)) *
      Real.exp ((spectralRate μ j + spectralRate μ k) * x) := by rfl

@[simp, grind =] theorem solitonMatrix_apply {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) (j k : Fin N) :
    solitonMatrix μ a x j k = a j * a k / (2 * Real.sqrt (spectralRate μ j * spectralRate μ k) *
      (spectralRate μ j + spectralRate μ k)) *
      Real.exp ((spectralRate μ j + spectralRate μ k) * x) := by rfl

@[simp] theorem solitonMatrix_transpose {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) :
    (solitonMatrix μ a x)ᵀ = solitonMatrix μ a x := by ext j k; simp [mul_comm, add_comm]

/-- Symmetry / Hermitian property of the real Gram-Cauchy matrix `solitonMatrix μ a x`. -/
theorem solitonMatrix_isHermitian {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) :
    (solitonMatrix μ a x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (solitonMatrix_transpose μ a x)

/-- Diagonal shift matrix $B^{(i)}$ with diagonal entries $(\eta_i - \eta_j)/(\eta_i + \eta_j)$. -/
def solitonDiagB {N : ℕ} (μ : Fin N → ℝ) (i : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun j ↦ (spectralRate μ i - spectralRate μ j) /
    (spectralRate μ i + spectralRate μ j)

theorem solitonDiagB_def {N : ℕ} (μ : Fin N → ℝ) (i : Fin N) :
    solitonDiagB μ i = Matrix.diagonal fun j ↦
      (spectralRate μ i - spectralRate μ j) / (spectralRate μ i + spectralRate μ j) := by rfl

@[simp, grind =] theorem solitonDiagB_apply {N : ℕ} (μ : Fin N → ℝ) (i j k : Fin N) :
    solitonDiagB μ i j k = if j = k then
      (spectralRate μ i - spectralRate μ j) / (spectralRate μ i + spectralRate μ j) else 0 := by
  rw [solitonDiagB_def, Matrix.diagonal_apply]

/-- The $i$-th diagonal entry of $B^{(i)}$ vanishes: $B^{(i)}_{ii} = 0$. -/
theorem solitonDiagB_apply_self {N : ℕ} (μ : Fin N → ℝ) (i : Fin N) :
    solitonDiagB μ i i i = 0 := by simp

/-- Common determinant denominator $f(x) = \det(I + M(x))$. -/
def detDenom {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) : ℝ := (1 + solitonMatrix μ a x).det

theorem detDenom_def {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) :
    detDenom μ a x = (1 + solitonMatrix μ a x).det := by rfl

@[simp, grind =] theorem detDenom_apply {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) :
    detDenom μ a x = (1 + solitonMatrix μ a x).det := by rfl

/-- Componentwise determinant numerator $g_i(x) = a_i e^{\eta_i x}\det(I + B^{(i)} M(x))$. -/
def detNumer {N : ℕ} (μ a : Fin N → ℝ) (i : Fin N) (x : ℝ) : ℝ :=
  a i * Real.exp (spectralRate μ i * x) * (1 + solitonDiagB μ i * solitonMatrix μ a x).det

theorem detNumer_def {N : ℕ} (μ a : Fin N → ℝ) (i : Fin N) (x : ℝ) :
    detNumer μ a i x = a i * Real.exp (spectralRate μ i * x) *
      (1 + solitonDiagB μ i * solitonMatrix μ a x).det := by rfl

@[simp, grind =] theorem detNumer_apply {N : ℕ} (μ a : Fin N → ℝ) (i : Fin N) (x : ℝ) :
    detNumer μ a i x = a i * Real.exp (spectralRate μ i * x) *
      (1 + solitonDiagB μ i * solitonMatrix μ a x).det := by rfl

/-- Explicit determinant soliton profile $U_i^a(x) = g_i(x) / f(x)$. -/
def detSolProfile {N : ℕ} (μ a : Fin N → ℝ) (i : Fin N) (x : ℝ) : ℝ :=
  detNumer μ a i x / detDenom μ a x

theorem detSolProfile_def {N : ℕ} (μ a : Fin N → ℝ) (i : Fin N) (x : ℝ) :
    detSolProfile μ a i x = detNumer μ a i x / detDenom μ a x := by rfl

@[simp, grind =] theorem detSolProfile_apply {N : ℕ} (μ a : Fin N → ℝ) (i : Fin N) (x : ℝ) :
    detSolProfile μ a i x = detNumer μ a i x / detDenom μ a x := by rfl

/-- Auxiliary vector $v(x)$ with $v_j(x) = \frac{a_j}{\sqrt{2\eta_j}} e^{\eta_j x}$. -/
def solitonAuxVec {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) : Fin N → ℝ :=
  fun j ↦ a j / Real.sqrt (2 * spectralRate μ j) * Real.exp (spectralRate μ j * x)

theorem solitonAuxVec_def {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) :
    solitonAuxVec μ a x = fun j ↦
      a j / Real.sqrt (2 * spectralRate μ j) * Real.exp (spectralRate μ j * x) := by rfl

@[simp, grind =] theorem solitonAuxVec_apply {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) (j : Fin N) :
    solitonAuxVec μ a x j =
      a j / Real.sqrt (2 * spectralRate μ j) * Real.exp (spectralRate μ j * x) := by rfl

/-- Auxiliary vector $q(x) = (I + M(x))^{-1} v(x)$. -/
def solitonQVec {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) : Fin N → ℝ :=
  (1 + solitonMatrix μ a x)⁻¹ *ᵥ solitonAuxVec μ a x

theorem solitonQVec_def {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) :
    solitonQVec μ a x = (1 + solitonMatrix μ a x)⁻¹ *ᵥ solitonAuxVec μ a x := by rfl

@[simp, grind =] theorem solitonQVec_apply {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) (i : Fin N) :
    solitonQVec μ a x i = ((1 + solitonMatrix μ a x)⁻¹ *ᵥ solitonAuxVec μ a x) i := by rfl

/-- Entrywise factorization $M_{jk}(x) = v_j(x) v_k(x) / (\eta_j + \eta_k)$. -/
theorem solitonMatrix_apply_eq_auxVec {N : ℕ} {μ a : Fin N → ℝ} (hμ_neg : ∀ i, μ i < 0)
    (x : ℝ) (j k : Fin N) :
    solitonMatrix μ a x j k =
      solitonAuxVec μ a x j * solitonAuxVec μ a x k / (spectralRate μ j + spectralRate μ k) := by
  have hj := spectralRate_pos hμ_neg j; have hk := spectralRate_pos hμ_neg k
  have hsqrt : Real.sqrt (2 * spectralRate μ j) * Real.sqrt (2 * spectralRate μ k) =
      2 * Real.sqrt (spectralRate μ j * spectralRate μ k) := by
    rw [← Real.sqrt_mul (by positivity), show (2 * spectralRate μ j) * (2 * spectralRate μ k) =
      2 ^ 2 * (spectralRate μ j * spectralRate μ k) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  simp only [solitonMatrix_apply, solitonAuxVec_apply]
  rw [show (spectralRate μ j + spectralRate μ k) * x =
    spectralRate μ j * x + spectralRate μ k * x by ring, Real.exp_add]
  have h1 : Real.sqrt (spectralRate μ j * spectralRate μ k) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hj hk)).ne'
  have h2 : spectralRate μ j + spectralRate μ k ≠ 0 := (add_pos hj hk).ne'
  have h3 : Real.sqrt (2 * spectralRate μ j) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h4 : Real.sqrt (2 * spectralRate μ k) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [two_ne_zero, h1, h2, h3, h4]; rw [mul_assoc, hsqrt]; ring

/-- Matrix congruence factorization $M(x) = V(x) C V(x)$ in terms of the Cauchy matrix $C$. -/
theorem solitonMatrix_eq_diagonal_mul_cauchy {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_neg : ∀ i, μ i < 0) (x : ℝ) :
    solitonMatrix μ a x = Matrix.diagonal (solitonAuxVec μ a x) *
      Matrix.cauchyMatrix (spectralRate μ) (spectralRate μ) *
      Matrix.diagonal (solitonAuxVec μ a x) := by
  ext j k; rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.cauchyMatrix_apply, solitonMatrix_apply_eq_auxVec hμ_neg, div_eq_mul_inv]; ring

/-! ### Section 2: Positivity, invertibility, and Cauchy determinant bounds -/

private lemma cauchy_quadForm_eq_integral {N : ℕ} {η : Fin N → ℝ} (hη : ∀ i, 0 < η i)
    (w : Fin N → ℝ) :
    w ⬝ᵥ ((Matrix.cauchyMatrix η η) *ᵥ w) =
      ∫ t in Ioi (0 : ℝ), (∑ j : Fin N, w j * Real.exp (-η j * t)) ^ 2 := by
  have hint : ∀ j k : Fin N, IntegrableOn
      (fun t : ℝ ↦ (w j * Real.exp (-η j * t)) * (w k * Real.exp (-η k * t))) (Ioi (0 : ℝ)) :=
    fun j k ↦ by
      rw [show (fun t : ℝ ↦ (w j * Real.exp (-η j * t)) * (w k * Real.exp (-η k * t))) =
        fun t : ℝ ↦ (w j * w k) * Real.exp (-(η j + η k) * t) by
        ext t; rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring]
      exact (integrableOn_exp_mul_Ioi (by linarith [hη j, hη k]) 0).const_mul _
  have hrep : ∀ j k : Fin N, (η j + η k)⁻¹ =
      ∫ t in Ioi (0 : ℝ), Real.exp (-η j * t) * Real.exp (-η k * t) := fun j k ↦ by
    rw [show (fun t : ℝ ↦ Real.exp (-η j * t) * Real.exp (-η k * t)) =
      fun t : ℝ ↦ Real.exp (-(η j + η k) * t) by ext t; rw [← Real.exp_add]; ring_nf,
      integral_exp_mul_Ioi (by linarith [hη j, hη k]) 0]; simp only [mul_zero, Real.exp_zero]
    field_simp [(by linarith [hη j, hη k] : η j + η k ≠ 0)]
  calc w ⬝ᵥ ((Matrix.cauchyMatrix η η) *ᵥ w)
      = ∑ j : Fin N, ∑ k : Fin N, (w j * w k) * (η j + η k)⁻¹ := by
        simp only [dotProduct, Matrix.mulVec, Matrix.cauchyMatrix_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
    _ = ∑ j : Fin N, ∑ k : Fin N, ∫ t in Ioi (0 : ℝ),
          (w j * Real.exp (-η j * t)) * (w k * Real.exp (-η k * t)) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hrep j k, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    _ = ∫ t in Ioi (0 : ℝ), ∑ j : Fin N, ∑ k : Fin N,
          (w j * Real.exp (-η j * t)) * (w k * Real.exp (-η k * t)) := by
        simp_rw [fun j ↦ (integral_finsetSum Finset.univ fun k _ ↦ hint j k).symm]
        exact (integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ hint j k).symm
    _ = ∫ t in Ioi (0 : ℝ), (∑ j : Fin N, w j * Real.exp (-η j * t)) ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun t ↦ by
          dsimp only; rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum])

private lemma exp_sum_eq_zero_imp_zero {N : ℕ} :
    ∀ {η : Fin N → ℝ}, StrictAnti η → ∀ {c : Fin N → ℝ},
      (∀ t : ℝ, 0 < t → ∑ j : Fin N, c j * Real.exp (-η j * t) = 0) → c = 0 := by
  induction N with
  | zero => intro _ _ _ _; ext i; exact Fin.elim0 i
  | succ n ih =>
    intro η hη c hc
    have hc_last : c (Fin.last n) = 0 := by
      let f : ℝ → ℝ := fun t ↦ c (Fin.last n) +
        ∑ j : Fin n, c j.castSucc * Real.exp ((η (Fin.last n) - η j.castSucc) * t)
      have htend : Tendsto f atTop (𝓝 (c (Fin.last n) + ∑ _j : Fin n, (0 : ℝ))) := by
        refine tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun j _ ↦ ?_)
        have hdiff : η (Fin.last n) - η j.castSucc < 0 := sub_neg.mpr (hη (Fin.castSucc_lt_last j))
        have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((η (Fin.last n) - η j.castSucc) * t))
            atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hdiff)
        simpa only [mul_zero] using hexp.const_mul (c j.castSucc)
      have hev : ∀ᶠ t : ℝ in atTop, f t = 0 := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hct := congrArg (· * Real.exp (η (Fin.last n) * t)) (hc t ht)
        simp only [zero_mul] at hct; rw [Fin.sum_univ_castSucc, add_mul, Finset.sum_mul] at hct
        have hlast : c (Fin.last n) * Real.exp (-η (Fin.last n) * t) *
            Real.exp (η (Fin.last n) * t) = c (Fin.last n) := by
          rw [mul_assoc, ← Real.exp_add]; simp
        rw [hlast, add_comm] at hct; rw [← hct]; dsimp only [f]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      simpa using tendsto_nhds_unique htend
        (tendsto_const_nhds.congr' (hev.mono fun t ht ↦ ht.symm))
    have hrest : (fun j : Fin n ↦ c j.castSucc) = 0 :=
      ih (fun i j hij ↦ hη (Fin.castSucc_lt_castSucc_iff.mpr hij)) fun t ht ↦ by
        have h := hc t ht; rwa [Fin.sum_univ_castSucc, hc_last, zero_mul, add_zero] at h
    ext i; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact congrFun hrest j
    · exact hc_last

/-- Positive semidefiniteness of the Cauchy Gram matrix $((\eta_j + \eta_k)^{-1})$ for
$\mu_i < 0$. -/
theorem posSemidef_cauchyMatrix_spectralRate {N : ℕ} {μ : Fin N → ℝ}
    (hμ_neg : ∀ i, μ i < 0) :
    (Matrix.cauchyMatrix (spectralRate μ) (spectralRate μ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; exact Matrix.cauchyMatrix_transpose _ _
  · simp only [star_trivial]; rw [cauchy_quadForm_eq_integral (spectralRate_pos hμ_neg)]
    exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Strict positive definiteness of the Cauchy Gram matrix $((\eta_j + \eta_k)^{-1})$ for
$\mu_1 < \dots < \mu_N < 0$. -/
theorem posDef_cauchyMatrix_spectralRate {N : ℕ} {μ : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ i, μ i < 0) :
    (Matrix.cauchyMatrix (spectralRate μ) (spectralRate μ)).PosDef := by
  refine ((posSemidef_cauchyMatrix_spectralRate hμ_neg).posDef_iff_mulVec_injective).mpr ?_
  intro u v huv; rw [← sub_eq_zero]
  suffices h : ∀ w : Fin N → ℝ, Matrix.cauchyMatrix (spectralRate μ) (spectralRate μ) *ᵥ w = 0 →
      w = 0 from h (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self])
  intro w hw
  have hquad : w ⬝ᵥ ((Matrix.cauchyMatrix (spectralRate μ) (spectralRate μ)) *ᵥ w) = 0 := by
    simp [hw]
  rw [cauchy_quadForm_eq_integral (spectralRate_pos hμ_neg)] at hquad
  have hint_sq : IntegrableOn
      (fun t : ℝ ↦ (∑ j : Fin N, w j * Real.exp (-spectralRate μ j * t)) ^ 2) (Ioi (0 : ℝ)) := by
    rw [show (fun t : ℝ ↦ (∑ j : Fin N, w j * Real.exp (-spectralRate μ j * t)) ^ 2) =
      fun t : ℝ ↦ ∑ j : Fin N, ∑ k : Fin N, (w j * w k) *
        Real.exp (-(spectralRate μ j + spectralRate μ k) * t) by
      ext t; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring]
    exact integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      (integrableOn_exp_mul_Ioi
        (by linarith [spectralRate_pos hμ_neg j, spectralRate_pos hμ_neg k]) 0).const_mul _
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq).mp hquad
  have hcont : Continuous
      (fun t : ℝ ↦ (∑ j : Fin N, w j * Real.exp (-spectralRate μ j * t)) ^ 2) :=
    (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).pow 2
  exact exp_sum_eq_zero_imp_zero (strictAnti_spectralRate hμ_mono hμ_neg) fun t ht ↦
    sq_eq_zero_iff.mp
      ((Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hcont.continuousOn continuousOn_const) ht)

/-- Positive semidefiniteness of `solitonMatrix μ a x` for all `a` and `x` when $\mu_i < 0$. -/
theorem posSemidef_solitonMatrix {N : ℕ} {μ a : Fin N → ℝ} (hμ_neg : ∀ i, μ i < 0) (x : ℝ) :
    (solitonMatrix μ a x).PosSemidef := by
  rw [solitonMatrix_eq_diagonal_mul_cauchy hμ_neg]
  have hdiag :
      (Matrix.diagonal (solitonAuxVec μ a x))ᴴ = Matrix.diagonal (solitonAuxVec μ a x) := by
    simp [Matrix.diagonal_transpose]
  nth_rw 1 [← hdiag]
  exact (posSemidef_cauchyMatrix_spectralRate hμ_neg).conjTranspose_mul_mul_same _

/-- Strict positive definiteness of `solitonMatrix μ a x` when $\mu_1 < \dots < \mu_N < 0$ and
$a \in (\mathbb{R} \setminus \{0\})^N$. -/
theorem posDef_solitonMatrix {N : ℕ} {μ a : Fin N → ℝ} (hμ_mono : StrictMono μ)
    (hμ_neg : ∀ i, μ i < 0) (ha : ∀ i, a i ≠ 0) (x : ℝ) : (solitonMatrix μ a x).PosDef := by
  rw [solitonMatrix_eq_diagonal_mul_cauchy hμ_neg]
  have hdiag :
      (Matrix.diagonal (solitonAuxVec μ a x))ᴴ = Matrix.diagonal (solitonAuxVec μ a x) := by
    simp [Matrix.diagonal_transpose]
  nth_rw 1 [← hdiag]
  refine (posDef_cauchyMatrix_spectralRate hμ_mono hμ_neg).conjTranspose_mul_mul_same
    (B := Matrix.diagonal (solitonAuxVec μ a x)) fun u v huv ↦ ?_
  ext j; have hj := congrFun huv j; simp only [Matrix.mulVec_diagonal] at hj
  exact mul_left_cancel₀ (mul_ne_zero (div_ne_zero (ha j) (Real.sqrt_ne_zero'.mpr
    (by linarith [spectralRate_pos hμ_neg j]))) (Real.exp_ne_zero _)) hj

/-- Strict positive definiteness of `1 + solitonMatrix μ a x` for all `a` and `x`. -/
theorem posDef_one_add_solitonMatrix {N : ℕ} {μ a : Fin N → ℝ} (hμ_neg : ∀ i, μ i < 0) (x : ℝ) :
    (1 + solitonMatrix μ a x).PosDef :=
  Matrix.PosDef.one.add_posSemidef (posSemidef_solitonMatrix hμ_neg x)

/-- Eigenvalue lower bound `1 ≤ (1 + P).det` for any positive semidefinite real matrix `P`. -/
theorem one_le_det_one_add_of_posSemidef {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) : 1 ≤ (1 + P).det := by
  have h1P : (1 + P).IsHermitian := Matrix.isHermitian_one.add hP.isHermitian
  rw [h1P.det_eq_prod_eigenvalues]; refine Finset.one_le_prod₀ fun i _ ↦ ?_
  rw [h1P.eigenvalues_eq i]
  change (1 : ℝ) ≤ (⇑(h1P.eigenvectorBasis i) : Fin N → ℝ) ⬝ᵥ
    ((1 + P) *ᵥ (h1P.eigenvectorBasis i))
  have hvec : (⇑(h1P.eigenvectorBasis i) : Fin N → ℝ) ⬝ᵥ
      ((h1P.eigenvectorBasis i) : Fin N → ℝ) = 1 := by
    have hin : inner ℝ (h1P.eigenvectorBasis i) (h1P.eigenvectorBasis i) = 1 := by
      rw [real_inner_self_eq_norm_sq, h1P.eigenvectorBasis.orthonormal.1 i, one_pow]
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hin
  have hnonneg : 0 ≤ (⇑(h1P.eigenvectorBasis i) : Fin N → ℝ) ⬝ᵥ
      (P *ᵥ (h1P.eigenvectorBasis i)) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg (h1P.eigenvectorBasis i)
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]; linarith

/-- Uniform lower bound $1 \le \det(I + M(x))$ for all $a$ and $x$ when $\mu_i < 0$. -/
theorem one_le_detDenom {N : ℕ} {μ a : Fin N → ℝ} (hμ_neg : ∀ i, μ i < 0) (x : ℝ) :
    1 ≤ detDenom μ a x := one_le_det_one_add_of_posSemidef (posSemidef_solitonMatrix hμ_neg x)

/-- Strict positivity $0 < \det(I + M(x))$ of the determinant denominator for all $a$ and $x$. -/
theorem detDenom_pos {N : ℕ} {μ a : Fin N → ℝ} (hμ_neg : ∀ i, μ i < 0) (x : ℝ) :
    0 < detDenom μ a x := lt_of_lt_of_le zero_lt_one (one_le_detDenom hμ_neg x)

/-- Invertibility of $I + M(x)$ in $M_N(\mathbb{R})$ for all $a$ and $x$ when $\mu_i < 0$. -/
theorem isUnit_one_add_solitonMatrix {N : ℕ} {μ a : Fin N → ℝ} (hμ_neg : ∀ i, μ i < 0) (x : ℝ) :
    IsUnit (1 + solitonMatrix μ a x) := (posDef_one_add_solitonMatrix hμ_neg x).isUnit

/-- Cauchy determinant factorization $\det M(x) = (\prod_j v_j(x)^2) \det C$. -/
theorem det_solitonMatrix_eq_cauchy {N : ℕ} {μ a : Fin N → ℝ} (hμ_neg : ∀ i, μ i < 0) (x : ℝ) :
    (solitonMatrix μ a x).det = (∏ j : Fin N, solitonAuxVec μ a x j ^ 2) *
      (Matrix.cauchyMatrix (spectralRate μ) (spectralRate μ)).det := by
  rw [solitonMatrix_eq_diagonal_mul_cauchy hμ_neg, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, mul_assoc, mul_comm (Matrix.cauchyMatrix _ _).det, ← mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by ring

/-- Determinant domination $\det M(x) \le \det(I + M(x))$ when $\mu_i < 0$. -/
theorem det_solitonMatrix_le_detDenom {N : ℕ} {μ a : Fin N → ℝ} (hμ_neg : ∀ i, μ i < 0) (x : ℝ) :
    (solitonMatrix μ a x).det ≤ detDenom μ a x := by
  by_cases hunit : IsUnit (solitonMatrix μ a x).det
  · have hM_psd := posSemidef_solitonMatrix (a := a) hμ_neg x
    have hfac : 1 + solitonMatrix μ a x = solitonMatrix μ a x * (1 + (solitonMatrix μ a x)⁻¹) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_nonsing_inv _ hunit, add_comm]
    rw [detDenom_apply, hfac, Matrix.det_mul]
    exact le_mul_of_one_le_right hM_psd.det_nonneg (one_le_det_one_add_of_posSemidef hM_psd.inv)
  · have hM0 : (solitonMatrix μ a x).det = 0 := by
      by_contra hne; exact hunit (isUnit_iff_ne_zero.mpr hne)
    rw [hM0]; exact (detDenom_pos hμ_neg x).le

/-! ### Section 3: Determinant ratio identity -/

private theorem det_updateCol_one_add_solitonMatrix_of_neg {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_neg : ∀ j, μ j < 0) (i : Fin N) (x : ℝ) :
    ((1 + solitonMatrix μ a x).updateCol i (solitonAuxVec μ a x)).det =
      solitonAuxVec μ a x i * (1 + solitonDiagB μ i * solitonMatrix μ a x).det := by
  let η := spectralRate μ; let v := solitonAuxVec μ a x; let M := solitonMatrix μ a x
  let Ai := (1 + M).updateCol i v
  have hM_eq : ∀ r s : Fin N, M r s = v r * v s / (η r + η s) :=
    fun r s ↦ solitonMatrix_apply_eq_auxVec hμ_neg x r s
  by_cases hvi : v i = 0
  · have hrow0 : ∀ j : Fin N, Ai i j = 0 := fun j ↦ by
      by_cases hij : j = i
      · subst hij; change ((1 + M).updateCol j v) j j = 0; rw [Matrix.updateCol_self]; exact hvi
      · change ((1 + M).updateCol i v) i j = 0; rw [Matrix.updateCol_ne hij, Matrix.add_apply,
          Matrix.one_apply_ne (Ne.symm hij), zero_add, hM_eq i j, hvi, zero_mul, zero_div]
    rw [Matrix.det_eq_zero_of_row_eq_zero i hrow0]
    change 0 = v i * (1 + solitonDiagB μ i * M).det; rw [hvi, zero_mul]
  · let u : Fin N → ℝ := fun k ↦ if k = i then 0 else -(v k / v i)
    let ei : Fin N → ℝ := Pi.single i 1
    let L : Matrix (Fin N) (Fin N) ℝ :=
      1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit ei
    have hL_det : L.det = 1 := by
      rw [Matrix.det_one_add_replicateCol_mul_replicateRow]; simp [ei, u]
    let d : Fin N → ℝ := fun k ↦ if k = i then 1 else η i + η k
    let D : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal d
    have hD_ne : D.det ≠ 0 := by
      rw [Matrix.det_diagonal]; refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
      by_cases hki : k = i
      · simp [d, hki]
      · simp only [d, hki, ↓reduceIte]
        exact (add_pos (spectralRate_pos hμ_neg i) (spectralRate_pos hμ_neg k)).ne'
    let B := solitonDiagB μ i
    let Ci : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun k j ↦
      if j = i then (Pi.single i (v i) : Fin N → ℝ) k
      else if k = i then v i * v j else (1 + B * M) k j
    have hmul_eq : L * Ai * D = D * Ci := by
      ext k j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply]
      have hsumL : (∑ m : Fin N, L k m * Ai m j) = Ai k j + u k * Ai i j := by
        have hL_row : ∀ m : Fin N, L k m = (if k = m then 1 else 0) + u k * ei m := fun m ↦ by
          simp [L, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
            Matrix.replicateRow_apply]
        calc ∑ m : Fin N, L k m * Ai m j = ∑ m : Fin N,
              ((if k = m then 1 else 0) * Ai m j + u k * (ei m * Ai m j)) :=
            Finset.sum_congr rfl fun m _ ↦ by rw [hL_row m]; ring
          _ = Ai k j + u k * Ai i j := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [ei, Pi.single_apply]
      rw [hsumL]; by_cases hji : j = i
      · subst hji; simp only [Ci, Matrix.of_apply, ↓reduceIte, Ai, Matrix.updateCol_self]
        by_cases hki : k = j <;> simp [u, d, hki]; field_simp [hvi]; ring
      · by_cases hki : k = i
        · subst hki
          have hM_ij : Ai k j = v k * v j / (η k + η j) := by
            change ((1 + M).updateCol k v) k j = _; rw [Matrix.updateCol_ne hji,
              Matrix.add_apply, Matrix.one_apply_ne (Ne.symm hji), zero_add, hM_eq k j]
          have hden_ne : η k + η j ≠ 0 :=
            (add_pos (spectralRate_pos hμ_neg k) (spectralRate_pos hμ_neg j)).ne'
          simp [Ci, hji, u, d, hM_ij]; field_simp [hden_ne]
        · have hBM_kj : (1 + B * M) k j = (if k = j then 1 else 0) +
              ((η i - η k) / (η i + η k)) * (v k * v j / (η k + η j)) := by
            rw [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Finset.sum_eq_single k]
            · simp [B, hM_eq k j, η]
            · intro m _ hmk; simp [B, Ne.symm hmk]
            · simp
          have hAi_kj : Ai k j = (if k = j then 1 else 0) + v k * v j / (η k + η j) := by
            change ((1 + M).updateCol i v) k j = _
            rw [Matrix.updateCol_ne hji, Matrix.add_apply, Matrix.one_apply, hM_eq k j]
          have hAi_ij : Ai i j = v i * v j / (η i + η j) := by
            change ((1 + M).updateCol i v) i j = _; rw [Matrix.updateCol_ne hji,
              Matrix.add_apply, Matrix.one_apply_ne (Ne.symm hji), zero_add, hM_eq i j]
          have hik : η i + η k ≠ 0 :=
            (add_pos (spectralRate_pos hμ_neg i) (spectralRate_pos hμ_neg k)).ne'
          have hij : η i + η j ≠ 0 :=
            (add_pos (spectralRate_pos hμ_neg i) (spectralRate_pos hμ_neg j)).ne'
          have hkj' : η k + η j ≠ 0 :=
            (add_pos (spectralRate_pos hμ_neg k) (spectralRate_pos hμ_neg j)).ne'
          have hk : η k ≠ 0 := (spectralRate_pos hμ_neg k).ne'
          simp only [Ci, Matrix.of_apply, hji, ↓reduceIte, hki, hBM_kj, hAi_kj, hAi_ij, u, d]
          by_cases hkj : k = j
          · subst hkj; simp only [↓reduceIte]; field_simp [hvi, hik, hk]; ring
          · simp only [hkj, ↓reduceIte, zero_add]; field_simp [hvi, hik, hij, hkj']; ring
    have hdet_eq : Ai.det = Ci.det := by
      have hmul_det := congrArg Matrix.det hmul_eq
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hL_det, one_mul, mul_comm Ai.det D.det]
        at hmul_det
      exact mul_left_cancel₀ hD_ne hmul_det
    rw [hdet_eq]; cases N with
    | zero => exact Fin.elim0 i
    | succ m =>
      have hCi_det : Ci.det = v i * (Ci.submatrix i.succAbove i.succAbove).det := by
        rw [Matrix.det_succ_column Ci i, Finset.sum_eq_single i]
        · simp [Ci]
        · intro k _ hki; simp [Ci, Pi.single_apply, hki]
        · simp
      have hBM_row : ∀ j : Fin (m + 1),
          (1 + B * M) i j = (Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ) j := fun j ↦ by
        rw [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
        have hsum0 : ∑ k : Fin (m + 1), B i k * M k j = 0 := Finset.sum_eq_zero fun k _ ↦ by
          by_cases hki : i = k <;> simp [B, hki]
        rw [hsum0, add_zero, Pi.single_apply]; simp [eq_comm]
      have hBM_det : (1 + B * M).det = ((1 + B * M).submatrix i.succAbove i.succAbove).det := by
        rw [Matrix.det_succ_row (1 + B * M) i, Finset.sum_eq_single i]
        · simp [hBM_row]
        · intro j _ hji; simp [hBM_row j, hji]
        · simp
      have hsub : Ci.submatrix i.succAbove i.succAbove =
          (1 + B * M).submatrix i.succAbove i.succAbove := by
        ext r s; simp [Ci, Fin.succAbove_ne i r, Fin.succAbove_ne i s]
      rw [hCi_det, hBM_det, hsub]

/-- Ratio identity $U_i^a(x) = \sqrt{2\eta_i}\, q_i(x)$ linking `detSolProfile` and
`solitonQVec`. -/
theorem detSolProfile_eq_sqrt_mul_solitonQVec {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_neg : ∀ j, μ j < 0) (i : Fin N) (x : ℝ) :
    detSolProfile μ a i x = Real.sqrt (2 * spectralRate μ i) * solitonQVec μ a x i := by
  have hunit : IsUnit (1 + solitonMatrix μ a x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_solitonMatrix hμ_neg x)
  have hdet_ne : (1 + solitonMatrix μ a x).det ≠ 0 := (detDenom_pos hμ_neg x).ne'
  have hi := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer (1 + solitonMatrix μ a x)
    (solitonAuxVec μ a x) hunit) i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hi
  have hq : solitonQVec μ a x i =
      ((1 + solitonMatrix μ a x).updateCol i (solitonAuxVec μ a x)).det /
        (1 + solitonMatrix μ a x).det := by
    change ((1 + solitonMatrix μ a x)⁻¹ *ᵥ solitonAuxVec μ a x) i = _
    rw [eq_div_iff hdet_ne, mul_comm, hi]
  rw [hq, det_updateCol_one_add_solitonMatrix_of_neg hμ_neg i x]
  have hsqrt_ne : Real.sqrt (2 * spectralRate μ i) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by linarith [spectralRate_pos hμ_neg i])
  have hsqrt_ne' : Real.sqrt (spectralRate μ i * 2) ≠ 0 := by rwa [mul_comm]
  simp only [detSolProfile_apply, detNumer_apply, detDenom_apply, solitonAuxVec_apply]
  field_simp [hdet_ne, hsqrt_ne, hsqrt_ne']

/-- Defining linear system $(I + M(x)) q(x) = v(x)$ satisfied by `solitonQVec`. -/
theorem one_add_solitonMatrix_mulVec_solitonQVec {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_neg : ∀ j, μ j < 0) (x : ℝ) :
    (1 + solitonMatrix μ a x) *ᵥ solitonQVec μ a x = solitonAuxVec μ a x := by
  have hunit : IsUnit (1 + solitonMatrix μ a x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_solitonMatrix hμ_neg x)
  rw [solitonQVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-! ### Section 4: Smoothness, closed $q$-system, and classical NLS verification -/

private lemma contDiff_matrix_det {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {N : ℕ} {F : α → Matrix (Fin N) (Fin N) ℝ}
    (hF : ∀ j k, ContDiff ℝ (⊤ : ℕ∞) fun x ↦ F x j k) :
    ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (F x).det := by
  rw [show (fun x ↦ (F x).det) = fun x ↦ ∑ σ : Equiv.Perm (Fin N),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin N, F x (σ j) j by
    ext x; rw [Matrix.det_apply]; exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [Units.smul_def, zsmul_eq_mul]]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun j _ ↦ hF (σ j) j)

/-- Entrywise $C^\infty$ smoothness of the inverse matrix $x \mapsto (F(x))^{-1}_{jk}$ when
$\det F(x) \neq 0$ everywhere. -/
theorem contDiff_matrix_inv {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {N : ℕ} {F : α → Matrix (Fin N) (Fin N) ℝ}
    (hF : ∀ j k, ContDiff ℝ (⊤ : ℕ∞) fun x ↦ F x j k)
    (hdet : ∀ x, (F x).det ≠ 0) (j k : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (F x)⁻¹ j k := by
  have hadj : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (F x).adjugate j k := by
    rw [show (fun x ↦ (F x).adjugate j k) = fun x ↦ ((F x).updateRow k (Pi.single j 1)).det by
      ext x; rw [Matrix.adjugate_apply]]
    refine contDiff_matrix_det fun r s ↦ ?_
    by_cases hr : r = k
    · subst hr; simp [Matrix.updateRow_self, contDiff_const]
    · simp [Matrix.updateRow_ne hr, hF]
  rw [show (fun x ↦ (F x)⁻¹ j k) = fun x ↦ (F x).det⁻¹ * (F x).adjugate j k by
    ext x; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]]
  exact ((contDiff_matrix_det hF).inv hdet).mul hadj

private lemma contDiff_solitonMatrix_of {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {N : ℕ} (μ : Fin N → ℝ) {amp : α → Fin N → ℝ} {pos : α → ℝ}
    (hamp : ∀ j, ContDiff ℝ (⊤ : ℕ∞) fun p ↦ amp p j) (hpos : ContDiff ℝ (⊤ : ℕ∞) pos)
    (j k : Fin N) : ContDiff ℝ (⊤ : ℕ∞) fun p ↦ solitonMatrix μ (amp p) (pos p) j k := by
  rw [show (fun p ↦ solitonMatrix μ (amp p) (pos p) j k) = fun p ↦ (amp p j * amp p k) /
      (2 * Real.sqrt (spectralRate μ j * spectralRate μ k) *
        (spectralRate μ j + spectralRate μ k)) *
      Real.exp ((spectralRate μ j + spectralRate μ k) * pos p) by ext p; rfl]
  exact (((hamp j).mul (hamp k)).div_const _).mul (Real.contDiff_exp.comp (contDiff_const.mul hpos))

private lemma contDiff_detDenom_of {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {N : ℕ} (μ : Fin N → ℝ) {amp : α → Fin N → ℝ} {pos : α → ℝ}
    (hamp : ∀ j, ContDiff ℝ (⊤ : ℕ∞) fun p ↦ amp p j) (hpos : ContDiff ℝ (⊤ : ℕ∞) pos) :
    ContDiff ℝ (⊤ : ℕ∞) fun p ↦ detDenom μ (amp p) (pos p) := by
  rw [show (fun p ↦ detDenom μ (amp p) (pos p)) =
    fun p ↦ (1 + solitonMatrix μ (amp p) (pos p)).det by ext p; rfl]
  exact contDiff_matrix_det fun j k ↦ by
    simpa using (contDiff_const (c := (1 : Matrix (Fin N) (Fin N) ℝ) j k)).add
      (contDiff_solitonMatrix_of μ hamp hpos j k)

private lemma contDiff_detNumer_of {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {N : ℕ} (μ : Fin N → ℝ) {amp : α → Fin N → ℝ} {pos : α → ℝ}
    (hamp : ∀ j, ContDiff ℝ (⊤ : ℕ∞) fun p ↦ amp p j) (hpos : ContDiff ℝ (⊤ : ℕ∞) pos)
    (i : Fin N) : ContDiff ℝ (⊤ : ℕ∞) fun p ↦ detNumer μ (amp p) i (pos p) := by
  rw [show (fun p ↦ detNumer μ (amp p) i (pos p)) = fun p ↦
    amp p i * Real.exp (spectralRate μ i * pos p) *
      (1 + solitonDiagB μ i * solitonMatrix μ (amp p) (pos p)).det by ext p; rfl]
  refine ((hamp i).mul (Real.contDiff_exp.comp (contDiff_const.mul hpos))).mul
    (contDiff_matrix_det fun j k ↦ ?_)
  have hBM : ContDiff ℝ (⊤ : ℕ∞)
      fun p ↦ (solitonDiagB μ i * solitonMatrix μ (amp p) (pos p)) j k := by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun m _ ↦ contDiff_const.mul (contDiff_solitonMatrix_of μ hamp hpos m k)
  simpa using (contDiff_const (c := (1 : Matrix (Fin N) (Fin N) ℝ) j k)).add hBM

private lemma contDiff_solitonQVec_of {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {N : ℕ} (μ : Fin N → ℝ) (hμ_neg : ∀ j, μ j < 0) {amp : α → Fin N → ℝ} {pos : α → ℝ}
    (hamp : ∀ j, ContDiff ℝ (⊤ : ℕ∞) fun p ↦ amp p j) (hpos : ContDiff ℝ (⊤ : ℕ∞) pos)
    (i : Fin N) : ContDiff ℝ (⊤ : ℕ∞) fun p ↦ solitonQVec μ (amp p) (pos p) i := by
  have hA : ∀ j k, ContDiff ℝ (⊤ : ℕ∞)
      fun p ↦ (1 + solitonMatrix μ (amp p) (pos p)) j k := fun j k ↦ by
    simpa using (contDiff_const (c := (1 : Matrix (Fin N) (Fin N) ℝ) j k)).add
      (contDiff_solitonMatrix_of μ hamp hpos j k)
  have hinv := contDiff_matrix_inv hA (fun p ↦ (detDenom_pos hμ_neg (pos p)).ne')
  have hv : ∀ j, ContDiff ℝ (⊤ : ℕ∞) fun p ↦ solitonAuxVec μ (amp p) (pos p) j := fun j ↦ by
    rw [show (fun p ↦ solitonAuxVec μ (amp p) (pos p) j) = fun p ↦ amp p j /
      Real.sqrt (2 * spectralRate μ j) * Real.exp (spectralRate μ j * pos p) by ext p; rfl]
    exact ((hamp j).div_const _).mul (Real.contDiff_exp.comp (contDiff_const.mul hpos))
  simp only [solitonQVec_apply, Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun j _ ↦ (hinv i j).mul (hv j)

/-- Entrywise $C^\infty(\mathbb{R})$ smoothness of `solitonMatrix μ a`. -/
theorem contDiff_solitonMatrix {N : ℕ} (μ a : Fin N → ℝ) (j k : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) fun x ↦ solitonMatrix μ a x j k :=
  contDiff_solitonMatrix_of μ (amp := fun _ ↦ a) (pos := id)
    (fun _ ↦ contDiff_const) contDiff_id j k

/-- $C^\infty(\mathbb{R})$ smoothness of the common determinant denominator `detDenom μ a`. -/
theorem contDiff_detDenom {N : ℕ} (μ a : Fin N → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (detDenom μ a) :=
  contDiff_detDenom_of μ (amp := fun _ ↦ a) (pos := id) (fun _ ↦ contDiff_const) contDiff_id

/-- $C^\infty(\mathbb{R})$ smoothness of the componentwise numerator `detNumer μ a i`. -/
theorem contDiff_detNumer {N : ℕ} (μ a : Fin N → ℝ) (i : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) (detNumer μ a i) :=
  contDiff_detNumer_of μ (amp := fun _ ↦ a) (pos := id) (fun _ ↦ contDiff_const) contDiff_id i

/-- $C^\infty(\mathbb{R})$ smoothness of every component `detSolProfile μ a i` when $\mu_j < 0$. -/
theorem contDiff_detSolProfile {N : ℕ} {μ : Fin N → ℝ} (a : Fin N → ℝ)
    (hμ_neg : ∀ j, μ j < 0) (i : Fin N) : ContDiff ℝ (⊤ : ℕ∞) (detSolProfile μ a i) := by
  rw [show detSolProfile μ a i = fun x ↦ detNumer μ a i x / detDenom μ a x by ext x; rfl]
  exact (contDiff_detNumer μ a i).div (contDiff_detDenom μ a) fun x ↦ (detDenom_pos hμ_neg x).ne'

/-- $C^\infty(\mathbb{R})$ smoothness of every component `solitonQVec μ a · i` when $\mu_j < 0$. -/
theorem contDiff_solitonQVec {N : ℕ} {μ : Fin N → ℝ} (a : Fin N → ℝ)
    (hμ_neg : ∀ j, μ j < 0) (i : Fin N) : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ solitonQVec μ a x i) :=
  contDiff_solitonQVec_of μ hμ_neg (amp := fun _ ↦ a) (pos := id) (fun _ ↦ contDiff_const)
    contDiff_id i

/-- Joint $C^\infty(\mathbb{R} \times \mathbb{R})$ smoothness of $(t, x) \mapsto
U_i^{\mathrm{update}(a, k, t)}(x)$ when $\mu_j < 0$. -/
theorem contDiff_detSolProfile_update {N : ℕ} {μ : Fin N → ℝ} (a : Fin N → ℝ)
    (hμ_neg : ∀ j, μ j < 0) (k i : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ ↦ detSolProfile μ (Function.update a k p.1) i p.2 := by
  have hamp : ∀ j, ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ ↦ Function.update a k p.1 j := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simp [contDiff_fst]
    · simp [hjk, contDiff_const]
  rw [show (fun p : ℝ × ℝ ↦ detSolProfile μ (Function.update a k p.1) i p.2) = fun p : ℝ × ℝ ↦
      detNumer μ (Function.update a k p.1) i p.2 / detDenom μ (Function.update a k p.1) p.2 by
    ext p; rfl]
  exact (contDiff_detNumer_of μ (amp := fun p : ℝ × ℝ ↦ Function.update a k p.1)
    (pos := Prod.snd) hamp contDiff_snd i).div
    (contDiff_detDenom_of μ (amp := fun p : ℝ × ℝ ↦ Function.update a k p.1)
      (pos := Prod.snd) hamp contDiff_snd) fun p ↦ (detDenom_pos hμ_neg p.2).ne'

/-- $C^\infty(\mathbb{R})$ smoothness in parameter $a_k$ of $t \mapsto
q_i^{\mathrm{update}(a, k, t)}(x)$ at fixed $x \in \mathbb{R}$. -/
theorem contDiff_solitonQVec_update {N : ℕ} {μ : Fin N → ℝ} (a : Fin N → ℝ)
    (hμ_neg : ∀ j, μ j < 0) (k i : Fin N) (x : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ solitonQVec μ (Function.update a k t) x i := by
  have hamp : ∀ j, ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ Function.update a k t j := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; rw [show (fun t : ℝ ↦ Function.update a j t j) = id by ext t; simp]
      exact contDiff_id
    · simp [hjk, contDiff_const]
  exact contDiff_solitonQVec_of μ hμ_neg (amp := Function.update a k) (pos := fun _ ↦ x) hamp
    contDiff_const i

private lemma hasDerivAt_solitonAuxVec {N : ℕ} (μ a : Fin N → ℝ) (j : Fin N) (x : ℝ) :
    HasDerivAt (fun t ↦ solitonAuxVec μ a t j) (spectralRate μ j * solitonAuxVec μ a x j) x := by
  rw [show (fun t ↦ solitonAuxVec μ a t j) = fun t ↦
      a j / Real.sqrt (2 * spectralRate μ j) * Real.exp (spectralRate μ j * t) by ext t; rfl]
  have h1 : HasDerivAt (fun t : ℝ ↦ spectralRate μ j * t) (spectralRate μ j) x :=
    ((hasDerivAt_id x).const_mul (spectralRate μ j)).congr_deriv (mul_one _)
  exact (((Real.hasDerivAt_exp (spectralRate μ j * x)).comp x h1).const_mul _).congr_deriv
    (by simp only [solitonAuxVec_apply]; ring)

private lemma hasDerivAt_solitonMatrix {N : ℕ} {μ : Fin N → ℝ} (a : Fin N → ℝ)
    (hμ_neg : ∀ m, μ m < 0) (j k : Fin N) (x : ℝ) :
    HasDerivAt (fun t ↦ solitonMatrix μ a t j k)
      (solitonAuxVec μ a x j * solitonAuxVec μ a x k) x := by
  rw [show (fun t ↦ solitonMatrix μ a t j k) = fun t ↦ solitonAuxVec μ a t j *
    solitonAuxVec μ a t k / (spectralRate μ j + spectralRate μ k) by
    ext t; exact solitonMatrix_apply_eq_auxVec hμ_neg t j k]
  have hne : spectralRate μ j + spectralRate μ k ≠ 0 :=
    (add_pos (spectralRate_pos hμ_neg j) (spectralRate_pos hμ_neg k)).ne'
  refine (((hasDerivAt_solitonAuxVec μ a j x).mul (hasDerivAt_solitonAuxVec μ a k x)).div_const
    (spectralRate μ j + spectralRate μ k)).congr_deriv ?_
  rw [show spectralRate μ j * solitonAuxVec μ a x j * solitonAuxVec μ a x k +
      solitonAuxVec μ a x j * (spectralRate μ k * solitonAuxVec μ a x k) =
      (solitonAuxVec μ a x j * solitonAuxVec μ a x k) * (spectralRate μ j + spectralRate μ k) by
    ring, mul_div_cancel_right₀ _ hne]

/-- Spatial derivative $(I + M(x))'_{jk} = v_j(x) v_k(x)$ rank-one identity. -/
theorem hasDerivAt_one_add_solitonMatrix {N : ℕ} {μ : Fin N → ℝ} (a : Fin N → ℝ)
    (hμ_neg : ∀ m, μ m < 0) (j k : Fin N) (x : ℝ) :
    HasDerivAt (fun y ↦ (1 + solitonMatrix μ a y) j k)
      (solitonAuxVec μ a x j * solitonAuxVec μ a x k) x :=
  ((hasDerivAt_const x ((1 : Matrix (Fin N) (Fin N) ℝ) j k)).add
    (hasDerivAt_solitonMatrix a hμ_neg j k x)).congr_deriv (zero_add _)

/-- First-order linear system $(I + M(x)) q'(x) = (\mathrm{diag}(\eta) - (v(x) \cdot q(x)) I) v(x)$
satisfied by `solitonQVec`. -/
theorem deriv_solitonQVec_system {N : ℕ} {μ : Fin N → ℝ} (a : Fin N → ℝ)
    (hμ_neg : ∀ m, μ m < 0) (x : ℝ) :
    let v := solitonAuxVec μ a; let q := solitonQVec μ a
    let q' := fun t j ↦ deriv (fun y ↦ q y j) t; let s := fun t ↦ v t ⬝ᵥ q t
    (1 + solitonMatrix μ a x) *ᵥ q' x =
      (Matrix.diagonal (spectralRate μ) - s x • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ v x := by
  intro v q q' s; ext j
  have hid : (∑ k : Fin N, (fun y ↦ (1 + solitonMatrix μ a y) j k) * (fun y ↦ q y k)) =
      fun y ↦ v y j := by
    ext y; simpa only [Finset.sum_apply, Pi.mul_apply, Matrix.mulVec, dotProduct] using
      congrFun (one_add_solitonMatrix_mulVec_solitonQVec hμ_neg y) j
  have hL := HasDerivAt.sum (u := Finset.univ) fun k _ ↦
    (hasDerivAt_one_add_solitonMatrix a hμ_neg j k x).mul
      ((contDiff_solitonQVec a hμ_neg k).differentiable (by simp) x).hasDerivAt
  have hR : HasDerivAt (∑ k : Fin N, (fun y ↦ (1 + solitonMatrix μ a y) j k) * (fun y ↦ q y k))
      (spectralRate μ j * v x j) x := by rw [hid]; exact hasDerivAt_solitonAuxVec μ a j x
  have hderiv_eq := hL.unique hR
  have hs_sum : ∑ k : Fin N, v x j * v x k * q x k = s x * v x j := by
    dsimp only [s, dotProduct]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_add_distrib, hs_sum] at hderiv_eq
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  change ∑ k : Fin N, (1 + solitonMatrix μ a x) j k * q' x k = _; linarith

private lemma deriv_deriv_solitonQVec_system {N : ℕ} {μ : Fin N → ℝ} (a : Fin N → ℝ)
    (hμ_neg : ∀ m, μ m < 0) (x : ℝ) :
    let q := solitonQVec μ a; let q'' := fun j ↦ deriv (deriv (fun y ↦ q y j)) x
    let r := ∑ j : Fin N, spectralRate μ j * (q x j) ^ 2
    q'' = (Matrix.diagonal (fun j ↦ spectralRate μ j ^ 2) *ᵥ q x) - (4 * r) • q x := by
  intro q q'' r; let η := spectralRate μ; let v := solitonAuxVec μ a
  let M := solitonMatrix μ a; let A := fun y ↦ 1 + M y
  let q' : ℝ → Fin N → ℝ := fun y j ↦ deriv (fun t ↦ q t j) y
  let s : ℝ → ℝ := fun y ↦ v y ⬝ᵥ q y
  have hq_cinf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ q y k) := contDiff_solitonQVec a hμ_neg
  have hq'_diff : ∀ k y, DifferentiableAt ℝ (fun t ↦ q' t k) y := fun k y ↦
    ((show ContDiff ℝ 2 (fun y ↦ q y k) from
      (hq_cinf k).of_le (by simp))).deriv'.differentiable one_ne_zero y
  have hs_deriv : HasDerivAt s (∑ k : Fin N, (η k * v x k * q x k + v x k * q' x k)) x := by
    rw [show s = ∑ k : Fin N, (fun y ↦ v y k) * (fun y ↦ q y k) by ext y; simp [s, dotProduct]]
    exact HasDerivAt.sum (u := Finset.univ) fun k _ ↦
      (hasDerivAt_solitonAuxVec μ a k x).mul ((hq_cinf k).differentiable (by simp) x).hasDerivAt
  have hqLq : q x ⬝ᵥ (Matrix.diagonal η *ᵥ v x) = r + s x ^ 2 / 2 := by
    have hAq : v x = q x + M x *ᵥ q x := by
      have h := one_add_solitonMatrix_mulVec_solitonQVec (a := a) hμ_neg x
      rw [Matrix.add_mulVec, Matrix.one_mulVec] at h; exact h.symm
    have hcomm : q x ⬝ᵥ (Matrix.diagonal η *ᵥ (M x *ᵥ q x)) = s x ^ 2 / 2 := by
      have hdot : q x ⬝ᵥ (Matrix.diagonal η *ᵥ (M x *ᵥ q x)) =
          ∑ j : Fin N, ∑ k : Fin N, η j * M x j k * q x j * q x k := by
        rw [dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hswap : ∑ j : Fin N, ∑ k : Fin N, η j * M x j k * q x j * q x k =
          ∑ j : Fin N, ∑ k : Fin N, η k * M x j k * q x j * q x k := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun j _ ↦ ?_
        have hsym : M x k j = M x j k := by
          simpa [M] using congrFun (congrFun (solitonMatrix_transpose μ a x) j) k
        rw [hsym]; ring
      have hs_sq : s x ^ 2 = ∑ j : Fin N, ∑ k : Fin N, v x j * q x j * v x k * q x k := by
        dsimp only [s, dotProduct]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 : 2 * (q x ⬝ᵥ (Matrix.diagonal η *ᵥ (M x *ᵥ q x))) = s x ^ 2 := by
        calc 2 * (q x ⬝ᵥ (Matrix.diagonal η *ᵥ (M x *ᵥ q x)))
            = (∑ j : Fin N, ∑ k : Fin N, η j * M x j k * q x j * q x k) +
                ∑ j : Fin N, ∑ k : Fin N, η k * M x j k * q x j * q x k := by
              rw [hdot, two_mul]; conv_lhs => arg 2; rw [hswap]
          _ = ∑ j : Fin N, ∑ k : Fin N, (η j + η k) * M x j k * q x j * q x k := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
                rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ j : Fin N, ∑ k : Fin N, v x j * q x j * v x k * q x k := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
              have hne : η j + η k ≠ 0 :=
                (add_pos (spectralRate_pos hμ_neg j) (spectralRate_pos hμ_neg k)).ne'
              rw [show M x j k = v x j * v x k / (η j + η k) from
                solitonMatrix_apply_eq_auxVec hμ_neg x j k]; field_simp [hne]
          _ = s x ^ 2 := hs_sq.symm
      linarith
    have hr_def : q x ⬝ᵥ (Matrix.diagonal η *ᵥ q x) = r := by
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun j _ ↦ by
        change q x j * (η j * q x j) = η j * q x j ^ 2; ring
    rw [hAq, Matrix.mulVec_add, dotProduct_add, hr_def, hcomm]
  have hvq' : v x ⬝ᵥ q' x = r - s x ^ 2 / 2 := by
    have hqA : q x ᵥ* A x = v x := by
      have hsymA : (A x)ᵀ = A x := by simp [A, M]
      rw [← Matrix.mulVec_transpose, hsymA]; exact one_add_solitonMatrix_mulVec_solitonQVec hμ_neg x
    have hmul := congrArg (fun z ↦ q x ⬝ᵥ z) (deriv_solitonQVec_system a hμ_neg x)
    change q x ⬝ᵥ (A x *ᵥ q' x) =
      q x ⬝ᵥ ((Matrix.diagonal η - s x • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ v x) at hmul
    rw [Matrix.dotProduct_mulVec, hqA, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hqLq,
      show q x ⬝ᵥ v x = s x from dotProduct_comm _ _] at hmul; linarith
  have hs' : deriv s x = 2 * r := by
    rw [hs_deriv.deriv, Finset.sum_add_distrib]
    have h1 : ∑ k : Fin N, η k * v x k * q x k = q x ⬝ᵥ (Matrix.diagonal η *ᵥ v x) := by
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, show ∑ k : Fin N, v x k * q' x k = v x ⬝ᵥ q' x from rfl, hqLq, hvq']; ring
  have hAq'' : A x *ᵥ q'' = Matrix.diagonal (fun j ↦ η j ^ 2) *ᵥ v x -
      s x • (Matrix.diagonal η *ᵥ v x) - (3 * r - s x ^ 2 / 2) • v x := by
    ext j
    have hid : (∑ k : Fin N, (fun y ↦ A y j k) * (fun y ↦ q' y k)) =
        fun y ↦ (η j - s y) * v y j := by
      ext y; have hy := congrFun (deriv_solitonQVec_system a hμ_neg y) j
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hy
      simp only [Finset.sum_apply, Pi.mul_apply, Matrix.mulVec, dotProduct, A, M, η, v, q', s]
        at hy ⊢; rw [hy]; ring
    have hL := HasDerivAt.sum (u := Finset.univ) fun k _ ↦
      (hasDerivAt_one_add_solitonMatrix a hμ_neg j k x).mul (hq'_diff k x).hasDerivAt
    have hR : HasDerivAt (∑ k : Fin N, (fun y ↦ A y j k) * (fun y ↦ q' y k))
        (-deriv s x * v x j + (η j - s x) * (η j * v x j)) x := by
      rw [hid]; exact (((hasDerivAt_const x (η j)).sub hs_deriv.differentiableAt.hasDerivAt).mul
        (hasDerivAt_solitonAuxVec μ a j x)).congr_deriv (by simp only [Pi.sub_apply, η, v]; ring)
    have heq := hL.unique hR
    have hvq'_sum : ∑ k : Fin N, v x j * v x k * q' x k = v x j * (v x ⬝ᵥ q' x) := by
      dsimp only [dotProduct]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_add_distrib, hvq'_sum, hvq', hs'] at heq
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Matrix.mulVec_diagonal,
      Matrix.mulVec_diagonal, smul_eq_mul, smul_eq_mul]
    change ∑ k : Fin N, A x j k * q'' k = _; linarith
  have hArhs : A x *ᵥ (Matrix.diagonal (fun j ↦ η j ^ 2) *ᵥ q x - (4 * r) • q x) =
      Matrix.diagonal (fun j ↦ η j ^ 2) *ᵥ v x - s x • (Matrix.diagonal η *ᵥ v x) -
        (3 * r - s x ^ 2 / 2) • v x := by
    let D2 := Matrix.diagonal (fun j : Fin N ↦ η j ^ 2)
    have hAq : A x *ᵥ q x = v x := one_add_solitonMatrix_mulVec_solitonQVec hμ_neg x
    have hcomm_vec : (D2 * M x - M x * D2) *ᵥ q x =
        s x • (Matrix.diagonal η *ᵥ v x) - (r + s x ^ 2 / 2) • v x := by
      ext j
      have hcomp : ((D2 * M x - M x * D2) *ᵥ q x) j =
          ∑ k : Fin N, (η j ^ 2 - η k ^ 2) * M x j k * q x k := by
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.diagonal_mul,
          Matrix.mul_diagonal, D2]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hterm : ∀ k : Fin N, (η j ^ 2 - η k ^ 2) * M x j k * q x k =
          η j * v x j * (v x k * q x k) - v x j * (q x k * (η k * v x k)) := fun k ↦ by
        have hne : η j + η k ≠ 0 :=
          (add_pos (spectralRate_pos hμ_neg j) (spectralRate_pos hμ_neg k)).ne'
        rw [show M x j k = v x j * v x k / (η j + η k) from
          solitonMatrix_apply_eq_auxVec hμ_neg x j k]; field_simp [hne]; ring
      rw [hcomp]; simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hqLv_sum : ∑ k : Fin N, q x k * (η k * v x k) = q x ⬝ᵥ (Matrix.diagonal η *ᵥ v x) := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
      rw [hqLv_sum, hqLq]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
      change η j * v x j * s x - v x j * (r + s x ^ 2 / 2) = _; ring
    have hmat : A x * D2 = D2 * A x - (D2 * M x - M x * D2) := by
      rw [show A x = 1 + M x from rfl, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one]; abel
    have hsplit : A x *ᵥ (D2 *ᵥ q x) = D2 *ᵥ v x - (D2 * M x - M x * D2) *ᵥ q x := by
      rw [Matrix.mulVec_mulVec, hmat, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hAq]
    change A x *ᵥ (D2 *ᵥ q x - (4 * r) • q x) = _
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAq, hsplit, hcomm_vec]
    ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  exact (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_one_add_solitonMatrix hμ_neg x))
    (hAq''.trans hArhs.symm)

/-- Classical pointwise NLS verification for `detSolProfile μ a` on $\mathbb{R}$. -/
theorem isClassicalNLSSolution_detSolProfile {N : ℕ} {μ : Fin N → ℝ} (a : Fin N → ℝ)
    (hμ_neg : ∀ j, μ j < 0) : IsClassicalNLSSolution μ (detSolProfile μ a) := by
  rw [isClassicalNLSSolution_iff]
  refine ⟨fun i ↦ (contDiff_detSolProfile a hμ_neg i).of_le (by simp), fun i x ↦ ?_⟩
  have hq_eq : detSolProfile μ a i = fun y ↦
      Real.sqrt (2 * spectralRate μ i) * solitonQVec μ a y i := by
    ext y; exact detSolProfile_eq_sqrt_mul_solitonQVec hμ_neg i y
  have hd2 : iteratedDeriv 2 (detSolProfile μ a i) x =
      Real.sqrt (2 * spectralRate μ i) * deriv (deriv (fun y ↦ solitonQVec μ a y i)) x := by
    rw [hq_eq, iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (fun y ↦ Real.sqrt (2 * spectralRate μ i) * solitonQVec μ a y i) =
        fun y ↦ Real.sqrt (2 * spectralRate μ i) * deriv (fun t ↦ solitonQVec μ a t i) y := by
      ext y; exact deriv_const_mul _ ((contDiff_solitonQVec a hμ_neg i).differentiable (by simp) y)
    rw [h1]; exact deriv_const_mul _ ((show ContDiff ℝ 2 (fun y ↦ solitonQVec μ a y i) from
      (contDiff_solitonQVec a hμ_neg i).of_le (by simp)).deriv'.differentiable one_ne_zero x)
  have hq'' := congrFun (deriv_deriv_solitonQVec_system a hμ_neg x) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal] at hq''
  have hS : nlsDensity (detSolProfile μ a) x =
      2 * ∑ j : Fin N, spectralRate μ j * (solitonQVec μ a x j) ^ 2 := by
    rw [nlsDensity_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [detSolProfile_eq_sqrt_mul_solitonQVec hμ_neg j x, mul_pow,
      Real.sq_sqrt (by linarith [spectralRate_pos hμ_neg j])]; ring
  rw [hd2, hq'', hS, detSolProfile_eq_sqrt_mul_solitonQVec hμ_neg i x,
    spectralRate_sq hμ_neg i]; ring

/-! ### Section 5: Coercivity and resolvent norm bounds -/

/-- Squared Euclidean norm lower bound $c_0^2 \|w\|^2 \le \|A w\|^2$ from quadratic coercivity
$c_0 \|w\|^2 \le \langle w, A w \rangle$. -/
theorem dotProduct_self_le_of_coercive {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hA : ∀ w : Fin N → ℝ, c₀ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w)) (w : Fin N → ℝ) :
    c₀ ^ 2 * (w ⬝ᵥ w) ≤ (A *ᵥ w) ⬝ᵥ (A *ᵥ w) := by
  let u := A *ᵥ w
  have hsq : 0 ≤ (u - c₀ • w) ⬝ᵥ (u - c₀ • w) := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hexp : (u - c₀ • w) ⬝ᵥ (u - c₀ • w) =
      u ⬝ᵥ u - 2 * c₀ * (w ⬝ᵥ u) + c₀ ^ 2 * (w ⬝ᵥ w) := by
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm u w]; ring
  have hmul : c₀ ^ 2 * (w ⬝ᵥ w) ≤ c₀ * (w ⬝ᵥ u) := by
    rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left (hA w) hc₀.le
  linarith

/-- Uniform positive quadratic coercivity of the Cauchy Gram matrix $((\eta_j + \eta_k)^{-1})$
when $N \ge 1$ and $\mu_1 < \dots < \mu_N < 0$. -/
theorem exists_pos_coercive_cauchyMatrix {N : ℕ} {μ : Fin N → ℝ}
    (hne : (Finset.univ : Finset (Fin N)).Nonempty)
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ j, μ j < 0) :
    ∃ c₀ > 0, ∀ w : Fin N → ℝ,
      c₀ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Matrix.cauchyMatrix (spectralRate μ) (spectralRate μ) *ᵥ w) := by
  have hC := posDef_cauchyMatrix_spectralRate hμ_mono hμ_neg
  let H := hC.isHermitian; let c₀ := Finset.univ.inf' hne H.eigenvalues
  have hc₀ : 0 < c₀ := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' hne H.eigenvalues
    dsimp only [c₀]; rw [hj₀]; exact hC.eigenvalues_pos j₀
  refine ⟨c₀, hc₀, fun w ↦ ?_⟩
  let U : Matrix (Fin N) (Fin N) ℝ := (H.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let y : Fin N → ℝ := Uᴴ *ᵥ w
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have hUT : Uᴴ = Uᵀ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hy_vec : y = w ᵥ* U := by dsimp only [y]; rw [hUT]; exact Matrix.mulVec_transpose U w
  have hyy : y ⬝ᵥ y = w ⬝ᵥ w := by
    calc y ⬝ᵥ y = (w ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ w) := by rw [← hy_vec]
      _ = w ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ w)) := (Matrix.dotProduct_mulVec w U (Uᴴ *ᵥ w)).symm
      _ = w ⬝ᵥ ((U * Uᴴ) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
      _ = w ⬝ᵥ w := by rw [hUU, Matrix.one_mulVec]
  have hC_spec : Matrix.cauchyMatrix (spectralRate μ) (spectralRate μ) =
      U * Matrix.diagonal H.eigenvalues * Uᴴ := by
    conv_lhs => rw [H.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp [U, Matrix.star_eq_conjTranspose]
  have hquad : w ⬝ᵥ (Matrix.cauchyMatrix (spectralRate μ) (spectralRate μ) *ᵥ w) =
      ∑ j : Fin N, H.eigenvalues j * y j ^ 2 := by
    conv_lhs => rw [hC_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← hy_vec]
    simp only [y, dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad, ← hyy, dotProduct, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← sq]; exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (sq_nonneg _)

/-- Contraction bound $\|(I + M(x))^{-1} u\|_2^2 \le \|u\|_2^2$ for all $a$, $u$, and $x$ when
$\mu_j < 0$. -/
theorem normSq_inv_one_add_solitonMatrix_mulVec_le {N : ℕ} {μ : Fin N → ℝ}
    (a : Fin N → ℝ) (hμ_neg : ∀ j, μ j < 0) (u : Fin N → ℝ) (x : ℝ) :
    ((1 + solitonMatrix μ a x)⁻¹ *ᵥ u) ⬝ᵥ ((1 + solitonMatrix μ a x)⁻¹ *ᵥ u) ≤ u ⬝ᵥ u := by
  let A := 1 + solitonMatrix μ a x
  have hAw : A *ᵥ (A⁻¹ *ᵥ u) = u := by
    have hunit : IsUnit A.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_solitonMatrix hμ_neg x)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hcoerc : ∀ z : Fin N → ℝ, 1 * (z ⬝ᵥ z) ≤ z ⬝ᵥ (A *ᵥ z) := fun z ↦ by
    have hpsd := (posSemidef_solitonMatrix (a := a) hμ_neg x).dotProduct_mulVec_nonneg z
    simp only [star_trivial] at hpsd
    rw [show A = 1 + solitonMatrix μ a x from rfl, Matrix.add_mulVec, Matrix.one_mulVec,
      dotProduct_add, one_mul]; linarith
  simpa only [one_pow, one_mul, hAw] using
    dotProduct_self_le_of_coercive zero_lt_one hcoerc (A⁻¹ *ᵥ u)

end Papers.arxiv_2606_16544
