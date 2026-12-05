module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiale Tang and Bin Zhu,
"Line Spectral Estimation Using a G-Filter: Atomic Norm Minimization with Multiple Output Vectors",
arXiv:2601.18279 (v1), https://arxiv.org/abs/2601.18279.
Original paper copyright (c) 2026 Jiale Tang and Bin Zhu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See Papers/arxiv_2601_18279/README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Papers.arxiv_2601_18279.MatrixFactorization
public import Papers.arxiv_2601_18279.SignalModel

import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Spectral Measure Covariance Operator and G-Filter Covariance Subspace

This module formalizes the spectral measure covariance operator $\Gamma$ and the forward linear
subspace inclusion (`\eqref{state_cov_mat}` and `\eqref{equal_constraint}`, Ferrante--Ramponi--
Ticozzi 2012 Prop. 3.2) from Section 3.2 of `arXiv:2601.18279v1`.

## Main declarations

- `gFilterCovarianceOp`, `gFilterCovarianceOp_def`, `gFilterCovarianceOp_apply`,
  `gFilterSignedCovarianceOp`, `gFilterSignedCovarianceOp_def`,
  `gFilterDensityCovarianceOp`, `gFilterDensityCovarianceOp_def`,
  `gFilterDensityCovarianceOp_apply`.
- `posSemidef_gFilterCovarianceOp`, `isHermitian_gFilterCovarianceOp`,
  `gFilterCovarianceOp_sum_dirac`,
  `exists_finite_measures_gFilterDensityCovarianceOp_eq_signed`.
- `IsGFilterCovarianceSubspace`, `isGFilterCovarianceSubspace_def`,
  `isGFilterCovarianceSubspace_iff`.
- `gFilterFreqVec_mul_conjTranspose_sub_conj`,
  `one_sub_rankOneProj_mul_gFilterFreqVec_sub_conj_mul_one_sub_rankOneProj`,
  `isGFilterCovarianceSubspace_gFilterCovarianceOp`,
  `isGFilterCovarianceSubspace_gFilterSignedCovarianceOp`.

## Source correspondence

Corresponds to Section 3.2 (`\label{subsec_C-F dep}`, lines 402–420) of `arXiv:2601.18279v1`:
- `\eqref{state_cov_mat}`: `gFilterCovarianceOp`, `gFilterSignedCovarianceOp`,
  `gFilterDensityCovarianceOp`, `posSemidef_gFilterCovarianceOp`, `gFilterCovarianceOp_sum_dirac`,
  `exists_finite_measures_gFilterDensityCovarianceOp_eq_signed`.
- `\eqref{equal_constraint}`: `IsGFilterCovarianceSubspace`,
  `gFilterFreqVec_mul_conjTranspose_sub_conj`,
  `one_sub_rankOneProj_mul_gFilterFreqVec_sub_conj_mul_one_sub_rankOneProj`,
  `isGFilterCovarianceSubspace_gFilterCovarianceOp`,
  `isGFilterCovarianceSubspace_gFilterSignedCovarianceOp`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Topology MeasureTheory Matrix
open scoped MatrixOrder ComplexOrder NNReal

namespace Papers.arxiv_2601_18279

/-! ### Helper lemmas -/

private lemma norm_exp_I_mul_ofReal'' (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

private lemma exp_I_mul_star_self (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) * star (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, norm_exp_I_mul_ofReal'', one_pow,
    Complex.ofReal_one]

private lemma integrableOn_finset_sum_complex {ι : Type*} (t : Finset ι)
    {g : ι → ℝ → ℂ} {s : Set ℝ} {μ : Measure ℝ}
    (hg : ∀ i ∈ t, IntegrableOn (g i) s μ) :
    IntegrableOn (fun θ ↦ ∑ i ∈ t, g i θ) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun θ ↦ ∑ i ∈ insert a t, g i θ) = fun θ ↦ g a θ + ∑ i ∈ t, g i θ :=
      funext fun θ ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex {ι : Type*} (t : Finset ι)
    {g : ι → ℝ → ℂ} {s : Set ℝ} {μ : Measure ℝ}
    (hg : ∀ i ∈ t, IntegrableOn (g i) s μ) :
    (∫ θ in s, ∑ i ∈ t, g i θ ∂μ) = ∑ i ∈ t, ∫ θ in s, g i θ ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun θ ↦ ∑ i ∈ insert a t, g i θ) = fun θ ↦ g a θ + ∑ i ∈ t, g i θ :=
      funext fun θ ↦ Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha,
      integral_add (hg a (Finset.mem_insert_self a t))
        (integrableOn_finset_sum_complex t fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma mul_vecMulVec_star_mul_conjTranspose' {m p : Type*} [Fintype m]
    (M : Matrix p m ℂ) (v : m → ℂ) :
    M * Matrix.vecMulVec v (star v) * Mᴴ = Matrix.vecMulVec (M *ᵥ v) (star (M *ᵥ v)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma posSemidef_ofReal_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) :
    ((c : ℂ) • M).PosSemidef := by
  have heq : (c : ℂ) • M = ((Real.sqrt c : ℂ) • 1) * M * ((Real.sqrt c : ℂ) • 1)ᴴ := by
    rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  exact heq ▸ hM.mul_mul_conjTranspose_same ((Real.sqrt c : ℂ) • 1)

private lemma integrableOn_gFilterFreqVec_entry {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsComplexSchurStable A) (b : Fin n → ℂ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (i j : Fin n) :
    IntegrableOn (fun θ ↦ gFilterFreqVec A b θ i * star (gFilterFreqVec A b θ j))
      (Set.Ico (0 : ℝ) (2 * Real.pi)) μ := by
  have hg := hA.continuous_gFilterFreqVec b
  have hcont : Continuous (fun θ ↦ gFilterFreqVec A b θ i * star (gFilterFreqVec A b θ j)) :=
    ((continuous_apply i).comp hg).mul ((continuous_apply j).comp hg).star
  exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

private lemma gFilterMatrix_mul_diagonal_mul_conjTranspose_eq_sum {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) (θ : Fin r → ℝ) (ρ : Fin r → ℝ) :
    gFilterMatrix A b θ * Matrix.diagonal (Complex.ofReal ∘ ρ) * (gFilterMatrix A b θ)ᴴ =
      ∑ k : Fin r, (ρ k : ℂ) •
        Matrix.vecMulVec (gFilterFreqVec A b (θ k)) (star (gFilterFreqVec A b (θ k))) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    gFilterMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp [mul_assoc, mul_left_comm]
  · intro l _ hlk; simp [hlk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private lemma one_sub_rankOneProj_mul_vecMulVec_left {n : ℕ} (b v : Fin n → ℂ) :
    (1 - rankOneProj b) * Matrix.vecMulVec b (star v) = 0 := by
  ext i j
  have hrow : ((1 - rankOneProj b) *ᵥ b) i = 0 := by rw [one_sub_rankOneProj_mulVec_self]; rfl
  calc ((1 - rankOneProj b) * Matrix.vecMulVec b (star v)) i j
      = (∑ k : Fin n, (1 - rankOneProj b) i k * b k) * star (v j) := by
          simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul, mul_assoc]
    _ = ((1 - rankOneProj b) *ᵥ b) i * star (v j) := rfl
    _ = 0 := by rw [hrow, zero_mul]

private lemma vecMulVec_mul_one_sub_rankOneProj_right {n : ℕ} (u b : Fin n → ℂ) :
    Matrix.vecMulVec u (star b) * (1 - rankOneProj b) = 0 := by
  have hconj := congrArg Matrix.conjTranspose (one_sub_rankOneProj_mul_vecMulVec_left b u)
  rw [conjTranspose_mul, (isHermitian_one_sub_rankOneProj b).eq, conjTranspose_zero] at hconj
  have heq : (Matrix.vecMulVec b (star u))ᴴ = Matrix.vecMulVec u (star b) := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  rwa [heq] at hconj

/-! ### 1. Spectral measure covariance operator $\Gamma$ -/

section SpectralCovarianceOperator

/-- Spectral measure covariance operator
$\Gamma(A, \mathbf{b}, \mu) = \frac{1}{2\pi} \int_{[0, 2\pi)} G(e^{i\theta}) G(e^{i\theta})^* \,
\mathrm{d}\mu(\theta)$ of a G-filter. -/
def gFilterCovarianceOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (μ : Measure ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) •
    Matrix.of fun i j ↦
      ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
        gFilterFreqVec A b θ i * star (gFilterFreqVec A b θ j) ∂μ

/-- Definitional unfolding of `gFilterCovarianceOp`. -/
theorem gFilterCovarianceOp_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (μ : Measure ℝ) :
    gFilterCovarianceOp A b μ =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) •
        Matrix.of fun i j ↦
          ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
            gFilterFreqVec A b θ i * star (gFilterFreqVec A b θ j) ∂μ := rfl

@[simp, grind =] theorem gFilterCovarianceOp_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n → ℂ) (μ : Measure ℝ) (i j : Fin n) :
    gFilterCovarianceOp A b μ i j =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
          gFilterFreqVec A b θ i * star (gFilterFreqVec A b θ j) ∂μ := rfl

/-- Signed spectral measure covariance operator
$\Gamma(A, \mathbf{b}, \mu_1 - \mu_2) = \Gamma(A, \mathbf{b}, \mu_1) -
\Gamma(A, \mathbf{b}, \mu_2)$ for a Jordan decomposition $\mu_1 - \mu_2$. -/
def gFilterSignedCovarianceOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (μ₁ μ₂ : Measure ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  gFilterCovarianceOp A b μ₁ - gFilterCovarianceOp A b μ₂

/-- Definitional unfolding of `gFilterSignedCovarianceOp`. -/
theorem gFilterSignedCovarianceOp_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (μ₁ μ₂ : Measure ℝ) :
    gFilterSignedCovarianceOp A b μ₁ μ₂ =
      gFilterCovarianceOp A b μ₁ - gFilterCovarianceOp A b μ₂ := rfl

/-- Absolutely continuous spectral density covariance operator
$\frac{1}{2\pi} \int_{[0, 2\pi)} \Phi(\theta) G(e^{i\theta}) G(e^{i\theta})^* \,
\mathrm{d}\theta$ for a real-valued power spectral density $\Phi : \mathbb{R} \to \mathbb{R}$. -/
def gFilterDensityCovarianceOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (Φ : ℝ → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) •
    Matrix.of fun i j ↦
      ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
        (Φ θ : ℂ) * (gFilterFreqVec A b θ i * star (gFilterFreqVec A b θ j))

/-- Definitional unfolding of `gFilterDensityCovarianceOp`. -/
theorem gFilterDensityCovarianceOp_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (Φ : ℝ → ℝ) :
    gFilterDensityCovarianceOp A b Φ =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) •
        Matrix.of fun i j ↦
          ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
            (Φ θ : ℂ) * (gFilterFreqVec A b θ i * star (gFilterFreqVec A b θ j)) := rfl

@[simp, grind =] theorem gFilterDensityCovarianceOp_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n → ℂ) (Φ : ℝ → ℝ) (i j : Fin n) :
    gFilterDensityCovarianceOp A b Φ i j =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
          (Φ θ : ℂ) * (gFilterFreqVec A b θ i * star (gFilterFreqVec A b θ j)) := rfl

/-- The covariance matrix $\Gamma(A, \mathbf{b}, \mu)$ is positive semidefinite for any
Schur-stable $A$ and finite nonnegative spectral measure $\mu$. -/
theorem posSemidef_gFilterCovarianceOp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsComplexSchurStable A) (b : Fin n → ℂ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (gFilterCovarianceOp A b μ).PosSemidef := by
  let s : Set ℝ := Set.Ico (0 : ℝ) (2 * Real.pi)
  let f : Fin n → Fin n → ℝ → ℂ :=
    fun i j θ ↦ gFilterFreqVec A b θ i * star (gFilterFreqVec A b θ j)
  have hall : ∀ i j : Fin n, IntegrableOn (f i j) s μ :=
    integrableOn_gFilterFreqVec_entry hA b μ
  rw [gFilterCovarianceOp_def]
  refine posSemidef_ofReal_smul (by positivity) ?_
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
    rw [← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ico fun θ _ ↦ ?_
    simp [mul_comm]
  · have hint_row : ∀ i : Fin n, IntegrableOn (fun θ ↦ ∑ j : Fin n, f i j θ * x j) s μ :=
      fun i ↦ integrableOn_finset_sum_complex _ fun j _ ↦ (hall i j).mul_const (x j)
    have hint_tot : IntegrableOn
        (fun θ ↦ ∑ i : Fin n, star (x i) * ∑ j : Fin n, f i j θ * x j) s μ :=
      integrableOn_finset_sum_complex _ fun i _ ↦ (hint_row i).const_mul (star (x i))
    have hquad : star x ⬝ᵥ ((Matrix.of fun i j ↦ ∫ θ in s, f i j θ ∂μ) *ᵥ x) =
        ∫ θ in s, ∑ i : Fin n, star (x i) * ∑ j : Fin n, f i j θ * x j ∂μ := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
      rw [integral_finset_sum_complex _ fun i _ ↦ (hint_row i).const_mul (star (x i))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul,
        integral_finset_sum_complex _ fun j _ ↦ (hall i j).mul_const (x j)]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ (integral_mul_const _ _).symm
    rw [hquad, Complex.nonneg_iff]
    have hnonneg : ∀ θ : ℝ, 0 ≤ ∑ i : Fin n, star (x i) * ∑ j : Fin n, f i j θ * x j := by
      intro θ
      let z : ℂ := ∑ i : Fin n, star (x i) * gFilterFreqVec A b θ i
      have heq : ∑ i : Fin n, star (x i) * ∑ j : Fin n, f i j θ * x j =
          ((Complex.normSq z : ℝ) : ℂ) := by
        rw [Complex.normSq_eq_conj_mul_self]
        dsimp [z, f]
        simp only [map_sum, map_mul, starRingEnd_self_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [heq, Complex.nonneg_iff]
      exact ⟨Complex.normSq_nonneg z, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_tot]
      exact integral_nonneg fun θ ↦ (Complex.nonneg_iff.mp (hnonneg θ)).1
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_tot]
      have him0 : (fun θ : ℝ ↦ (∑ i : Fin n, star (x i) * ∑ j : Fin n, f i j θ * x j).im) = 0 :=
        funext fun θ ↦ (Complex.nonneg_iff.mp (hnonneg θ)).2.symm
      simp_rw [Complex.imCLM_apply]
      rw [him0]
      simp

/-- The covariance matrix $\Gamma(A, \mathbf{b}, \mu)$ is Hermitian for any Schur-stable $A$
and finite nonnegative spectral measure $\mu$. -/
theorem isHermitian_gFilterCovarianceOp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsComplexSchurStable A) (b : Fin n → ℂ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (gFilterCovarianceOp A b μ).IsHermitian :=
  (posSemidef_gFilterCovarianceOp hA b μ).isHermitian

/-- Evaluation of $\Gamma(A, \mathbf{b}, \mu)$ on a finite discrete spectral measure
$\mu = \sum_{k=1}^r 2\pi \rho_k \delta_{\theta_k}$ with $\rho_k \ge 0$ and
$\theta_k \in [0, 2\pi)$ recovers $\mathbf{G}(\boldsymbol{\theta}) \mathrm{diag}(\boldsymbol{\rho})
\mathbf{G}(\boldsymbol{\theta})^*$. -/
theorem gFilterCovarianceOp_sum_dirac {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    {ρ : Fin r → ℝ} (hρ : ∀ k, 0 ≤ ρ k) {θ : Fin r → ℝ}
    (hθ : ∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    gFilterCovarianceOp A b
        (∑ k : Fin r, ENNReal.ofReal (2 * Real.pi * ρ k) • Measure.dirac (θ k)) =
      gFilterMatrix A b θ * Matrix.diagonal (Complex.ofReal ∘ ρ) * (gFilterMatrix A b θ)ᴴ := by
  let s : Set ℝ := Set.Ico (0 : ℝ) (2 * Real.pi)
  let ν : Fin r → Measure ℝ :=
    fun k ↦ ENNReal.ofReal (2 * Real.pi * ρ k) • Measure.dirac (θ k)
  ext i j
  rw [gFilterCovarianceOp_apply, gFilterMatrix_mul_diagonal_mul_conjTranspose_eq_sum]
  let f : ℝ → ℂ := fun ϑ ↦ gFilterFreqVec A b ϑ i * star (gFilterFreqVec A b ϑ j)
  have hint : ∀ k : Fin r, Integrable f ((ν k).restrict s) := fun k ↦ by
    dsimp [ν]; rw [Measure.restrict_smul]
    exact ((integrable_dirac (by simp)).mono_measure Measure.restrict_le_self).smul_measure
      ENNReal.ofReal_ne_top
  have hsum_int : ∀ t : Finset (Fin r),
      ∫ ϑ in s, f ϑ ∂(∑ k ∈ t, ν k) = ∑ k ∈ t, ∫ ϑ in s, f ϑ ∂(ν k) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have ht_int : Integrable f ((∑ x ∈ t, ν x).restrict s) := by
        clear ha ih
        induction t using Finset.induction_on with
        | empty => simp
        | @insert c t _ ih2 =>
          rw [Finset.sum_insert ‹_›, Measure.restrict_add]; exact (hint c).add_measure ih2
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.restrict_add,
        integral_add_measure (hint a) ht_int, ih]
  rw [hsum_int, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdir : ∫ ϑ in s, f ϑ ∂(ν k) = ((2 * Real.pi * ρ k : ℝ) : ℂ) * f (θ k) := by
    dsimp [ν]
    rw [Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (by have := hρ k; positivity),
      ← integral_indicator measurableSet_Ico, integral_dirac, Set.indicator_of_mem (hθ k),
      Complex.real_smul]
  rw [hdir, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_mul, one_div,
    inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- Every continuous real-valued power spectral density $\Phi : \mathbb{R} \to \mathbb{R}$ is
represented by a difference of two finite nonnegative spectral measures
$\Gamma(A, \mathbf{b}, \mu_1) - \Gamma(A, \mathbf{b}, \mu_2)$. -/
theorem exists_finite_measures_gFilterDensityCovarianceOp_eq_signed {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsComplexSchurStable A) (b : Fin n → ℂ)
    {Φ : ℝ → ℝ} (hΦ : Continuous Φ) :
    ∃ μ₁ μ₂ : Measure ℝ, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      gFilterDensityCovarianceOp A b Φ = gFilterSignedCovarianceOp A b μ₁ μ₂ := by
  let Φpos : ℝ → ℝ := fun θ ↦ max (Φ θ) 0
  let Φneg : ℝ → ℝ := fun θ ↦ max (-Φ θ) 0
  have hΦpos_cont : Continuous Φpos := hΦ.max continuous_const
  have hΦneg_cont : Continuous Φneg := hΦ.neg.max continuous_const
  let s : Set ℝ := Set.Ico (0 : ℝ) (2 * Real.pi)
  let gNN : (ℝ → ℝ) → ℝ → ℝ≥0 :=
    fun ψ ↦ s.indicator fun θ ↦ Real.toNNReal (ψ θ)
  let dens : (ℝ → ℝ) → ℝ → ENNReal := fun ψ θ ↦ (gNN ψ θ : ENNReal)
  have hfin : ∀ ψ : ℝ → ℝ, Continuous ψ → IsFiniteMeasure (volume.withDensity (dens ψ)) := by
    intro ψ hψ
    refine isFiniteMeasure_withDensity ?_
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
    have hle : (∫⁻ θ, dens ψ θ) ≤ ∫⁻ _ in s, ENNReal.ofReal (max C 0) := by
      have hdens_ind : dens ψ = s.indicator fun θ ↦ ENNReal.ofReal (ψ θ) := by
        ext θ; by_cases hθ : θ ∈ s <;> simp [dens, gNN, hθ, ENNReal.ofReal]
      rw [hdens_ind, lintegral_indicator measurableSet_Ico]
      refine setLIntegral_mono' measurableSet_Ico fun θ hθ ↦ ENNReal.ofReal_le_ofReal ?_
      exact ((le_abs_self _).trans (hC θ (Set.Ico_subset_Icc_self hθ))).trans (le_max_left C 0)
    rw [setLIntegral_const] at hle
    exact ne_of_lt (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top measure_Ico_lt_top))
  refine ⟨volume.withDensity (dens Φpos), volume.withDensity (dens Φneg),
    hfin Φpos hΦpos_cont, hfin Φneg hΦneg_cont, ?_⟩
  ext i j
  let f : ℝ → ℂ := fun θ ↦ gFilterFreqVec A b θ i * star (gFilterFreqVec A b θ j)
  have hf_cont : Continuous f := by
    have hg := hA.continuous_gFilterFreqVec b
    exact ((continuous_apply i).comp hg).mul ((continuous_apply j).comp hg).star
  have hcov_density : ∀ ψ : ℝ → ℝ, Continuous ψ → (∀ θ, 0 ≤ ψ θ) →
      gFilterCovarianceOp A b (volume.withDensity (dens ψ)) i j =
        gFilterDensityCovarianceOp A b ψ i j := by
    intro ψ hψ hψ_nn
    rw [gFilterCovarianceOp_apply, gFilterDensityCovarianceOp_apply]
    congr 1
    have hgNN_meas : Measurable (gNN ψ) := hψ.measurable.real_toNNReal.indicator measurableSet_Ico
    rw [setIntegral_withDensity_eq_setIntegral_smul hgNN_meas f]
    · refine setIntegral_congr_fun measurableSet_Ico fun θ hθ ↦ ?_
      have hθ' : θ ∈ s := hθ
      simp [gNN, hθ', NNReal.smul_def, Real.coe_toNNReal _ (hψ_nn θ), Complex.real_smul, f]
    · exact measurableSet_Ico
  rw [gFilterSignedCovarianceOp_def, Matrix.sub_apply,
    hcov_density Φpos hΦpos_cont (fun _ ↦ le_max_right _ _),
    hcov_density Φneg hΦneg_cont (fun _ ↦ le_max_right _ _),
    gFilterDensityCovarianceOp_apply, gFilterDensityCovarianceOp_apply,
    gFilterDensityCovarianceOp_apply, ← mul_sub]
  congr 1
  have hint1 : IntegrableOn (fun θ ↦ (Φpos θ : ℂ) * f θ) s volume :=
    ((Complex.continuous_ofReal.comp hΦpos_cont).mul hf_cont).continuousOn.integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self
  have hint2 : IntegrableOn (fun θ ↦ (Φneg θ : ℂ) * f θ) s volume :=
    ((Complex.continuous_ofReal.comp hΦneg_cont).mul hf_cont).continuousOn.integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self
  rw [← integral_sub hint1 hint2]
  refine setIntegral_congr_fun measurableSet_Ico fun θ _ ↦ ?_
  have hΦ_split : Φ θ = Φpos θ - Φneg θ := by
    dsimp [Φpos, Φneg]; rcases le_total 0 (Φ θ) with h | h <;> simp [h]
  rw [hΦ_split, Complex.ofReal_sub, sub_mul]

end SpectralCovarianceOperator

/-! ### 2. G-filter covariance linear subspace characterization -/

section GFilterCovarianceSubspace

/-- Linear subspace constraint `\eqref{equal_constraint}` on Hermitian matrices $S \in
\mathbb{C}^{n \times n}$ associated with a G-filter $(A, \mathbf{b})$: $S$ is Hermitian and
$(I - \Pi_{\mathbf{b}})(S - A S A^*)(I - \Pi_{\mathbf{b}}) = 0$. -/
def IsGFilterCovarianceSubspace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  S.IsHermitian ∧ (1 - rankOneProj b) * (S - A * S * Aᴴ) * (1 - rankOneProj b) = 0

/-- Definitional unfolding of `IsGFilterCovarianceSubspace`. -/
theorem isGFilterCovarianceSubspace_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) :
    IsGFilterCovarianceSubspace A b S =
      (S.IsHermitian ∧ (1 - rankOneProj b) * (S - A * S * Aᴴ) * (1 - rankOneProj b) = 0) := rfl

@[simp, grind =] theorem isGFilterCovarianceSubspace_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} {S : Matrix (Fin n) (Fin n) ℂ} :
    IsGFilterCovarianceSubspace A b S ↔
      S.IsHermitian ∧ (1 - rankOneProj b) * (S - A * S * Aᴴ) * (1 - rankOneProj b) = 0 :=
  Iff.rfl

/-- Single-atom Stein identity for the G-filter frequency vector $G(e^{i\theta})$:
$G(e^{i\theta}) G(e^{i\theta})^* - A G(e^{i\theta}) G(e^{i\theta})^* A^* =
\mathbf{b} G(e^{i\theta})^* + G(e^{i\theta}) \mathbf{b}^* - \mathbf{b} \mathbf{b}^*$. -/
theorem gFilterFreqVec_mul_conjTranspose_sub_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsComplexSchurStable A) (b : Fin n → ℂ) (θ : ℝ) :
    let g := gFilterFreqVec A b θ
    Matrix.vecMulVec g (star g) - A * Matrix.vecMulVec g (star g) * Aᴴ =
      Matrix.vecMulVec b (star g) + Matrix.vecMulVec g (star b) -
        Matrix.vecMulVec b (star b) := by
  dsimp only
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  let g : Fin n → ℂ := gFilterFreqVec A b θ
  have hshift := smul_gFilterTransfer A b (hA.isUnit_exp_smul_one_sub θ)
  change z • g = A *ᵥ g + z • b at hshift
  have hAg : A *ᵥ g = z • (g - b) := by rw [smul_sub]; exact eq_sub_of_add_eq hshift.symm
  rw [mul_vecMulVec_star_mul_conjTranspose', hAg]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.star_apply, smul_eq_mul, star_mul', star_sub]
  have hzz : z * star z = 1 := exp_I_mul_star_self θ
  calc g i * star (g j) - (z * (g i - b i)) * (star z * (star (g j) - star (b j)))
      = g i * star (g j) - (z * star z) * ((g i - b i) * (star (g j) - star (b j))) := by ring
    _ = g i * star (g j) - (g i - b i) * (star (g j) - star (b j)) := by rw [hzz, one_mul]
    _ = b i * star (g j) + g i * star (b j) - b i * star (b j) := by ring

/-- Every single-atom outer product $G(e^{i\theta}) G(e^{i\theta})^*$ satisfies the linear subspace
equation `(1 - rankOneProj b) * (M - A * M * Aᴴ) * (1 - rankOneProj b) = 0`. -/
theorem one_sub_rankOneProj_mul_gFilterFreqVec_sub_conj_mul_one_sub_rankOneProj {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsComplexSchurStable A) (b : Fin n → ℂ) (θ : ℝ) :
    let M := Matrix.vecMulVec (gFilterFreqVec A b θ) (star (gFilterFreqVec A b θ))
    (1 - rankOneProj b) * (M - A * M * Aᴴ) * (1 - rankOneProj b) = 0 := by
  dsimp only
  rw [gFilterFreqVec_mul_conjTranspose_sub_conj hA b θ]
  let P := 1 - rankOneProj b
  have h1 : P * Matrix.vecMulVec b (star (gFilterFreqVec A b θ)) * P = 0 := by
    rw [one_sub_rankOneProj_mul_vecMulVec_left, zero_mul]
  have h2 : P * Matrix.vecMulVec (gFilterFreqVec A b θ) (star b) * P = 0 := by
    rw [Matrix.mul_assoc, vecMulVec_mul_one_sub_rankOneProj_right, Matrix.mul_zero]
  have h3 : P * Matrix.vecMulVec b (star b) * P = 0 := by
    rw [one_sub_rankOneProj_mul_vecMulVec_left, zero_mul]
  calc P * (Matrix.vecMulVec b (star (gFilterFreqVec A b θ)) +
          Matrix.vecMulVec (gFilterFreqVec A b θ) (star b) -
          Matrix.vecMulVec b (star b)) * P
      = P * Matrix.vecMulVec b (star (gFilterFreqVec A b θ)) * P +
          P * Matrix.vecMulVec (gFilterFreqVec A b θ) (star b) * P -
          P * Matrix.vecMulVec b (star b) * P := by
          simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul]
    _ = 0 := by rw [h1, h2, h3, add_zero, sub_self]

private lemma sum_sum_comm {n : ℕ} (f : Fin n → Fin n → ℂ) :
    (∑ a : Fin n, ∑ b : Fin n, f a b) = ∑ b : Fin n, ∑ a : Fin n, f a b :=
  Finset.sum_comm

private lemma mul_sub_mul_conjTranspose_mul_apply {n : ℕ}
    (P A M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (P * (M - A * M * Aᴴ) * P) i j =
      ∑ a : Fin n, ∑ d : Fin n,
        (P i a * P d j - (∑ k : Fin n, P i k * A k a) * (∑ l : Fin n, Aᴴ d l * P l j)) * M a d := by
  simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul, Finset.mul_sum,
    mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [sum_sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  · conv_lhs =>
      rw [sum_sum_comm (fun l k ↦ ∑ d : Fin n, ∑ a : Fin n,
        P i k * (A k a * M a d * Aᴴ d l) * P l j)]
      arg 2; ext k
      rw [sum_sum_comm (fun l d ↦ ∑ a : Fin n,
        P i k * (A k a * M a d * Aᴴ d l) * P l j)]
      arg 2; ext d
      rw [sum_sum_comm (fun l a ↦
        P i k * (A k a * M a d * Aᴴ d l) * P l j)]
    conv_lhs =>
      rw [sum_sum_comm (fun k d ↦ ∑ a : Fin n, ∑ l : Fin n,
        P i k * (A k a * M a d * Aᴴ d l) * P l j)]
      arg 2; ext d
      rw [sum_sum_comm (fun k a ↦ ∑ l : Fin n,
        P i k * (A k a * M a d * Aᴴ d l) * P l j)]
    conv_lhs =>
      rw [sum_sum_comm (fun d a ↦ ∑ k : Fin n, ∑ l : Fin n,
        P i k * (A k a * M a d * Aᴴ d l) * P l j)]
      arg 2; ext a; arg 2; ext d
      rw [sum_sum_comm (fun k l ↦
        P i k * (A k a * M a d * Aᴴ d l) * P l j)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Forward direction of Ferrante--Ramponi--Ticozzi (2012, Prop. 3.2): for any Schur-stable
$A$ and any finite nonnegative spectral measure $\mu$, $\Gamma(A, \mathbf{b}, \mu)$ lies in the
G-filter covariance subspace. -/
theorem isGFilterCovarianceSubspace_gFilterCovarianceOp {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsComplexSchurStable A) (b : Fin n → ℂ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsGFilterCovarianceSubspace A b (gFilterCovarianceOp A b μ) := by
  refine ⟨isHermitian_gFilterCovarianceOp hA b μ, ?_⟩
  let s : Set ℝ := Set.Ico (0 : ℝ) (2 * Real.pi)
  let P := 1 - rankOneProj b
  let c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hall : ∀ a d : Fin n,
      IntegrableOn (fun θ ↦ gFilterFreqVec A b θ a * star (gFilterFreqVec A b θ d)) s μ :=
    integrableOn_gFilterFreqVec_entry hA b μ
  ext i j
  rw [Matrix.zero_apply]
  let coeff : Fin n → Fin n → ℂ := fun a d ↦
    P i a * P d j - (∑ k : Fin n, P i k * A k a) * (∑ l : Fin n, Aᴴ d l * P l j)
  rw [mul_sub_mul_conjTranspose_mul_apply]
  change ∑ a : Fin n, ∑ d : Fin n,
      coeff a d * (c * ∫ θ in s, gFilterFreqVec A b θ a * star (gFilterFreqVec A b θ d) ∂μ) = 0
  simp_rw [← mul_assoc]
  have hint_inner : ∀ a : Fin n,
      IntegrableOn (fun θ ↦ ∑ d : Fin n, (coeff a d * c) *
        (gFilterFreqVec A b θ a * star (gFilterFreqVec A b θ d))) s μ := fun a ↦
    integrableOn_finset_sum_complex _ fun d _ ↦ (hall a d).const_mul _
  have hpull : (∑ a : Fin n, ∑ d : Fin n, (coeff a d * c) *
        ∫ θ in s, gFilterFreqVec A b θ a * star (gFilterFreqVec A b θ d) ∂μ) =
      ∫ θ in s, ∑ a : Fin n, ∑ d : Fin n, (coeff a d * c) *
        (gFilterFreqVec A b θ a * star (gFilterFreqVec A b θ d)) ∂μ := by
    rw [integral_finset_sum_complex _ fun a _ ↦ hint_inner a]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finset_sum_complex _ fun d _ ↦ (hall a d).const_mul _]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [integral_const_mul]
  rw [hpull]
  have hpointwise : ∀ θ : ℝ,
      (∑ a : Fin n, ∑ d : Fin n, (coeff a d * c) *
        (gFilterFreqVec A b θ a * star (gFilterFreqVec A b θ d))) = 0 := by
    intro θ
    let Mθ := Matrix.vecMulVec (gFilterFreqVec A b θ) (star (gFilterFreqVec A b θ))
    have h0 := congrArg (fun N : Matrix (Fin n) (Fin n) ℂ ↦ c * N i j)
      (one_sub_rankOneProj_mul_gFilterFreqVec_sub_conj_mul_one_sub_rankOneProj hA b θ)
    rw [Matrix.zero_apply, mul_zero, mul_sub_mul_conjTranspose_mul_apply, Finset.mul_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    change coeff a d * c * (gFilterFreqVec A b θ a * star (gFilterFreqVec A b θ d)) =
      c * (coeff a d * Mθ a d)
    simp [Mθ, Matrix.vecMulVec_apply, Pi.star_apply, mul_assoc, mul_left_comm]
  simp_rw [hpointwise, integral_zero]

/-- Forward direction for signed spectral measures: $\Gamma(A, \mathbf{b}, \mu_1) -
\Gamma(A, \mathbf{b}, \mu_2)$ lies in the G-filter covariance subspace. -/
theorem isGFilterCovarianceSubspace_gFilterSignedCovarianceOp {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsComplexSchurStable A) (b : Fin n → ℂ)
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    IsGFilterCovarianceSubspace A b (gFilterSignedCovarianceOp A b μ₁ μ₂) := by
  have h1 := isGFilterCovarianceSubspace_gFilterCovarianceOp hA b μ₁
  have h2 := isGFilterCovarianceSubspace_gFilterCovarianceOp hA b μ₂
  refine ⟨h1.1.sub h2.1, ?_⟩
  rw [gFilterSignedCovarianceOp_def]
  have hsub : (gFilterCovarianceOp A b μ₁ - gFilterCovarianceOp A b μ₂) -
      A * (gFilterCovarianceOp A b μ₁ - gFilterCovarianceOp A b μ₂) * Aᴴ =
      (gFilterCovarianceOp A b μ₁ - A * gFilterCovarianceOp A b μ₁ * Aᴴ) -
        (gFilterCovarianceOp A b μ₂ - A * gFilterCovarianceOp A b μ₂ * Aᴴ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  calc (1 - rankOneProj b) *
        (gFilterCovarianceOp A b μ₁ - gFilterCovarianceOp A b μ₂ -
          A * (gFilterCovarianceOp A b μ₁ - gFilterCovarianceOp A b μ₂) * Aᴴ) *
        (1 - rankOneProj b)
      = (1 - rankOneProj b) * (gFilterCovarianceOp A b μ₁ - A * gFilterCovarianceOp A b μ₁ * Aᴴ) *
          (1 - rankOneProj b) -
        (1 - rankOneProj b) * (gFilterCovarianceOp A b μ₂ - A * gFilterCovarianceOp A b μ₂ * Aᴴ) *
          (1 - rankOneProj b) := by
          rw [hsub]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    _ = 0 := by rw [h1.2, h2.2, sub_self]

end GFilterCovarianceSubspace

end Papers.arxiv_2601_18279
