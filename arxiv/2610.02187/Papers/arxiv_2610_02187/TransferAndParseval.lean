module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02187.Model
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Polynomial Transfer Identity, Parseval Energy Inequality, and Stable-Disk Bounds

Formalizes the divided-difference transfer identity (`\eqref{eq:app-transfer}`), unit-circle
Parseval energy bounds for projected causal trajectories, and stable-disk bounds `a_{d,k}(r)`,
`R_d(r)` (`\eqref{eq:stable-coefficient}`, `\eqref{eq:stable-sharper}`) from Appendix B of
Peregudin and Dinh (`arXiv:2610.02187v1`).

## Source correspondence
`main.tex` (`arXiv:2610.02187v1`), Appendix B (`\label{app:stable}`,
`\eqref{eq:app-transfer}`, `\eqref{eq:stable-coefficient}`, `\eqref{eq:stable-sharper}`).
Errata: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Polynomial Divided-Difference Coefficients and Transfer Identity -/
section PolynomialTransfer

/-- Divided-difference coefficient `φ_{p,k}(z) = ∑_{j=k+1}^{deg p} c_j z^{j-1-k}`. -/
def phiCoeff (p : Polynomial ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.Ico (k + 1) (p.natDegree + 1), p.coeff j * z ^ (j - 1 - k)
lemma phiCoeff_def (p : Polynomial ℂ) (k : ℕ) (z : ℂ) : phiCoeff p k z =
    ∑ j ∈ Finset.Ico (k + 1) (p.natDegree + 1), p.coeff j * z ^ (j - 1 - k) := by rfl
lemma phiCoeff_eq_zero_of_le {p : Polynomial ℂ} {k : ℕ} (hk : p.natDegree ≤ k) (z : ℂ) :
    phiCoeff p k z = 0 := by
  rw [phiCoeff_def, Finset.Ico_eq_empty_of_le (Nat.add_le_add_right hk 1), Finset.sum_empty]

/-- Vector `φ_p(z) : Fin (deg p) → ℂ` collecting the divided-difference coefficients. -/
def phiVec (p : Polynomial ℂ) (z : ℂ) : Fin p.natDegree → ℂ := fun k ↦ phiCoeff p k.1 z
lemma phiVec_def (p : Polynomial ℂ) (z : ℂ) : phiVec p z = fun k ↦ phiCoeff p k.1 z := by rfl
@[simp] lemma phiVec_apply (p : Polynomial ℂ) (z : ℂ) (k : Fin p.natDegree) :
    phiVec p z k = phiCoeff p k.1 z := by rfl

private lemma eval_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (w : ℂ) :
    (∑ i ∈ s, f i).eval w = ∑ i ∈ s, (f i).eval w := map_sum (Polynomial.evalRingHom w) f s
private lemma coeff_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := map_sum (Polynomial.lcoeff ℂ k) f s

private lemma sum_geom_shift (z : ℂ) (f : ℕ → ℂ) : ∀ j : ℕ,
    ∑ k ∈ Finset.range j, z ^ (j - 1 - k) * (z * f k - f (k + 1)) = z ^ j * f 0 - f j
  | 0 => by simp
  | j + 1 => by
    have hs : ∑ k ∈ Finset.range j, z ^ (j - k) * (z * f k - f (k + 1)) =
        z * ∑ k ∈ Finset.range j, z ^ (j - 1 - k) * (z * f k - f (k + 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show j - k = j - 1 - k + 1 by have := Finset.mem_range.mp hk; omega, pow_succ']; ring
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, hs,
      sum_geom_shift z f j]; ring

private lemma sum_phiCoeff_mul_shift (p : Polynomial ℂ) (z : ℂ) (f : ℕ → ℂ) :
    ∑ k ∈ Finset.range p.natDegree, phiCoeff p k z * (z * f k - f (k + 1)) =
      p.eval z * f 0 - ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * f j := by
  have hlhs : ∑ k ∈ Finset.range p.natDegree, phiCoeff p k z * (z * f k - f (k + 1)) =
      ∑ k ∈ Finset.range p.natDegree, ∑ j ∈ Finset.range (p.natDegree + 1),
        if k + 1 ≤ j then p.coeff j * (z ^ (j - 1 - k) * (z * f k - f (k + 1))) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [phiCoeff_def, Finset.sum_mul, Finset.range_eq_Ico, ← Finset.sum_filter,
        show (Finset.Ico 0 (p.natDegree + 1)).filter (k + 1 ≤ ·) =
          Finset.Ico (k + 1) (p.natDegree + 1) by ext j; simp; omega]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, Finset.sum_comm, Polynomial.eval_eq_sum_range, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.sum_filter, show (Finset.range p.natDegree).filter (· + 1 ≤ j) =
      Finset.range j by ext k; simp; omega, ← Finset.mul_sum, sum_geom_shift z f j]; ring

/-- Scalar divided-difference identity `p(z) - p(w) = (z - w) ∑_{k < deg p} φ_{p,k}(z) w^k`. -/
theorem eval_sub_eval_eq_mul_sum_phiCoeff (p : Polynomial ℂ) (z w : ℂ) : p.eval z - p.eval w =
    (z - w) * ∑ k ∈ Finset.range p.natDegree, phiCoeff p k z * w ^ k := by
  have h := sum_phiCoeff_mul_shift p z (fun k ↦ w ^ k)
  rw [pow_zero, mul_one, ← Polynomial.eval_eq_sum_range] at h
  rw [← h, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ']; ring

/-- Polynomial ring identity `(C z - X) * ∑_{k < deg p} C (φ_{p,k}(z)) * X^k = C (p(z)) - p`. -/
theorem C_sub_X_mul_sum_phiCoeff (p : Polynomial ℂ) (z : ℂ) : (Polynomial.C z - Polynomial.X) *
      (∑ k ∈ Finset.range p.natDegree, Polynomial.C (phiCoeff p k z) * Polynomial.X ^ k) =
    Polynomial.C (p.eval z) - p := by
  apply Polynomial.funext; intro w
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    eval_sum_poly, Polynomial.eval_pow]
  exact (eval_sub_eval_eq_mul_sum_phiCoeff p z w).symm

/-- Matrix transfer identity `(z I - A) ∑_{k < deg p} φ_{p,k}(z) A^k = p(z) I - p(A)`. -/
theorem sub_smul_one_mul_sum_phiCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (p : Polynomial ℂ)
    (z : ℂ) : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) *
      (∑ k ∈ Finset.range p.natDegree, phiCoeff p k z • A ^ k) =
    p.eval z • (1 : Matrix (Fin n) (Fin n) ℂ) - Polynomial.aeval A p := by
  simpa [map_mul, map_sub, map_sum, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one] using congrArg (Polynomial.aeval A)
      (C_sub_X_mul_sum_phiCoeff p z)

/-- Commuted matrix transfer identity
`(∑_{k < deg p} φ_{p,k}(z) A^k) (z I - A) = p(z) I - p(A)`. -/
theorem sum_phiCoeff_mul_sub_smul_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (p : Polynomial ℂ)
    (z : ℂ) : (∑ k ∈ Finset.range p.natDegree, phiCoeff p k z • A ^ k) *
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) =
    p.eval z • (1 : Matrix (Fin n) (Fin n) ℂ) - Polynomial.aeval A p := by
  simpa [map_mul, map_sub, map_sum, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one] using congrArg (Polynomial.aeval A)
      ((mul_comm _ (Polynomial.C z - Polynomial.X)).trans (C_sub_X_mul_sum_phiCoeff p z))

/-- Projected left-row transfer identity without invertibility of `z I - A`. -/
theorem vecMul_sum_phiCoeff_mul_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {p : Polynomial ℂ} {v : Fin n → ℂ} (hv : v ᵥ* Polynomial.aeval A p = 0) (z : ℂ) :
    (v ᵥ* ∑ k ∈ Finset.range p.natDegree, phiCoeff p k z • A ^ k) ᵥ*
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) = p.eval z • v := by
  rw [Matrix.vecMul_vecMul, sum_phiCoeff_mul_sub_smul_one, Matrix.vecMul_sub, hv, sub_zero,
    Matrix.vecMul_smul, Matrix.vecMul_one]

/-- Projected left-row resolvent identity (`\eqref{eq:app-transfer}`). -/
theorem vecMul_inv_sub_mul {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (B : Matrix (Fin n) (Fin m) ℂ)
    {p : Polynomial ℂ} {v : Fin n → ℂ} (hv : v ᵥ* Polynomial.aeval A p = 0) {z : ℂ}
    (hpz : p.eval z ≠ 0) (hunit : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)) :
    v ᵥ* ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ * B) =
      (p.eval z)⁻¹ • ∑ k ∈ Finset.range p.natDegree, phiCoeff p k z • (v ᵥ* (A ^ k * B)) := by
  let M := z • (1 : Matrix (Fin n) (Fin n) ℂ) - A
  have hinv := congrArg (· ᵥ* (M⁻¹ * B)) (vecMul_sum_phiCoeff_mul_sub hv z)
  rw [Matrix.vecMul_vecMul (v ᵥ* _) M (M⁻¹ * B),
    Matrix.mul_nonsing_inv_cancel_left M B ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
    Matrix.vecMul_vecMul, Matrix.sum_mul, Matrix.vecMul_sum, Matrix.smul_vecMul] at hinv
  simp_rw [Matrix.smul_mul, Matrix.vecMul_smul] at hinv
  exact (inv_smul_smul₀ hpz _).symm.trans (congrArg ((p.eval z)⁻¹ • ·) hinv.symm)

end PolynomialTransfer

/-! ### 2. Complex Frobenius Norm, Orthogonality, and Parseval Energy Inequality -/
section FrobeniusAndParseval

/-- Complex Frobenius norm `‖M‖_F = √(∑ i j, ‖M i j‖²)` of a complex matrix `M`. -/
def frobeniusNormC {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℂ) : ℝ :=
  Real.sqrt (∑ i : a, ∑ j : b, ‖M i j‖ ^ 2)
lemma frobeniusNormC_def {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℂ) :
    frobeniusNormC M = Real.sqrt (∑ i : a, ∑ j : b, ‖M i j‖ ^ 2) := by rfl
lemma frobeniusNormC_nonneg {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℂ) :
    0 ≤ frobeniusNormC M := Real.sqrt_nonneg _
lemma frobeniusNormC_sq {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℂ) :
    frobeniusNormC M ^ 2 = ∑ i : a, ∑ j : b, ‖M i j‖ ^ 2 := frobeniusNormC_def M ▸
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
lemma frobeniusNormC_map_ofReal {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℝ) :
    frobeniusNormC (M.map Complex.ofRealHom) = frobeniusNorm M := by
  rw [frobeniusNormC_def, frobeniusNorm_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma l2OpNorm_le_frobeniusNormC {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (M : Matrix a b ℂ) : ‖M‖ ≤ frobeniusNormC M := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNormC_nonneg M) fun x ↦
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (frobeniusNormC_nonneg M) (norm_nonneg x)) ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, frobeniusNormC_sq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)) 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)

lemma frobeniusNormC_mul_le {a b c : Type*} [Fintype a] [Fintype b] [DecidableEq b] [Fintype c]
    (M : Matrix a b ℂ) (N : Matrix b c ℂ) :
    frobeniusNormC (M * N) ≤ ‖M‖ * frobeniusNormC N := by
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (norm_nonneg M) (frobeniusNormC_nonneg N)) ?_
  rw [frobeniusNormC_sq, mul_pow, frobeniusNormC_sq, Finset.sum_comm,
    @Finset.sum_comm _ _ _ _ Finset.univ Finset.univ (fun i j ↦ ‖N i j‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec (WithLp.toLp 2 fun j ↦ N j t)) 2
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at h
  simpa [Matrix.mul_apply, mulVec, dotProduct] using h

private lemma intervalIntegral_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have hsub := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs : IntervalIntegrable (fun θ ↦ ∑ i ∈ s, f i θ) MeasureTheory.volume a b := by
      convert IntervalIntegrable.sum s hsub using 1; ext θ; simp
    rw [show (fun θ ↦ ∑ i ∈ insert x s, f i θ) = fun θ ↦ f x θ + ∑ i ∈ s, f i θ by
        ext θ; exact Finset.sum_insert hx,
      intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hs,
      Finset.sum_insert hx, ih hsub]

/-- Trigonometric orthogonality on `[0, 2π]`. -/
theorem integral_exp_I_mul_int_sub (a b : ℤ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * ((a : ℂ) - (b : ℂ)) * θ)) =
      if a = b then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hab
  · subst hab; simp [intervalIntegral.integral_const, Complex.real_smul]
  · have hc : Complex.I * ((a : ℂ) - (b : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (Int.cast_injective.ne hab))
    have h2pi : Complex.exp (Complex.I * ((a : ℂ) - (b : ℂ)) * (2 * (Real.pi : ℂ))) = 1 := by
      rw [show Complex.I * ((a : ℂ) - (b : ℂ)) * (2 * (Real.pi : ℂ)) =
          (((a - b : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by simp only [Int.cast_sub]; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [integral_exp_mul_complex hc]; simp [h2pi]

/-- Finite Parseval identity on `[0, 2π]` for `F(θ) = ∑_{t < N} c_t exp(-i t θ)`. -/
theorem integral_norm_sq_trigSum (N : ℕ) (c : ℕ → ℂ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖∑ t ∈ Finset.range N, c t * Complex.exp (-Complex.I * (t : ℂ) * θ)‖ ^ 2) =
      2 * Real.pi * ∑ t ∈ Finset.range N, ‖c t‖ ^ 2 := by
  let g : ℝ → ℂ := fun θ ↦ ∑ t ∈ Finset.range N, c t * Complex.exp (-Complex.I * (t : ℂ) * θ)
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hpoint (θ : ℝ) : (‖g θ‖ : ℂ) ^ 2 = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
      (c a * star (c b)) * Complex.exp (Complex.I * (((b : ℤ) : ℂ) - ((a : ℤ) : ℂ)) * θ) := by
    dsimp only [g]; rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul, starRingEnd_apply, ← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_I,
      Complex.conj_natCast, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.exp_add]
    congr 2; simp only [Int.cast_natCast]; ring
  have hint : ((∫ θ in (0 : ℝ)..2 * Real.pi, ‖g θ‖ ^ 2 : ℝ) : ℂ) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, (‖g θ‖ : ℂ) ^ 2 := by
    simpa [Complex.ofReal_pow] using (Complex.ofRealCLM.intervalIntegral_comp_comm
      ((hg.norm.pow 2).intervalIntegrable 0 (2 * Real.pi))).symm
  apply Complex.ofReal_injective; change ((∫ θ in (0 : ℝ)..2 * Real.pi, ‖g θ‖ ^ 2 : ℝ) : ℂ) = _
  rw [hint]; simp_rw [hpoint]
  rw [intervalIntegral_sum _ fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _,
    show ∑ a ∈ Finset.range N, ∫ θ in (0 : ℝ)..2 * Real.pi, ∑ b ∈ Finset.range N,
        (c a * star (c b)) * Complex.exp (Complex.I * (((b : ℤ) : ℂ) - ((a : ℤ) : ℂ)) * θ) =
      ∑ a ∈ Finset.range N, c a * star (c a) * (2 * Real.pi : ℂ) from
      Finset.sum_congr rfl fun a ha ↦ by
        rw [intervalIntegral_sum _ fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
        simp_rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_int_sub]
        simp [Finset.sum_ite_eq' (Finset.range N) a, ha],
    ← Finset.sum_mul, mul_comm _ (2 * (Real.pi : ℂ))]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ofNat]
  congr 1; exact Finset.sum_congr rfl fun a _ ↦ by
    rw [← starRingEnd_apply, Complex.mul_conj', Complex.ofReal_pow]

private lemma integral_norm_sq_trigFin (T : ℕ) (c : Fin T → ℂ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖∑ t : Fin T, c t * Complex.exp (-Complex.I * (t.1 : ℂ) * θ)‖ ^ 2) =
      2 * Real.pi * ∑ t : Fin T, ‖c t‖ ^ 2 := by
  let ck : ℕ → ℂ := fun t ↦ if ht : t < T then c ⟨t, ht⟩ else 0
  have h1 (θ : ℝ) : (∑ t : Fin T, c t * Complex.exp (-Complex.I * (t.1 : ℂ) * θ)) =
      ∑ t ∈ Finset.range T, ck t * Complex.exp (-Complex.I * (t : ℂ) * θ) :=
    (Finset.sum_congr rfl fun t _ ↦ by simp [ck, t.isLt]).trans (Fin.sum_univ_eq_sum_range _ T)
  simp_rw [h1]; rw [integral_norm_sq_trigSum, ← Fin.sum_univ_eq_sum_range (fun t ↦ ‖ck t‖ ^ 2)]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ by simp [ck, t.isLt]

private def shiftOp : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun s t := s (t + 1); map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma shiftOp_pow_apply (k : ℕ) (s : ℕ → ℂ) (t : ℕ) : ((shiftOp ^ k) s) t = s (t + k) := by
  induction k generalizing s t with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact (ih (shiftOp s) t).trans (congrArg s (add_assoc t k 1))

private lemma aeval_shiftOp_apply (p : Polynomial ℂ) (s : ℕ → ℂ) (t : ℕ) :
    (Polynomial.aeval shiftOp p s) t =
      ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * s (t + j) := by
  rw [Polynomial.aeval_eq_sum_range shiftOp]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, shiftOp_pow_apply]

private lemma summable_norm_of_aeval_shiftOp :
    ∀ (d : ℕ) (p : Polynomial ℂ), p.Monic → p.natDegree = d →
      (∀ μ : ℂ, p.IsRoot μ → ‖μ‖ < 1) →
      ∀ (s : ℕ → ℂ), Summable (fun t ↦ ‖(Polynomial.aeval shiftOp p s) t‖) →
      Summable (fun t ↦ ‖s t‖)
  | 0, p, hp_m, hp_d, _, s, hs => by
    simpa [Polynomial.eq_one_of_monic_natDegree_zero hp_m hp_d] using hs
  | d + 1, p, hp_m, hp_d, hroots, s, hs => by
    have hdeg : 0 < p.degree := (Polynomial.degree_eq_natDegree hp_m.ne_zero).symm ▸
      hp_d ▸ WithBot.coe_pos.mpr (Nat.succ_pos d)
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root p (ne_of_gt hdeg)
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hμ
    have hX := Polynomial.monic_X_sub_C μ
    have hq_m := Polynomial.Monic.of_mul_monic_right hX (by rw [mul_comm, ← hq]; exact hp_m)
    have hq_d : q.natDegree = d := by
      have := Polynomial.natDegree_mul hX.ne_zero hq_m.ne_zero
      rw [← hq, hp_d, Polynomial.natDegree_X_sub_C] at this; omega
    let y : ℕ → ℂ := Polynomial.aeval shiftOp (Polynomial.X - Polynomial.C μ) s
    have hy_sum : Summable (fun t ↦ ‖y t‖) := summable_norm_of_aeval_shiftOp d q hq_m hq_d
      (fun ν hν ↦ hroots ν (by rw [hq, Polynomial.IsRoot.def, Polynomial.eval_mul,
        hν.eq_zero, mul_zero])) y (by
      rwa [show Polynomial.aeval shiftOp q y = Polynomial.aeval shiftOp p s by
        dsimp only [y]; rw [← mul_apply_eq_comp, ← map_mul, mul_comm q, ← hq]])
    refine summable_of_sum_range_le (c := (‖s 0‖ + ∑' t : ℕ, ‖y t‖) / (1 - ‖μ‖))
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    have hstep (t : ℕ) : ‖s (t + 1)‖ ≤ ‖μ‖ * ‖s t‖ + ‖y t‖ := by
      have hyt : y t = s (t + 1) - μ * s t := by
        dsimp only [y]; rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
      calc ‖s (t + 1)‖ = ‖μ * s t + y t‖ := congrArg norm (by rw [hyt]; ring)
        _ ≤ ‖μ‖ * ‖s t‖ + ‖y t‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul])
    have h1 := (Finset.sum_le_sum fun t _ ↦ hstep t).trans_eq
      (by rw [Finset.sum_add_distrib, Finset.mul_sum] :
        (∑ t ∈ Finset.range N, (‖μ‖ * ‖s t‖ + ‖y t‖)) =
          ‖μ‖ * ∑ t ∈ Finset.range N, ‖s t‖ + ∑ t ∈ Finset.range N, ‖y t‖)
    have h2 : ∑ t ∈ Finset.range N, ‖s (t + 1)‖ + ‖s 0‖ = ∑ t ∈ Finset.range (N + 1), ‖s t‖ :=
      (Finset.sum_range_succ' (fun t ↦ ‖s t‖) N).symm
    have h3 : ∑ t ∈ Finset.range N, ‖s t‖ ≤ ∑ t ∈ Finset.range (N + 1), ‖s t‖ :=
      Finset.sum_range_succ (fun t ↦ ‖s t‖) N ▸ le_add_of_nonneg_right (norm_nonneg _)
    have hy := hy_sum.sum_le_tsum (Finset.range N) fun t _ ↦ norm_nonneg _
    exact (le_div_iff₀ (sub_pos.mpr (hroots μ hμ))).mpr (by linarith)

/-- Zero-start complex linear trajectory generated by `(Ac, Bc)` and `u : ℕ → Fin m → ℂ`. -/
def complexTraj {n m : ℕ} (Ac : Matrix (Fin n) (Fin n) ℂ) (Bc : Matrix (Fin n) (Fin m) ℂ)
    (u : ℕ → Fin m → ℂ) : ℕ → Fin n → ℂ
  | 0 => 0
  | t + 1 => Ac *ᵥ complexTraj Ac Bc u t + Bc *ᵥ u t
lemma complexTraj_zero {n m : ℕ} (Ac : Matrix (Fin n) (Fin n) ℂ) (Bc : Matrix (Fin n) (Fin m) ℂ)
    (u : ℕ → Fin m → ℂ) : complexTraj Ac Bc u 0 = 0 := by rfl
@[simp] lemma complexTraj_succ {n m : ℕ} (Ac : Matrix (Fin n) (Fin n) ℂ)
    (Bc : Matrix (Fin n) (Fin m) ℂ) (u : ℕ → Fin m → ℂ) (t : ℕ) :
    complexTraj Ac Bc u (t + 1) = Ac *ᵥ complexTraj Ac Bc u t + Bc *ᵥ u t := by rfl

private lemma complexTraj_add_of_zero_after {n m T : ℕ} {Ac : Matrix (Fin n) (Fin n) ℂ}
    {Bc : Matrix (Fin n) (Fin m) ℂ} {u : ℕ → Fin m → ℂ} (hu : ∀ t, T ≤ t → u t = 0)
    {t : ℕ} (ht : T ≤ t) (j : ℕ) :
    complexTraj Ac Bc u (t + j) = Ac ^ j *ᵥ complexTraj Ac Bc u t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, complexTraj_succ, hu (t + j) (Nat.le_add_right_of_le ht),
      Matrix.mulVec_zero, add_zero, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Absolute summability of projected trajectory `v ⬝ᵥ x_t` annihilated by a Schur polynomial. -/
theorem summable_norm_vecMul_traj {n m T : ℕ} {Ac : Matrix (Fin n) (Fin n) ℂ}
    {Bc : Matrix (Fin n) (Fin m) ℂ} {u : ℕ → Fin m → ℂ} (hu : ∀ t, T ≤ t → u t = 0)
    {p : Polynomial ℂ} (hp : p.Monic) (hroots : ∀ μ : ℂ, p.IsRoot μ → ‖μ‖ < 1)
    {v : Fin n → ℂ} (hv : v ᵥ* Polynomial.aeval Ac p = 0) :
    Summable (fun t : ℕ ↦ ‖v ⬝ᵥ complexTraj Ac Bc u t‖) := by
  let s : ℕ → ℂ := fun t ↦ v ⬝ᵥ complexTraj Ac Bc u t
  refine summable_norm_of_aeval_shiftOp p.natDegree p hp rfl hroots s
    (summable_of_ne_finset_zero (s := Finset.range T) fun t ht ↦ ?_)
  have hlt : T ≤ t := Nat.not_lt.mp (Finset.mem_range.not.mp ht)
  rw [show (Polynomial.aeval shiftOp p s) t = 0 by
    rw [aeval_shiftOp_apply]
    calc ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * s (t + j)
        = (v ᵥ* Polynomial.aeval Ac p) ⬝ᵥ complexTraj Ac Bc u t := by
          rw [Polynomial.aeval_eq_sum_range (p := p) Ac, Matrix.vecMul_sum, sum_dotProduct]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [s]; rw [complexTraj_add_of_zero_after hu hlt j, Matrix.dotProduct_mulVec,
            Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul]
      _ = 0 := by rw [hv, zero_dotProduct], norm_zero]

private lemma summable_norm_sq_of_summable_norm {c : ℕ → ℂ}
    (hc : Summable (fun t : ℕ ↦ ‖c t‖)) : Summable (fun t : ℕ ↦ ‖c t‖ ^ 2) := by
  refine Summable.of_norm_bounded_eventually_nat hc ?_
  filter_upwards [hc.tendsto_atTop_zero.eventually (Metric.ball_mem_nhds 0 one_pos)] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg (c t)]

private lemma trig_term_norm_le (c : ℕ → ℂ) (t : ℕ) (θ : ℝ) :
    ‖c t * Complex.exp (-Complex.I * (t : ℂ) * θ)‖ ≤ ‖c t‖ := by
  rw [norm_mul, show Complex.exp (-Complex.I * (t : ℂ) * θ) =
      Complex.exp (((-(t : ℝ) * θ : ℝ) : ℂ) * Complex.I) by
    congr 1; simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast]; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma continuous_tsum_trig {c : ℕ → ℂ} (hc : Summable (fun t : ℕ ↦ ‖c t‖)) :
    Continuous (fun θ : ℝ ↦ ∑' t : ℕ, c t * Complex.exp (-Complex.I * (t : ℂ) * θ)) :=
  (tendstoUniformly_tsum_nat hc (trig_term_norm_le c)).continuous
    (Filter.Eventually.of_forall fun _ ↦ by fun_prop).frequently

/-- Limiting Parseval identity on `[0, 2π]` for any absolutely summable sequence `c : ℕ → ℂ`. -/
theorem integral_norm_sq_tsum_trig {c : ℕ → ℂ} (hc : Summable (fun t : ℕ ↦ ‖c t‖)) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖∑' t : ℕ, c t * Complex.exp (-Complex.I * (t : ℂ) * θ)‖ ^ 2) =
      2 * Real.pi * ∑' t : ℕ, ‖c t‖ ^ 2 := by
  let F : ℕ → ℝ → ℂ := fun N θ ↦
    ∑ t ∈ Finset.range N, c t * Complex.exp (-Complex.I * (t : ℂ) * θ)
  let f : ℝ → ℂ := fun θ ↦ ∑' t : ℕ, c t * Complex.exp (-Complex.I * (t : ℂ) * θ)
  have hcont (N : ℕ) : Continuous (fun θ ↦ ‖F N θ‖ ^ 2) := by dsimp only [F]; fun_prop
  have hlhs : Filter.Tendsto (fun N : ℕ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F N θ‖ ^ 2)
      Filter.atTop (nhds (∫ θ in (0 : ℝ)..2 * Real.pi, ‖f θ‖ ^ 2)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (∑' t : ℕ, ‖c t‖) ^ 2)
      (Filter.Eventually.of_forall fun N ↦ (hcont N).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun N ↦ Filter.Eventually.of_forall fun θ _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun t _ ↦ trig_term_norm_le c t θ).trans
            (hc.sum_le_tsum _ fun _ _ ↦ norm_nonneg _))) 2)
      intervalIntegrable_const (Filter.Eventually.of_forall fun θ _ ↦
        ((Summable.of_norm_bounded hc
          (fun t ↦ trig_term_norm_le c t θ)).hasSum.tendsto_sum_nat.norm.pow 2))
  have hrhs := ((summable_norm_sq_of_summable_norm hc).hasSum.tendsto_sum_nat).const_mul
    (2 * Real.pi)
  rw [show (fun N : ℕ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F N θ‖ ^ 2) =
      fun N : ℕ ↦ 2 * Real.pi * ∑ t ∈ Finset.range N, ‖c t‖ ^ 2 from
    funext fun N ↦ integral_norm_sq_trigSum N c] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Generating-function identity on `|z| = 1` for a Schur-annihilated projected causal
trajectory. -/
theorem tsum_projected_traj_diff_eq {n m T : ℕ} {Ac : Matrix (Fin n) (Fin n) ℂ}
    {Bc : Matrix (Fin n) (Fin m) ℂ} {u : ℕ → Fin m → ℂ} (hu : ∀ t, T ≤ t → u t = 0)
    {p : Polynomial ℂ} (hp : p.Monic) (hroots : ∀ μ : ℂ, p.IsRoot μ → ‖μ‖ < 1)
    {v : Fin n → ℂ} (hv : v ᵥ* Polynomial.aeval Ac p = 0) (τ : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    (∑' t : ℕ, (v ⬝ᵥ complexTraj Ac Bc u t - τ * (v ⬝ᵥ complexTraj Ac Bc u (t + 1))) *
        z ^ (-(t : ℤ))) =
      ((1 - τ * z) / p.eval z) * ∑ k : Fin p.natDegree, phiVec p z k *
        ∑ t : Fin T, ((v ᵥ* (Ac ^ k.1 * Bc)) ⬝ᵥ u t.1) * z ^ (-(t.1 : ℤ)) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz; norm_num at hz
  let S : ℕ → ℂ := fun k ↦ ∑' t : ℕ, ((v ᵥ* Ac ^ k) ⬝ᵥ complexTraj Ac Bc u t) * z ^ (-(t : ℤ))
  have hvk (k : ℕ) : (v ᵥ* Ac ^ k) ᵥ* Polynomial.aeval Ac p = 0 := by
    have hc : Ac ^ k * Polynomial.aeval Ac p = Polynomial.aeval Ac p * Ac ^ k := by
      simpa [map_mul, map_pow] using
        congrArg (Polynomial.aeval Ac) (mul_comm (Polynomial.X ^ k) p)
    rw [Matrix.vecMul_vecMul, hc, ← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul]
  have hsum_k (k : ℕ) : Summable (fun t : ℕ ↦
      ((v ᵥ* Ac ^ k) ⬝ᵥ complexTraj Ac Bc u t) * z ^ (-(t : ℤ))) :=
    Summable.of_norm (by simpa [norm_mul, norm_zpow, hz] using
      summable_norm_vecMul_traj hu hp hroots (hvk k))
  have hshift_S (k : ℕ) :
      (∑' t : ℕ, ((v ᵥ* Ac ^ k) ⬝ᵥ complexTraj Ac Bc u (t + 1)) * z ^ (-(t : ℤ))) = z * S k := by
    have hsplit := (hsum_k k).tsum_eq_zero_add
    simp only [complexTraj_zero, dotProduct_zero, zero_mul, zero_add] at hsplit
    dsimp only [S]; rw [hsplit, ← tsum_mul_left]; refine tsum_congr fun t ↦ ?_
    rw [show z ^ (-(t : ℤ)) = z * z ^ (-((t + 1 : ℕ) : ℤ)) by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hz0, _root_.zpow_neg_one]; field_simp]
    ring
  have hdiff_S : (∑' t : ℕ, (v ⬝ᵥ complexTraj Ac Bc u t -
        τ * (v ⬝ᵥ complexTraj Ac Bc u (t + 1))) * z ^ (-(t : ℤ))) = (1 - τ * z) * S 0 := by
    have hsum_succ : Summable (fun t : ℕ ↦
        τ * (((v ᵥ* Ac ^ 0) ⬝ᵥ complexTraj Ac Bc u (t + 1)) * z ^ (-(t : ℤ)))) :=
      Summable.mul_left τ (Summable.of_norm (by
        simpa [pow_zero, Matrix.vecMul_one, norm_mul, norm_zpow, hz] using
          (summable_nat_add_iff 1).mpr (summable_norm_vecMul_traj hu hp hroots hv)))
    rw [show (fun t : ℕ ↦ (v ⬝ᵥ complexTraj Ac Bc u t -
          τ * (v ⬝ᵥ complexTraj Ac Bc u (t + 1))) * z ^ (-(t : ℤ))) = fun t : ℕ ↦
        ((v ᵥ* Ac ^ 0) ⬝ᵥ complexTraj Ac Bc u t) * z ^ (-(t : ℤ)) -
          τ * (((v ᵥ* Ac ^ 0) ⬝ᵥ complexTraj Ac Bc u (t + 1)) * z ^ (-(t : ℤ))) by
        ext t; simp only [pow_zero, Matrix.vecMul_one]; ring,
      (hsum_k 0).tsum_sub hsum_succ, tsum_mul_left, hshift_S 0]; dsimp only [S]; ring
  have hrec_S (k : ℕ) : z * S k - S (k + 1) =
      ∑ t : Fin T, ((v ᵥ* (Ac ^ k * Bc)) ⬝ᵥ u t.1) * z ^ (-(t.1 : ℤ)) := by
    have hu0 (t : ℕ) (ht : t ∉ Finset.range T) :
        ((v ᵥ* (Ac ^ k * Bc)) ⬝ᵥ u t) * z ^ (-(t : ℤ)) = 0 := by
      rw [hu t (Nat.not_lt.mp (Finset.mem_range.not.mp ht)), dotProduct_zero, zero_mul]
    have hpt : (fun t : ℕ ↦ ((v ᵥ* Ac ^ k) ⬝ᵥ complexTraj Ac Bc u (t + 1)) * z ^ (-(t : ℤ))) =
        fun t : ℕ ↦ ((v ᵥ* Ac ^ (k + 1)) ⬝ᵥ complexTraj Ac Bc u t) * z ^ (-(t : ℤ)) +
          ((v ᵥ* (Ac ^ k * Bc)) ⬝ᵥ u t) * z ^ (-(t : ℤ)) := by
      ext t; rw [complexTraj_succ, dotProduct_add, pow_succ, dotProduct_mulVec, dotProduct_mulVec,
        Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]; ring
    have hu_fin : (∑' t : ℕ, ((v ᵥ* (Ac ^ k * Bc)) ⬝ᵥ u t) * z ^ (-(t : ℤ))) =
        ∑ t : Fin T, ((v ᵥ* (Ac ^ k * Bc)) ⬝ᵥ u t.1) * z ^ (-(t.1 : ℤ)) :=
      (tsum_eq_sum hu0).trans (Fin.sum_univ_eq_sum_range _ T).symm
    rw [← hshift_S k, hpt, (hsum_k (k + 1)).tsum_add (summable_of_ne_finset_zero hu0), hu_fin]
    dsimp only [S]; ring
  have hsum_rel : ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * S k = 0 := by
    have hs := hasSum_sum (s := Finset.range (p.natDegree + 1)) fun k _ ↦
      ((hsum_k k).mul_left (p.coeff k)).hasSum
    rw [show (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * S k) = ∑' t : ℕ,
        ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k *
          (((v ᵥ* Ac ^ k) ⬝ᵥ complexTraj Ac Bc u t) * z ^ (-(t : ℤ))) by
      simpa only [S, ← tsum_mul_left] using hs.tsum_eq.symm]
    simp only [show ∀ t : ℕ, (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k *
        (((v ᵥ* Ac ^ k) ⬝ᵥ complexTraj Ac Bc u t) * z ^ (-(t : ℤ)))) = 0 from fun t ↦ by
      simp_rw [← mul_assoc]; rw [← Finset.sum_mul, show (∑ k ∈ Finset.range (p.natDegree + 1),
          p.coeff k * ((v ᵥ* Ac ^ k) ⬝ᵥ complexTraj Ac Bc u t)) =
          (v ᵥ* Polynomial.aeval Ac p) ⬝ᵥ complexTraj Ac Bc u t by
        rw [Polynomial.aeval_eq_sum_range (p := p) Ac, Matrix.vecMul_sum, sum_dotProduct]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul], hv, zero_dotProduct, zero_mul],
      tsum_zero]
  have htel : (∑ k : Fin p.natDegree, phiVec p z k *
        ∑ t : Fin T, ((v ᵥ* (Ac ^ k.1 * Bc)) ⬝ᵥ u t.1) * z ^ (-(t.1 : ℤ))) = p.eval z * S 0 := by
    simp_rw [phiVec_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ phiCoeff p k z *
      ∑ t : Fin T, ((v ᵥ* (Ac ^ k * Bc)) ⬝ᵥ u t.1) * z ^ (-(t.1 : ℤ))) p.natDegree]
    simp_rw [← hrec_S]; exact (sum_phiCoeff_mul_shift p z S).trans (by rw [hsum_rel, sub_zero])
  have hp_ne : p.eval z ≠ 0 := fun hz0 ↦ by linarith [hroots z hz0]
  rw [hdiff_S, htel]; field_simp [hp_ne]

private def zeroExtendU {m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ) (t : ℕ) : Fin m → ℂ :=
  fun j ↦ if ht : t < T then (U j ⟨t, ht⟩ : ℂ) else 0

private lemma complexTraj_zeroExtendU_eq {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) (s : Fin (T + 1)) (i : Fin n) :
    complexTraj (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) (zeroExtendU U) s.1 i =
      (stateTrajMat A B U 0 i s : ℂ) := by
  obtain ⟨k, hk⟩ := s
  induction k generalizing i with
  | zero => change 0 = (stateTrajMat A B U 0 i 0 : ℂ); rw [stateTrajMat_zero, Complex.ofReal_zero]
  | succ k ih =>
    let t : Fin T := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hsucc := congrFun (stateTrajMat_col_succ A B U 0 t) i
    rw [show colVec (0 : Matrix (Fin n) (Fin T) ℝ) t = 0 by ext; simp [colVec_apply],
      add_zero, colVec_apply] at hsucc
    change complexTraj (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
        (zeroExtendU U) (t.1 + 1) i = (stateTrajMat A B U 0 i t.succ : ℂ)
    rw [hsucc, complexTraj_succ, Pi.add_apply, Pi.add_apply]
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_add,
      Complex.ofReal_sum, Complex.ofReal_mul]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [ih j (Nat.lt_trans t.isLt (Nat.lt_succ_self T)), colVec_apply]; rfl
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [zeroExtendU, t.isLt, colVec_apply]

/-- Parseval energy inequality for projected zero-start causal trajectories:
`‖(X⁰)ᵀ v - τ (Y⁰)ᵀ v‖₂ ≤ B_tr ‖H_v U‖_F`. -/
theorem parseval_projected_traj_le {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) {p : Polynomial ℂ}
    (hp : p.Monic) (hroots : ∀ μ : ℂ, p.IsRoot μ → ‖μ‖ < 1) {v : Fin n → ℂ}
    (hv : v ᵥ* Polynomial.aeval (A.map Complex.ofRealHom) p = 0) (τ : ℂ) {B_tr : ℝ}
    (hB_tr0 : 0 ≤ B_tr)
    (hB_tr : ∀ z : ℂ, ‖z‖ = 1 → ‖1 - τ * z‖ * l2VecNormC (phiVec p z) / ‖p.eval z‖ ≤ B_tr) :
    l2VecNormC (((prevBlock (stateTrajMat A B U 0)).map Complex.ofRealHom)ᵀ *ᵥ v -
        τ • (((nextBlock (stateTrajMat A B U 0)).map Complex.ofRealHom)ᵀ *ᵥ v)) ≤
      B_tr * frobeniusNormC ((Matrix.of fun (k : Fin p.natDegree) (j : Fin m) ↦
          (v ᵥ* (A.map Complex.ofRealHom ^ k.1 * B.map Complex.ofRealHom)) j) *
        U.map Complex.ofRealHom) := by
  let Ac := A.map Complex.ofRealHom; let Bc := B.map Complex.ofRealHom
  let Uc := U.map Complex.ofRealHom
  let Xc := (prevBlock (stateTrajMat A B U 0)).map Complex.ofRealHom
  let Yc := (nextBlock (stateTrajMat A B U 0)).map Complex.ofRealHom
  let H_v : Matrix (Fin p.natDegree) (Fin m) ℂ := Matrix.of fun k j ↦ (v ᵥ* (Ac ^ k.1 * Bc)) j
  let u := zeroExtendU U
  have hu : ∀ t, T ≤ t → u t = 0 := fun t ht ↦ by ext j; simp [u, zeroExtendU, Nat.not_lt.mpr ht]
  let s : ℕ → ℂ := fun t ↦ v ⬝ᵥ complexTraj Ac Bc u t
  let c : ℕ → ℂ := fun t ↦ s t - τ * s (t + 1)
  have hs_sum : Summable (fun t : ℕ ↦ ‖s t‖) := summable_norm_vecMul_traj hu hp hroots hv
  have hc_sum : Summable (fun t : ℕ ↦ ‖c t‖) :=
    (hs_sum.add (((summable_nat_add_iff 1).mpr hs_sum).mul_left ‖τ‖)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun t ↦ (norm_sub_le _ _).trans_eq (by rw [norm_mul])
  have hvec_eq (t : Fin T) : (Xcᵀ *ᵥ v - τ • (Ycᵀ *ᵥ v)) t = c t.1 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_transpose, vecMul, dotProduct,
      Xc, Yc, Matrix.map_apply, Complex.ofRealHom_eq_coe, prevBlock_apply, nextBlock_apply]
    simp_rw [← complexTraj_zeroExtendU_eq A B U]; rfl
  have hlhs_le : l2VecNormC (Xcᵀ *ᵥ v - τ • (Ycᵀ *ᵥ v)) ^ 2 ≤ ∑' t : ℕ, ‖c t‖ ^ 2 := by
    rw [l2VecNormC_sq]; simp_rw [hvec_eq]; rw [Fin.sum_univ_eq_sum_range (fun t ↦ ‖c t‖ ^ 2)]
    exact (summable_norm_sq_of_summable_norm hc_sum).sum_le_tsum (Finset.range T) fun _ _ ↦
      sq_nonneg _
  let f : ℝ → ℂ := fun θ ↦ ∑' t : ℕ, c t * Complex.exp (-Complex.I * (t : ℂ) * θ)
  let g : Fin p.natDegree → ℝ → ℂ := fun k θ ↦
    ∑ t : Fin T, (H_v * Uc) k t * Complex.exp (-Complex.I * (t.1 : ℂ) * θ)
  have hf_point (θ : ℝ) : ‖f θ‖ ^ 2 ≤ B_tr ^ 2 * ∑ k : Fin p.natDegree, ‖g k θ‖ ^ 2 := by
    let z : ℂ := Complex.exp (Complex.I * θ)
    have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
    have hgen : f θ = ((1 - τ * z) / p.eval z) * ∑ k : Fin p.natDegree, phiVec p z k * g k θ := by
      dsimp only [f, g]
      simp_rw [show ∀ t : ℕ, Complex.exp (-Complex.I * (t : ℂ) * θ) = z ^ (-(t : ℤ)) from fun t ↦
          by rw [_root_.zpow_neg, zpow_natCast, ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1
             ring,
        show ∀ k (t : Fin T), (H_v * Uc) k t = (v ᵥ* (Ac ^ k.1 * Bc)) ⬝ᵥ u t.1 from fun k t ↦ by
          simp [H_v, Uc, u, zeroExtendU, dotProduct, Matrix.mul_apply, Complex.ofRealHom_eq_coe,
            t.isLt]]
      exact tsum_projected_traj_diff_eq hu hp hroots hv τ hz
    have hcs : ‖∑ k : Fin p.natDegree, phiVec p z k * g k θ‖ ^ 2 ≤
        l2VecNormC (phiVec p z) ^ 2 * ∑ k : Fin p.natDegree, ‖g k θ‖ ^ 2 := by
      rw [l2VecNormC_sq]
      exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)) 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
    rw [hgen, norm_mul, norm_div, mul_pow]
    refine (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    simpa [mul_pow, div_pow, div_mul_eq_mul_div] using pow_le_pow_left₀
      (div_nonneg (mul_nonneg (norm_nonneg _) (l2VecNormC_nonneg _)) (norm_nonneg _))
      (hB_tr z hz) 2
  have hint_le : (∫ θ in (0 : ℝ)..2 * Real.pi, ‖f θ‖ ^ 2) ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi, B_tr ^ 2 * ∑ k : Fin p.natDegree, ‖g k θ‖ ^ 2 :=
    intervalIntegral.integral_mono_on (by positivity)
      (((continuous_tsum_trig hc_sum).norm.pow 2).intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by dsimp only [g]; fun_prop) _ _) fun θ _ ↦ hf_point θ
  have hg_int : (∫ θ in (0 : ℝ)..2 * Real.pi, B_tr ^ 2 * ∑ k : Fin p.natDegree, ‖g k θ‖ ^ 2) =
      2 * Real.pi * (B_tr ^ 2 * frobeniusNormC (H_v * Uc) ^ 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sum Finset.univ
      (f := fun k θ ↦ ‖g k θ‖ ^ 2) fun k _ ↦
        Continuous.intervalIntegrable (by dsimp only [g]; fun_prop) _ _]
    simp_rw [show ∀ k, (∫ θ in (0 : ℝ)..2 * Real.pi, ‖g k θ‖ ^ 2) =
        2 * Real.pi * ∑ t : Fin T, ‖(H_v * Uc) k t‖ ^ 2 from fun k ↦
      integral_norm_sq_trigFin T (fun t ↦ (H_v * Uc) k t),
      ← Finset.mul_sum, frobeniusNormC_sq]; ring
  rw [integral_norm_sq_tsum_trig hc_sum, hg_int] at hint_le
  have hts_le := le_of_mul_le_mul_left hint_le (by positivity : (0 : ℝ) < 2 * Real.pi)
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hB_tr0 (frobeniusNormC_nonneg _))
    (hlhs_le.trans (hts_le.trans_eq (mul_pow B_tr (frobeniusNormC (H_v * Uc)) 2).symm))

/-- Operator-norm form: `‖(X⁰)ᵀ v - τ (Y⁰)ᵀ v‖₂ ≤ B_tr ‖H_v‖ ‖U‖_F`. -/
theorem parseval_projected_traj_le_opNorm {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) {p : Polynomial ℂ}
    (hp : p.Monic) (hroots : ∀ μ : ℂ, p.IsRoot μ → ‖μ‖ < 1) {v : Fin n → ℂ}
    (hv : v ᵥ* Polynomial.aeval (A.map Complex.ofRealHom) p = 0) (τ : ℂ) {B_tr : ℝ}
    (hB_tr0 : 0 ≤ B_tr)
    (hB_tr : ∀ z : ℂ, ‖z‖ = 1 → ‖1 - τ * z‖ * l2VecNormC (phiVec p z) / ‖p.eval z‖ ≤ B_tr) :
    l2VecNormC (((prevBlock (stateTrajMat A B U 0)).map Complex.ofRealHom)ᵀ *ᵥ v -
        τ • (((nextBlock (stateTrajMat A B U 0)).map Complex.ofRealHom)ᵀ *ᵥ v)) ≤
      B_tr * ‖Matrix.of fun (k : Fin p.natDegree) (j : Fin m) ↦
          (v ᵥ* (A.map Complex.ofRealHom ^ k.1 * B.map Complex.ofRealHom)) j‖ *
        frobeniusNormC (U.map Complex.ofRealHom) :=
  (parseval_projected_traj_le A B U hp hroots hv τ hB_tr0 hB_tr).trans
    ((mul_le_mul_of_nonneg_left (frobeniusNormC_mul_le _ _) hB_tr0).trans_eq
      (mul_assoc _ _ _).symm)

/-- Row-norm Frobenius form: `‖(X⁰)ᵀ v - τ (Y⁰)ᵀ v‖₂ ≤ B_tr √(∑_k ‖vᵀ A^k B‖₂²) ‖U‖_F`. -/
theorem parseval_projected_traj_le_rowNorms {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) {p : Polynomial ℂ}
    (hp : p.Monic) (hroots : ∀ μ : ℂ, p.IsRoot μ → ‖μ‖ < 1) {v : Fin n → ℂ}
    (hv : v ᵥ* Polynomial.aeval (A.map Complex.ofRealHom) p = 0) (τ : ℂ) {B_tr : ℝ}
    (hB_tr0 : 0 ≤ B_tr)
    (hB_tr : ∀ z : ℂ, ‖z‖ = 1 → ‖1 - τ * z‖ * l2VecNormC (phiVec p z) / ‖p.eval z‖ ≤ B_tr) :
    l2VecNormC (((prevBlock (stateTrajMat A B U 0)).map Complex.ofRealHom)ᵀ *ᵥ v -
        τ • (((nextBlock (stateTrajMat A B U 0)).map Complex.ofRealHom)ᵀ *ᵥ v)) ≤
      B_tr * Real.sqrt (∑ k : Fin p.natDegree,
          l2VecNormC (v ᵥ* (A.map Complex.ofRealHom ^ k.1 * B.map Complex.ofRealHom)) ^ 2) *
        frobeniusNormC (U.map Complex.ofRealHom) := by
  let H_v : Matrix (Fin p.natDegree) (Fin m) ℂ :=
    Matrix.of fun k j ↦ (v ᵥ* (A.map Complex.ofRealHom ^ k.1 * B.map Complex.ofRealHom)) j
  have hF : frobeniusNormC H_v = Real.sqrt (∑ k : Fin p.natDegree,
      l2VecNormC (v ᵥ* (A.map Complex.ofRealHom ^ k.1 * B.map Complex.ofRealHom)) ^ 2) := by
    rw [frobeniusNormC_def]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [l2VecNormC_sq]; rfl
  exact (parseval_projected_traj_le_opNorm A B U hp hroots hv τ hB_tr0 hB_tr).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((l2OpNorm_le_frobeniusNormC H_v).trans_eq hF) hB_tr0)
      (frobeniusNormC_nonneg _))

end FrobeniusAndParseval

/-! ### 3. Stable-Disk Coefficients, Telescoping, and Central-Binomial Bound -/
section StableDisk

/-- Stable-disk coefficient `a_{d,k}(r)` from `\eqref{eq:stable-coefficient}`. -/
def stableGapCoeff (d k : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico k d, (j.choose k : ℝ) * r ^ (j - k) * (1 - r) ^ (d - 1 - j)
lemma stableGapCoeff_def (d k : ℕ) (r : ℝ) : stableGapCoeff d k r =
    ∑ j ∈ Finset.Ico k d, (j.choose k : ℝ) * r ^ (j - k) * (1 - r) ^ (d - 1 - j) := by rfl
lemma stableGapCoeff_nonneg (d k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ stableGapCoeff d k r :=
  stableGapCoeff_def d k r ▸ Finset.sum_nonneg fun _ _ ↦ by have := sub_nonneg.mpr hr1; positivity

/-- Stable-disk coefficient norm `R_d(r)` from `\eqref{eq:stable-coefficient}`. -/
def stableGapNorm (d : ℕ) (r : ℝ) : ℝ :=
  Real.sqrt (∑ k ∈ Finset.range d, stableGapCoeff d k r ^ 2)
lemma stableGapNorm_def (d : ℕ) (r : ℝ) :
    stableGapNorm d r = Real.sqrt (∑ k ∈ Finset.range d, stableGapCoeff d k r ^ 2) := by rfl
lemma stableGapNorm_nonneg (d : ℕ) (r : ℝ) : 0 ≤ stableGapNorm d r := Real.sqrt_nonneg _
lemma stableGapNorm_sq (d : ℕ) (r : ℝ) :
    stableGapNorm d r ^ 2 = ∑ k ∈ Finset.range d, stableGapCoeff d k r ^ 2 :=
  stableGapNorm_def d r ▸ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma prod_range_sub_prod_range {R : Type*} [CommRing R] (a b : ℕ → R) :
    ∀ d : ℕ, (∏ j ∈ Finset.range d, a j) - (∏ j ∈ Finset.range d, b j) =
      ∑ j ∈ Finset.range d, (∏ l ∈ Finset.range j, b l) * (a j - b j) *
        (∏ l ∈ Finset.Ico (j + 1) d, a l)
  | 0 => by simp
  | d + 1 => by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ,
      show (∏ j ∈ Finset.range d, a j) * a d - (∏ j ∈ Finset.range d, b j) * b d =
        ((∏ j ∈ Finset.range d, a j) - (∏ j ∈ Finset.range d, b j)) * a d +
          (∏ j ∈ Finset.range d, b j) * (a d - b d) by ring,
      prod_range_sub_prod_range a b d, Finset.sum_mul, Finset.Ico_self, Finset.prod_empty,
      mul_one]
    congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.prod_Ico_succ_top (Finset.mem_range.mp hj)]; ring

/-- Polynomial telescoping divided-difference identity for `p = ∏_j (X - C (λ_j))`. -/
theorem prod_X_sub_C_eval_sub_eval {d : ℕ} (lam : Fin d → ℂ) (z w : ℂ) :
    (∏ j : Fin d, (Polynomial.X - Polynomial.C (lam j))).eval z -
        (∏ j : Fin d, (Polynomial.X - Polynomial.C (lam j))).eval w =
      (z - w) * ∑ j : Fin d,
        (∏ l ∈ Finset.univ.filter (· < j), (w - lam l)) *
        (∏ l ∈ Finset.univ.filter (j < ·), (z - lam l)) := by
  let a : ℕ → ℂ := fun j ↦ if hj : j < d then z - lam ⟨j, hj⟩ else 1
  let b : ℕ → ℂ := fun j ↦ if hj : j < d then w - lam ⟨j, hj⟩ else 1
  have hprod (x : ℂ) (f : ℕ → ℂ) (hf : ∀ j : Fin d, f j.1 = x - lam j) :
      (∏ j : Fin d, (Polynomial.X - Polynomial.C (lam j))).eval x =
        ∏ j ∈ Finset.range d, f j := by
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact (Finset.prod_congr rfl fun j _ ↦ (hf j).symm).trans (Fin.prod_univ_eq_prod_range f d)
  let rhs : ℕ → ℂ := fun j ↦ if hj : j < d then
    (∏ l ∈ Finset.univ.filter (· < (⟨j, hj⟩ : Fin d)), (w - lam l)) *
      (∏ l ∈ Finset.univ.filter ((⟨j, hj⟩ : Fin d) < ·), (z - lam l)) else 0
  have hrhs : (∑ j : Fin d, (∏ l ∈ Finset.univ.filter (· < j), (w - lam l)) *
        (∏ l ∈ Finset.univ.filter (j < ·), (z - lam l))) = ∑ j ∈ Finset.range d, rhs j :=
    (Finset.sum_congr rfl fun j _ ↦ by simp [rhs, j.2]).trans (Fin.sum_univ_eq_sum_range rhs d)
  rw [hprod z a fun j ↦ by simp [a, j.2], hprod w b fun j ↦ by simp [b, j.2],
    prod_range_sub_prod_range a b d, hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j < d := Finset.mem_range.mp hj
  have hflt : (∏ l ∈ Finset.univ.filter (· < (⟨j, hjd⟩ : Fin d)), (w - lam l)) =
      ∏ l ∈ Finset.range j, b l := Finset.prod_bij (fun (l : Fin d) _ ↦ l.1)
    (fun l hl ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hl).2))
    (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) hjd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    fun l _ ↦ by simp [b, l.2]
  have hfgt : (∏ l ∈ Finset.univ.filter ((⟨j, hjd⟩ : Fin d) < ·), (z - lam l)) =
      ∏ l ∈ Finset.Ico (j + 1) d, a l := Finset.prod_bij (fun (l : Fin d) _ ↦ l.1)
    (fun l hl ↦ Finset.mem_Ico.mpr ⟨Fin.lt_def.mp (Finset.mem_filter.mp hl).2, l.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
    fun l _ ↦ by simp [a, l.2]
  simp only [rhs, hjd, ↓reduceDIte, hflt, hfgt, a, b]; ring

private lemma coeff_prod_X_sub_C_norm_le {ι : Type*} (s : Finset ι) (lam : ι → ℂ) {r : ℝ}
    (hr0 : 0 ≤ r) (hlam : ∀ l ∈ s, ‖lam l‖ ≤ r) (k : ℕ) :
    ‖(∏ l ∈ s, (Polynomial.X - Polynomial.C (lam l))).coeff k‖ ≤
      (s.card.choose k : ℝ) * r ^ (s.card - k) := by
  classical
  induction s using Finset.induction generalizing k with
  | empty => cases k <;> simp [Polynomial.coeff_one]
  | @insert a s ha ih =>
    have has : ∀ l ∈ s, ‖lam l‖ ≤ r := fun l hl ↦ hlam l (Finset.mem_insert_of_mem hl)
    have ha_norm : ‖lam a‖ ≤ r := hlam a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, sub_mul]
    cases k with
    | zero =>
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
        zero_sub, norm_neg, norm_mul, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        pow_succ']
      exact mul_le_mul ha_norm (by simpa using ih has 0) (norm_nonneg _) hr0
    | succ m =>
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      refine ((norm_sub_le _ _).trans_eq (by rw [norm_mul])).trans ((add_le_add (ih has m)
        (mul_le_mul ha_norm (ih has (m + 1)) (norm_nonneg _) hr0)).trans_eq ?_)
      by_cases hm : m + 1 ≤ s.card
      · rw [show s.card + 1 - (m + 1) = s.card - m by omega,
          show s.card - m = s.card - (m + 1) + 1 by omega, pow_succ', Nat.choose_succ_succ,
          Nat.cast_add]; ring
      · have hch0 : s.card.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm)
        rw [hch0, show s.card - m = 0 by omega, show s.card + 1 - (m + 1) = 0 by omega,
          Nat.choose_succ_succ, hch0, add_zero]; simp

private lemma phiCoeff_prod_range_eq {d : ℕ} (lamN : ℕ → ℂ) (z : ℂ) {k : ℕ} (hk : k < d) :
    phiCoeff (∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (lamN j))) k z =
      ∑ j ∈ Finset.range d,
        (∏ l ∈ Finset.range j, (Polynomial.X - Polynomial.C (lamN l))).coeff k *
          (∏ l ∈ Finset.Ico (j + 1) d, (z - lamN l)) := by
  let p := ∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (lamN j))
  have hp_deg : p.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
  let Q₁ := ∑ m ∈ Finset.range d, Polynomial.C (phiCoeff p m z) * Polynomial.X ^ m
  let Q₂ := ∑ j ∈ Finset.range d, (∏ l ∈ Finset.range j, (Polynomial.X - Polynomial.C (lamN l))) *
    Polynomial.C (∏ l ∈ Finset.Ico (j + 1) d, (z - lamN l))
  have hQ₁ : (Polynomial.C z - Polynomial.X) * Q₁ = Polynomial.C (p.eval z) - p := by
    dsimp only [Q₁]; rw [← hp_deg]; exact C_sub_X_mul_sum_phiCoeff p z
  have hQ₂ : (Polynomial.C z - Polynomial.X) * Q₂ = Polynomial.C (p.eval z) - p := by
    apply Polynomial.funext; intro w
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      eval_sum_poly, Polynomial.eval_prod, Q₂, p]
    rw [prod_range_sub_prod_range (fun l ↦ z - lamN l) (fun l ↦ w - lamN l) d, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun j _ ↦ by
      rw [show (z - lamN j) - (w - lamN j) = z - w by ring]; ring).symm
  have hCX : Polynomial.C z - Polynomial.X ≠ 0 := fun h0 ↦ by
    have hd := congrArg (·.eval (z + 1)) h0; simp at hd
  have hc := congrArg (·.coeff k) (mul_left_cancel₀ hCX (hQ₁.trans hQ₂.symm))
  dsimp only [Q₁, Q₂] at hc; rw [coeff_sum_poly, coeff_sum_poly] at hc
  simp_rw [Polynomial.coeff_mul_C] at hc
  simpa [Finset.mem_range.mpr hk] using hc

/-- Unit-circle stable-disk transfer bound: for `1 ≤ d`, `0 ≤ r < 1`, `‖λ_j‖ ≤ r`,
`τ = \overline{λ_0}`, and `|z| = 1`,
`|1 - τ z| ‖φ_p(z)‖₂ / |p(z)| ≤ R_d(r) / (1 - r)^{d - 1}`. -/
theorem stable_disk_transfer_bound {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (lam : Fin d → ℂ) (hlam : ∀ j : Fin d, ‖lam j‖ ≤ r) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - star (lam ⟨0, hd⟩) * z‖ *
        l2VecNormC (phiVec (∏ j : Fin d, (Polynomial.X - Polynomial.C (lam j))) z) /
        ‖(∏ j : Fin d, (Polynomial.X - Polynomial.C (lam j))).eval z‖ ≤
      stableGapNorm d r / (1 - r) ^ (d - 1) := by
  let lamN : ℕ → ℂ := fun j ↦ if hj : j < d then lam ⟨j, hj⟩ else 0
  let p : Polynomial ℂ := ∏ j : Fin d, (Polynomial.X - Polynomial.C (lam j))
  have hp_eq : p = ∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (lamN j)) :=
    (Finset.prod_congr rfl fun j _ ↦ by simp [lamN, j.2]).trans
      (Fin.prod_univ_eq_prod_range (fun j ↦ Polynomial.X - Polynomial.C (lamN j)) d)
  have hp_deg : p.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hlamN : ∀ l < d, ‖lamN l‖ ≤ r := fun l hl ↦ by simp [lamN, hl, hlam]
  have hdiff_ge : ∀ l < d, 1 - r ≤ ‖z - lamN l‖ := fun l hl ↦ by
    have h1 := norm_sub_norm_le z (lamN l); rw [hz] at h1; linarith [hlamN l hl]
  have hp_eval : p.eval z = ∏ l ∈ Finset.range d, (z - lamN l) := by
    rw [hp_eq, Polynomial.eval_prod]
    simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hpz_pos : 0 < ‖p.eval z‖ := by
    rw [hp_eval, Complex.norm_prod]
    exact Finset.prod_pos fun l hl ↦ h1r.trans_le (hdiff_ge l (Finset.mem_range.mp hl))
  have htau_eq : ‖1 - star (lam ⟨0, hd⟩) * z‖ = ‖z - lamN 0‖ := by
    have hconj : z * star z = 1 := by
      rw [← starRingEnd_apply, Complex.mul_conj', hz, Complex.ofReal_one, one_pow]
    rw [show lamN 0 = lam ⟨0, hd⟩ by dsimp only [lamN]; split_ifs <;> [rfl; omega],
      show 1 - star (lam ⟨0, hd⟩) * z = z * star (z - lam ⟨0, hd⟩) by
        rw [star_sub, mul_sub, hconj, mul_comm z], norm_mul, hz, one_mul, norm_star]
  have hterm_le (k : Fin d) : ‖1 - star (lam ⟨0, hd⟩) * z‖ * ‖phiCoeff p k.1 z‖ / ‖p.eval z‖ ≤
      stableGapCoeff d k.1 r / (1 - r) ^ (d - 1) := by
    rw [htau_eq, hp_eq, phiCoeff_prod_range_eq lamN z k.2, ← hp_eq]
    have hj_bound (j : ℕ) (hjd : j < d) :
        ‖z - lamN 0‖ * ‖∏ l ∈ Finset.Ico (j + 1) d, (z - lamN l)‖ / ‖p.eval z‖ ≤
          (1 - r) ^ (d - 1 - j) / (1 - r) ^ (d - 1) := by
      have hp_split : p.eval z = (z - lamN 0) * (∏ l ∈ Finset.Ico 1 (j + 1), (z - lamN l)) *
          (∏ l ∈ Finset.Ico (j + 1) d, (z - lamN l)) := by
        rw [hp_eval, ← Finset.prod_range_mul_prod_Ico _ (Nat.succ_le_of_lt hjd),
          Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (Nat.succ_pos j)]
      have hmid : (1 - r) ^ j ≤ ‖∏ l ∈ Finset.Ico 1 (j + 1), (z - lamN l)‖ := by
        rw [Complex.norm_prod, ← show ∏ _l ∈ Finset.Ico 1 (j + 1), (1 - r) = (1 - r) ^ j by
          rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel]]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ h1r.le) fun l hl ↦
          hdiff_ge l (lt_of_lt_of_le (Finset.mem_Ico.mp hl).2 hjd)
      rw [div_le_div_iff₀ hpz_pos (pow_pos h1r _), hp_split, norm_mul, norm_mul,
        show (1 - r) ^ (d - 1) = (1 - r) ^ (d - 1 - j) * (1 - r) ^ j by
          rw [← pow_add]; congr 1; omega]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hmid
        (show 0 ≤ ‖z - lamN 0‖ * ‖∏ l ∈ Finset.Ico (j + 1) d, (z - lamN l)‖ *
          (1 - r) ^ (d - 1 - j) by positivity)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)) (norm_nonneg _)) hpz_pos.le).trans ?_
    rw [Finset.mul_sum, Finset.sum_div]
    calc ∑ j ∈ Finset.range d, ‖z - lamN 0‖ * (‖(∏ l ∈ Finset.range j,
            (Polynomial.X - Polynomial.C (lamN l))).coeff k.1‖ *
            ‖∏ l ∈ Finset.Ico (j + 1) d, (z - lamN l)‖) / ‖p.eval z‖
        ≤ ∑ j ∈ Finset.range d, ((1 - r) ^ (d - 1 - j) / (1 - r) ^ (d - 1)) *
            ((j.choose k.1 : ℝ) * r ^ (j - k.1)) := Finset.sum_le_sum fun j hj ↦ by
          have hjd : j < d := Finset.mem_range.mp hj
          have hP := coeff_prod_X_sub_C_norm_le (Finset.range j) lamN hr0
            (fun l hl ↦ hlamN l (lt_trans (Finset.mem_range.mp hl) hjd)) k.1
          rw [Finset.card_range] at hP
          calc _ = (‖z - lamN 0‖ * ‖∏ l ∈ Finset.Ico (j + 1) d, (z - lamN l)‖ / ‖p.eval z‖) *
                  ‖(∏ l ∈ Finset.range j, (Polynomial.X - Polynomial.C (lamN l))).coeff k.1‖ := by
                ring
            _ ≤ _ := mul_le_mul (hj_bound j hjd) hP (norm_nonneg _) (by positivity)
      _ = stableGapCoeff d k.1 r / (1 - r) ^ (d - 1) := by
          rw [stableGapCoeff_def, Finset.range_eq_Ico,
            ← Finset.sum_Ico_consecutive _ (Nat.zero_le k.1) k.2.le,
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Nat.choose_eq_zero_of_lt (Finset.mem_Ico.mp hj).2]; simp,
            zero_add, Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq : (‖1 - star (lam ⟨0, hd⟩) * z‖ * l2VecNormC (phiVec p z) / ‖p.eval z‖) ^ 2 ≤
      (stableGapNorm d r / (1 - r) ^ (d - 1)) ^ 2 := by
    rw [div_pow, mul_pow, l2VecNormC_sq, Finset.mul_sum, Finset.sum_div, div_pow,
      stableGapNorm_sq, Finset.sum_div]
    simp_rw [phiVec_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      ‖1 - star (lam ⟨0, hd⟩) * z‖ ^ 2 * ‖phiCoeff p k z‖ ^ 2 / ‖p.eval z‖ ^ 2) p.natDegree,
      hp_deg]
    exact Finset.sum_le_sum fun k hk ↦ by
      simpa [mul_pow, div_pow] using
        pow_le_pow_left₀ (by positivity) (hterm_le ⟨k, Finset.mem_range.mp hk⟩) 2
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (div_nonneg (stableGapNorm_nonneg d r) (pow_nonneg h1r.le _)) hsq

/-- Binomial bound for individual stable-disk coefficients: `a_{d,k}(r) ≤ \binom{d-1}{k}`
when `0 ≤ r < 1`. -/
theorem stableGapCoeff_le_choose (d k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    stableGapCoeff d k r ≤ ((d - 1).choose k : ℝ) := by
  by_cases hkd : k < d; swap
  · rw [stableGapCoeff_def, Finset.Ico_eq_empty_of_le (Nat.not_lt.mp hkd), Finset.sum_empty]
    exact Nat.cast_nonneg _
  have h1 : stableGapCoeff d k r ≤
      ((d - 1).choose k : ℝ) * ∑ j ∈ Finset.Ico k d, r ^ (j - k) * (1 - r) ^ (d - 1 - j) := by
    rw [stableGapCoeff_def, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose k
      (Nat.le_pred_of_lt (Finset.mem_Ico.mp hj).2)))
      (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg (sub_nonneg.mpr hr1.le) _))
  have h2 : ∑ j ∈ Finset.Ico k d, r ^ (j - k) * (1 - r) ^ (d - 1 - j) ≤ 1 := by
    rw [Finset.sum_Ico_eq_sum_range, show d - k = d - 1 - k + 1 by omega]
    calc ∑ m ∈ Finset.range (d - 1 - k + 1), r ^ (k + m - k) * (1 - r) ^ (d - 1 - (k + m))
        = ∑ m ∈ Finset.range (d - 1 - k + 1), r ^ m * (1 - r) ^ (d - 1 - k - m) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [Nat.add_sub_cancel_left, show d - 1 - (k + m) = d - 1 - k - m by omega]
      _ ≤ (r + (1 - r)) ^ (d - 1 - k) := by
          rw [add_pow]; exact Finset.sum_le_sum fun m hm ↦ le_mul_of_one_le_right
            (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg (sub_nonneg.mpr hr1.le) _))
            (by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
      _ = 1 := by simp
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans_eq (mul_one _))

/-- Central-binomial bound for the stable-disk norm (`\eqref{eq:stable-sharper}`):
`R_d(r) ≤ √\binom{2d-2}{d-1}` when `1 ≤ d` and `0 ≤ r < 1`. -/
theorem stableGapNorm_le_sqrt_centralBinom {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) : stableGapNorm d r ≤ Real.sqrt (((2 * d - 2).choose (d - 1) : ℕ) : ℝ) := by
  rw [stableGapNorm_def]; refine Real.sqrt_le_sqrt ?_
  calc ∑ k ∈ Finset.range d, stableGapCoeff d k r ^ 2
      ≤ ∑ k ∈ Finset.range d, ((d - 1).choose k : ℝ) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀
          (stableGapCoeff_nonneg d k hr0 hr1.le) (stableGapCoeff_le_choose d k hr0 hr1) 2
    _ = (((2 * d - 2).choose (d - 1) : ℕ) : ℝ) := by
        rw [show 2 * d - 2 = 2 * (d - 1) by omega, show d = (d - 1) + 1 by omega]
        exact_mod_cast Nat.sum_range_choose_sq (d - 1)

end StableDisk
end Papers.arxiv_2610_02187
