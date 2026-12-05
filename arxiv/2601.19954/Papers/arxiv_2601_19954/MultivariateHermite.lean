module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alistair Shilton, "A General Multiplication
   Theorem for Multivariate Hermite Polynomials", arXiv:2601.19954 (v1),
   https://arxiv.org/abs/2601.19954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Multivariate Hermite Polynomials and Exponential Generating Function

This module formalizes the multivariate Hermite polynomials `H_k(x; Σ)` indexed by multi-indices
`k : Fin n → ℕ` with symmetric positive definite covariance matrix `Σ : Matrix (Fin n) (Fin n) ℝ`,
their specialization to the multivariate probabilists' (`Σ = I`) and physicists' (`Σ = (1/2) I`)
Hermite polynomials as products of univariate Hermite polynomials, and their multivariate
exponential generating function (`\label{eq:crux}` in `arXiv:2601.19954v1`, Proposition 6 of
Rahman 2017):

  `∑' k : Fin n → ℕ, (t ^ k / k!) * H_k(x; Σ) = exp (tᵀ Σ⁻¹ x - (1 / 2) tᵀ Σ⁻¹ t)`.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Polynomial

/-- Physicists' Hermite polynomial `H_n(x)` over `ℤ[X]`. -/
noncomputable def physicistsHermite : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => 2 * X * physicistsHermite n - derivative (physicistsHermite n)

/-- Relation between physicists' and probabilists' Hermite polynomials over `ℝ`. -/
theorem aeval_physicistsHermite_eq_hermite_real (n : ℕ) (x : ℝ) :
    aeval x (physicistsHermite n) =
      aeval (Real.sqrt 2 * x) (hermite n) * Real.sqrt 2 ^ n := by
  induction n generalizing x with
  | zero => simp [physicistsHermite, hermite_zero]
  | succ n ih =>
    have hderiv_lhs :
        deriv (fun z : ℝ ↦ aeval z (physicistsHermite n)) x =
          aeval x (derivative (physicistsHermite n)) := by
      have hd := ((physicistsHermite n).map (algebraMap ℤ ℝ)).hasDerivAt x
      have hfn :
          (fun z : ℝ ↦ eval z ((physicistsHermite n).map (algebraMap ℤ ℝ))) =
            fun z : ℝ ↦ aeval z (physicistsHermite n) := by
        ext z
        rw [eval_map, aeval_def]
      rw [hfn] at hd
      rw [hd.deriv, derivative_map, eval_map, aeval_def]
    have hderiv_rhs :
        deriv (fun z : ℝ ↦ aeval (Real.sqrt 2 * z) (hermite n) * Real.sqrt 2 ^ n) x =
          aeval (Real.sqrt 2 * x) (derivative (hermite n)) * Real.sqrt 2 ^ (n + 1) := by
      have hd1 := ((hermite n).map (algebraMap ℤ ℝ)).hasDerivAt (Real.sqrt 2 * x)
      have hfn1 :
          (fun w : ℝ ↦ eval w ((hermite n).map (algebraMap ℤ ℝ))) =
            fun w : ℝ ↦ aeval w (hermite n) := by
        ext w
        rw [eval_map, aeval_def]
      rw [hfn1] at hd1
      have hd2 := (hd1.comp x ((hasDerivAt_id x).const_mul (Real.sqrt 2))).mul_const
        (Real.sqrt 2 ^ n)
      have hd2' :
          HasDerivAt (fun z : ℝ ↦ aeval (Real.sqrt 2 * z) (hermite n) * Real.sqrt 2 ^ n)
            (eval (Real.sqrt 2 * x) (derivative ((hermite n).map (algebraMap ℤ ℝ))) *
              (Real.sqrt 2 * 1) * Real.sqrt 2 ^ n) x := hd2
      rw [hd2'.deriv, derivative_map, eval_map, aeval_def, pow_succ']
      ring
    have hfn_eq :
        (fun z : ℝ ↦ aeval z (physicistsHermite n)) =
          fun z : ℝ ↦ aeval (Real.sqrt 2 * z) (hermite n) * Real.sqrt 2 ^ n := by
      ext z
      exact ih z
    have hderiv :
        aeval x (derivative (physicistsHermite n)) =
          aeval (Real.sqrt 2 * x) (derivative (hermite n)) * Real.sqrt 2 ^ (n + 1) := by
      rw [← hderiv_lhs, hfn_eq, hderiv_rhs]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    change aeval x (2 * X * physicistsHermite n - derivative (physicistsHermite n)) = _
    simp only [map_sub, map_mul, map_ofNat, aeval_X]
    rw [ih x, hderiv, hermite_succ]
    simp only [map_sub, map_mul, aeval_X]
    rw [pow_succ']
    ring_nf
    rw [h2]
    ring

end Polynomial

namespace Papers.arxiv_2601_19954

open Matrix Polynomial
open scoped Nat

/-! ### 1. Multivariate Partial Derivatives and Multivariate Hermite Polynomials -/

/-- Coordinate-wise partial derivative `∂_{x_i} f(x)` on `Fin n → ℝ`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ f (Function.update x i s)) (x i)

/-- Unapplied definitional equation for `partialDeriv`. -/
theorem partialDeriv_def {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) :
    partialDeriv i f = fun x ↦ deriv (fun s : ℝ ↦ f (Function.update x i s)) (x i) := by
  delta partialDeriv
  rfl

/-- Applied definitional equation for `partialDeriv`. -/
@[simp]
theorem partialDeriv_apply {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i f x = deriv (fun s : ℝ ↦ f (Function.update x i s)) (x i) := by
  delta partialDeriv
  rfl

/-- Iterated coordinate-wise multi-index partial derivative `(∂ / ∂x)^k f(x)` on `Fin n → ℝ`. -/
noncomputable def multiPartialDeriv {n : ℕ} (k : Fin n → ℕ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  (List.finRange n).foldr (fun i g ↦ (partialDeriv i)^[k i] g) f x

/-- Unapplied definitional equation for `multiPartialDeriv`. -/
theorem multiPartialDeriv_def {n : ℕ} (k : Fin n → ℕ) (f : (Fin n → ℝ) → ℝ) :
    multiPartialDeriv k f =
      fun x ↦ (List.finRange n).foldr (fun i g ↦ (partialDeriv i)^[k i] g) f x := by
  delta multiPartialDeriv
  rfl

/-- Applied definitional equation for `multiPartialDeriv`. -/
@[simp]
theorem multiPartialDeriv_apply {n : ℕ} (k : Fin n → ℕ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    multiPartialDeriv k f x =
      (List.finRange n).foldr (fun i g ↦ (partialDeriv i)^[k i] g) f x := by
  delta multiPartialDeriv
  rfl

/-- Multivariate Hermite polynomial `H_k(x; Σ)` with covariance matrix `Σ` and multi-index
`k : Fin n → ℕ`. -/
noncomputable def mvHermite {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℕ)
    (x : Fin n → ℝ) : ℝ :=
  (-1 : ℝ) ^ (∑ i, k i) * Real.exp ((1 / 2 : ℝ) * (x ⬝ᵥ (S⁻¹ *ᵥ x))) *
    multiPartialDeriv k (fun y ↦ Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ (S⁻¹ *ᵥ y)))) x

/-- Unapplied definitional equation for `mvHermite`. -/
theorem mvHermite_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℕ) :
    mvHermite S k = fun x ↦
      (-1 : ℝ) ^ (∑ i, k i) * Real.exp ((1 / 2 : ℝ) * (x ⬝ᵥ (S⁻¹ *ᵥ x))) *
        multiPartialDeriv k (fun y ↦ Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ (S⁻¹ *ᵥ y)))) x := by
  delta mvHermite
  rfl

/-- Applied definitional equation for `mvHermite`. -/
@[simp]
theorem mvHermite_apply {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℕ)
    (x : Fin n → ℝ) :
    mvHermite S k x =
      (-1 : ℝ) ^ (∑ i, k i) * Real.exp ((1 / 2 : ℝ) * (x ⬝ᵥ (S⁻¹ *ᵥ x))) *
        multiPartialDeriv k (fun y ↦ Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ (S⁻¹ *ᵥ y)))) x := by
  delta mvHermite
  rfl

/-! ### 2. Recursion and Product/Translation Properties of `multiPartialDeriv` -/

private theorem update_cons_zero_eq {α : Type*} {m : ℕ} (x₀ s : α) (y : Fin m → α) :
    Function.update (Fin.cons x₀ y : Fin (m + 1) → α) 0 s = Fin.cons s y := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp

private theorem update_cons_succ_eq {α : Type*} {m : ℕ} (x₀ s : α) (y : Fin m → α) (j : Fin m) :
    Function.update (Fin.cons x₀ y : Fin (m + 1) → α) j.succ s =
      Fin.cons x₀ (Function.update y j s) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
  · intro r
    by_cases hr : r = j <;> simp [hr]

private theorem fin_zero_eq_cons_zero {α : Type*} [Zero α] {m : ℕ} :
    (0 : Fin (m + 1) → α) = Fin.cons 0 0 := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp

private theorem partialDeriv_zero_cons {m : ℕ} (g : (Fin (m + 1) → ℝ) → ℝ)
    (x₀ : ℝ) (y : Fin m → ℝ) :
    partialDeriv 0 g (Fin.cons x₀ y) = deriv (fun s : ℝ ↦ g (Fin.cons s y)) x₀ := by
  simp only [partialDeriv_apply, Fin.cons_zero]
  congr 1
  ext s
  rw [update_cons_zero_eq]

private theorem iterate_partialDeriv_zero_cons {m : ℕ} (r : ℕ) (g : (Fin (m + 1) → ℝ) → ℝ)
    (x₀ : ℝ) (y : Fin m → ℝ) :
    ((partialDeriv 0)^[r] g) (Fin.cons x₀ y) = deriv^[r] (fun s : ℝ ↦ g (Fin.cons s y)) x₀ := by
  induction r generalizing g x₀ with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', partialDeriv_zero_cons]
    congr 1
    ext s
    exact ih g s

private theorem partialDeriv_succ_cons {m : ℕ} (j : Fin m) (g : (Fin (m + 1) → ℝ) → ℝ)
    (x₀ : ℝ) (y : Fin m → ℝ) :
    partialDeriv j.succ g (Fin.cons x₀ y) =
      partialDeriv j (fun z : Fin m → ℝ ↦ g (Fin.cons x₀ z)) y := by
  simp only [partialDeriv_apply, Fin.cons_succ]
  congr 1
  ext s
  rw [update_cons_succ_eq]

private theorem iterate_partialDeriv_succ_cons {m : ℕ} (r : ℕ) (j : Fin m)
    (g : (Fin (m + 1) → ℝ) → ℝ) (x₀ : ℝ) (y : Fin m → ℝ) :
    ((partialDeriv j.succ)^[r] g) (Fin.cons x₀ y) =
      ((partialDeriv j)^[r] (fun z : Fin m → ℝ ↦ g (Fin.cons x₀ z))) y := by
  induction r generalizing g y with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', partialDeriv_succ_cons]
    congr 1
    ext z
    exact ih g z

private theorem foldr_finSucc_cons {m : ℕ} (l : List (Fin m)) (k : Fin (m + 1) → ℕ)
    (f : (Fin (m + 1) → ℝ) → ℝ) (x₀ : ℝ) :
    (fun y : Fin m → ℝ ↦
      ((l.map Fin.succ).foldr (fun i g ↦ (partialDeriv i)^[k i] g) f) (Fin.cons x₀ y)) =
      (l.foldr (fun j g ↦ (partialDeriv j)^[k j.succ] g)
        (fun z : Fin m → ℝ ↦ f (Fin.cons x₀ z))) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    ext y
    simp only [List.map_cons, List.foldr_cons]
    rw [iterate_partialDeriv_succ_cons, ih]

private theorem multiPartialDeriv_succ {m : ℕ} (k : Fin (m + 1) → ℕ)
    (f : (Fin (m + 1) → ℝ) → ℝ) (x₀ : ℝ) (y : Fin m → ℝ) :
    multiPartialDeriv k f (Fin.cons x₀ y) =
      deriv^[k 0] (fun s : ℝ ↦ multiPartialDeriv (Fin.tail k)
        (fun z : Fin m → ℝ ↦ f (Fin.cons s z)) y) x₀ := by
  rw [multiPartialDeriv_apply, List.finRange_succ, List.foldr_cons,
    iterate_partialDeriv_zero_cons]
  have hfun :
      (fun s : ℝ ↦
        ((List.map Fin.succ (List.finRange m)).foldr
          (fun i g ↦ (partialDeriv i)^[k i] g) f) (Fin.cons s y)) =
        fun s : ℝ ↦
          multiPartialDeriv (Fin.tail k) (fun z : Fin m → ℝ ↦ f (Fin.cons s z)) y := by
    ext s
    simp only [multiPartialDeriv_apply]
    exact congrFun (foldr_finSucc_cons (List.finRange m) k f s) y
  rw [hfun]

private theorem iterate_deriv_const_mul (r : ℕ) (c : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    deriv^[r] (fun s ↦ c * h s) x = c * deriv^[r] h x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : deriv^[r] (fun s ↦ c * h s) = fun s ↦ c * deriv^[r] h s := funext ih
    rw [heq, deriv_const_mul_field]

private theorem iterate_deriv_mul_const (r : ℕ) (h : ℝ → ℝ) (c : ℝ) (x : ℝ) :
    deriv^[r] (fun s ↦ h s * c) x = deriv^[r] h x * c := by
  simpa [mul_comm] using iterate_deriv_const_mul r c h x

private theorem multiPartialDeriv_const_mul {n : ℕ} (k : Fin n → ℕ) (c : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    multiPartialDeriv k (fun y ↦ c * f y) x = c * multiPartialDeriv k f x := by
  induction n with
  | zero => simp [multiPartialDeriv_apply]
  | succ m ih =>
    rw [← Fin.cons_self_tail x, multiPartialDeriv_succ, multiPartialDeriv_succ]
    have h1 : (fun s : ℝ ↦ multiPartialDeriv (Fin.tail k) (fun z ↦ c * f (Fin.cons s z))
        (Fin.tail x)) =
        fun s : ℝ ↦ c * multiPartialDeriv (Fin.tail k) (fun z ↦ f (Fin.cons s z))
          (Fin.tail x) := by
      ext s
      exact ih (Fin.tail k) (fun z ↦ f (Fin.cons s z)) (Fin.tail x)
    rw [h1, iterate_deriv_const_mul]

private theorem multiPartialDeriv_prod {n : ℕ} (k : Fin n → ℕ) (f : Fin n → ℝ → ℝ)
    (x : Fin n → ℝ) :
    multiPartialDeriv k (fun y ↦ ∏ i, f i (y i)) x = ∏ i, deriv^[k i] (f i) (x i) := by
  induction n with
  | zero => simp [multiPartialDeriv_apply]
  | succ m ih =>
    rw [← Fin.cons_self_tail x, multiPartialDeriv_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have h1 : (fun s : ℝ ↦ multiPartialDeriv (Fin.tail k)
        (fun z : Fin m → ℝ ↦ ∏ i : Fin (m + 1), f i ((Fin.cons s z : Fin (m + 1) → ℝ) i))
        (Fin.tail x)) =
        fun s : ℝ ↦ f 0 s * ∏ j : Fin m, deriv^[k j.succ] (f j.succ) (Fin.tail x j) := by
      ext s
      have hprod : (fun z : Fin m → ℝ ↦
          ∏ i : Fin (m + 1), f i ((Fin.cons s z : Fin (m + 1) → ℝ) i)) =
          fun z : Fin m → ℝ ↦ f 0 s * ∏ j : Fin m, f j.succ (z j) := by
        ext z
        rw [Fin.prod_univ_succ]
        simp
      rw [hprod, multiPartialDeriv_const_mul, ih (Fin.tail k) (fun j ↦ f j.succ) (Fin.tail x)]
      rfl
    rw [h1, iterate_deriv_mul_const]

/-! ### 3. Probabilists' and Physicists' Multivariate Hermite Specializations -/

/-- Multivariate probabilists' Hermite polynomial `He_k(x) = H_k(x; I_n)`. -/
noncomputable def mvProbHermite {n : ℕ} (k : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  mvHermite 1 k x

/-- Unapplied definitional equation for `mvProbHermite`. -/
theorem mvProbHermite_def {n : ℕ} (k : Fin n → ℕ) :
    mvProbHermite k = fun x ↦ mvHermite 1 k x := by
  delta mvProbHermite
  rfl

/-- Applied definitional equation for `mvProbHermite`. -/
@[simp]
theorem mvProbHermite_apply {n : ℕ} (k : Fin n → ℕ) (x : Fin n → ℝ) :
    mvProbHermite k x = mvHermite 1 k x := by
  delta mvProbHermite
  rfl

/-- Multivariate physicists' Hermite polynomial `H_k(x) = H_k(x; (1/2) I_n)`. -/
noncomputable def mvPhysHermite {n : ℕ} (k : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  mvHermite ((1 / 2 : ℝ) • 1) k x

/-- Unapplied definitional equation for `mvPhysHermite`. -/
theorem mvPhysHermite_def {n : ℕ} (k : Fin n → ℕ) :
    mvPhysHermite k = fun x ↦ mvHermite ((1 / 2 : ℝ) • 1) k x := by
  delta mvPhysHermite
  rfl

/-- Applied definitional equation for `mvPhysHermite`. -/
@[simp]
theorem mvPhysHermite_apply {n : ℕ} (k : Fin n → ℕ) (x : Fin n → ℝ) :
    mvPhysHermite k x = mvHermite ((1 / 2 : ℝ) • 1) k x := by
  delta mvPhysHermite
  rfl

private theorem iterate_deriv_comp_const_mul_real (r : ℕ) (a : ℝ) (g : ℝ → ℝ) (u : ℝ) :
    deriv^[r] (fun s : ℝ ↦ g (a * s)) u = a ^ r * deriv^[r] g (a * u) := by
  induction r generalizing u with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : deriv^[r] (fun s : ℝ ↦ g (a * s)) = fun s : ℝ ↦ a ^ r * deriv^[r] g (a * s) :=
      funext ih
    rw [heq, deriv_const_mul_field, deriv_comp_mul_left]
    ring

private theorem inv_smul_one_real {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hmul :
      (c • (1 : Matrix (Fin n) (Fin n) ℝ)) * (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
    rw [smul_mul_smul, mul_inv_cancel₀ hc, one_mul, one_smul]
  have hdet : IsUnit (c • (1 : Matrix (Fin n) (Fin n) ℝ)).det :=
    Matrix.isUnit_det_of_right_inverse hmul
  calc
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
        (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
          ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) * (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
      rw [hmul, mul_one]
    _ = ((c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * (c • (1 : Matrix (Fin n) (Fin n) ℝ))) *
          (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [Matrix.mul_assoc]
    _ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.nonsing_inv_mul _ hdet, one_mul]

/-- Scalar-covariance multivariate Hermite polynomial factorization:
`H_k(x; σ² I_n) = ∏_i σ^{-k_i} He_{k_i}(x_i / σ)` for `σ > 0`. -/
theorem mvHermite_smul_one_eq_prod {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (k : Fin n → ℕ)
    (x : Fin n → ℝ) :
    mvHermite (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) k x =
      ∏ i, σ ^ (-(k i : ℤ)) * Polynomial.aeval (x i / σ) (Polynomial.hermite (k i)) := by
  have hσne : σ ≠ 0 := hσ.ne'
  have hinv : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    inv_smul_one_real (pow_ne_zero 2 hσne)
  have hquad (y : Fin n → ℝ) :
      y ⬝ᵥ ((σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ y) = ∑ i, (y i / σ) ^ 2 := by
    rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hσne]
  have hexp_neg (y : Fin n → ℝ) :
      Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ ((σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ y))) =
        ∏ i, Real.exp (-((σ⁻¹ * y i) ^ 2 / 2)) := by
    rw [hquad, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hexp_pos :
      Real.exp ((1 / 2 : ℝ) * (x ⬝ᵥ ((σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ x))) =
        ∏ i, Real.exp ((x i / σ) ^ 2 / 2) := by
    rw [hquad, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [mvHermite_apply, hexp_pos, ← Finset.prod_pow_eq_pow_sum]
  have hderiv :
      multiPartialDeriv k
        (fun y ↦ Real.exp (-(1 / 2 : ℝ) *
          (y ⬝ᵥ ((σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ y)))) x =
        ∏ i, (σ⁻¹) ^ (k i) *
          deriv^[k i] (fun w : ℝ ↦ Real.exp (-(w ^ 2 / 2))) (x i / σ) := by
    have hfun : (fun y : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) *
        (y ⬝ᵥ ((σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ y)))) =
        fun y ↦ ∏ i, (fun i s ↦ Real.exp (-((σ⁻¹ * s) ^ 2 / 2))) i (y i) := funext hexp_neg
    rw [hfun, multiPartialDeriv_prod k (fun _ s ↦ Real.exp (-((σ⁻¹ * s) ^ 2 / 2))) x]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [iterate_deriv_comp_const_mul_real (k i) σ⁻¹ (fun w : ℝ ↦ Real.exp (-(w ^ 2 / 2))) (x i),
      inv_mul_eq_div]
  rw [hderiv, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.hermite_eq_deriv_gaussian', _root_.zpow_neg, zpow_natCast, inv_pow]
  ring

/-- The multivariate probabilists' Hermite polynomial factors as the product of univariate
probabilists' Hermite polynomials: `He_k(x) = ∏_i He_{k_i}(x_i)`. -/
theorem mvProbHermite_eq_prod_hermite {n : ℕ} (k : Fin n → ℕ) (x : Fin n → ℝ) :
    mvProbHermite k x = ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (k i)) := by
  have h := mvHermite_smul_one_eq_prod zero_lt_one k x
  simpa [mvProbHermite_apply] using h

/-- The multivariate physicists' Hermite polynomial factors as the product of univariate
physicists' Hermite polynomials: `H_k(x) = ∏_i H_{k_i}(x_i)`. -/
theorem mvPhysHermite_eq_prod_physicistsHermite {n : ℕ} (k : Fin n → ℕ) (x : Fin n → ℝ) :
    mvPhysHermite k x = ∏ i, Polynomial.aeval (x i) (Polynomial.physicistsHermite (k i)) := by
  have hpos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
  have h := mvHermite_smul_one_eq_prod hpos k x
  rw [hsq, ← mvPhysHermite_apply] at h
  rw [h]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [_root_.zpow_neg, zpow_natCast, inv_pow, inv_inv, div_inv_eq_mul,
    Polynomial.aeval_physicistsHermite_eq_hermite_real, mul_comm (Real.sqrt 2) (x i), mul_comm]

/-- Univariate (`n = 1`) specialization of `mvHermite_smul_one_eq_prod`. -/
theorem mvHermite_finOne_eq_hermite {σ : ℝ} (hσ : 0 < σ) (k : ℕ) (x : ℝ) :
    mvHermite (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ k) (fun _ ↦ x) =
      σ ^ (-(k : ℤ)) * Polynomial.aeval (x / σ) (Polynomial.hermite k) := by
  simpa using mvHermite_smul_one_eq_prod hσ (fun _ : Fin 1 ↦ k) (fun _ : Fin 1 ↦ x)

/-! ### 4. Multivariate Exponential Generating Function -/

private theorem deriv_sub_left_real (a : ℝ) (h : ℝ → ℝ) (u : ℝ) :
    deriv (fun s : ℝ ↦ h (a - s)) u = -deriv h (a - u) := by
  have h1 : (fun s : ℝ ↦ h (a - s)) = fun s : ℝ ↦ (fun y : ℝ ↦ h (a + y)) (-s) := by
    ext s
    simp [sub_eq_add_neg]
  rw [h1, deriv_comp_neg (f := fun y : ℝ ↦ h (a + y)), deriv_comp_const_add, ← sub_eq_add_neg]

private theorem iterate_deriv_sub_left (r : ℕ) (a : ℝ) (h : ℝ → ℝ) (u : ℝ) :
    deriv^[r] (fun s : ℝ ↦ h (a - s)) u = (-1 : ℝ) ^ r * deriv^[r] h (a - u) := by
  induction r generalizing u with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : deriv^[r] (fun s : ℝ ↦ h (a - s)) =
        fun s : ℝ ↦ (-1 : ℝ) ^ r * deriv^[r] h (a - s) := funext ih
    rw [heq, deriv_const_mul_field, deriv_sub_left_real, pow_succ]
    ring

private theorem multiPartialDeriv_sub_left {n : ℕ} (k : Fin n → ℕ)
    (f : (Fin n → ℝ) → ℝ) (x u : Fin n → ℝ) :
    multiPartialDeriv k (fun y ↦ f (x - y)) u =
      (-1 : ℝ) ^ (∑ i, k i) * multiPartialDeriv k f (x - u) := by
  induction n with
  | zero => simp [multiPartialDeriv_apply]
  | succ m ih =>
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail u, multiPartialDeriv_succ]
    have hsub : Fin.cons (x 0) (Fin.tail x) - Fin.cons (u 0) (Fin.tail u) =
        Fin.cons (x 0 - u 0) (Fin.tail x - Fin.tail u) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        rfl
    rw [hsub, multiPartialDeriv_succ, Fin.sum_univ_succ, pow_add]
    have h1 : (fun s : ℝ ↦ multiPartialDeriv (Fin.tail k)
        (fun z : Fin m → ℝ ↦ f (Fin.cons (x 0) (Fin.tail x) - Fin.cons s z)) (Fin.tail u)) =
        fun s : ℝ ↦ (-1 : ℝ) ^ (∑ j : Fin m, Fin.tail k j) *
          multiPartialDeriv (Fin.tail k) (fun z : Fin m → ℝ ↦ f (Fin.cons (x 0 - s) z))
            (Fin.tail x - Fin.tail u) := by
      ext s
      have harg : (fun z : Fin m → ℝ ↦ f (Fin.cons (x 0) (Fin.tail x) - Fin.cons s z)) =
          fun z : Fin m → ℝ ↦ f (Fin.cons (x 0 - s) (Fin.tail x - z)) := by
        ext z
        congr 1
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          rfl
      rw [harg, ih (Fin.tail k) (fun z ↦ f (Fin.cons (x 0 - s) z)) (Fin.tail x) (Fin.tail u)]
    let ψ : ℝ → ℝ := fun y ↦
      multiPartialDeriv (Fin.tail k) (fun z : Fin m → ℝ ↦ f (Fin.cons y z))
        (Fin.tail x - Fin.tail u)
    have h1' : (fun s : ℝ ↦ multiPartialDeriv (Fin.tail k)
        (fun z : Fin m → ℝ ↦ f (Fin.cons (x 0) (Fin.tail x) - Fin.cons s z)) (Fin.tail u)) =
        fun s : ℝ ↦ (-1 : ℝ) ^ (∑ j : Fin m, Fin.tail k j) * ψ (x 0 - s) := h1
    rw [h1', iterate_deriv_const_mul, show (fun s : ℝ ↦ ψ (x 0 - s)) = fun s ↦ ψ (x 0 - s) from rfl,
      iterate_deriv_sub_left]
    change ((-1 : ℝ) ^ ∑ j : Fin m, Fin.tail k j) * ((-1 : ℝ) ^ k 0 * deriv^[k 0] ψ (x 0 - u 0)) = _
    dsimp only [ψ, Fin.tail]
    ring

/-- Complex partial derivative on `Fin n → ℂ`. -/
private noncomputable def cPartialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  deriv (fun w : ℂ ↦ f (Function.update z i w)) (z i)

/-- Complex multi-index partial derivative on `Fin n → ℂ`. -/
private noncomputable def cMultiPartialDeriv {n : ℕ} (k : Fin n → ℕ) (f : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  (List.finRange n).foldr (fun i g ↦ (cPartialDeriv i)^[k i] g) f z

private theorem cPartialDeriv_zero_cons {m : ℕ} (g : (Fin (m + 1) → ℂ) → ℂ)
    (z₀ : ℂ) (w : Fin m → ℂ) :
    cPartialDeriv 0 g (Fin.cons z₀ w) = deriv (fun s : ℂ ↦ g (Fin.cons s w)) z₀ := by
  simp only [cPartialDeriv, Fin.cons_zero]
  congr 1
  ext s
  rw [update_cons_zero_eq]

private theorem iterate_cPartialDeriv_zero_cons {m : ℕ} (r : ℕ) (g : (Fin (m + 1) → ℂ) → ℂ)
    (w : Fin m → ℂ) (z₀ : ℂ) :
    ((cPartialDeriv 0)^[r] g) (Fin.cons z₀ w) =
      iteratedDeriv r (fun s : ℂ ↦ g (Fin.cons s w)) z₀ := by
  induction r generalizing g z₀ with
  | zero => simp [iteratedDeriv_zero]
  | succ r ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ, cPartialDeriv_zero_cons]
    have hfun :
        (fun s : ℂ ↦ ((cPartialDeriv 0)^[r] g) (Fin.cons s w)) =
          iteratedDeriv r (fun s : ℂ ↦ g (Fin.cons s w)) :=
      funext (ih g)
    rw [hfun]

private theorem cPartialDeriv_succ_cons {m : ℕ} (j : Fin m) (g : (Fin (m + 1) → ℂ) → ℂ)
    (z₀ : ℂ) (w : Fin m → ℂ) :
    cPartialDeriv j.succ g (Fin.cons z₀ w) =
      cPartialDeriv j (fun u : Fin m → ℂ ↦ g (Fin.cons z₀ u)) w := by
  simp only [cPartialDeriv, Fin.cons_succ]
  congr 1
  ext s
  rw [update_cons_succ_eq]

private theorem iterate_cPartialDeriv_succ_cons {m : ℕ} (r : ℕ) (j : Fin m)
    (g : (Fin (m + 1) → ℂ) → ℂ) (z₀ : ℂ) (w : Fin m → ℂ) :
    ((cPartialDeriv j.succ)^[r] g) (Fin.cons z₀ w) =
      ((cPartialDeriv j)^[r] (fun u : Fin m → ℂ ↦ g (Fin.cons z₀ u))) w := by
  induction r generalizing g w with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', cPartialDeriv_succ_cons]
    congr 1
    ext u
    exact ih g u

private theorem cFoldr_finSucc_cons {m : ℕ} (l : List (Fin m)) (k : Fin (m + 1) → ℕ)
    (f : (Fin (m + 1) → ℂ) → ℂ) (z₀ : ℂ) :
    (fun w : Fin m → ℂ ↦
      ((l.map Fin.succ).foldr (fun i g ↦ (cPartialDeriv i)^[k i] g) f) (Fin.cons z₀ w)) =
      (l.foldr (fun j g ↦ (cPartialDeriv j)^[k j.succ] g)
        (fun u : Fin m → ℂ ↦ f (Fin.cons z₀ u))) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    ext w
    simp only [List.map_cons, List.foldr_cons]
    rw [iterate_cPartialDeriv_succ_cons, ih]

private theorem cMultiPartialDeriv_succ {m : ℕ} (k : Fin (m + 1) → ℕ)
    (f : (Fin (m + 1) → ℂ) → ℂ) (z₀ : ℂ) (w : Fin m → ℂ) :
    cMultiPartialDeriv k f (Fin.cons z₀ w) =
      iteratedDeriv (k 0) (fun s : ℂ ↦ cMultiPartialDeriv (Fin.tail k)
        (fun u : Fin m → ℂ ↦ f (Fin.cons s u)) w) z₀ := by
  rw [cMultiPartialDeriv, List.finRange_succ, List.foldr_cons,
    iterate_cPartialDeriv_zero_cons]
  congr 1
  ext s
  have h := congrFun (cFoldr_finSucc_cons (List.finRange m) k f s) w
  exact h

/-- Convert an `MvPolynomial (Fin (d + 1)) ℂ` into a univariate `Polynomial ℂ` in coordinate `0`
by specializing the remaining `d` variables to `v : Fin d → ℂ`. -/
private noncomputable def mvToUni {d : ℕ} (v : Fin d → ℂ)
    (P : MvPolynomial (Fin (d + 1)) ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂ Polynomial.C (Fin.cons Polynomial.X (fun i ↦ Polynomial.C (v i))) P

private theorem eval_mvToUni {d : ℕ} (v : Fin d → ℂ) (w : ℂ)
    (P : MvPolynomial (Fin (d + 1)) ℂ) :
    Polynomial.eval w (mvToUni v P) = MvPolynomial.eval (Fin.cons w v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvToUni]
  | add p q ihp ihq =>
    dsimp only [mvToUni]
    rw [MvPolynomial.eval₂_add, Polynomial.eval_add, MvPolynomial.eval_add]
    exact congrArg₂ (· + ·) ihp ihq
  | mul_X p i ihp =>
    dsimp only [mvToUni]
    rw [MvPolynomial.eval₂_mul, Polynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval₂_X]
    refine congrArg₂ (· * ·) ihp ?_
    refine Fin.cases ?_ ?_ i <;> simp

private theorem derivative_mvToUni {d : ℕ} (v : Fin d → ℂ)
    (P : MvPolynomial (Fin (d + 1)) ℂ) :
    Polynomial.derivative (mvToUni v P) = mvToUni v (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvToUni]
  | add p q ihp ihq =>
    dsimp only [mvToUni]
    rw [MvPolynomial.eval₂_add, Polynomial.derivative_add, map_add, MvPolynomial.eval₂_add]
    exact congrArg₂ (· + ·) ihp ihq
  | mul_X p i ihp =>
    dsimp only [mvToUni]
    rw [MvPolynomial.eval₂_mul, Polynomial.derivative_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero, Polynomial.derivative_X, mul_one, MvPolynomial.pderiv_X_self,
        MvPolynomial.eval₂_one]
      exact congrArg (· + MvPolynomial.eval₂ Polynomial.C
        (Fin.cons Polynomial.X fun i ↦ Polynomial.C (v i)) p)
        (congrArg (· * Polynomial.X) ihp)
    · intro j
      simp only [Fin.cons_succ, Polynomial.derivative_C, mul_zero, add_zero,
        MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j), MvPolynomial.eval₂_zero]
      exact congrArg (· * Polynomial.C (v j)) ihp

private noncomputable def mvZeroAtHead {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℂ) :
    MvPolynomial (Fin d) ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C (Fin.cons 0 MvPolynomial.X) P

private theorem eval_mvZeroAtHead {d : ℕ} (v : Fin d → ℂ)
    (P : MvPolynomial (Fin (d + 1)) ℂ) :
    MvPolynomial.eval v (mvZeroAtHead P) = Polynomial.eval 0 (mvToUni v P) := by
  rw [eval_mvToUni]
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvZeroAtHead]
  | add p q ihp ihq =>
    dsimp only [mvZeroAtHead]
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval_add, MvPolynomial.eval_add]
    exact congrArg₂ (· + ·) ihp ihq
  | mul_X p i ihp =>
    dsimp only [mvZeroAtHead]
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval₂_X]
    refine congrArg₂ (· * ·) ihp ?_
    refine Fin.cases ?_ ?_ i <;> simp

private noncomputable def mvStepOp {d : ℕ} (R P : MvPolynomial (Fin (d + 1)) ℂ) :
    MvPolynomial (Fin (d + 1)) ℂ :=
  MvPolynomial.pderiv 0 P + P * MvPolynomial.pderiv 0 R

private theorem iteratedDeriv_mvToUni_mul_cexp {d : ℕ} (r : ℕ)
    (R P : MvPolynomial (Fin (d + 1)) ℂ) (v : Fin d → ℂ) (w : ℂ) :
    iteratedDeriv r
      (fun u : ℂ ↦ Polynomial.eval u (mvToUni v P) *
        Complex.exp (Polynomial.eval u (mvToUni v R))) w =
      Polynomial.eval w (mvToUni v ((mvStepOp R)^[r] P)) *
        Complex.exp (Polynomial.eval w (mvToUni v R)) := by
  induction r generalizing P with
  | zero => simp [iteratedDeriv_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ']
    have hstep :
        deriv (fun u : ℂ ↦ Polynomial.eval u (mvToUni v P) *
          Complex.exp (Polynomial.eval u (mvToUni v R))) =
          fun u : ℂ ↦ Polynomial.eval u (mvToUni v (mvStepOp R P)) *
            Complex.exp (Polynomial.eval u (mvToUni v R)) := by
      ext u
      have hdP : HasDerivAt (fun x : ℂ ↦ Polynomial.eval x (mvToUni v P))
          (Polynomial.eval u (Polynomial.derivative (mvToUni v P))) u :=
        (mvToUni v P).hasDerivAt u
      have hdR : HasDerivAt (fun x : ℂ ↦ Polynomial.eval x (mvToUni v R))
          (Polynomial.eval u (Polynomial.derivative (mvToUni v R))) u :=
        (mvToUni v R).hasDerivAt u
      change deriv ((fun x ↦ Polynomial.eval x (mvToUni v P)) *
        (fun x ↦ Complex.exp (Polynomial.eval x (mvToUni v R)))) u = _
      rw [(hdP.mul hdR.cexp).deriv]
      simp only [derivative_mvToUni]
      have hadd :
          mvToUni v (mvStepOp R P) =
            mvToUni v (MvPolynomial.pderiv 0 P) +
              mvToUni v P * mvToUni v (MvPolynomial.pderiv 0 R) := by
        dsimp only [mvStepOp, mvToUni]
        rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul]
      rw [hadd, Polynomial.eval_add, Polynomial.eval_mul]
      ring
    rw [hstep, Function.iterate_succ_apply, ih (mvStepOp R P)]

private theorem differentiable_eval_mul_cexp (Q R : Polynomial ℂ) :
    Differentiable ℂ (fun u : ℂ ↦ Polynomial.eval u Q * Complex.exp (Polynomial.eval u R)) := by
  have hQ : Differentiable ℂ (fun u : ℂ ↦ Polynomial.eval u Q) := Q.differentiable
  have hR : Differentiable ℂ (fun u : ℂ ↦ Polynomial.eval u R) := R.differentiable
  exact hQ.mul (Complex.differentiable_exp.comp hR)

/-- Parametric complex quadratic exponential. -/
private noncomputable def cParamQuadExp {d m : ℕ} (cPoly : MvPolynomial (Fin d) ℂ)
    (bPoly : Fin m → MvPolynomial (Fin d) ℂ) (M : Matrix (Fin m) (Fin m) ℂ)
    (v : Fin d → ℂ) (z : Fin m → ℂ) : ℂ :=
  Complex.exp (MvPolynomial.eval v cPoly +
    (∑ j, MvPolynomial.eval v (bPoly j) * z j) +
    (∑ i, ∑ j, z i * M i j * z j))

private theorem quad_sum_cons {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (w : R) (u : Fin m → R) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (Fin.cons w u : Fin (m + 1) → R) i * M i j * (Fin.cons w u : Fin (m + 1) → R) j) =
      M 0 0 * w ^ 2 +
        (∑ j : Fin m, (M 0 j.succ + M j.succ 0) * w * u j) +
        (∑ i : Fin m, ∑ j : Fin m, u i * M i.succ j.succ * u j) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ]
  have hrow : (∑ x : Fin m, (u x * M x.succ 0 * w + ∑ y : Fin m, u x * M x.succ y.succ * u y)) =
      (∑ x : Fin m, M x.succ 0 * w * u x) +
        (∑ x : Fin m, ∑ y : Fin m, u x * M x.succ y.succ * u y) := by
    rw [Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have hadd : (∑ j : Fin m, (M 0 j.succ + M j.succ 0) * w * u j) =
      (∑ j : Fin m, w * M 0 j.succ * u j) + ∑ j : Fin m, M j.succ 0 * w * u j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hrow, hadd]
  ring

private theorem cParamQuadExp_cons {d m : ℕ} (cPoly : MvPolynomial (Fin d) ℂ)
    (bPoly : Fin (m + 1) → MvPolynomial (Fin d) ℂ)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (v : Fin d → ℂ) (w : ℂ) (z' : Fin m → ℂ) :
    cParamQuadExp cPoly bPoly M v (Fin.cons w z') =
      cParamQuadExp
        (MvPolynomial.rename Fin.succ cPoly +
          MvPolynomial.rename Fin.succ (bPoly 0) * MvPolynomial.X 0 +
          MvPolynomial.C (M 0 0) * MvPolynomial.X 0 ^ 2)
        (fun j : Fin m ↦ MvPolynomial.rename Fin.succ (bPoly j.succ) +
          MvPolynomial.C (M 0 j.succ + M j.succ 0) * MvPolynomial.X 0)
        (Matrix.of fun i j : Fin m ↦ M i.succ j.succ)
        (Fin.cons w v) z' := by
  dsimp only [cParamQuadExp]
  congr 1
  rw [Fin.sum_univ_succ, quad_sum_cons]
  simp only [Fin.cons_zero, Fin.cons_succ, map_add, map_mul, map_pow,
    MvPolynomial.eval_rename, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.of_apply]
  have hcomp : Fin.cons w v ∘ Fin.succ = v := funext fun _ ↦ rfl
  have hlin : (∑ x : Fin m, (MvPolynomial.eval v (bPoly x.succ) +
      (M 0 x.succ + M x.succ 0) * w) * z' x) =
      (∑ x : Fin m, MvPolynomial.eval v (bPoly x.succ) * z' x) +
        ∑ x : Fin m, (M 0 x.succ + M x.succ 0) * w * z' x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hcomp, hlin]
  ring

private theorem cMultiPartialDeriv_cParamQuadExp_zero {m : ℕ} (k : Fin m → ℕ) :
    ∀ {d : ℕ} (cPoly : MvPolynomial (Fin d) ℂ) (bPoly : Fin m → MvPolynomial (Fin d) ℂ)
      (M : Matrix (Fin m) (Fin m) ℂ),
      ∃ P : MvPolynomial (Fin d) ℂ, ∀ v : Fin d → ℂ,
        cMultiPartialDeriv k (cParamQuadExp cPoly bPoly M v) 0 =
          MvPolynomial.eval v P * Complex.exp (MvPolynomial.eval v cPoly) := by
  induction m with
  | zero =>
    intro d cPoly bPoly M
    refine ⟨1, fun v ↦ ?_⟩
    simp [cMultiPartialDeriv, cParamQuadExp]
  | succ m ih =>
    intro d cPoly bPoly M
    let R : MvPolynomial (Fin (d + 1)) ℂ :=
      MvPolynomial.rename Fin.succ cPoly +
        MvPolynomial.rename Fin.succ (bPoly 0) * MvPolynomial.X 0 +
        MvPolynomial.C (M 0 0) * MvPolynomial.X 0 ^ 2
    let b' : Fin m → MvPolynomial (Fin (d + 1)) ℂ := fun j ↦
      MvPolynomial.rename Fin.succ (bPoly j.succ) +
        MvPolynomial.C (M 0 j.succ + M j.succ 0) * MvPolynomial.X 0
    let M' : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j : Fin m ↦ M i.succ j.succ
    obtain ⟨Q, hQ⟩ := ih (Fin.tail k) R b' M'
    refine ⟨mvZeroAtHead ((mvStepOp R)^[k 0] Q), fun v ↦ ?_⟩
    rw [fin_zero_eq_cons_zero, cMultiPartialDeriv_succ]
    have hfun :
        (fun s : ℂ ↦ cMultiPartialDeriv (Fin.tail k)
          (fun u : Fin m → ℂ ↦ cParamQuadExp cPoly bPoly M v (Fin.cons s u)) 0) =
          fun s : ℂ ↦ Polynomial.eval s (mvToUni v Q) *
            Complex.exp (Polynomial.eval s (mvToUni v R)) := by
      ext s
      have heq : (fun u : Fin m → ℂ ↦ cParamQuadExp cPoly bPoly M v (Fin.cons s u)) =
          cParamQuadExp R b' M' (Fin.cons s v) := by
        ext u
        exact cParamQuadExp_cons cPoly bPoly M v s u
      rw [heq, hQ (Fin.cons s v), eval_mvToUni, eval_mvToUni]
    rw [hfun, iteratedDeriv_mvToUni_mul_cexp, eval_mvZeroAtHead]
    congr 2
    rw [eval_mvToUni]
    simp [R, MvPolynomial.eval_rename, Function.comp_def]

/-- Non-parametric complex quadratic exponential `exp (c₀ + b ⬝ᵥ z + z ⬝ᵥ (M *ᵥ z))`. -/
private noncomputable def cQuadExpConst {m : ℕ} (c₀ : ℂ) (b : Fin m → ℂ)
    (M : Matrix (Fin m) (Fin m) ℂ) (z : Fin m → ℂ) : ℂ :=
  Complex.exp (c₀ + (∑ j, b j * z j) + (∑ i, ∑ j, z i * M i j * z j))

private theorem cQuadExpConst_eq_cParamQuadExp {m : ℕ} (c₀ : ℂ) (b : Fin m → ℂ)
    (M : Matrix (Fin m) (Fin m) ℂ) :
    cQuadExpConst c₀ b M =
      cParamQuadExp (MvPolynomial.C c₀) (fun j ↦ MvPolynomial.C (b j)) M Fin.elim0 := by
  ext z
  simp [cQuadExpConst, cParamQuadExp]

private theorem differentiable_cMultiPartialDeriv_cons {m : ℕ} (k' : Fin m → ℕ)
    (c₀ : ℂ) (b : Fin (m + 1) → ℂ) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    Differentiable ℂ (fun s : ℂ ↦
      cMultiPartialDeriv k' (fun u : Fin m → ℂ ↦ cQuadExpConst c₀ b M (Fin.cons s u)) 0) := by
  let R : MvPolynomial (Fin 1) ℂ :=
    MvPolynomial.C c₀ + MvPolynomial.C (b 0) * MvPolynomial.X 0 +
      MvPolynomial.C (M 0 0) * MvPolynomial.X 0 ^ 2
  let b' : Fin m → MvPolynomial (Fin 1) ℂ := fun j ↦
    MvPolynomial.C (b j.succ) + MvPolynomial.C (M 0 j.succ + M j.succ 0) * MvPolynomial.X 0
  let M' : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j : Fin m ↦ M i.succ j.succ
  obtain ⟨Q, hQ⟩ := cMultiPartialDeriv_cParamQuadExp_zero k' R b' M'
  have heq :
      (fun s : ℂ ↦ cMultiPartialDeriv k'
        (fun u : Fin m → ℂ ↦ cQuadExpConst c₀ b M (Fin.cons s u)) 0) =
        fun s : ℂ ↦ Polynomial.eval s (mvToUni Fin.elim0 Q) *
          Complex.exp (Polynomial.eval s (mvToUni Fin.elim0 R)) := by
    ext s
    have h1 : (fun u : Fin m → ℂ ↦ cQuadExpConst c₀ b M (Fin.cons s u)) =
        cParamQuadExp R b' M' (Fin.cons s Fin.elim0) := by
      ext u
      have h0 : cQuadExpConst c₀ b M (Fin.cons s u) =
          cParamQuadExp (MvPolynomial.C c₀) (fun j ↦ MvPolynomial.C (b j)) M
            Fin.elim0 (Fin.cons s u) := by
        rw [cQuadExpConst_eq_cParamQuadExp]
      rw [h0, cParamQuadExp_cons]
      simp [R, b', M']
    rw [h1, hQ (Fin.cons s Fin.elim0), eval_mvToUni, eval_mvToUni]
  rw [heq]
  exact differentiable_eval_mul_cexp _ _

private theorem norm_iteratedDeriv_zero_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R C : ℝ} (hR : 0 < R) (hC : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖f w‖ ≤ C) (r : ℕ) :
    ‖iteratedDeriv r f 0‖ ≤ (r.factorial : ℝ) * C / R ^ r := by
  have hcauchy :=
    (hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul (c := (0 : ℂ)) hR r).symm
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hrfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hderiv :
      iteratedDeriv r f 0 =
        (r.factorial : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ w in C(0, R), (1 / w ^ (r + 1)) • f w) := by
    have h1 := hcauchy
    simp only [sub_zero, smul_eq_mul] at h1 ⊢
    calc
      iteratedDeriv r f 0 =
          (r.factorial : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ((2 * (Real.pi : ℂ) * Complex.I / (r.factorial : ℂ)) * iteratedDeriv r f 0)) := by
        field_simp [hpi, hrfac]
      _ = (r.factorial : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ∮ w in C(0, R), 1 / w ^ (r + 1) * f w) := by
        rw [h1]
  have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) R,
      ‖(1 / w ^ (r + 1)) • f w‖ ≤ C / R ^ (r + 1) := by
    intro w hw
    have hwnorm : ‖w‖ = R := by simpa [Metric.mem_sphere] using hw
    rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hwnorm, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (hC w hw) (pow_nonneg hR.le _)
  have hint :=
    circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hsphere
  rw [smul_eq_mul] at hint
  rw [hderiv, norm_mul, Complex.norm_natCast]
  calc
    (r.factorial : ℝ) * ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ w in C(0, R), (1 / w ^ (r + 1)) • f w‖
      ≤ (r.factorial : ℝ) * (R * (C / R ^ (r + 1))) :=
        mul_le_mul_of_nonneg_left hint (Nat.cast_nonneg _)
    _ = (r.factorial : ℝ) * C / R ^ r := by
        have hRne : R ≠ 0 := hR.ne'
        rw [pow_succ']
        field_simp [hRne]

private theorem cQuadExpConst_cons {m : ℕ} (c₀ : ℂ) (b : Fin (m + 1) → ℂ)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (w : ℂ) (u : Fin m → ℂ) :
    cQuadExpConst c₀ b M (Fin.cons w u) =
      cQuadExpConst (c₀ + b 0 * w + M 0 0 * w ^ 2)
        (fun j : Fin m ↦ b j.succ + (M 0 j.succ + M j.succ 0) * w)
        (Matrix.of fun i j : Fin m ↦ M i.succ j.succ) u := by
  dsimp only [cQuadExpConst]
  congr 1
  rw [Fin.sum_univ_succ, quad_sum_cons]
  simp only [Fin.cons_zero, Fin.cons_succ, Matrix.of_apply]
  have hlin : (∑ x : Fin m, (b x.succ + (M 0 x.succ + M x.succ 0) * w) * u x) =
      (∑ x : Fin m, b x.succ * u x) + ∑ x : Fin m, (M 0 x.succ + M x.succ 0) * w * u x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hlin]
  ring

private theorem norm_cMultiPartialDeriv_cQuadExpConst_le {m : ℕ} (k : Fin m → ℕ)
    (c₀ : ℂ) (b : Fin m → ℂ) (M : Matrix (Fin m) (Fin m) ℂ)
    {R : Fin m → ℝ} (hR : ∀ j, 0 < R j) :
    ‖cMultiPartialDeriv k (cQuadExpConst c₀ b M) 0‖ ≤
      Real.exp (‖c₀‖ + (∑ j, ‖b j‖ * R j) + (∑ i, ∑ j, R i * ‖M i j‖ * R j)) *
        ∏ j, ((k j).factorial : ℝ) / R j ^ (k j) := by
  induction m generalizing c₀ with
  | zero =>
    simp only [cMultiPartialDeriv, cQuadExpConst, List.finRange_zero, List.foldr_nil,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, Finset.prod_empty, mul_one,
      Complex.norm_exp]
    exact Real.exp_le_exp.mpr (Complex.re_le_norm c₀)
  | succ m ih =>
    rw [fin_zero_eq_cons_zero, cMultiPartialDeriv_succ, Fin.prod_univ_succ]
    let C := Real.exp (‖c₀‖ + (∑ j : Fin (m + 1), ‖b j‖ * R j) +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), R i * ‖M i j‖ * R j))
    have hdiff := differentiable_cMultiPartialDeriv_cons (Fin.tail k) c₀ b M
    have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) (R 0),
        ‖cMultiPartialDeriv (Fin.tail k)
          (fun u : Fin m → ℂ ↦ cQuadExpConst c₀ b M (Fin.cons w u)) 0‖ ≤
          C * ∏ j : Fin m, ((Fin.tail k j).factorial : ℝ) / (Fin.tail R j) ^ (Fin.tail k j) := by
      intro w hw
      rw [Metric.mem_sphere, dist_zero_right] at hw
      let c_w : ℂ := c₀ + b 0 * w + M 0 0 * w ^ 2
      let b_w : Fin m → ℂ := fun j ↦ b j.succ + (M 0 j.succ + M j.succ 0) * w
      let M' : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j : Fin m ↦ M i.succ j.succ
      have heq : (fun u : Fin m → ℂ ↦ cQuadExpConst c₀ b M (Fin.cons w u)) =
          cQuadExpConst c_w b_w M' := by
        ext u
        exact cQuadExpConst_cons c₀ b M w u
      rw [heq]
      refine (ih (Fin.tail k) c_w b_w M' (fun j ↦ hR j.succ)).trans ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Finset.prod_nonneg fun j _ ↦ ?_)
      · have hc_w : ‖c_w‖ ≤ ‖c₀‖ + ‖b 0‖ * R 0 + R 0 * ‖M 0 0‖ * R 0 := by
          calc
            ‖c₀ + b 0 * w + M 0 0 * w ^ 2‖
              ≤ ‖c₀‖ + ‖b 0 * w‖ + ‖M 0 0 * w ^ 2‖ := by
                linarith [norm_add_le (c₀ + b 0 * w) (M 0 0 * w ^ 2), norm_add_le c₀ (b 0 * w)]
            _ = ‖c₀‖ + ‖b 0‖ * R 0 + R 0 * ‖M 0 0‖ * R 0 := by
                simp only [norm_mul, norm_pow, hw]
                ring
        have hb_w : ∑ j : Fin m, ‖b_w j‖ * R j.succ ≤
            (∑ j : Fin m, ‖b j.succ‖ * R j.succ) +
              (∑ j : Fin m, R 0 * ‖M 0 j.succ‖ * R j.succ) +
              (∑ j : Fin m, R j.succ * ‖M j.succ 0‖ * R 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hbj : ‖b_w j‖ ≤ ‖b j.succ‖ + (‖M 0 j.succ‖ + ‖M j.succ 0‖) * R 0 := by
            calc
              ‖b j.succ + (M 0 j.succ + M j.succ 0) * w‖
                ≤ ‖b j.succ‖ + ‖(M 0 j.succ + M j.succ 0) * w‖ := norm_add_le _ _
              _ = ‖b j.succ‖ + ‖M 0 j.succ + M j.succ 0‖ * R 0 := by rw [norm_mul, hw]
              _ ≤ ‖b j.succ‖ + (‖M 0 j.succ‖ + ‖M j.succ 0‖) * R 0 := by
                have htri := norm_add_le (M 0 j.succ) (M j.succ 0)
                have hR0 : 0 ≤ R 0 := (hR 0).le
                nlinarith
          have hRpos := (hR j.succ).le
          calc
            ‖b_w j‖ * R j.succ
              ≤ (‖b j.succ‖ + (‖M 0 j.succ‖ + ‖M j.succ 0‖) * R 0) * R j.succ :=
                mul_le_mul_of_nonneg_right hbj hRpos
            _ = ‖b j.succ‖ * R j.succ + R 0 * ‖M 0 j.succ‖ * R j.succ +
                  R j.succ * ‖M j.succ 0‖ * R 0 := by
                ring
        have hM_sum :
            (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), R i * ‖M i j‖ * R j) =
              R 0 * ‖M 0 0‖ * R 0 +
                (∑ j : Fin m, R 0 * ‖M 0 j.succ‖ * R j.succ) +
                (∑ i : Fin m, R i.succ * ‖M i.succ 0‖ * R 0) +
                (∑ i : Fin m, ∑ j : Fin m, R i.succ * ‖M i.succ j.succ‖ * R j.succ) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]
          ring
        have hb_sum :
            (∑ j : Fin (m + 1), ‖b j‖ * R j) = ‖b 0‖ * R 0 + ∑ j : Fin m, ‖b j.succ‖ * R j.succ :=
          Fin.sum_univ_succ _
        simp only [M', Matrix.of_apply]
        rw [hM_sum, hb_sum]
        linarith
      · exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hR j.succ).le _)
    have hbound := norm_iteratedDeriv_zero_le hdiff (hR 0) hsphere (k 0)
    refine hbound.trans_eq ?_
    dsimp only [C, Fin.tail]
    ring

private theorem summable_prod_geometric_two (n : ℕ) :
    Summable (fun k : Fin n → ℕ ↦ ∏ j : Fin n, (1 / 2 : ℝ) ^ (k j)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ ℕ)).summable_iff]
    have hfun :
        ((fun k : Fin (m + 1) → ℕ ↦ ∏ j : Fin (m + 1), (1 / 2 : ℝ) ^ (k j)) ∘
          (Fin.consEquiv (fun _ : Fin (m + 1) ↦ ℕ))) =
          fun p : ℕ × (Fin m → ℕ) ↦ (1 / 2 : ℝ) ^ p.1 * ∏ j : Fin m, (1 / 2 : ℝ) ^ (p.2 j) := by
      ext ⟨r, k'⟩
      simp only [Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
    rw [hfun]
    exact Summable.mul_of_nonneg summable_geometric_two ih
      (fun _ ↦ by positivity) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)

private theorem hasSum_cMultiPartialDeriv_cQuadExpConst {m : ℕ} (c₀ : ℂ) (b : Fin m → ℂ)
    (M : Matrix (Fin m) (Fin m) ℂ) (t : Fin m → ℂ) :
    HasSum
      (fun k : Fin m → ℕ ↦
        ((∏ j, t j ^ k j) / (∏ j, (k j).factorial : ℂ)) *
          cMultiPartialDeriv k (cQuadExpConst c₀ b M) 0)
      (cQuadExpConst c₀ b M t) := by
  induction m generalizing c₀ with
  | zero =>
    have h0 := hasSum_unique (fun k : Fin 0 → ℕ ↦
      ((∏ j, t j ^ k j) / (∏ j, (k j).factorial : ℂ)) *
        cMultiPartialDeriv k (cQuadExpConst c₀ b M) 0)
    simp only [cMultiPartialDeriv, cQuadExpConst, List.finRange_zero, List.foldr_nil,
      Finset.univ_eq_empty, Finset.prod_empty, div_one, one_mul,
      Finset.sum_empty, add_zero] at h0 ⊢
    exact h0
  | succ m ih =>
    let R : Fin (m + 1) → ℝ := fun j ↦ 2 * ‖t j‖ + 1
    have hR : ∀ j, 0 < R j := fun j ↦ by dsimp [R]; linarith [norm_nonneg (t j)]
    let C := Real.exp (‖c₀‖ + (∑ j, ‖b j‖ * R j) + (∑ i, ∑ j, R i * ‖M i j‖ * R j))
    let term : (Fin (m + 1) → ℕ) → ℂ := fun k ↦
      ((∏ j, t j ^ k j) / (∏ j, (k j).factorial : ℂ)) *
        cMultiPartialDeriv k (cQuadExpConst c₀ b M) 0
    have hsumm : Summable term := by
      refine Summable.of_norm_bounded (g := fun k ↦ C * ∏ j, (1 / 2 : ℝ) ^ (k j))
        ((summable_prod_geometric_two (m + 1)).mul_left C) fun k ↦ ?_
      dsimp only [term]
      rw [norm_mul, norm_div]
      have hbnd := norm_cMultiPartialDeriv_cQuadExpConst_le k c₀ b M hR
      calc
        (‖∏ j, t j ^ k j‖ / ‖∏ j, ((k j).factorial : ℂ)‖) *
            ‖cMultiPartialDeriv k (cQuadExpConst c₀ b M) 0‖
          ≤ ((∏ j, ‖t j‖ ^ k j) / (∏ j, ((k j).factorial : ℝ))) *
              (C * ∏ j, ((k j).factorial : ℝ) / R j ^ (k j)) := by
            have hnum : ‖∏ j, t j ^ k j‖ = ∏ j, ‖t j‖ ^ k j := by
              rw [norm_prod]
              simp
            have hden : ‖∏ j, ((k j).factorial : ℂ)‖ = ∏ j, ((k j).factorial : ℝ) := by
              rw [norm_prod]
              simp
            rw [hnum, hden]
            exact mul_le_mul_of_nonneg_left hbnd (by positivity)
        _ = C * ∏ j, (‖t j‖ / R j) ^ (k j) := by
            rw [← Finset.prod_div_distrib, mul_left_comm, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hfj : ((k j).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            rw [div_pow]
            field_simp [hfj]
        _ ≤ C * ∏ j, (1 / 2 : ℝ) ^ (k j) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
            refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
            refine pow_le_pow_left₀ (by positivity) ?_ _
            rw [div_le_div_iff₀ (hR j) zero_lt_two]
            dsimp [R]
            linarith [norm_nonneg (t j)]
    let e : (Σ _ : Fin m → ℕ, ℕ) ≃ (Fin (m + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.2 p.1
        invFun := fun k ↦ ⟨Fin.tail k, k 0⟩
        left_inv := fun ⟨k', r⟩ ↦ by simp
        right_inv := fun k ↦ Fin.cons_self_tail k }
    rw [← e.hasSum_iff]
    have hsumm_sigma : Summable (term ∘ e) := e.summable_iff.mpr hsumm
    let g : (Fin m → ℕ) → ℂ := fun k' ↦
      ((∏ j : Fin m, (Fin.tail t j) ^ k' j) / (∏ j : Fin m, (k' j).factorial : ℂ)) *
        cMultiPartialDeriv k' (fun u : Fin m → ℂ ↦ cQuadExpConst c₀ b M (Fin.cons (t 0) u)) 0
    have houter : HasSum g (cQuadExpConst c₀ b M t) := by
      let c_t : ℂ := c₀ + b 0 * t 0 + M 0 0 * (t 0) ^ 2
      let b_t : Fin m → ℂ := fun j ↦ b j.succ + (M 0 j.succ + M j.succ 0) * t 0
      let M' : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j : Fin m ↦ M i.succ j.succ
      have heq_fn : (fun u : Fin m → ℂ ↦ cQuadExpConst c₀ b M (Fin.cons (t 0) u)) =
          cQuadExpConst c_t b_t M' := by
        ext u
        exact cQuadExpConst_cons c₀ b M (t 0) u
      have heq_val : cQuadExpConst c_t b_t M' (Fin.tail t) = cQuadExpConst c₀ b M t := by
        rw [← heq_fn]
        exact congrArg (cQuadExpConst c₀ b M) (Fin.cons_self_tail t)
      rw [← heq_val]
      convert ih c_t b_t M' (Fin.tail t) using 1
      ext k'
      dsimp only [g]
      rw [heq_fn]
    refine HasSum.sigma_of_hasSum houter (fun k' ↦ ?_) hsumm_sigma
    have hdiff := differentiable_cMultiPartialDeriv_cons k' c₀ b M
    have htaylor := Complex.hasSum_taylorSeries_of_entire hdiff 0 (t 0)
    convert htaylor.mul_left
      (((∏ j : Fin m, (Fin.tail t j) ^ k' j) / (∏ j : Fin m, (k' j).factorial : ℂ))) using 1
    ext r
    simp only [Function.comp_def, e, Equiv.coe_fn_mk]
    change ((∏ j : Fin (m + 1), t j ^ (Fin.cons r k' : Fin (m + 1) → ℕ) j) /
        (∏ j : Fin (m + 1), ((Fin.cons r k' : Fin (m + 1) → ℕ) j).factorial : ℂ)) *
        cMultiPartialDeriv (Fin.cons r k') (cQuadExpConst c₀ b M) 0 = _
    rw [fin_zero_eq_cons_zero, cMultiPartialDeriv_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, sub_zero, smul_eq_mul]
    have hfac_ne : ((r.factorial : ℂ) * (∏ j : Fin m, (k' j).factorial : ℂ)) ≠ 0 := by
      refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ?_
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have htail : (∏ i : Fin m, t i.succ ^ k' i) = ∏ j : Fin m, Fin.tail t j ^ k' j := rfl
    rw [htail]
    field_simp [hfac_ne]

private theorem cDeriv_ofReal_eq {f : ℂ → ℂ} {ψ : ℝ → ℝ} (hf : Differentiable ℂ f)
    (hreal : ∀ s : ℝ, f (s : ℂ) = (ψ s : ℂ)) (a : ℝ) :
    deriv f (a : ℂ) = ((deriv ψ a : ℝ) : ℂ) := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ f (s : ℂ)) (deriv f (a : ℂ)) a := by
    simpa using (hf.differentiableAt.hasDerivAt).comp_ofReal
  have hd2 : HasDerivAt (fun s : ℝ ↦ (ψ s : ℂ)) (deriv f (a : ℂ)) a := by
    convert hd1 using 1
    ext s
    exact (hreal s).symm
  have hd3 : HasDerivAt ψ (Complex.reCLM (deriv f (a : ℂ))) a :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hd2
  have hre : ((Complex.reCLM (deriv f (a : ℂ)) : ℝ) : ℂ) = deriv f (a : ℂ) := by
    have heq := hd2.unique hd3.ofReal_comp
    exact heq.symm
  rw [← hre, hd3.deriv]

private theorem cIteratedDeriv_ofReal_eq {f : ℂ → ℂ} {ψ : ℝ → ℝ} (hf : Differentiable ℂ f)
    (hreal : ∀ s : ℝ, f (s : ℂ) = (ψ s : ℂ)) (r : ℕ) (a : ℝ) :
    iteratedDeriv r f (a : ℂ) = ((deriv^[r] ψ a : ℝ) : ℂ) := by
  induction r generalizing f ψ with
  | zero => simpa [iteratedDeriv_zero] using hreal a
  | succ r ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    exact ih (f := deriv f) (ψ := deriv ψ) hf.deriv (fun s ↦ cDeriv_ofReal_eq hf hreal s)

private theorem cMultiPartialDeriv_cQuadExpConst_real {m : ℕ} (k : Fin m → ℕ)
    (c₀ : ℝ) (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    cMultiPartialDeriv k
      (cQuadExpConst (c₀ : ℂ) (fun j ↦ (b j : ℂ)) (M.map Complex.ofReal)) 0 =
      ((multiPartialDeriv k
        (fun u : Fin m → ℝ ↦ Real.exp (c₀ + (∑ j, b j * u j) + (∑ i, ∑ j, u i * M i j * u j)))
        0 : ℝ) : ℂ) := by
  induction m generalizing c₀ with
  | zero =>
    simp [cMultiPartialDeriv, cQuadExpConst, multiPartialDeriv_apply, Complex.ofReal_exp]
  | succ m ih =>
    rw [fin_zero_eq_cons_zero, fin_zero_eq_cons_zero, cMultiPartialDeriv_succ,
      multiPartialDeriv_succ]
    have hdiff := differentiable_cMultiPartialDeriv_cons (Fin.tail k) (c₀ : ℂ)
      (fun j ↦ (b j : ℂ)) (M.map Complex.ofReal)
    have hreal : ∀ s : ℝ,
        cMultiPartialDeriv (Fin.tail k)
          (fun u : Fin m → ℂ ↦
            cQuadExpConst (c₀ : ℂ) (fun j ↦ (b j : ℂ)) (M.map Complex.ofReal)
              (Fin.cons (s : ℂ) u)) 0 =
          ((multiPartialDeriv (Fin.tail k)
            (fun z : Fin m → ℝ ↦
              Real.exp (c₀ + (∑ j, b j * (Fin.cons s z : Fin (m + 1) → ℝ) j) +
                (∑ i, ∑ j, (Fin.cons s z : Fin (m + 1) → ℝ) i * M i j *
                  (Fin.cons s z : Fin (m + 1) → ℝ) j))) 0 : ℝ) : ℂ) := by
      intro s
      let c_s : ℝ := c₀ + b 0 * s + M 0 0 * s ^ 2
      let b_s : Fin m → ℝ := fun j ↦ b j.succ + (M 0 j.succ + M j.succ 0) * s
      let M' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j : Fin m ↦ M i.succ j.succ
      have hc : (fun u : Fin m → ℂ ↦
          cQuadExpConst (c₀ : ℂ) (fun j ↦ (b j : ℂ)) (M.map Complex.ofReal)
            (Fin.cons (s : ℂ) u)) =
          cQuadExpConst (c_s : ℂ) (fun j ↦ (b_s j : ℂ)) (M'.map Complex.ofReal) := by
        ext u
        rw [cQuadExpConst_cons]
        congr 1
        · simp [c_s]
        · ext j
          simp [b_s]
      have hr : (fun z : Fin m → ℝ ↦
          Real.exp (c₀ + (∑ j, b j * (Fin.cons s z : Fin (m + 1) → ℝ) j) +
            (∑ i, ∑ j, (Fin.cons s z : Fin (m + 1) → ℝ) i * M i j *
              (Fin.cons s z : Fin (m + 1) → ℝ) j))) =
          fun z : Fin m → ℝ ↦
            Real.exp (c_s + (∑ j, b_s j * z j) + (∑ i, ∑ j, z i * M' i j * z j)) := by
        ext z
        congr 1
        rw [Fin.sum_univ_succ, quad_sum_cons]
        simp only [Fin.cons_zero, Fin.cons_succ, Matrix.of_apply, c_s, b_s, M']
        have hlin : (∑ x : Fin m, (b x.succ + (M 0 x.succ + M x.succ 0) * s) * z x) =
            (∑ x : Fin m, b x.succ * z x) + ∑ x : Fin m, (M 0 x.succ + M x.succ 0) * s * z x := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring
        rw [hlin]
        ring
      rw [hc, hr, ih (Fin.tail k) c_s b_s M']
    simpa using cIteratedDeriv_ofReal_eq hdiff hreal (k 0) 0

private theorem hasSum_real_quadExp {n : ℕ} (c₀ : ℝ) (b : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) :
    HasSum
      (fun k : Fin n → ℕ ↦
        ((∏ i, t i ^ k i) / (∏ i, (k i).factorial : ℝ)) *
          multiPartialDeriv k
            (fun u : Fin n → ℝ ↦
              Real.exp (c₀ + (∑ j, b j * u j) + (∑ i, ∑ j, u i * M i j * u j))) 0)
      (Real.exp (c₀ + (∑ j, b j * t j) + (∑ i, ∑ j, t i * M i j * t j))) := by
  refine Complex.hasSum_ofReal.mp ?_
  have hc := hasSum_cMultiPartialDeriv_cQuadExpConst (c₀ : ℂ) (fun j ↦ (b j : ℂ))
    (M.map Complex.ofReal) (fun j ↦ (t j : ℂ))
  convert hc using 1
  · ext k
    rw [cMultiPartialDeriv_cQuadExpConst_real]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_pow,
      Complex.ofReal_natCast]
  · simp [cQuadExpConst, Complex.ofReal_exp]

/-- **Multivariate exponential generating function (`\label{eq:crux}`, Rahman 2017 Prop. 6),
summable form:** for symmetric positive definite `Σ : Matrix (Fin n) (Fin n) ℝ` and all
`x t : Fin n → ℝ`,
`∑' k : Fin n → ℕ, (t ^ k / k!) * H_k(x; Σ) = exp (tᵀ Σ⁻¹ x - (1 / 2) tᵀ Σ⁻¹ t)`. -/
theorem hasSum_mvHermite_generating_function {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (x t : Fin n → ℝ) :
    HasSum
      (fun k : Fin n → ℕ ↦
        ((∏ i, t i ^ k i) / (∏ i, (k i).factorial : ℝ)) * mvHermite S k x)
      (Real.exp (t ⬝ᵥ (S⁻¹ *ᵥ x) - (1 / 2 : ℝ) * (t ⬝ᵥ (S⁻¹ *ᵥ t)))) := by
  have hsymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hinv_symm : (S⁻¹).IsSymm := hsymm.inv
  have hbilin (u v : Fin n → ℝ) : u ⬝ᵥ (S⁻¹ *ᵥ v) = v ⬝ᵥ (S⁻¹ *ᵥ u) := by
    calc
      u ⬝ᵥ (S⁻¹ *ᵥ v) = (u ᵥ* S⁻¹) ⬝ᵥ v := Matrix.dotProduct_mulVec u S⁻¹ v
      _ = ((S⁻¹)ᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = (S⁻¹ *ᵥ u) ⬝ᵥ v := by rw [hinv_symm.eq]
      _ = v ⬝ᵥ (S⁻¹ *ᵥ u) := dotProduct_comm _ _
  let c₀ : ℝ := -(1 / 2 : ℝ) * (x ⬝ᵥ (S⁻¹ *ᵥ x))
  let b : Fin n → ℝ := fun j ↦ (S⁻¹ *ᵥ x) j
  let M : Matrix (Fin n) (Fin n) ℝ := -(1 / 2 : ℝ) • S⁻¹
  have hquad_id (u : Fin n → ℝ) :
      c₀ + (∑ j, b j * u j) + (∑ i, ∑ j, u i * M i j * u j) =
        -(1 / 2 : ℝ) * ((x - u) ⬝ᵥ (S⁻¹ *ᵥ (x - u))) := by
    have h1 : (∑ j, b j * u j) = u ⬝ᵥ (S⁻¹ *ᵥ x) := by
      simp [b, dotProduct, mul_comm]
    have h2 : (∑ i, ∑ j, u i * M i j * u j) = -(1 / 2 : ℝ) * (u ⬝ᵥ (S⁻¹ *ᵥ u)) := by
      simp only [M, Matrix.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have h3 : (x - u) ⬝ᵥ (S⁻¹ *ᵥ (x - u)) =
        x ⬝ᵥ (S⁻¹ *ᵥ x) - 2 * (u ⬝ᵥ (S⁻¹ *ᵥ x)) + u ⬝ᵥ (S⁻¹ *ᵥ u) := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hbilin x u]
      ring
    rw [h1, h2, h3]
    dsimp only [c₀]
    ring
  have hreal := hasSum_real_quadExp c₀ b M t
  have hfun_eq :
      (fun u : Fin n → ℝ ↦
        Real.exp (c₀ + (∑ j, b j * u j) + (∑ i, ∑ j, u i * M i j * u j))) =
        fun u : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * ((x - u) ⬝ᵥ (S⁻¹ *ᵥ (x - u)))) := by
    ext u
    rw [hquad_id]
  rw [hfun_eq, hquad_id] at hreal
  have hscaled := hreal.mul_left (Real.exp ((1 / 2 : ℝ) * (x ⬝ᵥ (S⁻¹ *ᵥ x))))
  convert hscaled using 1
  · ext k
    rw [mvHermite_apply, multiPartialDeriv_sub_left k
      (fun y : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ (S⁻¹ *ᵥ y)))) x 0, sub_zero]
    ring
  · rw [← Real.exp_add]
    congr 1
    have h4 : (x - t) ⬝ᵥ (S⁻¹ *ᵥ (x - t)) =
        x ⬝ᵥ (S⁻¹ *ᵥ x) - 2 * (t ⬝ᵥ (S⁻¹ *ᵥ x)) + t ⬝ᵥ (S⁻¹ *ᵥ t) := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hbilin x t]
      ring
    rw [h4]
    ring

/-- **Multivariate exponential generating function (`\label{eq:crux}`, Rahman 2017 Prop. 6),
`tsum` form:** for symmetric positive definite `Σ : Matrix (Fin n) (Fin n) ℝ` and all
`x t : Fin n → ℝ`,
`∑' k : Fin n → ℕ, (t ^ k / k!) * H_k(x; Σ) = exp (tᵀ Σ⁻¹ x - (1 / 2) tᵀ Σ⁻¹ t)`. -/
theorem tsum_mvHermite_generating_function {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (x t : Fin n → ℝ) :
    (∑' k : Fin n → ℕ,
      ((∏ i, t i ^ k i) / (∏ i, (k i).factorial : ℝ)) * mvHermite S k x) =
      Real.exp (t ⬝ᵥ (S⁻¹ *ᵥ x) - (1 / 2 : ℝ) * (t ⬝ᵥ (S⁻¹ *ᵥ t))) :=
  (hasSum_mvHermite_generating_function hS x t).tsum_eq

end Papers.arxiv_2601_19954
