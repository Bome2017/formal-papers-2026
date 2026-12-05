module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven G. Johnson and Matteo Frigo, "Implementing FFTs in Practice", arXiv:2602.23525 (2026-02-26;
originally Ch. 11 in Fast Fourier Transforms, ed. C. S. Burrus, Rice Univ.: Connexions, 2008),
https://arxiv.org/abs/2602.23525. Original paper copyright (c) 2008 Steven G. Johnson and Matteo
Frigo, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.NumericalAnalysis.FastFourier.Factorization
public import PaperLib.NumericalAnalysis.FastFourier.LinearNetwork

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Codelet DAG Transformations and Numerical Accuracy in FFTs

Formalization of Sections 5
and 6 of Steven G. Johnson and Matteo Frigo, *Implementing FFTs in
Practice*: codelet DAG transformations, SIMD real/imaginary DFT decomposition, $O(\log_2 n)$
$\ell_2$ forward rounding error for recursive radix-2 FFT, twiddle-factor recurrences vs two-table
factorization, Ergun's self-test uniqueness theorem, and concrete witnesses. Standard Lean axioms.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2602_23525.Accuracy

/-! ## Section 1: Codelet DAG Transformations and SIMD Decomposition -/

section CodeletTransformations

/-- Network transposition for symbolic `genfft` codelet DAGs: reversing every edge transposes the
transfer matrix computed by the linear network. -/
theorem codelet_network_transposition_matrix {R : Type*} [CommRing R] {N m k : ℕ}
    (net : FastFourier.LinearNetwork R N m k) :
    net.transpose.transferMatrix = net.transferMatrixᵀ := net.transferMatrix_transpose

/-- Adjoint pairing for network transposition: $\langle \mathrm{net}(x), z \rangle =
\langle x, \mathrm{net}^{\top}(z) \rangle$ for all input and output vectors $x, z$. -/
theorem codelet_network_transposition {R : Type*} [CommRing R] {N m k : ℕ}
    (net : FastFourier.LinearNetwork R N m k) (x : Fin m → R) (z : Fin k → R) :
    dotProduct (net.eval x) z = dotProduct x (net.transpose.eval z) :=
  net.dotProduct_eval_eq_dotProduct_eval_transpose x z

/-- Transposing a codelet linear network twice recovers the original network. -/
theorem codelet_network_transpose_involutive {R : Type*} [CommRing R] {N m k : ℕ}
    (net : FastFourier.LinearNetwork R N m k) : net.transpose.transpose = net :=
  net.transpose_transpose

/-- Negative-constant elimination via vertex sign propagation: re-signing internal vertices by
$s(v) \in \{\pm 1\}$ with $s = 1$ on inputs and outputs preserves the computed transform. -/
theorem codelet_negative_constant_elimination {R : Type*} [CommRing R] {N m k : ℕ}
    (net : FastFourier.LinearNetwork R N m k) {s : Fin N → R} (hs : ∀ v, s v * s v = 1)
    (hin : ∀ i, s (net.inputs i) = 1) (hout : ∀ j, s (net.outputs j) = 1) :
    (net.resign s).eval = net.eval := net.eval_resign hs hin hout

/-- Signed-magnitude vertex evaluation: every vertex evaluation splits into additions and
subtractions (`edgeSign u v ∈ {1, -1}`) of nonnegative weights `absWeight u v`. -/
theorem codelet_signed_abs_propagation {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {N m k : ℕ} (net : FastFourier.LinearNetwork R N m k)
    (x : Fin m → R) (v : Fin N) :
    net.evalVertex x v = net.inputVec x v +
      ∑ u : Fin N, net.edgeSign u v * (net.absWeight u v * net.evalVertex x u) :=
  net.evalVertex_eq_signed_abs x v

/-- SIMD real/imaginary decomposition of a length-$N$ complex DFT:
$\mathrm{DFT}(A + i B) = \mathrm{DFT}(A) + i\,\mathrm{DFT}(B)$ for real arrays $A, B$. -/
theorem dft_simd_real_imag {N : ℕ} [NeZero N] (A B : ZMod N → ℝ) (k : ZMod N) :
    ZMod.dft (fun j : ZMod N ↦ (A j : ℂ) + Complex.I * (B j : ℂ)) k =
      ZMod.dft (fun j : ZMod N ↦ (A j : ℂ)) k +
        Complex.I * ZMod.dft (fun j : ZMod N ↦ (B j : ℂ)) k := by
  simp only [ZMod.dft_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Conjugate symmetry of the DFT of a real-valued array:
$\mathrm{DFT}(A)[-k] = \overline{\mathrm{DFT}(A)[k]}$. -/
theorem dft_real_conj_symm {N : ℕ} [NeZero N] (A : ZMod N → ℝ) (k : ZMod N) :
    ZMod.dft (fun j : ZMod N ↦ (A j : ℂ)) (-k) =
      star (ZMod.dft (fun j : ZMod N ↦ (A j : ℂ)) k) := by
  simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.conj_ofReal, show starRingEnd ℂ (ZMod.stdAddChar (-(j * k))) =
    ZMod.stdAddChar (-(j * (-k))) by
      rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
        ← AddChar.map_neg_eq_inv]; congr 2; ring]

end CodeletTransformations

/-! ## Section 2: Worst-Case $O(\log_2 n)$ $\ell_2$ Error of Recursive Radix-2 FFT -/

section Radix2Accuracy

/-- Floating-point arithmetic and twiddle-table perturbation model for recursive radix-2 FFT. -/
structure PerturbedRadix2Spec where
  /-- Relative error bound for complex addition and subtraction. -/
  ηA : ℝ
  /-- Relative error bound for complex multiplication. -/
  ηM : ℝ
  /-- Uniform additive error bound for approximate twiddle factors. -/
  μ : ℝ
  hηA : 0 ≤ ηA
  hηM : 0 ≤ ηM
  hμ : 0 ≤ μ
  /-- Perturbed complex addition operator. -/
  flAdd : ℂ → ℂ → ℂ
  /-- Perturbed complex subtraction operator. -/
  flSub : ℂ → ℂ → ℂ
  /-- Perturbed complex multiplication operator. -/
  flMul : ℂ → ℂ → ℂ
  hflAdd : ∀ w z, ‖flAdd w z - (w + z)‖ ≤ ηA * ‖w + z‖
  hflSub : ∀ w z, ‖flSub w z - (w - z)‖ ≤ ηA * ‖w - z‖
  hflMul : ∀ w z, ‖flMul w z - w * z‖ ≤ ηM * ‖w‖ * ‖z‖
  /-- Approximate twiddle factor table entry at half-size `h` and index `k`. -/
  twiddleHat : ℕ → ℕ → ℂ
  htwiddle : ∀ h k, ‖twiddleHat h k - FastFourier.omega (2 * h) ^ k‖ ≤ μ

/-- Combined single-stage relative amplification factor
$\eta = (1 + \eta_A)(1 + \eta_M)(1 + \mu) - 1$. -/
def PerturbedRadix2Spec.stageError (spec : PerturbedRadix2Spec) : ℝ :=
  (1 + spec.ηA) * (1 + spec.ηM) * (1 + spec.μ) - 1
theorem PerturbedRadix2Spec.stageError_def (spec : PerturbedRadix2Spec) :
    spec.stageError = (1 + spec.ηA) * (1 + spec.ηM) * (1 + spec.μ) - 1 := rfl
theorem PerturbedRadix2Spec.stageError_nonneg (spec : PerturbedRadix2Spec) :
    0 ≤ spec.stageError := by
  rw [stageError_def]
  have h12 : 1 ≤ (1 + spec.ηA) * (1 + spec.ηM) := by nlinarith [spec.hηA, spec.hηM]
  nlinarith [spec.hμ]

lemma two_mul_lt_pow_succ {m : ℕ} (ℓ : Fin (2 ^ m)) : 2 * ℓ.val < 2 ^ (m + 1) := by
  rw [pow_succ']; omega
lemma two_mul_add_one_lt_pow_succ {m : ℕ} (ℓ : Fin (2 ^ m)) : 2 * ℓ.val + 1 < 2 ^ (m + 1) := by
  rw [pow_succ']; omega
lemma sub_pow_two_lt {m : ℕ} (k : Fin (2 ^ (m + 1))) : k.val - 2 ^ m < 2 ^ m := by
  have hlt := lt_of_lt_of_eq k.isLt (pow_succ' 2 m); omega

/-- Even-indexed subvector of length $2^m$ extracted from a vector of length $2^{m+1}$. -/
def evenHalf {m : ℕ} (x : Fin (2 ^ (m + 1)) → ℂ) (ℓ : Fin (2 ^ m)) : ℂ :=
  x ⟨2 * ℓ.val, two_mul_lt_pow_succ ℓ⟩
theorem evenHalf_def {m : ℕ} (x : Fin (2 ^ (m + 1)) → ℂ) :
    evenHalf x = fun ℓ : Fin (2 ^ m) ↦ x ⟨2 * ℓ.val, two_mul_lt_pow_succ ℓ⟩ := rfl
@[simp] theorem evenHalf_apply {m : ℕ} (x : Fin (2 ^ (m + 1)) → ℂ) (ℓ : Fin (2 ^ m)) :
    evenHalf x ℓ = x ⟨2 * ℓ.val, two_mul_lt_pow_succ ℓ⟩ := rfl

/-- Odd-indexed subvector of length $2^m$ extracted from a vector of length $2^{m+1}$. -/
def oddHalf {m : ℕ} (x : Fin (2 ^ (m + 1)) → ℂ) (ℓ : Fin (2 ^ m)) : ℂ :=
  x ⟨2 * ℓ.val + 1, two_mul_add_one_lt_pow_succ ℓ⟩
theorem oddHalf_def {m : ℕ} (x : Fin (2 ^ (m + 1)) → ℂ) :
    oddHalf x = fun ℓ : Fin (2 ^ m) ↦ x ⟨2 * ℓ.val + 1, two_mul_add_one_lt_pow_succ ℓ⟩ := rfl
@[simp] theorem oddHalf_apply {m : ℕ} (x : Fin (2 ^ (m + 1)) → ℂ) (ℓ : Fin (2 ^ m)) :
    oddHalf x ℓ = x ⟨2 * ℓ.val + 1, two_mul_add_one_lt_pow_succ ℓ⟩ := rfl

/-- Radix-2 butterfly combination of length-$2^m$ even and odd subtransforms. -/
def butterflyCombine {m : ℕ} (u v : Fin (2 ^ m) → ℂ) (k : Fin (2 ^ (m + 1))) : ℂ :=
  if hk : k.val < 2 ^ m then u ⟨k.val, hk⟩ + v ⟨k.val, hk⟩
  else u ⟨k.val - 2 ^ m, sub_pow_two_lt k⟩ - v ⟨k.val - 2 ^ m, sub_pow_two_lt k⟩

/-- Exact depth-first recursive decimation-in-time radix-2 FFT on $n = 2^m$ complex samples. -/
noncomputable def exactRecfft2 : {m : ℕ} → (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ
  | 0, x => x
  | m + 1, x => butterflyCombine (exactRecfft2 (evenHalf x))
      (fun r ↦ FastFourier.omega (2 * 2 ^ m) ^ r.val * exactRecfft2 (oddHalf x) r)

@[simp] theorem exactRecfft2_zero (x : Fin (2 ^ 0) → ℂ) : exactRecfft2 x = x := rfl
theorem exactRecfft2_succ {m : ℕ} (x : Fin (2 ^ (m + 1)) → ℂ) (k : Fin (2 ^ (m + 1))) :
    exactRecfft2 x k = if hk : k.val < 2 ^ m then
        exactRecfft2 (evenHalf x) ⟨k.val, hk⟩ +
          FastFourier.omega (2 * 2 ^ m) ^ k.val * exactRecfft2 (oddHalf x) ⟨k.val, hk⟩
      else exactRecfft2 (evenHalf x) ⟨k.val - 2 ^ m, sub_pow_two_lt k⟩ -
        FastFourier.omega (2 * 2 ^ m) ^ (k.val - 2 ^ m) *
          exactRecfft2 (oddHalf x) ⟨k.val - 2 ^ m, sub_pow_two_lt k⟩ := rfl

/-- Floating-point perturbed recursive radix-2 FFT under `spec : PerturbedRadix2Spec`. -/
def perturbedRecfft2 (spec : PerturbedRadix2Spec) :
    {m : ℕ} → (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ
  | 0, x => x
  | m + 1, x =>
    let e := perturbedRecfft2 spec (evenHalf x); let o := perturbedRecfft2 spec (oddHalf x)
    fun k ↦ if hk : k.val < 2 ^ m then
      spec.flAdd (e ⟨k.val, hk⟩) (spec.flMul (spec.twiddleHat (2 ^ m) k.val) (o ⟨k.val, hk⟩))
    else spec.flSub (e ⟨k.val - 2 ^ m, sub_pow_two_lt k⟩)
      (spec.flMul (spec.twiddleHat (2 ^ m) (k.val - 2 ^ m)) (o ⟨k.val - 2 ^ m, sub_pow_two_lt k⟩))

@[simp] theorem perturbedRecfft2_zero (spec : PerturbedRadix2Spec) (x : Fin (2 ^ 0) → ℂ) :
    perturbedRecfft2 spec x = x := rfl
theorem perturbedRecfft2_succ (spec : PerturbedRadix2Spec) {m : ℕ}
    (x : Fin (2 ^ (m + 1)) → ℂ) (k : Fin (2 ^ (m + 1))) :
    perturbedRecfft2 spec x k = if hk : k.val < 2 ^ m then
        spec.flAdd (perturbedRecfft2 spec (evenHalf x) ⟨k.val, hk⟩)
          (spec.flMul (spec.twiddleHat (2 ^ m) k.val)
            (perturbedRecfft2 spec (oddHalf x) ⟨k.val, hk⟩))
      else spec.flSub (perturbedRecfft2 spec (evenHalf x) ⟨k.val - 2 ^ m, sub_pow_two_lt k⟩)
        (spec.flMul (spec.twiddleHat (2 ^ m) (k.val - 2 ^ m))
          (perturbedRecfft2 spec (oddHalf x) ⟨k.val - 2 ^ m, sub_pow_two_lt k⟩)) := rfl

/-- Squared Euclidean $\ell_2$ norm $\sum_{i=0}^{n-1} |x_i|^2$ on `Fin n → ℂ`. -/
noncomputable def l2NormSq {n : ℕ} (x : Fin n → ℂ) : ℝ := ∑ i : Fin n, ‖x i‖ ^ 2
theorem l2NormSq_def {n : ℕ} (x : Fin n → ℂ) : l2NormSq x = ∑ i : Fin n, ‖x i‖ ^ 2 := rfl

/-- Euclidean $\ell_2$ norm $\sqrt{\sum_{i=0}^{n-1} |x_i|^2}$ on `Fin n → ℂ`. -/
noncomputable def l2Norm {n : ℕ} (x : Fin n → ℂ) : ℝ := Real.sqrt (l2NormSq x)
theorem l2Norm_def {n : ℕ} (x : Fin n → ℂ) : l2Norm x = Real.sqrt (l2NormSq x) := rfl
theorem l2NormSq_nonneg {n : ℕ} (x : Fin n → ℂ) : 0 ≤ l2NormSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem l2Norm_nonneg {n : ℕ} (x : Fin n → ℂ) : 0 ≤ l2Norm x := Real.sqrt_nonneg _

/-- Minkowski $\ell_2$ triangle inequality on `Fin n → ℂ`. -/
theorem l2Norm_add_le {n : ℕ} (u v : Fin n → ℂ) : l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  rw [l2Norm_def, Real.sqrt_le_left (add_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v)), l2NormSq_def]
  have hcs : ∑ i : Fin n, ‖u i‖ * ‖v i‖ ≤ l2Norm u * l2Norm v := by
    have hsq : (∑ i : Fin n, ‖u i‖ * ‖v i‖) ^ 2 ≤ (l2Norm u * l2Norm v) ^ 2 := by
      rw [mul_pow, l2Norm_def, l2Norm_def, Real.sq_sqrt (l2NormSq_nonneg u),
        Real.sq_sqrt (l2NormSq_nonneg v), l2NormSq_def, l2NormSq_def]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)
    nlinarith [Finset.sum_nonneg (s := Finset.univ)
        fun i _ ↦ mul_nonneg (norm_nonneg (u i)) (norm_nonneg (v i)),
      mul_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v)]
  have hpt : ∑ i : Fin n, ‖(u + v) i‖ ^ 2 ≤
      l2NormSq u + 2 * (∑ i : Fin n, ‖u i‖ * ‖v i‖) + l2NormSq v :=
    (Finset.sum_le_sum (fun i _ ↦ (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u i) (v i))
      2).trans_eq (by ring) : ∀ i ∈ Finset.univ,
        ‖(u + v) i‖ ^ 2 ≤ ‖u i‖ ^ 2 + 2 * (‖u i‖ * ‖v i‖) + ‖v i‖ ^ 2)).trans_eq
      (by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, l2NormSq_def])
  rw [l2Norm_def, l2Norm_def] at hcs ⊢
  nlinarith [Real.sq_sqrt (l2NormSq_nonneg u), Real.sq_sqrt (l2NormSq_nonneg v)]

private lemma l2Norm_le_of_pointwise_mul {n : ℕ} (u : Fin n → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (v : Fin n → ℂ) (h : ∀ i, ‖u i‖ ≤ c * ‖v i‖) : l2Norm u ≤ c * l2Norm v := by
  rw [l2Norm_def, Real.sqrt_le_left (mul_nonneg hc (l2Norm_nonneg v)), l2NormSq_def]
  have hsum : ∑ i : Fin n, ‖u i‖ ^ 2 ≤ c ^ 2 * l2NormSq v := by
    rw [l2NormSq_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans_eq (by ring)
  exact hsum.trans_eq (by rw [l2Norm_def]; nlinarith [Real.sq_sqrt (l2NormSq_nonneg v)])

private lemma l2NormSq_le_sq_mul {n : ℕ} {u v : Fin n → ℂ} {c : ℝ}
    (h : l2Norm u ≤ c * l2Norm v) : l2NormSq u ≤ c ^ 2 * l2NormSq v := by
  have h1 := pow_le_pow_left₀ (l2Norm_nonneg u) h 2
  rwa [l2Norm_def, l2Norm_def, Real.sq_sqrt (l2NormSq_nonneg u), mul_pow,
    Real.sq_sqrt (l2NormSq_nonneg v)] at h1

private theorem zmodDft_cast {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (h : n₁ = n₂)
    (x : Fin n₁ → ℂ) (k : Fin n₁) :
    ZMod.dft (fun j : ZMod n₁ ↦ x ⟨j.val, j.val_lt⟩) (k.val : ZMod n₁) =
      ZMod.dft (fun j : ZMod n₂ ↦ x ⟨j.val, h ▸ j.val_lt⟩) (k.val : ZMod n₂) := by subst h; rfl

private def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun k := (k.val : ZMod n); invFun j := ⟨j.val, j.val_lt⟩
  left_inv k := by ext; dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
  right_inv j := ZMod.natCast_zmod_val j

/-- Exactness of `exactRecfft2`: on $n = 2^m$ samples, `exactRecfft2 x` computes `ZMod.dft`. -/
theorem exactRecfft2_eq_zmodDft : ∀ {m : ℕ} (x : Fin (2 ^ m) → ℂ) (k : Fin (2 ^ m)),
    exactRecfft2 x k =
      ZMod.dft (fun j : ZMod (2 ^ m) ↦ x ⟨j.val, j.val_lt⟩) (k.val : ZMod (2 ^ m))
  | 0, x, k => by
    simp only [exactRecfft2_zero, ZMod.dft_apply, smul_eq_mul,
      show (k.val : ZMod (2 ^ 0)) = 0 by rw [Fin.val_eq_zero k, Nat.cast_zero],
      mul_zero, neg_zero, AddChar.map_zero_eq_one, one_mul]
    rw [Finset.sum_eq_single 0]
    · congr 1; exact Fin.ext (Fin.val_eq_zero k)
    · intro j _ hj; have := j.val_lt
      exact absurd (ZMod.val_injective (2 ^ 0) (by simpa using (by omega : j.val = 0))) hj
    · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
  | m + 1, x, k => by
    have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    rw [zmodDft_cast hpow x k, exactRecfft2_succ]
    let X : ZMod (2 ^ m * 2) → ℂ := fun j ↦ x ⟨j.val, lt_of_lt_of_eq j.val_lt hpow.symm⟩
    have hhalf : ∀ (y : Fin (2 ^ m) → ℂ) (offset : ℕ)
        (hy : ∀ r : Fin (2 ^ m), y r = X ((r.val * 2 + offset : ℕ) : ZMod (2 ^ m * 2)))
        (ℓ₁ : ℕ) (hℓ₁ : ℓ₁ < 2 ^ m),
        exactRecfft2 y ⟨ℓ₁, hℓ₁⟩ = ∑ l ∈ Finset.range (2 ^ m),
          FastFourier.omega (2 ^ m) ^ (l * ℓ₁) * X ((l * 2 + offset : ℕ) : ZMod (2 ^ m * 2)) := by
      intro y offset hy ℓ₁ hℓ₁; rw [exactRecfft2_eq_zmodDft y ⟨ℓ₁, hℓ₁⟩, ZMod.dft_apply]
      have h1 : ∑ j : ZMod (2 ^ m), ZMod.stdAddChar (-(j * (ℓ₁ : ZMod (2 ^ m)))) •
            y ⟨j.val, j.val_lt⟩ = ∑ i : Fin (2 ^ m), FastFourier.omega (2 ^ m) ^ (i.val * ℓ₁) *
              X ((i.val * 2 + offset : ℕ) : ZMod (2 ^ m * 2)) := by
        refine Fintype.sum_equiv (finEquivZMod (2 ^ m)).symm _ _ fun j ↦ ?_
        have h1' : (finEquivZMod (2 ^ m)).symm j = ⟨j.val, j.val_lt⟩ := rfl
        rw [h1', smul_eq_mul, ← hy ⟨j.val, j.val_lt⟩, FastFourier.omega_pow_eq_stdAddChar]; simp
      rw [h1, Fin.sum_univ_eq_sum_range fun l ↦ FastFourier.omega (2 ^ m) ^ (l * ℓ₁) *
        X ((l * 2 + offset : ℕ) : ZMod (2 ^ m * 2))]
    have heven := hhalf (evenHalf x) 0 fun r ↦ by
      have hv : (((r.val * 2 + 0 : ℕ) : ZMod (2 ^ m * 2))).val = r.val * 2 + 0 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      dsimp only [X, evenHalf]; congr 1; exact Fin.ext (by dsimp only; rw [hv]; omega)
    have hodd := hhalf (oddHalf x) 1 fun r ↦ by
      have hv : (((r.val * 2 + 1 : ℕ) : ZMod (2 ^ m * 2))).val = r.val * 2 + 1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      dsimp only [X, oddHalf]; congr 1; exact Fin.ext (by dsimp only; rw [hv]; omega)
    by_cases hk : k.val < 2 ^ m
    · simp only [hk, ↓reduceDIte]
      rw [show (k.val : ZMod (2 ^ m * 2)) = ((k.val + 0 * 2 ^ m : ℕ) : ZMod (2 ^ m * 2)) by simp,
        FastFourier.dft_cooleyTukey_range (n₁ := 2 ^ m) (n₂ := 2) X k.val 0,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [smul_eq_mul, mul_zero, zero_mul, pow_zero, one_mul, heven k.val hk, hodd k.val hk,
        mul_comm (2 ^ m) 2]
    · simp only [hk, ↓reduceDIte]; set r := k.val - 2 ^ m; have hr : r < 2 ^ m := sub_pow_two_lt k
      rw [show (k.val : ZMod (2 ^ m * 2)) = ((r + 1 * 2 ^ m : ℕ) : ZMod (2 ^ m * 2)) by
          congr 1; omega, FastFourier.dft_cooleyTukey_range (n₁ := 2 ^ m) (n₂ := 2) X r 1,
        Finset.sum_range_succ, Finset.sum_range_one, heven r hr, hodd r hr]
      simp only [smul_eq_mul, zero_mul, pow_zero, one_mul, pow_one, FastFourier.omega_two,
        mul_comm (2 ^ m) 2, mul_comm _ r, add_comm _ 1, add_zero]; ring

/-- Parseval identity for `exactRecfft2`: $\| \mathrm{exactRecfft2}(x) \|_2^2 = 2^m \|x\|_2^2$. -/
theorem l2NormSq_exactRecfft2 {m : ℕ} (x : Fin (2 ^ m) → ℂ) :
    l2NormSq (exactRecfft2 x) = (2 ^ m : ℝ) * l2NormSq x := by
  rw [l2NormSq_def, l2NormSq_def]; let X : ZMod (2 ^ m) → ℂ := fun j ↦ x ⟨j.val, j.val_lt⟩
  have h1 := Fintype.sum_equiv (finEquivZMod (2 ^ m)) (fun k : Fin (2 ^ m) ↦ ‖exactRecfft2 x k‖ ^ 2)
    (fun k : ZMod (2 ^ m) ↦ ‖ZMod.dft X k‖ ^ 2) fun k ↦ by rw [exactRecfft2_eq_zmodDft]; rfl
  have h2 := Fintype.sum_equiv (finEquivZMod (2 ^ m)).symm (fun j : ZMod (2 ^ m) ↦ ‖X j‖ ^ 2)
    (fun i : Fin (2 ^ m) ↦ ‖x i‖ ^ 2) fun _ ↦ rfl
  rw [h1, ZMod.sum_norm_dft_sq_eq X, h2]; norm_cast

/-- $\ell_2$ norm scaling of `exactRecfft2`:
$\| \mathrm{exactRecfft2}(x) \|_2 = 2^{m/2} \|x\|_2$. -/
theorem l2Norm_exactRecfft2 {m : ℕ} (x : Fin (2 ^ m) → ℂ) :
    l2Norm (exactRecfft2 x) = Real.sqrt (2 ^ m : ℝ) * l2Norm x := by
  rw [l2Norm_def, l2Norm_def, l2NormSq_exactRecfft2, Real.sqrt_mul (by positivity)]

private lemma l2NormSq_butterflyCombine {m : ℕ} (u v : Fin (2 ^ m) → ℂ) :
    l2NormSq (butterflyCombine u v) = 2 * (l2NormSq u + l2NormSq v) := by
  let g : ℕ → ℝ := fun i ↦ if hi : i < 2 ^ (m + 1) then ‖butterflyCombine u v ⟨i, hi⟩‖ ^ 2 else 0
  have hL : l2NormSq (butterflyCombine u v) = ∑ i ∈ Finset.range (2 ^ (m + 1)), g i := by
    rw [l2NormSq_def, ← Fin.sum_univ_eq_sum_range g]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [g, k.isLt, ↓reduceDIte]
  rw [hL, show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by rw [pow_succ]; ring, Finset.sum_range_add g,
    ← Fin.sum_univ_eq_sum_range g, ← Fin.sum_univ_eq_sum_range (fun r ↦ g (2 ^ m + r))]
  have hbot : ∑ r : Fin (2 ^ m), g r.val = ∑ r : Fin (2 ^ m), ‖u r + v r‖ ^ 2 :=
    Finset.sum_congr rfl fun r _ ↦ by
      simp [g, butterflyCombine, show r.val < 2 ^ (m + 1) by rw [pow_succ']; omega, r.isLt]
  have htop : ∑ r : Fin (2 ^ m), g (2 ^ m + r.val) = ∑ r : Fin (2 ^ m), ‖u r - v r‖ ^ 2 :=
    Finset.sum_congr rfl fun r _ ↦ by
      have hlt : 2 ^ m + r.val < 2 ^ (m + 1) := by rw [pow_succ']; omega
      simp [g, butterflyCombine, hlt, show ¬(2 ^ m + r.val < 2 ^ m) by omega]
  rw [hbot, htop, ← Finset.sum_add_distrib, l2NormSq_def, l2NormSq_def, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    linarith [norm_add_sq_real (u r) (v r), norm_sub_sq_real (u r) (v r)]

/-- Worst-case relative $\ell_2$ forward rounding error bound for recursive radix-2 FFT:
$\|\widehat{y} - y\|_2 \le ((1 + \eta)^m - 1) \|y\|_2$ where $y = \mathrm{exactRecfft2}(x)$ and
$\eta = (1 + \eta_A)(1 + \eta_M)(1 + \mu) - 1$. -/
theorem perturbedRecfft2_l2_error (spec : PerturbedRadix2Spec) :
    ∀ {m : ℕ} (x : Fin (2 ^ m) → ℂ),
      l2Norm (fun k ↦ perturbedRecfft2 spec x k - exactRecfft2 x k) ≤
        ((1 + spec.stageError) ^ m - 1) * l2Norm (exactRecfft2 x)
  | 0, x => by
    rw [show (fun k : Fin (2 ^ 0) ↦ perturbedRecfft2 spec x k - exactRecfft2 x k) = 0 by
      ext k; simp]
    simp [l2Norm_def, l2NormSq_def]
  | m + 1, x => by
    set η := spec.stageError; have hη : 0 ≤ η := spec.stageError_nonneg
    have h1ηm : 1 ≤ (1 + η) ^ m := one_le_pow₀ (by linarith)
    let e := exactRecfft2 (evenHalf x); let o := exactRecfft2 (oddHalf x)
    let eHat := perturbedRecfft2 spec (evenHalf x); let oHat := perturbedRecfft2 spec (oddHalf x)
    have ihe : l2Norm (eHat - e) ≤ ((1 + η) ^ m - 1) * l2Norm e :=
      perturbedRecfft2_l2_error spec (evenHalf x)
    have iho : l2Norm (oHat - o) ≤ ((1 + η) ^ m - 1) * l2Norm o :=
      perturbedRecfft2_l2_error spec (oddHalf x)
    have iho_norm : l2Norm oHat ≤ (1 + η) ^ m * l2Norm o := by
      have ht := l2Norm_add_le o (oHat - o); rw [add_sub_cancel] at ht; linarith
    let t : Fin (2 ^ m) → ℂ := fun r ↦ FastFourier.omega (2 * 2 ^ m) ^ r.val * o r
    let tHat : Fin (2 ^ m) → ℂ := fun r ↦ spec.flMul (spec.twiddleHat (2 ^ m) r.val) (oHat r)
    have ht_norm : l2NormSq t = l2NormSq o := by
      rw [l2NormSq_def, l2NormSq_def]; exact Finset.sum_congr rfl fun r _ ↦ by simp [t]
    have h1Mμ : 1 ≤ (1 + spec.ηM) * (1 + spec.μ) := by nlinarith [spec.hηM, spec.hμ]
    set β := (1 + spec.ηM) * (1 + spec.μ) * (1 + η) ^ m - 1; have hβ : 0 ≤ β := by nlinarith
    have hdt : l2Norm (tHat - t) ≤ β * l2Norm o := by
      let δ1 : Fin (2 ^ m) → ℂ := fun r ↦
        spec.flMul (spec.twiddleHat (2 ^ m) r.val) (oHat r) - spec.twiddleHat (2 ^ m) r.val * oHat r
      let δ2 : Fin (2 ^ m) → ℂ := fun r ↦
        (spec.twiddleHat (2 ^ m) r.val - FastFourier.omega (2 * 2 ^ m) ^ r.val) * oHat r
      let δ3 : Fin (2 ^ m) → ℂ := fun r ↦ FastFourier.omega (2 * 2 ^ m) ^ r.val * (oHat r - o r)
      have hdecomp : tHat - t = δ1 + (δ2 + δ3) := by
        ext r; dsimp only [tHat, t, δ1, δ2, δ3, Pi.add_apply, Pi.sub_apply]; ring
      have h1μ : 0 ≤ 1 + spec.μ := by linarith [spec.hμ]
      have hδ1 : l2Norm δ1 ≤ spec.ηM * (1 + spec.μ) * l2Norm oHat :=
        l2Norm_le_of_pointwise_mul δ1 _ (mul_nonneg spec.hηM h1μ) oHat fun r ↦ by
          have htw : ‖spec.twiddleHat (2 ^ m) r.val‖ ≤ 1 + spec.μ := by
            have ht := norm_add_le (FastFourier.omega (2 * 2 ^ m) ^ r.val)
              (spec.twiddleHat (2 ^ m) r.val - FastFourier.omega (2 * 2 ^ m) ^ r.val)
            rw [add_sub_cancel, norm_pow, FastFourier.norm_omega, one_pow] at ht
            linarith [spec.htwiddle (2 ^ m) r.val]
          nlinarith [spec.hflMul (spec.twiddleHat (2 ^ m) r.val) (oHat r),
            mul_nonneg spec.hηM (norm_nonneg (oHat r))]
      have hδ2 : l2Norm δ2 ≤ spec.μ * l2Norm oHat :=
        l2Norm_le_of_pointwise_mul δ2 spec.μ spec.hμ oHat fun r ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (spec.htwiddle _ _) (norm_nonneg _)
      have hδ3 : l2Norm δ3 = l2Norm (oHat - o) := by
        rw [l2Norm_def, l2Norm_def, l2NormSq_def, l2NormSq_def]
        congr 1; exact Finset.sum_congr rfl fun r _ ↦ by simp [δ3]
      have htri : l2Norm (tHat - t) ≤
          (spec.ηM * (1 + spec.μ) + spec.μ) * l2Norm oHat + l2Norm (oHat - o) := by
        rw [hdecomp]; linarith [l2Norm_add_le δ1 (δ2 + δ3), l2Norm_add_le δ2 δ3]
      have hstep := mul_le_mul_of_nonneg_left iho_norm
        (add_nonneg (mul_nonneg spec.hηM h1μ) spec.hμ)
      calc l2Norm (tHat - t) ≤ (spec.ηM * (1 + spec.μ) + spec.μ) * ((1 + η) ^ m * l2Norm o) +
            ((1 + η) ^ m - 1) * l2Norm o := htri.trans (add_le_add hstep iho)
        _ = β * l2Norm o := by dsimp only [β]; ring
    have ihe' : l2Norm (eHat - e) ≤ β * l2Norm e :=
      ihe.trans (mul_le_mul_of_nonneg_right (by dsimp only [β]; nlinarith) (l2Norm_nonneg e))
    let y : Fin (2 ^ (m + 1)) → ℂ := exactRecfft2 x
    let yHat : Fin (2 ^ (m + 1)) → ℂ := perturbedRecfft2 spec x
    let Δprop := butterflyCombine (eHat - e) (tHat - t)
    let Δadd : Fin (2 ^ (m + 1)) → ℂ := fun k ↦
      if hk : k.val < 2 ^ m then
        spec.flAdd (eHat ⟨k.val, hk⟩) (tHat ⟨k.val, hk⟩) - (eHat ⟨k.val, hk⟩ + tHat ⟨k.val, hk⟩)
      else let r : Fin (2 ^ m) := ⟨k.val - 2 ^ m, sub_pow_two_lt k⟩
        spec.flSub (eHat r) (tHat r) - (eHat r - tHat r)
    have hy_decomp : yHat - y = Δadd + Δprop := by
      ext k; dsimp only [yHat, y, Δadd, Δprop, butterflyCombine, Pi.add_apply, Pi.sub_apply]
      rw [perturbedRecfft2_succ, exactRecfft2_succ]
      by_cases hk : k.val < 2 ^ m <;> simp only [hk, ↓reduceDIte, eHat, e, tHat, t] <;> ring
    have hy_sq : l2NormSq y = 2 * (l2NormSq e + l2NormSq o) :=
      (l2NormSq_butterflyCombine e t).trans (by rw [ht_norm])
    have hΔprop : l2Norm Δprop ≤ β * l2Norm y := by
      rw [l2Norm_def, Real.sqrt_le_left (mul_nonneg hβ (l2Norm_nonneg y))]
      calc l2NormSq Δprop = 2 * (l2NormSq (eHat - e) + l2NormSq (tHat - t)) :=
            l2NormSq_butterflyCombine _ _
        _ ≤ 2 * (β ^ 2 * l2NormSq e + β ^ 2 * l2NormSq o) := by
          linarith [l2NormSq_le_sq_mul ihe', l2NormSq_le_sq_mul hdt]
        _ = β ^ 2 * l2NormSq y := by rw [hy_sq]; ring
        _ = (β * l2Norm y) ^ 2 := by rw [l2Norm_def]; nlinarith [Real.sq_sqrt (l2NormSq_nonneg y)]
    have hΔadd : l2Norm Δadd ≤ spec.ηA * l2Norm (y + Δprop) :=
      l2Norm_le_of_pointwise_mul Δadd spec.ηA spec.hηA (y + Δprop) fun k ↦ by
        dsimp only [Δadd, y, Δprop, butterflyCombine, Pi.add_apply, Pi.sub_apply]
        rw [exactRecfft2_succ]
        by_cases hk : k.val < 2 ^ m
        · simp only [hk, ↓reduceDIte]
          rw [show (e ⟨k.val, hk⟩ + FastFourier.omega (2 * 2 ^ m) ^ k.val * o ⟨k.val, hk⟩) +
              ((eHat ⟨k.val, hk⟩ - e ⟨k.val, hk⟩) + (tHat ⟨k.val, hk⟩ - t ⟨k.val, hk⟩)) =
              eHat ⟨k.val, hk⟩ + tHat ⟨k.val, hk⟩ by dsimp only [e, o, t]; ring]
          exact spec.hflAdd _ _
        · simp only [hk, ↓reduceDIte]; set r : Fin (2 ^ m) := ⟨k.val - 2 ^ m, sub_pow_two_lt k⟩
          rw [show (e r - FastFourier.omega (2 * 2 ^ m) ^ (k.val - 2 ^ m) * o r) +
              ((eHat r - e r) - (tHat r - t r)) = eHat r - tHat r by dsimp only [e, o, t, r]; ring]
          exact spec.hflSub _ _
    have hΔadd' := hΔadd.trans (mul_le_mul_of_nonneg_left (l2Norm_add_le y Δprop) spec.hηA)
    have htot : l2Norm (Δadd + Δprop) ≤ (spec.ηA + (1 + spec.ηA) * β) * l2Norm y := by
      have htri := l2Norm_add_le Δadd Δprop; nlinarith [show 0 ≤ 1 + spec.ηA by linarith [spec.hηA]]
    have halg : spec.ηA + (1 + spec.ηA) * β = (1 + η) ^ (m + 1) - 1 := by
      dsimp only [β, η, PerturbedRadix2Spec.stageError]; ring
    rw [show (fun k ↦ perturbedRecfft2 spec x k - exactRecfft2 x k) = yHat - y from rfl,
      hy_decomp, ← halg]; exact htot

/-- Output $\ell_2$ norm stability of recursive radix-2 FFT:
$\|\widehat{y}\|_2 \le (1 + \eta)^m \|y\|_2$. -/
theorem perturbedRecfft2_l2_bound (spec : PerturbedRadix2Spec) {m : ℕ} (x : Fin (2 ^ m) → ℂ) :
    l2Norm (perturbedRecfft2 spec x) ≤ (1 + spec.stageError) ^ m * l2Norm (exactRecfft2 x) := by
  have herr : l2Norm (perturbedRecfft2 spec x - exactRecfft2 x) ≤
      ((1 + spec.stageError) ^ m - 1) * l2Norm (exactRecfft2 x) := perturbedRecfft2_l2_error spec x
  have htri := l2Norm_add_le (exactRecfft2 x) (perturbedRecfft2 spec x - exactRecfft2 x)
  rw [add_sub_cancel] at htri; nlinarith [l2Norm_nonneg (exactRecfft2 x)]

/-- Logarithmic $O(\log_2 n)$ forward error bound for $n = 2^m$ when $m \eta \le 1$:
$\|\widehat{y} - y\|_2 \le (e - 1)\,\eta\,m\,\|y\|_2$. -/
theorem perturbedRecfft2_l2_error_log (spec : PerturbedRadix2Spec) {m : ℕ}
    (hm : (m : ℝ) * spec.stageError ≤ 1) (x : Fin (2 ^ m) → ℂ) :
    l2Norm (fun k ↦ perturbedRecfft2 spec x k - exactRecfft2 x k) ≤
      (Real.exp 1 - 1) * spec.stageError * (m : ℝ) * l2Norm (exactRecfft2 x) := by
  set η := spec.stageError; set t := (m : ℝ) * η; have hη : 0 ≤ η := spec.stageError_nonneg
  have hexp1 : (1 + η) ^ m ≤ Real.exp t :=
    (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp η]) m).trans_eq
      (Real.exp_nat_mul η m).symm
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hm) (mul_nonneg (Nat.cast_nonneg m) hη) (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have hpow : (1 + η) ^ m - 1 ≤ (Real.exp 1 - 1) * η * (m : ℝ) := by
    have hc : (Real.exp 1 - 1) * t = (Real.exp 1 - 1) * η * (m : ℝ) := by dsimp only [t]; ring
    linarith
  exact (perturbedRecfft2_l2_error spec x).trans (mul_le_mul_of_nonneg_right hpow (l2Norm_nonneg _))

end Radix2Accuracy

/-! ## Section 3: Twiddle-Factor Recurrences vs Two-Table Factorization -/

section TwiddleRecurrences

/-- Naive multiplicative twiddle recurrence
$\widehat{w}_{k+1} = \widehat{w}_k \widehat{\omega}_k$. -/
def mulTwiddleRec (ωHat : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => mulTwiddleRec ωHat k * ωHat k
@[simp] theorem mulTwiddleRec_zero (ωHat : ℕ → ℂ) : mulTwiddleRec ωHat 0 = 1 := rfl
@[simp] theorem mulTwiddleRec_succ (ωHat : ℕ → ℂ) (k : ℕ) :
    mulTwiddleRec ωHat (k + 1) = mulTwiddleRec ωHat k * ωHat k := rfl

private lemma norm_exp_nat_mul_I (k : ℕ) (θ : ℝ) :
    ‖Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
  rw [show (k : ℂ) * (θ : ℂ) * Complex.I = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Worst-case geometric/linear $O(n)$ error bound for the multiplicative twiddle recurrence:
$|\widehat{w}_k - e^{i k \theta}| \le (1 + \rho)^k - 1$. -/
theorem mulTwiddleRec_error_le (θ ρ : ℝ) (hρ : 0 ≤ ρ) (ωHat : ℕ → ℂ)
    (hω : ∀ k, ‖ωHat k - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ ρ) (k : ℕ) :
    ‖mulTwiddleRec ωHat k - Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ ≤ (1 + ρ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mulTwiddleRec_succ]
    set w := Complex.exp ((θ : ℂ) * Complex.I); set z := Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)
    have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hz_norm : ‖z‖ = 1 := norm_exp_nat_mul_I k θ
    rw [show Complex.exp (((k + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) = z * w by
        dsimp only [z, w]; rw [← Complex.exp_add]; congr 1; push_cast; ring,
      show mulTwiddleRec ωHat k * ωHat k - z * w =
        (mulTwiddleRec ωHat k - z) * (ωHat k - w) + (mulTwiddleRec ωHat k - z) * w +
          z * (ωHat k - w) by ring]
    have hprod := mul_le_mul ih (hω k) (norm_nonneg _) (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
    have hpow : (1 + ρ) ^ (k + 1) - 1 = ((1 + ρ) ^ k - 1) * ρ + ((1 + ρ) ^ k - 1) + ρ := by ring
    have hw_b : ‖ωHat k - w‖ ≤ ρ := hω k
    calc ‖(mulTwiddleRec ωHat k - z) * (ωHat k - w) + (mulTwiddleRec ωHat k - z) * w +
          z * (ωHat k - w)‖
        ≤ ‖(mulTwiddleRec ωHat k - z) * (ωHat k - w)‖ +
            ‖(mulTwiddleRec ωHat k - z) * w‖ + ‖z * (ωHat k - w)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖mulTwiddleRec ωHat k - z‖ * ‖ωHat k - w‖ +
            ‖mulTwiddleRec ωHat k - z‖ + ‖ωHat k - w‖ := by
          simp only [norm_mul, hw_norm, hz_norm, mul_one, one_mul]
      _ ≤ (1 + ρ) ^ (k + 1) - 1 := by linarith

/-- Sharpness and $\Omega(k \varepsilon)$ linear error growth of the multiplicative twiddle
recurrence when $\widehat{\omega}_k = e^{i\theta}(1 + \varepsilon)$ with $\varepsilon \ge 0$. -/
theorem mulTwiddleRec_sharp_lower (θ ε : ℝ) (hε : 0 ≤ ε) (k : ℕ) :
    ‖mulTwiddleRec (fun _ ↦ Complex.exp ((θ : ℂ) * Complex.I) * (1 + (ε : ℂ))) k -
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ = (1 + ε) ^ k - 1 ∧
      (k : ℝ) * ε ≤
        ‖mulTwiddleRec (fun _ ↦ Complex.exp ((θ : ℂ) * Complex.I) * (1 + (ε : ℂ))) k -
          Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ := by
  have hexact : ∀ m : ℕ,
      mulTwiddleRec (fun _ ↦ Complex.exp ((θ : ℂ) * Complex.I) * (1 + (ε : ℂ))) m =
        Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) * (1 + (ε : ℂ)) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      rw [mulTwiddleRec_succ, ihm, ← mul_assoc, mul_right_comm _ ((1 + (ε : ℂ)) ^ m),
        mul_assoc (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)),
        ← Complex.exp_add, ← pow_succ]; congr 2; push_cast; ring
  have heq : ‖mulTwiddleRec (fun _ ↦ Complex.exp ((θ : ℂ) * Complex.I) * (1 + (ε : ℂ))) k -
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ = (1 + ε) ^ k - 1 := by
    rw [hexact k, show Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * (1 + (ε : ℂ)) ^ k -
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * ((((1 + ε) ^ k - 1 : ℝ) : ℂ)) by
        push_cast; ring, norm_mul, norm_exp_nat_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ (by linarith)))]
  have hbern : 1 + (k : ℝ) * ε ≤ (1 + ε) ^ k := one_add_mul_le_pow (by linarith) k
  exact ⟨heq, by linarith⟩

/-- Singleton's stabilized step increment identity:
$e^{i\theta} - 1 = -2 \sin^2(\theta / 2) + i \sin\theta$. -/
theorem singleton_exp_sub_one (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      ((-2 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_self]
    have h2 := Real.cos_two_mul' (θ / 2); have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2; linarith
  · simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero,
      Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, Complex.ofReal_re, add_zero]

/-- Additive twiddle recurrence $w_{j+1} = w_j e^{i\theta} + \delta_j$. -/
noncomputable def addTwiddleRec (θ : ℝ) (δ : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | j + 1 => addTwiddleRec θ δ j * Complex.exp ((θ : ℂ) * Complex.I) + δ j
@[simp] theorem addTwiddleRec_zero (θ : ℝ) (δ : ℕ → ℂ) : addTwiddleRec θ δ 0 = 1 := rfl
@[simp] theorem addTwiddleRec_succ (θ : ℝ) (δ : ℕ → ℂ) (j : ℕ) :
    addTwiddleRec θ δ (j + 1) = addTwiddleRec θ δ j * Complex.exp ((θ : ℂ) * Complex.I) + δ j := rfl

/-- Exact error propagation identity for the additive twiddle recurrence:
$w_k - e^{i k \theta} = \sum_{j=0}^{k-1} e^{i (k - 1 - j)\theta} \delta_j$. -/
theorem addTwiddleRec_error_eq (θ : ℝ) (δ : ℕ → ℂ) (k : ℕ) :
    addTwiddleRec θ δ k - Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range k, Complex.exp (((k - 1 - j : ℕ) : ℂ) * (θ : ℂ) * Complex.I) * δ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [addTwiddleRec_succ, Finset.sum_range_succ,
      show Complex.exp (((k + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring,
      show addTwiddleRec θ δ k * Complex.exp ((θ : ℂ) * Complex.I) + δ k -
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
        (addTwiddleRec θ δ k - Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) *
          Complex.exp ((θ : ℂ) * Complex.I) + δ k by ring, ih, Finset.sum_mul]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, zero_mul, Complex.exp_zero, one_mul]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < k := Finset.mem_range.mp hj
    rw [mul_assoc, mul_comm (δ j), ← mul_assoc, ← Complex.exp_add]
    congr 2; rw [show k - j = (k - 1 - j) + 1 by omega]; push_cast; ring

/-- Deterministic $O(n)$ upper bound for the additive twiddle recurrence:
$|w_k - e^{i k \theta}| \le \sum_{j=0}^{k-1} |\delta_j|$. -/
theorem addTwiddleRec_error_le (θ : ℝ) (δ : ℕ → ℂ) (k : ℕ) :
    ‖addTwiddleRec θ δ k - Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
      ∑ j ∈ Finset.range k, ‖δ j‖ := by
  rw [addTwiddleRec_error_eq]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
    rw [norm_mul, norm_exp_nat_mul_I (k - 1 - j) θ, one_mul])

/-- Pythagorean norm-squared identity for pairwise orthogonal complex increments. -/
theorem norm_sum_sq_of_pairwise_re_conj_mul_eq_zero {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (starRingEnd ℂ (w i) * w j).re = 0) :
    ‖∑ j ∈ s, w j‖ ^ 2 = ∑ j ∈ s, ‖w j‖ ^ 2 := by
  classical
  have hns : ∀ z : ℂ, ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := fun z ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hns, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.add_sum_erase s _ hi, Complex.add_re, ← hns, Complex.re_sum,
    Finset.sum_eq_zero fun j hj ↦ horth i hi j (Finset.mem_erase.mp hj).2
      (Finset.mem_erase.mp hj).1.symm, add_zero]

/-- Uncorrelated $O(\sqrt{n})$ RMS error identity for Singleton's additive twiddle recurrence:
$|w_k - e^{i k \theta}|^2 = \sum_{j=0}^{k-1} |\delta_j|^2$. -/
theorem addTwiddleRec_uncorrelated_normSq (θ : ℝ) (δ : ℕ → ℂ) (k : ℕ)
    (horth : ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range k, i ≠ j →
      (starRingEnd ℂ (Complex.exp (((k - 1 - i : ℕ) : ℂ) * (θ : ℂ) * Complex.I) * δ i) *
        (Complex.exp (((k - 1 - j : ℕ) : ℂ) * (θ : ℂ) * Complex.I) * δ j)).re = 0) :
    ‖addTwiddleRec θ δ k - Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2 =
      ∑ j ∈ Finset.range k, ‖δ j‖ ^ 2 := by
  rw [addTwiddleRec_error_eq, norm_sum_sq_of_pairwise_re_conj_mul_eq_zero _ _ horth]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, norm_exp_nat_mul_I (k - 1 - j) θ, one_mul]

/-- Two-table twiddle lookup
$\widehat{\omega}_n^k = \mathrm{flMul}(T_{\mathrm{hi}}(\lfloor k / B \rfloor),
T_{\mathrm{lo}}(k \bmod B))$. -/
def twoTableTwiddle (T_hi T_lo : ℕ → ℂ) (flMul : ℂ → ℂ → ℂ) (B k : ℕ) : ℂ :=
  flMul (T_hi (k / B)) (T_lo (k % B))
theorem twoTableTwiddle_def (T_hi T_lo : ℕ → ℂ) (flMul : ℂ → ℂ → ℂ) (B k : ℕ) :
    twoTableTwiddle T_hi T_lo flMul B k = flMul (T_hi (k / B)) (T_lo (k % B)) := rfl

/-- Uniform $O(u)$ error bound for two-table twiddle factorization across all $k < n$:
$|\widehat{\omega}_n^k - \omega_n^k| \le (1 + \eta_M)(1 + \tau)^2 - 1$. -/
theorem twoTableTwiddle_error_le {n B : ℕ} (hB : 0 < B) {τ ηM : ℝ} (hτ : 0 ≤ τ) (hηM : 0 ≤ ηM)
    (T_hi T_lo : ℕ → ℂ) (flMul : ℂ → ℂ → ℂ)
    (hlo : ∀ r < B, ‖T_lo r - FastFourier.omega n ^ r‖ ≤ τ)
    (hhi : ∀ q < (n + B - 1) / B, ‖T_hi q - FastFourier.omega n ^ (q * B)‖ ≤ τ)
    (hmul : ∀ a b, ‖flMul a b - a * b‖ ≤ ηM * ‖a‖ * ‖b‖) {k : ℕ} (hk : k < n) :
    ‖twoTableTwiddle T_hi T_lo flMul B k - FastFourier.omega n ^ k‖ ≤
      (1 + ηM) * (1 + τ) ^ 2 - 1 := by
  rw [twoTableTwiddle_def]
  have hq : k / B < (n + B - 1) / B := by
    rw [Nat.lt_div_iff_mul_lt (by omega)]; have := Nat.div_mul_le_self k B; omega
  have hr : k % B < B := Nat.mod_lt k hB
  set a := T_hi (k / B); set b := T_lo (k % B)
  set a₀ := FastFourier.omega n ^ ((k / B) * B); set b₀ := FastFourier.omega n ^ (k % B)
  have ha₀ : ‖a₀‖ = 1 := by simp [a₀]
  have hb₀ : ‖b₀‖ = 1 := by simp [b₀]
  have ha : ‖a‖ ≤ 1 + τ := by
    have ht := norm_add_le a₀ (a - a₀); rw [add_sub_cancel, ha₀] at ht; linarith [hhi _ hq]
  have hb : ‖b‖ ≤ 1 + τ := by
    have ht := norm_add_le b₀ (b - b₀); rw [add_sub_cancel, hb₀] at ht; linarith [hlo _ hr]
  rw [show FastFourier.omega n ^ k = a₀ * b₀ by
      dsimp only [a₀, b₀]; rw [← pow_add, mul_comm (k / B) B, Nat.div_add_mod],
    show flMul a b - a₀ * b₀ =
      (flMul a b - a * b) + (a - a₀) * (b - b₀) + (a - a₀) * b₀ + a₀ * (b - b₀) by ring]
  have hm1 : ‖flMul a b - a * b‖ ≤ ηM * (1 + τ) ^ 2 := by
    nlinarith [hmul a b, mul_nonneg hηM (norm_nonneg a), mul_nonneg hηM (by linarith : 0 ≤ 1 + τ)]
  have hm2 : ‖a - a₀‖ * ‖b - b₀‖ ≤ τ ^ 2 := by
    nlinarith [hhi _ hq, hlo _ hr, norm_nonneg (a - a₀), norm_nonneg (b - b₀)]
  calc ‖(flMul a b - a * b) + (a - a₀) * (b - b₀) + (a - a₀) * b₀ + a₀ * (b - b₀)‖
      ≤ ‖flMul a b - a * b‖ + ‖(a - a₀) * (b - b₀)‖ + ‖(a - a₀) * b₀‖ + ‖a₀ * (b - b₀)‖ :=
        (norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ (1 + ηM) * (1 + τ) ^ 2 - 1 := by
        simp only [norm_mul, ha₀, hb₀, mul_one, one_mul]
        linarith [hhi _ hq, hlo _ hr,
          show (1 + ηM) * (1 + τ) ^ 2 - 1 = ηM * (1 + τ) ^ 2 + τ ^ 2 + τ + τ by ring]

/-- Total storage size of the two-table twiddle representation for block size
$B = \lceil \sqrt{n} \rceil$: $B + \lceil n / B \rceil \le 2 \lceil \sqrt{n} \rceil$. -/
theorem twoTableTwiddle_size_bound {n : ℕ} (hn : 1 ≤ n) :
    let B := Nat.ceil (Real.sqrt n)
    B + (n + B - 1) / B ≤ 2 * Nat.ceil (Real.sqrt n) := by
  intro B; have hB_pos : 0 < B := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn))
  have hn_le : n ≤ B * B := Nat.cast_le.mp (((Real.sq_sqrt (by positivity)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) 2)).trans_eq (by push_cast; ring))
  have hquot : (n + B - 1) / B ≤ B := by rw [Nat.div_le_iff_le_mul_add_pred hB_pos]; omega
  omega

end TwiddleRecurrences

/-! ## Section 4: Ergun's Self-Test Uniqueness Characterization -/

section ErgunSelfTest

/-- Ergun's linearity + cyclic-shift uniqueness theorem for the DFT: any $\mathbb{C}$-linear
operator
$T \colon (\mathbb{Z}/N\mathbb{Z} \to \mathbb{C}) \to (\mathbb{Z}/N\mathbb{Z} \to \mathbb{C})$
that maps $\delta_0$ to the constant-$1$ vector and intertwines unit cyclic translation with unit
frequency modulation equals `ZMod.dft`. -/
theorem ergun_dft_uniqueness {N : ℕ} [NeZero N]
    (T : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ)) (h0 : T (Pi.single 0 1) = fun _ ↦ 1)
    (hshift : ∀ f : ZMod N → ℂ, T (ZMod.cyclicTranslate 1 f) = ZMod.freqModulate (-1) (T f))
    (f : ZMod N → ℂ) (k : ZMod N) : T f k = ZMod.dft f k := by
  have hnat : ∀ m : ℕ, T (ZMod.cyclicTranslate (m : ZMod N) (Pi.single 0 1)) =
      fun freq ↦ ZMod.stdAddChar (-((m : ZMod N) * freq)) := by
    intro m; induction m with
    | zero => simp [h0]
    | succ m ihm =>
      rw [show ((m + 1 : ℕ) : ZMod N) = 1 + (m : ZMod N) by push_cast; ring,
        ZMod.cyclicTranslate_add, hshift, ihm]
      ext freq; rw [ZMod.freqModulate_apply, smul_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
  have hbasis : ∀ j : ZMod N, T (Pi.single j 1) = ZMod.dft (Pi.single j (1 : ℂ)) := by
    intro j
    have htrans : ZMod.cyclicTranslate j (Pi.single 0 (1 : ℂ)) = Pi.single j 1 := by
      ext x; rw [ZMod.cyclicTranslate_apply]
      by_cases hx : x = j; · subst hx; simp
      · simp [hx, sub_ne_zero.mpr hx]
    ext freq
    rw [ZMod.dft_delta, ← htrans, ← ZMod.natCast_zmod_val j, hnat j.val, ZMod.natCast_zmod_val j]
  have hf : f = ∑ j : ZMod N, f j • Pi.single j (1 : ℂ) := by ext x; simp [Pi.single_apply]
  rw [hf, map_sum]
  simp only [map_smul, hbasis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ZMod.dft_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end ErgunSelfTest

/-! ## Section 5: Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete floating-point perturbation model with unit roundoff $u = 10^{-6}$ on all
elementary complex additions, subtractions, and multiplications. -/
noncomputable def witnessUnitRoundoffSpec : PerturbedRadix2Spec where
  ηA := (1 / 1000000 : ℝ)
  ηM := (1 / 1000000 : ℝ)
  μ := (1 / 1000000 : ℝ)
  hηA := by norm_num
  hηM := by norm_num
  hμ := by norm_num
  flAdd w z := (1 + ((1 / 1000000 : ℝ) : ℂ)) * (w + z)
  flSub w z := (1 + ((1 / 1000000 : ℝ) : ℂ)) * (w - z)
  flMul w z := (1 + ((1 / 1000000 : ℝ) : ℂ)) * (w * z)
  hflAdd w z := by
    rw [show (1 + ((1 / 1000000 : ℝ) : ℂ)) * (w + z) - (w + z) =
        ((1 / 1000000 : ℝ) : ℂ) * (w + z) by ring, norm_mul]; simp
  hflSub w z := by
    rw [show (1 + ((1 / 1000000 : ℝ) : ℂ)) * (w - z) - (w - z) =
        ((1 / 1000000 : ℝ) : ℂ) * (w - z) by ring, norm_mul]; simp
  hflMul w z := by
    rw [show (1 + ((1 / 1000000 : ℝ) : ℂ)) * (w * z) - w * z =
        ((1 / 1000000 : ℝ) : ℂ) * (w * z) by ring, norm_mul, norm_mul]; simp [mul_assoc]
  twiddleHat h k := FastFourier.omega (2 * h) ^ k
  htwiddle h k := by simp

/-- Non-vacuity witness at $n = 2^{10} = 1024$: `witnessUnitRoundoffSpec` satisfies the small-error
regime $10\,\eta \le 1$ and achieves the logarithmic forward error bound. -/
theorem witness_radix2_stability_m10 (x : Fin (2 ^ 10) → ℂ) :
    (10 : ℝ) * witnessUnitRoundoffSpec.stageError ≤ 1 ∧
      l2Norm (fun k ↦ perturbedRecfft2 witnessUnitRoundoffSpec x k - exactRecfft2 x k) ≤
        (Real.exp 1 - 1) * witnessUnitRoundoffSpec.stageError * 10 *
          l2Norm (exactRecfft2 x) := by
  have hm : (10 : ℝ) * witnessUnitRoundoffSpec.stageError ≤ 1 := by
    dsimp only [PerturbedRadix2Spec.stageError, witnessUnitRoundoffSpec]; norm_num
  exact ⟨hm, by simpa using perturbedRecfft2_l2_error_log witnessUnitRoundoffSpec (m := 10) hm x⟩

/-- Non-vacuity witness at $n = 16$: block size $B = \lceil \sqrt{16} \rceil = 4$ gives
$4 + 4 \le 8$ table entries and reproduces every $\omega_{16}^k$ ($k < 16$) exactly. -/
theorem witness_twoTableTwiddle_n16 :
    Nat.ceil (Real.sqrt (16 : ℕ)) = 4 ∧ 4 + (16 + 4 - 1) / 4 ≤ 2 * 4 ∧
      ∀ k < 16, twoTableTwiddle (fun q ↦ FastFourier.omega 16 ^ (q * 4))
        (fun r ↦ FastFourier.omega 16 ^ r) (· * ·) 4 k = FastFourier.omega 16 ^ k := by
  refine ⟨?_, by norm_num, fun k _ ↦ ?_⟩
  · rw [show ((16 : ℕ) : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [twoTableTwiddle_def, ← pow_add, mul_comm (k / 4) 4, Nat.div_add_mod]

end Witnesses

end Papers.arxiv_2602_23525.Accuracy
