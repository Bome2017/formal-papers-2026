module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kochrekar, A. S. Garge, "Matrices
   over non-commutative rings as sums of fifth and seventh powers", arXiv:2609.14064,
   https://arxiv.org/abs/2609.14064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14064.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Complex.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Katre–Wadikar Trace Theorem for Matrix Sums of Powers

Formalization of the Katre–Wadikar trace theorem (`[KW, Theorem 3.2]`, cited in
`waring-noncomm-final.tex`, lines 83–86): for any ring `R` and integers `n, k ≥ 2`,
an `n × n` matrix `A` over `R` is a sum of `k`-th powers of matrices in `M_n(R)` if and only if
`A.trace` belongs to `tracePowerSubmonoid R n k`.

The proof establishes that `-E₁₁` in `M₂(ℤ)` is a sum of `k`-th powers for all `k ≥ 2` (via
direct decompositions for odd `k`, `k = 2`, and `k = 4`, and an angular estimate on `(k + 3i)^k`
for even `k ≥ 6`), pushes this to `M₂(R)`, derives `E₁₂(x)` and `E₁₁(x) - E₂₂(x)`, and embeds
`M₂(R)` into `M_n(R)` via `embedPair` to represent every trace-zero matrix as a sum of `k`-th
powers.

## Main declarations
* `neg_e11_isSumOfPowers_int` — `-E₁₁` in `M₂(ℤ)` is a sum of `k`-th powers for all `k ≥ 2`.
* `single_zero_one_isSumOfPowers` — `E₁₂(x)` in `M₂(R)` is a sum of `k`-th powers for `k ≥ 2`.
* `diag_sub_isSumOfPowers` — `E₁₁(x) - E₂₂(x)` in `M₂(R)` is a sum of `k`-th powers for `k ≥ 2`.
* `isSumOfPowers_of_trace_eq_zero` — every trace-zero matrix in `M_n(R)` (`n, k ≥ 2`) is a sum of
  `k`-th powers.
* `thm_t2` — `[KW, Theorem 3.2]`:
  `IsSumOfPowers k A ↔ A.trace ∈ tracePowerSubmonoid R n k`.

## Source correspondence
* `waring-noncomm-final.tex` Theorem `\label{t2}` (lines 83–86).
-/

namespace Papers.arxiv_2609_14064

open scoped Matrix

public section

private theorem pow_eq_self_of_sq_eq_self {A : Type*} [Monoid A] {x : A}
    (hx : x * x = x) : ∀ {k : ℕ}, 1 ≤ k → x ^ k = x := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simp
      | succ k => rw [pow_succ, ih (by omega), hx]

private theorem isSumOfPowers_sum {A : Type*} [Semiring A] {ι : Type*} (s : Finset ι)
    {k : ℕ} (g : ι → A) (hg : ∀ i ∈ s, IsSumOfPowers k (g i)) :
    IsSumOfPowers k (∑ i ∈ s, g i) := by
  rw [isSumOfPowers_def]
  exact (sumOfPowersSubmonoid A k).sum_mem fun i hi ↦ (isSumOfPowers_def k (g i)).mp (hg i hi)

private theorem single_diag_sq {R : Type*} [Ring R] {n : ℕ} (i : Fin n) :
    Matrix.single i i (1 : R) * Matrix.single i i (1 : R) = Matrix.single i i 1 := by
  rw [Matrix.single_mul_single_same, mul_one]

private def rotMat (a b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![ ![a, b], ![-b, a] ]

private theorem rotMat_mul (a₁ b₁ a₂ b₂ : ℤ) :
    rotMat a₁ b₁ * rotMat a₂ b₂ = rotMat (a₁ * a₂ - b₁ * b₂) (a₁ * b₂ + b₁ * a₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem rotMat_transpose (a b : ℤ) : (rotMat a b)ᵀ = rotMat a (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

private theorem rotMat_pow_eq (a b : ℤ) : ∀ m : ℕ,
    ∃ c d : ℤ, (rotMat a b) ^ m = rotMat c d ∧
      (c : ℝ) = (((a : ℂ) + (b : ℂ) * Complex.I) ^ m).re ∧
      (d : ℝ) = (((a : ℂ) + (b : ℂ) * Complex.I) ^ m).im
  | 0 => ⟨1, 0, by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rotMat], by simp, by simp⟩
  | m + 1 => by
      rcases rotMat_pow_eq a b m with ⟨c, d, hpow, hre, him⟩
      refine ⟨c * a - d * b, c * b + d * a, ?_, ?_, ?_⟩
      · rw [pow_succ, hpow, rotMat_mul]
      · rw [pow_succ, Complex.mul_re]
        simp [← hre, ← him]
      · rw [pow_succ, Complex.mul_im]
        simp [← hre, ← him]

private theorem sub_cube_div_three_lt_arctan {x : ℝ} (hx : 0 < x) :
    x - x ^ 3 / 3 < Real.arctan x := by
  let f : ℝ → ℝ := fun t ↦ Real.arctan t - (t - t ^ 3 / 3)
  have hf : ∀ t : ℝ, HasDerivAt f (t ^ 4 / (1 + t ^ 2)) t := by
    intro t
    have hd : HasDerivAt f (1 / (1 + t ^ 2) - (1 - 3 * t ^ 2 / 3)) t :=
      (Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3))
    have h1 : 1 + t ^ 2 ≠ 0 := by positivity
    have heq : 1 / (1 + t ^ 2) - (1 - 3 * t ^ 2 / 3) = t ^ 4 / (1 + t ^ 2) := by
      field_simp
      ring
    rwa [heq] at hd
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt).continuousOn
  have hf_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv f t := by
    rw [interior_Ici]
    intro t ht
    rw [(hf t).deriv]
    have ht_pos : 0 < t := ht
    positivity
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) hf_cont hf_deriv
  have h0lt : f 0 < f x := hmono (le_refl (0 : ℝ)) (le_of_lt hx) hx
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0lt
  dsimp only [f] at h0lt
  linarith

private theorem complex_re_pow_neg_of_ge_six {k : ℕ} (hk : 6 ≤ k) :
    (((k : ℂ) + 3 * Complex.I) ^ k).re < 0 := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ge : (6 : ℝ) ≤ k := by exact_mod_cast hk
  let r : ℝ := Real.sqrt ((k : ℝ) ^ 2 + 9)
  let θ : ℝ := Real.arctan (3 / (k : ℝ))
  have hr_pos : 0 < r := by positivity
  have hsq : Real.sqrt (1 + (3 / (k : ℝ)) ^ 2) = r / (k : ℝ) := by
    have h1 : 1 + (3 / (k : ℝ)) ^ 2 = ((k : ℝ) ^ 2 + 9) / (k : ℝ) ^ 2 := by
      field_simp
      norm_num
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hk_pos)]
  have hcos : Real.cos θ = (k : ℝ) / r := by
    rw [show θ = Real.arctan (3 / (k : ℝ)) from rfl, Real.cos_arctan, hsq, one_div_div]
  have hsin : Real.sin θ = 3 / r := by
    rw [show θ = Real.arctan (3 / (k : ℝ)) from rfl, Real.sin_arctan, hsq, div_div_div_cancel_right₀
      (ne_of_gt hk_pos)]
  have hz : (k : ℂ) + 3 * Complex.I = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, hcos]
      field_simp
    · simp [Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, hsin]
      field_simp
  have hpow : ((k : ℂ) + 3 * Complex.I) ^ k =
      ((r ^ k : ℝ) : ℂ) * Complex.exp (((((k : ℝ) * θ : ℝ)) : ℂ) * Complex.I) := by
    rw [hz, mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
    congr 2
    push_cast
    ring
  have hre : (((k : ℂ) + 3 * Complex.I) ^ k).re = r ^ k * Real.cos ((k : ℝ) * θ) := by
    rw [hpow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hθ_upper : (k : ℝ) * θ < Real.pi + Real.pi / 2 := by
    have h1 : θ < 3 / (k : ℝ) := Real.arctan_lt_self (by positivity)
    have h2 : (k : ℝ) * θ < 3 := by
      calc (k : ℝ) * θ < (k : ℝ) * (3 / (k : ℝ)) := mul_lt_mul_of_pos_left h1 hk_pos
        _ = 3 := by field_simp
    linarith [Real.pi_gt_three]
  have hθ_lower : Real.pi / 2 < (k : ℝ) * θ := by
    have h1 : 3 / (k : ℝ) - (3 / (k : ℝ)) ^ 3 / 3 < θ :=
      sub_cube_div_three_lt_arctan (by positivity)
    have h2 : 3 - 9 / (k : ℝ) ^ 2 < (k : ℝ) * θ := by
      calc 3 - 9 / (k : ℝ) ^ 2
          = (k : ℝ) * (3 / (k : ℝ) - (3 / (k : ℝ)) ^ 3 / 3) := by field_simp; ring
        _ < (k : ℝ) * θ := mul_lt_mul_of_pos_left h1 hk_pos
    have h3 : (36 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have h4 : 9 / (k : ℝ) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith [Real.pi_lt_four]
  have hcos_neg : Real.cos ((k : ℝ) * θ) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hθ_lower hθ_upper
  rw [hre]
  exact mul_neg_of_pos_of_neg (pow_pos hr_pos k) hcos_neg

/-- `-E₁₁` in `M₂(ℤ)` is a sum of `k`-th powers for every `k ≥ 2`. -/
theorem neg_e11_isSumOfPowers_int (k : ℕ) (hk : 2 ≤ k) :
    IsSumOfPowers k (-Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)) := by
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · by_cases hk2 : k = 2
    · subst hk2
      let X : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![ ![0, 1], ![-1, 0] ]
      have heq : X ^ 2 + (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℤ)) ^ 2 =
          -Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [X, pow_two]
      rw [← heq]
      exact (pow_isSumOfPowers 2 X).add (pow_isSumOfPowers 2 _)
    · by_cases hk4 : k = 4
      · subst hk4
        let X : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![ ![1, 1], ![-1, 0] ]
        have heq : X ^ 4 + (Xᵀ) ^ 4 + (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)) ^ 4 =
            -Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) := by
          have hpow4 : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, M ^ 4 = (M * M) * (M * M) := by
            intro M
            rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [X, hpow4, Matrix.mul_apply, Fin.sum_univ_two]
        rw [← heq]
        exact ((pow_isSumOfPowers 4 X).add (pow_isSumOfPowers 4 Xᵀ)).add
          (pow_isSumOfPowers 4 _)
      · have hk6 : 6 ≤ k := by
          rcases hk_even with ⟨m, rfl⟩
          omega
        rcases rotMat_pow_eq (k : ℤ) 3 k with ⟨c, d, hpow, hre, _⟩
        have hc_real : (c : ℝ) < 0 := by
          rw [hre]
          simpa using complex_re_pow_neg_of_ge_six hk6
        have hc_neg : c < 0 := by exact_mod_cast hc_real
        let m₁ : ℕ := (-2 * c - 1).toNat
        let m₂ : ℕ := (-2 * c).toNat
        have hm₁ : (m₁ : ℤ) = -2 * c - 1 := Int.toNat_of_nonneg (by omega)
        have hm₂ : (m₂ : ℤ) = -2 * c := Int.toNat_of_nonneg (by omega)
        have hpow0 : (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)) ^ k =
            Matrix.single 0 0 1 := pow_eq_self_of_sq_eq_self (single_diag_sq 0) (by omega)
        have hpow1 : (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℤ)) ^ k =
            Matrix.single 1 1 1 := pow_eq_self_of_sq_eq_self (single_diag_sq 1) (by omega)
        have htr_pow : ((rotMat (k : ℤ) 3)ᵀ) ^ k = (rotMat c d)ᵀ := by
          rw [← Matrix.transpose_pow, hpow]
        have heq : (rotMat (k : ℤ) 3) ^ k + ((rotMat (k : ℤ) 3)ᵀ) ^ k +
            m₁ • (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)) ^ k +
            m₂ • (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℤ)) ^ k =
            -Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) := by
          rw [hpow, htr_pow, hpow0, hpow1, rotMat_transpose]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [rotMat, hm₁, hm₂] <;> ring
        rw [← heq]
        exact (((pow_isSumOfPowers k (rotMat (k : ℤ) 3)).add
          (pow_isSumOfPowers k (rotMat (k : ℤ) 3)ᵀ)).add
          ((pow_isSumOfPowers k _).nsmul m₁)).add
          ((pow_isSumOfPowers k _).nsmul m₂)
  · have hneg : (-1 : Matrix (Fin 2) (Fin 2) ℤ) ^ k = -1 := hk_odd.neg_one_pow
    have hpow1 : (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℤ)) ^ k =
        Matrix.single 1 1 1 := pow_eq_self_of_sq_eq_self (single_diag_sq 1) (by omega)
    have heq : (-1 : Matrix (Fin 2) (Fin 2) ℤ) ^ k +
        (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℤ)) ^ k =
        -Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) := by
      rw [hneg, hpow1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [← heq]
    exact (pow_isSumOfPowers k (-1)).add (pow_isSumOfPowers k _)

private theorem neg_e11_isSumOfPowers {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    IsSumOfPowers k (-Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : R)) := by
  let f : Matrix (Fin 2) (Fin 2) ℤ →ₙ+* Matrix (Fin 2) (Fin 2) R :=
    (RingHom.mapMatrix (Int.castRingHom R)).toNonUnitalRingHom
  have hmap : f (-Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)) =
      -Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : R) := by
    rw [map_neg]
    congr 1
    ext i j
    change (Int.castRingHom R) (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) i j) = _
    simp [Matrix.single_apply]
  rw [← hmap]
  exact (neg_e11_isSumOfPowers_int k hk).map f (by omega)

/-- Every elementary upper-triangular matrix `E₁₂(x)` in `M₂(R)` is a sum of `k`-th powers for
`k ≥ 2`. -/
theorem single_zero_one_isSumOfPowers {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) (x : R) :
    IsSumOfPowers k (Matrix.single (0 : Fin 2) (1 : Fin 2) x) := by
  let A : Matrix (Fin 2) (Fin 2) R := Matrix.of ![ ![1, x], ![0, 0] ]
  have hsq : A * A = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hpow : A ^ k = A := pow_eq_self_of_sq_eq_self hsq (by omega)
  have heq : A ^ k + (-Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : R)) =
      Matrix.single (0 : Fin 2) (1 : Fin 2) x := by
    rw [hpow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  rw [← heq]
  exact (pow_isSumOfPowers k A).add (neg_e11_isSumOfPowers hk)

private def swapUnit (R : Type*) [Ring R] : (Matrix (Fin 2) (Fin 2) R)ˣ :=
  let J : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hJ : J * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  ⟨J, J, hJ, hJ⟩

private theorem neg_e22_isSumOfPowers {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    IsSumOfPowers k (-Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : R)) := by
  let J := swapUnit R
  have hconj : (J : Matrix (Fin 2) (Fin 2) R) *
      (-Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : R)) * (J⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) =
      -Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : R) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, swapUnit, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← hconj]
  exact (neg_e11_isSumOfPowers hk).conj

private theorem single_one_zero_isSumOfPowers {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k)
    (x : R) : IsSumOfPowers k (Matrix.single (1 : Fin 2) (0 : Fin 2) x) := by
  let J := swapUnit R
  have hconj : (J : Matrix (Fin 2) (Fin 2) R) *
      Matrix.single (0 : Fin 2) (1 : Fin 2) x * (J⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) =
      Matrix.single (1 : Fin 2) (0 : Fin 2) x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, swapUnit, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← hconj]
  exact (single_zero_one_isSumOfPowers hk x).conj

/-- Every traceless diagonal matrix `E₁₁(x) - E₂₂(x)` in `M₂(R)` is a sum of `k`-th powers for
`k ≥ 2`. -/
theorem diag_sub_isSumOfPowers {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) (x : R) :
    IsSumOfPowers k
      (Matrix.single (0 : Fin 2) (0 : Fin 2) x + Matrix.single (1 : Fin 2) (1 : Fin 2) (-x)) := by
  let P : Matrix (Fin 2) (Fin 2) R := Matrix.of ![ ![x, x], ![1 - x, 1 - x] ]
  have hsq : P * P = P := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change x * x + x * (1 - x) = x; rw [← mul_add, add_sub_cancel, mul_one]
    · change x * x + x * (1 - x) = x; rw [← mul_add, add_sub_cancel, mul_one]
    · change (1 - x) * x + (1 - x) * (1 - x) = 1 - x; rw [← mul_add, add_sub_cancel, mul_one]
    · change (1 - x) * x + (1 - x) * (1 - x) = 1 - x; rw [← mul_add, add_sub_cancel, mul_one]
  have hpow : P ^ k = P := pow_eq_self_of_sq_eq_self hsq (by omega)
  have heq : P ^ k + Matrix.single (0 : Fin 2) (1 : Fin 2) (-x) +
      Matrix.single (1 : Fin 2) (0 : Fin 2) (x - 1) +
      (-Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : R)) =
      Matrix.single (0 : Fin 2) (0 : Fin 2) x + Matrix.single (1 : Fin 2) (1 : Fin 2) (-x) := by
    rw [hpow]
    ext i j
    (fin_cases i <;> fin_cases j <;> simp [P])
    abel
  rw [← heq]
  exact (((pow_isSumOfPowers k P).add (single_zero_one_isSumOfPowers hk (-x))).add
    (single_one_zero_isSumOfPowers hk (x - 1))).add (neg_e22_isSumOfPowers hk)

private theorem matrix_eq_diag_add_offdiag {R : Type*} [Ring R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) :
    B = (∑ i : Fin n, Matrix.single i i (B i i)) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Matrix.single i j (B i j) := by
  have hdecomp : B = ∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (B i j) := by
    ext a b
    simp only [Matrix.sum_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb
        simp [hjb]
      · simp
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hia]
    · simp
  conv_lhs => rw [hdecomp]
  have hsplit : ∀ i : Fin n, (∑ j : Fin n, Matrix.single i j (B i j)) =
      Matrix.single i i (B i i) + ∑ j ∈ Finset.univ.erase i, Matrix.single i j (B i j) := by
    intro i
    exact (Finset.add_sum_erase Finset.univ (fun j ↦ Matrix.single i j (B i j))
      (Finset.mem_univ i)).symm
  simp_rw [hsplit, Finset.sum_add_distrib]

private theorem sum_single_same {R : Type*} [Ring R] {ι : Type*} {n : ℕ} (s : Finset ι)
    (i₀ : Fin n) (f : ι → R) :
    (∑ i ∈ s, Matrix.single i₀ i₀ (f i)) = Matrix.single i₀ i₀ (∑ i ∈ s, f i) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.single_apply]
  split_ifs with h
  · rfl
  · simp

private theorem diag_eq_sum_diag_sub {R : Type*} [Ring R] {n : ℕ} (i₀ : Fin n)
    {B : Matrix (Fin n) (Fin n) R} (htr : B.trace = 0) :
    (∑ i : Fin n, Matrix.single i i (B i i)) =
      ∑ i ∈ Finset.univ.erase i₀,
        (Matrix.single i i (B i i) + Matrix.single i₀ i₀ (-B i i)) := by
  rw [Finset.sum_add_distrib, sum_single_same]
  have htr_sum : (∑ i ∈ Finset.univ.erase i₀, B i i) + B i₀ i₀ = 0 := by
    rw [add_comm, Finset.add_sum_erase Finset.univ (fun i ↦ B i i) (Finset.mem_univ i₀)]
    simpa [Matrix.trace, Matrix.diag_apply] using htr
  have hneg : (∑ i ∈ Finset.univ.erase i₀, (-B i i)) = B i₀ i₀ := by
    rw [Finset.sum_neg_distrib]
    exact neg_eq_of_add_eq_zero_right htr_sum
  rw [hneg, add_comm,
    Finset.add_sum_erase Finset.univ (fun i ↦ Matrix.single i i (B i i)) (Finset.mem_univ i₀)]

/-- Any trace-zero matrix in `M_n(R)` for `n, k ≥ 2` is a sum of `k`-th powers. -/
theorem isSumOfPowers_of_trace_eq_zero {R : Type*} [Ring R] {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {B : Matrix (Fin n) (Fin n) R} (htr : B.trace = 0) : IsSumOfPowers k B := by
  let i₀ : Fin n := ⟨0, by omega⟩
  rw [matrix_eq_diag_add_offdiag B, diag_eq_sum_diag_sub i₀ htr]
  refine IsSumOfPowers.add ?_ ?_
  · refine isSumOfPowers_sum (Finset.univ.erase i₀) _ fun i hi ↦ ?_
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    rw [← embedPair_diag_sub i i₀ hne (B i i)]
    exact (diag_sub_isSumOfPowers hk (B i i)).map (embedPair i i₀ hne) (by omega)
  · refine isSumOfPowers_sum Finset.univ _ fun i _ ↦ ?_
    refine isSumOfPowers_sum (Finset.univ.erase i) _ fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [← embedPair_single_zero_one i j hne (B i j)]
    exact (single_zero_one_isSumOfPowers hk (B i j)).map (embedPair i j hne) (by omega)

/-- `[KW, Theorem 3.2]`: for any ring `R` and `n, k ≥ 2`, a matrix `A : M_n(R)` is a
sum of `k`-th powers if and only if `A.trace ∈ tracePowerSubmonoid R n k`. -/
theorem thm_t2 {R : Type*} [Ring R] {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (A : Matrix (Fin n) (Fin n) R) :
    IsSumOfPowers k A ↔ A.trace ∈ tracePowerSubmonoid R n k := by
  constructor
  · intro hA
    exact trace_mem_tracePowerSubmonoid_of_isSumOfPowers hA
  · intro htr
    rcases (mem_tracePowerSubmonoid_iff_exists_sum (by omega : k ≠ 0)).mp htr with
      ⟨m, f, _, hsum⟩
    let S : Matrix (Fin n) (Fin n) R := ∑ i : Fin m, (f i) ^ k
    have hS : IsSumOfPowers k S :=
      isSumOfPowers_sum Finset.univ (fun i ↦ (f i) ^ k) fun i _ ↦ pow_isSumOfPowers k (f i)
    have hB_tr : (A - S).trace = 0 := by
      rw [Matrix.trace_sub, hsum, show S.trace = ∑ i : Fin m, ((f i) ^ k).trace from
        Matrix.trace_sum Finset.univ fun i ↦ (f i) ^ k, sub_self]
    have hB : IsSumOfPowers k (A - S) := isSumOfPowers_of_trace_eq_zero hn hk hB_tr
    rw [← sub_add_cancel A S]
    exact hB.add hS

end

end Papers.arxiv_2609_14064
