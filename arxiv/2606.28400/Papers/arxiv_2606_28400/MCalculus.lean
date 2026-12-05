module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artatrana Suna, Prasanta Kumar Ray, "On
   Apostol-Type Mersenne-Bernoulli and Mersenne-Euler Polynomials", arXiv:2606.28400 (v1),
   https://arxiv.org/abs/2606.28400, DOI: https://doi.org/10.1051/ita/2026017. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Mersenne $M$-Calculus Preliminaries

Algebraic and formal power series foundations for the $M$-calculus based on Mersenne numbers
$M_n = 2^n - 1$, $M$-factorials $M_n! = [n]_2!$, $M$-binomial coefficients $\binom{n}{k}_M =
\binom{n}{k}_2$, umbral $M$-binomial addition $(x +_M y)^n$, the $M$-exponential formal power
series $e_M^{xt}$, the $M$-derivative operator $\mathcal{D}^x$, and the polynomial $M$-integral
$\int_a^b P(x)\,d_M x$.

## Main declarations

- `Papers.arxiv_2606_28400.mersenneAddPow`: umbral $M$-binomial addition power $(x +_M y)^n$.
- `Papers.arxiv_2606_28400.mersenneAddEval`: umbral evaluation $P(x +_M y)$ of a polynomial.
- `Papers.arxiv_2606_28400.mersenneExp`: formal power series $M$-exponential $e_M^{xt}$.
- `Papers.arxiv_2606_28400.mersenneDerivPS`: formal power series $M$-derivative $\mathcal{D}_M$.
- `Papers.arxiv_2606_28400.mersenneDerivPoly`: algebraic $M$-derivative on polynomials $K[X]$.
- `Papers.arxiv_2606_28400.mersenneAntiderivPoly`: canonical $M$-antiderivative on $K[X]$.
- `Papers.arxiv_2606_28400.mersenneIntegralPoly`: polynomial $M$-integral $\int_a^b P(x)\,d_M x$.

## Source correspondence

- `main.tex` (`arXiv:2606.28400v1`), Section 2 (lines 88–156):
  Definitions of $M$-factorial, $M$-binomial coefficients, $M$-exponential function, $M$-derivative,
  and $M$-integral, together with the $M$-product rule and integration-by-parts identities.
-/

@[expose] public section

namespace Papers.arxiv_2606_28400

open Finset Polynomial PowerSeries QAnalogue

section MersenneNumbers

/-- Over any ring, `qInt (2 : R) n = (2 : R) ^ n - 1`. -/
theorem qInt_two_eq_pow_sub_one {R : Type*} [Ring R] (n : ℕ) :
    qInt (2 : R) n = (2 : R) ^ n - 1 := by
  have h := qInt_mul_sub_one (2 : R) n
  have h21 : (2 : R) - 1 = 1 := by norm_num
  rw [h21, mul_one] at h
  exact h

/-- Over any semiring, the $2$-integer `[n]_2` equals the cast of `mersenne n = 2 ^ n - 1`. -/
theorem qInt_two_eq_mersenne {R : Type*} [Semiring R] (n : ℕ) :
    qInt (2 : R) n = (mersenne n : R) := by
  have hnat : qInt (2 : ℕ) n = mersenne n := by
    induction n with
    | zero => simp [mersenne]
    | succ n ih =>
      have h2 := succ_mersenne n
      rw [qInt_succ, ih, mersenne_succ]
      omega
  have hcast : qInt (2 : R) n = ((qInt (2 : ℕ) n : ℕ) : R) := by
    simpa using (map_qInt (Nat.castRingHom R) 2 n).symm
  rw [hcast, hnat]

/-- Over `ℕ`, `qInt 2 n` is strictly positive for `1 ≤ n`. -/
theorem qInt_two_nat_pos {n : ℕ} (hn : 1 ≤ n) : 0 < qInt (2 : ℕ) n := by
  rw [qInt_two_eq_mersenne]
  exact mersenne_pos.mpr hn

/-- Over a field of characteristic zero, `qInt (2 : K) n` is nonzero for `1 ≤ n`. -/
theorem qInt_two_ne_zero {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    qInt (2 : K) n ≠ 0 := by
  have hcast : qInt (2 : K) n = ((qInt (2 : ℕ) n : ℕ) : K) := by
    simpa using (map_qInt (Nat.castRingHom K) 2 n).symm
  rw [hcast]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (qInt_two_nat_pos hn))

/-- Over `ℕ`, the $M$-factorial `qFactorial (2 : ℕ) n` is strictly positive for all `n`. -/
theorem qFactorial_two_nat_pos (n : ℕ) : 0 < qFactorial (2 : ℕ) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFactorial_succ]
    exact Nat.mul_pos ih (qInt_two_nat_pos (Nat.succ_pos n))

/-- Over a field of characteristic zero, the $M$-factorial `qFactorial (2 : K) n` is nonzero. -/
theorem qFactorial_two_ne_zero {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    qFactorial (2 : K) n ≠ 0 := by
  have hcast : qFactorial (2 : K) n = ((qFactorial (2 : ℕ) n : ℕ) : K) := by
    simpa using (map_qFactorial (Nat.castRingHom K) 2 n).symm
  rw [hcast]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (qFactorial_two_nat_pos n))

/-- Explicit factorial ratio formula for $M$-binomial coefficients over a field of characteristic
zero: $\binom{n}{k}_M = \frac{M_n!}{M_k!\,M_{n-k}!}$ for $k \le n$. -/
theorem qBinom_two_eq_div {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hk : k ≤ n) :
    qBinom (2 : K) n k =
      qFactorial (2 : K) n / (qFactorial (2 : K) k * qFactorial (2 : K) (n - k)) := by
  have hk0 : qFactorial (2 : K) k ≠ 0 := qFactorial_two_ne_zero k
  have hnk0 : qFactorial (2 : K) (n - k) ≠ 0 := qFactorial_two_ne_zero (n - k)
  rw [eq_div_iff (mul_ne_zero hk0 hnk0)]
  exact qBinom_mul_qFactorial (2 : K) hk

/-- Double-binomial identity $\binom{n}{k}_M \binom{n-k}{j}_M = \binom{n}{j}_M \binom{n-j}{k}_M$
for $j + k \le n$ in any field of characteristic zero. -/
theorem qBinom_two_mul_comm {K : Type*} [Field K] [CharZero K] {n j k : ℕ} (hjk : j + k ≤ n) :
    qBinom (2 : K) n k * qBinom (2 : K) (n - k) j =
      qBinom (2 : K) n j * qBinom (2 : K) (n - j) k := by
  have hk : k ≤ n := Nat.le_of_add_left_le hjk
  have hj : j ≤ n := Nat.le_of_add_right_le hjk
  have hj_nk : j ≤ n - k := Nat.le_sub_of_add_le hjk
  have hk_nj : k ≤ n - j := Nat.le_sub_of_add_le' hjk
  rw [qBinom_two_eq_div hk, qBinom_two_eq_div hj_nk, qBinom_two_eq_div hj, qBinom_two_eq_div hk_nj]
  have hfk : qFactorial (2 : K) k ≠ 0 := qFactorial_two_ne_zero k
  have hfj : qFactorial (2 : K) j ≠ 0 := qFactorial_two_ne_zero j
  have hfnk : qFactorial (2 : K) (n - k) ≠ 0 := qFactorial_two_ne_zero (n - k)
  have hfnj : qFactorial (2 : K) (n - j) ≠ 0 := qFactorial_two_ne_zero (n - j)
  have hfnjk : qFactorial (2 : K) (n - k - j) ≠ 0 := qFactorial_two_ne_zero (n - k - j)
  have hsub : n - k - j = n - j - k := Nat.sub_right_comm n k j
  rw [hsub] at hfnjk ⊢
  field_simp [hfk, hfj, hfnk, hfnj, hfnjk]

end MersenneNumbers

section UmbralAddition

/-- The $n$-th umbral $M$-binomial addition power $(x +_M y)^n = \sum_{k=0}^n \binom{n}{k}_M
x^k y^{n-k}$. -/
def mersenneAddPow {R : Type*} [CommSemiring R] (x y : R) (n : ℕ) : R :=
  ∑ k ∈ range (n + 1), qBinom (2 : R) n k * x ^ k * y ^ (n - k)

theorem mersenneAddPow_def {R : Type*} [CommSemiring R] (x y : R) (n : ℕ) :
    mersenneAddPow x y n = ∑ k ∈ range (n + 1), qBinom (2 : R) n k * x ^ k * y ^ (n - k) := rfl

@[simp]
theorem mersenneAddPow_zero {R : Type*} [CommSemiring R] (x y : R) :
    mersenneAddPow x y 0 = 1 := by
  simp [mersenneAddPow_def]

@[simp]
theorem mersenneAddPow_zero_left {R : Type*} [CommSemiring R] (y : R) (n : ℕ) :
    mersenneAddPow 0 y n = y ^ n := by
  rw [mersenneAddPow_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · simp

@[simp]
theorem mersenneAddPow_zero_right {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    mersenneAddPow x 0 n = x ^ n := by
  rw [mersenneAddPow_def, Finset.sum_eq_single n]
  · simp [qBinom_self]
  · intro k hk hkn
    have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · simp

/-- Umbral evaluation $P(x +_M y) = \sum_{n=0}^{\deg P} c_n (x +_M y)^n$ of a polynomial `P`
at $x +_M y$. -/
def mersenneAddEval {R : Type*} [CommSemiring R] (P : R[X]) (x y : R) : R :=
  P.sum fun n c ↦ c * mersenneAddPow x y n

theorem mersenneAddEval_def {R : Type*} [CommSemiring R] (P : R[X]) (x y : R) :
    mersenneAddEval P x y = P.sum fun n c ↦ c * mersenneAddPow x y n := rfl

@[simp]
theorem mersenneAddEval_zero_left {R : Type*} [CommSemiring R] (P : R[X]) (y : R) :
    mersenneAddEval P 0 y = P.eval y := by
  simp [mersenneAddEval_def, Polynomial.eval_eq_sum]

@[simp]
theorem mersenneAddEval_zero_right {R : Type*} [CommSemiring R] (P : R[X]) (x : R) :
    mersenneAddEval P x 0 = P.eval x := by
  simp [mersenneAddEval_def, Polynomial.eval_eq_sum]

theorem mersenneAddEval_eq_sum_range {R : Type*} [CommSemiring R] (P : R[X]) (x y : R)
    {N : ℕ} (hN : P.natDegree < N) :
    mersenneAddEval P x y = ∑ n ∈ range N, P.coeff n * mersenneAddPow x y n := by
  rw [mersenneAddEval_def]
  exact P.sum_over_range' (f := fun n c ↦ c * mersenneAddPow x y n) (fun _ ↦ zero_mul _) N hN

end UmbralAddition

section MersenneExponential

variable {K : Type*} [Field K]

/-- The $M$-exponential formal power series $e_M^{xt} = \sum_{n=0}^\infty x^n \frac{t^n}{M_n!}$. -/
noncomputable def mersenneExp (x : K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ x ^ n / qFactorial (2 : K) n

theorem mersenneExp_def (x : K) :
    mersenneExp x = PowerSeries.mk fun n ↦ x ^ n / qFactorial (2 : K) n := rfl

@[simp]
theorem coeff_mersenneExp (x : K) (n : ℕ) :
    PowerSeries.coeff n (mersenneExp x) = x ^ n / qFactorial (2 : K) n :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_mersenneExp (x : K) :
    PowerSeries.constantCoeff (mersenneExp x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mersenneExp]
  simp

@[simp]
theorem mersenneExp_zero : mersenneExp (0 : K) = 1 := by
  ext n
  rw [coeff_mersenneExp, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n => simp

theorem rescale_mersenneExp (c x : K) :
    PowerSeries.rescale c (mersenneExp x) = mersenneExp (c * x) := by
  ext n
  rw [PowerSeries.coeff_rescale, coeff_mersenneExp, coeff_mersenneExp, mul_pow]
  ring

/-- The $M$-exponential addition law $e_M^{xt} e_M^{yt} = e_M^{(x +_M y)t}$. -/
theorem mersenneExp_mul_mersenneExp [CharZero K] (x y : K) :
    mersenneExp x * mersenneExp y =
      PowerSeries.mk fun n ↦ mersenneAddPow x y n / qFactorial (2 : K) n := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mersenneAddPow_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_mersenneExp, coeff_mersenneExp, qBinom_two_eq_div hkn]
  have hfk : qFactorial (2 : K) k ≠ 0 := qFactorial_two_ne_zero k
  have hfnk : qFactorial (2 : K) (n - k) ≠ 0 := qFactorial_two_ne_zero (n - k)
  have hfn : qFactorial (2 : K) n ≠ 0 := qFactorial_two_ne_zero n
  field_simp [hfk, hfnk, hfn]

/-- Multiplication of an arbitrary power series by $e_M^{xt}$. -/
theorem coeff_mul_mersenneExp [CharZero K] (F : PowerSeries K) (x : K) (n : ℕ) :
    PowerSeries.coeff n (F * mersenneExp x) =
      (∑ k ∈ range (n + 1),
        qBinom (2 : K) n k * (PowerSeries.coeff k F * qFactorial (2 : K) k) * x ^ (n - k)) /
        qFactorial (2 : K) n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_mersenneExp, qBinom_two_eq_div hkn]
  have hfk : qFactorial (2 : K) k ≠ 0 := qFactorial_two_ne_zero k
  have hfnk : qFactorial (2 : K) (n - k) ≠ 0 := qFactorial_two_ne_zero (n - k)
  have hfn : qFactorial (2 : K) n ≠ 0 := qFactorial_two_ne_zero n
  field_simp [hfk, hfnk, hfn]

/-- Shifted $M$-exponential $\frac{e_M^t - 1}{t} = \sum_{n=0}^\infty \frac{t^n}{M_{n+1}!}$, which
is a unit in `PowerSeries K` with constant term $1$. -/
noncomputable def mersenneShiftExp (R : Type*) [Field R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ (qFactorial (2 : R) (n + 1))⁻¹

theorem mersenneShiftExp_def :
    mersenneShiftExp K = PowerSeries.mk fun n ↦ (qFactorial (2 : K) (n + 1))⁻¹ := rfl

@[simp]
theorem coeff_mersenneShiftExp (n : ℕ) :
    PowerSeries.coeff n (mersenneShiftExp K) = (qFactorial (2 : K) (n + 1))⁻¹ :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_mersenneShiftExp :
    PowerSeries.constantCoeff (mersenneShiftExp K) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mersenneShiftExp]
  simp

theorem X_mul_mersenneShiftExp :
    (PowerSeries.X : PowerSeries K) * mersenneShiftExp K = mersenneExp (1 : K) - 1 := by
  ext n
  cases n with
  | zero =>
    simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_mersenneShiftExp, map_sub, coeff_mersenneExp,
      PowerSeries.coeff_one]
    simp [div_eq_mul_inv]

/-- Formal power series $M$-derivative $\mathcal{D}_M(F) = \sum_{n=0}^\infty M_{n+1} a_{n+1} t^n$
acting on $F(t) = \sum_{n=0}^\infty a_n t^n$. -/
noncomputable def mersenneDerivPS (F : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ qInt (2 : K) (n + 1) * PowerSeries.coeff (n + 1) F

theorem mersenneDerivPS_def (F : PowerSeries K) :
    mersenneDerivPS F = PowerSeries.mk fun n ↦ qInt (2 : K) (n + 1) * PowerSeries.coeff (n + 1) F :=
  rfl

@[simp]
theorem coeff_mersenneDerivPS (F : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (mersenneDerivPS F) = qInt (2 : K) (n + 1) * PowerSeries.coeff (n + 1) F :=
  PowerSeries.coeff_mk n _

@[simp]
theorem mersenneDerivPS_C (c : K) : mersenneDerivPS (PowerSeries.C c) = 0 := by
  ext n
  simp [PowerSeries.coeff_succ_C]

@[simp]
theorem mersenneDerivPS_add (F G : PowerSeries K) :
    mersenneDerivPS (F + G) = mersenneDerivPS F + mersenneDerivPS G := by
  ext n
  simp [mul_add]

@[simp]
theorem mersenneDerivPS_smul (c : K) (F : PowerSeries K) :
    mersenneDerivPS (c • F) = c • mersenneDerivPS F := by
  ext n
  simp only [coeff_mersenneDerivPS, PowerSeries.coeff_smul, smul_eq_mul]
  ring

/-- Fundamental relation $t\,\mathcal{D}_M(F)(t) = F(2t) - F(t)$ in `PowerSeries K`. -/
theorem X_mul_mersenneDerivPS (F : PowerSeries K) :
    (PowerSeries.X : PowerSeries K) * mersenneDerivPS F = PowerSeries.rescale (2 : K) F - F := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
      zero_mul, map_sub, PowerSeries.coeff_rescale, pow_zero, one_mul, sub_self]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_mersenneDerivPS, map_sub, PowerSeries.coeff_rescale,
      qInt_two_eq_pow_sub_one]
    ring

/-- The $M$-exponential satisfies $\mathcal{D}_M(e_M^{xt}) = x e_M^{xt}$. -/
theorem mersenneDerivPS_mersenneExp [CharZero K] (x : K) :
    mersenneDerivPS (mersenneExp x) = PowerSeries.C x * mersenneExp x := by
  ext n
  rw [coeff_mersenneDerivPS, coeff_mersenneExp, PowerSeries.coeff_C_mul, coeff_mersenneExp,
    qFactorial_succ]
  have hfn : qFactorial (2 : K) n ≠ 0 := qFactorial_two_ne_zero n
  have hqn : qInt (2 : K) (n + 1) ≠ 0 := qInt_two_ne_zero (Nat.succ_pos n)
  rw [pow_succ']
  field_simp [hfn, hqn]

/-- The $M$-product rule on formal power series:
$\mathcal{D}_M(FG) = G(2t)\,\mathcal{D}_M(F) + F(t)\,\mathcal{D}_M(G)$. -/
theorem mersenneDerivPS_mul (F G : PowerSeries K) :
    mersenneDerivPS (F * G) =
      PowerSeries.rescale (2 : K) G * mersenneDerivPS F + F * mersenneDerivPS G := by
  apply PowerSeries.X_mul_cancel
  calc
    (PowerSeries.X : PowerSeries K) * mersenneDerivPS (F * G)
      = PowerSeries.rescale (2 : K) (F * G) - F * G := X_mul_mersenneDerivPS (F * G)
    _ = PowerSeries.rescale (2 : K) F * PowerSeries.rescale (2 : K) G - F * G := by rw [map_mul]
    _ = PowerSeries.rescale (2 : K) G * (PowerSeries.rescale (2 : K) F - F) +
          F * (PowerSeries.rescale (2 : K) G - G) := by ring
    _ = PowerSeries.rescale (2 : K) G * ((PowerSeries.X : PowerSeries K) * mersenneDerivPS F) +
          F * ((PowerSeries.X : PowerSeries K) * mersenneDerivPS G) := by
          rw [X_mul_mersenneDerivPS F, X_mul_mersenneDerivPS G]
    _ = (PowerSeries.X : PowerSeries K) *
          (PowerSeries.rescale (2 : K) G * mersenneDerivPS F + F * mersenneDerivPS G) := by
          ring

end MersenneExponential

section PolynomialMCalculus

variable {K : Type*} [Field K]

/-- Algebraic $M$-derivative operator $\mathcal{D}^x$ on polynomials $P \in K[X]$, defined by
$\mathcal{D}^x\bigl(\sum_n c_n X^n\bigr) = \sum_{n \ge 1} M_n c_n X^{n-1}$. -/
noncomputable def mersenneDerivPoly (P : K[X]) : K[X] :=
  ∑ n ∈ range P.natDegree, Polynomial.monomial n (qInt (2 : K) (n + 1) * P.coeff (n + 1))

theorem mersenneDerivPoly_def (P : K[X]) :
    mersenneDerivPoly P =
      ∑ n ∈ range P.natDegree, Polynomial.monomial n (qInt (2 : K) (n + 1) * P.coeff (n + 1)) :=
  rfl

theorem mersenneDerivPoly_eq_sum_of_le (P : K[X]) {N : ℕ} (hN : P.natDegree ≤ N) :
    mersenneDerivPoly P =
      ∑ n ∈ range N, Polynomial.monomial n (qInt (2 : K) (n + 1) * P.coeff (n + 1)) := by
  rw [mersenneDerivPoly_def]
  refine Finset.sum_subset (Finset.range_mono hN) fun n _ hn ↦ ?_
  have hdeg : P.natDegree < n + 1 := Nat.lt_succ_of_le (Nat.not_lt.mp (Finset.mem_range.not.mp hn))
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero, Polynomial.monomial_zero_right]

@[simp]
theorem coeff_mersenneDerivPoly (P : K[X]) (n : ℕ) :
    (mersenneDerivPoly P).coeff n = qInt (2 : K) (n + 1) * P.coeff (n + 1) := by
  rw [mersenneDerivPoly_eq_sum_of_le P (le_max_left P.natDegree (n + 1)),
    ← Polynomial.lcoeff_apply, map_sum]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hm
    simp [Polynomial.coeff_monomial, hm]
  · intro hn
    exfalso
    exact hn (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)))

@[simp]
theorem mersenneDerivPoly_C (c : K) : mersenneDerivPoly (Polynomial.C c) = 0 := by
  ext n
  simp

@[simp]
theorem mersenneDerivPoly_X_pow (n : ℕ) :
    mersenneDerivPoly ((Polynomial.X : K[X]) ^ n) =
      qInt (2 : K) n • (Polynomial.X : K[X]) ^ (n - 1) := by
  ext m
  rw [coeff_mersenneDerivPoly, Polynomial.coeff_X_pow, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_X_pow, smul_eq_mul]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.add_right_cancel_iff]
    split_ifs with h
    · subst h; ring
    · ring

@[simp]
theorem mersenneDerivPoly_add (P Q : K[X]) :
    mersenneDerivPoly (P + Q) = mersenneDerivPoly P + mersenneDerivPoly Q := by
  ext n
  simp [mul_add]

@[simp]
theorem mersenneDerivPoly_smul (c : K) (P : K[X]) :
    mersenneDerivPoly (c • P) = c • mersenneDerivPoly P := by
  ext n
  simp only [coeff_mersenneDerivPoly, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  ring

private theorem coeff_two_mul_X_pow (m n : ℕ) :
    (((2 : K[X]) * Polynomial.X) ^ m).coeff n = if n = m then (2 : K) ^ m else 0 := by
  induction m generalizing n with
  | zero => simp [Polynomial.coeff_one]
  | succ m ih =>
    cases n with
    | zero => simp [pow_succ]
    | succ n =>
      rw [pow_succ, ← mul_assoc, mul_comm (((2 : K[X]) * Polynomial.X) ^ m) 2, mul_assoc,
        Polynomial.coeff_ofNat_mul, Polynomial.coeff_mul_X, ih]
      simp only [Nat.add_right_cancel_iff]
      split_ifs with h
      · subst h; ring
      · simp

private theorem coeff_comp_two_smul_X (P : K[X]) (n : ℕ) :
    (P.comp (2 • Polynomial.X)).coeff n = (2 : K) ^ n * P.coeff n := by
  rw [Polynomial.comp_eq_sum_left,
    P.sum_over_range' (fun _ ↦ by simp) (max (P.natDegree + 1) (n + 1))
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self P.natDegree) (le_max_left _ _)),
    ← Polynomial.lcoeff_apply, map_sum]
  rw [Finset.sum_eq_single n]
  · simp [coeff_two_mul_X_pow, mul_comm]
  · intro m _ hmn
    simp [coeff_two_mul_X_pow, hmn.symm]
  · intro hn
    exfalso
    exact hn (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)))

/-- Polynomial $M$-derivative identity $X \cdot \mathcal{D}^x(P)(X) = P(2X) - P(X)$. -/
theorem X_mul_mersenneDerivPoly (P : K[X]) :
    (Polynomial.X : K[X]) * mersenneDerivPoly P = P.comp (2 • Polynomial.X) - P := by
  ext n
  cases n with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, Polynomial.coeff_sub, coeff_comp_two_smul_X, pow_zero,
      one_mul, sub_self]
  | succ n =>
    rw [Polynomial.coeff_X_mul, coeff_mersenneDerivPoly, Polynomial.coeff_sub,
      coeff_comp_two_smul_X, qInt_two_eq_pow_sub_one]
    ring

/-- Pointwise evaluation of `mersenneDerivPoly P` for `x ≠ 0`:
$(\mathcal{D}^x P)(x) = \frac{P(2x) - P(x)}{x}$. -/
theorem eval_mersenneDerivPoly_of_ne_zero (P : K[X]) {x : K} (hx : x ≠ 0) :
    (mersenneDerivPoly P).eval x = (P.eval (2 * x) - P.eval x) / x := by
  rw [eq_div_iff hx, mul_comm]
  have heval := congrArg (Polynomial.eval x) (X_mul_mersenneDerivPoly P)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_comp,
    Polynomial.eval_smul] at heval
  simpa [nsmul_eq_mul] using heval

/-- Pointwise evaluation of `mersenneDerivPoly P` at `x = 0` equals the ordinary derivative
$P'(0) = \lim_{x \to 0} \frac{P(2x) - P(x)}{x}$. -/
@[simp]
theorem eval_mersenneDerivPoly_zero (P : K[X]) :
    (mersenneDerivPoly P).eval 0 = P.derivative.eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_mersenneDerivPoly, qInt_one_right, one_mul,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp

/-- Agreement between the algebraic polynomial $M$-derivative and `QCalculus.qDeriv (2 : 𝕜)`
everywhere on a normed field `𝕜` (including at `x = 0`). -/
theorem eval_mersenneDerivPoly_eq_qDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (P : 𝕜[X]) (x : 𝕜) :
    (mersenneDerivPoly P).eval x = QCalculus.qDeriv (2 : 𝕜) (fun t ↦ P.eval t) x := by
  by_cases hx : x = 0
  · subst hx
    rw [eval_mersenneDerivPoly_zero, QCalculus.qDeriv_zero]
    have hderiv : deriv (fun t ↦ P.eval t) 0 = P.derivative.eval 0 :=
      (Polynomial.hasDerivAt P 0).deriv
    exact hderiv.symm
  · rw [eval_mersenneDerivPoly_of_ne_zero P hx, QCalculus.qDeriv_of_ne_zero hx]
    have h12 : (1 : 𝕜) - 2 = -1 := by norm_num
    rw [h12]
    field_simp [hx]
    ring

/-- The polynomial $M$-product rule:
$\mathcal{D}^x(P Q)(X) = Q(2X)\,\mathcal{D}^x(P)(X) + P(X)\,\mathcal{D}^x(Q)(X)$. -/
theorem mersenneDerivPoly_mul (P Q : K[X]) :
    mersenneDerivPoly (P * Q) =
      Q.comp (2 • Polynomial.X) * mersenneDerivPoly P + P * mersenneDerivPoly Q := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : K[X]) ≠ 0)
  calc
    (Polynomial.X : K[X]) * mersenneDerivPoly (P * Q)
      = (P * Q).comp (2 • Polynomial.X) - P * Q := X_mul_mersenneDerivPoly (P * Q)
    _ = P.comp (2 • Polynomial.X) * Q.comp (2 • Polynomial.X) - P * Q := by rw [Polynomial.mul_comp]
    _ = Q.comp (2 • Polynomial.X) * (P.comp (2 • Polynomial.X) - P) +
          P * (Q.comp (2 • Polynomial.X) - Q) := by ring
    _ = Q.comp (2 • Polynomial.X) * ((Polynomial.X : K[X]) * mersenneDerivPoly P) +
          P * ((Polynomial.X : K[X]) * mersenneDerivPoly Q) := by
          rw [X_mul_mersenneDerivPoly P, X_mul_mersenneDerivPoly Q]
    _ = (Polynomial.X : K[X]) *
          (Q.comp (2 • Polynomial.X) * mersenneDerivPoly P + P * mersenneDerivPoly Q) := by
          ring

/-- Canonical $M$-antiderivative of a polynomial $P \in K[X]$ vanishing at $0$, defined by
$\mathcal{I}_M(P) = \sum_{n=0}^{\deg P} \frac{c_n}{M_{n+1}} X^{n+1}$. -/
noncomputable def mersenneAntiderivPoly (P : K[X]) : K[X] :=
  ∑ n ∈ range (P.natDegree + 1), Polynomial.monomial (n + 1) (P.coeff n / qInt (2 : K) (n + 1))

theorem mersenneAntiderivPoly_def (P : K[X]) :
    mersenneAntiderivPoly P =
      ∑ n ∈ range (P.natDegree + 1),
        Polynomial.monomial (n + 1) (P.coeff n / qInt (2 : K) (n + 1)) :=
  rfl

@[simp]
theorem coeff_mersenneAntiderivPoly_zero (P : K[X]) :
    (mersenneAntiderivPoly P).coeff 0 = 0 := by
  rw [mersenneAntiderivPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp

@[simp]
theorem coeff_mersenneAntiderivPoly_succ (P : K[X]) (n : ℕ) :
    (mersenneAntiderivPoly P).coeff (n + 1) = P.coeff n / qInt (2 : K) (n + 1) := by
  rw [mersenneAntiderivPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  by_cases hn : n ∈ range (P.natDegree + 1)
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hm
      simp [Polynomial.coeff_monomial, hm]
    · intro hnot
      exfalso
      exact hnot hn
  · rw [Finset.sum_eq_zero]
    · have hgt : P.natDegree < n := Nat.not_lt.mp (Finset.mem_range.not.mp hn)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_div]
    · intro m hm
      have hmn : m ≠ n := fun h ↦ hn (h ▸ hm)
      simp [Polynomial.coeff_monomial, hmn]

/-- Fundamental theorem of $M$-calculus for polynomials: $\mathcal{D}^x(\mathcal{I}_M(P)) = P$. -/
@[simp]
theorem mersenneDerivPoly_mersenneAntiderivPoly [CharZero K] (P : K[X]) :
    mersenneDerivPoly (mersenneAntiderivPoly P) = P := by
  ext n
  rw [coeff_mersenneDerivPoly, coeff_mersenneAntiderivPoly_succ]
  exact mul_div_cancel₀ _ (qInt_two_ne_zero (Nat.succ_pos n))

/-- Uniqueness of polynomial $M$-antiderivatives up to a constant: if $\mathcal{D}^x(F) = P$, then
$F(b) - F(a) = (\mathcal{I}_M P)(b) - (\mathcal{I}_M P)(a)$. -/
theorem eval_sub_eq_of_mersenneDerivPoly_eq [CharZero K] {F P : K[X]}
    (hF : mersenneDerivPoly F = P) (a b : K) :
    F.eval b - F.eval a =
      (mersenneAntiderivPoly P).eval b - (mersenneAntiderivPoly P).eval a := by
  have hF_eq : F = mersenneAntiderivPoly P + Polynomial.C (F.coeff 0) := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [Polynomial.coeff_add, coeff_mersenneAntiderivPoly_succ, ← hF, coeff_mersenneDerivPoly,
        mul_div_cancel_left₀ _ (qInt_two_ne_zero (Nat.succ_pos n)), Polynomial.coeff_C]
      simp
  rw [hF_eq]
  simp

/-- The definite $M$-integral $\int_a^b P(x)\,d_M x = (\mathcal{I}_M P)(b) - (\mathcal{I}_M P)(a)$
for a polynomial $P \in K[X]$. -/
noncomputable def mersenneIntegralPoly (P : K[X]) (a b : K) : K :=
  (mersenneAntiderivPoly P).eval b - (mersenneAntiderivPoly P).eval a

theorem mersenneIntegralPoly_def (P : K[X]) (a b : K) :
    mersenneIntegralPoly P a b =
      (mersenneAntiderivPoly P).eval b - (mersenneAntiderivPoly P).eval a := rfl

theorem mersenneIntegralPoly_of_mersenneDerivPoly [CharZero K] {F P : K[X]}
    (hF : mersenneDerivPoly F = P) (a b : K) :
    mersenneIntegralPoly P a b = F.eval b - F.eval a :=
  (eval_sub_eq_of_mersenneDerivPoly_eq hF a b).symm

@[simp]
theorem mersenneIntegralPoly_mersenneDerivPoly [CharZero K] (F : K[X]) (a b : K) :
    mersenneIntegralPoly (mersenneDerivPoly F) a b = F.eval b - F.eval a :=
  mersenneIntegralPoly_of_mersenneDerivPoly rfl a b

@[simp]
theorem mersenneIntegralPoly_add (P Q : K[X]) (a b : K) :
    mersenneIntegralPoly (P + Q) a b =
      mersenneIntegralPoly P a b + mersenneIntegralPoly Q a b := by
  have h : mersenneAntiderivPoly (P + Q) = mersenneAntiderivPoly P + mersenneAntiderivPoly Q := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp [add_div]
  simp only [mersenneIntegralPoly_def, h, Polynomial.eval_add]
  ring

@[simp]
theorem mersenneIntegralPoly_sub (P Q : K[X]) (a b : K) :
    mersenneIntegralPoly (P - Q) a b =
      mersenneIntegralPoly P a b - mersenneIntegralPoly Q a b := by
  have h : mersenneAntiderivPoly (P - Q) = mersenneAntiderivPoly P - mersenneAntiderivPoly Q := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp [sub_div]
  simp only [mersenneIntegralPoly_def, h, Polynomial.eval_sub]
  ring

@[simp]
theorem mersenneIntegralPoly_smul (c : K) (P : K[X]) (a b : K) :
    mersenneIntegralPoly (c • P) a b = c * mersenneIntegralPoly P a b := by
  have h : mersenneAntiderivPoly (c • P) = c • mersenneAntiderivPoly P := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp [mul_div_assoc]
  simp only [mersenneIntegralPoly_def, h, Polynomial.eval_smul, smul_eq_mul]
  ring

/-- Monomial $M$-integral $\int_0^1 x^n\,d_M x = \frac{1}{M_{n+1}}$ for all $n \ge 0$. -/
@[simp]
theorem mersenneIntegralPoly_X_pow_zero_one (n : ℕ) :
    mersenneIntegralPoly ((Polynomial.X : K[X]) ^ n) 0 1 = (qInt (2 : K) (n + 1))⁻¹ := by
  have hanti : mersenneAntiderivPoly ((Polynomial.X : K[X]) ^ n) =
      (qInt (2 : K) (n + 1))⁻¹ • (Polynomial.X : K[X]) ^ (n + 1) := by
    ext m
    cases m with
    | zero => simp [Polynomial.coeff_X_pow]
    | succ m =>
      rw [coeff_mersenneAntiderivPoly_succ, AddMonoidAlgebra.coeff_smul_apply,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_pow, smul_eq_mul]
      simp only [Nat.add_right_cancel_iff]
      split_ifs with h
      · subst h; simp [div_eq_mul_inv]
      · simp
  simp [mersenneIntegralPoly_def, hanti]

/-- First integration-by-parts formula for the $M$-integral:
$\int_a^b P(x)\,\mathcal{D}^x(Q)(x)\,d_M x = P(b)Q(b) - P(a)Q(a) -
\int_a^b \mathcal{D}^x(P)(x)\,Q(2x)\,d_M x$. -/
theorem mersenneIntegralPoly_mul_mersenneDerivPoly [CharZero K] (P Q : K[X]) (a b : K) :
    mersenneIntegralPoly (P * mersenneDerivPoly Q) a b =
      P.eval b * Q.eval b - P.eval a * Q.eval a -
        mersenneIntegralPoly (mersenneDerivPoly P * Q.comp (2 • Polynomial.X)) a b := by
  have hprod := mersenneDerivPoly_mul P Q
  have hint := mersenneIntegralPoly_mersenneDerivPoly (P * Q) a b
  rw [hprod, mersenneIntegralPoly_add, Polynomial.eval_mul, Polynomial.eval_mul,
    mul_comm (Q.comp (2 • Polynomial.X))] at hint
  exact eq_sub_of_add_eq' hint

/-- Second integration-by-parts formula for the $M$-integral:
$\int_a^b Q(2x)\,\mathcal{D}^x(P)(x)\,d_M x = P(b)Q(b) - P(a)Q(a) -
\int_a^b P(x)\,\mathcal{D}^x(Q)(x)\,d_M x$. -/
theorem mersenneIntegralPoly_comp_two_mul_mersenneDerivPoly [CharZero K] (P Q : K[X]) (a b : K) :
    mersenneIntegralPoly (Q.comp (2 • Polynomial.X) * mersenneDerivPoly P) a b =
      P.eval b * Q.eval b - P.eval a * Q.eval a -
        mersenneIntegralPoly (P * mersenneDerivPoly Q) a b := by
  rw [mul_comm (Q.comp (2 • Polynomial.X)), mersenneIntegralPoly_mul_mersenneDerivPoly]
  ring

end PolynomialMCalculus

end Papers.arxiv_2606_28400
