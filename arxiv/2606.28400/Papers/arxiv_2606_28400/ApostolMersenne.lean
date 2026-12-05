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

public import Papers.arxiv_2606_28400.MCalculus

/-!
# Apostol-Type Mersenne-Bernoulli and Mersenne-Euler Polynomials

Generating functions, explicit representations, addition theorems, difference equations, and
number recurrences for the Apostol-type Mersenne-Bernoulli polynomials
$\mathbb{B}_{n,M}^{(\alpha)}(x;\lambda)$ and Apostol-type Mersenne-Euler polynomials
$\mathbb{E}_{n,M}^{(\alpha)}(x;\lambda)$ of order $\alpha$.

## Main declarations

- `Papers.arxiv_2606_28400.zpowPS`: integer powers of units in `PowerSeries K`.
- `Papers.arxiv_2606_28400.apostolMersenneBernoulli`: the Apostol-Mersenne-Bernoulli polynomial
  value $\mathbb{B}_{n,M}^{(\alpha)}(x;\lambda)$.
- `Papers.arxiv_2606_28400.apostolMersenneEuler`: the Apostol-Mersenne-Euler polynomial
  value $\mathbb{E}_{n,M}^{(\alpha)}(x;\lambda)$.
- `Papers.arxiv_2606_28400.apostolMersenneBernoulliNumber`: the Apostol-Mersenne-Bernoulli
  number $\mathbb{B}_{n,M}^{(\alpha)}(\lambda) = \mathbb{B}_{n,M}^{(\alpha)}(0;\lambda)$.
- `Papers.arxiv_2606_28400.apostolMersenneEulerNumber`: the Apostol-Mersenne-Euler number
  $\mathbb{E}_{n,M}^{(\alpha)}(\lambda) = \mathbb{E}_{n,M}^{(\alpha)}(0;\lambda)$.
- `Papers.arxiv_2606_28400.apostolMersenneBernoulliPoly`: polynomial object in $K[X]$.
- `Papers.arxiv_2606_28400.apostolMersenneEulerPoly`: polynomial object in $K[X]$.
- `Papers.arxiv_2606_28400.apostolMersenneBernoulli_explicit`: explicit sum expansion.
- `Papers.arxiv_2606_28400.apostolMersenneEuler_explicit`: explicit sum expansion.
- `Papers.arxiv_2606_28400.apostolMersenneBernoulli_add`: umbral addition formula.
- `Papers.arxiv_2606_28400.apostolMersenneEuler_add`: umbral addition formula.
- `Papers.arxiv_2606_28400.apostolMersenneBernoulli_diff`: difference equation in order $\alpha$.
- `Papers.arxiv_2606_28400.apostolMersenneEuler_diff`: difference equation in order $\alpha$.
- `Papers.arxiv_2606_28400.apostolMersenneBernoulliNumber_recurrence`: number recurrence.
- `Papers.arxiv_2606_28400.apostolMersenneEulerNumber_recurrence`: number recurrence.

## Source correspondence

- `main.tex` (`arXiv:2606.28400v1`), Section 3 (lines 161–276):
  Definition 3.1 (`eq:apostol-bm-def`, `eq:apostol-em-def`), Theorem 3.2 (`thm:explicit`),
  Theorem 3.3 (`thm:addition`), Theorem 3.4 (`thm:difference`), Corollary 3.5 (`th:numcol`),
  and Theorem 3.6 (`thm:number-recurrence`).
- In Theorem 3.6 (`eq:apostol-bm-number-recurrence`, `main.tex:262`), truncating the sum
  $\sum_{k=0}^{n+1} \binom{n+1}{k}_M \mathbb{B}_{k,M}^{(\alpha)}(\lambda)$ at $k = n$ omitted the
  $k = n+1$ term $\lambda \mathbb{B}_{n+1,M}^{(\alpha)}(\lambda)$, so the coefficient of
  $\mathbb{B}_{n+1,M}^{(\alpha)}(\lambda)$ on the right-hand side is $1 - \lambda$ rather than $1$.
  `apostolMersenneBernoulliNumber_recurrence` states the exact identity with $(1 - \lambda)$.
-/

@[expose] public section

namespace Papers.arxiv_2606_28400

open Finset Polynomial PowerSeries QAnalogue

section PowerSeriesZPow

variable {K : Type*} [Field K]

/-- Integer power $U^\alpha$ of a power series $U \in K⟦X⟧$, defined for negative exponents via
the formal power series inverse $U^{-1}$. -/
noncomputable def zpowPS (U : PowerSeries K) (alpha : ℤ) : PowerSeries K :=
  match alpha with
  | Int.ofNat m => U ^ m
  | Int.negSucc m => (U⁻¹) ^ (m + 1)

theorem zpowPS_def (U : PowerSeries K) (alpha : ℤ) :
    zpowPS U alpha = match alpha with
      | Int.ofNat m => U ^ m
      | Int.negSucc m => (U⁻¹) ^ (m + 1) := rfl

@[simp]
theorem zpowPS_zero (U : PowerSeries K) : zpowPS U 0 = 1 := by
  change U ^ (0 : ℕ) = 1
  exact pow_zero U

@[simp]
theorem zpowPS_one (U : PowerSeries K) : zpowPS U 1 = U := by
  change U ^ (1 : ℕ) = U
  exact pow_one U

@[simp]
theorem zpowPS_neg_one (U : PowerSeries K) : zpowPS U (-1) = U⁻¹ := by
  change (U⁻¹) ^ (1 : ℕ) = U⁻¹
  exact pow_one U⁻¹

@[simp]
theorem zpowPS_natCast (U : PowerSeries K) (m : ℕ) : zpowPS U (m : ℤ) = U ^ m := rfl

@[simp]
theorem constantCoeff_zpowPS (U : PowerSeries K) (alpha : ℤ) :
    PowerSeries.constantCoeff (zpowPS U alpha) = (PowerSeries.constantCoeff U) ^ alpha := by
  cases alpha with
  | ofNat m =>
    simp [zpowPS_natCast]
  | negSucc m =>
    change PowerSeries.constantCoeff ((U⁻¹) ^ (m + 1)) = _
    simp [PowerSeries.constantCoeff_inv, zpow_negSucc]

theorem zpowPS_add_one {U : PowerSeries K} (hU : PowerSeries.constantCoeff U ≠ 0) (alpha : ℤ) :
    zpowPS U (alpha + 1) = U * zpowPS U alpha := by
  cases alpha with
  | ofNat m =>
    change U ^ (m + 1) = U * U ^ m
    exact pow_succ' U m
  | negSucc m =>
    cases m with
    | zero =>
      have h0 : Int.negSucc 0 + 1 = 0 := rfl
      rw [h0, zpowPS_zero, zpowPS_def]
      dsimp only
      rw [pow_one]
      exact (PowerSeries.mul_inv_cancel U hU).symm
    | succ m =>
      change (U⁻¹) ^ (m + 1) = U * (U⁻¹) ^ (m + 2)
      rw [pow_succ' (U⁻¹) (m + 1), ← mul_assoc, PowerSeries.mul_inv_cancel U hU, one_mul]

end PowerSeriesZPow

section GeneratingSeries

variable {K : Type*} [Field K]

/-- Base generating power series $\left(\frac{t}{\lambda e_M^t - 1}\right)^\alpha$ for
Apostol-Mersenne-Bernoulli numbers, defined for all $\alpha \in \mathbb{Z}$ when $\lambda = 1$
and for all $\alpha \ge 0$ when $\lambda \ne 1$. -/
noncomputable def apostolMersenneBernoulliBaseSeries (alpha : ℤ) (lam : K) : PowerSeries K :=
  by classical exact
    (if lam = 1 then
      zpowPS ((mersenneShiftExp K)⁻¹) alpha
    else
      PowerSeries.X ^ alpha.toNat *
        ((PowerSeries.C lam * mersenneExp (1 : K) - 1)⁻¹) ^ alpha.toNat)

theorem apostolMersenneBernoulliBaseSeries_def (alpha : ℤ) (lam : K) :
    apostolMersenneBernoulliBaseSeries alpha lam =
      (by classical exact
        (if lam = 1 then
          zpowPS ((mersenneShiftExp K)⁻¹) alpha
        else
          PowerSeries.X ^ alpha.toNat *
            ((PowerSeries.C lam * mersenneExp (1 : K) - 1)⁻¹) ^ alpha.toNat)) := rfl

@[simp]
theorem apostolMersenneBernoulliBaseSeries_zero (lam : K) :
    apostolMersenneBernoulliBaseSeries 0 lam = 1 := by
  classical
  simp [apostolMersenneBernoulliBaseSeries_def]

theorem apostolMersenneBernoulliBaseSeries_one_mul (lam : K) :
    apostolMersenneBernoulliBaseSeries 1 lam *
      (PowerSeries.C lam * mersenneExp (1 : K) - 1) = PowerSeries.X := by
  classical
  rw [apostolMersenneBernoulliBaseSeries_def]
  split_ifs with hlam
  · subst hlam
    rw [zpowPS_def]
    dsimp only
    rw [pow_one]
    simp only [map_one, one_mul, ← X_mul_mersenneShiftExp]
    have hinv : (mersenneShiftExp K)⁻¹ * mersenneShiftExp K = 1 :=
      PowerSeries.inv_mul_cancel _ (by simp)
    calc
      (mersenneShiftExp K)⁻¹ * ((PowerSeries.X : PowerSeries K) * mersenneShiftExp K)
        = (PowerSeries.X : PowerSeries K) * ((mersenneShiftExp K)⁻¹ * mersenneShiftExp K) := by
          ring
      _ = PowerSeries.X := by rw [hinv, mul_one]
  · have h1 : (1 : ℤ).toNat = 1 := rfl
    rw [h1, pow_one, pow_one]
    have hconst : PowerSeries.constantCoeff (PowerSeries.C lam * mersenneExp (1 : K) - 1) ≠ 0 := by
      simp [sub_ne_zero.mpr hlam]
    have hinv := PowerSeries.inv_mul_cancel (PowerSeries.C lam * mersenneExp (1 : K) - 1) hconst
    calc
      (PowerSeries.X : PowerSeries K) * (PowerSeries.C lam * mersenneExp (1 : K) - 1)⁻¹ *
          (PowerSeries.C lam * mersenneExp (1 : K) - 1)
        = (PowerSeries.X : PowerSeries K) * ((PowerSeries.C lam * mersenneExp (1 : K) - 1)⁻¹ *
            (PowerSeries.C lam * mersenneExp (1 : K) - 1)) := by ring
      _ = PowerSeries.X := by rw [hinv, mul_one]

theorem apostolMersenneBernoulliBaseSeries_succ {alpha : ℤ} {lam : K}
    (hadm : lam = 1 ∨ 0 ≤ alpha) :
    apostolMersenneBernoulliBaseSeries (alpha + 1) lam =
      apostolMersenneBernoulliBaseSeries 1 lam *
        apostolMersenneBernoulliBaseSeries alpha lam := by
  classical
  rw [apostolMersenneBernoulliBaseSeries_def, apostolMersenneBernoulliBaseSeries_def,
    apostolMersenneBernoulliBaseSeries_def]
  split_ifs with hlam
  · have hconst : PowerSeries.constantCoeff (mersenneShiftExp K)⁻¹ ≠ 0 := by
      simp [PowerSeries.constantCoeff_inv]
    rw [zpowPS_add_one hconst, zpowPS_one]
  · have ha : 0 ≤ alpha := hadm.resolve_left hlam
    have htoNat : (alpha + 1).toNat = alpha.toNat + 1 := Int.toNat_add ha (by omega)
    rw [htoNat, Int.toNat_one, pow_one, pow_one, pow_succ', pow_succ']
    ring

theorem apostolMersenneBernoulliBaseSeries_mul_denom {alpha : ℤ} {lam : K}
    (hadm : lam = 1 ∨ 1 ≤ alpha) :
    apostolMersenneBernoulliBaseSeries alpha lam *
      (PowerSeries.C lam * mersenneExp (1 : K) - 1) =
      PowerSeries.X * apostolMersenneBernoulliBaseSeries (alpha - 1) lam := by
  have hadm' : lam = 1 ∨ 0 ≤ alpha - 1 := hadm.imp_right (fun h ↦ by omega)
  have hsucc := apostolMersenneBernoulliBaseSeries_succ hadm'
  rw [sub_add_cancel] at hsucc
  calc
    apostolMersenneBernoulliBaseSeries alpha lam * (PowerSeries.C lam * mersenneExp (1 : K) - 1)
      = (apostolMersenneBernoulliBaseSeries 1 lam *
          apostolMersenneBernoulliBaseSeries (alpha - 1) lam) *
          (PowerSeries.C lam * mersenneExp (1 : K) - 1) := by rw [hsucc]
    _ = (apostolMersenneBernoulliBaseSeries 1 lam *
          (PowerSeries.C lam * mersenneExp (1 : K) - 1)) *
          apostolMersenneBernoulliBaseSeries (alpha - 1) lam := by ring
    _ = PowerSeries.X * apostolMersenneBernoulliBaseSeries (alpha - 1) lam := by
          rw [apostolMersenneBernoulliBaseSeries_one_mul]

/-- Base generating power series $\left(\frac{2}{\lambda e_M^t + 1}\right)^\alpha$ for
Apostol-Mersenne-Euler numbers. -/
noncomputable def apostolMersenneEulerBaseSeries (alpha : ℤ) (lam : K) : PowerSeries K :=
  zpowPS (PowerSeries.C 2 * (PowerSeries.C lam * mersenneExp (1 : K) + 1)⁻¹) alpha

theorem apostolMersenneEulerBaseSeries_def (alpha : ℤ) (lam : K) :
    apostolMersenneEulerBaseSeries alpha lam =
      zpowPS (PowerSeries.C 2 * (PowerSeries.C lam * mersenneExp (1 : K) + 1)⁻¹) alpha := rfl

@[simp]
theorem apostolMersenneEulerBaseSeries_zero (lam : K) :
    apostolMersenneEulerBaseSeries 0 lam = 1 := by
  simp [apostolMersenneEulerBaseSeries_def]

theorem apostolMersenneEulerBaseSeries_one_mul {lam : K} (hlam : lam ≠ -1) :
    apostolMersenneEulerBaseSeries 1 lam *
      (PowerSeries.C lam * mersenneExp (1 : K) + 1) = PowerSeries.C 2 := by
  rw [apostolMersenneEulerBaseSeries_def, zpowPS_one]
  have hconst : PowerSeries.constantCoeff (PowerSeries.C lam * mersenneExp (1 : K) + 1) ≠ 0 := by
    simp only [map_add, map_mul, PowerSeries.constantCoeff_C, constantCoeff_mersenneExp, mul_one,
      map_one]
    intro h
    exact hlam (eq_neg_of_add_eq_zero_left h)
  have hinv := PowerSeries.inv_mul_cancel (PowerSeries.C lam * mersenneExp (1 : K) + 1) hconst
  calc
    PowerSeries.C 2 * (PowerSeries.C lam * mersenneExp (1 : K) + 1)⁻¹ *
        (PowerSeries.C lam * mersenneExp (1 : K) + 1)
      = PowerSeries.C 2 * ((PowerSeries.C lam * mersenneExp (1 : K) + 1)⁻¹ *
          (PowerSeries.C lam * mersenneExp (1 : K) + 1)) := by ring
    _ = PowerSeries.C 2 := by rw [hinv, mul_one]

theorem apostolMersenneEulerBaseSeries_succ [CharZero K] (alpha : ℤ) {lam : K} (hlam : lam ≠ -1) :
    apostolMersenneEulerBaseSeries (alpha + 1) lam =
      apostolMersenneEulerBaseSeries 1 lam * apostolMersenneEulerBaseSeries alpha lam := by
  rw [apostolMersenneEulerBaseSeries_def, apostolMersenneEulerBaseSeries_def,
    apostolMersenneEulerBaseSeries_def]
  have hconst : PowerSeries.constantCoeff
      (PowerSeries.C 2 * (PowerSeries.C lam * mersenneExp (1 : K) + 1)⁻¹) ≠ 0 := by
    simp only [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_inv, map_add,
      constantCoeff_mersenneExp, mul_one, map_one]
    have hlam1 : lam + 1 ≠ 0 := fun h ↦ hlam (eq_neg_of_add_eq_zero_left h)
    exact mul_ne_zero (by norm_num) (inv_ne_zero hlam1)
  rw [zpowPS_add_one hconst, zpowPS_one]

theorem apostolMersenneEulerBaseSeries_mul_denom [CharZero K] (alpha : ℤ) {lam : K}
    (hlam : lam ≠ -1) :
    apostolMersenneEulerBaseSeries alpha lam *
      (PowerSeries.C lam * mersenneExp (1 : K) + 1) =
      PowerSeries.C 2 * apostolMersenneEulerBaseSeries (alpha - 1) lam := by
  have hsucc := apostolMersenneEulerBaseSeries_succ (alpha - 1) hlam
  rw [sub_add_cancel] at hsucc
  calc
    apostolMersenneEulerBaseSeries alpha lam * (PowerSeries.C lam * mersenneExp (1 : K) + 1)
      = (apostolMersenneEulerBaseSeries 1 lam *
          apostolMersenneEulerBaseSeries (alpha - 1) lam) *
          (PowerSeries.C lam * mersenneExp (1 : K) + 1) := by rw [hsucc]
    _ = (apostolMersenneEulerBaseSeries 1 lam *
          (PowerSeries.C lam * mersenneExp (1 : K) + 1)) *
          apostolMersenneEulerBaseSeries (alpha - 1) lam := by ring
    _ = PowerSeries.C 2 * apostolMersenneEulerBaseSeries (alpha - 1) lam := by
          rw [apostolMersenneEulerBaseSeries_one_mul hlam]

/-- Exponential generating power series $\left(\frac{t}{\lambda e_M^t - 1}\right)^\alpha e_M^{xt}$
for Apostol-Mersenne-Bernoulli polynomials. -/
noncomputable def apostolMersenneBernoulliSeries (alpha : ℤ) (lam x : K) : PowerSeries K :=
  apostolMersenneBernoulliBaseSeries alpha lam * mersenneExp x

theorem apostolMersenneBernoulliSeries_def (alpha : ℤ) (lam x : K) :
    apostolMersenneBernoulliSeries alpha lam x =
      apostolMersenneBernoulliBaseSeries alpha lam * mersenneExp x := rfl

@[simp]
theorem apostolMersenneBernoulliSeries_zero_x (alpha : ℤ) (lam : K) :
    apostolMersenneBernoulliSeries alpha lam 0 = apostolMersenneBernoulliBaseSeries alpha lam := by
  simp [apostolMersenneBernoulliSeries_def]

/-- Exponential generating power series $\left(\frac{2}{\lambda e_M^t + 1}\right)^\alpha e_M^{xt}$
for Apostol-Mersenne-Euler polynomials. -/
noncomputable def apostolMersenneEulerSeries (alpha : ℤ) (lam x : K) : PowerSeries K :=
  apostolMersenneEulerBaseSeries alpha lam * mersenneExp x

theorem apostolMersenneEulerSeries_def (alpha : ℤ) (lam x : K) :
    apostolMersenneEulerSeries alpha lam x =
      apostolMersenneEulerBaseSeries alpha lam * mersenneExp x := rfl

@[simp]
theorem apostolMersenneEulerSeries_zero_x (alpha : ℤ) (lam : K) :
    apostolMersenneEulerSeries alpha lam 0 = apostolMersenneEulerBaseSeries alpha lam := by
  simp [apostolMersenneEulerSeries_def]

end GeneratingSeries

section PolynomialsAndNumbers

variable {K : Type*} [Field K]

/-- The $n$-th Apostol-Mersenne-Bernoulli polynomial value $\mathbb{B}_{n,M}^{(\alpha)}(x;\lambda)$,
defined via $\left(\frac{t}{\lambda e_M^t - 1}\right)^\alpha e_M^{xt} =
\sum_{n=0}^\infty \mathbb{B}_{n,M}^{(\alpha)}(x;\lambda)\frac{t^n}{M_n!}$. -/
noncomputable def apostolMersenneBernoulli (n : ℕ) (alpha : ℤ) (lam x : K) : K :=
  qFactorial (2 : K) n * PowerSeries.coeff n (apostolMersenneBernoulliSeries alpha lam x)

theorem apostolMersenneBernoulli_def (n : ℕ) (alpha : ℤ) (lam x : K) :
    apostolMersenneBernoulli n alpha lam x =
      qFactorial (2 : K) n * PowerSeries.coeff n (apostolMersenneBernoulliSeries alpha lam x) :=
  rfl

theorem coeff_apostolMersenneBernoulliSeries [CharZero K] (n : ℕ) (alpha : ℤ) (lam x : K) :
    PowerSeries.coeff n (apostolMersenneBernoulliSeries alpha lam x) =
      apostolMersenneBernoulli n alpha lam x / qFactorial (2 : K) n := by
  rw [apostolMersenneBernoulli_def, mul_div_cancel_left₀ _ (qFactorial_two_ne_zero n)]

/-- The $n$-th Apostol-Mersenne-Euler polynomial value $\mathbb{E}_{n,M}^{(\alpha)}(x;\lambda)$,
defined via $\left(\frac{2}{\lambda e_M^t + 1}\right)^\alpha e_M^{xt} =
\sum_{n=0}^\infty \mathbb{E}_{n,M}^{(\alpha)}(x;\lambda)\frac{t^n}{M_n!}$. -/
noncomputable def apostolMersenneEuler (n : ℕ) (alpha : ℤ) (lam x : K) : K :=
  qFactorial (2 : K) n * PowerSeries.coeff n (apostolMersenneEulerSeries alpha lam x)

theorem apostolMersenneEuler_def (n : ℕ) (alpha : ℤ) (lam x : K) :
    apostolMersenneEuler n alpha lam x =
      qFactorial (2 : K) n * PowerSeries.coeff n (apostolMersenneEulerSeries alpha lam x) :=
  rfl

theorem coeff_apostolMersenneEulerSeries [CharZero K] (n : ℕ) (alpha : ℤ) (lam x : K) :
    PowerSeries.coeff n (apostolMersenneEulerSeries alpha lam x) =
      apostolMersenneEuler n alpha lam x / qFactorial (2 : K) n := by
  rw [apostolMersenneEuler_def, mul_div_cancel_left₀ _ (qFactorial_two_ne_zero n)]

/-- The $n$-th Apostol-Mersenne-Bernoulli number
$\mathbb{B}_{n,M}^{(\alpha)}(\lambda) = \mathbb{B}_{n,M}^{(\alpha)}(0;\lambda)$. -/
noncomputable def apostolMersenneBernoulliNumber (n : ℕ) (alpha : ℤ) (lam : K) : K :=
  apostolMersenneBernoulli n alpha lam 0

theorem apostolMersenneBernoulliNumber_def (n : ℕ) (alpha : ℤ) (lam : K) :
    apostolMersenneBernoulliNumber n alpha lam = apostolMersenneBernoulli n alpha lam 0 := rfl

@[simp]
theorem apostolMersenneBernoulli_zero_x (n : ℕ) (alpha : ℤ) (lam : K) :
    apostolMersenneBernoulli n alpha lam 0 = apostolMersenneBernoulliNumber n alpha lam := rfl

theorem coeff_apostolMersenneBernoulliBaseSeries [CharZero K] (n : ℕ) (alpha : ℤ) (lam : K) :
    PowerSeries.coeff n (apostolMersenneBernoulliBaseSeries alpha lam) =
      apostolMersenneBernoulliNumber n alpha lam / qFactorial (2 : K) n := by
  rw [← apostolMersenneBernoulliSeries_zero_x, coeff_apostolMersenneBernoulliSeries,
    apostolMersenneBernoulli_zero_x]

/-- The $n$-th Apostol-Mersenne-Euler number
$\mathbb{E}_{n,M}^{(\alpha)}(\lambda) = \mathbb{E}_{n,M}^{(\alpha)}(0;\lambda)$. -/
noncomputable def apostolMersenneEulerNumber (n : ℕ) (alpha : ℤ) (lam : K) : K :=
  apostolMersenneEuler n alpha lam 0

theorem apostolMersenneEulerNumber_def (n : ℕ) (alpha : ℤ) (lam : K) :
    apostolMersenneEulerNumber n alpha lam = apostolMersenneEuler n alpha lam 0 := rfl

@[simp]
theorem apostolMersenneEuler_zero_x (n : ℕ) (alpha : ℤ) (lam : K) :
    apostolMersenneEuler n alpha lam 0 = apostolMersenneEulerNumber n alpha lam := rfl

theorem coeff_apostolMersenneEulerBaseSeries [CharZero K] (n : ℕ) (alpha : ℤ) (lam : K) :
    PowerSeries.coeff n (apostolMersenneEulerBaseSeries alpha lam) =
      apostolMersenneEulerNumber n alpha lam / qFactorial (2 : K) n := by
  rw [← apostolMersenneEulerSeries_zero_x, coeff_apostolMersenneEulerSeries,
    apostolMersenneEuler_zero_x]

@[simp]
theorem apostolMersenneBernoulli_order_zero [CharZero K] (n : ℕ) (lam x : K) :
    apostolMersenneBernoulli n 0 lam x = x ^ n := by
  rw [apostolMersenneBernoulli_def, apostolMersenneBernoulliSeries_def,
    apostolMersenneBernoulliBaseSeries_zero, one_mul, coeff_mersenneExp,
    mul_div_cancel₀ _ (qFactorial_two_ne_zero n)]

@[simp]
theorem apostolMersenneEuler_order_zero [CharZero K] (n : ℕ) (lam x : K) :
    apostolMersenneEuler n 0 lam x = x ^ n := by
  rw [apostolMersenneEuler_def, apostolMersenneEulerSeries_def,
    apostolMersenneEulerBaseSeries_zero, one_mul, coeff_mersenneExp,
    mul_div_cancel₀ _ (qFactorial_two_ne_zero n)]

/-- Explicit series representation of the Apostol-Mersenne-Bernoulli polynomials:
$\mathbb{B}_{n,M}^{(\alpha)}(x;\lambda) = \sum_{k=0}^n \binom{n}{k}_M
\mathbb{B}_{k,M}^{(\alpha)}(\lambda)\,x^{n-k}$. -/
theorem apostolMersenneBernoulli_explicit [CharZero K] (n : ℕ) (alpha : ℤ) (lam x : K) :
    apostolMersenneBernoulli n alpha lam x =
      ∑ k ∈ range (n + 1),
        qBinom (2 : K) n k * apostolMersenneBernoulliNumber k alpha lam * x ^ (n - k) := by
  rw [apostolMersenneBernoulli_def, apostolMersenneBernoulliSeries_def, coeff_mul_mersenneExp,
    mul_div_cancel₀ _ (qFactorial_two_ne_zero n)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_apostolMersenneBernoulliBaseSeries,
    div_mul_cancel₀ _ (qFactorial_two_ne_zero k)]

/-- Explicit series representation of the Apostol-Mersenne-Euler polynomials:
$\mathbb{E}_{n,M}^{(\alpha)}(x;\lambda) = \sum_{k=0}^n \binom{n}{k}_M
\mathbb{E}_{k,M}^{(\alpha)}(\lambda)\,x^{n-k}$. -/
theorem apostolMersenneEuler_explicit [CharZero K] (n : ℕ) (alpha : ℤ) (lam x : K) :
    apostolMersenneEuler n alpha lam x =
      ∑ k ∈ range (n + 1),
        qBinom (2 : K) n k * apostolMersenneEulerNumber k alpha lam * x ^ (n - k) := by
  rw [apostolMersenneEuler_def, apostolMersenneEulerSeries_def, coeff_mul_mersenneExp,
    mul_div_cancel₀ _ (qFactorial_two_ne_zero n)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_apostolMersenneEulerBaseSeries,
    div_mul_cancel₀ _ (qFactorial_two_ne_zero k)]

/-- The $n$-th Apostol-Mersenne-Bernoulli polynomial as a polynomial in $K[X]$. -/
noncomputable def apostolMersenneBernoulliPoly (n : ℕ) (alpha : ℤ) (lam : K) : K[X] :=
  ∑ k ∈ range (n + 1),
    Polynomial.monomial (n - k) (qBinom (2 : K) n k * apostolMersenneBernoulliNumber k alpha lam)

theorem apostolMersenneBernoulliPoly_def (n : ℕ) (alpha : ℤ) (lam : K) :
    apostolMersenneBernoulliPoly n alpha lam =
      ∑ k ∈ range (n + 1),
        Polynomial.monomial (n - k)
          (qBinom (2 : K) n k * apostolMersenneBernoulliNumber k alpha lam) :=
  rfl

@[simp]
theorem eval_apostolMersenneBernoulliPoly [CharZero K] (n : ℕ) (alpha : ℤ) (lam x : K) :
    (apostolMersenneBernoulliPoly n alpha lam).eval x =
      apostolMersenneBernoulli n alpha lam x := by
  rw [apostolMersenneBernoulliPoly_def, ← Polynomial.coe_evalRingHom, map_sum,
    apostolMersenneBernoulli_explicit]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

theorem natDegree_apostolMersenneBernoulliPoly_le (n : ℕ) (alpha : ℤ) (lam : K) :
    (apostolMersenneBernoulliPoly n alpha lam).natDegree ≤ n := by
  rw [apostolMersenneBernoulliPoly_def]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun k _ ↦ ?_⟩
  exact le_trans (Polynomial.natDegree_monomial_le _) (Nat.sub_le n k)

/-- The $n$-th Apostol-Mersenne-Euler polynomial as a polynomial in $K[X]$. -/
noncomputable def apostolMersenneEulerPoly (n : ℕ) (alpha : ℤ) (lam : K) : K[X] :=
  ∑ k ∈ range (n + 1),
    Polynomial.monomial (n - k) (qBinom (2 : K) n k * apostolMersenneEulerNumber k alpha lam)

theorem apostolMersenneEulerPoly_def (n : ℕ) (alpha : ℤ) (lam : K) :
    apostolMersenneEulerPoly n alpha lam =
      ∑ k ∈ range (n + 1),
        Polynomial.monomial (n - k) (qBinom (2 : K) n k * apostolMersenneEulerNumber k alpha lam) :=
  rfl

@[simp]
theorem eval_apostolMersenneEulerPoly [CharZero K] (n : ℕ) (alpha : ℤ) (lam x : K) :
    (apostolMersenneEulerPoly n alpha lam).eval x =
      apostolMersenneEuler n alpha lam x := by
  rw [apostolMersenneEulerPoly_def, ← Polynomial.coe_evalRingHom, map_sum,
    apostolMersenneEuler_explicit]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

theorem natDegree_apostolMersenneEulerPoly_le (n : ℕ) (alpha : ℤ) (lam : K) :
    (apostolMersenneEulerPoly n alpha lam).natDegree ≤ n := by
  rw [apostolMersenneEulerPoly_def]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun k _ ↦ ?_⟩
  exact le_trans (Polynomial.natDegree_monomial_le _) (Nat.sub_le n k)

/-- Addition formula for Apostol-Mersenne-Bernoulli polynomials:
$\mathbb{B}_{n,M}^{(\alpha)}(x +_M y;\lambda) = \sum_{k=0}^n \binom{n}{k}_M
\mathbb{B}_{k,M}^{(\alpha)}(x;\lambda)\,y^{n-k}$. -/
theorem apostolMersenneBernoulli_add [CharZero K] (n : ℕ) (alpha : ℤ) (lam x y : K) :
    mersenneAddEval (apostolMersenneBernoulliPoly n alpha lam) x y =
      ∑ k ∈ range (n + 1),
        qBinom (2 : K) n k * apostolMersenneBernoulli k alpha lam x * y ^ (n - k) := by
  have hser : apostolMersenneBernoulliSeries alpha lam x * mersenneExp y =
      apostolMersenneBernoulliBaseSeries alpha lam *
        PowerSeries.mk fun m ↦ mersenneAddPow x y m / qFactorial (2 : K) m := by
    rw [apostolMersenneBernoulliSeries_def, mul_assoc, mersenneExp_mul_mersenneExp]
  have hcoeff := congrArg (fun F ↦ qFactorial (2 : K) n * PowerSeries.coeff n F) hser
  rw [coeff_mul_mersenneExp, mul_div_cancel₀ _ (qFactorial_two_ne_zero n)] at hcoeff
  have hrhs : qFactorial (2 : K) n *
      PowerSeries.coeff n (apostolMersenneBernoulliBaseSeries alpha lam *
        PowerSeries.mk fun m ↦ mersenneAddPow x y m / qFactorial (2 : K) m) =
      mersenneAddEval (apostolMersenneBernoulliPoly n alpha lam) x y := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mersenneAddEval_eq_sum_range _ _ _
        (Nat.lt_succ_of_le (natDegree_apostolMersenneBernoulliPoly_le n alpha lam)),
      ← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.sub_sub_self hkn]
    rw [coeff_apostolMersenneBernoulliBaseSeries, PowerSeries.coeff_mk,
      apostolMersenneBernoulliPoly_def, ← Polynomial.lcoeff_apply, map_sum,
      Finset.sum_eq_single (n - k)]
    · simp only [Polynomial.lcoeff_apply, Nat.sub_sub_self hkn, Polynomial.coeff_monomial_same]
      rw [qBinom_sub_self (2 : K) hkn, qBinom_two_eq_div hkn]
      have hfk : qFactorial (2 : K) k ≠ 0 := qFactorial_two_ne_zero k
      have hfnk : qFactorial (2 : K) (n - k) ≠ 0 := qFactorial_two_ne_zero (n - k)
      have hfn : qFactorial (2 : K) n ≠ 0 := qFactorial_two_ne_zero n
      field_simp [hfk, hfnk, hfn]
    · intro j hj hjk
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : n - j ≠ k := by omega
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hsub]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n k)))
  rw [hrhs] at hcoeff
  refine hcoeff.symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [coeff_apostolMersenneBernoulliSeries,
    div_mul_cancel₀ _ (qFactorial_two_ne_zero k)]

/-- Addition formula for Apostol-Mersenne-Euler polynomials:
$\mathbb{E}_{n,M}^{(\alpha)}(x +_M y;\lambda) = \sum_{k=0}^n \binom{n}{k}_M
\mathbb{E}_{k,M}^{(\alpha)}(x;\lambda)\,y^{n-k}$. -/
theorem apostolMersenneEuler_add [CharZero K] (n : ℕ) (alpha : ℤ) (lam x y : K) :
    mersenneAddEval (apostolMersenneEulerPoly n alpha lam) x y =
      ∑ k ∈ range (n + 1),
        qBinom (2 : K) n k * apostolMersenneEuler k alpha lam x * y ^ (n - k) := by
  have hser : apostolMersenneEulerSeries alpha lam x * mersenneExp y =
      apostolMersenneEulerBaseSeries alpha lam *
        PowerSeries.mk fun m ↦ mersenneAddPow x y m / qFactorial (2 : K) m := by
    rw [apostolMersenneEulerSeries_def, mul_assoc, mersenneExp_mul_mersenneExp]
  have hcoeff := congrArg (fun F ↦ qFactorial (2 : K) n * PowerSeries.coeff n F) hser
  rw [coeff_mul_mersenneExp, mul_div_cancel₀ _ (qFactorial_two_ne_zero n)] at hcoeff
  have hrhs : qFactorial (2 : K) n *
      PowerSeries.coeff n (apostolMersenneEulerBaseSeries alpha lam *
        PowerSeries.mk fun m ↦ mersenneAddPow x y m / qFactorial (2 : K) m) =
      mersenneAddEval (apostolMersenneEulerPoly n alpha lam) x y := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mersenneAddEval_eq_sum_range _ _ _
        (Nat.lt_succ_of_le (natDegree_apostolMersenneEulerPoly_le n alpha lam)),
      ← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.sub_sub_self hkn]
    rw [coeff_apostolMersenneEulerBaseSeries, PowerSeries.coeff_mk,
      apostolMersenneEulerPoly_def, ← Polynomial.lcoeff_apply, map_sum,
      Finset.sum_eq_single (n - k)]
    · simp only [Polynomial.lcoeff_apply, Nat.sub_sub_self hkn, Polynomial.coeff_monomial_same]
      rw [qBinom_sub_self (2 : K) hkn, qBinom_two_eq_div hkn]
      have hfk : qFactorial (2 : K) k ≠ 0 := qFactorial_two_ne_zero k
      have hfnk : qFactorial (2 : K) (n - k) ≠ 0 := qFactorial_two_ne_zero (n - k)
      have hfn : qFactorial (2 : K) n ≠ 0 := qFactorial_two_ne_zero n
      field_simp [hfk, hfnk, hfn]
    · intro j hj hjk
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : n - j ≠ k := by omega
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hsub]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n k)))
  rw [hrhs] at hcoeff
  refine hcoeff.symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [coeff_apostolMersenneEulerSeries,
    div_mul_cancel₀ _ (qFactorial_two_ne_zero k)]

/-- Specialization of the addition formula at $y = 1$ for Apostol-Mersenne-Bernoulli
polynomials: $\mathbb{B}_{n,M}^{(\alpha)}(x +_M 1;\lambda) = \sum_{k=0}^n \binom{n}{k}_M
\mathbb{B}_{k,M}^{(\alpha)}(x;\lambda)$. -/
theorem apostolMersenneBernoulli_add_one [CharZero K] (n : ℕ) (alpha : ℤ) (lam x : K) :
    mersenneAddEval (apostolMersenneBernoulliPoly n alpha lam) x 1 =
      ∑ k ∈ range (n + 1), qBinom (2 : K) n k * apostolMersenneBernoulli k alpha lam x := by
  rw [apostolMersenneBernoulli_add]
  refine Finset.sum_congr rfl fun k _ ↦ by simp

/-- Specialization of the addition formula at $y = 1$ for Apostol-Mersenne-Euler
polynomials: $\mathbb{E}_{n,M}^{(\alpha)}(x +_M 1;\lambda) = \sum_{k=0}^n \binom{n}{k}_M
\mathbb{E}_{k,M}^{(\alpha)}(x;\lambda)$. -/
theorem apostolMersenneEuler_add_one [CharZero K] (n : ℕ) (alpha : ℤ) (lam x : K) :
    mersenneAddEval (apostolMersenneEulerPoly n alpha lam) x 1 =
      ∑ k ∈ range (n + 1), qBinom (2 : K) n k * apostolMersenneEuler k alpha lam x := by
  rw [apostolMersenneEuler_add]
  refine Finset.sum_congr rfl fun k _ ↦ by simp

/-- Difference equation for Apostol-Mersenne-Bernoulli polynomials:
$\lambda \mathbb{B}_{n,M}^{(\alpha)}(x +_M 1;\lambda) - \mathbb{B}_{n,M}^{(\alpha)}(x;\lambda) =
M_n \mathbb{B}_{n-1,M}^{(\alpha-1)}(x;\lambda)$ for $n \ge 1$. -/
theorem apostolMersenneBernoulli_diff [CharZero K] {n : ℕ} (hn : 1 ≤ n) {alpha : ℤ} {lam : K}
    (hadm : lam = 1 ∨ 1 ≤ alpha) (x : K) :
    lam * mersenneAddEval (apostolMersenneBernoulliPoly n alpha lam) x 1 -
      apostolMersenneBernoulli n alpha lam x =
      qInt (2 : K) n * apostolMersenneBernoulli (n - 1) (alpha - 1) lam x := by
  have hser : PowerSeries.C lam * (apostolMersenneBernoulliSeries alpha lam x * mersenneExp 1) -
      apostolMersenneBernoulliSeries alpha lam x =
      PowerSeries.X * apostolMersenneBernoulliSeries (alpha - 1) lam x := by
    calc
      PowerSeries.C lam * (apostolMersenneBernoulliSeries alpha lam x * mersenneExp 1) -
          apostolMersenneBernoulliSeries alpha lam x
        = (apostolMersenneBernoulliBaseSeries alpha lam *
            (PowerSeries.C lam * mersenneExp 1 - 1)) * mersenneExp x := by
          rw [apostolMersenneBernoulliSeries_def]
          ring
      _ = PowerSeries.X * apostolMersenneBernoulliSeries (alpha - 1) lam x := by
          rw [apostolMersenneBernoulliBaseSeries_mul_denom hadm,
            apostolMersenneBernoulliSeries_def]
          ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hcoeff := congrArg (fun F ↦ qFactorial (2 : K) (m + 1) * PowerSeries.coeff (m + 1) F) hser
  rw [map_sub, PowerSeries.coeff_C_mul, coeff_mul_mersenneExp,
    coeff_apostolMersenneBernoulliSeries, PowerSeries.coeff_succ_X_mul,
    coeff_apostolMersenneBernoulliSeries] at hcoeff
  have hleft : qFactorial (2 : K) (m + 1) *
      (lam * ((∑ k ∈ range (m + 1 + 1),
          qBinom (2 : K) (m + 1) k *
            (PowerSeries.coeff k (apostolMersenneBernoulliSeries alpha lam x) *
              qFactorial (2 : K) k) * (1 : K) ^ (m + 1 - k)) /
        qFactorial (2 : K) (m + 1)) -
        apostolMersenneBernoulli (m + 1) alpha lam x / qFactorial (2 : K) (m + 1)) =
      lam * mersenneAddEval (apostolMersenneBernoulliPoly (m + 1) alpha lam) x 1 -
        apostolMersenneBernoulli (m + 1) alpha lam x := by
    have hfn := qFactorial_two_ne_zero (K := K) (m + 1)
    rw [mul_sub, mul_left_comm (qFactorial (2 : K) (m + 1)) lam, mul_div_cancel₀ _ hfn,
      mul_div_cancel₀ _ hfn, apostolMersenneBernoulli_add_one]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_apostolMersenneBernoulliSeries, div_mul_cancel₀ _ (qFactorial_two_ne_zero k)]
    ring
  have hright : qFactorial (2 : K) (m + 1) *
      (apostolMersenneBernoulli m (alpha - 1) lam x / qFactorial (2 : K) m) =
      qInt (2 : K) (m + 1) * apostolMersenneBernoulli m (alpha - 1) lam x := by
    rw [qFactorial_succ]
    have hfm := qFactorial_two_ne_zero (K := K) m
    field_simp [hfm]
  rw [hleft, hright] at hcoeff
  simpa using hcoeff

/-- Difference equation for Apostol-Mersenne-Euler polynomials:
$\lambda \mathbb{E}_{n,M}^{(\alpha)}(x +_M 1;\lambda) + \mathbb{E}_{n,M}^{(\alpha)}(x;\lambda) =
2 \mathbb{E}_{n,M}^{(\alpha-1)}(x;\lambda)$. -/
theorem apostolMersenneEuler_diff [CharZero K] (n : ℕ) (alpha : ℤ) {lam : K} (hlam : lam ≠ -1)
    (x : K) :
    lam * mersenneAddEval (apostolMersenneEulerPoly n alpha lam) x 1 +
      apostolMersenneEuler n alpha lam x =
      2 * apostolMersenneEuler n (alpha - 1) lam x := by
  have hser : PowerSeries.C lam * (apostolMersenneEulerSeries alpha lam x * mersenneExp 1) +
      apostolMersenneEulerSeries alpha lam x =
      PowerSeries.C 2 * apostolMersenneEulerSeries (alpha - 1) lam x := by
    calc
      PowerSeries.C lam * (apostolMersenneEulerSeries alpha lam x * mersenneExp 1) +
          apostolMersenneEulerSeries alpha lam x
        = (apostolMersenneEulerBaseSeries alpha lam *
            (PowerSeries.C lam * mersenneExp 1 + 1)) * mersenneExp x := by
          rw [apostolMersenneEulerSeries_def]
          ring
      _ = PowerSeries.C 2 * apostolMersenneEulerSeries (alpha - 1) lam x := by
          rw [apostolMersenneEulerBaseSeries_mul_denom alpha hlam,
            apostolMersenneEulerSeries_def]
          ring
  have hcoeff := congrArg (fun F ↦ qFactorial (2 : K) n * PowerSeries.coeff n F) hser
  rw [map_add, PowerSeries.coeff_C_mul, coeff_mul_mersenneExp,
    coeff_apostolMersenneEulerSeries, PowerSeries.coeff_C_mul,
    coeff_apostolMersenneEulerSeries] at hcoeff
  have hfn := qFactorial_two_ne_zero (K := K) n
  rw [mul_add, mul_left_comm (qFactorial (2 : K) n) lam, mul_div_cancel₀ _ hfn,
    mul_div_cancel₀ _ hfn, mul_left_comm (qFactorial (2 : K) n) 2, mul_div_cancel₀ _ hfn] at hcoeff
  rw [apostolMersenneEuler_add_one]
  refine Eq.trans ?_ hcoeff
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_apostolMersenneEulerSeries, div_mul_cancel₀ _ (qFactorial_two_ne_zero k)]
  ring

/-- Order-1 difference identity for Apostol-Mersenne-Bernoulli polynomials:
$\lambda \mathbb{B}_{n+1,M}^{(1)}(x +_M 1;\lambda) - \mathbb{B}_{n+1,M}^{(1)}(x;\lambda) =
M_{n+1} x^n$. -/
theorem apostolMersenneBernoulli_one_diff [CharZero K] (n : ℕ) (lam x : K) :
    lam * mersenneAddEval (apostolMersenneBernoulliPoly (n + 1) 1 lam) x 1 -
      apostolMersenneBernoulli (n + 1) 1 lam x =
      qInt (2 : K) (n + 1) * x ^ n := by
  have hadm : lam = 1 ∨ (1 : ℤ) ≤ 1 := Or.inr le_rfl
  have h := apostolMersenneBernoulli_diff (Nat.succ_pos n) hadm x
  simpa using h

/-- Order-1 difference identity for Apostol-Mersenne-Euler polynomials:
$\lambda \mathbb{E}_{n,M}^{(1)}(x +_M 1;\lambda) + \mathbb{E}_{n,M}^{(1)}(x;\lambda) = 2 x^n$. -/
theorem apostolMersenneEuler_one_diff [CharZero K] (n : ℕ) {lam : K} (hlam : lam ≠ -1) (x : K) :
    lam * mersenneAddEval (apostolMersenneEulerPoly n 1 lam) x 1 +
      apostolMersenneEuler n 1 lam x = 2 * x ^ n := by
  have h := apostolMersenneEuler_diff n 1 hlam x
  simpa using h

/-- Recurrence relation for Apostol-Mersenne-Bernoulli numbers (corrected from eq. (3.11) of the
source preprint by retaining the $k = n+1$ boundary term $(1 - \lambda)\mathbb{B}_{n+1,M}^{(\alpha)}
(\lambda)$):
$\lambda \sum_{k=0}^n \binom{n+1}{k}_M \mathbb{B}_{k,M}^{(\alpha)}(\lambda) =
M_{n+1} \mathbb{B}_{n,M}^{(\alpha-1)}(\lambda) + (1 - \lambda)\mathbb{B}_{n+1,M}^{(\alpha)}
(\lambda)$. -/
theorem apostolMersenneBernoulliNumber_recurrence [CharZero K] (n : ℕ) {alpha : ℤ} {lam : K}
    (hadm : lam = 1 ∨ 1 ≤ alpha) :
    lam * ∑ k ∈ range (n + 1),
      qBinom (2 : K) (n + 1) k * apostolMersenneBernoulliNumber k alpha lam =
      qInt (2 : K) (n + 1) * apostolMersenneBernoulliNumber n (alpha - 1) lam +
        (1 - lam) * apostolMersenneBernoulliNumber (n + 1) alpha lam := by
  have hdiff := apostolMersenneBernoulli_diff (Nat.succ_pos n) hadm (0 : K)
  rw [apostolMersenneBernoulli_add_one, Finset.sum_range_succ] at hdiff
  simp only [apostolMersenneBernoulli_zero_x, qBinom_self, one_mul, Nat.succ_eq_add_one,
    Nat.add_sub_cancel, mul_add] at hdiff
  have h1 : lam * ∑ k ∈ range (n + 1),
      qBinom (2 : K) (n + 1) k * apostolMersenneBernoulliNumber k alpha lam =
      qInt (2 : K) (n + 1) * apostolMersenneBernoulliNumber n (alpha - 1) lam +
        (apostolMersenneBernoulliNumber (n + 1) alpha lam -
          lam * apostolMersenneBernoulliNumber (n + 1) alpha lam) := by
    linear_combination hdiff
  rw [h1]
  ring

/-- Recurrence relation for Apostol-Mersenne-Euler numbers:
$\lambda \sum_{k=0}^n \binom{n}{k}_M \mathbb{E}_{k,M}^{(\alpha)}(\lambda) +
\mathbb{E}_{n,M}^{(\alpha)}(\lambda) = 2 \mathbb{E}_{n,M}^{(\alpha-1)}(\lambda)$. -/
theorem apostolMersenneEulerNumber_recurrence [CharZero K] (n : ℕ) (alpha : ℤ) {lam : K}
    (hlam : lam ≠ -1) :
    lam * ∑ k ∈ range (n + 1),
      qBinom (2 : K) n k * apostolMersenneEulerNumber k alpha lam +
      apostolMersenneEulerNumber n alpha lam =
      2 * apostolMersenneEulerNumber n (alpha - 1) lam := by
  have hdiff := apostolMersenneEuler_diff n alpha hlam (0 : K)
  rw [apostolMersenneEuler_add_one] at hdiff
  simpa only [apostolMersenneEuler_zero_x] using hdiff

end PolynomialsAndNumbers

end Papers.arxiv_2606_28400
