module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Right edge rates
   of the zeros of $\widetildeΞ_n$ and $\widetildeΛ_n$", arXiv:2604.25970 (v1),
   https://arxiv.org/abs/2604.25970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.Combinatorics.Derangements.ParametrizedEulerian

/-!
# Type A and Type B Eulerian Polynomials and First Coefficients

This module defines the univariate Eulerian polynomials of type B, $B_m(X) \in R[X]$, establishes
their generating power series identity
$$
  (1 - X)^{m + 1} \sum_{k = 0}^{\infty} (2k + 1)^m X^k = B_m(X),
$$
proves palindromic self-reciprocity of $B_m(X)$, and evaluates the first non-constant coefficient
$[X^1] A_m(X) = 2^m - m - 1$ for type A (`Polynomial.hirzebruchEulerianPoly`) and
$[X^1] B_m(X) = 3^m - (m + 1)$ for type B.

## Main declarations

* `Papers.arxiv_2604_25970.typeBEulerianPoly`: recursive definition of the type B Eulerian
  polynomial $B_m(X) \in R[X]$ over any ring $R$.
* `Papers.arxiv_2604_25970.typeBEulerianPoly_eq_two_pow_mul_parametrizedEulerianPoly`:
  identification $B_m(X) = 2^m P_m(X; 1/2)$ over fields of characteristic $\ne 2$.
* `Papers.arxiv_2604_25970.one_sub_X_pow_mul_sum_odd_pow`: formal power series identity
  $(1 - X)^{m + 1} \sum_{k=0}^\infty (2k+1)^m X^k = B_m(X)$.
* `Papers.arxiv_2604_25970.coeff_one_hirzebruchEulerianPoly`: formula
  $[X^1] A_m(X) = 2^m - m - 1$.
* `Papers.arxiv_2604_25970.coeff_one_typeBEulerianPoly`: formula
  $[X^1] B_m(X) = 3^m - (m + 1)$.
* `Papers.arxiv_2604_25970.coeff_typeBEulerianPoly_sub`: palindromic symmetry of the coefficients
  of $B_m(X)$.

## Source correspondence

- `article5.tex` (`arXiv:2604.25970v1`):
  - Section 1, Lemma 1.3 (Eqs. (1.3)–(1.4)): `coeff_one_hirzebruchEulerianPoly`,
    `eulerianNumber_one_eq`, `coeff_one_typeBEulerianPoly`,
    `one_sub_X_pow_mul_sum_odd_pow`.
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2604_25970

/-! ### Type B Eulerian polynomials -/

section TypeBDefinition

variable (R : Type*) [Ring R]

/-- The univariate Eulerian polynomial of type B, $B_m(X) \in R[X]$, defined recursively by
$B_0(X) = 1$ and $B_{m+1}(X) = (1 + (2m + 1) X) B_m(X) + 2 X (1 - X) B_m'(X)$. -/
noncomputable def typeBEulerianPoly : ℕ → R[X]
  | 0 => 1
  | m + 1 =>
    (1 + Polynomial.C ((2 * m + 1 : ℕ) : R) * Polynomial.X) * typeBEulerianPoly m +
      2 * Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (typeBEulerianPoly m)

/-- Definitional expansion of `typeBEulerianPoly`. -/
theorem typeBEulerianPoly_def (m : ℕ) :
    typeBEulerianPoly R m = match m with
      | 0 => 1
      | k + 1 =>
        (1 + Polynomial.C ((2 * k + 1 : ℕ) : R) * Polynomial.X) * typeBEulerianPoly R k +
          2 * Polynomial.X * (1 - Polynomial.X) *
            Polynomial.derivative (typeBEulerianPoly R k) := by
  cases m
  · exact typeBEulerianPoly.eq_1 R
  · exact typeBEulerianPoly.eq_2 R _

/-- Base evaluation $B_0(X) = 1$. -/
@[simp, grind =] theorem typeBEulerianPoly_zero : typeBEulerianPoly R 0 = 1 :=
  typeBEulerianPoly.eq_1 R

/-- Step recurrence for `typeBEulerianPoly`. -/
theorem typeBEulerianPoly_succ (m : ℕ) :
    typeBEulerianPoly R (m + 1) =
      (1 + Polynomial.C ((2 * m + 1 : ℕ) : R) * Polynomial.X) * typeBEulerianPoly R m +
        2 * Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (typeBEulerianPoly R m) :=
  typeBEulerianPoly.eq_2 R m

/-- Explicit evaluation $B_1(X) = 1 + X$. -/
theorem typeBEulerianPoly_one : typeBEulerianPoly R 1 = 1 + Polynomial.X := by
  rw [typeBEulerianPoly_succ, typeBEulerianPoly_zero]
  simp

end TypeBDefinition

section TypeBSmall

variable (R : Type*) [CommRing R]

/-- Explicit evaluation $B_2(X) = 1 + 6X + X^2$. -/
theorem typeBEulerianPoly_two :
    typeBEulerianPoly R 2 = 1 + 6 * Polynomial.X + Polynomial.X ^ 2 := by
  rw [typeBEulerianPoly_succ, typeBEulerianPoly_one]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat, map_ofNat, Polynomial.derivative_add,
    Polynomial.derivative_one, Polynomial.derivative_X, zero_add]
  ring

/-- Explicit evaluation $B_3(X) = 1 + 23X + 23X^2 + X^3$. -/
theorem typeBEulerianPoly_three :
    typeBEulerianPoly R 3 = 1 + 23 * Polynomial.X + 23 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [typeBEulerianPoly_succ, typeBEulerianPoly_two]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat, map_ofNat, Polynomial.derivative_add,
    Polynomial.derivative_one, Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul,
    Polynomial.derivative_X, mul_one, zero_add, Polynomial.derivative_X_pow, Nat.cast_ofNat]
  ring

end TypeBSmall

section TypeBProperties

variable {R : Type*} [CommRing R]

/-- Base-change functoriality of `typeBEulerianPoly` under ring homomorphisms. -/
theorem map_typeBEulerianPoly {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ) :
    (typeBEulerianPoly R m).map f = typeBEulerianPoly S m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [typeBEulerianPoly_succ, typeBEulerianPoly_succ]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_ofNat, ← Polynomial.derivative_map, ih]
    rw [Polynomial.map_C, map_natCast f (2 * m + 1)]

/-- Coefficient-wise recurrence for `typeBEulerianPoly`. -/
theorem coeff_succ_typeBEulerianPoly_succ (m k : ℕ) :
    (typeBEulerianPoly R (m + 1)).coeff (k + 1) =
      (2 * (k : R) + 3) * (typeBEulerianPoly R m).coeff (k + 1) +
        (2 * (m : R) - 2 * (k : R) + 1) * (typeBEulerianPoly R m).coeff k := by
  rw [typeBEulerianPoly_succ, Polynomial.coeff_add]
  have h1 :
      ((1 + Polynomial.C ((2 * m + 1 : ℕ) : R) * Polynomial.X) * typeBEulerianPoly R m).coeff
        (k + 1) =
      (typeBEulerianPoly R m).coeff (k + 1) +
        (2 * (m : R) + 1) * (typeBEulerianPoly R m).coeff k := by
    rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have h2 :
      (2 * Polynomial.X * (1 - Polynomial.X) *
        Polynomial.derivative (typeBEulerianPoly R m)).coeff (k + 1) =
      2 * ((k : R) + 1) * (typeBEulerianPoly R m).coeff (k + 1) -
        2 * (k : R) * (typeBEulerianPoly R m).coeff k := by
    have hexp :
        2 * Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (typeBEulerianPoly R m) =
          Polynomial.C (2 : R) * (Polynomial.X * Polynomial.derivative (typeBEulerianPoly R m)) -
            Polynomial.C (2 : R) *
              (Polynomial.X * (Polynomial.X * Polynomial.derivative (typeBEulerianPoly R m))) := by
      simp only [map_ofNat]
      ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    cases k with
    | zero => simp
    | succ k' =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast
      ring
  rw [h1, h2]
  ring

/-- Constant term of $B_m(X)$ equals $1$ for all $m \in \mathbb{N}$. -/
@[simp, grind =] theorem coeff_zero_typeBEulerianPoly (m : ℕ) :
    (typeBEulerianPoly R m).coeff 0 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [typeBEulerianPoly_succ]
    simp [ih]

/-- Evaluation $B_m(0) = 1$ for all $m \in \mathbb{N}$. -/
@[simp, grind =] theorem eval_zero_typeBEulerianPoly (m : ℕ) :
    (typeBEulerianPoly R m).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_typeBEulerianPoly]

/-- Evaluation $B_m(1) = 2^m m!$ for all $m \in \mathbb{N}$. -/
theorem eval_one_typeBEulerianPoly (m : ℕ) :
    (typeBEulerianPoly R m).eval 1 = (2 : R) ^ m * (m.factorial : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [typeBEulerianPoly_succ]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, mul_one, sub_self, mul_zero, zero_mul, add_zero, ih]
    rw [Nat.factorial_succ]
    push_cast
    ring

/-- Coefficients of $B_m(X)$ vanish above degree $m$. -/
theorem coeff_typeBEulerianPoly_eq_zero_of_gt {m k : ℕ} (hmk : m < k) :
    (typeBEulerianPoly R m).coeff k = 0 := by
  induction m generalizing k with
  | zero =>
    rw [typeBEulerianPoly_zero, Polynomial.coeff_one]
    simp [Nat.ne_of_gt hmk]
  | succ m ih =>
    rcases k with _ | k
    · omega
    · rw [coeff_succ_typeBEulerianPoly_succ, ih (by omega), ih (by omega)]
      simp

/-- Degree upper bound `(typeBEulerianPoly R m).natDegree ≤ m`. -/
theorem natDegree_typeBEulerianPoly_le (m : ℕ) : (typeBEulerianPoly R m).natDegree ≤ m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  exact coeff_typeBEulerianPoly_eq_zero_of_gt hk

/-- Leading coefficient `(typeBEulerianPoly R m).coeff m = 1`. -/
@[simp, grind =] theorem coeff_self_typeBEulerianPoly (m : ℕ) :
    (typeBEulerianPoly R m).coeff m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [coeff_succ_typeBEulerianPoly_succ,
      coeff_typeBEulerianPoly_eq_zero_of_gt (Nat.lt_succ_self m), ih]
    simp only [mul_zero, zero_add, sub_self]
    ring

/-- Over any nontrivial commutative ring $R$, $B_m(X)$ is monic of degree $m$. -/
theorem monic_typeBEulerianPoly [Nontrivial R] (m : ℕ) : (typeBEulerianPoly R m).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff]
  have hdeg : (typeBEulerianPoly R m).natDegree = m := by
    refine le_antisymm (natDegree_typeBEulerianPoly_le m) ?_
    exact Polynomial.le_natDegree_of_ne_zero
      (by rw [coeff_self_typeBEulerianPoly]; exact one_ne_zero)
  rw [hdeg, coeff_self_typeBEulerianPoly]

/-- Over any nontrivial commutative ring $R$, `(typeBEulerianPoly R m).natDegree = m`. -/
@[simp, grind =] theorem natDegree_typeBEulerianPoly [Nontrivial R] (m : ℕ) :
    (typeBEulerianPoly R m).natDegree = m := by
  refine le_antisymm (natDegree_typeBEulerianPoly_le m) ?_
  exact Polynomial.le_natDegree_of_ne_zero
    (by rw [coeff_self_typeBEulerianPoly]; exact one_ne_zero)

/-- Over any nontrivial commutative ring $R$, $B_m(X) \ne 0$. -/
theorem typeBEulerianPoly_ne_zero [Nontrivial R] (m : ℕ) : typeBEulerianPoly R m ≠ 0 :=
  (monic_typeBEulerianPoly m).ne_zero

/-- Palindromic symmetry of the coefficients of $B_m(X)$: for $k \le m$,
$[X^{m - k}] B_m(X) = [X^k] B_m(X)$. -/
theorem coeff_typeBEulerianPoly_sub {m k : ℕ} (hk : k ≤ m) :
    (typeBEulerianPoly R m).coeff (m - k) = (typeBEulerianPoly R m).coeff k := by
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ m ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · rcases eq_or_lt_of_le hk with rfl | hklt
      · simp
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        obtain ⟨r, hr⟩ : ∃ r, m - j = r + 1 := ⟨m - j - 1, by omega⟩
        have hsub : m + 1 - (j + 1) = r + 1 := by omega
        rw [hsub, coeff_succ_typeBEulerianPoly_succ, coeff_succ_typeBEulerianPoly_succ]
        have hr1 : r + 1 ≤ m := by omega
        have hr0 : r ≤ m := by omega
        have hj1 : j + 1 ≤ m := by omega
        have hj0 : j ≤ m := by omega
        have ih1 : (typeBEulerianPoly R m).coeff (r + 1) = (typeBEulerianPoly R m).coeff j := by
          have := ih hj0
          rwa [hr] at this
        have ih2 : (typeBEulerianPoly R m).coeff r = (typeBEulerianPoly R m).coeff (j + 1) := by
          have := ih hj1
          have hr' : m - (j + 1) = r := by omega
          rwa [hr'] at this
        rw [ih1, ih2]
        have hcast : (r : R) + (j : R) + 1 = (m : R) := by
          have hnat : r + j + 1 = m := by omega
          simpa only [Nat.cast_add, Nat.cast_one] using congr_arg (Nat.cast : ℕ → R) hnat
        linear_combination
          (2 * ((typeBEulerianPoly R m).coeff j - (typeBEulerianPoly R m).coeff (j + 1))) * hcast

/-- Functional self-reciprocity $X^m B_m(1/X) = B_m(X)$ evaluated at a unit `u : Rˣ`. -/
theorem pow_mul_eval_unit_inv_typeBEulerianPoly (m : ℕ) (u : Rˣ) :
    (u : R) ^ m * (typeBEulerianPoly R m).eval ((u⁻¹ : Rˣ) : R) =
      (typeBEulerianPoly R m).eval (u : R) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_typeBEulerianPoly_le m)),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_typeBEulerianPoly_le m)),
    Finset.mul_sum]
  symm
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hsub : m + 1 - 1 - k = m - k := by omega
  rw [hsub, coeff_typeBEulerianPoly_sub hkm]
  have hpow : (u : R) ^ m * ((u⁻¹ : Rˣ) : R) ^ k = (u : R) ^ (m - k) := by
    have hunits : u ^ m * u⁻¹ ^ k = u ^ (m - k) := by
      rw [inv_pow, ← zpow_natCast u m, ← zpow_natCast u k, ← zpow_sub, ← zpow_natCast u (m - k)]
      congr 1
      omega
    simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val hunits
  calc
    (typeBEulerianPoly R m).coeff k * (u : R) ^ (m - k)
      = (typeBEulerianPoly R m).coeff k * ((u : R) ^ m * ((u⁻¹ : Rˣ) : R) ^ k) := by
        rw [hpow]
    _ = (u : R) ^ m * ((typeBEulerianPoly R m).coeff k * ((u⁻¹ : Rˣ) : R) ^ k) := by
        ring

end TypeBProperties

/-! ### Bridge to `parametrizedEulerianPoly` and formal power series -/

section PowerSeriesAndBridge

/-- Over any field `K` of characteristic not equal to `2` (`Invertible (2 : K)`), the type B
Eulerian polynomial satisfies $B_m(X) = 2^m P_m(X; 1/2)$. -/
theorem typeBEulerianPoly_eq_two_pow_mul_parametrizedEulerianPoly
    (K : Type*) [Field K] [Invertible (2 : K)] (m : ℕ) :
    typeBEulerianPoly K m =
      Polynomial.C ((2 : K) ^ m) * Polynomial.parametrizedEulerianPoly K m (1 / 2) := by
  have htwo : (2 : K) ≠ 0 := Invertible.ne_zero (2 : K)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [typeBEulerianPoly_succ, Polynomial.parametrizedEulerianPoly_succ, ih]
    simp only [Polynomial.derivative_C_mul]
    have hcoeff1 :
        Polynomial.C ((2 : K) ^ (m + 1)) *
          (Polynomial.C (1 / 2 : K) + Polynomial.C ((m : K) + 1 - 1 / 2) * Polynomial.X) =
        (1 + Polynomial.C ((2 * m + 1 : ℕ) : K) * Polynomial.X) *
          Polynomial.C ((2 : K) ^ m) := by
      ext k
      rcases k with _ | _ | k
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_zero,
          Polynomial.coeff_X_zero, mul_zero, add_zero, Polynomial.coeff_one, ite_true,
          Polynomial.coeff_mul_C, pow_succ]
        field_simp [htwo]
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_succ,
          Polynomial.coeff_mul_X, Polynomial.coeff_C_zero, zero_add, Polynomial.coeff_one,
          Nat.succ_ne_self, ite_false, Polynomial.coeff_mul_C, pow_succ]
        push_cast
        field_simp [htwo]
        ring
      · simp [-map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
          Polynomial.coeff_mul_X, Polynomial.coeff_one]
    rw [← mul_assoc ((1 + Polynomial.C ((2 * m + 1 : ℕ) : K) * Polynomial.X)), ← hcoeff1]
    simp only [pow_succ, map_mul, map_ofNat]
    ring

private noncomputable def eulerDeriv {R : Type*} [CommRing R] (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n : R) * PowerSeries.coeff n f

private lemma coeff_eulerDeriv {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (eulerDeriv f) = (n : R) * PowerSeries.coeff n f :=
  PowerSeries.coeff_mk n _

private lemma eulerDeriv_mul {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    eulerDeriv (f * g) = eulerDeriv f * g + f * eulerDeriv g := by
  ext n
  simp only [coeff_eulerDeriv, map_add, PowerSeries.coeff_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum : ((ij.1 + ij.2 : ℕ) : R) = (ij.1 : R) + (ij.2 : R) := Nat.cast_add ij.1 ij.2
  rw [← Finset.mem_antidiagonal.mp hij, hsum]
  ring

private lemma eulerDeriv_coe_polynomial {R : Type*} [CommRing R] (P : R[X]) :
    eulerDeriv (P : R⟦X⟧) = ((Polynomial.X * Polynomial.derivative P : R[X]) : R⟦X⟧) := by
  ext n
  rw [coeff_eulerDeriv, Polynomial.coeff_coe, Polynomial.coeff_coe]
  cases n with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

private lemma eulerDeriv_one_sub_X_pow {R : Type*} [CommRing R] (m : ℕ) :
    eulerDeriv ((1 - PowerSeries.X : R⟦X⟧) ^ (m + 1)) =
      -PowerSeries.C ((m : R) + 1) * PowerSeries.X * (1 - PowerSeries.X) ^ m := by
  have h1 : eulerDeriv (1 - PowerSeries.X : R⟦X⟧) = -PowerSeries.X := by
    have hcoe : (1 - PowerSeries.X : R⟦X⟧) = ((1 - Polynomial.X : R[X]) : R⟦X⟧) := by simp
    rw [hcoe, eulerDeriv_coe_polynomial]
    simp
  induction m with
  | zero =>
    rw [zero_add, pow_one, h1, pow_zero, Nat.cast_zero, zero_add, map_one]
    ring
  | succ m ih =>
    rw [pow_succ (1 - PowerSeries.X : R⟦X⟧) (m + 1), eulerDeriv_mul, ih, h1]
    push_cast
    simp only [map_add, map_one]
    ring

/-- Generating formal power series identity for type B Eulerian polynomials over any commutative
ring $R$:
$$
  (1 - X)^{m + 1} \sum_{k = 0}^{\infty} (2k + 1)^m X^k = B_m(X).
$$ -/
theorem one_sub_X_pow_mul_sum_odd_pow {R : Type*} [CommRing R] (m : ℕ) :
    (1 - PowerSeries.X) ^ (m + 1) * PowerSeries.mk (fun k : ℕ ↦ ((2 * (k : R) + 1)) ^ m) =
      (typeBEulerianPoly R m : R⟦X⟧) := by
  induction m with
  | zero =>
    rw [zero_add, pow_one, typeBEulerianPoly_zero, Polynomial.coe_one]
    have h0 : (PowerSeries.mk fun k : ℕ ↦ ((2 * (k : R) + 1)) ^ 0) =
        PowerSeries.mk fun k : ℕ ↦ ((0 + k).choose 0 : R) := by
      ext k; simp
    rw [h0, mul_comm]
    simpa only [zero_add, pow_one] using PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one R 0
  | succ m ih =>
    set S : ℕ → R⟦X⟧ := fun d ↦ PowerSeries.mk fun k : ℕ ↦ ((2 * (k : R) + 1)) ^ d
    have hstep : PowerSeries.C (2 : R) * eulerDeriv (S m) + S m = S (m + 1) := by
      ext k
      simp only [map_add, PowerSeries.coeff_C_mul, coeff_eulerDeriv, PowerSeries.coeff_mk,
        pow_succ, S]
      ring
    have hder := congrArg eulerDeriv ih
    rw [eulerDeriv_mul, eulerDeriv_one_sub_X_pow, eulerDeriv_coe_polynomial] at hder
    have hmul1 : (1 - PowerSeries.X) ^ (m + 2) * (PowerSeries.C (2 : R) * eulerDeriv (S m)) =
        PowerSeries.C (2 * ((m : R) + 1)) * PowerSeries.X *
            (typeBEulerianPoly R m : R⟦X⟧) +
          PowerSeries.C (2 : R) * (1 - PowerSeries.X) *
            ((Polynomial.X * Polynomial.derivative (typeBEulerianPoly R m) : R[X]) : R⟦X⟧) := by
      have hcongr := congrArg (fun f : R⟦X⟧ ↦ PowerSeries.C (2 : R) * (1 - PowerSeries.X) * f) hder
      have hrew : PowerSeries.C (2 : R) * (1 - PowerSeries.X) *
          (-PowerSeries.C ((m : R) + 1) * PowerSeries.X * (1 - PowerSeries.X) ^ m * S m +
            (1 - PowerSeries.X) ^ (m + 1) * eulerDeriv (S m)) =
          -PowerSeries.C (2 * ((m : R) + 1)) * PowerSeries.X *
              ((1 - PowerSeries.X) ^ (m + 1) * S m) +
            (1 - PowerSeries.X) ^ (m + 2) * (PowerSeries.C (2 : R) * eulerDeriv (S m)) := by
        rw [map_mul]
        ring
      rw [hrew, ih] at hcongr
      linear_combination hcongr
    have hmul2 : (1 - PowerSeries.X) ^ (m + 2) * S m =
        (1 - PowerSeries.X) * (typeBEulerianPoly R m : R⟦X⟧) := by
      calc
        (1 - PowerSeries.X) ^ (m + 2) * S m
          = (1 - PowerSeries.X) * ((1 - PowerSeries.X) ^ (m + 1) * S m) := by ring
        _ = (1 - PowerSeries.X) * (typeBEulerianPoly R m : R⟦X⟧) := by rw [ih]
    calc
      (1 - PowerSeries.X) ^ (m + 2) * S (m + 1)
        = (1 - PowerSeries.X) ^ (m + 2) * (PowerSeries.C (2 : R) * eulerDeriv (S m) + S m) := by
          rw [hstep]
      _ = (1 - PowerSeries.X) ^ (m + 2) * (PowerSeries.C (2 : R) * eulerDeriv (S m)) +
            (1 - PowerSeries.X) ^ (m + 2) * S m := mul_add _ _ _
      _ = (typeBEulerianPoly R (m + 1) : R⟦X⟧) := by
        rw [hmul1, hmul2, typeBEulerianPoly_succ]
        simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_C,
          Polynomial.coe_X, Polynomial.coe_sub]
        have hcoe2 : ((2 : R[X]) : R⟦X⟧) = 2 :=
          map_ofNat (Polynomial.coeToPowerSeries.ringHom (R := R)) 2
        rw [hcoe2]
        push_cast
        simp only [map_add, map_mul, map_one, map_ofNat]
        ring

end PowerSeriesAndBridge

/-! ### Lemma 1.3: First non-constant coefficients -/

section FirstCoefficients

/-- **Lemma 1.3 (type A)** (Section 1, Eq. (1.3)):
For every $m \in \mathbb{N}$ and any commutative ring $R$, the coefficient of $z^1$ in the type A
Eulerian polynomial $A_m(z)$ equals $2^m - m - 1$. -/
theorem coeff_one_hirzebruchEulerianPoly {R : Type*} [CommRing R] (m : ℕ) :
    (Polynomial.hirzebruchEulerianPoly R m).coeff 1 = (2 : R) ^ m - (m : R) - 1 := by
  rcases m with _ | _ | m
  · simp
  · simp only [Polynomial.hirzebruchEulerianPoly_one R, Polynomial.coeff_one, one_ne_zero,
      ite_false]
    ring
  · have hm : 1 ≤ m + 2 := by omega
    rw [Polynomial.coeff_hirzebruchEulerianPoly_of_pos R (m := m + 2) (k := 1) hm,
      Nat.cast_eulerianNumber_eq_sum (m := m + 2) (k := 1) hm]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, one_mul,
      neg_one_mul, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat]
    push_cast
    ring

/-- Natural-number form of `[z] A_m(z) = 2^m - m - 1` for $m \ge 1$. -/
theorem eulerianNumber_one_eq {m : ℕ} (hm : 1 ≤ m) :
    m.eulerianNumber 1 = 2 ^ m - m - 1 := by
  have hle : m + 1 ≤ 2 ^ m := by
    induction m with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · norm_num
      · have hk1 : 1 ≤ k + 1 := by omega
        have := ih hk1
        have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        rw [pow_succ']
        omega
  have h := coeff_one_hirzebruchEulerianPoly (R := ℤ) m
  rw [Polynomial.coeff_hirzebruchEulerianPoly_of_pos ℤ (m := m) (k := 1) hm] at h
  have hcast : ((2 ^ m - m - 1 : ℕ) : ℤ) = (2 : ℤ) ^ m - (m : ℤ) - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub hle]
    push_cast
    ring
  exact Int.ofNat.inj (h.trans hcast.symm)

private lemma coeff_zero_one_sub_X_pow {R : Type*} [CommRing R] (n : ℕ) :
    PowerSeries.coeff 0 ((1 - PowerSeries.X : R⟦X⟧) ^ n) = 1 := by
  have hcoe :
      ((1 - PowerSeries.X : R⟦X⟧) ^ n) = (((1 - Polynomial.X : R[X]) ^ n : R[X]) : R⟦X⟧) := by
    simp
  rw [hcoe, Polynomial.coeff_coe]
  simp [Polynomial.coeff_zero_eq_eval_zero]

private lemma coeff_one_one_sub_X_pow {R : Type*} [CommRing R] (n : ℕ) :
    PowerSeries.coeff 1 ((1 - PowerSeries.X : R⟦X⟧) ^ n) = -(n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Nat.sub_zero, Nat.sub_self, zero_add, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_X, ite_true, one_ne_zero, zero_ne_one, ite_false, sub_zero, zero_sub,
      coeff_zero_one_sub_X_pow, ih, Nat.cast_succ]
    ring

/-- **Lemma 1.3 (type B)** (Section 1, Eq. (1.4)):
For every $m \in \mathbb{N}$ and any commutative ring $R$, the coefficient of $z^1$ in the type B
Eulerian polynomial $B_m(z)$ equals $3^m - (m + 1)$. -/
theorem coeff_one_typeBEulerianPoly {R : Type*} [CommRing R] (m : ℕ) :
    (typeBEulerianPoly R m).coeff 1 = (3 : R) ^ m - ((m : R) + 1) := by
  have hps := congrArg (PowerSeries.coeff 1) (one_sub_X_pow_mul_sum_odd_pow (R := R) m)
  rw [Polynomial.coeff_coe] at hps
  rw [← hps, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.sub_zero, Nat.sub_self, zero_add, PowerSeries.coeff_mk, Nat.cast_zero, mul_zero,
    one_pow, mul_one, coeff_zero_one_sub_X_pow, coeff_one_one_sub_X_pow, Nat.cast_succ]
  ring

end FirstCoefficients

end Papers.arxiv_2604_25970
