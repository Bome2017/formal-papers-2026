module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "On a problem on a
   generalization of Euler's totient function", arXiv:2606.01633,
   https://arxiv.org/abs/2606.01633. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Triangular Stirling–Bernoulli Integrality Reduction

This module formalizes the differential-operator and Stirling–Bernoulli triangular reduction from
John M. Campbell, *On a problem on a generalization of Euler's totient function*
(`arXiv:2606.01633`), proved unconditionally under standard Lean axioms.

Given an odd integer $k > 1$, the rational Bernoulli odd-power sums
$$C_k(v) = \frac{2}{k + 1} \sum_{j = 0}^{(k - 1)/2} \binom{k + 1}{2j} B_{2j} (1 - 2j)^v$$
are linked via the Euler operator $D = x \frac{d}{dx}$ acting on the shifted Bernoulli Laurent
function $F_N(x) = x^{1 - N}(B_N(x) - B_N)$ at $x = 1$ (where $N = k + 1$) to the scaled
even-index Bernoulli ratios
$$T_{N, s} = 2 \frac{(N - 1)!}{(N - 2s)!} B_{N - 2s}.$$
Expanding $D^{2s} F_N$ through the Stirling second-kind operator formula and the Leibniz product
rule produces an integral unitriangular recurrence expressing $T_{N, s}$ in terms of $C_{N - 1}(2s)$
and $T_{N, 1}, \dots, T_{N, s - 1}$, proving that integrality of $C_k(v)$ for all $v \ge 1$ forces
$2 \frac{k!}{h!} B_h \in \mathbb{Z}$ for every even $h \in [2, k - 1]$.

## Main declarations

* `Papers.arxiv_2606_01633.bernoulliOddSum`: the weighted Bernoulli odd-power sum $C_k(v)$,
  together with benchmark evaluations, sharpness at $k = 5$, and intended-domain non-vacuity at
  $k = 3$.
* `Papers.arxiv_2606_01633.aeval_bernoulli_eq_sum` and
  `Papers.arxiv_2606_01633.stirlingSecond_eq_sum_alternating`: real evaluation expansion of
  Bernoulli polynomials and the explicit alternating binomial sum for Stirling numbers of the
  second kind.
* `Papers.arxiv_2606_01633.eulerDeriv` and
  `Papers.arxiv_2606_01633.iterate_eulerDeriv_eq_sum_stirlingSecond`: the Euler differential
  operator $D = x \frac{d}{dx}$ and Comtet's expansion of $D^m$ in terms of Stirling numbers of
  the second kind and iterated derivatives.
* `Papers.arxiv_2606_01633.scaledBernoulliRatio` and
  `Papers.arxiv_2606_01633.shiftedBernoulliLaurent`: the quantities $T_{N, s}$ and $F_N(x)$,
  together with the intermediate Laurent, Leibniz, Bernoulli-derivative, and unitriangular
  recurrence identities.
* `Papers.arxiv_2606_01633.two_mul_factorial_div_bernoulli_mem_int_range`: integrality of
  $2 \frac{k!}{h!} B_h$ for all even $h \in [2, k - 1]$ whenever $k > 1$ is odd and $C_k(v) \in
  \mathbb{Z}$ for every $v \ge 1$.

## Source correspondence

* Equation `(3)`: `bernoulliOddSum`, `bernoulliOddSum_def`.
* Equation `(4)`: `aeval_bernoulli_eq_sum`.
* Section 2 Stirling formula (p. 2, line 113): `stirlingSecond_eq_sum_alternating`.
* Equation `(5)`: `eulerDeriv`, `iterate_eulerDeriv_eq_sum_stirlingSecond`,
  `iterate_eulerDeriv_eq_sum_stirlingSecond_of_contDiff`.
* Equation `(7)`: `scaledBernoulliRatio`, `scaledBernoulliRatio_def`.
* Equation `(8)`: `shiftedBernoulliLaurent`, `shiftedBernoulliLaurent_def`.
* Equation `(9)`: `bernoulliOddSum_two_mul_eq_eulerDeriv`.
* Equation `(10)`: `zpow_one_sub_mul_aeval_bernoulli_eq_sum`.
* Equation `(11)`: `iterate_eulerDeriv_zpow_mul_bernoulli_one`.
* Equation `(12)`:
  `iterate_eulerDeriv_zpow_mul_bernoulli_one_eq_bernoulliOddSum`.
* Equation `(13)`: `iteratedDeriv_shiftedBernoulliLaurent_one`.
* Equations `(14)`–`(15)`:
  `iteratedDeriv_aeval_bernoulli`, `iteratedDeriv_aeval_bernoulli_one`.
* Equation `(16)`: `two_div_mul_iteratedDeriv_even_aeval_bernoulli_one`.
* Equation `(17)`:
  `iterate_eulerDeriv_even_shiftedBernoulliLaurent_one`.
* Equation `(18)`:
  `exists_int_scaledBernoulliRatio_eq_bernoulliOddSum_sub_sum`.
* Lemma 1: `two_mul_factorial_div_bernoulli_mem_int_range`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_01633

/-! ### Bernoulli odd-power sums -/

/-- The rational weighted Bernoulli odd-power sum
$C_k(v) = \frac{2}{k + 1} \sum_{j = 0}^{\lfloor (k - 1)/2 \rfloor}
\binom{k + 1}{2j} B_{2j} (1 - 2j)^v$. -/
def bernoulliOddSum (k v : ℕ) : ℚ :=
  (2 / ((k : ℚ) + 1)) *
    ∑ j ∈ Finset.Icc 0 ((k - 1) / 2),
      ((k + 1).choose (2 * j) : ℚ) * bernoulli (2 * j) * (1 - 2 * (j : ℚ)) ^ v

/-- Definitional unfolding of `bernoulliOddSum`. -/
theorem bernoulliOddSum_def (k v : ℕ) :
    bernoulliOddSum k v =
      (2 / ((k : ℚ) + 1)) *
        ∑ j ∈ Finset.Icc 0 ((k - 1) / 2),
          ((k + 1).choose (2 * j) : ℚ) * bernoulli (2 * j) * (1 - 2 * (j : ℚ)) ^ v := by
  rfl

/-- At $k = 1$, the weighted Bernoulli odd-power sum reduces to $1$ for every exponent $v$. -/
@[simp, grind =]
theorem bernoulliOddSum_one_left (v : ℕ) : bernoulliOddSum 1 v = 1 := by
  simp [bernoulliOddSum]
  norm_num

private theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]

/-- Benchmark evaluation $C_3(1) = 0$. -/
theorem bernoulliOddSum_three_one : bernoulliOddSum 3 1 = 0 := by
  rw [bernoulliOddSum_def, show (3 - 1) / 2 = 1 from rfl,
    show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) by decide]
  norm_num [bernoulli_zero, bernoulli_two, Nat.choose]

/-- Benchmark evaluation $C_3(2) = 1$. -/
theorem bernoulliOddSum_three_two : bernoulliOddSum 3 2 = 1 := by
  rw [bernoulliOddSum_def, show (3 - 1) / 2 = 1 from rfl,
    show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) by decide]
  norm_num [bernoulli_zero, bernoulli_two, Nat.choose]

/-- Sharpness evaluation $C_5(2) = -\frac{1}{3}$ for the non-totient-divisibility exponent
$k = 5$. -/
theorem bernoulliOddSum_five_two : bernoulliOddSum 5 2 = -1 / 3 := by
  rw [bernoulliOddSum_def, show (5 - 1) / 2 = 2 from rfl,
    show Finset.Icc 0 2 = ({0, 1, 2} : Finset ℕ) by decide]
  norm_num [bernoulli_zero, bernoulli_two, bernoulli_four_eq, Nat.choose]

/-- The rational value $C_5(2) = -\frac{1}{3}$ is not an integer, witnessing that integrality of
`bernoulliOddSum k v` is a genuine arithmetic restriction on odd $k > 1$. -/
theorem bernoulliOddSum_five_two_notMem_int_range :
    bernoulliOddSum 5 2 ∉ Set.range (Int.cast : ℤ → ℚ) := by
  rw [bernoulliOddSum_five_two]
  rintro ⟨z, hz⟩
  have hmul : ((3 * z : ℤ) : ℚ) = ((-1 : ℤ) : ℚ) := by
    push_cast
    linarith
  have hint : 3 * z = -1 := Int.cast_injective hmul
  omega

/-- Intended-domain non-vacuity witness: at $k = 3$, the sum $C_3(v)$ is an integer for every
$v \ge 1$ (equal to $1$ for even $v$ and $0$ for odd $v$). -/
theorem bernoulliOddSum_three_mem_int_range :
    ∀ v : ℕ, 1 ≤ v → bernoulliOddSum 3 v ∈ Set.range (Int.cast : ℤ → ℚ) := by
  intro v hv
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hv
  have hexpand : bernoulliOddSum 3 (u + 1) = (1 / 2 : ℚ) * (1 + (-1 : ℚ) ^ (u + 1)) := by
    rw [bernoulliOddSum_def, show (3 - 1) / 2 = 1 from rfl,
      show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) by decide]
    norm_num [bernoulli_zero, bernoulli_two, Nat.choose]
  rw [hexpand]
  rcases Nat.even_or_odd (u + 1) with hv_even | hv_odd
  · refine ⟨1, ?_⟩
    rw [hv_even.neg_one_pow]
    norm_num
  · refine ⟨0, ?_⟩
    rw [hv_odd.neg_one_pow]
    norm_num

/-! ### Bernoulli polynomial evaluation and Stirling numbers of the second kind -/

/-- Real evaluation of the $N$-th Bernoulli polynomial as the binomial sum
$B_N(x) = \sum_{r = 0}^N \binom{N}{r} B_r x^{N - r}$. -/
theorem aeval_bernoulli_eq_sum (N : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.bernoulli N) =
      ∑ r ∈ Finset.Icc 0 N, (N.choose r : ℝ) * (bernoulli r : ℝ) * x ^ (N - r) := by
  rw [Polynomial.bernoulli, map_sum, ← Nat.range_succ_eq_Icc_zero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.aeval_monomial, map_mul, map_natCast, eq_ratCast, mul_comm (bernoulli r : ℝ)]

private theorem factorial_mul_stirlingSecond_eq_sum (n k : ℕ) :
    (k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * (j : ℚ) ^ n := by
  induction n generalizing k with
  | zero =>
    have hpow :
        ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * (j : ℚ) ^ 0 =
          ((1 : ℚ) + (-1 : ℚ)) ^ k := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm, mul_left_comm]
    rw [hpow, add_neg_cancel]
    cases k with
    | zero => simp
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hrec :
          ((m + 1).factorial : ℚ) * (Nat.stirlingSecond (n + 1) (m + 1) : ℚ) =
            ((m + 1 : ℕ) : ℚ) * ((m + 1).factorial * (Nat.stirlingSecond n (m + 1) : ℚ)) +
              ((m + 1 : ℕ) : ℚ) * (m.factorial * (Nat.stirlingSecond n m : ℚ)) := by
        rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [hrec, ih (m + 1), ih m]
      have hext :
          ∑ j ∈ Finset.range (m + 1), (-1 : ℚ) ^ (m - j) * (m.choose j : ℚ) * (j : ℚ) ^ n =
            ∑ j ∈ Finset.range (m + 2), (-1 : ℚ) ^ (m - j) * (m.choose j : ℚ) * (j : ℚ) ^ n := by
        rw [Finset.sum_range_succ (n := m + 1)]
        simp
      rw [hext, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
      · simp
        ring
      · have hsub : m + 1 - j = (m - j) + 1 := by omega
        have hsign : (-1 : ℚ) ^ (m + 1 - j) = -((-1 : ℚ) ^ (m - j)) := by
          rw [hsub, pow_succ]
          ring
        have hbinom :
            ((m + 1 : ℕ) : ℚ) * (((m + 1).choose j : ℚ) - (m.choose j : ℚ)) =
              (j : ℚ) * ((m + 1).choose j : ℚ) := by
          cases j with
          | zero => simp
          | succ i =>
            have hchoose : (m + 1).choose (i + 1) = m.choose i + m.choose (i + 1) :=
              Nat.choose_succ_succ m i
            have hmul : (m + 1) * m.choose i = (m + 1).choose (i + 1) * (i + 1) :=
              Nat.add_one_mul_choose_eq m i
            have hmul_q : ((m + 1 : ℕ) : ℚ) * (m.choose i : ℚ) =
                ((m + 1).choose (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ) := by
              exact_mod_cast hmul
            rw [hchoose] at hmul_q ⊢
            push_cast at hmul_q ⊢
            linarith
        calc
          ((m + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (m + 1 - j) * ((m + 1).choose j : ℚ) * (j : ℚ) ^ n) +
              ((m + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (m - j) * (m.choose j : ℚ) * (j : ℚ) ^ n)
            = (-1 : ℚ) ^ (m + 1 - j) *
                (((m + 1 : ℕ) : ℚ) * (((m + 1).choose j : ℚ) - (m.choose j : ℚ))) *
                (j : ℚ) ^ n := by
              rw [hsign]
              ring
          _ = (-1 : ℚ) ^ (m + 1 - j) * ((m + 1).choose j : ℚ) * (j : ℚ) ^ (n + 1) := by
              rw [hbinom, pow_succ]
              ring

/-- Explicit alternating binomial formula for the Stirling numbers of the second kind:
$\left\{ \begin{matrix} n \\ k \end{matrix} \right\} =
\frac{1}{k!} \sum_{j = 0}^k (-1)^{k - j} \binom{k}{j} j^n$. -/
theorem stirlingSecond_eq_sum_alternating (n k : ℕ) :
    (Nat.stirlingSecond n k : ℚ) =
      (1 / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.Icc 0 k, (-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * (j : ℚ) ^ n := by
  have hfact : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← Nat.range_succ_eq_Icc_zero, ← factorial_mul_stirlingSecond_eq_sum n k]
  field_simp

/-! ### Euler differential operator and Comtet's Stirling operator identity -/

/-- The Euler differential operator $D(f)(x) = x f'(x)$ on functions $\mathbb{R} \to \mathbb{R}$. -/
noncomputable def eulerDeriv (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ x * deriv f x

/-- Definitional unfolding of `eulerDeriv`. -/
theorem eulerDeriv_def (f : ℝ → ℝ) : eulerDeriv f = fun x ↦ x * deriv f x := by
  rfl

/-- Pointwise evaluation of `eulerDeriv`. -/
@[simp, grind =]
theorem eulerDeriv_apply (f : ℝ → ℝ) (x : ℝ) : eulerDeriv f x = x * deriv f x := by
  rfl

private theorem eulerDeriv_eqOn_of_isOpen {s : Set ℝ} (hs : IsOpen s) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g s) : Set.EqOn (eulerDeriv f) (eulerDeriv g) s := by
  intro x hx
  have hev : f =ᶠ[nhds x] g := Filter.eventuallyEq_of_mem (hs.mem_nhds hx) hfg
  simp [hev.deriv_eq]

private theorem iterate_eulerDeriv_eqOn_of_isOpen (m : ℕ) {s : Set ℝ} (hs : IsOpen s)
    {f g : ℝ → ℝ} (hfg : Set.EqOn f g s) :
    Set.EqOn (eulerDeriv^[m] f) (eulerDeriv^[m] g) s := by
  induction m with
  | zero => simpa using hfg
  | succ m ih =>
    simpa only [Function.iterate_succ_apply'] using eulerDeriv_eqOn_of_isOpen hs ih

private theorem differentiableAt_iteratedDeriv_of_contDiffOn {s : Set ℝ} (hs : IsOpen s)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ⊤ f s) (l : ℕ) {x : ℝ} (hx : x ∈ s) :
    DifferentiableAt ℝ (iteratedDeriv l f) x := by
  have hwithin : DifferentiableOn ℝ (iteratedDerivWithin l f s) s :=
    hf.differentiableOn_iteratedDerivWithin (WithTop.coe_lt_top _) hs.uniqueDiffOn
  have heq : Set.EqOn (iteratedDerivWithin l f s) (iteratedDeriv l f) s :=
    iteratedDerivWithin_of_isOpen hs
  exact (hwithin.congr heq.symm).differentiableAt (hs.mem_nhds hx)

private theorem iterate_eulerDeriv_eq_sum_range (m : ℕ) {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f s) :
    Set.EqOn (eulerDeriv^[m] f)
      (fun x ↦ ∑ l ∈ Finset.range (m + 1),
        (Nat.stirlingSecond m l : ℝ) * x ^ l * iteratedDeriv l f x) s := by
  induction m with
  | zero =>
    intro x _
    simp
  | succ m ih =>
    intro x hx
    dsimp only
    rw [Function.iterate_succ_apply']
    have heq_deriv :
        deriv (eulerDeriv^[m] f) x =
          deriv (fun y ↦ ∑ l ∈ Finset.range (m + 1),
            (Nat.stirlingSecond m l : ℝ) * y ^ l * iteratedDeriv l f y) x :=
      (Filter.eventuallyEq_of_mem (hs.mem_nhds hx) ih).deriv_eq
    rw [eulerDeriv_apply, heq_deriv]
    have hdiff_term : ∀ l ∈ Finset.range (m + 1),
        DifferentiableAt ℝ
          (fun y ↦ (Nat.stirlingSecond m l : ℝ) * y ^ l * iteratedDeriv l f y) x := by
      intro l _
      exact ((differentiableAt_id.pow l).const_mul _).mul
        (differentiableAt_iteratedDeriv_of_contDiffOn hs hf l hx)
    rw [deriv_fun_sum hdiff_term, Finset.mul_sum]
    have hterm_eq : ∀ l ∈ Finset.range (m + 1),
        x * deriv (fun y ↦ (Nat.stirlingSecond m l : ℝ) * y ^ l * iteratedDeriv l f y) x =
          ((l * Nat.stirlingSecond m l : ℕ) : ℝ) * x ^ l * iteratedDeriv l f x +
            (Nat.stirlingSecond m l : ℝ) * x ^ (l + 1) * iteratedDeriv (l + 1) f x := by
      intro l _
      have hd1 : DifferentiableAt ℝ (fun y : ℝ ↦ (Nat.stirlingSecond m l : ℝ) * y ^ l) x :=
        (differentiableAt_id.pow l).const_mul _
      have hd2 : DifferentiableAt ℝ (iteratedDeriv l f) x :=
        differentiableAt_iteratedDeriv_of_contDiffOn hs hf l hx
      rw [deriv_fun_mul hd1 hd2, ← iteratedDeriv_succ]
      have hd1_val :
          x * deriv (fun y : ℝ ↦ (Nat.stirlingSecond m l : ℝ) * y ^ l) x =
            ((l * Nat.stirlingSecond m l : ℕ) : ℝ) * x ^ l := by
        cases l with
        | zero => simp
        | succ k =>
          rw [deriv_const_mul_field, deriv_pow_field]
          push_cast
          ring
      calc
        x * (deriv (fun y : ℝ ↦ (Nat.stirlingSecond m l : ℝ) * y ^ l) x * iteratedDeriv l f x +
            (Nat.stirlingSecond m l : ℝ) * x ^ l * iteratedDeriv (l + 1) f x)
          = (x * deriv (fun y : ℝ ↦ (Nat.stirlingSecond m l : ℝ) * y ^ l) x) *
              iteratedDeriv l f x +
            (Nat.stirlingSecond m l : ℝ) * (x * x ^ l) * iteratedDeriv (l + 1) f x := by ring
        _ = ((l * Nat.stirlingSecond m l : ℕ) : ℝ) * x ^ l * iteratedDeriv l f x +
            (Nat.stirlingSecond m l : ℝ) * x ^ (l + 1) * iteratedDeriv (l + 1) f x := by
          rw [hd1_val, pow_succ']
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
    have hshift :
        ∑ l ∈ Finset.range (m + 1),
            ((l * Nat.stirlingSecond m l : ℕ) : ℝ) * x ^ l * iteratedDeriv l f x =
          ∑ l ∈ Finset.range (m + 1),
            (((l + 1) * Nat.stirlingSecond m (l + 1) : ℕ) : ℝ) *
              x ^ (l + 1) * iteratedDeriv (l + 1) f x := by
      rw [Finset.sum_range_succ'
        (fun l ↦ ((l * Nat.stirlingSecond m l : ℕ) : ℝ) * x ^ l * iteratedDeriv l f x) m,
        Finset.sum_range_succ
        (fun l ↦ (((l + 1) * Nat.stirlingSecond m (l + 1) : ℕ) : ℝ) *
          x ^ (l + 1) * iteratedDeriv (l + 1) f x) m]
      simp [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self m)]
    rw [hshift, ← Finset.sum_add_distrib,
      Finset.sum_range_succ'
        (fun l ↦ (Nat.stirlingSecond (m + 1) l : ℝ) * x ^ l * iteratedDeriv l f x) (m + 1)]
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Nat.stirlingSecond_succ_succ]
    push_cast
    ring

/-- Comtet's Stirling operator formula: for any $m \ge 1$ and any smooth function $f$ on an open
set $s \subseteq \mathbb{R}$, the $m$-th iterate of $D = x \frac{d}{dx}$ satisfies
$(D^m f)(x) = \sum_{\ell = 1}^m \left\{ \begin{matrix} m \\ \ell \end{matrix} \right\}
x^\ell f^{(\ell)}(x)$ for every $x \in s$. -/
theorem iterate_eulerDeriv_eq_sum_stirlingSecond {m : ℕ} (hm : 1 ≤ m) {s : Set ℝ}
    (hs : IsOpen s) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ⊤ f s) {x : ℝ} (hx : x ∈ s) :
    (eulerDeriv^[m] f) x =
      ∑ l ∈ Finset.Icc 1 m, (Nat.stirlingSecond m l : ℝ) * x ^ l * iteratedDeriv l f x := by
  rw [iterate_eulerDeriv_eq_sum_range m hs hf hx]
  dsimp only
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Finset.sum_range_succ']
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
  have hIcc : Finset.Icc 1 (k + 1) = (Finset.range (k + 1)).image (· + 1) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hl
      exact ⟨l - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]

/-- Global specialization of `iterate_eulerDeriv_eq_sum_stirlingSecond` for functions smooth on
all of $\mathbb{R}$. -/
theorem iterate_eulerDeriv_eq_sum_stirlingSecond_of_contDiff {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ f) (x : ℝ) :
    (eulerDeriv^[m] f) x =
      ∑ l ∈ Finset.Icc 1 m, (Nat.stirlingSecond m l : ℝ) * x ^ l * iteratedDeriv l f x :=
  iterate_eulerDeriv_eq_sum_stirlingSecond hm isOpen_univ hf.contDiffOn (Set.mem_univ x)

/-! ### Shifted Bernoulli Laurent function and triangular reduction -/

/-- The scaled Bernoulli factorial ratio
$T_{N, s} = 2 \frac{(N - 1)!}{(N - 2s)!} B_{N - 2s}$. -/
def scaledBernoulliRatio (N s : ℕ) : ℚ :=
  2 * (((N - 1).factorial : ℚ) / ((N - 2 * s).factorial : ℚ)) * bernoulli (N - 2 * s)

/-- Definitional unfolding of `scaledBernoulliRatio`. -/
theorem scaledBernoulliRatio_def (N s : ℕ) :
    scaledBernoulliRatio N s =
      2 * (((N - 1).factorial : ℚ) / ((N - 2 * s).factorial : ℚ)) * bernoulli (N - 2 * s) := by
  rfl

/-- The shifted Bernoulli Laurent function
$F_N(x) = x^{1 - N} (B_N(x) - B_N)$ on $\mathbb{R}$. -/
noncomputable def shiftedBernoulliLaurent (N : ℕ) (x : ℝ) : ℝ :=
  x ^ ((1 : ℤ) - (N : ℤ)) * (Polynomial.aeval x (Polynomial.bernoulli N) - (bernoulli N : ℝ))

/-- Definitional unfolding of `shiftedBernoulliLaurent` as a function
$\mathbb{R} \to \mathbb{R}$. -/
theorem shiftedBernoulliLaurent_def (N : ℕ) :
    shiftedBernoulliLaurent N =
      fun x ↦ x ^ ((1 : ℤ) - (N : ℤ)) *
        (Polynomial.aeval x (Polynomial.bernoulli N) - (bernoulli N : ℝ)) := by
  rfl

/-- Pointwise evaluation of `shiftedBernoulliLaurent`. -/
@[simp, grind =]
theorem shiftedBernoulliLaurent_apply (N : ℕ) (x : ℝ) :
    shiftedBernoulliLaurent N x =
      x ^ ((1 : ℤ) - (N : ℤ)) *
        (Polynomial.aeval x (Polynomial.bernoulli N) - (bernoulli N : ℝ)) := by
  rfl

private theorem contDiffOn_zpow_compl_zero (m : ℤ) :
    ContDiffOn ℝ ⊤ (fun x : ℝ ↦ x ^ m) ({0}ᶜ : Set ℝ) := by
  cases m with
  | ofNat k =>
    have hpow : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ x ^ k) ({0}ᶜ : Set ℝ) := contDiffOn_id.pow k
    exact hpow.congr fun x _ ↦ by simp
  | negSucc k =>
    have hpow : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ (x ^ (k + 1))⁻¹) ({0}ᶜ : Set ℝ) :=
      (contDiffOn_id.pow (k + 1)).inv fun x hx ↦
        pow_ne_zero (k + 1) (Set.mem_compl_singleton_iff.mp hx)
    exact hpow.congr fun x _ ↦ by rw [zpow_negSucc]

private theorem contDiffAt_zpow_of_ne_zero (m : ℤ) {n : WithTop ℕ∞} {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun y : ℝ ↦ y ^ m) x :=
  ((contDiffOn_zpow_compl_zero m).contDiffAt
    (isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hx))).of_le le_top

private theorem contDiffOn_shiftedBernoulliLaurent (N : ℕ) :
    ContDiffOn ℝ ⊤ (shiftedBernoulliLaurent N) ({0}ᶜ : Set ℝ) :=
  (contDiffOn_zpow_compl_zero ((1 : ℤ) - (N : ℤ))).mul
    (((Polynomial.bernoulli N).contDiff_aeval ⊤).sub contDiff_const).contDiffOn

/-- Laurent expansion $x^{1 - N} B_N(x) = \sum_{r = 0}^N \binom{N}{r} B_r x^{1 - r}$ for every
nonzero real $x$. -/
theorem zpow_one_sub_mul_aeval_bernoulli_eq_sum (N : ℕ) {x : ℝ} (hx : x ≠ 0) :
    x ^ ((1 : ℤ) - (N : ℤ)) * Polynomial.aeval x (Polynomial.bernoulli N) =
      ∑ r ∈ Finset.Icc 0 N, (N.choose r : ℝ) * (bernoulli r : ℝ) * x ^ ((1 : ℤ) - (r : ℤ)) := by
  rw [aeval_bernoulli_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrN : r ≤ N := (Finset.mem_Icc.mp hr).2
  have hpow : x ^ ((1 : ℤ) - (N : ℤ)) * x ^ (N - r) = x ^ ((1 : ℤ) - (r : ℤ)) := by
    rw [← zpow_natCast x (N - r), Nat.cast_sub hrN, ← zpow_add₀ hx]
    congr 1
    ring
  calc
    x ^ ((1 : ℤ) - (N : ℤ)) * ((N.choose r : ℝ) * (bernoulli r : ℝ) * x ^ (N - r)) =
        (N.choose r : ℝ) * (bernoulli r : ℝ) * (x ^ ((1 : ℤ) - (N : ℤ)) * x ^ (N - r)) := by ring
    _ = (N.choose r : ℝ) * (bernoulli r : ℝ) * x ^ ((1 : ℤ) - (r : ℤ)) := by rw [hpow]

private theorem iterate_eulerDeriv_const_mul_zpow_eqOn (m : ℕ) (c : ℝ) (k : ℤ) :
    Set.EqOn (eulerDeriv^[m] (fun x : ℝ ↦ c * x ^ k))
      (fun x : ℝ ↦ c * (k : ℝ) ^ m * x ^ k) ({0}ᶜ : Set ℝ) := by
  induction m with
  | zero =>
    intro x _
    simp
  | succ m ih =>
    intro x hx
    have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx
    rw [Function.iterate_succ_apply', eulerDeriv_apply,
      (Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hx) ih).deriv_eq,
      deriv_const_mul_field, deriv_zpow]
    have hzpow : x * x ^ (k - 1) = x ^ k := by
      simpa using (zpow_add₀ hx0 (1 : ℤ) (k - 1)).symm
    calc
      x * (c * (k : ℝ) ^ m * ((k : ℝ) * x ^ (k - 1))) =
          c * ((k : ℝ) ^ m * (k : ℝ)) * (x * x ^ (k - 1)) := by ring
      _ = c * (k : ℝ) ^ (m + 1) * x ^ k := by rw [← pow_succ, hzpow]

private theorem iterate_eulerDeriv_sum_zpow_eqOn (m : ℕ) {ι : Type*} (I : Finset ι)
    (c : ι → ℝ) (k : ι → ℤ) :
    Set.EqOn (eulerDeriv^[m] (fun x : ℝ ↦ ∑ i ∈ I, c i * x ^ (k i)))
      (fun x : ℝ ↦ ∑ i ∈ I, c i * (k i : ℝ) ^ m * x ^ (k i)) ({0}ᶜ : Set ℝ) := by
  induction m with
  | zero =>
    intro x _
    simp
  | succ m ih =>
    intro x hx
    have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx
    rw [Function.iterate_succ_apply', eulerDeriv_apply,
      (Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hx) ih).deriv_eq]
    have hdiff : ∀ i ∈ I, DifferentiableAt ℝ (fun y : ℝ ↦ c i * (k i : ℝ) ^ m * y ^ (k i)) x :=
      fun i _ ↦ (differentiableAt_zpow.mpr (Or.inl hx0)).const_mul _
    rw [deriv_fun_sum hdiff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [deriv_const_mul_field, deriv_zpow]
    have hzpow : x * x ^ (k i - 1) = x ^ (k i) := by
      simpa using (zpow_add₀ hx0 (1 : ℤ) (k i - 1)).symm
    calc
      x * (c i * (k i : ℝ) ^ m * ((k i : ℝ) * x ^ (k i - 1))) =
          c i * ((k i : ℝ) ^ m * (k i : ℝ)) * (x * x ^ (k i - 1)) := by ring
      _ = c i * (k i : ℝ) ^ (m + 1) * x ^ (k i) := by rw [← pow_succ, hzpow]

/-- Action of the even iterate $D^{2s}$ on $x^{1 - N} B_N(x)$ evaluated at $x = 1$:
$\big(D^{2s}(x^{1 - N} B_N(x))\big)\big|_{x = 1} = \sum_{r = 0}^N \binom{N}{r} B_r (1 - r)^{2s}$. -/
theorem iterate_eulerDeriv_zpow_mul_bernoulli_one (N s : ℕ) :
    (eulerDeriv^[2 * s]
        (fun x : ℝ ↦ x ^ ((1 : ℤ) - (N : ℤ)) * Polynomial.aeval x (Polynomial.bernoulli N))) 1 =
      ∑ r ∈ Finset.Icc 0 N, (N.choose r : ℝ) * (bernoulli r : ℝ) * (1 - (r : ℝ)) ^ (2 * s) := by
  have h1 : (1 : ℝ) ∈ ({0}ᶜ : Set ℝ) := Set.mem_compl_singleton_iff.mpr one_ne_zero
  have heqOn : Set.EqOn
      (fun x : ℝ ↦ x ^ ((1 : ℤ) - (N : ℤ)) * Polynomial.aeval x (Polynomial.bernoulli N))
      (fun x : ℝ ↦ ∑ r ∈ Finset.Icc 0 N,
        ((N.choose r : ℝ) * (bernoulli r : ℝ)) * x ^ ((1 : ℤ) - (r : ℤ)))
      ({0}ᶜ : Set ℝ) := fun x hx ↦
    zpow_one_sub_mul_aeval_bernoulli_eq_sum N (Set.mem_compl_singleton_iff.mp hx)
  rw [iterate_eulerDeriv_eqOn_of_isOpen (2 * s) isOpen_compl_singleton heqOn h1,
    iterate_eulerDeriv_sum_zpow_eqOn (2 * s) (Finset.Icc 0 N)
      (fun r ↦ (N.choose r : ℝ) * (bernoulli r : ℝ)) (fun r ↦ (1 : ℤ) - (r : ℤ)) h1]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp

/-- Reduction of $\big(D^{2s}(x^{1 - N} B_N(x))\big)\big|_{x = 1}$ to the Bernoulli odd-power sum
$C_{N - 1}(2s)$ and the top term $B_N (1 - N)^{2s}$ for even $N \ge 2$ and $s \ge 1$. -/
theorem iterate_eulerDeriv_zpow_mul_bernoulli_one_eq_bernoulliOddSum {N : ℕ}
    (hN_even : Even N) (hN : 2 ≤ N) {s : ℕ} (hs : 1 ≤ s) :
    (eulerDeriv^[2 * s]
        (fun x : ℝ ↦ x ^ ((1 : ℤ) - (N : ℤ)) * Polynomial.aeval x (Polynomial.bernoulli N))) 1 =
      ((N : ℝ) / 2) * (bernoulliOddSum (N - 1) (2 * s) : ℝ) +
        (bernoulli N : ℝ) * (1 - (N : ℝ)) ^ (2 * s) := by
  rw [iterate_eulerDeriv_zpow_mul_bernoulli_one]
  have hsplit : Finset.Icc 0 N = insert N (Finset.Icc 0 (N - 1)) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : N ∉ Finset.Icc 0 (N - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hnotMem]
  have htop : (N.choose N : ℝ) * (bernoulli N : ℝ) * (1 - (N : ℝ)) ^ (2 * s) =
      (bernoulli N : ℝ) * (1 - (N : ℝ)) ^ (2 * s) := by simp
  rw [htop, add_comm]
  congr 1
  have heven_sum :
      ∑ r ∈ Finset.Icc 0 (N - 1),
          (N.choose r : ℝ) * (bernoulli r : ℝ) * (1 - (r : ℝ)) ^ (2 * s) =
        ∑ j ∈ Finset.Icc 0 ((N - 2) / 2),
          (N.choose (2 * j) : ℝ) * (bernoulli (2 * j) : ℝ) *
            (1 - 2 * (j : ℝ)) ^ (2 * s) := by
    let evens := (Finset.Icc 0 ((N - 2) / 2)).image (2 * ·)
    have hsub_evens : evens ⊆ Finset.Icc 0 (N - 1) := by
      intro r hr
      simp only [evens, Finset.mem_image, Finset.mem_Icc] at hr ⊢
      rcases hr with ⟨j, hj, rfl⟩
      rcases hN_even with ⟨m, rfl⟩
      omega
    rw [← Finset.sum_subset hsub_evens]
    · rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    · intro r hr hnot
      rw [Finset.mem_Icc] at hr
      rcases Nat.even_or_odd r with ⟨j, rfl⟩ | hr_odd
      · exfalso
        apply hnot
        simp only [evens, Finset.mem_image, Finset.mem_Icc]
        refine ⟨j, ?_, by omega⟩
        rcases hN_even with ⟨m, rfl⟩
        omega
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr_odd.pos) with hr1 | hr_gt
        · subst hr1
          have h2s : 2 * s ≠ 0 := by omega
          simp [zero_pow h2s]
        · rw [bernoulli_eq_zero_of_odd hr_odd hr_gt]
          simp
  rw [heven_sum, bernoulliOddSum_def]
  have hN1 : N - 1 + 1 = N := by omega
  have hN2 : (N - 1 - 1) / 2 = (N - 2) / 2 := by omega
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  push_cast
  have hcastN : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN1
  rw [hN1, hN2, hcastN]
  field_simp

/-- Representation of $C_{N - 1}(2s)$ via the $2s$-th iterate of the Euler differential operator
on the shifted Bernoulli Laurent function $F_N$:
$C_{N - 1}(2s) = \frac{2}{N} (D^{2s} F_N)(1)$ for even $N \ge 2$ and $s \ge 1$. -/
theorem bernoulliOddSum_two_mul_eq_eulerDeriv {N : ℕ} (hN_even : Even N) (hN : 2 ≤ N)
    {s : ℕ} (hs : 1 ≤ s) :
    (bernoulliOddSum (N - 1) (2 * s) : ℝ) =
      (2 / (N : ℝ)) * (eulerDeriv^[2 * s] (shiftedBernoulliLaurent N)) 1 := by
  have h1 : (1 : ℝ) ∈ ({0}ᶜ : Set ℝ) := Set.mem_compl_singleton_iff.mpr one_ne_zero
  let f₁ : ℝ → ℝ := fun x ↦ x ^ ((1 : ℤ) - (N : ℤ)) * Polynomial.aeval x (Polynomial.bernoulli N)
  let f₂ : ℝ → ℝ := fun x ↦ (bernoulli N : ℝ) * x ^ ((1 : ℤ) - (N : ℤ))
  have hsub_fn : shiftedBernoulliLaurent N = fun x ↦ f₁ x + (-1 : ℝ) * f₂ x := by
    ext x
    simp [f₁, f₂]
    ring
  have hlin : ∀ m : ℕ, Set.EqOn (eulerDeriv^[m] (fun x ↦ f₁ x + (-1 : ℝ) * f₂ x))
      (fun x ↦ eulerDeriv^[m] f₁ x + (-1 : ℝ) * eulerDeriv^[m] f₂ x) ({0}ᶜ : Set ℝ) := by
    intro m
    induction m with
    | zero =>
      intro x _
      rfl
    | succ m ih =>
      intro x hx
      have hf₁_diff : DifferentiableAt ℝ (eulerDeriv^[m] f₁) x := by
        have hf₁_smooth : ContDiffOn ℝ ⊤ f₁ ({0}ᶜ : Set ℝ) :=
          (contDiffOn_zpow_compl_zero ((1 : ℤ) - (N : ℤ))).mul
            ((Polynomial.bernoulli N).contDiff_aeval ⊤).contDiffOn
        have hsum_eq := iterate_eulerDeriv_eq_sum_range m isOpen_compl_singleton hf₁_smooth
        have hdiff_rhs : DifferentiableAt ℝ
            (fun y ↦ ∑ l ∈ Finset.range (m + 1),
              (Nat.stirlingSecond m l : ℝ) * y ^ l * iteratedDeriv l f₁ y) x :=
          DifferentiableAt.fun_sum fun l _ ↦
            ((differentiableAt_id.pow l).const_mul _).mul
              (differentiableAt_iteratedDeriv_of_contDiffOn isOpen_compl_singleton hf₁_smooth l hx)
        exact hdiff_rhs.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hx) hsum_eq)
      have hf₂_diff : DifferentiableAt ℝ (eulerDeriv^[m] f₂) x := by
        have hf₂_eq := iterate_eulerDeriv_const_mul_zpow_eqOn m (bernoulli N : ℝ)
          ((1 : ℤ) - (N : ℤ))
        have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx
        have hdiff_rhs : DifferentiableAt ℝ
            (fun y : ℝ ↦ (bernoulli N : ℝ) * (((1 : ℤ) - (N : ℤ) : ℤ) : ℝ) ^ m *
              y ^ ((1 : ℤ) - (N : ℤ))) x :=
          (differentiableAt_zpow.mpr (Or.inl hx0)).const_mul _
        exact hdiff_rhs.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hx) hf₂_eq)
      rw [Function.iterate_succ_apply', eulerDeriv_apply,
        (Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hx) ih).deriv_eq,
        deriv_fun_add hf₁_diff (hf₂_diff.const_mul (-1)), deriv_const_mul_field]
      simp [Function.iterate_succ_apply', eulerDeriv_apply]
      ring
  have heval :
      (eulerDeriv^[2 * s] (shiftedBernoulliLaurent N)) 1 =
        (eulerDeriv^[2 * s] f₁) 1 - (bernoulli N : ℝ) * (1 - (N : ℝ)) ^ (2 * s) := by
    rw [hsub_fn, hlin (2 * s) h1]
    have hf₂_val :
        (eulerDeriv^[2 * s] f₂) 1 = (bernoulli N : ℝ) * (1 - (N : ℝ)) ^ (2 * s) := by
      have hraw :=
        iterate_eulerDeriv_const_mul_zpow_eqOn (2 * s) (bernoulli N : ℝ) ((1 : ℤ) - (N : ℤ)) h1
      simpa [f₂] using hraw
    dsimp only
    rw [hf₂_val]
    ring
  rw [heval]
  have hcomb : (eulerDeriv^[2 * s] f₁) 1 =
      ((N : ℝ) / 2) * (bernoulliOddSum (N - 1) (2 * s) : ℝ) +
        (bernoulli N : ℝ) * (1 - (N : ℝ)) ^ (2 * s) :=
    iterate_eulerDeriv_zpow_mul_bernoulli_one_eq_bernoulliOddSum hN_even hN hs
  rw [hcomb]
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Leibniz product expansion of $F_N^{(\ell)}(1)$ for $N \ne 1$: since $B_N(1) = B_N$, the
$r = 0$ term vanishes and
$F_N^{(\ell)}(1) = \sum_{r = 1}^\ell \binom{\ell}{r} \big(x^{1 - N}\big)^{(\ell - r)}(1)
B_N^{(r)}(1)$. -/
theorem iteratedDeriv_shiftedBernoulliLaurent_one {N : ℕ} (hN : N ≠ 1) (l : ℕ) :
    iteratedDeriv l (shiftedBernoulliLaurent N) 1 =
      ∑ r ∈ Finset.Icc 1 l, (l.choose r : ℝ) *
        iteratedDeriv (l - r) (fun x : ℝ ↦ x ^ ((1 : ℤ) - (N : ℤ))) 1 *
        iteratedDeriv r (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.bernoulli N)) 1 := by
  let g : ℝ → ℝ := fun x ↦ x ^ ((1 : ℤ) - (N : ℤ))
  let H : ℝ → ℝ := fun x ↦ Polynomial.aeval x (Polynomial.bernoulli N) - (bernoulli N : ℝ)
  have hg : ContDiffAt ℝ l g 1 := contDiffAt_zpow_of_ne_zero ((1 : ℤ) - (N : ℤ)) one_ne_zero
  have hH : ContDiffAt ℝ l H 1 :=
    (((Polynomial.bernoulli N).contDiff_aeval l).sub contDiff_const).contDiffAt
  have hmul_eq : shiftedBernoulliLaurent N = fun x ↦ g x * H x := by rfl
  rw [hmul_eq, iteratedDeriv_fun_mul hg hH, ← Finset.sum_range_reflect]
  simp only [Nat.add_succ_sub_one, add_zero]
  rw [Finset.sum_range_succ']
  have hH0 : iteratedDeriv 0 H 1 = 0 := by
    have heval1 : Polynomial.aeval (1 : ℝ) (Polynomial.bernoulli N) = (bernoulli N : ℝ) := by
      have hq : (Polynomial.bernoulli N).eval 1 = bernoulli N := by
        rw [Polynomial.bernoulli_eval_one, bernoulli_eq_bernoulli'_of_ne_one hN]
      have hmap : Polynomial.aeval (1 : ℝ) (Polynomial.bernoulli N) =
          (((Polynomial.bernoulli N).eval 1 : ℚ) : ℝ) := by
        simpa using (Polynomial.aeval_algebraMap_apply ℝ (1 : ℚ) (Polynomial.bernoulli N))
      rw [hmap, hq]
    simp [H, heval1]
  simp only [tsub_zero, tsub_self, hH0, mul_zero, add_zero]
  have hIcc : Finset.Icc 1 l = (Finset.range l).image (· + 1) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hr
      exact ⟨r - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_range] at ha
  have ha_le : a + 1 ≤ l := by omega
  have hsub_cancel : l - (l - (a + 1)) = a + 1 := Nat.sub_sub_self ha_le
  have hchoose_symm : l.choose (l - (a + 1)) = l.choose (a + 1) := Nat.choose_symm ha_le
  have hH_succ : iteratedDeriv (a + 1) H 1 =
      iteratedDeriv (a + 1) (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.bernoulli N)) 1 := by
    have hH_add : H = fun z ↦ -(bernoulli N : ℝ) +
        Polynomial.aeval z (Polynomial.bernoulli N) := by
      ext z
      simp [H, sub_eq_neg_add]
    rw [hH_add, iteratedDeriv_const_add (Nat.succ_pos a)]
  simp only [hsub_cancel, hchoose_symm, hH_succ, g]

private theorem iteratedDeriv_zpow_one_eq_intCast (k : ℤ) (m : ℕ) :
    iteratedDeriv m (fun x : ℝ ↦ x ^ k) 1 =
      ((∏ i ∈ Finset.range m, (k - (i : ℤ)) : ℤ) : ℝ) := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_zpow]
  simp

/-- Iterated differentiation formula for Bernoulli polynomials:
$B_N^{(r)}(x) = \frac{N!}{(N - r)!} B_{N - r}(x)$ for every $r \le N$ and $x \in \mathbb{R}$. -/
theorem iteratedDeriv_aeval_bernoulli {N r : ℕ} (hr : r ≤ N) (x : ℝ) :
    iteratedDeriv r (fun y : ℝ ↦ Polynomial.aeval y (Polynomial.bernoulli N)) x =
      ((N.factorial : ℝ) / ((N - r).factorial : ℝ)) *
        Polynomial.aeval x (Polynomial.bernoulli (N - r)) := by
  induction r generalizing x with
  | zero =>
    have hfact : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    simp [div_self hfact]
  | succ r ih =>
    have hr_le : r ≤ N := Nat.le_of_succ_le hr
    have ih_fn : iteratedDeriv r (fun y : ℝ ↦ Polynomial.aeval y (Polynomial.bernoulli N)) =
        fun y : ℝ ↦ ((N.factorial : ℝ) / ((N - r).factorial : ℝ)) *
          Polynomial.aeval y (Polynomial.bernoulli (N - r)) :=
      funext (ih hr_le)
    rw [iteratedDeriv_succ, ih_fn, deriv_const_mul_field, Polynomial.deriv_aeval,
      Polynomial.derivative_bernoulli, map_mul, map_natCast]
    have hsub_eq : N - r = (N - (r + 1)) + 1 := by omega
    have hsub_one : N - r - 1 = N - (r + 1) := by omega
    have hfact_sub : ((N - r).factorial : ℝ) =
        ((N - r : ℕ) : ℝ) * ((N - (r + 1)).factorial : ℝ) := by
      conv_lhs => rw [hsub_eq, Nat.factorial_succ, ← hsub_eq]
      push_cast
      rfl
    have hNr_ne : ((N - r : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : N - r ≠ 0)
    have hfact_ne : ((N - (r + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hsub_one, hfact_sub]
    field_simp

/-- Evaluation at $x = 1$ of the $r$-th derivative of the $N$-th Bernoulli polynomial:
$B_N^{(r)}(1) = \frac{N!}{(N - r)!} B_{N - r}(1)$ for every $r \le N$. -/
theorem iteratedDeriv_aeval_bernoulli_one {N r : ℕ} (hr : r ≤ N) :
    iteratedDeriv r (fun y : ℝ ↦ Polynomial.aeval y (Polynomial.bernoulli N)) 1 =
      ((N.factorial : ℝ) / ((N - r).factorial : ℝ)) *
        Polynomial.aeval 1 (Polynomial.bernoulli (N - r)) :=
  iteratedDeriv_aeval_bernoulli hr 1

private theorem aeval_one_bernoulli_eq_bernoulli {m : ℕ} (hm : m ≠ 1) :
    Polynomial.aeval (1 : ℝ) (Polynomial.bernoulli m) = (bernoulli m : ℝ) := by
  have hmap : Polynomial.aeval (1 : ℝ) (Polynomial.bernoulli m) =
      (((Polynomial.bernoulli m).eval 1 : ℚ) : ℝ) := by
    simpa using (Polynomial.aeval_algebraMap_apply ℝ (1 : ℚ) (Polynomial.bernoulli m))
  rw [hmap, Polynomial.bernoulli_eval_one, bernoulli_eq_bernoulli'_of_ne_one hm]

private theorem iteratedDeriv_odd_aeval_bernoulli_one_eq_zero {N r : ℕ} (hN_even : Even N)
    (hr_odd : Odd r) (hr_hi : r + 2 ≤ N) :
    iteratedDeriv r (fun y : ℝ ↦ Polynomial.aeval y (Polynomial.bernoulli N)) 1 = 0 := by
  rw [iteratedDeriv_aeval_bernoulli_one (by omega : r ≤ N),
    aeval_one_bernoulli_eq_bernoulli (by omega : N - r ≠ 1)]
  have hodd_sub : Odd (N - r) := by
    rcases hN_even with ⟨a, rfl⟩
    rcases hr_odd with ⟨b, rfl⟩
    refine ⟨a - b - 1, ?_⟩
    omega
  rw [bernoulli_eq_zero_of_odd hodd_sub (by omega : 1 < N - r)]
  simp

/-- Identification of the normalized even derivative $\frac{2}{N} B_N^{(2i)}(1)$ with the scaled
Bernoulli ratio $T_{N, i}$ whenever $2i + 2 \le N$. -/
theorem two_div_mul_iteratedDeriv_even_aeval_bernoulli_one {N i : ℕ} (hi : 2 * i + 2 ≤ N) :
    (2 / (N : ℝ)) *
        iteratedDeriv (2 * i) (fun y : ℝ ↦ Polynomial.aeval y (Polynomial.bernoulli N)) 1 =
      (scaledBernoulliRatio N i : ℝ) := by
  rw [iteratedDeriv_aeval_bernoulli_one (by omega : 2 * i ≤ N),
    aeval_one_bernoulli_eq_bernoulli (by omega : N - 2 * i ≠ 1), scaledBernoulliRatio_def]
  have hN_succ : N = (N - 1) + 1 := by omega
  have hN_fact : (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
    conv_lhs => rw [hN_succ, Nat.factorial_succ, ← hN_succ]
    push_cast
    rfl
  have hN_ne : (N : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : N ≠ 0)
  have hsub_ne : ((N - 2 * i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  rw [hN_fact]
  field_simp

/-- Isolation of the top $2s$-th derivative in the Stirling expansion of $(D^{2s} F_N)(1)$ for
$s \ge 1$:
$(D^{2s} F_N)(1) = F_N^{(2s)}(1) + \sum_{\ell = 1}^{2s - 1}
\left\{ \begin{matrix} 2s \\ \ell \end{matrix} \right\} F_N^{(\ell)}(1)$. -/
theorem iterate_eulerDeriv_even_shiftedBernoulliLaurent_one (N : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (eulerDeriv^[2 * s] (shiftedBernoulliLaurent N)) 1 =
      iteratedDeriv (2 * s) (shiftedBernoulliLaurent N) 1 +
        ∑ l ∈ Finset.Icc 1 (2 * s - 1),
          (Nat.stirlingSecond (2 * s) l : ℝ) *
            iteratedDeriv l (shiftedBernoulliLaurent N) 1 := by
  have h1 : (1 : ℝ) ∈ ({0}ᶜ : Set ℝ) := Set.mem_compl_singleton_iff.mpr one_ne_zero
  rw [iterate_eulerDeriv_eq_sum_stirlingSecond (by omega : 1 ≤ 2 * s) isOpen_compl_singleton
    (contDiffOn_shiftedBernoulliLaurent N) h1]
  have hsplit : Finset.Icc 1 (2 * s) = insert (2 * s) (Finset.Icc 1 (2 * s - 1)) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : 2 * s ∉ Finset.Icc 1 (2 * s - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hnotMem, Nat.stirlingSecond_self]
  simp only [Nat.cast_one, one_pow, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp

private theorem two_div_mul_iteratedDeriv_shiftedBernoulliLaurent_eq_even_sum
    {N l : ℕ} (hN_even : Even N) (hl_hi : l + 2 ≤ N) :
    (2 / (N : ℝ)) * iteratedDeriv l (shiftedBernoulliLaurent N) 1 =
      ∑ r ∈ Finset.Icc 1 (l / 2),
        ((l.choose (2 * r) : ℤ) *
          (∏ j ∈ Finset.range (l - 2 * r), ((1 : ℤ) - (N : ℤ) - (j : ℤ))) : ℝ) *
          (scaledBernoulliRatio N r : ℝ) := by
  rw [iteratedDeriv_shiftedBernoulliLaurent_one (by omega : N ≠ 1) l, Finset.mul_sum]
  let evens := (Finset.Icc 1 (l / 2)).image (2 * ·)
  have hsub_evens : evens ⊆ Finset.Icc 1 l := by
    intro j hj
    simp only [evens, Finset.mem_image, Finset.mem_Icc] at hj ⊢
    rcases hj with ⟨r, hr, rfl⟩
    omega
  rw [← Finset.sum_subset hsub_evens]
  · rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have h2r : 2 * r + 2 ≤ N := by omega
    rw [iteratedDeriv_zpow_one_eq_intCast,
      ← two_div_mul_iteratedDeriv_even_aeval_bernoulli_one h2r]
    push_cast
    ring
  · intro j hj hnot
    rw [Finset.mem_Icc] at hj
    rcases Nat.even_or_odd j with ⟨r, rfl⟩ | hj_odd
    · exfalso
      apply hnot
      simp only [evens, Finset.mem_image, Finset.mem_Icc]
      exact ⟨r, by omega, by omega⟩
    · rw [iteratedDeriv_odd_aeval_bernoulli_one_eq_zero hN_even hj_odd (by omega : j + 2 ≤ N)]
      simp

/-- Unitriangular integral recurrence for the scaled Bernoulli ratios $T_{N, s}$: for even $N$
and $1 \le s \le \frac{N - 2}{2}$, there exist integers $a_r$ such that
$T_{N, s} = C_{N - 1}(2s) - \sum_{r = 1}^{s - 1} a_r T_{N, r}$. -/
theorem exists_int_scaledBernoulliRatio_eq_bernoulliOddSum_sub_sum {N : ℕ} (hN_even : Even N)
    {s : ℕ} (hs_lo : 1 ≤ s) (hs_hi : s ≤ (N - 2) / 2) :
    ∃ a : ℕ → ℤ,
      scaledBernoulliRatio N s =
        bernoulliOddSum (N - 1) (2 * s) -
          ∑ r ∈ Finset.Icc 1 (s - 1), (a r : ℚ) * scaledBernoulliRatio N r := by
  let gInt : ℕ → ℤ := fun m ↦ ∏ j ∈ Finset.range m, ((1 : ℤ) - (N : ℤ) - (j : ℤ))
  let a : ℕ → ℤ := fun r ↦
    ((2 * s).choose (2 * r) : ℤ) * gInt (2 * s - 2 * r) +
      ∑ l ∈ Finset.Icc 1 (2 * s - 1),
        if r ≤ l / 2 then
          (Nat.stirlingSecond (2 * s) l : ℤ) * (l.choose (2 * r) : ℤ) * gInt (l - 2 * r)
        else 0
  refine ⟨a, ?_⟩
  have h2s_hi : 2 * s + 2 ≤ N := by
    rcases hN_even with ⟨m, rfl⟩
    omega
  have hreal :
      (bernoulliOddSum (N - 1) (2 * s) : ℝ) =
        (scaledBernoulliRatio N s : ℝ) +
          ∑ r ∈ Finset.Icc 1 (s - 1), (a r : ℝ) * (scaledBernoulliRatio N r : ℝ) := by
    rw [bernoulliOddSum_two_mul_eq_eulerDeriv hN_even (by omega : 2 ≤ N) hs_lo,
      iterate_eulerDeriv_even_shiftedBernoulliLaurent_one N hs_lo, mul_add,
      two_div_mul_iteratedDeriv_shiftedBernoulliLaurent_eq_even_sum hN_even h2s_hi]
    have hdiv2 : (2 * s) / 2 = s := by omega
    rw [hdiv2]
    have hsplit_s : Finset.Icc 1 s = insert s (Finset.Icc 1 (s - 1)) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem_s : s ∉ Finset.Icc 1 (s - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit_s, Finset.sum_insert hnotMem_s]
    have htop_s :
        (((2 * s).choose (2 * s) : ℤ) *
            (∏ j ∈ Finset.range (2 * s - 2 * s), ((1 : ℤ) - (N : ℤ) - (j : ℤ))) : ℝ) *
            (scaledBernoulliRatio N s : ℝ) =
          (scaledBernoulliRatio N s : ℝ) := by simp
    rw [htop_s, add_assoc]
    congr 1
    rw [Finset.mul_sum]
    have hinner :
        ∑ l ∈ Finset.Icc 1 (2 * s - 1),
            (2 / (N : ℝ)) *
              ((Nat.stirlingSecond (2 * s) l : ℝ) *
                iteratedDeriv l (shiftedBernoulliLaurent N) 1) =
          ∑ l ∈ Finset.Icc 1 (2 * s - 1),
            ∑ r ∈ Finset.Icc 1 (s - 1),
              (if r ≤ l / 2 then
                ((Nat.stirlingSecond (2 * s) l : ℤ) * (l.choose (2 * r) : ℤ) *
                  gInt (l - 2 * r) : ℝ)
              else 0) * (scaledBernoulliRatio N r : ℝ) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      have hl_hi : l + 2 ≤ N := by omega
      have hrewrite :
          (2 / (N : ℝ)) *
              ((Nat.stirlingSecond (2 * s) l : ℝ) *
                iteratedDeriv l (shiftedBernoulliLaurent N) 1) =
            (Nat.stirlingSecond (2 * s) l : ℝ) *
              ((2 / (N : ℝ)) * iteratedDeriv l (shiftedBernoulliLaurent N) 1) := by ring
      rw [hrewrite, two_div_mul_iteratedDeriv_shiftedBernoulliLaurent_eq_even_sum hN_even hl_hi,
        Finset.mul_sum]
      have hl_half : l / 2 ≤ s - 1 := by omega
      have hsub_Icc : Finset.Icc 1 (l / 2) ⊆ Finset.Icc 1 (s - 1) :=
        Finset.Icc_subset_Icc_right hl_half
      rw [← Finset.sum_subset hsub_Icc]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_le : r ≤ l / 2 := (Finset.mem_Icc.mp hr).2
        rw [ite_eq_left hr_le]
        simp only [gInt]
        push_cast
        ring
      · intro r hr hnot
        have hr_gt : ¬ r ≤ l / 2 := fun hle ↦
          hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, hle⟩)
        simp [hr_gt]
    rw [hinner, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_mul, ← add_mul]
    congr 1
    simp only [a, gInt, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> simp [mul_assoc]
  have hrat :
      bernoulliOddSum (N - 1) (2 * s) =
        scaledBernoulliRatio N s +
          ∑ r ∈ Finset.Icc 1 (s - 1), (a r : ℚ) * scaledBernoulliRatio N r := by
    exact_mod_cast hreal
  linarith

/-! ### Main triangular Bernoulli integrality theorem -/

private theorem int_range_add {q₁ q₂ : ℚ} (hq₁ : q₁ ∈ Set.range (Int.cast : ℤ → ℚ))
    (hq₂ : q₂ ∈ Set.range (Int.cast : ℤ → ℚ)) :
    q₁ + q₂ ∈ Set.range (Int.cast : ℤ → ℚ) := by
  rcases hq₁ with ⟨z₁, rfl⟩
  rcases hq₂ with ⟨z₂, rfl⟩
  exact ⟨z₁ + z₂, by push_cast; rfl⟩

private theorem int_range_sub {q₁ q₂ : ℚ} (hq₁ : q₁ ∈ Set.range (Int.cast : ℤ → ℚ))
    (hq₂ : q₂ ∈ Set.range (Int.cast : ℤ → ℚ)) :
    q₁ - q₂ ∈ Set.range (Int.cast : ℤ → ℚ) := by
  rcases hq₁ with ⟨z₁, rfl⟩
  rcases hq₂ with ⟨z₂, rfl⟩
  exact ⟨z₁ - z₂, by push_cast; rfl⟩

private theorem int_range_sum {ι : Type*} (I : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ I, f i ∈ Set.range (Int.cast : ℤ → ℚ)) :
    (∑ i ∈ I, f i) ∈ Set.range (Int.cast : ℤ → ℚ) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i J hi ih =>
    rw [Finset.sum_insert hi]
    exact int_range_add (hf i (Finset.mem_insert_self i J))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- If $k > 1$ is odd and the weighted Bernoulli odd-power sum $C_k(v)$ is an integer for every
$v \ge 1$, then $2 \frac{k!}{h!} B_h$ is an integer for every even integer $h \in [2, k - 1]$. -/
theorem two_mul_factorial_div_bernoulli_mem_int_range {k : ℕ} (hk : 1 < k) (hk_odd : Odd k)
    (hC : ∀ v : ℕ, 1 ≤ v → bernoulliOddSum k v ∈ Set.range (Int.cast : ℤ → ℚ))
    {h : ℕ} (hh_even : Even h) (hh_lo : 2 ≤ h) (hh_hi : h ≤ k - 1) :
    2 * ((k.factorial : ℚ) / (h.factorial : ℚ)) * bernoulli h ∈
      Set.range (Int.cast : ℤ → ℚ) := by
  let N : ℕ := k + 1
  have hN_even : Even N := hk_odd.add_odd odd_one
  have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_of_lt hk)
  have hNh : h + 2 ≤ N := by
    dsimp [N]
    linarith [hh_hi, hk_sub]
  have hall : ∀ s : ℕ, 1 ≤ s → s ≤ (N - 2) / 2 →
      scaledBernoulliRatio N s ∈ Set.range (Int.cast : ℤ → ℚ) := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs_lo hs_hi
      obtain ⟨a, ha⟩ :=
        exists_int_scaledBernoulliRatio_eq_bernoulliOddSum_sub_sum hN_even hs_lo hs_hi
      rw [ha]
      have hN_sub : N - 1 = k := Nat.add_sub_cancel k 1
      have hC_int : bernoulliOddSum (N - 1) (2 * s) ∈ Set.range (Int.cast : ℤ → ℚ) := by
        rw [hN_sub]
        exact hC (2 * s) (by omega)
      refine int_range_sub hC_int
        (int_range_sum (Finset.Icc 1 (s - 1))
          (fun r ↦ (a r : ℚ) * scaledBernoulliRatio N r) fun r hr ↦ ?_)
      rw [Finset.mem_Icc] at hr
      have hr_int : scaledBernoulliRatio N r ∈ Set.range (Int.cast : ℤ → ℚ) :=
        ih r (by omega) hr.1 (by omega)
      rcases hr_int with ⟨z, hz⟩
      exact ⟨a r * z, by rw [← hz]; push_cast; ring⟩
  let s : ℕ := (N - h) / 2
  have hs_lo : 1 ≤ s := by
    dsimp [s]
    omega
  have hs_hi : s ≤ (N - 2) / 2 := Nat.div_le_div_right (Nat.sub_le_sub_left hh_lo N)
  have hNs : N - 2 * s = h := by
    rcases hN_even with ⟨m, hm⟩
    rcases hh_even with ⟨j, rfl⟩
    dsimp [s] at hm ⊢
    omega
  have hTs_eq : scaledBernoulliRatio N s =
      2 * ((k.factorial : ℚ) / (h.factorial : ℚ)) * bernoulli h := by
    rw [scaledBernoulliRatio_def, hNs]
    rfl
  rw [← hTs_eq]
  exact hall s hs_lo hs_hi

end Papers.arxiv_2606_01633
