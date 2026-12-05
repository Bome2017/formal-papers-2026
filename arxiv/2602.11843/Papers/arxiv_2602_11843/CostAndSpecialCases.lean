module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Sao, "Fast Evaluation of Truncated
   Neumann Series by Low-Product Radix Kernels", arXiv:2602.11843v1,
   https://arxiv.org/abs/2602.11843v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2602_11843.Background
public import Papers.arxiv_2602_11843.Defs
public import Papers.arxiv_2602_11843.GeneralFramework
public import Papers.arxiv_2602_11843.Radix9

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost Analysis, Corollary 5.10, Special Cases, and Non-Vacuity

Formalizes Section 5.4 (`src/costanalysis.tex:3-66`), Section 5.5 (`src/costanalysis.tex:67-88`),
Table 1 (`tab:compare`), Table 2 pure-power counts (`tab:results`, `src/numerics.tex:30-46`),
and joint non-vacuity witnesses on concrete non-diagonal real matrices for Piyush Sao,
*Fast Evaluation of Truncated Neumann Series by Low-Product Radix Kernels* (`arXiv:2602.11843v1`),
under standard Lean axioms.

## Main declarations

- `generalCost_eq`, `generalCost_pow`: Equation `(7)` (`eq:generalcost`),
  $(\mu_m + 2) \log_m k = ((\mu_m + 2) / \log_2 m) \log_2 k$.
- `four_le_minMulCost_of_isApproxRadixKernel15`, `minMulCost_eq_four_of_isApproxRadixKernel15`:
  degree-doubling optimality $\mu(f) = 4$ for any 4-product approximate radix-15 kernel.
- `asympCoeff_radix15_bounds`, `cor_radix15_coeff`: Corollary 5.10 (`cor:radix15coeff`),
  radix-15 asymptotic coefficient $6 / \log_2 15 \in (1.535, 1.536)$ ($\approx 1.54$).
- `asympCoeff_radix15_lt_radix9`, `asympCoeff_strict_chain`, `radix9_vs_binary_pow10`,
  `table2_pure_power_counts`: Table 1 asymptotic comparisons, $k = 9^{10}$ GEMM savings, and
  Table 2 pure-power product counts.
- `hensel_kernel_errorMap`, `hensel_iter_step`, `hensel_iter_residual`, `hensel_iter_approxInv`,
  `hensel_cost_and_coeff`: Section 5.5 special case of Hensel lifting ($m = 2$).
- `exact_radix_iterErrorMap`, `exact_radix_iterResidual`, `exact_radix_iterPoly`,
  `exact_radix_iterApproxInv`: Section 5.5 special case of exact radix-$m$ telescoping.
- `nonvacuity_generalFramework_spillover`, `nonvacuity_radix9_matrix`: joint non-vacuity
  witnesses on a non-diagonal $2 \times 2$ real matrix.
-/

public section

namespace Papers.arxiv_2602_11843

open scoped Polynomial
open Polynomial Finset

/-! ### General Cost Formula (Equation 7) and Corollary 5.10 -/

/-- Equation `(7)` (`eq:generalcost`, `src/costanalysis.tex:12-16`): for any radix $m \ge 2$ and
kernel cost $\mu$, the product count $(\mu + 2) \log_m k$ equals
$\frac{\mu + 2}{\log_2 m} \log_2 k = \mathrm{asympCoeff}(m, \mu + 2) \cdot \log_2 k$. -/
theorem generalCost_eq {m : ℕ} (hm : 2 ≤ m) (μ : ℕ) (k : ℝ) :
    ((μ + 2 : ℕ) : ℝ) * Real.logb (m : ℝ) k =
      asympCoeff m (μ + 2) * Real.logb 2 k := by
  have hm_real : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogm : Real.log (m : ℝ) ≠ 0 := (Real.log_pos hm_real).ne'
  rw [asympCoeff_def, Real.logb, Real.logb, Real.logb]
  field_simp [hlog2, hlogm]

/-- At a pure power $k = m^t$ ($m \ge 2$), $t$ steps of cost $\mu + 2$ use
$(\mu + 2) t = \mathrm{asympCoeff}(m, \mu + 2) \cdot \log_2(m^t)$ products. -/
theorem generalCost_pow {m : ℕ} (hm : 2 ≤ m) (μ t : ℕ) :
    (((μ + 2) * t : ℕ) : ℝ) =
      asympCoeff m (μ + 2) * Real.logb 2 ((m ^ t : ℕ) : ℝ) := by
  have hm_real : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hlogm : Real.logb (m : ℝ) ((m ^ t : ℕ) : ℝ) = (t : ℝ) := by
    rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hm_real, mul_one]
  rw [← generalCost_eq hm μ ((m ^ t : ℕ) : ℝ), hlogm]
  push_cast
  ring

/-- Any approximate radix-15 kernel over a nontrivial commutative ring has degree at least $14$,
hence requires at least $\lceil \log_2 14 \rceil = 4$ non-scalar multiplications. -/
theorem four_le_minMulCost_of_isApproxRadixKernel15 {R : Type*} [CommRing R] [Nontrivial R]
    {f : R[X]} (hf : IsApproxRadixKernel 15 f) (hex : ∃ p, HasMulCost p f) :
    4 ≤ minMulCost f := by
  apply le_minMulCost_of_forall hex
  intro p hp
  have h14 : f.coeff 14 = 1 := (isApproxRadixKernel_iff_coeff 15 f).mp hf 14 (by norm_num)
  have hdeg : 14 ≤ f.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [h14]; exact one_ne_zero)
  have hpow : 14 ≤ 2 ^ p := le_trans hdeg (natDegree_le_two_pow_of_hasMulCost hp)
  by_contra hlt
  have hle : p ≤ 3 := by omega
  have h2p : 2 ^ p ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hle
  omega

/-- Any approximate radix-15 kernel computable in 4 products attains optimal cost $\mu(f) = 4$. -/
theorem minMulCost_eq_four_of_isApproxRadixKernel15 {R : Type*} [CommRing R] [Nontrivial R]
    {f : R[X]} (hf : IsApproxRadixKernel 15 f) (h4 : HasMulCost 4 f) :
    minMulCost f = 4 :=
  le_antisymm (minMulCost_le_of_hasMulCost h4)
    (four_le_minMulCost_of_isApproxRadixKernel15 hf ⟨4, h4⟩)

/-- Tight bounds on the radix-15 asymptotic coefficient:
$6 / \log_2 15 \in (1.535, 1.536)$ (rounded to $1.54$ in Section 4 and Corollary 5.10). -/
theorem asympCoeff_radix15_bounds :
    (1.535 : ℝ) < asympCoeff 15 6 ∧ asympCoeff 15 6 < 1.536 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog15 : 0 < Real.log 15 := Real.log_pos (by norm_num)
  have hlogb : 0 < Real.logb 2 15 := div_pos hlog15 hlog2
  rw [asympCoeff_def]
  push_cast
  constructor
  · rw [lt_div_iff₀ hlogb, Real.logb, mul_div_assoc', div_lt_iff₀ hlog2]
    have hpow : (15 : ℝ) ^ (43 : ℕ) < (2 : ℝ) ^ (168 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · rw [div_lt_iff₀ hlogb, Real.logb, mul_div_assoc', lt_div_iff₀ hlog2]
    have hpow : (2 : ℝ) ^ (125 : ℕ) < (15 : ℝ) ^ (32 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith

/-- Corollary 5.10 (`cor:radix15coeff`, `src/costanalysis.tex:18-23`):
if $f \in \mathbb{R}[X]$ is an approximate radix-15 kernel with $\mu(f) = 4$, then for any real
matrix $A \in \mathbb{R}^{\iota \times \iota}$ and step count $t$:
1. $t$ steps of the general radix-kernel iteration achieve prefix accuracy $k = 15^t$
   (residual $O(A^{15^t})$ and approximate inverse $\sum_{j=0}^{15^t - 1} A^j + O(A^{15^t})$);
2. the total product count $(\mu(f) + 2) t$ equals
   $\mathrm{asympCoeff}(15, \mu(f) + 2) \cdot \log_2(15^t)$;
3. the asymptotic coefficient $\mathrm{asympCoeff}(15, \mu(f) + 2) = 6 / \log_2 15$ lies in
   $(1.535, 1.536)$ ($\approx 1.54$). -/
theorem cor_radix15_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ[X]} (hf : IsApproxRadixKernel 15 f) (hcost : minMulCost f = 4)
    (A : Matrix ι ι ℝ) (t : ℕ) :
    (iterResidual f A t = Polynomial.aeval A (iterErrorMap f t) ∧
      (∃ Q : ℝ[X], iterErrorMap f t = X ^ (15 ^ t) * Q ∧
        iterResidual f A t = A ^ (15 ^ t) * Polynomial.aeval A Q) ∧
      (∃ H : ℝ[X], iterPoly f t = neumannSeries (15 ^ t) X + X ^ (15 ^ t) * H ∧
        iterApproxInv f A t = neumannSeries (15 ^ t) A + A ^ (15 ^ t) * Polynomial.aeval A H)) ∧
    (((minMulCost f + 2) * t : ℕ) : ℝ) =
      asympCoeff 15 (minMulCost f + 2) * Real.logb 2 ((15 ^ t : ℕ) : ℝ) ∧
    asympCoeff 15 (minMulCost f + 2) = 6 / Real.logb 2 15 ∧
    (1.535 : ℝ) < asympCoeff 15 (minMulCost f + 2) ∧
    asympCoeff 15 (minMulCost f + 2) < 1.536 := by
  refine ⟨generalRadixIter_matrix_spec hf A t, ?_, ?_, ?_, ?_⟩
  · exact generalCost_pow (by norm_num) (minMulCost f) t
  · rw [hcost, asympCoeff_def]
    norm_num
  · rw [hcost]
    exact asympCoeff_radix15_bounds.1
  · rw [hcost]
    exact asympCoeff_radix15_bounds.2

/-! ### Table 1 Comparisons, $k = 9^{10}$ Example, and Table 2 Pure-Power Counts -/

/-- Radix-15 strictly improves on radix-9: $6 / \log_2 15 < 5 / \log_2 9$. -/
theorem asympCoeff_radix15_lt_radix9 : asympCoeff 15 6 < asympCoeff 9 5 := by
  linarith [asympCoeff_radix15_bounds.2, asympCoeff_radix9_bounds.1]

/-- Complete Table 1 (`tab:compare`, `src/costanalysis.tex:35-53`) asymptotic ranking:
$\text{Radix-15} < \text{Radix-9} < \text{Quinary} < \text{Ternary} < \text{Binary}
< \text{Westreich}$. -/
theorem asympCoeff_strict_chain :
    asympCoeff 15 6 < asympCoeff 9 5 ∧
    asympCoeff 9 5 < asympCoeff 5 4 ∧
    asympCoeff 5 4 < asympCoeff 3 3 ∧
    asympCoeff 3 3 < asympCoeff 2 2 ∧
    asympCoeff 2 2 < (3 : ℝ) :=
  ⟨asympCoeff_radix15_lt_radix9,
   asympCoeff_radix9_lt_quinary,
   asympCoeff_quinary_lt_ternary,
   by linarith [asympCoeff_three_three_bounds.2, asympCoeff_two_two],
   by rw [asympCoeff_two_two]; norm_num⟩

/-- Example from Section 5.4 (`src/costanalysis.tex:57-59`): for
$k = 9^{10} \approx 3.5 \times 10^9$, radix-9 requires $5 \times 10 = 50$ products versus
$2 \log_2(9^{10}) \in (63, 64)$ for binary splitting (a saving of 13 GEMMs). -/
theorem radix9_vs_binary_pow10 :
    34 * 10 ^ 8 < 9 ^ 10 ∧ 9 ^ 10 < 35 * 10 ^ 8 ∧
    5 * 10 = 50 ∧
    (63 : ℝ) < 2 * Real.logb 2 ((9 ^ 10 : ℕ) : ℝ) ∧
    2 * Real.logb 2 ((9 ^ 10 : ℕ) : ℝ) < 64 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [Nat.cast_pow, Real.logb_pow, Real.logb]
    push_cast
    rw [mul_div_assoc', mul_div_assoc', lt_div_iff₀ hlog2]
    have hpow : (2 : ℝ) ^ (63 : ℕ) < (9 : ℝ) ^ (20 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · rw [Nat.cast_pow, Real.logb_pow, Real.logb]
    push_cast
    rw [mul_div_assoc', mul_div_assoc', div_lt_iff₀ hlog2]
    have hpow : (9 : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (64 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith

/-- Exact pure-power product counts in Table 2 (`tab:results`, `src/numerics.tex:30-46`),
comparing the binary baseline $2 \lceil \log_2 k \rceil$ against $C(m) \cdot t$ at $k = m^t$. -/
theorem table2_pure_power_counts :
    (2 * Nat.clog 2 (5 ^ 3) = 14 ∧ 4 * 3 = 12) ∧
    (2 * Nat.clog 2 (5 ^ 4) = 20 ∧ 4 * 4 = 16) ∧
    (2 * Nat.clog 2 (9 ^ 2) = 14 ∧ 5 * 2 = 10) ∧
    (2 * Nat.clog 2 (9 ^ 3) = 20 ∧ 5 * 3 = 15) ∧
    (2 * Nat.clog 2 (15 ^ 2) = 16 ∧ 6 * 2 = 12) ∧
    (2 * Nat.clog 2 (15 ^ 3) = 24 ∧ 6 * 3 = 18) := by
  decide

/-! ### Section 5.5 Special Cases: Hensel Lifting ($m = 2$) and Exact Radix-$m$ -/

/-- For the exact radix-$m$ kernel $f = T_m$, the $n$-fold iterated error map is
$E^{[n]}(X) = X^{m^n}$. -/
theorem exact_radix_iterErrorMap {R : Type*} [CommRing R] (m n : ℕ) :
    iterErrorMap (neumannSeries m (X : R[X])) n = X ^ (m ^ n) := by
  induction n with
  | zero =>
    simp [iterErrorMap_zero]
  | succ n ih =>
    rw [iterErrorMap_succ, ih, errorMap_neumannSeries, pow_comp, X_comp, ← pow_mul, ← pow_succ]

/-- Section 5.5 (`src/costanalysis.tex:76-78`, Exact radix-$m$):
for $f = T_m$, the residual iterate is $R_n = A^{m^n}$. -/
theorem exact_radix_iterResidual {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (m : ℕ) (a : A) (n : ℕ) :
    iterResidual (neumannSeries m (X : R[X])) a n = a ^ (m ^ n) := by
  rw [iterResidual_eq_aeval, exact_radix_iterErrorMap, map_pow, Polynomial.aeval_X]

/-- For the exact radix-$m$ kernel $f = T_m$, the $n$-th accumulated polynomial equals
$P_n(X) = T_{m^n}(X) = \sum_{j=0}^{m^n - 1} X^j$. -/
theorem exact_radix_iterPoly {R : Type*} [CommRing R] (m n : ℕ) :
    iterPoly (neumannSeries m (X : R[X])) n = neumannSeries (m ^ n) (X : R[X]) := by
  induction n with
  | zero =>
    simp [iterPoly_zero]
  | succ n ih =>
    rw [iterPoly_succ, ih, exact_radix_iterErrorMap, neumannSeries_pow_succ]
    congr 1
    rw [neumannSeries_def, neumannSeries_def, Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_comp, X_comp, ← pow_mul, mul_comm]

/-- Section 5.5 (`src/costanalysis.tex:76-78`, Exact radix-$m$):
for $f = T_m$, the general radix-kernel iteration recovers the exact telescoping update
$Y_n = S_{m^n}(A) = \sum_{j=0}^{m^n - 1} A^j$. -/
theorem exact_radix_iterApproxInv {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (m : ℕ) (a : A) (n : ℕ) :
    iterApproxInv (neumannSeries m (X : R[X])) a n = neumannSeries (m ^ n) a := by
  rw [iterApproxInv_eq_aeval, exact_radix_iterPoly, aeval_neumannSeries_X]

/-- Section 5.5 (`src/costanalysis.tex:71-74`, Hensel lifting):
for $m = 2$, $f(X) = 1 + X = T_2(X)$ has error map $E(X) = X^2$. -/
theorem hensel_kernel_errorMap {R : Type*} [CommRing R] :
    (1 + X : R[X]) = neumannSeries 2 (X : R[X]) ∧ errorMap (1 + X : R[X]) = X ^ 2 := by
  have h2 : (1 + X : R[X]) = neumannSeries 2 (X : R[X]) := by
    rw [neumannSeries_succ, neumannSeries_one, pow_one]
  refine ⟨h2, ?_⟩
  rw [h2, errorMap_neumannSeries]

/-- Section 5.5 (`src/costanalysis.tex:71-74`, Hensel lifting update):
with $f(X) = 1 + X$ and $M = 1 - a$, the general radix-kernel iteration reduces to the
Newton–Schulz / Hensel lifting step $Y_{n+1} = Y_n (1 + R_n) = Y_n (2 - M Y_n)$. -/
theorem hensel_iter_step {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (a : A) (n : ℕ) :
    iterApproxInv (1 + X : R[X]) a (n + 1) =
      iterApproxInv (1 + X : R[X]) a n *
        (2 - (1 - a) * iterApproxInv (1 + X : R[X]) a n) := by
  rw [iterApproxInv_succ, map_add, map_one, Polynomial.aeval_X, iterResidual_eq_one_sub]
  congr 1
  rw [one_add_one_eq_two.symm, add_sub_assoc]

/-- Section 5.5 (Hensel lifting iterates): $R_n = a^{2^n}$ and $Y_n = S_{2^n}(a)$. -/
theorem hensel_iter_residual_and_approxInv {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (a : A) (n : ℕ) :
    iterResidual (1 + X : R[X]) a n = a ^ (2 ^ n) ∧
      iterApproxInv (1 + X : R[X]) a n = neumannSeries (2 ^ n) a := by
  rw [hensel_kernel_errorMap.1]
  exact ⟨exact_radix_iterResidual 2 a n, exact_radix_iterApproxInv 2 a n⟩

/-- Section 5.5 (Hensel lifting cost): $\mu_2 = 0$ and asymptotic coefficient
$2 / \log_2 2 = 2.00$. -/
theorem hensel_cost_and_coeff :
    minMulCost (1 + X : ℝ[X]) = 0 ∧ asympCoeff 2 2 = 2 := by
  rw [hensel_kernel_errorMap.1]
  exact ⟨minMulCost_radix2, asympCoeff_two_two⟩

/-! ### Joint Non-Vacuity Witnesses on Concrete Non-Diagonal Real Matrices -/

/-- Joint non-vacuity witness for the general radix-kernel framework
(Lemmas 5.3, 5.5, 5.6, 5.7, 5.9 and Remark 5.8):
the spillover kernel $f(X) = T_5(X) + \frac{1}{5} X^5 \in \mathbb{R}[X]$ and the non-diagonal
upper-triangular $2 \times 2$ real matrix $A = \begin{pmatrix} 1/4 & 1/8 \\ 0 & 1/2 \end{pmatrix}$
jointly satisfy `IsApproxRadixKernel 5 f`, nonzero spillover (`¬ IsExactRadixKernel 5 f`),
analytic stability $|c| = 4/5 < 1$, and all conclusions of `generalRadixIter_matrix_spec`. -/
theorem nonvacuity_generalFramework_spillover :
    let f : ℝ[X] := neumannSeries 5 X + C (1 / 5 : ℝ) * X ^ 5
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), (1 / 8 : ℝ); (0 : ℝ), (1 / 2 : ℝ)]
    IsApproxRadixKernel 5 f ∧
    ¬ IsExactRadixKernel 5 f ∧
    |(errorMap f).coeff 5| < 1 ∧
    ∀ n : ℕ,
      iterResidual f A n = Polynomial.aeval A (iterErrorMap f n) ∧
      (∃ Q : ℝ[X], iterErrorMap f n = X ^ (5 ^ n) * Q ∧
        iterResidual f A n = A ^ (5 ^ n) * Polynomial.aeval A Q) ∧
      (∃ H : ℝ[X], iterPoly f n = neumannSeries (5 ^ n) X + X ^ (5 ^ n) * H ∧
        iterApproxInv f A n = neumannSeries (5 ^ n) A + A ^ (5 ^ n) * Polynomial.aeval A H) := by
  dsimp only
  have hf : IsApproxRadixKernel 5 (neumannSeries 5 (X : ℝ[X]) + C (1 / 5 : ℝ) * X ^ 5) := by
    rw [isApproxRadixKernel_iff_coeff]
    intro j hj
    simp only [coeff_add, neumannSeries_X_coeff, hj, ↓reduceIte, coeff_C_mul_X_pow]
    have hne : j ≠ 5 := by omega
    simp [hne]
  have hnotexact : ¬ IsExactRadixKernel 5 (neumannSeries 5 (X : ℝ[X]) + C (1 / 5 : ℝ) * X ^ 5) := by
    intro hex
    have h5 := ((isExactRadixKernel_iff 5 _).mp hex).2 5 le_rfl
    simp [neumannSeries_X_coeff] at h5
  have hlead :
      |(errorMap (neumannSeries 5 (X : ℝ[X]) + C (1 / 5 : ℝ) * X ^ 5)).coeff 5| < 1 := by
    rw [errorMap_coeff_eq (by norm_num) hf]
    simp only [coeff_add, neumannSeries_X_coeff, lt_irrefl, ↓reduceIte, zero_add,
      coeff_C_mul_X_pow]
    norm_num
  exact ⟨hf, hnotexact, hlead, fun n => generalRadixIter_matrix_spec hf _ n⟩

/-- Joint non-vacuity witness for Theorem 3.1 (`radix9_kernel_matrix_eq`) and exact radix-9
iteration on a concrete non-diagonal $2 \times 2$ real matrix. -/
theorem nonvacuity_radix9_matrix :
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), (1 / 8 : ℝ); (0 : ℝ), (1 / 2 : ℝ)]
    let U := B ^ 2
    let V := U * (B + (2 : ℝ) • U)
    let P := (3 / 20 : ℝ) • B + (2 : ℝ) • U + V
    let Q := (11 / 40 : ℝ) • B - (1 / 8 : ℝ) • U + (1 / 4 : ℝ) • V
    let W := P * Q
    W + 1 + B + (767 / 800 : ℝ) • U + (15 / 32 : ℝ) • V = neumannSeries 9 B ∧
    iterApproxInv (neumannSeries 9 (X : ℝ[X])) B 2 = neumannSeries 81 B ∧
    iterResidual (neumannSeries 9 (X : ℝ[X])) B 2 = B ^ 81 := by
  dsimp only
  exact ⟨radix9_kernel_matrix_eq _,
    exact_radix_iterApproxInv 9 _ 2,
    exact_radix_iterResidual 9 _ 2⟩

end Papers.arxiv_2602_11843

end
