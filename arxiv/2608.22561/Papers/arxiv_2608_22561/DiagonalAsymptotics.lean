module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gómez-Aíza, "Young-lattice
   diagonals and a doubly graded multiple-zeta decomposition of $e^γ$", arXiv:2608.22561 (v1),
   https://arxiv.org/abs/2608.22561v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Papers.arxiv_2608_22561.Defs

import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2608_22561.AnalyticTools
import Papers.arxiv_2608_22561.DiagonalGenerating
import Papers.arxiv_2608_22561.PartitionDecomposition

/-!
# Fixed-Excess Diagonal Asymptotics: Separating the Dominant Factor

Formalizes the analytic separation of the finite diagonal product into its classical Gamma-ratio
factor and convergent remainder product $R_n(u, z) \to R(u, z)$, normal convergence and derivative
commutation, analyticity and conjugation symmetry of $K_r(z)$, and the locally uniform asymptotic
$D_r(n; z) = n^z (K_r(z) + o(1))$ (with all fixed $z$-derivatives) and $D_r(n; 1) \sim C_r n$
under standard Lean axioms.

## Main declarations

* `one_add_div_ne_zero_of_re_pos`, `Gamma_one_add_ne_zero_of_re_pos`,
  `prod_one_add_phi_eq_mul_R_n`, `prod_one_add_div_eq_gamma_ratio`: factorization of
  $\prod_{q=1}^n (1 + z\phi_q(u))$ into $\frac{\Gamma(n+1+z)}{\Gamma(1+z)\Gamma(n+1)} R_n(u, z)$.
* `norm_phi_sub_inv_le`, `norm_phi_sub_inv_sub_div_two_sq_le`: uniform compact bounds
  $\phi_q(u) = 1/q + O(q^{-2})$ and $\phi_q(u) = 1/q + u/(2q^2) + O(q^{-3})$.
* `hasProdLocallyUniformlyOn_R_inf`, `tendstoLocallyUniformlyOn_R_n`,
  `tendstoLocallyUniformlyOn_taylorCoeff_R_n`,
  `tendstoLocallyUniformlyOn_iteratedDeriv_taylorCoeff_R_n`: normal / locally uniform convergence
  of $R_n(u, z) \to R(u, z)$ on $\mathbb{C} \times \{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$
  and commutation with $u$-coefficient extraction and arbitrary $z$-derivatives.
* `differentiableOn_K_fun`, `K_fun_one_eq_C_const`, `K_fun_one_ne_zero`, `K_fun_conj`,
  `im_iteratedDeriv_K_fun_one`: holomorphicity, nonvanishing at $1$, and conjugation symmetry of
  $K_r(z)$.
* `tendstoLocallyUniformlyOn_diagPoly_div_cpow`, `thm_diagonalmass_uniform`,
  `tendstoLocallyUniformlyOn_iteratedDeriv_diagPoly_div_cpow`, `tendsto_diagMass_div_nat`,
  `diagMass_isEquivalent`: locally uniform asymptotic $D_r(n; z) / n^z \to K_r(z)$ together with
  all fixed $z$-derivatives and total diagonal mass equivalence $D_r(n; 1) \sim C_r n$.

## Source correspondence

Corresponds to Section 3.1 (`\label{sec:asymptotics}`, lines 727–936) of
`GomezYoungLattice.tex` (`arXiv:2608.22561v1`), including
`\label{eq:factor}`, Lemma 3.1, and Theorem 3.2.

## Formalization Notes

None.
-/

public section

open Filter Finset Metric Set
open scoped Asymptotics BigOperators ComplexConjugate Nat Topology

namespace Papers.arxiv_2608_22561

section FactorizationAndGamma

private lemma re_one_add_div_pos_ge_one {z : ℂ} (hz : 0 ≤ z.re) {r : ℝ} (hr : 0 < r) :
    1 ≤ ((1 : ℂ) + z / (r : ℂ)).re := by
  have hmul : ((z / (r : ℂ)) * (r : ℂ)).re = (z / (r : ℂ)).re * r := by
    simp [Complex.mul_re]
  have hdiv : z = (z / (r : ℂ)) * (r : ℂ) := by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    exact (div_mul_cancel₀ z hr0).symm
  have hre_nonneg : 0 ≤ (z / (r : ℂ)).re := by
    have h1 : 0 ≤ (z / (r : ℂ)).re * r := by
      rw [← hmul, ← hdiv]
      exact hz
    exact nonneg_of_mul_nonneg_left h1 hr
  simp only [Complex.add_re, Complex.one_re]
  linarith

private lemma one_le_norm_one_add_div_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) {q : ℕ}
    (hq : 1 ≤ q) :
    1 ≤ ‖(1 : ℂ) + z / (q : ℂ)‖ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hre : 1 ≤ ((1 : ℂ) + z / (((q : ℝ) : ℂ))).re := re_one_add_div_pos_ge_one hz hq_pos
  rw [Complex.ofReal_natCast] at hre
  exact hre.trans (Complex.re_le_norm _)

/-- For $\mathrm{Re}(z) > 0$ and $q \ge 1$, the factor $1 + z / q$ is nonzero. -/
theorem one_add_div_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) {q : ℕ} (hq : 1 ≤ q) :
    (1 : ℂ) + z / (q : ℂ) ≠ 0 := by
  intro h0
  have hnorm : 1 ≤ ‖(1 : ℂ) + z / (q : ℂ)‖ := one_le_norm_one_add_div_of_re_nonneg hz.le hq
  rw [h0, norm_zero] at hnorm
  linarith

/-- For $\mathrm{Re}(z) > 0$, $\Gamma(1 + z) \neq 0$. -/
theorem Gamma_one_add_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.Gamma (1 + z) ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)

/-- Factorization of the finite diagonal product into the leading harmonic-type product and the
normalized remainder $R_n(u, z)$. -/
theorem prod_one_add_phi_eq_mul_R_n (n : ℕ) (u : ℂ) {z : ℂ}
    (hz : ∀ q ∈ Finset.Icc 1 n, (1 : ℂ) + z / (q : ℂ) ≠ 0) :
    ∏ q ∈ Finset.Icc 1 n, (1 + z * phi q u) =
      (∏ q ∈ Finset.Icc 1 n, (1 + z / (q : ℂ))) * R_n n u z := by
  rw [R_n_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  exact (mul_div_cancel₀ _ (hz q hq)).symm

private lemma gamma_one_add_ne_neg_nat {z : ℂ} (hz : Complex.Gamma (1 + z) ≠ 0) (k : ℕ) :
    (k : ℂ) + 1 + z ≠ 0 := by
  intro h0
  have heq : 1 + z = -(k : ℂ) := by linear_combination h0
  rw [heq, Complex.Gamma_neg_nat_eq_zero] at hz
  exact hz rfl

/-- Explicit Gamma-ratio evaluation of $\prod_{q=1}^n (1 + z / q)$ whenever
$\Gamma(1 + z) \neq 0$. -/
theorem prod_one_add_div_eq_gamma_ratio (n : ℕ) {z : ℂ}
    (hz : Complex.Gamma (1 + z) ≠ 0) :
    ∏ q ∈ Finset.Icc 1 n, (1 + z / (q : ℂ)) =
      Complex.Gamma ((n : ℂ) + 1 + z) /
        (Complex.Gamma (1 + z) * Complex.Gamma ((n : ℂ) + 1)) := by
  have hrange :
      ∏ q ∈ Finset.Icc 1 n, (1 + z / (q : ℂ)) =
        ∏ q ∈ Finset.range n, (1 + z / ((q : ℂ) + 1)) := by
    rw [← Finset.Ico_succ_right_eq_Icc 1 n, Order.succ_eq_add_one,
      Finset.prod_Ico_eq_prod_range]
    simp [Nat.add_comm, Nat.cast_add, Nat.cast_one]
  rw [hrange]; clear hrange
  induction n with
  | zero =>
    simp only [Finset.prod_range_zero, Nat.cast_zero, zero_add, Complex.Gamma_one, mul_one]
    exact (div_self hz).symm
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hnq : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hnz : (n : ℂ) + 1 + z ≠ 0 := gamma_one_add_ne_neg_nat hz n
    have hGn : Complex.Gamma ((n : ℂ) + 1) ≠ 0 := by
      rw [Complex.Gamma_nat_eq_factorial]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hG1 : Complex.Gamma (((n + 1 : ℕ) : ℂ) + 1 + z) =
        ((n : ℂ) + 1 + z) * Complex.Gamma ((n : ℂ) + 1 + z) := by
      rw [Nat.cast_add, Nat.cast_one,
        show (n : ℂ) + 1 + 1 + z = ((n : ℂ) + 1 + z) + 1 by ring,
        Complex.Gamma_add_one _ hnz]
    have hG2 : Complex.Gamma (((n + 1 : ℕ) : ℂ) + 1) =
        ((n : ℂ) + 1) * Complex.Gamma ((n : ℂ) + 1) := by
      rw [Nat.cast_add, Nat.cast_one, Complex.Gamma_add_one _ hnq]
    have hfac : (1 : ℂ) + z / ((n : ℂ) + 1) = ((n : ℂ) + 1 + z) / ((n : ℂ) + 1) := by
      field_simp [hnq]
    rw [hfac, hG1, hG2]
    field_simp [hz, hGn, hnq]

private lemma summable_phi_series {q : ℕ} (hq : 1 ≤ q) (u : ℂ) :
    Summable fun k : ℕ ↦ u ^ k / (((k + 1).factorial : ℂ) * (q : ℂ) ^ (k + 1)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  refine Summable.of_norm ((Real.summable_pow_div_factorial ‖u‖).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
  rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
  have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k))
  have hpow : (1 : ℝ) ≤ (q : ℝ) ^ (k + 1) := one_le_pow₀ hq1
  have hden : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) * (q : ℝ) ^ (k + 1) := by
    calc
      (k.factorial : ℝ) = (k.factorial : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((k + 1).factorial : ℝ) * (q : ℝ) ^ (k + 1) :=
        mul_le_mul hfac hpow zero_le_one (by positivity)
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg u) k)
    (Nat.cast_pos.mpr (Nat.factorial_pos k)) hden

/-- Uniform $O(q^{-2})$ bound $\lVert \phi_q(u) - 1/q \rVert \le R e^R / q^2$ for $q \ge 1$ and
$\lVert u \rVert \le R$. -/
theorem norm_phi_sub_inv_le {R : ℝ} (hR : 0 ≤ R) {q : ℕ} (hq : 1 ≤ q) {u : ℂ} (hu : ‖u‖ ≤ R) :
    ‖phi q u - 1 / (q : ℂ)‖ ≤ R * Real.exp R / (q : ℝ) ^ 2 := by
  have hsum0 := summable_phi_series hq u
  have hsplit : phi q u - 1 / (q : ℂ) =
      ∑' k : ℕ, u ^ (k + 1) / (((k + 2).factorial : ℂ) * (q : ℂ) ^ (k + 2)) := by
    rw [phi_def, hsum0.tsum_eq_zero_add]
    simp
  rw [hsplit]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hdom : ∀ k : ℕ,
      ‖u ^ (k + 1) / (((k + 2).factorial : ℂ) * (q : ℂ) ^ (k + 2))‖ ≤
        (R / (q : ℝ) ^ 2) * (R ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    have hpow_q : (1 : ℝ) ≤ (q : ℝ) ^ k := one_le_pow₀ hq1
    have hden : (q : ℝ) ^ 2 * (k.factorial : ℝ) ≤
        ((k + 2).factorial : ℝ) * (q : ℝ) ^ (k + 2) := by
      rw [show (q : ℝ) ^ (k + 2) = (q : ℝ) ^ 2 * (q : ℝ) ^ k by ring]
      calc
        (q : ℝ) ^ 2 * (k.factorial : ℝ)
          = (k.factorial : ℝ) * (q : ℝ) ^ 2 * 1 := by ring
        _ ≤ ((k + 2).factorial : ℝ) * (q : ℝ) ^ 2 * (q : ℝ) ^ k := by
          gcongr
        _ = ((k + 2).factorial : ℝ) * ((q : ℝ) ^ 2 * (q : ℝ) ^ k) := by ring
    have hnum : ‖u‖ ^ (k + 1) ≤ R * R ^ k := by
      rw [pow_succ']
      exact mul_le_mul hu (pow_le_pow_left₀ (norm_nonneg u) hu k)
        (pow_nonneg (norm_nonneg u) k) hR
    calc
      ‖u‖ ^ (k + 1) / (((k + 2).factorial : ℝ) * (q : ℝ) ^ (k + 2))
        ≤ (R * R ^ k) / ((q : ℝ) ^ 2 * (k.factorial : ℝ)) :=
          div_le_div₀ (by positivity) hnum
            (mul_pos (pow_pos hq_pos 2) (Nat.cast_pos.mpr (Nat.factorial_pos k))) hden
      _ = (R / (q : ℝ) ^ 2) * (R ^ k / (k.factorial : ℝ)) := by ring
  have hsum_dom : Summable fun k : ℕ ↦ (R / (q : ℝ) ^ 2) * (R ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial R).mul_left _
  have hsum_norm : Summable fun k : ℕ ↦
      ‖u ^ (k + 1) / (((k + 2).factorial : ℂ) * (q : ℂ) ^ (k + 2))‖ :=
    hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  have hexp_tsum : ∑' k : ℕ, R ^ k / (k.factorial : ℝ) = Real.exp R := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc
    ‖∑' k : ℕ, u ^ (k + 1) / (((k + 2).factorial : ℂ) * (q : ℂ) ^ (k + 2))‖
      ≤ ∑' k : ℕ, ‖u ^ (k + 1) / (((k + 2).factorial : ℂ) * (q : ℂ) ^ (k + 2))‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, (R / (q : ℝ) ^ 2) * (R ^ k / (k.factorial : ℝ)) :=
        hsum_norm.tsum_le_tsum hdom hsum_dom
    _ = (R / (q : ℝ) ^ 2) * ∑' k : ℕ, R ^ k / (k.factorial : ℝ) := tsum_mul_left
    _ = R * Real.exp R / (q : ℝ) ^ 2 := by rw [hexp_tsum]; ring

/-- Uniform $O(q^{-3})$ bound $\lVert \phi_q(u) - 1/q - u/(2q^2) \rVert \le R^2 e^R / q^3$ for
$q \ge 1$ and $\lVert u \rVert \le R$. -/
theorem norm_phi_sub_inv_sub_div_two_sq_le {R : ℝ} (hR : 0 ≤ R) {q : ℕ} (hq : 1 ≤ q) {u : ℂ}
    (hu : ‖u‖ ≤ R) :
    ‖phi q u - 1 / (q : ℂ) - u / (2 * (q : ℂ) ^ 2)‖ ≤ R ^ 2 * Real.exp R / (q : ℝ) ^ 3 := by
  have hsum0 := summable_phi_series hq u
  have hsum1 : Summable fun k : ℕ ↦ u ^ (k + 1) / (((k + 2).factorial : ℂ) * (q : ℂ) ^ (k + 2)) :=
    (summable_nat_add_iff 1).mpr hsum0
  have hsplit : phi q u - 1 / (q : ℂ) - u / (2 * (q : ℂ) ^ 2) =
      ∑' k : ℕ, u ^ (k + 2) / (((k + 3).factorial : ℂ) * (q : ℂ) ^ (k + 3)) := by
    rw [phi_def, hsum0.tsum_eq_zero_add]
    change (u ^ 0 / (((0 + 1).factorial : ℂ) * (q : ℂ) ^ (0 + 1)) +
        ∑' k : ℕ, u ^ (k + 1) / (((k + 2).factorial : ℂ) * (q : ℂ) ^ (k + 2))) -
      1 / (q : ℂ) - u / (2 * (q : ℂ) ^ 2) = _
    rw [hsum1.tsum_eq_zero_add]
    have htwo : ((0 + 2).factorial : ℂ) = 2 := by exact_mod_cast (by decide : (0 + 2).factorial = 2)
    simp only [pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, pow_one, one_mul, htwo]
    ring
  rw [hsplit]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hdom : ∀ k : ℕ,
      ‖u ^ (k + 2) / (((k + 3).factorial : ℂ) * (q : ℂ) ^ (k + 3))‖ ≤
        (R ^ 2 / (q : ℝ) ^ 3) * (R ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
    have hfac : (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    have hpow_q : (1 : ℝ) ≤ (q : ℝ) ^ k := one_le_pow₀ hq1
    have hden : (q : ℝ) ^ 3 * (k.factorial : ℝ) ≤
        ((k + 3).factorial : ℝ) * (q : ℝ) ^ (k + 3) := by
      rw [show (q : ℝ) ^ (k + 3) = (q : ℝ) ^ 3 * (q : ℝ) ^ k by ring]
      calc
        (q : ℝ) ^ 3 * (k.factorial : ℝ)
          = (k.factorial : ℝ) * (q : ℝ) ^ 3 * 1 := by ring
        _ ≤ ((k + 3).factorial : ℝ) * (q : ℝ) ^ 3 * (q : ℝ) ^ k := by gcongr
        _ = ((k + 3).factorial : ℝ) * ((q : ℝ) ^ 3 * (q : ℝ) ^ k) := by ring
    have hnum : ‖u‖ ^ (k + 2) ≤ R ^ 2 * R ^ k := by
      rw [show k + 2 = 2 + k by omega, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg u) hu 2)
        (pow_le_pow_left₀ (norm_nonneg u) hu k) (pow_nonneg (norm_nonneg u) k) (sq_nonneg R)
    calc
      ‖u‖ ^ (k + 2) / (((k + 3).factorial : ℝ) * (q : ℝ) ^ (k + 3))
        ≤ (R ^ 2 * R ^ k) / ((q : ℝ) ^ 3 * (k.factorial : ℝ)) :=
          div_le_div₀ (by positivity) hnum
            (mul_pos (pow_pos hq_pos 3) (Nat.cast_pos.mpr (Nat.factorial_pos k))) hden
      _ = (R ^ 2 / (q : ℝ) ^ 3) * (R ^ k / (k.factorial : ℝ)) := by ring
  have hsum_dom : Summable fun k : ℕ ↦ (R ^ 2 / (q : ℝ) ^ 3) * (R ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial R).mul_left _
  have hsum_norm : Summable fun k : ℕ ↦
      ‖u ^ (k + 2) / (((k + 3).factorial : ℂ) * (q : ℂ) ^ (k + 3))‖ :=
    hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  have hexp_tsum : ∑' k : ℕ, R ^ k / (k.factorial : ℝ) = Real.exp R := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc
    ‖∑' k : ℕ, u ^ (k + 2) / (((k + 3).factorial : ℂ) * (q : ℂ) ^ (k + 3))‖
      ≤ ∑' k : ℕ, ‖u ^ (k + 2) / (((k + 3).factorial : ℂ) * (q : ℂ) ^ (k + 3))‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, (R ^ 2 / (q : ℝ) ^ 3) * (R ^ k / (k.factorial : ℝ)) :=
        hsum_norm.tsum_le_tsum hdom hsum_dom
    _ = (R ^ 2 / (q : ℝ) ^ 3) * ∑' k : ℕ, R ^ k / (k.factorial : ℝ) := tsum_mul_left
    _ = R ^ 2 * Real.exp R / (q : ℝ) ^ 3 := by rw [hexp_tsum]; ring

end FactorizationAndGamma

section NormalConvergence

private lemma isOpen_re_pos : IsOpen {z : ℂ | 0 < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma summable_inv_add_one_sq_real : Summable fun q : ℕ ↦ (1 : ℝ) / ((q : ℝ) + 1) ^ 2 :=
  ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
    fun _ ↦ by push_cast; rfl

/-- Normal convergence bound on compact subsets of $\mathbb{C} \times \{\mathrm{Re}(z) > 0\}$:
the deviations $\frac{1 + z\phi_{q+1}(u)}{1 + z/(q+1)} - 1$ are uniformly $O((q+1)^{-2})$ and
dominated by a summable sequence independent of $(u, z) \in K$. -/
theorem exists_summable_bound_R_inf_factor_sub_one {K : Set (ℂ × ℂ)}
    (hKU : K ⊆ Set.univ ×ˢ {z : ℂ | 0 < z.re}) (hK : IsCompact K) :
    ∃ w : ℕ → ℝ, Summable w ∧ ∀ q : ℕ, ∀ p ∈ K,
      ‖(1 + p.2 * phi (q + 1) p.1) / (1 + p.2 / ((q : ℂ) + 1)) - 1‖ ≤ w q := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ × ℂ)
  set R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  refine ⟨fun q : ℕ ↦ (R ^ 2 * Real.exp R) * (1 / ((q : ℝ) + 1) ^ 2),
    summable_inv_add_one_sq_real.mul_left _, fun q p hp ↦ ?_⟩
  have hp_re : 0 < p.2.re := (hKU hp).2
  have hp_norm : ‖p‖ ≤ R := by
    have hmem := hR₀ hp
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R₀ 0)
  have hu : ‖p.1‖ ≤ R := (norm_fst_le p).trans hp_norm
  have hz : ‖p.2‖ ≤ R := (norm_snd_le p).trans hp_norm
  have hden_ge : 1 ≤ ‖(1 : ℂ) + p.2 / (((q + 1 : ℕ) : ℂ))‖ :=
    one_le_norm_one_add_div_of_re_nonneg hp_re.le (Nat.succ_pos q)
  have hcast : (((q + 1 : ℕ) : ℂ)) = (q : ℂ) + 1 := by push_cast; rfl
  rw [hcast] at hden_ge
  have hden_ne : (1 : ℂ) + p.2 / ((q : ℂ) + 1) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hden_ge
    linarith
  have hsub :
      (1 + p.2 * phi (q + 1) p.1) / (1 + p.2 / ((q : ℂ) + 1)) - 1 =
        (p.2 * (phi (q + 1) p.1 - 1 / ((q : ℂ) + 1))) / (1 + p.2 / ((q : ℂ) + 1)) := by
    rw [div_sub_one hden_ne]
    congr 1
    ring
  have hphi := norm_phi_sub_inv_le hR (Nat.succ_pos q) hu
  rw [hcast, show ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 by push_cast; rfl] at hphi
  rw [hsub, norm_div, norm_mul]
  calc
    ‖p.2‖ * ‖phi (q + 1) p.1 - 1 / ((q : ℂ) + 1)‖ / ‖1 + p.2 / ((q : ℂ) + 1)‖
      ≤ ‖p.2‖ * ‖phi (q + 1) p.1 - 1 / ((q : ℂ) + 1)‖ / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hden_ge
    _ ≤ R * (R * Real.exp R / ((q : ℝ) + 1) ^ 2) := by
        rw [div_one]; exact mul_le_mul hz hphi (norm_nonneg _) hR
    _ = (R ^ 2 * Real.exp R) * (1 / ((q : ℝ) + 1) ^ 2) := by ring

/-- Locally uniform convergence of the infinite product defining $R(u, z)$ on
$\mathbb{C} \times \{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem hasProdLocallyUniformlyOn_R_inf :
    HasProdLocallyUniformlyOn
      (fun q (p : ℂ × ℂ) ↦ (1 + p.2 * phi (q + 1) p.1) / (1 + p.2 / ((q : ℂ) + 1)))
      (fun p ↦ R_inf p.1 p.2)
      (Set.univ ×ˢ {z : ℂ | 0 < z.re}) := by
  let f : ℕ → ℂ × ℂ → ℂ := fun q p ↦
    (1 + p.2 * phi (q + 1) p.1) / (1 + p.2 / ((q : ℂ) + 1)) - 1
  have hopen : IsOpen (Set.univ ×ˢ {z : ℂ | 0 < z.re} : Set (ℂ × ℂ)) :=
    isOpen_univ.prod isOpen_re_pos
  have hcts : ∀ q : ℕ, ContinuousOn (f q) (Set.univ ×ˢ {z : ℂ | 0 < z.re}) := fun q ↦ by
    refine ContinuousOn.sub (ContinuousOn.div ?_ ?_ ?_) continuousOn_const
    · exact continuousOn_const.add (continuous_snd.continuousOn.mul
        ((differentiable_phi (q + 1)).continuous.comp continuous_fst).continuousOn)
    · exact continuousOn_const.add (continuous_snd.continuousOn.div continuousOn_const
        fun _ _ ↦ by exact_mod_cast Nat.succ_ne_zero q)
    · intro p hp
      have hne := one_add_div_ne_zero_of_re_pos (q := q + 1) hp.2 (Nat.succ_pos q)
      rwa [show ((q + 1 : ℕ) : ℂ) = (q : ℂ) + 1 by push_cast; rfl] at hne
  have hprod := hasProdLocallyUniformlyOn_one_add_of_compact_bound hopen hcts fun K hKU hK ↦ by
    obtain ⟨w, hw, hle⟩ := exists_summable_bound_R_inf_factor_sub_one hKU hK
    exact ⟨w, hw, Eventually.of_forall hle⟩
  simpa only [f, add_sub_cancel, R_inf_def] using hprod

/-- Locally uniform convergence $R_n(u, z) \to R(u, z)$ on
$\mathbb{C} \times \{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem tendstoLocallyUniformlyOn_R_n :
    TendstoLocallyUniformlyOn (fun n (p : ℂ × ℂ) ↦ R_n n p.1 p.2)
      (fun p ↦ R_inf p.1 p.2) atTop (Set.univ ×ˢ {z : ℂ | 0 < z.re}) := by
  simpa only [← R_n_eq_prod_range] using
    hasProdLocallyUniformlyOn_R_inf.tendstoLocallyUniformlyOn_finsetRange

/-- For every $n \in \mathbb{N}$ and $z \in \mathbb{C}$, $u \mapsto R_n(u, z)$ is entire on
$\mathbb{C}$. -/
theorem differentiable_R_n_left (n : ℕ) (z : ℂ) :
    Differentiable ℂ (fun u ↦ R_n n u z) := by
  have heq : (fun u ↦ R_n n u z) = fun u ↦ ∏ q ∈ Finset.range n,
      (1 + z * phi (q + 1) u) * (1 + z / ((q : ℂ) + 1))⁻¹ := by
    ext u; rw [R_n_eq_prod_range]; exact Finset.prod_congr rfl fun _ _ ↦ div_eq_mul_inv _ _
  rw [heq]; clear heq
  induction n with
  | zero => simpa only [Finset.prod_range_zero] using differentiable_const 1
  | succ n ih =>
    have hstep : (fun u ↦ ∏ q ∈ Finset.range (n + 1),
          (1 + z * phi (q + 1) u) * (1 + z / ((q : ℂ) + 1))⁻¹) =
        fun u ↦ (∏ q ∈ Finset.range n,
          (1 + z * phi (q + 1) u) * (1 + z / ((q : ℂ) + 1))⁻¹) *
          ((1 + z * phi (n + 1) u) * (1 + z / ((n : ℂ) + 1))⁻¹) := by
      ext u; exact Finset.prod_range_succ _ n
    rw [hstep]
    exact ih.mul (((differentiable_const 1).add
      ((differentiable_const z).mul (differentiable_phi (n + 1)))).mul (differentiable_const _))

/-- Holomorphicity of $u \mapsto R_n(u, z)$ on any subset $U \subseteq \mathbb{C}$. -/
theorem differentiableOn_R_n_left (n : ℕ) (z : ℂ) (U : Set ℂ) :
    DifferentiableOn ℂ (fun u ↦ R_n n u z) U :=
  (differentiable_R_n_left n z).differentiableOn

/-- Holomorphicity of $z \mapsto R_n(u, z)$ on $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem differentiableOn_R_n_right (n : ℕ) (u : ℂ) :
    DifferentiableOn ℂ (fun z ↦ R_n n u z) {z : ℂ | 0 < z.re} := by
  have heq : (fun z ↦ R_n n u z) =
      fun z ↦ ∏ q ∈ Finset.range n, (1 + z * phi (q + 1) u) / (1 + z / ((q : ℂ) + 1)) :=
    funext fun z ↦ R_n_eq_prod_range n u z
  rw [heq]; clear heq
  induction n with
  | zero => simpa only [Finset.prod_range_zero] using differentiableOn_const 1
  | succ n ih =>
    have hstep : (fun z ↦ ∏ q ∈ Finset.range (n + 1),
          (1 + z * phi (q + 1) u) / (1 + z / ((q : ℂ) + 1))) =
        fun z ↦ (∏ q ∈ Finset.range n,
          (1 + z * phi (q + 1) u) / (1 + z / ((q : ℂ) + 1))) *
          ((1 + z * phi (n + 1) u) / (1 + z / ((n : ℂ) + 1))) := by
      ext z; exact Finset.prod_range_succ _ n
    rw [hstep]
    refine ih.mul (DifferentiableOn.div ?_ ?_ fun z hz ↦ ?_)
    · exact (differentiableOn_const 1).add (differentiableOn_id.mul (differentiableOn_const _))
    · exact (differentiableOn_const 1).add (differentiableOn_id.div_const _)
    · have hne := one_add_div_ne_zero_of_re_pos (q := n + 1) hz (Nat.succ_pos n)
      rwa [show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by push_cast; rfl] at hne

/-- For fixed $z \in \mathbb{C}$ with $\mathrm{Re}(z) > 0$, $u \mapsto R(u, z)$ is entire on
$\mathbb{C}$. -/
theorem differentiable_R_inf_left {z : ℂ} (hz : 0 < z.re) :
    Differentiable ℂ (fun u ↦ R_inf u z) := by
  have hloc : TendstoLocallyUniformlyOn (fun n u ↦ R_n n u z) (fun u ↦ R_inf u z)
      atTop Set.univ :=
    tendstoLocallyUniformlyOn_R_n.comp (fun u : ℂ ↦ (u, z))
      (fun u _ ↦ ⟨trivial, hz⟩) (continuous_id.prodMk continuous_const).continuousOn
  exact differentiableOn_univ.mp
    (hloc.differentiableOn (Eventually.of_forall fun n ↦ differentiableOn_R_n_left n z Set.univ)
      isOpen_univ)

/-- For fixed $u \in \mathbb{C}$, $z \mapsto R(u, z)$ is holomorphic on
$\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem differentiableOn_R_inf_right (u : ℂ) :
    DifferentiableOn ℂ (fun z ↦ R_inf u z) {z : ℂ | 0 < z.re} := by
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ R_n n u z) (fun z ↦ R_inf u z)
      atTop {z : ℂ | 0 < z.re} :=
    tendstoLocallyUniformlyOn_R_n.comp (fun z : ℂ ↦ (u, z))
      (fun z hz ↦ ⟨trivial, hz⟩) (continuous_const.prodMk continuous_id).continuousOn
  exact hloc.differentiableOn (Eventually.of_forall fun n ↦ differentiableOn_R_n_right n u)
    isOpen_re_pos

private lemma contDiff_prod_one_add_phi (n : ℕ) (z : ℂ) :
    ContDiff ℂ (⊤ : WithTop ℕ∞) (fun u ↦ ∏ q ∈ Finset.Icc 1 n, (1 + z * phi q u)) := by
  have hrange : (fun u ↦ ∏ q ∈ Finset.Icc 1 n, (1 + z * phi q u)) =
      fun u ↦ ∏ q ∈ Finset.range n, (1 + z * phi (q + 1) u) := by
    ext u; rw [← Finset.Ico_succ_right_eq_Icc 1 n, Order.succ_eq_add_one,
      Finset.prod_Ico_eq_prod_range]; simp [Nat.add_comm]
  rw [hrange]; clear hrange
  induction n with
  | zero => simpa only [Finset.prod_range_zero] using contDiff_const
  | succ n ih =>
    have hstep : (fun u ↦ ∏ q ∈ Finset.range (n + 1), (1 + z * phi (q + 1) u)) =
        fun u ↦ (∏ q ∈ Finset.range n, (1 + z * phi (q + 1) u)) *
          (1 + z * phi (n + 1) u) := by
      ext u; exact Finset.prod_range_succ _ n
    rw [hstep]
    exact ih.mul (contDiff_const.add (contDiff_const.mul (contDiff_phi (n + 1))))

/-- Exact identity expressing $[u^m] R_n(u, z)$ as
$\bigl(\prod_{q=1}^n (1 + z / q)\bigr)^{-1} D_{m+1}(n; z)$. -/
theorem taylorCoeff_R_n_eq_inv_prod_mul_diagPoly (m n : ℕ) (z : ℂ) :
    iteratedDeriv m (fun u ↦ R_n n u z) 0 / (m.factorial : ℂ) =
      (∏ q ∈ Finset.Icc 1 n, (1 + z / (q : ℂ)))⁻¹ * diagPoly (m + 1) n z := by
  have hR : (fun u ↦ R_n n u z) =
      fun u ↦ (∏ q ∈ Finset.Icc 1 n, (1 + z / (q : ℂ)))⁻¹ *
        ∏ q ∈ Finset.Icc 1 n, (1 + z * phi q u) := by
    ext u; rw [R_n_def, Finset.prod_div_distrib, div_eq_inv_mul]
  rw [hR, iteratedDeriv_const_mul _ ((contDiff_prod_one_add_phi n z).contDiffAt.of_le le_top),
    mul_div_assoc, diagPoly_eq_taylorCoeff (r := m + 1) (Nat.succ_pos m) n z, Nat.add_sub_cancel]

private lemma differentiable_diagPoly (r n : ℕ) : Differentiable ℂ (diagPoly r n) := by
  have heq : diagPoly r n =
      fun z ↦ ∑ i ∈ Finset.range (n + 1), (E i (i + r - 1) n : ℂ) * z ^ i :=
    funext (diagPoly_def r n)
  rw [heq]
  have hsum : ∀ s : Finset ℕ,
      Differentiable ℂ (fun z : ℂ ↦ ∑ i ∈ s, (E i (i + r - 1) n : ℂ) * z ^ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using differentiable_const 0
    | @insert a s ha ih =>
      have hstep : (fun z : ℂ ↦ ∑ i ∈ insert a s, (E i (i + r - 1) n : ℂ) * z ^ i) =
          fun z : ℂ ↦ (E a (a + r - 1) n : ℂ) * z ^ a +
            ∑ i ∈ s, (E i (i + r - 1) n : ℂ) * z ^ i := by
        ext z; exact Finset.sum_insert ha
      rw [hstep]
      exact ((differentiable_const _).mul (differentiable_id.pow a)).add ih
  exact hsum (Finset.range (n + 1))

/-- Holomorphicity of $z \mapsto [u^m] R_n(u, z)$ on $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$.
-/
theorem differentiableOn_taylorCoeff_R_n (m n : ℕ) :
    DifferentiableOn ℂ
      (fun z ↦ iteratedDeriv m (fun u ↦ R_n n u z) 0 / (m.factorial : ℂ))
      {z : ℂ | 0 < z.re} := by
  have heq : (fun z ↦ iteratedDeriv m (fun u ↦ R_n n u z) 0 / (m.factorial : ℂ)) =
      fun z ↦ (∏ q ∈ Finset.range n, (1 + z / ((q : ℂ) + 1)))⁻¹ * diagPoly (m + 1) n z := by
    ext z
    rw [taylorCoeff_R_n_eq_inv_prod_mul_diagPoly, ← Finset.Ico_succ_right_eq_Icc 1 n,
      Order.succ_eq_add_one, Finset.prod_Ico_eq_prod_range]
    simp [Nat.add_comm, Nat.cast_add, Nat.cast_one]
  rw [heq]
  refine DifferentiableOn.mul (DifferentiableOn.inv ?_ fun z hz ↦ ?_)
    (differentiable_diagPoly (m + 1) n).differentiableOn
  · clear heq
    induction n with
    | zero => simpa only [Finset.prod_range_zero] using differentiableOn_const 1
    | succ n ih =>
      have hstep : (fun z ↦ ∏ q ∈ Finset.range (n + 1), (1 + z / ((q : ℂ) + 1))) =
          fun z ↦ (∏ q ∈ Finset.range n, (1 + z / ((q : ℂ) + 1))) *
            (1 + z / ((n : ℂ) + 1)) := by
        ext z; exact Finset.prod_range_succ _ n
      rw [hstep]
      exact ih.mul ((differentiableOn_const 1).add (differentiableOn_id.div_const _))
  · refine Finset.prod_ne_zero_iff.mpr fun q _ ↦ ?_
    have hne := one_add_div_ne_zero_of_re_pos (q := q + 1) hz (Nat.succ_pos q)
    rwa [show ((q + 1 : ℕ) : ℂ) = (q : ℂ) + 1 by push_cast; rfl] at hne

/-- Locally uniform convergence of $u$-Taylor coefficients $[u^m] R_n(u, z) \to [u^m] R(u, z)$
on $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem tendstoLocallyUniformlyOn_taylorCoeff_R_n (m : ℕ) :
    TendstoLocallyUniformlyOn
      (fun n z ↦ iteratedDeriv m (fun u ↦ R_n n u z) 0 / (m.factorial : ℂ))
      (fun z ↦ iteratedDeriv m (fun u ↦ R_inf u z) 0 / (m.factorial : ℂ))
      atTop {z : ℂ | 0 < z.re} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_re_pos]
  intro K hKV hK
  have hprod_sub : Metric.closedBall (0 : ℂ) 1 ×ˢ K ⊆ Set.univ ×ˢ {z : ℂ | 0 < z.re} :=
    fun p hp ↦ ⟨trivial, hKV hp.2⟩
  have hprod_cpt : IsCompact (Metric.closedBall (0 : ℂ) 1 ×ˢ K) :=
    (isCompact_closedBall (0 : ℂ) 1).prod hK
  have hunif : TendstoUniformlyOn (fun n (x : ℂ × ℂ) ↦ R_n n x.1 x.2)
      (fun x ↦ R_inf x.1 x.2) atTop (Metric.closedBall (0 : ℂ) 1 ×ˢ K) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact
      (isOpen_univ.prod isOpen_re_pos)).mp tendstoLocallyUniformlyOn_R_n _ hprod_sub hprod_cpt
  exact tendstoUniformlyOn_taylorCoeff_of_tendstoUniformlyOn zero_lt_one hunif
    (Eventually.of_forall fun n z _ ↦ differentiableOn_R_n_left n z _)
    (fun z hz ↦ (differentiable_R_inf_left (hKV hz)).differentiableOn) m

/-- Holomorphicity of $z \mapsto [u^m] R(u, z)$ on $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem differentiableOn_taylorCoeff_R_inf (m : ℕ) :
    DifferentiableOn ℂ
      (fun z ↦ iteratedDeriv m (fun u ↦ R_inf u z) 0 / (m.factorial : ℂ))
      {z : ℂ | 0 < z.re} :=
  (tendstoLocallyUniformlyOn_taylorCoeff_R_n m).differentiableOn
    (Eventually.of_forall fun n ↦ differentiableOn_taylorCoeff_R_n m n) isOpen_re_pos

/-- Commutation of $u$-coefficient extraction and arbitrary $k$-th $z$-differentiation with the
locally uniform limit $R_n \to R$ on $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv_taylorCoeff_R_n (m k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun n z ↦
        iteratedDeriv k (fun w ↦ iteratedDeriv m (fun u ↦ R_n n u w) 0 / (m.factorial : ℂ)) z)
      (iteratedDeriv k (fun w ↦ iteratedDeriv m (fun u ↦ R_inf u w) 0 / (m.factorial : ℂ)))
      atTop {z : ℂ | 0 < z.re} :=
  tendstoLocallyUniformlyOn_iteratedDeriv isOpen_re_pos
    (tendstoLocallyUniformlyOn_taylorCoeff_R_n m)
    (Eventually.of_forall fun n ↦ differentiableOn_taylorCoeff_R_n m n) k

end NormalConvergence

section MarkedAnalyticConstant

/-- Holomorphicity of $K_r(z) = \Gamma(1 + z)^{-1} [u^{r-1}] R(u, z)$ on
$\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem differentiableOn_K_fun (r : ℕ) :
    DifferentiableOn ℂ (K_fun r) {z : ℂ | 0 < z.re} := by
  have heq : K_fun r = fun z ↦
      (Complex.Gamma (1 + z))⁻¹ *
        (iteratedDeriv (r - 1) (fun u ↦ R_inf u z) 0 / ((r - 1).factorial : ℂ)) :=
    funext (K_fun_def r)
  rw [heq]
  refine DifferentiableOn.mul
    (DifferentiableOn.inv ?_ fun z hz ↦ Gamma_one_add_ne_zero_of_re_pos hz)
    (differentiableOn_taylorCoeff_R_inf (r - 1))
  intro z hz
  have hpole : ∀ k : ℕ, (1 : ℂ) + z ≠ -(k : ℂ) := by
    intro k hk
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [show 0 < z.re from hz]
  exact ((Complex.differentiableAt_Gamma (1 + z) hpole).comp z
    ((differentiableAt_const (1 : ℂ)).add differentiableAt_id)).differentiableWithinAt

/-- Evaluation of $K_r(z)$ at $z = 1$: $K_r(1) = C_r$. -/
theorem K_fun_one_eq_C_const (r : ℕ) : K_fun r 1 = (C_const r : ℂ) := by
  rw [K_fun_def]
  have hG2 : Complex.Gamma (1 + 1) = 1 := by
    have h := Complex.Gamma_nat_eq_factorial 1
    simpa [Nat.factorial_one] using h
  have hR1 : (fun u ↦ R_inf u 1) = Hcal := funext R_inf_one_eq_Hcal
  rw [hG2, inv_one, one_mul, hR1, ← C_const_ofReal_eq_taylorCoeff]

/-- Nonvanishing of $K_r(1)$ for every $r \ge 1$. -/
theorem K_fun_one_ne_zero {r : ℕ} (hr : 1 ≤ r) : K_fun r 1 ≠ 0 := by
  rw [K_fun_one_eq_C_const]
  exact Complex.ofReal_ne_zero.mpr (C_const_pos hr).ne'

/-- $K_r(z)$ is nonzero in a complex neighborhood of $z = 1$ for every $r \ge 1$. -/
theorem eventually_K_fun_ne_zero {r : ℕ} (hr : 1 ≤ r) :
    ∀ᶠ z in 𝓝 (1 : ℂ), K_fun r z ≠ 0 := by
  have hmem : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) :=
    isOpen_re_pos.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)
  have hcont : ContinuousAt (K_fun r) 1 :=
    ((differentiableOn_K_fun r).differentiableAt hmem).continuousAt
  exact hcont.eventually_ne (K_fun_one_ne_zero hr)

private lemma diagPoly_conj (r n : ℕ) (z : ℂ) :
    diagPoly r n (conj z) = conj (diagPoly r n z) := by
  rw [diagPoly_def, diagPoly_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, map_pow]

private lemma taylorCoeff_R_n_conj (m n : ℕ) (z : ℂ) :
    iteratedDeriv m (fun u ↦ R_n n u (conj z)) 0 / (m.factorial : ℂ) =
      conj (iteratedDeriv m (fun u ↦ R_n n u z) 0 / (m.factorial : ℂ)) := by
  rw [taylorCoeff_R_n_eq_inv_prod_mul_diagPoly, taylorCoeff_R_n_eq_inv_prod_mul_diagPoly,
    map_mul, map_inv₀, map_prod, diagPoly_conj]
  congr 2
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [map_add, map_one, map_div₀, map_natCast]

private lemma taylorCoeff_R_inf_conj (m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    iteratedDeriv m (fun u ↦ R_inf u (conj z)) 0 / (m.factorial : ℂ) =
      conj (iteratedDeriv m (fun u ↦ R_inf u z) 0 / (m.factorial : ℂ)) := by
  have hcz : conj z ∈ {w : ℂ | 0 < w.re} := by simpa [Complex.conj_re] using hz
  have ht1 := (tendstoLocallyUniformlyOn_taylorCoeff_R_n m).tendsto_at hcz
  have ht2 : Tendsto
      (fun n ↦ conj (iteratedDeriv m (fun u ↦ R_n n u z) 0 / (m.factorial : ℂ))) atTop
      (𝓝 (conj (iteratedDeriv m (fun u ↦ R_inf u z) 0 / (m.factorial : ℂ)))) :=
    (Complex.continuous_conj.tendsto _).comp
      ((tendstoLocallyUniformlyOn_taylorCoeff_R_n m).tendsto_at hz)
  simp_rw [taylorCoeff_R_n_conj] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Schwarz reflection / conjugation symmetry $K_r(\overline{z}) = \overline{K_r(z)}$ on
$\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem K_fun_conj (r : ℕ) {z : ℂ} (hz : 0 < z.re) :
    K_fun r (conj z) = conj (K_fun r z) := by
  rw [K_fun_def, K_fun_def, map_mul, map_inv₀, taylorCoeff_R_inf_conj (r - 1) hz]
  congr 2
  rw [← Complex.Gamma_conj, map_add, map_one]

/-- Every $k$-th derivative of $K_r$ at $z = 1$ has zero imaginary part. -/
theorem im_iteratedDeriv_K_fun_one (r k : ℕ) :
    (iteratedDeriv k (K_fun r) 1).im = 0 := by
  let g : ℂ → ℂ := fun u ↦ K_fun r (u + 1)
  have hball_sub : ∀ u ∈ Metric.ball (0 : ℂ) (1 / 2), 0 < (u + 1).re := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hre : -‖u‖ ≤ u.re := neg_le.mp (Complex.neg_re u ▸
      (Complex.re_le_norm (-u)).trans_eq (norm_neg u))
    simp only [Complex.add_re, Complex.one_re]; linarith
  have hdiff : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentiableAt ℂ g u := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < 1 / 2)] with u hu
    have hmem : {z : ℂ | 0 < z.re} ∈ 𝓝 (u + 1) := isOpen_re_pos.mem_nhds (hball_sub u hu)
    exact ((differentiableOn_K_fun r).differentiableAt hmem).comp u
      (differentiableAt_id.add (differentiableAt_const 1))
  have hconj : ∀ᶠ u in 𝓝 (0 : ℂ), g (conj u) = conj (g u) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < 1 / 2)] with u hu
    dsimp only [g]
    rw [show conj u + 1 = conj (u + 1) by simp, K_fun_conj r (hball_sub u hu)]
  have hshift : iteratedDeriv k g 0 = iteratedDeriv k (K_fun r) 1 := by
    simpa [g] using congrFun (iteratedDeriv_comp_add_const k (K_fun r) 1) 0
  rw [← hshift]; exact im_iteratedDeriv_zero_eq_zero_of_conj hdiff hconj k

/-- The first derivative $K_r'(1)$ is real. -/
theorem im_deriv_K_fun_one (r : ℕ) : (deriv (K_fun r) 1).im = 0 := by
  simpa only [iteratedDeriv_one] using im_iteratedDeriv_K_fun_one r 1

/-- The second derivative $K_r''(1)$ is real. -/
theorem im_iteratedDeriv_two_K_fun_one (r : ℕ) :
    (iteratedDeriv 2 (K_fun r) 1).im = 0 :=
  im_iteratedDeriv_K_fun_one r 2

end MarkedAnalyticConstant

section DiagonalMassAsymptotics

/-- Exact representation of $D_r(n; z)$ for $r \ge 1$ and $\mathrm{Re}(z) > 0$ as the product of
$\frac{\Gamma(n + 1 + z)}{\Gamma(1 + z)\Gamma(n + 1)}$ and $[u^{r-1}] R_n(u, z)$. -/
theorem diagPoly_eq_gamma_ratio_mul_taylorCoeff_R_n {r : ℕ} (hr : 1 ≤ r) (n : ℕ) {z : ℂ}
    (hz : 0 < z.re) :
    diagPoly r n z =
      (Complex.Gamma ((n : ℂ) + 1 + z) /
        (Complex.Gamma (1 + z) * Complex.Gamma ((n : ℂ) + 1))) *
      (iteratedDeriv (r - 1) (fun u ↦ R_n n u z) 0 / ((r - 1).factorial : ℂ)) := by
  have hp_ne : (∏ q ∈ Finset.Icc 1 n, (1 + z / (q : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq ↦
      one_add_div_ne_zero_of_re_pos hz (Finset.mem_Icc.mp hq).1
  have hcoeff := taylorCoeff_R_n_eq_inv_prod_mul_diagPoly (r - 1) n z
  rw [show r - 1 + 1 = r by omega] at hcoeff
  have hdiag : diagPoly r n z =
      (∏ q ∈ Finset.Icc 1 n, (1 + z / (q : ℂ))) *
        (iteratedDeriv (r - 1) (fun u ↦ R_n n u z) 0 / ((r - 1).factorial : ℂ)) := by
    rw [hcoeff, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul]
  rw [hdiag, prod_one_add_div_eq_gamma_ratio n (Gamma_one_add_ne_zero_of_re_pos hz)]

private lemma tendstoUniformlyOn_gamma_ratio_div_cpow_compact {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        Complex.Gamma ((n : ℂ) + 1 + z) / Complex.Gamma ((n : ℂ) + 1) / ((n : ℂ) ^ z))
      (fun _ ↦ (1 : ℂ)) atTop K := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₀ 0 + 1
  have hR : 0 ≤ R := by positivity
  set C : ℝ := 16 + 12 * R ^ 2 + 4 * R
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C / ε)
  refine eventually_atTop.mpr ⟨max ⌈8 + 6 * R ^ 2 + 2 * R⌉₊ (max N₁ 1), fun n hn z hz ↦ ?_⟩
  have hn_ceil : 8 + 6 * R ^ 2 + 2 * R ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
  have hn_N₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hz_norm : ‖z‖ ≤ max R₀ 0 := by
    have hmem := hR₀ hz; rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R₀ 0)
  have ha : ‖(1 : ℂ) + z‖ ≤ R := (norm_add_le _ _).trans
    (by rw [norm_one]; linarith)
  have hb : ‖(1 : ℂ)‖ ≤ R := by rw [norm_one]; linarith [le_max_right R₀ 0]
  have hbound := PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le hR hn_ceil ha hb
  rw [show (n : ℂ) + (1 + z) = (n : ℂ) + 1 + z by ring,
    show (1 + z) - (1 : ℂ) = z by ring] at hbound
  rw [dist_eq_norm, norm_sub_rev]
  have hlt : C / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hN₁_le : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_N₁
    have hC_lt : C < (N₁ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₁
    nlinarith
  exact hbound.trans_lt hlt

private lemma tendstoUniformlyOn_mul_compact {α : Type*} [TopologicalSpace α]
    {F₁ F₂ : ℕ → α → ℂ} {f₁ f₂ : α → ℂ} {K : Set α} (hK : IsCompact K)
    (hF₁ : TendstoUniformlyOn F₁ f₁ atTop K) (hF₂ : TendstoUniformlyOn F₂ f₂ atTop K)
    (hc₁ : ContinuousOn f₁ K) (hc₂ : ContinuousOn f₂ K) :
    TendstoUniformlyOn (fun n x ↦ F₁ n x * F₂ n x) (fun x ↦ f₁ x * f₂ x) atTop K := by
  obtain ⟨M₁₀, hM₁₀⟩ := hK.exists_bound_of_continuousOn hc₁
  obtain ⟨M₂₀, hM₂₀⟩ := hK.exists_bound_of_continuousOn hc₂
  set M₁ : ℝ := max M₁₀ 0 + 1
  set M₂ : ℝ := max M₂₀ 0 + 2
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₂_pos : 0 < M₂ := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hF₁ hF₂ ⊢
  intro ε hε
  filter_upwards [hF₁ (ε / (2 * M₂)) (by positivity), hF₂ (ε / (2 * M₁)) (by positivity),
    hF₂ 1 zero_lt_one] with n hn₁ hn₂ hn₂_one x hx
  have hf₁_le : ‖f₁ x‖ ≤ M₁ := by linarith [(hM₁₀ x hx).trans (le_max_left M₁₀ 0)]
  have hF₂_le : ‖F₂ n x‖ ≤ M₂ := by
    have hd := hn₂_one x hx; rw [dist_eq_norm, norm_sub_rev] at hd
    have hf₂_le : ‖f₂ x‖ ≤ max M₂₀ 0 := (hM₂₀ x hx).trans (le_max_left M₂₀ 0)
    have htri : ‖F₂ n x‖ ≤ ‖F₂ n x - f₂ x‖ + ‖f₂ x‖ := by
      simpa using norm_add_le (F₂ n x - f₂ x) (f₂ x)
    linarith
  have hsplit : F₁ n x * F₂ n x - f₁ x * f₂ x =
      (F₁ n x - f₁ x) * F₂ n x + f₁ x * (F₂ n x - f₂ x) := by ring
  have hd₁ := hn₁ x hx; have hd₂ := hn₂ x hx
  rw [dist_eq_norm, norm_sub_rev] at hd₁ hd₂ ⊢; rw [hsplit]
  calc
    ‖(F₁ n x - f₁ x) * F₂ n x + f₁ x * (F₂ n x - f₂ x)‖
      ≤ ‖F₁ n x - f₁ x‖ * ‖F₂ n x‖ + ‖f₁ x‖ * ‖F₂ n x - f₂ x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ ‖F₁ n x - f₁ x‖ * M₂ + M₁ * ‖F₂ n x - f₂ x‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hF₂_le (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hf₁_le (norm_nonneg _))
    _ < (ε / (2 * M₂)) * M₂ + M₁ * (ε / (2 * M₁)) :=
        add_lt_add (mul_lt_mul_of_pos_right hd₁ hM₂_pos) (mul_lt_mul_of_pos_left hd₂ hM₁_pos)
    _ = ε := by field_simp [hM₁_pos.ne', hM₂_pos.ne']; ring

/-- Locally uniform asymptotic $D_r(n; z) / n^z \to K_r(z)$ on
$\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$ for every fixed $r \ge 1$. -/
theorem tendstoLocallyUniformlyOn_diagPoly_div_cpow {r : ℕ} (hr : 1 ≤ r) :
    TendstoLocallyUniformlyOn (fun n z ↦ diagPoly r n z / ((n : ℂ) ^ z))
      (K_fun r) atTop {z : ℂ | 0 < z.re} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_re_pos]
  intro K hKV hK
  let G : ℕ → ℂ → ℂ := fun n z ↦
    Complex.Gamma ((n : ℂ) + 1 + z) / Complex.Gamma ((n : ℂ) + 1) / ((n : ℂ) ^ z)
  let T : ℕ → ℂ → ℂ := fun n z ↦
    iteratedDeriv (r - 1) (fun u ↦ R_n n u z) 0 / ((r - 1).factorial : ℂ)
  let T_lim : ℂ → ℂ := fun z ↦
    iteratedDeriv (r - 1) (fun u ↦ R_inf u z) 0 / ((r - 1).factorial : ℂ)
  let invG : ℂ → ℂ := fun z ↦ (Complex.Gamma (1 + z))⁻¹
  have hT_unif : TendstoUniformlyOn T T_lim atTop K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_re_pos).mp
      (tendstoLocallyUniformlyOn_taylorCoeff_R_n (r - 1)) K hKV hK
  have hinvG_cont : ContinuousOn invG K := by
    refine ContinuousOn.inv₀ ?_ fun z hz ↦ Gamma_one_add_ne_zero_of_re_pos (hKV hz)
    intro z hz
    have hpole : ∀ k : ℕ, (1 : ℂ) + z ≠ -(k : ℂ) := by
      intro k hk
      have hre := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith [show 0 < z.re from hKV hz]
    exact (((Complex.differentiableAt_Gamma (1 + z) hpole).comp z
      ((differentiableAt_const (1 : ℂ)).add differentiableAt_id)).continuousAt).continuousWithinAt
  have hinvG_unif : TendstoUniformlyOn (fun (_ : ℕ) z ↦ invG z) invG atTop K :=
    Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by
      simpa [dist_self] using hε
  have hT_cont : ContinuousOn T_lim K :=
    (differentiableOn_taylorCoeff_R_inf (r - 1)).continuousOn.mono hKV
  have hF_unif : TendstoUniformlyOn (fun n z ↦ invG z * T n z) (K_fun r) atTop K :=
    (tendstoUniformlyOn_mul_compact hK hinvG_unif hT_unif hinvG_cont hT_cont).congr_right
      fun z _ ↦ (K_fun_def r z).symm
  have hprod_unif : TendstoUniformlyOn (fun n z ↦ G n z * (invG z * T n z))
      (fun z ↦ 1 * K_fun r z) atTop K :=
    tendstoUniformlyOn_mul_compact hK (tendstoUniformlyOn_gamma_ratio_div_cpow_compact hK)
      hF_unif continuousOn_const ((differentiableOn_K_fun r).continuousOn.mono hKV)
  have hprod_lim : TendstoUniformlyOn (fun n z ↦ G n z * (invG z * T n z))
      (K_fun r) atTop K := by simpa only [one_mul] using hprod_unif
  refine hprod_lim.congr ?_
  filter_upwards [eventually_ge_atTop 1] with n _ z hz
  dsimp only [G, invG, T]
  rw [diagPoly_eq_gamma_ratio_mul_taylorCoeff_R_n hr n (hKV hz)]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Multiplicative remainder form of the diagonal asymptotic: for each fixed $r \ge 1$, there is an
error term $\mathrm{err}_r(n, z) \to 0$ locally uniformly on $\{\mathrm{Re}(z) > 0\}$ such that
$D_r(n; z) = n^z (K_r(z) + \mathrm{err}_r(n, z))$ for all $n \ge 1$ and $\mathrm{Re}(z) > 0$. -/
theorem thm_diagonalmass_uniform {r : ℕ} (hr : 1 ≤ r) :
    ∃ err : ℕ → ℂ → ℂ,
      TendstoLocallyUniformlyOn err 0 atTop {z : ℂ | 0 < z.re} ∧
      ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, 0 < z.re →
        diagPoly r n z = (n : ℂ) ^ z * (K_fun r z + err n z) := by
  let err : ℕ → ℂ → ℂ := fun n z ↦ diagPoly r n z / ((n : ℂ) ^ z) - K_fun r z
  refine ⟨err, ?_, fun n hn z _ ↦ ?_⟩
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_re_pos]
    intro K hKV hK
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_re_pos).mp
      (tendstoLocallyUniformlyOn_diagPoly_div_cpow hr) K hKV hK
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε] with n hn_z z hz
    simpa [err, dist_eq_norm, norm_sub_rev] using hn_z z hz
  · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcpow_ne : (n : ℂ) ^ z ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hn_ne]
      exact Complex.exp_ne_zero _
    dsimp only [err]
    rw [add_sub_cancel, mul_div_cancel₀ _ hcpow_ne]

/-- For every $r \in \mathbb{N}$ and $n \ge 1$, $z \mapsto D_r(n; z) / n^z$ is entire on
$\mathbb{C}$. -/
theorem differentiable_diagPoly_div_cpow (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Differentiable ℂ (fun z ↦ diagPoly r n z / ((n : ℂ) ^ z)) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (differentiable_diagPoly r n).div (differentiable_id.const_cpow (.inl hn_ne)) fun z ↦ ?_
  rw [Complex.cpow_def_of_ne_zero hn_ne]
  exact Complex.exp_ne_zero _

/-- Locally uniform convergence of every fixed $k$-th $z$-derivative of $D_r(n; z) / n^z$ to
$K_r^{(k)}(z)$ on $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv_diagPoly_div_cpow {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun n z ↦ iteratedDeriv k (fun w ↦ diagPoly r n w / ((n : ℂ) ^ w)) z)
      (iteratedDeriv k (K_fun r)) atTop {z : ℂ | 0 < z.re} := by
  refine tendstoLocallyUniformlyOn_iteratedDeriv isOpen_re_pos
    (tendstoLocallyUniformlyOn_diagPoly_div_cpow hr) ?_ k
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (differentiable_diagPoly_div_cpow r hn).differentiableOn

/-- Pointwise convergence at $z = 1$ of the $k$-th $z$-derivative of $D_r(n; z) / n^z$ to
$K_r^{(k)}(1)$ for every $r \ge 1$ and $k \in \mathbb{N}$. -/
theorem tendsto_iteratedDeriv_diagPoly_div_cpow_one {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    Tendsto (fun n ↦ iteratedDeriv k (fun z ↦ diagPoly r n z / ((n : ℂ) ^ z)) 1)
      atTop (𝓝 (iteratedDeriv k (K_fun r) 1)) :=
  (tendstoLocallyUniformlyOn_iteratedDeriv_diagPoly_div_cpow hr k).tendsto_at
    (by simp : (0 : ℝ) < (1 : ℂ).re)

/-- Specialization $k = 0$ at $z = 1$: $D_r(n; 1) / n \to K_r(1)$ in $\mathbb{C}$. -/
theorem tendsto_diagPoly_one_div_nat {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ diagPoly r n 1 / (n : ℂ)) atTop (𝓝 (K_fun r 1)) := by
  simpa only [iteratedDeriv_zero, Complex.cpow_one] using
    tendsto_iteratedDeriv_diagPoly_div_cpow_one hr 0

/-- Specialization $k = 1$ at $z = 1$: $\frac{d}{dz}\bigl(D_r(n; z) / n^z\bigr)\big|_{z=1} \to
K_r'(1)$. -/
theorem tendsto_deriv_diagPoly_div_cpow_one {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n ↦ deriv (fun z ↦ diagPoly r n z / ((n : ℂ) ^ z)) 1)
      atTop (𝓝 (deriv (K_fun r) 1)) := by
  simpa only [iteratedDeriv_one] using
    tendsto_iteratedDeriv_diagPoly_div_cpow_one hr 1

/-- Specialization $k = 2$ at $z = 1$:
$\frac{d^2}{dz^2}\bigl(D_r(n; z) / n^z\bigr)\big|_{z=1} \to K_r''(1)$. -/
theorem tendsto_iteratedDeriv_two_diagPoly_div_cpow_one {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n ↦ iteratedDeriv 2 (fun z ↦ diagPoly r n z / ((n : ℂ) ^ z)) 1)
      atTop (𝓝 (iteratedDeriv 2 (K_fun r) 1)) :=
  tendsto_iteratedDeriv_diagPoly_div_cpow_one hr 2

/-- Convergence of the rescaled total diagonal mass $D_r(n; 1) / n \to C_r$ as $n \to \infty$ for
every $r \ge 1$. -/
theorem tendsto_diagMass_div_nat {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ diagMass r n / (n : ℝ)) atTop (𝓝 (C_const r)) := by
  have h := (Complex.continuous_re.tendsto (K_fun r 1)).comp (tendsto_diagPoly_one_div_nat hr)
  have hfun : ((Complex.re ∘ fun n : ℕ ↦ diagPoly r n 1 / (n : ℂ)) : ℕ → ℝ) =
      fun n : ℕ ↦ diagMass r n / (n : ℝ) := by
    ext n
    simp only [Function.comp_apply, diagPoly_one]
    rw [show (diagMass r n : ℂ) / (n : ℂ) = (((diagMass r n / (n : ℝ) : ℝ) : ℂ)) by
      push_cast; rfl, Complex.ofReal_re]
  rwa [hfun, K_fun_one_eq_C_const, Complex.ofReal_re] at h

/-- Asymptotic equivalence $D_r(n; 1) \sim C_r n$ as $n \to \infty$ for every fixed $r \ge 1$. -/
theorem diagMass_isEquivalent {r : ℕ} (hr : 1 ≤ r) :
    (fun n : ℕ ↦ diagMass r n) ~[Filter.atTop] (fun n : ℕ ↦ C_const r * (n : ℝ)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hc_ne : C_const r ≠ 0 := (C_const_pos hr).ne'
  have hdiv : ((fun n : ℕ ↦ diagMass r n) / (fun n : ℕ ↦ C_const r * (n : ℝ))) =
      fun n : ℕ ↦ (diagMass r n / (n : ℝ)) / C_const r := by
    ext n
    exact div_mul_eq_div_div_swap (diagMass r n) (C_const r) (n : ℝ)
  rw [hdiv, ← div_self hc_ne]
  exact (tendsto_diagMass_div_nat hr).div_const (C_const r)

end DiagonalMassAsymptotics

end Papers.arxiv_2608_22561
