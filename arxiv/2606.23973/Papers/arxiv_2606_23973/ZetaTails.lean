module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Holcombe, "A Regularised Wallis
   Hierarchy", arXiv:2606.23973, https://arxiv.org/abs/2606.23973. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Regularised Wallis Hierarchy and Its Zeta Tails

This module formalizes the introductory classical products and the construction of the regularised
Wallis hierarchy and its Riemann zeta-function tails from S. R. Holcombe, *A Regularised Wallis
Hierarchy* (`arXiv:2606.23973`), under standard Lean axioms.

Starting from the classical Wallis product
$\prod_{n=1}^{\infty} \frac{4n^2}{4n^2 - 1} = \frac{\pi}{2}$ and the elementary telescoping
reciprocal product $\prod_{n=2}^{\infty} (1 - n^{-2}) = \frac{1}{2}$, the weight $1$ in
$(1 - n^{-2})^1$ is replaced by the polynomial exponent $n^m$ ($m \in \mathbb{N}$). Expanding
$n^m \log(1 - n^{-2}) = -\sum_{j=1}^{\infty} n^{m - 2j} / j$ identifies the non-summable terms over
$n \ge 2$ as precisely those with $1 \le j \le J_m$, where $J_m = \lfloor (m + 1)/2 \rfloor$.
Cancelling these divergent terms via a minimal exponential counterterm yields a convergent infinite
product $P_m$ whose logarithm interchanges by absolute convergence into the zeta-function tail
$-T_m = -\sum_{j = J_m + 1}^{\infty} \frac{\zeta(2j - m) - 1}{j}$, splitting into explicit even and
odd branches according to the parity of $m$.

## Main declarations

* `Papers.arxiv_2606_23973.hasProd_wallis_classical`,
  `Papers.arxiv_2606_23973.tprod_wallis_classical`: the classical Wallis infinite product for
  $\pi / 2$.
* `Papers.arxiv_2606_23973.prod_one_sub_inv_sq_Icc`,
  `Papers.arxiv_2606_23973.hasProd_one_sub_inv_sq`,
  `Papers.arxiv_2606_23973.tprod_one_sub_inv_sq`: telescoping evaluation of
  $\prod_{n=2}^N (1 - n^{-2}) = \frac{N + 1}{2N}$ and its limit $1 / 2$.
* `Papers.arxiv_2606_23973.wallisCutoff`,
  `Papers.arxiv_2606_23973.summable_zpow_sub_two_mul_iff`,
  `Papers.arxiv_2606_23973.not_summable_zpow_iff_le_wallisCutoff`: minimal-subtraction cutoff
  $J_m = \lfloor (m + 1)/2 \rfloor$ and characterization of the non-summable terms $n^{m - 2j}$.
* `Papers.arxiv_2606_23973.wallisFactor`, `Papers.arxiv_2606_23973.wallisPartialProd`,
  `Papers.arxiv_2606_23973.wallisProd`, `Papers.arxiv_2606_23973.zetaTail`: the regularised
  Wallis factors, partial products $P_{m,N}$, infinite products $P_m$, and zeta tails $T_m$.
* `Papers.arxiv_2606_23973.multipliable_wallisFactor`,
  `Papers.arxiv_2606_23973.log_wallisProd_eq_neg_tsum_tsum`,
  `Papers.arxiv_2606_23973.log_wallisProd_eq_neg_zetaTail`,
  `Papers.arxiv_2606_23973.wallisProd_eq_exp_neg_zetaTail`: convergence of $P_m$, double-series
  interchange, and the identity $\log P_m = -T_m$.
* `Papers.arxiv_2606_23973.zetaTail_two_mul`,
  `Papers.arxiv_2606_23973.log_wallisProd_two_mul_eq_tsum`,
  `Papers.arxiv_2606_23973.zetaTail_two_mul_add_one`,
  `Papers.arxiv_2606_23973.log_wallisProd_two_mul_add_one_eq_tsum`: parity decomposition of
  $T_m$ and $\log P_m$ into even and odd zeta-value series.

## Source correspondence

* Section 1 (*Introduction*, lines 51–60 of `regularised_wallis_hierarchy.tex`):
  `hasProd_wallis_classical`, `tprod_wallis_classical`, `prod_one_sub_inv_sq_Icc`,
  `tendsto_prod_one_sub_inv_sq`, `hasProd_one_sub_inv_sq`, `tprod_one_sub_inv_sq`.
* Section 2 (*The hierarchy and its zeta tails*, lines 98–161 of
  `regularised_wallis_hierarchy.tex`): `wallisCutoff`, `summable_zpow_sub_two_mul_iff`,
  `not_summable_zpow_iff_le_wallisCutoff`, `summable_zpow_iff_wallisCutoff_lt`, `wallisFactor`,
  `wallisPartialProd`, `wallisProd`, `zetaTail`, `hasSum_log_one_sub_inv_sq`,
  `log_one_sub_inv_sq`, `pow_mul_log_one_sub_inv_sq`, `log_wallisFactor`, `log_wallisPartialProd`,
  `multipliable_wallisFactor`, `hasProd_wallisFactor`, `tendsto_wallisPartialProd`,
  `wallisProd_pos`, `wallisProd_zero`, `hasSum_inv_nat_pow_add_two`,
  `riemannZeta_re_sub_one_nonneg`, `riemannZeta_re_sub_one_le`, `summable_zetaTail_term`,
  `log_wallisProd_eq_neg_tsum_tsum`, `wallisProd_eq_exp_neg_zetaTail`,
  `log_wallisProd_eq_neg_zetaTail`, `zetaTail_two_mul`, `log_wallisProd_two_mul_eq_tsum`,
  `zetaTail_two_mul_add_one`, `log_wallisProd_two_mul_add_one_eq_tsum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_23973

/-! ### Classical Wallis product and telescoping reciprocal product -/

private lemma prod_Icc_two_eq_prod_range (f : ℕ → ℝ) (M : ℕ) :
    ∏ n ∈ Finset.Icc 2 (M + 1), f n = ∏ k ∈ Finset.range M, f (k + 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_Icc_succ_top (by omega) f, ih, Finset.prod_range_succ]

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, f j = ∑ k ∈ Finset.range J, f (k + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega) f, ih, Finset.sum_range_succ]

/-- Classical Wallis infinite product
$\prod_{k=0}^{\infty} \frac{4(k+1)^2}{4(k+1)^2 - 1} = \pi / 2$, formulated via `HasProd`. -/
theorem hasProd_wallis_classical :
    HasProd (fun k : ℕ ↦ (4 * ((k + 1 : ℕ) : ℝ) ^ 2) / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1))
      (Real.pi / 2) := by
  let f : ℕ → ℝ := fun k ↦ (4 * ((k + 1 : ℕ) : ℝ) ^ 2) / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)
  have hden_pos : ∀ k : ℕ, 0 < 4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := fun k ↦ by
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith
  have hf_add : ∀ k : ℕ, f k = 1 + 1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) := fun k ↦ by
    have hne : 4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := (hden_pos k).ne'
    change (4 * ((k + 1 : ℕ) : ℝ) ^ 2) / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) = _
    field
  have hsum : Summable (fun k : ℕ ↦ ‖1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)‖) := by
    have hsq : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
      (_root_.summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsq
    have hd : 0 < 4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := hden_pos k
    rw [Real.norm_of_nonneg (by positivity)]
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hmult : Multipliable f :=
    (multipliable_one_add_of_summable hsum).congr fun k ↦ (hf_add k).symm
  rw [hmult.hasProd_iff_tendsto_nat]
  refine Real.tendsto_prod_pi_div_two.congr fun M ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  have hne : 4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := (hden_pos k).ne'
  have h1 : (2 : ℝ) * k + 1 ≠ 0 := by positivity
  have h3 : (2 : ℝ) * k + 3 ≠ 0 := by positivity
  change ((2 : ℝ) * k + 2) / (2 * k + 1) * ((2 * k + 2) / (2 * k + 3)) =
    (4 * ((k + 1 : ℕ) : ℝ) ^ 2) / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 h3) hne]
  push_cast
  ring

/-- Classical Wallis infinite product $\prod_{k=0}^{\infty} \frac{4(k+1)^2}{4(k+1)^2 - 1} = \pi / 2$
expressed as a `tprod`. -/
theorem tprod_wallis_classical :
    (∏' k : ℕ, (4 * ((k + 1 : ℕ) : ℝ) ^ 2) / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)) = Real.pi / 2 :=
  hasProd_wallis_classical.tprod_eq

/-- Telescoping evaluation of the finite reciprocal Wallis product
$\prod_{n=2}^N (1 - n^{-2}) = \frac{N + 1}{2N}$ for $N \ge 1$. -/
theorem prod_one_sub_inv_sq_Icc {N : ℕ} (hN : 1 ≤ N) :
    ∏ n ∈ Finset.Icc 2 N, (1 - 1 / (n : ℝ) ^ 2) = ((N + 1 : ℕ) : ℝ) / (2 * (N : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field

/-- The partial products $\prod_{n=2}^N (1 - n^{-2})$ converge to $1 / 2$ as $N \to \infty$. -/
theorem tendsto_prod_one_sub_inv_sq :
    Filter.Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.Icc 2 N, (1 - 1 / (n : ℝ) ^ 2))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * ((N : ℝ)⁻¹))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  rw [prod_one_sub_inv_sq_Icc hN]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field

/-- Unconditional infinite product $\prod_{k=0}^{\infty} (1 - (k + 2)^{-2}) = 1 / 2$. -/
theorem hasProd_one_sub_inv_sq :
    HasProd (fun k : ℕ ↦ 1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 2) (1 / 2 : ℝ) := by
  have hsum : Summable (fun k : ℕ ↦ ‖(1 / ((k + 2 : ℕ) : ℝ) ^ 2 : ℝ)‖) := by
    have hsq : Summable (fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ) ^ 2) :=
      (_root_.summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact hsq.congr fun k ↦ (Real.norm_of_nonneg (by positivity)).symm
  have hmult : Multipliable (fun k : ℕ ↦ 1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 2) :=
    multipliable_one_sub_of_summable hsum
  rw [hmult.hasProd_iff_tendsto_nat]
  have hcomp := tendsto_prod_one_sub_inv_sq.comp (Filter.tendsto_add_atTop_nat 1)
  exact hcomp.congr fun M ↦ prod_Icc_two_eq_prod_range (fun n ↦ 1 - 1 / (n : ℝ) ^ 2) M

/-- Infinite product identity $\prod_{k=0}^{\infty} (1 - (k + 2)^{-2}) = 1 / 2$ via `tprod`. -/
theorem tprod_one_sub_inv_sq :
    (∏' k : ℕ, (1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 2)) = (1 / 2 : ℝ) :=
  hasProd_one_sub_inv_sq.tprod_eq

/-! ### Minimal-subtraction cutoff and summability characterization -/

/-- Minimal-subtraction cutoff $J_m = \lfloor (m + 1) / 2 \rfloor$ counting the divergent terms in
the logarithmic expansion of $(1 - n^{-2})^{n^m}$. -/
def wallisCutoff (m : ℕ) : ℕ :=
  (m + 1) / 2

/-- Definitional unfolding of `wallisCutoff`. -/
lemma wallisCutoff_def (m : ℕ) : wallisCutoff m = (m + 1) / 2 :=
  rfl

/-- At $m = 0$, no counterterms are subtracted: $J_0 = 0$. -/
@[simp, grind =]
lemma wallisCutoff_zero : wallisCutoff 0 = 0 :=
  rfl

/-- At $m = 1$, a single counterterm is subtracted: $J_1 = 1$. -/
@[simp, grind =]
lemma wallisCutoff_one : wallisCutoff 1 = 1 :=
  rfl

/-- Even-weight cutoff formula $J_{2a} = a$. -/
@[simp, grind =]
lemma wallisCutoff_two_mul (a : ℕ) : wallisCutoff (2 * a) = a := by
  simp only [wallisCutoff]
  omega

/-- Odd-weight cutoff formula $J_{2a + 1} = a + 1$. -/
@[simp, grind =]
lemma wallisCutoff_two_mul_add_one (a : ℕ) : wallisCutoff (2 * a + 1) = a + 1 := by
  simp only [wallisCutoff]
  omega

/-- The power series term $(k + 2)^{m - 2j}$ is summable over $k \in \mathbb{N}$ if and only if
$m - 2j < -1$. -/
theorem summable_zpow_sub_two_mul_iff (m j : ℕ) :
    Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ ((m : ℤ) - 2 * (j : ℤ))) ↔
      (m : ℤ) - 2 * (j : ℤ) < -1 := by
  let e : ℤ := (m : ℤ) - 2 * (j : ℤ)
  have heq : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ e) = fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ (e : ℝ) := by
    ext k
    exact (Real.rpow_intCast ((k + 2 : ℕ) : ℝ) e).symm
  rw [heq, _root_.summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (e : ℝ)) 2,
    Real.summable_nat_rpow, ← Int.cast_one, ← Int.cast_neg]
  exact Int.cast_lt

/-- The term $(k + 2)^{m - 2j}$ fails to be summable over $k \in \mathbb{N}$ if and only if
$j \le J_m$. -/
theorem not_summable_zpow_iff_le_wallisCutoff (m j : ℕ) :
    ¬ Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ ((m : ℤ) - 2 * (j : ℤ))) ↔
      j ≤ wallisCutoff m := by
  rw [summable_zpow_sub_two_mul_iff, wallisCutoff_def]
  omega

/-- The term $(k + 2)^{m - 2j}$ is summable over $k \in \mathbb{N}$ if and only if $J_m < j$. -/
theorem summable_zpow_iff_wallisCutoff_lt (m j : ℕ) :
    Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ ((m : ℤ) - 2 * (j : ℤ))) ↔
      wallisCutoff m < j := by
  rw [summable_zpow_sub_two_mul_iff, wallisCutoff_def]
  omega

/-! ### Regularised Wallis factors, products, and zeta tails -/

/-- Individual regularised Wallis factor
$\exp\!\left(\sum_{j=1}^{J_m} \frac{n^{m - 2j}}{j}\right) \left(1 - \frac{1}{n^2}\right)^{n^m}$. -/
noncomputable def wallisFactor (m n : ℕ) : ℝ :=
  Real.exp (∑ j ∈ Finset.Icc 1 (wallisCutoff m), ((n : ℝ) ^ ((m : ℤ) - 2 * (j : ℤ))) / (j : ℝ)) *
    (1 - 1 / (n : ℝ) ^ 2) ^ (n ^ m)

/-- Definitional unfolding of `wallisFactor`. -/
lemma wallisFactor_def (m n : ℕ) :
    wallisFactor m n =
      Real.exp
        (∑ j ∈ Finset.Icc 1 (wallisCutoff m), ((n : ℝ) ^ ((m : ℤ) - 2 * (j : ℤ))) / (j : ℝ)) *
        (1 - 1 / (n : ℝ) ^ 2) ^ (n ^ m) :=
  rfl

/-- At weight $m = 0$, the regularised Wallis factor reduces to the unregularised reciprocal Wallis
factor $1 - n^{-2}$. -/
@[simp, grind =]
lemma wallisFactor_zero (n : ℕ) : wallisFactor 0 n = 1 - 1 / (n : ℝ) ^ 2 := by
  simp [wallisFactor]

private lemma one_sub_inv_sq_pos {n : ℕ} (hn : 2 ≤ n) : 0 < 1 - 1 / (n : ℝ) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : 1 / (n : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  linarith

/-- Every regularised Wallis factor with $n \ge 2$ is strictly positive. -/
lemma wallisFactor_pos (m : ℕ) {n : ℕ} (hn : 2 ≤ n) : 0 < wallisFactor m n :=
  mul_pos (Real.exp_pos _) (pow_pos (one_sub_inv_sq_pos hn) _)

/-- Finite partial product $P_{m,N} = \prod_{n=2}^N \mathrm{wallisFactor}(m, n)$ of the regularised
Wallis hierarchy. -/
noncomputable def wallisPartialProd (m N : ℕ) : ℝ :=
  ∏ n ∈ Finset.Icc 2 N, wallisFactor m n

/-- Definitional unfolding of `wallisPartialProd`. -/
lemma wallisPartialProd_def (m N : ℕ) :
    wallisPartialProd m N = ∏ n ∈ Finset.Icc 2 N, wallisFactor m n :=
  rfl

/-- Every partial product $P_{m,N}$ is strictly positive. -/
lemma wallisPartialProd_pos (m N : ℕ) : 0 < wallisPartialProd m N :=
  Finset.prod_pos fun _ hn ↦ wallisFactor_pos m (Finset.mem_Icc.mp hn).1

/-- Infinite regularised Wallis product
$P_m = \prod_{k=0}^{\infty} \mathrm{wallisFactor}(m, k+2)$. -/
noncomputable def wallisProd (m : ℕ) : ℝ :=
  ∏' k : ℕ, wallisFactor m (k + 2)

/-- Definitional unfolding of `wallisProd`. -/
lemma wallisProd_def (m : ℕ) :
    wallisProd m = ∏' k : ℕ, wallisFactor m (k + 2) :=
  rfl

/-- Zeta-function tail $T_m = \sum_{j = J_m + 1}^{\infty} \frac{\mathrm{Re}\,\zeta(2j - m) - 1}{j}$
governing the logarithm of $P_m$. -/
noncomputable def zetaTail (m : ℕ) : ℝ :=
  ∑' k : ℕ, ((riemannZeta (2 * ((wallisCutoff m + k + 1 : ℕ) : ℂ) - (m : ℂ))).re - 1) /
    ((wallisCutoff m + k + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `zetaTail`. -/
lemma zetaTail_def (m : ℕ) :
    zetaTail m =
      ∑' k : ℕ, ((riemannZeta (2 * ((wallisCutoff m + k + 1 : ℕ) : ℂ) - (m : ℂ))).re - 1) /
        ((wallisCutoff m + k + 1 : ℕ) : ℝ) :=
  rfl

/-! ### Logarithmic expansion, multipliability, double-series interchange, and parity branches -/

/-- Mercator power-series expansion
$-\log(1 - n^{-2}) = \sum_{k=0}^{\infty} \frac{1}{(k+1) n^{2(k+1)}}$ for $n \ge 2$. -/
theorem hasSum_log_one_sub_inv_sq {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ (2 * (k + 1))))
      (-Real.log (1 - 1 / (n : ℝ) ^ 2)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have habs : |1 / (n : ℝ) ^ 2| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
    nlinarith
  refine (Real.hasSum_pow_div_log_of_abs_lt_one habs).congr_fun fun k ↦ ?_
  rw [one_div_pow, ← pow_mul, div_div, mul_comm (((n : ℝ) ^ (2 * (k + 1)))) _]
  push_cast
  rfl

/-- Identity $\log(1 - n^{-2}) = -\sum_{k=0}^{\infty} \frac{1}{(k+1) n^{2(k+1)}}$ for $n \ge 2$. -/
theorem log_one_sub_inv_sq {n : ℕ} (hn : 2 ≤ n) :
    Real.log (1 - 1 / (n : ℝ) ^ 2) =
      -∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ (2 * (k + 1))) := by
  linarith [(hasSum_log_one_sub_inv_sq hn).tsum_eq]

/-- Weighted logarithmic expansion
$n^m \log(1 - n^{-2}) = -\sum_{k=0}^{\infty} \frac{n^{m - 2(k+1)}}{k + 1}$ for $n \ge 2$. -/
theorem pow_mul_log_one_sub_inv_sq (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ m * Real.log (1 - 1 / (n : ℝ) ^ 2) =
      -∑' k : ℕ, ((n : ℝ) ^ ((m : ℤ) - 2 * ((k + 1 : ℕ) : ℤ))) / ((k + 1 : ℕ) : ℝ) := by
  rw [log_one_sub_inv_sq hn, mul_neg, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz : (n : ℝ) ^ ((m : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) =
      (n : ℝ) ^ m / (n : ℝ) ^ (2 * (k + 1)) := by
    rw [zpow_sub₀ hn0, zpow_natCast]
    have h2 : (2 : ℤ) * ((k + 1 : ℕ) : ℤ) = ((2 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [h2, zpow_natCast]
  rw [hz]
  field

/-- Exact cancellation of the counterterm sum in the logarithm of `wallisFactor`: only terms with
index $j \ge J_m + 1$ remain. -/
theorem log_wallisFactor (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    Real.log (wallisFactor m n) =
      -∑' k : ℕ, ((n : ℝ) ^ ((m : ℤ) - 2 * ((wallisCutoff m + k + 1 : ℕ) : ℤ))) /
        ((wallisCutoff m + k + 1 : ℕ) : ℝ) := by
  let g : ℕ → ℝ := fun k ↦ ((n : ℝ) ^ ((m : ℤ) - 2 * ((k + 1 : ℕ) : ℤ))) / ((k + 1 : ℕ) : ℝ)
  have hpos : 0 < (1 - 1 / (n : ℝ) ^ 2) ^ (n ^ m) := pow_pos (one_sub_inv_sq_pos hn) _
  rw [wallisFactor_def, Real.log_mul (Real.exp_ne_zero _) hpos.ne', Real.log_exp, Real.log_pow,
    Nat.cast_pow, pow_mul_log_one_sub_inv_sq m hn]
  have hg_eq : ∀ k : ℕ, g k =
      (n : ℝ) ^ m * (1 / (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ (2 * (k + 1)))) := fun k ↦ by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change ((n : ℝ) ^ ((m : ℤ) - 2 * ((k + 1 : ℕ) : ℤ))) / ((k + 1 : ℕ) : ℝ) = _
    rw [zpow_sub₀ hn0, zpow_natCast]
    have h2 : (2 : ℤ) * ((k + 1 : ℕ) : ℤ) = ((2 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [h2, zpow_natCast]
    field
  have hg_sum : Summable g :=
    ((hasSum_log_one_sub_inv_sq hn).summable.mul_left ((n : ℝ) ^ m)).congr fun k ↦ (hg_eq k).symm
  have hhead :
      (∑ j ∈ Finset.Icc 1 (wallisCutoff m), ((n : ℝ) ^ ((m : ℤ) - 2 * (j : ℤ))) / (j : ℝ)) =
        ∑ k ∈ Finset.range (wallisCutoff m), g k := by
    simpa [g] using sum_Icc_one_eq_sum_range
      (fun j ↦ ((n : ℝ) ^ ((m : ℤ) - 2 * (j : ℤ))) / (j : ℝ)) (wallisCutoff m)
  rw [hhead, ← hg_sum.sum_add_tsum_nat_add (wallisCutoff m)]
  have hshift : (∑' k : ℕ, g (k + wallisCutoff m)) =
      ∑' k : ℕ, ((n : ℝ) ^ ((m : ℤ) - 2 * ((wallisCutoff m + k + 1 : ℕ) : ℤ))) /
        ((wallisCutoff m + k + 1 : ℕ) : ℝ) :=
    tsum_congr fun k ↦ by
      change ((n : ℝ) ^ ((m : ℤ) - 2 * ((k + wallisCutoff m + 1 : ℕ) : ℤ))) /
        ((k + wallisCutoff m + 1 : ℕ) : ℝ) = _
      rw [Nat.add_comm k (wallisCutoff m)]
  linarith

/-- Logarithm of the finite partial product $P_{m,N}$ as a finite-by-infinite sum over the
convergent tail indices $j \ge J_m + 1$. -/
theorem log_wallisPartialProd (m N : ℕ) :
    Real.log (wallisPartialProd m N) =
      -∑ n ∈ Finset.Icc 2 N, ∑' k : ℕ,
        ((n : ℝ) ^ ((m : ℤ) - 2 * ((wallisCutoff m + k + 1 : ℕ) : ℤ))) /
          ((wallisCutoff m + k + 1 : ℕ) : ℝ) := by
  rw [wallisPartialProd_def,
    Real.log_prod fun n hn ↦ (wallisFactor_pos m (Finset.mem_Icc.mp hn).1).ne',
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  exact log_wallisFactor m (Finset.mem_Icc.mp hn).1

private noncomputable def tailTerm (m r k : ℕ) : ℝ :=
  (((r + 2 : ℕ) : ℝ) ^ ((m : ℤ) - 2 * ((wallisCutoff m + k + 1 : ℕ) : ℤ))) /
    ((wallisCutoff m + k + 1 : ℕ) : ℝ)

private lemma tailTerm_eq_inv_pow (m r k : ℕ) :
    tailTerm m r k =
      (1 / ((wallisCutoff m + k + 1 : ℕ) : ℝ)) *
        (1 / (((r + 2 : ℕ) : ℝ) ^ (2 * (wallisCutoff m + k + 1) - m))) := by
  have hm : m ≤ 2 * (wallisCutoff m + k + 1) := by
    rw [wallisCutoff_def]
    omega
  have hexp : (m : ℤ) - 2 * ((wallisCutoff m + k + 1 : ℕ) : ℤ) =
      -((2 * (wallisCutoff m + k + 1) - m : ℕ) : ℤ) := by
    omega
  have hr0 : ((r + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [tailTerm, hexp, zpow_neg, zpow_natCast]
  field

private lemma sum_range_inv_nat_sq_add_two_le_one (M : ℕ) :
    ∑ r ∈ Finset.range M, (1 / ((r + 2 : ℕ) : ℝ) ^ 2) ≤ 1 := by
  have htel : ∀ M : ℕ,
      ∑ r ∈ Finset.range M, (1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 2 : ℕ) : ℝ)) =
        1 - 1 / ((M + 1 : ℕ) : ℝ) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hle : ∑ r ∈ Finset.range M, (1 / ((r + 2 : ℕ) : ℝ) ^ 2) ≤
      ∑ r ∈ Finset.range M, (1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 2 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hr1 : 0 < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr2 : 0 < ((r + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff : 1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 2 : ℕ) : ℝ) =
        1 / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) := by
      have heq : ((r + 2 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
      rw [div_sub_div _ _ hr1.ne' hr2.ne', one_mul, mul_one, heq]
    rw [hdiff]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hlt : ((r + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ r + 2)
    nlinarith
  have hpos : 0 ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
  linarith [htel M]

private lemma tsum_inv_nat_pow_add_two_le {s : ℕ} (hs : 2 ≤ s) :
    (∑' r : ℕ, 1 / ((r + 2 : ℕ) : ℝ) ^ s) ≤ 1 / (2 : ℝ) ^ (s - 2) := by
  have htsum2 : (∑' r : ℕ, 1 / ((r + 2 : ℕ) : ℝ) ^ 2) ≤ 1 :=
    Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) sum_range_inv_nat_sq_add_two_le_one
  have hsum2 : Summable (fun r : ℕ ↦ 1 / ((r + 2 : ℕ) : ℝ) ^ 2) :=
    (_root_.summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hsum_s : Summable (fun r : ℕ ↦ 1 / ((r + 2 : ℕ) : ℝ) ^ s) :=
    (_root_.summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
  have hpt : ∀ r : ℕ, 1 / ((r + 2 : ℕ) : ℝ) ^ s ≤
      (1 / (2 : ℝ) ^ (s - 2)) * (1 / ((r + 2 : ℕ) : ℝ) ^ 2) := fun r ↦ by
    rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hr2 : (2 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ r + 2)
    calc
      (2 : ℝ) ^ (s - 2) * ((r + 2 : ℕ) : ℝ) ^ 2
        ≤ ((r + 2 : ℕ) : ℝ) ^ (s - 2) * ((r + 2 : ℕ) : ℝ) ^ 2 := by gcongr
      _ = ((r + 2 : ℕ) : ℝ) ^ s := by
        rw [← pow_add, Nat.sub_add_cancel hs]
  calc
    (∑' r : ℕ, 1 / ((r + 2 : ℕ) : ℝ) ^ s)
      ≤ ∑' r : ℕ, (1 / (2 : ℝ) ^ (s - 2)) * (1 / ((r + 2 : ℕ) : ℝ) ^ 2) :=
        hsum_s.tsum_le_tsum hpt (hsum2.mul_left _)
    _ = (1 / (2 : ℝ) ^ (s - 2)) * ∑' r : ℕ, 1 / ((r + 2 : ℕ) : ℝ) ^ 2 := tsum_mul_left
    _ ≤ (1 / (2 : ℝ) ^ (s - 2)) * 1 :=
        mul_le_mul_of_nonneg_left htsum2 (by positivity)
    _ = 1 / (2 : ℝ) ^ (s - 2) := mul_one _

private lemma summable_uncurry_tailTerm (m : ℕ) :
    Summable (Function.uncurry (tailTerm m)) := by
  let g : ℕ × ℕ → ℝ := fun p ↦ tailTerm m p.2 p.1
  have hg_nonneg : 0 ≤ g := fun ⟨k, r⟩ ↦ by
    dsimp [g]
    rw [tailTerm_eq_inv_pow]
    positivity
  have hg_row : ∀ k : ℕ, Summable (fun r : ℕ ↦ g (k, r)) := fun k ↦ by
    have hs : 1 < 2 * (wallisCutoff m + k + 1) - m := by
      rw [wallisCutoff_def]
      omega
    have hpow : Summable (fun r : ℕ ↦ 1 / ((r + 2 : ℕ) : ℝ) ^ (2 * (wallisCutoff m + k + 1) - m)) :=
      (_root_.summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr hs)
    exact (hpow.mul_left (1 / ((wallisCutoff m + k + 1 : ℕ) : ℝ))).congr
      fun r ↦ (tailTerm_eq_inv_pow m r k).symm
  have hg_col : Summable (fun k : ℕ ↦ ∑' r : ℕ, g (k, r)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ tsum_nonneg fun r ↦ hg_nonneg (k, r)) (fun k ↦ ?_) summable_geometric_two
    have hs2 : 2 ≤ 2 * (wallisCutoff m + k + 1) - m := by
      rw [wallisCutoff_def]
      omega
    have hk_le : k ≤ (2 * (wallisCutoff m + k + 1) - m) - 2 := by
      rw [wallisCutoff_def]
      omega
    have htsum_eq : (∑' r : ℕ, g (k, r)) =
        (1 / ((wallisCutoff m + k + 1 : ℕ) : ℝ)) *
          ∑' r : ℕ, 1 / ((r + 2 : ℕ) : ℝ) ^ (2 * (wallisCutoff m + k + 1) - m) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun r ↦ tailTerm_eq_inv_pow m r k
    rw [htsum_eq]
    have h1 : (1 / ((wallisCutoff m + k + 1 : ℕ) : ℝ)) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ wallisCutoff m + k + 1)) (by positivity)
    have h2 := tsum_inv_nat_pow_add_two_le hs2
    have h3 : 1 / (2 : ℝ) ^ ((2 * (wallisCutoff m + k + 1) - m) - 2) ≤ (1 / 2 : ℝ) ^ k := by
      rw [one_div_pow]
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact pow_le_pow_right₀ one_le_two hk_le
    calc
      (1 / ((wallisCutoff m + k + 1 : ℕ) : ℝ)) *
          ∑' r : ℕ, 1 / ((r + 2 : ℕ) : ℝ) ^ (2 * (wallisCutoff m + k + 1) - m)
        ≤ 1 * (1 / (2 : ℝ) ^ ((2 * (wallisCutoff m + k + 1) - m) - 2)) :=
          mul_le_mul h1 h2 (tsum_nonneg fun _ ↦ by positivity) zero_le_one
      _ = 1 / (2 : ℝ) ^ ((2 * (wallisCutoff m + k + 1) - m) - 2) := one_mul _
      _ ≤ (1 / 2 : ℝ) ^ k := h3
  have hg_sum : Summable g := (summable_prod_of_nonneg hg_nonneg).mpr ⟨hg_row, hg_col⟩
  exact (Equiv.prodComm ℕ ℕ).summable_iff.mp hg_sum

private lemma summable_log_wallisFactor (m : ℕ) :
    Summable (fun r : ℕ ↦ Real.log (wallisFactor m (r + 2))) := by
  have hrow : Summable (fun r : ℕ ↦ ∑' k : ℕ, tailTerm m r k) :=
    (summable_uncurry_tailTerm m).prod
  exact hrow.neg.congr fun r ↦ (log_wallisFactor m (by omega : 2 ≤ r + 2)).symm

/-- Unconditional multipliability of the regularised Wallis factors over $n = k + 2 \ge 2$. -/
theorem multipliable_wallisFactor (m : ℕ) :
    Multipliable (fun k : ℕ ↦ wallisFactor m (k + 2)) :=
  Real.multipliable_of_summable_log (fun k ↦ wallisFactor_pos m (by omega))
    (summable_log_wallisFactor m)

/-- The regularised Wallis factors have infinite product `wallisProd m`. -/
theorem hasProd_wallisFactor (m : ℕ) :
    HasProd (fun k : ℕ ↦ wallisFactor m (k + 2)) (wallisProd m) :=
  wallisProd_def m ▸ (multipliable_wallisFactor m).hasProd

/-- The finite partial products $P_{m,N}$ converge to $P_m$ as $N \to \infty$. -/
theorem tendsto_wallisPartialProd (m : ℕ) :
    Filter.Tendsto (wallisPartialProd m) Filter.atTop (nhds (wallisProd m)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine (hasProd_wallisFactor m).tendsto_prod_nat.congr fun M ↦ ?_
  simpa [wallisPartialProd_def] using (prod_Icc_two_eq_prod_range (wallisFactor m) M).symm

/-- Every regularised Wallis product $P_m$ is strictly positive. -/
theorem wallisProd_pos (m : ℕ) : 0 < wallisProd m := by
  rw [wallisProd_def, ← Real.rexp_tsum_eq_tprod (fun k ↦ wallisFactor_pos m (by omega))
    (summable_log_wallisFactor m)]
  exact Real.exp_pos _

/-- At weight $m = 0$, the regularised Wallis product $P_0$ equals the telescoping value $1 / 2$. -/
theorem wallisProd_zero : wallisProd 0 = 1 / 2 := by
  simp only [wallisProd_def, wallisFactor_zero, tprod_one_sub_inv_sq]

/-- Dirichlet-series tail $\sum_{r=0}^{\infty} (r + 2)^{-s} = \mathrm{Re}\,\zeta(s) - 1$ for every
integer $s \ge 2$. -/
theorem hasSum_inv_nat_pow_add_two {s : ℕ} (hs : 2 ≤ s) :
    HasSum (fun r : ℕ ↦ 1 / ((r + 2 : ℕ) : ℝ) ^ s) ((riemannZeta (s : ℂ)).re - 1) := by
  have hs1 : 1 < s := by omega
  have hsum1 : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ s) :=
    (_root_.summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hs1)
  have hzeta : riemannZeta (s : ℂ) =
      ((∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ) := by
    have hre : 1 < (s : ℂ).re := by simp [hs1]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.cpow_natCast]
    push_cast
    rfl
  have hre_eq : (riemannZeta (s : ℂ)).re = ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ s := by
    rw [hzeta, Complex.ofReal_re]
  have hhas1 : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ s) ((riemannZeta (s : ℂ)).re) :=
    hre_eq ▸ hsum1.hasSum
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ s) 1).mpr hhas1
  simpa [Finset.sum_range_one, add_assoc] using hshift

/-- Positivity bound $\mathrm{Re}\,\zeta(s) - 1 \ge 0$ for every integer $s \ge 2$. -/
theorem riemannZeta_re_sub_one_nonneg {s : ℕ} (hs : 2 ≤ s) :
    0 ≤ (riemannZeta (s : ℂ)).re - 1 := by
  rw [← (hasSum_inv_nat_pow_add_two hs).tsum_eq]
  exact tsum_nonneg fun _ ↦ by positivity

/-- Geometric tail bound $\mathrm{Re}\,\zeta(s) - 1 \le 2^{-(s - 2)}$ for every integer
$s \ge 2$. -/
theorem riemannZeta_re_sub_one_le {s : ℕ} (hs : 2 ≤ s) :
    (riemannZeta (s : ℂ)).re - 1 ≤ 1 / (2 : ℝ) ^ (s - 2) := by
  rw [← (hasSum_inv_nat_pow_add_two hs).tsum_eq]
  exact tsum_inv_nat_pow_add_two_le hs

private lemma two_mul_wallisCutoff_sub_cast (m k : ℕ) :
    2 * ((wallisCutoff m + k + 1 : ℕ) : ℂ) - (m : ℂ) =
      ((2 * (wallisCutoff m + k + 1) - m : ℕ) : ℂ) := by
  have hm : m ≤ 2 * (wallisCutoff m + k + 1) := by
    rw [wallisCutoff_def]
    omega
  rw [Nat.cast_sub hm]
  push_cast
  ring

/-- Summability of the zeta-tail series defining `zetaTail m`. -/
theorem summable_zetaTail_term (m : ℕ) :
    Summable (fun k : ℕ ↦
      ((riemannZeta (2 * ((wallisCutoff m + k + 1 : ℕ) : ℂ) - (m : ℂ))).re - 1) /
        ((wallisCutoff m + k + 1 : ℕ) : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) summable_geometric_two
  · rw [two_mul_wallisCutoff_sub_cast]
    have hs : 2 ≤ 2 * (wallisCutoff m + k + 1) - m := by
      rw [wallisCutoff_def]
      omega
    exact div_nonneg (riemannZeta_re_sub_one_nonneg hs) (by positivity)
  · rw [two_mul_wallisCutoff_sub_cast]
    have hs : 2 ≤ 2 * (wallisCutoff m + k + 1) - m := by
      rw [wallisCutoff_def]
      omega
    have hk_le : k ≤ (2 * (wallisCutoff m + k + 1) - m) - 2 := by
      rw [wallisCutoff_def]
      omega
    have hnonneg := riemannZeta_re_sub_one_nonneg hs
    have hdiv : ((riemannZeta ((2 * (wallisCutoff m + k + 1) - m : ℕ) : ℂ)).re - 1) /
        ((wallisCutoff m + k + 1 : ℕ) : ℝ) ≤
        (riemannZeta ((2 * (wallisCutoff m + k + 1) - m : ℕ) : ℂ)).re - 1 :=
      div_le_self hnonneg (by exact_mod_cast (by omega : 1 ≤ wallisCutoff m + k + 1))
    refine hdiv.trans ((riemannZeta_re_sub_one_le hs).trans ?_)
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hk_le)

/-- Double-series interchange expressing $\log P_m$ by summing first over $n = r + 2 \ge 2$ and
then over $j = J_m + k + 1 \ge J_m + 1$. -/
theorem log_wallisProd_eq_neg_tsum_tsum (m : ℕ) :
    Real.log (wallisProd m) =
      -∑' k : ℕ, (1 / ((wallisCutoff m + k + 1 : ℕ) : ℝ)) *
        ∑' r : ℕ, 1 / (((r + 2 : ℕ) : ℝ) ^ (2 * (wallisCutoff m + k + 1) - m)) := by
  have hexp := Real.rexp_tsum_eq_tprod (fun r ↦ wallisFactor_pos m (by omega : 2 ≤ r + 2))
    (summable_log_wallisFactor m)
  rw [wallisProd_def, ← hexp, Real.log_exp]
  have hlog : (∑' r : ℕ, Real.log (wallisFactor m (r + 2))) =
      -∑' r : ℕ, ∑' k : ℕ, tailTerm m r k := by
    rw [← tsum_neg]
    exact tsum_congr fun r ↦ log_wallisFactor m (by omega : 2 ≤ r + 2)
  rw [hlog, ← (summable_uncurry_tailTerm m).tsum_comm]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun r ↦ tailTerm_eq_inv_pow m r k

/-- Logarithm identity $\log P_m = -T_m$ expressing the logarithm of the regularised Wallis product
as a negative zeta-function tail. -/
theorem log_wallisProd_eq_neg_zetaTail (m : ℕ) :
    Real.log (wallisProd m) = -zetaTail m := by
  rw [log_wallisProd_eq_neg_tsum_tsum, zetaTail_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hs : 2 ≤ 2 * (wallisCutoff m + k + 1) - m := by
    rw [wallisCutoff_def]
    omega
  rw [(hasSum_inv_nat_pow_add_two hs).tsum_eq, two_mul_wallisCutoff_sub_cast]
  ring

/-- Exponential representation $P_m = \exp(-T_m)$ of the regularised Wallis product in terms of its
zeta tail. -/
theorem wallisProd_eq_exp_neg_zetaTail (m : ℕ) :
    wallisProd m = Real.exp (-zetaTail m) := by
  rw [← log_wallisProd_eq_neg_zetaTail, Real.exp_log (wallisProd_pos m)]

/-- Even-branch zeta tail formula
$T_{2a} = \sum_{k=0}^{\infty} \frac{\mathrm{Re}\,\zeta(2(k+1)) - 1}{k + 1 + a}$. -/
theorem zetaTail_two_mul (a : ℕ) :
    zetaTail (2 * a) =
      ∑' k : ℕ, ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) / ((k + 1 + a : ℕ) : ℝ) := by
  rw [zetaTail_def]
  refine tsum_congr fun k ↦ ?_
  rw [wallisCutoff_two_mul]
  have h1 : (2 : ℂ) * ((a + k + 1 : ℕ) : ℂ) - ((2 * a : ℕ) : ℂ) = 2 * ((k + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  have h2 : a + k + 1 = k + 1 + a := by omega
  rw [h1, h2]

/-- Even-branch logarithmic product formula
$\log P_{2a} = -\sum_{k=0}^{\infty} \frac{\mathrm{Re}\,\zeta(2(k+1)) - 1}{k + 1 + a}$. -/
theorem log_wallisProd_two_mul_eq_tsum (a : ℕ) :
    Real.log (wallisProd (2 * a)) =
      -∑' k : ℕ, ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) / ((k + 1 + a : ℕ) : ℝ) := by
  rw [log_wallisProd_eq_neg_zetaTail, zetaTail_two_mul]

/-- Odd-branch zeta tail formula
$T_{2a + 1} = \sum_{k=0}^{\infty} \frac{\mathrm{Re}\,\zeta(2(k+1) + 1) - 1}{k + 1 + a + 1}$. -/
theorem zetaTail_two_mul_add_one (a : ℕ) :
    zetaTail (2 * a + 1) =
      ∑' k : ℕ, ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ) + 1)).re - 1) /
        ((k + 1 + a + 1 : ℕ) : ℝ) := by
  rw [zetaTail_def]
  refine tsum_congr fun k ↦ ?_
  rw [wallisCutoff_two_mul_add_one]
  have h1 : (2 : ℂ) * ((a + 1 + k + 1 : ℕ) : ℂ) - ((2 * a + 1 : ℕ) : ℂ) =
      2 * ((k + 1 : ℕ) : ℂ) + 1 := by
    push_cast
    ring
  have h2 : a + 1 + k + 1 = k + 1 + a + 1 := by omega
  rw [h1, h2]

/-- Odd-branch logarithmic product formula
$\log P_{2a + 1} = -\sum_{k=0}^{\infty} \frac{\mathrm{Re}\,\zeta(2(k+1) + 1) - 1}{k + 1 + a + 1}$.
-/
theorem log_wallisProd_two_mul_add_one_eq_tsum (a : ℕ) :
    Real.log (wallisProd (2 * a + 1)) =
      -∑' k : ℕ, ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ) + 1)).re - 1) /
        ((k + 1 + a + 1 : ℕ) : ℝ) := by
  rw [log_wallisProd_eq_neg_zetaTail, zetaTail_two_mul_add_one]

end Papers.arxiv_2606_23973
