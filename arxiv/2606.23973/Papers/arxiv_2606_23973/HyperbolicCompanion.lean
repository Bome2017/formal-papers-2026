module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Holcombe, "A Regularised Wallis
   Hierarchy", arXiv:2606.23973, https://arxiv.org/abs/2606.23973. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.ArakawaKaneko
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2606_23973.ZetaTails

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2606_23973.EvenBranch

/-!
# Hyperbolic Companion and Two-Parameter Regularised Wallis Hierarchy

This module formalizes the two-parameter regularised Wallis hierarchy $P_m(A, B)$ and its
hyperbolic companion $P_m^+ = P_m(0, 1)$ from S. R. Holcombe, *A Regularised Wallis Hierarchy*
(`arXiv:2606.23973`), under standard Lean axioms.

Accompanying the reciprocal Wallis factor $1 - n^{-2}$ by its hyperbolic counterpart $1 + n^{-2}$
with real exponents $A, B \in \mathbb{R}$ and polynomial weight $n^m$, the divergent terms of
$n^m (A \log(1 - n^{-2}) + B \log(1 + n^{-2}))$ over $n \ge 2$ are removed by the same minimal
cutoff $J_m = \lfloor (m + 1)/2 \rfloor$. Absolute convergence of the remaining logarithmic double
series yields the zeta-tail representation
$$
\log P_m(A, B) = -\sum_{j = J_m + 1}^{\infty} \frac{A + (-1)^j B}{j} (\zeta(2j - m) - 1),
$$
from which $\log P_m(A, B) = A \log P_m + B \log P_m^+$ and $P_m(A, B) = P_m^A (P_m^+)^B$. For even
weights $m = 2a$ ($a \ge 1$), converting the alternating even-zeta tail into a hyperbolic-cotangent
integral on $(0, 1)$, integrating by parts via $\log(\sinh(\pi t) / (1 + t^2))$, and expanding
$\log(1 - e^{-2\pi t})$ into incomplete Gamma moments evaluates $\log P_{2a}^+$ and $P_{2a}(A, B)$
explicitly in terms of $\zeta(2a + 1)$ and polylogarithm values $\mathrm{Li}_k(e^{-2\pi})$.

## Main declarations

* `Papers.arxiv_2606_23973.wallisTwoParamFactor`,
  `Papers.arxiv_2606_23973.wallisTwoParamProd`,
  `Papers.arxiv_2606_23973.wallisTwoParamFactor_one_zero`,
  `Papers.arxiv_2606_23973.wallisTwoParamProd_one_zero`: two-parameter regularised factors and
  infinite products $P_m(A, B)$, recovering $P_m = P_m(1, 0)$.
* `Papers.arxiv_2606_23973.hasSum_two_param_log`,
  `Papers.arxiv_2606_23973.pow_mul_two_param_log_inv_sq`,
  `Papers.arxiv_2606_23973.multipliable_wallisTwoParamFactor`,
  `Papers.arxiv_2606_23973.log_wallisTwoParamProd_eq_zeta_tail`: two-parameter logarithmic power
  series, unconditional multipliability, and the zeta-tail formula for $\log P_m(A, B)$.
* `Papers.arxiv_2606_23973.wallisHypFactor`,
  `Papers.arxiv_2606_23973.wallisHypProd`,
  `Papers.arxiv_2606_23973.log_wallisHypProd_eq_zeta_tail`,
  `Papers.arxiv_2606_23973.log_wallisTwoParamProd`,
  `Papers.arxiv_2606_23973.wallisTwoParamProd_eq_rpow_mul_rpow`: hyperbolic companion
  $P_m^+ = P_m(0, 1)$, its alternating zeta tail, and logarithmic linearity
  $\log P_m(A, B) = A \log P_m + B \log P_m^+$.
* `Papers.arxiv_2606_23973.log_wallisHypProd_two_mul`,
  `Papers.arxiv_2606_23973.wallisTwoParamProd_two_mul`: closed-form evaluations of
  $\log P_{2a}^+$ and $P_{2a}(A, B)$ ($a \ge 1$) in terms of $\zeta(2a + 1)$ and
  $\mathrm{Li}_{2a + 1 - s}(e^{-2\pi})$.

## Source correspondence

* Section 4 (*Hyperbolic companion*, lines 460–669 of `regularised_wallis_hierarchy.tex`):
  - Lines 477–504 (definition of $P_m(A, B)$ and $P_m = P_m(1, 0)$): `wallisTwoParamFactor`,
    `wallisTwoParamFactor_def`, `wallisTwoParamFactor_pos`, `wallisTwoParamFactor_one_zero`,
    `wallisTwoParamProd`, `wallisTwoParamProd_def`, `wallisTwoParamProd_one_zero`.
  - Lines 505–537 (two-parameter logarithmic expansion and zeta-tail identity):
    `hasSum_two_param_log`, `two_param_log_eq_neg_tsum`, `pow_mul_two_param_log_inv_sq`,
    `multipliable_wallisTwoParamFactor`, `hasProd_wallisTwoParamFactor`,
    `wallisTwoParamProd_pos`, `log_wallisTwoParamProd_eq_zeta_tail`.
  - Lines 538–570 (hyperbolic companion $P_m^+ = P_m(0, 1)$ and factorization
    $P_m(A, B) = P_m^A (P_m^+)^B$): `wallisHypFactor`, `wallisHypFactor_def`,
    `wallisTwoParamFactor_zero_one`, `wallisHypProd`, `wallisHypProd_def`,
    `wallisHypProd_eq_tprod`, `multipliable_wallisHypFactor`, `hasProd_wallisHypFactor`,
    `wallisHypProd_pos`, `log_wallisHypProd_eq_zeta_tail`, `log_wallisTwoParamProd`,
    `wallisTwoParamProd_eq_rpow_mul_rpow`, `log_wallisTwoParamProd_two_mul`.
  - Lines 588–669 (polylogarithm closed forms for $\log P_{2a}^+$ and $P_{2a}(A, B)$):
    `log_wallisHypProd_two_mul`, `wallisTwoParamProd_two_mul`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2606_23973

/-! ### Part 1: Two-parameter regularised Wallis factors and products -/

private lemma sum_Icc_one_eq_sum_range_local (f : ℕ → ℝ) (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, f j = ∑ k ∈ Finset.range J, f (k + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega) f, ih, Finset.sum_range_succ]

private lemma one_sub_inv_sq_pos_local {n : ℕ} (hn : 2 ≤ n) : 0 < 1 - 1 / (n : ℝ) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : 1 / (n : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  linarith

private lemma one_add_inv_sq_pos_local (n : ℕ) : 0 < 1 + 1 / (n : ℝ) ^ 2 := by
  positivity

/-- Individual two-parameter regularised Wallis factor
$\exp\!\left(\sum_{j=1}^{J_m} \frac{A + (-1)^j B}{j} n^{m - 2j}\right)
\left[(1 - n^{-2})^A (1 + n^{-2})^B\right]^{n^m}$. -/
noncomputable def wallisTwoParamFactor (m n : ℕ) (A B : ℝ) : ℝ :=
  Real.exp
    (∑ j ∈ Finset.Icc 1 (wallisCutoff m),
      ((A + (-1 : ℝ) ^ j * B) / (j : ℝ)) * ((n : ℝ) ^ ((m : ℤ) - 2 * (j : ℤ)))) *
    (((1 - 1 / (n : ℝ) ^ 2) ^ A * (1 + 1 / (n : ℝ) ^ 2) ^ B) ^ (n ^ m))

/-- Definitional unfolding of `wallisTwoParamFactor`. -/
lemma wallisTwoParamFactor_def (m n : ℕ) (A B : ℝ) :
    wallisTwoParamFactor m n A B =
      Real.exp
        (∑ j ∈ Finset.Icc 1 (wallisCutoff m),
          ((A + (-1 : ℝ) ^ j * B) / (j : ℝ)) * ((n : ℝ) ^ ((m : ℤ) - 2 * (j : ℤ)))) *
        (((1 - 1 / (n : ℝ) ^ 2) ^ A * (1 + 1 / (n : ℝ) ^ 2) ^ B) ^ (n ^ m)) := by
  rfl

/-- Every two-parameter regularised Wallis factor with $n \ge 2$ is strictly positive. -/
lemma wallisTwoParamFactor_pos (m : ℕ) {n : ℕ} (hn : 2 ≤ n) (A B : ℝ) :
    0 < wallisTwoParamFactor m n A B := by
  rw [wallisTwoParamFactor_def]
  refine mul_pos (Real.exp_pos _) (pow_pos ?_ _)
  exact mul_pos (Real.rpow_pos_of_pos (one_sub_inv_sq_pos_local hn) A)
    (Real.rpow_pos_of_pos (one_add_inv_sq_pos_local n) B)

/-- At $(A, B) = (1, 0)$, `wallisTwoParamFactor` reduces to `wallisFactor`. -/
@[simp, grind =]
lemma wallisTwoParamFactor_one_zero (m n : ℕ) :
    wallisTwoParamFactor m n 1 0 = wallisFactor m n := by
  rw [wallisTwoParamFactor_def, wallisFactor_def, Real.rpow_one, Real.rpow_zero, mul_one]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Infinite two-parameter regularised Wallis product
$P_m(A, B) = \prod_{k=0}^{\infty} \mathrm{wallisTwoParamFactor}(m, k + 2, A, B)$. -/
noncomputable def wallisTwoParamProd (m : ℕ) (A B : ℝ) : ℝ :=
  ∏' k : ℕ, wallisTwoParamFactor m (k + 2) A B

/-- Definitional unfolding of `wallisTwoParamProd`. -/
lemma wallisTwoParamProd_def (m : ℕ) (A B : ℝ) :
    wallisTwoParamProd m A B = ∏' k : ℕ, wallisTwoParamFactor m (k + 2) A B := by
  rfl

/-- At $(A, B) = (1, 0)$, the two-parameter product $P_m(1, 0)$ recovers the regularised Wallis
product $P_m$. -/
@[simp, grind =]
theorem wallisTwoParamProd_one_zero (m : ℕ) :
    wallisTwoParamProd m 1 0 = wallisProd m := by
  simp only [wallisTwoParamProd_def, wallisProd_def, wallisTwoParamFactor_one_zero]

/-! ### Part 2: Logarithmic power series and two-parameter zeta-tail representation -/

/-- Two-parameter Mercator series
$\sum_{k=0}^{\infty} \frac{A + (-1)^{k+1} B}{k + 1} u^{k+1} = -(A \log(1 - u) + B \log(1 + u))$
for $|u| < 1$. -/
theorem hasSum_two_param_log {u : ℝ} (hu : |u| < 1) (A B : ℝ) :
    HasSum (fun k : ℕ ↦ ((A + (-1 : ℝ) ^ (k + 1) * B) / ((k + 1 : ℕ) : ℝ)) * u ^ (k + 1))
      (-(A * Real.log (1 - u) + B * Real.log (1 + u))) := by
  have hu_neg : |-u| < 1 := by simpa only [abs_neg] using hu
  have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one hu).mul_left A
  have h2 := (Real.hasSum_pow_div_log_of_abs_lt_one hu_neg).mul_left B
  have hsum := h1.add h2
  have hrhs : A * -Real.log (1 - u) + B * -Real.log (1 - -u) =
      -(A * Real.log (1 - u) + B * Real.log (1 + u)) := by
    rw [sub_neg_eq_add]
    ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hneg_pow : (-u) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * u ^ (k + 1) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hneg_pow]
  push_cast
  ring

/-- Infinite-sum identity
$A \log(1 - u) + B \log(1 + u) = -\sum_{k=0}^{\infty} \frac{A + (-1)^{k+1} B}{k + 1} u^{k+1}$
for $|u| < 1$. -/
theorem two_param_log_eq_neg_tsum {u : ℝ} (hu : |u| < 1) (A B : ℝ) :
    A * Real.log (1 - u) + B * Real.log (1 + u) =
      -∑' k : ℕ, ((A + (-1 : ℝ) ^ (k + 1) * B) / ((k + 1 : ℕ) : ℝ)) * u ^ (k + 1) := by
  linarith [(hasSum_two_param_log hu A B).tsum_eq]

/-- Weighted two-parameter logarithmic expansion at $u = n^{-2}$ for $n \ge 2$:
$n^m (A \log(1 - n^{-2}) + B \log(1 + n^{-2})) =
-\sum_{k=0}^{\infty} \frac{A + (-1)^{k+1} B}{k + 1} n^{m - 2(k+1)}$. -/
theorem pow_mul_two_param_log_inv_sq (m : ℕ) {n : ℕ} (hn : 2 ≤ n) (A B : ℝ) :
    (n : ℝ) ^ m * (A * Real.log (1 - 1 / (n : ℝ) ^ 2) + B * Real.log (1 + 1 / (n : ℝ) ^ 2)) =
      -∑' k : ℕ, ((A + (-1 : ℝ) ^ (k + 1) * B) / ((k + 1 : ℕ) : ℝ)) *
        ((n : ℝ) ^ ((m : ℤ) - 2 * ((k + 1 : ℕ) : ℤ))) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have habs : |1 / (n : ℝ) ^ 2| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
    nlinarith
  rw [two_param_log_eq_neg_tsum habs A B, mul_neg, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (2 : ℤ) * ((k + 1 : ℕ) : ℤ) = ((2 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
  have hz : (n : ℝ) ^ ((m : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) =
      (n : ℝ) ^ m * (1 / (n : ℝ) ^ 2) ^ (k + 1) := by
    rw [zpow_sub₀ hn0, zpow_natCast, h2, zpow_natCast, one_div_pow, ← pow_mul, div_eq_mul_inv,
      one_div]
  rw [hz]
  ring

private lemma log_wallisTwoParamFactor (m : ℕ) {n : ℕ} (hn : 2 ≤ n) (A B : ℝ) :
    Real.log (wallisTwoParamFactor m n A B) =
      -∑' k : ℕ,
        ((A + (-1 : ℝ) ^ (wallisCutoff m + k + 1) * B) / ((wallisCutoff m + k + 1 : ℕ) : ℝ)) *
          ((n : ℝ) ^ ((m : ℤ) - 2 * ((wallisCutoff m + k + 1 : ℕ) : ℤ))) := by
  have hm_pos : 0 < 1 - 1 / (n : ℝ) ^ 2 := one_sub_inv_sq_pos_local hn
  have hp_pos : 0 < 1 + 1 / (n : ℝ) ^ 2 := one_add_inv_sq_pos_local n
  have hrA : 0 < (1 - 1 / (n : ℝ) ^ 2) ^ A := Real.rpow_pos_of_pos hm_pos A
  have hrB : 0 < (1 + 1 / (n : ℝ) ^ 2) ^ B := Real.rpow_pos_of_pos hp_pos B
  have hpow_pos : 0 < ((1 - 1 / (n : ℝ) ^ 2) ^ A * (1 + 1 / (n : ℝ) ^ 2) ^ B) ^ (n ^ m) :=
    pow_pos (mul_pos hrA hrB) _
  rw [wallisTwoParamFactor_def, Real.log_mul (Real.exp_ne_zero _) hpow_pos.ne', Real.log_exp,
    Real.log_pow, Nat.cast_pow, Real.log_mul hrA.ne' hrB.ne', Real.log_rpow hm_pos,
    Real.log_rpow hp_pos, pow_mul_two_param_log_inv_sq m hn A B]
  let g : ℕ → ℝ := fun k ↦
    ((A + (-1 : ℝ) ^ (k + 1) * B) / ((k + 1 : ℕ) : ℝ)) *
      ((n : ℝ) ^ ((m : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)))
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have habs : |1 / (n : ℝ) ^ 2| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
    nlinarith
  have hg_eq : ∀ k : ℕ, g k = (n : ℝ) ^ m *
      (((A + (-1 : ℝ) ^ (k + 1) * B) / ((k + 1 : ℕ) : ℝ)) * (1 / (n : ℝ) ^ 2) ^ (k + 1)) :=
    fun k ↦ by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : (2 : ℤ) * ((k + 1 : ℕ) : ℤ) = ((2 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
      change ((A + (-1 : ℝ) ^ (k + 1) * B) / ((k + 1 : ℕ) : ℝ)) *
        ((n : ℝ) ^ ((m : ℤ) - 2 * ((k + 1 : ℕ) : ℤ))) = _
      rw [zpow_sub₀ hn0, zpow_natCast, h2, zpow_natCast, one_div_pow, ← pow_mul, div_eq_mul_inv,
        one_div]
      ring
  have hg_sum : Summable g :=
    ((hasSum_two_param_log habs A B).summable.mul_left ((n : ℝ) ^ m)).congr
      fun k ↦ (hg_eq k).symm
  have hhead :
      (∑ j ∈ Finset.Icc 1 (wallisCutoff m),
        ((A + (-1 : ℝ) ^ j * B) / (j : ℝ)) * ((n : ℝ) ^ ((m : ℤ) - 2 * (j : ℤ)))) =
        ∑ k ∈ Finset.range (wallisCutoff m), g k := by
    simpa [g] using sum_Icc_one_eq_sum_range_local
      (fun j ↦ ((A + (-1 : ℝ) ^ j * B) / (j : ℝ)) * ((n : ℝ) ^ ((m : ℤ) - 2 * (j : ℤ))))
      (wallisCutoff m)
  rw [hhead, ← hg_sum.sum_add_tsum_nat_add (wallisCutoff m)]
  have hshift : (∑' k : ℕ, g (k + wallisCutoff m)) =
      ∑' k : ℕ,
        ((A + (-1 : ℝ) ^ (wallisCutoff m + k + 1) * B) / ((wallisCutoff m + k + 1 : ℕ) : ℝ)) *
          ((n : ℝ) ^ ((m : ℤ) - 2 * ((wallisCutoff m + k + 1 : ℕ) : ℤ))) :=
    tsum_congr fun k ↦ by
      change ((A + (-1 : ℝ) ^ (k + wallisCutoff m + 1) * B) /
          ((k + wallisCutoff m + 1 : ℕ) : ℝ)) *
        ((n : ℝ) ^ ((m : ℤ) - 2 * ((k + wallisCutoff m + 1 : ℕ) : ℤ))) = _
      rw [Nat.add_comm k (wallisCutoff m)]
  linarith

private noncomputable def twoParamTailTerm (m : ℕ) (A B : ℝ) (r k : ℕ) : ℝ :=
  ((A + (-1 : ℝ) ^ (wallisCutoff m + k + 1) * B) / ((wallisCutoff m + k + 1 : ℕ) : ℝ)) *
    (((r + 2 : ℕ) : ℝ) ^ ((m : ℤ) - 2 * ((wallisCutoff m + k + 1 : ℕ) : ℤ)))

private lemma zpow_tail_eq_inv_pow (m r k : ℕ) :
    (((r + 2 : ℕ) : ℝ) ^ ((m : ℤ) - 2 * ((wallisCutoff m + k + 1 : ℕ) : ℤ))) =
      1 / (((r + 2 : ℕ) : ℝ) ^ (2 * (wallisCutoff m + k + 1) - m)) := by
  have hexp : (m : ℤ) - 2 * ((wallisCutoff m + k + 1 : ℕ) : ℤ) =
      -((2 * (wallisCutoff m + k + 1) - m : ℕ) : ℤ) := by
    rw [wallisCutoff_def]
    omega
  rw [hexp, zpow_neg, zpow_natCast, one_div]

private lemma two_mul_wallisCutoff_sub_cast_local (m k : ℕ) :
    2 * ((wallisCutoff m + k + 1 : ℕ) : ℂ) - (m : ℂ) =
      ((2 * (wallisCutoff m + k + 1) - m : ℕ) : ℂ) := by
  have hm : m ≤ 2 * (wallisCutoff m + k + 1) := by
    rw [wallisCutoff_def]
    omega
  rw [Nat.cast_sub hm]
  push_cast
  ring

private lemma summable_uncurry_twoParamTailTerm (m : ℕ) (A B : ℝ) :
    Summable (Function.uncurry (twoParamTailTerm m A B)) := by
  let g : ℕ × ℕ → ℝ := fun p ↦
    (1 / ((wallisCutoff m + p.1 + 1 : ℕ) : ℝ)) *
      (1 / (((p.2 + 2 : ℕ) : ℝ) ^ (2 * (wallisCutoff m + p.1 + 1) - m)))
  have hg_nn : 0 ≤ g := fun ⟨k, r⟩ ↦ by dsimp [g]; positivity
  have hg_row : ∀ k : ℕ, HasSum (fun r : ℕ ↦ g (k, r))
      (((riemannZeta (2 * ((wallisCutoff m + k + 1 : ℕ) : ℂ) - (m : ℂ))).re - 1) /
        ((wallisCutoff m + k + 1 : ℕ) : ℝ)) := fun k ↦ by
    have hs : 2 ≤ 2 * (wallisCutoff m + k + 1) - m := by
      rw [wallisCutoff_def]
      omega
    have hz := (hasSum_inv_nat_pow_add_two hs).mul_left (1 / ((wallisCutoff m + k + 1 : ℕ) : ℝ))
    rw [← two_mul_wallisCutoff_sub_cast_local, one_div_mul_eq_div] at hz
    exact hz
  have hg_sum : Summable g := (summable_prod_of_nonneg hg_nn).mpr
    ⟨fun k ↦ (hg_row k).summable,
      (summable_zetaTail_term m).congr fun k ↦ (hg_row k).tsum_eq.symm⟩
  have hg_swap : Summable (fun p : ℕ × ℕ ↦ (|A| + |B|) * g (p.2, p.1)) :=
    ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hg_sum).mul_left (|A| + |B|)
  refine Summable.of_norm_bounded hg_swap fun ⟨r, k⟩ ↦ ?_
  dsimp only [Function.uncurry, twoParamTailTerm, g]
  rw [zpow_tail_eq_inv_pow, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < ((wallisCutoff m + k + 1 : ℕ) : ℝ)),
    abs_of_pos (by positivity :
      (0 : ℝ) < 1 / (((r + 2 : ℕ) : ℝ) ^ (2 * (wallisCutoff m + k + 1) - m)))]
  have hnum : |A + (-1 : ℝ) ^ (wallisCutoff m + k + 1) * B| ≤ |A| + |B| := by
    refine (abs_add_le A ((-1 : ℝ) ^ (wallisCutoff m + k + 1) * B)).trans ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc
    |A + (-1 : ℝ) ^ (wallisCutoff m + k + 1) * B| / ((wallisCutoff m + k + 1 : ℕ) : ℝ) *
        (1 / ((r + 2 : ℕ) : ℝ) ^ (2 * (wallisCutoff m + k + 1) - m))
      ≤ (|A| + |B|) / ((wallisCutoff m + k + 1 : ℕ) : ℝ) *
          (1 / ((r + 2 : ℕ) : ℝ) ^ (2 * (wallisCutoff m + k + 1) - m)) := by gcongr
    _ = (|A| + |B|) * (1 / ((wallisCutoff m + k + 1 : ℕ) : ℝ) *
          (1 / ((r + 2 : ℕ) : ℝ) ^ (2 * (wallisCutoff m + k + 1) - m))) := by ring

private lemma summable_log_wallisTwoParamFactor (m : ℕ) (A B : ℝ) :
    Summable (fun r : ℕ ↦ Real.log (wallisTwoParamFactor m (r + 2) A B)) := by
  have hrow : Summable (fun r : ℕ ↦ ∑' k : ℕ, twoParamTailTerm m A B r k) :=
    (summable_uncurry_twoParamTailTerm m A B).prod
  exact hrow.neg.congr fun r ↦ (log_wallisTwoParamFactor m (by omega : 2 ≤ r + 2) A B).symm

/-- Unconditional multipliability of the two-parameter regularised Wallis factors over
$n = k + 2 \ge 2$. -/
theorem multipliable_wallisTwoParamFactor (m : ℕ) (A B : ℝ) :
    Multipliable (fun k : ℕ ↦ wallisTwoParamFactor m (k + 2) A B) :=
  Real.multipliable_of_summable_log (fun k ↦ wallisTwoParamFactor_pos m (by omega) A B)
    (summable_log_wallisTwoParamFactor m A B)

/-- The two-parameter regularised Wallis factors have infinite product `wallisTwoParamProd m A B`.
-/
theorem hasProd_wallisTwoParamFactor (m : ℕ) (A B : ℝ) :
    HasProd (fun k : ℕ ↦ wallisTwoParamFactor m (k + 2) A B) (wallisTwoParamProd m A B) :=
  wallisTwoParamProd_def m A B ▸ (multipliable_wallisTwoParamFactor m A B).hasProd

/-- Every two-parameter regularised Wallis product $P_m(A, B)$ is strictly positive. -/
theorem wallisTwoParamProd_pos (m : ℕ) (A B : ℝ) :
    0 < wallisTwoParamProd m A B := by
  rw [wallisTwoParamProd_def,
    ← Real.rexp_tsum_eq_tprod (fun k ↦ wallisTwoParamFactor_pos m (by omega) A B)
      (summable_log_wallisTwoParamFactor m A B)]
  exact Real.exp_pos _

/-- Zeta-tail representation
$\log P_m(A, B) = -\sum_{j = J_m + 1}^{\infty} \frac{A + (-1)^j B}{j}
(\mathrm{Re}\,\zeta(2j - m) - 1)$. -/
theorem log_wallisTwoParamProd_eq_zeta_tail (m : ℕ) (A B : ℝ) :
    Real.log (wallisTwoParamProd m A B) =
      -∑' k : ℕ,
        ((A + (-1 : ℝ) ^ (wallisCutoff m + k + 1) * B) / ((wallisCutoff m + k + 1 : ℕ) : ℝ)) *
          ((riemannZeta (2 * ((wallisCutoff m + k + 1 : ℕ) : ℂ) - (m : ℂ))).re - 1) := by
  have hexp := Real.rexp_tsum_eq_tprod
    (fun r ↦ wallisTwoParamFactor_pos m (by omega : 2 ≤ r + 2) A B)
    (summable_log_wallisTwoParamFactor m A B)
  rw [wallisTwoParamProd_def, ← hexp, Real.log_exp]
  have hlog : (∑' r : ℕ, Real.log (wallisTwoParamFactor m (r + 2) A B)) =
      -∑' r : ℕ, ∑' k : ℕ, twoParamTailTerm m A B r k := by
    rw [← tsum_neg]
    exact tsum_congr fun r ↦ log_wallisTwoParamFactor m (by omega : 2 ≤ r + 2) A B
  rw [hlog, ← (summable_uncurry_twoParamTailTerm m A B).tsum_comm]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hs : 2 ≤ 2 * (wallisCutoff m + k + 1) - m := by
    rw [wallisCutoff_def]
    omega
  have hpull : (∑' r : ℕ, twoParamTailTerm m A B r k) =
      ((A + (-1 : ℝ) ^ (wallisCutoff m + k + 1) * B) / ((wallisCutoff m + k + 1 : ℕ) : ℝ)) *
        ∑' r : ℕ, 1 / (((r + 2 : ℕ) : ℝ) ^ (2 * (wallisCutoff m + k + 1) - m)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun r ↦ by rw [twoParamTailTerm, zpow_tail_eq_inv_pow]
  rw [hpull, (hasSum_inv_nat_pow_add_two hs).tsum_eq, two_mul_wallisCutoff_sub_cast_local]

/-! ### Part 3: Hyperbolic companion $P_m^+ = P_m(0, 1)$ and logarithmic linearity -/

/-- Individual hyperbolic companion factor
$\exp\!\left(\sum_{j=1}^{J_m} \frac{(-1)^j}{j} n^{m - 2j}\right) (1 + n^{-2})^{n^m}$. -/
noncomputable def wallisHypFactor (m n : ℕ) : ℝ :=
  Real.exp
    (∑ j ∈ Finset.Icc 1 (wallisCutoff m),
      ((-1 : ℝ) ^ j / (j : ℝ)) * ((n : ℝ) ^ ((m : ℤ) - 2 * (j : ℤ)))) *
    (1 + 1 / (n : ℝ) ^ 2) ^ (n ^ m)

/-- Definitional unfolding of `wallisHypFactor`. -/
lemma wallisHypFactor_def (m n : ℕ) :
    wallisHypFactor m n =
      Real.exp
        (∑ j ∈ Finset.Icc 1 (wallisCutoff m),
          ((-1 : ℝ) ^ j / (j : ℝ)) * ((n : ℝ) ^ ((m : ℤ) - 2 * (j : ℤ)))) *
        (1 + 1 / (n : ℝ) ^ 2) ^ (n ^ m) := by
  rfl

/-- At $(A, B) = (0, 1)$, `wallisTwoParamFactor` reduces to `wallisHypFactor`. -/
@[simp, grind =]
lemma wallisTwoParamFactor_zero_one (m n : ℕ) :
    wallisTwoParamFactor m n 0 1 = wallisHypFactor m n := by
  rw [wallisTwoParamFactor_def, wallisHypFactor_def, Real.rpow_zero, Real.rpow_one, one_mul]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Hyperbolic companion product $P_m^+ = P_m(0, 1)$. -/
noncomputable def wallisHypProd (m : ℕ) : ℝ :=
  wallisTwoParamProd m 0 1

/-- Definitional unfolding of `wallisHypProd`. -/
lemma wallisHypProd_def (m : ℕ) :
    wallisHypProd m = wallisTwoParamProd m 0 1 := by
  rfl

/-- Infinite-product representation $P_m^+ = \prod_{k=0}^{\infty} \mathrm{wallisHypFactor}(m, k+2)$
of the hyperbolic companion. -/
theorem wallisHypProd_eq_tprod (m : ℕ) :
    wallisHypProd m = ∏' k : ℕ, wallisHypFactor m (k + 2) := by
  simp only [wallisHypProd_def, wallisTwoParamProd_def, wallisTwoParamFactor_zero_one]

/-- Unconditional multipliability of the hyperbolic companion factors over $n = k + 2 \ge 2$. -/
theorem multipliable_wallisHypFactor (m : ℕ) :
    Multipliable (fun k : ℕ ↦ wallisHypFactor m (k + 2)) := by
  simpa only [wallisTwoParamFactor_zero_one] using multipliable_wallisTwoParamFactor m 0 1

/-- The hyperbolic companion factors have infinite product `wallisHypProd m`. -/
theorem hasProd_wallisHypFactor (m : ℕ) :
    HasProd (fun k : ℕ ↦ wallisHypFactor m (k + 2)) (wallisHypProd m) := by
  simpa only [wallisHypProd_def, wallisTwoParamFactor_zero_one] using
    hasProd_wallisTwoParamFactor m 0 1

/-- Every hyperbolic companion product $P_m^+$ is strictly positive. -/
theorem wallisHypProd_pos (m : ℕ) :
    0 < wallisHypProd m :=
  wallisTwoParamProd_pos m 0 1

/-- Alternating zeta-tail formula
$\log P_m^+ = -\sum_{j = J_m + 1}^{\infty} \frac{(-1)^j}{j} (\mathrm{Re}\,\zeta(2j - m) - 1)$. -/
theorem log_wallisHypProd_eq_zeta_tail (m : ℕ) :
    Real.log (wallisHypProd m) =
      -∑' k : ℕ,
        ((-1 : ℝ) ^ (wallisCutoff m + k + 1) / ((wallisCutoff m + k + 1 : ℕ) : ℝ)) *
          ((riemannZeta (2 * ((wallisCutoff m + k + 1 : ℕ) : ℂ) - (m : ℂ))).re - 1) := by
  rw [wallisHypProd_def, log_wallisTwoParamProd_eq_zeta_tail]
  congr 1
  refine tsum_congr fun k ↦ ?_
  ring

private lemma summable_hyp_zetaTail_term (m : ℕ) :
    Summable (fun k : ℕ ↦
      ((-1 : ℝ) ^ (wallisCutoff m + k + 1) / ((wallisCutoff m + k + 1 : ℕ) : ℝ)) *
        ((riemannZeta (2 * ((wallisCutoff m + k + 1 : ℕ) : ℂ) - (m : ℂ))).re - 1)) := by
  refine (summable_zetaTail_term m).of_norm_bounded fun k ↦ ?_
  have hs : 2 ≤ 2 * (wallisCutoff m + k + 1) - m := by
    rw [wallisCutoff_def]
    omega
  have hnn : 0 ≤ (riemannZeta (2 * ((wallisCutoff m + k + 1 : ℕ) : ℂ) - (m : ℂ))).re - 1 := by
    rw [two_mul_wallisCutoff_sub_cast_local]
    exact riemannZeta_re_sub_one_nonneg hs
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity), abs_of_nonneg hnn, one_div_mul_eq_div]

/-- Logarithmic linearity $\log P_m(A, B) = A \log P_m + B \log P_m^+$. -/
theorem log_wallisTwoParamProd (m : ℕ) (A B : ℝ) :
    Real.log (wallisTwoParamProd m A B) =
      A * Real.log (wallisProd m) + B * Real.log (wallisHypProd m) := by
  rw [log_wallisTwoParamProd_eq_zeta_tail, log_wallisProd_eq_neg_zetaTail, zetaTail_def,
    log_wallisHypProd_eq_zeta_tail]
  have hs1 := (summable_zetaTail_term m).mul_left A
  have hs2 := (summable_hyp_zetaTail_term m).mul_left B
  have hcomb : (∑' k : ℕ,
        ((A + (-1 : ℝ) ^ (wallisCutoff m + k + 1) * B) / ((wallisCutoff m + k + 1 : ℕ) : ℝ)) *
          ((riemannZeta (2 * ((wallisCutoff m + k + 1 : ℕ) : ℂ) - (m : ℂ))).re - 1)) =
      A * (∑' k : ℕ,
            ((riemannZeta (2 * ((wallisCutoff m + k + 1 : ℕ) : ℂ) - (m : ℂ))).re - 1) /
              ((wallisCutoff m + k + 1 : ℕ) : ℝ)) +
        B * ∑' k : ℕ,
          ((-1 : ℝ) ^ (wallisCutoff m + k + 1) / ((wallisCutoff m + k + 1 : ℕ) : ℝ)) *
            ((riemannZeta (2 * ((wallisCutoff m + k + 1 : ℕ) : ℂ) - (m : ℂ))).re - 1) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2]
    exact tsum_congr fun k ↦ by ring
  linarith

/-- Multiplicative factorization $P_m(A, B) = P_m^A (P_m^+)^B$. -/
theorem wallisTwoParamProd_eq_rpow_mul_rpow (m : ℕ) (A B : ℝ) :
    wallisTwoParamProd m A B = (wallisProd m) ^ A * (wallisHypProd m) ^ B := by
  rw [← Real.exp_log (wallisTwoParamProd_pos m A B), log_wallisTwoParamProd, Real.exp_add,
    Real.rpow_def_of_pos (wallisProd_pos m), Real.rpow_def_of_pos (wallisHypProd_pos m)]
  ring_nf

/-- Even-branch logarithmic decomposition $\log P_{2a}(A, B) = A \log P_{2a} + B \log P_{2a}^+$. -/
theorem log_wallisTwoParamProd_two_mul (a : ℕ) (A B : ℝ) :
    Real.log (wallisTwoParamProd (2 * a) A B) =
      A * Real.log (wallisProd (2 * a)) + B * Real.log (wallisHypProd (2 * a)) :=
  log_wallisTwoParamProd (2 * a) A B

/-! ### Part 4: Closed-form evaluation of $\log P_{2a}^+$ and $P_{2a}(A, B)$ -/

private lemma hasSum_one_div_nat_add_one_pow_local {s : ℕ} (hs : 2 ≤ s) :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ s) (riemannZeta (s : ℂ)).re := by
  let g : ℕ → ℝ := fun n ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ s
  have htail : HasSum (fun r : ℕ ↦ g (r + 1))
      ((riemannZeta (s : ℂ)).re - ∑ i ∈ Finset.range 1, g i) := by
    have h := (hasSum_inv_nat_pow_add_two hs).congr_fun fun r ↦ by dsimp [g]
    have h0 : ∑ i ∈ Finset.range 1, g i = 1 := by simp [g]
    rwa [h0]
  exact (hasSum_nat_add_iff' 1).mp htail

private lemma sinh_pos_of_pos_local {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x :=
  Real.sinh_pos_iff.mpr hx

private lemma log_wallisHypProd_two_mul_eq_alt_tsum (a : ℕ) :
    Real.log (wallisHypProd (2 * a)) =
      -(-1 : ℝ) ^ a *
        ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) *
          ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) / ((k + 1 + a : ℕ) : ℝ) := by
  rw [log_wallisHypProd_eq_zeta_tail, neg_mul, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [wallisCutoff_two_mul]
  have h1 : (2 : ℂ) * ((a + k + 1 : ℕ) : ℂ) - ((2 * a : ℕ) : ℂ) = 2 * ((k + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  have h2 : a + k + 1 = a + (k + 1) := by omega
  have h3 : ((a + (k + 1) : ℕ) : ℝ) = ((k + 1 + a : ℕ) : ℝ) := by
    exact_mod_cast (by omega : a + (k + 1) = k + 1 + a)
  rw [h1, h2, pow_add, h3]
  ring

private lemma mul_I_mem_integerComplement {t : ℝ} (ht0 : t ≠ 0) :
    (t : ℂ) * Complex.I ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have him := congr_arg Complex.im hn
  simp only [Complex.intCast_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at him
  exact ht0 him.symm

private lemma hasSum_coth_partial_fractions_real {t : ℝ} (ht0 : 0 < t) :
    HasSum (fun n : ℕ ↦ -(t ^ 2 / (((n : ℝ) + 1) ^ 2 + t ^ 2)))
      ((1 - Real.pi * t * (Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t))) / 2) := by
  let z : ℂ := (t : ℂ) * Complex.I
  have hz : z ∈ Complex.integerComplement := mul_I_mem_integerComplement ht0.ne'
  have hcot_sum : HasSum
      (fun n : ℕ ↦ (1 : ℂ) / (z - ((n : ℂ) + 1)) + 1 / (z + ((n : ℂ) + 1)))
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - 1 / z) := by
    rw [cot_series_rep' hz]
    exact (summable_cotTerm hz).hasSum
  have him := Complex.imCLM.hasSum hcot_sum
  have hsinh_pos : 0 < Real.sinh (Real.pi * t) :=
    sinh_pos_of_pos_local (mul_pos Real.pi_pos ht0)
  have hcot_iz : Complex.cot ((Real.pi : ℂ) * z) =
      -((Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    have harg : (Real.pi : ℂ) * z = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      dsimp [z]
      push_cast
      ring
    have hsin_ne : (Real.sinh (Real.pi * t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsinh_pos.ne'
    have hcs : ((Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t) : ℝ) : ℂ) *
        (Real.sinh (Real.pi * t) : ℂ) = (Real.cosh (Real.pi * t) : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hsinh_pos.ne']
    rw [harg, Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
      div_eq_iff (mul_ne_zero hsin_ne Complex.I_ne_zero)]
    calc
      (Real.cosh (Real.pi * t) : ℂ)
        = -(((Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t) : ℝ) : ℂ) *
            (Real.sinh (Real.pi * t) : ℂ)) * Complex.I ^ 2 := by
          rw [hcs, Complex.I_sq]
          ring
      _ = -((Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t) : ℝ) : ℂ) * Complex.I *
            ((Real.sinh (Real.pi * t) : ℂ) * Complex.I) := by ring
  have hinv_z : (1 : ℂ) / z = -((1 / t : ℝ) : ℂ) * Complex.I := by
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    dsimp only [z]
    rw [div_eq_iff (mul_ne_zero htC Complex.I_ne_zero)]
    calc
      (1 : ℂ) = -(((1 / t : ℝ) : ℂ) * (t : ℂ)) * Complex.I ^ 2 := by
        rw [← Complex.ofReal_mul, one_div_mul_cancel ht0.ne', Complex.ofReal_one, Complex.I_sq]
        ring
      _ = -((1 / t : ℝ) : ℂ) * Complex.I * ((t : ℂ) * Complex.I) := by ring
  have hrhs_im : Complex.imCLM ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - 1 / z) =
      1 / t - Real.pi * (Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t)) := by
    have hc : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - 1 / z =
        ((1 / t - Real.pi * (Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t)) : ℝ) : ℂ) *
          Complex.I := by
      rw [hcot_iz, hinv_z]
      push_cast
      ring
    rw [Complex.imCLM_apply, hc, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re]
    ring
  rw [hrhs_im] at him
  have hmul := him.mul_left (t / 2)
  have hval : (t / 2) * (1 / t - Real.pi * (Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t))) =
      (1 - Real.pi * t * (Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t))) / 2 := by
    field_simp [ht0.ne']
  rw [hval] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  set m : ℝ := (n : ℝ) + 1
  have hm_pos : 0 < m ^ 2 + t ^ 2 := by positivity
  have hzm_sub : z - ((n : ℂ) + 1) ≠ 0 := fun h ↦
    ht0.ne' (by simpa [z] using congr_arg Complex.im h)
  have hzm_add : z + ((n : ℂ) + 1) ≠ 0 := fun h ↦
    ht0.ne' (by simpa [z] using congr_arg Complex.im h)
  have hmC_ne : ((m ^ 2 + t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
  have hterm_c : (1 : ℂ) / (z - ((n : ℂ) + 1)) + 1 / (z + ((n : ℂ) + 1)) =
      ((-2 * t / (m ^ 2 + t ^ 2) : ℝ) : ℂ) * Complex.I := by
    have hmC : ((n : ℂ) + 1) = (m : ℂ) := by dsimp [m]; push_cast; ring
    have hden_eq : (z - (m : ℂ)) * (z + (m : ℂ)) = -((m ^ 2 + t ^ 2 : ℝ) : ℂ) := by
      dsimp [z]
      calc
        ((t : ℂ) * Complex.I - (m : ℂ)) * ((t : ℂ) * Complex.I + (m : ℂ))
          = (t : ℂ) ^ 2 * Complex.I ^ 2 - (m : ℂ) ^ 2 := by ring
        _ = -((m ^ 2 + t ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    rw [hmC] at hzm_sub hzm_add ⊢
    rw [div_add_div _ _ hzm_sub hzm_add, hden_eq, div_eq_iff (neg_ne_zero.mpr hmC_ne)]
    have hcancel : ((-2 * t / (m ^ 2 + t ^ 2) : ℝ) : ℂ) * ((m ^ 2 + t ^ 2 : ℝ) : ℂ) =
        (-2 : ℂ) * (t : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hm_pos.ne']
      push_cast
      ring
    dsimp [z]
    calc
      1 * ((t : ℂ) * Complex.I + (m : ℂ)) + ((t : ℂ) * Complex.I - (m : ℂ)) * 1
        = -(((-2 : ℂ) * (t : ℂ)) * Complex.I) := by ring
      _ = -(((((-2 * t / (m ^ 2 + t ^ 2) : ℝ) : ℂ) * ((m ^ 2 + t ^ 2 : ℝ) : ℂ)) * Complex.I)) := by
            rw [hcancel]
      _ = ((-2 * t / (m ^ 2 + t ^ 2) : ℝ) : ℂ) * Complex.I * -((m ^ 2 + t ^ 2 : ℝ) : ℂ) := by ring
  rw [Complex.imCLM_apply, hterm_c, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.ofReal_im, Complex.I_re]
  field_simp [hm_pos.ne']
  ring

private lemma tsum_alt_zeta_even_sub_one_mul_pow {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) *
        ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) * t ^ (2 * (k + 1))) =
      (1 - Real.pi * t * (Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t))) / 2 +
        t ^ 2 / (1 + t ^ 2) := by
  rcases ht with ⟨ht0, ht1⟩
  have ht2 : t ^ 2 < 1 := by nlinarith
  have htabs : |t| < 1 := by rw [abs_of_pos ht0]; exact ht1
  let F : ℕ → ℕ → ℝ := fun k n ↦ t ^ (2 * (k + 1)) / ((n + 1 : ℕ) : ℝ) ^ (2 * (k + 1))
  let G : ℕ → ℕ → ℝ := fun k n ↦ (-1 : ℝ) ^ (k + 1) * F k n
  have hF_nn : ∀ k n : ℕ, 0 ≤ F k n := fun k n ↦ by dsimp [F]; positivity
  have hF_row : ∀ k : ℕ, HasSum (fun n : ℕ ↦ F k n)
      ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re * t ^ (2 * (k + 1))) := fun k ↦ by
    have hz := hasSum_one_div_nat_add_one_pow_local (s := 2 * (k + 1)) (by omega)
    have hm := hz.mul_right (t ^ (2 * (k + 1)))
    have hcast : ((2 * (k + 1) : ℕ) : ℂ) = 2 * ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast] at hm
    exact hm.congr_fun fun n ↦ by dsimp [F]; ring
  have hF_sum : Summable (Function.uncurry F) := by
    rw [summable_prod_of_nonneg (fun ⟨k, n⟩ ↦ hF_nn k n)]
    exact ⟨fun k ↦ (hF_row k).summable,
      (hasSum_zeta_even_mul_pow ht0.ne' htabs).summable.congr fun k ↦ (hF_row k).tsum_eq.symm⟩
  have hG_sum : Summable (Function.uncurry G) := by
    refine hF_sum.of_norm_bounded fun ⟨k, n⟩ ↦ ?_
    dsimp only [Function.uncurry, G]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (hF_nn k n)]
  have hG_row : ∀ k : ℕ, HasSum (fun n : ℕ ↦ G k n)
      ((-1 : ℝ) ^ (k + 1) * (riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re * t ^ (2 * (k + 1))) :=
    fun k ↦ by
      have hm := (hF_row k).mul_left ((-1 : ℝ) ^ (k + 1))
      rwa [← mul_assoc] at hm
  have hG_col : ∀ n : ℕ, ∑' k : ℕ, G k n = -(t ^ 2 / (((n : ℝ) + 1) ^ 2 + t ^ 2)) := fun n ↦ by
    set m : ℝ := (n : ℝ) + 1
    have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hm0 : 0 < m := zero_lt_one.trans_le hm1
    have hnorm : ‖-(t ^ 2 / m ^ 2)‖ < 1 := by
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_one (by positivity)]
      nlinarith
    have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (-(t ^ 2 / m ^ 2))
    have hval : -(t ^ 2 / m ^ 2) * (1 - -(t ^ 2 / m ^ 2))⁻¹ = -(t ^ 2 / (m ^ 2 + t ^ 2)) := by
      have hsum_pos : 0 < m ^ 2 + t ^ 2 := by positivity
      have h1add : 1 - -(t ^ 2 / m ^ 2) = (m ^ 2 + t ^ 2) / m ^ 2 := by field_simp [hm0.ne']; ring
      rw [h1add, inv_div]
      field_simp [hm0.ne', hsum_pos.ne']
    rw [hval] at hg
    refine (hg.congr_fun fun k ↦ ?_).tsum_eq
    dsimp only [G, F]
    have hn1 : ((n + 1 : ℕ) : ℝ) = m := by dsimp [m]; push_cast; ring
    have hexp : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [hn1, hexp, pow_add t 2 (2 * k), pow_add m 2 (2 * k), pow_mul t 2 k, pow_mul m 2 k,
      neg_pow (t ^ 2 / m ^ 2) k, div_pow, pow_succ (-1 : ℝ) k]
    ring
  have hcomm := Summable.tsum_comm (f := G) hG_sum
  simp_rw [(fun k ↦ (hG_row k).tsum_eq), hG_col] at hcomm
  rw [(hasSum_coth_partial_fractions_real ht0).tsum_eq] at hcomm
  have hzeta_has : HasSum
      (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) *
        (riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re * t ^ (2 * (k + 1)))
      ((1 - Real.pi * t * (Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t))) / 2) := by
    have hsum1 : Summable (fun k : ℕ ↦ ∑' n : ℕ, G k n) := hG_sum.prod
    have hsum2 : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) *
        (riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re * t ^ (2 * (k + 1))) :=
      hsum1.congr fun k ↦ (hG_row k).tsum_eq
    exact hcomm ▸ hsum2.hasSum
  have hgeom : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)))
      (-(t ^ 2 / (1 + t ^ 2))) := by
    have hnorm : ‖-(t ^ 2)‖ < 1 := by
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
      exact ht2
    have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (-(t ^ 2))
    have hval : -(t ^ 2) * (1 - -(t ^ 2))⁻¹ = -(t ^ 2 / (1 + t ^ 2)) := by
      rw [sub_neg_eq_add, neg_mul, ← div_eq_mul_inv]
    rw [hval] at hg
    refine hg.congr_fun fun k ↦ ?_
    have hexp : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [hexp, pow_add t 2 (2 * k), pow_mul t 2 k, neg_eq_neg_one_mul (t ^ 2), mul_pow,
      pow_add (-1 : ℝ) k 1, pow_one]
    ring
  have hsub := hzeta_has.sub hgeom
  rw [sub_neg_eq_add] at hsub
  exact (hsub.congr_fun fun k ↦ by ring).tsum_eq

private noncomputable def hypTailTermIntegrand (a k : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) *
    t ^ (2 * (k + 1) + 2 * a - 1)

private noncomputable def hypGeneratingIntegrand (a : ℕ) (t : ℝ) : ℝ :=
  t ^ (2 * a - 1) *
    ((1 - Real.pi * t * (Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t))) / 2 +
      t ^ 2 / (1 + t ^ 2))

private lemma integral_hypTailTermIntegrand (a k : ℕ) :
    ∫ t in (0 : ℝ)..1, hypTailTermIntegrand a k t =
      (1 / 2 : ℝ) *
        ((-1 : ℝ) ^ (k + 1) * ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) /
          ((k + 1 + a : ℕ) : ℝ)) := by
  unfold hypTailTermIntegrand
  rw [intervalIntegral.integral_const_mul]
  have hpow := inv_add_eq_two_mul_integral_pow (r := k + 1) (a := a) (by omega)
  have hint : (∫ t in (0 : ℝ)..1, t ^ (2 * (k + 1) + 2 * a - 1)) =
      (1 / 2 : ℝ) * (1 / ((k + 1 + a : ℕ) : ℝ)) := by linarith
  rw [hint]
  ring

private lemma integrable_tsum_of_summable_norm_local {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ}
    (hF_int : ∀ n, Integrable (F n) μ)
    (hF_sum : Summable fun n ↦ ∫ x, ‖F n x‖ ∂μ) :
    Integrable (fun x ↦ ∑' n, F n x) μ ∧
      HasSum (fun n ↦ ∫ x, F n x ∂μ) (∫ x, (∑' n, F n x) ∂μ) := by
  refine ⟨?_, MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum⟩
  have hmeas : AEStronglyMeasurable (fun x ↦ ∑' n, F n x) μ :=
    aestronglyMeasurable_iff_aemeasurable.mpr <|
      AEMeasurable.tsum fun n ↦ (hF_int n).1.aemeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : (∫⁻ x, ‖∑' n, F n x‖ₑ ∂μ) ≤ ∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ :=
    (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans
      (lintegral_tsum fun n ↦ (hF_int n).1.eNorm).le
  refine lt_of_le_of_lt hle ?_
  have heq : ∀ n : ℕ, ∫⁻ x, ‖F n x‖ₑ ∂μ = ENNReal.ofReal (∫ x, ‖F n x‖ ∂μ) :=
    fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int n)).symm
  simp_rw [heq,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
  exact ENNReal.ofReal_lt_top

private lemma alt_zetaTail_eq_integral {a : ℕ} (ha : 1 ≤ a) :
    IntervalIntegrable (hypGeneratingIntegrand a) volume 0 1 ∧
      (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) *
          ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) / ((k + 1 + a : ℕ) : ℝ)) =
        2 * ∫ t in (0 : ℝ)..1, hypGeneratingIntegrand a t := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hcont : ∀ k : ℕ, Continuous (hypTailTermIntegrand a k) := fun k ↦ by
    unfold hypTailTermIntegrand; fun_prop
  have hF_int : ∀ k : ℕ, Integrable (hypTailTermIntegrand a k) μ := fun k ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((hcont k).intervalIntegrable 0 1)
  have hnorm_int : ∀ k : ℕ, ∫ t, ‖hypTailTermIntegrand a k t‖ ∂μ =
      (1 / 2 : ℝ) * (((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) / ((k + 1 + a : ℕ) : ℝ)) :=
    fun k ↦ by
      have hs : 2 ≤ 2 * (k + 1) := by omega
      have hcast : 2 * ((k + 1 : ℕ) : ℂ) = ((2 * (k + 1) : ℕ) : ℂ) := by push_cast; ring
      have hnn_z : 0 ≤ (riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1 := by
        rw [hcast]; exact riemannZeta_re_sub_one_nonneg hs
      have hae : (fun t : ℝ ↦ ‖hypTailTermIntegrand a k t‖) =ᵐ[μ]
          fun t : ℝ ↦ ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) *
            t ^ (2 * (k + 1) + 2 * a - 1) := by
        refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
        dsimp only
        unfold hypTailTermIntegrand
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg hnn_z, abs_of_nonneg (pow_nonneg ht.1.le _)]
      rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul]
      have hpow := inv_add_eq_two_mul_integral_pow (r := k + 1) (a := a) (by omega)
      have hint : (∫ t in (0 : ℝ)..1, t ^ (2 * (k + 1) + 2 * a - 1)) =
          (1 / 2 : ℝ) * (1 / ((k + 1 + a : ℕ) : ℝ)) := by linarith
      rw [hint]
      ring
  have htail_sum : Summable (fun k : ℕ ↦
      ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) / ((k + 1 + a : ℕ) : ℝ)) := by
    refine (summable_zetaTail_term (2 * a)).congr fun k ↦ ?_
    rw [wallisCutoff_two_mul]
    have h1 : (2 : ℂ) * ((a + k + 1 : ℕ) : ℂ) - ((2 * a : ℕ) : ℂ) = 2 * ((k + 1 : ℕ) : ℂ) := by
      push_cast; ring
    have h2 : a + k + 1 = k + 1 + a := by omega
    rw [h1, h2]
  have hF_sum : Summable (fun k : ℕ ↦ ∫ t, ‖hypTailTermIntegrand a k t‖ ∂μ) :=
    (htail_sum.mul_left (1 / 2 : ℝ)).congr fun k ↦ (hnorm_int k).symm
  obtain ⟨hint_tsum, hhas⟩ := integrable_tsum_of_summable_norm_local hF_int hF_sum
  have hae_eq : (fun t : ℝ ↦ ∑' k : ℕ, hypTailTermIntegrand a k t) =ᵐ[μ]
      hypGeneratingIntegrand a := by
    have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne1] with t ht ht1
    have htoo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    have hpull : (∑' k : ℕ, hypTailTermIntegrand a k t) =
        t ^ (2 * a - 1) * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) *
          ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) * t ^ (2 * (k + 1)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      unfold hypTailTermIntegrand
      have hexp : 2 * (k + 1) + 2 * a - 1 = (2 * a - 1) + 2 * (k + 1) := by omega
      rw [hexp, pow_add]
      ring
    rw [hpull, tsum_alt_zeta_even_sub_one_mul_pow htoo, hypGeneratingIntegrand]
  have hint_gen : IntervalIntegrable (hypGeneratingIntegrand a) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hint_tsum.congr hae_eq)
  refine ⟨hint_gen, ?_⟩
  have hterm : ∀ k : ℕ, ∫ t, hypTailTermIntegrand a k t ∂μ =
      (1 / 2 : ℝ) * ((-1 : ℝ) ^ (k + 1) *
        ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) / ((k + 1 + a : ℕ) : ℝ)) := fun k ↦ by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_hypTailTermIntegrand]
  have hrhs : ∫ t, (∑' k : ℕ, hypTailTermIntegrand a k t) ∂μ =
      ∫ t in (0 : ℝ)..1, hypGeneratingIntegrand a t := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae hae_eq
  have htsum := hhas.tsum_eq
  rw [tsum_congr hterm, tsum_mul_left, hrhs] at htsum
  linarith

private lemma sinh_eq_exp_div_two_mul_one_sub (x : ℝ) :
    Real.sinh x = Real.exp x / 2 * (1 - Real.exp (-2 * x)) := by
  rw [Real.sinh_eq]
  have hexp : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linarith

private lemma log_sinh_eq_of_pos {x : ℝ} (hx : 0 < x) :
    Real.log (Real.sinh x) = x - Real.log 2 + Real.log (1 - Real.exp (-2 * x)) := by
  have he1 : 0 < Real.exp x / 2 := by positivity
  have he2 : 0 < 1 - Real.exp (-2 * x) := by
    have hlt : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  rw [sinh_eq_exp_div_two_mul_one_sub, Real.log_mul he1.ne' he2.ne',
    Real.log_div (Real.exp_ne_zero x) two_ne_zero, Real.log_exp]

private lemma integral_pow_mul_exp_neg (m : ℕ) {c : ℝ} (hc : 0 < c) :
    (∫ t in (0 : ℝ)..1, t ^ m * Real.exp (-(c * t))) =
      ((Nat.factorial m : ℝ) / c ^ (m + 1)) *
        (1 - Real.exp (-c) * ∑ s ∈ Finset.range (m + 1), c ^ s / (Nat.factorial s : ℝ)) := by
  induction m with
  | zero =>
    have hc0 : c ≠ 0 := hc.ne'
    let F0 : ℝ → ℝ := fun t ↦ -Real.exp (-(c * t)) / c
    have hd0 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F0 (t ^ 0 * Real.exp (-(c * t))) t :=
      fun t _ ↦ by
        dsimp [F0]
        refine (((((hasDerivAt_id t).const_mul c).fun_neg).exp).neg.div_const c).congr_deriv ?_
        dsimp only [id]
        field_simp [hc0]
    have hint0 : IntervalIntegrable (fun t : ℝ ↦ t ^ 0 * Real.exp (-(c * t))) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd0 hint0]
    simp [F0]
    field_simp [hc0]
    ring
  | succ m ih =>
    have hc0 : c ≠ 0 := hc.ne'
    let Fm : ℝ → ℝ := fun t ↦ -(t ^ (m + 1) * Real.exp (-(c * t))) / c
    let Gm : ℝ → ℝ := fun t ↦
      t ^ (m + 1) * Real.exp (-(c * t)) - (((m + 1 : ℕ) : ℝ) / c) * (t ^ m * Real.exp (-(c * t)))
    have hdm : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt Fm (Gm t) t := fun t _ ↦ by
      have hd1 := hasDerivAt_pow (m + 1) t
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(c * x))) (-c * Real.exp (-(c * t))) t := by
        refine ((((hasDerivAt_id t).const_mul c).fun_neg).exp).congr_deriv ?_
        dsimp only [id]
        ring
      refine (((hd1.mul hd2).neg).div_const c).congr_deriv ?_
      dsimp [Gm]
      field_simp [hc0]
      ring
    have hG1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (m + 1) * Real.exp (-(c * t))) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hG2 : IntervalIntegrable
        (fun t : ℝ ↦ (((m + 1 : ℕ) : ℝ) / c) * (t ^ m * Real.exp (-(c * t)))) volume 0 1 :=
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ m * Real.exp (-(c * t))).intervalIntegrable
        0 1).const_mul _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdm (hG1.sub hG2)
    rw [intervalIntegral.integral_sub hG1 hG2, intervalIntegral.integral_const_mul, ih] at hftc
    dsimp [Fm] at hftc
    rw [one_pow, one_mul, mul_one, zero_pow (by omega : m + 1 ≠ 0), zero_mul, neg_zero, zero_div,
      sub_zero] at hftc
    have hfac : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [Finset.sum_range_succ, hfac]
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hgoal_eq :
        ((((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ)) / c ^ (m + 1 + 1)) *
            (1 - Real.exp (-c) *
              ((∑ s ∈ Finset.range (m + 1), c ^ s / (Nat.factorial s : ℝ)) +
                c ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ)))) =
          -Real.exp (-c) / c +
            (((m + 1 : ℕ) : ℝ) / c) *
              (((Nat.factorial m : ℝ) / c ^ (m + 1)) *
                (1 - Real.exp (-c) * ∑ s ∈ Finset.range (m + 1),
                  c ^ s / (Nat.factorial s : ℝ))) := by
      rw [pow_succ c (m + 1)]
      field_simp [hc0, hfac_ne, hm1_ne]
      ring
    rw [hgoal_eq]
    linarith

private lemma integral_pow_mul_log_one_sub_exp_two_pi {a : ℕ} (ha : 1 ≤ a) :
    IntervalIntegrable
      (fun t : ℝ ↦ t ^ (2 * a - 1) * Real.log (1 - Real.exp (-2 * Real.pi * t))) volume 0 1 ∧
    2 * (a : ℝ) *
        (∫ t in (0 : ℝ)..1, t ^ (2 * a - 1) * Real.log (1 - Real.exp (-2 * Real.pi * t))) =
      -((Nat.factorial (2 * a) : ℝ) / (2 * Real.pi) ^ (2 * a)) *
        ((riemannZeta (2 * (a : ℂ) + 1)).re -
          ∑ s ∈ Finset.range (2 * a),
            ((2 * Real.pi) ^ s / (Nat.factorial s : ℝ)) *
              MultipleZeta.polylog (2 * a + 1 - s) (Real.exp (-2 * Real.pi))) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let h : ℕ → ℝ → ℝ := fun n t ↦
    t ^ (2 * a - 1) * (Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * t)) / ((n + 1 : ℕ) : ℝ))
  have hh_cont : ∀ n : ℕ, Continuous (h n) := fun n ↦ by unfold h; fun_prop
  have hh_int : ∀ n : ℕ, Integrable (h n) μ := fun n ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((hh_cont n).intervalIntegrable 0 1)
  have hh_val : ∀ n : ℕ, ∫ t, h n t ∂μ =
      (1 / ((n + 1 : ℕ) : ℝ)) *
        (((Nat.factorial (2 * a - 1) : ℝ) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * a)) *
          (1 - Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ))) *
            ∑ s ∈ Finset.range (2 * a),
              (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ s / (Nat.factorial s : ℝ))) := fun n ↦ by
    have hc : 0 < 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by positivity
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hp : (∫ t in (0 : ℝ)..1, h n t) =
        (1 / ((n + 1 : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..1, t ^ (2 * a - 1) *
            Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * t)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [h]; ring
    have hexp : 2 * a - 1 + 1 = 2 * a := by omega
    rw [hp, integral_pow_mul_exp_neg (2 * a - 1) hc, hexp]
  have hh_norm_sum : Summable (fun n : ℕ ↦ ∫ t, ‖h n t‖ ∂μ) := by
    have hp_sum : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * a + 1)) :=
      (hasSum_one_div_nat_add_one_pow_local (s := 2 * a + 1) (by omega)).summable
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hp_sum.mul_left ((Nat.factorial (2 * a - 1) : ℝ) / (2 * Real.pi) ^ (2 * a)))
    have hae_nn : (fun t : ℝ ↦ ‖h n t‖) =ᵐ[μ] h n :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        Real.norm_of_nonneg (by dsimp [h]; exact mul_nonneg (pow_nonneg ht.1.le _) (by positivity))
    rw [integral_congr_ae hae_nn, hh_val n]
    have hrem_nn : 0 ≤ Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ))) *
        ∑ s ∈ Finset.range (2 * a),
          (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ s / (Nat.factorial s : ℝ) :=
      mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have h1 : 1 - Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ))) *
        ∑ s ∈ Finset.range (2 * a),
          (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ s / (Nat.factorial s : ℝ) ≤ 1 := by linarith
    have hle : (1 / ((n + 1 : ℕ) : ℝ)) *
          (((Nat.factorial (2 * a - 1) : ℝ) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * a)) *
            (1 - Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ))) *
              ∑ s ∈ Finset.range (2 * a),
                (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ s / (Nat.factorial s : ℝ))) ≤
        (1 / ((n + 1 : ℕ) : ℝ)) *
          (((Nat.factorial (2 * a - 1) : ℝ) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * a)) * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
    refine hle.trans_eq ?_
    have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2pi0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [mul_one, mul_pow, pow_succ ((n + 1 : ℕ) : ℝ) (2 * a)]
    field_simp [hn0, h2pi0]
  obtain ⟨hint_tsum, hhas⟩ := integrable_tsum_of_summable_norm_local hh_int hh_norm_sum
  have hae_log : (fun t : ℝ ↦ -(∑' n : ℕ, h n t)) =ᵐ[μ]
      fun t : ℝ ↦ t ^ (2 * a - 1) * Real.log (1 - Real.exp (-2 * Real.pi * t)) := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    have hexp_lt : |Real.exp (-2 * Real.pi * t)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, ht.1])
    have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hexp_lt).tsum_eq
    have hcongr : (∑' n : ℕ, h n t) =
        t ^ (2 * a - 1) * ∑' n : ℕ, Real.exp (-2 * Real.pi * t) ^ (n + 1) / ((n + 1 : ℝ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp [h]
      rw [← Real.exp_nat_mul]
      congr 2
      · congr 1
        push_cast
        ring
      · push_cast
        ring
    change -(∑' n : ℕ, h n t) = t ^ (2 * a - 1) * Real.log (1 - Real.exp (-2 * Real.pi * t))
    rw [hcongr, hlog]
    ring
  have hint_log : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (2 * a - 1) * Real.log (1 - Real.exp (-2 * Real.pi * t))) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hint_tsum.neg.congr hae_log)
  refine ⟨hint_log, ?_⟩
  have hint_eq : (∫ t in (0 : ℝ)..1,
        t ^ (2 * a - 1) * Real.log (1 - Real.exp (-2 * Real.pi * t))) =
      -∑' n : ℕ, ∫ t, h n t ∂μ := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_congr_ae hae_log, integral_neg,
      hhas.tsum_eq]
  rw [hint_eq]
  have hexp_abs : |Real.exp (-2 * Real.pi)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hz_has : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * a + 1))
      (riemannZeta (2 * (a : ℂ) + 1)).re := by
    have hz := hasSum_one_div_nat_add_one_pow_local (s := 2 * a + 1) (by omega)
    have hcast : ((2 * a + 1 : ℕ) : ℂ) = 2 * (a : ℂ) + 1 := by push_cast; ring
    rwa [hcast] at hz
  have hli_has : ∀ s ∈ Finset.range (2 * a),
      HasSum (fun n : ℕ ↦
        ((2 * Real.pi) ^ s / (Nat.factorial s : ℝ)) *
          (Real.exp (-2 * Real.pi) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ (2 * a + 1 - s)))
        (((2 * Real.pi) ^ s / (Nat.factorial s : ℝ)) *
          MultipleZeta.polylog (2 * a + 1 - s) (Real.exp (-2 * Real.pi))) := fun s _ ↦ by
    have hp := (MultipleZeta.hasSum_polylog (2 * a + 1 - s) hexp_abs).mul_left
      ((2 * Real.pi) ^ s / (Nat.factorial s : ℝ))
    exact hp.congr_fun fun n ↦ by push_cast; rfl
  have hfin_has := hasSum_sum hli_has
  have hdiff_has := (hz_has.sub hfin_has).mul_left
    ((Nat.factorial (2 * a - 1) : ℝ) / (2 * Real.pi) ^ (2 * a))
  have hterm_eq : ∀ n : ℕ, ∫ t, h n t ∂μ =
      ((Nat.factorial (2 * a - 1) : ℝ) / (2 * Real.pi) ^ (2 * a)) *
        (1 / ((n + 1 : ℕ) : ℝ) ^ (2 * a + 1) -
          ∑ s ∈ Finset.range (2 * a),
            ((2 * Real.pi) ^ s / (Nat.factorial s : ℝ)) *
              (Real.exp (-2 * Real.pi) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ (2 * a + 1 - s))) :=
    fun n ↦ by
      rw [hh_val n]
      have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2pi0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hexp_pow : Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ))) =
          Real.exp (-2 * Real.pi) ^ (n + 1) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hsum_rew :
          (1 / ((n + 1 : ℕ) : ℝ) ^ (2 * a + 1)) *
              (Real.exp (-2 * Real.pi) ^ (n + 1) *
                ∑ s ∈ Finset.range (2 * a),
                  (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ s / (Nat.factorial s : ℝ)) =
            ∑ s ∈ Finset.range (2 * a),
              ((2 * Real.pi) ^ s / (Nat.factorial s : ℝ)) *
                (Real.exp (-2 * Real.pi) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ (2 * a + 1 - s)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_range] at hs
        have hpow_split : ((n + 1 : ℕ) : ℝ) ^ (2 * a + 1) =
            ((n + 1 : ℕ) : ℝ) ^ (2 * a + 1 - s) * ((n + 1 : ℕ) : ℝ) ^ s := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [mul_pow, hpow_split]
        have hns0 : ((n + 1 : ℕ) : ℝ) ^ s ≠ 0 := pow_ne_zero s hn0
        have hnrem0 : ((n + 1 : ℕ) : ℝ) ^ (2 * a + 1 - s) ≠ 0 := pow_ne_zero _ hn0
        have hfac0 : (Nat.factorial s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
        field_simp [hns0, hnrem0, hfac0]
      rw [hexp_pow, mul_pow, ← hsum_rew, pow_succ ((n + 1 : ℕ) : ℝ) (2 * a)]
      field_simp [hn0, h2pi0]
  have htsum_val : (∑' n : ℕ, ∫ t, h n t ∂μ) =
      ((Nat.factorial (2 * a - 1) : ℝ) / (2 * Real.pi) ^ (2 * a)) *
        ((riemannZeta (2 * (a : ℂ) + 1)).re -
          ∑ s ∈ Finset.range (2 * a),
            ((2 * Real.pi) ^ s / (Nat.factorial s : ℝ)) *
              MultipleZeta.polylog (2 * a + 1 - s) (Real.exp (-2 * Real.pi))) :=
    (hdiff_has.congr_fun hterm_eq).tsum_eq
  rw [htsum_val]
  have hfac2a : 2 * (a : ℝ) * (Nat.factorial (2 * a - 1) : ℝ) = (Nat.factorial (2 * a) : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : 2 * a ≠ 0)
  calc
    2 * (a : ℝ) *
        -(((Nat.factorial (2 * a - 1) : ℝ) / (2 * Real.pi) ^ (2 * a)) *
          ((riemannZeta (2 * (a : ℂ) + 1)).re -
            ∑ s ∈ Finset.range (2 * a),
              ((2 * Real.pi) ^ s / (Nat.factorial s : ℝ)) *
                MultipleZeta.polylog (2 * a + 1 - s) (Real.exp (-2 * Real.pi))))
      = -((2 * (a : ℝ) * (Nat.factorial (2 * a - 1) : ℝ)) / (2 * Real.pi) ^ (2 * a)) *
          ((riemannZeta (2 * (a : ℂ) + 1)).re -
            ∑ s ∈ Finset.range (2 * a),
              ((2 * Real.pi) ^ s / (Nat.factorial s : ℝ)) *
                MultipleZeta.polylog (2 * a + 1 - s) (Real.exp (-2 * Real.pi))) := by ring
    _ = -((Nat.factorial (2 * a) : ℝ) / (2 * Real.pi) ^ (2 * a)) *
          ((riemannZeta (2 * (a : ℂ) + 1)).re -
            ∑ s ∈ Finset.range (2 * a),
              ((2 * Real.pi) ^ s / (Nat.factorial s : ℝ)) *
                MultipleZeta.polylog (2 * a + 1 - s) (Real.exp (-2 * Real.pi))) := by
        rw [hfac2a]

private lemma pow_two_mul_sub_neg_one_pow (a : ℕ) (t : ℝ) :
    t ^ (2 * a) - (-1 : ℝ) ^ a =
      (1 + t ^ 2) * ∑ k ∈ Finset.range a, (-1 : ℝ) ^ (a + k + 1) * t ^ (2 * k) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hsplit : ∑ k ∈ Finset.range (a + 1), (-1 : ℝ) ^ (a + 1 + k + 1) * t ^ (2 * k) =
        -(∑ k ∈ Finset.range a, (-1 : ℝ) ^ (a + k + 1) * t ^ (2 * k)) + t ^ (2 * a) := by
      rw [Finset.sum_range_succ, ← Finset.sum_neg_distrib]
      have hlast : (-1 : ℝ) ^ (a + 1 + a + 1) = 1 := by
        have hev : a + 1 + a + 1 = 2 * (a + 1) := by omega
        rw [hev, pow_mul]
        norm_num
      rw [hlast, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : a + 1 + k + 1 = (a + k + 1) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hpow : t ^ (2 * (a + 1)) - (-1 : ℝ) ^ (a + 1) =
        -(t ^ (2 * a) - (-1 : ℝ) ^ a) + (1 + t ^ 2) * t ^ (2 * a) := by
      have h2 : 2 * (a + 1) = 2 * a + 2 := by omega
      rw [h2, pow_add, pow_succ (-1 : ℝ) a]
      ring
    rw [hpow, ih, hsplit]
    ring

private lemma two_mul_integral_pow_mul_log_one_add_sq (a : ℕ) :
    2 * (a : ℝ) * (∫ t in (0 : ℝ)..1, t ^ (2 * a - 1) * Real.log (1 + t ^ 2)) =
      (1 - (-1 : ℝ) ^ a) * Real.log 2 -
        (-1 : ℝ) ^ a * ∑ j ∈ Finset.Icc 1 a, (-1 : ℝ) ^ j / (j : ℝ) := by
  let U : ℝ → ℝ := fun t ↦ (t ^ (2 * a) - (-1 : ℝ) ^ a) * Real.log (1 + t ^ 2)
  let V : ℝ → ℝ := fun t ↦
    2 * (a : ℝ) * (t ^ (2 * a - 1) * Real.log (1 + t ^ 2)) +
      2 * ∑ k ∈ Finset.range a, (-1 : ℝ) ^ (a + k + 1) * t ^ (2 * k + 1)
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt U (V t) t := fun t _ ↦ by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (2 * a) - (-1 : ℝ) ^ a)
        (2 * (a : ℝ) * t ^ (2 * a - 1)) t := by
      refine ((hasDerivAt_pow (2 * a) t).sub_const _).congr_deriv ?_
      push_cast
      rfl
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x ^ 2)) (2 * t / (1 + t ^ 2)) t := by
      have hdd : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add 1
      exact hdd.log hpos.ne'
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp [V]
    rw [pow_two_mul_sub_neg_one_pow a t]
    have hmul : (∑ k ∈ Finset.range a, (-1 : ℝ) ^ (a + k + 1) * t ^ (2 * k)) * t =
        ∑ k ∈ Finset.range a, (-1 : ℝ) ^ (a + k + 1) * t ^ (2 * k + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, ← pow_succ]
    field_simp [hpos.ne']
    linarith [hmul]
  have hV1 : IntervalIntegrable
      (fun t : ℝ ↦ 2 * (a : ℝ) * (t ^ (2 * a - 1) * Real.log (1 + t ^ 2))) volume 0 1 :=
    (Continuous.intervalIntegrable
      (Continuous.mul (continuous_pow _)
        (Continuous.log (by fun_prop) fun x ↦ by positivity)) 0 1).const_mul _
  have hV2 : IntervalIntegrable
      (fun t : ℝ ↦ 2 * ∑ k ∈ Finset.range a, (-1 : ℝ) ^ (a + k + 1) * t ^ (2 * k + 1))
      volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hV1.add hV2)
  dsimp [U] at hftc
  have hu0 : (0 ^ (2 * a) - (-1 : ℝ) ^ a) * Real.log (1 + 0 ^ 2) = 0 := by simp
  have hu1 : (1 ^ (2 * a) - (-1 : ℝ) ^ a) * Real.log (1 + 1 ^ 2) =
      (1 - (-1 : ℝ) ^ a) * Real.log 2 := by norm_num
  rw [hu0, hu1, sub_zero, intervalIntegral.integral_add hV1 hV2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun k _ ↦ (by fun_prop : Continuous _).intervalIntegrable
      0 1)] at hftc
  have hpoly : 2 * (∑ k ∈ Finset.range a,
        ∫ t in (0 : ℝ)..1, (-1 : ℝ) ^ (a + k + 1) * t ^ (2 * k + 1)) =
      (-1 : ℝ) ^ a * ∑ j ∈ Finset.Icc 1 a, (-1 : ℝ) ^ j / (j : ℝ) := by
    rw [sum_Icc_one_eq_sum_range_local, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (by omega), sub_zero]
    have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2k : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    have hexp : a + k + 1 = a + (k + 1) := by omega
    rw [h2k, hexp, pow_add]
    field_simp [hk0]
  linarith

private lemma hasDerivAt_log_sinh_pi_div_one_add_sq {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ Real.log (Real.sinh (Real.pi * x) / (1 + x ^ 2)))
      (Real.pi * (Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t)) - 2 * t / (1 + t ^ 2)) t := by
  have hsinh_pos : 0 < Real.sinh (Real.pi * t) :=
    Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  have hdsinh : HasDerivAt (fun x : ℝ ↦ Real.sinh (Real.pi * x))
      (Real.cosh (Real.pi * t) * Real.pi) t := by
    simpa using ((hasDerivAt_id t).const_mul Real.pi).sinh
  have hdden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have hdquot := hdsinh.div hdden hden_pos.ne'
  refine (hdquot.log (div_pos hsinh_pos hden_pos).ne').congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp [hsinh_pos.ne', hden_pos.ne']

private lemma alt_zetaTail_eq_ibp {a : ℕ} (ha : 1 ≤ a) :
    (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) *
        ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) / ((k + 1 + a : ℕ) : ℝ)) =
      1 / (2 * (a : ℝ)) - Real.log (Real.sinh Real.pi / 2) +
        (2 * (a : ℝ) * Real.pi) / (2 * (a : ℝ) + 1) - Real.log 2 +
        2 * (a : ℝ) *
          (∫ t in (0 : ℝ)..1, t ^ (2 * a - 1) * Real.log (1 - Real.exp (-2 * Real.pi * t))) -
        2 * (a : ℝ) * (∫ t in (0 : ℝ)..1, t ^ (2 * a - 1) * Real.log (1 + t ^ 2)) := by
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hint_gen, hgen_eq⟩ := alt_zetaTail_eq_integral ha
  obtain ⟨hint_log_exp, _⟩ := integral_pow_mul_log_one_sub_exp_two_pi ha
  have hint_lin : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (2 * a - 1) * (Real.pi * t - Real.log 2)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hint_quad : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (2 * a - 1) * Real.log (1 + t ^ 2)) volume 0 1 :=
    (Continuous.mul (continuous_pow _)
      (Continuous.log (by fun_prop) fun x ↦ by positivity)).intervalIntegrable 0 1
  have hae_pos : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc (0 : ℝ) 1 → 0 < t :=
    Eventually.of_forall fun t ht ↦ by rw [uIoc_of_le zero_le_one] at ht; exact ht.1
  have hint_sinh : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (2 * a - 1) * Real.log (Real.sinh (Real.pi * t))) volume 0 1 := by
    refine (hint_lin.add hint_log_exp).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
    filter_upwards [hae_pos] with t ht_imp ht
    have ht0 := ht_imp ht
    change t ^ (2 * a - 1) * (Real.pi * t - Real.log 2) +
        t ^ (2 * a - 1) * Real.log (1 - Real.exp (-2 * Real.pi * t)) =
      t ^ (2 * a - 1) * Real.log (Real.sinh (Real.pi * t))
    rw [log_sinh_eq_of_pos (mul_pos Real.pi_pos ht0),
      show -2 * (Real.pi * t) = -2 * Real.pi * t by ring]
    ring
  have hint_phi : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (2 * a - 1) * Real.log (Real.sinh (Real.pi * t) / (1 + t ^ 2)))
      volume 0 1 := by
    refine (hint_sinh.sub hint_quad).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
    filter_upwards [hae_pos] with t ht_imp ht
    have hsinh_pos : 0 < Real.sinh (Real.pi * t) :=
      Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (ht_imp ht))
    have hden_pos : 0 < 1 + t ^ 2 := by positivity
    change t ^ (2 * a - 1) * Real.log (Real.sinh (Real.pi * t)) -
        t ^ (2 * a - 1) * Real.log (1 + t ^ 2) =
      t ^ (2 * a - 1) * Real.log (Real.sinh (Real.pi * t) / (1 + t ^ 2))
    rw [Real.log_div hsinh_pos.ne' hden_pos.ne']
    ring
  let F : ℝ → ℝ := fun t ↦ t ^ (2 * a) * Real.log (Real.sinh (Real.pi * t) / (1 + t ^ 2))
  let G : ℝ → ℝ := fun t ↦
    2 * (a : ℝ) * (t ^ (2 * a - 1) * Real.log (Real.sinh (Real.pi * t) / (1 + t ^ 2))) +
      t ^ (2 * a - 1) - 2 * hypGeneratingIntegrand a t
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (G t) t := fun t ht ↦ by
    have hd1 := hasDerivAt_pow (2 * a) t
    have hd2 := hasDerivAt_log_sinh_pi_div_one_add_sq ht.1
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp [G, hypGeneratingIntegrand]
    have hpow : t ^ (2 * a) = t * t ^ (2 * a - 1) := by
      rw [mul_comm t (t ^ (2 * a - 1)), ← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    push_cast
    ring
  have ha0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hlog1 : Tendsto (fun t : ℝ ↦ Real.log t * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hp1 : Tendsto (fun t : ℝ ↦ t ^ (2 * a - 1)) (𝓝[>] 0) (𝓝 0) := by
      have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        (((continuous_pow (2 * a - 1)).continuousAt (x := 0)).tendsto)
      simpa [zero_pow (by omega : 2 * a - 1 ≠ 0)] using ht
    have hpart1 : Tendsto (fun t : ℝ ↦ t ^ (2 * a - 1) * (Real.log t * t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hp1.mul hlog1
    have hds0 : HasDerivAt (fun t : ℝ ↦ Real.sinh (Real.pi * t)) Real.pi 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul Real.pi).sinh
    have hslope : Tendsto (fun t : ℝ ↦ Real.sinh (Real.pi * t) / t) (𝓝[>] 0) (𝓝 Real.pi) := by
      refine hds0.tendsto_slope_zero_right.congr fun t ↦ ?_
      simp [div_eq_inv_mul]
    have hquot_lim : Tendsto (fun t : ℝ ↦ (Real.sinh (Real.pi * t) / t) / (1 + t ^ 2))
        (𝓝[>] 0) (𝓝 Real.pi) := by
      have hd_lim : Tendsto (fun t : ℝ ↦ 1 + t ^ 2) (𝓝[>] 0) (𝓝 1) := by
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
          (((by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2).continuousAt (x := 0)).tendsto)
      have hdiv : Tendsto (fun t : ℝ ↦ (Real.sinh (Real.pi * t) / t) / (1 + t ^ 2))
          (𝓝[>] 0) (𝓝 (Real.pi / 1)) :=
        (hslope.div hd_lim one_ne_zero).congr fun _ ↦ rfl
      simpa only [div_one] using hdiv
    have hpow2a : Tendsto (fun t : ℝ ↦ t ^ (2 * a)) (𝓝[>] 0) (𝓝 0) := by
      have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        (((continuous_pow (2 * a)).continuousAt (x := 0)).tendsto)
      simpa [zero_pow (by omega : 2 * a ≠ 0)] using ht
    have hpart2 : Tendsto
        (fun t : ℝ ↦ t ^ (2 * a) * Real.log ((Real.sinh (Real.pi * t) / t) / (1 + t ^ 2)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hpow2a.mul (hquot_lim.log Real.pi_ne_zero)
    have hsum0 := hpart1.add hpart2
    rw [add_zero] at hsum0
    refine hsum0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    rw [mem_Ioi] at ht0
    have hsinh_pos : 0 < Real.sinh (Real.pi * t) :=
      Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht0)
    have hden_pos : 0 < 1 + t ^ 2 := by positivity
    have hq_pos : 0 < (Real.sinh (Real.pi * t) / t) / (1 + t ^ 2) := by positivity
    have hsplit_q : Real.sinh (Real.pi * t) / (1 + t ^ 2) =
        t * ((Real.sinh (Real.pi * t) / t) / (1 + t ^ 2)) := by
      field_simp [ht0.ne', hden_pos.ne']
    dsimp [F]
    rw [hsplit_q, Real.log_mul ht0.ne' hq_pos.ne',
      show t ^ (2 * a) = t ^ (2 * a - 1) * t by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    ring
  have hb1 : Tendsto F (𝓝[<] 1) (𝓝 (Real.log (Real.sinh Real.pi / 2))) := by
    have hcont1 : ContinuousAt F 1 := by
      unfold F
      refine ContinuousAt.mul (by fun_prop) (ContinuousAt.log ?_ ?_)
      · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      · simp [Real.sinh_pos_iff.mpr Real.pi_pos |>.ne']
    have hval1 : F 1 = Real.log (Real.sinh Real.pi / 2) := by
      dsimp [F]
      norm_num
    exact hval1 ▸ tendsto_nhdsWithin_of_tendsto_nhds (s := Iio (1 : ℝ)) hcont1.tendsto
  have hG1 : IntervalIntegrable
      (fun t : ℝ ↦
        2 * (a : ℝ) * (t ^ (2 * a - 1) * Real.log (Real.sinh (Real.pi * t) / (1 + t ^ 2))))
      volume 0 1 := hint_phi.const_mul _
  have hG2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * a - 1)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hG3 : IntervalIntegrable (fun t : ℝ ↦ 2 * hypGeneratingIntegrand a t) volume 0 1 :=
    hint_gen.const_mul 2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    ((hG1.add hG2).sub hG3) ha0 hb1
  rw [sub_zero, intervalIntegral.integral_sub (hG1.add hG2) hG3,
    intervalIntegral.integral_add hG1 hG2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow] at hftc
  have hexp : 2 * a - 1 + 1 = 2 * a := by omega
  have hexpR : ((2 * a - 1 : ℕ) : ℝ) + 1 = 2 * (a : ℝ) := by exact_mod_cast hexp
  rw [hexp, hexpR, one_pow, zero_pow (by omega : 2 * a ≠ 0), sub_zero] at hftc
  have hphi_split : (∫ t in (0 : ℝ)..1,
        t ^ (2 * a - 1) * Real.log (Real.sinh (Real.pi * t) / (1 + t ^ 2))) =
      (∫ t in (0 : ℝ)..1, t ^ (2 * a - 1) * Real.log (Real.sinh (Real.pi * t))) -
        ∫ t in (0 : ℝ)..1, t ^ (2 * a - 1) * Real.log (1 + t ^ 2) := by
    rw [← intervalIntegral.integral_sub hint_sinh hint_quad]
    refine intervalIntegral.integral_congr_ae (hae_pos.mono fun t ht_imp ht ↦ ?_)
    have hsinh_pos : 0 < Real.sinh (Real.pi * t) :=
      Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (ht_imp ht))
    have hden_pos : 0 < 1 + t ^ 2 := by positivity
    change t ^ (2 * a - 1) * Real.log (Real.sinh (Real.pi * t) / (1 + t ^ 2)) =
      t ^ (2 * a - 1) * Real.log (Real.sinh (Real.pi * t)) -
        t ^ (2 * a - 1) * Real.log (1 + t ^ 2)
    rw [Real.log_div hsinh_pos.ne' hden_pos.ne']
    ring
  have hsinh_split : (∫ t in (0 : ℝ)..1, t ^ (2 * a - 1) * Real.log (Real.sinh (Real.pi * t))) =
      (∫ t in (0 : ℝ)..1, t ^ (2 * a - 1) * (Real.pi * t - Real.log 2)) +
        ∫ t in (0 : ℝ)..1, t ^ (2 * a - 1) * Real.log (1 - Real.exp (-2 * Real.pi * t)) := by
    rw [← intervalIntegral.integral_add hint_lin hint_log_exp]
    refine intervalIntegral.integral_congr_ae (hae_pos.mono fun t ht_imp ht ↦ ?_)
    change t ^ (2 * a - 1) * Real.log (Real.sinh (Real.pi * t)) =
      t ^ (2 * a - 1) * (Real.pi * t - Real.log 2) +
        t ^ (2 * a - 1) * Real.log (1 - Real.exp (-2 * Real.pi * t))
    rw [log_sinh_eq_of_pos (mul_pos Real.pi_pos (ht_imp ht)),
      show -2 * (Real.pi * t) = -2 * Real.pi * t by ring]
    ring
  have hlin_eval : 2 * (a : ℝ) *
        (∫ t in (0 : ℝ)..1, t ^ (2 * a - 1) * (Real.pi * t - Real.log 2)) =
      (2 * (a : ℝ) * Real.pi) / (2 * (a : ℝ) + 1) - Real.log 2 := by
    have hp1 : IntervalIntegrable (fun t : ℝ ↦ Real.pi * t ^ (2 * a)) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hp2 : IntervalIntegrable (fun t : ℝ ↦ Real.log 2 * t ^ (2 * a - 1)) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hrew : (∫ t in (0 : ℝ)..1, t ^ (2 * a - 1) * (Real.pi * t - Real.log 2)) =
        (∫ t in (0 : ℝ)..1, Real.pi * t ^ (2 * a)) -
          ∫ t in (0 : ℝ)..1, Real.log 2 * t ^ (2 * a - 1) := by
      rw [← intervalIntegral.integral_sub hp1 hp2]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      change t ^ (2 * a - 1) * (Real.pi * t - Real.log 2) =
        Real.pi * t ^ (2 * a) - Real.log 2 * t ^ (2 * a - 1)
      have htp : t ^ (2 * a) = t ^ (2 * a - 1) * t := by
        rw [← pow_succ, hexp]
      rw [htp]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow, hexp, hexpR]
    have h2a1 : ((2 * a : ℕ) : ℝ) + 1 = 2 * (a : ℝ) + 1 := by push_cast; ring
    have h2a1_ne : 2 * (a : ℝ) + 1 ≠ 0 := by positivity
    rw [h2a1, one_pow, one_pow, zero_pow (by omega : 2 * a + 1 ≠ 0),
      zero_pow (by omega : 2 * a ≠ 0)]
    simp only [sub_zero]
    field_simp [haR, h2a1_ne]
  rw [hgen_eq]
  rw [hphi_split, hsinh_split] at hftc
  linarith

/-- Closed-form evaluation of $\log P_{2a}^+$ for $a \ge 1$ in terms of $\zeta(2a + 1)$ and
polylogarithm values $\mathrm{Li}_{2a + 1 - s}(e^{-2\pi})$. -/
theorem log_wallisHypProd_two_mul {a : ℕ} (ha : 1 ≤ a) :
    Real.log (wallisHypProd (2 * a)) =
      -Real.log 2 - (∑ j ∈ Finset.Icc 1 a, (-1 : ℝ) ^ j / (j : ℝ)) +
        (-1 : ℝ) ^ a *
          (Real.pi / (2 * (a : ℝ) + 1) - 1 / (2 * (a : ℝ)) +
            ((Nat.factorial (2 * a) : ℝ) / (2 * Real.pi) ^ (2 * a)) *
              ((riemannZeta (2 * (a : ℂ) + 1)).re -
                ∑ s ∈ Finset.range (2 * a + 1),
                  ((2 * Real.pi) ^ s / (Nat.factorial s : ℝ)) *
                    MultipleZeta.polylog (2 * a + 1 - s) (Real.exp (-2 * Real.pi)))) := by
  rw [log_wallisHypProd_two_mul_eq_alt_tsum, alt_zetaTail_eq_ibp ha,
    (integral_pow_mul_log_one_sub_exp_two_pi ha).2,
    two_mul_integral_pow_mul_log_one_add_sq a]
  have hlog_sinh_pi : Real.log (Real.sinh Real.pi / 2) =
      Real.pi - 2 * Real.log 2 + Real.log (1 - Real.exp (-2 * Real.pi)) := by
    have hsinh_pos : 0 < Real.sinh Real.pi := Real.sinh_pos_iff.mpr Real.pi_pos
    rw [Real.log_div hsinh_pos.ne' two_ne_zero, log_sinh_eq_of_pos Real.pi_pos]
    ring
  have hexp_abs : |Real.exp (-2 * Real.pi)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hli1 : MultipleZeta.polylog (2 * a + 1 - 2 * a) (Real.exp (-2 * Real.pi)) =
      -Real.log (1 - Real.exp (-2 * Real.pi)) := by
    have h1 : 2 * a + 1 - 2 * a = 1 := by omega
    rw [h1]
    exact MultipleZeta.polylog_one_eq_neg_log hexp_abs
  have hfac0 : (Nat.factorial (2 * a) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * a))
  have h2pi0 : (2 * Real.pi : ℝ) ^ (2 * a) ≠ 0 := by positivity
  have hlast_term : ((Nat.factorial (2 * a) : ℝ) / (2 * Real.pi) ^ (2 * a)) *
      (((2 * Real.pi) ^ (2 * a) / (Nat.factorial (2 * a) : ℝ)) *
        MultipleZeta.polylog (2 * a + 1 - 2 * a) (Real.exp (-2 * Real.pi))) =
      -Real.log (1 - Real.exp (-2 * Real.pi)) := by
    rw [hli1]
    field_simp [hfac0, h2pi0]
  have hpi_comb : -Real.pi + (2 * (a : ℝ) * Real.pi) / (2 * (a : ℝ) + 1) =
      -(Real.pi / (2 * (a : ℝ) + 1)) := by
    have hden : 2 * (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hsign_sq : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [Finset.sum_range_succ, hlog_sinh_pi]
  linear_combination ((-1 : ℝ) ^ a) * hlast_term + (-(-1 : ℝ) ^ a) * hpi_comb +
    (-(Real.log 2 + ∑ j ∈ Finset.Icc 1 a, (-1 : ℝ) ^ j / (j : ℝ))) * hsign_sq

/-- Closed-form evaluation of the even two-parameter regularised Wallis product $P_{2a}(A, B)$ for
$a \ge 1$. -/
theorem wallisTwoParamProd_two_mul {a : ℕ} (ha : 1 ≤ a) (A B : ℝ) :
    wallisTwoParamProd (2 * a) A B =
      Real.exp
        (A *
            (Real.log Real.pi - (harmonic a : ℝ) - 1 / (2 * (a : ℝ)) +
              2 * (a : ℝ) * ∑ l ∈ Finset.Icc 1 (a - 1),
                (-1 : ℝ) ^ (l + 1) *
                  ((Nat.factorial (2 * a - 1) : ℝ) / (Nat.factorial (2 * a - 2 * l) : ℝ)) *
                  ((riemannZeta (2 * (l : ℂ) + 1)).re / (2 * Real.pi) ^ (2 * l))) +
          B *
            (-Real.log 2 - (∑ j ∈ Finset.Icc 1 a, (-1 : ℝ) ^ j / (j : ℝ)) +
              (-1 : ℝ) ^ a *
                (Real.pi / (2 * (a : ℝ) + 1) - 1 / (2 * (a : ℝ)) +
                  ((Nat.factorial (2 * a) : ℝ) / (2 * Real.pi) ^ (2 * a)) *
                    ((riemannZeta (2 * (a : ℂ) + 1)).re -
                      ∑ s ∈ Finset.range (2 * a + 1),
                        ((2 * Real.pi) ^ s / (Nat.factorial s : ℝ)) *
                          MultipleZeta.polylog (2 * a + 1 - s) (Real.exp (-2 * Real.pi)))))) := by
  rw [← Real.exp_log (wallisTwoParamProd_pos (2 * a) A B), log_wallisTwoParamProd_two_mul,
    log_wallisProd_two_mul ha, log_wallisHypProd_two_mul ha]

end Papers.arxiv_2606_23973
