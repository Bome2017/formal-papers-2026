module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Papers.arxiv_2611_12688.SecondSolution

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Wronskian Relations, $\beta(z)$, $\alpha_n$, and $v_n$-Expansions

This module formalizes §5 of `arXiv:2611.12688v1`
("Second-Order Linear $q$-Difference Equations" by Daniel Meikle and Adri Olde Daalhuis).

## Main declarations

* `wronskian`, `betaProd`, `wronskian_q_difference`, `wronskian_div_tK_finset_prod`,
  `wronskian_div_tK_eq_betaProd`, `wronskian_u_eq_betaProd`: Wronskian relations and $\beta(z)$.
* `norm_betaCoeff_le`, `multipliable_betaProd_terms`, `differentiableOn_betaProd`,
  `analyticOnNhd_betaProd`, `betaProd_div_q`, `betaProd_eq_tsum_betaCoeff`, `norm_alphaCoeff_le`,
  `exists_bound_sum_dCoeff_mul_alphaCoeff`, `betaProd_div_uSol_eq_tsum_alphaCoeff`,
  `wronskian_uSol_div_eq_tsum_alphaCoeff`, `vnexpansion_satisfies_wronskian`,
  `vnexpansion_satisfies_q_difference`: Taylor expansions of $\beta(z)$ and
  $\beta(qz)/(u(qz)u(z))$, coefficient bounds for Theorem 6.1, and $v_n$-series solutions.

## Source correspondence

* `main.tex` (`arXiv:2611.12688v1`), §5 (`\label{S:Wronskian}`,
  `\eqref{wronskianu}`, `\eqref{talpha}`, `\eqref{vnequation}`, `\eqref{vnexpansion}`):
  `wronskian`, `betaProd`, `wronskian_q_difference`, `wronskian_div_tK_finset_prod`,
  `wronskian_div_tK_eq_betaProd`, `wronskian_u_eq_betaProd`, `norm_betaCoeff_le`,
  `betaProd_eq_tsum_betaCoeff`, `norm_alphaCoeff_le`, `exists_bound_sum_dCoeff_mul_alphaCoeff`,
  `betaProd_div_uSol_eq_tsum_alphaCoeff`, `vnexpansion_satisfies_wronskian`,
  `vnexpansion_satisfies_q_difference`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter Metric Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 5: Wronskian Relation, $\beta(z)$, $\alpha_n$, and $v_n$-Expansions -/

section Wronskian

/-- The $q$-Wronskian $W(z) = y(z) y_u(z / q) - y(z / q) y_u(z)$. -/
noncomputable def wronskian (q : ℂ) (y yu : ℂ → ℂ) (z : ℂ) : ℂ :=
  y z * yu (z / q) - y (z / q) * yu z

/-- Defining formula for `wronskian`. -/
theorem wronskian_def (q : ℂ) (y yu : ℂ → ℂ) (z : ℂ) :
    wronskian q y yu z = y z * yu (z / q) - y (z / q) * yu z := by
  unfold wronskian; rfl

/-- The Wronskian infinite product $\beta(z) = \prod_{j=1}^\infty b(z q^j)$. -/
noncomputable def betaProd (q : ℂ) (b_fn : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∏' j : ℕ, b_fn (z * q ^ (j + 1))

/-- Defining formula for `betaProd`. -/
theorem betaProd_def (q : ℂ) (b_fn : ℂ → ℂ) (z : ℂ) :
    betaProd q b_fn z = ∏' j : ℕ, b_fn (z * q ^ (j + 1)) := by
  unfold betaProd; rfl

/-- First-order $q$-difference equation `\eqref{435}` for the Wronskian:
$z W(z q^{-1}) = -b(z) W(z)$. -/
theorem wronskian_q_difference {q : ℂ} {y yu a_fn b_fn : ℂ → ℂ} {z : ℂ}
    (hy : z * y (z * q⁻¹ ^ 2) + a_fn z * y (z * q⁻¹) - b_fn z * y z = 0)
    (hyu : z * yu (z * q⁻¹ ^ 2) + a_fn z * yu (z * q⁻¹) - b_fn z * yu z = 0) :
    z * wronskian q y yu (z / q) = -b_fn z * wronskian q y yu z := by
  rw [wronskian_def, wronskian_def, div_eq_mul_inv, div_eq_mul_inv, mul_assoc z (q⁻¹), ← sq]
  linear_combination y (z * q⁻¹) * hyu - yu (z * q⁻¹) * hy

/-- Finite-product iteration `\eqref{439}`:
$W(z) / \tilde{K}(z q^{-1}) = (W(z q^n) / \tilde{K}(z q^{n-1})) \prod_{j=1}^n b(z q^j)$. -/
theorem wronskian_div_tK_finset_prod {q : ℂ} (hq : q ≠ 0) {y yu tK a_fn b_fn : ℂ → ℂ}
    (htK : ∀ w : ℂ, w ≠ 0 → tK (q * w) = -q ^ 2 * w * tK w)
    {z : ℂ} (hz : z ≠ 0) (n : ℕ)
    (htK_ne : ∀ j : ℕ, j ≤ n → tK (z * q ^ ((j : ℤ) - 1)) ≠ 0)
    (hy : ∀ j : ℕ, j < n →
      (z * q ^ (j + 1)) * y ((z * q ^ (j + 1)) * q⁻¹ ^ 2) +
        a_fn (z * q ^ (j + 1)) * y ((z * q ^ (j + 1)) * q⁻¹) -
        b_fn (z * q ^ (j + 1)) * y (z * q ^ (j + 1)) = 0)
    (hyu : ∀ j : ℕ, j < n →
      (z * q ^ (j + 1)) * yu ((z * q ^ (j + 1)) * q⁻¹ ^ 2) +
        a_fn (z * q ^ (j + 1)) * yu ((z * q ^ (j + 1)) * q⁻¹) -
        b_fn (z * q ^ (j + 1)) * yu (z * q ^ (j + 1)) = 0) :
    wronskian q y yu z / tK (z / q) =
      (wronskian q y yu (z * q ^ n) / tK (z * q ^ ((n : ℤ) - 1))) *
        ∏ j ∈ Finset.range n, b_fn (z * q ^ (j + 1)) := by
  induction n with
  | zero =>
    simp [div_eq_mul_inv]
  | succ n ih =>
    have ih' := ih (fun j hj ↦ htK_ne j (by omega))
      (fun j hj ↦ hy j (by omega)) (fun j hj ↦ hyu j (by omega))
    rw [ih', Finset.prod_range_succ]
    have hstep_W := wronskian_q_difference (hy n (Nat.lt_succ_self n))
      (hyu n (Nat.lt_succ_self n))
    have hdiv_q : z * q ^ (n + 1) / q = z * q ^ n := by
      rw [pow_succ]; field_simp [hq]
    rw [hdiv_q] at hstep_W
    have hzw_ne : z * q ^ (n + 1) ≠ 0 := mul_ne_zero hz (pow_ne_zero _ hq)
    have hzm1_ne : z * q ^ ((n : ℤ) - 1) ≠ 0 := mul_ne_zero hz (zpow_ne_zero _ hq)
    have hstep_tK : tK (z * q ^ (((n + 1 : ℕ) : ℤ) - 1)) =
        -(z * q ^ (n + 1)) * tK (z * q ^ ((n : ℤ) - 1)) := by
      have harg1 : z * q ^ (((n + 1 : ℕ) : ℤ) - 1) = q * (z * q ^ ((n : ℤ) - 1)) := by
        have heq : q ^ (((n + 1 : ℕ) : ℤ) - 1) = q * q ^ ((n : ℤ) - 1) := by
          conv_lhs => rw [show (((n + 1 : ℕ) : ℤ) - 1) = 1 + ((n : ℤ) - 1) by omega]
          rw [zpow_add₀ hq, zpow_one]
        rw [heq]; ring
      have harg2 : -q ^ 2 * (z * q ^ ((n : ℤ) - 1)) = -(z * q ^ (n + 1)) := by
        have heq : q ^ 2 * q ^ ((n : ℤ) - 1) = q ^ (n + 1) := by
          rw [← zpow_natCast q 2, ← zpow_add₀ hq, ← zpow_natCast q (n + 1)]
          congr 1; omega
        calc -q ^ 2 * (z * q ^ ((n : ℤ) - 1)) = -(z * (q ^ 2 * q ^ ((n : ℤ) - 1))) := by ring
          _ = -(z * q ^ (n + 1)) := by rw [heq]
      rw [harg1, htK _ hzm1_ne, harg2]
    have htKn : tK (z * q ^ ((n : ℤ) - 1)) ≠ 0 := htK_ne n (Nat.le_succ n)
    have hstep_quot :
        wronskian q y yu (z * q ^ n) / tK (z * q ^ ((n : ℤ) - 1)) =
          (wronskian q y yu (z * q ^ (n + 1)) / tK (z * q ^ (((n + 1 : ℕ) : ℤ) - 1))) *
            b_fn (z * q ^ (n + 1)) := by
      rw [div_mul_eq_mul_div, hstep_tK,
        div_eq_div_iff htKn (mul_ne_zero (neg_ne_zero.mpr hzw_ne) htKn)]
      have hW' : b_fn (z * q ^ (n + 1)) * wronskian q y yu (z * q ^ (n + 1)) =
          -(z * q ^ (n + 1)) * wronskian q y yu (z * q ^ n) := by
        linear_combination hstep_W
      calc wronskian q y yu (z * q ^ n) * (-(z * q ^ (n + 1)) * tK (z * q ^ ((n : ℤ) - 1)))
          = (-(z * q ^ (n + 1)) * wronskian q y yu (z * q ^ n)) * tK (z * q ^ ((n : ℤ) - 1)) := by
            ring
        _ = (b_fn (z * q ^ (n + 1)) * wronskian q y yu (z * q ^ (n + 1))) *
              tK (z * q ^ ((n : ℤ) - 1)) := by rw [hW']
        _ = wronskian q y yu (z * q ^ (n + 1)) * b_fn (z * q ^ (n + 1)) *
              tK (z * q ^ ((n : ℤ) - 1)) := by ring
    rw [hstep_quot]
    ring

private lemma wronskian_div_tK_eq_u_expr {q : ℂ} (hq : q ≠ 0) {y yu tK u : ℂ → ℂ}
    (htK : ∀ w : ℂ, w ≠ 0 → tK (q * w) = -q ^ 2 * w * tK w)
    (hyu : ∀ w : ℂ, yu w = tK w * u w) {w : ℂ} (hw : w ≠ 0) (htK_ne : tK (w / q) ≠ 0) :
    wronskian q y yu w / tK (w / q) = y w * u (w / q) + w * q * y (w / q) * u w := by
  have hwq : w / q ≠ 0 := div_ne_zero hw hq
  have htKw : tK w = -w * q * tK (w / q) := by
    have h1 : w = q * (w / q) := by field_simp [hq]
    rw [h1, htK _ hwq]
    field_simp [hq]
  rw [wronskian_def, hyu (w / q), hyu w, htKw]
  field_simp [htK_ne]
  ring

/-- Limit formula `\eqref{444}`: $W(z) / \tilde{K}(z q^{-1}) = \beta(z)$. -/
theorem wronskian_div_tK_eq_betaProd {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {y yu tK u a_fn b_fn : ℂ → ℂ}
    (htK : ∀ w : ℂ, w ≠ 0 → tK ((q : ℂ) * w) = -(q : ℂ) ^ 2 * w * tK w)
    (hyu : ∀ w : ℂ, yu w = tK w * u w) {z : ℂ} (hz : z ≠ 0)
    (htK_ne : ∀ j : ℕ, tK (z * (q : ℂ) ^ ((j : ℤ) - 1)) ≠ 0)
    (hy : ∀ j : ℕ,
      (z * (q : ℂ) ^ (j + 1)) * y ((z * (q : ℂ) ^ (j + 1)) * (q : ℂ)⁻¹ ^ 2) +
        a_fn (z * (q : ℂ) ^ (j + 1)) * y ((z * (q : ℂ) ^ (j + 1)) * (q : ℂ)⁻¹) -
        b_fn (z * (q : ℂ) ^ (j + 1)) * y (z * (q : ℂ) ^ (j + 1)) = 0)
    (hyu_eq : ∀ j : ℕ,
      (z * (q : ℂ) ^ (j + 1)) * yu ((z * (q : ℂ) ^ (j + 1)) * (q : ℂ)⁻¹ ^ 2) +
        a_fn (z * (q : ℂ) ^ (j + 1)) * yu ((z * (q : ℂ) ^ (j + 1)) * (q : ℂ)⁻¹) -
        b_fn (z * (q : ℂ) ^ (j + 1)) * yu (z * (q : ℂ) ^ (j + 1)) = 0)
    (hy_lim : Tendsto (fun n : ℕ ↦ y (z * (q : ℂ) ^ n)) atTop (nhds 1))
    (hy_lim' : Tendsto (fun n : ℕ ↦ y (z * (q : ℂ) ^ n / (q : ℂ))) atTop (nhds 1))
    (hu_lim : Tendsto (fun n : ℕ ↦ u (z * (q : ℂ) ^ n)) atTop (nhds 1))
    (hu_lim' : Tendsto (fun n : ℕ ↦ u (z * (q : ℂ) ^ n / (q : ℂ))) atTop (nhds 1))
    (hb_prod : Multipliable fun j : ℕ ↦ b_fn (z * (q : ℂ) ^ (j + 1))) :
    wronskian (q : ℂ) y yu z / tK (z / (q : ℂ)) = betaProd (q : ℂ) b_fn z := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_norm : ‖(q : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq0.le] using hq1
  have hzw_lim : Tendsto (fun n : ℕ ↦ z * (q : ℂ) ^ n) atTop (nhds 0) := by
    simpa using
      (tendsto_const_nhds (x := z)).mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq_norm)
  have hQ_lim : Tendsto (fun n : ℕ ↦
      wronskian (q : ℂ) y yu (z * (q : ℂ) ^ n) / tK (z * (q : ℂ) ^ ((n : ℤ) - 1)))
      atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦
        y (z * (q : ℂ) ^ n) * u (z * (q : ℂ) ^ n / (q : ℂ)) +
          (z * (q : ℂ) ^ n) * (q : ℂ) * y (z * (q : ℂ) ^ n / (q : ℂ)) * u (z * (q : ℂ) ^ n))
        atTop (nhds (1 * 1 + 0 * (q : ℂ) * 1 * 1)) :=
      (hy_lim.mul hu_lim').add ((((hzw_lim.mul_const (q : ℂ)).mul hy_lim').mul hu_lim))
    rw [mul_one, zero_mul, zero_mul, zero_mul, add_zero] at h1
    refine h1.congr fun n ↦ ?_
    have hzn : z * (q : ℂ) ^ n ≠ 0 := mul_ne_zero hz (pow_ne_zero n hq_ne)
    have hdiv : z * (q : ℂ) ^ n / (q : ℂ) = z * (q : ℂ) ^ ((n : ℤ) - 1) := by
      rw [div_eq_mul_inv, mul_assoc, ← zpow_natCast (q : ℂ) n, ← zpow_neg_one, ← zpow_add₀ hq_ne]
      rfl
    have htK_n : tK (z * (q : ℂ) ^ n / (q : ℂ)) ≠ 0 := by rw [hdiv]; exact htK_ne n
    rw [← wronskian_div_tK_eq_u_expr hq_ne htK hyu hzn htK_n, hdiv]
  have hprod_lim : Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, b_fn (z * (q : ℂ) ^ (j + 1)))
      atTop (nhds (betaProd (q : ℂ) b_fn z)) := by
    rw [betaProd_def]; exact hb_prod.hasProd.tendsto_prod_nat
  have h_const : Tendsto (fun _ : ℕ ↦ wronskian (q : ℂ) y yu z / tK (z / (q : ℂ)))
      atTop (nhds (1 * betaProd (q : ℂ) b_fn z)) :=
    (hQ_lim.mul hprod_lim).congr fun n ↦
      (wronskian_div_tK_finset_prod hq_ne htK hz n (fun j _ ↦ htK_ne j)
        (fun j _ ↦ hy j) (fun j _ ↦ hyu_eq j)).symm
  simpa using tendsto_const_nhds_iff.mp h_const

/-- Wronskian identity `\eqref{wronskianu}`:
$y(z) u(z q^{-1}) + z q y(z q^{-1}) u(z) = \beta(z)$. -/
theorem wronskian_u_eq_betaProd {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {y yu tK u a_fn b_fn : ℂ → ℂ}
    (htK : ∀ w : ℂ, w ≠ 0 → tK ((q : ℂ) * w) = -(q : ℂ) ^ 2 * w * tK w)
    (hyu : ∀ w : ℂ, yu w = tK w * u w) {z : ℂ} (hz : z ≠ 0)
    (htK_ne : ∀ j : ℕ, tK (z * (q : ℂ) ^ ((j : ℤ) - 1)) ≠ 0)
    (hy : ∀ j : ℕ,
      (z * (q : ℂ) ^ (j + 1)) * y ((z * (q : ℂ) ^ (j + 1)) * (q : ℂ)⁻¹ ^ 2) +
        a_fn (z * (q : ℂ) ^ (j + 1)) * y ((z * (q : ℂ) ^ (j + 1)) * (q : ℂ)⁻¹) -
        b_fn (z * (q : ℂ) ^ (j + 1)) * y (z * (q : ℂ) ^ (j + 1)) = 0)
    (hyu_eq : ∀ j : ℕ,
      (z * (q : ℂ) ^ (j + 1)) * yu ((z * (q : ℂ) ^ (j + 1)) * (q : ℂ)⁻¹ ^ 2) +
        a_fn (z * (q : ℂ) ^ (j + 1)) * yu ((z * (q : ℂ) ^ (j + 1)) * (q : ℂ)⁻¹) -
        b_fn (z * (q : ℂ) ^ (j + 1)) * yu (z * (q : ℂ) ^ (j + 1)) = 0)
    (hy_lim : Tendsto (fun n : ℕ ↦ y (z * (q : ℂ) ^ n)) atTop (nhds 1))
    (hy_lim' : Tendsto (fun n : ℕ ↦ y (z * (q : ℂ) ^ n / (q : ℂ))) atTop (nhds 1))
    (hu_lim : Tendsto (fun n : ℕ ↦ u (z * (q : ℂ) ^ n)) atTop (nhds 1))
    (hu_lim' : Tendsto (fun n : ℕ ↦ u (z * (q : ℂ) ^ n / (q : ℂ))) atTop (nhds 1))
    (hb_prod : Multipliable fun j : ℕ ↦ b_fn (z * (q : ℂ) ^ (j + 1))) :
    y z * u (z / (q : ℂ)) + z * (q : ℂ) * y (z / (q : ℂ)) * u z = betaProd (q : ℂ) b_fn z := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have htK0 : tK (z / (q : ℂ)) ≠ 0 := by
    have h0 := htK_ne 0
    simpa [div_eq_mul_inv, zpow_neg_one] using h0
  rw [← wronskian_div_tK_eq_u_expr hq_ne htK hyu hz htK0]
  exact wronskian_div_tK_eq_betaProd hq0 hq1 htK hyu hz htK_ne hy hyu_eq hy_lim hy_lim' hu_lim
    hu_lim' hb_prod

private lemma sum_range_pow_div_qPochhammer {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), q ^ k / TauCeti.qPochhammer q q k =
      1 / TauCeti.qPochhammer q q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, TauCeti.qPochhammer_succ q q n, ← pow_succ' q n]
    have hqpn : TauCeti.qPochhammer q q n ≠ 0 := (qPochhammer_self_pos hq0 hq1 n).ne'
    have h1q : 1 - q ^ (n + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero n))).ne'
    field_simp [hqpn, h1q]
    ring

/-- Upper bound on the Taylor coefficients $\beta_n$ of $\beta(z)$:
$|\beta_n| \le (B q)^n / (q; q)_n$. -/
theorem norm_betaCoeff_le {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hB : 0 < B) {b : ℕ → ℂ}
    (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) (n : ℕ) :
    ‖betaCoeff (q : ℂ) b n‖ ≤ (B * q) ^ n / TauCeti.qPochhammer q q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [betaCoeff_zero]
    | succ n =>
      rw [betaCoeff_succ, norm_mul, norm_div]
      have h1q_pos : 0 < 1 - q ^ (n + 1) :=
        sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n))
      have hqn_norm : ‖(q : ℂ) ^ (n + 1)‖ = q ^ (n + 1) := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      rw [hqn_norm, norm_one_sub_q_pow_succ hq0.le hq1 n]
      have hsum_le :
          ‖∑ k ∈ Finset.range (n + 1), betaCoeff (q : ℂ) b k * b (n + 1 - k)‖ ≤
            B ^ (n + 1) * ∑ k ∈ Finset.range (n + 1), q ^ k / TauCeti.qPochhammer q q k := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        have hk_lt : k < n + 1 := Finset.mem_range.mp hk
        rw [norm_mul]
        calc ‖betaCoeff (q : ℂ) b k‖ * ‖b (n + 1 - k)‖
            ≤ ((B * q) ^ k / TauCeti.qPochhammer q q k) * B ^ (n + 1 - k) :=
              mul_le_mul (ih k hk_lt) (hb _) (norm_nonneg _)
                (div_nonneg (pow_nonneg (by positivity) k)
                  (qPochhammer_self_pos hq0.le hq1 k).le)
          _ = B ^ (n + 1) * (q ^ k / TauCeti.qPochhammer q q k) := by
              rw [mul_pow, div_mul_eq_mul_div, mul_comm (B ^ k), mul_assoc, ← pow_add,
                add_comm k (n + 1 - k), Nat.sub_add_cancel hk_lt.le]
              ring
      refine (mul_le_mul_of_nonneg_left hsum_le
        (div_nonneg (pow_nonneg hq0.le _) h1q_pos.le)).trans_eq ?_
      rw [sum_range_pow_div_qPochhammer hq0.le hq1 n, TauCeti.qPochhammer_succ q q n,
        ← pow_succ' q n, mul_pow]
      have hqpn : TauCeti.qPochhammer q q n ≠ 0 := (qPochhammer_self_pos hq0.le hq1 n).ne'
      field_simp [hqpn, h1q_pos.ne']

private lemma hasProdLocallyUniformlyOn_betaProd {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hB : 0 < B) {b : ℕ → ℂ} (hb0 : b 0 = 1) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) :
    let b_fn := fun w : ℂ ↦ ∑' m : ℕ, b m * w ^ m
    HasProdLocallyUniformlyOn (fun (j : ℕ) (z : ℂ) ↦ b_fn (z * (q : ℂ) ^ (j + 1)))
      (betaProd (q : ℂ) b_fn) (Metric.ball 0 (B * q)⁻¹) := by
  intro b_fn
  have hb_diff : DifferentiableOn ℂ b_fn (Metric.ball 0 B⁻¹) :=
    (analyticOnNhd_of_norm_le_geom (M := 1) zero_le_one hB
      (fun m ↦ by simpa using hb m)).differentiableOn
  have hb_cont : ContinuousOn b_fn (Metric.ball 0 B⁻¹) := hb_diff.continuousOn
  have hU : IsOpen (Metric.ball (0 : ℂ) (B * q)⁻¹) := isOpen_ball
  have h_eq : (fun (j : ℕ) (z : ℂ) ↦ b_fn (z * (q : ℂ) ^ (j + 1))) =
      fun j z ↦ 1 + (b_fn (z * (q : ℂ) ^ (j + 1)) - 1) := by
    ext j z; ring
  have hbeta_fun : betaProd (q : ℂ) b_fn =
      fun z ↦ ∏' j : ℕ, (1 + (b_fn (z * (q : ℂ) ^ (j + 1)) - 1)) := by
    ext z; rw [betaProd_def]; exact tprod_congr fun j ↦ by ring
  rw [h_eq, hbeta_fun]
  refine hasProdLocallyUniformlyOn_of_forall_compact hU fun S hSU hS ↦ ?_
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < (B * q)⁻¹ ∧ ∀ z ∈ S, ‖z‖ ≤ ρ := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, inv_pos.mpr (mul_pos hB hq0), by simp⟩
    obtain ⟨z₀, hz₀, hmax⟩ := hS.exists_isMaxOn hne continuousOn_id.norm
    have hz₀' : ‖z₀‖ < (B * q)⁻¹ := by
      have := hSU hz₀
      rwa [Metric.mem_ball, dist_zero_right] at this
    exact ⟨‖z₀‖, norm_nonneg _, hz₀', hmax⟩
  have hBqρ : B * q * ρ < 1 := by
    rw [inv_eq_one_div, lt_div_iff₀ (mul_pos hB hq0)] at hρ1
    linarith
  refine ((summable_geometric_of_lt_one hq0.le hq1).mul_left
      (B * q * ρ / (1 - B * q * ρ))).hasProdUniformlyOn_nat_one_add hS (.of_forall fun j z hz ↦ ?_)
      fun j ↦ ?_
  · have hz_le : ‖z‖ ≤ ρ := hρ z hz
    have hw_lt : ‖z * (q : ℂ) ^ (j + 1)‖ ≤ ρ * q ^ (j + 1) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      exact mul_le_mul_of_nonneg_right hz_le (pow_nonneg hq0.le _)
    have hqpow_le : q ^ (j + 1) ≤ q := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hq0.le (pow_le_one₀ hq0.le hq1.le)
    have hBw_lt : B * ‖z * (q : ℂ) ^ (j + 1)‖ < 1 := by
      calc B * ‖z * (q : ℂ) ^ (j + 1)‖
          ≤ B * (ρ * q ^ (j + 1)) := mul_le_mul_of_nonneg_left hw_lt hB.le
        _ ≤ B * (ρ * q) := by gcongr
        _ = B * q * ρ := by ring
        _ < 1 := hBqρ
    have hBw_lt' : B * ‖z * (q : ℂ) ^ (j + 1)‖ ≤ B * q * ρ * q ^ j := by
      calc B * ‖z * (q : ℂ) ^ (j + 1)‖
          ≤ B * (ρ * q ^ (j + 1)) := mul_le_mul_of_nonneg_left hw_lt hB.le
        _ = B * q * ρ * q ^ j := by rw [pow_succ']; ring
    have hs_b : Summable fun m : ℕ ↦ ‖b m * (z * (q : ℂ) ^ (j + 1)) ^ m‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (summable_geometric_of_lt_one (by positivity) hBw_lt)
      rw [norm_mul, norm_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (hb m) (pow_nonneg (norm_nonneg _) m)
    have hshift_b : b_fn (z * (q : ℂ) ^ (j + 1)) - 1 =
        ∑' m : ℕ, b (m + 1) * (z * (q : ℂ) ^ (j + 1)) ^ (m + 1) := by
      dsimp only [b_fn]
      rw [hs_b.of_norm.tsum_eq_zero_add, pow_zero, mul_one, hb0, add_comm 1, add_sub_cancel_right]
    have hs_tail : Summable fun m : ℕ ↦ (B * ‖z * (q : ℂ) ^ (j + 1)‖) ^ (m + 1) :=
      (summable_geometric_of_lt_one (by positivity) hBw_lt).comp_injective Nat.succ_injective
    have hs_tail_norm : Summable fun m : ℕ ↦ ‖b (m + 1) * (z * (q : ℂ) ^ (j + 1)) ^ (m + 1)‖ :=
      hs_b.comp_injective Nat.succ_injective
    rw [hshift_b]
    calc ‖∑' m : ℕ, b (m + 1) * (z * (q : ℂ) ^ (j + 1)) ^ (m + 1)‖
        ≤ ∑' m : ℕ, ‖b (m + 1) * (z * (q : ℂ) ^ (j + 1)) ^ (m + 1)‖ :=
          norm_tsum_le_tsum_norm hs_tail_norm
      _ ≤ ∑' m : ℕ, (B * ‖z * (q : ℂ) ^ (j + 1)‖) ^ (m + 1) := by
          refine hs_tail_norm.tsum_le_tsum (fun m ↦ ?_) hs_tail
          rw [norm_mul, norm_pow, mul_pow]
          exact mul_le_mul_of_nonneg_right (hb (m + 1)) (pow_nonneg (norm_nonneg _) _)
      _ = (B * ‖z * (q : ℂ) ^ (j + 1)‖) * ∑' m : ℕ, (B * ‖z * (q : ℂ) ^ (j + 1)‖) ^ m := by
          rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by rw [pow_succ']
      _ = B * ‖z * (q : ℂ) ^ (j + 1)‖ / (1 - B * ‖z * (q : ℂ) ^ (j + 1)‖) := by
          rw [tsum_geometric_of_lt_one (by positivity) hBw_lt, div_eq_mul_inv]
      _ ≤ (B * q * ρ * q ^ j) / (1 - B * q * ρ) := by
          refine div_le_div₀ (by positivity) hBw_lt' (sub_pos.mpr hBqρ) ?_
          linarith [show B * ‖z * (q : ℂ) ^ (j + 1)‖ ≤ B * q * ρ by
            calc B * ‖z * (q : ℂ) ^ (j + 1)‖ ≤ B * (ρ * q ^ (j + 1)) :=
                  mul_le_mul_of_nonneg_left hw_lt hB.le
              _ ≤ B * (ρ * q) := by gcongr
              _ = B * q * ρ := by ring]
      _ = B * q * ρ / (1 - B * q * ρ) * q ^ j := by ring
  · refine (hb_cont.comp (continuous_id.mul continuous_const).continuousOn fun z hz ↦ ?_).sub
      continuousOn_const
    have hz' := hSU hz
    rw [Metric.mem_ball, dist_zero_right] at hz' ⊢
    calc ‖z * (q : ℂ) ^ (j + 1)‖
        = ‖z‖ * q ^ (j + 1) := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      _ ≤ ‖z‖ * q := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
          rw [pow_succ]
          exact mul_le_of_le_one_left hq0.le (pow_le_one₀ hq0.le hq1.le)
      _ < (B * q)⁻¹ * q := mul_lt_mul_of_pos_right hz' hq0
      _ = B⁻¹ := by rw [mul_inv]; field_simp [hq0.ne', hB.ne']

/-- Multipliability of the infinite product defining `betaProd` on `Metric.ball 0 (B * q)⁻¹`. -/
theorem multipliable_betaProd_terms {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hB : 0 < B)
    {b : ℕ → ℂ} (hb0 : b 0 = 1) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) {z : ℂ}
    (hz : ‖z‖ < (B * q)⁻¹) :
    Multipliable fun j : ℕ ↦ (∑' m : ℕ, b m * (z * (q : ℂ) ^ (j + 1)) ^ m) :=
  (hasProdLocallyUniformlyOn_betaProd hq0 hq1 hB hb0 hb
    ).multipliableLocallyUniformlyOn.multipliable
    (by rw [Metric.mem_ball, dist_zero_right]; exact hz)

/-- Complex differentiability of `betaProd` on `Metric.ball 0 (B * q)⁻¹`. -/
theorem differentiableOn_betaProd {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hB : 0 < B)
    {b : ℕ → ℂ} (hb0 : b 0 = 1) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) :
    DifferentiableOn ℂ (betaProd (q : ℂ) (fun w ↦ ∑' m : ℕ, b m * w ^ m))
      (Metric.ball 0 (B * q)⁻¹) := by
  set b_fn := fun w : ℂ ↦ ∑' m : ℕ, b m * w ^ m
  have hb_diff : DifferentiableOn ℂ b_fn (Metric.ball 0 B⁻¹) :=
    (analyticOnNhd_of_norm_le_geom (M := 1) zero_le_one hB
      (fun m ↦ by simpa using hb m)).differentiableOn
  refine (hasProdLocallyUniformlyOn_betaProd hq0 hq1 hB hb0 hb).differentiableOn
    (.of_forall fun s ↦ ?_) isOpen_ball
  have hj : ∀ j : ℕ, DifferentiableOn ℂ (fun z : ℂ ↦ b_fn (z * (q : ℂ) ^ (j + 1)))
      (Metric.ball 0 (B * q)⁻¹) := fun j ↦
    hb_diff.comp (differentiableOn_id.mul (differentiableOn_const _)) fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      calc ‖z‖ * q ^ (j + 1) ≤ ‖z‖ * q := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
            rw [pow_succ]
            exact mul_le_of_le_one_left hq0.le (pow_le_one₀ hq0.le hq1.le)
        _ < (B * q)⁻¹ * q := mul_lt_mul_of_pos_right hz hq0
        _ = B⁻¹ := by rw [mul_inv]; field_simp [hq0.ne', hB.ne']
  have hprod : DifferentiableOn ℂ (fun z : ℂ ↦ ∏ j ∈ s, b_fn (z * (q : ℂ) ^ (j + 1)))
      (Metric.ball 0 (B * q)⁻¹) := by
    induction s using Finset.induction_on with
    | empty => simp [differentiableOn_const]
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hj a).mul ih
  simpa only [Finset.prod_fn] using hprod

/-- Analyticity of `betaProd` on `Metric.ball 0 (B * q)⁻¹`. -/
theorem analyticOnNhd_betaProd {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hB : 0 < B)
    {b : ℕ → ℂ} (hb0 : b 0 = 1) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) :
    AnalyticOnNhd ℂ (betaProd (q : ℂ) (fun w ↦ ∑' m : ℕ, b m * w ^ m))
      (Metric.ball 0 (B * q)⁻¹) :=
  (differentiableOn_betaProd hq0 hq1 hB hb0 hb).analyticOnNhd isOpen_ball

private lemma tprod_eq_zero_mul_shift {g : ℕ → ℂ} (hg : Multipliable fun j ↦ g (j + 1)) :
    ∏' j : ℕ, g j = g 0 * ∏' j : ℕ, g (j + 1) :=
  tprod_eq_zero_mul' hg

/-- Functional equation $\beta(z / q) = b(z) \beta(z)$ for $\|z\| < B^{-1}$. -/
theorem betaProd_div_q {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hB : 0 < B) {b : ℕ → ℂ}
    (hb0 : b 0 = 1) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) {z : ℂ} (hz : ‖z‖ < B⁻¹) :
    let b_fn := fun w : ℂ ↦ ∑' m : ℕ, b m * w ^ m
    betaProd (q : ℂ) b_fn (z / (q : ℂ)) = b_fn z * betaProd (q : ℂ) b_fn z := by
  intro b_fn
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hz_ball : ‖z‖ < (B * q)⁻¹ := by
    refine hz.trans_le ?_
    rw [mul_inv, le_mul_iff_one_le_right (inv_pos.mpr hB)]
    exact (one_le_inv₀ hq0).mpr hq1.le
  have hm2 : Multipliable fun j : ℕ ↦ b_fn (z * (q : ℂ) ^ (j + 1)) :=
    multipliable_betaProd_terms hq0 hq1 hB hb0 hb hz_ball
  rw [betaProd_def, betaProd_def]
  have heq : (fun j : ℕ ↦ b_fn (z / (q : ℂ) * (q : ℂ) ^ (j + 1))) =
      fun j : ℕ ↦ b_fn (z * (q : ℂ) ^ j) := by
    ext j; congr 1; rw [pow_succ]; field_simp [hq_ne]
  rw [heq]
  have hmul := tprod_eq_zero_mul_shift (g := fun j ↦ b_fn (z * (q : ℂ) ^ j)) hm2
  rw [pow_zero, mul_one] at hmul
  exact hmul

/-- Power-series identity $\beta(z) = \sum_{n=0}^\infty \beta_n z^n$ on
`Metric.ball 0 (B * q)⁻¹`. -/
theorem betaProd_eq_tsum_betaCoeff {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hB : 0 < B)
    {b : ℕ → ℂ} (hb0 : b 0 = 1) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) {z : ℂ}
    (hz : ‖z‖ < (B * q)⁻¹) :
    betaProd (q : ℂ) (fun w ↦ ∑' m : ℕ, b m * w ^ m) z =
      ∑' n : ℕ, betaCoeff (q : ℂ) b n * z ^ n := by
  set b_fn := fun w : ℂ ↦ ∑' m : ℕ, b m * w ^ m
  set g := fun w : ℂ ↦ ∑' n : ℕ, betaCoeff (q : ℂ) b n * w ^ n
  have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hq_norm_C : ‖(q : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqpi_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_self_pos hq0.le hq1
  set M_β := (TauCeti.qPochhammerInf q q)⁻¹
  have hM_β : 0 ≤ M_β := inv_nonneg.mpr hqpi_pos.le
  have hbeta_le : ∀ n : ℕ, ‖betaCoeff (q : ℂ) b n‖ ≤ M_β * (B * q) ^ n := fun n ↦ by
    refine (norm_betaCoeff_le hq0 hq1 hB hb n).trans ?_
    rw [div_eq_mul_inv, mul_comm ((B * q) ^ n)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hqpi_pos (qPochhammer_self_inf_le hq0.le hq1 n))
      (pow_nonneg (by positivity) n)
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 (B * q)⁻¹) :=
    analyticOnNhd_of_norm_le_geom hM_β (mul_pos hB hq0) hbeta_le
  have hg_cont0 : ContinuousAt g 0 :=
    (hg_an 0 (Metric.mem_ball_self (inv_pos.mpr (mul_pos hB hq0)))).continuousAt
  have hg_zero : g 0 = 1 := by
    dsimp only [g]
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]
    simp [betaCoeff_zero]
  have hg_summ :
      ∀ {w : ℂ}, ‖w‖ < (B * q)⁻¹ → Summable fun n : ℕ ↦ ‖betaCoeff (q : ℂ) b n * w ^ n‖ := by
    intro w hw
    have hBqw : B * q * ‖w‖ < 1 := by
      rw [inv_eq_one_div, lt_div_iff₀ (mul_pos hB hq0)] at hw; linarith
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hBqw).mul_left M_β)
    rw [norm_mul, norm_pow, mul_pow]
    calc ‖betaCoeff (q : ℂ) b n‖ * ‖w‖ ^ n
        ≤ M_β * (B * q) ^ n * ‖w‖ ^ n :=
          mul_le_mul_of_nonneg_right (hbeta_le n) (pow_nonneg (norm_nonneg w) n)
      _ = M_β * ((B * q) ^ n * ‖w‖ ^ n) := by ring
  have hg_func : ∀ {w : ℂ}, ‖w‖ < B⁻¹ → g (w / (q : ℂ)) = b_fn w * g w := by
    intro w hw
    have hw_ball : ‖w‖ < (B * q)⁻¹ := by
      refine hw.trans_le ?_
      rw [mul_inv, le_mul_iff_one_le_right (inv_pos.mpr hB)]
      exact (one_le_inv₀ hq0).mpr hq1.le
    have hwq_ball : ‖w / (q : ℂ)‖ < (B * q)⁻¹ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hq0.le, div_eq_mul_inv, mul_inv]
      exact mul_lt_mul_of_pos_right hw (inv_pos.mpr hq0)
    have hs_b : Summable fun m : ℕ ↦ ‖b m * w ^ m‖ := by
      have hBw : B * ‖w‖ < 1 := by
        rw [inv_eq_one_div, lt_div_iff₀ hB] at hw; linarith
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (summable_geometric_of_lt_one (by positivity) hBw)
      rw [norm_mul, norm_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (hb m) (pow_nonneg (norm_nonneg w) m)
    have hs_g := hg_summ hw_ball
    have hs_gq := hg_summ hwq_ball
    have hcp := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs_g hs_b
    have hcp_s : Summable fun n : ℕ ↦
        ∑ k ∈ Finset.range (n + 1), betaCoeff (q : ℂ) b k * w ^ k * (b (n - k) * w ^ (n - k)) :=
      (summable_norm_sum_mul_range_of_summable_norm hs_g hs_b).of_norm
    have h_eq : g (w / (q : ℂ)) - b_fn w * g w = 0 := by
      have h1 : g (w / (q : ℂ)) = betaCoeff (q : ℂ) b 0 +
          ∑' n : ℕ, betaCoeff (q : ℂ) b (n + 1) * (w / (q : ℂ)) ^ (n + 1) := by
        dsimp only [g]
        simpa only [pow_zero, mul_one] using hs_gq.of_norm.tsum_eq_zero_add
      have h2 : b_fn w * g w = betaCoeff (q : ℂ) b 0 * b 0 +
          ∑' n : ℕ, ∑ k ∈ Finset.range (n + 2),
            betaCoeff (q : ℂ) b k * w ^ k * (b (n + 1 - k) * w ^ (n + 1 - k)) := by
        dsimp only [b_fn, g]
        rw [mul_comm (∑' m, b m * w ^ m), hcp, hcp_s.tsum_eq_zero_add]
        simp
      rw [h1, h2, hb0, mul_one]
      have hsub_tsum :
          (∑' n : ℕ, betaCoeff (q : ℂ) b (n + 1) * (w / (q : ℂ)) ^ (n + 1)) -
            (∑' n : ℕ, ∑ k ∈ Finset.range (n + 2),
              betaCoeff (q : ℂ) b k * w ^ k * (b (n + 1 - k) * w ^ (n + 1 - k))) =
          ∑' n : ℕ, (betaCoeff (q : ℂ) b (n + 1) * (w / (q : ℂ)) ^ (n + 1) -
            ∑ k ∈ Finset.range (n + 2),
              betaCoeff (q : ℂ) b k * w ^ k * (b (n + 1 - k) * w ^ (n + 1 - k))) :=
        ((hs_gq.of_norm.comp_injective Nat.succ_injective).tsum_sub
          (hcp_s.comp_injective Nat.succ_injective)).symm
      rw [add_sub_add_left_eq_sub, hsub_tsum]
      have hterm : ∀ n : ℕ,
          betaCoeff (q : ℂ) b (n + 1) * (w / (q : ℂ)) ^ (n + 1) -
            ∑ k ∈ Finset.range (n + 2),
              betaCoeff (q : ℂ) b k * w ^ k * (b (n + 1 - k) * w ^ (n + 1 - k)) = 0 := by
        intro n
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hb0, mul_one, betaCoeff_succ]
        have h1q : (1 : ℂ) - (q : ℂ) ^ (n + 1) ≠ 0 := by
          have hpos : 0 < 1 - q ^ (n + 1) :=
            sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n))
          intro h
          have h' : ((1 - q ^ (n + 1) : ℝ) : ℂ) = 0 := by simpa using h
          exact hpos.ne' (Complex.ofReal_eq_zero.mp h')
        have hqpow : (q : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hq_ne
        have hsum_w :
            (∑ k ∈ Finset.range (n + 1),
              betaCoeff (q : ℂ) b k * w ^ k * (b (n + 1 - k) * w ^ (n + 1 - k))) =
            (∑ k ∈ Finset.range (n + 1), betaCoeff (q : ℂ) b k * b (n + 1 - k)) *
              w ^ (n + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_le : k ≤ n + 1 := Nat.le_of_lt (Finset.mem_range.mp hk)
          calc betaCoeff (q : ℂ) b k * w ^ k * (b (n + 1 - k) * w ^ (n + 1 - k))
              = betaCoeff (q : ℂ) b k * b (n + 1 - k) * (w ^ k * w ^ (n + 1 - k)) := by ring
            _ = betaCoeff (q : ℂ) b k * b (n + 1 - k) * w ^ (n + 1) := by
                rw [← pow_add, Nat.add_sub_of_le hk_le]
        rw [hsum_w, div_pow]
        field_simp [h1q, hqpow]
        ring
      simp_rw [hterm, tsum_zero]
    exact sub_eq_zero.mp h_eq
  have h_iter : ∀ N : ℕ,
      g z = g (z * (q : ℂ) ^ N) * ∏ j ∈ Finset.range N, b_fn (z * (q : ℂ) ^ (j + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, Finset.prod_range_succ]
      have hzN1_norm : ‖z * (q : ℂ) ^ (N + 1)‖ < B⁻¹ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        calc ‖z‖ * q ^ (N + 1) ≤ ‖z‖ * q := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
              rw [pow_succ]
              exact mul_le_of_le_one_left hq0.le (pow_le_one₀ hq0.le hq1.le)
          _ < (B * q)⁻¹ * q := mul_lt_mul_of_pos_right hz hq0
          _ = B⁻¹ := by rw [mul_inv]; field_simp [hq0.ne', hB.ne']
      have hstep := hg_func hzN1_norm
      have hdiv_eq : z * (q : ℂ) ^ (N + 1) / (q : ℂ) = z * (q : ℂ) ^ N := by
        rw [pow_succ]; field_simp [hq_ne]
      rw [hdiv_eq] at hstep
      rw [hstep]
      ring
  have hz_pow_lim : Tendsto (fun N : ℕ ↦ z * (q : ℂ) ^ N) atTop (nhds 0) := by
    simpa using
      (tendsto_const_nhds (x := z)).mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq_norm_C)
  have hg_lim : Tendsto (fun N : ℕ ↦ g (z * (q : ℂ) ^ N)) atTop (nhds 1) := by
    rw [← hg_zero]
    exact hg_cont0.tendsto.comp hz_pow_lim
  have hprod_lim : Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, b_fn (z * (q : ℂ) ^ (j + 1)))
      atTop (nhds (betaProd (q : ℂ) b_fn z)) := by
    rw [betaProd_def]
    exact (multipliable_betaProd_terms hq0 hq1 hB hb0 hb hz).hasProd.tendsto_prod_nat
  have h_const : Tendsto (fun _ : ℕ ↦ g z) atTop (nhds (1 * betaProd (q : ℂ) b_fn z)) :=
    (hg_lim.mul hprod_lim).congr fun N ↦ (h_iter N).symm
  rw [one_mul] at h_const
  exact (tendsto_const_nhds_iff.mp h_const).symm

/-- Geometric upper bound on `alphaCoeff`: there exists `K > 0` such that
`‖alphaCoeff (q : ℂ) a b n‖ ≤ K ^ n` for all `n`. -/
theorem norm_alphaCoeff_le {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 < A) (hB : 0 < B)
    {a b : ℕ → ℂ} (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ‖alphaCoeff (q : ℂ) a b n‖ ≤ K ^ n := by
  have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hqpi_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_self_pos hq0.le hq1
  set C := max A B
  have hC : 0 < C := lt_max_iff.mpr (Or.inl hA)
  set r := 1 + q / C
  have hr : 0 < r := by positivity
  set M_d := max 1 (r * Real.exp (r * q / (1 - q)) / TauCeti.qPochhammerInf q q)
  have hM_d_ge1 : 1 ≤ M_d := le_max_left _ _
  have hM_d_pos : 0 < M_d := lt_of_lt_of_le zero_lt_one hM_d_ge1
  set R_d := C * q ^ 2
  have hR_d_pos : 0 < R_d := mul_pos hC (sq_pos_of_pos hq0)
  have hd_bound : ∀ k : ℕ, ‖dCoeff (q : ℂ) a b k‖ ≤ M_d * R_d ^ k := by
    intro k
    cases k with
    | zero => simpa [dCoeff_zero] using hM_d_ge1
    | succ k =>
      have hdk := norm_dCoeff_succ_le hq0 hq1 hA hB ha hb k
      refine hdk.trans ?_
      have hqp_num : TauCeti.qPochhammer (-r * q) q k ≤ Real.exp (r * q / (1 - q)) := by
        have hle := QCalculus.norm_qPochhammer_le_exp (-r * q) hq_norm k
        have hnn : 0 ≤ TauCeti.qPochhammer (-r * q) q k :=
          (TauCeti.qPochhammer_pos (by nlinarith) hq0.le hq1.le k).le
        rw [Real.norm_of_nonneg hnn, norm_mul, norm_neg, Real.norm_of_nonneg hr.le,
          Real.norm_of_nonneg hq0.le] at hle
        exact hle
      have hqp_den : TauCeti.qPochhammerInf q q ≤ TauCeti.qPochhammer q q (k + 1) :=
        qPochhammer_self_inf_le hq0.le hq1 (k + 1)
      have hpow_eq : q ^ (2 * (k + 1)) * C ^ (k + 1) = R_d ^ (k + 1) := by
        dsimp only [R_d]
        rw [mul_pow, ← pow_mul, mul_comm 2 (k + 1), mul_comm (C ^ (k + 1))]
      calc r * q ^ (2 * (k + 1)) * C ^ (k + 1) * TauCeti.qPochhammer (-r * q) q k /
              TauCeti.qPochhammer q q (k + 1)
          = (r * TauCeti.qPochhammer (-r * q) q k / TauCeti.qPochhammer q q (k + 1)) *
              (q ^ (2 * (k + 1)) * C ^ (k + 1)) := by ring
        _ ≤ (r * Real.exp (r * q / (1 - q)) / TauCeti.qPochhammerInf q q) * R_d ^ (k + 1) := by
            rw [hpow_eq]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR_d_pos.le _)
            exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hqp_num hr.le)
              hqpi_pos hqp_den
        _ ≤ M_d * R_d ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hR_d_pos.le _)
  set M_β := max 1 (TauCeti.qPochhammerInf q q)⁻¹
  have hM_β_ge1 : 1 ≤ M_β := le_max_left _ _
  set M_p := M_d ^ 2
  have hM_p_ge1 : 1 ≤ M_p := one_le_pow₀ hM_d_ge1
  set R := max 1 (max (B * q ^ 2) (2 * R_d))
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hbeta_bound : ∀ n : ℕ, ‖betaCoeff (q : ℂ) b n * (q : ℂ) ^ n‖ ≤ M_β * R ^ n := by
    intro n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    refine (mul_le_mul_of_nonneg_right (norm_betaCoeff_le hq0 hq1 hB hb n)
      (pow_nonneg hq0.le n)).trans ?_
    have hBq2 : B * q ^ 2 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    calc (B * q) ^ n / TauCeti.qPochhammer q q n * q ^ n
        = (TauCeti.qPochhammer q q n)⁻¹ * (B * q ^ 2) ^ n := by
          rw [mul_pow, mul_pow, div_eq_mul_inv]; ring
      _ ≤ M_β * R ^ n := by
          refine mul_le_mul ((inv_anti₀ hqpi_pos (qPochhammer_self_inf_le hq0.le hq1 n)).trans
            (le_max_right _ _)) (pow_le_pow_left₀ (by positivity) hBq2 n)
            (pow_nonneg (by positivity) n) (by positivity)
  have hp_bound : ∀ r' : ℕ,
      ‖∑ k ∈ Finset.range (r' + 1),
          dCoeff (q : ℂ) a b k * dCoeff (q : ℂ) a b (r' - k) * (q : ℂ) ^ k‖ ≤ M_p * R ^ r' := by
    intro r'
    refine (norm_sum_le _ _).trans ?_
    have h2R_d : 2 * R_d ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    calc ∑ k ∈ Finset.range (r' + 1),
            ‖dCoeff (q : ℂ) a b k * dCoeff (q : ℂ) a b (r' - k) * (q : ℂ) ^ k‖
        ≤ ∑ k ∈ Finset.range (r' + 1), M_p * R_d ^ r' := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
          calc ‖dCoeff (q : ℂ) a b k‖ * ‖dCoeff (q : ℂ) a b (r' - k)‖ * q ^ k
              ≤ (M_d * R_d ^ k) * (M_d * R_d ^ (r' - k)) * 1 := by
                gcongr
                · exact hd_bound k
                · exact hd_bound (r' - k)
                · exact pow_le_one₀ hq0.le hq1.le
            _ = M_p * R_d ^ r' := by
                dsimp only [M_p]
                rw [mul_one, mul_mul_mul_comm, ← sq, ← pow_add, Nat.add_sub_of_le hk_le]
      _ = ((r' + 1 : ℕ) : ℝ) * (M_p * R_d ^ r') := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ r' * (M_p * R_d ^ r') := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.lt_two_pow_self (n := r')
      _ = M_p * (2 * R_d) ^ r' := by rw [mul_pow]; ring
      _ ≤ M_p * R ^ r' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2R_d r') (by positivity)
  set K := R * (2 * M_β + 4 * M_p + 2)
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun n ↦ ?_⟩
  have hRK_pos : 0 < R / K := div_pos hR_pos hK_pos
  have hRK_le : R / K ≤ 1 / (2 * M_β + 4 * M_p + 2) := by
    dsimp only [K]
    rw [div_mul_eq_div_div, div_self hR_pos.ne', one_div]
  have hRK_le_half : R / K ≤ 1 / 2 :=
    hRK_le.trans (one_div_le_one_div_of_le zero_lt_two (by linarith))
  have hRK_lt1 : R / K < 1 := hRK_le_half.trans_lt (by norm_num)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [alphaCoeff_zero]
    | succ n =>
      rw [alphaCoeff_succ]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖betaCoeff (q : ℂ) b (n + 1) * (q : ℂ) ^ (n + 1)‖ ≤ (1 / 2) * K ^ (n + 1) := by
        refine (hbeta_bound (n + 1)).trans ?_
        have hpow_le : (R / K) ^ (n + 1) ≤ R / K := by
          rw [pow_succ]
          exact mul_le_of_le_one_left hRK_pos.le (pow_le_one₀ hRK_pos.le hRK_lt1.le)
        have hMβ_le : M_β * (R / K) ≤ 1 / 2 := by
          calc M_β * (R / K) ≤ M_β * (1 / (2 * M_β + 4 * M_p + 2)) :=
                mul_le_mul_of_nonneg_left hRK_le (by positivity)
            _ ≤ M_β * (1 / (2 * M_β)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact one_div_le_one_div_of_le (by positivity) (by linarith)
            _ = 1 / 2 := by field_simp [(by positivity : M_β ≠ 0)]
        calc M_β * R ^ (n + 1)
            = M_β * (R / K) ^ (n + 1) * K ^ (n + 1) := by
              rw [div_pow]; field_simp [hK_pos.ne']
          _ ≤ M_β * (R / K) * K ^ (n + 1) := by gcongr
          _ ≤ (1 / 2) * K ^ (n + 1) := by gcongr
      have h2 :
          ‖∑ m ∈ Finset.range (n + 1), alphaCoeff (q : ℂ) a b m *
              ∑ k ∈ Finset.range (n + 2 - m),
                dCoeff (q : ℂ) a b k * dCoeff (q : ℂ) a b (n + 1 - m - k) * (q : ℂ) ^ k‖ ≤
            (1 / 2) * K ^ (n + 1) := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ m ∈ Finset.range (n + 1),
            ‖alphaCoeff (q : ℂ) a b m * ∑ k ∈ Finset.range (n + 2 - m),
                dCoeff (q : ℂ) a b k * dCoeff (q : ℂ) a b (n + 1 - m - k) * (q : ℂ) ^ k‖ ≤
              K ^ (n + 1) * M_p * ((R / K) * (1 / 2 : ℝ) ^ (n - m)) := by
          intro m hm
          have hm_lt : m < n + 1 := Finset.mem_range.mp hm
          have hsub : n + 2 - m = (n + 1 - m) + 1 := by omega
          have hsub1 : n + 1 - m = (n - m) + 1 := by omega
          rw [norm_mul, hsub]
          calc ‖alphaCoeff (q : ℂ) a b m‖ *
                  ‖∑ k ∈ Finset.range ((n + 1 - m) + 1),
                    dCoeff (q : ℂ) a b k * dCoeff (q : ℂ) a b (n + 1 - m - k) * (q : ℂ) ^ k‖
              ≤ K ^ m * (M_p * R ^ (n + 1 - m)) :=
                mul_le_mul (ih m hm_lt) (hp_bound (n + 1 - m)) (norm_nonneg _)
                  (pow_nonneg hK_pos.le m)
            _ = K ^ (n + 1) * M_p * (R / K) ^ (n + 1 - m) := by
                have hK_split : K ^ (n + 1) = K ^ m * K ^ (n + 1 - m) := by
                  rw [← pow_add]; congr 1; omega
                rw [div_pow, hK_split]
                field_simp [hK_pos.ne']
            _ ≤ K ^ (n + 1) * M_p * ((R / K) * (1 / 2 : ℝ) ^ (n - m)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [hsub1, pow_succ']
                refine mul_le_mul_of_nonneg_left ?_ hRK_pos.le
                exact pow_le_pow_left₀ hRK_pos.le hRK_le_half (n - m)
        have hgeom_sum : ∑ m ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (n - m) ≤ 2 := by
          have href :
              ∑ m ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (n - m) =
                ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j := by
            rw [← Finset.sum_range_reflect (fun j ↦ (1 / 2 : ℝ) ^ j) (n + 1)]
            refine Finset.sum_congr rfl fun m _ ↦ rfl
          rw [href, geom_sum_eq (by norm_num)]
          have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
          have hgeom_eq : ((1 / 2 : ℝ) ^ (n + 1) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (n + 1) := by ring
          rw [hgeom_eq]
          linarith
        have hMp_le : 2 * M_p * (R / K) ≤ 1 / 2 := by
          calc 2 * M_p * (R / K) ≤ 2 * M_p * (1 / (2 * M_β + 4 * M_p + 2)) :=
                mul_le_mul_of_nonneg_left hRK_le (by positivity)
            _ ≤ 2 * M_p * (1 / (4 * M_p)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact one_div_le_one_div_of_le (by positivity) (by linarith)
            _ = 1 / 2 := by field_simp [(by positivity : M_p ≠ 0)]; norm_num
        calc ∑ m ∈ Finset.range (n + 1),
                ‖alphaCoeff (q : ℂ) a b m * ∑ k ∈ Finset.range (n + 2 - m),
                    dCoeff (q : ℂ) a b k * dCoeff (q : ℂ) a b (n + 1 - m - k) * (q : ℂ) ^ k‖
            ≤ ∑ m ∈ Finset.range (n + 1), K ^ (n + 1) * M_p * ((R / K) * (1 / 2 : ℝ) ^ (n - m)) :=
              Finset.sum_le_sum hterm
          _ = K ^ (n + 1) *
                (M_p * (R / K) * ∑ m ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (n - m)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              ring
          _ ≤ K ^ (n + 1) * (M_p * (R / K) * 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK_pos.le _)
              exact mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
          _ = (2 * M_p * (R / K)) * K ^ (n + 1) := by ring
          _ ≤ (1 / 2) * K ^ (n + 1) :=
              mul_le_mul_of_nonneg_right hMp_le (pow_nonneg hK_pos.le _)
      linarith

/-- Coefficient product bound required for Theorem 6.1 (`RNbound0`, `RNboundC`):
$\exists M > 0, D > 0,\ \forall l,\ \sum_{m=0}^l |d_m \alpha_{l-m}| \le M D^l$. -/
theorem exists_bound_sum_dCoeff_mul_alphaCoeff {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hA : 0 < A) (hB : 0 < B) {a b : ℕ → ℂ} (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m)
    (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) :
    ∃ M > (0 : ℝ), ∃ D > (0 : ℝ), ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1), ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤
        M * D ^ l := by
  obtain ⟨K, hK_pos, hK⟩ := norm_alphaCoeff_le hq0 hq1 hA hB ha hb
  have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hqpi_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_self_pos hq0.le hq1
  set C := max A B
  have hC : 0 < C := lt_max_iff.mpr (Or.inl hA)
  set r := 1 + q / C
  have hr : 0 < r := by positivity
  set M_d := max 1 (r * Real.exp (r * q / (1 - q)) / TauCeti.qPochhammerInf q q)
  have hM_d_ge1 : 1 ≤ M_d := le_max_left _ _
  have hM_d_pos : 0 < M_d := lt_of_lt_of_le zero_lt_one hM_d_ge1
  set R_d := C * q ^ 2
  have hR_d_pos : 0 < R_d := mul_pos hC (sq_pos_of_pos hq0)
  have hd_bound : ∀ m : ℕ, ‖dCoeff (q : ℂ) a b m‖ ≤ M_d * R_d ^ m := by
    intro m
    cases m with
    | zero => simpa [dCoeff_zero] using hM_d_ge1
    | succ m =>
      have hdm := norm_dCoeff_succ_le hq0 hq1 hA hB ha hb m
      refine hdm.trans ?_
      have hqp_num : TauCeti.qPochhammer (-r * q) q m ≤ Real.exp (r * q / (1 - q)) := by
        have hle := QCalculus.norm_qPochhammer_le_exp (-r * q) hq_norm m
        have hnn : 0 ≤ TauCeti.qPochhammer (-r * q) q m :=
          (TauCeti.qPochhammer_pos (by nlinarith) hq0.le hq1.le m).le
        rw [Real.norm_of_nonneg hnn, norm_mul, norm_neg, Real.norm_of_nonneg hr.le,
          Real.norm_of_nonneg hq0.le] at hle
        exact hle
      have hqp_den : TauCeti.qPochhammerInf q q ≤ TauCeti.qPochhammer q q (m + 1) :=
        qPochhammer_self_inf_le hq0.le hq1 (m + 1)
      have hpow_eq : q ^ (2 * (m + 1)) * C ^ (m + 1) = R_d ^ (m + 1) := by
        dsimp only [R_d]
        rw [mul_pow, ← pow_mul, mul_comm 2 (m + 1), mul_comm (C ^ (m + 1))]
      calc r * q ^ (2 * (m + 1)) * C ^ (m + 1) * TauCeti.qPochhammer (-r * q) q m /
              TauCeti.qPochhammer q q (m + 1)
          = (r * TauCeti.qPochhammer (-r * q) q m / TauCeti.qPochhammer q q (m + 1)) *
              (q ^ (2 * (m + 1)) * C ^ (m + 1)) := by ring
        _ ≤ (r * Real.exp (r * q / (1 - q)) / TauCeti.qPochhammerInf q q) * R_d ^ (m + 1) := by
            rw [hpow_eq]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR_d_pos.le _)
            exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hqp_num hr.le)
              hqpi_pos hqp_den
        _ ≤ M_d * R_d ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hR_d_pos.le _)
  set R₀ := max R_d K
  have hR₀_pos : 0 < R₀ := lt_max_iff.mpr (Or.inr hK_pos)
  refine ⟨M_d, hM_d_pos, 2 * R₀, by positivity, fun l ↦ ?_⟩
  calc ∑ m ∈ Finset.range (l + 1), ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖
      ≤ ∑ m ∈ Finset.range (l + 1), M_d * R₀ ^ l := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_le : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [norm_mul]
        calc ‖dCoeff (q : ℂ) a b m‖ * ‖alphaCoeff (q : ℂ) a b (l - m)‖
            ≤ (M_d * R_d ^ m) * K ^ (l - m) :=
              mul_le_mul (hd_bound m) (hK (l - m)) (norm_nonneg _) (by positivity)
          _ ≤ (M_d * R₀ ^ m) * R₀ ^ (l - m) := by
              gcongr
              · exact le_max_left R_d K
              · exact le_max_right R_d K
          _ = M_d * R₀ ^ l := by
              rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hm_le]
    _ = ((l + 1 : ℕ) : ℝ) * (M_d * R₀ ^ l) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ l * (M_d * R₀ ^ l) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.lt_two_pow_self (n := l)
    _ = M_d * (2 * R₀) ^ l := by rw [mul_pow]; ring

/-- On a neighborhood of `0`, $\beta(qz) / (u(qz) u(z)) = \sum_{n=0}^\infty \alpha_n z^n$. -/
theorem betaProd_div_uSol_eq_tsum_alphaCoeff {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hA : 0 < A) (hB : 0 < B) {a b : ℕ → ℂ} (hb0 : b 0 = 1) (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m)
    (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) :
    let b_fn := fun w : ℂ ↦ ∑' m : ℕ, b m * w ^ m
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ Metric.ball (0 : ℂ) R,
      uSol (q : ℂ) a b ((q : ℂ) * z) ≠ 0 ∧ uSol (q : ℂ) a b z ≠ 0 ∧
      betaProd (q : ℂ) b_fn ((q : ℂ) * z) /
          (uSol (q : ℂ) a b ((q : ℂ) * z) * uSol (q : ℂ) a b z) =
        ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * z ^ n := by
  intro b_fn
  obtain ⟨K, hK_pos, hK⟩ := norm_alphaCoeff_le hq0 hq1 hA hB ha hb
  set C := max A B
  have hC : 0 < C := lt_max_iff.mpr (Or.inl hA)
  have hu_cont0 : ContinuousAt (uSol (q : ℂ) a b) 0 :=
    (analyticAt_uSol hq0 hq1 hA hB ha hb
      (by simpa using inv_pos.mpr (mul_pos hC (sq_pos_of_pos hq0)))).continuousAt
  have hu_ne_nhds : ∀ᶠ w in 𝓝 (0 : ℂ), uSol (q : ℂ) a b w ≠ 0 :=
    hu_cont0.eventually_ne (by rw [uSol_zero]; exact one_ne_zero)
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := Metric.eventually_nhds_iff_ball.mp hu_ne_nhds
  set R := min R₁ (min K⁻¹ (min (C * q ^ 2)⁻¹ (B * q ^ 2)⁻¹))
  have hR_pos : 0 < R := by positivity
  refine ⟨R, hR_pos, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz_R₁ : ‖z‖ < R₁ := hz.trans_le (min_le_left _ _)
  have hqz_le : ‖(q : ℂ) * z‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    exact mul_le_of_le_one_left (norm_nonneg z) hq1.le
  have hu_z : uSol (q : ℂ) a b z ≠ 0 :=
    hR₁ z (by rw [Metric.mem_ball, dist_zero_right]; exact hz_R₁)
  have hu_qz : uSol (q : ℂ) a b ((q : ℂ) * z) ≠ 0 :=
    hR₁ _ (by rw [Metric.mem_ball, dist_zero_right]; exact hqz_le.trans_lt hz_R₁)
  refine ⟨hu_qz, hu_z, ?_⟩
  have hz_K : ‖z‖ < K⁻¹ := hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hz_C : ‖z‖ < (C * q ^ 2)⁻¹ :=
    hz.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hz_B : ‖z‖ < (B * q ^ 2)⁻¹ :=
    hz.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hqz_B : ‖(q : ℂ) * z‖ < (B * q)⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    calc q * ‖z‖ < q * (B * q ^ 2)⁻¹ := mul_lt_mul_of_pos_left hz_B hq0
      _ = (B * q)⁻¹ := by rw [sq, mul_inv, mul_inv]; field_simp [hq0.ne', hB.ne']
  have hbeta_eq : betaProd (q : ℂ) b_fn ((q : ℂ) * z) =
      ∑' n : ℕ, betaCoeff (q : ℂ) b n * (q : ℂ) ^ n * z ^ n := by
    rw [betaProd_eq_tsum_betaCoeff hq0 hq1 hB hb0 hb hqz_B]
    refine tsum_congr fun n ↦ ?_
    rw [mul_pow]; ring
  have hsu0 : Summable fun n : ℕ ↦ ‖dCoeff (q : ℂ) a b n * z ^ n‖ :=
    summable_norm_dCoeff_mul_pow hq0 hq1 hA hB ha hb hz_C
  have hsuq : Summable fun n : ℕ ↦ ‖dCoeff (q : ℂ) a b n * ((q : ℂ) * z) ^ n‖ :=
    summable_norm_dCoeff_mul_pow hq0 hq1 hA hB ha hb (hqz_le.trans_lt hz_C)
  have hKz : K * ‖z‖ < 1 := by
    rw [inv_eq_one_div, lt_div_iff₀ hK_pos] at hz_K; linarith
  have hs_alpha : Summable fun n : ℕ ↦ ‖alphaCoeff (q : ℂ) a b n * z ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (by positivity) hKz)
    rw [norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (hK n) (pow_nonneg (norm_nonneg z) n)
  let p := fun r' : ℕ ↦
    ∑ k ∈ Finset.range (r' + 1), dCoeff (q : ℂ) a b k * dCoeff (q : ℂ) a b (r' - k) * (q : ℂ) ^ k
  have hu_prod :
      uSol (q : ℂ) a b ((q : ℂ) * z) * uSol (q : ℂ) a b z = ∑' r' : ℕ, p r' * z ^ r' := by
    rw [uSol_def, uSol_def, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsuq hsu0]
    refine tsum_congr fun r' ↦ ?_
    dsimp only [p]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_pow]
    calc dCoeff (q : ℂ) a b k * ((q : ℂ) ^ k * z ^ k) *
          (dCoeff (q : ℂ) a b (r' - k) * z ^ (r' - k))
        = dCoeff (q : ℂ) a b k * dCoeff (q : ℂ) a b (r' - k) * (q : ℂ) ^ k *
            (z ^ k * z ^ (r' - k)) := by ring
      _ = dCoeff (q : ℂ) a b k * dCoeff (q : ℂ) a b (r' - k) * (q : ℂ) ^ k * z ^ r' := by
          rw [← pow_add, Nat.add_sub_of_le hk_le]
  have hs_p : Summable fun r' : ℕ ↦ ‖p r' * z ^ r'‖ := by
    refine (summable_norm_sum_mul_range_of_summable_norm hsuq hsu0).congr fun r' ↦ ?_
    congr 1
    dsimp only [p]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_pow]
    calc dCoeff (q : ℂ) a b k * ((q : ℂ) ^ k * z ^ k) *
          (dCoeff (q : ℂ) a b (r' - k) * z ^ (r' - k))
        = dCoeff (q : ℂ) a b k * dCoeff (q : ℂ) a b (r' - k) * (q : ℂ) ^ k *
            (z ^ k * z ^ (r' - k)) := by ring
      _ = dCoeff (q : ℂ) a b k * dCoeff (q : ℂ) a b (r' - k) * (q : ℂ) ^ k * z ^ r' := by
          rw [← pow_add, Nat.add_sub_of_le hk_le]
  have hmul_eq :
      (∑' n : ℕ, alphaCoeff (q : ℂ) a b n * z ^ n) *
          (uSol (q : ℂ) a b ((q : ℂ) * z) * uSol (q : ℂ) a b z) =
        betaProd (q : ℂ) b_fn ((q : ℂ) * z) := by
    rw [hu_prod, hbeta_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs_alpha hs_p]
    refine tsum_congr fun n ↦ ?_
    have hcoeff_eq :
        (∑ m ∈ Finset.range (n + 1),
            alphaCoeff (q : ℂ) a b m * z ^ m * (p (n - m) * z ^ (n - m))) =
          betaCoeff (q : ℂ) b n * (q : ℂ) ^ n * z ^ n := by
      have hsum_z :
          (∑ m ∈ Finset.range (n + 1),
              alphaCoeff (q : ℂ) a b m * z ^ m * (p (n - m) * z ^ (n - m))) =
            (∑ m ∈ Finset.range (n + 1), alphaCoeff (q : ℂ) a b m * p (n - m)) * z ^ n := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        calc alphaCoeff (q : ℂ) a b m * z ^ m * (p (n - m) * z ^ (n - m))
            = alphaCoeff (q : ℂ) a b m * p (n - m) * (z ^ m * z ^ (n - m)) := by ring
          _ = alphaCoeff (q : ℂ) a b m * p (n - m) * z ^ n := by
              rw [← pow_add, Nat.add_sub_of_le hm_le]
      rw [hsum_z]
      congr 1
      cases n with
      | zero => simp [p, alphaCoeff_zero, betaCoeff_zero]
      | succ n =>
        rw [Finset.sum_range_succ, Nat.sub_self]
        have hp0 : p 0 = 1 := by simp [p]
        rw [hp0, mul_one, alphaCoeff_succ]
        have hsub : ∀ m ∈ Finset.range (n + 1), n + 2 - m = (n + 1 - m) + 1 := fun m hm ↦ by
          have := Finset.mem_range.mp hm; omega
        have hsum_eq :
            ∑ m ∈ Finset.range (n + 1), alphaCoeff (q : ℂ) a b m * p (n + 1 - m) =
              ∑ m ∈ Finset.range (n + 1), alphaCoeff (q : ℂ) a b m *
                ∑ k ∈ Finset.range (n + 2 - m),
                  dCoeff (q : ℂ) a b k * dCoeff (q : ℂ) a b (n + 1 - m - k) * (q : ℂ) ^ k := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          dsimp only [p]
          rw [hsub m hm]
        rw [hsum_eq]
        ring
    exact hcoeff_eq
  exact div_eq_of_eq_mul (mul_ne_zero hu_qz hu_z) hmul_eq.symm

/-- Wronskian-to-$\alpha$-series identity `\eqref{talpha}`:
$y(qz) / u(qz) + z q^2 y(z) / u(z) = \beta(qz) / (u(qz) u(z)) = \sum_{n=0}^\infty \alpha_n z^n$. -/
theorem wronskian_uSol_div_eq_tsum_alphaCoeff {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hA : 0 < A) (hB : 0 < B) {a b : ℕ → ℂ} (hb0 : b 0 = 1) (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m)
    (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) :
    let b_fn := fun w : ℂ ↦ ∑' m : ℕ, b m * w ^ m
    ∃ R : ℝ, 0 < R ∧ ∀ {y : ℂ → ℂ} {z : ℂ}, z ∈ Metric.ball (0 : ℂ) R →
      y ((q : ℂ) * z) * uSol (q : ℂ) a b z +
          ((q : ℂ) * z) * (q : ℂ) * y z * uSol (q : ℂ) a b ((q : ℂ) * z) =
        betaProd (q : ℂ) b_fn ((q : ℂ) * z) →
      y ((q : ℂ) * z) / uSol (q : ℂ) a b ((q : ℂ) * z) +
          z * (q : ℂ) ^ 2 * y z / uSol (q : ℂ) a b z =
        ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * z ^ n := by
  intro b_fn
  obtain ⟨R, hR_pos, hR⟩ := betaProd_div_uSol_eq_tsum_alphaCoeff hq0 hq1 hA hB hb0 ha hb
  refine ⟨R, hR_pos, fun {y z} hz hW ↦ ?_⟩
  obtain ⟨hu_qz, hu_z, hbeta⟩ := hR z hz
  rw [← hbeta, ← hW]
  field_simp [hu_qz, hu_z]

/-- Verification of `\eqref{vnequation}` $\implies$ Wronskian identity at `w`:
if $v_n(qw) + w q^2 v_n(w) = w^n$ and $y(x) = u(x) \sum_{n=0}^\infty \alpha_n v_n(x)$, then
$y(qw) u(w) + w q^2 y(w) u(qw) = \beta(qw)$. -/
theorem vnexpansion_satisfies_wronskian {q : ℂ} {u y b_fn : ℂ → ℂ} {alpha : ℕ → ℂ}
    {v : ℕ → ℂ → ℂ} {w : ℂ}
    (hv : ∀ n : ℕ, v n (q * w) + w * q ^ 2 * v n w = w ^ n)
    (hs1 : Summable fun n : ℕ ↦ alpha n * v n (q * w))
    (hs2 : Summable fun n : ℕ ↦ alpha n * v n w)
    (hy1 : y (q * w) = u (q * w) * ∑' n : ℕ, alpha n * v n (q * w))
    (hy2 : y w = u w * ∑' n : ℕ, alpha n * v n w)
    (hbeta : betaProd q b_fn (q * w) = u (q * w) * u w * ∑' n : ℕ, alpha n * w ^ n) :
    y (q * w) * u w + w * q ^ 2 * y w * u (q * w) = betaProd q b_fn (q * w) := by
  have hsum :
      (∑' n : ℕ, alpha n * v n (q * w)) + w * q ^ 2 * ∑' n : ℕ, alpha n * v n w =
        ∑' n : ℕ, alpha n * w ^ n := by
    rw [← hs2.tsum_mul_left, ← hs1.tsum_add (hs2.mul_left _)]
    refine tsum_congr fun n ↦ ?_
    linear_combination alpha n * hv n
  rw [hy1, hy2, hbeta, ← hsum]
  ring

/-- Reversal of the derivation (Section 5, L484): a convergent $v_n$-series expansion
$y(z) = u(z) \sum_{n=0}^\infty \alpha_n v_n(z)$ satisfies the canonical $q$-difference equation
$z y(z q^{-2}) + a(z) y(z q^{-1}) - b(z) y(z) = 0$. -/
theorem vnexpansion_satisfies_q_difference {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hA : 0 < A) (hB : 0 < B) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m)
    {y : ℂ → ℂ} {z : ℂ} (hzC : ‖z‖ < (max A B)⁻¹) (hzB : ‖z‖ < B⁻¹)
    (hW1 : y z * uSol (q : ℂ) a b (z * (q : ℂ)⁻¹) +
        z * (q : ℂ) * y (z * (q : ℂ)⁻¹) * uSol (q : ℂ) a b z =
      betaProd (q : ℂ) (fun w ↦ ∑' m : ℕ, b m * w ^ m) z)
    (hW2 : y (z * (q : ℂ)⁻¹) * uSol (q : ℂ) a b (z * (q : ℂ)⁻¹ ^ 2) +
        z * y (z * (q : ℂ)⁻¹ ^ 2) * uSol (q : ℂ) a b (z * (q : ℂ)⁻¹) =
      betaProd (q : ℂ) (fun w ↦ ∑' m : ℕ, b m * w ^ m) (z * (q : ℂ)⁻¹))
    (hu_ne : uSol (q : ℂ) a b (z * (q : ℂ)⁻¹) ≠ 0) :
    let a_fn := fun w : ℂ ↦ ∑' m : ℕ, a m * w ^ m
    let b_fn := fun w : ℂ ↦ ∑' m : ℕ, b m * w ^ m
    z * y (z * (q : ℂ)⁻¹ ^ 2) + a_fn z * y (z * (q : ℂ)⁻¹) - b_fn z * y z = 0 := by
  intro a_fn b_fn
  have hu_eq := uSol_satisfies_uequation hq0 hq1 hA hB ha0 ha hb hzC
  have hb_eq := betaProd_div_q hq0 hq1 hB hb0 hb hzB
  rw [div_eq_mul_inv] at hb_eq
  have hprod :
      uSol (q : ℂ) a b (z * (q : ℂ)⁻¹) *
          (z * y (z * (q : ℂ)⁻¹ ^ 2) + a_fn z * y (z * (q : ℂ)⁻¹) - b_fn z * y z) = 0 := by
    linear_combination hW2 - b_fn z * hW1 + hb_eq - y (z * (q : ℂ)⁻¹) * hu_eq
  exact (mul_eq_zero.mp hprod).resolve_left hu_ne

end Wronskian

end Papers.arxiv_2611_12688
