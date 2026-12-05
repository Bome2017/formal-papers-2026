/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, "Sharp multiplier estimates
   for the higher-order Schwarzian derivatives of the Koebe function", arXiv:2604.20326,
   https://arxiv.org/abs/2604.20326. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20326.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Explicit Higher-Order Schwarzian Formula for the Koebe Function (`arXiv:2604.20326`)

This module formalizes the Chu--Vandermonde identity, the explicit binomial and polynomial
formulas for the higher-order Schwarzian derivatives $S_\kappa^{[p, q]}(z)$ of the Koebe
function $\kappa(z) = z / (1 - z)^2$, the sharp pointwise upper bound `\eqref{key-ineq}`, and
the partial-fraction decomposition with lower bound used to prove the main sharp multiplier-norm
theorem under standard Lean axioms.

## Main declarations

* `lemma_m`, `lemma_m_real`: terminating Chu--Vandermonde identity (`\ref{lemma-m}`).
* `iteratedDeriv_log_one_sub_mul_left`: closed form for $\partial_z^p \log(1 - z w)$.
* `higherSchwarzianGen_koebeFun_eq_sum`, `higherSchwarzian_koebeFun_eq_binom_sum`: Leibniz-rule
  expansions of $G_\kappa^{[p, q]}(z, w)$ and $S_\kappa^{[p, q]}(z)$.
* `koebeSchwarzianPoly`, `koebeSchwarzianPoly_def`, `koebeSchwarzianCoeff_pos`,
  `koebeSchwarzianPoly_eq_binom_sum`: positivity of $C_d$ and the polynomial identity for $T_q$.
* `lemma_key_l`: explicit representation of $S_\kappa^{[p, q]}(z)$ (`\ref{key-l}`).
* `eval_koebeSchwarzianPoly_one`, `sum_koebeSchwarzianCoeff_eq`: evaluation $T_q(1) = (p+q-1)!/p!$.
* `koebe_higherSchwarzian_norm_le`, `koebe_higherSchwarzian_norm_le_all`: sharp pointwise
  estimate `\eqref{key-ineq}`.
* `koebe_higherSchwarzian_partialFrac`, `koebe_higherSchwarzian_norm_sq_lower`: partial-fraction
  decomposition in powers of $(1 - z^2)^{-1}$ and squared-norm lower bound.
-/

public section

noncomputable section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2604_20326

/-! ### Chu--Vandermonde identity (`\ref{lemma-m}`) -/

/-- **Chu--Vandermonde identity (`\ref{lemma-m}`)**: for `n : ℕ` and `a, c : ℂ` with
`(ascPochhammer ℂ m).eval c ≠ 0` for all `m ≤ n`,
`∑ m ∈ range (n + 1), (-n)_m * (a)_m / (m! * (c)_m) = (c - a)_n / (c)_n`. -/
theorem lemma_m (n : ℕ) (a c : ℂ)
    (hc : ∀ m : ℕ, m ≤ n → (ascPochhammer ℂ m).eval c ≠ 0) :
    ∑ m ∈ Finset.range (n + 1),
        (ascPochhammer ℂ m).eval (-(n : ℂ)) * (ascPochhammer ℂ m).eval a /
          ((m.factorial : ℂ) * (ascPochhammer ℂ m).eval c) =
      (ascPochhammer ℂ n).eval (c - a) / (ascPochhammer ℂ n).eval c :=
  Complex.sum_neg_nat_ascPochhammer_div_eq n a c (hc n le_rfl)

/-- Real specialization of the Chu--Vandermonde identity (`\ref{lemma-m}`). -/
theorem lemma_m_real (n : ℕ) (a c : ℝ)
    (hc : ∀ m : ℕ, m ≤ n → (ascPochhammer ℝ m).eval c ≠ 0) :
    ∑ m ∈ Finset.range (n + 1),
        (ascPochhammer ℝ m).eval (-(n : ℝ)) * (ascPochhammer ℝ m).eval a /
          ((m.factorial : ℝ) * (ascPochhammer ℝ m).eval c) =
      (ascPochhammer ℝ n).eval (c - a) / (ascPochhammer ℝ n).eval c :=
  Field.sum_neg_nat_ascPochhammer_div_eq n a c (hc n le_rfl)

/-! ### Iterated derivatives of `log (1 - z * w)` and `G_κ^{[p, q]}` -/

private lemma one_sub_mul_mem_slitPlane {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 - z * w ∈ Complex.slitPlane := by
  refine Complex.ball_one_subset_slitPlane (mem_ball_iff_norm.mpr ?_)
  rw [show (1 - z * w) - 1 = -(z * w) by ring, norm_neg, norm_mul]
  nlinarith [mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp hw, norm_nonneg z, norm_nonneg w]

private lemma one_sub_mul_ne_zero {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 - z * w ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hz hw)

private lemma one_sub_sq_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - z ^ 2 ≠ 0 := by
  rw [sq]; exact one_sub_mul_ne_zero hz hz

private lemma hasDerivAt_one_sub_mul_zpow_neg (k : ℕ) {z w : ℂ} (hne : 1 - z * w ≠ 0) :
    HasDerivAt (fun u : ℂ ↦ (1 - u * w) ^ (-(k : ℤ)))
      ((k : ℂ) * w * (1 - z * w) ^ (-((k + 1 : ℕ) : ℤ))) z := by
  have hlin : HasDerivAt (fun u : ℂ ↦ 1 - u * w) (-w) z := by
    simpa using ((hasDerivAt_id z).mul_const w).const_sub 1
  refine ((hasDerivAt_zpow (-(k : ℤ)) (1 - z * w) (Or.inl hne)).comp z hlin).congr_deriv ?_
  have hexp : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hexp]; push_cast; ring

/-- Iterated derivative of `u ↦ Complex.log (1 - u * w)` for `1 ≤ p` and `z, w ∈ ball 0 1`:
`∂_z^p log(1 - z * w) = -((p - 1)! * w ^ p * (1 - z * w) ^ (-p))`. -/
theorem iteratedDeriv_log_one_sub_mul_left {p : ℕ} (hp : 1 ≤ p) {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv p (fun u ↦ Complex.log (1 - u * w)) z =
      -(((p - 1).factorial : ℂ) * w ^ p * (1 - z * w) ^ (-(p : ℤ))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  clear hp
  induction n generalizing z with
  | zero =>
    rw [iteratedDeriv_one]
    have hlin : HasDerivAt (fun u : ℂ ↦ 1 - u * w) (-w) z := by
      simpa using ((hasDerivAt_id z).mul_const w).const_sub 1
    have hd := (Complex.hasDerivAt_log (one_sub_mul_mem_slitPlane hz hw)).comp z hlin
    rw [show (fun u ↦ Complex.log (1 - u * w)) = Complex.log ∘ (fun u ↦ 1 - u * w) from rfl,
      hd.deriv, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.factorial_zero, Nat.cast_one,
      one_mul, pow_one, Nat.cast_one, zpow_neg_one]
    ring
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (n + 1) (fun u ↦ Complex.log (1 - u * w)) =ᶠ[𝓝 z]
        fun u ↦ -(((n.factorial : ℂ) * w ^ (n + 1) *
          (1 - u * w) ^ (-((n + 1 : ℕ) : ℤ)))) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with u hu
      simpa [Nat.add_sub_cancel] using ih hu
    have hd := ((hasDerivAt_one_sub_mul_zpow_neg (n + 1) (one_sub_mul_ne_zero hz hw)).const_mul
      ((n.factorial : ℂ) * w ^ (n + 1))).neg
    change HasDerivAt (fun u ↦ -(((n.factorial : ℂ) * w ^ (n + 1) *
      (1 - u * w) ^ (-((n + 1 : ℕ) : ℤ))))) _ z at hd
    rw [hev.deriv_eq, hd.deriv, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.factorial_succ,
      pow_succ]
    push_cast; ring

private lemma iteratedDeriv_one_sub_mul_zpow_neg {p : ℕ} (hp : 1 ≤ p) (m : ℕ)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv m (fun v : ℂ ↦ (1 - z * v) ^ (-(p : ℤ))) w =
      (((p + m - 1).factorial : ℂ) / ((p - 1).factorial : ℂ)) *
        z ^ m * (1 - z * w) ^ (-((p + m : ℕ) : ℤ)) := by
  induction m generalizing w with
  | zero =>
    have hfac : ((p - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [div_self hfac]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun v : ℂ ↦ (1 - z * v) ^ (-(p : ℤ))) =ᶠ[𝓝 w]
        fun v ↦ (((p + m - 1).factorial : ℂ) / ((p - 1).factorial : ℂ)) *
          z ^ m * (1 - v * z) ^ (-((p + m : ℕ) : ℤ)) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv
      rw [ih hv, mul_comm v z]
    have hne : 1 - w * z ≠ 0 := by rw [mul_comm]; exact one_sub_mul_ne_zero hz hw
    have hd := (hasDerivAt_one_sub_mul_zpow_neg (p + m) hne).const_mul
      ((((p + m - 1).factorial : ℂ) / ((p - 1).factorial : ℂ)) * z ^ m)
    rw [hev.deriv_eq, hd.deriv, mul_comm w z]
    have hfac : ((p + (m + 1) - 1).factorial : ℂ) =
        ((p + m : ℕ) : ℂ) * ((p + m - 1).factorial : ℂ) := by
      have heq : p + (m + 1) - 1 = (p + m - 1) + 1 := by omega
      have h1 : (p + m - 1) + 1 = p + m := by omega
      rw [heq, Nat.factorial_succ, h1, Nat.cast_mul]
    rw [hfac, pow_succ, show p + m + 1 = p + (m + 1) by omega]
    ring

private lemma contDiffAt_one_sub_mul_zpow_neg (p : ℕ) (n : WithTop ℕ∞)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ContDiffAt ℂ n (fun v : ℂ ↦ (1 - z * v) ^ (-(p : ℤ))) w := by
  have heq : (fun v : ℂ ↦ (1 - z * v) ^ (-(p : ℤ))) = fun v ↦ ((1 - z * v) ^ p)⁻¹ := by
    ext v; rw [zpow_neg, zpow_natCast]
  rw [heq]
  exact (((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow p).inv
    (pow_ne_zero p (one_sub_mul_ne_zero hz hw))).contDiffAt

/-- Leibniz-rule expansion of the two-variable higher-order Schwarzian derivative
`G_κ^{[p, q]}(z, w)` of the Koebe function for `1 ≤ q ≤ p` and `z, w ∈ ball 0 1`. -/
theorem higherSchwarzianGen_koebeFun_eq_sum {p q : ℕ} (hq : 1 ≤ q) (hpq : q ≤ p)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Complex.higherSchwarzianGen Complex.koebeFun p q z w =
      -(p.factorial : ℂ) * ∑ a ∈ Finset.range (q + 1),
        (Nat.choose q a : ℂ) *
          (((p + q - a - 1).factorial : ℂ) / ((p - a).factorial : ℂ)) *
          w ^ (p - a) * z ^ (q - a) * (1 - z * w) ^ (-((p + q - a : ℕ) : ℤ)) := by
  rw [Complex.higherSchwarzianGen_def,
    Complex.iteratedDeriv_bidisc_comm
      (Complex.analyticOnNhd_grunskyKernel Complex.isSchlicht_koebeFun) p q hz hw]
  have hev_v : (fun v : ℂ ↦ iteratedDeriv p (fun u ↦ Complex.grunskyKernel Complex.koebeFun u v) z)
      =ᶠ[𝓝 w] fun v ↦ -(((p - 1).factorial : ℂ) *
        (v ^ p * (1 - z * v) ^ (-(p : ℤ)))) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv
    have hev_u : (fun u ↦ Complex.grunskyKernel Complex.koebeFun u v) =ᶠ[𝓝 z]
        fun u ↦ Complex.log (1 - u * v) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with u hu
      exact Complex.grunskyKernel_koebeFun hu hv
    rw [hev_u.iteratedDeriv_eq, iteratedDeriv_log_one_sub_mul_left (by omega) hz hv]
    ring
  have hp1 : 1 ≤ p := by omega
  have hf_cd : ContDiffAt ℂ (q : ℕ) (fun v : ℂ ↦ v ^ p) w :=
    (analyticAt_id.pow p).contDiffAt
  have hg_cd : ContDiffAt ℂ (q : ℕ) (fun v : ℂ ↦ (1 - z * v) ^ (-(p : ℤ))) w :=
    contDiffAt_one_sub_mul_zpow_neg p (q : ℕ) hz hw
  rw [hev_v.iteratedDeriv_eq]
  change iteratedDeriv q (-fun v : ℂ ↦
      ((p - 1).factorial : ℂ) * (v ^ p * (1 - z * v) ^ (-(p : ℤ)))) w = _
  rw [iteratedDeriv_neg, iteratedDeriv_const_mul ((p - 1).factorial : ℂ) (hf_cd.mul hg_cd)]
  change -(((p - 1).factorial : ℂ) *
      iteratedDeriv q ((fun v : ℂ ↦ v ^ p) * (fun v : ℂ ↦ (1 - z * v) ^ (-(p : ℤ)))) w) = _
  rw [iteratedDeriv_mul hf_cd hg_cd, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haq : a ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hap : a ≤ p := haq.trans hpq
  have hp1_ne : ((p - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpa_ne : ((p - a).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdesc : (p.descFactorial a : ℂ) = (p.factorial : ℂ) / ((p - a).factorial : ℂ) := by
    have hcast : ((p - a).factorial : ℂ) * (p.descFactorial a : ℂ) = (p.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial hap
    exact (eq_div_iff hpa_ne).mpr (by rw [mul_comm, hcast])
  change -(((p - 1).factorial : ℂ) * ((q.choose a : ℂ) *
      iteratedDeriv a (fun v : ℂ ↦ v ^ p) w *
      iteratedDeriv (q - a) (fun v : ℂ ↦ (1 - z * v) ^ (-(p : ℤ))) w)) = _
  rw [iteratedDeriv_pow, hdesc, iteratedDeriv_one_sub_mul_zpow_neg hp1 (q - a) hz hw,
    show p + (q - a) = p + q - a by omega]
  field_simp [hp1_ne, hpa_ne]

/-- Binomial expansion of the diagonal higher-order Schwarzian derivative `S_κ^{[p, q]}(z)` of
the Koebe function for `1 ≤ q ≤ p` and `z ∈ ball 0 1`. -/
theorem higherSchwarzian_koebeFun_eq_binom_sum {p q : ℕ} (hq : 1 ≤ q) (hpq : q ≤ p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.higherSchwarzian Complex.koebeFun p q z =
      -(p.factorial : ℂ) * ∑ a ∈ Finset.range (q + 1),
        (Nat.choose q a : ℂ) *
          (((p + q - a - 1).factorial : ℂ) / ((p - a).factorial : ℂ)) *
          z ^ (p + q - 2 * a) * (1 - z ^ 2) ^ (-((p + q - a : ℕ) : ℤ)) := by
  rw [Complex.higherSchwarzian_def, higherSchwarzianGen_koebeFun_eq_sum hq hpq hz hz, ← sq z]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haq : a ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [mul_assoc _ (z ^ (p - a)) (z ^ (q - a)), ← pow_add,
    show (p - a) + (q - a) = p + q - 2 * a by omega]

/-! ### Polynomial `T_q`, positivity of `C_d`, and Lemma `\ref{key-l}` -/

/-- The polynomial $T_q(t) = \sum_{d=0}^{q-1} C_d t^d$ appearing in Lemma `\ref{key-l}`. -/
def koebeSchwarzianPoly (p q : ℕ) : Polynomial ℝ :=
  ∑ d ∈ Finset.range q, koebeSchwarzianCoeff p q d • Polynomial.X ^ d

/-- Definitional formula for `koebeSchwarzianPoly`. -/
theorem koebeSchwarzianPoly_def (p q : ℕ) :
    koebeSchwarzianPoly p q =
      ∑ d ∈ Finset.range q, koebeSchwarzianCoeff p q d • Polynomial.X ^ d := by
  rw [koebeSchwarzianPoly]

private lemma ascPochhammer_eval_eq_prod_range (a : ℝ) (m : ℕ) :
    (ascPochhammer ℝ m).eval a = ∏ i ∈ Finset.range m, (a + i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [_root_.ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- Positivity of the coefficients `koebeSchwarzianCoeff p q d` (`C_d > 0`) for `1 ≤ q ≤ p` and
`d < q`. -/
theorem koebeSchwarzianCoeff_pos {p q d : ℕ} (_hq : 1 ≤ q) (hpq : q ≤ p) (hd : d < q) :
    0 < koebeSchwarzianCoeff p q d := by
  rw [koebeSchwarzianCoeff_def]
  have h1 : 0 < ((p - 1).factorial : ℝ) / ((p - q).factorial : ℝ) := by positivity
  have h2 : 0 < (ascPochhammer ℝ d).eval (-(q : ℝ)) *
      (ascPochhammer ℝ d).eval (1 - (q : ℝ)) := by
    rw [ascPochhammer_eval_eq_prod_range, ascPochhammer_eval_eq_prod_range,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun i hi ↦ ?_
    have hni : -(q : ℝ) + i < 0 := by
      have : (i : ℝ) < (q : ℝ) := Nat.cast_lt.mpr ((Finset.mem_range.mp hi).trans hd)
      linarith
    have h1i : 1 - (q : ℝ) + i < 0 := by
      have : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
      have hdq : (d : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hd
      linarith
    exact mul_pos_of_neg_of_neg hni h1i
  have h3 : 0 < (d.factorial : ℝ) * (ascPochhammer ℝ d).eval ((p : ℝ) - (q : ℝ) + 1) := by
    refine mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) ?_
    rw [ascPochhammer_eval_eq_prod_range]
    refine Finset.prod_pos fun i _ ↦ ?_
    have hqp : (q : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hpq
    linarith [Nat.cast_nonneg (α := ℝ) i]
  exact mul_pos h1 (div_pos h2 h3)

private lemma factorial_mul_ascPochhammer_nat (m d : ℕ) :
    (m.factorial : ℝ) * (ascPochhammer ℝ d).eval ((m : ℝ) + 1) = ((m + d).factorial : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [_root_.ascPochhammer_succ_eval, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast
    ring

private lemma nat_factorial_ne_zero (k : ℕ) : (k.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)

private lemma factorial_mul_ascPochhammer_pos {m d : ℕ} (hm : 1 ≤ m) :
    ((m - 1).factorial : ℝ) * (ascPochhammer ℝ d).eval (m : ℝ) = ((m + d - 1).factorial : ℝ) ∧
      (ascPochhammer ℝ d).eval (m : ℝ) ≠ 0 := by
  have h := factorial_mul_ascPochhammer_nat (m - 1) d
  have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by rw [Nat.cast_sub hm, Nat.cast_one]; ring
  rw [hm1, show m - 1 + d = m + d - 1 by omega] at h
  refine ⟨h, fun h0 ↦ ?_⟩
  rw [h0, mul_zero] at h
  exact (nat_factorial_ne_zero _) h.symm

private lemma ascPochhammer_eval_neg_nat {j n : ℕ} (hjn : j ≤ n) :
    (ascPochhammer ℝ j).eval (-(n : ℝ)) * ((n - j).factorial : ℝ) =
      (-1 : ℝ) ^ j * (n.factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [_root_.ascPochhammer_succ_eval]
    have hfac : ((n - j).factorial : ℝ) = (n - j : ℝ) * ((n - (j + 1)).factorial : ℝ) := by
      rw [show n - j = (n - (j + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, Nat.cast_sub hjn, Nat.cast_add, Nat.cast_one]
      ring
    have hmul : (ascPochhammer ℝ j).eval (-(n : ℝ)) * (-(n : ℝ) + j) *
        ((n - (j + 1)).factorial : ℝ) =
        -((ascPochhammer ℝ j).eval (-(n : ℝ)) *
          ((n - j : ℝ) * ((n - (j + 1)).factorial : ℝ))) := by ring
    rw [hmul, ← hfac, ih (Nat.le_of_succ_le hjn), pow_succ]; ring

private lemma ascPochhammer_eval_shift_neg (x : ℝ) (d : ℕ) :
    (ascPochhammer ℝ d).eval (-x - (d : ℝ) + 1) = (-1 : ℝ) ^ d * (ascPochhammer ℝ d).eval x := by
  have h1 : -x - (d : ℝ) + 1 = -(x + (d : ℝ) - 1) := by ring
  rw [h1, _root_.ascPochhammer_eval_neg_eq_descPochhammer,
    _root_.descPochhammer_eval_eq_ascPochhammer]
  congr 2; ring

private lemma choose_eq_factorial_div {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  have h : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [eq_div_iff (mul_ne_zero (nat_factorial_ne_zero k) (nat_factorial_ne_zero (n - k)))]
  linarith

private lemma coeff_one_sub_X_pow (a b : ℕ) (hba : b ≤ a) :
    ((1 - Polynomial.X : Polynomial ℝ) ^ a).coeff b = (a.choose b : ℝ) * (-1 : ℝ) ^ b := by
  have hsub : (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X + Polynomial.C (-1)) := by
    rw [map_neg, map_one]; ring
  have hsmul : (-1 : Polynomial ℝ) ^ a * (Polynomial.X + Polynomial.C (-1)) ^ a =
      (-1 : ℝ) ^ a • (Polynomial.X + Polynomial.C (-1)) ^ a := by
    rw [Polynomial.smul_eq_C_mul, map_pow, map_neg, map_one]
  rw [hsub, neg_pow, hsmul, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_add_C_pow,
    smul_eq_mul]
  have hsign : (-1 : ℝ) ^ a * (-1 : ℝ) ^ (a - b) = (-1 : ℝ) ^ b := by
    have ha : (-1 : ℝ) ^ a = (-1 : ℝ) ^ b * (-1 : ℝ) ^ (a - b) := by
      rw [← pow_add, Nat.add_sub_cancel' hba]
    rw [ha, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [← mul_assoc, hsign, mul_comm]

private lemma binom_sum_term_rew {p q d j : ℕ} (hq : 1 ≤ q) (hpq : q ≤ p) (hdq : d ≤ q)
    (hjd : j ≤ d) :
    (q.choose (q - d + j) : ℝ) *
        (((p + d - j - 1).factorial : ℝ) / ((p - q + d - j).factorial : ℝ)) *
        (((q - d + j).choose j : ℝ) * (-1 : ℝ) ^ j) =
      ((q.factorial : ℝ) * ((p + d - 1).factorial : ℝ) /
          ((d.factorial : ℝ) * ((q - d).factorial : ℝ) * ((p - q + d).factorial : ℝ))) *
        ((ascPochhammer ℝ j).eval (-(d : ℝ)) *
          (ascPochhammer ℝ j).eval (-(p : ℝ) + (q : ℝ) - (d : ℝ)) /
          ((j.factorial : ℝ) * (ascPochhammer ℝ j).eval (-(p : ℝ) - (d : ℝ) + 1))) := by
  have h1p : 1 ≤ p := hq.trans hpq
  have hch1 := choose_eq_factorial_div (show q - d + j ≤ q by omega)
  rw [show q - (q - d + j) = d - j by omega] at hch1
  have hch2 := choose_eq_factorial_div (show j ≤ q - d + j by omega)
  rw [show q - d + j - j = q - d by omega] at hch2
  have hp_d := ascPochhammer_eval_neg_nat hjd
  have hp_p1 := ascPochhammer_eval_neg_nat (show j ≤ p + d - 1 by omega)
  have hcast_p1 : -((p + d - 1 : ℕ) : ℝ) = -(p : ℝ) - (d : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p + d), Nat.cast_add, Nat.cast_one]; ring
  rw [hcast_p1, show p + d - 1 - j = p + d - j - 1 by omega] at hp_p1
  have hp_p2 := ascPochhammer_eval_neg_nat (show j ≤ p - q + d by omega)
  have hcast_p2 : -((p - q + d : ℕ) : ℝ) = -(p : ℝ) + (q : ℝ) - (d : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hpq]; ring
  rw [hcast_p2] at hp_p2
  have h_ap_ne : (ascPochhammer ℝ j).eval (-(p : ℝ) - (d : ℝ) + 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hp_p1
    exact mul_ne_zero (pow_ne_zero j (by norm_num)) (nat_factorial_ne_zero _) hp_p1.symm
  have h_ap_d : (ascPochhammer ℝ j).eval (-(d : ℝ)) =
      (-1 : ℝ) ^ j * (d.factorial : ℝ) / ((d - j).factorial : ℝ) :=
    (eq_div_iff (nat_factorial_ne_zero _)).mpr hp_d
  have h_ap_p1 : ((p + d - j - 1).factorial : ℝ) =
      (-1 : ℝ) ^ j * ((p + d - 1).factorial : ℝ) /
        (ascPochhammer ℝ j).eval (-(p : ℝ) - (d : ℝ) + 1) := by
    rw [eq_div_iff h_ap_ne, mul_comm ((p + d - j - 1).factorial : ℝ)]; exact hp_p1
  have h_ap_p2 : (ascPochhammer ℝ j).eval (-(p : ℝ) + (q : ℝ) - (d : ℝ)) =
      (-1 : ℝ) ^ j * ((p - q + d).factorial : ℝ) / ((p - q + d - j).factorial : ℝ) :=
    (eq_div_iff (nat_factorial_ne_zero _)).mpr hp_p2
  rw [hch1, hch2, h_ap_d, h_ap_p1, h_ap_p2]
  field_simp [nat_factorial_ne_zero j, nat_factorial_ne_zero d, nat_factorial_ne_zero (q - d),
    nat_factorial_ne_zero (d - j), nat_factorial_ne_zero (q - d + j),
    nat_factorial_ne_zero (p - q + d), nat_factorial_ne_zero (p - q + d - j),
    nat_factorial_ne_zero (p + d - j - 1), h_ap_ne]

private lemma binom_sum_coeff_eq {p q d : ℕ} (hq : 1 ≤ q) (hpq : q ≤ p) (hdq : d ≤ q) :
    ∑ a ∈ Finset.range (q + 1),
        (q.choose a : ℝ) * (((p + q - a - 1).factorial : ℝ) / ((p - a).factorial : ℝ)) *
          ((Polynomial.X ^ (q - a) * (1 - Polynomial.X) ^ a : Polynomial ℝ).coeff d) =
      if d < q then koebeSchwarzianCoeff p q d else 0 := by
  have hterm : ∀ a ∈ Finset.range (q + 1),
      (q.choose a : ℝ) * (((p + q - a - 1).factorial : ℝ) / ((p - a).factorial : ℝ)) *
        ((Polynomial.X ^ (q - a) * (1 - Polynomial.X) ^ a : Polynomial ℝ).coeff d) =
      if q - d ≤ a then
        (q.choose a : ℝ) * (((p + q - a - 1).factorial : ℝ) / ((p - a).factorial : ℝ)) *
          ((a.choose (d - (q - a)) : ℝ) * (-1 : ℝ) ^ (d - (q - a)))
      else 0 := by
    intro a ha
    have haq : a ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hle1 hle2
    · rw [coeff_one_sub_X_pow a (d - (q - a)) (by omega)]
    · exfalso; omega
    · exfalso; omega
    · ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
    show (Finset.range (q + 1)).filter (fun a ↦ q - d ≤ a) = Finset.Ico (q - d) (q + 1) by
      ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range, show q + 1 - (q - d) = d + 1 by omega]
  have h1p : 1 ≤ p := hq.trans hpq
  obtain ⟨hp_d1, h_ap_p_ne⟩ := factorial_mul_ascPochhammer_pos (d := d) h1p
  have hsh := ascPochhammer_eval_shift_neg (p : ℝ) d
  have hcv_c : (ascPochhammer ℝ d).eval (-(p : ℝ) - (d : ℝ) + 1) ≠ 0 := by
    rw [hsh]; exact mul_ne_zero (pow_ne_zero d (by norm_num)) h_ap_p_ne
  have hcv := Field.sum_neg_nat_ascPochhammer_div_eq d (-(p : ℝ) + (q : ℝ) - (d : ℝ))
    (-(p : ℝ) - (d : ℝ) + 1) hcv_c
  rw [show (-(p : ℝ) - (d : ℝ) + 1) - (-(p : ℝ) + (q : ℝ) - (d : ℝ)) = 1 - (q : ℝ) by ring] at hcv
  have hrew :
      ∑ j ∈ Finset.range (d + 1),
          (q.choose (q - d + j) : ℝ) *
            (((p + q - (q - d + j) - 1).factorial : ℝ) / ((p - (q - d + j)).factorial : ℝ)) *
            (((q - d + j).choose (d - (q - (q - d + j))) : ℝ) *
              (-1 : ℝ) ^ (d - (q - (q - d + j)))) =
        ((q.factorial : ℝ) * ((p + d - 1).factorial : ℝ) /
            ((d.factorial : ℝ) * ((q - d).factorial : ℝ) * ((p - q + d).factorial : ℝ))) *
          ∑ j ∈ Finset.range (d + 1),
            (ascPochhammer ℝ j).eval (-(d : ℝ)) *
              (ascPochhammer ℝ j).eval (-(p : ℝ) + (q : ℝ) - (d : ℝ)) /
              ((j.factorial : ℝ) * (ascPochhammer ℝ j).eval (-(p : ℝ) - (d : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show d - (q - (q - d + j)) = j by omega,
      show p + q - (q - d + j) - 1 = p + d - j - 1 by omega,
      show p - (q - d + j) = p - q + d - j by omega]
    exact binom_sum_term_rew hq hpq hdq hjd
  rw [hrew, hcv]
  split_ifs with hd_lt
  · rw [koebeSchwarzianCoeff_def]
    have hp_qd : ((p - q).factorial : ℝ) * (ascPochhammer ℝ d).eval ((p : ℝ) - (q : ℝ) + 1) =
        ((p - q + d).factorial : ℝ) := by
      have h := factorial_mul_ascPochhammer_nat (p - q) d
      rwa [Nat.cast_sub hpq] at h
    have h_ap_pq_ne : (ascPochhammer ℝ d).eval ((p : ℝ) - (q : ℝ) + 1) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hp_qd
      exact (nat_factorial_ne_zero _) hp_qd.symm
    have hq_d := ascPochhammer_eval_neg_nat hdq
    have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hq_fac : (q.factorial : ℝ) =
        ((q - d).factorial : ℝ) * ((-1 : ℝ) ^ d * (ascPochhammer ℝ d).eval (-(q : ℝ))) := by
      calc (q.factorial : ℝ) = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) * (q.factorial : ℝ) := by
            rw [hsq, one_mul]
        _ = (-1 : ℝ) ^ d * ((ascPochhammer ℝ d).eval (-(q : ℝ)) * ((q - d).factorial : ℝ)) := by
            rw [mul_assoc, ← hq_d]
        _ = ((q - d).factorial : ℝ) * ((-1 : ℝ) ^ d * (ascPochhammer ℝ d).eval (-(q : ℝ))) := by
            ring
    rw [hsh, ← hp_d1, ← hp_qd]
    field_simp [nat_factorial_ne_zero d, nat_factorial_ne_zero (q - d),
      nat_factorial_ne_zero (p - q), h_ap_p_ne, h_ap_pq_ne, hcv_c]
    rw [hq_fac]; ring
  · have hd_eq : d = q := by omega
    subst hd_eq
    have hzero : (ascPochhammer ℝ d).eval (1 - (d : ℝ)) = 0 := by
      rw [ascPochhammer_eval_eq_prod_range]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.sub_lt hq zero_lt_one)) ?_
      rw [Nat.cast_sub hq, Nat.cast_one]; ring
    rw [hzero, zero_div, mul_zero]

/-- Binomial polynomial representation of `koebeSchwarzianPoly p q` (`T_q(t)`) for `1 ≤ q ≤ p`. -/
theorem koebeSchwarzianPoly_eq_binom_sum {p q : ℕ} (hq : 1 ≤ q) (hpq : q ≤ p) :
    koebeSchwarzianPoly p q =
      ∑ a ∈ Finset.range (q + 1),
        ((Nat.choose q a : ℝ) * (((p + q - a - 1).factorial : ℝ) / ((p - a).factorial : ℝ))) •
          (Polynomial.X ^ (q - a) * (1 - Polynomial.X) ^ a) := by
  ext d
  rw [koebeSchwarzianPoly_def]
  simp only [← Polynomial.lcoeff_apply]
  simp only [map_sum, Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hdq : d ≤ q
  · rw [binom_sum_coeff_eq hq hpq hdq]
    split_ifs with hd_lt
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hbd; simp [hbd.symm]
      · intro hd_mem; exact absurd (Finset.mem_range.mpr hd_lt) hd_mem
    · refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbd : b ≠ d := by have := Finset.mem_range.mp hb; omega
      simp [hbd.symm]
  · have hL : ∑ x ∈ Finset.range q, (if d = x then koebeSchwarzianCoeff p q x else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hdx : d ≠ x := by have := Finset.mem_range.mp hx; omega
      simp [hdx]
    have hR : ∑ a ∈ Finset.range (q + 1), (Nat.choose q a : ℝ) *
        (((p + q - a - 1).factorial : ℝ) / ((p - a).factorial : ℝ)) *
        (Polynomial.X ^ (q - a) * (1 - Polynomial.X) ^ a : Polynomial ℝ).coeff d = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have haq : a ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hdeg :
          (Polynomial.X ^ (q - a) * (1 - Polynomial.X) ^ a : Polynomial ℝ).natDegree < d := by
        have h1 : (Polynomial.X ^ (q - a) : Polynomial ℝ).natDegree ≤ q - a :=
          Polynomial.natDegree_X_pow_le (q - a)
        have h2 : ((1 - Polynomial.X : Polynomial ℝ) ^ a).natDegree ≤ a := by
          have hlin : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
            simpa using Polynomial.natDegree_sub_le (1 : Polynomial ℝ) Polynomial.X
          exact (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left a hlin)
        exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 h2)).trans_lt (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    rw [hL, hR]

private lemma polynomial_eval_finset_sum {R ι : Type*} [CommSemiring R] (x : R)
    (s : Finset ι) (f : ι → Polynomial R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- **Key formula (`\ref{key-l}`, `\eqref{m-lemma-eq}`)**: for `1 ≤ q ≤ p` and `z ∈ ball 0 1`,
`S_κ^{[p, q]}(z) = -(p! * z ^ (p - q) / (1 - z ^ 2) ^ (p + q)) * ∑ d ∈ range q, C_d * z ^ (2 * d)`.
-/
theorem lemma_key_l {p q : ℕ} (hq : 1 ≤ q) (hpq : q ≤ p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.higherSchwarzian Complex.koebeFun p q z =
      -((p.factorial : ℂ) * z ^ (p - q) / (1 - z ^ 2) ^ (p + q)) *
        ∑ d ∈ Finset.range q, (koebeSchwarzianCoeff p q d : ℂ) * z ^ (2 * d) := by
  have h1z2_ne := one_sub_sq_ne_zero hz
  have heval :
      (∑ d ∈ Finset.range q, (koebeSchwarzianCoeff p q d : ℂ) * z ^ (2 * d)) =
        ∑ a ∈ Finset.range (q + 1),
          (Nat.choose q a : ℂ) *
            (((p + q - a - 1).factorial : ℂ) / ((p - a).factorial : ℂ)) *
            (z ^ 2) ^ (q - a) * (1 - z ^ 2) ^ a := by
    have hmap :=
      congrArg (Polynomial.map (algebraMap ℝ ℂ)) (koebeSchwarzianPoly_eq_binom_sum hq hpq)
    have hev := congrArg (Polynomial.eval (z ^ 2)) hmap
    rw [koebeSchwarzianPoly_def] at hev
    simp only [Polynomial.map_sum, Polynomial.map_smul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, polynomial_eval_finset_sum,
      Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, smul_eq_mul, Complex.coe_algebraMap,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_div] at hev
    refine Eq.trans ?_ (hev.trans ?_)
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← pow_mul]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
  rw [higherSchwarzian_koebeFun_eq_binom_sum hq hpq hz, heval, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haq : a ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hzpow : z ^ (p + q - 2 * a) = z ^ (p - q) * (z ^ 2) ^ (q - a) := by
    rw [← pow_mul, ← pow_add, show p - q + 2 * (q - a) = p + q - 2 * a by omega]
  have hzpow_den : (1 - z ^ 2) ^ (-((p + q - a : ℕ) : ℤ)) =
      (1 - z ^ 2) ^ a / (1 - z ^ 2) ^ (p + q) := by
    rw [zpow_neg, zpow_natCast, eq_div_iff (pow_ne_zero _ h1z2_ne),
      inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h1z2_ne), ← pow_add,
      show p + q - a + a = p + q by omega]
  rw [hzpow, hzpow_den]; ring

/-! ### Evaluation `T_q(1)`, sharp pointwise bound `\eqref{key-ineq}`, and partial fractions -/

/-- Evaluation of `koebeSchwarzianPoly p q` at `t = 1`: `T_q(1) = (p + q - 1)! / p!`. -/
theorem eval_koebeSchwarzianPoly_one {p q : ℕ} (hq : 1 ≤ q) (hpq : q ≤ p) :
    (koebeSchwarzianPoly p q).eval 1 = ((p + q - 1).factorial : ℝ) / (p.factorial : ℝ) := by
  have hev := congrArg (Polynomial.eval (1 : ℝ)) (koebeSchwarzianPoly_eq_binom_sum hq hpq)
  simp only [polynomial_eval_finset_sum, Polynomial.eval_smul, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    smul_eq_mul, one_pow, sub_self] at hev
  rw [hev, Finset.sum_eq_single 0]
  · simp
  · intro a _ ha0; simp [ha0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos q)) h0

/-- Sum of coefficients of `koebeSchwarzianPoly p q`:
`∑ d ∈ range q, koebeSchwarzianCoeff p q d = (p + q - 1)! / p!`. -/
theorem sum_koebeSchwarzianCoeff_eq {p q : ℕ} (hq : 1 ≤ q) (hpq : q ≤ p) :
    ∑ d ∈ Finset.range q, koebeSchwarzianCoeff p q d =
      ((p + q - 1).factorial : ℝ) / (p.factorial : ℝ) := by
  have hev := eval_koebeSchwarzianPoly_one hq hpq
  rw [koebeSchwarzianPoly_def] at hev
  simpa [polynomial_eval_finset_sum, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, smul_eq_mul] using hev

/-- **Sharp pointwise upper bound (`\eqref{key-ineq}`)**: for `1 ≤ q ≤ p` and `z ∈ ball 0 1`,
`‖S_κ^{[p, q]}(z)‖ ≤ (p + q - 1)! / ‖1 - z ^ 2‖ ^ (p + q)`. -/
theorem koebe_higherSchwarzian_norm_le {p q : ℕ} (hq : 1 ≤ q) (hpq : q ≤ p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖Complex.higherSchwarzian Complex.koebeFun p q z‖ ≤
      ((p + q - 1).factorial : ℝ) / ‖1 - z ^ 2‖ ^ (p + q) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2_pos : 0 < ‖1 - z ^ 2‖ := norm_pos_iff.mpr (one_sub_sq_ne_zero hz)
  rw [lemma_key_l hq hpq hz, norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_natCast,
    norm_pow, norm_pow]
  have hpoly : ‖∑ d ∈ Finset.range q, (koebeSchwarzianCoeff p q d : ℂ) * z ^ (2 * d)‖ ≤
      ((p + q - 1).factorial : ℝ) / (p.factorial : ℝ) := by
    calc
      ‖∑ d ∈ Finset.range q, (koebeSchwarzianCoeff p q d : ℂ) * z ^ (2 * d)‖
          ≤ ∑ d ∈ Finset.range q, ‖(koebeSchwarzianCoeff p q d : ℂ) * z ^ (2 * d)‖ :=
            norm_sum_le _ _
      _ = ∑ d ∈ Finset.range q, koebeSchwarzianCoeff p q d * ‖z‖ ^ (2 * d) := by
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            have hc_pos := koebeSchwarzianCoeff_pos hq hpq (Finset.mem_range.mp hd)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, norm_pow]
      _ ≤ ∑ d ∈ Finset.range q, koebeSchwarzianCoeff p q d := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            have hc_pos := koebeSchwarzianCoeff_pos hq hpq (Finset.mem_range.mp hd)
            exact mul_le_of_le_one_right hc_pos.le (pow_le_one₀ (norm_nonneg z) hz_lt.le)
      _ = ((p + q - 1).factorial : ℝ) / (p.factorial : ℝ) := sum_koebeSchwarzianCoeff_eq hq hpq
  have hp_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hz_pow : ‖z‖ ^ (p - q) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_lt.le
  calc
    (p.factorial : ℝ) * ‖z‖ ^ (p - q) / ‖1 - z ^ 2‖ ^ (p + q) *
        ‖∑ d ∈ Finset.range q, (koebeSchwarzianCoeff p q d : ℂ) * z ^ (2 * d)‖
        ≤ ((p.factorial : ℝ) * 1 / ‖1 - z ^ 2‖ ^ (p + q)) *
            (((p + q - 1).factorial : ℝ) / (p.factorial : ℝ)) := by
          refine mul_le_mul ?_ hpoly (norm_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hz_pow hp_pos.le) (pow_nonneg h1z2_pos.le _)
    _ = ((p + q - 1).factorial : ℝ) / ‖1 - z ^ 2‖ ^ (p + q) := by field_simp [hp_pos.ne']

/-- **Sharp pointwise upper bound (`\eqref{key-ineq}`) for all `1 ≤ p, q`**:
`‖S_κ^{[p, q]}(z)‖ ≤ (p + q - 1)! / ‖1 - z ^ 2‖ ^ (p + q)` for `z ∈ ball 0 1`. -/
theorem koebe_higherSchwarzian_norm_le_all {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖Complex.higherSchwarzian Complex.koebeFun p q z‖ ≤
      ((p + q - 1).factorial : ℝ) / ‖1 - z ^ 2‖ ^ (p + q) := by
  by_cases hpq : q ≤ p
  · exact koebe_higherSchwarzian_norm_le hq hpq hz
  · rw [Complex.higherSchwarzian_comm Complex.isSchlicht_koebeFun p q hz, add_comm p q]
    exact koebe_higherSchwarzian_norm_le hp (by omega) hz

private lemma koebeSchwarzianPoly_natDegree_lt {p q : ℕ} (hq : 1 ≤ q) :
    (koebeSchwarzianPoly p q).natDegree < q := by
  rw [koebeSchwarzianPoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  refine ⟨hq, fun d hd ↦ ?_⟩
  exact ((Polynomial.natDegree_smul_le _ _).trans (Polynomial.natDegree_X_pow_le d)).trans_lt
    (Finset.mem_range.mp hd)

/-- Partial-fraction expansion of `S_κ^{[p, q]}(z)` in inverse powers of `1 - z ^ 2` for
`1 ≤ q ≤ p`. -/
theorem koebe_higherSchwarzian_partialFrac {p q : ℕ} (hq : 1 ≤ q) (hpq : q ≤ p) :
    ∃ A : ℕ → ℝ, A 0 = ((p + q - 1).factorial : ℝ) / (p.factorial : ℝ) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.higherSchwarzian Complex.koebeFun p q z =
          -(((p + q - 1).factorial : ℂ) * z ^ (p - q) / (1 - z ^ 2) ^ (p + q) +
            ∑ j ∈ Finset.Ico 1 (p + q),
              (p.factorial : ℂ) * (A j : ℂ) * z ^ (p - q) / (1 - z ^ 2) ^ (p + q - j)) := by
  let Q : Polynomial ℝ := (koebeSchwarzianPoly p q).comp (1 - Polynomial.X)
  have hQ0_real : Q.coeff 0 = ((p + q - 1).factorial : ℝ) / (p.factorial : ℝ) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp [Q]
    rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_zero]
    exact eval_koebeSchwarzianPoly_one hq hpq
  refine ⟨fun j ↦ Q.coeff j, hQ0_real, fun z hz ↦ ?_⟩
  have hdegQ : Q.natDegree < p + q := by
    have hlin : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_sub_le (1 : Polynomial ℝ) Polynomial.X
    have h1 : Q.natDegree ≤
        (koebeSchwarzianPoly p q).natDegree * (1 - Polynomial.X : Polynomial ℝ).natDegree :=
      Polynomial.natDegree_comp_le
    exact ((h1.trans (Nat.mul_le_mul_left _ hlin)).trans_lt
      (by simpa using (koebeSchwarzianPoly_natDegree_lt hq).trans_le hpq)).trans_le (by omega)
  have h1z2_ne := one_sub_sq_ne_zero hz
  have hcomp :
      (∑ d ∈ Finset.range q, (koebeSchwarzianCoeff p q d : ℂ) * z ^ (2 * d)) =
        ∑ j ∈ Finset.range (p + q), (Q.coeff j : ℂ) * (1 - z ^ 2) ^ j := by
    have hpoly_eq : (Polynomial.map (algebraMap ℝ ℂ) (koebeSchwarzianPoly p q)).eval (z ^ 2) =
        (Polynomial.map (algebraMap ℝ ℂ) Q).eval (1 - z ^ 2) := by
      dsimp [Q]
      rw [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
        Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
      ring_nf
    have hL : (Polynomial.map (algebraMap ℝ ℂ) (koebeSchwarzianPoly p q)).eval (z ^ 2) =
        ∑ d ∈ Finset.range q, (koebeSchwarzianCoeff p q d : ℂ) * z ^ (2 * d) := by
      rw [koebeSchwarzianPoly_def]
      simp only [Polynomial.map_sum, Polynomial.map_smul, Polynomial.map_pow, Polynomial.map_X,
        polynomial_eval_finset_sum, Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X,
        smul_eq_mul, Complex.coe_algebraMap]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← pow_mul]
    have hR : (Polynomial.map (algebraMap ℝ ℂ) Q).eval (1 - z ^ 2) =
        ∑ j ∈ Finset.range (p + q), (Q.coeff j : ℂ) * (1 - z ^ 2) ^ j := by
      rw [Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_map_le).trans_lt hdegQ)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coeff_map, Complex.coe_algebraMap]
    rw [← hL, ← hR, hpoly_eq]
  have hsplit :
      (∑ j ∈ Finset.range (p + q), (Q.coeff j : ℂ) * (1 - z ^ 2) ^ j) =
        (Q.coeff 0 : ℂ) + ∑ j ∈ Finset.Ico 1 (p + q), (Q.coeff j : ℂ) * (1 - z ^ 2) ^ j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p + q),
      pow_zero, mul_one]
  have hQ0 : (Q.coeff 0 : ℂ) = (((p + q - 1).factorial : ℝ) / (p.factorial : ℝ) : ℂ) := by
    exact_mod_cast hQ0_real
  rw [lemma_key_l hq hpq hz, hcomp, hsplit, hQ0, neg_mul, mul_add, Finset.mul_sum]
  congr 1; congr 1
  · have hp_ne : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp [hp_ne]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < p + q := (Finset.mem_Ico.mp hj).2
    have hpow : (1 - z ^ 2) ^ (p + q) = (1 - z ^ 2) ^ (p + q - j) * (1 - z ^ 2) ^ j := by
      rw [← pow_add, show p + q - j + j = p + q by omega]
    rw [hpow]
    field_simp [pow_ne_zero (p + q - j) h1z2_ne, pow_ne_zero j h1z2_ne]

/-- Squared-norm lower bound for `S_κ^{[p, q]}(z)` on `ball 0 1` for `1 ≤ q ≤ p`, isolating the
leading singularity at `z = ±1`. -/
theorem koebe_higherSchwarzian_norm_sq_lower {p q : ℕ} (hq : 1 ≤ q) (hpq : q ≤ p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖((p + q - 1).factorial : ℂ) * z ^ (p - q) / (1 - z ^ 2) ^ (p + q)‖ ^ 2 -
        M * ∑ j ∈ Finset.Ico 1 (p + q), ‖1 - z ^ 2‖⁻¹ ^ (2 * (p + q) - j) ≤
        ‖Complex.higherSchwarzian Complex.koebeFun p q z‖ ^ 2 := by
  obtain ⟨A, _, hpf⟩ := koebe_higherSchwarzian_partialFrac hq hpq
  refine ⟨2 * ((p + q - 1).factorial : ℝ) * (p.factorial : ℝ) *
      ∑ j ∈ Finset.Ico 1 (p + q), |A j|, by positivity, fun z hz ↦ ?_⟩
  have hz_pow : ‖z‖ ^ (p - q) ≤ 1 :=
    pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
  have h1z2_pos : 0 < ‖1 - z ^ 2‖ := norm_pos_iff.mpr (one_sub_sq_ne_zero hz)
  set u : ℂ := ((p + q - 1).factorial : ℂ) * z ^ (p - q) / (1 - z ^ 2) ^ (p + q)
  set v : ℂ := ∑ j ∈ Finset.Ico 1 (p + q),
    (p.factorial : ℂ) * (A j : ℂ) * z ^ (p - q) / (1 - z ^ 2) ^ (p + q - j)
  have hu_le : ‖u‖ ≤ ((p + q - 1).factorial : ℝ) * ‖1 - z ^ 2‖⁻¹ ^ (p + q) := by
    dsimp only [u]
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, norm_pow, div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hz_pow)
      (pow_nonneg (inv_nonneg.mpr h1z2_pos.le) _)
  have hv_le : ‖v‖ ≤ ∑ j ∈ Finset.Ico 1 (p + q),
      (p.factorial : ℝ) * |A j| * ‖1 - z ^ 2‖⁻¹ ^ (p + q - j) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      norm_pow, norm_pow, div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hz_pow)
      (pow_nonneg (inv_nonneg.mpr h1z2_pos.le) _)
  have hAsum : ∀ j ∈ Finset.Ico 1 (p + q), |A j| ≤ ∑ k ∈ Finset.Ico 1 (p + q), |A k| :=
    fun j hj ↦ Finset.single_le_sum (fun k _ ↦ abs_nonneg (A k)) hj
  have hcross : 2 * ‖u‖ * ‖v‖ ≤
      (2 * ((p + q - 1).factorial : ℝ) * (p.factorial : ℝ) *
        ∑ k ∈ Finset.Ico 1 (p + q), |A k|) *
        ∑ j ∈ Finset.Ico 1 (p + q), ‖1 - z ^ 2‖⁻¹ ^ (2 * (p + q) - j) := by
    calc
      2 * ‖u‖ * ‖v‖
          ≤ 2 * (((p + q - 1).factorial : ℝ) * ‖1 - z ^ 2‖⁻¹ ^ (p + q)) *
              ∑ j ∈ Finset.Ico 1 (p + q),
                (p.factorial : ℝ) * |A j| * ‖1 - z ^ 2‖⁻¹ ^ (p + q - j) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu_le (by norm_num)) hv_le
              (norm_nonneg v) (by positivity)
      _ = ∑ j ∈ Finset.Ico 1 (p + q),
              (2 * ((p + q - 1).factorial : ℝ) * (p.factorial : ℝ) * |A j|) *
                ‖1 - z ^ 2‖⁻¹ ^ (2 * (p + q) - j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_lt : j < p + q := (Finset.mem_Ico.mp hj).2
            rw [show 2 * (p + q) - j = (p + q) + (p + q - j) by omega, pow_add]; ring
      _ ≤ ∑ j ∈ Finset.Ico 1 (p + q),
              (2 * ((p + q - 1).factorial : ℝ) * (p.factorial : ℝ) *
                ∑ k ∈ Finset.Ico 1 (p + q), |A k|) *
                ‖1 - z ^ 2‖⁻¹ ^ (2 * (p + q) - j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (inv_nonneg.mpr h1z2_pos.le) _)
            exact mul_le_mul_of_nonneg_left (hAsum j hj) (by positivity)
      _ = (2 * ((p + q - 1).factorial : ℝ) * (p.factorial : ℝ) *
              ∑ k ∈ Finset.Ico 1 (p + q), |A k|) *
            ∑ j ∈ Finset.Ico 1 (p + q), ‖1 - z ^ 2‖⁻¹ ^ (2 * (p + q) - j) := by
            rw [← Finset.mul_sum]
  have htri : (‖u‖ - ‖v‖) ^ 2 ≤ ‖u + v‖ ^ 2 := by
    have h1 : |‖u‖ - ‖v‖| ≤ ‖u + v‖ := by
      simpa [sub_neg_eq_add, norm_neg] using abs_norm_sub_norm_le u (-v)
    simpa [sq_abs] using sq_le_sq.mpr (h1.trans_eq (abs_of_nonneg (norm_nonneg (u + v))).symm)
  have hsq_lb : ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ ≤ ‖u + v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  rw [hpf z hz, norm_neg]
  change ‖u‖ ^ 2 - _ ≤ ‖u + v‖ ^ 2
  linarith

end Papers.arxiv_2604_20326
