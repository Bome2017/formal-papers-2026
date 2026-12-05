module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "Edges of the uniform random
   forest of $K_n$ are pairwise negatively correlated for every $n$", arXiv:2609.26134 (v1),
   https://arxiv.org/abs/2609.26134. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26134.Defs
public import Papers.arxiv_2609_26134.PrescribedForests
public import Papers.arxiv_2609_26134.PeelingAndMarking
public import PaperLib.Combinatorics.Analytic.ImplicitTreeSeries
public import PaperLib.Combinatorics.Analytic.CompositionalEgf
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.PSeries
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Forest Exponential Generating Functions and Convergent Series at $e^{-1}$

This module establishes the formal exponential generating-function identities and convergent
$z = e^{-1}$ evaluations for labeled trees and forests on `Fin n`, proved strictly under
standard Lean axioms:

* **Formal EGF identities (`ℝ⟦X⟧` and `ℝ[X]⟦X⟧`)**: `rootedTreeEgf` ($T = X \exp(T)$),
  `unrootedTreeEgf` ($U = T - T^2 / 2$), `forestEgf` ($F = \exp(U)$), $U F$, $U^2 F$,
  `bivariateForestEgf` ($\exp(y U(X))$), and the linear degree-square identity
  $\mathbf{E}[D_n] = 8 n - (2 n + 6) \mathbf{E}[c_n]$.
* **Weighted Wiener norm on $|z| \le e^{-1}$**: `IsWNorm`, `wNorm`, and `evalSeries` with
  submultiplicativity and exponential-substitution closure.
* **Convergent series at $z = e^{-1}$**: $T(e^{-1}) = 1$, $\sum_{k \ge 1} k w_k = 1$,
  $\sum_{k \ge 1} w_k = 1 / 2$, $1 + \sum_{j \ge 1} v_j = \sqrt{e}$, and
  $\sum_{j \ge 1} v_j \mathbf{E}[c_j] = \tfrac{1}{2} \sqrt{e}$.
-/

public section

namespace Papers.arxiv_2609_26134

open Filter Topology
open scoped BigOperators PowerSeries

/-! ### Part 1: Formal Power Series Identities (`ℝ⟦X⟧` and `ℝ[X]⟦X⟧`) -/

/-- Exponential generating function $T(X) = \sum_{k \ge 1} \frac{k^{k-1}}{k!} X^k$ of rooted
labeled trees, defined as the unconditional implicit tree solution $T = X \exp(T)$. -/
noncomputable def rootedTreeEgf : ℝ⟦X⟧ :=
  PowerSeries.implicitTreeSeries (PowerSeries.exp ℝ)

theorem rootedTreeEgf_def :
    rootedTreeEgf = PowerSeries.implicitTreeSeries (PowerSeries.exp ℝ) := by rfl

theorem rootedTreeEgf_eq_rootedTreeSeries :
    rootedTreeEgf = PowerSeries.rootedTreeSeries ℝ := by
  rw [rootedTreeEgf_def, PowerSeries.rootedTreeSeries_def]
  exact PowerSeries.implicitTreeSeries_eq_lagrangeSeries (PowerSeries.exp ℝ) (by simp)

@[simp]
theorem constantCoeff_rootedTreeEgf : PowerSeries.constantCoeff rootedTreeEgf = 0 := by
  rw [rootedTreeEgf_def]; exact PowerSeries.constantCoeff_implicitTreeSeries (PowerSeries.exp ℝ)

@[simp]
theorem coeff_zero_rootedTreeEgf : PowerSeries.coeff 0 rootedTreeEgf = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_rootedTreeEgf]

theorem hasSubst_rootedTreeEgf : PowerSeries.HasSubst rootedTreeEgf := by
  rw [rootedTreeEgf_def]; exact PowerSeries.hasSubst_implicitTreeSeries (PowerSeries.exp ℝ)

theorem rootedTreeEgf_eq_X_mul_exp_subst :
    rootedTreeEgf = PowerSeries.X * (PowerSeries.exp ℝ).subst rootedTreeEgf := by
  rw [rootedTreeEgf_def]; exact PowerSeries.implicitTreeSeries_eq_X_mul_subst (PowerSeries.exp ℝ)

theorem coeff_rootedTreeEgf_of_pos {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k rootedTreeEgf = (k : ℝ) ^ (k - 1) / (k.factorial : ℝ) := by
  rw [rootedTreeEgf_eq_rootedTreeSeries, PowerSeries.coeff_rootedTreeSeries_of_pos ℝ hk]; simp

theorem coeff_rootedTreeEgf (k : ℕ) :
    PowerSeries.coeff k rootedTreeEgf =
      if k = 0 then 0 else (k : ℝ) ^ (k - 1) / (k.factorial : ℝ) := by
  cases k with | zero => simp | succ k => simp [coeff_rootedTreeEgf_of_pos (Nat.succ_pos k)]

theorem coeff_rootedTreeEgf_pow_of_lt {r n : ℕ} (h : n < r) :
    PowerSeries.coeff n (rootedTreeEgf ^ r) = 0 :=
  PowerSeries.coeff_of_lt_order _ <| (Nat.cast_lt.mpr h).trans_le
    (PowerSeries.le_order_pow_of_constantCoeff_eq_zero r constantCoeff_rootedTreeEgf)

private theorem prod_range_sub_mul_factorial (r : ℕ) :
    ∀ n : ℕ, r ≤ n → (∏ j ∈ Finset.range r, (n - j)) * (n - r).factorial = n.factorial := by
  induction r with
  | zero => intro _ _; simp
  | succ r ih =>
    intro n hrn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Finset.prod_range_succ', Nat.sub_zero, Nat.mul_assoc]
    simp only [Nat.add_sub_add_right]
    rw [mul_left_comm, ih k (by omega), Nat.factorial_succ, mul_comm]

theorem factorial_mul_coeff_rootedTreeEgf_pow_of_le {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (n.factorial : ℝ) * PowerSeries.coeff n (rootedTreeEgf ^ r) =
      (r : ℝ) * (∏ j ∈ Finset.range r, ((n : ℝ) - (j : ℝ))) *
        (n : ℝ) ^ ((n : ℤ) - (r : ℤ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + r := ⟨n - r, by omega⟩
  rw [rootedTreeEgf_eq_rootedTreeSeries, PowerSeries.coeff_add_rootedTreeSeries_pow ℝ hr m]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_add]
  have hm_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmr_ne : ((m + r : ℕ) : ℝ) ≠ 0 := by positivity
  have hprod :
      (∏ j ∈ Finset.range r, (((m + r : ℕ) : ℝ) - (j : ℝ))) * (m.factorial : ℝ) =
        ((m + r).factorial : ℝ) := by
    have hnat := prod_range_sub_mul_factorial r (m + r) (Nat.le_add_left r m)
    rw [Nat.add_sub_cancel] at hnat
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast; rw [← hcast]; congr 1
    exact Finset.prod_congr rfl fun j hj ↦
      (Nat.cast_sub ((Finset.mem_range.mp hj).le.trans (Nat.le_add_left r m))).symm
  have hzpow :
      (((m + r : ℕ) : ℝ) ^ m) / ((m + r : ℕ) : ℝ) =
        ((m + r : ℕ) : ℝ) ^ (((m + r : ℕ) : ℤ) - (r : ℤ) - 1) := by
    have hexp : (((m + r : ℕ) : ℤ) - (r : ℤ) - 1) = (m : ℤ) - 1 := by omega
    rw [hexp, zpow_sub_one₀ hmr_ne, zpow_natCast, div_eq_mul_inv]
  have hcast_mr : ((m + r : ℕ) : ℝ) = (m : ℝ) + (r : ℝ) := by push_cast; rfl
  rw [← hprod, ← hzpow, hcast_mr]; field_simp

theorem factorial_mul_coeff_rootedTreeEgf_pow {r n : ℕ} (hr : 1 ≤ r) :
    (n.factorial : ℝ) * PowerSeries.coeff n (rootedTreeEgf ^ r) =
      if n < r then 0
      else (r : ℝ) * (∏ j ∈ Finset.range r, ((n : ℝ) - (j : ℝ))) *
        (n : ℝ) ^ ((n : ℤ) - (r : ℤ) - 1) := by
  split_ifs with h
  · rw [coeff_rootedTreeEgf_pow_of_lt h, mul_zero]
  · exact factorial_mul_coeff_rootedTreeEgf_pow_of_le hr (Nat.le_of_not_lt h)

theorem one_sub_rootedTreeEgf_mul_X_deriv :
    (1 - rootedTreeEgf) * (PowerSeries.X * d⁄dX rootedTreeEgf) = rootedTreeEgf := by
  have hderiv :
      d⁄dX rootedTreeEgf =
        (PowerSeries.exp ℝ).subst rootedTreeEgf + rootedTreeEgf * d⁄dX rootedTreeEgf := by
    conv_lhs => rw [rootedTreeEgf_eq_X_mul_exp_subst]
    rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one,
      PowerSeries.derivative_subst hasSubst_rootedTreeEgf, PowerSeries.derivative_exp]
    have hX : PowerSeries.X * (PowerSeries.subst rootedTreeEgf (PowerSeries.exp ℝ) *
        d⁄dX rootedTreeEgf) = rootedTreeEgf * d⁄dX rootedTreeEgf := by
      calc PowerSeries.X * (PowerSeries.subst rootedTreeEgf (PowerSeries.exp ℝ) *
              d⁄dX rootedTreeEgf)
          = (PowerSeries.X * PowerSeries.subst rootedTreeEgf (PowerSeries.exp ℝ)) *
              d⁄dX rootedTreeEgf := by ring
        _ = rootedTreeEgf * d⁄dX rootedTreeEgf := by rw [← rootedTreeEgf_eq_X_mul_exp_subst]
    rw [hX, add_comm]
  have hmul := congrArg (PowerSeries.X * ·) hderiv
  rw [mul_add, ← rootedTreeEgf_eq_X_mul_exp_subst] at hmul
  linear_combination hmul

/-- Exponential generating function $U(X) = T(X) - \tfrac{1}{2} T(X)^2 =
\sum_{k \ge 1} \frac{k^{k-2}}{k!} X^k$ of unrooted labeled trees. -/
noncomputable def unrootedTreeEgf : ℝ⟦X⟧ :=
  rootedTreeEgf - PowerSeries.C (1 / 2 : ℝ) * rootedTreeEgf ^ 2

theorem unrootedTreeEgf_def :
    unrootedTreeEgf = rootedTreeEgf - PowerSeries.C (1 / 2 : ℝ) * rootedTreeEgf ^ 2 := by rfl

@[simp]
theorem constantCoeff_unrootedTreeEgf : PowerSeries.constantCoeff unrootedTreeEgf = 0 := by
  simp [unrootedTreeEgf_def]

@[simp]
theorem coeff_zero_unrootedTreeEgf : PowerSeries.coeff 0 unrootedTreeEgf = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_unrootedTreeEgf]

theorem hasSubst_unrootedTreeEgf : PowerSeries.HasSubst unrootedTreeEgf :=
  .of_constantCoeff_zero' constantCoeff_unrootedTreeEgf

private theorem C_half_mul_two : PowerSeries.C (1 / 2 : ℝ) * (2 : ℝ⟦X⟧) = 1 := by
  ext n; simp [PowerSeries.coeff_C, PowerSeries.coeff_one]

theorem X_mul_derivative_unrootedTreeEgf :
    PowerSeries.X * d⁄dX unrootedTreeEgf = rootedTreeEgf := by
  have hd : d⁄dX unrootedTreeEgf = d⁄dX rootedTreeEgf - rootedTreeEgf * d⁄dX rootedTreeEgf := by
    rw [unrootedTreeEgf_def, map_sub, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul,
      smul_eq_mul, mul_zero, add_zero, PowerSeries.derivative_pow]
    change d⁄dX rootedTreeEgf -
      PowerSeries.C (1 / 2 : ℝ) * (2 * rootedTreeEgf ^ 1 * d⁄dX rootedTreeEgf) = _
    rw [pow_one]
    linear_combination -C_half_mul_two * (rootedTreeEgf * d⁄dX rootedTreeEgf)
  rw [show PowerSeries.X * d⁄dX unrootedTreeEgf =
    (1 - rootedTreeEgf) * (PowerSeries.X * d⁄dX rootedTreeEgf) by rw [hd]; ring]
  exact one_sub_rootedTreeEgf_mul_X_deriv

theorem coeff_unrootedTreeEgf (k : ℕ) :
    PowerSeries.coeff k unrootedTreeEgf = (treeFormula k : ℝ) / (k.factorial : ℝ) := by
  cases k with
  | zero => simp
  | succ m =>
    have hmul : ((m + 1 : ℕ) : ℝ) * PowerSeries.coeff (m + 1) unrootedTreeEgf =
        PowerSeries.coeff (m + 1) rootedTreeEgf := by
      have h := congrArg (PowerSeries.coeff (m + 1)) X_mul_derivative_unrootedTreeEgf
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at h
      simpa [mul_comm] using h
    rw [coeff_rootedTreeEgf_of_pos (Nat.succ_pos m), show m.succ - 1 = m from rfl,
      show m.succ = m + 1 from rfl] at hmul
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow : ((m + 1 : ℕ) : ℝ) ^ m = ((m + 1 : ℕ) : ℝ) * (treeFormula (m + 1) : ℝ) := by
      rw [cast_treeFormula_eq_zpow (Nat.succ_pos m)]
      have he : (m : ℤ) = 1 + (((m + 1 : ℕ) : ℤ) - 2) := by omega
      rw [← zpow_natCast, he, zpow_add₀ hm1, zpow_one]
    rw [hpow] at hmul
    exact mul_left_cancel₀ hm1 (by rw [hmul, mul_div_assoc'])

theorem unrootedTreeEgf_eq_egf :
    unrootedTreeEgf = PowerSeries.egf (fun k ↦ (treeFormula k : ℝ)) := by
  ext k; simp [coeff_unrootedTreeEgf, PowerSeries.coeff_egf, div_eq_inv_mul]

/-- Exponential generating function $F(X) = \exp(U(X)) = \sum_{n \ge 0} \frac{A(n)}{n!} X^n$
of labeled forests on `Fin n`. -/
noncomputable def forestEgf : ℝ⟦X⟧ :=
  (PowerSeries.exp ℝ).subst unrootedTreeEgf

theorem forestEgf_def : forestEgf = (PowerSeries.exp ℝ).subst unrootedTreeEgf := by rfl

@[simp]
theorem constantCoeff_forestEgf : PowerSeries.constantCoeff forestEgf = 1 := by
  rw [forestEgf_def, PowerSeries.constantCoeff_subst_exp constantCoeff_unrootedTreeEgf]

theorem X_mul_derivative_forestEgf :
    PowerSeries.X * d⁄dX forestEgf = rootedTreeEgf * forestEgf := by
  rw [forestEgf_def, PowerSeries.derivative_subst hasSubst_unrootedTreeEgf,
    PowerSeries.derivative_exp]
  linear_combination (PowerSeries.exp ℝ).subst unrootedTreeEgf * X_mul_derivative_unrootedTreeEgf

private theorem rootedTreeEgf_eq_egf :
    rootedTreeEgf = PowerSeries.egf (fun k ↦ (k : ℝ) * (treeFormula k : ℝ)) := by
  rw [← X_mul_derivative_unrootedTreeEgf, unrootedTreeEgf_eq_egf, PowerSeries.X_mul_derivative_egf]

private theorem sum_range_eq_sum_Icc_succ (m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + 1), f (k + 1) = ∑ k ∈ Finset.Icc 1 (m + 1), f k := by
  have h1 := Finset.sum_Ico_add (fun k ↦ f k) 0 (m + 1) 1
  simp only [zero_add, ← Finset.range_eq_Ico] at h1
  rw [← Finset.Ico_succ_right_eq_Icc, show Order.succ (m + 1) = m + 1 + 1 from rfl, ← h1]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]

private theorem sum_antidiag_choose_succ_eq_Icc (m : ℕ) (a b : ℕ → ℝ) :
    (∑ ij ∈ Finset.antidiagonal (m + 1),
        ((m + 1).choose ij.1 : ℝ) * ((ij.1 : ℝ) * a ij.1) * b ij.2) =
      (m + 1 : ℝ) * ∑ k ∈ Finset.Icc 1 (m + 1),
        (m.choose (k - 1) : ℝ) * a k * b (m + 1 - k) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ ((m + 1).choose i : ℝ) * ((i : ℝ) * a i) * b j) (m + 1), Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  rw [Finset.mul_sum, ← sum_range_eq_sum_Icc_succ m
    (fun k ↦ (m + 1 : ℝ) * ((m.choose (k - 1) : ℝ) * a k * b (m + 1 - k)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Nat.add_sub_cancel]
  have hch := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq m k).symm
  push_cast at hch
  calc ((m + 1).choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * a (k + 1)) * b (m + 1 - (k + 1))
      = (((m + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1)) * (a (k + 1) * b (m + 1 - (k + 1))) := by
        push_cast; ring
    _ = ((m : ℝ) + 1) * (m.choose k : ℝ) * (a (k + 1) * b (m + 1 - (k + 1))) := by rw [hch]
    _ = ((m : ℝ) + 1) * ((m.choose k : ℝ) * a (k + 1) * b (m + 1 - (k + 1))) := by ring

private theorem sum_antidiag_choose_eq_Icc (m : ℕ) (a b : ℕ → ℝ) (ha0 : a 0 = 0) :
    (∑ ij ∈ Finset.antidiagonal (m + 1), ((m + 1).choose ij.1 : ℝ) * a ij.1 * b ij.2) =
      ∑ k ∈ Finset.Icc 1 (m + 1), ((m + 1).choose k : ℝ) * a k * b (m + 1 - k) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ ((m + 1).choose i : ℝ) * a i * b j) (m + 1), Finset.sum_range_succ']
  simp only [ha0, mul_zero, zero_mul, add_zero]
  exact sum_range_eq_sum_Icc_succ m (fun k ↦ ((m + 1).choose k : ℝ) * a k * b (m + 1 - k))

theorem forestEgf_eq_egf :
    forestEgf = PowerSeries.egf (fun n ↦ (forestCount n : ℝ)) := by
  let F0 : ℝ⟦X⟧ := PowerSeries.egf (fun n ↦ (forestCount n : ℝ))
  have hF0_ode : PowerSeries.X * d⁄dX F0 = rootedTreeEgf * F0 := by
    rw [show PowerSeries.X * d⁄dX F0 = PowerSeries.egf (fun n ↦ (n : ℝ) * (forestCount n : ℝ))
        from PowerSeries.X_mul_derivative_egf _, rootedTreeEgf_eq_egf, PowerSeries.egf_mul]
    congr 1; funext n
    cases n with
    | zero => simp
    | succ m =>
      rw [sum_antidiag_choose_succ_eq_Icc m (fun k ↦ (treeFormula k : ℝ))
        (fun k ↦ (forestCount k : ℝ)), forestCount_recurrence (Nat.succ_pos m)]
      push_cast; rfl
  let D : ℝ⟦X⟧ := forestEgf - F0
  have hD0 : PowerSeries.constantCoeff D = 0 := by simp [D, F0]
  have hD_ode : PowerSeries.X * d⁄dX D = rootedTreeEgf * D := by
    rw [show d⁄dX D = d⁄dX forestEgf - d⁄dX F0 from map_sub _ _ _, mul_sub, mul_sub,
      X_mul_derivative_forestEgf, hF0_ode]
  suffices h : ∀ n, PowerSeries.coeff n D = 0 from
    sub_eq_zero.mp (PowerSeries.ext fun n ↦ by rw [h n, map_zero])
  intro n
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ k =>
      have hk : ((k + 1 : ℕ) : ℝ) * PowerSeries.coeff (k + 1) D =
          PowerSeries.coeff (k + 1) (rootedTreeEgf * D) := by
        have hc := congrArg (PowerSeries.coeff (k + 1)) hD_ode
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hc
        simpa [mul_comm] using hc
      rw [PowerSeries.coeff_mul, Finset.sum_eq_zero (fun ij hij ↦ by
        have hij' : ij.1 + ij.2 = k + 1 := Finset.mem_antidiagonal.mp hij
        rcases Nat.eq_zero_or_pos ij.1 with h0 | _
        · rw [h0, coeff_zero_rootedTreeEgf, zero_mul]
        · rw [ih ij.2 (by omega), mul_zero])] at hk
      exact (mul_eq_zero.mp hk).resolve_left (by positivity)

theorem coeff_forestEgf (n : ℕ) :
    PowerSeries.coeff n forestEgf = (forestCount n : ℝ) / (n.factorial : ℝ) := by
  rw [forestEgf_eq_egf]; simp [PowerSeries.coeff_egf, div_eq_inv_mul]

theorem unrootedTreeEgf_mul_forestEgf_eq_egf :
    unrootedTreeEgf * forestEgf = PowerSeries.egf (fun n ↦ (sumComp n : ℝ)) := by
  rw [unrootedTreeEgf_eq_egf, forestEgf_eq_egf, PowerSeries.egf_mul]
  congr 1; funext n
  cases n with
  | zero => simp
  | succ m =>
    rw [sum_antidiag_choose_eq_Icc m (fun k ↦ (treeFormula k : ℝ))
      (fun k ↦ (forestCount k : ℝ)) (by simp), sumComp_recurrence]
    push_cast; rfl

theorem coeff_unrootedTreeEgf_mul_forestEgf (n : ℕ) :
    PowerSeries.coeff n (unrootedTreeEgf * forestEgf) =
      (sumComp n : ℝ) / (n.factorial : ℝ) := by
  rw [unrootedTreeEgf_mul_forestEgf_eq_egf]; simp [PowerSeries.coeff_egf, div_eq_inv_mul]

theorem unrootedTreeEgf_sq_mul_forestEgf_eq_egf :
    unrootedTreeEgf ^ 2 * forestEgf = PowerSeries.egf (fun n ↦ (sumCompFalling n : ℝ)) := by
  rw [pow_two, mul_assoc, unrootedTreeEgf_mul_forestEgf_eq_egf, unrootedTreeEgf_eq_egf,
    PowerSeries.egf_mul]
  congr 1; funext n
  cases n with
  | zero =>
    have h0 : sumCompFalling 0 = 0 := by
      rw [sumCompFalling_def]; refine Finset.sum_eq_zero fun F _ ↦ ?_
      rw [compCount_def]; simp [Subsingleton.elim F ⊥]
    simp [h0]
  | succ m =>
    rw [sum_antidiag_choose_eq_Icc m (fun k ↦ (treeFormula k : ℝ))
      (fun k ↦ (sumComp k : ℝ)) (by simp), sumCompFalling_recurrence]
    push_cast; rfl

theorem coeff_unrootedTreeEgf_sq_mul_forestEgf (n : ℕ) :
    PowerSeries.coeff n (unrootedTreeEgf ^ 2 * forestEgf) =
      (sumCompFalling n : ℝ) / (n.factorial : ℝ) := by
  rw [unrootedTreeEgf_sq_mul_forestEgf_eq_egf]; simp [PowerSeries.coeff_egf, div_eq_inv_mul]

/-- Bivariate exponential generating function $\exp(y U(X))$ in
$\mathbb{R}[y]\llbracket X \rrbracket$ for labeled forests with $y$ marking components. -/
noncomputable def bivariateForestEgf : (Polynomial ℝ)⟦X⟧ :=
  (PowerSeries.exp (Polynomial ℝ)).subst
    (PowerSeries.C Polynomial.X * unrootedTreeEgf.map Polynomial.C)

theorem bivariateForestEgf_def :
    bivariateForestEgf =
      (PowerSeries.exp (Polynomial ℝ)).subst
        (PowerSeries.C Polynomial.X * unrootedTreeEgf.map Polynomial.C) := by rfl

private theorem constantCoeff_C_X_mul_map_unrootedTreeEgf :
    PowerSeries.constantCoeff
      (PowerSeries.C Polynomial.X * unrootedTreeEgf.map Polynomial.C) = 0 := by
  rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (unrootedTreeEgf.map Polynomial.C),
    PowerSeries.coeff_map, coeff_zero_unrootedTreeEgf, map_zero, mul_zero]

private theorem polyDeriv_map_C (f : ℝ⟦X⟧) :
    PowerSeries.polyDeriv (f.map Polynomial.C) = 0 := by ext n; simp

theorem evalY_bivariateForestEgf (u : ℝ) :
    PowerSeries.evalY u bivariateForestEgf =
      (PowerSeries.exp ℝ).subst (PowerSeries.C u * unrootedTreeEgf) := by
  rw [bivariateForestEgf_def, PowerSeries.evalY_subst u _
    (.of_constantCoeff_zero' constantCoeff_C_X_mul_map_unrootedTreeEgf)]
  have hexp : PowerSeries.evalY u (PowerSeries.exp (Polynomial ℝ)) = PowerSeries.exp ℝ := by
    ext k; simp [PowerSeries.evalY_def]
  have harg : PowerSeries.evalY u
      (PowerSeries.C Polynomial.X * unrootedTreeEgf.map Polynomial.C) =
      PowerSeries.C u * unrootedTreeEgf := by
    rw [map_mul, PowerSeries.evalY_C_X]; congr 1; ext k; simp
  rw [hexp, harg]

theorem evalY_one_bivariateForestEgf :
    PowerSeries.evalY 1 bivariateForestEgf = forestEgf := by
  rw [evalY_bivariateForestEgf 1, map_one, one_mul, forestEgf_def]

theorem polyDeriv_bivariateForestEgf :
    PowerSeries.polyDeriv bivariateForestEgf =
      unrootedTreeEgf.map Polynomial.C * bivariateForestEgf := by
  rw [bivariateForestEgf_def, PowerSeries.polyDeriv_subst _
    constantCoeff_C_X_mul_map_unrootedTreeEgf]
  have hpd_exp : PowerSeries.polyDeriv (PowerSeries.exp (Polynomial ℝ)) = 0 := by
    ext n
    rw [PowerSeries.coeff_polyDeriv, PowerSeries.coeff_exp, map_zero,
      show algebraMap ℚ (Polynomial ℝ) (1 / (n.factorial : ℚ)) =
        Polynomial.C ((1 / (n.factorial : ℚ) : ℚ) : ℝ) by simp,
      Polynomial.derivative_C]
  have hsub0 : (0 : (Polynomial ℝ)⟦X⟧).subst
      (PowerSeries.C Polynomial.X * unrootedTreeEgf.map Polynomial.C) = 0 :=
    PowerSeries.subst_zero _
  have hpd_arg :
      PowerSeries.polyDeriv (PowerSeries.C Polynomial.X * unrootedTreeEgf.map Polynomial.C) =
        unrootedTreeEgf.map Polynomial.C := by
    rw [PowerSeries.polyDeriv_mul, PowerSeries.polyDeriv_C_X, one_mul, polyDeriv_map_C,
      mul_zero, add_zero]
  rw [hpd_exp, hsub0, zero_add, PowerSeries.derivative_exp, hpd_arg, mul_comm]

theorem evalY_one_polyDeriv_bivariateForestEgf :
    PowerSeries.evalY 1 (PowerSeries.polyDeriv bivariateForestEgf) =
      unrootedTreeEgf * forestEgf := by
  rw [polyDeriv_bivariateForestEgf, map_mul, evalY_one_bivariateForestEgf]
  congr 1; ext k; simp

theorem evalY_one_polyDeriv_polyDeriv_bivariateForestEgf :
    PowerSeries.evalY 1 (PowerSeries.polyDeriv (PowerSeries.polyDeriv bivariateForestEgf)) =
      unrootedTreeEgf ^ 2 * forestEgf := by
  rw [polyDeriv_bivariateForestEgf, PowerSeries.polyDeriv_mul, polyDeriv_map_C, zero_mul,
    zero_add, polyDeriv_bivariateForestEgf, map_mul, map_mul, evalY_one_bivariateForestEgf,
    pow_two, mul_assoc]
  have hmap : PowerSeries.evalY 1 (unrootedTreeEgf.map Polynomial.C) = unrootedTreeEgf := by
    ext k; simp
  rw [hmap]

theorem coeff_rootedTreeEgf_sq_add_cube {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k (rootedTreeEgf ^ 2 + rootedTreeEgf ^ 3) =
      (treeDegSqSum k : ℝ) / ((k - 1).factorial : ℝ) := by
  rw [map_add, treeDegSqSum_eq_formula]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [coeff_rootedTreeEgf_pow_of_lt]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk2) with rfl | hk3
  · have h2 := factorial_mul_coeff_rootedTreeEgf_pow_of_le (r := 2) (n := 2) (by omega) (by omega)
    rw [coeff_rootedTreeEgf_pow_of_lt (r := 3) (n := 2) (by omega), add_zero]
    norm_num [Finset.prod_range_succ] at h2 ⊢; linarith
  · have hfac1 : ((k - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk_sub : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
    have h2 := factorial_mul_coeff_rootedTreeEgf_pow_of_le (r := 2) (n := k) (by omega) (by omega)
    have h3 := factorial_mul_coeff_rootedTreeEgf_pow_of_le (r := 3) (n := k) (by omega) (by omega)
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
      Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat] at h2 h3
    have hz2 : (k : ℝ) ^ ((k : ℤ) - 2 - 1) = (k : ℝ) * (k : ℝ) ^ ((k : ℤ) - 4) := by
      rw [show ((k : ℤ) - 2 - 1) = 1 + ((k : ℤ) - 4) by omega, zpow_add₀ hk0, zpow_one]
    have hz3 : (k : ℝ) ^ ((k : ℤ) - 3 - 1) = (k : ℝ) ^ ((k : ℤ) - 4) := by congr 1; omega
    rw [hz2] at h2; rw [hz3] at h3
    have hsum : (k.factorial : ℝ) *
        (PowerSeries.coeff k (rootedTreeEgf ^ 2) + PowerSeries.coeff k (rootedTreeEgf ^ 3)) =
        (k : ℝ) * (treeDegSqFormula k : ℝ) := by
      rw [mul_add, h2, h3, cast_treeDegSqFormula_eq_poly_zpow hk]; ring
    rw [hk_sub] at hsum
    have hdiv : ((k - 1).factorial : ℝ) *
        (PowerSeries.coeff k (rootedTreeEgf ^ 2) + PowerSeries.coeff k (rootedTreeEgf ^ 3)) =
        (treeDegSqFormula k : ℝ) := mul_left_cancel₀ hk0 (by linarith)
    exact (eq_div_iff hfac1).mpr (by linarith)

theorem rootedTreeEgf_sq_add_cube_eq_egf :
    rootedTreeEgf ^ 2 + rootedTreeEgf ^ 3 =
      PowerSeries.egf (fun k ↦ (k : ℝ) * (treeDegSqSum k : ℝ)) := by
  ext k
  cases k with
  | zero => simp
  | succ m =>
    rw [coeff_rootedTreeEgf_sq_add_cube (Nat.succ_pos m), PowerSeries.coeff_egf,
      show m.succ - 1 = m from rfl, show m.succ = m + 1 from rfl, Nat.factorial_succ]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast; field_simp

theorem rootedTreeEgf_sq_add_cube_mul_forestEgf :
    (rootedTreeEgf ^ 2 + rootedTreeEgf ^ 3) * forestEgf =
      (8 : ℝ) • (PowerSeries.X * d⁄dX forestEgf) -
        (2 : ℝ) • (PowerSeries.X * d⁄dX (unrootedTreeEgf * forestEgf)) -
        (6 : ℝ) • (unrootedTreeEgf * forestEgf) := by
  have hUF : PowerSeries.X * d⁄dX (unrootedTreeEgf * forestEgf) =
      (rootedTreeEgf + unrootedTreeEgf * rootedTreeEgf) * forestEgf := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    calc PowerSeries.X * (unrootedTreeEgf * d⁄dX forestEgf) +
          PowerSeries.X * (forestEgf * d⁄dX unrootedTreeEgf)
        = (PowerSeries.X * d⁄dX unrootedTreeEgf) * forestEgf +
            unrootedTreeEgf * (PowerSeries.X * d⁄dX forestEgf) := by ring
      _ = (rootedTreeEgf + unrootedTreeEgf * rootedTreeEgf) * forestEgf := by
            rw [X_mul_derivative_unrootedTreeEgf, X_mul_derivative_forestEgf]; ring
  rw [X_mul_derivative_forestEgf, hUF, unrootedTreeEgf_def]
  simp only [PowerSeries.smul_eq_C_mul]
  have hC8 : PowerSeries.C (8 : ℝ) = (8 : ℝ⟦X⟧) := by ext n; simp [map_ofNat]
  have hC2 : PowerSeries.C (2 : ℝ) = (2 : ℝ⟦X⟧) := by ext n; simp [map_ofNat]
  have hC6 : PowerSeries.C (6 : ℝ) = (6 : ℝ⟦X⟧) := by ext n; simp [map_ofNat]
  rw [hC8, hC2, hC6]
  have hmain : (rootedTreeEgf ^ 2 + rootedTreeEgf ^ 3) * forestEgf -
      (8 * (rootedTreeEgf * forestEgf) -
        2 * ((rootedTreeEgf + (rootedTreeEgf - PowerSeries.C (1 / 2) * rootedTreeEgf ^ 2) *
          rootedTreeEgf) * forestEgf) -
        6 * ((rootedTreeEgf - PowerSeries.C (1 / 2) * rootedTreeEgf ^ 2) * forestEgf)) =
      (3 * rootedTreeEgf ^ 2 + rootedTreeEgf ^ 3) * forestEgf *
        (1 - PowerSeries.C (1 / 2 : ℝ) * 2) := by ring
  rw [C_half_mul_two, sub_self, mul_zero, sub_eq_zero] at hmain
  exact hmain

theorem sumDegSq_eq_linear_forestCount_sumComp {n : ℕ} (hn : 1 ≤ n) :
    (sumDegSq n : ℝ) =
      8 * (n : ℝ) * (forestCount n : ℝ) - (2 * (n : ℝ) + 6) * (sumComp n : ℝ) := by
  have hLHS :
      (n.factorial : ℝ) *
          PowerSeries.coeff n ((rootedTreeEgf ^ 2 + rootedTreeEgf ^ 3) * forestEgf) =
        (sumDegSq n : ℝ) := by
    rw [rootedTreeEgf_sq_add_cube_eq_egf, forestEgf_eq_egf, PowerSeries.egf_mul,
      PowerSeries.coeff_egf]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have hnfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [← mul_assoc, mul_one_div_cancel hnfac, one_mul]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [sum_antidiag_choose_succ_eq_Icc m (fun k ↦ (treeDegSqSum k : ℝ))
      (fun k ↦ (forestCount k : ℝ)), sumDegSq_recurrence (Nat.succ_pos m)]
    push_cast; rfl
  have hRHS := congrArg (fun P : ℝ⟦X⟧ ↦ (n.factorial : ℝ) * PowerSeries.coeff n P)
    rootedTreeEgf_sq_add_cube_mul_forestEgf
  rw [hLHS] at hRHS
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hnfac : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [map_sub, map_smul, smul_eq_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_derivative, coeff_forestEgf, coeff_unrootedTreeEgf_mul_forestEgf] at hRHS
  rw [hRHS]; field_simp; push_cast; ring

theorem meanDegSq_eq_of_meanComp {n : ℕ} (hn : 1 ≤ n) :
    meanDegSq n = 8 * (n : ℝ) - (2 * (n : ℝ) + 6) * meanComp n := by
  have hA : (forestCount n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (forestCount_ne_zero n)
  rw [meanDegSq_eq_div, meanComp_eq_div, sumDegSq_eq_linear_forestCount_sumComp hn]; field_simp

/-! ### Part 2: Convergent Series Evaluations at $z = e^{-1}$ -/

private theorem real_exp_eq_tsum (x : ℝ) :
    Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem exp_neg_natCast (n : ℕ) : (Real.exp (-1)) ^ n = Real.exp (-(n : ℝ)) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private theorem sqrt_exp_one : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
  rw [Real.sqrt_eq_rpow, Real.exp_one_rpow]

theorem coeff_rootedTreeEgf_mul_exp_neg_le {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n rootedTreeEgf * Real.exp (-(n : ℝ)) ≤
      1 / (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfac_lo :
      Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) :=
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))).trans
      (Real.stirling_robbins_lt_factorial hn).le
  have hexp_pow : ((n : ℝ) / Real.exp 1) ^ n = (n : ℝ) ^ n * Real.exp (-(n : ℝ)) := by
    rw [div_pow, ← exp_neg_natCast, Real.exp_neg, inv_pow, div_eq_mul_inv]
  have hsqrt_mul : Real.sqrt (2 * Real.pi * (n : ℝ)) =
      Real.sqrt (2 * Real.pi) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow]
  have hn_pow_split : (n : ℝ) ^ (n - 1) = (n : ℝ) ^ n / (n : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_div_cancel_right₀ _ hn_pos.ne']
  have hrpow_add : (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 := Real.rpow_add hn_pos 1 (1 / 2)
    rw [Real.rpow_one] at h1; norm_num at h1; exact h1.symm
  rw [coeff_rootedTreeEgf_of_pos hn]
  calc (n : ℝ) ^ (n - 1) / (n.factorial : ℝ) * Real.exp (-(n : ℝ))
      = ((n : ℝ) ^ (n - 1) * Real.exp (-(n : ℝ))) / (n.factorial : ℝ) := by ring
    _ ≤ ((n : ℝ) ^ (n - 1) * Real.exp (-(n : ℝ))) /
          (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_lo
    _ = 1 / (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [hexp_pow, hsqrt_mul, hn_pow_split, ← hrpow_add]
        have h1 : (n : ℝ) ^ n ≠ 0 := pow_ne_zero _ hn_pos.ne'
        have h2 : Real.exp (-(n : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
        have h3 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
        have h4 : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        field_simp

theorem summable_coeff_rootedTreeEgf_mul_exp_neg :
    Summable (fun n ↦ PowerSeries.coeff n rootedTreeEgf * Real.exp (-(n : ℝ))) := by
  have hp : Summable (fun n : ℕ ↦ 1 / (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ (3 / 2 : ℝ))) :=
    ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left
      (1 / Real.sqrt (2 * Real.pi))).congr fun n ↦ by ring
  refine hp.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · cases n with
    | zero => simp
    | succ k => rw [coeff_rootedTreeEgf_of_pos (Nat.succ_pos k)]; positivity
  · cases n with
    | zero => simp
    | succ k => exact coeff_rootedTreeEgf_mul_exp_neg_le (Nat.succ_pos k)

/-- Absolute convergence predicate on the closed disk $|z| \le e^{-1}$ for `P : ℝ⟦X⟧`. -/
def IsWNorm (P : ℝ⟦X⟧) : Prop :=
  Summable (fun n ↦ |PowerSeries.coeff n P| * Real.exp (-(n : ℝ)))

theorem isWNorm_iff (P : ℝ⟦X⟧) :
    IsWNorm P ↔ Summable (fun n ↦ |PowerSeries.coeff n P| * Real.exp (-(n : ℝ))) := by rfl

/-- Weighted $\ell^1(e^{-n})$ norm on `ℝ⟦X⟧`. -/
noncomputable def wNorm (P : ℝ⟦X⟧) : ℝ :=
  ∑' n, |PowerSeries.coeff n P| * Real.exp (-(n : ℝ))

theorem wNorm_def (P : ℝ⟦X⟧) :
    wNorm P = ∑' n, |PowerSeries.coeff n P| * Real.exp (-(n : ℝ)) := by rfl

theorem wNorm_nonneg (P : ℝ⟦X⟧) : 0 ≤ wNorm P := by
  rw [wNorm_def]; exact tsum_nonneg fun _ ↦ by positivity

theorem isWNorm_le_tsum {P : ℝ⟦X⟧} (hP : IsWNorm P) (n : ℕ) :
    |PowerSeries.coeff n P| * Real.exp (-(n : ℝ)) ≤ wNorm P := by
  rw [wNorm_def]; exact ((isWNorm_iff P).mp hP).le_tsum n fun _ _ ↦ by positivity

/-- Convergent real power-series evaluation $\sum_{n=0}^\infty ([X^n] P) z^n$. -/
noncomputable def evalSeries (P : ℝ⟦X⟧) (z : ℝ) : ℝ :=
  ∑' n, PowerSeries.coeff n P * z ^ n

theorem evalSeries_def (P : ℝ⟦X⟧) (z : ℝ) :
    evalSeries P z = ∑' n, PowerSeries.coeff n P * z ^ n := by rfl

theorem isWNorm_rootedTreeEgf : IsWNorm rootedTreeEgf :=
  summable_coeff_rootedTreeEgf_mul_exp_neg.congr fun n ↦ by
    have hnn : 0 ≤ PowerSeries.coeff n rootedTreeEgf := by
      cases n with
      | zero => simp
      | succ k => rw [coeff_rootedTreeEgf_of_pos (Nat.succ_pos k)]; positivity
    rw [abs_of_nonneg hnn]

theorem isWNorm_C (c : ℝ) : IsWNorm (PowerSeries.C c) :=
  summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    simp only [Finset.mem_singleton] at hn; simp [PowerSeries.coeff_C, hn]

theorem isWNorm_X : IsWNorm PowerSeries.X :=
  summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
    simp only [Finset.mem_singleton] at hn; simp [PowerSeries.coeff_X, hn]

theorem isWNorm_one : IsWNorm 1 := by simpa using isWNorm_C 1
theorem wNorm_one : wNorm 1 = 1 := by
  rw [wNorm, tsum_eq_single 0] <;> simp +contextual [PowerSeries.coeff_one]

theorem isWNorm_add {P Q : ℝ⟦X⟧} (hP : IsWNorm P) (hQ : IsWNorm Q) : IsWNorm (P + Q) :=
  (hP.add hQ).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
    rw [map_add, ← add_mul]; exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le

theorem wNorm_add_le {P Q : ℝ⟦X⟧} (hP : IsWNorm P) (hQ : IsWNorm Q) :
    wNorm (P + Q) ≤ wNorm P + wNorm Q := by
  rw [wNorm, wNorm, wNorm, ← hP.tsum_add hQ]
  exact (isWNorm_add hP hQ).tsum_le_tsum (fun n ↦ by
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le) (hP.add hQ)

theorem isWNorm_neg {P : ℝ⟦X⟧} (hP : IsWNorm P) : IsWNorm (-P) := by
  simpa [IsWNorm] using hP

theorem wNorm_neg (P : ℝ⟦X⟧) : wNorm (-P) = wNorm P := by simp [wNorm]

theorem isWNorm_sub {P Q : ℝ⟦X⟧} (hP : IsWNorm P) (hQ : IsWNorm Q) : IsWNorm (P - Q) := by
  rw [sub_eq_add_neg]; exact isWNorm_add hP (isWNorm_neg hQ)

theorem wNorm_sub_le {P Q : ℝ⟦X⟧} (hP : IsWNorm P) (hQ : IsWNorm Q) :
    wNorm (P - Q) ≤ wNorm P + wNorm Q := by
  rw [sub_eq_add_neg, ← wNorm_neg Q]; exact wNorm_add_le hP (isWNorm_neg hQ)

theorem isWNorm_smul (c : ℝ) {P : ℝ⟦X⟧} (hP : IsWNorm P) : IsWNorm (c • P) :=
  (hP.mul_left |c|).congr fun n ↦ by rw [PowerSeries.coeff_smul, smul_eq_mul, abs_mul, mul_assoc]

theorem wNorm_smul (c : ℝ) (P : ℝ⟦X⟧) : wNorm (c • P) = |c| * wNorm P := by
  rw [wNorm, wNorm, ← tsum_mul_left]; congr 1; funext n
  rw [PowerSeries.coeff_smul, smul_eq_mul, abs_mul, mul_assoc]

private theorem exp_neg_antidiag (ij : ℕ × ℕ) (n : ℕ) (h : ij.1 + ij.2 = n) :
    Real.exp (-(n : ℝ)) = Real.exp (-(ij.1 : ℝ)) * Real.exp (-(ij.2 : ℝ)) := by
  rw [← Real.exp_add]; congr 1
  have : (n : ℝ) = (ij.1 : ℝ) + (ij.2 : ℝ) := by exact_mod_cast h.symm
  linarith

private theorem isWNorm_mul_aux {P Q : ℝ⟦X⟧} (hP : IsWNorm P) (hQ : IsWNorm Q) :
    Summable (fun n ↦ ∑ kl ∈ Finset.antidiagonal n,
      (|PowerSeries.coeff kl.1 P| * Real.exp (-(kl.1 : ℝ))) *
        (|PowerSeries.coeff kl.2 Q| * Real.exp (-(kl.2 : ℝ)))) ∧
    (∑' n, ∑ kl ∈ Finset.antidiagonal n,
      (|PowerSeries.coeff kl.1 P| * Real.exp (-(kl.1 : ℝ))) *
        (|PowerSeries.coeff kl.2 Q| * Real.exp (-(kl.2 : ℝ)))) = wNorm P * wNorm Q ∧
    ∀ n : ℕ, |PowerSeries.coeff n (P * Q)| * Real.exp (-(n : ℝ)) ≤
      ∑ kl ∈ Finset.antidiagonal n,
        (|PowerSeries.coeff kl.1 P| * Real.exp (-(kl.1 : ℝ))) *
          (|PowerSeries.coeff kl.2 Q| * Real.exp (-(kl.2 : ℝ))) := by
  have hP' : Summable fun n ↦ ‖|PowerSeries.coeff n P| * Real.exp (-(n : ℝ))‖ :=
    hP.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm
  have hQ' : Summable fun n ↦ ‖|PowerSeries.coeff n Q| * Real.exp (-(n : ℝ))‖ :=
    hQ.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm
  refine ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hP' hQ').congr fun n ↦
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity),
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP' hQ').symm, fun n ↦ ?_⟩
  rw [PowerSeries.coeff_mul]
  calc |∑ kl ∈ Finset.antidiagonal n, PowerSeries.coeff kl.1 P * PowerSeries.coeff kl.2 Q| *
        Real.exp (-(n : ℝ))
      ≤ (∑ kl ∈ Finset.antidiagonal n, |PowerSeries.coeff kl.1 P * PowerSeries.coeff kl.2 Q|) *
          Real.exp (-(n : ℝ)) :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ = ∑ kl ∈ Finset.antidiagonal n,
          (|PowerSeries.coeff kl.1 P| * Real.exp (-(kl.1 : ℝ))) *
            (|PowerSeries.coeff kl.2 Q| * Real.exp (-(kl.2 : ℝ))) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun kl hkl ↦ ?_
        rw [abs_mul, exp_neg_antidiag kl n (Finset.mem_antidiagonal.mp hkl)]; ring

theorem isWNorm_mul {P Q : ℝ⟦X⟧} (hP : IsWNorm P) (hQ : IsWNorm Q) : IsWNorm (P * Q) :=
  let ⟨hs, _, hle⟩ := isWNorm_mul_aux hP hQ; hs.of_nonneg_of_le (fun _ ↦ by positivity) hle

theorem wNorm_mul_le {P Q : ℝ⟦X⟧} (hP : IsWNorm P) (hQ : IsWNorm Q) :
    wNorm (P * Q) ≤ wNorm P * wNorm Q :=
  let ⟨hs, heq, hle⟩ := isWNorm_mul_aux hP hQ
  ((isWNorm_mul hP hQ).tsum_le_tsum hle hs).trans_eq heq

theorem isWNorm_pow {P : ℝ⟦X⟧} (hP : IsWNorm P) (k : ℕ) : IsWNorm (P ^ k) := by
  induction k with
  | zero => simp [isWNorm_one]
  | succ k ih => rw [pow_succ]; exact isWNorm_mul ih hP

theorem wNorm_pow_le {P : ℝ⟦X⟧} (hP : IsWNorm P) (k : ℕ) :
    wNorm (P ^ k) ≤ wNorm P ^ k := by
  induction k with
  | zero => simp [wNorm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (wNorm_mul_le (isWNorm_pow hP k) hP).trans
      (mul_le_mul_of_nonneg_right ih (tsum_nonneg fun _ ↦ by positivity))


theorem isWNorm_summable_mul_pow_le {P : ℝ⟦X⟧} (hP : IsWNorm P) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ Real.exp (-1)) : Summable fun n ↦ |PowerSeries.coeff n P| * r ^ n :=
  ((isWNorm_iff P).mp hP).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
    rw [← exp_neg_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr n) (abs_nonneg _)

theorem summable_norm_eval_of_isWNorm {P : ℝ⟦X⟧} (hP : IsWNorm P) {z : ℝ}
    (hz : |z| ≤ Real.exp (-1)) : Summable fun n ↦ ‖PowerSeries.coeff n P * z ^ n‖ :=
  hP.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, ← exp_neg_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz n) (abs_nonneg _)

private theorem summable_eval_of_isWNorm {P : ℝ⟦X⟧} (hP : IsWNorm P) {z : ℝ}
    (hz : |z| ≤ Real.exp (-1)) : Summable fun n ↦ PowerSeries.coeff n P * z ^ n :=
  (summable_norm_eval_of_isWNorm hP hz).of_norm

theorem evalSeries_X (z : ℝ) : evalSeries PowerSeries.X z = z := by
  rw [evalSeries_def, tsum_eq_single 1] <;> simp +contextual [PowerSeries.coeff_X]

theorem evalSeries_C (c z : ℝ) : evalSeries (PowerSeries.C c) z = c := by
  rw [evalSeries_def, tsum_eq_single 0] <;> simp +contextual [PowerSeries.coeff_C]

theorem evalSeries_one (z : ℝ) : evalSeries 1 z = 1 := by simpa using evalSeries_C 1 z

theorem evalSeries_sub {P Q : ℝ⟦X⟧} (hP : IsWNorm P) (hQ : IsWNorm Q) {z : ℝ}
    (hz : |z| ≤ Real.exp (-1)) : evalSeries (P - Q) z = evalSeries P z - evalSeries Q z := by
  rw [evalSeries_def, evalSeries_def, evalSeries_def,
    ← (summable_eval_of_isWNorm hP hz).tsum_sub (summable_eval_of_isWNorm hQ hz)]
  congr 1; funext n; simp [sub_mul]

theorem evalSeries_mul {P Q : ℝ⟦X⟧} (hP : IsWNorm P) (hQ : IsWNorm Q) {z : ℝ}
    (hz : |z| ≤ Real.exp (-1)) : evalSeries (P * Q) z = evalSeries P z * evalSeries Q z := by
  rw [evalSeries_def, evalSeries_def, evalSeries_def,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_eval_of_isWNorm hP hz) (summable_norm_eval_of_isWNorm hQ hz)]
  congr 1; funext n; rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring

theorem evalSeries_pow {P : ℝ⟦X⟧} (hP : IsWNorm P) (k : ℕ) {z : ℝ}
    (hz : |z| ≤ Real.exp (-1)) : evalSeries (P ^ k) z = (evalSeries P z) ^ k := by
  induction k with
  | zero => simp [evalSeries_one]
  | succ k ih => rw [pow_succ, pow_succ, evalSeries_mul (isWNorm_pow hP k) hP hz, ih]

private theorem tsum_comm_of_summable_norm {f : ℕ → ℕ → ℝ}
    (hf1 : ∀ m, Summable fun n ↦ ‖f m n‖) (hf2 : Summable fun m ↦ ∑' n, ‖f m n‖) :
    (∑' m, ∑' n, f m n) = ∑' n, ∑' m, f m n := by
  have hp_norm : Summable (fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖) :=
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hf1, hf2⟩
  have hp : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := hp_norm.of_norm
  have hrow : ∀ m, Summable (f m) := fun m ↦ (hf1 m).of_norm
  have hcol : ∀ n, Summable fun m ↦ f m n := fun n ↦
    (((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hp_norm.prod_symm).1 n).of_norm
  exact (Summable.tsum_comm' hp hrow hcol).symm

theorem isWNorm_exp_subst {G : ℝ⟦X⟧} (hG0 : PowerSeries.constantCoeff G = 0)
    (hG : IsWNorm G) : IsWNorm ((PowerSeries.exp ℝ).subst G) := by
  refine summable_of_sum_range_le (c := Real.exp (wNorm G)) (fun _ ↦ by positivity) fun N ↦ ?_
  calc ∑ n ∈ Finset.range N,
        |PowerSeries.coeff n ((PowerSeries.exp ℝ).subst G)| * Real.exp (-(n : ℝ))
      ≤ ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
          ((k.factorial : ℝ)⁻¹ * (|PowerSeries.coeff n (G ^ k)| * Real.exp (-(n : ℝ)))) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [PowerSeries.coeff_subst_eq_sum_range _ hG0 n]
        refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
          (Real.exp_pos _).le).trans_eq ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_eq_mul, abs_mul, PowerSeries.coeff_exp, eq_ratCast, Rat.cast_div, Rat.cast_one,
          Rat.cast_natCast, one_div,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹), mul_assoc]
    _ ≤ ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (N + 1),
          ((k.factorial : ℝ)⁻¹ * (|PowerSeries.coeff n (G ^ k)| * Real.exp (-(n : ℝ)))) :=
        Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ (Finset.mem_range.mp hn).le))
          fun _ _ _ ↦ by positivity
    _ = ∑ k ∈ Finset.range (N + 1), (k.factorial : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, |PowerSeries.coeff n (G ^ k)| * Real.exp (-(n : ℝ)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ k ∈ Finset.range (N + 1), (wNorm G) ^ k / (k.factorial : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          (((isWNorm_pow hG k).sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans
            (wNorm_pow_le hG k)) (by positivity)
    _ ≤ Real.exp (wNorm G) := by
        rw [real_exp_eq_tsum]
        exact (Real.summable_pow_div_factorial (wNorm G)).sum_le_tsum (Finset.range (N + 1))
          fun _ _ ↦ div_nonneg (pow_nonneg (tsum_nonneg fun _ ↦ by positivity) _)
            (Nat.cast_nonneg _)

theorem evalSeries_exp_subst {G : ℝ⟦X⟧} (hG0 : PowerSeries.constantCoeff G = 0)
    (hG : IsWNorm G) {z : ℝ} (hz : |z| ≤ Real.exp (-1)) :
    evalSeries ((PowerSeries.exp ℝ).subst G) z = Real.exp (evalSeries G z) := by
  let a : ℕ → ℕ → ℝ := fun k n ↦ (k.factorial : ℝ)⁻¹ * (PowerSeries.coeff n (G ^ k) * z ^ n)
  have hsum_k : ∀ k : ℕ, Summable fun n ↦ ‖a k n‖ := fun k ↦
    ((summable_norm_eval_of_isWNorm (isWNorm_pow hG k) hz).mul_left (k.factorial : ℝ)⁻¹).congr
      fun n ↦ by
        simp only [a, Real.norm_eq_abs, abs_mul]
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹)]
  have houter : Summable fun k : ℕ ↦ ∑' n : ℕ, ‖a k n‖ := by
    refine (Real.summable_pow_div_factorial (wNorm G)).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hts : (∑' n : ℕ, ‖a k n‖) =
        (k.factorial : ℝ)⁻¹ * ∑' n : ℕ, ‖PowerSeries.coeff n (G ^ k) * z ^ n‖ := by
      rw [← tsum_mul_left]; congr 1; funext n
      simp only [a, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹)]
    rw [hts, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (wNorm_pow_le hG k)) (by positivity)
    refine (summable_norm_eval_of_isWNorm (isWNorm_pow hG k) hz).tsum_le_tsum (fun n ↦ ?_)
      (isWNorm_pow hG k)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, ← exp_neg_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz n) (abs_nonneg _)
  have hcomm : (∑' n, ∑' k, a k n) = ∑' k, ∑' n, a k n :=
    (tsum_comm_of_summable_norm hsum_k houter).symm
  have hLHS : ∀ n : ℕ, (∑' k, a k n) =
      PowerSeries.coeff n ((PowerSeries.exp ℝ).subst G) * z ^ n := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · rw [PowerSeries.coeff_subst_eq_sum_range _ hG0 n, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [a, PowerSeries.coeff_exp, one_div]; ring
    · intro k hk
      have hlt : (n : ℕ∞) < (G ^ k).order :=
        (Nat.cast_lt.mpr (by rw [Finset.mem_range, not_lt] at hk; omega : n < k)).trans_le
          (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hG0)
      simp [a, PowerSeries.coeff_of_lt_order _ hlt]
  have hRHS : ∀ k : ℕ, (∑' n, a k n) = (evalSeries G z) ^ k / (k.factorial : ℝ) := fun k ↦ by
    simp only [a, tsum_mul_left, ← evalSeries_def, evalSeries_pow hG k hz, div_eq_inv_mul]
  rw [evalSeries_def]
  simp_rw [← hLHS, hcomm, hRHS, ← real_exp_eq_tsum]

theorem isWNorm_unrootedTreeEgf : IsWNorm unrootedTreeEgf :=
  isWNorm_sub isWNorm_rootedTreeEgf
    (isWNorm_mul (isWNorm_C _) (isWNorm_pow isWNorm_rootedTreeEgf 2))

theorem isWNorm_forestEgf : IsWNorm forestEgf :=
  isWNorm_exp_subst constantCoeff_unrootedTreeEgf isWNorm_unrootedTreeEgf

theorem isWNorm_unrootedTreeEgf_mul_forestEgf : IsWNorm (unrootedTreeEgf * forestEgf) :=
  isWNorm_mul isWNorm_unrootedTreeEgf isWNorm_forestEgf

theorem isWNorm_unrootedTreeEgf_sq_mul_forestEgf :
    IsWNorm (unrootedTreeEgf ^ 2 * forestEgf) :=
  isWNorm_mul (isWNorm_pow isWNorm_unrootedTreeEgf 2) isWNorm_forestEgf

private theorem evalSeries_rootedTreeEgf_eq (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    evalSeries rootedTreeEgf (r * Real.exp (-1)) =
      r * Real.exp (-1) * Real.exp (evalSeries rootedTreeEgf (r * Real.exp (-1))) := by
  have hz : |r * Real.exp (-1)| ≤ Real.exp (-1) := by
    rw [abs_of_nonneg (mul_nonneg hr0 (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hr1
  calc evalSeries rootedTreeEgf (r * Real.exp (-1))
      = evalSeries (PowerSeries.X * (PowerSeries.exp ℝ).subst rootedTreeEgf)
          (r * Real.exp (-1)) := by rw [← rootedTreeEgf_eq_X_mul_exp_subst]
    _ = evalSeries PowerSeries.X (r * Real.exp (-1)) *
          evalSeries ((PowerSeries.exp ℝ).subst rootedTreeEgf) (r * Real.exp (-1)) :=
        evalSeries_mul isWNorm_X
          (isWNorm_exp_subst constantCoeff_rootedTreeEgf isWNorm_rootedTreeEgf) hz
    _ = r * Real.exp (-1) * Real.exp (evalSeries rootedTreeEgf (r * Real.exp (-1))) := by
        rw [evalSeries_X,
          evalSeries_exp_subst constantCoeff_rootedTreeEgf isWNorm_rootedTreeEgf hz]

theorem evalSeries_rootedTreeEgf_exp_neg :
    evalSeries rootedTreeEgf (Real.exp (-1)) = 1 := by
  let g : ℝ → ℝ := fun r ↦ evalSeries rootedTreeEgf (max 0 (min 1 r) * Real.exp (-1))
  have hg_cont : Continuous g := by
    refine continuous_tsum (fun n ↦ ?_) isWNorm_rootedTreeEgf fun n r ↦ ?_
    · exact continuous_const.mul ((continuous_const.max
        (continuous_const.min continuous_id)).mul continuous_const |>.pow n)
    · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul,
        abs_of_nonneg (Real.exp_pos (-1 : ℝ)).le, abs_of_nonneg (le_max_left 0 (min 1 r))]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc (max 0 (min 1 r) * Real.exp (-1)) ^ n ≤ (1 * Real.exp (-1)) ^ n := by
            gcongr; exact max_le (by norm_num) (min_le_left 1 r)
        _ = Real.exp (-(n : ℝ)) := by rw [one_mul, exp_neg_natCast]
  have hg_eq : ∀ r ∈ Set.Icc (0 : ℝ) 1, g r = evalSeries rootedTreeEgf (r * Real.exp (-1)) :=
    fun r hr ↦ by simp [g, max_eq_right hr.1, min_eq_right hr.2]
  have ht_le : evalSeries rootedTreeEgf (Real.exp (-1)) ≤ 1 := by
    by_contra hgt; push Not at hgt
    have h0 : g 0 = 0 := by
      rw [hg_eq 0 ⟨le_rfl, by norm_num⟩, zero_mul, evalSeries_def, tsum_eq_single 0] <;>
        simp +contextual
    have hg1 : g 1 = evalSeries rootedTreeEgf (Real.exp (-1)) := by
      rw [hg_eq 1 ⟨by norm_num, le_rfl⟩, one_mul]
    obtain ⟨r₀, ⟨hr0_0, hr0_1⟩, hr0_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      hg_cont.continuousOn (show (1 : ℝ) ∈ Set.Icc (g 0) (g 1) from ⟨by linarith, by linarith⟩)
    have heq := evalSeries_rootedTreeEgf_eq r₀ hr0_0 hr0_1
    rw [← hg_eq r₀ ⟨hr0_0, hr0_1⟩, hr0_eq, mul_assoc, ← Real.exp_add] at heq
    norm_num at heq
    have hg_strict : r₀ < 1 := by
      rcases eq_or_lt_of_le hr0_1 with rfl | hlt
      · linarith [hg1, hr0_eq, hgt]
      · exact hlt
    linarith [heq, hg_strict]
  have h1 := evalSeries_rootedTreeEgf_eq 1 (by norm_num) le_rfl
  rw [one_mul] at h1
  by_contra hne
  have hexp_lt : evalSeries rootedTreeEgf (Real.exp (-1)) <
      Real.exp (evalSeries rootedTreeEgf (Real.exp (-1)) - 1) := by
    linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hne)]
  have hmul : evalSeries rootedTreeEgf (Real.exp (-1)) *
      Real.exp (-evalSeries rootedTreeEgf (Real.exp (-1))) = Real.exp (-1) := by
    have heq : evalSeries rootedTreeEgf (Real.exp (-1)) *
        Real.exp (-evalSeries rootedTreeEgf (Real.exp (-1))) =
        (Real.exp (-1) * Real.exp (evalSeries rootedTreeEgf (Real.exp (-1)))) *
          Real.exp (-evalSeries rootedTreeEgf (Real.exp (-1))) := by nth_rw 1 [h1]
    rw [heq, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hlt2 := mul_lt_mul_of_pos_right hexp_lt
    (Real.exp_pos (-evalSeries rootedTreeEgf (Real.exp (-1))))
  rw [hmul, ← Real.exp_add, show evalSeries rootedTreeEgf (Real.exp (-1)) - 1 +
    -evalSeries rootedTreeEgf (Real.exp (-1)) = -1 by ring] at hlt2
  exact lt_irrefl _ hlt2


theorem wNorm_rootedTreeEgf : wNorm rootedTreeEgf = 1 := by
  rw [wNorm_def, ← evalSeries_rootedTreeEgf_exp_neg, evalSeries_def]
  congr 1; funext n
  have hnn : 0 ≤ PowerSeries.coeff n rootedTreeEgf := by
    cases n with
    | zero => simp
    | succ k => rw [coeff_rootedTreeEgf_of_pos (Nat.succ_pos k)]; positivity
  rw [abs_of_nonneg hnn, exp_neg_natCast]

private theorem evalSeries_unrootedTreeEgf_exp_neg :
    evalSeries unrootedTreeEgf (Real.exp (-1)) = 1 / 2 := by
  have hz : |Real.exp (-1)| ≤ Real.exp (-1) := by rw [abs_of_pos (Real.exp_pos _)]
  rw [unrootedTreeEgf_def, evalSeries_sub isWNorm_rootedTreeEgf
      (isWNorm_mul (isWNorm_C _) (isWNorm_pow isWNorm_rootedTreeEgf 2)) hz,
    evalSeries_mul (isWNorm_C _) (isWNorm_pow isWNorm_rootedTreeEgf 2) hz,
    evalSeries_C, evalSeries_pow isWNorm_rootedTreeEgf 2 hz, evalSeries_rootedTreeEgf_exp_neg]
  norm_num

private theorem evalSeries_forestEgf_exp_neg :
    evalSeries forestEgf (Real.exp (-1)) = Real.sqrt (Real.exp 1) := by
  have hz : |Real.exp (-1)| ≤ Real.exp (-1) := by rw [abs_of_pos (Real.exp_pos _)]
  rw [forestEgf_def,
    evalSeries_exp_subst constantCoeff_unrootedTreeEgf isWNorm_unrootedTreeEgf hz,
    evalSeries_unrootedTreeEgf_exp_neg, sqrt_exp_one]

theorem hasSum_coeff_rootedTreeEgf_mul_exp_neg :
    HasSum (fun n ↦ PowerSeries.coeff n rootedTreeEgf * Real.exp (-(n : ℝ))) 1 := by
  convert summable_coeff_rootedTreeEgf_mul_exp_neg.hasSum using 1
  rw [← evalSeries_rootedTreeEgf_exp_neg, evalSeries_def]
  congr 1; funext n; rw [exp_neg_natCast]

theorem hasSum_mul_limitKernel : HasSum (fun k : ℕ ↦ (k : ℝ) * limitKernel k) 1 := by
  refine hasSum_coeff_rootedTreeEgf_mul_exp_neg.congr_fun fun k ↦ ?_
  cases k with
  | zero => simp
  | succ m =>
    rw [coeff_rootedTreeEgf_of_pos (Nat.succ_pos m), limitKernel_def,
      show m.succ - 1 = m from rfl, show m.succ = m + 1 from rfl]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hz : ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 2) =
        ((m + 1 : ℕ) : ℝ) ^ m := by
      have he : (m : ℤ) = 1 + (((m + 1 : ℕ) : ℤ) - 2) := by omega
      rw [← zpow_natCast, he, zpow_add₀ hm1, zpow_one]
    rw [← hz]; ring

theorem hasSum_coeff_rootedTreeEgf_pow_mul_exp_neg (r : ℕ) :
    HasSum (fun n ↦ PowerSeries.coeff n (rootedTreeEgf ^ r) * Real.exp (-(n : ℝ))) 1 := by
  have hz : |Real.exp (-1)| ≤ Real.exp (-1) := by rw [abs_of_pos (Real.exp_pos _)]
  have hs := (summable_eval_of_isWNorm (isWNorm_pow isWNorm_rootedTreeEgf r) hz).hasSum
  rw [← evalSeries_def, evalSeries_pow isWNorm_rootedTreeEgf r hz,
    evalSeries_rootedTreeEgf_exp_neg, one_pow] at hs
  exact hs.congr_fun fun n ↦ by rw [exp_neg_natCast]

theorem hasSum_limitKernel : HasSum limitKernel (1 / 2) := by
  have hz : |Real.exp (-1)| ≤ Real.exp (-1) := by rw [abs_of_pos (Real.exp_pos _)]
  have hs := (summable_eval_of_isWNorm isWNorm_unrootedTreeEgf hz).hasSum
  rw [← evalSeries_def, evalSeries_unrootedTreeEgf_exp_neg] at hs
  refine hs.congr_fun fun k ↦ ?_
  cases k with
  | zero => simp [limitKernel_def]
  | succ m =>
    rw [coeff_unrootedTreeEgf, cast_treeFormula_eq_zpow (Nat.succ_pos m), limitKernel_def,
      exp_neg_natCast]; ring

theorem hasSum_forestEgfTerm : HasSum forestEgfTerm (Real.sqrt (Real.exp 1)) := by
  have hz : |Real.exp (-1)| ≤ Real.exp (-1) := by rw [abs_of_pos (Real.exp_pos _)]
  have hs := (summable_eval_of_isWNorm isWNorm_forestEgf hz).hasSum
  rw [← evalSeries_def, evalSeries_forestEgf_exp_neg] at hs
  exact hs.congr_fun fun j ↦ by rw [coeff_forestEgf, forestEgfTerm_def, exp_neg_natCast]; ring

theorem hasSum_forestEgfTerm_mul_meanComp :
    HasSum (fun j : ℕ ↦ forestEgfTerm j * meanComp j) (Real.sqrt (Real.exp 1) / 2) := by
  have hz : |Real.exp (-1)| ≤ Real.exp (-1) := by rw [abs_of_pos (Real.exp_pos _)]
  have hs := (summable_eval_of_isWNorm isWNorm_unrootedTreeEgf_mul_forestEgf hz).hasSum
  have hev : evalSeries (unrootedTreeEgf * forestEgf) (Real.exp (-1)) =
      Real.sqrt (Real.exp 1) / 2 := by
    rw [evalSeries_mul isWNorm_unrootedTreeEgf isWNorm_forestEgf hz,
      evalSeries_unrootedTreeEgf_exp_neg, evalSeries_forestEgf_exp_neg]; ring
  rw [← evalSeries_def, hev] at hs
  refine hs.congr_fun fun j ↦ ?_
  rw [coeff_unrootedTreeEgf_mul_forestEgf, forestEgfTerm_def, meanComp_eq_div, exp_neg_natCast]
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hAj : (forestCount j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (forestCount_ne_zero j)
  field_simp


end Papers.arxiv_2609_26134
