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
public import Papers.arxiv_2609_26134.ForestEgf
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Kronecker-Packed CDQ Interval Engine and Exact Scaled EGF Coefficients ($1 \le n \le 1200$)

This module provides the exact scaled exponential generating function coefficients at
$r_0 = 135 / 367$, their convolution recurrences, the Kronecker-packed carry-free divide-and-conquer
binary-tree evaluators, the executable certificate `runSeamCheck`, and the structural loop
invariants used by `ExactSeamSound`, strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* Exact real series coefficients `tExact`, `wExact`, `vExact`, `sExact`, and `fExact` at
  $r_0 = 135 / 367$, with convolution recurrences (`two_mul_sub_one_mul_tExact`,
  `nat_mul_vExact`, `sExact_eq`, `fExact_eq`) proved directly from `ForestEgf`.
* Kronecker base-$B$ ($B = 2^{176}$, precision scale $M = 2^{80}$) binary interval trees
  (`ValTree`, `AccTree`) and carry-free CDQ convolution (`packTVWS`, `unpackAcc`, `addSelfConv`,
  `addCrossConv`, `evalLeaf`, `solveTailAux`, `solvePrefixAux`).
* Bottom-up certificate checker (`leafCheck`, `adjStepOk`, `checkValTree`, `runSeamCheck`) and
  structural invariants (`ValTreeDepth`, `AccTreeDepth`, `getVal`, `getAcc`, `AllHiLe`,
  `LeafBoundsOk`, `ValBoundsOk`, `AccInv`).
-/

public section

namespace Papers.arxiv_2609_26134

open scoped BigOperators PowerSeries

/-! ### Exact scaled EGF coefficients at $r_0 = 135 / 367$ -/

/-- Rational scaling radius $r_0 = 135 / 367 < e^{-1}$. -/
noncomputable def seamRadius : ℝ := 135 / 367

theorem seamRadius_def : seamRadius = 135 / 367 := by rfl

theorem seamRadius_pos : 0 < seamRadius := by rw [seamRadius_def]; norm_num

/-- Binary interval-arithmetic precision scale $M = 2^{80}$. -/
@[expose]
def seamScaleM : ℕ := 2 ^ 80

theorem seamScaleM_def : seamScaleM = 2 ^ 80 := by rfl

theorem seamScaleM_pos : 0 < seamScaleM := by rw [seamScaleM_def]; positivity

/-- Carry-free Kronecker packing radix $B = 2^{176} > 2048 \cdot M^2$. -/
@[expose]
def seamBaseB : ℕ := 2 ^ 176

theorem seamBaseB_def : seamBaseB = 2 ^ 176 := by rfl

/-- Exact real scaled rooted-tree coefficient $t_n = \frac{n^{n-1}}{n!} r_0^n$ (`t_0 = 0`). -/
noncomputable def tExact (n : ℕ) : ℝ :=
  PowerSeries.coeff n rootedTreeEgf * seamRadius ^ n

theorem tExact_def (n : ℕ) :
    tExact n = PowerSeries.coeff n rootedTreeEgf * seamRadius ^ n := by rfl

/-- Exact real scaled unrooted-tree coefficient $w_n = \frac{t(n)}{n!} r_0^n$ (`w_0 = 0`). -/
noncomputable def wExact (n : ℕ) : ℝ :=
  PowerSeries.coeff n unrootedTreeEgf * seamRadius ^ n

theorem wExact_def (n : ℕ) :
    wExact n = PowerSeries.coeff n unrootedTreeEgf * seamRadius ^ n := by rfl

/-- Exact real scaled forest coefficient $v_n = \frac{A(n)}{n!} r_0^n$ (`v_0 = 1`). -/
noncomputable def vExact (n : ℕ) : ℝ :=
  PowerSeries.coeff n forestEgf * seamRadius ^ n

theorem vExact_def (n : ℕ) :
    vExact n = PowerSeries.coeff n forestEgf * seamRadius ^ n := by rfl

/-- Exact real scaled component-sum coefficient $s_n = \frac{S_c(n)}{n!} r_0^n$ (`s_0 = 0`). -/
noncomputable def sExact (n : ℕ) : ℝ :=
  PowerSeries.coeff n (unrootedTreeEgf * forestEgf) * seamRadius ^ n

theorem sExact_def (n : ℕ) :
    sExact n = PowerSeries.coeff n (unrootedTreeEgf * forestEgf) * seamRadius ^ n := by rfl

/-- Exact real scaled falling-component coefficient
$f_n = \frac{S_{cc}(n)}{n!} r_0^n$ (`f_0 = 0`). -/
noncomputable def fExact (n : ℕ) : ℝ :=
  PowerSeries.coeff n (unrootedTreeEgf ^ 2 * forestEgf) * seamRadius ^ n

theorem fExact_def (n : ℕ) :
    fExact n = PowerSeries.coeff n (unrootedTreeEgf ^ 2 * forestEgf) * seamRadius ^ n := by rfl

@[simp] theorem tExact_zero : tExact 0 = 0 := by simp [tExact_def]
@[simp] theorem wExact_zero : wExact 0 = 0 := by simp [wExact_def]
@[simp] theorem vExact_zero : vExact 0 = 1 := by
  simp [vExact_def, PowerSeries.coeff_zero_eq_constantCoeff_apply]
@[simp] theorem sExact_zero : sExact 0 = 0 := by
  simp [sExact_def, PowerSeries.coeff_zero_eq_constantCoeff_apply]
@[simp] theorem fExact_zero : fExact 0 = 0 := by
  simp [fExact_def, PowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp] theorem tExact_one : tExact 1 = seamRadius := by
  simp [tExact_def, coeff_rootedTreeEgf_of_pos le_rfl]

theorem tExact_nonneg (n : ℕ) : 0 ≤ tExact n := by
  rw [tExact_def, coeff_rootedTreeEgf]
  split_ifs <;> positivity [seamRadius_pos.le]

theorem wExact_nonneg (n : ℕ) : 0 ≤ wExact n := by
  rw [wExact_def, coeff_unrootedTreeEgf]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg seamRadius_pos.le _)

theorem vExact_nonneg (n : ℕ) : 0 ≤ vExact n := by
  rw [vExact_def, coeff_forestEgf]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg seamRadius_pos.le _)

theorem sExact_nonneg (n : ℕ) : 0 ≤ sExact n := by
  rw [sExact_def, coeff_unrootedTreeEgf_mul_forestEgf]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg seamRadius_pos.le _)

theorem fExact_nonneg (n : ℕ) : 0 ≤ fExact n := by
  rw [fExact_def, coeff_unrootedTreeEgf_sq_mul_forestEgf]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg seamRadius_pos.le _)

theorem tExact_eq_nat_mul_wExact {n : ℕ} (hn : 1 ≤ n) :
    tExact n = (n : ℝ) * wExact n := by
  rw [tExact_def, wExact_def, coeff_rootedTreeEgf_of_pos hn, coeff_unrootedTreeEgf,
    cast_treeFormula_eq_zpow hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : (n : ℝ) ^ (n - 1) = (n : ℝ) * (n : ℝ) ^ ((n : ℤ) - 2) := by
    have h1 : ((n - 1 : ℕ) : ℤ) = 1 + ((n : ℤ) - 2) := by omega
    rw [← zpow_natCast, h1, zpow_add₀ hn0, zpow_one]
  rw [hexp]; ring

private theorem sum_antidiag_mul_eq_Icc (n : ℕ) (a b : ℕ → ℝ) (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    (∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2) =
      ∑ k ∈ Finset.Icc 1 (n - 1), a k * b (n - k) := by
  cases n with
  | zero => simp [ha0]
  | succ m =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a i * b j) (m + 1),
      Finset.sum_range_succ', ha0, zero_mul, add_zero]
    cases m with
    | zero => simp [hb0]
    | succ r =>
      rw [Finset.sum_range_succ, Nat.sub_self, hb0, mul_zero, add_zero]
      have h1 := Finset.sum_Ico_add (fun k ↦ a k * b (r + 2 - k)) 0 (r + 1) 1
      simp only [zero_add, ← Finset.range_eq_Ico] at h1
      rw [← Finset.Ico_succ_right_eq_Icc]
      change (∑ x ∈ Finset.range (r + 1), a (x + 1) * b (r + 2 - (x + 1))) =
        ∑ k ∈ Finset.Ico 1 (r + 2), a k * b (r + 2 - k)
      rw [show (r + 1 + 1 : ℕ) = r + 2 from rfl, ← h1]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]

private theorem sum_antidiag_coeff_mul_pow {P Q : ℝ⟦X⟧} (n : ℕ) :
    PowerSeries.coeff n (P * Q) * seamRadius ^ n =
      ∑ ij ∈ Finset.antidiagonal n,
        (PowerSeries.coeff ij.1 P * seamRadius ^ ij.1) *
          (PowerSeries.coeff ij.2 Q * seamRadius ^ ij.2) := by
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hij, pow_add]; ring

theorem two_mul_sub_one_mul_tExact {n : ℕ} (hn : 2 ≤ n) :
    2 * ((n : ℝ) - 1) * tExact n =
      (n : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 1), tExact k * tExact (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : (1 - rootedTreeEgf) * (PowerSeries.X * d⁄dX rootedTreeEgf) = rootedTreeEgf :=
    one_sub_rootedTreeEgf_mul_X_deriv
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) h1
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
    PowerSeries.coeff_mul (m + 1) _ _] at hcoeff
  have hscaled := congrArg (· * seamRadius ^ (m + 1)) hcoeff
  rw [sub_mul, Finset.sum_mul] at hscaled
  have hterm :
      (∑ ij ∈ Finset.antidiagonal (m + 1),
        PowerSeries.coeff ij.1 rootedTreeEgf *
          PowerSeries.coeff ij.2 (PowerSeries.X * d⁄dX rootedTreeEgf) * seamRadius ^ (m + 1)) =
      ∑ k ∈ Finset.Icc 1 m, ((m + 1 - k : ℕ) : ℝ) * (tExact k * tExact (m + 1 - k)) := by
    have hrew : ∀ ij ∈ Finset.antidiagonal (m + 1),
        PowerSeries.coeff ij.1 rootedTreeEgf *
            PowerSeries.coeff ij.2 (PowerSeries.X * d⁄dX rootedTreeEgf) * seamRadius ^ (m + 1) =
          tExact ij.1 * ((ij.2 : ℝ) * tExact ij.2) := fun ij hij ↦ by
      have hij' : ij.1 + ij.2 = m + 1 := Finset.mem_antidiagonal.mp hij
      cases hij2 : ij.2 with
      | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      | succ r =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, ← hij', hij2, pow_add,
          tExact_def, tExact_def]
        push_cast; ring
    rw [Finset.sum_congr rfl hrew, sum_antidiag_mul_eq_Icc (m + 1)
      tExact (fun j ↦ (j : ℝ) * tExact j) (by simp) (by simp), Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsymm :
      (∑ k ∈ Finset.Icc 1 m, ((k : ℝ) + ((m + 1 - k : ℕ) : ℝ)) * (tExact k * tExact (m + 1 - k))) =
        ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 m, tExact k * tExact (m + 1 - k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
    rw [Nat.cast_sub hk_le]; push_cast; ring
  have h1s :
      (∑ k ∈ Finset.Icc 1 m, (k : ℝ) * (tExact k * tExact (m + 1 - k))) =
        ∑ k ∈ Finset.Icc 1 m, ((m + 1 - k : ℕ) : ℝ) * (tExact k * tExact (m + 1 - k)) := by
    refine Finset.sum_nbij (fun k ↦ m + 1 - k)
      (fun k hk ↦ by
        obtain ⟨_, hm⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun k₁ hk₁ k₂ hk₂ hEq ↦ by
        obtain ⟨_, hm₁⟩ := Finset.mem_Icc.mp hk₁; obtain ⟨_, hm₂⟩ := Finset.mem_Icc.mp hk₂
        dsimp only at hEq; omega)
      (fun k hk ↦ by
        obtain ⟨_, hm⟩ := Finset.mem_Icc.mp hk
        exact ⟨m + 1 - k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩)
      (fun k hk ↦ by
        obtain ⟨_, hm⟩ := Finset.mem_Icc.mp hk
        rw [show m + 1 - (m + 1 - k) = k by omega]; ring)
  have hdouble :
      2 * ∑ k ∈ Finset.Icc 1 m, ((m + 1 - k : ℕ) : ℝ) * (tExact k * tExact (m + 1 - k)) =
        ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 m, tExact k * tExact (m + 1 - k) := by
    rw [← hsymm]
    simp_rw [add_mul, Finset.sum_add_distrib, ← h1s, two_mul]
  rw [hterm] at hscaled
  have hm_eq : PowerSeries.coeff (m + 1) rootedTreeEgf * seamRadius ^ (m + 1) =
      tExact (m + 1) := rfl
  have hm_cast : ((m + 1 : ℕ) : ℝ) * tExact (m + 1) -
      ∑ k ∈ Finset.Icc 1 m, ((m + 1 - k : ℕ) : ℝ) * (tExact k * tExact (m + 1 - k)) =
      tExact (m + 1) := by
    have hmul : ((m + 1 : ℕ) : ℝ) * tExact (m + 1) =
        PowerSeries.coeff (m + 1) rootedTreeEgf * ((m : ℝ) + 1) * seamRadius ^ (m + 1) := by
      rw [← hm_eq]; push_cast; ring
    rw [hmul, hscaled, hm_eq]
  rw [Nat.add_sub_cancel]; push_cast at hm_cast hdouble ⊢; linarith

theorem nat_mul_vExact {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * vExact n =
      tExact n + ∑ k ∈ Finset.Icc 1 (n - 1), tExact k * vExact (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcoeff := congrArg (fun P ↦ PowerSeries.coeff (m + 1) P * seamRadius ^ (m + 1))
    X_mul_derivative_forestEgf
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, sum_antidiag_coeff_mul_pow]
    at hcoeff
  have hsplit :
      (∑ ij ∈ Finset.antidiagonal (m + 1), tExact ij.1 * vExact ij.2) =
        tExact (m + 1) + ∑ k ∈ Finset.Icc 1 m, tExact k * vExact (m + 1 - k) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ tExact i * vExact j) (m + 1), Finset.sum_range_succ', tExact_zero, zero_mul,
      add_zero, Finset.sum_range_succ, Nat.sub_self, vExact_zero, mul_one, add_comm]
    congr 1
    cases m with
    | zero => simp
    | succ r =>
      have h1 := Finset.sum_Ico_add (fun k ↦ tExact k * vExact (r + 1 + 1 - k)) 0 (r + 1) 1
      simp only [zero_add, ← Finset.range_eq_Ico] at h1
      rw [← Finset.Ico_succ_right_eq_Icc]
      change _ = ∑ x ∈ Finset.Ico 1 (r + 2), tExact x * vExact (r + 2 - x)
      rw [show (r + 1 + 1 : ℕ) = r + 2 from rfl, ← h1]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]
  have hlhs : ((m + 1 : ℕ) : ℝ) * vExact (m + 1) =
      PowerSeries.coeff (m + 1) forestEgf * ((m : ℝ) + 1) * seamRadius ^ (m + 1) := by
    rw [vExact_def]; push_cast; ring
  have hrhs :
      (∑ ij ∈ Finset.antidiagonal (m + 1),
          (PowerSeries.coeff ij.1 rootedTreeEgf * seamRadius ^ ij.1) *
            (PowerSeries.coeff ij.2 forestEgf * seamRadius ^ ij.2)) =
        ∑ ij ∈ Finset.antidiagonal (m + 1), tExact ij.1 * vExact ij.2 := rfl
  rw [Nat.add_sub_cancel, ← hsplit, ← hrhs, hlhs, hcoeff]

theorem sExact_eq {n : ℕ} (hn : 1 ≤ n) :
    sExact n = wExact n + ∑ k ∈ Finset.Icc 1 (n - 1), wExact k * vExact (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sExact_def, sum_antidiag_coeff_mul_pow]
  change (∑ ij ∈ Finset.antidiagonal (m + 1), wExact ij.1 * vExact ij.2) = _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ wExact i * vExact j) (m + 1), Finset.sum_range_succ', wExact_zero, zero_mul,
    add_zero, Finset.sum_range_succ, Nat.sub_self, vExact_zero, mul_one, add_comm,
    Nat.add_sub_cancel]
  congr 1
  cases m with
  | zero => simp
  | succ r =>
    have h1 := Finset.sum_Ico_add (fun k ↦ wExact k * vExact (r + 1 + 1 - k)) 0 (r + 1) 1
    simp only [zero_add, ← Finset.range_eq_Ico] at h1
    rw [← Finset.Ico_succ_right_eq_Icc]
    change _ = ∑ x ∈ Finset.Ico 1 (r + 2), wExact x * vExact (r + 2 - x)
    rw [show (r + 1 + 1 : ℕ) = r + 2 from rfl, ← h1]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]

theorem fExact_eq (n : ℕ) :
    fExact n = ∑ k ∈ Finset.Icc 1 (n - 1), wExact k * sExact (n - k) := by
  rw [fExact_def, show unrootedTreeEgf ^ 2 * forestEgf =
    unrootedTreeEgf * (unrootedTreeEgf * forestEgf) by ring, sum_antidiag_coeff_mul_pow]
  exact sum_antidiag_mul_eq_Icc n wExact sExact wExact_zero sExact_zero

/-! ### Binary interval trees and Kronecker-packed CDQ algorithm -/

/-- Binary interval tree of bounds `(t, w, v, s, f)` at scale `seamScaleM`. -/
inductive ValTree where
  | leaf (tl th wl wh vl vh sl sh fl fh : ℕ)
  | node (l r : ValTree)

/-- Binary interval tree of raw convolution accumulators for `(t*t, t*v, w*v, w*s)`. -/
inductive AccTree where
  | leaf (tl th vl vh sl sh fl fh : ℕ)
  | node (l r : AccTree)

/-- Build `[b ^ (2 ^ d), ..., b ^ (2 ^ 0)]` descending power list for depth `d + 1`. -/
@[expose]
def mkPowList (b : ℕ) : ℕ → List ℕ
  | 0 => [b]
  | d + 1 =>
    match mkPowList b d with
    | p :: ps => (p * p) :: p :: ps
    | [] => []

theorem mkPowList_def (b : ℕ) (d : ℕ) :
    mkPowList b d = match d with
      | 0 => [b]
      | d + 1 => match mkPowList b d with
        | p :: ps => (p * p) :: p :: ps
        | [] => [] := by cases d <;> rfl

/-- Build `[2 ^ d, ..., 2 ^ 0]` descending doubling list for depth `d + 1`. -/
@[expose]
def mkDoubleList : ℕ → List ℕ
  | 0 => [1]
  | d + 1 =>
    match mkDoubleList d with
    | p :: ps => (2 * p) :: p :: ps
    | [] => []

theorem mkDoubleList_def (d : ℕ) :
    mkDoubleList d = match d with
      | 0 => [1]
      | d + 1 => match mkDoubleList d with
        | p :: ps => (2 * p) :: p :: ps
        | [] => [] := by cases d <;> rfl

/-- Descending list `[seamBaseB ^ (2 ^ (d - 1)), ..., seamBaseB ^ (2 ^ 0)]`. -/
@[expose]
def mkBaseDesc : ℕ → List ℕ
  | 0 => []
  | d + 1 => mkPowList seamBaseB d

theorem mkBaseDesc_def (d : ℕ) :
    mkBaseDesc d = match d with
      | 0 => []
      | d + 1 => mkPowList seamBaseB d := by cases d <;> rfl

/-- Descending list `[2 ^ (d - 1), ..., 2 ^ 0]`. -/
@[expose]
def mkTwoDesc : ℕ → List ℕ
  | 0 => []
  | d + 1 => mkDoubleList d

theorem mkTwoDesc_def (d : ℕ) :
    mkTwoDesc d = match d with
      | 0 => []
      | d + 1 => mkDoubleList d := by cases d <;> rfl

/-- Zero `ValTree` of depth `d`. -/
@[expose]
def zeroVal : ℕ → ValTree
  | 0 => .leaf 0 0 0 0 0 0 0 0 0 0
  | d + 1 => let z := zeroVal d; .node z z

theorem zeroVal_def (d : ℕ) :
    zeroVal d = match d with
      | 0 => .leaf 0 0 0 0 0 0 0 0 0 0
      | d + 1 => let z := zeroVal d; .node z z := by cases d <;> rfl

/-- Zero `AccTree` of depth `d`. -/
@[expose]
def zeroAcc : ℕ → AccTree
  | 0 => .leaf 0 0 0 0 0 0 0 0
  | d + 1 => let z := zeroAcc d; .node z z

theorem zeroAcc_def (d : ℕ) :
    zeroAcc d = match d with
      | 0 => .leaf 0 0 0 0 0 0 0 0
      | d + 1 => let z := zeroAcc d; .node z z := by cases d <;> rfl

/-- Packed base-$B$ integer polynomials for `(tl, th, wl, wh, vl, vh, sl, sh)`. -/
structure Packed4 where
  /-- Packed lower bound polynomial for `tExact`. -/
  tl : ℕ
  /-- Packed upper bound polynomial for `tExact`. -/
  th : ℕ
  /-- Packed lower bound polynomial for `wExact`. -/
  wl : ℕ
  /-- Packed upper bound polynomial for `wExact`. -/
  wh : ℕ
  /-- Packed lower bound polynomial for `vExact`. -/
  vl : ℕ
  /-- Packed upper bound polynomial for `vExact`. -/
  vh : ℕ
  /-- Packed lower bound polynomial for `sExact`. -/
  sl : ℕ
  /-- Packed upper bound polynomial for `sExact`. -/
  sh : ℕ

/-- Pack a `ValTree` into base-$B$ integer polynomials using descending powers `ps`. -/
@[expose]
def packTVWS : List ℕ → ValTree → Packed4
  | _, .leaf tl th wl wh vl vh sl sh _ _ => { tl, th, wl, wh, vl, vh, sl, sh }
  | p :: ps, .node l r =>
      let a := packTVWS ps l
      let b := packTVWS ps r
      { tl := a.tl + p * b.tl, th := a.th + p * b.th,
        wl := a.wl + p * b.wl, wh := a.wh + p * b.wh,
        vl := a.vl + p * b.vl, vh := a.vh + p * b.vh,
        sl := a.sl + p * b.sl, sh := a.sh + p * b.sh }
  | [], .node l _ => packTVWS [] l

theorem packTVWS_node (p : ℕ) (ps : List ℕ) (l r : ValTree) :
    packTVWS (p :: ps) (.node l r) =
      let a := packTVWS ps l
      let b := packTVWS ps r
      { tl := a.tl + p * b.tl, th := a.th + p * b.th,
        wl := a.wl + p * b.wl, wh := a.wh + p * b.wh,
        vl := a.vl + p * b.vl, vh := a.vh + p * b.vh,
        sl := a.sl + p * b.sl, sh := a.sh + p * b.sh } := by rfl

theorem packTVWS_leaf (ps : List ℕ) (tl th wl wh vl vh sl sh fl fh : ℕ) :
    packTVWS ps (.leaf tl th wl wh vl vh sl sh fl fh) = { tl, th, wl, wh, vl, vh, sl, sh } := by
  cases ps <;> rfl

/-- Unpack base-$B$ integer polynomials and add them coefficientwise into an `AccTree`. -/
@[expose]
def unpackAcc :
    List ℕ → AccTree → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → AccTree
  | _, .leaf atl ath avl avh asl ash afl afh, tl, th, vl, vh, sl, sh, fl, fh =>
      .leaf (atl + tl) (ath + th) (avl + vl) (avh + vh)
        (asl + sl) (ash + sh) (afl + fl) (afh + fh)
  | p :: ps, .node l r, tl, th, vl, vh, sl, sh, fl, fh =>
      let nl := unpackAcc ps l
        (tl % p) (th % p) (vl % p) (vh % p) (sl % p) (sh % p) (fl % p) (fh % p)
      let nr := unpackAcc ps r
        (tl / p) (th / p) (vl / p) (vh / p) (sl / p) (sh / p) (fl / p) (fh / p)
      .node nl nr
  | [], .node l r, _, _, _, _, _, _, _, _ => .node l r

theorem unpackAcc_leaf (ps : List ℕ) (atl ath avl avh asl ash afl afh
    tl th vl vh sl sh fl fh : ℕ) :
    unpackAcc ps (.leaf atl ath avl avh asl ash afl afh) tl th vl vh sl sh fl fh =
      .leaf (atl + tl) (ath + th) (avl + vl) (avh + vh)
        (asl + sl) (ash + sh) (afl + fl) (afh + fh) := by
  cases ps <;> rfl

theorem unpackAcc_node (p : ℕ) (ps : List ℕ) (l r : AccTree)
    (tl th vl vh sl sh fl fh : ℕ) :
    unpackAcc (p :: ps) (.node l r) tl th vl vh sl sh fl fh =
      .node
        (unpackAcc ps l (tl % p) (th % p) (vl % p) (vh % p) (sl % p) (sh % p) (fl % p) (fh % p))
        (unpackAcc ps r (tl / p) (th / p) (vl / p) (vh / p) (sl / p) (sh / p) (fl / p) (fh / p)) :=
  rfl

/-- Add self-convolution of prefix `[0, 2^d)` into accumulator `[2^d, 2^(d+1))`. -/
@[expose]
def addSelfConv (p : ℕ) (ps : List ℕ) (l : ValTree) (accR : AccTree) : AccTree :=
  let pk := packTVWS ps l
  unpackAcc ps accR ((pk.tl * pk.tl) / p) ((pk.th * pk.th) / p)
    ((pk.tl * pk.vl) / p) ((pk.th * pk.vh) / p)
    ((pk.wl * pk.vl) / p) ((pk.wh * pk.vh) / p)
    ((pk.wl * pk.sl) / p) ((pk.wh * pk.sh) / p)

theorem addSelfConv_def (p : ℕ) (ps : List ℕ) (l : ValTree) (accR : AccTree) :
    addSelfConv p ps l accR =
      let pk := packTVWS ps l
      unpackAcc ps accR ((pk.tl * pk.tl) / p) ((pk.th * pk.th) / p)
        ((pk.tl * pk.vl) / p) ((pk.th * pk.vh) / p)
        ((pk.wl * pk.vl) / p) ((pk.wh * pk.vh) / p)
        ((pk.wl * pk.sl) / p) ((pk.wh * pk.sh) / p) := by rfl

/-- Add cross-convolution of left half `[l, l + 2^d)` with prefix `[0, 2^(d+1))` into
`[l + 2^d, l + 2^(d+1))`. -/
@[expose]
def addCrossConv (pd : ℕ) (ps : List ℕ) (l pref : ValTree) (accR : AccTree) :
    AccTree :=
  let lp := packTVWS ps l
  let pp := packTVWS (pd :: ps) pref
  unpackAcc ps accR
    ((2 * (lp.tl * pp.tl) / pd) % pd)
    ((2 * (lp.th * pp.th) / pd) % pd)
    (((lp.tl * pp.vl + pp.tl * lp.vl) / pd) % pd)
    (((lp.th * pp.vh + pp.th * lp.vh) / pd) % pd)
    (((lp.wl * pp.vl + pp.wl * lp.vl) / pd) % pd)
    (((lp.wh * pp.vh + pp.wh * lp.vh) / pd) % pd)
    (((lp.wl * pp.sl + pp.wl * lp.sl) / pd) % pd)
    (((lp.wh * pp.sh + pp.wh * lp.sh) / pd) % pd)

theorem addCrossConv_def (pd : ℕ) (ps : List ℕ) (l pref : ValTree) (accR : AccTree) :
    addCrossConv pd ps l pref accR =
      let lp := packTVWS ps l
      let pp := packTVWS (pd :: ps) pref
      unpackAcc ps accR
        ((2 * (lp.tl * pp.tl) / pd) % pd)
        ((2 * (lp.th * pp.th) / pd) % pd)
        (((lp.tl * pp.vl + pp.tl * lp.vl) / pd) % pd)
        (((lp.th * pp.vh + pp.th * lp.vh) / pd) % pd)
        (((lp.wl * pp.vl + pp.wl * lp.vl) / pd) % pd)
        (((lp.wh * pp.vh + pp.wh * lp.vh) / pd) % pd)
        (((lp.wl * pp.sl + pp.wl * lp.sl) / pd) % pd)
        (((lp.wh * pp.sh + pp.wh * lp.sh) / pd) % pd) := by rfl

/-- Compute the enclosed leaf intervals at index `n` from raw convolution accumulators `acc`. -/
@[expose]
def evalLeaf (n : ℕ) (acc : AccTree) : ValTree :=
  if n == 0 then .leaf 0 0 0 0 0 0 0 0 0 0
  else if 1200 < n then .leaf 0 0 0 0 0 0 0 0 0 0
  else if n == 1 then
    let tlo := (135 * seamScaleM) / 367
    let thi := (135 * seamScaleM + 366) / 367
    .leaf tlo thi tlo thi tlo thi tlo thi 0 0
  else
    match acc with
    | .leaf atl ath avl avh asl ash afl afh =>
      let denT := 2 * (n - 1) * seamScaleM
      let tlo := (n * atl) / denT
      let thi := (n * ath + denT - 1) / denT
      let wlo := tlo / n
      let whi := (thi + n - 1) / n
      let vlo := (avl + tlo * seamScaleM) / (n * seamScaleM)
      let vhi := (avh + thi * seamScaleM + n * seamScaleM - 1) / (n * seamScaleM)
      let slo := (asl + wlo * seamScaleM) / seamScaleM
      let shi := (ash + whi * seamScaleM + seamScaleM - 1) / seamScaleM
      let flo := afl / seamScaleM
      let fhi := (afh + seamScaleM - 1) / seamScaleM
      .leaf tlo thi wlo whi vlo vhi slo shi flo fhi
    | .node _ _ => .leaf 0 0 0 0 0 0 0 0 0 0

theorem evalLeaf_def (n : ℕ) (acc : AccTree) :
    evalLeaf n acc =
      if n == 0 then .leaf 0 0 0 0 0 0 0 0 0 0
      else if 1200 < n then .leaf 0 0 0 0 0 0 0 0 0 0
      else if n == 1 then
        let tlo := (135 * seamScaleM) / 367
        let thi := (135 * seamScaleM + 366) / 367
        .leaf tlo thi tlo thi tlo thi tlo thi 0 0
      else
        match acc with
        | .leaf atl ath avl avh asl ash afl afh =>
          let denT := 2 * (n - 1) * seamScaleM
          let tlo := (n * atl) / denT
          let thi := (n * ath + denT - 1) / denT
          let wlo := tlo / n
          let whi := (thi + n - 1) / n
          let vlo := (avl + tlo * seamScaleM) / (n * seamScaleM)
          let vhi := (avh + thi * seamScaleM + n * seamScaleM - 1) / (n * seamScaleM)
          let slo := (asl + wlo * seamScaleM) / seamScaleM
          let shi := (ash + whi * seamScaleM + seamScaleM - 1) / seamScaleM
          let flo := afl / seamScaleM
          let fhi := (afh + seamScaleM - 1) / seamScaleM
          .leaf tlo thi wlo whi vlo vhi slo shi flo fhi
        | .node _ _ => .leaf 0 0 0 0 0 0 0 0 0 0 := by rfl

/-- CDQ solver on a nonzero-offset subtree `[l, l + 2^d)`. -/
@[expose]
def solveTailAux : List ℕ → List ℕ → ℕ → ValTree → AccTree → ValTree
  | [], [], l, _, acc => evalLeaf l acc
  | pd :: ps, p2d :: p2s, l, pref, acc =>
    if 1200 < l then zeroVal (ps.length + 1)
    else
      match pref, acc with
      | .node prefL _, .node accL accR =>
        let L := solveTailAux ps p2s l prefL accL
        if 1200 < l + p2d then .node L (zeroVal ps.length)
        else
          let accR' := addCrossConv pd ps L pref accR
          let R := solveTailAux ps p2s (l + p2d) prefL accR'
          .node L R
      | _, _ => zeroVal (ps.length + 1)
  | _, _, _, _, _ => .leaf 0 0 0 0 0 0 0 0 0 0

theorem solveTailAux_def (ps p2s : List ℕ) (l : ℕ) (pref : ValTree) (acc : AccTree) :
    solveTailAux ps p2s l pref acc =
      match ps, p2s with
      | [], [] => evalLeaf l acc
      | pd :: ps, p2d :: p2s =>
        if 1200 < l then zeroVal (ps.length + 1)
        else
          match pref, acc with
          | .node prefL _, .node accL accR =>
            let L := solveTailAux ps p2s l prefL accL
            if 1200 < l + p2d then .node L (zeroVal ps.length)
            else
              let accR' := addCrossConv pd ps L pref accR
              let R := solveTailAux ps p2s (l + p2d) prefL accR'
              .node L R
          | _, _ => zeroVal (ps.length + 1)
      | _, _ => .leaf 0 0 0 0 0 0 0 0 0 0 := by
  cases ps <;> cases p2s <;> rfl

theorem solveTailAux_nil (l : ℕ) (pref : ValTree) (acc : AccTree) :
    solveTailAux [] [] l pref acc = evalLeaf l acc := by rfl

theorem solveTailAux_cons (pd : ℕ) (ps : List ℕ) (p2d : ℕ) (p2s : List ℕ) (l : ℕ)
    (prefL prefR : ValTree) (accL accR : AccTree) :
    solveTailAux (pd :: ps) (p2d :: p2s) l (.node prefL prefR) (.node accL accR) =
      if 1200 < l then zeroVal (ps.length + 1)
      else
        let L := solveTailAux ps p2s l prefL accL
        if 1200 < l + p2d then .node L (zeroVal ps.length)
        else
          let accR' := addCrossConv pd ps L (.node prefL prefR) accR
          let R := solveTailAux ps p2s (l + p2d) prefL accR'
          .node L R := by rfl

/-- CDQ solver on the prefix `[0, 2^d)`. -/
@[expose]
def solvePrefixAux : List ℕ → List ℕ → AccTree → ValTree
  | [], [], acc => evalLeaf 0 acc
  | pd :: ps, p2d :: p2s, .node accL accR =>
    let L := solvePrefixAux ps p2s accL
    let accR' := addSelfConv pd ps L accR
    let R := solveTailAux ps p2s p2d L accR'
    .node L R
  | _, _, _ => .leaf 0 0 0 0 0 0 0 0 0 0

theorem solvePrefixAux_nil (acc : AccTree) :
    solvePrefixAux [] [] acc = evalLeaf 0 acc := by rfl

theorem solvePrefixAux_cons (pd : ℕ) (ps : List ℕ) (p2d : ℕ) (p2s : List ℕ)
    (accL accR : AccTree) :
    solvePrefixAux (pd :: ps) (p2d :: p2s) (.node accL accR) =
      let L := solvePrefixAux ps p2s accL
      let accR' := addSelfConv pd ps L accR
      let R := solveTailAux ps p2s p2d L accR'
      .node L R := by rfl

/-! ### Decidable tree-level certificate and adjacent-step checker -/

/-- Decidable data extracted at one leaf for adjacent-step comparisons. -/
structure LeafRec where
  /-- Global vertex count index `n` of this leaf. -/
  n : ℕ
  /-- Lower bound for `seamScaleM * tExact n`. -/
  tl : ℕ
  /-- Upper bound for `seamScaleM * tExact n`. -/
  th : ℕ
  /-- Lower bound for `seamScaleM * wExact n`. -/
  wl : ℕ
  /-- Upper bound for `seamScaleM * wExact n`. -/
  wh : ℕ
  /-- Lower bound for `seamScaleM * vExact n`. -/
  vl : ℕ
  /-- Upper bound for `seamScaleM * vExact n`. -/
  vh : ℕ
  /-- Lower bound for `seamScaleM * sExact n`. -/
  sl : ℕ
  /-- Upper bound for `seamScaleM * sExact n`. -/
  sh : ℕ
  /-- Lower bound for `seamScaleM * fExact n`. -/
  fl : ℕ
  /-- Upper bound for `seamScaleM * fExact n`. -/
  fh : ℕ

/-- Adjacent-step strict monotonicity checks for `adjRatio` and `disRatio` at `(a, b)`,
including explicit subtraction-safety guards on every `ℕ` subtraction. -/
@[expose]
def adjStepOk (a b : LeafRec) : Bool :=
  let m := a.n
  let n := b.n
  let guards := 7 ≤ m && 7 ≤ n && a.sh < m * a.vl && b.sh < n * b.vl &&
    (n + 2) * b.sl ≤ 3 * n * b.vh
  let numLoM := m * (m - 1) * (3 * m * a.vl - (m + 2) * a.sh) * a.vl
  let denHiM := 2 * (m - 2) * (m * a.vh - a.sl) ^ 2
  let numHiN := n * (n - 1) * (3 * n * b.vh - (n + 2) * b.sl) * b.vh
  let denLoN := 2 * (n - 2) * (n * b.vl - b.sh) ^ 2
  let okAdjM := numHiN * denHiM < numLoM * denLoN && (m + 2) * a.sh ≤ 3 * m * a.vl
  let dnh0 := m * (m - 1) * ((m * m - 7 * m) * a.vh ^ 2 + 6 * a.sh * a.vh + a.fh * a.vh)
  let ddl0 := (m - 2) * (m - 3) * (m * a.vl - a.sh) ^ 2
  let dnl1 := n * (n - 1) * ((n * n - 7 * n) * b.vl ^ 2 + 6 * b.sl * b.vl + b.fl * b.vl)
  let ddh1 := (n - 2) * (n - 3) * (n * b.vh - b.sl) ^ 2
  guards && okAdjM && dnh0 * ddh1 < dnl1 * ddl0

theorem adjStepOk_def (a b : LeafRec) :
    adjStepOk a b =
      let m := a.n
      let n := b.n
      let guards := 7 ≤ m && 7 ≤ n && a.sh < m * a.vl && b.sh < n * b.vl &&
        (n + 2) * b.sl ≤ 3 * n * b.vh
      let numLoM := m * (m - 1) * (3 * m * a.vl - (m + 2) * a.sh) * a.vl
      let denHiM := 2 * (m - 2) * (m * a.vh - a.sl) ^ 2
      let numHiN := n * (n - 1) * (3 * n * b.vh - (n + 2) * b.sl) * b.vh
      let denLoN := 2 * (n - 2) * (n * b.vl - b.sh) ^ 2
      let okAdjM := numHiN * denHiM < numLoM * denLoN && (m + 2) * a.sh ≤ 3 * m * a.vl
      let dnh0 := m * (m - 1) * ((m * m - 7 * m) * a.vh ^ 2 + 6 * a.sh * a.vh + a.fh * a.vh)
      let ddl0 := (m - 2) * (m - 3) * (m * a.vl - a.sh) ^ 2
      let dnl1 := n * (n - 1) * ((n * n - 7 * n) * b.vl ^ 2 + 6 * b.sl * b.vl + b.fl * b.vl)
      let ddh1 := (n - 2) * (n - 3) * (n * b.vh - b.sl) ^ 2
      guards && okAdjM && dnh0 * ddh1 < dnl1 * ddl0 := by rfl

/-- Per-leaf checks covering $1 \le n \le 1200$. -/
@[expose]
def leafCheck (n tl th wl wh vl vh sl sh fl fh : ℕ) : Bool :=
  let okHi := th ≤ seamScaleM && wh ≤ seamScaleM && vh ≤ seamScaleM &&
    sh ≤ seamScaleM && fh ≤ seamScaleM
  let okOrd := tl ≤ th && wl ≤ wh && vl ≤ vh && sl ≤ sh && fl ≤ fh
  let okSmallMax := if 1 ≤ n && n ≤ 80 && n ≠ 4 then 8 * vh < 19 * wl else true
  let okLo := if 81 ≤ n && n ≤ 1200 then 1647767 * wh ≤ 10 ^ 6 * vl else true
  let okUp := if 81 ≤ n && n ≤ 1200 then 10 * vh ≤ 17 * wl else true
  let okMean2 := if 81 ≤ n && n ≤ 1200 then sh ≤ 2 * vl else true
  let okMean700 := if 81 ≤ n && n ≤ 700 then 10 ^ 4 * sh ≤ 15604 * vl else true
  let okMean651 := if 651 ≤ n && n ≤ 1200 then
    14819 * vh ≤ 10 ^ 4 * sl && 10 ^ 6 * sh ≤ 1538952 * vl else true
  let okSec651 := if 651 ≤ n && n ≤ 1200 then 10 ^ 4 * (fh + sh) ≤ 29123 * vl else true
  let okDegSq := if 81 ≤ n && n ≤ 650 then (4 * n + 12) * sh ≤ (6 * n + 29) * vl else true
  let okAdj := if 81 ≤ n && n ≤ 1200 then
    let numHi := n * (n - 1) * (3 * n * vh - (n + 2) * sl) * vh
    let denLo := 2 * (n - 2) * (n * vl - sh) ^ 2
    numHi < denLo && (n + 2) * sl < 3 * n * vh && sh < n * vl else true
  let okDis := if 81 ≤ n && n ≤ 1200 then
    let lhsLo := n * n * (3 * n - 1) * vl ^ 2 + 4 * n * n * sl * vl + (n - 2) * (n - 3) * sl ^ 2
    let rhsHi := (2 * n ^ 3 + 6 * n) * sh * vh + n * (n - 1) * fh * vh
    rhsHi < lhsLo else true
  let okDisp651 := if n == 651 then
    1655058038 * wh < 10 ^ 9 * vl && 10 ^ 9 * vh < 1655058039 * wl &&
    1503838989 * vh < 10 ^ 9 * sl && 10 ^ 9 * sh < 1503838990 * vl &&
    2765376527 * vh < 10 ^ 9 * (fl + sl) && 10 ^ 9 * (fh + sh) < 2765376528 * vl else true
  let okBridge81 := if n == 81 then
    let numHi := n * (n - 1) * (3 * n * vh - (n + 2) * sl) * vh
    let denLo := 2 * (n - 2) * (n * vl - sh) ^ 2
    let dnumLo := n * (n - 1) * ((n * n - 7 * n) * vl ^ 2 + 6 * sl * vl + fl * vl)
    let ddenHi := (n - 2) * (n - 3) * (n * vh - sl) ^ 2
    10 ^ 4 * numHi < 7530 * denLo && 999846 * ddenHi < 10 ^ 6 * dnumLo else true
  let okDisp1200 := if n == 1200 then
    let dnumLo := n * (n - 1) * ((n * n - 7 * n) * vl ^ 2 + 6 * sl * vl + fl * vl)
    let ddenHi := (n - 2) * (n - 3) * (n * vh - sl) ^ 2
    let dnumHi := n * (n - 1) * ((n * n - 7 * n) * vh ^ 2 + 6 * sh * vh + fh * vh)
    let ddenLo := (n - 2) * (n - 3) * (n * vl - sh) ^ 2
    999999305561 * ddenHi < 10 ^ 12 * dnumLo &&
      10 ^ 12 * dnumHi < 999999305562 * ddenLo else true
  okHi && okOrd && okSmallMax && okLo && okUp && okMean2 && okMean700 && okMean651 &&
    okSec651 && okDegSq && okAdj && okDis && okDisp651 && okBridge81 && okDisp1200

theorem leafCheck_def (n tl th wl wh vl vh sl sh fl fh : ℕ) :
    leafCheck n tl th wl wh vl vh sl sh fl fh =
      let okHi := th ≤ seamScaleM && wh ≤ seamScaleM && vh ≤ seamScaleM &&
        sh ≤ seamScaleM && fh ≤ seamScaleM
      let okOrd := tl ≤ th && wl ≤ wh && vl ≤ vh && sl ≤ sh && fl ≤ fh
      let okSmallMax := if 1 ≤ n && n ≤ 80 && n ≠ 4 then 8 * vh < 19 * wl else true
      let okLo := if 81 ≤ n && n ≤ 1200 then 1647767 * wh ≤ 10 ^ 6 * vl else true
      let okUp := if 81 ≤ n && n ≤ 1200 then 10 * vh ≤ 17 * wl else true
      let okMean2 := if 81 ≤ n && n ≤ 1200 then sh ≤ 2 * vl else true
      let okMean700 := if 81 ≤ n && n ≤ 700 then 10 ^ 4 * sh ≤ 15604 * vl else true
      let okMean651 := if 651 ≤ n && n ≤ 1200 then
        14819 * vh ≤ 10 ^ 4 * sl && 10 ^ 6 * sh ≤ 1538952 * vl else true
      let okSec651 := if 651 ≤ n && n ≤ 1200 then 10 ^ 4 * (fh + sh) ≤ 29123 * vl else true
      let okDegSq := if 81 ≤ n && n ≤ 650 then (4 * n + 12) * sh ≤ (6 * n + 29) * vl else true
      let okAdj := if 81 ≤ n && n ≤ 1200 then
        let numHi := n * (n - 1) * (3 * n * vh - (n + 2) * sl) * vh
        let denLo := 2 * (n - 2) * (n * vl - sh) ^ 2
        numHi < denLo && (n + 2) * sl < 3 * n * vh && sh < n * vl else true
      let okDis := if 81 ≤ n && n ≤ 1200 then
        let lhsLo := n * n * (3 * n - 1) * vl ^ 2 + 4 * n * n * sl * vl +
          (n - 2) * (n - 3) * sl ^ 2
        let rhsHi := (2 * n ^ 3 + 6 * n) * sh * vh + n * (n - 1) * fh * vh
        rhsHi < lhsLo else true
      let okDisp651 := if n == 651 then
        1655058038 * wh < 10 ^ 9 * vl && 10 ^ 9 * vh < 1655058039 * wl &&
        1503838989 * vh < 10 ^ 9 * sl && 10 ^ 9 * sh < 1503838990 * vl &&
        2765376527 * vh < 10 ^ 9 * (fl + sl) && 10 ^ 9 * (fh + sh) < 2765376528 * vl else true
      let okBridge81 := if n == 81 then
        let numHi := n * (n - 1) * (3 * n * vh - (n + 2) * sl) * vh
        let denLo := 2 * (n - 2) * (n * vl - sh) ^ 2
        let dnumLo := n * (n - 1) * ((n * n - 7 * n) * vl ^ 2 + 6 * sl * vl + fl * vl)
        let ddenHi := (n - 2) * (n - 3) * (n * vh - sl) ^ 2
        10 ^ 4 * numHi < 7530 * denLo && 999846 * ddenHi < 10 ^ 6 * dnumLo else true
      let okDisp1200 := if n == 1200 then
        let dnumLo := n * (n - 1) * ((n * n - 7 * n) * vl ^ 2 + 6 * sl * vl + fl * vl)
        let ddenHi := (n - 2) * (n - 3) * (n * vh - sl) ^ 2
        let dnumHi := n * (n - 1) * ((n * n - 7 * n) * vh ^ 2 + 6 * sh * vh + fh * vh)
        let ddenLo := (n - 2) * (n - 3) * (n * vl - sh) ^ 2
        999999305561 * ddenHi < 10 ^ 12 * dnumLo &&
          10 ^ 12 * dnumHi < 999999305562 * ddenLo else true
      okHi && okOrd && okSmallMax && okLo && okUp && okMean2 && okMean700 && okMean651 &&
        okSec651 && okDegSq && okAdj && okDis && okDisp651 && okBridge81 && okDisp1200 := by rfl

/-- Bottom-up verification summary returned by `checkValTree`. -/
structure TreeCheck where
  /-- Whether every leaf check and adjacent-step monotonicity check in this subtree succeeded. -/
  ok : Bool
  /-- Whether this subtree covers at least one index in `[81, 1200]`. -/
  hasRange : Bool
  /-- First leaf record in `[81, 1200]` within this subtree (if `hasRange = true`). -/
  first : LeafRec
  /-- Last leaf record in `[81, 1200]` within this subtree (if `hasRange = true`). -/
  last : LeafRec

/-- Sentinel zero `LeafRec` for padding unused tree branches. -/
@[expose]
def dummyLeaf : LeafRec :=
  { n := 0, tl := 0, th := 0, wl := 0, wh := 0, vl := 0, vh := 0,
    sl := 0, sh := 0, fl := 0, fh := 0 }

theorem dummyLeaf_def :
    dummyLeaf =
      { n := 0, tl := 0, th := 0, wl := 0, wh := 0, vl := 0, vh := 0,
        sl := 0, sh := 0, fl := 0, fh := 0 } := rfl

/-- Bottom-up checker verifying `leafCheck` on `[0, 1200]` and `adjStepOk` across consecutive
indices in `[81, 1200]`. -/
@[expose]
def checkValTree (idx : ℕ) : List ℕ → ValTree → TreeCheck
  | [], .leaf tl th wl wh vl vh sl sh fl fh =>
    let r : LeafRec := { n := idx, tl, th, wl, wh, vl, vh, sl, sh, fl, fh }
    if 81 ≤ idx && idx ≤ 1200 then
      { ok := leafCheck idx tl th wl wh vl vh sl sh fl fh,
        hasRange := true, first := r, last := r }
    else
      { ok := leafCheck idx tl th wl wh vl vh sl sh fl fh,
        hasRange := false, first := r, last := r }
  | p2d :: p2s, .node l r =>
    if 1200 < idx then
      { ok := true, hasRange := false, first := dummyLeaf, last := dummyLeaf }
    else
      let cl := checkValTree idx p2s l
      let cr := checkValTree (idx + p2d) p2s r
      if cl.hasRange && cr.hasRange then
        { ok := cl.ok && cr.ok && adjStepOk cl.last cr.first,
          hasRange := true, first := cl.first, last := cr.last }
      else if cl.hasRange then
        { ok := cl.ok && cr.ok, hasRange := true, first := cl.first, last := cl.last }
      else if cr.hasRange then
        { ok := cl.ok && cr.ok, hasRange := true, first := cr.first, last := cr.last }
      else
        { ok := cl.ok && cr.ok, hasRange := false, first := cl.first, last := cl.last }
  | _, _ =>
    { ok := false, hasRange := false, first := dummyLeaf, last := dummyLeaf }

theorem checkValTree_nil_leaf (idx tl th wl wh vl vh sl sh fl fh : ℕ) :
    checkValTree idx [] (.leaf tl th wl wh vl vh sl sh fl fh) =
      let r : LeafRec := { n := idx, tl, th, wl, wh, vl, vh, sl, sh, fl, fh }
      if 81 ≤ idx && idx ≤ 1200 then
        { ok := leafCheck idx tl th wl wh vl vh sl sh fl fh,
          hasRange := true, first := r, last := r }
      else
        { ok := leafCheck idx tl th wl wh vl vh sl sh fl fh,
          hasRange := false, first := r, last := r } := by rfl

theorem checkValTree_cons_node (idx p2d : ℕ) (p2s : List ℕ) (l r : ValTree) :
    checkValTree idx (p2d :: p2s) (.node l r) =
      if 1200 < idx then
        { ok := true, hasRange := false, first := dummyLeaf, last := dummyLeaf }
      else
        let cl := checkValTree idx p2s l
        let cr := checkValTree (idx + p2d) p2s r
        if cl.hasRange && cr.hasRange then
          { ok := cl.ok && cr.ok && adjStepOk cl.last cr.first,
            hasRange := true, first := cl.first, last := cr.last }
        else if cl.hasRange then
          { ok := cl.ok && cr.ok, hasRange := true, first := cl.first, last := cl.last }
        else if cr.hasRange then
          { ok := cl.ok && cr.ok, hasRange := true, first := cr.first, last := cr.last }
        else
          { ok := cl.ok && cr.ok, hasRange := false, first := cl.first, last := cl.last } := by rfl

/-- Main executable boolean certificate for the depth-$11$ CDQ seam ($0 \le n \le 1200$). -/
@[expose]
def runSeamCheck : Bool :=
  let pbDesc := mkBaseDesc 11
  let p2Desc := mkTwoDesc 11
  let tr := solvePrefixAux pbDesc p2Desc (zeroAcc 11)
  let c := checkValTree 0 p2Desc tr
  c.ok && c.hasRange

theorem runSeamCheck_def :
    runSeamCheck =
      let pbDesc := mkBaseDesc 11
      let p2Desc := mkTwoDesc 11
      let tr := solvePrefixAux pbDesc p2Desc (zeroAcc 11)
      let c := checkValTree 0 p2Desc tr
      c.ok && c.hasRange := by rfl

/-! ### Structural tree invariants shared with `ExactSeamSound` -/

/-- Structural predicate asserting `tr` is a complete binary `ValTree` of depth `d`. -/
def ValTreeDepth : ℕ → ValTree → Prop
  | 0, .leaf _ _ _ _ _ _ _ _ _ _ => True
  | d + 1, .node l r => ValTreeDepth d l ∧ ValTreeDepth d r
  | _, _ => False

@[simp]
theorem valTreeDepth_zero_leaf (tl th wl wh vl vh sl sh fl fh : ℕ) :
    ValTreeDepth 0 (.leaf tl th wl wh vl vh sl sh fl fh) := by
  simp [ValTreeDepth]

@[simp]
theorem valTreeDepth_succ_node (d : ℕ) (l r : ValTree) :
    ValTreeDepth (d + 1) (.node l r) ↔ ValTreeDepth d l ∧ ValTreeDepth d r := by
  simp [ValTreeDepth]

@[simp]
theorem valTreeDepth_zero_node (l r : ValTree) :
    ValTreeDepth 0 (.node l r) ↔ False := by
  simp [ValTreeDepth]

@[simp]
theorem valTreeDepth_succ_leaf (d tl th wl wh vl vh sl sh fl fh : ℕ) :
    ValTreeDepth (d + 1) (.leaf tl th wl wh vl vh sl sh fl fh) ↔ False := by
  simp [ValTreeDepth]

/-- Structural predicate asserting `acc` is a complete binary `AccTree` of depth `d`. -/
def AccTreeDepth : ℕ → AccTree → Prop
  | 0, .leaf _ _ _ _ _ _ _ _ => True
  | d + 1, .node l r => AccTreeDepth d l ∧ AccTreeDepth d r
  | _, _ => False

@[simp]
theorem accTreeDepth_zero_leaf (tl th vl vh sl sh fl fh : ℕ) :
    AccTreeDepth 0 (.leaf tl th vl vh sl sh fl fh) := by
  simp [AccTreeDepth]

@[simp]
theorem accTreeDepth_succ_node (d : ℕ) (l r : AccTree) :
    AccTreeDepth (d + 1) (.node l r) ↔ AccTreeDepth d l ∧ AccTreeDepth d r := by
  simp [AccTreeDepth]

@[simp]
theorem accTreeDepth_zero_node (l r : AccTree) :
    AccTreeDepth 0 (.node l r) ↔ False := by
  simp [AccTreeDepth]

@[simp]
theorem accTreeDepth_succ_leaf (d tl th vl vh sl sh fl fh : ℕ) :
    AccTreeDepth (d + 1) (.leaf tl th vl vh sl sh fl fh) ↔ False := by
  simp [AccTreeDepth]

/-- Lookup leaf `i` inside a `ValTree` of depth `d` anchored at global offset `idx`, producing a
`LeafRec` with `.n = idx`. -/
def getVal (idx : ℕ) : ℕ → ValTree → ℕ → LeafRec
  | 0, .leaf tl th wl wh vl vh sl sh fl fh, _ =>
      { n := idx, tl, th, wl, wh, vl, vh, sl, sh, fl, fh }
  | d + 1, .node l r, i =>
      if i < 2 ^ d then getVal idx d l i else getVal (idx + 2 ^ d) d r (i - 2 ^ d)
  | _, _, _ => dummyLeaf

theorem getVal_zero_leaf (idx tl th wl wh vl vh sl sh fl fh i : ℕ) :
    getVal idx 0 (.leaf tl th wl wh vl vh sl sh fl fh) i =
      { n := idx, tl, th, wl, wh, vl, vh, sl, sh, fl, fh } := by
  simp [getVal]

theorem getVal_succ_node (idx d : ℕ) (l r : ValTree) (i : ℕ) :
    getVal idx (d + 1) (.node l r) i =
      if i < 2 ^ d then getVal idx d l i else getVal (idx + 2 ^ d) d r (i - 2 ^ d) := by
  simp [getVal]

theorem getVal_n_eq {idx d i : ℕ} {tr : ValTree} (hd : ValTreeDepth d tr) (hi : i < 2 ^ d) :
    (getVal idx d tr i).n = idx + i := by
  induction d generalizing idx tr i with
  | zero =>
    have hi0 : i = 0 := by rw [pow_zero] at hi; omega
    subst hi0
    cases tr with
    | leaf => simp [getVal_zero_leaf]
    | node _ _ => exact False.elim hd
  | succ d ih =>
    cases tr with
    | leaf => exact False.elim hd
    | node l r =>
      rw [getVal_succ_node]
      split_ifs with hlt
      · exact ih hd.1 hlt
      · have hi' : i - 2 ^ d < 2 ^ d := by rw [pow_succ', two_mul] at hi; omega
        rw [ih hd.2 hi']; omega

/-- Raw convolution accumulator record extracted from one leaf of an `AccTree`. -/
structure AccRec where
  /-- Lower bound for scaled `t * t` convolution accumulator. -/
  tl : ℕ
  /-- Upper bound for scaled `t * t` convolution accumulator. -/
  th : ℕ
  /-- Lower bound for scaled `t * v` convolution accumulator. -/
  vl : ℕ
  /-- Upper bound for scaled `t * v` convolution accumulator. -/
  vh : ℕ
  /-- Lower bound for scaled `w * v` convolution accumulator. -/
  sl : ℕ
  /-- Upper bound for scaled `w * v` convolution accumulator. -/
  sh : ℕ
  /-- Lower bound for scaled `w * s` convolution accumulator. -/
  fl : ℕ
  /-- Upper bound for scaled `w * s` convolution accumulator. -/
  fh : ℕ

/-- Lookup raw convolution accumulator leaf `i` inside an `AccTree` of depth `d`. -/
def getAcc : ℕ → AccTree → ℕ → AccRec
  | 0, .leaf tl th vl vh sl sh fl fh, _ => { tl, th, vl, vh, sl, sh, fl, fh }
  | d + 1, .node l r, i =>
      if i < 2 ^ d then getAcc d l i else getAcc d r (i - 2 ^ d)
  | _, _, _ => { tl := 0, th := 0, vl := 0, vh := 0, sl := 0, sh := 0, fl := 0, fh := 0 }

theorem getAcc_zero_leaf (tl th vl vh sl sh fl fh i : ℕ) :
    getAcc 0 (.leaf tl th vl vh sl sh fl fh) i = { tl, th, vl, vh, sl, sh, fl, fh } := by
  simp [getAcc]

theorem getAcc_succ_node (d : ℕ) (l r : AccTree) (i : ℕ) :
    getAcc (d + 1) (.node l r) i =
      if i < 2 ^ d then getAcc d l i else getAcc d r (i - 2 ^ d) := by
  simp [getAcc]

/-- Predicate checking `hi ≤ seamScaleM` at all leaves of `tr`. -/
def AllHiLe : ValTree → Bool
  | .leaf _ th _ wh _ vh _ sh _ fh =>
      th ≤ seamScaleM && wh ≤ seamScaleM && vh ≤ seamScaleM &&
        sh ≤ seamScaleM && fh ≤ seamScaleM
  | .node l r => AllHiLe l && AllHiLe r

@[simp]
theorem allHiLe_leaf (tl th wl wh vl vh sl sh fl fh : ℕ) :
    AllHiLe (.leaf tl th wl wh vl vh sl sh fl fh) =
      (th ≤ seamScaleM && wh ≤ seamScaleM && vh ≤ seamScaleM &&
        sh ≤ seamScaleM && fh ≤ seamScaleM) := by
  simp [AllHiLe]

@[simp]
theorem allHiLe_node (l r : ValTree) : AllHiLe (.node l r) = (AllHiLe l && AllHiLe r) := by
  simp [AllHiLe]

/-- Interval enclosure invariant on a single leaf at global index `n` (scaled by `seamScaleM`). -/
def LeafBoundsOk (n : ℕ) (r : LeafRec) : Prop :=
  r.th ≤ seamScaleM ∧ r.wh ≤ seamScaleM ∧ r.vh ≤ seamScaleM ∧ r.sh ≤ seamScaleM ∧
    r.fh ≤ seamScaleM ∧
  (if n = 0 ∨ 1200 < n then
    r.tl = 0 ∧ r.th = 0 ∧ r.wl = 0 ∧ r.wh = 0 ∧ r.vl = 0 ∧ r.vh = 0 ∧
      r.sl = 0 ∧ r.sh = 0 ∧ r.fl = 0 ∧ r.fh = 0
  else
    ((r.tl : ℝ) ≤ (seamScaleM : ℝ) * tExact n ∧ (seamScaleM : ℝ) * tExact n ≤ (r.th : ℝ)) ∧
    ((r.wl : ℝ) ≤ (seamScaleM : ℝ) * wExact n ∧ (seamScaleM : ℝ) * wExact n ≤ (r.wh : ℝ)) ∧
    ((r.vl : ℝ) ≤ (seamScaleM : ℝ) * vExact n ∧ (seamScaleM : ℝ) * vExact n ≤ (r.vh : ℝ)) ∧
    ((r.sl : ℝ) ≤ (seamScaleM : ℝ) * sExact n ∧ (seamScaleM : ℝ) * sExact n ≤ (r.sh : ℝ)) ∧
    ((r.fl : ℝ) ≤ (seamScaleM : ℝ) * fExact n ∧ (seamScaleM : ℝ) * fExact n ≤ (r.fh : ℝ)))

theorem leafBoundsOk_def (n : ℕ) (r : LeafRec) :
    LeafBoundsOk n r =
      (r.th ≤ seamScaleM ∧ r.wh ≤ seamScaleM ∧ r.vh ≤ seamScaleM ∧ r.sh ≤ seamScaleM ∧
        r.fh ≤ seamScaleM ∧
      (if n = 0 ∨ 1200 < n then
        r.tl = 0 ∧ r.th = 0 ∧ r.wl = 0 ∧ r.wh = 0 ∧ r.vl = 0 ∧ r.vh = 0 ∧
          r.sl = 0 ∧ r.sh = 0 ∧ r.fl = 0 ∧ r.fh = 0
      else
        ((r.tl : ℝ) ≤ (seamScaleM : ℝ) * tExact n ∧ (seamScaleM : ℝ) * tExact n ≤ (r.th : ℝ)) ∧
        ((r.wl : ℝ) ≤ (seamScaleM : ℝ) * wExact n ∧ (seamScaleM : ℝ) * wExact n ≤ (r.wh : ℝ)) ∧
        ((r.vl : ℝ) ≤ (seamScaleM : ℝ) * vExact n ∧ (seamScaleM : ℝ) * vExact n ≤ (r.vh : ℝ)) ∧
        ((r.sl : ℝ) ≤ (seamScaleM : ℝ) * sExact n ∧ (seamScaleM : ℝ) * sExact n ≤ (r.sh : ℝ)) ∧
        ((r.fl : ℝ) ≤ (seamScaleM : ℝ) * fExact n ∧
          (seamScaleM : ℝ) * fExact n ≤ (r.fh : ℝ)))) := by
  simp [LeafBoundsOk]

/-- Interval enclosure invariant on a subtree `tr` of depth `d` covering indices `[l, l + 2^d)`. -/
def ValBoundsOk (l d : ℕ) (tr : ValTree) : Prop :=
  ValTreeDepth d tr ∧ ∀ i < 2 ^ d, LeafBoundsOk (l + i) (getVal l d tr i)

theorem valBoundsOk_def (l d : ℕ) (tr : ValTree) :
    ValBoundsOk l d tr =
      (ValTreeDepth d tr ∧ ∀ i < 2 ^ d, LeafBoundsOk (l + i) (getVal l d tr i)) := by
  simp [ValBoundsOk]

/-- Convolution accumulator invariant on `[l, l + 2^d)` capturing all index pairs `(k, n - k)`
with `1 ≤ k`, `k < l`, and `n - k < l`. -/
def AccInv (l d : ℕ) (acc : AccTree) : Prop :=
  AccTreeDepth d acc ∧
  ∀ i < 2 ^ d,
    let n := l + i
    if 1 ≤ n ∧ n ≤ 1200 then
      let a := getAcc d acc i
      let S := (Finset.Icc 1 (n - 1)).filter (fun k ↦ k < l ∧ n - k < l)
      ((a.tl : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, tExact k * tExact (n - k) ∧
        (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, tExact k * tExact (n - k) ≤ (a.th : ℝ)) ∧
      ((a.vl : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, tExact k * vExact (n - k) ∧
        (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, tExact k * vExact (n - k) ≤ (a.vh : ℝ)) ∧
      ((a.sl : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, wExact k * vExact (n - k) ∧
        (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, wExact k * vExact (n - k) ≤ (a.sh : ℝ)) ∧
      ((a.fl : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, wExact k * sExact (n - k) ∧
        (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, wExact k * sExact (n - k) ≤ (a.fh : ℝ))
    else True

theorem accInv_def (l d : ℕ) (acc : AccTree) :
    AccInv l d acc =
      (AccTreeDepth d acc ∧
      ∀ i < 2 ^ d,
        let n := l + i
        if 1 ≤ n ∧ n ≤ 1200 then
          let a := getAcc d acc i
          let S := (Finset.Icc 1 (n - 1)).filter (fun k ↦ k < l ∧ n - k < l)
          ((a.tl : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, tExact k * tExact (n - k) ∧
            (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, tExact k * tExact (n - k) ≤ (a.th : ℝ)) ∧
          ((a.vl : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, tExact k * vExact (n - k) ∧
            (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, tExact k * vExact (n - k) ≤ (a.vh : ℝ)) ∧
          ((a.sl : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, wExact k * vExact (n - k) ∧
            (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, wExact k * vExact (n - k) ≤ (a.sh : ℝ)) ∧
          ((a.fl : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, wExact k * sExact (n - k) ∧
            (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, wExact k * sExact (n - k) ≤ (a.fh : ℝ))
        else True) := by
  simp [AccInv]

end Papers.arxiv_2609_26134
