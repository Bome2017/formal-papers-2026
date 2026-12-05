module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sangyeop Woo, and Ernest K. Ryu,
"M-duality in fixed-point problems for general normed spaces", arXiv:2609.08151 (v1),
https://arxiv.org/abs/2609.08151v1. Original paper copyright (c) 2026 Jongmin Lee, Sangyeop Woo,
and Ernest K. Ryu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Halpern Recurrences, Stopping Horizons, and Perturbation Gain Bounds

Scalar recurrence analysis for the minimax-optimal Halpern anchoring sequence $m^n(\ell)$, its
clipping index $n_*$ and effective horizon $N_* = \min\{n_*, N\}$, the unclipped scaled sequence
$x_n = \frac{1 + x_{n-1}^2}{2}$ and partial products $X_n = \prod_{r=1}^n x_r$, the terminal
perturbation gain $g_K$, and the initial-row linear coefficient $a_K$ governing Perturbed
Dual-Halpern iteration.

## Main declarations

- **Minimax Halpern sequence**:
  `minimaxHalpernSeq`, `minimaxHalpernSeq_def`, `minimaxHalpernSeq_zero`, `minimaxHalpernSeq_succ`,
  `minimaxHalpernSeq_nonneg`, `minimaxHalpernSeq_pos`, `minimaxHalpernSeq_le_one`,
  `monotone_minimaxHalpernSeq`, `minimaxHalpernSeq_eq_one_of_ge`, `minimaxHalpernSeq_one_lt_one`,
  `minimaxHalpernSeq_one_step`, `minimaxHalpernSeq_one_step_lt_one`,
  `minimaxHalpernSeq_two_step`, `minimaxHalpernSeq_two_step_lt_one`.
- **Stopping index $n_*$ and horizon $N_*$**:
  `minimaxHalpernStop`, `minimaxHalpernStop_def`, `minimaxHalpernHorizon`,
  `minimaxHalpernHorizon_def`, `coe_minimaxHalpernHorizon`, `minimaxHalpernHorizon_le`,
  `minimaxHalpernStop_one`, `minimaxHalpernHorizon_one`, `two_le_minimaxHalpernStop`,
  `two_le_minimaxHalpernHorizon`, `minimaxHalpernSeq_horizon_lt_one`,
  `minimaxHalpernSeq_eq_one_of_gt_horizon`.
- **Scaled Halpern sequence and products**:
  `halpernScaledSeq`, `halpernScaledSeq_def`, `halpernScaledSeq_zero`, `halpernScaledSeq_succ`,
  `halpernScaledSeq_one`, `halpernScaledSeq_two`, `halpernScaledSeq_nonneg`,
  `halpernScaledSeq_pos`, `halpernScaledSeq_lt_one`, `one_sub_halpernScaledSeq_succ`,
  `strictMono_halpernScaledSeq`, `one_lt_halpernScaledSeq_add`, `minimaxHalpernSeq_one`,
  `mul_minimaxHalpernSeq_eq_halpernScaledSeq`, `halpernScaledSeq_lt_of_minimaxHalpernSeq_lt_one`,
  `halpernScaledProd`, `halpernScaledProd_def`, `halpernScaledProd_zero`, `halpernScaledProd_succ`,
  `halpernScaledProd_nonneg`, `halpernScaledSeq_ge_rat`, `halpernScaledProd_ge`.
- **Gain and linear-coefficient estimates**:
  `halpernGain`, `halpernGain_def`, `halpernGain_eq_scaled`, `halpernGain_ge_div_six`,
  `halpernGain_sub_div_eight_nonneg`, `halpernLinCoeff`, `halpernLinCoeff_def`,
  `sum_sub_mul_prod_halpernScaledSeq`, `halpernLinCoeff_two`, `halpernLinCoeff_succ_sub`,
  `halpernLinCoeff_ge`, `halpernLinCoeff_ge_rat`, `pdhDelta2`, `pdhDelta2_def`, `pdhDelta1`,
  `pdhDelta1_def`, `pdhDelta2_pos`, `pdhDelta1_pos`, `pdhDelta2_lt_sub`, `pdhDelta2_le_sub`,
  `pdhDelta1_lt_minimaxHalpernSeq_one`, `pdhDelta2_gain_quad_ge`, `pdhDelta1_linCoeff_quad_ge`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.08151v1`),
`\label{sec4}` and `\label{thm:perturbed-dual-halpern}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08151

/-! ### Minimax Halpern Anchoring Sequence -/

/-- The minimax-optimal Halpern anchoring sequence $m^n(\ell)$ defined by $m^0 = 0$ and
$m^{n+1} = \min\left\{1, \frac{1 + (\ell m^n)^2}{2 \ell}\right\}$. -/
noncomputable def minimaxHalpernSeq (ℓ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => min 1 ((1 + (ℓ * minimaxHalpernSeq ℓ n) ^ 2) / (2 * ℓ))

theorem minimaxHalpernSeq_def (ℓ : ℝ) :
    ∀ n : ℕ, minimaxHalpernSeq ℓ n =
      match n with
      | 0 => 0
      | k + 1 => min 1 ((1 + (ℓ * minimaxHalpernSeq ℓ k) ^ 2) / (2 * ℓ))
  | 0 | _ + 1 => rfl
@[simp, grind =] theorem minimaxHalpernSeq_zero (ℓ : ℝ) : minimaxHalpernSeq ℓ 0 = 0 := rfl
@[simp, grind =] theorem minimaxHalpernSeq_succ (ℓ : ℝ) (n : ℕ) :
    minimaxHalpernSeq ℓ (n + 1) = min 1 ((1 + (ℓ * minimaxHalpernSeq ℓ n) ^ 2) / (2 * ℓ)) := rfl

/-- For $\ell > 0$, every iterate of `minimaxHalpernSeq` is nonnegative. -/
theorem minimaxHalpernSeq_nonneg {ℓ : ℝ} (hℓ : 0 < ℓ) : ∀ n : ℕ, 0 ≤ minimaxHalpernSeq ℓ n
  | 0 => le_rfl
  | _ + 1 => le_min zero_le_one (by positivity)

/-- For $\ell > 0$ and $n \ge 1$, the anchoring weight $m^n(\ell)$ is strictly positive. -/
theorem minimaxHalpernSeq_pos {ℓ : ℝ} (hℓ : 0 < ℓ) {n : ℕ} (hn : 1 ≤ n) :
    0 < minimaxHalpernSeq ℓ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact lt_min zero_lt_one (by positivity)

/-- Every iterate of `minimaxHalpernSeq` is bounded above by $1$. -/
theorem minimaxHalpernSeq_le_one (ℓ : ℝ) : ∀ n : ℕ, minimaxHalpernSeq ℓ n ≤ 1
  | 0 => zero_le_one
  | _ + 1 => min_le_left 1 _

/-- For $\ell > 0$, the sequence $n \mapsto m^n(\ell)$ is nondecreasing. -/
theorem monotone_minimaxHalpernSeq {ℓ : ℝ} (hℓ : 0 < ℓ) : Monotone (minimaxHalpernSeq ℓ) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => rw [minimaxHalpernSeq_zero]; exact minimaxHalpernSeq_nonneg hℓ 1
  | succ k ih =>
    rw [minimaxHalpernSeq_succ, minimaxHalpernSeq_succ]
    refine min_le_min_left 1 ?_
    have hnn : 0 ≤ ℓ * minimaxHalpernSeq ℓ k := mul_nonneg hℓ.le (minimaxHalpernSeq_nonneg hℓ k)
    have hsq : (ℓ * minimaxHalpernSeq ℓ k) ^ 2 ≤ (ℓ * minimaxHalpernSeq ℓ (k + 1)) ^ 2 :=
      pow_le_pow_left₀ hnn (mul_le_mul_of_nonneg_left ih hℓ.le) 2
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Once `minimaxHalpernSeq` reaches $1$ at index $k$ (with $\ell > 0$), it stays equal to $1$ for
all $n \ge k$. -/
theorem minimaxHalpernSeq_eq_one_of_ge {ℓ : ℝ} (hℓ0 : 0 < ℓ) {k n : ℕ}
    (hk : minimaxHalpernSeq ℓ k = 1) (hkn : k ≤ n) : minimaxHalpernSeq ℓ n = 1 :=
  le_antisymm (minimaxHalpernSeq_le_one ℓ n) (hk ▸ monotone_minimaxHalpernSeq hℓ0 hkn)

/-- In the nonexpansive case $\ell = 1$, every anchoring weight $m^n(1)$ is strictly less than
$1$. -/
theorem minimaxHalpernSeq_one_lt_one (n : ℕ) : minimaxHalpernSeq 1 n < 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [minimaxHalpernSeq_succ]
    refine min_lt_iff.mpr (Or.inr ?_)
    have h0 : 0 ≤ minimaxHalpernSeq 1 k := minimaxHalpernSeq_nonneg zero_lt_one k
    have hsq : (1 * minimaxHalpernSeq 1 k) ^ 2 < 1 := by rw [one_mul]; nlinarith
    linarith

/-- For $\ell > 5/8$, the first anchoring weight satisfies $m^1(\ell) = \frac{1}{2 \ell}$. -/
theorem minimaxHalpernSeq_one_step {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) :
    minimaxHalpernSeq ℓ 1 = 1 / (2 * ℓ) := by
  rw [minimaxHalpernSeq_succ, minimaxHalpernSeq_zero]
  have hlt : (1 + (ℓ * 0) ^ 2) / (2 * ℓ) ≤ 1 := by
    rw [mul_zero, zero_pow two_ne_zero, add_zero, div_le_one (by linarith)]; linarith
  rw [min_eq_right hlt, mul_zero, zero_pow two_ne_zero, add_zero]

/-- For $\ell > 5/8$, the first anchoring weight satisfies $m^1(\ell) < 1$. -/
theorem minimaxHalpernSeq_one_step_lt_one {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) :
    minimaxHalpernSeq ℓ 1 < 1 := by
  rw [minimaxHalpernSeq_one_step hℓ, div_lt_one (by linarith)]; linarith

/-- For $\ell > 5/8$, the second anchoring weight satisfies $m^2(\ell) = \frac{5}{8 \ell}$. -/
theorem minimaxHalpernSeq_two_step {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) :
    minimaxHalpernSeq ℓ 2 = 5 / (8 * ℓ) := by
  change minimaxHalpernSeq ℓ (1 + 1) = 5 / (8 * ℓ)
  rw [minimaxHalpernSeq_succ, minimaxHalpernSeq_one_step hℓ]
  have hℓne : ℓ ≠ 0 := by linarith
  have hval : (1 + (ℓ * (1 / (2 * ℓ))) ^ 2) / (2 * ℓ) = 5 / (8 * ℓ) := by field_simp; ring
  rw [hval, min_eq_right ((div_le_one (by linarith)).mpr (by linarith))]

/-- For $\ell > 5/8$, the second anchoring weight satisfies $m^2(\ell) < 1$. -/
theorem minimaxHalpernSeq_two_step_lt_one {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) :
    minimaxHalpernSeq ℓ 2 < 1 := by
  rw [minimaxHalpernSeq_two_step hℓ, div_lt_one (by linarith)]; linarith

/-! ### Stopping Index $n_*$ and Effective Horizon $N_*$ -/

/-- The stopping index $n_*(\ell) = \inf\{n \ge 1 : m^{n+1}(\ell) = 1\}$ in $\mathbb{N}_\infty$,
with $\inf \emptyset = \top$. -/
noncomputable def minimaxHalpernStop (ℓ : ℝ) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ n = (k : ℕ∞) ∧ minimaxHalpernSeq ℓ (k + 1) = 1 }
theorem minimaxHalpernStop_def (ℓ : ℝ) :
    minimaxHalpernStop ℓ =
      sInf { n : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ n = (k : ℕ∞) ∧ minimaxHalpernSeq ℓ (k + 1) = 1 } := rfl

/-- The effective nonclipped Halpern horizon $N_*(\ell, N) = \min\{n_*(\ell), N\}$. -/
noncomputable def minimaxHalpernHorizon (ℓ : ℝ) (N : ℕ) : ℕ :=
  (min (minimaxHalpernStop ℓ) (N : ℕ∞)).toNat
theorem minimaxHalpernHorizon_def (ℓ : ℝ) (N : ℕ) :
    minimaxHalpernHorizon ℓ N = (min (minimaxHalpernStop ℓ) (N : ℕ∞)).toNat := rfl

/-- Coercing `minimaxHalpernHorizon` to $\mathbb{N}_\infty$ recovers $\min(n_*(\ell), N)$. -/
theorem coe_minimaxHalpernHorizon (ℓ : ℝ) (N : ℕ) :
    (minimaxHalpernHorizon ℓ N : ℕ∞) = min (minimaxHalpernStop ℓ) (N : ℕ∞) := by
  rw [minimaxHalpernHorizon_def, ENat.natCast_toNat]
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top N) (min_le_right _ _)

/-- The effective horizon $N_*(\ell, N)$ never exceeds $N$. -/
theorem minimaxHalpernHorizon_le (ℓ : ℝ) (N : ℕ) : minimaxHalpernHorizon ℓ N ≤ N := by
  rw [← ENat.natCast_le_natCast, coe_minimaxHalpernHorizon]; exact min_le_right _ _

/-- In the nonexpansive case $\ell = 1$, clipping never occurs, so $n_*(1) = \top$. -/
@[simp] theorem minimaxHalpernStop_one : minimaxHalpernStop 1 = ⊤ := by
  rw [minimaxHalpernStop_def, sInf_eq_top]
  rintro _ ⟨k, -, -, hk⟩
  exact absurd hk (minimaxHalpernSeq_one_lt_one (k + 1)).ne

/-- In the nonexpansive case $\ell = 1$, the effective horizon satisfies $N_*(1, N) = N$. -/
@[simp] theorem minimaxHalpernHorizon_one (N : ℕ) : minimaxHalpernHorizon 1 N = N := by
  rw [minimaxHalpernHorizon_def, minimaxHalpernStop_one, top_inf_eq, ENat.toNat_natCast]

/-- For $\ell > 5/8$, the stopping index satisfies $2 \le n_*(\ell)$. -/
theorem two_le_minimaxHalpernStop {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) :
    (2 : ℕ∞) ≤ minimaxHalpernStop ℓ := by
  rw [minimaxHalpernStop_def]
  refine le_sInf fun n ⟨k, hk1, hn, hkseq⟩ ↦ ?_
  subst hn
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hkeq : k = 1 := by omega
    subst hkeq
    exact (minimaxHalpernSeq_two_step_lt_one hℓ).ne hkseq
  exact_mod_cast hk2

/-- For $\ell > 5/8$ and $N \ge 2$, the effective horizon satisfies $2 \le N_*(\ell, N)$. -/
theorem two_le_minimaxHalpernHorizon {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) {N : ℕ} (hN : 2 ≤ N) :
    2 ≤ minimaxHalpernHorizon ℓ N := by
  rw [← ENat.natCast_le_natCast, coe_minimaxHalpernHorizon]
  exact le_min (two_le_minimaxHalpernStop hℓ) (ENat.natCast_le_natCast.mpr hN)

/-- For $\ell > 5/8$ and $N \ge 2$, the anchoring weight at the effective horizon is strictly
unclipped: $m^{N_*}(\ell) < 1$. -/
theorem minimaxHalpernSeq_horizon_lt_one {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) {N : ℕ} (hN : 2 ≤ N) :
    minimaxHalpernSeq ℓ (minimaxHalpernHorizon ℓ N) < 1 := by
  set K := minimaxHalpernHorizon ℓ N
  have hK2 : 2 ≤ K := two_le_minimaxHalpernHorizon hℓ hN
  refine lt_of_le_of_ne (minimaxHalpernSeq_le_one ℓ K) fun heq ↦ ?_
  have hmem : ((K - 1 : ℕ) : ℕ∞) ∈
      { n : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ n = (k : ℕ∞) ∧ minimaxHalpernSeq ℓ (k + 1) = 1 } :=
    ⟨K - 1, by omega, rfl, by rwa [show K - 1 + 1 = K by omega]⟩
  have hKcoe : (K : ℕ∞) ≤ ((K - 1 : ℕ) : ℕ∞) :=
    (coe_minimaxHalpernHorizon ℓ N).trans_le ((min_le_left _ _).trans (sInf_le hmem))
  have hKle : K ≤ K - 1 := ENat.natCast_le_natCast.mp hKcoe
  omega

/-- For $\ell > 5/8$, every index $k$ strictly beyond $N_*(\ell, N)$ and at most $N$ is clipped to
$m^k(\ell) = 1$. -/
theorem minimaxHalpernSeq_eq_one_of_gt_horizon {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) {N k : ℕ}
    (hk : minimaxHalpernHorizon ℓ N < k) (hkN : k ≤ N) : minimaxHalpernSeq ℓ k = 1 := by
  set K := minimaxHalpernHorizon ℓ N
  have hKN : K < N := lt_of_lt_of_le hk hkN
  have hmin : min (minimaxHalpernStop ℓ) (N : ℕ∞) = (K : ℕ∞) :=
    (coe_minimaxHalpernHorizon ℓ N).symm
  have hstop_lt_N : minimaxHalpernStop ℓ < (N : ℕ∞) := by
    by_contra hge; push Not at hge; rw [min_eq_right hge] at hmin
    exact hKN.ne (ENat.natCast_inj.mp hmin).symm
  have hstop_eq : minimaxHalpernStop ℓ = (K : ℕ∞) := by rwa [min_eq_left hstop_lt_N.le] at hmin
  let S : Set ℕ∞ :=
    { n : ℕ∞ | ∃ j : ℕ, 1 ≤ j ∧ n = (j : ℕ∞) ∧ minimaxHalpernSeq ℓ (j + 1) = 1 }
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop : minimaxHalpernStop ℓ = ⊤ := by
      rw [minimaxHalpernStop_def]; change sInf S = ⊤; rw [hemp, sInf_empty]
    exact ENat.natCast_ne_top K (hstop_eq.symm.trans htop)
  have hmem : (K : ℕ∞) ∈ S := hstop_eq ▸ csInf_mem hne
  obtain ⟨j, -, hj, hjseq⟩ := hmem
  have hKj : K = j := ENat.natCast_inj.mp hj
  subst hKj
  exact minimaxHalpernSeq_eq_one_of_ge (by linarith) hjseq hk

/-! ### Unclipped Scaled Halpern Sequence and Products -/

/-- The unclipped scaled Halpern sequence $x_n$ defined by $x_0 = 0$ and
$x_{n+1} = \frac{1 + x_n^2}{2}$. -/
noncomputable def halpernScaledSeq : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 + halpernScaledSeq n ^ 2) / 2

theorem halpernScaledSeq_def :
    ∀ n : ℕ, halpernScaledSeq n =
      match n with
      | 0 => 0
      | k + 1 => (1 + halpernScaledSeq k ^ 2) / 2
  | 0 | _ + 1 => rfl
@[simp, grind =] theorem halpernScaledSeq_zero : halpernScaledSeq 0 = 0 := rfl
@[simp, grind =] theorem halpernScaledSeq_succ (n : ℕ) :
    halpernScaledSeq (n + 1) = (1 + halpernScaledSeq n ^ 2) / 2 := rfl

/-- First value $x_1 = 1/2$ of `halpernScaledSeq`. -/
theorem halpernScaledSeq_one : halpernScaledSeq 1 = 1 / 2 := by
  change halpernScaledSeq (0 + 1) = 1 / 2; norm_num [halpernScaledSeq_succ, halpernScaledSeq_zero]

/-- Second value $x_2 = 5/8$ of `halpernScaledSeq`. -/
theorem halpernScaledSeq_two : halpernScaledSeq 2 = 5 / 8 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, halpernScaledSeq_succ, halpernScaledSeq_one]; norm_num

/-- Every term of `halpernScaledSeq` is nonnegative. -/
theorem halpernScaledSeq_nonneg : ∀ n : ℕ, 0 ≤ halpernScaledSeq n
  | 0 => le_rfl
  | _ + 1 => by rw [halpernScaledSeq_succ]; positivity

/-- Every term $x_n$ with $n \ge 1$ is strictly positive. -/
theorem halpernScaledSeq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < halpernScaledSeq n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [halpernScaledSeq_succ]; positivity

/-- Every term of `halpernScaledSeq` is strictly less than $1$. -/
theorem halpernScaledSeq_lt_one (n : ℕ) : halpernScaledSeq n < 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [halpernScaledSeq_succ]
    have h0 : 0 ≤ halpernScaledSeq k := halpernScaledSeq_nonneg k
    nlinarith

/-- Complementary step identity $1 - x_{n+1} = \frac{(1 - x_n)(1 + x_n)}{2}$. -/
theorem one_sub_halpernScaledSeq_succ (n : ℕ) :
    1 - halpernScaledSeq (n + 1) = (1 - halpernScaledSeq n) * (1 + halpernScaledSeq n) / 2 := by
  rw [halpernScaledSeq_succ]; ring

/-- The unclipped scaled sequence `halpernScaledSeq` is strictly increasing. -/
theorem strictMono_halpernScaledSeq : StrictMono halpernScaledSeq := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hsub : 0 < 1 - halpernScaledSeq n := sub_pos.mpr (halpernScaledSeq_lt_one n)
  have hdiff :
      halpernScaledSeq (n + 1) - halpernScaledSeq n = (1 - halpernScaledSeq n) ^ 2 / 2 := by
    rw [halpernScaledSeq_succ]; ring
  have hpos : 0 < (1 - halpernScaledSeq n) ^ 2 / 2 := by positivity
  linarith

/-- For $K \ge 2$, the consecutive sum $x_{K-1} + x_K$ strictly exceeds $1$. -/
theorem one_lt_halpernScaledSeq_add {K : ℕ} (hK : 2 ≤ K) :
    1 < halpernScaledSeq (K - 1) + halpernScaledSeq K := by
  have h1 : halpernScaledSeq 1 ≤ halpernScaledSeq (K - 1) :=
    strictMono_halpernScaledSeq.monotone (by omega)
  have h2 : halpernScaledSeq 2 ≤ halpernScaledSeq K := strictMono_halpernScaledSeq.monotone hK
  rw [halpernScaledSeq_one] at h1; rw [halpernScaledSeq_two] at h2; linarith

/-- In the nonexpansive case $\ell = 1$, `minimaxHalpernSeq` coincides with `halpernScaledSeq`. -/
theorem minimaxHalpernSeq_one (n : ℕ) : minimaxHalpernSeq 1 n = halpernScaledSeq n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [minimaxHalpernSeq_succ, ih, one_mul, mul_one, ← halpernScaledSeq_succ]
    exact min_eq_right (halpernScaledSeq_lt_one (k + 1)).le

/-- Whenever $m^K(\ell) < 1$ with $\ell > 0$, the rescaled weights $\ell m^k(\ell)$ agree with
$x_k$ for all $k \le K$. -/
theorem mul_minimaxHalpernSeq_eq_halpernScaledSeq {ℓ : ℝ} (hℓ : 0 < ℓ) {K k : ℕ}
    (hK : minimaxHalpernSeq ℓ K < 1) (hk : k ≤ K) :
    ℓ * minimaxHalpernSeq ℓ k = halpernScaledSeq k := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hj1lt : minimaxHalpernSeq ℓ (j + 1) < 1 :=
      lt_of_le_of_lt (monotone_minimaxHalpernSeq hℓ hk) hK
    rw [minimaxHalpernSeq_succ] at hj1lt ⊢
    have hlt : (1 + (ℓ * minimaxHalpernSeq ℓ j) ^ 2) / (2 * ℓ) < 1 :=
      (min_lt_iff.mp hj1lt).resolve_left (lt_irrefl 1)
    rw [min_eq_right hlt.le, ih (Nat.le_of_succ_le hk), halpernScaledSeq_succ]
    have hℓne : ℓ ≠ 0 := hℓ.ne'
    field_simp

/-- Whenever $m^K(\ell) < 1$ with $\ell > 0$, every scaled term $x_k$ with $k \le K$ satisfies
$x_k < \ell$. -/
theorem halpernScaledSeq_lt_of_minimaxHalpernSeq_lt_one {ℓ : ℝ} (hℓ : 0 < ℓ) {K k : ℕ}
    (hK : minimaxHalpernSeq ℓ K < 1) (hk : k ≤ K) :
    halpernScaledSeq k < ℓ := by
  rw [← mul_minimaxHalpernSeq_eq_halpernScaledSeq hℓ hK hk]
  have hkl : minimaxHalpernSeq ℓ k < 1 := lt_of_le_of_lt (monotone_minimaxHalpernSeq hℓ hk) hK
  nlinarith

/-- The partial product $X_n = \prod_{r=1}^n x_r$ of `halpernScaledSeq`. -/
noncomputable def halpernScaledProd (n : ℕ) : ℝ := ∏ r ∈ Finset.Icc 1 n, halpernScaledSeq r
theorem halpernScaledProd_def (n : ℕ) :
    halpernScaledProd n = ∏ r ∈ Finset.Icc 1 n, halpernScaledSeq r := rfl
@[simp, grind =] theorem halpernScaledProd_zero : halpernScaledProd 0 = 1 := by
  simp [halpernScaledProd_def]
@[simp, grind =] theorem halpernScaledProd_succ (n : ℕ) :
    halpernScaledProd (n + 1) = halpernScaledProd n * halpernScaledSeq (n + 1) := by
  rw [halpernScaledProd_def, halpernScaledProd_def,
    Finset.prod_Icc_succ_top (Nat.succ_pos n) halpernScaledSeq]

/-- Every partial product $X_n$ is nonnegative. -/
theorem halpernScaledProd_nonneg (n : ℕ) : 0 ≤ halpernScaledProd n :=
  Finset.prod_nonneg fun r _ ↦ halpernScaledSeq_nonneg r

/-! ### Terminal Gain $g_K$ and Lower Bounds -/

/-- The terminal-row perturbation gain
$g_K(\ell) = 1 - \ell m^K(\ell) - \ell^K \prod_{r=1}^K m^r(\ell)$. -/
noncomputable def halpernGain (ℓ : ℝ) (K : ℕ) : ℝ :=
  1 - ℓ * minimaxHalpernSeq ℓ K - ℓ ^ K * ∏ r ∈ Finset.Icc 1 K, minimaxHalpernSeq ℓ r
theorem halpernGain_def (ℓ : ℝ) (K : ℕ) :
    halpernGain ℓ K =
      1 - ℓ * minimaxHalpernSeq ℓ K - ℓ ^ K * ∏ r ∈ Finset.Icc 1 K, minimaxHalpernSeq ℓ r := rfl

/-- In the unclipped regime $m^K(\ell) < 1$ ($\ell > 0$), the gain $g_K(\ell)$ reduces to the
$\ell$-independent quantity $1 - x_K - \prod_{r=1}^K x_r$. -/
theorem halpernGain_eq_scaled {ℓ : ℝ} (hℓ : 0 < ℓ) {K : ℕ} (hK : minimaxHalpernSeq ℓ K < 1) :
    halpernGain ℓ K = 1 - halpernScaledSeq K - ∏ r ∈ Finset.Icc 1 K, halpernScaledSeq r := by
  rw [halpernGain_def, mul_minimaxHalpernSeq_eq_halpernScaledSeq hℓ hK le_rfl]
  congr 1
  have hcard : (Finset.Icc 1 K).card = K := by simp
  rw [show ℓ ^ K = ∏ _r ∈ Finset.Icc 1 K, ℓ by rw [Finset.prod_const, hcard],
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r hr ↦
    mul_minimaxHalpernSeq_eq_halpernScaledSeq hℓ hK (Finset.mem_Icc.mp hr).2

private lemma halpernScaledProd_le_five_div_six_mul {K : ℕ} (hK : 2 ≤ K) :
    halpernScaledProd K ≤ (5 : ℝ) / 6 * (1 - halpernScaledSeq K) := by
  induction K, hK using Nat.le_induction with
  | base =>
    rw [show (2 : ℕ) = 1 + 1 from rfl, halpernScaledProd_succ, halpernScaledProd_succ,
      halpernScaledProd_zero, halpernScaledSeq_one, halpernScaledSeq_two]; norm_num
  | succ n _ ih =>
    rw [halpernScaledProd_succ, one_sub_halpernScaledSeq_succ]
    have hx0 := halpernScaledSeq_nonneg n
    have hx1 := (halpernScaledSeq_lt_one n).le
    have hstep : halpernScaledSeq (n + 1) ≤ (1 + halpernScaledSeq n) / 2 := by
      rw [halpernScaledSeq_succ]; have : halpernScaledSeq n ^ 2 ≤ halpernScaledSeq n := by nlinarith
      linarith
    calc
      halpernScaledProd n * halpernScaledSeq (n + 1)
          ≤ ((5 : ℝ) / 6 * (1 - halpernScaledSeq n)) * halpernScaledSeq (n + 1) :=
        mul_le_mul_of_nonneg_right ih (halpernScaledSeq_nonneg (n + 1))
      _ ≤ ((5 : ℝ) / 6 * (1 - halpernScaledSeq n)) * ((1 + halpernScaledSeq n) / 2) :=
        mul_le_mul_of_nonneg_left hstep (by linarith)
      _ = (5 : ℝ) / 6 * ((1 - halpernScaledSeq n) * (1 + halpernScaledSeq n) / 2) := by ring

/-- For $5/8 < \ell \le 1$ and $K \ge 2$ with $m^K(\ell) < 1$, the terminal perturbation gain
satisfies $g_K(\ell) \ge \frac{1 - m^K(\ell)}{6}$. -/
theorem halpernGain_ge_div_six {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) (hℓ1 : ℓ ≤ 1) {K : ℕ}
    (hK : 2 ≤ K) (hm : minimaxHalpernSeq ℓ K < 1) :
    (1 - minimaxHalpernSeq ℓ K) / 6 ≤ halpernGain ℓ K := by
  have hℓ0 : 0 < ℓ := by linarith
  rw [halpernGain_eq_scaled hℓ0 hm, ← halpernScaledProd_def]
  have hprod := halpernScaledProd_le_five_div_six_mul hK
  have hxK := (mul_minimaxHalpernSeq_eq_halpernScaledSeq hℓ0 hm le_rfl).symm
  have hdiff := mul_nonneg (sub_nonneg.mpr hℓ1) (minimaxHalpernSeq_nonneg hℓ0 K)
  linarith

/-- For $5/8 < \ell \le 1$ and $K \ge 2$ with $m^K(\ell) < 1$, the terminal perturbation gain
satisfies $g_K(\ell) - \frac{1 - m^K(\ell)}{8} \ge 0$. -/
theorem halpernGain_sub_div_eight_nonneg {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) (hℓ1 : ℓ ≤ 1) {K : ℕ}
    (hK : 2 ≤ K) (hm : minimaxHalpernSeq ℓ K < 1) :
    0 ≤ halpernGain ℓ K - (1 - minimaxHalpernSeq ℓ K) / 8 := by
  have h6 := halpernGain_ge_div_six hℓ hℓ1 hK hm; have hm1 := minimaxHalpernSeq_le_one ℓ K; linarith

/-! ### Rational Product Lower Bounds and Linear Coefficient $a_K$ -/

/-- Rational lower bound $x_k \ge \frac{k + 1}{k + 3}$ for all $k \ge 1$. -/
theorem halpernScaledSeq_ge_rat {k : ℕ} (hk : 1 ≤ k) :
    (k + 1 : ℝ) / (k + 3) ≤ halpernScaledSeq k := by
  induction k, hk using Nat.le_induction with
  | base => rw [halpernScaledSeq_one]; norm_num
  | succ n _ ih =>
    rw [halpernScaledSeq_succ]
    have hd1 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hd2 : (0 : ℝ) < (n : ℝ) + 1 + 3 := by positivity
    have hsq := pow_le_pow_left₀ (by positivity) ih 2
    have hrat : ((n + 1 : ℕ) + 1 : ℝ) / ((n + 1 : ℕ) + 3) ≤
        (1 + (((n : ℝ) + 1) / ((n : ℝ) + 3)) ^ 2) / 2 := by
      push_cast; rw [div_le_div_iff₀ hd2 zero_lt_two]
      have hident : (1 + (((n : ℝ) + 1) / ((n : ℝ) + 3)) ^ 2) * ((n : ℝ) + 1 + 3) -
          ((n : ℝ) + 1 + 1) * 2 = 4 / ((n : ℝ) + 3) ^ 2 := by field_simp; ring
      have hpos : (0 : ℝ) ≤ 4 / ((n : ℝ) + 3) ^ 2 := by positivity
      linarith
    linarith

private lemma halpernScaledProd_ge_aux : ∀ n : ℕ, 6 / ((n + 2 : ℝ) * (n + 3)) ≤ halpernScaledProd n
  | 0 => by rw [halpernScaledProd_zero]; norm_num
  | m + 1 => by
    rw [halpernScaledProd_succ]
    refine le_trans ?_ (mul_le_mul (halpernScaledProd_ge_aux m)
      (halpernScaledSeq_ge_rat (Nat.succ_pos m)) (by positivity) (halpernScaledProd_nonneg m))
    push_cast
    have : (m : ℝ) + 2 ≠ 0 := by positivity
    have : (m : ℝ) + 3 ≠ 0 := by positivity
    have : (m : ℝ) + 1 + 3 ≠ 0 := by positivity
    field_simp; ring_nf; exact le_rfl

/-- For $K \ge 2$, the partial product $X_{K-2}$ satisfies $X_{K-2} \ge \frac{6}{K (K + 1)}$. -/
theorem halpernScaledProd_ge {K : ℕ} (hK : 2 ≤ K) :
    6 / ((K : ℝ) * (K + 1)) ≤ halpernScaledProd (K - 2) := by
  have h := halpernScaledProd_ge_aux (K - 2)
  have h1 : ((K - 2 : ℕ) + 2 : ℝ) = (K : ℝ) := by exact_mod_cast (show K - 2 + 2 = K by omega)
  have h2 : ((K - 2 : ℕ) + 3 : ℝ) = (K : ℝ) + 1 := by
    exact_mod_cast (show K - 2 + 3 = K + 1 by omega)
  rwa [h1, h2] at h

/-- The first-row linear residual sensitivity coefficient
$a_K = \sum_{t=1}^{K-1} (x_t - x_{t-1}) \left(\prod_{r=t}^{K-2} x_r\right)
(x_{K-1} + x_K - 1 - x_{t-1})$. -/
noncomputable def halpernLinCoeff (K : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 (K - 1),
    (halpernScaledSeq t - halpernScaledSeq (t - 1)) *
      (∏ r ∈ Finset.Icc t (K - 2), halpernScaledSeq r) *
      (halpernScaledSeq (K - 1) + halpernScaledSeq K - 1 - halpernScaledSeq (t - 1))

theorem halpernLinCoeff_def (K : ℕ) :
    halpernLinCoeff K =
      ∑ t ∈ Finset.Icc 1 (K - 1),
        (halpernScaledSeq t - halpernScaledSeq (t - 1)) *
          (∏ r ∈ Finset.Icc t (K - 2), halpernScaledSeq r) *
          (halpernScaledSeq (K - 1) + halpernScaledSeq K - 1 - halpernScaledSeq (t - 1)) := rfl

private lemma prod_Icc_halpernScaledSeq_step {k t : ℕ} (hk : 2 ≤ k) (ht : t ≤ k - 1) :
    ∏ r ∈ Finset.Icc t (k - 1), halpernScaledSeq r =
      (∏ r ∈ Finset.Icc t (k - 2), halpernScaledSeq r) * halpernScaledSeq (k - 1) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [Finset.Icc_self, Finset.prod_singleton, Finset.Icc_eq_empty (by omega),
      Finset.prod_empty, one_mul]
  · rw [show k - 1 = (k - 2) + 1 by omega,
      Finset.prod_Icc_succ_top (by omega) halpernScaledSeq]

/-- Telescoping identity
$\sum_{t=1}^{k-1} (x_t - x_{t-1}) \prod_{r=t}^{k-2} x_r = 1 - x_{k-1}$ for $k \ge 2$. -/
theorem sum_sub_mul_prod_halpernScaledSeq {k : ℕ} (hk : 2 ≤ k) :
    ∑ t ∈ Finset.Icc 1 (k - 1),
      (halpernScaledSeq t - halpernScaledSeq (t - 1)) *
        (∏ r ∈ Finset.Icc t (k - 2), halpernScaledSeq r) =
      1 - halpernScaledSeq (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, Finset.Icc_self, Finset.sum_singleton,
      Finset.Icc_eq_empty (by omega), Finset.prod_empty, halpernScaledSeq_one,
      halpernScaledSeq_zero]
    norm_num
  | succ m hm ih =>
    rw [show m + 1 - 1 = m from rfl, show m + 1 - 2 = m - 1 from rfl]
    have hm_succ : m = (m - 1) + 1 := by omega
    have hemp : Finset.Icc m (m - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    conv_lhs => rw [hm_succ]
    rw [Finset.sum_Icc_succ_top (by omega), ← hm_succ, hemp, Finset.prod_empty, mul_one]
    have hsum :
        ∑ t ∈ Finset.Icc 1 (m - 1),
          (halpernScaledSeq t - halpernScaledSeq (t - 1)) *
            (∏ r ∈ Finset.Icc t (m - 1), halpernScaledSeq r) =
          (∑ t ∈ Finset.Icc 1 (m - 1),
            (halpernScaledSeq t - halpernScaledSeq (t - 1)) *
              (∏ r ∈ Finset.Icc t (m - 2), halpernScaledSeq r)) * halpernScaledSeq (m - 1) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [prod_Icc_halpernScaledSeq_step hm (Finset.mem_Icc.mp ht).2, mul_assoc]
    rw [hsum, ih, show halpernScaledSeq m = (1 + halpernScaledSeq (m - 1) ^ 2) / 2 by
      conv_lhs => rw [hm_succ, halpernScaledSeq_succ]]
    ring

/-- Base value $a_2 = 1/16$ of `halpernLinCoeff`. -/
theorem halpernLinCoeff_two : halpernLinCoeff 2 = 1 / 16 := by
  rw [halpernLinCoeff_def, show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, Finset.Icc_self,
    Finset.sum_singleton, Finset.Icc_eq_empty (by omega), Finset.prod_empty, halpernScaledSeq_one,
    halpernScaledSeq_two, halpernScaledSeq_zero]; norm_num

/-- Two-term telescoping recurrence
$a_{k+1} - x_{k-1} a_k = \frac{(1 - x_{k-1}^2)^3}{16}$ for all $k \ge 2$. -/
theorem halpernLinCoeff_succ_sub {k : ℕ} (hk : 2 ≤ k) :
    halpernLinCoeff (k + 1) - halpernScaledSeq (k - 1) * halpernLinCoeff k =
      (1 - halpernScaledSeq (k - 1) ^ 2) ^ 3 / 16 := by
  rw [halpernLinCoeff_def, halpernLinCoeff_def,
    show k + 1 - 1 = k from rfl, show k + 1 - 2 = k - 1 from rfl]
  set x := halpernScaledSeq
  set w : ℕ → ℝ := fun t ↦ (x t - x (t - 1)) * (∏ r ∈ Finset.Icc t (k - 2), x r)
  have hk_succ : k = (k - 1) + 1 := by omega
  have hemp : Finset.Icc ((k - 1) + 1) (k - 1) = ∅ := Finset.Icc_eq_empty (by omega)
  have hsplit :
      ∑ t ∈ Finset.Icc 1 k,
        (x t - x (t - 1)) * (∏ r ∈ Finset.Icc t (k - 1), x r) * (x k + x (k + 1) - 1 - x (t - 1)) =
        (∑ t ∈ Finset.Icc 1 (k - 1), w t * x (k - 1) * (x k + x (k + 1) - 1 - x (t - 1))) +
          (x k - x (k - 1)) * (x k + x (k + 1) - 1 - x (k - 1)) := by
    conv_lhs => arg 1; rw [hk_succ]
    rw [Finset.sum_Icc_succ_top (by omega), hemp, Finset.prod_empty, mul_one, ← hk_succ]
    congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [prod_Icc_halpernScaledSeq_step hk (Finset.mem_Icc.mp ht).2]; dsimp [w, x]; ring
  rw [hsplit, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
  have hcomb :
      ∑ t ∈ Finset.Icc 1 (k - 1),
        (w t * x (k - 1) * (x k + x (k + 1) - 1 - x (t - 1)) -
          x (k - 1) * (w t * (x (k - 1) + x k - 1 - x (t - 1)))) =
        (∑ t ∈ Finset.Icc 1 (k - 1), w t) * (x (k - 1) * (x (k + 1) - x (k - 1))) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hcomb, sum_sub_mul_prod_halpernScaledSeq hk]; dsimp [x]
  rw [show halpernScaledSeq k = (1 + halpernScaledSeq (k - 1) ^ 2) / 2 by
    conv_lhs => rw [hk_succ, halpernScaledSeq_succ]]
  ring

/-- Product lower bound $a_K \ge \frac{X_{K-2}}{16}$ for all $K \ge 2$. -/
theorem halpernLinCoeff_ge {K : ℕ} (hK : 2 ≤ K) :
    halpernScaledProd (K - 2) / 16 ≤ halpernLinCoeff K := by
  induction K, hK using Nat.le_induction with
  | base => rw [Nat.sub_self, halpernScaledProd_zero, halpernLinCoeff_two]
  | succ k hk ih =>
    rw [show k + 1 - 2 = (k - 2) + 1 by omega, halpernScaledProd_succ,
      show (k - 2) + 1 = k - 1 by omega]
    have hrec := halpernLinCoeff_succ_sub hk
    have hx0 := halpernScaledSeq_nonneg (k - 1); have hx1 := halpernScaledSeq_lt_one (k - 1)
    have hsub_nn : 0 ≤ 1 - halpernScaledSeq (k - 1) ^ 2 := by nlinarith
    have hcube : 0 ≤ (1 - halpernScaledSeq (k - 1) ^ 2) ^ 3 / 16 := by positivity
    have hmul := mul_le_mul_of_nonneg_left ih hx0
    linarith

/-- Explicit rational lower bound $a_K \ge \frac{3}{8 K (K + 1)}$ for all $K \ge 2$. -/
theorem halpernLinCoeff_ge_rat {K : ℕ} (hK : 2 ≤ K) :
    3 / (8 * (K : ℝ) * (K + 1)) ≤ halpernLinCoeff K := by
  have hprod := halpernScaledProd_ge hK; have hlin := halpernLinCoeff_ge hK
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have heq : 3 / (8 * (K : ℝ) * (K + 1)) = (6 / ((K : ℝ) * (K + 1))) / 16 := by
    rw [div_div]
    have : (K : ℝ) ≠ 0 := by linarith
    have : (K : ℝ) + 1 ≠ 0 := by linarith
    field_simp; ring
  linarith

/-! ### Perturbation Parameters $\delta_2, \delta_1$ and Quadratic Decrease Bounds -/

/-- Terminal-row perturbation parameter
$\delta_2(\ell, N) = \frac{1 - m^{N_*}(\ell)}{8 \ell}$ for Perturbed Dual-Halpern iteration. -/
noncomputable def pdhDelta2 (ℓ : ℝ) (N : ℕ) : ℝ :=
  (1 - minimaxHalpernSeq ℓ (minimaxHalpernHorizon ℓ N)) / (8 * ℓ)
theorem pdhDelta2_def (ℓ : ℝ) (N : ℕ) :
    pdhDelta2 ℓ N = (1 - minimaxHalpernSeq ℓ (minimaxHalpernHorizon ℓ N)) / (8 * ℓ) := rfl

/-- Initial-row perturbation parameter
$\delta_1(\ell, N) = \frac{3}{16 \ell N_* (N_* + 1)}$ for Perturbed Dual-Halpern iteration. -/
noncomputable def pdhDelta1 (ℓ : ℝ) (N : ℕ) : ℝ :=
  3 / (16 * ℓ * (minimaxHalpernHorizon ℓ N : ℝ) * ((minimaxHalpernHorizon ℓ N : ℝ) + 1))
theorem pdhDelta1_def (ℓ : ℝ) (N : ℕ) :
    pdhDelta1 ℓ N =
      3 / (16 * ℓ * (minimaxHalpernHorizon ℓ N : ℝ) * ((minimaxHalpernHorizon ℓ N : ℝ) + 1)) := rfl

/-- For $\ell > 5/8$ and $N \ge 2$, the terminal perturbation $\delta_2(\ell, N)$ is strictly
positive. -/
theorem pdhDelta2_pos {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) {N : ℕ} (hN : 2 ≤ N) :
    0 < pdhDelta2 ℓ N :=
  div_pos (sub_pos.mpr (minimaxHalpernSeq_horizon_lt_one hℓ hN)) (by linarith)

/-- For $\ell > 5/8$ and $N \ge 2$, the initial perturbation $\delta_1(\ell, N)$ is strictly
positive. -/
theorem pdhDelta1_pos {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) {N : ℕ} (hN : 2 ≤ N) :
    0 < pdhDelta1 ℓ N := by
  rw [pdhDelta1_def]
  have hK : (2 : ℝ) ≤ (minimaxHalpernHorizon ℓ N : ℝ) := by
    exact_mod_cast two_le_minimaxHalpernHorizon hℓ hN
  have hℓ0 : 0 < ℓ := by linarith
  positivity

/-- For $\ell > 5/8$ and $N \ge 2$, $\delta_2(\ell, N)$ is strictly less than
$1 - m^{N_*}(\ell)$. -/
theorem pdhDelta2_lt_sub {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) {N : ℕ} (hN : 2 ≤ N) :
    pdhDelta2 ℓ N < 1 - minimaxHalpernSeq ℓ (minimaxHalpernHorizon ℓ N) :=
  div_lt_self (sub_pos.mpr (minimaxHalpernSeq_horizon_lt_one hℓ hN)) (by linarith)

/-- Feasibility upper bound $\delta_2(\ell, N) \le 1 - m^{N_*}(\ell)$ for $\ell > 5/8$ and
$N \ge 2$. -/
theorem pdhDelta2_le_sub {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) {N : ℕ} (hN : 2 ≤ N) :
    pdhDelta2 ℓ N ≤ 1 - minimaxHalpernSeq ℓ (minimaxHalpernHorizon ℓ N) :=
  (pdhDelta2_lt_sub hℓ hN).le

/-- Feasibility bound $\delta_1(\ell, N) < m^1(\ell)$ for $\ell > 5/8$ and $N \ge 2$. -/
theorem pdhDelta1_lt_minimaxHalpernSeq_one {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) {N : ℕ} (hN : 2 ≤ N) :
    pdhDelta1 ℓ N < minimaxHalpernSeq ℓ 1 := by
  rw [pdhDelta1_def, minimaxHalpernSeq_one_step hℓ]
  have hK : (2 : ℝ) ≤ (minimaxHalpernHorizon ℓ N : ℝ) := by
    exact_mod_cast two_le_minimaxHalpernHorizon hℓ hN
  set K : ℝ := (minimaxHalpernHorizon ℓ N : ℝ)
  have hℓ0 : 0 < ℓ := by linarith
  have hprod : 6 ≤ K * (K + 1) := by nlinarith
  have hden : 96 * ℓ ≤ 16 * ℓ * K * (K + 1) := by nlinarith
  refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden).trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith

/-- Quadratic terminal-row residual decrease lower bound
$g_{N_*} \delta_2 - \ell \delta_2^2 \ge \ell (\delta_2^2 / 3)$ for $5/8 < \ell \le 1$ and
$N \ge 2$. -/
theorem pdhDelta2_gain_quad_ge {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) (hℓ1 : ℓ ≤ 1) {N : ℕ}
    (hN : 2 ≤ N) :
    ℓ * (pdhDelta2 ℓ N ^ 2 / 3) ≤
      halpernGain ℓ (minimaxHalpernHorizon ℓ N) * pdhDelta2 ℓ N - ℓ * pdhDelta2 ℓ N ^ 2 := by
  set K := minimaxHalpernHorizon ℓ N with hKdef
  have hg := halpernGain_ge_div_six hℓ hℓ1
    (two_le_minimaxHalpernHorizon hℓ hN) (minimaxHalpernSeq_horizon_lt_one hℓ hN)
  have hsub : 1 - minimaxHalpernSeq ℓ K = 8 * ℓ * pdhDelta2 ℓ N := by
    rw [pdhDelta2_def, ← hKdef]; have : ℓ ≠ 0 := by linarith
    field_simp
  have hmul := mul_le_mul_of_nonneg_right hg (pdhDelta2_pos hℓ hN).le
  rw [hsub] at hmul; linarith

/-- Quadratic initial-row residual decrease lower bound
$a_{N_*} \delta_1 - \ell \delta_1^2 \ge \ell \delta_1^2$ for $\ell > 5/8$ and $N \ge 2$. -/
theorem pdhDelta1_linCoeff_quad_ge {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) {N : ℕ} (hN : 2 ≤ N) :
    ℓ * pdhDelta1 ℓ N ^ 2 ≤
      halpernLinCoeff (minimaxHalpernHorizon ℓ N) * pdhDelta1 ℓ N - ℓ * pdhDelta1 ℓ N ^ 2 := by
  set K := minimaxHalpernHorizon ℓ N with hKdef
  have hK2 : 2 ≤ K := two_le_minimaxHalpernHorizon hℓ hN
  have hK2' : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hcoeff : 3 / (8 * (K : ℝ) * ((K : ℝ) + 1)) = 2 * ℓ * pdhDelta1 ℓ N := by
    rw [pdhDelta1_def, ← hKdef]
    have : ℓ ≠ 0 := by linarith
    have : (K : ℝ) ≠ 0 := by linarith
    have : (K : ℝ) + 1 ≠ 0 := by linarith
    field_simp; ring
  have hmul := mul_le_mul_of_nonneg_right (halpernLinCoeff_ge_rat hK2) (pdhDelta1_pos hℓ hN).le
  rw [hcoeff] at hmul; linarith

end Papers.arxiv_2609_08151
